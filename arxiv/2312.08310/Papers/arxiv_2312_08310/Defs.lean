module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Many-Body Pauli Algebra, Spin Hamiltonians, and Spectral Norm Bounds

Foundational definitions and algebraic/spectral properties for the $M$-body spin-$\frac{1}{2}$
Hamiltonian simulation framework of `arXiv:2312.08310v1`, built on `QuantumInformation` multi-qubit
Pauli carriers and `Matrix.Norms.L2Operator`.

## Main declarations

- **Carriers and Pauli algebra**: `QubitMat`, `PauliAxis`, `pauliMat`, `tensorOp`, `siteOp`,
  `pauliSite`, `siteOp_pauliMat`, `siteOp_comm`, `pauliMat_comm_XY`, `pauliMat_comm_YZ`,
  `pauliMat_comm_ZX`, `comm_siteOp_same`, `comm_siteOp_mul`, `comm_siteOp_mul_mul`.
- **Hamiltonians and decompositions**: `SpinVec`, `InteractionTensor`, `IsStrictlyPairwise`,
  `HasNoMixedCouplings`, `IsSymmetricCoupling`, `IsIsotropicCoupling`, `weightedSiteOp`,
  `axisSingleSpinTerm`, `singleSpinTerm`, `interactionOp`, `axisInteractionOp`, `singleSpinHam`,
  `interactionHam`, `fullHam`, `axisHam`, `schrodingerGen`, `commonStructure`, `axisComponent`,
  `fullHam_eq_sum_axisHam`, `commonStructure_eq_sum_axisComponent`.
- **Wedge/cross products and commutators**: `wedgeProd`, `spinCross`, `wedgeProd_self_eq_spinCross`,
  `weightedSiteOp_comm`, `comm_axisSingleSpinTerm_self`, `comm_axisSingleSpinTerm_XY`,
  `comm_axisSingleSpinTerm_YZ`, `comm_axisSingleSpinTerm_ZX`, `comm_singleSpinTerm_eq_spinCross`.
- **Hermiticity, tracelessness, and spectral bounds**: `singleSpinTerm_isHermitian`,
  `interactionOp_isHermitian`, `fullHam_isHermitian`, `schrodingerGen_conjTranspose`,
  `commonStructure_conjTranspose`, `axisComponent_conjTranspose`, `trace_fullHam_eq_zero`,
  `trace_schrodingerGen_eq_zero`, `nnzCoupling`, `maxCouplingNorm`, `spinVecInftyNorm`,
  `nnzCoupling_le`, `norm_fullHam_le`, `siteNorm`, `norm_singleSpinTerm_eq_sum_siteNorm`,
  `norm_singleSpinTerm_le_norm_fullHam`, `sum_siteNorm_le_norm_fullHam`,
  `norm_axisHam_le_norm_fullHam`, `norm_axisComponent_le_norm_commonStructure`.

## Source correspondence

- `2_theory.tex` (`arXiv:2312.08310v1`):
  `\label{eq: Pauli matrices}`,
  `\label{def: cross product}`.
- `3_approx_matrix_exp.tex` (`arXiv:2312.08310v1`):
  `\label{eq: common structure}`,
  `\label{lemma: AA commutators}`.
- `4_trotterized_circuit.tex` (`arXiv:2312.08310v1`):
  `\label{sec: splitting and circuit}` (axis norm bounds `norm_axisHam_le_norm_fullHam`,
  `norm_axisComponent_le_norm_commonStructure`).
- `A_appendix.tex` (`arXiv:2312.08310v1`):
  `\label{eq: commutator of Kronecker products}`,
  `\label{eq: u and r commutator}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-! ### 1. Multi-Qubit Matrix Carriers and Sitewise Pauli Operators -/

/-- The complex $2^M \times 2^M$ matrix algebra on computational-basis bitstrings `Fin M → Bool`. -/
abbrev QubitMat (M : ℕ) :=
  Matrix (Fin M → Bool) (Fin M → Bool) ℂ

/-- The three Pauli coordinate axes $X$, $Y$, and $Z$. -/
inductive PauliAxis
  /-- Pauli-$X$ axis. -/
  | X
  /-- Pauli-$Y$ axis. -/
  | Y
  /-- Pauli-$Z$ axis. -/
  | Z
  deriving DecidableEq, Repr

/-- Canonical finite enumeration of the three Pauli axes $\{X, Y, Z\}$. -/
instance instFintypePauliAxis : Fintype PauliAxis where
  elems := {.X, .Y, .Z}
  complete := fun | .X => by simp | .Y => by simp | .Z => by simp

@[simp] lemma card_pauliAxis : Fintype.card PauliAxis = 3 := rfl

/-- Expanding a sum over `PauliAxis` into its $X$, $Y$, and $Z$ summands. -/
lemma sum_pauliAxis {β : Type*} [AddCommMonoid β] (f : PauliAxis → β) :
    ∑ α : PauliAxis, f α = f .X + f .Y + f .Z := by
  change ({PauliAxis.X, PauliAxis.Y, PauliAxis.Z} : Finset PauliAxis).sum f = _
  simp [add_assoc]

/-- The single-qubit $2 \times 2$ complex Pauli matrix corresponding to a `PauliAxis`. -/
noncomputable def pauliMat : PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .X => QuantumInformation.pauliXMatC
  | .Y => QuantumInformation.pauliYMat
  | .Z => QuantumInformation.pauliZMatC

@[simp] lemma pauliMat_X : pauliMat .X = QuantumInformation.pauliXMatC := rfl
@[simp] lemma pauliMat_Y : pauliMat .Y = QuantumInformation.pauliYMat := rfl
@[simp] lemma pauliMat_Z : pauliMat .Z = QuantumInformation.pauliZMatC := rfl

@[simp] lemma pauliMat_mul_self (α : PauliAxis) : pauliMat α * pauliMat α = 1 := by
  cases α
  · exact QuantumInformation.pauliXMatC_mul_self
  · exact QuantumInformation.pauliYMat_mul_self
  · exact QuantumInformation.pauliZMatC_mul_self

@[simp] lemma pauliMat_conjTranspose (α : PauliAxis) : (pauliMat α)ᴴ = pauliMat α := by
  cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

@[simp] lemma pauliMat_trace (α : PauliAxis) : (pauliMat α).trace = 0 := by
  cases α <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Every single-qubit Pauli matrix is unitary. -/
lemma pauliMat_mem_unitaryGroup (α : PauliAxis) :
    pauliMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliMat_conjTranspose,
    pauliMat_mul_self]

/-- Single-qubit Pauli commutator $[X, Y] = 2i Z$. -/
theorem pauliMat_comm_XY :
    pauliMat .X * pauliMat .Y - pauliMat .Y * pauliMat .X = (2 * Complex.I) • pauliMat .Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Single-qubit Pauli commutator $[Y, Z] = 2i X$. -/
theorem pauliMat_comm_YZ :
    pauliMat .Y * pauliMat .Z - pauliMat .Z * pauliMat .Y = (2 * Complex.I) • pauliMat .X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Single-qubit Pauli commutator $[Z, X] = 2i Y$. -/
theorem pauliMat_comm_ZX :
    pauliMat .Z * pauliMat .X - pauliMat .X * pauliMat .Z = (2 * Complex.I) • pauliMat .Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] <;> norm_num

/-- Tensor product $\bigotimes_{i=0}^{M-1} A_i$ of $M$ single-qubit $2 \times 2$ complex matrices
acting on computational-basis bitstrings `Fin M → Bool`. -/
noncomputable def tensorOp {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : QubitMat M :=
  Matrix.of fun a b ↦ ∏ i : Fin M, A i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))

@[simp] lemma tensorOp_apply {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin M → Bool) :
    tensorOp A a b = ∏ i : Fin M, A i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := rfl

@[simp] lemma tensorOp_one {M : ℕ} :
    tensorOp (fun _ : Fin M ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext a b; rw [tensorOp_apply]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hi))

/-- Multiplication of tensor-product operators acts factorwise on each qubit. -/
lemma tensorOp_mul {M : ℕ} (A B : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun i ↦ A i * B i) := by
  ext a c; rw [Matrix.mul_apply, tensorOp_apply]
  have hsum : (∑ b : Fin M → Bool, tensorOp A a b * tensorOp B b c) =
      ∑ b : Fin M → Bool, ∏ i : Fin M,
        A i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
          B i (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [tensorOp_apply, tensorOp_apply, Finset.prod_mul_distrib]
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    A i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      B i (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_equiv finTwoEquiv.symm _
      (fun b'' ↦ A i (finTwoEquiv.symm (a i)) b'' * B i b'' (finTwoEquiv.symm (c i)))
      (fun _ ↦ rfl), ← Matrix.mul_apply]

/-- Conjugate transpose of a tensor-product operator acts factorwise on each qubit. -/
lemma tensorOp_conjTranspose {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun i ↦ (A i)ᴴ) := by
  ext a b; simp only [Matrix.conjTranspose_apply, tensorOp_apply, RCLike.star_def, map_prod]

/-- A tensor product of single-qubit unitaries is an $M$-qubit unitary matrix. -/
lemma tensorOp_mem_unitaryGroup {M : ℕ} {U : Fin M → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tensorOp U ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorOp_conjTranspose,
    tensorOp_mul]
  have h1 : (fun i ↦ U i * (U i)ᴴ) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext fun i ↦ by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU i)
  rw [h1, tensorOp_one]

/-- The trace of a tensor-product operator equals the product of the single-qubit traces. -/
lemma tensorOp_trace {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A).trace = ∏ i : Fin M, (A i).trace := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, tensorOp_apply]
  rw [← Fintype.prod_sum fun i b' ↦ A i (finTwoEquiv.symm b') (finTwoEquiv.symm b')]
  exact Finset.prod_congr rfl fun i _ ↦
    Fintype.sum_equiv finTwoEquiv.symm _ (fun b'' ↦ A i b'' b'') (fun _ ↦ rfl)

/-- Action of a tensor-product operator on a product state vector. -/
lemma tensorOp_mulVec {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → Fin 2 → ℂ) :
    tensorOp A *ᵥ (fun b ↦ ∏ i : Fin M, v i (finTwoEquiv.symm (b i))) =
      fun a ↦ ∏ i : Fin M, (A i *ᵥ v i) (finTwoEquiv.symm (a i)) := by
  funext a; rw [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ b : Fin M → Bool, tensorOp A a b * ∏ i : Fin M, v i (finTwoEquiv.symm (b i))) =
        ∑ b : Fin M → Bool, ∏ i : Fin M,
          A i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
            v i (finTwoEquiv.symm (b i)) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [tensorOp_apply, Finset.prod_mul_distrib]
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    A i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') * v i (finTwoEquiv.symm b')]
  exact Finset.prod_congr rfl fun i _ ↦
    Fintype.sum_equiv finTwoEquiv.symm _ (fun b'' ↦ A i (finTwoEquiv.symm (a i)) b'' * v i b'')
      (fun _ ↦ rfl)

/-- Single-site operator embedding $A_k = I \otimes \cdots \otimes A \otimes \cdots \otimes I$
acting by $A \in \mathbb{C}^{2 \times 2}$ on qubit $k$ and by the identity on all other qubits. -/
noncomputable def siteOp {M : ℕ} (k : Fin M) (A : Matrix (Fin 2) (Fin 2) ℂ) : QubitMat M :=
  Matrix.of fun a b ↦
    ∏ i : Fin M, (if i = k then A else (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))

/-- Definitional identification of `siteOp k A` as a `tensorOp`. -/
lemma siteOp_eq_tensorOp {M : ℕ} (k : Fin M) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k A = tensorOp (fun i ↦ if i = k then A else 1) := rfl

/-- Entrywise characterization of `siteOp k A`: it equals $A_{a_k, b_k}$ when $a$ and $b$ agree on
every site other than $k$, and $0$ otherwise. -/
lemma siteOp_apply_eq_ite {M : ℕ} (k : Fin M) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin M → Bool) :
    siteOp k A a b =
      if ∀ i, i ≠ k → a i = b i then
        A (finTwoEquiv.symm (a k)) (finTwoEquiv.symm (b k))
      else 0 := by
  classical
  change (∏ i : Fin M, (if i = k then A else (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) = _
  split_ifs with h
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : (∏ i ∈ Finset.univ.erase k,
        (if i = k then A else (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        rw [h i hik]; simp [hik]
    simp [hrest]
  · push Not at h; obtain ⟨i, hik, hab⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hik, Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hab)])

@[simp] lemma siteOp_one {M : ℕ} (k : Fin M) : siteOp k (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [siteOp_eq_tensorOp]; simp

@[simp] lemma siteOp_zero {M : ℕ} (k : Fin M) : siteOp k (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext a b; rw [siteOp_apply_eq_ite]; simp

/-- `siteOp k` is additive in the $2 \times 2$ matrix argument. -/
lemma siteOp_add {M : ℕ} (k : Fin M) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (A + B) = siteOp k A + siteOp k B := by
  ext a b; simp only [Matrix.add_apply, siteOp_apply_eq_ite]; split_ifs <;> simp

/-- `siteOp k` is compatible with negation. -/
lemma siteOp_neg {M : ℕ} (k : Fin M) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (-A) = -siteOp k A := by
  ext a b; simp only [Matrix.neg_apply, siteOp_apply_eq_ite]; split_ifs <;> simp

/-- `siteOp k` is compatible with subtraction. -/
lemma siteOp_sub {M : ℕ} (k : Fin M) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (A - B) = siteOp k A - siteOp k B := by
  rw [sub_eq_add_neg, siteOp_add, siteOp_neg, ← sub_eq_add_neg]

/-- `siteOp k` is $\mathbb{C}$-homogeneous in the $2 \times 2$ matrix argument. -/
lemma siteOp_smul {M : ℕ} (k : Fin M) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (c • A) = c • siteOp k A := by
  ext a b; simp only [Matrix.smul_apply, smul_eq_mul, siteOp_apply_eq_ite]; split_ifs <;> simp

/-- Conjugate transpose commutes with `siteOp k`. -/
lemma siteOp_conjTranspose {M : ℕ} (k : Fin M) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp k A)ᴴ = siteOp k Aᴴ := by
  rw [siteOp_eq_tensorOp, tensorOp_conjTranspose, siteOp_eq_tensorOp]
  congr 1; funext i; split_ifs <;> simp

/-- Multiplication of operators on the same site $k$: $A_k B_k = (AB)_k$. -/
lemma siteOp_mul_same {M : ℕ} (k : Fin M) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k A * siteOp k B = siteOp k (A * B) := by
  rw [siteOp_eq_tensorOp, siteOp_eq_tensorOp, tensorOp_mul, siteOp_eq_tensorOp]
  congr 1; funext i; split_ifs <;> simp

/-- Operators supported on distinct sites $j \neq k$ commute: $A_j B_k = B_k A_j$. -/
lemma siteOp_mul_comm_of_ne {M : ℕ} {j k : Fin M} (hjk : j ≠ k)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j A * siteOp k B = siteOp k B * siteOp j A := by
  rw [siteOp_eq_tensorOp, siteOp_eq_tensorOp, tensorOp_mul, tensorOp_mul]
  congr 1; funext i
  by_cases hij : i = j
  · subst hij; simp [hjk]
  · by_cases hik : i = k
    · subst hik; simp [hjk.symm]
    · simp [hij, hik]

/-- Commutator of single-site operators: $[A_j, B_k] = \delta_{j,k} [A, B]_k$. -/
theorem siteOp_comm {M : ℕ} (j k : Fin M) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j A * siteOp k B - siteOp k B * siteOp j A =
      if j = k then siteOp k (A * B - B * A) else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp [siteOp_mul_same, siteOp_sub]
  · simp [hjk, siteOp_mul_comm_of_ne hjk]

/-- Single-site Pauli operator $\alpha_k \in \mathbb{C}^{2^M \times 2^M}$ on qubit $k$, built
from the canonical unitary generators `QuantumInformation.pauliSite{X,Y,Z}`. -/
noncomputable def pauliSite (M : ℕ) (α : PauliAxis) (k : Fin M) : QubitMat M :=
  match α with
  | .X => (QuantumInformation.pauliSiteX k : QubitMat M)
  | .Y => (QuantumInformation.pauliSiteY k : QubitMat M)
  | .Z => (QuantumInformation.pauliSiteZ k : QubitMat M)

/-- Bridge identifying the single-site embedding `siteOp k (pauliMat α)` with `pauliSite M α k`. -/
theorem siteOp_pauliMat (M : ℕ) (α : PauliAxis) (k : Fin M) :
    siteOp k (pauliMat α) = pauliSite M α k := by
  cases α <;> ext a b <;>
    simp only [pauliSite, QuantumInformation.pauliSiteX_def, QuantumInformation.pauliSiteY_def,
      QuantumInformation.pauliSiteZ_def, QuantumInformation.coe_pauliNUnitary,
      QuantumInformation.pauliNMat_def, QuantumInformation.pauliPhase_zero, one_mul,
      siteOp_eq_tensorOp, tensorOp_apply, pauliMat_X, pauliMat_Y, pauliMat_Z] <;>
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hik : i = k <;> simp [hik]

/-- Every sitewise Pauli matrix is an involution: $\alpha_k^2 = I$. -/
@[simp] theorem pauliSite_mul_self (M : ℕ) (α : PauliAxis) (k : Fin M) :
    pauliSite M α k * pauliSite M α k = 1 := by
  rw [← siteOp_pauliMat, siteOp_mul_same, pauliMat_mul_self, siteOp_one]

/-- Every sitewise Pauli matrix is Hermitian: $\alpha_k^\dagger = \alpha_k$. -/
@[simp] theorem pauliSite_conjTranspose (M : ℕ) (α : PauliAxis) (k : Fin M) :
    (pauliSite M α k)ᴴ = pauliSite M α k := by
  rw [← siteOp_pauliMat, siteOp_conjTranspose, pauliMat_conjTranspose]

/-- Every sitewise Pauli matrix belongs to the unitary group $\mathrm{U}(2^M)$. -/
theorem pauliSite_mem_unitaryGroup (M : ℕ) (α : PauliAxis) (k : Fin M) :
    pauliSite M α k ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  cases α
  · exact (QuantumInformation.pauliSiteX k).2
  · exact (QuantumInformation.pauliSiteY k).2
  · exact (QuantumInformation.pauliSiteZ k).2

/-- Every sitewise Pauli matrix has $\ell^2$ operator norm equal to $1$. -/
@[simp] theorem norm_pauliSite (M : ℕ) (α : PauliAxis) (k : Fin M) : ‖pauliSite M α k‖ = 1 :=
  Matrix.l2_opNorm_unitary_eq_one ⟨pauliSite M α k, pauliSite_mem_unitaryGroup M α k⟩

/-- Sitewise Pauli operators acting on distinct sites commute. -/
lemma pauliSite_mul_comm_of_ne {M : ℕ} {α β : PauliAxis} {j k : Fin M} (hjk : j ≠ k) :
    pauliSite M α j * pauliSite M β k = pauliSite M β k * pauliSite M α j := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat]; exact siteOp_mul_comm_of_ne hjk _ _

@[simp] lemma pauliSite_trace (M : ℕ) (α : PauliAxis) (k : Fin M) :
    (pauliSite M α k).trace = 0 := by
  rw [← siteOp_pauliMat, siteOp_eq_tensorOp, tensorOp_trace]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- The product of two sitewise Pauli operators on distinct sites is traceless. -/
lemma pauliSite_mul_trace_of_ne {M : ℕ} (α β : PauliAxis) {j k : Fin M} (hjk : j ≠ k) :
    (pauliSite M α j * pauliSite M β k).trace = 0 := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, siteOp_eq_tensorOp, siteOp_eq_tensorOp, tensorOp_mul,
    tensorOp_trace]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjk])

private lemma siteOp_commute_same {M : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin M) :
    Commute (siteOp j A) (siteOp k A) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · exact siteOp_mul_comm_of_ne hjk A A

/-- Single-site embeddings of the same $2 \times 2$ matrix commute: $[A_j, A_k] = 0$. -/
theorem comm_siteOp_same {M : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin M) :
    siteOp j A * siteOp k A - siteOp k A * siteOp j A = 0 :=
  sub_eq_zero.mpr (siteOp_commute_same A j k)

/-- A single-site embedding of $A$ commutes with any pairwise product $A_j A_k$:
$[A_i, A_j A_k] = 0$. -/
theorem comm_siteOp_mul {M : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (i j k : Fin M) :
    siteOp i A * (siteOp j A * siteOp k A) - (siteOp j A * siteOp k A) * siteOp i A = 0 :=
  sub_eq_zero.mpr ((siteOp_commute_same A i j).mul_right (siteOp_commute_same A i k))

/-- Any two pairwise products of single-site embeddings of the same matrix $A$ commute:
$[A_i A_\ell, A_j A_k] = 0$. -/
theorem comm_siteOp_mul_mul {M : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (i l j k : Fin M) :
    (siteOp i A * siteOp l A) * (siteOp j A * siteOp k A) -
      (siteOp j A * siteOp k A) * (siteOp i A * siteOp l A) = 0 :=
  sub_eq_zero.mpr
    (((siteOp_commute_same A i j).mul_right (siteOp_commute_same A i k)).mul_left
      ((siteOp_commute_same A l j).mul_right (siteOp_commute_same A l k)))

/-! ### 2. Spin Vectors, Interaction Tensors, and Many-Body Hamiltonians -/

/-- A $3M$-component spin-control vector indexed by Pauli axis and spin site. -/
abbrev SpinVec (M : ℕ) (R : Type*) := PauliAxis → Fin M → R

/-- A $3 \times 3$ block interaction tensor of real $M \times M$ coupling matrices. -/
abbrev InteractionTensor (M : ℕ) := PauliAxis → PauliAxis → Matrix (Fin M) (Fin M) ℝ

/-- Strictly pairwise coupling condition: all diagonal entries $C^{\alpha,\beta}_{j,j}$ vanish. -/
def IsStrictlyPairwise {M : ℕ} (C : InteractionTensor M) : Prop :=
  ∀ α β j, C α β j j = 0

/-- Absence of mixed couplings: $C^{\alpha,\beta} = 0$ whenever $\alpha \neq \beta$. -/
def HasNoMixedCouplings {M : ℕ} (C : InteractionTensor M) : Prop :=
  ∀ α β, α ≠ β → C α β = 0

/-- Symmetry of every coupling block: $(C^{\alpha,\beta})^\top = C^{\alpha,\beta}$. -/
def IsSymmetricCoupling {M : ℕ} (C : InteractionTensor M) : Prop :=
  ∀ α β, (C α β)ᵀ = C α β

/-- Isotropic coupling condition with common symmetric zero-diagonal matrix $C_0$:
$C^{\alpha,\beta} = \delta_{\alpha,\beta} C_0$. -/
def IsIsotropicCoupling {M : ℕ} (C : InteractionTensor M) (C₀ : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  C₀ᵀ = C₀ ∧ (∀ j, C₀ j j = 0) ∧ ∀ α β, C α β = if α = β then C₀ else 0

/-- An isotropic coupling tensor is strictly pairwise. -/
lemma IsIsotropicCoupling.isStrictlyPairwise {M : ℕ} {C : InteractionTensor M}
    {C₀ : Matrix (Fin M) (Fin M) ℝ} (h : IsIsotropicCoupling C C₀) : IsStrictlyPairwise C := by
  intro α β j; rw [h.2.2 α β]; split_ifs
  · exact h.2.1 j
  · rfl

/-- An isotropic coupling tensor has no mixed couplings. -/
lemma IsIsotropicCoupling.hasNoMixedCouplings {M : ℕ} {C : InteractionTensor M}
    {C₀ : Matrix (Fin M) (Fin M) ℝ} (h : IsIsotropicCoupling C C₀) : HasNoMixedCouplings C := by
  intro α β hne; rw [h.2.2 α β]; simp [hne]

/-- An isotropic coupling tensor has symmetric blocks. -/
lemma IsIsotropicCoupling.isSymmetricCoupling {M : ℕ} {C : InteractionTensor M}
    {C₀ : Matrix (Fin M) (Fin M) ℝ} (h : IsIsotropicCoupling C C₀) : IsSymmetricCoupling C := by
  intro α β; rw [h.2.2 α β]; split_ifs
  · exact h.1
  · simp

/-- Weighted sum $\sum_{k=1}^M a_k A_k$ of single-site embeddings of $A \in \mathbb{C}^{2 \times 2}$
with real weights $a : \mathrm{Fin}\,M \to \mathbb{R}$. -/
noncomputable def weightedSiteOp {M : ℕ} (a : Fin M → ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    QubitMat M :=
  ∑ k : Fin M, (a k : ℂ) • siteOp k A

/-- Scalar multiplication law for `weightedSiteOp` in the $2 \times 2$ matrix argument. -/
lemma weightedSiteOp_smul {M : ℕ} (a : Fin M → ℝ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    weightedSiteOp a (c • A) = c • weightedSiteOp a A := by
  simp only [weightedSiteOp, siteOp_smul, Finset.smul_sum, smul_comm c]

/-- Single-axis single-spin operator $\mathbf{a}^\top \boldsymbol{\sigma}^\alpha =
\sum_{k=1}^M a_k \alpha_k$. -/
noncomputable def axisSingleSpinTerm {M : ℕ} (α : PauliAxis) (a : Fin M → ℝ) : QubitMat M :=
  ∑ k : Fin M, (a k : ℂ) • pauliSite M α k

/-- Bridge identifying `axisSingleSpinTerm α a` with `weightedSiteOp a (pauliMat α)`. -/
lemma axisSingleSpinTerm_eq_weightedSiteOp {M : ℕ} (α : PauliAxis) (a : Fin M → ℝ) :
    axisSingleSpinTerm α a = weightedSiteOp a (pauliMat α) := by
  simp only [axisSingleSpinTerm, weightedSiteOp, siteOp_pauliMat]

/-- Additivity of `axisSingleSpinTerm` in the control vector. -/
lemma axisSingleSpinTerm_add {M : ℕ} (α : PauliAxis) (a b : Fin M → ℝ) :
    axisSingleSpinTerm α (fun k ↦ a k + b k) =
      axisSingleSpinTerm α a + axisSingleSpinTerm α b := by
  simp only [axisSingleSpinTerm, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- Subtractivity of `axisSingleSpinTerm` in the control vector. -/
lemma axisSingleSpinTerm_sub {M : ℕ} (α : PauliAxis) (a b : Fin M → ℝ) :
    axisSingleSpinTerm α (fun k ↦ a k - b k) =
      axisSingleSpinTerm α a - axisSingleSpinTerm α b := by
  simp only [axisSingleSpinTerm, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

/-- Real scalar homogeneity of `axisSingleSpinTerm`. -/
lemma axisSingleSpinTerm_smul {M : ℕ} (α : PauliAxis) (r : ℝ) (a : Fin M → ℝ) :
    axisSingleSpinTerm α (fun k ↦ r * a k) = (r : ℂ) • axisSingleSpinTerm α a := by
  simp only [axisSingleSpinTerm, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

/-- Full single-spin operator $\mathbf{a}^\top \boldsymbol{\sigma} =
\sum_{\alpha \in \{X,Y,Z\}} \sum_{k=1}^M a^\alpha_k \alpha_k$. -/
noncomputable def singleSpinTerm {M : ℕ} (a : SpinVec M ℝ) : QubitMat M :=
  ∑ α : PauliAxis, axisSingleSpinTerm α (a α)

/-- Additivity of `singleSpinTerm` in the spin vector. -/
lemma singleSpinTerm_add {M : ℕ} (a b : SpinVec M ℝ) :
    singleSpinTerm (fun α k ↦ a α k + b α k) = singleSpinTerm a + singleSpinTerm b := by
  simp only [singleSpinTerm, axisSingleSpinTerm_add, Finset.sum_add_distrib]

/-- Subtractivity of `singleSpinTerm` in the spin vector. -/
lemma singleSpinTerm_sub {M : ℕ} (a b : SpinVec M ℝ) :
    singleSpinTerm (fun α k ↦ a α k - b α k) = singleSpinTerm a - singleSpinTerm b := by
  simp only [singleSpinTerm, axisSingleSpinTerm_sub, Finset.sum_sub_distrib]

/-- Real scalar homogeneity of `singleSpinTerm`. -/
lemma singleSpinTerm_smul {M : ℕ} (r : ℝ) (a : SpinVec M ℝ) :
    singleSpinTerm (fun α k ↦ r * a α k) = (r : ℂ) • singleSpinTerm a := by
  simp only [singleSpinTerm, axisSingleSpinTerm_smul, Finset.smul_sum]

/-- Full bilinear interaction operator $\boldsymbol{\sigma}^\top \mathcal{C} \boldsymbol{\sigma} =
\sum_{\alpha,\beta} \sum_{j,k} C^{\alpha,\beta}_{j,k} \alpha_j \beta_k$. -/
noncomputable def interactionOp {M : ℕ} (C : InteractionTensor M) : QubitMat M :=
  ∑ α : PauliAxis, ∑ β : PauliAxis, ∑ j : Fin M, ∑ k : Fin M,
    (C α β j k : ℂ) • (pauliSite M α j * pauliSite M β k)

/-- Single-axis interaction operator $(\boldsymbol{\sigma}^\alpha)^\top C^{\alpha,\alpha}
\boldsymbol{\sigma}^\alpha = \sum_{j,k} C^{\alpha,\alpha}_{j,k} \alpha_j \alpha_k$. -/
noncomputable def axisInteractionOp {M : ℕ} (α : PauliAxis) (C : InteractionTensor M) :
    QubitMat M :=
  ∑ j : Fin M, ∑ k : Fin M, (C α α j k : ℂ) • (pauliSite M α j * pauliSite M α k)

/-- When mixed couplings vanish, `interactionOp C` splits into its three axis components. -/
lemma interactionOp_eq_sum_axisInteractionOp {M : ℕ} {C : InteractionTensor M}
    (hC : HasNoMixedCouplings C) :
    interactionOp C = ∑ α : PauliAxis, axisInteractionOp α C := by
  rw [interactionOp]
  refine Finset.sum_congr rfl fun α _ ↦
    Finset.sum_eq_single α ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
  intro β _ hβα; simp [hC α β hβα.symm]

/-- Time-dependent single-spin sub-Hamiltonian $\mathcal{H}_{\mathrm{s}}(t) =
\mathbf{e}(t)^\top \boldsymbol{\sigma}$. -/
noncomputable def singleSpinHam {M : ℕ} (e : ℝ → SpinVec M ℝ) (t : ℝ) : QubitMat M :=
  singleSpinTerm (e t)

/-- Time-independent pairwise interaction sub-Hamiltonian $\mathcal{H}_{\mathrm{in}} =
\frac{1}{2} \boldsymbol{\sigma}^\top \mathcal{C} \boldsymbol{\sigma}$. -/
noncomputable def interactionHam {M : ℕ} (C : InteractionTensor M) : QubitMat M :=
  ((1 / 2 : ℝ) : ℂ) • interactionOp C

/-- Full time-dependent many-body Hamiltonian $\mathcal{H}(t) = \mathcal{H}_{\mathrm{s}}(t) +
\mathcal{H}_{\mathrm{in}}$. -/
noncomputable def fullHam {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (t : ℝ) :
    QubitMat M :=
  singleSpinHam e t + interactionHam C

/-- Single-axis Hamiltonian component $\mathcal{H}^\alpha(t) = (\mathbf{e}^\alpha(t))^\top
\boldsymbol{\sigma}^\alpha + \frac{1}{2} (\boldsymbol{\sigma}^\alpha)^\top C^{\alpha,\alpha}
\boldsymbol{\sigma}^\alpha$. -/
noncomputable def axisHam {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (α : PauliAxis) (t : ℝ) : QubitMat M :=
  axisSingleSpinTerm α (e t α) + ((1 / 2 : ℝ) : ℂ) • axisInteractionOp α C

/-- Skew-Hermitian Schrödinger generator $\mathcal{A}(t) = -i \mathcal{H}(t)$. -/
noncomputable def schrodingerGen {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (t : ℝ) : QubitMat M :=
  (-Complex.I) • fullHam e C t

/-- Common exponent structure $\Omega(\mathbf{a}, \mathcal{C}, h) =
-i \mathbf{a}^\top \boldsymbol{\sigma} - i \frac{h}{2}
\boldsymbol{\sigma}^\top \mathcal{C} \boldsymbol{\sigma}$. -/
noncomputable def commonStructure {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M)
    (h : ℝ) : QubitMat M :=
  (-Complex.I) • singleSpinTerm a + (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C

/-- Single-axis splitting component $\Omega^\alpha(\mathbf{a}, \mathcal{C}, h) =
-i (\mathbf{a}^\alpha)^\top \boldsymbol{\sigma}^\alpha - i \frac{h}{2}
(\boldsymbol{\sigma}^\alpha)^\top C^{\alpha,\alpha} \boldsymbol{\sigma}^\alpha$. -/
noncomputable def axisComponent {M : ℕ} (α : PauliAxis) (a : SpinVec M ℝ)
    (C : InteractionTensor M) (h : ℝ) : QubitMat M :=
  (-Complex.I) • axisSingleSpinTerm α (a α) +
    (-Complex.I * ((h / 2 : ℝ) : ℂ)) • axisInteractionOp α C

/-- In the absence of mixed couplings, `fullHam` splits as the sum of `axisHam`. -/
theorem fullHam_eq_sum_axisHam {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : HasNoMixedCouplings C) (t : ℝ) :
    fullHam e C t = ∑ α : PauliAxis, axisHam e C α t := by
  simp only [fullHam, singleSpinHam, singleSpinTerm, interactionHam, axisHam,
    interactionOp_eq_sum_axisInteractionOp hC, Finset.smul_sum, Finset.sum_add_distrib]

/-- In the absence of mixed couplings, `commonStructure` splits as the sum of `axisComponent`. -/
theorem commonStructure_eq_sum_axisComponent {M : ℕ} (a : SpinVec M ℝ)
    {C : InteractionTensor M} (hC : HasNoMixedCouplings C) (h : ℝ) :
    commonStructure a C h = ∑ α : PauliAxis, axisComponent α a C h := by
  simp only [commonStructure, singleSpinTerm, axisComponent,
    interactionOp_eq_sum_axisInteractionOp hC, Finset.smul_sum, Finset.sum_add_distrib]

/-! ### 3. Wedge Product, Cross Product, and Commutator Identities -/

/-- Two-time wedge product $(\mathbf{a} \wedge \mathbf{b})(t, s)$ on time-dependent spin vectors,
computed sitewise via Hadamard products. -/
def wedgeProd {M : ℕ} (a b : ℝ → SpinVec M ℝ) (t s : ℝ) : SpinVec M ℝ
  | .X => fun k ↦ a t .Y k * b s .Z k - b t .Z k * a s .Y k
  | .Y => fun k ↦ a t .Z k * b s .X k - b t .X k * a s .Z k
  | .Z => fun k ↦ a t .X k * b s .Y k - b t .Y k * a s .X k

/-- Sitewise three-dimensional cross product $\mathbf{a} \times \mathbf{b}$ on spin vectors. -/
def spinCross {M : ℕ} (a b : SpinVec M ℝ) : SpinVec M ℝ
  | .X => fun k ↦ a .Y k * b .Z k - a .Z k * b .Y k
  | .Y => fun k ↦ a .Z k * b .X k - a .X k * b .Z k
  | .Z => fun k ↦ a .X k * b .Y k - a .Y k * b .X k

/-- Evaluating the wedge product of a control vector with itself yields the sitewise cross product:
$(\mathbf{e} \wedge \mathbf{e})(t, s) = \mathbf{e}(t) \times \mathbf{e}(s)$. -/
theorem wedgeProd_self_eq_spinCross {M : ℕ} (e : ℝ → SpinVec M ℝ) (t s : ℝ) :
    wedgeProd e e t s = spinCross (e t) (e s) := by
  funext α k; cases α <;> rfl

/-- Commutator of weighted single-site sums:
$[\mathbf{a}^\top \mathcal{A}, \mathbf{b}^\top \mathcal{B}] =
(\mathbf{a} \odot \mathbf{b})^\top [A, B]$. -/
theorem weightedSiteOp_comm {M : ℕ} (a b : Fin M → ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    weightedSiteOp a A * weightedSiteOp b B - weightedSiteOp b B * weightedSiteOp a A =
      weightedSiteOp (fun k ↦ a k * b k) (A * B - B * A) := by
  have h1 : weightedSiteOp a A * weightedSiteOp b B =
      ∑ j : Fin M, ∑ k : Fin M, ((a j : ℂ) * (b k : ℂ)) • (siteOp j A * siteOp k B) := by
    rw [weightedSiteOp, weightedSiteOp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : weightedSiteOp b B * weightedSiteOp a A =
      ∑ j : Fin M, ∑ k : Fin M, ((a j : ℂ) * (b k : ℂ)) • (siteOp k B * siteOp j A) := by
    rw [weightedSiteOp, weightedSiteOp, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib, weightedSiteOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hterm :
      (∑ k : Fin M,
        (((a j : ℂ) * (b k : ℂ)) • (siteOp j A * siteOp k B) -
          ((a j : ℂ) * (b k : ℂ)) • (siteOp k B * siteOp j A))) =
        ∑ k : Fin M,
          if j = k then ((a j * b k : ℝ) : ℂ) • siteOp k (A * B - B * A) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_sub, siteOp_comm j k A B]
    split_ifs <;> simp [Complex.ofReal_mul]
  rw [hterm, Finset.sum_ite_eq Finset.univ j]; simp

/-- Weighted single-spin operators along the same Pauli axis commute. -/
theorem comm_axisSingleSpinTerm_self {M : ℕ} (α : PauliAxis) (a b : Fin M → ℝ) :
    axisSingleSpinTerm α a * axisSingleSpinTerm α b -
      axisSingleSpinTerm α b * axisSingleSpinTerm α a = 0 := by
  rw [axisSingleSpinTerm_eq_weightedSiteOp, axisSingleSpinTerm_eq_weightedSiteOp,
    weightedSiteOp_comm, sub_self]
  simp [weightedSiteOp]

/-- Commutator of $X$- and $Y$-axis weighted single-spin operators. -/
theorem comm_axisSingleSpinTerm_XY {M : ℕ} (a b : Fin M → ℝ) :
    axisSingleSpinTerm .X a * axisSingleSpinTerm .Y b -
      axisSingleSpinTerm .Y b * axisSingleSpinTerm .X a =
      (2 * Complex.I) • axisSingleSpinTerm .Z (fun k ↦ a k * b k) := by
  rw [axisSingleSpinTerm_eq_weightedSiteOp, axisSingleSpinTerm_eq_weightedSiteOp,
    axisSingleSpinTerm_eq_weightedSiteOp, weightedSiteOp_comm, pauliMat_comm_XY,
    weightedSiteOp_smul]

/-- Commutator of $Y$- and $Z$-axis weighted single-spin operators. -/
theorem comm_axisSingleSpinTerm_YZ {M : ℕ} (a b : Fin M → ℝ) :
    axisSingleSpinTerm .Y a * axisSingleSpinTerm .Z b -
      axisSingleSpinTerm .Z b * axisSingleSpinTerm .Y a =
      (2 * Complex.I) • axisSingleSpinTerm .X (fun k ↦ a k * b k) := by
  rw [axisSingleSpinTerm_eq_weightedSiteOp, axisSingleSpinTerm_eq_weightedSiteOp,
    axisSingleSpinTerm_eq_weightedSiteOp, weightedSiteOp_comm, pauliMat_comm_YZ,
    weightedSiteOp_smul]

/-- Commutator of $Z$- and $X$-axis weighted single-spin operators. -/
theorem comm_axisSingleSpinTerm_ZX {M : ℕ} (a b : Fin M → ℝ) :
    axisSingleSpinTerm .Z a * axisSingleSpinTerm .X b -
      axisSingleSpinTerm .X b * axisSingleSpinTerm .Z a =
      (2 * Complex.I) • axisSingleSpinTerm .Y (fun k ↦ a k * b k) := by
  rw [axisSingleSpinTerm_eq_weightedSiteOp, axisSingleSpinTerm_eq_weightedSiteOp,
    axisSingleSpinTerm_eq_weightedSiteOp, weightedSiteOp_comm, pauliMat_comm_ZX,
    weightedSiteOp_smul]

/-- Commutator of two general single-spin operators expressed via the sitewise cross product:
$[\mathbf{u}^\top \boldsymbol{\sigma}, \mathbf{r}^\top \boldsymbol{\sigma}] =
2i (\mathbf{u} \times \mathbf{r})^\top \boldsymbol{\sigma}$. -/
theorem comm_singleSpinTerm_eq_spinCross {M : ℕ} (u r : SpinVec M ℝ) :
    singleSpinTerm u * singleSpinTerm r - singleSpinTerm r * singleSpinTerm u =
      (2 * Complex.I) • singleSpinTerm (spinCross u r) := by
  let uX := axisSingleSpinTerm .X (u .X); let uY := axisSingleSpinTerm .Y (u .Y)
  let uZ := axisSingleSpinTerm .Z (u .Z); let rX := axisSingleSpinTerm .X (r .X)
  let rY := axisSingleSpinTerm .Y (r .Y); let rZ := axisSingleSpinTerm .Z (r .Z)
  have hsplit :
      (uX + uY + uZ) * (rX + rY + rZ) - (rX + rY + rZ) * (uX + uY + uZ) =
        (uX * rX - rX * uX) + (uY * rY - rY * uY) + (uZ * rZ - rZ * uZ) +
        ((uY * rZ - rZ * uY) - (rY * uZ - uZ * rY)) +
        ((uZ * rX - rX * uZ) - (rZ * uX - uX * rZ)) +
        ((uX * rY - rY * uX) - (rX * uY - uY * rX)) := by noncomm_ring
  rw [show singleSpinTerm u = uX + uY + uZ from sum_pauliAxis _,
    show singleSpinTerm r = rX + rY + rZ from sum_pauliAxis _, hsplit,
    comm_axisSingleSpinTerm_self .X (u .X) (r .X),
    comm_axisSingleSpinTerm_self .Y (u .Y) (r .Y),
    comm_axisSingleSpinTerm_self .Z (u .Z) (r .Z),
    comm_axisSingleSpinTerm_YZ (u .Y) (r .Z), comm_axisSingleSpinTerm_YZ (r .Y) (u .Z),
    comm_axisSingleSpinTerm_ZX (u .Z) (r .X), comm_axisSingleSpinTerm_ZX (r .Z) (u .X),
    comm_axisSingleSpinTerm_XY (u .X) (r .Y), comm_axisSingleSpinTerm_XY (r .X) (u .Y),
    zero_add, zero_add, zero_add, ← smul_sub, ← smul_sub, ← smul_sub,
    ← smul_add, ← smul_add, singleSpinTerm, sum_pauliAxis]
  have hswap : ∀ α (f g : Fin M → ℝ),
      axisSingleSpinTerm α (fun k ↦ f k * g k) = axisSingleSpinTerm α (fun k ↦ g k * f k) :=
    fun α f g ↦ congrArg (axisSingleSpinTerm α) (funext fun k ↦ mul_comm (f k) (g k))
  simp only [spinCross, axisSingleSpinTerm_sub, hswap .X (r .Y) (u .Z),
    hswap .Y (r .Z) (u .X), hswap .Z (r .X) (u .Y)]

/-! ### 4. Hermiticity, Skew-Hermiticity, Tracelessness, and Spectral Bounds -/

/-- Every single-axis single-spin operator is Hermitian. -/
lemma axisSingleSpinTerm_isHermitian {M : ℕ} (α : PauliAxis) (a : Fin M → ℝ) :
    (axisSingleSpinTerm α a).IsHermitian := by
  change (axisSingleSpinTerm α a)ᴴ = axisSingleSpinTerm α a
  simp only [axisSingleSpinTerm, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    pauliSite_conjTranspose, Complex.star_def, Complex.conj_ofReal]

/-- Every full single-spin operator is Hermitian. -/
theorem singleSpinTerm_isHermitian {M : ℕ} (a : SpinVec M ℝ) : (singleSpinTerm a).IsHermitian := by
  change (singleSpinTerm a)ᴴ = singleSpinTerm a
  rw [singleSpinTerm, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun α _ ↦ axisSingleSpinTerm_isHermitian α (a α)

/-- Every single-axis interaction operator of a strictly pairwise tensor is Hermitian. -/
lemma axisInteractionOp_isHermitian {M : ℕ} {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (α : PauliAxis) : (axisInteractionOp α C).IsHermitian := by
  change (axisInteractionOp α C)ᴴ = axisInteractionOp α C
  simp only [axisInteractionOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, pauliSite_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [hC α α j]
  · rw [pauliSite_mul_comm_of_ne (Ne.symm hjk)]

/-- The full interaction operator of a strictly pairwise tensor is Hermitian. -/
theorem interactionOp_isHermitian {M : ℕ} {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) : (interactionOp C).IsHermitian := by
  change (interactionOp C)ᴴ = interactionOp C
  simp only [interactionOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, pauliSite_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [hC α β j]
  · rw [pauliSite_mul_comm_of_ne (Ne.symm hjk)]

/-- The interaction sub-Hamiltonian of a strictly pairwise tensor is Hermitian. -/
lemma interactionHam_isHermitian {M : ℕ} {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) : (interactionHam C).IsHermitian := by
  change (interactionHam C)ᴴ = interactionHam C
  rw [interactionHam, Matrix.conjTranspose_smul, (interactionOp_isHermitian hC).eq]; simp

/-- The full time-dependent Hamiltonian of a strictly pairwise tensor is Hermitian. -/
theorem fullHam_isHermitian {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (t : ℝ) : (fullHam e C t).IsHermitian :=
  (singleSpinTerm_isHermitian (e t)).add (interactionHam_isHermitian hC)

/-- Every single-axis Hamiltonian of a strictly pairwise tensor is Hermitian. -/
lemma axisHam_isHermitian {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (α : PauliAxis) (t : ℝ) : (axisHam e C α t).IsHermitian := by
  change (axisHam e C α t)ᴴ = axisHam e C α t
  rw [axisHam, Matrix.conjTranspose_add, (axisSingleSpinTerm_isHermitian α (e t α)).eq,
    Matrix.conjTranspose_smul, (axisInteractionOp_isHermitian hC α).eq]; simp

/-- The Schrödinger generator $\mathcal{A}(t) = -i \mathcal{H}(t)$ is skew-Hermitian. -/
theorem schrodingerGen_conjTranspose {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (t : ℝ) : (schrodingerGen e C t)ᴴ = -schrodingerGen e C t := by
  rw [schrodingerGen, Matrix.conjTranspose_smul, (fullHam_isHermitian e hC t).eq]; simp [neg_smul]

/-- The common exponent matrix $\Omega(\mathbf{a}, \mathcal{C}, h)$ is skew-Hermitian. -/
theorem commonStructure_conjTranspose {M : ℕ} (a : SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (h : ℝ) : (commonStructure a C h)ᴴ = -commonStructure a C h := by
  rw [commonStructure, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, (singleSpinTerm_isHermitian a).eq, (interactionOp_isHermitian hC).eq]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, map_mul, Complex.conj_ofReal,
    neg_add, ← neg_smul, neg_mul]

/-- Every single-axis splitting component $\Omega^\alpha(\mathbf{a}, \mathcal{C}, h)$ is
skew-Hermitian. -/
theorem axisComponent_conjTranspose {M : ℕ} (α : PauliAxis) (a : SpinVec M ℝ)
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (h : ℝ) :
    (axisComponent α a C h)ᴴ = -axisComponent α a C h := by
  rw [axisComponent, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    (axisSingleSpinTerm_isHermitian α (a α)).eq, (axisInteractionOp_isHermitian hC α).eq]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, map_mul, Complex.conj_ofReal,
    neg_add, ← neg_smul, neg_mul]

/-- Every single-spin operator is traceless. -/
lemma trace_singleSpinTerm_eq_zero {M : ℕ} (a : SpinVec M ℝ) : (singleSpinTerm a).trace = 0 := by
  simp only [singleSpinTerm, axisSingleSpinTerm, Matrix.trace_sum, Matrix.trace_smul,
    pauliSite_trace, smul_zero, Finset.sum_const_zero]

/-- The interaction operator of a strictly pairwise tensor is traceless. -/
lemma trace_interactionOp_eq_zero {M : ℕ} {C : InteractionTensor M} (hC : IsStrictlyPairwise C) :
    (interactionOp C).trace = 0 := by
  simp only [interactionOp, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [hC α β j]
  · rw [pauliSite_mul_trace_of_ne α β hjk, smul_zero]

/-- The full Hamiltonian of a strictly pairwise tensor is traceless. -/
theorem trace_fullHam_eq_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (t : ℝ) : (fullHam e C t).trace = 0 := by
  rw [fullHam, singleSpinHam, interactionHam, Matrix.trace_add, Matrix.trace_smul,
    trace_singleSpinTerm_eq_zero, trace_interactionOp_eq_zero hC, smul_zero, add_zero]

/-- The Schrödinger generator $\mathcal{A}(t) = -i \mathcal{H}(t)$ is traceless, hence lies in
$\mathfrak{su}(2^M)$ whenever $\mathcal{C}$ is strictly pairwise. -/
theorem trace_schrodingerGen_eq_zero {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (t : ℝ) : (schrodingerGen e C t).trace = 0 := by
  rw [schrodingerGen, Matrix.trace_smul, trace_fullHam_eq_zero e hC t, smul_zero]

/-! #### Upper Norm Bound on the Full Hamiltonian -/

/-- Number of nonzero entries $|\mathcal{C}|$ in the interaction tensor $\mathcal{C}$. -/
noncomputable def nnzCoupling {M : ℕ} (C : InteractionTensor M) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
    C p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0).card

/-- Independence of `nnzCoupling` from the choice of decidability predicate. -/
lemma nnzCoupling_eq_card_filter {M : ℕ} (C : InteractionTensor M)
    [DecidablePred fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
      C p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0] :
    nnzCoupling C = (Finset.univ.filter fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
      C p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0).card := by
  classical
  unfold nnzCoupling; congr 1; ext p; simp

/-- Maximum entry magnitude $\|\mathcal{C}\|_{\max} = \max_{\alpha,\beta,j,k}
|C^{\alpha,\beta}_{j,k}|$ of an interaction tensor (returning $0$ when $M = 0$). -/
noncomputable def maxCouplingNorm {M : ℕ} (C : InteractionTensor M) : ℝ :=
  (((Finset.univ : Finset (PauliAxis × PauliAxis × Fin M × Fin M)).sup
    fun p ↦ ‖C p.1 p.2.1 p.2.2.1 p.2.2.2‖₊ : NNReal) : ℝ)

/-- Nonnegativity of `maxCouplingNorm`. -/
lemma maxCouplingNorm_nonneg {M : ℕ} (C : InteractionTensor M) : 0 ≤ maxCouplingNorm C :=
  NNReal.coe_nonneg _

/-- Every entry of `C` has absolute value at most `maxCouplingNorm C`. -/
lemma abs_le_maxCouplingNorm {M : ℕ} (C : InteractionTensor M) (α β : PauliAxis) (j k : Fin M) :
    |C α β j k| ≤ maxCouplingNorm C := by
  have h := Finset.le_sup (f := fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
    ‖C p.1 p.2.1 p.2.2.1 p.2.2.2‖₊) (Finset.mem_univ (α, β, j, k))
  simpa only [maxCouplingNorm, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h

/-- Entrywise $\ell^\infty$ norm $\|\mathbf{a}\|_\infty = \max_{\alpha, k} |a^\alpha_k|$ of a real
spin vector (returning $0$ when $M = 0$). -/
noncomputable def spinVecInftyNorm {M : ℕ} (a : SpinVec M ℝ) : ℝ :=
  (((Finset.univ : Finset (PauliAxis × Fin M)).sup fun p ↦ ‖a p.1 p.2‖₊ : NNReal) : ℝ)

/-- Nonnegativity of `spinVecInftyNorm`. -/
lemma spinVecInftyNorm_nonneg {M : ℕ} (a : SpinVec M ℝ) : 0 ≤ spinVecInftyNorm a :=
  NNReal.coe_nonneg _

/-- Every entry of `a` has absolute value at most `spinVecInftyNorm a`. -/
lemma abs_le_spinVecInftyNorm {M : ℕ} (a : SpinVec M ℝ) (α : PauliAxis) (k : Fin M) :
    |a α k| ≤ spinVecInftyNorm a := by
  have h := Finset.le_sup (f := fun p : PauliAxis × Fin M ↦ ‖a p.1 p.2‖₊) (Finset.mem_univ (α, k))
  simpa only [spinVecInftyNorm, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h

/-- Upper-bound characterization of `spinVecInftyNorm` for nonnegative thresholds. -/
lemma spinVecInftyNorm_le_iff {M : ℕ} {a : SpinVec M ℝ} {B : ℝ} (hB : 0 ≤ B) :
    spinVecInftyNorm a ≤ B ↔ ∀ α k, |a α k| ≤ B := by
  refine ⟨fun h α k ↦ (abs_le_spinVecInftyNorm a α k).trans h, fun h ↦ ?_⟩
  rw [spinVecInftyNorm, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  refine Finset.sup_le fun p _ ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB, coe_nnNorm, Real.norm_eq_abs]
  exact h p.1 p.2

/-- A strictly pairwise interaction tensor on $M$ spins has at most $9 M (M - 1)$
nonzero entries. -/
theorem nnzCoupling_le {M : ℕ} {C : InteractionTensor M} (hC : IsStrictlyPairwise C) :
    nnzCoupling C ≤ 9 * M * (M - 1) := by
  classical
  rw [nnzCoupling_eq_card_filter]
  let S : Finset (PauliAxis × PauliAxis × Fin M × Fin M) :=
    (Finset.univ : Finset PauliAxis) ×ˢ ((Finset.univ : Finset PauliAxis) ×ˢ
      (Finset.univ : Finset (Fin M)).offDiag)
  have hsub : (Finset.univ.filter fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
      C p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0) ⊆ S := by
    intro ⟨α, β, j, k⟩ hp
    have hjk : j ≠ k := fun heq ↦ (Finset.mem_filter.mp hp).2 (heq ▸ hC α β j)
    simp [S, Finset.mem_offDiag, hjk]
  have hcard : S.card = 9 * M * (M - 1) := by
    simp only [S, Finset.card_product, Finset.card_univ, card_pauliAxis, Finset.offDiag_card,
      Fintype.card_fin, ← Nat.mul_sub_one]
    ring
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- Operator-norm upper bound for the single-spin operator:
$\|\mathbf{a}^\top \boldsymbol{\sigma}\| \le 3 M \|\mathbf{a}\|_\infty$. -/
lemma norm_singleSpinTerm_le {M : ℕ} (a : SpinVec M ℝ) :
    ‖singleSpinTerm a‖ ≤ 3 * (M : ℝ) * spinVecInftyNorm a := by
  calc
    ‖singleSpinTerm a‖
        ≤ ∑ α : PauliAxis, ‖axisSingleSpinTerm α (a α)‖ := norm_sum_le _ _
    _ ≤ ∑ α : PauliAxis, ∑ k : Fin M, ‖(a α k : ℂ) • pauliSite M α k‖ :=
        Finset.sum_le_sum fun α _ ↦ norm_sum_le _ _
    _ ≤ ∑ _α : PauliAxis, ∑ _k : Fin M, spinVecInftyNorm a :=
        Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_pauliSite, mul_one]
          exact abs_le_spinVecInftyNorm a α k
    _ = 3 * (M : ℝ) * spinVecInftyNorm a := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Operator-norm upper bound for the interaction operator:
$\|\boldsymbol{\sigma}^\top \mathcal{C} \boldsymbol{\sigma}\| \le
|\mathcal{C}| \|\mathcal{C}\|_{\max}$. -/
lemma norm_interactionOp_le {M : ℕ} (C : InteractionTensor M) :
    ‖interactionOp C‖ ≤ (nnzCoupling C : ℝ) * maxCouplingNorm C := by
  classical
  let f : PauliAxis × PauliAxis × Fin M × Fin M → QubitMat M :=
    fun p ↦ (C p.1 p.2.1 p.2.2.1 p.2.2.2 : ℂ) •
      (pauliSite M p.1 p.2.2.1 * pauliSite M p.2.1 p.2.2.2)
  let F := Finset.univ.filter fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
    C p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0
  have hrew : interactionOp C = ∑ p ∈ F, f p := by
    rw [interactionOp, Finset.sum_filter]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : C α β j k = 0 <;> simp [f, h]
  rw [hrew, nnzCoupling_eq_card_filter]
  calc
    ‖∑ p ∈ F, f p‖ ≤ ∑ p ∈ F, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ F, maxCouplingNorm C := Finset.sum_le_sum fun p _ ↦ by
        have hmul : ‖pauliSite M p.1 p.2.2.1 * pauliSite M p.2.1 p.2.2.2‖ ≤ 1 := by
          simpa using Matrix.l2_opNorm_mul (pauliSite M p.1 p.2.2.1) (pauliSite M p.2.1 p.2.2.2)
        calc
          ‖f p‖ = |C p.1 p.2.1 p.2.2.1 p.2.2.2| *
              ‖pauliSite M p.1 p.2.2.1 * pauliSite M p.2.1 p.2.2.2‖ := by
            simp only [f, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |C p.1 p.2.1 p.2.2.1 p.2.2.2| * 1 := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
          _ ≤ maxCouplingNorm C := by rw [mul_one]; exact abs_le_maxCouplingNorm C _ _ _ _
    _ = (F.card : ℝ) * maxCouplingNorm C := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Spectral ($\ell^2$ operator) norm upper bound on the full time-dependent Hamiltonian:
$\|\mathcal{H}(t)\| \le 3 M \|\mathbf{e}(t)\|_\infty +
\frac{1}{2} |\mathcal{C}| \|\mathcal{C}\|_{\max}$. -/
theorem norm_fullHam_le {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (t : ℝ) :
    ‖fullHam e C t‖ ≤
      3 * (M : ℝ) * spinVecInftyNorm (e t) +
        (1 / 2 : ℝ) * (nnzCoupling C : ℝ) * maxCouplingNorm C := by
  calc
    ‖fullHam e C t‖ ≤ ‖singleSpinTerm (e t)‖ + ‖interactionHam C‖ := norm_add_le _ _
    _ = ‖singleSpinTerm (e t)‖ + (1 / 2 : ℝ) * ‖interactionOp C‖ := by
        rw [interactionHam, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    _ ≤ 3 * (M : ℝ) * spinVecInftyNorm (e t) +
          (1 / 2 : ℝ) * ((nnzCoupling C : ℝ) * maxCouplingNorm C) := by
        gcongr
        · exact norm_singleSpinTerm_le (e t)
        · exact norm_interactionOp_le C
    _ = 3 * (M : ℝ) * spinVecInftyNorm (e t) +
          (1 / 2 : ℝ) * (nnzCoupling C : ℝ) * maxCouplingNorm C := by ring

/-! #### Exact Single-Spin Norm and Time-Reversal Decoupling -/

/-- Euclidean field magnitude $\sqrt{(a^X_k)^2 + (a^Y_k)^2 + (a^Z_k)^2}$ of a spin vector at
site $k$. -/
noncomputable def siteNorm {M : ℕ} (a : SpinVec M ℝ) (k : Fin M) : ℝ :=
  Real.sqrt (a .X k ^ 2 + a .Y k ^ 2 + a .Z k ^ 2)

/-- Nonnegativity of `siteNorm`. -/
lemma siteNorm_nonneg {M : ℕ} (a : SpinVec M ℝ) (k : Fin M) : 0 ≤ siteNorm a k :=
  Real.sqrt_nonneg _

private noncomputable def blochMat (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (x : ℂ) • pauliMat .X + (y : ℂ) • pauliMat .Y + (z : ℂ) • pauliMat .Z

private lemma blochMat_conjTranspose (x y z : ℝ) : (blochMat x y z)ᴴ = blochMat x y z := by
  simp only [blochMat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pauliMat_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]

private lemma blochMat_mul_self (x y z : ℝ) :
    blochMat x y z * blochMat x y z = ((x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -((y : ℂ) ^ 2) * Complex.I_sq

private lemma blochMat_mulVec_zero (x y z : ℝ) (v : Fin 2 → ℂ) :
    (blochMat x y z *ᵥ v) 0 = (z : ℂ) * v 0 + ((x : ℂ) - (y : ℂ) * Complex.I) * v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [blochMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_X, pauliMat_Y,
    pauliMat_Z, QuantumInformation.pauliXMatC_apply, QuantumInformation.pauliZMatC_apply,
    QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
    QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
    QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one]
  push_cast; ring

private lemma blochMat_mulVec_one (x y z : ℝ) (v : Fin 2 → ℂ) :
    (blochMat x y z *ᵥ v) 1 = ((x : ℂ) + (y : ℂ) * Complex.I) * v 0 - (z : ℂ) * v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [blochMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliMat_X, pauliMat_Y,
    pauliMat_Z, QuantumInformation.pauliXMatC_apply, QuantumInformation.pauliZMatC_apply,
    QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
    QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one,
    QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one]
  push_cast; ring

private lemma exists_blochMat_eigenvector_of_nonneg {x y z : ℝ} (hz : 0 ≤ z) :
    let r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    ∃ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖v i‖ ^ 2 = 1) ∧ blochMat x y z *ᵥ v = (r : ℂ) • v := by
  intro r
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hr_sqC : ((r : ℂ) ^ 2) = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by exact_mod_cast hr_sq
  by_cases hr0 : r = 0
  · have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    refine ⟨![1, 0], by simp [Fin.sum_univ_two], funext fun i ↦ ?_⟩
    fin_cases i
    · change (blochMat x y z *ᵥ ![1, 0]) 0 = (r : ℂ) * 1
      rw [blochMat_mulVec_zero]; simp [hx, hy, hz0, hr0]
    · change (blochMat x y z *ᵥ ![1, 0]) 1 = (r : ℂ) * 0
      rw [blochMat_mulVec_one]; simp [hx, hy, hz0, hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hd_pos : 0 < 2 * r * (r + z) := by nlinarith
    let s : ℝ := Real.sqrt (2 * r * (r + z))
    have hs_sq : s ^ 2 = 2 * r * (r + z) := Real.sq_sqrt hd_pos.le
    let v : Fin 2 → ℂ :=
      ![(s⁻¹ : ℂ) * ((r + z : ℝ) : ℂ), (s⁻¹ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)]
    refine ⟨v, ?_, funext fun i ↦ ?_⟩
    · have hxy : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
        mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, hxy]
      rw [← mul_add, hs_sq, show (r + z) ^ 2 + (x ^ 2 + y ^ 2) = 2 * r * (r + z) by nlinarith,
        inv_mul_cancel₀ hd_pos.ne']
    · fin_cases i
      · change (blochMat x y z *ᵥ v) 0 = (r : ℂ) * v 0
        rw [blochMat_mulVec_zero]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add]
        linear_combination -(s⁻¹ : ℂ) * hr_sqC - (s⁻¹ : ℂ) * (y : ℂ) ^ 2 * Complex.I_sq
      · change (blochMat x y z *ᵥ v) 1 = (r : ℂ) * v 1
        rw [blochMat_mulVec_one]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add]
        ring

private lemma exists_blochMat_unit_eigenvector (x y z : ℝ) :
    let r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    ∃ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖v i‖ ^ 2 = 1) ∧ blochMat x y z *ᵥ v = (r : ℂ) • v := by
  by_cases hz : 0 ≤ z
  · exact exists_blochMat_eigenvector_of_nonneg hz
  · obtain ⟨w, hw_norm, hw_eig⟩ := exists_blochMat_eigenvector_of_nonneg (x := x) (y := -y)
      (z := -z) (by linarith)
    refine ⟨![w 1, w 0], ?_, funext fun i ↦ ?_⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hw_norm ⊢
      linarith
    · have hr : Real.sqrt (x ^ 2 + (-y) ^ 2 + (-z) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
        congr 1; ring
      have h0 := congrFun hw_eig 0
      have h1 := congrFun hw_eig 1
      rw [blochMat_mulVec_zero, hr] at h0
      rw [blochMat_mulVec_one, hr] at h1
      fin_cases i
      · change (blochMat x y z *ᵥ ![w 1, w 0]) 0 = _
        rw [blochMat_mulVec_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        push_cast at h1 ⊢
        linear_combination h1
      · change (blochMat x y z *ᵥ ![w 1, w 0]) 1 = _
        rw [blochMat_mulVec_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 ⊢
        push_cast at h0 ⊢
        linear_combination h0

/-- Exact spectral ($\ell^2$ operator) norm of a single-spin operator:
$\|\mathbf{a}^\top \boldsymbol{\sigma}\| =
\sum_{k=1}^M \sqrt{(a^X_k)^2 + (a^Y_k)^2 + (a^Z_k)^2}$. -/
theorem norm_singleSpinTerm_eq_sum_siteNorm {M : ℕ} (a : SpinVec M ℝ) :
    ‖singleSpinTerm a‖ = ∑ k : Fin M, siteNorm a k := by
  have hsum : singleSpinTerm a = ∑ k : Fin M, siteOp k (blochMat (a .X k) (a .Y k) (a .Z k)) := by
    rw [singleSpinTerm, sum_pauliAxis]
    simp only [axisSingleSpinTerm, ← siteOp_pauliMat, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [blochMat, siteOp_add, siteOp_smul]
  refine le_antisymm ?_ ?_
  · rw [hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_)
    have hsq : ‖siteOp k (blochMat (a .X k) (a .Y k) (a .Z k))‖ *
        ‖siteOp k (blochMat (a .X k) (a .Y k) (a .Z k))‖ = siteNorm a k * siteNorm a k := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, siteOp_conjTranspose,
        blochMat_conjTranspose, siteOp_mul_same, blochMat_mul_self, siteOp_smul, siteOp_one,
        Matrix.l2_opNorm_smul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), ← sq, siteNorm, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg (siteOp k (blochMat (a .X k) (a .Y k) (a .Z k))), siteNorm_nonneg a k]
  · choose v hv_norm hv_eig using fun k : Fin M ↦
      exists_blochMat_unit_eigenvector (a .X k) (a .Y k) (a .Z k)
    let ψVec : (Fin M → Bool) → ℂ := fun b ↦ ∏ i : Fin M, v i (finTwoEquiv.symm (b i))
    let ψ : EuclideanSpace ℂ (Fin M → Bool) := (EuclideanSpace.equiv (Fin M → Bool) ℂ).symm ψVec
    have hψ_norm_sq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (∑ b : Fin M → Bool, ‖ψ.ofLp b‖ ^ 2) =
          ∑ b : Fin M → Bool, ∏ i : Fin M, ‖v i (finTwoEquiv.symm (b i))‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ ↦ by
          change ‖∏ i : Fin M, v i (finTwoEquiv.symm (b i))‖ ^ 2 = _
          rw [norm_prod, Finset.prod_pow]
      rw [h1, ← Fintype.prod_sum fun i b' ↦ ‖v i (finTwoEquiv.symm b')‖ ^ 2]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ ‖v i (finTwoEquiv.symm b')‖ ^ 2) (fun b'' ↦ ‖v i b''‖ ^ 2) (fun _ ↦ rfl)]
      exact hv_norm i
    have hψ_norm : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ, hψ_norm_sq]
    have hact_site : ∀ k : Fin M,
        siteOp k (blochMat (a .X k) (a .Y k) (a .Z k)) *ᵥ ψVec = (siteNorm a k : ℂ) • ψVec := by
      intro k; rw [siteOp_eq_tensorOp, tensorOp_mulVec]; funext b
      change (∏ i : Fin M, ((if i = k then blochMat (a .X k) (a .Y k) (a .Z k) else 1) *ᵥ v i)
        (finTwoEquiv.symm (b i))) = (siteNorm a k : ℂ) * ∏ i : Fin M, v i (finTwoEquiv.symm (b i))
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk : ((if k = k then blochMat (a .X k) (a .Y k) (a .Z k) else 1) *ᵥ v k)
          (finTwoEquiv.symm (b k)) = (siteNorm a k : ℂ) * v k (finTwoEquiv.symm (b k)) := by
        simp only [↓reduceIte, hv_eig k, Pi.smul_apply, smul_eq_mul]; rfl
      have hrest : (∏ i ∈ Finset.univ.erase k,
          ((if i = k then blochMat (a .X k) (a .Y k) (a .Z k) else 1) *ᵥ v i)
            (finTwoEquiv.symm (b i))) =
          ∏ i ∈ Finset.univ.erase k, v i (finTwoEquiv.symm (b i)) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hk, hrest, mul_assoc]
    have hact : singleSpinTerm a *ᵥ ψ.ofLp = ((∑ k : Fin M, siteNorm a k : ℝ) : ℂ) • ψVec := by
      change singleSpinTerm a *ᵥ ψVec = _
      rw [hsum, Matrix.sum_mulVec]
      simp_rw [hact_site, ← Finset.sum_smul, Complex.ofReal_sum]
    have hle := Matrix.l2_opNorm_mulVec (singleSpinTerm a) ψ
    rw [hact, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ siteNorm_nonneg a k)] at hle
    simpa only [ψ, hψ_norm, mul_one] using hle

private lemma l2_opNorm_map_star {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A.map star‖ = ‖A‖ := by
  have hle : ∀ B : Matrix n n ℂ, ‖B.map star‖ ≤ ‖B‖ := fun B ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B.map star)).opNorm_le_bound
      (norm_nonneg B) fun x ↦ ?_
    let xbar : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm fun i ↦ star (x.ofLp i)
    have hxbar : ‖xbar‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖star (x.ofLp i)‖ ^ 2 = ‖x.ofLp i‖ ^ 2; rw [norm_star]
    have hvec : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B.map star) x‖ =
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B xbar‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconj : (∑ j : n, B.map star i j * x.ofLp j) =
            star (∑ j : n, B i j * xbar.ofLp j) := by
          simp only [Matrix.map_apply, star_sum, star_mul']
          exact Finset.sum_congr rfl fun j _ ↦ by simp [xbar, mul_comm]
        rw [hconj, norm_star]
    rw [hvec, ← hxbar]; exact B.l2_opNorm_mulVec xbar
  refine le_antisymm (hle A) ?_
  have hinv : (A.map star).map star = A := by ext i j; simp
  simpa only [hinv] using hle (A.map star)

private lemma pauliY_timeReversal (α : PauliAxis) :
    pauliMat .Y * (pauliMat α).map star * (pauliMat .Y)ᴴ = -pauliMat α := by
  cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma map_star_add {n : Type*} (A B : Matrix n n ℂ) :
    (A + B).map star = A.map star + B.map star := by ext i j; simp

private lemma map_star_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    (∑ i ∈ s, f i).map star = ∑ i ∈ s, (f i).map star := by ext a b; simp [Matrix.sum_apply]

private lemma map_star_mul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (A * B).map star = A.map star * B.map star := by ext a b; simp [Matrix.mul_apply]

private lemma tensorOp_map_star {M : ℕ} (A : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A).map star = tensorOp (fun i ↦ (A i).map star) := by
  ext a b; simp only [Matrix.map_apply, tensorOp_apply, RCLike.star_def, map_prod]

/-- Time-reversal decoupling bound: for any spin vector $\mathbf{a}$ and any interaction tensor
$\mathcal{C}$, $\|\mathbf{a}^\top \boldsymbol{\sigma}\| \le
\|\mathbf{a}^\top \boldsymbol{\sigma} + \mathcal{H}_{\mathrm{in}}\|$. -/
theorem norm_singleSpinTerm_le_norm_fullHam {M : ℕ} (a : SpinVec M ℝ)
    (C : InteractionTensor M) :
    ‖singleSpinTerm a‖ ≤ ‖singleSpinTerm a + interactionHam C‖ := by
  let U : Matrix.unitaryGroup (Fin M → Bool) ℂ :=
    ⟨tensorOp (fun _ : Fin M ↦ pauliMat .Y),
      tensorOp_mem_unitaryGroup fun _ ↦ pauliMat_mem_unitaryGroup .Y⟩
  let T : QubitMat M → QubitMat M := fun A ↦ (U : QubitMat M) * A.map star * (U : QubitMat M)ᴴ
  have hU_mul : (U : QubitMat M)ᴴ * (U : QubitMat M) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hT_add : ∀ A B, T (A + B) = T A + T B := fun A B ↦ by
    simp only [T, map_star_add, Matrix.mul_add, Matrix.add_mul]
  have hT_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → QubitMat M),
      T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := fun s f ↦ by
    simp only [T, map_star_sum, Finset.mul_sum, Finset.sum_mul]
  have hT_smul : ∀ (r : ℝ) (A : QubitMat M), T ((r : ℂ) • A) = (r : ℂ) • T A := fun r A ↦ by
    have hmap : ((r : ℂ) • A).map star = (r : ℂ) • A.map star := by ext i j; simp
    simp only [T, hmap, Matrix.mul_smul, Matrix.smul_mul]
  have hT_mul : ∀ A B, T (A * B) = T A * T B := fun A B ↦ by
    simp only [T, map_star_mul]
    calc
      (U : QubitMat M) * (A.map star * B.map star) * (U : QubitMat M)ᴴ
          = (U : QubitMat M) * A.map star * ((U : QubitMat M)ᴴ * (U : QubitMat M)) *
              B.map star * (U : QubitMat M)ᴴ := by rw [hU_mul]; simp [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hT_pauli : ∀ α k, T (pauliSite M α k) = -pauliSite M α k := fun α k ↦ by
    rw [← siteOp_pauliMat]
    simp only [T, U, siteOp_eq_tensorOp, tensorOp_map_star, tensorOp_conjTranspose, tensorOp_mul]
    have hfun : (fun i : Fin M ↦
        pauliMat .Y * (if i = k then pauliMat α else 1).map star * (pauliMat .Y)ᴴ) =
        fun i : Fin M ↦ if i = k then -pauliMat α else 1 := funext fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, pauliY_timeReversal]
      · simp only [hik, ↓reduceIte]
        have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
          ext p q; by_cases hpq : p = q
          · subst hpq; simp
          · simp [hpq]
        rw [hone, Matrix.mul_one, pauliMat_conjTranspose, pauliMat_mul_self]
    rw [hfun, ← siteOp_eq_tensorOp, siteOp_neg]; rfl
  have hT_single : T (singleSpinTerm a) = -singleSpinTerm a := by
    rw [singleSpinTerm, hT_sum]
    simp only [axisSingleSpinTerm, hT_sum, hT_smul, hT_pauli, smul_neg, Finset.sum_neg_distrib]
  have hT_inter : T (interactionHam C) = interactionHam C := by
    rw [interactionHam, hT_smul, interactionOp]
    congr 1; simp only [hT_sum, hT_smul, hT_mul, hT_pauli, neg_mul_neg]
  let H := singleSpinTerm a + interactionHam C
  have hdiff : H - T H = (2 : ℂ) • singleSpinTerm a := by
    change (singleSpinTerm a + interactionHam C) - T (singleSpinTerm a + interactionHam C) = _
    rw [hT_add, hT_single, hT_inter, two_smul]; abel
  have hnorm_TH : ‖T H‖ = ‖H‖ := by
    rw [Matrix.l2_opNorm_unitary_conj U (H.map star), l2_opNorm_map_star]
  have htri : 2 * ‖singleSpinTerm a‖ ≤ ‖H‖ + ‖T H‖ := by
    calc
      2 * ‖singleSpinTerm a‖ = ‖(2 : ℂ) • singleSpinTerm a‖ := by
        rw [norm_smul, Complex.norm_ofNat]
      _ = ‖H - T H‖ := by rw [hdiff]
      _ ≤ ‖H‖ + ‖T H‖ := norm_sub_le H (T H)
  linarith

/-- Lower bound relating the sum of sitewise control magnitudes to the full Hamiltonian norm:
$\sum_{k=1}^M \sqrt{(e^X_k(t))^2 + (e^Y_k(t))^2 + (e^Z_k(t))^2} \le \|\mathcal{H}(t)\|$. -/
theorem sum_siteNorm_le_norm_fullHam {M : ℕ} (e : ℝ → SpinVec M ℝ)
    (C : InteractionTensor M) (t : ℝ) :
    ∑ k : Fin M, siteNorm (e t) k ≤ ‖fullHam e C t‖ := by
  rw [← norm_singleSpinTerm_eq_sum_siteNorm (e t)]
  exact norm_singleSpinTerm_le_norm_fullHam (e t) C

/-! #### Diagonal-Pinching Axis Spectral Bounds -/

private lemma pauliSite_Z_isDiag {M : ℕ} (k : Fin M) {a b : Fin M → Bool} (hab : a ≠ b) :
    pauliSite M .Z k a b = 0 := by
  rw [← siteOp_pauliMat, siteOp_apply_eq_ite]
  split_ifs with h
  · have hne : finTwoEquiv.symm (a k) ≠ finTwoEquiv.symm (b k) :=
      finTwoEquiv.symm.injective.ne fun heq ↦ hab <| funext fun i ↦
        if hik : i = k then hik ▸ heq else h i hik
    have h01 : ∀ p q : Fin 2, p ≠ q → pauliMat .Z p q = 0 := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> simp at hpq ⊢
    exact h01 _ _ hne
  · rfl

private lemma pauliSite_Z_mul_isDiag {M : ℕ} (j k : Fin M) {a b : Fin M → Bool} (hab : a ≠ b) :
    (pauliSite M .Z j * pauliSite M .Z k) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hax : a = x
  · subst hax; rw [pauliSite_Z_isDiag k hab, mul_zero]
  · rw [pauliSite_Z_isDiag j hax, zero_mul]

private lemma pauliMat_diag_zero_of_ne_Z {α : PauliAxis} (hα : α ≠ .Z) (i : Fin 2) :
    pauliMat α i i = 0 := by
  cases α <;> (try exact absurd rfl hα) <;> fin_cases i <;> simp

private lemma pauliSite_diag_zero_of_ne_Z {M : ℕ} {α : PauliAxis} (hα : α ≠ .Z) (k : Fin M)
    (a : Fin M → Bool) : pauliSite M α k a a = 0 := by
  rw [← siteOp_pauliMat, siteOp_apply_eq_ite]; simp [pauliMat_diag_zero_of_ne_Z hα]

private lemma pauliSite_mul_diag_zero_of_ne_ZZ {M : ℕ} {α β : PauliAxis}
    (hαβ : α ≠ .Z ∨ β ≠ .Z) {j k : Fin M} (hjk : j ≠ k) (a : Fin M → Bool) :
    (pauliSite M α j * pauliSite M β k) a a = 0 := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, siteOp_eq_tensorOp, siteOp_eq_tensorOp, tensorOp_mul,
    tensorOp_apply]
  rcases hαβ with hα | hβ
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjk, pauliMat_diag_zero_of_ne_Z hα])
  · exact Finset.prod_eq_zero (Finset.mem_univ k)
      (by simp [hjk.symm, pauliMat_diag_zero_of_ne_Z hβ])

private lemma norm_axisCombo_Z_le {M : ℕ} (a : SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (c : ℂ) :
    ‖axisSingleSpinTerm .Z (a .Z) + c • axisInteractionOp .Z C‖ ≤
      ‖singleSpinTerm a + c • interactionOp C‖ := by
  let D : QubitMat M := axisSingleSpinTerm .Z (a .Z) + c • axisInteractionOp .Z C
  let A : QubitMat M := singleSpinTerm a + c • interactionOp C
  have hD_diag : D = Matrix.diagonal (Matrix.diag A) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq, Matrix.diag_apply]
      have hsingle : (singleSpinTerm a) x x = (axisSingleSpinTerm .Z (a .Z)) x x := by
        rw [singleSpinTerm, sum_pauliAxis]
        simp only [Matrix.add_apply, axisSingleSpinTerm, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, pauliSite_diag_zero_of_ne_Z (by decide : PauliAxis.X ≠ .Z),
          pauliSite_diag_zero_of_ne_Z (by decide : PauliAxis.Y ≠ .Z), mul_zero,
          Finset.sum_const_zero, zero_add]
      have hinter : (interactionOp C) x x = (axisInteractionOp .Z C) x x := by
        rw [interactionOp, Matrix.sum_apply, Finset.sum_eq_single PauliAxis.Z]
        · rw [Matrix.sum_apply, Finset.sum_eq_single PauliAxis.Z]
          · rfl
          · intro β _ hβ
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hjk : j = k
            · subst hjk; simp [hC .Z β j]
            · rw [pauliSite_mul_diag_zero_of_ne_ZZ (Or.inr hβ) hjk, mul_zero]
          · intro hZ; exact absurd (Finset.mem_univ _) hZ
        · intro α _ hα
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk; simp [hC α β j]
          · rw [pauliSite_mul_diag_zero_of_ne_ZZ (Or.inl hα) hjk, mul_zero]
        · intro hZ; exact absurd (Finset.mem_univ _) hZ
      simp only [D, A, Matrix.add_apply, Matrix.smul_apply, hsingle, hinter]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      simp only [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, axisSingleSpinTerm,
        axisInteractionOp, Matrix.sum_apply]
      have h1 : (∑ k : Fin M, (a .Z k : ℂ) * pauliSite M .Z k x y) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [pauliSite_Z_isDiag k hxy, mul_zero]
      have h2 : (∑ j : Fin M, ∑ k : Fin M,
          (C .Z .Z j k : ℂ) * (pauliSite M .Z j * pauliSite M .Z k) x y) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          rw [pauliSite_Z_mul_isDiag j k hxy, mul_zero]
      rw [h1, h2, mul_zero, add_zero]
  change ‖D‖ ≤ ‖A‖
  rw [hD_diag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun x ↦
    Matrix.norm_apply_le_l2_opNorm A x x

private def pauliCycle : PauliAxis ≃ PauliAxis where
  toFun | .X => .Y | .Y => .Z | .Z => .X
  invFun | .X => .Z | .Y => .X | .Z => .Y
  left_inv := fun | .X => rfl | .Y => rfl | .Z => rfl
  right_inv := fun | .X => rfl | .Y => rfl | .Z => rfl

private noncomputable def pauliCycleMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -Complex.I | 1, 0 => 1 | 1, 1 => Complex.I

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma pauliCycleMat_mem_unitaryGroup :
    pauliCycleMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsq := inv_sqrt_two_mul_self
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliCycleMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 2 * hsq - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination 2 * hsq - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq

private lemma pauliCycleMat_conj (α : PauliAxis) :
    pauliCycleMat * pauliMat α * pauliCycleMatᴴ = pauliMat (pauliCycle α) := by
  have hsq := inv_sqrt_two_mul_self
  cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliCycleMat, pauliCycle, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination -2 * Complex.I * hsq
  · linear_combination 2 * Complex.I * hsq
  · ring
  · linear_combination 2 * hsq - 2 * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination -2 * hsq + 2 * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination 2 * hsq - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination 2 * hsq - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq
  · linear_combination ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * Complex.I_sq

private lemma norm_axisCombo_cycle_step {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M)
    (c : ℂ) (α : PauliAxis)
    (hnext : ‖axisSingleSpinTerm (pauliCycle α) (a α) +
        c • axisInteractionOp (pauliCycle α)
          (fun β γ ↦ C (pauliCycle.symm β) (pauliCycle.symm γ))‖ ≤
      ‖singleSpinTerm (fun β ↦ a (pauliCycle.symm β)) +
        c • interactionOp (fun β γ ↦ C (pauliCycle.symm β) (pauliCycle.symm γ))‖) :
    ‖axisSingleSpinTerm α (a α) + c • axisInteractionOp α C‖ ≤
      ‖singleSpinTerm a + c • interactionOp C‖ := by
  let a' : SpinVec M ℝ := fun β ↦ a (pauliCycle.symm β)
  let C' : InteractionTensor M := fun β γ ↦ C (pauliCycle.symm β) (pauliCycle.symm γ)
  let U : Matrix.unitaryGroup (Fin M → Bool) ℂ :=
    ⟨tensorOp (fun _ : Fin M ↦ pauliCycleMat),
      tensorOp_mem_unitaryGroup fun _ ↦ pauliCycleMat_mem_unitaryGroup⟩
  have hU_mul : (U : QubitMat M)ᴴ * (U : QubitMat M) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hconj_pauli : ∀ β k,
      (U : QubitMat M) * pauliSite M β k * (U : QubitMat M)ᴴ = pauliSite M (pauliCycle β) k := by
    intro β k; rw [← siteOp_pauliMat, ← siteOp_pauliMat]
    simp only [U, siteOp_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul]
    congr 1; funext i
    by_cases hik : i = k
    · subst hik; simp [pauliCycleMat_conj]
    · simp only [hik, ↓reduceIte, Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp pauliCycleMat_mem_unitaryGroup
  have hconj_mul : ∀ A B : QubitMat M,
      (U : QubitMat M) * (A * B) * (U : QubitMat M)ᴴ =
        ((U : QubitMat M) * A * (U : QubitMat M)ᴴ) *
          ((U : QubitMat M) * B * (U : QubitMat M)ᴴ) := fun A B ↦ by
    calc
      (U : QubitMat M) * (A * B) * (U : QubitMat M)ᴴ
          = (U : QubitMat M) * A * ((U : QubitMat M)ᴴ * (U : QubitMat M)) *
              B * (U : QubitMat M)ᴴ := by rw [hU_mul]; simp [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hconj_axisSingle : ∀ β v,
      (U : QubitMat M) * axisSingleSpinTerm β v * (U : QubitMat M)ᴴ =
        axisSingleSpinTerm (pauliCycle β) v := fun β v ↦ by
    simp only [axisSingleSpinTerm, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hconj_pauli]
  have hconj_axisInter : ∀ β,
      (U : QubitMat M) * axisInteractionOp β C * (U : QubitMat M)ᴴ =
        axisInteractionOp (pauliCycle β) C' := fun β ↦ by
    simp only [axisInteractionOp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hconj_mul, hconj_pauli, C', Equiv.symm_apply_apply]
  have hconj_single :
      (U : QubitMat M) * singleSpinTerm a * (U : QubitMat M)ᴴ = singleSpinTerm a' := by
    simp only [singleSpinTerm, Finset.mul_sum, Finset.sum_mul, hconj_axisSingle]
    exact Fintype.sum_equiv pauliCycle _ _ fun β ↦ by simp [a']
  have hconj_inter :
      (U : QubitMat M) * interactionOp C * (U : QubitMat M)ᴴ = interactionOp C' := by
    simp only [interactionOp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      hconj_mul, hconj_pauli]
    refine Fintype.sum_equiv pauliCycle _ _ fun β ↦
      Fintype.sum_equiv pauliCycle _ _ fun γ ↦ by simp [C']
  rw [← Matrix.l2_opNorm_unitary_conj U (axisSingleSpinTerm α (a α) + c • axisInteractionOp α C),
    ← Matrix.l2_opNorm_unitary_conj U (singleSpinTerm a + c • interactionOp C),
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hconj_axisSingle, hconj_axisInter,
    hconj_single, hconj_inter]
  exact hnext

private lemma norm_axisCombo_le {M : ℕ} (a : SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (c : ℂ) (α : PauliAxis) :
    ‖axisSingleSpinTerm α (a α) + c • axisInteractionOp α C‖ ≤
      ‖singleSpinTerm a + c • interactionOp C‖ := by
  cases α
  · refine norm_axisCombo_cycle_step a C c .X ?_
    refine norm_axisCombo_cycle_step (fun β ↦ a (pauliCycle.symm β))
      (fun β γ ↦ C (pauliCycle.symm β) (pauliCycle.symm γ)) c .Y ?_
    exact norm_axisCombo_Z_le (fun β ↦ a (pauliCycle.symm (pauliCycle.symm β)))
      (fun β γ j ↦ hC _ _ j) c
  · refine norm_axisCombo_cycle_step a C c .Y ?_
    exact norm_axisCombo_Z_le (fun β ↦ a (pauliCycle.symm β)) (fun β γ j ↦ hC _ _ j) c
  · exact norm_axisCombo_Z_le a hC c

/-- Diagonal-pinching spectral bound for single-axis Hamiltonians:
$\|\mathcal{H}^\alpha(t)\| \le \|\mathcal{H}(t)\|$ for every axis $\alpha \in \{X, Y, Z\}$
whenever $\mathcal{C}$ is strictly pairwise. -/
theorem norm_axisHam_le_norm_fullHam {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (α : PauliAxis) (t : ℝ) :
    ‖axisHam e C α t‖ ≤ ‖fullHam e C t‖ :=
  norm_axisCombo_le (e t) hC ((1 / 2 : ℝ) : ℂ) α

/-- Diagonal-pinching spectral bound for single-axis splitting components:
$\|\Omega^\alpha(\mathbf{a}, \mathcal{C}, h)\| \le \|\Omega(\mathbf{a}, \mathcal{C}, h)\|$ for
every axis $\alpha \in \{X, Y, Z\}$ whenever $\mathcal{C}$ is strictly pairwise. -/
theorem norm_axisComponent_le_norm_commonStructure {M : ℕ} (a : SpinVec M ℝ)
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (α : PauliAxis) (h : ℝ) :
    ‖axisComponent α a C h‖ ≤ ‖commonStructure a C h‖ := by
  have hL : axisComponent α a C h =
      (-Complex.I) • (axisSingleSpinTerm α (a α) + ((h / 2 : ℝ) : ℂ) • axisInteractionOp α C) := by
    rw [axisComponent, smul_add, smul_smul]
  have hR : commonStructure a C h =
      (-Complex.I) • (singleSpinTerm a + ((h / 2 : ℝ) : ℂ) • interactionOp C) := by
    rw [commonStructure, smul_add, smul_smul]
  rw [hL, hR, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, one_mul]
  exact norm_axisCombo_le a hC ((h / 2 : ℝ) : ℂ) α

end Papers.arxiv_2312_08310
