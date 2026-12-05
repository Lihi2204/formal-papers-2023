module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Core Definitions for *The Geometry of Quantum Computing* (`arXiv:2312.14807v1`)

This module defines the shared mathematical structures and operators used across
`Papers.arxiv-2312.14807`, grounded in canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

1. **Qubits, registers, and density operators** (`QU-comp.tex` §2.1): the 1-qubit Hilbert space
   `QubitSpace`, computational basis vectors `ket0` and `ket1`, Bloch sphere parametrization
   `blochState`, multi-qubit Hilbert space `NQubitSpace n` and iterated tensor product
   `NQubitTensor n`, entanglement predicates, pure and ensemble density operators built from
   `InnerProductSpace.rankOne`, and `QuantumInformation.IsDensityOperator`.
2. **Quantum logic gates** (`QU-comp.tex` §2.2): complex Pauli gates `pauliX`,
   `QuantumInformation.pauliYMat`, `pauliZ` bridged to `QuantumInformation.pauli{X,Y,Z}Mat` and
   `TauCeti.pauli`, Hadamard matrix `hadamardMat` and basis `ketPlus`, `ketMinus` acting via
   `Matrix.toEuclideanLin`, two-qubit `cnotMat`, three-qubit `toffoliMat`, and multi-qubit
   embeddings of single-qubit `U(2)` and `CNOT` gates.
3. **Classical and quantum information geometry** (`QU-comp.tex` §3.1–§3.3): parametric discrete
   Fisher information matrix `fisherMatrixParam`, information loss `infoLoss`, covariance matrix
   `covMatrixRV`, symmetric logarithmic derivative `IsSymmetricLogDeriv`, quantum Fisher
   information `quantumFisherScalar` / `quantumFisherReal`, quantum geometric tensor
   `quantumGeometricTensor`, affine Fubini–Study Hermitian matrix `fubiniStudyAffineMatrix`, and
   Fubini–Study Kähler potential `fubiniStudyPotential`.
4. **ZX-calculus, unnormalized Hopf algebras, and `F`-Hopf algebras** (`QU-comp.tex` §4 and
   Appendix A): normalization constant `zxDiamond` ($\lozenge = \sqrt{2}$), green (`zSpider`) and
   red (`xSpider`) spiders, `AlgCoalgData`, `IsUnnormalizedBialgebra`, `UnnormalizedHopfAlgebra`,
   `IsFAlgebra`, `IsFBialgebra`, `IsFHopfAlgebra`, and `IsUnnormalizedFHopfAlgebra`.

## Main declarations

* `Papers.«arxiv-2312.14807».QubitSpace`, `ket0`, `ket1`, `blochState`
* `Papers.«arxiv-2312.14807».NQubitSpace`, `NQubitTensor`, `IsEntangled`,
  `pureDensityOp`, `ensembleDensityOp`
* `Papers.«arxiv-2312.14807».pauliX`, `pauliZ`, `hadamardMat`, `cnotMat`, `toffoliMat`
* `Papers.«arxiv-2312.14807».elementaryGateMatrices`
* `Papers.«arxiv-2312.14807».fisherMatrixParam`, `infoLoss`, `IsSymmetricLogDeriv`,
  `quantumFisherScalar`, `quantumGeometricTensor`
* `Papers.«arxiv-2312.14807».zSpider`, `xSpider`, `UnnormalizedHopfAlgebra`, `IsFAlgebra`,
  `IsFHopfAlgebra`, `IsUnnormalizedFHopfAlgebra`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §2 (`\label{overview-sec}`),
  §3 (`\label{info-sec}`), §4 (`\label{zx-sec}`), and Appendix A (`\label{apendixA}`,
  `\label{appFHopf}`).
-/

public section

namespace Papers.arxiv_2312_14807

open scoped ComplexOrder TensorProduct BigOperators

/-! ### Section 2.1: Qubits, Multi-Qubit Registers, Entanglement, and Density Operators -/

/-- The 1-qubit complex Hilbert space $\mathcal{H} = \mathbb{C}^2$ equipped with the canonical
Euclidean $\ell^2$ inner product. -/
abbrev QubitSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Computational basis state $|0\rangle \in \mathbb{C}^2$. -/
noncomputable def ket0 : QubitSpace := EuclideanSpace.single 0 1

/-- Computational basis state $|1\rangle \in \mathbb{C}^2$. -/
noncomputable def ket1 : QubitSpace := EuclideanSpace.single 1 1

lemma ket0_def : ket0 = EuclideanSpace.single 0 1 := by rfl
lemma ket1_def : ket1 = EuclideanSpace.single 1 1 := by rfl

@[simp]
lemma ket0_apply_zero : ket0 0 = 1 := by simp [ket0]

@[simp]
lemma ket0_apply_one : ket0 1 = 0 := by simp [ket0]

@[simp]
lemma ket1_apply_zero : ket1 0 = 0 := by simp [ket1]

@[simp]
lemma ket1_apply_one : ket1 1 = 1 := by simp [ket1]

/-- Computational basis state `ket0` has unit Euclidean norm. -/
@[simp]
theorem norm_ket0 : ‖ket0‖ = 1 := by rw [ket0_def]; simp

/-- Computational basis state `ket1` has unit Euclidean norm. -/
@[simp]
theorem norm_ket1 : ‖ket1‖ = 1 := by rw [ket1_def]; simp

/-- Every 1-qubit vector expands uniquely in the computational basis `ket0`, `ket1`. -/
theorem qubit_eq_ket0_add_ket1 (ψ : QubitSpace) : ψ = ψ 0 • ket0 + ψ 1 • ket1 := by
  ext i; fin_cases i <;> simp

/-- Parametric Bloch-sphere state
$e^{i\gamma}[\cos(\theta/2)|0\rangle + e^{i\varphi}\sin(\theta/2)|1\rangle]$. -/
noncomputable def blochState (γ θ φ : ℝ) : QubitSpace :=
  Complex.exp (Complex.I * γ) •
    ((Real.cos (θ / 2) : ℂ) • ket0 +
      (Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) • ket1)

lemma blochState_def (γ θ φ : ℝ) :
    blochState γ θ φ =
      Complex.exp (Complex.I * γ) •
        ((Real.cos (θ / 2) : ℂ) • ket0 +
          (Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) • ket1) := by
  rfl

@[simp]
lemma blochState_apply_zero (γ θ φ : ℝ) :
    blochState γ θ φ 0 = Complex.exp (Complex.I * γ) * Real.cos (θ / 2) := by
  simp [blochState]

@[simp]
lemma blochState_apply_one (γ θ φ : ℝ) :
    blochState γ θ φ 1 =
      Complex.exp (Complex.I * γ) * (Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) := by
  simp [blochState]

/-- The $n$-qubit Hilbert space $\mathcal{H}_n \cong \mathbb{C}^{2^n}$ indexed by bitstrings
`Fin n → Fin 2`. -/
abbrev NQubitSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → Fin 2)

/-- The iterated tensor-product model $\bigotimes_{i : \mathrm{Fin}\,n} \mathbb{C}^2$ of $n$
qubits. -/
abbrev NQubitTensor (n : ℕ) : Type := ⨂[ℂ] (_ : Fin n), QubitSpace

/-- Computational basis vector $|x_0 x_1 \dots x_{n-1}\rangle \in \mathcal{H}_n$. -/
noncomputable def nQubitBasis {n : ℕ} (x : Fin n → Fin 2) : NQubitSpace n :=
  EuclideanSpace.single x 1

lemma nQubitBasis_def {n : ℕ} (x : Fin n → Fin 2) :
    nQubitBasis x = EuclideanSpace.single x 1 := by rfl

@[simp]
lemma nQubitBasis_apply {n : ℕ} (x y : Fin n → Fin 2) :
    nQubitBasis x y = if y = x then 1 else 0 := by
  simp [nQubitBasis, eq_comm]

private lemma prod_update_apply {n : ℕ} [DecidableEq (Fin n)] (u : Fin n → QubitSpace)
    (i : Fin n) (v : QubitSpace) (x : Fin n → Fin 2) :
    (∏ j : Fin n, Function.update u i v j (x j)) =
      v (x i) * ∏ j ∈ Finset.univ.erase i, u j (x j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Canonical multilinear map sending $(u_0, \dots, u_{n-1})$ to the product state
$\sum_x (\prod_i u_i(x_i)) |x\rangle \in \mathcal{H}_n$. -/
noncomputable def productStateMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n ↦ QubitSpace) (NQubitSpace n) where
  toFun u := ∑ x : Fin n → Fin 2, (∏ i : Fin n, u i (x i)) • nQubitBasis x
  map_update_add' u i v w := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← add_smul, prod_update_apply, prod_update_apply, prod_update_apply, PiLp.add_apply,
      add_mul]
  map_update_smul' u i c v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul, prod_update_apply, prod_update_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply]

/-- Canonical linear map from the $n$-fold tensor product $\bigotimes_{i=1}^n \mathbb{C}^2$ to
$\mathcal{H}_n = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,n \to \mathrm{Fin}\,2)$. -/
noncomputable def nQubitTensorToSpace (n : ℕ) : NQubitTensor n →ₗ[ℂ] NQubitSpace n :=
  PiTensorProduct.lift (productStateMultilinear n)

@[simp]
lemma nQubitTensorToSpace_tprod {n : ℕ} (u : Fin n → QubitSpace) (x : Fin n → Fin 2) :
    nQubitTensorToSpace n (PiTensorProduct.tprod ℂ u) x = ∏ i : Fin n, u i (x i) := by
  simp [nQubitTensorToSpace, productStateMultilinear]

/-- A vector in $\bigotimes_{i=1}^n \mathbb{C}^2$ is entangled if it is not a decomposable pure
tensor $u_1 \otimes \dots \otimes u_n$. -/
def IsEntangledTensor {n : ℕ} (ψ : NQubitTensor n) : Prop :=
  ¬ ∃ u : Fin n → QubitSpace, ψ = PiTensorProduct.tprod ℂ u

@[simp]
lemma isEntangledTensor_iff {n : ℕ} (ψ : NQubitTensor n) :
    IsEntangledTensor ψ ↔ ¬ ∃ u : Fin n → QubitSpace, ψ = PiTensorProduct.tprod ℂ u := by
  rfl

/-- Coordinate characterization of entanglement in `NQubitSpace n`. -/
def IsEntangled {n : ℕ} (ψ : NQubitSpace n) : Prop :=
  ¬ ∃ u : Fin n → QubitSpace, ∀ x : Fin n → Fin 2, ψ x = ∏ i : Fin n, u i (x i)

@[simp]
lemma isEntangled_iff {n : ℕ} (ψ : NQubitSpace n) :
    IsEntangled ψ ↔
      ¬ ∃ u : Fin n → QubitSpace, ∀ x : Fin n → Fin 2, ψ x = ∏ i : Fin n, u i (x i) := by
  rfl

/-- Pure-state density operator $\rho_\psi = |\psi\rangle\langle\psi|$ built from Mathlib's
`InnerProductSpace.rankOne`. -/
noncomputable def pureDensityOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H) : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H)

lemma pureDensityOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    pureDensityOp ψ = (InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) := by
  rfl

@[simp]
lemma pureDensityOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ v : H) :
    pureDensityOp ψ v = inner ℂ ψ v • ψ := by
  rfl

/-- Mixed-state ensemble density operator $\rho = \sum_s p_s |\psi_s\rangle\langle\psi_s|$. -/
noncomputable def ensembleDensityOp {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (p : ι → ℝ) (ψ : ι → H) : H →ₗ[ℂ] H :=
  ∑ s : ι, (p s : ℂ) • (InnerProductSpace.rankOne ℂ (ψ s) (ψ s) : H →ₗ[ℂ] H)

lemma ensembleDensityOp_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (p : ι → ℝ) (ψ : ι → H) :
    ensembleDensityOp p ψ =
      ∑ s : ι, (p s : ℂ) • (InnerProductSpace.rankOne ℂ (ψ s) (ψ s) : H →ₗ[ℂ] H) := by
  rfl

@[simp]
lemma ensembleDensityOp_apply {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (p : ι → ℝ) (ψ : ι → H) (v : H) :
    ensembleDensityOp p ψ v = ∑ s : ι, ((p s : ℂ) * inner ℂ (ψ s) v) • ψ s := by
  simp only [ensembleDensityOp, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, smul_smul]

/-! ### Section 2.2: Elementary Quantum Logic Gates and Multi-Qubit Universality -/

/-- Complex Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ lifted from
`QuantumInformation.pauliXMat`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliXMat.map Complex.ofReal

/-- Complex Pauli $Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ lifted from
`QuantumInformation.pauliZMat`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliZMat.map Complex.ofReal

/-- Hadamard matrix $H = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1

lemma pauliX_def : pauliX = QuantumInformation.pauliXMat.map Complex.ofReal := by rfl

lemma pauliZ_def : pauliZ = QuantumInformation.pauliZMat.map Complex.ofReal := by rfl

lemma hadamardMat_def :
    hadamardMat = ((Real.sqrt 2 : ℂ)⁻¹) •
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1 := by
  rfl

@[simp]
lemma pauliX_apply (i j : Fin 2) : pauliX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliX_def]

@[simp]
lemma pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

/-- Bridge identifying `pauliX` with the first basis value of `TauCeti.pauli`. -/
theorem pauliX_eq_tauCeti_pauli : pauliX = TauCeti.pauli (Pi.single 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Bridge identifying `QuantumInformation.pauliYMat` with the second basis value of
`TauCeti.pauli`. -/
theorem pauliYMat_eq_tauCeti_pauli :
    QuantumInformation.pauliYMat = TauCeti.pauli (Pi.single 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Bridge identifying `pauliZ` with the third basis value of `TauCeti.pauli`. -/
theorem pauliZ_eq_tauCeti_pauli : pauliZ = TauCeti.pauli (Pi.single 2 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

@[simp]
lemma hadamardMat_apply (i j : Fin 2) :
    hadamardMat i j =
      (Real.sqrt 2 : ℂ)⁻¹ * (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1) := by
  rfl

/-- Hadamard basis state $|+\rangle = H|0\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$. -/
noncomputable def ketPlus : QubitSpace := Matrix.toEuclideanLin hadamardMat ket0

/-- Hadamard basis state $|-\rangle = H|1\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$. -/
noncomputable def ketMinus : QubitSpace := Matrix.toEuclideanLin hadamardMat ket1

lemma ketPlus_def : ketPlus = Matrix.toEuclideanLin hadamardMat ket0 := by rfl
lemma ketMinus_def : ketMinus = Matrix.toEuclideanLin hadamardMat ket1 := by rfl

/-- Controlled-NOT matrix on `Fin 2 × Fin 2` mapping $|x, y\rangle \mapsto |x, x + y\rangle$. -/
def cnotMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0

@[simp]
lemma cnotMat_apply (p q : Fin 2 × Fin 2) :
    cnotMat p q = if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0 := by rfl

/-- Controlled-controlled-NOT (Toffoli / CCNOT) matrix on `Fin 2 × Fin 2 × Fin 2` mapping
$|x, y, z\rangle \mapsto |x, y, z + x \cdot y\rangle$. -/
def toffoliMat : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 + q.1 * q.2.1 then 1 else 0

@[simp]
lemma toffoliMat_apply (p q : Fin 2 × Fin 2 × Fin 2) :
    toffoliMat p q =
      if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 + q.1 * q.2.1 then 1 else 0 := by
  rfl

/-- Embedding of a single-qubit matrix $M \in M_2(\mathbb{C})$ acting on wire `k : Fin n` and as
the identity on all other wires of an $n$-qubit register. -/
def singleQubitMatOn {n : ℕ} (k : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦
    if ∀ j : Fin n, j ≠ k → x j = y j then M (x k) (y k) else 0

@[simp]
lemma singleQubitMatOn_apply {n : ℕ} (k : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin n → Fin 2) :
    singleQubitMatOn k M x y =
      if ∀ j : Fin n, j ≠ k → x j = y j then M (x k) (y k) else 0 := by
  rfl

/-- Two-qubit CNOT matrix embedded on control wire `c` and target wire `t` (`c ≠ t`) of an
$n$-qubit register, mapping $|y\rangle \mapsto |\mathrm{update}\,y\,t\,(y\,c + y\,t)\rangle$. -/
def cnotMatOn {n : ℕ} (c t : Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x = Function.update y t (y c + y t) then 1 else 0

@[simp]
lemma cnotMatOn_apply {n : ℕ} (c t : Fin n) (x y : Fin n → Fin 2) :
    cnotMatOn c t x y = if x = Function.update y t (y c + y t) then 1 else 0 := by
  rfl

/-- The generating set of elementary $n$-qubit unitary matrices consisting of all single-qubit
$U(2)$ gates on any wire $k$ together with all two-qubit CNOT gates on distinct wires $c \ne t$. -/
def elementaryGateMatrices (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {G | (∃ (k : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ), G = singleQubitMatOn k U.1) ∨
       (∃ c t : Fin n, c ≠ t ∧ G = cnotMatOn c t)}

@[simp]
lemma mem_elementaryGateMatrices_iff {n : ℕ}
    {G : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} :
    G ∈ elementaryGateMatrices n ↔
      (∃ (k : Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ), G = singleQubitMatOn k U.1) ∨
      (∃ c t : Fin n, c ≠ t ∧ G = cnotMatOn c t) := by
  rfl

/-! ### Section 3: Classical and Quantum Information Geometry and Quantum Geometric Tensor -/

/-- Information loss $I_\omega(\theta) = -\log p_\omega(\theta)$. -/
noncomputable def infoLoss {E Ω : Type*} (p : E → Ω → ℝ) (θ : E) (ω : Ω) : ℝ :=
  -Real.log (p θ ω)

lemma infoLoss_def {E Ω : Type*} (p : E → Ω → ℝ) (θ : E) (ω : Ω) :
    infoLoss p θ ω = -Real.log (p θ ω) := by rfl

@[simp]
lemma infoLoss_apply {E Ω : Type*} (p : E → Ω → ℝ) (θ : E) (ω : Ω) :
    infoLoss p θ ω = -Real.log (p θ ω) := by rfl

/-- Discrete classical Fisher information matrix
$F_{ij}(\theta) = \sum_\omega p_\omega(\theta) (\partial_{\theta_i}\log p_\omega(\theta))
(\partial_{\theta_j}\log p_\omega(\theta))$. -/
noncomputable def fisherMatrixParam {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ ω : Ω, p θ ω *
      fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) *
      fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single j 1)

@[simp]
lemma fisherMatrixParam_apply {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fisherMatrixParam p θ i j =
      ∑ ω : Ω, p θ ω *
        fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) *
        fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single j 1) := by
  rfl

/-- Discrete covariance matrix $\mathrm{Cov}_p(X)_{ij} =
\mathbb{E}_p[(X_i - \mathbb{E}_p[X_i])(X_j - \mathbb{E}_p[X_j])]$ of an $\mathbb{R}^n$-valued
random vector $X$ under weights $p$. -/
def covMatrixRV {n : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ ω : Ω, p ω *
      (X ω i - ∑ ω' : Ω, p ω' * X ω' i) *
      (X ω j - ∑ ω' : Ω, p ω' * X ω' j)

@[simp]
lemma covMatrixRV_apply {n : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Fin n → ℝ)
    (i j : Fin n) :
    covMatrixRV p X i j =
      ∑ ω : Ω, p ω *
        (X ω i - ∑ ω' : Ω, p ω' * X ω' i) *
        (X ω j - ∑ ω' : Ω, p ω' * X ω' j) := by
  rfl

/-- Implicit Lyapunov relation defining a symmetric logarithmic derivative $L$ of a density
operator $\rho$ with derivative $d\rho$: $d\rho = \frac{1}{2}(L\rho + \rho L)$. -/
def IsSymmetricLogDeriv {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ dρ L : H →ₗ[ℂ] H) : Prop :=
  dρ = ((2 : ℂ)⁻¹) • (L ∘ₗ ρ + ρ ∘ₗ L)

@[simp]
lemma isSymmetricLogDeriv_iff {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ dρ L : H →ₗ[ℂ] H) :
    IsSymmetricLogDeriv ρ dρ L ↔ dρ = ((2 : ℂ)⁻¹) • (L ∘ₗ ρ + ρ ∘ₗ L) := by
  rfl

/-- Quantum Fisher information $F_Q = \mathrm{tr}[\rho L^2]$. -/
noncomputable def quantumFisherScalar {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ L : H →ₗ[ℂ] H) : ℂ :=
  LinearMap.trace ℂ H (ρ ∘ₗ L ∘ₗ L)

lemma quantumFisherScalar_def {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ L : H →ₗ[ℂ] H) :
    quantumFisherScalar ρ L = LinearMap.trace ℂ H (ρ ∘ₗ L ∘ₗ L) := by
  rfl

/-- Real-valued quantum Fisher information $\mathrm{Re}\,\mathrm{tr}[\rho L^2]$. -/
noncomputable def quantumFisherReal {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ L : H →ₗ[ℂ] H) : ℝ :=
  (quantumFisherScalar ρ L).re

lemma quantumFisherReal_def {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ L : H →ₗ[ℂ] H) :
    quantumFisherReal ρ L = (quantumFisherScalar ρ L).re := by
  rfl

/-- Quantum Geometric Tensor
$Q_\psi(d\psi_1, d\psi_2) =
\frac{\langle d\psi_1 \mid d\psi_2 \rangle}{\langle \psi \mid \psi \rangle} -
\frac{\langle d\psi_1 \mid \psi \rangle \langle \psi \mid d\psi_2 \rangle}
{\langle \psi \mid \psi \rangle^2}$
for a nonzero vector $\psi \in \mathcal{H}$. -/
noncomputable def quantumGeometricTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ dψ₁ dψ₂ : H) : ℂ :=
  inner ℂ dψ₁ dψ₂ / inner ℂ ψ ψ - (inner ℂ dψ₁ ψ * inner ℂ ψ dψ₂) / inner ℂ ψ ψ ^ 2

lemma quantumGeometricTensor_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ dψ₁ dψ₂ : H) :
    quantumGeometricTensor ψ dψ₁ dψ₂ =
      inner ℂ dψ₁ dψ₂ / inner ℂ ψ ψ -
        (inner ℂ dψ₁ ψ * inner ℂ ψ dψ₂) / inner ℂ ψ ψ ^ 2 := by
  rfl

/-- Hermitian matrix $(g_{i\bar j}(z))$ of the Fubini–Study metric in inhomogeneous coordinates on
$\mathbf{P}^N(\mathbb{C})$:
$g_{i\bar j}(z) = \frac{(1 + \|z\|^2)\delta_{ij} - \bar z_i z_j}{(1 + \|z\|^2)^2}$. -/
noncomputable def fubiniStudyAffineMatrix {N : ℕ} (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (((1 + ∑ k : Fin N, ‖z k‖ ^ 2 : ℝ) : ℂ) * (if i = j then 1 else 0) -
      starRingEnd ℂ (z i) * z j) /
      ((1 + ∑ k : Fin N, ‖z k‖ ^ 2 : ℝ) : ℂ) ^ 2

@[simp]
lemma fubiniStudyAffineMatrix_apply {N : ℕ} (z : Fin N → ℂ) (i j : Fin N) :
    fubiniStudyAffineMatrix z i j =
      (((1 + ∑ k : Fin N, ‖z k‖ ^ 2 : ℝ) : ℂ) * (if i = j then 1 else 0) -
        starRingEnd ℂ (z i) * z j) /
        ((1 + ∑ k : Fin N, ‖z k‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  rfl

/-- Local Kähler potential $K(z) = \log(1 + \sum_{k=1}^N |z_k|^2)$ of the Fubini–Study metric on
the standard affine chart. -/
noncomputable def fubiniStudyPotential {N : ℕ} (z : Fin N → ℂ) : ℝ :=
  Real.log (1 + ∑ k : Fin N, ‖z k‖ ^ 2)

lemma fubiniStudyPotential_def {N : ℕ} (z : Fin N → ℂ) :
    fubiniStudyPotential z = Real.log (1 + ∑ k : Fin N, ‖z k‖ ^ 2) := by
  rfl

/-! ### Section 4 & Appendix A: ZX Spiders, Unnormalized Hopf Algebras, and `F`-Hopf Algebras -/

/-- The ZX normalization constant $\lozenge = \sqrt{2} \in \mathbb{C}$. -/
noncomputable def zxDiamond : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma zxDiamond_def : zxDiamond = ((Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- All-zeros computational state $|0\dots 0\rangle \in \mathcal{H}_n$. -/
noncomputable def allZeroVec (n : ℕ) : NQubitSpace n :=
  nQubitBasis (fun _ ↦ 0)

/-- All-ones computational state $|1\dots 1\rangle \in \mathcal{H}_n$. -/
noncomputable def allOneVec (n : ℕ) : NQubitSpace n :=
  nQubitBasis (fun _ ↦ 1)

/-- All-plus Hadamard state $|+\dots +\rangle = 2^{-n/2}\sum_x |x\rangle \in \mathcal{H}_n$. -/
noncomputable def allPlusVec (n : ℕ) : NQubitSpace n :=
  (((Real.sqrt 2 : ℂ)⁻¹) ^ n) • ∑ x : Fin n → Fin 2, nQubitBasis x

/-- All-minus Hadamard state
$|-\dots -\rangle = 2^{-n/2}\sum_x (-1)^{\sum_i x_i} |x\rangle \in \mathcal{H}_n$. -/
noncomputable def allMinusVec (n : ℕ) : NQubitSpace n :=
  (((Real.sqrt 2 : ℂ)⁻¹) ^ n) •
    ∑ x : Fin n → Fin 2, ((-1 : ℂ) ^ (∑ i : Fin n, (x i).val)) • nQubitBasis x

lemma allZeroVec_def (n : ℕ) : allZeroVec n = nQubitBasis (fun _ ↦ 0) := by rfl
lemma allOneVec_def (n : ℕ) : allOneVec n = nQubitBasis (fun _ ↦ 1) := by rfl
lemma allPlusVec_def (n : ℕ) :
    allPlusVec n = (((Real.sqrt 2 : ℂ)⁻¹) ^ n) • ∑ x : Fin n → Fin 2, nQubitBasis x := by
  rfl
lemma allMinusVec_def (n : ℕ) :
    allMinusVec n =
      (((Real.sqrt 2 : ℂ)⁻¹) ^ n) •
        ∑ x : Fin n → Fin 2, ((-1 : ℂ) ^ (∑ i : Fin n, (x i).val)) • nQubitBasis x := by
  rfl

/-- Green ($Z$) spider $Z_n^m(\alpha) : \mathcal{H}_n \to \mathcal{H}_m$ with phase
$\alpha \in \mathbb{R}$, mapping $v \mapsto \langle 0^{\otimes n}, v\rangle |0^{\otimes m}\rangle +
e^{i\alpha}\langle 1^{\otimes n}, v\rangle |1^{\otimes m}\rangle$. -/
noncomputable def zSpider (n m : ℕ) (α : ℝ) : NQubitSpace n →ₗ[ℂ] NQubitSpace m :=
  (InnerProductSpace.rankOne ℂ (allZeroVec m) (allZeroVec n) : NQubitSpace n →ₗ[ℂ] NQubitSpace m) +
    Complex.exp (Complex.I * α) •
      (InnerProductSpace.rankOne ℂ (allOneVec m) (allOneVec n) : NQubitSpace n →ₗ[ℂ] NQubitSpace m)

/-- Red ($X$) spider $X_n^m(\alpha) : \mathcal{H}_n \to \mathcal{H}_m$ with phase
$\alpha \in \mathbb{R}$, mapping $v \mapsto \langle +^{\otimes n}, v\rangle |+^{\otimes m}\rangle +
e^{i\alpha}\langle -^{\otimes n}, v\rangle |-^{\otimes m}\rangle$. -/
noncomputable def xSpider (n m : ℕ) (α : ℝ) : NQubitSpace n →ₗ[ℂ] NQubitSpace m :=
  (InnerProductSpace.rankOne ℂ (allPlusVec m) (allPlusVec n) : NQubitSpace n →ₗ[ℂ] NQubitSpace m) +
    Complex.exp (Complex.I * α) •
      (InnerProductSpace.rankOne ℂ (allMinusVec m) (allMinusVec n) :
        NQubitSpace n →ₗ[ℂ] NQubitSpace m)

@[simp]
lemma zSpider_apply (n m : ℕ) (α : ℝ) (v : NQubitSpace n) :
    zSpider n m α v =
      inner ℂ (allZeroVec n) v • allZeroVec m +
        (Complex.exp (Complex.I * α) * inner ℂ (allOneVec n) v) • allOneVec m := by
  simp [zSpider, smul_smul]

@[simp]
lemma xSpider_apply (n m : ℕ) (α : ℝ) (v : NQubitSpace n) :
    xSpider n m α v =
      inner ℂ (allPlusVec n) v • allPlusVec m +
        (Complex.exp (Complex.I * α) * inner ℂ (allMinusVec n) v) • allMinusVec m := by
  simp [xSpider, smul_smul]

/-- Bundled linear operations $(m, \eta, \Delta, \varepsilon)$ on a $k$-module $A$ allowing
multiple distinct algebra and coalgebra structures (such as the red and green spiders) to coexist
on the same underlying vector space $A$. -/
structure AlgCoalgData (k : Type*) (A : Type*) [CommSemiring k] [AddCommMonoid A] [Module k A] where
  /-- Multiplication map $m : A \otimes_k A \to A$. -/
  mul : A ⊗[k] A →ₗ[k] A
  /-- Unit map $\eta : k \to A$. -/
  unit : k →ₗ[k] A
  /-- Comultiplication map $\Delta : A \to A \otimes_k A$. -/
  comul : A →ₗ[k] A ⊗[k] A
  /-- Counit map $\varepsilon : A \to k$. -/
  counit : A →ₗ[k] k

/-- Associative unital algebra axioms for `(mul, unit)`. -/
structure IsAssocUnitalAlg {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (mul : A ⊗[k] A →ₗ[k] A) (unit : k →ₗ[k] A) : Prop where
  /-- Associativity $m \circ (m \otimes \mathrm{id}) = m \circ (\mathrm{id} \otimes m)$. -/
  mul_assoc : ∀ x y z : A, mul (mul (x ⊗ₜ[k] y) ⊗ₜ[k] z) = mul (x ⊗ₜ[k] mul (y ⊗ₜ[k] z))
  /-- Left unitality $m(\eta(1) \otimes x) = x$. -/
  one_mul : ∀ x : A, mul (unit 1 ⊗ₜ[k] x) = x
  /-- Right unitality $m(x \otimes \eta(1)) = x$. -/
  mul_one : ∀ x : A, mul (x ⊗ₜ[k] unit 1) = x

/-- Coassociative counital coalgebra axioms for `(comul, counit)`. -/
structure IsCoassocCounitalCoalg {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (comul : A →ₗ[k] A ⊗[k] A) (counit : A →ₗ[k] k) : Prop where
  /-- Coassociativity $\mathrm{assoc} \circ (\Delta \otimes \mathrm{id}) \circ \Delta =
  (\mathrm{id} \otimes \Delta) \circ \Delta$. -/
  coassoc :
    TensorProduct.assoc k A A A ∘ₗ comul.rTensor A ∘ₗ comul = comul.lTensor A ∘ₗ comul
  /-- Left counitality $(\varepsilon \otimes \mathrm{id}) \circ \Delta = 1 \otimes -$. -/
  counit_left : counit.rTensor A ∘ₗ comul = TensorProduct.mk k k A 1
  /-- Right counitality $(\mathrm{id} \otimes \varepsilon) \circ \Delta = - \otimes 1$. -/
  counit_right : counit.lTensor A ∘ₗ comul = (TensorProduct.mk k A k).flip 1

/-- Unnormalized bialgebra axioms with nonzero scalar $\lozenge \in k$:
1. $\lozenge \, \Delta(\eta(1)) = \eta(1) \otimes \eta(1)$,
2. $\Delta(m(x \otimes y)) = \lozenge \, (m \otimes m)
   ((\mathrm{id} \otimes \tau \otimes \mathrm{id})(\Delta(x) \otimes \Delta(y)))$,
3. $\varepsilon(\eta(1)) = \lozenge$,
4. $\lozenge \, \varepsilon(m(x \otimes y)) = \varepsilon(x)\varepsilon(y)$. -/
structure IsUnnormalizedBialgebra {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) (diamond : k) : Prop where
  /-- Nonvanishing normalization constant $\lozenge \neq 0$. -/
  diamond_ne_zero : diamond ≠ 0
  /-- Associative unital algebra axioms for `(D.mul, D.unit)`. -/
  isAlg : IsAssocUnitalAlg D.mul D.unit
  /-- Coassociative counital coalgebra axioms for `(D.comul, D.counit)`. -/
  isCoalg : IsCoassocCounitalCoalg D.comul D.counit
  /-- Unit-comultiplication law $\lozenge \, \Delta(\eta(1)) = \eta(1) \otimes \eta(1)$. -/
  comul_unit : diamond • D.comul (D.unit 1) = D.unit 1 ⊗ₜ[k] D.unit 1
  /-- Unnormalized multiplication-comultiplication compatibility law. -/
  comul_mul : ∀ x y : A,
    D.comul (D.mul (x ⊗ₜ[k] y)) =
      diamond • TensorProduct.map D.mul D.mul
        (TensorProduct.tensorTensorTensorComm k A A A A (D.comul x ⊗ₜ[k] D.comul y))
  /-- Closed unit-counit loop $\varepsilon(\eta(1)) = \lozenge$. -/
  counit_unit : D.counit (D.unit 1) = diamond
  /-- Unnormalized multiplication-counit law $\lozenge \, \varepsilon(m(x \otimes y)) =
  \varepsilon(x)\varepsilon(y)$. -/
  counit_mul : ∀ x y : A, diamond * D.counit (D.mul (x ⊗ₜ[k] y)) = D.counit x * D.counit y

/-- Unnormalized Hopf algebra over $k$, satisfying
$\lozenge^2 \, m \circ (S \otimes \mathrm{id}) \circ \Delta = \eta \circ \varepsilon =
\lozenge^2 \, m \circ (\mathrm{id} \otimes S) \circ \Delta$. -/
structure UnnormalizedHopfAlgebra (k A : Type*) [CommSemiring k] [AddCommMonoid A] [Module k A]
    extends AlgCoalgData k A where
  /-- Normalization constant $\lozenge \in k$. -/
  diamond : k
  /-- Antipode map $S : A \to A$. -/
  antipode : A →ₗ[k] A
  /-- Underlying unnormalized bialgebra axioms. -/
  isUnnormalizedBialg : IsUnnormalizedBialgebra toAlgCoalgData diamond
  /-- Left antipode law $\lozenge^2 m((S \otimes \mathrm{id})\Delta(x)) = \eta(\varepsilon(x))$. -/
  antipode_left : ∀ x : A,
    (diamond * diamond) • mul ((antipode.rTensor A) (comul x)) = unit (counit x)
  /-- Right antipode law $\lozenge^2 m((\mathrm{id} \otimes S)\Delta(x)) = \eta(\varepsilon(x))$. -/
  antipode_right : ∀ x : A,
    (diamond * diamond) • mul ((antipode.lTensor A) (comul x)) = unit (counit x)

/-- An $F$-algebra (Frobenius compatibility between algebra and coalgebra structures on $A$):
$(\mathrm{id} \otimes m) \circ (\Delta \otimes \mathrm{id}) = \Delta \circ m =
(m \otimes \mathrm{id}) \circ (\mathrm{id} \otimes \Delta)$. -/
structure IsFAlgebra {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) : Prop where
  /-- Associative unital algebra axioms. -/
  isAlg : IsAssocUnitalAlg D.mul D.unit
  /-- Coassociative counital coalgebra axioms. -/
  isCoalg : IsCoassocCounitalCoalg D.comul D.counit
  /-- Left Frobenius law $(\mathrm{id} \otimes m)(\Delta(x) \otimes y) = \Delta(m(x \otimes y))$. -/
  frobenius_left :
    D.mul.lTensor A ∘ₗ (TensorProduct.assoc k A A A) ∘ₗ D.comul.rTensor A = D.comul ∘ₗ D.mul
  /-- Right Frobenius law $(m \otimes \mathrm{id})(x \otimes \Delta(y)) =
  \Delta(m(x \otimes y))$. -/
  frobenius_right :
    D.mul.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm ∘ₗ D.comul.lTensor A = D.comul ∘ₗ D.mul

/-- Mixed `AlgCoalgData` combining the algebra $(m_1, \eta_1)$ of `D₁` with the coalgebra
$(\Delta_2, \varepsilon_2)$ of `D₂`. -/
def mixAlgCoalg {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D₁ D₂ : AlgCoalgData k A) : AlgCoalgData k A where
  mul := D₁.mul
  unit := D₁.unit
  comul := D₂.comul
  counit := D₂.counit

@[simp]
lemma mixAlgCoalg_mul {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D₁ D₂ : AlgCoalgData k A) : (mixAlgCoalg D₁ D₂).mul = D₁.mul := by rfl

@[simp]
lemma mixAlgCoalg_unit {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D₁ D₂ : AlgCoalgData k A) : (mixAlgCoalg D₁ D₂).unit = D₁.unit := by rfl

@[simp]
lemma mixAlgCoalg_comul {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D₁ D₂ : AlgCoalgData k A) : (mixAlgCoalg D₁ D₂).comul = D₂.comul := by rfl

@[simp]
lemma mixAlgCoalg_counit {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (D₁ D₂ : AlgCoalgData k A) : (mixAlgCoalg D₁ D₂).counit = D₂.counit := by rfl

/-- Normalized $F$-bialgebra: a pair of $F$-algebras `red` and `green` on $A$ whose cross-pairs
`(red alg, green coalg)` and `(green alg, red coalg)` are normalized ($\lozenge = 1$) bialgebras. -/
structure IsFBialgebra {k A : Type*} [CommSemiring k] [Nontrivial k] [AddCommMonoid A] [Module k A]
    (red green : AlgCoalgData k A) : Prop where
  /-- Red structure is an $F$-algebra. -/
  red_isFAlg : IsFAlgebra red
  /-- Green structure is an $F$-algebra. -/
  green_isFAlg : IsFAlgebra green
  /-- Cross-structure `(red alg, green coalg)` is a normalized bialgebra ($\lozenge = 1$). -/
  redGreen_isBialg : IsUnnormalizedBialgebra (mixAlgCoalg red green) 1
  /-- Cross-structure `(green alg, red coalg)` is a normalized bialgebra ($\lozenge = 1$). -/
  greenRed_isBialg : IsUnnormalizedBialgebra (mixAlgCoalg green red) 1

/-- Normalized $F$-Hopf algebra: an $F$-bialgebra whose cross-structures admit antipodes
$S_1, S_2 : A \to A$ making them normalized ($\lozenge = 1$) Hopf algebras. -/
structure IsFHopfAlgebra {k A : Type*} [CommSemiring k] [Nontrivial k] [AddCommMonoid A]
    [Module k A] (red green : AlgCoalgData k A) (S₁ S₂ : A →ₗ[k] A) : Prop
    extends IsFBialgebra red green where
  /-- Left antipode law for `(red alg, green coalg)`. -/
  redGreen_antipode_left : ∀ x : A,
    red.mul ((S₁.rTensor A) (green.comul x)) = red.unit (green.counit x)
  /-- Right antipode law for `(red alg, green coalg)`. -/
  redGreen_antipode_right : ∀ x : A,
    red.mul ((S₁.lTensor A) (green.comul x)) = red.unit (green.counit x)
  /-- Left antipode law for `(green alg, red coalg)`. -/
  greenRed_antipode_left : ∀ x : A,
    green.mul ((S₂.rTensor A) (red.comul x)) = green.unit (red.counit x)
  /-- Right antipode law for `(green alg, red coalg)`. -/
  greenRed_antipode_right : ∀ x : A,
    green.mul ((S₂.lTensor A) (red.comul x)) = green.unit (red.counit x)

/-- Unnormalized $F$-Hopf algebra with scalar $\lozenge \in k$: a pair of $F$-algebras `red` and
`green` on $A$ whose cross-structures `(red alg, green coalg)` and `(green alg, red coalg)` are
unnormalized Hopf algebras with normalization constant $\lozenge$. -/
structure IsUnnormalizedFHopfAlgebra {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (red green : AlgCoalgData k A) (diamond : k) (S₁ S₂ : A →ₗ[k] A) : Prop where
  /-- Red structure is an $F$-algebra. -/
  red_isFAlg : IsFAlgebra red
  /-- Green structure is an $F$-algebra. -/
  green_isFAlg : IsFAlgebra green
  /-- Cross-structure `(red alg, green coalg)` is an unnormalized bialgebra ($\lozenge$). -/
  redGreen_isBialg : IsUnnormalizedBialgebra (mixAlgCoalg red green) diamond
  /-- Cross-structure `(green alg, red coalg)` is an unnormalized bialgebra ($\lozenge$). -/
  greenRed_isBialg : IsUnnormalizedBialgebra (mixAlgCoalg green red) diamond
  /-- Left unnormalized antipode law for `(red alg, green coalg)`. -/
  redGreen_antipode_left : ∀ x : A,
    (diamond * diamond) • red.mul ((S₁.rTensor A) (green.comul x)) = red.unit (green.counit x)
  /-- Right unnormalized antipode law for `(red alg, green coalg)`. -/
  redGreen_antipode_right : ∀ x : A,
    (diamond * diamond) • red.mul ((S₁.lTensor A) (green.comul x)) = red.unit (green.counit x)
  /-- Left unnormalized antipode law for `(green alg, red coalg)`. -/
  greenRed_antipode_left : ∀ x : A,
    (diamond * diamond) • green.mul ((S₂.rTensor A) (red.comul x)) = green.unit (red.counit x)
  /-- Right unnormalized antipode law for `(green alg, red coalg)`. -/
  greenRed_antipode_right : ∀ x : A,
    (diamond * diamond) • green.mul ((S₂.lTensor A) (red.comul x)) = green.unit (red.counit x)

end Papers.arxiv_2312_14807

end
