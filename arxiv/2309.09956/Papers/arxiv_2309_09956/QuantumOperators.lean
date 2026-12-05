module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-qubit Clifford gates, tensor operators, and subset partial traces

Defines single-qubit Pauli and Clifford gates extending `Cslib.Quantum.{pauliX, pauliZ}`, multi-
qubit tensor product operators, local operator supports `supp(U)`, and partial traces over
arbitrary subsets `M ⊆ V` wrapping `Cslib.Quantum.partialTraceLeft`, for Nathan Claudet, Mehdi
Mhalla, and Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`).

## Main definitions

* `Papers.arxiv_2309_09956.pauliY`, `Papers.arxiv_2309_09956.PauliAxis`,
  `Papers.arxiv_2309_09956.PauliAxis.proj`: Pauli matrices and eigenprojectors.
* `Papers.arxiv_2309_09956.hadamard`, `Papers.arxiv_2309_09956.phaseS`,
  `Papers.arxiv_2309_09956.lcCenterGate`, `Papers.arxiv_2309_09956.IsSingleQubitClifford`:
  standard single-qubit Clifford gates and the single-qubit Clifford group.
* `Papers.arxiv_2309_09956.IsPhaseMultiple`, `Papers.arxiv_2309_09956.localSupport`,
  `Papers.arxiv_2309_09956.tensorOp`, `Papers.arxiv_2309_09956.localOp`: local product
  operators and their support (`main.tex:231`).
* `Papers.arxiv_2309_09956.splitConfig`, `Papers.arxiv_2309_09956.partialTraceOn`: partial
  trace over a subset `M ⊆ V` (`main.tex:586`).

## Main results

* `Papers.arxiv_2309_09956.IsSingleQubitClifford.conj_pauliProj`: Cliffords conjugate Pauli
  projectors to Pauli projectors (up to bit flip).
* `Papers.arxiv_2309_09956.tensorOp_mul`, `Papers.arxiv_2309_09956.localOp_mulVec`:
  algebraic rules for multi-qubit product operators.
* `Papers.arxiv_2309_09956.partialTraceOn_conj_tensorOp`: local unitaries on `M` cancel under
  `Tr_M`, while local operators on `V \ M` commute out (`main.tex:601`).
-/

public section

namespace Papers.arxiv_2309_09956

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

section SingleQubitOperators

/-- The single-qubit Pauli matrix `Y = -i Z X = [[0, -i], [i, 0]]`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ := (-Complex.I) • (pauliZ * pauliX)

theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  cases b <;> cases c <;> simp [pauliY, Matrix.mul_apply]

theorem pauliY_isHermitian : Matrix.IsHermitian pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq,
    pauliY_mul_self]

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliZ_mul_pauliX_eq : pauliZ * pauliX = Complex.I • pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

theorem pauliX_mul_pauliZ_eq : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

/-- The three single-qubit Pauli measurement axes `X`, `Y`, `Z`. -/
inductive PauliAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq

/-- The single-qubit Pauli matrix corresponding to a `PauliAxis`. -/
noncomputable def PauliAxis.matrix : PauliAxis → Matrix Bool Bool ℂ
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

theorem PauliAxis.matrix_X : PauliAxis.X.matrix = pauliX := by rfl
theorem PauliAxis.matrix_Y : PauliAxis.Y.matrix = pauliY := by rfl
theorem PauliAxis.matrix_Z : PauliAxis.Z.matrix = pauliZ := by rfl

theorem PauliAxis.matrix_isHermitian (a : PauliAxis) : a.matrix.IsHermitian := by
  cases a
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

theorem PauliAxis.matrix_mul_self (a : PauliAxis) : a.matrix * a.matrix = 1 := by
  cases a
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

theorem PauliAxis.matrix_mem_unitaryGroup (a : PauliAxis) : a.matrix ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, a.matrix_isHermitian.eq,
    a.matrix_mul_self]

/-- Eigenprojector `(I + (-1)^b P_a) / 2` onto outcome `b ∈ {false, true}` for Pauli axis `a`. -/
noncomputable def PauliAxis.proj (a : PauliAxis) (b : Bool) : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • (1 + (if b then (-1 : ℂ) else 1) • a.matrix)

theorem PauliAxis.proj_eq (a : PauliAxis) (b : Bool) :
    a.proj b = ((2 : ℂ)⁻¹) • (1 + (if b then (-1 : ℂ) else 1) • a.matrix) := by rfl

theorem PauliAxis.proj_isHermitian (a : PauliAxis) (b : Bool) : (a.proj b).IsHermitian := by
  unfold Matrix.IsHermitian PauliAxis.proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, a.matrix_isHermitian.eq]
  cases b <;> simp

theorem PauliAxis.proj_mul_self (a : PauliAxis) (b : Bool) : a.proj b * a.proj b = a.proj b := by
  unfold PauliAxis.proj
  have hm := a.matrix_mul_self
  have hcalc : ∀ s : ℂ, s ^ 2 = 1 →
      ((2 : ℂ)⁻¹ • (1 + s • a.matrix)) * ((2 : ℂ)⁻¹ • (1 + s • a.matrix)) =
        (2 : ℂ)⁻¹ • (1 + s • a.matrix) := by
    intro s hs
    have hmul : (1 + s • a.matrix) * (1 + s • a.matrix) = (2 : ℂ) • (1 + s • a.matrix) := by
      calc (1 + s • a.matrix) * (1 + s • a.matrix)
          = 1 + s • a.matrix + s • a.matrix + (s * s) • (a.matrix * a.matrix) := by
            simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
              smul_smul, add_assoc]
        _ = (2 : ℂ) • (1 + s • a.matrix) := by
            rw [hm, show s * s = 1 by simpa [sq] using hs, one_smul]
            ext i j; simp; ring
    rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
    congr 1; norm_num
  cases b
  · simpa using hcalc 1 (by norm_num)
  · simpa using hcalc (-1) (by norm_num)

theorem PauliAxis.proj_add_proj (a : PauliAxis) : a.proj false + a.proj true = 1 := by
  unfold PauliAxis.proj
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_mul]
  ring

theorem PauliAxis.proj_Z_apply (b i j : Bool) :
    PauliAxis.Z.proj b i j = if i = b ∧ j = b then 1 else 0 := by
  cases b <;> cases i <;> cases j <;>
    simp [PauliAxis.proj, PauliAxis.matrix] <;> norm_num

/-- The single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamard : Matrix Bool Bool ℂ :=
  Matrix.of fun b c => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b && c then -1 else 1

theorem hadamard_apply (b c : Bool) :
    hadamard b c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b && c then -1 else 1 := by rfl

theorem hadamard_isHermitian : hadamard.IsHermitian := by
  ext b c; cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, hadamard_apply]

private theorem inv_sqrt_two_sq_mul_two : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  have hsq := inv_sqrt_two_sq_mul_two
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, hadamard_apply]
  · linear_combination hsq
  · linear_combination hsq

theorem hadamard_mem_unitaryGroup : hadamard ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamard_isHermitian.eq,
    hadamard_mul_self]

/-- The single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def phaseS : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.I else 1

theorem phaseS_apply (b c : Bool) :
    phaseS b c = if b = c then (if b then Complex.I else 1) else 0 := by
  simp [phaseS, Matrix.diagonal_apply]

theorem phaseS_mem_unitaryGroup : phaseS ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, phaseS_apply]

/-- The single-qubit Clifford gate `√(-i X) = (1/2) [[1 + i, 1 - i], [1 - i, 1 + i]]` applied at
the pivot vertex `u` during local complementation `|G⟩ ↦ |G ⋆ u⟩` (with exact global phase `1`). -/
noncomputable def lcCenterGate : Matrix Bool Bool ℂ :=
  Matrix.of fun b c => (2 : ℂ)⁻¹ * if b = c then 1 + Complex.I else 1 - Complex.I

theorem lcCenterGate_apply (b c : Bool) :
    lcCenterGate b c = (2 : ℂ)⁻¹ * if b = c then 1 + Complex.I else 1 - Complex.I := by rfl

theorem lcCenterGate_mem_unitaryGroup : lcCenterGate ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, lcCenterGate_apply, map_inv₀, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- A single-qubit unitary `U` belongs to the Clifford group if it conjugates every Pauli matrix
`X, Y, Z` to `±P` for some Pauli matrix `P`. -/
def IsSingleQubitClifford (U : Matrix Bool Bool ℂ) : Prop :=
  U ∈ unitaryGroup Bool ℂ ∧
    ∀ a : PauliAxis, ∃ (s : Bool) (a' : PauliAxis),
      U * a.matrix * Uᴴ = (if s then (-1 : ℂ) else 1) • a'.matrix

theorem IsSingleQubitClifford.mem_unitaryGroup {U : Matrix Bool Bool ℂ}
    (h : IsSingleQubitClifford U) : U ∈ unitaryGroup Bool ℂ := h.1

theorem IsSingleQubitClifford.conj_pauliAxis {U : Matrix Bool Bool ℂ}
    (h : IsSingleQubitClifford U) (a : PauliAxis) :
    ∃ (s : Bool) (a' : PauliAxis),
      U * a.matrix * Uᴴ = (if s then (-1 : ℂ) else 1) • a'.matrix := h.2 a

theorem isSingleQubitClifford_one : IsSingleQubitClifford (1 : Matrix Bool Bool ℂ) :=
  ⟨Submonoid.one_mem _, fun a => ⟨false, a, by simp⟩⟩

theorem IsSingleQubitClifford.mul {U V : Matrix Bool Bool ℂ}
    (hU : IsSingleQubitClifford U) (hV : IsSingleQubitClifford V) :
    IsSingleQubitClifford (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun a => ?_⟩
  obtain ⟨s₁, a₁, h₁⟩ := hV.2 a
  obtain ⟨s₂, a₂, h₂⟩ := hU.2 a₁
  refine ⟨xor s₁ s₂, a₂, ?_⟩
  calc (U * V) * a.matrix * (U * V)ᴴ
      = U * (V * a.matrix * Vᴴ) * Uᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (if s₁ then (-1 : ℂ) else 1) • (U * a₁.matrix * Uᴴ) := by
        rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = (if xor s₁ s₂ then (-1 : ℂ) else 1) • a₂.matrix := by
        rw [h₂, smul_smul]; cases s₁ <;> cases s₂ <;> simp

private theorem pauliAxis_conj_inj {U : Matrix Bool Bool ℂ} (hU : U ∈ unitaryGroup Bool ℂ)
    {a₁ a₂ : PauliAxis} {s₁ s₂ : Bool} {b : PauliAxis}
    (h₁ : U * a₁.matrix * Uᴴ = (if s₁ then (-1 : ℂ) else 1) • b.matrix)
    (h₂ : U * a₂.matrix * Uᴴ = (if s₂ then (-1 : ℂ) else 1) • b.matrix) : a₁ = a₂ := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have heq : a₁.matrix = (if xor s₁ s₂ then (-1 : ℂ) else 1) • a₂.matrix := by
    have hmul : U * a₁.matrix * Uᴴ =
        (if xor s₁ s₂ then (-1 : ℂ) else 1) • (U * a₂.matrix * Uᴴ) := by
      rw [h₁, h₂, smul_smul]; cases s₁ <;> cases s₂ <;> simp
    calc a₁.matrix = (Uᴴ * U) * a₁.matrix * (Uᴴ * U) := by rw [hU', one_mul, mul_one]
      _ = Uᴴ * (U * a₁.matrix * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((if xor s₁ s₂ then (-1 : ℂ) else 1) • (U * a₂.matrix * Uᴴ)) * U := by rw [hmul]
      _ = (if xor s₁ s₂ then (-1 : ℂ) else 1) • ((Uᴴ * U) * a₂.matrix * (Uᴴ * U)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = (if xor s₁ s₂ then (-1 : ℂ) else 1) • a₂.matrix := by rw [hU', one_mul, mul_one]
  cases a₁ <;> cases a₂
  · rfl
  · exfalso
    have h01 := congrArg Complex.re (congrFun (congrFun heq false) true)
    cases s₁ <;> cases s₂ <;> simp [PauliAxis.matrix, pauliY_apply] at h01
  · exfalso
    have h00 := congrFun (congrFun heq false) false
    cases s₁ <;> cases s₂ <;> simp [PauliAxis.matrix] at h00
  · exfalso
    have h01 := congrArg Complex.re (congrFun (congrFun heq false) true)
    cases s₁ <;> cases s₂ <;> simp [PauliAxis.matrix, pauliY_apply] at h01
  · rfl
  · exfalso
    have h00 := congrFun (congrFun heq false) false
    cases s₁ <;> cases s₂ <;> simp [PauliAxis.matrix, pauliY_apply] at h00
  · exfalso
    have h00 := congrFun (congrFun heq false) false
    cases s₁ <;> cases s₂ <;> simp [PauliAxis.matrix] at h00
  · exfalso
    have h00 := congrFun (congrFun heq false) false
    cases s₁ <;> cases s₂ <;> simp [PauliAxis.matrix, pauliY_apply] at h00
  · rfl

theorem IsSingleQubitClifford.conjTranspose {U : Matrix Bool Bool ℂ}
    (hU : IsSingleQubitClifford U) : IsSingleQubitClifford Uᴴ := by
  have hUmem : Uᴴ ∈ unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  refine ⟨hUmem, fun a => ?_⟩
  let f : PauliAxis → PauliAxis := fun b => (hU.2 b).choose_spec.choose
  have hf_spec : ∀ b, ∃ s : Bool,
      U * b.matrix * Uᴴ = (if s then (-1 : ℂ) else 1) • (f b).matrix :=
    fun b => ⟨(hU.2 b).choose, (hU.2 b).choose_spec.choose_spec⟩
  have hfinj : Function.Injective f := by
    intro b₁ b₂ hEq
    obtain ⟨s₁, h₁⟩ := hf_spec b₁
    obtain ⟨s₂, h₂⟩ := hf_spec b₂
    rw [hEq] at h₁
    exact pauliAxis_conj_inj hU.1 h₁ h₂
  have hfsurj : Function.Surjective f := by
    have : Fintype PauliAxis :=
      Fintype.ofList [.X, .Y, .Z] fun x => by cases x <;> simp
    exact Finite.injective_iff_surjective.mp hfinj
  obtain ⟨b, rfl⟩ := hfsurj a
  obtain ⟨s, hb⟩ := hf_spec b
  refine ⟨s, b, ?_⟩
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  calc Uᴴ * (f b).matrix * (Uᴴ)ᴴ
      = (if s then (-1 : ℂ) else 1) • (Uᴴ * ((if s then (-1 : ℂ) else 1) • (f b).matrix) * U) := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        cases s <;> simp
    _ = (if s then (-1 : ℂ) else 1) • (Uᴴ * (U * b.matrix * Uᴴ) * U) := by rw [← hb]
    _ = (if s then (-1 : ℂ) else 1) • ((Uᴴ * U) * b.matrix * (Uᴴ * U)) := by
        simp only [Matrix.mul_assoc]
    _ = (if s then (-1 : ℂ) else 1) • b.matrix := by rw [hU', one_mul, mul_one]

theorem isSingleQubitClifford_pauli (p : PauliAxis) : IsSingleQubitClifford p.matrix := by
  refine ⟨p.matrix_mem_unitaryGroup, fun a => ?_⟩
  rw [p.matrix_isHermitian.eq]
  cases p <;> cases a
  · exact ⟨false, .X, by simp [PauliAxis.matrix, pauliX_mul_self]⟩
  · refine ⟨true, .Y, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, Matrix.mul_apply, pauliY_apply]
  · refine ⟨true, .Z, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, Matrix.mul_apply]
  · refine ⟨true, .X, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, Matrix.mul_apply, pauliY_apply]
  · exact ⟨false, .Y, by simp [PauliAxis.matrix, pauliY_mul_self]⟩
  · refine ⟨true, .Z, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, Matrix.mul_apply, pauliY_apply]
  · refine ⟨true, .X, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, Matrix.mul_apply]
  · refine ⟨true, .Y, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, Matrix.mul_apply, pauliY_apply]
  · exact ⟨false, .Z, by simp [PauliAxis.matrix, pauliZ_mul_self]⟩

theorem isSingleQubitClifford_pauliX : IsSingleQubitClifford pauliX :=
  isSingleQubitClifford_pauli .X

theorem isSingleQubitClifford_pauliY : IsSingleQubitClifford pauliY :=
  isSingleQubitClifford_pauli .Y

theorem isSingleQubitClifford_pauliZ : IsSingleQubitClifford pauliZ :=
  isSingleQubitClifford_pauli .Z

theorem isSingleQubitClifford_hadamard : IsSingleQubitClifford hadamard := by
  refine ⟨hadamard_mem_unitaryGroup, fun a => ?_⟩
  rw [hadamard_isHermitian.eq]
  have hsq := inv_sqrt_two_sq_mul_two
  cases a
  · refine ⟨false, .Z, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, hadamard_apply, Matrix.mul_apply]
    · linear_combination hsq
    · linear_combination -hsq
  · refine ⟨true, .Y, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, hadamard_apply, pauliY_apply, Matrix.mul_apply]
    · linear_combination Complex.I * hsq
    · linear_combination -Complex.I * hsq
  · refine ⟨false, .X, ?_⟩
    ext b c; cases b <;> cases c <;> simp [PauliAxis.matrix, hadamard_apply, Matrix.mul_apply]
    · linear_combination hsq
    · linear_combination hsq

theorem isSingleQubitClifford_phaseS : IsSingleQubitClifford phaseS := by
  refine ⟨phaseS_mem_unitaryGroup, fun a => ?_⟩
  cases a
  · refine ⟨false, .Y, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, phaseS_apply, pauliY_apply, Matrix.mul_apply]
  · refine ⟨true, .X, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, phaseS_apply, pauliY_apply, Matrix.mul_apply]
  · refine ⟨false, .Z, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, phaseS_apply, Matrix.mul_apply]

theorem isSingleQubitClifford_lcCenterGate : IsSingleQubitClifford lcCenterGate := by
  refine ⟨lcCenterGate_mem_unitaryGroup, fun a => ?_⟩
  cases a
  · refine ⟨false, .X, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, lcCenterGate_apply, Matrix.mul_apply, map_inv₀, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · refine ⟨false, .Z, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, lcCenterGate_apply, pauliY_apply, Matrix.mul_apply,
        map_inv₀, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq]
  · refine ⟨true, .Y, ?_⟩
    ext b c; cases b <;> cases c <;>
      simp [PauliAxis.matrix, lcCenterGate_apply, pauliY_apply, Matrix.mul_apply,
        map_inv₀, map_ofNat] <;>
      ring_nf

/-- Conjugating a Pauli measurement projector by a single-qubit Clifford yields another Pauli
measurement projector with possibly flipped outcome bit. -/
theorem IsSingleQubitClifford.conj_pauliProj {U : Matrix Bool Bool ℂ}
    (hU : IsSingleQubitClifford U) (a : PauliAxis) :
    ∃ (s : Bool) (a' : PauliAxis), ∀ b : Bool, Uᴴ * a.proj b * U = a'.proj (xor b s) := by
  obtain ⟨s, a', hconj⟩ := hU.conjTranspose.2 a
  rw [Matrix.conjTranspose_conjTranspose] at hconj
  refine ⟨s, a', fun b => ?_⟩
  unfold PauliAxis.proj
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  calc Uᴴ * ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • a.matrix)) * U
      = (2 : ℂ)⁻¹ • (Uᴴ * U + (if b then (-1 : ℂ) else 1) • (Uᴴ * a.matrix * U)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (2 : ℂ)⁻¹ • (1 + (if xor b s then (-1 : ℂ) else 1) • a'.matrix) := by
        rw [hU', hconj, smul_smul]
        cases b <;> cases s <;> simp

end SingleQubitOperators

section TensorOperators

/-- Two single-qubit matrices are phase-proportional (`A ∝ B`, `main.tex:231`):
`A = c • B` for a unit-modulus phase `c ∈ ℂ`, `‖c‖ = 1`. -/
def IsPhaseMultiple (A B : Matrix Bool Bool ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B

theorem isPhaseMultiple_iff (A B : Matrix Bool Bool ℂ) :
    IsPhaseMultiple A B ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B := by rfl

theorem isPhaseMultiple_of_mem_unitaryGroup_eq_smul_one {U : Matrix Bool Bool ℂ}
    (hU : U ∈ unitaryGroup Bool ℂ) {c : ℂ} (h : U = c • (1 : Matrix Bool Bool ℂ)) :
    IsPhaseMultiple U 1 := by
  refine ⟨c, ?_, h⟩
  have hmul : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [h, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_one, smul_smul] at hmul
  have h00 := congrFun (congrFun hmul false) false
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hnormsq : ‖c‖ ^ 2 = 1 := by
    have hmul' : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul'] at h00
    exact_mod_cast h00
  nlinarith [norm_nonneg c]

variable {V : Type*} [Fintype V]

/-- The support of a local operator `U = ⊗_{v ∈ V} U_v`: the set of qubits on which `U_v ∤ I`
(`main.tex:231`). -/
noncomputable def localSupport (U : V → Matrix Bool Bool ℂ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ¬ IsPhaseMultiple (U v) 1

theorem mem_localSupport_iff (U : V → Matrix Bool Bool ℂ) (v : V) :
    v ∈ localSupport U ↔ ¬ IsPhaseMultiple (U v) 1 := by
  classical
  simp [localSupport]

/-- The multi-qubit tensor product operator `⊗_{v ∈ V} M_v` acting on `V → Bool`. -/
def tensorOp (M : V → Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun x y => ∏ v : V, M v (x v) (y v)

theorem tensorOp_apply (M : V → Matrix Bool Bool ℂ) (x y : V → Bool) :
    tensorOp M x y = ∏ v : V, M v (x v) (y v) := by rfl

theorem tensorOp_conjTranspose (M : V → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun v => (M v)ᴴ) := by
  ext x y
  simp [Matrix.conjTranspose_apply, tensorOp_apply, star_prod]

theorem tensorOp_one : tensorOp (fun _ : V => (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext x y
  simp only [tensorOp_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ v, x v ≠ y v := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨v, hv⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

variable [DecidableEq V]

theorem tensorOp_mul (M N : V → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun v => M v * N v) := by
  ext x z
  simp only [Matrix.mul_apply, tensorOp_apply]
  calc ∑ y : V → Bool, (∏ v : V, M v (x v) (y v)) * (∏ v : V, N v (y v) (z v))
      = ∑ y : V → Bool, ∏ v : V, (M v (x v) (y v) * N v (y v) (z v)) := by
        refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    _ = ∏ v : V, ∑ b : Bool, M v (x v) b * N v b (z v) :=
        (Fintype.prod_sum fun v b => M v (x v) b * N v b (z v)).symm

theorem tensorOp_mem_unitaryGroup {U : V → Matrix Bool Bool ℂ}
    (hU : ∀ v, U v ∈ unitaryGroup Bool ℂ) :
    tensorOp U ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorOp_conjTranspose,
    tensorOp_mul]
  have h1 : (fun v => U v * (U v)ᴴ) = fun _ => 1 :=
    funext fun v => by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU v)
  rw [h1, tensorOp_one]

/-- Single-qubit operator `A` acting on qubit `u` and identity on all other qubits. -/
def localOp (u : V) (A : Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorOp (Function.update (fun _ => 1) u A)

theorem localOp_eq_tensorOp (u : V) (A : Matrix Bool Bool ℂ) :
    localOp u A = tensorOp (Function.update (fun _ => 1) u A) := by rfl

theorem localOp_mulVec (u : V) (A : Matrix Bool Bool ℂ)
    (ψ : (V → Bool) → ℂ) (x : V → Bool) :
    (localOp u A *ᵥ ψ) x =
      A (x u) false * ψ (Function.update x u false) +
      A (x u) true * ψ (Function.update x u true) := by
  simp only [Matrix.mulVec, dotProduct, localOp, tensorOp_apply]
  have hsupp : ∀ y : V → Bool,
      (∏ v : V, Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) u A v (x v) (y v)) * ψ y =
      if y = Function.update x u (y u) then A (x u) (y u) * ψ y else 0 := by
    intro y
    split_ifs with hy
    · have hprod : ∏ v : V,
          Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) u A v (x v) (y v) =
          A (x u) (y u) := by
        rw [Finset.prod_eq_single u]
        · simp only [Function.update_self]
        · intro v _ hvu
          have hxyv : x v = y v := by
            have := congrFun hy v
            simpa [Function.update_of_ne hvu] using this.symm
          simp only [Function.update_of_ne hvu, hxyv, Matrix.one_apply_eq]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [hprod]
    · have hne : ∃ v, v ≠ u ∧ x v ≠ y v := by
        by_contra hall
        push Not at hall
        apply hy
        funext v
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [Function.update_of_ne hvu, hall v hvu]
      obtain ⟨v, hvu, hxy⟩ := hne
      have h0 : ∏ w : V, Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) u A w (x w) (y w) =
          0 := Finset.prod_eq_zero (Finset.mem_univ v) (by
            simp only [Function.update_of_ne hvu, Matrix.one_apply, hxy, ↓reduceIte])
      rw [h0, zero_mul]
  simp_rw [hsupp]
  have hne_ft : Function.update x u false ≠ Function.update x u true := by
    intro h
    have := congrFun h u
    simp at this
  rw [Finset.sum_eq_add (Function.update x u false) (Function.update x u true) hne_ft]
  · simp
  · intro y _ h12
    have hnot : y ≠ Function.update x u (y u) := by
      cases hyu : y u
      · simpa [hyu] using h12.1
      · simpa [hyu] using h12.2
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tensorOp_diag_mulVec (d : V → Bool → ℂ) (ψ : (V → Bool) → ℂ) (x : V → Bool) :
    (tensorOp (fun v => Matrix.diagonal (d v)) *ᵥ ψ) x = (∏ v : V, d v (x v)) * ψ x := by
  simp only [Matrix.mulVec, dotProduct, tensorOp_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : ∃ v, x v ≠ y v := by
      by_contra hall; push Not at hall; exact hyx (funext hall).symm
    obtain ⟨v, hv⟩ := hne
    have h0 : ∏ w : V, Matrix.diagonal (d w) (x w) (y w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem localOp_mem_unitaryGroup (u : V) {A : Matrix Bool Bool ℂ}
    (hA : A ∈ unitaryGroup Bool ℂ) : localOp u A ∈ unitaryGroup (V → Bool) ℂ := by
  refine tensorOp_mem_unitaryGroup fun v => ?_
  by_cases hvu : v = u
  · subst hvu; simpa using hA
  · simp [hvu]

end TensorOperators

section PartialTraceSubset

variable {V : Type*} [DecidableEq V]

/-- Canonical splitting equivalence `(V → Bool) ≃ (M → Bool) × ({v // v ∉ M} → Bool)`. -/
def splitConfig (M : Finset V) :
    (V → Bool) ≃ (M → Bool) × ({ v : V // v ∉ M } → Bool) where
  toFun x := (fun v => x v.1, fun v => x v.1)
  invFun p v := if h : v ∈ M then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
  left_inv x := by funext v; by_cases h : v ∈ M <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨v, hv⟩; simp [hv]
    · funext ⟨v, hv⟩; simp [hv]

theorem splitConfig_symm_of_mem (M : Finset V) (z : M → Bool) (t : { v : V // v ∉ M } → Bool)
    {v : V} (hv : v ∈ M) : (splitConfig M).symm (z, t) v = z ⟨v, hv⟩ := by
  simp [splitConfig, hv]

theorem splitConfig_symm_of_not_mem (M : Finset V) (z : M → Bool) (t : { v : V // v ∉ M } → Bool)
    {v : V} (hv : v ∉ M) : (splitConfig M).symm (z, t) v = t ⟨v, hv⟩ := by
  simp [splitConfig, hv]

/-- Partial trace `Tr_M(ρ)` tracing out the qubits in `M ⊆ V`, defined via
`Cslib.Quantum.partialTraceLeft` (`main.tex:586`). -/
noncomputable def partialTraceOn (M : Finset V)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    Matrix ({ v : V // v ∉ M } → Bool) ({ v : V // v ∉ M } → Bool) ℂ :=
  Cslib.Quantum.partialTraceLeft (ρ.submatrix (splitConfig M).symm (splitConfig M).symm)

theorem partialTraceOn_apply (M : Finset V)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) (x y : { v : V // v ∉ M } → Bool) :
    partialTraceOn M ρ x y =
      ∑ z : M → Bool, ρ ((splitConfig M).symm (z, x)) ((splitConfig M).symm (z, y)) := by
  simp [partialTraceOn, Cslib.Quantum.partialTraceLeft_apply]

theorem IsDensityMatrix.partialTraceOn [Fintype V] (M : Finset V)
    {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceOn M ρ) := by
  have hsub : IsDensityMatrix (ρ.submatrix (splitConfig M).symm (splitConfig M).symm) := by
    refine ⟨hρ.posSemidef.submatrix (splitConfig M).symm, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp (splitConfig M).symm fun x => ρ x x).trans hρ.trace_eq_one
  exact hsub.partialTraceLeft

/-- Local unitaries on `M` cancel under `Tr_M`, while local operators on `V \ M` commute out of
`Tr_M` (`main.tex:601`). -/
theorem partialTraceOn_conj_tensorOp [Fintype V] (M : Finset V)
    (U : V → Matrix Bool Bool ℂ) (hUM : ∀ v ∈ M, U v ∈ unitaryGroup Bool ℂ)
    (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    partialTraceOn M (tensorOp U * ρ * (tensorOp U)ᴴ) =
      tensorOp (fun v : { v : V // v ∉ M } => U v.1) * partialTraceOn M ρ *
        (tensorOp (fun v : { v : V // v ∉ M } => U v.1))ᴴ := by
  let U_M : Matrix (M → Bool) (M → Bool) ℂ := tensorOp (fun v : M => U v.1)
  let U_C : Matrix ({ v : V // v ∉ M } → Bool) ({ v : V // v ∉ M } → Bool) ℂ :=
    tensorOp (fun v : { v : V // v ∉ M } => U v.1)
  have hUM_unit : U_M ∈ unitaryGroup (M → Bool) ℂ :=
    tensorOp_mem_unitaryGroup fun v => hUM v.1 v.2
  have hprod_split : ∀ (p q : (M → Bool) × ({ v : V // v ∉ M } → Bool)),
      tensorOp U ((splitConfig M).symm p) ((splitConfig M).symm q) =
        U_M p.1 q.1 * U_C p.2 q.2 := by
    intro ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [tensorOp_apply, U_M, U_C]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ M)]
    congr 1
    · refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro v _; exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
      · intro v hv
        have hvM : v ∈ M := (Finset.mem_filter.mp hv).2
        simp [splitConfig, hvM]
    · refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro v _; exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
      · intro v hv
        have hvM : v ∉ M := (Finset.mem_filter.mp hv).2
        simp [splitConfig, hvM]
  have hsub_mul : ∀ (A B : Matrix (V → Bool) (V → Bool) ℂ),
      (A * B).submatrix (splitConfig M).symm (splitConfig M).symm =
        A.submatrix (splitConfig M).symm (splitConfig M).symm *
          B.submatrix (splitConfig M).symm (splitConfig M).symm := by
    intro A B
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (splitConfig M).symm fun y => A _ y * B y _).symm
  have hUsub : (tensorOp U).submatrix (splitConfig M).symm (splitConfig M).symm =
      Matrix.kroneckerMap (· * ·) U_M U_C := by
    ext p q
    simpa [Matrix.kroneckerMap_apply] using hprod_split p q
  have hUsubH : ((tensorOp U)ᴴ).submatrix (splitConfig M).symm (splitConfig M).symm =
      (Matrix.kroneckerMap (· * ·) U_M U_C)ᴴ := by
    rw [← hUsub]
    ext p q; rfl
  let ρ' := ρ.submatrix (splitConfig M).symm (splitConfig M).symm
  change Cslib.Quantum.partialTraceLeft
    ((tensorOp U * ρ * (tensorOp U)ᴴ).submatrix (splitConfig M).symm (splitConfig M).symm) =
    U_C * Cslib.Quantum.partialTraceLeft ρ' * U_Cᴴ
  rw [hsub_mul, hsub_mul, hUsub, hUsubH]
  have hfac : Matrix.kroneckerMap (· * ·) U_M U_C =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C *
        Matrix.kroneckerMap (· * ·) U_M (1 : Matrix ({ v : V // v ∉ M } → Bool) _ ℂ) := by
    rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [hfac, Matrix.conjTranspose_mul]
  have hassoc :
      Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C *
        Matrix.kroneckerMap (· * ·) U_M (1 : Matrix ({ v : V // v ∉ M } → Bool) _ ℂ) * ρ' *
        ((Matrix.kroneckerMap (· * ·) U_M (1 : Matrix ({ v : V // v ∉ M } → Bool) _ ℂ))ᴴ *
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C)ᴴ) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C *
        (Matrix.kroneckerMap (· * ·) U_M (1 : Matrix ({ v : V // v ∉ M } → Bool) _ ℂ) * ρ' *
          (Matrix.kroneckerMap (· * ·) U_M (1 : Matrix ({ v : V // v ∉ M } → Bool) _ ℂ))ᴴ) *
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have houter : ∀ σ : Matrix ((M → Bool) × ({ v : V // v ∉ M } → Bool))
      ((M → Bool) × ({ v : V // v ∉ M } → Bool)) ℂ,
      Cslib.Quantum.partialTraceLeft
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C * σ *
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (M → Bool) (M → Bool) ℂ) U_C)ᴴ) =
        U_C * Cslib.Quantum.partialTraceLeft σ * U_Cᴴ := by
    intro σ
    ext x y
    simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hL : ∀ z : M → Bool,
        ∑ i : M → Bool, ∑ j : { v : V // v ∉ M } → Bool,
          (∑ k : M → Bool, ∑ l : { v : V // v ∉ M } → Bool,
            (if z = k then (1 : ℂ) else 0) * U_C x l * σ (k, l) (i, j)) *
            star ((if z = i then (1 : ℂ) else 0) * U_C y j) =
        ∑ l : { v : V // v ∉ M } → Bool, ∑ j : { v : V // v ∉ M } → Bool,
          U_C x l * σ (z, l) (z, j) * star (U_C y j) := by
      intro z
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, one_mul]
        have hinner : ∀ j, (∑ k : M → Bool, ∑ l, (if z = k then (1 : ℂ) else 0) * U_C x l *
            σ (k, l) (z, j)) = ∑ l, U_C x l * σ (z, l) (z, j) := by
          intro j
          rw [Finset.sum_eq_single z]
          · simp
          · intro k _ hkz; simp [Ne.symm hkz]
          · intro h; exact absurd (Finset.mem_univ z) h
        simp_rw [hinner, Finset.sum_mul]
        rw [Finset.sum_comm]
      · intro i _ hiz; simp [Ne.symm hiz]
      · intro h; exact absurd (Finset.mem_univ z) h
    simp_rw [hL]
    rw [Finset.sum_comm]
    calc ∑ l, ∑ z, ∑ j, U_C x l * σ (z, l) (z, j) * star (U_C y j)
        = ∑ l, ∑ j, ∑ z, U_C x l * σ (z, l) (z, j) * star (U_C y j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ z, U_C x l * σ (z, l) (z, j) * star (U_C y j) := Finset.sum_comm
      _ = ∑ j, (∑ l, U_C x l * ∑ z, σ (z, l) (z, j)) * star (U_C y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [houter]
  congr 2
  exact Cslib.Quantum.partialTraceLeft_conj_unitary hUM_unit ρ'

/-- Tracing out an unentangled normalized tensor factor `ψ₁` on `M` leaves `pureState ψ₂`. -/
theorem partialTraceOn_pureState_tensor (M : Finset V)
    (ψ : EuclideanSpace ℂ (V → Bool))
    (ψ₁ : EuclideanSpace ℂ (M → Bool)) (ψ₂ : EuclideanSpace ℂ ({ v : V // v ∉ M } → Bool))
    (hψ₁ : ‖ψ₁‖ = 1)
    (hfac : ∀ p : (M → Bool) × ({ v : V // v ∉ M } → Bool),
      ψ.ofLp ((splitConfig M).symm p) = ψ₁.ofLp p.1 * ψ₂.ofLp p.2) :
    partialTraceOn M (pureState ψ) = pureState ψ₂ := by
  have hnorm1 : ∑ z : M → Bool, ψ₁.ofLp z * star (ψ₁.ofLp z) = 1 := by
    have htr := Cslib.Quantum.trace_pureState ψ₁
    rw [hψ₁] at htr
    simpa [Matrix.trace, Cslib.Quantum.pureState_apply] using htr
  ext x y
  rw [partialTraceOn_apply, Cslib.Quantum.pureState_apply]
  simp_rw [Cslib.Quantum.pureState_apply, hfac, star_mul]
  calc ∑ z : M → Bool, (ψ₁.ofLp z * ψ₂.ofLp x) * (star (ψ₂.ofLp y) * star (ψ₁.ofLp z))
      = (∑ z : M → Bool, ψ₁.ofLp z * star (ψ₁.ofLp z)) * (ψ₂.ofLp x * star (ψ₂.ofLp y)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ = ψ₂.ofLp x * star (ψ₂.ofLp y) := by rw [hnorm1, one_mul]

end PartialTraceSubset

end Papers.arxiv_2309_09956
