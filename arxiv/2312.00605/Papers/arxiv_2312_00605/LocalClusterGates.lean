module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v4),
   https://arxiv.org/abs/2312.00605v4, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.TwistedFrobeniusCoproduct
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Papers.arxiv_2312_00605.TuraevAlgebra

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Section 5.2 (Part I): Local Cluster Gates, Teleportation Tensor, and Regular Representations

First half of Section 5.2 (`sec:reference`) of Gabriel Wong's *"Edge modes, extended TQFT, and
measurement based quantum computation"* (`arXiv:2312.00605v4`) under standard Lean axioms:
1. $X$-basis states `xKet`, `xBasisKet` (with `ofReal_sqrt_two_inv_sq`,
   `ofReal_sqrt_two_inv_pow_two_mul`), Hadamard gates `hadamardOp`, and `cphaseOp`.
2. Local Bell-pair preparation (`bellPrep_eq`), Bell measurement (`bellMeas_eq`), and 3-qubit MPS
   gate-teleportation circuit (`mpsCircuitTensor_eq`) matching `Matrix.bellState` and
   `pauliBasisMat`.
3. Two-qubit local left and right-inverse regular representations `blockLeftRep`, `blockRightRep`,
   and sitewise lifts `siteBlockLeftRep`, `siteBlockRightRep` acting on `latticeBasisKet`,
   intertwining `leftMul` and `rightInvMul` via `kleinLatEquiv`.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped InnerProductSpace Matrix
open QuantumInformation TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

/-! ### 1. X-Basis, Hadamard, and CPhase Operators on `QubitSpace n` -/

section SingleAndMultiQubitGates

theorem ofReal_sqrt_two_inv_sq :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem ofReal_sqrt_two_inv_pow_two_mul (N : ℕ) :
    (((Real.sqrt 2)⁻¹ ^ (2 * N) : ℝ) : ℂ) = (2⁻¹ : ℂ) ^ N := by
  rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, sq, ofReal_sqrt_two_inv_sq]

theorem bitSpin_and_not (a b : Bool) :
    bitSpin (a && !b) = bitSpin a * bitSpin (a && b) := by
  cases a <;> cases b <;> simp

theorem bitSpin_and_mul_and (a b c : Bool) :
    bitSpin (a && c) * bitSpin (b && c) = bitSpin ((a != b) && c) := by
  cases a <;> cases b <;> cases c <;> simp

/-- Multi-qubit $X$-eigenbasis ket
$|x\rangle_X = 2^{-n/2}\sum_z (-1)^{\langle x,z\rangle}|z\rangle$ on `QubitSpace n`. -/
noncomputable def xBasisKet {n : ℕ} (x : Fin n → Bool) : QubitSpace n :=
  WithLp.toLp 2 (fun z : Fin n → Bool ↦
    (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ))

theorem xBasisKet_def {n : ℕ} (x : Fin n → Bool) :
    xBasisKet x = WithLp.toLp 2 (fun z : Fin n → Bool ↦
      (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ)) := by
  rfl

@[simp] theorem xBasisKet_apply {n : ℕ} (x z : Fin n → Bool) :
    (xBasisKet x).ofLp z =
      (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ) := by
  rfl

theorem xBasisKet_eq_sum_ket {n : ℕ} (x : Fin n → Bool) :
    xBasisKet x = ∑ z : Fin n → Bool, (xBasisKet x).ofLp z • ket z := by
  ext y; simp [WithLp.ofLp_sum, Finset.sum_apply, ket_apply]

/-- Single-qubit $X$-eigenstate $|s\rangle_X \in \mathrm{QubitSpace}(1)$ (`|+⟩` for `false`,
`|-⟩` for `true`). -/
noncomputable def xKet (s : Bool) : QubitSpace 1 :=
  xBasisKet (fun _ ↦ s)

theorem xKet_def (s : Bool) : xKet s = xBasisKet (fun _ ↦ s) := by rfl

@[simp] theorem xKet_apply (s : Bool) (z : Fin 1 → Bool) :
    (xKet s).ofLp z = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (bitSpin (s && z 0) : ℂ) := by
  simp [xKet_def]

theorem xKet_eq_ket_add (s : Bool) :
    xKet s = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun _ ↦ false) + (bitSpin s : ℂ) • ket (fun _ ↦ true)) := by
  ext z
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ ↦ true) := by
    intro h; exact Bool.noConfusion (congrFun h 0)
  have hz : z = (fun _ ↦ false) ∨ z = (fun _ ↦ true) := by
    cases h : z 0
    · left; ext i; rw [Subsingleton.elim i 0, h]
    · right; ext i; rw [Subsingleton.elim i 0, h]
  rcases hz with rfl | rfl <;> simp [ket_apply, hne, hne.symm]

theorem pauliXOp_xBasisKet {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    pauliXOp i (xBasisKet x) = (bitSpin (x i) : ℂ) • xBasisKet x := by
  ext z
  simp only [pauliXOp_apply, xBasisKet_apply, PiLp.smul_apply, smul_eq_mul]
  have hprod : (∏ j : Fin n, (bitSpin (x j && bitFlip i z j) : ℂ)) =
      (bitSpin (x i) : ℂ) * ∏ j : Fin n, (bitSpin (x j && z j) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), bitFlip_same, bitSpin_and_not]
    have hrest : (∏ j ∈ Finset.univ.erase i, (bitSpin (x j && bitFlip i z j) : ℂ)) =
        ∏ j ∈ Finset.univ.erase i, (bitSpin (x j && z j) : ℂ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [bitFlip_ne z (Finset.mem_erase.mp hj).1]
    rw [hrest, Complex.ofReal_mul]; ring
  rw [hprod]; ring

@[simp] theorem pauliXOp_xKet (s : Bool) :
    pauliXOp 0 (xKet s) = (bitSpin s : ℂ) • xKet s :=
  pauliXOp_xBasisKet 0 (fun _ ↦ s)

theorem pauliZOp_xBasisKet {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    pauliZOp i (xBasisKet x) = xBasisKet (bitFlip i x) := by
  ext z
  simp only [pauliZOp_apply, xBasisKet_apply]
  have hprod : (∏ j : Fin n, (bitSpin (bitFlip i x j && z j) : ℂ)) =
      (bitSpin (z i) : ℂ) * ∏ j : Fin n, (bitSpin (x j && z j) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), bitFlip_same,
      Bool.and_comm (!x i), Bool.and_comm (x i), bitSpin_and_not]
    have hrest : (∏ j ∈ Finset.univ.erase i, (bitSpin (bitFlip i x j && z j) : ℂ)) =
        ∏ j ∈ Finset.univ.erase i, (bitSpin (x j && z j) : ℂ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [bitFlip_ne x (Finset.mem_erase.mp hj).1]
    rw [hrest, Complex.ofReal_mul]; ring
  rw [hprod]; ring

@[simp] theorem pauliZOp_xKet (s : Bool) : pauliZOp 0 (xKet s) = xKet (!s) := by
  have hbit : bitFlip (0 : Fin 1) (fun _ ↦ s) = fun _ ↦ !s := by
    ext i; rw [Subsingleton.elim i 0, bitFlip_same]
  rw [xKet_def, pauliZOp_xBasisKet, hbit, xKet_def]

theorem xBasisKet_orthonormal {n : ℕ} (x y : Fin n → Bool) :
    ⟪xBasisKet x, xBasisKet y⟫_ℂ = if x = y then 1 else 0 := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, xBasisKet_apply, map_mul, map_prod,
    Complex.conj_ofReal]
  have hterm : ∀ z : Fin n → Bool,
      ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (y i && z i) : ℂ)) *
        ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ)) =
      ((2⁻¹ : ℂ) ^ n) * ∏ i : Fin n, (bitSpin ((x i != y i) && z i) : ℂ) := by
    intro z
    have hc : (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) =
        (2⁻¹ : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, ← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have hp : (∏ i : Fin n, (bitSpin (y i && z i) : ℂ)) *
        (∏ i : Fin n, (bitSpin (x i && z i) : ℂ)) =
        ∏ i : Fin n, (bitSpin ((x i != y i) && z i) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Complex.ofReal_mul, bitSpin_and_mul_and]
        cases x i <;> cases y i <;> simp
    calc ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (y i && z i) : ℂ)) *
          ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ))
        = ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) *
            ((∏ i : Fin n, (bitSpin (y i && z i) : ℂ)) *
              (∏ i : Fin n, (bitSpin (x i && z i) : ℂ))) := by ring
      _ = ((2⁻¹ : ℂ) ^ n) * ∏ i : Fin n, (bitSpin ((x i != y i) && z i) : ℂ) := by rw [hc, hp]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun i b ↦ (bitSpin ((x i != y i) && b) : ℂ)]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, (bitSpin ((x i != y i) && b) : ℂ)) = if x i = y i then 2 else 0 := fun i ↦ by
    cases x i <;> cases y i <;> simp
  simp_rw [hfactor]
  split_ifs with hxy
  · simp [hxy]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi),
      mul_zero]

theorem orthonormal_xBasisKet (n : ℕ) : Orthonormal ℂ (xBasisKet (n := n)) :=
  orthonormal_iff_ite.mpr xBasisKet_orthonormal

@[simp] theorem xKet_orthonormal (s₁ s₂ : Bool) :
    ⟪xKet s₁, xKet s₂⟫_ℂ = if s₁ = s₂ then 1 else 0 := by
  rw [xKet_def, xKet_def, xBasisKet_orthonormal]
  have hiff : ((fun _ : Fin 1 ↦ s₁) = (fun _ : Fin 1 ↦ s₂)) ↔ s₁ = s₂ :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
  simp [hiff]

theorem eq_sum_inner_xBasisKet {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ x : Fin n → Bool, ⟪xBasisKet x, ψ⟫_ℂ • xBasisKet x := by
  ext z
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, xBasisKet_apply, map_mul, map_prod, Complex.conj_ofReal]
  have hswap : (∑ x : Fin n → Bool, (∑ y : Fin n → Bool,
        ψ.ofLp y * ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) *
          ∏ i : Fin n, (bitSpin (x i && y i) : ℂ))) *
        ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ))) =
      ∑ y : Fin n → Bool, ψ.ofLp y * ((2⁻¹ : ℂ) ^ n *
        ∑ x : Fin n → Bool, ∏ i : Fin n, (bitSpin (x i && (y i != z i)) : ℂ)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hc : (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) =
        (2⁻¹ : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, ← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have hp : (∏ i : Fin n, (bitSpin (x i && y i) : ℂ)) *
        (∏ i : Fin n, (bitSpin (x i && z i) : ℂ)) =
        ∏ i : Fin n, (bitSpin (x i && (y i != z i)) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Complex.ofReal_mul, Bool.and_comm (x i) (y i), Bool.and_comm (x i) (z i),
          bitSpin_and_mul_and, Bool.and_comm]
    calc (ψ.ofLp y * ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) *
            ∏ i : Fin n, (bitSpin (x i && y i) : ℂ))) *
          ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * ∏ i : Fin n, (bitSpin (x i && z i) : ℂ))
        = ψ.ofLp y * (((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) *
            ((∏ i, (bitSpin (x i && y i) : ℂ)) * (∏ i, (bitSpin (x i && z i) : ℂ)))) := by ring
      _ = ψ.ofLp y * ((2⁻¹ : ℂ) ^ n * ∏ i, (bitSpin (x i && (y i != z i)) : ℂ)) := by
          rw [hc, hp]
  rw [hswap]
  have hcol : ∀ y : Fin n → Bool, ((2⁻¹ : ℂ) ^ n *
      ∑ x : Fin n → Bool, ∏ i : Fin n, (bitSpin (x i && (y i != z i)) : ℂ)) =
      if y = z then 1 else 0 := fun y ↦ by
    rw [← Fintype.prod_sum fun i b ↦ (bitSpin (b && (y i != z i)) : ℂ)]
    have hf : ∀ i : Fin n, (∑ b : Bool, (bitSpin (b && (y i != z i)) : ℂ)) =
        if y i = z i then 2 else 0 := fun i ↦ by
      cases y i <;> cases z i <;> simp
    simp_rw [hf]
    split_ifs with hyz
    · simp [hyz]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hyz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi),
        mul_zero]
  simp_rw [hcol, mul_ite, mul_one, mul_zero]; simp

/-- Single-qubit Hadamard gate $H_i = \frac{1}{\sqrt{2}}(X_i + Z_i)$ acting on qubit `i`. -/
noncomputable def hadamardOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliXOp i + pauliZOp i)

theorem hadamardOp_def {n : ℕ} (i : Fin n) :
    hadamardOp i = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliXOp i + pauliZOp i) := by rfl

@[simp] theorem hadamardOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    hadamardOp i ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliXOp i ψ + pauliZOp i ψ) := by rfl

theorem hadamardOp_isSymmetric {n : ℕ} (i : Fin n) : (hadamardOp i).IsSymmetric := by
  rw [hadamardOp_def]
  exact ((isSymmetric_pauliXOp i).add (isSymmetric_pauliZOp i)).smul (Complex.conj_ofReal _)

@[simp] theorem hadamardOp_comp_self {n : ℕ} (i : Fin n) :
    hadamardOp i ∘ₗ hadamardOp i = LinearMap.id := by
  rw [hadamardOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ofReal_sqrt_two_inv_sq,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, pauliXOp_comp_self,
    pauliZOp_comp_self]
  have hanti : pauliXOp i ∘ₗ pauliZOp i + pauliZOp i ∘ₗ pauliXOp i = 0 :=
    anticommutatorOp_pauliXOp_pauliZOp_same i
  refine LinearMap.ext fun ψ ↦ ?_
  have hx := LinearMap.congr_fun hanti ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
  calc (2⁻¹ : ℂ) • (ψ + pauliXOp i (pauliZOp i ψ) + (pauliZOp i (pauliXOp i ψ) + ψ))
      = (2⁻¹ : ℂ) • ((ψ + ψ) + (pauliXOp i (pauliZOp i ψ) + pauliZOp i (pauliXOp i ψ))) := by
        abel_nf
    _ = (2⁻¹ : ℂ) • (2 : ℂ) • ψ := by rw [hx, add_zero, ← two_smul ℂ]
    _ = ψ := by rw [smul_smul]; norm_num

theorem hadamardOp_apply_hadamardOp {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    hadamardOp i (hadamardOp i ψ) = ψ :=
  DFunLike.congr_fun (hadamardOp_comp_self i) ψ

theorem hadamardOp_comp_pauliXOp {n : ℕ} (i : Fin n) :
    hadamardOp i ∘ₗ pauliXOp i = pauliZOp i ∘ₗ hadamardOp i := by
  rw [hadamardOp_def, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp,
    LinearMap.comp_add, pauliXOp_comp_self, ← pauliZOp_comp_self i, add_comm]

theorem hadamardOp_comp_pauliZOp {n : ℕ} (i : Fin n) :
    hadamardOp i ∘ₗ pauliZOp i = pauliXOp i ∘ₗ hadamardOp i := by
  rw [hadamardOp_def, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp,
    LinearMap.comp_add, pauliZOp_comp_self, ← pauliXOp_comp_self i, add_comm]

theorem hadamardOp_pauliXOp {n : ℕ} (i : Fin n) :
    hadamardOp i ∘ₗ pauliXOp i ∘ₗ hadamardOp i = pauliZOp i := by
  rw [← LinearMap.comp_assoc, hadamardOp_comp_pauliXOp, LinearMap.comp_assoc,
    hadamardOp_comp_self, LinearMap.comp_id]

theorem hadamardOp_pauliZOp {n : ℕ} (i : Fin n) :
    hadamardOp i ∘ₗ pauliZOp i ∘ₗ hadamardOp i = pauliXOp i := by
  rw [← LinearMap.comp_assoc, hadamardOp_comp_pauliZOp, LinearMap.comp_assoc,
    hadamardOp_comp_self, LinearMap.comp_id]

theorem hadamardOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hadamardOp i (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (bitFlip i x) + (bitSpin (x i) : ℂ) • ket x) := by
  rw [hadamardOp_apply, pauliXOp_ket, pauliZOp_ket]

theorem hadamardOp_xBasisKet {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hadamardOp i (xBasisKet x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ((bitSpin (x i) : ℂ) • xBasisKet x + xBasisKet (bitFlip i x)) := by
  rw [hadamardOp_apply, pauliXOp_xBasisKet, pauliZOp_xBasisKet]

theorem hadamardOp_ket_finOne (s : Bool) :
    hadamardOp 0 (ket (fun _ ↦ s)) = xKet s := by
  rw [hadamardOp_ket, xKet_eq_ket_add]
  have hflip : bitFlip (0 : Fin 1) (fun _ ↦ s) = fun _ ↦ !s := by
    ext i; rw [Subsingleton.elim i 0, bitFlip_same]
  rw [hflip]; cases s <;> simp [add_comm]

theorem hadamardOp_xKet (s : Bool) :
    hadamardOp 0 (xKet s) = ket (fun _ ↦ s) := by
  rw [← hadamardOp_ket_finOne s, hadamardOp_apply_hadamardOp]

/-- Controlled-$Z$ gate $\mathrm{CZ}_{i,j}|x\rangle = (-1)^{x_i x_j}|x\rangle$ on
`QubitSpace n`. -/
def cphaseOp {n : ℕ} (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ if x i && x j then -1 else 1)

theorem cphaseOp_def {n : ℕ} (i j : Fin n) :
    cphaseOp i j = diagBasisOp (fun x ↦ if x i && x j then -1 else 1) := by rfl

@[simp] theorem cphaseOp_apply {n : ℕ} (i j : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (cphaseOp i j ψ).ofLp x = (bitSpin (x i && x j) : ℂ) * ψ.ofLp x := by rfl

theorem cphaseOp_ket {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    cphaseOp i j (ket x) = (bitSpin (x i && x j) : ℂ) • ket x :=
  diagBasisOp_ket _ x

theorem cphaseOp_swap {n : ℕ} (i j : Fin n) : cphaseOp i j = cphaseOp j i := by
  ext ψ x; simp [Bool.and_comm]

theorem cphaseOp_isSymmetric {n : ℕ} (i j : Fin n) : (cphaseOp i j).IsSymmetric :=
  isSymmetric_diagBasisOp _

@[simp] theorem cphaseOp_comp_self {n : ℕ} (i j : Fin n) :
    cphaseOp i j ∘ₗ cphaseOp i j = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]

theorem cphaseOp_comm {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    cphaseOp i₁ j₁ ∘ₗ cphaseOp i₂ j₂ = cphaseOp i₂ j₂ ∘ₗ cphaseOp i₁ j₁ := by
  ext ψ x; simp [mul_left_comm]

theorem commute_cphaseOp {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    Commute (cphaseOp i₁ j₁) (cphaseOp i₂ j₂) :=
  cphaseOp_comm i₁ j₁ i₂ j₂

theorem cphaseOp_comm_pauliZOp {n : ℕ} (i j k : Fin n) :
    cphaseOp i j ∘ₗ pauliZOp k = pauliZOp k ∘ₗ cphaseOp i j := by
  ext ψ x; simp [mul_left_comm]

theorem cphaseOp_conj_pauliXOp {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cphaseOp i j ∘ₗ pauliXOp i ∘ₗ cphaseOp i j = pauliXOp i ∘ₗ pauliZOp j := by
  ext ψ x
  simp only [LinearMap.comp_apply, cphaseOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_same,
    bitFlip_ne _ hij.symm]
  have h : (bitSpin (x i && x j) : ℂ) * (bitSpin (!x i && x j) : ℂ) = (bitSpin (x j) : ℂ) := by
    rw [← Complex.ofReal_mul]
    cases x i <;> cases x j <;> simp
  rw [← mul_assoc, h]

end SingleAndMultiQubitGates

/-! ### 2. Bell Preparation, Bell Measurement, and 3-Qubit MPS Circuit -/

section LocalCircuits

private noncomputable def bellKet200 : QubitSpace 2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket ![false, false] + ket ![true, true])

/-- Computational-basis Bell state $|B_{s_1 s_2}\rangle = X_0^{s_2} Z_0^{s_1} |B_{00}\rangle$ in
`QubitSpace 2`. -/
noncomputable def bellKet2 : Bool × Bool → QubitSpace 2
  | (false, false) => bellKet200
  | (true, false) => pauliZOp 0 bellKet200
  | (false, true) => pauliXOp 0 bellKet200
  | (true, true) => pauliXOp 0 (pauliZOp 0 bellKet200)

theorem bellKet2_false_false :
    bellKet2 (false, false) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket ![false, false] + ket ![true, true]) := by rfl

theorem bellKet2_def (s₁ s₂ : Bool) :
    bellKet2 (s₁, s₂) = (if s₂ then pauliXOp 0 else LinearMap.id)
      ((if s₁ then pauliZOp 0 else LinearMap.id) (bellKet2 (false, false))) := by
  cases s₁ <;> cases s₂ <;> rfl

theorem bellKet2_false_false_eq_bellState (x : Fin 2 → Bool) :
    (bellKet2 (false, false)).ofLp x =
      Matrix.bellState (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1)) := by
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx, bellKet2_false_false]
  cases x 0 <;> cases x 1 <;>
    simp [ket_apply, Matrix.bellState_apply, finTwoEquiv]

theorem bellPrep_eq :
    hadamardOp 0 (cphaseOp 0 1 (xBasisKet ![false, false])) = bellKet2 (false, false) := by
  ext z
  have hz : z = ![z 0, z 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hne : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; exact Bool.noConfusion (congrFun h 0)
  rw [hz, bellKet2_false_false]
  simp only [hadamardOp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, pauliXOp_apply,
    pauliZOp_apply, cphaseOp_apply, xBasisKet_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Bool.false_and, bitSpin_false, Complex.ofReal_one, mul_one, ket_apply]
  cases z 0 <;> cases z 1 <;>
    simp [bitFlip_apply, hne, hne.symm] <;> ring

theorem bellMeas_eq (s₁ s₂ : Bool) :
    (cphaseOp 0 1 ∘ₗ hadamardOp 0) (bellKet2 (s₁, s₂)) = xBasisKet ![s₂, s₁] := by
  have h00 : (cphaseOp 0 1 ∘ₗ hadamardOp 0) (bellKet2 (false, false)) =
      xBasisKet ![false, false] := by
    rw [← bellPrep_eq, LinearMap.comp_apply, hadamardOp_apply_hadamardOp,
      ← LinearMap.comp_apply (cphaseOp 0 1), cphaseOp_comp_self, LinearMap.id_apply]
  have hz1 : pauliZOp 1 (bellKet2 (false, false)) = pauliZOp 0 (bellKet2 (false, false)) := by
    ext z
    have hz : z = ![z 0, z 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hz, bellKet2_false_false]
    cases z 0 <;> cases z 1 <;> simp [ket_apply]
  have hcomm : hadamardOp (0 : Fin 2) ∘ₗ pauliZOp (1 : Fin 2) =
      pauliZOp (1 : Fin 2) ∘ₗ hadamardOp (0 : Fin 2) := by
    ext ψ x; simp [hadamardOp_apply, pauliXOp_apply, pauliZOp_apply,
      bitFlip_ne x (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hconj : (cphaseOp 0 1 ∘ₗ hadamardOp 0) (bellKet2 (s₁, s₂)) =
      (if s₁ then pauliZOp 1 else LinearMap.id) ((if s₂ then pauliZOp 0 else LinearMap.id)
        ((cphaseOp 0 1 ∘ₗ hadamardOp 0) (bellKet2 (false, false)))) := by
    rw [bellKet2_def s₁ s₂]
    cases s₁ <;> cases s₂
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply, LinearMap.id_apply]
      rw [← LinearMap.comp_apply (hadamardOp 0), hadamardOp_comp_pauliXOp, LinearMap.comp_apply,
        ← LinearMap.comp_apply (cphaseOp 0 1), cphaseOp_comm_pauliZOp, LinearMap.comp_apply]
    · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply, LinearMap.id_apply, ← hz1]
      rw [← LinearMap.comp_apply (hadamardOp 0), hcomm, LinearMap.comp_apply,
        ← LinearMap.comp_apply (cphaseOp 0 1), cphaseOp_comm_pauliZOp, LinearMap.comp_apply]
    · simp only [↓reduceIte, LinearMap.comp_apply, ← hz1]
      rw [← LinearMap.comp_apply (hadamardOp 0), hadamardOp_comp_pauliXOp, LinearMap.comp_apply,
        ← LinearMap.comp_apply (cphaseOp 0 1), cphaseOp_comm_pauliZOp, LinearMap.comp_apply,
        ← LinearMap.comp_apply (hadamardOp 0), hcomm, LinearMap.comp_apply,
        ← LinearMap.comp_apply (cphaseOp 0 1), cphaseOp_comm_pauliZOp, LinearMap.comp_apply,
        ← LinearMap.comp_apply (pauliZOp 0),
        eq_of_sub_eq_zero (commutatorOp_pauliZOp (0 : Fin 2) (1 : Fin 2)),
        LinearMap.comp_apply]
  rw [hconj, h00]
  cases s₁ <;> cases s₂ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.id_apply, pauliZOp_xBasisKet,
      bitFlip_apply] <;>
    congr 1 <;> ext i <;> fin_cases i <;> simp

theorem inner_bellKet2_eq (s₁ s₂ : Bool) (ψ : QubitSpace 2) :
    ⟪bellKet2 (s₁, s₂), ψ⟫_ℂ =
      ⟪xBasisKet ![s₂, s₁], (cphaseOp 0 1 ∘ₗ hadamardOp 0) ψ⟫_ℂ := by
  rw [← bellMeas_eq s₁ s₂, LinearMap.comp_apply, cphaseOp_isSymmetric 0 1,
    hadamardOp_isSymmetric 0]
  simp only [LinearMap.comp_apply, ← LinearMap.comp_apply (cphaseOp 0 1) (cphaseOp 0 1),
    cphaseOp_comp_self, LinearMap.id_apply, hadamardOp_apply_hadamardOp]

@[simp] theorem bellKet2_orthonormal (p q : Bool × Bool) :
    ⟪bellKet2 p, bellKet2 q⟫_ℂ = if p = q then 1 else 0 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  rw [inner_bellKet2_eq, bellMeas_eq, xBasisKet_orthonormal]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    have hp2 : p₂ = q₂ := by simpa using congrFun h1 0
    have hp1 : p₁ = q₁ := by simpa using congrFun h1 1
    exact Prod.ext hp1 hp2
  · exfalso; apply h1; cases h2; rfl
  · rfl

/-- Embed $\psi \in \mathrm{QubitSpace}(1)$ into $\psi \otimes |+\rangle \otimes |+\rangle \in
\mathrm{QubitSpace}(3)$ (`MPSt-1.png`). -/
noncomputable def embedInPlusPlus : QubitSpace 1 →ₗ[ℂ] QubitSpace 3 where
  toFun ψ := WithLp.toLp 2 (fun z : Fin 3 → Bool ↦
    ψ.ofLp (fun _ ↦ z 0) * (xKet false).ofLp (fun _ ↦ z 1) * (xKet false).ofLp (fun _ ↦ z 2))
  map_add' ψ φ := by ext z; simp [add_mul]
  map_smul' c ψ := by ext z; simp [mul_assoc]

theorem embedInPlusPlus_def (ψ : QubitSpace 1) :
    embedInPlusPlus ψ = WithLp.toLp 2 (fun z : Fin 3 → Bool ↦
      ψ.ofLp (fun _ ↦ z 0) * (xKet false).ofLp (fun _ ↦ z 1) *
        (xKet false).ofLp (fun _ ↦ z 2)) := by rfl

@[simp] theorem embedInPlusPlus_apply (ψ : QubitSpace 1) (z : Fin 3 → Bool) :
    (embedInPlusPlus ψ).ofLp z = (2⁻¹ : ℂ) * ψ.ofLp (fun _ ↦ z 0) := by
  rw [embedInPlusPlus_def]
  simp only [xKet_apply, Bool.false_and, bitSpin_false, Complex.ofReal_one, mul_one]
  rw [mul_assoc, ofReal_sqrt_two_inv_sq, mul_comm]

/-- Project wires `0` and `1` of a 3-qubit state onto
$\langle s_1|_{X,0} \otimes \langle s_2|_{X,1}$, leaving wire `2` in `QubitSpace 1`. -/
noncomputable def projWires01 (s₁ s₂ : Bool) : QubitSpace 3 →ₗ[ℂ] QubitSpace 1 where
  toFun Φ := WithLp.toLp 2 (fun z₂ : Fin 1 → Bool ↦ ∑ b₀ : Bool, ∑ b₁ : Bool,
    starRingEnd ℂ ((xKet s₁).ofLp (fun _ ↦ b₀)) *
      starRingEnd ℂ ((xKet s₂).ofLp (fun _ ↦ b₁)) * Φ.ofLp ![b₀, b₁, z₂ 0])
  map_add' Φ₁ Φ₂ := by ext z₂; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := by
    ext z₂; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem projWires01_def (s₁ s₂ : Bool) (Φ : QubitSpace 3) :
    projWires01 s₁ s₂ Φ = WithLp.toLp 2 (fun z₂ : Fin 1 → Bool ↦ ∑ b₀ : Bool, ∑ b₁ : Bool,
      starRingEnd ℂ ((xKet s₁).ofLp (fun _ ↦ b₀)) *
        starRingEnd ℂ ((xKet s₂).ofLp (fun _ ↦ b₁)) * Φ.ofLp ![b₀, b₁, z₂ 0]) := by rfl

@[simp] theorem projWires01_apply (s₁ s₂ : Bool) (Φ : QubitSpace 3) (z₂ : Fin 1 → Bool) :
    (projWires01 s₁ s₂ Φ).ofLp z₂ = (2⁻¹ : ℂ) * ∑ b₀ : Bool, ∑ b₁ : Bool,
      (bitSpin (s₁ && b₀) : ℂ) * (bitSpin (s₂ && b₁) : ℂ) * Φ.ofLp ![b₀, b₁, z₂ 0] := by
  rw [projWires01_def]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  simp only [xKet_apply, map_mul, Complex.conj_ofReal]
  calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (bitSpin (s₁ && b₀) : ℂ)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (bitSpin (s₂ && b₁) : ℂ)) * Φ.ofLp ![b₀, b₁, z₂ 0]
      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ((bitSpin (s₁ && b₀) : ℂ) * (bitSpin (s₂ && b₁) : ℂ) * Φ.ofLp ![b₀, b₁, z₂ 0]) := by
        ring
    _ = _ := by rw [ofReal_sqrt_two_inv_sq]

/-- Teleported single-qubit gate $X^{s_2} Z^{s_1}$ implemented by outcomes $(s_1, s_2)$. -/
def mpsGateOp (s₁ s₂ : Bool) : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  (if s₂ then pauliXOp 0 else LinearMap.id) ∘ₗ (if s₁ then pauliZOp 0 else LinearMap.id)

theorem mpsGateOp_def (s₁ s₂ : Bool) :
    mpsGateOp s₁ s₂ =
      (if s₂ then pauliXOp 0 else LinearMap.id) ∘ₗ
        (if s₁ then pauliZOp 0 else LinearMap.id) := by rfl

@[simp] theorem mpsGateOp_apply (s₁ s₂ : Bool) (ψ : QubitSpace 1) (z : Fin 1 → Bool) :
    (mpsGateOp s₁ s₂ ψ).ofLp z =
      (bitSpin (s₁ && (xor s₂ (z 0))) : ℂ) * ψ.ofLp (fun _ ↦ xor s₂ (z 0)) := by
  have hz : z = fun _ ↦ z 0 := funext fun i ↦ congrArg z (Subsingleton.elim i 0)
  have hflip : Function.update z 0 (!z 0) = fun _ ↦ !z 0 := by
    ext i; rw [Subsingleton.elim i 0, Function.update_self]
  rw [mpsGateOp_def, LinearMap.comp_apply]
  cases s₁ <;> cases s₂ <;> simp [bitFlip_apply, hflip, ← hz]

/-- Canonical map `Bool → ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl
@[simp] theorem boolToZMod2_eq_one_iff (b : Bool) : boolToZMod2 b = 1 ↔ b = true := by
  cases b <;> decide

/-- Canonical map `ZMod 2 → Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by rfl
@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by rfl
@[simp] theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl
@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

theorem mpsGateOp_eq_pauliBasisMat (s₁ s₂ : Bool) :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ mpsGateOp s₁ s₂ ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin
        (pauliBasisMat (Multiplicative.ofAdd (boolToZMod2 s₂, boolToZMod2 s₁))) := by
  ext ψ a
  cases s₁ <;> cases s₂ <;> fin_cases a <;>
    simp [mpsGateOp_def, pauliBasisMat_def, finTwoEquiv, bitFlip_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

theorem mpsCircuitTensor_eq (s₁ s₂ : Bool) (ψ : QubitSpace 1) :
    projWires01 s₁ s₂ (cphaseOp 1 2 (cphaseOp 0 1 (embedInPlusPlus ψ))) =
      (1 / 2 : ℂ) • mpsGateOp s₁ s₂ ψ := by
  ext z₂
  simp only [projWires01_apply, cphaseOp_apply, embedInPlusPlus_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, PiLp.smul_apply, mpsGateOp_apply, smul_eq_mul]
  have hsum_b₁ : ∀ b₀ : Bool, (∑ b₁ : Bool, (bitSpin (s₁ && b₀) : ℂ) * (bitSpin (s₂ && b₁) : ℂ) *
      ((bitSpin (b₁ && z₂ 0) : ℂ) * ((bitSpin (b₀ && b₁) : ℂ) *
        ((2⁻¹ : ℂ) * ψ.ofLp (fun _ ↦ b₀))))) =
      if b₀ = xor s₂ (z₂ 0) then (bitSpin (s₁ && b₀) : ℂ) * ψ.ofLp (fun _ ↦ b₀) else 0 := by
    intro b₀; cases b₀ <;> cases s₂ <;> cases z₂ 0 <;> simp <;> ring
  have hinner : (∑ b₀ : Bool, ∑ b₁ : Bool, (bitSpin (s₁ && b₀) : ℂ) * (bitSpin (s₂ && b₁) : ℂ) *
      ((bitSpin (b₁ && z₂ 0) : ℂ) * ((bitSpin (b₀ && b₁) : ℂ) *
        ((2⁻¹ : ℂ) * ψ.ofLp (fun _ ↦ b₀))))) =
      ∑ b₀ : Bool,
        if b₀ = xor s₂ (z₂ 0) then (bitSpin (s₁ && b₀) : ℂ) * ψ.ofLp (fun _ ↦ b₀) else 0 :=
    Finset.sum_congr rfl fun b₀ _ ↦ hsum_b₁ b₀
  rw [hinner]
  cases s₂ <;> cases z₂ 0 <;> simp

end LocalCircuits

/-! ### 3. 2-Qubit Lattice Regular Representations `l̃`, `r̃` and Block Basis -/

section LatticeRegularReps

/-- Even-indexed qubit `2 * k` belonging to block `k : Fin N`. -/
def evenSite {N : ℕ} (k : Fin N) : Fin (2 * N) := ⟨2 * k.val, by omega⟩

/-- Odd-indexed qubit `2 * k + 1` belonging to block `k : Fin N`. -/
def oddSite {N : ℕ} (k : Fin N) : Fin (2 * N) := ⟨2 * k.val + 1, by omega⟩

@[simp] theorem evenSite_val {N : ℕ} (k : Fin N) : (evenSite k).val = 2 * k.val := by rfl
@[simp] theorem oddSite_val {N : ℕ} (k : Fin N) : (oddSite k).val = 2 * k.val + 1 := by rfl
theorem evenSite_ne_oddSite {N : ℕ} (k₁ k₂ : Fin N) : evenSite k₁ ≠ oddSite k₂ := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega
theorem evenSite_injective {N : ℕ} : Function.Injective (evenSite (N := N)) := by
  intro k₁ k₂ h; exact Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)
theorem oddSite_injective {N : ℕ} : Function.Injective (oddSite (N := N)) := by
  intro k₁ k₂ h; exact Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)

/-- Two-bit assignment `(b, a)` associated with `g = (a, b) ∈ KleinFour` (`wire 0 ↦ b`,
`wire 1 ↦ a`). -/
def kleinToBits (g : KleinFour) : Fin 2 → Bool :=
  ![zmod2ToBool g.toAdd.2, zmod2ToBool g.toAdd.1]

theorem kleinToBits_def (g : KleinFour) :
    kleinToBits g = ![zmod2ToBool g.toAdd.2, zmod2ToBool g.toAdd.1] := by rfl
@[simp] theorem kleinToBits_zero (g : KleinFour) :
    kleinToBits g 0 = zmod2ToBool g.toAdd.2 := by rfl
@[simp] theorem kleinToBits_one (g : KleinFour) :
    kleinToBits g 1 = zmod2ToBool g.toAdd.1 := by rfl

/-- Equivalence `KleinFour ≃ (Fin 2 → Bool)` sending `(a, b)` to `![b, a]`. -/
def kleinToBitsEquiv : KleinFour ≃ (Fin 2 → Bool) where
  toFun := kleinToBits
  invFun x := Multiplicative.ofAdd (boolToZMod2 (x 1), boolToZMod2 (x 0))
  left_inv g := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    simp [kleinToBits]
  right_inv x := by ext i; fin_cases i <;> simp [kleinToBits]

@[simp] theorem kleinToBitsEquiv_apply (g : KleinFour) :
    kleinToBitsEquiv g = kleinToBits g := by rfl

/-- Equivalence `(Fin N → KleinFour) ≃ (Fin (2 * N) → Bool)` encoding `N` two-qubit blocks. -/
def latticeKleinEquiv (N : ℕ) : (Fin N → KleinFour) ≃ (Fin (2 * N) → Bool) where
  toFun hs a :=
    kleinToBits (hs ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩)
      ⟨a.val % 2, Nat.mod_lt _ (by norm_num)⟩
  invFun x k := kleinToBitsEquiv.symm ![x (evenSite k), x (oddSite k)]
  left_inv hs := by
    funext k
    have hbits : (![kleinToBits (hs ⟨(evenSite k).val / 2,
            Nat.div_lt_of_lt_mul (evenSite k).isLt⟩)
          ⟨(evenSite k).val % 2, Nat.mod_lt _ (by norm_num)⟩,
        kleinToBits (hs ⟨(oddSite k).val / 2,
            Nat.div_lt_of_lt_mul (oddSite k).isLt⟩)
          ⟨(oddSite k).val % 2, Nat.mod_lt _ (by norm_num)⟩] : Fin 2 → Bool) =
        kleinToBits (hs k) := by
      ext i; fin_cases i
      · have hd : (2 * k.val) / 2 = k.val := by omega
        have hm : (2 * k.val) % 2 = 0 := by omega
        simp [evenSite_val, hd, hm]
      · have hd : (2 * k.val + 1) / 2 = k.val := by omega
        have hm : (2 * k.val + 1) % 2 = 1 := by omega
        simp [oddSite_val, hd, hm]
    dsimp only
    rw [hbits, ← kleinToBitsEquiv_apply, kleinToBitsEquiv.symm_apply_apply]
  right_inv x := by
    ext a
    dsimp only
    change (kleinToBitsEquiv (kleinToBitsEquiv.symm
      ![x (evenSite ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩),
        x (oddSite ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩)]))
      ⟨a.val % 2, Nat.mod_lt _ (by norm_num)⟩ = x a
    rw [kleinToBitsEquiv.apply_symm_apply]
    rcases Nat.mod_two_eq_zero_or_one a.val with hmod | hmod
    · simp only [hmod]
      exact congrArg x (Fin.ext (by simp [evenSite_val]; omega))
    · simp only [hmod]
      exact congrArg x (Fin.ext (by simp [oddSite_val]; omega))

@[simp] theorem latticeKleinEquiv_evenSite {N : ℕ} (hs : Fin N → KleinFour) (k : Fin N) :
    latticeKleinEquiv N hs (evenSite k) = zmod2ToBool (hs k).toAdd.2 := by
  have hd : (2 * k.val) / 2 = k.val := by omega
  have hm : (2 * k.val) % 2 = 0 := by omega
  simp [latticeKleinEquiv, evenSite_val, hd, hm]

@[simp] theorem latticeKleinEquiv_oddSite {N : ℕ} (hs : Fin N → KleinFour) (k : Fin N) :
    latticeKleinEquiv N hs (oddSite k) = zmod2ToBool (hs k).toAdd.1 := by
  have hd : (2 * k.val + 1) / 2 = k.val := by omega
  have hm : (2 * k.val + 1) % 2 = 1 := by omega
  simp [latticeKleinEquiv, oddSite_val, hd, hm]

/-- Lattice $X$-basis state $|h_0, \ldots, h_{N-1}\rangle_{\mathrm{lat}} \in
\mathrm{QubitSpace}(2N)$ indexed by `hs : Fin N → KleinFour`. -/
noncomputable def latticeBasisKet {N : ℕ} (hs : Fin N → KleinFour) : QubitSpace (2 * N) :=
  xBasisKet (latticeKleinEquiv N hs)

theorem latticeBasisKet_def {N : ℕ} (hs : Fin N → KleinFour) :
    latticeBasisKet hs = xBasisKet (latticeKleinEquiv N hs) := by rfl

@[simp] theorem latticeBasisKet_orthonormal {N : ℕ} (hs₁ hs₂ : Fin N → KleinFour) :
    ⟪latticeBasisKet hs₁, latticeBasisKet hs₂⟫_ℂ = if hs₁ = hs₂ then 1 else 0 := by
  rw [latticeBasisKet_def, latticeBasisKet_def, xBasisKet_orthonormal]
  simp only [(latticeKleinEquiv N).apply_eq_iff_eq]

theorem eq_sum_inner_latticeBasisKet {N : ℕ} (ψ : QubitSpace (2 * N)) :
    ψ = ∑ hs : Fin N → KleinFour, ⟪latticeBasisKet hs, ψ⟫_ℂ • latticeBasisKet hs := by
  conv_lhs => rw [eq_sum_inner_xBasisKet ψ]
  exact (Fintype.sum_equiv (latticeKleinEquiv N) _ _ fun _ ↦ rfl).symm

/-- Sitewise 2-qubit left regular projective representation $\tilde{l}_k(g)$ acting on block `k`
(`evenSite k`, `oddSite k`). -/
def siteBlockLeftRep {N : ℕ} (k : Fin N) (g : KleinFour) :
    QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (if g.toAdd.2 = 1 then pauliZOp (evenSite k) else LinearMap.id) ∘ₗ
    (if g.toAdd.1 = 1 then pauliZOp (oddSite k) else LinearMap.id) ∘ₗ
    (if g.toAdd.2 = 1 then pauliXOp (oddSite k) else LinearMap.id)

theorem siteBlockLeftRep_def {N : ℕ} (k : Fin N) (g : KleinFour) :
    siteBlockLeftRep k g =
      (if g.toAdd.2 = 1 then pauliZOp (evenSite k) else LinearMap.id) ∘ₗ
        (if g.toAdd.1 = 1 then pauliZOp (oddSite k) else LinearMap.id) ∘ₗ
        (if g.toAdd.2 = 1 then pauliXOp (oddSite k) else LinearMap.id) := by rfl

/-- Single-block 2-qubit left regular projective representation $\tilde{l}(g)$ (Eq. 1131). -/
def blockLeftRep (g : KleinFour) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  siteBlockLeftRep (N := 1) 0 g

theorem blockLeftRep_def (g : KleinFour) :
    blockLeftRep g = siteBlockLeftRep (N := 1) 0 g := by rfl

/-- Repaired sitewise 2-qubit right-inverse regular projective representation $\tilde{r}_k(g)$
acting on block `k` (`evenSite k`, `oddSite k`). -/
def siteBlockRightRep {N : ℕ} (k : Fin N) (g : KleinFour) :
    QubitSpace (2 * N) →ₗ[ℂ] QubitSpace (2 * N) :=
  (if g.toAdd.1 = 1 then pauliXOp (evenSite k) else LinearMap.id) ∘ₗ
    (if g.toAdd.2 = 1 then pauliZOp (evenSite k) else LinearMap.id) ∘ₗ
    (if g.toAdd.1 = 1 then pauliZOp (oddSite k) else LinearMap.id)

theorem siteBlockRightRep_def {N : ℕ} (k : Fin N) (g : KleinFour) :
    siteBlockRightRep k g =
      (if g.toAdd.1 = 1 then pauliXOp (evenSite k) else LinearMap.id) ∘ₗ
        (if g.toAdd.2 = 1 then pauliZOp (evenSite k) else LinearMap.id) ∘ₗ
        (if g.toAdd.1 = 1 then pauliZOp (oddSite k) else LinearMap.id) := by rfl

/-- Repaired single-block 2-qubit right-inverse regular representation $\tilde{r}(g)$. -/
def blockRightRep (g : KleinFour) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  siteBlockRightRep (N := 1) 0 g

theorem blockRightRep_def (g : KleinFour) :
    blockRightRep g = siteBlockRightRep (N := 1) 0 g := by rfl

theorem zmod2_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : ZMod 2, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

theorem kleinFour_cases {P : KleinFour → Prop}
    (h00 : P 1) (h10 : P (Multiplicative.ofAdd (1, 0)))
    (h01 : P (Multiplicative.ofAdd (0, 1))) (h11 : P (Multiplicative.ofAdd (1, 1))) :
    ∀ g : KleinFour, P g := fun g ↦ by
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  induction a using zmod2_cases <;> induction b using zmod2_cases <;> assumption

theorem pauliZ_comp_pauliX_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pauliZOp i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliZOp i :=
  eq_of_sub_eq_zero (commutatorOp_pauliZOp_pauliXOp_of_ne hij)

theorem pauliZ_comp_pauliZ {n : ℕ} (i j : Fin n) :
    pauliZOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliZOp i :=
  eq_of_sub_eq_zero (commutatorOp_pauliZOp i j)

theorem pauliX_comp_pauliX {n : ℕ} (i j : Fin n) :
    pauliXOp i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliXOp i :=
  eq_of_sub_eq_zero (commutatorOp_pauliXOp i j)

theorem commute_pauliXOp {n : ℕ} (i j : Fin n) : Commute (pauliXOp i) (pauliXOp j) :=
  pauliX_comp_pauliX i j

theorem pauliX_comp_pauliZ_same {n : ℕ} (i : Fin n) :
    pauliXOp i ∘ₗ pauliZOp i = -(pauliZOp i ∘ₗ pauliXOp i) :=
  eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliZOp_same i)

@[simp] theorem siteBlockLeftRep_one {N : ℕ} (k : Fin N) :
    siteBlockLeftRep k 1 = LinearMap.id := by
  simp [siteBlockLeftRep_def]

@[simp] theorem blockLeftRep_one : blockLeftRep 1 = LinearMap.id :=
  siteBlockLeftRep_one (N := 1) 0

@[simp] theorem siteBlockRightRep_one {N : ℕ} (k : Fin N) :
    siteBlockRightRep k 1 = LinearMap.id := by
  simp [siteBlockRightRep_def]

@[simp] theorem blockRightRep_one : blockRightRep 1 = LinearMap.id :=
  siteBlockRightRep_one (N := 1) 0

private lemma bitSpin_sq (b : Bool) : (bitSpin b : ℂ) ^ 2 = 1 := by
  cases b <;> simp

private lemma bitFlip_comm_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  ext a
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [bitFlip_eval, hai, haj, hij, hij.symm]

theorem siteBlockLeftRep_comp {N : ℕ} (k : Fin N) (h g : KleinFour) :
    siteBlockLeftRep k h ∘ₗ siteBlockLeftRep k g =
      (kleinFourCocycle ℂ h g : ℂ) • siteBlockLeftRep k (h * g) := by
  have hne : evenSite k ≠ oddSite k := evenSite_ne_oddSite k k
  ext ψ x
  induction h using kleinFour_cases <;> induction g using kleinFour_cases <;>
    simp [siteBlockLeftRep_def, kleinFourCocycle_def,
      show (1 : ZMod 2) + 1 = 0 by decide,
      bitFlip_bitFlip, bitFlip_ne _ hne, bitFlip_same] <;>
    ring_nf <;> simp [bitSpin_sq]

theorem blockLeftRep_comp (h g : KleinFour) :
    blockLeftRep h ∘ₗ blockLeftRep g = (kleinFourCocycle ℂ h g : ℂ) • blockLeftRep (h * g) :=
  siteBlockLeftRep_comp (N := 1) 0 h g

theorem siteBlockRightRep_comp {N : ℕ} (k : Fin N) (h₁ h₂ : KleinFour) :
    siteBlockRightRep k h₁ ∘ₗ siteBlockRightRep k h₂ =
      (((kleinFourCocycle ℂ h₁ h₂)⁻¹ : ℂˣ) : ℂ) • siteBlockRightRep k (h₁ * h₂) := by
  have hne : evenSite k ≠ oddSite k := evenSite_ne_oddSite k k
  ext ψ x
  induction h₁ using kleinFour_cases <;> induction h₂ using kleinFour_cases <;>
    simp [siteBlockRightRep_def, kleinFourCocycle_def,
      show (1 : ZMod 2) + 1 = 0 by decide,
      bitFlip_bitFlip, bitFlip_ne _ hne.symm, bitFlip_same] <;>
    ring_nf <;> simp [bitSpin_sq]

theorem blockRightRep_comp (h₁ h₂ : KleinFour) :
    blockRightRep h₁ ∘ₗ blockRightRep h₂ =
      (((kleinFourCocycle ℂ h₁ h₂)⁻¹ : ℂˣ) : ℂ) • blockRightRep (h₁ * h₂) :=
  siteBlockRightRep_comp (N := 1) 0 h₁ h₂

theorem siteBlockLeftRep_comm_siteBlockRightRep {N : ℕ} (k₁ k₂ : Fin N) (h₁ h₂ : KleinFour) :
    siteBlockLeftRep k₁ h₁ ∘ₗ siteBlockRightRep k₂ h₂ =
      siteBlockRightRep k₂ h₂ ∘ₗ siteBlockLeftRep k₁ h₁ := by
  by_cases hk : k₁ = k₂
  · subst hk
    have hne : evenSite k₁ ≠ oddSite k₁ := evenSite_ne_oddSite k₁ k₁
    ext ψ x
    induction h₁ using kleinFour_cases <;> induction h₂ using kleinFour_cases <;>
      simp [siteBlockLeftRep_def, siteBlockRightRep_def,
        bitFlip_comm_of_ne hne, bitFlip_ne _ hne, bitFlip_ne _ hne.symm, bitFlip_same] <;>
      ring_nf <;> simp [bitSpin_sq]
  · have h1 : evenSite k₁ ≠ evenSite k₂ := fun h ↦ hk (evenSite_injective h)
    have h3 : oddSite k₁ ≠ evenSite k₂ := (evenSite_ne_oddSite k₂ k₁).symm
    have h4 : oddSite k₁ ≠ oddSite k₂ := fun h ↦ hk (oddSite_injective h)
    have hk2 : evenSite k₂ ≠ oddSite k₂ := evenSite_ne_oddSite k₂ k₂
    ext ψ x
    induction h₁ using kleinFour_cases <;> induction h₂ using kleinFour_cases <;>
      simp [siteBlockLeftRep_def, siteBlockRightRep_def,
        bitFlip_comm_of_ne h3, bitFlip_ne _ h1, bitFlip_ne _ h3, bitFlip_ne _ h3.symm,
        bitFlip_ne _ hk2.symm, bitFlip_ne _ h4.symm] <;> ring

theorem blockLeftRep_comm_blockRightRep (h k : KleinFour) :
    blockLeftRep h ∘ₗ blockRightRep k = blockRightRep k ∘ₗ blockLeftRep h :=
  siteBlockLeftRep_comm_siteBlockRightRep (N := 1) 0 0 h k

theorem latticeKleinEquiv_update {N : ℕ} (hs : Fin N → KleinFour) (k : Fin N)
    (g : KleinFour) :
    latticeKleinEquiv N (Function.update hs k g) =
      Function.update (Function.update (latticeKleinEquiv N hs) (evenSite k)
        (zmod2ToBool g.toAdd.2)) (oddSite k) (zmod2ToBool g.toAdd.1) := by
  ext a
  by_cases hae : a = evenSite k
  · subst hae; simp [Function.update_of_ne (evenSite_ne_oddSite k k)]
  · by_cases hao : a = oddSite k
    · subst hao; simp
    · simp only [Function.update_of_ne hao, Function.update_of_ne hae, latticeKleinEquiv]
      have hk : (⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩ : Fin N) ≠ k := by
        intro heq
        have hkv : a.val / 2 = k.val := congrArg Fin.val heq
        rcases Nat.mod_two_eq_zero_or_one a.val with hm | hm
        · apply hae; ext; simp [evenSite_val]; omega
        · apply hao; ext; simp [oddSite_val]; omega
      simp [Function.update_of_ne hk]

theorem siteBlockLeftRep_latticeBasisKet {N : ℕ} (k : Fin N) (h : KleinFour)
    (hs : Fin N → KleinFour) :
    siteBlockLeftRep k h (latticeBasisKet hs) =
      (kleinFourCocycle ℂ h (hs k) : ℂ) • latticeBasisKet (Function.update hs k (h * hs k)) := by
  have hne : evenSite k ≠ oddSite k := evenSite_ne_oddSite k k
  have hbase : ∀ h' : KleinFour,
      siteBlockLeftRep k h' (latticeBasisKet (Function.update hs k 1)) =
        latticeBasisKet (Function.update hs k h') := by
    intro h'
    rw [siteBlockLeftRep_def, LinearMap.comp_apply, LinearMap.comp_apply]
    have hx : (if h'.toAdd.2 = 1 then pauliXOp (oddSite k) else LinearMap.id)
        (latticeBasisKet (Function.update hs k 1)) =
        latticeBasisKet (Function.update hs k 1) := by
      split_ifs
      · rw [latticeBasisKet_def, pauliXOp_xBasisKet, latticeKleinEquiv_update]
        simp [Function.update_self]
      · rfl
    rw [hx]
    simp only [latticeBasisKet_def]
    induction h' using kleinFour_cases <;>
      simp [pauliZOp_xBasisKet, latticeKleinEquiv_update, Function.update_idem,
        Function.update_comm hne.symm, Function.update_of_ne hne, bitFlip_apply]
  have hid : Function.update hs k (hs k) = hs := by
    funext j; by_cases hj : j = k <;> simp [hj]
  calc siteBlockLeftRep k h (latticeBasisKet hs)
      = siteBlockLeftRep k h (siteBlockLeftRep k (hs k)
          (latticeBasisKet (Function.update hs k 1))) := by
        rw [hbase (hs k), hid]
    _ = (siteBlockLeftRep k h ∘ₗ siteBlockLeftRep k (hs k))
          (latticeBasisKet (Function.update hs k 1)) := rfl
    _ = (kleinFourCocycle ℂ h (hs k) : ℂ) •
          siteBlockLeftRep k (h * hs k) (latticeBasisKet (Function.update hs k 1)) := by
        rw [siteBlockLeftRep_comp, LinearMap.smul_apply]
    _ = (kleinFourCocycle ℂ h (hs k) : ℂ) •
          latticeBasisKet (Function.update hs k (h * hs k)) := by
        rw [hbase (h * hs k)]

private lemma xBasisKet_kleinToBits_eq (g : KleinFour) :
    xBasisKet (kleinToBits g) = latticeBasisKet (fun _ : Fin 1 ↦ g) := by
  have h0 : (0 : Fin (2 * 1)) = evenSite (0 : Fin 1) := by ext; simp [evenSite_val]
  have h1 : (1 : Fin (2 * 1)) = oddSite (0 : Fin 1) := by ext; simp [oddSite_val]
  rw [latticeBasisKet_def]; congr 1; ext i; fin_cases i
  · change kleinToBits g (0 : Fin 2) = latticeKleinEquiv 1 (fun _ ↦ g) (0 : Fin (2 * 1))
    rw [kleinToBits_zero, h0, latticeKleinEquiv_evenSite]
  · change kleinToBits g (1 : Fin 2) = latticeKleinEquiv 1 (fun _ ↦ g) (1 : Fin (2 * 1))
    rw [kleinToBits_one, h1, latticeKleinEquiv_oddSite]

theorem blockLeftRep_xBasisKet (h g : KleinFour) :
    blockLeftRep h (xBasisKet (kleinToBits g)) =
      (kleinFourCocycle ℂ h g : ℂ) • xBasisKet (kleinToBits (h * g)) := by
  have hupd : Function.update (fun _ : Fin 1 ↦ g) 0 (h * g) = (fun _ ↦ h * g) :=
    funext fun i ↦ by fin_cases i; simp
  rw [xBasisKet_kleinToBits_eq g, xBasisKet_kleinToBits_eq (h * g), ← hupd,
    blockLeftRep_def, siteBlockLeftRep_latticeBasisKet]

theorem siteBlockRightRep_latticeBasisKet {N : ℕ} (k : Fin N) (h : KleinFour)
    (hs : Fin N → KleinFour) :
    siteBlockRightRep k h (latticeBasisKet hs) =
      (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ (hs k) h⁻¹ : ℂˣ) : ℂ) •
        latticeBasisKet (Function.update hs k (hs k * h⁻¹)) := by
  have h1 : siteBlockRightRep k h (latticeBasisKet (Function.update hs k 1)) =
      (((kleinFourCocycle ℂ h h⁻¹)⁻¹ : ℂˣ) : ℂ) • latticeBasisKet (Function.update hs k h⁻¹) := by
    have hinv : h⁻¹ = h := by induction h using kleinFour_cases <;> decide
    rw [hinv]
    induction h using kleinFour_cases
    · simp [kleinFourCocycle_def]
    · rw [siteBlockRightRep_def]
      simp only [toAdd_ofAdd, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte,
        LinearMap.comp_apply, LinearMap.id_apply, kleinFourCocycle_def, false_and,
        inv_one, Units.val_one, one_smul, latticeBasisKet_def, pauliZOp_xBasisKet,
        pauliXOp_xBasisKet]
      simp [latticeKleinEquiv_update, bitFlip_apply, Function.update_self,
        Function.update_of_ne (evenSite_ne_oddSite k k)]
    · rw [siteBlockRightRep_def]
      simp only [toAdd_ofAdd, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte,
        LinearMap.comp_apply, LinearMap.id_apply, kleinFourCocycle_def, and_false,
        inv_one, Units.val_one, one_smul, latticeBasisKet_def, pauliZOp_xBasisKet]
      simp [latticeKleinEquiv_update, bitFlip_apply,
        Function.update_comm (evenSite_ne_oddSite k k)]
    · rw [siteBlockRightRep_def]
      simp only [toAdd_ofAdd, ↓reduceIte, LinearMap.comp_apply, kleinFourCocycle_def,
        and_self, inv_neg, Units.val_neg, neg_smul, latticeBasisKet_def,
        pauliZOp_xBasisKet, pauliXOp_xBasisKet]
      have hflip : bitFlip (evenSite k) (bitFlip (oddSite k)
          (latticeKleinEquiv N (Function.update hs k 1))) =
          latticeKleinEquiv N (Function.update hs k (Multiplicative.ofAdd (1, 1))) := by
        rw [latticeKleinEquiv_update, latticeKleinEquiv_update]
        ext a; by_cases hae : a = evenSite k <;> by_cases hao : a = oddSite k <;>
          simp [hae, hao, bitFlip_apply, evenSite_ne_oddSite, (evenSite_ne_oddSite k k).symm]
      rw [hflip]
      simp [latticeKleinEquiv_update, Function.update_self]
  have hid : latticeBasisKet hs =
      siteBlockLeftRep k (hs k) (latticeBasisKet (Function.update hs k 1)) := by
    rw [siteBlockLeftRep_latticeBasisKet]
    simp only [Function.update_self, Function.update_idem, mul_one,
      IsFactorSet.one_right (α := kleinFourCocycle ℂ), Units.val_one, one_smul]
    congr 1; funext j; by_cases hj : j = k <;> simp [hj]
  calc siteBlockRightRep k h (latticeBasisKet hs)
      = (siteBlockRightRep k h ∘ₗ siteBlockLeftRep k (hs k))
          (latticeBasisKet (Function.update hs k 1)) := by rw [hid]; rfl
    _ = siteBlockLeftRep k (hs k) (siteBlockRightRep k h
          (latticeBasisKet (Function.update hs k 1))) := by
        rw [← siteBlockLeftRep_comm_siteBlockRightRep]; rfl
    _ = (((kleinFourCocycle ℂ h h⁻¹)⁻¹ : ℂˣ) : ℂ) •
          siteBlockLeftRep k (hs k) (latticeBasisKet (Function.update hs k h⁻¹)) := by
        rw [h1, map_smul]
    _ = (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ (hs k) h⁻¹ : ℂˣ) : ℂ) •
          latticeBasisKet (Function.update hs k (hs k * h⁻¹)) := by
        rw [siteBlockLeftRep_latticeBasisKet, Function.update_self, Function.update_idem,
          smul_smul, Units.val_mul]

theorem blockRightRep_xBasisKet (h g : KleinFour) :
    blockRightRep h (xBasisKet (kleinToBits g)) =
      (((kleinFourCocycle ℂ h h⁻¹)⁻¹ * kleinFourCocycle ℂ g h⁻¹ : ℂˣ) : ℂ) •
        xBasisKet (kleinToBits (g * h⁻¹)) := by
  have hupd : Function.update (fun _ : Fin 1 ↦ g) 0 (g * h⁻¹) = (fun _ ↦ g * h⁻¹) :=
    funext fun i ↦ by fin_cases i; simp
  rw [xBasisKet_kleinToBits_eq g, xBasisKet_kleinToBits_eq (g * h⁻¹), ← hupd,
    blockRightRep_def, siteBlockRightRep_latticeBasisKet]

/-- Canonical $\mathbb{C}$-linear identification between `twistedMonoidAlgebra ℂ KleinFour
(kleinFourCocycle ℂ)` and `QubitSpace 2` sending `of g ↦ xBasisKet (kleinToBits g)`. -/
noncomputable def kleinLatEquiv :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) ≃ₗ[ℂ] QubitSpace 2 :=
  (turaevEuclideanEquiv (kleinFourCocycle ℂ)).trans
    { toFun := fun ψ ↦ ∑ g : KleinFour, ψ.ofLp g • xBasisKet (kleinToBits g)
      map_add' := fun ψ₁ ψ₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by simp [smul_smul, Finset.smul_sum]
      invFun := fun ϕ ↦ WithLp.toLp 2 (fun g : KleinFour ↦ ⟪xBasisKet (kleinToBits g), ϕ⟫_ℂ)
      left_inv := fun ψ ↦ by
        ext g
        change ⟪xBasisKet (kleinToBits g),
            ∑ h : KleinFour, ψ.ofLp h • xBasisKet (kleinToBits h)⟫_ℂ = ψ.ofLp g
        simp only [inner_sum, inner_smul_right, xBasisKet_orthonormal, ← kleinToBitsEquiv_apply,
          Equiv.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single g] <;> simp +contextual [eq_comm]
      right_inv := fun ϕ ↦ by
        dsimp only
        rw [Fintype.sum_equiv kleinToBitsEquiv
          (fun g ↦ ⟪xBasisKet (kleinToBits g), ϕ⟫_ℂ • xBasisKet (kleinToBits g))
          (fun x ↦ ⟪xBasisKet x, ϕ⟫_ℂ • xBasisKet x) fun _ ↦ rfl]
        exact (eq_sum_inner_xBasisKet ϕ).symm }

@[simp] theorem kleinLatEquiv_of (g : KleinFour) :
    kleinLatEquiv (of g) = xBasisKet (kleinToBits g) := by
  dsimp only [kleinLatEquiv, LinearEquiv.trans_apply]
  rw [turaevEuclideanEquiv_of]
  change ∑ h : KleinFour,
      (EuclideanSpace.single g (1 : ℂ)).ofLp h • xBasisKet (kleinToBits h) =
    xBasisKet (kleinToBits g)
  rw [Finset.sum_eq_single g]
  · simp [EuclideanSpace.single]
  · intro h _ hh; simp [EuclideanSpace.single, hh]
  · simp

theorem kleinLatEquiv_comp_leftMul (h : KleinFour) :
    kleinLatEquiv.toLinearMap ∘ₗ leftMul ℂ KleinFour (kleinFourCocycle ℂ) h =
      blockLeftRep h ∘ₗ kleinLatEquiv.toLinearMap := by
  refine (basis ℂ KleinFour (kleinFourCocycle ℂ)).ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, basis_apply, leftMul_of, map_smul,
    kleinLatEquiv_of, blockLeftRep_xBasisKet]

theorem kleinLatEquiv_comp_rightInvMul (h : KleinFour) :
    kleinLatEquiv.toLinearMap ∘ₗ rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) h =
      blockRightRep h ∘ₗ kleinLatEquiv.toLinearMap := by
  refine (basis ℂ KleinFour (kleinFourCocycle ℂ)).ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, basis_apply, rightInvMul_of_eq, map_smul,
    kleinLatEquiv_of, blockRightRep_xBasisKet]

end LatticeRegularReps

end Papers.arxiv_2312_00605
