module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Pauli Group, Stabilizer Codes, and Bivariate Laurent Pauli Matrices

Formalization of the Pauli-group, stabilizer-code, and bivariate Laurent Pauli-matrix foundations
for Siyi Yang and Robert Calderbank, *Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`),
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2305_00137

open scoped InnerProductSpace Matrix
open QuantumInformation PaperLib

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private theorem vec_add_self {N : ℕ} (a : Fin N → ZMod 2) : a + a = 0 := by
  funext k
  rcases zmod2_cases (a k) with h | h <;> rw [Pi.add_apply, Pi.zero_apply, h] <;> rfl

private theorem exists_one_of_ne_zero {N : ℕ} {b : Fin N → ZMod 2} (hb : b ≠ 0) :
    ∃ k : Fin N, b k = 1 := by
  by_contra h; push Not at h
  exact hb (funext fun k ↦ (zmod2_cases (b k)).resolve_right (h k))

/-! ### Section 1: Single-qubit Pauli symbols -/

/-- The four single-qubit Pauli symbols `I, X, Y, Z` modulo global phase. -/
inductive PauliSymbol : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype PauliSymbol where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

instance : Zero PauliSymbol := ⟨.I⟩

/-- The `X`-component bit of a single-qubit Pauli symbol (`I, Z ↦ 0`; `X, Y ↦ 1`). -/
def PauliSymbol.xBit : PauliSymbol → ZMod 2
  | .I => 0 | .X => 1 | .Y => 1 | .Z => 0

/-- The `Z`-component bit of a single-qubit Pauli symbol (`I, X ↦ 0`; `Y, Z ↦ 1`). -/
def PauliSymbol.zBit : PauliSymbol → ZMod 2
  | .I => 0 | .X => 0 | .Y => 1 | .Z => 1

/-- Reconstruct a single-qubit Pauli symbol from its `(xBit, zBit)` pair in `ZMod 2`. -/
def PauliSymbol.ofBits (x z : ZMod 2) : PauliSymbol :=
  if x = 0 then (if z = 0 then .I else .Z) else (if z = 0 then .X else .Y)

@[simp] theorem PauliSymbol.zero_eq_I : (0 : PauliSymbol) = .I := rfl

@[simp] theorem PauliSymbol.ofBits_xBit_zBit (p : PauliSymbol) :
    PauliSymbol.ofBits p.xBit p.zBit = p := by cases p <;> rfl

@[simp] theorem PauliSymbol.xBit_ofBits (x z : ZMod 2) :
    (PauliSymbol.ofBits x z).xBit = x := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;> rfl

@[simp] theorem PauliSymbol.zBit_ofBits (x z : ZMod 2) :
    (PauliSymbol.ofBits x z).zBit = z := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;> rfl

theorem PauliSymbol.ext {p q : PauliSymbol} (hx : p.xBit = q.xBit) (hz : p.zBit = q.zBit) :
    p = q := by rw [← p.ofBits_xBit_zBit, ← q.ofBits_xBit_zBit, hx, hz]

/-- Phase-free Pauli multiplication modeled as componentwise addition in `(ZMod 2)²`. -/
def PauliSymbol.add (p q : PauliSymbol) : PauliSymbol :=
  PauliSymbol.ofBits (p.xBit + q.xBit) (p.zBit + q.zBit)

instance : Add PauliSymbol := ⟨PauliSymbol.add⟩
instance : Neg PauliSymbol := ⟨id⟩
instance : Sub PauliSymbol := ⟨PauliSymbol.add⟩

instance : AddCommGroup PauliSymbol where
  add_assoc p q r := by cases p <;> cases q <;> cases r <;> rfl
  zero_add p := by cases p <;> rfl
  add_zero p := by cases p <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm p q := by cases p <;> cases q <;> rfl
  neg_add_cancel p := by cases p <;> rfl
  sub_eq_add_neg _ _ := rfl

@[simp] theorem PauliSymbol.xBit_add (p q : PauliSymbol) :
    (p + q).xBit = p.xBit + q.xBit := by cases p <;> cases q <;> rfl
@[simp] theorem PauliSymbol.zBit_add (p q : PauliSymbol) :
    (p + q).zBit = p.zBit + q.zBit := by cases p <;> cases q <;> rfl
@[simp] theorem PauliSymbol.add_self (p : PauliSymbol) : p + p = 0 := by cases p <;> rfl
@[simp] theorem PauliSymbol.X_add_Z : PauliSymbol.X + PauliSymbol.Z = PauliSymbol.Y := rfl

/-- Symplectic inner product of two single-qubit Pauli symbols in `ZMod 2`. -/
def PauliSymbol.symplecticInner (p q : PauliSymbol) : ZMod 2 :=
  p.xBit * q.zBit + p.zBit * q.xBit

@[simp] theorem PauliSymbol.symplecticInner_self (p : PauliSymbol) :
    p.symplecticInner p = 0 := by cases p <;> rfl

theorem PauliSymbol.symplecticInner_comm (p q : PauliSymbol) :
    p.symplecticInner q = q.symplecticInner p := by simp only [symplecticInner, mul_comm, add_comm]

/-- The `2 × 2` complex Pauli matrix associated with a `PauliSymbol`. -/
noncomputable def PauliSymbol.toMatrix2 : PauliSymbol → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => QuantumInformation.pauliXMat.map Complex.ofReal
  | .Y => QuantumInformation.pauliYMat
  | .Z => QuantumInformation.pauliZMat.map Complex.ofReal

/-- Every single-qubit Pauli matrix squares to the `2 × 2` identity matrix. -/
theorem PauliSymbol.toMatrix2_mul_self (p : PauliSymbol) :
    p.toMatrix2 * p.toMatrix2 = 1 := by
  cases p <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMatrix2, Matrix.mul_apply, Fin.sum_univ_two])

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem PauliSymbol.toMatrix2_isHermitian (p : PauliSymbol) : p.toMatrix2.IsHermitian := by
  cases p <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix2])

/-- Single-qubit Pauli matrices satisfy the symplectic commutation relation. -/
theorem PauliSymbol.toMatrix2_comm (p q : PauliSymbol) :
    p.toMatrix2 * q.toMatrix2 =
      ((-1 : ℂ) ^ (p.symplecticInner q).val) • (q.toMatrix2 * p.toMatrix2) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  cases p <;> cases q <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMatrix2, symplecticInner, xBit, zBit, h11, zmod2_val_one, Matrix.mul_apply,
      Fin.sum_univ_two])

/-- Embed a single-qubit Pauli symbol at qubit index `k` on `QubitSpace N`. -/
noncomputable def PauliSymbol.toQubitOp {N : ℕ} (k : Fin N) :
    PauliSymbol → (QubitSpace N →ₗ[ℂ] QubitSpace N)
  | .I => LinearMap.id | .X => pauliXOp k | .Y => pauliYOp k | .Z => pauliZOp k

/-- Predicate expressing that a Pauli symbol is of `X`-type (`I` or `X`, i.e., `zBit = 0`). -/
def PauliSymbol.IsXType (p : PauliSymbol) : Prop := p.zBit = 0

/-- Predicate expressing that a Pauli symbol is of `Z`-type (`I` or `Z`, i.e., `xBit = 0`). -/
def PauliSymbol.IsZType (p : PauliSymbol) : Prop := p.xBit = 0

@[simp] theorem PauliSymbol.isXType_iff (p : PauliSymbol) : p.IsXType ↔ p.zBit = 0 := Iff.rfl
@[simp] theorem PauliSymbol.isZType_iff (p : PauliSymbol) : p.IsZType ↔ p.xBit = 0 := Iff.rfl

/-! ### Section 2: $N$-qubit Pauli operators on `QubitSpace N` -/

/-- Flip the coordinates of a bitstring `x : Fin N → Bool` where `a k = 1`. -/
def flipMask {N : ℕ} (a : Fin N → ZMod 2) (x : Fin N → Bool) : Fin N → Bool :=
  fun k ↦ if a k = 1 then !x k else x k

@[simp] theorem flipMask_apply {N : ℕ} (a : Fin N → ZMod 2) (x : Fin N → Bool) (k : Fin N) :
    flipMask a x k = if a k = 1 then !x k else x k := rfl

@[simp] theorem flipMask_zero {N : ℕ} (x : Fin N → Bool) : flipMask 0 x = x := by
  funext k; simp [flipMask]

@[simp] theorem flipMask_flipMask {N : ℕ} (a b : Fin N → ZMod 2) (x : Fin N → Bool) :
    flipMask a (flipMask b x) = flipMask (a + b) x := by
  funext k; simp only [flipMask, Pi.add_apply]
  rcases zmod2_cases (a k) with ha | ha <;> rcases zmod2_cases (b k) with hb | hb <;> simp [ha, hb]

theorem flipMask_self {N : ℕ} (a : Fin N → ZMod 2) (x : Fin N → Bool) :
    flipMask a (flipMask a x) = x := by rw [flipMask_flipMask, vec_add_self, flipMask_zero]

theorem flipMask_eq_self_iff {N : ℕ} (a : Fin N → ZMod 2) (x : Fin N → Bool) :
    flipMask a x = x ↔ a = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, by rintro rfl; exact flipMask_zero x⟩
  have hk := congrFun h k
  rcases zmod2_cases (a k) with ha | ha
  · exact ha
  · simp [flipMask, ha] at hk

private def spinSign {N : ℕ} (b : Fin N → ZMod 2) (x : Fin N → Bool) : ℂ :=
  ∏ k : Fin N, if b k = 1 then (bitSpin (x k) : ℂ) else 1

private theorem spinSign_add {N : ℕ} (b d : Fin N → ZMod 2) (x : Fin N → Bool) :
    spinSign (b + d) x = spinSign b x * spinSign d x := by
  simp only [spinSign, ← Finset.prod_mul_distrib, Pi.add_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases zmod2_cases (b k) with hb | hb <;> rcases zmod2_cases (d k) with hd | hd <;>
    simp [hb, hd, ← Complex.ofReal_mul, bitSpin_mul_self]

private theorem neg_one_pow_dotProduct {N : ℕ} (a b : Fin N → ZMod 2) :
    ((-1 : ℂ) ^ (∑ k : Fin N, (a k).val * (b k).val)) = ((-1 : ℂ) ^ (a ⬝ᵥ b).val) := by
  have hval : ((∑ k : Fin N, (a k).val * (b k).val : ℕ) : ZMod 2) = a ⬝ᵥ b := by simp [dotProduct]
  rw [← hval, ZMod.val_natCast]
  set m := ∑ k : Fin N, (a k).val * (b k).val
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul]; norm_num

private theorem spinSign_flipMask {N : ℕ} (a b : Fin N → ZMod 2) (x : Fin N → Bool) :
    spinSign b (flipMask a x) = ((-1 : ℂ) ^ (a ⬝ᵥ b).val) * spinSign b x := by
  rw [← neg_one_pow_dotProduct, ← Finset.prod_pow_eq_pow_sum]
  simp only [spinSign, ← Finset.prod_mul_distrib, flipMask]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases zmod2_cases (a k) with ha | ha <;> rcases zmod2_cases (b k) with hb | hb <;>
    simp [ha, hb, zmod2_val_one, bitSpin_not]

/-- The $N$-qubit Weyl–Pauli operator $D(\mathbf{a}, \mathbf{b}) = \bigotimes_k X_k^{a_k} Z_k^{b_k}$
on `QubitSpace N`. -/
def pauliD {N : ℕ} (a b : Fin N → ZMod 2) : QubitSpace N →ₗ[ℂ] QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    (∏ k : Fin N, if b k = 1 then (bitSpin (flipMask a x k) : ℂ) else 1) *
      ψ.ofLp (flipMask a x))
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

@[simp] theorem pauliD_apply {N : ℕ} (a b : Fin N → ZMod 2) (ψ : QubitSpace N)
    (x : Fin N → Bool) :
    (pauliD a b ψ).ofLp x =
      (∏ k : Fin N, if b k = 1 then (bitSpin (flipMask a x k) : ℂ) else 1) *
        ψ.ofLp (flipMask a x) := rfl

@[simp] theorem pauliD_zero_zero {N : ℕ} : pauliD (0 : Fin N → ZMod 2) 0 = LinearMap.id := by
  ext ψ x; simp [pauliD_apply]

/-- Composition law for $D(\mathbf{a}, \mathbf{b})$. -/
theorem pauliD_comp_pauliD {N : ℕ} (a b c d : Fin N → ZMod 2) :
    pauliD a b ∘ₗ pauliD c d = ((-1 : ℂ) ^ (b ⬝ᵥ c).val) • pauliD (a + c) (b + d) := by
  ext ψ x
  change spinSign b (flipMask a x) *
      (spinSign d (flipMask c (flipMask a x)) * ψ.ofLp (flipMask c (flipMask a x))) =
    (-1 : ℂ) ^ (b ⬝ᵥ c).val * (spinSign (b + d) (flipMask (a + c) x) * ψ.ofLp (flipMask (a + c) x))
  have hba : flipMask a x = flipMask c (flipMask (a + c) x) := by
    rw [flipMask_flipMask, ← add_assoc, add_comm c a, add_assoc, vec_add_self, add_zero]
  rw [flipMask_flipMask, add_comm c a, hba, spinSign_flipMask c b (flipMask (a + c) x),
    dotProduct_comm c b, spinSign_add b d (flipMask (a + c) x)]; ring

theorem pauliD_ket {N : ℕ} (a b : Fin N → ZMod 2) (x : Fin N → Bool) :
    pauliD a b (ket x) =
      (∏ k : Fin N, if b k = 1 then (bitSpin (x k) : ℂ) else 1) • ket (flipMask a x) := by
  ext y
  simp only [pauliD_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : flipMask a y = x
  · have hy : y = flipMask a x := by rw [← h, flipMask_self]
    rw [h]; simp only [hy, ↓reduceIte, mul_one]
  · have hy : y ≠ flipMask a x := fun hy' ↦ h (by rw [hy', flipMask_self])
    simp only [h, hy, ↓reduceIte, mul_zero]

private theorem pauliD_single {N : ℕ} (i : Fin N) (u v : ZMod 2) :
    (pauliXOp i ^ u.val) ∘ₗ (pauliZOp i ^ v.val) = pauliD (Pi.single i u) (Pi.single i v) := by
  have hfm : ∀ x, flipMask (Pi.single i u) x = if u = 1 then bitFlip i x else x := fun x ↦ by
    funext l; by_cases hl : l = i
    · subst hl; split_ifs with hu <;> simp [flipMask, hu, bitFlip_same]
    · split_ifs with hu <;> simp [flipMask, Pi.single_eq_of_ne hl, bitFlip_ne x hl]
  have hprod : ∀ x : Fin N → Bool,
      (∏ k : Fin N, if (Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) k = 1
        then (bitSpin (x k) : ℂ) else 1) = (bitSpin (x i) : ℂ) := fun x ↦ by
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ hli; simp [Pi.single_eq_of_ne hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  ext ψ x
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [pauliD_apply, hfm, hprod, pauliXOp_apply, pauliZOp_apply, zmod2_val_one]

/-- Decomposition of $D(\mathbf{a}, \mathbf{b})$ as the commuting product of single-site
operators $X_k^{a_k} Z_k^{b_k}$. -/
theorem pauliD_eq_prod_single {N : ℕ} (a b : Fin N → ZMod 2) :
    pauliD a b =
      Finset.univ.noncommProd
        (fun k : Fin N ↦ (pauliXOp k ^ (a k).val) ∘ₗ (pauliZOp k ^ (b k).val))
        (by
          intro j _ k _ hjk
          change ((pauliXOp j ^ (a j).val) ∘ₗ (pauliZOp j ^ (b j).val)) ∘ₗ
              ((pauliXOp k ^ (a k).val) ∘ₗ (pauliZOp k ^ (b k).val)) =
            ((pauliXOp k ^ (a k).val) ∘ₗ (pauliZOp k ^ (b k).val)) ∘ₗ
              ((pauliXOp j ^ (a j).val) ∘ₗ (pauliZOp j ^ (b j).val))
          rw [pauliD_single, pauliD_single, pauliD_comp_pauliD, pauliD_comp_pauliD]
          have h1 : Pi.single j (b j) ⬝ᵥ Pi.single k (a k) = 0 := by
            simp [dotProduct, Pi.single_apply, hjk.symm]
          have h2 : Pi.single k (b k) ⬝ᵥ Pi.single j (a j) = 0 := by
            simp [dotProduct, Pi.single_apply, hjk]
          rw [h1, h2]; congr 2 <;> exact add_comm _ _) := by
  have hgen : ∀ (s : Finset (Fin N)) (hc),
      s.noncommProd (fun k : Fin N ↦ (pauliXOp k ^ (a k).val) ∘ₗ (pauliZOp k ^ (b k).val)) hc =
        pauliD (fun k ↦ if k ∈ s then a k else 0) (fun k ↦ if k ∈ s then b k else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.noncommProd_empty]; exact pauliD_zero_zero.symm
    | @insert k s hks ih =>
      intro hc
      rw [Finset.noncommProd_insert_of_notMem s k _ hc hks, ih, Module.End.mul_eq_comp,
        pauliD_single, pauliD_comp_pauliD]
      have hdot : Pi.single k (b k) ⬝ᵥ (fun l ↦ if l ∈ s then a l else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlk : l = k
          · subst hlk; simp [hks]
          · simp [hlk]
      rw [hdot]; simp only [ZMod.val_zero, pow_zero, one_smul]
      congr 1
      · funext l; by_cases hlk : l = k
        · subst hlk; simp [hks]
        · simp [hlk]
      · funext l; by_cases hlk : l = k
        · subst hlk; simp [hks]
        · simp [hlk]
  rw [hgen Finset.univ]; simp

/-- The Hermitian $N$-qubit Pauli operator
$E(\mathbf{a}, \mathbf{b}) = i^{\mathbf{a}\mathbf{b}^{\mathsf{T}}} D(\mathbf{a}, \mathbf{b})$. -/
noncomputable def pauliE {N : ℕ} (a b : Fin N → ZMod 2) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (Complex.I ^ (∑ k : Fin N, (a k).val * (b k).val)) • pauliD a b

/-- The $N$-qubit Pauli operator associated with a vector of single-qubit `PauliSymbol`s. -/
noncomputable def pauliOp {N : ℕ} (v : Fin N → PauliSymbol) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  pauliE (fun k ↦ (v k).xBit) (fun k ↦ (v k).zBit)

/-- Symplectic inner product $\mathbf{a}\cdot\mathbf{d} + \mathbf{b}\cdot\mathbf{c}$ in `ZMod 2`. -/
def symplecticInnerVec {N : ℕ} (a b c d : Fin N → ZMod 2) : ZMod 2 := a ⬝ᵥ d + b ⬝ᵥ c

theorem symplecticInnerVec_comm {N : ℕ} (a b c d : Fin N → ZMod 2) :
    symplecticInnerVec a b c d = symplecticInnerVec c d a b := by
  simp only [symplecticInnerVec, dotProduct_comm, add_comm]

@[simp] theorem symplecticInnerVec_self {N : ℕ} (a b : Fin N → ZMod 2) :
    symplecticInnerVec a b a b = 0 := by
  simp only [symplecticInnerVec, dotProduct_comm b a]
  rcases zmod2_cases (a ⬝ᵥ b) with h | h <;> rw [h] <;> rfl

@[simp] theorem pauliE_zero_zero {N : ℕ} : pauliE (0 : Fin N → ZMod 2) 0 = LinearMap.id := by
  simp [pauliE]

/-- Every Hermitian Pauli operator squares to the identity: $E(\mathbf{a},\mathbf{b})^2 = I$. -/
@[simp] theorem pauliE_comp_self {N : ℕ} (a b : Fin N → ZMod 2) :
    pauliE a b ∘ₗ pauliE a b = LinearMap.id := by
  simp only [pauliE, LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD, smul_smul,
    vec_add_self, pauliD_zero_zero]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, Complex.I_sq, neg_one_pow_dotProduct,
    dotProduct_comm b a, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Every operator $E(\mathbf{a}, \mathbf{b})$ is Hermitian (`IsSymmetric`). -/
theorem isSymmetric_pauliE {N : ℕ} (a b : Fin N → ZMod 2) : (pauliE a b).IsSymmetric := by
  intro ψ φ
  have hstar : ∀ x, starRingEnd ℂ (spinSign b x) = spinSign b x := fun x ↦ by
    simp only [spinSign, map_prod]; refine Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hD : ⟪pauliD a b ψ, φ⟫_ℂ = ((-1 : ℂ) ^ (a ⬝ᵥ b).val) * ⟪ψ, pauliD a b φ⟫_ℂ := by
    simp only [PiLp.inner_apply]; rw [Finset.mul_sum]
    let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
      ⟨flipMask a, flipMask a, flipMask_self a, flipMask_self a⟩
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    change φ.ofLp x * starRingEnd ℂ (spinSign b (flipMask a x) * ψ.ofLp (flipMask a x)) =
      (-1 : ℂ) ^ (a ⬝ᵥ b).val * (spinSign b (flipMask a (flipMask a x)) *
        φ.ofLp (flipMask a (flipMask a x)) * starRingEnd ℂ (ψ.ofLp (flipMask a x)))
    rw [map_mul, hstar, flipMask_self, spinSign_flipMask a b x]; ring
  simp only [pauliE, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hD]
  have hI : starRingEnd ℂ (Complex.I ^ (∑ k : Fin N, (a k).val * (b k).val)) =
      ((-1 : ℂ) ^ (a ⬝ᵥ b).val) * Complex.I ^ (∑ k : Fin N, (a k).val * (b k).val) := by
    rw [map_pow, Complex.conj_I, neg_eq_neg_one_mul, mul_pow, neg_one_pow_dotProduct]
  have hsq : ((-1 : ℂ) ^ (a ⬝ᵥ b).val) * ((-1 : ℂ) ^ (a ⬝ᵥ b).val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hI]; linear_combination (Complex.I ^ (∑ k, (a k).val * (b k).val) * ⟪ψ, pauliD a b φ⟫_ℂ) * hsq

/-- Commutation relation for $N$-qubit Pauli operators. -/
theorem pauliE_comm_relation {N : ℕ} (a b c d : Fin N → ZMod 2) :
    pauliE a b ∘ₗ pauliE c d =
      ((-1 : ℂ) ^ (symplecticInnerVec a b c d).val) • (pauliE c d ∘ₗ pauliE a b) := by
  simp only [pauliE, LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD, smul_smul]
  rw [add_comm c a, add_comm d b, dotProduct_comm d a]
  congr 1
  have hpar : (-1 : ℂ) ^ (symplecticInnerVec a b c d).val =
      (-1 : ℂ) ^ (a ⬝ᵥ d).val * (-1 : ℂ) ^ (b ⬝ᵥ c).val := by
    simp only [symplecticInnerVec]
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rcases zmod2_cases (a ⬝ᵥ d) with h1 | h1 <;> rcases zmod2_cases (b ⬝ᵥ c) with h2 | h2 <;>
      simp [h1, h2, h11, zmod2_val_one]
  have hsq : (-1 : ℂ) ^ (a ⬝ᵥ d).val * (-1 : ℂ) ^ (a ⬝ᵥ d).val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hpar]
  linear_combination -(Complex.I ^ (∑ k, (a k).val * (b k).val) *
    Complex.I ^ (∑ k, (c k).val * (d k).val) * (-1 : ℂ) ^ (b ⬝ᵥ c).val) * hsq

/-- Exact scalar-identity criterion for $D(\mathbf{a}, \mathbf{b})$. -/
theorem pauliD_eq_smul_id_iff {N : ℕ} (a b : Fin N → ZMod 2) (c : ℂ) :
    pauliD a b = c • LinearMap.id ↔ a = 0 ∧ b = 0 ∧ c = 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  have h0 := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦ T (ket (fun _ ↦ false))) h
  simp only [pauliD_ket, bitSpin_false, Complex.ofReal_one, ite_self, Finset.prod_const_one,
    one_smul, LinearMap.smul_apply, LinearMap.id_apply] at h0
  have ha : a = 0 := by
    by_contra hne
    have hfm : flipMask a (fun _ ↦ false) ≠ (fun _ ↦ false) := by rwa [ne_eq, flipMask_eq_self_iff]
    have hc := congrArg (fun ψ : QubitSpace N ↦ ψ.ofLp (flipMask a (fun _ ↦ false))) h0
    simp [ket_apply, hfm] at hc
  subst ha; simp only [flipMask_zero] at h0
  have hc : c = 1 := by
    have h1 := congrArg (fun ψ : QubitSpace N ↦ ψ.ofLp (fun _ ↦ false)) h0
    simp [ket_apply] at h1; exact h1.symm
  subst hc
  have hb : b = 0 := by
    by_contra hne
    rcases exists_one_of_ne_zero hne with ⟨k, hbk⟩
    let x : Fin N → Bool := Function.update (fun _ ↦ false) k true
    have hx := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦ (T (ket x)).ofLp x) h
    have hprod : (∏ j : Fin N, if b j = 1 then (bitSpin (x j) : ℂ) else 1) = -1 := by
      rw [Finset.prod_eq_single k]
      · simp [hbk, x]
      · intro j _ hjk; simp [x, Function.update_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp [pauliD_ket, hprod, ket_apply] at hx; norm_num at hx
  exact ⟨rfl, hb, rfl⟩

/-- Exact scalar-identity criterion for $E(\mathbf{a}, \mathbf{b})$. -/
theorem pauliE_eq_smul_id_iff {N : ℕ} (a b : Fin N → ZMod 2) (c : ℂ) :
    pauliE a b = c • LinearMap.id ↔ a = 0 ∧ b = 0 ∧ c = 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  rw [pauliE] at h
  set w := ∑ k : Fin N, (a k).val * (b k).val
  have hI : Complex.I ^ w ≠ 0 := pow_ne_zero w Complex.I_ne_zero
  have hD : pauliD a b = ((Complex.I ^ w)⁻¹ * c) • LinearMap.id := by
    have h' := congrArg ((Complex.I ^ w)⁻¹ • ·) h
    simpa [smul_smul, inv_mul_cancel₀ hI] using h'
  rcases (pauliD_eq_smul_id_iff a b _).mp hD with ⟨rfl, rfl, hc⟩
  simpa [w] using hc

/-- Two Pauli operators commute if and only if their symplectic inner product vanishes. -/
theorem pauliE_commute_iff {N : ℕ} (a b c d : Fin N → ZMod 2) :
    pauliE a b ∘ₗ pauliE c d = pauliE c d ∘ₗ pauliE a b ↔ symplecticInnerVec a b c d = 0 := by
  rw [pauliE_comm_relation]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hne : pauliE c d ∘ₗ pauliE a b ≠ 0 := fun h0 ↦ by
    have h1 : (pauliE a b ∘ₗ pauliE c d) ∘ₗ (pauliE c d ∘ₗ pauliE a b) = LinearMap.id := by
      calc (pauliE a b ∘ₗ pauliE c d) ∘ₗ (pauliE c d ∘ₗ pauliE a b)
          = pauliE a b ∘ₗ ((pauliE c d ∘ₗ pauliE c d) ∘ₗ pauliE a b) := by
              simp only [LinearMap.comp_assoc]
        _ = LinearMap.id := by rw [pauliE_comp_self, LinearMap.id_comp, pauliE_comp_self]
    rw [h0, LinearMap.comp_zero] at h1
    have h2 := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
      (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) h1
    simp [ket_apply] at h2
  have hcoeff : (-1 : ℂ) ^ (symplecticInnerVec a b c d).val = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, one_smul, sub_eq_zero]; exact h)).resolve_right hne)
  rcases zmod2_cases (symplecticInnerVec a b c d) with hs | hs
  · exact hs
  · simp [hs, zmod2_val_one] at hcoeff; norm_num at hcoeff

private theorem I_pow_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Exact product formula for $E(\mathbf{a},\mathbf{b}) \circ E(\mathbf{c},\mathbf{d})$ up to a
fourth root of unity $i^k$. -/
theorem pauliE_comp_pauliE_exists_phase {N : ℕ} (a b c d : Fin N → ZMod 2) :
    ∃ k : Fin 4, pauliE a b ∘ₗ pauliE c d =
      (Complex.I ^ (k : ℕ)) • pauliE (a + c) (b + d) := by
  set w₁ := ∑ k : Fin N, (a k).val * (b k).val
  set w₂ := ∑ k : Fin N, (c k).val * (d k).val
  set w₃ := ∑ k : Fin N, ((a + c) k).val * ((b + d) k).val
  set e := w₁ + w₂ + 2 * (b ⬝ᵥ c).val + 3 * w₃
  refine ⟨⟨e % 4, Nat.mod_lt e (by omega)⟩, ?_⟩
  simp only [pauliE, LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD, smul_smul]
  congr 1
  rw [← I_pow_mod_four e, show (-1 : ℂ) ^ (b ⬝ᵥ c).val = Complex.I ^ (2 * (b ⬝ᵥ c).val) by
    rw [pow_mul, Complex.I_sq]]
  have h2 : Complex.I ^ (3 * w₃) * Complex.I ^ w₃ = 1 := by
    rw [← pow_add, show 3 * w₃ + w₃ = 4 * w₃ by omega, pow_mul, Complex.I_pow_four, one_pow]
  simp only [e, pow_add]
  linear_combination -(Complex.I ^ w₁ * Complex.I ^ w₂ * Complex.I ^ (2 * (b ⬝ᵥ c).val)) * h2

theorem pauliE_comp_pauliE_of_z_zero {N : ℕ} (a c : Fin N → ZMod 2) :
    pauliE a 0 ∘ₗ pauliE c 0 = pauliE (a + c) 0 := by simp [pauliE, pauliD_comp_pauliD]

theorem pauliE_comp_pauliE_of_x_zero {N : ℕ} (b d : Fin N → ZMod 2) :
    pauliE 0 b ∘ₗ pauliE 0 d = pauliE 0 (b + d) := by simp [pauliE, pauliD_comp_pauliD]

/-- Injectivity of `pauliE` up to nonzero scalar phase. -/
theorem pauliE_injective_up_to_phase {N : ℕ} {a b c d : Fin N → ZMod 2} {α : ℂ}
    (h : pauliE a b = α • pauliE c d) : a = c ∧ b = d ∧ α = 1 := by
  have hcomp : pauliE a b ∘ₗ pauliE c d = α • LinearMap.id := by
    rw [h, LinearMap.smul_comp, pauliE_comp_self]
  rcases pauliE_comp_pauliE_exists_phase a b c d with ⟨k, hk⟩
  have hI : Complex.I ^ (k : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hE : pauliE (a + c) (b + d) = ((Complex.I ^ (k : ℕ))⁻¹ * α) • LinearMap.id := by
    simpa [smul_smul, inv_mul_cancel₀ hI] using
      congrArg ((Complex.I ^ (k : ℕ))⁻¹ • ·) (hk.symm.trans hcomp)
  rcases (pauliE_eq_smul_id_iff (a + c) (b + d) _).mp hE with ⟨hac, hbd, _⟩
  have heq : ∀ u v : Fin N → ZMod 2, u + v = 0 → u = v := fun u v huv ↦ by
    calc u = u + (v + v) := by rw [vec_add_self, add_zero]
      _ = (u + v) + v := (add_assoc _ _ _).symm
      _ = v := by rw [huv, zero_add]
  rcases heq a c hac with rfl; rcases heq b d hbd with rfl
  rw [pauliE_comp_self] at hcomp
  have hα : α = 1 := by
    have h0 := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
      (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) hcomp
    simp [ket_apply] at h0; exact h0.symm
  exact ⟨rfl, rfl, hα⟩

/-- The complex dimension of the $N$-qubit Hilbert space `QubitSpace N` is $2^N$. -/
theorem finrank_qubitSpace (N : ℕ) : Module.finrank ℂ (QubitSpace N) = 2 ^ N := by
  rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin N → Bool) ℂ).toBasis]
  simp

/-- Every non-identity $N$-qubit Pauli operator $E(\mathbf{a}, \mathbf{b})$ is traceless. -/
theorem trace_pauliE_eq_zero_of_ne_zero {N : ℕ} {a b : Fin N → ZMod 2}
    (h : a ≠ 0 ∨ b ≠ 0) : LinearMap.trace ℂ (QubitSpace N) (pauliE a b) = 0 := by
  have hD : LinearMap.trace ℂ (QubitSpace N) (pauliD a b) = 0 := by
    let B := (EuclideanSpace.basisFun (Fin N → Bool) ℂ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℂ B]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, B,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, ← ket_eq_basisFun, pauliD_ket, PiLp.smul_apply,
      smul_eq_mul, ket_apply]
    by_cases ha : a = 0
    · subst ha
      rcases exists_one_of_ne_zero (h.resolve_left (not_not.mpr rfl)) with ⟨k, hbk⟩
      simp only [flipMask_zero, ↓reduceIte, mul_one]
      set S : ℂ := ∑ x : Fin N → Bool, spinSign b x
      have hS : S = -S := by
        change ∑ x : Fin N → Bool, spinSign b x = -(∑ x : Fin N → Bool, spinSign b x)
        conv_lhs =>
          rw [← Fintype.sum_equiv (bitFlipEquiv k) (fun x ↦ spinSign b (bitFlip k x))
            (fun x ↦ spinSign b x) (fun _ ↦ rfl)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hbf : bitFlip k x = flipMask (Pi.single k 1) x := by
          funext j; by_cases hjk : j = k
          · subst hjk; simp [bitFlip_same, flipMask]
          · simp [hjk, bitFlip_ne, flipMask]
        have hdot : Pi.single k (1 : ZMod 2) ⬝ᵥ b = 1 := by simp [dotProduct, Pi.single_apply, hbk]
        rw [hbf, spinSign_flipMask, hdot, zmod2_val_one]; simp
      exact (mul_eq_zero.mp (by linear_combination hS : (2 : ℂ) * S = 0)).resolve_left two_ne_zero
    · exact Finset.sum_eq_zero fun x _ ↦ by
        have hne : x ≠ flipMask a x := fun hEq ↦ ha ((flipMask_eq_self_iff a x).mp hEq.symm)
        simp [hne]
  simp [pauliE, hD]

/-! ### Section 3: Pauli group and stabilizer codes (Section II.C–D) -/

/-- Membership in the $N$-qubit Pauli group $\mathcal{P}_N = \{i^k D(\mathbf{a}, \mathbf{b})\}$. -/
def MemPauliGroup {N : ℕ} (g : QubitSpace N →ₗ[ℂ] QubitSpace N) : Prop :=
  ∃ (k : Fin 4) (a b : Fin N → ZMod 2), g = (Complex.I ^ (k : ℕ)) • pauliD a b

theorem memPauliGroup_id {N : ℕ} :
    MemPauliGroup (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N) := ⟨0, 0, 0, by simp⟩

theorem memPauliGroup_pauliE {N : ℕ} (a b : Fin N → ZMod 2) : MemPauliGroup (pauliE a b) := by
  set w := ∑ k : Fin N, (a k).val * (b k).val
  exact ⟨⟨w % 4, Nat.mod_lt w (by omega)⟩, a, b, by rw [pauliE, ← I_pow_mod_four]⟩

theorem MemPauliGroup.smul_neg_one {N : ℕ} {g : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hg : MemPauliGroup g) : MemPauliGroup ((-1 : ℂ) • g) := by
  rcases hg with ⟨k, a, b, rfl⟩
  refine ⟨⟨((k : ℕ) + 2) % 4, Nat.mod_lt _ (by omega)⟩, a, b, ?_⟩
  rw [smul_smul, ← I_pow_mod_four, pow_add, Complex.I_sq, mul_comm]

theorem MemPauliGroup.comp {N : ℕ} {g h : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hg : MemPauliGroup g) (hh : MemPauliGroup h) : MemPauliGroup (g ∘ₗ h) := by
  rcases hg with ⟨k₁, a, b, rfl⟩; rcases hh with ⟨k₂, c, d, rfl⟩
  set e := (k₁ : ℕ) + (k₂ : ℕ) + 2 * (b ⬝ᵥ c).val
  refine ⟨⟨e % 4, Nat.mod_lt e (by omega)⟩, a + c, b + d, ?_⟩
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD, smul_smul]
  congr 1; rw [← I_pow_mod_four e, show (-1 : ℂ) ^ (b ⬝ᵥ c).val = Complex.I ^ (2 * (b ⬝ᵥ c).val)
    by rw [pow_mul, Complex.I_sq]]; simp only [e, pow_add]; ring

/-- A stabilizer group $\mathcal{S} \le \mathcal{P}_N$: a commutative subgroup of the Pauli group
consisting of Hermitian operators and excluding $-I$. -/
structure IsStabilizerGroup {N : ℕ}
    (S : Set (QubitSpace N →ₗ[ℂ] QubitSpace N)) : Prop where
  id_mem : LinearMap.id ∈ S
  comp_mem : ∀ g ∈ S, ∀ h ∈ S, g ∘ₗ h ∈ S
  subset_pauliGroup : ∀ g ∈ S, MemPauliGroup g
  comm : ∀ g ∈ S, ∀ h ∈ S, g ∘ₗ h = h ∘ₗ g
  isSymmetric : ∀ g ∈ S, g.IsSymmetric
  neg_id_notMem : -LinearMap.id ∉ S

/-- The stabilizer code $\mathcal{V}(\mathcal{S}) = \{\psi \mid \forall g \in \mathcal{S},
g \psi = \psi\}$. -/
def stabilizerCode {N : ℕ} (S : Set (QubitSpace N →ₗ[ℂ] QubitSpace N)) :
    Submodule ℂ (QubitSpace N) where
  carrier := {ψ | ∀ g ∈ S, g ψ = ψ}
  add_mem' h₁ h₂ g hg := by simp [map_add, h₁ g hg, h₂ g hg]
  zero_mem' g _ := map_zero g
  smul_mem' _ _ hψ g hg := by simp [map_smul, hψ g hg]

@[simp] theorem mem_stabilizerCode {N : ℕ}
    {S : Set (QubitSpace N →ₗ[ℂ] QubitSpace N)} {ψ : QubitSpace N} :
    ψ ∈ stabilizerCode S ↔ ∀ g ∈ S, g ψ = ψ := Iff.rfl

/-- The multiplicative submonoid (group for involutive generators) generated by `gens`. -/
def generatedGroup {N : ℕ} {ι : Type*}
    (gens : ι → QubitSpace N →ₗ[ℂ] QubitSpace N) :
    Set (QubitSpace N →ₗ[ℂ] QubitSpace N) :=
  (Submonoid.closure (Set.range gens) : Set (QubitSpace N →ₗ[ℂ] QubitSpace N))

theorem mem_stabilizerCode_generatedGroup_iff {N : ℕ} {ι : Type*}
    {gens : ι → QubitSpace N →ₗ[ℂ] QubitSpace N} {ψ : QubitSpace N} :
    ψ ∈ stabilizerCode (generatedGroup gens) ↔ ∀ i, gens i ψ = ψ := by
  refine ⟨fun h i ↦ h (gens i) (Submonoid.subset_closure ⟨i, rfl⟩), fun h g hg ↦ ?_⟩
  refine Submonoid.closure_induction ?_ rfl (fun x y _ _ hx hy ↦ ?_) hg
  · rintro _ ⟨i, rfl⟩; exact h i
  · change x (y ψ) = ψ; rw [hy, hx]

private def commProd {α M : Type*} [Monoid M] (f : α → M)
    (hcomm : ∀ i j, Commute (f i) (f j)) (s : Finset α) : M :=
  s.noncommProd f (fun i _ j _ _ ↦ hcomm i j)

private theorem commProd_mul_commProd {α M : Type*} [DecidableEq α] [Monoid M]
    (f : α → M) (hcomm : ∀ i j, Commute (f i) (f j)) (hsq : ∀ i, f i * f i = 1)
    (s t : Finset α) :
    commProd f hcomm s * commProd f hcomm t = commProd f hcomm (symmDiff s t) := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [show commProd f hcomm ∅ = 1 from Finset.noncommProd_empty _ _, one_mul]
    congr 1; exact (bot_symmDiff t).symm
  | @insert a s has ih =>
    rw [show commProd f hcomm (insert a s) = f a * commProd f hcomm s from
      Finset.noncommProd_insert_of_notMem s a f _ has, mul_assoc, ih t]
    by_cases ha : a ∈ symmDiff s t
    · have h1 : commProd f hcomm (symmDiff s t) =
          f a * commProd f hcomm ((symmDiff s t).erase a) := by
        conv_lhs => rw [← Finset.insert_erase ha]
        exact Finset.noncommProd_insert_of_notMem _ a f _ (Finset.notMem_erase a _)
      rw [h1, ← mul_assoc, hsq a, one_mul]
      congr 1; ext x; simp only [Finset.mem_erase, Finset.mem_symmDiff, Finset.mem_insert]
      have hat : a ∈ t := (Finset.mem_symmDiff.mp ha).resolve_left (fun h ↦ has h.1) |>.1
      by_cases hxa : x = a
      · subst hxa; tauto
      · tauto
    · dsimp only [commProd]
      rw [← Finset.noncommProd_insert_of_notMem _ a f (fun i _ j _ _ ↦ hcomm i j) ha]
      congr 1; ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff]
      have hat : a ∉ t := fun ht ↦ ha (Finset.mem_symmDiff.mpr (Or.inr ⟨ht, has⟩))
      by_cases hxa : x = a
      · subst hxa; tauto
      · tauto

private theorem mem_generatedGroup_iff_commProd {N : ℕ} {ι : Type*}
    (gens : ι → QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hcomm : ∀ i j, Commute (gens i) (gens j)) (hsq : ∀ i, gens i * gens i = 1)
    (g : QubitSpace N →ₗ[ℂ] QubitSpace N) :
    g ∈ generatedGroup gens ↔ ∃ s : Finset ι, g = commProd gens hcomm s := by
  classical
  refine ⟨fun hg ↦ ?_, ?_⟩
  · refine Submonoid.closure_induction ?_ ⟨∅, (Finset.noncommProd_empty _ _).symm⟩ ?_ hg
    · rintro _ ⟨i, rfl⟩; exact ⟨{i}, (Finset.noncommProd_singleton i gens).symm⟩
    · rintro _ _ _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨symmDiff s t, commProd_mul_commProd gens hcomm hsq s t⟩
  · rintro ⟨s, rfl⟩
    induction s using Finset.induction_on with
    | empty => rw [show commProd gens hcomm ∅ = 1 from Finset.noncommProd_empty _ _]
               exact Submonoid.one_mem _
    | @insert a s has ih =>
      rw [show commProd gens hcomm (insert a s) = gens a * commProd gens hcomm s from
        Finset.noncommProd_insert_of_notMem s a gens _ has]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨a, rfl⟩) ih

private theorem comm_signed_pauliE {N r : ℕ} (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0) (i j : Fin r) :
    Commute (ν i • pauliE (c i) (d i)) (ν j • pauliE (c j) (d j)) := by
  change (ν i • pauliE (c i) (d i)) ∘ₗ (ν j • pauliE (c j) (d j)) =
    (ν j • pauliE (c j) (d j)) ∘ₗ (ν i • pauliE (c i) (d i))
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm (ν i) (ν j)]
  rw [(pauliE_commute_iff (c i) (d i) (c j) (d j)).mpr (hcomm i j)]

private theorem sq_signed_pauliE {N r : ℕ} (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hν : ∀ i, ν i = 1 ∨ ν i = -1) (i : Fin r) :
    (ν i • pauliE (c i) (d i)) * (ν i • pauliE (c i) (d i)) = 1 := by
  change (ν i • pauliE (c i) (d i)) ∘ₗ (ν i • pauliE (c i) (d i)) = LinearMap.id
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, pauliE_comp_self]
  rcases hν i with h1 | h1 <;> simp [h1]

private theorem commProd_pauliE_phase {N r : ℕ}
    (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hν : ∀ i, ν i = 1 ∨ ν i = -1)
    (hcomm : ∀ i j, Commute (ν i • pauliE (c i) (d i)) (ν j • pauliE (c j) (d j)))
    (s : Finset (Fin r)) :
    ∃ α : ℂ, (α = 1 ∨ α = -1) ∧
      commProd (fun i ↦ ν i • pauliE (c i) (d i)) hcomm s =
        α • pauliE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  let f := fun i ↦ ν i • pauliE (c i) (d i)
  have hsq : ∀ i, f i * f i = 1 := sq_signed_pauliE ν c d hν
  have hexk : ∃ k : Fin 4, commProd f hcomm s =
      (Complex.I ^ (k : ℕ)) • pauliE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      rw [show commProd f hcomm ∅ = LinearMap.id from Finset.noncommProd_empty _ _]
      simp
    | @insert a s has ih =>
      rcases ih with ⟨k₁, hk₁⟩
      rw [show commProd f hcomm (insert a s) = f a * commProd f hcomm s from
        Finset.noncommProd_insert_of_notMem s a f _ has, Module.End.mul_eq_comp, hk₁,
        Finset.sum_insert has, Finset.sum_insert has]
      rcases pauliE_comp_pauliE_exists_phase (c a) (d a) (∑ i ∈ s, c i) (∑ i ∈ s, d i) with
        ⟨k₂, hk₂⟩
      rcases hν a with h1 | h1
      · refine ⟨⟨((k₁ : ℕ) + (k₂ : ℕ)) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [show f a = pauliE (c a) (d a) by simp [f, h1], LinearMap.comp_smul, hk₂, smul_smul,
          ← I_pow_mod_four, pow_add]
      · refine ⟨⟨((k₁ : ℕ) + (k₂ : ℕ) + 2) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [show f a = (-1 : ℂ) • pauliE (c a) (d a) by simp [f, h1], LinearMap.smul_comp,
          LinearMap.comp_smul, hk₂, smul_smul, smul_smul, ← I_pow_mod_four, pow_add, pow_add,
          Complex.I_sq]; congr 1; ring
  rcases hexk with ⟨k, hk⟩
  have hsq_s : commProd f hcomm s ∘ₗ commProd f hcomm s = LinearMap.id := by
    change commProd f hcomm s * commProd f hcomm s = 1
    rw [commProd_mul_commProd f hcomm hsq, symmDiff_self]; exact Finset.noncommProd_empty _ _
  rw [hk, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, pauliE_comp_self] at hsq_s
  have h1 : Complex.I ^ (k : ℕ) * Complex.I ^ (k : ℕ) = 1 := by
    have := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
      (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) hsq_s
    simpa [ket_apply] using this
  refine ⟨Complex.I ^ (k : ℕ), ?_, hk⟩
  fin_cases k
  · exact Or.inl (by simp)
  · exfalso; simp [Complex.I_mul_I] at h1; norm_num at h1
  · exact Or.inr (by simp [Complex.I_sq])
  · exfalso
    have h3 : Complex.I ^ (3 : ℕ) = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
    simp [h3, Complex.I_mul_I] at h1; norm_num at h1

private theorem isStabilizerGroup_of_comm_neg_notMem {N r : ℕ}
    (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hν : ∀ i, ν i = 1 ∨ ν i = -1)
    (hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0)
    (hneg : -LinearMap.id ∉ generatedGroup (fun i : Fin r ↦ ν i • pauliE (c i) (d i))) :
    IsStabilizerGroup (generatedGroup (fun i : Fin r ↦ ν i • pauliE (c i) (d i))) := by
  let gens := fun i : Fin r ↦ ν i • pauliE (c i) (d i)
  have hcomm_op := comm_signed_pauliE ν c d hcomm
  have hsq_op := sq_signed_pauliE ν c d hν
  refine ⟨Submonoid.one_mem _, fun _ hg _ hh ↦ Submonoid.mul_mem _ hg hh, ?_, ?_, ?_, hneg⟩
  · intro g hg
    refine Submonoid.closure_induction ?_ memPauliGroup_id (fun _ _ _ _ hx hy ↦ hx.comp hy) hg
    rintro _ ⟨i, rfl⟩
    rcases hν i with h1 | h1
    · simp only [h1, one_smul]; exact memPauliGroup_pauliE (c i) (d i)
    · simp only [h1]; exact (memPauliGroup_pauliE (c i) (d i)).smul_neg_one
  · intro g hg h hh
    rcases (mem_generatedGroup_iff_commProd gens hcomm_op hsq_op g).mp hg with ⟨s, rfl⟩
    rcases (mem_generatedGroup_iff_commProd gens hcomm_op hsq_op h).mp hh with ⟨t, rfl⟩
    change commProd gens hcomm_op s * commProd gens hcomm_op t =
      commProd gens hcomm_op t * commProd gens hcomm_op s
    rw [commProd_mul_commProd gens hcomm_op hsq_op, commProd_mul_commProd gens hcomm_op hsq_op,
      symmDiff_comm]
  · intro g hg
    rcases (mem_generatedGroup_iff_commProd gens hcomm_op hsq_op g).mp hg with ⟨s, rfl⟩
    rcases commProd_pauliE_phase ν c d hν hcomm_op s with ⟨α, hα, hs⟩
    rw [hs]; intro ψ φ
    rcases hα with rfl | rfl <;> simp [isSymmetric_pauliE _ _ ψ φ]

private theorem trace_eq_finrank_range_of_idempotent {N : ℕ}
    {P : QubitSpace N →ₗ[ℂ] QubitSpace N} (hP : P ∘ₗ P = P) :
    LinearMap.trace ℂ (QubitSpace N) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have h2 : P.rangeRestrict ∘ₗ (LinearMap.range P).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, ⟨u, rfl⟩⟩ ↦ Subtype.ext (LinearMap.congr_fun hP u)
  conv_lhs => rw [← LinearMap.subtype_comp_rangeRestrict P]
  rw [LinearMap.trace_comp_comm' P.rangeRestrict (LinearMap.range P).subtype, h2,
    LinearMap.trace_id]

/-- For `r` pairwise commuting Hermitian Pauli generators whose binary symplectic rows are
`ZMod 2`-linearly independent, the generated group is a stabilizer group and its code has
dimension `2 ^ (N - r)`. -/
theorem isStabilizerGroup_of_indep {N r : ℕ}
    (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hν : ∀ i, ν i = 1 ∨ ν i = -1)
    (hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0)
    (hind : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (c i, d i))) :
    let gens := fun i : Fin r ↦ ν i • pauliE (c i) (d i)
    IsStabilizerGroup (generatedGroup gens) ∧
      Module.finrank ℂ (stabilizerCode (generatedGroup gens)) = 2 ^ (N - r) := by
  intro gens
  have hcomm_op := comm_signed_pauliE ν c d hcomm
  have hsq_op := sq_signed_pauliE ν c d hν
  have hne_zero : ∀ s : Finset (Fin r), s ≠ ∅ → (∑ i ∈ s, c i) ≠ 0 ∨ (∑ i ∈ s, d i) ≠ 0 := by
    intro s hs; by_contra hboth; push Not at hboth
    have hsum : ∑ i : Fin r, (if i ∈ s then (1 : ZMod 2) else 0) • (c i, d i) = 0 := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, Finset.sum_ite_mem, hboth.1]
      · simp [Prod.snd_sum, Finset.sum_ite_mem, hboth.2]
    rcases Finset.nonempty_iff_ne_empty.mpr hs with ⟨i, hi⟩
    have hi0 := Fintype.linearIndependent_iff.mp hind _ hsum i
    simp [hi] at hi0
  have hneg : -LinearMap.id ∉ generatedGroup gens := fun hneg ↦ by
    rcases (mem_generatedGroup_iff_commProd gens hcomm_op hsq_op _).mp hneg with ⟨s, hs⟩
    by_cases hs0 : s = ∅
    · subst hs0
      rw [show commProd gens hcomm_op ∅ = LinearMap.id from Finset.noncommProd_empty _ _] at hs
      have h0 := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
        (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) hs
      simp [ket_apply] at h0; norm_num at h0
    · rcases commProd_pauliE_phase ν c d hν hcomm_op s with ⟨α, hα, hprod⟩
      rw [hprod] at hs
      have hE : pauliE (∑ i ∈ s, c i) (∑ i ∈ s, d i) = (-α) • LinearMap.id := by
        rcases hα with rfl | rfl
        · simpa using hs.symm
        · simpa using congrArg (- ·) hs.symm
      rcases (pauliE_eq_smul_id_iff _ _ _).mp hE with ⟨hc0, hd0, _⟩
      exact (hne_zero s hs0).elim (· hc0) (· hd0)
  refine ⟨isStabilizerGroup_of_comm_neg_notMem ν c d hν hcomm hneg, ?_⟩
  let gProd : Finset (Fin r) → QubitSpace N →ₗ[ℂ] QubitSpace N := commProd gens hcomm_op
  let P : QubitSpace N →ₗ[ℂ] QubitSpace N := ((2 : ℂ) ^ r)⁻¹ • ∑ s : Finset (Fin r), gProd s
  have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  have hcard : (Fintype.card (Finset (Fin r)) : ℂ) = (2 : ℂ) ^ r := by
    rw [Fintype.card_finset, Fintype.card_fin]; norm_cast
  have hgP : ∀ s : Finset (Fin r), gProd s ∘ₗ P = P := fun s ↦ by
    simp only [P, LinearMap.comp_smul]; congr 1
    change gProd s * ∑ t, gProd t = ∑ t, gProd t; rw [Finset.mul_sum]
    let e : Finset (Fin r) ≃ Finset (Fin r) := ⟨symmDiff s, symmDiff s,
      fun t ↦ by rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff],
      fun t ↦ by rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]⟩
    exact Fintype.sum_equiv e _ _ fun t ↦ commProd_mul_commProd gens hcomm_op hsq_op s t
  have hPP : P ∘ₗ P = P := by
    have hmul : (∑ s : Finset (Fin r), gProd s) ∘ₗ P = ((2 : ℂ) ^ r) • P := by
      change (∑ s, gProd s) * P = _; rw [Finset.sum_mul]
      have : ∀ s, gProd s * P = P := hgP
      simp [this, ← Nat.cast_smul_eq_nsmul ℂ]
    change (((2 : ℂ) ^ r)⁻¹ • ∑ s, gProd s) ∘ₗ P = P
    rw [LinearMap.smul_comp, hmul, smul_smul, inv_mul_cancel₀ h2r, one_smul]
  have hrange : LinearMap.range P = stabilizerCode (generatedGroup gens) := by
    ext ψ; simp only [LinearMap.mem_range, mem_stabilizerCode_generatedGroup_iff]
    refine ⟨?_, fun hψ ↦ ⟨ψ, ?_⟩⟩
    · rintro ⟨φ, rfl⟩ i
      have hi : gens i ∘ₗ P = P := by
        rw [show gens i = gProd {i} from (Finset.noncommProd_singleton i gens).symm]; exact hgP {i}
      exact LinearMap.congr_fun hi φ
    · have hgs : ∀ s : Finset (Fin r), gProd s ψ = ψ := fun s ↦
        (mem_stabilizerCode_generatedGroup_iff.mpr hψ) (gProd s)
          ((mem_generatedGroup_iff_commProd gens hcomm_op hsq_op _).mpr ⟨s, rfl⟩)
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hgs, Finset.sum_const,
        Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, hcard, smul_smul, inv_mul_cancel₀ h2r, one_smul]
  have htrace : (Module.finrank ℂ (stabilizerCode (generatedGroup gens)) : ℂ) =
      ((2 : ℂ) ^ r)⁻¹ * (2 : ℂ) ^ N := by
    rw [← hrange, ← trace_eq_finrank_range_of_idempotent hPP]
    simp only [P, map_smul, map_sum, smul_eq_mul]; congr 1
    rw [Finset.sum_eq_single (∅ : Finset (Fin r))]
    · rw [show gProd ∅ = LinearMap.id from Finset.noncommProd_empty _ _, LinearMap.trace_id,
        finrank_qubitSpace]; norm_cast
    · intro s _ hs
      rcases commProd_pauliE_phase ν c d hν hcomm_op s with ⟨α, _, hprod⟩
      rw [show gProd s = α • pauliE (∑ i ∈ s, c i) (∑ i ∈ s, d i) from hprod,
        map_smul, trace_pauliE_eq_zero_of_ne_zero (hne_zero s hs), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmulN : Module.finrank ℂ (stabilizerCode (generatedGroup gens)) * 2 ^ r = 2 ^ N := by
    exact_mod_cast (show (Module.finrank ℂ (stabilizerCode (generatedGroup gens)) : ℂ) *
      (2 : ℂ) ^ r = (2 : ℂ) ^ N by rw [htrace]; field_simp [h2r])
  have hrN : r ≤ N := by
    have hpos : 0 < Module.finrank ℂ (stabilizerCode (generatedGroup gens)) := by
      by_contra h0
      have hfin0 : Module.finrank ℂ (stabilizerCode (generatedGroup gens)) = 0 := by omega
      rw [hfin0, zero_mul] at hmulN
      exact pow_ne_zero N (by omega) hmulN.symm
    have hle : 2 ^ r ≤ 2 ^ N :=
      (one_mul (2 ^ r)).symm.le.trans ((Nat.mul_le_mul_right _ hpos).trans hmulN.le)
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) r)
    (hmulN.trans (by rw [← pow_add, Nat.sub_add_cancel hrN]))

/-- General stabilizer-code dimension lower bound: for any `r` commuting Hermitian Pauli
generators whose generated group excludes `-I`, the generated group is a stabilizer group and
the code dimension is at least `2 ^ (N - r)`. -/
theorem finrank_stabilizerCode_ge_of_comm {N r : ℕ}
    (ν : Fin r → ℂ) (c d : Fin r → Fin N → ZMod 2)
    (hν : ∀ i, ν i = 1 ∨ ν i = -1)
    (hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0)
    (hneg : -LinearMap.id ∉ generatedGroup (fun i : Fin r ↦ ν i • pauliE (c i) (d i))) :
    let gens := fun i : Fin r ↦ ν i • pauliE (c i) (d i)
    IsStabilizerGroup (generatedGroup gens) ∧
      2 ^ (N - r) ≤ Module.finrank ℂ (stabilizerCode (generatedGroup gens)) := by
  classical
  intro gens
  have hcomm_op := comm_signed_pauliE ν c d hcomm
  have hsq_op := sq_signed_pauliE ν c d hν
  let P : Finset (Fin r) → Prop :=
    fun s ↦ ∀ t : Finset (Fin r), t ⊆ s → ∑ i ∈ t, (c i, d i) = 0 → t = ∅
  rcases Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, by simp [P]⟩ with ⟨s, hsMem, hsMax⟩
  have hsP : P s := (Finset.mem_filter.mp hsMem).2
  let k := s.card
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let gens' : Fin k → QubitSpace N →ₗ[ℂ] QubitSpace N := fun j ↦ gens (e j).1
  have hind' : LinearIndependent (ZMod 2) (fun j : Fin k ↦ (c (e j).1, d (e j).1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let t : Finset (Fin r) := s.filter (fun i ↦ ∃ h : i ∈ s, g (e.symm ⟨i, h⟩) = 1)
    have htsum : ∑ i ∈ t, (c i, d i) = 0 := by
      rw [← hg, Fintype.sum_equiv e _ (fun i : s ↦ g (e.symm i) • (c i.1, d i.1))
          (fun _ ↦ by simp), Finset.univ_eq_attach, Finset.sum_filter, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_cases (g (e.symm i)) with h | h <;> simp [i.2, h]
    have ht0 := hsP t (Finset.filter_subset _ s) htsum
    by_contra hgj
    have hgj1 : g j = 1 := (zmod2_cases (g j)).resolve_left hgj
    have hmem : (e j).1 ∈ t := Finset.mem_filter.mpr ⟨(e j).2, (e j).2, by simpa using hgj1⟩
    rw [ht0] at hmem; exact Finset.notMem_empty _ hmem
  have hsub_eq : generatedGroup gens' = generatedGroup gens := by
    apply Set.Subset.antisymm
    · intro g hg
      refine Submonoid.closure_induction ?_ (Submonoid.one_mem _)
        (fun _ _ _ _ hx hy ↦ Submonoid.mul_mem _ hx hy) hg
      rintro _ ⟨j, rfl⟩; exact Submonoid.subset_closure ⟨(e j).1, rfl⟩
    · intro g hg
      refine Submonoid.closure_induction ?_ (Submonoid.one_mem _)
        (fun _ _ _ _ hx hy ↦ Submonoid.mul_mem _ hx hy) hg
      rintro _ ⟨i, rfl⟩
      by_cases his : i ∈ s
      · rw [show gens i = gens' (e.symm ⟨i, his⟩) by simp [gens']]
        exact Submonoid.subset_closure ⟨_, rfl⟩
      · have hnotP : ¬ P (insert i s) := fun hPin ↦ by
          have hle := hsMax (insert i s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPin⟩)
          rw [Finset.card_insert_of_notMem his] at hle; omega
        simp only [P, not_forall] at hnotP
        rcases hnotP with ⟨t, htSub, htSum, htNe⟩
        have hit : i ∈ t := by
          by_contra hni
          exact htNe (hsP t (fun x hx ↦ (Finset.mem_insert.mp (htSub hx)).resolve_left
            (fun h ↦ hni (h ▸ hx))) htSum)
        let t' := t.erase i
        have ht's : t' ⊆ s := fun x hx ↦
          (Finset.mem_insert.mp (htSub (Finset.mem_erase.mp hx).2)).resolve_left
            (Finset.mem_erase.mp hx).1
        have hadd : (c i, d i) + ∑ j ∈ t', (c j, d j) = 0 := by
          rwa [Finset.add_sum_erase t (fun j ↦ (c j, d j)) hit]
        have hpair : ∀ (u v : Fin N → ZMod 2), u + v = 0 → v = u := fun u v huv ↦ by
          calc v = (u + u) + v := by rw [vec_add_self, zero_add]
            _ = u + (u + v) := add_assoc _ _ _
            _ = u := by rw [huv, add_zero]
        have hc_eq : (∑ j ∈ t', c j) = c i :=
          hpair _ _ (by simpa [Prod.fst_sum] using congrArg Prod.fst hadd)
        have hd_eq : (∑ j ∈ t', d j) = d i :=
          hpair _ _ (by simpa [Prod.snd_sum] using congrArg Prod.snd hadd)
        let gt' := commProd gens hcomm_op t'
        have hgt'_mem' : gt' ∈ generatedGroup gens' := by
          have hsub : ∀ u : Finset (Fin r), u ⊆ s →
              commProd gens hcomm_op u ∈ generatedGroup gens' := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _; rw [show commProd gens hcomm_op ∅ = 1 from
                Finset.noncommProd_empty _ _]; exact Submonoid.one_mem _
            | @insert a u hau ih =>
              intro hus
              rw [show commProd gens hcomm_op (insert a u) = gens a * commProd gens hcomm_op u
                from Finset.noncommProd_insert_of_notMem u a gens _ hau]
              have has : a ∈ s := hus (Finset.mem_insert_self a u)
              have ha_mem : gens a ∈ generatedGroup gens' := by
                rw [show gens a = gens' (e.symm ⟨a, has⟩) by simp [gens']]
                exact Submonoid.subset_closure ⟨_, rfl⟩
              exact Submonoid.mul_mem _ ha_mem
                (ih fun x hx ↦ hus (Finset.mem_insert_of_mem hx))
          exact hsub t' ht's
        have hgt'_mem : gt' ∈ generatedGroup gens :=
          (mem_generatedGroup_iff_commProd gens hcomm_op hsq_op gt').mpr ⟨t', rfl⟩
        rcases commProd_pauliE_phase ν c d hν hcomm_op t' with ⟨α, hα, hprod⟩
        have hprod' : gt' = α • pauliE (c i) (d i) := by simpa [gt', gens, hc_eq, hd_eq] using hprod
        have hcomp_id : gens i ∘ₗ gt' = (ν i * α) • LinearMap.id := by
          rw [hprod']
          simp [gens, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]
        have hsign : ν i * α = 1 := by
          have hcases : ν i * α = 1 ∨ ν i * α = -1 := by
            rcases hν i with h1 | h1 <;> rcases hα with h2 | h2 <;> simp [h1, h2]
          refine hcases.resolve_right fun hneg1 ↦ hneg ?_
          rw [show -LinearMap.id = gens i ∘ₗ gt' by rw [hcomp_id, hneg1, neg_one_smul]]
          exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨i, rfl⟩) hgt'_mem
        have hgt'_sq : gt' ∘ₗ gt' = LinearMap.id := by
          rw [hprod', LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, pauliE_comp_self]
          rcases hα with rfl | rfl <;> simp
        rw [show gens i = gt' by
          calc gens i = gens i ∘ₗ (gt' ∘ₗ gt') := by rw [hgt'_sq, LinearMap.comp_id]
            _ = (gens i ∘ₗ gt') ∘ₗ gt' := (LinearMap.comp_assoc _ _ _).symm
            _ = gt' := by rw [hcomp_id, hsign, one_smul, LinearMap.id_comp]]
        exact hgt'_mem'
  have hmain := isStabilizerGroup_of_indep (fun j ↦ ν (e j).1) (fun j ↦ c (e j).1)
    (fun j ↦ d (e j).1) (fun j ↦ hν (e j).1) (fun i j ↦ hcomm (e i).1 (e j).1) hind'
  dsimp only at hmain
  rw [show (fun j ↦ ν (e j).1 • pauliE (c (e j).1) (d (e j).1)) = gens' from rfl, hsub_eq] at hmain
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  exact Nat.pow_le_pow_right (by omega)
    (Nat.sub_le_sub_left ((Finset.card_le_univ s).trans_eq (Fintype.card_fin r)) N)

/-! ### Section 4: Pauli matrix symplectic inner product, CSS codes, and examples -/

/-- Symplectic inner product of Pauli matrices. -/
def pauliMatrixSymplectic {m₁ m₂ n : ℕ}
    (P : Matrix (Fin m₁) (Fin n) PauliSymbol)
    (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) : Matrix (Fin m₁) (Fin m₂) (ZMod 2) :=
  Matrix.of fun i j ↦ ∑ k : Fin n, (P i k).symplecticInner (Q j k)

@[simp] theorem pauliMatrixSymplectic_apply {m₁ m₂ n : ℕ}
    (P : Matrix (Fin m₁) (Fin n) PauliSymbol)
    (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) (i : Fin m₁) (j : Fin m₂) :
    pauliMatrixSymplectic P Q i j = ∑ k : Fin n, (P i k).symplecticInner (Q j k) := rfl

theorem pauliMatrixSymplectic_eq_mul {m₁ m₂ n : ℕ}
    (P : Matrix (Fin m₁) (Fin n) PauliSymbol)
    (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) :
    pauliMatrixSymplectic P Q =
      P.map PauliSymbol.xBit * (Q.map PauliSymbol.zBit)ᵀ +
        P.map PauliSymbol.zBit * (Q.map PauliSymbol.xBit)ᵀ := by
  ext i j; simp [pauliMatrixSymplectic, Matrix.mul_apply, PauliSymbol.symplecticInner,
    Finset.sum_add_distrib]

theorem pauliMatrixSymplectic_apply_eq_zero_iff_comm {m₁ m₂ n : ℕ}
    (P : Matrix (Fin m₁) (Fin n) PauliSymbol)
    (Q : Matrix (Fin m₂) (Fin n) PauliSymbol) (i : Fin m₁) (j : Fin m₂) :
    pauliMatrixSymplectic P Q i j = 0 ↔
      pauliOp (P i) ∘ₗ pauliOp (Q j) = pauliOp (Q j) ∘ₗ pauliOp (P i) := by
  rw [pauliOp, pauliOp, pauliE_commute_iff]
  simp only [pauliMatrixSymplectic_apply, symplecticInnerVec, dotProduct,
    PauliSymbol.symplecticInner, Finset.sum_add_distrib]

/-- A CSS parity-check matrix with vanishing self-symplectic product automatically excludes `-I`
from its generated group and defines a stabilizer code of dimension at least `2 ^ (N - r)`. -/
theorem isStabilizerGroup_of_css {N r : ℕ}
    (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (hcss : ∀ i : Fin r, (∀ j : Fin N, (H i j).IsXType) ∨ (∀ j : Fin N, (H i j).IsZType))
    (hsymp : pauliMatrixSymplectic H H = 0) :
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (H i))) ∧
      2 ^ (N - r) ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (H i)))) := by
  classical
  let c : Fin r → Fin N → ZMod 2 := fun i k ↦ (H i k).xBit
  let d : Fin r → Fin N → ZMod 2 := fun i k ↦ (H i k).zBit
  have hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := fun i j ↦
    (pauliE_commute_iff (c i) (d i) (c j) (d j)).mp
      ((pauliMatrixSymplectic_apply_eq_zero_iff_comm H H i j).mp (by rw [hsymp]; rfl))
  have hcomm_op : ∀ i j, Commute (pauliOp (H i)) (pauliOp (H j)) := fun i j ↦
    (pauliMatrixSymplectic_apply_eq_zero_iff_comm H H i j).mp (by rw [hsymp]; rfl)
  have hsq_op : ∀ i, pauliOp (H i) * pauliOp (H i) = 1 := fun i ↦ pauliE_comp_self (c i) (d i)
  have hneg : -LinearMap.id ∉ generatedGroup (fun i ↦ pauliOp (H i)) := fun hmem ↦ by
    rcases (mem_generatedGroup_iff_commProd (fun i ↦ pauliOp (H i)) hcomm_op hsq_op _).mp hmem
      with ⟨s, hs⟩
    let sX := s.filter (fun i ↦ ∀ j : Fin N, (H i j).IsXType)
    let sZ := s \ sX
    have hsd : symmDiff sX sZ = s := by
      ext i; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_filter, sX, sZ]; tauto
    have hprodX : ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j, (H i j).IsXType) →
        commProd (fun i ↦ pauliOp (H i)) hcomm_op t = pauliD (∑ i ∈ t, c i) 0 := by
      intro t; induction t using Finset.induction_on with
      | empty =>
        intro _
        rw [show commProd _ hcomm_op ∅ = LinearMap.id from Finset.noncommProd_empty _ _]; simp
      | @insert a t hat ih =>
        intro ht
        rw [show commProd _ hcomm_op (insert a t) = pauliOp (H a) * commProd _ hcomm_op t from
          Finset.noncommProd_insert_of_notMem t a _ _ hat, Module.End.mul_eq_comp,
          ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hat]
        have haZ : ∀ k, (H a k).zBit = 0 := ht a (Finset.mem_insert_self a t)
        rw [show pauliOp (H a) = pauliD (c a) 0 by
            simp [pauliOp, pauliE, c, haZ]; rfl,
          pauliD_comp_pauliD]; simp
    have hprodZ : ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j, (H i j).IsZType) →
        commProd (fun i ↦ pauliOp (H i)) hcomm_op t = pauliD 0 (∑ i ∈ t, d i) := by
      intro t; induction t using Finset.induction_on with
      | empty =>
        intro _
        rw [show commProd _ hcomm_op ∅ = LinearMap.id from Finset.noncommProd_empty _ _]; simp
      | @insert a t hat ih =>
        intro ht
        rw [show commProd _ hcomm_op (insert a t) = pauliOp (H a) * commProd _ hcomm_op t from
          Finset.noncommProd_insert_of_notMem t a _ _ hat, Module.End.mul_eq_comp,
          ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hat]
        have haX : ∀ k, (H a k).xBit = 0 := ht a (Finset.mem_insert_self a t)
        rw [show pauliOp (H a) = pauliD 0 (d a) by
            simp [pauliOp, pauliE, d, haX]; rfl,
          pauliD_comp_pauliD]; simp
    have hsZ : ∀ i ∈ sZ, ∀ j, (H i j).IsZType := fun i hi ↦
      (hcss i).resolve_left fun hX ↦ (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hX⟩)
    rw [← hsd, ← commProd_mul_commProd _ hcomm_op hsq_op sX sZ, Module.End.mul_eq_comp,
      hprodX sX (fun _ hi ↦ (Finset.mem_filter.mp hi).2), hprodZ sZ hsZ, pauliD_comp_pauliD] at hs
    simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul, add_zero, zero_add] at hs
    rcases (pauliD_eq_smul_id_iff _ _ (-1 : ℂ)).mp (by rw [← hs, neg_one_smul]) with ⟨_, _, h1⟩
    norm_num at h1
  have hgens : (fun i : Fin r ↦ (1 : ℂ) • pauliE (c i) (d i)) = (fun i ↦ pauliOp (H i)) := by
    funext i; simp [pauliOp, c, d]
  have hmain := finrank_stabilizerCode_ge_of_comm (fun _ : Fin r ↦ (1 : ℂ)) c d
    (fun _ ↦ Or.inl rfl) hcomm (by rw [hgens]; exact hneg)
  dsimp only at hmain; rw [hgens] at hmain; exact hmain

/-- Worked symplectic matrix inner product from Section IV (Example 3). -/
theorem example_matrix_multiplication :
    pauliMatrixSymplectic
      (![![PauliSymbol.X, .Y, .Z, .I]] : Matrix (Fin 1) (Fin 4) PauliSymbol)
      (![![PauliSymbol.I, .X, .Z, .Y], ![.Z, .Y, .X, .X]] : Matrix (Fin 2) (Fin 4) PauliSymbol) =
    ![![1, 0]] := by
  ext i j; fin_cases i; fin_cases j <;> decide

/-- Dependent non-CSS counterexample: `H = [[X,X],[Z,Z],[Y,Y]]` satisfies `⟨H, H⟩_s = 0`, yet
the product of its three row operators equals `-I` and its stabilizer code collapses to `⊥`. -/
theorem counterexample_dependent_non_css_minus_id :
    let H : Matrix (Fin 3) (Fin 2) PauliSymbol := ![![.X, .X], ![.Z, .Z], ![.Y, .Y]]
    pauliMatrixSymplectic H H = 0 ∧
      pauliOp (H 0) ∘ₗ pauliOp (H 1) ∘ₗ pauliOp (H 2) = -LinearMap.id ∧
      -LinearMap.id ∈ generatedGroup (fun i ↦ pauliOp (H i)) ∧
      stabilizerCode (generatedGroup (fun i ↦ pauliOp (H i))) = ⊥ := by
  intro H
  have hsymp : pauliMatrixSymplectic H H = 0 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hprod : pauliOp (H 0) ∘ₗ pauliOp (H 1) ∘ₗ pauliOp (H 2) = -LinearMap.id := by
    have h01 : pauliOp (H 0) ∘ₗ pauliOp (H 1) = -pauliOp (H 2) := by
      simp only [pauliOp, pauliE, LinearMap.smul_comp, LinearMap.comp_smul, pauliD_comp_pauliD,
        smul_smul]
      have hw0 : ∑ k : Fin 2, (H 0 k).xBit.val * (H 0 k).zBit.val = 0 := by decide
      have hw1 : ∑ k : Fin 2, (H 1 k).xBit.val * (H 1 k).zBit.val = 0 := by decide
      have hw2 : ∑ k : Fin 2, (H 2 k).xBit.val * (H 2 k).zBit.val = 2 := by decide
      have hdot : (fun k : Fin 2 ↦ (H 0 k).zBit) ⬝ᵥ (fun k : Fin 2 ↦ (H 1 k).xBit) = 0 := by
        decide
      have hx : (fun k : Fin 2 ↦ (H 0 k).xBit) + (fun k ↦ (H 1 k).xBit) =
          fun k ↦ (H 2 k).xBit := by funext k; fin_cases k <;> decide
      have hz : (fun k : Fin 2 ↦ (H 0 k).zBit) + (fun k ↦ (H 1 k).zBit) =
          fun k ↦ (H 2 k).zBit := by funext k; fin_cases k <;> decide
      rw [hw0, hw1, hw2, hdot, hx, hz]; simp [Complex.I_sq]
    rw [← LinearMap.comp_assoc, h01, LinearMap.neg_comp, pauliOp, pauliE_comp_self]
  have hneg : -LinearMap.id ∈ generatedGroup (fun i ↦ pauliOp (H i)) := by
    rw [← hprod]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨0, rfl⟩)
      (Submonoid.mul_mem _ (Submonoid.subset_closure ⟨1, rfl⟩) (Submonoid.subset_closure ⟨2, rfl⟩))
  have hbot : stabilizerCode (generatedGroup (fun i ↦ pauliOp (H i))) = ⊥ := by
    rw [eq_bot_iff]; intro ψ hψ
    have h1 : -ψ = ψ := hψ (-LinearMap.id) hneg
    have h2 : (2 : ℂ) • ψ = 0 := by
      rw [two_smul]; calc ψ + ψ = (-ψ) + ψ := by nth_rw 1 [← h1]
        _ = 0 := neg_add_cancel ψ
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨hsymp, hprod, hneg, hbot⟩

/-! ### Section 5: Bivariate Laurent Pauli matrices (Section IV.B) -/

/-- Bivariate Laurent polynomials over $\mathbb{F}_2$ in indeterminates $U$ (`varX`) and
$V$ (`varY`). -/
abbrev BiLaurentF2 : Type := LaurentPolynomial.BivariateLaurent (ZMod 2)

/-- The coordinate-inversion ring endomorphism $p(U, V) \mapsto p(U^{-1}, V^{-1})$. -/
noncomputable def biLaurentInv : BiLaurentF2 →+* BiLaurentF2 :=
  LaurentPolynomial.evalTwo
    ((LaurentPolynomial.C : LaurentPolynomial (ZMod 2) →+* BiLaurentF2).comp LaurentPolynomial.C)
    (LaurentPolynomial.varXUnit (ZMod 2))⁻¹ (LaurentPolynomial.varYUnit (ZMod 2))⁻¹

@[simp] theorem biLaurentInv_C_C (s : ZMod 2) :
    biLaurentInv (LaurentPolynomial.C (LaurentPolynomial.C s)) =
      LaurentPolynomial.C (LaurentPolynomial.C s) := by simp [biLaurentInv]

@[simp] theorem biLaurentInv_monomial (i j : ℤ) :
    biLaurentInv (LaurentPolynomial.monomial (ZMod 2) i j) =
      LaurentPolynomial.monomial (ZMod 2) (-i) (-j) := by
  simp only [biLaurentInv, LaurentPolynomial.evalTwo_monomial, inv_zpow, ← zpow_neg,
    LaurentPolynomial.varXUnit_zpow_val, LaurentPolynomial.varYUnit_zpow_val,
    LaurentPolynomial.monomial_mul_monomial, add_zero, zero_add]

@[simp] theorem biLaurentInv_biLaurentInv (p : BiLaurentF2) :
    biLaurentInv (biLaurentInv p) = p := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial _ _ _ => simp

@[simp] theorem biLaurentInv_coeff_coeff (p : BiLaurentF2) (k l : ℤ) :
    ((biLaurentInv p).coeff l).coeff k = (p.coeff (-l)).coeff (-k) := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial i j s =>
    simp only [map_mul, biLaurentInv_C_C, biLaurentInv_monomial,
      LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
    have hiff : (-j = l ∧ -i = k) ↔ (j = -l ∧ i = -k) := by omega
    simp [hiff]

private theorem biLaurent_coeff_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → BiLaurentF2)
    (k l : ℤ) : (((∑ i ∈ s, f i).coeff l).coeff k) = ∑ i ∈ s, ((f i).coeff l).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | @insert a s has _ => simp [Finset.sum_insert has]

private theorem biLaurent_eq_sum_monomial (p : BiLaurentF2) (S₁ S₂ : Finset ℤ)
    (hS : ∀ i j : ℤ, (p.coeff j).coeff i ≠ 0 → i ∈ S₁ ∧ j ∈ S₂) :
    p = ∑ i ∈ S₁, ∑ j ∈ S₂,
      LaurentPolynomial.C (LaurentPolynomial.C ((p.coeff j).coeff i)) *
        LaurentPolynomial.monomial (ZMod 2) i j := by
  refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
  simp only [biLaurent_coeff_coeff_sum, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  by_cases hmem : k ∈ S₁ ∧ l ∈ S₂
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [hjl]
      · intro hl; exact absurd hmem.2 hl
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [hik]
    · intro hk; exact absurd hmem.1 hk
  · have h0 : (p.coeff l).coeff k = 0 := by_contra fun hne ↦ hmem (hS k l hne)
    rw [h0]; symm
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    split_ifs with h
    · exact absurd ⟨h.2 ▸ hi, h.1 ▸ hj⟩ hmem
    · rfl

private theorem coeff_coeff_C_C_mul_monomial_mul (s : ZMod 2) (i j : ℤ) (q : BiLaurentF2)
    (k l : ℤ) :
    ((LaurentPolynomial.C (LaurentPolynomial.C s) *
        (LaurentPolynomial.monomial (ZMod 2) i j * q)).coeff l).coeff k =
      s * (q.coeff (l - j)).coeff (k - i) := by
  induction q using LaurentPolynomial.bivariate_induction_on with
  | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | C_C_mul_monomial a b t =>
    have hmul : LaurentPolynomial.C (LaurentPolynomial.C s) *
        (LaurentPolynomial.monomial (ZMod 2) i j *
          (LaurentPolynomial.C (LaurentPolynomial.C t) *
            LaurentPolynomial.monomial (ZMod 2) a b)) =
        LaurentPolynomial.C (LaurentPolynomial.C (s * t)) *
          LaurentPolynomial.monomial (ZMod 2) (i + a) (j + b) := by
      rw [map_mul, map_mul, ← LaurentPolynomial.monomial_mul_monomial]; ring
    rw [hmul, LaurentPolynomial.coeff_coeff_C_C_mul_monomial,
      LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
    have hiff : (j + b = l ∧ i + a = k) ↔ (b = l - j ∧ a = k - i) := by omega
    by_cases h1 : j + b = l ∧ i + a = k
    · have h2 := hiff.mp h1; simp [h2]
    · simp only [h1, mt hiff.mpr h1, ↓reduceIte, mul_zero]

private theorem coeff_coeff_mul_eq_sum (p q : BiLaurentF2) (S₁ S₂ : Finset ℤ)
    (hS : ∀ i j : ℤ, (p.coeff j).coeff i ≠ 0 → i ∈ S₁ ∧ j ∈ S₂) (k l : ℤ) :
    ((p * q).coeff l).coeff k =
      ∑ i ∈ S₁, ∑ j ∈ S₂, ((p.coeff j).coeff i) * ((q.coeff (l - j)).coeff (k - i)) := by
  conv_lhs => rw [biLaurent_eq_sum_monomial p S₁ S₂ hS]
  simp only [Finset.sum_mul, biLaurent_coeff_coeff_sum, mul_assoc, coeff_coeff_C_C_mul_monomial_mul]

/-- An `r × n` Pauli bivariate Laurent matrix represented as its `(X, Z)` component pair. -/
abbrev PauliLaurentMatrix (r n : ℕ) : Type :=
  Matrix (Fin r) (Fin n) BiLaurentF2 × Matrix (Fin r) (Fin n) BiLaurentF2

/-- Apply `(U, V) ↦ (U⁻¹, V⁻¹)` entrywise to a Pauli Laurent matrix. -/
noncomputable def PauliLaurentMatrix.invUV {r n : ℕ} (P : PauliLaurentMatrix r n) :
    PauliLaurentMatrix r n := (P.1.map biLaurentInv, P.2.map biLaurentInv)

/-- Construct a pure-`X` Pauli Laurent matrix from a binary Laurent matrix. -/
noncomputable def PauliLaurentMatrix.ofX {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    PauliLaurentMatrix r n := (M, 0)

/-- Construct a pure-`Z` Pauli Laurent matrix from a binary Laurent matrix. -/
noncomputable def PauliLaurentMatrix.ofZ {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    PauliLaurentMatrix r n := (0, M)

/-- Construct a pure-`Y` Pauli Laurent matrix from a binary Laurent matrix. -/
def PauliLaurentMatrix.ofY {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    PauliLaurentMatrix r n := (M, M)

/-- Extract the coefficient matrix of $U^i V^j$ from a Pauli bivariate Laurent matrix. -/
noncomputable def PauliLaurentMatrix.coeffMatrix {r n : ℕ} (P : PauliLaurentMatrix r n)
    (i j : ℤ) : Matrix (Fin r) (Fin n) PauliSymbol :=
  Matrix.of fun a b ↦
    PauliSymbol.ofBits (((P.1 a b).coeff j).coeff i) (((P.2 a b).coeff j).coeff i)

@[simp] theorem PauliLaurentMatrix.invUV_invUV {r n : ℕ} (P : PauliLaurentMatrix r n) :
    P.invUV.invUV = P := by rcases P with ⟨PX, PZ⟩; ext a b <;> simp [PauliLaurentMatrix.invUV]

@[simp] theorem PauliLaurentMatrix.coeffMatrix_invUV {r n : ℕ} (P : PauliLaurentMatrix r n)
    (i j : ℤ) : P.invUV.coeffMatrix i j = P.coeffMatrix (-i) (-j) := by
  exact Matrix.ext fun a b ↦ by simp [PauliLaurentMatrix.coeffMatrix, PauliLaurentMatrix.invUV]

/-- Symplectic inner product of two Pauli bivariate Laurent matrices. -/
noncomputable def laurentSymplectic {r₁ r₂ n : ℕ}
    (P : PauliLaurentMatrix r₁ n) (Q : PauliLaurentMatrix r₂ n) :
    Matrix (Fin r₁) (Fin r₂) BiLaurentF2 := P.1 * Q.2ᵀ + P.2 * Q.1ᵀ

/-- Coefficient convolution identity (Definition 1): the coefficient of $U^k V^l$ in
$\langle \mathbf{P}, \mathbf{Q} \rangle_s$ equals
$\sum_{i, j} \langle \mathbf{P}_{i,j}, \mathbf{Q}_{k-i, l-j} \rangle_s$. -/
theorem laurentSymplectic_coeff_coeff {r₁ r₂ n : ℕ}
    (P : PauliLaurentMatrix r₁ n) (Q : PauliLaurentMatrix r₂ n)
    (S₁ S₂ : Finset ℤ)
    (hS : ∀ i j : ℤ, P.coeffMatrix i j ≠ 0 → i ∈ S₁ ∧ j ∈ S₂)
    (k l : ℤ) :
    Matrix.of (fun a b ↦ ((laurentSymplectic P Q a b).coeff l).coeff k) =
      ∑ i ∈ S₁, ∑ j ∈ S₂,
        pauliMatrixSymplectic (P.coeffMatrix i j) (Q.coeffMatrix (k - i) (l - j)) := by
  ext a b
  have hS1 : ∀ c : Fin n, ∀ i j : ℤ, ((P.1 a c).coeff j).coeff i ≠ 0 → i ∈ S₁ ∧ j ∈ S₂ :=
    fun c i j hne ↦ hS i j fun h0 ↦
      hne (by
        have hx0 : PauliSymbol.I.xBit = 0 := rfl
        simpa [PauliLaurentMatrix.coeffMatrix, PauliSymbol.zero_eq_I, hx0] using
          congrArg (fun M ↦ (M a c).xBit) h0)
  have hS2 : ∀ c : Fin n, ∀ i j : ℤ, ((P.2 a c).coeff j).coeff i ≠ 0 → i ∈ S₁ ∧ j ∈ S₂ :=
    fun c i j hne ↦ hS i j fun h0 ↦
      hne (by
        have hz0 : PauliSymbol.I.zBit = 0 := rfl
        simpa [PauliLaurentMatrix.coeffMatrix, PauliSymbol.zero_eq_I, hz0] using
          congrArg (fun M ↦ (M a c).zBit) h0)
  simp only [Matrix.of_apply, laurentSymplectic, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sum_apply, pauliMatrixSymplectic_apply,
    PauliLaurentMatrix.coeffMatrix, PauliSymbol.symplecticInner, PauliSymbol.xBit_ofBits,
    PauliSymbol.zBit_ofBits]
  change ((∑ c : Fin n, P.1 a c * Q.2 b c).coeff l).coeff k +
      ((∑ c : Fin n, P.2 a c * Q.1 b c).coeff l).coeff k = _
  simp only [biLaurent_coeff_coeff_sum]
  simp_rw [fun c ↦ coeff_coeff_mul_eq_sum (P.1 a c) (Q.2 b c) S₁ S₂ (hS1 c) k l,
    fun c ↦ coeff_coeff_mul_eq_sum (P.2 a c) (Q.1 b c) S₁ S₂ (hS2 c) k l]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Characteristic function (Definition 2):
$\mathbf{F}(U, V) = \sum_{i=0}^{m_1} \sum_{j=0}^{m_2} \mathbf{H}_{i,j} U^i V^j$. -/
noncomputable def charFunc {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    PauliLaurentMatrix r n :=
  (Matrix.of fun a b ↦ ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b).xBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ),
   Matrix.of fun a b ↦ ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b).zBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ))

/-- Extracting the `(i, j)` coefficient matrix of `charFunc H` recovers `H_{i,j}` on
`0 ≤ i ≤ m₁, 0 ≤ j ≤ m₂` and `0` (`I`) outside that rectangle. -/
theorem charFunc_coeffMatrix {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (i j : ℤ) :
    (charFunc H).coeffMatrix i j =
      if h : (0 ≤ i ∧ i ≤ m₁) ∧ (0 ≤ j ∧ j ≤ m₂) then
        H ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩
      else 0 := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [PauliLaurentMatrix.coeffMatrix, Matrix.of_apply, charFunc,
    biLaurent_coeff_coeff_sum, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  split_ifs with h
  · let i₀ : Fin (m₁ + 1) := ⟨i.toNat, by omega⟩
    let j₀ : Fin (m₂ + 1) := ⟨j.toNat, by omega⟩
    have hi₀ : (i₀ : ℤ) = i := by simp [i₀]; omega
    have hj₀ : (j₀ : ℤ) = j := by simp [j₀]; omega
    have hsum : ∀ (f : Fin (m₁ + 1) → Fin (m₂ + 1) → ZMod 2),
        ∑ i' : Fin (m₁ + 1), ∑ j' : Fin (m₂ + 1),
          (if (j' : ℤ) = j ∧ (i' : ℤ) = i then f i' j' else 0) = f i₀ j₀ := fun f ↦ by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [hi₀, hj₀]
        · intro j' _ hj'; have : (j' : ℤ) ≠ j := fun heq ↦ hj' (Fin.ext (by omega)); simp [this]
        · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have : (i' : ℤ) ≠ i := fun heq ↦ hi' (Fin.ext (by omega)); simp [this]
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    rw [hsum (fun i' j' ↦ (H i' j' a b).xBit), hsum (fun i' j' ↦ (H i' j' a b).zBit)]
    exact PauliSymbol.ofBits_xBit_zBit (H i₀ j₀ a b)
  · have hzero : ∀ (f : Fin (m₁ + 1) → Fin (m₂ + 1) → ZMod 2),
        ∑ i' : Fin (m₁ + 1), ∑ j' : Fin (m₂ + 1),
          (if (j' : ℤ) = j ∧ (i' : ℤ) = i then f i' j' else 0) = 0 := fun f ↦
      Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) h
    rw [hzero, hzero]; rfl

@[simp] theorem charFunc_coeffMatrix_fin {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1)) :
    (charFunc H).coeffMatrix (i : ℤ) (j : ℤ) = H i j := by
  rw [charFunc_coeffMatrix]
  have h : (0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ m₁) ∧ (0 ≤ (j : ℤ) ∧ (j : ℤ) ≤ m₂) := by omega
  simp [h]

/-- The complementary bivariate Laurent polynomial
$\bar{p}(U, V) = U^{m_1} V^{m_2} p(U^{-1}, V^{-1})$. -/
noncomputable def complementaryPoly (m₁ m₂ : ℕ) (p : BiLaurentF2) : BiLaurentF2 :=
  LaurentPolynomial.monomial (ZMod 2) m₁ m₂ * biLaurentInv p

/-- Entrywise complementary polynomial operation on a matrix over `BiLaurentF2`. -/
noncomputable def complementaryMatrix {α β : Type*} (m₁ m₂ : ℕ)
    (M : Matrix α β BiLaurentF2) : Matrix α β BiLaurentF2 := M.map (complementaryPoly m₁ m₂)

@[simp] theorem complementaryPoly_monomial (m₁ m₂ : ℕ) (s t : ℤ) :
    complementaryPoly m₁ m₂ (LaurentPolynomial.monomial (ZMod 2) s t) =
      LaurentPolynomial.monomial (ZMod 2) ((m₁ : ℤ) - s) ((m₂ : ℤ) - t) := by
  simp [complementaryPoly, LaurentPolynomial.monomial_mul_monomial, sub_eq_add_neg]

theorem biLaurentInv_complementaryPoly (m₁ m₂ : ℕ) (p : BiLaurentF2) :
    biLaurentInv (complementaryPoly m₁ m₂ p) =
      LaurentPolynomial.monomial (ZMod 2) (-(m₁ : ℤ)) (-(m₂ : ℤ)) * p := by
  simp [complementaryPoly]

@[simp] theorem complementaryPoly_complementaryPoly (m₁ m₂ : ℕ) (p : BiLaurentF2) :
    complementaryPoly m₁ m₂ (complementaryPoly m₁ m₂ p) = p := by
  rw [complementaryPoly, biLaurentInv_complementaryPoly, ← mul_assoc,
    LaurentPolynomial.monomial_mul_monomial]; simp

theorem complementaryMatrix_invUV {α β : Type*} (m₁ m₂ : ℕ) (M : Matrix α β BiLaurentF2) :
    (complementaryMatrix m₁ m₂ M).map biLaurentInv =
      LaurentPolynomial.monomial (ZMod 2) (-(m₁ : ℤ)) (-(m₂ : ℤ)) • M := by
  ext a b; simp [complementaryMatrix, biLaurentInv_complementaryPoly]

@[simp] theorem complementaryMatrix_complementaryMatrix {α β : Type*} (m₁ m₂ : ℕ)
    (M : Matrix α β BiLaurentF2) :
    complementaryMatrix m₁ m₂ (complementaryMatrix m₁ m₂ M) = M := by
  ext a b; simp [complementaryMatrix]

@[simp] theorem PauliSymbol.xBit_I : PauliSymbol.I.xBit = 0 := rfl
@[simp] theorem PauliSymbol.xBit_X : PauliSymbol.X.xBit = 1 := rfl
@[simp] theorem PauliSymbol.xBit_Y : PauliSymbol.Y.xBit = 1 := rfl
@[simp] theorem PauliSymbol.xBit_Z : PauliSymbol.Z.xBit = 0 := rfl
@[simp] theorem PauliSymbol.zBit_I : PauliSymbol.I.zBit = 0 := rfl
@[simp] theorem PauliSymbol.zBit_X : PauliSymbol.X.zBit = 0 := rfl
@[simp] theorem PauliSymbol.zBit_Y : PauliSymbol.Y.zBit = 1 := rfl
@[simp] theorem PauliSymbol.zBit_Z : PauliSymbol.Z.zBit = 1 := rfl

theorem PauliSymbol.symplecticInner_def (p q : PauliSymbol) :
    p.symplecticInner q = p.xBit * q.zBit + p.zBit * q.xBit := rfl

theorem pauliOp_def {N : ℕ} (v : Fin N → PauliSymbol) :
    pauliOp v = pauliE (fun k ↦ (v k).xBit) (fun k ↦ (v k).zBit) := rfl

@[simp] theorem PauliLaurentMatrix.invUV_fst {r n : ℕ} (P : PauliLaurentMatrix r n) :
    P.invUV.1 = P.1.map biLaurentInv := rfl

@[simp] theorem PauliLaurentMatrix.invUV_snd {r n : ℕ} (P : PauliLaurentMatrix r n) :
    P.invUV.2 = P.2.map biLaurentInv := rfl

@[simp] theorem PauliLaurentMatrix.ofX_fst {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    (PauliLaurentMatrix.ofX M).1 = M := rfl

@[simp] theorem PauliLaurentMatrix.ofX_snd {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    (PauliLaurentMatrix.ofX M).2 = 0 := rfl

@[simp] theorem PauliLaurentMatrix.ofZ_fst {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    (PauliLaurentMatrix.ofZ M).1 = 0 := rfl

@[simp] theorem PauliLaurentMatrix.ofZ_snd {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    (PauliLaurentMatrix.ofZ M).2 = M := rfl

@[simp] theorem PauliLaurentMatrix.ofY_fst {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    (PauliLaurentMatrix.ofY M).1 = M := rfl

@[simp] theorem PauliLaurentMatrix.ofY_snd {r n : ℕ} (M : Matrix (Fin r) (Fin n) BiLaurentF2) :
    (PauliLaurentMatrix.ofY M).2 = M := rfl

@[simp] theorem PauliLaurentMatrix.coeffMatrix_apply {r n : ℕ} (P : PauliLaurentMatrix r n)
    (i j : ℤ) (a : Fin r) (b : Fin n) :
    P.coeffMatrix i j a b =
      PauliSymbol.ofBits (((P.1 a b).coeff j).coeff i) (((P.2 a b).coeff j).coeff i) := rfl

theorem laurentSymplectic_def {r₁ r₂ n : ℕ}
    (P : PauliLaurentMatrix r₁ n) (Q : PauliLaurentMatrix r₂ n) :
    laurentSymplectic P Q = P.1 * Q.2ᵀ + P.2 * Q.1ᵀ := rfl

theorem complementaryPoly_def (m₁ m₂ : ℕ) (p : BiLaurentF2) :
    complementaryPoly m₁ m₂ p = LaurentPolynomial.monomial (ZMod 2) m₁ m₂ * biLaurentInv p := rfl

@[simp] theorem complementaryMatrix_apply {α β : Type*} (m₁ m₂ : ℕ)
    (M : Matrix α β BiLaurentF2) (a : α) (b : β) :
    complementaryMatrix m₁ m₂ M a b = complementaryPoly m₁ m₂ (M a b) := rfl

theorem complementaryMatrix_eq_smul_map {α β : Type*} (m₁ m₂ : ℕ)
    (M : Matrix α β BiLaurentF2) :
    complementaryMatrix m₁ m₂ M =
      LaurentPolynomial.monomial (ZMod 2) m₁ m₂ • M.map biLaurentInv := by
  ext a b; simp [complementaryMatrix_apply, complementaryPoly_def]

end Papers.arxiv_2305_00137
