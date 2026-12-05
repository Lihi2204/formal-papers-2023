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

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic

/-!
# Classical Spatially-Coupled LDPC Codes and Alternating Sum Cycle Conditions

Formalization of classical 1D and 2D spatially-coupled (SC) LDPC codes, circulant shift matrices,
protograph partitioning and quasi-cyclic lifting, Tanner graphs, and the alternating sum cycle
condition (Sections II.A, II.B, and V.A of Yang–Calderbank, *Spatially-Coupled QLDPC Codes*,
`arXiv:2305.00137v6`). All proofs use only standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix

/-! ### 1. Circulant shift matrices -/

section CirculantShift

/-- The `z × z` binary circulant shift matrix `σ_z`, with `(i, j)`-entry `1` iff
`i ≡ j + 1 (mod z)`. -/
def circulantShift (z : ℕ) : Matrix (Fin z) (Fin z) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i : ℕ) = ((j : ℕ) + 1) % z then 1 else 0

@[simp]
theorem circulantShift_apply (z : ℕ) (i j : Fin z) :
    circulantShift z i j = if (i : ℕ) = ((j : ℕ) + 1) % z then 1 else 0 := rfl

/-- `circulantShift z` coincides with `Matrix.circulant` for the unit vector at `1 mod z`. -/
theorem circulantShift_eq_circulant (z : ℕ) :
    circulantShift z = Matrix.circulant (fun k : Fin z ↦ if (k : ℕ) = 1 % z then 1 else 0) := by
  ext i j; simp only [circulantShift_apply, Matrix.circulant_apply]
  have hi := i.isLt; have hj := j.isLt
  have hiff : (i : ℕ) = ((j : ℕ) + 1) % z ↔ ((i - j : Fin z) : ℕ) = 1 % z := by
    rw [Fin.val_sub]
    constructor
    · intro h
      rw [h, Nat.add_mod_mod, show z - j.val + (j.val + 1) = z + 1 by omega, Nat.add_mod_left]
    · intro h
      rw [show (j.val + 1) % z = (j.val + 1 % z) % z by rw [Nat.add_mod_mod], ← h,
        Nat.add_mod_mod, show j.val + (z - j.val + i.val) = z + i.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  simp only [hiff]

/-- Entrywise formula for powers of the circulant shift matrix. -/
@[simp]
theorem circulantShift_pow_apply (z : ℕ) [NeZero z] (k : ℕ) (i j : Fin z) :
    (circulantShift z ^ k) i j = if (i : ℕ) = ((j : ℕ) + k) % z then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    let t₀ : Fin z := ⟨((j : ℕ) + 1) % z, Nat.mod_lt _ (NeZero.pos z)⟩
    rw [Finset.sum_eq_single t₀]
    · simp only [ih, circulantShift_apply, t₀, ↓reduceIte, mul_one]
      rw [Nat.mod_add_mod, show (j : ℕ) + 1 + k = (j : ℕ) + (k + 1) by omega]
    · intro t _ ht
      simp [circulantShift_apply, show (t : ℕ) ≠ ((j : ℕ) + 1) % z from fun h ↦ ht (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ t₀) hmem

/-- Reducing the exponent modulo `z` leaves `circulantShift z ^ k` unchanged. -/
theorem circulantShift_pow_mod (z : ℕ) [NeZero z] (k : ℕ) :
    circulantShift z ^ (k % z) = circulantShift z ^ k := by
  ext i j; simp only [circulantShift_pow_apply, Nat.add_mod_mod]

/-- The `z`-th power of the `z × z` circulant shift matrix is the identity. -/
@[simp]
theorem circulantShift_pow_self (z : ℕ) [NeZero z] : circulantShift z ^ z = 1 := by
  rw [← circulantShift_pow_mod, Nat.mod_self, pow_zero]

/-- The transpose of `σ_z ^ k` is `σ_z ^ (z - k % z)`. -/
theorem circulantShift_pow_transpose (z : ℕ) [NeZero z] (k : ℕ) :
    (circulantShift z ^ k)ᵀ = circulantShift z ^ (z - k % z) := by
  ext i j; simp only [Matrix.transpose_apply, circulantShift_pow_apply]
  have hk := Nat.mod_lt k (NeZero.pos z); have hi := i.isLt; have hj := j.isLt
  have hiff : (j : ℕ) = ((i : ℕ) + k) % z ↔ (i : ℕ) = ((j : ℕ) + (z - k % z)) % z := by
    constructor
    · intro h
      rw [show (j : ℕ) = ((i : ℕ) + k % z) % z by rw [Nat.add_mod_mod]; exact h,
        Nat.mod_add_mod, show i.val + k % z + (z - k % z) = i.val + z by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · intro h
      rw [show ((i : ℕ) + k) % z = ((i : ℕ) + k % z) % z by rw [Nat.add_mod_mod], h,
        Nat.mod_add_mod, show j.val + (z - k % z) + k % z = j.val + z by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simp only [hiff]

/-- Product of a shift power with the transpose of another shift power. -/
theorem circulantShift_pow_mul_transpose_eq (z : ℕ) [NeZero z] (a b : ℕ) :
    (circulantShift z ^ a) * (circulantShift z ^ b)ᵀ =
      circulantShift z ^ ((z + a % z - b % z) % z) := by
  rw [circulantShift_pow_transpose, ← pow_add, ← circulantShift_pow_mod]
  congr 1; have hb := Nat.mod_lt b (NeZero.pos z)
  rw [← Nat.mod_add_mod a z (z - b % z), show a % z + (z - b % z) = z + a % z - b % z by omega]

/-- Right orthogonality of shift powers: `σ_z ^ k * (σ_z ^ k)ᵀ = 1`. -/
theorem circulantShift_mul_transpose (z : ℕ) [NeZero z] (k : ℕ) :
    (circulantShift z ^ k) * (circulantShift z ^ k)ᵀ = 1 := by
  have hk := Nat.mod_lt k (NeZero.pos z)
  rw [circulantShift_pow_mul_transpose_eq, show z + k % z - k % z = z by omega,
    Nat.mod_self, pow_zero]

/-- Left orthogonality of shift powers: `(σ_z ^ k)ᵀ * σ_z ^ k = 1`. -/
theorem circulantShift_transpose_mul (z : ℕ) [NeZero z] (k : ℕ) :
    (circulantShift z ^ k)ᵀ * (circulantShift z ^ k) = 1 := by
  have hk := Nat.mod_lt k (NeZero.pos z)
  rw [circulantShift_pow_transpose, ← pow_add, ← circulantShift_pow_mod, ← Nat.add_mod_mod,
    show z - k % z + k % z = z by omega, Nat.mod_self, pow_zero]

/-- Integer-indexed power of the circulant shift matrix `σ_z`, reducing the exponent modulo `z`. -/
def circulantShiftZ (z : ℕ) (k : ℤ) : Matrix (Fin z) (Fin z) (ZMod 2) :=
  circulantShift z ^ (k.emod z).toNat

@[simp]
theorem circulantShiftZ_apply (z : ℕ) [NeZero z] (k : ℤ) (i j : Fin z) :
    circulantShiftZ z k i j =
      if (i : ℕ) = ((j : ℕ) + (k.emod z).toNat) % z then 1 else 0 := by
  simp [circulantShiftZ]

@[simp]
theorem circulantShiftZ_zero (z : ℕ) : circulantShiftZ z 0 = 1 := by
  have h : ((0 : ℤ).emod z).toNat = 0 := by change ((0 : ℤ) % (z : ℤ)).toNat = 0; simp
  rw [circulantShiftZ, h, pow_zero]

@[simp]
theorem circulantShiftZ_ofNat (z : ℕ) [NeZero z] (n : ℕ) :
    circulantShiftZ z (n : ℤ) = circulantShift z ^ n := by
  have h : ((n : ℤ).emod z).toNat = n % z := by
    change ((n : ℤ) % (z : ℤ)).toNat = n % z; rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [circulantShiftZ, h, circulantShift_pow_mod]

/-- Multiplication law for integer-indexed circulant shifts. -/
@[simp]
theorem circulantShiftZ_mul (z : ℕ) [NeZero z] (a b : ℤ) :
    circulantShiftZ z a * circulantShiftZ z b = circulantShiftZ z (a + b) := by
  have hz : (0 : ℤ) < z := Int.natCast_pos.mpr (NeZero.pos z)
  have ha0 : 0 ≤ a % (z : ℤ) := Int.emod_nonneg a hz.ne'
  have hb0 : 0 ≤ b % (z : ℤ) := Int.emod_nonneg b hz.ne'
  have hab0 : 0 ≤ (a + b) % (z : ℤ) := Int.emod_nonneg (a + b) hz.ne'
  rw [circulantShiftZ, circulantShiftZ, circulantShiftZ, ← pow_add, ← circulantShift_pow_mod]
  congr 1; apply Nat.cast_injective (R := ℤ)
  change ((((a % (z : ℤ)).toNat + (b % (z : ℤ)).toNat) % z : ℕ) : ℤ) =
    (((a + b) % (z : ℤ)).toNat : ℤ)
  rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0,
    Int.toNat_of_nonneg hab0, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

/-- Additive exponent law for integer-indexed circulant shifts. -/
theorem circulantShiftZ_add (z : ℕ) [NeZero z] (a b : ℤ) :
    circulantShiftZ z (a + b) = circulantShiftZ z a * circulantShiftZ z b :=
  (circulantShiftZ_mul z a b).symm

/-- Transpose of an integer-indexed circulant shift negates its exponent. -/
@[simp]
theorem circulantShiftZ_transpose (z : ℕ) [NeZero z] (k : ℤ) :
    (circulantShiftZ z k)ᵀ = circulantShiftZ z (-k) := by
  have hz : (0 : ℤ) < z := Int.natCast_pos.mpr (NeZero.pos z)
  have hk0 : 0 ≤ k % (z : ℤ) := Int.emod_nonneg k hz.ne'
  have hklt : k % (z : ℤ) < z := Int.emod_lt_of_pos k hz
  have hneg0 : 0 ≤ (-k) % (z : ℤ) := Int.emod_nonneg (-k) hz.ne'
  have hlt : (k % (z : ℤ)).toNat < z := by omega
  rw [circulantShiftZ, circulantShiftZ, circulantShift_pow_transpose]
  change circulantShift z ^ (z - (k % (z : ℤ)).toNat % z) =
    circulantShift z ^ ((-k) % (z : ℤ)).toNat
  rw [Nat.mod_eq_of_lt hlt, ← circulantShift_pow_mod]
  congr 1; apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_emod, Nat.cast_sub (Nat.le_of_lt hlt), Int.toNat_of_nonneg hk0,
    Int.toNat_of_nonneg hneg0, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show (z : ℤ) - k % (z : ℤ) - -k = (1 + k / (z : ℤ)) * (z : ℤ) by
      have := Int.emod_add_mul_ediv k (z : ℤ)
      rw [Int.add_mul, one_mul, mul_comm (k / (z : ℤ))]; omega,
    Int.mul_emod_left]

/-- Product of an integer-indexed circulant shift with the transpose of another. -/
theorem circulantShiftZ_mul_transpose (z : ℕ) [NeZero z] (a b : ℤ) :
    circulantShiftZ z a * (circulantShiftZ z b)ᵀ = circulantShiftZ z (a - b) := by
  rw [circulantShiftZ_transpose, circulantShiftZ_mul, sub_eq_add_neg]

end CirculantShift

/-! ### 2. Classical 1D and 2D spatially-coupled matrices -/

section SCMatrices

/-- The `i`-th component protograph matrix `H_i^P` induced by `B` and `P`. -/
def componentProtograph {γ κ m : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2)) (P : Matrix (Fin γ) (Fin κ) (Fin (m + 1)))
    (i : Fin (m + 1)) : Matrix (Fin γ) (Fin κ) (ZMod 2) :=
  Matrix.of fun s t ↦ if P s t = i then B s t else 0

@[simp]
theorem componentProtograph_apply {γ κ m : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2)) (P : Matrix (Fin γ) (Fin κ) (Fin (m + 1)))
    (i : Fin (m + 1)) (s : Fin γ) (t : Fin κ) :
    componentProtograph B P i s t = if P s t = i then B s t else 0 := rfl

/-- Summing all component protograph matrices recovers the base matrix `B`. -/
theorem sum_componentProtograph {γ κ m : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2)) (P : Matrix (Fin γ) (Fin κ) (Fin (m + 1))) :
    ∑ i : Fin (m + 1), componentProtograph B P i = B := by
  ext s t; simp [Matrix.sum_apply, componentProtograph_apply]

/-- The `i`-th quasi-cyclically lifted component matrix `H_i`. -/
def liftedComponentMatrix {γ κ m z : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2)) (P : Matrix (Fin γ) (Fin κ) (Fin (m + 1)))
    (L : Matrix (Fin γ) (Fin κ) (Fin z)) (i : Fin (m + 1)) :
    Matrix (Fin γ × Fin z) (Fin κ × Fin z) (ZMod 2) :=
  Matrix.of fun p q ↦
    if componentProtograph B P i p.1 q.1 = 1 then
      (circulantShift z ^ (L p.1 q.1 : ℕ)) p.2 q.2
    else 0

@[simp]
theorem liftedComponentMatrix_apply {γ κ m z : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2)) (P : Matrix (Fin γ) (Fin κ) (Fin (m + 1)))
    (L : Matrix (Fin γ) (Fin κ) (Fin z)) (i : Fin (m + 1))
    (s : Fin γ) (a : Fin z) (t : Fin κ) (b : Fin z) :
    liftedComponentMatrix B P L i (s, a) (t, b) =
      if componentProtograph B P i s t = 1 then (circulantShift z ^ (L s t : ℕ)) a b else 0 := rfl

section BlockSC
variable {α ι κ : Type*} [Zero α]

/-- Block-column generator placing component matrices `H 0, ..., H m` in the first `m + 1` block
entries and zero blocks elsewhere. -/
def scBlockFn (m L : ℕ) (H : Fin (m + 1) → Matrix ι κ α) (k : Fin L) : Matrix ι κ α :=
  if h : (k : ℕ) ≤ m then H ⟨k, Nat.lt_succ_of_le h⟩ else 0

@[simp]
theorem scBlockFn_apply (m L : ℕ) (H : Fin (m + 1) → Matrix ι κ α) (k : Fin L) (a : ι) (b : κ) :
    scBlockFn m L H k a b = if h : (k : ℕ) ≤ m then H ⟨k, Nat.lt_succ_of_le h⟩ a b else 0 := by
  unfold scBlockFn; split_ifs <;> rfl

/-- The 1D tail-biting (TB) spatially-coupled block-circulant matrix `H_TB`. -/
def scMatrixTB (m L : ℕ) (H : Fin (m + 1) → Matrix ι κ α) : Matrix (Fin L × ι) (Fin L × κ) α :=
  Matrix.blockCirculant (scBlockFn m L H)

@[simp]
theorem scMatrixTB_apply (m L : ℕ) (H : Fin (m + 1) → Matrix ι κ α)
    (i j : Fin L) (a : ι) (b : κ) :
    scMatrixTB m L H (i, a) (j, b) =
      if h : ((i - j : Fin L) : ℕ) ≤ m then
        H ⟨(i - j : Fin L), Nat.lt_succ_of_le h⟩ a b
      else 0 := by
  simp [scMatrixTB, Matrix.blockCirculant_apply]

/-- The 1D non-tail-biting (NTB) spatially-coupled matrix `H_NTB`. -/
def scMatrixNTB (m L : ℕ) (H : Fin (m + 1) → Matrix ι κ α) :
    Matrix (Fin (L + m) × ι) (Fin L × κ) α :=
  Matrix.of fun p q ↦
    if (q.1 : ℕ) ≤ (p.1 : ℕ) then
      if h2 : (p.1 : ℕ) - (q.1 : ℕ) ≤ m then
        H ⟨(p.1 : ℕ) - (q.1 : ℕ), Nat.lt_succ_of_le h2⟩ p.2 q.2
      else 0
    else 0

@[simp]
theorem scMatrixNTB_apply (m L : ℕ) (H : Fin (m + 1) → Matrix ι κ α)
    (i : Fin (L + m)) (j : Fin L) (a : ι) (b : κ) :
    scMatrixNTB m L H (i, a) (j, b) =
      if (j : ℕ) ≤ (i : ℕ) then
        if h2 : (i : ℕ) - (j : ℕ) ≤ m then H ⟨(i : ℕ) - (j : ℕ), Nat.lt_succ_of_le h2⟩ a b else 0
      else 0 := rfl

/-- The 2D tail-biting spatially-coupled matrix `H_2D-SC`. -/
def twoDimSCMatrixTB (m₁ m₂ L₁ L₂ : ℕ) (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix ι κ α) :
    Matrix (Fin L₁ × Fin L₂ × ι) (Fin L₁ × Fin L₂ × κ) α :=
  scMatrixTB m₁ L₁ (fun i ↦ scMatrixTB m₂ L₂ (H i))

@[simp]
theorem twoDimSCMatrixTB_apply (m₁ m₂ L₁ L₂ : ℕ)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix ι κ α)
    (i₁ j₁ : Fin L₁) (i₂ j₂ : Fin L₂) (a : ι) (b : κ) :
    twoDimSCMatrixTB m₁ m₂ L₁ L₂ H (i₁, i₂, a) (j₁, j₂, b) =
      if h1 : ((i₁ - j₁ : Fin L₁) : ℕ) ≤ m₁ then
        if h2 : ((i₂ - j₂ : Fin L₂) : ℕ) ≤ m₂ then
          H ⟨(i₁ - j₁ : Fin L₁), Nat.lt_succ_of_le h1⟩
            ⟨(i₂ - j₂ : Fin L₂), Nat.lt_succ_of_le h2⟩ a b
        else 0
      else 0 := by
  unfold twoDimSCMatrixTB; rw [scMatrixTB_apply]
  by_cases h1 : ((i₁ - j₁ : Fin L₁) : ℕ) ≤ m₁ <;> simp [h1]

/-- The 2D non-tail-biting spatially-coupled matrix. -/
def twoDimSCMatrixNTB (m₁ m₂ L₁ L₂ : ℕ) (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix ι κ α) :
    Matrix (Fin (L₁ + m₁) × Fin (L₂ + m₂) × ι) (Fin L₁ × Fin L₂ × κ) α :=
  scMatrixNTB m₁ L₁ (fun i ↦ scMatrixNTB m₂ L₂ (H i))

@[simp]
theorem twoDimSCMatrixNTB_apply (m₁ m₂ L₁ L₂ : ℕ)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix ι κ α)
    (i₁ : Fin (L₁ + m₁)) (j₁ : Fin L₁) (i₂ : Fin (L₂ + m₂)) (j₂ : Fin L₂) (a : ι) (b : κ) :
    twoDimSCMatrixNTB m₁ m₂ L₁ L₂ H (i₁, i₂, a) (j₁, j₂, b) =
      if (j₁ : ℕ) ≤ (i₁ : ℕ) then
        if h2 : (i₁ : ℕ) - (j₁ : ℕ) ≤ m₁ then
          if (j₂ : ℕ) ≤ (i₂ : ℕ) then
            if h4 : (i₂ : ℕ) - (j₂ : ℕ) ≤ m₂ then
              H ⟨(i₁ : ℕ) - (j₁ : ℕ), Nat.lt_succ_of_le h2⟩
                ⟨(i₂ : ℕ) - (j₂ : ℕ), Nat.lt_succ_of_le h4⟩ a b
            else 0
          else 0
        else 0
      else 0 := by
  unfold twoDimSCMatrixNTB; rw [scMatrixNTB_apply]
  by_cases h1 : (j₁ : ℕ) ≤ (i₁ : ℕ)
  · by_cases h2 : (i₁ : ℕ) - (j₁ : ℕ) ≤ m₁ <;> simp [h1, h2]
  · simp [h1]

end BlockSC

/-- Classical binary linear code given by the kernel of a 1D tail-biting SC matrix. -/
def scLinearCodeTB {ι κ : Type*} [Fintype κ] (m L : ℕ)
    (H : Fin (m + 1) → Matrix ι κ (ZMod 2)) : TauCeti.LinearCode (ZMod 2) (Fin L × κ) :=
  LinearMap.ker (Matrix.mulVecLin (scMatrixTB m L H))

@[simp]
theorem mem_scLinearCodeTB_iff {ι κ : Type*} [Fintype κ] (m L : ℕ)
    (H : Fin (m + 1) → Matrix ι κ (ZMod 2)) (v : Fin L × κ → ZMod 2) :
    v ∈ scLinearCodeTB m L H ↔ scMatrixTB m L H *ᵥ v = 0 := Iff.rfl

/-- Classical binary linear code given by the kernel of a 1D non-tail-biting SC matrix. -/
def scLinearCodeNTB {ι κ : Type*} [Fintype κ] (m L : ℕ)
    (H : Fin (m + 1) → Matrix ι κ (ZMod 2)) : TauCeti.LinearCode (ZMod 2) (Fin L × κ) :=
  LinearMap.ker (Matrix.mulVecLin (scMatrixNTB m L H))

@[simp]
theorem mem_scLinearCodeNTB_iff {ι κ : Type*} [Fintype κ] (m L : ℕ)
    (H : Fin (m + 1) → Matrix ι κ (ZMod 2)) (v : Fin L × κ → ZMod 2) :
    v ∈ scLinearCodeNTB m L H ↔ scMatrixNTB m L H *ᵥ v = 0 := Iff.rfl

/-- The `(i₁, i₂)`-th component protograph matrix of a 2D partitioning matrix `P`. -/
def componentProtograph2D {γ κ m₁ m₂ : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2))
    (P : Matrix (Fin γ) (Fin κ) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (i₁ : Fin (m₁ + 1)) (i₂ : Fin (m₂ + 1)) : Matrix (Fin γ) (Fin κ) (ZMod 2) :=
  Matrix.of fun s t ↦ if P s t = (i₁, i₂) then B s t else 0

@[simp]
theorem componentProtograph2D_apply {γ κ m₁ m₂ : ℕ}
    (B : Matrix (Fin γ) (Fin κ) (ZMod 2))
    (P : Matrix (Fin γ) (Fin κ) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (i₁ : Fin (m₁ + 1)) (i₂ : Fin (m₂ + 1)) (s : Fin γ) (t : Fin κ) :
    componentProtograph2D B P i₁ i₂ s t = if P s t = (i₁, i₂) then B s t else 0 := rfl

/-! #### Worked 1D and 2D SC examples -/

/-- Base matrix `B` for the `z = 3, γ = 2, κ = 3, m = 1, L = 4` classical QC-SC example. -/
def example1Base : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 1], ![1, 1, 1]]

/-- Partitioning matrix `P` for the `z = 3, γ = 2, κ = 3, m = 1, L = 4` classical QC-SC example. -/
def example1Partition : Matrix (Fin 2) (Fin 3) (Fin 2) := Matrix.of ![![0, 1, 0], ![1, 0, 1]]

/-- Lifting matrix `L` for the `z = 3, γ = 2, κ = 3, m = 1, L = 4` classical QC-SC example. -/
def example1Lifting : Matrix (Fin 2) (Fin 3) (Fin 3) := Matrix.of ![![1, 0, 2], ![0, 2, 1]]

theorem example1_componentProtograph_zero :
    componentProtograph example1Base example1Partition 0 =
      Matrix.of ![![1, 0, 1], ![0, 1, 0]] := by decide

theorem example1_componentProtograph_one :
    componentProtograph example1Base example1Partition 1 =
      Matrix.of ![![0, 1, 0], ![1, 0, 1]] := by decide

theorem example1_lifted_zero :
    let H0 := liftedComponentMatrix example1Base example1Partition example1Lifting 0
    (∀ a b : Fin 3, H0 (0, a) (0, b) = circulantShift 3 a b) ∧
    (∀ a b : Fin 3, H0 (0, a) (1, b) = 0) ∧
    (∀ a b : Fin 3, H0 (0, a) (2, b) = (circulantShift 3 ^ 2) a b) ∧
    (∀ a b : Fin 3, H0 (1, a) (0, b) = 0) ∧
    (∀ a b : Fin 3, H0 (1, a) (1, b) = (circulantShift 3 ^ 2) a b) ∧
    (∀ a b : Fin 3, H0 (1, a) (2, b) = 0) := by
  simp only [liftedComponentMatrix_apply, circulantShift_pow_apply, circulantShift_apply,
    componentProtograph_apply, example1Base, example1Partition, example1Lifting]
  decide

theorem example1_lifted_one :
    let H1 := liftedComponentMatrix example1Base example1Partition example1Lifting 1
    (∀ a b : Fin 3, H1 (0, a) (0, b) = 0) ∧
    (∀ a b : Fin 3, H1 (0, a) (1, b) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a b) ∧
    (∀ a b : Fin 3, H1 (0, a) (2, b) = 0) ∧
    (∀ a b : Fin 3, H1 (1, a) (0, b) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a b) ∧
    (∀ a b : Fin 3, H1 (1, a) (1, b) = 0) ∧
    (∀ a b : Fin 3, H1 (1, a) (2, b) = circulantShift 3 a b) := by
  simp only [liftedComponentMatrix_apply, circulantShift_pow_apply, circulantShift_apply,
    componentProtograph_apply, Matrix.one_apply, example1Base, example1Partition, example1Lifting]
  decide

theorem example1_scMatrixTB_blocks (i j : Fin 4) (p : Fin 2 × Fin 3) (q : Fin 3 × Fin 3) :
    let H := liftedComponentMatrix example1Base example1Partition example1Lifting
    scMatrixTB 1 4 H (i, p) (j, q) =
      if i = j then H 0 p q else if i - j = 1 then H 1 p q else 0 := by
  intro H; rw [scMatrixTB_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : i - j = 1
    · simp [h0, h1]
    · have hval0 : ((i - j : Fin 4) : ℕ) ≠ 0 := fun h ↦ h0 (sub_eq_zero.mp (Fin.ext h))
      have hval1 : ((i - j : Fin 4) : ℕ) ≠ 1 := fun h ↦ h1 (Fin.ext h)
      have hgt : ¬((i - j : Fin 4) : ℕ) ≤ 1 := by omega
      simp [h0, h1, hgt]

theorem example2_twoDimSCMatrixTB {α ι κ : Type*} [Zero α] (L₁ L₂ : ℕ)
    (A B C D : Matrix ι κ α) (i₁ j₁ : Fin L₁) (i₂ j₂ : Fin L₂) (a : ι) (b : κ) :
    twoDimSCMatrixTB 1 1 L₁ L₂ ![![A, B], ![C, D]] (i₁, i₂, a) (j₁, j₂, b) =
      if ((i₁ - j₁ : Fin L₁) : ℕ) = 0 then
        if ((i₂ - j₂ : Fin L₂) : ℕ) = 0 then A a b
        else if ((i₂ - j₂ : Fin L₂) : ℕ) = 1 then B a b else 0
      else if ((i₁ - j₁ : Fin L₁) : ℕ) = 1 then
        if ((i₂ - j₂ : Fin L₂) : ℕ) = 0 then C a b
        else if ((i₂ - j₂ : Fin L₂) : ℕ) = 1 then D a b else 0
      else 0 := by
  rw [twoDimSCMatrixTB_apply]
  generalize ((i₁ - j₁ : Fin L₁) : ℕ) = d₁
  generalize ((i₂ - j₂ : Fin L₂) : ℕ) = d₂
  rcases d₁ with _ | _ | d₁ <;> rcases d₂ with _ | _ | d₂ <;> simp

end SCMatrices

/-! ### 3. Tanner graphs, cycle candidates, and alternating sum conditions -/

section TannerCycles

/-- The bipartite Tanner graph of a binary parity-check matrix `H`. -/
def tannerGraph {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) : SimpleGraph (ι ⊕ κ) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => H i j = 1
    | Sum.inr j, Sum.inl i => H i j = 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp] theorem tannerGraph_adj_inl_inr {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) (i : ι) (j : κ) :
    (tannerGraph H).Adj (Sum.inl i) (Sum.inr j) ↔ H i j = 1 := Iff.rfl

@[simp] theorem tannerGraph_adj_inr_inl {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) (j : κ) (i : ι) :
    (tannerGraph H).Adj (Sum.inr j) (Sum.inl i) ↔ H i j = 1 := Iff.rfl

@[simp] theorem tannerGraph_adj_inl_inl {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) (i₁ i₂ : ι) :
    ¬(tannerGraph H).Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp] theorem tannerGraph_adj_inr_inr {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) (j₁ j₂ : κ) :
    ¬(tannerGraph H).Adj (Sum.inr j₁) (Sum.inr j₂) := id

private theorem isCycle_of_length_ge_three_of_support_tail_nodup
    {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    rename_i v; rw [SimpleGraph.Walk.cons_isCycle_iff]
    have hq_support : q.support.Nodup := by simpa using hnodup
    refine ⟨SimpleGraph.Walk.IsPath.mk' hq_support, ?_⟩
    cases q with
    | nil => simp at hlen
    | cons h₁ q₁ =>
      rename_i w; intro hmem
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h.ne rfl
        · have hnil : q₁.Nil := SimpleGraph.Walk.isPath_iff_nil.mp
            (SimpleGraph.Walk.IsPath.mk' (List.nodup_cons.mp hq_support).2)
          cases hnil; simp at hlen
      · exact (List.nodup_cons.mp hq_support).1
          (SimpleGraph.Walk.mem_support_of_mem_edges hmem₁ (Sym2.mem_mk_right u v))

/-- Walk of length `2 * k` in `tannerGraph H` alternating between variable nodes `u` and check
nodes `v`. -/
def tannerWalk {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) :
    ∀ (k : ℕ) (u : Fin (k + 1) → κ) (v : Fin k → ι),
      (∀ i : Fin k, H (v i) (u i.castSucc) = 1) → (∀ i : Fin k, H (v i) (u i.succ) = 1) →
      (tannerGraph H).Walk (Sum.inr (u 0)) (Sum.inr (u (Fin.last k)))
  | 0, _, _, _, _ => SimpleGraph.Walk.nil
  | k + 1, u, v, hl, hr =>
    SimpleGraph.Walk.cons ((tannerGraph_adj_inr_inl H (u 0) (v 0)).mpr (hl 0))
      (SimpleGraph.Walk.cons ((tannerGraph_adj_inl_inr H (v 0) (u (Fin.succ 0))).mpr (hr 0))
        (tannerWalk H k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
          (fun i ↦ hl i.succ) (fun i ↦ hr i.succ)))

@[simp]
theorem tannerWalk_length {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) (k : ℕ)
    (u : Fin (k + 1) → κ) (v : Fin k → ι)
    (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1) (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1) :
    (tannerWalk H k u v hl hr).length = 2 * k := by
  induction k with
  | zero => simp [tannerWalk]
  | succ k ih => simp only [tannerWalk, SimpleGraph.Walk.length_cons, ih]; omega

private theorem walk_support_eq_cons_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support = u :: p.support.tail := by cases p <;> rfl

theorem tannerWalk_support_tail {ι κ : Type*} (H : Matrix ι κ (ZMod 2)) (k : ℕ)
    (u : Fin (k + 1) → κ) (v : Fin k → ι)
    (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1) (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1) :
    (tannerWalk H k u v hl hr).support.tail =
      (List.finRange k).flatMap fun i ↦ [Sum.inl (v i), Sum.inr (u i.succ)] := by
  induction k with
  | zero => simp [tannerWalk]
  | succ k ih =>
    simp only [tannerWalk, SimpleGraph.Walk.support_cons, List.tail_cons, List.finRange_succ,
      List.flatMap_cons, List.flatMap_map, List.cons_append, List.nil_append]
    rw [walk_support_eq_cons_tail, ih]

private theorem flatMap_pair_nodup {ι κ : Type*} :
    ∀ (k : ℕ) (v : Fin k → ι) (w : Fin k → κ), Function.Injective v → Function.Injective w →
      ((List.finRange k).flatMap fun i ↦ [Sum.inl (v i), Sum.inr (w i)]).Nodup
  | 0, _, _, _, _ => by simp
  | k + 1, v, w, hv, hw => by
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, List.mem_finRange,
      List.not_mem_nil, or_false, true_and, reduceCtorEq, false_or, Sum.inl.injEq, Sum.inr.injEq]
    refine ⟨?_, ?_, flatMap_pair_nodup k (v ∘ Fin.succ) (w ∘ Fin.succ)
      (hv.comp (Fin.succ_injective k)) (hw.comp (Fin.succ_injective k))⟩
    · rintro ⟨i, h⟩; exact Fin.succ_ne_zero i (hv h.symm)
    · rintro ⟨i, h⟩; exact Fin.succ_ne_zero i (hw h.symm)

private theorem injective_succ_of_injective_castSucc {κ : Type*} {k : ℕ} (hk : 0 < k)
    (u : Fin (k + 1) → κ) (hclose : u (Fin.last k) = u 0)
    (hu : Function.Injective (fun i : Fin k ↦ u i.castSucc)) :
    Function.Injective (fun i : Fin k ↦ u i.succ) := by
  intro i j hij; have hi_lt := i.isLt; have hj_lt := j.isLt
  by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
  · exact Fin.ext (by simpa using congrArg Fin.val (hu (a₁ := ⟨i.val + 1, hi⟩)
      (a₂ := ⟨j.val + 1, hj⟩) hij))
  · have hjlast : j.succ = Fin.last k := Fin.ext (by simp; omega)
    have h0 : u (⟨i.val + 1, hi⟩ : Fin k).castSucc = u (⟨0, hk⟩ : Fin k).castSucc := by
      calc u (⟨i.val + 1, hi⟩ : Fin k).castSucc = u i.succ := rfl
        _ = u j.succ := hij
        _ = u (Fin.last k) := by rw [hjlast]
        _ = u 0 := hclose
    have hval := congrArg Fin.val (hu h0); simp at hval
  · have hilast : i.succ = Fin.last k := Fin.ext (by simp; omega)
    have h0 : u (⟨0, hk⟩ : Fin k).castSucc = u (⟨j.val + 1, hj⟩ : Fin k).castSucc := by
      calc u (⟨0, hk⟩ : Fin k).castSucc = u 0 := rfl
        _ = u (Fin.last k) := hclose.symm
        _ = u i.succ := by rw [hilast]
        _ = u j.succ := hij
    have hval := congrArg Fin.val (hu h0); simp at hval
  · exact Fin.ext (by omega)

/-- A closed `tannerWalk` of length `2 * k` (`k ≥ 2`) with pairwise distinct visited check and
variable nodes is a genuine cycle in `tannerGraph H`. -/
theorem tannerClosedWalk_isCycle {ι κ : Type*} (H : Matrix ι κ (ZMod 2))
    {w₀ : ι ⊕ κ} (k : ℕ) (hk : 2 ≤ k) (u : Fin (k + 1) → κ) (v : Fin k → ι)
    (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1) (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1)
    (h0 : Sum.inr (u 0) = w₀) (hlast : Sum.inr (u (Fin.last k)) = w₀)
    (hv : Function.Injective v) (hu : Function.Injective (fun i : Fin k ↦ u i.castSucc)) :
    ((tannerWalk H k u v hl hr).copy h0 hlast).IsCycle := by
  subst h0
  apply isCycle_of_length_ge_three_of_support_tail_nodup
  · rw [SimpleGraph.Walk.length_copy, tannerWalk_length]; omega
  · rw [SimpleGraph.Walk.support_copy, tannerWalk_support_tail]
    exact flatMap_pair_nodup k v (fun i ↦ u i.succ) hv
      (injective_succ_of_injective_castSucc (by omega) u (Sum.inr.inj hlast) hu)

/-- A cycle-`2g` candidate `(j₁, i₁, j₂, i₂, ..., j_g, i_g)` in a binary base matrix `B`. -/
structure CycleCandidate {r n : ℕ} (B : Matrix (Fin r) (Fin n) (ZMod 2)) (g : ℕ) where
  /-- Half-length bound `g ≥ 2`. -/
  hg : 2 ≤ g
  /-- Sequence of column indices `j₁, ..., j_g`. -/
  cols : Fin g → Fin n
  /-- Sequence of row indices `i₁, ..., i_g`. -/
  rows : Fin g → Fin r
  /-- Consecutive columns along the candidate are distinct. -/
  cols_ne_next : ∀ k : Fin g, cols k ≠ cols ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩
  /-- Consecutive rows along the candidate are distinct. -/
  rows_ne_next : ∀ k : Fin g, rows k ≠ rows ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩
  /-- Left base-matrix edges `(i_k, j_k)`. -/
  edge_left : ∀ k : Fin g, B (rows k) (cols k) = 1
  /-- Right base-matrix edges `(i_k, j_{k+1})`. -/
  edge_right : ∀ k : Fin g, B (rows k) (cols ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩) = 1

namespace CycleCandidate
variable {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}

/-- Cyclic successor index `k + 1 (mod g)`. -/
def nextIdx (C : CycleCandidate B g) (k : Fin g) : Fin g :=
  ⟨(k.val + 1) % g, Nat.mod_lt _ (by have := C.hg; omega)⟩

theorem edge_right_next (C : CycleCandidate B g) (k : Fin g) :
    B (C.rows k) (C.cols (C.nextIdx k)) = 1 := C.edge_right k

/-- A cycle candidate is base-simple when its column and row indices are pairwise distinct. -/
def IsBaseSimple (C : CycleCandidate B g) : Prop :=
  Function.Injective C.cols ∧ Function.Injective C.rows

/-- The `k`-th horizontal block displacement `(P)_{i_k, j_k} - (P)_{i_k, j_{k+1}}` in `ℤ`. -/
def stepDisp {m : ℕ} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (k : Fin g) : ℤ :=
  ((P (C.rows k) (C.cols k) : ℕ) : ℤ) - ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ)

/-- Integer alternating sum `∑_{k=0}^{g-1} ((P)_{i_k, j_k} - (P)_{i_k, j_{k+1}})`. -/
def altSumInt {m : ℕ} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) : ℤ :=
  ∑ k : Fin g,
    (((P (C.rows k) (C.cols k) : ℕ) : ℤ) - ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ))

/-- Alternating sum reduced modulo the coupling length `L` for 1D tail-biting SC codes. -/
def altSumMod {m : ℕ} (L : ℕ) (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) : ZMod L := (C.altSumInt P : ZMod L)

/-- Pair of alternating sums reduced modulo `(L₁, L₂)` for 2D tail-biting SC codes. -/
def altSum2DMod {m₁ m₂ : ℕ} (L₁ L₂ : ℕ) (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ZMod L₁ × ZMod L₂ :=
  (C.altSumMod L₁ (P.map Prod.fst), C.altSumMod L₂ (P.map Prod.snd))

/-- Partial integer displacement accumulated after the first `t` steps. -/
def partialDisp {m : ℕ} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (t : Fin (g + 1)) : ℤ :=
  ∑ k : Fin t.val, C.stepDisp P ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ t.isLt)⟩

@[simp] theorem partialDisp_zero {m : ℕ} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) : C.partialDisp P 0 = 0 := by
  unfold partialDisp; exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k

@[simp] theorem partialDisp_last {m : ℕ} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) : C.partialDisp P (Fin.last g) = C.altSumInt P := rfl

theorem partialDisp_succ {m : ℕ} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (i : Fin g) :
    C.partialDisp P i.succ = C.partialDisp P i.castSucc + C.stepDisp P i := by
  simp only [partialDisp, Fin.val_succ, Fin.val_castSucc]; rw [Fin.sum_univ_castSucc]; rfl

/-- Column index `cols (t mod g)` at step `t` of a length-`2g` walk. -/
def colAt (C : CycleCandidate B g) (t : Fin (g + 1)) : Fin n :=
  C.cols ⟨t.val % g, Nat.mod_lt _ (by have := C.hg; omega)⟩

@[simp] theorem colAt_castSucc (C : CycleCandidate B g) (k : Fin g) :
    C.colAt k.castSucc = C.cols k := by
  simp only [colAt, Fin.val_castSucc, Nat.mod_eq_of_lt k.isLt, Fin.eta]

@[simp] theorem colAt_succ (C : CycleCandidate B g) (k : Fin g) :
    C.colAt k.succ = C.cols (C.nextIdx k) := rfl

@[simp] theorem colAt_zero (C : CycleCandidate B g) :
    C.colAt 0 = C.cols ⟨0, by have := C.hg; omega⟩ := by simp [colAt]

@[simp] theorem colAt_last (C : CycleCandidate B g) :
    C.colAt (Fin.last g) = C.cols ⟨0, by have := C.hg; omega⟩ := by simp [colAt]

section BlocksTB
variable {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
  (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (hmL : m < L) (c₀ : Fin L)

/-- Column block index at step `t` of the 1D TB lifted walk starting at block `c₀`. -/
def colBlockTB (t : Fin (g + 1)) : Fin L :=
  have : NeZero L := ⟨by omega⟩
  c₀ + ∑ k : Fin t.val,
    ((⟨(P (C.rows ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ t.isLt)⟩)
        (C.cols ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ t.isLt)⟩) : ℕ),
        by omega⟩ : Fin L) -
     (⟨(P (C.rows ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ t.isLt)⟩)
        (C.cols (C.nextIdx ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ t.isLt)⟩)) : ℕ),
        by omega⟩ : Fin L))

/-- Row block index at step `k` of the 1D TB lifted walk starting at block `c₀`. -/
def rowBlockTB (k : Fin g) : Fin L :=
  have : NeZero L := ⟨by omega⟩
  C.colBlockTB L P hmL c₀ k.castSucc + ⟨(P (C.rows k) (C.cols k) : ℕ), by omega⟩

@[simp] theorem colBlockTB_zero : C.colBlockTB L P hmL c₀ 0 = c₀ := by
  have : NeZero L := ⟨by omega⟩
  unfold colBlockTB
  exact add_eq_left.mpr (Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k)

theorem colBlockTB_succ (k : Fin g) :
    let _ : NeZero L := ⟨by omega⟩
    C.colBlockTB L P hmL c₀ k.succ = C.colBlockTB L P hmL c₀ k.castSucc +
      (⟨(P (C.rows k) (C.cols k) : ℕ), by omega⟩ -
       ⟨(P (C.rows k) (C.cols (C.nextIdx k)) : ℕ), by omega⟩) := by
  have : NeZero L := ⟨by omega⟩
  simp only [colBlockTB, Fin.val_succ, Fin.val_castSucc]; rw [Fin.sum_univ_castSucc, add_assoc]; rfl

theorem rowBlockTB_sub_colBlockTB_castSucc (k : Fin g) :
    C.rowBlockTB L P hmL c₀ k - C.colBlockTB L P hmL c₀ k.castSucc =
      ⟨(P (C.rows k) (C.cols k) : ℕ), by omega⟩ := by
  have : NeZero L := ⟨by omega⟩; simp [rowBlockTB]

theorem rowBlockTB_sub_colBlockTB_succ (k : Fin g) :
    C.rowBlockTB L P hmL c₀ k - C.colBlockTB L P hmL c₀ k.succ =
      ⟨(P (C.rows k) (C.cols (C.nextIdx k)) : ℕ), by omega⟩ := by
  have : NeZero L := ⟨by omega⟩; rw [rowBlockTB, colBlockTB_succ]; abel

end BlocksTB

section BlocksNTB
variable {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
  (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (c₀ : Fin L)
  (hbounds : ∀ t : Fin (g + 1),
    0 ≤ (c₀ : ℤ) + C.partialDisp P t ∧ (c₀ : ℤ) + C.partialDisp P t < L)

/-- Column block index at step `t` of the 1D NTB lifted walk starting at block `c₀`. -/
def colBlockNTB (t : Fin (g + 1)) : Fin L :=
  ⟨((c₀ : ℤ) + C.partialDisp P t).toNat, by have := hbounds t; omega⟩

/-- Row block index at step `k` of the 1D NTB lifted walk starting at block `c₀`. -/
def rowBlockNTB (k : Fin g) : Fin (L + m) :=
  ⟨(C.colBlockNTB L P c₀ hbounds k.castSucc : ℕ) + (P (C.rows k) (C.cols k) : ℕ), by
    have hc := (C.colBlockNTB L P c₀ hbounds k.castSucc).isLt
    have hp := (P (C.rows k) (C.cols k)).isLt; omega⟩

end BlocksNTB
end CycleCandidate

private theorem fin_val_natCast_zmod_add {L : ℕ} (x y : Fin L) :
    (((x + y : Fin L) : ℕ) : ZMod L) = ((x : ℕ) : ZMod L) + ((y : ℕ) : ZMod L) := by
  rw [Fin.val_add, ← Nat.cast_add, ZMod.natCast_mod]

private theorem fin_val_natCast_zmod_sub {L : ℕ} [NeZero L] (x y : Fin L) :
    (((x - y : Fin L) : ℕ) : ZMod L) = ((x : ℕ) : ZMod L) - ((y : ℕ) : ZMod L) := by
  have h := fin_val_natCast_zmod_add (x - y) y
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private theorem fin_val_natCast_zmod_sum {ι : Type*} {L : ℕ} [NeZero L]
    (s : Finset ι) (f : ι → Fin L) :
    (((∑ i ∈ s, f i : Fin L) : ℕ) : ZMod L) = ∑ i ∈ s, ((f i : ℕ) : ZMod L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fin_val_natCast_zmod_add, ih, Finset.sum_insert ha]

private theorem fin_eq_zero_iff_zmod {L : ℕ} [NeZero L] (x : Fin L) :
    x = 0 ↔ ((x : ℕ) : ZMod L) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨by rintro rfl; simp, fun h ↦ Fin.ext (Nat.eq_zero_of_dvd_of_lt h x.isLt)⟩

/-! #### 1D TB, 1D NTB, and 2D TB alternating sum theorems -/

section AlternatingSumTheorems
variable {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}

/-- Uniqueness of the lifted block sequence in the 1D TB protograph for `m < L`. -/
theorem colBlockTB_unique {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (hmL : m < L)
    (c : Fin (g + 1) → Fin L) (rblk : Fin g → Fin L)
    (hl : ∀ k : Fin g, scMatrixTB m L (componentProtograph B P)
      (rblk k, C.rows k) (c k.castSucc, C.cols k) = 1)
    (hr : ∀ k : Fin g, scMatrixTB m L (componentProtograph B P)
      (rblk k, C.rows k) (c k.succ, C.cols (C.nextIdx k)) = 1) :
    ∀ t : Fin (g + 1), c t = C.colBlockTB L P hmL (c 0) t := by
  have : NeZero L := ⟨by omega⟩; intro t
  induction t using Fin.induction with
  | zero => simp
  | succ k ih =>
    have h1 := hl k; have h2 := hr k
    simp only [scMatrixTB_apply, componentProtograph_apply] at h1 h2
    split_ifs at h1 with hm1 hp1
    · split_ifs at h2 with hm2 hp2
      · have hrc1 : rblk k - c k.castSucc = ⟨(P (C.rows k) (C.cols k) : ℕ), by omega⟩ :=
          Fin.ext (congrArg Fin.val hp1).symm
        have hrc2 : rblk k - c k.succ =
            ⟨(P (C.rows k) (C.cols (C.nextIdx k)) : ℕ), by omega⟩ :=
          Fin.ext (congrArg Fin.val hp2).symm
        rw [CycleCandidate.colBlockTB_succ, ← ih, ← hrc1, ← hrc2]; abel
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)

section TB
variable {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
  (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (hmL : m < L) (c₀ : Fin L)

/-- **Alternating sum condition (1D TB)**: for `m < L`, the lifted walk in the 1D TB protograph
starting at `(c₀, C.cols 0)` ends at `(c₀, C.cols 0)` iff `C.altSumMod L P = 0`. -/
theorem alternating_sum_condition_TB :
    C.colBlockTB L P hmL c₀ (Fin.last g) = c₀ ↔ C.altSumMod L P = 0 := by
  have : NeZero L := ⟨by omega⟩
  rw [CycleCandidate.colBlockTB, add_eq_left, fin_eq_zero_iff_zmod, fin_val_natCast_zmod_sum]
  have hcast :
      (∑ k : Fin g,
        (((((⟨(P (C.rows k) (C.cols k) : ℕ), by omega⟩ : Fin L) -
          (⟨(P (C.rows k) (C.cols (C.nextIdx k)) : ℕ), by omega⟩ : Fin L) : Fin L) : ℕ)) :
          ZMod L)) = C.altSumMod L P := by
    simp only [CycleCandidate.altSumMod, CycleCandidate.altSumInt,
      Int.cast_sum, Int.cast_sub, Int.cast_natCast]
    exact Finset.sum_congr rfl fun k _ ↦ fin_val_natCast_zmod_sub _ _
  exact hcast ▸ Iff.rfl

theorem edge_left_TB (k : Fin g) :
    scMatrixTB m L (componentProtograph B P) (C.rowBlockTB L P hmL c₀ k, C.rows k)
      (C.colBlockTB L P hmL c₀ k.castSucc, C.colAt k.castSucc) = 1 := by
  rw [CycleCandidate.colAt_castSucc, scMatrixTB_apply, C.rowBlockTB_sub_colBlockTB_castSucc]
  have hle : (P (C.rows k) (C.cols k) : ℕ) ≤ m := Nat.le_of_lt_succ (P _ _).isLt
  simp [hle, C.edge_left k]

theorem edge_right_TB (k : Fin g) :
    scMatrixTB m L (componentProtograph B P) (C.rowBlockTB L P hmL c₀ k, C.rows k)
      (C.colBlockTB L P hmL c₀ k.succ, C.colAt k.succ) = 1 := by
  rw [CycleCandidate.colAt_succ, scMatrixTB_apply, C.rowBlockTB_sub_colBlockTB_succ]
  have hle : (P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) ≤ m := Nat.le_of_lt_succ (P _ _).isLt
  simp [hle, C.edge_right_next k]

/-- The lifted walk of length `2 * g` in the 1D tail-biting protograph Tanner graph. -/
def liftedWalkTB :
    (tannerGraph (scMatrixTB m L (componentProtograph B P))).Walk
      (Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (C.colBlockTB L P hmL c₀ (Fin.last g), C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (tannerWalk (scMatrixTB m L (componentProtograph B P)) g
    (fun t ↦ (C.colBlockTB L P hmL c₀ t, C.colAt t))
    (fun k ↦ (C.rowBlockTB L P hmL c₀ k, C.rows k))
    (edge_left_TB C L P hmL c₀) (edge_right_TB C L P hmL c₀)).copy (by simp) (by simp)

@[simp] theorem liftedWalkTB_length : (liftedWalkTB C L P hmL c₀).length = 2 * g := by
  simp [liftedWalkTB]

/-- The closed lifted walk in the 1D TB protograph when `C.altSumMod L P = 0`. -/
def liftedClosedWalkTB (hsum : C.altSumMod L P = 0) :
    (tannerGraph (scMatrixTB m L (componentProtograph B P))).Walk
      (Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (liftedWalkTB C L P hmL c₀).copy rfl
    (congrArg (fun x ↦ Sum.inr (x, C.cols ⟨0, by have := C.hg; omega⟩))
      ((alternating_sum_condition_TB C L P hmL c₀).mpr hsum))

@[simp] theorem liftedClosedWalkTB_length (hsum : C.altSumMod L P = 0) :
    (liftedClosedWalkTB C L P hmL c₀ hsum).length = 2 * g := by simp [liftedClosedWalkTB]

/-- The closed 1D TB lifted walk is a genuine cycle whenever lifted row and column vertices are
pairwise distinct. -/
theorem liftedClosedWalkTB_isCycle (hsum : C.altSumMod L P = 0)
    (hr_inj : Function.Injective fun k : Fin g ↦ (C.rowBlockTB L P hmL c₀ k, C.rows k))
    (hc_inj : Function.Injective fun k : Fin g ↦ (C.colBlockTB L P hmL c₀ k.castSucc, C.cols k)) :
    (liftedClosedWalkTB C L P hmL c₀ hsum).IsCycle := by
  unfold liftedClosedWalkTB liftedWalkTB; rw [SimpleGraph.Walk.copy_copy]
  exact tannerClosedWalk_isCycle (scMatrixTB m L (componentProtograph B P)) g C.hg
    (fun t ↦ (C.colBlockTB L P hmL c₀ t, C.colAt t))
    (fun k ↦ (C.rowBlockTB L P hmL c₀ k, C.rows k))
    (edge_left_TB C L P hmL c₀) (edge_right_TB C L P hmL c₀) _ _ hr_inj
    (fun _ _ hij ↦ hc_inj (by simpa [CycleCandidate.colAt_castSucc] using hij))

/-- A base-simple cycle candidate with `C.altSumMod L P = 0` lifts to a genuine cycle of length
`2 * g` in the 1D TB protograph Tanner graph. -/
theorem liftedWalkTB_isCycle_of_baseSimple (hsimple : C.IsBaseSimple) (hsum : C.altSumMod L P = 0) :
    (liftedClosedWalkTB C L P hmL c₀ hsum).IsCycle ∧
      (liftedClosedWalkTB C L P hmL c₀ hsum).length = 2 * g :=
  ⟨liftedClosedWalkTB_isCycle C L P hmL c₀ hsum
      (fun _ _ hij ↦ hsimple.2 (congrArg Prod.snd hij))
      (fun _ _ hij ↦ hsimple.1 (congrArg Prod.snd hij)),
    liftedClosedWalkTB_length C L P hmL c₀ hsum⟩

end TB

section NTB
variable {m : ℕ} (C : CycleCandidate B g) (L : ℕ)
  (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) (c₀ : Fin L)
  (hbounds : ∀ t : Fin (g + 1),
    0 ≤ (c₀ : ℤ) + C.partialDisp P t ∧ (c₀ : ℤ) + C.partialDisp P t < L)

/-- **Alternating sum condition (1D NTB)**: when partial column-block excursions stay in
`[0, L - 1]`, the lifted NTB walk closes iff `C.altSumInt P = 0`. -/
theorem alternating_sum_condition_NTB :
    C.colBlockNTB L P c₀ hbounds (Fin.last g) = c₀ ↔ C.altSumInt P = 0 := by
  have hlast := hbounds (Fin.last g); rw [CycleCandidate.partialDisp_last] at hlast
  simp only [CycleCandidate.colBlockNTB, Fin.ext_iff, CycleCandidate.partialDisp_last]; omega

theorem edge_left_NTB (k : Fin g) :
    scMatrixNTB m L (componentProtograph B P) (C.rowBlockNTB L P c₀ hbounds k, C.rows k)
      (C.colBlockNTB L P c₀ hbounds k.castSucc, C.colAt k.castSucc) = 1 := by
  rw [CycleCandidate.colAt_castSucc, scMatrixNTB_apply]
  have hp : (P (C.rows k) (C.cols k) : ℕ) ≤ m := Nat.le_of_lt_succ (P _ _).isLt
  have h1 : (C.colBlockNTB L P c₀ hbounds k.castSucc : ℕ) ≤
      (C.rowBlockNTB L P c₀ hbounds k : ℕ) := by simp [CycleCandidate.rowBlockNTB]
  have hsub : (C.rowBlockNTB L P c₀ hbounds k : ℕ) -
      (C.colBlockNTB L P c₀ hbounds k.castSucc : ℕ) = (P (C.rows k) (C.cols k) : ℕ) := by
    simp [CycleCandidate.rowBlockNTB]
  simp [h1, hsub, hp, C.edge_left k]

theorem edge_right_NTB (k : Fin g) :
    scMatrixNTB m L (componentProtograph B P) (C.rowBlockNTB L P c₀ hbounds k, C.rows k)
      (C.colBlockNTB L P c₀ hbounds k.succ, C.colAt k.succ) = 1 := by
  rw [CycleCandidate.colAt_succ, scMatrixNTB_apply]
  have hp : (P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) ≤ m := Nat.le_of_lt_succ (P _ _).isLt
  have hb1 := hbounds k.castSucc; have hb2 := hbounds k.succ
  have hstep := C.partialDisp_succ P k
  have heq : (C.colBlockNTB L P c₀ hbounds k.succ : ℕ) +
      (P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) = (C.rowBlockNTB L P c₀ hbounds k : ℕ) := by
    simp only [CycleCandidate.colBlockNTB, CycleCandidate.rowBlockNTB,
      CycleCandidate.stepDisp] at hstep ⊢; omega
  have h1 : (C.colBlockNTB L P c₀ hbounds k.succ : ℕ) ≤
      (C.rowBlockNTB L P c₀ hbounds k : ℕ) := by omega
  have hsub : (C.rowBlockNTB L P c₀ hbounds k : ℕ) -
      (C.colBlockNTB L P c₀ hbounds k.succ : ℕ) =
      (P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) := by omega
  simp [h1, hsub, hp, C.edge_right_next k]

/-- The lifted walk of length `2 * g` in the 1D NTB protograph Tanner graph. -/
def liftedWalkNTB :
    (tannerGraph (scMatrixNTB m L (componentProtograph B P))).Walk
      (Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (C.colBlockNTB L P c₀ hbounds (Fin.last g), C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (tannerWalk (scMatrixNTB m L (componentProtograph B P)) g
    (fun t ↦ (C.colBlockNTB L P c₀ hbounds t, C.colAt t))
    (fun k ↦ (C.rowBlockNTB L P c₀ hbounds k, C.rows k))
    (edge_left_NTB C L P c₀ hbounds) (edge_right_NTB C L P c₀ hbounds)).copy
    (by simp [CycleCandidate.colBlockNTB]) (by simp)

/-- The closed lifted walk in the 1D NTB protograph when `C.altSumInt P = 0`. -/
def liftedClosedWalkNTB (hsum : C.altSumInt P = 0) :
    (tannerGraph (scMatrixNTB m L (componentProtograph B P))).Walk
      (Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (c₀, C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (liftedWalkNTB C L P c₀ hbounds).copy rfl
    (congrArg (fun x ↦ Sum.inr (x, C.cols ⟨0, by have := C.hg; omega⟩))
      ((alternating_sum_condition_NTB C L P c₀ hbounds).mpr hsum))

/-- A base-simple cycle candidate with `C.altSumInt P = 0` lifts to a genuine cycle of length
`2 * g` in the 1D NTB protograph Tanner graph. -/
theorem liftedWalkNTB_isCycle_of_baseSimple (hsimple : C.IsBaseSimple) (hsum : C.altSumInt P = 0) :
    (liftedClosedWalkNTB C L P c₀ hbounds hsum).IsCycle ∧
      (liftedClosedWalkNTB C L P c₀ hbounds hsum).length = 2 * g := by
  refine ⟨?_, by simp [liftedClosedWalkNTB, liftedWalkNTB]⟩
  unfold liftedClosedWalkNTB liftedWalkNTB; rw [SimpleGraph.Walk.copy_copy]
  exact tannerClosedWalk_isCycle (scMatrixNTB m L (componentProtograph B P)) g C.hg
    (fun t ↦ (C.colBlockNTB L P c₀ hbounds t, C.colAt t))
    (fun k ↦ (C.rowBlockNTB L P c₀ hbounds k, C.rows k))
    (edge_left_NTB C L P c₀ hbounds) (edge_right_NTB C L P c₀ hbounds) _ _
    (fun _ _ hij ↦ hsimple.2 (congrArg Prod.snd hij))
    (fun _ _ hij ↦ hsimple.1 (by simpa [CycleCandidate.colAt_castSucc] using congrArg Prod.snd hij))

end NTB

section TwoDimTB
variable {m₁ m₂ : ℕ} (C : CycleCandidate B g) (L₁ L₂ : ℕ)
  (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
  (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂) (c₀₁ : Fin L₁) (c₀₂ : Fin L₂)

/-- **Alternating sum condition (2D TB)**: for `m₁ < L₁` and `m₂ < L₂`, the lifted walk in the
2D TB protograph closes iff `C.altSum2DMod L₁ L₂ P = (0, 0)`. -/
theorem alternating_sum_condition_2D_TB :
    (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ (Fin.last g),
     C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ (Fin.last g)) = (c₀₁, c₀₂) ↔
      C.altSum2DMod L₁ L₂ P = (0, 0) := by
  simp only [Prod.mk.injEq, CycleCandidate.altSum2DMod,
    alternating_sum_condition_TB C L₁ (P.map Prod.fst) hm₁ c₀₁,
    alternating_sum_condition_TB C L₂ (P.map Prod.snd) hm₂ c₀₂]

theorem edge_left_2DTB (k : Fin g) :
    twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P)
      (C.rowBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ k,
       C.rowBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ k, C.rows k)
      (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ k.castSucc,
       C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ k.castSucc, C.colAt k.castSucc) = 1 := by
  rw [CycleCandidate.colAt_castSucc, twoDimSCMatrixTB_apply,
    C.rowBlockTB_sub_colBlockTB_castSucc L₁ (P.map Prod.fst) hm₁ c₀₁ k,
    C.rowBlockTB_sub_colBlockTB_castSucc L₂ (P.map Prod.snd) hm₂ c₀₂ k]
  have h1 : ((P (C.rows k) (C.cols k)).1 : ℕ) ≤ m₁ := Nat.le_of_lt_succ (P _ _).1.isLt
  have h2 : ((P (C.rows k) (C.cols k)).2 : ℕ) ≤ m₂ := Nat.le_of_lt_succ (P _ _).2.isLt
  simp [h1, h2, C.edge_left k]

theorem edge_right_2DTB (k : Fin g) :
    twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P)
      (C.rowBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ k,
       C.rowBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ k, C.rows k)
      (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ k.succ,
       C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ k.succ, C.colAt k.succ) = 1 := by
  rw [CycleCandidate.colAt_succ, twoDimSCMatrixTB_apply,
    C.rowBlockTB_sub_colBlockTB_succ L₁ (P.map Prod.fst) hm₁ c₀₁ k,
    C.rowBlockTB_sub_colBlockTB_succ L₂ (P.map Prod.snd) hm₂ c₀₂ k]
  have h1 : ((P (C.rows k) (C.cols (C.nextIdx k))).1 : ℕ) ≤ m₁ := Nat.le_of_lt_succ (P _ _).1.isLt
  have h2 : ((P (C.rows k) (C.cols (C.nextIdx k))).2 : ℕ) ≤ m₂ := Nat.le_of_lt_succ (P _ _).2.isLt
  simp [h1, h2, C.edge_right_next k]

/-- The lifted walk of length `2 * g` in the 2D TB protograph Tanner graph. -/
def liftedWalk2DTB :
    (tannerGraph (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P))).Walk
      (Sum.inr (c₀₁, c₀₂, C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ (Fin.last g),
        C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ (Fin.last g),
        C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (tannerWalk (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P)) g
    (fun t ↦ (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ t,
              C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ t, C.colAt t))
    (fun k ↦ (C.rowBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ k,
              C.rowBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ k, C.rows k))
    (edge_left_2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂)
    (edge_right_2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂)).copy (by simp) (by simp)

/-- The closed lifted walk in the 2D TB protograph when `C.altSum2DMod L₁ L₂ P = (0, 0)`. -/
def liftedClosedWalk2DTB (hsum : C.altSum2DMod L₁ L₂ P = (0, 0)) :
    (tannerGraph (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P))).Walk
      (Sum.inr (c₀₁, c₀₂, C.cols ⟨0, by have := C.hg; omega⟩))
      (Sum.inr (c₀₁, c₀₂, C.cols ⟨0, by have := C.hg; omega⟩)) :=
  (liftedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂).copy rfl
    (by
      rcases Prod.mk.inj ((alternating_sum_condition_2D_TB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂).mpr hsum)
        with ⟨h1, h2⟩
      rw [h1, h2])

/-- A base-simple cycle candidate with `C.altSum2DMod L₁ L₂ P = (0, 0)` lifts to a genuine cycle of
length `2 * g` for each of the `L₁ * L₂` starting blocks `(c₀₁, c₀₂)`. -/
theorem liftedWalk2DTB_isCycle_of_baseSimple (hsimple : C.IsBaseSimple)
    (hsum : C.altSum2DMod L₁ L₂ P = (0, 0)) :
    (liftedClosedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂ hsum).IsCycle ∧
      (liftedClosedWalk2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂ hsum).length = 2 * g := by
  refine ⟨?_, by simp [liftedClosedWalk2DTB, liftedWalk2DTB]⟩
  unfold liftedClosedWalk2DTB liftedWalk2DTB; rw [SimpleGraph.Walk.copy_copy]
  exact tannerClosedWalk_isCycle (twoDimSCMatrixTB m₁ m₂ L₁ L₂ (componentProtograph2D B P)) g C.hg
    (fun t ↦ (C.colBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ t,
              C.colBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ t, C.colAt t))
    (fun k ↦ (C.rowBlockTB L₁ (P.map Prod.fst) hm₁ c₀₁ k,
              C.rowBlockTB L₂ (P.map Prod.snd) hm₂ c₀₂ k, C.rows k))
    (edge_left_2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂) (edge_right_2DTB C L₁ L₂ P hm₁ hm₂ c₀₁ c₀₂) _ _
    (fun _ _ hij ↦ hsimple.2 (congrArg (Prod.snd ∘ Prod.snd) hij))
    (fun _ _ hij ↦ hsimple.1
      (by simpa [CycleCandidate.colAt_castSucc] using congrArg (Prod.snd ∘ Prod.snd) hij))

end TwoDimTB
end AlternatingSumTheorems

/-! #### Worked cycle-condition example (`m = 2, L = 4`) -/

/-- All-ones `3 × 4` base matrix for the `m = 2, L = 4` cycle-condition example. -/
def example10Base : Matrix (Fin 3) (Fin 4) (ZMod 2) := Matrix.of fun _ _ ↦ 1

/-- Partitioning matrix `P` for the `m = 2, L = 4` cycle-condition example. -/
def example10Partition : Matrix (Fin 3) (Fin 4) (Fin 3) :=
  Matrix.of ![![0, 0, 2, 1], ![1, 2, 0, 1], ![1, 2, 1, 0]]

/-- Length-4 (blue) cycle candidate in the `3 × 4` base matrix. -/
def example10BlueCandidate : CycleCandidate example10Base 2 where
  hg := le_rfl
  cols := ![2, 3]
  rows := ![0, 2]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

/-- Length-6 (red) cycle candidate in the `3 × 4` base matrix. -/
def example10RedCandidate : CycleCandidate example10Base 3 where
  hg := by decide
  cols := ![0, 1, 3]
  rows := ![0, 1, 2]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

/-- Length-8 (green) cycle candidate in the `3 × 4` base matrix (revisiting row `1` across distinct
row blocks). -/
def example10GreenCandidate : CycleCandidate example10Base 4 where
  hg := by decide
  cols := ![0, 3, 2, 1]
  rows := ![0, 1, 2, 1]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

theorem example10Blue_altSumInt : example10BlueCandidate.altSumInt example10Partition = 0 := by
  simp [CycleCandidate.altSumInt, CycleCandidate.nextIdx, example10BlueCandidate,
    example10Partition, Fin.sum_univ_two]

theorem example10Blue_altSumMod : example10BlueCandidate.altSumMod 4 example10Partition = 0 := by
  simp [CycleCandidate.altSumMod, example10Blue_altSumInt]

theorem example10Red_altSumInt : example10RedCandidate.altSumInt example10Partition = 0 := by
  simp [CycleCandidate.altSumInt, CycleCandidate.nextIdx, example10RedCandidate,
    example10Partition, Fin.sum_univ_three]

theorem example10Red_altSumMod : example10RedCandidate.altSumMod 4 example10Partition = 0 := by
  simp [CycleCandidate.altSumMod, example10Red_altSumInt]

theorem example10Green_altSumInt : example10GreenCandidate.altSumInt example10Partition = 0 := by
  simp [CycleCandidate.altSumInt, CycleCandidate.nextIdx, example10GreenCandidate,
    example10Partition, Fin.sum_univ_four]

theorem example10Green_altSumMod : example10GreenCandidate.altSumMod 4 example10Partition = 0 := by
  simp [CycleCandidate.altSumMod, example10Green_altSumInt]

/-- For every starting block `c₀ : Fin 4`, the blue candidate lifts to a genuine 4-cycle. -/
theorem example10Blue_isCycle (c₀ : Fin 4) :
    (liftedClosedWalkTB example10BlueCandidate 4 example10Partition
      (by decide) c₀ example10Blue_altSumMod).IsCycle ∧
    (liftedClosedWalkTB example10BlueCandidate 4 example10Partition
      (by decide) c₀ example10Blue_altSumMod).length = 4 :=
  liftedWalkTB_isCycle_of_baseSimple example10BlueCandidate 4 example10Partition (by decide) c₀
    ⟨by decide, by decide⟩ example10Blue_altSumMod

/-- For every starting block `c₀ : Fin 4`, the red candidate lifts to a genuine 6-cycle. -/
theorem example10Red_isCycle (c₀ : Fin 4) :
    (liftedClosedWalkTB example10RedCandidate 4 example10Partition
      (by decide) c₀ example10Red_altSumMod).IsCycle ∧
    (liftedClosedWalkTB example10RedCandidate 4 example10Partition
      (by decide) c₀ example10Red_altSumMod).length = 6 :=
  liftedWalkTB_isCycle_of_baseSimple example10RedCandidate 4 example10Partition (by decide) c₀
    ⟨by decide, by decide⟩ example10Red_altSumMod

/-- For every starting block `c₀ : Fin 4`, the green candidate lifts to a genuine 8-cycle. -/
theorem example10Green_isCycle (c₀ : Fin 4) :
    (liftedClosedWalkTB example10GreenCandidate 4 example10Partition
      (by decide) c₀ example10Green_altSumMod).IsCycle ∧
    (liftedClosedWalkTB example10GreenCandidate 4 example10Partition
      (by decide) c₀ example10Green_altSumMod).length = 8 := by
  refine ⟨liftedClosedWalkTB_isCycle example10GreenCandidate 4 example10Partition
      (by decide) c₀ example10Green_altSumMod ?_ ?_,
    liftedClosedWalkTB_length example10GreenCandidate 4 example10Partition
      (by decide) c₀ example10Green_altSumMod⟩
  · intro i j hij
    have hrow : example10GreenCandidate.rows i = example10GreenCandidate.rows j :=
      congrArg Prod.snd hij
    have hblk : example10GreenCandidate.rowBlockTB 4 example10Partition (by decide) c₀ i =
        example10GreenCandidate.rowBlockTB 4 example10Partition (by decide) c₀ j :=
      congrArg Prod.fst hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; revert hrow; decide)
      | (exfalso; fin_cases c₀ <;> (revert hblk; decide))
  · intro i j hij
    have hcols : Function.Injective example10GreenCandidate.cols := by decide
    exact hcols (congrArg Prod.snd hij)

end TannerCycles

end Papers.arxiv_2305_00137
