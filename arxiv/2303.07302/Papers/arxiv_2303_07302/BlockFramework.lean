module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2303_07302.SortingNetwork
import Papers.arxiv_2303_07302.UPLDecomposition

/-!
# Block Generalization of Kutin's Algorithm

This module formalizes the generic block synthesis framework of Section 3 (`main.tex:349-660`)
and the column-operation invariance of Section 4.1 (`main.tex:743-801`):

- **Invariant 3** (`BlockInvariant3`, `main.tex:431-487`): reduces `U * P'` to a block upper
  triangular matrix in depth `≤ m * d₁`, turning `A = (U * P') * W` into a block north-west
  triangular matrix.
- **Invariant 4** (`BlockInvariant4`, `main.tex:497-545`): reduces a block north-west triangular
  matrix to a block diagonal matrix in depth `≤ m * d₂`.
- **Step 3** (`blockStep3_of_blockDiagonal`, `main.tex:547-550`): reduces a block diagonal matrix
  to the identity in parallel in depth `≤ d*`.
- **Master formula** (`block_synthesis_depth`, `main.tex:588`):
  depth `≤ m * (d₁ + d₂) + d*` on `m` blocks of `p` qubits.

## Main definitions

- `BlockInvariant3`, `BlockInvariant4`: the block sorting-network invariants (Section 3).
- `HasPairProblem1`, `HasPairProblem2`, `HasBlockProblem3`: per-pair and per-block local
  embedding interfaces supporting both uniform and heterogeneous (e.g., snake-turn) layouts.

## Main results

- `block_synthesis_depth`: general block depth bound `≤ m * (d₁ + d₂) + d*` (`main.tex:588`).
- `solvesProblem1_of_mul_right`, `solvesProblem2_iff_canonical`: column-operation invariance
  (Section 4.1, `main.tex:743-800`).
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Local Pair & Block Embedding Interfaces -/

/-- A hardware connectivity graph `G` on `Fin m × Fin p` supports **Problem 1** in depth `≤ d₁`
across every pair of consecutive blocks `(i, i + 1)` via an injective graph homomorphism from a
`2p`-qubit local topology `H` sending `Sum.inl` into block `i` and `Sum.inr` into block `i + 1`. -/
def HasPairProblem1 {m p : ℕ} (G : SimpleGraph (Fin m × Fin p)) (d₁ : ℕ) : Prop :=
  ∀ (i : Fin m) (hi : i.val + 1 < m),
    ∃ (H : SimpleGraph (Fin p ⊕ Fin p)) (φ : H →g G),
      Function.Injective φ ∧
      (∀ a : Fin p, (φ (Sum.inl a)).1 = i) ∧
      (∀ a : Fin p, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) ∧
      SolvesProblem1 H d₁

/-- A hardware connectivity graph `G` on `Fin m × Fin p` supports **Problem 2** in depth `≤ d₂`
across every pair of consecutive blocks `(i, i + 1)`. -/
def HasPairProblem2 {m p : ℕ} (G : SimpleGraph (Fin m × Fin p)) (d₂ : ℕ) : Prop :=
  ∀ (i : Fin m) (hi : i.val + 1 < m),
    ∃ (H : SimpleGraph (Fin p ⊕ Fin p)) (φ : H →g G),
      Function.Injective φ ∧
      (∀ a : Fin p, (φ (Sum.inl a)).1 = i) ∧
      (∀ a : Fin p, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) ∧
      SolvesProblem2 H d₂

/-- A hardware connectivity graph `G` on `Fin m × Fin p` supports **Problem 3** in depth `≤ dStar`
within every individual block `i`. -/
def HasBlockProblem3 {m p : ℕ} (G : SimpleGraph (Fin m × Fin p)) (dStar : ℕ) : Prop :=
  ∀ i : Fin m,
    ∃ (H : SimpleGraph (Fin p)) (ψ : H →g G),
      Function.Injective ψ ∧ (∀ a : Fin p, (ψ a).1 = i) ∧ SolvesProblem3 H dStar

theorem hasPairProblem1_iff {m p : ℕ} {G : SimpleGraph (Fin m × Fin p)} {d₁ : ℕ} :
    HasPairProblem1 G d₁ ↔
      ∀ (i : Fin m) (hi : i.val + 1 < m),
        ∃ (H : SimpleGraph (Fin p ⊕ Fin p)) (φ : H →g G),
          Function.Injective φ ∧
          (∀ a : Fin p, (φ (Sum.inl a)).1 = i) ∧
          (∀ a : Fin p, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) ∧
          SolvesProblem1 H d₁ :=
  Iff.rfl

theorem hasPairProblem2_iff {m p : ℕ} {G : SimpleGraph (Fin m × Fin p)} {d₂ : ℕ} :
    HasPairProblem2 G d₂ ↔
      ∀ (i : Fin m) (hi : i.val + 1 < m),
        ∃ (H : SimpleGraph (Fin p ⊕ Fin p)) (φ : H →g G),
          Function.Injective φ ∧
          (∀ a : Fin p, (φ (Sum.inl a)).1 = i) ∧
          (∀ a : Fin p, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) ∧
          SolvesProblem2 H d₂ :=
  Iff.rfl

theorem hasBlockProblem3_iff {m p : ℕ} {G : SimpleGraph (Fin m × Fin p)} {dStar : ℕ} :
    HasBlockProblem3 G dStar ↔
      ∀ i : Fin m,
        ∃ (H : SimpleGraph (Fin p)) (ψ : H →g G),
          Function.Injective ψ ∧ (∀ a : Fin p, (ψ a).1 = i) ∧ SolvesProblem3 H dStar :=
  Iff.rfl

/-! ## Block Matrix Algebra Helpers over `ZMod 2` -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_mat_add_self {α β : Type*} (A : Matrix α β (ZMod 2)) : A + A = 0 := by
  ext i j; exact zmod2_add_self (A i j)

private theorem isUnit_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e₁ e₂ : α ≃ β) (M : Matrix β β (ZMod 2)) :
    IsUnit (M.submatrix e₁ e₂) ↔ IsUnit M := by
  constructor
  · intro h
    rcases h with ⟨u, hu⟩
    have hMB : M.submatrix e₁ e₂ * u.inv = 1 := by rw [← hu]; exact u.val_inv
    have hBM : u.inv * M.submatrix e₁ e₂ = 1 := by rw [← hu]; exact u.inv_val
    refine ⟨⟨M, u.inv.submatrix e₂.symm e₁.symm, ?_, ?_⟩, rfl⟩
    · ext i j
      have h' := congrFun (congrFun hMB (e₁.symm i)) (e₁.symm j)
      rw [Matrix.mul_apply, Matrix.one_apply] at h'
      rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e₂]
      simpa [Matrix.submatrix_apply] using h'
    · ext i j
      have h' := congrFun (congrFun hBM (e₂.symm i)) (e₂.symm j)
      rw [Matrix.mul_apply, Matrix.one_apply] at h'
      rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e₁]
      simpa [Matrix.submatrix_apply] using h'
  · intro h
    rcases h with ⟨u, hu⟩
    have hMB : M * u.inv = 1 := by rw [← hu]; exact u.val_inv
    have hBM : u.inv * M = 1 := by rw [← hu]; exact u.inv_val
    refine ⟨⟨M.submatrix e₁ e₂, u.inv.submatrix e₂ e₁, ?_, ?_⟩, rfl⟩
    · ext i j
      have h' := congrFun (congrFun hMB (e₁ i)) (e₁ j)
      rw [Matrix.mul_apply, Matrix.one_apply] at h'
      rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e₂.symm]
      simpa [Matrix.submatrix_apply] using h'
    · ext i j
      have h' := congrFun (congrFun hBM (e₂ i)) (e₂ j)
      rw [Matrix.mul_apply, Matrix.one_apply] at h'
      rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e₁.symm]
      simpa [Matrix.submatrix_apply] using h'

private theorem isUnit_fromBlocks_upper {p : ℕ}
    {X Y Z : Matrix (Fin p) (Fin p) (ZMod 2)} (hX : IsUnit X) (hZ : IsUnit Z) :
    IsUnit (Matrix.fromBlocks X Y 0 Z) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hX hZ ⊢
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact hX.mul hZ

private theorem isUnit_diag_of_isUnit_fromBlocks_zero {p : ℕ}
    {X Y Z : Matrix (Fin p) (Fin p) (ZMod 2)}
    (h : IsUnit (Matrix.fromBlocks X Y 0 Z)) : IsUnit X ∧ IsUnit Z := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁] at h
  exact ⟨(Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_of_mul_isUnit_left h),
         (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_of_mul_isUnit_right h)⟩

private theorem isUnit_fromBlocks_offDiag {p : ℕ}
    (A₁ : Matrix (Fin p) (Fin p) (ZMod 2)) {A₂ A₃ : Matrix (Fin p) (Fin p) (ZMod 2)}
    (hA₂ : IsUnit A₂) (hA₃ : IsUnit A₃) :
    IsUnit (Matrix.fromBlocks A₁ A₃ A₂ 0) := by
  rcases hA₂ with ⟨u₂, hu₂⟩
  rcases hA₃ with ⟨u₃, hu₃⟩
  have hA₂B₂ : A₂ * u₂.inv = 1 := by rw [← hu₂]; exact u₂.val_inv
  have hB₂A₂ : u₂.inv * A₂ = 1 := by rw [← hu₂]; exact u₂.inv_val
  have hA₃B₃ : A₃ * u₃.inv = 1 := by rw [← hu₃]; exact u₃.val_inv
  have hB₃A₃ : u₃.inv * A₃ = 1 := by rw [← hu₃]; exact u₃.inv_val
  refine ⟨⟨Matrix.fromBlocks A₁ A₃ A₂ 0,
    Matrix.fromBlocks 0 u₂.inv u₃.inv (u₃.inv * A₁ * u₂.inv), ?_, ?_⟩, rfl⟩
  · rw [Matrix.fromBlocks_multiply]
    simp only [mul_zero, zero_mul, zero_add, add_zero, hA₃B₃, hA₂B₂]
    have htr : A₁ * u₂.inv + A₃ * (u₃.inv * A₁ * u₂.inv) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA₃B₃, one_mul, zmod2_mat_add_self]
    rw [htr, Matrix.fromBlocks_one]
  · rw [Matrix.fromBlocks_multiply]
    simp only [mul_zero, zero_mul, zero_add, add_zero, hB₂A₂, hB₃A₃]
    have hbl : u₃.inv * A₁ + (u₃.inv * A₁ * u₂.inv) * A₂ = 0 := by
      rw [Matrix.mul_assoc (u₃.inv * A₁), hB₂A₂, mul_one, zmod2_mat_add_self]
    rw [hbl, Matrix.fromBlocks_one]

private theorem rank_left_half_of_isUnit {p : ℕ}
    {M : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2)} (hM : IsUnit M) :
    (M.submatrix id Sum.inl).rank = p := by
  rcases hM with ⟨u, hu⟩
  have hNM : u.inv * M = 1 := by rw [← hu]; exact u.inv_val
  let A : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2) := M.submatrix id Sum.inl
  have hinj : Function.Injective A.mulVecLin := by
    intro v w hvw
    have hfull : M.mulVec (Sum.elim v 0) = M.mulVec (Sum.elim w 0) := by
      ext x
      have h' := congrFun hvw x
      change (A.mulVec v) x = (A.mulVec w) x at h'
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simpa [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using h'
    have hcancel := congrArg (u.inv.mulVec ·) hfull
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.one_mulVec]
      at hcancel
    ext i
    simpa using congrFun hcancel (Sum.inl i)
  change Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = p
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private theorem top_left_zero_of_fromBlocks_mul {p : ℕ}
    {C : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2)}
    {A₁ A₂ A₃ : Matrix (Fin p) (Fin p) (ZMod 2)} (hA₃ : IsUnit A₃)
    (htr : ∀ a b : Fin p, (C * Matrix.fromBlocks A₁ A₃ A₂ 0) (Sum.inl a) (Sum.inr b) = 0) :
    ∀ a c : Fin p, C (Sum.inl a) (Sum.inl c) = 0 := by
  let C₁₁ : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a c ↦ C (Sum.inl a) (Sum.inl c)
  have hmul0 : C₁₁ * A₃ = 0 := by
    ext a b
    have h := htr a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero] at h
    simpa [C₁₁, Matrix.mul_apply] using h
  rcases hA₃ with ⟨u₃, hu₃⟩
  have hA₃B₃ : A₃ * u₃.inv = 1 := by rw [← hu₃]; exact u₃.val_inv
  have hC₁₁ : C₁₁ = 0 := by
    calc C₁₁ = C₁₁ * (A₃ * u₃.inv) := by rw [hA₃B₃, mul_one]
      _ = (C₁₁ * A₃) * u₃.inv := (Matrix.mul_assoc ..).symm
      _ = 0 := by rw [hmul0, zero_mul]
  intro a c
  exact congrFun (congrFun hC₁₁ a) c

private theorem fromBlocks_eq_of_entries {p : ℕ}
    (M : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2)) :
    M = Matrix.fromBlocks
      (Matrix.of fun a b ↦ M (Sum.inl a) (Sum.inl b))
      (Matrix.of fun a b ↦ M (Sum.inl a) (Sum.inr b))
      (Matrix.of fun a b ↦ M (Sum.inr a) (Sum.inl b))
      (Matrix.of fun a b ↦ M (Sum.inr a) (Sum.inr b)) := by
  ext (a | a) (b | b) <;> rfl

/-! ## Section 4.1: Column-Operation Invariance (`main.tex:743-801`) -/

/-- **Column-operation invariance for Problem 1 (`main.tex:743-751`)**: right-multiplying `B` by
any invertible `R ∈ GL_p(F_2)` leaves the set of valid Problem 1 solutions unchanged. -/
theorem solvesProblem1_of_mul_right {p : ℕ} {G : SimpleGraph (Fin p ⊕ Fin p)}
    {B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2)} {R : Matrix (Fin p) (Fin p) (ZMod 2)}
    (hR : IsUnit R) (C : CNOTCircuit G) :
    (∀ a j : Fin p, (C.toMatrix * (B * R)) (Sum.inr a) j = 0) ↔
    (∀ a j : Fin p, (C.toMatrix * B) (Sum.inr a) j = 0) := by
  rcases hR with ⟨u, hu⟩
  have hRR : R * u.inv = 1 := by rw [← hu]; exact u.val_inv
  constructor
  · intro h a j
    have hmul : C.toMatrix * B = (C.toMatrix * (B * R)) * u.inv := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hRR, Matrix.mul_one]
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ by rw [h a k, zero_mul]
  · intro h a j
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ by rw [h a k, zero_mul]

/-- **Canonical form reduction for Problem 2 (`main.tex:795-800`)**: `SolvesProblem2 G d₂` holds
iff every canonical matrix `[[A, I], [I, 0]]` (`2^(p^2)` matrices) is block-diagonalized in
depth at most `d₂`. -/
theorem solvesProblem2_iff_canonical {p : ℕ} {G : SimpleGraph (Fin p ⊕ Fin p)} {d₂ : ℕ} :
    SolvesProblem2 G d₂ ↔
      ∀ A : Matrix (Fin p) (Fin p) (ZMod 2),
        ∃ C : CNOTCircuit G, C.depth ≤ d₂ ∧
          let M := C.toMatrix * Matrix.fromBlocks A 1 1 0
          (∀ a b : Fin p, M (Sum.inl a) (Sum.inr b) = 0) ∧
          (∀ a b : Fin p, M (Sum.inr a) (Sum.inl b) = 0) := by
  rw [solvesProblem2_iff]
  constructor
  · intro h A
    exact h A 1 1 isUnit_one isUnit_one
  · intro h A₁ A₂ A₃ hA₂ _hA₃
    rcases hA₂ with ⟨u₂, hu₂⟩
    let B₂ : Matrix (Fin p) (Fin p) (ZMod 2) := u₂.inv
    have hB₂A₂ : B₂ * A₂ = 1 := by rw [← hu₂]; exact u₂.inv_val
    obtain ⟨C, hd, htr, hbl⟩ := h (A₁ * B₂)
    have hfac : Matrix.fromBlocks A₁ A₃ A₂ 0 =
        Matrix.fromBlocks (A₁ * B₂) 1 1 0 * Matrix.fromBlocks A₂ 0 0 A₃ := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc, hB₂A₂]
    let M₀ : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2) :=
      C.toMatrix * Matrix.fromBlocks (A₁ * B₂) 1 1 0
    refine ⟨C, hd, ?_, ?_⟩
    · intro a b
      rw [hfac, ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
      have hs1 : ∑ k : Fin p,
          M₀ (Sum.inl a) (Sum.inl k) * Matrix.fromBlocks A₂ 0 0 A₃ (Sum.inl k) (Sum.inr b) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      have hs2 : ∑ k : Fin p,
          M₀ (Sum.inl a) (Sum.inr k) * Matrix.fromBlocks A₂ 0 0 A₃ (Sum.inr k) (Sum.inr b) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [show M₀ (Sum.inl a) (Sum.inr k) = 0 from htr a k, zero_mul]
      exact (congrArg₂ (· + ·) hs1 hs2).trans (add_zero 0)
    · intro a b
      rw [hfac, ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
      have hs1 : ∑ k : Fin p,
          M₀ (Sum.inr a) (Sum.inl k) * Matrix.fromBlocks A₂ 0 0 A₃ (Sum.inl k) (Sum.inl b) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [show M₀ (Sum.inr a) (Sum.inl k) = 0 from hbl a k, zero_mul]
      have hs2 : ∑ k : Fin p,
          M₀ (Sum.inr a) (Sum.inr k) * Matrix.fromBlocks A₂ 0 0 A₃ (Sum.inr k) (Sum.inl b) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      exact (congrArg₂ (· + ·) hs1 hs2).trans (add_zero 0)

/-! ## Block Invariants 3 and 4 (Section 3) -/

/-- **Invariant 3 (`main.tex:431-487`)**: `L` is a valid partition of `Fin (m * p)` into `m`
`p`-element blocks, `M (j, a) c = 0` for all `i < j` and `c ∈ L i`, and every diagonal block
`M[(i, ·), L i]` is invertible. -/
def BlockInvariant3 {m p : ℕ} (M : Matrix (Fin m × Fin p) (Fin (m * p)) (ZMod 2))
    (L : Fin m → Finset (Fin (m * p))) : Prop :=
  IsBlockLabeling m p L ∧
  (∀ i j : Fin m, i < j → ∀ a : Fin p, ∀ c ∈ L i, M (j, a) c = 0) ∧
  (∀ i : Fin m, ∀ e : Fin p ≃ L i,
    IsUnit (Matrix.of fun a b : Fin p ↦ M (i, a) (e b).1))

/-- **Invariant 4 (`main.tex:497-545`)**: `ℓ` is a bijection on `Fin m`, `M[(j, ·), (ℓ i, ·)] = 0`
for `i < j`, `M[(j, ·), (ℓ i, ·)] = 0` whenever `j < i` and `ℓ j < ℓ i`, and every diagonal
block `M[(i, ·), (ℓ i, ·)]` is invertible. -/
def BlockInvariant4 {m p : ℕ} (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2))
    (ℓ : Fin m → Fin m) : Prop :=
  Function.Bijective ℓ ∧
  (∀ i j : Fin m, i < j → ∀ a b : Fin p, M (j, a) (ℓ i, b) = 0) ∧
  (∀ i j : Fin m, j < i → ℓ j < ℓ i → ∀ a b : Fin p, M (j, a) (ℓ i, b) = 0) ∧
  (∀ i : Fin m, IsUnit (Matrix.of fun a b : Fin p ↦ M (i, a) (ℓ i, b)))

private theorem val_finProdFinEquiv {m p : ℕ} (i : Fin m) (a : Fin p) :
    (finProdFinEquiv (i, a)).val = i.val * p + a.val := by
  change a.val + p * i.val = i.val * p + a.val
  ac_rfl

private theorem finProdFinEquiv_lt_of_fst_lt {m p : ℕ} {i j : Fin m} (hij : i < j) (a b : Fin p) :
    finProdFinEquiv (i, a) < finProdFinEquiv (j, b) := by
  rw [Fin.lt_def, val_finProdFinEquiv, val_finProdFinEquiv]
  have ha := a.isLt
  have h1 : (i.val + 1) * p ≤ j.val * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hij)
  rw [Nat.add_mul, one_mul] at h1
  omega

private theorem isUnit_of_exists_equiv {m p : ℕ}
    {M : Matrix (Fin m × Fin p) (Fin (m * p)) (ZMod 2)} {i : Fin m} {s : Finset (Fin (m * p))}
    (e₀ : Fin p ≃ s) (hu : IsUnit (Matrix.of fun a b : Fin p ↦ M (i, a) (e₀ b).1)) :
    ∀ e : Fin p ≃ s, IsUnit (Matrix.of fun a b : Fin p ↦ M (i, a) (e b).1) := by
  intro e
  have hsub : (Matrix.of fun a b : Fin p ↦ M (i, a) (e b).1) =
      (Matrix.of fun a b : Fin p ↦ M (i, a) (e₀ b).1).submatrix (Equiv.refl (Fin p))
        (e.trans e₀.symm) := by
    ext a b
    simp
  rw [hsub]
  exact (isUnit_submatrix_equiv (Equiv.refl (Fin p)) (e.trans e₀.symm) _).mpr hu

private theorem blockInvariant3_init {m p : ℕ}
    {U : Matrix (Fin (m * p)) (Fin (m * p)) (ZMod 2)} (hU : IsUnitUpperTriangular U)
    (π : Equiv.Perm (Fin (m * p))) :
    BlockInvariant3 ((U * permMatrix π).submatrix finProdFinEquiv id)
      (fun i ↦ Finset.univ.image fun a : Fin p ↦ π (finProdFinEquiv (i, a))) := by
  let L₀ : Fin m → Finset (Fin (m * p)) :=
    fun i ↦ Finset.univ.image fun a : Fin p ↦ π (finProdFinEquiv (i, a))
  have hinj : ∀ i : Fin m, Function.Injective (fun a : Fin p ↦ π (finProdFinEquiv (i, a))) := by
    intro i a b hab
    have := finProdFinEquiv.injective (π.injective hab)
    exact congrArg Prod.snd this
  rw [isUnitUpperTriangular_iff] at hU
  refine ⟨isBlockLabeling_iff.mpr ⟨fun i ↦ by
      rw [Finset.card_image_of_injective _ (hinj i), Finset.card_fin], fun i j hij ↦ ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hxi hxj
    rcases hxi with ⟨a, rfl⟩
    rcases hxj with ⟨b, hb⟩
    have := finProdFinEquiv.injective (π.injective hb)
    exact hij (congrArg Prod.fst this).symm
  · intro i j hij a c hc
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨b, rfl⟩
    simp only [Matrix.submatrix_apply, id_eq, mul_permMatrix_apply, Equiv.symm_apply_apply]
    exact hU.1 _ _ (finProdFinEquiv_lt_of_fst_lt hij b a)
  · intro i
    let e₀ : Fin p ≃ L₀ i :=
      Equiv.ofBijective
        (fun a ↦ ⟨π (finProdFinEquiv (i, a)),
          Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun a b h ↦ hinj i (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          simp only [L₀, Finset.mem_image, Finset.mem_univ, true_and] at hy
          rcases hy with ⟨a, rfl⟩
          exact ⟨a, rfl⟩⟩
    have he₀ : ∀ b : Fin p, (e₀ b).1 = π (finProdFinEquiv (i, b)) := fun _ ↦ rfl
    refine isUnit_of_exists_equiv e₀ ?_
    have hut : IsUnitUpperTriangular (Matrix.of fun a b : Fin p ↦
        ((U * permMatrix π).submatrix finProdFinEquiv id) (i, a) (e₀ b).1) := by
      rw [isUnitUpperTriangular_iff]
      refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
      · simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, he₀,
          mul_permMatrix_apply, Equiv.symm_apply_apply]
        apply hU.1
        rw [Fin.lt_def, val_finProdFinEquiv, val_finProdFinEquiv]
        rw [Fin.lt_def] at hba
        omega
      · simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, he₀,
          mul_permMatrix_apply, Equiv.symm_apply_apply]
        exact hU.2 _
    exact isUnit_of_isUnitUpperTriangular hut

private theorem isBlockUpperTriangular_of_blockInvariant3_sorted {m p : ℕ}
    {M : Matrix (Fin m × Fin p) (Fin (m * p)) (ZMod 2)}
    {L : Fin m → Finset (Fin (m * p))} (hInv : BlockInvariant3 M L)
    (hsort : ∀ i, L i = blockFinset m p i) :
    IsBlockUpperTriangular (M.submatrix id finProdFinEquiv) := by
  rw [isBlockUpperTriangular_iff]
  refine ⟨fun i j hji a b ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq]
    refine hInv.2.1 j i hji a _ ?_
    rw [hsort j, mem_blockFinset_iff, val_finProdFinEquiv]
    have hb := b.isLt
    rw [Nat.add_mul, one_mul]
    omega
  · let e₀ : Fin p ≃ L i :=
      Equiv.ofBijective
        (fun b ↦ ⟨finProdFinEquiv (i, b), by
          rw [hsort i, mem_blockFinset_iff, val_finProdFinEquiv, Nat.add_mul, one_mul]
          have hb := b.isLt
          omega⟩)
        ⟨fun a b h ↦ congrArg Prod.snd (finProdFinEquiv.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ ↦ by
           rw [hsort i, mem_blockFinset_iff, Nat.add_mul, one_mul] at hy
           have hp : 0 < p := by omega
           let b : Fin p := ⟨y.val - i.val * p, by omega⟩
           refine ⟨b, Subtype.ext (Fin.ext ?_)⟩
           rw [val_finProdFinEquiv]
           dsimp [b]; omega⟩
    exact hInv.2.2 i e₀

private theorem blockInvariant4_init {m p : ℕ}
    {W : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} (hW : IsBlockNWTriangular W) :
    BlockInvariant4 W Fin.rev := by
  rw [isBlockNWTriangular_iff] at hW
  refine ⟨Fin.revPerm.bijective, fun i j hij a b ↦ ?_, fun i j hji hlt a b ↦ ?_, fun i ↦ hW.2 i⟩
  · apply hW.1
    rw [Fin.val_rev]
    rw [Fin.lt_def] at hij
    have := i.isLt
    omega
  · exfalso
    rw [Fin.lt_def, Fin.val_rev, Fin.val_rev] at hlt
    rw [Fin.lt_def] at hji
    have := i.isLt
    have := j.isLt
    omega

private theorem isBlockDiagonal_of_blockInvariant4_id {m p : ℕ}
    {M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} {ℓ : Fin m → Fin m}
    (hInv : BlockInvariant4 M ℓ) (hid : ∀ i, ℓ i = i) :
    IsBlockDiagonal M := by
  rw [isBlockDiagonal_iff]
  refine ⟨fun i j hij a b ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hlt' : ℓ i < ℓ j := by simpa [hid i, hid j] using hlt
      simpa [hid j] using hInv.2.2.1 j i hlt hlt' a b
    · simpa [hid j] using hInv.2.1 j i hgt a b
  · simpa [hid i] using hInv.2.2.2 i

/-! ## Pair-Block Round Assembly Helpers -/

private def activeBlockIndices (m r : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun i ↦ decide (i.val % 2 = r % 2 ∧ i.val + 1 < m)

private theorem mem_activeBlockIndices {m r : ℕ} {i : Fin m} :
    i ∈ activeBlockIndices m r ↔ i.val % 2 = r % 2 ∧ i.val + 1 < m := by
  simp [activeBlockIndices, List.mem_finRange]

private theorem pairwise_attach_ne {α : Type*} (l : List α) (h : l.Nodup) :
    l.attach.Pairwise (fun x y ↦ x.1 ≠ y.1) := by
  have h1 : (l.attach.map fun x ↦ x.1).Pairwise (· ≠ ·) := by
    have hmap : (l.attach.map fun x ↦ x.1) = l := by simp
    rw [hmap]
    exact List.nodup_iff_pairwise_ne.mp h
  exact List.pairwise_map.mp h1

private theorem blockPair_disjoint {m p r : ℕ} {i j : Fin m}
    (hi : i ∈ activeBlockIndices m r) (hj : j ∈ activeBlockIndices m r) (hne : i ≠ j) :
    Disjoint
      ({v : Fin m × Fin p | v.1 = i ∨ v.1 = ⟨i.val + 1, (mem_activeBlockIndices.mp hi).2⟩})
      ({v : Fin m × Fin p | v.1 = j ∨ v.1 = ⟨j.val + 1, (mem_activeBlockIndices.mp hj).2⟩}) := by
  rw [mem_activeBlockIndices] at hi hj
  rw [Set.disjoint_left]
  intro v hv1 hv2
  simp only [Set.mem_ofPred_eq] at hv1 hv2
  have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
  · exact hval_ne (congrArg Fin.val (h1.symm.trans h2))
  · have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega
  · have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega
  · have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega

private theorem buildBlockRoundCircuit {m p r d : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (box : (i : Fin m) → (i.val % 2 = r % 2 ∧ i.val + 1 < m) → CNOTCircuit G)
    (hdepth : ∀ i hi, (box i hi).depth ≤ d)
    (hsupp : ∀ i hi, (box i hi).support ⊆
      {v : Fin m × Fin p | v.1 = i ∨ v.1 = ⟨i.val + 1, hi.2⟩}) :
    ∃ C : CNOTCircuit G, C.depth ≤ d ∧
      (∀ {α : Type*} (i : Fin m) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m)
        (A : Matrix (Fin m × Fin p) α (ZMod 2)) (v : Fin m × Fin p) (c : α),
        (v.1 = i ∨ v.1 = ⟨i.val + 1, hi.2⟩) →
        (C.toMatrix * A) v c = ((box i hi).toMatrix * A) v c) ∧
      (∀ {α : Type*} (A : Matrix (Fin m × Fin p) α (ZMod 2)) (v : Fin m × Fin p) (c : α),
        ¬(v.1.val % 2 = r % 2 ∧ v.1.val + 1 < m) →
        ¬(0 < v.1.val ∧ (v.1.val - 1) % 2 = r % 2) →
        (C.toMatrix * A) v c = A v c) := by
  let items := (activeBlockIndices m r).attach
  let Cs : List (CNOTCircuit G) := items.map fun x ↦ box x.1 (mem_activeBlockIndices.mp x.2)
  have hpd_items : items.Pairwise (fun x y ↦
      Disjoint (box x.1 (mem_activeBlockIndices.mp x.2)).support
               (box y.1 (mem_activeBlockIndices.mp y.2)).support) := by
    have hnodup : items.Pairwise (fun x y ↦ x.1 ≠ y.1) :=
      pairwise_attach_ne _ ((List.nodup_finRange m).filter _)
    refine hnodup.imp_of_mem fun {x y} _ _ hne ↦ ?_
    exact (blockPair_disjoint x.2 y.2 hne).mono (hsupp x.1 _) (hsupp y.1 _)
  have hpd : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support) := by
    simpa [Cs, List.pairwise_map] using hpd_items
  refine ⟨CNOTCircuit.parallelList Cs hpd, ?_, ?_, ?_⟩
  · refine CNOTCircuit.depth_parallelList_le Cs hpd d fun C hC ↦ ?_
    simp only [Cs, List.mem_map] at hC; rcases hC with ⟨x, _, rfl⟩; exact hdepth x.1 _
  · intro α i hi A v c hv
    have hi_mem : i ∈ activeBlockIndices m r := mem_activeBlockIndices.mpr hi
    have hC0 : box i hi ∈ Cs := by
      simp only [Cs, List.mem_map]; exact ⟨⟨i, hi_mem⟩, List.mem_attach _ _, rfl⟩
    refine CNOTCircuit.toMatrix_parallelList_mul_apply_of_mem Cs hpd A hC0 c ?_
    intro C hC hne hvC
    simp only [Cs, List.mem_map] at hC
    rcases hC with ⟨⟨j, hj⟩, _, rfl⟩
    have hij : i ≠ j := fun heq ↦ hne (by subst heq; rfl)
    exact Set.disjoint_left.mp (blockPair_disjoint hi_mem hj hij) hv (hsupp j _ hvC)
  · intro α A v c h1 h2
    refine CNOTCircuit.toMatrix_parallelList_mul_apply_of_not_mem Cs hpd A c ?_
    intro C hC hvC
    simp only [Cs, List.mem_map] at hC
    rcases hC with ⟨⟨i, hi⟩, _, rfl⟩
    have hv_in := hsupp i _ hvC
    have hi' := mem_activeBlockIndices.mp hi
    rcases hv_in with h | h
    · exact h1 (h ▸ hi')
    · have hval := congrArg Fin.val h; dsimp at hval; exact h2 (by omega)

/-- Extract the two intra-block bijections from an injective pair embedding `φ`. -/
private theorem pairEmb_bijections {m p : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    {H : SimpleGraph (Fin p ⊕ Fin p)} {i : Fin m} {hi : i.val + 1 < m}
    (φ : H →g G) (hφ_inj : Function.Injective φ)
    (hφ_l : ∀ a : Fin p, (φ (Sum.inl a)).1 = i)
    (hφ_r : ∀ a : Fin p, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) :
    ∃ (π₁ π₂ : Equiv.Perm (Fin p)),
      (∀ a, φ (Sum.inl a) = (i, π₁ a)) ∧ (∀ a, φ (Sum.inr a) = (⟨i.val + 1, hi⟩, π₂ a)) := by
  have hinj1 : Function.Injective (fun a : Fin p ↦ (φ (Sum.inl a)).2) := by
    intro a b hab
    have hEq : φ (Sum.inl a) = φ (Sum.inl b) := Prod.ext ((hφ_l a).trans (hφ_l b).symm) hab
    exact Sum.inl.inj (hφ_inj hEq)
  have hinj2 : Function.Injective (fun a : Fin p ↦ (φ (Sum.inr a)).2) := by
    intro a b hab
    have hEq : φ (Sum.inr a) = φ (Sum.inr b) := Prod.ext ((hφ_r a).trans (hφ_r b).symm) hab
    exact Sum.inr.inj (hφ_inj hEq)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj1),
          Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj2), ?_, ?_⟩
  · intro a; exact Prod.ext (hφ_l a) rfl
  · intro a; exact Prod.ext (hφ_r a) rfl

/-! ## Step 1: Block Sorting to Block Upper / North-West Triangular -/

private theorem blockStep1_pairBox {m p d₁ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP1 : HasPairProblem1 G d₁)
    (M : Matrix (Fin m × Fin p) (Fin (m * p)) (ZMod 2))
    (L : Fin m → Finset (Fin (m * p))) (hInv : BlockInvariant3 M L)
    (i : Fin m) (hi : i.val + 1 < m) :
    ∃ C : CNOTCircuit G, C.depth ≤ d₁ ∧
      C.support ⊆ {v : Fin m × Fin p | v.1 = i ∨ v.1 = ⟨i.val + 1, hi⟩} ∧
      (∀ c : Fin (m * p), (∀ a, M (i, a) c = 0) → (∀ a, M (⟨i.val + 1, hi⟩, a) c = 0) →
        (∀ a, (C.toMatrix * M) (i, a) c = 0) ∧
        (∀ a, (C.toMatrix * M) (⟨i.val + 1, hi⟩, a) c = 0)) ∧
      (∀ a : Fin p, ∀ c ∈ takeSmallest p (L i ∪ L ⟨i.val + 1, hi⟩),
        (C.toMatrix * M) (⟨i.val + 1, hi⟩, a) c = 0) ∧
      (∀ e : Fin p ≃ takeSmallest p (L i ∪ L ⟨i.val + 1, hi⟩),
        IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (i, a) (e b).1)) ∧
      (∀ e : Fin p ≃ dropSmallest p (L i ∪ L ⟨i.val + 1, hi⟩),
        IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (⟨i.val + 1, hi⟩, a) (e b).1)) := by
  let ip1 : Fin m := ⟨i.val + 1, hi⟩
  have hlt_i : i < ip1 := by rw [Fin.lt_def]; dsimp [ip1]; omega
  have hne_i : i ≠ ip1 := ne_of_lt hlt_i
  obtain ⟨H, φ, hφ_inj, hφ_l, hφ_r, hsol⟩ := hP1 i hi
  obtain ⟨π₁, π₂, hπ₁, hπ₂⟩ := pairEmb_bijections φ hφ_inj hφ_l hφ_r
  have hLab := isBlockLabeling_iff.mp hInv.1
  let Uset : Finset (Fin (m * p)) := L i ∪ L ip1
  let Slo : Finset (Fin (m * p)) := takeSmallest p Uset
  let Shi : Finset (Fin (m * p)) := dropSmallest p Uset
  have hUcard : Uset.card = 2 * p := by
    rw [Finset.card_union_of_disjoint (hLab.2 hne_i), hLab.1 i, hLab.1 ip1]; omega
  have hSlo_card : Slo.card = p := card_takeSmallest (by omega)
  have hShi_card : Shi.card = p := card_dropSmallest hUcard
  let eLi : Fin p ≃ L i := (L i).orderIsoOfFin (hLab.1 i) |>.toEquiv
  let eLip1 : Fin p ≃ L ip1 := (L ip1).orderIsoOfFin (hLab.1 ip1) |>.toEquiv
  let eLo : Fin p ≃ Slo := Slo.orderIsoOfFin hSlo_card |>.toEquiv
  let eHi : Fin p ≃ Shi := Shi.orderIsoOfFin hShi_card |>.toEquiv
  let colOld : Fin p ⊕ Fin p → Fin (m * p) := Sum.elim (fun b ↦ (eLi b).1) (fun b ↦ (eLip1 b).1)
  let colNew : Fin p ⊕ Fin p → Fin (m * p) := Sum.elim (fun b ↦ (eLo b).1) (fun b ↦ (eHi b).1)
  -- `colOld` and `colNew` are bijections onto `Uset`, hence differ by a permutation `σCol`.
  have hcolOld_inj : Function.Injective colOld := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (eLi.injective (Subtype.ext h))
    · exfalso
      change (eLi a).1 = (eLip1 b).1 at h
      have hb : (eLi a).1 ∈ L ip1 := h ▸ (eLip1 b).2
      exact Finset.disjoint_left.mp (hLab.2 hne_i) (eLi a).2 hb
    · exfalso
      change (eLip1 a).1 = (eLi b).1 at h
      have ha : (eLip1 a).1 ∈ L i := h ▸ (eLi b).2
      exact Finset.disjoint_left.mp (hLab.2 hne_i) ha (eLip1 a).2
    · exact congrArg Sum.inr (eLip1.injective (Subtype.ext h))
  have hcolNew_inj : Function.Injective colNew := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (eLo.injective (Subtype.ext h))
    · exfalso
      change (eLo a).1 = (eHi b).1 at h
      have hb : (eLo a).1 ∈ Shi := h ▸ (eHi b).2
      exact Finset.disjoint_left.mp (takeSmallest_disjoint_dropSmallest p Uset) (eLo a).2 hb
    · exfalso
      change (eHi a).1 = (eLo b).1 at h
      have ha : (eHi a).1 ∈ Slo := h ▸ (eLo b).2
      exact Finset.disjoint_left.mp (takeSmallest_disjoint_dropSmallest p Uset) ha (eHi a).2
    · exact congrArg Sum.inr (eHi.injective (Subtype.ext h))
  have hcolOld_mem : ∀ x, colOld x ∈ Uset := by
    rintro (a | a)
    · exact Finset.mem_union_left _ (eLi a).2
    · exact Finset.mem_union_right _ (eLip1 a).2
  have hcolNew_mem : ∀ x, colNew x ∈ Uset := by
    rintro (a | a)
    · rw [← takeSmallest_union_dropSmallest p Uset]; exact Finset.mem_union_left _ (eLo a).2
    · rw [← takeSmallest_union_dropSmallest p Uset]; exact Finset.mem_union_right _ (eHi a).2
  let eOldU : Fin p ⊕ Fin p ≃ Uset :=
    Equiv.ofBijective (fun x ↦ ⟨colOld x, hcolOld_mem x⟩)
      ⟨fun x y h ↦ hcolOld_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_union.mp hy with h | h
        · exact ⟨Sum.inl (eLi.symm ⟨y, h⟩), Subtype.ext (by simp [colOld])⟩
        · exact ⟨Sum.inr (eLip1.symm ⟨y, h⟩), Subtype.ext (by simp [colOld])⟩⟩
  let eNewU : Fin p ⊕ Fin p ≃ Uset :=
    Equiv.ofBijective (fun x ↦ ⟨colNew x, hcolNew_mem x⟩)
      ⟨fun x y h ↦ hcolNew_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [← takeSmallest_union_dropSmallest p Uset] at hy
        rcases Finset.mem_union.mp hy with h | h
        · exact ⟨Sum.inl (eLo.symm ⟨y, h⟩), Subtype.ext (by simp [colNew])⟩
        · exact ⟨Sum.inr (eHi.symm ⟨y, h⟩), Subtype.ext (by simp [colNew])⟩⟩
  let σCol : Equiv.Perm (Fin p ⊕ Fin p) := eNewU.trans eOldU.symm
  have hcol_eq : ∀ x, colNew x = colOld (σCol x) := fun x ↦ by
    have := congrArg Subtype.val (eOldU.apply_symm_apply (eNewU x))
    exact this.symm
  -- `B_old = M.submatrix φ colOld` is block upper triangular with invertible diagonal blocks.
  let Bold : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2) := M.submatrix φ colOld
  have hBold_unit : IsUnit Bold := by
    have hform : Bold = Matrix.fromBlocks
        (Matrix.of fun a b ↦ M (i, π₁ a) (eLi b).1)
        (Matrix.of fun a b ↦ M (i, π₁ a) (eLip1 b).1)
        0
        (Matrix.of fun a b ↦ M (ip1, π₂ a) (eLip1 b).1) := by
      ext (a | a) (b | b)
      · simp [Bold, hπ₁, colOld]
      · simp [Bold, hπ₁, colOld]
      · simp only [Bold, Matrix.submatrix_apply, hπ₂, colOld, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hInv.2.1 i ip1 hlt_i (π₂ a) (eLi b).1 (eLi b).2
      · simp [Bold, hπ₂, colOld, ip1]
    rw [hform]
    have hu1 : IsUnit (Matrix.of fun a b : Fin p ↦ M (i, π₁ a) (eLi b).1) :=
      (isUnit_submatrix_equiv π₁ (Equiv.refl (Fin p))
        (Matrix.of fun a b ↦ M (i, a) (eLi b).1)).mpr (hInv.2.2 i eLi)
    have hu2 : IsUnit (Matrix.of fun a b : Fin p ↦ M (ip1, π₂ a) (eLip1 b).1) :=
      (isUnit_submatrix_equiv π₂ (Equiv.refl (Fin p))
        (Matrix.of fun a b ↦ M (ip1, a) (eLip1 b).1)).mpr (hInv.2.2 ip1 eLip1)
    exact isUnit_fromBlocks_upper hu1 hu2
  let Bnew : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2) := M.submatrix φ colNew
  have hBnew_eq : Bnew = Bold.submatrix (Equiv.refl _) σCol := by
    ext x y; simp [Bnew, Bold, hcol_eq]
  have hBnew_unit : IsUnit Bnew := by
    rw [hBnew_eq]
    exact (isUnit_submatrix_equiv (Equiv.refl _) σCol Bold).mpr hBold_unit
  let B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2) := Bnew.submatrix id Sum.inl
  have hBrank : B.rank = p := rank_left_half_of_isUnit hBnew_unit
  rw [solvesProblem1_iff] at hsol
  obtain ⟨Cloc, hCloc_d, hCloc_z⟩ := hsol B hBrank
  let C : CNOTCircuit G := Cloc.mapHom φ hφ_inj
  have hC_act : ∀ x c, (C.toMatrix * M) (φ x) c = (Cloc.toMatrix * M.submatrix φ id) x c :=
    fun x c ↦ CNOTCircuit.mapHom_toMatrix_mul_apply_image φ hφ_inj Cloc M x c
  refine ⟨C, by simpa [C, CNOTCircuit.depth_mapHom] using hCloc_d, ?_, ?_, ?_, ?_, ?_⟩
  · refine (CNOTCircuit.support_mapHom_subset_range φ hφ_inj Cloc).trans ?_
    rintro _ ⟨a | a, rfl⟩
    · exact Or.inl (hφ_l a)
    · exact Or.inr (hφ_r a)
  · intro c h0 h1
    have hcol_zero : ∀ y : Fin p ⊕ Fin p, M (φ y) c = 0 := by
      rintro (b | b)
      · rw [hπ₁]; exact h0 (π₁ b)
      · rw [hπ₂]; exact h1 (π₂ b)
    constructor
    · intro a
      have ha : (i, a) = φ (Sum.inl (π₁.symm a)) := by rw [hπ₁]; simp
      rw [ha, hC_act, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ ↦ by simp [hcol_zero y]
    · intro a
      have ha : (ip1, a) = φ (Sum.inr (π₂.symm a)) := by rw [hπ₂]; simp [ip1]
      rw [ha, hC_act, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ ↦ by simp [hcol_zero y]
  · intro a c hc
    have ha : (ip1, a) = φ (Sum.inr (π₂.symm a)) := by rw [hπ₂]; simp [ip1]
    have hc_eq : c = colNew (Sum.inl (eLo.symm ⟨c, hc⟩)) := by simp [colNew]
    rw [ha, hC_act, hc_eq]
    exact hCloc_z (π₂.symm a) (eLo.symm ⟨c, hc⟩)
  · have hprod_unit : IsUnit (Cloc.toMatrix * Bnew) := Cloc.isUnit_toMatrix.mul hBnew_unit
    have hprod_form : Cloc.toMatrix * Bnew = Matrix.fromBlocks
        (Matrix.of fun a b ↦ (C.toMatrix * M) (i, π₁ a) (eLo b).1)
        (Matrix.of fun a b ↦ (C.toMatrix * M) (i, π₁ a) (eHi b).1)
        0
        (Matrix.of fun a b ↦ (C.toMatrix * M) (ip1, π₂ a) (eHi b).1) := by
      ext (a | a) (b | b)
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, ← hπ₁, hC_act]; rfl
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, ← hπ₁, hC_act]; rfl
      · exact hCloc_z a b
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, show (ip1, π₂ a) = φ (Sum.inr a) from
          (hπ₂ a).symm, hC_act]; rfl
    rw [hprod_form] at hprod_unit
    have hu_lo := (isUnit_diag_of_isUnit_fromBlocks_zero hprod_unit).1
    have hu_lo' : IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (i, a) (eLo b).1) :=
      (isUnit_submatrix_equiv π₁ (Equiv.refl (Fin p))
        (Matrix.of fun a b ↦ (C.toMatrix * M) (i, a) (eLo b).1)).mp hu_lo
    exact isUnit_of_exists_equiv eLo hu_lo'
  · have hprod_unit : IsUnit (Cloc.toMatrix * Bnew) := Cloc.isUnit_toMatrix.mul hBnew_unit
    have hprod_form : Cloc.toMatrix * Bnew = Matrix.fromBlocks
        (Matrix.of fun a b ↦ (C.toMatrix * M) (i, π₁ a) (eLo b).1)
        (Matrix.of fun a b ↦ (C.toMatrix * M) (i, π₁ a) (eHi b).1)
        0
        (Matrix.of fun a b ↦ (C.toMatrix * M) (ip1, π₂ a) (eHi b).1) := by
      ext (a | a) (b | b)
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, ← hπ₁, hC_act]; rfl
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, ← hπ₁, hC_act]; rfl
      · exact hCloc_z a b
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, show (ip1, π₂ a) = φ (Sum.inr a) from
          (hπ₂ a).symm, hC_act]; rfl
    rw [hprod_form] at hprod_unit
    have hu_hi := (isUnit_diag_of_isUnit_fromBlocks_zero hprod_unit).2
    have hu_hi' : IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (ip1, a) (eHi b).1) :=
      (isUnit_submatrix_equiv π₂ (Equiv.refl (Fin p))
        (Matrix.of fun a b ↦ (C.toMatrix * M) (ip1, a) (eHi b).1)).mp hu_hi
    exact isUnit_of_exists_equiv eHi hu_hi'

private theorem blockStep1_round {m p d₁ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP1 : HasPairProblem1 G d₁) (r : ℕ)
    (M : Matrix (Fin m × Fin p) (Fin (m * p)) (ZMod 2))
    (L : Fin m → Finset (Fin (m * p))) (hInv : BlockInvariant3 M L) :
    ∃ C : CNOTCircuit G, C.depth ≤ d₁ ∧
      BlockInvariant3 (C.toMatrix * M) (blockStep m p r L) := by
  classical
  let boxRes : (i : Fin m) → (i.val % 2 = r % 2 ∧ i.val + 1 < m) → CNOTCircuit G :=
    fun i hi ↦ Classical.choose (blockStep1_pairBox hP1 M L hInv i hi.2)
  have hboxSpec : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m),
      (boxRes i hi).depth ≤ d₁ ∧
      (boxRes i hi).support ⊆ {v : Fin m × Fin p | v.1 = i ∨ v.1 = ⟨i.val + 1, hi.2⟩} ∧
      (∀ c, (∀ a, M (i, a) c = 0) → (∀ a, M (⟨i.val + 1, hi.2⟩, a) c = 0) →
        (∀ a, ((boxRes i hi).toMatrix * M) (i, a) c = 0) ∧
        (∀ a, ((boxRes i hi).toMatrix * M) (⟨i.val + 1, hi.2⟩, a) c = 0)) ∧
      (∀ a, ∀ c ∈ takeSmallest p (L i ∪ L ⟨i.val + 1, hi.2⟩),
        ((boxRes i hi).toMatrix * M) (⟨i.val + 1, hi.2⟩, a) c = 0) ∧
      (∀ e : Fin p ≃ takeSmallest p (L i ∪ L ⟨i.val + 1, hi.2⟩),
        IsUnit (Matrix.of fun a b : Fin p ↦ ((boxRes i hi).toMatrix * M) (i, a) (e b).1)) ∧
      (∀ e : Fin p ≃ dropSmallest p (L i ∪ L ⟨i.val + 1, hi.2⟩),
        IsUnit (Matrix.of fun a b : Fin p ↦
          ((boxRes i hi).toMatrix * M) (⟨i.val + 1, hi.2⟩, a) (e b).1)) :=
    fun i hi ↦ Classical.choose_spec (blockStep1_pairBox hP1 M L hInv i hi.2)
  obtain ⟨C, hCd, hCpair, hCout⟩ := buildBlockRoundCircuit (d := d₁) boxRes
    (fun i hi ↦ (hboxSpec i hi).1) (fun i hi ↦ (hboxSpec i hi).2.1)
  -- Helper: if `M (j, ·) c = 0` for all `j` in `b`'s pair, then `(C.toMatrix * M) (b, a) c = 0`.
  have hzero_on_pair : ∀ (b : Fin m) (a : Fin p) (c : Fin (m * p)),
      (∀ j : Fin m, (j = b ∨
          ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
            (b = k ∧ j = ⟨k.val + 1, hk.2⟩) ∨ (b = ⟨k.val + 1, hk.2⟩ ∧ j = k)) →
        ∀ a', M (j, a') c = 0) →
      (C.toMatrix * M) (b, a) c = 0 := by
    intro b a c hz
    by_cases h1 : b.val % 2 = r % 2 ∧ b.val + 1 < m
    · rw [hCpair b h1 M (b, a) c (Or.inl rfl)]
      exact ((hboxSpec b h1).2.2.1 c (hz b (Or.inl rfl))
        (hz ⟨b.val + 1, h1.2⟩ (Or.inr ⟨b, h1, Or.inl ⟨rfl, rfl⟩⟩))).1 a
    · by_cases h2 : 0 < b.val ∧ (b.val - 1) % 2 = r % 2
      · let bp : Fin m := ⟨b.val - 1, by omega⟩
        have hbp : bp.val % 2 = r % 2 ∧ bp.val + 1 < m := by dsimp [bp]; omega
        have hbeq : (⟨bp.val + 1, hbp.2⟩ : Fin m) = b := Fin.ext (by dsimp [bp]; omega)
        rw [hCpair bp hbp M (b, a) c (Or.inr hbeq.symm)]
        have hres := ((hboxSpec bp hbp).2.2.1 c
          (hz bp (Or.inr ⟨bp, hbp, Or.inr ⟨hbeq.symm, rfl⟩⟩))
          (by rw [hbeq]; exact hz b (Or.inl rfl))).2 a
        rwa [hbeq] at hres
      · rw [hCout M (b, a) c h1 h2]
        exact hz b (Or.inl rfl) a
  -- Helper: any `c ∈ blockStep m p r L a` belongs to `L a'` for `a'` in `a`'s pair.
  have hmem_src : ∀ (a : Fin m) (c : Fin (m * p)), c ∈ blockStep m p r L a →
      ∃ a' : Fin m, c ∈ L a' ∧
        (a' = a ∨ ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
          (a = k ∧ a' = ⟨k.val + 1, hk.2⟩) ∨ (a = ⟨k.val + 1, hk.2⟩ ∧ a' = k)) := by
    intro a c hc
    by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < m
    · rw [blockStep_left L a h1] at hc
      have hmem := takeSmallest_subset p (L a ∪ L ⟨a.val + 1, h1.2⟩) hc
      rcases Finset.mem_union.mp hmem with h | h
      · exact ⟨a, h, Or.inl rfl⟩
      · exact ⟨⟨a.val + 1, h1.2⟩, h, Or.inr ⟨a, h1, Or.inl ⟨rfl, rfl⟩⟩⟩
    · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
      · let ap : Fin m := ⟨a.val - 1, by omega⟩
        have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < m := by dsimp [ap]; omega
        have haeq : (⟨ap.val + 1, hap.2⟩ : Fin m) = a := Fin.ext (by dsimp [ap]; omega)
        have hbr := blockStep_right L ap hap
        rw [haeq] at hbr
        rw [hbr] at hc
        have hmem := dropSmallest_subset p (L ap ∪ L a) hc
        rcases Finset.mem_union.mp hmem with h | h
        · exact ⟨ap, h, Or.inr ⟨ap, hap, Or.inr ⟨haeq.symm, rfl⟩⟩⟩
        · exact ⟨a, h, Or.inl rfl⟩
      · rw [blockStep_fixed L a h1 h2] at hc
        exact ⟨a, hc, Or.inl rfl⟩
  -- Separation lemma for pairs in round `r`.
  have hsep_pair : ∀ (a b : Fin m), a < b →
      (∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m), a = k ∧ b = ⟨k.val + 1, hk.2⟩) ∨
      (∀ a' b' : Fin m,
        (a' = a ∨ ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
          (a = k ∧ a' = ⟨k.val + 1, hk.2⟩) ∨ (a = ⟨k.val + 1, hk.2⟩ ∧ a' = k)) →
        (b' = b ∨ ∃ (j : Fin m) (hj : j.val % 2 = r % 2 ∧ j.val + 1 < m),
          (b = j ∧ b' = ⟨j.val + 1, hj.2⟩) ∨ (b = ⟨j.val + 1, hj.2⟩ ∧ b' = j)) →
        a' < b') := by
    intro a b hab
    by_cases hsame : ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
        a = k ∧ b = ⟨k.val + 1, hk.2⟩
    · exact Or.inl hsame
    · right
      intro a' b' ha' hb'
      rw [Fin.lt_def] at hab ⊢
      by_contra hle; push Not at hle
      rcases ha' with rfl | ⟨k, hk, ⟨hak, ha'k⟩ | ⟨hak, ha'k⟩⟩ <;>
      rcases hb' with rfl | ⟨j, hj, ⟨hbj, hb'j⟩ | ⟨hbj, hb'j⟩⟩
      · omega
      · simp only [hbj, hb'j] at hle hab; omega
      · simp only [hbj, hb'j] at hle hab
        exact hsame ⟨j, hj, Fin.ext (by omega), hbj⟩
      · simp only [hak, ha'k] at hle hab
        exact hsame ⟨k, hk, hak, Fin.ext (by dsimp; omega)⟩
      · simp only [hak, ha'k, hbj, hb'j] at hle hab
        exact hsame ⟨k, hk, hak, Fin.ext (by rw [hbj]; dsimp; omega)⟩
      · simp only [hak, ha'k, hbj, hb'j] at hle hab
        exact hsame ⟨k, hk, hak, Fin.ext (by rw [hbj]; dsimp; omega)⟩
      · simp only [hak, ha'k] at hle hab; omega
      · simp only [hak, ha'k, hbj, hb'j] at hle hab; omega
      · simp only [hak, ha'k, hbj, hb'j] at hle hab; omega
  refine ⟨C, hCd, isBlockLabeling_blockStep hInv.1, ?_, ?_⟩
  · intro a b hab x c hc
    rcases hsep_pair a b hab with ⟨k, hk, hak, hbk⟩ | hsep
    · rw [hak] at hc
      rw [hbk]
      rw [blockStep_left L k hk] at hc
      rw [hCpair k hk M (⟨k.val + 1, hk.2⟩, x) c (Or.inr rfl)]
      exact (hboxSpec k hk).2.2.2.1 x c hc
    · obtain ⟨a', ha'_mem, ha'_rel⟩ := hmem_src a c hc
      exact hzero_on_pair b x c fun b' hb' x' ↦
        hInv.2.1 a' b' (hsep a' b' ha'_rel hb') x' c ha'_mem
  · intro a e
    by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < m
    · have hL' : blockStep m p r L a = takeSmallest p (L a ∪ L ⟨a.val + 1, h1.2⟩) :=
        blockStep_left L a h1
      let e' : Fin p ≃ takeSmallest p (L a ∪ L ⟨a.val + 1, h1.2⟩) :=
        e.trans (Equiv.subtypeEquivRight fun z ↦ by rw [hL'])
      have hmat : (Matrix.of fun x y : Fin p ↦ (C.toMatrix * M) (a, x) (e y).1) =
          (Matrix.of fun x y : Fin p ↦ ((boxRes a h1).toMatrix * M) (a, x) (e' y).1) := by
        ext x y
        simp only [Matrix.of_apply, e', Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
        exact hCpair a h1 M (a, x) (e y).1 (Or.inl rfl)
      rw [hmat]
      exact (hboxSpec a h1).2.2.2.2.1 e'
    · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
      · let ap : Fin m := ⟨a.val - 1, by omega⟩
        have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < m := by dsimp [ap]; omega
        have haeq : (⟨ap.val + 1, hap.2⟩ : Fin m) = a := Fin.ext (by dsimp [ap]; omega)
        have hL' : blockStep m p r L a = dropSmallest p (L ap ∪ L ⟨ap.val + 1, hap.2⟩) := by
          rw [← haeq]; exact blockStep_right L ap hap
        let e' : Fin p ≃ dropSmallest p (L ap ∪ L ⟨ap.val + 1, hap.2⟩) :=
          e.trans (Equiv.subtypeEquivRight fun z ↦ by rw [hL'])
        have hmat : (Matrix.of fun x y : Fin p ↦ (C.toMatrix * M) (a, x) (e y).1) =
            (Matrix.of fun x y : Fin p ↦
              ((boxRes ap hap).toMatrix * M) (⟨ap.val + 1, hap.2⟩, x) (e' y).1) := by
          ext x y
          simp only [Matrix.of_apply, e', Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
          rw [hCpair ap hap M (a, x) (e y).1 (Or.inr haeq.symm), haeq]
        rw [hmat]
        exact (hboxSpec ap hap).2.2.2.2.2 e'
      · have hL' : blockStep m p r L a = L a := blockStep_fixed L a h1 h2
        let e' : Fin p ≃ L a := e.trans (Equiv.subtypeEquivRight fun z ↦ by rw [hL'])
        have hmat : (Matrix.of fun x y : Fin p ↦ (C.toMatrix * M) (a, x) (e y).1) =
            (Matrix.of fun x y : Fin p ↦ M (a, x) (e' y).1) := by
          ext x y
          simp only [Matrix.of_apply, e', Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
          exact hCout M (a, x) (e y).1 h1 h2
        rw [hmat]
        exact hInv.2.2 a e'

private theorem blockStep1_steps {m p d₁ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP1 : HasPairProblem1 G d₁)
    (M : Matrix (Fin m × Fin p) (Fin (m * p)) (ZMod 2))
    (L : Fin m → Finset (Fin (m * p))) (hInv : BlockInvariant3 M L) :
    ∀ k : ℕ, ∃ C : CNOTCircuit G, C.depth ≤ k * d₁ ∧
      BlockInvariant3 (C.toMatrix * M) (blockSortSteps m p L k)
  | 0 => ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty],
      by rw [CNOTCircuit.toMatrix_empty, Matrix.one_mul, blockSortSteps_zero]; exact hInv⟩
  | k + 1 => by
    obtain ⟨C₁, hd₁, hInv₁⟩ := blockStep1_steps hP1 M L hInv k
    obtain ⟨C₂, hd₂, hInv₂⟩ :=
      blockStep1_round hP1 k (C₁.toMatrix * M) (blockSortSteps m p L k) hInv₁
    refine ⟨C₁.append C₂, ?_, ?_⟩
    · rw [CNOTCircuit.depth_append, Nat.succ_mul]; omega
    · rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, blockSortSteps_succ]
      exact hInv₂

/-- **Step 1 of the block algorithm (`main.tex:430-488`)**: any invertible `A` on `Fin m × Fin p`
can be reduced in depth `≤ m * d₁` to a block north-west triangular matrix. -/
theorem blockStep1_to_blockNWTriangular {m p d₁ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP1 : HasPairProblem1 G d₁) (A : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2))
    (hA : IsUnit A) :
    ∃ C : CNOTCircuit G, C.depth ≤ m * d₁ ∧ IsBlockNWTriangular (C.toMatrix * A) := by
  let Aflat : Matrix (Fin (m * p)) (Fin (m * p)) (ZMod 2) :=
    A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hAflat : IsUnit Aflat :=
    (isUnit_submatrix_equiv finProdFinEquiv.symm finProdFinEquiv.symm A).mpr hA
  obtain ⟨U, W, π, hU, hW, hAflat_eq⟩ := exists_upw_decomposition Aflat hAflat
  let L₀ : Fin m → Finset (Fin (m * p)) :=
    fun i ↦ Finset.univ.image fun a : Fin p ↦ π (finProdFinEquiv (i, a))
  obtain ⟨C, hd, hInv⟩ := blockStep1_steps hP1 ((U * permMatrix π).submatrix finProdFinEquiv id)
    L₀ (blockInvariant3_init hU π) m
  have hU' : IsBlockUpperTriangular
      ((C.toMatrix * (U * permMatrix π).submatrix finProdFinEquiv id).submatrix id
        finProdFinEquiv) :=
    isBlockUpperTriangular_of_blockInvariant3_sorted hInv (fun i ↦ by
      rw [← blockSort_eq]
      exact blockSort_eq_blockFinset (blockInvariant3_init hU π).1 i)
  have hWblk : IsBlockNWTriangular (W.submatrix finProdFinEquiv finProdFinEquiv) :=
    isBlockNWTriangular_of_unitNWTriangular hW
  have hA_fac : A = ((U * permMatrix π).submatrix finProdFinEquiv finProdFinEquiv) *
      (W.submatrix finProdFinEquiv finProdFinEquiv) := by
    ext x y
    have h := congrFun (congrFun hAflat_eq (finProdFinEquiv x)) (finProdFinEquiv y)
    simp only [Aflat, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
    rw [h, Matrix.mul_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp finProdFinEquiv _).symm
  have hsub_mul : (C.toMatrix * (U * permMatrix π).submatrix finProdFinEquiv id).submatrix id
      finProdFinEquiv =
      C.toMatrix * (U * permMatrix π).submatrix finProdFinEquiv finProdFinEquiv := by
    ext x y; simp [Matrix.mul_apply]
  rw [hsub_mul] at hU'
  refine ⟨C, hd, ?_⟩
  rw [hA_fac, ← Matrix.mul_assoc]
  exact isBlockNWTriangular_mul_left hU' hWblk

/-! ## Step 2: Block Sorting from Block North-West Triangular to Block Diagonal -/

private theorem blockStep2_pairBox {m p d₂ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP2 : HasPairProblem2 G d₂)
    (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2))
    (ℓ : Fin m → Fin m) (hInv : BlockInvariant4 M ℓ)
    (i : Fin m) (hi : i.val + 1 < m) (_hswap : ℓ ⟨i.val + 1, hi⟩ < ℓ i) :
    ∃ C : CNOTCircuit G, C.depth ≤ d₂ ∧
      C.support ⊆ {v : Fin m × Fin p | v.1 = i ∨ v.1 = ⟨i.val + 1, hi⟩} ∧
      (∀ (c : Fin m × Fin p), (∀ a, M (⟨i.val + 1, hi⟩, a) c = 0) →
        ∀ a, (C.toMatrix * M) (i, a) c = 0) ∧
      (∀ (c : Fin m × Fin p), (∀ a, M (i, a) c = 0) → (∀ a, M (⟨i.val + 1, hi⟩, a) c = 0) →
        ∀ a, (C.toMatrix * M) (⟨i.val + 1, hi⟩, a) c = 0) ∧
      (∀ a b : Fin p, (C.toMatrix * M) (i, a) (ℓ i, b) = 0) ∧
      (∀ a b : Fin p, (C.toMatrix * M) (⟨i.val + 1, hi⟩, a) (ℓ ⟨i.val + 1, hi⟩, b) = 0) ∧
      IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (i, a) (ℓ ⟨i.val + 1, hi⟩, b)) ∧
      IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (⟨i.val + 1, hi⟩, a) (ℓ i, b)) := by
  let ip1 : Fin m := ⟨i.val + 1, hi⟩
  have hlt_i : i < ip1 := by rw [Fin.lt_def]; dsimp [ip1]; omega
  obtain ⟨H, φ, hφ_inj, hφ_l, hφ_r, hsol⟩ := hP2 i hi
  obtain ⟨π₁, π₂, hπ₁, hπ₂⟩ := pairEmb_bijections φ hφ_inj hφ_l hφ_r
  let A₁ : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a b ↦ M (i, π₁ a) (ℓ ip1, b)
  let A₃ : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a b ↦ M (i, π₁ a) (ℓ i, b)
  let A₂ : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun a b ↦ M (ip1, π₂ a) (ℓ ip1, b)
  have hA₂_unit : IsUnit A₂ :=
    (isUnit_submatrix_equiv π₂ (Equiv.refl (Fin p))
      (Matrix.of fun a b ↦ M (ip1, a) (ℓ ip1, b))).mpr (hInv.2.2.2 ip1)
  have hA₃_unit : IsUnit A₃ :=
    (isUnit_submatrix_equiv π₁ (Equiv.refl (Fin p))
      (Matrix.of fun a b ↦ M (i, a) (ℓ i, b))).mpr (hInv.2.2.2 i)
  rw [solvesProblem2_iff] at hsol
  obtain ⟨Cloc, hCloc_d, htr, hbl⟩ := hsol A₁ A₂ A₃ hA₂_unit hA₃_unit
  have hC11_zero : ∀ a c : Fin p, Cloc.toMatrix (Sum.inl a) (Sum.inl c) = 0 :=
    top_left_zero_of_fromBlocks_mul hA₃_unit htr
  let C : CNOTCircuit G := Cloc.mapHom φ hφ_inj
  have hC_act : ∀ x c, (C.toMatrix * M) (φ x) c = (Cloc.toMatrix * M.submatrix φ id) x c :=
    fun x c ↦ CNOTCircuit.mapHom_toMatrix_mul_apply_image φ hφ_inj Cloc M x c
  -- Relate `Cloc.toMatrix * fromBlocks A₁ A₃ A₂ 0` to `C.toMatrix * M` on the 4 blocks.
  let colP : Fin p ⊕ Fin p → Fin m × Fin p :=
    Sum.elim (fun b ↦ (ℓ ip1, b)) (fun b ↦ (ℓ i, b))
  have hsub_eq : M.submatrix φ colP = Matrix.fromBlocks A₁ A₃ A₂ 0 := by
    ext (a | a) (b | b)
    · simp [colP, A₁, hπ₁]
    · simp [colP, A₃, hπ₁]
    · simp [colP, A₂, hπ₂, ip1]
    · simp only [Matrix.submatrix_apply, hπ₂, colP, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply]
      exact hInv.2.1 i ip1 hlt_i (π₂ a) b
  have hprod_apply : ∀ x y,
      (C.toMatrix * M) (φ x) (colP y) = (Cloc.toMatrix * Matrix.fromBlocks A₁ A₃ A₂ 0) x y := by
    intro x y
    rw [hC_act, ← hsub_eq, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hprod_unit : IsUnit (Cloc.toMatrix * Matrix.fromBlocks A₁ A₃ A₂ 0) :=
    Cloc.isUnit_toMatrix.mul (isUnit_fromBlocks_offDiag A₁ hA₂_unit hA₃_unit)
  have hprod_diag : Cloc.toMatrix * Matrix.fromBlocks A₁ A₃ A₂ 0 = Matrix.fromBlocks
      (Matrix.of fun a b ↦ (C.toMatrix * M) (i, π₁ a) (ℓ ip1, b))
      0
      0
      (Matrix.of fun a b ↦ (C.toMatrix * M) (ip1, π₂ a) (ℓ i, b)) := by
    ext (a | a) (b | b)
    · rw [← hprod_apply (Sum.inl a) (Sum.inl b)]; simp [hπ₁, colP]
    · simpa using htr a b
    · simpa using hbl a b
    · rw [← hprod_apply (Sum.inr a) (Sum.inr b)]; simp [hπ₂, colP, ip1]
  rw [hprod_diag] at hprod_unit
  have hdiag_units := isUnit_diag_of_isUnit_fromBlocks_zero hprod_unit
  refine ⟨C, by simpa [C, CNOTCircuit.depth_mapHom] using hCloc_d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (CNOTCircuit.support_mapHom_subset_range φ hφ_inj Cloc).trans ?_
    rintro _ ⟨a | a, rfl⟩
    · exact Or.inl (hφ_l a)
    · exact Or.inr (hφ_r a)
  · intro c h1 a
    have ha : (i, a) = φ (Sum.inl (π₁.symm a)) := by rw [hπ₁]; simp
    rw [ha, hC_act, Matrix.mul_apply, Fintype.sum_sum_type]
    have hs1 : ∑ k : Fin p, Cloc.toMatrix (Sum.inl (π₁.symm a)) (Sum.inl k) *
        (M.submatrix φ id) (Sum.inl k) c = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hC11_zero _ k, zero_mul]
    have hs2 : ∑ k : Fin p, Cloc.toMatrix (Sum.inl (π₁.symm a)) (Sum.inr k) *
        (M.submatrix φ id) (Sum.inr k) c = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hπ₂, h1 (π₂ k)]
    rw [hs1, hs2, add_zero]
  · intro c h0 h1 a
    have ha : (ip1, a) = φ (Sum.inr (π₂.symm a)) := by rw [hπ₂]; simp [ip1]
    rw [ha, hC_act, Matrix.mul_apply, Fintype.sum_sum_type]
    have hs1 : ∑ k : Fin p, Cloc.toMatrix (Sum.inr (π₂.symm a)) (Sum.inl k) *
        (M.submatrix φ id) (Sum.inl k) c = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hπ₁, h0 (π₁ k)]
    have hs2 : ∑ k : Fin p, Cloc.toMatrix (Sum.inr (π₂.symm a)) (Sum.inr k) *
        (M.submatrix φ id) (Sum.inr k) c = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hπ₂, h1 (π₂ k)]
    rw [hs1, hs2, add_zero]
  · intro a b
    have ha : (i, a) = φ (Sum.inl (π₁.symm a)) := by rw [hπ₁]; simp
    rw [ha]
    simpa [colP] using (hprod_apply (Sum.inl (π₁.symm a)) (Sum.inr b)).trans (htr (π₁.symm a) b)
  · intro a b
    have ha : (ip1, a) = φ (Sum.inr (π₂.symm a)) := by rw [hπ₂]; simp [ip1]
    rw [ha]
    simpa [colP] using (hprod_apply (Sum.inr (π₂.symm a)) (Sum.inl b)).trans (hbl (π₂.symm a) b)
  · exact (isUnit_submatrix_equiv π₁ (Equiv.refl (Fin p))
      (Matrix.of fun a b ↦ (C.toMatrix * M) (i, a) (ℓ ip1, b))).mp hdiag_units.1
  · exact (isUnit_submatrix_equiv π₂ (Equiv.refl (Fin p))
      (Matrix.of fun a b ↦ (C.toMatrix * M) (ip1, a) (ℓ i, b))).mp hdiag_units.2

private theorem blockStep2_round {m p d₂ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP2 : HasPairProblem2 G d₂) (r : ℕ)
    (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2))
    (ℓ : Fin m → Fin m) (hInv : BlockInvariant4 M ℓ) :
    ∃ C : CNOTCircuit G, C.depth ≤ d₂ ∧
      BlockInvariant4 (C.toMatrix * M) (permStep m r ℓ) := by
  classical
  let boxRes : (i : Fin m) → (i.val % 2 = r % 2 ∧ i.val + 1 < m) → CNOTCircuit G :=
    fun i hi ↦
      if hswap : ℓ ⟨i.val + 1, hi.2⟩ < ℓ i then
        Classical.choose (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap)
      else CNOTCircuit.empty
  have hdepth : ∀ i hi, (boxRes i hi).depth ≤ d₂ := by
    intro i hi; dsimp only [boxRes]; split_ifs with hswap
    · exact (Classical.choose_spec (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap)).1
    · simp [CNOTCircuit.depth_empty]
  have hsupp : ∀ i hi, (boxRes i hi).support ⊆
      {v : Fin m × Fin p | v.1 = i ∨ v.1 = ⟨i.val + 1, hi.2⟩} := by
    intro i hi; dsimp only [boxRes]; split_ifs with hswap
    · exact (Classical.choose_spec (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap)).2.1
    · simp [CNOTCircuit.support_empty]
  obtain ⟨C, hCd, hCpair, hCout⟩ := buildBlockRoundCircuit (d := d₂) boxRes hdepth hsupp
  -- Pairwise zero preservation:
  have hzero_pair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m) (c : Fin m × Fin p),
      (∀ a, M (i, a) c = 0) → (∀ a, M (⟨i.val + 1, hi.2⟩, a) c = 0) →
      (∀ a, (C.toMatrix * M) (i, a) c = 0) ∧
      (∀ a, (C.toMatrix * M) (⟨i.val + 1, hi.2⟩, a) c = 0) := by
    intro i hi c h0 h1
    constructor
    · intro a
      rw [hCpair i hi M (i, a) c (Or.inl rfl)]
      dsimp only [boxRes]
      split_ifs with hswap
      · exact (Classical.choose_spec (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap)).2.2.1 c h1 a
      · simp [CNOTCircuit.toMatrix_empty, h0 a]
    · intro a
      rw [hCpair i hi M (⟨i.val + 1, hi.2⟩, a) c (Or.inr rfl)]
      dsimp only [boxRes]
      split_ifs with hswap
      · exact (Classical.choose_spec (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap)).2.2.2.1
          c h0 h1 a
      · simp [CNOTCircuit.toMatrix_empty, h1 a]
  -- Pair own-columns properties:
  have hpair_own : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < m),
      (∀ a b, (C.toMatrix * M) (⟨i.val + 1, hi.2⟩, a) (permStep m r ℓ i, b) = 0) ∧
      (∀ a b, (C.toMatrix * M) (i, a) (permStep m r ℓ ⟨i.val + 1, hi.2⟩, b) = 0) ∧
      IsUnit (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (i, a) (permStep m r ℓ i, b)) ∧
      IsUnit (Matrix.of fun a b : Fin p ↦
        (C.toMatrix * M) (⟨i.val + 1, hi.2⟩, a) (permStep m r ℓ ⟨i.val + 1, hi.2⟩, b)) := by
    intro i hi
    have hlt_i : i < ⟨i.val + 1, hi.2⟩ := by rw [Fin.lt_def]; dsimp; omega
    rw [permStep_left ℓ i hi, permStep_right ℓ i hi]
    by_cases hswap : ℓ ⟨i.val + 1, hi.2⟩ < ℓ i
    · rw [min_eq_right (le_of_lt hswap), max_eq_left (le_of_lt hswap)]
      have hspec := Classical.choose_spec (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap)
      have hbox_eq : boxRes i hi =
          Classical.choose (blockStep2_pairBox hP2 M ℓ hInv i hi.2 hswap) := by
        dsimp only [boxRes]; exact dite_eq_left hswap
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, ?_, ?_⟩
      · rw [hCpair i hi M (⟨i.val + 1, hi.2⟩, a) _ (Or.inr rfl), hbox_eq]
        exact hspec.2.2.2.2.2.1 a b
      · rw [hCpair i hi M (i, a) _ (Or.inl rfl), hbox_eq]
        exact hspec.2.2.2.2.1 a b
      · have hmat : (Matrix.of fun a b : Fin p ↦
            (C.toMatrix * M) (i, a) (ℓ ⟨i.val + 1, hi.2⟩, b)) =
            (Matrix.of fun a b : Fin p ↦
              ((boxRes i hi).toMatrix * M) (i, a) (ℓ ⟨i.val + 1, hi.2⟩, b)) := by
          ext a b; exact hCpair i hi M (i, a) _ (Or.inl rfl)
        rw [hmat, hbox_eq]; exact hspec.2.2.2.2.2.2.1
      · have hmat : (Matrix.of fun a b : Fin p ↦
            (C.toMatrix * M) (⟨i.val + 1, hi.2⟩, a) (ℓ i, b)) =
            (Matrix.of fun a b : Fin p ↦
              ((boxRes i hi).toMatrix * M) (⟨i.val + 1, hi.2⟩, a) (ℓ i, b)) := by
          ext a b; exact hCpair i hi M (⟨i.val + 1, hi.2⟩, a) _ (Or.inr rfl)
        rw [hmat, hbox_eq]; exact hspec.2.2.2.2.2.2.2
    · have hlt_lbl : ℓ i < ℓ ⟨i.val + 1, hi.2⟩ := lt_of_le_of_ne (le_of_not_gt hswap)
        (fun heq ↦ by have hv := congrArg Fin.val (hInv.1.1 heq); dsimp at hv; omega)
      rw [min_eq_left (le_of_lt hlt_lbl), max_eq_right (le_of_lt hlt_lbl)]
      have hbox_eq : boxRes i hi = CNOTCircuit.empty := by
        dsimp only [boxRes]; exact dite_eq_right (fun hc ↦ absurd hc hswap)
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, ?_, ?_⟩
      · rw [hCpair i hi M (⟨i.val + 1, hi.2⟩, a) _ (Or.inr rfl), hbox_eq]
        simp only [CNOTCircuit.toMatrix_empty, one_mul]
        exact hInv.2.1 i ⟨i.val + 1, hi.2⟩ hlt_i a b
      · rw [hCpair i hi M (i, a) _ (Or.inl rfl), hbox_eq]
        simp only [CNOTCircuit.toMatrix_empty, one_mul]
        exact hInv.2.2.1 ⟨i.val + 1, hi.2⟩ i hlt_i hlt_lbl a b
      · have hmat : (Matrix.of fun a b : Fin p ↦ (C.toMatrix * M) (i, a) (ℓ i, b)) =
            (Matrix.of fun a b : Fin p ↦ M (i, a) (ℓ i, b)) := by
          ext a b
          rw [Matrix.of_apply, Matrix.of_apply, hCpair i hi M (i, a) _ (Or.inl rfl), hbox_eq]
          simp [CNOTCircuit.toMatrix_empty]
        rw [hmat]; exact hInv.2.2.2 i
      · have hmat : (Matrix.of fun a b : Fin p ↦
            (C.toMatrix * M) (⟨i.val + 1, hi.2⟩, a) (ℓ ⟨i.val + 1, hi.2⟩, b)) =
            (Matrix.of fun a b : Fin p ↦ M (⟨i.val + 1, hi.2⟩, a) (ℓ ⟨i.val + 1, hi.2⟩, b)) := by
          ext a b
          rw [Matrix.of_apply, Matrix.of_apply,
              hCpair i hi M (⟨i.val + 1, hi.2⟩, a) _ (Or.inr rfl), hbox_eq]
          simp [CNOTCircuit.toMatrix_empty]
        rw [hmat]; exact hInv.2.2.2 ⟨i.val + 1, hi.2⟩
  -- Source of `permStep m r ℓ a` and pair separation:
  have hsrc : ∀ a : Fin m, ∃ a' : Fin m, permStep m r ℓ a = ℓ a' ∧
      (a' = a ∨ ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
        (a = k ∧ a' = ⟨k.val + 1, hk.2⟩) ∨ (a = ⟨k.val + 1, hk.2⟩ ∧ a' = k)) := by
    intro a
    by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < m
    · rw [permStep_left ℓ a h1]
      rcases min_choice (ℓ a) (ℓ ⟨a.val + 1, h1.2⟩) with h | h
      · exact ⟨a, h, Or.inl rfl⟩
      · exact ⟨⟨a.val + 1, h1.2⟩, h, Or.inr ⟨a, h1, Or.inl ⟨rfl, rfl⟩⟩⟩
    · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
      · let ap : Fin m := ⟨a.val - 1, by omega⟩
        have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < m := by dsimp [ap]; omega
        have haeq : (⟨ap.val + 1, hap.2⟩ : Fin m) = a := Fin.ext (by dsimp [ap]; omega)
        have hpr := permStep_right ℓ ap hap
        rw [haeq] at hpr; rw [hpr]
        rcases max_choice (ℓ ap) (ℓ a) with h | h
        · exact ⟨ap, h, Or.inr ⟨ap, hap, Or.inr ⟨haeq.symm, rfl⟩⟩⟩
        · exact ⟨a, h, Or.inl rfl⟩
      · exact ⟨a, permStep_fixed ℓ a h1 h2, Or.inl rfl⟩
  have hsep_pair : ∀ (a b : Fin m), a < b →
      (∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m), a = k ∧ b = ⟨k.val + 1, hk.2⟩) ∨
      (∀ a' b' : Fin m,
        (a' = a ∨ ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
          (a = k ∧ a' = ⟨k.val + 1, hk.2⟩) ∨ (a = ⟨k.val + 1, hk.2⟩ ∧ a' = k)) →
        (b' = b ∨ ∃ (j : Fin m) (hj : j.val % 2 = r % 2 ∧ j.val + 1 < m),
          (b = j ∧ b' = ⟨j.val + 1, hj.2⟩) ∨ (b = ⟨j.val + 1, hj.2⟩ ∧ b' = j)) →
        a' < b') := by
    intro a b hab
    by_cases hsame : ∃ (k : Fin m) (hk : k.val % 2 = r % 2 ∧ k.val + 1 < m),
        a = k ∧ b = ⟨k.val + 1, hk.2⟩
    · exact Or.inl hsame
    · right
      intro a' b' ha' hb'
      rw [Fin.lt_def] at hab ⊢
      by_contra hle; push Not at hle
      rcases ha' with rfl | ⟨k, hk, ⟨hak, ha'k⟩ | ⟨hak, ha'k⟩⟩ <;>
      rcases hb' with rfl | ⟨j, hj, ⟨hbj, hb'j⟩ | ⟨hbj, hb'j⟩⟩
      · omega
      · simp only [hbj, hb'j] at hle hab; omega
      · simp only [hbj, hb'j] at hle hab
        exact hsame ⟨j, hj, Fin.ext (by omega), hbj⟩
      · simp only [hak, ha'k] at hle hab
        exact hsame ⟨k, hk, hak, Fin.ext (by dsimp; omega)⟩
      · simp only [hak, ha'k, hbj, hb'j] at hle hab
        exact hsame ⟨k, hk, hak, Fin.ext (by rw [hbj]; dsimp; omega)⟩
      · simp only [hak, ha'k, hbj, hb'j] at hle hab
        exact hsame ⟨k, hk, hak, Fin.ext (by rw [hbj]; dsimp; omega)⟩
      · simp only [hak, ha'k] at hle hab; omega
      · simp only [hak, ha'k, hbj, hb'j] at hle hab; omega
      · simp only [hak, ha'k, hbj, hb'j] at hle hab; omega
  refine ⟨C, hCd, permStep_bijective hInv.1, ?_, ?_, ?_⟩
  · intro a b hab x y
    rcases hsep_pair a b hab with ⟨k, hk, hak, hbk⟩ | hsep
    · rw [hak, hbk]; exact (hpair_own k hk).1 x y
    · obtain ⟨a', ha'_eq, ha'_rel⟩ := hsrc a
      rw [ha'_eq]
      by_cases h1 : b.val % 2 = r % 2 ∧ b.val + 1 < m
      · exact (hzero_pair b h1 (ℓ a', y)
          (fun x' ↦ hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl)) x' y)
          (fun x' ↦ hInv.2.1 a' ⟨b.val + 1, h1.2⟩
            (hsep a' ⟨b.val + 1, h1.2⟩ ha'_rel (Or.inr ⟨b, h1, Or.inl ⟨rfl, rfl⟩⟩)) x' y)).1 x
      · by_cases h2 : 0 < b.val ∧ (b.val - 1) % 2 = r % 2
        · let bp : Fin m := ⟨b.val - 1, by omega⟩
          have hbp : bp.val % 2 = r % 2 ∧ bp.val + 1 < m := by dsimp [bp]; omega
          have hbeq : (⟨bp.val + 1, hbp.2⟩ : Fin m) = b := Fin.ext (by dsimp [bp]; omega)
          have hres := (hzero_pair bp hbp (ℓ a', y)
            (fun x' ↦ hInv.2.1 a' bp
              (hsep a' bp ha'_rel (Or.inr ⟨bp, hbp, Or.inr ⟨hbeq.symm, rfl⟩⟩)) x' y)
            (fun x' ↦ by rw [hbeq]; exact hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl)) x' y)).2 x
          rwa [hbeq] at hres
        · rw [hCout M (b, x) (ℓ a', y) h1 h2]
          exact hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl)) x y
  · intro a b hba hlt x y
    rcases hsep_pair b a hba with ⟨k, hk, hbk, hak⟩ | hsep
    · rw [hbk, hak]; exact (hpair_own k hk).2.1 x y
    · obtain ⟨a', ha'_eq, ha'_rel⟩ := hsrc a
      rw [ha'_eq] at hlt ⊢
      by_cases h1 : b.val % 2 = r % 2 ∧ b.val + 1 < m
      · let bp1 : Fin m := ⟨b.val + 1, h1.2⟩
        have hlt_ba' := hsep b a' (Or.inl rfl) ha'_rel
        have hlt_bp1a' := hsep bp1 a' (Or.inr ⟨b, h1, Or.inl ⟨rfl, rfl⟩⟩) ha'_rel
        rw [permStep_left ℓ b h1] at hlt
        rw [hCpair b h1 M (b, x) (ℓ a', y) (Or.inl rfl)]
        dsimp only [boxRes]
        by_cases hswap : ℓ bp1 < ℓ b
        · rw [min_eq_right (le_of_lt hswap)] at hlt
          rw [dite_eq_left hswap]
          exact (Classical.choose_spec (blockStep2_pairBox hP2 M ℓ hInv b h1.2 hswap)).2.2.1
            (ℓ a', y) (fun x' ↦ hInv.2.2.1 a' bp1 hlt_bp1a' hlt x' y) x
        · rw [min_eq_left (le_of_not_gt hswap)] at hlt
          rw [dite_eq_right (fun hc ↦ absurd hc hswap)]
          simp only [CNOTCircuit.toMatrix_empty, one_mul]
          exact hInv.2.2.1 a' b hlt_ba' hlt x y
      · by_cases h2 : 0 < b.val ∧ (b.val - 1) % 2 = r % 2
        · let bp : Fin m := ⟨b.val - 1, by omega⟩
          have hbp : bp.val % 2 = r % 2 ∧ bp.val + 1 < m := by dsimp [bp]; omega
          have hbeq : (⟨bp.val + 1, hbp.2⟩ : Fin m) = b := Fin.ext (by dsimp [bp]; omega)
          have hpr := permStep_right ℓ bp hbp
          rw [hbeq] at hpr; rw [hpr] at hlt
          have hres := (hzero_pair bp hbp (ℓ a', y)
            (fun x' ↦ hInv.2.2.1 a' bp
              (hsep bp a' (Or.inr ⟨bp, hbp, Or.inr ⟨hbeq.symm, rfl⟩⟩) ha'_rel)
              (lt_of_le_of_lt (le_max_left _ _) hlt) x' y)
            (fun x' ↦ by
              rw [hbeq]
              exact hInv.2.2.1 a' b (hsep b a' (Or.inl rfl) ha'_rel)
                (lt_of_le_of_lt (le_max_right _ _) hlt) x' y)).2 x
          rwa [hbeq] at hres
        · rw [permStep_fixed ℓ b h1 h2] at hlt
          rw [hCout M (b, x) (ℓ a', y) h1 h2]
          exact hInv.2.2.1 a' b (hsep b a' (Or.inl rfl) ha'_rel) hlt x y
  · intro a
    by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < m
    · exact (hpair_own a h1).2.2.1
    · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
      · let ap : Fin m := ⟨a.val - 1, by omega⟩
        have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < m := by dsimp [ap]; omega
        have haeq : (⟨ap.val + 1, hap.2⟩ : Fin m) = a := Fin.ext (by dsimp [ap]; omega)
        have hres := (hpair_own ap hap).2.2.2
        rwa [haeq] at hres
      · rw [permStep_fixed ℓ a h1 h2]
        have hmat : (Matrix.of fun x y : Fin p ↦ (C.toMatrix * M) (a, x) (ℓ a, y)) =
            (Matrix.of fun x y : Fin p ↦ M (a, x) (ℓ a, y)) := by
          ext x y; exact hCout M (a, x) (ℓ a, y) h1 h2
        rw [hmat]; exact hInv.2.2.2 a

private theorem blockStep2_steps {m p d₂ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP2 : HasPairProblem2 G d₂)
    (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2))
    (ℓ : Fin m → Fin m) (hInv : BlockInvariant4 M ℓ) :
    ∀ k : ℕ, ∃ C : CNOTCircuit G, C.depth ≤ k * d₂ ∧
      BlockInvariant4 (C.toMatrix * M) (permSortSteps m ℓ k)
  | 0 => ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty],
      by rw [CNOTCircuit.toMatrix_empty, one_mul, permSortSteps_zero]; exact hInv⟩
  | k + 1 => by
    obtain ⟨C₁, hd₁, hInv₁⟩ := blockStep2_steps hP2 M ℓ hInv k
    obtain ⟨C₂, hd₂, hInv₂⟩ :=
      blockStep2_round hP2 k (C₁.toMatrix * M) (permSortSteps m ℓ k) hInv₁
    refine ⟨C₁.append C₂, ?_, ?_⟩
    · rw [CNOTCircuit.depth_append, Nat.succ_mul]; omega
    · rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, permSortSteps_succ]
      exact hInv₂

/-- **Step 2 of the block algorithm (`main.tex:489-546`)**: any block north-west triangular matrix
on `Fin m × Fin p` is reduced to block diagonal form in depth `≤ m * d₂`. -/
theorem blockStep2_to_blockDiagonal {m p d₂ : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP2 : HasPairProblem2 G d₂)
    {W : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} (hW : IsBlockNWTriangular W) :
    ∃ C : CNOTCircuit G, C.depth ≤ m * d₂ ∧ IsBlockDiagonal (C.toMatrix * W) := by
  obtain ⟨C, hd, hInv⟩ := blockStep2_steps hP2 W Fin.rev (blockInvariant4_init hW) m
  exact ⟨C, hd, isBlockDiagonal_of_blockInvariant4_id hInv (fun i ↦ by
    rw [← permSort_eq]; exact permSort_eq_id Fin.revPerm.bijective i)⟩

/-! ## Step 3: Parallel Single-Block Synthesis & Master Formula (`main.tex:588`) -/

/-- Execute arbitrary per-block invertible matrices `T i ∈ GL_p(F_2)` in parallel on each block
`i : Fin m` in depth `≤ dStar`. -/
theorem parallelBlockOps {m p dStar : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP3 : HasBlockProblem3 G dStar)
    (T : Fin m → Matrix (Fin p) (Fin p) (ZMod 2)) (hT : ∀ i, IsUnit (T i)) :
    ∃ C : CNOTCircuit G, C.depth ≤ dStar ∧
      ∀ (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (i : Fin m) (a : Fin p)
        (c : Fin m × Fin p),
        (C.toMatrix * M) (i, a) c = ∑ b : Fin p, T i a b * M (i, b) c := by
  classical
  have hblk : ∀ i : Fin m, ∃ C : CNOTCircuit G, C.depth ≤ dStar ∧
      C.support ⊆ {v : Fin m × Fin p | v.1 = i} ∧
      ∀ (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (a : Fin p) (c : Fin m × Fin p),
        (C.toMatrix * M) (i, a) c = ∑ b : Fin p, T i a b * M (i, b) c := by
    intro i
    obtain ⟨H, ψ, hψ_inj, hψ_fst, hsol⟩ := hP3 i
    have hinj_snd : Function.Injective (fun a : Fin p ↦ (ψ a).2) := fun a b h ↦
      hψ_inj (Prod.ext ((hψ_fst a).trans (hψ_fst b).symm) h)
    let π : Equiv.Perm (Fin p) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj_snd)
    have hψ_eq : ∀ a, ψ a = (i, π a) := fun a ↦ Prod.ext (hψ_fst a) rfl
    let Tloc : Matrix (Fin p) (Fin p) (ZMod 2) := (T i).submatrix π π
    have hTloc : IsUnit Tloc := (isUnit_submatrix_equiv π π (T i)).mpr (hT i)
    rw [solvesProblem3_iff] at hsol
    obtain ⟨Cloc, hCloc_d, hCloc_m⟩ := synthesizes_iff.mp (hsol Tloc hTloc)
    refine ⟨Cloc.mapHom ψ hψ_inj, by simpa [CNOTCircuit.depth_mapHom] using hCloc_d, ?_, ?_⟩
    · refine (CNOTCircuit.support_mapHom_subset_range ψ hψ_inj Cloc).trans ?_
      rintro _ ⟨a, rfl⟩; exact hψ_fst a
    · intro M a c
      have ha : (i, a) = ψ (π.symm a) := by rw [hψ_eq]; simp
      rw [ha, CNOTCircuit.mapHom_toMatrix_mul_apply_image, hCloc_m, Matrix.mul_apply]
      rw [← Equiv.sum_comp π.symm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Tloc, hψ_eq]
  let blockC : Fin m → CNOTCircuit G := fun i ↦ Classical.choose (hblk i)
  have hblockSpec : ∀ i, (blockC i).depth ≤ dStar ∧
      (blockC i).support ⊆ {v : Fin m × Fin p | v.1 = i} ∧
      ∀ (M : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (a : Fin p) (c : Fin m × Fin p),
        ((blockC i).toMatrix * M) (i, a) c = ∑ b : Fin p, T i a b * M (i, b) c :=
    fun i ↦ Classical.choose_spec (hblk i)
  let Cs : List (CNOTCircuit G) := (List.finRange m).map blockC
  have hpd : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support) := by
    have hnodup : (List.finRange m).Pairwise (· ≠ ·) := List.nodup_finRange m
    rw [List.pairwise_map]
    refine hnodup.imp_of_mem fun {i j} _ _ hij ↦ ?_
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact hij (((hblockSpec i).2.1 hv1).symm.trans ((hblockSpec j).2.1 hv2))
  refine ⟨CNOTCircuit.parallelList Cs hpd, ?_, ?_⟩
  · refine CNOTCircuit.depth_parallelList_le Cs hpd dStar fun C hC ↦ ?_
    simp only [Cs, List.mem_map] at hC; rcases hC with ⟨i, _, rfl⟩; exact (hblockSpec i).1
  · intro M i a c
    have hC0 : blockC i ∈ Cs := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    rw [CNOTCircuit.toMatrix_parallelList_mul_apply_of_mem Cs hpd M hC0 c]
    · exact (hblockSpec i).2.2 M a c
    · intro C hC hne hmem
      simp only [Cs, List.mem_map] at hC; rcases hC with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
      exact hij ((hblockSpec j).2.1 hmem)

/-- **Step 3 of the block algorithm (`main.tex:547-550`)**: any block diagonal matrix is reduced
to the identity in parallel in depth `≤ dStar`. -/
theorem blockStep3_of_blockDiagonal {m p dStar : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP3 : HasBlockProblem3 G dStar)
    {D : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)} (hD : IsBlockDiagonal D) :
    ∃ C : CNOTCircuit G, C.depth ≤ dStar ∧ C.toMatrix * D = 1 := by
  classical
  rw [isBlockDiagonal_iff] at hD
  let Dinv : Fin m → Matrix (Fin p) (Fin p) (ZMod 2) := fun i ↦ (hD.2 i).unit.inv
  have hDinv_unit : ∀ i, IsUnit (Dinv i) := fun i ↦ ⟨(hD.2 i).unit⁻¹, rfl⟩
  obtain ⟨C, hCd, hCact⟩ := parallelBlockOps hP3 Dinv hDinv_unit
  refine ⟨C, hCd, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [hCact D i a (j, b), Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hmul : Dinv i * (Matrix.of fun x y : Fin p ↦ D (i, x) (i, y)) = 1 := (hD.2 i).unit.inv_val
    have h := congrFun (congrFun hmul a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [Prod.mk.injEq] using h
  · have hne : (i, a) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ by rw [hD.1 i j hij k b, mul_zero]

/-- **Master Block Synthesis Theorem (`main.tex:588`)**:
given a hardware connectivity graph `G` on `m` blocks of `p` qubits supporting Problems 1, 2,
and 3 in depths `d₁`, `d₂`, and `dStar` respectively, every invertible linear operator on
`Fin m × Fin p` is synthesized in depth at most `m * (d₁ + d₂) + dStar`. -/
theorem block_synthesis_depth {m p d₁ d₂ dStar : ℕ} {G : SimpleGraph (Fin m × Fin p)}
    (hP1 : HasPairProblem1 G d₁) (hP2 : HasPairProblem2 G d₂) (hP3 : HasBlockProblem3 G dStar)
    (A : Matrix (Fin m × Fin p) (Fin m × Fin p) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes G (m * (d₁ + d₂) + dStar) A := by
  rw [synthesizes_iff_reduce]
  obtain ⟨C₁, hd₁, hNW⟩ := blockStep1_to_blockNWTriangular hP1 A hA
  obtain ⟨C₂, hd₂, hDiag⟩ := blockStep2_to_blockDiagonal hP2 hNW
  obtain ⟨C₃, hd₃, hId⟩ := blockStep3_of_blockDiagonal hP3 hDiag
  refine ⟨(C₁.append C₂).append C₃, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_append, Nat.mul_add]; omega
  · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append,
        Matrix.mul_assoc, Matrix.mul_assoc, hId]

end Papers.arxiv_2303_07302

end
