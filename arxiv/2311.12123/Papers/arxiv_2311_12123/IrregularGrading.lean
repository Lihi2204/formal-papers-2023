module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Papers.arxiv_2311_12123.IrregularHitchin

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith

/-!
# Inner Grading Automorphisms and Graded Cartan Matrices of $\mathfrak{sl}_N(\mathbb{C})$

Formalizes the inner order-$n$ grading automorphisms of $\mathfrak{sl}_N(\mathbb{C})$ and their
graded Cartan coefficient matrices attached to an `IrregularHitchinDatum` from Section 2.1 of
Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v1`).

## Main declarations

* `gradingPhase`, `gradingPhase_pow_n`, `gradingPhase_pow_eq_one_iff`,
  `sum_gradingPhase_pow_eq_zero`.
* `blockCyclePerm`, `blockCyclePerm_pow_n`, `orderOf_blockCyclePerm`, `permConjAut`,
  `gradingConjAut`, `gradingConjAut_iterate_n`, `gradingConjAut_mem_diagonalCartan`.
* `IrregularHitchinDatum.gradingStepInv`, `IrregularHitchinDatum.gradingExp`,
  `gradedCartanCoeff`, `trace_gradedCartanCoeff_of_not_dvd`,
  `trace_gradedCartanCoeff_of_dvd`, `gradedCartanSl`, `gradedCartanSlOfNotDvd`,
  `gradingConjAut_gradedCartanSl`, `exists_gradedCartanCoeff_of_mem_diagonalCartan_of_eigen`.
* Intended-domain grading and Cartan witnesses: `witness644_spec`, `witness644Leading`,
  `witness644Leading_spec`, `witness866_spec`, `witness345_spec`,
  `witness424_unramified_traceless`.

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

* `subsec:hitchin_review` (`eq:auto`, `eq:ukmatrix`, `eq:subleadulform`, `eq:intordpolecoeff`):
  `gradingPhase`, `blockCyclePerm`, `gradingConjAut`, `gradedCartanCoeff`, `gradedCartanSl`,
  `gradingConjAut_gradedCartanSl`, `exists_gradedCartanCoeff_of_mem_diagonalCartan_of_eigen`.
-/

public section

namespace Papers.arxiv_2311_12123

open LieAlgebra.SpecialLinear Matrix

/-! ### 1. Grading Phase and Block-Cycle Permutation -/

/-- The primitive $n$-th root of unity $\omega = \exp(2\pi i / n)$ governing the
$\mathbb{Z}/n\mathbb{Z}$-grading of $\mathfrak{sl}_N(\mathbb{C})$. -/
noncomputable def gradingPhase (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- The grading phase is never zero. -/
theorem gradingPhase_ne_zero (n : ℕ) : gradingPhase n ≠ 0 :=
  Complex.exp_ne_zero _

/-- For `0 < n`, `gradingPhase n` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_gradingPhase {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (gradingPhase n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

/-- For `0 < n`, `(gradingPhase n) ^ n = 1`. -/
theorem gradingPhase_pow_n {n : ℕ} (hn : 0 < n) : gradingPhase n ^ n = 1 :=
  (isPrimitiveRoot_gradingPhase hn).pow_eq_one

/-- For `0 < n` and any `j : ℤ`, `(gradingPhase n) ^ j = 1 ↔ (n : ℤ) ∣ j`. -/
theorem gradingPhase_pow_eq_one_iff {n : ℕ} (hn : 0 < n) (j : ℤ) :
    gradingPhase n ^ j = 1 ↔ (n : ℤ) ∣ j :=
  (isPrimitiveRoot_gradingPhase hn).zpow_eq_one_iff_dvd j

/-- Congruent integer exponents modulo `n` give the same power of `gradingPhase n`. -/
theorem gradingPhase_zpow_eq_of_modEq {n : ℕ} (hn : 0 < n) {a b : ℤ} (h : a ≡ b [ZMOD n]) :
    gradingPhase n ^ a = gradingPhase n ^ b := by
  have hdvd : (n : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h
  have h1 : gradingPhase n ^ (b - a) = 1 := (gradingPhase_pow_eq_one_iff hn (b - a)).mpr hdvd
  rw [zpow_sub₀ (gradingPhase_ne_zero n),
    div_eq_one_iff_eq (zpow_ne_zero a (gradingPhase_ne_zero n))] at h1
  exact h1.symm

/-- Character orthogonality: for `0 < n` and `¬ (n : ℤ) ∣ r`, the sum of `(ω ^ r) ^ t` over
`t : Fin n` vanishes. -/
theorem sum_gradingPhase_pow_eq_zero {n : ℕ} (hn : 0 < n) {r : ℤ} (hr : ¬ (n : ℤ) ∣ r) :
    ∑ t : Fin n, (gradingPhase n ^ r) ^ (t : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ (gradingPhase n ^ r) ^ t) n]
  have hne : gradingPhase n ^ r - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (gradingPhase_pow_eq_one_iff hn r).mp hr)
  apply mul_right_cancel₀ hne
  rw [zero_mul, geom_sum_mul, ← zpow_natCast (gradingPhase n ^ r), ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, gradingPhase_pow_n hn, one_zpow, sub_self]

/-- Explicit value `gradingPhase 2 = -1`. -/
theorem gradingPhase_two : gradingPhase 2 = -1 := by
  dsimp [gradingPhase]
  rw [show (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

private theorem natMod_coe_eq_emod (a : ℤ) {n : ℕ} (hn : 0 < n) :
    (a.natMod n : ℤ) = a % (n : ℤ) := by
  dsimp [Int.natMod]
  exact Int.toNat_of_nonneg (Int.emod_nonneg a (Int.natCast_ne_zero.mpr hn.ne'))

theorem block_lt_mul_of_lt {m n blk t : ℕ} (hblk : blk < m) (ht : t < n) :
    blk * n + t < m * n := by
  calc blk * n + t < blk * n + n := Nat.add_lt_add_left ht (blk * n)
    _ = (blk + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n hblk

private theorem block_div_mod {blk t n : ℕ} (ht : t < n) :
    (blk * n + t) / n = blk ∧ (blk * n + t) % n = t := by
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  exact ⟨by rw [mul_comm blk n, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, add_zero],
    by rw [mul_comm blk n, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]⟩

private def blockCycleFun (m n N : ℕ) (hmn : m * n ≤ N) (k : ℤ) (i : Fin N) : Fin N :=
  if hi : i.val < m * n then
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    ⟨(i.val / n) * n + ((i.val % n : ℕ) + k).natMod n,
      lt_of_lt_of_le (block_lt_mul_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr hi)
        (Int.natMod_lt hn.ne')) hmn⟩
  else i

private theorem blockCycleFun_comp (m n N : ℕ) (hmn : m * n ≤ N) (k₁ k₂ : ℤ) (i : Fin N) :
    blockCycleFun m n N hmn k₁ (blockCycleFun m n N hmn k₂ i) =
      blockCycleFun m n N hmn (k₂ + k₁) i := by
  by_cases hi : i.val < m * n
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    have hblk : i.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hi
    have ht₂ : (((i.val % n : ℕ) : ℤ) + k₂).natMod n < n := Int.natMod_lt hn.ne'
    have hlt₂ : (i.val / n) * n + (((i.val % n : ℕ) : ℤ) + k₂).natMod n < m * n :=
      block_lt_mul_of_lt hblk ht₂
    have hdm := block_div_mod (blk := i.val / n) ht₂
    apply Fin.ext
    simp only [blockCycleFun, hi, ↓reduceDIte, hlt₂, hdm.1, hdm.2]
    congr 1
    apply Int.natCast_inj.mp
    rw [natMod_coe_eq_emod _ hn, natMod_coe_eq_emod _ hn, natMod_coe_eq_emod _ hn,
      Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]
  · simp [blockCycleFun, hi]

private theorem blockCycleFun_zero (m n N : ℕ) (hmn : m * n ≤ N) (i : Fin N) :
    blockCycleFun m n N hmn 0 i = i := by
  by_cases hi : i.val < m * n
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    apply Fin.ext
    simp only [blockCycleFun, hi, ↓reduceDIte, add_zero]
    have hmod : (((i.val % n : ℕ) : ℤ).natMod n) = i.val % n := by
      apply Int.natCast_inj.mp
      rw [natMod_coe_eq_emod _ hn, Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (Nat.mod_lt _ hn))]
    rw [hmod, mul_comm, Nat.div_add_mod]
  · simp [blockCycleFun, hi]

/-- Explicit block-cycle permutation on `Fin N` mapping `blk * n + t` (`blk < m`, `t < n`) to
`blk * n + ((t : ℤ) + k).natMod n` and fixing indices `i ≥ m * n`. -/
def blockCyclePerm (m n N : ℕ) (hmn : m * n ≤ N) (k : ℤ) : Equiv.Perm (Fin N) where
  toFun := blockCycleFun m n N hmn k
  invFun := blockCycleFun m n N hmn (-k)
  left_inv i := by rw [blockCycleFun_comp, add_neg_cancel, blockCycleFun_zero]
  right_inv i := by rw [blockCycleFun_comp, neg_add_cancel, blockCycleFun_zero]

/-- Action of `blockCyclePerm` on a block index `blk * n + t` (`blk < m`, `t < n`). -/
theorem blockCyclePerm_apply_block {m n N : ℕ} (hmn : m * n ≤ N) (k : ℤ)
    {blk t : ℕ} (hblk : blk < m) (ht : t < n) :
    (blockCyclePerm m n N hmn k ⟨blk * n + t, lt_of_lt_of_le (block_lt_mul_of_lt hblk ht) hmn⟩).val
      = blk * n + ((t : ℤ) + k).natMod n := by
  have hi : blk * n + t < m * n := block_lt_mul_of_lt hblk ht
  have hdm := block_div_mod (blk := blk) ht
  change (blockCycleFun m n N hmn k ⟨blk * n + t, _⟩).val = _
  simp only [blockCycleFun, hi, ↓reduceDIte, hdm.1, hdm.2]

/-- `blockCyclePerm` fixes all tail indices `i ≥ m * n`. -/
theorem blockCyclePerm_apply_of_ge {m n N : ℕ} (hmn : m * n ≤ N) (k : ℤ)
    {i : Fin N} (hi : m * n ≤ i.val) :
    blockCyclePerm m n N hmn k i = i := by
  change blockCycleFun m n N hmn k i = i; simp [blockCycleFun, not_lt.mpr hi]

/-- Iterating `blockCyclePerm` `s` times shifts each block coordinate by `s * k`. -/
private theorem blockCyclePerm_pow_apply (m n N : ℕ) (hmn : m * n ≤ N) (k : ℤ) (s : ℕ)
    (i : Fin N) : (blockCyclePerm m n N hmn k ^ s) i = blockCycleFun m n N hmn (s * k) i := by
  induction s with
  | zero => simp [blockCycleFun_zero]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change blockCycleFun m n N hmn k (blockCycleFun m n N hmn (s * k) i) = _
    rw [blockCycleFun_comp]; congr 1; push_cast; ring

/-- The `n`-th power of `blockCyclePerm` is the identity permutation. -/
theorem blockCyclePerm_pow_n (m n N : ℕ) (hmn : m * n ≤ N) (k : ℤ) :
    blockCyclePerm m n N hmn k ^ n = 1 := by
  ext i
  rw [blockCyclePerm_pow_apply, Equiv.Perm.one_apply]
  by_cases hi : i.val < m * n
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    simp only [blockCycleFun, hi, ↓reduceDIte]
    have hmod : (((i.val % n : ℕ) : ℤ) + (n : ℤ) * k).natMod n = i.val % n := by
      apply Int.natCast_inj.mp
      rw [natMod_coe_eq_emod _ hn, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ hn))]
    rw [hmod, mul_comm, Nat.div_add_mod]
  · simp [blockCycleFun, hi]

/-- When `0 < m`, `0 < n`, and `gcd(|k|, n) = 1`, `blockCyclePerm` has exact order `n`. -/
theorem orderOf_blockCyclePerm {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m * n ≤ N)
    (k : ℤ) (hcop : Nat.Coprime k.natAbs n) :
    orderOf (blockCyclePerm m n N hmn k) = n := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (blockCyclePerm_pow_n m n N hmn k)
  · set s := orderOf (blockCyclePerm m n N hmn k)
    have hpow : (blockCyclePerm m n N hmn k ^ s) ⟨0, lt_of_lt_of_le (Nat.mul_pos hm hn) hmn⟩ =
        ⟨0, lt_of_lt_of_le (Nat.mul_pos hm hn) hmn⟩ := by
      rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
    rw [blockCyclePerm_pow_apply] at hpow
    have h0 : 0 < m * n := Nat.mul_pos hm hn
    have hval := congrArg Fin.val hpow
    simp only [blockCycleFun, h0, ↓reduceDIte, Nat.zero_div, zero_mul, zero_add,
      Nat.zero_mod, Nat.cast_zero] at hval
    have hez : ((s : ℤ) * k) % (n : ℤ) = 0 := by rw [← natMod_coe_eq_emod _ hn, hval]; rfl
    have hdvd_n : n ∣ s * k.natAbs := by
      have h2 := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hez)
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
    exact hcop.symm.dvd_of_dvd_mul_right hdvd_n

/-- The block-cycle permutation attached to an irregular Hitchin datum. -/
def IrregularHitchinDatum.cyclePerm {N : ℕ} (d : IrregularHitchinDatum N) : Equiv.Perm (Fin N) :=
  blockCyclePerm d.m d.n N d.hmn d.k

/-- The `d.n`-th power of `d.cyclePerm` is the identity permutation. -/
theorem IrregularHitchinDatum.cyclePerm_pow_n {N : ℕ} (d : IrregularHitchinDatum N) :
    d.cyclePerm ^ d.n = 1 :=
  blockCyclePerm_pow_n d.m d.n N d.hmn d.k

/-- The permutation `d.cyclePerm` has exact order `d.n`. -/
theorem IrregularHitchinDatum.orderOf_cyclePerm {N : ℕ} (d : IrregularHitchinDatum N) :
    orderOf d.cyclePerm = d.n :=
  orderOf_blockCyclePerm d.hm d.hn d.hmn d.k d.hcop

/-! ### 2. Inner Lie Automorphism and Graded Cartan Matrices -/

/-- Permutation matrix `P_π` with `(P_π)_{i, j} = δ_{π(i), j}` realizing `X ↦ X.submatrix π π`
by inner conjugation `P_π * X * P_π⁻¹`. -/
def permMatrix {N : ℕ} (π : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if π i = j then 1 else 0

/-- `permMatrix π` and `permMatrix π.symm` are mutual matrix inverses. -/
theorem permMatrix_mul_symm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    permMatrix π * permMatrix π.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [permMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (π i)]
  · simp [π.symm_apply_apply]
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugation by `permMatrix π` equals simultaneous row/column reindexing by `π`. -/
theorem permMatrix_conj_eq_submatrix {N : ℕ} (π : Equiv.Perm (Fin N))
    (X : Matrix (Fin N) (Fin N) ℂ) :
    permMatrix π * X * permMatrix π.symm = X.submatrix π π := by
  ext i j
  rw [Matrix.mul_apply]
  have hL : ∀ a, (permMatrix π * X) i a = X (π i) a := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
    · simp [permMatrix]
    · intro b _ hb; simp [permMatrix, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hL, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (π j)]
  · simp [π.symm_apply_apply]
  · intro a _ ha
    have hne : π.symm a ≠ j := fun h ↦ ha (by rw [← h, π.apply_symm_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem trace_submatrix_perm {N : ℕ} (π : Equiv.Perm (Fin N))
    (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (X.submatrix π π) = Matrix.trace X := by
  dsimp [Matrix.trace, Matrix.diag]; exact Equiv.sum_comp π (fun i ↦ X i i)

/-- The inner Lie automorphism of `sl (Fin N) ℂ` given by conjugation `X ↦ P_π * X * P_π⁻¹`
(entrywise `(i, j) ↦ X (π i) (π j)`). -/
def permConjAut {N : ℕ} (π : Equiv.Perm (Fin N)) : sl (Fin N) ℂ ≃ₗ⁅ℂ⁆ sl (Fin N) ℂ where
  toFun X := ⟨X.val.submatrix π π, by
    change Matrix.trace (X.val.submatrix π π) = 0
    rw [trace_submatrix_perm]; exact X.property⟩
  invFun X := ⟨X.val.submatrix π.symm π.symm, by
    change Matrix.trace (X.val.submatrix π.symm π.symm) = 0
    rw [trace_submatrix_perm]; exact X.property⟩
  left_inv X := by ext i j; simp
  right_inv X := by ext i j; simp
  map_add' X Y := by ext i j; rfl
  map_smul' c X := by ext i j; rfl
  map_lie' {X Y} := by
    apply Subtype.ext
    have hX : X.val.submatrix π π ∈ sl (Fin N) ℂ := by
      change Matrix.trace (X.val.submatrix π π) = 0; rw [trace_submatrix_perm]; exact X.property
    have hY : Y.val.submatrix π π ∈ sl (Fin N) ℂ := by
      change Matrix.trace (Y.val.submatrix π π) = 0; rw [trace_submatrix_perm]; exact Y.property
    change (⁅X, Y⁆.val).submatrix π π =
      ⁅(⟨X.val.submatrix π π, hX⟩ : sl (Fin N) ℂ), (⟨Y.val.submatrix π π, hY⟩ : sl (Fin N) ℂ)⁆.val
    rw [sl_bracket, sl_bracket, Matrix.submatrix_sub,
      Matrix.submatrix_mul_equiv _ _ _ _ π, Matrix.submatrix_mul_equiv _ _ _ _ π]; rfl

/-- Entrywise formula for `permConjAut`. -/
@[simp] theorem permConjAut_val_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (X : sl (Fin N) ℂ)
    (i j : Fin N) : (permConjAut π X).val i j = X.val (π i) (π j) := by rfl

/-- `permConjAut π` acts on the underlying matrix by inner conjugation `P_π * X * P_π⁻¹`. -/
theorem permConjAut_val_eq_conj {N : ℕ} (π : Equiv.Perm (Fin N)) (X : sl (Fin N) ℂ) :
    (permConjAut π X).val = permMatrix π * X.val * permMatrix π.symm :=
  (permMatrix_conj_eq_submatrix π X.val).symm

/-- Iterating `permConjAut π` `s` times reindexes by `π ^ s`. -/
theorem permConjAut_iterate_val {N : ℕ} (π : Equiv.Perm (Fin N)) (s : ℕ) (X : sl (Fin N) ℂ) :
    ((permConjAut π)^[s] X).val = X.val.submatrix (π ^ s) (π ^ s) := by
  induction s generalizing X with
  | zero => ext i j; simp
  | succ s ih => rw [Function.iterate_succ_apply, ih]; ext i j; simp [pow_succ']

/-- `permConjAut π` preserves the diagonal Cartan subalgebra `diagonalCartan (Fin N) ℂ`. -/
theorem permConjAut_mem_diagonalCartan {N : ℕ} (π : Equiv.Perm (Fin N)) {X : sl (Fin N) ℂ}
    (hX : X ∈ diagonalCartan (Fin N) ℂ) : permConjAut π X ∈ diagonalCartan (Fin N) ℂ := by
  rw [mem_diagonalCartan_iff_apply] at hX ⊢
  intro i j hij; exact hX (π i) (π j) (fun h ↦ hij (π.injective h))

/-- The order-`d.n` inner Lie automorphism $\sigma \in \mathrm{Aut}(\mathfrak{sl}_N(\mathbb{C}))$
associated to an irregular Hitchin datum `d`. -/
def gradingConjAut {N : ℕ} (d : IrregularHitchinDatum N) : sl (Fin N) ℂ ≃ₗ⁅ℂ⁆ sl (Fin N) ℂ :=
  permConjAut d.cyclePerm

/-- The `d.n`-th iterate of `gradingConjAut d` is the identity map. -/
theorem gradingConjAut_iterate_n {N : ℕ} (d : IrregularHitchinDatum N) :
    (gradingConjAut d)^[d.n] = id := by
  funext X; apply Subtype.ext
  rw [gradingConjAut, permConjAut_iterate_val, d.cyclePerm_pow_n]; ext i j; simp

/-- `gradingConjAut d` preserves `diagonalCartan (Fin N) ℂ`. -/
theorem gradingConjAut_mem_diagonalCartan {N : ℕ} (d : IrregularHitchinDatum N)
    {X : sl (Fin N) ℂ} (hX : X ∈ diagonalCartan (Fin N) ℂ) :
    gradingConjAut d X ∈ diagonalCartan (Fin N) ℂ :=
  permConjAut_mem_diagonalCartan d.cyclePerm hX

/-- Canonical modular inverse of `d.k` modulo `d.n`, built from Bézout coefficients `Nat.gcdA`. -/
def IrregularHitchinDatum.gradingStepInv {N : ℕ} (d : IrregularHitchinDatum N) : ℤ :=
  d.k.sign * Nat.gcdA d.k.natAbs d.n

/-- `d.gradingStepInv` is a multiplicative inverse of `d.k` modulo `d.n`. -/
theorem gradingStepInv_mul_k_modEq {N : ℕ} (d : IrregularHitchinDatum N) :
    d.gradingStepInv * d.k ≡ 1 [ZMOD d.n] := by
  have hbez := Nat.gcd_eq_gcd_ab d.k.natAbs d.n
  rw [d.hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hsign : d.k.sign * d.k = (d.k.natAbs : ℤ) := Int.sign_mul_self_eq_natAbs d.k
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB d.k.natAbs d.n, ?_⟩
  dsimp [IrregularHitchinDatum.gradingStepInv]
  calc 1 - d.k.sign * Nat.gcdA d.k.natAbs d.n * d.k
      = 1 - (d.k.sign * d.k) * Nat.gcdA d.k.natAbs d.n := by ring
    _ = 1 - (d.k.natAbs : ℤ) * Nat.gcdA d.k.natAbs d.n := by rw [hsign]
    _ = (d.n : ℤ) * Nat.gcdB d.k.natAbs d.n := by linarith

/-- Canonical exponent `r = l * k⁻¹` satisfying `r * d.k ≡ l [ZMOD d.n]`. -/
def IrregularHitchinDatum.gradingExp {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ) : ℤ :=
  l * d.gradingStepInv

/-- The defining congruence `d.gradingExp l * d.k ≡ l [ZMOD d.n]`. -/
theorem gradingExp_mul_k_modEq {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ) :
    d.gradingExp l * d.k ≡ l [ZMOD d.n] := by
  dsimp [IrregularHitchinDatum.gradingExp]; rw [mul_assoc]
  simpa only [mul_one] using (Int.ModEq.refl l).mul (gradingStepInv_mul_k_modEq d)

/-- At the leading mode `l = d.k`, the grading exponent satisfies `r ≡ 1 [ZMOD d.n]`. -/
theorem gradingExp_k_modEq_one {N : ℕ} (d : IrregularHitchinDatum N) :
    d.gradingExp d.k ≡ 1 [ZMOD d.n] := by
  dsimp [IrregularHitchinDatum.gradingExp]; rw [mul_comm]; exact gradingStepInv_mul_k_modEq d

/-- Divisibility of `d.gradingExp l` by `d.n` is equivalent to divisibility of `l` by `d.n`. -/
theorem dvd_gradingExp_iff {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ) :
    (d.n : ℤ) ∣ d.gradingExp l ↔ (d.n : ℤ) ∣ l := by
  constructor
  · intro hr
    have hcongr := gradingExp_mul_k_modEq d l
    have h0 : d.gradingExp l * d.k ≡ 0 [ZMOD d.n] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hr d.k)
    exact Int.modEq_zero_iff_dvd.mp (hcongr.symm.trans h0)
  · intro hl; exact dvd_mul_of_dvd_left hl d.gradingStepInv

/-- Block-diagonal Cartan coefficient matrix $u_l$ in grade $l \bmod n$, having diagonal entry
`a blk * ω ^ (r * t)` at `(blk, t)` (`blk < m`, `t < n`) with `r * k ≡ l [ZMOD n]`, and tail
entry `tail j` at `b + j` when `n ∣ l` (and `0` otherwise). -/
noncomputable def gradedCartanCoeff {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦
    if hi : i.val < d.b then
      a ⟨i.val / d.n, (Nat.div_lt_iff_lt_mul d.hn).mpr hi⟩ *
        gradingPhase d.n ^ (d.gradingExp l * ((i.val % d.n : ℕ) : ℤ))
    else if (d.n : ℤ) ∣ l then
      tail ⟨i.val - d.b, by have := i.isLt; omega⟩
    else 0

/-- `gradedCartanCoeff` is always a diagonal matrix. -/
theorem gradedCartanCoeff_isDiag {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) :
    (gradedCartanCoeff d l a tail).IsDiag :=
  Matrix.isDiag_diagonal _

/-- Diagonal entry of `gradedCartanCoeff` inside block `blk < m` at offset `t < n`. -/
theorem gradedCartanCoeff_apply_block {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) (blk : Fin d.m) (t : Fin d.n) :
    gradedCartanCoeff d l a tail
        ⟨blk.val * d.n + t.val, lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩
        ⟨blk.val * d.n + t.val, lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩ =
      a blk * gradingPhase d.n ^ (d.gradingExp l * (t.val : ℤ)) := by
  have hi : blk.val * d.n + t.val < d.b := block_lt_mul_of_lt blk.isLt t.isLt
  have hdm := block_div_mod (blk := blk.val) t.isLt
  simp only [gradedCartanCoeff, Matrix.diagonal_apply_eq, hi, ↓reduceDIte, hdm.1, hdm.2, Fin.eta]

/-- At the leading mode `l = d.k`, each block has diagonal `a blk * diag(1, ω, ..., ω^{n-1})`. -/
theorem gradedCartanCoeff_apply_leading {N : ℕ} (d : IrregularHitchinDatum N)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) (blk : Fin d.m) (t : Fin d.n) :
    gradedCartanCoeff d d.k a tail
        ⟨blk.val * d.n + t.val, lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩
        ⟨blk.val * d.n + t.val, lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩ =
      a blk * gradingPhase d.n ^ t.val := by
  rw [gradedCartanCoeff_apply_block]; congr 1
  have hmod : d.gradingExp d.k * (t.val : ℤ) ≡ (t.val : ℤ) [ZMOD d.n] := by
    simpa only [one_mul] using (gradingExp_k_modEq_one d).mul_right (t.val : ℤ)
  rw [gradingPhase_zpow_eq_of_modEq d.hn hmod, zpow_natCast]

/-- For integer-pole modes `n ∣ l`, each `n × n` block is a scalar multiple `a blk • I_n`. -/
theorem gradedCartanCoeff_apply_block_of_dvd {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ)
    (blk : Fin d.m) (t : Fin d.n) :
    gradedCartanCoeff d l a tail
        ⟨blk.val * d.n + t.val, lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩
        ⟨blk.val * d.n + t.val, lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩ =
      a blk := by
  rw [gradedCartanCoeff_apply_block]
  have hd : (d.n : ℤ) ∣ d.gradingExp l * (t.val : ℤ) :=
    dvd_mul_of_dvd_left ((dvd_gradingExp_iff d l).mpr hl) _
  rw [(gradingPhase_pow_eq_one_iff d.hn _).mpr hd, mul_one]

private def splitFinEquiv {N b : ℕ} (hb : b ≤ N) : Fin b ⊕ Fin (N - b) ≃ Fin N where
  toFun s := s.elim (fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hb⟩)
    (fun j ↦ ⟨b + j.val, by have := j.isLt; omega⟩)
  invFun i := if hi : i.val < b then Sum.inl ⟨i.val, hi⟩
    else Sum.inr ⟨i.val - b, by have := i.isLt; omega⟩
  left_inv s := by
    rcases s with i | j
    · simp [i.isLt]
    · simp [not_lt.mpr (Nat.le_add_right b j.val)]
  right_inv i := by
    by_cases hi : i.val < b
    · simp [hi]
    · simp [hi, Nat.add_sub_of_le (not_lt.mp hi)]

private def blockIndexEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, block_lt_mul_of_lt p.1.isLt p.2.isLt⟩
  invFun i :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      have hi : i.val < 0 := by simpa [h] using i.isLt
      exact absurd hi (Nat.not_lt_zero _)
    (⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩, ⟨i.val % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    have hdm := block_div_mod (blk := p.1.val) p.2.isLt
    exact Prod.ext (Fin.ext hdm.1) (Fin.ext hdm.2)
  right_inv i := by apply Fin.ext; dsimp; rw [mul_comm, Nat.div_add_mod]

/-- General trace formula for `gradedCartanCoeff d l a tail`. -/
theorem trace_gradedCartanCoeff {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) :
    Matrix.trace (gradedCartanCoeff d l a tail) =
      (∑ blk : Fin d.m, a blk) * (∑ t : Fin d.n, (gradingPhase d.n ^ d.gradingExp l) ^ (t : ℕ)) +
        if (d.n : ℤ) ∣ l then ∑ j : Fin (N - d.b), tail j else 0 := by
  rw [gradedCartanCoeff, Matrix.trace_diagonal, ← (splitFinEquiv d.hmn).sum_comp,
    Fintype.sum_sum_type]
  congr 1
  · rw [← (blockIndexEquiv d.m d.n).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun blk _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hi : blk.val * d.n + t.val < d.b := block_lt_mul_of_lt blk.isLt t.isLt
    have hdm := block_div_mod (blk := blk.val) t.isLt
    simp only [splitFinEquiv, blockIndexEquiv, Equiv.coe_fn_mk, Sum.elim_inl, hi, ↓reduceDIte,
      hdm.1, hdm.2, Fin.eta]
    rw [zpow_mul, zpow_natCast]
  · split_ifs with hl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [splitFinEquiv, IrregularHitchinDatum.b_def]
      rfl
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [splitFinEquiv, IrregularHitchinDatum.b_def]

/-- For fractional modes `¬ (n ∣ l)`, `gradedCartanCoeff d l a tail` is automatically traceless
for every block-coefficient vector `a` and every tail vector `tail`. -/
theorem trace_gradedCartanCoeff_of_not_dvd {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : ¬ (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) :
    Matrix.trace (gradedCartanCoeff d l a tail) = 0 := by
  simp only [trace_gradedCartanCoeff, hl, ↓reduceIte, add_zero,
    sum_gradingPhase_pow_eq_zero d.hn (mt (dvd_gradingExp_iff d l).mp hl), mul_zero]

/-- For integer-pole modes `n ∣ l`, the trace equals `n * ∑ a_blk + ∑ tail_j`. -/
theorem trace_gradedCartanCoeff_of_dvd {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) :
    Matrix.trace (gradedCartanCoeff d l a tail) =
      (d.n : ℂ) * (∑ blk : Fin d.m, a blk) + ∑ j : Fin (N - d.b), tail j := by
  rw [trace_gradedCartanCoeff]
  have hone : gradingPhase d.n ^ d.gradingExp l = 1 :=
    (gradingPhase_pow_eq_one_iff d.hn _).mpr ((dvd_gradingExp_iff d l).mpr hl)
  simp [hl, hone, mul_comm]

/-- Tracelessness criterion for integer-pole modes `n ∣ l`. -/
theorem trace_gradedCartanCoeff_eq_zero_iff_of_dvd {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ) :
    Matrix.trace (gradedCartanCoeff d l a tail) = 0 ↔
      (d.n : ℂ) * (∑ blk : Fin d.m, a blk) + ∑ j : Fin (N - d.b), tail j = 0 := by
  rw [trace_gradedCartanCoeff_of_dvd d hl]

/-- In the unramified case `n = 1` with zero lower-right block, tracelessness reduces to
`∑_{i=1}^m a_i = 0`. -/
theorem trace_gradedCartanCoeff_unramified_iff {N : ℕ} (d : IrregularHitchinDatum N)
    (hn1 : d.n = 1) (l : ℤ) (a : Fin d.m → ℂ) :
    Matrix.trace (gradedCartanCoeff d l a 0) = 0 ↔ ∑ blk : Fin d.m, a blk = 0 := by
  have hdvd : (d.n : ℤ) ∣ l := by rw [hn1, Nat.cast_one]; exact one_dvd l
  rw [trace_gradedCartanCoeff_eq_zero_iff_of_dvd d hdvd, hn1]; simp

/-- Lift of a traceless `gradedCartanCoeff` matrix into `sl (Fin N) ℂ`. -/
noncomputable def gradedCartanSl {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ)
    (htr : Matrix.trace (gradedCartanCoeff d l a tail) = 0) : sl (Fin N) ℂ :=
  ⟨gradedCartanCoeff d l a tail, htr⟩

/-- Canonical lift of `gradedCartanCoeff` into `sl (Fin N) ℂ` for any fractional mode
`¬ (n ∣ l)`, requiring no trace hypothesis on `a`. -/
noncomputable def gradedCartanSlOfNotDvd {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : ¬ (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) : sl (Fin N) ℂ :=
  gradedCartanSl d l a 0 (trace_gradedCartanCoeff_of_not_dvd d hl a 0)

/-- Every `gradedCartanSl` lies in `diagonalCartan (Fin N) ℂ`. -/
theorem gradedCartanSl_mem_diagonalCartan {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ)
    (htr : Matrix.trace (gradedCartanCoeff d l a tail) = 0) :
    gradedCartanSl d l a tail htr ∈ diagonalCartan (Fin N) ℂ :=
  mem_diagonalCartan_iff.mpr (gradedCartanCoeff_isDiag d l a tail)

/-- Every `gradedCartanSlOfNotDvd` lies in `diagonalCartan (Fin N) ℂ`. -/
theorem gradedCartanSlOfNotDvd_mem_diagonalCartan {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : ¬ (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) :
    gradedCartanSlOfNotDvd d hl a ∈ diagonalCartan (Fin N) ℂ :=
  gradedCartanSl_mem_diagonalCartan d l a 0 _

/-- Eigenvalue equation $\sigma(u_l) = \omega^l u_l$ for all graded Cartan coefficient matrices. -/
theorem gradingConjAut_gradedCartanSl {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ)
    (htr : Matrix.trace (gradedCartanCoeff d l a tail) = 0) :
    gradingConjAut d (gradedCartanSl d l a tail htr) =
      (gradingPhase d.n ^ l) • gradedCartanSl d l a tail htr := by
  apply Subtype.ext; ext i j
  rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, gradingConjAut, permConjAut_val_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < d.b
    · set blk : Fin d.m := ⟨i.val / d.n, (Nat.div_lt_iff_lt_mul d.hn).mpr hi⟩
      set t : Fin d.n := ⟨i.val % d.n, Nat.mod_lt _ d.hn⟩
      have hi_eq : i = ⟨blk.val * d.n + t.val,
          lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩ :=
        Fin.ext (by dsimp [blk, t]; rw [mul_comm, Nat.div_add_mod])
      set t' : Fin d.n := ⟨((t.val : ℤ) + d.k).natMod d.n, Int.natMod_lt d.hn.ne'⟩
      have hpi_eq : d.cyclePerm i = ⟨blk.val * d.n + t'.val,
          lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t'.isLt) d.hmn⟩ := by
        apply Fin.ext
        rw [hi_eq, IrregularHitchinDatum.cyclePerm, blockCyclePerm_apply_block d.hmn d.k blk.isLt
          t.isLt]
      change gradedCartanCoeff d l a tail (d.cyclePerm i) (d.cyclePerm i) =
        gradingPhase d.n ^ l * gradedCartanCoeff d l a tail i i
      rw [hpi_eq, gradedCartanCoeff_apply_block, hi_eq, gradedCartanCoeff_apply_block]
      have ht'_mod : (t'.val : ℤ) ≡ (t.val : ℤ) + d.k [ZMOD d.n] := by
        dsimp [t']; rw [natMod_coe_eq_emod _ d.hn]; exact Int.mod_modEq _ _
      have hexp : d.gradingExp l * (t'.val : ℤ) ≡ l + d.gradingExp l * (t.val : ℤ) [ZMOD d.n] := by
        have h1 : d.gradingExp l * (t'.val : ℤ) ≡ d.gradingExp l * ((t.val : ℤ) + d.k) [ZMOD d.n] :=
          (Int.ModEq.refl _).mul ht'_mod
        have h2 : d.gradingExp l * (t.val : ℤ) + d.gradingExp l * d.k ≡
            d.gradingExp l * (t.val : ℤ) + l [ZMOD d.n] :=
          (Int.ModEq.refl _).add (gradingExp_mul_k_modEq d l)
        rw [mul_add] at h1; rw [add_comm l]; exact h1.trans h2
      rw [gradingPhase_zpow_eq_of_modEq d.hn hexp, zpow_add₀ (gradingPhase_ne_zero d.n)]; ring
    · have hge : d.b ≤ i.val := not_lt.mp hi
      have hfix : d.cyclePerm i = i := blockCyclePerm_apply_of_ge d.hmn d.k hge
      change gradedCartanCoeff d l a tail (d.cyclePerm i) (d.cyclePerm i) =
        gradingPhase d.n ^ l * gradedCartanCoeff d l a tail i i
      rw [hfix]
      by_cases hl : (d.n : ℤ) ∣ l
      · rw [(gradingPhase_pow_eq_one_iff d.hn l).mpr hl, one_mul]
      · simp only [gradedCartanCoeff, Matrix.diagonal_apply_eq, hi, ↓reduceDIte, hl, ↓reduceIte,
          mul_zero]
  · have hpi : d.cyclePerm i ≠ d.cyclePerm j := fun h ↦ hij (d.cyclePerm.injective h)
    change gradedCartanCoeff d l a tail (d.cyclePerm i) (d.cyclePerm j) =
      gradingPhase d.n ^ l * gradedCartanCoeff d l a tail i j
    rw [gradedCartanCoeff, Matrix.diagonal_apply_ne _ hpi, Matrix.diagonal_apply_ne _ hij, mul_zero]

/-- Eigenvalue equation $\sigma(u_l) = \omega^l u_l$ for fractional-mode Cartan matrices. -/
theorem gradingConjAut_gradedCartanSlOfNotDvd {N : ℕ} (d : IrregularHitchinDatum N) {l : ℤ}
    (hl : ¬ (d.n : ℤ) ∣ l) (a : Fin d.m → ℂ) :
    gradingConjAut d (gradedCartanSlOfNotDvd d hl a) =
      (gradingPhase d.n ^ l) • gradedCartanSlOfNotDvd d hl a :=
  gradingConjAut_gradedCartanSl d l a 0 _

private theorem gradingConjAut_iterate_of_eigen {N : ℕ} (d : IrregularHitchinDatum N) (l : ℤ)
    {X : sl (Fin N) ℂ} (heig : gradingConjAut d X = (gradingPhase d.n ^ l) • X) (s : ℕ) :
    (gradingConjAut d)^[s] X = (gradingPhase d.n ^ ((s : ℤ) * l)) • X := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, heig, smul_smul,
      ← zpow_add₀ (gradingPhase_ne_zero d.n)]
    congr 2; push_cast; ring

/-- Converse characterization: every Cartan matrix in the $\omega^l$-eigenspace of
`gradingConjAut d` has the explicit block-diagonal form `gradedCartanCoeff d l a tail`. -/
theorem exists_gradedCartanCoeff_of_mem_diagonalCartan_of_eigen {N : ℕ}
    (d : IrregularHitchinDatum N) (l : ℤ) {X : sl (Fin N) ℂ}
    (hdiag : X ∈ diagonalCartan (Fin N) ℂ)
    (heig : gradingConjAut d X = (gradingPhase d.n ^ l) • X) :
    ∃ (a : Fin d.m → ℂ) (tail : Fin (N - d.b) → ℂ), X.val = gradedCartanCoeff d l a tail := by
  refine ⟨fun blk ↦ X.val ⟨blk.val * d.n, lt_of_lt_of_le (by
      simpa using block_lt_mul_of_lt blk.isLt d.hn) d.hmn⟩
      ⟨blk.val * d.n, lt_of_lt_of_le (by
      simpa using block_lt_mul_of_lt blk.isLt d.hn) d.hmn⟩,
    fun j ↦ X.val ⟨d.b + j.val, by have := j.isLt; omega⟩
      ⟨d.b + j.val, by have := j.isLt; omega⟩, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < d.b
    · set blk : Fin d.m := ⟨i.val / d.n, (Nat.div_lt_iff_lt_mul d.hn).mpr hi⟩
      set t : Fin d.n := ⟨i.val % d.n, Nat.mod_lt _ d.hn⟩
      set s : ℕ := ((t.val : ℤ) * d.gradingStepInv).natMod d.n
      have hi_eq : i = ⟨blk.val * d.n + t.val,
          lt_of_lt_of_le (block_lt_mul_of_lt blk.isLt t.isLt) d.hmn⟩ :=
        Fin.ext (by dsimp [blk, t]; rw [mul_comm, Nat.div_add_mod])
      set i0 : Fin N := ⟨blk.val * d.n, lt_of_lt_of_le
        (by simpa using block_lt_mul_of_lt blk.isLt d.hn) d.hmn⟩
      have hiter := congrArg (fun M : sl (Fin N) ℂ ↦ M.val i0 i0)
        (gradingConjAut_iterate_of_eigen d l heig s)
      rw [gradingConjAut, permConjAut_iterate_val, Matrix.submatrix_apply, SetLike.val_smul,
        Matrix.smul_apply, smul_eq_mul] at hiter
      have hsk_mod : (s : ℤ) * d.k ≡ (t.val : ℤ) [ZMOD d.n] := by
        have hs : (s : ℤ) ≡ (t.val : ℤ) * d.gradingStepInv [ZMOD d.n] := by
          dsimp [s]; rw [natMod_coe_eq_emod _ d.hn]; exact Int.mod_modEq _ _
        have h1 := hs.mul_right d.k
        rw [mul_assoc] at h1
        exact h1.trans (by simpa only [mul_one] using
          (Int.ModEq.refl (t.val : ℤ)).mul (gradingStepInv_mul_k_modEq d))
      have hpow_i0 : (d.cyclePerm ^ s) i0 = i := by
        apply Fin.ext
        rw [IrregularHitchinDatum.cyclePerm, blockCyclePerm_pow_apply]
        have hi0 : i0.val < d.m * d.n := by simpa [i0] using block_lt_mul_of_lt blk.isLt d.hn
        have hdm0 := block_div_mod (blk := blk.val) d.hn
        rw [Nat.add_zero] at hdm0
        simp only [blockCycleFun, hi0, ↓reduceDIte]
        rw [hdm0.1, hdm0.2, Nat.cast_zero, zero_add]
        have hnat : ((s : ℤ) * d.k).natMod d.n = t.val := by
          apply Int.natCast_inj.mp
          rw [natMod_coe_eq_emod _ d.hn, hsk_mod,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t.isLt)]
        rw [hnat, hi_eq]
      rw [hpow_i0] at hiter
      rw [hi_eq, gradedCartanCoeff_apply_block, ← hi_eq, hiter]
      have hsl : (s : ℤ) * l ≡ d.gradingExp l * (t.val : ℤ) [ZMOD d.n] := by
        have hs : (s : ℤ) ≡ (t.val : ℤ) * d.gradingStepInv [ZMOD d.n] := by
          dsimp [s]; rw [natMod_coe_eq_emod _ d.hn]; exact Int.mod_modEq _ _
        have h1 := hs.mul_right l
        have heq : (t.val : ℤ) * d.gradingStepInv * l = d.gradingExp l * (t.val : ℤ) := by
          dsimp [IrregularHitchinDatum.gradingExp]; ring
        rwa [heq] at h1
      rw [gradingPhase_zpow_eq_of_modEq d.hn hsl, mul_comm]
    · have hge : d.b ≤ i.val := not_lt.mp hi
      by_cases hl : (d.n : ℤ) ∣ l
      · simp only [gradedCartanCoeff, Matrix.diagonal_apply_eq, hi, ↓reduceDIte, hl, ↓reduceIte]
        have hi' : (⟨d.b + (i.val - d.b), by have := i.isLt; omega⟩ : Fin N) = i :=
          Fin.ext (by dsimp; omega)
        rw [hi']
      · simp only [gradedCartanCoeff, Matrix.diagonal_apply_eq, hi, ↓reduceDIte, hl, ↓reduceIte]
        have hfix : d.cyclePerm i = i := blockCyclePerm_apply_of_ge d.hmn d.k hge
        have h1 := congrArg (fun M : sl (Fin N) ℂ ↦ M.val i i) heig
        rw [gradingConjAut, permConjAut_val_apply, hfix, SetLike.val_smul, Matrix.smul_apply,
          smul_eq_mul] at h1
        have hne : gradingPhase d.n ^ l - 1 ≠ 0 :=
          sub_ne_zero.mpr (mt (gradingPhase_pow_eq_one_iff d.hn l).mp hl)
        have hmul : (gradingPhase d.n ^ l - 1) * X.val i i = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp hmul).resolve_left hne
  · rw [mem_diagonalCartan_iff_apply.mp hdiag i j hij,
      gradedCartanCoeff, Matrix.diagonal_apply_ne _ hij]

/-! ### 3. Intended-Domain Grading and Cartan Witnesses -/

theorem witness644_spec :
    witness644.p = 6 ∧ witness644.b = 4 ∧ witness644.n = 2 ∧
      witness644.m = 2 ∧ witness644.k = 1 ∧ witness644.IsTypeI ∧
      orderOf witness644.cyclePerm = 2 := by
  simp only [witness644_p, witness644_b, witness644_n, witness644_m, witness644_k,
    IrregularHitchinDatum.isTypeI_iff, IrregularHitchinDatum.orderOf_cyclePerm]
  decide

/-- Concrete nonzero leading graded Cartan matrix $u_k = \mathrm{diag}(1, -1, 2, -2)$ in
$\mathfrak{sl}_4(\mathbb{C})$ for `(p, b, N) = (6, 4, 4)`. -/
noncomputable def witness644Leading : sl (Fin 4) ℂ :=
  gradedCartanSlOfNotDvd witness644 (l := witness644.k) (by simp)
    (fun i ↦ ((i.val + 1 : ℕ) : ℂ))

/-- On `(6, 4, 4)`, `witness644Leading` is a nonzero Cartan eigenvector with nontrivial
eigenvalue $\omega^1 = -1$ under `gradingConjAut witness644`. -/
theorem witness644Leading_spec :
    witness644Leading ≠ 0 ∧
      witness644Leading ∈ diagonalCartan (Fin 4) ℂ ∧
      gradingConjAut witness644 witness644Leading =
        (gradingPhase witness644.n ^ witness644.k) • witness644Leading ∧
      gradingConjAut witness644 witness644Leading ≠ witness644Leading := by
  have hnd : ¬ (witness644.n : ℤ) ∣ witness644.k := by simp
  have hmem : witness644Leading ∈ diagonalCartan (Fin 4) ℂ :=
    gradedCartanSlOfNotDvd_mem_diagonalCartan witness644 hnd _
  have heig : gradingConjAut witness644 witness644Leading =
      (gradingPhase witness644.n ^ witness644.k) • witness644Leading :=
    gradingConjAut_gradedCartanSlOfNotDvd witness644 hnd (fun i ↦ ((i.val + 1 : ℕ) : ℂ))
  have h00 : witness644Leading.val 0 0 = 1 := by
    have h := gradedCartanCoeff_apply_leading witness644 (fun i ↦ ((i.val + 1 : ℕ) : ℂ)) 0
      ⟨0, by simp⟩ ⟨0, by simp⟩
    simpa [witness644Leading, gradedCartanSlOfNotDvd, gradedCartanSl] using h
  have hne0 : witness644Leading ≠ 0 := by
    intro h0; have := congrArg (fun X : sl (Fin 4) ℂ ↦ X.val 0 0) h0; simp [h00] at this
  have hneSelf : gradingConjAut witness644 witness644Leading ≠ witness644Leading := by
    intro hfix; rw [heig] at hfix
    have hval := congrArg (fun X : sl (Fin 4) ℂ ↦ X.val 0 0) hfix
    have hn2 : witness644.n = 2 := witness644_spec.2.2.1
    have hk1 : witness644.k = 1 := witness644_spec.2.2.2.2.1
    rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, h00, mul_one, hn2, hk1, zpow_one,
      gradingPhase_two] at hval
    norm_num at hval
  exact ⟨hne0, hmem, heig, hneSelf⟩

theorem witness866_spec :
    witness866.p = 8 ∧ witness866.b = 6 ∧ witness866.n = 3 ∧
      witness866.m = 2 ∧ witness866.k = 1 ∧ witness866.IsTypeI ∧
      orderOf witness866.cyclePerm = 3 := by
  simp only [witness866_p, witness866_b, witness866_n, witness866_m, witness866_k,
    IrregularHitchinDatum.isTypeI_iff, IrregularHitchinDatum.orderOf_cyclePerm]
  decide

theorem witness345_spec :
    witness345.p = 3 ∧ witness345.b = 4 ∧ witness345.n = 4 ∧
      witness345.m = 1 ∧ witness345.k = -1 ∧ witness345.IsTypeII ∧
      orderOf witness345.cyclePerm = 4 := by
  simp only [witness345_p, witness345_b, witness345_n, witness345_m, witness345_k,
    IrregularHitchinDatum.isTypeII_iff, IrregularHitchinDatum.orderOf_cyclePerm]
  decide

/-- Concrete traceless unramified leading matrix `diag(1, -1, 0, 0)` on `(4, 2, 4)` satisfying
`∑ a_i = 0`. -/
theorem witness424_unramified_traceless :
    Matrix.trace (gradedCartanCoeff witness424 witness424.k
      (fun i ↦ if i.val = 0 then (1 : ℂ) else -1) 0) = 0 := by
  rw [trace_gradedCartanCoeff_unramified_iff witness424 witness424_spec.2.2.1,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else -1),
    witness424_spec.2.2.2.1]
  simp [Finset.sum_range_succ]

end Papers.arxiv_2311_12123
