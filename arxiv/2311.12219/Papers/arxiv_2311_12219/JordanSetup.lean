/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Spectral.RiccatiDecoupling.AnalyticRiccati
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Jordan Canonical Setup, Biorthogonal Duals, and Analytic Riccati Decoupling

This module formalizes the Jordan-block index carriers, the nilpotent block-diagonal matrix `N`,
the left biorthogonal matrices `\Sigma` and `\Sigma_c` for an arbitrary ambient row index type `n`,
the block partition of `D` into `D_{11}, D_{12}, D_{21}, D_{22}`, and analytic Riccati
decoupling at `t = 0` for Hongguo Xu's *Invariant subspace perturbation of a matrix with Jordan
blocks* (`main.tex`, `arXiv:2311.12219`, Section 2).

## Main declarations

* `Papers.arxiv_2311_12219.JordanIdx`, `Papers.arxiv_2311_12219.TailTopIdx`,
  `Papers.arxiv_2311_12219.TailSuccTopIdx`: dependent index types for Jordan blocks of sizes
  `1, ..., k` with multiplicities `s j` and trailing top-row slices.
* `Papers.arxiv_2311_12219.tailTopEquivSum`, `Papers.arxiv_2311_12219.tailSuccEquiv`:
  block-splitting equivalences for trailing top-row indices.
* `Papers.arxiv_2311_12219.jordanNilp`, `Papers.arxiv_2311_12219.jordanNilp_pow_apply`,
  `Papers.arxiv_2311_12219.jordanNilp_pow_eq_zero`,
  `Papers.arxiv_2311_12219.isNilpotent_jordanNilp`,
  `Papers.arxiv_2311_12219.charpoly_smul_one_add_jordanNilp`,
  `Papers.arxiv_2311_12219.isCoprime_charpoly_smul_add_jordanNilp`: nilpotent Jordan matrix `N`
  and coprimality of `(λ₀ • 1 + N).charpoly` with `A₂₂.charpoly` when `λ₀ ∉ spectrum ℂ A₂₂`.
* `Papers.arxiv_2311_12219.jordanInv`, `Papers.arxiv_2311_12219.jordanSigma`,
  `Papers.arxiv_2311_12219.jordanSigmaC`, biorthogonality identities,
  `Papers.arxiv_2311_12219.jordanD11`–`Papers.arxiv_2311_12219.jordanD22`, and
  `Papers.arxiv_2311_12219.exists_analyticAt_jordan_riccati_decoupling`: biorthogonal duals
  and holomorphic Riccati decoupling at `t = 0` under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{nila})` (`lines 323-332`): `JordanIdx`, `jordanNilp`, `isNilpotent_jordanNilp`,
  `charpoly_smul_one_add_jordanNilp`.
* `(\ref{ta})`–`(\ref{td})` (`lines 315-340`): `jordanInv`, `jordanSigma`, `jordanSigmaC`,
  `jordanSigma_conjTranspose_mul_xi`, `jordanSigma_conjTranspose_mul_xiC`,
  `jordanSigmaC_conjTranspose_mul_xi`, `jordanSigmaC_conjTranspose_mul_xiC`,
  `jordanD11`–`jordanD22`.
* `(\ref{simad})` (`lines 342-366`): `exists_analyticAt_jordan_riccati_decoupling`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Jordan block and tail top-row index types -/

section IndexTypes

/-- Column index type for `k` Jordan-block groups: `j : Fin k` selects block size `j.1 + 1`,
`Fin (j.1 + 1)` selects the subblock within the Jordan chain, and `Fin (s j)` selects the
multiplicity copy. -/
abbrev JordanIdx {k : ℕ} (s : Fin k → ℕ) : Type :=
  (j : Fin k) × Fin (j.1 + 1) × Fin (s j)

/-- Trailing top-row index type for blocks `j ≥ i`, corresponding to `\wt\Xi_i` and `W_i`. -/
abbrev TailTopIdx {k : ℕ} (s : Fin k → ℕ) (i : Fin k) : Type :=
  (j : { j : Fin k // i ≤ j }) × Fin (s j.1)

/-- Strictly trailing top-row index type for blocks `j > ρ`, corresponding to `W_{ρ+1}` and
`G_j^{(ρ)}`. -/
abbrev TailSuccTopIdx {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Type :=
  (j : { j : Fin k // ρ < j }) × Fin (s j.1)

/-- Splitting equivalence `TailTopIdx s ρ ≃ Fin (s ρ) ⊕ TailSuccTopIdx s ρ` separating the
leading `ρ`-block from strictly larger blocks `j > ρ`. -/
@[expose] def tailTopEquivSum {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    TailTopIdx s ρ ≃ Fin (s ρ) ⊕ TailSuccTopIdx s ρ where
  toFun p :=
    if h : p.1.1 = ρ then .inl (p.2.cast (congrArg s h))
    else .inr ⟨⟨p.1.1, lt_of_le_of_ne p.1.2 (Ne.symm h)⟩, p.2⟩
  invFun := Sum.elim (fun r ↦ ⟨⟨ρ, le_rfl⟩, r⟩) (fun q ↦ ⟨⟨q.1.1, q.1.2.le⟩, q.2⟩)
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, r⟩
    by_cases h : j = ρ
    · subst h; simp
    · simp [h]
  right_inv x := by
    rcases x with r | ⟨⟨j, hj⟩, r⟩
    · simp
    · simp [ne_of_gt hj]

/-- Definitional unfolding of `tailTopEquivSum`. -/
theorem tailTopEquivSum_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    tailTopEquivSum s ρ =
      { toFun := fun p ↦
          if h : p.1.1 = ρ then .inl (p.2.cast (congrArg s h))
          else .inr ⟨⟨p.1.1, lt_of_le_of_ne p.1.2 (Ne.symm h)⟩, p.2⟩
        invFun := Sum.elim (fun r ↦ ⟨⟨ρ, le_rfl⟩, r⟩) (fun q ↦ ⟨⟨q.1.1, q.1.2.le⟩, q.2⟩)
        left_inv := (tailTopEquivSum s ρ).left_inv
        right_inv := (tailTopEquivSum s ρ).right_inv } := rfl

/-- Evaluation of `tailTopEquivSum` on the leading `ρ` block (`j.1 = ρ`). -/
@[simp, grind =]
theorem tailTopEquivSum_apply_eq {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (j : { j : Fin k // ρ ≤ j }) (r : Fin (s j.1)) (h : j.1 = ρ) :
    tailTopEquivSum s ρ ⟨j, r⟩ = .inl (r.cast (congrArg s h)) := by
  simp [tailTopEquivSum, h]

/-- Evaluation of `tailTopEquivSum` on strictly larger blocks (`ρ < j.1`). -/
@[simp, grind =]
theorem tailTopEquivSum_apply_gt {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (j : { j : Fin k // ρ ≤ j }) (r : Fin (s j.1)) (h : ρ < j.1) :
    tailTopEquivSum s ρ ⟨j, r⟩ = .inr ⟨⟨j.1, h⟩, r⟩ := by
  simp [tailTopEquivSum, ne_of_gt h]

/-- Inverse of `tailTopEquivSum` on `.inl r`. -/
@[simp, grind =]
theorem tailTopEquivSum_symm_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (r : Fin (s ρ)) :
    (tailTopEquivSum s ρ).symm (.inl r) = ⟨⟨ρ, le_rfl⟩, r⟩ := rfl

/-- Inverse of `tailTopEquivSum` on `.inr q`. -/
@[simp, grind =]
theorem tailTopEquivSum_symm_inr {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (q : TailSuccTopIdx s ρ) :
    (tailTopEquivSum s ρ).symm (.inr q) = ⟨⟨q.1.1, q.1.2.le⟩, q.2⟩ := rfl

/-- Equivalence identifying `TailSuccTopIdx s ρ` with `TailTopIdx s ⟨ρ.1 + 1, hρ⟩` whenever
`ρ.1 + 1 < k`. -/
@[expose] def tailSuccEquiv {k : ℕ} (s : Fin k → ℕ) {ρ : Fin k} (hρ : ρ.1 + 1 < k) :
    TailSuccTopIdx s ρ ≃ TailTopIdx s ⟨ρ.1 + 1, hρ⟩ where
  toFun p := ⟨⟨p.1.1, Nat.succ_le_of_lt p.1.2⟩, p.2⟩
  invFun p := ⟨⟨p.1.1, Nat.lt_of_succ_le p.1.2⟩, p.2⟩
  left_inv p := by rcases p with ⟨⟨j, hj⟩, r⟩; rfl
  right_inv p := by rcases p with ⟨⟨j, hj⟩, r⟩; rfl

/-- Definitional unfolding of `tailSuccEquiv`. -/
theorem tailSuccEquiv_def {k : ℕ} (s : Fin k → ℕ) {ρ : Fin k} (hρ : ρ.1 + 1 < k) :
    tailSuccEquiv s hρ =
      { toFun := fun p ↦ ⟨⟨p.1.1, Nat.succ_le_of_lt p.1.2⟩, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1.1, Nat.lt_of_succ_le p.1.2⟩, p.2⟩
        left_inv := (tailSuccEquiv s hρ).left_inv
        right_inv := (tailSuccEquiv s hρ).right_inv } := rfl

/-- Forward application of `tailSuccEquiv`. -/
@[simp, grind =]
theorem tailSuccEquiv_apply {k : ℕ} (s : Fin k → ℕ) {ρ : Fin k} (hρ : ρ.1 + 1 < k)
    (p : TailSuccTopIdx s ρ) :
    tailSuccEquiv s hρ p = ⟨⟨p.1.1, Nat.succ_le_of_lt p.1.2⟩, p.2⟩ := rfl

/-- Inverse application of `tailSuccEquiv`. -/
@[simp, grind =]
theorem tailSuccEquiv_symm_apply {k : ℕ} (s : Fin k → ℕ) {ρ : Fin k} (hρ : ρ.1 + 1 < k)
    (p : TailTopIdx s ⟨ρ.1 + 1, hρ⟩) :
    (tailSuccEquiv s hρ).symm p = ⟨⟨p.1.1, Nat.lt_of_succ_le p.1.2⟩, p.2⟩ := rfl

end IndexTypes

/-! ### 2. Jordan nilpotent matrix `N` and spectral coprimality -/

section JordanNilpotent

/-- Block-diagonal Jordan nilpotent matrix `N = diag(N₁, ..., N_k)` (`(\ref{nila})`), where
the `j`-th block `N_j` has `j.1 + 1` subblocks of size `s j` with identity blocks on the first
block superdiagonal. -/
def jordanNilp {k : ℕ} (s : Fin k → ℕ) : Matrix (JordanIdx s) (JordanIdx s) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 ∧ (p.2.1 : ℕ) + 1 = (q.2.1 : ℕ) ∧ (p.2.2 : ℕ) = (q.2.2 : ℕ) then 1 else 0

/-- Definitional unfolding of `jordanNilp`. -/
theorem jordanNilp_def {k : ℕ} (s : Fin k → ℕ) :
    jordanNilp s = Matrix.of fun p q ↦
      if p.1 = q.1 ∧ (p.2.1 : ℕ) + 1 = (q.2.1 : ℕ) ∧ (p.2.2 : ℕ) = (q.2.2 : ℕ)
      then 1 else 0 := by rfl

/-- Entrywise formula for `jordanNilp`. -/
@[simp, grind =]
theorem jordanNilp_apply {k : ℕ} (s : Fin k → ℕ) (p q : JordanIdx s) :
    jordanNilp s p q =
      if p.1 = q.1 ∧ (p.2.1 : ℕ) + 1 = (q.2.1 : ℕ) ∧ (p.2.2 : ℕ) = (q.2.2 : ℕ)
      then 1 else 0 := by rfl

/-- Closed-form entrywise formula for every `m`-th power `(jordanNilp s) ^ m`. -/
theorem jordanNilp_pow_apply {k : ℕ} (s : Fin k → ℕ) (m : ℕ) (p q : JordanIdx s) :
    (jordanNilp s ^ m) p q =
      if p.1 = q.1 ∧ (p.2.1 : ℕ) + m = (q.2.1 : ℕ) ∧ (p.2.2 : ℕ) = (q.2.2 : ℕ)
      then 1 else 0 := by
  induction m generalizing p q with
  | zero =>
    simp only [pow_zero, add_zero, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      split_ifs with hcond
      · exfalso; apply hpq
        rcases p with ⟨j₁, l₁, u₁⟩; rcases q with ⟨j₂, l₂, u₂⟩
        obtain ⟨hj, hl, hu⟩ := hcond
        simp only at hj hl hu; subst hj
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl) (Fin.ext hu)))
      · rfl
  | succ m ih =>
    rcases p with ⟨j₁, l₁, u₁⟩
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, jordanNilp_apply]
    by_cases hcond : j₁ = q.1 ∧ (l₁ : ℕ) + (m + 1) = (q.2.1 : ℕ) ∧ (u₁ : ℕ) = (q.2.2 : ℕ)
    · simp only [hcond]
      obtain ⟨hj, hl, hu⟩ := hcond
      rw [Finset.sum_eq_single ⟨j₁, ⟨(l₁ : ℕ) + m, by omega⟩, u₁⟩]
      · simp [hj, hu, show (l₁ : ℕ) + m + 1 = (q.2.1 : ℕ) by omega]
      · rintro ⟨j', l', u'⟩ _ hne
        by_cases h1 : j₁ = j' ∧ (l₁ : ℕ) + m = (l' : ℕ) ∧ (u₁ : ℕ) = (u' : ℕ)
        · exfalso; apply hne
          obtain ⟨hj₁, hl₁, hu₁⟩ := h1; subst hj₁
          exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hl₁.symm) (Fin.ext hu₁.symm)))
        · split_ifs with h1' <;> simp_all
      · intro hr₀; exact absurd (Finset.mem_univ _) hr₀
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero
      rintro ⟨j', l', u'⟩ _
      split_ifs with h1 h2
      · exfalso; apply hcond
        exact ⟨h1.1.trans h2.1, by omega, h1.2.2.trans h2.2.2⟩
      · simp
      · simp
      · simp

/-- `jordanNilp s` is nilpotent of index at most `k`. -/
theorem jordanNilp_pow_eq_zero {k : ℕ} (s : Fin k → ℕ) : jordanNilp s ^ k = 0 := by
  ext p q
  rw [jordanNilp_pow_apply, Matrix.zero_apply]
  split_ifs with h
  · rcases h with ⟨_, hl, _⟩
    have h1 : (q.2.1 : ℕ) < q.1.1 + 1 := q.2.1.isLt
    have h2 : q.1.1 < k := q.1.isLt
    omega
  · rfl

/-- `jordanNilp s` is nilpotent. -/
theorem isNilpotent_jordanNilp {k : ℕ} (s : Fin k → ℕ) : IsNilpotent (jordanNilp s) :=
  ⟨k, jordanNilp_pow_eq_zero s⟩

/-- Characteristic polynomial of the Jordan matrix `lam₀ • 1 + jordanNilp s`. -/
theorem charpoly_smul_one_add_jordanNilp {k : ℕ} (s : Fin k → ℕ) (lam₀ : ℂ) :
    (lam₀ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) + jordanNilp s).charpoly =
      (X - C lam₀) ^ Fintype.card (JordanIdx s) := by
  let b : JordanIdx s → ℕ := fun p ↦ (p.2.1 : ℕ)
  let M : Matrix (JordanIdx s) (JordanIdx s) ℂ := lam₀ • 1 + jordanNilp s
  have htri : M.BlockTriangular b := by
    intro p q hpq
    have hp_ne : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hpq
    simp only [M, b] at hpq ⊢
    simp [hp_ne, show (p.2.1 : ℕ) + 1 ≠ (q.2.1 : ℕ) by omega]
  rw [htri.charpoly]
  have hblk (a : ℕ) :
      M.toSquareBlock b a = Matrix.diagonal (fun _ : { p : JordanIdx s // b p = a } ↦ lam₀) := by
    ext ⟨p, hp⟩ ⟨q, hq⟩
    simp only [M, b, toSquareBlock_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      jordanNilp_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, diagonal_apply, Subtype.ext_iff]
      at hp hq ⊢
    have hne : (p.2.1 : ℕ) + 1 ≠ (q.2.1 : ℕ) := by omega
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, hne]
  simp_rw [hblk, charpoly_diagonal, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.card_univ]; symm
  simpa only [Finset.card_univ, Fintype.card_subtype] using
    Finset.card_eq_sum_card_fiberwise (f := b) (s := Finset.univ)
      (t := Finset.univ.image b) (fun x _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ x))

/-- Whenever `lam₀ ∉ spectrum ℂ A₂₂`, the characteristic polynomial of `lam₀ • 1 + jordanNilp s` is
coprime to `A₂₂.charpoly`. -/
theorem isCoprime_charpoly_smul_add_jordanNilp {mc : Type*} [Fintype mc] [DecidableEq mc]
    {k : ℕ} {s : Fin k → ℕ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} (hSpec : lam₀ ∉ spectrum ℂ A₂₂) :
    IsCoprime (lam₀ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) + jordanNilp s).charpoly
      A₂₂.charpoly := by
  rw [charpoly_smul_one_add_jordanNilp]
  have hnotRoot : ¬ A₂₂.charpoly.IsRoot lam₀ := by
    rwa [← Matrix.mem_spectrum_iff_isRoot_charpoly]
  have heval : A₂₂.charpoly.eval lam₀ ≠ 0 := hnotRoot
  have hdiv : (X - C lam₀) * (A₂₂.charpoly /ₘ (X - C lam₀)) + C (A₂₂.charpoly.eval lam₀) =
      A₂₂.charpoly := by
    rw [← Polynomial.modByMonic_X_sub_C_eq_C_eval A₂₂.charpoly lam₀, add_comm]
    exact Polynomial.modByMonic_add_div A₂₂.charpoly (X - C lam₀)
  refine IsCoprime.pow_left ⟨-C (A₂₂.charpoly.eval lam₀)⁻¹ * (A₂₂.charpoly /ₘ (X - C lam₀)),
    C (A₂₂.charpoly.eval lam₀)⁻¹, ?_⟩
  have hsub : A₂₂.charpoly - (X - C lam₀) * (A₂₂.charpoly /ₘ (X - C lam₀)) =
      C (A₂₂.charpoly.eval lam₀) :=
    sub_eq_iff_eq_add'.mpr hdiv.symm
  calc
    (-C (A₂₂.charpoly.eval lam₀)⁻¹ * (A₂₂.charpoly /ₘ (X - C lam₀))) * (X - C lam₀) +
        C (A₂₂.charpoly.eval lam₀)⁻¹ * A₂₂.charpoly
      = C (A₂₂.charpoly.eval lam₀)⁻¹ *
          (A₂₂.charpoly - (X - C lam₀) * (A₂₂.charpoly /ₘ (X - C lam₀))) := by ring
    _ = C (A₂₂.charpoly.eval lam₀)⁻¹ * C (A₂₂.charpoly.eval lam₀) := by rw [hsub]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ heval, C_1]

end JordanNilpotent

/-! ### 3. Biorthogonal left matrices and analytic Riccati decoupling -/

section BiorthogonalRiccati

open scoped Matrix.Norms.Elementwise

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Explicit inverse matrix `[\Xi\ \Xi_c]^{-1}` for `fromCols Ξ Ξc : Matrix n (JordanIdx s ⊕ mc) ℂ`
whenever `(fromCols Ξ Ξc).toLin'` is bijective (returning `0` otherwise). -/
noncomputable def jordanInv (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    Matrix (JordanIdx s ⊕ mc) n ℂ :=
  @dite _ (Function.Bijective (fromCols Ξ Ξc).toLin') (Classical.propDecidable _)
    (fun h ↦ LinearMap.toMatrix' (LinearEquiv.ofBijective _ h).symm.toLinearMap)
    (fun _ ↦ 0)

/-- Definitional unfolding of `jordanInv`. -/
theorem jordanInv_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    jordanInv Ξ Ξc =
      @dite _ (Function.Bijective (fromCols Ξ Ξc).toLin') (Classical.propDecidable _)
        (fun h ↦ LinearMap.toMatrix' (LinearEquiv.ofBijective _ h).symm.toLinearMap)
        (fun _ ↦ 0) := by rfl

/-- Left inverse identity `jordanInv Ξ Ξc * fromCols Ξ Ξc = 1` when `fromCols Ξ Ξc` has
bijective linear map. -/
theorem jordanInv_mul_fromCols {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    jordanInv Ξ Ξc * fromCols Ξ Ξc = 1 := by
  rw [jordanInv_def]
  split_ifs
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun v ↦ ?_
  exact (LinearEquiv.ofBijective _ ‹_›).symm_apply_apply v

/-- Right inverse identity `fromCols Ξ Ξc * jordanInv Ξ Ξc = 1` when `fromCols Ξ Ξc` has
bijective linear map. -/
theorem fromCols_mul_jordanInv {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    fromCols Ξ Ξc * jordanInv Ξ Ξc = 1 := by
  rw [jordanInv_def]
  split_ifs
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun v ↦ ?_
  exact (LinearEquiv.ofBijective _ ‹_›).apply_symm_apply v

/-- Over a square row type `JordanIdx s ⊕ mc`, `Function.Bijective M.toLin'` is
equivalent to `IsUnit M`. -/
theorem bijective_toLin'_iff_isUnit {M : Matrix (JordanIdx s ⊕ mc) (JordanIdx s ⊕ mc) ℂ} :
    Function.Bijective M.toLin' ↔ IsUnit M := by
  constructor
  · intro hBij
    let N := LinearMap.toMatrix' (LinearEquiv.ofBijective _ hBij).symm.toLinearMap
    have hL : N * M = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      refine LinearMap.ext fun v ↦ ?_
      exact (LinearEquiv.ofBijective _ hBij).symm_apply_apply v
    have hR : M * N = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      refine LinearMap.ext fun v ↦ ?_
      exact (LinearEquiv.ofBijective _ hBij).apply_symm_apply v
    exact ⟨⟨M, N, hR, hL⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u⁻¹.val *ᵥ y, ?_⟩⟩
    · have := congrArg (u⁻¹.val.toLin') hxy
      simpa [← Matrix.toLin'_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul] using this
    · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, u.mul_inv,
        Matrix.one_mulVec]

/-- Over a square row type `JordanIdx s ⊕ mc`, `jordanInv Ξ Ξc = (fromCols Ξ Ξc)⁻¹` whenever
`IsUnit (fromCols Ξ Ξc)`. -/
theorem jordanInv_eq_inv {Ξ : Matrix (JordanIdx s ⊕ mc) (JordanIdx s) ℂ}
    {Ξc : Matrix (JordanIdx s ⊕ mc) mc ℂ} (hInv : IsUnit (fromCols Ξ Ξc)) :
    jordanInv Ξ Ξc = (fromCols Ξ Ξc)⁻¹ := by
  have hBij : Function.Bijective (fromCols Ξ Ξc).toLin' := bijective_toLin'_iff_isUnit.mpr hInv
  have hL := jordanInv_mul_fromCols hBij
  calc
    jordanInv Ξ Ξc = jordanInv Ξ Ξc * (fromCols Ξ Ξc * (fromCols Ξ Ξc)⁻¹) := by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]
    _ = (jordanInv Ξ Ξc * fromCols Ξ Ξc) * (fromCols Ξ Ξc)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (fromCols Ξ Ξc)⁻¹ := by rw [hL, Matrix.one_mul]

/-- Left biorthogonal Jordan matrix `\Sigma` (`(\ref{ta})`–`(\ref{td})`) extracted from the top
block of `[\Xi\ \Xi_c]^{-*}`. -/
noncomputable def jordanSigma (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    Matrix n (JordanIdx s) ℂ :=
  Matrix.of fun r p ↦ star (jordanInv Ξ Ξc (.inl p) r)

/-- Definitional unfolding of `jordanSigma`. -/
theorem jordanSigma_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    jordanSigma Ξ Ξc = Matrix.of fun r p ↦ star (jordanInv Ξ Ξc (.inl p) r) := by rfl

/-- Entrywise formula for `jordanSigma`. -/
@[simp, grind =]
theorem jordanSigma_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (r : n) (p : JordanIdx s) :
    jordanSigma Ξ Ξc r p = star (jordanInv Ξ Ξc (.inl p) r) := by rfl

/-- Left complementary biorthogonal matrix `\Sigma_c` (`(\ref{ta})`–`(\ref{td})`) extracted from
the bottom block of `[\Xi\ \Xi_c]^{-*}`. -/
noncomputable def jordanSigmaC (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    Matrix n mc ℂ :=
  Matrix.of fun r c ↦ star (jordanInv Ξ Ξc (.inr c) r)

/-- Definitional unfolding of `jordanSigmaC`. -/
theorem jordanSigmaC_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    jordanSigmaC Ξ Ξc = Matrix.of fun r c ↦ star (jordanInv Ξ Ξc (.inr c) r) := by rfl

/-- Entrywise formula for `jordanSigmaC`. -/
@[simp, grind =]
theorem jordanSigmaC_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (r : n) (c : mc) :
    jordanSigmaC Ξ Ξc r c = star (jordanInv Ξ Ξc (.inr c) r) := by rfl

/-- `jordanInv Ξ Ξc` expressed in block-row conjugate-transpose form
`fromRows (jordanSigma Ξ Ξc)ᴴ (jordanSigmaC Ξ Ξc)ᴴ`. -/
theorem jordanInv_eq_fromRows (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) :
    jordanInv Ξ Ξc = fromRows (jordanSigma Ξ Ξc)ᴴ (jordanSigmaC Ξ Ξc)ᴴ := by
  ext (p | c) r <;> simp

/-- Biorthogonality identity `(jordanSigma Ξ Ξc)ᴴ * Ξ = 1` (`(\ref{ta})`). -/
theorem jordanSigma_conjTranspose_mul_xi {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    (jordanSigma Ξ Ξc)ᴴ * Ξ = 1 := by
  have h := jordanInv_mul_fromCols hBij
  rw [jordanInv_eq_fromRows, fromRows_mul_fromCols] at h
  ext i j
  simpa [Matrix.one_apply] using congrFun (congrFun h (.inl i)) (.inl j)

/-- Biorthogonality identity `(jordanSigma Ξ Ξc)ᴴ * Ξc = 0` (`(\ref{tb})`). -/
theorem jordanSigma_conjTranspose_mul_xiC {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    (jordanSigma Ξ Ξc)ᴴ * Ξc = 0 := by
  have h := jordanInv_mul_fromCols hBij
  rw [jordanInv_eq_fromRows, fromRows_mul_fromCols] at h
  ext i j
  simpa using congrFun (congrFun h (.inl i)) (.inr j)

/-- Biorthogonality identity `(jordanSigmaC Ξ Ξc)ᴴ * Ξ = 0` (`(\ref{tc})`). -/
theorem jordanSigmaC_conjTranspose_mul_xi {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    (jordanSigmaC Ξ Ξc)ᴴ * Ξ = 0 := by
  have h := jordanInv_mul_fromCols hBij
  rw [jordanInv_eq_fromRows, fromRows_mul_fromCols] at h
  ext i j
  simpa using congrFun (congrFun h (.inr i)) (.inl j)

/-- Biorthogonality identity `(jordanSigmaC Ξ Ξc)ᴴ * Ξc = 1` (`(\ref{td})`). -/
theorem jordanSigmaC_conjTranspose_mul_xiC {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    (jordanSigmaC Ξ Ξc)ᴴ * Ξc = 1 := by
  have h := jordanInv_mul_fromCols hBij
  rw [jordanInv_eq_fromRows, fromRows_mul_fromCols] at h
  ext i j
  simpa [Matrix.one_apply] using congrFun (congrFun h (.inr i)) (.inr j)

/-- Resolution of the identity `Ξ * (jordanSigma Ξ Ξc)ᴴ + Ξc * (jordanSigmaC Ξ Ξc)ᴴ = 1`. -/
theorem xi_mul_jordanSigma_conjTranspose_add {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    Ξ * (jordanSigma Ξ Ξc)ᴴ + Ξc * (jordanSigmaC Ξ Ξc)ᴴ = 1 := by
  have h := fromCols_mul_jordanInv hBij
  rwa [jordanInv_eq_fromRows, fromCols_mul_fromRows] at h

omit [Fintype n] [DecidableEq n] in
/-- `Ξ` has full column rank `Fintype.card (JordanIdx s)` whenever `(fromCols Ξ Ξc).toLin'` is
bijective. -/
theorem rank_xi_eq_card [Finite n] {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin') :
    Ξ.rank = Fintype.card (JordanIdx s) := by
  classical
  have := Fintype.ofFinite n
  refine le_antisymm Ξ.rank_le_card_width ?_
  rw [← rank_one (R := ℂ) (n := JordanIdx s), ← jordanSigma_conjTranspose_mul_xi hBij]
  exact rank_mul_le_right _ _

/-- `(1,1)` block `D₁₁ = \Sigma^* D \Xi` of `[\Xi\ \Xi_c]^{-1} D [\Xi\ \Xi_c]`. -/
noncomputable def jordanD11 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) : Matrix (JordanIdx s) (JordanIdx s) ℂ :=
  (jordanSigma Ξ Ξc)ᴴ * D * Ξ

/-- Definitional unfolding of `jordanD11`. -/
theorem jordanD11_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) :
    jordanD11 Ξ Ξc D = (jordanSigma Ξ Ξc)ᴴ * D * Ξ := by rfl

/-- `(1,2)` block `D₁₂ = \Sigma^* D \Xi_c` of `[\Xi\ \Xi_c]^{-1} D [\Xi\ \Xi_c]`. -/
noncomputable def jordanD12 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) : Matrix (JordanIdx s) mc ℂ :=
  (jordanSigma Ξ Ξc)ᴴ * D * Ξc

/-- Definitional unfolding of `jordanD12`. -/
theorem jordanD12_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) :
    jordanD12 Ξ Ξc D = (jordanSigma Ξ Ξc)ᴴ * D * Ξc := by rfl

/-- `(2,1)` block `D₂₁ = \Sigma_c^* D \Xi` of `[\Xi\ \Xi_c]^{-1} D [\Xi\ \Xi_c]`. -/
noncomputable def jordanD21 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) : Matrix mc (JordanIdx s) ℂ :=
  (jordanSigmaC Ξ Ξc)ᴴ * D * Ξ

/-- Definitional unfolding of `jordanD21`. -/
theorem jordanD21_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) :
    jordanD21 Ξ Ξc D = (jordanSigmaC Ξ Ξc)ᴴ * D * Ξ := by rfl

/-- `(2,2)` block `D₂₂ = \Sigma_c^* D \Xi_c` of `[\Xi\ \Xi_c]^{-1} D [\Xi\ \Xi_c]`. -/
noncomputable def jordanD22 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) : Matrix mc mc ℂ :=
  (jordanSigmaC Ξ Ξc)ᴴ * D * Ξc

/-- Definitional unfolding of `jordanD22`. -/
theorem jordanD22_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) :
    jordanD22 Ξ Ξc D = (jordanSigmaC Ξ Ξc)ᴴ * D * Ξc := by rfl

/-- Similarity transformation of `D` by `fromCols Ξ Ξc`. -/
theorem jordanInv_mul_fromCols_eq_fromBlocks (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) :
    jordanInv Ξ Ξc * D * fromCols Ξ Ξc =
      fromBlocks (jordanD11 Ξ Ξc D) (jordanD12 Ξ Ξc D) (jordanD21 Ξ Ξc D) (jordanD22 Ξ Ξc D) := by
  rw [jordanInv_eq_fromRows, Matrix.mul_assoc, mul_fromCols, fromRows_mul_fromCols,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    jordanD11_def, jordanD12_def, jordanD21_def, jordanD22_def]

/-- Similarity and invariant-block identities for `A` satisfying `(\ref{ta})`. -/
theorem jordanInv_mul_A_fromCols_eq {A : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ}
    {Ξc : Matrix n mc ℂ} {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ}
    (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂) :
    jordanInv Ξ Ξc * A * fromCols Ξ Ξc = fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂ ∧
      A * Ξ = Ξ * (lam₀ • 1 + jordanNilp s) ∧
      A * Ξc = Ξc * A₂₂ ∧
      (jordanSigma Ξ Ξc)ᴴ * A * Ξ = lam₀ • 1 + jordanNilp s := by
  have hsim : jordanInv Ξ Ξc * A * fromCols Ξ Ξc =
      fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂ := by
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, jordanInv_mul_fromCols hBij, Matrix.one_mul]
  have hcols :
      fromCols (A * Ξ) (A * Ξc) = fromCols (Ξ * (lam₀ • 1 + jordanNilp s)) (Ξc * A₂₂) := by
    simpa [mul_fromCols, fromCols_mul_fromBlocks] using hA
  obtain ⟨hAΞ, hAΞc⟩ := (fromCols_ext_iff _ _ _ _).mp hcols
  refine ⟨hsim, hAΞ, hAΞc, ?_⟩
  rw [Matrix.mul_assoc, hAΞ, ← Matrix.mul_assoc, jordanSigma_conjTranspose_mul_xi hBij,
    Matrix.one_mul]

private lemma bijective_toLin'_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR : IsUnit R) : Function.Bijective R.toLin' := by
  rcases hR with ⟨u, rfl⟩
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u⁻¹.val *ᵥ y, ?_⟩⟩
  · have := congrArg (u⁻¹.val.toLin') hxy
    simpa [← Matrix.toLin'_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul] using this
  · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, u.mul_inv,
      Matrix.one_mulVec]

omit [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc] in
/-- Right-multiplying a bijective `Matrix m₁ m₂ ℂ` by a square unit preserves `toLin'`
bijectivity. -/
theorem bijective_toLin'_mul_of_isUnit {m₁ m₂ : Type*} [Fintype m₂] [DecidableEq m₂]
    {M : Matrix m₁ m₂ ℂ} {R : Matrix m₂ m₂ ℂ}
    (hM : Function.Bijective M.toLin') (hR : IsUnit R) :
    Function.Bijective (M * R).toLin' := by
  rw [Matrix.toLin'_mul]
  exact hM.comp (bijective_toLin'_of_isUnit hR)

/-- **Analytic Riccati decoupling for Jordan blocks** (`(\ref{simad})`): when
`fromCols Ξ Ξc` is invertible (bijective linear map),
`A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂`,
and `lam₀ ∉ spectrum ℂ A₂₂`, there exists `P : ℂ → Matrix mc (JordanIdx s) ℂ` analytic at `0` with
`P 0 = 0`, solving the Riccati equation near `0`, decoupling `(A + t • D)` into upper
block-triangular form on `fromCols (Ξ + Ξc * P t) Ξc`, keeping `(fromCols (Ξ + Ξc * P t) Ξc).toLin'`
bijective and `Ξ + Ξc * P t` of full column rank, and satisfying the first-order derivative
Sylvester equation at `t = 0`. -/
theorem exists_analyticAt_jordan_riccati_decoupling
    {A D : Matrix n n ℂ} {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {A₂₂ : Matrix mc mc ℂ} {lam₀ : ℂ} (hBij : Function.Bijective (fromCols Ξ Ξc).toLin')
    (hA : A * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks (lam₀ • 1 + jordanNilp s) 0 0 A₂₂)
    (hSpec : lam₀ ∉ spectrum ℂ A₂₂) :
    ∃ P : ℂ → Matrix mc (JordanIdx s) ℂ,
      AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧
      (∀ᶠ t in nhds 0,
        (A₂₂ + t • jordanD22 Ξ Ξc D) * P t -
          P t * (lam₀ • 1 + jordanNilp s + t • jordanD11 Ξ Ξc D) -
          t • (P t * jordanD12 Ξ Ξc D * P t) + t • jordanD21 Ξ Ξc D = 0 ∧
        (A + t • D) * fromCols (Ξ + Ξc * P t) Ξc =
          fromCols (Ξ + Ξc * P t) Ξc *
            fromBlocks
              (lam₀ • 1 + jordanNilp s + t • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t))
              (t • jordanD12 Ξ Ξc D) 0
              (A₂₂ + t • (jordanD22 Ξ Ξc D - P t * jordanD12 Ξ Ξc D)) ∧
        (A + t • D) * (Ξ + Ξc * P t) =
          (Ξ + Ξc * P t) *
            (lam₀ • 1 + jordanNilp s + t • (jordanD11 Ξ Ξc D + jordanD12 Ξ Ξc D * P t)) ∧
        Function.Bijective (fromCols (Ξ + Ξc * P t) Ξc).toLin' ∧
        (Ξ + Ξc * P t).rank = Fintype.card (JordanIdx s)) ∧
      A₂₂ * deriv P 0 - deriv P 0 * (lam₀ • 1 + jordanNilp s) + jordanD21 Ξ Ξc D = 0 := by
  let A₁₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ := lam₀ • 1 + jordanNilp s
  let D₁₁ := jordanD11 Ξ Ξc D; let D₁₂ := jordanD12 Ξ Ξc D
  let D₂₁ := jordanD21 Ξ Ξc D; let D₂₂ := jordanD22 Ξ Ξc D
  let M₁₁ : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ := fun t ↦ A₁₁ + t • D₁₁
  let M₁₂ : ℂ → Matrix (JordanIdx s) mc ℂ := fun t ↦ t • D₁₂
  let M₂₁ : ℂ → Matrix mc (JordanIdx s) ℂ := fun t ↦ t • D₂₁
  let M₂₂ : ℂ → Matrix mc mc ℂ := fun t ↦ A₂₂ + t • D₂₂
  have hAn₁₁ : AnalyticAt ℂ M₁₁ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hAn₁₂ : AnalyticAt ℂ M₁₂ 0 := analyticAt_id.smul analyticAt_const
  have hAn₂₁ : AnalyticAt ℂ M₂₁ 0 := analyticAt_id.smul analyticAt_const
  have hAn₂₂ : AnalyticAt ℂ M₂₂ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hM₂₁0 : M₂₁ 0 = 0 := by simp [M₂₁]
  have hcop : IsCoprime (M₁₁ 0).charpoly (M₂₂ 0).charpoly := by
    simpa [M₁₁, M₂₂, A₁₁] using isCoprime_charpoly_smul_add_jordanNilp (s := s) hSpec
  obtain ⟨P, hP_an, hP0, hP_ev, hP_deriv⟩ :=
    exists_analyticAt_riccati_decoupling hAn₁₁ hAn₁₂ hAn₂₁ hAn₂₂ hM₂₁0 hcop
  have hderiv21 : deriv M₂₁ 0 = D₂₁ := by
    rw [show M₂₁ = ContinuousLinearMap.toSpanSingleton ℂ D₂₁ from rfl,
      deriv, ContinuousLinearMap.fderiv]; simp
  have hD_sim : D * fromCols Ξ Ξc = fromCols Ξ Ξc * fromBlocks D₁₁ D₁₂ D₂₁ D₂₂ := by
    calc
      D * fromCols Ξ Ξc = (fromCols Ξ Ξc * jordanInv Ξ Ξc) * (D * fromCols Ξ Ξc) := by
        rw [fromCols_mul_jordanInv hBij, Matrix.one_mul]
      _ = fromCols Ξ Ξc * (jordanInv Ξ Ξc * D * fromCols Ξ Ξc) := by
        simp only [Matrix.mul_assoc]
      _ = fromCols Ξ Ξc * fromBlocks D₁₁ D₁₂ D₂₁ D₂₂ := by
        rw [jordanInv_mul_fromCols_eq_fromBlocks]
  refine ⟨P, hP_an, hP0, ?_, ?_⟩
  · filter_upwards [hP_ev] with t ⟨hRic, hBlk⟩
    have hRic' :
        (A₂₂ + t • D₂₂) * P t - P t * (A₁₁ + t • D₁₁) - t • (P t * D₁₂ * P t) + t • D₂₁ = 0 := by
      simpa [M₁₁, M₁₂, M₂₁, M₂₂, Matrix.mul_smul, Matrix.smul_mul] using hRic
    have hShear : fromCols (Ξ + Ξc * P t) Ξc = fromCols Ξ Ξc * fromBlocks 1 0 (P t) 1 := by
      simp [fromCols_mul_fromBlocks]
    have hSim :
        (A + t • D) * fromCols (Ξ + Ξc * P t) Ξc =
          fromCols (Ξ + Ξc * P t) Ξc *
            fromBlocks (A₁₁ + t • (D₁₁ + D₁₂ * P t)) (t • D₁₂) 0
              (A₂₂ + t • (D₂₂ - P t * D₁₂)) := by
      have hM_eq : (A + t • D) * fromCols Ξ Ξc =
          fromCols Ξ Ξc * fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) := by
        rw [Matrix.add_mul, hA, Matrix.smul_mul, hD_sim, ← Matrix.mul_smul, ← Matrix.mul_add]
        congr 1; ext (i | i) (j | j) <;> simp [M₁₁, M₁₂, M₂₁, M₂₂, A₁₁]
      rw [hShear, ← Matrix.mul_assoc, hM_eq, Matrix.mul_assoc, hBlk, ← Matrix.mul_assoc, ← hShear]
      congr 1; simp only [M₁₁, M₁₂, M₂₂, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
      congr 1 <;> abel
    have hInvCol : (A + t • D) * (Ξ + Ξc * P t) =
        (Ξ + Ξc * P t) * (A₁₁ + t • (D₁₁ + D₁₂ * P t)) := by
      have hcols : fromCols ((A + t • D) * (Ξ + Ξc * P t)) ((A + t • D) * Ξc) =
          fromCols ((Ξ + Ξc * P t) * (A₁₁ + t • (D₁₁ + D₁₂ * P t)))
            ((Ξ + Ξc * P t) * (t • D₁₂) + Ξc * (A₂₂ + t • (D₂₂ - P t * D₁₂))) := by
        simpa [mul_fromCols, fromCols_mul_fromBlocks] using hSim
      exact ((fromCols_ext_iff _ _ _ _).mp hcols).1
    have hUnitShear : IsUnit
        (fromBlocks (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) 0 (P t) (1 : Matrix mc mc ℂ)) :=
      isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
    have hBijPt : Function.Bijective (fromCols (Ξ + Ξc * P t) Ξc).toLin' := by
      rw [hShear]
      exact bijective_toLin'_mul_of_isUnit hBij hUnitShear
    have hrank : (Ξ + Ξc * P t).rank = Fintype.card (JordanIdx s) := by
      refine le_antisymm (Ξ + Ξc * P t).rank_le_card_width ?_
      have hleft : (jordanSigma Ξ Ξc)ᴴ * (Ξ + Ξc * P t) = 1 := by
        rw [Matrix.mul_add, jordanSigma_conjTranspose_mul_xi hBij, ← Matrix.mul_assoc,
          jordanSigma_conjTranspose_mul_xiC hBij, Matrix.zero_mul, add_zero]
      rw [← rank_one (R := ℂ) (n := JordanIdx s), ← hleft]
      exact rank_mul_le_right _ _
    exact ⟨hRic', hSim, hInvCol, hBijPt, hrank⟩
  · simpa [M₁₁, M₂₂, A₁₁, D₂₁, hderiv21] using hP_deriv

end BiorthogonalRiccati

end Papers.arxiv_2311_12219
