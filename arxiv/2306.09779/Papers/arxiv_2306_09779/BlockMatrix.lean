module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huanyin Chen, Marjan Sheibani Abdolyousefi, "The sum of EP elements in a ring with involution",
arXiv:2306.09779 (v1), https://arxiv.org/abs/2306.09779. Original paper copyright (c) 2023
Huanyin Chen, Marjan Sheibani Abdolyousefi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
the original authors have not reviewed this adaptation (no endorsement implied). -/

public import PaperLib.RingTheory.CoreInverse.EP
public import Mathlib.Data.Matrix.Block

import Papers.arxiv_2306_09779.PeirceLemmas
import Papers.arxiv_2306_09779.KeyLemmas
import Papers.arxiv_2306_09779.AdditiveEP
import PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-!
# Core Invertibility of Block Matrices with EP Subblocks

This module formalizes Section 4 of Huanyin Chen and Marjan Sheibani Abdolyousefi, *The sum of EP
elements in a ring with involution* (`arXiv:2306.09779v1`,
`main.tex`), covering the block lower-triangular and
scaled-commuting lemmas together with sharp repaired versions of the block-matrix main theorem
and corollary. Compiling `ℂ` counterexamples to the unamended Section 4 statements, explicit
universal refutations, and non-degenerate positive witnesses live in
`Papers.arxiv_2306_09779.BlockWitnesses`.

## Main declarations

- **Block lower-triangular and scaled-commuting criteria**:
  - `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_lower`: if `A` and `D` are core
    invertible over a unital `StarRing` and `D^π * C = 0`, then `fromBlocks A 0 C D` is core
    invertible (generalized from `ℂ` to arbitrary unital `StarRing`s).
  - `Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_eq_smul_swap`: if
    `A, B : Matrix n n K` are EP over a field `K` with `StarRing K`, `l ≠ 0`,
    `A * B = l • (B * A)`, and `A * A^# * B + B * B^# * A` is core invertible, then `A + B` is
    core invertible (generalized from `ℂ` to fields with involution).
- **Repaired block-matrix results and specializations**:
  - `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep`: sharp repair of the
    block-matrix theorem adding `IsEP (C * B)` and
    `IsCoreInvertible (fromBlocks A (A * A^# * B) (D * D^# * C) D)`.
  - `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero`: companion
    criterion when `A * B = 0` (omitting `(B * C)^π * A = 0` and `(C * B)^π * D = 0`, which
    would force `A = 0` and `D = 0`, so `P * P^# * Q + Q * Q^# * P = 0`).
  - `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit`: sharp repair of the
    invertible-product corollary adding `IsUnit (C * B)` (for rectangular off-diagonal blocks
    `m ≠ n`) and `IsCoreInvertible (fromBlocks A (A * A^# * B) (D * D^# * C) D)`.
  - `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq`: equal-dimension
    (`m = n`) version of the invertible-product corollary discharging `IsUnit (C * B)` via
    `Matrix.det_mul_comm`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09779v1`), Section 4:

- `Lemma 4.1`: `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_lower` (generalized to any
  `[Ring R] [StarRing R]`).
- `Lemma 4.2`: `Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_eq_smul_swap` (generalized
  to any `[Field K] [StarRing K]`).
- `Theorem 4.3` (repaired): `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep`,
  `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero`.
- `Corollary 4.4` (`main.tex:679`):
  `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit`,
  `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq`.

## Formalization Notes

- `Theorem 4.3` (`main.tex:541`, proof `main.tex:599, 616–676`): the statement omits `IsEP (C * B)`
  (explicitly invoked in the proof at `main.tex:599`, and not implied by `IsEP (B * C)` and the
  other hypotheses when `m ≠ n`), and the proof miscomputes `P * P^# * Q` by dropping the
  `(1, 2)` block `A * A^# * B` (`main.tex:628–633`), leading to
  `P * P^# * Q + Q * Q^# * P = fromBlocks A 0 (D * D^# * C) D` at `main.tex:666`. Even when
  `A, D, B * C, C * B` are all invertible, `M` need not be core invertible. Moreover, assuming
  `A * A^# * B = 0` (equivalently `A * B = 0`) together with all hypotheses of `Theorem 4.3`
  algebraically forces `A = 0` and `D = 0` (proved in
  `Papers.arxiv_2306_09779.theorem_4_3_mul_eq_zero_collapses`); dropping the collapsing
  conditions `(B * C)^π * A = 0` and `(C * B)^π * D = 0` in
  `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero` yields a genuine
  non-degenerate `A * B = 0` criterion.
- `Corollary 4.4` (`main.tex:679–681`): when `m ≠ n`, `IsUnit (B * C)` does not imply
  `IsUnit (C * B)`, and even when `m = n`, `M` can fail to have a core inverse.
-/

public section

namespace Papers.arxiv_2306_09779

open StarRing Matrix

section BlockHelpers

private lemma isStarProjection_fromBlocks_top {R : Type*} [Ring R] [StarRing R]
    {m n : Type*} [DecidableEq m] [Fintype m] [Fintype n] :
    IsStarProjection (fromBlocks (1 : Matrix m m R) 0 0 (0 : Matrix n n R)) := by
  refine ⟨?_, ?_⟩
  · change fromBlocks (1 : Matrix m m R) 0 0 (0 : Matrix n n R) *
        fromBlocks (1 : Matrix m m R) 0 0 (0 : Matrix n n R) =
      fromBlocks (1 : Matrix m m R) 0 0 (0 : Matrix n n R)
    simp [fromBlocks_multiply]
  · rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose]
    simp

private lemma one_sub_fromBlocks_top {R : Type*} [Ring R]
    {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : Matrix (m ⊕ n) (m ⊕ n) R) - fromBlocks (1 : Matrix m m R) 0 0 (0 : Matrix n n R) =
      fromBlocks (0 : Matrix m m R) 0 0 (1 : Matrix n n R) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

section RingStarBlock

variable {R : Type*} [Ring R] [StarRing R]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma isCoreInvertible_fromBlocks_topLeft {A : Matrix m m R} (hA : IsCoreInvertible A) :
    IsCoreInvertible (fromBlocks A 0 (0 : Matrix n m R) (0 : Matrix n n R)) := by
  refine ⟨fromBlocks (coreInverse A) 0 0 0, isCoreInverseOf_iff_three_eqs.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Matrix.star_eq_conjTranspose, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, fromBlocks_conjTranspose,
      conjTranspose_zero]
    rw [← Matrix.star_eq_conjTranspose, hA.coreInverse_eqs.2.2.1]
  · rw [sq, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [← sq, hA.coreInverse_eqs.2.2.2.1]
  · rw [sq, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
    rw [← sq, hA.coreInverse_eqs.2.2.2.2]

private lemma isCoreInvertible_fromBlocks_bottomRight {D : Matrix n n R} (hD : IsCoreInvertible D) :
    IsCoreInvertible (fromBlocks (0 : Matrix m m R) 0 (0 : Matrix n m R) D) := by
  refine ⟨fromBlocks 0 0 0 (coreInverse D), isCoreInverseOf_iff_three_eqs.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [Matrix.star_eq_conjTranspose, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, fromBlocks_conjTranspose,
      conjTranspose_zero]
    rw [← Matrix.star_eq_conjTranspose, hD.coreInverse_eqs.2.2.1]
  · rw [sq, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul]
    rw [← sq, hD.coreInverse_eqs.2.2.2.1]
  · rw [sq, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul]
    rw [← sq, hD.coreInverse_eqs.2.2.2.2]

omit [StarRing R] in
private lemma isDrazinInverseOf_fromBlocks_diag {A : Matrix m m R} {D : Matrix n n R}
    {xA : Matrix m m R} {xD : Matrix n n R}
    (hxA : IsDrazinInverseOf A xA 1) (hxD : IsDrazinInverseOf D xD 1) :
    IsDrazinInverseOf (fromBlocks A 0 0 D) (fromBlocks xA 0 0 xD) 1 := by
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · change fromBlocks A 0 0 D * fromBlocks xA 0 0 xD =
      fromBlocks xA 0 0 xD * fromBlocks A 0 0 D
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hxA.commute.eq, hxD.commute.eq]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hxA.mul_self, hxD.mul_self]
  · have hA1 : A * xA * A = A := by simpa only [pow_one] using hxA.pow_mul_self
    have hD1 : D * xD * D = D := by simpa only [pow_one] using hxD.pow_mul_self
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hA1, hD1]

omit [StarRing R] in
private lemma drazinSpectralIdempotent_fromBlocks_bottomRight {D : Matrix n n R}
    (hD : IsGroupInvertible D) :
    drazinSpectralIdempotent (fromBlocks (0 : Matrix m m R) 0 (0 : Matrix n m R) D) =
      fromBlocks 1 0 0 (drazinSpectralIdempotent D) := by
  rcases isGroupInvertible_iff.mp hD with ⟨xD, hxD⟩
  have hblk := isDrazinInverseOf_fromBlocks_diag
    (IsIdempotentElem.zero (M₀ := Matrix m m R)).isDrazinInverseOf_self hxD
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, ← hblk.eq_drazinInverse,
    ← hxD.eq_drazinInverse, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma isEP_fromBlocks_diag {A : Matrix m m R} {D : Matrix n n R}
    (hA : IsEP A) (hD : IsEP D) :
    IsEP (fromBlocks A 0 0 D) ∧
      drazinInverse (fromBlocks A 0 0 D) = fromBlocks (drazinInverse A) 0 0 (drazinInverse D) := by
  have hblk := isDrazinInverseOf_fromBlocks_diag hA.isDrazinInverseOf_drazinInverse
    hD.isDrazinInverseOf_drazinInverse
  have hd_eq : drazinInverse (fromBlocks A 0 0 D) =
      fromBlocks (drazinInverse A) 0 0 (drazinInverse D) := hblk.eq_drazinInverse.symm
  have hsa : IsSelfAdjoint (fromBlocks A 0 0 D * drazinInverse (fromBlocks A 0 0 D)) := by
    rw [hd_eq, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, conjTranspose_zero, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose,
      hA.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq,
      hD.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq]
  exact ⟨isEP_iff_isGroupInvertible_and_isSelfAdjoint.mpr ⟨⟨_, hblk⟩, hsa⟩, hd_eq⟩

private lemma isEP_fromBlocks_offDiag {B : Matrix m n R} {C : Matrix n m R}
    (hBC : IsEP (B * C)) (hCB : IsEP (C * B))
    (hCBC : C * drazinSpectralIdempotent (B * C) = 0)
    (hBCB : B * drazinSpectralIdempotent (C * B) = 0) :
    IsEP (fromBlocks 0 B C 0) ∧
      drazinInverse (fromBlocks 0 B C 0) =
        fromBlocks 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0 ∧
      fromBlocks 0 B C 0 * drazinInverse (fromBlocks 0 B C 0) =
        fromBlocks (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
  have hC_eq : C * (B * C * drazinInverse (B * C)) = C := by
    rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hCBC
    exact hCBC.symm
  have hB_eq : B * (C * B * drazinInverse (C * B)) = B := by
    rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hBCB
    exact hBCB.symm
  have hB_cb_C : B * drazinInverse (C * B) * C = B * C * drazinInverse (B * C) := by
    calc B * drazinInverse (C * B) * C
        = B * drazinInverse (C * B) * (C * (B * C * drazinInverse (B * C))) := by
          conv_lhs => rhs; rw [← hC_eq]
      _ = B * (drazinInverse (C * B) * (C * B)) * C * drazinInverse (B * C) := by
          simp only [Matrix.mul_assoc]
      _ = B * ((C * B) * drazinInverse (C * B)) * C * drazinInverse (B * C) := by
          rw [(commute_drazinInverse (C * B)).eq]
      _ = (B * (C * B * drazinInverse (C * B))) * C * drazinInverse (B * C) := by
          simp only [Matrix.mul_assoc]
      _ = B * C * drazinInverse (B * C) := by rw [hB_eq]
  have hC_bc_B : C * drazinInverse (B * C) * B = C * B * drazinInverse (C * B) := by
    calc C * drazinInverse (B * C) * B
        = C * drazinInverse (B * C) * (B * (C * B * drazinInverse (C * B))) := by
          conv_lhs => rhs; rw [← hB_eq]
      _ = C * (drazinInverse (B * C) * (B * C)) * B * drazinInverse (C * B) := by
          simp only [Matrix.mul_assoc]
      _ = C * ((B * C) * drazinInverse (B * C)) * B * drazinInverse (C * B) := by
          rw [(commute_drazinInverse (B * C)).eq]
      _ = (C * (B * C * drazinInverse (B * C))) * B * drazinInverse (C * B) := by
          simp only [Matrix.mul_assoc]
      _ = C * B * drazinInverse (C * B) := by rw [hC_eq]
  have hBC_B : B * C * drazinInverse (B * C) * B = B := by
    have h1 : B * C * drazinInverse (B * C) * (B * C) = B * C := by
      simpa only [pow_one] using hBC.isDrazinInverseOf_drazinInverse.pow_mul_self
    calc B * C * drazinInverse (B * C) * B
        = B * C * drazinInverse (B * C) * (B * (C * B * drazinInverse (C * B))) := by
          conv_lhs => rhs; rw [← hB_eq]
      _ = (B * C * drazinInverse (B * C) * (B * C)) * (B * drazinInverse (C * B)) := by
          simp only [Matrix.mul_assoc]
      _ = B * (C * B * drazinInverse (C * B)) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = B := hB_eq
  have hCB_C : C * B * drazinInverse (C * B) * C = C := by
    have h1 : C * B * drazinInverse (C * B) * (C * B) = C * B := by
      simpa only [pow_one] using hCB.isDrazinInverseOf_drazinInverse.pow_mul_self
    calc C * B * drazinInverse (C * B) * C
        = C * B * drazinInverse (C * B) * (C * (B * C * drazinInverse (B * C))) := by
          conv_lhs => rhs; rw [← hC_eq]
      _ = (C * B * drazinInverse (C * B) * (C * B)) * (C * drazinInverse (B * C)) := by
          simp only [Matrix.mul_assoc]
      _ = C * (B * C * drazinInverse (B * C)) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = C := hC_eq
  set Q : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 0 B C 0
  set X : Matrix (m ⊕ n) (m ⊕ n) R :=
    fromBlocks 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0
  have hQX : Q * X =
      fromBlocks (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
    dsimp only [Q, X]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_assoc]
  have hXQ : X * Q = Q * X := by
    rw [hQX]
    dsimp only [Q, X]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hB_cb_C, hC_bc_B]
  have hQ_dr : IsDrazinInverseOf Q X 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    refine ⟨hXQ.symm, ?_, ?_⟩
    · rw [hXQ, hQX]
      dsimp only [X]
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
        ← Matrix.mul_assoc (B * C * drazinInverse (B * C)) B (drazinInverse (C * B)), hBC_B,
        ← Matrix.mul_assoc (C * B * drazinInverse (C * B)) C (drazinInverse (B * C)), hCB_C]
    · rw [hQX]
      dsimp only [Q]
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hBC_B, hCB_C]
  have hd_eq : drazinInverse Q = X := hQ_dr.eq_drazinInverse.symm
  have hQQd : Q * drazinInverse Q =
      fromBlocks (B * C * drazinInverse (B * C)) 0 0 (C * B * drazinInverse (C * B)) := by
    rw [hd_eq, hQX]
  have hsa : IsSelfAdjoint (Q * drazinInverse Q) := by
    rw [hQQd, isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, conjTranspose_zero, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose,
      hBC.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq,
      hCB.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq]
  exact ⟨isEP_iff_isGroupInvertible_and_isSelfAdjoint.mpr ⟨⟨_, hQ_dr⟩, hsa⟩, hd_eq, hQQd⟩

end RingStarBlock

end BlockHelpers

section Section4Main

/-- Block lower-triangular criterion for core invertibility over any unital `StarRing`:
if `A` and `D` are core invertible and `D^π * C = 0`, then `fromBlocks A 0 C D` is core
invertible. -/
theorem isCoreInvertible_fromBlocks_lower {R : Type*} [Ring R] [StarRing R]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsCoreInvertible A) (hD : IsCoreInvertible D)
    (hDC : drazinSpectralIdempotent D * C = 0) :
    IsCoreInvertible (fromBlocks A 0 C D) := by
  set p : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 0 0 0
  set M : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks A 0 C D
  have hp : IsStarProjection p := isStarProjection_fromBlocks_top (m := m) (n := n)
  have h1mp : 1 - p = fromBlocks 0 0 0 (1 : Matrix n n R) := one_sub_fromBlocks_top
  have hpMp_eq : p * M * p = fromBlocks A 0 0 0 := by
    dsimp only [p, M]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one]
  have hpM1p : p * M * (1 - p) = 0 := by
    rw [h1mp]
    dsimp only [p, M]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_zero]
  have hM1p_eq : M * (1 - p) = fromBlocks 0 0 0 D := by
    rw [h1mp]
    dsimp only [M]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
  have h1pMp_eq : (1 - p) * M * p = fromBlocks 0 0 C 0 := by
    rw [h1mp]
    dsimp only [p, M]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one]
  have hc1 : IsCoreInvertible (p * M * p) := by
    rw [hpMp_eq]
    exact isCoreInvertible_fromBlocks_topLeft hA
  have hc2 : IsCoreInvertible (M * (1 - p)) := by
    rw [hM1p_eq]
    exact isCoreInvertible_fromBlocks_bottomRight hD
  have hzero : drazinSpectralIdempotent (M * (1 - p)) * ((1 - p) * M * p) = 0 := by
    rw [hM1p_eq, h1pMp_eq, drazinSpectralIdempotent_fromBlocks_bottomRight hD.isGroupInvertible,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hDC, fromBlocks_zero]
  exact (isCoreInvertible_peirce hp hpM1p hc1 hc2 hzero).1

/-- Scaled-commuting EP additive criterion over any field `K` with involution: if `A, B` are EP,
`l ≠ 0`, `A * B = l • (B * A)`, and `A * A^# * B + B * B^# * A` is core invertible, then `A + B`
is core invertible. -/
theorem isCoreInvertible_add_of_mul_eq_smul_swap {K : Type*} [Field K] [StarRing K]
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n K} {l : K}
    (hA : IsEP A) (hB : IsEP B) (hl : l ≠ 0) (hAB : A * B = l • (B * A))
    (hc : IsCoreInvertible (A * drazinInverse A * B + B * drazinInverse B * A)) :
    IsCoreInvertible (A + B) := by
  have hDA : IsDrazinInvertible (drazinSpectralIdempotent A * B) := Matrix.isDrazinInvertible _
  have hDB : IsDrazinInvertible (drazinSpectralIdempotent B * A) := Matrix.isDrazinInvertible _
  have hBA : B * A = l⁻¹ • (A * B) := by
    calc B * A = (l⁻¹ * l) • (B * A) := by rw [inv_mul_cancel₀ hl, one_smul]
      _ = l⁻¹ • (l • (B * A)) := mul_smul _ _ _
      _ = l⁻¹ • (A * B) := by rw [← hAB]
  have h0A : A * B * drazinSpectralIdempotent A = 0 := by
    calc A * B * drazinSpectralIdempotent A
        = (l • (B * A)) * drazinSpectralIdempotent A := by rw [hAB]
      _ = l • (B * (A * drazinSpectralIdempotent A)) := by
          simp only [smul_mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hA.mul_drazinSpectralIdempotent, Matrix.mul_zero, smul_zero]
  have h0B : B * A * drazinSpectralIdempotent B = 0 := by
    calc B * A * drazinSpectralIdempotent B
        = (l⁻¹ • (A * B)) * drazinSpectralIdempotent B := by rw [hBA]
      _ = l⁻¹ • (A * (B * drazinSpectralIdempotent B)) := by
          simp only [smul_mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hB.mul_drazinSpectralIdempotent, Matrix.mul_zero, smul_zero]
  have hcommA : Commute (drazinSpectralIdempotent A) B := by
    have hlu : IsUnit l := hl.isUnit
    have hsm := drazinInverse_smul_comm hA.isGroupInvertible hlu hAB
    have hmul : A * drazinInverse A * B = B * drazinInverse A * A := by
      calc A * drazinInverse A * B = A * (drazinInverse A * B) := Matrix.mul_assoc _ _ _
        _ = A * ((↑hlu.unit⁻¹ : K) • (B * drazinInverse A)) := congrArg (A * ·) hsm
        _ = (↑hlu.unit⁻¹ : K) • ((A * B) * drazinInverse A) := by
            simp only [mul_smul_comm, Matrix.mul_assoc]
        _ = ((↑hlu.unit⁻¹ : K) * l) • ((B * A) * drazinInverse A) := by
            rw [hAB, smul_mul_assoc, smul_smul]
        _ = B * A * drazinInverse A := by
            rw [show (↑hlu.unit⁻¹ : K) * l = 1 from
              (congrArg ((↑hlu.unit⁻¹ : K) * ·) hlu.unit_spec.symm).trans (Units.inv_mul hlu.unit),
              one_smul]
        _ = B * drazinInverse A * A := by
            rw [Matrix.mul_assoc, (commute_drazinInverse A).eq, ← Matrix.mul_assoc]
    rw [Commute, SemiconjBy, drazinSpectralIdempotent_def, sub_mul, mul_sub, one_mul, mul_one,
      hmul, Matrix.mul_assoc, (commute_drazinInverse A).eq, ← Matrix.mul_assoc]
  have hcommB : Commute (drazinSpectralIdempotent B) A := by
    have hlinvu : IsUnit l⁻¹ := (inv_ne_zero hl).isUnit
    have hsm := drazinInverse_smul_comm hB.isGroupInvertible hlinvu hBA
    have hmul : B * drazinInverse B * A = A * drazinInverse B * B := by
      calc B * drazinInverse B * A = B * (drazinInverse B * A) := Matrix.mul_assoc _ _ _
        _ = B * ((↑hlinvu.unit⁻¹ : K) • (A * drazinInverse B)) := congrArg (B * ·) hsm
        _ = (↑hlinvu.unit⁻¹ : K) • ((B * A) * drazinInverse B) := by
            simp only [mul_smul_comm, Matrix.mul_assoc]
        _ = ((↑hlinvu.unit⁻¹ : K) * l⁻¹) • ((A * B) * drazinInverse B) := by
            rw [hBA, smul_mul_assoc, smul_smul]
        _ = A * B * drazinInverse B := by
            rw [show (↑hlinvu.unit⁻¹ : K) * l⁻¹ = 1 from
              (congrArg ((↑hlinvu.unit⁻¹ : K) * ·) hlinvu.unit_spec.symm).trans
                (Units.inv_mul hlinvu.unit),
              one_smul]
        _ = A * drazinInverse B * B := by
            rw [Matrix.mul_assoc, (commute_drazinInverse B).eq, ← Matrix.mul_assoc]
    rw [Commute, SemiconjBy, drazinSpectralIdempotent_def, sub_mul, mul_sub, one_mul, mul_one,
      hmul, Matrix.mul_assoc, (commute_drazinInverse B).eq, ← Matrix.mul_assoc]
  have hapb : drazinSpectralIdempotent A * drazinSpectralIdempotent B * A = 0 := by
    calc drazinSpectralIdempotent A * drazinSpectralIdempotent B * A
        = drazinSpectralIdempotent A * (A * drazinSpectralIdempotent B) := by
          rw [Matrix.mul_assoc, hcommB.eq]
      _ = 0 := by rw [← Matrix.mul_assoc, hA.drazinSpectralIdempotent_mul_eq_zero, Matrix.zero_mul]
  have hbpa : drazinSpectralIdempotent B * drazinSpectralIdempotent A * B = 0 := by
    calc drazinSpectralIdempotent B * drazinSpectralIdempotent A * B
        = drazinSpectralIdempotent B * (B * drazinSpectralIdempotent A) := by
          rw [Matrix.mul_assoc, hcommA.eq]
      _ = 0 := by rw [← Matrix.mul_assoc, hB.drazinSpectralIdempotent_mul_eq_zero, Matrix.zero_mul]
  exact ((additive_ep_coreInvertible_iff hA hB hDA hDB h0A h0B).mpr ⟨hc, hapb, hbpa⟩).1

/-- Repaired block-matrix core-invertibility criterion over any field `K` with involution:
if `A, D, B * C, C * B` are EP, `(B * C)^π * A = 0`, `C * (B * C)^π = 0`, `(C * B)^π * D = 0`,
`B * (C * B)^π = 0`, `A * B = l • (B * D)` and `D * C = l • (C * A)` for `l ≠ 0`, and
`fromBlocks A (A * A^# * B) (D * D^# * C) D` is core invertible, then `fromBlocks A B C D` is
core invertible. -/
theorem isCoreInvertible_fromBlocks_of_ep {K : Type*} [Field K] [StarRing K]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K} {l : K}
    (hA : IsEP A) (hD : IsEP D) (hBC : IsEP (B * C)) (hCB : IsEP (C * B))
    (hBCA : drazinSpectralIdempotent (B * C) * A = 0)
    (hCBC : C * drazinSpectralIdempotent (B * C) = 0)
    (hCBD : drazinSpectralIdempotent (C * B) * D = 0)
    (hBCB : B * drazinSpectralIdempotent (C * B) = 0)
    (hl : l ≠ 0) (hAB : A * B = l • (B * D)) (hDC : D * C = l • (C * A))
    (hcore_sum : IsCoreInvertible
      (fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D)) :
    IsCoreInvertible (fromBlocks A B C D) := by
  set P : Matrix (m ⊕ n) (m ⊕ n) K := fromBlocks A 0 0 D
  set Q : Matrix (m ⊕ n) (m ⊕ n) K := fromBlocks 0 B C 0
  have hM : fromBlocks A B C D = P + Q := by
    dsimp only [P, Q]; rw [fromBlocks_add]; simp
  obtain ⟨hP_ep, hPd⟩ := isEP_fromBlocks_diag hA hD
  obtain ⟨hQ_ep, _, hQQd⟩ := isEP_fromBlocks_offDiag hBC hCB hCBC hBCB
  have hPQ : P * Q = l • (Q * P) := by
    dsimp only [P, Q]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero, hAB, hDC]
  have hBCA_eq : B * C * drazinInverse (B * C) * A = A := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at hBCA
    exact hBCA.symm
  have hCBD_eq : C * B * drazinInverse (C * B) * D = D := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at hCBD
    exact hCBD.symm
  have hsum : P * drazinInverse P * Q + Q * drazinInverse Q * P =
      fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D := by
    rw [hPd, hQQd]
    dsimp only [P, Q]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hBCA_eq, hCBD_eq]
  rw [hM]
  exact isCoreInvertible_add_of_mul_eq_smul_swap hP_ep hQ_ep hl hPQ (by rwa [hsum])

/-- Companion block-matrix core-invertibility criterion when `A * B = 0`: if `A, D, B * C, C * B`
are EP, `C * (B * C)^π = 0`, `B * (C * B)^π = 0`, `A * B = l • (B * D)` and `D * C = l • (C * A)`
for `l ≠ 0`, and `A * B = 0`, then `fromBlocks A B C D` is core invertible. Unlike
`Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep`, the collapsing spectral-idempotent
hypotheses `(B * C)^π * A = 0` and `(C * B)^π * D = 0` are omitted so that `A` and `D` need not
vanish. -/
theorem isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero {K : Type*} [Field K] [StarRing K]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K} {l : K}
    (hA : IsEP A) (hD : IsEP D) (hBC : IsEP (B * C)) (hCB : IsEP (C * B))
    (hCBC : C * drazinSpectralIdempotent (B * C) = 0)
    (hBCB : B * drazinSpectralIdempotent (C * B) = 0)
    (hl : l ≠ 0) (hAB : A * B = l • (B * D)) (hDC : D * C = l • (C * A))
    (hAB_zero : A * B = 0) :
    IsCoreInvertible (fromBlocks A B C D) := by
  set P : Matrix (m ⊕ n) (m ⊕ n) K := fromBlocks A 0 0 D
  set Q : Matrix (m ⊕ n) (m ⊕ n) K := fromBlocks 0 B C 0
  have hM : fromBlocks A B C D = P + Q := by
    dsimp only [P, Q]; rw [fromBlocks_add]; simp
  obtain ⟨hP_ep, hPd⟩ := isEP_fromBlocks_diag hA hD
  obtain ⟨hQ_ep, _, hQQd⟩ := isEP_fromBlocks_offDiag hBC hCB hCBC hBCB
  have hPQ : P * Q = l • (Q * P) := by
    dsimp only [P, Q]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero, hAB, hDC]
  have h12 : A * drazinInverse A * B = 0 := by
    rw [(commute_drazinInverse A).eq, Matrix.mul_assoc, hAB_zero, Matrix.mul_zero]
  have hBCA_mul : B * C * drazinInverse (B * C) * A = 0 := by
    have hA_pBC : A * drazinInverse A * (B * C * drazinInverse (B * C)) = 0 := by
      rw [(commute_drazinInverse A).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc A (B * C) (drazinInverse (B * C)), ← Matrix.mul_assoc A B C,
        hAB_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
    have h_star := congrArg star hA_pBC
    rw [star_mul, star_zero, hA.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq,
      hBC.isStarProjection_mul_drazinInverse.isSelfAdjoint.star_eq] at h_star
    have hA_idem : A * drazinInverse A * A = A := by
      simpa only [pow_one] using hA.isDrazinInverseOf_drazinInverse.pow_mul_self
    calc B * C * drazinInverse (B * C) * A
        = B * C * drazinInverse (B * C) * (A * drazinInverse A * A) := by rw [hA_idem]
      _ = (B * C * drazinInverse (B * C) * (A * drazinInverse A)) * A := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h_star, Matrix.zero_mul]
  have hCA_zero : C * A = 0 := by
    have hC_eq : C * (B * C * drazinInverse (B * C)) = C := by
      rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hCBC
      exact hCBC.symm
    calc C * A = C * (B * C * drazinInverse (B * C)) * A := by rw [hC_eq]
      _ = C * (B * C * drazinInverse (B * C) * A) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hBCA_mul, Matrix.mul_zero]
  have h21 : D * drazinInverse D * C = 0 := by
    rw [(commute_drazinInverse D).eq, Matrix.mul_assoc, hDC, hCA_zero, smul_zero, Matrix.mul_zero]
  have hBD_zero : B * D = 0 := by
    calc B * D = (l⁻¹ * l) • (B * D) := by rw [inv_mul_cancel₀ hl, one_smul]
      _ = l⁻¹ • (l • (B * D)) := mul_smul _ _ _
      _ = l⁻¹ • (A * B) := by rw [← hAB]
      _ = 0 := by rw [hAB_zero, smul_zero]
  have hCBD_mul : C * B * drazinInverse (C * B) * D = 0 := by
    rw [(commute_drazinInverse (C * B)).eq]
    simp only [Matrix.mul_assoc, hBD_zero, Matrix.mul_zero]
  have hsum : P * drazinInverse P * Q + Q * drazinInverse Q * P = 0 := by
    rw [hPd, hQQd]
    dsimp only [P, Q]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      hBCA_mul, h12, h21, hCBD_mul, fromBlocks_zero]
  rw [hM]
  exact isCoreInvertible_add_of_mul_eq_smul_swap hP_ep hQ_ep hl hPQ
    (by rw [hsum]; exact isEP_zero.isCoreInvertible)


/-- Repaired invertible-product corollary for general block dimensions: if `A, D` are EP, both
`B * C` and `C * B` are units, `A * B = l • (B * D)` and `D * C = l • (C * A)` for `l ≠ 0`, and
`fromBlocks A (A * A^# * B) (D * D^# * C) D` is core invertible, then `fromBlocks A B C D` is
core invertible. -/
theorem isCoreInvertible_fromBlocks_of_ep_of_isUnit {K : Type*} [Field K] [StarRing K]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K} {l : K}
    (hA : IsEP A) (hD : IsEP D) (hBC : IsUnit (B * C)) (hCB : IsUnit (C * B))
    (hl : l ≠ 0) (hAB : A * B = l • (B * D)) (hDC : D * C = l • (C * A))
    (hcore_sum : IsCoreInvertible
      (fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D)) :
    IsCoreInvertible (fromBlocks A B C D) := by
  have hBC_pi : drazinSpectralIdempotent (B * C) = 0 :=
    drazinSpectralIdempotent_eq_zero_iff_isUnit.mpr hBC
  have hCB_pi : drazinSpectralIdempotent (C * B) = 0 :=
    drazinSpectralIdempotent_eq_zero_iff_isUnit.mpr hCB
  exact isCoreInvertible_fromBlocks_of_ep hA hD hBC.isEP hCB.isEP
    (by rw [hBC_pi, Matrix.zero_mul]) (by rw [hBC_pi, Matrix.mul_zero])
    (by rw [hCB_pi, Matrix.zero_mul]) (by rw [hCB_pi, Matrix.mul_zero])
    hl hAB hDC hcore_sum

/-- Equal-dimension (`m = n`) invertible-product corollary: when `B` and `C` are square matrices
of the same size, `IsUnit (B * C)` implies `IsUnit (C * B)` via `Matrix.det_mul_comm`, so only
`IsUnit (B * C)` and core invertibility of `fromBlocks A (A * A^# * B) (D * D^# * C) D` are
needed. -/
theorem isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq {K : Type*} [Field K] [StarRing K]
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B C D : Matrix n n K} {l : K}
    (hA : IsEP A) (hD : IsEP D) (hBC : IsUnit (B * C))
    (hl : l ≠ 0) (hAB : A * B = l • (B * D)) (hDC : D * C = l • (C * A))
    (hcore_sum : IsCoreInvertible
      (fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D)) :
    IsCoreInvertible (fromBlocks A B C D) := by
  have hCB : IsUnit (C * B) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul_comm]
    exact (Matrix.isUnit_iff_isUnit_det (B * C)).mp hBC
  exact isCoreInvertible_fromBlocks_of_ep_of_isUnit hA hD hBC hCB hl hAB hDC hcore_sum

end Section4Main

end Papers.arxiv_2306_09779
