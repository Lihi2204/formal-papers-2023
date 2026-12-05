module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał P. Karpowicz, "The secret life of
   matrix factorizations: how matrix decompositions reveal and keep secrets of linear equations
   and what we can do about it", arXiv:2304.12451, https://arxiv.org/abs/2304.12451. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12451.LinearMatrixEquations
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hidden-Projector Cryptosystems, Rank-k Normal Forms, and Non-Uniqueness

This module formalizes the hidden-projector cryptographic constructions and security analysis of
Section 9 (*Hiding secrets with hidden projectors*) of Michał P. Karpowicz's preprint
*The secret life of matrix factorizations: how matrix decompositions reveal and keep secrets of
linear equations and what we can do about it* (`arXiv:2304.12451`), working in Lean with standard
axioms:

1. **One-sided hidden-projector cryptosystem**: public key `P = (Y₁*, Y₂* * F)` and private key
   `S = F`, vector and matrix dictionary encryption `E(P, m, w) = Y₁* *ᵥ m + (1 - Y₂* * F) *ᵥ w`
   and `E(P, M, W) = Y₁* * M + (1 - Y₂* * F) * W`, decryption `D(S, c) = F *ᵥ c` and
   `D(S, C) = F * C`, and exact decryption correctness whenever `B₁, B₂` preserve the rank of `F`.
2. **Ciphertext randomization**: whenever `F.rank < |r|` (the rank-deficient regime `r > k`), the
   noise projector `1 - Y₂* * F` is nonzero of rank `|r| - (B₂ᴴ * F).rank`, so every message
   admits distinct ciphertexts under different noise vectors `w`.
3. **Matsaglia–Styan parameterization of `{1}`-inverses**: existence of the rank-`k` normal form
   `F = P * (fromBlocks 1 0 0 0).submatrix e₁ e₂ * S` for any matrix `F` over a field, complete
   characterization of all inner `{1}`-inverses `G` of `F` as
   `S⁻¹ * (fromBlocks 1 Z₁ Z₂ Z₃).submatrix e₂ e₁ * P⁻¹` (and symmetrically of all `{1}`-inverses
   `Fbar` of `Y*`, including `Y*.pinv`), non-cancellation `(Y₁*).pinv * Y₂* ≠ 1` when
   `F.rank < |m|`, and characterization of the homogeneous nullspace equation
   `S₀ - S₀ * (Y₂* * F) = 0`.
4. **Two-sided general cryptosystem**: public key `((Y₁*, Y₂* * F), (X₁, Hᴴ * X₂))`, private key
   `(F, Hᴴ)`, encryption `E₂(P, M, W) = Y₁* * M * X₁ + W - Y₂* * F * W * Hᴴ * X₂`, decryption
   `D₂(S, C) = F * C * Hᴴ`, correctness theorem, and concrete rational witnesses.

## Main declarations

* `Papers.«arxiv-2304.12451».oneSidedPublicKey`
* `Papers.«arxiv-2304.12451».oneSidedEncryptVec`, `Papers.«arxiv-2304.12451».oneSidedDecryptVec`
* `Papers.«arxiv-2304.12451».oneSidedEncryptMat`, `Papers.«arxiv-2304.12451».oneSidedDecryptMat`
* `Papers.«arxiv-2304.12451».oneSidedDecryptVec_oneSidedEncryptVec`
* `Papers.«arxiv-2304.12451».oneSidedDecryptMat_oneSidedEncryptMat`
* `Papers.«arxiv-2304.12451».oneSidedEncryptVec_ne_iff`
* `Papers.«arxiv-2304.12451».oneSidedEncryptVec_ne_of_sub_notMem_ker`
* `Papers.«arxiv-2304.12451».exists_distinct_ciphertexts_of_rank_lt`
* `Papers.«arxiv-2304.12451».exists_distinct_noise_same_ciphertext`
* `Papers.«arxiv-2304.12451».exists_eq_mul_fromBlocks_mul_of_rank`
* `Papers.«arxiv-2304.12451».isInnerInverse_iff_exists_fromBlocks`
* `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_ne_one_of_rank_lt`
* `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_iff`
* `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_ne_of_not_isHermitian`
* `Papers.«arxiv-2304.12451».homogeneous_right_annihilator_iff`
* `Papers.«arxiv-2304.12451».twoSidedPublicKey`
* `Papers.«arxiv-2304.12451».twoSidedEncrypt`, `Papers.«arxiv-2304.12451».twoSidedDecrypt`
* `Papers.«arxiv-2304.12451».twoSidedDecrypt_twoSidedEncrypt`
* `Papers.«arxiv-2304.12451».sectionNine_oneSided_crypto_example`
* `Papers.«arxiv-2304.12451».sectionNine_twoSided_crypto_example`
* `Papers.«arxiv-2304.12451».oneSidedDecryptVec_counterexample_without_rank_B₂F`
* `Papers.«arxiv-2304.12451».oneSidedEncryptVec_eq_counterexample_of_ne`
* `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_counterexample`

## Source correspondence

* Section `\label{sec:Hiding secrets with hidden projectors}` (Section 9):
  - Keys, encryption, decryption `\label{eq:CSP-MF-keys}`, `\label{eq:CSP-MF-enc}`,
    `\label{eq:CSP-MF-dec}`, and dictionary encryption:
    `Papers.«arxiv-2304.12451».oneSidedPublicKey`,
    `Papers.«arxiv-2304.12451».oneSidedEncryptVec`,
    `Papers.«arxiv-2304.12451».oneSidedDecryptVec`,
    `Papers.«arxiv-2304.12451».oneSidedEncryptMat`,
    `Papers.«arxiv-2304.12451».oneSidedDecryptMat`,
    `Papers.«arxiv-2304.12451».oneSidedDecryptVec_oneSidedEncryptVec`,
    `Papers.«arxiv-2304.12451».oneSidedDecryptMat_oneSidedEncryptMat`.
  - Frequency-analysis / ciphertext randomization:
    `Papers.«arxiv-2304.12451».oneSidedEncryptVec_ne_iff`,
    `Papers.«arxiv-2304.12451».oneSidedEncryptVec_ne_of_sub_notMem_ker`,
    `Papers.«arxiv-2304.12451».rank_one_sub_mul_leftSketchInverse_eq`,
    `Papers.«arxiv-2304.12451».exists_distinct_ciphertexts_of_rank_lt`,
    `Papers.«arxiv-2304.12451».mem_ker_one_sub_mul_leftSketchInverse_iff`,
    `Papers.«arxiv-2304.12451».exists_distinct_noise_same_ciphertext`.
  - Non-uniqueness of `{1}`-inverses (Matsaglia–Styan), `(Y₁*)⁺ Y₂* ≠ 1`, `(Y₁*)⁺ Y₂* F`, and
    homogeneous nullspace `S - S Y₂* F = 0`:
    `Papers.«arxiv-2304.12451».isInnerInverse_fromBlocks_iff`,
    `Papers.«arxiv-2304.12451».exists_eq_mul_fromBlocks_mul_of_rank`,
    `Papers.«arxiv-2304.12451».isInnerInverse_iff_exists_fromBlocks`,
    `Papers.«arxiv-2304.12451».isInnerInverse_leftSketchInverse_pinv`,
    `Papers.«arxiv-2304.12451».leftSketchInverse_mul_ne_one_of_rank_lt`,
    `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_ne_one_of_rank_lt`,
    `Papers.«arxiv-2304.12451».leftSketchInverse_mul_eq_pinv_mul`,
    `Papers.«arxiv-2304.12451».leftSketchInverse_mul_pinv_eq_pinv_mul`,
    `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_pinv`,
    `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_iff`,
    `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_ne_of_not_isHermitian`,
    `Papers.«arxiv-2304.12451`.homogeneous_right_annihilator_iff`,
    `Papers.«arxiv-2304.12451».finrank_ker_transpose_one_sub_leftSketchInverse_mul`.
  - Two-sided general cryptosystem `\label{eq:CSRSP-MF-keys}`, `\label{eq:CSRSP-MF-encdec}`:
    `Papers.«arxiv-2304.12451».twoSidedPublicKey`,
    `Papers.«arxiv-2304.12451».twoSidedEncrypt`,
    `Papers.«arxiv-2304.12451».twoSidedDecrypt`,
    `Papers.«arxiv-2304.12451».twoSidedDecrypt_twoSidedEncrypt`.
  - Concrete rational witnesses and counterexamples:
    `Papers.«arxiv-2304.12451».sectionNine_oneSided_crypto_example`,
    `Papers.«arxiv-2304.12451».sectionNine_twoSided_crypto_example`,
    `Papers.«arxiv-2304.12451».oneSidedDecryptVec_counterexample_without_rank_B₂F`,
    `Papers.«arxiv-2304.12451».oneSidedEncryptVec_eq_counterexample_of_ne`,
    `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_counterexample`.

## Formalization notes

1. In Section 9, the rank-preserving condition on `B₁` and `B₂` is written
   `\mathrm{rank}(\mathbf{B}_1^*\mathbf{F}) = \mathrm{rank}(\mathbf{B}_1^*\mathbf{F}) = k`
   (repeating `B₁` instead of `B₂`). Correctness of decryption `D(S, E(P, m)) = m` for arbitrary
   noise `w` requires `(B₂ᴴ * F).rank = F.rank` as well; see
   `Papers.«arxiv-2304.12451».oneSidedDecryptVec_counterexample_without_rank_B₂F`.
2. In Section 9, the dictionary encryption display writes `Y*_{B₁} m + (I - Y*_{B₂} F) W = C`
   with lowercase `m` in place of the dictionary matrix `A`.
3. Section 9 claims `c_k ≠ c_t` whenever `w_k ≠ w_t`. Distinctness actually holds if and only
   if `(1 - Y₂* * F) *ᵥ (w_k - w_t) ≠ 0`: whenever `0 < F.rank` and `(B₂ᴴ * F).rank = F.rank`,
   the kernel `LinearMap.ker (1 - Y₂* * F).mulVecLin = LinearMap.range Fᴴ.mulVecLin` is
   nontrivial, and distinct noise vectors differing in `LinearMap.range Fᴴ.mulVecLin` yield
   identical ciphertexts; see
   `Papers.«arxiv-2304.12451».oneSidedEncryptVec_ne_iff`,
   `Papers.«arxiv-2304.12451».mem_ker_one_sub_mul_leftSketchInverse_iff`,
   `Papers.«arxiv-2304.12451».exists_distinct_noise_same_ciphertext`, and
   `Papers.«arxiv-2304.12451».oneSidedEncryptVec_eq_counterexample_of_ne`.
4. Section 9 infers `(Y₁*)⁺ Y₂* F ≠ F` from `Y₁* F ≠ 1` and `(Y₁*)⁺ Y₂* ≠ 1`. In fact,
   under `(B₁ᴴ * F).rank = (B₂ᴴ * F).rank = F.rank`, we have `(Y₁*)⁺ (Y₂* F) = (Y₁*)⁺`, so
   `(Y₁*)⁺ Y₂* F = F` if and only if `(F * Y₁*).IsHermitian`; see
   `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_iff` and
   `Papers.«arxiv-2304.12451».pinv_leftSketchInverse_mul_sketch_eq_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12451

open scoped Matrix

/-! ### 1. One-sided hidden-projector cryptosystem -/

section OneSidedCrypto

/-- Public key `(Y₁*, Y₂* * F)` for the one-sided hidden-projector cryptosystem, built from the
secret column factor `F : Matrix m r R` and rank-preserving sketch matrices `B₁`, `B₂`. -/
noncomputable def oneSidedPublicKey {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    (B₁ : Matrix m s₁ R) (B₂ : Matrix m s₂ R) (F : Matrix m r R) :
    Matrix r m R × Matrix r r R :=
  (leftSketchInverse B₁ F, leftSketchInverse B₂ F * F)

/-- Definitional unfolding of `oneSidedPublicKey`. -/
theorem oneSidedPublicKey_def {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    (B₁ : Matrix m s₁ R) (B₂ : Matrix m s₂ R) (F : Matrix m r R) :
    oneSidedPublicKey B₁ B₂ F = (leftSketchInverse B₁ F, leftSketchInverse B₂ F * F) := rfl

/-- First component of `oneSidedPublicKey`. -/
@[simp, grind =] theorem oneSidedPublicKey_fst {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    (B₁ : Matrix m s₁ R) (B₂ : Matrix m s₂ R) (F : Matrix m r R) :
    (oneSidedPublicKey B₁ B₂ F).1 = leftSketchInverse B₁ F := rfl

/-- Second component of `oneSidedPublicKey`. -/
@[simp, grind =] theorem oneSidedPublicKey_snd {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    (B₁ : Matrix m s₁ R) (B₂ : Matrix m s₂ R) (F : Matrix m r R) :
    (oneSidedPublicKey B₁ B₂ F).2 = leftSketchInverse B₂ F * F := rfl

/-- Vector encryption `E(P, m, w) = P.1 *ᵥ m + (1 - P.2) *ᵥ w` in the one-sided hidden-projector
cryptosystem. -/
def oneSidedEncryptVec {R m r : Type*} [Ring R] [Fintype m] [Fintype r] [DecidableEq r]
    (P : Matrix r m R × Matrix r r R) (mVec : m → R) (w : r → R) : r → R :=
  P.1 *ᵥ mVec + (1 - P.2) *ᵥ w

/-- Definitional unfolding of `oneSidedEncryptVec`. -/
theorem oneSidedEncryptVec_def {R m r : Type*} [Ring R] [Fintype m] [Fintype r] [DecidableEq r]
    (P : Matrix r m R × Matrix r r R) (mVec : m → R) (w : r → R) :
    oneSidedEncryptVec P mVec w = P.1 *ᵥ mVec + (1 - P.2) *ᵥ w := rfl

/-- Vector decryption `D(S, c) = S *ᵥ c` in the one-sided hidden-projector cryptosystem. -/
def oneSidedDecryptVec {R m r : Type*} [Ring R] [Fintype r]
    (S : Matrix m r R) (c : r → R) : m → R :=
  S *ᵥ c

/-- Definitional unfolding of `oneSidedDecryptVec`. -/
theorem oneSidedDecryptVec_def {R m r : Type*} [Ring R] [Fintype r]
    (S : Matrix m r R) (c : r → R) :
    oneSidedDecryptVec S c = S *ᵥ c := rfl

/-- Matrix dictionary encryption `E(P, M, W) = P.1 * M + (1 - P.2) * W` in the one-sided
hidden-projector cryptosystem. -/
def oneSidedEncryptMat {R m r N : Type*} [Ring R] [Fintype m] [Fintype r] [DecidableEq r]
    (P : Matrix r m R × Matrix r r R) (M : Matrix m N R) (W : Matrix r N R) : Matrix r N R :=
  P.1 * M + (1 - P.2) * W

/-- Definitional unfolding of `oneSidedEncryptMat`. -/
theorem oneSidedEncryptMat_def {R m r N : Type*} [Ring R] [Fintype m] [Fintype r] [DecidableEq r]
    (P : Matrix r m R × Matrix r r R) (M : Matrix m N R) (W : Matrix r N R) :
    oneSidedEncryptMat P M W = P.1 * M + (1 - P.2) * W := rfl

/-- Matrix dictionary decryption `D(S, C) = S * C` in the one-sided hidden-projector
cryptosystem. -/
def oneSidedDecryptMat {R m r N : Type*} [Ring R] [Fintype r]
    (S : Matrix m r R) (C : Matrix r N R) : Matrix m N R :=
  S * C

/-- Definitional unfolding of `oneSidedDecryptMat`. -/
theorem oneSidedDecryptMat_def {R m r N : Type*} [Ring R] [Fintype r]
    (S : Matrix m r R) (C : Matrix r N R) :
    oneSidedDecryptMat S C = S * C := rfl

/-- Over any ring `R`, if `Y₁star` and `Y₂star` are inner `{1}`-inverses of `F` and `mVec` lies
in the column space of `F` (`∃ g, F *ᵥ g = mVec`), then `D(F, E((Y₁star, Y₂star * F), mVec, w))`
recovers `mVec` for every noise vector `w`. -/
theorem oneSidedDecryptVec_oneSidedEncryptVec_of_innerInverse {R m r : Type*} [Ring R]
    [Fintype m] [Fintype r] [DecidableEq r] {F : Matrix m r R} {Y₁star Y₂star : Matrix r m R}
    (hY₁ : Matrix.IsInnerInverse F Y₁star) (hY₂ : Matrix.IsInnerInverse F Y₂star)
    {mVec : m → R} (hm : ∃ g : r → R, F *ᵥ g = mVec) (w : r → R) :
    oneSidedDecryptVec F (oneSidedEncryptVec (Y₁star, Y₂star * F) mVec w) = mVec := by
  rw [oneSidedDecryptVec_def, oneSidedEncryptVec_def]
  dsimp only
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hY₁.exists_mulVec_eq_iff.mp hm, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    hY₂.mul_mul_eq_self, sub_self, Matrix.zero_mulVec, add_zero]

/-- **One-sided vector decryption correctness.** Over a star-ordered field `R`, if
`(B₁ᴴ * F).rank = F.rank`, `(B₂ᴴ * F).rank = F.rank`, and `mVec ∈ LinearMap.range F.mulVecLin`,
then `oneSidedDecryptVec F (oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) mVec w) = mVec` for
every noise vector `w`. -/
theorem oneSidedDecryptVec_oneSidedEncryptVec {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    [DecidableEq r] {F : Matrix m r R} {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R}
    (hB₁ : (B₁ᴴ * F).rank = F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank)
    {mVec : m → R} (hm : mVec ∈ LinearMap.range F.mulVecLin) (w : r → R) :
    oneSidedDecryptVec F (oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) mVec w) = mVec :=
  oneSidedDecryptVec_oneSidedEncryptVec_of_innerInverse
    (isInnerInverse_leftSketchInverse hB₁) (isInnerInverse_leftSketchInverse hB₂) hm w

/-- Corollary for dictionary columns: if `LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin`
and `B₁, B₂` preserve the rank of `F`, then encrypting any column `A.col j` decrypts back to
`A.col j`. -/
theorem oneSidedDecryptVec_oneSidedEncryptVec_col {R m n r s₁ s₂ : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r]
    [Fintype s₁] [Fintype s₂] [DecidableEq r] {A : Matrix m n R} {F : Matrix m r R}
    {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} (hB₁ : (B₁ᴴ * F).rank = F.rank)
    (hB₂ : (B₂ᴴ * F).rank = F.rank)
    (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin) (j : n) (w : r → R) :
    oneSidedDecryptVec F (oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) (A.col j) w) =
      A.col j :=
  oneSidedDecryptVec_oneSidedEncryptVec hB₁ hB₂ (hAF (Matrix.col_mem_range_mulVecLin A j)) w

/-- **One-sided matrix dictionary decryption correctness.** Over a star-ordered field `R`, if
`(B₁ᴴ * F).rank = F.rank`, `(B₂ᴴ * F).rank = F.rank`, and
`LinearMap.range M.mulVecLin ≤ LinearMap.range F.mulVecLin`, then
`oneSidedDecryptMat F (oneSidedEncryptMat (oneSidedPublicKey B₁ B₂ F) M W) = M` for every noise
matrix `W`. -/
theorem oneSidedDecryptMat_oneSidedEncryptMat {R m N r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype N] [Fintype r] [Fintype s₁]
    [Fintype s₂] [DecidableEq r] {F : Matrix m r R} {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R}
    (hB₁ : (B₁ᴴ * F).rank = F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank) {M : Matrix m N R}
    (hMF : LinearMap.range M.mulVecLin ≤ LinearMap.range F.mulVecLin) (W : Matrix r N R) :
    oneSidedDecryptMat F (oneSidedEncryptMat (oneSidedPublicKey B₁ B₂ F) M W) = M := by
  rw [oneSidedDecryptMat_def, oneSidedEncryptMat_def, oneSidedPublicKey_fst,
    oneSidedPublicKey_snd, Matrix.mul_add, ← Matrix.mul_assoc,
    mul_leftSketchInverse_mul_of_range_le hB₁ hMF, ← Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    (isInnerInverse_leftSketchInverse hB₂).mul_mul_eq_self, sub_self, Matrix.zero_mul, add_zero]

end OneSidedCrypto

/-! ### 2. Ciphertext randomization and frequency-analysis resistance -/

section CiphertextRandomization

/-- Two noise vectors `w₁` and `w₂` produce distinct ciphertexts under `oneSidedEncryptVec P mVec`
if and only if `(1 - P.2) *ᵥ (w₁ - w₂) ≠ 0`. -/
theorem oneSidedEncryptVec_ne_iff {R m r : Type*} [Ring R] [Fintype m] [Fintype r]
    [DecidableEq r] {P : Matrix r m R × Matrix r r R} {mVec : m → R} {w₁ w₂ : r → R} :
    oneSidedEncryptVec P mVec w₁ ≠ oneSidedEncryptVec P mVec w₂ ↔
      (1 - P.2) *ᵥ (w₁ - w₂) ≠ 0 := by
  refine ⟨fun hne hker ↦ hne ?_, fun hw heq ↦ hw ?_⟩
  · have hsub : P.1 *ᵥ mVec + (1 - P.2) *ᵥ w₁ - (P.1 *ᵥ mVec + (1 - P.2) *ᵥ w₂) = 0 := by
      rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, hker]
    simpa only [oneSidedEncryptVec_def] using sub_eq_zero.mp hsub
  · rw [Matrix.mulVec_sub, sub_eq_zero]
    have hsub := congrArg (fun x ↦ x - P.1 *ᵥ mVec) heq
    simpa only [oneSidedEncryptVec_def, add_sub_cancel_left] using hsub

/-- Two noise vectors `w₁` and `w₂` with different projections under `1 - P.2` produce distinct
ciphertexts for the same message `mVec`. -/
theorem oneSidedEncryptVec_ne_of_sub_notMem_ker {R m r : Type*} [Ring R] [Fintype m] [Fintype r]
    [DecidableEq r] {P : Matrix r m R × Matrix r r R} {mVec : m → R} {w₁ w₂ : r → R}
    (hw : (1 - P.2) *ᵥ (w₁ - w₂) ≠ 0) :
    oneSidedEncryptVec P mVec w₁ ≠ oneSidedEncryptVec P mVec w₂ :=
  oneSidedEncryptVec_ne_iff.mpr hw

/-- Over a star-ordered field `R`, the rank of the noise projector `1 - leftSketchInverse B F * F`
equals `Fintype.card r - (Bᴴ * F).rank`. -/
theorem rank_one_sub_mul_leftSketchInverse_eq {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s] [DecidableEq r]
    (B : Matrix m s R) (F : Matrix m r R) :
    (1 - leftSketchInverse B F * F).rank = Fintype.card r - (Bᴴ * F).rank := by
  let E : Matrix r r R := leftSketchInverse B F * F
  have hE_idem : E * E = E := isIdempotentElem_leftSketchInverse_mul B F
  have hrange_ker : LinearMap.range (1 - E).mulVecLin = LinearMap.ker E.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE_idem, sub_self]
    · intro hy
      exact ⟨y, by rw [hy, sub_zero]⟩
  have hrank_add : E.rank + (1 - E).rank = Fintype.card r := by
    have h := E.mulVecLin.finrank_range_add_finrank_ker
    rw [← hrange_ker, Module.finrank_fintype_fun_eq_card] at h
    exact h
  have hEr : E.rank = (Bᴴ * F).rank := by
    refine le_antisymm ?_ ?_
    · calc E.rank = (leftSketchInverse B F * F).rank := rfl
        _ ≤ (leftSketchInverse B F).rank := Matrix.rank_mul_le_left (leftSketchInverse B F) F
        _ = (Bᴴ * F).rank := rank_leftSketchInverse_eq_sketch B F
    · exact le_of_eq <| calc (Bᴴ * F).rank
          = ((Bᴴ * F).pinv * (Bᴴ * F)).rank :=
              (Matrix.isReflexiveInverse_pinv (Bᴴ * F)).isInnerInverse.rank_mul_right.symm
        _ = ((Bᴴ * F).pinv * Bᴴ * F).rank := by rw [Matrix.mul_assoc]
        _ = E.rank := rfl
  dsimp only [E] at hrank_add hEr
  omega

/-- Whenever `(B₂ᴴ * F).rank < Fintype.card r` (in particular whenever `F` is rank-deficient with
`F.rank < Fintype.card r`), the noise projector `1 - leftSketchInverse B₂ F * F` is nonzero, and
every message `mVec` has a noise vector `w₂` producing a ciphertext distinct from that of `w₁`. -/
theorem exists_distinct_ciphertexts_of_rank_lt {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    [DecidableEq r] {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} {F : Matrix m r R}
    (hr : (B₂ᴴ * F).rank < Fintype.card r) (mVec : m → R) (w₁ : r → R) :
    ∃ w₂ : r → R,
      oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) mVec w₂ ≠
        oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) mVec w₁ := by
  have hrank : 0 < (1 - leftSketchInverse B₂ F * F).rank := by
    rw [rank_one_sub_mul_leftSketchInverse_eq]
    omega
  have hne0 : (1 - leftSketchInverse B₂ F * F) ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    exact Nat.lt_irrefl 0 hrank
  have hmulVec_ne0 : ∃ v : r → R, (1 - leftSketchInverse B₂ F * F) *ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne0
    ext i j
    have hv := congrFun (h (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
      Matrix.zero_apply] using hv
  obtain ⟨v, hv⟩ := hmulVec_ne0
  refine ⟨w₁ + v, oneSidedEncryptVec_ne_of_sub_notMem_ker ?_⟩
  simpa only [oneSidedPublicKey_snd, add_sub_cancel_left] using hv

/-- Over a star-ordered field `R`, if `(Bᴴ * F).rank = F.rank`, then the oblique row-space
projector `leftSketchInverse B F * F` coincides with the orthogonal projector `F.pinv * F`. -/
theorem leftSketchInverse_mul_eq_pinv_mul {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s]
    {B : Matrix m s R} {F : Matrix m r R} (hB : (Bᴴ * F).rank = F.rank) :
    leftSketchInverse B F * F = F.pinv * F := by
  have h1 : Matrix.IsMinNormInverse F (leftSketchInverse B F) := by
    refine ⟨isInnerInverse_leftSketchInverse hB, ?_⟩
    rw [leftSketchInverse_def, Matrix.mul_assoc]
    exact Matrix.isHermitian_pinv_mul (Bᴴ * F)
  exact h1.mul_eq (Matrix.isMinNormInverse_pinv F)

/-- Over a star-ordered field `R`, when `(Bᴴ * F).rank = F.rank`, the kernel of the noise
projector `1 - leftSketchInverse B F * F` equals `LinearMap.range Fᴴ.mulVecLin`. -/
theorem mem_ker_one_sub_mul_leftSketchInverse_iff {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s] [DecidableEq r]
    {B : Matrix m s R} {F : Matrix m r R} (hB : (Bᴴ * F).rank = F.rank) (v : r → R) :
    (1 - leftSketchInverse B F * F) *ᵥ v = 0 ↔ v ∈ LinearMap.range Fᴴ.mulVecLin := by
  rw [leftSketchInverse_mul_eq_pinv_mul hB, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero, eq_comm]
  constructor
  · intro hv
    have hHerm : (F.pinv * F)ᴴ = F.pinv * F := (Matrix.isHermitian_pinv_mul F).eq
    refine ⟨F.pinvᴴ *ᵥ v, ?_⟩
    calc Fᴴ.mulVecLin (F.pinvᴴ *ᵥ v) = Fᴴ *ᵥ (F.pinvᴴ *ᵥ v) := rfl
      _ = (Fᴴ * F.pinvᴴ) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
      _ = (F.pinv * F)ᴴ *ᵥ v := by rw [Matrix.conjTranspose_mul]
      _ = (F.pinv * F) *ᵥ v := by rw [hHerm]
      _ = v := hv
  · rintro ⟨u, rfl⟩
    have hct : (F.pinv * F) * Fᴴ = Fᴴ := by
      have h := congrArg Matrix.conjTranspose
        ((Matrix.mul_assoc F F.pinv F).symm.trans (Matrix.mul_pinv_mul_self F))
      rwa [Matrix.conjTranspose_mul, (Matrix.isHermitian_pinv_mul F).eq] at h
    calc (F.pinv * F) *ᵥ Fᴴ.mulVecLin u
        = (F.pinv * F) *ᵥ (Fᴴ *ᵥ u) := rfl
      _ = ((F.pinv * F) * Fᴴ) *ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = Fᴴ *ᵥ u := by rw [hct]
      _ = Fᴴ.mulVecLin u := rfl

/-- Over a star-ordered field `R`, if `0 < F.rank` and `(B₂ᴴ * F).rank = F.rank`, then every
message `mVec` and noise vector `w₁` admit a distinct noise vector `w₂ ≠ w₁` producing the exact
same ciphertext under `oneSidedEncryptVec`. -/
theorem exists_distinct_noise_same_ciphertext {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    [DecidableEq r] {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} {F : Matrix m r R}
    (hF : 0 < F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank) (mVec : m → R) (w₁ : r → R) :
    ∃ w₂ : r → R, w₂ ≠ w₁ ∧
      oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) mVec w₂ =
        oneSidedEncryptVec (oneSidedPublicKey B₁ B₂ F) mVec w₁ := by
  classical
  have hne0 : Fᴴ ≠ 0 := by
    intro h0
    have hF0 : F = 0 := by
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using
        congrArg Matrix.conjTranspose h0
    rw [hF0, Matrix.rank_zero] at hF
    exact Nat.lt_irrefl 0 hF
  have hex : ∃ v : r → R, v ≠ 0 ∧ v ∈ LinearMap.range Fᴴ.mulVecLin := by
    by_contra h
    push Not at h
    apply hne0
    ext i j
    have hv : Fᴴ *ᵥ (Pi.single j 1) = 0 := by
      by_contra hne
      exact h (Fᴴ *ᵥ (Pi.single j 1)) hne ⟨Pi.single j 1, rfl⟩
    have hvi := congrFun hv i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
      Matrix.zero_apply] using hvi
  obtain ⟨v, hv0, hvmem⟩ := hex
  have hker : (1 - leftSketchInverse B₂ F * F) *ᵥ v = 0 :=
    (mem_ker_one_sub_mul_leftSketchInverse_iff hB₂ v).mpr hvmem
  refine ⟨w₁ + v, fun h ↦ hv0 (add_eq_left.mp h), ?_⟩
  by_contra hne
  apply oneSidedEncryptVec_ne_iff.mp hne
  simpa only [oneSidedPublicKey_snd, add_sub_cancel_left] using hker

end CiphertextRandomization

/-! ### 3. Rank-k normal form, Matsaglia–Styan characterization, and non-recovery -/

section NonUniquenessAndNullspace

/-- **Block characterization of `{1}`-inverses.** Over any ring `R`, a block matrix
`G = fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂` is an inner `{1}`-inverse of `fromBlocks 1 0 0 0` if and only if
`Z₁₁ = 1`. -/
theorem isInnerInverse_fromBlocks_iff {R α β₁ β₂ : Type*} [Ring R]
    [Fintype α] [Fintype β₁] [Fintype β₂] [DecidableEq α]
    (Z₁₁ : Matrix α α R) (Z₁₂ : Matrix α β₁ R) (Z₂₁ : Matrix β₂ α R) (Z₂₂ : Matrix β₂ β₁ R) :
    Matrix.IsInnerInverse
        (Matrix.fromBlocks (1 : Matrix α α R) (0 : Matrix α β₂ R)
          (0 : Matrix β₁ α R) (0 : Matrix β₁ β₂ R))
        (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂) ↔ Z₁₁ = 1 := by
  rw [Matrix.isInnerInverse_iff, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  constructor
  · intro h
    have h11 := congrArg Matrix.toBlocks₁₁ h
    simpa only [Matrix.toBlocks_fromBlocks₁₁] using h11
  · intro h
    rw [h]

/-- **Rank-`k` equivalence normal form.** Over any field `K`, every matrix `F : Matrix m r K` of
rank `k = F.rank` can be written as `F = P * (Matrix.fromBlocks 1 0 0 0).submatrix e₁ e₂ * S`
for invertible square matrices `P : Matrix m m K` and `S : Matrix r r K` and index equivalences
`e₁ : m ≃ Fin F.rank ⊕ Fin (Fintype.card m - F.rank)` and
`e₂ : r ≃ Fin F.rank ⊕ Fin (Fintype.card r - F.rank)`. -/
theorem exists_eq_mul_fromBlocks_mul_of_rank {K m r : Type*} [Field K]
    [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r] (F : Matrix m r K) :
    ∃ (e₁ : m ≃ Fin F.rank ⊕ Fin (Fintype.card m - F.rank))
      (e₂ : r ≃ Fin F.rank ⊕ Fin (Fintype.card r - F.rank))
      (P : Matrix m m K) (S : Matrix r r K),
      IsUnit P ∧ IsUnit S ∧
        F = P * (Matrix.fromBlocks (1 : Matrix (Fin F.rank) (Fin F.rank) K)
          (0 : Matrix (Fin F.rank) (Fin (Fintype.card r - F.rank)) K)
          (0 : Matrix (Fin (Fintype.card m - F.rank)) (Fin F.rank) K)
          (0 : Matrix (Fin (Fintype.card m - F.rank)) (Fin (Fintype.card r - F.rank)) K)).submatrix
          e₁ e₂ * S := by
  classical
  obtain ⟨L, R₀, hF⟩ := F.exists_eq_mul_fin_rank
  have hL_rank : L.rank = Fintype.card (Fin F.rank) :=
    Matrix.rank_left_factor_eq (Fintype.card_fin F.rank).symm hF
  have hL_inj : Function.Injective L.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective L).mp hL_rank
  have hL_li : LinearIndependent K L.col :=
    (Matrix.mulVec_injective_iff.mp hL_inj)
  have hR₀_rank : R₀.rank = Fintype.card (Fin F.rank) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin F.rank) = F.rank := Fintype.card_fin F.rank
      _ = (L * R₀).rank := congrArg Matrix.rank hF
      _ ≤ R₀.rank := Matrix.rank_mul_le_right L R₀
  have hR₀_li : LinearIndependent K R₀.row :=
    Matrix.mulVec_injective_iff.mp
      ((Matrix.rank_eq_card_iff_mulVec_injective R₀ᵀ).mp
        (by simpa only [Matrix.rank_transpose] using hR₀_rank))
  let W₁ : Submodule K (m → K) := Submodule.span K (Set.range L.col)
  let bW₁ : Module.Basis (Fin F.rank) K W₁ := Module.Basis.span hL_li
  have hW₁_dim : Module.finrank K W₁ = F.rank := by
    rw [Module.finrank_eq_card_basis bW₁, Fintype.card_fin]
  have hQ₁_dim : Module.finrank K ((m → K) ⧸ W₁) = Fintype.card m - F.rank := by
    have h := Submodule.finrank_quotient_add_finrank W₁
    rw [Module.finrank_fintype_fun_eq_card, hW₁_dim] at h
    omega
  let bQ₁ : Module.Basis (Fin (Fintype.card m - F.rank)) K ((m → K) ⧸ W₁) :=
    Module.finBasisOfFinrankEq K ((m → K) ⧸ W₁) hQ₁_dim
  let b₁ : Module.Basis (Fin F.rank ⊕ Fin (Fintype.card m - F.rank)) K (m → K) :=
    bW₁.sumQuot bQ₁
  have hm_card : Fintype.card m = Fintype.card (Fin F.rank ⊕ Fin (Fintype.card m - F.rank)) := by
    have hm_le : F.rank ≤ Fintype.card m := F.rank_le_card_height
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let e₁ : m ≃ Fin F.rank ⊕ Fin (Fintype.card m - F.rank) := Fintype.equivOfCardEq hm_card
  let P' : Matrix m (Fin F.rank ⊕ Fin (Fintype.card m - F.rank)) K :=
    Matrix.of fun i c ↦ (b₁ c) i
  let P : Matrix m m K := P'.submatrix id e₁
  have hP_col_li : LinearIndependent K P.col := by
    have hP_col : P.col = fun j ↦ b₁ (e₁ j) := rfl
    rw [hP_col]
    exact b₁.linearIndependent.comp e₁ e₁.injective
  have hP_unit : IsUnit P := Matrix.linearIndependent_col_iff_isUnit.mp hP_col_li
  let W₂ : Submodule K (r → K) := Submodule.span K (Set.range R₀.row)
  let bW₂ : Module.Basis (Fin F.rank) K W₂ := Module.Basis.span hR₀_li
  have hW₂_dim : Module.finrank K W₂ = F.rank := by
    rw [Module.finrank_eq_card_basis bW₂, Fintype.card_fin]
  have hQ₂_dim : Module.finrank K ((r → K) ⧸ W₂) = Fintype.card r - F.rank := by
    have h := Submodule.finrank_quotient_add_finrank W₂
    rw [Module.finrank_fintype_fun_eq_card, hW₂_dim] at h
    omega
  let bQ₂ : Module.Basis (Fin (Fintype.card r - F.rank)) K ((r → K) ⧸ W₂) :=
    Module.finBasisOfFinrankEq K ((r → K) ⧸ W₂) hQ₂_dim
  let b₂ : Module.Basis (Fin F.rank ⊕ Fin (Fintype.card r - F.rank)) K (r → K) :=
    bW₂.sumQuot bQ₂
  have hr_card : Fintype.card r = Fintype.card (Fin F.rank ⊕ Fin (Fintype.card r - F.rank)) := by
    have hr_le : F.rank ≤ Fintype.card r := F.rank_le_card_width
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let e₂ : r ≃ Fin F.rank ⊕ Fin (Fintype.card r - F.rank) := Fintype.equivOfCardEq hr_card
  let S' : Matrix (Fin F.rank ⊕ Fin (Fintype.card r - F.rank)) r K :=
    Matrix.of fun row j ↦ (b₂ row) j
  let S : Matrix r r K := S'.submatrix e₂ id
  have hS_row_li : LinearIndependent K S.row := by
    have hS_row : S.row = fun i ↦ b₂ (e₂ i) := rfl
    rw [hS_row]
    exact b₂.linearIndependent.comp e₂ e₂.injective
  have hS_unit : IsUnit S := by
    have hSt_li : LinearIndependent K Sᵀ.col := by
      simpa only [Matrix.col_transpose] using hS_row_li
    refine (Matrix.isUnit_iff_isUnit_det S).mpr ?_
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Sᵀ).mp (Matrix.linearIndependent_col_iff_isUnit.mp hSt_li)
  let E := Matrix.fromBlocks (1 : Matrix (Fin F.rank) (Fin F.rank) K)
    (0 : Matrix (Fin F.rank) (Fin (Fintype.card r - F.rank)) K)
    (0 : Matrix (Fin (Fintype.card m - F.rank)) (Fin F.rank) K)
    (0 : Matrix (Fin (Fintype.card m - F.rank)) (Fin (Fintype.card r - F.rank)) K)
  have hP'_inl (i : m) (t : Fin F.rank) : P' i (Sum.inl t) = L i t := by
    have hL := Module.Basis.span_apply hL_li t
    simp only [P', Matrix.of_apply, b₁, Module.Basis.sumQuot_inl, bW₁, hL]
    rfl
  have hS'_inl (t : Fin F.rank) (j : r) : S' (Sum.inl t) j = R₀ t j := by
    have hR := Module.Basis.span_apply hR₀_li t
    simp only [S', Matrix.of_apply, b₂, Module.Basis.sumQuot_inl, bW₂, hR]
    rfl
  have hPES : (P' * E) * S' = L * R₀ := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 (t : Fin F.rank) : (P' * E) i (Sum.inl t) = L i t := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [E, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one]
      rw [Finset.sum_ite_eq' Finset.univ t]
      simp [hP'_inl]
    have h2 (t : Fin (Fintype.card r - F.rank)) : (P' * E) i (Sum.inr t) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [E]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hS'_inl]
  have hmul : P * E.submatrix e₁ e₂ * S = (P' * E) * S' := by
    have h1 : P * E.submatrix e₁ e₂ = (P' * E).submatrix id e₂ := by
      simpa only [P] using Matrix.submatrix_mul_equiv P' E id e₁ e₂
    rw [h1]
    simpa only [S, Matrix.submatrix_id_id] using
      Matrix.submatrix_mul_equiv (P' * E) S' id e₂ id
  exact ⟨e₁, e₂, P, S, hP_unit, hS_unit, ((hmul.trans hPES).trans hF.symm).symm⟩

/-- **Matsaglia–Styan characterization of `{1}`-inverses.** Given a rank-`k` equivalence normal
form `F = P * (Matrix.fromBlocks 1 0 0 0).submatrix e₁ e₂ * S` with invertible `P` and `S`, a
matrix `G : Matrix r m R` is an inner `{1}`-inverse of `F` if and only if
`G = S⁻¹ * (Matrix.fromBlocks 1 Z₁ Z₂ Z₃).submatrix e₂ e₁ * P⁻¹` for some matrices
`Z₁, Z₂, Z₃`. -/
theorem isInnerInverse_iff_exists_fromBlocks {R m r α β₁ β₂ : Type*} [CommRing R]
    [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r] [DecidableEq α]
    (e₁ : m ≃ α ⊕ β₁) (e₂ : r ≃ α ⊕ β₂)
    {P : Matrix m m R} {S : Matrix r r R} (hP : IsUnit P) (hS : IsUnit S)
    (F : Matrix m r R)
    (hF : F = P * (Matrix.fromBlocks (1 : Matrix α α R) (0 : Matrix α β₂ R)
      (0 : Matrix β₁ α R) (0 : Matrix β₁ β₂ R)).submatrix e₁ e₂ * S)
    (G : Matrix r m R) :
    Matrix.IsInnerInverse F G ↔
      ∃ (Z₁ : Matrix α β₁ R) (Z₂ : Matrix β₂ α R) (Z₃ : Matrix β₂ β₁ R),
        G = S⁻¹ * (Matrix.fromBlocks (1 : Matrix α α R) Z₁ Z₂ Z₃).submatrix e₂ e₁ * P⁻¹ := by
  classical
  have : Finite (α ⊕ β₁) := Finite.of_equiv m e₁
  have : Finite (α ⊕ β₂) := Finite.of_equiv r e₂
  have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β₁) Sum.inl_injective
  have : Finite β₁ := Finite.of_injective (Sum.inr : β₁ → α ⊕ β₁) Sum.inr_injective
  have : Finite β₂ := Finite.of_injective (Sum.inr : β₂ → α ⊕ β₂) Sum.inr_injective
  let _instα : Fintype α := Fintype.ofFinite α
  let _instβ₁ : Fintype β₁ := Fintype.ofFinite β₁
  let _instβ₂ : Fintype β₂ := Fintype.ofFinite β₂
  let E : Matrix (α ⊕ β₁) (α ⊕ β₂) R :=
    Matrix.fromBlocks (1 : Matrix α α R) 0 0 0
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hPP' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  let G' : Matrix (α ⊕ β₂) (α ⊕ β₁) R := (S * G * P).submatrix e₂.symm e₁.symm
  have hG_reconstruct : G = S⁻¹ * G'.submatrix e₂ e₁ * P⁻¹ := by
    have hG'sub : G'.submatrix e₂ e₁ = S * G * P := by
      simp only [G', Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rw [hG'sub]
    calc G = (1 : Matrix r r R) * G * (1 : Matrix m m R) := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (S⁻¹ * S) * G * (P * P⁻¹) := by rw [hSS', hPP']
      _ = S⁻¹ * (S * G * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
  have hFG : F * G * F = P * (E * G' * E).submatrix e₁ e₂ * S := by
    have hEGE : (E * G' * E).submatrix e₁ e₂ =
        E.submatrix e₁ e₂ * G'.submatrix e₂ e₁ * E.submatrix e₁ e₂ := by
      rw [← Matrix.submatrix_mul_equiv (E * G') E e₁ e₁ e₂,
        ← Matrix.submatrix_mul_equiv E G' e₁ e₂ e₁]
    rw [hF, hG_reconstruct]
    calc (P * E.submatrix e₁ e₂ * S) * (S⁻¹ * G'.submatrix e₂ e₁ * P⁻¹) *
          (P * E.submatrix e₁ e₂ * S)
        = P * E.submatrix e₁ e₂ * (S * S⁻¹) * G'.submatrix e₂ e₁ * (P⁻¹ * P) *
            E.submatrix e₁ e₂ * S := by simp only [Matrix.mul_assoc]
      _ = P * (E.submatrix e₁ e₂ * G'.submatrix e₂ e₁ * E.submatrix e₁ e₂) * S := by
            rw [hSS, hPP, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P * (E * G' * E).submatrix e₁ e₂ * S := by rw [hEGE]
  have hcancel : Matrix.IsInnerInverse F G ↔ Matrix.IsInnerInverse E G' := by
    rw [Matrix.isInnerInverse_iff, hFG, hF, Matrix.isInnerInverse_iff]
    constructor
    · intro h
      have hmid : (E * G' * E).submatrix e₁ e₂ = E.submatrix e₁ e₂ := by
        calc (E * G' * E).submatrix e₁ e₂
            = P⁻¹ * (P * (E * G' * E).submatrix e₁ e₂ * S) * S⁻¹ := by
                simp only [Matrix.mul_assoc, hSS, Matrix.mul_one]
                rw [← Matrix.mul_assoc P⁻¹ P, hPP, Matrix.one_mul]
          _ = P⁻¹ * (P * E.submatrix e₁ e₂ * S) * S⁻¹ := by rw [h]
          _ = E.submatrix e₁ e₂ := by
                simp only [Matrix.mul_assoc, hSS, Matrix.mul_one]
                rw [← Matrix.mul_assoc P⁻¹ P, hPP, Matrix.one_mul]
      ext i j
      have hij := congrArg (fun M : Matrix m r R ↦ M (e₁.symm i) (e₂.symm j)) hmid
      simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using hij
    · intro h
      rw [h]
  rw [hcancel]
  have hG'_blocks :
      G' = Matrix.fromBlocks G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁ G'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks G').symm
  constructor
  · intro hIn
    have h11 : G'.toBlocks₁₁ = 1 := by
      rw [hG'_blocks] at hIn
      exact (isInnerInverse_fromBlocks_iff G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁
        G'.toBlocks₂₂).mp hIn
    refine ⟨G'.toBlocks₁₂, G'.toBlocks₂₁, G'.toBlocks₂₂, ?_⟩
    rw [← h11, ← hG'_blocks]
    exact hG_reconstruct
  · rintro ⟨Z₁, Z₂, Z₃, hGeq⟩
    have hG'eq : G' = Matrix.fromBlocks 1 Z₁ Z₂ Z₃ := by
      have hmid : G'.submatrix e₂ e₁ =
          (Matrix.fromBlocks (1 : Matrix α α R) Z₁ Z₂ Z₃).submatrix e₂ e₁ := by
        calc G'.submatrix e₂ e₁ = S * G * P := by
                simp only [G', Matrix.submatrix_submatrix, Equiv.symm_comp_self,
                  Matrix.submatrix_id_id]
          _ = S * (S⁻¹ * (Matrix.fromBlocks (1 : Matrix α α R) Z₁ Z₂ Z₃).submatrix e₂ e₁ * P⁻¹) *
                P := by rw [hGeq]
          _ = (Matrix.fromBlocks (1 : Matrix α α R) Z₁ Z₂ Z₃).submatrix e₂ e₁ := by
                simp only [Matrix.mul_assoc]
                rw [hPP, Matrix.mul_one, ← Matrix.mul_assoc S S⁻¹, hSS, Matrix.one_mul]
      ext i j
      have hij := congrArg (fun M : Matrix r m R ↦ M (e₂.symm i) (e₁.symm j)) hmid
      simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using hij
    rw [hG'eq]
    exact (isInnerInverse_fromBlocks_iff 1 Z₁ Z₂ Z₃).mpr rfl

/-- Over a star-ordered field `R`, if `(Bᴴ * F).rank = F.rank`, then `F` is an inner
`{1}`-inverse of `Y* = leftSketchInverse B F`, and `(leftSketchInverse B F).pinv` is also an
inner `{1}`-inverse of `leftSketchInverse B F`. -/
theorem isInnerInverse_leftSketchInverse_pinv {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s]
    (B : Matrix m s R) (F : Matrix m r R) (hB : (Bᴴ * F).rank = F.rank) :
    Matrix.IsInnerInverse (leftSketchInverse B F) F ∧
      Matrix.IsInnerInverse (leftSketchInverse B F) (leftSketchInverse B F).pinv :=
  ⟨(isReflexiveInverse_leftSketchInverse hB).isOuterInverse.isInnerInverse_symm,
    (Matrix.isReflexiveInverse_pinv (leftSketchInverse B F)).isInnerInverse⟩

/-- **Non-invertibility of `Y* * F` in the rank-deficient regime.** Over a star-ordered field `R`,
if `F.rank < Fintype.card r`, then `leftSketchInverse B F * F ≠ 1` for every sketch matrix `B`. -/
theorem leftSketchInverse_mul_ne_one_of_rank_lt {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s] [DecidableEq r]
    {B : Matrix m s R} {F : Matrix m r R} (hr : F.rank < Fintype.card r) :
    leftSketchInverse B F * F ≠ 1 := by
  intro heq
  have hle : (leftSketchInverse B F * F).rank ≤ F.rank := Matrix.rank_mul_le_right _ F
  rw [heq, Matrix.rank_one] at hle
  omega

/-- **Non-recovery obstruction for pseudoinverse cancellation.** Over a star-ordered field `R`,
if `F.rank < Fintype.card m`, then `(leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1`
for every pair of sketch matrices `B₁`, `B₂`. -/
theorem pinv_leftSketchInverse_mul_ne_one_of_rank_lt {R m r s₁ s₂ : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁]
    [Fintype s₂] [DecidableEq m] {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} {F : Matrix m r R}
    (hr : F.rank < Fintype.card m) :
    (leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1 := by
  intro heq
  have hle : ((leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F).rank ≤
      (leftSketchInverse B₁ F).pinv.rank := Matrix.rank_mul_le_left _ _
  rw [heq, Matrix.rank_one, Matrix.rank_pinv, rank_leftSketchInverse_eq_sketch] at hle
  have hBF : (B₁ᴴ * F).rank ≤ F.rank := Matrix.rank_mul_le_right B₁ᴴ F
  omega

/-- Over a star-ordered field `R`, if `(Bᴴ * F).rank = F.rank`, then
`leftSketchInverse B F * (leftSketchInverse B F).pinv = F.pinv * F`. -/
theorem leftSketchInverse_mul_pinv_eq_pinv_mul {R m r s : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s]
    {B : Matrix m s R} {F : Matrix m r R} (hB : (Bᴴ * F).rank = F.rank) :
    leftSketchInverse B F * (leftSketchInverse B F).pinv = F.pinv * F := by
  let Y := leftSketchInverse B F
  have hLS : Matrix.IsLeastSquaresInverse Y F := by
    refine ⟨isOuterInverse_leftSketchInverse B F, ?_⟩
    rw [show Y * F = F.pinv * F from leftSketchInverse_mul_eq_pinv_mul hB]
    exact Matrix.isHermitian_pinv_mul F
  exact (hLS.mul_eq (Matrix.isLeastSquaresInverse_pinv Y)).symm.trans
    (leftSketchInverse_mul_eq_pinv_mul hB)

/-- Over a star-ordered field `R`, whenever `(B₁ᴴ * F).rank = F.rank` and
`(B₂ᴴ * F).rank = F.rank`, the matrix product `(Y₁*).pinv * (Y₂* * F)` collapses exactly to
`(Y₁*).pinv`. -/
theorem pinv_leftSketchInverse_mul_sketch_eq_pinv {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} {F : Matrix m r R}
    (hB₁ : (B₁ᴴ * F).rank = F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank) :
    (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) =
      (leftSketchInverse B₁ F).pinv := by
  let Y₁ := leftSketchInverse B₁ F
  have h1 : Y₁ * Y₁.pinv = leftSketchInverse B₂ F * F :=
    (leftSketchInverse_mul_pinv_eq_pinv_mul hB₁).trans (leftSketchInverse_mul_eq_pinv_mul hB₂).symm
  calc Y₁.pinv * (leftSketchInverse B₂ F * F)
      = Y₁.pinv * (Y₁ * Y₁.pinv) := by rw [h1]
    _ = Y₁.pinv * Y₁ * Y₁.pinv := (Matrix.mul_assoc Y₁.pinv Y₁ Y₁.pinv).symm
    _ = Y₁.pinv := Matrix.pinv_mul_self_mul_pinv Y₁

/-- **Exact characterization of pseudoinverse recovery from `(Y₁*).pinv * (Y₂* * F)`.** Over a
star-ordered field `R`, if `(B₁ᴴ * F).rank = F.rank` and `(B₂ᴴ * F).rank = F.rank`, then
`(leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) = F` holds if and only if
`(F * leftSketchInverse B₁ F).IsHermitian`. -/
theorem pinv_leftSketchInverse_mul_sketch_eq_iff {R m r s₁ s₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁] [Fintype s₂]
    {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} {F : Matrix m r R}
    (hB₁ : (B₁ᴴ * F).rank = F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank) :
    (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) = F ↔
      (F * leftSketchInverse B₁ F).IsHermitian := by
  let Y₁ := leftSketchInverse B₁ F
  rw [pinv_leftSketchInverse_mul_sketch_eq_pinv hB₁ hB₂]
  constructor
  · intro h
    have hHerm := Matrix.isHermitian_pinv_mul Y₁
    rwa [h] at hHerm
  · intro hHerm
    have hMP : Matrix.IsMoorePenroseInverse Y₁ F := by
      refine ⟨isOuterInverse_leftSketchInverse B₁ F,
        isInnerInverse_leftSketchInverse hB₁, ?_, hHerm⟩
      rw [show Y₁ * F = F.pinv * F from leftSketchInverse_mul_eq_pinv_mul hB₁]
      exact Matrix.isHermitian_pinv_mul F
    exact hMP.eq_pinv.symm

/-- Whenever `F * leftSketchInverse B₁ F` is not Hermitian (and `B₁, B₂` preserve the rank of
`F`), `(leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) ≠ F`. -/
theorem pinv_leftSketchInverse_mul_sketch_ne_of_not_isHermitian {R m r s₁ s₂ : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₁]
    [Fintype s₂] {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R} {F : Matrix m r R}
    (hB₁ : (B₁ᴴ * F).rank = F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank)
    (hnot : ¬ (F * leftSketchInverse B₁ F).IsHermitian) :
    (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) ≠ F :=
  fun h ↦ hnot ((pinv_leftSketchInverse_mul_sketch_eq_iff hB₁ hB₂).mp h)

/-- **Homogeneous nullspace characterization.** Over any ring `R`, `S₀ - S₀ * (Y₂star * F) = 0`
holds if and only if `S₀ * (1 - Y₂star * F) = 0`, which holds in particular for every
`S₀ = U * F` whenever `Y₂star` is an inner `{1}`-inverse of `F`. -/
theorem homogeneous_right_annihilator_iff {R t m r : Type*} [Ring R] [Fintype m]
    [Fintype r] [DecidableEq r] (S₀ : Matrix t r R) (Y₂star : Matrix r m R) (F : Matrix m r R) :
    S₀ - S₀ * (Y₂star * F) = 0 ↔ S₀ * (1 - Y₂star * F) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]

/-- Every matrix `S₀ = U * F` solves `S₀ - S₀ * (Y₂star * F) = 0` when `Y₂star` is an inner
`{1}`-inverse of `F`. -/
theorem mul_sub_mul_left_eq_zero_of_isInnerInverse {R t m r : Type*} [Ring R] [Fintype m]
    [Fintype r] {F : Matrix m r R} {Y₂star : Matrix r m R}
    (hY : Matrix.IsInnerInverse F Y₂star) (U : Matrix t m R) :
    (U * F) - (U * F) * (Y₂star * F) = 0 := by
  rw [Matrix.mul_assoc U F (Y₂star * F), ← Matrix.mul_assoc F Y₂star F, hY.mul_mul_eq_self,
    sub_self]

/-- Over a star-ordered field `R`, if `(B₂ᴴ * F).rank = F.rank`, then the left nullspace
`LinearMap.ker (1 - leftSketchInverse B₂ F * F)ᵀ.mulVecLin` has dimension equal to `F.rank`. -/
theorem finrank_ker_transpose_one_sub_leftSketchInverse_mul {R m r s₂ : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [Fintype s₂]
    [DecidableEq r] {B₂ : Matrix m s₂ R} {F : Matrix m r R} (hB₂ : (B₂ᴴ * F).rank = F.rank) :
    Module.finrank R (LinearMap.ker (1 - leftSketchInverse B₂ F * F)ᵀ.mulVecLin) = F.rank := by
  have h := (1 - leftSketchInverse B₂ F * F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  change (1 - leftSketchInverse B₂ F * F)ᵀ.rank +
      Module.finrank R (LinearMap.ker (1 - leftSketchInverse B₂ F * F)ᵀ.mulVecLin) =
    Module.finrank R (r → R) at h
  rw [Matrix.rank_transpose, rank_one_sub_mul_leftSketchInverse_eq,
    Module.finrank_fintype_fun_eq_card, hB₂] at h
  have hle : F.rank ≤ Fintype.card r := F.rank_le_card_width
  omega

end NonUniquenessAndNullspace

/-! ### 4. Two-sided hidden-projector cryptosystem -/

section TwoSidedCrypto

/-- Public key `((Y₁*, Y₂* * F), (X₁, Hᴴ * X₂))` for the two-sided general hidden-projector
cryptosystem. -/
noncomputable def twoSidedPublicKey {R m n r q s₁ s₂ t₁ t₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    [Fintype s₁] [Fintype s₂] [Fintype t₁] [Fintype t₂]
    (B₁ : Matrix m s₁ R) (B₂ : Matrix m s₂ R) (F : Matrix m r R)
    (H : Matrix n q R) (D₁ : Matrix n t₁ R) (D₂ : Matrix n t₂ R) :
    (Matrix r m R × Matrix r r R) × (Matrix n q R × Matrix q q R) :=
  ((leftSketchInverse B₁ F, leftSketchInverse B₂ F * F),
    (rightSketchInverse H D₁, Hᴴ * rightSketchInverse H D₂))

/-- Definitional unfolding of `twoSidedPublicKey`. -/
theorem twoSidedPublicKey_def {R m n r q s₁ s₂ t₁ t₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    [Fintype s₁] [Fintype s₂] [Fintype t₁] [Fintype t₂]
    (B₁ : Matrix m s₁ R) (B₂ : Matrix m s₂ R) (F : Matrix m r R)
    (H : Matrix n q R) (D₁ : Matrix n t₁ R) (D₂ : Matrix n t₂ R) :
    twoSidedPublicKey B₁ B₂ F H D₁ D₂ =
      ((leftSketchInverse B₁ F, leftSketchInverse B₂ F * F),
        (rightSketchInverse H D₁, Hᴴ * rightSketchInverse H D₂)) := rfl

/-- Two-sided encryption `E₂(P, M, W) = P.1.1 * M * P.2.1 + W - P.1.2 * W * P.2.2`. -/
def twoSidedEncrypt {R m n r q : Type*} [Ring R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    (P : (Matrix r m R × Matrix r r R) × (Matrix n q R × Matrix q q R))
    (M : Matrix m n R) (W : Matrix r q R) : Matrix r q R :=
  P.1.1 * M * P.2.1 + W - P.1.2 * W * P.2.2

/-- Definitional unfolding of `twoSidedEncrypt`. -/
theorem twoSidedEncrypt_def {R m n r q : Type*} [Ring R] [Fintype m] [Fintype n] [Fintype r]
    [Fintype q] (P : (Matrix r m R × Matrix r r R) × (Matrix n q R × Matrix q q R))
    (M : Matrix m n R) (W : Matrix r q R) :
    twoSidedEncrypt P M W = P.1.1 * M * P.2.1 + W - P.1.2 * W * P.2.2 := rfl

/-- Two-sided decryption `D₂(S, C) = S.1 * C * S.2` for secret key `S = (F, Hᴴ)`. -/
def twoSidedDecrypt {R m n r q : Type*} [Ring R] [Fintype r] [Fintype q]
    (S : Matrix m r R × Matrix q n R) (C : Matrix r q R) : Matrix m n R :=
  S.1 * C * S.2

/-- Definitional unfolding of `twoSidedDecrypt`. -/
theorem twoSidedDecrypt_def {R m n r q : Type*} [Ring R] [Fintype r] [Fintype q]
    (S : Matrix m r R × Matrix q n R) (C : Matrix r q R) :
    twoSidedDecrypt S C = S.1 * C * S.2 := rfl

/-- **Two-sided general cryptosystem decryption correctness.** Over a star-ordered field `R`, if
`B₁, B₂` preserve the rank of `F`, `D₁, D₂` preserve the rank of `H`,
`LinearMap.range M.mulVecLin ≤ LinearMap.range F.mulVecLin`, and
`LinearMap.range Mᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin`, then
`twoSidedDecrypt (F, Hᴴ) (twoSidedEncrypt (twoSidedPublicKey B₁ B₂ F H D₁ D₂) M W) = M` for every
noise matrix `W`. -/
theorem twoSidedDecrypt_twoSidedEncrypt {R m n r q s₁ s₂ t₁ t₂ : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype q]
    [Fintype s₁] [Fintype s₂] [Fintype t₁] [Fintype t₂]
    {F : Matrix m r R} {H : Matrix n q R} {B₁ : Matrix m s₁ R} {B₂ : Matrix m s₂ R}
    {D₁ : Matrix n t₁ R} {D₂ : Matrix n t₂ R}
    (hB₁ : (B₁ᴴ * F).rank = F.rank) (hB₂ : (B₂ᴴ * F).rank = F.rank)
    (hD₁ : (Hᴴ * D₁).rank = H.rank) (hD₂ : (Hᴴ * D₂).rank = H.rank)
    {M : Matrix m n R}
    (hMF : LinearMap.range M.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (hMH : LinearMap.range Mᴴ.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (W : Matrix r q R) :
    twoSidedDecrypt (F, Hᴴ)
      (twoSidedEncrypt (twoSidedPublicKey B₁ B₂ F H D₁ D₂) M W) = M := by
  rw [twoSidedDecrypt_def, twoSidedEncrypt_def, twoSidedPublicKey_def]
  have hY₁ : F * leftSketchInverse B₁ F * M = M :=
    mul_leftSketchInverse_mul_of_range_le hB₁ hMF
  have hX₁ : M * rightSketchInverse H D₁ * Hᴴ = M :=
    mul_rightSketchInverse_mul_conjTranspose_of_range_le hD₁ hMH
  have hY₂ : F * leftSketchInverse B₂ F * F = F :=
    (isInnerInverse_leftSketchInverse hB₂).mul_mul_eq_self
  have hX₂ : Hᴴ * rightSketchInverse H D₂ * Hᴴ = Hᴴ :=
    (isInnerInverse_rightSketchInverse hD₂).mul_mul_eq_self
  have hmain : F * (leftSketchInverse B₁ F * M * rightSketchInverse H D₁) * Hᴴ = M := by
    calc F * (leftSketchInverse B₁ F * M * rightSketchInverse H D₁) * Hᴴ
        = (F * leftSketchInverse B₁ F * M) * rightSketchInverse H D₁ * Hᴴ := by
            simp only [Matrix.mul_assoc]
      _ = M * rightSketchInverse H D₁ * Hᴴ := by rw [hY₁]
      _ = M := hX₁
  have hhom : F * ((leftSketchInverse B₂ F * F) * W * (Hᴴ * rightSketchInverse H D₂)) * Hᴴ =
      F * W * Hᴴ := by
    calc F * ((leftSketchInverse B₂ F * F) * W * (Hᴴ * rightSketchInverse H D₂)) * Hᴴ
        = (F * leftSketchInverse B₂ F * F) * W * (Hᴴ * rightSketchInverse H D₂ * Hᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = F * W * Hᴴ := by rw [hY₂, hX₂]
  calc F * (leftSketchInverse B₁ F * M * rightSketchInverse H D₁ + W -
          (leftSketchInverse B₂ F * F) * W * (Hᴴ * rightSketchInverse H D₂)) * Hᴴ
      = F * (leftSketchInverse B₁ F * M * rightSketchInverse H D₁) * Hᴴ + F * W * Hᴴ -
          F * ((leftSketchInverse B₂ F * F) * W * (Hᴴ * rightSketchInverse H D₂)) * Hᴴ := by
            rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    _ = M + F * W * Hᴴ - F * W * Hᴴ := by rw [hmain, hhom]
    _ = M := add_sub_cancel_right M _

end TwoSidedCrypto

/-! ### 5. Concrete rational examples for Section 9 cryptosystems -/

section SectionNineExamples

private lemma rank_eq_one_of_eq_mul_finOne {m n R : Type*} [Fintype n] [Field R]
    {M : Matrix m n R} (u : Matrix m (Fin 1) R) (v : Matrix (Fin 1) n R)
    (hfac : M = u * v) {i₀ : m} {j₀ : n} (hne : M i₀ j₀ ≠ 0) : M.rank = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · calc M.rank = (u * v).rank := by rw [hfac]
      _ ≤ u.rank := Matrix.rank_mul_le_left u v
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width u
      _ = 1 := Fintype.card_fin 1
  · refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    change Module.finrank R (LinearMap.range M.mulVecLin) = 0 at h0
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hcol : M.mulVecLin (Pi.single j₀ 1) = 0 := by
      rw [← Submodule.mem_bot R, ← hbot]
      exact LinearMap.mem_range_self _ _
    have hval := congrFun hcol i₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply] at hval
    exact hne hval

/-- Concrete rational witness for the one-sided hidden-projector cryptosystem on the rank-`1`
`2 × 3` factor `F = ![![0, 1, 1/2], ![0, 2, 1]]`:
1. With distinct rank-preserving sketch matrices `B₁` and `B₂`, decryption recovers every message
   column of `F` for arbitrary noise `w`.
2. Every message admits distinct ciphertexts under distinct noise vectors.
3. Pseudoinverse elimination fails: `Y₁*.pinv * Y₂* ≠ 1` and `Y₁*.pinv * (Y₂* * F) ≠ F`. -/
theorem sectionNine_oneSided_crypto_example :
    let F : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let B₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]
    let B₂ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 0], ![0, 1]]
    let P := oneSidedPublicKey B₁ B₂ F
    let mVec : Fin 2 → ℚ := ![1, 2]
    F.rank = 1 ∧ (B₁ᴴ * F).rank = 1 ∧ (B₂ᴴ * F).rank = 1 ∧
      (∀ w : Fin 3 → ℚ, oneSidedDecryptVec F (oneSidedEncryptVec P mVec w) = mVec) ∧
      (∃ w : Fin 3 → ℚ, oneSidedEncryptVec P mVec w ≠ oneSidedEncryptVec P mVec 0) ∧
      (leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1 ∧
      (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) ≠ F := by
  intro F B₁ B₂ P mVec
  obtain ⟨hF_rank, _, _, _, _, _, _, _, _, _⟩ := sectionSix_rankDeficient_example
  have hB₁F : B₁ᴴ * F = Matrix.of ![![0, 1, 1 / 2], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₁, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₁_rank : (B₁ᴴ * F).rank = 1 := by
    refine rank_eq_one_of_eq_mul_finOne (Matrix.of ![![1], ![0]]) (Matrix.of ![![0, 1, 1 / 2]])
      ?_ (i₀ := 0) (j₀ := 1) ?_
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    · rw [hB₁F]
      norm_num
  have hB₂F : B₂ᴴ * F = Matrix.of ![![0, 0, 0], ![0, 2, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₂, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₂_rank : (B₂ᴴ * F).rank = 1 := by
    refine rank_eq_one_of_eq_mul_finOne (Matrix.of ![![0], ![1]]) (Matrix.of ![![0, 2, 1]])
      ?_ (i₀ := 1) (j₀ := 1) ?_
    · rw [hB₂F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    · rw [hB₂F]
      norm_num
  have hm_mem : mVec ∈ LinearMap.range F.mulVecLin := by
    refine ⟨![0, 1, 0], ?_⟩
    ext i
    fin_cases i <;> norm_num [F, mVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdec : ∀ w : Fin 3 → ℚ, oneSidedDecryptVec F (oneSidedEncryptVec P mVec w) = mVec :=
    fun w ↦ oneSidedDecryptVec_oneSidedEncryptVec
      (hB₁_rank.trans hF_rank.symm) (hB₂_rank.trans hF_rank.symm) hm_mem w
  have hrlt : (B₂ᴴ * F).rank < Fintype.card (Fin 3) := by rw [hB₂_rank, Fintype.card_fin]; omega
  obtain ⟨w₂, hw₂⟩ := exists_distinct_ciphertexts_of_rank_lt (B₁ := B₁) hrlt mVec 0
  have hFlt : F.rank < Fintype.card (Fin 2) := by rw [hF_rank, Fintype.card_fin]; omega
  have hne1 : (leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1 :=
    pinv_leftSketchInverse_mul_ne_one_of_rank_lt hFlt
  have hB₁F_pinv : (B₁ᴴ * F).pinv = Matrix.of ![![0, 0], ![4 / 5, 0], ![2 / 5, 0]] := by
    let G₁ : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![0, 0], ![4 / 5, 0], ![2 / 5, 0]]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [hB₁F]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hB₁F]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hY₁ : leftSketchInverse B₁ F = Matrix.of ![![0, 0], ![4 / 5, 0], ![2 / 5, 0]] := by
    rw [leftSketchInverse_def, hB₁F_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₂F_pinv : (B₂ᴴ * F).pinv = Matrix.of ![![0, 0], ![0, 2 / 5], ![0, 1 / 5]] := by
    let G₂ : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![0, 0], ![0, 2 / 5], ![0, 1 / 5]]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hB₂F]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [G₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [hB₂F]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [G₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [hB₂F]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [G₂, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hB₂F]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [G₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hY₂ : leftSketchInverse B₂ F = Matrix.of ![![0, 0], ![0, 2 / 5], ![0, 1 / 5]] := by
    rw [leftSketchInverse_def, hB₂F_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hY₁_pinv : (leftSketchInverse B₁ F).pinv = Matrix.of ![![0, 1, 1 / 2], ![0, 0, 0]] := by
    let Y₁ := Matrix.of ![![0, 0], ![4 / 5, 0], ![2 / 5, 0]]
    let G₁ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 0, 0]]
    rw [hY₁]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Y₁, G₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Y₁, G₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [Y₁, G₁, Matrix.mul_apply, Fin.sum_univ_two]
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [Y₁, G₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hY₁Y₂F : (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) ≠ F := by
    rw [hY₁_pinv, hY₂]
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℚ ↦ M 1 1) h
    norm_num [F, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] at h11
  exact ⟨hF_rank, hB₁_rank, hB₂_rank, hdec, ⟨w₂, hw₂⟩, hne1, hY₁Y₂F⟩

/-- Concrete rational joint non-vacuity witness for `twoSidedDecrypt_twoSidedEncrypt`: with the
rank-`1` factors `F`, `H`, `B₁`, `D₁` from Section 8 and `M = F`, two-sided encryption recovers
`M` exactly for every perturbation matrix `W : Matrix (Fin 3) (Fin 2) ℚ`. -/
theorem sectionNine_twoSided_crypto_example :
    let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let F : Matrix (Fin 2) (Fin 3) ℚ := A
    let H : Matrix (Fin 3) (Fin 2) ℚ := Fᴴ
    let B : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 1], ![2, 0, 2]]
    let D : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0], ![1, 1]]
    let P := twoSidedPublicKey B B F H D D
    ∀ W : Matrix (Fin 3) (Fin 2) ℚ, twoSidedDecrypt (F, Hᴴ) (twoSidedEncrypt P A W) = A := by
  intro A F H B D P W
  obtain ⟨hF_rank, hH_rank, hBF_rank, hHD_rank, _, _, _, _, _, _⟩ :=
    sectionSix_rankDeficient_example
  exact twoSidedDecrypt_twoSidedEncrypt
    (hBF_rank.trans hF_rank.symm) (hBF_rank.trans hF_rank.symm)
    (hHD_rank.trans hH_rank.symm) (hHD_rank.trans hH_rank.symm) le_rfl le_rfl W

/-- Concrete rational counterexample showing that without the rank-preservation condition
`(B₂ᴴ * F).rank = F.rank` (omitted by a repeated `B₁` in Section 9), one-sided decryption fails
even when `B₁, B₂ : Matrix (Fin 2) (Fin 3) ℚ` are both nonzero and `(B₁ᴴ * F).rank = F.rank`. -/
theorem oneSidedDecryptVec_counterexample_without_rank_B₂F :
    let F : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let B₁ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
    let B₂ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![2, 0, 0], ![-1, 0, 0]]
    let P := oneSidedPublicKey B₁ B₂ F
    let mVec : Fin 2 → ℚ := ![1, 2]
    let w : Fin 3 → ℚ := ![0, 1, 0]
    B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ F.rank = 1 ∧ (B₁ᴴ * F).rank = 1 ∧ (B₂ᴴ * F).rank ≠ 1 ∧
      oneSidedDecryptVec F (oneSidedEncryptVec P mVec w) ≠ mVec := by
  intro F B₁ B₂ P mVec w
  obtain ⟨hF_rank, _, _, _, _, _, _⟩ := sectionNine_oneSided_crypto_example
  have hB₁_ne0 : B₁ ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℚ ↦ M 0 0) h
    norm_num [B₁] at h00
  have hB₂_ne0 : B₂ ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℚ ↦ M 0 0) h
    norm_num [B₂] at h00
  have hB₁F : B₁ᴴ * F = Matrix.of ![![0, 1, 1 / 2], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₁, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₁_rank : (B₁ᴴ * F).rank = 1 := by
    refine rank_eq_one_of_eq_mul_finOne (Matrix.of ![![1], ![0], ![0]])
      (Matrix.of ![![0, 1, 1 / 2]]) ?_ (i₀ := 0) (j₀ := 1) ?_
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    · rw [hB₁F]
      norm_num
  have hB₂F0 : B₂ᴴ * F = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₂, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₂_rank : (B₂ᴴ * F).rank ≠ 1 := by
    rw [hB₂F0, Matrix.rank_zero]
    exact zero_ne_one
  have hY₂ : leftSketchInverse B₂ F = 0 := by
    rw [leftSketchInverse_def, hB₂F0, Matrix.pinv_zero, Matrix.zero_mul]
  have hm_mem : ∃ g : Fin 3 → ℚ, F *ᵥ g = mVec := by
    refine ⟨![0, 1, 0], ?_⟩
    ext i
    fin_cases i <;> norm_num [F, mVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hY₁ : F *ᵥ (leftSketchInverse B₁ F *ᵥ mVec) = mVec :=
    (isInnerInverse_leftSketchInverse (hB₁_rank.trans hF_rank.symm)).exists_mulVec_eq_iff.mp
      hm_mem
  have hneq : oneSidedDecryptVec F (oneSidedEncryptVec P mVec w) ≠ mVec := by
    rw [oneSidedDecryptVec_def, oneSidedEncryptVec_def, oneSidedPublicKey_fst,
      oneSidedPublicKey_snd, hY₂, Matrix.zero_mul, sub_zero, Matrix.one_mulVec,
      Matrix.mulVec_add, hY₁]
    intro h
    have h0 := congrFun h 0
    norm_num [F, mVec, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  exact ⟨hB₁_ne0, hB₂_ne0, hF_rank, hB₁_rank, hB₂_rank, hneq⟩

/-- Concrete rational counterexample showing that distinct noise vectors `w₁ ≠ w₂` can yield the
exact same one-sided ciphertext even when `(B₁ᴴ * F).rank = (B₂ᴴ * F).rank = F.rank = 1` and
`B₁, B₂ : Matrix (Fin 2) (Fin 3) ℚ` are distinct rank-preserving matrices. -/
theorem oneSidedEncryptVec_eq_counterexample_of_ne :
    let F : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let B₁ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
    let B₂ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 0, 0], ![0, 1, 0]]
    let P := oneSidedPublicKey B₁ B₂ F
    let mVec : Fin 2 → ℚ := ![1, 2]
    let w₁ : Fin 3 → ℚ := 0
    let w₂ : Fin 3 → ℚ := ![0, 2, 1]
    F.rank = 1 ∧ (B₁ᴴ * F).rank = 1 ∧ (B₂ᴴ * F).rank = 1 ∧
      w₁ ≠ w₂ ∧ oneSidedEncryptVec P mVec w₁ = oneSidedEncryptVec P mVec w₂ := by
  intro F B₁ B₂ P mVec w₁ w₂
  obtain ⟨_, _, hF_rank, hB₁_rank, _, _⟩ := oneSidedDecryptVec_counterexample_without_rank_B₂F
  have hB₂F : B₂ᴴ * F = Matrix.of ![![0, 0, 0], ![0, 2, 1], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₂, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₂_rank : (B₂ᴴ * F).rank = 1 := by
    refine rank_eq_one_of_eq_mul_finOne (Matrix.of ![![0], ![1], ![0]])
      (Matrix.of ![![0, 2, 1]]) ?_ (i₀ := 1) (j₀ := 1) ?_
    · rw [hB₂F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    · rw [hB₂F]
      norm_num
  have hw_ne : w₁ ≠ w₂ := by
    intro h
    have h1 := congrFun h 1
    norm_num [w₁, w₂] at h1
  have hw_mem : w₁ - w₂ ∈ LinearMap.range Fᴴ.mulVecLin := by
    refine ⟨![-2, 0], ?_⟩
    ext i
    fin_cases i <;> norm_num [F, w₁, w₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hker : (1 - leftSketchInverse B₂ F * F) *ᵥ (w₁ - w₂) = 0 :=
    (mem_ker_one_sub_mul_leftSketchInverse_iff (hB₂_rank.trans hF_rank.symm) _).mpr hw_mem
  have heq : oneSidedEncryptVec P mVec w₁ = oneSidedEncryptVec P mVec w₂ := by
    by_contra hne
    exact oneSidedEncryptVec_ne_iff.mp hne hker
  exact ⟨hF_rank, hB₁_rank, hB₂_rank, hw_ne, heq⟩

/-- Concrete rational counterexample showing that even in the rank-deficient regime with
`leftSketchInverse B₁ F * F ≠ 1` and `(leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1`,
the product `(leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F)` can equal `F`. -/
theorem pinv_leftSketchInverse_mul_sketch_eq_counterexample :
    let F : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let B₁ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![2, 0, 0]]
    let B₂ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 0, 0], ![0, 1, 0]]
    F.rank = 1 ∧ (B₁ᴴ * F).rank = 1 ∧ (B₂ᴴ * F).rank = 1 ∧
      leftSketchInverse B₁ F * F ≠ 1 ∧
      (leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1 ∧
      (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) = F := by
  intro F B₁ B₂
  obtain ⟨hF_rank, _, hB₂_rank, _, _⟩ := oneSidedEncryptVec_eq_counterexample_of_ne
  have hB₁F : B₁ᴴ * F = Matrix.of ![![0, 5, 5 / 2], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₁, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₁_rank : (B₁ᴴ * F).rank = 1 := by
    refine rank_eq_one_of_eq_mul_finOne (Matrix.of ![![5], ![0], ![0]])
      (Matrix.of ![![0, 1, 1 / 2]]) ?_ (i₀ := 0) (j₀ := 1) ?_
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_one]
    · rw [hB₁F]
      norm_num
  have hr3 : F.rank < Fintype.card (Fin 3) := by rw [hF_rank, Fintype.card_fin]; omega
  have hr2 : F.rank < Fintype.card (Fin 2) := by rw [hF_rank, Fintype.card_fin]; omega
  have hY₁F_ne : leftSketchInverse B₁ F * F ≠ 1 := leftSketchInverse_mul_ne_one_of_rank_lt hr3
  have hpinv_ne : (leftSketchInverse B₁ F).pinv * leftSketchInverse B₂ F ≠ 1 :=
    pinv_leftSketchInverse_mul_ne_one_of_rank_lt hr2
  have hB₁F_pinv : (B₁ᴴ * F).pinv = Matrix.of ![![0, 0, 0], ![4 / 25, 0, 0], ![2 / 25, 0, 0]] := by
    let G₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 0, 0], ![4 / 25, 0, 0], ![2 / 25, 0, 0]]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hB₁F]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hB₁F]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hB₁F]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> norm_num [G₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hY₁ :
      leftSketchInverse B₁ F = Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] := by
    rw [leftSketchInverse_def, hB₁F_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hFY₁_herm : (F * leftSketchInverse B₁ F).IsHermitian := by
    rw [hY₁]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_three]
  have hrec : (leftSketchInverse B₁ F).pinv * (leftSketchInverse B₂ F * F) = F :=
    (pinv_leftSketchInverse_mul_sketch_eq_iff (hB₁_rank.trans hF_rank.symm)
      (hB₂_rank.trans hF_rank.symm)).mpr hFY₁_herm
  exact ⟨hF_rank, hB₁_rank, hB₂_rank, hY₁F_ne, hpinv_ne, hrec⟩

end SectionNineExamples

end Papers.arxiv_2304_12451
