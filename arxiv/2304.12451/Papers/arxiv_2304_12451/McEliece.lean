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

public import Papers.arxiv_2304_12451.Cryptography
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The McEliece Cryptosystem and Hidden-Projector Connection

This module formalizes the McEliece public-key cryptosystem and its relationship to hidden
projectors from Section 9 (*Hiding secrets with hidden projectors*) of Michał P. Karpowicz's
preprint *The secret life of matrix factorizations: how matrix decompositions reveal and keep
secrets of linear equations and what we can do about it* (`arXiv:2304.12451`), working in Lean with
standard axioms:

1. **McEliece public-key scheme over arbitrary fields (including `ZMod 2`)**: public key
   `(S * G * P, t)` with invertible `S`, full-row-rank generator matrix `G`, and permutation matrix
   `P = σ.permMatrix K`; encryption `E(P, m, z) = m ᵥ* (S * G * P) + z` for error vectors `z` of
   Hamming weight at most `t`; decryption `D(S, G, P, c) = decode (c ᵥ* Pᵀ) ᵥ* S⁻¹` using a
   `t`-error-correcting bounded-distance decoder `decode` for `G`.
2. **Bounded-distance decoding from minimum distance**: proof that any linear code `G.generatedBy`
   with `LinearIndependent K G.row` and `2 * t < Set.hammingMinDist (G.generatedBy : Set (n → K))`
   admits a bounded-distance decoder `decode` correcting up to `t` errors, and unconditional
   decryption correctness `D(S, G, P, E(P, m, z)) = m` whenever `hammingNorm z ≤ t`.
3. **Systematic parity-check syndrome equation**: for a systematic generator matrix
   `G = Matrix.fromCols 1 G₀` and parity-check matrix `H = Matrix.fromCols (-G₀ᵀ) 1`, `G * Hᵀ = 0`
   and the unpermuted ciphertext satisfies `(c ᵥ* Pᵀ) ᵥ* Hᵀ = (z ᵥ* Pᵀ) ᵥ* Hᵀ`.
4. **Right-inverse / pseudoinverse bridge and `[7, 4, 3]` Hamming code witness**: over a
   star-ordered field `R`, if `G` has full row rank then `G * G.pinv = 1`,
   `(S * G * P) * (Pᵀ * G.pinv * S⁻¹) = 1`, `(S * G * P).pinv = Pᵀ * G.pinv * S⁻¹`, and
   `c ᵥ* (S * G * P).pinv = m + z ᵥ* (Pᵀ * G.pinv * S⁻¹)`; together with an explicit `[7, 4, 3]`
   binary Hamming code instantiation over `ZMod 2` with `t = 1` and explicit counterexamples over
   `ZMod 2` showing that full-row-rank binary generator matrices need not admit a Moore–Penrose
   pseudoinverse.

## Main declarations

* `Papers.«arxiv-2304.12451».mceliecePublicMatrix`
* `Papers.«arxiv-2304.12451».mcelieceEncrypt`
* `Papers.«arxiv-2304.12451».mcelieceDecrypt`
* `Papers.«arxiv-2304.12451».IsBoundedDistanceDecoder`
* `Papers.«arxiv-2304.12451».exists_isBoundedDistanceDecoder_of_lt_hammingMinDist`
* `Papers.«arxiv-2304.12451».mcelieceDecrypt_mcelieceEncrypt`
* `Papers.«arxiv-2304.12451».mceliece_systematic_syndrome_eq`
* `Papers.«arxiv-2304.12451».mceliece_rightInverse_eq_one`
* `Papers.«arxiv-2304.12451».mcelieceEncrypt_vecMul_rightInverse`
* `Papers.«arxiv-2304.12451».pinv_mceliecePublicMatrix`
* `Papers.«arxiv-2304.12451».mcelieceEncrypt_vecMul_pinv`
* `Papers.«arxiv-2304.12451».mceliece_hamming74_example`
* `Papers.«arxiv-2304.12451».mceliece_zmod2_no_pinv_counterexample`
* `Papers.«arxiv-2304.12451».mceliece_hamming74_no_pinv_counterexample`

## Source correspondence

* Section `\label{sec:Hiding secrets with hidden projectors}` (Section 9):
  - McEliece keys `\label{eq:McEliece:keys}` and encryption/decryption `\label{eq:McEliece:encdec}`:
    `Papers.«arxiv-2304.12451».mceliecePublicMatrix`,
    `Papers.«arxiv-2304.12451».mcelieceEncrypt`,
    `Papers.«arxiv-2304.12451».mcelieceDecrypt`,
    `Papers.«arxiv-2304.12451».IsBoundedDistanceDecoder`,
    `Papers.«arxiv-2304.12451».exists_isBoundedDistanceDecoder_of_lt_hammingMinDist`,
    `Papers.«arxiv-2304.12451».mcelieceDecrypt_mcelieceEncrypt`.
  - Systematic parity-check syndrome identity `c Pᵀ Hᵀ = z Pᵀ Hᵀ`:
    `Papers.«arxiv-2304.12451».mceliece_systematic_syndrome_eq`.
  - Right-inverse / pseudoinverse identities `(S G P)(S G P)⁺ = (S G P)(Pᵀ G⁺ S⁻¹) = I_k` and
    ciphertext decomposition `c (S G P)⁺ = m + z (Pᵀ G⁺ S⁻¹)` over star-ordered fields:
    `Papers.«arxiv-2304.12451».mceliece_rightInverse_eq_one`,
    `Papers.«arxiv-2304.12451».mcelieceEncrypt_vecMul_rightInverse`,
    `Papers.«arxiv-2304.12451».pinv_mceliecePublicMatrix`,
    `Papers.«arxiv-2304.12451».mcelieceEncrypt_vecMul_pinv`.
  - Concrete `[7, 4, 3]` binary Hamming code instantiation and `ZMod 2` Moore–Penrose
    non-existence counterexamples:
    `Papers.«arxiv-2304.12451».mceliece_hamming74_example`,
    `Papers.«arxiv-2304.12451».mceliece_zmod2_no_pinv_counterexample`,
    `Papers.«arxiv-2304.12451».mceliece_hamming74_no_pinv_counterexample`.

## Formalization notes

1. Section 9 applies the Moore–Penrose pseudoinverse formulas `G * G⁺ = I_k`,
   `(S * G * P) * (S * G * P)⁺ = (S * G * P) * (Pᵀ * G⁺ * S⁻¹) = I_k`, and
   `c * (S * G * P)⁺ = m + z * (Pᵀ * G⁺ * S⁻¹)` directly to a binary McEliece generator matrix `G`
   over `𝔽₂` (`ZMod 2`). While those identities hold universally over any star-ordered field
   (such as `ℝ` or `ℂ`, and even more broadly when `G⁺` exists and `S` is orthogonal or over
   ordered fields where `pinv_mceliecePublicMatrix` applies), Moore–Penrose inverses in the
   Penrose `{1,2,3,4}` sense need not exist over `ZMod 2`: both `G = !![1, 1]` and the systematic
   `[7, 4, 3]` Hamming generator `hamming74Generator` have full row rank over `ZMod 2` yet admit
   no `Matrix.IsMoorePenroseInverse` over `ZMod 2` (see
   `Papers.«arxiv-2304.12451».mceliece_zmod2_no_pinv_counterexample` and
   `Papers.«arxiv-2304.12451».mceliece_hamming74_no_pinv_counterexample`).
2. In `\label{eq:McEliece:encdec}`, the decryption map writes `H(c Pᵀ G) S⁻¹` (omitting the
   vertical bar before the parameter `G`), whereas the following line writes `H(c Pᵀ | G)`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12451

open scoped Matrix

/-! ### 1. McEliece keys, encryption, decryption, and bounded-distance decoding -/

section McElieceScheme

/-- Scrambled public generator matrix `S * G * P` in the McEliece cryptosystem. -/
def mceliecePublicMatrix {K k n : Type*} [Semiring K] [Fintype k] [Fintype n]
    (S : Matrix k k K) (G : Matrix k n K) (P : Matrix n n K) : Matrix k n K :=
  S * G * P

/-- Definitional unfolding of `mceliecePublicMatrix`. -/
theorem mceliecePublicMatrix_def {K k n : Type*} [Semiring K] [Fintype k] [Fintype n]
    (S : Matrix k k K) (G : Matrix k n K) (P : Matrix n n K) :
    mceliecePublicMatrix S G P = S * G * P := rfl

/-- McEliece encryption `E(P_pub, m, z) = m ᵥ* P_pub + z` of a row message `m : k → K` with error
vector `z : n → K`. -/
def mcelieceEncrypt {K k n : Type*} [Semiring K] [Fintype k]
    (Ppub : Matrix k n K) (m : k → K) (z : n → K) : n → K :=
  m ᵥ* Ppub + z

/-- Definitional unfolding of `mcelieceEncrypt`. -/
theorem mcelieceEncrypt_def {K k n : Type*} [Semiring K] [Fintype k]
    (Ppub : Matrix k n K) (m : k → K) (z : n → K) :
    mcelieceEncrypt Ppub m z = m ᵥ* Ppub + z := rfl

/-- McEliece decryption `D(S, P, decode, c) = decode (c ᵥ* Pᵀ) ᵥ* S⁻¹` using a decoding map
`decode : (n → K) → (k → K)` for the underlying linear code. -/
noncomputable def mcelieceDecrypt {K k n : Type*} [CommRing K] [Fintype k] [Fintype n]
    [DecidableEq k] (S : Matrix k k K) (P : Matrix n n K) (decode : (n → K) → (k → K))
    (c : n → K) : k → K :=
  decode (c ᵥ* Pᵀ) ᵥ* S⁻¹

/-- Definitional unfolding of `mcelieceDecrypt`. -/
theorem mcelieceDecrypt_def {K k n : Type*} [CommRing K] [Fintype k] [Fintype n] [DecidableEq k]
    (S : Matrix k k K) (P : Matrix n n K) (decode : (n → K) → (k → K)) (c : n → K) :
    mcelieceDecrypt S P decode c = decode (c ᵥ* Pᵀ) ᵥ* S⁻¹ := rfl

/-- Predicate stating that `decode : (n → K) → (k → K)` corrects any error vector `z` of Hamming
weight at most `t` added to any codeword `u ᵥ* G`. -/
def IsBoundedDistanceDecoder {K k n : Type*} [Semiring K] [Fintype k] [Fintype n] [DecidableEq K]
    (G : Matrix k n K) (t : ℕ) (decode : (n → K) → (k → K)) : Prop :=
  ∀ (u : k → K) (z : n → K), hammingNorm z ≤ t → decode (u ᵥ* G + z) = u

/-- Definitional unfolding of `IsBoundedDistanceDecoder`. -/
theorem isBoundedDistanceDecoder_def {K k n : Type*} [Semiring K] [Fintype k] [Fintype n]
    [DecidableEq K] (G : Matrix k n K) (t : ℕ) (decode : (n → K) → (k → K)) :
    IsBoundedDistanceDecoder G t decode ↔
      ∀ (u : k → K) (z : n → K), hammingNorm z ≤ t → decode (u ᵥ* G + z) = u :=
  Iff.rfl

/-- Auxiliary lemma: `z ᵥ* (σ.permMatrix K)ᵀ` has coordinates `z (σ j)` (exact permutation of
entries). -/
private lemma vecMul_permMatrix_transpose {K n : Type*} [Semiring K] [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (z : n → K) :
    z ᵥ* (σ.permMatrix K)ᵀ = fun j ↦ z (σ j) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hmem
    exact absurd (Finset.mem_univ (σ j)) hmem

/-- Auxiliary lemma: permuting coordinates by `σ` preserves Hamming weight. -/
private lemma hammingNorm_comp_equiv {K n : Type*} [Zero K] [Fintype n] [DecidableEq K]
    (σ : Equiv.Perm n) (z : n → K) :
    hammingNorm (fun j ↦ z (σ j)) = hammingNorm z := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩)
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using hi

/-- Right-multiplying a vector by the transpose of a permutation matrix `σ.permMatrix K` preserves
Hamming weight. -/
private lemma hammingNorm_vecMul_permMatrix_transpose {K n : Type*} [CommRing K] [Fintype n]
    [DecidableEq n] [DecidableEq K] (σ : Equiv.Perm n) (z : n → K) :
    hammingNorm (z ᵥ* (σ.permMatrix K)ᵀ) = hammingNorm z := by
  rw [vecMul_permMatrix_transpose, hammingNorm_comp_equiv]

/-- Every linear code generated by a full-row-rank matrix `G : Matrix k n K` with
`2 * t < Set.hammingMinDist (G.generatedBy : Set (n → K))` admits a bounded-distance decoder
correcting up to `t` errors. -/
theorem exists_isBoundedDistanceDecoder_of_lt_hammingMinDist {K k n : Type*} [Field K]
    [Fintype k] [Fintype n] [DecidableEq K] {G : Matrix k n K}
    (hG : LinearIndependent K G.row) {t : ℕ}
    (ht : 2 * t < Set.hammingMinDist (G.generatedBy : Set (n → K))) :
    ∃ decode : (n → K) → (k → K), IsBoundedDistanceDecoder G t decode := by
  classical
  let decode : (n → K) → (k → K) := fun w ↦
    if h : ∃ u : k → K, hammingDist w (u ᵥ* G) ≤ t then h.choose else 0
  refine ⟨decode, fun u z hz ↦ ?_⟩
  have hex : ∃ u' : k → K, hammingDist (u ᵥ* G + z) (u' ᵥ* G) ≤ t := by
    refine ⟨u, ?_⟩
    simpa only [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_cancel_left] using hz
  simp only [decode, hex, ↓reduceDIte]
  have hdist_choose : hammingDist (u ᵥ* G + z) (hex.choose ᵥ* G) ≤ t := hex.choose_spec
  have hdist_u : hammingDist (u ᵥ* G + z) (u ᵥ* G) ≤ t := by
    simpa only [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_cancel_left] using hz
  have htri : hammingDist (hex.choose ᵥ* G) (u ᵥ* G) ≤ 2 * t := by
    calc hammingDist (hex.choose ᵥ* G) (u ᵥ* G)
        ≤ hammingDist (hex.choose ᵥ* G) (u ᵥ* G + z) + hammingDist (u ᵥ* G + z) (u ᵥ* G) :=
            hammingDist_triangle _ _ _
      _ = hammingDist (u ᵥ* G + z) (hex.choose ᵥ* G) + hammingDist (u ᵥ* G + z) (u ᵥ* G) := by
            rw [hammingDist_comm]
      _ ≤ t + t := Nat.add_le_add hdist_choose hdist_u
      _ = 2 * t := (two_mul t).symm
  have hcode_eq : hex.choose ᵥ* G = u ᵥ* G := by
    by_contra hne
    have hmin := Set.hammingMinDist_le
      (Matrix.mem_generatedBy_iff.mpr ⟨hex.choose, rfl⟩)
      (Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩) hne
    omega
  exact (Matrix.vecMul_injective_iff.mpr hG) hcode_eq

/-- **McEliece decryption correctness.** For invertible `S : Matrix k k K`, permutation matrix
`P = σ.permMatrix K`, and any `t`-error-correcting decoder `decode` for `G`, encrypting a message
`m` with error vector `z` of Hamming weight `hammingNorm z ≤ t` decrypts back to `m`. -/
theorem mcelieceDecrypt_mcelieceEncrypt {K k n : Type*} [Field K] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] [DecidableEq K]
    {S : Matrix k k K} (hS : IsUnit S) (G : Matrix k n K) (σ : Equiv.Perm n) {t : ℕ}
    {decode : (n → K) → (k → K)} (hdec : IsBoundedDistanceDecoder G t decode)
    (m : k → K) {z : n → K} (hz : hammingNorm z ≤ t) :
    mcelieceDecrypt S (σ.permMatrix K) decode
      (mcelieceEncrypt (mceliecePublicMatrix S G (σ.permMatrix K)) m z) = m := by
  let P : Matrix n n K := σ.permMatrix K
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hcP : (mcelieceEncrypt (mceliecePublicMatrix S G P) m z) ᵥ* Pᵀ =
      (m ᵥ* S) ᵥ* G + z ᵥ* Pᵀ := by
    rw [mcelieceEncrypt_def, mceliecePublicMatrix_def, Matrix.add_vecMul,
      Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc, hPPt, Matrix.mul_one,
      ← Matrix.vecMul_vecMul]
  have hzP : hammingNorm (z ᵥ* Pᵀ) ≤ t := by
    rw [vecMul_permMatrix_transpose σ z, hammingNorm_comp_equiv]
    exact hz
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [mcelieceDecrypt_def, hcP, hdec (m ᵥ* S) (z ᵥ* Pᵀ) hzP, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv S hS_det, Matrix.vecMul_one]

end McElieceScheme

/-! ### 2. Systematic parity-check syndrome equation and right-inverse bridge -/

section SyndromeAndRightInverse

/-- **Systematic parity-check syndrome identity.** For a systematic generator matrix
`G = Matrix.fromCols 1 G₀` and parity-check matrix `H = Matrix.fromCols (-G₀ᵀ) 1`, we have
`G * Hᵀ = 0`, and the syndrome of the unpermuted McEliece ciphertext `c ᵥ* Pᵀ` equals the syndrome
of the unpermuted error vector `z ᵥ* Pᵀ`. -/
theorem mceliece_systematic_syndrome_eq {K k r : Type*} [Field K] [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] (S : Matrix k k K) (G₀ : Matrix k r K)
    (σ : Equiv.Perm (k ⊕ r)) (m : k → K) (z : k ⊕ r → K) :
    let G : Matrix k (k ⊕ r) K := Matrix.fromCols (1 : Matrix k k K) G₀
    let H : Matrix r (k ⊕ r) K := Matrix.fromCols (-G₀ᵀ) (1 : Matrix r r K)
    let P : Matrix (k ⊕ r) (k ⊕ r) K := σ.permMatrix K
    let c := mcelieceEncrypt (mceliecePublicMatrix S G P) m z
    G * Hᵀ = 0 ∧ (c ᵥ* Pᵀ) ᵥ* Hᵀ = (z ᵥ* Pᵀ) ᵥ* Hᵀ := by
  intro G H P c
  have hHG : H * Gᵀ = 0 := by
    rw [← Matrix.generatedBy_le_checkedBy_iff,
      Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one]
  have hGH : G * Hᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hHG
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hcP : c ᵥ* Pᵀ = (m ᵥ* S) ᵥ* G + z ᵥ* Pᵀ := by
    dsimp only [c]
    rw [mcelieceEncrypt_def, mceliecePublicMatrix_def, Matrix.add_vecMul,
      Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc, hPPt, Matrix.mul_one,
      ← Matrix.vecMul_vecMul]
  refine ⟨hGH, ?_⟩
  rw [hcP, Matrix.add_vecMul, Matrix.vecMul_vecMul (m ᵥ* S), hGH,
    Matrix.vecMul_zero, zero_add]

/-- **Right-inverse identity for McEliece public matrices.** Over a star-ordered field `R`, if
`G : Matrix k n R` has full row rank (`G.rank = Fintype.card k`), `S : Matrix k k R` is invertible,
and `P = σ.permMatrix R`, then `G * G.pinv = 1` and `(S * G * P) * (Pᵀ * G.pinv * S⁻¹) = 1`. -/
theorem mceliece_rightInverse_eq_one {R k n : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
    {S : Matrix k k R} (hS : IsUnit S) {G : Matrix k n R} (hG : G.rank = Fintype.card k)
    (σ : Equiv.Perm n) :
    let P : Matrix n n R := σ.permMatrix R
    G * G.pinv = 1 ∧ (S * G * P) * (Pᵀ * G.pinv * S⁻¹) = 1 := by
  intro P
  have hG_inj : Function.Injective G.vecMul := by
    have hGt_inj : Function.Injective Gᵀ.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective Gᵀ).mp
        (by simpa only [Matrix.rank_transpose] using hG)
    intro u v huv
    apply hGt_inj
    simpa only [Matrix.mulVec_transpose] using huv
  have hGGpinv : G * G.pinv = 1 := by
    rw [Matrix.pinv_eq_of_vecMul_injective hG_inj, ← Matrix.mul_assoc]
    have hdet : IsUnit (G * Gᴴ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective G).mpr hG_inj)
    exact Matrix.mul_nonsing_inv _ hdet
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  refine ⟨hGGpinv, ?_⟩
  calc (S * G * P) * (Pᵀ * G.pinv * S⁻¹)
      = S * G * (P * Pᵀ) * G.pinv * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S * (G * G.pinv) * S⁻¹ := by rw [hPPt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = S * S⁻¹ := by rw [hGGpinv, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv S hS_det

/-- Multiplying a McEliece ciphertext `c = m ᵥ* (S * G * P) + z` on the right by
`Pᵀ * G.pinv * S⁻¹` yields `m + z ᵥ* (Pᵀ * G.pinv * S⁻¹)`. -/
theorem mcelieceEncrypt_vecMul_rightInverse {R k n : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
    {S : Matrix k k R} (hS : IsUnit S) {G : Matrix k n R} (hG : G.rank = Fintype.card k)
    (σ : Equiv.Perm n) (m : k → R) (z : n → R) :
    let P : Matrix n n R := σ.permMatrix R
    mcelieceEncrypt (mceliecePublicMatrix S G P) m z ᵥ* (Pᵀ * G.pinv * S⁻¹) =
      m + z ᵥ* (Pᵀ * G.pinv * S⁻¹) := by
  intro P
  have hright := (mceliece_rightInverse_eq_one hS hG σ).2
  rw [mcelieceEncrypt_def, mceliecePublicMatrix_def, Matrix.add_vecMul, Matrix.vecMul_vecMul,
    hright, Matrix.vecMul_one]

/-- **Pseudoinverse formula for McEliece public matrices.** Over a star-ordered field `R`, if
`G : Matrix k n R` has full row rank (`G.rank = Fintype.card k`), `S : Matrix k k R` is invertible,
and `P = σ.permMatrix R`, then `(S * G * P).pinv = Pᵀ * G.pinv * S⁻¹` and
`(S * G * P) * (S * G * P).pinv = 1`. -/
theorem pinv_mceliecePublicMatrix {R k n : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
    {S : Matrix k k R} (hS : IsUnit S) {G : Matrix k n R} (hG : G.rank = Fintype.card k)
    (σ : Equiv.Perm n) :
    let P : Matrix n n R := σ.permMatrix R
    (S * G * P).pinv = Pᵀ * G.pinv * S⁻¹ ∧ (S * G * P) * (S * G * P).pinv = 1 := by
  intro P
  have hright := (mceliece_rightInverse_eq_one hS hG σ).2
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hP_conj : Pᴴ = Pᵀ := by
    ext i j
    by_cases h : σ j = i <;>
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]
  have hPt_conj : (Pᵀ)ᴴ = P := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun hP_conj j) i
  have hMP_G := Matrix.isMoorePenroseInverse_pinv G
  have hGG_herm : (G.pinv * G)ᴴ = G.pinv * G := hMP_G.isMinNormInverse.2.eq
  have hX_pinv : (S * G * P).pinv = Pᵀ * G.pinv * S⁻¹ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hright, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hright, Matrix.mul_one]
    · rw [hright]
      exact Matrix.isHermitian_one
    · refine Matrix.IsHermitian.ext fun i j ↦ ?_
      have hXM : (Pᵀ * G.pinv * S⁻¹) * (S * G * P) = Pᵀ * (G.pinv * G) * P := by
        calc (Pᵀ * G.pinv * S⁻¹) * (S * G * P)
            = Pᵀ * (G.pinv * (S⁻¹ * S) * G) * P := by simp only [Matrix.mul_assoc]
          _ = Pᵀ * (G.pinv * G) * P := by rw [hSS, Matrix.mul_one]
      have hXM_herm : ((Pᵀ * G.pinv * S⁻¹) * (S * G * P))ᴴ =
          (Pᵀ * G.pinv * S⁻¹) * (S * G * P) := by
        rw [hXM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_conj, hGG_herm, hPt_conj]
        simp only [Matrix.mul_assoc]
      exact congrFun (congrFun hXM_herm i) j
  refine ⟨hX_pinv, ?_⟩
  rw [hX_pinv]
  exact hright

/-- Multiplying a McEliece ciphertext `c = m ᵥ* (S * G * P) + z` on the right by
`(S * G * P).pinv` yields `m + z ᵥ* (Pᵀ * G.pinv * S⁻¹)`. -/
theorem mcelieceEncrypt_vecMul_pinv {R k n : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
    {S : Matrix k k R} (hS : IsUnit S) {G : Matrix k n R} (hG : G.rank = Fintype.card k)
    (σ : Equiv.Perm n) (m : k → R) (z : n → R) :
    let P : Matrix n n R := σ.permMatrix R
    mcelieceEncrypt (mceliecePublicMatrix S G P) m z ᵥ* (S * G * P).pinv =
      m + z ᵥ* (Pᵀ * G.pinv * S⁻¹) := by
  intro P
  rw [(pinv_mceliecePublicMatrix hS hG σ).1]
  exact mcelieceEncrypt_vecMul_rightInverse hS hG σ m z

end SyndromeAndRightInverse

/-! ### 3. Concrete `[7, 4, 3]` binary Hamming code McEliece witness -/

section Hamming74Example

/-- Systematic parity part of the standard `[7, 4, 3]` binary Hamming code over `ZMod 2`. -/
def hamming74Parity : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- Systematic `[7, 4, 3]` binary Hamming generator matrix `G = [I₄ | G₀]`. -/
def hamming74Generator : Matrix (Fin 4) (Fin 4 ⊕ Fin 3) (ZMod 2) :=
  Matrix.fromCols 1 hamming74Parity

/-- Systematic `[7, 4, 3]` binary Hamming parity-check matrix `H = [-G₀ᵀ | I₃]`. -/
def hamming74ParityCheck : Matrix (Fin 3) (Fin 4 ⊕ Fin 3) (ZMod 2) :=
  Matrix.fromCols (-hamming74Parityᵀ) 1

/-- Single-error syndrome decoder for the `[7, 4, 3]` binary Hamming code. -/
noncomputable def hamming74Decode (y : Fin 4 ⊕ Fin 3 → ZMod 2) : Fin 4 → ZMod 2 :=
  let s := hamming74ParityCheck *ᵥ y
  if h : ∃ j : Fin 4 ⊕ Fin 3, hamming74ParityCheck.col j = s then
    fun i ↦ (y + (Pi.single (Classical.choose h) (1 : ZMod 2) : Fin 4 ⊕ Fin 3 → ZMod 2))
      (Sum.inl i)
  else fun i ↦ y (Sum.inl i)

/-- **Concrete `[7, 4, 3]` binary Hamming code McEliece witness.** Instantiates the McEliece
scheme over `ZMod 2` (`k = 4`, `n = 7`, `t = 1`) with an invertible non-identity scrambler `S`, a
coordinate permutation `σ` mixing information and parity positions, and explicit syndrome decoding:
1. `S` is invertible and `hamming74Generator` has linearly independent rows.
2. The generated code has minimum distance `3`, so `hamming74Decode` corrects every single-bit
   error (`hammingNorm z ≤ 1`).
3. Decryption recovers every message `m` under any error `z` with `hammingNorm z ≤ 1`, and the
   systematic parity-check syndrome identity `(c ᵥ* Pᵀ) ᵥ* Hᵀ = (z ᵥ* Pᵀ) ᵥ* Hᵀ` holds for all `z`.
-/
theorem mceliece_hamming74_example :
    let S : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 0]]
    let σ : Equiv.Perm (Fin 4 ⊕ Fin 3) := Equiv.swap (Sum.inl 0) (Sum.inr 2)
    let P : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) (ZMod 2) := σ.permMatrix (ZMod 2)
    let Ppub := mceliecePublicMatrix S hamming74Generator P
    IsUnit S ∧ LinearIndependent (ZMod 2) hamming74Generator.row ∧
      Set.hammingMinDist (hamming74Generator.generatedBy : Set (Fin 4 ⊕ Fin 3 → ZMod 2)) = 3 ∧
      IsBoundedDistanceDecoder hamming74Generator 1 hamming74Decode ∧
      (∀ (m : Fin 4 → ZMod 2) (z : Fin 4 ⊕ Fin 3 → ZMod 2),
        hammingNorm z ≤ 1 → mcelieceDecrypt S P hamming74Decode (mcelieceEncrypt Ppub m z) = m) ∧
      (∀ (m : Fin 4 → ZMod 2) (z : Fin 4 ⊕ Fin 3 → ZMod 2),
        (mcelieceEncrypt Ppub m z ᵥ* Pᵀ) ᵥ* hamming74ParityCheckᵀ =
          (z ᵥ* Pᵀ) ᵥ* hamming74ParityCheckᵀ) := by
  intro S σ P Ppub
  let Sinv : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    Matrix.of ![![0, 0, 0, 1], ![1, 0, 0, 1], ![1, 1, 0, 1], ![1, 1, 1, 1]]
  have hSS : S * Sinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hSS' : Sinv * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hS_unit : IsUnit S := ⟨⟨S, Sinv, hSS, hSS'⟩, rfl⟩
  have hG_inl (u : Fin 4 → ZMod 2) (i : Fin 4) :
      (u ᵥ* hamming74Generator) (Sum.inl i) = u i := by
    simp [hamming74Generator, Matrix.vecMul, dotProduct, Matrix.one_apply]
  have hG_li : LinearIndependent (ZMod 2) hamming74Generator.row := by
    rw [← Matrix.vecMul_injective_iff]
    intro u v huv
    ext i
    have hi := congrFun huv (Sum.inl i)
    simpa only [hG_inl] using hi
  have hwt_min : ∀ u : Fin 4 → ZMod 2, u ≠ 0 → 3 ≤ hammingNorm (u ᵥ* hamming74Generator) := by
    decide
  have hG_ne_bot : hamming74Generator.generatedBy ≠ ⊥ := by
    intro hbot
    have h0 : hamming74Generator.row 0 ∈ (⊥ : Submodule (ZMod 2) (Fin 4 ⊕ Fin 3 → ZMod 2)) :=
      hbot ▸ hamming74Generator.row_mem_generatedBy 0
    have hval := congrFun (Submodule.mem_bot (ZMod 2) |>.mp h0) (Sum.inl 0)
    simp [hamming74Generator] at hval
  have hG_add_ne_bot : hamming74Generator.generatedBy.toAddSubgroup ≠ ⊥ := by
    intro h
    apply hG_ne_bot
    ext x
    simpa only [Submodule.mem_toAddSubgroup, Submodule.mem_bot, AddSubgroup.mem_bot] using
      AddSubgroup.ext_iff.mp h x
  have hminDist_ge :
      3 ≤ Set.hammingMinDist (hamming74Generator.generatedBy : Set (Fin 4 ⊕ Fin 3 → ZMod 2)) := by
    change 3 ≤ Set.hammingMinDist
      ((hamming74Generator.generatedBy.toAddSubgroup : AddSubgroup _) :
        Set (Fin 4 ⊕ Fin 3 → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hG_add_ne_bot]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, Matrix.mem_generatedBy_iff] at hx
    obtain ⟨u, rfl⟩ := hx
    have hu : u ≠ 0 := by
      intro hu0
      apply hx0
      rw [hu0, Matrix.zero_vecMul]
    exact hwt_min u hu
  have hminDist_le :
      Set.hammingMinDist (hamming74Generator.generatedBy : Set (Fin 4 ⊕ Fin 3 → ZMod 2)) ≤ 3 := by
    have hrow0 : hamming74Generator.row 0 ≠ 0 := by
      intro h0
      have hval := congrFun h0 (Sum.inl 0)
      simp [hamming74Generator] at hval
    have hnorm0 : hammingNorm (hamming74Generator.row 0) = 3 := by decide
    simpa only [hnorm0] using Set.hammingMinDist_le_hammingNorm (zero_mem _)
      (hamming74Generator.row_mem_generatedBy 0) hrow0
  have hminDist :
      Set.hammingMinDist (hamming74Generator.generatedBy : Set (Fin 4 ⊕ Fin 3 → ZMod 2)) = 3 :=
    le_antisymm hminDist_le hminDist_ge
  have hHG : hamming74ParityCheck * hamming74Generatorᵀ = 0 := by
    rw [← Matrix.generatedBy_le_checkedBy_iff]
    exact (Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one
      hamming74Parity).le
  have hH_col_ne0 : ∀ j : Fin 4 ⊕ Fin 3, hamming74ParityCheck.col j ≠ 0 := by decide
  have hH_col_inj : Function.Injective hamming74ParityCheck.col := by decide
  have hdec : IsBoundedDistanceDecoder hamming74Generator 1 hamming74Decode := by
    intro u z hz
    have hHuG : hamming74ParityCheck *ᵥ (u ᵥ* hamming74Generator) = 0 := by
      have hmem : u ᵥ* hamming74Generator ∈ hamming74ParityCheck.checkedBy :=
        Matrix.generatedBy_le_checkedBy_iff.mpr hHG (Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩)
      exact Matrix.mem_checkedBy_iff.mp hmem
    have hs : hamming74ParityCheck *ᵥ (u ᵥ* hamming74Generator + z) =
        hamming74ParityCheck *ᵥ z := by
      rw [Matrix.mulVec_add, hHuG, zero_add]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with hz0 | hz1
    · have hzeq : z = 0 := hammingNorm_eq_zero.mp hz0
      have hnone : ¬ ∃ j : Fin 4 ⊕ Fin 3,
          hamming74ParityCheck.col j = hamming74ParityCheck *ᵥ (u ᵥ* hamming74Generator + z) := by
        rw [hs, hzeq, Matrix.mulVec_zero]
        rintro ⟨j, hj⟩
        exact hH_col_ne0 j hj
      dsimp only [hamming74Decode]
      split_ifs with h
      · exact absurd h hnone
      · ext i
        rw [hzeq, add_zero, hG_inl]
    · have hcard : (Finset.univ.filter (fun j : Fin 4 ⊕ Fin 3 ↦ z j ≠ 0)).card = 1 := hz1
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
      have hz_eq : z = (Pi.single j₀ (1 : ZMod 2) : Fin 4 ⊕ Fin 3 → ZMod 2) := by
        ext j
        by_cases hj : j = j₀
        · subst hj
          have hmem : j ∈ ({j} : Finset (Fin 4 ⊕ Fin 3)) := Finset.mem_singleton_self j
          rw [← hj₀, Finset.mem_filter] at hmem
          have hne : z j ≠ 0 := hmem.2
          have hval : z j = 1 := by
            generalize z j = b at hne
            fin_cases b
            · exact absurd rfl hne
            · rfl
          simp [hval]
        · have hnot : j ∉ ({j₀} : Finset (Fin 4 ⊕ Fin 3)) := Finset.mem_singleton.not.mpr hj
          rw [← hj₀, Finset.mem_filter] at hnot
          have hz0 : z j = 0 := by
            by_contra hne
            exact hnot ⟨Finset.mem_univ j, hne⟩
          simp [hj, hz0]
      have hsj : hamming74ParityCheck *ᵥ (u ᵥ* hamming74Generator + z) =
          hamming74ParityCheck.col j₀ := by
        rw [hs, hz_eq, Matrix.mulVec_single_one]
      have hex : ∃ j : Fin 4 ⊕ Fin 3,
          hamming74ParityCheck.col j = hamming74ParityCheck *ᵥ (u ᵥ* hamming74Generator + z) :=
        ⟨j₀, hsj.symm⟩
      dsimp only [hamming74Decode]
      split_ifs with h
      · have hchoose : Classical.choose h = j₀ :=
          hH_col_inj ((Classical.choose_spec h).trans hsj)
        rw [hchoose, hz_eq]
        ext i
        have hadd : (u ᵥ* hamming74Generator +
            (Pi.single j₀ (1 : ZMod 2) : Fin 4 ⊕ Fin 3 → ZMod 2) +
            (Pi.single j₀ (1 : ZMod 2) : Fin 4 ⊕ Fin 3 → ZMod 2)) (Sum.inl i) =
            (u ᵥ* hamming74Generator) (Sum.inl i) := by
          rw [add_assoc, Pi.add_apply, Pi.add_apply]
          have hzero : ∀ a : ZMod 2, a + a = 0 := by decide
          rw [hzero, add_zero]
        rw [hadd, hG_inl]
      · exact absurd hex h
  refine ⟨hS_unit, hG_li, hminDist, hdec, ?_, ?_⟩
  · intro m z hz
    exact mcelieceDecrypt_mcelieceEncrypt hS_unit hamming74Generator σ hdec m hz
  · intro m z
    exact (mceliece_systematic_syndrome_eq S hamming74Parity σ m z).2

/-- Concrete counterexample showing that over `ZMod 2` (binary `𝔽₂`, Section 9), a full-row-rank
generator matrix `G = !![1, 1] : Matrix (Fin 1) (Fin 2) (ZMod 2)` (`G.rank = 1`) need not admit a
Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem mceliece_zmod2_no_pinv_counterexample :
    let _ := starRingOfComm (R := ZMod 2)
    let G : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1]]
    G.rank = 1 ∧
      ¬ ∃ X : Matrix (Fin 2) (Fin 1) (ZMod 2), Matrix.IsMoorePenroseInverse G X := by
  intro _ G
  refine ⟨?_, ?_⟩
  · refine le_antisymm (G.rank_le_card_height.trans_eq (Fintype.card_fin 1)) ?_
    refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    change Module.finrank (ZMod 2) (LinearMap.range G.mulVecLin) = 0 at h0
    have hbot : LinearMap.range G.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hcol : G.mulVecLin (Pi.single 0 1) = 0 := by
      rw [← Submodule.mem_bot (ZMod 2), ← hbot]
      exact LinearMap.mem_range_self _ _
    have hv := congrFun hcol 0
    simp [G] at hv
  · rintro ⟨X, h1, _, _, h4⟩
    have h01 : X 1 0 = X 0 0 := by
      have h01' := h4.apply 0 1
      change (X * G) 1 0 = (X * G) 0 0 at h01'
      simpa [G, Matrix.mul_apply, Fin.sum_univ_two] using h01'
    have hh : X 0 0 + X 1 0 = 1 := by
      simpa [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using
        congrArg (fun M : Matrix (Fin 1) (Fin 2) (ZMod 2) ↦ M 0 0) h1
    rw [h01] at hh
    have hz : X 0 0 + X 0 0 = 0 := by
      generalize X 0 0 = b
      fin_cases b <;> rfl
    rw [hz] at hh
    exact zero_ne_one hh

/-- The systematic `[7, 4, 3]` binary Hamming generator matrix `hamming74Generator` has full row
rank (`rank = 4`) over `ZMod 2` yet admits no Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem mceliece_hamming74_no_pinv_counterexample :
    let _ := starRingOfComm (R := ZMod 2)
    hamming74Generator.rank = 4 ∧
      ¬ ∃ X : Matrix (Fin 4 ⊕ Fin 3) (Fin 4) (ZMod 2),
        Matrix.IsMoorePenroseInverse hamming74Generator X := by
  intro _
  refine ⟨?_, ?_⟩
  · have hli : LinearIndependent (ZMod 2) hamming74Generator.row := by
      rw [← Matrix.vecMul_injective_iff]
      intro u v huv
      ext i
      have hi := congrFun huv (Sum.inl i)
      simpa [hamming74Generator, Matrix.vecMul, dotProduct, Matrix.one_apply] using hi
    simpa [Fintype.card_fin] using (Matrix.rank_eq_card_iff_vecMul_injective hamming74Generator).mpr
      (Matrix.vecMul_injective_iff.mpr hli)
  · rintro ⟨X, h1, _, _, h4⟩
    have hG_eq : hamming74Generator = hamming74Generator * hamming74Generatorᵀ * Xᵀ := by
      calc hamming74Generator
          = hamming74Generator * X * hamming74Generator := h1.symm
        _ = hamming74Generator * (X * hamming74Generator) :=
              Matrix.mul_assoc hamming74Generator X hamming74Generator
        _ = hamming74Generator * (X * hamming74Generator)ᴴ := by rw [h4.eq]
        _ = hamming74Generator * (X * hamming74Generator)ᵀ := rfl
        _ = hamming74Generator * (hamming74Generatorᵀ * Xᵀ) := by rw [Matrix.transpose_mul]
        _ = hamming74Generator * hamming74Generatorᵀ * Xᵀ :=
              (Matrix.mul_assoc hamming74Generator hamming74Generatorᵀ Xᵀ).symm
    have hGGt3 : ∀ k : Fin 4, (hamming74Generator * hamming74Generatorᵀ) 3 k = 0 := by
      intro k
      fin_cases k <;> decide
    have h3 := congrArg
      (fun M : Matrix (Fin 4) (Fin 4 ⊕ Fin 3) (ZMod 2) ↦ M 3 (Sum.inl 3)) hG_eq
    have hzero : (hamming74Generator * hamming74Generatorᵀ * Xᵀ) 3 (Sum.inl 3) = 0 := by
      rw [Matrix.mul_apply]
      simp [hGGt3]
    have hone : hamming74Generator 3 (Sum.inl 3) = 1 := by decide
    rw [hone, hzero] at h3
    exact one_ne_zero h3

end Hamming74Example

end Papers.arxiv_2304_12451
