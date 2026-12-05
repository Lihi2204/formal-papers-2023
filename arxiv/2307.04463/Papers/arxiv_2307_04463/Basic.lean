module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the distance from a
   matrix to nilpotents", arXiv:2307.04463, https://arxiv.org/abs/2307.04463, DOI:
   https://doi.org/10.1016/j.laa.2023.09.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NestAlgebra.FiniteChain
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.RingTheory.Nilpotent.UpperTriangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Basic Definitions, Properties of $\nu$, and Matrix Power--Arveson Formula

This module establishes the foundational definitions and Section 1--2 matrix infrastructure for
the distance from a matrix or Hilbert-space operator to nilpotents inside
`namespace Papers.arxiv_2307_04463`:

- `nilpotentDist`: the $\ell^2$-operator-norm distance
  $\nu(A) = \inf_{N \in \mathcal{N}_n} \|A - N\|$ from a square matrix $A$ to nilpotent matrices,
  together with metric, scaling, unitary-invariance, and spectral-radius bounds.
- `rankProjSet`: the set $\mathcal{P}_{n, m}$ of orthogonal projections of rank $m$ in
  $M_n(\mathbb{C})$.
- `IsProjChain`: the set $\Pi_n$ of strictly increasing rank-complete chains of
  $n \times n$ complex orthogonal projections $0 = P_0 \le P_1 \le \dots \le P_n = I_n$ with
  $\mathrm{rank}(P_k) = k$, together with the finite-dimensional equivalence
  $N \in \mathcal{N}_n \iff N^n = 0 \iff \exists (P_k) \in \Pi_n,
  \forall k, P_{k-1}^\perp N P_k = 0$
  and Power's version of Arveson's distance formula on $M_n(\mathbb{C})$.
- `l2_opNorm_mul_eq_cfcSqrt`: Lemma `\label{l0}`, $\|X Y\| = \|(X^* X)^{1/2} (Y Y^*)^{1/2}\|$.
- `IsPosSubChain`, `IsOpPosSubChain`, `projSupportedSet`: the positive semidefinite subchains
  $\Pi(A)$ and $\Phi_n(A)$, and the operator class $\mathcal{X}(H)$ used in the main lower-bound
  theorems.

## Main declarations

* `nilpotentDist`, `nilpotentDist_nonneg`, `nilpotentDist_le_norm_sub`,
  `nilpotentDist_le_norm`, `abs_nilpotentDist_sub_le`, `nilpotentDist_smul`,
  `l2_opNorm_unitary_mul_mul_conjTranspose`, `nilpotentDist_conj_unitary`,
  `nilpotentDist_reindex`, `spectralRadius_ne_top`, `nilpotentDist_le_spectralRadius`,
  `ennreal_nilpotentDist_le_spectralRadius`.
* `isStarProjection_norm_le_one`, `isStarProjection_norm_eq_one_of_ne_zero`,
  `isStarProjection_sub_of_le`, `isStarProjection_mul_eq_left_of_le`,
  `isStarProjection_mul_eq_right_of_le`, `isStarProjection_rank_sub_of_le`,
  `isStarProjection_eq_zero_of_rank_eq_zero`, `isStarProjection_eq_one_of_rank_eq_card`,
  `posSemidef_exists_vecMulVec_of_rank_le_one`, `rankProjSet`, `mem_rankProjSet_iff`,
  `nonempty_rankProjSet`, `mem_rankProjSet_conj_unitary`.
* `IsProjChain`, `isProjChain_iff`, `exists_isProjChain`,
  `IsProjChain.toFiniteProjChain`, `IsProjChain.sub_mem_rankProjSet_one`,
  `isNilpotent_iff_pow_eq_zero`, `nilpotentDist_eq_powNilpotentDist`,
  `isNilpotent_iff_exists_isProjChain_corner_eq_zero`, `nilpotentDist_eq_sInf_isProjChain`.
* `l2_opNorm_mul_eq_cfcSqrt`.
* `IsPosSubChain`, `isPosSubChain_iff`, `IsOpPosSubChain`, `isOpPosSubChain_iff`,
  `projSupportedSet`, `mem_projSupportedSet_iff`.

## Source correspondence

Corresponds to `main.tex`:
* Lines 52--63: `nilpotentDist`, `abs_nilpotentDist_sub_le`, `nilpotentDist_smul`,
  `nilpotentDist_conj_unitary`, `ennreal_nilpotentDist_le_spectralRadius`,
  `nilpotentDist_le_spectralRadius`.
* Lines 68, 86--92: `rankProjSet`, `IsProjChain`, `isNilpotent_iff_pow_eq_zero`,
  `isNilpotent_iff_exists_isProjChain_corner_eq_zero`, `nilpotentDist_eq_sInf_isProjChain`.
* Lines 94--101: `l2_opNorm_mul_eq_cfcSqrt`.
* Line 104 (`\label{l1}` definition): `IsPosSubChain`.
* Lines 196, 203 (`\label{t2}` definitions): `IsOpPosSubChain`, `projSupportedSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04463

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal

section Matrices

open Matrix

/-! ### 1. Matrix Distance to Nilpotents and Basic Properties -/

section NilpotentDist

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The $\ell^2$-operator-norm distance `nilpotentDist A` from a square matrix `A` to the
set `{N : Matrix n n 𝕜 | IsNilpotent N}` of nilpotent matrices. -/
@[expose]
noncomputable def nilpotentDist (A : Matrix n n 𝕜) : ℝ :=
  sInf ((fun N : Matrix n n 𝕜 ↦ ‖A - N‖) '' {N : Matrix n n 𝕜 | IsNilpotent N})

lemma nilpotentDist_def (A : Matrix n n 𝕜) :
    nilpotentDist A =
      sInf ((fun N : Matrix n n 𝕜 ↦ ‖A - N‖) '' {N : Matrix n n 𝕜 | IsNilpotent N}) :=
  rfl

private lemma bddBelow_nilpotentDist (A : Matrix n n 𝕜) :
    BddBelow ((fun N : Matrix n n 𝕜 ↦ ‖A - N‖) '' {N : Matrix n n 𝕜 | IsNilpotent N}) :=
  ⟨0, by rintro _ ⟨N, _, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_nilpotentDist (A : Matrix n n 𝕜) :
    ((fun N : Matrix n n 𝕜 ↦ ‖A - N‖) '' {N : Matrix n n 𝕜 | IsNilpotent N}).Nonempty :=
  ⟨‖A - 0‖, 0, IsNilpotent.zero, rfl⟩

/-- Nonnegativity of `nilpotentDist A`. -/
theorem nilpotentDist_nonneg (A : Matrix n n 𝕜) : 0 ≤ nilpotentDist A :=
  le_csInf (nonempty_nilpotentDist A) (by rintro _ ⟨N, _, rfl⟩; exact norm_nonneg _)

/-- Upper bound `nilpotentDist A ≤ ‖A - N‖` for any nilpotent matrix `N`. -/
theorem nilpotentDist_le_norm_sub {A N : Matrix n n 𝕜} (hN : IsNilpotent N) :
    nilpotentDist A ≤ ‖A - N‖ :=
  csInf_le (bddBelow_nilpotentDist A) ⟨N, hN, rfl⟩

/-- Upper bound `nilpotentDist A ≤ ‖A‖`. -/
theorem nilpotentDist_le_norm (A : Matrix n n 𝕜) : nilpotentDist A ≤ ‖A‖ := by
  simpa only [sub_zero] using nilpotentDist_le_norm_sub (A := A) IsNilpotent.zero

/-- `nilpotentDist` is `1`-Lipschitz in the Euclidean operator norm:
`|nilpotentDist A - nilpotentDist B| ≤ ‖A - B‖`. -/
theorem abs_nilpotentDist_sub_le (A B : Matrix n n 𝕜) :
    |nilpotentDist A - nilpotentDist B| ≤ ‖A - B‖ := by
  have hle : ∀ X Y : Matrix n n 𝕜, nilpotentDist X - nilpotentDist Y ≤ ‖X - Y‖ := by
    intro X Y
    rw [sub_le_comm]
    refine le_csInf (nonempty_nilpotentDist Y) ?_
    rintro _ ⟨N, hN, rfl⟩
    rw [sub_le_comm]
    calc nilpotentDist X - ‖Y - N‖
        ≤ ‖X - N‖ - ‖Y - N‖ := sub_le_sub_right (nilpotentDist_le_norm_sub hN) _
      _ ≤ ‖(X - N) - (Y - N)‖ := norm_sub_norm_le _ _
      _ = ‖X - Y‖ := by rw [sub_sub_sub_cancel_right]
  exact abs_sub_le_iff.mpr ⟨hle A B, by simpa only [norm_sub_rev] using hle B A⟩

/-- Positive homogeneity of `nilpotentDist`:
`nilpotentDist (c • A) = ‖c‖ * nilpotentDist A`. -/
theorem nilpotentDist_smul (c : 𝕜) (A : Matrix n n 𝕜) :
    nilpotentDist (c • A) = ‖c‖ * nilpotentDist A := by
  have hle_smul : ∀ (a : 𝕜) (B : Matrix n n 𝕜),
      a ≠ 0 → nilpotentDist (a • B) ≤ ‖a‖ * nilpotentDist B := by
    intro a B ha
    rw [← mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr ha)), ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]
    refine le_csInf (nonempty_nilpotentDist B) ?_
    rintro _ ⟨N, hN, rfl⟩
    obtain ⟨k, hk⟩ := hN
    have hsmul : IsNilpotent (a • N) := ⟨k, by rw [smul_pow, hk, smul_zero]⟩
    calc (‖a‖)⁻¹ * nilpotentDist (a • B)
        ≤ (‖a‖)⁻¹ * ‖a • B - a • N‖ :=
          mul_le_mul_of_nonneg_left (nilpotentDist_le_norm_sub hsmul)
            (inv_nonneg.mpr (norm_nonneg a))
      _ = (‖a‖)⁻¹ * (‖a‖ * ‖B - N‖) := by rw [← smul_sub, norm_smul]
      _ = ‖B - N‖ := by rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, norm_zero, zero_mul]
    exact le_antisymm ((nilpotentDist_le_norm 0).trans_eq norm_zero) (nilpotentDist_nonneg 0)
  · refine le_antisymm (hle_smul c A hc) ?_
    have hback := hle_smul c⁻¹ (c • A) (inv_ne_zero hc)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at hback
    calc ‖c‖ * nilpotentDist A
        ≤ ‖c‖ * ((‖c‖)⁻¹ * nilpotentDist (c • A)) :=
          mul_le_mul_of_nonneg_left hback (norm_nonneg c)
      _ = nilpotentDist (c • A) := by
          rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

private lemma l2_opNorm_le_one_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    ‖U‖ ≤ 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hUU]
    exact l2_opNorm_one_le
  by_contra! hgt
  nlinarith

/-- Conjugation by a unitary matrix preserves the Euclidean operator norm: `‖U * A * Uᴴ‖ = ‖A‖`. -/
theorem l2_opNorm_unitary_mul_mul_conjTranspose {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (A : Matrix n n 𝕜) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hU_le : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hU
  have hUstar_le : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hU_le
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine le_antisymm ?_ ?_
  · calc ‖U * A * Uᴴ‖
        ≤ ‖U * A‖ * ‖Uᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖A‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  · have hback : A = Uᴴ * (U * A * Uᴴ) * U := by
      calc A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    calc ‖Uᴴ * (U * A * Uᴴ) * U‖
        ≤ ‖Uᴴ * (U * A * Uᴴ)‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * A * Uᴴ‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * A * Uᴴ‖) * 1 := by gcongr
      _ = ‖U * A * Uᴴ‖ := by ring

private lemma conj_unitary_pow {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (A : Matrix n n 𝕜) (k : ℕ) : (U * A * Uᴴ) ^ k = U * A ^ k * Uᴴ := by
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  induction k with
  | zero => simp [hU_right]
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U (A ^ k * Uᴴ), hU_left, Matrix.one_mul]

private lemma isNilpotent_unitary_mul_mul_conjTranspose_iff {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    IsNilpotent (U * A * Uᴴ) ↔ IsNilpotent A := by
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [conj_unitary_pow hU] at hk
    calc A ^ k = (Uᴴ * U) * A ^ k * (Uᴴ * U) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * A ^ k * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * 0 * U := by rw [hk]
      _ = 0 := by simp
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [conj_unitary_pow hU, hk, Matrix.mul_zero, Matrix.zero_mul]⟩

/-- Unitary conjugation preserves `nilpotentDist`:
`nilpotentDist (U * A * Uᴴ) = nilpotentDist A`. -/
theorem nilpotentDist_conj_unitary {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (A : Matrix n n 𝕜) : nilpotentDist (U * A * Uᴴ) = nilpotentDist A := by
  have hU_star : Uᴴ ∈ unitaryGroup n 𝕜 := by
    simpa only [← star_eq_conjTranspose] using Unitary.star_mem hU
  have hle : ∀ {V : Matrix n n 𝕜} (hV : V ∈ unitaryGroup n 𝕜) (B : Matrix n n 𝕜),
      nilpotentDist (V * B * Vᴴ) ≤ nilpotentDist B := fun {V} hV B ↦ by
    refine le_csInf (nonempty_nilpotentDist B) ?_
    rintro _ ⟨N, hN, rfl⟩
    have hN' : IsNilpotent (V * N * Vᴴ) :=
      (isNilpotent_unitary_mul_mul_conjTranspose_iff hV N).mpr hN
    refine (nilpotentDist_le_norm_sub hN').trans_eq ?_
    have hsub : V * B * Vᴴ - V * N * Vᴴ = V * (B - N) * Vᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub, l2_opNorm_unitary_mul_mul_conjTranspose hV]
  refine le_antisymm (hle hU A) ?_
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hback : A = Uᴴ * (U * A * Uᴴ) * Uᴴᴴ := by
    rw [conjTranspose_conjTranspose]
    calc A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hback]
  exact hle hU_star (U * A * Uᴴ)

private lemma l2_opNorm_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (B : Matrix n n 𝕜) : ‖reindex e e B‖ = ‖B‖ := by
  let eL : EuclideanSpace 𝕜 n ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 m :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e
  let T₁ := toEuclideanCLM (𝕜 := 𝕜) (reindex e e B)
  let T₂ := toEuclideanCLM (𝕜 := 𝕜) B
  have hconj : ∀ x : EuclideanSpace 𝕜 m, T₁ x = eL (T₂ (eL.symm x)) := fun x ↦ by
    apply PiLp.ext fun j ↦ ?_
    change ((reindex e e B) *ᵥ x.ofLp) j = (B *ᵥ (eL.symm x).ofLp) (e.symm j)
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [reindex_apply, eL]
  rw [← l2_opNorm_toEuclideanCLM, ← l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine T₁.opNorm_le_bound (norm_nonneg T₂) fun x ↦ ?_
    rw [hconj x, eL.norm_map]
    exact (T₂.le_opNorm (eL.symm x)).trans_eq (by rw [eL.symm.norm_map])
  · refine T₂.opNorm_le_bound (norm_nonneg T₁) fun y ↦ ?_
    have hy : T₂ y = eL.symm (T₁ (eL y)) := by
      rw [hconj (eL y), eL.symm_apply_apply, eL.symm_apply_apply]
    rw [hy, eL.symm.norm_map]
    exact (T₁.le_opNorm (eL y)).trans_eq (by rw [eL.norm_map])

/-- Reindexing rows and columns along `e : n ≃ m` preserves `nilpotentDist`. -/
theorem nilpotentDist_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n 𝕜) : nilpotentDist (reindex e e A) = nilpotentDist A := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_nilpotentDist A) ?_
    rintro _ ⟨N, ⟨k, hk⟩, rfl⟩
    have hNk : IsNilpotent (reindex e e N) := by
      refine ⟨k, ?_⟩
      change (reindexAlgEquiv 𝕜 𝕜 e N) ^ k = 0
      rw [← map_pow, hk, map_zero]
    refine (nilpotentDist_le_norm_sub hNk).trans_eq ?_
    have hsub : reindex e e A - reindex e e N = reindex e e (A - N) :=
      (map_sub (reindexAlgEquiv 𝕜 𝕜 e) A N).symm
    rw [hsub, l2_opNorm_reindex e (A - N)]
  · refine le_csInf (nonempty_nilpotentDist (reindex e e A)) ?_
    rintro _ ⟨N, ⟨k, hk⟩, rfl⟩
    have hNk : IsNilpotent (reindex e.symm e.symm N) := by
      refine ⟨k, ?_⟩
      change (reindexAlgEquiv 𝕜 𝕜 e.symm N) ^ k = 0
      rw [← map_pow, hk, map_zero]
    refine (nilpotentDist_le_norm_sub hNk).trans_eq ?_
    have hsub : A - reindex e.symm e.symm N = reindex e.symm e.symm (reindex e e A - N) := by
      ext i j; simp [reindex_apply]
    rw [hsub, l2_opNorm_reindex e.symm _]

end NilpotentDist

section SpectralRadiusBound

variable {n : Type*} [Fintype n]

/-- The complex spectral radius `spectralRadius ℂ A` of any finite square matrix is finite. -/
theorem spectralRadius_ne_top (A : Matrix n n ℂ) : spectralRadius ℂ A ≠ ⊤ := by
  classical
  by_cases hne : Nonempty n
  · have hbound : spectralRadius ℂ A ≤ (‖A‖₊ : ℝ≥0∞) := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun z hz ↦ ?_
      have hz_norm : ‖z‖ ≤ ‖A‖ := by
        have h := spectrum.norm_le_norm_mul_of_mem (a := A) hz
        have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := l2_opNorm_one_le
        nlinarith [norm_nonneg A]
      exact ENNReal.coe_le_coe.mpr hz_norm
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hbound
  · have : IsEmpty n := not_nonempty_iff.mp hne
    simp

/-- Real spectral radius bound: `nilpotentDist A ≤ (spectralRadius ℂ A).toNNReal`. -/
theorem nilpotentDist_le_spectralRadius [DecidableEq n] (A : Matrix n n ℂ) :
    nilpotentDist A ≤ ((spectralRadius ℂ A).toNNReal : ℝ) := by
  by_cases hne : Nonempty n
  · let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let A' := reindex e e A
    obtain ⟨U, hU, htri⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
    let T := star U * A' * U
    let D := diagonal (fun i ↦ T i i)
    let N := T - D
    have hN_strict : N.IsStrictlyUpperTriangular := by
      rw [isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hD0 : D i j = 0 := diagonal_apply_ne _ hij.ne'
        have hT0 : T i j = 0 := htri hij
        have hN_apply : N i j = T i j - D i j := rfl
        rw [hN_apply, hT0, hD0, sub_zero]
      · simp [N, D]
    have hN_nilp : IsNilpotent N := hN_strict.isNilpotent
    have hU_star : star U ∈ unitaryGroup (Fin (Fintype.card n)) ℂ := Unitary.star_mem hU
    have hA'_conj : nilpotentDist A' = nilpotentDist T := by
      have hc := nilpotentDist_conj_unitary hU_star A'
      simpa only [T, star_eq_conjTranspose, conjTranspose_conjTranspose] using hc.symm
    have hdist_le_D : nilpotentDist A ≤ ‖D‖ := by
      rw [← nilpotentDist_reindex e A, hA'_conj]
      refine (nilpotentDist_le_norm_sub hN_nilp).trans_eq ?_
      simp [N, sub_sub_cancel]
    have hroots : A'.charpoly.roots = Finset.univ.val.map (fun i ↦ T i i) :=
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri
    let r : ℝ≥0 := (spectralRadius ℂ A).toNNReal
    have hr_eq : (r : ℝ≥0∞) = spectralRadius ℂ A :=
      ENNReal.coe_toNNReal (spectralRadius_ne_top A)
    have hT_le : ∀ i, ‖T i i‖ ≤ (r : ℝ) := fun i ↦ by
      have hi_mem : T i i ∈ spectrum ℂ A := by
        have hroot_A' : (T i i) ∈ A'.charpoly.roots := by
          rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hroot_A : (T i i) ∈ A.charpoly.roots := by
          rw [← charpoly_reindex e A]
          exact hroot_A'
        exact mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hroot_A)
      have hspec : (‖T i i‖₊ : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
        rw [hr_eq, spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ A) ↦ (‖k‖₊ : ℝ≥0∞)) (T i i) hi_mem
      exact ENNReal.coe_le_coe.mp hspec
    have hD_le : ‖D‖ ≤ (r : ℝ) := by
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg r)).mpr hT_le
    exact hdist_le_D.trans hD_le
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hA0]
    have hdist0 : nilpotentDist (0 : Matrix n n ℂ) = 0 :=
      le_antisymm ((nilpotentDist_le_norm 0).trans_eq norm_zero) (nilpotentDist_nonneg 0)
    rw [hdist0]
    exact NNReal.coe_nonneg _

/-- Extended-real spectral radius bound:
`ENNReal.ofReal (nilpotentDist A) ≤ spectralRadius ℂ A`. -/
theorem ennreal_nilpotentDist_le_spectralRadius [DecidableEq n] (A : Matrix n n ℂ) :
    ENNReal.ofReal (nilpotentDist A) ≤ spectralRadius ℂ A := by
  have h := ENNReal.ofReal_le_ofReal (nilpotentDist_le_spectralRadius A)
  rwa [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (spectralRadius_ne_top A)] at h

end SpectralRadiusBound

/-! ### 2. Orthogonal Projections, Rank-`m` Projection Sets, and Rank-`≤ 1` PSD Matrices -/

section ProjectionsAndRank

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- Every orthogonal projection matrix has $\ell^2$-operator norm at most `1`. -/
theorem isStarProjection_norm_le_one [DecidableEq m] {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hP.isHermitian.eq, hP.isIdempotentElem.eq]
  by_contra! hgt
  nlinarith

/-- Every nonzero orthogonal projection matrix has $\ell^2$-operator norm equal to `1`. -/
theorem isStarProjection_norm_eq_one_of_ne_zero [DecidableEq m] {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) (hne : P ≠ 0) : ‖P‖ = 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hP.isHermitian.eq, hP.isIdempotentElem.eq]
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hne
  nlinarith

/-- If `P ≤ Q` are orthogonal projections in the Loewner order, then `Q - P` is an orthogonal
projection. -/
theorem isStarProjection_sub_of_le {P Q : Matrix m m 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : IsStarProjection (Q - P) := by
  classical
  rw [← toEuclideanCLM_isStarProjection_iff (𝕜 := 𝕜), map_sub]
  exact StarProjection.isStarProjection_sub_of_loewner_le
    (toEuclideanCLM_isStarProjection_iff.mpr hP)
    (toEuclideanCLM_isStarProjection_iff.mpr hQ)
    ((toEuclideanCLM_le_iff P Q).mpr hPQ)

/-- If `P ≤ Q` are orthogonal projections, then `P * Q = P`. -/
theorem isStarProjection_mul_eq_left_of_le {P Q : Matrix m m 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : P * Q = P := by
  classical
  apply (toEuclideanCLM (n := m) (𝕜 := 𝕜)).injective
  rw [map_mul]
  exact (StarProjection.loewner_le_iff_mul_eq_left
    (toEuclideanCLM_isStarProjection_iff.mpr hP)
    (toEuclideanCLM_isStarProjection_iff.mpr hQ)).mp
    ((toEuclideanCLM_le_iff P Q).mpr hPQ)

/-- If `P ≤ Q` are orthogonal projections, then `Q * P = P`. -/
theorem isStarProjection_mul_eq_right_of_le {P Q : Matrix m m 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : Q * P = P := by
  classical
  apply (toEuclideanCLM (n := m) (𝕜 := 𝕜)).injective
  rw [map_mul]
  exact (StarProjection.loewner_le_iff_mul_eq_right
    (toEuclideanCLM_isStarProjection_iff.mpr hP)
    (toEuclideanCLM_isStarProjection_iff.mpr hQ)).mp
    ((toEuclideanCLM_le_iff P Q).mpr hPQ)

/-- For Loewner-ordered orthogonal projections `P ≤ Q`, `(Q - P).rank + P.rank = Q.rank`. -/
theorem isStarProjection_rank_sub_of_le {P Q : Matrix m m 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : (Q - P).rank + P.rank = Q.rank := by
  classical
  have hsub := isStarProjection_sub_of_le hP hQ hPQ
  have htr : RCLike.re (Q - P).trace + RCLike.re P.trace = RCLike.re Q.trace := by
    rw [trace_sub, map_sub, sub_add_cancel]
  rw [isStarProjection_re_trace_eq_rank hsub, isStarProjection_re_trace_eq_rank hP,
    isStarProjection_re_trace_eq_rank hQ] at htr
  exact_mod_cast htr

/-- An orthogonal projection of rank `0` vanishes. -/
theorem isStarProjection_eq_zero_of_rank_eq_zero {P : Matrix m m 𝕜} (hP : IsStarProjection P)
    (hrk : P.rank = 0) : P = 0 := by
  classical
  have hH := hP.isHermitian
  have hcard : Fintype.card {i : m // hH.eigenvalues i ≠ 0} = 0 := by
    rw [← hH.rank_eq_card_non_zero_eigs, hrk]
  have heig : hH.eigenvalues = 0 := by
    ext i
    by_contra hi
    have hpos : 0 < Fintype.card {i : m // hH.eigenvalues i ≠ 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    omega
  exact hH.eigenvalues_eq_zero_iff.mp heig

/-- An orthogonal projection of full rank `Fintype.card m` equals `1`. -/
theorem isStarProjection_eq_one_of_rank_eq_card [DecidableEq m] {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) (hrk : P.rank = Fintype.card m) : P = 1 := by
  have hP1 : P ≤ 1 := by
    rw [← toEuclideanCLM_le_iff (𝕜 := 𝕜), map_one]
    exact StarProjection.loewner_le_one (toEuclideanCLM_isStarProjection_iff.mpr hP)
  have h1 : IsStarProjection (1 : Matrix m m 𝕜) :=
    toEuclideanCLM_isStarProjection_iff.mp
      (by rw [map_one]; exact IsStarProjection.one (R := EuclideanSpace 𝕜 m →L[𝕜] _))
  have hcomp : IsStarProjection (1 - P) := isStarProjection_sub_of_le hP h1 hP1
  have hsum : (1 - P).rank + P.rank = (1 : Matrix m m 𝕜).rank :=
    isStarProjection_rank_sub_of_le hP h1 hP1
  rw [hrk, Matrix.rank_one] at hsum
  have h0 : (1 - P).rank = 0 := by omega
  have hsub0 : 1 - P = 0 := isStarProjection_eq_zero_of_rank_eq_zero hcomp h0
  exact (sub_eq_zero.mp hsub0).symm

/-- Every positive semidefinite matrix `D` of rank `≤ 1` is a single outer product `v ⊗ v*`. -/
theorem posSemidef_exists_vecMulVec_of_rank_le_one {D : Matrix m m ℂ} (hD : D.PosSemidef)
    (hrk : D.rank ≤ 1) :
    ∃ v : EuclideanSpace ℂ m, D = vecMulVec v.ofLp (star v.ofLp) := by
  classical
  let hH := hD.isHermitian
  have hcard : Fintype.card {i : m // hH.eigenvalues i ≠ 0} ≤ 1 := by
    rw [← hH.rank_eq_card_non_zero_eigs]
    exact hrk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hD0 : D = 0 := by
      have heig : hH.eigenvalues = 0 := by
        ext i
        by_contra hi
        have hpos : 0 < Fintype.card {i : m // hH.eigenvalues i ≠ 0} :=
          Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        omega
      exact hH.eigenvalues_eq_zero_iff.mp heig
    exact ⟨0, by simp [hD0]⟩
  · have hne : Nonempty {i : m // hH.eigenvalues i ≠ 0} :=
      Fintype.card_pos_iff.mp (by omega)
    obtain ⟨⟨i₀, hi₀⟩⟩ := hne
    have huniq : ∀ j : m, hH.eigenvalues j ≠ 0 → j = i₀ := by
      intro j hj
      have : (⟨j, hj⟩ : {i : m // hH.eigenvalues i ≠ 0}) = ⟨i₀, hi₀⟩ :=
        (Fintype.card_le_one_iff.mp h1.le) ⟨j, hj⟩ ⟨i₀, hi₀⟩
      exact congrArg Subtype.val this
    have hnonneg : 0 ≤ hH.eigenvalues i₀ := hD.eigenvalues_nonneg i₀
    let c : ℝ := Real.sqrt (hH.eigenvalues i₀)
    let v : EuclideanSpace ℂ m := (c : ℂ) • hH.eigenvectorBasis i₀
    refine ⟨v, ?_⟩
    have hspec : D = (hH.eigenvectorUnitary : Matrix m m ℂ) *
        diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    ext a b
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply,
      vecMulVec_apply, Pi.star_apply]
    have hsum : ∑ i : m,
        (hH.eigenvectorBasis i).ofLp a * (hH.eigenvalues i : ℂ) *
          star ((hH.eigenvectorBasis i).ofLp b) =
        (hH.eigenvectorBasis i₀).ofLp a * (hH.eigenvalues i₀ : ℂ) *
          star ((hH.eigenvectorBasis i₀).ofLp b) := by
      refine Finset.sum_eq_single i₀ (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      have hj0 : hH.eigenvalues j = 0 := by
        by_contra hne_j
        exact hji (huniq j hne_j)
      simp [hj0]
    rw [hsum]
    have hsq : (c : ℂ) * star (c : ℂ) = (hH.eigenvalues i₀ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
    simp only [v, PiLp.smul_apply, smul_eq_mul, star_mul']
    calc (hH.eigenvectorBasis i₀).ofLp a * (hH.eigenvalues i₀ : ℂ) *
          star ((hH.eigenvectorBasis i₀).ofLp b)
        = (hH.eigenvectorBasis i₀).ofLp a * ((c : ℂ) * star (c : ℂ)) *
            star ((hH.eigenvectorBasis i₀).ofLp b) := by rw [hsq]
      _ = (c : ℂ) * (hH.eigenvectorBasis i₀).ofLp a *
            (star (c : ℂ) * star ((hH.eigenvectorBasis i₀).ofLp b)) := by ring

end ProjectionsAndRank

section RankProjSet

/-- The set $\mathcal{P}_{n, m}$ of orthogonal projections of rank `m` in
`Matrix (Fin n) (Fin n) ℂ`. -/
@[expose]
def rankProjSet (n m : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P ∧ P.rank = m}

lemma rankProjSet_def (n m : ℕ) :
    rankProjSet n m = {P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P ∧ P.rank = m} :=
  rfl

@[simp, grind =] lemma mem_rankProjSet_iff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} :
    P ∈ rankProjSet n m ↔ IsStarProjection P ∧ P.rank = m :=
  Iff.rfl

/-- Unitary conjugation preserves `rankProjSet n m`. -/
theorem mem_rankProjSet_conj_unitary {n m : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (P : Matrix (Fin n) (Fin n) ℂ) :
    U * P * Uᴴ ∈ rankProjSet n m ↔ P ∈ rankProjSet n m := by
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hstar_iff : IsStarProjection (U * P * Uᴴ) ↔ IsStarProjection P := by
    simp only [isStarProjection_iff', star_eq_conjTranspose]
    refine ⟨?_, ?_⟩
    · rintro ⟨hid, hsa⟩
      have hid' : Uᴴ * (U * P * Uᴴ * (U * P * Uᴴ)) * U = Uᴴ * (U * P * Uᴴ) * U :=
        congrArg (fun M ↦ Uᴴ * M * U) hid
      have hmul_eq : U * P * Uᴴ * (U * P * Uᴴ) = U * (P * P) * Uᴴ := by
        calc U * P * Uᴴ * (U * P * Uᴴ)
            = U * (P * (Uᴴ * U) * P) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (P * P) * Uᴴ := by rw [hU_left, Matrix.mul_one]
      have hconj_undo : ∀ M : Matrix (Fin n) (Fin n) ℂ, Uᴴ * (U * M * Uᴴ) * U = M := fun M ↦ by
        calc Uᴴ * (U * M * Uᴴ) * U
            = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      rw [hmul_eq, hconj_undo, hconj_undo] at hid'
      have hsa' : Uᴴ * (U * P * Uᴴ)ᴴ * U = Uᴴ * (U * P * Uᴴ) * U :=
        congrArg (fun M ↦ Uᴴ * M * U) hsa
      have hsa_lhs : (U * P * Uᴴ)ᴴ = U * Pᴴ * Uᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hsa_lhs, hconj_undo, hconj_undo] at hsa'
      exact ⟨hid', hsa'⟩
    · rintro ⟨hid, hsa⟩
      refine ⟨?_, ?_⟩
      · calc (U * P * Uᴴ) * (U * P * Uᴴ)
            = U * (P * (Uᴴ * U) * P) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (P * P) * Uᴴ := by rw [hU_left, Matrix.mul_one]
          _ = U * P * Uᴴ := by rw [hid]
      · simp only [conjTranspose_mul, conjTranspose_conjTranspose, hsa, Matrix.mul_assoc]
  have hUdet : IsUnit U.det := isUnit_det_of_right_inverse (B := Uᴴ) hU_right
  have hUstardet : IsUnit Uᴴ.det := isUnit_det_of_left_inverse (A := Uᴴ) hU_right
  have hrk_eq : (U * P * Uᴴ).rank = P.rank := by
    rw [rank_mul_eq_left_of_isUnit_det Uᴴ (U * P) hUstardet,
      rank_mul_eq_right_of_isUnit_det U P hUdet]
  simp only [mem_rankProjSet_iff, hstar_iff, hrk_eq]

/-- For every `m ≤ n`, `rankProjSet n m` is nonempty (witnessed by the prefix diagonal
projection). -/
theorem nonempty_rankProjSet {n m : ℕ} (hm : m ≤ n) : (rankProjSet n m).Nonempty := by
  let d : Fin n → ℂ := fun i ↦ if i.val < m then 1 else 0
  let P : Matrix (Fin n) (Fin n) ℂ := diagonal d
  refine ⟨P, ?_, ?_⟩
  · refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · simp only [P, diagonal_mul_diagonal]
      congr 1; ext i; dsimp [d]; split_ifs <;> simp
    · simp only [P, star_eq_conjTranspose, diagonal_conjTranspose]
      congr 1; ext i; dsimp [d]; split_ifs <;> simp
  · have hrk : P.rank = Fintype.card {i : Fin n // d i ≠ 0} := Matrix.rank_diagonal d
    rw [hrk, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < m) := by
      ext i
      simp only [d, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not]
    rw [hfilt]
    exact Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, hk.trans_le hm⟩)
      (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)

end RankProjSet

/-! ### 3. Finite Matrix Projection Chains and Matrix Power--Arveson Formula -/

section MatrixProjChain

/-- A rank-complete projection chain `P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ` ($\Pi_n$)
satisfies `Monotone P` in the Loewner order and `P k ∈ rankProjSet n k.val` for every `k`. -/
@[expose]
def IsProjChain {n : ℕ} (P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Monotone P ∧ ∀ k : Fin (n + 1), P k ∈ rankProjSet n k.val

lemma isProjChain_def {n : ℕ} (P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) :
    IsProjChain P = (Monotone P ∧ ∀ k : Fin (n + 1), P k ∈ rankProjSet n k.val) :=
  rfl

@[grind =] lemma isProjChain_iff {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} :
    IsProjChain P ↔ Monotone P ∧ ∀ k : Fin (n + 1), P k ∈ rankProjSet n k.val :=
  Iff.rfl

lemma IsProjChain.monotone {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) : Monotone P :=
  hP.1

lemma IsProjChain.mem_rankProjSet {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) (k : Fin (n + 1)) : P k ∈ rankProjSet n k.val :=
  hP.2 k

lemma IsProjChain.isStarProjection {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) (k : Fin (n + 1)) : IsStarProjection (P k) :=
  (hP.mem_rankProjSet k).1

lemma IsProjChain.rank_eq {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) (k : Fin (n + 1)) : (P k).rank = k.val :=
  (hP.mem_rankProjSet k).2

lemma IsProjChain.apply_zero {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) : P 0 = 0 :=
  isStarProjection_eq_zero_of_rank_eq_zero (hP.isStarProjection 0) (hP.rank_eq 0)

lemma IsProjChain.apply_last {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) : P (Fin.last n) = 1 :=
  isStarProjection_eq_one_of_rank_eq_card (hP.isStarProjection (Fin.last n))
    (by rw [hP.rank_eq, Fin.val_last, Fintype.card_fin])

/-- Every `P ∈ IsProjChain` lifts via `toEuclideanCLM` to a `StarProjection.IsFiniteProjChain`. -/
theorem IsProjChain.toFiniteProjChain {n : ℕ} {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsProjChain P) :
    StarProjection.IsFiniteProjChain (fun k ↦ toEuclideanCLM (𝕜 := ℂ) (P k)) := by
  refine StarProjection.isFiniteProjChain_iff.mpr
    ⟨fun k ↦ toEuclideanCLM_isStarProjection_iff.mpr (hP.isStarProjection k),
      by simp only [hP.apply_zero, map_zero],
      fun i j hij ↦ (toEuclideanCLM_le_iff (P i) (P j)).mpr (hP.monotone hij),
      by simp only [hP.apply_last, map_one]⟩

/-- Each successive difference `P k.succ - P k.castSucc` of a chain `P ∈ IsProjChain` is a
rank-`1` orthogonal projection. -/
theorem IsProjChain.sub_mem_rankProjSet_one {n : ℕ}
    {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hP : IsProjChain P) (k : Fin n) :
    P k.succ - P k.castSucc ∈ rankProjSet n 1 := by
  have hle : P k.castSucc ≤ P k.succ := hP.monotone k.castSucc_le_succ
  refine ⟨isStarProjection_sub_of_le (hP.isStarProjection k.castSucc) (hP.isStarProjection k.succ)
    hle, ?_⟩
  have hsum := isStarProjection_rank_sub_of_le (hP.isStarProjection k.castSucc)
    (hP.isStarProjection k.succ) hle
  rw [hP.rank_eq k.castSucc, hP.rank_eq k.succ, Fin.val_castSucc, Fin.val_succ] at hsum
  omega

private def prefixDiagProjChain (n : ℕ) : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ :=
  fun k ↦ diagonal (fun i : Fin n ↦ if i.val < k.val then 1 else 0)

private lemma prefixDiagProjChain_isProjChain (n : ℕ) : IsProjChain (prefixDiagProjChain n) := by
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · rw [Matrix.le_iff]
    have hdiff : prefixDiagProjChain n b - prefixDiagProjChain n a =
        diagonal (fun i : Fin n ↦ if a.val ≤ i.val ∧ i.val < b.val then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hab' : a.val ≤ b.val := hab
        simp only [prefixDiagProjChain, Matrix.sub_apply, diagonal_apply_eq]
        by_cases h1 : i.val < a.val <;> by_cases h2 : i.val < b.val <;> simp_all ; omega
      · simp [prefixDiagProjChain, hij]
    rw [hdiff]
    exact PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  · refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_⟩
    · dsimp only [prefixDiagProjChain]
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      by_cases h : i.val < k.val <;> simp [h]
    · dsimp only [prefixDiagProjChain]
      rw [star_eq_conjTranspose, diagonal_conjTranspose]
      refine congrArg diagonal (funext fun i ↦ ?_)
      by_cases h : i.val < k.val <;> simp [h]
    · dsimp only [prefixDiagProjChain]
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
      have hfilt : Finset.univ.filter
          (fun i : Fin n ↦ (if i.val < k.val then (1 : ℂ) else 0) ≠ 0) =
          Finset.univ.filter (fun i : Fin n ↦ i.val < k.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not]
      rw [hfilt]
      exact Finset.card_eq_of_bijective (fun r hr ↦ ⟨r, hr.trans_le (Nat.lt_succ_iff.mp k.isLt)⟩)
        (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)

/-- Canonical prefix-diagonal chain witnessing `∃ P, IsProjChain P`. -/
theorem exists_isProjChain (n : ℕ) :
    ∃ P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ, IsProjChain P :=
  ⟨prefixDiagProjChain n, prefixDiagProjChain_isProjChain n⟩

private lemma isStrictlyUpperTriangular_conj_of_isNilpotent {n : ℕ}
    {N : Matrix (Fin n) (Fin n) ℂ} (hN : IsNilpotent N) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, (Uᴴ * N * U).IsStrictlyUpperTriangular := by
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular N
  let T := Uᴴ * N * U
  have hT_eq : T = star U * N * U := by simp only [T, star_eq_conjTranspose]
  have hT_tri : T.IsUpperTriangular := hT_eq ▸ hT
  have hT_nilp : IsNilpotent T := by
    have hU_star : Uᴴ ∈ unitaryGroup (Fin n) ℂ := by
      simpa only [← star_eq_conjTranspose] using Unitary.star_mem hU
    simpa only [T, conjTranspose_conjTranspose] using
      (isNilpotent_unitary_mul_mul_conjTranspose_iff hU_star N).mpr hN
  obtain ⟨k, hk⟩ := hT_nilp
  have hdiag : ∀ i : Fin n, T i i = 0 := fun i ↦ by
    have hpow : (T ^ k) i i = (T i i) ^ k := pow_apply_diag_of_isUpperTriangular hT_tri k i
    rw [hk, Matrix.zero_apply] at hpow
    by_contra hi
    exact pow_ne_zero k hi hpow.symm
  exact ⟨U, hU, (isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag (M := T)).mpr
    ⟨hT_tri, hdiag⟩⟩

/-- An $n \times n$ complex matrix `N` is nilpotent if and only if `N ^ n = 0`. -/
theorem isNilpotent_iff_pow_eq_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
    IsNilpotent N ↔ N ^ n = 0 := by
  refine ⟨fun hN ↦ ?_, fun hN ↦ ⟨n, hN⟩⟩
  obtain ⟨U, hU, hT_strict⟩ := isStrictlyUpperTriangular_conj_of_isNilpotent hN
  have hTn : (Uᴴ * N * U) ^ n = 0 := by
    simpa only [Fintype.card_fin] using hT_strict.pow_card_eq_zero
  have hU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hNT : U * (Uᴴ * N * U) * Uᴴ = N := by
    calc U * (Uᴴ * N * U) * Uᴴ
        = (U * Uᴴ) * N * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
  rw [← hNT, conj_unitary_pow hU, hTn, Matrix.mul_zero, Matrix.zero_mul]

/-- Bridging `nilpotentDist` with `ContinuousLinearMap.powNilpotentDist` on
`EuclideanSpace ℂ (Fin n)`. -/
theorem nilpotentDist_eq_powNilpotentDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    nilpotentDist A =
      ContinuousLinearMap.powNilpotentDist n (toEuclideanCLM (𝕜 := ℂ) A) := by
  rw [nilpotentDist_def, ContinuousLinearMap.powNilpotentDist_def]
  congr 1; ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨N, hN, rfl⟩
    refine ⟨toEuclideanCLM (𝕜 := ℂ) N, ?_, ?_⟩
    · change toEuclideanCLM (𝕜 := ℂ) N ^ n = 0
      rw [← map_pow, (isNilpotent_iff_pow_eq_zero N).mp hN, map_zero]
    · dsimp only
      rw [← map_sub, l2_opNorm_toEuclideanCLM]
  · rintro ⟨N', hN', rfl⟩
    let N := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm N'
    have hN_apply : toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N = N' :=
      StarAlgEquiv.apply_symm_apply _ N'
    have hpowN : N ^ n = 0 := by
      have h0 : toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (N ^ n) =
          toEuclideanCLM (n := Fin n) (𝕜 := ℂ) 0 := by
        rw [map_pow, hN_apply, hN', map_zero]
      exact (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective h0
    refine ⟨N, (isNilpotent_iff_pow_eq_zero N).mpr hpowN, ?_⟩
    dsimp only
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℂ), map_sub, hN_apply]

/-- A matrix `N : Matrix (Fin n) (Fin n) ℂ` is nilpotent if and only if there exists a
rank-complete projection chain `P ∈ IsProjChain` such that `(1 - P k.castSucc) * N * P k.succ = 0`
for all `k`. -/
theorem isNilpotent_iff_exists_isProjChain_corner_eq_zero {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℂ) :
    IsNilpotent N ↔ ∃ P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ,
      IsProjChain P ∧ ∀ k : Fin n, (1 - P k.castSucc) * N * P k.succ = 0 := by
  refine ⟨?_, ?_⟩
  · intro hN
    obtain ⟨U, hU, hT_strict⟩ := isStrictlyUpperTriangular_conj_of_isNilpotent hN
    let T := Uᴴ * N * U
    let D := prefixDiagProjChain n
    have hD : IsProjChain D := prefixDiagProjChain_isProjChain n
    let P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ U * D k * Uᴴ
    have hU_left : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hU_right : U * Uᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    refine ⟨P, ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩
    · rw [Matrix.le_iff]
      have hdiff : P b - P a = U * (D b - D a) * Uᴴ := by
        dsimp only [P]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [hdiff]
      exact (Matrix.le_iff.mp (hD.monotone hab)).mul_mul_conjTranspose_same U
    · exact (mem_rankProjSet_conj_unitary hU (D k)).mpr (hD.mem_rankProjSet k)
    · have h1 : 1 - P k.castSucc = U * (1 - D k.castSucc) * Uᴴ := by
        dsimp only [P]
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU_right]
      have hN_eq : N = U * T * Uᴴ := by
        calc N = (U * Uᴴ) * N * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
          _ = U * T * Uᴴ := by simp only [T, Matrix.mul_assoc]
      have hprod : (1 - P k.castSucc) * N * P k.succ =
          U * ((1 - D k.castSucc) * T * D k.succ) * Uᴴ := by
        rw [h1, hN_eq]
        dsimp only [P]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU_left, Matrix.one_mul,
          ← Matrix.mul_assoc Uᴴ U, hU_left, Matrix.one_mul]
      have hcorner : (1 - D k.castSucc) * T * D k.succ = 0 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Matrix.mul_apply]
        have hsum_i : ∑ l : Fin n, (1 - D k.castSucc) i l * T l r =
            (1 - D k.castSucc) i i * T i r :=
          Finset.sum_eq_single i (fun l _ hli ↦ by
            have hD0 : D k.castSucc i l = 0 := by
              dsimp only [D, prefixDiagProjChain]
              exact diagonal_apply_ne _ hli.symm
            have h10 : (1 : Matrix (Fin n) (Fin n) ℂ) i l = 0 := one_apply_ne hli.symm
            simp [hD0, h10]) (fun h ↦ absurd (Finset.mem_univ i) h)
        rw [hsum_i]
        by_cases hrj : r = j
        · subst hrj
          have hDk_eq : D k.castSucc i i = if i.val < k.val then 1 else 0 := by
            dsimp only [D, prefixDiagProjChain]
            exact diagonal_apply_eq _ i
          have hDk1_eq : D k.succ r r = if r.val < k.val + 1 then 1 else 0 := by
            dsimp only [D, prefixDiagProjChain]
            exact diagonal_apply_eq _ r
          by_cases hi : i.val < k.val
          · simp [hDk_eq, hi]
          · by_cases hr : r.val < k.val + 1
            · have hle : r ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
              have hTir : T i r = 0 := hT_strict (not_lt_of_ge hle)
              rw [hTir, mul_zero, zero_mul]
            · simp [hDk1_eq, hr]
        · have hD0 : D k.succ r j = 0 := by
            dsimp only [D, prefixDiagProjChain]
            exact diagonal_apply_ne _ hrj
          simp [hD0]
      rw [hprod, hcorner, Matrix.mul_zero, Matrix.zero_mul]
  · rintro ⟨P, hP, hcorner⟩
    rw [isNilpotent_iff_pow_eq_zero]
    have hpow : ∀ k : Fin (n + 1), N ^ k.val * P k = 0 := by
      intro k
      induction k using Fin.induction with
      | zero => simp only [Fin.val_zero, pow_zero, Matrix.one_mul, hP.apply_zero]
      | succ k ih =>
        have hstep : (1 - P k.castSucc) * N * P k.succ = 0 := hcorner k
        have hNP : N * P k.succ = P k.castSucc * (N * P k.succ) := by
          have hsub : N * P k.succ - P k.castSucc * N * P k.succ = 0 := by
            simpa only [sub_mul, Matrix.one_mul] using hstep
          rw [sub_eq_zero] at hsub
          simpa only [Matrix.mul_assoc] using hsub
        rw [Fin.val_castSucc] at ih
        rw [Fin.val_succ, pow_succ, Matrix.mul_assoc, hNP, ← Matrix.mul_assoc (N ^ k.val), ih,
          Matrix.zero_mul]
    have hlast := hpow (Fin.last n)
    rw [Fin.val_last, hP.apply_last, Matrix.mul_one] at hlast
    exact hlast

/-- **Power--Arveson distance formula** for square matrices: for `0 < n`, `nilpotentDist A` equals
`sInf` over `IsProjChain P` of `max_{k < n} ‖(1 - P k.castSucc) * A * P k.succ‖`. -/
theorem nilpotentDist_eq_sInf_isProjChain {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    nilpotentDist A =
      sInf ((fun P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k : Fin n ↦
          ‖(1 - P k.castSucc) * A * P k.succ‖) ''
        {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ | IsProjChain P}) := by
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let f : (Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun P ↦
    Finset.univ.sup' hne_fin fun k : Fin n ↦ ‖(1 - P k.castSucc) * A * P k.succ‖
  have hf_bdd : BddBelow (f '' {P | IsProjChain P}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦ ‖(1 - P k.castSucc) * A * P k.succ‖)
        (Finset.mem_univ ⟨0, hn⟩))
  have hf_ne : (f '' {P | IsProjChain P}).Nonempty := by
    obtain ⟨P₀, hP₀⟩ := exists_isProjChain n
    exact ⟨f P₀, P₀, hP₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hf_ne ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [nilpotentDist_eq_powNilpotentDist,
      ContinuousLinearMap.powNilpotentDist_eq_sInf_isFiniteProjChain hn]
    have hbdd_clm : BddBelow ((fun Q : Fin (n + 1) →
          (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ↦
        Finset.univ.sup' hne_fin fun j : Fin n ↦
          ‖(1 - Q j.castSucc) * toEuclideanCLM (𝕜 := ℂ) A * Q j.succ‖) ''
        {Q | StarProjection.IsFiniteProjChain Q}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨Q, _, rfl⟩
      exact le_trans (norm_nonneg _)
        (Finset.le_sup'
          (fun j : Fin n ↦ ‖(1 - Q j.castSucc) * toEuclideanCLM (𝕜 := ℂ) A * Q j.succ‖)
          (Finset.mem_univ ⟨0, hn⟩))
    refine (csInf_le hbdd_clm ⟨fun k ↦ toEuclideanCLM (𝕜 := ℂ) (P k), hP.toFiniteProjChain,
      rfl⟩).trans_eq ?_
    refine congrArg (Finset.univ.sup' hne_fin) (funext fun j ↦ ?_)
    rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℂ), map_mul, map_mul, map_sub, map_one]
  · refine le_csInf (nonempty_nilpotentDist A) ?_
    rintro _ ⟨N, hN, rfl⟩
    obtain ⟨P, hP, hcorner⟩ := (isNilpotent_iff_exists_isProjChain_corner_eq_zero N).mp hN
    refine (csInf_le hf_bdd ⟨P, hP, rfl⟩).trans ?_
    refine Finset.sup'_le hne_fin _ fun k _ ↦ ?_
    have hsub : (1 - P k.castSucc) * A * P k.succ =
        (1 - P k.castSucc) * (A - N) * P k.succ := by
      calc (1 - P k.castSucc) * A * P k.succ
          = (1 - P k.castSucc) * A * P k.succ - (1 - P k.castSucc) * N * P k.succ := by
              rw [hcorner k, sub_zero]
        _ = ((1 - P k.castSucc) * A - (1 - P k.castSucc) * N) * P k.succ :=
              (Matrix.sub_mul _ _ _).symm
        _ = (1 - P k.castSucc) * (A - N) * P k.succ := by rw [← Matrix.mul_sub]
    rw [hsub]
    have h1 : IsStarProjection (1 : Matrix (Fin n) (Fin n) ℂ) :=
      toEuclideanCLM_isStarProjection_iff.mp
        (by rw [map_one]; exact IsStarProjection.one (R := EuclideanSpace ℂ (Fin n) →L[ℂ] _))
    have hPk1 : P k.castSucc ≤ 1 := by
      rw [← toEuclideanCLM_le_iff (𝕜 := ℂ), map_one]
      exact StarProjection.loewner_le_one
        (toEuclideanCLM_isStarProjection_iff.mpr (hP.isStarProjection k.castSucc))
    have hcomp : IsStarProjection (1 - P k.castSucc) :=
      isStarProjection_sub_of_le (hP.isStarProjection k.castSucc) h1 hPk1
    calc ‖(1 - P k.castSucc) * (A - N) * P k.succ‖
        ≤ ‖(1 - P k.castSucc) * (A - N)‖ * ‖P k.succ‖ := l2_opNorm_mul _ _
      _ ≤ (‖1 - P k.castSucc‖ * ‖A - N‖) * 1 :=
          mul_le_mul (l2_opNorm_mul _ _)
            (isStarProjection_norm_le_one (hP.isStarProjection k.succ))
            (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖A - N‖) * 1 := by gcongr; exact isStarProjection_norm_le_one hcomp
      _ = ‖A - N‖ := by ring

end MatrixProjChain

/-! ### 4. Modulus Product Norm Identity (Paper Lemma `\label{l0}`) -/

section LemmaL0

/-- **Paper Lemma `\label{l0}`**: for any `X, Y : Matrix (Fin n) (Fin n) ℂ`,
`‖X * Y‖ = ‖CFC.sqrt (Xᴴ * X) * CFC.sqrt (Y * Yᴴ)‖`. -/
theorem l2_opNorm_mul_eq_cfcSqrt {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖X * Y‖ = ‖CFC.sqrt (Xᴴ * X) * CFC.sqrt (Y * Yᴴ)‖ :=
  (l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt X Y).symm

end LemmaL0

/-! ### 5. Positive Subchains `IsPosSubChain` -/

section MatrixPosSubChain

/-- A rank-one-increment positive subchain `C` below `A` ($\Pi(A)$) satisfies
`0 = C 0 ≤ C 1 ≤ ... ≤ C n = A` in the Loewner order and `(C k.succ - C k.castSucc).rank ≤ 1`. -/
@[expose]
def IsPosSubChain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  C 0 = 0 ∧ Monotone C ∧ C (Fin.last n) = A ∧
    ∀ k : Fin n, (C k.succ - C k.castSucc).rank ≤ 1

lemma isPosSubChain_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) :
    IsPosSubChain A C =
      (C 0 = 0 ∧ Monotone C ∧ C (Fin.last n) = A ∧
        ∀ k : Fin n, (C k.succ - C k.castSucc).rank ≤ 1) :=
  rfl

@[grind =] lemma isPosSubChain_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} :
    IsPosSubChain A C ↔
      C 0 = 0 ∧ Monotone C ∧ C (Fin.last n) = A ∧
        ∀ k : Fin n, (C k.succ - C k.castSucc).rank ≤ 1 :=
  Iff.rfl

lemma IsPosSubChain.apply_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) : C 0 = 0 :=
  hC.1

lemma IsPosSubChain.monotone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) : Monotone C :=
  hC.2.1

lemma IsPosSubChain.apply_last {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) :
    C (Fin.last n) = A :=
  hC.2.2.1

lemma IsPosSubChain.rank_sub_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) (k : Fin n) :
    (C k.succ - C k.castSucc).rank ≤ 1 :=
  hC.2.2.2 k

theorem IsPosSubChain.nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) (k : Fin (n + 1)) :
    0 ≤ C k := by
  rw [← hC.apply_zero]
  exact hC.monotone (Fin.zero_le k)

theorem IsPosSubChain.posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) (k : Fin (n + 1)) :
    (C k).PosSemidef :=
  nonneg_iff_posSemidef.mp (hC.nonneg k)

theorem IsPosSubChain.le_last {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) (k : Fin (n + 1)) :
    C k ≤ A := by
  rw [← hC.apply_last]
  exact hC.monotone (Fin.le_last k)

theorem IsPosSubChain.sub_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C)
    {k₁ k₂ : Fin (n + 1)} (hle : k₁ ≤ k₂) : (C k₂ - C k₁).PosSemidef :=
  Matrix.le_iff.mp (hC.monotone hle)

theorem IsPosSubChain.last_sub_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hC : IsPosSubChain A C) (k : Fin (n + 1)) :
    (A - C k).PosSemidef :=
  Matrix.le_iff.mp (hC.le_last k)

end MatrixPosSubChain

end Matrices

/-! ### 6. Hilbert-Space Positive Subchains and Supported Operator Class -/

section HilbertOperators

section HilbertPosSubChain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator subchain `C : Fin (n + 1) → (H →L[ℂ] H)` ($\Phi_n(A)$) satisfies
`0 = C 0 ≤ C 1 ≤ ... ≤ C n = A` in the Loewner order. -/
@[expose]
def IsOpPosSubChain {n : ℕ} (A : H →L[ℂ] H) (C : Fin (n + 1) → (H →L[ℂ] H)) : Prop :=
  C 0 = 0 ∧ Monotone C ∧ C (Fin.last n) = A

lemma isOpPosSubChain_def {n : ℕ} (A : H →L[ℂ] H) (C : Fin (n + 1) → (H →L[ℂ] H)) :
    IsOpPosSubChain A C = (C 0 = 0 ∧ Monotone C ∧ C (Fin.last n) = A) :=
  rfl

@[grind =] lemma isOpPosSubChain_iff {n : ℕ} {A : H →L[ℂ] H} {C : Fin (n + 1) → (H →L[ℂ] H)} :
    IsOpPosSubChain A C ↔ C 0 = 0 ∧ Monotone C ∧ C (Fin.last n) = A :=
  Iff.rfl

lemma IsOpPosSubChain.apply_zero {n : ℕ} {A : H →L[ℂ] H} {C : Fin (n + 1) → (H →L[ℂ] H)}
    (hC : IsOpPosSubChain A C) : C 0 = 0 :=
  hC.1

lemma IsOpPosSubChain.monotone {n : ℕ} {A : H →L[ℂ] H} {C : Fin (n + 1) → (H →L[ℂ] H)}
    (hC : IsOpPosSubChain A C) : Monotone C :=
  hC.2.1

lemma IsOpPosSubChain.apply_last {n : ℕ} {A : H →L[ℂ] H} {C : Fin (n + 1) → (H →L[ℂ] H)}
    (hC : IsOpPosSubChain A C) : C (Fin.last n) = A :=
  hC.2.2

theorem IsOpPosSubChain.nonneg {n : ℕ} {A : H →L[ℂ] H} {C : Fin (n + 1) → (H →L[ℂ] H)}
    (hC : IsOpPosSubChain A C) (k : Fin (n + 1)) : 0 ≤ C k := by
  rw [← hC.apply_zero]
  exact hC.monotone (Fin.zero_le k)

theorem IsOpPosSubChain.le_last {n : ℕ} {A : H →L[ℂ] H} {C : Fin (n + 1) → (H →L[ℂ] H)}
    (hC : IsOpPosSubChain A C) (k : Fin (n + 1)) : C k ≤ A := by
  rw [← hC.apply_last]
  exact hC.monotone (Fin.le_last k)

theorem IsOpPosSubChain.sub_nonneg {n : ℕ} {A : H →L[ℂ] H}
    {C : Fin (n + 1) → (H →L[ℂ] H)} (hC : IsOpPosSubChain A C) (k : Fin (n + 1)) :
    0 ≤ A - C k :=
  _root_.sub_nonneg.mpr (hC.le_last k)

end HilbertPosSubChain

section ProjSupportedSet

/-- The set `projSupportedSet H` ($\mathcal{X}(H)$) of bounded operators `M : H →L[ℂ] H` for which
there exists a nonzero orthogonal projection `P` with `P * M * P = M` and `P ≤ star M * M`. -/
@[expose]
def projSupportedSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Set (H →L[ℂ] H) :=
  {M : H →L[ℂ] H | ∃ P : H →L[ℂ] H, P ≠ 0 ∧ IsStarProjection P ∧
    P * M * P = M ∧ P ≤ star M * M}

lemma projSupportedSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    projSupportedSet H =
      {M : H →L[ℂ] H | ∃ P : H →L[ℂ] H, P ≠ 0 ∧ IsStarProjection P ∧
        P * M * P = M ∧ P ≤ star M * M} :=
  rfl

@[simp, grind =] lemma mem_projSupportedSet_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : H →L[ℂ] H} :
    M ∈ projSupportedSet H ↔
      ∃ P : H →L[ℂ] H, P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ star M * M :=
  Iff.rfl

end ProjSupportedSet

end HilbertOperators

end Papers.arxiv_2307_04463
