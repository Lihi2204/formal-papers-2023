module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Converse Bounds for Differentially Private Secure Multiplication

Formalization of the orthogonalized vector realization, nullvector SNR lemma (Lemma 4.1),
partition converse (Theorem 4.1), repaired main SNR converse (Theorem 2.2), repaired
differential-privacy LMSE converse (Corollary 2.2.2), and the `N = t` benchmark bound
(Remark 2) for `arXiv:2309.16105v1`, all proved under standard Lean axioms without requiring
invertibility or positive definiteness of noise covariances.

## Main declarations

* `eZero`, `CodingScheme.uVec`, `CodingScheme.vVec`, `CodingScheme.converseDelta`:
  orthogonalized `(N + 1)`-dimensional realization via `CFC.sqrt` and error matrix `Δ`.
* `CodingScheme.lem_nullvector_SNR_B`, `CodingScheme.lem_nullvector_SNR_A`,
  `CodingScheme.lem_nullvector_SNR_B_of_posDef`, `CodingScheme.lem_nullvector_SNR_A_of_posDef`:
  Lemma 4.1 (`lem:nullvector_SNR`).
* `CodingScheme.thm_converse_AB`, `CodingScheme.thm_converse_BA`, `CodingScheme.thm_converse`,
  `CodingScheme.thm_converse_of_posDef`: Theorem 4.1 (`thm:converse`).
* `CodingScheme.thm_main_converse_ennreal`, `CodingScheme.thm_main_converse`:
  repaired Theorem 2.2 (`thm:main_converse`, with `t ≤ N` and `N ≤ 2 * t`).
* `CodingScheme.mmseQuad_subNoiseCovR_ge_of_isTNodeDP`,
  `CodingScheme.privSNRENNReal_le_of_isTNodeDP`, `CodingScheme.cor_converse_of_eq_sq`,
  `CodingScheme.cor_converse_rademacher`, `CodingScheme.cor_converse`:
  repaired Corollary 2.2.2 (`cor:converse`).
* `CodingScheme.remark2_accSNRENNReal_le`, `CodingScheme.remark2_lmse_ge_ennreal`,
  `CodingScheme.remark2_of_posDef`, `CodingScheme.remark2_dp_lmse_ge`:
  Remark 2 (`N = t`).

## Source correspondence

* `converse.tex`: Section 4 (`app:converse`, L1-130).
* `model.tex`: Remark 2 (L215-225), Theorem 2.2 (L232-236),
  and Corollary 2.2.2 (L240-245).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2309_16105

/-! ### 1. Orthogonalized Vector Realization and Frobenius Identity -/

section VectorRealization

variable {N : ℕ}

/-- First standard basis vector `(1, 0, ..., 0)` in `EuclideanSpace ℝ (Fin (N + 1))`. -/
noncomputable def eZero (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun _ : Fin N ↦ (0 : ℝ)))

lemma eZero_def (N : ℕ) :
    eZero N = WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun _ : Fin N ↦ (0 : ℝ))) := by rfl

@[simp] lemma eZero_zero (N : ℕ) : eZero N 0 = 1 := by simp [eZero_def]
@[simp] lemma eZero_succ (N : ℕ) (j : Fin N) : eZero N (Fin.succ j) = 0 := by simp [eZero_def]

lemma inner_eZero_right (x : EuclideanSpace ℝ (Fin (N + 1))) : ⟪x, eZero N⟫_ℝ = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]; simp [RCLike.inner_apply]

/-- Orthogonalized encoding vector `vᵢ ∈ ℝ^{N + 1}` for `Ãᵢ = aᵢ A + R̃ᵢ` (`converse.tex:5-8`),
realized via `CFC.sqrt C.noiseCovR`. -/
noncomputable def CodingScheme.uVec (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons (C.a i * Real.sqrt η) (fun j : Fin N ↦ (CFC.sqrt C.noiseCovR) i j))

/-- Orthogonalized encoding vector `wᵢ ∈ ℝ^{N + 1}` for `B̃ᵢ = bᵢ B + S̃ᵢ` (`converse.tex:6-8`),
realized via `CFC.sqrt C.noiseCovS`. -/
noncomputable def CodingScheme.vVec (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cons (C.b i * Real.sqrt η) (fun j : Fin N ↦ (CFC.sqrt C.noiseCovS) i j))

lemma CodingScheme.uVec_def (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    C.uVec η i =
      WithLp.toLp 2 (Fin.cons (C.a i * Real.sqrt η)
        (fun j : Fin N ↦ (CFC.sqrt C.noiseCovR) i j)) := by rfl

lemma CodingScheme.vVec_def (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    C.vVec η i =
      WithLp.toLp 2 (Fin.cons (C.b i * Real.sqrt η)
        (fun j : Fin N ↦ (CFC.sqrt C.noiseCovS) i j)) := by rfl

@[simp] lemma CodingScheme.uVec_zero (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    C.uVec η i 0 = C.a i * Real.sqrt η := by simp [CodingScheme.uVec_def]

@[simp] lemma CodingScheme.uVec_succ (C : CodingScheme N) (η : ℝ) (i j : Fin N) :
    C.uVec η i (Fin.succ j) = (CFC.sqrt C.noiseCovR) i j := by simp [CodingScheme.uVec_def]

@[simp] lemma CodingScheme.vVec_zero (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    C.vVec η i 0 = C.b i * Real.sqrt η := by simp [CodingScheme.vVec_def]

@[simp] lemma CodingScheme.vVec_succ (C : CodingScheme N) (η : ℝ) (i j : Fin N) :
    C.vVec η i (Fin.succ j) = (CFC.sqrt C.noiseCovS) i j := by simp [CodingScheme.vVec_def]

private def swapScheme (C : CodingScheme N) : CodingScheme N :=
  ⟨C.μS, C.μR, C.b, C.a, C.w, C.w₀, C.isProbS, C.isProbR⟩

private lemma swapScheme_hasFiniteSecondMoment {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) : (swapScheme C).HasFiniteSecondMoment := by
  rw [CodingScheme.hasFiniteSecondMoment_iff] at hSm ⊢; exact ⟨hSm.2, hSm.1⟩

private lemma swapScheme_isZeroMean {C : CodingScheme N} (hZm : C.IsZeroMean) :
    (swapScheme C).IsZeroMean := by
  rw [CodingScheme.isZeroMean_iff] at hZm ⊢; exact ⟨hZm.2, hZm.1⟩

private lemma swapScheme_isTNodeDP {C : CodingScheme N} {t : ℕ} {ε : ℝ}
    (hDP : IsTNodeDP C t ε) : IsTNodeDP (swapScheme C) t ε := by
  rcases (isTNodeDP_iff C t ε).mp hDP with ⟨hε, hT⟩
  rw [isTNodeDP_iff]
  refine ⟨hε, fun T hcard ↦ ⟨?_, ?_⟩⟩
  · have hA (x : ℝ) : (swapScheme C).viewA T x = C.viewB T x := by
      rw [CodingScheme.viewA_def, CodingScheme.viewB_def]; rfl
    simpa [hA] using (hT T hcard).2
  · have hB (y : ℝ) : (swapScheme C).viewB T y = C.viewA T y := by
      rw [CodingScheme.viewB_def, CodingScheme.viewA_def]; rfl
    simpa [hB] using (hT T hcard).1

private lemma swapScheme_noiseCovR (C : CodingScheme N) :
    (swapScheme C).noiseCovR = C.noiseCovS := by ext i j; simp [swapScheme]

private lemma swapScheme_noiseCovS (C : CodingScheme N) :
    (swapScheme C).noiseCovS = C.noiseCovR := by ext i j; simp [swapScheme]

private lemma swapScheme_subNoiseCovR (C : CodingScheme N) (T : Finset (Fin N)) :
    (swapScheme C).subNoiseCovR T = C.subNoiseCovS T := by ext i j; simp [swapScheme]

private lemma swapScheme_subNoiseCovS (C : CodingScheme N) (T : Finset (Fin N)) :
    (swapScheme C).subNoiseCovS T = C.subNoiseCovR T := by ext i j; simp [swapScheme]

private lemma swapScheme_uVec (C : CodingScheme N) (η : ℝ) (i : Fin N) :
    (swapScheme C).uVec η i = C.vVec η i := by
  rw [CodingScheme.uVec_def, CodingScheme.vVec_def, swapScheme_noiseCovR]; rfl

private lemma swapScheme_privSNRA (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    (swapScheme C).privSNRA T η = C.privSNRB T η := by
  have hsig : (swapScheme C).subSigCovA T η = C.subSigCovB T η := by ext i j; simp [swapScheme]
  rw [CodingScheme.privSNRA_def, CodingScheme.privSNRB_def, hsig, swapScheme_subNoiseCovR]

private lemma swapScheme_privSNRAENNReal (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    (swapScheme C).privSNRAENNReal T η = C.privSNRBENNReal T η := by
  rw [CodingScheme.privSNRAENNReal_def, CodingScheme.privSNRBENNReal_def,
    swapScheme_subNoiseCovR]; rfl

private lemma swapScheme_privSNRBENNReal (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    (swapScheme C).privSNRBENNReal T η = C.privSNRAENNReal T η := by
  rw [CodingScheme.privSNRBENNReal_def, CodingScheme.privSNRAENNReal_def,
    swapScheme_subNoiseCovS]; rfl

private lemma swapScheme_accSNRENNReal (C : CodingScheme N) (η : ℝ) :
    (swapScheme C).accSNRENNReal η = C.accSNRENNReal η := by
  have hcov : (swapScheme C).accNoiseCov η = C.accNoiseCov η := by
    ext i j
    rw [CodingScheme.accNoiseCov_apply, CodingScheme.accNoiseCov_apply,
      swapScheme_noiseCovR, swapScheme_noiseCovS]
    dsimp only [swapScheme]; ring
  rw [CodingScheme.accSNRENNReal_def, CodingScheme.accSNRENNReal_def, hcov]
  rw [show (fun i : Fin N ↦ (swapScheme C).a i * (swapScheme C).b i) =
    fun i : Fin N ↦ C.a i * C.b i from funext fun i ↦ mul_comm _ _]

private lemma sum_sqrt_mul_sqrt_eq {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef)
    (i j : Fin N) : ∑ k : Fin N, (CFC.sqrt K) i k * (CFC.sqrt K) j k = K i j := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using
    congrFun (congrFun hK.sqrt_mul_transpose_sqrt i) j

private lemma sum_sq_weighted_sqrt {ι : Type*} [Fintype ι] {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (f : ι → Fin N) (c : ι → ℝ) :
    ∑ k : Fin N, (∑ i : ι, c i * (CFC.sqrt K) (f i) k) ^ 2 =
      ∑ i : ι, ∑ j : ι, c i * c j * K (f i) (f j) := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : ∑ k : Fin N, c i * (CFC.sqrt K) (f i) k * (c j * (CFC.sqrt K) (f j) k) =
      c i * c j * ∑ k : Fin N, (CFC.sqrt K) (f i) k * (CFC.sqrt K) (f j) k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfac, sum_sqrt_mul_sqrt_eq hK (f i) (f j)]

private lemma norm_sq_euclidean (x : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖x‖ ^ 2 = ∑ k : Fin (N + 1), (x k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Gram identity for `C.uVec η`: `⟪uᵢ, uⱼ⟫ = η aᵢ aⱼ + (K^R)ᵢⱼ`. -/
theorem CodingScheme.inner_uVec {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 ≤ η) (i j : Fin N) :
    ⟪C.uVec η i, C.uVec η j⟫_ℝ = η * (C.a i * C.a j) + C.noiseCovR i j := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial, uVec_zero, uVec_succ]
  have h1 : C.a j * Real.sqrt η * (C.a i * Real.sqrt η) = η * (C.a i * C.a j) := by
    rw [show C.a j * Real.sqrt η * (C.a i * Real.sqrt η) =
      (Real.sqrt η * Real.sqrt η) * (C.a i * C.a j) by ring, Real.mul_self_sqrt hη]
  have h2 : ∑ k : Fin N, (CFC.sqrt C.noiseCovR) j k * (CFC.sqrt C.noiseCovR) i k =
      C.noiseCovR i j := by
    rw [show (∑ k : Fin N, (CFC.sqrt C.noiseCovR) j k * (CFC.sqrt C.noiseCovR) i k) =
        ∑ k : Fin N, (CFC.sqrt C.noiseCovR) i k * (CFC.sqrt C.noiseCovR) j k from
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _,
      sum_sqrt_mul_sqrt_eq (C.posSemidef_noiseCovR hSm) i j]
  rw [h1, h2]

/-- Gram identity for `C.vVec η`: `⟪vᵢ, vⱼ⟫ = η bᵢ bⱼ + (K^S)ᵢⱼ`. -/
theorem CodingScheme.inner_vVec {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 ≤ η) (i j : Fin N) :
    ⟪C.vVec η i, C.vVec η j⟫_ℝ = η * (C.b i * C.b j) + C.noiseCovS i j := by
  have h := (swapScheme C).inner_uVec (swapScheme_hasFiniteSecondMoment hSm) hη i j
  rwa [swapScheme_uVec, swapScheme_uVec, swapScheme_noiseCovR] at h

/-- Norm-squared identity connecting linear combinations of `uVec` to the MMSE quadratic form. -/
theorem CodingScheme.norm_sq_sum_uVec_sub {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 ≤ η) (T : Finset (Fin N)) (β : T → ℝ) :
    ‖(∑ i : T, β i • C.uVec η i.1) - Real.sqrt η • eZero N‖ ^ 2 =
      (β ⬝ᵥ (fun i : T ↦ C.a i.1) - 1) ^ 2 * η + β ⬝ᵥ (C.subNoiseCovR T *ᵥ β) := by
  rw [norm_sq_euclidean, Fin.sum_univ_succ]
  have h0 : (((∑ i : T, β i • C.uVec η i.1) - Real.sqrt η • eZero N) 0) ^ 2 =
      (β ⬝ᵥ (fun i : T ↦ C.a i.1) - 1) ^ 2 * η := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eZero_zero, mul_one]
    have hsum0 : (∑ i : T, β i • C.uVec η i.1) 0 = (∑ i : T, β i * C.a i.1) * Real.sqrt η := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, uVec_zero]; ring
    rw [hsum0, show ((∑ i : T, β i * C.a i.1) * Real.sqrt η - Real.sqrt η) ^ 2 =
      ((∑ i : T, β i * C.a i.1) - 1) ^ 2 * (Real.sqrt η) ^ 2 by ring, Real.sq_sqrt hη]; rfl
  have hsucc : ∑ k : Fin N,
      (((∑ i : T, β i • C.uVec η i.1) - Real.sqrt η • eZero N) (Fin.succ k)) ^ 2 =
      β ⬝ᵥ (C.subNoiseCovR T *ᵥ β) := by
    have hcoord (k : Fin N) :
        ((∑ i : T, β i • C.uVec η i.1) - Real.sqrt η • eZero N) (Fin.succ k) =
          ∑ i : T, β i * (CFC.sqrt C.noiseCovR) i.1 k := by
      rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        eZero_succ, mul_zero, sub_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply]
    simp_rw [hcoord]
    rw [sum_sq_weighted_sqrt (C.posSemidef_noiseCovR hSm) Subtype.val β]
    simp only [dotProduct, Matrix.mulVec, CodingScheme.subNoiseCovR_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h0, hsucc]

/-- Norm-squared identity connecting linear combinations of `vVec` to the MMSE quadratic form. -/
theorem CodingScheme.norm_sq_sum_vVec_sub {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 ≤ η) (T : Finset (Fin N)) (β : T → ℝ) :
    ‖(∑ i : T, β i • C.vVec η i.1) - Real.sqrt η • eZero N‖ ^ 2 =
      (β ⬝ᵥ (fun i : T ↦ C.b i.1) - 1) ^ 2 * η + β ⬝ᵥ (C.subNoiseCovS T *ᵥ β) := by
  have h := (swapScheme C).norm_sq_sum_uVec_sub (swapScheme_hasFiniteSecondMoment hSm) hη T β
  simp_rw [swapScheme_uVec, swapScheme_subNoiseCovR] at h
  exact h

private lemma mul_mmseQuad_le_norm_sq_sum_uVec_sub {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η) (T : Finset (Fin N))
    (α : ℝ) (β : T → ℝ) :
    α ^ 2 * mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η ≤
      ‖(∑ i : T, β i • C.uVec η i.1) - (α * Real.sqrt η) • eZero N‖ ^ 2 := by
  by_cases hα : α = 0
  · subst hα; simp
  · let β' : T → ℝ := fun i ↦ α⁻¹ * β i
    have heq : (∑ i : T, β i • C.uVec η i.1) - (α * Real.sqrt η) • eZero N =
        α • ((∑ i : T, β' i • C.uVec η i.1) - Real.sqrt η • eZero N) := by
      rw [smul_sub, Finset.smul_sum, smul_smul]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; dsimp only [β']; rw [mul_inv_cancel_left₀ hα]
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, C.norm_sq_sum_uVec_sub hSm hη T β']
    exact mul_le_mul_of_nonneg_left
      (mmseQuad_le _ hη (C.posSemidef_subNoiseCovR hSm T) β') (sq_nonneg α)

/-- Error matrix `Δ = ∑ i, wᵢ uᵢ vᵢᵀ - η E₀₀` (`converse.tex:16`). -/
noncomputable def CodingScheme.converseDelta (C : CodingScheme N) (η : ℝ) (w : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (∑ i : Fin N, w i • Matrix.vecMulVec (C.uVec η i).ofLp (C.vVec η i).ofLp) -
    η • Matrix.single (0 : Fin (N + 1)) (0 : Fin (N + 1)) (1 : ℝ)

lemma CodingScheme.converseDelta_def (C : CodingScheme N) (η : ℝ) (w : Fin N → ℝ) :
    C.converseDelta η w =
      (∑ i : Fin N, w i • Matrix.vecMulVec (C.uVec η i).ofLp (C.vVec η i).ofLp) -
        η • Matrix.single (0 : Fin (N + 1)) (0 : Fin (N + 1)) (1 : ℝ) := by rfl

lemma CodingScheme.converseDelta_apply (C : CodingScheme N) (η : ℝ) (w : Fin N → ℝ)
    (p q : Fin (N + 1)) :
    C.converseDelta η w p q =
      (∑ i : Fin N, w i * (C.uVec η i p * C.vVec η i q)) -
        if p = 0 ∧ q = 0 then η else 0 := by
  rw [CodingScheme.converseDelta_def]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Matrix.single_apply]
  congr 1
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(0 = p ∧ 0 = q) := fun ⟨hp, hq⟩ ↦ h ⟨hp.symm, hq.symm⟩
    simp [h, h']

/-- Frobenius norm identity (`converse.tex:18`): `‖Δ‖_F²` equals the accuracy MMSE quadratic form
evaluated at `w`. -/
theorem CodingScheme.frobenius_sq_converseDelta {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η) (w : Fin N → ℝ) :
    ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (C.converseDelta η w p q) ^ 2 =
      (w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 * η ^ 2 + w ⬝ᵥ (C.accNoiseCov η *ᵥ w) := by
  have hR := C.posSemidef_noiseCovR hSm
  have hS := C.posSemidef_noiseCovS hSm
  rw [Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]
  have h00 : (C.converseDelta η w 0 0) ^ 2 = (w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 * η ^ 2 := by
    rw [C.converseDelta_apply]; simp only [and_self, ↓reduceIte, uVec_zero, vVec_zero]
    have hsum : ∑ i : Fin N, w i * (C.a i * Real.sqrt η * (C.b i * Real.sqrt η)) =
        (∑ i : Fin N, w i * (C.a i * C.b i)) * η := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show w i * (C.a i * Real.sqrt η * (C.b i * Real.sqrt η)) =
        w i * (C.a i * C.b i) * (Real.sqrt η * Real.sqrt η) by ring, Real.mul_self_sqrt hη]
    rw [hsum]; dsimp only [dotProduct]; ring
  have h0s : ∑ q : Fin N, (C.converseDelta η w 0 (Fin.succ q)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * (η * (C.a i * C.a j) * C.noiseCovS i j) := by
    have hpt (q : Fin N) : C.converseDelta η w 0 (Fin.succ q) =
        ∑ i : Fin N, (w i * C.a i * Real.sqrt η) * (CFC.sqrt C.noiseCovS) i q := by
      rw [C.converseDelta_apply]
      simp only [Fin.succ_ne_zero, and_false, ↓reduceIte, sub_zero, uVec_zero, vVec_succ]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpt]; rw [sum_sq_weighted_sqrt hS (fun i ↦ i)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show w i * C.a i * Real.sqrt η * (w j * C.a j * Real.sqrt η) * C.noiseCovS i j =
      w i * w j * ((Real.sqrt η * Real.sqrt η) * (C.a i * C.a j) * C.noiseCovS i j) by ring,
      Real.mul_self_sqrt hη]
  have hs0 : ∑ p : Fin N, (C.converseDelta η w (Fin.succ p) 0) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * (η * (C.b i * C.b j) * C.noiseCovR i j) := by
    have hpt (p : Fin N) : C.converseDelta η w (Fin.succ p) 0 =
        ∑ i : Fin N, (w i * C.b i * Real.sqrt η) * (CFC.sqrt C.noiseCovR) i p := by
      rw [C.converseDelta_apply]
      simp only [Fin.succ_ne_zero, false_and, ↓reduceIte, sub_zero, uVec_succ, vVec_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpt]; rw [sum_sq_weighted_sqrt hR (fun i ↦ i)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show w i * C.b i * Real.sqrt η * (w j * C.b j * Real.sqrt η) * C.noiseCovR i j =
      w i * w j * ((Real.sqrt η * Real.sqrt η) * (C.b i * C.b j) * C.noiseCovR i j) by ring,
      Real.mul_self_sqrt hη]
  have hss : ∑ p : Fin N, ∑ q : Fin N, (C.converseDelta η w (Fin.succ p) (Fin.succ q)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * (C.noiseCovR i j * C.noiseCovS i j) := by
    have hpt (p q : Fin N) : C.converseDelta η w (Fin.succ p) (Fin.succ q) =
        ∑ i : Fin N, (w i * (CFC.sqrt C.noiseCovR) i p) * (CFC.sqrt C.noiseCovS) i q := by
      rw [C.converseDelta_apply]
      simp only [Fin.succ_ne_zero, and_self, ↓reduceIte, sub_zero, uVec_succ, vVec_succ]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hinner (p : Fin N) :
        ∑ q : Fin N, (C.converseDelta η w (Fin.succ p) (Fin.succ q)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          w i * (CFC.sqrt C.noiseCovR) i p * (w j * (CFC.sqrt C.noiseCovR) j p) *
            C.noiseCovS i j := by
      simp_rw [hpt]; exact sum_sq_weighted_sqrt hS id _
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : ∑ p : Fin N,
        w i * (CFC.sqrt C.noiseCovR) i p * (w j * (CFC.sqrt C.noiseCovR) j p) * C.noiseCovS i j =
        w i * w j * ((∑ p : Fin N, (CFC.sqrt C.noiseCovR) i p * (CFC.sqrt C.noiseCovR) j p) *
          C.noiseCovS i j) := by
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfac, sum_sqrt_mul_sqrt_eq hR i j]
  rw [Finset.sum_add_distrib, h00, h0s, hs0, hss]
  have hquad :
      (∑ i : Fin N, ∑ j : Fin N, w i * w j * (η * (C.a i * C.a j) * C.noiseCovS i j)) +
        ((∑ i : Fin N, ∑ j : Fin N, w i * w j * (η * (C.b i * C.b j) * C.noiseCovR i j)) +
          (∑ i : Fin N, ∑ j : Fin N, w i * w j * (C.noiseCovR i j * C.noiseCovS i j))) =
      w ⬝ᵥ (C.accNoiseCov η *ᵥ w) := by
    simp only [← Finset.sum_add_distrib, dotProduct, Matrix.mulVec, CodingScheme.accNoiseCov_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Frobenius operator-norm bound (`converse.tex:98-101`): `‖Δ λ‖₂² ≤ ‖Δ‖_F² ‖λ‖₂²`. -/
theorem CodingScheme.norm_sq_mulVec_converseDelta_le (C : CodingScheme N) (η : ℝ)
    (w : Fin N → ℝ) (lam : EuclideanSpace ℝ (Fin (N + 1))) :
    ∑ p : Fin (N + 1), (C.converseDelta η w *ᵥ lam.ofLp) p ^ 2 ≤
      (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (C.converseDelta η w p q) ^ 2) * ‖lam‖ ^ 2 := by
  rw [norm_sq_euclidean, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q ↦ C.converseDelta η w p q) (fun q ↦ lam q)

end VectorRealization

/-! ### 2. Nullvector SNR Lemma (Lemma 4.1) -/

section NullvectorLemma

variable {N : ℕ}

private lemma lem_nullvector_SNR_A_core {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) :
    ∃ θ : EuclideanSpace ℝ (Fin (N + 1)),
      θ ≠ 0 ∧ (∀ i ∈ T, ⟪θ, C.uVec η i⟫_ℝ = 0) ∧
        (1 + C.privSNRAENNReal T η)⁻¹ ≤ ENNReal.ofReal (θ 0 ^ 2 / ‖θ‖ ^ 2) := by
  let L : (T → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    Fintype.linearCombination ℝ fun i : T ↦ C.uVec η i.1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) := LinearMap.range L
  have hW_span : W = Submodule.span ℝ (Set.range fun i : T ↦ C.uVec η i.1) := by
    dsimp only [W, L]; rw [Fintype.range_linearCombination]
  have hfin_W : Module.finrank ℝ W ≤ T.card := by
    calc Module.finrank ℝ W ≤ Module.finrank ℝ (T → ℝ) := LinearMap.finrank_range_le L
      _ = T.card := by simp
  have hT_le : T.card ≤ N := by simpa using Finset.card_le_univ T
  have hWperp_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum; omega
  let wBar : EuclideanSpace ℝ (Fin (N + 1)) := W.starProjection (eZero N)
  let θ₀ : EuclideanSpace ℝ (Fin (N + 1)) := eZero N - wBar
  have hwBar_mem : wBar ∈ W := by
    dsimp only [wBar]; rw [W.starProjection_apply]; exact (W.orthogonalProjectionOnto (eZero N)).2
  have hθ₀_mem : θ₀ ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (eZero N)
  have hortho (x : EuclideanSpace ℝ (Fin (N + 1))) (hx : x ∈ Wᗮ) :
      ∀ i ∈ T, ⟪x, C.uVec η i⟫_ℝ = 0 := fun i hi ↦ by
    have hmem : C.uVec η i ∈ W := by rw [hW_span]; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hmem hx
  by_cases hθ₀ : θ₀ = 0
  · have he0_mem : eZero N ∈ W := by rwa [sub_eq_zero.mp hθ₀]
    rcases LinearMap.mem_range.mp he0_mem with ⟨β, hβ⟩
    rw [Fintype.linearCombination_apply] at hβ
    have hmm_zero : mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η = 0 := by
      apply le_antisymm _ (mmseQuad_nonneg hη.le (C.posSemidef_subNoiseCovR hSm T))
      have hle := mmseQuad_le (fun i : T ↦ C.a i.1) hη.le (C.posSemidef_subNoiseCovR hSm T)
        (fun i ↦ Real.sqrt η * β i)
      have hsum : (∑ i : T, (Real.sqrt η * β i) • C.uVec η i.1) = Real.sqrt η • eZero N := by
        rw [← hβ, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
      rw [← C.norm_sq_sum_uVec_sub hSm hη.le T, hsum, sub_self, norm_zero, zero_pow two_ne_zero]
        at hle
      exact hle
    obtain ⟨θ, hθ_mem, hθ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWperp_ne
    refine ⟨θ, hθ_ne, hortho θ hθ_mem, ?_⟩
    rw [CodingScheme.privSNRAENNReal_def,
      one_add_snrENNReal_inv _ hη (C.posSemidef_subNoiseCovR hSm T), hmm_zero, zero_div,
      ENNReal.ofReal_zero]
    exact zero_le
  · refine ⟨θ₀, hθ₀, hortho θ₀ hθ₀_mem, ?_⟩
    have hinner : ⟪θ₀, eZero N⟫_ℝ = ‖θ₀‖ ^ 2 := by
      have hwθ : ⟪θ₀, wBar⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hwBar_mem hθ₀_mem
      calc ⟪θ₀, eZero N⟫_ℝ = ⟪θ₀, wBar + θ₀⟫_ℝ := by simp [θ₀]
        _ = ⟪θ₀, wBar⟫_ℝ + ⟪θ₀, θ₀⟫_ℝ := inner_add_right _ _ _
        _ = ‖θ₀‖ ^ 2 := by rw [hwθ, zero_add, real_inner_self_eq_norm_sq]
    have hnorm_pos : 0 < ‖θ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ₀)
    have hratio : θ₀ 0 ^ 2 / ‖θ₀‖ ^ 2 = ‖θ₀‖ ^ 2 := by
      rw [← inner_eZero_right θ₀, hinner, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
    rcases LinearMap.mem_range.mp hwBar_mem with ⟨β, hβ⟩
    rw [Fintype.linearCombination_apply] at hβ
    have hmm_le : mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η ≤ η * ‖θ₀‖ ^ 2 := by
      have hle := mmseQuad_le (fun i : T ↦ C.a i.1) hη.le (C.posSemidef_subNoiseCovR hSm T)
        (fun i ↦ Real.sqrt η * β i)
      have hvec : (∑ i : T, (Real.sqrt η * β i) • C.uVec η i.1) - Real.sqrt η • eZero N =
          -(Real.sqrt η • θ₀) := by
        have hsum : (∑ i : T, (Real.sqrt η * β i) • C.uVec η i.1) = Real.sqrt η • wBar := by
          rw [← hβ, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
        rw [hsum]; dsimp only [θ₀]; rw [smul_sub, neg_sub]
      rw [← C.norm_sq_sum_uVec_sub hSm hη.le T, hvec, norm_neg, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, Real.sq_sqrt hη.le] at hle
      exact hle
    rw [CodingScheme.privSNRAENNReal_def,
      one_add_snrENNReal_inv _ hη (C.posSemidef_subNoiseCovR hSm T), hratio]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hη).mpr (by linarith))

/-- **Lemma 4.1 (`lem:nullvector_SNR`, `converse.tex:32-47`, B-side, general PSD)**. -/
theorem CodingScheme.lem_nullvector_SNR_B {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) :
    ∃ lam : EuclideanSpace ℝ (Fin (N + 1)),
      lam ≠ 0 ∧ (∀ i ∈ T, ⟪lam, C.vVec η i⟫_ℝ = 0) ∧
        (1 + C.privSNRBENNReal T η)⁻¹ ≤ ENNReal.ofReal (lam 0 ^ 2 / ‖lam‖ ^ 2) := by
  simpa [swapScheme_uVec, swapScheme_privSNRAENNReal] using
    lem_nullvector_SNR_A_core (swapScheme_hasFiniteSecondMoment hSm) hη T

/-- **Lemma 4.1 (`lem:nullvector_SNR`, `converse.tex:40-47`, A-side, general PSD)**. -/
theorem CodingScheme.lem_nullvector_SNR_A {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) :
    ∃ θ : EuclideanSpace ℝ (Fin (N + 1)),
      θ ≠ 0 ∧ (∀ i ∈ T, ⟪θ, C.uVec η i⟫_ℝ = 0) ∧
        (1 + C.privSNRAENNReal T η)⁻¹ ≤ ENNReal.ofReal (θ 0 ^ 2 / ‖θ‖ ^ 2) :=
  lem_nullvector_SNR_A_core hSm hη T

private lemma one_add_privSNRAENNReal_eq_of_posDef {C : CodingScheme N} (T : Finset (Fin N))
    {η : ℝ} (hη : 0 < η) (hPos : (C.subNoiseCovR T).PosDef) :
    1 + C.privSNRAENNReal T η = ENNReal.ofReal (1 + C.privSNRA T η) ∧ 0 ≤ C.privSNRA T η := by
  have hK1 : C.subSigCovA T η + C.subNoiseCovR T =
      C.subNoiseCovR T + η • Matrix.vecMulVec (fun i : T ↦ C.a i.1) (fun i : T ↦ C.a i.1) := by
    ext i j; simp [Matrix.vecMulVec_apply, add_comm]
  have hnn : 0 ≤ C.privSNRA T η := by
    rw [CodingScheme.privSNRA_def, hK1, snr_posDef_eq hPos]
    exact mul_nonneg hη.le (hPos.inv.posSemidef.dotProduct_mulVec_nonneg _)
  have heq : 1 + C.privSNRAENNReal T η = ENNReal.ofReal (1 + C.privSNRA T η) := by
    rw [CodingScheme.privSNRAENNReal_def, one_add_snrENNReal _ hη hPos.posSemidef,
      onePlusSnrENNReal_eq_ofReal_det_div _ hPos hη, CodingScheme.privSNRA_def, hK1]
    congr 1; ring
  exact ⟨heq, hnn⟩

private lemma one_add_privSNRBENNReal_eq_of_posDef {C : CodingScheme N} (T : Finset (Fin N))
    {η : ℝ} (hη : 0 < η) (hPos : (C.subNoiseCovS T).PosDef) :
    1 + C.privSNRBENNReal T η = ENNReal.ofReal (1 + C.privSNRB T η) ∧ 0 ≤ C.privSNRB T η := by
  have h := one_add_privSNRAENNReal_eq_of_posDef (C := swapScheme C) T hη
    (by rwa [swapScheme_subNoiseCovR])
  rwa [swapScheme_privSNRAENNReal, swapScheme_privSNRA] at h

/-- **Lemma 4.1 (`lem:nullvector_SNR`, B-side, determinant-ratio form under `PosDef`)**. -/
theorem CodingScheme.lem_nullvector_SNR_B_of_posDef {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 < η) (T : Finset (Fin N))
    (hPos : (C.subNoiseCovS T).PosDef) :
    ∃ lam : EuclideanSpace ℝ (Fin (N + 1)),
      lam ≠ 0 ∧ (∀ i ∈ T, ⟪lam, C.vVec η i⟫_ℝ = 0) ∧
        (1 + C.privSNRB T η)⁻¹ ≤ lam 0 ^ 2 / ‖lam‖ ^ 2 := by
  obtain ⟨lam, hne, hortho, hle⟩ := C.lem_nullvector_SNR_B hSm hη T
  obtain ⟨heq, hnn⟩ := one_add_privSNRBENNReal_eq_of_posDef T hη hPos
  rw [heq, ← ENNReal.ofReal_inv_of_pos (by linarith)] at hle
  exact ⟨lam, hne, hortho,
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _) (sq_nonneg _))).mp hle⟩

/-- **Lemma 4.1 (`lem:nullvector_SNR`, A-side, determinant-ratio form under `PosDef`)**. -/
theorem CodingScheme.lem_nullvector_SNR_A_of_posDef {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 < η) (T : Finset (Fin N))
    (hPos : (C.subNoiseCovR T).PosDef) :
    ∃ θ : EuclideanSpace ℝ (Fin (N + 1)),
      θ ≠ 0 ∧ (∀ i ∈ T, ⟪θ, C.uVec η i⟫_ℝ = 0) ∧
        (1 + C.privSNRA T η)⁻¹ ≤ θ 0 ^ 2 / ‖θ‖ ^ 2 := by
  obtain ⟨θ, hne, hortho, hle⟩ := C.lem_nullvector_SNR_A hSm hη T
  obtain ⟨heq, hnn⟩ := one_add_privSNRAENNReal_eq_of_posDef T hη hPos
  rw [heq, ← ENNReal.ofReal_inv_of_pos (by linarith)] at hle
  exact ⟨θ, hne, hortho,
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _) (sq_nonneg _))).mp hle⟩

end NullvectorLemma

/-! ### 3. Partition Converse (Theorem 4.1) and Repaired Main Converse (Theorem 2.2) -/

section MainConverse

variable {N : ℕ}

/-- Monotonicity of `privSNRAENNReal` under subset inclusion. -/
theorem CodingScheme.privSNRAENNReal_mono {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) {S₁ S₂ : Finset (Fin N)} (hS : S₁ ⊆ S₂) :
    C.privSNRAENNReal S₁ η ≤ C.privSNRAENNReal S₂ η := by
  have hmm : mmseQuad (fun i : S₂ ↦ C.a i.1) (C.subNoiseCovR S₂) η ≤
      mmseQuad (fun i : S₁ ↦ C.a i.1) (C.subNoiseCovR S₁) η := by
    rw [mmseQuad_def (fun i : S₁ ↦ C.a i.1)]
    refine le_csInf ⟨η, 0, by simp⟩ ?_
    rintro v ⟨w₁, rfl⟩
    let wExt : Fin N → ℝ := fun i ↦ if h : i ∈ S₁ then w₁ ⟨i, h⟩ else 0
    let w₂ : S₂ → ℝ := fun i ↦ wExt i.1
    have hsum_ext (g : Fin N → ℝ) : ∑ i : S₂, w₂ i * g i.1 = ∑ i : S₁, w₁ i * g i.1 := by
      calc ∑ i : S₂, w₂ i * g i.1
          = ∑ i ∈ S₂, wExt i * g i := Finset.sum_coe_sort S₂ (fun i ↦ wExt i * g i)
        _ = ∑ i ∈ S₁, wExt i * g i :=
            (Finset.sum_subset hS fun i _ hi ↦ by simp [wExt, hi]).symm
        _ = ∑ i : S₁, wExt i.1 * g i.1 := (Finset.sum_coe_sort S₁ (fun i ↦ wExt i * g i)).symm
        _ = ∑ i : S₁, w₁ i * g i.1 := Finset.sum_congr rfl fun i _ ↦ by simp [wExt, i.2]
    have hdot : w₂ ⬝ᵥ (fun i : S₂ ↦ C.a i.1) = w₁ ⬝ᵥ (fun i : S₁ ↦ C.a i.1) := hsum_ext C.a
    have hquad : w₂ ⬝ᵥ (C.subNoiseCovR S₂ *ᵥ w₂) = w₁ ⬝ᵥ (C.subNoiseCovR S₁ *ᵥ w₁) := by
      simp only [dotProduct, Matrix.mulVec, CodingScheme.subNoiseCovR_apply]
      have hinner (i : Fin N) :
          ∑ j : S₂, C.noiseCovR i j.1 * w₂ j = ∑ j : S₁, C.noiseCovR i j.1 * w₁ j := by
        simpa [mul_comm] using hsum_ext (fun j ↦ C.noiseCovR i j)
      simp_rw [hinner]
      exact hsum_ext (fun i ↦ ∑ j : S₁, C.noiseCovR i j.1 * w₁ j)
    simpa [hdot, hquad] using
      mmseQuad_le (fun i : S₂ ↦ C.a i.1) hη.le (C.posSemidef_subNoiseCovR hSm S₂) w₂
  have hinv : (1 + C.privSNRAENNReal S₂ η)⁻¹ ≤ (1 + C.privSNRAENNReal S₁ η)⁻¹ := by
    rw [CodingScheme.privSNRAENNReal_def, CodingScheme.privSNRAENNReal_def,
      one_add_snrENNReal_inv _ hη (C.posSemidef_subNoiseCovR hSm S₂),
      one_add_snrENNReal_inv _ hη (C.posSemidef_subNoiseCovR hSm S₁)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmm hη.le)
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (ENNReal.inv_le_inv.mp hinv)

/-- Monotonicity of `privSNRBENNReal` under subset inclusion. -/
theorem CodingScheme.privSNRBENNReal_mono {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) {S₁ S₂ : Finset (Fin N)} (hS : S₁ ⊆ S₂) :
    C.privSNRBENNReal S₁ η ≤ C.privSNRBENNReal S₂ η := by
  simpa [swapScheme_privSNRAENNReal] using
    (swapScheme C).privSNRAENNReal_mono (swapScheme_hasFiniteSecondMoment hSm) hη hS

/-- **Theorem 4.1 (`thm:converse`, `converse.tex:20-26`, A/B-partition, general PSD)**. -/
theorem CodingScheme.thm_converse_AB {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) :
    1 + C.accSNRENNReal η ≤ (1 + C.privSNRAENNReal T η) * (1 + C.privSNRBENNReal Tᶜ η) := by
  obtain ⟨lam, hlam_ne, hlam_ortho, hlam_snr⟩ := C.lem_nullvector_SNR_B hSm hη Tᶜ
  have hnorm_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam_ne)
  have hbound_w (w : Fin N → ℝ) :
      lam 0 ^ 2 / ‖lam‖ ^ 2 * η * mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η ≤
        (w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 * η ^ 2 + w ⬝ᵥ (C.accNoiseCov η *ᵥ w) := by
    let β : T → ℝ := fun i ↦ w i.1 * ⟪lam, C.vVec η i.1⟫_ℝ
    have hvec : WithLp.toLp 2 (C.converseDelta η w *ᵥ lam.ofLp) =
        (∑ i : T, β i • C.uVec η i.1) - ((lam 0 * Real.sqrt η) * Real.sqrt η) • eZero N := by
      ext p
      simp only [Matrix.mulVec, dotProduct, C.converseDelta_apply, sub_mul,
        Finset.sum_sub_distrib, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul]
      congr 1
      · have h1 : ∑ q : Fin (N + 1),
            (∑ i : Fin N, w i * (C.uVec η i p * C.vVec η i q)) * lam q =
            ∑ i : Fin N, (w i * ⟪lam, C.vVec η i⟫_ℝ) * C.uVec η i p := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        rw [h1]
        have h2 : ∑ i : Fin N, (w i * ⟪lam, C.vVec η i⟫_ℝ) * C.uVec η i p =
            ∑ i ∈ T, (w i * ⟪lam, C.vVec η i⟫_ℝ) * C.uVec η i p := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_
          rw [hlam_ortho i (Finset.mem_compl.mpr hi), mul_zero, zero_mul]
        rw [h2, ← Finset.sum_coe_sort T]
      · by_cases hp : p = 0
        · subst hp; rw [Fin.sum_univ_succ]
          simp only [and_self, ↓reduceIte, Fin.succ_ne_zero, and_false, zero_mul,
            Finset.sum_const_zero, add_zero, eZero_zero, mul_one]
          rw [show lam 0 * Real.sqrt η * Real.sqrt η =
            lam 0 * (Real.sqrt η * Real.sqrt η) by ring, Real.mul_self_sqrt hη.le]; ring
        · rcases Fin.exists_succ_eq.mpr hp with ⟨k, rfl⟩; simp [hp, eZero_succ]
    have hlow := mul_mmseQuad_le_norm_sq_sum_uVec_sub hSm hη.le T (lam 0 * Real.sqrt η) β
    rw [← hvec, norm_sq_euclidean, mul_pow, Real.sq_sqrt hη.le] at hlow
    have hup := C.norm_sq_mulVec_converseDelta_le η w lam
    rw [C.frobenius_sq_converseDelta hSm hη.le w] at hup
    have hcomb := le_trans hlow hup
    calc lam 0 ^ 2 / ‖lam‖ ^ 2 * η * mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η
        = (lam 0 ^ 2 * η * mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η) / ‖lam‖ ^ 2 := by
            ring
      _ ≤ (w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 * η ^ 2 + w ⬝ᵥ (C.accNoiseCov η *ᵥ w) :=
          (div_le_iff₀ hnorm_pos).mpr hcomb
  have hmm_le : lam 0 ^ 2 / ‖lam‖ ^ 2 * η * mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η ≤
      mmseQuad (fun i ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2) := by
    conv_rhs => rw [mmseQuad_def]
    exact le_csInf ⟨η ^ 2, 0, by simp⟩ fun v ⟨w, hv⟩ ↦ hv ▸ hbound_w w
  have hdiv : lam 0 ^ 2 / ‖lam‖ ^ 2 *
      (mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η / η) ≤
      mmseQuad (fun i ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2) / η ^ 2 := by
    rw [show lam 0 ^ 2 / ‖lam‖ ^ 2 * (mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η / η) =
      (lam 0 ^ 2 / ‖lam‖ ^ 2 * η * mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η) /
        η ^ 2 by field_simp [hη.ne']]
    exact div_le_div_of_nonneg_right hmm_le (sq_nonneg η)
  have henn : ENNReal.ofReal (lam 0 ^ 2 / ‖lam‖ ^ 2) * (1 + C.privSNRAENNReal T η)⁻¹ ≤
      (1 + C.accSNRENNReal η)⁻¹ := by
    rw [CodingScheme.privSNRAENNReal_def, CodingScheme.accSNRENNReal_def,
      one_add_snrENNReal_inv _ hη (C.posSemidef_subNoiseCovR hSm T),
      one_add_snrENNReal_inv _ (sq_pos_of_pos hη) (C.posSemidef_accNoiseCov hSm hη.le),
      ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hdiv
  have hinv_le : ((1 + C.privSNRAENNReal T η) * (1 + C.privSNRBENNReal Tᶜ η))⁻¹ ≤
      (1 + C.accSNRENNReal η)⁻¹ := by
    have ha0 : 1 + C.privSNRAENNReal T η ≠ 0 := by positivity
    have hb0 : 1 + C.privSNRBENNReal Tᶜ η ≠ 0 := by positivity
    rw [ENNReal.mul_inv (Or.inl ha0) (Or.inr hb0), mul_comm]
    exact le_trans (mul_le_mul_left hlam_snr _) henn
  exact ENNReal.inv_le_inv.mp hinv_le

/-- **Theorem 4.1 (`thm:converse`, `converse.tex:24`, B/A-partition, general PSD)**. -/
theorem CodingScheme.thm_converse_BA {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) :
    1 + C.accSNRENNReal η ≤ (1 + C.privSNRBENNReal T η) * (1 + C.privSNRAENNReal Tᶜ η) := by
  simpa [swapScheme_accSNRENNReal, swapScheme_privSNRAENNReal, swapScheme_privSNRBENNReal] using
    (swapScheme C).thm_converse_AB (swapScheme_hasFiniteSecondMoment hSm) hη T

/-- **Theorem 4.1 (`thm:converse`, `converse.tex:20-26`, paired general PSD statement)**. -/
theorem CodingScheme.thm_converse {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) :
    1 + C.accSNRENNReal η ≤ (1 + C.privSNRAENNReal T η) * (1 + C.privSNRBENNReal Tᶜ η) ∧
      1 + C.accSNRENNReal η ≤ (1 + C.privSNRBENNReal T η) * (1 + C.privSNRAENNReal Tᶜ η) :=
  ⟨C.thm_converse_AB hSm hη T, C.thm_converse_BA hSm hη T⟩

private lemma one_add_accSNRENNReal_eq_of_posDef {C : CodingScheme N} {η : ℝ} (hη : 0 < η)
    (hAcc : (C.accNoiseCov η).PosDef) :
    1 + C.accSNRENNReal η = ENNReal.ofReal (1 + C.accSNR η) := by
  have hK1 : C.accFullCov η = C.accNoiseCov η +
      η ^ 2 • Matrix.vecMulVec (fun i ↦ C.a i * C.b i) (fun i ↦ C.a i * C.b i) := by
    ext i j; simp [Matrix.vecMulVec_apply, add_comm]
  rw [CodingScheme.accSNRENNReal_def, one_add_snrENNReal _ (sq_pos_of_pos hη) hAcc.posSemidef,
    onePlusSnrENNReal_eq_ofReal_det_div _ hAcc (sq_pos_of_pos hη),
    CodingScheme.accSNR_def, hK1]
  congr 1; ring

/-- **Theorem 4.1 (`thm:converse`, determinant-ratio form under `PosDef`)**. -/
theorem CodingScheme.thm_converse_of_posDef {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {η : ℝ} (hη : 0 < η) (T : Finset (Fin N)) (hAcc : (C.accNoiseCov η).PosDef)
    (hR : (C.subNoiseCovR T).PosDef) (hS : (C.subNoiseCovS Tᶜ).PosDef) :
    1 + C.accSNR η ≤ (1 + C.privSNRA T η) * (1 + C.privSNRB Tᶜ η) := by
  have h := C.thm_converse_AB hSm hη T
  obtain ⟨hA_eq, hA_nn⟩ := one_add_privSNRAENNReal_eq_of_posDef T hη hR
  obtain ⟨hB_eq, hB_nn⟩ := one_add_privSNRBENNReal_eq_of_posDef Tᶜ hη hS
  rw [one_add_accSNRENNReal_eq_of_posDef hη hAcc, hA_eq, hB_eq,
    ← ENNReal.ofReal_mul (by linarith)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by linarith))).mp h

/-- **Repaired Theorem 2.2 (`thm:main_converse`, `model.tex:232-236`, unconditional `ℝ≥0∞` form)**:
requires `t ≤ N` (omitted in `model.tex:233`) and `N ≤ 2 * t`. -/
theorem CodingScheme.thm_main_converse_ennreal {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {t : ℕ} (htN : t ≤ N) (hN2t : N ≤ 2 * t) {η : ℝ} (hη : 0 < η) :
    1 + C.accSNRENNReal η ≤ (1 + C.privSNRENNReal t η) ^ 2 := by
  obtain ⟨T, -, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (by simpa using htN)
  have hTc_le : Tᶜ.card ≤ t := by rw [Finset.card_compl, Fintype.card_fin, hTcard]; omega
  obtain ⟨T', hTc_sub, hT'card⟩ := Finset.exists_superset_card_eq hTc_le (by simpa using htN)
  have hA : C.privSNRAENNReal T η ≤ C.privSNRENNReal t η := by
    rw [CodingScheme.privSNRENNReal_def]; exact le_iSup_of_le ⟨T, hTcard⟩ (le_max_left _ _)
  have hB : C.privSNRBENNReal Tᶜ η ≤ C.privSNRENNReal t η :=
    le_trans (C.privSNRBENNReal_mono hSm hη hTc_sub) (by
      rw [CodingScheme.privSNRENNReal_def]; exact le_iSup_of_le ⟨T', hT'card⟩ (le_max_right _ _))
  calc 1 + C.accSNRENNReal η
      ≤ (1 + C.privSNRAENNReal T η) * (1 + C.privSNRBENNReal Tᶜ η) := C.thm_converse_AB hSm hη T
    _ ≤ (1 + C.privSNRENNReal t η) * (1 + C.privSNRENNReal t η) :=
        mul_le_mul' (add_le_add_right hA 1) (add_le_add_right hB 1)
    _ = (1 + C.privSNRENNReal t η) ^ 2 := (sq _).symm

private lemma privSNRENNReal_eq_ofReal_privSNR {C : CodingScheme N} {t : ℕ} (htN : t ≤ N)
    {η : ℝ} (hη : 0 < η)
    (hPos : ∀ T : Finset (Fin N), T.card = t →
      (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) :
    C.privSNRENNReal t η = ENNReal.ofReal (C.privSNR t η) ∧ 0 ≤ C.privSNR t η := by
  let S : Set ℝ := { r : ℝ | ∃ T : Finset (Fin N), T.card = t ∧
    r = max (C.privSNRA T η) (C.privSNRB T η) }
  obtain ⟨T₀, -, hT₀⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (by simpa using htN)
  have hS_ne : S.Nonempty := ⟨_, T₀, hT₀, rfl⟩
  have hS_fin : S.Finite :=
    (Set.finite_range fun T : { T : Finset (Fin N) // T.card = t } ↦
      max (C.privSNRA T.1 η) (C.privSNRB T.1 η)).subset fun _ ⟨T, hT, hr⟩ ↦ ⟨⟨T, hT⟩, hr.symm⟩
  have hterm (T : Finset (Fin N)) (hT : T.card = t) :
      max (C.privSNRAENNReal T η) (C.privSNRBENNReal T η) =
        ENNReal.ofReal (max (C.privSNRA T η) (C.privSNRB T η)) ∧
      0 ≤ max (C.privSNRA T η) (C.privSNRB T η) := by
    obtain ⟨hA_eq, hA_nn⟩ := one_add_privSNRAENNReal_eq_of_posDef T hη (hPos T hT).1
    obtain ⟨hB_eq, hB_nn⟩ := one_add_privSNRBENNReal_eq_of_posDef T hη (hPos T hT).2
    have hA : C.privSNRAENNReal T η = ENNReal.ofReal (C.privSNRA T η) :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp
        (by rw [hA_eq, ENNReal.ofReal_add zero_le_one hA_nn, ENNReal.ofReal_one])
    have hB : C.privSNRBENNReal T η = ENNReal.ofReal (C.privSNRB T η) :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp
        (by rw [hB_eq, ENNReal.ofReal_add zero_le_one hB_nn, ENNReal.ofReal_one])
    rw [hA, hB, ENNReal.ofReal_max]; exact ⟨rfl, le_max_of_le_left hA_nn⟩
  rcases hS_fin.isCompact.sSup_mem hS_ne with ⟨Tm, hTm, hmax_eq⟩
  have hnn : 0 ≤ C.privSNR t η := by
    rw [CodingScheme.privSNR_def, show sSup _ = sSup S from rfl, hmax_eq]; exact (hterm Tm hTm).2
  refine ⟨le_antisymm ?_ ?_, hnn⟩
  · rw [CodingScheme.privSNRENNReal_def, CodingScheme.privSNR_def]
    refine iSup_le fun ⟨T, hT⟩ ↦ ?_
    rw [(hterm T hT).1]
    exact ENNReal.ofReal_le_ofReal (le_csSup hS_fin.bddAbove ⟨T, hT, rfl⟩)
  · rw [CodingScheme.privSNRENNReal_def, CodingScheme.privSNR_def, show sSup _ = sSup S from rfl,
      hmax_eq, ← (hterm Tm hTm).1]
    exact le_iSup_of_le ⟨Tm, hTm⟩ le_rfl

/-- **Repaired Theorem 2.2 (`thm:main_converse`, `model.tex:232-236`, determinant-ratio form)**:
for `t ≤ N`, `N ≤ 2 * t`, `0 < η`, and positive-definite covariances,
`SNR_a ≤ 2 SNR_p + SNR_p²`. -/
theorem CodingScheme.thm_main_converse {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {t : ℕ} (htN : t ≤ N) (hN2t : N ≤ 2 * t) {η : ℝ} (hη : 0 < η)
    (hAcc : (C.accNoiseCov η).PosDef)
    (hPos : ∀ T : Finset (Fin N), T.card = t →
      (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) :
    C.accSNR η ≤ 2 * C.privSNR t η + C.privSNR t η ^ 2 := by
  have h := C.thm_main_converse_ennreal hSm htN hN2t hη
  obtain ⟨hp_eq, hp_nn⟩ := privSNRENNReal_eq_ofReal_privSNR htN hη hPos
  have hp1_eq : 1 + C.privSNRENNReal t η = ENNReal.ofReal (1 + C.privSNR t η) := by
    rw [hp_eq, ENNReal.ofReal_add zero_le_one hp_nn, ENNReal.ofReal_one]
  rw [one_add_accSNRENNReal_eq_of_posDef hη hAcc, hp1_eq, ← ENNReal.ofReal_pow (by linarith)] at h
  have hreal : 1 + C.accSNR η ≤ (1 + C.privSNR t η) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h
  linarith

end MainConverse

/-! ### 4. DP Privacy-SNR Bound and Repaired Corollary 2.2.2 -/

section DPConverse

variable {N : ℕ}

/-- Single-subset MMSE lower bound from `t`-node `ε`-differential privacy via linear
post-processing and completing the square (`converse.tex:121-125`). -/
theorem CodingScheme.mmseQuad_subNoiseCovR_ge_of_isTNodeDP {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) {t : ℕ} {ε η : ℝ}
    (hDP : IsTNodeDP C t ε) (hε : 0 < ε) (hη : 0 < η)
    (T : Finset (Fin N)) (hT : T.card = t) :
    η * optimalDPVar ε / (η + optimalDPVar ε) ≤
      mmseQuad (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η := by
  set v := optimalDPVar ε
  have hv_pos : 0 < v := optimalDPVar_pos hε
  have hden_pos : 0 < η + v := by linarith
  rcases (isTNodeDP_iff C t ε).mp hDP with ⟨hε0, hDP_T⟩
  rcases (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm with ⟨hSmR, _⟩
  rcases (CodingScheme.isZeroMean_iff C).mp hZm with ⟨hZmR, _⟩
  rw [mmseQuad_def]
  refine le_csInf ⟨η, 0, by simp⟩ ?_
  rintro y ⟨w, rfl⟩
  set α : ℝ := w ⬝ᵥ (fun i : T ↦ C.a i.1)
  by_cases hα : α = 0
  · have hq_nn : 0 ≤ w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) :=
      (C.posSemidef_subNoiseCovR hSm T).dotProduct_mulVec_nonneg w
    have hfrac : η * v / (η + v) ≤ η := (div_le_iff₀ hden_pos).mpr (by nlinarith)
    rw [hα]; linarith
  · let g : (Fin N → ℝ) → ℝ := fun r ↦ α⁻¹ * ∑ i : T, w i * r i.1
    let φ : (T → ℝ) → ℝ := fun z ↦ α⁻¹ * ∑ i : T, w i * z i
    have hg_meas : Measurable g :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i.1))
    have hφ_meas : Measurable φ :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i))
    let ν : Measure ℝ := C.μR.map g
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
    have hν_DP : IsSingleNodeDP ε ν := by
      rw [isSingleNodeDP_iff]
      refine ⟨hε0, hν_prob, fun x₀ x₁ hx ↦ ?_⟩
      have hmap_eq (x : ℝ) : ν.map (fun z ↦ x + z) = (C.viewA T x).map φ := by
        rw [CodingScheme.viewA_def]; dsimp only [ν]
        have hview_meas : Measurable (fun (r : Fin N → ℝ) (i : T) ↦ C.a i.1 * x + r i.1) :=
          Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)
        rw [Measure.map_map (by fun_prop) hg_meas, Measure.map_map hφ_meas hview_meas]
        congr 1; ext r; dsimp only [Function.comp_apply, g, φ]
        have hsum : ∑ i : T, w i * (C.a i.1 * x + r i.1) = α * x + ∑ i : T, w i * r i.1 := by
          change _ = (∑ i : T, w i * C.a i.1) * x + ∑ i : T, w i * r i.1
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, mul_add, inv_mul_cancel_left₀ hα]
      rw [hmap_eq x₀, hmap_eq x₁]
      exact ((hDP_T T hT).1 x₀ x₁ hx).map hφ_meas
    have hsum_lp : MemLp (fun r : Fin N → ℝ ↦ ∑ i : T, w i * r i.1) 2 C.μR :=
      memLp_finsetSum Finset.univ fun i _ ↦ (hSmR i.1).const_mul (w i)
    have hg_lp : MemLp g 2 C.μR := hsum_lp.const_mul α⁻¹
    have hν_lp : MemLp id 2 ν :=
      (memLp_map_measure_iff aestronglyMeasurable_id hg_meas.aemeasurable).mpr hg_lp
    have hg_mean : ∫ r, g r ∂C.μR = 0 := by
      dsimp only [g]
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (f := fun (i : T) (r : Fin N → ℝ) ↦ w i * r i.1)
        fun i _ ↦ ((hSmR i.1).integrable one_le_two).const_mul (w i)]
      simp [integral_const_mul, hZmR]
    have hg_sq : ∫ r, g r ^ 2 ∂C.μR = α⁻¹ ^ 2 * (w ⬝ᵥ (C.subNoiseCovR T *ᵥ w)) := by
      have hpt (r : Fin N → ℝ) :
          g r ^ 2 = α⁻¹ ^ 2 * ∑ i : T, ∑ j : T, (w i * w j) * (r i.1 * r j.1) := by
        dsimp only [g]; rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_finsetSum Finset.univ
          (f := fun (i : T) (r : Fin N → ℝ) ↦ ∑ j : T, (w i * w j) * (r i.1 * r j.1))
          fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            ((hSmR i.1).integrable_mul (hSmR j.1)).const_mul _]
      congr 1
      simp only [dotProduct, Matrix.mulVec, CodingScheme.subNoiseCovR_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ
        (f := fun (j : T) (r : Fin N → ℝ) ↦ (w i * w j) * (r i.1 * r j.1))
        fun j _ ↦ ((hSmR i.1).integrable_mul (hSmR j.1)).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ← C.noiseCovR_eq_integral_mul hZm hSm i.1 j.1]; ring
    have hvar : variance id ν = α⁻¹ ^ 2 * (w ⬝ᵥ (C.subNoiseCovR T *ᵥ w)) := by
      dsimp only [ν]
      rw [variance_id_map hg_meas.aemeasurable, variance_eq_sub hg_lp, hg_mean,
        zero_pow two_ne_zero, sub_zero]
      exact hg_sq
    have hv_le : v ≤ α⁻¹ ^ 2 * (w ⬝ᵥ (C.subNoiseCovR T *ᵥ w)) := by
      rw [← hvar]; exact optimalDPVar_le_of_isSingleNodeDP hν_DP hν_lp
    have hquad_ge : α ^ 2 * v ≤ w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) := by
      have hmul := mul_le_mul_of_nonneg_left hv_le (sq_nonneg α)
      have hcancel : α ^ 2 * (α⁻¹ ^ 2 * (w ⬝ᵥ (C.subNoiseCovR T *ᵥ w))) =
          w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul]
      linarith
    have hcomp : η * v / (η + v) ≤ (α - 1) ^ 2 * η + α ^ 2 * v := by
      rw [div_le_iff₀ hden_pos]
      have hid : ((α - 1) ^ 2 * η + α ^ 2 * v) * (η + v) - η * v = ((η + v) * α - η) ^ 2 := by
        ring
      nlinarith [sq_nonneg ((η + v) * α - η)]
    linarith

/-- Privacy-SNR upper bound `SNR_p(C) ≤ η / optimalDPVar ε` for any `t`-node `ε`-DP scheme. -/
theorem CodingScheme.privSNRENNReal_le_of_isTNodeDP {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} {ε η : ℝ} (hDP : IsTNodeDP C t ε)
    (hε : 0 < ε) (hη : 0 < η) :
    C.privSNRENNReal t η ≤ ENNReal.ofReal (η / optimalDPVar ε) := by
  set v := optimalDPVar ε
  have hv_pos : 0 < v := optimalDPVar_pos hε
  have hden_pos : 0 < η + v := by linarith
  have hA_le (C' : CodingScheme N) (hZm' : C'.IsZeroMean) (hSm' : C'.HasFiniteSecondMoment)
      (hDP' : IsTNodeDP C' t ε) (T : Finset (Fin N)) (hT : T.card = t) :
      C'.privSNRAENNReal T η ≤ ENNReal.ofReal (η / v) := by
    have hmm := C'.mmseQuad_subNoiseCovR_ge_of_isTNodeDP hZm' hSm' hDP' hε hη T hT
    have hdiv : v / (η + v) ≤ mmseQuad (fun i : T ↦ C'.a i.1) (C'.subNoiseCovR T) η / η := by
      have h1 := div_le_div_of_nonneg_right hmm hη.le
      rwa [mul_div_assoc, mul_div_cancel_left₀ _ hη.ne'] at h1
    have hinv : ENNReal.ofReal (v / (η + v)) ≤ (1 + C'.privSNRAENNReal T η)⁻¹ := by
      rw [CodingScheme.privSNRAENNReal_def,
        one_add_snrENNReal_inv _ hη (C'.posSemidef_subNoiseCovR hSm' T)]
      exact ENNReal.ofReal_le_ofReal hdiv
    have h1add : 1 + C'.privSNRAENNReal T η ≤ (ENNReal.ofReal (v / (η + v)))⁻¹ := by
      have := ENNReal.inv_le_inv.mpr hinv; rwa [inv_inv] at this
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hv_pos hden_pos),
      show (v / (η + v))⁻¹ = 1 + η / v by field_simp [hv_pos.ne', hden_pos.ne']; ring,
      ENNReal.ofReal_add zero_le_one (div_nonneg hη.le hv_pos.le), ENNReal.ofReal_one] at h1add
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1add
  rw [CodingScheme.privSNRENNReal_def]
  refine iSup_le fun ⟨T, hT⟩ ↦ max_le (hA_le C hZm hSm hDP T hT) ?_
  simpa [swapScheme_privSNRAENNReal] using
    hA_le (swapScheme C) (swapScheme_isZeroMean hZm) (swapScheme_hasFiniteSecondMoment hSm)
      (swapScheme_isTNodeDP hDP) T hT

private lemma one_add_privSNRENNReal_le_of_isTNodeDP {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} {ε η : ℝ} (hDP : IsTNodeDP C t ε)
    (hε : 0 < ε) (hη : 0 < η) :
    1 + C.privSNRENNReal t η ≤ ENNReal.ofReal ((η + optimalDPVar ε) / optimalDPVar ε) := by
  have hv_pos : 0 < optimalDPVar ε := optimalDPVar_pos hε
  calc 1 + C.privSNRENNReal t η
      ≤ 1 + ENNReal.ofReal (η / optimalDPVar ε) := add_le_add_right
        (C.privSNRENNReal_le_of_isTNodeDP hZm hSm hDP hε hη) 1
    _ = ENNReal.ofReal ((η + optimalDPVar ε) / optimalDPVar ε) := by
        rw [← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (div_nonneg hη.le hv_pos.le)]
        congr 1; field_simp [hv_pos.ne']; ring

private lemma lmse_ge_of_one_add_accSNRENNReal_le {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hacc : 1 + C.accSNRENNReal η ≤ ENNReal.ofReal c) {μA μB : Measure ℝ}
    (hμA : IsInputDist η μA) (hμB : IsInputDist η μB)
    (hA2 : ∫ x, x ^ 2 ∂μA = η) (hB2 : ∫ x, x ^ 2 ∂μB = η) :
    η ^ 2 / c ≤ C.lmse μA μB := by
  rcases (isInputDist_iff η μA).mp hμA with ⟨_, hLA, hA0, _⟩
  rcases (isInputDist_iff η μB).mp hμB with ⟨_, hLB, hB0, _⟩
  have hmm_le : mmseQuad (fun i ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2) ≤ C.lmse μA μB := by
    rw [C.lmse_eq_accNoiseCov hZm hSm hLA hLB hA0 hB0 hA2 hB2]
    linarith [mmseQuad_le (fun i ↦ C.a i * C.b i) (sq_nonneg η)
      (C.posSemidef_accNoiseCov hSm hη.le) C.w, sq_nonneg C.w₀]
  have hdiv : ENNReal.ofReal (η ^ 2 / c) ≤ ENNReal.ofReal (C.lmse μA μB) := by
    calc ENNReal.ofReal (η ^ 2 / c) = ENNReal.ofReal (η ^ 2) / ENNReal.ofReal c :=
          ENNReal.ofReal_div_of_pos hc
      _ ≤ ENNReal.ofReal (η ^ 2) / (1 + C.accSNRENNReal η) := ENNReal.div_le_div_left hacc _
      _ = ENNReal.ofReal (mmseQuad (fun i ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2)) :=
          C.div_one_add_accSNRENNReal hSm hη
      _ ≤ ENNReal.ofReal (C.lmse μA μB) := ENNReal.ofReal_le_ofReal hmm_le
  exact (ENNReal.ofReal_le_ofReal_iff (C.lmse_nonneg μA μB)).mp hdiv

/-- **Repaired Corollary 2.2.2 (`cor:converse`, `model.tex:240-245`, arbitrary maximal-variance
inputs)**: holds for all zero-mean finite-second-moment `t`-node `ε`-DP schemes with `t ≤ N`
and `N ≤ 2 * t`, and any inputs with `E[A²] = E[B²] = η` (no `PosDef` required). -/
theorem CodingScheme.cor_converse_of_eq_sq {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (htN : t ≤ N) (hN2t : N ≤ 2 * t)
    {ε η : ℝ} (hDP : IsTNodeDP C t ε) (hε : 0 < ε) (hη : 0 < η)
    {μA μB : Measure ℝ} (hμA : IsInputDist η μA) (hμB : IsInputDist η μB)
    (hA2 : ∫ x, x ^ 2 ∂μA = η) (hB2 : ∫ x, x ^ 2 ∂μB = η) :
    η ^ 2 * (optimalDPVar ε) ^ 2 / (η + optimalDPVar ε) ^ 2 ≤ C.lmse μA μB := by
  set v := optimalDPVar ε
  have hv_pos : 0 < v := optimalDPVar_pos hε
  have hden_pos : 0 < η + v := by linarith
  have hacc : 1 + C.accSNRENNReal η ≤ ENNReal.ofReal (((η + v) / v) ^ 2) :=
    calc 1 + C.accSNRENNReal η
        ≤ (1 + C.privSNRENNReal t η) ^ 2 := C.thm_main_converse_ennreal hSm htN hN2t hη
      _ ≤ (ENNReal.ofReal ((η + v) / v)) ^ 2 :=
          pow_le_pow_left' (one_add_privSNRENNReal_le_of_isTNodeDP hZm hSm hDP hε hη) 2
      _ = ENNReal.ofReal (((η + v) / v) ^ 2) :=
          (ENNReal.ofReal_pow (div_nonneg hden_pos.le hv_pos.le) 2).symm
  have hge := lmse_ge_of_one_add_accSNRENNReal_le hZm hSm hη
    (sq_pos_of_pos (div_pos hden_pos hv_pos)) hacc hμA hμB hA2 hB2
  rwa [show η ^ 2 / ((η + v) / v) ^ 2 = η ^ 2 * v ^ 2 / (η + v) ^ 2 by
    field_simp [hv_pos.ne', hden_pos.ne']] at hge

/-- **Repaired Corollary 2.2.2 (`cor:converse`, scaled Rademacher inputs)**. -/
theorem CodingScheme.cor_converse_rademacher {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (htN : t ≤ N) (hN2t : N ≤ 2 * t)
    {ε η : ℝ} (hDP : IsTNodeDP C t ε) (hε : 0 < ε) (hη : 0 < η) :
    η ^ 2 * (optimalDPVar ε) ^ 2 / (η + optimalDPVar ε) ^ 2 ≤
      C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) :=
  C.cor_converse_of_eq_sq hZm hSm htN hN2t hDP hε hη
    (isInputDist_rademacherScaledMeasure hη.le) (isInputDist_rademacherScaledMeasure hη.le)
    (integral_sq_rademacherScaledMeasure hη.le) (integral_sq_rademacherScaledMeasure hη.le)

/-- **Repaired Corollary 2.2.2 (`cor:converse`, `model.tex:240-244`, existential form)**. -/
theorem CodingScheme.cor_converse {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (htN : t ≤ N) (hN2t : N ≤ 2 * t)
    {ε η : ℝ} (hDP : IsTNodeDP C t ε) (hε : 0 < ε) (hη : 0 < η) :
    ∃ μA μB : Measure ℝ, IsInputDist η μA ∧ IsInputDist η μB ∧
      η ^ 2 * (optimalDPStd ε) ^ 4 / (η + (optimalDPStd ε) ^ 2) ^ 2 ≤ C.lmse μA μB := by
  refine ⟨rademacherScaledMeasure η, rademacherScaledMeasure η,
    isInputDist_rademacherScaledMeasure hη.le, isInputDist_rademacherScaledMeasure hη.le, ?_⟩
  rw [show (optimalDPStd ε) ^ 4 = ((optimalDPStd ε) ^ 2) ^ 2 by ring, optimalDPStd_sq]
  exact C.cor_converse_rademacher hZm hSm htN hN2t hDP hε hη

end DPConverse

/-! ### 5. The `N = t` Benchmark Bound (Remark 2) -/

section Remark2

variable {N : ℕ}

private lemma privSNRBENNReal_empty (C : CodingScheme N) {η : ℝ} (hη : 0 < η) :
    C.privSNRBENNReal ∅ η = 0 := by
  have hmm : mmseQuad (fun i : (∅ : Finset (Fin N)) ↦ C.b i.1) (C.subNoiseCovS ∅) η = η := by
    rw [mmseQuad_def]
    have hset : { v : ℝ | ∃ w : (∅ : Finset (Fin N)) → ℝ,
        v = (w ⬝ᵥ (fun i : (∅ : Finset (Fin N)) ↦ C.b i.1) - 1) ^ 2 * η +
          w ⬝ᵥ (C.subNoiseCovS ∅ *ᵥ w) } = {η} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl⟩; simp [dotProduct]
      · rintro rfl; exact ⟨0, by simp⟩
    rw [hset, csInf_singleton]
  rw [CodingScheme.privSNRBENNReal_def, snrENNReal_def, onePlusSnrENNReal_def, hmm,
    ENNReal.div_self (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top, tsub_self]

/-- **Remark 2 (`model.tex:215-225`, SNR bound for `N = t`)**: `SNR_a(C) ≤ SNR_p(C)`. -/
theorem CodingScheme.remark2_accSNRENNReal_le {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (hNt : N = t) {η : ℝ} (hη : 0 < η) :
    C.accSNRENNReal η ≤ C.privSNRENNReal t η := by
  have hconv := C.thm_converse_AB hSm hη Finset.univ
  rw [Finset.compl_univ, privSNRBENNReal_empty C hη, add_zero, mul_one] at hconv
  have hle : C.accSNRENNReal η ≤ C.privSNRAENNReal Finset.univ η :=
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hconv
  have hcard : (Finset.univ : Finset (Fin N)).card = t := by simp [hNt]
  calc C.accSNRENNReal η ≤ C.privSNRAENNReal Finset.univ η := hle
    _ ≤ C.privSNRENNReal t η := by
        rw [CodingScheme.privSNRENNReal_def]
        exact le_iSup_of_le ⟨Finset.univ, hcard⟩ (le_max_left _ _)

/-- **Remark 2 (`model.tex:215-225`, extended-real LMSE bound for `N = t`)**. -/
theorem CodingScheme.remark2_lmse_ge_ennreal {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (hNt : N = t) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (η ^ 2) / (1 + C.privSNRENNReal t η) ≤
      ENNReal.ofReal (C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η)) :=
  le_trans (ENNReal.div_le_div_left
      (add_le_add_right (C.remark2_accSNRENNReal_le hSm hNt hη) 1) _)
    (C.div_one_add_accSNRENNReal_le_lmse hZm hSm hη)

/-- **Remark 2 (`model.tex:215-225`, real-valued determinant-ratio form under `PosDef`)**. -/
theorem CodingScheme.remark2_of_posDef {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (hNt : N = t) {η : ℝ} (hη : 0 < η)
    (hAcc : (C.accNoiseCov η).PosDef)
    (hPos : ∀ T : Finset (Fin N), T.card = t →
      (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) :
    C.accSNR η ≤ C.privSNR t η ∧
      η ^ 2 / (1 + C.privSNR t η) ≤
        C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
  obtain ⟨hp_eq, hp_nn⟩ := privSNRENNReal_eq_ofReal_privSNR (by omega) hη hPos
  have hacc_le := C.remark2_accSNRENNReal_le hSm hNt hη
  rw [C.accSNRENNReal_eq_ofReal_accSNR hη hAcc, hp_eq] at hacc_le
  have hlmse_enn := C.remark2_lmse_ge_ennreal hZm hSm hNt hη
  rw [hp_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hp_nn,
    ← ENNReal.ofReal_div_of_pos (by linarith)] at hlmse_enn
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hp_nn).mp hacc_le,
    (ENNReal.ofReal_le_ofReal_iff (C.lmse_nonneg _ _)).mp hlmse_enn⟩

/-- **Remark 2 (`model.tex:215-225`, DP LMSE lower bound for `N = t`)**: when `N = t` and `C`
is `t`-node `ε`-DP, `LMSE ≥ η² σ*(ε)² / (η + σ*(ε)²)`. -/
theorem CodingScheme.remark2_dp_lmse_ge {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {t : ℕ} (hNt : N = t) {ε η : ℝ}
    (hDP : IsTNodeDP C t ε) (hε : 0 < ε) (hη : 0 < η)
    {μA μB : Measure ℝ} (hμA : IsInputDist η μA) (hμB : IsInputDist η μB)
    (hA2 : ∫ x, x ^ 2 ∂μA = η) (hB2 : ∫ x, x ^ 2 ∂μB = η) :
    η ^ 2 * optimalDPVar ε / (η + optimalDPVar ε) ≤ C.lmse μA μB := by
  set v := optimalDPVar ε
  have hv_pos : 0 < v := optimalDPVar_pos hε
  have hden_pos : 0 < η + v := by linarith
  have hacc : 1 + C.accSNRENNReal η ≤ ENNReal.ofReal ((η + v) / v) :=
    le_trans (add_le_add_right (C.remark2_accSNRENNReal_le hSm hNt hη) 1)
      (one_add_privSNRENNReal_le_of_isTNodeDP hZm hSm hDP hε hη)
  have hge := lmse_ge_of_one_add_accSNRENNReal_le hZm hSm hη
    (div_pos hden_pos hv_pos) hacc hμA hμB hA2 hB2
  rwa [show η ^ 2 / ((η + v) / v) = η ^ 2 * v / (η + v) by
    field_simp [hv_pos.ne', hden_pos.ne']] at hge

end Remark2

end Papers.arxiv_2309_16105
