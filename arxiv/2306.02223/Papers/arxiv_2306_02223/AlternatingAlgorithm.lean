module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Papers.arxiv_2306_02223.PersistencySDP

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Alternating Algorithm, PCA Spectral Initialization, and Regularized Prescriptive PCA

Formalizes the orthonormal rank-`k` spectral factorization, the conventional PCA spectral
initialization and its feasibility/orthogonality properties, the bi-convex alternating algorithm
(Algorithm 1) with monotone objective descent and convergence guarantees, and the Frobenius/nuclear
norm regularized Prescriptive PCA formulation from Section 2.3 of He and Mak (`arXiv:2306.02223v1`).

## Main declarations

- `rank_eq_of_transpose_mul_self_eq_one`,
  `posSemidef_and_rank_le_iff_exists_orthonormal_mul_diagonal_transpose`.
- `pcaCov`, `pcaResidual`, `pcaCov_add_pcaResidual`, `posSemidef_pcaCov`,
  `posSemidef_pcaResidual`, `rank_pcaCov_le`, `ppcaFeasible_pcaSplit`,
  `trace_pcaCov_transpose_mul_pcaResidual`, `ppcaPrimalObj_pcaSplit`.
- `ppcaJointObj`, `ppcaJointObj_eq_of_coupling`, `PPCAJointFeasible`,
  `ppcaPrimalObj_le_ppcaJointObj`, `sInf_ppcaPrimalObj_eq_sInf_joint`.
- `IsAlternatingStep1Optimal`, `isAlternatingStep1Optimal_iff_eq_ppcaPrimalObj`,
  `IsAlternatingStep2Optimal`, `isAlternatingStep2Optimal_le_prev`, `IsAlternatingRun`,
  `ppcaJointFeasible_of_isAlternatingRun`, `ppcaJointObj_eq_ppcaPrimalObj_of_isAlternatingRun`,
  `antitone_ppcaJointObj_of_isAlternatingRun`, `antitone_ppcaPrimalObj_of_isAlternatingRun`,
  `tendsto_ppcaJointObj_of_isAlternatingRun`, `tendsto_ppcaPrimalObj_of_isAlternatingRun`,
  `ppcaPrimalObj_le_pca_of_isAlternatingRun`, `isAlternatingStep2Optimal_self_of_eq`.
- `norm_pcaResidual_sq`, `ppcaRegPrimalObj`, `ppcaRegJointObj`, `ppcaRegPrimalObj_one_zero`,
  `ppcaRegJointObj_one_zero`, `ppcaRegPrimalObj_zero_zero`,
  `sInf_ppcaRegPrimalObj_eq_sInf_repaired`.
- `alternatingRun_fin_two_witness`.

## Source correspondence

Formalizes Section 2.3 (`main.tex:270`, footnote `main.tex:278`, Algorithm `\label{alg:alternating}`
at `main.tex:316-328`, and remarks `main.tex:349-357`) of `main.tex`
(`arXiv:2306.02223v1`).
-/

public section

open scoped Matrix NNReal
open MeasureTheory

namespace Papers.arxiv_2306_02223

/-! ### 1. Orthonormal spectral factorization and PCA initialization -/

section PCAInitialization

/-- Any `n × k` real matrix `V` with orthonormal columns (`Vᵀ * V = 1`) has full column rank `k`. -/
theorem rank_eq_of_transpose_mul_self_eq_one {n : Type*} [Fintype n] {k : ℕ}
    {V : Matrix n (Fin k) ℝ} (hV : Vᵀ * V = 1) : V.rank = k := by
  have hinj : Function.Injective V.mulVecLin := by
    intro x y hxy
    have h1 : (Vᵀ * V) *ᵥ x = (Vᵀ * V) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg Vᵀ.mulVec hxy
    simpa only [hV, Matrix.one_mulVec] using h1
  have hker : LinearMap.ker V.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hdim := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hdim
  exact hdim

/-- Orthonormal spectral factorization for positive semidefinite matrices of rank at most `k`
when `k ≤ Fintype.card n`: `S₁.PosSemidef ∧ S₁.rank ≤ k` iff `S₁ = V * Matrix.diagonal d * Vᵀ`
with `Vᵀ * V = 1` and `d ≥ 0`. -/
theorem posSemidef_and_rank_le_iff_exists_orthonormal_mul_diagonal_transpose {n : Type*}
    [Fintype n] {k : ℕ} (hk : k ≤ Fintype.card n) (S₁ : Matrix n n ℝ) :
    S₁.PosSemidef ∧ S₁.rank ≤ k ↔
      ∃ (V : Matrix n (Fin k) ℝ) (d : Fin k → ℝ),
        Vᵀ * V = 1 ∧ (∀ i, 0 ≤ d i) ∧ S₁ = V * Matrix.diagonal d * Vᵀ := by
  classical
  refine ⟨fun ⟨hS₁, hrank⟩ ↦ ?_, fun ⟨V, d, _, hd, hS₁⟩ ↦
    (posSemidef_and_rank_le_iff_exists_mul_diagonal_transpose S₁ k).mpr ⟨V, d, hd, hS₁⟩⟩
  let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₁.isHermitian).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  let idx : Fin k → Fin (Fintype.card n) := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  let V : Matrix n (Fin k) ℝ := Matrix.of fun r j ↦ (b₀ (idx j)).ofLp r
  let d : Fin k → ℝ := fun j ↦ hS₁.isHermitian.eigenvalues₀ (idx j)
  refine ⟨V, d, ?_, fun j ↦ hS₁.eigenvalues₀_nonneg (idx j), ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := b₀.orthonormal.2 (i := idx i) (j := idx j)
    have hnorm := b₀.orthonormal.1 (idx i)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h1 : inner ℝ (b₀ (idx i)) (b₀ (idx i)) = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply,
        V, Matrix.of_apply, mul_comm] using h1
    · have hne : idx i ≠ idx j := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin (Fintype.card n) → ℕ) h))
      simp only [hij, ↓reduceIte]
      have h0 : inner ℝ (b₀ (idx i)) (b₀ (idx j)) = 0 := horth hne
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply,
        V, Matrix.of_apply, mul_comm] using h0
  · have hspec := isHermitian_eq_sum_eigenvalues₀_smul_vecMulVec hS₁.isHermitian
    have hvanish := (Matrix.PosSemidef.rank_le_iff_eigenvalues₀_eq_zero hS₁ k).mp hrank
    ext r s
    rw [hspec, Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hbij : ∑ j : Fin k, (V * Matrix.diagonal d) r j * Vᵀ j s =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card n) ↦ (m : ℕ) < k),
          hS₁.isHermitian.eigenvalues₀ m * ((b₀ m).ofLp r * (b₀ m).ofLp s) := by
      refine Finset.sum_bij (fun j _ ↦ idx j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Fintype.card n) → ℕ) h))
        (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ ?_)
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V, d, Matrix.of_apply]
      ring
    rw [hbij]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
    have hm_ge : k ≤ (m : ℕ) := Nat.le_of_not_lt fun hlt ↦
      hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp [hvanish m hm_ge]

private lemma posSemidef_spectral_filter {n : Type*} [Fintype n] [DecidableEq n]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (P : Fin (Fintype.card n) → Prop)
    [DecidablePred P] :
    let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
    (∑ i ∈ Finset.univ.filter P,
      hS₀.isHermitian.eigenvalues₀ i • Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp).PosSemidef := by
  intro b₀
  refine Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
    (fun _ _ h1 h2 ↦ h1.add h2) .zero ?_
  intro i _
  have houter : (Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext r s; simp [Matrix.vecMulVec_apply, mul_comm]) fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have hsq : (∑ r : n, x r * ∑ s : n, (b₀ i).ofLp r * (b₀ i).ofLp s * x s) =
        (∑ r : n, x r * (b₀ i).ofLp r) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsq]; positivity
  exact houter.smul (hS₀.eigenvalues₀_nonneg i)

private lemma isSymm_spectral_filter {n : Type*} [Fintype n] [DecidableEq n]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (P : Fin (Fintype.card n) → Prop)
    [DecidablePred P] :
    let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
    (∑ i ∈ Finset.univ.filter P,
      hS₀.isHermitian.eigenvalues₀ i • Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_spectral_filter hS₀ P).isHermitian

/-- Top-`k` principal component covariance approximation
`Σ₁^{PCA} = ∑_{i < k} λ_i(S₀) v_i v_iᵀ` for a positive semidefinite matrix `S₀`. -/
noncomputable def pcaCov {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : Matrix n n ℝ :=
  let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < k),
    hS₀.isHermitian.eigenvalues₀ i • Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp

lemma pcaCov_def {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) :
    pcaCov hS₀ k =
      let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < k),
        hS₀.isHermitian.eigenvalues₀ i • Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp := by rfl

/-- Residual covariance matrix `Σₑ^{PCA} = S₀ - Σ₁^{PCA}` from the top-`k` PCA truncation. -/
noncomputable def pcaResidual {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : Matrix n n ℝ :=
  S₀ - pcaCov hS₀ k

lemma pcaResidual_def {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) :
    pcaResidual hS₀ k = S₀ - pcaCov hS₀ k := by rfl

private lemma pcaResidual_eq_sum_ge {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) :
    pcaResidual hS₀ k =
      let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ k ≤ (i : ℕ)),
        hS₀.isHermitian.eigenvalues₀ i • Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp := by
  dsimp only [pcaResidual, pcaCov]
  have hspec := isHermitian_eq_sum_eigenvalues₀_smul_vecMulVec hS₀.isHermitian
  dsimp only at hspec
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (Fintype.card n)))
    (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < k)
    (fun i ↦ hS₀.isHermitian.eigenvalues₀ i • Matrix.vecMulVec
      (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)) i).ofLp)
      (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)) i).ofLp))
  have hnot : (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ ¬ (i : ℕ) < k) =
      Finset.univ.filter fun i : Fin (Fintype.card n) ↦ k ≤ (i : ℕ) := by
    ext i; simp
  calc S₀ - _
    _ = _ := congrArg (· - _) hspec
    _ = _ := by rw [← hpart, hnot, add_sub_cancel_left]

/-- The PCA covariance split sums to `S₀`: `pcaCov hS₀ k + pcaResidual hS₀ k = S₀`. -/
@[simp] theorem pcaCov_add_pcaResidual {n : Type*} [Fintype n] [DecidableEq n]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (k : ℕ) :
    pcaCov hS₀ k + pcaResidual hS₀ k = S₀ :=
  add_sub_cancel _ _

/-- `pcaCov hS₀ k` is symmetric. -/
theorem isSymm_pcaCov {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : (pcaCov hS₀ k).IsSymm :=
  isSymm_spectral_filter hS₀ _

/-- `pcaResidual hS₀ k` is symmetric. -/
theorem isSymm_pcaResidual {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : (pcaResidual hS₀ k).IsSymm := by
  rw [pcaResidual_eq_sum_ge hS₀ k]; exact isSymm_spectral_filter hS₀ _

/-- `pcaCov hS₀ k` is positive semidefinite. -/
theorem posSemidef_pcaCov {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : (pcaCov hS₀ k).PosSemidef :=
  posSemidef_spectral_filter hS₀ _

/-- `pcaResidual hS₀ k` is positive semidefinite. -/
theorem posSemidef_pcaResidual {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : (pcaResidual hS₀ k).PosSemidef := by
  rw [pcaResidual_eq_sum_ge hS₀ k]; exact posSemidef_spectral_filter hS₀ _

/-- `pcaCov hS₀ k` has rank at most `k`. -/
theorem rank_pcaCov_le {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) : (pcaCov hS₀ k).rank ≤ k := by
  let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  let V : Matrix n (Fin k) ℝ := Matrix.of fun r j ↦
    if hj : (j : ℕ) < Fintype.card n then (b₀ ⟨j, hj⟩).ofLp r else 0
  let d : Fin k → ℝ := fun j ↦
    if hj : (j : ℕ) < Fintype.card n then hS₀.isHermitian.eigenvalues₀ ⟨j, hj⟩ else 0
  have hfac : pcaCov hS₀ k = V * Matrix.diagonal d * Vᵀ := by
    ext r s
    rw [pcaCov_def, Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    symm
    calc ∑ j : Fin k, (V * Matrix.diagonal d) r j * Vᵀ j s
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < Fintype.card n),
            (V * Matrix.diagonal d) r j * Vᵀ j s := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
          have hj' : ¬ (j : ℕ) < Fintype.card n := fun h ↦
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [Matrix.mul_diagonal, V, d, hj']
      _ = ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card n) ↦ (m : ℕ) < k),
            hS₀.isHermitian.eigenvalues₀ m * ((b₀ m).ofLp r * (b₀ m).ofLp s) := by
          refine Finset.sum_bij
            (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (Fintype.card n)))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Fintype.card n) → ℕ) h))
            (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, Fin.ext rfl⟩)
            (fun j hj ↦ ?_)
          have hj' : (j : ℕ) < Fintype.card n := (Finset.mem_filter.mp hj).2
          simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V, d, Matrix.of_apply]
          split_ifs; ring
  exact ((posSemidef_and_rank_le_iff_exists_mul_diagonal_transpose (pcaCov hS₀ k) k).mpr
    ⟨V, d, fun j ↦ by dsimp only [d]; split_ifs with hj; exacts
      [hS₀.eigenvalues₀_nonneg ⟨j, hj⟩, le_rfl], hfac⟩).2

/-- The conventional PCA covariance split `(pcaCov hS₀ k, pcaResidual hS₀ k)` is feasible for the
outer Prescriptive PCA optimization problem `PPCAFeasible S₀ k`. -/
theorem ppcaFeasible_pcaSplit {n : Type*} [Fintype n] [DecidableEq n] {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) :
    PPCAFeasible S₀ k (pcaCov hS₀ k) (pcaResidual hS₀ k) :=
  ppcaFeasible_iff.mpr ⟨pcaCov_add_pcaResidual hS₀ k, posSemidef_pcaCov hS₀ k,
    posSemidef_pcaResidual hS₀ k, rank_pcaCov_le hS₀ k⟩

/-- The PCA covariance matrix and PCA residual matrix are Frobenius-orthogonal:
`((pcaCov hS₀ k)ᵀ * pcaResidual hS₀ k).trace = 0`. -/
@[simp] theorem trace_pcaCov_transpose_mul_pcaResidual {n : Type*} [Fintype n] [DecidableEq n]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (k : ℕ) :
    ((pcaCov hS₀ k)ᵀ * pcaResidual hS₀ k).trace = 0 := by
  let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  have horth_mat : ∀ i j : Fin (Fintype.card n), i ≠ j →
      Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp * Matrix.vecMulVec (b₀ j).ofLp (b₀ j).ofLp = 0 := by
    intro i j hij
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [Matrix.vecMulVec_apply]
    have hdot : (∑ t : n, (b₀ i).ofLp t * (b₀ j).ofLp t) = 0 := by
      have h0 : inner ℝ (b₀ i) (b₀ j) = 0 := b₀.orthonormal.2 hij
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h0
    calc ∑ t : n, (b₀ i).ofLp r * (b₀ i).ofLp t * ((b₀ j).ofLp t * (b₀ j).ofLp s)
      _ = (b₀ i).ofLp r * (b₀ j).ofLp s * ∑ t : n, (b₀ i).ofLp t * (b₀ j).ofLp t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hdot, mul_zero]
  rw [Matrix.isHermitian_iff_isSymm.mp (posSemidef_pcaCov hS₀ k).isHermitian,
    pcaCov_def, pcaResidual_eq_sum_ge hS₀ k]
  dsimp only
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := by
    have hi' : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
    have hj' : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    intro heq; subst heq; omega
  rw [Matrix.smul_mul, Matrix.mul_smul, horth_mat i j hij, smul_zero, smul_zero,
    Matrix.trace_zero]

/-- At the PCA initialization `(pcaCov hS₀ k, pcaResidual hS₀ k)`, the penalty term vanishes and
`ppcaPrimalObj A b θ (pcaCov hS₀ k) (pcaResidual hS₀ k)` equals
`persistencyBound A b 0 (pcaResidual hS₀ k)`. -/
theorem ppcaPrimalObj_pcaSplit {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (k : ℕ) :
    ppcaPrimalObj A b θ (pcaCov hS₀ k) (pcaResidual hS₀ k) =
      persistencyBound A b 0 (pcaResidual hS₀ k) := by
  rw [ppcaPrimalObj_apply, trace_pcaCov_transpose_mul_pcaResidual, mul_zero, add_zero]

end PCAInitialization

/-! ### 2. Joint SDP objective, alternating algorithm, and convergence -/

section AlternatingAlgorithm

/-- Joint objective `α ⬝ᵥ b + β ⬝ᵥ b² + ν + ⟨Λ + θ S₁, Sₑ⟩` of the Prescriptive PCA SDP
reformulation. -/
def ppcaJointObj {m n : Type*} [Fintype m] [Fintype n] (b : m → ℝ) (θ : ℝ)
    (S₁ Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) : ℝ :=
  persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace

lemma ppcaJointObj_def {m n : Type*} [Fintype m] [Fintype n] (b : m → ℝ) (θ : ℝ)
    (S₁ Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) :
    ppcaJointObj b θ S₁ Sₑ α β ν Λ =
      persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace := by rfl

@[simp, grind =] lemma ppcaJointObj_apply {m n : Type*} [Fintype m] [Fintype n] (b : m → ℝ)
    (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) :
    ppcaJointObj b θ S₁ Sₑ α β ν Λ =
      persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace := by rfl

/-- Linear decoupling identity for Step 2: when `Λ.toMatrix + θ • S₁ = M` and `S₁` is symmetric,
the bilinear term `⟨Λ + θ S₁, Sₑ⟩` reduces to the linear trace `(M * Sₑ).trace`. -/
theorem ppcaJointObj_eq_of_coupling {m n : Type*} [Fintype m] [Fintype n] (b : m → ℝ) (θ : ℝ)
    {S₁ Sₑ M : Matrix n n ℝ} (hS₁ : S₁.IsSymm) (α β : m → ℝ) (ν : ℝ)
    (Λ : Matrix.SymmFrobenius n) (hcoup : Λ.toMatrix + θ • S₁ = M) :
    ppcaJointObj b θ S₁ Sₑ α β ν Λ =
      α ⬝ᵥ b + β ⬝ᵥ (fun i ↦ b i ^ 2) + ν + (M * Sₑ).trace := by
  rw [ppcaJointObj_apply, persistencyDualObj_apply, add_assoc]
  congr 3
  rw [← hcoup, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    hS₁]

/-- Joint feasibility predicate for the outer covariance split `(S₁, Sₑ)` and the repaired inner
dual variables `(α, β, ν, γ, g₃, Λ, G₃₃)`. -/
def PPCAJointFeasible {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (k : ℕ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) : Prop :=
  PPCAFeasible S₀ k S₁ Sₑ ∧ PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃

lemma ppcaJointFeasible_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (k : ℕ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ =
      (PPCAFeasible S₀ k S₁ Sₑ ∧ PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃) := by rfl

@[simp, grind =] lemma ppcaJointFeasible_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {S₀ : Matrix n n ℝ} {k : ℕ} {S₁ Sₑ : Matrix n n ℝ}
    {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n} :
    PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ ↔
      PPCAFeasible S₀ k S₁ Sₑ ∧ PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ := .rfl

/-- Weak duality upper bound: under complete recourse, dual feasibility, and `Sₑ.PosSemidef`,
`ppcaPrimalObj A b θ S₁ Sₑ ≤ ppcaJointObj b θ S₁ Sₑ α β ν Λ` for every dual feasible tuple. -/
theorem ppcaPrimalObj_le_ppcaJointObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (θ : ℝ) (S₁ : Matrix n n ℝ) {Sₑ : Matrix n n ℝ}
    (hSₑ : Sₑ.PosSemidef) {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n}
    (hdual : PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃) :
    ppcaPrimalObj A b θ S₁ Sₑ ≤ ppcaJointObj b θ S₁ Sₑ α β ν Λ := by
  obtain ⟨p₀, Y₀, X₀, hf₀⟩ := (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hSₑ).1
  have hle : persistencyBound A b 0 Sₑ ≤ persistencyDualObj b Sₑ α β ν Λ := by
    rw [persistencyBound_apply]
    exact csSup_le ⟨Y₀.trace, p₀, Y₀, X₀, hf₀, rfl⟩
      fun _ ⟨_, _, _, hf, hv⟩ ↦ hv ▸ persistency_bound_le_persistencyDualObj_repaired hf hdual
  rw [ppcaPrimalObj_apply, ppcaJointObj_apply]
  linarith

/-- Step 1 optimality predicate for Algorithm 1: at fixed `(S₁, Sₑ)`, `(α, β, ν, γ, g₃, Λ, G₃₃)`
minimizes `ppcaJointObj b θ S₁ Sₑ` over `PersistencyDualFeasibleRepaired A`. -/
def IsAlternatingStep1Optimal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) : Prop :=
  PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
    ∀ α' β' ν' γ' g₃' Λ' G₃₃', PersistencyDualFeasibleRepaired A α' β' ν' γ' g₃' Λ' G₃₃' →
      ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤ ppcaJointObj b θ S₁ Sₑ α' β' ν' Λ'

lemma isAlternatingStep1Optimal_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    IsAlternatingStep1Optimal A b θ S₁ Sₑ α β ν γ g₃ Λ G₃₃ =
      (PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
        ∀ α' β' ν' γ' g₃' Λ' G₃₃', PersistencyDualFeasibleRepaired A α' β' ν' γ' g₃' Λ' G₃₃' →
          ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤ ppcaJointObj b θ S₁ Sₑ α' β' ν' Λ') := by rfl

@[simp, grind =] lemma isAlternatingStep1Optimal_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {θ : ℝ} {S₁ Sₑ : Matrix n n ℝ}
    {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n} :
    IsAlternatingStep1Optimal A b θ S₁ Sₑ α β ν γ g₃ Λ G₃₃ ↔
      PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
        ∀ α' β' ν' γ' g₃' Λ' G₃₃', PersistencyDualFeasibleRepaired A α' β' ν' γ' g₃' Λ' G₃₃' →
          ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤ ppcaJointObj b θ S₁ Sₑ α' β' ν' Λ' := .rfl

/-- Under complete recourse, dual feasibility, and `Sₑ.PosSemidef`, a repaired dual-feasible
tuple is Step-1 optimal if and only if its joint objective attains `ppcaPrimalObj A b θ S₁ Sₑ`. -/
theorem isAlternatingStep1Optimal_iff_eq_ppcaPrimalObj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (θ : ℝ) (S₁ : Matrix n n ℝ) {Sₑ : Matrix n n ℝ}
    (hSₑ : Sₑ.PosSemidef) {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n}
    (hdual : PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃) :
    IsAlternatingStep1Optimal A b θ S₁ Sₑ α β ν γ g₃ Λ G₃₃ ↔
      ppcaJointObj b θ S₁ Sₑ α β ν Λ = ppcaPrimalObj A b θ S₁ Sₑ := by
  have hsd := ppcaPrimalObj_eq_sInf_repaired hcr hd hSₑ θ S₁
  obtain ⟨p₀, Y₀, X₀, hf₀⟩ := (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hSₑ).1
  have hbdd : BddBelow {v : ℝ | ∃ α' β' ν' γ' g₃' Λ' G₃₃',
      PersistencyDualFeasibleRepaired A α' β' ν' γ' g₃' Λ' G₃₃' ∧
      persistencyDualObj b Sₑ α' β' ν' Λ' + θ * (S₁ᵀ * Sₑ).trace = v} :=
    ⟨Y₀.trace + θ * (S₁ᵀ * Sₑ).trace, fun _ ⟨_, _, _, _, _, _, _, hd', hv⟩ ↦ by
      rw [← hv]; linarith [persistency_bound_le_persistencyDualObj_repaired hf₀ hd']⟩
  refine ⟨fun hopt ↦ le_antisymm ?_ (ppcaPrimalObj_le_ppcaJointObj hcr hd θ S₁ hSₑ hdual),
    fun heq ↦ ⟨hdual, fun α' β' ν' γ' g₃' Λ' G₃₃' hd' ↦
      heq ▸ ppcaPrimalObj_le_ppcaJointObj hcr hd θ S₁ hSₑ hd'⟩⟩
  rw [hsd]
  exact le_csInf ⟨_, α, β, ν, γ, g₃, Λ, G₃₃, hdual, rfl⟩
    fun _ ⟨α', β', ν', γ', g₃', Λ', G₃₃', hd', hv⟩ ↦ hv ▸ hopt.2 α' β' ν' γ' g₃' Λ' G₃₃' hd'

/-- Step 2 optimality predicate for Algorithm 1: given coupling matrix `M = Λ̂ + θ Σ̂₁`,
`(S₁, Sₑ, α, β, ν, γ, g₃, Λ, G₃₃)` minimizes `ppcaJointObj` subject to `PPCAJointFeasible`
and the linear coupling constraint `Λ.toMatrix + θ • S₁ = M`. -/
def IsAlternatingStep2Optimal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (S₀ : Matrix n n ℝ) (k : ℕ) (θ : ℝ)
    (M : Matrix n n ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) : Prop :=
  PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ ∧ Λ.toMatrix + θ • S₁ = M ∧
    ∀ S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃',
      PPCAJointFeasible A S₀ k S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃' →
      Λ'.toMatrix + θ • S₁' = M →
      ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤ ppcaJointObj b θ S₁' Sₑ' α' β' ν' Λ'

lemma isAlternatingStep2Optimal_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (S₀ : Matrix n n ℝ) (k : ℕ) (θ : ℝ)
    (M : Matrix n n ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (γ g₃ : n → ℝ) (Λ G₃₃ : Matrix.SymmFrobenius n) :
    IsAlternatingStep2Optimal A b S₀ k θ M S₁ Sₑ α β ν γ g₃ Λ G₃₃ =
      (PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ ∧ Λ.toMatrix + θ • S₁ = M ∧
        ∀ S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃',
          PPCAJointFeasible A S₀ k S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃' →
          Λ'.toMatrix + θ • S₁' = M →
          ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤ ppcaJointObj b θ S₁' Sₑ' α' β' ν' Λ') := by rfl

@[simp, grind =] lemma isAlternatingStep2Optimal_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {M : Matrix n n ℝ} {S₁ Sₑ : Matrix n n ℝ}
    {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n} :
    IsAlternatingStep2Optimal A b S₀ k θ M S₁ Sₑ α β ν γ g₃ Λ G₃₃ ↔
      PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ ∧ Λ.toMatrix + θ • S₁ = M ∧
        ∀ S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃',
          PPCAJointFeasible A S₀ k S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃' →
          Λ'.toMatrix + θ • S₁' = M →
          ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤ ppcaJointObj b θ S₁' Sₑ' α' β' ν' Λ' := .rfl

/-- Because the previous iterate `(S₁_prev, Sₑ_prev, α_prev, ..., Λ_prev, G₃₃_prev)` satisfies the
coupling constraint `Λ_prev.toMatrix + θ • S₁_prev = M` trivially, Step 2 never increases the
joint objective. -/
theorem isAlternatingStep2Optimal_le_prev {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {S₁_prev Sₑ_prev : Matrix n n ℝ} {α_prev β_prev : m → ℝ} {ν_prev : ℝ}
    {γ_prev g₃_prev : n → ℝ} {Λ_prev G₃₃_prev : Matrix.SymmFrobenius n}
    (hprev : PPCAJointFeasible A S₀ k S₁_prev Sₑ_prev α_prev β_prev ν_prev γ_prev g₃_prev
      Λ_prev G₃₃_prev)
    {S₁ Sₑ : Matrix n n ℝ} {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n}
    (hstep2 : IsAlternatingStep2Optimal A b S₀ k θ (Λ_prev.toMatrix + θ • S₁_prev)
      S₁ Sₑ α β ν γ g₃ Λ G₃₃) :
    ppcaJointObj b θ S₁ Sₑ α β ν Λ ≤
      ppcaJointObj b θ S₁_prev Sₑ_prev α_prev β_prev ν_prev Λ_prev :=
  hstep2.2.2 S₁_prev Sₑ_prev α_prev β_prev ν_prev γ_prev g₃_prev Λ_prev G₃₃_prev hprev rfl

/-- Valid sequence of Algorithm 1 iterates initialized at `(S₁₀, Sₑ₀)`: at `t = 0` Step 1 solves
the inner dual SDP at `(S₁₀, Sₑ₀)`, and each step `t ↦ t + 1` applies Step 2 with coupling
`Λ_t + θ S₁_t` followed by Step 1 at the updated `(S₁_{t+1}, Sₑ_{t+1})`. -/
def IsAlternatingRun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (S₀ : Matrix n n ℝ) (k : ℕ) (θ : ℝ)
    (S₁₀ Sₑ₀ : Matrix n n ℝ) (S₁ Sₑ : ℕ → Matrix n n ℝ)
    (α β : ℕ → m → ℝ) (ν : ℕ → ℝ) (γ g₃ : ℕ → n → ℝ)
    (Λ G₃₃ : ℕ → Matrix.SymmFrobenius n) : Prop :=
  PPCAFeasible S₀ k S₁₀ Sₑ₀ ∧ S₁ 0 = S₁₀ ∧ Sₑ 0 = Sₑ₀ ∧
    IsAlternatingStep1Optimal A b θ (S₁ 0) (Sₑ 0) (α 0) (β 0) (ν 0) (γ 0) (g₃ 0) (Λ 0) (G₃₃ 0) ∧
    ∀ t : ℕ,
      (∃ α' β' ν' γ' g₃' Λ' G₃₃',
        IsAlternatingStep2Optimal A b S₀ k θ ((Λ t).toMatrix + θ • S₁ t)
          (S₁ (t + 1)) (Sₑ (t + 1)) α' β' ν' γ' g₃' Λ' G₃₃') ∧
      IsAlternatingStep1Optimal A b θ (S₁ (t + 1)) (Sₑ (t + 1))
        (α (t + 1)) (β (t + 1)) (ν (t + 1)) (γ (t + 1)) (g₃ (t + 1)) (Λ (t + 1)) (G₃₃ (t + 1))

lemma isAlternatingRun_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (S₀ : Matrix n n ℝ) (k : ℕ) (θ : ℝ)
    (S₁₀ Sₑ₀ : Matrix n n ℝ) (S₁ Sₑ : ℕ → Matrix n n ℝ)
    (α β : ℕ → m → ℝ) (ν : ℕ → ℝ) (γ g₃ : ℕ → n → ℝ)
    (Λ G₃₃ : ℕ → Matrix.SymmFrobenius n) :
    IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃ =
      (PPCAFeasible S₀ k S₁₀ Sₑ₀ ∧ S₁ 0 = S₁₀ ∧ Sₑ 0 = Sₑ₀ ∧
        IsAlternatingStep1Optimal A b θ (S₁ 0) (Sₑ 0) (α 0) (β 0) (ν 0) (γ 0) (g₃ 0)
          (Λ 0) (G₃₃ 0) ∧
        ∀ t : ℕ,
          (∃ α' β' ν' γ' g₃' Λ' G₃₃',
            IsAlternatingStep2Optimal A b S₀ k θ ((Λ t).toMatrix + θ • S₁ t)
              (S₁ (t + 1)) (Sₑ (t + 1)) α' β' ν' γ' g₃' Λ' G₃₃') ∧
          IsAlternatingStep1Optimal A b θ (S₁ (t + 1)) (Sₑ (t + 1))
            (α (t + 1)) (β (t + 1)) (ν (t + 1)) (γ (t + 1)) (g₃ (t + 1))
            (Λ (t + 1)) (G₃₃ (t + 1))) := by rfl

/-- Every iterate of `IsAlternatingRun` satisfies `PPCAJointFeasible`. -/
theorem ppcaJointFeasible_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ} {α β : ℕ → m → ℝ} {ν : ℕ → ℝ}
    {γ g₃ : ℕ → n → ℝ} {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) (t : ℕ) :
    PPCAJointFeasible A S₀ k (S₁ t) (Sₑ t) (α t) (β t) (ν t) (γ t) (g₃ t) (Λ t) (G₃₃ t) := by
  rcases hrun with ⟨hinit, hS10, hSe0, hstep1_0, hstep⟩
  cases t with
  | zero => exact ⟨hS10 ▸ hSe0 ▸ hinit, hstep1_0.1⟩
  | succ t =>
    obtain ⟨⟨_, _, _, _, _, _, _, hstep2⟩, hstep1⟩ := hstep t
    exact ⟨hstep2.1.1, hstep1.1⟩

/-- Under complete recourse, dual feasibility, and `S₀.PosSemidef`, the joint objective along
`IsAlternatingRun` equals `ppcaPrimalObj A b θ (S₁ t) (Sₑ t)` at every iteration `t`. -/
theorem ppcaJointObj_eq_ppcaPrimalObj_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ} {α β : ℕ → m → ℝ} {ν : ℕ → ℝ}
    {γ g₃ : ℕ → n → ℝ} {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) (t : ℕ) :
    ppcaJointObj b θ (S₁ t) (Sₑ t) (α t) (β t) (ν t) (Λ t) =
      ppcaPrimalObj A b θ (S₁ t) (Sₑ t) := by
  have hfeas := ppcaJointFeasible_of_isAlternatingRun hrun t
  have hSₑ : (Sₑ t).PosSemidef := (ppcaFeasible_iff.mp hfeas.1).2.2.1
  rcases hrun with ⟨_, _, _, hstep1_0, hstep⟩
  cases t with
  | zero =>
    exact (isAlternatingStep1Optimal_iff_eq_ppcaPrimalObj hcr hd θ (S₁ 0) hSₑ hfeas.2).mp hstep1_0
  | succ t =>
    exact (isAlternatingStep1Optimal_iff_eq_ppcaPrimalObj hcr hd θ (S₁ (t + 1)) hSₑ hfeas.2).mp
      (hstep t).2

/-- Monotone descent of the joint objective along Algorithm 1 (`Antitone`). -/
theorem antitone_ppcaJointObj_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ} {α β : ℕ → m → ℝ} {ν : ℕ → ℝ}
    {γ g₃ : ℕ → n → ℝ} {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) :
    Antitone (fun t ↦ ppcaJointObj b θ (S₁ t) (Sₑ t) (α t) (β t) (ν t) (Λ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hprev := ppcaJointFeasible_of_isAlternatingRun hrun t
  obtain ⟨⟨α', β', ν', γ', g₃', Λ', G₃₃', hstep2⟩, hstep1⟩ := hrun.2.2.2.2 t
  have h1 := hstep1.2 α' β' ν' γ' g₃' Λ' G₃₃' hstep2.1.2
  have h2 := isAlternatingStep2Optimal_le_prev hprev hstep2
  exact h1.trans h2

/-- Monotone descent of the outer Prescriptive PCA objective `ppcaPrimalObj` along Algorithm 1. -/
theorem antitone_ppcaPrimalObj_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ} {α β : ℕ → m → ℝ} {ν : ℕ → ℝ}
    {γ g₃ : ℕ → n → ℝ} {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) :
    Antitone (fun t ↦ ppcaPrimalObj A b θ (S₁ t) (Sₑ t)) := by
  intro i j hij
  dsimp only
  rw [← ppcaJointObj_eq_ppcaPrimalObj_of_isAlternatingRun hcr hd hrun i,
    ← ppcaJointObj_eq_ppcaPrimalObj_of_isAlternatingRun hcr hd hrun j]
  exact antitone_ppcaJointObj_of_isAlternatingRun hrun hij

private lemma neg_abs_mul_trace_le_ppcaPrimalObj {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef)
    (k : ℕ) (θ : ℝ) {S₁ Sₑ : Matrix n n ℝ} (hF : PPCAFeasible S₀ k S₁ Sₑ) :
    -|θ| * (S₀ * S₀).trace ≤ ppcaPrimalObj A b θ S₁ Sₑ := by
  rw [ppcaFeasible_iff] at hF
  have hS₁_sym : S₁ᵀ = S₁ := Matrix.isHermitian_iff_isSymm.mp hF.2.1.isHermitian
  have h0 : 0 ≤ (S₁ᵀ * Sₑ).trace := hS₁_sym ▸ hF.2.1.trace_mul_nonneg hF.2.2.1
  have hle : (S₁ᵀ * Sₑ).trace ≤ (S₀ * S₀).trace := by
    rw [hS₁_sym, show Sₑ = S₀ - S₁ from eq_sub_of_add_eq' hF.1, Matrix.mul_sub, Matrix.trace_sub]
    have htr : (S₀ * S₀).trace = (S₁ * S₀).trace + (Sₑ * S₀).trace := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, hF.1]
    linarith [hF.2.1.trace_mul_nonneg hF.2.1, hF.2.2.1.trace_mul_nonneg hS₀]
  rw [ppcaPrimalObj_apply]
  linarith [mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (abs_nonneg θ)),
    mul_le_mul_of_nonneg_right (neg_abs_le θ) h0,
    (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hF.2.2.1).2]

/-- Convergence of the outer Prescriptive PCA objective sequence along Algorithm 1 under complete
recourse, dual feasibility, and `S₀.PosSemidef`. -/
theorem tendsto_ppcaPrimalObj_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef)
    {k : ℕ} {θ : ℝ} {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ}
    {α β : ℕ → m → ℝ} {ν : ℕ → ℝ} {γ g₃ : ℕ → n → ℝ}
    {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) :
    ∃ L : ℝ, Filter.Tendsto (fun t ↦ ppcaPrimalObj A b θ (S₁ t) (Sₑ t))
      Filter.atTop (nhds L) := by
  have hant := antitone_ppcaPrimalObj_of_isAlternatingRun hcr hd hrun
  have hbdd : BddBelow (Set.range fun t ↦ ppcaPrimalObj A b θ (S₁ t) (Sₑ t)) :=
    ⟨-|θ| * (S₀ * S₀).trace, by
      rintro _ ⟨t, rfl⟩
      exact neg_abs_mul_trace_le_ppcaPrimalObj hcr hd hS₀ k θ
        (ppcaJointFeasible_of_isAlternatingRun hrun t).1⟩
  exact ⟨⨅ t, ppcaPrimalObj A b θ (S₁ t) (Sₑ t), tendsto_atTop_ciInf hant hbdd⟩

/-- Convergence of the joint SDP objective sequence along Algorithm 1 under complete recourse,
dual feasibility, and `S₀.PosSemidef`. -/
theorem tendsto_ppcaJointObj_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef)
    {k : ℕ} {θ : ℝ} {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ}
    {α β : ℕ → m → ℝ} {ν : ℕ → ℝ} {γ g₃ : ℕ → n → ℝ}
    {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) :
    ∃ L : ℝ, Filter.Tendsto (fun t ↦ ppcaJointObj b θ (S₁ t) (Sₑ t) (α t) (β t) (ν t) (Λ t))
      Filter.atTop (nhds L) := by
  obtain ⟨L, hL⟩ := tendsto_ppcaPrimalObj_of_isAlternatingRun hcr hd hS₀ hrun
  refine ⟨L, ?_⟩
  simpa only [ppcaJointObj_eq_ppcaPrimalObj_of_isAlternatingRun hcr hd hrun] using hL

/-- PCA initialization superiority guarantee: when Algorithm 1 is initialized with the PCA
covariance split `(pcaCov hS₀ k, pcaResidual hS₀ k)`, every iterate `t` (even upon early
termination) is feasible and achieves a worst-case expected recourse bound no worse than PCA. -/
theorem ppcaPrimalObj_le_pca_of_isAlternatingRun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef)
    {k : ℕ} {θ : ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ} {α β : ℕ → m → ℝ} {ν : ℕ → ℝ}
    {γ g₃ : ℕ → n → ℝ} {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ (pcaCov hS₀ k) (pcaResidual hS₀ k) S₁ Sₑ α β ν γ g₃ Λ G₃₃)
    (t : ℕ) :
    ppcaPrimalObj A b θ (S₁ t) (Sₑ t) ≤ persistencyBound A b 0 (pcaResidual hS₀ k) := by
  have hle := antitone_ppcaPrimalObj_of_isAlternatingRun hcr hd hrun (Nat.zero_le t)
  dsimp only at hle
  rw [hrun.2.1, hrun.2.2.1, ppcaPrimalObj_pcaSplit] at hle
  exact hle

/-- Termination stationarity: if an Algorithm 1 iteration yields no strict objective decrease
(`f (t + 1) = f t`), then the current iterate `(S₁ t, Sₑ t, α t, ..., Λ t, G₃₃ t)` already
attains the Step 2 subproblem optimum. -/
theorem isAlternatingStep2Optimal_self_of_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} {k : ℕ} {θ : ℝ}
    {S₁₀ Sₑ₀ : Matrix n n ℝ} {S₁ Sₑ : ℕ → Matrix n n ℝ} {α β : ℕ → m → ℝ} {ν : ℕ → ℝ}
    {γ g₃ : ℕ → n → ℝ} {Λ G₃₃ : ℕ → Matrix.SymmFrobenius n}
    (hrun : IsAlternatingRun A b S₀ k θ S₁₀ Sₑ₀ S₁ Sₑ α β ν γ g₃ Λ G₃₃) (t : ℕ)
    (heq : ppcaJointObj b θ (S₁ (t + 1)) (Sₑ (t + 1)) (α (t + 1)) (β (t + 1)) (ν (t + 1))
        (Λ (t + 1)) =
      ppcaJointObj b θ (S₁ t) (Sₑ t) (α t) (β t) (ν t) (Λ t)) :
    IsAlternatingStep2Optimal A b S₀ k θ ((Λ t).toMatrix + θ • S₁ t)
      (S₁ t) (Sₑ t) (α t) (β t) (ν t) (γ t) (g₃ t) (Λ t) (G₃₃ t) := by
  have hprev := ppcaJointFeasible_of_isAlternatingRun hrun t
  obtain ⟨⟨α', β', ν', γ', g₃', Λ', G₃₃', hstep2⟩, hstep1⟩ := hrun.2.2.2.2 t
  have hle : ppcaJointObj b θ (S₁ t) (Sₑ t) (α t) (β t) (ν t) (Λ t) ≤
      ppcaJointObj b θ (S₁ (t + 1)) (Sₑ (t + 1)) α' β' ν' Λ' :=
    heq ▸ hstep1.2 α' β' ν' γ' g₃' Λ' G₃₃' hstep2.1.2
  exact ⟨hprev, rfl, fun S₁' Sₑ' α'' β'' ν'' γ'' g₃'' Λ'' G₃₃'' hf' hc' ↦
    hle.trans (hstep2.2.2 S₁' Sₑ' α'' β'' ν'' γ'' g₃'' Λ'' G₃₃'' hf' hc')⟩

end AlternatingAlgorithm

/-! ### 3. Regularized Prescriptive PCA formulation -/

section RegularizedPPCA

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of the PCA residual `pcaResidual hS₀ k` equals the sum of squared
discarded eigenvalues `∑_{i ≥ k} λ_i(S₀)²`. -/
theorem norm_pcaResidual_sq {n : Type*} [Fintype n] [DecidableEq n]
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (k : ℕ) :
    ‖pcaResidual hS₀ k‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ k ≤ (i : ℕ)),
        hS₀.isHermitian.eigenvalues₀ i ^ 2 := by
  let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  have horth_mat : ∀ i j : Fin (Fintype.card n),
      Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp * Matrix.vecMulVec (b₀ j).ofLp (b₀ j).ofLp =
        if i = j then Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp else 0 := by
    intro i j
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply]
    have hdot : (∑ t : n, (b₀ i).ofLp t * (b₀ j).ofLp t) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have h1 : inner ℝ (b₀ i) (b₀ i) = 1 := by
          rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 i, one_pow]
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h1
      · simp only [hij, ↓reduceIte]
        have h0 : inner ℝ (b₀ i) (b₀ j) = 0 := b₀.orthonormal.2 hij
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h0
    have hsum : (∑ t : n, (b₀ i).ofLp r * (b₀ i).ofLp t * ((b₀ j).ofLp t * (b₀ j).ofLp s)) =
        (b₀ i).ofLp r * (b₀ j).ofLp s * ∑ t : n, (b₀ i).ofLp t * (b₀ j).ofLp t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hdot]
    split_ifs with hij
    · subst hij; simp only [Matrix.vecMulVec_apply, mul_one]
    · simp
  have htr_outer (i : Fin (Fintype.card n)) :
      (Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp).trace = 1 := by
    have h1 : inner ℝ (b₀ i) (b₀ i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 i, one_pow]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial] using h1
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.isHermitian_iff_isSymm.mp (posSemidef_pcaResidual hS₀ k).isHermitian,
    pcaResidual_eq_sum_ge hS₀ k]
  dsimp only
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, horth_mat i i]
    simp only [↓reduceIte, Matrix.trace_smul, htr_outer i, smul_eq_mul, mul_one, sq]
  · intro j _ hji
    have hij : ¬ i = j := hji.symm
    rw [Matrix.smul_mul, Matrix.mul_smul, horth_mat i j]
    simp only [hij, ↓reduceIte, smul_zero, Matrix.trace_zero]
  · intro hni; exact absurd hi hni

/-- Regularized outer Prescriptive PCA objective
`η * (persistencyBound A b 0 Sₑ + θ * ⟨S₁, Sₑ⟩) + (1 - η) * ‖Sₑ‖_F + ρ * ‖S₁‖_*`. -/
noncomputable def ppcaRegPrimalObj {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ η ρ : ℝ) (S₁ Sₑ : Matrix n n ℝ) : ℝ :=
  η * ppcaPrimalObj A b θ S₁ Sₑ + (1 - η) * ‖Sₑ‖ + ρ * Matrix.nuclearNorm S₁

lemma ppcaRegPrimalObj_def {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ η ρ : ℝ) (S₁ Sₑ : Matrix n n ℝ) :
    ppcaRegPrimalObj A b θ η ρ S₁ Sₑ =
      η * ppcaPrimalObj A b θ S₁ Sₑ + (1 - η) * ‖Sₑ‖ + ρ * Matrix.nuclearNorm S₁ := by rfl

@[simp, grind =] lemma ppcaRegPrimalObj_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ η ρ : ℝ) (S₁ Sₑ : Matrix n n ℝ) :
    ppcaRegPrimalObj A b θ η ρ S₁ Sₑ =
      η * ppcaPrimalObj A b θ S₁ Sₑ + (1 - η) * ‖Sₑ‖ + ρ * Matrix.nuclearNorm S₁ := by rfl

/-- Regularized joint SDP objective
`η * (α ⬝ᵥ b + β ⬝ᵥ b² + ν + ⟨Λ + θ S₁, Sₑ⟩) + (1 - η) * ‖Sₑ‖_F + ρ * ‖S₁‖_*`. -/
noncomputable def ppcaRegJointObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : m → ℝ) (θ η ρ : ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) : ℝ :=
  η * ppcaJointObj b θ S₁ Sₑ α β ν Λ + (1 - η) * ‖Sₑ‖ + ρ * Matrix.nuclearNorm S₁

lemma ppcaRegJointObj_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : m → ℝ) (θ η ρ : ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) :
    ppcaRegJointObj b θ η ρ S₁ Sₑ α β ν Λ =
      η * ppcaJointObj b θ S₁ Sₑ α β ν Λ + (1 - η) * ‖Sₑ‖ +
        ρ * Matrix.nuclearNorm S₁ := by rfl

@[simp, grind =] lemma ppcaRegJointObj_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : m → ℝ) (θ η ρ : ℝ) (S₁ Sₑ : Matrix n n ℝ)
    (α β : m → ℝ) (ν : ℝ) (Λ : Matrix.SymmFrobenius n) :
    ppcaRegJointObj b θ η ρ S₁ Sₑ α β ν Λ =
      η * ppcaJointObj b θ S₁ Sₑ α β ν Λ + (1 - η) * ‖Sₑ‖ +
        ρ * Matrix.nuclearNorm S₁ := by rfl

/-- Setting `η = 1` and `ρ = 0` recovers the unregularized Prescriptive PCA objective. -/
theorem ppcaRegPrimalObj_one_zero {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) :
    ppcaRegPrimalObj A b θ 1 0 S₁ Sₑ = ppcaPrimalObj A b θ S₁ Sₑ := by
  simp [ppcaRegPrimalObj_apply]

/-- Setting `η = 1` and `ρ = 0` recovers the unregularized joint SDP objective. -/
theorem ppcaRegJointObj_one_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) (α β : m → ℝ) (ν : ℝ)
    (Λ : Matrix.SymmFrobenius n) :
    ppcaRegJointObj b θ 1 0 S₁ Sₑ α β ν Λ = ppcaJointObj b θ S₁ Sₑ α β ν Λ := by
  simp [ppcaRegJointObj_apply]

/-- Setting `η = 0` and `ρ = 0` recovers the conventional PCA Frobenius reconstruction error
`‖Sₑ‖`. -/
theorem ppcaRegPrimalObj_zero_zero {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n m ℝ) (b : m → ℝ) (θ : ℝ) (S₁ Sₑ : Matrix n n ℝ) :
    ppcaRegPrimalObj A b θ 0 0 S₁ Sₑ = ‖Sₑ‖ := by
  simp [ppcaRegPrimalObj_apply]

/-- Strong duality for the regularized Prescriptive PCA problem: for every `η ≥ 0` and `ρ : ℝ`,
under complete recourse, dual feasibility, and `S₀.PosSemidef`, the regularized primal infimum
equals the regularized joint SDP infimum. -/
theorem sInf_ppcaRegPrimalObj_eq_sInf_repaired {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef)
    (k : ℕ) (θ : ℝ) {η : ℝ} (hη : 0 ≤ η) (ρ : ℝ) :
    sInf {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧ ppcaRegPrimalObj A b θ η ρ S₁ Sₑ = v} =
      sInf {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃,
        PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ ∧
        ppcaRegJointObj b θ η ρ S₁ Sₑ α β ν Λ = v} := by
  let Primal := {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧
    ppcaRegPrimalObj A b θ η ρ S₁ Sₑ = v}
  let Joint := {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃,
    PPCAJointFeasible A S₀ k S₁ Sₑ α β ν γ g₃ Λ G₃₃ ∧
    ppcaRegJointObj b θ η ρ S₁ Sₑ α β ν Λ = v}
  obtain ⟨α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀⟩ := exists_persistencyDualFeasibleRepaired hcr
  have hlb_reg {S₁ Sₑ : Matrix n n ℝ} (hF : PPCAFeasible S₀ k S₁ Sₑ) :
      η * (-|θ| * (S₀ * S₀).trace) - |1 - η| * ‖S₀‖ - |ρ| * S₀.trace ≤
        ppcaRegPrimalObj A b θ η ρ S₁ Sₑ := by
    have h1 := mul_le_mul_of_nonneg_left
      (neg_abs_mul_trace_le_ppcaPrimalObj hcr hd hS₀ k θ hF) hη
    rw [ppcaFeasible_iff] at hF
    have hFrob_le : ‖Sₑ‖ ≤ ‖S₀‖ := by
      have hsq : ‖Sₑ‖ ^ 2 ≤ ‖S₀‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
          Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
          Matrix.isHermitian_iff_isSymm.mp hF.2.2.1.isHermitian,
          Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian]
        have hS₁_sym := Matrix.isHermitian_iff_isSymm.mp hF.2.1.isHermitian
        have hSₑ_sym := Matrix.isHermitian_iff_isSymm.mp hF.2.2.1.isHermitian
        have hS₀_eq : S₀ * S₀ = S₁ * S₁ + S₁ * Sₑ + Sₑ * S₁ + Sₑ * Sₑ := by
          rw [← hF.1]; noncomm_ring
        rw [hS₀_eq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
        have h1' : 0 ≤ (S₁ * S₁).trace := hS₁_sym ▸ hF.2.1.trace_mul_nonneg hF.2.1
        have h2' : 0 ≤ (S₁ * Sₑ).trace := hS₁_sym ▸ hF.2.1.trace_mul_nonneg hF.2.2.1
        have h3' : 0 ≤ (Sₑ * S₁).trace := hSₑ_sym ▸ hF.2.2.1.trace_mul_nonneg hF.2.1
        linarith
      exact le_of_sq_le_sq hsq (norm_nonneg S₀)
    have hNuc_le : Matrix.nuclearNorm S₁ ≤ S₀.trace := by
      rw [Matrix.nuclearNorm_of_posSemidef hF.2.1, ← hF.1, Matrix.trace_add]
      have htr_e : 0 ≤ Sₑ.trace := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have h := hF.2.2.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
      linarith
    have h2 : -|1 - η| * ‖S₀‖ ≤ (1 - η) * ‖Sₑ‖ := by
      calc -|1 - η| * ‖S₀‖
        _ ≤ -|1 - η| * ‖Sₑ‖ :=
            mul_le_mul_of_nonpos_left hFrob_le (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ (1 - η) * ‖Sₑ‖ :=
            mul_le_mul_of_nonneg_right (neg_abs_le _) (norm_nonneg Sₑ)
    have h3 : -|ρ| * S₀.trace ≤ ρ * Matrix.nuclearNorm S₁ := by
      calc -|ρ| * S₀.trace
        _ ≤ -|ρ| * Matrix.nuclearNorm S₁ :=
            mul_le_mul_of_nonpos_left hNuc_le (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ ρ * Matrix.nuclearNorm S₁ :=
            mul_le_mul_of_nonneg_right (neg_abs_le _) (Matrix.nuclearNorm_nonneg S₁)
    rw [ppcaRegPrimalObj_apply]; linarith
  have hP_bdd : BddBelow Primal := ⟨_, fun _ ⟨_, _, hF, hv⟩ ↦ hv ▸ hlb_reg hF⟩
  have hJ_bdd : BddBelow Joint := ⟨_, fun _ ⟨S₁, Sₑ, α, β, ν, γ, g₃, Λ, G₃₃, hJF, hv⟩ ↦ by
    rw [← hv]
    have hle := mul_le_mul_of_nonneg_left
      (ppcaPrimalObj_le_ppcaJointObj hcr hd θ S₁ (ppcaFeasible_iff.mp hJF.1).2.2.1 hJF.2) hη
    exact (hlb_reg hJF.1).trans
      (by simp only [ppcaRegPrimalObj_apply, ppcaRegJointObj_apply]; linarith)⟩
  refine le_antisymm
    (le_csInf ⟨_, 0, S₀, α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀,
      ⟨ppcaFeasible_zero_self hS₀ k, hdual₀⟩, rfl⟩ ?_)
    (le_csInf ⟨_, 0, S₀, ppcaFeasible_zero_self hS₀ k, rfl⟩ ?_)
  · rintro _ ⟨S₁, Sₑ, α, β, ν, γ, g₃, Λ, G₃₃, hJF, rfl⟩
    refine (csInf_le hP_bdd ⟨S₁, Sₑ, hJF.1, rfl⟩).trans ?_
    simp only [ppcaRegPrimalObj_apply, ppcaRegJointObj_apply]
    linarith [mul_le_mul_of_nonneg_left
      (ppcaPrimalObj_le_ppcaJointObj hcr hd θ S₁ (ppcaFeasible_iff.mp hJF.1).2.2.1 hJF.2) hη]
  · rintro _ ⟨S₁, Sₑ, hF, rfl⟩
    have hSₑ := (ppcaFeasible_iff.mp hF).2.2.1
    have hinner := ppcaPrimalObj_eq_sInf_repaired hcr hd hSₑ θ S₁
    let Inner := {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
      persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v}
    have hInner_bdd : BddBelow Inner := ⟨ppcaPrimalObj A b θ S₁ Sₑ,
      fun _ ⟨_, _, _, _, _, _, _, hd', hv⟩ ↦
        hv ▸ ppcaPrimalObj_le_ppcaJointObj hcr hd θ S₁ hSₑ hd'⟩
    have hInner_ne : Inner.Nonempty := ⟨_, α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀, rfl⟩
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · exact csInf_le hJ_bdd ⟨S₁, Sₑ, α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, ⟨hF, hdual₀⟩,
        by simp [ppcaRegPrimalObj_apply, ppcaRegJointObj_apply]⟩
    · have hle_all : ∀ u ∈ Inner, sInf Joint ≤
          η * u + (1 - η) * ‖Sₑ‖ + ρ * Matrix.nuclearNorm S₁ := by
        rintro _ ⟨α, β, ν, γ, g₃, Λ, G₃₃, hd', rfl⟩
        exact csInf_le hJ_bdd ⟨S₁, Sₑ, α, β, ν, γ, g₃, Λ, G₃₃, ⟨hF, hd'⟩, rfl⟩
      have h1 : ∀ u ∈ Inner,
          (sInf Joint - (1 - η) * ‖Sₑ‖ - ρ * Matrix.nuclearNorm S₁) / η ≤ u := by
        intro u hu
        rw [div_le_iff₀ hη_pos]
        linarith [hle_all u hu]
      have h2 := le_csInf hInner_ne h1
      rw [div_le_iff₀ hη_pos, ← hinner] at h2
      rw [ppcaRegPrimalObj_apply]
      linarith

end RegularizedPPCA

/-! ### 4. Non-degenerate intended-domain witness -/

section AlternatingWitness

private lemma witness_eigensplit
    (hS₀ : (Matrix.of ![![5, 3], ![3, 5]] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    pcaCov hS₀ 1 = Matrix.of ![![4, 4], ![4, 4]] ∧
      pcaResidual hS₀ 1 = Matrix.of ![![1, -1], ![-1, 1]] := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 3], ![3, 5]]
  let b₀ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.isHermitian).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 2))
  let P : Fin (Fintype.card (Fin 2)) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ Matrix.vecMulVec (b₀ i).ofLp (b₀ i).ofLp
  let lam : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ hS₀.isHermitian.eigenvalues₀ i
  have hspec : S₀ = lam 0 • P 0 + lam 1 • P 1 := by
    have hs := isHermitian_eq_sum_eigenvalues₀_smul_vecMulVec hS₀.isHermitian
    dsimp only at hs
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = insert 0 {1} := by
      decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton] at hs
    exact hs
  have horth (i j : Fin (Fintype.card (Fin 2))) : P i * P j = if i = j then P i else 0 := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [P, Matrix.vecMulVec_apply]
    have hdot : (∑ t : Fin 2, (b₀ i).ofLp t * (b₀ j).ofLp t) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have h1 : inner ℝ (b₀ i) (b₀ i) = 1 := by
          rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 i, one_pow]
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h1
      · simp only [hij, ↓reduceIte]
        have h0 : inner ℝ (b₀ i) (b₀ j) = 0 := b₀.orthonormal.2 hij
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h0
    have hsum : (∑ t : Fin 2, (b₀ i).ofLp r * (b₀ i).ofLp t *
        ((b₀ j).ofLp t * (b₀ j).ofLp s)) =
        (b₀ i).ofLp r * (b₀ j).ofLp s * ∑ t : Fin 2, (b₀ i).ofLp t * (b₀ j).ofLp t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hdot]
    split_ifs with hij
    · subst hij; simp only [Matrix.vecMulVec_apply, mul_one]
    · simp
  have htrP (i : Fin (Fintype.card (Fin 2))) : (P i).trace = 1 := by
    have h1 : inner ℝ (b₀ i) (b₀ i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 i, one_pow]
    simpa only [Matrix.trace, Matrix.diag_apply, P, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial] using h1
  have htr1 : lam 0 + lam 1 = 10 := by
    have h1 := congrArg Matrix.trace hspec
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrP 0, htrP 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    have h0 : S₀.trace = 10 := by
      simp [Matrix.trace, Fin.sum_univ_two, S₀]; norm_num
    linarith
  have hsq_spec : S₀ * S₀ = lam 0 ^ 2 • P 0 + lam 1 ^ 2 • P 1 := by
    rw [hspec]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, horth]
    simp [sq]
  have htr2 : lam 0 ^ 2 + lam 1 ^ 2 = 68 := by
    have h1 := congrArg Matrix.trace hsq_spec
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrP 0, htrP 1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    have h0 : (S₀ * S₀).trace = 68 := by
      simp [Matrix.trace, Fin.sum_univ_two, S₀]; norm_num
    linarith
  have hant : lam 1 ≤ lam 0 := hS₀.isHermitian.eigenvalues₀_antitone (by decide)
  have hlam0 : lam 0 = 8 := by nlinarith
  have hmul0 : S₀ * P 0 = (8 : ℝ) • P 0 := by
    rw [hspec, add_mul, Matrix.smul_mul, Matrix.smul_mul, horth 0 0, horth 1 0]
    simp [hlam0]
  have hv_norm : (b₀ 0).ofLp 0 ^ 2 + (b₀ 0).ofLp 1 ^ 2 = 1 := by
    have h1 : inner ℝ (b₀ 0) (b₀ 0) = 1 := by
      rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 0, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    nlinarith
  have he00 : 5 * ((b₀ 0).ofLp 0 * (b₀ 0).ofLp 0) + 3 * ((b₀ 0).ofLp 1 * (b₀ 0).ofLp 0) =
      8 * ((b₀ 0).ofLp 0 * (b₀ 0).ofLp 0) := by
    have h1 := congrFun (congrFun hmul0 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp only [S₀, P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have he01 : 5 * ((b₀ 0).ofLp 0 * (b₀ 0).ofLp 1) + 3 * ((b₀ 0).ofLp 1 * (b₀ 0).ofLp 1) =
      8 * ((b₀ 0).ofLp 0 * (b₀ 0).ofLp 1) := by
    have h1 := congrFun (congrFun hmul0 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp only [S₀, P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have hv1 : (b₀ 0).ofLp 1 = (b₀ 0).ofLp 0 := by nlinarith
  have hv0 : (b₀ 0).ofLp 0 ^ 2 = 1 / 2 := by nlinarith
  have hpca1 : pcaCov hS₀ 1 = Matrix.of ![![4, 4], ![4, 4]] := by
    rw [pcaCov_def]; dsimp only
    have hfilt : (Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ (i : ℕ) < 1)) =
        {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
    change lam 0 • P 0 = Matrix.of ![![4, 4], ![4, 4]]
    have hbr (r : Fin 2) : (b₀ 0).ofLp r = (b₀ 0).ofLp 0 := by
      fin_cases r
      · rfl
      · exact hv1
    have hP0 (r s : Fin 2) : (lam 0 • P 0) r s = 4 := by
      simp only [P, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hlam0]
      rw [hbr r, hbr s, ← sq]
      linarith [hv0]
    ext r s
    rw [hP0 r s]
    fin_cases r <;> fin_cases s <;> simp
  have hpca_e : pcaResidual hS₀ 1 = Matrix.of ![![1, -1], ![-1, 1]] := by
    rw [pcaResidual_def, hpca1]
    ext r s; fin_cases r <;> fin_cases s <;> simp <;> norm_num
  exact ⟨hpca1, hpca_e⟩

private abbrev witnessA : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
private abbrev witnessS₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 3], ![3, 5]]
private abbrev witnessS₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 4], ![4, 4]]
private abbrev witnessSₑ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]

private noncomputable abbrev witnessΛ₀ : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of ![![3 / 8, -1 / 8], ![-1 / 8, 3 / 8]])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply])

private noncomputable abbrev witnessG₃₃₀ : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply])

private lemma witness_dual_and_primal_opt
    (hcr : IsCompleteRecourse witnessA)
    (hd : (dualPolyhedron witnessA ![2]).Nonempty)
    (hSₑ_psd : witnessSₑ.PosSemidef) :
    PersistencyDualFeasibleRepaired witnessA ![-2] ![3 / 4] 2 ![1, 1] ![-1, -1]
        witnessΛ₀ witnessG₃₃₀ ∧
      ppcaJointObj ![2] 1 witnessS₁ witnessSₑ ![-2] ![3 / 4] 2 witnessΛ₀ = 2 ∧
      ppcaPrimalObj witnessA ![2] 1 witnessS₁ witnessSₑ = 2 := by
  have hdual₀ : PersistencyDualFeasibleRepaired witnessA ![-2] ![3 / 4] 2 ![1, 1] ![-1, -1]
      witnessΛ₀ witnessG₃₃₀ := by
    rw [persistencyDualFeasibleRepaired_iff]
    refine ⟨fun j ↦ ?_, fun r s ↦ ?_, ?_⟩
    · fin_cases j <;> simp [witnessA, Matrix.mulVec, dotProduct]
    · have hG₃₃₀_mat : witnessG₃₃₀.toMatrix = Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]] :=
        Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
      rw [hG₃₃₀_mat]
      fin_cases r <;> fin_cases s <;> simp [witnessA] <;> norm_num
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_dualSDPBlockMatrix 2 ((1 / 2 : ℝ) • ![1, 1]) ![-1, -1]
          (-(1 / 2 : ℝ) • 1) witnessΛ₀.isSymm_toMatrix witnessG₃₃₀.isSymm_toMatrix)) fun v ↦ ?_
      simp only [star_trivial]
      have hquad : v ⬝ᵥ (dualSDPBlockMatrix 2 ((1 / 2 : ℝ) • ![1, 1]) ![-1, -1]
          witnessΛ₀.toMatrix (-(1 / 2 : ℝ) • 1) witnessG₃₃₀.toMatrix) *ᵥ v =
          (1 / 8 : ℝ) * (4 * v (.inl ()) + v (.inr (.inl 0)) + v (.inr (.inl 1)) -
            2 * v (.inr (.inr 0)) - 2 * v (.inr (.inr 1))) ^ 2 +
            (1 / 4 : ℝ) * (v (.inr (.inl 0)) - v (.inr (.inl 1)) -
              v (.inr (.inr 0)) + v (.inr (.inr 1))) ^ 2 := by
        dsimp only [witnessΛ₀, witnessG₃₃₀]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
          dualSDPBlockMatrix_inl_inl, dualSDPBlockMatrix_inl_inr_inl,
          dualSDPBlockMatrix_inl_inr_inr, dualSDPBlockMatrix_inr_inl_inl,
          dualSDPBlockMatrix_inr_inl_inr_inl, dualSDPBlockMatrix_inr_inl_inr_inr,
          dualSDPBlockMatrix_inr_inr_inl, dualSDPBlockMatrix_inr_inr_inr_inl,
          dualSDPBlockMatrix_inr_inr_inr_inr, Matrix.one_apply,
          Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num; ring
      rw [hquad]; positivity
  let p_star : Fin 2 → ℝ := ![1, 1]
  let Y_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  let X_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 2]]
  have hpfeas : PersistencyMomentFeasible witnessA ![2] 0 witnessSₑ p_star Y_star X_star := by
    rw [persistencyMomentFeasible_iff]
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · ext i; fin_cases i
      simp [witnessA, p_star, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_two]
      norm_num
    · fin_cases i
      simp [witnessA, X_star, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · fin_cases j <;> simp [p_star]
    · fin_cases i <;> fin_cases j <;> simp [X_star]
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_persistencyMomentMatrix p_star Y_star
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSₑ, Matrix.transpose_apply])
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [X_star, Matrix.transpose_apply])))
        fun v ↦ ?_
      simp only [star_trivial]
      have hquad : v ⬝ᵥ (persistencyMomentMatrix 0 witnessSₑ p_star Y_star X_star) *ᵥ v =
          (v (.inl ()) + v (.inr (.inr 0)) + v (.inr (.inr 1))) ^ 2 +
            (v (.inr (.inl 0)) - v (.inr (.inl 1)) +
              v (.inr (.inr 0)) - v (.inr (.inr 1))) ^ 2 := by
        dsimp only [witnessSₑ, p_star, Y_star, X_star]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
          persistencyMomentMatrix_inl_inl, persistencyMomentMatrix_inl_inr_inl,
          persistencyMomentMatrix_inl_inr_inr, persistencyMomentMatrix_inr_inl_inl,
          persistencyMomentMatrix_inr_inl_inr_inl, persistencyMomentMatrix_inr_inl_inr_inr,
          persistencyMomentMatrix_inr_inr_inl, persistencyMomentMatrix_inr_inr_inr_inl,
          persistencyMomentMatrix_inr_inr_inr_inr, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num; ring
      rw [hquad]; positivity
  have hobj₀ : ppcaJointObj ![2] 1 witnessS₁ witnessSₑ ![-2] ![3 / 4] 2 witnessΛ₀ = 2 := by
    have hΛ₀_mat : witnessΛ₀.toMatrix = Matrix.of ![![3 / 8, -1 / 8], ![-1 / 8, 3 / 8]] :=
      Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
    rw [ppcaJointObj_apply, persistencyDualObj_apply, hΛ₀_mat]
    dsimp only [witnessS₁, witnessSₑ]
    simp only [dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hprimal₀ : ppcaPrimalObj witnessA ![2] 1 witnessS₁ witnessSₑ = 2 := by
    have hpb_ge : (2 : ℝ) ≤ persistencyBound witnessA ![2] 0 witnessSₑ := by
      have htrY : Y_star.trace = 2 := by
        simp [Matrix.trace, Fin.sum_univ_two, Y_star]; norm_num
      calc (2 : ℝ) = Y_star.trace := htrY.symm
        _ ≤ persistencyBound witnessA ![2] 0 witnessSₑ := by
          rw [persistencyBound_apply]
          exact le_csSup (bddAbove_persistencyBound hcr ![2] 0 witnessSₑ)
            ⟨p_star, Y_star, X_star, hpfeas, rfl⟩
    have htr0 : (witnessS₁ᵀ * witnessSₑ).trace = 0 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, witnessS₁, witnessSₑ]
    have hle := ppcaPrimalObj_le_ppcaJointObj hcr hd 1 witnessS₁ hSₑ_psd hdual₀
    rw [ppcaPrimalObj_apply, htr0, mul_zero, add_zero] at hle ⊢
    linarith [hobj₀]
  exact ⟨hdual₀, hobj₀, hprimal₀⟩

private lemma witness_step2_optimal
    (hF_star : PPCAFeasible witnessS₀ 1 witnessS₁ witnessSₑ)
    (hdual₀ : PersistencyDualFeasibleRepaired witnessA ![-2] ![3 / 4] 2 ![1, 1] ![-1, -1]
      witnessΛ₀ witnessG₃₃₀)
    (hobj₀ : ppcaJointObj ![2] 1 witnessS₁ witnessSₑ ![-2] ![3 / 4] 2 witnessΛ₀ = 2) :
    IsAlternatingStep2Optimal witnessA ![2] witnessS₀ 1 1
      (witnessΛ₀.toMatrix + (1 : ℝ) • witnessS₁)
      witnessS₁ witnessSₑ ![-2] ![3 / 4] 2 ![1, 1] ![-1, -1] witnessΛ₀ witnessG₃₃₀ := by
  refine ⟨⟨hF_star, hdual₀⟩, rfl, fun S₁' Sₑ' α' β' ν' γ' g₃' Λ' G₃₃' hJF' hcoup ↦ ?_⟩
  have hF' := ppcaFeasible_iff.mp hJF'.1
  have hd' := persistencyDualFeasibleRepaired_iff.mp hJF'.2
  obtain ⟨V, hV⟩ := (posSemidef_and_rank_le_iff_exists_mul_transpose S₁' 1).mp
    ⟨hF'.2.1, hF'.2.2.2⟩
  have hSₑ'_eq : Sₑ' = witnessS₀ - V * Vᵀ := by
    rw [← hV]; exact eq_sub_of_add_eq' hF'.1
  have hΛ₀_mat : witnessΛ₀.toMatrix = Matrix.of ![![3 / 8, -1 / 8], ![-1 / 8, 3 / 8]] :=
    Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
  have hΛ'_eq : Λ'.toMatrix = witnessΛ₀.toMatrix + (1 : ℝ) • witnessS₁ - (1 : ℝ) • (V * Vᵀ) := by
    rw [← hV]; exact eq_sub_of_add_eq hcoup
  let v₀' : ℝ := V 0 0; let v₁' : ℝ := V 1 0
  let u : Fin 2 → ℝ := ![5 * v₀' - 3 * v₁', -3 * v₀' + 5 * v₁']
  have hu_nn : 0 ≤ u ⬝ᵥ Sₑ' *ᵥ u := by
    simpa only [star_trivial] using hF'.2.2.1.dotProduct_mulVec_nonneg u
  have hu_eq : u ⬝ᵥ Sₑ' *ᵥ u =
      ((v₀' + v₁') ^ 2 + 4 * (v₀' - v₁') ^ 2) *
        (16 - ((v₀' + v₁') ^ 2 + 4 * (v₀' - v₁') ^ 2)) := by
    rw [hSₑ'_eq]
    dsimp only [witnessS₀, u, v₀', v₁']
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hquad_le : (v₀' + v₁') ^ 2 + 4 * (v₀' - v₁') ^ 2 ≤ 16 := by
    rw [hu_eq] at hu_nn
    nlinarith [sq_nonneg (v₀' + v₁'), sq_nonneg (v₀' - v₁')]
  let w₁ : Unit ⊕ Fin 2 ⊕ Fin 2 → ℝ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  let w₂ : Unit ⊕ Fin 2 ⊕ Fin 2 → ℝ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim (![1, -1]) (![1, -1]))
  have hw₁ : 0 ≤ w₁ ⬝ᵥ (dualSDPBlockMatrix ν' ((1 / 2 : ℝ) • γ') g₃' Λ'.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃'.toMatrix) *ᵥ w₁ := by
    simpa only [star_trivial] using hd'.2.2.dotProduct_mulVec_nonneg w₁
  have hw₂ : 0 ≤ w₂ ⬝ᵥ (dualSDPBlockMatrix ν' ((1 / 2 : ℝ) • γ') g₃' Λ'.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃'.toMatrix) *ᵥ w₂ := by
    simpa only [star_trivial] using hd'.2.2.dotProduct_mulVec_nonneg w₂
  have hw₁_eq : w₁ ⬝ᵥ (dualSDPBlockMatrix ν' ((1 / 2 : ℝ) • γ') g₃' Λ'.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃'.toMatrix) *ᵥ w₁ =
      ν' + 2 * (g₃' 0 + g₃' 1) +
        (G₃₃'.toMatrix 0 0 + G₃₃'.toMatrix 0 1 + G₃₃'.toMatrix 1 0 + G₃₃'.toMatrix 1 1) := by
    dsimp only [w₁]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
      Sum.elim_inl, Sum.elim_inr, dualSDPBlockMatrix_inl_inl, dualSDPBlockMatrix_inl_inr_inl,
      dualSDPBlockMatrix_inl_inr_inr, dualSDPBlockMatrix_inr_inl_inl,
      dualSDPBlockMatrix_inr_inl_inr_inl, dualSDPBlockMatrix_inr_inl_inr_inr,
      dualSDPBlockMatrix_inr_inr_inl, dualSDPBlockMatrix_inr_inr_inr_inl,
      dualSDPBlockMatrix_inr_inr_inr_inr, Matrix.one_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hw₂_eq : w₂ ⬝ᵥ (dualSDPBlockMatrix ν' ((1 / 2 : ℝ) • γ') g₃' Λ'.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃'.toMatrix) *ᵥ w₂ =
      (Λ'.toMatrix 0 0 - Λ'.toMatrix 0 1 - Λ'.toMatrix 1 0 + Λ'.toMatrix 1 1) - 2 +
        (G₃₃'.toMatrix 0 0 - G₃₃'.toMatrix 0 1 - G₃₃'.toMatrix 1 0 + G₃₃'.toMatrix 1 1) := by
    dsimp only [w₂]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
      Sum.elim_inl, Sum.elim_inr, dualSDPBlockMatrix_inl_inl, dualSDPBlockMatrix_inl_inr_inl,
      dualSDPBlockMatrix_inl_inr_inr, dualSDPBlockMatrix_inr_inl_inl,
      dualSDPBlockMatrix_inr_inl_inr_inl, dualSDPBlockMatrix_inr_inl_inr_inr,
      dualSDPBlockMatrix_inr_inr_inl, dualSDPBlockMatrix_inr_inr_inr_inl,
      dualSDPBlockMatrix_inr_inr_inr_inr, Matrix.one_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hg0 : g₃' 0 ≤ (1 / 2 : ℝ) * α' 0 := by
    simpa [witnessA, Matrix.mulVec, dotProduct] using hd'.1 0
  have hg1 : g₃' 1 ≤ (1 / 2 : ℝ) * α' 0 := by
    simpa [witnessA, Matrix.mulVec, dotProduct] using hd'.1 1
  have hG00 : G₃₃'.toMatrix 0 0 ≤ β' 0 := by
    simpa [witnessA, rankOneRow_apply, Fin.sum_univ_one] using hd'.2.1 0 0
  have hG11 : G₃₃'.toMatrix 1 1 ≤ β' 0 := by
    simpa [witnessA, rankOneRow_apply, Fin.sum_univ_one] using hd'.2.1 1 1
  have hΛ_diff : Λ'.toMatrix 0 0 - Λ'.toMatrix 0 1 - Λ'.toMatrix 1 0 + Λ'.toMatrix 1 1 =
      1 - (v₀' - v₁') ^ 2 := by
    rw [hΛ'_eq, hΛ₀_mat]
    dsimp only [witnessS₁, v₀', v₁']
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hlin_ge : 1 + (v₀' - v₁') ^ 2 ≤
      α' ⬝ᵥ (![2] : Fin 1 → ℝ) + β' ⬝ᵥ (fun i ↦ (![2] : Fin 1 → ℝ) i ^ 2) + ν' := by
    rw [hw₁_eq] at hw₁; rw [hw₂_eq, hΛ_diff] at hw₂
    simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    linarith
  have htr_eq : ((Λ'.toMatrix + (1 : ℝ) • S₁') * Sₑ').trace =
      67 - ((33 / 8 : ℝ) * (v₀' + v₁') ^ 2 + (1 / 4 : ℝ) * (v₀' - v₁') ^ 2) := by
    rw [hcoup, hSₑ'_eq, hΛ₀_mat]
    dsimp only [witnessS₁, witnessS₀, v₀', v₁']
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hobj₀, ppcaJointObj_apply, persistencyDualObj_apply]
  have hrearr : α' ⬝ᵥ (![2] : Fin 1 → ℝ) + β' ⬝ᵥ (fun i ↦ (![2] : Fin 1 → ℝ) i ^ 2) + ν' +
      (Λ'.toMatrix * Sₑ').trace + (1 : ℝ) * (S₁'ᵀ * Sₑ').trace =
      (α' ⬝ᵥ (![2] : Fin 1 → ℝ) + β' ⬝ᵥ (fun i ↦ (![2] : Fin 1 → ℝ) i ^ 2) + ν') +
        ((Λ'.toMatrix + (1 : ℝ) • S₁') * Sₑ').trace := by
    rw [Matrix.isHermitian_iff_isSymm.mp hF'.2.1.isHermitian,
      add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hrearr, htr_eq]
  nlinarith [sq_nonneg (v₀' + v₁'), sq_nonneg (v₀' - v₁')]

/-- Non-degenerate `Fin 2 × Fin 1` witness for Algorithm 1 with strict dimensionality reduction
(`k = 1 < 2`) and underdetermined recourse (`ker Aᵀ ≠ ⊥`): on `A = Matrix.of ![![1], ![1]]`,
`b = ![2]`, `S₀ = Matrix.of ![![5, 3], ![3, 5]]`, `k = 1`, `θ = 1`, complete recourse, dual
feasibility, `ker Aᵀ ≠ ⊥`, `S₀.PosSemidef`, `pcaCov hS₀ 1 ≠ 0`, and `pcaResidual hS₀ 1 ≠ 0`
hold, and initializing Algorithm 1 at the PCA split `(pcaCov, pcaResidual)` yields a stationary
run with strictly nonzero iterates `S₁ t ≠ 0`, `Sₑ t ≠ 0` attaining the optimal objective `2`. -/
theorem alternatingRun_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 1 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (hS₀ : S₀.PosSemidef),
      A = Matrix.of ![![1], ![1]] ∧ b = ![2] ∧ S₀ = Matrix.of ![![5, 3], ![3, 5]] ∧
      IsCompleteRecourse A ∧ (dualPolyhedron A b).Nonempty ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ Aᵀ *ᵥ v = 0) ∧
      S₀ ≠ 0 ∧ pcaCov hS₀ 1 ≠ 0 ∧ pcaResidual hS₀ 1 ≠ 0 ∧
      ∃ (S₁ Sₑ : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℕ → Fin 1 → ℝ) (ν : ℕ → ℝ)
        (γ g₃ : ℕ → Fin 2 → ℝ) (Λ G₃₃ : ℕ → Matrix.SymmFrobenius (Fin 2)),
        IsAlternatingRun A b S₀ 1 1 (pcaCov hS₀ 1) (pcaResidual hS₀ 1)
          S₁ Sₑ α β ν γ g₃ Λ G₃₃ ∧
          ∀ t, S₁ t ≠ 0 ∧ Sₑ t ≠ 0 ∧ ppcaPrimalObj A b 1 (S₁ t) (Sₑ t) = 2 := by
  have hS₀_sym : witnessS₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessS₀, Matrix.transpose_apply]
  have hS₀ : witnessS₀.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hS₀_sym) fun v ↦ ?_
    simp only [star_trivial]
    have hq : v ⬝ᵥ witnessS₀ *ᵥ v = (2 * v 0 + 2 * v 1) ^ 2 + (v 0 - v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessS₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]; positivity
  have hcr : IsCompleteRecourse witnessA := fun z ↦ ⟨![max (z 0) (z 1)], by
    rw [mem_recoursePrimalFeasible_iff]
    intro j; fin_cases j <;> simp [witnessA, Matrix.mulVec, dotProduct]⟩
  have hd : (dualPolyhedron witnessA ![2]).Nonempty := ⟨![1, 1], by
    rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩
    ext i; fin_cases i
    simp [witnessA, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    norm_num⟩
  have hker : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ witnessAᵀ *ᵥ v = 0 := ⟨![1, -1],
    fun h ↦ one_ne_zero (congrFun h 0),
    by ext i; fin_cases i; simp [witnessA, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two]⟩
  have hS₀_ne : witnessS₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; dsimp [witnessS₀] at h0; norm_num at h0
  obtain ⟨hpca1, hpca_e⟩ := witness_eigensplit hS₀
  have hS₁_ne : witnessS₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; dsimp [witnessS₁] at h0; norm_num at h0
  have hSₑ_ne : witnessSₑ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; dsimp [witnessSₑ] at h0; norm_num at h0
  have hF_star : PPCAFeasible witnessS₀ 1 witnessS₁ witnessSₑ := by
    have h := ppcaFeasible_pcaSplit hS₀ 1
    rw [hpca1, hpca_e] at h; exact h
  have hSₑ_psd : witnessSₑ.PosSemidef := (ppcaFeasible_iff.mp hF_star).2.2.1
  obtain ⟨hdual₀, hobj₀, hprimal₀⟩ := witness_dual_and_primal_opt hcr hd hSₑ_psd
  have hstep1 : IsAlternatingStep1Optimal witnessA ![2] 1 witnessS₁ witnessSₑ
      ![-2] ![3 / 4] 2 ![1, 1] ![-1, -1] witnessΛ₀ witnessG₃₃₀ :=
    (isAlternatingStep1Optimal_iff_eq_ppcaPrimalObj hcr hd 1 witnessS₁ hSₑ_psd hdual₀).mpr
      (hobj₀.trans hprimal₀.symm)
  have hstep2 := witness_step2_optimal hF_star hdual₀ hobj₀
  refine ⟨witnessA, ![2], witnessS₀, hS₀, rfl, rfl, rfl, hcr, hd, hker, hS₀_ne,
    by rw [hpca1]; exact hS₁_ne, by rw [hpca_e]; exact hSₑ_ne,
    fun _ ↦ witnessS₁, fun _ ↦ witnessSₑ, fun _ ↦ ![-2], fun _ ↦ ![3 / 4], fun _ ↦ 2,
    fun _ ↦ ![1, 1], fun _ ↦ ![-1, -1], fun _ ↦ witnessΛ₀, fun _ ↦ witnessG₃₃₀, ?_,
    fun _ ↦ ⟨hS₁_ne, hSₑ_ne, hprimal₀⟩⟩
  refine ⟨?_, hpca1.symm, hpca_e.symm, hstep1,
    fun _ ↦ ⟨⟨![-2], ![3 / 4], 2, ![1, 1], ![-1, -1], witnessΛ₀, witnessG₃₃₀, hstep2⟩,
      hstep1⟩⟩
  · rw [hpca1, hpca_e]; exact hF_star

end AlternatingWitness

end Papers.arxiv_2306_02223
