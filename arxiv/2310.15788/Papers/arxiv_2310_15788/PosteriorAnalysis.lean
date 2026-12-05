module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Papers.arxiv_2310_15788.GPPosterior

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Nyström Factorization, Posterior Variance Convergence, and GP Residual Calibration

This module formalizes the posterior covariance square-root reparameterization, Nyström
approximation, repaired uniform posterior variance convergence, and Gaussian process residual
calibration from Sections 2.1, 2.3, 2.5, and 3 (`lm:gpvariance`) of Renganathan and Carlson,
*qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal Thompson Sampling*
(`arXiv:2310.15788`):

- **Reparameterization trick and Nyström square-root factorization (Sections 2.3 and 2.5)**:
  `reparamFactor` ($\Sigma^{1/2}$ with $\Sigma^{1/2} (\Sigma^{1/2})^\top = \Sigma$ and exact
  covariance recovery for `μ + Σ^{1/2} *ᵥ Z`), `nystromFactor` ($B = S_{Nm} S_{mm}^{-1/2}$), and
  `nystromApprox` ($\tilde{S}_{NN} = S_{Nm} S_{mm}^{-1} S_{Nm}^\top$), proving $B B^\top =
  \tilde{S}_{NN}$, positive semidefiniteness, and Schur Loewner dominance
  $S_{NN} - \tilde{S}_{NN} \succeq 0$.
- **Posterior covariance kernel PSD (`isCovarianceKernel_gpPosteriorCov`)**:
  `gpPosteriorCov k sites τSq` is a valid positive-semidefinite covariance kernel whenever `k` is a
  covariance kernel, `0 ≤ τSq`, and `K_n + τ² I` is positive definite.
- **Repaired Lemma 3.3 (`tendsto_sSup_gpPosteriorVar_zero`)**: on a nonempty compact domain `X`
  with jointly continuous covariance kernel `k` (`0 < k x x` on `X`), noiseless observations
  (`τSq = 0`), positive definite prefix Gram matrices, and a dense observation sequence
  (`X ⊆ closure (Set.range seq)`), `sSup (gpPosteriorVar k ... 0 '' X) → 0` as `n → ∞`.
- **Gaussian process residual calibration**: Gaussianity, zero mean, and variance calibration
  (`variance_sub_gpPosteriorMean_le`, `variance_sub_gpPosteriorMean_zero`, and exact noisy
  identity `variance_sub_gpPosteriorMean_noisy` for `y_i = f(x_i) + ε_i`).

## Main declarations

- `Papers.arxiv_2310_15788.reparamFactor`,
  `Papers.arxiv_2310_15788.reparamFactor_mul_transpose`,
  `Papers.arxiv_2310_15788.covariance_reparamDraw`
- `Papers.arxiv_2310_15788.nystromFactor`, `Papers.arxiv_2310_15788.nystromApprox`,
  `Papers.arxiv_2310_15788.nystromFactor_mul_transpose`,
  `Papers.arxiv_2310_15788.nystromApprox_posSemidef`,
  `Papers.arxiv_2310_15788.sub_nystromApprox_posSemidef`
- `Papers.arxiv_2310_15788.isCovarianceKernel_gpPosteriorCov`,
  `Papers.arxiv_2310_15788.tendsto_sSup_gpPosteriorVar_zero`
- `Papers.arxiv_2310_15788.hasGaussianLaw_sub_gpPosteriorMean`,
  `Papers.arxiv_2310_15788.integral_sub_gpPosteriorMean`,
  `Papers.arxiv_2310_15788.variance_sub_gpPosteriorMean_le`,
  `Papers.arxiv_2310_15788.variance_sub_gpPosteriorMean_zero`,
  `Papers.arxiv_2310_15788.hasGaussianLaw_sub_gpPosteriorMean_noisy`,
  `Papers.arxiv_2310_15788.integral_sub_gpPosteriorMean_noisy`,
  `Papers.arxiv_2310_15788.variance_sub_gpPosteriorMean_noisy`,
  `Papers.arxiv_2310_15788.matheronPosterior`,
  `Papers.arxiv_2310_15788.isGaussianProcess_matheronPosterior`,
  `Papers.arxiv_2310_15788.integral_matheronPosterior`,
  `Papers.arxiv_2310_15788.covariance_matheronPosterior`,
  `Papers.arxiv_2310_15788.matheronPosteriorNoisy`,
  `Papers.arxiv_2310_15788.isGaussianProcess_matheronPosteriorNoisy`,
  `Papers.arxiv_2310_15788.integral_matheronPosteriorNoisy`,
  `Papers.arxiv_2310_15788.covariance_matheronPosteriorNoisy`

## Source correspondence

All references are to `preprint.tex`:
- Section 2.1 (`\label{e:GP}`, lines 210–221): `hasGaussianLaw_sub_gpPosteriorMean*`,
  `integral_sub_gpPosteriorMean*`, `variance_sub_gpPosteriorMean*`.
- Section 2.3 & 2.5 (`\label{ss:nystrom}`, lines 312 and
  387–417): `reparamFactor*`, `covariance_reparamDraw`, `nystromFactor*`, `nystromApprox*`,
  `sub_nystromApprox_posSemidef`, `isCovarianceKernel_gpPosteriorCov`.
- Section 3 & Appendix A.1 (`\label{lm:gpvariance}`, lines 457–460 and 667–677):
  `tendsto_sSup_gpPosteriorVar_zero` (repaired version; see `Counterexamples.lean` and
  `README.md#formalization-notes`).

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in Eq. `eqn:nystrom_squareroot`
and Lemma `lm:gpvariance`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2310_15788

private lemma isUnit_det_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hpd : A.PosDef) :
    IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hpd.det_pos.ne'

private lemma transpose_eq_self_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hpd : A.PosDef) : Aᵀ = A :=
  hpd.isHermitian.isSymm.eq

/-! ### Reparameterization Factor and Nyström Approximation (Sections 2.3 and 2.5) -/

section ReparamAndNystrom

/-- Spectral square-root factor `S^{1/2}` (`Matrix.posSemidefRpow (1 / 2) S`) used in the GP
posterior reparameterization `Y(X) = μ(X) + S(X)^{1/2} Z`. -/
noncomputable def reparamFactor {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.posSemidefRpow (1 / 2 : ℝ) S

/-- Definitional unfolding of `reparamFactor`. -/
theorem reparamFactor_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    reparamFactor S = Matrix.posSemidefRpow (1 / 2 : ℝ) S := rfl

/-- Exact square-root identity `reparamFactor S * (reparamFactor S)ᵀ = S` for any positive
semidefinite covariance matrix `S`. -/
theorem reparamFactor_mul_transpose {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hpsd : S.PosSemidef) :
    reparamFactor S * (reparamFactor S)ᵀ = S := by
  rw [reparamFactor_def, (Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) S).eq,
    Matrix.posSemidefRpow_mul_posSemidefRpow hpsd, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  exact Matrix.posSemidefRpow_one hpsd.isHermitian

/-- Covariance verification for the finite-dimensional reparameterization trick: if `Z` has i.i.d.
standard normal coordinates (`cov[Z a, Z b; P] = if a = b then 1 else 0`), then
`Y i ω = μ i + (reparamFactor S *ᵥ (fun j ↦ Z j ω)) i` has mean-zero increments with covariance
`S i j`. -/
theorem covariance_reparamDraw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hpsd : S.PosSemidef)
    (μ : Fin N → ℝ) {Z : Fin N → Ω → ℝ} (hZ_mem : ∀ j, MemLp (Z j) 2 P)
    (hZ_cov : ∀ a b, cov[Z a, Z b; P] = if a = b then 1 else 0) (i j : Fin N) :
    cov[fun ω ↦ μ i + (reparamFactor S *ᵥ (fun r ↦ Z r ω)) i,
        fun ω ↦ μ j + (reparamFactor S *ᵥ (fun r ↦ Z r ω)) j; P] = S i j := by
  set B := reparamFactor S
  have heq : ∀ k : Fin N,
      (fun ω ↦ μ k + (B *ᵥ (fun r ↦ Z r ω)) k) =
        fun ω ↦ μ k + ∑ a : Fin N, B k a * Z a ω := fun k ↦ by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq i, heq j]
  have hmem_sum : ∀ k : Fin N, MemLp (fun ω ↦ ∑ a : Fin N, B k a * Z a ω) 2 P := fun k ↦
    memLp_finsetSum _ fun a _ ↦ (hZ_mem a).const_mul (B k a)
  rw [covariance_const_add_left ((hmem_sum i).integrable (by norm_num)),
    covariance_const_add_right ((hmem_sum j).integrable (by norm_num))]
  rw [covariance_fun_sum_left (fun a ↦ (hZ_mem a).const_mul (B i a)) (hmem_sum j)]
  have hrow : ∀ a : Fin N,
      cov[fun ω ↦ B i a * Z a ω, fun ω ↦ ∑ b : Fin N, B j b * Z b ω; P] =
        B i a * B j a := fun a ↦ by
    rw [covariance_fun_sum_right (fun b ↦ (hZ_mem b).const_mul (B j b))
      ((hZ_mem a).const_mul (B i a))]
    have hterm : ∀ b : Fin N,
        cov[fun ω ↦ B i a * Z a ω, fun ω ↦ B j b * Z b ω; P] =
          if b = a then B i a * B j a else 0 := fun b ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hZ_cov a b]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    simp [hterm]
  simp_rw [hrow]
  have hmul := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
    (reparamFactor_mul_transpose hpsd)
  simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using hmul

/-- Nyström square-root factor `B = S_{Nm} S_{mm}^{-1/2}` (repaired `eqn:nystrom_squareroot`,
using the `N × m` cross-covariance block `SNm` and `Matrix.posSemidefRpow (-1 / 2) Smm`). -/
noncomputable def nystromFactor {N m : ℕ} (SNm : Matrix (Fin N) (Fin m) ℝ)
    (Smm : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  SNm * Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm

/-- Definitional unfolding of `nystromFactor`. -/
theorem nystromFactor_def {N m : ℕ} (SNm : Matrix (Fin N) (Fin m) ℝ)
    (Smm : Matrix (Fin m) (Fin m) ℝ) :
    nystromFactor SNm Smm = SNm * Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm := rfl

/-- Nyström low-rank covariance approximation `S̃_{NN} = S_{Nm} S_{mm}⁻¹ S_{Nm}ᵀ`. -/
noncomputable def nystromApprox {N m : ℕ} (SNm : Matrix (Fin N) (Fin m) ℝ)
    (Smm : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  SNm * Smm⁻¹ * SNmᵀ

/-- Definitional unfolding of `nystromApprox`. -/
theorem nystromApprox_def {N m : ℕ} (SNm : Matrix (Fin N) (Fin m) ℝ)
    (Smm : Matrix (Fin m) (Fin m) ℝ) :
    nystromApprox SNm Smm = SNm * Smm⁻¹ * SNmᵀ := rfl

/-- For a positive definite landmark block `Smm`, the spectral inverse square root squares to
`Smm⁻¹`. -/
theorem posSemidefRpow_neg_half_mul_self {m : ℕ} {Smm : Matrix (Fin m) (Fin m) ℝ}
    (hpd : Smm.PosDef) :
    Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm * Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm =
      Smm⁻¹ := by
  have h1 : Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm *
      Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm = Matrix.posSemidefRpow (-1 : ℝ) Smm := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hpd.posSemidef]
    norm_num
  rw [h1]
  have hmul : Smm * Matrix.posSemidefRpow (-1 : ℝ) Smm = 1 := by
    calc Smm * Matrix.posSemidefRpow (-1 : ℝ) Smm
        = Matrix.posSemidefRpow 1 Smm * Matrix.posSemidefRpow (-1 : ℝ) Smm := by
            rw [Matrix.posSemidefRpow_one hpd.isHermitian]
      _ = Matrix.posSemidefRpow (1 + (-1 : ℝ)) Smm :=
            Matrix.posSemidefRpow_mul_posSemidefRpow hpd.posSemidef 1 (-1)
      _ = Matrix.posSemidefRpow 0 Smm := by norm_num
      _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hpd
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- **Exact Nyström square-root factorization**: when `Smm` is positive definite,
`(S_{Nm} S_{mm}^{-1/2}) (S_{Nm} S_{mm}^{-1/2})ᵀ = S_{Nm} S_{mm}⁻¹ S_{Nm}ᵀ`. -/
theorem nystromFactor_mul_transpose {N m : ℕ} (SNm : Matrix (Fin N) (Fin m) ℝ)
    {Smm : Matrix (Fin m) (Fin m) ℝ} (hpd : Smm.PosDef) :
    nystromFactor SNm Smm * (nystromFactor SNm Smm)ᵀ = nystromApprox SNm Smm := by
  rw [nystromFactor_def, nystromApprox_def, Matrix.transpose_mul,
    (Matrix.isSymm_posSemidefRpow (-(1 / 2 : ℝ)) Smm).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.posSemidefRpow (-(1 / 2 : ℝ)) Smm),
    posSemidefRpow_neg_half_mul_self hpd, ← Matrix.mul_assoc]

/-- The Nyström approximation `S_{Nm} S_{mm}⁻¹ S_{Nm}ᵀ` is symmetric and positive semidefinite
whenever `Smm` is positive definite. -/
theorem nystromApprox_posSemidef {N m : ℕ} (SNm : Matrix (Fin N) (Fin m) ℝ)
    {Smm : Matrix (Fin m) (Fin m) ℝ} (hpd : Smm.PosDef) :
    (nystromApprox SNm Smm).PosSemidef := by
  rw [← nystromFactor_mul_transpose SNm hpd]
  have hct : (nystromFactor SNm Smm)ᴴ = (nystromFactor SNm Smm)ᵀ := by
    ext i j; simp [Matrix.conjTranspose]
  rw [← hct]
  exact Matrix.posSemidef_self_mul_conjTranspose (nystromFactor SNm Smm)

/-- **Loewner dominance of the Nyström approximation**: whenever the augmented `(m + N) × (m + N)`
covariance matrix `fromBlocks Smm SNmᵀ SNm SNN` is positive semidefinite and `Smm` is positive
definite, the residual `SNN - nystromApprox SNm Smm` is positive semidefinite. -/
theorem sub_nystromApprox_posSemidef {N m : ℕ} {Smm : Matrix (Fin m) (Fin m) ℝ}
    {SNm : Matrix (Fin N) (Fin m) ℝ} {SNN : Matrix (Fin N) (Fin N) ℝ}
    (hpd : Smm.PosDef)
    (haug : (Matrix.fromBlocks Smm SNmᵀ SNm SNN).PosSemidef) :
    (SNN - nystromApprox SNm Smm).PosSemidef := by
  have hsymm : (SNN - nystromApprox SNm Smm).IsHermitian := by
    have hNN : SNN.IsHermitian := by
      have h := haug.isHermitian
      ext i j
      exact congrArg (fun M : Matrix (Fin m ⊕ Fin N) (Fin m ⊕ Fin N) ℝ ↦
        M (Sum.inr i) (Sum.inr j)) h.eq
    exact hNN.sub (nystromApprox_posSemidef SNm hpd).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun y ↦ ?_⟩
  set w : Fin m → ℝ := Smm⁻¹ *ᵥ (SNmᵀ *ᵥ y)
  set M := Matrix.fromBlocks Smm SNmᵀ SNm SNN
  set z : Fin m ⊕ Fin N → ℝ := Sum.elim (-w) y
  have hq := haug.dotProduct_mulVec_nonneg z
  have hSw : Smm *ᵥ w = SNmᵀ *ᵥ y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd),
      Matrix.one_mulVec]
  have hMz : M *ᵥ z = Sum.elim (0 : Fin m → ℝ) (-(SNm *ᵥ w) + SNN *ᵥ y) := by
    rw [Matrix.fromBlocks_mulVec]
    have hl : z ∘ Sum.inl = -w := rfl
    have hr : z ∘ Sum.inr = y := rfl
    rw [hl, hr, Matrix.mulVec_neg, hSw, neg_add_cancel, Matrix.mulVec_neg]
  have hdot : star z ⬝ᵥ (M *ᵥ z) = star y ⬝ᵥ ((SNN - nystromApprox SNm Smm) *ᵥ y) := by
    rw [star_trivial, star_trivial, hMz]
    simp only [z, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    have heq : SNm *ᵥ w = nystromApprox SNm Smm *ᵥ y := by
      simp only [w, nystromApprox_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq, Matrix.sub_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hdot] at hq

end ReparamAndNystrom

/-! ### Positive Semidefiniteness of the GP Posterior Covariance Kernel -/

section PosteriorCovariance

/-- For any covariance kernel `k`, observation sites `sites : Fin n → α`, and noise variance
`τSq ≥ 0` making `K_n + τ² I` positive definite, the two-point GP posterior covariance
`gpPosteriorCov k sites τSq` is itself a positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_gpPosteriorCov {α : Type*} {n : ℕ} {k : α → α → ℝ}
    (hk : IsCovarianceKernel k) {sites : Fin n → α} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) :
    IsCovarianceKernel (gpPosteriorCov k sites τSq) := by
  classical
  intro I
  let N := Fintype.card I
  let e : I ≃ Fin N := Fintype.equivFin I
  let q : Fin N → α := fun a ↦ (e.symm a).1
  let Smm : Matrix (Fin n) (Fin n) ℝ := nuggetMatrix (kernelGramMatrix k sites) τSq
  let SNm : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun a i ↦ kernelCrossVec k sites (q a) i
  let SNN : Matrix (Fin N) (Fin N) ℝ := kernelGramMatrix k q
  let f : Fin n ⊕ Fin N ≃ Fin (n + N) := finSumFinEquiv
  let extSites : Fin (n + N) → α := Sum.elim sites q ∘ f.symm
  have hker : (Matrix.fromBlocks (kernelGramMatrix k sites) SNmᵀ SNm SNN).PosSemidef := by
    have hpsd := (posSemidef_kernelGramMatrix hk extSites).submatrix f
    have hblock : Matrix.fromBlocks (kernelGramMatrix k sites) SNmᵀ SNm SNN =
        (kernelGramMatrix k extSites).submatrix f f := by
      ext a b
      cases a with
      | inl i =>
        cases b with
        | inl j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites]
        | inr j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites, SNm, hk.symm]
      | inr i =>
        cases b with
        | inl j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites, SNm]
        | inr j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites, SNN]
    rwa [hblock]
  have hdiag : (Matrix.fromBlocks (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (0 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
    have hdiag_nn : 0 ≤ Sum.elim (fun _ : Fin n ↦ τSq) (fun _ : Fin N ↦ (0 : ℝ)) := by
      intro x; cases x <;> [exact hτ; exact le_rfl]
    have heq : Matrix.fromBlocks (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (0 : Matrix (Fin N) (Fin N) ℝ) =
        Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ τSq) (fun _ : Fin N ↦ (0 : ℝ))) := by
      ext a b; cases a <;> cases b <;> simp [Matrix.diagonal, Matrix.one_apply, mul_ite]
    rw [heq]
    exact Matrix.PosSemidef.diagonal hdiag_nn
  have haug : (Matrix.fromBlocks Smm SNmᵀ SNm SNN).PosSemidef := by
    have heq : Matrix.fromBlocks Smm SNmᵀ SNm SNN =
        Matrix.fromBlocks (kernelGramMatrix k sites) SNmᵀ SNm SNN +
          Matrix.fromBlocks (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
            (0 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [Matrix.fromBlocks_add]
      simp only [Smm, nuggetMatrix_def, add_zero]
    rw [heq]
    exact hker.add hdiag
  have hsub := (sub_nystromApprox_posSemidef hpd haug).submatrix e
  have hmat : (Matrix.of fun a b : I ↦ gpPosteriorCov k sites τSq a b) =
      (SNN - nystromApprox SNm Smm).submatrix e e := by
    ext a b
    simp only [Matrix.of_apply, gpPosteriorCov_def, Matrix.submatrix_apply, Matrix.sub_apply,
      nystromApprox_def, SNN, kernelGramMatrix_apply, q, Equiv.symm_apply_apply]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, SNm,
      Matrix.of_apply, q, Equiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rwa [hmat]

end PosteriorCovariance

/-! ### Repaired Lemma 3.3: Uniform Posterior Variance Convergence on Compact Domains -/

section VarianceConvergence

/-- **Repaired Lemma 3.3 (Uniform GP posterior variance convergence)**: let `X` be a nonempty
compact subset of a topological space `α`, let `k : α → α → ℝ` be a jointly continuous covariance
kernel with `0 < k x x` for all `x ∈ X`, and let `seq : ℕ → α` be dense in `X`
(`X ⊆ closure (Set.range seq)`) whose prefix Gram matrices `K_n` are positive definite for all
`n ≥ 1`. Then `sSup (gpPosteriorVar k (seq ∘ Fin.val) 0 '' X) → 0` as `n → ∞`. -/
theorem tendsto_sSup_gpPosteriorVar_zero {α : Type*} [TopologicalSpace α] {X : Set α}
    (hXne : X.Nonempty) (hXcomp : IsCompact X) {k : α → α → ℝ} (hk : IsCovarianceKernel k)
    (hk_cont : Continuous (Function.uncurry k)) (hk_pos : ∀ x ∈ X, 0 < k x x)
    {seq : ℕ → α} (hdense : X ⊆ closure (Set.range seq))
    (hpd : ∀ n : ℕ, 0 < n → (kernelGramMatrix k (fun i : Fin n ↦ seq i)).PosDef) :
    Tendsto (fun n ↦ sSup (gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 '' X)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let res : α × α → ℝ := fun p ↦ k p.1 p.1 - (k p.1 p.2) ^ 2 / k p.2 p.2
  have hres_cont : ∀ x ∈ X, ContinuousAt res (x, x) := fun x hx ↦
    ((hk_cont.comp (continuous_fst.prodMk continuous_fst)).continuousAt).sub
      ((hk_cont.pow 2).continuousAt.div
        ((hk_cont.comp (continuous_snd.prodMk continuous_snd)).continuousAt) (hk_pos x hx).ne')
  have hres_diag : ∀ x ∈ X, res (x, x) = 0 := fun x hx ↦ by
    have hne : k x x ≠ 0 := (hk_pos x hx).ne'
    simp only [res]; field_simp [hne]; ring
  have hnbhd : ∀ x ∈ X, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ s ∈ U, res (y, s) < ε / 2 := by
    intro x hx
    have hopen : res ⁻¹' Set.Iio (ε / 2) ∈ 𝓝 (x, x) := by
      have hmem : res (x, x) ∈ Set.Iio (ε / 2) := by
        rw [Set.mem_Iio, hres_diag x hx]; linarith
      exact (hres_cont x hx).preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hopen
    rcases hopen with ⟨A, hA, B, hB, hAB⟩
    obtain ⟨U₁, hU₁sub, hU₁open, hxU₁⟩ := mem_nhds_iff.mp hA
    obtain ⟨U₂, hU₂sub, hU₂open, hxU₂⟩ := mem_nhds_iff.mp hB
    exact ⟨U₁ ∩ U₂, hU₁open.inter hU₂open, ⟨hxU₁, hxU₂⟩,
      fun y hy s hs ↦ hAB ⟨hU₁sub hy.1, hU₂sub hs.2⟩⟩
  choose U hU_open hU_mem hU_bound using hnbhd
  have hcov : X ⊆ ⋃ x : {x // x ∈ X}, U x.1 x.2 := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem x hx⟩
  obtain ⟨F, hF⟩ := hXcomp.elim_finite_subcover (fun x : {x // x ∈ X} ↦ U x.1 x.2)
    (fun x ↦ hU_open x.1 x.2) hcov
  have hhit : ∀ c : {x // x ∈ X}, ∃ idx : ℕ, seq idx ∈ U c.1 c.2 := by
    intro c
    obtain ⟨y, hyU, hyR⟩ := mem_closure_iff.mp (hdense c.2)
      (U c.1 c.2) (hU_open c.1 c.2) (hU_mem c.1 c.2)
    rcases hyR with ⟨idx, rfl⟩
    exact ⟨idx, hyU⟩
  choose idx hidx using hhit
  let N : ℕ := max 1 (F.sup idx + 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hpd_n : (kernelGramMatrix k (fun i : Fin n ↦ seq i)).PosDef := hpd n hn_pos
  have hpd_n0 : (nuggetMatrix (kernelGramMatrix k (fun i : Fin n ↦ seq i)) 0).PosDef := by
    rwa [nuggetMatrix_zero]
  have hvar_nonneg : ∀ x ∈ X, 0 ≤ gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 x :=
    fun x _ ↦ gpPosteriorVar_nonneg hk le_rfl hpd_n0 x
  have hvar_le : ∀ x ∈ X, gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 x ≤ ε / 2 := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hF hx) with ⟨c, hcF, hxc⟩
    have hidx_lt : idx c < n := by
      have h1 : idx c ≤ F.sup idx := Finset.le_sup hcF
      have h2 : F.sup idx + 1 ≤ N := le_max_right _ _
      omega
    exact (gpPosteriorVar_zero_le_single_site hpd_n x ⟨idx c, hidx_lt⟩).trans
      (hU_bound c.1 c.2 x hxc (seq (idx c)) (hidx c)).le
  have himg_ne : (gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 '' X).Nonempty := hXne.image _
  have himg_bdd : BddAbove (gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 '' X) :=
    ⟨ε / 2, by rintro _ ⟨x, hx, rfl⟩; exact hvar_le x hx⟩
  have hsup_nonneg : 0 ≤ sSup (gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 '' X) := by
    rcases hXne with ⟨x₀, hx₀⟩
    exact (hvar_nonneg x₀ hx₀).trans (le_csSup himg_bdd ⟨x₀, hx₀, rfl⟩)
  have hsup_le : sSup (gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 '' X) ≤ ε / 2 :=
    csSup_le himg_ne (by rintro _ ⟨x, hx, rfl⟩; exact hvar_le x hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

end VarianceConvergence

/-! ### Gaussian Process Posterior Residual Calibration -/

section GaussianProcessCalibration

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma gpPosteriorMean_eq_sum {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (y : Fin n → ℝ) (τSq : ℝ) (x : α) :
    gpPosteriorMean k sites y τSq x =
      ∑ j : Fin n, ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ᵀ *ᵥ
        kernelCrossVec k sites x) j * y j := by
  rw [gpPosteriorMean_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rfl

/-- For any Gaussian process `f : α → Ω → ℝ` under `P`, the GP posterior residual
`f x - gpPosteriorMean k sites (fun i ↦ f (sites i) ·) τSq x` has Gaussian law under `P`. -/
theorem hasGaussianLaw_sub_gpPosteriorMean {k : α → α → ℝ} {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) {n : ℕ} (sites : Fin n → α) (τSq : ℝ) (x : α) :
    HasGaussianLaw (fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x) P := by
  classical
  let I : Finset α := insert x (Finset.univ.image sites)
  let w : Fin n → ℝ :=
    (nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ᵀ *ᵥ kernelCrossVec k sites x
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) ⟨x, Finset.mem_insert_self x _⟩ -
      ∑ j : Fin n, w j • ContinuousLinearMap.proj (R := ℝ)
        ⟨sites j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hL := (hGP.hasGaussianLaw I).map_fun L
  have heq : (fun ω ↦ L (I.restrict (f · ω))) =
      fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x := by
    ext ω
    simp [L, gpPosteriorMean_eq_sum, w]
  rwa [heq] at hL

/-- For any centered Gaussian process `f : α → Ω → ℝ` under `P` (`∀ a, P[f a] = 0`), the GP
posterior residual has zero expectation under `P`. -/
theorem integral_sub_gpPosteriorMean {k : α → α → ℝ} {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (hmean : ∀ a, P[f a] = 0)
    {n : ℕ} (sites : Fin n → α) (τSq : ℝ) (x : α) :
    P[fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x] = 0 := by
  let w : Fin n → ℝ :=
    (nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ᵀ *ᵥ kernelCrossVec k sites x
  have hint : ∀ a : α, Integrable (f a) P := fun a ↦ (hGP.hasGaussianLaw_eval a).integrable
  have hsum_int : Integrable (fun ω ↦ ∑ j : Fin n, w j * f (sites j) ω) P :=
    integrable_finsetSum _ fun j _ ↦ (hint (sites j)).const_mul (w j)
  have heq : (fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x) =
      fun ω ↦ f x ω - ∑ j : Fin n, w j * f (sites j) ω := by
    ext ω; rw [gpPosteriorMean_eq_sum]
  rw [heq, integral_sub (hint x) hsum_int, integral_finsetSum _ fun j _ ↦
    (hint (sites j)).const_mul (w j)]
  simp [hmean, integral_const_mul]

private lemma variance_sub_gpPosteriorMean_eq {k : α → α → ℝ} {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (hcov : ∀ a b, cov[f a, f b; P] = k a b)
    {n : ℕ} {sites : Fin n → α} {τSq : ℝ}
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) :
    Var[fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x; P] =
      gpPosteriorVar k sites τSq x -
        τSq * (((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x) ⬝ᵥ
          ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x)) := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hmem : ∀ a : α, MemLp (f a) 2 P := fun a ↦ (hGP.hasGaussianLaw_eval a).memLp_two
  set A := nuggetMatrix (kernelGramMatrix k sites) τSq
  set v := kernelCrossVec k sites x
  set w : Fin n → ℝ := A⁻¹ *ᵥ v
  have hinv_symm : A⁻¹ᵀ = A⁻¹ := transpose_eq_self_of_posDef hpd.inv
  have heq_mean : (fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x) =
      fun ω ↦ f x ω - ∑ i : Fin n, w i * f (sites i) ω := by
    ext ω; rw [gpPosteriorMean_eq_sum, hinv_symm]
  have hmem_sum : MemLp (fun ω ↦ ∑ i : Fin n, w i * f (sites i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hmem (sites i)).const_mul (w i)
  have hvar_fx : Var[f x; P] = k x x := by
    rw [← covariance_self (hmem x).aemeasurable, hcov x x]
  have hcov_fx_sum : cov[f x, fun ω ↦ ∑ i : Fin n, w i * f (sites i) ω; P] = w ⬝ᵥ v := by
    rw [covariance_fun_sum_right (fun i ↦ (hmem (sites i)).const_mul (w i)) (hmem x)]
    simp only [dotProduct, v, kernelCrossVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_const_mul_right, hcov]
  have hvar_sum : Var[fun ω ↦ ∑ i : Fin n, w i * f (sites i) ω; P] =
      w ⬝ᵥ (kernelGramMatrix k sites *ᵥ w) := by
    rw [variance_fun_sum (fun i ↦ (hmem (sites i)).const_mul (w i))]
    simp only [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov]; ring
  have hAw : A *ᵥ w = v := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd),
      Matrix.one_mulVec]
  have hAw_split : w ⬝ᵥ (A *ᵥ w) =
      w ⬝ᵥ (kernelGramMatrix k sites *ᵥ w) + τSq * (w ⬝ᵥ w) := by
    have hmul : A *ᵥ w = kernelGramMatrix k sites *ᵥ w + τSq • w := by
      dsimp only [A]
      rw [nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hwAv : w ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by rw [hAw, dotProduct_comm]
  rw [heq_mean, variance_fun_sub (hmem x) hmem_sum, hvar_fx, hcov_fx_sum, hvar_sum,
    gpPosteriorVar_def, dotProduct_comm w v]
  linarith

/-- For a Gaussian process `f : α → Ω → ℝ` with covariance kernel `k`, nonnegative nugget
`0 ≤ τSq`, and positive definite `K_n + τ² I`, the posterior residual variance is bounded above by
`gpPosteriorVar k sites τSq x`. -/
theorem variance_sub_gpPosteriorMean_le {k : α → α → ℝ} {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (hcov : ∀ a b, cov[f a, f b; P] = k a b)
    {n : ℕ} {sites : Fin n → α} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) :
    Var[fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x; P] ≤
      gpPosteriorVar k sites τSq x := by
  rw [variance_sub_gpPosteriorMean_eq hGP hcov hpd x]
  set w := (nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  linarith [mul_nonneg hτ hww]

/-- In the noiseless case (`τSq = 0`), for a Gaussian process `f : α → Ω → ℝ` with covariance
kernel `k` and positive definite Gram matrix `K_n`, the posterior residual variance equals
`gpPosteriorVar k sites 0 x`. -/
theorem variance_sub_gpPosteriorMean_zero {k : α → α → ℝ} {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (hcov : ∀ a b, cov[f a, f b; P] = k a b)
    {n : ℕ} {sites : Fin n → α} (hpd : (kernelGramMatrix k sites).PosDef) (x : α) :
    Var[fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) 0 x; P] =
      gpPosteriorVar k sites 0 x := by
  have hpd' : (nuggetMatrix (kernelGramMatrix k sites) 0).PosDef := by
    rwa [nuggetMatrix_zero]
  rw [variance_sub_gpPosteriorMean_eq hGP hcov hpd' x, zero_mul, sub_zero]

/-- For jointly Gaussian `(f, eps)` with observation noise `eps : Fin n → Ω → ℝ`, the noisy GP
posterior residual `f x - gpPosteriorMean k sites (fun i ↦ f (sites i) · + eps i ·) τSq x` has
Gaussian law under `P`. -/
theorem hasGaussianLaw_sub_gpPosteriorMean_noisy {k : α → α → ℝ} {f : α → Ω → ℝ}
    {n : ℕ} {eps : Fin n → Ω → ℝ} (hGP : IsGaussianProcess (Sum.elim f eps) P)
    (sites : Fin n → α) (τSq : ℝ) (x : α) :
    HasGaussianLaw (fun ω ↦
      f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x) P := by
  classical
  let I : Finset (α ⊕ Fin n) := insert (Sum.inl x)
    ((Finset.univ.image (fun i ↦ Sum.inl (sites i))) ∪ Finset.univ.image Sum.inr)
  let w : Fin n → ℝ :=
    (nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ᵀ *ᵥ kernelCrossVec k sites x
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) ⟨Sum.inl x, Finset.mem_insert_self _ _⟩ -
      ∑ j : Fin n, w j • (ContinuousLinearMap.proj (R := ℝ)
        ⟨Sum.inl (sites j), Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩ +
        ContinuousLinearMap.proj (R := ℝ) ⟨Sum.inr j, Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩)
  have hL := (hGP.hasGaussianLaw I).map_fun L
  have heq : (fun ω ↦ L (I.restrict (Sum.elim f eps · ω))) = fun ω ↦
      f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x := by
    ext ω
    simp [L, gpPosteriorMean_eq_sum, w, mul_add, Finset.sum_add_distrib]
  rwa [heq] at hL

/-- For centered jointly Gaussian `(f, eps)`, the noisy GP posterior residual has expectation
`0`. -/
theorem integral_sub_gpPosteriorMean_noisy {k : α → α → ℝ} {f : α → Ω → ℝ}
    {n : ℕ} {eps : Fin n → Ω → ℝ} (hGP : IsGaussianProcess (Sum.elim f eps) P)
    (hmean_f : ∀ a, P[f a] = 0) (hmean_eps : ∀ i, P[eps i] = 0)
    (sites : Fin n → α) (τSq : ℝ) (x : α) :
    P[fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x] = 0 := by
  let w : Fin n → ℝ :=
    (nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ᵀ *ᵥ kernelCrossVec k sites x
  have hint_f : ∀ a, Integrable (f a) P := fun a ↦ (hGP.hasGaussianLaw_eval (.inl a)).integrable
  have hint_e : ∀ i, Integrable (eps i) P := fun i ↦ (hGP.hasGaussianLaw_eval (.inr i)).integrable
  have hint_term : ∀ j : Fin n, Integrable (fun ω ↦ w j * (f (sites j) ω + eps j ω)) P :=
    fun j ↦ ((hint_f (sites j)).add (hint_e j)).const_mul (w j)
  have hsum_int : Integrable (fun ω ↦ ∑ j : Fin n, w j * (f (sites j) ω + eps j ω)) P :=
    integrable_finsetSum _ fun j _ ↦ hint_term j
  have heq : (fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x) =
      fun ω ↦ f x ω - ∑ j : Fin n, w j * (f (sites j) ω + eps j ω) := by
    ext ω; rw [gpPosteriorMean_eq_sum]
  rw [heq, integral_sub (hint_f x) hsum_int]
  have hsum_eq : (∫ ω, ∑ j : Fin n, w j * (f (sites j) ω + eps j ω) ∂P) =
      ∑ j : Fin n, ∫ ω, w j * (f (sites j) ω + eps j ω) ∂P :=
    integral_finsetSum Finset.univ fun j _ ↦ hint_term j
  rw [hsum_eq]
  have hj : ∀ j : Fin n, (∫ ω, w j * (f (sites j) ω + eps j ω) ∂P) = 0 := fun j ↦ by
    rw [integral_const_mul, integral_add (hint_f (sites j)) (hint_e j), hmean_f, hmean_eps]
    ring
  simp [hmean_f, hj]

/-- **Exact noisy GP posterior variance identity (`e:GP`)**: for noisy observations
`y_i = f(x_i) + ε_i` with independent zero-mean noise of variance `τSq` uncorrelated with `f`,
`Var[f x - μ_n(x); P] = gpPosteriorVar k sites τSq x` holds with equality. -/
theorem variance_sub_gpPosteriorMean_noisy {k : α → α → ℝ} {f : α → Ω → ℝ}
    {n : ℕ} {eps : Fin n → Ω → ℝ} (hGP : IsGaussianProcess (Sum.elim f eps) P)
    (hcov_f : ∀ a b, cov[f a, f b; P] = k a b)
    {sites : Fin n → α} {τSq : ℝ}
    (hcov_eps : ∀ i j, cov[eps i, eps j; P] = if i = j then τSq else 0)
    (hcov_fe : ∀ a j, cov[f a, eps j; P] = 0)
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) :
    Var[fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x; P] =
      gpPosteriorVar k sites τSq x := by
  classical
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hmem_f : ∀ a, MemLp (f a) 2 P := fun a ↦ (hGP.hasGaussianLaw_eval (.inl a)).memLp_two
  have hmem_e : ∀ i, MemLp (eps i) 2 P := fun i ↦ (hGP.hasGaussianLaw_eval (.inr i)).memLp_two
  set A := nuggetMatrix (kernelGramMatrix k sites) τSq
  set v := kernelCrossVec k sites x
  set w : Fin n → ℝ := A⁻¹ *ᵥ v
  have hinv_symm : A⁻¹ᵀ = A⁻¹ := transpose_eq_self_of_posDef hpd.inv
  let Sf : Ω → ℝ := fun ω ↦ ∑ i : Fin n, w i * f (sites i) ω
  let Se : Ω → ℝ := fun ω ↦ ∑ i : Fin n, w i * eps i ω
  have hmem_Sf : MemLp Sf 2 P := memLp_finsetSum _ fun i _ ↦ (hmem_f (sites i)).const_mul (w i)
  have hmem_Se : MemLp Se 2 P := memLp_finsetSum _ fun i _ ↦ (hmem_e i).const_mul (w i)
  have heq : (fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x) =
      (f x - Sf) - Se := by
    ext ω
    simp only [Pi.sub_apply]
    rw [gpPosteriorMean_eq_sum, hinv_symm]
    simp only [Sf, Se, mul_add, Finset.sum_add_distrib]; ring
  have hcov_fx_Se : cov[f x, Se; P] = 0 := by
    rw [covariance_fun_sum_right (fun i ↦ (hmem_e i).const_mul (w i)) (hmem_f x)]
    simp [covariance_const_mul_right, hcov_fe]
  have hcov_Sf_Se : cov[Sf, Se; P] = 0 := by
    rw [covariance_fun_sum_left (fun i ↦ (hmem_f (sites i)).const_mul (w i)) hmem_Se]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ (hmem_e j).const_mul (w j))
      ((hmem_f (sites i)).const_mul (w i))]
    simp [covariance_const_mul_left, covariance_const_mul_right, hcov_fe]
  have hvar_Se : Var[Se; P] = τSq * (w ⬝ᵥ w) := by
    rw [variance_fun_sum (fun i ↦ (hmem_e i).const_mul (w i))]
    have hinner : ∀ i : Fin n, ∑ j : Fin n,
        cov[fun ω ↦ w i * eps i ω, fun ω ↦ w j * eps j ω; P] = τSq * (w i * w i) := fun i ↦ by
      have hterm : ∀ j : Fin n, cov[fun ω ↦ w i * eps i ω, fun ω ↦ w j * eps j ω; P] =
          if j = i then τSq * (w i * w i) else 0 := fun j ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right, hcov_eps i j]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij, Ne.symm hij]
      simp [hterm]
    simp [hinner, dotProduct, Finset.mul_sum]
  have hf_gp : IsGaussianProcess f P := ⟨fun I ↦ by
    let emb : α → α ⊕ Fin n := Sum.inl
    let eI : I ≃ Finset.image emb I :=
      { toFun := fun a ↦ ⟨emb a.1, Finset.mem_image_of_mem emb a.2⟩
        invFun := fun b ↦
          ⟨(Finset.mem_image.mp b.2).choose, (Finset.mem_image.mp b.2).choose_spec.1⟩
        left_inv := fun a ↦ Subtype.ext
          (Sum.inl_injective (Finset.mem_image.mp (Finset.mem_image_of_mem emb a.2)).choose_spec.2)
        right_inv := fun b ↦ Subtype.ext (Finset.mem_image.mp b.2).choose_spec.2 }
    let L : (↥(I.image emb) → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (R := ℝ) (eI a)
    have hG := (hGP.hasGaussianLaw (I.image emb)).map_fun L
    have hfun : (fun ω ↦ L ((I.image emb).restrict (Sum.elim f eps · ω))) =
        fun ω ↦ I.restrict (f · ω) := by ext ω a; simp [L, eI, emb]
    rwa [hfun] at hG⟩
  have hcov_sub : cov[f x - Sf, Se; P] = 0 := by
    rw [covariance_sub_left (hmem_f x) hmem_Sf hmem_Se, hcov_fx_Se, hcov_Sf_Se, sub_zero]
  have hvar_sub : Var[(f x - Sf) - Se; P] =
      Var[f x - Sf; P] - 2 * cov[f x - Sf, Se; P] + Var[Se; P] :=
    variance_fun_sub ((hmem_f x).sub hmem_Sf) hmem_Se
  have hf_res : (fun ω ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) τSq x) =
      f x - Sf := by
    ext ω; simp only [Pi.sub_apply, Sf]; rw [gpPosteriorMean_eq_sum, hinv_symm]
  have hvar_f : Var[f x - Sf; P] = gpPosteriorVar k sites τSq x - τSq * (w ⬝ᵥ w) :=
    hf_res ▸ variance_sub_gpPosteriorMean_eq hf_gp hcov_f hpd x
  rw [heq, hvar_sub, hcov_sub, mul_zero, sub_zero, hvar_Se, hvar_f]
  ring

private lemma isGaussianProcess_add_const_fun {X : α → Ω → ℝ} (hX : IsGaussianProcess X P)
    (m : α → ℝ) : IsGaussianProcess (fun x ω ↦ m x + X x ω) P where
  hasGaussianLaw I := by
    have h1 := hX.hasGaussianLaw I
    have heq : (fun ω ↦ I.restrict (fun x ↦ m x + X x ω)) =
        (fun u : I → ℝ ↦ (fun i : I ↦ m i) + u) ∘ (fun ω ↦ I.restrict (X · ω)) := by
      ext ω i; simp
    rw [heq]
    have hmeas : AEMeasurable ((fun u : I → ℝ ↦ (fun i : I ↦ m i) + u) ∘
        fun ω ↦ I.restrict (X · ω)) P :=
      (measurable_const_add _).comp_aemeasurable h1.aemeasurable
    have hmap : P.map ((fun u : I → ℝ ↦ (fun i : I ↦ m i) + u) ∘ fun ω ↦ I.restrict (X · ω)) =
        (P.map (fun ω ↦ I.restrict (X · ω))).map (fun u : I → ℝ ↦ (fun i : I ↦ m i) + u) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_add _).aemeasurable
        h1.aemeasurable).symm
    have := h1.isGaussian_map
    exact ⟨hmeas, by rw [hmap]; infer_instance⟩

/-- **Matheron pathwise GP posterior process (noiseless)**: updates each sample path of a prior
Gaussian process `f` by subtracting the noiseless kriging predictor of `f(sites)` and adding
`gpPosteriorMean k sites y 0`. -/
noncomputable def matheronPosterior {n : ℕ} (k : α → α → ℝ) (f : α → Ω → ℝ)
    (sites : Fin n → α) (y : Fin n → ℝ) (x : α) (ω : Ω) : ℝ :=
  gpPosteriorMean k sites y 0 x +
    (f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) 0 x)

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `matheronPosterior`. -/
theorem matheronPosterior_def {n : ℕ} (k : α → α → ℝ) (f : α → Ω → ℝ)
    (sites : Fin n → α) (y : Fin n → ℝ) (x : α) (ω : Ω) :
    matheronPosterior k f sites y x ω =
      gpPosteriorMean k sites y 0 x +
        (f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) 0 x) := rfl

omit [MeasurableSpace Ω] in
/-- At every observed site `sites i`, `matheronPosterior` interpolates `y i` pathwise whenever
`K_n` is positive definite. -/
theorem matheronPosterior_at_site {n : ℕ} {k : α → α → ℝ} (f : α → Ω → ℝ)
    {sites : Fin n → α} (hpd : (kernelGramMatrix k sites).PosDef) (y : Fin n → ℝ)
    (i : Fin n) (ω : Ω) :
    matheronPosterior k f sites y (sites i) ω = y i := by
  rw [matheronPosterior_def, gpPosteriorMean_at_site hpd y i,
    gpPosteriorMean_at_site hpd (fun j ↦ f (sites j) ω) i, sub_self, add_zero]

/-- `matheronPosterior` of any Gaussian process `f` is a Gaussian stochastic process. -/
theorem isGaussianProcess_matheronPosterior {n : ℕ} (k : α → α → ℝ) {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (sites : Fin n → α) (y : Fin n → ℝ) :
    IsGaussianProcess (matheronPosterior k f sites y) P := by
  classical
  refine isGaussianProcess_add_const_fun ⟨fun J ↦ ?_⟩ (gpPosteriorMean k sites y 0)
  let I : Finset α := J ∪ Finset.univ.image sites
  let w : α → Fin n → ℝ := fun x ↦
    (nuggetMatrix (kernelGramMatrix k sites) 0)⁻¹ᵀ *ᵥ kernelCrossVec k sites x
  let L : (I → ℝ) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi fun x ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨x.1, Finset.mem_union_left _ x.2⟩ -
        ∑ j : Fin n, w x.1 j • ContinuousLinearMap.proj (R := ℝ)
          ⟨sites j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hL := (hGP.hasGaussianLaw I).map_fun L
  have heq : (fun ω ↦ L (I.restrict (f · ω))) =
      fun ω ↦ J.restrict (fun x ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) 0 x) := by
    ext ω x; simp [L, gpPosteriorMean_eq_sum, w]
  rwa [heq] at hL

/-- For any centered Gaussian process `f`, `matheronPosterior` has exact expectation
`gpPosteriorMean k sites y 0 x`. -/
theorem integral_matheronPosterior {n : ℕ} (k : α → α → ℝ) {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (hmean : ∀ a, P[f a] = 0)
    (sites : Fin n → α) (y : Fin n → ℝ) (x : α) :
    P[matheronPosterior k f sites y x] = gpPosteriorMean k sites y 0 x := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hR_int : Integrable (fun ω ↦ f x ω -
      gpPosteriorMean k sites (fun i ↦ f (sites i) ω) 0 x) P :=
    (hasGaussianLaw_sub_gpPosteriorMean hGP sites 0 x).integrable
  change ∫ ω, (gpPosteriorMean k sites y 0 x +
    (f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω) 0 x)) ∂P = _
  rw [integral_add (integrable_const _) hR_int, integral_const, probReal_univ, one_smul,
    integral_sub_gpPosteriorMean hGP hmean sites 0 x, add_zero]

/-- **Matheron noisy pathwise GP posterior process**: updates a prior process `f` with synthetic
observation noise `eps` and observations `y : Fin n → ℝ` under noise variance `τSq`. -/
noncomputable def matheronPosteriorNoisy {n : ℕ} (k : α → α → ℝ) (f : α → Ω → ℝ)
    (eps : Fin n → Ω → ℝ) (sites : Fin n → α) (y : Fin n → ℝ) (τSq : ℝ) (x : α) (ω : Ω) : ℝ :=
  gpPosteriorMean k sites y τSq x +
    (f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x)

/-- `matheronPosteriorNoisy` of jointly Gaussian `(f, eps)` is a Gaussian stochastic process. -/
theorem isGaussianProcess_matheronPosteriorNoisy {n : ℕ} (k : α → α → ℝ) {f : α → Ω → ℝ}
    {eps : Fin n → Ω → ℝ} (hGP : IsGaussianProcess (Sum.elim f eps) P)
    (sites : Fin n → α) (y : Fin n → ℝ) (τSq : ℝ) :
    IsGaussianProcess (matheronPosteriorNoisy k f eps sites y τSq) P := by
  classical
  refine isGaussianProcess_add_const_fun ⟨fun J ↦ ?_⟩ (gpPosteriorMean k sites y τSq)
  let I : Finset (α ⊕ Fin n) := J.image Sum.inl ∪
    (Finset.univ.image (fun i ↦ Sum.inl (sites i)) ∪ Finset.univ.image Sum.inr)
  let w : α → Fin n → ℝ := fun x ↦
    (nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ᵀ *ᵥ kernelCrossVec k sites x
  let L : (I → ℝ) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi fun x ↦
      ContinuousLinearMap.proj (R := ℝ)
        ⟨Sum.inl x.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ x.2)⟩ -
        ∑ j : Fin n, w x.1 j • (ContinuousLinearMap.proj (R := ℝ)
          ⟨Sum.inl (sites j), Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩ +
          ContinuousLinearMap.proj (R := ℝ)
            ⟨Sum.inr j, Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩)
  have hL := (hGP.hasGaussianLaw I).map_fun L
  have heq : (fun ω ↦ L (I.restrict (Sum.elim f eps · ω))) = fun ω ↦ J.restrict
      (fun x ↦ f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x) := by
    ext ω x; simp [L, gpPosteriorMean_eq_sum, w, mul_add, Finset.sum_add_distrib]
  rwa [heq] at hL

/-- For centered jointly Gaussian `(f, eps)`, `matheronPosteriorNoisy` has exact expectation
`gpPosteriorMean k sites y τSq x`. -/
theorem integral_matheronPosteriorNoisy {n : ℕ} (k : α → α → ℝ) {f : α → Ω → ℝ}
    {eps : Fin n → Ω → ℝ} (hGP : IsGaussianProcess (Sum.elim f eps) P)
    (hmean_f : ∀ a, P[f a] = 0) (hmean_eps : ∀ i, P[eps i] = 0)
    (sites : Fin n → α) (y : Fin n → ℝ) (τSq : ℝ) (x : α) :
    P[matheronPosteriorNoisy k f eps sites y τSq x] = gpPosteriorMean k sites y τSq x := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hR_int : Integrable (fun ω ↦ f x ω -
      gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x) P :=
    (hasGaussianLaw_sub_gpPosteriorMean_noisy hGP sites τSq x).integrable
  change ∫ ω, (gpPosteriorMean k sites y τSq x +
    (f x ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq x)) ∂P = _
  rw [integral_add (integrable_const _) hR_int, integral_const, probReal_univ, one_smul,
    integral_sub_gpPosteriorMean_noisy hGP hmean_f hmean_eps sites τSq x, add_zero]

/-- Two-point covariance identity for `matheronPosteriorNoisy`: under uncorrelated zero-mean noise
of variance `τSq`, `cov[matheronPosteriorNoisy ... x, matheronPosteriorNoisy ... x'; P] =
gpPosteriorCov k sites τSq x x'`. -/
theorem covariance_matheronPosteriorNoisy {k : α → α → ℝ} {f : α → Ω → ℝ}
    {n : ℕ} {eps : Fin n → Ω → ℝ} (hGP : IsGaussianProcess (Sum.elim f eps) P)
    (hcov_f : ∀ a b, cov[f a, f b; P] = k a b)
    {sites : Fin n → α} {τSq : ℝ}
    (hcov_eps : ∀ i j, cov[eps i, eps j; P] = if i = j then τSq else 0)
    (hcov_fe : ∀ a j, cov[f a, eps j; P] = 0)
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef)
    (y : Fin n → ℝ) (x x' : α) :
    cov[matheronPosteriorNoisy k f eps sites y τSq x,
        matheronPosteriorNoisy k f eps sites y τSq x'; P] =
      gpPosteriorCov k sites τSq x x' := by
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hmem_f : ∀ a, MemLp (f a) 2 P := fun a ↦ (hGP.hasGaussianLaw_eval (.inl a)).memLp_two
  have hmem_e : ∀ i, MemLp (eps i) 2 P := fun i ↦ (hGP.hasGaussianLaw_eval (.inr i)).memLp_two
  set A := nuggetMatrix (kernelGramMatrix k sites) τSq
  have hinv_symm : A⁻¹ᵀ = A⁻¹ := transpose_eq_self_of_posDef hpd.inv
  let w : α → Fin n → ℝ := fun z ↦ A⁻¹ *ᵥ kernelCrossVec k sites z
  let Yobs : Fin n → Ω → ℝ := fun i ↦ f (sites i) + eps i
  have hmem_Y : ∀ i, MemLp (Yobs i) 2 P := fun i ↦ (hmem_f (sites i)).add (hmem_e i)
  let S : α → Ω → ℝ := fun z ω ↦ ∑ i : Fin n, w z i * Yobs i ω
  have hmem_S : ∀ z, MemLp (S z) 2 P := fun z ↦
    memLp_finsetSum _ fun i _ ↦ (hmem_Y i).const_mul (w z i)
  have hR_eq : ∀ z, matheronPosteriorNoisy k f eps sites y τSq z =
      fun ω ↦ gpPosteriorMean k sites y τSq z + (f z - S z) ω := fun z ↦ by
    ext ω
    change gpPosteriorMean k sites y τSq z +
        (f z ω - gpPosteriorMean k sites (fun i ↦ f (sites i) ω + eps i ω) τSq z) =
      gpPosteriorMean k sites y τSq z + (f z ω - S z ω)
    rw [gpPosteriorMean_eq_sum k sites (fun i ↦ f (sites i) ω + eps i ω) τSq z, hinv_symm]
    rfl
  rw [hR_eq x, hR_eq x',
    covariance_const_add_left (((hmem_f x).sub (hmem_S x)).integrable (by norm_num)),
    covariance_const_add_right (((hmem_f x').sub (hmem_S x')).integrable (by norm_num)),
    covariance_sub_left (hmem_f x) (hmem_S x) ((hmem_f x').sub (hmem_S x')),
    covariance_sub_right (hmem_f x) (hmem_f x') (hmem_S x'),
    covariance_sub_right (hmem_S x) (hmem_f x') (hmem_S x')]
  have h1 : cov[f x, S x'; P] = kernelCrossVec k sites x ⬝ᵥ w x' := by
    change cov[f x, fun ω ↦ ∑ i : Fin n, w x' i * Yobs i ω; P] = _
    rw [covariance_fun_sum_right (fun i ↦ (hmem_Y i).const_mul (w x' i)) (hmem_f x)]
    simp only [dotProduct, kernelCrossVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_const_mul_right]
    dsimp [Yobs]
    rw [covariance_add_right (hmem_f x) (hmem_f (sites i)) (hmem_e i),
      hcov_f, hcov_fe, add_zero, mul_comm]
  have h2 : cov[S x, f x'; P] = w x ⬝ᵥ kernelCrossVec k sites x' := by
    change cov[fun ω ↦ ∑ i : Fin n, w x i * Yobs i ω, f x'; P] = _
    rw [covariance_fun_sum_left (fun i ↦ (hmem_Y i).const_mul (w x i)) (hmem_f x')]
    simp only [dotProduct, kernelCrossVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : k (sites i) x' = k x' (sites i) := by
      rw [← hcov_f, ← hcov_f, covariance_comm]
    rw [covariance_const_mul_left]
    dsimp [Yobs]
    rw [covariance_add_left (hmem_f (sites i)) (hmem_e i) (hmem_f x'),
      hcov_f, hsym, covariance_comm (eps i) (f x'), hcov_fe, add_zero]
  have h3 : cov[S x, S x'; P] = w x ⬝ᵥ kernelCrossVec k sites x' := by
    change cov[fun ω ↦ ∑ i : Fin n, w x i * Yobs i ω, S x'; P] = _
    rw [covariance_fun_sum_left (fun i ↦ (hmem_Y i).const_mul (w x i)) (hmem_S x')]
    have hrow : ∀ i : Fin n,
        cov[fun ω ↦ w x i * Yobs i ω, S x'; P] =
          w x i * (A *ᵥ w x') i := fun i ↦ by
      change cov[fun ω ↦ w x i * Yobs i ω, fun ω ↦ ∑ j : Fin n, w x' j * Yobs j ω; P] = _
      rw [covariance_fun_sum_right (fun j ↦ (hmem_Y j).const_mul (w x' j))
        ((hmem_Y i).const_mul (w x i))]
      simp only [A, nuggetMatrix_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      dsimp [Yobs]
      rw [covariance_add_left (hmem_f (sites i)) (hmem_e i) ((hmem_f (sites j)).add (hmem_e j)),
        covariance_add_right (hmem_f (sites i)) (hmem_f (sites j)) (hmem_e j),
        covariance_add_right (hmem_e i) (hmem_f (sites j)) (hmem_e j),
        hcov_f, hcov_fe, covariance_comm (eps i) (f (sites j)), hcov_fe, hcov_eps i j]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq, ite_true]
        ring
      · simp only [Matrix.one_apply_ne hij, hij, ite_false]
        ring
    simp_rw [hrow]
    have hAw : A *ᵥ w x' = kernelCrossVec k sites x' := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd),
        Matrix.one_mulVec]
    change w x ⬝ᵥ (A *ᵥ w x') = _
    rw [hAw]
  rw [hcov_f, h1, h2, h3, gpPosteriorCov_def]
  dsimp [w, A]
  linarith

/-- Two-point covariance identity for noiseless `matheronPosterior`: when `K_n` is positive
definite, `cov[matheronPosterior k f sites y x, matheronPosterior k f sites y x'; P] =
gpPosteriorCov k sites 0 x x'`. -/
theorem covariance_matheronPosterior {k : α → α → ℝ} {f : α → Ω → ℝ}
    (hGP : IsGaussianProcess f P) (hcov : ∀ a b, cov[f a, f b; P] = k a b)
    {n : ℕ} {sites : Fin n → α} (hpd : (kernelGramMatrix k sites).PosDef)
    (y : Fin n → ℝ) (x x' : α) :
    cov[matheronPosterior k f sites y x, matheronPosterior k f sites y x'; P] =
      gpPosteriorCov k sites 0 x x' := by
  classical
  have _ : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  let eps0 : Fin n → Ω → ℝ := fun _ _ ↦ 0
  have hGP0 : IsGaussianProcess (Sum.elim f eps0) P := ⟨fun I ↦ by
    let fInl : α ⊕ Fin n → Finset α := fun s ↦ match s with
      | Sum.inl a => {a}
      | Sum.inr _ => ∅
    let J : Finset α := I.biUnion fInl
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun s ↦ match s with
        | ⟨Sum.inl a, hs⟩ =>
            ContinuousLinearMap.proj (R := ℝ)
              ⟨a, Finset.mem_biUnion.mpr ⟨Sum.inl a, hs, Finset.mem_singleton_self a⟩⟩
        | ⟨Sum.inr _, _⟩ => 0
    have hL := (hGP.hasGaussianLaw J).map_fun L
    have heq : (fun ω ↦ L (J.restrict (f · ω))) =
        fun ω ↦ I.restrict (Sum.elim f eps0 · ω) := by
      ext ω ⟨s, hs⟩; cases s <;> simp [L, eps0]
    rwa [heq] at hL⟩
  have hpd0 : (nuggetMatrix (kernelGramMatrix k sites) 0).PosDef := by
    rwa [nuggetMatrix_zero]
  have heq_post : ∀ z, matheronPosterior k f sites y z =
      matheronPosteriorNoisy k f eps0 sites y 0 z := fun z ↦ by
    ext ω; simp [matheronPosterior, matheronPosteriorNoisy, eps0]
  rw [heq_post x, heq_post x']
  exact covariance_matheronPosteriorNoisy hGP0 hcov
    (fun i j ↦ by simp [eps0]) (fun a j ↦ by simp [eps0]) hpd0 y x x'

end GaussianProcessCalibration

end Papers.arxiv_2310_15788
