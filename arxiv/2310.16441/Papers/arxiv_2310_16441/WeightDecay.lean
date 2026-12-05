module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16441.Basic
public import Papers.arxiv_2310_16441.MarchenkoPasturInverseMoments
public import Papers.arxiv_2310_16441.SpectralConvergence
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# L2 Weight Decay Dynamics and Ridge Asymptotics

This module formalizes the L2 weight-decay (`γ > 0`) extension of the single-output linear
teacher-student grokking model in `arXiv:2310.16441v1`:

1. **Inhomogeneous gradient-flow trajectory and eigenbasis decomposition**:
   - `isUnit_posSemidef_add_half_smul_one`, `gfDiffVecWD`, `gfDiffVecWD_zero`,
     `hasDerivAt_gfDiffVecWD`, `tendsto_gfDiffVecWD_atTop`:
     invertibility of `Cov + (γ/2) I`, exact inhomogeneous gradient-flow solution
     `D(t) = exp(-2 η₀ t (Cov + (γ/2) I)) (D₀ - D_∞) + D_∞`, and nonzero late-time bias
     `D_∞ = -(γ/2) (Cov + (γ/2) I)⁻¹ T`.
   - `spectral_gfLossesWD`, `expected_gfLossesWD_eq_spectralIntegral_gaussian`:
     orthogonal eigenbasis diagonalization of `D(t)` and exact finite-`d_in` initialization
     expectation over i.i.d. Gaussian `S₀, T ~ N(0, (2 d_in)⁻¹ I)` against
     `Cov.spectralMeasure hHerm` (Appendix D).
2. **Marchenko–Pastur ridge trajectories, plateaus, and small-`γ` asymptotics**:
   - `mpTrainLossWD`, `mpGenLossWD`, `tendsto_mpTrainLossWD_atTop`, `tendsto_mpGenLossWD_atTop`,
     `mpGenLossWD_gt_plateau`:
     Marchenko–Pastur weight-decay loss trajectories, `t → ∞` ridge plateaus, and strict
     finite-time lower bound above the plateau.
   - `tendsto_mpTrainLossWD_lim_div_gamma_sq`, `tendsto_mpGenLossWD_lim_div_gamma_sq`,
     `tendsto_mpGenLossWD_lim_nhdsGT_zero_of_one_lt`:
     small-`γ` ridge asymptotics (`γ² / (8(1 - λ))` and `γ² / (8(1 - λ)³)`) for `0 < λ < 1` and
     nonzero `(1/2)(1 - λ⁻¹)` generalization floor for `λ > 1`.
   - `underparam_wd_prefactor_counterexample`, `underparam_wd_gen_prefactor_counterexample`,
     `not_tendsto_mpTrainLossWD_lim_div_quarter_gamma_sq`,
     `not_tendsto_mpGenLossWD_lim_div_quarter_gamma_sq`,
     `not_tendsto_mpGenLossWD_lim_zero_of_one_lt`, `wd_grokking_time_log_one_add_lt`:
     pointwise counterexamples and asymptotic disproofs of Eq. `\ref{eq:underparam_WD}` and
     Section 3.3 (line 568).

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.3 (Eqs. `\ref{eq:GD_WD}`, `\ref{eq:WD_losses}`,
  `\ref{eq:underparam_WD}`, and line 568) and Appendix D (`\label{sec:app_WD_derivation}`,
  `Main_Arxiv.tex:824`, Eqs. `\ref{eq:D(t)}`, `\ref{eq:loss_after_diagonalization}`,
  `\ref{eq:large_random_vectors_approximation}`, `(895)`, `(900)`).

## Formalization notes

- Eq. `\ref{eq:underparam_WD}` states `L_tr ≃ γ² / (4(1 - λ))` and `L_gen ≃ γ² / (4(1 - λ)³)`,
  omitting the `1/2` prefactor from Eq. `\ref{eq:WD_losses}` (the true asymptotics have `8` in
  the denominator; see `underparam_wd_prefactor_counterexample`,
  `underparam_wd_gen_prefactor_counterexample`,
  `not_tendsto_mpTrainLossWD_lim_div_quarter_gamma_sq`, and
  `not_tendsto_mpGenLossWD_lim_div_quarter_gamma_sq`). It also prints `log(1 + √λ)` in place of
  `log(1 / (1 - √λ))` in `Δt_grok` (see `wd_grokking_time_log_one_add_lt`) and states that
  `λ > 1` shares the `O(γ²)` small-`γ` behavior, whereas the zero-eigenvalue atom yields a
  nonzero limit `(1/2)(1 - λ⁻¹)` as `γ → 0⁺` (`tendsto_mpGenLossWD_lim_nhdsGT_zero_of_one_lt`,
  `not_tendsto_mpGenLossWD_lim_zero_of_one_lt`).
-/

public section

namespace Papers.arxiv_2310_16441

open Matrix Finset BigOperators MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert.mpr (Or.inl rfl))).add
      (ih fun y hy ↦ hf y (Finset.mem_insert.mpr (Or.inr hy)))

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have hbot : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    refine ⟨max 0 (-b / c), fun t ht ↦ ?_⟩
    have h1 : -b / c ≤ t := (le_max_right 0 (-b / c)).trans ht
    have h2 : -b ≤ c * t := (div_le_iff₀' hc).mp h1
    linarith
  exact Real.tendsto_exp_atBot.comp hbot

section WeightDecay

/-- For any positive semidefinite covariance matrix `Cov` and weight-decay parameter `γ > 0`,
`Cov + (γ/2) I` is positive definite and hence invertible (`IsUnit`). -/
theorem isUnit_posSemidef_add_half_smul_one {dIn : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Cov.PosSemidef)
    {gamma : ℝ} (hgamma : 0 < gamma) :
    IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)) := by
  refine Matrix.PosDef.isUnit (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_)
  · ext i j
    have hij := congrFun (congrFun hCov.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      star_trivial, smul_eq_mul] at hij ⊢
    rw [hij]
    by_cases hij' : i = j
    · subst hij'; simp
    · simp [hij', Ne.symm hij']
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial]
    have h1 : 0 ≤ x ⬝ᵥ Cov.mulVec x := by
      simpa [star_trivial] using hCov.dotProduct_mulVec_nonneg x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h2 : 0 < x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    nlinarith [half_pos hgamma]

/-- Inhomogeneous gradient-flow solution with L2 weight decay `γ` (Eq. `\ref{eq:D(t)}`):
`D(t) = exp(-2 η₀ t (Cov + (γ/2) I)) (D₀ - D_∞) + D_∞`, where
`D_∞ = -(γ/2) (Cov + (γ/2) I)⁻¹ T`. -/
noncomputable def gfDiffVecWD {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ gamma : ℝ)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    (T D₀ : Fin dIn → ℝ) (t : ℝ) : Fin dIn → ℝ :=
  let A := Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)
  let Dinf := -(gamma / 2) • (hInv.unit⁻¹.val.mulVec T)
  (NormedSpace.exp ((-2 * η₀ * t) • A)).mulVec (D₀ - Dinf) + Dinf

theorem gfDiffVecWD_def {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ gamma : ℝ)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    (T D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfDiffVecWD Cov η₀ gamma hInv T D₀ t =
      let A := Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)
      let Dinf := -(gamma / 2) • (hInv.unit⁻¹.val.mulVec T)
      (NormedSpace.exp ((-2 * η₀ * t) • A)).mulVec (D₀ - Dinf) + Dinf := by
  unfold gfDiffVecWD
  rfl

/-- Initial condition `D(0) = D₀` for weight-decay gradient flow. -/
@[simp]
theorem gfDiffVecWD_zero {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ gamma : ℝ)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    (T D₀ : Fin dIn → ℝ) :
    gfDiffVecWD Cov η₀ gamma hInv T D₀ 0 = D₀ := by
  simp [gfDiffVecWD]

/-- Inhomogeneous gradient-flow ODE with weight decay (Eq. (845)):
`dD/dt = -2 η₀ (Cov + (γ/2) I) D(t) - η₀ γ T`. -/
theorem hasDerivAt_gfDiffVecWD {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ gamma : ℝ)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    (T D₀ : Fin dIn → ℝ) (t : ℝ) :
    HasDerivAt (gfDiffVecWD Cov η₀ gamma hInv T D₀)
      ((-2 * η₀) • (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)).mulVec
        (gfDiffVecWD Cov η₀ gamma hInv T D₀ t) - (η₀ * gamma) • T) t := by
  set A := Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)
  set Dinf := -(gamma / 2) • (hInv.unit⁻¹.val.mulVec T)
  have hexp := hasDerivAt_exp_smul_mul A (-2 * η₀) t
  let f : Matrix (Fin dIn) (Fin dIn) ℝ →ₗ[ℝ] (Fin dIn → ℝ) :=
    { toFun := fun M ↦ M.mulVec (D₀ - Dinf)
      map_add' := fun M N ↦ Matrix.add_mulVec M N (D₀ - Dinf)
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M (D₀ - Dinf) }
  have hcomp :=
    (f.toContinuousLinearMap.hasFDerivAt (x := NormedSpace.exp ((-2 * η₀ * t) • A))).comp_hasDerivAt
      t hexp |>.add_const Dinf
  have hADinf : A.mulVec Dinf = -(gamma / 2) • T := by
    dsimp only [Dinf]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hmul : A * hInv.unit⁻¹.val = 1 := hInv.mul_val_inv
    rw [hmul, Matrix.one_mulVec]
  have hsub : (NormedSpace.exp ((-2 * η₀ * t) • A)).mulVec (D₀ - Dinf) =
      gfDiffVecWD Cov η₀ gamma hInv T D₀ t - Dinf := by
    simp [gfDiffVecWD_def, A, Dinf]
  have heq : ((-2 * η₀) • (NormedSpace.exp ((-2 * η₀ * t) • A) * A)).mulVec (D₀ - Dinf) =
      (-2 * η₀) • A.mulVec (gfDiffVecWD Cov η₀ gamma hInv T D₀ t) - (η₀ * gamma) • T := by
    rw [exp_smul_mul_comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hsub,
      Matrix.mulVec_sub, hADinf, smul_sub, smul_smul]
    have hc : (-2 * η₀) * -(gamma / 2) = η₀ * gamma := by ring
    rw [hc]
  have hfn : (fun s : ℝ ↦
      (⇑f.toContinuousLinearMap ∘ fun u : ℝ ↦ NormedSpace.exp ((-2 * η₀ * u) • A)) s + Dinf) =
      gfDiffVecWD Cov η₀ gamma hInv T D₀ := by
    ext s
    simp [gfDiffVecWD_def, f, A, Dinf]
  rw [hfn] at hcomp
  convert hcomp using 2
  exact heq.symm

private lemma add_half_smul_one_eq_conj_diagonal {dIn : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hUU : U * Uᵀ = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ) (gamma : ℝ) :
    Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ) =
      U * Matrix.diagonal (fun i ↦ ν i + gamma / 2) * Uᵀ := by
  rw [hdiag]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, smul_eq_mul]
  have hUij : ∑ k : Fin dIn, U i k * U j k = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hUU i) j
  calc (∑ k : Fin dIn, (∑ l : Fin dIn, U i l * (if l = k then ν l else 0)) * U j k) +
        (gamma / 2) * (if i = j then 1 else 0)
      = (∑ k : Fin dIn, U i k * ν k * U j k) +
          (gamma / 2) * ∑ k : Fin dIn, U i k * U j k := by
        rw [hUij]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    _ = ∑ k : Fin dIn,
          (∑ l : Fin dIn, U i l * (if l = k then ν l + gamma / 2 else 0)) * U j k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro l _ hlk; simp [hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma exp_smul_conj_diagonal {dIn : ℕ}
    {U : Matrix (Fin dIn) (Fin dIn) ℝ} (hU : Uᵀ * U = 1)
    (d : Fin dIn → ℝ) (c : ℝ) :
    NormedSpace.exp (c • (U * Matrix.diagonal d * Uᵀ)) =
      U * Matrix.diagonal (fun i ↦ Real.exp (c * d i)) * Uᵀ := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hunitU : IsUnit U := ⟨⟨U, Uᵀ, hUU, hU⟩, rfl⟩
  have hUinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hconj : c • (U * Matrix.diagonal d * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ c * d i) * U⁻¹ := by
    rw [hUinv]
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← mul_assoc c, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    split_ifs with hlk
    · subst hlk; ring
    · simp
  have hdiag_exp : NormedSpace.exp (Matrix.diagonal (fun i : Fin dIn ↦ c * d i)) =
      Matrix.diagonal (fun i ↦ Real.exp (c * d i)) := by
    rw [Matrix.exp_diagonal]
    congr 1
    ext i
    have h1 := (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (fun m : Fin dIn ↦ c * d m)) i).tsum_eq
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c * d i)).tsum_eq
    simp only [Pi.smul_apply, Pi.pow_apply] at h1
    rw [← h1, h2]
    exact congrFun Real.exp_eq_exp_ℝ.symm (c * d i)
  rw [hconj, Matrix.exp_conj _ _ hunitU, hdiag_exp, hUinv]

private lemma inv_add_half_smul_one_eq_conj_diagonal {dIn : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hν : ∀ i, 0 ≤ ν i) {gamma : ℝ} (hgamma : 0 < gamma)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ))) :
    hInv.unit⁻¹.val = U * Matrix.diagonal (fun i ↦ (ν i + gamma / 2)⁻¹) * Uᵀ := by
  let A := Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)
  let B := U * Matrix.diagonal (fun i ↦ (ν i + gamma / 2)⁻¹) * Uᵀ
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hAdiag : A = U * Matrix.diagonal (fun i ↦ ν i + gamma / 2) * Uᵀ :=
    add_half_smul_one_eq_conj_diagonal hUU hdiag gamma
  have hAB : A * B = 1 := by
    rw [hAdiag]
    dsimp only [B]
    calc (U * Matrix.diagonal (fun i ↦ ν i + gamma / 2) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (ν i + gamma / 2)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ ν i + gamma / 2) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (ν i + gamma / 2)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ ν i + gamma / 2) *
            Matrix.diagonal (fun i ↦ (ν i + gamma / 2)⁻¹)) * Uᵀ := by
          rw [hU, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag1 : Matrix.diagonal (fun i : Fin dIn ↦
              (ν i + gamma / 2) * (ν i + gamma / 2)⁻¹) = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1
            ext i
            exact mul_inv_cancel₀ (by linarith [hν i])
          rw [hdiag1]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  calc hInv.unit⁻¹.val
      = hInv.unit⁻¹.val * 1 := (Matrix.mul_one _).symm
    _ = hInv.unit⁻¹.val * (A * B) := by rw [hAB]
    _ = (hInv.unit⁻¹.val * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * B := by rw [hInv.val_inv_mul]
    _ = B := Matrix.one_mul _

private lemma transpose_mulVec_conj_diagonal {dIn : ℕ}
    {U : Matrix (Fin dIn) (Fin dIn) ℝ} (hU : Uᵀ * U = 1)
    (f v : Fin dIn → ℝ) (i : Fin dIn) :
    Uᵀ.mulVec ((U * Matrix.diagonal f * Uᵀ).mulVec v) i = f i * Uᵀ.mulVec v i := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

private lemma dotProduct_conj_diagonal_mulVec {dIn : ℕ}
    (U : Matrix (Fin dIn) (Fin dIn) ℝ) (f D : Fin dIn → ℝ) :
    D ⬝ᵥ (U * Matrix.diagonal f * Uᵀ).mulVec D =
      ∑ i : Fin dIn, f i * (Uᵀ.mulVec D i) ^ 2 := by
  have hvec : D ᵥ* U = Uᵀ *ᵥ D := by
    ext i
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
    ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Late-time convergence `D(t) → D_∞ = -(γ/2) (Cov + (γ/2) I)⁻¹ T` as `t → ∞` when `0 < η₀`,
`0 < γ`, and `Cov` has nonnegative eigenvalues in an orthogonal eigenbasis. -/
theorem tendsto_gfDiffVecWD_atTop {dIn : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hν : ∀ i, 0 ≤ ν i) {η₀ gamma : ℝ} (hη : 0 < η₀) (hgamma : 0 < gamma)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    (T D₀ : Fin dIn → ℝ) :
    Tendsto (gfDiffVecWD Cov η₀ gamma hInv T D₀) atTop
      (𝓝 (-(gamma / 2) • (hInv.unit⁻¹.val.mulVec T))) := by
  let A := Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)
  let Dinf := -(gamma / 2) • (hInv.unit⁻¹.val.mulVec T)
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hAdiag : A = U * Matrix.diagonal (fun i ↦ ν i + gamma / 2) * Uᵀ :=
    add_half_smul_one_eq_conj_diagonal hUU hdiag gamma
  have hexp_entry : ∀ i j : Fin dIn,
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-2 * η₀ * t) • A) i j) atTop (𝓝 0) := by
    intro i j
    have hexp_eq : ∀ t : ℝ, NormedSpace.exp ((-2 * η₀ * t) • A) i j =
        ∑ k : Fin dIn, U i k * Real.exp (-2 * η₀ * (ν k + gamma / 2) * t) * U j k := by
      intro t
      rw [hAdiag, exp_smul_conj_diagonal hU]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        ring
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hexp_eq]
    have hzero_sum : (0 : ℝ) = ∑ _k : Fin dIn, (0 : ℝ) := by simp
    rw [hzero_sum]
    refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
    have hc_pos : 0 < 2 * η₀ * (ν k + gamma / 2) := by
      have := hν k
      positivity
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * η₀ * (ν k + gamma / 2) * t)) atTop (𝓝 0) := by
      have hrew : (fun t : ℝ ↦ Real.exp (-2 * η₀ * (ν k + gamma / 2) * t)) =
          fun t ↦ Real.exp (-(2 * η₀ * (ν k + gamma / 2)) * t) := by
        ext t; congr 1; ring
      rw [hrew]
      exact tendsto_exp_neg_mul_atTop hc_pos
    simpa only [mul_zero, zero_mul] using (hexp0.const_mul (U i k)).mul_const (U j k)
  rw [tendsto_pi_nhds]
  intro i
  have hfn : (fun t : ℝ ↦ gfDiffVecWD Cov η₀ gamma hInv T D₀ t i) =
      fun t : ℝ ↦
        (∑ j : Fin dIn, NormedSpace.exp ((-2 * η₀ * t) • A) i j * (D₀ j - Dinf j)) + Dinf i := by
    ext t
    simp [gfDiffVecWD_def, A, Dinf, mulVec, dotProduct]
  rw [hfn]
  have hzero_i : (0 : ℝ) = ∑ _j : Fin dIn, (0 : ℝ) := by simp
  have hmv0 : Tendsto (fun t : ℝ ↦ ∑ j : Fin dIn,
      NormedSpace.exp ((-2 * η₀ * t) • A) i j * (D₀ j - Dinf j)) atTop (𝓝 0) := by
    rw [hzero_i]
    refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
    simpa only [zero_mul] using (hexp_entry i j).mul_const (D₀ j - Dinf j)
  have hadd := hmv0.add_const (Dinf i)
  rwa [zero_add] at hadd

/-- Spectral decomposition of the weight-decay trajectory `D(t)` and quadratic forms
`D(t)ᵀ Cov D(t)`, `D(t)ᵀ D(t)` in an orthogonal eigenbasis `Cov = U * diagonal ν * Uᵀ`
(Appendix D, Eq. `\ref{eq:loss_after_diagonalization}`). -/
theorem spectral_gfLossesWD {dIn : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hν : ∀ i, 0 ≤ ν i) (η₀ : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    (S₀ T : Fin dIn → ℝ) (t : ℝ) :
    let D := gfDiffVecWD Cov η₀ gamma hInv T (S₀ - T) t;
    (∀ i : Fin dIn,
      Uᵀ.mulVec D i =
        Real.exp (-2 * η₀ * (ν i + gamma / 2) * t) * (Uᵀ.mulVec S₀ i) -
          ((Real.exp (-2 * η₀ * (ν i + gamma / 2) * t) * ν i + gamma / 2) /
            (ν i + gamma / 2)) * (Uᵀ.mulVec T i)) ∧
      (D ⬝ᵥ Cov.mulVec D = ∑ i : Fin dIn, ν i * (Uᵀ.mulVec D i) ^ 2) ∧
      (D ⬝ᵥ D = ∑ i : Fin dIn, (Uᵀ.mulVec D i) ^ 2) := by
  dsimp only
  set D := gfDiffVecWD Cov η₀ gamma hInv T (S₀ - T) t
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hAdiag := add_half_smul_one_eq_conj_diagonal hUU hdiag gamma
  have hInvDiag := inv_add_half_smul_one_eq_conj_diagonal hU hdiag hν hgamma hInv
  have hexpDiag :
      NormedSpace.exp ((-2 * η₀ * t) • (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ))) =
        U * Matrix.diagonal (fun i ↦ Real.exp (-2 * η₀ * (ν i + gamma / 2) * t)) * Uᵀ := by
    rw [hAdiag, exp_smul_conj_diagonal hU]
    have hfn : (fun i : Fin dIn ↦ Real.exp (-2 * η₀ * t * (ν i + gamma / 2))) =
        fun i ↦ Real.exp (-2 * η₀ * (ν i + gamma / 2) * t) := by
      ext i
      congr 1
      ring
    rw [hfn]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let Dinf := -(gamma / 2) • (hInv.unit⁻¹.val.mulVec T)
    let d := ν i + gamma / 2
    have hd : d ≠ 0 := by
      dsimp only [d]
      linarith [hν i]
    have hDinf_coord : Uᵀ.mulVec Dinf i = -(gamma / 2) * d⁻¹ * Uᵀ.mulVec T i := by
      dsimp only [Dinf, d]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hInvDiag,
        transpose_mulVec_conj_diagonal hU]
      ring
    have hD_eq : D =
        (NormedSpace.exp ((-2 * η₀ * t) •
          (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))).mulVec (S₀ - T - Dinf) +
          Dinf :=
      gfDiffVecWD_def Cov η₀ gamma hInv T (S₀ - T) t
    rw [hD_eq, Matrix.mulVec_add, Pi.add_apply, hexpDiag, transpose_mulVec_conj_diagonal hU,
      Matrix.mulVec_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, hDinf_coord]
    set e := Real.exp (-2 * η₀ * (ν i + gamma / 2) * t)
    set s := Uᵀ.mulVec S₀ i
    set τ := Uᵀ.mulVec T i
    rw [div_eq_mul_inv]
    have h1 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
    calc e * (s - τ - -(gamma / 2) * d⁻¹ * τ) + -(gamma / 2) * d⁻¹ * τ
        = e * s - (e * (d * d⁻¹ - (gamma / 2) * d⁻¹) + (gamma / 2) * d⁻¹) * τ := by
            rw [h1]
            ring
      _ = e * s - (e * ν i + gamma / 2) * d⁻¹ * τ := by
            dsimp only [d]
            ring
  · rw [hdiag]
    exact dotProduct_conj_diagonal_mulVec U ν D
  · have h1 : (1 : Matrix (Fin dIn) (Fin dIn) ℝ) =
        U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hD1 : D = (U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ).mulVec D := by
      rw [← h1, Matrix.one_mulVec]
    conv_lhs =>
      rhs
      rw [hD1]
    simpa only [one_mul] using dotProduct_conj_diagonal_mulVec U (fun _ ↦ (1 : ℝ)) D

private lemma ortho_proj_memLp_and_integral_sq {Ω : Type*} [MeasureSpace Ω] {dIn : ℕ}
    {U : Matrix (Fin dIn) (Fin dIn) ℝ} (hU : Uᵀ * U = 1)
    {X : Ω → Fin dIn → ℝ} {v : ℝ}
    (hX_mem : ∀ j, MemLp (fun ω ↦ X ω j) 2 volume)
    (hX_cov : ∀ j k, ∫ ω, X ω j * X ω k = if j = k then v else 0)
    (i : Fin dIn) :
    MemLp (fun ω ↦ Uᵀ.mulVec (X ω) i) 2 volume ∧
      ∫ ω, (Uᵀ.mulVec (X ω) i) ^ 2 = v := by
  have hsum_fn : (fun ω ↦ Uᵀ.mulVec (X ω) i) =
      fun ω ↦ ∑ j : Fin dIn, U j i * X ω j := by
    ext ω
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hmeas : AEStronglyMeasurable (fun ω ↦ Uᵀ.mulVec (X ω) i) volume := by
    rw [hsum_fn]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hX_mem j).aestronglyMeasurable.const_mul (U j i)
  have hcoeff : ∀ ω, (Uᵀ.mulVec (X ω) i) ^ 2 =
      ∑ j : Fin dIn, ∑ k : Fin dIn, (U j i * U k i) * (X ω j * X ω k) := by
    intro ω
    have hm : Uᵀ.mulVec (X ω) i = ∑ j : Fin dIn, U j i * X ω j := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hm, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint_jk : ∀ j k : Fin dIn,
      Integrable (fun ω ↦ (U j i * U k i) * (X ω j * X ω k)) := fun j k ↦
    ((hX_mem j).integrable_mul (hX_mem k)).const_mul _
  have hint_sq : Integrable (fun ω ↦ (Uᵀ.mulVec (X ω) i) ^ 2) volume := by
    rw [funext hcoeff]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_jk j k
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hint_sq, ?_⟩
  rw [funext hcoeff, MeasureTheory.integral_finsetSum _ fun j _ ↦
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  have hrow : ∀ j : Fin dIn,
      (∫ ω, ∑ k : Fin dIn, (U j i * U k i) * (X ω j * X ω k)) = U j i ^ 2 * v := by
    intro j
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_jk j k]
    have hterm : ∀ k : Fin dIn,
        (∫ ω, (U j i * U k i) * (X ω j * X ω k)) =
          if j = k then U j i ^ 2 * v else 0 := by
      intro k
      rw [integral_const_mul, hX_cov j k]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hrow, ← Finset.sum_mul]
  have hcol_norm : ∑ j : Fin dIn, U j i ^ 2 = 1 := by
    have h1 : (Uᵀ * U) i i = (1 : Matrix (Fin dIn) (Fin dIn) ℝ) i i :=
      congrFun (congrFun hU i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
  rw [hcol_norm, one_mul]

private lemma gaussian_coord_cov {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {dIn : ℕ}
    {X : Ω → Fin dIn → ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ X ω j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩) volume)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ X ω j) volume)
    (hMem : ∀ j, MemLp (fun ω ↦ X ω j) 2 volume)
    (hMean : ∀ j, ∫ ω, X ω j = 0) (j k : Fin dIn) :
    ∫ ω, X ω j * X ω k = if j = k then (2 * (dIn : ℝ))⁻¹ else 0 := by
  let v : ℝ≥0 := ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩
  have hLaw' : ∀ m, ProbabilityTheory.HasLaw (fun ω ↦ X ω m)
      (ProbabilityTheory.gaussianReal 0 v) volume := hLaw
  by_cases hjk : j = k
  · subst hjk
    have hv := ProbabilityTheory.variance_eq_sub (hMem j)
    rw [(hLaw' j).variance_eq, hMean j, ProbabilityTheory.variance_id_gaussianReal] at hv
    have hv' : (v : ℝ) = (2 * (dIn : ℝ))⁻¹ := rfl
    rw [hv'] at hv
    simpa [sq] using hv.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
      (hIndep.indepFun hjk).integral_fun_mul_eq_mul_integral
        ((hMem j).integrable one_le_two).aestronglyMeasurable
        ((hMem k).integrable one_le_two).aestronglyMeasurable,
      hMean j, zero_mul]

/-- Exact finite-`d_in` initialization expectation of the weight-decay training and generalization
losses over i.i.d. Gaussian `S₀, T ~ N(0, (2 d_in)⁻¹ I)`: both expectations equal the integrals of
the weight-decay spectral kernels against `Cov.spectralMeasure hHerm` (Appendix D, Eqs. `(895)` and
`(900)`). -/
theorem expected_gfLossesWD_eq_spectralIntegral_gaussian
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn : ℕ} (hdIn : 0 < dIn)
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hHerm : Cov.IsHermitian) (hν : ∀ i, 0 ≤ ν i)
    {gamma : ℝ} (hgamma : 0 < gamma)
    (hInv : IsUnit (Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)))
    {S₀ T : Ω → Fin dIn → ℝ}
    (hS_law : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ S₀ ω j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩) volume)
    (hT_law : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ T ω j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩) volume)
    (hS_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ S₀ ω j) volume)
    (hT_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ T ω j) volume)
    (hST_indep : ProbabilityTheory.IndepFun S₀ T volume)
    (η₀ t : ℝ) :
    (∫ ω, gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t ⬝ᵥ
          Cov.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) =
      ∫ x, (1 / 2) * (Real.exp (-4 * η₀ * (x + gamma / 2) * t) +
        ((Real.exp (-2 * η₀ * (x + gamma / 2) * t) * x + gamma / 2) /
          (x + gamma / 2)) ^ 2) * x
        ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _ (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) ∧
    (∫ ω, gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t ⬝ᵥ
          gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t =
      ∫ x, (1 / 2) * (Real.exp (-4 * η₀ * (x + gamma / 2) * t) +
        ((Real.exp (-2 * η₀ * (x + gamma / 2) * t) * x + gamma / 2) /
          (x + gamma / 2)) ^ 2)
        ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _ (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) := by
  let v : ℝ≥0 := ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩
  have hS_law' : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ S₀ ω j)
      (ProbabilityTheory.gaussianReal 0 v) volume := hS_law
  have hT_law' : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ T ω j)
      (ProbabilityTheory.gaussianReal 0 v) volume := hT_law
  have hS_mem : ∀ j, MemLp (fun ω ↦ S₀ ω j) 2 volume := fun j ↦
    (hS_law' j).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hT_mem : ∀ j, MemLp (fun ω ↦ T ω j) 2 volume := fun j ↦
    (hT_law' j).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hS_mean : ∀ j, ∫ ω, S₀ ω j = 0 := fun j ↦ by
    rw [(hS_law' j).integral_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hT_mean : ∀ j, ∫ ω, T ω j = 0 := fun j ↦ by
    rw [(hT_law' j).integral_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hS_cov := gaussian_coord_cov hS_law hS_indep hS_mem hS_mean
  have hT_cov := gaussian_coord_cov hT_law hT_indep hT_mem hT_mean
  let K : ℝ → ℝ := fun x ↦
    (1 / 2) * (Real.exp (-4 * η₀ * (x + gamma / 2) * t) +
      ((Real.exp (-2 * η₀ * (x + gamma / 2) * t) * x + gamma / 2) / (x + gamma / 2)) ^ 2)
  have hcoord_sq : ∀ i : Fin dIn,
      Integrable (fun ω ↦
        (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2) ∧
      ∫ ω, (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2 =
        (dIn : ℝ)⁻¹ * K (ν i) := by
    intro i
    obtain ⟨hXS_mem, hXS_sq⟩ := ortho_proj_memLp_and_integral_sq hU hS_mem hS_cov i
    obtain ⟨hXT_mem, hXT_sq⟩ := ortho_proj_memLp_and_integral_sq hU hT_mem hT_cov i
    have hproj_meas : Measurable (fun x : Fin dIn → ℝ ↦ Uᵀ.mulVec x i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fun_prop
    have hind_ST : ProbabilityTheory.IndepFun
        (fun ω ↦ Uᵀ.mulVec (S₀ ω) i) (fun ω ↦ Uᵀ.mulVec (T ω) i) volume :=
      hST_indep.comp hproj_meas hproj_meas
    have hXS_mean : ∫ ω, Uᵀ.mulVec (S₀ ω) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
        ((hS_mem j).integrable one_le_two).const_mul _]
      simp [integral_const_mul, hS_mean]
    have hcross : ∫ ω, Uᵀ.mulVec (S₀ ω) i * Uᵀ.mulVec (T ω) i = 0 := by
      rw [hind_ST.integral_fun_mul_eq_mul_integral
        (hXS_mem.integrable one_le_two).aestronglyMeasurable
        (hXT_mem.integrable one_le_two).aestronglyMeasurable, hXS_mean, zero_mul]
    set a := Real.exp (-2 * η₀ * (ν i + gamma / 2) * t)
    set b := (Real.exp (-2 * η₀ * (ν i + gamma / 2) * t) * ν i + gamma / 2) / (ν i + gamma / 2)
    have hexp_fn :
        (fun ω ↦ (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2) =
        fun ω ↦ a ^ 2 * (Uᵀ.mulVec (S₀ ω) i) ^ 2 -
          2 * a * b * (Uᵀ.mulVec (S₀ ω) i * Uᵀ.mulVec (T ω) i) +
          b ^ 2 * (Uᵀ.mulVec (T ω) i) ^ 2 := by
      ext ω
      rw [(spectral_gfLossesWD hU hdiag hν η₀ hgamma hInv (S₀ ω) (T ω) t).1 i]
      ring
    have hint1 : Integrable (fun ω ↦ a ^ 2 * (Uᵀ.mulVec (S₀ ω) i) ^ 2) volume :=
      hXS_mem.integrable_sq.const_mul _
    have hint2 : Integrable
        (fun ω ↦ 2 * a * b * (Uᵀ.mulVec (S₀ ω) i * Uᵀ.mulVec (T ω) i)) volume :=
      (hXS_mem.integrable_mul hXT_mem).const_mul _
    have hint3 : Integrable (fun ω ↦ b ^ 2 * (Uᵀ.mulVec (T ω) i) ^ 2) volume :=
      hXT_mem.integrable_sq.const_mul _
    refine ⟨?_, ?_⟩
    · rw [hexp_fn]
      exact (hint1.sub hint2).add hint3
    · rw [hexp_fn,
        MeasureTheory.integral_add
          (f := fun ω ↦ a ^ 2 * (Uᵀ.mulVec (S₀ ω) i) ^ 2 -
            2 * a * b * (Uᵀ.mulVec (S₀ ω) i * Uᵀ.mulVec (T ω) i))
          (g := fun ω ↦ b ^ 2 * (Uᵀ.mulVec (T ω) i) ^ 2) (hint1.sub hint2) hint3,
        MeasureTheory.integral_sub
          (f := fun ω ↦ a ^ 2 * (Uᵀ.mulVec (S₀ ω) i) ^ 2)
          (g := fun ω ↦ 2 * a * b * (Uᵀ.mulVec (S₀ ω) i * Uᵀ.mulVec (T ω) i)) hint1 hint2,
        integral_const_mul, integral_const_mul, integral_const_mul, hXS_sq, hXT_sq, hcross]
      have ha2 : a ^ 2 = Real.exp (-4 * η₀ * (ν i + gamma / 2) * t) := by
        dsimp only [a]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      dsimp only [K]
      rw [ha2]
      dsimp only [b]
      ring
  have htr_fn :
      (fun ω ↦ gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t ⬝ᵥ
        Cov.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t)) =
      fun ω ↦ ∑ i : Fin dIn,
        ν i * (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2 :=
    funext fun ω ↦ (spectral_gfLossesWD hU hdiag hν η₀ hgamma hInv (S₀ ω) (T ω) t).2.1
  have hgen_fn :
      (fun ω ↦ gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t ⬝ᵥ
        gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) =
      fun ω ↦ ∑ i : Fin dIn,
        (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2 :=
    funext fun ω ↦ (spectral_gfLossesWD hU hdiag hν η₀ hgamma hInv (S₀ ω) (T ω) t).2.2
  refine ⟨?_, ?_⟩
  · rw [htr_fn, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hcoord_sq i).1.const_mul _]
    have hsum_eq :
        (∑ i : Fin dIn, ∫ ω,
          ν i * (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2) =
        (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, K (ν i) * ν i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, (hcoord_sq i).2]
      ring
    rw [hsum_eq]
    exact avg_eigenvalues_eq_integral_spectralMeasure hdIn hU hdiag hHerm (fun x ↦ K x * x)
  · rw [hgen_fn, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hcoord_sq i).1]
    have hsum_eq :
        (∑ i : Fin dIn, ∫ ω,
          (Uᵀ.mulVec (gfDiffVecWD Cov η₀ gamma hInv (T ω) (S₀ ω - T ω) t) i) ^ 2) =
        (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, K (ν i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hcoord_sq i).2
    rw [hsum_eq]
    exact avg_eigenvalues_eq_integral_spectralMeasure hdIn hU hdiag hHerm K

/-- Marchenko–Pastur training loss trajectory with L2 weight decay `γ` (Eq. `\ref{eq:WD_losses}`):
`(1 / 2) ∫ (exp(-4 η₀ (ν + γ/2) t) + ((exp(-2 η₀ (ν + γ/2) t) ν + γ/2) / (ν + γ/2))²) ν dMP(λ)`. -/
noncomputable def mpTrainLossWD (η₀ lam gamma t : ℝ) : ℝ :=
  (1 / 2) * ∫ ν,
    (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2) * ν
    ∂ProbabilityTheory.marchenkoPasturMeasure lam

theorem mpTrainLossWD_def (η₀ lam gamma t : ℝ) :
    mpTrainLossWD η₀ lam gamma t =
      (1 / 2) * ∫ ν,
        (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2) * ν
        ∂ProbabilityTheory.marchenkoPasturMeasure lam := by
  unfold mpTrainLossWD
  rfl

/-- Marchenko–Pastur generalization loss trajectory with L2 weight decay `γ`
(Eq. `\ref{eq:WD_losses}`):
`(1 / 2) ∫ (exp(-4 η₀ (ν + γ/2) t) + ((exp(-2 η₀ (ν + γ/2) t) ν + γ/2) / (ν + γ/2))²) dMP(λ)`. -/
noncomputable def mpGenLossWD (η₀ lam gamma t : ℝ) : ℝ :=
  (1 / 2) * ∫ ν,
    (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2)
    ∂ProbabilityTheory.marchenkoPasturMeasure lam

theorem mpGenLossWD_def (η₀ lam gamma t : ℝ) :
    mpGenLossWD η₀ lam gamma t =
      (1 / 2) * ∫ ν,
        (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2)
        ∂ProbabilityTheory.marchenkoPasturMeasure lam := by
  unfold mpGenLossWD
  rfl

private lemma wd_kernel_norm_le {η₀ gamma t ν : ℝ}
    (hη : 0 < η₀) (hgamma : 0 < gamma) (ht : 0 ≤ t) (hν : 0 ≤ ν) :
    ‖Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2‖ ≤ 2 := by
  have hden : 0 < ν + gamma / 2 := by linarith
  have hp4 : 0 ≤ 4 * η₀ * (ν + gamma / 2) * t := by positivity
  have hp2 : 0 ≤ 2 * η₀ * (ν + gamma / 2) * t := by positivity
  have he4_nonneg : 0 ≤ Real.exp (-4 * η₀ * (ν + gamma / 2) * t) := Real.exp_nonneg _
  have he4_le : Real.exp (-4 * η₀ * (ν + gamma / 2) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have he2_nonneg : 0 ≤ Real.exp (-2 * η₀ * (ν + gamma / 2) * t) := Real.exp_nonneg _
  have he2_le : Real.exp (-2 * η₀ * (ν + gamma / 2) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hq_nonneg :
      0 ≤ (Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2) :=
    div_nonneg (by positivity) hden.le
  have hq_le :
      (Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith
  have hsq_le :
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2 ≤ 1 :=
    pow_le_one₀ hq_nonneg hq_le
  rw [Real.norm_of_nonneg (by positivity)]
  linarith

private lemma tendsto_wd_kernel {η₀ gamma ν : ℝ}
    (hη : 0 < η₀) (hgamma : 0 < gamma) (hν : 0 ≤ ν) :
    Tendsto (fun t : ℝ ↦ Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2)
      atTop (𝓝 ((gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2)) := by
  have hexp_lim : ∀ c : ℝ, 0 < c →
      Tendsto (fun t : ℝ ↦ Real.exp (-c * η₀ * (ν + gamma / 2) * t)) atTop (𝓝 0) := by
    intro c hc
    have hrew : (fun t : ℝ ↦ Real.exp (-c * η₀ * (ν + gamma / 2) * t)) =
        fun t ↦ Real.exp (-(c * η₀ * (ν + gamma / 2)) * t) := funext fun t ↦ by congr 1; ring
    rw [hrew]
    exact tendsto_exp_neg_mul_atTop (by positivity)
  have hq : Tendsto (fun t : ℝ ↦
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2)
      atTop (𝓝 ((gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2)) := by
    have h1 := (((hexp_lim 2 two_pos).mul_const ν).add_const (gamma / 2)).div_const
      (ν + gamma / 2)
    simpa only [zero_mul, zero_add, div_pow] using h1.pow 2
  simpa only [zero_add] using (hexp_lim 4 (by norm_num)).add hq

/-- Late-time plateau of `mpTrainLossWD` as `t → ∞`:
`mpTrainLossWD η₀ lam gamma t → (γ² / 8) * ∫ ν, ν / (ν + γ/2)² dMP(λ)`. -/
theorem tendsto_mpTrainLossWD_atTop {η₀ lam gamma : ℝ}
    (hη : 0 < η₀) (hlam : 0 < lam) (hgamma : 0 < gamma) :
    Tendsto (mpTrainLossWD η₀ lam gamma) atTop
      (𝓝 ((gamma ^ 2 / 8) *
        ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam)) := by
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam.le
  have hint : Tendsto (fun t : ℝ ↦ ∫ ν,
      (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
        ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2) * ν ∂μ)
      atTop (𝓝 (∫ ν, ((gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2) * ν ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun t ↦ (by fun_prop : Measurable fun ν : ℝ ↦
        (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2) * ν
        ).aestronglyMeasurable)
      ⟨2 * ProbabilityTheory.marchenkoPasturUpperEdge lam, ?_⟩ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
      rw [norm_mul, Real.norm_of_nonneg hν.1]
      exact mul_le_mul (wd_kernel_norm_le hη hgamma ht hν.1) hν.2 hν.1 zero_le_two
    · filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
      exact (tendsto_wd_kernel hη hgamma hν.1).mul_const ν
  have hlim_eq : (1 / 2) * ∫ ν, ((gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2) * ν ∂μ =
      (gamma ^ 2 / 8) * ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ := by
    have hfun : (fun ν : ℝ ↦ ((gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2) * ν) =
        fun ν : ℝ ↦ (gamma ^ 2 / 4) * (ν / (ν + gamma / 2) ^ 2) := funext fun ν ↦ by ring
    rw [hfun, integral_const_mul]
    ring
  rw [← hlim_eq, funext (mpTrainLossWD_def η₀ lam gamma)]
  exact hint.const_mul (1 / 2)

/-- Late-time plateau of `mpGenLossWD` as `t → ∞`:
`mpGenLossWD η₀ lam gamma t → (γ² / 8) * ∫ ν, 1 / (ν + γ/2)² dMP(λ)`. -/
theorem tendsto_mpGenLossWD_atTop {η₀ lam gamma : ℝ}
    (hη : 0 < η₀) (hlam : 0 < lam) (hgamma : 0 < gamma) :
    Tendsto (mpGenLossWD η₀ lam gamma) atTop
      (𝓝 ((gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam)) := by
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam.le
  have hint : Tendsto (fun t : ℝ ↦ ∫ ν,
      (Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
        ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2) ∂μ)
      atTop (𝓝 (∫ ν, (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun t ↦ (by fun_prop : Measurable fun ν : ℝ ↦
        Real.exp (-4 * η₀ * (ν + gamma / 2) * t) +
          ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2
        ).aestronglyMeasurable)
      ⟨2, ?_⟩ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
      exact wd_kernel_norm_le hη hgamma ht hν.1
    · filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
      exact tendsto_wd_kernel hη hgamma hν.1
  have hlim_eq : (1 / 2) * ∫ ν, (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2 ∂μ =
      (gamma ^ 2 / 8) * ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ := by
    have hfun : (fun ν : ℝ ↦ (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2) =
        fun ν : ℝ ↦ (gamma ^ 2 / 4) * (1 / (ν + gamma / 2) ^ 2) := funext fun ν ↦ by ring
    rw [hfun, integral_const_mul]
    ring
  rw [← hlim_eq, funext (mpGenLossWD_def η₀ lam gamma)]
  exact hint.const_mul (1 / 2)

private lemma lowerEdge_pos_of_lt_one {lam : ℝ} (hlam1 : lam < 1) :
    0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := by
  rw [ProbabilityTheory.marchenkoPasturLowerEdge_def]
  exact sq_pos_of_pos (sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).2 (by norm_num; exact hlam1)))

/-- Repaired small-`γ` ridge asymptotics for the limiting training loss (repaired
Eq. `\ref{eq:underparam_WD}`): for `0 < λ < 1`,
`((γ² / 8) ∫ ν / (ν + γ/2)² dMP(λ)) / (γ² / (8(1 - λ))) → 1` as `γ → 0⁺`. -/
theorem tendsto_mpTrainLossWD_lim_div_gamma_sq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (fun gamma : ℝ ↦
      ((gamma ^ 2 / 8) *
        ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (8 * (1 - lam))))
      (𝓝[>] 0) (𝓝 1) := by
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam0.le
  have ha_pos : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := lowerEdge_pos_of_lt_one hlam1
  have hint : Tendsto (fun gamma : ℝ ↦ ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ν, ν⁻¹ ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun gamma ↦
        (by fun_prop : Measurable fun ν : ℝ ↦ ν / (ν + gamma / 2) ^ 2).aestronglyMeasurable)
      ⟨(ProbabilityTheory.marchenkoPasturLowerEdge lam)⁻¹, ?_⟩ ?_
    · filter_upwards [self_mem_nhdsWithin] with gamma hgamma
      rw [Set.mem_Ioi] at hgamma
      filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
      have hν_pos : 0 < ν := ha_pos.trans_le hν
      rw [Real.norm_of_nonneg (by positivity)]
      have hle1 : ν / (ν + gamma / 2) ^ 2 ≤ ν / ν ^ 2 :=
        div_le_div_of_nonneg_left hν_pos.le (sq_pos_of_pos hν_pos)
          (pow_le_pow_left₀ hν_pos.le (by linarith) 2)
      have hle2 : ν / ν ^ 2 = ν⁻¹ := by field_simp [hν_pos.ne']
      exact hle1.trans (hle2 ▸ inv_anti₀ ha_pos hν)
    · filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
      have hν_pos : 0 < ν := ha_pos.trans_le hν
      have hlim : Tendsto (fun gamma : ℝ ↦ ν / (ν + gamma / 2) ^ 2) (𝓝[>] 0) (𝓝 (ν / ν ^ 2)) := by
        have hca : ContinuousAt (fun gamma : ℝ ↦ ν / (ν + gamma / 2) ^ 2) 0 := by
          refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
          simpa using pow_ne_zero 2 hν_pos.ne'
        simpa using hca.continuousWithinAt.tendsto
      have heq : ν / ν ^ 2 = ν⁻¹ := by field_simp [hν_pos.ne']
      rwa [heq] at hlim
  rw [integral_inv_marchenkoPasturMeasure hlam0 hlam1] at hint
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hev : (fun gamma : ℝ ↦ (1 - lam) * ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ) =ᶠ[𝓝[>] 0]
      fun gamma : ℝ ↦
        ((gamma ^ 2 / 8) * ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ) /
          (gamma ^ 2 / (8 * (1 - lam))) := by
    filter_upwards [self_mem_nhdsWithin] with gamma hgamma
    rw [Set.mem_Ioi] at hgamma
    set I := ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ
    field_simp [hgamma.ne', h1lam.ne']
  have h1 : (1 - lam) * (1 - lam)⁻¹ = 1 := mul_inv_cancel₀ h1lam.ne'
  have hmul : Tendsto (fun gamma : ℝ ↦ (1 - lam) * ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 1) := by
    have hcm := hint.const_mul (1 - lam)
    rwa [h1] at hcm
  exact hmul.congr' hev

/-- Repaired small-`γ` ridge asymptotics for the limiting generalization loss (repaired
Eq. `\ref{eq:underparam_WD}`): for `0 < λ < 1`,
`((γ² / 8) ∫ 1 / (ν + γ/2)² dMP(λ)) / (γ² / (8(1 - λ)³)) → 1` as `γ → 0⁺`. -/
theorem tendsto_mpGenLossWD_lim_div_gamma_sq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (fun gamma : ℝ ↦
      ((gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (8 * (1 - lam) ^ 3)))
      (𝓝[>] 0) (𝓝 1) := by
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam0.le
  have ha_pos : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := lowerEdge_pos_of_lt_one hlam1
  have hint : Tendsto (fun gamma : ℝ ↦ ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ν, (ν ^ 2)⁻¹ ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun gamma ↦
        (by fun_prop : Measurable fun ν : ℝ ↦ 1 / (ν + gamma / 2) ^ 2).aestronglyMeasurable)
      ⟨(ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹, ?_⟩ ?_
    · filter_upwards [self_mem_nhdsWithin] with gamma hgamma
      rw [Set.mem_Ioi] at hgamma
      filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
      have hν_pos : 0 < ν := ha_pos.trans_le hν
      rw [Real.norm_of_nonneg (by positivity), one_div]
      exact (inv_anti₀ (sq_pos_of_pos hν_pos)
        (pow_le_pow_left₀ hν_pos.le (by linarith) 2)).trans
        (inv_anti₀ (sq_pos_of_pos ha_pos) (pow_le_pow_left₀ ha_pos.le hν 2))
    · filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
      have hν_pos : 0 < ν := ha_pos.trans_le hν
      have hca : ContinuousAt (fun gamma : ℝ ↦ 1 / (ν + gamma / 2) ^ 2) 0 := by
        refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
        simpa using pow_ne_zero 2 hν_pos.ne'
      simpa [one_div] using hca.continuousWithinAt.tendsto
  rw [integral_inv_sq_marchenkoPasturMeasure hlam0 hlam1] at hint
  have h1lam : 0 < (1 - lam) ^ 3 := pow_pos (sub_pos.mpr hlam1) 3
  have hev : (fun gamma : ℝ ↦ (1 - lam) ^ 3 * ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ) =ᶠ[𝓝[>] 0]
      fun gamma : ℝ ↦
        ((gamma ^ 2 / 8) * ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ) /
          (gamma ^ 2 / (8 * (1 - lam) ^ 3)) := by
    filter_upwards [self_mem_nhdsWithin] with gamma hgamma
    rw [Set.mem_Ioi] at hgamma
    set I := ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ
    field_simp [hgamma.ne', h1lam.ne']
  have h1 : (1 - lam) ^ 3 * ((1 - lam) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ h1lam.ne'
  have hmul : Tendsto (fun gamma : ℝ ↦ (1 - lam) ^ 3 * ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 1) := by
    have hcm := hint.const_mul ((1 - lam) ^ 3)
    rwa [h1] at hcm
  exact hmul.congr' hev

/-- Counterexample to the `1/4` prefactor in Eq. `\ref{eq:underparam_WD}`: at `λ = 1/4` and
`γ = 1/10`, the limiting training loss `(γ² / 8) ∫ ν / (ν + γ/2)² dMP(1/4)` is strictly smaller
than `γ² / (4(1 - λ))` (the paper omitted the `1/2` factor from Eq. `\ref{eq:WD_losses}`). -/
theorem underparam_wd_prefactor_counterexample :
    let lam : ℝ := 1 / 4;
    let gamma : ℝ := 1 / 10;
    ((gamma ^ 2 / 8) *
      ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) <
      gamma ^ 2 / (4 * (1 - lam)) := by
  dsimp only
  set lam : ℝ := 1 / 4
  set gamma : ℝ := 1 / 10
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hlam0 : (0 : ℝ) < lam := by norm_num
  have hlam1 : lam < 1 := by norm_num
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam0.le
  have ha_pos : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := lowerEdge_pos_of_lt_one hlam1
  have hint_inv : Integrable (fun ν : ℝ ↦ ν⁻¹) μ := by
    refine Integrable.mono'
      (integrable_const (ProbabilityTheory.marchenkoPasturLowerEdge lam)⁻¹)
      (by fun_prop : Measurable fun ν : ℝ ↦ ν⁻¹).aestronglyMeasurable ?_
    filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos.le.trans hν))]
    exact inv_anti₀ ha_pos hν
  have hint_le : ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂μ ≤ ∫ ν, ν⁻¹ ∂μ := by
    have hle : ∀ᵐ ν ∂μ, ν / (ν + gamma / 2) ^ 2 ≤ ν⁻¹ := by
      filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
      have hν_pos : 0 < ν := ha_pos.trans_le hν
      have h1 : ν / (ν + gamma / 2) ^ 2 ≤ ν / ν ^ 2 :=
        div_le_div_of_nonneg_left hν_pos.le (sq_pos_of_pos hν_pos)
          (pow_le_pow_left₀ hν_pos.le (by norm_num [gamma]) 2)
      have h2 : ν / ν ^ 2 = ν⁻¹ := by field_simp [hν_pos.ne']
      rwa [h2] at h1
    refine integral_mono_ae
      (Integrable.mono' (integrable_const (ProbabilityTheory.marchenkoPasturLowerEdge lam)⁻¹)
        (by fun_prop : Measurable fun ν : ℝ ↦ ν / (ν + gamma / 2) ^ 2).aestronglyMeasurable ?_)
      hint_inv hle
    filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1, hle] with ν hν hν_le
    have hν_pos : 0 < ν := ha_pos.trans_le hν
    rw [Real.norm_of_nonneg (by positivity)]
    exact hν_le.trans (inv_anti₀ ha_pos hν)
  rw [integral_inv_marchenkoPasturMeasure hlam0 hlam1] at hint_le
  norm_num [lam, gamma] at hint_le ⊢
  linarith

/-- Counterexample to the `1/4` prefactor in the generalization loss formula of
Eq. `\ref{eq:underparam_WD}`: at `λ = 1/4` and `γ = 1/10`,
`(γ² / 8) ∫ 1 / (ν + γ/2)² dMP(1/4) < γ² / (4(1 - λ)³)`. -/
theorem underparam_wd_gen_prefactor_counterexample :
    let lam : ℝ := 1 / 4;
    let gamma : ℝ := 1 / 10;
    ((gamma ^ 2 / 8) *
      ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) <
      gamma ^ 2 / (4 * (1 - lam) ^ 3) := by
  dsimp only
  set lam : ℝ := 1 / 4
  set gamma : ℝ := 1 / 10
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hlam0 : (0 : ℝ) < lam := by norm_num
  have hlam1 : lam < 1 := by norm_num
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam0.le
  have ha_pos : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := lowerEdge_pos_of_lt_one hlam1
  have hint_inv_sq : Integrable (fun ν : ℝ ↦ (ν ^ 2)⁻¹) μ := by
    refine Integrable.mono'
      (integrable_const ((ProbabilityTheory.marchenkoPasturLowerEdge lam) ^ 2)⁻¹)
      (by fun_prop : Measurable fun ν : ℝ ↦ (ν ^ 2)⁻¹).aestronglyMeasurable ?_
    filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ν))]
    exact inv_anti₀ (sq_pos_of_pos ha_pos) (pow_le_pow_left₀ ha_pos.le hν 2)
  have hint_le : ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ ≤ ∫ ν, (ν ^ 2)⁻¹ ∂μ := by
    have hle : ∀ᵐ ν ∂μ, 1 / (ν + gamma / 2) ^ 2 ≤ (ν ^ 2)⁻¹ := by
      filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1] with ν hν
      have hν_pos : 0 < ν := ha_pos.trans_le hν
      rw [one_div]
      exact inv_anti₀ (sq_pos_of_pos hν_pos) (pow_le_pow_left₀ hν_pos.le (by norm_num [gamma]) 2)
    refine integral_mono_ae
      (Integrable.mono'
        (integrable_const ((ProbabilityTheory.marchenkoPasturLowerEdge lam) ^ 2)⁻¹)
        (by fun_prop : Measurable fun ν : ℝ ↦ 1 / (ν + gamma / 2) ^ 2).aestronglyMeasurable ?_)
      hint_inv_sq hle
    filter_upwards [ae_ge_lowerEdge_marchenkoPasturMeasure hlam0 hlam1, hle] with ν hν hν_le
    rw [Real.norm_of_nonneg (by positivity)]
    exact hν_le.trans (inv_anti₀ (sq_pos_of_pos ha_pos) (pow_le_pow_left₀ ha_pos.le hν 2))
  rw [integral_inv_sq_marchenkoPasturMeasure hlam0 hlam1] at hint_le
  norm_num [lam, gamma] at hint_le ⊢
  linarith

/-- Asymptotic disproof of the training-loss prefactor in Eq. `\ref{eq:underparam_WD}`: for all
`0 < λ < 1`, the ratio of the limiting training loss to `γ² / (4(1 - λ))` does not converge to
`1` as `γ → 0⁺` (it converges to `1/2`). -/
theorem not_tendsto_mpTrainLossWD_lim_div_quarter_gamma_sq {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ¬ Tendsto (fun gamma : ℝ ↦
      ((gamma ^ 2 / 8) *
        ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (4 * (1 - lam))))
      (𝓝[>] 0) (𝓝 1) := by
  intro htend
  have hhalf : Tendsto (fun gamma : ℝ ↦
      (1 / 2 : ℝ) * (((gamma ^ 2 / 8) *
        ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (8 * (1 - lam)))))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * 1)) :=
    (tendsto_mpTrainLossWD_lim_div_gamma_sq hlam0 hlam1).const_mul (1 / 2)
  have heq : (fun gamma : ℝ ↦
      ((gamma ^ 2 / 8) *
        ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (4 * (1 - lam)))) =
      fun gamma : ℝ ↦
      (1 / 2 : ℝ) * (((gamma ^ 2 / 8) *
        ∫ ν, ν / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (8 * (1 - lam)))) := by
    ext gamma
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [← heq] at hhalf
  have h1 := tendsto_nhds_unique htend hhalf
  norm_num at h1

/-- Asymptotic disproof of the generalization-loss prefactor in Eq. `\ref{eq:underparam_WD}`: for
all `0 < λ < 1`, the ratio of the limiting generalization loss to `γ² / (4(1 - λ)³)` does not
converge to `1` as `γ → 0⁺` (it converges to `1/2`). -/
theorem not_tendsto_mpGenLossWD_lim_div_quarter_gamma_sq {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ¬ Tendsto (fun gamma : ℝ ↦
      ((gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (4 * (1 - lam) ^ 3)))
      (𝓝[>] 0) (𝓝 1) := by
  intro htend
  have hhalf : Tendsto (fun gamma : ℝ ↦
      (1 / 2 : ℝ) * (((gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (8 * (1 - lam) ^ 3))))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * 1)) :=
    (tendsto_mpGenLossWD_lim_div_gamma_sq hlam0 hlam1).const_mul (1 / 2)
  have heq : (fun gamma : ℝ ↦
      ((gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (4 * (1 - lam) ^ 3))) =
      fun gamma : ℝ ↦
      (1 / 2 : ℝ) * (((gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) /
        (gamma ^ 2 / (8 * (1 - lam) ^ 3))) := by
    ext gamma
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [← heq] at hhalf
  have h1 := tendsto_nhds_unique htend hhalf
  norm_num at h1

private lemma one_div_add_half_sq_mul_mpDensity_le {lam gamma : ℝ}
    (ha_pos : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam)
    (hgamma : 0 < gamma) (ν : ℝ) :
    (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν ≤
      (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ *
        ProbabilityTheory.marchenkoPasturDensity lam ν := by
  by_cases hν : ProbabilityTheory.marchenkoPasturLowerEdge lam ≤ ν
  · have hν_pos : 0 < ν := ha_pos.trans_le hν
    have hinv : 1 / (ν + gamma / 2) ^ 2 ≤
        (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ := by
      rw [one_div]
      exact (inv_anti₀ (sq_pos_of_pos hν_pos)
        (pow_le_pow_left₀ hν_pos.le (by linarith) 2)).trans
        (inv_anti₀ (sq_pos_of_pos ha_pos) (pow_le_pow_left₀ ha_pos.le hν 2))
    exact mul_le_mul_of_nonneg_right hinv (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν)
  · have hdens : ProbabilityTheory.marchenkoPasturDensity lam ν = 0 :=
      ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo
        (fun hmem ↦ lt_asymm (not_le.mp hν) hmem.1)
    rw [hdens, mul_zero, mul_zero]

/-- Overparameterized (`λ > 1`) small-`γ` generalization loss floor (Section 3.3, line 568):
because `marchenkoPasturMeasure lam` has a point mass `1 - λ⁻¹` at `0`, the limiting weight-decay
generalization loss `(γ² / 8) ∫ 1 / (ν + γ/2)² dMP(λ)` converges to `(1 / 2) * (1 - λ⁻¹)` rather
than `O(γ²)` as `γ → 0⁺`. -/
theorem tendsto_mpGenLossWD_lim_nhdsGT_zero_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (fun gamma : ℝ ↦
      (gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam)
      (𝓝[>] 0) (𝓝 ((1 / 2) * (1 - lam⁻¹))) := by
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have ha_pos : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := by
    rw [ProbabilityTheory.marchenkoPasturLowerEdge_def]
    have hsqrt_gt : 1 < Real.sqrt lam := by
      have : Real.sqrt 1 < Real.sqrt lam := Real.sqrt_lt_sqrt zero_le_one hlam
      simpa using this
    exact sq_pos_of_neg (sub_neg.mpr hsqrt_gt)
  have hmax : max 0 (1 - lam⁻¹) = 1 - lam⁻¹ :=
    max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam.le))
  have hbulk_bound : ∀ᶠ gamma : ℝ in 𝓝[>] 0,
      |(gamma ^ 2 / 8) *
        ∫ ν, (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν| ≤
        (gamma ^ 2 / 8) * (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with gamma hgamma
    rw [Set.mem_Ioi] at hgamma
    have hnonneg : 0 ≤
        ∫ ν, (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν :=
      integral_nonneg fun ν ↦ mul_nonneg (by positivity)
        (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν)
    rw [abs_of_nonneg (mul_nonneg (by positivity) hnonneg)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint_dens : Integrable (ProbabilityTheory.marchenkoPasturDensity lam) volume :=
      ProbabilityTheory.integrable_marchenkoPasturDensity lam
    have hle_int : ∫ ν, (1 / (ν + gamma / 2) ^ 2) *
          ProbabilityTheory.marchenkoPasturDensity lam ν ≤
        ∫ ν, (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ *
          ProbabilityTheory.marchenkoPasturDensity lam ν :=
      integral_mono_of_nonneg (.of_forall fun ν ↦ mul_nonneg (by positivity)
        (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν))
        (hint_dens.const_mul _)
        (.of_forall fun ν ↦ one_div_add_half_sq_mul_mpDensity_le ha_pos hgamma ν)
    have hint_eq : ∫ ν, ProbabilityTheory.marchenkoPasturDensity lam ν = lam⁻¹ := by
      rw [ProbabilityTheory.integral_marchenkoPasturDensity hlam0]
      exact min_eq_right (inv_le_one_of_one_le₀ hlam.le)
    rw [integral_const_mul, hint_eq] at hle_int
    have hmul_le : (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ * lam⁻¹ ≤
        (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ := by
      nth_rw 2 [← mul_one (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hlam.le) (by positivity)
    exact hle_int.trans hmul_le
  have hbulk_zero : Tendsto (fun gamma : ℝ ↦ (gamma ^ 2 / 8) *
      ∫ ν, (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν)
      (𝓝[>] 0) (𝓝 0) := by
    have htop : Tendsto (fun gamma : ℝ ↦
        (gamma ^ 2 / 8) * (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
      have hca : Tendsto (fun gamma : ℝ ↦
          (gamma ^ 2 / 8) * (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹)
          (𝓝 0)
          (𝓝 (((0 : ℝ) ^ 2 / 8) * (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹)) :=
        (by fun_prop : Continuous fun gamma : ℝ ↦
          (gamma ^ 2 / 8) * (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹).continuousAt
      have h0 : ((0 : ℝ) ^ 2 / 8) * (ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹ = 0 := by
        norm_num
      rw [h0] at hca
      exact tendsto_nhdsWithin_of_tendsto_nhds hca
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ hbulk_bound
    · filter_upwards with gamma
      exact norm_nonneg _
  have hev_eq : (fun gamma : ℝ ↦ (1 / 2) * (1 - lam⁻¹) + (gamma ^ 2 / 8) *
        ∫ ν, (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν) =ᶠ[𝓝[>] 0]
      fun gamma : ℝ ↦ (gamma ^ 2 / 8) * ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with gamma hgamma
    rw [Set.mem_Ioi] at hgamma
    let μ₁ : Measure ℝ := ENNReal.ofReal (max 0 (1 - lam⁻¹)) • Measure.dirac 0
    let μ₂ : Measure ℝ :=
      volume.withDensity (fun x ↦ ↑(Real.toNNReal (ProbabilityTheory.marchenkoPasturDensity lam x)))
    have hmeas_nn :
        Measurable (fun x ↦ Real.toNNReal (ProbabilityTheory.marchenkoPasturDensity lam x)) :=
      (ProbabilityTheory.measurable_marchenkoPasturDensity lam).real_toNNReal
    have hint₁ : Integrable (fun ν : ℝ ↦ 1 / (ν + gamma / 2) ^ 2) μ₁ :=
      (integrable_dirac (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_lt_top.ne
    have hint_mul_dens : Integrable (fun ν : ℝ ↦
        (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν) volume := by
      refine ((ProbabilityTheory.integrable_marchenkoPasturDensity lam).const_mul
        ((ProbabilityTheory.marchenkoPasturLowerEdge lam ^ 2)⁻¹)).mono'
        ((by fun_prop : Measurable fun ν : ℝ ↦ 1 / (ν + gamma / 2) ^ 2).aestronglyMeasurable.mul
          (ProbabilityTheory.measurable_marchenkoPasturDensity lam).aestronglyMeasurable)
        (ae_of_all _ fun ν ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν))]
      exact one_div_add_half_sq_mul_mpDensity_le ha_pos hgamma ν
    have hint₂ : Integrable (fun ν : ℝ ↦ 1 / (ν + gamma / 2) ^ 2) μ₂ := by
      rw [integrable_withDensity_iff hmeas_nn.coe_nnreal_ennreal
        (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
      refine hint_mul_dens.congr (ae_of_all _ fun ν ↦ ?_)
      dsimp only
      rw [ENNReal.coe_toReal,
        Real.coe_toNNReal _ (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν), mul_comm]
    have hmp : μ = μ₁ + μ₂ := by
      change ProbabilityTheory.marchenkoPasturMeasure lam = μ₁ + μ₂
      rw [ProbabilityTheory.marchenkoPasturMeasure_of_pos hlam0]
      congr 2
    have hdirac : ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ₁ =
        max 0 (1 - lam⁻¹) * (1 / (0 + gamma / 2) ^ 2) := by
      simp only [μ₁, integral_smul_measure, integral_dirac, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (le_max_left 0 _)]
    have hbulk_eq : ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ₂ =
        ∫ ν, (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν := by
      dsimp only [μ₂]
      rw [integral_withDensity_eq_integral_smul hmeas_nn]
      refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν), mul_comm]
    rw [hmp, integral_add_measure hint₁ hint₂, hdirac, hbulk_eq, hmax]
    have hlead : (gamma ^ 2 / 8) * ((1 - lam⁻¹) * (1 / (0 + gamma / 2) ^ 2)) =
        (1 / 2) * (1 - lam⁻¹) := by
      field_simp [hgamma.ne']
      ring
    rw [mul_add, hlead]
  have hsum : Tendsto (fun gamma : ℝ ↦ (1 / 2) * (1 - lam⁻¹) + (gamma ^ 2 / 8) *
      ∫ ν, (1 / (ν + gamma / 2) ^ 2) * ProbabilityTheory.marchenkoPasturDensity lam ν)
      (𝓝[>] 0) (𝓝 ((1 / 2) * (1 - lam⁻¹))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hbulk_zero
  exact hsum.congr' hev_eq

/-- Asymptotic disproof of the overparameterized (`λ > 1`) small-`γ` vanishing claim in
Section 3.3 (line 568): because the limiting generalization loss converges to
`(1 / 2) * (1 - λ⁻¹) > 0` as `γ → 0⁺`, it does not converge to `0`. -/
theorem not_tendsto_mpGenLossWD_lim_zero_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ¬ Tendsto (fun gamma : ℝ ↦
      (gamma ^ 2 / 8) *
        ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam)
      (𝓝[>] 0) (𝓝 0) := by
  intro hzero
  have hlim := tendsto_nhds_unique (tendsto_mpGenLossWD_lim_nhdsGT_zero_of_one_lt hlam) hzero
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  linarith

/-- For `λ > 0`, `γ > 0`, and `t : ℝ`, if the late-time generalization plateau satisfies
`ε / 4 ≤ (γ² / 8) * ∫ 1 / (ν + γ/2)² dMP(λ)`, then the finite-time weight-decay generalization
loss `mpGenLossWD η₀ lam gamma t` stays strictly above `ε / 4` (hence accuracy never reaches the
threshold value corresponding to `ε / 4`). -/
theorem mpGenLossWD_gt_plateau {η₀ lam gamma eps t : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hplateau : eps / 4 ≤ (gamma ^ 2 / 8) *
      ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂ProbabilityTheory.marchenkoPasturMeasure lam) :
    eps / 4 < mpGenLossWD η₀ lam gamma t := by
  set μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam.le
  have hexp_le : ∀ c : ℝ, 0 ≤ c →
      ∀ ν ∈ Icc 0 (ProbabilityTheory.marchenkoPasturUpperEdge lam),
      Real.exp (-c * η₀ * (ν + gamma / 2) * t) ≤
        Real.exp (c * |η₀| * (ProbabilityTheory.marchenkoPasturUpperEdge lam +
          gamma / 2) * |t|) := by
    intro c hc ν hν
    rw [Real.exp_le_exp]
    have hνg : |ν + gamma / 2| ≤ ProbabilityTheory.marchenkoPasturUpperEdge lam + gamma / 2 := by
      rw [abs_of_nonneg (by linarith [hν.1])]
      linarith [hν.2]
    calc -c * η₀ * (ν + gamma / 2) * t
        ≤ |-c * η₀ * (ν + gamma / 2) * t| := le_abs_self _
      _ = c * |η₀| * |ν + gamma / 2| * |t| := by
          simp [abs_mul, abs_neg, abs_of_nonneg hc]
      _ ≤ c * |η₀| * (ProbabilityTheory.marchenkoPasturUpperEdge lam + gamma / 2) * |t| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hνg (by positivity)) (abs_nonneg t)
  have hint_e4 : Integrable (fun ν : ℝ ↦ Real.exp (-4 * η₀ * (ν + gamma / 2) * t)) μ := by
    refine (integrable_const (Real.exp (4 * |η₀| *
        (ProbabilityTheory.marchenkoPasturUpperEdge lam + gamma / 2) * |t|))).mono'
      (by fun_prop : Continuous fun ν : ℝ ↦
        Real.exp (-4 * η₀ * (ν + gamma / 2) * t)).aestronglyMeasurable ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hexp_le 4 (by norm_num) ν hν
  have hint_pos : 0 < ∫ ν, Real.exp (-4 * η₀ * (ν + gamma / 2) * t) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun ν ↦ (Real.exp_pos _).le) hint_e4,
      show Function.support (fun ν : ℝ ↦ Real.exp (-4 * η₀ * (ν + gamma / 2) * t)) = Set.univ from
        by ext ν; simp [(Real.exp_pos _).ne'], measure_univ]
    exact zero_lt_one
  have hint_sq : Integrable (fun ν : ℝ ↦
      ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2)) ^ 2) μ := by
    let C : ℝ := (Real.exp (2 * |η₀| *
      (ProbabilityTheory.marchenkoPasturUpperEdge lam + gamma / 2) * |t|) *
      ProbabilityTheory.marchenkoPasturUpperEdge lam + gamma / 2) / (gamma / 2)
    refine (integrable_const (C ^ 2)).mono'
      (by fun_prop : Measurable fun ν : ℝ ↦
        ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
          (ν + gamma / 2)) ^ 2).aestronglyMeasurable ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    have hν0 : 0 ≤ ν := hν.1
    have hb0 : 0 ≤ ProbabilityTheory.marchenkoPasturUpperEdge lam :=
      (ProbabilityTheory.marchenkoPasturUpperEdge_pos lam).le
    have hden_pos : 0 < ν + gamma / 2 := by linarith
    have he2 := hexp_le 2 (by norm_num) ν hν
    have hq_le :
        (Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) / (ν + gamma / 2) ≤ C := by
      refine div_le_div₀ (by positivity) ?_ (half_pos hgamma) (by linarith)
      have hmul : Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν ≤
          Real.exp (2 * |η₀| *
            (ProbabilityTheory.marchenkoPasturUpperEdge lam + gamma / 2) * |t|) *
            ProbabilityTheory.marchenkoPasturUpperEdge lam :=
        mul_le_mul he2 hν.2 hν0 (Real.exp_nonneg _)
      linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hden_pos.le) hq_le 2
  have hint_lim : Integrable (fun ν : ℝ ↦ (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Measurable fun ν : ℝ ↦
        (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2).aestronglyMeasurable ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (pow_le_pow_left₀ (half_pos hgamma).le (by linarith [hν.1]) 2)
      (sq_nonneg _)
  have hmono : ∫ ν, (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2 ∂μ ≤
      ∫ ν, ((Real.exp (-2 * η₀ * (ν + gamma / 2) * t) * ν + gamma / 2) /
        (ν + gamma / 2)) ^ 2 ∂μ := by
    refine integral_mono_ae hint_lim hint_sq ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    have hden_pos : 0 < ν + gamma / 2 := by linarith [hν.1]
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact div_le_div_of_nonneg_right
      (by nlinarith [Real.exp_nonneg (-2 * η₀ * (ν + gamma / 2) * t), hν.1]) hden_pos.le
  have hlim_eq : (1 / 2) * ∫ ν, (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2 ∂μ =
      (gamma ^ 2 / 8) * ∫ ν, 1 / (ν + gamma / 2) ^ 2 ∂μ := by
    have hfun : (fun ν : ℝ ↦ (gamma / 2) ^ 2 / (ν + gamma / 2) ^ 2) =
        fun ν : ℝ ↦ (gamma ^ 2 / 4) * (1 / (ν + gamma / 2) ^ 2) := funext fun ν ↦ by ring
    rw [hfun, integral_const_mul]
    ring
  rw [mpGenLossWD_def, integral_add hint_e4 hint_sq]
  linarith

/-- Strict inequality witnessing the typographical discrepancy in the grokking-time expression of
Eq. `\ref{eq:underparam_WD}`: for `η₀ > 0` and `0 < λ < 1`, the printed formula with
`log(1 + √λ)` is strictly smaller than the small-`ε` limit `log(1 / (1 - √λ))`. -/
theorem wd_grokking_time_log_one_add_lt {η₀ lam : ℝ} (hη : 0 < η₀)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Real.log (1 + Real.sqrt lam) / (2 * η₀ * (1 - Real.sqrt lam) ^ 2) <
      Real.log (1 / (1 - Real.sqrt lam)) / (2 * η₀ * (1 - Real.sqrt lam) ^ 2) := by
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hs_lt : Real.sqrt lam < 1 := (Real.sqrt_lt' zero_lt_one).2 (by norm_num; exact hlam1)
  have h1s_pos : 0 < 1 - Real.sqrt lam := sub_pos.mpr hs_lt
  have hden_pos : 0 < 2 * η₀ * (1 - Real.sqrt lam) ^ 2 := by positivity
  refine div_lt_div_of_pos_right ?_ hden_pos
  refine Real.log_lt_log (by linarith) ?_
  rw [lt_div_iff₀ h1s_pos]
  nlinarith [sq_pos_of_pos hs_pos]

end WeightDecay

end Papers.arxiv_2310_16441
