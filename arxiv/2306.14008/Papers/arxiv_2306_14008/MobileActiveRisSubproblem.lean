module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SuccessiveConvex.Majorants
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2306_14008.ApproximationLemma
public import Papers.arxiv_2306_14008.MobilePassiveRisSubproblem
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Mobile-UAV Active RIS Convex SCA Subproblem

Formalization of the active-RIS Hermitian quadratic reformulation and convex SCA subproblem
`\label{problem_psi_1}` (`\label{problem_psi}`,
lines 807–852 of `arXiv:2306.14008v1`) from Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van
Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and Markku Juntti, *"Fairness Enhancement
of UAV Systems with Hybrid Active-Passive RIS"*:

1. **Hermitian Quadratic Reformulation**: active-element cascaded channel vector
   `mobileActiveSignalVec`, passive-augmented direct scalar `mobileActivePassiveConst`, signal
   numerator Hermitian matrix `mobileActiveNumMatrix`, linear coefficient vector
   `mobileActiveNumVec`, constant `mobileActiveNumConst`, repaired noise covariance matrix
   `mobileActiveNoiseMatrix` (restoring the omitted `σ_r^2` factor in line 813), total numerator
   plus noise matrix `mobileActiveTotalMatrix`, diagonal active power matrix
   `mobileActivePowerMatrix`, quadratic identities (`mobileActiveSignal_norm_sq_eq_quad`,
   `mobileNoiseVar_eq_activeQuad`, `mobileSlotRisPower_eq_activeQuad`), and counterexample
   `tildeD_missing_sigmaR2_counterexample` against the literal `literalActiveNoiseMatrix`.
2. **Convex Active-RIS SCA Subproblem**: tangent numerator lower bound
   `mobileActiveNumLowerBound`, feasible set `IsMobileActiveRisApproxFeasible` anchored at
   `(ψ₀, ϑ₀)`, soundness `mobileActiveRisApprox_sound`, anchor tightness
   `mobileActiveRisApprox_tight`, and convexity `convex_mobileActiveRisApproxFeasible`.

## Main declarations

- `Papers.arxiv_2306_14008.mobileActiveSignalVec`,
  `Papers.arxiv_2306_14008.mobileActivePassiveConst`,
  `Papers.arxiv_2306_14008.mobileActiveNumMatrix`,
  `Papers.arxiv_2306_14008.mobileActiveNumVec`,
  `Papers.arxiv_2306_14008.mobileActiveNumConst`,
  `Papers.arxiv_2306_14008.mobileActiveNoiseMatrix`,
  `Papers.arxiv_2306_14008.literalActiveNoiseMatrix`,
  `Papers.arxiv_2306_14008.tildeD_missing_sigmaR2_counterexample`,
  `Papers.arxiv_2306_14008.mobileActiveTotalMatrix`,
  `Papers.arxiv_2306_14008.mobileActivePowerMatrix`.
- `Papers.arxiv_2306_14008.mobileActiveSignal_norm_sq_eq_quad`,
  `Papers.arxiv_2306_14008.mobileNoiseVar_eq_activeQuad`,
  `Papers.arxiv_2306_14008.mobileSlotRisPower_eq_activeQuad`,
  `Papers.arxiv_2306_14008.mobileActiveNumLowerBound`,
  `Papers.arxiv_2306_14008.IsMobileActiveRisApproxFeasible`,
  `Papers.arxiv_2306_14008.mobileActiveRisApprox_sound`,
  `Papers.arxiv_2306_14008.mobileActiveRisApprox_tight`,
  `Papers.arxiv_2306_14008.convex_mobileActiveRisApproxFeasible`.

## Source correspondence

Corresponds to Section IV-D (`\label{problem_psi}`, lines 807–852) of
`main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

1. **Omitted `\sigma_{\mathrm{r}}^2` factor in `\tilde{\mathbf{D}}_k` (line 813 of
   `arXiv:2306.14008v1`)**: `\tilde{\mathbf{D}}_k` omits `\sigma_{\mathrm{r}}^2`, causing a
   mismatch with active-RIS noise variance whenever `\sigma_{\mathrm{r}}^2 \neq 1`
   (`tildeD_missing_sigmaR2_counterexample`).
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder
open Filter Set

namespace Papers.arxiv_2306_14008

section ActiveRisSubproblem

private lemma quadForm_col_mul_conjTranspose {N : ℕ} (u x : EuclideanSpace ℂ (Fin N)) :
    (star x.ofLp ⬝ᵥ
      ((Matrix.replicateCol (Fin 1) u.ofLp * (Matrix.replicateCol (Fin 1) u.ofLp)ᴴ) *ᵥ
        x.ofLp)).re = ‖⟪u, x⟫_ℂ‖ ^ 2 := by
  have hdot : star x.ofLp ⬝ᵥ
      ((Matrix.replicateCol (Fin 1) u.ofLp * (Matrix.replicateCol (Fin 1) u.ofLp)ᴴ) *ᵥ x.ofLp) =
      star ⟪u, x⟫_ℂ * ⟪u, x⟫_ℂ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.conjTranspose_apply, Fintype.sum_unique, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply', RCLike.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [hdot, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma quadForm_diagonal_ofReal {N : ℕ} (d : Fin N → ℝ) (x : EuclideanSpace ℂ (Fin N)) :
    (star x.ofLp ⬝ᵥ (Matrix.diagonal (fun n ↦ (d n : ℂ)) *ᵥ x.ofLp)).re =
      ∑ n : Fin N, d n * ‖x n‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : (starRingEnd ℂ) (x.ofLp n) * ((d n : ℂ) * x.ofLp n) =
      (d n : ℂ) * ((starRingEnd ℂ) (x.ofLp n) * x.ofLp n) := by ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma posSemidef_diagonal_ofReal {N : ℕ} {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n) :
    (Matrix.diagonal fun n ↦ (d n : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; exact fun n ↦ by exact_mod_cast hd n

private lemma norm_sq_euc3_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = 1) : ‖x - y‖ = 1 := by
  have hsq : ‖x - y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith
  nlinarith [norm_nonneg (x - y)]

/-- Active-element cascaded channel vector `u_k[t]` supported on `net.activeSet`. -/
noncomputable def mobileActiveSignalVec (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    EuclideanSpace ℂ (Fin net.N) :=
  WithLp.toLp 2 fun n ↦
    if n ∈ net.activeSet then (starRingEnd ℂ) (mobileCascadeVec net t k v_t w_t n) else 0

@[simp, grind =]
theorem mobileActiveSignalVec_apply (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) (n : Fin net.N) :
    mobileActiveSignalVec net t k v_t w_t n =
      if n ∈ net.activeSet then (starRingEnd ℂ) (mobileCascadeVec net t k v_t w_t n) else 0 := rfl

/-- Passive-augmented direct channel scalar `h̄̄_{0,k}[t] = h̄_{0,k}[t] + φ[t]ᵀ h̃_{12,k}[t]`. -/
noncomputable def mobileActivePassiveConst (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (φ_t : Fin net.N → ℂ) : ℂ :=
  mobileDirectScalar net t k v_t w_t +
    ∑ n ∉ net.activeSet, φ_t n * mobileCascadeVec net t k v_t w_t n

/-- Active-RIS signal numerator matrix `D_k[t] = h̃_{12,k}^*[t] h̃_{12,k}ᵀ[t]` restricted
to `net.activeSet`. -/
noncomputable def mobileActiveNumMatrix (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    Matrix (Fin net.N) (Fin net.N) ℂ :=
  Matrix.replicateCol (Fin 1) (mobileActiveSignalVec net t k v_t w_t).ofLp *
    (Matrix.replicateCol (Fin 1) (mobileActiveSignalVec net t k v_t w_t).ofLp)ᴴ

/-- Active-RIS signal linear coefficient vector `d_k[t] = h̄̄_{0,k}[t] • u_k[t]`. -/
noncomputable def mobileActiveNumVec (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (φ_t : Fin net.N → ℂ) : EuclideanSpace ℂ (Fin net.N) :=
  mobileActivePassiveConst net t k v_t w_t φ_t • mobileActiveSignalVec net t k v_t w_t

/-- Active-RIS signal constant `z_k[t] = |h̄̄_{0,k}[t]|^2`. -/
noncomputable def mobileActiveNumConst (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (φ_t : Fin net.N → ℂ) : ℝ :=
  ‖mobileActivePassiveConst net t k v_t w_t φ_t‖ ^ 2

/-- Repaired active-RIS noise covariance matrix
`D̃_k = σ_r^2 H̃_{2,k} H̃_{2,k}ᴴ` restricted to `net.activeSet` (restoring the omitted
`σ_r^2` factor in line 813 of `arXiv:2306.14008v1`). -/
noncomputable def mobileActiveNoiseMatrix (net : MobileNetwork) (k : Fin net.K) :
    Matrix (Fin net.N) (Fin net.N) ℂ :=
  Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then
    net.sigmaR2 * ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
    else 0 : ℝ) : ℂ)

/-- Literal active-RIS noise matrix `H̃_{2,k} H̃_{2,k}ᴴ` printed in line 813 of
`arXiv:2306.14008v1`, which omits the factor `σ_r^2`. -/
noncomputable def literalActiveNoiseMatrix (net : MobileNetwork) (k : Fin net.K) :
    Matrix (Fin net.N) (Fin net.N) ℂ :=
  Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then
    ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
    else 0 : ℝ) : ℂ)

/-- Counterexample showing that `literalActiveNoiseMatrix` (omitting `σ_r^2` in line 813)
disagrees with the active-RIS noise variance `mobileNoiseVar - net.sigmaU2` whenever
`σ_r^2 ≠ 1`, while `mobileActiveNoiseMatrix` matches it exactly. -/
theorem tildeD_missing_sigmaR2_counterexample :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T)
      (t : Fin net.T) (k : Fin net.K),
      IsMobileWellPosed net ∧ IsMobileFeasible net dec ∧
      let ψ := WithLp.toLp 2 (dec.risCoeff t)
      (star ψ.ofLp ⬝ᵥ (literalActiveNoiseMatrix net k *ᵥ ψ.ofLp)).re + net.sigmaU2 ≠
        mobileNoiseVar net dec t k ∧
      (star ψ.ofLp ⬝ᵥ (mobileActiveNoiseMatrix net k *ᵥ ψ.ofLp)).re + net.sigmaU2 =
        mobileNoiseVar net dec t k := by
  let net : MobileNetwork :=
    ⟨1, 1, 1, 1, {0}, !₂[0, 0, 0], fun _ ↦ !₂[1, 0, 0], fun _ _ ↦ EuclideanSpace.single 0 1,
      fun _ ↦ Matrix.of fun _ _ ↦ 1, fun _ ↦ EuclideanSpace.single 0 1,
      1, 2, 2, 2, 10, 100, 2, 1, 2, 1⟩
  let v : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
  let w : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  let dec : MobileDecision 1 1 1 1 := ⟨fun _ _ ↦ 1, v, w, fun _ _ ↦ 1⟩
  have hRisUeNe : ∀ k : Fin 1, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; norm_num [net] at h0
  have hWP : IsMobileWellPosed net :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net],
      by norm_num [net], by norm_num [net], by norm_num [net], by norm_num [net], hRisUeNe⟩
  have hSep : IsMobileSeparated net v :=
    ⟨fun _ _ h ↦ by
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v, net] at h2,
     fun _ h ↦ by
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [v, net] at h2,
     hRisUeNe⟩
  have hNur : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ = 1 :=
    norm_sq_euc3_eq (by norm_num)
  have hNru : ‖(!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) - !₂[1, 0, 0]‖ = 1 :=
    norm_sq_euc3_eq (by norm_num)
  have hFeas : IsMobileFeasible net dec := by
    refine ⟨hSep, fun _ ↦ rfl, fun t ↦ Fin.elim0 t, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [dec],
      fun t ↦ by dsimp only [dec, w, net]; fin_cases t; simp,
      fun s n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun s n _ ↦ by dsimp only [dec, net]; simp, fun t ↦ ?_⟩
    dsimp only [dec, w, net]; fin_cases t; rw [mobileSlotRisPower_def]
    simp only [Fin.isValue, norm_one, one_pow, Finset.univ_unique, Fin.default_eq_zero,
      Fin.zero_eta, uavRisChannel_apply, Real.one_rpow, Complex.ofReal_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀, Matrix.of_apply, mul_one,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_singleton, one_smul, PiLp.norm_single, smul_add]
    rw [hNur]; norm_num
  refine ⟨net, dec, 0, 0, hWP, hFeas, ?_, ?_⟩
  · rw [literalActiveNoiseMatrix, quadForm_diagonal_ofReal, mobileNoiseVar_def]
    dsimp only [dec, net]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.mem_singleton,
      risUeChannel_apply, Real.one_rpow, Complex.ofReal_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_inv_cancel₀, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      one_mul, norm_one, one_pow, Finset.sum_ite_eq', ↓reduceIte, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Finset.sum_singleton, add_left_inj]
    rw [hNru]; norm_num
  · rw [mobileActiveNoiseMatrix, quadForm_diagonal_ofReal, mobileNoiseVar_def]
    dsimp only [dec, net]; simp [risUeChannel_apply]

/-- Total active-RIS numerator matrix `D̄_k[t] = D_k[t] + D̃_k`. -/
noncomputable def mobileActiveTotalMatrix (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    Matrix (Fin net.N) (Fin net.N) ℂ :=
  mobileActiveNumMatrix net t k v_t w_t + mobileActiveNoiseMatrix net k

/-- Active-RIS transmit power matrix `Ξ[t] = diag(ξ̃_1[t], ..., ξ̃_N[t])`. -/
noncomputable def mobileActivePowerMatrix (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt)) :
    Matrix (Fin net.N) (Fin net.N) ℂ :=
  Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then
    net.sigmaR2 + net.zeta0 * ‖v_t - net.risLoc‖ ^ (-net.eps1) *
      (∑ j, ‖net.G1 t n j‖ ^ 2) * ‖w_t‖ ^ 2
    else 0 : ℝ) : ℂ)

private lemma posSemidef_mobileActiveNoiseMatrix (net : MobileNetwork) (k : Fin net.K)
    (hR : 0 ≤ net.sigmaR2) : (mobileActiveNoiseMatrix net k).PosSemidef := by
  refine posSemidef_diagonal_ofReal fun n ↦ ?_
  split_ifs
  · exact mul_nonneg hR (sq_nonneg _)
  · exact le_rfl

private lemma posSemidef_mobileActiveTotalMatrix (net : MobileNetwork) (t : Fin net.T)
    (k : Fin net.K) (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (hR : 0 ≤ net.sigmaR2) : (mobileActiveTotalMatrix net t k v_t w_t).PosSemidef := by
  rw [mobileActiveTotalMatrix, mobileActiveNumMatrix]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).add
    (posSemidef_mobileActiveNoiseMatrix net k hR)

private lemma posSemidef_mobileActivePowerMatrix (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (hZeta : 0 ≤ net.zeta0) (hR : 0 ≤ net.sigmaR2) :
    (mobileActivePowerMatrix net t v_t w_t).PosSemidef := by
  refine posSemidef_diagonal_ofReal fun n ↦ ?_
  split_ifs
  · exact add_nonneg hR (mul_nonneg (mul_nonneg (mul_nonneg hZeta
      (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (sq_nonneg _))
  · exact le_rfl

private lemma norm_sqrt_psd_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt M) x‖ ^ 2 = (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re := by
  have hsq : CFC.sqrt M * 1 * CFC.sqrt M = M := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hinner : ⟪Matrix.toEuclideanLin (CFC.sqrt M) x,
      Matrix.toEuclideanLin (CFC.sqrt M) x⟫_ℂ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (𝕜 := ℂ) M 1 x
    have hone : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt M) x) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt M) x := by ext i; simp [Matrix.toLpLin_apply]
    rw [hone, Matrix.toEuclideanCLM_apply, hsq] at h1; rw [h1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct,
      Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hnorm : ((‖Matrix.toEuclideanLin (CFC.sqrt M) x‖ ^ 2 : ℝ) : ℂ) =
      ⟪Matrix.toEuclideanLin (CFC.sqrt M) x, Matrix.toEuclideanLin (CFC.sqrt M) x⟫_ℂ := by
    push_cast
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Matrix.toEuclideanLin (CFC.sqrt M) x)).symm
  have hre := congrArg Complex.re hnorm; rw [Complex.ofReal_re, hinner] at hre; exact hre

/-- Quadratic identity for the effective channel signal power in active RIS coefficients `ψ`:
`‖h̄_{0,k}[t] + ∑ n, (ψ_n + φ_n) h̃_{12,kn}[t]‖^2 = (ψᴴ D_k[t] ψ).re + 2 Re⟪d_k[t], ψ⟫ + z_k[t]`. -/
theorem mobileActiveSignal_norm_sq_eq_quad (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (φ_t ψ_t : Fin net.N → ℂ) (hφ : ∀ n, n ∈ net.activeSet → φ_t n = 0)
    (hψ : ∀ n, n ∉ net.activeSet → ψ_t n = 0) :
    let x := WithLp.toLp 2 ψ_t
    ‖mobileDirectScalar net t k v_t w_t +
      ∑ n : Fin net.N, (ψ_t n + φ_t n) * mobileCascadeVec net t k v_t w_t n‖ ^ 2 =
      (star x.ofLp ⬝ᵥ (mobileActiveNumMatrix net t k v_t w_t *ᵥ x.ofLp)).re +
        2 * (⟪mobileActiveNumVec net t k v_t w_t φ_t, x⟫_ℂ).re +
        mobileActiveNumConst net t k v_t w_t φ_t := by
  intro x
  let u := mobileActiveSignalVec net t k v_t w_t
  let c := mobileActivePassiveConst net t k v_t w_t φ_t
  have hinner_ux : ⟪u, x⟫_ℂ = ∑ n : Fin net.N, ψ_t n * mobileCascadeVec net t k v_t w_t n := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [RCLike.inner_apply, u, mobileActiveSignalVec_apply]
    by_cases hn : n ∈ net.activeSet
    · simp only [hn, ↓reduceIte, RingHomCompTriple.comp_apply, RingHom.id_apply]; rfl
    · simp only [hn, ↓reduceIte, hψ n hn, map_zero, mul_zero, zero_mul]
  have hsum : mobileDirectScalar net t k v_t w_t +
      ∑ n : Fin net.N, (ψ_t n + φ_t n) * mobileCascadeVec net t k v_t w_t n = c + ⟪u, x⟫_ℂ := by
    have hsplit : ∑ n : Fin net.N, (ψ_t n + φ_t n) * mobileCascadeVec net t k v_t w_t n =
        (∑ n : Fin net.N, ψ_t n * mobileCascadeVec net t k v_t w_t n) +
        (∑ n ∉ net.activeSet, φ_t n * mobileCascadeVec net t k v_t w_t n) := by
      simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
      rw [← Finset.sum_add_sum_compl net.activeSet]
      rw [Finset.sum_eq_zero fun n hn ↦ by rw [hφ n hn, zero_mul], zero_add]
    change _ = (mobileDirectScalar net t k v_t w_t +
      ∑ n ∉ net.activeSet, φ_t n * mobileCascadeVec net t k v_t w_t n) + ⟪u, x⟫_ℂ
    rw [hsplit, hinner_ux]; ring
  have hquad : ‖c + ⟪u, x⟫_ℂ‖ ^ 2 = ‖⟪u, x⟫_ℂ‖ ^ 2 + 2 * (⟪c • u, x⟫_ℂ).re + ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, inner_smul_left]
    have hre : (c * (starRingEnd ℂ) ⟪u, x⟫_ℂ).re = ((starRingEnd ℂ) c * ⟪u, x⟫_ℂ).re := by
      rw [← Complex.conj_re]; simp
    rw [hre]; ring
  rw [hsum, hquad, mobileActiveNumMatrix, quadForm_col_mul_conjTranspose, mobileActiveNumVec,
    mobileActiveNumConst]

/-- Quadratic identity for `mobileNoiseVar` in active RIS coefficients `ψ`:
`mobileNoiseVar net ⟨b, v, w, ψ + φ⟩ t k = (ψᴴ D̃_k ψ).re + σ_u^2`. -/
theorem mobileNoiseVar_eq_activeQuad (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ : Fin net.T → Fin net.N → ℂ) (hφ : ∀ t n, n ∈ net.activeSet → φ t n = 0)
    (t : Fin net.T) (k : Fin net.K) :
    let x := WithLp.toLp 2 (ψ t)
    mobileNoiseVar net ⟨b, v, w, fun s n ↦ ψ s n + φ s n⟩ t k =
      (star x.ofLp ⬝ᵥ (mobileActiveNoiseMatrix net k *ᵥ x.ofLp)).re + net.sigmaU2 := by
  intro x
  rw [mobileNoiseVar_def, mobileActiveNoiseMatrix, quadForm_diagonal_ofReal]
  congr 1
  have hite : ∀ n : Fin net.N, (if n ∈ net.activeSet then
      net.sigmaR2 * ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
      else 0) * ‖x n‖ ^ 2 =
      if n ∈ net.activeSet then net.sigmaR2 * (‖ψ t n + φ t n‖ ^ 2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2) else 0 :=
    fun n ↦ by
      split_ifs with hn
      · rw [hφ t n hn, add_zero]; change _ * ‖ψ t n‖ ^ 2 = _; ring
      · rw [zero_mul]
  rw [Finset.sum_congr rfl fun n _ ↦ hite n, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum]

/-- Quadratic identity for `mobileSlotRisPower` in active RIS coefficients `ψ`:
`mobileSlotRisPower net ⟨b, v, w, ψ + φ⟩ t = (ψᴴ Ξ[t] ψ).re`. -/
theorem mobileSlotRisPower_eq_activeQuad (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ : Fin net.T → Fin net.N → ℂ) (hZeta : 0 ≤ net.zeta0)
    (hφ : ∀ t n, n ∈ net.activeSet → φ t n = 0) (t : Fin net.T) :
    let x := WithLp.toLp 2 (ψ t)
    mobileSlotRisPower net ⟨b, v, w, fun s n ↦ ψ s n + φ s n⟩ t =
      (star x.ofLp ⬝ᵥ (mobileActivePowerMatrix net t (v t) (w t) *ᵥ x.ofLp)).re := by
  intro x
  rw [mobileSlotRisPower_def, mobileActivePowerMatrix, quadForm_diagonal_ofReal]
  have hite : ∀ n : Fin net.N, (if n ∈ net.activeSet then
      net.sigmaR2 + net.zeta0 * ‖v t - net.risLoc‖ ^ (-net.eps1) *
        (∑ j, ‖net.G1 t n j‖ ^ 2) * ‖w t‖ ^ 2 else 0) * ‖x n‖ ^ 2 =
      if n ∈ net.activeSet then ‖ψ t n + φ t n‖ ^ 2 * (net.sigmaR2 +
        (∑ j, ‖uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t) n j‖ ^ 2) *
          ‖w t‖ ^ 2) else 0 := fun n ↦ by
    split_ifs with hn
    · have hrow : ∑ j, ‖uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t) n j‖ ^ 2 =
          net.zeta0 * ‖v t - net.risLoc‖ ^ (-net.eps1) * ∑ j, ‖net.G1 t n j‖ ^ 2 := by
        have hj : ∀ j, ‖uavRisChannel net.zeta0 net.eps1 (v t) net.risLoc (net.G1 t) n j‖ ^ 2 =
            (net.zeta0 * ‖v t - net.risLoc‖ ^ (-net.eps1)) * ‖net.G1 t n j‖ ^ 2 := fun j ↦ by
          rw [uavRisChannel_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hZeta _)
              (Real.rpow_nonneg (norm_nonneg _) _)), mul_pow, mul_pow,
            ← Real.rpow_natCast (net.zeta0 ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hZeta,
            ← Real.rpow_natCast (‖v t - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        simp_rw [hj, ← Finset.mul_sum]
      rw [hφ t n hn, add_zero, hrow]; change _ * ‖ψ t n‖ ^ 2 = _; ring
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun n _ ↦ hite n, Finset.sum_ite_mem, Finset.univ_inter]

/-- First-order quadratic lower bound on the SINR numerator plus noise variance in
`\label{problem_psi_1}`, anchored at `ψ₀[t]`. -/
noncomputable def mobileActiveNumLowerBound (net : MobileNetwork) (t : Fin net.T) (k : Fin net.K)
    (v_t : EuclideanSpace ℝ (Fin 3)) (w_t : EuclideanSpace ℂ (Fin net.Nt))
    (φ_t ψ₀_t ψ_t : Fin net.N → ℂ) : ℝ :=
  2 * (⟪mobileActiveNumVec net t k v_t w_t φ_t, WithLp.toLp 2 ψ_t⟫_ℂ).re -
    FQua (Matrix.toEuclideanLin (CFC.sqrt (mobileActiveTotalMatrix net t k v_t w_t))
        (WithLp.toLp 2 ψ_t)) 0
      (Matrix.toEuclideanLin (CFC.sqrt (mobileActiveTotalMatrix net t k v_t w_t))
        (WithLp.toLp 2 ψ₀_t)) +
    (mobileActiveNumConst net t k v_t w_t φ_t + net.sigmaU2)

/-- Feasibility predicate for the convex active-RIS SCA subproblem
anchored at `(ψ₀, ϑ₀)` with fixed `(b, v, w, φ)`. -/
def IsMobileActiveRisApproxFeasible (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ) (τ : ℝ)
    (ψ : Fin net.T → Fin net.N → ℂ) (ϑ : Fin net.T → Fin net.K → ℝ) : Prop :=
  (∀ t n, n ∉ net.activeSet → ψ t n = 0) ∧
    (∀ t n, n ∈ net.activeSet → ‖ψ t n‖ ≤ net.aMax) ∧ (∀ t k, 0 < ϑ t k + net.sigmaU2) ∧
    (∀ t k, 0 < mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t)) ∧
    (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, b t k *
      (Real.log (mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t)) -
        Optimization.logLinearMajorant (ϑ t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))) ∧
    (∀ t k, (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ
      (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ t)).ofLp)).re ≤ ϑ t k) ∧
    (∀ t, (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ (mobileActivePowerMatrix net t (v t) (w t) *ᵥ
      (WithLp.toLp 2 (ψ t)).ofLp)).re ≤ net.pMaxRis)

/-- Definitional equality for `IsMobileActiveRisApproxFeasible`. -/
theorem isMobileActiveRisApproxFeasible_def (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ) (τ : ℝ)
    (ψ : Fin net.T → Fin net.N → ℂ) (ϑ : Fin net.T → Fin net.K → ℝ) :
    IsMobileActiveRisApproxFeasible net b v w φ ψ₀ ϑ₀ τ ψ ϑ =
      ((∀ t n, n ∉ net.activeSet → ψ t n = 0) ∧
        (∀ t n, n ∈ net.activeSet → ‖ψ t n‖ ≤ net.aMax) ∧ (∀ t k, 0 < ϑ t k + net.sigmaU2) ∧
        (∀ t k, 0 < mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t)) ∧
        (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, b t k *
          (Real.log (mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t)) -
            Optimization.logLinearMajorant (ϑ t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))) ∧
        (∀ t k, (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ
          (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ t)).ofLp)).re ≤ ϑ t k) ∧
        (∀ t, (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ (mobileActivePowerMatrix net t (v t) (w t) *ᵥ
          (WithLp.toLp 2 (ψ t)).ofLp)).re ≤ net.pMaxRis)) := rfl

/-- Unfolding characterization for `IsMobileActiveRisApproxFeasible`. -/
@[simp, grind =]
theorem isMobileActiveRisApproxFeasible_iff (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ) (τ : ℝ)
    (ψ : Fin net.T → Fin net.N → ℂ) (ϑ : Fin net.T → Fin net.K → ℝ) :
    IsMobileActiveRisApproxFeasible net b v w φ ψ₀ ϑ₀ τ ψ ϑ ↔
      (∀ t n, n ∉ net.activeSet → ψ t n = 0) ∧
        (∀ t n, n ∈ net.activeSet → ‖ψ t n‖ ≤ net.aMax) ∧ (∀ t k, 0 < ϑ t k + net.sigmaU2) ∧
        (∀ t k, 0 < mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t)) ∧
        (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, b t k *
          (Real.log (mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t)) -
            Optimization.logLinearMajorant (ϑ t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))) ∧
        (∀ t k, (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ
          (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ t)).ofLp)).re ≤ ϑ t k) ∧
        (∀ t, (star (WithLp.toLp 2 (ψ t)).ofLp ⬝ᵥ (mobileActivePowerMatrix net t (v t) (w t) *ᵥ
          (WithLp.toLp 2 (ψ t)).ofLp)).re ≤ net.pMaxRis) := Iff.rfl

private lemma activeSet_noise_sum_eq (net : MobileNetwork) (φ_t ψ_t : Fin net.N → ℂ)
    (k : Fin net.K) (hφ : ∀ n ∈ net.activeSet, φ_t n = 0) :
    (∑ n ∈ net.activeSet, ‖ψ_t n + φ_t n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2) =
    ∑ n ∈ net.activeSet, ‖ψ_t n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 :=
  Finset.sum_congr rfl fun n hn ↦ by rw [hφ n hn, add_zero]

/-- Soundness of the active-RIS SCA subproblem `IsMobileActiveRisApproxFeasible`: every
feasible `(ψ, ϑ)` combined with `φ` via `α_n[t] = φ_n[t] + ψ_n[t]`
satisfies RIS amplitude and power budgets and achieves `τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k`. -/
theorem mobileActiveRisApprox_sound (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ) (τ : ℝ)
    (ψ : Fin net.T → Fin net.N → ℂ) (ϑ : Fin net.T → Fin net.K → ℝ)
    (hZeta : 0 ≤ net.zeta0) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (hb : ∀ t k, 0 ≤ b t k) (hφSupp : ∀ t n, n ∈ net.activeSet → φ t n = 0)
    (hφNorm : ∀ t n, n ∉ net.activeSet → ‖φ t n‖ ≤ 1)
    (hϑ₀ : ∀ t k, (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
      (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ₀ t)).ofLp)).re ≤ ϑ₀ t k)
    (hFeas : IsMobileActiveRisApproxFeasible net b v w φ ψ₀ ϑ₀ τ ψ ϑ) :
    let α : Fin net.T → Fin net.N → ℂ := fun t n ↦ φ t n + ψ t n
    (∀ t n, n ∉ net.activeSet → ‖α t n‖ ≤ 1) ∧
      (∀ t n, n ∈ net.activeSet → ‖α t n‖ ≤ net.aMax) ∧
      (∀ t, mobileSlotRisPower net ⟨b, v, w, α⟩ t ≤ net.pMaxRis) ∧
      (∀ k, τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k) := by
  intro α
  rw [isMobileActiveRisApproxFeasible_iff] at hFeas
  rcases hFeas with ⟨hψSupp, hψAct, hϑPos, hNumPos, hRate, hDenUb, hPower⟩
  have hαEq : (fun t n ↦ φ t n + ψ t n) = (fun t n ↦ ψ t n + φ t n) := by
    ext t n; exact add_comm _ _
  refine ⟨fun t n hn ↦ ?_, fun t n hn ↦ ?_, fun t ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [α]; rw [hψSupp t n hn, add_zero]; exact hφNorm t n hn
  · dsimp only [α]; rw [hφSupp t n hn, zero_add]; exact hψAct t n hn
  · dsimp only [α]; rw [hαEq, mobileSlotRisPower_eq_activeQuad net b v w φ ψ hZeta hφSupp t]
    exact hPower t
  · refine (hRate k).trans ?_
    rw [mobileAvgRate_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (hb t k)
    let x := WithLp.toLp 2 (ψ t); let x₀ := WithLp.toLp 2 (ψ₀ t)
    let N := ‖mobileDirectScalar net t k (v t) (w t) +
      ∑ n : Fin net.N, (ψ t n + φ t n) * mobileCascadeVec net t k (v t) (w t) n‖ ^ 2
    let D := net.sigmaR2 * ∑ n ∈ net.activeSet, ‖ψ t n‖ ^ 2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 + net.sigmaU2
    have hDPos : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg hR
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))) hU
    have hNQuad := mobileActiveSignal_norm_sq_eq_quad net t k (v t) (w t) (φ t) (ψ t)
      (hφSupp t) (hψSupp t)
    have hDQuad : D = (star x.ofLp ⬝ᵥ (mobileActiveNoiseMatrix net k *ᵥ x.ofLp)).re +
        net.sigmaU2 := by
      have hnv := mobileNoiseVar_eq_activeQuad net b v w φ ψ hφSupp t k
      rw [mobileNoiseVar_def, activeSet_noise_sum_eq net (φ t) (ψ t) k (hφSupp t)] at hnv
      linarith
    have hDLe : D ≤ ϑ t k + net.sigmaU2 := by linarith [hDenUb t k]
    have hD₀Pos : 0 < ϑ₀ t k + net.sigmaU2 := by
      have h0 := (posSemidef_mobileActiveNoiseMatrix net k hR).re_dotProduct_nonneg x₀.ofLp
      change 0 ≤ (star x₀.ofLp ⬝ᵥ (mobileActiveNoiseMatrix net k *ᵥ x₀.ofLp)).re at h0
      linarith [hϑ₀ t k]
    have hFQua := lemma_approx_norm_square
      (Matrix.toEuclideanLin (CFC.sqrt (mobileActiveTotalMatrix net t k (v t) (w t))) x) 0
      (Matrix.toEuclideanLin (CFC.sqrt (mobileActiveTotalMatrix net t k (v t) (w t))) x₀)
    rw [fQua_apply, sub_zero,
      norm_sqrt_psd_sq (posSemidef_mobileActiveTotalMatrix net t k (v t) (w t) hR) x] at hFQua
    have hTotQuad : (star x.ofLp ⬝ᵥ (mobileActiveTotalMatrix net t k (v t) (w t) *ᵥ x.ofLp)).re =
        (star x.ofLp ⬝ᵥ (mobileActiveNumMatrix net t k (v t) (w t) *ᵥ x.ofLp)).re +
          (star x.ofLp ⬝ᵥ (mobileActiveNoiseMatrix net k *ᵥ x.ofLp)).re := by
      rw [mobileActiveTotalMatrix, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hNumGe : mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ t) ≤ N + D := by
      rw [mobileActiveNumLowerBound]; linarith [hNQuad, hDQuad, hFQua, hTotQuad]
    have hLogNum := Real.log_le_log (hNumPos t k) hNumGe
    have hLogDen := (Real.log_le_log hDPos hDLe).trans
      (Optimization.log_le_logLinearMajorant (hϑPos t k) hD₀Pos)
    have hRateEq : mobileSlotRate net ⟨b, v, w, α⟩ t k = Real.log (N + D) - Real.log D := by
      rw [mobileSlotRate_def]; dsimp only [α]
      rw [hαEq, mobileSlotSinr_eq_decoupled net b v w φ ψ hφSupp t k]
      change Real.log (1 + N / D) = Real.log (N + D) - Real.log D
      have h1 : 1 + N / D = (N + D) / D := by rw [one_add_div hDPos.ne', add_comm D N]
      have hN0 : 0 ≤ N := sq_nonneg _
      rw [h1, Real.log_div (by linarith) hDPos.ne']
    dsimp only [N, D] at hLogNum hLogDen hRateEq; linarith

/-- Anchor tightness of `IsMobileActiveRisApproxFeasible` at `(ψ₀, ϑ₀)`. -/
theorem mobileActiveRisApprox_tight (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (τ : ℝ)
    (hZeta : 0 ≤ net.zeta0) (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2)
    (hφSupp : ∀ t n, n ∈ net.activeSet → φ t n = 0)
    (hψ₀Supp : ∀ t n, n ∉ net.activeSet → ψ₀ t n = 0)
    (hψ₀Act : ∀ t n, n ∈ net.activeSet → ‖ψ₀ t n‖ ≤ net.aMax)
    (hRis : ∀ t, mobileSlotRisPower net ⟨b, v, w, fun s n ↦ φ s n + ψ₀ s n⟩ t ≤ net.pMaxRis)
    (hRate : ∀ k, τ ≤ mobileAvgRate net ⟨b, v, w, fun s n ↦ φ s n + ψ₀ s n⟩ k) :
    let ϑ₀ : Fin net.T → Fin net.K → ℝ := fun t k ↦
      (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
        (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ₀ t)).ofLp)).re
    IsMobileActiveRisApproxFeasible net b v w φ ψ₀ ϑ₀ τ ψ₀ ϑ₀ := by
  intro ϑ₀
  have hαEq : (fun s n ↦ φ s n + ψ₀ s n) = (fun s n ↦ ψ₀ s n + φ s n) := by
    ext s n; exact add_comm _ _
  have hDEq : ∀ t k, ϑ₀ t k + net.sigmaU2 =
      mobileNoiseVar net ⟨b, v, w, fun s n ↦ φ s n + ψ₀ s n⟩ t k := fun t k ↦ by
    rw [hαEq, mobileNoiseVar_eq_activeQuad net b v w φ ψ₀ hφSupp t k]
  have hDPos : ∀ t k, 0 < ϑ₀ t k + net.sigmaU2 := fun t k ↦ by
    rw [hDEq t k]; exact mobileNoiseVar_pos net ⟨b, v, w, _⟩ hU hR t k
  have hNumEq : ∀ t k, mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (ψ₀ t) =
      ‖mobileDirectScalar net t k (v t) (w t) +
        ∑ n : Fin net.N, (ψ₀ t n + φ t n) * mobileCascadeVec net t k (v t) (w t) n‖ ^ 2 +
      (ϑ₀ t k + net.sigmaU2) := fun t k ↦ by
    let x₀ := WithLp.toLp 2 (ψ₀ t)
    rw [mobileActiveNumLowerBound, FQua_self, fQua_apply, sub_zero,
      norm_sqrt_psd_sq (posSemidef_mobileActiveTotalMatrix net t k (v t) (w t) hR) x₀]
    have hTot : (star x₀.ofLp ⬝ᵥ (mobileActiveTotalMatrix net t k (v t) (w t) *ᵥ x₀.ofLp)).re =
        (star x₀.ofLp ⬝ᵥ (mobileActiveNumMatrix net t k (v t) (w t) *ᵥ x₀.ofLp)).re +
          (star x₀.ofLp ⬝ᵥ (mobileActiveNoiseMatrix net k *ᵥ x₀.ofLp)).re := by
      rw [mobileActiveTotalMatrix, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hNQ := mobileActiveSignal_norm_sq_eq_quad net t k (v t) (w t) (φ t) (ψ₀ t)
      (hφSupp t) (hψ₀Supp t)
    dsimp only [ϑ₀, x₀] at hTot hNQ ⊢; linarith
  rw [isMobileActiveRisApproxFeasible_iff]
  refine ⟨hψ₀Supp, hψ₀Act, hDPos, fun t k ↦ ?_, fun k ↦ ?_, fun _ _ ↦ le_rfl, fun t ↦ ?_⟩
  · rw [hNumEq t k]; linarith [hDPos t k, sq_nonneg ‖mobileDirectScalar net t k (v t) (w t) +
      ∑ n : Fin net.N, (ψ₀ t n + φ t n) * mobileCascadeVec net t k (v t) (w t) n‖]
  · refine (hRate k).trans_eq ?_
    rw [mobileAvgRate_def]
    refine congrArg ((net.T : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ congrArg (b t k * ·) ?_)
    rw [hNumEq t k, Optimization.logLinearMajorant_self (hDPos t k).ne', mobileSlotRate_def,
      hαEq, mobileSlotSinr_eq_decoupled net b v w φ ψ₀ hφSupp t k]
    have hDEq' : net.sigmaR2 * ∑ n ∈ net.activeSet, ‖ψ₀ t n‖ ^ 2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2 + net.sigmaU2 =
        ϑ₀ t k + net.sigmaU2 := by
      have h1 := hDEq t k
      rw [mobileNoiseVar_def, hαEq, activeSet_noise_sum_eq net (φ t) (ψ₀ t) k (hφSupp t)] at h1
      exact h1.symm
    rw [hDEq']
    set N := ‖mobileDirectScalar net t k (v t) (w t) +
      ∑ n : Fin net.N, (ψ₀ t n + φ t n) * mobileCascadeVec net t k (v t) (w t) n‖ ^ 2
    have hdiv : 1 + N / (ϑ₀ t k + net.sigmaU2) =
        (N + (ϑ₀ t k + net.sigmaU2)) / (ϑ₀ t k + net.sigmaU2) := by
      rw [one_add_div (hDPos t k).ne', add_comm (ϑ₀ t k + net.sigmaU2) N]
    have hN0 : 0 ≤ N := sq_nonneg _
    have hnumPos : 0 < N + (ϑ₀ t k + net.sigmaU2) := by linarith [hDPos t k]
    rw [hdiv, Real.log_div hnumPos.ne' (hDPos t k).ne']
  · have h1 := hRis t
    rw [hαEq, mobileSlotRisPower_eq_activeQuad net b v w φ ψ₀ hZeta hφSupp t] at h1; exact h1

private lemma convex_le_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) : Convex ℝ {x : E | f x ≤ c} := by
  simpa using hf.convex_le c

private lemma convexOn_re_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℂ (Fin n) ↦ (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp_rw [← norm_sqrt_psd_sq hM]
  have hlin : Matrix.toEuclideanLin (CFC.sqrt M) (a • x + b • y) =
      a • Matrix.toEuclideanLin (CFC.sqrt M) x + b • Matrix.toEuclideanLin (CFC.sqrt M) y := by
    change Matrix.toEuclideanLin (CFC.sqrt M) ((a : ℂ) • x + (b : ℂ) • y) =
      (a : ℂ) • Matrix.toEuclideanLin (CFC.sqrt M) x +
      (b : ℂ) • Matrix.toEuclideanLin (CFC.sqrt M) y
    rw [map_add, map_smul, map_smul]
  rw [hlin]
  set u := Matrix.toEuclideanLin (CFC.sqrt M) x; set v := Matrix.toEuclideanLin (CFC.sqrt M) y
  have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_smul_of_nonneg ha u).le (norm_smul_of_nonneg hb v).le)
  have hconv : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    simpa [smul_eq_mul] using (convexOn_pow 2).2 (norm_nonneg u) (norm_nonneg v) ha hb hab
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hconv

private lemma convex_affine_Ioi {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | 0 < L x + c} := by
  have h : {x : E | 0 < L x + c} = L ⁻¹' Set.Ioi (-c) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  exact h ▸ (convex_Ioi (-c)).linear_preimage L

private lemma concaveOn_log_affine_sub_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (L₁ L₂ : E →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ)
    (hPos : ∀ x ∈ S, 0 < L₁ x + c₁) :
    ConcaveOn ℝ S (fun x ↦ Real.log (L₁ x + c₁) - (L₂ x + c₂)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (hPos x hx) (hPos y hy) ha hb hab
  simp only [smul_eq_mul] at hconc
  have h1 : a * (L₁ x + c₁) + b * (L₁ y + c₁) = L₁ (a • x + b • y) + c₁ := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linear_combination c₁ * hab
  have h2 : a * (L₂ x + c₂) + b * (L₂ y + c₂) = L₂ (a • x + b • y) + c₂ := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linear_combination c₂ * hab
  rw [h1] at hconc; linarith

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hS
  | insert i s hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Convexity of the active-RIS SCA subproblem feasible set in `(ψ, ϑ)` for fixed
`(b, v, w, φ, ψ₀, ϑ₀, τ)`. -/
theorem convex_mobileActiveRisApproxFeasible (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ) (τ : ℝ)
    (hZeta : 0 ≤ net.zeta0) (hR : 0 ≤ net.sigmaR2) (hb : ∀ t k, 0 ≤ b t k)
    (hϑ₀ : ∀ t k, 0 < ϑ₀ t k + net.sigmaU2) :
    Convex ℝ { r : (Fin net.T → Fin net.N → ℂ) × (Fin net.T → Fin net.K → ℝ) |
      IsMobileActiveRisApproxFeasible net b v w φ ψ₀ ϑ₀ τ r.1 r.2 } := by
  let R := (Fin net.T → Fin net.N → ℂ) × (Fin net.T → Fin net.K → ℝ)
  have hInnerSmul : ∀ (c : ℝ) (u x : EuclideanSpace ℂ (Fin net.N)),
      (⟪u, c • x⟫_ℂ).re = c * (⟪u, x⟫_ℂ).re := fun c u x ↦ by
    change (⟪u, (c : ℂ) • x⟫_ℂ).re = _; rw [inner_smul_right, Complex.re_ofReal_mul]
  have hSndSmul : ∀ (c : ℝ) (r : R) (t : Fin net.T) (k : Fin net.K),
      (c • r).2 t k = c * r.2 t k := fun _ _ _ _ ↦ rfl
  let toLpL : Fin net.T → R →ₗ[ℝ] EuclideanSpace ℂ (Fin net.N) := fun t ↦
    { toFun := fun r ↦ WithLp.toLp 2 (r.1 t), map_add' := fun _ _ ↦ by ext i; rfl,
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let sqrtL : Fin net.T → Fin net.K → R →ₗ[ℝ] EuclideanSpace ℂ (Fin net.N) := fun t k ↦
    ((Matrix.toEuclideanLin
      (CFC.sqrt (mobileActiveTotalMatrix net t k (v t) (w t)))).restrictScalars ℝ).comp
      (toLpL t)
  let numLin : Fin net.T → Fin net.K → R →ₗ[ℝ] ℝ := fun t k ↦
    { toFun := fun r ↦ 2 * (⟪mobileActiveNumVec net t k (v t) (w t) (φ t), toLpL t r⟫_ℂ).re +
        2 * (⟪sqrtL t k (ψ₀, ϑ₀), sqrtL t k r⟫_ℂ).re
      map_add' := fun r₁ r₂ ↦ by
        rw [map_add, map_add, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
        ring
      map_smul' := fun c r ↦ by rw [map_smul, map_smul, hInnerSmul, hInnerSmul]; dsimp; ring }
  let numConst : Fin net.T → Fin net.K → ℝ := fun t k ↦
    mobileActiveNumConst net t k (v t) (w t) (φ t) + net.sigmaU2 - ‖sqrtL t k (ψ₀, ϑ₀)‖ ^ 2
  have hNumId : ∀ t k (r : R), mobileActiveNumLowerBound net t k (v t) (w t) (φ t) (ψ₀ t) (r.1 t) =
      numLin t k r + numConst t k := fun t k r ↦ by
    change 2 * (⟪mobileActiveNumVec net t k (v t) (w t) (φ t), toLpL t r⟫_ℂ).re -
      Optimization.negNormSqMajorant (sqrtL t k r) (sqrtL t k (ψ₀, ϑ₀)) 0 +
        (mobileActiveNumConst net t k (v t) (w t) (φ t) + net.sigmaU2) = _
    have hself : (⟪sqrtL t k (ψ₀, ϑ₀), sqrtL t k (ψ₀, ϑ₀)⟫_ℂ).re =
        ‖sqrtL t k (ψ₀, ϑ₀)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]; simp; ring
    have hsub : sqrtL t k r - sqrtL t k (ψ₀, ϑ₀) = sqrtL t k r + (-sqrtL t k (ψ₀, ϑ₀)) :=
      sub_eq_add_neg _ _
    rw [Optimization.negNormSqMajorant_apply, zero_sub, hsub, inner_add_right]
    change 2 * (⟪mobileActiveNumVec net t k (v t) (w t) (φ t), toLpL t r⟫_ℂ).re -
      (2 * ((⟪-sqrtL t k (ψ₀, ϑ₀), sqrtL t k r⟫_ℂ).re +
        (⟪-sqrtL t k (ψ₀, ϑ₀), -sqrtL t k (ψ₀, ϑ₀)⟫_ℂ).re) - ‖sqrtL t k (ψ₀, ϑ₀) - 0‖ ^ 2) +
      (mobileActiveNumConst net t k (v t) (w t) (φ t) + net.sigmaU2) = _
    simp_rw [inner_neg_left, inner_neg_right, Complex.neg_re, neg_neg, hself, sub_zero]
    dsimp [numLin, numConst]; ring
  have hS1 : Convex ℝ {r : R | ∀ t n, n ∉ net.activeSet → r.1 t n = 0} := by
    intro r₁ hr₁ r₂ hr₂ a b' _ _ _ t n hn; simp only [Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
    change (a : ℂ) * r₁.1 t n + (b' : ℂ) * r₂.1 t n = 0
    rw [hr₁ t n hn, hr₂ t n hn, mul_zero, mul_zero, add_zero]
  have hS2 : Convex ℝ {r : R | ∀ t n, n ∈ net.activeSet → ‖r.1 t n‖ ≤ net.aMax} := by
    intro r₁ hr₁ r₂ hr₂ a b' ha hb' hab t n hn; simp only [Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
    change ‖(a : ℂ) * r₁.1 t n + (b' : ℂ) * r₂.1 t n‖ ≤ net.aMax
    calc ‖(a : ℂ) * r₁.1 t n + (b' : ℂ) * r₂.1 t n‖
        ≤ ‖(a : ℂ) * r₁.1 t n‖ + ‖(b' : ℂ) * r₂.1 t n‖ := norm_add_le _ _
      _ = a * ‖r₁.1 t n‖ + b' * ‖r₂.1 t n‖ := by
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb']
      _ ≤ a * net.aMax + b' * net.aMax := add_le_add
          (mul_le_mul_of_nonneg_left (hr₁ t n hn) ha) (mul_le_mul_of_nonneg_left (hr₂ t n hn) hb')
      _ = net.aMax := by rw [← add_mul, hab, one_mul]
  let coordL : Fin net.T → Fin net.K → R →ₗ[ℝ] ℝ := fun t k ↦
    { toFun := fun r ↦ r.2 t k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS3 : Convex ℝ {r : R | ∀ t k, 0 < r.2 t k + net.sigmaU2} := by
    rw [Set.ofPred_forall]; refine convex_iInter fun t ↦ ?_
    rw [Set.ofPred_forall]; exact convex_iInter fun k ↦ convex_affine_Ioi (coordL t k) net.sigmaU2
  let S4 : Set R := {r : R | ∀ t k, 0 < numLin t k r + numConst t k}
  have hS4 : Convex ℝ S4 := by
    dsimp [S4]; rw [Set.ofPred_forall]; refine convex_iInter fun t ↦ ?_
    rw [Set.ofPred_forall]
    exact convex_iInter fun k ↦ convex_affine_Ioi (numLin t k) (numConst t k)
  let S5Set : Set R := {r : R | ∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T, b t k *
    (Real.log (numLin t k r + numConst t k) -
      Optimization.logLinearMajorant (r.2 t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))}
  have hS5 : Convex ℝ (S4 ∩ S5Set) := by
    have hInter : S4 ∩ S5Set = S4 ∩ ⋂ k : Fin net.K, {r ∈ S4 | τ ≤ (net.T : ℝ)⁻¹ *
        ∑ t : Fin net.T, b t k * (Real.log (numLin t k r + numConst t k) -
          Optimization.logLinearMajorant (r.2 t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))} := by
      ext r; simp only [S5Set, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ ⟨h1, h2 k⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ (h2 k).2⟩⟩
    rw [hInter]; refine hS4.inter (convex_iInter fun k ↦ ?_)
    have hSumEq : (fun r : R ↦ ∑ t : Fin net.T, b t k * (Real.log (numLin t k r + numConst t k) -
        Optimization.logLinearMajorant (r.2 t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))) =
        fun r : R ↦ ∑ t : Fin net.T, b t k * (Real.log (numLin t k r + numConst t k) -
          ((ϑ₀ t k + net.sigmaU2)⁻¹ * r.2 t k + (Real.log (ϑ₀ t k + net.sigmaU2) +
            (net.sigmaU2 - (ϑ₀ t k + net.sigmaU2)) * (ϑ₀ t k + net.sigmaU2)⁻¹))) := by
      ext r; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Optimization.logLinearMajorant_apply]; field_simp [(hϑ₀ t k).ne']; ring
    have hConcSum : ConcaveOn ℝ S4 (fun r : R ↦ ∑ t : Fin net.T, b t k *
        (Real.log (numLin t k r + numConst t k) -
          Optimization.logLinearMajorant (r.2 t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2))) := by
      rw [hSumEq]; refine concaveOn_finset_sum hS4 Finset.univ _ fun t _ ↦ ?_
      let u₀ := ϑ₀ t k + net.sigmaU2
      let ϑL : R →ₗ[ℝ] ℝ :=
        { toFun := fun r ↦ u₀⁻¹ * r.2 t k, map_add' := fun _ _ ↦ mul_add _ _ _,
          map_smul' := fun c r ↦ by rw [hSndSmul]; exact (mul_left_comm _ _ _).symm }
      exact (concaveOn_log_affine_sub_affine hS4 (numLin t k) ϑL (numConst t k)
        (Real.log u₀ + (net.sigmaU2 - u₀) * u₀⁻¹) (fun r hr ↦ hr t k)).smul (hb t k)
    simpa [smul_eq_mul] using (hConcSum.smul (inv_nonneg.mpr (Nat.cast_nonneg net.T))).convex_ge τ
  let S6Set : Set R := {r : R | ∀ t k, (star (toLpL t r).ofLp ⬝ᵥ
    (mobileActiveNoiseMatrix net k *ᵥ (toLpL t r).ofLp)).re ≤ r.2 t k}
  have hS6 : Convex ℝ S6Set := by
    dsimp [S6Set]; rw [Set.ofPred_forall]; refine convex_iInter fun t ↦ ?_
    rw [Set.ofPred_forall]; refine convex_iInter fun k ↦ ?_
    have hQuad := (convexOn_re_quadForm
      (posSemidef_mobileActiveNoiseMatrix net k hR)).comp_linearMap (toLpL t)
    let negCoord : R →ₗ[ℝ] ℝ :=
      { toFun := fun r ↦ -(r.2 t k), map_add' := fun _ _ ↦ neg_add _ _,
        map_smul' := fun c r ↦ by rw [hSndSmul]; exact (mul_neg _ _).symm }
    have hEq : {r : R | (star (toLpL t r).ofLp ⬝ᵥ
        (mobileActiveNoiseMatrix net k *ᵥ (toLpL t r).ofLp)).re ≤ r.2 t k} =
        {r : R | ((fun x : R ↦ (star (toLpL t x).ofLp ⬝ᵥ
          (mobileActiveNoiseMatrix net k *ᵥ (toLpL t x).ofLp)).re) + id ∘ ⇑negCoord) r ≤ 0} := by
      ext r; simp only [Set.mem_ofPred_eq, Pi.add_apply, Function.comp_apply, id_eq, negCoord,
        LinearMap.coe_mk, AddHom.coe_mk]; constructor <;> intro h <;> linarith
    exact hEq ▸ convex_le_of_convexOn_univ
      (hQuad.add ((convexOn_id convex_univ).comp_linearMap negCoord)) 0
  let S7Set : Set R := {r : R | ∀ t, (star (toLpL t r).ofLp ⬝ᵥ
    (mobileActivePowerMatrix net t (v t) (w t) *ᵥ (toLpL t r).ofLp)).re ≤ net.pMaxRis}
  have hS7 : Convex ℝ S7Set := by
    dsimp [S7Set]; rw [Set.ofPred_forall]; refine convex_iInter fun t ↦ ?_
    exact convex_le_of_convexOn_univ ((convexOn_re_quadForm
      (posSemidef_mobileActivePowerMatrix net t (v t) (w t) hZeta hR)).comp_linearMap (toLpL t))
      net.pMaxRis
  have hEq : {r : R | IsMobileActiveRisApproxFeasible net b v w φ ψ₀ ϑ₀ τ r.1 r.2} =
      {r : R | ∀ t n, n ∉ net.activeSet → r.1 t n = 0} ∩
      ({r : R | ∀ t n, n ∈ net.activeSet → ‖r.1 t n‖ ≤ net.aMax} ∩
      ({r : R | ∀ t k, 0 < r.2 t k + net.sigmaU2} ∩
      ((S4 ∩ S5Set) ∩ (S6Set ∩ S7Set)))) := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isMobileActiveRisApproxFeasible_iff,
      S4, S5Set, S6Set, S7Set]; simp_rw [hNumId, toLpL, LinearMap.coe_mk, AddHom.coe_mk]; tauto
  rw [hEq]; exact hS1.inter (hS2.inter (hS3.inter (hS5.inter (hS6.inter hS7))))

/-- Counterexample showing that on a well-posed feasible `K = 2, T = 2` TDMA network with `0 < τ`,
the repaired TDMA-averaged constraint `IsMobileActiveRisApproxFeasible` holds while the literal
unweighted per-slot rate inequality `\eqref{cons_min_rate_2b}` (`main.tex:822, 826`) fails at the
unscheduled slot `(t = 1, k = 0)`. -/
theorem mobileActiveRis_perSlotRate_counterexample :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T)
      (φ ψ₀ : Fin net.T → Fin net.N → ℂ) (ϑ₀ : Fin net.T → Fin net.K → ℝ) (τ : ℝ),
      IsMobileWellPosed net ∧ IsMobileFeasible net dec ∧ 0 < τ ∧
      IsMobileActiveRisApproxFeasible net dec.sched dec.uavTraj dec.beamformer
        φ ψ₀ ϑ₀ τ ψ₀ ϑ₀ ∧
      ¬ (∀ (k : Fin net.K) (t : Fin net.T),
        τ + Optimization.logLinearMajorant (ϑ₀ t k + net.sigmaU2) (ϑ₀ t k + net.sigmaU2) ≤
          Real.log (mobileActiveNumLowerBound net t k (dec.uavTraj t) (dec.beamformer t)
            (φ t) (ψ₀ t) (ψ₀ t))) := by
  let net : MobileNetwork :=
    { K := 2, N := 1, Nt := 1, T := 2, activeSet := {0}, risLoc := !₂[0, 0, 2],
      ueLoc := fun _ ↦ !₂[0, 0, 0],
      g0 := fun t k ↦ if t.val = k.val then EuclideanSpace.single 0 1 else 0,
      G1 := fun _ ↦ 1, g2 := fun _ ↦ EuclideanSpace.single 0 1,
      zeta0 := 1, eps0 := 2, eps1 := 2, eps2 := 2,
      pMaxUav := 1, pMaxRis := 4, aMax := 2, sigmaU2 := 1, sigmaR2 := 0, dMax := 1 }
  let dec : MobileDecision 2 1 1 2 :=
    { sched := fun t k ↦ if t.val = k.val then 1 else 0,
      uavTraj := fun _ ↦ !₂[0, 0, 1],
      beamformer := fun _ ↦ EuclideanSpace.single 0 1,
      risCoeff := fun _ _ ↦ 1 }
  let φ : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 0
  let ψ₀ : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 2
  let ϑ₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let τ : ℝ := Real.log (11 / 5)
  have hvUe : ∀ k : Fin 2, ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - net.ueLoc k‖ = 1 := by
    intro _; have h1 : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    dsimp [net]; nlinarith [norm_nonneg ((!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0])]
  have hvRis : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - net.risLoc‖ = 1 := by
    have h1 : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 2]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
    dsimp [net]; nlinarith [norm_nonneg ((!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 2])]
  have hvRisUe : ‖(!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ = 2 := by
    have h1 : ‖(!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg ((!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0])]
  have hRisUe : ∀ k : Fin 2, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [net] at h2
  have hWell : IsMobileWellPosed net :=
    ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, hRisUe⟩
  have hSep : IsMobileSeparated net dec.uavTraj :=
    ⟨fun _ _ h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [dec, net] at h2,
      fun _ h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [dec, net] at h2,
      hRisUe⟩
  have hFeas : IsMobileFeasible net dec := by
    refine ⟨hSep, fun _ ↦ rfl, fun _ ↦ by dsimp [net, dec]; norm_num,
      fun t k ↦ by fin_cases t <;> fin_cases k <;> simp [dec],
      fun t ↦ by
        fin_cases t <;> (dsimp [dec]; simp only [Finset.sum_boole, Nat.cast_le_one]; decide),
      fun _ ↦ by simp [dec, net],
      fun t n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun t n _ ↦ by dsimp [dec, net]; norm_num, fun t ↦ ?_⟩
    fin_cases t <;> (rw [mobileSlotRisPower_def]; simp [net, dec, hvRis])
  have hCasc : ∀ (t : Fin 2) (k : Fin 2),
      mobileCascadeVec net t k (dec.uavTraj t) (dec.beamformer t) 0 = (2⁻¹ : ℂ) := by
    intro t k
    rw [mobileCascadeVec_apply]
    dsimp only [net, dec]
    simp only [Fin.isValue, risUeChannel_apply, map_mul, Finset.univ_unique,
      Fin.default_eq_zero, uavRisChannel_apply, Finset.sum_singleton,
      PiLp.ofLp_single, Pi.single_eq_same, mul_one, starRingEnd_apply]
    rw [show ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 2]‖ = 1 from hvRis, hvRisUe]
    norm_num
  have hNumDiag : ∀ t : Fin 2, mobileActiveNumLowerBound net t t (dec.uavTraj t)
      (dec.beamformer t) (φ t) (ψ₀ t) (ψ₀ t) = 5 := by
    intro t
    have hDir : mobileDirectScalar net t t (dec.uavTraj t) (dec.beamformer t) = 1 := by
      fin_cases t <;>
        (rw [mobileDirectScalar_def]; dsimp only [net, dec]
         simp only [Fin.isValue, PiLp.inner_apply, directChannel_apply,
           ↓reduceIte, PiLp.ofLp_single, Pi.single_eq_same, mul_one,
           Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
         rw [show ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ = 1 from hvUe 0]; simp)
    have hPhi : mobileActivePassiveConst net t t (dec.uavTraj t) (dec.beamformer t) (φ t) = 1 := by
      dsimp [mobileActivePassiveConst]; rw [hDir]; simp [φ]
    have hConst : mobileActiveNumConst net t t (dec.uavTraj t) (dec.beamformer t) (φ t) = 1 := by
      dsimp [mobileActiveNumConst]; rw [hPhi]; norm_num
    have hVec : (⟪mobileActiveNumVec net t t (dec.uavTraj t) (dec.beamformer t) (φ t),
        WithLp.toLp 2 (ψ₀ t)⟫_ℂ).re = 1 := by
      dsimp only [mobileActiveNumVec, mobileActiveSignalVec]
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        WithLp.ofLp_smul, Pi.smul_apply, hPhi, hCasc, ψ₀, net]
      norm_num
    have hMat : (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
        (mobileActiveTotalMatrix net t t (dec.uavTraj t) (dec.beamformer t) *ᵥ
          (WithLp.toLp 2 (ψ₀ t)).ofLp)).re = 1 := by
      have hQuad := mobileActiveSignal_norm_sq_eq_quad net t t (dec.uavTraj t) (dec.beamformer t)
        (φ t) (ψ₀ t) (fun _ _ ↦ rfl)
        (fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn)
      dsimp only at hQuad
      have hNoise : (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
          (mobileActiveNoiseMatrix net t *ᵥ (WithLp.toLp 2 (ψ₀ t)).ofLp)).re = 0 := by
        rw [mobileActiveNoiseMatrix, quadForm_diagonal_ofReal]; simp [net]
      have hTot : (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
          (mobileActiveTotalMatrix net t t (dec.uavTraj t) (dec.beamformer t) *ᵥ
            (WithLp.toLp 2 (ψ₀ t)).ofLp)).re =
          (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
            (mobileActiveNumMatrix net t t (dec.uavTraj t) (dec.beamformer t) *ᵥ
              (WithLp.toLp 2 (ψ₀ t)).ofLp)).re +
          (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
            (mobileActiveNoiseMatrix net t *ᵥ (WithLp.toLp 2 (ψ₀ t)).ofLp)).re := by
        rw [mobileActiveTotalMatrix, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      dsimp only [WithLp.toLp_ofLp] at hTot hNoise ⊢
      have hSig : ‖mobileDirectScalar net t t (dec.uavTraj t) (dec.beamformer t) +
          ∑ n : Fin 1, (ψ₀ t n + φ t n) *
            mobileCascadeVec net t t (dec.uavTraj t) (dec.beamformer t) n‖ ^ 2 = 4 := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hDir, hCasc]
        simp [ψ₀, φ]; norm_num
      rw [hSig, hVec, hConst] at hQuad
      rw [hTot, hNoise]
      change (star (ψ₀ t) ⬝ᵥ
        mobileActiveNumMatrix net t t (dec.uavTraj t) (dec.beamformer t) *ᵥ ψ₀ t).re + 0 = 1
      linarith
    rw [mobileActiveNumLowerBound]
    simp only [FQua_self, fQua_apply, sub_zero, norm_sqrt_psd_sq
      (posSemidef_mobileActiveTotalMatrix net t t (dec.uavTraj t) (dec.beamformer t) le_rfl),
      hMat, hVec, hConst, net]
    norm_num
  have hNumOff : ∀ t k : Fin 2, t ≠ k → mobileActiveNumLowerBound net t k (dec.uavTraj t)
      (dec.beamformer t) (φ t) (ψ₀ t) (ψ₀ t) = 2 := by
    intro t k htk
    have hDir0 : directChannel (Nt := 1) 1 2 !₂[0, 0, 1] !₂[0, 0, 0] 0 = 0 := by
      ext i; simp [directChannel_apply]
    have hDir : mobileDirectScalar net t k (dec.uavTraj t) (dec.beamformer t) = 0 := by
      fin_cases t <;> fin_cases k <;> simp at htk <;>
        (rw [mobileDirectScalar_def]; simp [net, dec, hDir0])
    have hPhi : mobileActivePassiveConst net t k (dec.uavTraj t) (dec.beamformer t) (φ t) = 0 := by
      dsimp [mobileActivePassiveConst]; rw [hDir]; simp [φ]
    have hConst : mobileActiveNumConst net t k (dec.uavTraj t) (dec.beamformer t) (φ t) = 0 := by
      dsimp [mobileActiveNumConst]; rw [hPhi]; norm_num
    have hVec : (⟪mobileActiveNumVec net t k (dec.uavTraj t) (dec.beamformer t) (φ t),
        WithLp.toLp 2 (ψ₀ t)⟫_ℂ).re = 0 := by
      dsimp [mobileActiveNumVec]; rw [hPhi, zero_smul, inner_zero_left, Complex.zero_re]
    have hMat : (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
        (mobileActiveTotalMatrix net t k (dec.uavTraj t) (dec.beamformer t) *ᵥ
          (WithLp.toLp 2 (ψ₀ t)).ofLp)).re = 1 := by
      have hQuad := mobileActiveSignal_norm_sq_eq_quad net t k (dec.uavTraj t) (dec.beamformer t)
        (φ t) (ψ₀ t) (fun _ _ ↦ rfl)
        (fun n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn)
      dsimp only at hQuad
      have hNoise : (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
          (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ₀ t)).ofLp)).re = 0 := by
        rw [mobileActiveNoiseMatrix, quadForm_diagonal_ofReal]; simp [net]
      have hTot : (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
          (mobileActiveTotalMatrix net t k (dec.uavTraj t) (dec.beamformer t) *ᵥ
            (WithLp.toLp 2 (ψ₀ t)).ofLp)).re =
          (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
            (mobileActiveNumMatrix net t k (dec.uavTraj t) (dec.beamformer t) *ᵥ
              (WithLp.toLp 2 (ψ₀ t)).ofLp)).re +
          (star (WithLp.toLp 2 (ψ₀ t)).ofLp ⬝ᵥ
            (mobileActiveNoiseMatrix net k *ᵥ (WithLp.toLp 2 (ψ₀ t)).ofLp)).re := by
        rw [mobileActiveTotalMatrix, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      dsimp only [WithLp.toLp_ofLp] at hTot hNoise ⊢
      have hSig : ‖mobileDirectScalar net t k (dec.uavTraj t) (dec.beamformer t) +
          ∑ n : Fin 1, (ψ₀ t n + φ t n) *
            mobileCascadeVec net t k (dec.uavTraj t) (dec.beamformer t) n‖ ^ 2 = 1 := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hDir, hCasc]
        simp [ψ₀, φ]
      rw [hSig, hVec, hConst] at hQuad
      rw [hTot, hNoise]
      change (star (ψ₀ t) ⬝ᵥ
        mobileActiveNumMatrix net t k (dec.uavTraj t) (dec.beamformer t) *ᵥ ψ₀ t).re + 0 = 1
      linarith
    rw [mobileActiveNumLowerBound]
    simp only [FQua_self, fQua_apply, sub_zero, norm_sqrt_psd_sq
      (posSemidef_mobileActiveTotalMatrix net t k (dec.uavTraj t) (dec.beamformer t) le_rfl),
      hMat, hVec, hConst, net]
    norm_num
  refine ⟨net, dec, φ, ψ₀, ϑ₀, τ, hWell, hFeas, Real.log_pos (by norm_num), ?_, ?_⟩
  · refine ⟨fun _ n hn ↦ by fin_cases n; exact absurd (Finset.mem_singleton_self 0) hn,
      fun _ n _ ↦ by fin_cases n; dsimp [ψ₀, net]; norm_num,
      fun _ _ ↦ by simp [ϑ₀, net],
      fun t k ↦ by
        by_cases htk : t = k
        · subst htk; rw [hNumDiag t]; norm_num
        · rw [hNumOff t k htk]; norm_num,
      fun k ↦ ?_,
      fun _ k ↦ by rw [mobileActiveNoiseMatrix, quadForm_diagonal_ofReal]; simp [net, ϑ₀],
      fun _ ↦ by
        rw [mobileActivePowerMatrix, quadForm_diagonal_ofReal]
        simp [net, dec, ψ₀, hvRis]; norm_num⟩
    have hSq : Real.log ((11 / 5 : ℝ) ^ 2) ≤ Real.log 5 :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hSq
    push_cast at hSq
    fin_cases k <;>
      simp [Fin.sum_univ_two, dec, hNumDiag, ϑ₀, net, τ,
        Optimization.logLinearMajorant_apply] <;>
      linarith
  · intro hLit
    have h10 := hLit 0 1
    rw [hNumOff 1 0 (by decide)] at h10
    simp only [ϑ₀, net, τ, zero_add] at h10
    rw [Optimization.logLinearMajorant_self (by norm_num)] at h10
    simp only [Real.log_one] at h10
    linarith [Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 11 / 5)]

end ActiveRisSubproblem

end Papers.arxiv_2306_14008

end
