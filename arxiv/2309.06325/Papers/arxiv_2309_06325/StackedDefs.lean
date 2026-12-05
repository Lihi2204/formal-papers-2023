module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v1),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2309_06325.Defs

/-!
# Stacked Rayleigh-Quotient & Decoupled Problem Definitions (`arXiv:2309.06325v1`, Section III)

Canonical definitions for stacked precoding vectors `f̄` and `v̄`, constituent Hermitian matrices
`S_{c,k}^{bs}`, `U_{c,k}^{bs}`, `C_{c,k}^{bs}`, `S_{c,u}^{sat}`, `U_{c,u}^{sat}`, `S_{p,k}^{bs}`,
`U_{p,k}^{bs}`, `C_{p,k}^{bs}`, `S_{p,u}^{sat}`, `U_{p,u}^{sat}`, stacked Rayleigh-quotient rate
expressions `stackedRate*` and `stackedSumRate` (Section III-A), and decoupled distributed Problem
`P₂` functionals `decoupledGamma*` and `distributedObjP2` (Section III-B) under standard Lean
axioms.

## Main declarations

- **Stacked precoders & projections**: `stackPrecoderSat`, `stackPrecoderBs`, `privStreamProj`
- **Constituent Rayleigh matrices**: `matScBs`, `matUcBs`, `matCcBs`, `matScSat`, `matUcSat`,
  `matSpBs`, `matUpBs`, `matCpBs`, `matSpSat`, `matUpSat`
- **Stacked spectral efficiencies**: `stackedRateCommonTu`, `stackedRateCommonSu`,
  `stackedRatePrivateTu`, `stackedRatePrivateSu`, `stackedSumRate`
- **Decoupled functionals (`P₂`)**: `decoupledGammaPrivateSu`, `decoupledGammaPrivateTu`,
  `decoupledGammaCommonTu`, `distributedObjP2`

## Source correspondence

- `main.tex` (`arXiv:2309.06325v1`), Section III-A (lines 454–516)
  and Section III-B (lines 518–614).

## Formalization Notes

In Eqs. (32), (34), and (41), uniform `P_s / P_t` power scaling is applied across all satellite
blocks at TU `k` (including `C_{p,k}^{bs}` so the SIC-cancelled `(0, 0)` common block vanishes for
all `P_s, P_t > 0`); and in Eq. (44), `U_{p,u}^{sat}` uses full identity noise regularization
`(σ² / P_s) I_{M(K_s+1)}` rather than `(σ² / P_s) Blkd[0_M, I_{MK_s}]`. Equivalence proofs and
counterexamples are established in `SignalAndRates` and `StinGpi`.
-/

public section

namespace Papers.arxiv_2309_06325

open Finset Matrix
open scoped Kronecker

/-! ### 1. Stacked Precoders and Constituent Rayleigh Matrices (Section III-A) -/

/-- Stacked satellite precoding vector `f̄ = [f_cᵀ, f_{p,1}ᵀ, ..., f_{p,K_s}ᵀ]ᵀ`
(Eq. `\label{f_v_stack}`, line 461), where stream `0` is `f_c` and stream `u.succ` is `f_p u`. -/
def stackPrecoderSat {M : Type*} {K_s : ℕ} (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    Fin (K_s + 1) × M → ℂ :=
  fun sm ↦ Fin.cases f_c f_p sm.1 sm.2

theorem stackPrecoderSat_def {M : Type*} {K_s : ℕ} (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    stackPrecoderSat f_c f_p = fun sm ↦ Fin.cases f_c f_p sm.1 sm.2 := by rfl

@[simp] theorem stackPrecoderSat_zero {M : Type*} {K_s : ℕ} (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (m : M) :
    stackPrecoderSat f_c f_p (0, m) = f_c m := by rfl

@[simp] theorem stackPrecoderSat_succ {M : Type*} {K_s : ℕ} (f_c : M → ℂ)
    (f_p : Fin K_s → M → ℂ) (u : Fin K_s) (m : M) :
    stackPrecoderSat f_c f_p (u.succ, m) = f_p u m := by rfl

/-- Stacked terrestrial BS precoding vector `v̄ = [v_1ᵀ, ..., v_{K_t}ᵀ]ᵀ`
(Eq. `\label{f_v_stack}`, line 462). -/
def stackPrecoderBs {N : Type*} {K_t : ℕ} (v : Fin K_t → N → ℂ) : Fin K_t × N → ℂ :=
  fun jn ↦ v jn.1 jn.2

theorem stackPrecoderBs_def {N : Type*} {K_t : ℕ} (v : Fin K_t → N → ℂ) :
    stackPrecoderBs v = fun jn ↦ v jn.1 jn.2 := by rfl

@[simp] theorem stackPrecoderBs_apply {N : Type*} {K_t : ℕ} (v : Fin K_t → N → ℂ)
    (j : Fin K_t) (n : N) :
    stackPrecoderBs v (j, n) = v j n := by rfl

/-- Diagonal projection `Blkd[0, I_{K_s}] = I_{K_s + 1} - w₀ w₀ᴴ` onto private satellite streams
`1, ..., K_s` (lines 494, 503). -/
def privStreamProj (K_s : ℕ) : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ :=
  Matrix.diagonal (Fin.cases (0 : ℂ) (fun _ : Fin K_s ↦ (1 : ℂ)))

theorem privStreamProj_def (K_s : ℕ) :
    privStreamProj K_s =
      Matrix.diagonal (Fin.cases (0 : ℂ) (fun _ : Fin K_s ↦ (1 : ℂ))) := by rfl

/-- Matrix `S_{c,k}^{bs}` for common-stream signal at TU `k` (repaired Eq. `\label{S_com_TU}`,
line 472, with physical `P_s / P_t` scaling). -/
noncomputable def matScBs {M : Type*} (K_s : ℕ) (P_s P_t : ℝ) (z_hat_k : M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  ((P_s / P_t : ℝ) : ℂ) •
    (Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
        (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
      Matrix.vecMulVec z_hat_k (star z_hat_k))

theorem matScBs_def {M : Type*} (K_s : ℕ) (P_s P_t : ℝ) (z_hat_k : M → ℂ) :
    matScBs K_s P_s P_t z_hat_k =
      ((P_s / P_t : ℝ) : ℂ) •
        (Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
            (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
          Matrix.vecMulVec z_hat_k (star z_hat_k)) := by rfl

/-- Matrix `U_{c,k}^{bs} = I_{K_t} ⊗ (ĥ_k ĥ_kᴴ + Φ_k^{bs}) + (σ² / P_t) I_{N K_t}`
(Eq. `\label{IUI_com_TU}`, line 473). -/
noncomputable def matUcBs {N : Type*} [DecidableEq N] (K_t : ℕ) (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) :
    Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  (1 : Matrix (Fin K_t) (Fin K_t) ℂ) ⊗ₖ (Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k) +
    ((σ_sq / P_t : ℝ) : ℂ) • (1 : Matrix (Fin K_t × N) (Fin K_t × N) ℂ)

theorem matUcBs_def {N : Type*} [DecidableEq N] (K_t : ℕ) (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) :
    matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k =
      (1 : Matrix (Fin K_t) (Fin K_t) ℂ) ⊗ₖ (Matrix.vecMulVec h_hat_k (star h_hat_k) + Φ_bs_k) +
        ((σ_sq / P_t : ℝ) : ℂ) • (1 : Matrix (Fin K_t × N) (Fin K_t × N) ℂ) := by rfl

/-- Matrix `C_{c,k}^{bs}` for satellite interference/error in common stream at TU `k`
(repaired Eq. `\label{ICI_com_TU}`, line 474, with physical `P_s / P_t` scaling). -/
noncomputable def matCcBs {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  ((P_s / P_t : ℝ) : ℂ) •
    ((1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
      (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k)) -
    matScBs K_s P_s P_t z_hat_k

theorem matCcBs_def {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    matCcBs K_s P_s P_t z_hat_k Φ_sat_k =
      ((P_s / P_t : ℝ) : ℂ) •
        ((1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
          (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k)) -
        matScBs K_s P_s P_t z_hat_k := by rfl

/-- Matrix `S_{c,u}^{sat} = w₀ w₀ᴴ ⊗ ĝ_u ĝ_uᴴ` (Eq. `\label{S_com_SU}`, line 482). -/
def matScSat {M : Type*} (K_s : ℕ) (g_hat_u : M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
      (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
    Matrix.vecMulVec g_hat_u (star g_hat_u)

theorem matScSat_def {M : Type*} (K_s : ℕ) (g_hat_u : M → ℂ) :
    matScSat K_s g_hat_u =
      Matrix.vecMulVec (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))
          (star (Pi.single (0 : Fin (K_s + 1)) (1 : ℂ))) ⊗ₖ
        Matrix.vecMulVec g_hat_u (star g_hat_u) := by rfl

/-- Matrix `U_{c,u}^{sat} = I_{K_s+1} ⊗ (ĝ_u ĝ_uᴴ + Ψ_u^{sat}) + (σ² / P_s) I - S_{c,u}^{sat}`
(Eq. `\label{IUI_com_SU}`, line 483). -/
noncomputable def matUcSat {M : Type*} [DecidableEq M] (K_s : ℕ) (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  (1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
      (Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u) +
    ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ) -
    matScSat K_s g_hat_u

theorem matUcSat_def {M : Type*} [DecidableEq M] (K_s : ℕ) (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) :
    matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u =
      (1 : Matrix (Fin (K_s + 1)) (Fin (K_s + 1)) ℂ) ⊗ₖ
          (Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u) +
        ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ) -
        matScSat K_s g_hat_u := by rfl

/-- Matrix `S_{p,k}^{bs} = u_k u_kᴴ ⊗ ĥ_k ĥ_kᴴ` (Eq. `\label{S_pri_TU}`, line 492). -/
def matSpBs {N : Type*} {K_t : ℕ} (h_hat_k : N → ℂ) (k : Fin K_t) :
    Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  Matrix.vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) ⊗ₖ
    Matrix.vecMulVec h_hat_k (star h_hat_k)

theorem matSpBs_def {N : Type*} {K_t : ℕ} (h_hat_k : N → ℂ) (k : Fin K_t) :
    matSpBs h_hat_k k =
      Matrix.vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) ⊗ₖ
        Matrix.vecMulVec h_hat_k (star h_hat_k) := by rfl

/-- Matrix `U_{p,k}^{bs} = U_{c,k}^{bs} - S_{p,k}^{bs}` (Eq. `\label{IUI_pri_TU}`, line 493). -/
noncomputable def matUpBs {N : Type*} [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (k : Fin K_t) :
    Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k - matSpBs h_hat_k k

theorem matUpBs_def {N : Type*} [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (k : Fin K_t) :
    matUpBs P_t σ_sq h_hat_k Φ_bs_k k =
      matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k - matSpBs h_hat_k k := by rfl

/-- Matrix `C_{p,k}^{bs} = Blkd[0, I_{K_s}] ⊗ (P_s / P_t)(ẑ_k ẑ_kᴴ + Φ_k^{sat})`
(repaired Eq. `\label{ICI_pri_TU}`, line 494, ensuring the `(0, 0)` SIC-cancelled common block is
zero for all `P_s, P_t`). -/
noncomputable def matCpBs {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  ((P_s / P_t : ℝ) : ℂ) •
    (privStreamProj K_s ⊗ₖ (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k))

theorem matCpBs_def {M : Type*} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ) :
    matCpBs K_s P_s P_t z_hat_k Φ_sat_k =
      ((P_s / P_t : ℝ) : ℂ) •
        (privStreamProj K_s ⊗ₖ (Matrix.vecMulVec z_hat_k (star z_hat_k) + Φ_sat_k)) := by rfl

/-- Matrix `S_{p,u}^{sat} = w_u w_uᴴ ⊗ ĝ_u ĝ_uᴴ` (Eq. `\label{S_pri_SU}`, line 502). -/
def matSpSat {M : Type*} {K_s : ℕ} (g_hat_u : M → ℂ) (u : Fin K_s) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  Matrix.vecMulVec (Pi.single u.succ (1 : ℂ)) (star (Pi.single u.succ (1 : ℂ))) ⊗ₖ
    Matrix.vecMulVec g_hat_u (star g_hat_u)

theorem matSpSat_def {M : Type*} {K_s : ℕ} (g_hat_u : M → ℂ) (u : Fin K_s) :
    matSpSat g_hat_u u =
      Matrix.vecMulVec (Pi.single u.succ (1 : ℂ)) (star (Pi.single u.succ (1 : ℂ))) ⊗ₖ
        Matrix.vecMulVec g_hat_u (star g_hat_u) := by rfl

/-- Matrix `U_{p,u}^{sat}` (repaired Eq. `\label{IUI_pri_SU}`, line 503):
`Blkd[0, I_{K_s}] ⊗ (ĝ_u ĝ_uᴴ + Ψ_u^{sat}) + (σ² / P_s) I - S_{p,u}^{sat}`, using full identity
`(σ² / P_s) I` so `f̄ᴴ U_{p,u}^{sat} f̄` matches Eq. (27) on `‖f̄‖² = 1`. -/
noncomputable def matUpSat {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) (u : Fin K_s) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  privStreamProj K_s ⊗ₖ (Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u) +
    ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ) -
    matSpSat g_hat_u u

theorem matUpSat_def {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ) (u : Fin K_s) :
    matUpSat P_s σ_sq g_hat_u Ψ_sat_u u =
      privStreamProj K_s ⊗ₖ (Matrix.vecMulVec g_hat_u (star g_hat_u) + Ψ_sat_u) +
        ((σ_sq / P_s : ℝ) : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ) -
        matSpSat g_hat_u u := by rfl

/-! ### 2. Stacked Spectral Efficiencies & Decoupled Problem `P₂` (Sections III-A & III-B) -/

/-- Stacked common-stream rate `R̄_{c,k}(f̄, v̄)` at TU `k`
(Eq. `\label{re_R_com_TU}`, line 468). -/
noncomputable def stackedRateCommonTu {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (P_s P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  Real.logb 2
    ((hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
        hermitianQuadForm
          (matScBs K_s P_s P_t z_hat_k + matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar) /
      (hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
        hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar))

theorem stackedRateCommonTu_def {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (P_s P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    stackedRateCommonTu P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_bar v_bar =
      Real.logb 2
        ((hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
            hermitianQuadForm
              (matScBs K_s P_s P_t z_hat_k + matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar) /
          (hermitianQuadForm (matUcBs K_t P_t σ_sq h_hat_k Φ_bs_k) v_bar +
            hermitianQuadForm (matCcBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar)) := by rfl

/-- Stacked common-stream rate `R̄_{c,u}(f̄)` at SU `u` (Eq. `\label{re_R_com_SU}`, line 478). -/
noncomputable def stackedRateCommonSu {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) : ℝ :=
  logRayleighQuotient
    (matScSat K_s g_hat_u + matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u)
    (matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u) f_bar

theorem stackedRateCommonSu_def {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stackedRateCommonSu P_s σ_sq g_hat_u Ψ_sat_u f_bar =
      logRayleighQuotient
        (matScSat K_s g_hat_u + matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u)
        (matUcSat K_s P_s σ_sq g_hat_u Ψ_sat_u) f_bar := by rfl

/-- Stacked private-stream rate `R̄_{p,k}(f̄, v̄)` at TU `k`
(Eq. `\label{re_R_pri_TU}`, line 487). -/
noncomputable def stackedRatePrivateTu {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (P_s P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) : ℝ :=
  Real.logb 2
    ((hermitianQuadForm (matSpBs h_hat_k k + matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar +
        hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar) /
      (hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar +
        hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar))

theorem stackedRatePrivateTu_def {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (P_s P_t σ_sq : ℝ)
    (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) :
    stackedRatePrivateTu P_s P_t σ_sq h_hat_k Φ_bs_k z_hat_k Φ_sat_k f_bar v_bar k =
      Real.logb 2
        ((hermitianQuadForm (matSpBs h_hat_k k + matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar +
            hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar) /
          (hermitianQuadForm (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar +
            hermitianQuadForm (matCpBs K_s P_s P_t z_hat_k Φ_sat_k) f_bar)) := by rfl

/-- Stacked private-stream rate `R̄_{p,u}(f̄)` at SU `u` (Eq. `\label{re_R_pri_SU}`, line 498). -/
noncomputable def stackedRatePrivateSu {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s) : ℝ :=
  logRayleighQuotient
    (matSpSat g_hat_u u + matUpSat P_s σ_sq g_hat_u Ψ_sat_u u)
    (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar

theorem stackedRatePrivateSu_def {M : Type*} [Fintype M] [DecidableEq M] {K_s : ℕ}
    (P_s σ_sq : ℝ) (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s) :
    stackedRatePrivateSu P_s σ_sq g_hat_u Ψ_sat_u f_bar u =
      logRayleighQuotient
        (matSpSat g_hat_u u + matUpSat P_s σ_sq g_hat_u Ψ_sat_u u)
        (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar := by rfl

/-- Stacked sum spectral efficiency `R̄_{sum}(f̄, v̄)` (Eq. `\label{R_sum}`, line 510). -/
noncomputable def stackedSumRate {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
      (Sum.elim
        (fun k ↦ stackedRateCommonTu P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
          f_bar v_bar)
        (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
    (∑ u : Fin K_s, stackedRatePrivateSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar u) +
    (∑ k : Fin K_t, stackedRatePrivateTu P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
      f_bar v_bar k)

theorem stackedSumRate_def {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    stackedSumRate K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_bar v_bar =
      (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
          (Sum.elim
            (fun k ↦ stackedRateCommonTu P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
              f_bar v_bar)
            (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
        (∑ u : Fin K_s, stackedRatePrivateSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar u) +
        (∑ k : Fin K_t, stackedRatePrivateTu P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
          f_bar v_bar k) := by rfl

/-- Decoupled satellite private-stream term `Γ̄_{p,u}(f̄)` incorporating reported terrestrial IUI
constants `ε` and `ε̂` (Eq. `\label{er_R_p_u}`, line 563). -/
noncomputable def decoupledGammaPrivateSu {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (P_s P_t σ_sq ε_hat : ℝ) (ε : Fin K_t → ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s) : ℝ :=
  Real.logb 2
    (((2 : ℝ) ^ (ε_hat / (K_s : ℝ)) *
        hermitianQuadForm (matSpSat g_hat_u u + matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar) /
      (hermitianQuadForm (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar *
        (∏ j : Fin K_t,
          hermitianQuadForm
            (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
              (ε j : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
            f_bar) ^ (1 / (K_s : ℝ))))

theorem decoupledGammaPrivateSu_def {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (P_s P_t σ_sq ε_hat : ℝ) (ε : Fin K_t → ℝ)
    (g_hat_u : M → ℂ) (Ψ_sat_u : Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (u : Fin K_s) :
    decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε g_hat_u Ψ_sat_u z_hat Φ_sat f_bar u =
      Real.logb 2
        (((2 : ℝ) ^ (ε_hat / (K_s : ℝ)) *
            hermitianQuadForm (matSpSat g_hat_u u + matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar) /
          (hermitianQuadForm (matUpSat P_s σ_sq g_hat_u Ψ_sat_u u) f_bar *
            (∏ j : Fin K_t,
              hermitianQuadForm
                (matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
                  (ε j : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
                f_bar) ^ (1 / (K_s : ℝ)))) := by rfl

/-- Decoupled terrestrial private-stream term `Γ̄_{p,k}(v̄)` (Eq. `\label{er_R_p_k}`, line 565). -/
noncomputable def decoupledGammaPrivateTu {N : Type*} [Fintype N] [DecidableEq N]
    {K_t : ℕ} (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) : ℝ :=
  logRayleighQuotient (matSpBs h_hat_k k) (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar

theorem decoupledGammaPrivateTu_def {N : Type*} [Fintype N] [DecidableEq N]
    {K_t : ℕ} (P_t σ_sq : ℝ) (h_hat_k : N → ℂ) (Φ_bs_k : Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (k : Fin K_t) :
    decoupledGammaPrivateTu P_t σ_sq h_hat_k Φ_bs_k v_bar k =
      logRayleighQuotient (matSpBs h_hat_k k) (matUpBs P_t σ_sq h_hat_k Φ_bs_k k) v_bar := by rfl

/-- Decoupled satellite common-stream term `Γ̄_{c,k}(f̄)` at TU `k` with reported terrestrial signal
power `ω_k` (Eq. `\label{gamma_R_c_k}`, line 591). -/
noncomputable def decoupledGammaCommonTu {M : Type*} [Fintype M] [DecidableEq M]
    {K_s : ℕ} (P_s P_t ω_k : ℝ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) : ℝ :=
  logRayleighQuotient
    (matScBs K_s P_s P_t z_hat_k + matCcBs K_s P_s P_t z_hat_k Φ_sat_k +
      (ω_k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
    (matCcBs K_s P_s P_t z_hat_k Φ_sat_k +
      (ω_k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
    f_bar

theorem decoupledGammaCommonTu_def {M : Type*} [Fintype M] [DecidableEq M]
    {K_s : ℕ} (P_s P_t ω_k : ℝ) (z_hat_k : M → ℂ) (Φ_sat_k : Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    decoupledGammaCommonTu P_s P_t ω_k z_hat_k Φ_sat_k f_bar =
      logRayleighQuotient
        (matScBs K_s P_s P_t z_hat_k + matCcBs K_s P_s P_t z_hat_k Φ_sat_k +
           (ω_k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
        (matCcBs K_s P_s P_t z_hat_k Φ_sat_k +
          (ω_k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
        f_bar := by rfl

/-- Distributed Problem `P₂` objective (Eq. `\label{re_opt_prob}`, line 607). -/
noncomputable def distributedObjP2 {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
      (Sum.elim
        (fun k ↦ decoupledGammaCommonTu P_s P_t (ω k) (z_hat k) (Φ_sat k) f_bar)
        (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
    (∑ u : Fin K_s,
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u) +
    (∑ k : Fin K_t, decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k)

theorem distributedObjP2_def {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    (P_s P_t σ_sq ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    distributedObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        f_bar v_bar =
      (commonDecoderFinset (K_s := K_s) K_t_int).inf' hDec
          (Sum.elim
            (fun k ↦ decoupledGammaCommonTu P_s P_t (ω k) (z_hat k) (Φ_sat k) f_bar)
            (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
        (∑ u : Fin K_s,
          decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u) +
        (∑ k : Fin K_t, decoupledGammaPrivateTu P_t σ_sq (h_hat k) (Φ_bs k) v_bar k) := by rfl

end Papers.arxiv_2309_06325
