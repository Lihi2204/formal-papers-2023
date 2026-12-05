module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Papers.arxiv_2303_08164.WlsEstimator

import PaperLib.LinearAlgebra.Matrix.WoodburyIdentity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Recursive Least Squares Sensitivity Estimator (rLSE)

Formalization of the recursive least squares sensitivity estimator (rLSE) and its exact algebraic
identities from Section IV (`\label{sec:onlineEstimator}`, lines 304–326) and the Appendix
(`\label{rLSE_derivaiton}`, lines 820–852) of `arXiv:2303.08164v1` (Domínguez-García,
Zholbaryssov, Amuda, and Ajala), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Recursive least squares sequences**: `rlseStepF`, `rlseStepS`, `rlseFFrom`, `rlseSFrom`,
  `rlseF`, `rlseS`, together with `_def`/`_apply`/`_zero`/`_succ` API lemmas.
* **Sherman–Morrison matrix inversion**: `rlseStepF_denom_pos`, `rlseStepF_eq_inv`, and
  `rlseStepF_posDef`.
* **Tikhonov regularizations and shifted agreement**: `rlseStepS_eq_mul_rlseStepF`,
  `rlseF_posDef`, `rlseF_eq_inv_tikhonov`, `rlseS_eq_tikhonov`, `rlseF_one_eq_inv_tikhonov`,
  `rlseS_one_eq_tikhonov`, `rlseFFrom_eq_wlsGram_inv`, and `rlseSFrom_eq_wlsEstimate`.

## Source correspondence

Corresponds to `ACC_2023_Extended_Voltage_control.tex`,
Section IV (`\label{sec:onlineEstimator}`, lines 304–326) and Appendix (`\label{rLSE_derivaiton}`,
lines 820–852):
* `\label{sensitivity_update_eqns}` -> `rlseStepF`, `rlseStepS`, `rlseFFrom`, `rlseSFrom`,
  `rlseF`, `rlseS`.
* `\label{init}` -> `rlseF_one_eq_inv_tikhonov`, `rlseS_one_eq_tikhonov`.
* Remark 4 (lines 321–325) -> `rlseFFrom_eq_wlsGram_inv`, `rlseSFrom_eq_wlsEstimate`.
* Appendix `\label{rLSE_derivaiton}` -> `rlseStepF_eq_inv`, `rlseStepS_eq_mul_rlseStepF`,
  `rlseF_eq_inv_tikhonov`, `rlseS_eq_tikhonov`.

## Formalization notes

* Remark 4 (line 323) prints the initial inverse Gram matrix with exponent `k - l` inside the sum
  from `1` to `m` instead of `m - l`; `rlseFFrom_eq_wlsGram_inv` and `rlseSFrom_eq_wlsEstimate`
  use `wlsGram lam dq k₀` (exponent `k₀ - l`).
* With `F₀ = 1` and `0 < lam`, the recursive inverse is the Tikhonov-regularized
  matrix `lam ^ k • F₀⁻¹ + wlsGram lam dq k` (`rlseF_eq_inv_tikhonov`) rather than the pure sum
  in `\label{F_update_APP}`.
-/

public section

namespace Papers.arxiv_2303_08164

open Finset Matrix

/-! ### Private Matrix and Summation Helpers -/

private lemma mul_vecMulVec_eq {n m p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ)
    (v : Fin p → ℝ) : A * vecMulVec u v = vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

private lemma vecMulVec_mul_eq {n m p : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) : vecMulVec u v * B = vecMulVec u (v ᵥ* B) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

private lemma inv_smul_inv_of_pos {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {F : Matrix (Fin m) (Fin m) ℝ} (hF : IsUnit F) : (lam • F⁻¹)⁻¹ = lam⁻¹ • F := by
  have hFdet : IsUnit F.det := (isUnit_iff_isUnit_det F).mp hF
  refine inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul F hFdet, smul_smul,
    mul_inv_cancel₀ hlam.ne', one_smul]

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] {k₀ j : ℕ} (f : ℕ → M) :
    ∑ l ∈ Icc 1 (k₀ + j), f l =
      ∑ l ∈ Icc 1 k₀, f l + ∑ l ∈ Icc (k₀ + 1) (k₀ + j), f l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ k₀ + j + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : k₀ + 1 ≤ k₀ + j + 1 := by omega
    rw [show k₀ + (j + 1) = k₀ + j + 1 by omega, sum_Icc_succ_top h1,
      sum_Icc_succ_top h2, ih, add_assoc]

/-! ### Recursive Least Squares Estimator (rLSE) -/

section RLSE

/-- One-step covariance update `F_k` in the recursive least squares estimator. -/
noncomputable def rlseStepF {m : ℕ} (lam : ℝ) (F : Matrix (Fin m) (Fin m) ℝ)
    (dq : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  lam⁻¹ • F -
    (lam⁻¹ ^ 2 / (1 + lam⁻¹ * (dq ⬝ᵥ (F *ᵥ dq)))) • vecMulVec (F *ᵥ dq) (dq ᵥ* F)

/-- Definitional formula for `rlseStepF`. -/
theorem rlseStepF_def {m : ℕ} (lam : ℝ) (F : Matrix (Fin m) (Fin m) ℝ) (dq : Fin m → ℝ) :
    rlseStepF lam F dq =
      lam⁻¹ • F -
        (lam⁻¹ ^ 2 / (1 + lam⁻¹ * (dq ⬝ᵥ (F *ᵥ dq)))) • vecMulVec (F *ᵥ dq) (dq ᵥ* F) := by rfl

/-- Entrywise evaluation of `rlseStepF`. -/
@[simp, grind =]
theorem rlseStepF_apply {m : ℕ} (lam : ℝ) (F : Matrix (Fin m) (Fin m) ℝ) (dq : Fin m → ℝ)
    (i j : Fin m) :
    rlseStepF lam F dq i j =
      lam⁻¹ * F i j -
        (lam⁻¹ ^ 2 / (1 + lam⁻¹ * (dq ⬝ᵥ (F *ᵥ dq)))) * ((F *ᵥ dq) i * (dq ᵥ* F) j) := by rfl

/-- One-step sensitivity matrix update `S_k` in the recursive least squares estimator. -/
noncomputable def rlseStepS {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (dv : Fin n → ℝ)
    (dq : Fin m → ℝ) (Fnew : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  S + vecMulVec (dv - S *ᵥ dq) (dq ᵥ* Fnew)

/-- Definitional formula for `rlseStepS`. -/
theorem rlseStepS_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (dv : Fin n → ℝ)
    (dq : Fin m → ℝ) (Fnew : Matrix (Fin m) (Fin m) ℝ) :
    rlseStepS S dv dq Fnew = S + vecMulVec (dv - S *ᵥ dq) (dq ᵥ* Fnew) := by rfl

/-- Entrywise evaluation of `rlseStepS`. -/
@[simp, grind =]
theorem rlseStepS_apply {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (dv : Fin n → ℝ)
    (dq : Fin m → ℝ) (Fnew : Matrix (Fin m) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    rlseStepS S dv dq Fnew i j = S i j + (dv i - (S *ᵥ dq) i) * (dq ᵥ* Fnew) j := by rfl

/-- Recursive covariance sequence `F_{k₀ + j}` initialized at time `k₀` with `Finit`. -/
noncomputable def rlseFFrom {m : ℕ} (k₀ : ℕ) (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (Finit : Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => Finit
  | j + 1 => rlseStepF lam (rlseFFrom k₀ lam dq Finit j) (dq (k₀ + j + 1))

/-- Base value of `rlseFFrom`. -/
@[simp, grind =]
theorem rlseFFrom_zero {m : ℕ} (k₀ : ℕ) (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (Finit : Matrix (Fin m) (Fin m) ℝ) : rlseFFrom k₀ lam dq Finit 0 = Finit := by rfl

/-- Recursive step of `rlseFFrom`. -/
@[simp, grind =]
theorem rlseFFrom_succ {m : ℕ} (k₀ : ℕ) (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (Finit : Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
    rlseFFrom k₀ lam dq Finit (j + 1) =
      rlseStepF lam (rlseFFrom k₀ lam dq Finit j) (dq (k₀ + j + 1)) := by rfl

/-- Recursive sensitivity estimate sequence `S_{k₀ + j}` initialized at time `k₀` with
`(Sinit, Finit)`. -/
noncomputable def rlseSFrom {n m : ℕ} (k₀ : ℕ) (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (Sinit : Matrix (Fin n) (Fin m) ℝ)
    (Finit : Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin n) (Fin m) ℝ
  | 0 => Sinit
  | j + 1 =>
    rlseStepS (rlseSFrom k₀ lam dv dq Sinit Finit j) (dv (k₀ + j + 1)) (dq (k₀ + j + 1))
      (rlseFFrom k₀ lam dq Finit (j + 1))

/-- Base value of `rlseSFrom`. -/
@[simp, grind =]
theorem rlseSFrom_zero {n m : ℕ} (k₀ : ℕ) (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (Sinit : Matrix (Fin n) (Fin m) ℝ)
    (Finit : Matrix (Fin m) (Fin m) ℝ) : rlseSFrom k₀ lam dv dq Sinit Finit 0 = Sinit := by rfl

/-- Recursive step of `rlseSFrom`. -/
@[simp, grind =]
theorem rlseSFrom_succ {n m : ℕ} (k₀ : ℕ) (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (Sinit : Matrix (Fin n) (Fin m) ℝ)
    (Finit : Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
    rlseSFrom k₀ lam dv dq Sinit Finit (j + 1) =
      rlseStepS (rlseSFrom k₀ lam dv dq Sinit Finit j) (dv (k₀ + j + 1)) (dq (k₀ + j + 1))
        (rlseFFrom k₀ lam dq Finit (j + 1)) := by rfl

/-- Recursive covariance sequence `F_k` starting from step `0` with initial matrix `F₀`. -/
noncomputable def rlseF {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (F₀ : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  rlseFFrom 0 lam dq F₀ k

/-- Definitional formula for `rlseF`. -/
theorem rlseF_def {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (F₀ : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    rlseF lam dq F₀ k = rlseFFrom 0 lam dq F₀ k := by rfl

/-- Base value of `rlseF`. -/
@[simp, grind =]
theorem rlseF_zero {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (F₀ : Matrix (Fin m) (Fin m) ℝ) : rlseF lam dq F₀ 0 = F₀ := by rfl

/-- Recursive step of `rlseF`. -/
@[simp, grind =]
theorem rlseF_succ {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ)
    (F₀ : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    rlseF lam dq F₀ (k + 1) = rlseStepF lam (rlseF lam dq F₀ k) (dq (k + 1)) := by
  simp [rlseF_def]

/-- Recursive sensitivity estimate sequence `S_k` starting from step `0` with `(S₀, F₀)`. -/
noncomputable def rlseS {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S₀ : Matrix (Fin n) (Fin m) ℝ) (F₀ : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  rlseSFrom 0 lam dv dq S₀ F₀ k

/-- Definitional formula for `rlseS`. -/
theorem rlseS_def {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S₀ : Matrix (Fin n) (Fin m) ℝ) (F₀ : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    rlseS lam dv dq S₀ F₀ k = rlseSFrom 0 lam dv dq S₀ F₀ k := by rfl

/-- Base value of `rlseS`. -/
@[simp, grind =]
theorem rlseS_zero {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S₀ : Matrix (Fin n) (Fin m) ℝ) (F₀ : Matrix (Fin m) (Fin m) ℝ) :
    rlseS lam dv dq S₀ F₀ 0 = S₀ := by rfl

/-- Recursive step of `rlseS`. -/
@[simp, grind =]
theorem rlseS_succ {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S₀ : Matrix (Fin n) (Fin m) ℝ) (F₀ : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    rlseS lam dv dq S₀ F₀ (k + 1) =
      rlseStepS (rlseS lam dv dq S₀ F₀ k) (dv (k + 1)) (dq (k + 1))
        (rlseF lam dq F₀ (k + 1)) := by
  simp [rlseS_def, rlseF_def]

/-- Positivity of the Sherman–Morrison denominator `1 + lam⁻¹ * (dq ⬝ᵥ (F *ᵥ dq))`. -/
theorem rlseStepF_denom_pos {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {F : Matrix (Fin m) (Fin m) ℝ} (hF : F.PosDef) (dq : Fin m → ℝ) :
    0 < 1 + lam⁻¹ * (dq ⬝ᵥ (F *ᵥ dq)) := by
  have hnn : 0 ≤ dq ⬝ᵥ (F *ᵥ dq) := by
    simpa only [star_trivial] using hF.posSemidef.dotProduct_mulVec_nonneg dq
  positivity

private lemma posDef_smul_inv_add_vecMulVec {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {F : Matrix (Fin m) (Fin m) ℝ} (hF : F.PosDef) (dq : Fin m → ℝ) :
    (lam • F⁻¹ + vecMulVec dq dq).PosDef :=
  (hF.inv.smul hlam).add_posSemidef (by
    simpa only [star_trivial] using posSemidef_vecMulVec_star_self dq)

private lemma inv_add_vecMulVec_self {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef) (u : Fin m → ℝ) :
    (P + vecMulVec u u)⁻¹ =
      P⁻¹ - (1 + u ⬝ᵥ (P⁻¹ *ᵥ u))⁻¹ • vecMulVec (P⁻¹ *ᵥ u) (u ᵥ* P⁻¹) := by
  have hvec : vecMulVec u u =
      replicateCol Unit u * (1 : Matrix Unit Unit ℝ) * replicateRow Unit u := by
    rw [Matrix.mul_one, vecMulVec_eq Unit]
  have hd_pos : 0 < 1 + u ⬝ᵥ (P⁻¹ *ᵥ u) := by
    have hnn : 0 ≤ u ⬝ᵥ (P⁻¹ *ᵥ u) := by
      simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg u
    positivity
  have hcap_eq :
      (1 : Matrix Unit Unit ℝ)⁻¹ + replicateRow Unit u * P⁻¹ * replicateCol Unit u =
        (1 + u ⬝ᵥ (P⁻¹ *ᵥ u)) • (1 : Matrix Unit Unit ℝ) := by
    rw [inv_one, Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol]
    ext ⟨⟩ ⟨⟩
    simp
  have hcap_unit :
      IsUnit ((1 : Matrix Unit Unit ℝ)⁻¹ + replicateRow Unit u * P⁻¹ * replicateCol Unit u) := by
    rw [hcap_eq, isUnit_iff_isUnit_det, det_unique]
    simp [hd_pos.ne']
  have hcap_inv :
      ((1 : Matrix Unit Unit ℝ)⁻¹ + replicateRow Unit u * P⁻¹ * replicateCol Unit u)⁻¹ =
        (1 + u ⬝ᵥ (P⁻¹ *ᵥ u))⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    rw [hcap_eq]
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hd_pos.ne', one_smul]
  have hW := Matrix.woodbury_inv_eq (replicateCol Unit u) (C := (1 : Matrix Unit Unit ℝ))
    (replicateRow Unit u) hP.isUnit isUnit_one hcap_unit
  rw [← hvec, hcap_inv] at hW
  rw [hW]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, ← replicateCol_mulVec,
    Matrix.mul_assoc, ← replicateRow_vecMul, ← vecMulVec_eq Unit]

/-- Sherman–Morrison inverse identity for `rlseStepF`: when `0 < lam` and `F.PosDef`,
`rlseStepF lam F dq = (lam • F⁻¹ + vecMulVec dq dq)⁻¹`. -/
theorem rlseStepF_eq_inv {m : ℕ} {lam : ℝ} (hlam : 0 < lam) {F : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.PosDef) (dq : Fin m → ℝ) :
    rlseStepF lam F dq = (lam • F⁻¹ + vecMulVec dq dq)⁻¹ := by
  have hP : (lam • F⁻¹).PosDef := hF.inv.smul hlam
  have hSM := inv_add_vecMulVec_self hP dq
  have hPinv : (lam • F⁻¹)⁻¹ = lam⁻¹ • F := inv_smul_inv_of_pos hlam hF.isUnit
  rw [hSM, hPinv, rlseStepF_def]
  congr 1
  simp only [smul_mulVec, vecMul_smul, dotProduct_smul, smul_eq_mul, vecMulVec_smul,
    smul_vecMulVec, smul_smul]
  congr 1
  ring

/-- `rlseStepF` preserves positive definiteness whenever `0 < lam` and `F.PosDef`. -/
theorem rlseStepF_posDef {m : ℕ} {lam : ℝ} (hlam : 0 < lam) {F : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.PosDef) (dq : Fin m → ℝ) : (rlseStepF lam F dq).PosDef := by
  rw [rlseStepF_eq_inv hlam hF dq]
  exact (posDef_smul_inv_add_vecMulVec hlam hF dq).inv

/-- One-step algebraic identity for the recursive sensitivity matrix update:
`(lam • (S * F⁻¹) + vecMulVec dv dq) * rlseStepF lam F dq = rlseStepS S dv dq (rlseStepF lam F dq)`
whenever `0 < lam` and `F.PosDef`. -/
theorem rlseStepS_eq_mul_rlseStepF {n m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (S : Matrix (Fin n) (Fin m) ℝ) {F : Matrix (Fin m) (Fin m) ℝ} (hF : F.PosDef)
    (dv : Fin n → ℝ) (dq : Fin m → ℝ) :
    (lam • (S * F⁻¹) + vecMulVec dv dq) * rlseStepF lam F dq =
      rlseStepS S dv dq (rlseStepF lam F dq) := by
  set F_next := rlseStepF lam F dq
  have hFnext : F_next.PosDef := rlseStepF_posDef hlam hF dq
  have hFnext_det : IsUnit F_next.det := (isUnit_iff_isUnit_det F_next).mp hFnext.isUnit
  have hFnext_inv : F_next⁻¹ = lam • F⁻¹ + vecMulVec dq dq := by
    change (rlseStepF lam F dq)⁻¹ = _
    rw [rlseStepF_eq_inv hlam hF, nonsing_inv_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (posDef_smul_inv_add_vecMulVec hlam hF dq).isUnit)]
  have hS_step : S = (S * F_next⁻¹) * F_next := by
    rw [Matrix.mul_assoc, nonsing_inv_mul F_next hFnext_det, Matrix.mul_one]
  rw [rlseStepS_def, ← vecMulVec_mul_eq]
  conv_rhs =>
    arg 1
    rw [hS_step, hFnext_inv, Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec_eq]
  rw [← Matrix.add_mul, add_assoc, ← add_vecMulVec, add_sub_cancel]

private theorem rlseFFrom_inv_and_posDef {m : ℕ} (k₀ : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (dq : ℕ → Fin m → ℝ) {Finit : Matrix (Fin m) (Fin m) ℝ} (hF : Finit.PosDef) (j : ℕ) :
    (rlseFFrom k₀ lam dq Finit j).PosDef ∧
      (rlseFFrom k₀ lam dq Finit j)⁻¹ =
        lam ^ j • Finit⁻¹ +
          ∑ l ∈ Icc (k₀ + 1) (k₀ + j), lam ^ (k₀ + j - l) • vecMulVec (dq l) (dq l) := by
  induction j with
  | zero =>
    simp [rlseFFrom_zero, hF]
  | succ j ih =>
    obtain ⟨hFj, hFinv⟩ := ih
    have hFnext : (rlseFFrom k₀ lam dq Finit (j + 1)).PosDef :=
      rlseStepF_posDef hlam hFj (dq (k₀ + j + 1))
    refine ⟨hFnext, ?_⟩
    rw [rlseFFrom_succ, rlseStepF_eq_inv hlam hFj,
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
        (posDef_smul_inv_add_vecMulVec hlam hFj _).isUnit),
      hFinv, smul_add, smul_smul, ← pow_succ',
      show k₀ + (j + 1) = k₀ + j + 1 by omega, sum_Icc_succ_top (by omega),
      Nat.sub_self, pow_zero, one_smul, smul_sum, add_assoc]
    congr 1
    congr 1
    refine sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ k₀ + j := (mem_Icc.mp hl).2
    rw [smul_smul, Nat.succ_sub hle, pow_succ']

private theorem rlseSFrom_eq_tikhonov_from {n m : ℕ} (k₀ : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ) (Sinit : Matrix (Fin n) (Fin m) ℝ)
    {Finit : Matrix (Fin m) (Fin m) ℝ} (hF : Finit.PosDef) (j : ℕ) :
    rlseSFrom k₀ lam dv dq Sinit Finit j =
      (lam ^ j • (Sinit * Finit⁻¹) +
        ∑ l ∈ Icc (k₀ + 1) (k₀ + j), lam ^ (k₀ + j - l) • vecMulVec (dv l) (dq l)) *
          rlseFFrom k₀ lam dq Finit j := by
  induction j with
  | zero =>
    have hFdet : IsUnit Finit.det := (isUnit_iff_isUnit_det Finit).mp hF.isUnit
    simp [Matrix.mul_assoc, nonsing_inv_mul Finit hFdet]
  | succ j ih =>
    set F_j := rlseFFrom k₀ lam dq Finit j
    set F_next := rlseFFrom k₀ lam dq Finit (j + 1)
    set S_j := rlseSFrom k₀ lam dv dq Sinit Finit j
    have hFj : F_j.PosDef := (rlseFFrom_inv_and_posDef k₀ hlam dq hF j).1
    have hFnext : F_next.PosDef := (rlseFFrom_inv_and_posDef k₀ hlam dq hF (j + 1)).1
    have hFnext_det : IsUnit F_next.det := (isUnit_iff_isUnit_det F_next).mp hFnext.isUnit
    have hFj_det : IsUnit F_j.det := (isUnit_iff_isUnit_det F_j).mp hFj.isUnit
    have hFnext_inv :
        F_next⁻¹ = lam • F_j⁻¹ + vecMulVec (dq (k₀ + j + 1)) (dq (k₀ + j + 1)) := by
      change (rlseStepF lam F_j (dq (k₀ + j + 1)))⁻¹ = _
      rw [rlseStepF_eq_inv hlam hFj, nonsing_inv_nonsing_inv _
        ((isUnit_iff_isUnit_det _).mp (posDef_smul_inv_add_vecMulVec hlam hFj _).isUnit)]
    have hS_step : S_j = (S_j * F_next⁻¹) * F_next := by
      rw [Matrix.mul_assoc, nonsing_inv_mul F_next hFnext_det, Matrix.mul_one]
    have hS_prev : S_j * F_j⁻¹ =
        lam ^ j • (Sinit * Finit⁻¹) +
          ∑ l ∈ Icc (k₀ + 1) (k₀ + j), lam ^ (k₀ + j - l) • vecMulVec (dv l) (dq l) := by
      rw [ih, Matrix.mul_assoc, mul_nonsing_inv F_j hFj_det, Matrix.mul_one]
    rw [rlseSFrom_succ]
    change rlseStepS S_j (dv (k₀ + j + 1)) (dq (k₀ + j + 1)) F_next = _
    rw [rlseStepS_def, ← vecMulVec_mul_eq]
    conv_lhs =>
      arg 1
      rw [hS_step, hFnext_inv, Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec_eq, hS_prev]
    rw [← Matrix.add_mul, add_assoc, ← add_vecMulVec, add_sub_cancel, smul_add, smul_smul,
      ← pow_succ', smul_sum, show k₀ + (j + 1) = k₀ + j + 1 by omega,
      sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_smul, add_assoc]
    congr 2
    congr 1
    refine sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ k₀ + j := (mem_Icc.mp hl).2
    rw [smul_smul, Nat.succ_sub hle, pow_succ']

/-- Positive definiteness of all iterates `rlseF lam dq F₀ k` for `0 < lam` and `F₀.PosDef`. -/
theorem rlseF_posDef {m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dq : ℕ → Fin m → ℝ)
    {F₀ : Matrix (Fin m) (Fin m) ℝ} (hF₀ : F₀.PosDef) (k : ℕ) : (rlseF lam dq F₀ k).PosDef :=
  (rlseFFrom_inv_and_posDef 0 hlam dq hF₀ k).1

/-- Exact Tikhonov inverse identity `(rlseF lam dq F₀ k)⁻¹ = lam ^ k • F₀⁻¹ + wlsGram lam dq k`
for `0 < lam` and `F₀.PosDef`. -/
theorem rlseF_eq_inv_tikhonov {m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dq : ℕ → Fin m → ℝ)
    {F₀ : Matrix (Fin m) (Fin m) ℝ} (hF₀ : F₀.PosDef) (k : ℕ) :
    (rlseF lam dq F₀ k)⁻¹ = lam ^ k • F₀⁻¹ + wlsGram lam dq k := by
  simpa [rlseF_def, wlsGram_def] using (rlseFFrom_inv_and_posDef 0 hlam dq hF₀ k).2

/-- Exact Tikhonov formula for `rlseS lam dv dq S₀ F₀ k` when `0 < lam` and `F₀.PosDef`. -/
theorem rlseS_eq_tikhonov {n m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (S₀ : Matrix (Fin n) (Fin m) ℝ) {F₀ : Matrix (Fin m) (Fin m) ℝ}
    (hF₀ : F₀.PosDef) (k : ℕ) :
    rlseS lam dv dq S₀ F₀ k =
      (lam ^ k • (S₀ * F₀⁻¹) + wlsCross lam dv dq k) * rlseF lam dq F₀ k := by
  simpa [rlseS_def, rlseF_def, wlsCross_def] using
    rlseSFrom_eq_tikhonov_from 0 hlam dv dq S₀ hF₀ k

/-- Specialization of `rlseF_eq_inv_tikhonov` to standard initialization `F₀ = 1`. -/
theorem rlseF_one_eq_inv_tikhonov {m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) :
    (rlseF lam dq 1 k)⁻¹ = lam ^ k • (1 : Matrix (Fin m) (Fin m) ℝ) + wlsGram lam dq k := by
  simpa using rlseF_eq_inv_tikhonov hlam dq PosDef.one k

/-- Specialization of `rlseS_eq_tikhonov` to standard initialization `F₀ = 1`. -/
theorem rlseS_one_eq_tikhonov {n m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (S₀ : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    rlseS lam dv dq S₀ 1 k = (lam ^ k • S₀ + wlsCross lam dv dq k) * rlseF lam dq 1 k := by
  simpa using rlseS_eq_tikhonov hlam dv dq S₀ PosDef.one k

/-- Exact covariance agreement: initializing `rlseFFrom` at `k₀` with `(wlsGram lam dq k₀)⁻¹`
(assuming `(wlsGram lam dq k₀).PosDef` and `0 < lam`) produces `(wlsGram lam dq (k₀ + j))⁻¹` for
all `j : ℕ`. -/
theorem rlseFFrom_eq_wlsGram_inv {m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dq : ℕ → Fin m → ℝ)
    (k₀ : ℕ) (hG : (wlsGram lam dq k₀).PosDef) (j : ℕ) :
    rlseFFrom k₀ lam dq (wlsGram lam dq k₀)⁻¹ j = (wlsGram lam dq (k₀ + j))⁻¹ := by
  have hF := rlseFFrom_inv_and_posDef k₀ hlam dq hG.inv j
  have hGdet : IsUnit (wlsGram lam dq k₀).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  have hFdet : IsUnit (rlseFFrom k₀ lam dq (wlsGram lam dq k₀)⁻¹ j).det :=
    (isUnit_iff_isUnit_det _).mp hF.1.isUnit
  have hsum : (rlseFFrom k₀ lam dq (wlsGram lam dq k₀)⁻¹ j)⁻¹ = wlsGram lam dq (k₀ + j) := by
    rw [hF.2, nonsing_inv_nonsing_inv _ hGdet]
    conv_rhs => rw [wlsGram_def, sum_Icc_split]
    rw [wlsGram_def, smul_sum]
    congr 1
    refine sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ k₀ := (mem_Icc.mp hl).2
    rw [smul_smul, ← pow_add, show j + (k₀ - l) = k₀ + j - l by omega]
  rw [← nonsing_inv_nonsing_inv _ hFdet, hsum]

/-- Exact estimator agreement: initializing `rlseSFrom` and `rlseFFrom` at `k₀` with
`wlsEstimate lam dv dq k₀` and `(wlsGram lam dq k₀)⁻¹` (assuming `(wlsGram lam dq k₀).PosDef` and
`0 < lam`) yields `wlsEstimate lam dv dq (k₀ + j)` for all `j : ℕ`. -/
theorem rlseSFrom_eq_wlsEstimate {n m : ℕ} {lam : ℝ} (hlam : 0 < lam) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k₀ : ℕ) (hG : (wlsGram lam dq k₀).PosDef) (j : ℕ) :
    rlseSFrom k₀ lam dv dq (wlsEstimate lam dv dq k₀) (wlsGram lam dq k₀)⁻¹ j =
      wlsEstimate lam dv dq (k₀ + j) := by
  have hGdet : IsUnit (wlsGram lam dq k₀).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [rlseSFrom_eq_tikhonov_from k₀ hlam dv dq _ hG.inv j,
    nonsing_inv_nonsing_inv _ hGdet, wlsEstimate_mul_wlsGram_of_isUnit lam dv dq k₀ hG.isUnit,
    rlseFFrom_eq_wlsGram_inv hlam dq k₀ hG j, wlsEstimate_def]
  congr 1
  conv_rhs => rw [wlsCross_def, sum_Icc_split]
  rw [wlsCross_def, smul_sum]
  congr 1
  refine sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k₀ := (mem_Icc.mp hl).2
  rw [smul_smul, ← pow_add, show j + (k₀ - l) = k₀ + j - l by omega]

end RLSE

end Papers.arxiv_2303_08164
