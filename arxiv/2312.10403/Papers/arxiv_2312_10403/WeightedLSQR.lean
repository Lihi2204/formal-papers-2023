module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Generalizing the SVD of a matrix
   under non-standard inner product and its applications to linear ill-posed problems",
   arXiv:2312.10403, https://arxiv.org/abs/2312.10403. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10403.WeightedGKB
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal

/-!
# Weighted LSQR (Algorithm 2 & Theorem 4.1)

This module formalizes the Weighted LSQR (WLSQR) portion of Section 4 — Algorithm 2 and Theorem
4.1 — of Haibo Li, *Generalizing the SVD of a
matrix under non-standard inner product and its applications to linear ill-posed problems*
(`arXiv:2312.10403v1`), under standard Lean axioms.

## Main declarations

* `WLSQRState`, `wlsqrRec`, `wlsqrIterate`, `wlsqrDirection`, `wlsqrPhiBar`, `wlsqrRhoBar`,
  `wlsqrRho`: Algorithm 2 0-indexed Givens-QR recursion for Weighted LSQR.
* `wlsqrPhiBar_nonneg`, `wlsqrPhiBar_pos`, `injective_mulVec_wgkbBidiag`,
  `wlsqrIterate_eq_wgkbQMat_mulVec_pinv`, `euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar`,
  `euclidNorm_mulVec_wlsqrIterate_anti`, `wlsqr_terminates_at_min_weightedNorm_ls`: Givens QR
  equivalence (`\eqref{x_k}`), residual norm identity `‖A x_k - b‖₂ = φ̄_k`, monotone residual
  decay, and finite termination at `weightedMinNormLS` (Theorem 4.1).

## Formalization Notes

* **Algorithm 2 (`\label{alg2}`, lines 539, 555)**: Line 539 prints `α₁ q₁ = M⁻¹ Aᵀ q₁` instead
  of `p₁`, and line 555 prints `w_{i+1} = v_{i+1} - (θ_{i+1}/ρ_i) w_i` instead of `q_{i+1}`.
-/

namespace Papers.arxiv_2312_10403

open Matrix
open scoped ComplexOrder

public section

private lemma isUnit_det_of_isUnit_wlsqr {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma euclidNorm_mulVec_of_transpose_mul_self_wlsqr {m k : ℕ}
    {P : Matrix (Fin m) (Fin k) ℝ} (hP : Pᵀ * P = 1) (z : Fin k → ℝ) :
    euclidNorm (P *ᵥ z) = euclidNorm z := by
  have dot_comm : ∀ {p q : ℕ} (C : Matrix (Fin p) (Fin q) ℝ) (u : Fin p → ℝ) (v : Fin q → ℝ),
      dotProduct u (C *ᵥ v) = dotProduct v (Cᵀ *ᵥ u) := by
    intro p q C u v
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [euclidNorm_apply, dot_comm, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, dotProduct_comm,
    euclidNorm_apply]

/-! ### 1. Algorithm 2: Weighted LSQR & Theorem 4.1 -/

/-- One step of the 0-indexed Weighted LSQR (WLSQR) state `(x_i, w_i, φ̄_i, ρ̄_i)`,
corresponding to `(x_i, w_{i+1}, φ̄_{i+1}, ρ̄_{i+1})` in Algorithm 2. -/
@[ext] structure WLSQRState (n : ℕ) where
  /-- Current iterate `x_i ∈ ℝⁿ`. -/
  x : Fin n → ℝ
  /-- Current search direction `w_i ∈ ℝⁿ`. -/
  w : Fin n → ℝ
  /-- Current scalar residual norm `φ̄_i`. -/
  phiBar : ℝ
  /-- Current Givens diagonal scalar `ρ̄_i`. -/
  rhoBar : ℝ

/-- Totalized 0-indexed Givens-QR recursion for Algorithm 2 (`\label{alg2}`, lines 540–556). -/
@[expose] noncomputable def wlsqrRec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) : ℕ → WLSQRState n
  | 0 => ⟨0, wgkbQ A M b 0, wgkbBeta A M b 0, wgkbAlpha A M b 0⟩
  | i + 1 =>
    let st := wlsqrRec A M b i
    let betaNext := wgkbBeta A M b (i + 1)
    let alphaNext := wgkbAlpha A M b (i + 1)
    let rho := Real.sqrt (st.rhoBar ^ 2 + betaNext ^ 2)
    let c := st.rhoBar / rho
    let s := betaNext / rho
    let thetaNext := s * alphaNext
    ⟨st.x + ((c * st.phiBar) / rho) • st.w, wgkbQ A M b (i + 1) - (thetaNext / rho) • st.w,
      s * st.phiBar, -c * alphaNext⟩

theorem wlsqrRec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRec A M b i = match i with
      | 0 => ⟨0, wgkbQ A M b 0, wgkbBeta A M b 0, wgkbAlpha A M b 0⟩
      | j + 1 =>
        let st := wlsqrRec A M b j
        let betaNext := wgkbBeta A M b (j + 1); let alphaNext := wgkbAlpha A M b (j + 1)
        let rho := Real.sqrt (st.rhoBar ^ 2 + betaNext ^ 2)
        let c := st.rhoBar / rho; let s := betaNext / rho
        ⟨st.x + ((c * st.phiBar) / rho) • st.w,
          wgkbQ A M b (j + 1) - ((s * alphaNext) / rho) • st.w,
          s * st.phiBar, -c * alphaNext⟩ := by cases i <;> rfl

@[simp] theorem wlsqrRec_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) :
    wlsqrRec A M b 0 = ⟨0, wgkbQ A M b 0, wgkbBeta A M b 0, wgkbAlpha A M b 0⟩ := rfl

@[simp] theorem wlsqrRec_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRec A M b (i + 1) =
      let st := wlsqrRec A M b i
      let betaNext := wgkbBeta A M b (i + 1); let alphaNext := wgkbAlpha A M b (i + 1)
      let rho := Real.sqrt (st.rhoBar ^ 2 + betaNext ^ 2)
      let c := st.rhoBar / rho; let s := betaNext / rho
      ⟨st.x + ((c * st.phiBar) / rho) • st.w,
        wgkbQ A M b (i + 1) - ((s * alphaNext) / rho) • st.w,
        s * st.phiBar, -c * alphaNext⟩ := rfl

/-- The `k`-th WLSQR iterate `x_k ∈ ℝⁿ` (Algorithm 2, line 554). -/
@[expose] noncomputable def wlsqrIterate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Fin n → ℝ := (wlsqrRec A M b k).x
theorem wlsqrIterate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrIterate A M b k = (wlsqrRec A M b k).x := rfl
@[simp] theorem wlsqrIterate_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) (r : Fin n) :
    wlsqrIterate A M b k r = (wlsqrRec A M b k).x r := rfl
@[simp] theorem wlsqrIterate_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) : wlsqrIterate A M b 0 = 0 := rfl

/-- The `i`-th WLSQR search direction `w_i ∈ ℝⁿ`. -/
@[expose] noncomputable def wlsqrDirection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : Fin n → ℝ := (wlsqrRec A M b i).w
theorem wlsqrDirection_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrDirection A M b i = (wlsqrRec A M b i).w := rfl
@[simp] theorem wlsqrDirection_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) (r : Fin n) :
    wlsqrDirection A M b i r = (wlsqrRec A M b i).w r := rfl

/-- The `k`-th WLSQR residual norm scalar `φ̄_k` (Algorithm 2, line 552). -/
@[expose] noncomputable def wlsqrPhiBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : ℝ := (wlsqrRec A M b k).phiBar
theorem wlsqrPhiBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrPhiBar A M b k = (wlsqrRec A M b k).phiBar := rfl
@[simp] theorem wlsqrPhiBar_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrPhiBar A M b k = (wlsqrRec A M b k).phiBar := rfl

/-- The `i`-th WLSQR Givens diagonal scalar `ρ̄_i`. -/
@[expose] noncomputable def wlsqrRhoBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ := (wlsqrRec A M b i).rhoBar
theorem wlsqrRhoBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRhoBar A M b i = (wlsqrRec A M b i).rhoBar := rfl
@[simp] theorem wlsqrRhoBar_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRhoBar A M b i = (wlsqrRec A M b i).rhoBar := rfl

/-- The `i`-th WLSQR Givens diagonal `ρ_i = √(ρ̄_i² + β_{i+1}²)`. -/
@[expose] noncomputable def wlsqrRho {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (wlsqrRhoBar A M b i ^ 2 + wgkbBeta A M b (i + 1) ^ 2)
theorem wlsqrRho_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRho A M b i = Real.sqrt (wlsqrRhoBar A M b i ^ 2 + wgkbBeta A M b (i + 1) ^ 2) := rfl
@[simp] theorem wlsqrRho_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRho A M b i = Real.sqrt (wlsqrRhoBar A M b i ^ 2 + wgkbBeta A M b (i + 1) ^ 2) := rfl

private lemma wlsqrRho_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    0 ≤ wlsqrRho A M b i := Real.sqrt_nonneg _

private lemma wlsqrRho_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrRho A M b i ^ 2 = wlsqrRhoBar A M b i ^ 2 + wgkbBeta A M b (i + 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma wlsqrRho_pos_of_beta_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ)
    (hβ : 0 < wgkbBeta A M b (i + 1)) : 0 < wlsqrRho A M b i :=
  Real.sqrt_pos.mpr (by positivity)

private noncomputable def wlsqrCos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  wlsqrRhoBar A M b i / wlsqrRho A M b i

private noncomputable def wlsqrSin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  wgkbBeta A M b (i + 1) / wlsqrRho A M b i

private noncomputable def wlsqrTheta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => wlsqrSin A M b i * wgkbAlpha A M b (i + 1)

private noncomputable def wlsqrPhi {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : ℝ :=
  wlsqrCos A M b i * wlsqrPhiBar A M b i

private noncomputable def wlsqrR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.upperBidiag (fun i : Fin k ↦ wlsqrRho A M b i.1)
    (fun i : Fin (k - 1) ↦ wlsqrTheta A M b (i.1 + 1))

private noncomputable def wlsqrF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Fin k → ℝ :=
  fun i ↦ wlsqrPhi A M b i.1

private lemma sum_fin_eq_two_terms_wlsqr {k : ℕ} (f : Fin k → ℝ) (c₀ c₁ : Fin k) (hne : c₀ ≠ c₁)
    (hzero : ∀ c : Fin k, c ≠ c₀ → c ≠ c₁ → f c = 0) :
    ∑ c : Fin k, f c = f c₀ + f c₁ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₀)]
  congr 1
  rw [Finset.sum_eq_single c₁]
  · intro c hc hne1; exact hzero c (Finset.mem_erase.mp hc).1 hne1
  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₁⟩) hnot

/-- Nonnegativity of `wlsqrPhiBar A M b k`. -/
theorem wlsqrPhiBar_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    0 ≤ wlsqrPhiBar A M b k := by
  induction k with
  | zero => exact wgkbBeta_nonneg A M b 0
  | succ i ih =>
    rw [wlsqrPhiBar_def, wlsqrRec_succ]; dsimp only
    exact mul_nonneg (div_nonneg (wgkbBeta_nonneg A M b (i + 1)) (wlsqrRho_nonneg A M b i)) ih

/-- Positivity of `wlsqrPhiBar A M b k` whenever `b ≠ 0` and `WGKBNonBreakdown A M b k`. -/
theorem wlsqrPhiBar_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) : 0 < wlsqrPhiBar A M b k := by
  induction k with
  | zero => exact (wgkbBeta_zero_pos_iff A M b).mpr hb
  | succ i ih =>
    rw [wlsqrPhiBar_def, wlsqrRec_succ]; dsimp only
    have hβ : 0 < wgkbBeta A M b (i + 1) :=
      ((wgkbNonBreakdown_iff A M b (i + 1)).mp hnb ⟨i, Nat.lt_succ_self i⟩).2
    exact mul_pos (div_pos hβ (wlsqrRho_pos_of_beta_pos A M b i hβ))
      (ih (hnb.mono (Nat.le_succ i)))

private lemma wlsqr_givens_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ)
    (hρ : 0 < wlsqrRho A M b i) (u v : ℝ) :
    (wlsqrCos A M b i * u + wlsqrSin A M b i * v) ^ 2 +
      (wlsqrSin A M b i * u - wlsqrCos A M b i * v) ^ 2 = u ^ 2 + v ^ 2 := by
  have hcs : wlsqrCos A M b i ^ 2 + wlsqrSin A M b i ^ 2 = 1 := by
    simp only [wlsqrCos, wlsqrSin]
    rw [div_pow, div_pow, ← add_div, ← wlsqrRho_sq, div_self (pow_ne_zero 2 (ne_of_gt hρ))]
  linear_combination (u ^ 2 + v ^ 2) * hcs

private lemma wlsqr_cos_rhoBar_add_sin_beta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ)
    (hρ : 0 < wlsqrRho A M b i) :
    wlsqrCos A M b i * wlsqrRhoBar A M b i + wlsqrSin A M b i * wgkbBeta A M b (i + 1) =
      wlsqrRho A M b i := by
  simp only [wlsqrCos, wlsqrSin]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← wlsqrRho_sq,
    sq, mul_div_cancel_right₀ _ (ne_of_gt hρ)]

private lemma wlsqr_sin_rhoBar_sub_cos_beta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wlsqrSin A M b i * wlsqrRhoBar A M b i - wlsqrCos A M b i * wgkbBeta A M b (i + 1) = 0 := by
  simp only [wlsqrSin, wlsqrCos]; ring

private lemma wlsqr_givens_elim {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ)
    (hρ : 0 < wlsqrRho A M b i) (yr : ℝ) :
    (wlsqrRhoBar A M b i * yr - wlsqrPhiBar A M b i) ^ 2 + (wgkbBeta A M b (i + 1) * yr) ^ 2 =
      (wlsqrRho A M b i * yr - wlsqrPhi A M b i) ^ 2 + wlsqrPhiBar A M b (i + 1) ^ 2 := by
  have hrot := wlsqr_givens_step A M b i hρ
    (wlsqrRhoBar A M b i * yr - wlsqrPhiBar A M b i) (wgkbBeta A M b (i + 1) * yr)
  have hcr := wlsqr_cos_rhoBar_add_sin_beta A M b i hρ
  have hsr := wlsqr_sin_rhoBar_sub_cos_beta A M b i
  have h1 : wlsqrCos A M b i * (wlsqrRhoBar A M b i * yr - wlsqrPhiBar A M b i) +
      wlsqrSin A M b i * (wgkbBeta A M b (i + 1) * yr) =
      wlsqrRho A M b i * yr - wlsqrPhi A M b i := by
    simp only [wlsqrPhi]; linear_combination yr * hcr
  have h2 : wlsqrSin A M b i * (wlsqrRhoBar A M b i * yr - wlsqrPhiBar A M b i) -
      wlsqrCos A M b i * (wgkbBeta A M b (i + 1) * yr) = -wlsqrPhiBar A M b (i + 1) := by
    have hφ : wlsqrPhiBar A M b (i + 1) = wlsqrSin A M b i * wlsqrPhiBar A M b i := rfl
    rw [hφ]; linear_combination yr * hsr
  rw [h1, h2, neg_sq] at hrot; exact hrot.symm

private lemma wlsqr_bidiag_norm_sq_eq_upper {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∀ k : ℕ, (∀ i : Fin k, 0 < wlsqrRho A M b i.1) → ∀ y : Fin k → ℝ,
      dotProduct (wgkbBidiag A M b k *ᵥ y - wgkbBeta A M b 0 • Pi.single 0 1)
        (wgkbBidiag A M b k *ᵥ y - wgkbBeta A M b 0 • Pi.single 0 1) =
      dotProduct (wlsqrR A M b k *ᵥ y - wlsqrF A M b k)
        (wlsqrR A M b k *ᵥ y - wlsqrF A M b k) + wlsqrPhiBar A M b k ^ 2 := by
  have hbidiag_last : ∀ (d : ℕ) (z : Fin (d + 1) → ℝ),
      (wgkbBidiag A M b (d + 1) *ᵥ z -
        wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (d + 2) → ℝ)) (Fin.last (d + 1)) =
        wgkbBeta A M b (d + 1) * z (Fin.last d) := by
    intro d z
    change (∑ c : Fin (d + 1), wgkbBidiag A M b (d + 1) (Fin.last (d + 1)) c * z c) -
      wgkbBeta A M b 0 * (Pi.single 0 1 : Fin (d + 2) → ℝ) (Fin.last (d + 1)) = _
    have hne0 : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := Fin.ne_of_gt (Nat.succ_pos d)
    rw [Pi.single_eq_of_ne hne0, mul_zero, sub_zero, Finset.sum_eq_single (Fin.last d)]
    · simp [wgkbBidiag_apply]
    · intro c _ hc
      have hcd : c.1 ≠ d := fun h ↦ hc (Fin.ext h)
      simp only [wgkbBidiag_apply, Fin.val_last, show d + 1 ≠ c.1 by omega,
        show d + 1 ≠ c.1 + 1 by omega, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hupper_last : ∀ (d : ℕ) (z : Fin (d + 1) → ℝ),
      (wlsqrR A M b (d + 1) *ᵥ z - wlsqrF A M b (d + 1)) (Fin.last d) =
        wlsqrRho A M b d * z (Fin.last d) - wlsqrPhi A M b d := by
    intro d z
    change (∑ c : Fin (d + 1), wlsqrR A M b (d + 1) (Fin.last d) c * z c) -
      wlsqrF A M b (d + 1) (Fin.last d) = _
    rw [Finset.sum_eq_single (Fin.last d)]
    · simp [wlsqrR, wlsqrF]
    · intro c _ hc
      have hcd : c.1 ≠ d := fun h ↦ hc (Fin.ext h)
      rw [wlsqrR, Matrix.upperBidiag_def, Matrix.of_apply]
      simp [show d ≠ c.1 by omega, show d + 1 ≠ c.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  intro k
  induction k with
  | zero =>
    intro _ y
    have h0 : (wgkbBidiag A M b 0 *ᵥ y - wgkbBeta A M b 0 • Pi.single 0 1) =
        fun _ : Fin 1 ↦ -wlsqrPhiBar A M b 0 := by
      ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rw [h0]
    simp [dotProduct, sq]
  | succ r ih =>
    intro hρ y
    let y0 : Fin r → ℝ := fun i ↦ y i.castSucc
    let yr : ℝ := y (Fin.last r)
    have hρ_r : ∀ i : Fin r, 0 < wlsqrRho A M b i.1 := fun i ↦ hρ i.castSucc
    have hρ_last : 0 < wlsqrRho A M b r := hρ (Fin.last r)
    have hih := ih hρ_r y0
    simp only [dotProduct, ← sq] at hih ⊢
    rw [Fin.sum_univ_castSucc] at hih
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hB_init : ∀ i : Fin r,
        (wgkbBidiag A M b (r + 1) *ᵥ y -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (r + 2) → ℝ)) i.castSucc.castSucc =
        (wgkbBidiag A M b r *ᵥ y0 -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (r + 1) → ℝ)) i.castSucc := by
      intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.mulVec,
        dotProduct, wgkbBidiag_apply, Fin.val_castSucc, Fin.ext_iff, Fin.val_zero]
      congr 1; rw [Fin.sum_univ_castSucc]
      simp [show i.1 ≠ r by omega, show i.1 ≠ r + 1 by omega]; rfl
    have hB_mid :
        (wgkbBidiag A M b (r + 1) *ᵥ y -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (r + 2) → ℝ)) (Fin.last r).castSucc =
        (wgkbBidiag A M b r *ᵥ y0 -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (r + 1) → ℝ)) (Fin.last r) +
          wgkbAlpha A M b r * yr := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.mulVec,
        dotProduct, wgkbBidiag_apply, Fin.val_castSucc, Fin.ext_iff, Fin.val_zero]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, ↓reduceIte, y0, yr]; ring
    have hB_end := hbidiag_last r y
    have hsum_B_init :
        (∑ i : Fin r, (wgkbBidiag A M b (r + 1) *ᵥ y -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (r + 2) → ℝ)) i.castSucc.castSucc ^ 2) =
        ∑ i : Fin r, (wgkbBidiag A M b r *ᵥ y0 -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin (r + 1) → ℝ)) i.castSucc ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hB_init i]
    rw [hsum_B_init, hB_mid, hB_end]
    rcases r with _ | d
    · have hz0 : (wgkbBidiag A M b 0 *ᵥ y0 -
          wgkbBeta A M b 0 • (Pi.single (Fin.last 0) 1 : Fin 1 → ℝ)) (Fin.last 0) =
          -wlsqrPhiBar A M b 0 := by simp [Matrix.mulVec, dotProduct]
      have hz0' : (wgkbBidiag A M b 0 *ᵥ y0 -
          wgkbBeta A M b 0 • (Pi.single 0 1 : Fin 1 → ℝ)) (Fin.last 0) =
          -wlsqrPhiBar A M b 0 := by simp [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_one]
      have h0_last : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0_last, hupper_last 0 y]
      have helim := wlsqr_givens_elim A M b 0 hρ_last yr
      have hρ0_eq : wlsqrRhoBar A M b 0 = wgkbAlpha A M b 0 := rfl
      rw [hρ0_eq] at helim
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hih ⊢
      rw [hz0]; rw [hz0'] at hih; linarith
    · rw [Fin.sum_univ_castSucc] at hih
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hR_init : ∀ i : Fin d,
          (wlsqrR A M b (d + 1 + 1) *ᵥ y - wlsqrF A M b (d + 1 + 1)) i.castSucc.castSucc =
          (wlsqrR A M b (d + 1) *ᵥ y0 - wlsqrF A M b (d + 1)) i.castSucc := by
        intro i
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, wlsqrR, wlsqrF,
          Matrix.upperBidiag_def, Matrix.of_apply, Fin.val_castSucc]
        congr 1; rw [Fin.sum_univ_castSucc]
        simp [Fin.val_last, Fin.val_castSucc, show i.1 ≠ d by omega, show i.1 ≠ d + 1 by omega]
        rfl
      have hR_mid :
          (wlsqrR A M b (d + 1 + 1) *ᵥ y - wlsqrF A M b (d + 1 + 1)) (Fin.last d).castSucc =
          wlsqrRho A M b d * y0 (Fin.last d) + wlsqrTheta A M b (d + 1) * yr -
            wlsqrPhi A M b d := by
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, wlsqrR, wlsqrF,
          Matrix.upperBidiag_def, Matrix.of_apply, Fin.val_castSucc]
        rw [Fin.sum_univ_castSucc]
        have hsum_d : (∑ x : Fin (d + 1),
            (if (Fin.last d).1 = x.1 then wlsqrRho A M b (Fin.last d).1
              else if h : (Fin.last d).1 + 1 = x.1 then
                wlsqrTheta A M b ((Fin.last d).1 + 1) else 0) * y x.castSucc) =
            wlsqrRho A M b d * y0 (Fin.last d) := by
          rw [Finset.sum_eq_single (Fin.last d)]
          · simp [y0]
          · intro c _ hc
            have hcd : c.1 ≠ d := fun h ↦ hc (Fin.ext h)
            simp [show d ≠ c.1 by omega, show d + 1 ≠ c.1 by omega]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp only [Fin.val_last, Fin.val_castSucc] at hsum_d ⊢
        rw [hsum_d, ite_eq_right_iff.mpr (by omega)]
        simp only [↓reduceDIte]; rfl
      have hsum_R_init :
          (∑ i : Fin d, (wlsqrR A M b (d + 1 + 1) *ᵥ y - wlsqrF A M b (d + 1 + 1))
            i.castSucc.castSucc ^ 2) =
          ∑ i : Fin d, (wlsqrR A M b (d + 1) *ᵥ y0 - wlsqrF A M b (d + 1)) i.castSucc ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hR_init i]
      rw [hsum_R_init, hR_mid, hupper_last (d + 1) y]
      have hR_prev := hupper_last d y0
      have hB_prev := hbidiag_last d y0
      have hρ_d : 0 < wlsqrRho A M b d := hρ (Fin.last d).castSucc
      have helim1 := wlsqr_givens_elim A M b (d + 1) hρ_last yr
      have helim3 := wlsqr_givens_elim A M b d hρ_d (y0 (Fin.last d))
      have hrot2 := wlsqr_givens_step A M b d hρ_d
        (wlsqrRhoBar A M b d * y0 (Fin.last d) - wlsqrPhiBar A M b d)
        (wgkbBeta A M b (d + 1) * y0 (Fin.last d) + wgkbAlpha A M b (d + 1) * yr)
      have h2a : wlsqrCos A M b d *
          (wlsqrRhoBar A M b d * y0 (Fin.last d) - wlsqrPhiBar A M b d) +
          wlsqrSin A M b d *
            (wgkbBeta A M b (d + 1) * y0 (Fin.last d) + wgkbAlpha A M b (d + 1) * yr) =
          wlsqrRho A M b d * y0 (Fin.last d) + wlsqrTheta A M b (d + 1) * yr -
            wlsqrPhi A M b d := by
        have hcr := wlsqr_cos_rhoBar_add_sin_beta A M b d hρ_d
        have hθ : wlsqrTheta A M b (d + 1) = wlsqrSin A M b d * wgkbAlpha A M b (d + 1) := rfl
        simp only [wlsqrPhi]; rw [hθ]; linear_combination y0 (Fin.last d) * hcr
      have h2b : wlsqrSin A M b d *
          (wlsqrRhoBar A M b d * y0 (Fin.last d) - wlsqrPhiBar A M b d) -
          wlsqrCos A M b d *
            (wgkbBeta A M b (d + 1) * y0 (Fin.last d) + wgkbAlpha A M b (d + 1) * yr) =
          wlsqrRhoBar A M b (d + 1) * yr - wlsqrPhiBar A M b (d + 1) := by
        have hsr := wlsqr_sin_rhoBar_sub_cos_beta A M b d
        have hρb : wlsqrRhoBar A M b (d + 1) = -wlsqrCos A M b d * wgkbAlpha A M b (d + 1) := rfl
        have hφ1 : wlsqrPhiBar A M b (d + 1) = wlsqrSin A M b d * wlsqrPhiBar A M b d := rfl
        rw [hρb, hφ1]; linear_combination y0 (Fin.last d) * hsr
      rw [h2a, h2b] at hrot2
      rw [Fin.sum_univ_castSucc, hR_prev, hB_prev] at hih
      rw [hB_prev]
      simp only [yr] at *
      linarith

private noncomputable def wlsqrWMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ wlsqrDirection A M b j.1 r

private noncomputable def wlsqrD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.upperBidiag (fun _ ↦ 1)
    (fun i : Fin (k - 1) ↦ wlsqrTheta A M b (i.1 + 1) / wlsqrRho A M b i.1)

private lemma isUnit_wlsqrD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    IsUnit (wlsqrD A M b k) := by
  rw [Matrix.isUnit_iff_isUnit_det, wlsqrD, Matrix.det_upperBidiag, Finset.prod_const_one]
  exact isUnit_one

private lemma wlsqrWMat_mul_wlsqrD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrWMat A M b k * wlsqrD A M b k = wgkbQMat A M b k := by
  ext r j
  rw [Matrix.mul_apply]
  simp only [wlsqrWMat, wlsqrD, Matrix.of_apply, Matrix.upperBidiag_def, wgkbQMat_apply]
  cases h : j.1 with
  | zero =>
    have hk_pos : 0 < k := by have := j.2; omega
    let z0 : Fin k := ⟨0, hk_pos⟩
    have hj0 : j = z0 := Fin.ext h
    subst hj0
    rw [Finset.sum_eq_single z0]
    · simp [z0]
    · intro c _ hc
      have hc0 : c.1 ≠ 0 := fun h0 ↦ hc (Fin.ext h0)
      simp [hc0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ i =>
    have hi_lt : i < k := by have := j.2; omega
    let c0 : Fin k := ⟨i, hi_lt⟩
    let c1 : Fin k := ⟨i + 1, by omega⟩
    have hc0_val : c0.1 = i := rfl
    have hc1_val : c1.1 = i + 1 := rfl
    rw [sum_fin_eq_two_terms_wlsqr _ c0 c1 (Fin.ne_of_lt (by simp [c0, c1]))
      (fun c hc0 hc1 ↦ by
        have hci0 : c.1 ≠ i := fun h0 ↦ hc0 (Fin.ext h0)
        have hci1 : c.1 ≠ i + 1 := fun h0 ↦ hc1 (Fin.ext h0)
        simp only [hci1, show c.1 + 1 ≠ i + 1 by omega, ↓reduceIte, ↓reduceDIte, mul_zero])]
    simp only [hc0_val, hc1_val, show i ≠ i + 1 by omega, ↓reduceDIte, ↓reduceIte, mul_one]
    have hw : wlsqrDirection A M b (i + 1) r =
        wgkbQ A M b (i + 1) r - (wlsqrTheta A M b (i + 1) / wlsqrRho A M b i) *
          wlsqrDirection A M b i r := rfl
    rw [hw]; ring

private lemma wlsqrIterate_eq_wlsqrWMat_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrIterate A M b k =
      wlsqrWMat A M b k *ᵥ (fun i : Fin k ↦ wlsqrPhi A M b i.1 / wlsqrRho A M b i.1) := by
  induction k with
  | zero =>
    ext r; simp only [wlsqrIterate_zero, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ i ih =>
    have hx : wlsqrIterate A M b (i + 1) =
        wlsqrIterate A M b i + (wlsqrPhi A M b i / wlsqrRho A M b i) • wlsqrDirection A M b i :=
      rfl
    rw [hx, ih]; ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      wlsqrWMat, Matrix.of_apply]
    rw [Fin.sum_univ_castSucc, mul_comm (wlsqrPhi A M b i / wlsqrRho A M b i)]; rfl

private lemma wlsqrR_eq_diagonal_mul_wlsqrD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {k : ℕ}
    (hρ : ∀ i : Fin k, 0 < wlsqrRho A M b i.1) :
    wlsqrR A M b k = Matrix.diagonal (fun i : Fin k ↦ wlsqrRho A M b i.1) * wlsqrD A M b k := by
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [wlsqrR, wlsqrD, Matrix.upperBidiag_def, Matrix.of_apply]
  split_ifs with h1 h2
  · ring
  · rw [mul_div_cancel₀ _ (ne_of_gt (hρ i))]
  · ring

private lemma wlsqr_exists_upper_sol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {k : ℕ}
    (hρ : ∀ i : Fin k, 0 < wlsqrRho A M b i.1) :
    ∃ yk : Fin k → ℝ,
      wlsqrIterate A M b k = wgkbQMat A M b k *ᵥ yk ∧
      wlsqrR A M b k *ᵥ yk = wlsqrF A M b k := by
  let D := wlsqrD A M b k
  let d : Fin k → ℝ := fun i ↦ wlsqrPhi A M b i.1 / wlsqrRho A M b i.1
  have hD_mul : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D (isUnit_det_of_isUnit_wlsqr (isUnit_wlsqrD A M b k))
  refine ⟨D⁻¹ *ᵥ d, ?_, ?_⟩
  · rw [wlsqrIterate_eq_wlsqrWMat_mulVec, ← wlsqrWMat_mul_wlsqrD]
    dsimp [D, d]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hD_mul, Matrix.mul_one]
  · rw [wlsqrR_eq_diagonal_mul_wlsqrD A M b hρ]
    dsimp [D, d]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hD_mul, Matrix.mul_one]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, wlsqrF]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      exact mul_div_cancel₀ _ (ne_of_gt (hρ i))
    · intro c _ hc; simp [Ne.symm hc]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma wlsqrIterate_eq_wgkbQMat_mulVec_pinv_of_rho_pos {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {k : ℕ}
    (hρ : ∀ i : Fin k, 0 < wlsqrRho A M b i.1)
    (hinj : Function.Injective (wgkbBidiag A M b k).mulVec) :
    wlsqrIterate A M b k =
      wgkbQMat A M b k *ᵥ
        ((wgkbBidiag A M b k).pinv *ᵥ (wgkbBeta A M b 0 • Pi.single 0 1)) := by
  obtain ⟨yk, hxk, hRyk⟩ := wlsqr_exists_upper_sol A M b hρ
  let rhs : Fin (k + 1) → ℝ := wgkbBeta A M b 0 • Pi.single 0 1
  have hls_yk : Matrix.IsLeastSquaresSol (wgkbBidiag A M b k)
      (WithLp.toLp 2 rhs) (WithLp.toLp 2 yk) := by
    rw [Matrix.isLeastSquaresSol_iff]
    intro z
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hnorm_eq : ∀ w : Fin k → ℝ,
        ‖(wgkbBidiag A M b k).toEuclideanLin (WithLp.toLp 2 w) - WithLp.toLp 2 rhs‖ ^ 2 =
          dotProduct (wgkbBidiag A M b k *ᵥ w - rhs) (wgkbBidiag A M b k *ᵥ w - rhs) := by
      intro w; rw [← euclidNorm_eq_norm_toLp, euclidNorm_sq]; rfl
    rw [hnorm_eq yk, hnorm_eq z.ofLp,
      wlsqr_bidiag_norm_sq_eq_upper A M b k hρ yk,
      wlsqr_bidiag_norm_sq_eq_upper A M b k hρ z.ofLp,
      hRyk, sub_self, dotProduct_zero, zero_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hls_pinv := Matrix.isLeastSquaresSol_pinv (wgkbBidiag A M b k) (WithLp.toLp 2 rhs)
  have heq_toLp := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls_yk).trans
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls_pinv).symm
  have hmulVec_eq : (wgkbBidiag A M b k) *ᵥ yk =
      (wgkbBidiag A M b k) *ᵥ ((wgkbBidiag A M b k).pinv *ᵥ rhs) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg (WithLp.ofLp (p := 2)) heq_toLp
  rw [hxk, hinj hmulVec_eq]

private lemma injective_mulVec_wgkbBidiag_of_nb_and_rho_last {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (hnb_prev : ∀ i : Fin k, i.1 + 1 < k → 0 < wgkbAlpha A M b i.1)
    (hρ_last : 0 < k → 0 < wlsqrRho A M b (k - 1)) :
    Function.Injective (wgkbBidiag A M b k).mulVec := by
  intro y₁ y₂ hy
  suffices hy0 : y₁ - y₂ = 0 from sub_eq_zero.mp hy0
  have hker : wgkbBidiag A M b k *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
  ext j; rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have h0 := congrFun hker ⟨0, Nat.succ_pos k⟩
    simp only [Matrix.mulVec, dotProduct, wgkbBidiag_apply, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single (⟨0, hj⟩ : Fin k)] at h0
    · simp only [↓reduceIte] at h0
      by_cases hk1 : 1 < k
      · exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hnb_prev ⟨0, hj⟩ hk1))
      · have hk_eq : k = 1 := by omega
        have hρ0 : 0 < wlsqrRho A M b 0 := by simpa [hk_eq] using hρ_last hj
        by_cases hβ1 : 0 < wgkbBeta A M b 1
        · have h1 := congrFun hker ⟨1, Nat.succ_lt_succ hj⟩
          simp only [Matrix.mulVec, dotProduct, wgkbBidiag_apply, Pi.zero_apply] at h1
          rw [Finset.sum_eq_single (⟨0, hj⟩ : Fin k)] at h1
          · simp only [↓reduceIte] at h1
            exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hβ1)
          · intro c _ hc; have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
            simp [show 1 ≠ c.1 by omega, show c.1 ≠ 0 by omega]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hβ0 : wgkbBeta A M b 1 = 0 := le_antisymm (not_lt.mp hβ1) (wgkbBeta_nonneg A M b 1)
          have hα0 : wgkbAlpha A M b 0 ≠ 0 := by
            intro hα; apply ne_of_gt hρ0
            have hρb0 : wlsqrRhoBar A M b 0 = 0 := hα
            rw [wlsqrRho_apply, hρb0, hβ0]; simp
          exact (mul_eq_zero.mp h0).resolve_left hα0
    · intro c _ hc; have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h); simp [Ne.symm hc0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ i ih =>
    have hi_lt : i < k := Nat.lt_of_succ_lt hj
    have hyi : (y₁ - y₂) ⟨i, hi_lt⟩ = 0 := ih hi_lt
    have hi1 := congrFun hker ⟨i + 1, Nat.lt_succ_of_lt hj⟩
    simp only [Matrix.mulVec, dotProduct, wgkbBidiag_apply, Pi.zero_apply] at hi1
    let c0 : Fin k := ⟨i, hi_lt⟩
    let c1 : Fin k := ⟨i + 1, hj⟩
    rw [sum_fin_eq_two_terms_wlsqr _ c0 c1 (Fin.ne_of_lt (by simp [c0, c1]))
      (fun c hc0 hc1 ↦ by
        have hci0 : c.1 ≠ i := fun h ↦ hc0 (Fin.ext h)
        have hci1 : c.1 ≠ i + 1 := fun h ↦ hc1 (Fin.ext h)
        simp [show i + 1 ≠ c.1 by omega, show i ≠ c.1 by omega])] at hi1
    have h1a : i + 1 = c1.1 := rfl
    have h0c : c1.1 = c0.1 + 1 := rfl
    simp only [h1a, h0c, ↓reduceIte] at hi1
    rw [hyi, mul_zero, zero_add] at hi1
    by_cases hik : i + 1 + 1 < k
    · exact (mul_eq_zero.mp hi1).resolve_left (ne_of_gt (hnb_prev c1 hik))
    · have hik_eq : i + 1 = k - 1 := by omega
      have hρ_last' : 0 < wlsqrRho A M b (k - 1) := hρ_last (Nat.zero_lt_of_lt hj)
      by_cases hβk : 0 < wgkbBeta A M b k
      · have hlast := congrFun hker ⟨k, Nat.lt_succ_self k⟩
        simp only [Matrix.mulVec, dotProduct, wgkbBidiag_apply, Pi.zero_apply] at hlast
        rw [Finset.sum_eq_single c1] at hlast
        · have hc1k : k = c1.1 + 1 := by dsimp [c1]; omega
          simp only [hc1k, Nat.add_eq_left, one_ne_zero, ↓reduceIte] at hlast
          have hβk' : 0 < wgkbBeta A M b (c1.1 + 1) := by rwa [← hc1k]
          exact (mul_eq_zero.mp hlast).resolve_left (ne_of_gt hβk')
        · intro c _ hc; have hck : c.1 ≠ i + 1 := fun h ↦ hc (Fin.ext h)
          simp [show k ≠ c.1 by omega, show k ≠ c.1 + 1 by omega]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hβ0 : wgkbBeta A M b k = 0 := le_antisymm (not_lt.mp hβk) (wgkbBeta_nonneg A M b k)
        have hρb_ne : wlsqrRhoBar A M b (k - 1) ≠ 0 := by
          intro h0; apply ne_of_gt hρ_last'
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)
          rw [wlsqrRho_apply, h0, hk_eq, hβ0]; simp
        have hαc1 : wgkbAlpha A M b c1.1 ≠ 0 := by
          have hk1 : k - 1 = i + 1 := hik_eq.symm
          rw [hk1] at hρb_ne
          intro hα0; apply hρb_ne
          change -(wlsqrRhoBar A M b i / wlsqrRho A M b i) * wgkbAlpha A M b (i + 1) = 0
          rw [hα0, mul_zero]
        exact (mul_eq_zero.mp hi1).resolve_left hαc1

/-- **Full column rank of `B_k`**: under `WGKBNonBreakdown A M b k`, `(wgkbBidiag A M b k).mulVec`
is injective (Section 4, line 515). -/
theorem injective_mulVec_wgkbBidiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    Function.Injective (wgkbBidiag A M b k).mulVec :=
  injective_mulVec_wgkbBidiag_of_nb_and_rho_last A M b k
    (fun i _ ↦ ((wgkbNonBreakdown_iff A M b k).mp hnb i).1) fun hk ↦ by
    have hlt : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
    have hβ : 0 < wgkbBeta A M b (k - 1 + 1) := by
      have hb := ((wgkbNonBreakdown_iff A M b k).mp hnb ⟨k - 1, hlt⟩).2
      simpa [Nat.sub_add_cancel hk] using hb
    exact wlsqrRho_pos_of_beta_pos A M b (k - 1) hβ

/-- **Givens QR equivalence of Algorithm 2 (`\label{alg2}`, Eq. `\eqref{x_k}`)**:
under `WGKBNonBreakdown A M b k`, the `k`-th WLSQR iterate equals `Q_k (B_k^† (β_0 e_0))`. -/
theorem wlsqrIterate_eq_wgkbQMat_mulVec_pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    wlsqrIterate A M b k =
      wgkbQMat A M b k *ᵥ
        ((wgkbBidiag A M b k).pinv *ᵥ (wgkbBeta A M b 0 • Pi.single 0 1)) :=
  wlsqrIterate_eq_wgkbQMat_mulVec_pinv_of_rho_pos A M b
    (fun i ↦ wlsqrRho_pos_of_beta_pos A M b i.1 ((wgkbNonBreakdown_iff A M b k).mp hnb i).2)
    (injective_mulVec_wgkbBidiag A M b hnb)

private lemma mulVec_wlsqrIterate_sub_eq_wgkbPMat_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (y : Fin k → ℝ) (hx : wlsqrIterate A M b k = wgkbQMat A M b k *ᵥ y) :
    A *ᵥ wlsqrIterate A M b k - b =
      wgkbPMat A M b (k + 1) *ᵥ (wgkbBidiag A M b k *ᵥ y - wgkbBeta A M b 0 • Pi.single 0 1) := by
  have hb_eq : b = wgkbPMat A M b (k + 1) *ᵥ (wgkbBeta A M b 0 • Pi.single 0 1) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      wgkbPMat_apply]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [Fin.val_zero, ↓reduceIte, mul_one]
      simpa [mul_comm] using (congrFun (wgkbBeta_zero_smul_wgkbP_zero A M b) r).symm
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hx]
  conv_lhs => arg 2; rw [hb_eq]
  rw [Matrix.mulVec_mulVec, mul_wgkbQMat_eq_wgkbPMat_mul_bidiag,
    ← Matrix.mulVec_mulVec y (wgkbPMat A M b (k + 1)) (wgkbBidiag A M b k), ← Matrix.mulVec_sub]

/-- **WLSQR residual norm identity**: under `M.PosDef`, `b ≠ 0`, and `WGKBNonBreakdown A M b k`,
`‖A x_k - b‖₂ = φ̄_k`. -/
theorem euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    euclidNorm (A *ᵥ wlsqrIterate A M b k - b) = wlsqrPhiBar A M b k := by
  have hρ : ∀ i : Fin k, 0 < wlsqrRho A M b i.1 :=
    fun i ↦ wlsqrRho_pos_of_beta_pos A M b i.1 ((wgkbNonBreakdown_iff A M b k).mp hnb i).2
  obtain ⟨yk, hxk, hRyk⟩ := wlsqr_exists_upper_sol A M b hρ
  rw [mulVec_wlsqrIterate_sub_eq_wgkbPMat_mulVec A M b k yk hxk,
    euclidNorm_mulVec_of_transpose_mul_self_wlsqr (wgkbPMat_transpose_mul_self hM A hb hnb),
    euclidNorm_apply, wlsqr_bidiag_norm_sq_eq_upper A M b k hρ yk, hRyk, sub_self,
    dotProduct_zero, zero_add, Real.sqrt_sq (wlsqrPhiBar_nonneg A M b k)]

/-- **Monotone residual decay of WLSQR**: for `k₁ ≤ k₂` before breakdown,
`‖A x_{k₂} - b‖₂ ≤ ‖A x_{k₁} - b‖₂`. -/
theorem euclidNorm_mulVec_wlsqrIterate_anti {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hnb : WGKBNonBreakdown A M b k₂) :
    euclidNorm (A *ᵥ wlsqrIterate A M b k₂ - b) ≤
      euclidNorm (A *ᵥ wlsqrIterate A M b k₁ - b) := by
  rw [euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar hM A hb hnb,
    euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar hM A hb (hnb.mono hk)]
  induction hk with
  | refl => exact le_rfl
  | @step j hle ih =>
    refine le_trans ?_ (ih (hnb.mono (Nat.le_succ j)))
    rw [wlsqrPhiBar_def, wlsqrRec_succ]; dsimp only
    have hβ : 0 < wgkbBeta A M b (j + 1) :=
      ((wgkbNonBreakdown_iff A M b j.succ).mp hnb ⟨j, Nat.lt_succ_self j⟩).2
    have hρ : 0 < wlsqrRho A M b j := wlsqrRho_pos_of_beta_pos A M b j hβ
    have hs_le : wgkbBeta A M b (j + 1) / wlsqrRho A M b j ≤ 1 := by
      rw [div_le_one hρ]
      exact (sq_le_sq₀ (le_of_lt hβ) (le_of_lt hρ)).mp
        (by rw [wlsqrRho_sq]; exact le_add_of_nonneg_left (sq_nonneg _))
    exact mul_le_of_le_one_left (wlsqrPhiBar_nonneg A M b j) hs_le

private lemma wgkbQ_mem_range_inv_mul_transpose_wlsqr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) :
    wgkbQ A M b i ∈ LinearMap.range (Matrix.mulVecLin (M⁻¹ * Aᵀ)) := by
  induction i with
  | zero =>
    rw [wgkbQ_def, wgkbRec_zero]; dsimp only
    by_cases ha : weightedNorm M ((M⁻¹ * Aᵀ) *ᵥ
        (if euclidNorm b = 0 then 0 else (euclidNorm b)⁻¹ • b)) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]; exact Submodule.zero_mem _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  | succ i ih =>
    rw [wgkbQ_def, wgkbRec_succ]; dsimp only
    set pN := if euclidNorm (A *ᵥ (wgkbRec A M b i).q - (wgkbRec A M b i).alpha •
        (wgkbRec A M b i).p) = 0 then 0 else
      (euclidNorm (A *ᵥ (wgkbRec A M b i).q - (wgkbRec A M b i).alpha •
        (wgkbRec A M b i).p))⁻¹ • (A *ᵥ (wgkbRec A M b i).q -
        (wgkbRec A M b i).alpha • (wgkbRec A M b i).p)
    set bN := euclidNorm (A *ᵥ (wgkbRec A M b i).q - (wgkbRec A M b i).alpha •
      (wgkbRec A M b i).p)
    by_cases ha : weightedNorm M ((M⁻¹ * Aᵀ) *ᵥ pN - bN • (wgkbRec A M b i).q) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]; exact Submodule.zero_mem _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨_, rfl⟩ (Submodule.smul_mem _ _ ih))

private lemma wlsqr_rhoBar_ne_zero_of_nonBreakdown {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∀ k : ℕ, WGKBNonBreakdown A M b k → 0 < wgkbAlpha A M b k → wlsqrRhoBar A M b k ≠ 0
  | 0, _, hα0 => ne_of_gt hα0
  | i + 1, hnb, hα1 => by
    have hρbar_i := wlsqr_rhoBar_ne_zero_of_nonBreakdown A M b i (hnb.mono (Nat.le_succ i))
      ((wgkbNonBreakdown_iff A M b (i + 1)).mp hnb ⟨i, Nat.lt_succ_self i⟩).1
    have hρ_i := wlsqrRho_pos_of_beta_pos A M b i
      ((wgkbNonBreakdown_iff A M b (i + 1)).mp hnb ⟨i, Nat.lt_succ_self i⟩).2
    change -(wlsqrRhoBar A M b i / wlsqrRho A M b i) * wgkbAlpha A M b (i + 1) ≠ 0
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hρbar_i (ne_of_gt hρ_i))) (ne_of_gt hα1)

private lemma transpose_mulVec_sub_eq_zero_of_iterate_eq_pinv {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (r : ℕ) (hterm : wgkbAlpha A M b (r + 1) * wgkbBeta A M b (r + 1) = 0)
    (hx : wlsqrIterate A M b (r + 1) =
      wgkbQMat A M b (r + 1) *ᵥ
        ((wgkbBidiag A M b (r + 1)).pinv *ᵥ (wgkbBeta A M b 0 • Pi.single 0 1))) :
    Aᵀ *ᵥ (A *ᵥ wlsqrIterate A M b (r + 1) - b) = 0 := by
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_det_of_isUnit_wlsqr hM.isUnit)
  let B := wgkbBidiag A M b (r + 1)
  let rhs : Fin (r + 1 + 1) → ℝ := wgkbBeta A M b 0 • Pi.single 0 1
  let y : Fin (r + 1) → ℝ := B.pinv *ᵥ rhs
  let z : Fin (r + 1 + 1) → ℝ := B *ᵥ y - rhs
  rw [mulVec_wlsqrIterate_sub_eq_wgkbPMat_mulVec A M b (r + 1) y hx]
  have hAt : Aᵀ = M * (M⁻¹ * Aᵀ) := by
    rw [← Matrix.mul_assoc M M⁻¹ Aᵀ, hM_mul_inv, Matrix.one_mul]
  rw [hAt, ← Matrix.mulVec_mulVec (wgkbPMat A M b (r + 1 + 1) *ᵥ z) M (M⁻¹ * Aᵀ),
    Matrix.mulVec_mulVec z (M⁻¹ * Aᵀ) (wgkbPMat A M b (r + 1 + 1)),
    inv_mul_transpose_mul_wgkbPMat_eq hM, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec z (wgkbQMat A M b (r + 1)) Bᵀ]
  have hnorm : Bᵀ *ᵥ z = 0 := by
    dsimp [z, y]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hpinv := Matrix.conjTranspose_mul_self_mulVec_pinv B rhs
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hpinv
    rw [hpinv, sub_self]
  have hz_last : z (Fin.last (r + 1)) = wgkbBeta A M b (r + 1) * y (Fin.last r) := by
    dsimp [z, rhs, B]
    change (∑ c : Fin (r + 1), wgkbBidiag A M b (r + 1) (Fin.last (r + 1)) c * y c) -
      wgkbBeta A M b 0 * (Pi.single 0 1 : Fin (r + 2) → ℝ) (Fin.last (r + 1)) = _
    have hne0 : (Fin.last (r + 1) : Fin (r + 2)) ≠ 0 := Fin.ne_of_gt (Nat.succ_pos r)
    rw [Pi.single_eq_of_ne hne0, mul_zero, sub_zero, Finset.sum_eq_single (Fin.last r)]
    · simp [wgkbBidiag_apply]
    · intro c _ hc; have hcr : c.1 ≠ r := fun h ↦ hc (Fin.ext h)
      simp [wgkbBidiag_apply, show r + 1 ≠ c.1 by omega, hcr.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hv1 : Matrix.vecMulVec (wgkbAlpha A M b (r + 1) • wgkbQ A M b (r + 1))
      (Pi.single (Fin.last (r + 1)) 1) *ᵥ z =
      (wgkbAlpha A M b (r + 1) * z (Fin.last (r + 1))) • wgkbQ A M b (r + 1) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · simp only [Pi.single_eq_same, mul_one]; ring
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hnorm, Matrix.mulVec_zero, zero_add]
  have hzero_coeff : wgkbAlpha A M b (r + 1) * (wgkbBeta A M b (r + 1) * y (Fin.last r)) = 0 := by
    rw [← mul_assoc, hterm, zero_mul]
  have hmv : Matrix.vecMulVec (wgkbAlpha A M b (r + 1) • wgkbQ A M b (r + 1))
      (Pi.single (Fin.last (r + 1)) 1) *ᵥ z = 0 := by
    rw [hv1, hz_last, hzero_coeff, zero_smul]
  rw [hmv, Matrix.mulVec_zero]

/-- **Theorem 4.1**: if WGKB terminates at step `k_t` (either `k_t = 0` with
`α_0 = 0`, or `0 < k_t` with `WGKBNonBreakdown A M b (k_t - 1)` and `α_{k_t} β_{k_t} = 0`), then
the WLSQR iterate `x_{k_t}` equals the unique minimum-`M`-norm least-squares solution
`x_* = weightedMinNormLS (canonicalWeightedSVD hM A) b`. -/
theorem wlsqr_terminates_at_min_weightedNorm_ls {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (kt : ℕ)
    (hkt : (kt = 0 ∧ wgkbAlpha A M b 0 = 0) ∨
      (0 < kt ∧ WGKBNonBreakdown A M b (kt - 1) ∧
        wgkbAlpha A M b kt * wgkbBeta A M b kt = 0)) :
    wlsqrIterate A M b kt = weightedMinNormLS (canonicalWeightedSVD hM A) b := by
  let D := canonicalWeightedSVD hM A
  have hD : D.IsWeightedSVD M A := isWeightedSVD_canonicalWeightedSVD hM A
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_det_of_isUnit_wlsqr hM.isUnit)
  have hM_symm : M.IsSymm := by simpa [Matrix.IsSymm] using hM.1.eq
  have horth_range_ker : ∀ (w : Fin m → ℝ) (z : Fin n → ℝ),
      A *ᵥ z = 0 → weightedInner M ((M⁻¹ * Aᵀ) *ᵥ w) z = 0 := by
    intro w z hz
    rw [weightedInner_symm hM_symm, weightedInner_inv_mul_transpose_eq_dotProduct_mulVec hM, hz,
      zero_dotProduct]
  have hmin_of_normal_and_range : ∀ x : Fin n → ℝ,
      Aᵀ *ᵥ (A *ᵥ x - b) = 0 →
      x ∈ LinearMap.range (Matrix.mulVecLin (M⁻¹ * Aᵀ)) →
      x = weightedMinNormLS D b := by
    intro x hnorm hx_range
    have hls : Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 x) := by
      rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [← Matrix.mulVec_mulVec, ← sub_eq_zero, ← Matrix.mulVec_sub]
      exact hnorm
    have hls_star : Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b)
        (WithLp.toLp 2 (weightedMinNormLS D b)) := by
      obtain ⟨z, _, rfl⟩ := (hD.weighted_ls_solution_set_iff hM b x).mp hls
      exact ((hD.weighted_ls_solution_set_iff hM b (weightedMinNormLS D b)).mpr
        ⟨0, Submodule.zero_mem _, (add_zero _).symm⟩)
    have hdiff_ker : A *ᵥ (x - weightedMinNormLS D b) = 0 := by
      rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq] at hls hls_star
      have heq := congrArg (WithLp.ofLp (p := 2)) (hls.trans hls_star.symm)
      have hsub : A *ᵥ x - A *ᵥ weightedMinNormLS D b = 0 := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using sub_eq_zero.mpr heq
      rw [← Matrix.mulVec_sub] at hsub; exact hsub
    rcases hx_range with ⟨w, rfl⟩
    let xw : Fin n → ℝ := (M⁻¹ * Aᵀ) *ᵥ w
    let xs : Fin n → ℝ := weightedMinNormLS D b
    have hpyth : weightedNorm M xw ^ 2 = weightedNorm M xs ^ 2 + weightedNorm M (xw - xs) ^ 2 :=
      hD.weightedNorm_sq_eq_weightedMinNormLS_sq_add hM hls
    have hinner0 : weightedInner M xw (xw - xs) = 0 := horth_range_ker w _ hdiff_ker
    have hxw_eq : xw = xs + (xw - xs) := (add_sub_cancel xs xw).symm
    have hinner_xs : weightedInner M xs (xw - xs) + weightedNorm M (xw - xs) ^ 2 = 0 := by
      have h1 := hinner0; conv_lhs at h1 => arg 2; rw [hxw_eq]
      rw [weightedInner_add_left, ← weightedNorm_sq hM.posSemidef] at h1; exact h1
    have hexpand : weightedNorm M xw ^ 2 =
        weightedNorm M xs ^ 2 + 2 * weightedInner M xs (xw - xs) +
          weightedNorm M (xw - xs) ^ 2 := by
      conv_lhs => rw [hxw_eq]
      rw [weightedNorm_sq hM.posSemidef, weightedNorm_sq hM.posSemidef,
        weightedNorm_sq hM.posSemidef, weightedInner_add_left, weightedInner_add_right,
        weightedInner_add_right, weightedInner_symm hM_symm (xw - xs) xs]; ring
    have hnorm_diff : weightedNorm M (xw - xs) = 0 := sq_eq_zero_iff.mp (by linarith)
    exact sub_eq_zero.mp ((weightedNorm_eq_zero_iff hM _).mp hnorm_diff)
  have hnormal0 : wgkbAlpha A M b 0 = 0 → Aᵀ *ᵥ (A *ᵥ 0 - b) = 0 := by
    intro hα0
    rw [Matrix.mulVec_zero, zero_sub, Matrix.mulVec_neg, neg_eq_zero]
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hs0 : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0 = 0 := by
        rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM A b, hα0, zero_smul]
      have hb_eq : b = wgkbBeta A M b 0 • wgkbP A M b 0 :=
        (wgkbBeta_zero_smul_wgkbP_zero A M b).symm
      rw [hb_eq, Matrix.mulVec_smul,
        show Aᵀ = M * (M⁻¹ * Aᵀ) by rw [← Matrix.mul_assoc M M⁻¹ Aᵀ, hM_mul_inv, Matrix.one_mul],
        ← Matrix.mulVec_mulVec (wgkbP A M b 0) M (M⁻¹ * Aᵀ), hs0, Matrix.mulVec_zero, smul_zero]
  rcases hkt with ⟨rfl, hα0⟩ | ⟨hkt_pos, hnb, hterm⟩
  · exact hmin_of_normal_and_range 0 (hnormal0 hα0) (Submodule.zero_mem _)
  · obtain ⟨r, rfl⟩ : ∃ r, kt = r + 1 := ⟨kt - 1, (Nat.succ_pred_eq_of_pos hkt_pos).symm⟩
    simp only [Nat.add_sub_cancel] at hnb
    have hx_range : ∀ k : ℕ,
        wlsqrIterate A M b k ∈ LinearMap.range (Matrix.mulVecLin (M⁻¹ * Aᵀ)) := by
      intro k
      rw [wlsqrIterate_eq_wlsqrWMat_mulVec]
      have hdir_mem : ∀ d : ℕ,
          wlsqrDirection A M b d ∈ LinearMap.range (Matrix.mulVecLin (M⁻¹ * Aᵀ)) := by
        intro d
        induction d with
        | zero => exact wgkbQ_mem_range_inv_mul_transpose_wlsqr A M b 0
        | succ s ihs =>
          have hw : wlsqrDirection A M b (s + 1) =
              wgkbQ A M b (s + 1) -
                (wlsqrTheta A M b (s + 1) / wlsqrRho A M b s) • wlsqrDirection A M b s := rfl
          rw [hw]
          exact Submodule.sub_mem _ (wgkbQ_mem_range_inv_mul_transpose_wlsqr A M b (s + 1))
            (Submodule.smul_mem _ _ ihs)
      have hvec : (wlsqrWMat A M b k *ᵥ
          fun i : Fin k ↦ wlsqrPhi A M b i.1 / wlsqrRho A M b i.1) =
          ∑ i : Fin k, (wlsqrPhi A M b i.1 / wlsqrRho A M b i.1) • wlsqrDirection A M b i.1 := by
        ext row
        simp only [Matrix.mulVec, dotProduct, wlsqrWMat, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hvec]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hdir_mem i.1)
    refine hmin_of_normal_and_range (wlsqrIterate A M b (r + 1)) ?_ (hx_range (r + 1))
    by_cases hρr : 0 < wlsqrRho A M b r
    · have hρ_all : ∀ i : Fin (r + 1), 0 < wlsqrRho A M b i.1 := by
        intro i
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
        · exact wlsqrRho_pos_of_beta_pos A M b i.1
            ((wgkbNonBreakdown_iff A M b r).mp hnb ⟨i.1, hi⟩).2
        · rw [hi]; exact hρr
      have hinj := injective_mulVec_wgkbBidiag_of_nb_and_rho_last A M b (r + 1)
        (fun i hi ↦
          ((wgkbNonBreakdown_iff A M b r).mp hnb ⟨i.1, Nat.lt_of_succ_lt_succ hi⟩).1)
        (fun _ ↦ hρr)
      exact transpose_mulVec_sub_eq_zero_of_iterate_eq_pinv hM A b r hterm
        (wlsqrIterate_eq_wgkbQMat_mulVec_pinv_of_rho_pos A M b hρ_all hinj)
    · have hρ0 : wlsqrRho A M b r = 0 :=
        le_antisymm (not_lt.mp hρr) (wlsqrRho_nonneg A M b r)
      have hsq0 : wlsqrRhoBar A M b r ^ 2 + wgkbBeta A M b (r + 1) ^ 2 = 0 := by
        rw [← wlsqrRho_sq, hρ0]; ring
      have hρbar0 : wlsqrRhoBar A M b r = 0 := by
        nlinarith [sq_nonneg (wlsqrRhoBar A M b r), sq_nonneg (wgkbBeta A M b (r + 1))]
      have hstep_eq : wlsqrIterate A M b (r + 1) = wlsqrIterate A M b r := by
        change wlsqrIterate A M b r +
          (wlsqrPhi A M b r / wlsqrRho A M b r) • wlsqrDirection A M b r = wlsqrIterate A M b r
        rw [hρ0, div_zero, zero_smul, add_zero]
      rw [hstep_eq]
      rcases r with _ | d
      · exact hnormal0 hρbar0
      · have hαd1_0 : wgkbAlpha A M b (d + 1) = 0 := by
          by_contra hne
          exact absurd hρbar0 (wlsqr_rhoBar_ne_zero_of_nonBreakdown A M b (d + 1) hnb
            (lt_of_le_of_ne (wgkbAlpha_nonneg A M b (d + 1)) (Ne.symm hne)))
        have hterm_d : wgkbAlpha A M b (d + 1) * wgkbBeta A M b (d + 1) = 0 := by
          rw [hαd1_0, zero_mul]
        exact transpose_mulVec_sub_eq_zero_of_iterate_eq_pinv hM A b d hterm_d
          (wlsqrIterate_eq_wgkbQMat_mulVec_pinv A M b hnb)

end

end Papers.arxiv_2312_10403
