module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Papež, Petr Tichý, "Estimating the
   error in CG-like algorithms for least-squares and least-norm problems", arXiv:2305.02044,
   https://arxiv.org/abs/2305.02044. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal

/-!
# Algorithm LSQR, Givens QR Factorization, and Residual Identity

This module formalizes Algorithm LSQR and Lemma 1 (`\label{lem:LSQR}`) from Section 2.3
(`\label{sec:LSQR_deriveLB}`) of Papež and Tichý (`arXiv:2305.02044v1`):

1. **Algorithm LSQR (`LSQRState`, `lsqrInit`, `lsqrStep`, `lsqrIter`)**: Golub–Kahan lower
   bidiagonalization coupled with planar QR factorization updates (`\label{alg:LSQR}`), with
   the search-direction recurrence sign corrected to `w_{k+1} = v_{k+1} - (θ_{k+1} / ρ_k) w_k`.
2. **Golub–Kahan rectangular bidiagonal matrix (`lsqrBidiagMat`)**: the `(k + 1) × k` lower
   bidiagonal matrix `B_k` and the algebraic three-term Lanczos relation for `Aᵀ * A * V_k`.
3. **Planar Givens QR factorization and residual relation (`lsqrGivens`, `lsqrQ`,
   `lsqrQ_mul_bidiag_and_rhs`, `lsqr_transpose_mulVec_residual`)**: orthogonal transformation `Q_k`
   reducing `[B_k | β₁ e₁]` to upper bidiagonal form `[R_k | f_k]` with trailing entry `φ̄_{k+1}`,
   proving Lemma 1 (`Aᵀ (b - A x_k) = -θ_{k+1} φ_k v_{k+1}`, `\label{lem:LSQR}`,
   `\label{eq:mulvk1}`) without assuming `V_kᵀ V_k = I` or `U_{k+1}ᵀ U_{k+1} = I`.

For Theorem 1 (`\label{thm:LSQR}`), the unconditional `lsqrIter` bridge, and the compiling LSQR
counterexamples, see `Papers.arxiv_2305_02044.LSQRError`.

## Source correspondence

* `main.tex`:
  - Algorithm LSQR (`\label{alg:LSQR}`, `lines 289–326`): `LSQRState`, `lsqrRho`, `lsqrCos`,
    `lsqrSin`, `lsqrThetaNext`, `lsqrRhoBarNext`, `lsqrPhi`, `lsqrPhiBarNext`, `lsqrInit`,
    `lsqrStep`, `lsqrIter`.
  - Section 2.3 (`\label{sec:LSQR_deriveLB}`, `lines 389–509`, `\label{lem:LSQR}`,
    `\label{eq:mulvk1}`): `lsqrBidiagMat`, `transpose_mul_self_mul_eq_tridiag`, `lsqrGivens`,
    `lsqrQ`, `lsqrQ_mul_bidiag_and_rhs`, `lsqr_transpose_mulVec_residual`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_02044

/-! ### 1. Algorithm LSQR (`\label{alg:LSQR}`) -/

section Algorithm

/-- State of LSQR (`\label{alg:LSQR}`) after `k` loop iterations (`k = 0` after initialization):
`u = u_{k+1}`, `v = v_{k+1}`, `w = w_{k+1}`, `x = x_k`, `α = α_{k+1}`, `β = β_{k+1}`,
`ρBar = ρ̄_{k+1}`, and `φBar = φ̄_{k+1}`. -/
@[ext]
structure LSQRState (m n : ℕ) where
  /-- Current left Golub–Kahan vector `u_{k+1} ∈ ℝ^m`. -/
  u : EuclideanSpace ℝ (Fin m)
  /-- Current right Golub–Kahan vector `v_{k+1} ∈ ℝ^n`. -/
  v : EuclideanSpace ℝ (Fin n)
  /-- Current search direction `w_{k+1} ∈ ℝ^n`. -/
  w : EuclideanSpace ℝ (Fin n)
  /-- Current iterate `x_k ∈ ℝ^n` (`x_0 = 0` at initialization). -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current Golub–Kahan diagonal scalar `α_{k+1}`. -/
  α : ℝ
  /-- Current Golub–Kahan subdiagonal scalar `β_{k+1}`. -/
  β : ℝ
  /-- Current uneliminated diagonal scalar `ρ̄_{k+1}`. -/
  ρBar : ℝ
  /-- Current uneliminated right-hand side scalar `φ̄_{k+1}`. -/
  φBar : ℝ

/-- Givens hypotenuse `ρ_k = √(ρ̄_k² + β_{k+1}²)` (`\label{alg:LSQR}`). -/
noncomputable def lsqrRho (ρBar βNext : ℝ) : ℝ :=
  Real.sqrt (ρBar ^ 2 + βNext ^ 2)

/-- Definitional formula for `lsqrRho`. -/
theorem lsqrRho_def (ρBar βNext : ℝ) :
    lsqrRho ρBar βNext = Real.sqrt (ρBar ^ 2 + βNext ^ 2) := by rw [lsqrRho]

/-- Simplification rule for `lsqrRho`. -/
@[simp, grind =]
theorem lsqrRho_apply (ρBar βNext : ℝ) :
    lsqrRho ρBar βNext = Real.sqrt (ρBar ^ 2 + βNext ^ 2) := by rw [lsqrRho]

/-- Givens cosine `c_k = ρ̄_k / ρ_k` (`\label{alg:LSQR}`). -/
noncomputable def lsqrCos (ρBar βNext : ℝ) : ℝ :=
  ρBar / lsqrRho ρBar βNext

/-- Definitional formula for `lsqrCos`. -/
theorem lsqrCos_def (ρBar βNext : ℝ) :
    lsqrCos ρBar βNext = ρBar / lsqrRho ρBar βNext := by rw [lsqrCos]

/-- Simplification rule for `lsqrCos`. -/
@[simp, grind =]
theorem lsqrCos_apply (ρBar βNext : ℝ) :
    lsqrCos ρBar βNext = ρBar / lsqrRho ρBar βNext := by rw [lsqrCos]

/-- Givens sine `s_k = β_{k+1} / ρ_k` (`\label{alg:LSQR}`). -/
noncomputable def lsqrSin (ρBar βNext : ℝ) : ℝ :=
  βNext / lsqrRho ρBar βNext

/-- Definitional formula for `lsqrSin`. -/
theorem lsqrSin_def (ρBar βNext : ℝ) :
    lsqrSin ρBar βNext = βNext / lsqrRho ρBar βNext := by rw [lsqrSin]

/-- Simplification rule for `lsqrSin`. -/
@[simp, grind =]
theorem lsqrSin_apply (ρBar βNext : ℝ) :
    lsqrSin ρBar βNext = βNext / lsqrRho ρBar βNext := by rw [lsqrSin]

/-- Superdiagonal factor `θ_{k+1} = s_k α_{k+1}` (`\label{alg:LSQR}`). -/
noncomputable def lsqrThetaNext (ρBar βNext αNext : ℝ) : ℝ :=
  lsqrSin ρBar βNext * αNext

/-- Definitional formula for `lsqrThetaNext`. -/
theorem lsqrThetaNext_def (ρBar βNext αNext : ℝ) :
    lsqrThetaNext ρBar βNext αNext = lsqrSin ρBar βNext * αNext := by rw [lsqrThetaNext]

/-- Simplification rule for `lsqrThetaNext`. -/
@[simp, grind =]
theorem lsqrThetaNext_apply (ρBar βNext αNext : ℝ) :
    lsqrThetaNext ρBar βNext αNext = lsqrSin ρBar βNext * αNext := by rw [lsqrThetaNext]

/-- Next uneliminated diagonal entry `ρ̄_{k+1} = -c_k α_{k+1}` (`\label{alg:LSQR}`). -/
noncomputable def lsqrRhoBarNext (ρBar βNext αNext : ℝ) : ℝ :=
  -lsqrCos ρBar βNext * αNext

/-- Definitional formula for `lsqrRhoBarNext`. -/
theorem lsqrRhoBarNext_def (ρBar βNext αNext : ℝ) :
    lsqrRhoBarNext ρBar βNext αNext = -lsqrCos ρBar βNext * αNext := by rw [lsqrRhoBarNext]

/-- Simplification rule for `lsqrRhoBarNext`. -/
@[simp, grind =]
theorem lsqrRhoBarNext_apply (ρBar βNext αNext : ℝ) :
    lsqrRhoBarNext ρBar βNext αNext = -lsqrCos ρBar βNext * αNext := by rw [lsqrRhoBarNext]

/-- Eliminated right-hand side entry `φ_k = c_k φ̄_k` (`\label{alg:LSQR}`). -/
noncomputable def lsqrPhi (ρBar βNext φBar : ℝ) : ℝ :=
  lsqrCos ρBar βNext * φBar

/-- Definitional formula for `lsqrPhi`. -/
theorem lsqrPhi_def (ρBar βNext φBar : ℝ) :
    lsqrPhi ρBar βNext φBar = lsqrCos ρBar βNext * φBar := by rw [lsqrPhi]

/-- Simplification rule for `lsqrPhi`. -/
@[simp, grind =]
theorem lsqrPhi_apply (ρBar βNext φBar : ℝ) :
    lsqrPhi ρBar βNext φBar = lsqrCos ρBar βNext * φBar := by rw [lsqrPhi]

/-- Next uneliminated right-hand side entry `φ̄_{k+1} = s_k φ̄_k` (`\label{alg:LSQR}`). -/
noncomputable def lsqrPhiBarNext (ρBar βNext φBar : ℝ) : ℝ :=
  lsqrSin ρBar βNext * φBar

/-- Definitional formula for `lsqrPhiBarNext`. -/
theorem lsqrPhiBarNext_def (ρBar βNext φBar : ℝ) :
    lsqrPhiBarNext ρBar βNext φBar = lsqrSin ρBar βNext * φBar := by rw [lsqrPhiBarNext]

/-- Simplification rule for `lsqrPhiBarNext`. -/
@[simp, grind =]
theorem lsqrPhiBarNext_apply (ρBar βNext φBar : ℝ) :
    lsqrPhiBarNext ρBar βNext φBar = lsqrSin ρBar βNext * φBar := by rw [lsqrPhiBarNext]

/-- Normalization identity `c_k² + s_k² = 1` whenever `ρ_k ≠ 0`. -/
theorem lsqrCos_sq_add_lsqrSin_sq {ρBar βNext : ℝ} (hρ : lsqrRho ρBar βNext ≠ 0) :
    lsqrCos ρBar βNext ^ 2 + lsqrSin ρBar βNext ^ 2 = 1 := by
  rw [lsqrCos_apply, lsqrSin_apply, div_pow, div_pow, ← add_div, lsqrRho_apply]
  have hnn : 0 ≤ ρBar ^ 2 + βNext ^ 2 := by positivity
  rw [Real.sq_sqrt hnn]
  have hne : ρBar ^ 2 + βNext ^ 2 ≠ 0 := by
    intro h0
    apply hρ
    rw [lsqrRho_apply, h0, Real.sqrt_zero]
  exact div_self hne

/-- Initial LSQR state (`k = 0`, lines 2–7 of `\label{alg:LSQR}`): `β₁ u₁ = b`, `α₁ v₁ = Aᵀ u₁`,
`w₁ = v₁`, `x₀ = 0`, `φ̄₁ = β₁`, and `ρ̄₁ = α₁`. -/
noncomputable def lsqrInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : LSQRState m n :=
  let β₁ := ‖b‖
  let u₁ := β₁⁻¹ • b
  let vRaw := Aᵀ.toEuclideanLin u₁
  let α₁ := ‖vRaw‖
  let v₁ := α₁⁻¹ • vRaw
  { u := u₁, v := v₁, w := v₁, x := 0, α := α₁, β := β₁, ρBar := α₁, φBar := β₁ }

/-- Definitional formula for `lsqrInit`. -/
theorem lsqrInit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    lsqrInit A b =
      let β₁ := ‖b‖
      let u₁ := β₁⁻¹ • b
      let vRaw := Aᵀ.toEuclideanLin u₁
      let α₁ := ‖vRaw‖
      let v₁ := α₁⁻¹ • vRaw
      { u := u₁, v := v₁, w := v₁, x := 0, α := α₁, β := β₁, ρBar := α₁, φBar := β₁ } := by
  rw [lsqrInit]

/-- Initial iterate `(lsqrInit A b).x = 0`. -/
@[simp, grind =] theorem lsqrInit_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (lsqrInit A b).x = 0 := by rw [lsqrInit]

/-- Initial search direction `(lsqrInit A b).w = (lsqrInit A b).v`. -/
@[simp, grind =] theorem lsqrInit_w {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (lsqrInit A b).w = (lsqrInit A b).v := by rw [lsqrInit]

/-- Initial diagonal parameter `(lsqrInit A b).ρBar = (lsqrInit A b).α`. -/
@[simp, grind =] theorem lsqrInit_ρBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (lsqrInit A b).ρBar = (lsqrInit A b).α := by rw [lsqrInit]

/-- Initial right-hand side scalar `(lsqrInit A b).φBar = (lsqrInit A b).β`. -/
@[simp, grind =] theorem lsqrInit_φBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (lsqrInit A b).φBar = (lsqrInit A b).β := by rw [lsqrInit]

/-- One iteration of LSQR (lines 9–19 of `\label{alg:LSQR}`, with line 19's misprinted `+`
corrected to `-`: `w_{k+1} = v_{k+1} - (θ_{k+1} / ρ_k) w_k`). -/
noncomputable def lsqrStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : LSQRState m n) : LSQRState m n :=
  let uRaw := A.toEuclideanLin st.v - st.α • st.u
  let βNext := ‖uRaw‖
  let uNext := βNext⁻¹ • uRaw
  let vRaw := Aᵀ.toEuclideanLin uNext - βNext • st.v
  let αNext := ‖vRaw‖
  let vNext := αNext⁻¹ • vRaw
  let ρ := lsqrRho st.ρBar βNext
  let θNext := lsqrThetaNext st.ρBar βNext αNext
  let ρBarNext := lsqrRhoBarNext st.ρBar βNext αNext
  let φ := lsqrPhi st.ρBar βNext st.φBar
  let φBarNext := lsqrPhiBarNext st.ρBar βNext st.φBar
  { u := uNext
    v := vNext
    w := vNext - (θNext / ρ) • st.w
    x := st.x + (φ / ρ) • st.w
    α := αNext
    β := βNext
    ρBar := ρBarNext
    φBar := φBarNext }

/-- Definitional formula for `lsqrStep`. -/
theorem lsqrStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : LSQRState m n) :
    lsqrStep A st =
      let uRaw := A.toEuclideanLin st.v - st.α • st.u
      let βNext := ‖uRaw‖
      let uNext := βNext⁻¹ • uRaw
      let vRaw := Aᵀ.toEuclideanLin uNext - βNext • st.v
      let αNext := ‖vRaw‖
      let vNext := αNext⁻¹ • vRaw
      let ρ := lsqrRho st.ρBar βNext
      let θNext := lsqrThetaNext st.ρBar βNext αNext
      let ρBarNext := lsqrRhoBarNext st.ρBar βNext αNext
      let φ := lsqrPhi st.ρBar βNext st.φBar
      let φBarNext := lsqrPhiBarNext st.ρBar βNext st.φBar
      { u := uNext
        v := vNext
        w := vNext - (θNext / ρ) • st.w
        x := st.x + (φ / ρ) • st.w
        α := αNext
        β := βNext
        ρBar := ρBarNext
        φBar := φBarNext } := by rw [lsqrStep]

/-- Step update for `x`: `(lsqrStep A st).x = st.x + (φ / ρ) • st.w`. -/
theorem lsqrStep_x {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : LSQRState m n) :
    (lsqrStep A st).x =
      st.x + (lsqrPhi st.ρBar (lsqrStep A st).β st.φBar /
        lsqrRho st.ρBar (lsqrStep A st).β) • st.w := by rw [lsqrStep]

/-- Step update for `w` (corrected `-` sign):
`(lsqrStep A st).w = (lsqrStep A st).v - (θNext / ρ) • st.w`. -/
theorem lsqrStep_w {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : LSQRState m n) :
    (lsqrStep A st).w =
      (lsqrStep A st).v -
        (lsqrThetaNext st.ρBar (lsqrStep A st).β (lsqrStep A st).α /
          lsqrRho st.ρBar (lsqrStep A st).β) • st.w := by rw [lsqrStep]

/-- Step update for `ρBar`. -/
theorem lsqrStep_ρBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : LSQRState m n) :
    (lsqrStep A st).ρBar =
      lsqrRhoBarNext st.ρBar (lsqrStep A st).β (lsqrStep A st).α := by rw [lsqrStep]

/-- Step update for `φBar`. -/
theorem lsqrStep_φBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : LSQRState m n) :
    (lsqrStep A st).φBar = lsqrPhiBarNext st.ρBar (lsqrStep A st).β st.φBar := by rw [lsqrStep]

/-- `k`-th LSQR state (`k = 0` is `lsqrInit A b`, `k + 1` applies `lsqrStep A`). -/
noncomputable def lsqrIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℕ → LSQRState m n
  | 0 => lsqrInit A b
  | k + 1 => lsqrStep A (lsqrIter A b k)

/-- Definitional base case for `lsqrIter`. -/
@[simp, grind =]
theorem lsqrIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : lsqrIter A b 0 = lsqrInit A b := by rw [lsqrIter]

/-- Definitional step case for `lsqrIter`. -/
@[simp, grind =]
theorem lsqrIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    lsqrIter A b (k + 1) = lsqrStep A (lsqrIter A b k) := by rw [lsqrIter]

/-- Initial normalization `β₁ • u₁ = b`. -/
theorem lsqrIter_beta_smul_u_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (lsqrIter A b 0).β • (lsqrIter A b 0).u = b := by
  rw [lsqrIter_zero, lsqrInit_def]
  dsimp only
  by_cases hb : b = 0
  · simp [hb]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_smul]

/-- Initial normalization `α₁ • v₁ = Aᵀ u₁`. -/
theorem lsqrIter_alpha_smul_v_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (lsqrIter A b 0).α • (lsqrIter A b 0).v = Aᵀ.toEuclideanLin (lsqrIter A b 0).u := by
  rw [lsqrIter_zero, lsqrInit_def]
  dsimp only
  set vRaw := Aᵀ.toEuclideanLin (‖b‖⁻¹ • b)
  by_cases hv : vRaw = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Golub–Kahan left recurrence `β_{k+2} • u_{k+2} = A v_{k+1} - α_{k+1} • u_{k+1}`. -/
theorem lsqrIter_beta_smul_u_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (lsqrIter A b (k + 1)).β • (lsqrIter A b (k + 1)).u =
      A.toEuclideanLin (lsqrIter A b k).v - (lsqrIter A b k).α • (lsqrIter A b k).u := by
  rw [lsqrIter_succ, lsqrStep_def]
  dsimp only
  set uRaw := A.toEuclideanLin (lsqrIter A b k).v - (lsqrIter A b k).α • (lsqrIter A b k).u
  by_cases hu : uRaw = 0
  · simp [hu]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

/-- Golub–Kahan right recurrence `α_{k+2} • v_{k+2} = Aᵀ u_{k+2} - β_{k+2} • v_{k+1}`. -/
theorem lsqrIter_alpha_smul_v_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (lsqrIter A b (k + 1)).α • (lsqrIter A b (k + 1)).v =
      Aᵀ.toEuclideanLin (lsqrIter A b (k + 1)).u -
        (lsqrIter A b (k + 1)).β • (lsqrIter A b k).v := by
  rw [lsqrIter_succ, lsqrStep_def]
  dsimp only
  set uRaw := A.toEuclideanLin (lsqrIter A b k).v - (lsqrIter A b k).α • (lsqrIter A b k).u
  set vRaw := Aᵀ.toEuclideanLin (‖uRaw‖⁻¹ • uRaw) - ‖uRaw‖ • (lsqrIter A b k).v
  by_cases hv : vRaw = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Whenever `α_{k+1} ≠ 0`, the right Golub–Kahan vector `v_{k+1}` has unit Euclidean norm. -/
theorem norm_lsqrIter_v_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : ℕ) (hα : (lsqrIter A b k).α ≠ 0) :
    ‖(lsqrIter A b k).v‖ = 1 := by
  cases k with
  | zero =>
    rw [lsqrIter_zero, lsqrInit_def] at hα ⊢
    dsimp only at hα ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hα]
  | succ k =>
    rw [lsqrIter_succ, lsqrStep_def] at hα ⊢
    dsimp only at hα ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hα]

end Algorithm

/-! ### 2. Rectangular Golub–Kahan bidiagonal matrix `B_k` -/

section BidiagonalMatrix

/-- Rectangular `(k + 1) × k` Golub–Kahan lower bidiagonal matrix `B_k` with diagonal `α i`
at `(i.castSucc, i)` and subdiagonal `β i` at `(i.succ, i)` (`\label{sec:LSQR_deriveLB}`). -/
def lsqrBidiagMat {k : ℕ} (α β : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  (Matrix.rectUpperBidiag α β)ᵀ

/-- Definitional formula for `lsqrBidiagMat`. -/
theorem lsqrBidiagMat_def {k : ℕ} (α β : Fin k → ℝ) :
    lsqrBidiagMat α β = (Matrix.rectUpperBidiag α β)ᵀ := by rw [lsqrBidiagMat]

/-- Diagonal entry `(i.castSucc, i)` of `lsqrBidiagMat α β`. -/
@[simp, grind =]
theorem lsqrBidiagMat_apply_castSucc {k : ℕ} (α β : Fin k → ℝ) (i : Fin k) :
    lsqrBidiagMat α β i.castSucc i = α i := by
  rw [lsqrBidiagMat_def, Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_castSucc]

/-- Subdiagonal entry `(i.succ, i)` of `lsqrBidiagMat α β`. -/
@[simp, grind =]
theorem lsqrBidiagMat_apply_succ {k : ℕ} (α β : Fin k → ℝ) (i : Fin k) :
    lsqrBidiagMat α β i.succ i = β i := by
  rw [lsqrBidiagMat_def, Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_succ]

/-- Off-band entries of `lsqrBidiagMat α β` vanish. -/
theorem lsqrBidiagMat_apply_of_ne {k : ℕ} (α β : Fin k → ℝ) {r : Fin (k + 1)} {c : Fin k}
    (hrc : (r : ℕ) ≠ c ∧ (r : ℕ) ≠ (c : ℕ) + 1) :
    lsqrBidiagMat α β r c = 0 := by
  rw [lsqrBidiagMat_def, Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_of_ne α β hrc]

/-- `lsqrBidiagMat α β` is lower bidiagonal. -/
theorem isLowerBidiagonal_lsqrBidiagMat {k : ℕ} (α β : Fin k → ℝ) :
    (lsqrBidiagMat α β).IsLowerBidiagonal :=
  Matrix.isLowerBidiagonal_transpose_iff.mpr (Matrix.isUpperBidiagonal_rectUpperBidiag α β)

/-- Algebraic tridiagonal Lanczos identity (`\label{sec:LSQR_deriveLB}`): from
`A * V_k = U_{k+1} * B_k` and `Aᵀ * U_{k+1} = V_k * B_kᵀ + α_{k+1} v_{k+1} e_{k+1}ᵀ`, we obtain
`Aᵀ * A * V_k = V_k * (B_kᵀ * B_k) + (α_{k+1} * β_{k+1}) v_{k+1} e_kᵀ` for `0 < k`. -/
theorem transpose_mul_self_mul_eq_tridiag {m n k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (α β : Fin k → ℝ) (αNext : ℝ) (vNext : Fin n → ℝ)
    (hAV : A * V = U * lsqrBidiagMat α β)
    (hAtU : Aᵀ * U = V * (lsqrBidiagMat α β)ᵀ +
      αNext • Matrix.vecMulVec vNext (Pi.single ⟨k, Nat.lt_succ_self k⟩ 1)) :
    Aᵀ * A * V = V * ((lsqrBidiagMat α β)ᵀ * lsqrBidiagMat α β) +
      (αNext * β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
        Matrix.vecMulVec vNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) := by
  have hrank1 : Matrix.vecMulVec vNext (Pi.single ⟨k, Nat.lt_succ_self k⟩ 1) * lsqrBidiagMat α β =
      β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
        Matrix.vecMulVec vNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) := by
    ext r c
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩
      (fun j _ hj ↦ by simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one]
    by_cases hc : c = ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    · subst hc
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
          (⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ : Fin k).succ := by
        ext; dsimp; omega
      rw [hlast, lsqrBidiagMat_apply_succ, Pi.single_eq_same]
      ring
    · have hne1 : k ≠ (c : ℕ) := by have := c.2; omega
      have hne2 : k ≠ (c : ℕ) + 1 := fun h ↦ hc (Fin.ext (by dsimp; have := c.2; omega))
      rw [lsqrBidiagMat_apply_of_ne α β ⟨hne1, hne2⟩, Pi.single_eq_of_ne hc, mul_zero, mul_zero]
  calc Aᵀ * A * V
      = Aᵀ * (A * V) := by rw [Matrix.mul_assoc]
    _ = Aᵀ * (U * lsqrBidiagMat α β) := by rw [hAV]
    _ = (Aᵀ * U) * lsqrBidiagMat α β := by rw [← Matrix.mul_assoc]
    _ = (V * (lsqrBidiagMat α β)ᵀ +
          αNext • Matrix.vecMulVec vNext (Pi.single ⟨k, Nat.lt_succ_self k⟩ 1)) *
          lsqrBidiagMat α β := by rw [hAtU]
    _ = V * ((lsqrBidiagMat α β)ᵀ * lsqrBidiagMat α β) +
          αNext • (Matrix.vecMulVec vNext (Pi.single ⟨k, Nat.lt_succ_self k⟩ 1) *
            lsqrBidiagMat α β) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul]
    _ = V * ((lsqrBidiagMat α β)ᵀ * lsqrBidiagMat α β) +
          (αNext * β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
            Matrix.vecMulVec vNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) := by
        rw [hrank1, smul_smul]

end BidiagonalMatrix

/-! ### 3. Givens QR factorization of `[B_k | β₁ e₁]` and Lemma 1 (`\label{lem:LSQR}`) -/

section GivensQR

/-- Symmetric orthogonal Givens plane reflection in coordinates `(j, j + 1)` on `Fin (k + 1)`
with matrix `[[c, s], [s, -c]]` on rows/columns `(j, j + 1)` and identity elsewhere. -/
def lsqrGivens {k : ℕ} (j : Fin k) (c s : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r t ↦
    if r = j.castSucc then
      if t = j.castSucc then c else if t = j.succ then s else 0
    else if r = j.succ then
      if t = j.castSucc then s else if t = j.succ then -c else 0
    else if r = t then 1 else 0

/-- Definitional formula for `lsqrGivens`. -/
theorem lsqrGivens_def {k : ℕ} (j : Fin k) (c s : ℝ) :
    lsqrGivens j c s = Matrix.of fun r t ↦
      if r = j.castSucc then
        if t = j.castSucc then c else if t = j.succ then s else 0
      else if r = j.succ then
        if t = j.castSucc then s else if t = j.succ then -c else 0
      else if r = t then 1 else 0 := by rw [lsqrGivens]

/-- Entrywise formula for `lsqrGivens`. -/
@[simp, grind =]
theorem lsqrGivens_apply {k : ℕ} (j : Fin k) (c s : ℝ) (r t : Fin (k + 1)) :
    lsqrGivens j c s r t =
      if r = j.castSucc then
        if t = j.castSucc then c else if t = j.succ then s else 0
      else if r = j.succ then
        if t = j.castSucc then s else if t = j.succ then -c else 0
      else if r = t then 1 else 0 := by rw [lsqrGivens, Matrix.of_apply]

private theorem lsqrGivens_apply_of_ne {k : ℕ} (j : Fin k) (c s : ℝ) {r t : Fin (k + 1)}
    (hr1 : r ≠ j.castSucc) (hr2 : r ≠ j.succ) :
    lsqrGivens j c s r t = if r = t then 1 else 0 := by
  simp [lsqrGivens_apply, hr1, hr2]

/-- `lsqrGivens j c s` is symmetric. -/
theorem lsqrGivens_transpose {k : ℕ} (j : Fin k) (c s : ℝ) :
    (lsqrGivens j c s)ᵀ = lsqrGivens j c s := by
  ext r t
  have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [Matrix.transpose_apply, lsqrGivens_apply, lsqrGivens_apply]
  by_cases hr1 : r = j.castSucc
  · subst hr1
    by_cases ht1 : t = j.castSucc
    · subst ht1; simp
    · by_cases ht2 : t = j.succ
      · subst ht2; simp [hne.symm]
      · simp [ht1, ht2]
  · by_cases hr2 : r = j.succ
    · subst hr2
      by_cases ht1 : t = j.castSucc
      · subst ht1; simp [hne.symm]
      · by_cases ht2 : t = j.succ
        · subst ht2; simp [hne.symm]
        · simp [hne.symm, ht1, ht2]
    · by_cases ht1 : t = j.castSucc
      · subst ht1; simp [hr1, hr2]
      · by_cases ht2 : t = j.succ
        · subst ht2; simp [hne.symm, hr1, hr2]
        · simp [hr1, hr2, ht1, ht2, eq_comm]

/-- When `c ^ 2 + s ^ 2 = 1`, `lsqrGivens j c s` is involutive (`G * G = 1`). -/
theorem lsqrGivens_mul_self {k : ℕ} (j : Fin k) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    lsqrGivens j c s * lsqrGivens j c s = 1 := by
  have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  ext r t
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hr : r = j.castSucc ∨ r = j.succ
  · have hpair : (Finset.univ : Finset (Fin (k + 1))).filter
        (fun l : Fin (k + 1) ↦ l = j.castSucc ∨ l = j.succ) = {j.castSucc, j.succ} := by
      ext l; simp
    rw [← Finset.sum_filter_of_ne (p := fun l ↦ l = j.castSucc ∨ l = j.succ)
      fun l _ hl ↦ by
        by_contra hnot
        simp only [not_or] at hnot
        apply hl
        rcases hr with rfl | rfl <;> simp [lsqrGivens_apply, hne.symm, hnot.1, hnot.2]]
    rw [hpair, Finset.sum_pair hne]
    rcases hr with rfl | rfl
    · by_cases ht1 : t = j.castSucc
      · subst ht1; simp [lsqrGivens_apply, hne.symm, ← sq, hcs]
      · by_cases ht2 : t = j.succ
        · subst ht2; simp [lsqrGivens_apply, hne, hne.symm]; ring
        · simp [lsqrGivens_apply, hne.symm, ht1, ht2, Ne.symm ht1]
    · by_cases ht1 : t = j.castSucc
      · subst ht1; simp [lsqrGivens_apply, hne.symm]; ring
      · by_cases ht2 : t = j.succ
        · subst ht2; simp [lsqrGivens_apply, hne.symm, ← sq]; linarith
        · simp [lsqrGivens_apply, hne.symm, ht1, ht2, Ne.symm ht2]
  · simp only [not_or] at hr
    rw [Finset.sum_eq_single r
      (fun l _ hlr ↦ by rw [lsqrGivens_apply_of_ne j c s hr.1 hr.2,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hlr h.symm)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [lsqrGivens_apply_of_ne j c s hr.1 hr.2]
    simp [hr.1, hr.2]

/-- Top-left block embedding `diag(M, 1)` of a `(k + 1) × (k + 1)` matrix into
`(k + 2) × (k + 2)`. -/
def lsqrEmbedTopLeft {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun r t ↦
    Fin.lastCases
      (Fin.lastCases 1 (fun _ ↦ 0) t)
      (fun i ↦ Fin.lastCases 0 (fun j ↦ M i j) t)
      r

/-- Definitional formula for `lsqrEmbedTopLeft`. -/
theorem lsqrEmbedTopLeft_def {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    lsqrEmbedTopLeft M = Matrix.of fun r t ↦
      Fin.lastCases
        (Fin.lastCases 1 (fun _ ↦ 0) t)
        (fun i ↦ Fin.lastCases 0 (fun j ↦ M i j) t)
        r := by rw [lsqrEmbedTopLeft]

@[simp] private theorem lsqrEmbedTopLeft_last_last {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    lsqrEmbedTopLeft M (Fin.last (k + 1)) (Fin.last (k + 1)) = 1 := by
  simp [lsqrEmbedTopLeft]

@[simp] private theorem lsqrEmbedTopLeft_last_castSucc {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (j : Fin (k + 1)) :
    lsqrEmbedTopLeft M (Fin.last (k + 1)) j.castSucc = 0 := by
  simp [lsqrEmbedTopLeft]

@[simp] private theorem lsqrEmbedTopLeft_castSucc_last {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (i : Fin (k + 1)) :
    lsqrEmbedTopLeft M i.castSucc (Fin.last (k + 1)) = 0 := by
  simp [lsqrEmbedTopLeft]

@[simp] private theorem lsqrEmbedTopLeft_castSucc_castSucc {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (i j : Fin (k + 1)) :
    lsqrEmbedTopLeft M i.castSucc j.castSucc = M i j := by
  simp [lsqrEmbedTopLeft]

private theorem lsqrEmbedTopLeft_transpose {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    (lsqrEmbedTopLeft M)ᵀ = lsqrEmbedTopLeft Mᵀ := by
  ext r t
  rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) t <;> simp

private theorem lsqrEmbedTopLeft_mul {k : ℕ}
    (M N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    lsqrEmbedTopLeft M * lsqrEmbedTopLeft N = lsqrEmbedTopLeft (M * N) := by
  ext r t
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) t <;>
    simp [Matrix.mul_apply]

private theorem lsqrEmbedTopLeft_one {k : ℕ} :
    lsqrEmbedTopLeft (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) = 1 := by
  ext r t
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) t <;>
    simp [Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm]

private theorem lsqrEmbedTopLeft_mulVec_snoc {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x : Fin (k + 1) → ℝ) (z : ℝ) :
    lsqrEmbedTopLeft M *ᵥ Fin.snoc x z = Fin.snoc (M *ᵥ x) z := by
  ext r
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp [Matrix.mulVec_apply_eq_sum]

/-- Cumulative `k`-step Givens orthogonal matrix `Q_k ∈ ℝ^{(k+1) × (k+1)}` formed by applying
plane reflections `(c_0, s_0), ..., (c_{k-1}, s_{k-1})` in planes `(0, 1), ..., (k - 1, k)`. -/
def lsqrQ (c s : ℕ → ℝ) : (k : ℕ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ
  | 0 => 1
  | k + 1 =>
    lsqrGivens ⟨k, Nat.lt_succ_self k⟩ (c k) (s k) * lsqrEmbedTopLeft (lsqrQ c s k)

/-- Definitional base case for `lsqrQ`. -/
@[simp, grind =]
theorem lsqrQ_zero (c s : ℕ → ℝ) : lsqrQ c s 0 = 1 := by rw [lsqrQ]

/-- Definitional step case for `lsqrQ`. -/
@[simp, grind =]
theorem lsqrQ_succ (c s : ℕ → ℝ) (k : ℕ) :
    lsqrQ c s (k + 1) =
      lsqrGivens ⟨k, Nat.lt_succ_self k⟩ (c k) (s k) * lsqrEmbedTopLeft (lsqrQ c s k) := by
  rw [lsqrQ]

/-- `Q_k` is orthogonal (`Q_kᵀ * Q_k = 1`) whenever `c_j ^ 2 + s_j ^ 2 = 1` for `j < k`. -/
theorem lsqrQ_transpose_mul_self (c s : ℕ → ℝ) (k : ℕ)
    (hcs : ∀ j < k, c j ^ 2 + s j ^ 2 = 1) :
    (lsqrQ c s k)ᵀ * lsqrQ c s k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lsqrQ_succ, Matrix.transpose_mul, lsqrGivens_transpose, lsqrEmbedTopLeft_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (lsqrGivens _ _ _),
      lsqrGivens_mul_self _ (hcs k (Nat.lt_succ_self k)), Matrix.one_mul,
      lsqrEmbedTopLeft_mul, ih (fun j hj ↦ hcs j (Nat.lt_succ_of_lt hj)), lsqrEmbedTopLeft_one]

/-- Last coordinate of `Q_kᵀ *ᵥ (φBarNext • Pi.single (Fin.last k) 1)` equals
`-(c_{k-1} * φBarNext)` for `k = m + 1 ≥ 1` (`\label{lem:LSQR}`, line 502). -/
theorem lsqrQ_transpose_mulVec_single_last (c s : ℕ → ℝ) (m : ℕ) (φBarNext : ℝ) :
    ((lsqrQ c s (m + 1))ᵀ *ᵥ (φBarNext • Pi.single (Fin.last (m + 1)) 1)) (Fin.last (m + 1)) =
      -(c m * φBarNext) := by
  rw [lsqrQ_succ, Matrix.transpose_mul, lsqrGivens_transpose, lsqrEmbedTopLeft_transpose,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
  simp only [lsqrEmbedTopLeft_last_castSucc, zero_mul, Finset.sum_const_zero, zero_add,
    lsqrEmbedTopLeft_last_last, one_mul]
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
    Matrix.col_apply]
  have hlast : Fin.last (m + 1) = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ := by ext; dsimp
  rw [hlast, lsqrGivens_apply]
  simp
  ring

/-- Recursive scalar state `(ρ̄_{j+1}, φ̄_{j+1})` generated from diagonal sequence `α` and
subdiagonal sequence `β` (`β 0 = β₁`, `β (j + 1) = β_{j+2}`). -/
noncomputable def lsqrQRState (α β : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (α 0, β 0)
  | j + 1 =>
    let p := lsqrQRState α β j
    (lsqrRhoBarNext p.1 (β (j + 1)) (α (j + 1)), lsqrPhiBarNext p.1 (β (j + 1)) p.2)

/-- Uneliminated diagonal scalar `ρ̄_{j+1}` at 0-based index `j`. -/
noncomputable def lsqrRhoBarSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ := (lsqrQRState α β j).1

/-- Uneliminated right-hand side scalar `φ̄_{j+1}` at 0-based index `j`. -/
noncomputable def lsqrPhiBarSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ := (lsqrQRState α β j).2

/-- Givens hypotenuse `ρ_{j+1}` at 0-based index `j`. -/
noncomputable def lsqrRhoSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ :=
  lsqrRho (lsqrRhoBarSeq α β j) (β (j + 1))

/-- Givens cosine `c_{j+1}` at 0-based index `j`. -/
noncomputable def lsqrCosSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ :=
  lsqrCos (lsqrRhoBarSeq α β j) (β (j + 1))

/-- Givens sine `s_{j+1}` at 0-based index `j`. -/
noncomputable def lsqrSinSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ :=
  lsqrSin (lsqrRhoBarSeq α β j) (β (j + 1))

/-- Upper bidiagonal superdiagonal `θ_{j+2}` at 0-based index `j`. -/
noncomputable def lsqrThetaSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ :=
  lsqrThetaNext (lsqrRhoBarSeq α β j) (β (j + 1)) (α (j + 1))

/-- Upper bidiagonal right-hand side `φ_{j+1}` at 0-based index `j`. -/
noncomputable def lsqrPhiSeq (α β : ℕ → ℝ) (j : ℕ) : ℝ :=
  lsqrPhi (lsqrRhoBarSeq α β j) (β (j + 1)) (lsqrPhiBarSeq α β j)

/-- Base case `j = 0` for `lsqrQRState`. -/
@[simp, grind =]
theorem lsqrQRState_zero (α β : ℕ → ℝ) : lsqrQRState α β 0 = (α 0, β 0) := by
  rw [lsqrQRState]

/-- Step case `j + 1` for `lsqrQRState`. -/
@[simp, grind =]
theorem lsqrQRState_succ (α β : ℕ → ℝ) (j : ℕ) :
    lsqrQRState α β (j + 1) =
      (lsqrRhoBarNext (lsqrRhoBarSeq α β j) (β (j + 1)) (α (j + 1)),
       lsqrPhiBarNext (lsqrRhoBarSeq α β j) (β (j + 1)) (lsqrPhiBarSeq α β j)) := by
  rw [lsqrQRState, lsqrRhoBarSeq, lsqrPhiBarSeq]

/-- Definitional formula for `lsqrRhoBarSeq`. -/
theorem lsqrRhoBarSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrRhoBarSeq α β j = (lsqrQRState α β j).1 := by rw [lsqrRhoBarSeq]

/-- Base case `j = 0` for `lsqrRhoBarSeq`. -/
@[simp, grind =]
theorem lsqrRhoBarSeq_zero (α β : ℕ → ℝ) : lsqrRhoBarSeq α β 0 = α 0 := by
  rw [lsqrRhoBarSeq, lsqrQRState_zero]

/-- Step case `j + 1` for `lsqrRhoBarSeq`. -/
@[simp, grind =]
theorem lsqrRhoBarSeq_succ (α β : ℕ → ℝ) (j : ℕ) :
    lsqrRhoBarSeq α β (j + 1) =
      lsqrRhoBarNext (lsqrRhoBarSeq α β j) (β (j + 1)) (α (j + 1)) := by
  rw [lsqrRhoBarSeq, lsqrQRState_succ]

/-- Definitional formula for `lsqrPhiBarSeq`. -/
theorem lsqrPhiBarSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrPhiBarSeq α β j = (lsqrQRState α β j).2 := by rw [lsqrPhiBarSeq]

/-- Base case `j = 0` for `lsqrPhiBarSeq`. -/
@[simp, grind =]
theorem lsqrPhiBarSeq_zero (α β : ℕ → ℝ) : lsqrPhiBarSeq α β 0 = β 0 := by
  rw [lsqrPhiBarSeq, lsqrQRState_zero]

/-- Step case `j + 1` for `lsqrPhiBarSeq`. -/
@[simp, grind =]
theorem lsqrPhiBarSeq_succ (α β : ℕ → ℝ) (j : ℕ) :
    lsqrPhiBarSeq α β (j + 1) =
      lsqrPhiBarNext (lsqrRhoBarSeq α β j) (β (j + 1)) (lsqrPhiBarSeq α β j) := by
  rw [lsqrPhiBarSeq, lsqrQRState_succ]

/-- Definitional formula for `lsqrRhoSeq`. -/
theorem lsqrRhoSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrRhoSeq α β j = lsqrRho (lsqrRhoBarSeq α β j) (β (j + 1)) := by rw [lsqrRhoSeq]

/-- Simplification rule for `lsqrRhoSeq`. -/
@[simp, grind =]
theorem lsqrRhoSeq_apply (α β : ℕ → ℝ) (j : ℕ) :
    lsqrRhoSeq α β j = lsqrRho (lsqrRhoBarSeq α β j) (β (j + 1)) := by rw [lsqrRhoSeq]

/-- Definitional formula for `lsqrCosSeq`. -/
theorem lsqrCosSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrCosSeq α β j = lsqrCos (lsqrRhoBarSeq α β j) (β (j + 1)) := by rw [lsqrCosSeq]

/-- Simplification rule for `lsqrCosSeq`. -/
@[simp, grind =]
theorem lsqrCosSeq_apply (α β : ℕ → ℝ) (j : ℕ) :
    lsqrCosSeq α β j = lsqrCos (lsqrRhoBarSeq α β j) (β (j + 1)) := by rw [lsqrCosSeq]

/-- Definitional formula for `lsqrSinSeq`. -/
theorem lsqrSinSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrSinSeq α β j = lsqrSin (lsqrRhoBarSeq α β j) (β (j + 1)) := by rw [lsqrSinSeq]

/-- Simplification rule for `lsqrSinSeq`. -/
@[simp, grind =]
theorem lsqrSinSeq_apply (α β : ℕ → ℝ) (j : ℕ) :
    lsqrSinSeq α β j = lsqrSin (lsqrRhoBarSeq α β j) (β (j + 1)) := by rw [lsqrSinSeq]

/-- Definitional formula for `lsqrThetaSeq`. -/
theorem lsqrThetaSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrThetaSeq α β j = lsqrThetaNext (lsqrRhoBarSeq α β j) (β (j + 1)) (α (j + 1)) := by
  rw [lsqrThetaSeq]

/-- Simplification rule for `lsqrThetaSeq`. -/
@[simp, grind =]
theorem lsqrThetaSeq_apply (α β : ℕ → ℝ) (j : ℕ) :
    lsqrThetaSeq α β j = lsqrThetaNext (lsqrRhoBarSeq α β j) (β (j + 1)) (α (j + 1)) := by
  rw [lsqrThetaSeq]

/-- Definitional formula for `lsqrPhiSeq`. -/
theorem lsqrPhiSeq_def (α β : ℕ → ℝ) (j : ℕ) :
    lsqrPhiSeq α β j = lsqrPhi (lsqrRhoBarSeq α β j) (β (j + 1)) (lsqrPhiBarSeq α β j) := by
  rw [lsqrPhiSeq]

/-- Simplification rule for `lsqrPhiSeq`. -/
@[simp, grind =]
theorem lsqrPhiSeq_apply (α β : ℕ → ℝ) (j : ℕ) :
    lsqrPhiSeq α β j = lsqrPhi (lsqrRhoBarSeq α β j) (β (j + 1)) (lsqrPhiBarSeq α β j) := by
  rw [lsqrPhiSeq]

private theorem lsqrGivens_last_mulVec {k : ℕ} (c s : ℝ) (y : Fin (k + 2) → ℝ) :
    ∀ r : Fin (k + 2),
      (lsqrGivens ⟨k, Nat.lt_succ_self k⟩ c s *ᵥ y) r =
        if r = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc then
          c * y (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc +
            s * y (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ
        else if r = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ then
          s * y (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc -
            c * y (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ
        else y r := by
  intro r
  let j0 : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hne : j0.castSucc ≠ j0.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hr : r = j0.castSucc ∨ r = j0.succ
  · have hpair : (Finset.univ : Finset (Fin (k + 2))).filter
        (fun t : Fin (k + 2) ↦ t = j0.castSucc ∨ t = j0.succ) = {j0.castSucc, j0.succ} := by
      ext t; simp
    rw [← Finset.sum_filter_of_ne (p := fun t ↦ t = j0.castSucc ∨ t = j0.succ)
      fun t _ ht ↦ by
        by_contra hnot
        simp only [not_or] at hnot
        apply ht
        rcases hr with rfl | rfl
        · rw [← Matrix.transpose_apply (M := lsqrGivens j0 c s), lsqrGivens_transpose,
            lsqrGivens_apply_of_ne j0 c s hnot.1 hnot.2,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot.1 h)), zero_mul]
        · rw [← Matrix.transpose_apply (M := lsqrGivens j0 c s), lsqrGivens_transpose,
            lsqrGivens_apply_of_ne j0 c s hnot.1 hnot.2,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot.2 h)), zero_mul]]
    rw [hpair, Finset.sum_pair hne]
    rcases hr with rfl | rfl
    · dsimp only [j0]; simp
    · dsimp only [j0]; simp; ring
  · simp only [not_or] at hr
    rw [Finset.sum_eq_single r
      (fun t _ htr ↦ by rw [lsqrGivens_apply_of_ne j0 c s hr.1 hr.2,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (htr h.symm)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [lsqrGivens_apply_of_ne j0 c s hr.1 hr.2]
    have hr1 : r ≠ ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := hr.1
    have hr2 : r ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := hr.2
    simp [hr1, hr2]

private theorem lsqrGivens_elim_step {ρBar βNext : ℝ} (hρ : lsqrRho ρBar βNext ≠ 0) :
    lsqrCos ρBar βNext * ρBar + lsqrSin ρBar βNext * βNext = lsqrRho ρBar βNext ∧
      lsqrSin ρBar βNext * ρBar - lsqrCos ρBar βNext * βNext = 0 := by
  refine ⟨?_, ?_⟩
  · rw [lsqrCos_apply, lsqrSin_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      ← sq, ← sq, lsqrRho_apply]
    have hnn : 0 ≤ ρBar ^ 2 + βNext ^ 2 := by positivity
    have hne : Real.sqrt (ρBar ^ 2 + βNext ^ 2) ≠ 0 := by simpa [lsqrRho_apply] using hρ
    have hsq : Real.sqrt (ρBar ^ 2 + βNext ^ 2) ^ 2 = ρBar ^ 2 + βNext ^ 2 := Real.sq_sqrt hnn
    conv_lhs => enter [1]; rw [← hsq]
    rw [sq, mul_div_cancel_right₀ _ hne]
  · rw [lsqrCos_apply, lsqrSin_apply]; ring

/-- Joint QR factorization of `[B_k | β₁ e₁]` (`\label{sec:LSQR_deriveLB}`, line 418):
`Q_k * B_k` has top `k × k` block `Matrix.upperBidiag ρ θ` and last row `0`, while
`Q_k *ᵥ (β₁ • Pi.single 0 1)` has top `k` entries `φ` and last entry `φ̄_{k+1}`. -/
theorem lsqrQ_mul_bidiag_and_rhs (α β : ℕ → ℝ) (k : ℕ)
    (hρ : ∀ j < k, lsqrRhoSeq α β j ≠ 0) :
    let Q := lsqrQ (lsqrCosSeq α β) (lsqrSinSeq α β) k
    let Bk := lsqrBidiagMat (fun i : Fin k ↦ α i) (fun i : Fin k ↦ β (i + 1))
    let Rk := Matrix.upperBidiag (fun i : Fin k ↦ lsqrRhoSeq α β i)
      (fun i : Fin (k - 1) ↦ lsqrThetaSeq α β i)
    (∀ (i c : Fin k), (Q * Bk) i.castSucc c = Rk i c) ∧
      (∀ (c : Fin k), (Q * Bk) (Fin.last k) c = 0) ∧
      (∀ (i : Fin k), (Q *ᵥ (β 0 • Pi.single 0 1)) i.castSucc = lsqrPhiSeq α β i) ∧
      ((Q *ᵥ (β 0 • Pi.single 0 1)) (Fin.last k) = lsqrPhiBarSeq α β k) := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c, fun i ↦ Fin.elim0 i, ?_⟩
    simp [lsqrPhiBarSeq, lsqrQRState_zero]
  | succ k ih =>
    obtain ⟨ihTop, ihBot, ihRhsTop, ihRhsBot⟩ := ih (fun j hj ↦ hρ j (Nat.lt_succ_of_lt hj))
    let Qk := lsqrQ (lsqrCosSeq α β) (lsqrSinSeq α β) k
    let Qk1 := lsqrQ (lsqrCosSeq α β) (lsqrSinSeq α β) (k + 1)
    let Bk := lsqrBidiagMat (fun i : Fin k ↦ α i) (fun i : Fin k ↦ β (i + 1))
    let Bk1 := lsqrBidiagMat (fun i : Fin (k + 1) ↦ α i) (fun i : Fin (k + 1) ↦ β (i + 1))
    let Rk := Matrix.upperBidiag (fun i : Fin k ↦ lsqrRhoSeq α β i)
      (fun i : Fin (k - 1) ↦ lsqrThetaSeq α β i)
    let Rk1 := Matrix.upperBidiag (fun i : Fin (k + 1) ↦ lsqrRhoSeq α β i)
      (fun i : Fin k ↦ lsqrThetaSeq α β i)
    have helim := lsqrGivens_elim_step (hρ k (Nat.lt_succ_self k))
    have hmul_col : ∀ col : Fin (k + 1),
        (Qk1 * Bk1).col col =
          lsqrGivens ⟨k, Nat.lt_succ_self k⟩ (lsqrCosSeq α β k) (lsqrSinSeq α β k) *ᵥ
            (lsqrEmbedTopLeft Qk *ᵥ Bk1.col col) := fun col ↦ by
      ext r
      have h1 : Qk1 = lsqrGivens ⟨k, Nat.lt_succ_self k⟩ (lsqrCosSeq α β k)
          (lsqrSinSeq α β k) * lsqrEmbedTopLeft Qk := rfl
      rw [h1, Matrix.mul_assoc, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
      rfl
    have hprev_col : ∀ j : Fin k,
        lsqrEmbedTopLeft Qk *ᵥ Bk1.col j.castSucc = Fin.snoc ((Qk * Bk).col j) 0 := fun j ↦ by
      have hsnoc : Bk1.col j.castSucc = Fin.snoc (Bk.col j) 0 := by
        ext r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simp only [Fin.snoc_last, Matrix.col_apply]
          exact lsqrBidiagMat_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩
        · simp only [Fin.snoc_castSucc, Matrix.col_apply]
          dsimp only [Bk, Bk1]
          by_cases h1 : (i : ℕ) = (j : ℕ)
          · obtain rfl : i = j.castSucc := Fin.ext h1
            rw [lsqrBidiagMat_apply_castSucc, lsqrBidiagMat_apply_castSucc]
            rfl
          · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
            · obtain rfl : i = j.succ := Fin.ext h2
              have hsucc : j.succ.castSucc = (j.castSucc).succ := by ext; rfl
              rw [hsucc, lsqrBidiagMat_apply_succ, lsqrBidiagMat_apply_succ]
              rfl
            · rw [lsqrBidiagMat_apply_of_ne _ _ ⟨by dsimp; exact h1, by dsimp; exact h2⟩,
                lsqrBidiagMat_apply_of_ne _ _ ⟨h1, h2⟩]
      rw [hsnoc, lsqrEmbedTopLeft_mulVec_snoc]
      rfl
    have hlast_col :
        ∀ r : Fin (k + 2),
          (lsqrEmbedTopLeft Qk *ᵥ Bk1.col (Fin.last k)) r =
            if (r : ℕ) = k then lsqrRhoBarSeq α β k
            else if (r : ℕ) = k + 1 then β (k + 1)
            else if (r : ℕ) + 1 = k then lsqrThetaSeq α β (r : ℕ)
            else 0 := by
      have hsingle : Bk1.col (Fin.last k) =
          α k • Pi.single (Fin.last k).castSucc 1 + β (k + 1) • Pi.single (Fin.last k).succ 1 := by
        ext r
        dsimp only [Bk1]
        rw [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases hr1 : r = (Fin.last k).castSucc
        · subst hr1
          have hne : (Fin.last k).castSucc ≠ (Fin.last k).succ :=
            Fin.ne_of_lt Fin.castSucc_lt_succ
          rw [lsqrBidiagMat_apply_castSucc, Pi.single_eq_same, Pi.single_eq_of_ne hne]; simp
        · by_cases hr2 : r = (Fin.last k).succ
          · subst hr2
            have hne : (Fin.last k).succ ≠ (Fin.last k).castSucc :=
              (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
            rw [lsqrBidiagMat_apply_succ, Pi.single_eq_of_ne hne, Pi.single_eq_same]; simp
          · have hrval1 : (r : ℕ) ≠ k := fun h ↦ hr1 (Fin.ext h)
            have hrval2 : (r : ℕ) ≠ k + 1 := fun h ↦ hr2 (Fin.ext h)
            rw [lsqrBidiagMat_apply_of_ne _ _ ⟨hrval1, hrval2⟩,
              Pi.single_eq_of_ne hr1, Pi.single_eq_of_ne hr2]; ring
      intro r
      rw [hsingle, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      cases k with
      | zero =>
        have hQk : Qk = 1 := rfl
        have hρ0 : lsqrRhoBarSeq α β 0 = α 0 := by
          simp [lsqrRhoBarSeq, lsqrQRState_zero]
        have he00 : lsqrEmbedTopLeft Qk 0 0 = 1 := by
          change lsqrEmbedTopLeft Qk (0 : Fin 1).castSucc (0 : Fin 1).castSucc = 1
          rw [lsqrEmbedTopLeft, Matrix.of_apply, Fin.lastCases_castSucc,
            Fin.lastCases_castSucc, hQk]
          rfl
        have he01 : lsqrEmbedTopLeft Qk 0 1 = 0 := by
          change lsqrEmbedTopLeft Qk (0 : Fin 1).castSucc (Fin.last 1) = 0
          rw [lsqrEmbedTopLeft, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        have he10 : lsqrEmbedTopLeft Qk 1 0 = 0 := by
          change lsqrEmbedTopLeft Qk (Fin.last 1) (0 : Fin 1).castSucc = 0
          rw [lsqrEmbedTopLeft, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        have he11 : lsqrEmbedTopLeft Qk 1 1 = 1 := by
          change lsqrEmbedTopLeft Qk (Fin.last 1) (Fin.last 1) = 1
          rw [lsqrEmbedTopLeft, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_last]
        fin_cases r
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hρ0, he00, he01]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, he10, he11]
      | succ m =>
        have hpart1 : (lsqrEmbedTopLeft Qk *ᵥ Pi.single (Fin.last (m + 1)).castSucc 1) r =
            if (r : ℕ) = m + 1 then -(lsqrCosSeq α β m)
            else if (r : ℕ) = m then lsqrSinSeq α β m
            else 0 := by
          have hsnoc1 : (Pi.single (Fin.last (m + 1)).castSucc (1 : ℝ) : Fin (m + 3) → ℝ) =
              Fin.snoc (Pi.single (Fin.last (m + 1)) 1) 0 := by
            ext l
            refine Fin.lastCases ?_ (fun i ↦ ?_) l
            · simp
            · simp only [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj]
          rw [hsnoc1, lsqrEmbedTopLeft_mulVec_snoc]
          have hq : Qk *ᵥ Pi.single (Fin.last (m + 1)) 1 =
              lsqrGivens ⟨m, Nat.lt_succ_self m⟩ (lsqrCosSeq α β m) (lsqrSinSeq α β m) *ᵥ
                (lsqrEmbedTopLeft (lsqrQ (lsqrCosSeq α β) (lsqrSinSeq α β) m) *ᵥ
                  Pi.single (Fin.last (m + 1)) 1) := by
            rw [Matrix.mulVec_mulVec]; rfl
          have hemb : lsqrEmbedTopLeft (lsqrQ (lsqrCosSeq α β) (lsqrSinSeq α β) m) *ᵥ
              Pi.single (Fin.last (m + 1)) 1 = Pi.single (Fin.last (m + 1)) 1 := by
            have hsnoc2 : (Pi.single (Fin.last (m + 1)) (1 : ℝ) : Fin (m + 2) → ℝ) =
                Fin.snoc 0 1 := by
              ext l
              refine Fin.lastCases ?_ (fun i ↦ ?_) l <;> simp
            rw [hsnoc2, lsqrEmbedTopLeft_mulVec_snoc, Matrix.mulVec_zero]
          have hsucc_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
          have hcast_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc =
              (Fin.last m).castSucc := rfl
          refine Fin.lastCases ?_ (fun i ↦ ?_) r
          · simp
          · simp only [Fin.snoc_castSucc, Fin.val_castSucc, hq, hemb, lsqrGivens_last_mulVec,
              hsucc_last, hcast_last]
            by_cases hi1 : (i : ℕ) = m + 1
            · have hi_eq : i = Fin.last (m + 1) := Fin.ext hi1
              rw [hi_eq]; simp [Ne.symm (Fin.castSucc_ne_last (Fin.last m))]
            · by_cases hi2 : (i : ℕ) = m
              · have hi_eq : i = (Fin.last m).castSucc := Fin.ext hi2
                rw [hi_eq]; simp [Fin.castSucc_ne_last]
              · simp [hi1, hi2, Fin.ext_iff]
        have hpart2 : (lsqrEmbedTopLeft Qk *ᵥ Pi.single (Fin.last (m + 1)).succ 1) r =
            if (r : ℕ) = m + 2 then 1 else 0 := by
          have hsnoc : (Pi.single (Fin.last (m + 1)).succ (1 : ℝ) : Fin (m + 3) → ℝ) =
              Fin.snoc 0 1 := by
            ext l
            refine Fin.lastCases ?_ (fun i ↦ ?_) l <;> simp
          rw [hsnoc, lsqrEmbedTopLeft_mulVec_snoc, Matrix.mulVec_zero]
          refine Fin.lastCases ?_ (fun i ↦ ?_) r
          · simp
          · simp [Nat.ne_of_lt i.2]
        rw [hpart1, hpart2]
        have hθm : lsqrSinSeq α β m * α (m + 1) = lsqrThetaSeq α β m := rfl
        have hρm : -(lsqrCosSeq α β m) * α (m + 1) = lsqrRhoBarSeq α β (m + 1) := by
          rw [lsqrRhoBarSeq, lsqrQRState_succ, lsqrRhoBarNext_apply, lsqrCosSeq]
        by_cases hr1 : (r : ℕ) = m + 1
        · split_ifs <;> try omega
          rw [← hρm]; ring
        · by_cases hr2 : (r : ℕ) = m
          · split_ifs <;> try omega
            rw [congrArg (lsqrThetaSeq α β) hr2, ← hθm]; ring
          · by_cases hr3 : (r : ℕ) = m + 2
            · split_ifs; ring
            · split_ifs <;> try omega
              ring
    have htop : ∀ (i c : Fin (k + 1)), (Qk1 * Bk1) i.castSucc c = Rk1 i c := by
      intro i c
      change (Qk1 * Bk1).col c i.castSucc = Rk1 i c
      rw [hmul_col, lsqrGivens_last_mulVec]
      refine Fin.lastCases ?_ (fun j ↦ ?_) c
      · simp only [hlast_col, Fin.val_castSucc, Fin.val_succ]
        by_cases hi : (i : ℕ) = k
        · have hi_eq : i = Fin.last k := Fin.ext hi
          subst hi_eq
          have hcast : (Fin.last k).castSucc =
              (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
          simp only [hcast, ↓reduceIte, Nat.succ_ne_self]
          have : lsqrCosSeq α β k * lsqrRhoBarSeq α β k + lsqrSinSeq α β k * β (k + 1) =
              lsqrRhoSeq α β k := helim.1
          dsimp only [Rk1]
          rw [this, Matrix.upperBidiag_apply_self]
          rfl
        · have hne1 : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc :=
            fun h ↦ hi (congrArg Fin.val h)
          have hne2 : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne1, hne2, ↓reduceIte]
          by_cases hi2 : (i : ℕ) + 1 = k
          · have hne_k1 : (i : ℕ) ≠ k + 1 := by omega
            have h_if : (if (i : ℕ) = k then lsqrRhoBarSeq α β k
              else if (i : ℕ) = k + 1 then β (k + 1)
              else if (i : ℕ) + 1 = k then lsqrThetaSeq α β (i : ℕ)
              else 0) = lsqrThetaSeq α β (i : ℕ) := by
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)),
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_k1 h)),
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi2))]
            have hRk1 : Rk1 i (Fin.last k) = lsqrThetaSeq α β (i : ℕ) := by
              dsimp only [Rk1]
              rw [Matrix.upperBidiag_apply_of_eq_add_one _ _ (by dsimp; omega)]
            rw [h_if, hRk1]
          · have hne_k1 : (i : ℕ) ≠ k + 1 := by omega
            have h_if : (if (i : ℕ) = k then lsqrRhoBarSeq α β k
              else if (i : ℕ) = k + 1 then β (k + 1)
              else if (i : ℕ) + 1 = k then lsqrThetaSeq α β (i : ℕ)
              else 0) = 0 := by
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)),
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_k1 h)),
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hi2 h))]
            have hRk1 : Rk1 i (Fin.last k) = 0 := by
              dsimp only [Rk1]
              exact Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩
            rw [h_if, hRk1]
      · rw [hprev_col]
        by_cases hi : i = Fin.last k
        · subst hi
          have hcast : (Fin.last k).castSucc =
              (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
          have hsucc : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
          simp only [hcast, hsucc, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
          have hRk1 : Rk1 (Fin.last k) j.castSucc = 0 :=
            Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩
          rw [hRk1, show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl,
            Matrix.col_apply, ihBot, mul_zero]
        · have hne1 : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc :=
            fun h ↦ hi (Fin.castSucc_injective _ h)
          have hne2 : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne1, hne2, ↓reduceIte, Fin.snoc_castSucc, Matrix.col_apply]
          obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i = i'.castSucc :=
            ⟨⟨i, by have := i.2; have : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h); omega⟩, by ext; rfl⟩
          dsimp only [Qk, Bk, Rk1]
          rw [ihTop i' j]
          by_cases hij : (j : ℕ) = (i' : ℕ)
          · have : j = i' := Fin.ext hij; subst this; simp
          · by_cases hij2 : (j : ℕ) = (i' : ℕ) + 1
            · rw [Matrix.upperBidiag_apply_of_eq_add_one _ _ hij2,
                Matrix.upperBidiag_apply_of_eq_add_one _ _ (by dsimp; exact hij2)]
              rfl
            · rw [Matrix.upperBidiag_apply_of_ne _ _ ⟨hij, hij2⟩,
                Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; exact hij, by dsimp; exact hij2⟩]
    have hbot : ∀ (c : Fin (k + 1)), (Qk1 * Bk1) (Fin.last (k + 1)) c = 0 := by
      intro c
      change (Qk1 * Bk1).col c (Fin.last (k + 1)) = 0
      rw [hmul_col, lsqrGivens_last_mulVec]
      have hlast : Fin.last (k + 1) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := rfl
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ ≠
          (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc :=
        (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
      simp only [hlast, hne, ↓reduceIte]
      refine Fin.lastCases ?_ (fun j ↦ ?_) c
      · simp only [hlast_col, Fin.val_castSucc, Fin.val_succ, ↓reduceIte, Nat.succ_ne_self]
        exact helim.2
      · have hcast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
            (Fin.last k).castSucc := rfl
        have hsucc : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
        simp only [hprev_col, hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_last, Matrix.col_apply,
          mul_zero, sub_zero]
        rw [ihBot, mul_zero]
    have hrhs_snoc :
        (β 0 • Pi.single 0 (1 : ℝ) : Fin (k + 2) → ℝ) =
          Fin.snoc (β 0 • Pi.single 0 1) 0 := by
      ext r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · simp
      · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = 0 <;> simp [hi, Fin.ext_iff]
    have hrhs_vec :
        lsqrEmbedTopLeft Qk *ᵥ (β 0 • Pi.single 0 1) =
          Fin.snoc (Qk *ᵥ (β 0 • Pi.single 0 1)) 0 := by
      rw [hrhs_snoc, lsqrEmbedTopLeft_mulVec_snoc]
    refine ⟨htop, hbot, fun i ↦ ?_, ?_⟩
    · rw [lsqrQ_succ, ← Matrix.mulVec_mulVec, hrhs_vec, lsqrGivens_last_mulVec]
      by_cases hi : i = Fin.last k
      · subst hi
        have hcast : (Fin.last k).castSucc =
            (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
        have hsucc : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
        simp only [hcast, hsucc, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
        rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl, ihRhsBot]
        rfl
      · have hne1 : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc :=
          fun h ↦ hi (Fin.castSucc_injective _ h)
        have hne2 : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne1, hne2, ↓reduceIte, Fin.snoc_castSucc]
        obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i = i'.castSucc :=
          ⟨⟨i, by have := i.2; have : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h); omega⟩, by ext; rfl⟩
        exact ihRhsTop i'
    · rw [lsqrQ_succ, ← Matrix.mulVec_mulVec, hrhs_vec, lsqrGivens_last_mulVec]
      have hlast : Fin.last (k + 1) = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := rfl
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ ≠
          (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc :=
        (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
      have hcast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
          (Fin.last k).castSucc := rfl
      have hsucc : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
      rw [hlast]
      simp only [hne, ↓reduceIte]
      rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_last, ihRhsBot, mul_zero, sub_zero]
      rfl

/-- **Lemma 1 (`\label{lem:LSQR}`, `\label{eq:mulvk1}`)**: for `k = m + 1 ≥ 1`, without any
global orthogonality assumption `V_kᵀ * V_k = 1` or `U_{k+1}ᵀ * U_{k+1} = 1`, the normal residual
satisfies `Aᵀ *ᵥ (b - A *ᵥ x_k) = -(θ_{k+1} * φ_k) • v_{k+1}`. -/
theorem lsqr_transpose_mulVec_residual {rows cols m : ℕ}
    (A : Matrix (Fin rows) (Fin cols) ℝ) (b : Fin rows → ℝ)
    (V : Matrix (Fin cols) (Fin (m + 1)) ℝ) (U : Matrix (Fin rows) (Fin (m + 2)) ℝ)
    (α β : ℕ → ℝ) (vNext : Fin cols → ℝ) (y : Fin (m + 1) → ℝ) (x : Fin cols → ℝ)
    (hx : x = V *ᵥ y)
    (hRy : Matrix.upperBidiag (fun i : Fin (m + 1) ↦ lsqrRhoSeq α β i)
      (fun i : Fin m ↦ lsqrThetaSeq α β i) *ᵥ y = fun i : Fin (m + 1) ↦ lsqrPhiSeq α β i)
    (hAV : A * V = U * lsqrBidiagMat (fun i : Fin (m + 1) ↦ α i)
      (fun i : Fin (m + 1) ↦ β (i + 1)))
    (hb : β 0 • U.col 0 = b)
    (hAtU : Aᵀ * U = V * (lsqrBidiagMat (fun i : Fin (m + 1) ↦ α i)
      (fun i : Fin (m + 1) ↦ β (i + 1)))ᵀ +
      α (m + 1) • Matrix.vecMulVec vNext (Pi.single (Fin.last (m + 1)) 1))
    (hρ : ∀ j < m + 1, lsqrRhoSeq α β j ≠ 0) :
    Aᵀ *ᵥ (b - A *ᵥ x) = -(lsqrThetaSeq α β m * lsqrPhiSeq α β m) • vNext := by
  let Q := lsqrQ (lsqrCosSeq α β) (lsqrSinSeq α β) (m + 1)
  let Bk := lsqrBidiagMat (fun i : Fin (m + 1) ↦ α i) (fun i : Fin (m + 1) ↦ β (i + 1))
  let e1 : Fin (m + 2) → ℝ := β 0 • Pi.single 0 1
  let blast : Fin (m + 2) → ℝ := lsqrPhiBarSeq α β (m + 1) • Pi.single (Fin.last (m + 1)) 1
  obtain ⟨hQTop, hQBot, hQRhsTop, hQRhsBot⟩ := lsqrQ_mul_bidiag_and_rhs α β (m + 1) hρ
  have hQorth : Qᵀ * Q = 1 :=
    lsqrQ_transpose_mul_self _ _ (m + 1) fun j hj ↦ lsqrCos_sq_add_lsqrSin_sq (hρ j hj)
  have hQdiff : Q *ᵥ (e1 - Bk *ᵥ y) = blast := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    ext r
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [blast, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      have h1 : (Q *ᵥ e1) (Fin.last (m + 1)) = lsqrPhiBarSeq α β (m + 1) := hQRhsBot
      have h2 : ((Q * Bk) *ᵥ y) (Fin.last (m + 1)) = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hQBot j, zero_mul]
      rw [h1, h2, sub_zero]
    · simp only [blast, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
        smul_zero]
      have hrow : ((Q * Bk) *ᵥ y) i.castSucc = (fun r : Fin (m + 1) ↦ lsqrPhiSeq α β r) i := by
        rw [← hRy, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
        dsimp only [Q, Bk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQTop i j]
        rfl
      rw [hQRhsTop i, hrow, sub_self]
  have hdiff : e1 - Bk *ᵥ y = Qᵀ *ᵥ blast := by
    calc e1 - Bk *ᵥ y = (Qᵀ * Q) *ᵥ (e1 - Bk *ᵥ y) := by rw [hQorth, Matrix.one_mulVec]
      _ = Qᵀ *ᵥ (Q *ᵥ (e1 - Bk *ᵥ y)) := by rw [← Matrix.mulVec_mulVec]
      _ = Qᵀ *ᵥ blast := by rw [hQdiff]
  have hBt_diff : Bkᵀ *ᵥ (e1 - Bk *ᵥ y) = 0 := by
    rw [hdiff, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    ext c
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · rw [Matrix.transpose_apply, hQBot c, zero_mul]
    · simp [blast]
  have hres : b - A *ᵥ x = U *ᵥ (e1 - Bk *ᵥ y) := by
    have hUe1 : U *ᵥ e1 = b := by
      dsimp [e1]
      rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, hb]
    rw [← hUe1, hx, Matrix.mulVec_mulVec, hAV, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  have hrank :
      (α (m + 1) • Matrix.vecMulVec vNext (Pi.single (Fin.last (m + 1)) 1)) *ᵥ (Qᵀ *ᵥ blast) =
        -(α (m + 1) * lsqrCosSeq α β m * lsqrPhiBarSeq α β (m + 1)) • vNext := by
    ext r
    rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_eq_single (Fin.last (m + 1))
      (fun j _ hj ↦ by simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one]
    rw [lsqrQ_transpose_mulVec_single_last]
    ring
  have hscalar :
      α (m + 1) * lsqrCosSeq α β m * lsqrPhiBarSeq α β (m + 1) =
        lsqrThetaSeq α β m * lsqrPhiSeq α β m := by
    rw [lsqrThetaSeq, lsqrThetaNext_apply, lsqrPhiSeq, lsqrPhi_apply,
      lsqrPhiBarSeq, lsqrQRState_succ, lsqrPhiBarNext_apply]
    dsimp only [lsqrCosSeq, lsqrSinSeq]
    ring
  calc Aᵀ *ᵥ (b - A *ᵥ x)
      = Aᵀ *ᵥ (U *ᵥ (e1 - Bk *ᵥ y)) := by rw [hres]
    _ = (Aᵀ * U) *ᵥ (e1 - Bk *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = (V * Bkᵀ + α (m + 1) • Matrix.vecMulVec vNext (Pi.single (Fin.last (m + 1)) 1)) *ᵥ
          (e1 - Bk *ᵥ y) := by rw [hAtU]
    _ = V *ᵥ (Bkᵀ *ᵥ (e1 - Bk *ᵥ y)) +
          (α (m + 1) • Matrix.vecMulVec vNext (Pi.single (Fin.last (m + 1)) 1)) *ᵥ
            (Qᵀ *ᵥ blast) := by rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, ← hdiff]
    _ = -(lsqrThetaSeq α β m * lsqrPhiSeq α β m) • vNext := by
        rw [hBt_diff, Matrix.mulVec_zero, zero_add, hrank, hscalar]

end GivensQR

end Papers.arxiv_2305_02044

