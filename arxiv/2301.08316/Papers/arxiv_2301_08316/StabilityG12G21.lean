module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.StabilityG11G22
public import Papers.arxiv_2301_08316.KssBounds

/-!
# Off-Diagonal Gram Block Bounds and Unconditional Stability for Constant Leading Coefficient

Fourier-basis algebraic expansion of the off-diagonal Gram blocks $\hat{G}_{12}$ and
$\hat{G}_{21}$ (including cancellation of the diagonal block $\bar{A} = 0$), uniform
$\ell^\infty$ row-sum bounds linear in $|\Delta t|$, the full $C_N$-operator norm stability
estimate $\|S_N(\Delta t)\|_{C_N} \le 1 + (C_p \|\tilde{p}\|_\infty N + C_q
\|\tilde{q}\|_\infty) |\Delta t|$, and unconditional stability when $p$ is constant.

## Main declarations

* `gram_offdiag_expand`: general matrix identity expanding weighted off-diagonal Gram blocks.
* `lem32`: uniform $\ell^\infty$ row-sum bound for $\hat{G}_{12}$ linear in $|\Delta t|$.
* `gramFourier21_row_sum_le`: uniform $\ell^\infty$ row-sum bound for $\hat{G}_{21}$.
* `thm33`: operator $C_N$-norm bound for $S_N(\Delta t)$ in terms of $\|\tilde{p}\|_\infty N$
  and $\|\tilde{q}\|_\infty$.
* `meanCoeff_const`, `isBandLimited_const`: constant-function API for Fourier mean and
  bandlimitedness.
* `corstab`, `corstab_of_const`: unconditional stability $\|S_N(\Delta t)\|_{C_N} \le 1 + C_q
  \|\tilde{q}\|_\infty |\Delta t|$ for constant leading coefficient $p$.

## Source correspondence

Corresponds to Section 3 (`lem32`, `G12bound`, the `G21` bound at lines 926--928, `thm33`, and
`corstab`) of `Rester_Vasilyeva_Lambers_ETNA.tex`
(`arXiv:2301.08316v2`).

## Formalization notes

* Line 826 uses $|M_{12,\omega}| \le \Delta t / (\bar{p}\omega^2 + \bar{q})$; using the valid
  bound $|M_{12,\omega}| \le 2|\Delta t| / l_{2,\omega}$ gives constants `3` and `5` in the
  off-diagonal linear and quadratic scalar bounds while preserving the exact asymptotic forms of
  `lem32`, `thm33`, and `corstab`.
* Positive definiteness of $C_N$ and non-vanishing denominators $l_{2,\omega} > 0$ require
  strictly positive mean potential $0 < \bar{q}$.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosG12 : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Private Scalar Off-Diagonal Propagator and Slope Bounds -/

section PrivateOffDiagFactors

private lemma kss_offdiag_cancel {dt l : ℝ} (hl : 0 < l) :
    kssFun11 dt l * l * kssFun12 dt l + kssFun21 dt l * kssFun22 dt l = 0 := by
  have hs : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  rw [kssFun11_of_nonneg hl.le, kssFun12_of_pos hl, kssFun21_of_nonneg hl.le,
    kssFun22_def, kssFun11_of_nonneg hl.le]
  field_simp [hs]
  rw [Real.sq_sqrt hl.le]
  ring

private lemma abs_kss12_left_factor_le {dt l : ℝ} (hl : 0 < l) :
    |kssFun11 dt l * l * kssSlope (kssFun12 dt) l +
      kssFun21 dt l * kssSlope (kssFun22 dt) l| ≤ 3 * |dt| := by
  have hs : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  have h1 := abs_kssFun11_le_one (dt := dt) hl.le
  have h2 := abs_kssSlope_kssFun12_le (dt := dt) hl
  have h3 := abs_kssFun21_le_sqrt (dt := dt) hl.le
  have h4 := abs_kssSlope_kssFun22_le_div_sqrt (dt := dt) hl
  calc |kssFun11 dt l * l * kssSlope (kssFun12 dt) l +
        kssFun21 dt l * kssSlope (kssFun22 dt) l|
      ≤ |kssFun11 dt l| * l * |kssSlope (kssFun12 dt) l| +
          |kssFun21 dt l| * |kssSlope (kssFun22 dt) l| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl]
    _ ≤ 1 * l * (2 * |dt| / l) + Real.sqrt l * (|dt| / Real.sqrt l) := by gcongr
    _ = 3 * |dt| := by rw [one_mul, mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hs]; ring

private lemma abs_kss12_right_factor_le {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l * l * kssFun12 dt l +
      kssSlope (kssFun21 dt) l * kssFun22 dt l| ≤ 3 * |dt| := by
  have h1 := abs_kssSlope_kssFun11_le_two_div (dt := dt) hl
  have h2 := abs_kssFun12_le (dt := dt) hl.le
  have h3 := abs_kssSlope_kssFun21_le (dt := dt) hl
  have h4 := abs_kssFun22_le_one (dt := dt) hl.le
  calc |kssSlope (kssFun11 dt) l * l * kssFun12 dt l +
        kssSlope (kssFun21 dt) l * kssFun22 dt l|
      ≤ |kssSlope (kssFun11 dt) l| * l * |kssFun12 dt l| +
          |kssSlope (kssFun21 dt) l| * |kssFun22 dt l| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl]
    _ ≤ (2 / l) * l * |dt| + |dt| * 1 := by gcongr
    _ = 3 * |dt| := by rw [div_mul_cancel₀ _ hl.ne', mul_one]; ring

private lemma abs_kss12_quad_factor_le {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l * l * kssSlope (kssFun12 dt) l +
      kssSlope (kssFun21 dt) l * kssSlope (kssFun22 dt) l| ≤ 5 * |dt| / l := by
  have hs : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  have h1 := abs_kssSlope_kssFun11_le_two_div (dt := dt) hl
  have h2 := abs_kssSlope_kssFun12_le (dt := dt) hl
  have h3 := abs_kssSlope_kssFun21_le_inv_sqrt (dt := dt) hl
  have h4 := abs_kssSlope_kssFun22_le_div_sqrt (dt := dt) hl
  calc |kssSlope (kssFun11 dt) l * l * kssSlope (kssFun12 dt) l +
        kssSlope (kssFun21 dt) l * kssSlope (kssFun22 dt) l|
      ≤ |kssSlope (kssFun11 dt) l| * l * |kssSlope (kssFun12 dt) l| +
          |kssSlope (kssFun21 dt) l| * |kssSlope (kssFun22 dt) l| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl]
    _ ≤ (2 / l) * l * (2 * |dt| / l) + (Real.sqrt l)⁻¹ * (|dt| / Real.sqrt l) := by gcongr
    _ = 5 * |dt| / l := by
        have hsq : (Real.sqrt l)⁻¹ * (|dt| / Real.sqrt l) = |dt| / l := by
          field_simp [hs, hl.ne']; rw [Real.sq_sqrt hl.le, mul_comm |dt| l]
        rw [div_mul_cancel₀ _ hl.ne', hsq]; ring

end PrivateOffDiagFactors

/-! ### 2. Off-Diagonal Gram Block Matrix Expansion -/

section OffDiagGramExpansion

private lemma diag_real_conj {n : Type*} [DecidableEq n] (f : n → ℝ) :
    (diagonal (fun i ↦ (f i : ℂ)))ᴴ = diagonal (fun i ↦ (f i : ℂ)) := by
  rw [diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Algebraic expansion of a weighted off-diagonal Gram block in terms of a Hermitian
perturbation `K`. -/
lemma gram_offdiag_expand {n : Type*} [Fintype n] [DecidableEq n]
    (sL sR w d1 m1 d2 m2 d1' m1' d2' m2' : n → ℝ) {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    diagonal (fun i ↦ (sL i : ℂ)) *
        ((diagonal (fun i ↦ (d1 i : ℂ)) + diagonal (fun i ↦ (m1 i : ℂ)) * K)ᴴ *
          diagonal (fun i ↦ (w i : ℂ)) *
          (diagonal (fun i ↦ (d1' i : ℂ)) + diagonal (fun i ↦ (m1' i : ℂ)) * K) +
         (diagonal (fun i ↦ (d2 i : ℂ)) + diagonal (fun i ↦ (m2 i : ℂ)) * K)ᴴ *
          (diagonal (fun i ↦ (d2' i : ℂ)) + diagonal (fun i ↦ (m2' i : ℂ)) * K)) *
        diagonal (fun i ↦ (sR i : ℂ)) =
      diagonal (fun i ↦ ((sL i * (d1 i * w i * d1' i + d2 i * d2' i) * sR i : ℝ) : ℂ)) +
        diagonal (fun i ↦ ((sL i * (d1 i * w i * m1' i + d2 i * m2' i) : ℝ) : ℂ)) *
          K * diagonal (fun i ↦ (sR i : ℂ)) +
        diagonal (fun i ↦ (sL i : ℂ)) * K *
          diagonal (fun i ↦ (((m1 i * w i * d1' i + m2 i * d2' i) * sR i : ℝ) : ℂ)) +
        diagonal (fun i ↦ (sL i : ℂ)) * K *
          diagonal (fun i ↦ ((m1 i * w i * m1' i + m2 i * m2' i : ℝ) : ℂ)) * K *
          diagonal (fun i ↦ (sR i : ℂ)) := by
  let SL := diagonal fun i ↦ (sL i : ℂ); let SR := diagonal fun i ↦ (sR i : ℂ)
  let W := diagonal fun i ↦ (w i : ℂ)
  let D1 := diagonal fun i ↦ (d1 i : ℂ); let M1 := diagonal fun i ↦ (m1 i : ℂ)
  let D2 := diagonal fun i ↦ (d2 i : ℂ); let M2 := diagonal fun i ↦ (m2 i : ℂ)
  let D1' := diagonal fun i ↦ (d1' i : ℂ); let M1' := diagonal fun i ↦ (m1' i : ℂ)
  let D2' := diagonal fun i ↦ (d2' i : ℂ); let M2' := diagonal fun i ↦ (m2' i : ℂ)
  have halg :
      SL * ((D1 + M1 * K)ᴴ * W * (D1' + M1' * K) + (D2 + M2 * K)ᴴ * (D2' + M2' * K)) * SR =
        SL * (D1 * W * D1' + D2 * D2') * SR + (SL * (D1 * W * M1' + D2 * M2')) * K * SR +
        SL * K * ((M1 * W * D1' + M2 * D2') * SR) +
        SL * K * (M1 * W * M1' + M2 * M2') * K * SR := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, diag_real_conj, diag_real_conj, diag_real_conj,
      diag_real_conj, hK.eq]
    noncomm_ring
  have hd0 : SL * (D1 * W * D1' + D2 * D2') * SR =
      diagonal (fun i ↦ ((sL i * (d1 i * w i * d1' i + d2 i * d2' i) * sR i : ℝ) : ℂ)) := by
    simp only [SL, SR, W, D1, D2, D1', D2', diagonal_mul_diagonal, diagonal_add]
    congr 1; ext i; push_cast; ring
  have hd1 : SL * (D1 * W * M1' + D2 * M2') =
      diagonal (fun i ↦ ((sL i * (d1 i * w i * m1' i + d2 i * m2' i) : ℝ) : ℂ)) := by
    simp only [SL, W, D1, M1', D2, M2', diagonal_mul_diagonal, diagonal_add]
    congr 1; ext i; push_cast; ring
  have hd2 : (M1 * W * D1' + M2 * D2') * SR =
      diagonal (fun i ↦ (((m1 i * w i * d1' i + m2 i * d2' i) * sR i : ℝ) : ℂ)) := by
    simp only [SR, W, D1', M1, D2', M2, diagonal_mul_diagonal, diagonal_add]
    congr 1; ext i; push_cast; ring
  have hd3 : M1 * W * M1' + M2 * M2' =
      diagonal (fun i ↦ ((m1 i * w i * m1' i + m2 i * m2' i : ℝ) : ℂ)) := by
    simp only [W, M1, M1', M2, M2', diagonal_mul_diagonal, diagonal_add]
    congr 1; ext i; push_cast; ring
  rw [halg, hd0, hd1, hd2, hd3]

private lemma gram_offdiag_row_sum_split {n : Type*} [Fintype n]
    (G B C D : Matrix n n ℂ) (i : n) {RB RC RD : ℝ} (hG : G = B + C + D)
    (hB : ∑ k : n, ‖B i k‖ ≤ RB) (hC : ∑ k : n, ‖C i k‖ ≤ RC)
    (hD : ∑ k : n, ‖D i k‖ ≤ RD) : ∑ k : n, ‖G i k‖ ≤ RB + RC + RD := by
  have hrow : ∀ k : n, ‖G i k‖ ≤ ‖B i k‖ + ‖C i k‖ + ‖D i k‖ := fun k ↦ by
    rw [hG]; simp only [Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ∑ k : n, ‖G i k‖
      ≤ ∑ k : n, (‖B i k‖ + ‖C i k‖ + ‖D i k‖) := Finset.sum_le_sum fun k _ ↦ hrow k
    _ = (∑ k, ‖B i k‖) + (∑ k, ‖C i k‖) + (∑ k, ‖D i k‖) := by simp only [Finset.sum_add_distrib]
    _ ≤ RB + RC + RD := by linarith

end OffDiagGramExpansion

/-! ### 3. Off-Diagonal Row-Sum Bounds ($\hat{G}_{12}$ and $\hat{G}_{21}$) -/

section OffDiagRowSums

private lemma offdiag_linear_row_sum_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q)
    (a b : Fin (gridSize M) → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (u v : Fin (gridSize M) → Fin (gridSize M) → Fin (gridSize M))
    (huv : ∀ r k, (u r k = r ∧ v r k = k) ∨ (u r k = k ∧ v r k = r))
    (hbound : ∀ r k, |a r| * |b k| ≤
      C₀ * (Real.sqrt (kssNode (meanCoeff p) (meanCoeff q) (waveFreq M (u r k))))⁻¹)
    (i : Fin (gridSize M)) :
    ∑ k : Fin (gridSize M),
      ‖(diagonal (fun r ↦ (a r : ℂ)) * discWaveOpDiffFourier p q M *
          diagonal (fun r ↦ (b r : ℂ))) i k‖ ≤
      2 * (ωmax : ℝ) * C₀ * (Real.sqrt (meanCoeff p))⁻¹ * fluctSupNorm p * (gridSize M : ℝ) +
        2 * (ωmax : ℝ) * C₀ * (Real.sqrt (meanCoeff q))⁻¹ * fluctSupNorm q := by
  let W : Fin (gridSize M) → Fin (gridSize M) → ℝ := fun r k ↦ |a r| * |b k|
  simp_rw [norm_diag_mul_mat_mul_diag a b (discWaveOpDiffFourier p q M) i]
  refine (sum_discWaveOpDiffFourier_weighted_le M hp_cont hq_cont hp_bl hq_bl
    (W := W) (fun r k ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (A := C₀ * (Real.sqrt (meanCoeff p))⁻¹ * (gridSize M : ℝ))
    (B := C₀ * (Real.sqrt (meanCoeff q))⁻¹) (by positivity) (by positivity)
    (fun r k _ _ _ ↦ by
      have hW := hbound r k
      have hu := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M (u r k))
      have hv := abs_waveFreq_le_gridSize M (v r k)
      have hprod : |(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)| =
          |(waveFreq M (u r k) : ℝ)| * |(waveFreq M (v r k) : ℝ)| := by
        rcases huv r k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; (rw [h1, h2]; ring)]
      calc W r k * |(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|
          = W r k * (|(waveFreq M (u r k) : ℝ)| * |(waveFreq M (v r k) : ℝ)|) := by
            rw [mul_assoc, hprod]
        _ ≤ (C₀ * (Real.sqrt (kssNode (meanCoeff p) (meanCoeff q)
              (waveFreq M (u r k))))⁻¹) *
              (|(waveFreq M (u r k) : ℝ)| * |(waveFreq M (v r k) : ℝ)|) := by
            dsimp only [W]; gcongr
        _ = C₀ * (|(waveFreq M (u r k) : ℝ)| /
              Real.sqrt (kssNode (meanCoeff p) (meanCoeff q) (waveFreq M (u r k)))) *
              |(waveFreq M (v r k) : ℝ)| := by simp only [div_eq_mul_inv]; ring
        _ ≤ C₀ * (Real.sqrt (meanCoeff p))⁻¹ * (gridSize M : ℝ) := by gcongr)
    (fun r k _ _ _ ↦ (hbound r k).trans (mul_le_mul_of_nonneg_left
      (inv_sqrt_kssNode_le hp_pos.le hq_pos (waveFreq M (u r k))) hC₀)) i).trans_eq ?_
  ring

private lemma offdiag_quad_row_sum_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) (dt : ℝ)
    (a b γ : Fin (gridSize M) → ℝ) (ha_nn : ∀ r, 0 ≤ a r) (hb_nn : ∀ r, 0 ≤ b r)
    (hγ : ∀ r, |γ r| ≤ 5 * |dt| / kssNode (meanCoeff p) (meanCoeff q) (waveFreq M r))
    (u v : Fin (gridSize M) → Fin (gridSize M) → Fin (gridSize M))
    (huv : ∀ x z, (u x z = x ∧ v x z = z) ∨ (u x z = z ∧ v x z = x))
    (hab : ∀ x z, a x * b z ≤
      (Real.sqrt (kssNode (meanCoeff p) (meanCoeff q) (waveFreq M (u x z))))⁻¹)
    (i : Fin (gridSize M)) :
    let pbar := meanCoeff p; let qbar := meanCoeff q
    let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
    ∑ k : Fin (gridSize M), ‖(diagonal (fun r ↦ (a r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (γ r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (b r : ℂ))) i k‖ ≤
      20 * (ωmax : ℝ) ^ 2 * (Real.sqrt pbar)⁻¹ ^ 3 * (fluctSupNorm p) ^ 2 * |dt| *
          (gridSize M : ℝ) +
        40 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹ *
          fluctSupNorm p * fluctSupNorm q * |dt| +
        20 * (ωmax : ℝ) ^ 2 * (Real.sqrt qbar)⁻¹ * qbar⁻¹ * (fluctSupNorm q) ^ 2 * |dt| := by
  intro pbar qbar Cw
  let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
  let s : Fin (gridSize M) → ℝ := fun r ↦ (Real.sqrt (l r))⁻¹
  let ω : Fin (gridSize M) → ℝ := fun r ↦ |(waveFreq M r : ℝ)|
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  have hω_div : ∀ r, ω r * s r ≤ (Real.sqrt pbar)⁻¹ := fun r ↦
    (div_eq_mul_inv (ω r) (Real.sqrt (l r))) ▸ abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos _
  have hω_le : ∀ r, ω r ≤ (gridSize M : ℝ) := abs_waveFreq_le_gridSize M
  have hs_le : ∀ r, s r ≤ (Real.sqrt qbar)⁻¹ :=
    fun r ↦ inv_sqrt_kssNode_le hp_pos.le hq_pos (waveFreq M r)
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  have h1_Cw : 1 ≤ Cw := by
    have hnon : 0 ≤ (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar := by
      positivity
    dsimp only [Cw]; linarith
  have hp_inv_sq : (Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹ = pbar⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp_pos.le]
  have hq_inv_sq : (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ = qbar⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hq_pos.le]
  let W : Fin (gridSize M) → Fin (gridSize M) → Fin (gridSize M) → ℝ :=
    fun x r z ↦ a x * |γ r| * b z
  have hW_le : ∀ x r z, W x r z ≤ 5 * |dt| * s (u x z) * s r * s r := fun x r z ↦ by
    have hl_eq : (l r)⁻¹ = s r * s r := by
      dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (hl_pos r).le]
    calc W x r z = (a x * b z) * |γ r| := by dsimp only [W]; ring
      _ ≤ s (u x z) * (5 * |dt| / l r) :=
          mul_le_mul (hab x z) (hγ r) (abs_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = 5 * |dt| * s (u x z) * s r * s r := by rw [div_eq_mul_inv, hl_eq]; ring
  have h1 : ∑ k : Fin (gridSize M), ‖(diagonal (fun r ↦ (a r : ℂ)) *
        discWaveOpDiffFourier p q M * diagonal (fun r ↦ (γ r : ℂ)) *
        discWaveOpDiffFourier p q M * diagonal (fun r ↦ (b r : ℂ))) i k‖ ≤
      ∑ k : Fin (gridSize M), ∑ r : Fin (gridSize M),
        W i r k * ‖discWaveOpDiffFourier p q M i r‖ * ‖discWaveOpDiffFourier p q M r k‖ := by
    refine Finset.sum_le_sum fun k _ ↦
      (norm_diag_mul_mat_diag_mat_diag_le a γ b _ i k).trans_eq ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [W]; rw [abs_of_nonneg (ha_nn i), abs_of_nonneg (hb_nn k)]
  refine (h1.trans (sum_sum_discWaveOpDiffFourier_weighted_le M hp_cont hq_cont hp_bl hq_bl
    (W := W) (fun x r z ↦ mul_nonneg (mul_nonneg (ha_nn x) (abs_nonneg _)) (hb_nn z))
    (App := 5 * |dt| * (Real.sqrt pbar)⁻¹ ^ 3 * (gridSize M : ℝ))
    (Apq := 5 * |dt| * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹)
    (Aqp := 5 * |dt| * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹)
    (Aqq := 5 * |dt| * (Real.sqrt qbar)⁻¹ * qbar⁻¹)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun x r z _ _ _ _ _ _ ↦ by
      have hprod : ω x * ω z = ω (u x z) * ω (v x z) := by
        rcases huv x z with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; (rw [h1, h2]; ring)]
      have hu := hω_div (u x z); have hr := hω_div r; have hv := hω_le (v x z)
      calc W x r z * (ω x * ω r) * (ω r * ω z)
          ≤ (5 * |dt| * s (u x z) * s r * s r) * (ω x * ω r) * (ω r * ω z) := by
            gcongr; exact hW_le x r z
        _ = 5 * |dt| * s (u x z) * s r * s r * (ω x * ω z) * (ω r * ω r) := by ring
        _ = 5 * |dt| * ((ω (u x z) * s (u x z)) * (ω r * s r) * (ω r * s r)) *
              ω (v x z) := by rw [hprod]; ring
        _ ≤ 5 * |dt| * ((Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹) *
              (gridSize M : ℝ) := by gcongr
        _ = 5 * |dt| * (Real.sqrt pbar)⁻¹ ^ 3 * (gridSize M : ℝ) := by ring)
    (fun x r z m₁ hm1 _ _ hφ1 _ ↦ by
      rcases huv x z with ⟨hx, _⟩ | ⟨hz, _⟩
      · have hux := hω_div x; have hr := hω_div r; have hrs := hs_le r
        calc W x r z * (ω x * ω r)
            ≤ (5 * |dt| * s (u x z) * s r * s r) * (ω x * ω r) := by gcongr; exact hW_le x r z
          _ = 5 * |dt| * ((ω x * s x) * (ω r * s r)) * 1 * s r := by rw [hx]; ring
          _ ≤ 5 * |dt| * ((Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹) * Cw *
                (Real.sqrt qbar)⁻¹ := by gcongr
          _ = 5 * |dt| * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹ := by rw [← hp_inv_sq]
      · have hr := hω_div r; have hzs := hs_le z
        have hxr : ω x * s r ≤ (Real.sqrt pbar)⁻¹ * Cw :=
          abs_waveFreq_mul_inv_sqrt_of_abs_sub hp_pos hq_pos
            (abs_abs_waveFreq_sub_le_of_freqBand M hm1 hφ1)
        calc W x r z * (ω x * ω r)
            ≤ (5 * |dt| * s (u x z) * s r * s r) * (ω x * ω r) := by gcongr; exact hW_le x r z
          _ = 5 * |dt| * ((ω x * s r) * (ω r * s r)) * s z := by rw [hz]; ring
          _ ≤ 5 * |dt| * (((Real.sqrt pbar)⁻¹ * Cw) * (Real.sqrt pbar)⁻¹) *
                (Real.sqrt qbar)⁻¹ := by gcongr
          _ = 5 * |dt| * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹ := by rw [← hp_inv_sq]; ring)
    (fun x r z _ _ m₂ hm2 _ hφ2 ↦ by
      rcases huv x z with ⟨hx, _⟩ | ⟨hz, _⟩
      · have hr := hω_div r; have hxs := hs_le x
        have hzr : ω z * s r ≤ (Real.sqrt pbar)⁻¹ * Cw :=
          abs_waveFreq_mul_inv_sqrt_of_abs_sub hp_pos hq_pos
            ((abs_sub_comm _ _).trans_le (abs_abs_waveFreq_sub_le_of_freqBand M hm2 hφ2))
        calc W x r z * (ω r * ω z)
            ≤ (5 * |dt| * s (u x z) * s r * s r) * (ω r * ω z) := by gcongr; exact hW_le x r z
          _ = 5 * |dt| * ((ω r * s r) * (ω z * s r)) * s x := by rw [hx]; ring
          _ ≤ 5 * |dt| * ((Real.sqrt pbar)⁻¹ * ((Real.sqrt pbar)⁻¹ * Cw)) *
                (Real.sqrt qbar)⁻¹ := by gcongr
          _ = 5 * |dt| * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹ := by rw [← hp_inv_sq]; ring
      · have hrz := hω_div z; have hr := hω_div r; have hrs := hs_le r
        calc W x r z * (ω r * ω z)
            ≤ (5 * |dt| * s (u x z) * s r * s r) * (ω r * ω z) := by gcongr; exact hW_le x r z
          _ = 5 * |dt| * ((ω r * s r) * (ω z * s z)) * 1 * s r := by rw [hz]; ring
          _ ≤ 5 * |dt| * ((Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹) * Cw *
                (Real.sqrt qbar)⁻¹ := by gcongr
          _ = 5 * |dt| * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹ := by rw [← hp_inv_sq])
    (fun x r z _ _ _ _ _ _ ↦ by
      have hu := hs_le (u x z); have hr := hs_le r
      calc W x r z ≤ 5 * |dt| * s (u x z) * s r * s r := hW_le x r z
        _ ≤ 5 * |dt| * (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ := by gcongr
        _ = 5 * |dt| * (Real.sqrt qbar)⁻¹ * qbar⁻¹ := by rw [← hq_inv_sq]; ring) i)).trans_eq ?_
  ring

/-- Uniform $\ell^\infty$ row-sum bound for $\hat{G}_{12}$ for bandlimited $p, q$. -/
theorem lem32 (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) :
    ∃ C₁₂p C₁₂q C₁₂p2 C₁₂pq C₁₂q2 : ℝ,
      0 ≤ C₁₂p ∧ 0 ≤ C₁₂q ∧ 0 ≤ C₁₂p2 ∧ 0 ≤ C₁₂pq ∧ 0 ≤ C₁₂q2 ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ) (i : Fin (gridSize M)),
        ∑ k : Fin (gridSize M), ‖gramFourier12 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
          C₁₂p * fluctSupNorm p * |dt| * (gridSize M : ℝ) +
            C₁₂q * fluctSupNorm q * |dt| +
            C₁₂p2 * (fluctSupNorm p) ^ 2 * |dt| * (gridSize M : ℝ) +
            C₁₂pq * fluctSupNorm p * fluctSupNorm q * |dt| +
            C₁₂q2 * (fluctSupNorm q) ^ 2 * |dt| := by
  let pbar := meanCoeff p; let qbar := meanCoeff q
  let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  refine ⟨12 * (ωmax : ℝ) * (Real.sqrt pbar)⁻¹, 12 * (ωmax : ℝ) * (Real.sqrt qbar)⁻¹,
    20 * (ωmax : ℝ) ^ 2 * (Real.sqrt pbar)⁻¹ ^ 3,
    40 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹,
    20 * (ωmax : ℝ) ^ 2 * (Real.sqrt qbar)⁻¹ * qbar⁻¹,
    by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro M _ dt i
  let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  let s : Fin (gridSize M) → ℝ := fun r ↦ (Real.sqrt (l r))⁻¹
  let d1 r := kssFun11 dt (l r); let m1 r := kssSlope (kssFun11 dt) (l r)
  let d2 r := kssFun21 dt (l r); let m2 r := kssSlope (kssFun21 dt) (l r)
  let d1' r := kssFun12 dt (l r); let m1' r := kssSlope (kssFun12 dt) (l r)
  let d2' r := kssFun22 dt (l r); let m2' r := kssSlope (kssFun22 dt) (l r)
  let α r := d1 r * l r * m1' r + d2 r * m2' r
  let β r := m1 r * l r * d1' r + m2 r * d2' r
  let γ r := m1 r * l r * m1' r + m2 r * m2' r
  have hexp : gramFourier12 p q pbar qbar M dt =
      diagonal (fun r ↦ ((s r * α r : ℝ) : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) +
      diagonal (fun r ↦ (s r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ ((β r * 1 : ℝ) : ℂ)) +
      diagonal (fun r ↦ (s r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (γ r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) := by
    have hdiag1 : diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) = 1 := by
      simp only [Complex.ofReal_one, Matrix.diagonal_one]
    have hpre : gramFourier12 p q pbar qbar M dt =
        diagonal (fun r ↦ (s r : ℂ)) *
          ((diagonal (fun r ↦ (d1 r : ℂ)) +
              diagonal (fun r ↦ (m1 r : ℂ)) * discWaveOpDiffFourier p q M)ᴴ *
            diagonal (fun r ↦ (l r : ℂ)) *
            (diagonal (fun r ↦ (d1' r : ℂ)) +
              diagonal (fun r ↦ (m1' r : ℂ)) * discWaveOpDiffFourier p q M) +
           (diagonal (fun r ↦ (d2 r : ℂ)) +
              diagonal (fun r ↦ (m2 r : ℂ)) * discWaveOpDiffFourier p q M)ᴴ *
            (diagonal (fun r ↦ (d2' r : ℂ)) +
              diagonal (fun r ↦ (m2' r : ℂ)) * discWaveOpDiffFourier p q M)) *
          diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) := by
      rw [hdiag1, Matrix.mul_one, gramFourier12_def, kssSubBlockFourier_def,
        kssSubBlockFourier_def, kssSubBlockFourier_def, kssSubBlockFourier_def,
        ← discWaveOpDiffFourier_def, constWaveDiag_def]
      dsimp only [s]; simp only [Complex.ofReal_inv]; rfl
    rw [hpre, gram_offdiag_expand s (fun _ ↦ 1) l d1 m1 d2 m2 d1' m1' d2' m2'
      (discWaveOpDiffFourier_isHermitian p q M)]
    have hdiag0 :
        diagonal (fun r ↦ ((s r * (d1 r * l r * d1' r + d2 r * d2' r) * 1 : ℝ) : ℂ)) = 0 := by
      rw [← Matrix.diagonal_zero (n := Fin (gridSize M)) (α := ℂ)]
      congr 1; ext r; dsimp only [d1, d2, d1', d2']
      rw [kss_offdiag_cancel (hl_pos r), mul_zero, zero_mul, Complex.ofReal_zero]
    rw [hdiag0, zero_add]
  have hB := offdiag_linear_row_sum_le M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    (fun r ↦ s r * α r) (fun _ ↦ 1) (C₀ := 3 * |dt|) (by positivity) (fun r _ ↦ r) (fun _ k ↦ k)
    (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩)
    (fun r _ ↦ by
      have hα := abs_kss12_left_factor_le (dt := dt) (hl_pos r)
      rw [abs_one, mul_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_comm (s r)]
      exact mul_le_mul_of_nonneg_right hα (inv_nonneg.mpr (Real.sqrt_nonneg _))) i
  have hC := offdiag_linear_row_sum_le M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    s (fun r ↦ β r * 1) (C₀ := 3 * |dt|) (by positivity) (fun r _ ↦ r) (fun _ k ↦ k)
    (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩)
    (fun _ k ↦ by
      have hβ := abs_kss12_right_factor_le (dt := dt) (hl_pos k)
      rw [mul_one, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right hβ (inv_nonneg.mpr (Real.sqrt_nonneg _))) i
  have hD := offdiag_quad_row_sum_le (ωmax := ωmax) M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    dt s (fun _ ↦ 1) γ (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) (fun _ ↦ zero_le_one)
    (fun r ↦ abs_kss12_quad_factor_le (hl_pos r)) (fun r _ ↦ r) (fun _ k ↦ k)
    (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩) (fun r _ ↦ (mul_one _).le) i
  exact (gram_offdiag_row_sum_split _ _ _ _ i hexp hB hC hD).trans_eq (by ring)

/-- Uniform $\ell^\infty$ row-sum bound for $\hat{G}_{21}$ for bandlimited $p, q$. -/
theorem gramFourier21_row_sum_le (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) :
    ∃ C₂₁p C₂₁q C₂₁p2 C₂₁pq C₂₁q2 : ℝ,
      0 ≤ C₂₁p ∧ 0 ≤ C₂₁q ∧ 0 ≤ C₂₁p2 ∧ 0 ≤ C₂₁pq ∧ 0 ≤ C₂₁q2 ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ) (i : Fin (gridSize M)),
        ∑ k : Fin (gridSize M), ‖gramFourier21 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
          C₂₁p * fluctSupNorm p * |dt| * (gridSize M : ℝ) +
            C₂₁q * fluctSupNorm q * |dt| +
            C₂₁p2 * (fluctSupNorm p) ^ 2 * |dt| * (gridSize M : ℝ) +
            C₂₁pq * fluctSupNorm p * fluctSupNorm q * |dt| +
            C₂₁q2 * (fluctSupNorm q) ^ 2 * |dt| := by
  let pbar := meanCoeff p; let qbar := meanCoeff q
  let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  refine ⟨12 * (ωmax : ℝ) * (Real.sqrt pbar)⁻¹, 12 * (ωmax : ℝ) * (Real.sqrt qbar)⁻¹,
    20 * (ωmax : ℝ) ^ 2 * (Real.sqrt pbar)⁻¹ ^ 3,
    40 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw * (Real.sqrt qbar)⁻¹,
    20 * (ωmax : ℝ) ^ 2 * (Real.sqrt qbar)⁻¹ * qbar⁻¹,
    by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro M _ dt i
  let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  let s : Fin (gridSize M) → ℝ := fun r ↦ (Real.sqrt (l r))⁻¹
  let d1 r := kssFun12 dt (l r); let m1 r := kssSlope (kssFun12 dt) (l r)
  let d2 r := kssFun22 dt (l r); let m2 r := kssSlope (kssFun22 dt) (l r)
  let d1' r := kssFun11 dt (l r); let m1' r := kssSlope (kssFun11 dt) (l r)
  let d2' r := kssFun21 dt (l r); let m2' r := kssSlope (kssFun21 dt) (l r)
  let α r := d1 r * l r * m1' r + d2 r * m2' r
  let β r := m1 r * l r * d1' r + m2 r * d2' r
  let γ r := m1 r * l r * m1' r + m2 r * m2' r
  have hexp : gramFourier21 p q pbar qbar M dt =
      diagonal (fun r ↦ ((1 * α r : ℝ) : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (s r : ℂ)) +
      diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ ((β r * s r : ℝ) : ℂ)) +
      diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (γ r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (s r : ℂ)) := by
    have hdiag1 : diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) = 1 := by
      simp only [Complex.ofReal_one, Matrix.diagonal_one]
    have hpre : gramFourier21 p q pbar qbar M dt =
        diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) *
          ((diagonal (fun r ↦ (d1 r : ℂ)) +
              diagonal (fun r ↦ (m1 r : ℂ)) * discWaveOpDiffFourier p q M)ᴴ *
            diagonal (fun r ↦ (l r : ℂ)) *
            (diagonal (fun r ↦ (d1' r : ℂ)) +
              diagonal (fun r ↦ (m1' r : ℂ)) * discWaveOpDiffFourier p q M) +
           (diagonal (fun r ↦ (d2 r : ℂ)) +
              diagonal (fun r ↦ (m2 r : ℂ)) * discWaveOpDiffFourier p q M)ᴴ *
            (diagonal (fun r ↦ (d2' r : ℂ)) +
              diagonal (fun r ↦ (m2' r : ℂ)) * discWaveOpDiffFourier p q M)) *
          diagonal (fun r ↦ (s r : ℂ)) := by
      rw [hdiag1, Matrix.one_mul, gramFourier21_def, kssSubBlockFourier_def,
        kssSubBlockFourier_def, kssSubBlockFourier_def, kssSubBlockFourier_def,
        ← discWaveOpDiffFourier_def, constWaveDiag_def]
      dsimp only [s]; simp only [Complex.ofReal_inv]; rfl
    rw [hpre, gram_offdiag_expand (fun _ ↦ 1) s l d1 m1 d2 m2 d1' m1' d2' m2'
      (discWaveOpDiffFourier_isHermitian p q M)]
    have hdiag0 :
        diagonal (fun r ↦ ((1 * (d1 r * l r * d1' r + d2 r * d2' r) * s r : ℝ) : ℂ)) = 0 := by
      rw [← Matrix.diagonal_zero (n := Fin (gridSize M)) (α := ℂ)]
      congr 1; ext r
      have hc : d1 r * l r * d1' r + d2 r * d2' r = 0 := by
        have hswap : d1 r * l r * d1' r + d2 r * d2' r =
            kssFun11 dt (l r) * l r * kssFun12 dt (l r) +
              kssFun21 dt (l r) * kssFun22 dt (l r) := by dsimp only [d1, d2, d1', d2']; ring
        exact hswap ▸ kss_offdiag_cancel (hl_pos r)
      rw [hc, mul_zero, zero_mul, Complex.ofReal_zero]
    rw [hdiag0, zero_add]
  have hB := offdiag_linear_row_sum_le M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    (fun r ↦ 1 * α r) s (C₀ := 3 * |dt|) (by positivity) (fun _ k ↦ k) (fun r _ ↦ r)
    (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩)
    (fun r _ ↦ by
      have hα_eq : α r = kssSlope (kssFun11 dt) (l r) * l r * kssFun12 dt (l r) +
          kssSlope (kssFun21 dt) (l r) * kssFun22 dt (l r) := by
        dsimp only [α, d1, d2, m1', m2']; ring
      have hα : |α r| ≤ 3 * |dt| := hα_eq ▸ abs_kss12_right_factor_le (hl_pos r)
      rw [one_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right hα (inv_nonneg.mpr (Real.sqrt_nonneg _))) i
  have hC := offdiag_linear_row_sum_le M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    (fun _ ↦ 1) (fun r ↦ β r * s r) (C₀ := 3 * |dt|) (by positivity) (fun _ k ↦ k)
    (fun r _ ↦ r) (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩)
    (fun _ k ↦ by
      have hβ_eq : β k = kssFun11 dt (l k) * l k * kssSlope (kssFun12 dt) (l k) +
          kssFun21 dt (l k) * kssSlope (kssFun22 dt) (l k) := by
        dsimp only [β, m1, m2, d1', d2']; ring
      have hβ : |β k| ≤ 3 * |dt| := hβ_eq ▸ abs_kss12_left_factor_le (hl_pos k)
      rw [abs_one, one_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right hβ (inv_nonneg.mpr (Real.sqrt_nonneg _))) i
  have hD := offdiag_quad_row_sum_le (ωmax := ωmax) M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    dt (fun _ ↦ 1) s γ (fun _ ↦ zero_le_one) (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (fun r ↦ by
      have hγ_eq : γ r = kssSlope (kssFun11 dt) (l r) * l r * kssSlope (kssFun12 dt) (l r) +
          kssSlope (kssFun21 dt) (l r) * kssSlope (kssFun22 dt) (l r) := by
        dsimp only [γ, m1, m2, m1', m2']; ring
      exact hγ_eq ▸ abs_kss12_quad_factor_le (hl_pos r))
    (fun _ k ↦ k) (fun r _ ↦ r) (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩) (fun _ k ↦ (one_mul _).le) i
  exact (gram_offdiag_row_sum_split _ _ _ _ i hexp hB hC hD).trans_eq (by ring)

end OffDiagRowSums

/-! ### 4. Stability Theorem and Constant Leading-Coefficient Corollary -/

section StabilityTheorem

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma poly5_quad_le {c₁ c₂ c₃ c₄ c₅ d₁ d₂ e₁ e₂ e₃ P Q N t : ℝ}
    (h1 : c₁ ≤ d₁) (h2 : c₂ ≤ e₁) (h3 : c₃ ≤ d₂) (h4 : c₄ ≤ e₂) (h5 : c₅ ≤ e₃)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    1 + c₁ * P * t ^ 2 * N ^ 2 + c₂ * Q * t ^ 2 + c₃ * P ^ 2 * t ^ 2 * N ^ 2 +
        c₄ * P * Q * t ^ 2 + c₅ * Q ^ 2 * t ^ 2 ≤
      1 + ((d₁ * P + d₂ * P ^ 2) * N ^ 2 + (e₁ * Q + e₂ * P * Q + e₃ * Q ^ 2)) * t ^ 2 := by
  calc 1 + c₁ * P * t ^ 2 * N ^ 2 + c₂ * Q * t ^ 2 + c₃ * P ^ 2 * t ^ 2 * N ^ 2 +
        c₄ * P * Q * t ^ 2 + c₅ * Q ^ 2 * t ^ 2
      ≤ 1 + d₁ * P * t ^ 2 * N ^ 2 + e₁ * Q * t ^ 2 + d₂ * P ^ 2 * t ^ 2 * N ^ 2 +
          e₂ * P * Q * t ^ 2 + e₃ * Q ^ 2 * t ^ 2 := by gcongr
    _ = _ := by ring

private lemma poly5_lin_le {c₁ c₂ c₃ c₄ c₅ a₁ a₂ b₁ b₂ b₃ P Q N t : ℝ}
    (h1 : c₁ ≤ a₁) (h2 : c₂ ≤ b₁) (h3 : c₃ ≤ a₂) (h4 : c₄ ≤ b₂) (h5 : c₅ ≤ b₃)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hN : 0 ≤ N) (ht : 0 ≤ t) :
    c₁ * P * t * N + c₂ * Q * t + c₃ * P ^ 2 * t * N + c₄ * P * Q * t + c₅ * Q ^ 2 * t ≤
      ((a₁ * P + a₂ * P ^ 2) * N + (b₁ * Q + b₂ * P * Q + b₃ * Q ^ 2)) * t := by
  calc c₁ * P * t * N + c₂ * Q * t + c₃ * P ^ 2 * t * N + c₄ * P * Q * t + c₅ * Q ^ 2 * t
      ≤ a₁ * P * t * N + b₁ * Q * t + a₂ * P ^ 2 * t * N + b₂ * P * Q * t + b₃ * Q ^ 2 * t := by
        gcongr
    _ = _ := by ring

/-- Global $C_N$-operator norm bound for the KSS method with bandlimited coefficients $p, q$. -/
theorem thm33 (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) :
    ∃ Cp Cq : ℝ, 0 ≤ Cp ∧ 0 ≤ Cq ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt ≤
          1 + (Cp * fluctSupNorm p * (gridSize M : ℝ) + Cq * fluctSupNorm q) * |dt| := by
  obtain ⟨C₁₁p, C₁₁q, C₁₁p2, C₁₁pq, C₁₁q2, h11p, h11q, h11p2, h11pq, h11q2, h11⟩ :=
    lem31 ωmax hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
  obtain ⟨C₂₂p, C₂₂q, C₂₂p2, C₂₂pq, C₂₂q2, _, _, _, _, _, h22⟩ :=
    gramFourier22_row_sum_le ωmax hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
  obtain ⟨C₁₂p, C₁₂q, C₁₂p2, C₁₂pq, C₁₂q2, h12p, h12q, h12p2, h12pq, h12q2, h12⟩ :=
    lem32 ωmax hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
  obtain ⟨C₂₁p, C₂₁q, C₂₁p2, C₂₁pq, C₂₁q2, _, _, _, _, _, h21⟩ :=
    gramFourier21_row_sum_le ωmax hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
  let P := fluctSupNorm p; let Q := fluctSupNorm q
  have hP_nn : 0 ≤ P := fluctSupNorm_nonneg p; have hQ_nn : 0 ≤ Q := fluctSupNorm_nonneg q
  let A₁ := max C₁₂p C₂₁p; let A₂ := max C₁₂p2 C₂₁p2
  let B₁ := max C₁₂q C₂₁q; let B₂ := max C₁₂pq C₂₁pq; let B₃ := max C₁₂q2 C₂₁q2
  let D₁ := max C₁₁p C₂₂p; let D₂ := max C₁₁p2 C₂₂p2
  let E₁ := max C₁₁q C₂₂q; let E₂ := max C₁₁pq C₂₂pq; let E₃ := max C₁₁q2 C₂₂q2
  have hA1 : 0 ≤ A₁ := le_max_of_le_left h12p; have hA2 : 0 ≤ A₂ := le_max_of_le_left h12p2
  have hB1 : 0 ≤ B₁ := le_max_of_le_left h12q; have hB2 : 0 ≤ B₂ := le_max_of_le_left h12pq
  have hB3 : 0 ≤ B₃ := le_max_of_le_left h12q2
  have hD1 : 0 ≤ D₁ := le_max_of_le_left h11p; have hD2 : 0 ≤ D₂ := le_max_of_le_left h11p2
  have hE1 : 0 ≤ E₁ := le_max_of_le_left h11q; have hE2 : 0 ≤ E₂ := le_max_of_le_left h11pq
  have hE3 : 0 ≤ E₃ := le_max_of_le_left h11q2
  let Cp₁ : ℝ := (A₁ + A₂ * P) / 2; let Cq₁ : ℝ := (B₁ + B₂ * P + B₃ * Q) / 2
  let X : ℝ := D₁ * P + D₂ * P ^ 2; let Y : ℝ := E₁ * Q + E₂ * P * Q + E₃ * Q ^ 2
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hY_nn : 0 ≤ Y := by dsimp only [Y]; positivity
  let Cp₂ : ℝ := if P = 0 then 0 else Real.sqrt X / P
  let Cq₂ : ℝ := if Q = 0 then 0 else Real.sqrt Y / Q
  have hCp1 : 0 ≤ Cp₁ := by dsimp only [Cp₁]; positivity
  have hCq1 : 0 ≤ Cq₁ := by dsimp only [Cq₁]; positivity
  have hCp2 : 0 ≤ Cp₂ := by dsimp only [Cp₂]; split_ifs <;> positivity
  have hCq2 : 0 ≤ Cq₂ := by dsimp only [Cq₂]; split_ifs <;> positivity
  let Cp := max Cp₁ Cp₂; let Cq := max Cq₁ Cq₂
  refine ⟨Cp, Cq, le_max_of_le_left hCp1, le_max_of_le_left hCq1, ?_⟩
  intro M _ dt
  let N : ℝ := (gridSize M : ℝ); have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  let R₁ : ℝ := (A₁ * P + A₂ * P ^ 2) * N + (B₁ * Q + B₂ * P * Q + B₃ * Q ^ 2)
  let R₂ : ℝ := X * N ^ 2 + Y
  have hR2_nn : 0 ≤ R₂ := by dsimp only [R₂]; positivity
  have h11_bd : ∀ i, ∑ k, ‖gramFourier11 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
      1 + R₂ * dt ^ 2 := fun i ↦ (h11 M dt i).trans (poly5_quad_le (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hP_nn hQ_nn)
  have h22_bd : ∀ i, ∑ k, ‖gramFourier22 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
      1 + R₂ * dt ^ 2 := fun i ↦ (h22 M dt i).trans (poly5_quad_le (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hP_nn hQ_nn)
  have h12_bd : ∀ i, ∑ k, ‖gramFourier12 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
      R₁ * |dt| := fun i ↦ (h12 M dt i).trans (poly5_lin_le (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    hP_nn hQ_nn hN_nn (abs_nonneg _))
  have h21_bd : ∀ i, ∑ k, ‖gramFourier21 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
      R₁ * |dt| := fun i ↦ (h21 M dt i).trans (poly5_lin_le (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    hP_nn hQ_nn hN_nn (abs_nonneg _))
  have hsq := cDiscOpNorm_sq_le_l1_inf p q hp_pos.le hq_pos M dt h11_bd h12_bd h21_bd h22_bd
  rw [add_comm (R₁ * |dt|) (1 + R₂ * dt ^ 2), max_self] at hsq
  let R : ℝ := max (Real.sqrt R₂) (R₁ / 2)
  have hR1_le : R₁ ≤ 2 * R := by linarith [le_max_right (Real.sqrt R₂) (R₁ / 2)]
  have hR2_le : R₂ ≤ R ^ 2 := (Real.sq_sqrt hR2_nn).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  have hsq_R : (cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt) ^ 2 ≤ (1 + R * |dt|) ^ 2 :=
    calc (cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt) ^ 2
        ≤ 1 + R₁ * |dt| + R₂ * |dt| ^ 2 := by rw [sq_abs]; linarith
      _ ≤ 1 + (2 * R) * |dt| + R ^ 2 * |dt| ^ 2 := by gcongr
      _ = (1 + R * |dt|) ^ 2 := by ring
  have hnorm_le_R : cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt ≤ 1 + R * |dt| := by
    have h0 : 0 ≤ cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt := by
      rw [cDiscOpNorm_def]; exact norm_nonneg _
    have h1 : 0 ≤ 1 + R * |dt| := by
      have : 0 ≤ R := le_max_of_le_left (Real.sqrt_nonneg _); positivity
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq h1]
    exact Real.sqrt_le_sqrt hsq_R
  have hR1_half : R₁ / 2 ≤ Cp * P * N + Cq * Q := by
    have hCp : Cp₁ ≤ Cp := le_max_left _ _; have hCq : Cq₁ ≤ Cq := le_max_left _ _
    calc R₁ / 2 = Cp₁ * P * N + Cq₁ * Q := by dsimp only [R₁, Cp₁, Cq₁]; ring
      _ ≤ Cp * P * N + Cq * Q := by gcongr
  have hsqrtX_eq : Real.sqrt X = Cp₂ * P := by
    dsimp only [Cp₂]; split_ifs with hP0
    · have hX0 : X = 0 := by dsimp only [X]; rw [hP0]; ring
      rw [hX0, Real.sqrt_zero, zero_mul]
    · rw [div_mul_cancel₀ _ hP0]
  have hsqrtY_eq : Real.sqrt Y = Cq₂ * Q := by
    dsimp only [Cq₂]; split_ifs with hQ0
    · have hY0 : Y = 0 := by dsimp only [Y]; rw [hQ0]; ring
      rw [hY0, Real.sqrt_zero, zero_mul]
    · rw [div_mul_cancel₀ _ hQ0]
  have hR2_sqrt : Real.sqrt R₂ ≤ Cp * P * N + Cq * Q := by
    have hCp : Cp₂ ≤ Cp := le_max_right _ _; have hCq : Cq₂ ≤ Cq := le_max_right _ _
    calc Real.sqrt R₂ = Real.sqrt (X * N ^ 2 + Y) := rfl
      _ ≤ Real.sqrt (X * N ^ 2) + Real.sqrt Y :=
          sqrt_add_le (mul_nonneg hX_nn (sq_nonneg N)) hY_nn
      _ = Real.sqrt X * N + Real.sqrt Y := by rw [Real.sqrt_mul hX_nn, Real.sqrt_sq hN_nn]
      _ = Cp₂ * P * N + Cq₂ * Q := by rw [hsqrtX_eq, hsqrtY_eq]
      _ ≤ Cp * P * N + Cq * Q := by gcongr
  have hR_le : R ≤ Cp * P * N + Cq * Q := max_le hR2_sqrt hR1_half
  calc cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt
      ≤ 1 + R * |dt| := hnorm_le_R
    _ ≤ 1 + (Cp * fluctSupNorm p * (gridSize M : ℝ) + Cq * fluctSupNorm q) * |dt| := by
        dsimp only [P, Q, N] at hR_le; gcongr

/-- Mean Fourier coefficient of a constant function on the circle equals the constant. -/
lemma meanCoeff_const (c : ℝ) : meanCoeff (fun _ : AddCircle (2 * π) ↦ c) = c := by
  rw [meanCoeff_def]
  have hfc : fourierCoeff (fun _ : AddCircle (2 * π) ↦ (c : ℂ)) 0 = (c : ℂ) := by
    simp [fourierCoeff_const]
  rw [hfc, Complex.ofReal_re]

/-- Every constant function on the circle is bandlimited for any cutoff `ωmax`. -/
lemma isBandLimited_const (ωmax : ℕ) (c : ℝ) :
    IsBandLimited ωmax (fun _ : AddCircle (2 * π) ↦ c) := by
  rw [isBandLimited_def]
  intro ω hω
  have hne : ω ≠ 0 := by intro h0; subst h0; simp at hω; omega
  have h0ne : (0 : ℤ) ≠ ω := hne.symm
  simp [fourierCoeff_const, h0ne]

/-- Unconditional $C_N$-stability of the KSS method when the leading coefficient $p$ is a
positive constant. -/
theorem corstab (ωmax : ℕ) {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm (fun _ ↦ pbar) q pbar (meanCoeff q) M dt ≤
          1 + Cq * fluctSupNorm q * |dt| := by
  have hp_mean : meanCoeff (fun _ ↦ pbar) = pbar := meanCoeff_const pbar
  have hp_pos : 0 < meanCoeff (fun _ ↦ pbar) := by rw [hp_mean]; exact hpbar
  obtain ⟨Cp, Cq, _, hCq, hstab⟩ :=
    thm33 ωmax continuous_const hq_cont hp_pos hq_pos (isBandLimited_const ωmax pbar) hq_bl
  refine ⟨Cq, hCq, fun M _ dt ↦ ?_⟩
  have h := hstab M dt
  rw [hp_mean, fluctSupNorm_const, mul_zero, zero_mul, zero_add] at h
  exact h

/-- Unconditional $C_N$-stability of the KSS method for an arbitrary constant periodic function
$p$ with positive mean. -/
theorem corstab_of_const (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_const : ∀ x y, p x = p y) (hp_pos : 0 < meanCoeff p)
    (hq_cont : Continuous q) (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt ≤
          1 + Cq * fluctSupNorm q * |dt| := by
  have hp_eq : p = fun _ ↦ p 0 := funext fun x ↦ hp_const x 0
  have hp_mean : meanCoeff p = p 0 := by rw [hp_eq, meanCoeff_const]
  have hp0 : 0 < p 0 := by rw [← hp_mean]; exact hp_pos
  obtain ⟨Cq, hCq, hstab⟩ := corstab ωmax hp0 hq_cont hq_pos hq_bl
  refine ⟨Cq, hCq, fun M _ dt ↦ ?_⟩
  rw [hp_mean, hp_eq]
  exact hstab M dt

end StabilityTheorem

end Papers.arxiv_2301_08316
