/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.LaxEigenfunctions

/-!
# Band-Edge Reductions and Complete Periodic Hardy Lax Eigenfunction Sequence

This module formalizes the explicit band-edge wavefunctions and exact zero-mean characterizations
(P1)–(P2) at $\lambda_0$ and $\mu_0$ together with the complete $(2\pi/k)$-periodic Hardy
eigenfunction sequence $\{ \psi_n \}_{n=0}^\infty$ for `laxOpPeriodic` (and `laxOp` for
$n \ge 1$) from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the
Benjamin–Ono equation on the traveling periodic background* (`arXiv:2312.10268v1`), proved under
standard Lean axioms.

## Mathematical notes on periodic Hardy eigenfunctions

1. **Zero-mean characterizations at $\lambda_0$ and $\mu_0$**: Among the boundedness-selected
   $(2\pi/k)$-periodic branches $(m^+, m^-)$, $m^-$ has zero mean over $[0, 2\pi/k]$ if and only
   if $\lambda = \lambda_0 = -(c_0 + k)/2$ (`laxBranchMinus_integral_eq_zero_iff`), while $m^+$
   has zero mean over $[0, 2\pi/k]$ if and only if $\lambda = \mu_0 = -(c_0 - k)/2$
   (`laxBranchPlus_integral_eq_zero_iff`).
2. **Complete periodic Hardy eigenfunction sequence**: For every $n \ge 0$,
   `laxEigenfunctionSeq k φ ξ₀ n · t` is nonzero, $(2\pi/k)$-periodic, analytic and uniformly
   bounded on $\mathbb{C}^+$, satisfies $P^+_L \psi_n = \psi_n$, and solves
   $L_{u, L} \psi_n = \lambda_n \psi_n$ (`laxEigenfunctionSeq_isPeriodicLaxEigenfunction`). For
   every $n \ge 1$, the real-line operator equation $L_u \psi_n = \lambda_n \psi_n$ also holds
   (`laxEigenfunctionSeq_isLaxEigenfunction`).

## Main declarations

- `Papers.arxiv_2312_10268.laxBranch_at_bandZeroEnd`,
  `Papers.arxiv_2312_10268.laxBranch_at_bandZeroRightEnd`: explicit band-edge branch formulas
  (Eqs. (22)–(23)) at $\lambda_0$ and $\mu_0$.
- `Papers.arxiv_2312_10268.laxBranchMinus_integral_eq_zero_iff`,
  `Papers.arxiv_2312_10268.laxBranchPlus_integral_eq_zero_iff`: exact zero-mean equivalences
  (P1)–(P2) at $\lambda_0$ and $\mu_0$.
- `Papers.arxiv_2312_10268.laxEigenfunctionSeq`,
  `Papers.arxiv_2312_10268.laxEigenfunctionSeqC`: periodic Hardy eigenfunction sequence
  $\{\psi_n\}_{n=0}^\infty$ and its $\mathbb{C}^+$-analytic continuation.
- `Papers.arxiv_2312_10268.projPlusPeriodic_laxEigenfunctionSeq`,
  `Papers.arxiv_2312_10268.laxEigenfunctionSeq_isPeriodicLaxEigenfunction`,
  `Papers.arxiv_2312_10268.laxEigenfunctionSeq_isLaxEigenfunction`: Hardy projection invariance
  and full eigenvalue theorems for `laxOpPeriodic` ($n \ge 0$) and `laxOp` ($n \ge 1$).

## Source correspondence

- `BObreathersRev.tex`, lines 354–371 and 415–429 (Section 3,
  Eqs. (17)–(18), Eqs. (22)–(23), and properties (P1)–(P2) for $\lambda_0, \mu_0$).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology MeasureTheory Complex Real

/-! ### Band-Edge Reductions and Zero-Mean Characterizations at `λ₀` and `μ₀` -/

private theorem inv_div_one_add_inv {w : ℂ} (hw : w ≠ 0) :
    w⁻¹ / (1 + w⁻¹) = 1 / (1 + w) := by
  calc w⁻¹ / (1 + w⁻¹)
      = (w⁻¹ * w) / ((1 + w⁻¹) * w) := (mul_div_mul_right _ _ hw).symm
    _ = 1 / (1 + w) := by rw [inv_mul_cancel₀ hw, one_add_mul, inv_mul_cancel₀ hw, add_comm]

private theorem div_one_add_eq_one_div_one_add_inv {w : ℂ} (hw : w ≠ 0) :
    w / (1 + w) = 1 / (1 + w⁻¹) := by
  rw [← inv_inv w, inv_div_one_add_inv (inv_ne_zero hw), inv_inv]

/-- Explicit evaluation of `laxBranchPlus` and `laxBranchMinus` at the lowest left band endpoint
`λ₀ = laxBandZeroEnd k φ`. -/
theorem laxBranch_at_bandZeroEnd (k φ ξ : ℝ) :
    laxBranchPlus k φ (laxBandZeroEnd k φ) ξ = (-2 * (k : ℂ)) / (1 + wPlusC k φ ξ) ∧
    laxBranchMinus k φ (laxBandZeroEnd k φ) ξ = (-2 * (k : ℂ)) / (1 + wMinusC k φ ξ) ∧
    laxBranchMinus k φ (laxBandZeroEnd k φ) ξ =
      (-2 * (k : ℂ)) * (wMinusC k φ ξ)⁻¹ / (1 + (wMinusC k φ ξ)⁻¹) := by
  have h1 : 2 * laxBandZeroEnd k φ + c0 k φ - k = -2 * k := by
    rw [laxBandZeroEnd_def]; ring
  have h2 : 2 * laxBandZeroEnd k φ + c0 k φ + k = 0 := by
    rw [laxBandZeroEnd_def]; ring
  have hP : laxBranchPlus k φ (laxBandZeroEnd k φ) ξ =
      (-2 * (k : ℂ)) / (1 + wPlusC k φ ξ) := by
    rw [laxBranchPlus_def, laxBranchPlusC_def, h1, h2]
    push_cast; simp
  have hM : laxBranchMinus k φ (laxBandZeroEnd k φ) ξ =
      (-2 * (k : ℂ)) / (1 + wMinusC k φ ξ) := by
    rw [laxBranchMinus_def, laxBranchMinusC_def, h1, h2]
    push_cast; simp
  refine ⟨hP, hM, ?_⟩
  have hw_ne : wMinusC k φ (ξ : ℂ) ≠ 0 := by rw [wMinusC_def]; exact Complex.exp_ne_zero _
  rw [hM, div_eq_mul_one_div, ← inv_div_one_add_inv hw_ne, ← mul_div_assoc]

/-- Explicit evaluation of `laxBranchPlus` and `laxBranchMinus` at the lowest right band endpoint
`μ₀ = laxBandZeroRightEnd k φ`. -/
theorem laxBranch_at_bandZeroRightEnd (k φ ξ : ℝ) :
    laxBranchPlus k φ (laxBandZeroRightEnd k φ) ξ =
      (2 * (k : ℂ)) * wPlusC k φ ξ / (1 + wPlusC k φ ξ) ∧
    laxBranchMinus k φ (laxBandZeroRightEnd k φ) ξ =
      (2 * (k : ℂ)) * wMinusC k φ ξ / (1 + wMinusC k φ ξ) ∧
    laxBranchMinus k φ (laxBandZeroRightEnd k φ) ξ =
      (2 * (k : ℂ)) / (1 + (wMinusC k φ ξ)⁻¹) := by
  have h1 : 2 * laxBandZeroRightEnd k φ + c0 k φ - k = 0 := by
    rw [laxBandZeroRightEnd_def]; ring
  have h2 : 2 * laxBandZeroRightEnd k φ + c0 k φ + k = 2 * k := by
    rw [laxBandZeroRightEnd_def]; ring
  have hP : laxBranchPlus k φ (laxBandZeroRightEnd k φ) ξ =
      (2 * (k : ℂ)) * wPlusC k φ ξ / (1 + wPlusC k φ ξ) := by
    rw [laxBranchPlus_def, laxBranchPlusC_def, h1, h2]
    push_cast; simp [mul_assoc]
  have hM : laxBranchMinus k φ (laxBandZeroRightEnd k φ) ξ =
      (2 * (k : ℂ)) * wMinusC k φ ξ / (1 + wMinusC k φ ξ) := by
    rw [laxBranchMinus_def, laxBranchMinusC_def, h1, h2]
    push_cast; simp [mul_assoc]
  refine ⟨hP, hM, ?_⟩
  have hw_ne : wMinusC k φ (ξ : ℂ) ≠ 0 := by rw [wMinusC_def]; exact Complex.exp_ne_zero _
  rw [hM, mul_div_assoc, div_one_add_eq_one_div_one_add_inv hw_ne, ← mul_div_assoc, mul_one]

private theorem integral_wPlus_div_one_add {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (α : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      wPlusC k φ ((x - α : ℝ) : ℂ) / (1 + wPlusC k φ ((x - α : ℝ) : ℂ)) = 0 := by
  have h := integral_exp_div_one_add_exp (k := k) (φ := φ) hk hφ (Or.inl rfl) α
  simpa only [wPlusC_def, ofReal_one, one_mul] using h

private theorem integral_one_div_one_add_wMinus {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (α : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      (1 : ℂ) / (1 + wMinusC k φ ((x - α : ℝ) : ℂ)) = 0 := by
  have h := integral_exp_div_one_add_exp (k := k) (φ := φ) hk hφ (Or.inr rfl) α
  have hfun : (fun x : ℝ ↦
      Complex.exp ((-1 : ℂ) * I * (k : ℂ) * ((x - α : ℝ) : ℂ) - (φ : ℂ)) /
        (1 + Complex.exp ((-1 : ℂ) * I * (k : ℂ) * ((x - α : ℝ) : ℂ) - (φ : ℂ)))) =
      fun x : ℝ ↦ (1 : ℂ) / (1 + wMinusC k φ ((x - α : ℝ) : ℂ)) := by
    ext x
    have hw_inv :
        Complex.exp ((-1 : ℂ) * I * (k : ℂ) * ((x - α : ℝ) : ℂ) - (φ : ℂ)) =
          (wMinusC k φ ((x - α : ℝ) : ℂ))⁻¹ := by
      rw [wMinusC_def, ← Complex.exp_neg]; congr 1; ring
    have hw_ne : wMinusC k φ ((x - α : ℝ) : ℂ) ≠ 0 := by
      rw [wMinusC_def]; exact Complex.exp_ne_zero _
    rw [hw_inv, inv_div_one_add_inv hw_ne]
  rw [← hfun]
  simpa only [ofReal_neg, ofReal_one] using h

/-- **Property (P1) at `n = 0`**:
for `k, φ > 0`, `laxBranchMinus k φ lam` has zero mean over `[0, 2 π / k]` if and only if
`lam = laxBandZeroEnd k φ`. -/
theorem laxBranchMinus_integral_eq_zero_iff {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ) :
    (∫ ξ in (0 : ℝ)..(2 * Real.pi / k), laxBranchMinus k φ lam ξ = 0) ↔
      lam = laxBandZeroEnd k φ := by
  let a : ℂ := ((2 * lam + c0 k φ - k : ℝ) : ℂ)
  let b : ℂ := ((2 * lam + c0 k φ + k : ℝ) : ℂ)
  have hrew : (fun ξ : ℝ ↦ laxBranchMinus k φ lam ξ) =
      fun ξ : ℝ ↦ b - (b - a) * ((1 : ℂ) / (1 + wMinusC k φ ((ξ - 0 : ℝ) : ℂ))) := by
    ext ξ
    have hne : 1 + wMinusC k φ (ξ : ℂ) ≠ 0 := one_add_wMinusC_ne_zero hk hφ (by simp)
    rw [laxBranchMinus_def, laxBranchMinusC_def, sub_zero]
    change (a + b * wMinusC k φ (ξ : ℂ)) / (1 + wMinusC k φ (ξ : ℂ)) = _
    field_simp [hne]; ring
  have hc : Continuous (fun ξ : ℝ ↦ wMinusC k φ ((ξ - 0 : ℝ) : ℂ)) := by
    simp_rw [wMinusC_def]; fun_prop
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ (1 : ℂ) / (1 + wMinusC k φ ((ξ - 0 : ℝ) : ℂ))) volume 0 (2 * Real.pi / k) :=
    ContinuousOn.intervalIntegrable fun ξ _ ↦ ContinuousAt.continuousWithinAt <|
      continuousAt_const.div (continuousAt_const.add hc.continuousAt)
        (one_add_wMinusC_ne_zero hk hφ (by simp))
  rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const (hint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_one_div_one_add_wMinus hk hφ 0, mul_zero, sub_zero, sub_zero, Complex.real_smul]
  have hL : ((2 * Real.pi / k : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (div_pos (by positivity) hk).ne'
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hL)]
  dsimp only [b]
  rw [ofReal_eq_zero, laxBandZeroEnd_def]
  constructor <;> intro h <;> linarith

/-- **Property (P2) at `n = 0`**:
for `k, φ > 0`, `laxBranchPlus k φ lam` has zero mean over `[0, 2 π / k]` if and only if
`lam = laxBandZeroRightEnd k φ`. -/
theorem laxBranchPlus_integral_eq_zero_iff {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (lam : ℝ) :
    (∫ ξ in (0 : ℝ)..(2 * Real.pi / k), laxBranchPlus k φ lam ξ = 0) ↔
      lam = laxBandZeroRightEnd k φ := by
  let a : ℂ := ((2 * lam + c0 k φ - k : ℝ) : ℂ)
  let b : ℂ := ((2 * lam + c0 k φ + k : ℝ) : ℂ)
  have hrew : (fun ξ : ℝ ↦ laxBranchPlus k φ lam ξ) =
      fun ξ : ℝ ↦ a + (b - a) * (wPlusC k φ ((ξ - 0 : ℝ) : ℂ) /
        (1 + wPlusC k φ ((ξ - 0 : ℝ) : ℂ))) := by
    ext ξ
    have hne : 1 + wPlusC k φ (ξ : ℂ) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp)
    rw [laxBranchPlus_def, laxBranchPlusC_def, sub_zero]
    change (a + b * wPlusC k φ (ξ : ℂ)) / (1 + wPlusC k φ (ξ : ℂ)) = _
    field_simp [hne]; ring
  have hc : Continuous (fun ξ : ℝ ↦ wPlusC k φ ((ξ - 0 : ℝ) : ℂ)) := by
    simp_rw [wPlusC_def]; fun_prop
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ wPlusC k φ ((ξ - 0 : ℝ) : ℂ) / (1 + wPlusC k φ ((ξ - 0 : ℝ) : ℂ)))
      volume 0 (2 * Real.pi / k) :=
    ContinuousOn.intervalIntegrable fun ξ _ ↦ ContinuousAt.continuousWithinAt <|
      hc.continuousAt.div (continuousAt_const.add hc.continuousAt)
        (one_add_wPlusC_ne_zero hk hφ (by simp))
  rw [hrew, intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_wPlus_div_one_add hk hφ 0, mul_zero, add_zero, sub_zero, Complex.real_smul]
  have hL : ((2 * Real.pi / k : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (div_pos (by positivity) hk).ne'
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hL)]
  dsimp only [a]
  rw [ofReal_eq_zero, laxBandZeroRightEnd_def]
  constructor <;> intro h <;> linarith

/-! ### Complete Periodic Hardy Eigenfunction Sequence -/

/-- Complete `(2 π / k)`-periodic Hardy eigenfunction sequence `{ψ_n}_{n=0}^∞` of
`laxOpPeriodic (2 * Real.pi / k) (fun x ↦ periodicWave k φ ξ₀ x t)` corresponding to
`laxEigenvalueSeq k φ n`. -/
@[expose] noncomputable def laxEigenfunctionSeq (k φ ξ₀ : ℝ) : ℕ → ℝ → ℝ → ℂ
  | 0 => fun x t ↦ laxBranchPlus k φ (laxBandZeroEnd k φ) (twCoord (c0 k φ) ξ₀ x t)
  | n + 1 => laxZeroMinusWavePlus k φ ξ₀ ((n : ℝ) * k)

@[simp] theorem laxEigenfunctionSeq_zero (k φ ξ₀ x t : ℝ) :
    laxEigenfunctionSeq k φ ξ₀ 0 x t =
      laxBranchPlus k φ (laxBandZeroEnd k φ) (twCoord (c0 k φ) ξ₀ x t) := rfl

@[simp] theorem laxEigenfunctionSeq_succ (k φ ξ₀ : ℝ) (n : ℕ) (x t : ℝ) :
    laxEigenfunctionSeq k φ ξ₀ (n + 1) x t =
      laxZeroMinusWavePlus k φ ξ₀ ((n : ℝ) * k) x t := rfl

/-- Complexified upper-half-plane spatial extension `ψ_n(z, t)` of `laxEigenfunctionSeq`. -/
@[expose] noncomputable def laxEigenfunctionSeqC (k φ ξ₀ : ℝ) : ℕ → ℂ → ℝ → ℂ
  | 0 => fun z t ↦ laxBranchPlusC k φ (laxBandZeroEnd k φ) (twCoordC (c0 k φ) ξ₀ z t)
  | n + 1 => laxZeroMinusWavePlusC k φ ξ₀ ((n : ℝ) * k)

@[simp] theorem laxEigenfunctionSeqC_zero (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    laxEigenfunctionSeqC k φ ξ₀ 0 z t =
      laxBranchPlusC k φ (laxBandZeroEnd k φ) (twCoordC (c0 k φ) ξ₀ z t) := rfl

@[simp] theorem laxEigenfunctionSeqC_succ (k φ ξ₀ : ℝ) (n : ℕ) (z : ℂ) (t : ℝ) :
    laxEigenfunctionSeqC k φ ξ₀ (n + 1) z t =
      laxZeroMinusWavePlusC k φ ξ₀ ((n : ℝ) * k) z t := rfl

@[simp] theorem laxEigenfunctionSeqC_ofReal (k φ ξ₀ : ℝ) (n : ℕ) (x t : ℝ) :
    laxEigenfunctionSeqC k φ ξ₀ n (x : ℂ) t = laxEigenfunctionSeq k φ ξ₀ n x t := by
  rcases n with _ | n <;> simp

/-- Spatial `(2 π / k)`-periodicity of `laxEigenfunctionSeq` for every `n : ℕ`. -/
theorem laxEigenfunctionSeq_periodic {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ : ℝ) (n : ℕ) (x t : ℝ) :
    laxEigenfunctionSeq k φ ξ₀ n (x + 2 * Real.pi / k) t =
      laxEigenfunctionSeq k φ ξ₀ n x t := by
  rcases n with _ | m
  · simp only [laxEigenfunctionSeq_zero]
    rw [show twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t =
      twCoord (c0 k φ) ξ₀ x t + 2 * Real.pi / k by rw [twCoord_def, twCoord_def]; ring]
    exact laxBranchPlus_periodic hk φ (laxBandZeroEnd k φ) _
  · simp only [laxEigenfunctionSeq_succ]
    exact ((laxZeroMinusWavePlus_periodic_iff hk hφ (by positivity) ξ₀ t).mpr ⟨m, rfl⟩) x

/-- Everywhere nonvanishing of `laxEigenfunctionSeq` for every `n : ℕ`. -/
theorem laxEigenfunctionSeq_ne_zero {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ : ℝ) (n : ℕ) (x t : ℝ) :
    laxEigenfunctionSeq k φ ξ₀ n x t ≠ 0 := by
  rcases n with _ | m
  · simp only [laxEigenfunctionSeq_zero]
    rw [(laxBranch_at_bandZeroEnd k φ _).1]
    exact div_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hk.ne'))
      (one_add_wPlusC_ne_zero hk hφ (by simp))
  · simp only [laxEigenfunctionSeq_succ]
    rw [laxZeroMinusWavePlus_def]
    refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ ?_)
    · simpa only [periodicF_def, periodicFC_def, twCoordC_ofReal] using
        periodicF_ne_zero (ξ₀ := ξ₀) hk hφ x t
    · simpa only [periodicF'_def, periodicF'C_def, twCoordC_ofReal] using
        periodicF'_ne_zero (ξ₀ := ξ₀) hk hφ x t

/-- Complex differentiability of `laxEigenfunctionSeqC` on the closed upper half-plane
`{z ∈ ℂ | 0 ≤ z.im}` for every `n : ℕ`. -/
theorem differentiableAt_laxEigenfunctionSeqC {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ : ℝ) (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    DifferentiableAt ℂ (fun w ↦ laxEigenfunctionSeqC k φ ξ₀ n w t) z := by
  rcases n with _ | m
  · simp only [laxEigenfunctionSeqC_zero]
    exact (differentiableAt_laxBranchPlusC hk hφ (laxBandZeroEnd k φ) (by simp [hz])).comp z
      (hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).differentiableAt
  · simp only [laxEigenfunctionSeqC_succ]
    exact differentiableAt_laxZeroMinusWavePlusC hk hφ ξ₀ ((m : ℝ) * k) hz t

/-- Uniform boundedness of `laxEigenfunctionSeqC` on the closed upper half-plane
`{z ∈ ℂ | 0 ≤ z.im}` for every `n : ℕ`. -/
theorem laxEigenfunctionSeqC_bounded {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ : ℝ) (n : ℕ) (t : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖laxEigenfunctionSeqC k φ ξ₀ n z t‖ ≤ M := by
  rcases n with _ | m
  · obtain ⟨M, hM⟩ := laxBranchPlusC_bounded hk hφ (laxBandZeroEnd k φ)
    exact ⟨M, fun z hz ↦ by simpa only [laxEigenfunctionSeqC_zero] using hM _ (by simp [hz])⟩
  · simpa only [laxEigenfunctionSeqC_succ] using
      (laxZeroMinusWavePlusC_bddAbove_upperHalfPlane_iff hk hφ ξ₀ ((m : ℝ) * k) t).mpr
        (by positivity)

/-! ### Principal-Value Hardy Projections and Eigenfunction Theorems -/

private theorem differentiable_ofReal_of_upper {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ F z) :
    Differentiable ℝ (fun x : ℝ ↦ F (x : ℂ)) :=
  fun x ↦ (hF (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt

private theorem differentiable_ofReal_of_lower {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ F z) :
    Differentiable ℝ (fun x : ℝ ↦ F (x : ℂ)) :=
  fun x ↦ (hF (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt

private theorem projPlus_const_mul_of_PV {f Hf : ℝ → ℂ} (c : ℂ) (hf : HasHilbertPV f Hf)
    (x : ℝ) : projPlus (fun y ↦ c * f y) x = c * projPlus f x := by
  rw [(hf.const_mul c).projPlus_eq x, hf.projPlus_eq x]; ring

private theorem projPlus_linear_sub (a b : ℂ) {f Hf g Hg : ℝ → ℂ}
    (hfc : Continuous f) (hfd : Differentiable ℝ f)
    (hgc : Continuous g) (hgd : Differentiable ℝ g)
    (hf : HasHilbertPV f Hf) (hg : HasHilbertPV g Hg) (x : ℝ) :
    projPlus (fun y ↦ a * f y - b * g y) x = a * projPlus f x - b * projPlus g x := by
  have hca : Continuous (fun y ↦ a * f y) := continuous_const.mul hfc
  have hda : Differentiable ℝ (fun y ↦ a * f y) := hfd.const_mul a
  have hcb : Continuous (fun y ↦ b * g y) := continuous_const.mul hgc
  have hdb : Differentiable ℝ (fun y ↦ b * g y) := hgd.const_mul b
  have h1 := ((hf.const_mul a).sub hca hda hcb hdb (hg.const_mul b)).projPlus_eq x
  rw [h1, hf.projPlus_eq x, hg.projPlus_eq x]; ring

private theorem projPlusPeriodic_const_mul_of_PV (L : ℝ) {f Hf : ℝ → ℂ} (c : ℂ)
    (hf : HasHilbertPV f Hf) (x : ℝ) :
    projPlusPeriodic L (fun y ↦ c * f y) x = c * projPlusPeriodic L f x := by
  rw [projPlusPeriodic_def, projPlusPeriodic_def, projPlus_const_mul_of_PV c hf x,
    intervalIntegral.integral_const_mul]
  ring

private theorem projPlusPeriodic_const_add_mul_of_PV (L : ℝ) (hL : L ≠ 0) (c a : ℂ)
    {f Hf : ℝ → ℂ} (hfc : Continuous f) (hfd : Differentiable ℝ f)
    (hf : HasHilbertPV f Hf) (x : ℝ) :
    projPlusPeriodic L (fun y ↦ c + a * f y) x = c + a * projPlusPeriodic L f x := by
  have hca : Continuous (fun y ↦ a * f y) := continuous_const.mul hfc
  have hda : Differentiable ℝ (fun y ↦ a * f y) := hfd.const_mul a
  have hadd := ((hasHilbertPV_const c).add continuous_const (differentiable_const c)
    hca hda (hf.const_mul a)).projPlus_eq x
  rw [projPlusPeriodic_def, hadd,
    intervalIntegral.integral_add intervalIntegrable_const (hca.intervalIntegrable 0 L),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    Complex.real_smul, sub_zero, projPlusPeriodic_def, hf.projPlus_eq x]
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  field_simp [hLc]; ring

private theorem projPlusPeriodic_add_mul_of_PV (L : ℝ) (a : ℂ) {f Hf g Hg : ℝ → ℂ}
    (hfc : Continuous f) (hfd : Differentiable ℝ f)
    (hgc : Continuous g) (hgd : Differentiable ℝ g)
    (hf : HasHilbertPV f Hf) (hg : HasHilbertPV g Hg) (x : ℝ) :
    projPlusPeriodic L (fun y ↦ f y + a * g y) x =
      projPlusPeriodic L f x + a * projPlusPeriodic L g x := by
  have hca : Continuous (fun y ↦ a * g y) := continuous_const.mul hgc
  have hda : Differentiable ℝ (fun y ↦ a * g y) := hgd.const_mul a
  have hadd := (hf.add hfc hfd hca hda (hg.const_mul a)).projPlus_eq x
  rw [projPlusPeriodic_def, hadd,
    intervalIntegral.integral_add (hfc.intervalIntegrable 0 L) (hca.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul,
    projPlusPeriodic_def, projPlusPeriodic_def, hf.projPlus_eq x, hg.projPlus_eq x]
  ring

private theorem projPlusPeriodic_linear_sub (L : ℝ) (a b : ℂ) {f Hf g Hg : ℝ → ℂ}
    (hfc : Continuous f) (hfd : Differentiable ℝ f)
    (hgc : Continuous g) (hgd : Differentiable ℝ g)
    (hf : HasHilbertPV f Hf) (hg : HasHilbertPV g Hg) (x : ℝ) :
    projPlusPeriodic L (fun y ↦ a * f y - b * g y) x =
      a * projPlusPeriodic L f x - b * projPlusPeriodic L g x := by
  have hca : Continuous (fun y ↦ a * f y) := continuous_const.mul hfc
  have hda : Differentiable ℝ (fun y ↦ a * f y) := hfd.const_mul a
  have hcb : Continuous (fun y ↦ b * g y) := continuous_const.mul hgc
  have hdb : Differentiable ℝ (fun y ↦ b * g y) := hgd.const_mul b
  have hsub := ((hf.const_mul a).sub hca hda hcb hdb (hg.const_mul b)).projPlus_eq x
  rw [projPlusPeriodic_def, hsub,
    intervalIntegral.integral_sub (hca.intervalIntegrable 0 L) (hcb.intervalIntegrable 0 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    projPlusPeriodic_def, projPlusPeriodic_def, hf.projPlus_eq x, hg.projPlus_eq x]
  ring

private theorem projPlus_eq_self_of_PV {f : ℝ → ℂ} (hf : HasHilbertPV f (fun x ↦ I * f x))
    (x : ℝ) : projPlus f x = f x := by
  rw [hf.projPlus_eq x]; have hI : I * I = (-1 : ℂ) := I_mul_I
  linear_combination -(2 : ℂ)⁻¹ * f x * hI

private theorem projPlusPeriodic_eq_self_of_PV {L : ℝ} {f : ℝ → ℂ}
    (hint : ∫ x in (0 : ℝ)..L, f x = 0) (hf : HasHilbertPV f (fun x ↦ I * f x)) (x : ℝ) :
    projPlusPeriodic L f x = f x := by
  rw [projPlusPeriodic_eq_projPlus_of_integral_eq_zero hint, projPlus_eq_self_of_PV hf x]

private theorem projPlusPeriodic_eq_zero_of_neg_PV {L : ℝ} {f : ℝ → ℂ}
    (hint : ∫ x in (0 : ℝ)..L, f x = 0) (hf : HasHilbertPV f (fun x ↦ -I * f x)) (x : ℝ) :
    projPlusPeriodic L f x = 0 := by
  rw [projPlusPeriodic_eq_projPlus_of_integral_eq_zero hint, hf.projPlus_eq x]
  have hI : I * I = (-1 : ℂ) := I_mul_I
  linear_combination (2 : ℂ)⁻¹ * f x * hI

private theorem gPlus_properties {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (α : ℝ) :
    let gC : ℂ → ℂ := fun z ↦ wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ)))
    let dgC : ℂ → ℂ := fun z ↦
      I * (k : ℂ) * wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ))) ^ 2
    (∀ z : ℂ, 0 ≤ z.im → HasDerivAt gC (dgC z) z) ∧
    (∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ dgC z) ∧
    HasHilbertPV (fun x : ℝ ↦ gC (x : ℂ)) (fun x : ℝ ↦ I * gC (x : ℂ)) ∧
    HasHilbertPV (fun x : ℝ ↦ dgC (x : ℂ)) (fun x : ℝ ↦ I * dgC (x : ℂ)) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi / k), gC (x : ℂ) = 0) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi / k), dgC (x : ℂ) = 0) := by
  intro gC dgC
  have hw_deriv : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ wPlusC k φ (w - (α : ℂ)))
      (I * (k : ℂ) * wPlusC k φ (z - (α : ℂ))) z := fun z ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ w - (α : ℂ)) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (α : ℂ)
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_wPlusC_z k φ (z - (α : ℂ))).comp z hsub
  have hg_deriv : ∀ z : ℂ, 0 ≤ z.im → HasDerivAt gC (dgC z) z := fun z hz ↦ by
    have hne : 1 + wPlusC k φ (z - (α : ℂ)) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp [hz])
    simpa only [zero_add, one_mul, mul_one] using
      hasDerivAt_mobius_exp1 (c := 0) (d := 1) (hw_deriv z) hne
  have hdg_diff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ dgC z := fun z hz ↦ by
    have hne : 1 + wPlusC k φ (z - (α : ℂ)) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp [hz])
    have hw := (hw_deriv z).differentiableAt
    exact (hw.const_mul (I * (k : ℂ))).div ((hw.const_add 1).pow 2) (pow_ne_zero 2 hne)
  have h1sub : 0 < 1 - Real.exp (-φ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have hg_PV : HasHilbertPV (fun x : ℝ ↦ gC (x : ℂ)) (fun x : ℝ ↦ I * gC (x : ℂ)) := by
    simpa only [sub_zero] using hasHilbertPV_of_upperHalfPlane_exp_decay
      (G := gC) (c_inf := 0) (C := Real.exp (-φ) / (1 - Real.exp (-φ))) (k := k)
      (fun z hz ↦ (hg_deriv z hz).differentiableAt) (by positivity) hk fun u y hy ↦ by
        let z : ℂ := (u : ℂ) + (y : ℂ) * I
        rw [sub_zero]; dsimp only [gC]
        rw [norm_div, norm_wPlusC, show (z - (α : ℂ)).im = y by simp [z],
          show Real.exp (-(φ + k * y)) = Real.exp (-φ) * Real.exp (-k * y) by
            rw [← Real.exp_add]; ring_nf]
        have hden := one_sub_exp_neg_le_norm_one_add_wPlusC hk φ (z := z - (α : ℂ))
          (by simp [z, hy])
        exact (div_le_div₀ (by positivity) le_rfl h1sub hden).trans_eq (by ring)
  have hdg_PV : HasHilbertPV (fun x : ℝ ↦ dgC (x : ℂ)) (fun x : ℝ ↦ I * dgC (x : ℂ)) := by
    simpa only [sub_zero] using hasHilbertPV_of_upperHalfPlane_exp_decay
      (G := dgC) (c_inf := 0) (C := k * Real.exp (-φ) / (1 - Real.exp (-φ)) ^ 2) (k := k)
      hdg_diff (by positivity) hk fun u y hy ↦ by
        let z : ℂ := (u : ℂ) + (y : ℂ) * I
        rw [sub_zero]; dsimp only [dgC]
        rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hk.le, norm_wPlusC,
          show (z - (α : ℂ)).im = y by simp [z],
          show Real.exp (-(φ + k * y)) = Real.exp (-φ) * Real.exp (-k * y) by
            rw [← Real.exp_add]; ring_nf]
        have hden := pow_le_pow_left₀ h1sub.le
          (one_sub_exp_neg_le_norm_one_add_wPlusC hk φ (z := z - (α : ℂ)) (by simp [z, hy])) 2
        exact (div_le_div₀ (by positivity) le_rfl (pow_pos h1sub 2) hden).trans_eq (by ring)
  have hg_int : ∫ x in (0 : ℝ)..(2 * Real.pi / k), gC (x : ℂ) = 0 := by
    simpa only [gC, Complex.ofReal_sub] using integral_wPlus_div_one_add hk hφ α
  have hdg_int : ∫ x in (0 : ℝ)..(2 * Real.pi / k), dgC (x : ℂ) = 0 := by
    have hcont : Continuous (fun x : ℝ ↦ dgC (x : ℂ)) :=
      (differentiable_ofReal_of_upper hdg_diff).continuous
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ gC (x : ℂ)) (fun x _ ↦ (hg_deriv (x : ℂ) (by simp)).comp_ofReal)
      (hcont.intervalIntegrable _ _)]
    have hw_per : wPlusC k φ (((2 * Real.pi / k : ℝ) : ℂ) - (α : ℂ)) =
        wPlusC k φ (((0 : ℝ) : ℂ) - (α : ℂ)) := by
      rw [wPlusC_def, wPlusC_def,
        show I * (k : ℂ) * (((2 * Real.pi / k : ℝ) : ℂ) - (α : ℂ)) - (φ : ℂ) =
          (I * (k : ℂ) * (((0 : ℝ) : ℂ) - (α : ℂ)) - (φ : ℂ)) +
            I * (1 : ℤ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, exp_I_mul_period_eq_one hk 1, mul_one]
    simp only [gC, hw_per, sub_self]
  exact ⟨hg_deriv, hdg_diff, hg_PV, hdg_PV, hg_int, hdg_int⟩

private theorem gMinus_properties {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (α : ℝ) :
    let hC : ℂ → ℂ := fun z ↦
      (wMinusC k φ (z - (α : ℂ)))⁻¹ / (1 + (wMinusC k φ (z - (α : ℂ)))⁻¹)
    (∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ hC z) ∧
    HasHilbertPV (fun x : ℝ ↦ hC (x : ℂ)) (fun x : ℝ ↦ -I * hC (x : ℂ)) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi / k), hC (x : ℂ) = 0) ∧
    (∀ x : ℝ, hC (x : ℂ) = (1 : ℂ) / (1 + wMinusC k φ ((x - α : ℝ) : ℂ))) := by
  intro hC
  have hw_deriv : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ (wMinusC k φ (w - (α : ℂ)))⁻¹)
      (-I * (k : ℂ) * (wMinusC k φ (z - (α : ℂ)))⁻¹) z := fun z ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ w - (α : ℂ)) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (α : ℂ)
    have hd : HasDerivAt (fun w : ℂ ↦ wMinusC k φ (w - (α : ℂ)))
        (I * (k : ℂ) * wMinusC k φ (z - (α : ℂ))) z := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_wMinusC_z k φ (z - (α : ℂ))).comp z hsub
    have hw_ne : wMinusC k φ (z - (α : ℂ)) ≠ 0 := by rw [wMinusC_def]; exact Complex.exp_ne_zero _
    convert hd.inv hw_ne using 1
    field_simp [hw_ne]
  have hden_ne : ∀ z : ℂ, z.im ≤ 0 → 1 + (wMinusC k φ (z - (α : ℂ)))⁻¹ ≠ 0 := fun z hz ↦ by
    have hw_ne : wMinusC k φ (z - (α : ℂ)) ≠ 0 := by rw [wMinusC_def]; exact Complex.exp_ne_zero _
    have h1w : 1 + wMinusC k φ (z - (α : ℂ)) ≠ 0 := one_add_wMinusC_ne_zero hk hφ (by simp [hz])
    rw [show 1 + (wMinusC k φ (z - (α : ℂ)))⁻¹ =
      (1 + wMinusC k φ (z - (α : ℂ))) / wMinusC k φ (z - (α : ℂ)) by
      field_simp [hw_ne]; ring]
    exact div_ne_zero h1w hw_ne
  have hh_diff : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ hC z := fun z hz ↦
    (hw_deriv z).differentiableAt.div
      ((hw_deriv z).differentiableAt.const_add 1) (hden_ne z hz)
  have h1sub : 0 < 1 - Real.exp (-φ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have hh_PV : HasHilbertPV (fun x : ℝ ↦ hC (x : ℂ)) (fun x : ℝ ↦ -I * hC (x : ℂ)) := by
    simpa only [sub_zero] using hasHilbertPV_of_lowerHalfPlane_exp_decay
      (G := hC) (c_minf := 0) (C := Real.exp (-φ) / (1 - Real.exp (-φ))) (k := k)
      hh_diff (by positivity) hk fun u y hy ↦ by
        let z : ℂ := (u : ℂ) - (y : ℂ) * I
        rw [sub_zero]; dsimp only [hC]
        rw [norm_div, norm_inv, norm_wMinusC, show (z - (α : ℂ)).im = -y by simp [z],
          ← Real.exp_neg,
          show -(φ - k * -y) = -φ + -k * y by ring, Real.exp_add]
        have hden : 1 - Real.exp (-φ) ≤ ‖1 + (wMinusC k φ (z - (α : ℂ)))⁻¹‖ := by
          have hinv_le : ‖(wMinusC k φ (z - (α : ℂ)))⁻¹‖ ≤ Real.exp (-φ) := by
            rw [norm_inv, norm_wMinusC, show (z - (α : ℂ)).im = -y by simp [z], ← Real.exp_neg,
              Real.exp_le_exp]
            nlinarith
          have htri := norm_sub_norm_le (1 : ℂ) (-(wMinusC k φ (z - (α : ℂ)))⁻¹)
          rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith
        exact (div_le_div₀ (by positivity) le_rfl h1sub hden).trans_eq (by ring)
  have heq : ∀ x : ℝ, hC (x : ℂ) = (1 : ℂ) / (1 + wMinusC k φ ((x - α : ℝ) : ℂ)) := fun x ↦ by
    dsimp only [hC]; rw [Complex.ofReal_sub]
    have hw_ne : wMinusC k φ ((x : ℂ) - (α : ℂ)) ≠ 0 := by
      rw [wMinusC_def]; exact Complex.exp_ne_zero _
    calc (wMinusC k φ ((x : ℂ) - (α : ℂ)))⁻¹ / (1 + (wMinusC k φ ((x : ℂ) - (α : ℂ)))⁻¹)
        = ((wMinusC k φ ((x : ℂ) - (α : ℂ)))⁻¹ * wMinusC k φ ((x : ℂ) - (α : ℂ))) /
            ((1 + (wMinusC k φ ((x : ℂ) - (α : ℂ)))⁻¹) * wMinusC k φ ((x : ℂ) - (α : ℂ))) := by
          rw [mul_div_mul_right _ _ hw_ne]
      _ = (1 : ℂ) / (1 + wMinusC k φ ((x : ℂ) - (α : ℂ))) := by
          rw [inv_mul_cancel₀ hw_ne, one_add_mul, inv_mul_cancel₀ hw_ne, add_comm]
  have hh_int : ∫ x in (0 : ℝ)..(2 * Real.pi / k), hC (x : ℂ) = 0 := by
    rw [funext heq]; exact integral_one_div_one_add_wMinus hk hφ α
  exact ⟨hh_diff, hh_PV, hh_int, heq⟩

private theorem zero_mode_proj_and_eigen {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (ξ₀ t : ℝ) :
    let L : ℝ := 2 * Real.pi / k
    let u : ℝ → ℝ := fun x ↦ periodicWave k φ ξ₀ x t
    let ψ₀ : ℝ → ℂ := fun x ↦ laxEigenfunctionSeq k φ ξ₀ 0 x t
    (∀ x : ℝ, projPlusPeriodic L ψ₀ x = ψ₀ x) ∧
    IsPeriodicLaxEigenfunction L u (laxEigenvalueSeq k φ 0) ψ₀ := by
  intro L u ψ₀
  let α : ℝ := c0 k φ * t + ξ₀
  let gC : ℂ → ℂ := fun z ↦ wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ)))
  let dgC : ℂ → ℂ := fun z ↦
    I * (k : ℂ) * wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ))) ^ 2
  let hC : ℂ → ℂ := fun z ↦
    (wMinusC k φ (z - (α : ℂ)))⁻¹ / (1 + (wMinusC k φ (z - (α : ℂ)))⁻¹)
  obtain ⟨hg_deriv, hdg_diff, hg_PV, hdg_PV, hg_int, hdg_int⟩ := gPlus_properties hk hφ α
  obtain ⟨hh_diff, hh_PV, hh_int, hh_eq⟩ := gMinus_properties hk hφ α
  have htw : ∀ x : ℝ, (twCoord (c0 k φ) ξ₀ x t : ℂ) = (x : ℂ) - (α : ℂ) := fun x ↦ by
    dsimp only [α]; rw [twCoord_def]; push_cast; ring
  have hψ₀_eq : ψ₀ = fun x : ℝ ↦ (-2 * (k : ℂ)) + (2 * (k : ℂ)) * gC (x : ℂ) := by
    ext x
    simp only [ψ₀, laxEigenfunctionSeq_zero]
    rw [(laxBranch_at_bandZeroEnd k φ _).1, htw x]
    have hne : 1 + wPlusC k φ ((x : ℂ) - (α : ℂ)) ≠ 0 :=
      one_add_wPlusC_ne_zero hk hφ (by simp)
    dsimp only [gC]; field_simp [hne]; ring
  have hψ₀_d : ∀ x : ℝ, HasDerivAt ψ₀ ((2 * (k : ℂ)) * dgC (x : ℂ)) x := fun x ↦ by
    rw [hψ₀_eq]
    exact (((hg_deriv (x : ℂ) (by simp)).comp_ofReal).const_mul (2 * (k : ℂ))).const_add
      (-2 * (k : ℂ))
  have hψ₀_deriv : deriv ψ₀ = fun x : ℝ ↦ (2 * (k : ℂ)) * dgC (x : ℂ) :=
    funext fun x ↦ (hψ₀_d x).deriv
  let φ₀M : ℝ → ℂ := fun x ↦ laxBranchMinus k φ (laxBandZeroEnd k φ) (twCoord (c0 k φ) ξ₀ x t)
  have hφ₀M_eq : φ₀M = fun x : ℝ ↦ (-2 * (k : ℂ)) * hC (x : ℂ) := by
    ext x; dsimp only [φ₀M]
    rw [(laxBranch_at_bandZeroEnd k φ _).2.1, htw x, ← Complex.ofReal_sub,
      div_eq_mul_one_div, ← hh_eq x]
  have hg_cont : Continuous (fun x : ℝ ↦ gC (x : ℂ)) :=
    (differentiable_ofReal_of_upper fun z hz ↦ (hg_deriv z hz).differentiableAt).continuous
  have hg_diffR : Differentiable ℝ (fun x : ℝ ↦ gC (x : ℂ)) :=
    differentiable_ofReal_of_upper fun z hz ↦ (hg_deriv z hz).differentiableAt
  have hdg_cont : Continuous (fun x : ℝ ↦ dgC (x : ℂ)) :=
    (differentiable_ofReal_of_upper hdg_diff).continuous
  have hdg_diffR : Differentiable ℝ (fun x : ℝ ↦ dgC (x : ℂ)) :=
    differentiable_ofReal_of_upper hdg_diff
  have hh_cont : Continuous (fun x : ℝ ↦ hC (x : ℂ)) :=
    (differentiable_ofReal_of_lower hh_diff).continuous
  have hh_diffR : Differentiable ℝ (fun x : ℝ ↦ hC (x : ℂ)) :=
    differentiable_ofReal_of_lower hh_diff
  have hL0 : L ≠ 0 := (div_pos (by positivity) hk).ne'
  have hg_proj : ∀ x : ℝ, projPlusPeriodic L (fun y : ℝ ↦ gC (y : ℂ)) x = gC (x : ℂ) :=
    projPlusPeriodic_eq_self_of_PV hg_int hg_PV
  have hdg_proj : ∀ x : ℝ, projPlusPeriodic L (fun y : ℝ ↦ dgC (y : ℂ)) x = dgC (x : ℂ) :=
    projPlusPeriodic_eq_self_of_PV hdg_int hdg_PV
  have hh_proj : ∀ x : ℝ, projPlusPeriodic L (fun y : ℝ ↦ hC (y : ℂ)) x = 0 :=
    projPlusPeriodic_eq_zero_of_neg_PV hh_int hh_PV
  have hψ₀_PV : HasHilbertPV ψ₀ (fun x ↦ (2 * (k : ℂ)) * (I * gC (x : ℂ))) := by
    have hc2 : Continuous (fun x : ℝ ↦ (2 * (k : ℂ)) * gC (x : ℂ)) := continuous_const.mul hg_cont
    have hd2 : Differentiable ℝ (fun x : ℝ ↦ (2 * (k : ℂ)) * gC (x : ℂ)) := hg_diffR.const_mul _
    rw [hψ₀_eq]
    simpa only [zero_add] using
      (hasHilbertPV_const (-2 * (k : ℂ))).add continuous_const (differentiable_const _)
        hc2 hd2 (hg_PV.const_mul (2 * (k : ℂ)))
  have hψ₀_proj : ∀ x : ℝ, projPlusPeriodic L ψ₀ x = ψ₀ x := fun x ↦ by
    rw [hψ₀_eq, projPlusPeriodic_const_add_mul_of_PV L hL0 (-2 * (k : ℂ)) (2 * (k : ℂ))
      hg_cont hg_diffR hg_PV, hg_proj]
  have hdψ₀_PV : HasHilbertPV (deriv ψ₀) (fun x ↦ (2 * (k : ℂ)) * (I * dgC (x : ℂ))) := by
    rw [hψ₀_deriv]; exact hdg_PV.const_mul _
  have hdψ₀_proj : ∀ x : ℝ, projPlusPeriodic L (deriv ψ₀) x = deriv ψ₀ x := fun x ↦ by
    rw [hψ₀_deriv, projPlusPeriodic_const_mul_of_PV L _ hdg_PV, hdg_proj]
  have hφ₀M_PV : HasHilbertPV φ₀M (fun x ↦ (-2 * (k : ℂ)) * (-I * hC (x : ℂ))) := by
    rw [hφ₀M_eq]; exact hh_PV.const_mul _
  have hφ₀M_proj : ∀ x : ℝ, projPlusPeriodic L φ₀M x = 0 := fun x ↦ by
    rw [hφ₀M_eq, projPlusPeriodic_const_mul_of_PV L _ hh_PV, hh_proj, mul_zero]
  have hψ₀_diffR : Differentiable ℝ ψ₀ := fun x ↦ (hψ₀_d x).differentiableAt
  have hdψ₀_cont : Continuous (deriv ψ₀) := by
    rw [hψ₀_deriv]; exact continuous_const.mul hdg_cont
  have hdψ₀_diffR : Differentiable ℝ (deriv ψ₀) := by
    rw [hψ₀_deriv]; exact hdg_diffR.const_mul _
  have hφ₀M_cont : Continuous φ₀M := by rw [hφ₀M_eq]; exact continuous_const.mul hh_cont
  have hφ₀M_diffR : Differentiable ℝ φ₀M := by rw [hφ₀M_eq]; exact hh_diffR.const_mul _
  obtain ⟨_, _, _, _, _, _, _, _, _, hEq1, _, _⟩ :=
    (isLaxPairSolution_def _ _ _ _).mp (laxBranch_property_P3 hk hφ ξ₀ (laxBandZeroEnd k φ)).1
  have huψ₀ : (fun y : ℝ ↦ (u y : ℂ) * ψ₀ y) =
      fun y : ℝ ↦ ((-I) * deriv ψ₀ y - (laxBandZeroEnd k φ : ℂ) * ψ₀ y) +
        (laxBandZeroEnd k φ : ℂ) * φ₀M y := by
    ext y
    have h1 := hEq1 y t
    dsimp only [u, ψ₀, laxEigenfunctionSeq_zero, φ₀M] at h1 ⊢
    linear_combination h1
  have h1_cont : Continuous (fun y ↦ (-I) * deriv ψ₀ y - (laxBandZeroEnd k φ : ℂ) * ψ₀ y) :=
    (continuous_const.mul hdψ₀_cont).sub (continuous_const.mul hψ₀_diffR.continuous)
  have h1_diff : Differentiable ℝ (fun y ↦ (-I) * deriv ψ₀ y - (laxBandZeroEnd k φ : ℂ) * ψ₀ y) :=
    (hdψ₀_diffR.const_mul (-I)).sub (hψ₀_diffR.const_mul _)
  have h1_PV : HasHilbertPV (fun y ↦ (-I) * deriv ψ₀ y - (laxBandZeroEnd k φ : ℂ) * ψ₀ y)
      (fun y ↦ (-I) * ((2 * (k : ℂ)) * (I * dgC (y : ℂ))) -
        (laxBandZeroEnd k φ : ℂ) * ((2 * (k : ℂ)) * (I * gC (y : ℂ)))) :=
    (hdψ₀_PV.const_mul (-I)).sub (continuous_const.mul hdψ₀_cont) (hdψ₀_diffR.const_mul _)
      (continuous_const.mul hψ₀_diffR.continuous) (hψ₀_diffR.const_mul _)
      (hψ₀_PV.const_mul _)
  refine ⟨hψ₀_proj, ?_⟩
  rw [isPeriodicLaxEigenfunction_def]
  refine ⟨div_pos (by positivity) hk,
    fun h ↦ laxEigenfunctionSeq_ne_zero hk hφ ξ₀ 0 0 t (congrFun h 0),
    hψ₀_diffR, fun x ↦ laxEigenfunctionSeq_periodic hk hφ ξ₀ 0 x t,
    ⟨_, hψ₀_PV⟩, hψ₀_proj,
    by rw [huψ₀]; exact (h1_cont.add (continuous_const.mul hφ₀M_cont)).intervalIntegrable 0 L,
    ⟨_, by
      rw [huψ₀]
      exact h1_PV.add h1_cont h1_diff (continuous_const.mul hφ₀M_cont)
        (hφ₀M_diffR.const_mul _) (hφ₀M_PV.const_mul _)⟩,
    fun x ↦ ?_⟩
  rw [laxOpPeriodic_def, huψ₀]
  rw [projPlusPeriodic_add_mul_of_PV L (laxBandZeroEnd k φ : ℂ) h1_cont h1_diff
      hφ₀M_cont hφ₀M_diffR h1_PV hφ₀M_PV,
    hφ₀M_proj, mul_zero, add_zero,
    projPlusPeriodic_linear_sub L (-I) (laxBandZeroEnd k φ : ℂ) hdψ₀_cont hdψ₀_diffR
      hψ₀_diffR.continuous hψ₀_diffR hdψ₀_PV hψ₀_PV,
    hdψ₀_proj, hψ₀_proj, laxEigenvalueSeq_zero]
  ring

private theorem one_mode_proj_and_eigen {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (ξ₀ t : ℝ) :
    let L : ℝ := 2 * Real.pi / k
    let u : ℝ → ℝ := fun x ↦ periodicWave k φ ξ₀ x t
    let ψ₁ : ℝ → ℂ := fun x ↦ laxEigenfunctionSeq k φ ξ₀ 1 x t
    (∀ x : ℝ, projPlusPeriodic L ψ₁ x = ψ₁ x) ∧
    IsPeriodicLaxEigenfunction L u (laxEigenvalueSeq k φ 1) ψ₁ ∧
    IsLaxEigenfunction u (laxEigenvalueSeq k φ 1) ψ₁ := by
  intro L u ψ₁
  let α : ℝ := c0 k φ * t + ξ₀
  let γ : ℂ := Complex.exp (2 * (φ : ℂ))
  let gC : ℂ → ℂ := fun z ↦ wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ)))
  let dgC : ℂ → ℂ := fun z ↦
    I * (k : ℂ) * wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ))) ^ 2
  obtain ⟨hg_deriv, hdg_diff, hg_PV, hdg_PV, hg_int, hdg_int⟩ := gPlus_properties hk hφ α
  have htw : ∀ x : ℝ, (twCoord (c0 k φ) ξ₀ x t : ℂ) = (x : ℂ) - (α : ℂ) := fun x ↦ by
    dsimp only [α]; rw [twCoord_def]; push_cast; ring
  have hψ₁_eq : ψ₁ = fun x : ℝ ↦ 1 + (γ - 1) * gC (x : ℂ) := by
    ext x
    simp only [ψ₁, laxEigenfunctionSeq_succ, Nat.cast_zero, zero_mul]
    rw [laxZeroMinusWavePlus_def]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, Complex.exp_zero,
      one_mul, htw x]
    change (1 + wMinusC k φ ((x : ℂ) - (α : ℂ))) / (1 + wPlusC k φ ((x : ℂ) - (α : ℂ))) = _
    have hne : 1 + wPlusC k φ ((x : ℂ) - (α : ℂ)) ≠ 0 :=
      one_add_wPlusC_ne_zero hk hφ (by simp)
    rw [wMinusC_eq_exp_mul]; dsimp only [γ, gC]; field_simp [hne]; ring
  have hψ₁_d : ∀ x : ℝ, HasDerivAt ψ₁ ((γ - 1) * dgC (x : ℂ)) x := fun x ↦ by
    rw [hψ₁_eq]
    exact (((hg_deriv (x : ℂ) (by simp)).comp_ofReal).const_mul (γ - 1)).const_add 1
  have hψ₁_deriv : deriv ψ₁ = fun x : ℝ ↦ (γ - 1) * dgC (x : ℂ) :=
    funext fun x ↦ (hψ₁_d x).deriv
  have hg_cont : Continuous (fun x : ℝ ↦ gC (x : ℂ)) :=
    (differentiable_ofReal_of_upper fun z hz ↦ (hg_deriv z hz).differentiableAt).continuous
  have hg_diffR : Differentiable ℝ (fun x : ℝ ↦ gC (x : ℂ)) :=
    differentiable_ofReal_of_upper fun z hz ↦ (hg_deriv z hz).differentiableAt
  have hdg_cont : Continuous (fun x : ℝ ↦ dgC (x : ℂ)) :=
    (differentiable_ofReal_of_upper hdg_diff).continuous
  have hL0 : L ≠ 0 := (div_pos (by positivity) hk).ne'
  have hg_proj : ∀ x : ℝ, projPlusPeriodic L (fun y : ℝ ↦ gC (y : ℂ)) x = gC (x : ℂ) :=
    projPlusPeriodic_eq_self_of_PV hg_int hg_PV
  have hdg_projR : ∀ x : ℝ, projPlus (fun y : ℝ ↦ dgC (y : ℂ)) x = dgC (x : ℂ) :=
    projPlus_eq_self_of_PV hdg_PV
  have hdg_proj : ∀ x : ℝ, projPlusPeriodic L (fun y : ℝ ↦ dgC (y : ℂ)) x = dgC (x : ℂ) :=
    projPlusPeriodic_eq_self_of_PV hdg_int hdg_PV
  have hψ₁_proj : ∀ x : ℝ, projPlusPeriodic L ψ₁ x = ψ₁ x := fun x ↦ by
    rw [hψ₁_eq, projPlusPeriodic_const_add_mul_of_PV L hL0 1 (γ - 1) hg_cont hg_diffR hg_PV,
      hg_proj]
  obtain ⟨_, _, _, _, _, _, _, _, _, hEq1, _, _⟩ :=
    (isLaxPairSolution_def _ _ _ _).mp (laxZeroMinus_isLaxPairSolution hk hφ ξ₀ 0)
  have huψ₁ : (fun y : ℝ ↦ (u y : ℂ) * ψ₁ y) = fun y : ℝ ↦ (-I) * deriv ψ₁ y := by
    ext y
    have h1 := hEq1 y t
    simp only [ofReal_zero, zero_mul, add_zero] at h1
    dsimp only [u, ψ₁]
    simp only [laxEigenfunctionSeq_succ, Nat.cast_zero, zero_mul]
    linear_combination h1
  have hψ₁_ne : ψ₁ ≠ 0 := fun h ↦ laxEigenfunctionSeq_ne_zero hk hφ ξ₀ 1 0 t (congrFun h 0)
  have hInt₁ : IntervalIntegrable (fun y : ℝ ↦ (u y : ℂ) * ψ₁ y) volume 0 L := by
    rw [huψ₁, hψ₁_deriv]
    exact (continuous_const.mul (continuous_const.mul hdg_cont)).intervalIntegrable 0 L
  have hPV₁ : ∃ Huf : ℝ → ℂ, HasHilbertPV (fun y : ℝ ↦ (u y : ℂ) * ψ₁ y) Huf :=
    ⟨_, by rw [huψ₁, hψ₁_deriv]; exact (hdg_PV.const_mul (γ - 1)).const_mul (-I)⟩
  have hψ₁_PV : ∃ Hf : ℝ → ℂ, HasHilbertPV ψ₁ Hf :=
    ⟨_, by
      rw [hψ₁_eq]
      exact (hasHilbertPV_const (1 : ℂ)).add continuous_const (differentiable_const (1 : ℂ))
        (continuous_const.mul hg_cont) (hg_diffR.const_mul (γ - 1)) (hg_PV.const_mul (γ - 1))⟩
  have hψ₁_holo : ∃ F : ℂ → ℂ, (∀ x : ℝ, F (x : ℂ) = ψ₁ x) ∧
      (∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ F z) ∧
      ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M :=
    ⟨fun z ↦ laxEigenfunctionSeqC k φ ξ₀ 1 z t,
      fun x ↦ laxEigenfunctionSeqC_ofReal k φ ξ₀ 1 x t,
      fun z hz ↦ differentiableAt_laxEigenfunctionSeqC hk hφ ξ₀ 1 hz t,
      laxEigenfunctionSeqC_bounded hk hφ ξ₀ 1 t⟩
  refine ⟨hψ₁_proj, ?_, ?_⟩
  · rw [isPeriodicLaxEigenfunction_def]
    refine ⟨div_pos (by positivity) hk, hψ₁_ne, fun x ↦ (hψ₁_d x).differentiableAt,
      fun x ↦ laxEigenfunctionSeq_periodic hk hφ ξ₀ 1 x t, hψ₁_PV, hψ₁_proj, hInt₁, hPV₁,
      fun x ↦ ?_⟩
    rw [laxOpPeriodic_def, huψ₁, hψ₁_deriv]; dsimp only
    rw [show (fun y : ℝ ↦ (-I) * ((γ - 1) * dgC (y : ℂ))) =
        fun y : ℝ ↦ ((-I) * (γ - 1)) * dgC (y : ℂ) by ext y; ring,
      projPlusPeriodic_const_mul_of_PV L _ hdg_PV, hdg_proj, laxEigenvalueSeq_succ,
      Nat.cast_zero, zero_mul, ofReal_zero, zero_mul]
    ring
  · rw [isLaxEigenfunction_def]
    refine ⟨hψ₁_ne, fun x ↦ (hψ₁_d x).differentiableAt, hψ₁_holo, hPV₁, fun x ↦ ?_⟩
    rw [laxOp_def, huψ₁, hψ₁_deriv]; dsimp only
    rw [show (fun y : ℝ ↦ (-I) * ((γ - 1) * dgC (y : ℂ))) =
        fun y : ℝ ↦ ((-I) * (γ - 1)) * dgC (y : ℂ) by ext y; ring,
      projPlus_const_mul_of_PV _ hdg_PV, hdg_projR, laxEigenvalueSeq_succ,
      Nat.cast_zero, zero_mul, ofReal_zero, zero_mul]
    ring

private theorem pos_mode_proj_and_eigen {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ t : ℝ) (m : ℕ) :
    let L : ℝ := 2 * Real.pi / k
    let u : ℝ → ℝ := fun x ↦ periodicWave k φ ξ₀ x t
    let ψ : ℝ → ℂ := fun x ↦ laxEigenfunctionSeq k φ ξ₀ (m + 2) x t
    (∀ x : ℝ, projPlusPeriodic L ψ x = ψ x) ∧
    IsPeriodicLaxEigenfunction L u (laxEigenvalueSeq k φ (m + 2)) ψ ∧
    IsLaxEigenfunction u (laxEigenvalueSeq k φ (m + 2)) ψ := by
  intro L u ψ
  let s : ℕ := m + 1
  let lam : ℝ := (s : ℝ) * k
  let α : ℝ := c0 k φ * t + ξ₀
  let γ : ℂ := Complex.exp (2 * (φ : ℂ))
  let E : ℂ → ℂ := fun z ↦ Complex.exp (I * (lam : ℂ) * z + I * (lam : ℂ) ^ 2 * (t : ℂ))
  let rC : ℂ → ℂ := fun z ↦
    1 + (γ - 1) * wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ)))
  let drC : ℂ → ℂ := fun z ↦
    I * (k : ℂ) * (γ - 1) * wPlusC k φ (z - (α : ℂ)) / (1 + wPlusC k φ (z - (α : ℂ))) ^ 2
  let ψC : ℂ → ℂ := fun z ↦ E z * rC z
  let dψC : ℂ → ℂ := fun z ↦ E z * (I * (lam : ℂ) * rC z + drC z)
  have hw_deriv : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ wPlusC k φ (w - (α : ℂ)))
      (I * (k : ℂ) * wPlusC k φ (z - (α : ℂ))) z := fun z ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ w - (α : ℂ)) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (α : ℂ)
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_wPlusC_z k φ (z - (α : ℂ))).comp z hsub
  have hE_deriv : ∀ z : ℂ, HasDerivAt E (I * (lam : ℂ) * E z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ I * (lam : ℂ) * w + I * (lam : ℂ) ^ 2 * (t : ℂ))
        (I * (lam : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (I * (lam : ℂ))).add_const
        (I * (lam : ℂ) ^ 2 * (t : ℂ))
    simpa only [E, mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hr_deriv : ∀ z : ℂ, 0 ≤ z.im → HasDerivAt rC (drC z) z := fun z hz ↦ by
    have hne : 1 + wPlusC k φ (z - (α : ℂ)) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp [hz])
    exact hasDerivAt_mobius_exp1 (c := 1) (d := γ - 1) (hw_deriv z) hne
  have hψC_deriv : ∀ z : ℂ, 0 ≤ z.im → HasDerivAt ψC (dψC z) z := fun z hz ↦ by
    convert (hE_deriv z).mul (hr_deriv z hz) using 1
    dsimp only [dψC]; ring
  have hdψC_diff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ dψC z := fun z hz ↦ by
    have hne : 1 + wPlusC k φ (z - (α : ℂ)) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp [hz])
    have hw := (hw_deriv z).differentiableAt
    have hdr : DifferentiableAt ℂ drC z :=
      (hw.const_mul (I * (k : ℂ) * (γ - 1))).div ((hw.const_add 1).pow 2) (pow_ne_zero 2 hne)
    exact (hE_deriv z).differentiableAt.mul
      (((hr_deriv z hz).differentiableAt.const_mul (I * (lam : ℂ))).add hdr)
  have hψ_eq : ψ = fun x : ℝ ↦ ψC (x : ℂ) := by
    ext x
    simp only [ψ, laxEigenfunctionSeq_succ]
    have hlam_eq : ((m + 1 : ℕ) : ℝ) * k = lam := rfl
    rw [hlam_eq, laxZeroMinusWavePlus_def]; dsimp only [ψC, E, rC]
    have hne : 1 + wPlusC k φ ((x : ℂ) - (α : ℂ)) ≠ 0 :=
      one_add_wPlusC_ne_zero hk hφ (by simp)
    have htw : (twCoord (c0 k φ) ξ₀ x t : ℂ) = (x : ℂ) - (α : ℂ) := by
      dsimp only [α]; rw [twCoord_def]; push_cast; ring
    have hw_eq : 1 + Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) =
        1 + γ * wPlusC k φ ((x : ℂ) - (α : ℂ)) := by
      rw [htw]; dsimp only [γ]; rw [← wMinusC_eq_exp_mul, wMinusC_def]
    have hw_eq' : 1 + Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) =
        1 + wPlusC k φ ((x : ℂ) - (α : ℂ)) := by
      rw [htw, wPlusC_def]
    rw [hw_eq, hw_eq']; field_simp [hne]; ring
  have hψ_deriv : deriv ψ = fun x : ℝ ↦ dψC (x : ℂ) := by
    rw [hψ_eq]; exact funext fun x ↦ ((hψC_deriv (x : ℂ) (by simp)).comp_ofReal).deriv
  have h1sub : 0 < 1 - Real.exp (-φ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have hE_bound : ∀ u y : ℝ, 0 ≤ y → ‖E ((u : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (-k * y) :=
    fun u y hy ↦ by
      dsimp only [E]
      rw [Complex.norm_exp, show (I * (lam : ℂ) * ((u : ℂ) + (y : ℂ) * I) +
        I * (lam : ℂ) ^ 2 * (t : ℂ)).re = -lam * y by simp [mul_re, sq], Real.exp_le_exp]
      have hlam_ge : k ≤ lam := by
        dsimp only [lam, s]
        have hs1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        nlinarith
      nlinarith
  have hr_bound : ∀ z : ℂ, 0 ≤ z.im → ‖rC z‖ ≤ (1 + Real.exp φ) / (1 - Real.exp (-φ)) :=
    fun z hz ↦ by
      have hne : 1 + wPlusC k φ (z - (α : ℂ)) ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp [hz])
      have hr_eq : rC z = (1 + wMinusC k φ (z - (α : ℂ))) / (1 + wPlusC k φ (z - (α : ℂ))) := by
        dsimp only [rC, γ]; rw [wMinusC_eq_exp_mul]; field_simp [hne]; ring
      rw [hr_eq, norm_div]
      have hnum : ‖1 + wMinusC k φ (z - (α : ℂ))‖ ≤ 1 + Real.exp φ := by
        calc ‖1 + wMinusC k φ (z - (α : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖wMinusC k φ (z - (α : ℂ))‖ := norm_add_le _ _
          _ = 1 + Real.exp (φ - k * z.im) := by
              rw [norm_one, norm_wMinusC, show (z - (α : ℂ)).im = z.im by simp]
          _ ≤ 1 + Real.exp φ := by gcongr; nlinarith
      exact div_le_div₀ (by positivity) hnum h1sub
        (one_sub_exp_neg_le_norm_one_add_wPlusC hk φ (z := z - (α : ℂ)) (by simp [hz]))
  have hdr_bound : ∀ z : ℂ, 0 ≤ z.im →
      ‖drC z‖ ≤ k * ‖γ - 1‖ * Real.exp (-φ) / (1 - Real.exp (-φ)) ^ 2 := fun z hz ↦ by
    dsimp only [drC]
    rw [norm_div, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hk.le]
    have hw_le : ‖wPlusC k φ (z - (α : ℂ))‖ ≤ Real.exp (-φ) := by
      rw [norm_wPlusC, show (z - (α : ℂ)).im = z.im by simp, Real.exp_le_exp]; nlinarith
    have hnum : k * ‖γ - 1‖ * ‖wPlusC k φ (z - (α : ℂ))‖ ≤ k * ‖γ - 1‖ * Real.exp (-φ) :=
      mul_le_mul_of_nonneg_left hw_le (by positivity)
    have hden := pow_le_pow_left₀ h1sub.le
      (one_sub_exp_neg_le_norm_one_add_wPlusC hk φ (z := z - (α : ℂ)) (by simp [hz])) 2
    exact div_le_div₀ (by positivity) hnum (pow_pos h1sub 2) hden
  let Cr : ℝ := (1 + Real.exp φ) / (1 - Real.exp (-φ))
  let Cdr : ℝ := k * ‖γ - 1‖ * Real.exp (-φ) / (1 - Real.exp (-φ)) ^ 2
  have hψ_PV : HasHilbertPV ψ (fun x ↦ I * ψ x) := by
    rw [hψ_eq]
    simpa only [sub_zero] using hasHilbertPV_of_upperHalfPlane_exp_decay
      (G := ψC) (c_inf := 0) (C := Cr) (k := k)
      (fun z hz ↦ (hE_deriv z).differentiableAt.mul (hr_deriv z hz).differentiableAt)
      (by positivity) hk fun u y hy ↦ by
        rw [sub_zero]; dsimp only [ψC]; rw [norm_mul, mul_comm]
        exact mul_le_mul (hr_bound _ (by simp [hy])) (hE_bound u y hy) (norm_nonneg _)
          (by positivity)
  have hdψ_PV : HasHilbertPV (deriv ψ) (fun x ↦ I * deriv ψ x) := by
    rw [hψ_deriv]
    simpa only [sub_zero] using hasHilbertPV_of_upperHalfPlane_exp_decay
      (G := dψC) (c_inf := 0) (C := lam * Cr + Cdr) (k := k)
      hdψC_diff (by positivity) hk fun u y hy ↦ by
        let z : ℂ := (u : ℂ) + (y : ℂ) * I
        rw [sub_zero]; dsimp only [dψC]; rw [norm_mul, mul_comm]
        have hin : ‖I * (lam : ℂ) * rC z + drC z‖ ≤ lam * Cr + Cdr := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hdr_bound z (by simp [z, hy])))
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ lam)]
          exact mul_le_mul_of_nonneg_left (hr_bound z (by simp [z, hy])) (by positivity)
        exact mul_le_mul hin (hE_bound u y hy) (norm_nonneg _) (by positivity)
  have hψ_diffR : Differentiable ℝ ψ := by
    rw [hψ_eq]
    exact differentiable_ofReal_of_upper fun z hz ↦
      (hE_deriv z).differentiableAt.mul (hr_deriv z hz).differentiableAt
  have hdψ_cont : Continuous (deriv ψ) := by
    rw [hψ_deriv]; exact (differentiable_ofReal_of_upper hdψC_diff).continuous
  have hdψ_diffR : Differentiable ℝ (deriv ψ) := by
    rw [hψ_deriv]; exact differentiable_ofReal_of_upper hdψC_diff
  have hψ_int : ∫ x in (0 : ℝ)..(2 * Real.pi / k), ψ x = 0 :=
    ((laxZeroMinusWavePlus_periodic_integral_eq_zero_iff hk hφ (by positivity) ξ₀ t).mpr
      ⟨s, Nat.le_add_left 1 m, rfl⟩).2
  have hdψ_int : ∫ x in (0 : ℝ)..(2 * Real.pi / k), deriv ψ x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ)
      (fun x _ ↦ (hψ_diffR x).hasDerivAt) (hdψ_cont.intervalIntegrable _ _)]
    have hper := laxEigenfunctionSeq_periodic hk hφ ξ₀ (m + 2) 0 t
    rw [zero_add] at hper
    dsimp only [ψ]; rw [hper, sub_self]
  have hψ_projR : ∀ x : ℝ, projPlus ψ x = ψ x := projPlus_eq_self_of_PV hψ_PV
  have hdψ_projR : ∀ x : ℝ, projPlus (deriv ψ) x = deriv ψ x := projPlus_eq_self_of_PV hdψ_PV
  have hψ_proj : ∀ x : ℝ, projPlusPeriodic L ψ x = ψ x :=
    projPlusPeriodic_eq_self_of_PV hψ_int hψ_PV
  have hdψ_proj : ∀ x : ℝ, projPlusPeriodic L (deriv ψ) x = deriv ψ x :=
    projPlusPeriodic_eq_self_of_PV hdψ_int hdψ_PV
  obtain ⟨_, _, _, _, _, _, _, _, _, hEq1, _, _⟩ :=
    (isLaxPairSolution_def _ _ _ _).mp (laxZeroMinus_isLaxPairSolution hk hφ ξ₀ lam)
  have huψ : (fun y : ℝ ↦ (u y : ℂ) * ψ y) =
      fun y : ℝ ↦ (-I) * deriv ψ y - (lam : ℂ) * ψ y := by
    ext y
    have h1 := hEq1 y t
    simp only [sub_zero] at h1
    dsimp only [u, ψ, laxEigenfunctionSeq_succ, s, lam] at h1 ⊢
    linear_combination h1
  have hψ_ne : ψ ≠ 0 := fun h ↦ laxEigenfunctionSeq_ne_zero hk hφ ξ₀ (m + 2) 0 t (congrFun h 0)
  have hInt : IntervalIntegrable (fun y : ℝ ↦ (u y : ℂ) * ψ y) volume 0 L := by
    rw [huψ]
    exact ((continuous_const.mul hdψ_cont).sub
      (continuous_const.mul hψ_diffR.continuous)).intervalIntegrable 0 L
  have hPV : ∃ Huf : ℝ → ℂ, HasHilbertPV (fun y : ℝ ↦ (u y : ℂ) * ψ y) Huf :=
    ⟨_, by
      rw [huψ]
      exact (hdψ_PV.const_mul (-I)).sub (continuous_const.mul hdψ_cont)
        (hdψ_diffR.const_mul _) (continuous_const.mul hψ_diffR.continuous)
        (hψ_diffR.const_mul _) (hψ_PV.const_mul _)⟩
  have hψ_holo : ∃ F : ℂ → ℂ, (∀ x : ℝ, F (x : ℂ) = ψ x) ∧
      (∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ F z) ∧
      ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M :=
    ⟨fun z ↦ laxEigenfunctionSeqC k φ ξ₀ (m + 2) z t,
      fun x ↦ laxEigenfunctionSeqC_ofReal k φ ξ₀ (m + 2) x t,
      fun z hz ↦ differentiableAt_laxEigenfunctionSeqC hk hφ ξ₀ (m + 2) hz t,
      laxEigenfunctionSeqC_bounded hk hφ ξ₀ (m + 2) t⟩
  refine ⟨hψ_proj, ?_, ?_⟩
  · rw [isPeriodicLaxEigenfunction_def]
    refine ⟨div_pos (by positivity) hk, hψ_ne, hψ_diffR,
      fun x ↦ laxEigenfunctionSeq_periodic hk hφ ξ₀ (m + 2) x t, ⟨_, hψ_PV⟩, hψ_proj,
      hInt, hPV, fun x ↦ ?_⟩
    rw [laxOpPeriodic_def, huψ,
      projPlusPeriodic_linear_sub L (-I) (lam : ℂ) hdψ_cont hdψ_diffR hψ_diffR.continuous
        hψ_diffR hdψ_PV hψ_PV,
      hdψ_proj, hψ_proj, laxEigenvalueSeq_succ]
    dsimp only [lam, s]; ring
  · rw [isLaxEigenfunction_def]
    refine ⟨hψ_ne, hψ_diffR, hψ_holo, hPV, fun x ↦ ?_⟩
    rw [laxOp_def, huψ,
      projPlus_linear_sub (-I) (lam : ℂ) hdψ_cont hdψ_diffR hψ_diffR.continuous hψ_diffR
        hdψ_PV hψ_PV,
      hdψ_projR, hψ_projR, laxEigenvalueSeq_succ]
    dsimp only [lam, s]; ring

/-- Periodic Hardy projection invariance `P^+_L ψ_n = ψ_n` for every `n : ℕ`. -/
theorem projPlusPeriodic_laxEigenfunctionSeq {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ : ℝ) (n : ℕ) (x t : ℝ) :
    projPlusPeriodic (2 * Real.pi / k) (fun y ↦ laxEigenfunctionSeq k φ ξ₀ n y t) x =
      laxEigenfunctionSeq k φ ξ₀ n x t := by
  rcases n with _ | _ | m
  · exact (zero_mode_proj_and_eigen hk hφ ξ₀ t).1 x
  · exact (one_mode_proj_and_eigen hk hφ ξ₀ t).1 x
  · exact (pos_mode_proj_and_eigen hk hφ ξ₀ t m).1 x

/-- **Complete Periodic Hardy Eigenfunction Theorem**:
for every `k, φ > 0`, `ξ₀, t : ℝ`, and `n : ℕ`, `laxEigenfunctionSeq k φ ξ₀ n · t` is a
differentiable `(2 π / k)`-periodic eigenfunction of `laxOpPeriodic (2 * Real.pi / k)` on
`periodicWave k φ ξ₀ · t` with eigenvalue `laxEigenvalueSeq k φ n`. -/
theorem laxEigenfunctionSeq_isPeriodicLaxEigenfunction {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ t : ℝ) :
    ∀ n : ℕ, IsPeriodicLaxEigenfunction (2 * Real.pi / k) (fun x ↦ periodicWave k φ ξ₀ x t)
      (laxEigenvalueSeq k φ n) (fun x ↦ laxEigenfunctionSeq k φ ξ₀ n x t) := by
  intro n
  rcases n with _ | _ | m
  · exact (zero_mode_proj_and_eigen hk hφ ξ₀ t).2
  · exact (one_mode_proj_and_eigen hk hφ ξ₀ t).2.1
  · exact (pos_mode_proj_and_eigen hk hφ ξ₀ t m).2.1

/-- **Real-Line Lax Eigenfunction Theorem for `n ≥ 1`**:
for every `k, φ > 0`, `ξ₀, t : ℝ`, and `n ≥ 1`, `laxEigenfunctionSeq k φ ξ₀ n · t` solves
`IsLaxEigenfunction` for the real-line operator `laxOp` on `periodicWave k φ ξ₀ · t` with
eigenvalue `laxEigenvalueSeq k φ n`. -/
theorem laxEigenfunctionSeq_isLaxEigenfunction {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ t : ℝ) :
    ∀ {n : ℕ}, 1 ≤ n → IsLaxEigenfunction (fun x ↦ periodicWave k φ ξ₀ x t)
      (laxEigenvalueSeq k φ n) (fun x ↦ laxEigenfunctionSeq k φ ξ₀ n x t) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _ | m
  · exact (one_mode_proj_and_eigen hk hφ ξ₀ t).2.2
  · exact (pos_mode_proj_and_eigen hk hφ ξ₀ t m).2.2

end Papers.arxiv_2312_10268

end
