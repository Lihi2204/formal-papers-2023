module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019v1,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_12019.GeneralizedDwdModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized DWD: 1D Barrier Subproblem and Linear System Solvers

This module formalizes Sections 3.2 and 3.3 of Amruth and Lam (`arXiv:2305.12019v1`):

1. **One-Dimensional Barrier Subproblem (Eq. (10), Eq. (12), Section 3.2)**:
   smoothness, positive second derivative, strict convexity on `(0, ∞)`, first-order optimality
   characterization `s - a = (q σ⁻¹) / s^(q + 1)`, existence and uniqueness of the global
   minimizer on `(0, ∞)`, and exact closed-form Newton update step.
2. **Linear System Solvers (Eq. (8), Proposition 3, Eq. (16), Eq. (17),
   Section 3.3)**: positive definiteness of the `(d + 1) × (d + 1)` saddle-point matrix `A`,
   explicit genuine two-class `Z ≠ 0` counterexamples documenting the `D` vs. `D²` discrepancy
   in Proposition 3 (Eqs. (13)–(15)), Eq. (16), and the
   spectral proximal inverse (Eq. (17)), unconditional Sherman–Morrison–Woodbury (SMW2)
   factorization and two-sided inverse identities (`H * H⁻¹ = I`, `A * A⁻¹ = I`) with
   `K = I_n + μ⁻² Zᵀ Z` positive definite and `1 + \bar{y}ᵀ J⁻¹ \bar{y} > 0`, Schur complement
   positivity and unique closed-form solve for `T = L I_d - Z Zᵀ`, and partial spectral
   preconditioner `T = λ_ℓ I_d + ∑_{i < ℓ - 1} (λ_i - λ_ℓ) v_i v_iᵀ - Z Zᵀ` with nonnegative
   eigenvalue corollary.

## Source correspondence

Read against `HDLSS_DWD.tex` (`arXiv:2305.12019v1`, Sections 3.2–3.3):
* Section 3.2 (Eq. (12), lines 869–908): `subproblemPhi`, `subproblemPhiDeriv`,
  `subproblemPhiSecondDeriv`, `strictConvexOn_Ioi_subproblemPhi`, `isMinOn_Ioi_subproblemPhi_iff`,
  `existsUnique_isMinOn_Ioi_subproblemPhi`, `newtonStepSubproblem`, `newtonStepSubproblem_eq`.
* Section 3.3 (Eq. (8), Proposition 3 Eqs. (13)–(15), lines
  911–1089): `linsysMatrix`, `linsysMatrix_posDef`,
  `proposition3_literal_counterexample`, `linsysMatrix_eq_smw2_decomp`, `smw2MatrixK`,
  `smw2MatrixK_posDef`, `smw2_denom_pos`, `smw2_H_eq_rankOne`, `smw2_H_mul_inv`,
  `smw2_mul_inv_eq_one`, `maxEigProxT`, `maxEigProxT_posSemidef`, `schurComplementSolve_iff`,
  `schurComplementScalar_pos`, `schurComplementSolve_eq`, `existsUnique_schurComplementSolve`,
  `schurComplement_literal_counterexample`, `spectralProxT`, `spectralProxT_posSemidef`,
  `spectralProxT_mul_inv_eq_one`, `eigenpair_ZZt_nonneg`,
  `spectralProxT_mul_inv_eq_one_of_eigenpairs`, `spectralProxT_literal_counterexample`.

## Formalization Notes

Proposition 3 (Eqs. (13)–(15)), Eq. (16), and the inverse of
`Z Zᵀ + D + \mathcal{T}` (lines 954–995 and 1050–1088) write `D` and `μ` in place of `D²` and
`μ²`. The genuine two-class `Z ≠ 0` counterexamples `proposition3_literal_counterexample`,
`schurComplement_literal_counterexample` (at `d = 1, n = 2, D = 2 I₁`), and
`spectralProxT_literal_counterexample` (at `d = 3, n = 3, D = 2 I₃, λ₁ = 8 > λ₂ = 2`) exhibit
the literal failure, while the repaired statements hold unconditionally for `D = μ I_d` (`μ ≠ 0`)
and `y ≠ 0`.
-/

public section

namespace Papers.arxiv_2305_12019

open Finset Matrix Real
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-! ### 1. One-Dimensional Barrier Subproblem and Newton Step (`Section 3.2`) -/

/-- One-dimensional subproblem objective `φ(s) = s^(-q) + (σ / 2) (s - a)²` for `s > 0`. -/
def subproblemPhi (q σ a s : ℝ) : ℝ :=
  s ^ (-q) + (σ / 2) * (s - a) ^ 2

theorem subproblemPhi_def (q σ a s : ℝ) :
    subproblemPhi q σ a s = s ^ (-q) + (σ / 2) * (s - a) ^ 2 := by rfl

/-- First derivative `φ'(s) = -q s^(-q - 1) + σ (s - a)` for `s > 0` (line 893). -/
def subproblemPhiDeriv (q σ a s : ℝ) : ℝ :=
  -q * s ^ (-q - 1) + σ * (s - a)

theorem subproblemPhiDeriv_def (q σ a s : ℝ) :
    subproblemPhiDeriv q σ a s = -q * s ^ (-q - 1) + σ * (s - a) := by rfl

/-- Second derivative `φ''(s) = q (q + 1) s^(-q - 2) + σ` for `s > 0` (line 893). -/
def subproblemPhiSecondDeriv (q σ s : ℝ) : ℝ :=
  q * (q + 1) * s ^ (-q - 2) + σ

theorem subproblemPhiSecondDeriv_def (q σ s : ℝ) :
    subproblemPhiSecondDeriv q σ s = q * (q + 1) * s ^ (-q - 2) + σ := by rfl

theorem hasDerivAt_subproblemPhi {q σ a s : ℝ} (hs : 0 < s) :
    HasDerivAt (subproblemPhi q σ a) (subproblemPhiDeriv q σ a s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-q)) ((-q) * s ^ (-q - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ (σ / 2) * (x - a) ^ 2) ((σ / 2) * (2 * (s - a) ^ 1 * 1)) s :=
    ((hasDerivAt_id s).sub_const a |>.pow 2).const_mul (σ / 2)
  convert h1.add h2 using 2
  · ext x
    dsimp only [subproblemPhi, Pi.add_apply]
  · dsimp only [subproblemPhiDeriv]
    ring

theorem hasDerivAt_subproblemPhiDeriv {q σ a s : ℝ} (hs : 0 < s) :
    HasDerivAt (subproblemPhiDeriv q σ a) (subproblemPhiSecondDeriv q σ s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -q * x ^ (-q - 1))
      (-q * ((-q - 1) * s ^ (-q - 1 - 1))) s :=
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (-q)
  have h2 : HasDerivAt (fun x : ℝ ↦ σ * (x - a)) (σ * 1) s :=
    ((hasDerivAt_id s).sub_const a).const_mul σ
  convert h1.add h2 using 2
  · ext x
    dsimp only [subproblemPhiDeriv, Pi.add_apply]
  · dsimp only [subproblemPhiSecondDeriv]
    have hexp : -q - 1 - 1 = -q - 2 := by ring
    rw [hexp]
    ring

theorem subproblemPhiSecondDeriv_pos {q σ s : ℝ} (hq : 0 < q) (hσ : 0 < σ) (hs : 0 < s) :
    0 < subproblemPhiSecondDeriv q σ s := by
  dsimp only [subproblemPhiSecondDeriv]
  have hpow : 0 < s ^ (-q - 2) := Real.rpow_pos_of_pos hs _
  positivity

private lemma deriv_subproblemPhi_eq_on_Ioi (q σ a : ℝ) :
    Set.EqOn (deriv (subproblemPhi q σ a)) (subproblemPhiDeriv q σ a) (Set.Ioi 0) :=
  fun _ hs ↦ (hasDerivAt_subproblemPhi hs).deriv

private lemma deriv2_subproblemPhi_eq_on_Ioi (q σ a : ℝ) :
    Set.EqOn (deriv^[2] (subproblemPhi q σ a)) (subproblemPhiSecondDeriv q σ) (Set.Ioi 0) := by
  intro s hs
  have hev : deriv (subproblemPhi q σ a) =ᶠ[nhds s] subproblemPhiDeriv q σ a :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) (deriv_subproblemPhi_eq_on_Ioi q σ a)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [hev.deriv_eq]
  exact (hasDerivAt_subproblemPhiDeriv hs).deriv

private lemma strictMonoOn_Ioi_subproblemPhiDeriv {q σ a : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    StrictMonoOn (subproblemPhiDeriv q σ a) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun s hs ↦ (hasDerivAt_subproblemPhiDeriv hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_subproblemPhiDeriv hs).deriv]
    exact subproblemPhiSecondDeriv_pos hq hσ hs

/-- Strict convexity of `φ(s) = s^(-q) + (σ / 2) (s - a)²` on `(0, ∞)` for `q > 0`, `σ > 0`
(line 880). -/
theorem strictConvexOn_Ioi_subproblemPhi {q σ a : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Set.Ioi 0) (subproblemPhi q σ a) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_
  · exact fun s hs ↦ (hasDerivAt_subproblemPhi hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [deriv2_subproblemPhi_eq_on_Ioi q σ a hs]
    exact subproblemPhiSecondDeriv_pos hq hσ hs

private lemma subproblemPhiDeriv_eq_zero_iff {q σ a s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    subproblemPhiDeriv q σ a s = 0 ↔ s - a = (q * σ⁻¹) / s ^ (q + 1) := by
  have hpow : s ^ (-q - 1) = (s ^ (q + 1))⁻¹ := by
    have hexp : -q - 1 = -(q + 1) := by ring
    rw [hexp, Real.rpow_neg hs.le]
  have hpow_ne : s ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  dsimp only [subproblemPhiDeriv]
  rw [hpow]
  constructor
  · intro h
    have h1 : σ * (s - a) = q * (s ^ (q + 1))⁻¹ := by linarith
    calc s - a = σ⁻¹ * (σ * (s - a)) := by field_simp [hσ.ne']
      _ = σ⁻¹ * (q * (s ^ (q + 1))⁻¹) := by rw [h1]
      _ = (q * σ⁻¹) / s ^ (q + 1) := by ring
  · intro h
    have h1 : σ * (s - a) = q * (s ^ (q + 1))⁻¹ := by
      rw [h]
      field_simp [hσ.ne', hpow_ne]
    linarith

/-- First-order optimality condition for Eq. (12) on `(0, ∞)`: `s > 0` minimizes
`φ` on `(0, ∞)` if and only if `s - a = (q σ⁻¹) / s^(q + 1)` (line 884). -/
theorem isMinOn_Ioi_subproblemPhi_iff {q σ a s : ℝ} (hq : 0 < q) (hσ : 0 < σ) (hs : 0 < s) :
    IsMinOn (subproblemPhi q σ a) (Set.Ioi 0) s ↔ s - a = (q * σ⁻¹) / s ^ (q + 1) := by
  rw [← subproblemPhiDeriv_eq_zero_iff hσ hs]
  constructor
  · intro hmin
    exact (hmin.isLocalMin (Ioi_mem_nhds hs)).hasDerivAt_eq_zero (hasDerivAt_subproblemPhi hs)
  · intro hderiv t ht
    dsimp only [Set.mem_ofPred_eq]
    rcases lt_trichotomy t s with hts | rfl | hst
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (subproblemPhi q σ a)
        (subproblemPhiDeriv q σ a) hts
        (fun x hx ↦
          (hasDerivAt_subproblemPhi (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_subproblemPhi (lt_trans ht hx.1))
      have hc_pos : 0 < c := lt_trans ht hc.1
      have hderiv_lt : subproblemPhiDeriv q σ a c < 0 := by
        rw [← hderiv]
        exact strictMonoOn_Ioi_subproblemPhiDeriv hq hσ hc_pos hs hc.2
      have hsub_pos : 0 < s - t := sub_pos.mpr hts
      have hprod_neg : subproblemPhiDeriv q σ a c * (s - t) < 0 :=
        mul_neg_of_neg_of_pos hderiv_lt hsub_pos
      have hdiff : subproblemPhi q σ a s - subproblemPhi q σ a t =
          subproblemPhiDeriv q σ a c * (s - t) :=
        (div_eq_iff hsub_pos.ne').mp hslope.symm
      linarith
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (subproblemPhi q σ a)
        (subproblemPhiDeriv q σ a) hst
        (fun x hx ↦
          (hasDerivAt_subproblemPhi (lt_of_lt_of_le hs hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_subproblemPhi (lt_trans hs hx.1))
      have hc_pos : 0 < c := lt_trans hs hc.1
      have hderiv_pos : 0 < subproblemPhiDeriv q σ a c := by
        rw [← hderiv]
        exact strictMonoOn_Ioi_subproblemPhiDeriv hq hσ hs hc_pos hc.1
      have hsub_pos : 0 < t - s := sub_pos.mpr hst
      have hprod_pos : 0 < subproblemPhiDeriv q σ a c * (t - s) := mul_pos hderiv_pos hsub_pos
      have hdiff : subproblemPhi q σ a t - subproblemPhi q σ a s =
          subproblemPhiDeriv q σ a c * (t - s) :=
        (div_eq_iff hsub_pos.ne').mp hslope.symm
      linarith

/-- Existence and uniqueness of the positive minimizer of Eq. (12) on `(0, ∞)` for
`q > 0` and `σ > 0` (lines 880–881). -/
theorem existsUnique_isMinOn_Ioi_subproblemPhi {q σ a : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    ∃! s ∈ Set.Ioi 0, IsMinOn (subproblemPhi q σ a) (Set.Ioi 0) s := by
  let M : ℝ := max 1 (σ * (1 - a) / q)
  have hM_ge_one : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let s₁ : ℝ := M⁻¹
  have hs₁_pos : 0 < s₁ := inv_pos.mpr hM_pos
  have hs₁_le_one : s₁ ≤ 1 := inv_le_one_of_one_le₀ hM_ge_one
  let s₂ : ℝ := max 1 (a + q * σ⁻¹)
  have hs₂_ge_one : 1 ≤ s₂ := le_max_left 1 _
  have hs₁_le_s₂ : s₁ ≤ s₂ := le_trans hs₁_le_one hs₂_ge_one
  have hd₁ : subproblemPhiDeriv q σ a s₁ ≤ 0 := by
    dsimp only [subproblemPhiDeriv]
    have hexp : -q - 1 = -(q + 1) := by ring
    have hpow : s₁ ^ (-q - 1) = M ^ (q + 1) := by
      dsimp only [s₁]
      rw [hexp, Real.rpow_neg (inv_nonneg.mpr hM_pos.le), Real.inv_rpow hM_pos.le, inv_inv]
    have hM_le_pow : M ≤ M ^ (q + 1) := by
      calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
        _ ≤ M ^ (q + 1) := Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith)
    have hM_bound : σ * (1 - a) / q ≤ M := le_max_right 1 _
    have hq_bound : σ * (1 - a) ≤ q * M ^ (q + 1) := by
      have h1 : σ * (1 - a) ≤ q * M := (div_le_iff₀' hq).mp hM_bound
      nlinarith [mul_le_mul_of_nonneg_left hM_le_pow hq.le]
    have hσ_mono : σ * (s₁ - a) ≤ σ * (1 - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hσ.le
    rw [hpow]
    linarith
  have hd₂ : 0 ≤ subproblemPhiDeriv q σ a s₂ := by
    dsimp only [subproblemPhiDeriv]
    have hpow_le : s₂ ^ (-q - 1) ≤ 1 := by
      calc s₂ ^ (-q - 1) ≤ (1 : ℝ) ^ (-q - 1) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hs₂_ge_one (by linarith)
        _ = 1 := Real.one_rpow _
    have ha_bound : a + q * σ⁻¹ ≤ s₂ := le_max_right 1 _
    have hq_bound : q ≤ σ * (s₂ - a) := by
      have h1 : q * σ⁻¹ ≤ s₂ - a := by linarith
      calc q = σ * (q * σ⁻¹) := by field_simp [hσ.ne']
        _ ≤ σ * (s₂ - a) := mul_le_mul_of_nonneg_left h1 hσ.le
    nlinarith [mul_le_mul_of_nonneg_left hpow_le hq.le]
  have hcont : ContinuousOn (subproblemPhiDeriv q σ a) (Set.Icc s₁ s₂) :=
    fun x hx ↦ (hasDerivAt_subproblemPhiDeriv (lt_of_lt_of_le hs₁_pos hx.1)).continuousAt
      |>.continuousWithinAt
  obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc hs₁_le_s₂ hcont ⟨hd₁, hd₂⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs₁_pos hs_mem.1
  have hs_min : IsMinOn (subproblemPhi q σ a) (Set.Ioi 0) s :=
    (isMinOn_Ioi_subproblemPhi_iff hq hσ hs_pos).mpr
      ((subproblemPhiDeriv_eq_zero_iff hσ hs_pos).mp hs_zero)
  refine ⟨s, ⟨hs_pos, hs_min⟩, fun t ⟨ht_pos, ht_min⟩ ↦ ?_⟩
  have ht_zero : subproblemPhiDeriv q σ a t = 0 :=
    (subproblemPhiDeriv_eq_zero_iff hσ ht_pos).mpr
      ((isMinOn_Ioi_subproblemPhi_iff hq hσ ht_pos).mp ht_min)
  exact strictMonoOn_Ioi_subproblemPhiDeriv hq hσ |>.injOn ht_pos hs_pos
    (ht_zero.trans hs_zero.symm)

/-- Single exact Newton iteration `s - φ'(s) / φ''(s)` for the 1D subproblem (line 893). -/
def newtonStepSubproblem (q σ a s : ℝ) : ℝ :=
  s - subproblemPhiDeriv q σ a s / subproblemPhiSecondDeriv q σ s

theorem newtonStepSubproblem_def (q σ a s : ℝ) :
    newtonStepSubproblem q σ a s =
      s - subproblemPhiDeriv q σ a s / subproblemPhiSecondDeriv q σ s := by rfl

/-- Closed-form Newton step formula (line 894):
`s - φ'(s) / φ''(s) = s ((q (q + 2) σ⁻¹ + a s^(q + 1)) / (q (q + 1) σ⁻¹ + s^(q + 2)))`. -/
theorem newtonStepSubproblem_eq {q σ a s : ℝ} (hq : 0 < q) (hσ : 0 < σ) (hs : 0 < s) :
    newtonStepSubproblem q σ a s =
      s * ((q * (q + 2) * σ⁻¹ + a * s ^ (q + 1)) / (q * (q + 1) * σ⁻¹ + s ^ (q + 2))) := by
  have h2_pos : 0 < subproblemPhiSecondDeriv q σ s := subproblemPhiSecondDeriv_pos hq hσ hs
  have hpow_pos : 0 < s ^ (q + 2) := Real.rpow_pos_of_pos hs _
  have hden_pos : 0 < q * (q + 1) * σ⁻¹ + s ^ (q + 2) := by positivity
  have hp1 : s ^ (-q - 2) * s ^ (q + 2) = 1 := by
    rw [← Real.rpow_add hs]; simp [Real.rpow_zero]
  have hp2 : s ^ (-q - 1) * s ^ (q + 2) = s := by
    rw [← Real.rpow_add hs, show -q - 1 + (q + 2) = 1 by ring, Real.rpow_one]
  have hp3 : s ^ (q + 2) = s * s ^ (q + 1) := by
    rw [show q + 2 = 1 + (q + 1) by ring, Real.rpow_add hs, Real.rpow_one]
  rw [newtonStepSubproblem, sub_div' h2_pos.ne', ← mul_div_assoc,
    div_eq_div_iff h2_pos.ne' hden_pos.ne']
  dsimp only [subproblemPhiDeriv, subproblemPhiSecondDeriv]
  apply mul_right_cancel₀ hpow_pos.ne'
  calc (s * (q * (q + 1) * s ^ (-q - 2) + σ) - (-q * s ^ (-q - 1) + σ * (s - a))) *
          (q * (q + 1) * σ⁻¹ + s ^ (q + 2)) * s ^ (q + 2)
      = (s * (q * (q + 1) * (s ^ (-q - 2) * s ^ (q + 2)) + σ * s ^ (q + 2)) -
          (-q * (s ^ (-q - 1) * s ^ (q + 2)) + σ * (s - a) * s ^ (q + 2))) *
            (q * (q + 1) * σ⁻¹ + s ^ (q + 2)) := by ring
    _ = s * (q * (q + 2) + σ * a * s ^ (q + 1)) * (q * (q + 1) * σ⁻¹ + s ^ (q + 2)) := by
          rw [hp1, hp2, hp3]; ring
    _ = s * (q * (q + 2) * σ⁻¹ + a * s ^ (q + 1)) *
          (q * (q + 1) * (s ^ (-q - 2) * s ^ (q + 2)) + σ * s ^ (q + 2)) := by
          rw [hp1]; field_simp [hσ.ne']
    _ = s * (q * (q + 2) * σ⁻¹ + a * s ^ (q + 1)) *
          (q * (q + 1) * s ^ (-q - 2) + σ) * s ^ (q + 2) := by ring

/-! ### 2. Linear System Solvers (`Section 3.3`) -/

/-- `(d + 1) × (d + 1)` saddle-point linear system coefficient matrix
`A = [[Z Zᵀ + D² + T, Z y], [(Z y)ᵀ, yᵀ y]]`. -/
def linsysMatrix {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Z * Zᵀ + D ^ 2 + T) (Matrix.of fun i (_ : Fin 1) ↦ (Z *ᵥ y) i)
    (Matrix.of fun (_ : Fin 1) j ↦ (Z *ᵥ y) j) (Matrix.of fun _ _ ↦ y ⬝ᵥ y)

theorem linsysMatrix_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (D T : Matrix (Fin d) (Fin d) ℝ) :
    linsysMatrix Z y D T =
      Matrix.fromBlocks (Z * Zᵀ + D ^ 2 + T) (Matrix.of fun i (_ : Fin 1) ↦ (Z *ᵥ y) i)
        (Matrix.of fun (_ : Fin 1) j ↦ (Z *ᵥ y) j) (Matrix.of fun _ _ ↦ y ⬝ᵥ y) := by rfl

private lemma dotProduct_self_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

private lemma dotProduct_self_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  simpa only [dotProduct, sq] using
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma dotProduct_mulVec_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u₁ : α → ℝ) (u₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Positive definiteness of `linsysMatrix Z y (μ • 1) T` whenever `μ ≠ 0`, `T` is symmetric
positive semidefinite, and `y ≠ 0` (line 848). -/
theorem linsysMatrix_posDef {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) {y : Fin n → ℝ} (hy : y ≠ 0)
    {μ : ℝ} (hμ : μ ≠ 0) {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosSemidef) :
    (linsysMatrix Z y (μ • 1) T).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hTsym : T j i = T i j := by
        simpa using congr_fun (congr_fun hT.isHermitian.eq i) j
      simp [linsysMatrix, sq, Matrix.mul_apply, Matrix.one_apply, eq_comm, hTsym, mul_comm]
    · fin_cases j; simp [linsysMatrix]
    · fin_cases i; simp [linsysMatrix]
    · fin_cases i; fin_cases j; simp [linsysMatrix]
  · let w : Fin d → ℝ := fun i ↦ x (Sum.inl i)
    let β : ℝ := x (Sum.inr 0)
    have hx_eq : x = Sum.elim w (fun _ ↦ β) := by
      ext i
      rcases i with i | i
      · rfl
      · fin_cases i; rfl
    have hquad : star x ⬝ᵥ (linsysMatrix Z y (μ • 1) T *ᵥ x) =
        ((Zᵀ *ᵥ w + β • y) ⬝ᵥ (Zᵀ *ᵥ w + β • y)) + μ ^ 2 * (w ⬝ᵥ w) + w ⬝ᵥ (T *ᵥ w) := by
      rw [hx_eq]
      simp only [star_trivial, linsysMatrix, Matrix.fromBlocks_mulVec, sum_elim_dotProduct,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      have hcol : ((Matrix.of fun i (_ : Fin 1) ↦ (Z *ᵥ y) i) *ᵥ fun _ : Fin 1 ↦ β) =
          β • (Z *ᵥ y) := by ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      have hrow : ((Matrix.of fun (_ : Fin 1) j ↦ (Z *ᵥ y) j) *ᵥ w) 0 = (Z *ᵥ y) ⬝ᵥ w := by
        simp [Matrix.mulVec, dotProduct]
      have hbr : ((Matrix.of fun _ _ : Fin 1 ↦ y ⬝ᵥ y) *ᵥ fun _ : Fin 1 ↦ β) 0 =
          β * (y ⬝ᵥ y) := by simp [Matrix.mulVec, dotProduct, mul_comm]
      have hFin1 : ∀ v : Fin 1 → ℝ, (fun _ : Fin 1 ↦ β) ⬝ᵥ v = β * v 0 :=
        fun v ↦ by simp [dotProduct]
      have hD2 : ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 *ᵥ w) = (μ ^ 2) • w := by
        ext i; simp [sq, Matrix.smul_mulVec]; ring
      rw [hcol, hFin1, Pi.add_apply, hrow, hbr]
      simp only [Matrix.add_mulVec, hD2, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hZZ : w ⬝ᵥ ((Z * Zᵀ) *ᵥ w) = (Zᵀ *ᵥ w) ⬝ᵥ (Zᵀ *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec]
        simpa only [Matrix.transpose_transpose] using dotProduct_mulVec_transpose Z w (Zᵀ *ᵥ w)
      have hwZy : w ⬝ᵥ (Z *ᵥ y) = y ⬝ᵥ (Zᵀ *ᵥ w) :=
        (dotProduct_mulVec_transpose Z w y).trans (dotProduct_comm _ _)
      have hZy : (Z *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (Zᵀ *ᵥ w) := (dotProduct_comm _ _).trans hwZy
      have hwy : (Zᵀ *ᵥ w) ⬝ᵥ y = y ⬝ᵥ (Zᵀ *ᵥ w) := dotProduct_comm _ _
      rw [hZZ, hwZy, hZy]
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hwy]; ring
    have hterm1 : 0 ≤ (Zᵀ *ᵥ w + β • y) ⬝ᵥ (Zᵀ *ᵥ w + β • y) := dotProduct_self_nonneg _
    have hterm2 : 0 ≤ μ ^ 2 * (w ⬝ᵥ w) := mul_nonneg (sq_nonneg μ) (dotProduct_self_nonneg w)
    have hterm3 : 0 ≤ w ⬝ᵥ (T *ᵥ w) := by
      simpa only [star_trivial] using hT.dotProduct_mulVec_nonneg w
    rw [hquad]
    by_cases hw : w = 0
    · have hβ : β ≠ 0 := fun hβ0 ↦ hx <| by
        rw [hx_eq]
        ext i
        rcases i with i | i
        · simp [hw]
        · fin_cases i; simp [hβ0]
      have hpos1 : 0 < (Zᵀ *ᵥ w + β • y) ⬝ᵥ (Zᵀ *ᵥ w + β • y) := by
        rw [hw, Matrix.mulVec_zero, zero_add]
        exact dotProduct_self_pos_of_ne_zero (smul_ne_zero hβ hy)
      linarith
    · have hpos2 : 0 < μ ^ 2 * (w ⬝ᵥ w) :=
        mul_pos (sq_pos_of_ne_zero hμ) (dotProduct_self_pos_of_ne_zero hw)
      linarith

/-- Block matrix `U = [[Z, 0], [yᵀ, ‖y‖]] ∈ ℝ^{(d + 1) × (n + 1)}` in Proposition 3. -/
def smw2U {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks Z 0 (Matrix.of fun (_ : Fin 1) j ↦ y j)
    (Matrix.of fun _ _ ↦ Real.sqrt (y ⬝ᵥ y))

theorem smw2U_def {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    smw2U Z y =
      Matrix.fromBlocks Z 0 (Matrix.of fun (_ : Fin 1) j ↦ y j)
        (Matrix.of fun _ _ ↦ Real.sqrt (y ⬝ᵥ y)) := by rfl

/-- Signature matrix `E = diag(I_n, -1) ∈ ℝ^{(n + 1) × (n + 1)}` in Proposition 3. -/
def smw2E (n : ℕ) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem smw2E_def (n : ℕ) :
    smw2E n =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

/-- **Counterexample to the literal Proposition 3 formula (Eq. (13), lines 956–962)**: on
genuine two-class data (`d = 1, n = 2`, `Z ≠ 0`), the literal paper identity
`diag(D, ‖y‖²) + U E Uᵀ = A` fails when `D = 2 I₁` because Eq. (8) contains
`D² = 4 I₁` rather than `D = 2 I₁`. -/
theorem proposition3_literal_counterexample :
    ∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (y : Fin 2 → ℝ) (Z : Matrix (Fin 1) (Fin 2) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ),
      X = Matrix.of ![![(1 : ℝ), -1]] ∧
      y = ![1, -1] ∧
      Z = signedDataMatrix X y ∧
      D = (2 : ℝ) • 1 ∧
      IsBinaryLabels y ∧ (∃ i, y i = 1) ∧ (∃ j, y j = -1) ∧ Z ≠ 0 ∧
      Matrix.fromBlocks D 0 0 (Matrix.of fun _ _ ↦ y ⬝ᵥ y) +
        smw2U Z y * smw2E 2 * (smw2U Z y)ᵀ ≠ linsysMatrix Z y D 0 := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1]]
  let y : Fin 2 → ℝ := ![1, -1]
  let Z : Matrix (Fin 1) (Fin 2) ℝ := signedDataMatrix X y
  let D : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  refine ⟨X, y, Z, D, rfl, rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> simp [y], ⟨0, by simp [y]⟩, ⟨1, by simp [y]⟩, ?_, ?_⟩
  · intro hZ
    have h00 := congr_fun (congr_fun hZ 0) 0
    simp [Z, X, y] at h00
  · intro h
    have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0)
    simp [Z, X, y, D, smw2U, smw2E, linsysMatrix, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two, sq] at h00
    norm_num at h00

/-- Repaired diagonal block matrix `\widehat{D} = diag(D², ‖y‖²) = diag(μ² I_d, yᵀ y)` in
Proposition 3. -/
def smw2HatD {d n : ℕ} (μ : ℝ) (y : Fin n → ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
    (Matrix.of fun _ _ ↦ y ⬝ᵥ y)

theorem smw2HatD_def {d n : ℕ} (μ : ℝ) (y : Fin n → ℝ) :
    smw2HatD μ y =
      Matrix.fromBlocks ((μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (Matrix.of fun _ _ ↦ y ⬝ᵥ y) := by rfl

/-- Repaired inverse `\widehat{D}^{-1} = diag(μ⁻² I_d, (yᵀ y)⁻¹)`. -/
def smw2HatDInv {d n : ℕ} (μ : ℝ) (y : Fin n → ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((μ⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
    (Matrix.of fun _ _ ↦ (y ⬝ᵥ y)⁻¹)

theorem smw2HatDInv_def {d n : ℕ} (μ : ℝ) (y : Fin n → ℝ) :
    smw2HatDInv μ y =
      Matrix.fromBlocks ((μ⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (Matrix.of fun _ _ ↦ (y ⬝ᵥ y)⁻¹) := by rfl

/-- Repaired `(n + 1) × (n + 1)` capacitance matrix `H` in Proposition 3 with
`D² = μ² I_d`. -/
def smw2MatrixH {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  let ny := Real.sqrt (y ⬝ᵥ y)
  Matrix.fromBlocks
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z) +
      (ny⁻¹ ^ 2) • Matrix.vecMulVec y y)
    (Matrix.of fun i (_ : Fin 1) ↦ ny⁻¹ * y i)
    (Matrix.of fun (_ : Fin 1) j ↦ ny⁻¹ * y j)
    0

theorem smw2MatrixH_def {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    smw2MatrixH μ Z y =
      let ny := Real.sqrt (y ⬝ᵥ y)
      Matrix.fromBlocks
        ((1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z) +
          (ny⁻¹ ^ 2) • Matrix.vecMulVec y y)
        (Matrix.of fun i (_ : Fin 1) ↦ ny⁻¹ * y i)
        (Matrix.of fun (_ : Fin 1) j ↦ ny⁻¹ * y j)
        0 := by rfl

/-- Inner `n × n` matrix `K = I_n + μ⁻² Zᵀ Z` in the Proposition 3 SMW2 solver
(lines 971, 990, 998). -/
@[expose] def smw2MatrixK {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z)

theorem smw2MatrixK_def {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    smw2MatrixK μ Z = (1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z) :=
  rfl

/-- Repaired block-diagonal matrix `J = diag(I_n + μ⁻² Zᵀ Z, -1)` (line 990). -/
def smw2MatrixJ {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z)) 0 0
    (-1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem smw2MatrixJ_def {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    smw2MatrixJ μ Z =
      Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z)) 0 0
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Augmented vector `\bar{y} = [y / ‖y‖; 1] ∈ ℝ^{n + 1}` (line 990). -/
def smw2YBar {n : ℕ} (y : Fin n → ℝ) : Fin n ⊕ Fin 1 → ℝ :=
  Sum.elim (fun i ↦ y i / Real.sqrt (y ⬝ᵥ y)) (fun _ ↦ 1)

theorem smw2YBar_def {n : ℕ} (y : Fin n → ℝ) :
    smw2YBar y = Sum.elim (fun i ↦ y i / Real.sqrt (y ⬝ᵥ y)) (fun _ ↦ 1) := by rfl

/-- Inverse `J⁻¹ = diag(Kinv, -1)` where `Kinv = (I_n + μ⁻² Zᵀ Z)⁻¹` (line 994). -/
def smw2MatrixJInv {n : ℕ} (Kinv : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks Kinv 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem smw2MatrixJInv_def {n : ℕ} (Kinv : Matrix (Fin n) (Fin n) ℝ) :
    smw2MatrixJInv Kinv = Matrix.fromBlocks Kinv 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Sherman–Morrison rank-one inverse
`H⁻¹ = J⁻¹ - (1 + \bar{y}ᵀ J⁻¹ \bar{y})⁻¹ (J⁻¹ \bar{y}) (J⁻¹ \bar{y})ᵀ` (line 994). -/
def smw2MatrixHInv {n : ℕ} (y : Fin n → ℝ) (Kinv : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  let Jinv := smw2MatrixJInv Kinv
  let yb := smw2YBar y
  Jinv - ((1 + yb ⬝ᵥ (Jinv *ᵥ yb))⁻¹) • Matrix.vecMulVec (Jinv *ᵥ yb) (Jinv *ᵥ yb)

theorem smw2MatrixHInv_def {n : ℕ} (y : Fin n → ℝ) (Kinv : Matrix (Fin n) (Fin n) ℝ) :
    smw2MatrixHInv y Kinv =
      let Jinv := smw2MatrixJInv Kinv
      let yb := smw2YBar y
      Jinv - ((1 + yb ⬝ᵥ (Jinv *ᵥ yb))⁻¹) • Matrix.vecMulVec (Jinv *ᵥ yb) (Jinv *ᵥ yb) := by rfl

/-- Sherman–Morrison–Woodbury inverse `A⁻¹ = \widehat{D}⁻¹ - \widehat{D}⁻¹ U H⁻¹ Uᵀ
\widehat{D}⁻¹`. -/
def smw2MatrixAInv {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (Kinv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  let Dinv : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := smw2HatDInv μ y
  let U : Matrix (Fin d ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := smw2U Z y
  Dinv - Dinv * U * smw2MatrixHInv y Kinv * Uᵀ * Dinv

theorem smw2MatrixAInv_def {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (Kinv : Matrix (Fin n) (Fin n) ℝ) :
    smw2MatrixAInv μ Z y Kinv =
      @smw2HatDInv d n μ y -
        @smw2HatDInv d n μ y * smw2U Z y * smw2MatrixHInv y Kinv * (smw2U Z y)ᵀ *
          @smw2HatDInv d n μ y := by rfl

/-- Repaired SMW2 decomposition of `A`: for `D = μ I_d`,
`linsysMatrix Z y D 0 = smw2HatD μ y + smw2U Z y * smw2E n * (smw2U Z y)ᵀ`. -/
theorem linsysMatrix_eq_smw2_decomp {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) :
    linsysMatrix Z y (μ • 1) 0 =
      smw2HatD μ y + smw2U Z y * smw2E n * (smw2U Z y)ᵀ := by
  have hsq : Real.sqrt (y ⬝ᵥ y) * Real.sqrt (y ⬝ᵥ y) = y ⬝ᵥ y :=
    Real.mul_self_sqrt (dotProduct_self_nonneg y)
  dsimp only [linsysMatrix, smw2HatD, smw2U, smw2E]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sq, mul_zero, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp [add_comm]
  · ext i j
    fin_cases j
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · ext i j
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, add_zero, mul_zero, Fin.sum_univ_one,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    have hrow_sum : ∑ k : Fin n, y k * y k = y ⬝ᵥ y := rfl
    rw [hrow_sum]
    linarith [hsq]

/-- Rank-one decomposition `H = J + \bar{y} \bar{y}ᵀ` (line 989). -/
theorem smw2_H_eq_rankOne {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    smw2MatrixH μ Z y = smw2MatrixJ μ Z + Matrix.vecMulVec (smw2YBar y) (smw2YBar y) := by
  dsimp only [smw2MatrixH, smw2MatrixJ, smw2YBar]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.fromBlocks, Matrix.vecMulVec, div_eq_mul_inv]
    ring
  · fin_cases j
    simp [Matrix.fromBlocks, Matrix.vecMulVec, div_eq_mul_inv, mul_comm]
  · fin_cases i
    simp [Matrix.fromBlocks, Matrix.vecMulVec, div_eq_mul_inv, mul_comm]
  · fin_cases i; fin_cases j
    simp [Matrix.fromBlocks, Matrix.vecMulVec]

private lemma vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (u v w z : ι → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mul_vecMulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mul_of_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M)
    (u v : ι → ℝ) :
    Matrix.vecMulVec u v * M = Matrix.vecMulVec u (M *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hMkj : M k j = M j k := by
    have := congr_fun (congr_fun hM j) k
    simpa [Matrix.transpose_apply] using this
  rw [hMkj]
  ring

/-- The `n × n` matrix `K = I_n + μ⁻² Zᵀ Z` is symmetric positive definite for every `μ ≠ 0`
and `Z` (line 998). -/
theorem smw2MatrixK_posDef {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ) :
    (smw2MatrixK μ Z).PosDef := by
  have hZtZ : (Zᵀ * Z).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Z
  have hμ2 : 0 < μ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hμ)
  rw [smw2MatrixK_def]
  exact Matrix.PosDef.one.add_posSemidef (hZtZ.smul hμ2.le)

/-- Invertibility of `smw2MatrixK μ Z` for `μ ≠ 0`. -/
theorem smw2MatrixK_isUnit {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ) :
    IsUnit (smw2MatrixK μ Z) :=
  (smw2MatrixK_posDef hμ Z).isUnit

/-- Right inverse identity `K * K⁻¹ = 1` for `K = I_n + μ⁻² Zᵀ Z` (`μ ≠ 0`). -/
theorem smw2MatrixK_mul_inv {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ) :
    smw2MatrixK μ Z * (smw2MatrixK μ Z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (smw2MatrixK_isUnit hμ Z))

/-- Positive definiteness of `(smw2MatrixK μ Z)⁻¹` for `μ ≠ 0`. -/
theorem smw2MatrixK_inv_posDef {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ) :
    (smw2MatrixK μ Z)⁻¹.PosDef :=
  (smw2MatrixK_posDef hμ Z).inv

/-- Reduction of the Sherman–Morrison denominator `1 + \bar{y}ᵀ J⁻¹ \bar{y}` to the quadratic
form `uᵀ Kinv u` for `u = ‖y‖⁻¹ y` (line 994). -/
theorem smw2_denom_eq_quad {n : ℕ} (y : Fin n → ℝ) (Kinv : Matrix (Fin n) (Fin n) ℝ) :
    let u := (Real.sqrt (y ⬝ᵥ y))⁻¹ • y
    1 + smw2YBar y ⬝ᵥ (smw2MatrixJInv Kinv *ᵥ smw2YBar y) = u ⬝ᵥ (Kinv *ᵥ u) := by
  intro u
  have hyb : smw2YBar y = Sum.elim u (fun _ ↦ 1) := by
    ext i
    rcases i with i | i
    · simp [smw2YBar, u, div_eq_inv_mul]
    · fin_cases i; rfl
  have hJinv : smw2MatrixJInv Kinv *ᵥ Sum.elim u (fun _ ↦ 1) =
      Sum.elim (Kinv *ᵥ u) (fun _ ↦ -1) := by
    dsimp only [smw2MatrixJInv]
    rw [Matrix.fromBlocks_mulVec]
    simp [Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl
  rw [hyb, hJinv, sum_elim_dotProduct]
  simp [dotProduct]

/-- Strict positivity of the Sherman–Morrison denominator `1 + \bar{y}ᵀ J⁻¹ \bar{y} > 0`
whenever `μ ≠ 0` and `y ≠ 0` (line 994). -/
theorem smw2_denom_pos {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ)
    {y : Fin n → ℝ} (hy : y ≠ 0) :
    0 < 1 + smw2YBar y ⬝ᵥ (smw2MatrixJInv (smw2MatrixK μ Z)⁻¹ *ᵥ smw2YBar y) := by
  let u : Fin n → ℝ := (Real.sqrt (y ⬝ᵥ y))⁻¹ • y
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy
  have hsqrt_pos : 0 < Real.sqrt (y ⬝ᵥ y) := Real.sqrt_pos.mpr hy_pos
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hsqrt_pos.ne') hy
  rw [smw2_denom_eq_quad y (smw2MatrixK μ Z)⁻¹]
  simpa only [star_trivial] using (smw2MatrixK_inv_posDef hμ Z).dotProduct_mulVec_pos hu_ne

private lemma smw2MatrixJ_mul_inv {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    {Kinv : Matrix (Fin n) (Fin n) ℝ} (hK : smw2MatrixK μ Z * Kinv = 1) :
    smw2MatrixJ μ Z * smw2MatrixJInv Kinv = 1 := by
  dsimp only [smw2MatrixJ, smw2MatrixJInv]
  rw [Matrix.fromBlocks_multiply]
  have hK' : ((1 : Matrix (Fin n) (Fin n) ℝ) + (μ⁻¹ ^ 2) • (Zᵀ * Z)) * Kinv = 1 := by
    simpa only [smw2MatrixK_def] using hK
  simp only [hK', Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_mul, one_mul, neg_neg]
  exact Matrix.fromBlocks_one

private lemma smw2MatrixJInv_transpose {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    {Kinv : Matrix (Fin n) (Fin n) ℝ} (hK : smw2MatrixK μ Z * Kinv = 1) :
    (smw2MatrixJInv Kinv)ᵀ = smw2MatrixJInv Kinv := by
  let K : Matrix (Fin n) (Fin n) ℝ := smw2MatrixK μ Z
  have hKT : Kᵀ = K := by
    simp [K, smw2MatrixK_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]
  have hKinvT_mul : Kinvᵀ * K = 1 := by
    have h1 := congr_arg Matrix.transpose hK
    rw [Matrix.transpose_mul, Matrix.transpose_one, hKT] at h1
    exact h1
  have hKinvT : Kinvᵀ = Kinv := by
    calc Kinvᵀ = Kinvᵀ * 1 := (Matrix.mul_one _).symm
      _ = Kinvᵀ * (K * Kinv) := by rw [hK]
      _ = (Kinvᵀ * K) * Kinv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Kinv := by rw [hKinvT_mul]
      _ = Kinv := Matrix.one_mul _
  dsimp only [smw2MatrixJInv]
  rw [Matrix.fromBlocks_transpose, hKinvT]
  simp

private lemma smw2_H_mul_inv_of_inv {d n : ℕ} (μ : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin n → ℝ) {Kinv : Matrix (Fin n) (Fin n) ℝ}
    (hK : smw2MatrixK μ Z * Kinv = 1)
    (hdenom : 1 + smw2YBar y ⬝ᵥ (smw2MatrixJInv Kinv *ᵥ smw2YBar y) ≠ 0) :
    smw2MatrixH μ Z y * smw2MatrixHInv y Kinv = 1 ∧
      smw2MatrixHInv y Kinv * smw2MatrixH μ Z y = 1 := by
  have hprod : smw2MatrixH μ Z y * smw2MatrixHInv y Kinv = 1 := by
    let J := smw2MatrixJ μ Z
    let Jinv := smw2MatrixJInv Kinv
    let yb := smw2YBar y
    let c := 1 + yb ⬝ᵥ (Jinv *ᵥ yb)
    have hJJ : J * Jinv = 1 := smw2MatrixJ_mul_inv μ Z hK
    have hJinvT : Jinvᵀ = Jinv := smw2MatrixJInv_transpose μ Z hK
    have hJ_yb : J *ᵥ (Jinv *ᵥ yb) = yb := by
      rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
    rw [smw2_H_eq_rankOne]
    dsimp only [smw2MatrixHInv]
    change (J + Matrix.vecMulVec yb yb) *
      (Jinv - c⁻¹ • Matrix.vecMulVec (Jinv *ᵥ yb) (Jinv *ᵥ yb)) = 1
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      hJJ, mul_vecMulVec, hJ_yb, vecMulVec_mul_of_symm hJinvT, vecMulVec_mul_vecMulVec]
    have hcomb :
        (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) + Matrix.vecMulVec yb (Jinv *ᵥ yb) -
          (c⁻¹ • Matrix.vecMulVec yb (Jinv *ᵥ yb) +
            c⁻¹ • ((yb ⬝ᵥ (Jinv *ᵥ yb)) • Matrix.vecMulVec yb (Jinv *ᵥ yb))) =
        (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) +
          (1 - c⁻¹ * (1 + yb ⬝ᵥ (Jinv *ᵥ yb))) • Matrix.vecMulVec yb (Jinv *ᵥ yb) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb]
    have hcoeff : 1 - c⁻¹ * (1 + yb ⬝ᵥ (Jinv *ᵥ yb)) = 0 := by
      change 1 - c⁻¹ * c = 0
      rw [inv_mul_cancel₀ hdenom, sub_self]
    rw [hcoeff, zero_smul, add_zero]
  exact ⟨hprod, mul_eq_one_comm.mp hprod⟩

/-- Two-sided Sherman–Morrison inverse identity for `H` (`H * H⁻¹ = I` and `H⁻¹ * H = I`,
line 994) when `μ ≠ 0` and `y ≠ 0`, with `Kinv = (I_n + μ⁻² Zᵀ Z)⁻¹`. -/
theorem smw2_H_mul_inv {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ)
    {y : Fin n → ℝ} (hy : y ≠ 0) :
    smw2MatrixH μ Z y * smw2MatrixHInv y (smw2MatrixK μ Z)⁻¹ = 1 ∧
      smw2MatrixHInv y (smw2MatrixK μ Z)⁻¹ * smw2MatrixH μ Z y = 1 :=
  smw2_H_mul_inv_of_inv μ Z y (smw2MatrixK_mul_inv hμ Z) (smw2_denom_pos hμ Z hy).ne'

private lemma smw2HatD_mul_inv (d : ℕ) {n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) {y : Fin n → ℝ} (hy : y ≠ 0) :
    @smw2HatD d n μ y * @smw2HatDInv d n μ y = 1 := by
  have hy_ne : y ⬝ᵥ y ≠ 0 := (dotProduct_self_pos_of_ne_zero hy).ne'
  dsimp only [smw2HatD, smw2HatDInv]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have htl : ((μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      ((μ⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hsc : μ ^ 2 * μ⁻¹ ^ 2 = 1 := by field_simp [hμ]
    rw [hsc, one_smul]
  have hbr : (Matrix.of fun _ _ : Fin 1 ↦ y ⬝ᵥ y) *
      (Matrix.of fun _ _ : Fin 1 ↦ (y ⬝ᵥ y)⁻¹) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hy_ne]
  rw [htl, hbr]
  exact Matrix.fromBlocks_one

private lemma smw2E_mul_self (n : ℕ) : smw2E n * smw2E n = 1 := by
  dsimp only [smw2E]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_mul,
    neg_neg]
  exact Matrix.fromBlocks_one

private lemma smw2MatrixH_eq_woodbury {d n : ℕ} (μ : ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) {y : Fin n → ℝ} (hy : y ≠ 0) :
    smw2MatrixH μ Z y = smw2E n + (smw2U Z y)ᵀ * smw2HatDInv μ y * smw2U Z y := by
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy
  have hsq : Real.sqrt (y ⬝ᵥ y) * Real.sqrt (y ⬝ᵥ y) = y ⬝ᵥ y :=
    Real.mul_self_sqrt hy_pos.le
  have hsqrt_ne : Real.sqrt (y ⬝ᵥ y) ≠ 0 := Real.sqrt_ne_zero'.mpr hy_pos
  have hinv_sqrt : (Real.sqrt (y ⬝ᵥ y))⁻¹ ^ 2 = (y ⬝ᵥ y)⁻¹ := by rw [sq, ← mul_inv, hsq]
  have hsqrt_inv_yy : Real.sqrt (y ⬝ᵥ y) * (y ⬝ᵥ y)⁻¹ = (Real.sqrt (y ⬝ᵥ y))⁻¹ := by
    nth_rw 2 [← hsq]; field_simp [hsqrt_ne]
  dsimp only [smw2MatrixH, smw2E, smw2U, smw2HatDInv]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_zero, add_zero, zero_add, Fin.sum_univ_one, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, hinv_sqrt,
      Finset.mul_sum]
    have hsum : ∑ k : Fin d, μ⁻¹ ^ 2 * (Z k i * Z k j) = ∑ k : Fin d, Z k i * μ⁻¹ ^ 2 * Z k j :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  · ext i j; fin_cases j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, mul_zero, add_zero, zero_add,
      Fin.sum_univ_one, Finset.sum_const_zero]
    rw [← hsqrt_inv_yy]; ring
  · ext i j; fin_cases i
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, zero_mul, mul_zero, add_zero,
      zero_add, Fin.sum_univ_one, Finset.sum_const_zero, ← hsqrt_inv_yy]
  · ext i j; fin_cases i; fin_cases j
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, zero_mul, mul_zero, add_zero,
      zero_add, Fin.sum_univ_one, ↓reduceIte, Finset.sum_const_zero]
    have h1 : Real.sqrt (y ⬝ᵥ y) * (y ⬝ᵥ y)⁻¹ * Real.sqrt (y ⬝ᵥ y) = 1 := by
      rw [mul_right_comm, hsq, mul_inv_cancel₀ hy_pos.ne']
    linarith [h1]

private lemma smw2_mul_inv_eq_one_of_inv {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    (Z : Matrix (Fin d) (Fin n) ℝ) {y : Fin n → ℝ} (hy : y ≠ 0)
    {Kinv : Matrix (Fin n) (Fin n) ℝ} (hK : smw2MatrixK μ Z * Kinv = 1)
    (hdenom : 1 + smw2YBar y ⬝ᵥ (smw2MatrixJInv Kinv *ᵥ smw2YBar y) ≠ 0) :
    linsysMatrix Z y (μ • 1) 0 * smw2MatrixAInv μ Z y Kinv = 1 ∧
      smw2MatrixAInv μ Z y Kinv * linsysMatrix Z y (μ • 1) 0 = 1 := by
  have hprod : linsysMatrix Z y (μ • 1) 0 * smw2MatrixAInv μ Z y Kinv = 1 := by
    let Dhat : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := smw2HatD μ y
    let Dinv : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := smw2HatDInv μ y
    let U : Matrix (Fin d ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := smw2U Z y
    let E : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := smw2E n
    let H : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := smw2MatrixH μ Z y
    let Hinv : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := smw2MatrixHInv y Kinv
    have hD : Dhat * Dinv = 1 := smw2HatD_mul_inv d hμ hy
    have hEE : E * E = 1 := smw2E_mul_self n
    have hH : H = E + Uᵀ * Dinv * U := smw2MatrixH_eq_woodbury μ Z hy
    have hHH : H * Hinv = 1 := (smw2_H_mul_inv_of_inv μ Z y hK hdenom).1
    rw [linsysMatrix_eq_smw2_decomp]
    dsimp only [smw2MatrixAInv]
    change (Dhat + U * E * Uᵀ) * (Dinv - Dinv * U * Hinv * Uᵀ * Dinv) = 1
    have h1 : (Dhat + U * E * Uᵀ) * Dinv = 1 + U * E * Uᵀ * Dinv := by
      rw [Matrix.add_mul, hD]
    have h2 : (Dhat + U * E * Uᵀ) * (Dinv * U * Hinv * Uᵀ * Dinv) =
        U * E * (H * Hinv) * Uᵀ * Dinv := by
      calc (Dhat + U * E * Uᵀ) * (Dinv * U * Hinv * Uᵀ * Dinv)
          = ((Dhat * Dinv) * U + U * E * (Uᵀ * Dinv * U)) * Hinv * Uᵀ * Dinv := by
              simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = (U + U * E * (Uᵀ * Dinv * U)) * Hinv * Uᵀ * Dinv := by
              rw [hD, Matrix.one_mul]
        _ = (U * (E * E) + U * E * (Uᵀ * Dinv * U)) * Hinv * Uᵀ * Dinv := by
              rw [hEE, Matrix.mul_one]
        _ = U * E * (E + Uᵀ * Dinv * U) * Hinv * Uᵀ * Dinv := by
              simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = U * E * (H * Hinv) * Uᵀ * Dinv := by
              rw [← hH]
              simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, h1, h2, hHH, Matrix.mul_one, add_sub_cancel_right]
  exact ⟨hprod, mul_eq_one_comm.mp hprod⟩

/-- Two-sided Sherman–Morrison–Woodbury inverse identity for `A` (`A * A⁻¹ = I` and `A⁻¹ * A =
I`, line 965) when `μ ≠ 0` and `y ≠ 0`, with `Kinv = (I_n + μ⁻² Zᵀ Z)⁻¹`. -/
theorem smw2_mul_inv_eq_one {d n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ)
    {y : Fin n → ℝ} (hy : y ≠ 0) :
    linsysMatrix Z y (μ • 1) 0 * smw2MatrixAInv μ Z y (smw2MatrixK μ Z)⁻¹ = 1 ∧
      smw2MatrixAInv μ Z y (smw2MatrixK μ Z)⁻¹ * linsysMatrix Z y (μ • 1) 0 = 1 :=
  smw2_mul_inv_eq_one_of_inv hμ Z hy (smw2MatrixK_mul_inv hμ Z) (smw2_denom_pos hμ Z hy).ne'

/-- Maximum-eigenvalue proximal choice `T = L I_d - Z Zᵀ` (line 1045). -/
def maxEigProxT {d n : ℕ} (L : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  L • 1 - Z * Zᵀ

theorem maxEigProxT_def {d n : ℕ} (L : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    maxEigProxT L Z = L • 1 - Z * Zᵀ := by rfl

/-- `maxEigProxT L Z` is symmetric positive semidefinite whenever `‖Zᵀ w‖² ≤ L ‖w‖²` for all
`w ∈ ℝ^d` (line 1045). -/
theorem maxEigProxT_posSemidef {d n : ℕ} {L : ℝ} {Z : Matrix (Fin d) (Fin n) ℝ}
    (hL : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ L * ‖w‖ ^ 2) :
    (maxEigProxT L Z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [maxEigProxT, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  · let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hw_sq : ‖w‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [w, dotProduct, sq]
    have hZw_sq : ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        x ⬝ᵥ ((Z * Zᵀ) *ᵥ x) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← Matrix.mulVec_mulVec]
      have htr : x ⬝ᵥ (Z *ᵥ (Zᵀ *ᵥ x)) = (Zᵀ *ᵥ x) ⬝ᵥ (Zᵀ *ᵥ x) := by
        simpa only [Matrix.transpose_transpose] using dotProduct_mulVec_transpose Z x (Zᵀ *ᵥ x)
      rw [htr]
      simp [w, dotProduct, sq]
    have hquad : star x ⬝ᵥ (maxEigProxT L Z *ᵥ x) = L * (x ⬝ᵥ x) - x ⬝ᵥ ((Z * Zᵀ) *ᵥ x) := by
      simp [maxEigProxT, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    have hbound := hL w
    rw [hw_sq, hZw_sq] at hbound
    linarith

/-- Repaired Schur complement reduction (Eq. (16), lines 1051–1056) for `D = μ I_d`
and `T = L I_d - Z Zᵀ`: solving `(Z Zᵀ + D² + T) w + (Z y) β = h₁` and `(Z y)ᵀ w + (yᵀ y) β = h₂`
is equivalent to the scalar Schur complement equation with `(L + μ²)⁻¹` and back-substitution. -/
theorem schurComplementSolve_iff {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    {L μ : ℝ} (hLμ : L + μ ^ 2 ≠ 0) (w : Fin d → ℝ) (β : ℝ)
    (h₁ : Fin d → ℝ) (h₂ : ℝ) :
    linsysMatrix Z y (μ • 1) (maxEigProxT L Z) *ᵥ Sum.elim w (fun _ ↦ β) =
      Sum.elim h₁ (fun _ ↦ h₂) ↔
    (y ⬝ᵥ y - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ (Z *ᵥ y))) * β =
        h₂ - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ h₁) ∧
      w = (L + μ ^ 2)⁻¹ • (h₁ - β • (Z *ᵥ y)) := by
  have htop : (Z * Zᵀ + (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 + maxEigProxT L Z) =
      (L + μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp only [maxEigProxT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, sq, Matrix.mul_smul, Matrix.mul_one]
    ring
  have hblock :
      linsysMatrix Z y (μ • 1) (maxEigProxT L Z) *ᵥ Sum.elim w (fun _ ↦ β) =
        Sum.elim h₁ (fun _ ↦ h₂) ↔
      (L + μ ^ 2) • w + β • (Z *ᵥ y) = h₁ ∧ (Z *ᵥ y) ⬝ᵥ w + (y ⬝ᵥ y) * β = h₂ := by
    dsimp only [linsysMatrix]
    rw [Matrix.fromBlocks_mulVec, htop, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · ext i
        have hi := congr_fun h (Sum.inl i)
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
      · have h0 := congr_fun h (Sum.inr 0)
        simpa [Matrix.mulVec, dotProduct] using h0
    · rintro ⟨heq1, heq2⟩
      ext i
      rcases i with i | i
      · have hi := congr_fun heq1 i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
      · fin_cases i
        simpa [Matrix.mulVec, dotProduct] using heq2
  rw [hblock]
  have hw_iff : (L + μ ^ 2) • w + β • (Z *ᵥ y) = h₁ ↔
      w = (L + μ ^ 2)⁻¹ • (h₁ - β • (Z *ᵥ y)) := by
    constructor
    · intro hw
      have h1 : (L + μ ^ 2) • w = h₁ - β • (Z *ᵥ y) := eq_sub_of_add_eq hw
      calc w = (L + μ ^ 2)⁻¹ • ((L + μ ^ 2) • w) := by
              rw [smul_smul, inv_mul_cancel₀ hLμ, one_smul]
        _ = (L + μ ^ 2)⁻¹ • (h₁ - β • (Z *ᵥ y)) := by rw [h1]
    · intro hw
      rw [hw, smul_smul, mul_inv_cancel₀ hLμ, one_smul, sub_add_cancel]
  constructor
  · rintro ⟨hw, hβ⟩
    have hw' := hw_iff.mp hw
    refine ⟨?_, hw'⟩
    rw [hw', dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hβ
    linear_combination hβ
  · rintro ⟨hβ, hw'⟩
    refine ⟨hw_iff.mpr hw', ?_⟩
    rw [hw', dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination hβ

/-- Positivity of `L + μ²` and the scalar Schur complement
`yᵀ y - (L + μ²)⁻¹ (Z y)ᵀ (Z y)` for Eq. (16) when `0 ≤ L` bounds `‖Zᵀ‖²`,
`μ ≠ 0`, and `y ≠ 0`. -/
theorem schurComplementScalar_pos {d n : ℕ} {L μ : ℝ} (hL0 : 0 ≤ L)
    {Z : Matrix (Fin d) (Fin n) ℝ}
    (hL : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ L * ‖w‖ ^ 2)
    (hμ : μ ≠ 0) {y : Fin n → ℝ} (hy : y ≠ 0) :
    0 < L + μ ^ 2 ∧ 0 < y ⬝ᵥ y - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ (Z *ᵥ y)) := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have hLμ : 0 < L + μ ^ 2 := by linarith
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ y)
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  let ztv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Zᵀ *ᵥ v.ofLp)
  have hv_sq : ‖v‖ ^ 2 = (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [v, dotProduct, sq]
  have hyE_sq : ‖yE‖ ^ 2 = y ⬝ᵥ y := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [yE, dotProduct, sq]
  have hinner : ⟪ztv, yE⟫ = ‖v‖ ^ 2 := by
    rw [hv_sq, PiLp.inner_apply]
    have htr : (Zᵀ *ᵥ (Z *ᵥ y)) ⬝ᵥ y = (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) :=
      (dotProduct_mulVec_transpose Z (Z *ᵥ y) y).symm
    simpa [ztv, yE, v, dotProduct, mul_comm] using htr
  have hcs : (‖v‖ ^ 2) ^ 2 ≤ ‖ztv‖ ^ 2 * ‖yE‖ ^ 2 := by
    have hle : ‖v‖ ^ 2 ≤ ‖ztv‖ * ‖yE‖ := by
      rw [← hinner]
      exact real_inner_le_norm ztv yE
    calc (‖v‖ ^ 2) ^ 2 ≤ (‖ztv‖ * ‖yE‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]
      _ = ‖ztv‖ ^ 2 * ‖yE‖ ^ 2 := by ring
  have hZty_le : (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) ≤ L * (y ⬝ᵥ y) := by
    by_cases hv0 : ‖v‖ ^ 2 = 0
    · rw [← hv_sq, hv0]
      exact mul_nonneg hL0 hy_pos.le
    · have hv_pos : 0 < ‖v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg ‖v‖) (Ne.symm hv0)
      have hLv := hL v
      have hmul : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * (L * ‖yE‖ ^ 2) := by
        calc ‖v‖ ^ 2 * ‖v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by ring
          _ ≤ ‖ztv‖ ^ 2 * ‖yE‖ ^ 2 := hcs
          _ ≤ (L * ‖v‖ ^ 2) * ‖yE‖ ^ 2 := mul_le_mul_of_nonneg_right hLv (sq_nonneg _)
          _ = ‖v‖ ^ 2 * (L * ‖yE‖ ^ 2) := by ring
      have hle := le_of_mul_le_mul_left hmul hv_pos
      rwa [← hv_sq, ← hyE_sq]
  have hfrac : (L + μ ^ 2)⁻¹ * L < 1 := by
    rw [inv_mul_eq_div, div_lt_one hLμ]
    linarith
  have hbound : (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ (Z *ᵥ y)) < y ⬝ᵥ y := by
    calc (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ (Z *ᵥ y))
        ≤ (L + μ ^ 2)⁻¹ * (L * (y ⬝ᵥ y)) :=
            mul_le_mul_of_nonneg_left hZty_le (inv_nonneg.mpr hLμ.le)
      _ = ((L + μ ^ 2)⁻¹ * L) * (y ⬝ᵥ y) := by ring
      _ < 1 * (y ⬝ᵥ y) := mul_lt_mul_of_pos_right hfrac hy_pos
      _ = y ⬝ᵥ y := one_mul _
  exact ⟨hLμ, sub_pos.mpr hbound⟩

/-- Explicit closed-form solution for Eq. (16) when `0 ≤ L` bounds `‖Zᵀ‖²`,
`μ ≠ 0`, and `y ≠ 0` (lines 1051–1056). -/
theorem schurComplementSolve_eq {d n : ℕ} {L μ : ℝ} (hL0 : 0 ≤ L)
    {Z : Matrix (Fin d) (Fin n) ℝ}
    (hL : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ L * ‖w‖ ^ 2)
    (hμ : μ ≠ 0) {y : Fin n → ℝ} (hy : y ≠ 0)
    {w : Fin d → ℝ} {β : ℝ} {h₁ : Fin d → ℝ} {h₂ : ℝ}
    (hsol : linsysMatrix Z y (μ • 1) (maxEigProxT L Z) *ᵥ Sum.elim w (fun _ ↦ β) =
      Sum.elim h₁ (fun _ ↦ h₂)) :
    β = (h₂ - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ h₁)) /
        (y ⬝ᵥ y - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ (Z *ᵥ y))) ∧
      w = (L + μ ^ 2)⁻¹ • (h₁ - β • (Z *ᵥ y)) := by
  obtain ⟨hLμ, hs⟩ := schurComplementScalar_pos hL0 hL hμ hy
  obtain ⟨hβ, hw⟩ := (schurComplementSolve_iff Z y hLμ.ne' w β h₁ h₂).mp hsol
  refine ⟨?_, hw⟩
  exact eq_div_of_mul_eq hs.ne' (by linarith)

/-- Existence and uniqueness of the solution to the Eq. (16) proximal linear system
for `D = μ I_d` and `T = L I_d - Z Zᵀ` when `0 ≤ L` bounds `‖Zᵀ‖²`, `μ ≠ 0`, and `y ≠ 0`
(lines 1051–1056). -/
theorem existsUnique_schurComplementSolve {d n : ℕ} {L μ : ℝ} (hL0 : 0 ≤ L)
    {Z : Matrix (Fin d) (Fin n) ℝ}
    (hL : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ L * ‖w‖ ^ 2)
    (hμ : μ ≠ 0) {y : Fin n → ℝ} (hy : y ≠ 0) (h₁ : Fin d → ℝ) (h₂ : ℝ) :
    ∃! p : (Fin d → ℝ) × ℝ,
      linsysMatrix Z y (μ • 1) (maxEigProxT L Z) *ᵥ Sum.elim p.1 (fun _ ↦ p.2) =
        Sum.elim h₁ (fun _ ↦ h₂) := by
  obtain ⟨hLμ, hs⟩ := schurComplementScalar_pos hL0 hL hμ hy
  let β₀ : ℝ :=
    (h₂ - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ h₁)) /
      (y ⬝ᵥ y - (L + μ ^ 2)⁻¹ * ((Z *ᵥ y) ⬝ᵥ (Z *ᵥ y)))
  let w₀ : Fin d → ℝ := (L + μ ^ 2)⁻¹ • (h₁ - β₀ • (Z *ᵥ y))
  refine ⟨(w₀, β₀), ?_, ?_⟩
  · refine (schurComplementSolve_iff Z y hLμ.ne' w₀ β₀ h₁ h₂).mpr ⟨?_, rfl⟩
    dsimp only [β₀]
    rw [mul_div_cancel₀ _ hs.ne']
  · rintro ⟨w, β⟩ hsol
    obtain ⟨hβ, hw⟩ := schurComplementSolve_eq hL0 hL hμ hy hsol
    have hβ_eq : β = β₀ := hβ
    subst hβ_eq
    exact Prod.ext hw rfl

/-- **Counterexample to the literal Eq. (16) formula (lines 1050–1058)**: on genuine two-class
data (`d = 1, n = 2`, `Z ≠ 0`) with `D = 2 I₁` (`μ = 2`) and `L = 2`, the literal formula
using `(L I + D)⁻¹` instead of `(L I + D²)⁻¹` fails to solve Eq. (8). -/
theorem schurComplement_literal_counterexample :
    ∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (y : Fin 2 → ℝ) (Z : Matrix (Fin 1) (Fin 2) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ) (h₁ : Fin 1 → ℝ) (h₂ : ℝ)
      (invLit : Matrix (Fin 1) (Fin 1) ℝ) (βLit : ℝ) (wLit : Fin 1 → ℝ),
      X = Matrix.of ![![(1 : ℝ), -1]] ∧
      y = ![1, -1] ∧
      Z = signedDataMatrix X y ∧
      D = (2 : ℝ) • 1 ∧
      h₁ = ![1] ∧
      h₂ = 0 ∧
      invLit = ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + D)⁻¹ ∧
      βLit = (h₂ - (Z *ᵥ y) ⬝ᵥ (invLit *ᵥ h₁)) /
        (y ⬝ᵥ y - (Z *ᵥ y) ⬝ᵥ (invLit *ᵥ (Z *ᵥ y))) ∧
      wLit = invLit *ᵥ (h₁ - βLit • (Z *ᵥ y)) ∧
      IsBinaryLabels y ∧ (∃ i, y i = 1) ∧ (∃ j, y j = -1) ∧ Z ≠ 0 ∧
      (∀ w : EuclideanSpace ℝ (Fin 1),
        ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 * ‖w‖ ^ 2) ∧
      (y ⬝ᵥ y - (Z *ᵥ y) ⬝ᵥ (invLit *ᵥ (Z *ᵥ y))) * βLit = h₂ - (Z *ᵥ y) ⬝ᵥ (invLit *ᵥ h₁) ∧
      linsysMatrix Z y D (maxEigProxT 2 Z) *ᵥ Sum.elim wLit (fun _ ↦ βLit) ≠
        Sum.elim h₁ (fun _ ↦ h₂) := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1]]
  let y : Fin 2 → ℝ := ![1, -1]
  let Z : Matrix (Fin 1) (Fin 2) ℝ := signedDataMatrix X y
  let D : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let h₁ : Fin 1 → ℝ := ![1]
  let h₂ : ℝ := 0
  let invLit : Matrix (Fin 1) (Fin 1) ℝ := ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + D)⁻¹
  let βLit : ℝ :=
    (h₂ - (Z *ᵥ y) ⬝ᵥ (invLit *ᵥ h₁)) / (y ⬝ᵥ y - (Z *ᵥ y) ⬝ᵥ (invLit *ᵥ (Z *ᵥ y)))
  let wLit : Fin 1 → ℝ := invLit *ᵥ (h₁ - βLit • (Z *ᵥ y))
  have hinvLit : invLit = ((4 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    norm_num
  have hZy : Z *ᵥ y = 0 := by
    ext i; fin_cases i
    simp [Z, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hβLit : βLit = 0 := by simp [βLit, hZy, h₂]
  have hwLit : wLit = ![(4 : ℝ)⁻¹] := by
    ext i; fin_cases i
    simp [wLit, hinvLit, hβLit, h₁, Matrix.mulVec, dotProduct]
  refine ⟨X, y, Z, D, h₁, h₂, invLit, βLit, wLit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> simp [y], ⟨0, by simp [y]⟩, ⟨1, by simp [y]⟩, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have h00 := congr_fun (congr_fun hZ 0) 0
    simp [Z, X, y] at h00
  · intro w
    have h1 : ‖(WithLp.toLp 2 (Zᵀ *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        2 * (w.ofLp 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [Z, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have h2 : ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [sq]
    rw [h1, h2]
  · simp [hβLit, hZy, h₂]
  · intro hsol
    have h0 := congr_fun hsol (Sum.inl 0)
    simp [linsysMatrix, maxEigProxT, Z, X, y, D, hwLit, hβLit, h₁, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, sq] at h0
    norm_num at h0

/-- Partial spectral proximal operator
`T = λ_ℓ I_d + ∑_{i < ℓ - 1} (λ_i - λ_ℓ) v_i v_iᵀ - Z Zᵀ` (Eq. (17), line 1067). -/
def spectralProxT {d n k : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (lam : Fin k → ℝ) (lamTail : ℝ)
    (v : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lamTail • 1 + (∑ i : Fin k, (lam i - lamTail) • Matrix.vecMulVec (v i) (v i)) - Z * Zᵀ

theorem spectralProxT_def {d n k : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (lam : Fin k → ℝ)
    (lamTail : ℝ) (v : Fin k → Fin d → ℝ) :
    spectralProxT Z lam lamTail v =
      lamTail • 1 + (∑ i : Fin k, (lam i - lamTail) • Matrix.vecMulVec (v i) (v i)) - Z * Zᵀ := by
  rfl

/-- Repaired spectral proximal inverse
`(Z Zᵀ + D² + T)⁻¹ = (μ² + λ_ℓ)⁻¹ I_d + ∑_{i < ℓ - 1} ((μ² + λ_i)⁻¹ - (μ² + λ_ℓ)⁻¹) v_i v_iᵀ`
for `D = μ I_d` (line 1082). -/
def spectralProxTInv {d k : ℕ} (μ : ℝ) (lam : Fin k → ℝ) (lamTail : ℝ)
    (v : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (μ ^ 2 + lamTail)⁻¹ • 1 +
    ∑ i : Fin k, ((μ ^ 2 + lam i)⁻¹ - (μ ^ 2 + lamTail)⁻¹) • Matrix.vecMulVec (v i) (v i)

theorem spectralProxTInv_def {d k : ℕ} (μ : ℝ) (lam : Fin k → ℝ) (lamTail : ℝ)
    (v : Fin k → Fin d → ℝ) :
    spectralProxTInv μ lam lamTail v =
      (μ ^ 2 + lamTail)⁻¹ • 1 +
        ∑ i : Fin k, ((μ ^ 2 + lam i)⁻¹ - (μ ^ 2 + lamTail)⁻¹) •
          Matrix.vecMulVec (v i) (v i) := by
  rfl

private lemma sum_smul_dotProduct_orthonormal {d k : ℕ} {v : Fin k → Fin d → ℝ}
    (hv_norm : ∀ i : Fin k, v i ⬝ᵥ v i = 1)
    (hv_ortho : ∀ i j : Fin k, i ≠ j → v i ⬝ᵥ v j = 0) (a b : Fin k → ℝ) :
    (∑ i : Fin k, a i • v i) ⬝ᵥ (∑ j : Fin k, b j • v j) = ∑ i : Fin k, a i * b i := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hv_norm i, mul_one]
  · intro j _ hji; rw [hv_ortho i j hji.symm, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Positive semidefiniteness of `spectralProxT` when `(lam i, v i)` are orthonormal eigenpairs of
`Z Zᵀ` and `lamTail` bounds the Rayleigh quotient of `Z Zᵀ` on `span(v)⊥` (line 1070). -/
theorem spectralProxT_posSemidef {d n k : ℕ} {Z : Matrix (Fin d) (Fin n) ℝ}
    {lam : Fin k → ℝ} {lamTail : ℝ} {v : Fin k → Fin d → ℝ}
    (hv_norm : ∀ i : Fin k, v i ⬝ᵥ v i = 1)
    (hv_ortho : ∀ i j : Fin k, i ≠ j → v i ⬝ᵥ v j = 0)
    (hv_eig : ∀ i : Fin k, (Z * Zᵀ) *ᵥ v i = lam i • v i)
    (htail : ∀ u : Fin d → ℝ, (∀ i : Fin k, v i ⬝ᵥ u = 0) →
      u ⬝ᵥ ((Z * Zᵀ) *ᵥ u) ≤ lamTail * (u ⬝ᵥ u)) :
    (spectralProxT Z lam lamTail v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    simp [spectralProxT, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  · let c : Fin k → ℝ := fun i ↦ v i ⬝ᵥ x
    let p : Fin d → ℝ := ∑ i : Fin k, c i • v i
    let u : Fin d → ℝ := x - p
    have hu_ortho : ∀ j : Fin k, v j ⬝ᵥ u = 0 := by
      intro j
      dsimp only [u, p, c]
      rw [dotProduct_sub, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [hv_norm j, mul_one, sub_self]
      · intro i _ hij; rw [hv_ortho j i hij.symm, mul_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hp_ortho_u : p ⬝ᵥ u = 0 := by
      dsimp only [p]
      rw [sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, hu_ortho, mul_zero, Finset.sum_const_zero]
    have hx_split : x = p + u := by simp [u]
    have hx_norm : x ⬝ᵥ x = (∑ i : Fin k, c i ^ 2) + u ⬝ᵥ u := by
      calc x ⬝ᵥ x = (p + u) ⬝ᵥ (p + u) := by rw [← hx_split]
        _ = p ⬝ᵥ p + u ⬝ᵥ u := by
              rw [add_dotProduct, dotProduct_add, dotProduct_add, hp_ortho_u,
                dotProduct_comm u p, hp_ortho_u]; ring
        _ = (∑ i : Fin k, c i ^ 2) + u ⬝ᵥ u := by
              congr 1
              rw [sum_smul_dotProduct_orthonormal hv_norm hv_ortho c c]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hZZ_p : (Z * Zᵀ) *ᵥ p = ∑ i : Fin k, (c i * lam i) • v i := by
      dsimp only [p]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hv_eig i, smul_smul]
    have hZZ_ortho : p ⬝ᵥ ((Z * Zᵀ) *ᵥ u) = 0 ∧ u ⬝ᵥ ((Z * Zᵀ) *ᵥ p) = 0 := by
      have hu_ZZp : u ⬝ᵥ ((Z * Zᵀ) *ᵥ p) = 0 := by
        rw [hZZ_p, dotProduct_sum]
        refine Finset.sum_eq_zero fun i _ ↦ by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hu_ortho i, mul_zero]
      have hp_ZZu : p ⬝ᵥ ((Z * Zᵀ) *ᵥ u) = 0 := by
        have hsym : (Z * Zᵀ)ᵀ = Z * Zᵀ := by simp
        rw [dotProduct_mulVec_transpose (Z * Zᵀ) p u, hsym, dotProduct_comm, hu_ZZp]
      exact ⟨hp_ZZu, hu_ZZp⟩
    have hZZ_quad : x ⬝ᵥ ((Z * Zᵀ) *ᵥ x) =
        (∑ i : Fin k, lam i * c i ^ 2) + u ⬝ᵥ ((Z * Zᵀ) *ᵥ u) := by
      calc x ⬝ᵥ ((Z * Zᵀ) *ᵥ x)
          = (p + u) ⬝ᵥ ((Z * Zᵀ) *ᵥ (p + u)) := by rw [← hx_split]
        _ = p ⬝ᵥ ((Z * Zᵀ) *ᵥ p) + u ⬝ᵥ ((Z * Zᵀ) *ᵥ u) := by
              rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
                hZZ_ortho.1, hZZ_ortho.2]; ring
        _ = (∑ i : Fin k, lam i * c i ^ 2) + u ⬝ᵥ ((Z * Zᵀ) *ᵥ u) := by
              congr 1; rw [hZZ_p, sum_smul_dotProduct_orthonormal hv_norm hv_ortho c _]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hproj_quad :
        x ⬝ᵥ ((∑ i : Fin k, (lam i - lamTail) • Matrix.vecMulVec (v i) (v i)) *ᵥ x) =
          ∑ i : Fin k, (lam i - lamTail) * c i ^ 2 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvv : x ⬝ᵥ (Matrix.vecMulVec (v i) (v i) *ᵥ x) = c i ^ 2 := by
        simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, c, sq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hvv]
    have hquad : star x ⬝ᵥ (spectralProxT Z lam lamTail v *ᵥ x) =
        lamTail * (u ⬝ᵥ u) - u ⬝ᵥ ((Z * Zᵀ) *ᵥ u) := by
      simp only [star_trivial, spectralProxT, Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
        smul_eq_mul, mul_add, hx_norm, hproj_quad, hZZ_quad, Finset.mul_sum]
      have hsum_cancel :
          (∑ i : Fin k, lamTail * c i ^ 2) + (∑ i : Fin k, (lam i - lamTail) * c i ^ 2) =
            ∑ i : Fin k, lam i * c i ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hsum_cancel]
    rw [hquad]
    exact sub_nonneg.mpr (htail u hu_ortho)

/-- Two-sided inverse identity for `Z Zᵀ + D² + T` when `D = μ I_d` and `T = spectralProxT`
(repaired line 1082). -/
theorem spectralProxT_mul_inv_eq_one {d n k : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {μ lamTail : ℝ} (hμTail : μ ^ 2 + lamTail ≠ 0)
    {lam : Fin k → ℝ} (hμLam : ∀ i : Fin k, μ ^ 2 + lam i ≠ 0)
    {v : Fin k → Fin d → ℝ}
    (hv_norm : ∀ i : Fin k, v i ⬝ᵥ v i = 1)
    (hv_ortho : ∀ i j : Fin k, i ≠ j → v i ⬝ᵥ v j = 0) :
    (Z * Zᵀ + (μ • 1) ^ 2 + spectralProxT Z lam lamTail v) *
        spectralProxTInv μ lam lamTail v = 1 ∧
      spectralProxTInv μ lam lamTail v *
        (Z * Zᵀ + (μ • 1) ^ 2 + spectralProxT Z lam lamTail v) = 1 := by
  have hprod :
      (Z * Zᵀ + (μ • 1) ^ 2 + spectralProxT Z lam lamTail v) *
        spectralProxTInv μ lam lamTail v = 1 := by
    have hlhs : Z * Zᵀ + (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 + spectralProxT Z lam lamTail v =
        (μ ^ 2 + lamTail) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ∑ i : Fin k, (lam i - lamTail) • Matrix.vecMulVec (v i) (v i) := by
      ext a b
      simp only [spectralProxT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, sq, Matrix.mul_smul, Matrix.mul_one]
      ring
    rw [hlhs]
    dsimp only [spectralProxTInv]
    let a : ℝ := μ ^ 2 + lamTail
    let b : Fin k → ℝ := fun i ↦ lam i - lamTail
    let c : ℝ := (μ ^ 2 + lamTail)⁻¹
    let e : Fin k → ℝ := fun i ↦ (μ ^ 2 + lam i)⁻¹ - (μ ^ 2 + lamTail)⁻¹
    let P : Fin k → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Matrix.vecMulVec (v i) (v i)
    have hPP : ∀ i j : Fin k, P i * P j = if i = j then P i else 0 := by
      intro i j
      dsimp only [P]
      rw [vecMulVec_mul_vecMulVec]
      split_ifs with hij
      · subst hij; rw [hv_norm i, one_smul]
      · rw [hv_ortho i j hij, zero_smul]
    change (a • 1 + ∑ i : Fin k, b i • P i) * (c • 1 + ∑ j : Fin k, e j • P j) = 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    have hdiag : a * c = 1 := mul_inv_cancel₀ hμTail
    have hsum1 : (∑ i : Fin k, b i • P i) * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        ∑ i : Fin k, (b i * c) • P i := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have hsum2 : (a • (1 : Matrix (Fin d) (Fin d) ℝ)) * ∑ j : Fin k, e j • P j =
        ∑ i : Fin k, (a * e i) • P i := by
      rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hsum3 : (∑ i : Fin k, b i • P i) * ∑ j : Fin k, e j • P j =
        ∑ i : Fin k, (b i * e i) • P i := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single i]
      · simp [hPP i i, smul_smul, mul_comm]
      · intro j _ hji; simp [hPP i j, hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp only [hdiag, one_smul, hsum1, hsum2, hsum3]
    have hcoeff_zero : ∀ i : Fin k, a * e i + b i * c + b i * e i = 0 := by
      intro i; dsimp only [a, b, c, e]
      have hli : μ ^ 2 + lam i ≠ 0 := hμLam i
      have halg : a * e i + b i * c + b i * e i =
          (μ ^ 2 + lam i) * (μ ^ 2 + lam i)⁻¹ - (μ ^ 2 + lamTail) * (μ ^ 2 + lamTail)⁻¹ := by
        dsimp only [a, b, c, e]; ring
      rw [halg, mul_inv_cancel₀ hli, mul_inv_cancel₀ hμTail, sub_self]
    have htotal_zero :
        (∑ i : Fin k, (a * e i) • P i) +
          ((∑ i : Fin k, (b i * c) • P i) + ∑ i : Fin k, (b i * e i) • P i) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ by
        rw [← add_smul, ← add_smul, ← add_assoc, hcoeff_zero i, zero_smul]
    rw [add_assoc, htotal_zero, add_zero]
  exact ⟨hprod, mul_eq_one_comm.mp hprod⟩

/-- Any eigenvalue associated with a unit eigenvector of `Z Zᵀ` is nonnegative. -/
theorem eigenpair_ZZt_nonneg {d n : ℕ} {Z : Matrix (Fin d) (Fin n) ℝ}
    {v : Fin d → ℝ} {lam : ℝ}
    (hv_norm : v ⬝ᵥ v = 1) (hv_eig : (Z * Zᵀ) *ᵥ v = lam • v) :
    0 ≤ lam := by
  have hquad : v ⬝ᵥ ((Z * Zᵀ) *ᵥ v) = (Zᵀ *ᵥ v) ⬝ᵥ (Zᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec]
    simpa only [Matrix.transpose_transpose] using dotProduct_mulVec_transpose Z v (Zᵀ *ᵥ v)
  have hlam : v ⬝ᵥ ((Z * Zᵀ) *ᵥ v) = lam := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  rw [← hlam, hquad]
  exact dotProduct_self_nonneg _

/-- Corollary of `spectralProxT_mul_inv_eq_one` for eigenpairs `(lam i, v i)` of `Z Zᵀ`:
whenever `μ ≠ 0` and `0 ≤ lamTail`, every eigenvalue `lam i` is automatically nonnegative, so
`μ² + lamTail ≠ 0` and `μ² + lam i ≠ 0` hold without extra hypotheses (line 1082). -/
theorem spectralProxT_mul_inv_eq_one_of_eigenpairs {d n k : ℕ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {μ lamTail : ℝ} (hμ : μ ≠ 0) (htail : 0 ≤ lamTail)
    {lam : Fin k → ℝ} {v : Fin k → Fin d → ℝ}
    (hv_norm : ∀ i : Fin k, v i ⬝ᵥ v i = 1)
    (hv_ortho : ∀ i j : Fin k, i ≠ j → v i ⬝ᵥ v j = 0)
    (hv_eig : ∀ i : Fin k, (Z * Zᵀ) *ᵥ v i = lam i • v i) :
    (Z * Zᵀ + (μ • 1) ^ 2 + spectralProxT Z lam lamTail v) *
        spectralProxTInv μ lam lamTail v = 1 ∧
      spectralProxTInv μ lam lamTail v *
        (Z * Zᵀ + (μ • 1) ^ 2 + spectralProxT Z lam lamTail v) = 1 := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have hμTail : μ ^ 2 + lamTail ≠ 0 := by linarith
  have hμLam : ∀ i : Fin k, μ ^ 2 + lam i ≠ 0 := fun i ↦ by
    have hlam : 0 ≤ lam i := eigenpair_ZZt_nonneg (hv_norm i) (hv_eig i)
    linarith
  exact spectralProxT_mul_inv_eq_one Z hμTail hμLam hv_norm hv_ortho

/-- **Counterexample to the literal spectral proximal inverse (lines 1063–1085)**: on genuine
two-class data (`d = 3, n = 3`, `Z ≠ 0`, `Z * Zᵀ = diag(8, 2, 1)`) with `D = 2 I₃` (`μ = 2`),
`k = 1` (`ℓ = 2`), `lam = ![8]`, `lamTail = 2`, `v = ![![1, 0, 0]]`, and second orthonormal
eigenvector `vTail = ![0, 1, 0]` (so `lamTail < lam 0`, `spectralProxT Z lam lamTail v ≠ 0`,
and the spectral update is nonvanishing), the literal formula writing `(μ + λ_j)⁻¹` instead of
`(μ² + λ_j)⁻¹` fails to invert `Z Zᵀ + D² + T`. -/
theorem spectralProxT_literal_counterexample :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ)
      (D : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 1 → ℝ) (lamTail : ℝ)
      (v : Fin 1 → Fin 3 → ℝ) (vTail : Fin 3 → ℝ),
      X = Matrix.of ![![(2 : ℝ), -2, 0], ![1, 1, 0], ![0, 0, 1]] ∧
      y = ![1, -1, 1] ∧
      Z = signedDataMatrix X y ∧
      D = (2 : ℝ) • 1 ∧
      lam = ![8] ∧
      lamTail = 2 ∧
      v = ![![1, 0, 0]] ∧
      vTail = ![0, 1, 0] ∧
      IsBinaryLabels y ∧ (∃ i, y i = 1) ∧ (∃ j, y j = -1) ∧ Z ≠ 0 ∧
      0 ≤ lamTail ∧ (∀ i : Fin 1, lamTail < lam i) ∧
      (∀ i : Fin 1, v i ⬝ᵥ v i = 1) ∧
      (∀ i j : Fin 1, i ≠ j → v i ⬝ᵥ v j = 0) ∧
      (∀ i : Fin 1, (Z * Zᵀ) *ᵥ v i = lam i • v i) ∧
      vTail ⬝ᵥ vTail = 1 ∧
      (∀ i : Fin 1, v i ⬝ᵥ vTail = 0) ∧
      (Z * Zᵀ) *ᵥ vTail = lamTail • vTail ∧
      (∀ u : Fin 3 → ℝ, (∀ i : Fin 1, v i ⬝ᵥ u = 0) →
        u ⬝ᵥ ((Z * Zᵀ) *ᵥ u) ≤ lamTail * (u ⬝ᵥ u)) ∧
      spectralProxT Z lam lamTail v ≠ 0 ∧
      (∑ i : Fin 1, ((2 + lam i)⁻¹ - (2 + lamTail)⁻¹) •
        Matrix.vecMulVec (v i) (v i)) ≠ 0 ∧
      (Z * Zᵀ + D ^ 2 + spectralProxT Z lam lamTail v) *
          (((2 + lamTail)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            ∑ i : Fin 1, ((2 + lam i)⁻¹ - (2 + lamTail)⁻¹) •
              Matrix.vecMulVec (v i) (v i)) ≠ 1 := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), -2, 0], ![1, 1, 0], ![0, 0, 1]]
  let y : Fin 3 → ℝ := ![1, -1, 1]
  let Z : Matrix (Fin 3) (Fin 3) ℝ := signedDataMatrix X y
  let D : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let lam : Fin 1 → ℝ := ![8]
  let lamTail : ℝ := 2
  let v : Fin 1 → Fin 3 → ℝ := ![![1, 0, 0]]
  let vTail : Fin 3 → ℝ := ![0, 1, 0]
  have hZZt : Z * Zᵀ = Matrix.of ![![(8 : ℝ), 0, 0], ![0, 2, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, X, y, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨X, y, Z, D, lam, lamTail, v, vTail,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i ↦ by fin_cases i <;> simp [y], ⟨0, by simp [y]⟩, ⟨1, by simp [y]⟩, ?_,
    by norm_num [lamTail], fun i ↦ by fin_cases i; norm_num [lam, lamTail],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hZ; have h00 := congr_fun (congr_fun hZ 0) 0; simp [Z, X, y] at h00
  · intro i; fin_cases i; simp [v, dotProduct, Fin.sum_univ_three]
  · intro i j hij; fin_cases i; fin_cases j; exact False.elim (hij rfl)
  · intro i; fin_cases i; rw [hZZt]
    ext j; fin_cases j <;> simp [v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [vTail, dotProduct, Fin.sum_univ_three]
  · intro i; fin_cases i; simp [v, vTail, dotProduct, Fin.sum_univ_three]
  · rw [hZZt]; ext j; fin_cases j <;>
      simp [vTail, lamTail, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro u hu
    have hu0 : u 0 = 0 := by simpa [v, dotProduct, Fin.sum_univ_three] using hu 0
    have hZZt_u : (Z * Zᵀ) *ᵥ u = ![8 * u 0, 2 * u 1, u 2] := by
      rw [hZZt]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hdot : u ⬝ᵥ ![8 * u 0, 2 * u 1, u 2] = 2 * u 1 ^ 2 + u 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, hu0]; ring
    have hnorm : u ⬝ᵥ u = u 1 ^ 2 + u 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, hu0]; ring
    rw [hZZt_u, hdot, hnorm]
    dsimp only [lamTail]
    nlinarith [sq_nonneg (u 2)]
  · intro hT; have h22 := congr_fun (congr_fun hT 2) 2
    rw [spectralProxT, hZZt] at h22; simp [lamTail, v] at h22; norm_num at h22
  · intro hS; have h00 := congr_fun (congr_fun hS 0) 0
    simp [lam, lamTail, v] at h00; norm_num at h00
  · intro h; have h00 := congr_fun (congr_fun h 0) 0
    rw [spectralProxT, hZZt] at h00
    simp [D, lam, lamTail, v, sq, Matrix.mul_apply, Fin.sum_univ_three] at h00
    norm_num at h00

end

end Papers.arxiv_2305_12019
