/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Prudente, D. R. Souza, "Global
   convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems",
   arXiv:2307.08429, https://arxiv.org/abs/2307.08429, DOI:
   https://doi.org/10.1007/s10589-024-00571-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.Optimization.FirstOrder.QuasiNewton

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# BFGS Potential Function, Byrd–Nocedal Angle Fraction, and Weighted Conjugation

Matrix-analytic foundations for the global and local superlinear convergence analysis of the
multiobjective modified BFGS method of L. F. Prudente and D. R. Souza,
*Global convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems*
(`arXiv:2307.08429v1`), formalized under standard Lean axioms.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Logarithmic auxiliary function and coercivity**: `natalAuxFun`
  (`natalAuxFun_def`, `natalAuxFun_apply`), `natalAuxFun_nonpos`, `natalAuxFun_eq_zero_iff`,
  `neg_div_one_sub_le_log_one_sub`, `natal_log_inequalities`, and
  `tendsto_one_of_tendsto_natalAuxFun_zero`.
- **Trace-log-determinant BFGS potential, angle cosine, and Rayleigh quotient**:
  `bfgsPotential` (`bfgsPotential_def`, `bfgsPotential_apply`), `card_le_bfgsPotential`,
  `bfgsPotential_nonneg`, `bfgsCosAngle` (`bfgsCosAngle_def`, `bfgsCosAngle_apply`),
  `bfgsRayleigh` (`bfgsRayleigh_def`, `bfgsRayleigh_apply`), `bfgsCosAngle_eq_euclidean`,
  `bfgsCosAngle_smul_pos`, `bfgsCosAngle_pos`, `bfgsCosAngle_le_one`, `sq_bfgsCosAngle_pos`,
  `sq_bfgsCosAngle_le_one`, `bfgsRayleigh_pos`, `bfgsPotential_bfgsUpdate_eq`,
  `bfgsPotential_bfgsUpdate_le`, `dotProduct_sub_one_mulVec_div_eq`, and
  `norm_sub_one_mulVec_sq_div_eq`.
- **Multiobjective Byrd–Nocedal good-iterates fraction bound**:
  `exists_good_bfgsCosAngle_fraction`.
- **Positive-definite square-root conjugation equivariance**:
  `isSymm_rpow_of_posDef`, `rpow_half_mul_rpow_half`, `rpow_half_mul_rpow_neg_half`,
  `rpow_neg_half_mul_rpow_half`, `rpow_neg_half_conj_self`, `posDef_rpow_neg_half_conj`,
  `dotProduct_rpow_neg_half_rpow_half`, `rpow_neg_half_conj_bfgsUpdate`, and
  `rpow_neg_half_mulVec_sub_self`.

## Source correspondence

Anchored to `BFGS-Global.tex`:

- `\label{l:natal}`: `natalAuxFun`, `natalAuxFun_nonpos`, `natalAuxFun_eq_zero_iff`,
  `neg_div_one_sub_le_log_one_sub`, `natal_log_inequalities`.
- `\label{l:poa}`: `bfgsCosAngle`, `exists_good_bfgsCosAngle_fraction`.
- `\eqref{joaopessoa}` and Section 4 weighted quantities: `isSymm_rpow_of_posDef`,
  `rpow_half_mul_rpow_half`, `rpow_half_mul_rpow_neg_half`, `rpow_neg_half_mul_rpow_half`,
  `rpow_neg_half_conj_self`, `posDef_rpow_neg_half_conj`, `dotProduct_rpow_neg_half_rpow_half`,
  `rpow_neg_half_conj_bfgsUpdate`.
- `\label{l:rj}` and `\eqref{fortaleza}`: `bfgsPotential`, `card_le_bfgsPotential`,
  `bfgsPotential_nonneg`, `bfgsRayleigh`, `bfgsPotential_bfgsUpdate_eq`,
  `bfgsPotential_bfgsUpdate_le`.
- `\eqref{palmas}` and residual identity (lines 645–656):
  `tendsto_one_of_tendsto_natalAuxFun_zero`, `dotProduct_sub_one_mulVec_div_eq`,
  `norm_sub_one_mulVec_sq_div_eq`, `rpow_neg_half_mulVec_sub_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Filter Matrix Topology
open scoped InnerProductSpace MatrixOrder

/-! ### Logarithmic Auxiliary Inequalities and Coercivity -/

/-- The scalar logarithmic auxiliary function `h(t) = 1 - t + ln(t)` used in the trace-determinant
analysis of BFGS updates. -/
noncomputable def natalAuxFun (t : ℝ) : ℝ :=
  1 - t + Real.log t

/-- Definitional unfolding of `natalAuxFun`. -/
theorem natalAuxFun_def (t : ℝ) : natalAuxFun t = 1 - t + Real.log t := rfl

@[simp, grind =]
theorem natalAuxFun_apply (t : ℝ) : natalAuxFun t = 1 - t + Real.log t := rfl

/-- For every `t > 0`, `1 - t + ln(t) ≤ 0`. -/
theorem natalAuxFun_nonpos {t : ℝ} (ht : 0 < t) : natalAuxFun t ≤ 0 := by
  rw [natalAuxFun_def]
  linarith [Real.log_le_sub_one_of_pos ht]

/-- For `t > 0`, `natalAuxFun t = 0` holds if and only if `t = 1`. -/
theorem natalAuxFun_eq_zero_iff {t : ℝ} (ht : 0 < t) : natalAuxFun t = 0 ↔ t = 1 := by
  constructor
  · intro h0
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos ht hne
    rw [natalAuxFun_def] at h0
    linarith
  · rintro rfl
    simp

/-- For every `tBar < 1`, `-tBar / (1 - tBar) ≤ ln(1 - tBar)`. -/
theorem neg_div_one_sub_le_log_one_sub {tBar : ℝ} (ht : tBar < 1) :
    -tBar / (1 - tBar) ≤ Real.log (1 - tBar) := by
  have hsub : 0 < 1 - tBar := sub_pos.mpr ht
  have haux := natalAuxFun_nonpos (one_div_pos.mpr hsub)
  rw [natalAuxFun_def, one_div, Real.log_inv] at haux
  have hfrac : 1 - (1 - tBar)⁻¹ = -tBar / (1 - tBar) := by
    field_simp [hsub.ne']
    ring
  linarith

/-- Combined logarithmic auxiliary inequalities: `natalAuxFun t ≤ 0` for all `t > 0` and
`-tBar / (1 - tBar) ≤ ln(1 - tBar)` for all `tBar < 1`. -/
theorem natal_log_inequalities :
    (∀ t > 0, natalAuxFun t ≤ 0) ∧
      (∀ tBar < 1, -tBar / (1 - tBar) ≤ Real.log (1 - tBar)) :=
  ⟨fun _ ht ↦ natalAuxFun_nonpos ht, fun _ ht ↦ neg_div_one_sub_le_log_one_sub ht⟩

private lemma natalAuxFun_mono_on_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    natalAuxFun a ≤ natalAuxFun b := by
  have hb : 0 < b := ha.trans_le hab
  have haux := natalAuxFun_nonpos (div_pos ha hb)
  rw [natalAuxFun_def, Real.log_div ha.ne' hb.ne'] at haux
  have h1 : (b - a) / b ≤ Real.log b - Real.log a := by
    have hdiv : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
    linarith
  have h2 : b - a ≤ (b - a) / b := by
    rw [le_div_iff₀ hb]
    nlinarith
  rw [natalAuxFun_def, natalAuxFun_def]
  linarith

private lemma natalAuxFun_anti_on_Ici {a b : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    natalAuxFun b ≤ natalAuxFun a := by
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hb : 0 < b := ha.trans_le hab
  have haux := natalAuxFun_nonpos (div_pos hb ha)
  rw [natalAuxFun_def, Real.log_div hb.ne' ha.ne'] at haux
  have h1 : Real.log b - Real.log a ≤ (b - a) / a := by
    have hdiv : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  have h2 : (b - a) / a ≤ b - a := by
    rw [div_le_iff₀ ha]
    nlinarith
  rw [natalAuxFun_def, natalAuxFun_def]
  linarith

/-- If `u k > 0` eventually and `natalAuxFun (u k) = 1 - u k + ln(u k) → 0`, then `u k → 1`. -/
theorem tendsto_one_of_tendsto_natalAuxFun_zero {u : ℕ → ℝ}
    (hu_pos : ∀ᶠ k in Filter.atTop, 0 < u k)
    (hu_lim : Filter.Tendsto (fun k ↦ natalAuxFun (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r : ℝ := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have h_left_neg : natalAuxFun (1 - r) < 0 :=
    lt_of_le_of_ne (natalAuxFun_nonpos h1mr_pos)
      (fun h0 ↦ by have h1 := (natalAuxFun_eq_zero_iff h1mr_pos).mp h0; linarith)
  have h_right_neg : natalAuxFun (1 + r) < 0 :=
    lt_of_le_of_ne (natalAuxFun_nonpos h1pr_pos)
      (fun h0 ↦ by have h1 := (natalAuxFun_eq_zero_iff h1pr_pos).mp h0; linarith)
  set δ : ℝ := min (-natalAuxFun (1 - r)) (-natalAuxFun (1 + r))
  have hδ_pos : 0 < δ := lt_min (neg_pos.mpr h_left_neg) (neg_pos.mpr h_right_neg)
  have hev : ∀ᶠ k in Filter.atTop, -δ < natalAuxFun (u k) :=
    hu_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ_pos))
  filter_upwards [hu_pos, hev] with k hk_pos hk_gt
  have h_gt_left : 1 - r < u k := by
    by_contra hle
    push Not at hle
    have hm := natalAuxFun_mono_on_Ioc hk_pos hle (by linarith)
    have hδ1 : δ ≤ -natalAuxFun (1 - r) := min_le_left _ _
    linarith
  have h_lt_right : u k < 1 + r := by
    by_contra hge
    push Not at hge
    have hm := natalAuxFun_anti_on_Ici (by linarith) hge
    have hδ2 : δ ≤ -natalAuxFun (1 + r) := min_le_right _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### BFGS Potential Function, Angle Cosine, and Rayleigh Quotient -/

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hv

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma quad_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {s : Fin n → ℝ} (hs : s ≠ 0) : 0 < s ⬝ᵥ (B *ᵥ s) := by
  simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs

private lemma mulVec_posDef_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {s : Fin n → ℝ} (hs : s ≠ 0) : B *ᵥ s ≠ 0 := by
  intro h0
  have hpos := quad_pos hB hs
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

private lemma norm_toLp_eq_sqrt_dotProduct {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ = Real.sqrt (u ⬝ᵥ u) := by
  rw [norm_eq_sqrt_real_inner, inner_toLp_eq_dotProduct]

private lemma norm_toLp_sq_eq_dotProduct {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [norm_toLp_eq_sqrt_dotProduct, Real.sq_sqrt (dotProduct_self_nonneg u)]

/-- The Byrd–Nocedal trace-log-determinant potential `ψ(B) = tr(B) - ln(det(B))`. -/
noncomputable def bfgsPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  B.trace - Real.log B.det

/-- Definitional unfolding of `Multiobjective.bfgsPotential`. -/
theorem bfgsPotential_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    bfgsPotential B = B.trace - Real.log B.det := rfl

@[simp, grind =]
theorem bfgsPotential_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    bfgsPotential B = B.trace - Real.log B.det := rfl

/-- For any `n × n` symmetric positive definite matrix `B`, `n ≤ bfgsPotential B`. -/
theorem card_le_bfgsPotential {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    (n : ℝ) ≤ bfgsPotential B := by
  rw [bfgsPotential_def, hB.isHermitian.trace_eq_sum_eigenvalues,
    hB.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ ↦ (hB.eigenvalues_pos i).ne')]
  have hsum : (n : ℝ) ≤ ∑ i : Fin n,
      (hB.isHermitian.eigenvalues i - Real.log (hB.isHermitian.eigenvalues i)) := by
    calc
      (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n,
          (hB.isHermitian.eigenvalues i - Real.log (hB.isHermitian.eigenvalues i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := natalAuxFun_nonpos (hB.eigenvalues_pos i)
        rw [natalAuxFun_def] at hle
        linarith
  rw [Finset.sum_sub_distrib] at hsum
  exact hsum

/-- For any positive definite matrix `B`, `0 ≤ bfgsPotential B`. -/
theorem bfgsPotential_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    0 ≤ bfgsPotential B :=
  (Nat.cast_nonneg n).trans (card_le_bfgsPotential hB)

/-- Cosine of the Euclidean angle between a step vector `s` and `B *ᵥ s`. -/
noncomputable def bfgsCosAngle {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  (s ⬝ᵥ (B *ᵥ s)) / (Real.sqrt (s ⬝ᵥ s) * Real.sqrt ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)))

/-- Definitional unfolding of `Multiobjective.bfgsCosAngle`. -/
theorem bfgsCosAngle_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    bfgsCosAngle B s =
      (s ⬝ᵥ (B *ᵥ s)) / (Real.sqrt (s ⬝ᵥ s) * Real.sqrt ((B *ᵥ s) ⬝ᵥ (B *ᵥ s))) := rfl

@[simp, grind =]
theorem bfgsCosAngle_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    bfgsCosAngle B s =
      (s ⬝ᵥ (B *ᵥ s)) / (Real.sqrt (s ⬝ᵥ s) * Real.sqrt ((B *ᵥ s) ⬝ᵥ (B *ᵥ s))) := rfl

/-- Rayleigh quotient `(s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)` of `B` along `s`. -/
noncomputable def bfgsRayleigh {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  (s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)

/-- Definitional unfolding of `Multiobjective.bfgsRayleigh`. -/
theorem bfgsRayleigh_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    bfgsRayleigh B s = (s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s) := rfl

@[simp, grind =]
theorem bfgsRayleigh_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    bfgsRayleigh B s = (s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s) := rfl

/-- Representation of `bfgsCosAngle B s` via the Euclidean inner product and norm on
`EuclideanSpace ℝ (Fin n)`. -/
theorem bfgsCosAngle_eq_euclidean {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    bfgsCosAngle B s =
      ⟪WithLp.toLp 2 s, WithLp.toLp 2 (B *ᵥ s)⟫_ℝ /
        (‖WithLp.toLp 2 s‖ * ‖WithLp.toLp 2 (B *ᵥ s)‖) := by
  rw [bfgsCosAngle_def, inner_toLp_eq_dotProduct, norm_toLp_eq_sqrt_dotProduct,
    norm_toLp_eq_sqrt_dotProduct]

/-- Positive scalar homogeneity of `bfgsCosAngle` in the direction vector `s`. -/
theorem bfgsCosAngle_smul_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {c : ℝ} (hc : 0 < c) :
    bfgsCosAngle B (c • s) = bfgsCosAngle B s := by
  have hsc : (c • s) ⬝ᵥ (c • s) = c ^ 2 * (s ⬝ᵥ s) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hBsc : (B *ᵥ (c • s)) ⬝ᵥ (B *ᵥ (c • s)) = c ^ 2 * ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hnum : (c • s) ⬝ᵥ (B *ᵥ (c • s)) = c ^ 2 * (s ⬝ᵥ (B *ᵥ s)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [bfgsCosAngle_def, bfgsCosAngle_def, hsc, hBsc, hnum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hden : (c * Real.sqrt (s ⬝ᵥ s)) * (c * Real.sqrt ((B *ᵥ s) ⬝ᵥ (B *ᵥ s))) =
      c ^ 2 * (Real.sqrt (s ⬝ᵥ s) * Real.sqrt ((B *ᵥ s) ⬝ᵥ (B *ᵥ s))) := by ring
  rw [hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

/-- Strict positivity of `bfgsCosAngle B s` when `B` is positive definite and `s ≠ 0`. -/
theorem bfgsCosAngle_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) : 0 < bfgsCosAngle B s := by
  rw [bfgsCosAngle_def]
  exact div_pos (quad_pos hB hs)
    (mul_pos (Real.sqrt_pos.mpr (dotProduct_self_pos hs))
      (Real.sqrt_pos.mpr (dotProduct_self_pos (mulVec_posDef_ne_zero hB hs))))

/-- Cauchy–Schwarz upper bound `bfgsCosAngle B s ≤ 1` for positive definite `B` and `s ≠ 0`. -/
theorem bfgsCosAngle_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) : bfgsCosAngle B s ≤ 1 := by
  have hs_lp : WithLp.toLp 2 s ≠ 0 := (WithLp.toLp_eq_zero 2).not.mpr hs
  have hBs_lp : WithLp.toLp 2 (B *ᵥ s) ≠ 0 :=
    (WithLp.toLp_eq_zero 2).not.mpr (mulVec_posDef_ne_zero hB hs)
  rw [bfgsCosAngle_eq_euclidean]
  exact (div_le_one (mul_pos (norm_pos_iff.mpr hs_lp) (norm_pos_iff.mpr hBs_lp))).mpr
    (real_inner_le_norm _ _)

/-- Strict positivity of `(bfgsCosAngle B s) ^ 2` when `B` is positive definite and `s ≠ 0`. -/
theorem sq_bfgsCosAngle_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) : 0 < (bfgsCosAngle B s) ^ 2 :=
  sq_pos_of_pos (bfgsCosAngle_pos hB hs)

/-- Upper bound `(bfgsCosAngle B s) ^ 2 ≤ 1` when `B` is positive definite and `s ≠ 0`. -/
theorem sq_bfgsCosAngle_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) : (bfgsCosAngle B s) ^ 2 ≤ 1 := by
  have h0 := (bfgsCosAngle_pos hB hs).le
  have h1 := bfgsCosAngle_le_one hB hs
  nlinarith

/-- Strict positivity of the Rayleigh quotient `bfgsRayleigh B s` for positive definite `B`
and `s ≠ 0`. -/
theorem bfgsRayleigh_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hB : B.PosDef) (hs : s ≠ 0) : 0 < bfgsRayleigh B s :=
  div_pos (quad_pos hB hs) (dotProduct_self_pos hs)

private lemma sq_bfgsCosAngle_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (bfgsCosAngle B s) ^ 2 =
      (s ⬝ᵥ (B *ᵥ s)) ^ 2 / ((s ⬝ᵥ s) * ((B *ᵥ s) ⬝ᵥ (B *ᵥ s))) := by
  rw [bfgsCosAngle_def, div_pow, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg s),
    Real.sq_sqrt (dotProduct_self_nonneg (B *ᵥ s))]

private lemma bfgsRayleigh_div_sq_bfgsCosAngle_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) :
    bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2 =
      ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s)) := by
  have hss : s ⬝ᵥ s ≠ 0 := (dotProduct_self_pos hs).ne'
  have hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0 := (quad_pos hB hs).ne'
  have hBsBs : (B *ᵥ s) ⬝ᵥ (B *ᵥ s) ≠ 0 := (dotProduct_self_pos (mulVec_posDef_ne_zero hB hs)).ne'
  rw [bfgsRayleigh_def, sq_bfgsCosAngle_eq]
  field_simp [hss, hsBs, hBsBs]

/-- Exact one-step Byrd–Nocedal identity for `bfgsPotential (Optimization.bfgsUpdate B s γ)`. -/
theorem bfgsPotential_bfgsUpdate_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s γ : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) (hγs : 0 < γ ⬝ᵥ s) :
    bfgsPotential (Optimization.bfgsUpdate B s γ) =
      bfgsPotential B +
        ((γ ⬝ᵥ γ) / (γ ⬝ᵥ s) - Real.log ((γ ⬝ᵥ s) / (s ⬝ᵥ s)) - 1) +
        natalAuxFun (bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2) +
        Real.log ((bfgsCosAngle B s) ^ 2) := by
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos hs
  have hsBs : 0 < s ⬝ᵥ (B *ᵥ s) := quad_pos hB hs
  have hq : 0 < bfgsRayleigh B s := bfgsRayleigh_pos hB hs
  have hc2 : 0 < (bfgsCosAngle B s) ^ 2 := sq_bfgsCosAngle_pos hB hs
  have hqc : 0 < bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2 := div_pos hq hc2
  have ha : 0 < (γ ⬝ᵥ s) / (s ⬝ᵥ s) := div_pos hγs hss
  have hdet_ratio : (γ ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) =
      ((γ ⬝ᵥ s) / (s ⬝ᵥ s)) / ((bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2) *
        (bfgsCosAngle B s) ^ 2) := by
    rw [div_mul_cancel₀ _ hc2.ne', bfgsRayleigh_def]
    field_simp [hss.ne', hsBs.ne']
  have hlog_det : Real.log (Optimization.bfgsUpdate B s γ).det =
      Real.log ((γ ⬝ᵥ s) / (s ⬝ᵥ s)) -
        Real.log (bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2) -
        Real.log ((bfgsCosAngle B s) ^ 2) + Real.log B.det := by
    rw [Optimization.det_bfgsUpdate hB hs hγs.ne',
      Real.log_mul (div_pos hγs hsBs).ne' hB.det_pos.ne', hdet_ratio,
      Real.log_div ha.ne' (mul_pos hqc hc2).ne', Real.log_mul hqc.ne' hc2.ne']
    ring
  rw [bfgsPotential_def, bfgsPotential_def, Optimization.trace_bfgsUpdate,
    ← bfgsRayleigh_div_sq_bfgsCosAngle_eq hB hs, hlog_det, natalAuxFun_def]
  ring

/-- One-step BFGS potential inequality decomposing `bfgsPotential (Optimization.bfgsUpdate B s γ)`
into secant curvature, `natalAuxFun`, and angle-cosine terms. -/
theorem bfgsPotential_bfgsUpdate_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s γ : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) (hγs : 0 < γ ⬝ᵥ s) :
    bfgsPotential (Optimization.bfgsUpdate B s γ) ≤
      bfgsPotential B +
        ((γ ⬝ᵥ γ) / (γ ⬝ᵥ s) - Real.log ((γ ⬝ᵥ s) / (s ⬝ᵥ s)) - 1) +
        natalAuxFun (bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2) +
        Real.log ((bfgsCosAngle B s) ^ 2) :=
  (bfgsPotential_bfgsUpdate_eq hB hs hγs).le

/-- Normalized quadratic residual identity expressing `‖(B - I) s‖² / ‖s‖²` in dot-product form
via `bfgsRayleigh B s` and `bfgsCosAngle B s`. -/
theorem dotProduct_sub_one_mulVec_div_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) :
    (((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s)) / (s ⬝ᵥ s) =
      (bfgsRayleigh B s) ^ 2 / (bfgsCosAngle B s) ^ 2 - 2 * bfgsRayleigh B s + 1 := by
  have hss : s ⬝ᵥ s ≠ 0 := (dotProduct_self_pos hs).ne'
  have hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0 := (quad_pos hB hs).ne'
  have hq2c2 : (bfgsRayleigh B s) ^ 2 / (bfgsCosAngle B s) ^ 2 =
      ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s) := by
    calc
      (bfgsRayleigh B s) ^ 2 / (bfgsCosAngle B s) ^ 2 =
          bfgsRayleigh B s * (bfgsRayleigh B s / (bfgsCosAngle B s) ^ 2) := by ring
      _ = ((s ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s)) *
            (((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ (B *ᵥ s))) := by
        rw [bfgsRayleigh_div_sq_bfgsCosAngle_eq hB hs, bfgsRayleigh_def]
      _ = ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)) / (s ⬝ᵥ s) := by field_simp [hss, hsBs]
  have hexp : ((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s) =
      (B *ᵥ s) ⬝ᵥ (B *ᵥ s) - 2 * (s ⬝ᵥ (B *ᵥ s)) + s ⬝ᵥ s := by
    rw [sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (B *ᵥ s) s]
    ring
  rw [hq2c2, bfgsRayleigh_def, hexp]
  field_simp [hss]

/-- Euclidean-norm residual identity `‖(B - I) s‖² / ‖s‖² = q² / cos²(β) - 2 q + 1`. -/
theorem norm_sub_one_mulVec_sq_div_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) :
    ‖WithLp.toLp 2 ((B - 1) *ᵥ s)‖ ^ 2 / ‖WithLp.toLp 2 s‖ ^ 2 =
      (bfgsRayleigh B s) ^ 2 / (bfgsCosAngle B s) ^ 2 - 2 * bfgsRayleigh B s + 1 := by
  rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct,
    dotProduct_sub_one_mulVec_div_eq hB hs]

/-! ### Multiobjective Byrd–Nocedal Good-Iterates Fraction Theorem -/

/-- Simultaneous multiobjective Byrd–Nocedal good-iterates fraction theorem: under uniform positive
lower curvature `C₁` and upper secant ratio `C₂` across `m ≥ 1` BFGS sequences sharing the step
sequence `s`, for every fraction `p ∈ (0, 1)` there exists `δ > 0` such that at every horizon `k`,
at least `⌈p (k + 1)⌉` iterates `ℓ ∈ {0, ..., k}` simultaneously satisfy
`δ ≤ bfgsCosAngle (B ℓ j) (s ℓ)` for all `j : Fin m`. -/
theorem exists_good_bfgsCosAngle_fraction {n m : ℕ} [NeZero m]
    {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {s : ℕ → Fin n → ℝ} {γ : ℕ → Fin m → Fin n → ℝ} {C₁ C₂ p : ℝ}
    (hB₀ : ∀ j, (B 0 j).PosDef)
    (hs : ∀ k, s k ≠ 0)
    (hUpd : ∀ k j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (s k) (γ k j))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hCurv : ∀ j k, C₁ ≤ ((γ k j) ⬝ᵥ (s k)) / ((s k) ⬝ᵥ (s k)))
    (hSec : ∀ j k, ((γ k j) ⬝ᵥ (γ k j)) / ((γ k j) ⬝ᵥ (s k)) ≤ C₂)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ k : ℕ,
      Nat.ceil (p * ((k : ℝ) + 1)) ≤
        ((Finset.range (k + 1)).filter fun ℓ ↦ ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (s ℓ)).card := by
  have hγs_pos : ∀ k j, 0 < (γ k j) ⬝ᵥ (s k) := fun k j ↦ by
    have hss : 0 < (s k) ⬝ᵥ (s k) := dotProduct_self_pos (hs k)
    have hdiv : 0 < ((γ k j) ⬝ᵥ (s k)) / ((s k) ⬝ᵥ (s k)) := hC₁.trans_le (hCurv j k)
    exact (div_pos_iff_of_pos_right hss).mp hdiv
  have hB : ∀ k j, (B k j).PosDef := by
    intro k
    induction k with
    | zero => exact hB₀
    | succ k ih =>
      intro j
      rw [hUpd k j]
      exact Optimization.posDef_bfgsUpdate (ih j) (hs k) (hγs_pos k j)
  set M₀ : ℝ := C₂ + |Real.log C₁|
  have hM₀_pos : 0 < M₀ := add_pos_of_pos_of_nonneg hC₂ (abs_nonneg _)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hψ₀_nonneg : 0 ≤ ∑ j : Fin m, bfgsPotential (B 0 j) :=
    Finset.sum_nonneg fun j _ ↦ bfgsPotential_nonneg (hB₀ j)
  set K : ℝ := (∑ j : Fin m, bfgsPotential (B 0 j)) + (m : ℝ) * M₀
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos hψ₀_nonneg (mul_pos hm_pos hM₀_pos)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  set δ : ℝ := Real.exp (-K / (2 * (1 - p)))
  refine ⟨δ, Real.exp_pos _, fun k ↦ ?_⟩
  have hterm_nonneg : ∀ ℓ j, 0 ≤ -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) := fun ℓ j ↦
    neg_nonneg.mpr (Real.log_nonpos (sq_bfgsCosAngle_pos (hB ℓ j) (hs ℓ)).le
      (sq_bfgsCosAngle_le_one (hB ℓ j) (hs ℓ)))
  have hstep : ∀ ℓ j,
      -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) ≤
        bfgsPotential (B ℓ j) - bfgsPotential (B (ℓ + 1) j) + M₀ := fun ℓ j ↦ by
    have heq := bfgsPotential_bfgsUpdate_eq (hB ℓ j) (hs ℓ) (hγs_pos ℓ j)
    rw [← hUpd ℓ j] at heq
    have hnat : natalAuxFun (bfgsRayleigh (B ℓ j) (s ℓ) /
        (bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) ≤ 0 :=
      natalAuxFun_nonpos (div_pos (bfgsRayleigh_pos (hB ℓ j) (hs ℓ))
        (sq_bfgsCosAngle_pos (hB ℓ j) (hs ℓ)))
    have hlogC : Real.log C₁ ≤ Real.log (((γ ℓ j) ⬝ᵥ (s ℓ)) / ((s ℓ) ⬝ᵥ (s ℓ))) :=
      Real.log_le_log hC₁ (hCurv j ℓ)
    have hsec : ((γ ℓ j) ⬝ᵥ (γ ℓ j)) / ((γ ℓ j) ⬝ᵥ (s ℓ)) ≤ C₂ := hSec j ℓ
    have habs : -Real.log C₁ ≤ |Real.log C₁| := neg_le_abs _
    dsimp only [M₀]
    linarith
  have hsum_j : ∀ j : Fin m,
      ∑ ℓ ∈ Finset.range (k + 1), -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) ≤
        bfgsPotential (B 0 j) + ((k : ℝ) + 1) * M₀ := fun j ↦ by
    calc
      ∑ ℓ ∈ Finset.range (k + 1), -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) ≤
          ∑ ℓ ∈ Finset.range (k + 1),
            (bfgsPotential (B ℓ j) - bfgsPotential (B (ℓ + 1) j) + M₀) :=
        Finset.sum_le_sum fun ℓ _ ↦ hstep ℓ j
      _ = (∑ ℓ ∈ Finset.range (k + 1),
            (bfgsPotential (B ℓ j) - bfgsPotential (B (ℓ + 1) j))) +
          ∑ _ℓ ∈ Finset.range (k + 1), M₀ := Finset.sum_add_distrib
      _ = bfgsPotential (B 0 j) - bfgsPotential (B (k + 1) j) + ((k : ℝ) + 1) * M₀ := by
        rw [Finset.sum_range_sub' (fun ℓ ↦ bfgsPotential (B ℓ j)) (k + 1),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ bfgsPotential (B 0 j) + ((k : ℝ) + 1) * M₀ := by
        linarith [bfgsPotential_nonneg (hB (k + 1) j)]
  have htotal :
      ∑ ℓ ∈ Finset.range (k + 1), ∑ j : Fin m, -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) ≤
        ((k : ℝ) + 1) * K := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin m, ∑ ℓ ∈ Finset.range (k + 1), -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) ≤
          ∑ j : Fin m, (bfgsPotential (B 0 j) + ((k : ℝ) + 1) * M₀) :=
        Finset.sum_le_sum fun j _ ↦ hsum_j j
      _ = (∑ j : Fin m, bfgsPotential (B 0 j)) + (m : ℝ) * (((k : ℝ) + 1) * M₀) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * (∑ j : Fin m, bfgsPotential (B 0 j)) +
            ((k : ℝ) + 1) * ((m : ℝ) * M₀) := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      _ = ((k : ℝ) + 1) * K := by dsimp only [K]; ring
  set G := (Finset.range (k + 1)).filter fun ℓ ↦ ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (s ℓ)
  set Bad := (Finset.range (k + 1)).filter fun ℓ ↦ ¬ ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (s ℓ)
  have hcard_eq : (G.card : ℝ) + (Bad.card : ℝ) = (k : ℝ) + 1 := by
    have hnat : G.card + Bad.card = k + 1 := by
      simpa only [G, Bad, Finset.card_range] using
        Finset.card_filter_add_card_filter_not
          (s := Finset.range (k + 1)) (fun ℓ ↦ ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (s ℓ))
    exact_mod_cast hnat
  have hbad_each : ∀ ℓ ∈ Bad,
      K / (1 - p) ≤ ∑ j : Fin m, -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) := by
    intro ℓ hℓ
    have hnot : ¬ ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (s ℓ) := (Finset.mem_filter.mp hℓ).2
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hcos_pos : 0 < bfgsCosAngle (B ℓ j₀) (s ℓ) := bfgsCosAngle_pos (hB ℓ j₀) (hs ℓ)
    have hlog_lt : Real.log ((bfgsCosAngle (B ℓ j₀) (s ℓ)) ^ 2) < 2 * Real.log δ := by
      have h1 := Real.log_lt_log hcos_pos hj₀
      rw [Real.log_pow, Nat.cast_ofNat]
      linarith
    have h2logδ : -2 * Real.log δ = K / (1 - p) := by
      dsimp only [δ]
      rw [Real.log_exp]
      field_simp [h1p_pos.ne']
    have hsingle : -Real.log ((bfgsCosAngle (B ℓ j₀) (s ℓ)) ^ 2) ≤
        ∑ j : Fin m, -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nonneg ℓ j) (Finset.mem_univ j₀)
    linarith
  have hbad_sum : (Bad.card : ℝ) * (K / (1 - p)) ≤ ((k : ℝ) + 1) * K := by
    calc
      (Bad.card : ℝ) * (K / (1 - p)) = ∑ _ℓ ∈ Bad, (K / (1 - p)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ Bad, ∑ j : Fin m, -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) :=
        Finset.sum_le_sum hbad_each
      _ ≤ ∑ ℓ ∈ Finset.range (k + 1),
            ∑ j : Fin m, -Real.log ((bfgsCosAngle (B ℓ j) (s ℓ)) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ℓ _ _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg ℓ j)
      _ ≤ ((k : ℝ) + 1) * K := htotal
  have hbad_le : (Bad.card : ℝ) ≤ (1 - p) * ((k : ℝ) + 1) := by
    have hmul : (Bad.card : ℝ) * K ≤ (1 - p) * ((k : ℝ) + 1) * K := by
      have h1 := mul_le_mul_of_nonneg_right hbad_sum h1p_pos.le
      have h2 : (Bad.card : ℝ) * (K / (1 - p)) * (1 - p) = (Bad.card : ℝ) * K := by
        field_simp [h1p_pos.ne']
      have h3 : ((k : ℝ) + 1) * K * (1 - p) = (1 - p) * ((k : ℝ) + 1) * K := by ring
      linarith
    exact le_of_mul_le_mul_right hmul hK_pos
  exact Nat.ceil_le.mpr (by linarith)

/-! ### Positive-Definite Square-Root Conjugation Equivariance -/

/-- Every real power `H ^ r` of a symmetric positive definite real matrix `H` is symmetric. -/
theorem isSymm_rpow_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (r : ℝ) : (H ^ r).IsSymm :=
  (hH.rpow_posDef r).isHermitian.isSymm

/-- The positive definite square root `H ^ (1 / 2)` satisfies `H ^ (1 / 2) * H ^ (1 / 2) = H`. -/
theorem rpow_half_mul_rpow_half {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (H ^ (1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ)) = H := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hH.isUnit]
  norm_num
  exact CFC.rpow_one H hH.posSemidef.nonneg

/-- Right inverse identity `H ^ (1 / 2) * H ^ (-1 / 2) = 1` for positive definite `H`. -/
theorem rpow_half_mul_rpow_neg_half {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (H ^ (1 / 2 : ℝ)) * (H ^ (-(1 / 2 : ℝ))) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hH.isStrictlyPositive

/-- Left inverse identity `H ^ (-1 / 2) * H ^ (1 / 2) = 1` for positive definite `H`. -/
theorem rpow_neg_half_mul_rpow_half {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (H ^ (-(1 / 2 : ℝ))) * (H ^ (1 / 2 : ℝ)) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hH.isStrictlyPositive

/-- Inverse-square-root congruence whitening identity `H ^ (-1 / 2) * H * H ^ (-1 / 2) = 1`. -/
theorem rpow_neg_half_conj_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (H ^ (-(1 / 2 : ℝ))) * H * (H ^ (-(1 / 2 : ℝ))) = 1 := by
  conv_lhs => lhs; rhs; rw [← rpow_half_mul_rpow_half hH]
  rw [← Matrix.mul_assoc, rpow_neg_half_mul_rpow_half hH, Matrix.one_mul,
    rpow_half_mul_rpow_neg_half hH]

/-- Congruence by `H ^ (-1 / 2)` preserves positive definiteness. -/
theorem posDef_rpow_neg_half_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ((H ^ (-(1 / 2 : ℝ))) * B * (H ^ (-(1 / 2 : ℝ)))).PosDef := by
  have hS : (H ^ (-(1 / 2 : ℝ))).PosDef := hH.rpow_posDef (-(1 / 2 : ℝ))
  have hconj : (H ^ (-(1 / 2 : ℝ))) * B * (H ^ (-(1 / 2 : ℝ))) =
      (H ^ (-(1 / 2 : ℝ)))ᴴ * B * (H ^ (-(1 / 2 : ℝ))) := by
    rw [hS.isHermitian.eq]
  rw [hconj]
  exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS.isUnit)

/-- Dual scaling invariance of the Euclidean dot product under `H ^ (-1 / 2)` and `H ^ (1 / 2)`. -/
theorem dotProduct_rpow_neg_half_rpow_half {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (w s : Fin n → ℝ) :
    ((H ^ (-(1 / 2 : ℝ))) *ᵥ w) ⬝ᵥ ((H ^ (1 / 2 : ℝ)) *ᵥ s) = w ⬝ᵥ s := by
  rw [← vecMul_transpose, (isSymm_rpow_of_posDef hH (-(1 / 2 : ℝ))).eq, dotProduct_mulVec,
    vecMul_vecMul, rpow_neg_half_mul_rpow_half hH, vecMul_one]

/-- Congruence equivariance of `Optimization.bfgsUpdate` under `H ^ (-1 / 2)`: conjugating a BFGS
update by `H ^ (-1 / 2)` coincides with the BFGS update of `H ^ (-1 / 2) * B * H ^ (-1 / 2)`
along `H ^ (1 / 2) *ᵥ s` and `H ^ (-1 / 2) *ᵥ γ`. -/
theorem rpow_neg_half_conj_bfgsUpdate {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (B : Matrix (Fin n) (Fin n) ℝ) (s γ : Fin n → ℝ) :
    (H ^ (-(1 / 2 : ℝ))) * Optimization.bfgsUpdate B s γ * (H ^ (-(1 / 2 : ℝ))) =
      Optimization.bfgsUpdate ((H ^ (-(1 / 2 : ℝ))) * B * (H ^ (-(1 / 2 : ℝ))))
        ((H ^ (1 / 2 : ℝ)) *ᵥ s) ((H ^ (-(1 / 2 : ℝ))) *ᵥ γ) := by
  set S : Matrix (Fin n) (Fin n) ℝ := H ^ (-(1 / 2 : ℝ))
  set R : Matrix (Fin n) (Fin n) ℝ := H ^ (1 / 2 : ℝ)
  have hS_symm : Sᵀ = S := (isSymm_rpow_of_posDef hH (-(1 / 2 : ℝ))).eq
  have hSR : S * R = 1 := rpow_neg_half_mul_rpow_half hH
  have hmulVec : (S * B * S) *ᵥ (R *ᵥ s) = S *ᵥ (B *ᵥ s) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hSR, Matrix.mul_one, ← mulVec_mulVec]
  have hquad : (R *ᵥ s) ⬝ᵥ ((S * B * S) *ᵥ (R *ᵥ s)) = s ⬝ᵥ (B *ᵥ s) := by
    rw [hmulVec, dotProduct_comm, dotProduct_rpow_neg_half_rpow_half hH (B *ᵥ s) s,
      dotProduct_comm]
  have hcurv : (S *ᵥ γ) ⬝ᵥ (R *ᵥ s) = γ ⬝ᵥ s := dotProduct_rpow_neg_half_rpow_half hH γ s
  have houter : ∀ u : Fin n → ℝ,
      S * Matrix.vecMulVec u u * S = Matrix.vecMulVec (S *ᵥ u) (S *ᵥ u) := fun u ↦ by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hS_symm]
  rw [Optimization.bfgsUpdate_def, Optimization.bfgsUpdate_def, hquad, hmulVec, hcurv,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    houter (B *ᵥ s), houter γ]

/-- Residual whitening identity `H ^ (-1 / 2) *ᵥ ((B - H) *ᵥ s) = (B̃ - 1) *ᵥ s̃` connecting the
weighted Dennis–Moré residual to the whitened matrix `B̃ = H ^ (-1 / 2) * B * H ^ (-1 / 2)` and
step `s̃ = H ^ (1 / 2) *ᵥ s`. -/
theorem rpow_neg_half_mulVec_sub_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (H ^ (-(1 / 2 : ℝ))) *ᵥ ((B - H) *ᵥ s) =
      ((H ^ (-(1 / 2 : ℝ))) * B * (H ^ (-(1 / 2 : ℝ))) - 1) *ᵥ ((H ^ (1 / 2 : ℝ)) *ᵥ s) := by
  calc
    (H ^ (-(1 / 2 : ℝ))) *ᵥ ((B - H) *ᵥ s) =
        (H ^ (-(1 / 2 : ℝ))) *ᵥ (B *ᵥ s) - (H ^ (-(1 / 2 : ℝ))) *ᵥ (H *ᵥ s) := by
      rw [sub_mulVec, mulVec_sub]
    _ = ((H ^ (-(1 / 2 : ℝ))) * B * (H ^ (-(1 / 2 : ℝ)))) *ᵥ ((H ^ (1 / 2 : ℝ)) *ᵥ s) -
          (H ^ (1 / 2 : ℝ)) *ᵥ s := by
      congr 1
      · symm
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, rpow_neg_half_mul_rpow_half hH,
          Matrix.mul_one, ← mulVec_mulVec]
      · rw [mulVec_mulVec]
        conv_lhs => lhs; rhs; rw [← rpow_half_mul_rpow_half hH]
        rw [← Matrix.mul_assoc, rpow_neg_half_mul_rpow_half hH, Matrix.one_mul]
    _ = ((H ^ (-(1 / 2 : ℝ))) * B * (H ^ (-(1 / 2 : ℝ))) - 1) *ᵥ ((H ^ (1 / 2 : ℝ)) *ᵥ s) := by
      rw [sub_mulVec, one_mulVec]

end Papers.arxiv_2307_08429
