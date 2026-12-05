module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12568.UnitDiskLimits

/-!
# Strong Eigenvalue Clustering of $B_n$ on the Complex Unit Circle

This module formalizes under standard Lean axioms the main strong clustering theorem of
Section 4 of *The $\beta$ Maps: Strong Clustering and Distribution
Results on the Complex Unit Circle*:

- **Open unit disk zero classification and the regime $\beta \ge 2$**: characterization of the
  zeros of `limitP` and `limitTildeP` on `Metric.ball (0 : ℂ) 1` (`limitP_eq_zero_iff`,
  `limitTildeP_eq_zero_iff`), nonvanishing for $2 \le \beta$, and eventual absence of all
  outliers outside any $\varepsilon$-neighborhood of the unit circle
  (`eigenOutlierCount_betaMatrix_eq_zero`).
- **Derivatives on $B(0, 1)$, simplicity, and derivative erratum**: exact derivatives `deriv_limitP`
  and `deriv_limitTildeP` on `Metric.ball (0 : ℂ) 1`, their true values at $z_0 = \beta - 1$ for
  $1 < \beta < 2$ (`deriv_limitP_sub_one`, `deriv_limitTildeP_sub_one`), algebraic refutations of
  the source's derivative formulas at $z_0 = \beta - 1$ (plus concrete checks at $\beta = 3/2$),
  and proof that $z_0$ is a simple zero (`analyticOrderNatAt = 1`) of both limits.
- **The regime $1 < \beta < 2$ and unified clustering theorem**: via Hurwitz's theorem on compact
  neighborhoods and annuli together with the Intermediate Value Theorem on real intervals
  $[\delta_1, \delta_2] \subset (0, 1)$ straddling $\beta - 1$, proof of
  `exists_two_real_pos_outliers_betaMatrix`, `eigenOutlierCount_betaMatrix_le_two`,
  `isStronglyClustered_betaMatrix`, and the combined statement `thm_strong_cluster`.

## Main declarations

- `limitP_eq_zero_iff`, `limitTildeP_eq_zero_iff`, `eigenOutlierCount_betaMatrix_eq_zero`.
- `deriv_limitP`, `deriv_limitTildeP`, `deriv_limitP_sub_one`, `deriv_limitTildeP_sub_one`,
  `deriv_limitP_sub_one_ne_source`, `deriv_limitTildeP_sub_one_ne_source`,
  `analyticOrderNatAt_limitP_sub_one`, `analyticOrderNatAt_limitTildeP_sub_one`.
- `exists_two_real_pos_outliers_betaMatrix`, `eigenOutlierCount_betaMatrix_le_two`,
  `isStronglyClustered_betaMatrix`, `thm_strong_cluster`.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 4):
- Case $\beta \in [2, +\infty)$: `limitP_ne_zero_of_two_le`, `limitTildeP_ne_zero_of_two_le`,
  `eigenOutlierCount_betaMatrix_eq_zero`.
- Case $\beta \in (1, 2)$: `deriv_limitP`, `deriv_limitTildeP`, `deriv_limitP_sub_one`,
  `deriv_limitTildeP_sub_one`, `analyticOrderNatAt_limitP_sub_one`,
  `analyticOrderNatAt_limitTildeP_sub_one`, `exists_two_real_pos_outliers_betaMatrix`,
  `eigenOutlierCount_betaMatrix_le_two`.
- Main clustering statement: `isStronglyClustered_betaMatrix`, `thm_strong_cluster`.

## Formalization Notes

In the proof of `\label{thm-strong-cluster}` (`Beta-matrix-sequence.tex`, lines 413–414), the
source evaluates the derivatives of $p$ and $\tilde{p}$ at $\tilde{z} = \beta - 1$ for
$\beta \in (1, 2)$ as $p'(\tilde{z}) = \frac{\beta - 2}{\beta^2}$ and
$\tilde{p}'(\tilde{z}) = \frac{\beta - 2}{\beta^2(\beta - 1)}$, substituting
$(1 - \tilde{z})^2 = \beta^2$ in place of $(1 - (\beta - 1))^2 = (2 - \beta)^2$. The true
values are $p'(\beta - 1) = (\beta - 2)^{-1}$ and
$\tilde{p}'(\beta - 1) = ((\beta - 2)(\beta - 1))^{-1}$ (`deriv_limitP_sub_one`,
`deriv_limitTildeP_sub_one`), and the source formulas disagree for every $\beta \in (1, 2)$
(`deriv_limitP_sub_one_ne_source`, `deriv_limitTildeP_sub_one_ne_source`; at $\beta = 3/2$,
$-2 \ne -2/9$ and $-4 \ne -4/9$). Both derivatives remain nonzero on $(1, 2)$, so simplicity of
the zero at $\beta - 1$ and the remainder of the proof are unaffected.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open Filter Metric
open scoped Polynomial Topology

/-! ### 1. Unit-Disk Zero Classification and the Case $\beta \ge 2$ -/

section ZeroClassificationAndTwoLe

private lemma one_lt_norm_ofReal {β : ℝ} (hβ : 1 < β) : 1 < ‖(β : ℂ)‖ := by
  simpa [Complex.norm_real, abs_of_pos (zero_lt_one.trans hβ)] using hβ

private lemma ne_one_of_one_lt {β : ℝ} (hβ : 1 < β) : (β : ℂ) ≠ 1 := by
  exact_mod_cast hβ.ne'

private lemma one_sub_ne_zero_of_mem_ball {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    1 - t ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at ht
  intro h
  have ht1 : t = 1 := (sub_eq_zero.mp h).symm
  rw [ht1, norm_one] at ht
  exact lt_irrefl (1 : ℝ) ht

private lemma ofReal_sub_ne_zero_of_mem_ball {β : ℝ} (hβ : 1 < β) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (β : ℂ) - t ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hnorm : 1 < ‖(β : ℂ)‖ := one_lt_norm_ofReal hβ
  intro h
  have htβ : t = (β : ℂ) := (sub_eq_zero.mp h).symm
  rw [htβ] at ht
  linarith

private lemma ofReal_sub_one_ne_zero {β : ℝ} (hβ : 1 < β) : (β : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (ne_one_of_one_lt hβ)

/-- Zero characterization of `limitP (β : ℂ)` on `Metric.ball 0 1` for `1 < β`: `limitP`
vanishes at `t` iff `t = ((β - 1 : ℝ) : ℂ)`. -/
theorem limitP_eq_zero_iff {β : ℝ} (hβ : 1 < β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    limitP (β : ℂ) t = 0 ↔ t = ((β - 1 : ℝ) : ℂ) := by
  have h1t : (1 - t)⁻¹ ≠ 0 := inv_ne_zero (one_sub_ne_zero_of_mem_ball ht)
  have hβt : (β : ℂ) - t ≠ 0 := ofReal_sub_ne_zero_of_mem_ball hβ ht
  rw [limitP_def, mul_eq_zero, or_iff_right h1t, div_eq_zero_iff, or_iff_left hβt, sub_eq_zero]
  push_cast
  exact eq_comm

/-- Zero characterization of `limitTildeP (β : ℂ)` on `Metric.ball 0 1` for `1 < β`:
`limitTildeP` vanishes at `t` iff `t = ((β - 1 : ℝ) : ℂ)`. -/
theorem limitTildeP_eq_zero_iff {β : ℝ} (hβ : 1 < β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    limitTildeP (β : ℂ) t = 0 ↔ t = ((β - 1 : ℝ) : ℂ) := by
  have h1t : (1 - t)⁻¹ ≠ 0 := inv_ne_zero (one_sub_ne_zero_of_mem_ball ht)
  have hβ1 : (β : ℂ) - 1 ≠ 0 := ofReal_sub_one_ne_zero hβ
  rw [limitTildeP_def, mul_eq_zero, or_iff_right h1t, div_eq_zero_iff, or_iff_left hβ1, sub_eq_zero]
  push_cast
  exact eq_comm

/-- For `2 ≤ β`, `limitP (β : ℂ)` has no zeros on `Metric.ball 0 1`. -/
theorem limitP_ne_zero_of_two_le {β : ℝ} (hβ : 2 ≤ β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    limitP (β : ℂ) t ≠ 0 := by
  have hβ1 : 1 < β := by linarith
  rw [ne_eq, limitP_eq_zero_iff hβ1 ht]
  rintro rfl
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at ht
  linarith

/-- For `2 ≤ β`, `limitTildeP (β : ℂ)` has no zeros on `Metric.ball 0 1`. -/
theorem limitTildeP_ne_zero_of_two_le {β : ℝ} (hβ : 2 ≤ β) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : limitTildeP (β : ℂ) t ≠ 0 := by
  have hβ1 : 1 < β := by linarith
  rw [ne_eq, limitTildeP_eq_zero_iff hβ1 ht]
  rintro rfl
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at ht
  linarith

/-- For `2 ≤ β` and any `ε > 0`, eventually every eigenvalue of `betaMatrix (β : ℂ) n` lies
within `ε` of the complex unit circle `Metric.sphere 0 1`. -/
theorem forall_mem_roots_betaMatrix_dist_le_of_two_le {β : ℝ} (hβ : 2 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ z ∈ (betaMatrix (β : ℂ) n).charpoly.roots, |‖z‖ - 1| ≤ ε := by
  have hβ1 : 1 < β := by linarith
  have hβnorm : 1 < ‖(β : ℂ)‖ := one_lt_norm_ofReal hβ1
  let δ : ℝ := min ε (1 / 2)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  let K₁ : Set ℂ := Metric.closedBall (0 : ℂ) (1 - δ)
  have hK₁_sub : K₁ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hK₁_ne0 : ∀ᶠ n in Filter.atTop, ∀ z ∈ K₁, (charPolyBeta (β : ℂ) n).eval z ≠ 0 :=
    hurwitz_eventually_ne_zero_of_compact (isCompact_closedBall (0 : ℂ) (1 - δ))
      ((differentiableOn_limitP hβnorm).continuousOn.mono hK₁_sub)
      (tendstoUniformlyOn_charPolyBeta_of_one_lt hβ1 (isCompact_closedBall _ _) hK₁_sub)
      fun z hz ↦ limitP_ne_zero_of_two_le hβ (hK₁_sub hz)
  let K₂ : Set ℂ := Metric.closedBall (0 : ℂ) (1 + ε)⁻¹
  have hK₂_sub : K₂ ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hK₂_ne0 : ∀ᶠ n in Filter.atTop, ∀ w ∈ K₂, (tildeP (β : ℂ) n).eval w ≠ 0 :=
    hurwitz_eventually_ne_zero_of_compact (isCompact_closedBall (0 : ℂ) (1 + ε)⁻¹)
      ((differentiableOn_limitTildeP hβnorm).continuousOn.mono hK₂_sub)
      (tendstoUniformlyOn_tildeP_of_one_lt hβ1 (isCompact_closedBall _ _) hK₂_sub)
      fun w hw ↦ limitTildeP_ne_zero_of_two_le hβ (hK₂_sub hw)
  filter_upwards [hK₁_ne0, hK₂_ne0] with n hn₁ hn₂ z hz
  rw [charpoly_betaMatrix, Polynomial.mem_roots (charPolyBeta_ne_zero (β : ℂ) n),
    Polynomial.IsRoot.def] at hz
  have hlo : 1 - ε ≤ ‖z‖ := by
    by_contra! hlt
    have hmem : z ∈ K₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    exact hn₁ z hmem hz
  have hhi : ‖z‖ ≤ 1 + ε := by
    by_contra! hgt
    have hz_ne0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hmem : z⁻¹ ∈ K₂ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact (inv_le_inv₀ (by linarith) (by linarith)).mpr hgt.le
    have hroot_inv : (tildeP (β : ℂ) n).eval z⁻¹ = 0 :=
      (isRoot_tildeP_iff (ne_one_of_one_lt hβ1) n z⁻¹).mpr
        (by simpa [Polynomial.IsRoot.def, inv_inv] using hz)
    exact hn₂ z⁻¹ hmem hroot_inv
  rw [abs_le]
  constructor <;> linarith

/-- For `2 ≤ β` and any `ε > 0`, eventually `betaMatrix (β : ℂ) n` has zero eigenvalues at
distance greater than `ε` from `Metric.sphere 0 1`. -/
theorem eigenOutlierCount_betaMatrix_eq_zero {β : ℝ} (hβ : 2 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε = 0 := by
  filter_upwards [forall_mem_roots_betaMatrix_dist_le_of_two_le hβ hε] with n hn
  rw [eigenOutlierCount_sphere_zero_one, Multiset.countP_eq_zero]
  intro z hz
  exact not_lt.mpr (hn z hz)

end ZeroClassificationAndTwoLe

/-! ### 2. Derivatives on $B(0, 1)$, Analytic Order $1$, and Derivative Erratum -/

section DerivativesAndErratum

/-- `HasDerivAt` formula for `limitP (β : ℂ)` on `Metric.ball 0 1` when `1 < β`. -/
theorem hasDerivAt_limitP {β : ℝ} (hβ : 1 < β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (limitP (β : ℂ))
      ((((β : ℂ) - t) ^ 2 - ((β : ℂ) - t) - (1 - t)) /
        ((1 - t) ^ 2 * ((β : ℂ) - t) ^ 2)) t := by
  have h1t : 1 - t ≠ 0 := one_sub_ne_zero_of_mem_ball ht
  have hβt : (β : ℂ) - t ≠ 0 := ofReal_sub_ne_zero_of_mem_ball hβ ht
  have hd_sub1 : HasDerivAt (fun x : ℂ ↦ 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℂ)
  have hd_inv1 : HasDerivAt (fun x : ℂ ↦ (1 - x)⁻¹) (- (-1) / (1 - t) ^ 2) t :=
    hd_sub1.inv h1t
  have hd_num : HasDerivAt (fun x : ℂ ↦ (β : ℂ) - 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub ((β : ℂ) - 1)
  have hd_den : HasDerivAt (fun x : ℂ ↦ (β : ℂ) - x) (-1) t :=
    (hasDerivAt_id t).const_sub (β : ℂ)
  have hd_quo := hd_num.fun_div hd_den hβt
  have hd_mul := hd_inv1.fun_mul hd_quo
  have hfun : (fun x : ℂ ↦ (1 - x)⁻¹ * (((β : ℂ) - 1 - x) / ((β : ℂ) - x))) =
      limitP (β : ℂ) := by
    ext x
    rw [limitP_def]
  rw [hfun] at hd_mul
  convert hd_mul using 1
  field_simp [h1t, hβt]
  ring

/-- Exact derivative formula for `limitP (β : ℂ)` on `Metric.ball 0 1` when `1 < β`. -/
theorem deriv_limitP {β : ℝ} (hβ : 1 < β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    deriv (limitP (β : ℂ)) t =
      (((β : ℂ) - t) ^ 2 - ((β : ℂ) - t) - (1 - t)) /
        ((1 - t) ^ 2 * ((β : ℂ) - t) ^ 2) :=
  (hasDerivAt_limitP hβ ht).deriv

/-- `HasDerivAt` formula for `limitTildeP (β : ℂ)` on `Metric.ball 0 1` when `1 < β`. -/
theorem hasDerivAt_limitTildeP {β : ℝ} (hβ : 1 < β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (limitTildeP (β : ℂ)) (((β : ℂ) - 2) / ((1 - t) ^ 2 * ((β : ℂ) - 1))) t := by
  have h1t : 1 - t ≠ 0 := one_sub_ne_zero_of_mem_ball ht
  have hβ1 : (β : ℂ) - 1 ≠ 0 := ofReal_sub_one_ne_zero hβ
  have hd_sub1 : HasDerivAt (fun x : ℂ ↦ 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℂ)
  have hd_inv1 : HasDerivAt (fun x : ℂ ↦ (1 - x)⁻¹) (- (-1) / (1 - t) ^ 2) t :=
    hd_sub1.inv h1t
  have hd_num : HasDerivAt (fun x : ℂ ↦ (β : ℂ) - 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub ((β : ℂ) - 1)
  have hd_quo := hd_num.fun_div (hasDerivAt_const t ((β : ℂ) - 1)) hβ1
  have hd_mul := hd_inv1.fun_mul hd_quo
  have hfun : (fun x : ℂ ↦ (1 - x)⁻¹ * (((β : ℂ) - 1 - x) / ((β : ℂ) - 1))) =
      limitTildeP (β : ℂ) := by
    ext x
    rw [limitTildeP_def]
  rw [hfun] at hd_mul
  convert hd_mul using 1
  field_simp [h1t, hβ1]
  ring

/-- Exact derivative formula for `limitTildeP (β : ℂ)` on `Metric.ball 0 1` when `1 < β`. -/
theorem deriv_limitTildeP {β : ℝ} (hβ : 1 < β) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    deriv (limitTildeP (β : ℂ)) t = ((β : ℂ) - 2) / ((1 - t) ^ 2 * ((β : ℂ) - 1)) :=
  (hasDerivAt_limitTildeP hβ ht).deriv

private lemma sub_one_mem_ball_of_mem_Ioo {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    ((β - 1 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

/-- True derivative of `limitP (β : ℂ)` at `z₀ = β - 1` for `1 < β < 2`: `(β - 2)⁻¹`. -/
theorem deriv_limitP_sub_one {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    deriv (limitP (β : ℂ)) ((β - 1 : ℝ) : ℂ) = ((β : ℂ) - 2)⁻¹ := by
  have hz₀ := sub_one_mem_ball_of_mem_Ioo hβ1 hβ2
  rw [deriv_limitP hβ1 hz₀]
  have hβ2c : (β : ℂ) - 2 ≠ 0 := by
    exact_mod_cast (by linarith : β - 2 ≠ 0)
  push_cast
  have h1 : (β : ℂ) - ((β : ℂ) - 1) = 1 := by ring
  have h2 : 1 - ((β : ℂ) - 1) = -((β : ℂ) - 2) := by ring
  rw [h1, h2]
  field_simp [hβ2c]
  ring

/-- True derivative of `limitTildeP (β : ℂ)` at `z₀ = β - 1` for `1 < β < 2`:
`((β - 2) * (β - 1))⁻¹`. -/
theorem deriv_limitTildeP_sub_one {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    deriv (limitTildeP (β : ℂ)) ((β - 1 : ℝ) : ℂ) = (((β : ℂ) - 2) * ((β : ℂ) - 1))⁻¹ := by
  have hz₀ := sub_one_mem_ball_of_mem_Ioo hβ1 hβ2
  rw [deriv_limitTildeP hβ1 hz₀]
  have hβ1c : (β : ℂ) - 1 ≠ 0 := ofReal_sub_one_ne_zero hβ1
  have hβ2c : (β : ℂ) - 2 ≠ 0 := by
    exact_mod_cast (by linarith : β - 2 ≠ 0)
  push_cast
  have h1 : 1 - ((β : ℂ) - 1) = -((β : ℂ) - 2) := by ring
  rw [h1]
  field_simp [hβ1c, hβ2c]

/-- For `1 < β < 2`, `deriv (limitP (β : ℂ)) ((β - 1 : ℝ) : ℂ) ≠ 0`. -/
theorem deriv_limitP_sub_one_ne_zero {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    deriv (limitP (β : ℂ)) ((β - 1 : ℝ) : ℂ) ≠ 0 := by
  rw [deriv_limitP_sub_one hβ1 hβ2]
  exact inv_ne_zero (by exact_mod_cast (by linarith : β - 2 ≠ 0))

/-- For `1 < β < 2`, `deriv (limitTildeP (β : ℂ)) ((β - 1 : ℝ) : ℂ) ≠ 0`. -/
theorem deriv_limitTildeP_sub_one_ne_zero {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    deriv (limitTildeP (β : ℂ)) ((β - 1 : ℝ) : ℂ) ≠ 0 := by
  rw [deriv_limitTildeP_sub_one hβ1 hβ2]
  exact inv_ne_zero (mul_ne_zero (by exact_mod_cast (by linarith : β - 2 ≠ 0))
    (ofReal_sub_one_ne_zero hβ1))

/-- Refutation of the source evaluation formula for `p'(β - 1)` on `(1, 2)`: the source replaces
`1 - (β - 1)` by `β` instead of `2 - β`, giving `(β - 2) / β^2`, which differs from the true
value `(β - 2)⁻¹` for every `β ∈ (1, 2)`. -/
theorem deriv_limitP_sub_one_ne_source {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    deriv (limitP (β : ℂ)) ((β - 1 : ℝ) : ℂ) ≠ ((β : ℂ) - 2) / (β : ℂ) ^ 2 := by
  rw [deriv_limitP_sub_one hβ1 hβ2]
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast (by linarith : β ≠ 0)
  have hβ2c : (β : ℂ) - 2 ≠ 0 := by exact_mod_cast (by linarith : β - 2 ≠ 0)
  intro heq
  have hmul := congrArg (· * (((β : ℂ) - 2) * (β : ℂ) ^ 2)) heq
  have hsq : (β : ℂ) ^ 2 = ((β : ℂ) - 2) ^ 2 := by
    calc
      (β : ℂ) ^ 2 = ((β : ℂ) - 2)⁻¹ * (((β : ℂ) - 2) * (β : ℂ) ^ 2) := by
          field_simp [hβ2c]
      _ = (((β : ℂ) - 2) / (β : ℂ) ^ 2) * (((β : ℂ) - 2) * (β : ℂ) ^ 2) := hmul
      _ = ((β : ℂ) - 2) ^ 2 := by field_simp [hβ0]
  have h4 : (4 : ℂ) * ((β : ℂ) - 1) = 0 := by
    linear_combination hsq
  have h1 : (β : ℂ) - 1 = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
  exact ofReal_sub_one_ne_zero hβ1 h1

/-- Refutation of the source evaluation formula for `\tilde{p}'(β - 1)` on `(1, 2)`: the source
replaces `1 - (β - 1)` by `β` instead of `2 - β`, giving `(β - 2) / (β^2 (β - 1))`, which differs
from the true value `((β - 2)(β - 1))⁻¹` for every `β ∈ (1, 2)`. -/
theorem deriv_limitTildeP_sub_one_ne_source {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    deriv (limitTildeP (β : ℂ)) ((β - 1 : ℝ) : ℂ) ≠
      ((β : ℂ) - 2) / ((β : ℂ) ^ 2 * ((β : ℂ) - 1)) := by
  rw [deriv_limitTildeP_sub_one hβ1 hβ2]
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast (by linarith : β ≠ 0)
  have hβ1c : (β : ℂ) - 1 ≠ 0 := ofReal_sub_one_ne_zero hβ1
  have hβ2c : (β : ℂ) - 2 ≠ 0 := by exact_mod_cast (by linarith : β - 2 ≠ 0)
  intro heq
  have hmul := congrArg (· * (((β : ℂ) - 2) * ((β : ℂ) - 1) * (β : ℂ) ^ 2)) heq
  have hsq : (β : ℂ) ^ 2 = ((β : ℂ) - 2) ^ 2 := by
    calc
      (β : ℂ) ^ 2
          = (((β : ℂ) - 2) * ((β : ℂ) - 1))⁻¹ *
              (((β : ℂ) - 2) * ((β : ℂ) - 1) * (β : ℂ) ^ 2) := by
            field_simp [hβ1c, hβ2c]
      _ = (((β : ℂ) - 2) / ((β : ℂ) ^ 2 * ((β : ℂ) - 1))) *
            (((β : ℂ) - 2) * ((β : ℂ) - 1) * (β : ℂ) ^ 2) := hmul
      _ = ((β : ℂ) - 2) ^ 2 := by field_simp [hβ0, hβ1c]
  have h4 : (4 : ℂ) * ((β : ℂ) - 1) = 0 := by
    linear_combination hsq
  exact hβ1c ((mul_eq_zero.mp h4).resolve_left (by norm_num))

/-- Concrete evaluation at `β = 3 / 2`: `deriv (limitP (3 / 2 : ℝ)) (1 / 2) = -2`. -/
theorem deriv_limitP_three_halves :
    deriv (limitP ((3 / 2 : ℝ) : ℂ)) (((3 / 2 - 1 : ℝ) : ℂ)) = (-2 : ℂ) := by
  rw [deriv_limitP_sub_one (by norm_num) (by norm_num)]
  push_cast
  norm_num

/-- Concrete erratum witness at `β = 3 / 2`: `-2 ≠ -2 / 9`. -/
theorem deriv_limitP_three_halves_ne_source :
    deriv (limitP ((3 / 2 : ℝ) : ℂ)) (((3 / 2 - 1 : ℝ) : ℂ)) ≠
      (((3 / 2 : ℝ) : ℂ) - 2) / ((3 / 2 : ℝ) : ℂ) ^ 2 ∧
    (((3 / 2 : ℝ) : ℂ) - 2) / ((3 / 2 : ℝ) : ℂ) ^ 2 = (-2 / 9 : ℂ) := by
  refine ⟨deriv_limitP_sub_one_ne_source (by norm_num) (by norm_num), ?_⟩
  push_cast
  norm_num

/-- Concrete evaluation at `β = 3 / 2`: `deriv (limitTildeP (3 / 2 : ℝ)) (1 / 2) = -4`. -/
theorem deriv_limitTildeP_three_halves :
    deriv (limitTildeP ((3 / 2 : ℝ) : ℂ)) (((3 / 2 - 1 : ℝ) : ℂ)) = (-4 : ℂ) := by
  rw [deriv_limitTildeP_sub_one (by norm_num) (by norm_num)]
  push_cast
  norm_num

/-- Concrete erratum witness at `β = 3 / 2`: `-4 ≠ -4 / 9`. -/
theorem deriv_limitTildeP_three_halves_ne_source :
    deriv (limitTildeP ((3 / 2 : ℝ) : ℂ)) (((3 / 2 - 1 : ℝ) : ℂ)) ≠
      (((3 / 2 : ℝ) : ℂ) - 2) / (((3 / 2 : ℝ) : ℂ) ^ 2 * (((3 / 2 : ℝ) : ℂ) - 1)) ∧
    (((3 / 2 : ℝ) : ℂ) - 2) / (((3 / 2 : ℝ) : ℂ) ^ 2 * (((3 / 2 : ℝ) : ℂ) - 1)) =
      (-4 / 9 : ℂ) := by
  refine ⟨deriv_limitTildeP_sub_one_ne_source (by norm_num) (by norm_num), ?_⟩
  push_cast
  norm_num

/-- For `1 < β < 2`, `z₀ = β - 1` is a simple zero of `limitP (β : ℂ)` (`analyticOrderNatAt = 1`).
-/
theorem analyticOrderNatAt_limitP_sub_one {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    analyticOrderNatAt (limitP (β : ℂ)) ((β - 1 : ℝ) : ℂ) = 1 := by
  let z₀ : ℂ := ((β - 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := sub_one_mem_ball_of_mem_Ioo hβ1 hβ2
  have hana : AnalyticAt ℂ (limitP (β : ℂ)) z₀ :=
    ((differentiableOn_limitP (one_lt_norm_ofReal hβ1)).analyticOnNhd isOpen_ball) z₀ hz₀
  have hval : limitP (β : ℂ) z₀ = 0 := (limitP_eq_zero_iff hβ1 hz₀).mpr rfl
  have hord : analyticOrderAt (limitP (β : ℂ)) z₀ = 1 := by
    simpa [hval] using
      (hana.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mpr
        (deriv_limitP_sub_one_ne_zero hβ1 hβ2)
  rw [analyticOrderNatAt, hord]
  rfl

/-- For `1 < β < 2`, `z₀ = β - 1` is a simple zero of `limitTildeP (β : ℂ)`
(`analyticOrderNatAt = 1`). -/
theorem analyticOrderNatAt_limitTildeP_sub_one {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    analyticOrderNatAt (limitTildeP (β : ℂ)) ((β - 1 : ℝ) : ℂ) = 1 := by
  let z₀ : ℂ := ((β - 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := sub_one_mem_ball_of_mem_Ioo hβ1 hβ2
  have hana : AnalyticAt ℂ (limitTildeP (β : ℂ)) z₀ :=
    ((differentiableOn_limitTildeP (one_lt_norm_ofReal hβ1)).analyticOnNhd isOpen_ball) z₀ hz₀
  have hval : limitTildeP (β : ℂ) z₀ = 0 := (limitTildeP_eq_zero_iff hβ1 hz₀).mpr rfl
  have hord : analyticOrderAt (limitTildeP (β : ℂ)) z₀ = 1 := by
    simpa [hval] using
      (hana.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mpr
        (deriv_limitTildeP_sub_one_ne_zero hβ1 hβ2)
  rw [analyticOrderNatAt, hord]
  rfl

end DerivativesAndErratum

/-! ### 3. The Case $1 < \beta < 2$ and Unified Strong Clustering Theorem -/

section OneLtTwo

private lemma analyticOrderNatAt_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun t : ℂ ↦ p.eval t) z = p.rootMultiplicity z := by
  let m : ℕ := p.rootMultiplicity z
  let q : ℂ[X] := p /ₘ (Polynomial.X - Polynomial.C z) ^ m
  have hfac : (Polynomial.X - Polynomial.C z) ^ m * q = p :=
    p.pow_mul_divByMonic_rootMultiplicity_eq z
  have hq0 : q.eval z ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z hp
  have hq_ana : AnalyticAt ℂ (fun t : ℂ ↦ q.eval t) z :=
    (q.differentiable.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  have hp_ana : AnalyticAt ℂ (fun t : ℂ ↦ p.eval t) z :=
    (p.differentiable.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  have hord : analyticOrderAt (fun t : ℂ ↦ p.eval t) z = (m : ℕ∞) := by
    rw [hp_ana.analyticOrderAt_eq_natCast]
    refine ⟨fun t ↦ q.eval t, hq_ana, hq0, Eventually.of_forall fun t ↦ ?_⟩
    have hev := congrArg (Polynomial.eval t) hfac.symm
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, smul_eq_mul] using hev
  rw [analyticOrderNatAt, hord, ENat.toNat_natCast]

private lemma reverse_charpoly_realBetaMatrix_map (β : ℝ) (n : ℕ) :
    (realBetaMatrix β n).charpoly.reverse.map (algebraMap ℝ ℂ) = tildeP (β : ℂ) n := by
  have hdeg : (realBetaMatrix β n).charpoly.natDegree = (charPolyBeta (β : ℂ) n).natDegree := by
    rw [natDegree_charPolyBeta, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [tildeP_eq_reverse, Polynomial.reverse, Polynomial.reverse, ← Polynomial.reflect_map,
    charpoly_realBetaMatrix_map, charpoly_betaMatrix, hdeg]

private lemma real_charpoly_eval_ofReal (β : ℝ) (n : ℕ) (x : ℝ) :
    (((realBetaMatrix β n).charpoly.eval x : ℝ) : ℂ) = (charPolyBeta (β : ℂ) n).eval (x : ℂ) := by
  have hcoe : ∀ r : ℝ, (r : ℂ) = algebraMap ℝ ℂ r := fun _ ↦ rfl
  rw [← charpoly_betaMatrix, ← charpoly_realBetaMatrix_map, Polynomial.eval_map, hcoe, hcoe,
    Polynomial.eval₂_at_apply]

private lemma real_reverse_charpoly_eval_ofReal (β : ℝ) (n : ℕ) (x : ℝ) :
    (((realBetaMatrix β n).charpoly.reverse.eval x : ℝ) : ℂ) = (tildeP (β : ℂ) n).eval (x : ℂ) := by
  have hcoe : ∀ r : ℝ, (r : ℂ) = algebraMap ℝ ℂ r := fun _ ↦ rfl
  rw [← reverse_charpoly_realBetaMatrix_map, Polynomial.eval_map, hcoe, hcoe,
    Polynomial.eval₂_at_apply]

private lemma countP_le_two_of_subset_pair {m : Multiset ℂ} {p : ℂ → Prop} [DecidablePred p]
    {a b : ℂ} (ha : m.count a ≤ 1) (hb : m.count b ≤ 1)
    (hmem : ∀ z ∈ m, p z → z = a ∨ z = b) : m.countP p ≤ 2 := by
  classical
  rw [Multiset.countP_eq_card_filter]
  have hle : m.filter p ≤ ({a} + {b} : Multiset ℂ) := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_filter, Multiset.count_add]
    by_cases hza : z = a
    · subst hza
      split_ifs
      · exact ha.trans (by simp)
      · exact Nat.zero_le _
    · by_cases hzb : z = b
      · subst hzb
        split_ifs
        · exact hb.trans (by simp)
        · exact Nat.zero_le _
      · split_ifs with hpz
        · have hz_not : z ∉ m := fun hzm ↦ by
            rcases hmem z hzm hpz with rfl | rfl
            · exact hza rfl
            · exact hzb rfl
          rw [Multiset.count_eq_zero.mpr hz_not]
          exact Nat.zero_le _
        · exact Nat.zero_le _
  exact (Multiset.card_le_card hle).trans_eq (by simp)

private lemma countP_eq_two_of_pair {m : Multiset ℂ} {p : ℂ → Prop} [DecidablePred p]
    {a b : ℂ} (hab : a ≠ b) (ha : m.count a = 1) (hb : m.count b = 1) (hpa : p a) (hpb : p b)
    (hmem : ∀ z ∈ m, p z → z = a ∨ z = b) : m.countP p = 2 := by
  classical
  rw [Multiset.countP_eq_card_filter]
  have heq : m.filter p = ({a} + {b} : Multiset ℂ) := by
    ext z
    rw [Multiset.count_filter, Multiset.count_add]
    by_cases hza : z = a
    · subst hza
      rw [Multiset.count_singleton, Multiset.count_singleton]
      simp [hpa, ha, hab]
    · by_cases hzb : z = b
      · subst hzb
        rw [Multiset.count_singleton, Multiset.count_singleton]
        simp [hpb, hb, Ne.symm hab]
      · have hc1 : ({a} : Multiset ℂ).count z = 0 := Multiset.count_eq_zero.mpr (by simp [hza])
        have hc2 : ({b} : Multiset ℂ).count z = 0 := Multiset.count_eq_zero.mpr (by simp [hzb])
        rw [hc1, hc2, add_zero]
        split_ifs with hpz
        · refine Multiset.count_eq_zero.mpr fun hzm ↦ ?_
          rcases hmem z hzm hpz with rfl | rfl
          · exact hza rfl
          · exact hzb rfl
        · rfl
  rw [heq]
  simp

/-- For `1 < β < 2`, there exist sequences `lamLow lamHigh : ℕ → ℝ` of eventually simple, real,
strictly positive eigenvalues of `betaMatrix (β : ℂ) n` satisfying `lamLow n < 1 < lamHigh n`,
converging to `β - 1` and `(β - 1)⁻¹` respectively, accounting for all eigenvalues outside every
`ε`-neighborhood of `S^1` for large `n`, and giving `eigenOutlierCount = 2` for `0 < ε < 2 - β`.
-/
theorem exists_two_real_pos_outliers_betaMatrix {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    ∃ lamLow lamHigh : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop, 0 < lamLow n ∧ lamLow n < 1 ∧ 1 < lamHigh n) ∧
      Filter.Tendsto lamLow Filter.atTop (𝓝 (β - 1)) ∧
      Filter.Tendsto lamHigh Filter.atTop (𝓝 (β - 1)⁻¹) ∧
      (∀ᶠ n in Filter.atTop,
        (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamLow n : ℂ) = 1 ∧
        (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamHigh n : ℂ) = 1) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop,
        ∀ z ∈ (betaMatrix (β : ℂ) n).charpoly.roots,
          ε < |‖z‖ - 1| → z = (lamLow n : ℂ) ∨ z = (lamHigh n : ℂ)) ∧
      (∀ ε, 0 < ε → ε < 2 - β → ∀ᶠ n in Filter.atTop,
        eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε = 2) := by
  classical
  have hβnorm : 1 < ‖(β : ℂ)‖ := one_lt_norm_ofReal hβ1
  have hβne1 : (β : ℂ) ≠ 1 := ne_one_of_one_lt hβ1
  let z₀ : ℂ := ((β - 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := sub_one_mem_ball_of_mem_Ioo hβ1 hβ2
  have hnc_P : ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, limitP (β : ℂ) z = 0 := by
    intro h
    have h0 := (limitP_eq_zero_iff hβ1 (Metric.mem_ball_self zero_lt_one)).mp
      (h 0 (Metric.mem_ball_self zero_lt_one))
    have h0r := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.ofReal_re] at h0r
    linarith
  have hnc_T : ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, limitTildeP (β : ℂ) z = 0 := by
    intro h
    have h0 := (limitTildeP_eq_zero_iff hβ1 (Metric.mem_ball_self zero_lt_one)).mp
      (h 0 (Metric.mem_ball_self zero_lt_one))
    have h0r := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.ofReal_re] at h0r
    linarith
  have hdiff_P : ∀ n, DifferentiableOn ℂ (fun t ↦ (charPolyBeta (β : ℂ) n).eval t)
      (Metric.ball 0 1) :=
    fun n ↦ (charPolyBeta (β : ℂ) n).differentiable.differentiableOn
  have hdiff_T : ∀ n, DifferentiableOn ℂ (fun t ↦ (tildeP (β : ℂ) n).eval t)
      (Metric.ball 0 1) :=
    fun n ↦ (tildeP (β : ℂ) n).differentiable.differentiableOn
  have hconv_P : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
      TendstoUniformlyOn (fun n t ↦ (charPolyBeta (β : ℂ) n).eval t) (limitP (β : ℂ))
        Filter.atTop K :=
    fun _ hKc hK ↦ tendstoUniformlyOn_charPolyBeta_of_one_lt hβ1 hKc hK
  have hconv_T : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
      TendstoUniformlyOn (fun n t ↦ (tildeP (β : ℂ) n).eval t) (limitTildeP (β : ℂ))
        Filter.atTop K :=
    fun _ hKc hK ↦ tendstoUniformlyOn_tildeP_of_one_lt hβ1 hKc hK
  obtain ⟨r₁, hr₁, hr₁_sub, huniq₁, hloc₁⟩ := hurwitz_simple_zero_eventually_unique
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hdiff_P (differentiableOn_limitP hβnorm)
    hconv_P hnc_P hz₀ ((limitP_eq_zero_iff hβ1 hz₀).mpr rfl)
    (analyticOrderNatAt_limitP_sub_one hβ1 hβ2)
  obtain ⟨r₂, hr₂, hr₂_sub, huniq₂, hloc₂⟩ := hurwitz_simple_zero_eventually_unique
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hdiff_T
    (differentiableOn_limitTildeP hβnorm) hconv_T hnc_T hz₀
    ((limitTildeP_eq_zero_iff hβ1 hz₀).mpr rfl) (analyticOrderNatAt_limitTildeP_sub_one hβ1 hβ2)
  let r₀ : ℝ := min (min r₁ r₂) (min ((β - 1) / 2) ((2 - β) / 2))
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) (lt_min (by linarith) (by linarith))
  have hr₀_r₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_r₂ : r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_lo : r₀ ≤ (β - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_hi : r₀ ≤ (2 - β) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let δ₁ : ℝ := (β - 1) - r₀ / 2
  let δ₂ : ℝ := (β - 1) + r₀ / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hδ₁_lt : δ₁ < β - 1 := by dsimp only [δ₁]; linarith
  have hδ₂_gt : β - 1 < δ₂ := by dsimp only [δ₂]; linarith
  have hδ₂_lt : δ₂ < 1 := by dsimp only [δ₂]; linarith
  have hδ_le : δ₁ ≤ δ₂ := by linarith
  have hδ₁_ball : (δ₁ : ℂ) ∈ Metric.ball z₀ r₀ := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : (δ₁ : ℂ) - z₀ = (((δ₁ - (β - 1) : ℝ) : ℂ)) := by
      dsimp only [z₀]; push_cast; rfl
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    dsimp only [δ₁]
    linarith
  have hδ₂_ball : (δ₂ : ℂ) ∈ Metric.ball z₀ r₀ := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : (δ₂ : ℂ) - z₀ = (((δ₂ - (β - 1) : ℝ) : ℂ)) := by
      dsimp only [z₀]; push_cast; rfl
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    dsimp only [δ₂]
    linarith
  have hK₀_sub : ({(δ₁ : ℂ), (δ₂ : ℂ)} : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hr₁_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₀_r₁ hδ₁_ball))
    · exact hr₁_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₀_r₁ hδ₂_ball))
  have hK₀c : IsCompact ({(δ₁ : ℂ), (δ₂ : ℂ)} : Set ℂ) :=
    (Set.Finite.insert (δ₁ : ℂ) (Set.finite_singleton (δ₂ : ℂ))).isCompact
  have ht_P := tendstoUniformlyOn_charPolyBeta_of_one_lt hβ1 hK₀c hK₀_sub
  have ht_T := tendstoUniformlyOn_tildeP_of_one_lt hβ1 hK₀c hK₀_sub
  have ht_P₁ : Filter.Tendsto (fun n ↦ (realBetaMatrix β n).charpoly.eval δ₁) Filter.atTop
      (𝓝 ((limitP (β : ℂ) (δ₁ : ℂ)).re)) := by
    have hc := Complex.continuous_re.continuousAt.tendsto.comp
      (ht_P.tendsto_at (by simp : (δ₁ : ℂ) ∈ ({(δ₁ : ℂ), (δ₂ : ℂ)} : Set ℂ)))
    refine hc.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← real_charpoly_eval_ofReal, Complex.ofReal_re]
  have ht_P₂ : Filter.Tendsto (fun n ↦ (realBetaMatrix β n).charpoly.eval δ₂) Filter.atTop
      (𝓝 ((limitP (β : ℂ) (δ₂ : ℂ)).re)) := by
    have hc := Complex.continuous_re.continuousAt.tendsto.comp
      (ht_P.tendsto_at (by simp : (δ₂ : ℂ) ∈ ({(δ₁ : ℂ), (δ₂ : ℂ)} : Set ℂ)))
    refine hc.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← real_charpoly_eval_ofReal, Complex.ofReal_re]
  have ht_T₁ : Filter.Tendsto (fun n ↦ (realBetaMatrix β n).charpoly.reverse.eval δ₁)
      Filter.atTop (𝓝 ((limitTildeP (β : ℂ) (δ₁ : ℂ)).re)) := by
    have hc := Complex.continuous_re.continuousAt.tendsto.comp
      (ht_T.tendsto_at (by simp : (δ₁ : ℂ) ∈ ({(δ₁ : ℂ), (δ₂ : ℂ)} : Set ℂ)))
    refine hc.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← real_reverse_charpoly_eval_ofReal, Complex.ofReal_re]
  have ht_T₂ : Filter.Tendsto (fun n ↦ (realBetaMatrix β n).charpoly.reverse.eval δ₂)
      Filter.atTop (𝓝 ((limitTildeP (β : ℂ) (δ₂ : ℂ)).re)) := by
    have hc := Complex.continuous_re.continuousAt.tendsto.comp
      (ht_T.tendsto_at (by simp : (δ₂ : ℂ) ∈ ({(δ₁ : ℂ), (δ₂ : ℂ)} : Set ℂ)))
    refine hc.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← real_reverse_charpoly_eval_ofReal, Complex.ofReal_re]
  have hlim_P₁ : 0 < (limitP (β : ℂ) (δ₁ : ℂ)).re := by
    have heq : limitP (β : ℂ) (δ₁ : ℂ) = (((1 - δ₁)⁻¹ * ((β - 1 - δ₁) / (β - δ₁)) : ℝ) : ℂ) := by
      rw [limitP_def]; push_cast; rfl
    rw [heq, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (by linarith)) (div_pos (by linarith) (by linarith))
  have hlim_P₂ : (limitP (β : ℂ) (δ₂ : ℂ)).re < 0 := by
    have heq : limitP (β : ℂ) (δ₂ : ℂ) = (((1 - δ₂)⁻¹ * ((β - 1 - δ₂) / (β - δ₂)) : ℝ) : ℂ) := by
      rw [limitP_def]; push_cast; rfl
    rw [heq, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith)) (div_neg_of_neg_of_pos (by linarith)
      (by linarith))
  have hlim_T₁ : 0 < (limitTildeP (β : ℂ) (δ₁ : ℂ)).re := by
    have heq : limitTildeP (β : ℂ) (δ₁ : ℂ) =
        (((1 - δ₁)⁻¹ * ((β - 1 - δ₁) / (β - 1)) : ℝ) : ℂ) := by
      rw [limitTildeP_def]; push_cast; rfl
    rw [heq, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (by linarith)) (div_pos (by linarith) (by linarith))
  have hlim_T₂ : (limitTildeP (β : ℂ) (δ₂ : ℂ)).re < 0 := by
    have heq : limitTildeP (β : ℂ) (δ₂ : ℂ) =
        (((1 - δ₂)⁻¹ * ((β - 1 - δ₂) / (β - 1)) : ℝ) : ℂ) := by
      rw [limitTildeP_def]; push_cast; rfl
    rw [heq, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith)) (div_neg_of_neg_of_pos (by linarith)
      (by linarith))
  have hev_root₁ : ∀ᶠ n in Filter.atTop,
      ∃ x ∈ Set.Icc δ₁ δ₂, (realBetaMatrix β n).charpoly.eval x = 0 := by
    filter_upwards [ht_P₁.eventually (lt_mem_nhds hlim_P₁),
      ht_P₂.eventually (gt_mem_nhds hlim_P₂)] with n hn₁ hn₂
    exact intermediate_value_Icc' hδ_le (realBetaMatrix β n).charpoly.continuous.continuousOn
      ⟨hn₂.le, hn₁.le⟩
  have hev_root₂ : ∀ᶠ n in Filter.atTop,
      ∃ y ∈ Set.Icc δ₁ δ₂, (realBetaMatrix β n).charpoly.reverse.eval y = 0 := by
    filter_upwards [ht_T₁.eventually (lt_mem_nhds hlim_T₁),
      ht_T₂.eventually (gt_mem_nhds hlim_T₂)] with n hn₁ hn₂
    exact intermediate_value_Icc' hδ_le
      (realBetaMatrix β n).charpoly.reverse.continuous.continuousOn ⟨hn₂.le, hn₁.le⟩
  let rLow : ℕ → ℝ := fun n ↦
    if h : ∃ x ∈ Set.Icc δ₁ δ₂, (realBetaMatrix β n).charpoly.eval x = 0 then
      Classical.choose h
    else β - 1
  let rTilde : ℕ → ℝ := fun n ↦
    if h : ∃ y ∈ Set.Icc δ₁ δ₂, (realBetaMatrix β n).charpoly.reverse.eval y = 0 then
      Classical.choose h
    else β - 1
  let lamLow : ℕ → ℝ := rLow
  let lamHigh : ℕ → ℝ := fun n ↦ (rTilde n)⁻¹
  have hrLow_spec : ∀ᶠ n in Filter.atTop,
      rLow n ∈ Set.Icc δ₁ δ₂ ∧ (charPolyBeta (β : ℂ) n).eval (rLow n : ℂ) = 0 ∧
        (rLow n : ℂ) ∈ Metric.ball z₀ r₀ := by
    filter_upwards [hev_root₁] with n hn
    have hmem : rLow n ∈ Set.Icc δ₁ δ₂ := by
      dsimp only [rLow]
      simp only [hn, ↓reduceDIte]
      exact (Classical.choose_spec hn).1
    have heval : (charPolyBeta (β : ℂ) n).eval (rLow n : ℂ) = 0 := by
      rw [← real_charpoly_eval_ofReal]
      have h0 : (realBetaMatrix β n).charpoly.eval (rLow n) = 0 := by
        dsimp only [rLow]
        simp only [hn, ↓reduceDIte]
        exact (Classical.choose_spec hn).2
      rw [h0, Complex.ofReal_zero]
    have hball : (rLow n : ℂ) ∈ Metric.ball z₀ r₀ := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hdiff : ((rLow n : ℝ) : ℂ) - z₀ = (((rLow n - (β - 1) : ℝ) : ℂ)) := by
        dsimp only [z₀]; push_cast; rfl
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have hIcc : δ₁ ≤ rLow n ∧ rLow n ≤ δ₂ := hmem
      dsimp only [δ₁, δ₂] at hIcc
      constructor <;> linarith
    exact ⟨hmem, heval, hball⟩
  have hrTilde_spec : ∀ᶠ n in Filter.atTop,
      rTilde n ∈ Set.Icc δ₁ δ₂ ∧ (tildeP (β : ℂ) n).eval (rTilde n : ℂ) = 0 ∧
        (rTilde n : ℂ) ∈ Metric.ball z₀ r₀ := by
    filter_upwards [hev_root₂] with n hn
    have hmem : rTilde n ∈ Set.Icc δ₁ δ₂ := by
      dsimp only [rTilde]
      simp only [hn, ↓reduceDIte]
      exact (Classical.choose_spec hn).1
    have heval : (tildeP (β : ℂ) n).eval (rTilde n : ℂ) = 0 := by
      rw [← real_reverse_charpoly_eval_ofReal]
      have h0 : (realBetaMatrix β n).charpoly.reverse.eval (rTilde n) = 0 := by
        dsimp only [rTilde]
        simp only [hn, ↓reduceDIte]
        exact (Classical.choose_spec hn).2
      rw [h0, Complex.ofReal_zero]
    have hball : (rTilde n : ℂ) ∈ Metric.ball z₀ r₀ := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hdiff : ((rTilde n : ℝ) : ℂ) - z₀ = (((rTilde n - (β - 1) : ℝ) : ℂ)) := by
        dsimp only [z₀]; push_cast; rfl
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have hIcc : δ₁ ≤ rTilde n ∧ rTilde n ≤ δ₂ := hmem
      dsimp only [δ₁, δ₂] at hIcc
      constructor <;> linarith
    exact ⟨hmem, heval, hball⟩
  have hpos_bounds : ∀ᶠ n in Filter.atTop, 0 < lamLow n ∧ lamLow n < 1 ∧ 1 < lamHigh n := by
    filter_upwards [hrLow_spec, hrTilde_spec] with n ⟨hmem1, _, _⟩ ⟨hmem2, _, _⟩
    have h1a : 0 < lamLow n := lt_of_lt_of_le hδ₁_pos hmem1.1
    have h1b : lamLow n < 1 := lt_of_le_of_lt hmem1.2 hδ₂_lt
    have h2a : 0 < rTilde n := lt_of_lt_of_le hδ₁_pos hmem2.1
    have h2b : rTilde n < 1 := lt_of_le_of_lt hmem2.2 hδ₂_lt
    exact ⟨h1a, h1b, (one_lt_inv₀ h2a).mpr h2b⟩
  have htend_low : Filter.Tendsto lamLow Filter.atTop (𝓝 (β - 1)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let η' : ℝ := min η r₀
    have hη'pos : 0 < η' := lt_min hη hr₀
    have hη'r₁ : η' ≤ r₁ := (min_le_right _ _).trans hr₀_r₁
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hrLow_spec.and ((hloc₁ η' ⟨hη'pos, hη'r₁⟩).and huniq₁))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨_, heval, hball⟩, ⟨z, ⟨hz_r₁, hz_ev, hz_η', _⟩, _⟩, ⟨u, _, hu_uniq⟩⟩ := hN n hn
    have hzeq : (rLow n : ℂ) = z :=
      (hu_uniq (rLow n : ℂ) ⟨Metric.ball_subset_ball hr₀_r₁ hball, heval⟩).trans
        (hu_uniq z ⟨hz_r₁, hz_ev⟩).symm
    rw [Real.dist_eq]
    have hdist : dist (rLow n : ℂ) z₀ < η' := by rwa [hzeq]
    rw [Complex.dist_eq] at hdist
    have hdiff : ((rLow n : ℝ) : ℂ) - z₀ = (((rLow n - (β - 1) : ℝ) : ℂ)) := by
      dsimp only [z₀]; push_cast; rfl
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at hdist
    exact hdist.trans_le (min_le_left _ _)
  have htend_tilde : Filter.Tendsto rTilde Filter.atTop (𝓝 (β - 1)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let η' : ℝ := min η r₀
    have hη'pos : 0 < η' := lt_min hη hr₀
    have hη'r₂ : η' ≤ r₂ := (min_le_right _ _).trans hr₀_r₂
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hrTilde_spec.and ((hloc₂ η' ⟨hη'pos, hη'r₂⟩).and huniq₂))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨_, heval, hball⟩, ⟨w, ⟨hw_r₂, hw_ev, hw_η', _⟩, _⟩, ⟨u, _, hu_uniq⟩⟩ := hN n hn
    have hweq : (rTilde n : ℂ) = w :=
      (hu_uniq (rTilde n : ℂ) ⟨Metric.ball_subset_ball hr₀_r₂ hball, heval⟩).trans
        (hu_uniq w ⟨hw_r₂, hw_ev⟩).symm
    rw [Real.dist_eq]
    have hdist : dist (rTilde n : ℂ) z₀ < η' := by rwa [hweq]
    rw [Complex.dist_eq] at hdist
    have hdiff : ((rTilde n : ℝ) : ℂ) - z₀ = (((rTilde n - (β - 1) : ℝ) : ℂ)) := by
      dsimp only [z₀]; push_cast; rfl
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at hdist
    exact hdist.trans_le (min_le_left _ _)
  have htend_high : Filter.Tendsto lamHigh Filter.atTop (𝓝 (β - 1)⁻¹) :=
    htend_tilde.inv₀ (by linarith : β - 1 ≠ 0)
  have hmult : ∀ᶠ n in Filter.atTop,
      (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamLow n : ℂ) = 1 ∧
      (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamHigh n : ℂ) = 1 := by
    filter_upwards [hrLow_spec, hrTilde_spec, hloc₁ r₀ ⟨hr₀, hr₀_r₁⟩,
      hloc₂ r₀ ⟨hr₀, hr₀_r₂⟩, huniq₁, huniq₂] with n ⟨_, heval₁, hball₁⟩ ⟨_, heval₂, hball₂⟩
        ⟨z, ⟨hz_r₁, hz_ev, _, hz_ord⟩, _⟩ ⟨w, ⟨hw_r₂, hw_ev, _, hw_ord⟩, _⟩
        ⟨u₁, _, hu₁_uniq⟩ ⟨u₂, _, hu₂_uniq⟩
    have hzeq : (rLow n : ℂ) = z :=
      (hu₁_uniq (rLow n : ℂ) ⟨Metric.ball_subset_ball hr₀_r₁ hball₁, heval₁⟩).trans
        (hu₁_uniq z ⟨hz_r₁, hz_ev⟩).symm
    have hweq : (rTilde n : ℂ) = w :=
      (hu₂_uniq (rTilde n : ℂ) ⟨Metric.ball_subset_ball hr₀_r₂ hball₂, heval₂⟩).trans
        (hu₂_uniq w ⟨hw_r₂, hw_ev⟩).symm
    have hm₁ : (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamLow n : ℂ) = 1 := by
      rw [charpoly_betaMatrix,
        ← analyticOrderNatAt_eval_eq_rootMultiplicity (charPolyBeta_ne_zero (β : ℂ) n)]
      dsimp only [lamLow]
      rwa [hzeq]
    have hm₂ : (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamHigh n : ℂ) = 1 := by
      have htil : (tildeP (β : ℂ) n).rootMultiplicity (rTilde n : ℂ) = 1 := by
        rw [← analyticOrderNatAt_eval_eq_rootMultiplicity (tildeP_ne_zero (β : ℂ) n)]
        rwa [hweq]
      rw [charpoly_betaMatrix]
      have hhigh : (lamHigh n : ℂ) = (rTilde n : ℂ)⁻¹ := by
        dsimp only [lamHigh]; push_cast; rfl
      rw [hhigh, ← rootMultiplicity_tildeP hβne1 n (rTilde n : ℂ)]
      exact htil
    exact ⟨hm₁, hm₂⟩
  have huniq_ball₁ : ∀ᶠ n in Filter.atTop,
      ∀ z ∈ Metric.ball z₀ r₀, (charPolyBeta (β : ℂ) n).eval z = 0 → z = (lamLow n : ℂ) := by
    filter_upwards [hrLow_spec, huniq₁] with n ⟨_, heval₁, hball₁⟩ ⟨u, _, hu_uniq⟩ z hz hevz
    have hz_u : z = u := hu_uniq z ⟨Metric.ball_subset_ball hr₀_r₁ hz, hevz⟩
    have hlow_u : (lamLow n : ℂ) = u := hu_uniq (rLow n : ℂ)
      ⟨Metric.ball_subset_ball hr₀_r₁ hball₁, heval₁⟩
    exact hz_u.trans hlow_u.symm
  have huniq_ball₂ : ∀ᶠ n in Filter.atTop,
      ∀ w ∈ Metric.ball z₀ r₀, (tildeP (β : ℂ) n).eval w = 0 → w = (rTilde n : ℂ) := by
    filter_upwards [hrTilde_spec, huniq₂] with n ⟨_, heval₂, hball₂⟩ ⟨u, _, hu_uniq⟩ w hw hevw
    have hw_u : w = u := hu_uniq w ⟨Metric.ball_subset_ball hr₀_r₂ hw, hevw⟩
    have htil_u : (rTilde n : ℂ) = u := hu_uniq (rTilde n : ℂ)
      ⟨Metric.ball_subset_ball hr₀_r₂ hball₂, heval₂⟩
    exact hw_u.trans htil_u.symm
  have houtliers : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ (betaMatrix (β : ℂ) n).charpoly.roots,
        ε < |‖z‖ - 1| → z = (lamLow n : ℂ) ∨ z = (lamHigh n : ℂ) := by
    intro ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδpos : 0 < δ := lt_min hε (by norm_num)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
    let K₁ : Set ℂ := Metric.closedBall (0 : ℂ) (1 - δ) \ Metric.ball z₀ r₀
    have hK₁c : IsCompact K₁ := (isCompact_closedBall (0 : ℂ) (1 - δ)).diff Metric.isOpen_ball
    have hK₁_sub : K₁ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      have hz1 : dist z 0 ≤ 1 - δ := Metric.mem_closedBall.mp hz.1
      rw [Metric.mem_ball, dist_zero_right]
      rw [dist_zero_right] at hz1
      linarith
    have hK₁_ne0 : ∀ᶠ n in Filter.atTop, ∀ z ∈ K₁, (charPolyBeta (β : ℂ) n).eval z ≠ 0 :=
      hurwitz_eventually_ne_zero_of_compact hK₁c
        ((differentiableOn_limitP hβnorm).continuousOn.mono hK₁_sub)
        (tendstoUniformlyOn_charPolyBeta_of_one_lt hβ1 hK₁c hK₁_sub)
        fun z hz h0 ↦ hz.2 (by
          rw [(limitP_eq_zero_iff hβ1 (hK₁_sub hz)).mp h0]
          exact Metric.mem_ball_self hr₀)
    let K₂ : Set ℂ := Metric.closedBall (0 : ℂ) (1 + ε)⁻¹ \ Metric.ball z₀ r₀
    have hK₂c : IsCompact K₂ := (isCompact_closedBall (0 : ℂ) (1 + ε)⁻¹).diff Metric.isOpen_ball
    have hK₂_sub : K₂ ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
      have hw1 : dist w 0 ≤ (1 + ε)⁻¹ := Metric.mem_closedBall.mp hw.1
      rw [Metric.mem_ball, dist_zero_right]
      rw [dist_zero_right] at hw1
      exact hw1.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
    have hK₂_ne0 : ∀ᶠ n in Filter.atTop, ∀ w ∈ K₂, (tildeP (β : ℂ) n).eval w ≠ 0 :=
      hurwitz_eventually_ne_zero_of_compact hK₂c
        ((differentiableOn_limitTildeP hβnorm).continuousOn.mono hK₂_sub)
        (tendstoUniformlyOn_tildeP_of_one_lt hβ1 hK₂c hK₂_sub)
        fun w hw h0 ↦ hw.2 (by
          rw [(limitTildeP_eq_zero_iff hβ1 (hK₂_sub hw)).mp h0]
          exact Metric.mem_ball_self hr₀)
    filter_upwards [hK₁_ne0, hK₂_ne0, huniq_ball₁, huniq_ball₂] with n hn₁ hn₂ hu₁ hu₂ z hz hdist
    rw [charpoly_betaMatrix, Polynomial.mem_roots (charPolyBeta_ne_zero (β : ℂ) n),
      Polynomial.IsRoot.def] at hz
    rcases lt_or_ge ‖z‖ 1 with hlt | hge
    · left
      rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (1 - δ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hz_ball : z ∈ Metric.ball z₀ r₀ := by
        by_contra hz_not
        exact hn₁ z ⟨hz_cb, hz_not⟩ hz
      exact hu₁ z hz_ball hz
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hdist
      have hz_ne0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwinv_cb : z⁻¹ ∈ Metric.closedBall (0 : ℂ) (1 + ε)⁻¹ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
        exact (inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)
      have hroot_inv : (tildeP (β : ℂ) n).eval z⁻¹ = 0 :=
        (isRoot_tildeP_iff hβne1 n z⁻¹).mpr (by simpa [Polynomial.IsRoot.def, inv_inv] using hz)
      have hwinv_ball : z⁻¹ ∈ Metric.ball z₀ r₀ := by
        by_contra hnot
        exact hn₂ z⁻¹ ⟨hwinv_cb, hnot⟩ hroot_inv
      have hweq : z⁻¹ = (rTilde n : ℂ) := hu₂ z⁻¹ hwinv_ball hroot_inv
      have hz_eq := congrArg Inv.inv hweq
      rw [inv_inv] at hz_eq
      rw [hz_eq]
      dsimp only [lamHigh]
      push_cast
      rfl
  have hexact_two : ∀ ε, 0 < ε → ε < 2 - β → ∀ᶠ n in Filter.atTop,
      eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε = 2 := by
    intro ε hε hε2
    have hlow_lim : ∀ᶠ n in Filter.atTop, lamLow n < 1 - ε :=
      htend_low.eventually (gt_mem_nhds (by linarith))
    have hhigh_gap : 1 + ε < (β - 1)⁻¹ := by
      have h1 : 1 - (β - 1) = 2 - β := by ring
      have hpos : 0 < β - 1 := by linarith
      have hlt1 : β - 1 < 1 := by linarith
      have hbig : 2 - β < (2 - β) / (β - 1) := lt_div_iff₀ hpos |>.mpr (by nlinarith)
      have heq : (β - 1)⁻¹ - 1 = (2 - β) / (β - 1) := by
        field_simp [hpos.ne']
        ring
      linarith
    have hhigh_lim : ∀ᶠ n in Filter.atTop, 1 + ε < lamHigh n :=
      htend_high.eventually (lt_mem_nhds hhigh_gap)
    filter_upwards [hpos_bounds, hmult, houtliers ε hε, hlow_lim, hhigh_lim] with
        n ⟨hlo0, hlo1, hhi1⟩ ⟨hm1, hm2⟩ hout hlow_lt hhigh_gt
    have hab : (lamLow n : ℂ) ≠ (lamHigh n : ℂ) := by
      exact_mod_cast (hlo1.trans hhi1).ne
    have hcnt1 : (betaMatrix (β : ℂ) n).charpoly.roots.count (lamLow n : ℂ) = 1 := by
      rw [Polynomial.count_roots, hm1]
    have hcnt2 : (betaMatrix (β : ℂ) n).charpoly.roots.count (lamHigh n : ℂ) = 1 := by
      rw [Polynomial.count_roots, hm2]
    have hp1 : ε < |‖(lamLow n : ℂ)‖ - 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlo0, abs_of_neg (by linarith)]
      linarith
    have hp2 : ε < |‖(lamHigh n : ℂ)‖ - 1| := by
      have hhi0 : 0 < lamHigh n := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhi0, abs_of_nonneg (by linarith)]
      linarith
    rw [eigenOutlierCount_sphere_zero_one]
    exact countP_eq_two_of_pair hab hcnt1 hcnt2 hp1 hp2 hout
  exact ⟨lamLow, lamHigh, hpos_bounds, htend_low, htend_high, hmult, houtliers, hexact_two⟩

/-- For `1 < β < 2` and any `ε > 0`, eventually `betaMatrix (β : ℂ) n` has at most two
eigenvalues at distance greater than `ε` from `Metric.sphere 0 1`. -/
theorem eigenOutlierCount_betaMatrix_le_two {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε ≤ 2 := by
  obtain ⟨lamLow, lamHigh, _, _, _, hmult, houtliers, _⟩ :=
    exists_two_real_pos_outliers_betaMatrix hβ1 hβ2
  filter_upwards [hmult, houtliers ε hε] with n ⟨hm1, hm2⟩ hout
  have hcnt1 : (betaMatrix (β : ℂ) n).charpoly.roots.count (lamLow n : ℂ) ≤ 1 := by
    rw [Polynomial.count_roots, hm1]
  have hcnt2 : (betaMatrix (β : ℂ) n).charpoly.roots.count (lamHigh n : ℂ) ≤ 1 := by
    rw [Polynomial.count_roots, hm2]
  rw [eigenOutlierCount_sphere_zero_one]
  exact countP_le_two_of_subset_pair hcnt1 hcnt2 hout

/-- Main unified strong clustering theorem: for every `β > 1`, the matrix-sequence
`betaMatrix (β : ℂ)` is strongly eigenvalue-clustered at the complex unit circle
`Metric.sphere 0 1`. -/
theorem isStronglyClustered_betaMatrix {β : ℝ} (hβ : 1 < β) :
    IsStronglyClustered (betaMatrix (β : ℂ)) (Metric.sphere (0 : ℂ) 1) := by
  rw [isStronglyClustered_iff_eventually_le]
  intro ε hε
  rcases le_or_gt 2 β with hge | hlt
  · refine ⟨0, ?_⟩
    filter_upwards [eigenOutlierCount_betaMatrix_eq_zero hge hε] with n hn
    exact hn.le
  · exact ⟨2, eigenOutlierCount_betaMatrix_le_two hβ hlt hε⟩

/-- Complete statement of strong eigenvalue clustering and outlier behavior for
`betaMatrix (β : ℂ)` when `1 < β`: strong clustering at `S^1`, eventual zero outliers for `2 ≤ β`,
and exact two real positive simple outliers converging to `β - 1` and `(β - 1)⁻¹` for
`1 < β < 2`. -/
theorem thm_strong_cluster {β : ℝ} (hβ : 1 < β) :
    IsStronglyClustered (betaMatrix (β : ℂ)) (Metric.sphere (0 : ℂ) 1) ∧
    (2 ≤ β → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in Filter.atTop,
      eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε = 0) ∧
    (β < 2 → ∃ lamLow lamHigh : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop, 0 < lamLow n ∧ lamLow n < 1 ∧ 1 < lamHigh n) ∧
      Filter.Tendsto lamLow Filter.atTop (𝓝 (β - 1)) ∧
      Filter.Tendsto lamHigh Filter.atTop (𝓝 (β - 1)⁻¹) ∧
      (∀ᶠ n in Filter.atTop,
        (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamLow n : ℂ) = 1 ∧
        (betaMatrix (β : ℂ) n).charpoly.rootMultiplicity (lamHigh n : ℂ) = 1) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop,
        ∀ z ∈ (betaMatrix (β : ℂ) n).charpoly.roots,
          ε < |‖z‖ - 1| → z = (lamLow n : ℂ) ∨ z = (lamHigh n : ℂ)) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop,
        eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε ≤ 2) ∧
      (∀ ε, 0 < ε → ε < 2 - β → ∀ᶠ n in Filter.atTop,
        eigenOutlierCount (betaMatrix (β : ℂ) n) (Metric.sphere (0 : ℂ) 1) ε = 2)) := by
  refine ⟨isStronglyClustered_betaMatrix hβ, ?_, ?_⟩
  · intro hge ε hε
    exact eigenOutlierCount_betaMatrix_eq_zero hge hε
  · intro hlt
    obtain ⟨lamLow, lamHigh, hpos, ht1, ht2, hm, hout, h2⟩ :=
      exists_two_real_pos_outliers_betaMatrix hβ hlt
    exact ⟨lamLow, lamHigh, hpos, ht1, ht2, hm, hout,
      fun ε hε ↦ eigenOutlierCount_betaMatrix_le_two hβ hlt hε, h2⟩

end OneLtTwo

end Papers.arxiv_2311_12568
