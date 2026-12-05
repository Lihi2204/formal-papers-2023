module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binxu Wang, John J. Vastola, "The Hidden
   Linear Structure in Score-Based Models and its Application", arXiv:2311.10892 (v1),
   https://arxiv.org/abs/2311.10892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10892.Defs
public import Papers.arxiv_2311_10892.HighNoiseAsymptotics

/-!
# Appendix A.6 Third-Moment Expansion Counterexamples

Formalizes the discrepancy in the alternative high-noise point-cloud score expansion
(`neurips_2023.tex`, Appendix A.6, Eqs. 1017 and 1024), where
distributing `1 / (N σ^2)` omits the `1 / N` factor on the third-moment term, together with an
explicit 3-point counterexample in `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `Papers.arxiv_2311_10892.linearized_thirdMoment_missing_card_factor`: exact difference
  `-((N - 1) / (2 σ^4)) • γ` between the printed Eq. 1024 formula and `pointCloudScoreApprox`.
* `Papers.arxiv_2311_10892.errataThreePointCloud`: explicit 3-point cloud `{-1, -1, 2}` in
  `EuclideanSpace ℝ (Fin 1)` with zero mean and nonzero third central moment.
* `Papers.arxiv_2311_10892.errata_eq1024_threePoint_counterexample` and
  `errata_eq1024_threePoint_tendsto`: disproof of the unscaled third-moment coefficient in Eq. 1024.

## Source correspondence

* Compiled source: `neurips_2023.tex` (`arXiv:2311.10892v1`).
* Section 7.6 (Appendix A.6, Eqs. 1017 and 1024).

## Formalization notes

* Documents and disproves the unscaled third-moment sum in Eqs. 1017 and 1024 (where the factor
  `1 / N` is omitted when distributing `1 / (N σ^2)`).
-/

public section

namespace Papers.arxiv_2311_10892

open scoped Matrix InnerProductSpace

/-- Exact discrepancy between the Eq. 1024 formula (without `1 / N` on the third-moment sum)
and the corrected second-order point-cloud score approximation `pointCloudScoreApprox`. -/
theorem linearized_thirdMoment_missing_card_factor
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    ((1 / σ ^ 2) • (empiricalMean y - x) +
      (1 / σ ^ 4) • (empiricalCov y).toEuclideanLin (x - empiricalMean y) -
      (1 / (2 * σ ^ 4)) •
        ∑ i : κ, ‖empiricalMean y - y i‖ ^ 2 • (y i - empiricalMean y)) -
    pointCloudScoreApprox y σ x =
      (-((Fintype.card κ : ℝ) - 1) / (2 * σ ^ 4)) • empiricalThirdMoment y := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum :
      ∑ i : κ, ‖empiricalMean y - y i‖ ^ 2 • (y i - empiricalMean y) =
        (Fintype.card κ : ℝ) • empiricalThirdMoment y := by
    rw [empiricalThirdMoment_def, smul_smul, mul_one_div_cancel hcard, one_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev]
  rw [hsum, pointCloudScoreApprox_apply]
  module

/-- Explicit 3-point dataset `{-1, -1, 2}` in `EuclideanSpace ℝ (Fin 1)` with mean `0` and
nonzero third central moment. -/
def errataThreePointCloud : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  | 1 => WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  | 2 => WithLp.toLp 2 (fun _ ↦ (2 : ℝ))

lemma errataThreePointCloud_def :
    errataThreePointCloud = fun i : Fin 3 ↦
      match i with
      | 0 => WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
      | 1 => WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
      | 2 => WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
  ext i; fin_cases i <;> rfl

private lemma norm_toLp_fin1_sq (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [sq]

/-- The empirical mean of `errataThreePointCloud` is `0`. -/
theorem errata_eq1024_threePoint_mean :
    empiricalMean errataThreePointCloud = 0 := by
  ext j; fin_cases j
  simp only [empiricalMean_def, Fin.sum_univ_three, errataThreePointCloud, WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
  norm_num

/-- The empirical third central moment of `errataThreePointCloud` is
`WithLp.toLp 2 (fun _ ↦ 2)`. -/
theorem errata_eq1024_threePoint_thirdMoment :
    empiricalThirdMoment errataThreePointCloud = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
  ext j; fin_cases j
  simp only [empiricalThirdMoment_def, errata_eq1024_threePoint_mean, sub_zero,
    Fintype.card_fin, Fin.sum_univ_three, errataThreePointCloud, norm_toLp_fin1_sq,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  norm_num

/-- At `σ = 1` and `x = 0`, the printed Eq. 1024 formula evaluates to `-3` whereas the true
second-order approximation `pointCloudScoreApprox` evaluates to `-1`. -/
theorem errata_eq1024_threePoint_counterexample :
    ((1 / (1 : ℝ) ^ 2) • (empiricalMean errataThreePointCloud - 0) +
      (1 / (1 : ℝ) ^ 4) •
        (empiricalCov errataThreePointCloud).toEuclideanLin
          (0 - empiricalMean errataThreePointCloud) -
      (1 / (2 * (1 : ℝ) ^ 4)) •
        ∑ i : Fin 3,
          ‖empiricalMean errataThreePointCloud - errataThreePointCloud i‖ ^ 2 •
            (errataThreePointCloud i - empiricalMean errataThreePointCloud)) ≠
    pointCloudScoreApprox errataThreePointCloud 1 0 := by
  have hdiff := linearized_thirdMoment_missing_card_factor errataThreePointCloud 1 0
  rw [errata_eq1024_threePoint_thirdMoment, Fintype.card_fin] at hdiff
  intro heq
  rw [heq, sub_self] at hdiff
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hdiff
  simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h0
  norm_num at h0

/-- Asymptotically as `σ → ∞`, `(σ ^ 4) • pointCloudScore errataThreePointCloud σ 0` converges to
`WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))`, confirming the `-1 / (2 σ^4) γ` coefficient rather than `-3`. -/
theorem errata_eq1024_threePoint_tendsto :
    Filter.Tendsto
      (fun σ : ℝ ↦ (σ ^ 4) • pointCloudScore errataThreePointCloud σ 0)
      Filter.atTop
      (nhds (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)))) := by
  have happrox : ∀ {σ : ℝ}, σ ≠ 0 →
      (σ ^ 4) • pointCloudScoreApprox errataThreePointCloud σ 0 =
        WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) := by
    intro σ hσ
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hσ4 : σ ^ 4 ≠ 0 := pow_ne_zero 4 hσ
    rw [pointCloudScoreApprox_apply, errata_eq1024_threePoint_mean, sub_zero,
      map_zero, smul_zero, smul_zero, add_zero, zero_sub, errata_eq1024_threePoint_thirdMoment]
    ext j; fin_cases j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp [hσ2, hσ4]
  obtain ⟨σ₀, hσ₀_pos, C, _, hbound⟩ :=
    pointCloudScore_sub_secondOrder_bound errataThreePointCloud 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv_sq : Filter.Tendsto (fun σ : ℝ ↦ σ⁻¹ * σ⁻¹) Filter.atTop (nhds (0 * 0)) :=
    tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero
  have hlim0 : Filter.Tendsto (fun σ : ℝ ↦ C * (σ⁻¹ * σ⁻¹)) Filter.atTop (nhds (C * (0 * 0))) :=
    hinv_sq.const_mul C
  have hlim : Filter.Tendsto (fun σ : ℝ ↦ C / σ ^ 2) Filter.atTop (nhds 0) := by
    have heq : (fun σ : ℝ ↦ C / σ ^ 2) = fun σ : ℝ ↦ C * (σ⁻¹ * σ⁻¹) := by
      ext σ; rw [sq, div_eq_mul_inv, mul_inv]
    rw [heq]
    simpa only [mul_zero] using hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (max σ₀ 1)] with σ hσ
  have hσ_ge_σ₀ : σ₀ ≤ σ := (le_max_left _ _).trans hσ
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hσ)
  have hσ4_nn : 0 ≤ σ ^ 4 := pow_nonneg hσ_pos.le 4
  rw [← happrox hσ_pos.ne', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ4_nn]
  refine (mul_le_mul_of_nonneg_left (hbound hσ_ge_σ₀) hσ4_nn).trans_eq ?_
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  field_simp [hσ_ne]

end Papers.arxiv_2311_10892

end
