module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.CdfToPdf
public import Papers.arxiv_2305_07434.DifferenceChiSquaresContour

/-!
# Difference of Linear Combinations of Chi-Squared Variables (`Theorem:diff`, `§4`)

Completes Section 4 (`Theorem:diff`) of `arXiv:2305.07434v1`
(`Univariate_integral_reduced.tex:1334-1370, 1771-1804`) on top of
`DifferenceChiSquaresContour` and `CdfToPdf`, re-exporting all Section 4 density, Bromwich,
and contour-reduction results together with:

* The repaired cumulative distribution identity `chiSquaredDiffMeasure_Iic_eq_pdf` for `z ≥ 0`
  and `0 < θ₀ < θ₂ j`.
* Concrete standing-hypothesis disproofs `diff_tail_printed_L1363_disproof`,
  `diff_cdf_printed_L1793_disproof`, and `theorem_three_z_zero_deg_two_disproof` refuting the
  printed `L1363` right-tail formula, the printed `L1793` CDF formula, and Theorem 3's
  unconstrained `z ≥ 0` density contour formula at `z = 0` when `∑ n₁ + ∑ n₂ = 2`.

## Main declarations

* `Papers.«arxiv-2305.07434».chiSquaredDiffMeasure_Iic_eq_pdf`
* `Papers.«arxiv-2305.07434».diff_tail_printed_L1363_disproof`
* `Papers.«arxiv-2305.07434».diff_cdf_printed_L1793_disproof`
* `Papers.«arxiv-2305.07434».theorem_three_z_zero_deg_two_disproof`

## Source correspondence

* `Univariate_integral_reduced.tex:1348-1370` (`Theorem:diff`) and Appendix
  `Univariate_integral_reduced.tex:1771-1804`.

## Formalization notes

* `Univariate_integral_reduced.tex:1352` states the contour-integral PDF formula at `z ≥ 0`
  without restricting degrees. When `p = p' = 1` and `n₁ = n₂ = ![1]` (`∑ n₁ + ∑ n₂ = 2`),
  both the convolution integral on `(0, ∞)` and the unbounded branch-cut jump diverge at
  `z = 0`, refuting the unconstrained formula (`theorem_three_z_zero_deg_two_disproof`).
* `Univariate_integral_reduced.tex:1363` prints the right tail `P(X - Y > z ≥ 0)` instead of
  the CDF `P(X - Y ≤ z)`, omits the `(n_i / 2)` and `(n'_i / 2)` exponents on the square-root
  ratio factors, and negates the exponents of the noncentral `exp` factors.
* `Univariate_integral_reduced.tex:1793` prints `P(Z < z)` (`= P(Z ≤ z)`), which corrects the
  tail direction, but retains both the missing `n_i / 2`, `n'_i / 2` exponents and the negated
  noncentral `exp` exponents. Both printed formulas are refuted below.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_07434

/-! ### 1. Repaired CDF/Tail Identity (`L1363`, `L1793`) and Disproofs -/

section DiffCdfAndDisproofs

private lemma chiSquaredDiffMeasure_Iic_lintegral {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    (z : ℝ) :
    let l₁ : ι → ℝ≥0 :=
      fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩
    let l₂ : κ → ℝ≥0 :=
      fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩
    chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂ (Iic z) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) *
        chiSquaredLinCombMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ (Iic (z + y)) := by
  intro l₁ l₂
  let μ₁ := chiSquaredLinCombMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁
  let μ₂ := chiSquaredLinCombMeasure θ₂ (fun j ↦ (n₂ j : ℝ)) l₂
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₁ (fun i ↦ Nat.cast_nonneg _) _
  have : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₂ (fun j ↦ Nat.cast_nonneg _) _
  have hμ₂ : μ₂ = volume.withDensity fun y ↦ ENNReal.ofReal (chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) :=
    chiSquaredLinCombMeasure_eq_withDensity hθ₂ hn₂ γ₂
  have hm_sub : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2 := measurable_fst.sub measurable_snd
  rw [chiSquaredDiffMeasure_def, Measure.map_apply hm_sub measurableSet_Iic,
    ← lintegral_indicator_one (measurableSet_Iic.preimage hm_sub)]
  change ∫⁻ p : ℝ × ℝ,
    ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Iic z).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μ₁.prod μ₂) = _
  rw [lintegral_prod_symm _
    (measurable_const.indicator (measurableSet_Iic.preimage hm_sub)).aemeasurable]
  have hinner : ∀ y : ℝ,
      (∫⁻ x : ℝ,
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Iic z).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ₁) =
        μ₁ (Iic (z + y)) := fun y ↦ by
    have heq : (fun x : ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Iic z).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))
          (x, y)) = (Iic (z + y)).indicator 1 := funext fun x ↦ by
      by_cases hx : x ≤ z + y
      · simp [mem_Iic, hx, show x - y ≤ z by linarith]
      · simp [mem_Iic, hx, show ¬(x - y ≤ z) by linarith]
    rw [heq, lintegral_indicator_one measurableSet_Iic]
  simp_rw [hinner]
  have hm_out : Measurable fun y : ℝ ↦ μ₁ (Iic (z + y)) := by
    have hm_set : Measurable (Function.uncurry fun x y : ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Iic z).indicator
          (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (x, y)) :=
      measurable_const.indicator (measurableSet_Iic.preimage hm_sub)
    have hm_int : Measurable fun y : ℝ ↦ ∫⁻ x : ℝ,
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Iic z).indicator
          (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ₁ :=
      Measurable.lintegral_prod_left hm_set
    simpa [hinner] using hm_int
  change ∫⁻ y : ℝ, μ₁ (Iic (z + y)) ∂μ₂ = _
  rw [hμ₂, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).ennreal_ofReal.aemeasurable hm_out.aemeasurable,
    ← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (by simp),
    (setLIntegral_eq_zero_iff' measurableSet_Iic
      ((measurable_chiSquaredLinCombPDFReal θ₂ n₂ γ₂).ennreal_ofReal.mul
        hm_out).aemeasurable.restrict).mpr
      (Filter.Eventually.of_forall fun y hy ↦ by
        simp [chiSquaredLinCombPDFReal_of_nonpos θ₂ n₂ γ₂ hy]),
    zero_add]
  rfl

/-- **Theorem 3 (`Theorem:diff`), repaired CDF identity (`L1363`, `L1793`)**:
for `z ≥ 0`, `0 < θ₀`, and `∀ j, θ₀ < θ₂ j`, expresses `P(X - Y ≤ z)` in terms of the augmented
difference density `f_{Z̃}(z)` with exact `(n_i / 2)`, `(n'_j / 2)` exponents and exact noncentral
exponential signs. -/
theorem chiSquaredDiffMeasure_Iic_eq_pdf {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) {n₁ : ι → ℕ} (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : ι → ℝ)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    {θ₀ z : ℝ} (hθ₀ : 0 < θ₀) (hθ₂₀ : ∀ j : κ, θ₀ < θ₂ j) (hz : 0 ≤ z) :
    (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ))
        (fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩)
        θ₂ (fun j ↦ (n₂ j : ℝ))
        (fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩)
        (Iic z)).toReal =
      (Real.exp (θ₀ * z) / θ₀) *
        chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
          (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
        (∏ i : ι, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
        (∏ j : κ, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
        Real.exp ((∑ i : ι, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
          (∑ j : κ, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)))) := by
  let l₁ : ι → ℝ≥0 :=
    fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩
  let l₂ : κ → ℝ≥0 :=
    fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩
  let μ₁ := chiSquaredLinCombMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₁ (fun i ↦ Nat.cast_nonneg _) _
  have hθ₁' : ∀ k : Fin 1 ⊕ ι, 0 < cdfAugTheta θ₀ θ₁ k := by
    rintro (_ | i)
    · simp [cdfAugTheta_def, hθ₀]
    · simp [cdfAugTheta_def, add_pos (hθ₁ i) hθ₀]
  have hn₁' : ∀ k : Fin 1 ⊕ ι, 0 < cdfAugDeg n₁ k := fun k ↦ by
    rcases k with _ | i <;> simp [cdfAugDeg_def, hn₁]
  have hθ₂' : ∀ j : κ, 0 < θ₂ j - θ₀ := fun j ↦ sub_pos.mpr (hθ₂₀ j)
  let C_tot : ℝ := (Real.exp (θ₀ * z) / θ₀) *
    (∏ i : ι, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
    (∏ j : κ, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
    Real.exp ((∑ i : ι, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
      (∑ j : κ, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j))))
  have hC_pos : 0 < C_tot := mul_pos (mul_pos (mul_pos (div_pos (Real.exp_pos _) hθ₀)
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (div_pos (hθ₁ i) (add_pos (hθ₁ i) hθ₀)) _))
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (div_pos (hθ₂ j) (hθ₂' j)) _))
    (Real.exp_pos _)
  have hcongr : ∀ y ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) * μ₁ (Iic (z + y)) =
        ENNReal.ofReal C_tot * ENNReal.ofReal (chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁)
          (cdfAugDeg n₁) (cdfAugGamma γ₁) (z + y) *
          chiSquaredLinCombPDFReal (fun j ↦ θ₂ j - θ₀) n₂ γ₂ y) := fun y hy ↦ by
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hzy : 0 < z + y := by linarith
    have hne : μ₁ (Iic (z + y)) ≠ ⊤ := measure_ne_top μ₁ _
    have hc1 := chiSquaredLinCombMeasure_Iic_eq_pdf hθ₁ hn₁ γ₁ hθ₀ hzy
    have hshift := chiSquaredLinCombPDFReal_shift_theta hθ₂' hn₂ γ₂ hθ₀ hy0
    have hθ₂_eq : (fun j : κ ↦ (θ₂ j - θ₀) + θ₀) = θ₂ := funext fun j ↦ sub_add_cancel _ _
    rw [hθ₂_eq] at hshift
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (chiSquaredLinCombPDFReal_nonneg _ _ _ _),
      ← ENNReal.ofReal_mul hC_pos.le]
    congr 1
    rw [hc1]
    have hprod_eq : (∏ j : κ, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) =
        ∏ j : κ, (((θ₂ j - θ₀) + θ₀) / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [sub_add_cancel]
    have hexp_1 : ∑ i : ι, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i)) =
        -∑ i : ι, γ₁ i ^ 2 * θ₀ / (4 * θ₁ i * (θ₁ i + θ₀)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : θ₁ i ≠ 0 := (hθ₁ i).ne'
      have h2 : θ₁ i + θ₀ ≠ 0 := (add_pos (hθ₁ i) hθ₀).ne'
      field_simp [h1, h2]; ring
    have hexp_2 : ∑ j : κ, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)) =
        ∑ j : κ, γ₂ j ^ 2 * θ₀ / (4 * (θ₂ j - θ₀) * ((θ₂ j - θ₀) + θ₀)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : θ₂ j - θ₀ ≠ 0 := (hθ₂' j).ne'
      have h2 : θ₂ j ≠ 0 := (hθ₂ j).ne'
      rw [sub_add_cancel]; field_simp [h1, h2]; ring
    have hexp_zy : Real.exp ((z + y) * θ₀) = Real.exp (θ₀ * z) * Real.exp (θ₀ * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_split : Real.exp ((∑ i : ι, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) -
          γ₁ i ^ 2 / (4 * θ₁ i))) +
        ∑ j : κ, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j))) =
        Real.exp (-∑ i : ι, γ₁ i ^ 2 * θ₀ / (4 * θ₁ i * (θ₁ i + θ₀))) *
          Real.exp (∑ j : κ, γ₂ j ^ 2 * θ₀ / (4 * (θ₂ j - θ₀) * ((θ₂ j - θ₀) + θ₀))) := by
      rw [← Real.exp_add, hexp_1, hexp_2]
    calc chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y *
          (chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
              (z + y) *
            (Real.exp ((z + y) * θ₀) / θ₀) *
            (∏ i : ι, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
            Real.exp (-∑ i : ι, γ₁ i ^ 2 * θ₀ / (4 * θ₁ i * (θ₁ i + θ₀))))
        = (Real.exp (θ₀ * z) / θ₀) *
            (∏ i : ι, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
            Real.exp (-∑ i : ι, γ₁ i ^ 2 * θ₀ / (4 * θ₁ i * (θ₁ i + θ₀))) *
            chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
              (z + y) *
            (Real.exp (θ₀ * y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) := by
          rw [hexp_zy]; ring
      _ = C_tot * (chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁)
            (cdfAugGamma γ₁) (z + y) *
            chiSquaredLinCombPDFReal (fun j ↦ θ₂ j - θ₀) n₂ γ₂ y) := by
          rw [hshift]; dsimp only [C_tot]; rw [hexp_split, hprod_eq]; ring
  have hdeg : 2 < (∑ k : Fin 1 ⊕ ι, cdfAugDeg n₁ k) + ∑ j : κ, n₂ j := by
    let j₀ := Classical.arbitrary κ
    have h1 : 2 ≤ ∑ k : Fin 1 ⊕ ι, cdfAugDeg n₁ k := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      simp only [cdfAugDeg_def, Sum.elim_inl, Sum.elim_inr]
      omega
    have h2 : 1 ≤ ∑ j : κ, n₂ j := le_trans (hn₂ j₀)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
    omega
  obtain ⟨B, hB_int, hB_bd⟩ := integrableOn_conv_dom_nonneg hθ₁' hn₁' (cdfAugGamma γ₁)
    hθ₂' hn₂ γ₂ hdeg
  have hint_prod : IntegrableOn (fun y : ℝ ↦
      chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁) (z + y) *
        chiSquaredLinCombPDFReal (fun j ↦ θ₂ j - θ₀) n₂ γ₂ y) (Ioi 0) :=
    hB_int.mono' (((measurable_conv_integrand (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
      (fun j ↦ θ₂ j - θ₀) n₂ γ₂).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hB_bd z hz y hy)
  have hlint := chiSquaredDiffMeasure_Iic_lintegral hθ₁ n₁ γ₁ hθ₂ hn₂ γ₂ z
  change chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂ (Iic z) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) * μ₁ (Iic (z + y))
    at hlint
  have hm_prod : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁)
        (cdfAugGamma γ₁) (z + y) *
        chiSquaredLinCombPDFReal (fun j ↦ θ₂ j - θ₀) n₂ γ₂ y)) :=
    ((measurable_conv_integrand (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
      (fun j ↦ θ₂ j - θ₀) n₂ γ₂).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ hm_prod,
    ← ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall fun y ↦
      mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
        (chiSquaredLinCombPDFReal_nonneg _ _ _ _)),
    ← ENNReal.ofReal_mul hC_pos.le] at hlint
  rw [hlint, ENNReal.toReal_ofReal (mul_nonneg hC_pos.le (setIntegral_nonneg measurableSet_Ioi
    fun y _ ↦ mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
      (chiSquaredLinCombPDFReal_nonneg _ _ _ _))),
    ← show chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
        (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z =
      ∫ y in Ioi (0 : ℝ),
        chiSquaredLinCombPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁) (z + y) *
          chiSquaredLinCombPDFReal (fun j ↦ θ₂ j - θ₀) n₂ γ₂ y by
      rw [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz)]]
  dsimp only [C_tot]; ring

private lemma diff_fin1_exp_cdf_zero :
    let θ₁ : Fin 1 → ℝ := ![1]
    let n₁ : Fin 1 → ℕ := ![2]
    let γ₁ : Fin 1 → ℝ := 0
    let θ₂ : Fin 1 → ℝ := ![2]
    let n₂ : Fin 1 → ℕ := ![2]
    let γ₂ : Fin 1 → ℝ := 0
    let l₁ : Fin 1 → ℝ≥0 :=
      fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _)
        (mul_pos two_pos (by fin_cases i; dsimp [θ₁]; norm_num : 0 < θ₁ i)).le⟩
    let l₂ : Fin 1 → ℝ≥0 :=
      fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _)
        (mul_pos two_pos (by fin_cases j; dsimp [θ₂]; norm_num : 0 < θ₂ j)).le⟩
    (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂ (Ioi 0)).toReal =
      2 / 3 ∧
    (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂ (Iic 0)).toReal =
      1 / 3 := by
  intro θ₁ n₁ γ₁ θ₂ n₂ γ₂ l₁ l₂
  have hθ₁ : ∀ i : Fin 1, 0 < θ₁ i := fun i ↦ by fin_cases i; dsimp [θ₁]; norm_num
  have hn₁ : ∀ i : Fin 1, 0 < n₁ i := fun i ↦ by fin_cases i; dsimp [n₁]; norm_num
  have hθ₂ : ∀ j : Fin 1, 0 < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂]; norm_num
  have hn₂ : ∀ j : Fin 1, 0 < n₂ j := fun j ↦ by fin_cases j; dsimp [n₂]; norm_num
  let μ := chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_chiSquaredDiffMeasure θ₁ (fun _ ↦ Nat.cast_nonneg _) _
      θ₂ (fun _ ↦ Nat.cast_nonneg _) _
  have hf1 : ∀ x > 0, chiSquaredLinCombPDFReal θ₁ n₁ γ₁ x = Real.exp (-x) := fun x hx ↦ by
    have h := chiSquaredLinCombPDFReal_fin_one_two_zero (by norm_num : (0 : ℝ) < 1) hx
    simpa [θ₁, n₁, γ₁, show (![2] : Fin 1 → ℕ) = fun _ ↦ 2 from by ext i; fin_cases i; rfl,
      show (![1] : Fin 1 → ℝ) = fun _ ↦ 1 from by ext i; fin_cases i; rfl] using h
  have hf2 : ∀ y > 0, chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y = 2 * Real.exp (-2 * y) := fun y hy ↦ by
    have h := chiSquaredLinCombPDFReal_fin_one_two_zero (by norm_num : (0 : ℝ) < 2) hy
    simpa [θ₂, n₂, γ₂, show (![2] : Fin 1 → ℕ) = fun _ ↦ 2 from by ext i; fin_cases i; rfl,
      show (![2] : Fin 1 → ℝ) = fun _ ↦ 2 from by ext i; fin_cases i; rfl] using h
  have hpdf_pos : ∀ z > 0, chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z =
      (2 / 3) * Real.exp (-z) := fun z hz ↦ by
    rw [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz.le)]
    have hcongr : EqOn (fun y : ℝ ↦
        chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y)
        (fun y : ℝ ↦ (2 * Real.exp (-z)) * Real.exp (-3 * y)) (Ioi 0) := fun y hy ↦ by
      have hy0 : 0 < y := mem_Ioi.mp hy
      dsimp only
      rw [hf1 (z + y) (by linarith), hf2 y hy0, mul_left_comm, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0, mul_zero, Real.exp_zero]
    ring
  have hmeas : μ = volume.withDensity fun z ↦
      ENNReal.ofReal (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z) :=
    chiSquaredDiffMeasure_eq_withDensity hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂
  have hIoi : (μ (Ioi 0)).toReal = 2 / 3 := by
    have hIoi_eq : μ (Ioi 0) = ENNReal.ofReal (2 / 3) := by
      rw [hmeas, withDensity_apply _ measurableSet_Ioi,
        setLIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ by
          rw [hpdf_pos z (mem_Ioi.mp hz)])]
      have hint : IntegrableOn (fun z : ℝ ↦ (2 / 3 : ℝ) * Real.exp (-1 * z)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (2 / 3)
      rw [show (fun z : ℝ ↦ ENNReal.ofReal ((2 / 3 : ℝ) * Real.exp (-z))) =
          fun z ↦ ENNReal.ofReal ((2 / 3 : ℝ) * Real.exp (-1 * z)) from funext fun z ↦ by
            simp,
        ← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le),
        integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
      simp
    rw [hIoi_eq, ENNReal.toReal_ofReal (by norm_num)]
  have hIic : (μ (Iic 0)).toReal = 1 / 3 := by
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext x; simp
    have hsum : μ (Iic 0) = 1 - μ (Ioi 0) := by
      rw [← hcompl, prob_compl_eq_one_sub measurableSet_Ioi]
    rw [hsum, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hIoi]
    norm_num
  exact ⟨hIoi, hIic⟩

/-- Concrete standing-hypothesis disproof of the printed `L1363` right-tail formula
(`Univariate_integral_reduced.tex:1363`) at `n₁ = ![2]`, `n₂ = ![2]`, `γ₁ = 0`, `γ₂ = 0`,
`θ₁ = ![1]`, `θ₂ = ![2]`, `θ₀ = 1`, `z = 0`, where the true right tail `P(X - Y > 0) = 2 / 3`
differs from the printed right-hand side `1 / 3` (`= P(X - Y ≤ 0)`). -/
theorem diff_tail_printed_L1363_disproof :
    let θ₁ : Fin 1 → ℝ := ![1]
    let n₁ : Fin 1 → ℕ := ![2]
    let γ₁ : Fin 1 → ℝ := 0
    let θ₂ : Fin 1 → ℝ := ![2]
    let n₂ : Fin 1 → ℕ := ![2]
    let γ₂ : Fin 1 → ℝ := 0
    let l₁ : Fin 1 → ℝ≥0 :=
      fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _)
        (mul_pos two_pos (by fin_cases i; dsimp [θ₁]; norm_num : 0 < θ₁ i)).le⟩
    let l₂ : Fin 1 → ℝ≥0 :=
      fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _)
        (mul_pos two_pos (by fin_cases j; dsimp [θ₂]; norm_num : 0 < θ₂ j)).le⟩
    let θ₀ : ℝ := 1
    let z : ℝ := 0
    (∀ i, 0 < θ₁ i) ∧ (∀ i, 0 < n₁ i) ∧ (∀ j, 0 < θ₂ j) ∧ (∀ j, 0 < n₂ j) ∧
      0 < θ₀ ∧ (∀ j, θ₀ < θ₂ j) ∧ 0 ≤ z ∧
      (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂ (Ioi z)).toReal ≠
        (Real.exp (θ₀ * z) / θ₀) *
          chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
            (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
          (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
          (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
          Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
            (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀))))) := by
  intro θ₁ n₁ γ₁ θ₂ n₂ γ₂ l₁ l₂ θ₀ z
  have hθ₁ : ∀ i, 0 < θ₁ i := fun i ↦ by fin_cases i; dsimp [θ₁]; norm_num
  have hn₁ : ∀ i, 0 < n₁ i := fun i ↦ by fin_cases i; dsimp [n₁]; norm_num
  have hθ₂ : ∀ j, 0 < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂]; norm_num
  have hn₂ : ∀ j, 0 < n₂ j := fun j ↦ by fin_cases j; dsimp [n₂]; norm_num
  have hθ₂₀ : ∀ j, θ₀ < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂, θ₀]; norm_num
  refine ⟨hθ₁, hn₁, hθ₂, hn₂, one_pos, hθ₂₀, le_rfl, ?_⟩
  have htrue := chiSquaredDiffMeasure_Iic_eq_pdf hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ one_pos hθ₂₀ (le_rfl : 0 ≤ z)
  have heq : (∏ i : Fin 1, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
        (∏ j : Fin 1, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
        Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
          (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)))) =
      (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
        (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
        Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
          (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀))))) := by
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, θ₁, n₁, γ₁, θ₂, n₂, γ₂, θ₀,
      Matrix.cons_val_zero, Pi.zero_apply]
    norm_num
  have hrhs : (Real.exp (θ₀ * z) / θ₀) *
        chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
          (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
        (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
        (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
        Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
          (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀))))) = 1 / 3 := by
    calc _ = (Real.exp (θ₀ * z) / θ₀) *
            chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
              (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
            ((∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
              (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
              Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
                (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)))))) := by
          ring
      _ = (Real.exp (θ₀ * z) / θ₀) *
            chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
              (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
            ((∏ i : Fin 1, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
              (∏ j : Fin 1, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
              Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
                (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j))))) := by
          rw [← heq]
      _ = (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂ (fun j ↦ (n₂ j : ℝ)) l₂
            (Iic z)).toReal := by
          dsimp only [l₁, l₂, θ₀, z]
          rw [htrue]; ring
      _ = 1 / 3 := diff_fin1_exp_cdf_zero.2
  rw [hrhs, show (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂
    (fun j ↦ (n₂ j : ℝ)) l₂ (Ioi z)).toReal = 2 / 3 from diff_fin1_exp_cdf_zero.1]
  norm_num

/-- Concrete standing-hypothesis disproof of the printed `L1793` CDF formula
(`Univariate_integral_reduced.tex:1793`) against both remaining defects:
1. Missing `n_i / 2`, `n'_j / 2` exponents: at `θ₁ = ![1], n₁ = ![2], γ₁ = 0, θ₂ = ![3], n₂ = ![2],
   γ₂ = 0, θ₀ = 1, z = 1`, the true product factor is `3 / 4 ≠ √3 / 2`.
2. Negated noncentral `exp` exponent: at `θ₁ = ![1], n₁ = ![1], γ₁ = ![2], θ₂ = ![2], n₂ = ![1],
   γ₂ = 0, θ₀ = 1, z = 1`, the true `exp` factor is `exp (-1 / 2) ≠ exp (1 / 2)`. -/
theorem diff_cdf_printed_L1793_disproof :
    (let θ₁ : Fin 1 → ℝ := ![1]
     let n₁ : Fin 1 → ℕ := ![2]
     let γ₁ : Fin 1 → ℝ := 0
     let θ₂ : Fin 1 → ℝ := ![3]
     let n₂ : Fin 1 → ℕ := ![2]
     let γ₂ : Fin 1 → ℝ := 0
     let l₁ : Fin 1 → ℝ≥0 :=
       fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _)
         (mul_pos two_pos (by fin_cases i; dsimp [θ₁]; norm_num : 0 < θ₁ i)).le⟩
     let l₂ : Fin 1 → ℝ≥0 :=
       fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _)
         (mul_pos two_pos (by fin_cases j; dsimp [θ₂]; norm_num : 0 < θ₂ j)).le⟩
     let θ₀ : ℝ := 1
     let z : ℝ := 1
     (∀ i, 0 < θ₁ i) ∧ (∀ i, 0 < n₁ i) ∧ (∀ j, 0 < θ₂ j) ∧ (∀ j, 0 < n₂ j) ∧
       0 < θ₀ ∧ (∀ j, θ₀ < θ₂ j) ∧ 0 < z ∧
       (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂
           (fun j ↦ (n₂ j : ℝ)) l₂ (Iio z)).toReal ≠
         (Real.exp (θ₀ * z) / θ₀) *
           chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
             (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
           (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
           (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
           Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
             (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)))))) ∧
    (let θ₁ : Fin 1 → ℝ := ![1]
     let n₁ : Fin 1 → ℕ := ![1]
     let γ₁ : Fin 1 → ℝ := ![2]
     let θ₂ : Fin 1 → ℝ := ![2]
     let n₂ : Fin 1 → ℕ := ![1]
     let γ₂ : Fin 1 → ℝ := 0
     let l₁ : Fin 1 → ℝ≥0 :=
       fun i ↦ ⟨γ₁ i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _)
         (mul_pos two_pos (by fin_cases i; dsimp [θ₁]; norm_num : 0 < θ₁ i)).le⟩
     let l₂ : Fin 1 → ℝ≥0 :=
       fun j ↦ ⟨γ₂ j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _)
         (mul_pos two_pos (by fin_cases j; dsimp [θ₂]; norm_num : 0 < θ₂ j)).le⟩
     let θ₀ : ℝ := 1
     let z : ℝ := 1
     (∀ i, 0 < θ₁ i) ∧ (∀ i, 0 < n₁ i) ∧ (∀ j, 0 < θ₂ j) ∧ (∀ j, 0 < n₂ j) ∧
       0 < θ₀ ∧ (∀ j, θ₀ < θ₂ j) ∧ 0 < z ∧
       (chiSquaredDiffMeasure θ₁ (fun i ↦ (n₁ i : ℝ)) l₁ θ₂
           (fun j ↦ (n₂ j : ℝ)) l₂ (Iio z)).toReal ≠
         (Real.exp (θ₀ * z) / θ₀) *
           chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
             (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
           (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
           (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
           Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
             (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)))))) := by
  refine ⟨?_, ?_⟩
  · intro θ₁ n₁ γ₁ θ₂ n₂ γ₂ l₁ l₂ θ₀ z
    have hθ₁ : ∀ i, 0 < θ₁ i := fun i ↦ by fin_cases i; dsimp [θ₁]; norm_num
    have hn₁ : ∀ i, 0 < n₁ i := fun i ↦ by fin_cases i; dsimp [n₁]; norm_num
    have hθ₂ : ∀ j, 0 < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂]; norm_num
    have hn₂ : ∀ j, 0 < n₂ j := fun j ↦ by fin_cases j; dsimp [n₂]; norm_num
    have hθ₂₀ : ∀ j, θ₀ < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂, θ₀]; norm_num
    refine ⟨hθ₁, hn₁, hθ₂, hn₂, one_pos, hθ₂₀, one_pos, ?_⟩
    rw [chiSquaredDiffMeasure_Iio_eq_Iic hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ z,
      chiSquaredDiffMeasure_Iic_eq_pdf hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ one_pos hθ₂₀ zero_le_one]
    have hθ₁' : ∀ k, 0 < cdfAugTheta θ₀ θ₁ k := by
      rintro (_ | i)
      · simp [cdfAugTheta_def, θ₀]
      · simpa [cdfAugTheta_def, θ₀] using add_pos (hθ₁ i) one_pos
    have hn₁' : ∀ k, 0 < cdfAugDeg n₁ k := by
      rintro (_ | i)
      · simp [cdfAugDeg_def]
      · simpa [cdfAugDeg_def] using hn₁ i
    have hf_pos : 0 < chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
        (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z :=
      chiSquaredDiffPDFReal_pos_of_ne_zero hθ₁' hn₁' _ (fun j ↦ sub_pos.mpr (hθ₂₀ j)) hn₂ _
        one_ne_zero
    have hpref_pos : 0 < (Real.exp (θ₀ * z) / θ₀) *
        chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
          (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z :=
      mul_pos (div_pos (Real.exp_pos _) one_pos) hf_pos
    intro hEq
    have hcancel := mul_left_cancel₀ hpref_pos.ne' (by
      calc (Real.exp (θ₀ * z) / θ₀) *
              chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
                (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
              ((∏ i : Fin 1, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
                (∏ j : Fin 1, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
                Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
                  (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)))))
          = (Real.exp (θ₀ * z) / θ₀) *
              chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
                (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
              ((∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
                (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
                Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
                  (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)))))) := by
            linear_combination hEq)
    have hlhs : (∏ i : Fin 1, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
          (∏ j : Fin 1, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
          Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
            (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)))) = 3 / 4 := by
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, θ₁, n₁, γ₁, θ₂, n₂, γ₂, θ₀,
        Matrix.cons_val_zero, Pi.zero_apply]
      norm_num
    have hrhs : (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
          (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
          Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
            (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀))))) =
        Real.sqrt 3 / 2 := by
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, θ₁, γ₁, θ₂, γ₂, θ₀,
        Matrix.cons_val_zero, Pi.zero_apply]
      norm_num
      rw [div_eq_mul_inv, mul_left_comm, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        ← div_eq_mul_inv]
    rw [hlhs, hrhs] at hcancel
    have hsq := congrArg (· ^ 2) hcancel
    have hsq2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    norm_num [hsq2] at hsq
  · intro θ₁ n₁ γ₁ θ₂ n₂ γ₂ l₁ l₂ θ₀ z
    have hθ₁ : ∀ i, 0 < θ₁ i := fun i ↦ by fin_cases i; dsimp [θ₁]; norm_num
    have hn₁ : ∀ i, 0 < n₁ i := fun i ↦ by fin_cases i; dsimp [n₁]; norm_num
    have hθ₂ : ∀ j, 0 < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂]; norm_num
    have hn₂ : ∀ j, 0 < n₂ j := fun j ↦ by fin_cases j; dsimp [n₂]; norm_num
    have hθ₂₀ : ∀ j, θ₀ < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂, θ₀]; norm_num
    refine ⟨hθ₁, hn₁, hθ₂, hn₂, one_pos, hθ₂₀, one_pos, ?_⟩
    rw [chiSquaredDiffMeasure_Iio_eq_Iic hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ z,
      chiSquaredDiffMeasure_Iic_eq_pdf hθ₁ hn₁ γ₁ hθ₂ hn₂ γ₂ one_pos hθ₂₀ zero_le_one]
    have hθ₁' : ∀ k, 0 < cdfAugTheta θ₀ θ₁ k := by
      rintro (_ | i)
      · simp [cdfAugTheta_def, θ₀]
      · simpa [cdfAugTheta_def, θ₀] using add_pos (hθ₁ i) one_pos
    have hn₁' : ∀ k, 0 < cdfAugDeg n₁ k := by
      rintro (_ | i)
      · simp [cdfAugDeg_def]
      · simpa [cdfAugDeg_def] using hn₁ i
    have hf_pos : 0 < chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
        (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z :=
      chiSquaredDiffPDFReal_pos_of_ne_zero hθ₁' hn₁' _ (fun j ↦ sub_pos.mpr (hθ₂₀ j)) hn₂ _
        one_ne_zero
    have hpref_pos : 0 < (Real.exp (θ₀ * z) / θ₀) *
        chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
          (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z :=
      mul_pos (div_pos (Real.exp_pos _) one_pos) hf_pos
    intro hEq
    have hcancel := mul_left_cancel₀ hpref_pos.ne' (by
      calc (Real.exp (θ₀ * z) / θ₀) *
              chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
                (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
              ((∏ i : Fin 1, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
                (∏ j : Fin 1, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) *
                Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
                  (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)))))
          = (Real.exp (θ₀ * z) / θ₀) *
              chiSquaredDiffPDFReal (cdfAugTheta θ₀ θ₁) (cdfAugDeg n₁) (cdfAugGamma γ₁)
                (fun j ↦ θ₂ j - θ₀) n₂ γ₂ z *
              ((∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
                (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) *
                Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
                  (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)))))) := by
            linear_combination hEq)
    have hprod_eq : (∏ i : Fin 1, (θ₁ i / (θ₁ i + θ₀)) ^ ((n₁ i : ℝ) / 2)) *
          (∏ j : Fin 1, (θ₂ j / (θ₂ j - θ₀)) ^ ((n₂ j : ℝ) / 2)) =
        (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
          (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) := by
      simp only [Fin.prod_univ_one, θ₁, n₁, θ₂, n₂, θ₀, Matrix.cons_val_zero]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
    have hprod_pos : 0 < (∏ i : Fin 1, Real.sqrt (θ₁ i) / Real.sqrt (θ₁ i + θ₀)) *
        (∏ j : Fin 1, Real.sqrt (θ₂ j) / Real.sqrt (θ₂ j - θ₀)) := by
      refine mul_pos (Finset.prod_pos fun i _ ↦ div_pos (Real.sqrt_pos.2 (hθ₁ i))
        (Real.sqrt_pos.2 (add_pos (hθ₁ i) one_pos)))
        (Finset.prod_pos fun j _ ↦ div_pos (Real.sqrt_pos.2 (hθ₂ j))
          (Real.sqrt_pos.2 (sub_pos.2 (hθ₂₀ j))))
    rw [hprod_eq] at hcancel
    have hexp_eq := mul_left_cancel₀ hprod_pos.ne' hcancel
    have hexp1 : Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)) - γ₁ i ^ 2 / (4 * θ₁ i))) +
          (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * (θ₂ j - θ₀)) - γ₂ j ^ 2 / (4 * θ₂ j)))) =
        Real.exp (-(1 / 2 : ℝ)) := by
      simp only [Fin.sum_univ_one, θ₁, γ₁, θ₂, γ₂, θ₀, Matrix.cons_val_zero, Pi.zero_apply]
      norm_num
    have hexp2 : Real.exp ((∑ i : Fin 1, (γ₁ i ^ 2 / (4 * θ₁ i) - γ₁ i ^ 2 / (4 * (θ₁ i + θ₀)))) +
          (∑ j : Fin 1, (γ₂ j ^ 2 / (4 * θ₂ j) - γ₂ j ^ 2 / (4 * (θ₂ j - θ₀))))) =
        Real.exp (1 / 2 : ℝ) := by
      simp only [Fin.sum_univ_one, θ₁, γ₁, θ₂, γ₂, θ₀, Matrix.cons_val_zero, Pi.zero_apply]
      norm_num
    rw [hexp1, hexp2, Real.exp_eq_exp] at hexp_eq
    norm_num at hexp_eq

end DiffCdfAndDisproofs

/-! ### 2. Counterexample to Theorem 3 at `z = 0` When `∑ n₁ + ∑ n₂ = 2`
(`README.md#formalization-notes` #11) -/

section TheoremThreeZZeroCounterexample

private lemma chiSquaredLinCombPDFReal_fin1_deg1_eq {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
      chiSquaredLinCombPDFReal ![a] ![1] 0 s = C * s ^ (-(1 / 2 : ℝ)) * Real.exp (-a * s) := by
  let θ : Fin 1 → ℝ := ![a]
  let n : Fin 1 → ℕ := ![1]
  let γ : Fin 1 → ℝ := 0
  let κ := Σ i : Fin 1, Fin (n i)
  have hne : Nonempty κ := ⟨⟨0, ⟨0, by simp [n]⟩⟩⟩
  have hfb_pos : 0 < fisherBinghamConst (0 : Matrix κ κ ℝ) 0 := fisherBinghamConst_pos _ _
  let C : ℝ :=
    (Real.pi ^ (-((∑ i : Fin 1, (n i : ℝ)) / 2)) / 2) *
      (∏ i : Fin 1, (θ i) ^ ((n i : ℝ) / 2)) *
      Real.exp (-∑ i : Fin 1, γ i ^ 2 / (4 * θ i)) *
      fisherBinghamConst (0 : Matrix κ κ ℝ) 0
  have hθ : ∀ i : Fin 1, 0 < θ i := fun i ↦ by fin_cases i; simpa [θ] using ha
  have hn : ∀ i : Fin 1, 0 < n i := fun i ↦ by fin_cases i; simp [n]
  have hC : 0 < C :=
    mul_pos (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) two_pos)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hθ i) _)) (Real.exp_pos _)) hfb_pos
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  rw [chiSquaredLinCombPDFReal_eq_fisherBinghamConst hθ hn γ hs]
  have hmat : (Matrix.diagonal fun p : κ ↦ s * θ p.1) =
      (0 : Matrix κ κ ℝ) + (s * a) • (1 : Matrix κ κ ℝ) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [θ, Fin.eq_zero]
    · simp [hpq]
  have hvec : (WithLp.toLp 2 fun p : κ ↦ Real.sqrt s * γ p.1 / Real.sqrt (n p.1)) = 0 := by
    ext p; simp [γ]
  rw [hmat, hvec, fisherBinghamConst_add_smul_one]
  have hexp : (∑ i : Fin 1, (n i : ℝ)) / 2 - 1 = -(1 / 2 : ℝ) := by simp [n]; norm_num
  rw [hexp, show -(s * a) = -a * s by ring]
  dsimp only [C]
  ring

private lemma diff_deg2_integrand_eq {t : ℂ} (ht2 : (2 : ℂ) - t ≠ 0) :
    branchCutIntegrand ![1] ![1] 0 t * naiveIntegrand ![2] ![1] 0 (-t) *
        Complex.exp ((0 : ℂ) * t) =
      Complex.exp
        (-(1 / 2 : ℂ) * (Complex.log ((1 : ℂ) + t) + Complex.log ((2 : ℂ) - t))) := by
  rw [zero_mul, Complex.exp_zero, mul_one, branchCutIntegrand_def, naiveIntegrand_def]
  have hodd : oddIndices ![1] = [0] := by simp [oddIndices_def, List.finRange_succ]
  have hunb : unboundedBranchCutStart ![1] ![1] = some 1 := by
    simp [unboundedBranchCutStart_def, hodd]
  have hpair : finiteBranchCutPairs ![1] ![1] = [] := by
    simp [finiteBranchCutPairs_def, hodd]
  rw [hunb, hpair]
  simp only [Option.elim_some, List.map_nil, List.prod_nil, Fin.sum_univ_one, Fin.prod_univ_one,
    Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Complex.exp_zero, Nat.cast_one, show (1 : ℕ) / 2 = 0 by norm_num, pow_zero, inv_one,
    one_mul, mul_one, one_div]
  have hcpow : ((2 : ℂ) + -t) ^ (2⁻¹ : ℂ) =
      Complex.exp ((2⁻¹ : ℂ) * Complex.log ((2 : ℂ) - t)) := by
    rw [← sub_eq_add_neg, Complex.cpow_def_of_ne_zero ht2, mul_comm]
  rw [hcpow, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

private lemma diff_deg2_jump_norm_ge {x : ℝ} (hx : x ≤ -2) :
    (2 * (-x))⁻¹ ≤
      ‖(fun f : ℂ → ℂ ↦ f ((x : ℂ) + Complex.I) - f ((x : ℂ) - Complex.I))
        (fun t ↦ branchCutIntegrand ![1] ![1] 0 t * naiveIntegrand ![2] ![1] 0 (-t) *
          Complex.exp ((0 : ℂ) * t))‖ := by
  let f : ℂ → ℂ := fun t ↦
    branchCutIntegrand ![1] ![1] 0 t * naiveIntegrand ![2] ![1] 0 (-t) *
      Complex.exp ((0 : ℂ) * t)
  have hθ₁ : StrictMono (![1] : Fin 1 → ℝ) := fun a b hab ↦ by
    fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  have hjump := branchCutIntegrand_diff_sub_conj hθ₁ ![1] 0 ![2] ![1] 0 0 x 1
    (fun j ↦ by fin_cases j; simp; linarith) one_ne_zero
  have hnorm_eq : ‖f ((x : ℂ) + Complex.I) - f ((x : ℂ) - Complex.I)‖ =
      2 * |(f ((x : ℂ) + Complex.I)).im| := by
    have hn := congrArg norm hjump
    dsimp only at hn
    simp only [Complex.ofReal_one, one_mul] at hn
    change ‖f ((x : ℂ) + Complex.I) - f ((x : ℂ) - Complex.I)‖ =
      ‖2 * Complex.I * ((f ((x : ℂ) + Complex.I)).im : ℂ)‖ at hn
    rw [hn, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  change (2 * (-x))⁻¹ ≤ ‖f ((x : ℂ) + Complex.I) - f ((x : ℂ) - Complex.I)‖
  rw [hnorm_eq]
  let w₁ : ℂ := (1 : ℂ) + ((x : ℂ) + Complex.I)
  let w₂ : ℂ := (2 : ℂ) - ((x : ℂ) + Complex.I)
  have hw₁_re : w₁.re = 1 + x := by simp [w₁]
  have hw₁_im : w₁.im = 1 := by simp [w₁]
  have hw₂_re : w₂.re = 2 - x := by simp [w₂, sub_eq_add_neg]
  have hw₂_im : w₂.im = -1 := by simp [w₂]
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; rw [hw₁_im] at this; simp at this
  have hw₂_ne : w₂ ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; rw [hw₂_im] at this; simp at this
  have hf_eq : f ((x : ℂ) + Complex.I) =
      Complex.exp (-(1 / 2 : ℂ) * (Complex.log w₁ + Complex.log w₂)) :=
    diff_deg2_integrand_eq hw₂_ne
  let u : ℂ := -(1 / 2 : ℂ) * (Complex.log w₁ + Complex.log w₂)
  have hu_re : u.re = -(1 / 2 : ℝ) * (Real.log ‖w₁‖ + Real.log ‖w₂‖) := by
    simp [u, Complex.log_re]
  have hu_im : u.im = -(1 / 2 : ℝ) * (w₁.arg + w₂.arg) := by
    simp [u, Complex.log_im]
  rw [hf_eq]
  change (2 * (-x))⁻¹ ≤ 2 * |(Complex.exp u).im|
  rw [Complex.exp_im, hu_re, hu_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hw₁_sq : ‖w₁‖ ^ 2 ≤ (-x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw₁_re, hw₁_im]
    nlinarith
  have hw₁_le : ‖w₁‖ ≤ -x := (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hw₁_sq
  have hw₂_sq : ‖w₂‖ ^ 2 ≤ (3 * (-x)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw₂_re, hw₂_im]
    nlinarith
  have hw₂_le : ‖w₂‖ ≤ 3 * (-x) := (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hw₂_sq
  have hprod_pos : 0 < ‖w₁‖ * ‖w₂‖ :=
    mul_pos (norm_pos_iff.mpr hw₁_ne) (norm_pos_iff.mpr hw₂_ne)
  have hprod_le : ‖w₁‖ * ‖w₂‖ ≤ (2 * (-x)) ^ 2 := by
    have hm := mul_le_mul hw₁_le hw₂_le (norm_nonneg _) (by linarith)
    nlinarith
  have hexp_ge : (2 * (-x))⁻¹ ≤
      Real.exp (-(1 / 2 : ℝ) * (Real.log ‖w₁‖ + Real.log ‖w₂‖)) := by
    rw [← Real.log_mul (norm_pos_iff.mpr hw₁_ne).ne' (norm_pos_iff.mpr hw₂_ne).ne',
      mul_comm (-(1 / 2 : ℝ)), ← Real.rpow_def_of_pos hprod_pos]
    have hrp := Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rwa [← Real.rpow_natCast (2 * (-x)) 2, ← Real.rpow_mul (by linarith),
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one] at hrp
  have hw₁_arg_nn : 0 ≤ w₁.arg :=
    Complex.arg_nonneg_iff.mpr (by rw [hw₁_im]; exact zero_le_one)
  have hw₁_arg_lt : w₁.arg < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr (by rw [hw₁_im]; exact one_ne_zero))
  have hw₁_cos : Real.cos w₁.arg < 0 := by
    rw [Complex.cos_arg hw₁_ne, hw₁_re]
    exact div_neg_of_neg_of_pos (by linarith) (norm_pos_iff.mpr hw₁_ne)
  have hw₁_arg_gt : Real.pi / 2 < w₁.arg := by
    by_contra! hle
    exact hw₁_cos.not_ge (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩)
  have hw₂_arg_abs : |w₂.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hw₂_re]; linarith))
  have hw₂_arg_neg : w₂.arg < 0 := Complex.arg_neg_iff.mpr (by rw [hw₂_im]; norm_num)
  have hw₂_norm_ge : 4 ≤ ‖w₂‖ := by
    have hre : (4 : ℝ) ≤ |w₂.re| := by rw [hw₂_re, abs_of_pos (by linarith)]; linarith
    exact hre.trans (Complex.abs_re_le_norm w₂)
  have hw₂_sin : Real.sin (-w₂.arg) < Real.sin (Real.pi / 6) := by
    rw [Real.sin_neg, Complex.sin_arg, hw₂_im, Real.sin_pi_div_six, neg_div, neg_neg]
    have : 1 / ‖w₂‖ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hw₂_norm_ge
    linarith
  have hw₂_arg_gt : -(Real.pi / 6) < w₂.arg := by
    have hlt := (Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [hw₂_arg_neg], by linarith [(abs_lt.mp hw₂_arg_abs).1]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp hw₂_sin
    linarith
  let φ : ℝ := -(1 / 2 : ℝ) * (w₁.arg + w₂.arg)
  have hneg_φ_lo : Real.pi / 6 < -φ := by dsimp [φ]; linarith
  have hneg_φ_hi : -φ < Real.pi / 2 := by dsimp [φ]; linarith
  have hsin_ge : 1 / 2 ≤ -Real.sin φ := by
    rw [← Real.sin_neg, ← Real.sin_pi_div_six]
    exact (Real.strictMonoOn_sin.le_iff_le
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hneg_φ_hi.le⟩).mpr hneg_φ_lo.le
  have hsin_abs : 1 / 2 ≤ |Real.sin φ| := hsin_ge.trans (neg_le_abs _)
  change (2 * (-x))⁻¹ ≤ 2 * (Real.exp (-(1 / 2 : ℝ) * (Real.log ‖w₁‖ + Real.log ‖w₂‖)) *
    |Real.sin φ|)
  have hmul := mul_le_mul hexp_ge hsin_abs (by positivity) (Real.exp_pos _).le
  linarith

/-- Concrete standing-hypothesis disproof of Theorem 3 (`Theorem:diff`,
`Univariate_integral_reduced.tex:1352`, `"at z ≥ 0"`) at `z = 0` when `∑ n₁ + ∑ n₂ = 2`
(`p = p' = 1`, `θ₁ = ![1]`, `n₁ = ![1]`, `γ₁ = 0`, `θ₂ = ![2]`, `n₂ = ![1]`, `γ₂ = 0`,
`x_split = -1 / 2`, `r = δ = 1 / 2`, `ν = 1`). All standing Theorem 3 contour hypotheses hold,
yet both the defining convolution integral on `(0, ∞)` and the unbounded branch-cut jump integral
on `(-∞, x_split]` fail to be integrable (their Bochner totalizations evaluate to `0`), whereas
the bridge integral at `x_split` makes the right-hand side strictly positive. -/
theorem theorem_three_z_zero_deg_two_disproof :
    let θ₁ : Fin 1 → ℝ := ![1]
    let n₁ : Fin 1 → ℕ := ![1]
    let γ₁ : Fin 1 → ℝ := 0
    let θ₂ : Fin 1 → ℝ := ![2]
    let n₂ : Fin 1 → ℕ := ![1]
    let γ₂ : Fin 1 → ℝ := 0
    let c : ℝ := 1
    let x_split : ℝ := -(1 / 2)
    let r : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let ν : ℝ := 1
    let z : ℝ := 0
    let f : ℂ → ℂ := fun t ↦
      branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((z : ℂ) * t)
    StrictMono θ₁ ∧ (∀ i, 0 < θ₁ i) ∧ (∀ i, 0 < n₁ i) ∧
      (∀ j, 0 < θ₂ j) ∧ (∀ j, 0 < n₂ j) ∧ 0 ≤ z ∧
      unboundedBranchCutStart θ₁ n₁ = some c ∧ -c < x_split ∧
      (∀ i, θ₁ i < c → x_split < -(θ₁ i)) ∧ (∀ j, x_split < θ₂ j) ∧
      0 < r ∧ (∀ i j : Fin 1, i ≠ j → r < |θ₁ i - θ₁ j|) ∧ (∀ i, r < θ₁ i) ∧
      0 < δ ∧ (∀ i j : Fin 1, i ≠ j → δ < |θ₁ i - θ₁ j|) ∧ (∀ i, δ < θ₁ i) ∧
      0 < ν ∧
      ¬ IntegrableOn (fun y : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) *
          chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) (Ioi (max 0 (-z))) ∧
      ¬ IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) -
          f ((x : ℂ) - (ν : ℂ) * Complex.I)) (Iic x_split) ∧
      (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) ≠
        (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
          (TauCeti.Contour.Cycle.integral f
              (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r) -
            (∫ x in Iic x_split, (f ((x : ℂ) + (ν : ℂ) * Complex.I) -
              f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
            Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) := by
  intro θ₁ n₁ γ₁ θ₂ n₂ γ₂ c x_split r δ ν z f
  have hθ₁_mono : StrictMono θ₁ := fun a b hab ↦ by
    fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  have hθ₁ : ∀ i, 0 < θ₁ i := fun i ↦ by fin_cases i; simp [θ₁]
  have hn₁ : ∀ i, 0 < n₁ i := fun i ↦ by fin_cases i; simp [n₁]
  have hθ₂ : ∀ j, 0 < θ₂ j := fun j ↦ by fin_cases j; simp [θ₂]
  have hn₂ : ∀ j, 0 < n₂ j := fun j ↦ by fin_cases j; simp [n₂]
  have hodd : oddIndices n₁ = [0] := by simp [oddIndices_def, n₁, List.finRange_succ]
  have hc : unboundedBranchCutStart θ₁ n₁ = some c := by
    simp [unboundedBranchCutStart_def, hodd, θ₁, c]
  have hx_hi : ∀ i : Fin 1, θ₁ i < c → x_split < -(θ₁ i) := fun i hi ↦ by
    fin_cases i; simp [θ₁, c] at hi
  have hx_top : ∀ j : Fin 1, x_split < θ₂ j := fun j ↦ by
    fin_cases j; simp [x_split, θ₂]; norm_num
  have hr_sep : ∀ i j : Fin 1, i ≠ j → r < |θ₁ i - θ₁ j| := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hrθ : ∀ i : Fin 1, r < θ₁ i := fun i ↦ by fin_cases i; simp [r, θ₁]; norm_num
  have hδ_sep : ∀ i j : Fin 1, i ≠ j → δ < |θ₁ i - θ₁ j| := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij
  have hδθ : ∀ i : Fin 1, δ < θ₁ i := fun i ↦ by fin_cases i; simp [δ, θ₁]; norm_num
  have hnot_conv : ¬ IntegrableOn (fun y : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) *
      chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) (Ioi (max 0 (-z))) := by
    intro hint
    obtain ⟨C₁, hC₁, hbd₁⟩ := chiSquaredLinCombPDFReal_fin1_deg1_eq one_pos
    obtain ⟨C₂, hC₂, hbd₂⟩ := chiSquaredLinCombPDFReal_fin1_deg1_eq two_pos
    let c₀ : ℝ := C₁ * C₂ * Real.exp (-3)
    have hc₀ : 0 < c₀ := by positivity
    have hint_Ioc : IntegrableOn (fun y : ℝ ↦ chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) *
        chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y) (Ioc 0 1) := by
      refine hint.mono_set fun y hy ↦ ?_
      simp only [z, neg_zero, max_self, mem_Ioi]
      exact hy.1
    have hlow : ∀ᵐ y ∂(volume.restrict (Ioc 0 1)), ‖c₀ * y⁻¹‖ ≤
        ‖chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) *
          chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      have hy1 : y ≤ 1 := hy.2
      rw [Real.norm_of_nonneg (mul_nonneg hc₀.le (inv_nonneg.mpr hy0.le)),
        Real.norm_of_nonneg (mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
          (chiSquaredLinCombPDFReal_nonneg _ _ _ _))]
      have hzy : z + y = y := by simp [z]
      rw [hzy, hbd₁ y hy0, hbd₂ y hy0]
      have hy_pow : y ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) = y⁻¹ := by
        rw [← Real.rpow_add hy0, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      have hexp3 : Real.exp (-3) ≤ Real.exp (-1 * y) * Real.exp (-2 * y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc c₀ * y⁻¹ = C₁ * C₂ * y⁻¹ * Real.exp (-3) := by dsimp [c₀]; ring
        _ ≤ C₁ * C₂ * y⁻¹ * (Real.exp (-1 * y) * Real.exp (-2 * y)) :=
            mul_le_mul_of_nonneg_left hexp3 (by positivity)
        _ = C₁ * y ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * y) *
              (C₂ * y ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * y)) := by
            rw [← hy_pow]; ring
    have hint_c₀ : IntegrableOn (fun y : ℝ ↦ c₀ * y⁻¹) (Ioc 0 1) :=
      Integrable.mono hint_Ioc (measurable_const.mul measurable_inv).aestronglyMeasurable hlow
    have hint_inv : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact IntegrableOn.congr_fun (hint_c₀.const_mul c₀⁻¹)
        (fun y _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]) measurableSet_Ioc
    rcases intervalIntegrable_inv_iff.mp hint_inv with h01 | hnot0
    · norm_num at h01
    · exact hnot0 (mem_uIcc.mpr (Or.inl ⟨le_rfl, zero_le_one⟩))
  have hnot_jump : ¬ IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) -
      f ((x : ℂ) - (ν : ℂ) * Complex.I)) (Iic x_split) := by
    intro hint
    let g : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) -
      f ((x : ℂ) - (ν : ℂ) * Complex.I)
    have hint2 : IntegrableOn (fun x : ℝ ↦ ‖g x‖) (Iic (-2 : ℝ)) :=
      (hint.mono_set (Iic_subset_Iic.mpr (by dsimp [x_split]; norm_num))).norm
    let M : ℝ := ∫ x in Iic (-2 : ℝ), ‖g x‖
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Iic fun _ _ ↦ norm_nonneg _
    let R : ℝ := 2 * Real.exp (2 * (M + 1))
    have hR2 : 2 < R := by
      have hexp : 1 < Real.exp (2 * (M + 1)) := Real.one_lt_exp_iff.mpr (by linarith)
      dsimp [R]; linarith
    have hint_Ioc : IntegrableOn (fun x : ℝ ↦ ‖g x‖) (Ioc (-R) (-2)) :=
      hint2.mono_set fun x hx ↦ mem_Iic.mpr hx.2
    have hle_M : ∫ x in Ioc (-R) (-2), (2 * (-x))⁻¹ ≤ M := by
      have h1 : ∫ x in Ioc (-R) (-2), (2 * (-x))⁻¹ ≤ ∫ x in Ioc (-R) (-2), ‖g x‖ := by
        refine setIntegral_mono_on ?_ hint_Ioc measurableSet_Ioc fun x hx ↦ ?_
        · have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (2 * (-x))⁻¹) volume (-R) (-2) := by
            refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
            refine ContinuousOn.inv₀ (by fun_prop) fun x hxI ↦ ?_
            linarith [hxI.2]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_inv
        · simpa [g, f, ν, z] using diff_deg2_jump_norm_ge hx.2
      have h2 : ∫ x in Ioc (-R) (-2), ‖g x‖ ≤ M :=
        setIntegral_mono_set hint2 (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦
          norm_nonneg _) (Ioc_subset_Iic_self.eventuallySubset)
      exact h1.trans h2
    have hcalc : ∫ x in Ioc (-R) (-2), (2 * (-x))⁻¹ = (1 / 2 : ℝ) * Real.log (R / 2) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ -2)]
      have hrew : (fun x : ℝ ↦ (2 * (-x))⁻¹) = fun x : ℝ ↦ (1 / 2 : ℝ) * (-x)⁻¹ := funext fun x ↦ by
        rw [mul_inv]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x⁻¹)]
      simp only [neg_neg]
      rw [integral_inv_of_pos (by norm_num) (by linarith)]
    have hlog : Real.log (R / 2) = 2 * (M + 1) := by
      dsimp [R]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]
    rw [hcalc, hlog] at hle_M
    linarith
  refine ⟨hθ₁_mono, hθ₁, hn₁, hθ₂, hn₂, le_rfl, hc, by dsimp [c, x_split]; norm_num, hx_hi,
    hx_top, by dsimp [r]; norm_num, hr_sep, hrθ, by dsimp [δ]; norm_num, hδ_sep, hδθ,
    by dsimp [ν]; norm_num, hnot_conv, hnot_jump, ?_⟩
  have hlhs0 : chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z = 0 := by
    rw [chiSquaredDiffPDFReal_def]
    exact integral_undef hnot_conv
  have hjump0 : (∫ x in Iic x_split, (f ((x : ℂ) + (ν : ℂ) * Complex.I) -
      f ((x : ℂ) - (ν : ℂ) * Complex.I))) = 0 :=
    integral_undef hnot_jump
  have hcyc0 : finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r = 0 := by
    simp [finiteCutCycleSum_def, finiteCutCycles_def, finiteBranchCutPairs_def,
      typeOnePoleCycleSum_def, typeOnePoleCycles_def, typeOnePoles_def, evenIndices_def, hodd, n₁]
  have hkap_pos : 0 < kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ :=
    mul_pos (kappa_pos hθ₁ n₁ γ₁) (kappa_pos hθ₂ n₂ γ₂)
  let gbr : ℝ → ℂ := fun y ↦ f ((x_split : ℂ) + (y : ℂ) * Complex.I)
  have hgbr_eq : ∀ y : ℝ, gbr y = Complex.exp (-(1 / 2 : ℂ) *
      (Complex.log ((1 : ℂ) + ((x_split : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.log ((2 : ℂ) - ((x_split : ℂ) + (y : ℂ) * Complex.I)))) := fun y ↦ by
    refine diff_deg2_integrand_eq fun h ↦ ?_
    have := congrArg Complex.re h
    simp [x_split, sub_eq_add_neg] at this
    norm_num at this
  have hgbr_cont : Continuous gbr := by
    have hfun : gbr = fun y : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) *
        (Complex.log ((1 : ℂ) + ((x_split : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.log ((2 : ℂ) - ((x_split : ℂ) + (y : ℂ) * Complex.I)))) :=
      funext hgbr_eq
    rw [hfun]
    refine Continuous.cexp (continuous_const.mul (Continuous.add ?_ ?_))
    · exact continuous_iff_continuousAt.mpr fun y ↦
        ContinuousAt.clog (by fun_prop) (Or.inl (by simp [x_split]; norm_num))
    · exact continuous_iff_continuousAt.mpr fun y ↦
        ContinuousAt.clog (by fun_prop) (Or.inl (by simp [x_split, sub_eq_add_neg]; norm_num))
  have hgbr_re_pos : ∀ y : ℝ, 0 < (gbr y).re := fun y ↦ by
    rw [hgbr_eq y, Complex.exp_re]
    let w₁ : ℂ := (1 : ℂ) + ((x_split : ℂ) + (y : ℂ) * Complex.I)
    let w₂ : ℂ := (2 : ℂ) - ((x_split : ℂ) + (y : ℂ) * Complex.I)
    have hw₁_re : 0 < w₁.re := by simp [w₁, x_split]; norm_num
    have hw₂_re : 0 < w₂.re := by simp [w₂, x_split, sub_eq_add_neg]; norm_num
    have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₁_re))
    have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₂_re))
    have him : (-(1 / 2 : ℂ) * (Complex.log w₁ + Complex.log w₂)).im =
        -(1 / 2 : ℝ) * (w₁.arg + w₂.arg) := by
      simp [Complex.log_im]
    rw [him]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> linarith [h1.1, h1.2,
      h2.1, h2.2]
  have hint_pos : 0 < (∫ y in (-ν)..ν, gbr y).re := by
    have hcomm : (∫ y in (-ν)..ν, Complex.reCLM (gbr y)) =
        Complex.reCLM (∫ y in (-ν)..ν, gbr y) :=
      Complex.reCLM.intervalIntegral_comp_comm (hgbr_cont.intervalIntegrable (-ν) ν)
    change 0 < Complex.reCLM (∫ y in (-ν)..ν, gbr y)
    rw [← hcomm]
    refine intervalIntegral.integral_pos (by dsimp [ν]; norm_num)
      (Complex.continuous_re.comp hgbr_cont).continuousOn
      (fun y _ ↦ (hgbr_re_pos y).le) ⟨0, ⟨by dsimp [ν]; norm_num, by dsimp [ν]; norm_num⟩,
        hgbr_re_pos 0⟩
  intro hEq
  rw [hlhs0, hcyc0, map_zero, hjump0, sub_zero, zero_add, Complex.ofReal_zero] at hEq
  have hrhs_eq : (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
        (Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) =
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂) / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y in (-ν)..ν, gbr y) := by
    have hcancel : (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
          Complex.I = (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂) / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [smul_eq_mul, ← mul_assoc, hcancel]
  rw [hrhs_eq] at hEq
  have hre := congrArg Complex.re hEq
  simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  have hc_pos : 0 < (kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂) / (2 * Real.pi) :=
    div_pos hkap_pos (mul_pos two_pos Real.pi_pos)
  linarith [mul_pos hc_pos hint_pos]

end TheoremThreeZZeroCounterexample

end Papers.arxiv_2305_07434
