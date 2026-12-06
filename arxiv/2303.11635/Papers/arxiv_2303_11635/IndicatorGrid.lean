module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Huo, Yasutaka Shimizu, "A tail estimate
   for empirical processes of multivariate Gaussian under general dependence", arXiv:2303.11635,
   https://arxiv.org/abs/2303.11635. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11635.Chaining
public import TauCeti.Probability.Quantile

/-!
# Centered Half-Line Indicators and Dyadic Quantile Grid Chaining Bounds

Metric geometry of centered half-line indicator classes `{t ↦ 1_{t ≤ x} - cdf γ x : x ∈ ℝ}` in
`L²(γ)` and finite-grid chaining expectations at dyadic quantile resolution `2^(-m)`.

## Main declarations

- **Centered indicator class**: `centeredIndicator`, `indicatorClass`,
  `memLp_centeredIndicator`, `integral_centeredIndicator`,
  `l2Dist_centeredIndicator_zero_eq_sqrt`, `l2Dist_centeredIndicator_eq_sqrt`,
  `instIsPointwiseMeasurableIndicatorClass`.
- **Dyadic finite grid & chaining bound**: `dyadicQuantile`, `dyadicGridFinset`,
  `empiricalProcessSize_dyadicGridFinset_le`, `exists_finset_indicator_chaining_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.11635v1`):
- Section 4, remark after Corollary 4.3 (line 181): `centeredIndicator`, `indicatorClass`.
- Section 5, Lemma 5.1 (lines 188–195): `dyadicGridFinset`,
  `empiricalProcessSize_dyadicGridFinset_le`, `exists_finset_indicator_chaining_bound`.

## Formalization Notes

In Section 5, Lemma 5.1 (`arXiv:2303.11635v1`, lines 188–195), the proof constructs $F_\delta$
at dyadic resolution $2^{-(m+1)} < \delta \le 2^{-m}$, which only achieves
$\sup_{f \in F} d(f, F_\delta) \le \sqrt{2\delta}$ in $L^2(\gamma)$ (exceeding $2\delta$ for small
$\delta > 0$; see `Counterexamples.l2Dist_centeredIndicator_dyadicGridFinset_gt`). However, the
existential statement of Lemma 5.1 holds literally with $L^2(\gamma)$ covering radius $2\delta$ by
choosing the finer dyadic scale $\delta' = 2\delta^2$ (`exists_finset_indicator_chaining_bound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_11635

/-! ### 1. Centered Half-Line Indicators and $L^2(\gamma)$ Geometry -/

/-- Centered half-line indicator `t ↦ 1_{t ≤ x} - cdf γ x` on `ℝ`. -/
def centeredIndicator (γ : Measure ℝ) (x : ℝ) (t : ℝ) : ℝ :=
  (Set.Iic x).indicator (1 : ℝ → ℝ) t - ProbabilityTheory.cdf γ x

lemma centeredIndicator_def (γ : Measure ℝ) (x : ℝ) (t : ℝ) :
    centeredIndicator γ x t =
      (Set.Iic x).indicator (1 : ℝ → ℝ) t - ProbabilityTheory.cdf γ x := by
  unfold centeredIndicator; rfl

/-- The class `{t ↦ 1_{t ≤ x} - cdf γ x : x ∈ ℝ}` of centered half-line indicators. -/
@[expose] def indicatorClass (γ : Measure ℝ) : Set (ℝ → ℝ) :=
  Set.range (centeredIndicator γ)

lemma indicatorClass_def (γ : Measure ℝ) :
    indicatorClass γ = Set.range (centeredIndicator γ) := by
  unfold indicatorClass; rfl

theorem measurable_centeredIndicator (γ : Measure ℝ) (x : ℝ) :
    Measurable (centeredIndicator γ x) :=
  (measurable_const.indicator measurableSet_Iic).sub measurable_const

theorem abs_centeredIndicator_le_one (γ : Measure ℝ) (x t : ℝ) :
    |centeredIndicator γ x t| ≤ 1 := by
  rw [centeredIndicator_def]
  have hind : (Set.Iic x).indicator (1 : ℝ → ℝ) t ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases ht : t ≤ x <;> simp [ht]
  have hcdf : ProbabilityTheory.cdf γ x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ProbabilityTheory.cdf_nonneg γ x, ProbabilityTheory.cdf_le_one γ x⟩
  rw [abs_le]
  constructor <;> linarith [hind.1, hind.2, hcdf.1, hcdf.2]

theorem memLp_centeredIndicator (γ : Measure ℝ) [IsProbabilityMeasure γ] (x : ℝ)
    (p : ℝ≥0∞) : MemLp (centeredIndicator γ x) p γ :=
  MemLp.of_bound (measurable_centeredIndicator γ x).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact abs_centeredIndicator_le_one γ x t)

theorem integral_centeredIndicator (γ : Measure ℝ) [IsProbabilityMeasure γ] (x : ℝ) :
    ∫ t, centeredIndicator γ x t ∂γ = 0 := by
  simp_rw [centeredIndicator_def]
  change ∫ t, ((Set.Iic x).indicator (fun _ : ℝ ↦ (1 : ℝ)) -
    fun _ : ℝ ↦ ProbabilityTheory.cdf γ x) t ∂γ = 0
  simp only [Pi.sub_apply]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (integrable_const (ProbabilityTheory.cdf γ x)),
    integral_indicator measurableSet_Iic]
  rw [setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul,
    ProbabilityTheory.cdf_eq_real, sub_self]

private lemma integral_sq_indicator_sub_const (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ t, (A.indicator (1 : ℝ → ℝ) t - γ.real A) ^ 2 ∂γ = γ.real A * (1 - γ.real A) := by
  have hint1 : Integrable (A.indicator (1 : ℝ → ℝ)) γ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hint2 : Integrable (fun t : ℝ ↦ A.indicator (1 : ℝ → ℝ) t ^ 2) γ := by
    refine hint1.congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ A <;> simp [ht]
  have h12 : Integrable (fun t : ℝ ↦ A.indicator (1 : ℝ → ℝ) t ^ 2 -
      2 * γ.real A * A.indicator (1 : ℝ → ℝ) t) γ :=
    hint2.sub (hint1.const_mul _)
  have hrew : (fun t : ℝ ↦ (A.indicator (1 : ℝ → ℝ) t - γ.real A) ^ 2) =
      fun t ↦ (A.indicator (1 : ℝ → ℝ) t ^ 2 - 2 * γ.real A * A.indicator (1 : ℝ → ℝ) t) +
        (γ.real A) ^ 2 := by
    ext t; ring
  rw [hrew, integral_add h12 (integrable_const _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul]
  have h1 : ∫ t, A.indicator (1 : ℝ → ℝ) t ∂γ = γ.real A := by
    rw [integral_indicator hA]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have h2 : ∫ t, A.indicator (1 : ℝ → ℝ) t ^ 2 ∂γ = γ.real A := by
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ A <;> simp [ht])
  rw [h2, h1, integral_const, probReal_univ, one_smul]
  ring

private lemma l2Dist_eq_sqrt_integral_sq {γ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    l2Dist γ f g = Real.sqrt (∫ t, (f t - g t) ^ 2 ∂γ) := by
  have hsub : MemLp (f - g) 2 γ := hf.sub hg
  have hsq : l2Dist γ f g ^ 2 = ∫ t, (f t - g t) ^ 2 ∂γ := by
    rw [l2Dist_def, ← toReal_eLpNorm, ← Lp.norm_toLp (f - g) hsub, hsub.norm_toLp_sq]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [← hsq, Real.sqrt_sq (l2Dist_nonneg γ f g)]

/-- Exact $L^2(\gamma)$ distance between `centeredIndicator γ x` and `0`. -/
theorem l2Dist_centeredIndicator_zero_eq_sqrt (γ : Measure ℝ) [IsProbabilityMeasure γ] (x : ℝ) :
    l2Dist γ (centeredIndicator γ x) 0 =
      Real.sqrt (ProbabilityTheory.cdf γ x * (1 - ProbabilityTheory.cdf γ x)) := by
  change l2Dist γ (centeredIndicator γ x) (fun _ ↦ 0) = _
  rw [l2Dist_eq_sqrt_integral_sq (memLp_centeredIndicator γ x 2) (memLp_const 0)]
  have hfun : (fun t ↦ (centeredIndicator γ x t - 0) ^ 2) =
      fun t ↦ ((Set.Iic x).indicator (1 : ℝ → ℝ) t - γ.real (Set.Iic x)) ^ 2 := by
    ext t
    simp [centeredIndicator_def, ProbabilityTheory.cdf_eq_real]
  rw [hfun, integral_sq_indicator_sub_const γ measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real]

theorem l2Dist_centeredIndicator_zero_le_sqrt (γ : Measure ℝ) [IsProbabilityMeasure γ] (x : ℝ) :
    l2Dist γ (centeredIndicator γ x) 0 ≤
      Real.sqrt (min (ProbabilityTheory.cdf γ x) (1 - ProbabilityTheory.cdf γ x)) := by
  rw [l2Dist_centeredIndicator_zero_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  have hc0 : 0 ≤ ProbabilityTheory.cdf γ x := ProbabilityTheory.cdf_nonneg γ x
  have hc1 : ProbabilityTheory.cdf γ x ≤ 1 := ProbabilityTheory.cdf_le_one γ x
  refine le_min ?_ ?_ <;> nlinarith

/-- Exact $L^2(\gamma)$ distance between two centered half-line indicators. -/
theorem l2Dist_centeredIndicator_eq_sqrt (γ : Measure ℝ) [IsProbabilityMeasure γ] (x y : ℝ) :
    l2Dist γ (centeredIndicator γ x) (centeredIndicator γ y) =
      Real.sqrt (|ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y| *
        (1 - |ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y|)) := by
  have hordered : ∀ a b : ℝ, a ≤ b →
      l2Dist γ (centeredIndicator γ a) (centeredIndicator γ b) =
        Real.sqrt ((ProbabilityTheory.cdf γ b - ProbabilityTheory.cdf γ a) *
          (1 - (ProbabilityTheory.cdf γ b - ProbabilityTheory.cdf γ a))) := by
    intro a b hab
    rw [l2Dist_comm, l2Dist_eq_sqrt_integral_sq
      (memLp_centeredIndicator γ b 2) (memLp_centeredIndicator γ a 2)]
    have hdiff : (fun t ↦ (centeredIndicator γ b t - centeredIndicator γ a t) ^ 2) =
        fun t ↦ ((Set.Ioc a b).indicator (1 : ℝ → ℝ) t - γ.real (Set.Ioc a b)) ^ 2 := by
      ext t
      have hind_eq : (Set.Iic b).indicator (1 : ℝ → ℝ) t - (Set.Iic a).indicator (1 : ℝ → ℝ) t =
          (Set.Ioc a b).indicator (1 : ℝ → ℝ) t := by
        by_cases htb : t ≤ b
        · by_cases hta : t ≤ a
          · simp [htb, hta]
          · simp [htb, hta, Set.mem_Ioc, not_le.mp hta]
        · by_cases hta : t ≤ a
          · linarith
          · simp [htb, hta]
      rw [centeredIndicator_def, centeredIndicator_def, Measure.measureReal_Ioc_eq_cdf_sub γ hab]
      have hlin : (Set.Iic b).indicator (1 : ℝ → ℝ) t - ProbabilityTheory.cdf γ b -
          ((Set.Iic a).indicator (1 : ℝ → ℝ) t - ProbabilityTheory.cdf γ a) =
          (Set.Ioc a b).indicator (1 : ℝ → ℝ) t -
            (ProbabilityTheory.cdf γ b - ProbabilityTheory.cdf γ a) := by
        rw [← hind_eq]; ring
      rw [hlin]
    rw [hdiff, integral_sq_indicator_sub_const γ measurableSet_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub γ hab]
  rcases le_total x y with hxy | hyx
  · rw [hordered x y hxy, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf γ hxy))]
  · rw [l2Dist_comm, hordered y x hyx,
      abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf γ hyx))]

theorem l2Dist_centeredIndicator_le_sqrt (γ : Measure ℝ) [IsProbabilityMeasure γ] (x y : ℝ) :
    l2Dist γ (centeredIndicator γ x) (centeredIndicator γ y) ≤
      Real.sqrt |ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y| := by
  rw [l2Dist_centeredIndicator_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  have h0 : 0 ≤ |ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y| := abs_nonneg _
  nlinarith

private lemma strictMono_cdf_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono (ProbabilityTheory.cdf (gaussianReal 0 v)) := by
  have _ : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  intro x y hxy
  have hpos : 0 < (gaussianReal 0 v) (Set.Ioc x y) := by
    rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioc]
    refine (setLIntegral_pos_iff (measurable_gaussianPDF 0 v)).mpr ?_
    have hsub : Set.Ioc x y ⊆ Function.support (gaussianPDF 0 v) ∩ Set.Ioc x y := fun z hz ↦
      ⟨Function.mem_support.mpr (gaussianPDF_pos 0 hv z).ne', hz⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioc, hxy]) (measure_mono hsub)
  have hreal : 0 < (gaussianReal 0 v).real (Set.Ioc x y) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [Measure.measureReal_Ioc_eq_cdf_sub _ hxy.le] at hreal
  linarith

private lemma ae_eq_centeredIndicator_iff_of_strictMono {γ : Measure ℝ} [IsProbabilityMeasure γ]
    (hmono : StrictMono (ProbabilityTheory.cdf γ))
    (hpos : ∀ z : ℝ, 0 < ProbabilityTheory.cdf γ z)
    (hlt1 : ∀ z : ℝ, ProbabilityTheory.cdf γ z < 1) {x y : ℝ} :
    centeredIndicator γ x =ᵐ[γ] centeredIndicator γ y ↔ x = y := by
  refine ⟨fun hae ↦ ?_, fun h ↦ h ▸ EventuallyEq.rfl⟩
  have h0 : l2Dist γ (centeredIndicator γ x) (centeredIndicator γ y) = 0 :=
    l2Dist_eq_zero_of_ae_eq hae
  rw [l2Dist_centeredIndicator_eq_sqrt, Real.sqrt_eq_zero'] at h0
  have hd_lt : |ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y| < 1 := by
    have hx0 := hpos x
    have hx1 := hlt1 x
    have hy0 := hpos y
    have hy1 := hlt1 y
    rw [abs_lt]; constructor <;> linarith
  have habs0 : |ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y| = 0 := by
    by_contra hne
    have hpos_d : 0 < |ProbabilityTheory.cdf γ x - ProbabilityTheory.cdf γ y| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    nlinarith
  exact hmono.injective (sub_eq_zero.mp (abs_eq_zero.mp habs0))

/-- Right-sequential convergence of `centeredIndicator γ x t` along rational approximations. -/
theorem tendsto_centeredIndicator_rat_right (γ : Measure ℝ) (x : ℝ) :
    ∃ q : ℕ → ℚ, (∀ r, x ≤ (q r : ℝ)) ∧
      ∀ t : ℝ, Tendsto (fun r : ℕ ↦ centeredIndicator γ (q r) t) atTop
        (𝓝 (centeredIndicator γ x t)) := by
  have hex : ∀ r : ℕ, ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < x + 1 / ((r : ℝ) + 1) := fun r ↦
    exists_rat_btwn (lt_add_of_pos_right x (by positivity))
  choose q hq using hex
  have hxq : ∀ r : ℕ, x ≤ (q r : ℝ) := fun r ↦ (hq r).1.le
  refine ⟨q, hxq, fun t ↦ ?_⟩
  have hq_lim : Tendsto (fun r : ℕ ↦ (q r : ℝ)) atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun r : ℕ ↦ x + 1 / ((r : ℝ) + 1))
      (by simpa [one_div] using
        (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall hxq) (Eventually.of_forall fun r ↦ (hq r).2.le)
  have hq_nhds : Tendsto (fun r : ℕ ↦ (q r : ℝ)) atTop (𝓝[≥] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      (Eventually.of_forall hxq)
  have hcdf_lim : Tendsto (fun r : ℕ ↦ ProbabilityTheory.cdf γ (q r)) atTop
      (𝓝 (ProbabilityTheory.cdf γ x)) :=
    ((ProbabilityTheory.cdf γ).right_continuous x).tendsto.comp hq_nhds
  have hind_lim : Tendsto (fun r : ℕ ↦ (Set.Iic (q r : ℝ)).indicator (1 : ℝ → ℝ) t) atTop
      (𝓝 ((Set.Iic x).indicator (1 : ℝ → ℝ) t)) := by
    by_cases htx : t ≤ x
    · have hev : ∀ r : ℕ, (Set.Iic (q r : ℝ)).indicator (1 : ℝ → ℝ) t = 1 := fun r ↦
        Set.indicator_of_mem (Set.mem_Iic.mpr (htx.trans (hxq r))) _
      simp_rw [hev, Set.indicator_of_mem (Set.mem_Iic.mpr htx), Pi.one_apply]
      exact tendsto_const_nhds
    · have hxt : 0 < t - x := sub_pos.mpr (not_le.mp htx)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - x))
      have hev : ∀ᶠ r in atTop, (Set.Iic (q r : ℝ)).indicator (1 : ℝ → ℝ) t = 0 := by
        filter_upwards [eventually_ge_atTop N] with r hr
        have h1 : 1 / ((r : ℝ) + 1) < t - x := by
          rw [div_lt_iff₀ (by positivity)]
          have hN_le : (N : ℝ) ≤ r := Nat.cast_le.mpr hr
          have hlt : 1 < (N : ℝ) * (t - x) := (div_lt_iff₀ hxt).mp hN
          nlinarith
        have hqr_lt : (q r : ℝ) < t := by linarith [(hq r).2]
        exact Set.indicator_of_notMem (Set.notMem_Iic.mpr hqr_lt) _
      rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr (not_le.mp htx))]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simp_rw [centeredIndicator_def]
  exact hind_lim.sub hcdf_lim

/-- Every centered half-line indicator class `indicatorClass γ` is pointwise sequentially
separable (approximated everywhere on `ℝ` from the right by rational thresholds). -/
instance instIsPointwiseMeasurableIndicatorClass (γ : Measure ℝ) :
    IsPointwiseMeasurable (indicatorClass γ) := by
  refine ⟨⟨Set.range (fun q : ℚ ↦ centeredIndicator γ q), ?_, Set.countable_range _, ?_⟩⟩
  · rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨q, _, hlim⟩ := tendsto_centeredIndicator_rat_right γ x
    exact ⟨fun r ↦ centeredIndicator γ (q r), fun r ↦ ⟨q r, rfl⟩, hlim⟩

/-! ### 2. Dyadic Quantile Grid and Finite-Grid Chaining Bound (Lemma 5.1) -/

/-- The `j`-th `2^m`-dyadic quantile `γ.quantile (j / 2^m)` of a probability measure `γ` on `ℝ`. -/
def dyadicQuantile (γ : Measure ℝ) (m j : ℕ) : ℝ :=
  γ.quantile ((j : ℝ) / (2 : ℝ) ^ m)

lemma dyadicQuantile_def (γ : Measure ℝ) (m j : ℕ) :
    dyadicQuantile γ m j = γ.quantile ((j : ℝ) / (2 : ℝ) ^ m) := by
  unfold dyadicQuantile; rfl

/-- Finite dyadic grid of centered indicators `{centeredIndicator γ (dyadicQuantile γ m j) :
0 < j < 2^m}` at dyadic resolution `2^(-m)`. -/
def dyadicGridFinset (γ : Measure ℝ) (m : ℕ) : Finset (ℝ → ℝ) := by
  classical
  exact (Finset.Ioo 0 (2 ^ m)).image (fun j ↦ centeredIndicator γ (dyadicQuantile γ m j))

lemma dyadicGridFinset_def (γ : Measure ℝ) (m : ℕ) :
    dyadicGridFinset γ m = by
      classical
      exact (Finset.Ioo 0 (2 ^ m)).image (fun j ↦ centeredIndicator γ (dyadicQuantile γ m j)) := by
  unfold dyadicGridFinset; rfl

theorem dyadicGridFinset_subset_indicatorClass (γ : Measure ℝ) (m : ℕ) :
    (dyadicGridFinset γ m : Set (ℝ → ℝ)) ⊆ indicatorClass γ := by
  classical
  rw [dyadicGridFinset_def]
  rintro _ hg
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
  exact ⟨dyadicQuantile γ m j, rfl⟩

theorem card_dyadicGridFinset_le (γ : Measure ℝ) (m : ℕ) :
    (dyadicGridFinset γ m).card ≤ 2 ^ m := by
  classical
  rw [dyadicGridFinset_def]
  exact Finset.card_image_le.trans (by simp [Nat.card_Ioo])

/-- Exact CDF value `j / 2^m` at the `j`-th dyadic quantile for an atomless probability measure. -/
theorem cdf_dyadicQuantile_eq {γ : Measure ℝ} [IsProbabilityMeasure γ]
    [NullSingletonClass γ] {m j : ℕ} (hj0 : 0 < j) (hjm : j < 2 ^ m) :
    ProbabilityTheory.cdf γ (dyadicQuantile γ m j) = (j : ℝ) / (2 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine Measure.cdf_quantile_of_noAtoms γ (div_pos (Nat.cast_pos.mpr hj0) hm_pos) ?_
  rw [div_lt_one hm_pos]; exact_mod_cast hjm

private def dyadicNet (γ : Measure ℝ) (m k : ℕ) : Finset (ℝ → ℝ) := by
  classical
  exact if k = 0 then {0} else insert 0 (dyadicGridFinset γ (min k m))

private lemma dyadicNet_zero (γ : Measure ℝ) (m : ℕ) : dyadicNet γ m 0 = {0} := by
  unfold dyadicNet; simp

private lemma dyadicNet_of_pos (γ : Measure ℝ) (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    dyadicNet γ m k = by
      classical
      exact insert 0 (dyadicGridFinset γ (min k m)) := by
  unfold dyadicNet; simp [hk]

private lemma dyadicNet_subset_top (γ : Measure ℝ) (m k : ℕ) :
    dyadicNet γ m k ⊆ by
      classical
      exact insert 0 (dyadicGridFinset γ m) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; simp [dyadicNet_zero]
  · rw [dyadicNet_of_pos γ m hk0]
    refine Finset.insert_subset_insert 0 ?_
    rw [dyadicGridFinset_def, dyadicGridFinset_def]
    rintro _ hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hj0, hjk⟩ := Finset.mem_Ioo.mp hj
    have hmin : min k m ≤ m := Nat.min_le_right k m
    have hj_prod0 : 0 < j * 2 ^ (m - min k m) := Nat.mul_pos hj0 (Nat.two_pow_pos _)
    have hj_prodm : j * 2 ^ (m - min k m) < 2 ^ m := by
      calc j * 2 ^ (m - min k m) < 2 ^ min k m * 2 ^ (m - min k m) :=
            Nat.mul_lt_mul_of_pos_right hjk (Nat.two_pow_pos _)
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hmin]
    have hq_eq : dyadicQuantile γ (min k m) j = dyadicQuantile γ m (j * 2 ^ (m - min k m)) := by
      rw [dyadicQuantile_def, dyadicQuantile_def]
      congr 1; push_cast
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ min k m * (2 : ℝ) ^ (m - min k m) := by
        rw [← pow_add, Nat.add_sub_of_le hmin]
      rw [hpow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ min k m).ne',
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - min k m)).ne']
    rw [hq_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨hj_prod0, hj_prodm⟩)

private lemma sqrt_mul_one_sub_le_iff {a b : ℝ} (_ha0 : 0 ≤ a) (_ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    Real.sqrt (a * (1 - a)) ≤ Real.sqrt (b * (1 - b)) ↔ a ≤ b ∨ 1 - b ≤ a := by
  rw [Real.sqrt_le_sqrt_iff (by nlinarith)]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    nlinarith
  · rintro (hab | hba) <;> nlinarith

private def dyadicPt (γ : Measure ℝ) (L r : ℕ) : ℝ → ℝ :=
  if _h : 0 < r ∧ r < 2 ^ L then centeredIndicator γ (dyadicQuantile γ L r) else 0

private lemma dyadicPt_mem_net (γ : Measure ℝ) {m L r : ℕ} (hL0 : L ≠ 0) (hLm : L ≤ m) :
    dyadicPt γ L r ∈ dyadicNet γ m L := by
  classical
  dsimp only [dyadicPt]; split_ifs with h
  · rw [dyadicNet_of_pos γ m hL0, Nat.min_eq_left hLm, dyadicGridFinset_def]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr h))
  · simp [dyadicNet_of_pos γ m hL0]

private lemma l2Dist_of_quantile_dyadicPt {γ : Measure ℝ} {L r : ℕ} (hr : r ≤ 2 ^ L) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → ℝ}
    (hf0 : l2Dist γ f 0 = Real.sqrt (p * (1 - p)))
    (hfu : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
      l2Dist γ f (centeredIndicator γ (dyadicQuantile γ M s)) =
        Real.sqrt (|p - (s : ℝ) / (2 : ℝ) ^ M| * (1 - |p - (s : ℝ) / (2 : ℝ) ^ M|))) :
    l2Dist γ f (dyadicPt γ L r) =
      Real.sqrt (|p - (r : ℝ) / (2 : ℝ) ^ L| * (1 - |p - (r : ℝ) / (2 : ℝ) ^ L|)) := by
  dsimp only [dyadicPt]; split_ifs with h
  · exact hfu h.1 h.2
  · have hcases : r = 0 ∨ r = 2 ^ L := by omega
    rcases hcases with rfl | rfl
    · rw [Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg hp0, hf0]
    · have hL_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have hdiv1 : ((2 ^ L : ℕ) : ℝ) / (2 : ℝ) ^ L = 1 := by push_cast; exact div_self hL_pos.ne'
      rw [hdiv1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp1), hf0]
      congr 1; ring

private lemma l2Dist_dyadicPt_le_sqrt {γ : Measure ℝ} [IsProbabilityMeasure γ]
    [NullSingletonClass γ] {L₁ r₁ L₂ r₂ : ℕ} (hr₁ : r₁ ≤ 2 ^ L₁) (hr₂ : r₂ ≤ 2 ^ L₂) :
    l2Dist γ (dyadicPt γ L₁ r₁) (dyadicPt γ L₂ r₂) ≤
      Real.sqrt |(r₁ : ℝ) / (2 : ℝ) ^ L₁ - (r₂ : ℝ) / (2 : ℝ) ^ L₂| := by
  have hp0 : 0 ≤ (r₁ : ℝ) / (2 : ℝ) ^ L₁ := by positivity
  have hp1 : (r₁ : ℝ) / (2 : ℝ) ^ L₁ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hr₁
  have hf0 : l2Dist γ (dyadicPt γ L₁ r₁) 0 =
      Real.sqrt (((r₁ : ℝ) / (2 : ℝ) ^ L₁) * (1 - (r₁ : ℝ) / (2 : ℝ) ^ L₁)) := by
    dsimp only [dyadicPt]; split_ifs with h
    · rw [l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq h.1 h.2]
    · have hcases : r₁ = 0 ∨ r₁ = 2 ^ L₁ := by omega
      rcases hcases with rfl | rfl
      · simp [l2Dist_self]
      · have hL_pos : (0 : ℝ) < (2 : ℝ) ^ L₁ := by positivity
        have hdiv1 : ((2 ^ L₁ : ℕ) : ℝ) / (2 : ℝ) ^ L₁ = 1 := by
          push_cast; exact div_self hL_pos.ne'
        rw [hdiv1]; simp [l2Dist_self]
  have hfu : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
      l2Dist γ (dyadicPt γ L₁ r₁) (centeredIndicator γ (dyadicQuantile γ M s)) =
        Real.sqrt (|(r₁ : ℝ) / (2 : ℝ) ^ L₁ - (s : ℝ) / (2 : ℝ) ^ M| *
          (1 - |(r₁ : ℝ) / (2 : ℝ) ^ L₁ - (s : ℝ) / (2 : ℝ) ^ M|)) := by
    intro M s hs0 hsM
    dsimp only [dyadicPt]; split_ifs with h
    · rw [l2Dist_centeredIndicator_eq_sqrt, cdf_dyadicQuantile_eq h.1 h.2,
        cdf_dyadicQuantile_eq hs0 hsM]
    · have hcases : r₁ = 0 ∨ r₁ = 2 ^ L₁ := by omega
      rcases hcases with rfl | rfl
      · rw [l2Dist_comm, l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq hs0 hsM,
          Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      · have hL_pos : (0 : ℝ) < (2 : ℝ) ^ L₁ := by positivity
        have hdiv1 : ((2 ^ L₁ : ℕ) : ℝ) / (2 : ℝ) ^ L₁ = 1 := by
          push_cast; exact div_self hL_pos.ne'
        rw [l2Dist_comm, l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq hs0 hsM,
          hdiv1, abs_of_nonneg (sub_nonneg.mpr (by
            rw [div_le_one (by positivity)]; exact_mod_cast hsM.le))]
        congr 1; ring
  rw [l2Dist_of_quantile_dyadicPt hr₂ hp0 hp1 hf0 hfu]
  refine Real.sqrt_le_sqrt ?_
  have h0 : 0 ≤ |(r₁ : ℝ) / (2 : ℝ) ^ L₁ - (r₂ : ℝ) / (2 : ℝ) ^ L₂| := abs_nonneg _
  nlinarith

private lemma closestInNet_dyadicNet_mem_pair {γ : Measure ℝ} {m L i : ℕ} (hL1 : 1 ≤ L)
    (hLm : L ≤ m) (hi : i < 2 ^ L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hil : (i : ℝ) / (2 : ℝ) ^ L ≤ p) (hir : p ≤ ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L)
    {f : ℝ → ℝ}
    (hf0 : l2Dist γ f 0 = Real.sqrt (p * (1 - p)))
    (hfu : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
      l2Dist γ f (centeredIndicator γ (dyadicQuantile γ M s)) =
        Real.sqrt (|p - (s : ℝ) / (2 : ℝ) ^ M| * (1 - |p - (s : ℝ) / (2 : ℝ) ^ M|))) :
    closestInNet γ (dyadicNet γ m L) f = dyadicPt γ L i ∨
      closestInNet γ (dyadicNet γ m L) f = dyadicPt γ L (i + 1) := by
  have hL0 : L ≠ 0 := by omega
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h2L_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hL1
    exact_mod_cast this
  have hpow1 : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by rw [pow_succ]; ring
  let cand : ℝ → ℝ := if p - (i : ℝ) / (2 : ℝ) ^ L ≤ ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L - p
    then dyadicPt γ L i else dyadicPt γ L (i + 1)
  have hcand_mem : cand ∈ dyadicNet γ m L := by
    dsimp only [cand]; split_ifs
    · exact dyadicPt_mem_net γ hL0 hLm
    · exact dyadicPt_mem_net γ hL0 hLm
  have h1_le_2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := by linarith
  have hinv_le1 : 1 / (2 : ℝ) ^ L ≤ 1 := by rw [div_le_one hL_pos]; exact h1_le_2L
  have hhalf_le : (1 / (2 : ℝ) ^ L) / 2 ≤ 1 / 2 :=
    div_le_div_of_nonneg_right hinv_le1 zero_le_two
  have hcand_dist : l2Dist γ f cand ≤
      Real.sqrt ((1 / (2 : ℝ) ^ (L + 1)) * (1 - 1 / (2 : ℝ) ^ (L + 1))) := by
    dsimp only [cand]; split_ifs with hside
    · rw [l2Dist_of_quantile_dyadicPt hi.le hp0 hp1 hf0 hfu]
      have hd : |p - (i : ℝ) / (2 : ℝ) ^ L| ≤ 1 / (2 : ℝ) ^ (L + 1) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hil)]
        have hsum : (p - (i : ℝ) / (2 : ℝ) ^ L) +
            (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L - p) = 1 / (2 : ℝ) ^ L := by
          push_cast; field_simp [hL_pos.ne']; ring
        rw [hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div]; linarith
      exact (sqrt_mul_one_sub_le_iff (abs_nonneg _)
        (by
          rw [abs_le]
          constructor <;> linarith [show (0 : ℝ) ≤ (i : ℝ) / (2 : ℝ) ^ L by positivity,
            show (i : ℝ) / (2 : ℝ) ^ L ≤ 1 by rw [div_le_one hL_pos]; exact_mod_cast hi.le])
        (by positivity)
        (by
          rw [hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div]
          exact hhalf_le)).mpr (Or.inl hd)
    · rw [l2Dist_of_quantile_dyadicPt hi hp0 hp1 hf0 hfu]
      have hd : |p - ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L| ≤ 1 / (2 : ℝ) ^ (L + 1) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hir)]
        have hsum : (p - (i : ℝ) / (2 : ℝ) ^ L) +
            (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L - p) = 1 / (2 : ℝ) ^ L := by
          push_cast; field_simp [hL_pos.ne']; ring
        rw [hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div]; linarith
      exact (sqrt_mul_one_sub_le_iff (abs_nonneg _)
        (by
          rw [abs_le]
          constructor <;> linarith [show (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L by positivity,
            show ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ 1 by
              rw [div_le_one hL_pos]; exact_mod_cast hi])
        (by positivity)
        (by
          rw [hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div]
          exact hhalf_le)).mpr (Or.inl hd)
  have hbest_mem := closestInNet_mem (γ := γ)
    (by simp [dyadicNet_of_pos γ m hL0] : (dyadicNet γ m L).Nonempty) f
  have hbest_eq : ∃ r ≤ 2 ^ L, closestInNet γ (dyadicNet γ m L) f = dyadicPt γ L r := by
    classical
    have hnet_eq : dyadicNet γ m L =
        insert 0 ((Finset.Ioo 0 (2 ^ L)).image
          (fun j ↦ centeredIndicator γ (dyadicQuantile γ L j))) := by
      rw [dyadicNet_of_pos γ m hL0, Nat.min_eq_left hLm, dyadicGridFinset_def]
    rw [hnet_eq] at hbest_mem ⊢
    rcases Finset.mem_insert.mp hbest_mem with h0 | hg
    · exact ⟨0, Nat.zero_le _, by rw [h0]; simp [dyadicPt]⟩
    · obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hg
      obtain ⟨hr0, hrL⟩ := Finset.mem_Ioo.mp hr
      refine ⟨r, hrL.le, ?_⟩
      rw [← hreq]; simp [dyadicPt, hr0, hrL]
  obtain ⟨r, hr_le, hbest_pt⟩ := hbest_eq
  have hle_b := (l2Dist_closestInNet_le (γ := γ) (S := dyadicNet γ m L) (f := f) hcand_mem).trans
    hcand_dist
  rw [hbest_pt, l2Dist_of_quantile_dyadicPt hr_le hp0 hp1 hf0 hfu] at hle_b
  have hr_abs_le1 : |p - (r : ℝ) / (2 : ℝ) ^ L| ≤ 1 := by
    have hr0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ L := by positivity
    have hr1 : (r : ℝ) / (2 : ℝ) ^ L ≤ 1 := by rw [div_le_one hL_pos]; exact_mod_cast hr_le
    rw [abs_le]; constructor <;> linarith
  rcases (sqrt_mul_one_sub_le_iff (abs_nonneg _) hr_abs_le1 (by positivity)
    (by rw [hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div]; exact hhalf_le)).mp hle_b with
      hnear | hfar
  · rw [abs_le, hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div] at hnear
    have hmul1 : (i : ℝ) ≤ (2 : ℝ) ^ L * p :=
      ((div_le_iff₀ hL_pos).mp hil).trans_eq (mul_comm p _)
    have hmul2 : (2 : ℝ) ^ L * p ≤ ((i + 1 : ℕ) : ℝ) := by
      rw [mul_comm]; exact (le_div_iff₀ hL_pos).mp hir
    have hr_lo : (i : ℝ) - 1 / 2 ≤ (r : ℝ) := by
      have h1 := (le_div_iff₀ hL_pos).mp
        (show p - (1 / (2 : ℝ) ^ L) / 2 ≤ (r : ℝ) / (2 : ℝ) ^ L by linarith [hnear.1])
      have h2 : (p - (1 / (2 : ℝ) ^ L) / 2) * (2 : ℝ) ^ L = (2 : ℝ) ^ L * p - 1 / 2 := by
        field_simp [hL_pos.ne']
      linarith
    have hr_hi : (r : ℝ) ≤ ((i + 1 : ℕ) : ℝ) + 1 / 2 := by
      have h1 := (div_le_iff₀ hL_pos).mp
        (show (r : ℝ) / (2 : ℝ) ^ L ≤ p + (1 / (2 : ℝ) ^ L) / 2 by linarith [hnear.2])
      have h2 : (p + (1 / (2 : ℝ) ^ L) / 2) * (2 : ℝ) ^ L = (2 : ℝ) ^ L * p + 1 / 2 := by
        field_simp [hL_pos.ne']
      linarith
    have hri : i ≤ r := by
      by_contra hlt
      have : ((r + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; linarith
    have hri1 : r ≤ i + 1 := by
      by_contra hgt
      have : ((i + 2 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this hr_hi; linarith
    rcases (show r = i ∨ r = i + 1 by omega) with rfl | rfl
    · exact Or.inl hbest_pt
    · exact Or.inr hbest_pt
  · rw [hpow1, mul_comm 2 ((2 : ℝ) ^ L), div_mul_eq_div_div] at hfar
    have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ L := by positivity
    have hr0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ L := by positivity
    have hr1 : (r : ℝ) / (2 : ℝ) ^ L ≤ 1 := by rw [div_le_one hL_pos]; exact_mod_cast hr_le
    rcases le_abs.mp hfar with hpos | hneg
    · have hr_eq0 : r = 0 := by
        by_contra hr_ne
        have hr_ge1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
        have : 1 / (2 : ℝ) ^ L ≤ (r : ℝ) / (2 : ℝ) ^ L := by gcongr; exact_mod_cast hr_ge1
        linarith
      subst hr_eq0
      have hi1_top : i + 1 = 2 ^ L := by
        by_contra hne
        have : ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ 1 - 1 / (2 : ℝ) ^ L := by
          rw [div_le_iff₀ hL_pos, sub_mul, one_mul, one_div_mul_cancel hL_pos.ne']
          have hcast : ((i + 1 : ℕ) : ℝ) + 1 ≤ ((2 ^ L : ℕ) : ℝ) := by
            exact_mod_cast (show i + 1 + 1 ≤ 2 ^ L by omega)
          push_cast at hcast ⊢; linarith
        linarith
      have hpt_eq : dyadicPt γ L 0 = dyadicPt γ L (i + 1) := by rw [hi1_top]; simp [dyadicPt]
      exact Or.inr (hbest_pt.trans hpt_eq)
    · have hr_top : r = 2 ^ L := by
        by_contra hr_ne
        have : (r : ℝ) / (2 : ℝ) ^ L ≤ 1 - 1 / (2 : ℝ) ^ L := by
          rw [div_le_iff₀ hL_pos, sub_mul, one_mul, one_div_mul_cancel hL_pos.ne']
          have hcast : (r : ℝ) + 1 ≤ ((2 ^ L : ℕ) : ℝ) := by
            exact_mod_cast (show r + 1 ≤ 2 ^ L by omega)
          push_cast at hcast ⊢; linarith
        linarith
      have hi_eq0 : i = 0 := by
        by_contra hi_ne
        have hi_ge1 : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
        have : 1 / (2 : ℝ) ^ L ≤ (i : ℝ) / (2 : ℝ) ^ L := by gcongr; exact_mod_cast hi_ge1
        linarith
      have hpt_eq : dyadicPt γ L r = dyadicPt γ L i := by rw [hr_top, hi_eq0]; simp [dyadicPt]
      exact Or.inl (hbest_pt.trans hpt_eq)

private lemma dyadicNet_step_dist_le {γ : Measure ℝ} [IsProbabilityMeasure γ]
    [NullSingletonClass γ] {m k : ℕ} (hkm : k < m)
    {f : ℝ → ℝ} (hf : f ∈ by
      classical
      exact insert 0 (dyadicGridFinset γ m)) :
    l2Dist γ (closestInNet γ (dyadicNet γ m (k + 1)) f)
      (closestInNet γ (dyadicNet γ m k) f) ≤ (1 / Real.sqrt 2) ^ k := by
  classical
  have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hmin1 : min (k + 1) m = k + 1 := Nat.min_eq_left hkm
  have hsqrt_pow : (1 / Real.sqrt 2) ^ k = Real.sqrt ((1 / 2 : ℝ) ^ k) := by
    rw [← Real.sqrt_sq (pow_nonneg (by positivity) k), ← pow_mul, mul_comm k 2, pow_mul,
      div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hpair_bound : ∀ {i r₁ r₂ : ℕ}, i < 2 ^ k → r₁ ≤ 2 * i + 2 → r₂ ≤ i + 1 →
      (2 * i ≤ r₁) → (i ≤ r₂) →
      l2Dist γ (dyadicPt γ (k + 1) r₁) (dyadicPt γ k r₂) ≤ (1 / Real.sqrt 2) ^ k := by
    intro i r₁ r₂ hi hr₁_hi hr₂_hi hr₁_lo hr₂_lo
    rw [hsqrt_pow]
    refine (l2Dist_dyadicPt_le_sqrt (by omega) (by omega)).trans (Real.sqrt_le_sqrt ?_)
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    have hdiff : |(r₁ : ℝ) / (2 : ℝ) ^ (k + 1) - (r₂ : ℝ) / (2 : ℝ) ^ k| =
        |(r₁ : ℝ) - 2 * (r₂ : ℝ)| / (2 : ℝ) ^ (k + 1) := by
      have h1 : (r₁ : ℝ) / (2 : ℝ) ^ (k + 1) - (r₂ : ℝ) / (2 : ℝ) ^ k =
          ((r₁ : ℝ) - 2 * (r₂ : ℝ)) / (2 : ℝ) ^ (k + 1) := by
        rw [hpow_k1]; field_simp [hk_pos.ne']
      have hpos_k1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      rw [h1, abs_div, abs_of_pos hpos_k1]
    rw [hdiff, one_div_pow, one_div, inv_eq_one_div, hpow_k1,
      div_le_div_iff₀ (by positivity) hk_pos, one_mul]
    have hr1_lo' : ((2 * i : ℕ) : ℝ) ≤ (r₁ : ℝ) := Nat.cast_le.mpr hr₁_lo
    have hr1_hi' : (r₁ : ℝ) ≤ ((2 * i + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hr₁_hi
    have hr2_lo' : (i : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr₂_lo
    have hr2_hi' : (r₂ : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hr₂_hi
    push_cast at hr1_lo' hr1_hi' hr2_hi'
    refine mul_le_mul_of_nonneg_right ?_ hk_pos.le
    rw [abs_le]; constructor <;> nlinarith
  rcases Finset.mem_insert.mp hf with rfl | hf'
  · have h0_eq : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
        l2Dist γ 0 (centeredIndicator γ (dyadicQuantile γ M s)) =
          Real.sqrt (|(0 : ℝ) - (s : ℝ) / (2 : ℝ) ^ M| *
            (1 - |(0 : ℝ) - (s : ℝ) / (2 : ℝ) ^ M|)) := fun {M s} hs0 hsM ↦ by
      rw [l2Dist_comm, l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq hs0 hsM,
        zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hc1 := closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k + 1) (i := 0)
      (by omega) hkm (Nat.two_pow_pos _) le_rfl zero_le_one (by simp) (by positivity)
      (f := 0) (by simp [l2Dist_self]) h0_eq
    by_cases hk0 : k = 0
    · subst hk0
      have hc0 : closestInNet γ (dyadicNet γ m 0) 0 = dyadicPt γ 0 0 := by
        have hm := closestInNet_mem (γ := γ)
          (by simp [dyadicNet_zero] : (dyadicNet γ m 0).Nonempty) (0 : ℝ → ℝ)
        rw [dyadicNet_zero, Finset.mem_singleton] at hm
        exact hm.trans (by simp [dyadicPt])
      rw [hc0]
      rcases hc1 with h1 | h2
      · rw [h1]; exact hpair_bound zero_lt_one (by omega) (by omega) (Nat.zero_le _) le_rfl
      · rw [h2]; exact hpair_bound zero_lt_one (by omega) (by omega) (Nat.zero_le _) le_rfl
    · have hc0 := closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k) (i := 0)
        (Nat.pos_of_ne_zero hk0) hkm.le (Nat.two_pow_pos _) le_rfl zero_le_one (by simp)
        (by positivity) (f := 0) (by simp [l2Dist_self]) h0_eq
      rcases hc1 with h1 | h2 <;> rcases hc0 with h3 | h4
      · rw [h1, h3]; exact hpair_bound (Nat.two_pow_pos k) (by omega) (by omega)
          (Nat.zero_le _) (Nat.zero_le _)
      · rw [h1, h4]; exact hpair_bound (Nat.two_pow_pos k) (by omega) (by omega)
          (Nat.zero_le _) (Nat.zero_le _)
      · rw [h2, h3]; exact hpair_bound (Nat.two_pow_pos k) (by omega) (by omega)
          (Nat.zero_le _) (Nat.zero_le _)
      · rw [h2, h4]; exact hpair_bound (Nat.two_pow_pos k) (by omega) (by omega)
          (Nat.zero_le _) (Nat.zero_le _)
  · rw [dyadicGridFinset_def] at hf'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
    let p : ℝ := (j : ℝ) / (2 : ℝ) ^ m
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast hjm.le
    have hf0 : l2Dist γ (centeredIndicator γ (dyadicQuantile γ m j)) 0 =
        Real.sqrt (p * (1 - p)) := by
      rw [l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq hj0 hjm]
    have hfu : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
        l2Dist γ (centeredIndicator γ (dyadicQuantile γ m j))
          (centeredIndicator γ (dyadicQuantile γ M s)) =
          Real.sqrt (|p - (s : ℝ) / (2 : ℝ) ^ M| * (1 - |p - (s : ℝ) / (2 : ℝ) ^ M|)) :=
      fun {M s} hs0 hsM ↦ by
        rw [l2Dist_centeredIndicator_eq_sqrt, cdf_dyadicQuantile_eq hj0 hjm,
          cdf_dyadicQuantile_eq hs0 hsM]
    by_cases hk0 : k = 0
    · subst hk0
      have hc0 : closestInNet γ (dyadicNet γ m 0)
          (centeredIndicator γ (dyadicQuantile γ m j)) = dyadicPt γ 0 0 := by
        have hm := closestInNet_mem (γ := γ)
          (by simp [dyadicNet_zero] : (dyadicNet γ m 0).Nonempty)
          (centeredIndicator γ (dyadicQuantile γ m j))
        rw [dyadicNet_zero, Finset.mem_singleton] at hm
        exact hm.trans (by simp [dyadicPt])
      have hc1_mem := closestInNet_mem (γ := γ)
        (by simp [dyadicNet_of_pos γ m one_ne_zero] : (dyadicNet γ m 1).Nonempty)
        (centeredIndicator γ (dyadicQuantile γ m j))
      have hnet1 : dyadicNet γ m 1 = insert 0 {dyadicPt γ 1 1} := by
        rw [dyadicNet_of_pos γ m one_ne_zero, Nat.min_eq_left (by omega : 1 ≤ m),
          dyadicGridFinset_def]
        have hioo : Finset.Ioo 0 (2 ^ 1) = {1} := by decide
        rw [hioo, Finset.image_singleton]
        simp [dyadicPt]
      rw [hnet1, Finset.mem_insert, Finset.mem_singleton] at hc1_mem
      rw [hc0, show (0 + 1 : ℕ) = 1 from rfl, hnet1]
      rcases hc1_mem with h1 | h2
      · rw [h1, show (0 : ℝ → ℝ) = dyadicPt γ 1 0 by simp [dyadicPt]]
        exact hpair_bound zero_lt_one (by omega) (by omega) (Nat.zero_le _) le_rfl
      · rw [h2]; exact hpair_bound zero_lt_one (by omega) (by omega) (Nat.zero_le _) le_rfl
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set d : ℕ := 2 ^ (m - k)
      have hd_pos : 0 < d := Nat.two_pow_pos (m - k)
      have hpow_eq : 2 ^ m = 2 ^ k * d := by rw [← pow_add, Nat.add_sub_of_le hkm.le]
      let i : ℕ := j / d
      have hi_lt : i < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul hd_pos]; rwa [← hpow_eq]
      have hpow_r : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (d : ℝ) := by exact_mod_cast hpow_eq
      have hil : (i : ℝ) / (2 : ℝ) ^ k ≤ p := by
        dsimp only [p]; rw [div_le_div_iff₀ hk_pos hm_pos, hpow_r]
        have : ((i * d : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self j d)
        push_cast at this; nlinarith
      have hir : p ≤ ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        dsimp only [p]; rw [div_le_div_iff₀ hm_pos hk_pos, hpow_r]
        have : (j : ℝ) ≤ ((i * d + d : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_div_mul_add hd_pos (a := j) (b := d)).le
        push_cast at this ⊢; nlinarith
      have hcK := closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k) (i := i)
        hk1 hkm.le hi_lt hp0 hp1 hil hir hf0 hfu
      have hpow_k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      rcases le_total p (((2 * i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) with hleft | hright
      · have h2i_le : ((2 * i : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤ p := by
          refine le_trans ?_ hil
          push_cast; rw [hpow_k1]; field_simp [hk_pos.ne']; linarith
        have hcK1 := closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k + 1) (i := 2 * i)
          (by omega) hkm (by omega) hp0 hp1 h2i_le hleft hf0 hfu
        rcases hcK1 with h1 | h2 <;> rcases hcK with h3 | h4
        · rw [h1, h3]; exact hpair_bound hi_lt (by omega) (by omega) le_rfl le_rfl
        · rw [h1, h4]; exact hpair_bound hi_lt (by omega) (by omega) le_rfl (by omega)
        · rw [h2, h3]; exact hpair_bound hi_lt (by omega) (by omega) (by omega) le_rfl
        · rw [h2, h4]; exact hpair_bound hi_lt (by omega) (by omega) (by omega) (by omega)
      · have h2i2_ge : p ≤ (((2 * i + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
          refine hir.trans ?_
          push_cast; rw [hpow_k1]; field_simp [hk_pos.ne']; linarith
        have hcK1 := closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k + 1)
          (i := 2 * i + 1) (by omega) hkm (by omega) hp0 hp1 hright h2i2_ge hf0 hfu
        rcases hcK1 with h1 | h2 <;> rcases hcK with h3 | h4
        · rw [h1, h3]; exact hpair_bound hi_lt (by omega) (by omega) (by omega) le_rfl
        · rw [h1, h4]; exact hpair_bound hi_lt (by omega) (by omega) (by omega) (by omega)
        · rw [h2, h3]; exact hpair_bound hi_lt (by omega) (by omega) (by omega) le_rfl
        · rw [h2, h4]; exact hpair_bound hi_lt (by omega) (by omega) (by omega) (by omega)

private lemma netLinkCount_dyadicNet_le {γ : Measure ℝ} [IsProbabilityMeasure γ]
    [NullSingletonClass γ] {m k : ℕ} (hkm : k < m) :
    netLinkCount γ (by
      classical
      exact (insert 0 (dyadicGridFinset γ m) : Set (ℝ → ℝ))) (dyadicNet γ m) k ≤ 6 * 2 ^ k := by
  classical
  rw [netLinkCount_def]
  have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hmin1 : min (k + 1) m = k + 1 := Nat.min_eq_left hkm
  by_cases hk0 : k = 0
  · rw [hk0]
    simp only [zero_add, pow_zero, mul_one]
    have hmul := netLinkCount_le_mul_card (γ := γ)
      (insert 0 (dyadicGridFinset γ m) : Set (ℝ → ℝ)) (π := dyadicNet γ m)
      (k := 0) (by
        simp only [zero_add]
        rw [dyadicNet_of_pos γ m one_ne_zero]
        exact Finset.insert_nonempty _ _)
      (by simp [dyadicNet_zero])
    rw [netLinkCount_def] at hmul
    have hc0 : (dyadicNet γ m 0).card = 1 := by simp [dyadicNet_zero]
    have hc1 : (dyadicNet γ m 1).card ≤ 3 := by
      rw [dyadicNet_of_pos γ m one_ne_zero, Nat.min_eq_left (by omega : 1 ≤ m)]
      have h := card_dyadicGridFinset_le γ 1
      simp only [pow_one] at h
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1)
    have hmul1 : ((fun f ↦ (closestInNet γ (dyadicNet γ m 1) f,
          closestInNet γ (dyadicNet γ m 0) f)) ''
        (insert 0 (dyadicGridFinset γ m) : Set (ℝ → ℝ))).ncard ≤
        (dyadicNet γ m 1).card * 1 := by
      simpa only [zero_add, hc0] using hmul
    exact hmul1.trans (by omega)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set d : ℕ := 2 ^ (m - k)
    have hd_pos : 0 < d := Nat.two_pow_pos (m - k)
    have hpow_eq : 2 ^ m = 2 ^ k * d := by rw [← pow_add, Nat.add_sub_of_le hkm.le]
    let blockBox : ℕ → Finset ((ℝ → ℝ) × (ℝ → ℝ)) := fun i ↦
      ({dyadicPt γ (k + 1) (2 * i), dyadicPt γ (k + 1) (2 * i + 1),
        dyadicPt γ (k + 1) (2 * i + 2)} : Finset (ℝ → ℝ)) ×ˢ
        ({dyadicPt γ k i, dyadicPt γ k (i + 1)} : Finset (ℝ → ℝ))
    have hsub : ((fun f ↦ (closestInNet γ (dyadicNet γ m (k + 1)) f,
          closestInNet γ (dyadicNet γ m k) f)) ''
        (insert 0 (dyadicGridFinset γ m) : Set (ℝ → ℝ))) ⊆
        ((Finset.range (2 ^ k)).biUnion blockBox : Set ((ℝ → ℝ) × (ℝ → ℝ))) := by
      rintro _ ⟨f, hf, rfl⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      rcases Set.mem_insert_iff.mp hf with rfl | hf'
      · have h0_eq : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
            l2Dist γ 0 (centeredIndicator γ (dyadicQuantile γ M s)) =
              Real.sqrt (|(0 : ℝ) - (s : ℝ) / (2 : ℝ) ^ M| *
                (1 - |(0 : ℝ) - (s : ℝ) / (2 : ℝ) ^ M|)) := fun {M s} hs0 hsM ↦ by
          rw [l2Dist_comm, l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq hs0 hsM,
            zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        refine ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos k), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · rcases closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k + 1) (i := 0)
            (by omega) hkm (Nat.two_pow_pos _) le_rfl zero_le_one (by simp) (by positivity)
            (f := 0) (by simp) h0_eq with h1 | h2
          · simp [h1]
          · simp [h2]
        · rcases closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k) (i := 0)
            hk1 hkm.le (Nat.two_pow_pos _) le_rfl zero_le_one (by simp) (by positivity)
            (f := 0) (by simp) h0_eq with h1 | h2
          · simp [h1]
          · simp [h2]
      · have hf_mem := Finset.mem_coe.mp hf'
        rw [dyadicGridFinset_def] at hf_mem
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf_mem
        obtain ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
        let i : ℕ := j / d
        have hi_lt : i < 2 ^ k := by
          rw [Nat.div_lt_iff_lt_mul hd_pos]; rwa [← hpow_eq]
        let p : ℝ := (j : ℝ) / (2 : ℝ) ^ m
        have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hp0 : 0 ≤ p := by positivity
        have hp1 : p ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast hjm.le
        have hpow_r : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (d : ℝ) := by exact_mod_cast hpow_eq
        have hil : (i : ℝ) / (2 : ℝ) ^ k ≤ p := by
          dsimp only [p]; rw [div_le_div_iff₀ hk_pos hm_pos, hpow_r]
          have : ((i * d : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self j d)
          push_cast at this; nlinarith
        have hir : p ≤ ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
          dsimp only [p]; rw [div_le_div_iff₀ hm_pos hk_pos, hpow_r]
          have : (j : ℝ) ≤ ((i * d + d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_div_mul_add hd_pos (a := j) (b := d)).le
          push_cast at this ⊢; nlinarith
        have hf0 : l2Dist γ (centeredIndicator γ (dyadicQuantile γ m j)) 0 =
            Real.sqrt (p * (1 - p)) := by
          rw [l2Dist_centeredIndicator_zero_eq_sqrt, cdf_dyadicQuantile_eq hj0 hjm]
        have hfu : ∀ {M s : ℕ}, 0 < s → s < 2 ^ M →
            l2Dist γ (centeredIndicator γ (dyadicQuantile γ m j))
              (centeredIndicator γ (dyadicQuantile γ M s)) =
              Real.sqrt (|p - (s : ℝ) / (2 : ℝ) ^ M| * (1 - |p - (s : ℝ) / (2 : ℝ) ^ M|)) :=
          fun {M s} hs0 hsM ↦ by
            rw [l2Dist_centeredIndicator_eq_sqrt, cdf_dyadicQuantile_eq hj0 hjm,
              cdf_dyadicQuantile_eq hs0 hsM]
        have hcK : closestInNet γ (dyadicNet γ m k)
            (centeredIndicator γ (dyadicQuantile γ m j)) ∈
            ({dyadicPt γ k i, dyadicPt γ k (i + 1)} : Finset (ℝ → ℝ)) := by
          rcases closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k) (i := i)
            hk1 hkm.le hi_lt hp0 hp1 hil hir hf0 hfu with h1 | h2
          · simp [h1]
          · simp [h2]
        have hpow_k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        have hcK1 : closestInNet γ (dyadicNet γ m (k + 1))
            (centeredIndicator γ (dyadicQuantile γ m j)) ∈
            ({dyadicPt γ (k + 1) (2 * i), dyadicPt γ (k + 1) (2 * i + 1),
              dyadicPt γ (k + 1) (2 * i + 2)} : Finset (ℝ → ℝ)) := by
          rcases le_total p (((2 * i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) with hleft | hright
          · have h2i_le : ((2 * i : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤ p := by
              refine le_trans ?_ hil
              push_cast; rw [hpow_k1]; field_simp [hk_pos.ne']; linarith
            rcases closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k + 1) (i := 2 * i)
              (by omega) hkm (by omega) hp0 hp1 h2i_le hleft hf0 hfu with h1 | h2
            · simp [h1]
            · simp [h2]
          · have h2i2_ge : p ≤ (((2 * i + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
              refine hir.trans ?_
              push_cast; rw [hpow_k1]; field_simp [hk_pos.ne']; linarith
            rcases closestInNet_dyadicNet_mem_pair (γ := γ) (m := m) (L := k + 1)
              (i := 2 * i + 1) (by omega) hkm (by omega) hp0 hp1 hright h2i2_ge hf0 hfu with h1 | h2
            · simp [h1]
            · simp [h2]
        exact ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_product.mpr ⟨hcK1, hcK⟩⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ Finset.range (2 ^ k), (blockBox i).card
        ≤ ∑ _i ∈ Finset.range (2 ^ k), 6 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            dsimp only [blockBox]
            rw [Finset.card_product]
            have h1 : ({dyadicPt γ (k + 1) (2 * i), dyadicPt γ (k + 1) (2 * i + 1),
                dyadicPt γ (k + 1) (2 * i + 2)} : Finset (ℝ → ℝ)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)
            have h2 : ({dyadicPt γ k i, dyadicPt γ k (i + 1)} : Finset (ℝ → ℝ)).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            exact Nat.mul_le_mul h1 h2
      _ = 6 * 2 ^ k := by simp [Nat.mul_comm]

/-- Chaining expectation bound on the finite dyadic grid `dyadicGridFinset γ m` (`m ≥ 1`):
`empiricalProcessSize P X n (dyadicGridFinset γ m) ≤ (2 * √6) * m^(3/2) * (√absCorrSum / n)`. -/
theorem empiricalProcessSize_dyadicGridFinset_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m) :
    empiricalProcessSize P X n (dyadicGridFinset (gaussianReal 0 (NNReal.mk σ hσ.le)) m) ≤
      (2 * Real.sqrt 6) * (m : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by
  classical
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  have hv_ne : NNReal.mk σ hσ.le ≠ 0 := fun h ↦ hσ.ne' (congrArg NNReal.toReal h)
  have _ : NullSingletonClass γ := nullSingletonClass_gaussianReal hv_ne
  let S : Finset (ℝ → ℝ) := insert 0 (dyadicGridFinset γ m)
  have hS_meas : ∀ f ∈ S, Measurable f := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact measurable_const
    · rw [dyadicGridFinset_def] at hf'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf'; exact measurable_centeredIndicator γ _
  have hS_memLp : ∀ f ∈ (S : Set (ℝ → ℝ)), MemLp f 2 γ := fun f hf ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf'
    · exact memLp_const 0
    · rw [dyadicGridFinset_def] at hf'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf'; exact memLp_centeredIndicator γ _ 2
  have hS_sep : ∀ f ∈ S, ∀ g ∈ S, f =ᵐ[γ] g → f = g := by
    have hmono := strictMono_cdf_gaussianReal hv_ne
    have hpos : ∀ z : ℝ, 0 < ProbabilityTheory.cdf γ z := fun z ↦
      lt_of_le_of_lt (ProbabilityTheory.cdf_nonneg _ _) (hmono (sub_one_lt z))
    have hlt1 : ∀ z : ℝ, ProbabilityTheory.cdf γ z < 1 := fun z ↦
      lt_of_lt_of_le (hmono (lt_add_one z)) (ProbabilityTheory.cdf_le_one _ _)
    intro f hf g hg hae
    rcases Finset.mem_insert.mp hf with rfl | hf' <;> rcases Finset.mem_insert.mp hg with rfl | hg'
    · rfl
    · rw [dyadicGridFinset_def] at hg'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg'
      obtain ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
      exfalso
      have h0 : l2Dist γ 0 (centeredIndicator γ (dyadicQuantile γ m j)) = 0 :=
        l2Dist_eq_zero_of_ae_eq hae
      rw [l2Dist_comm, l2Dist_centeredIndicator_zero_eq_sqrt, Real.sqrt_eq_zero'] at h0
      have hc_eq := cdf_dyadicQuantile_eq (γ := γ) hj0 hjm
      have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hpos1 : 0 < ProbabilityTheory.cdf γ (dyadicQuantile γ m j) := by
        rw [hc_eq]; exact div_pos (Nat.cast_pos.mpr hj0) hm_pos
      have hpos2 : 0 < 1 - ProbabilityTheory.cdf γ (dyadicQuantile γ m j) := by
        rw [hc_eq, sub_pos, div_lt_one hm_pos]; exact_mod_cast hjm
      nlinarith
    · rw [dyadicGridFinset_def] at hf'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf'
      obtain ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
      exfalso
      have h0 : l2Dist γ (centeredIndicator γ (dyadicQuantile γ m j)) 0 = 0 :=
        l2Dist_eq_zero_of_ae_eq hae
      rw [l2Dist_centeredIndicator_zero_eq_sqrt, Real.sqrt_eq_zero'] at h0
      have hc_eq := cdf_dyadicQuantile_eq (γ := γ) hj0 hjm
      have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hpos1 : 0 < ProbabilityTheory.cdf γ (dyadicQuantile γ m j) := by
        rw [hc_eq]; exact div_pos (Nat.cast_pos.mpr hj0) hm_pos
      have hpos2 : 0 < 1 - ProbabilityTheory.cdf γ (dyadicQuantile γ m j) := by
        rw [hc_eq, sub_pos, div_lt_one hm_pos]; exact_mod_cast hjm
      nlinarith
    · rw [dyadicGridFinset_def] at hf' hg'
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hf'
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hg'
      rw [(ae_eq_centeredIndicator_iff_of_strictMono hmono hpos hlt1).mp hae]
  have hchain := empiricalProcessSize_finset_le_of_finite_chain hX hσ hLaw hn hS_meas hS_memLp
    hS_sep (M := m) (π := dyadicNet γ m) (dyadicNet_zero γ m)
    (by simp [dyadicNet_of_pos γ m (show m ≠ 0 by omega), S])
    (fun k _ ↦ dyadicNet_subset_top γ m k)
    (fun k _ ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp [dyadicNet_zero]
      · simp [dyadicNet_of_pos γ m hk0])
    (r := fun k ↦ (1 / Real.sqrt 2) ^ k)
    (q := fun k ↦ (Real.sqrt 2) ^ k)
    (fun k _ ↦ pow_nonneg
      (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) k)
    (fun k _ ↦
      pow_pos (by positivity : (0 : ℝ) < Real.sqrt 2) k)
    (fun k hkm f hf ↦ dyadicNet_step_dist_le hkm hf)
  have hsup_eq : empiricalProcessSize P X n (dyadicGridFinset γ m : Set (ℝ → ℝ)) =
      empiricalProcessSize P X n (S : Set (ℝ → ℝ)) := by
    rw [empiricalProcessSize_def, empiricalProcessSize_def]
    refine congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ∂P) (funext fun ω ↦ ?_)
    have hSne : (dyadicGridFinset γ m).Nonempty := by
      rw [dyadicGridFinset_def]
      exact ⟨centeredIndicator γ (dyadicQuantile γ m 1),
        Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨zero_lt_one,
          Nat.one_lt_two_pow (by omega)⟩)⟩
    rw [empiricalProcessSup_coe_finset_eq_sup' P X n hSne,
      empiricalProcessSup_coe_finset_eq_sup' P X n (Finset.insert_nonempty 0 _),
      Finset.sup'_insert]
    · have h0_zero : |empiricalExpectation (fun k : Fin n ↦ X k ω) 0 -
          ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') 0 ∂P| = 0 := by simp
      rw [h0_zero, sup_of_le_right]
      obtain ⟨g, hg⟩ := hSne
      exact (abs_nonneg _).trans (Finset.le_sup'
        (fun f ↦ |empiricalExpectation (fun k : Fin n ↦ X k ω) f -
          ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P|) hg)
  have hsum1 : (∑ k ∈ Finset.range m, (1 / Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k) = (m : ℝ) := by
    have hterm : ∀ k ∈ Finset.range m, (1 / Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k = 1 := fun k _ ↦ by
      rw [← mul_pow, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two), one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum2 : (∑ k ∈ Finset.range m,
      (netLinkCount γ (S : Set (ℝ → ℝ)) (dyadicNet γ m) k : ℝ) / ((Real.sqrt 2) ^ k) ^ 2) ≤
      6 * (m : ℝ) := by
    calc _ ≤ ∑ _k ∈ Finset.range m, (6 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hlink : (netLinkCount γ (S : Set (ℝ → ℝ)) (dyadicNet γ m) k : ℝ) ≤
              6 * (2 : ℝ) ^ k := by
            exact_mod_cast netLinkCount_dyadicNet_le (γ := γ) (Finset.mem_range.mp hk)
          have hden : ((Real.sqrt 2) ^ k) ^ 2 = (2 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt zero_le_two]
          rw [hden, div_le_iff₀ (by positivity)]
          linarith
      _ = 6 * (m : ℝ) := by simp [mul_comm]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hrpow_eq : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_nonneg (by norm_num)]
    congr 1; norm_num
  rw [hsup_eq]
  refine hchain.trans ?_
  rw [hsum1]
  have hsqrt_le : Real.sqrt (∑ k ∈ Finset.range m,
      (netLinkCount γ (S : Set (ℝ → ℝ)) (dyadicNet γ m) k : ℝ) / ((Real.sqrt 2) ^ k) ^ 2) ≤
      Real.sqrt 6 * Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hsum2
  calc 2 * (m : ℝ) * Real.sqrt (∑ k ∈ Finset.range m,
          (netLinkCount γ (S : Set (ℝ → ℝ)) (dyadicNet γ m) k : ℝ) / ((Real.sqrt 2) ^ k) ^ 2) *
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))
      ≤ 2 * (m : ℝ) * (Real.sqrt 6 * Real.sqrt (m : ℝ)) *
          (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by gcongr
    _ = (2 * Real.sqrt 6) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
          (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by ring
    _ = (2 * Real.sqrt 6) * (m : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by rw [hrpow_eq]

/-- Existence of `m ≥ 1` with `2^(-(m + 1)) < δ ≤ 2^(-m)` for `δ ∈ (0, 1 / 2]`. -/
theorem exists_dyadic_level {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ m : ℕ, 1 ≤ m ∧ (1 / 2 : ℝ) ^ (m + 1) < δ ∧ δ ≤ (1 / 2 : ℝ) ^ m := by
  classical
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < δ := by
    have ht : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact ((Metric.tendsto_nhds.mp ht) δ hδ0).exists.imp fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk; exact hk
  let m : ℕ := Nat.find hex
  have hm_lt : (1 / 2 : ℝ) ^ (m + 1) < δ := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_add, pow_one] at hm_lt
    linarith
  have hm_le : δ ≤ (1 / 2 : ℝ) ^ m := by
    have hnot := Nat.find_min hex (show m - 1 < m by omega)
    rw [Nat.sub_add_cancel hm_ge1] at hnot
    exact not_lt.mp hnot
  exact ⟨m, hm_ge1, hm_lt, hm_le⟩

/-- **Finite dyadic indicator approximation (Lemma 5.1)**: for every `0 < δ ≤ 1 / 2`, there exists
a finite subset `F_δ ⊆ indicatorClass γ` whose empirical process size is bounded by
`C * (log (1 / δ))^(3/2) * (√absCorrSum / n)` and which covers `indicatorClass γ` within `2 * δ`
in `L²(γ)`. -/
theorem exists_finset_indicator_chaining_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ Fδ : Finset (ℝ → ℝ),
      (Fδ : Set (ℝ → ℝ)) ⊆ indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le)) ∧
      empiricalProcessSize P X n (Fδ : Set (ℝ → ℝ)) ≤
        (8 * Real.sqrt 3 / (Real.log 2) ^ ((3 : ℝ) / 2)) *
          (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
          (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) ∧
      ∀ f ∈ indicatorClass (gaussianReal 0 (NNReal.mk σ hσ.le)),
        ∃ g ∈ Fδ, l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) f g ≤ 2 * δ := by
  classical
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  have hv_ne : NNReal.mk σ hσ.le ≠ 0 := fun h ↦ hσ.ne' (congrArg NNReal.toReal h)
  have _ : NullSingletonClass γ := nullSingletonClass_gaussianReal hv_ne
  let δ' : ℝ := 2 * δ ^ 2
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := by dsimp [δ']; nlinarith
  obtain ⟨m, hm1, hm_lt, hm_le⟩ := exists_dyadic_level hδ'0 hδ'1
  refine ⟨dyadicGridFinset γ m, dyadicGridFinset_subset_indicatorClass γ m, ?_, ?_⟩
  · have h2m : (2 : ℝ) ^ m ≤ (1 / δ) ^ 2 := by
      calc (2 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow, inv_inv]
        _ ≤ δ'⁻¹ := inv_anti₀ hδ'0 hm_le
        _ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hδ0) (by dsimp [δ']; nlinarith)
        _ = (1 / δ) ^ 2 := by rw [one_div, inv_pow]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog1d_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hm_log : (m : ℝ) ≤ 2 * (Real.log (1 / δ) / Real.log 2) := by
      have hlog := Real.log_le_log (by positivity) h2m
      rw [Real.log_pow, Real.log_pow] at hlog
      rw [mul_div_assoc', le_div_iff₀ hlog2_pos]
      exact hlog
    have hrpow_le : (m : ℝ) ^ ((3 : ℝ) / 2) ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) *
          ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) / (Real.log 2) ^ ((3 : ℝ) / 2)) := by
      have h1 : (m : ℝ) ^ ((3 : ℝ) / 2) ≤
          (2 * (Real.log (1 / δ) / Real.log 2)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) hm_log (by positivity)
      rw [Real.mul_rpow (by positivity) (div_nonneg hlog1d_nn hlog2_pos.le),
        Real.div_rpow hlog1d_nn hlog2_pos.le] at h1
      exact h1
    have hconst : 2 * Real.sqrt 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) = 8 * Real.sqrt 3 := by
      have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [h2pow]
      calc 2 * Real.sqrt 6 * (2 * Real.sqrt 2)
          = 4 * (Real.sqrt 6 * Real.sqrt 2) := by ring
        _ = 4 * Real.sqrt 12 := by
            rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 2 = 12 by norm_num]
        _ = 4 * (2 * Real.sqrt 3) := by
            rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
        _ = 8 * Real.sqrt 3 := by ring
    refine (empiricalProcessSize_dyadicGridFinset_le hX hσ hLaw hn hm1).trans ?_
    have hB_nn : 0 ≤ Real.sqrt (absCorrSum P X σ n) / (n : ℝ) := by positivity
    calc (2 * Real.sqrt 6) * (m : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))
        ≤ (2 * Real.sqrt 6) *
            ((2 : ℝ) ^ ((3 : ℝ) / 2) *
              ((Real.log (1 / δ)) ^ ((3 : ℝ) / 2) / (Real.log 2) ^ ((3 : ℝ) / 2))) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by gcongr
      _ = ((2 * Real.sqrt 6 * (2 : ℝ) ^ ((3 : ℝ) / 2)) / (Real.log 2) ^ ((3 : ℝ) / 2)) *
            (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by ring
      _ = (8 * Real.sqrt 3 / (Real.log 2) ^ ((3 : ℝ) / 2)) *
            (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) *
            (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by rw [hconst]
  · rintro _ ⟨x, rfl⟩
    let p : ℝ := ProbabilityTheory.cdf γ x
    have hp0 : 0 ≤ p := ProbabilityTheory.cdf_nonneg γ x
    have hp1 : p ≤ 1 := ProbabilityTheory.cdf_le_one γ x
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_ge2 : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm1
    let j0 : ℕ := Nat.floor (p * (2 : ℝ) ^ m)
    have hj0_le : j0 ≤ 2 ^ m := Nat.floor_le_of_le (by
      have := mul_le_mul_of_nonneg_right hp1 hm_pos.le
      push_cast; linarith)
    let j : ℕ := min (max j0 1) (2 ^ m - 1)
    have hj_pos : 0 < j := by omega
    have hj_lt : j < 2 ^ m := by omega
    rw [dyadicGridFinset_def]
    refine ⟨centeredIndicator γ (dyadicQuantile γ m j),
      Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨hj_pos, hj_lt⟩), ?_⟩
    refine (l2Dist_centeredIndicator_le_sqrt γ x (dyadicQuantile γ m j)).trans ?_
    rw [cdf_dyadicQuantile_eq hj_pos hj_lt]
    have h2m_bound : (1 / 2 : ℝ) ^ m < (2 * δ) ^ 2 := by
      have hpow1 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m / 2 := by rw [pow_succ]; ring
      have h2d : 2 * δ' = (2 * δ) ^ 2 := by dsimp [δ']; ring
      linarith
    have hdiff_le : |p - (j : ℝ) / (2 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m := by
      rw [one_div_pow, abs_le]
      have hfl_le : (j0 : ℝ) ≤ p * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
      have hlt_fl : p * (2 : ℝ) ^ m < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · rw [neg_le_sub_iff_le_add, div_le_iff₀ hm_pos, add_mul, one_div_mul_cancel hm_pos.ne']
        have hj_le_max : (j : ℝ) ≤ ((max j0 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.min_le_left _ _)
        by_cases hj0_zero : j0 = 0
        · have hj1 : (j : ℝ) ≤ 1 := by simpa [hj0_zero] using hj_le_max
          nlinarith
        · have hmax : max j0 1 = j0 := Nat.max_eq_left (Nat.pos_of_ne_zero hj0_zero)
          rw [hmax] at hj_le_max; linarith
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm_pos]
        by_cases htop : max j0 1 ≤ 2 ^ m - 1
        · have hj_ge : (j0 : ℝ) ≤ (j : ℝ) := by
            have : j = max j0 1 := Nat.min_eq_left htop
            rw [this]; exact Nat.cast_le.mpr (Nat.le_max_left _ _)
          linarith
        · have hj_eq : j = 2 ^ m - 1 := Nat.min_eq_right (by omega)
          have hcast : ((j + 1 : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
            exact_mod_cast (show j + 1 = 2 ^ m by omega)
          push_cast at hcast
          nlinarith
    calc Real.sqrt |p - (j : ℝ) / (2 : ℝ) ^ m|
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ m) := Real.sqrt_le_sqrt hdiff_le
      _ ≤ Real.sqrt ((2 * δ) ^ 2) := Real.sqrt_le_sqrt h2m_bound.le
      _ = 2 * δ := Real.sqrt_sq (by positivity)

end Papers.arxiv_2303_11635
