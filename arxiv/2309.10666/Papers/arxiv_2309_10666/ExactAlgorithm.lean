module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.ContinuousBounds

import Mathlib.Topology.Order.LeftRight

/-!
# Exact Algorithm Termination and Continuous Breakpoint Bound ($B_{\mathrm{exact}}$)

Formalization of the continuity, termination, and breakpoint count upper bound for Algorithm
$B_{\mathrm{exact}}$ on atomless probability distributions (`[NullSingletonClass μ]`), completing
Section 4.1 (`main.tex:687`) and Section 4.3, Theorem 4.3 (`main.tex:733-736`) of Takazawa (2023),
`arXiv:2309.10666`:
* Continuity of $y \mapsto B_{\mathrm{exact}}(u, y)$ on atomless integrable laws
  (`continuous_boundExact_of_noAtoms`).
* Constructive termination and existence of Algorithm $B_{\mathrm{exact}}$ output
  (`exists_algorithmOutput_boundExact_of_noAtoms`).
* Breakpoint count upper bound `continuous_breakpoints_le_boundExact`, deduced from
  Theorem 4.2 optimality (`algorithmOutput_boundExact_optimal`) and Theorem 4.3 for $B_{1/4}$.

## Main declarations

* `continuous_boundExact_of_noAtoms`: continuity of $y \mapsto B_{\mathrm{exact}}(u, y)$ under
  `[IsProbabilityMeasure μ]`, `[NullSingletonClass μ]`, and `Integrable id μ`.
* `exists_algorithmOutput_boundExact_of_noAtoms`: constructive termination of Algorithm
  $B_{\mathrm{exact}}$ on any atomless integrable probability law.
* `continuous_breakpoints_le_boundExact`: Theorem 4.3 (`main.tex:736`) for $B_{\mathrm{exact}}$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 4.1 (`main.tex:687`): `continuous_boundExact_of_noAtoms`,
  `exists_algorithmOutput_boundExact_of_noAtoms`.
* Section 4.3, Theorem (`main.tex:733-736`): `continuous_breakpoints_le_boundExact`.

## Formalization Notes

None for the statements in this module. Even without full-support strict monotonicity of
$L_{a_j}$, $y \mapsto B_{\mathrm{exact}}(u, y)$ is continuous for every atomless integrable law, so
Algorithm 1 terminates with a greedy maximizer in finitely many steps bounded by the $B_{1/4}$
partition size.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

section ExactContinuousAlgorithm

private lemma intervalError_le_boundQuarter_of_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) {x y : ℝ} (hxy : x ≤ y) :
    intervalError μ x y ≤ boundQuarter μ x y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rw [intervalError_def, boundQuarter_def]
    simp
  · by_cases hpos : 0 < μ.real (Set.Ioc x y)
    · rw [← boundExact_def]
      exact boundExact_le_boundQuarter hμ hlt hpos
    · have hk0 : μ.real (Set.Ioc x y) = 0 :=
        le_antisymm (not_lt.mp hpos) measureReal_nonneg
      have hm0 : μ (Set.Ioc x y) = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hk0
        exact hk0.resolve_right (measure_ne_top μ _)
      rw [intervalError_def, boundQuarter_def, hk0, zero_mul]
      refine csSup_le ((Set.nonempty_Ioc.mpr hlt).image _) ?_
      rintro _ ⟨s, _, rfl⟩
      simp [hk0, setIntegral_measure_zero _ hm0]

private lemma bddAbove_intervalError_image_loc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (u v : ℝ) :
    BddAbove ((fun s ↦ μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
      ∫ x in Set.Ioc u v, min s x ∂μ) '' Set.Ioc u v) := by
  refine ⟨μ.real (Set.Ioc u v) * (|v| + |cellMean μ (Set.Ioc u v)|) +
    ∫ x in Set.Ioc u v, (|u| + |v| + |x|) ∂μ, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 : μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) ≤
      μ.real (Set.Ioc u v) * (|v| + |cellMean μ (Set.Ioc u v)|) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))) measureReal_nonneg
  have h2 : -(∫ x in Set.Ioc u v, min s x ∂μ) ≤ ∫ x in Set.Ioc u v, (|u| + |v| + |x|) ∂μ := by
    rw [← integral_neg]
    refine setIntegral_mono_on (integrable_min_const hμ s).neg.integrableOn
      ((integrable_const (|u| + |v|)).add hμ.abs).integrableOn measurableSet_Ioc fun x _ ↦ ?_
    have hmin_ge : -(|u| + |v| + |x|) ≤ min s x := le_min
      (by linarith [neg_abs_le u, hs.1, abs_nonneg v, abs_nonneg x])
      (by linarith [neg_abs_le x, abs_nonneg u, abs_nonneg v])
    linarith
  linarith

private lemma intervalError_sub_le_of_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) {u v₁ v₂ : ℝ} (huv₁ : u < v₁) (hv₁₂ : v₁ ≤ v₂) :
    intervalError μ u v₂ - intervalError μ u v₁ ≤
      max (∫ x in Set.Ioc v₁ v₂, (|u| + |v₂| + |x|) ∂μ)
        ((v₂ - v₁) * μ.real (Set.Ioc v₁ v₂)) := by
  have hint_pos : ∀ s : ℝ, Integrable (fun x : ℝ ↦ max (x - s) 0) μ :=
    fun s ↦ (hμ.sub (integrable_const s)).sup (integrable_zero _ _ _)
  have hint_neg : ∀ s : ℝ, Integrable (fun x : ℝ ↦ max (s - x) 0) μ :=
    fun s ↦ ((integrable_const s).sub hμ).sup (integrable_zero _ _ _)
  have hint_abs : Integrable (fun x : ℝ ↦ |u| + |v₂| + |x|) μ :=
    (integrable_const (|u| + |v₂|)).add hμ.abs
  have hunion : Set.Ioc u v₂ = Set.Ioc u v₁ ∪ Set.Ioc v₁ v₂ :=
    (Set.Ioc_union_Ioc_eq_Ioc huv₁.le hv₁₂).symm
  have hdisj : Disjoint (Set.Ioc u v₁) (Set.Ioc v₁ v₂) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  set M := max (∫ x in Set.Ioc v₁ v₂, (|u| + |v₂| + |x|) ∂μ)
    ((v₂ - v₁) * μ.real (Set.Ioc v₁ v₂))
  have hM_nn : 0 ≤ M := le_max_of_le_right
    (mul_nonneg (sub_nonneg.mpr hv₁₂) measureReal_nonneg)
  have hzero1 : 0 ≤ intervalError μ u v₁ := by
    rw [intervalError_def]
    refine le_csSup_of_le (bddAbove_intervalError_image_loc hμ u v₁)
      ⟨v₁, right_mem_Ioc.mpr huv₁, rfl⟩ ?_
    exact zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ measurableSet_Ioc v₁
  have hpt : ∀ s ∈ Set.Ioc u v₂,
      μ.real (Set.Ioc u v₂) * min s (cellMean μ (Set.Ioc u v₂)) -
        ∫ x in Set.Ioc u v₂, min s x ∂μ ≤ intervalError μ u v₁ + M := by
    intro s hs
    rw [prob_mul_min_cellMean_sub_setIntegral_min_eq_min hμ (Set.Ioc u v₂) s]
    by_cases hs1 : s ≤ v₁
    · have hs_mem1 : s ∈ Set.Ioc u v₁ := ⟨hs.1, hs1⟩
      have hs_abs : |s| ≤ |u| + |v₂| := by
        have hlo : -(|u| + |v₂|) ≤ s := by linarith [neg_abs_le u, abs_nonneg v₂, hs.1]
        have hhi : s ≤ |u| + |v₂| := by linarith [le_abs_self v₂, abs_nonneg u, hs.2]
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hmin_diff :
          min (∫ x in Set.Ioc u v₂, max (x - s) 0 ∂μ)
              (∫ x in Set.Ioc u v₂, max (s - x) 0 ∂μ) ≤
            min (∫ x in Set.Ioc u v₁, max (x - s) 0 ∂μ)
              (∫ x in Set.Ioc u v₁, max (s - x) 0 ∂μ) +
              ∫ x in Set.Ioc v₁ v₂, (|u| + |v₂| + |x|) ∂μ := by
        have hp2 : ∫ x in Set.Ioc u v₂, max (x - s) 0 ∂μ =
            ∫ x in Set.Ioc u v₁, max (x - s) 0 ∂μ +
              ∫ x in Set.Ioc v₁ v₂, max (x - s) 0 ∂μ := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (hint_pos s).integrableOn (hint_pos s).integrableOn]
        have hn2 : ∫ x in Set.Ioc u v₂, max (s - x) 0 ∂μ =
            ∫ x in Set.Ioc u v₁, max (s - x) 0 ∂μ +
              ∫ x in Set.Ioc v₁ v₂, max (s - x) 0 ∂μ := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (hint_neg s).integrableOn (hint_neg s).integrableOn]
        have htail_p : ∫ x in Set.Ioc v₁ v₂, max (x - s) 0 ∂μ ≤
            ∫ x in Set.Ioc v₁ v₂, (|u| + |v₂| + |x|) ∂μ :=
          setIntegral_mono_on (hint_pos s).integrableOn hint_abs.integrableOn measurableSet_Ioc
            fun x _ ↦ max_le
              (by linarith [le_abs_self x, (abs_le.mp hs_abs).1]) (by positivity)
        have htail_n : ∫ x in Set.Ioc v₁ v₂, max (s - x) 0 ∂μ ≤
            ∫ x in Set.Ioc v₁ v₂, (|u| + |v₂| + |x|) ∂μ :=
          setIntegral_mono_on (hint_neg s).integrableOn hint_abs.integrableOn measurableSet_Ioc
            fun x _ ↦ max_le
              (by linarith [neg_abs_le x, (abs_le.mp hs_abs).2]) (by positivity)
        rw [hp2, hn2]
        rcases min_cases (∫ x in Set.Ioc u v₁, max (x - s) 0 ∂μ)
            (∫ x in Set.Ioc u v₁, max (s - x) 0 ∂μ) with ⟨_, hle⟩ | ⟨_, hle⟩
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      have hterm1 : min (∫ x in Set.Ioc u v₁, max (x - s) 0 ∂μ)
          (∫ x in Set.Ioc u v₁, max (s - x) 0 ∂μ) ≤ intervalError μ u v₁ := by
        rw [← prob_mul_min_cellMean_sub_setIntegral_min_eq_min hμ (Set.Ioc u v₁) s,
          intervalError_def]
        exact le_csSup (bddAbove_intervalError_image_loc hμ u v₁) ⟨s, hs_mem1, rfl⟩
      have htail_le : ∫ x in Set.Ioc v₁ v₂, (|u| + |v₂| + |x|) ∂μ ≤ M := le_max_left _ _
      linarith
    · push Not at hs1
      have hp_eq : ∫ x in Set.Ioc u v₂, max (x - s) 0 ∂μ =
          ∫ x in Set.Ioc s v₂, (x - s) ∂μ := by
        have hs_split : Set.Ioc u v₂ = Set.Ioc u s ∪ Set.Ioc s v₂ :=
          (Set.Ioc_union_Ioc_eq_Ioc hs.1.le hs.2).symm
        rw [hs_split, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_pos s).integrableOn (hint_pos s).integrableOn,
          setIntegral_eq_zero_of_forall_eq_zero
            (fun x (hx : x ∈ Set.Ioc u s) ↦ max_eq_right (sub_nonpos.mpr hx.2)),
          zero_add]
        exact setIntegral_congr_fun measurableSet_Ioc
          fun x (hx : x ∈ Set.Ioc s v₂) ↦ max_eq_left (sub_nonneg.mpr hx.1.le)
      have hp_bd : ∫ x in Set.Ioc s v₂, (x - s) ∂μ ≤ (v₂ - v₁) * μ.real (Set.Ioc v₁ v₂) := by
        calc
          ∫ x in Set.Ioc s v₂, (x - s) ∂μ ≤ ∫ _ in Set.Ioc s v₂, (v₂ - v₁) ∂μ :=
            setIntegral_mono_on ((hμ.sub (integrable_const s)).integrableOn)
              (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ioc
              fun x (hx : x ∈ Set.Ioc s v₂) ↦ by linarith [hx.2]
          _ = μ.real (Set.Ioc s v₂) * (v₂ - v₁) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ μ.real (Set.Ioc v₁ v₂) * (v₂ - v₁) :=
            mul_le_mul_of_nonneg_right
              (measureReal_mono (Set.Ioc_subset_Ioc_left hs1.le) (measure_ne_top μ _))
              (sub_nonneg.mpr hv₁₂)
          _ = (v₂ - v₁) * μ.real (Set.Ioc v₁ v₂) := mul_comm _ _
      have hmin_bd : min (∫ x in Set.Ioc u v₂, max (x - s) 0 ∂μ)
          (∫ x in Set.Ioc u v₂, max (s - x) 0 ∂μ) ≤ M :=
        (min_le_left _ _).trans (hp_eq ▸ hp_bd.trans (le_max_right _ _))
      linarith
  have hsup_le : intervalError μ u v₂ ≤ intervalError μ u v₁ + M := by
    rw [intervalError_def]
    exact csSup_le ((Set.nonempty_Ioc.mpr (huv₁.trans_le hv₁₂)).image _)
      (fun _ ⟨s, hs, hy⟩ ↦ hy ▸ hpt s hs)
  linarith

/-- For an atomless integrable probability measure `μ`, the map $y \mapsto B_{\mathrm{exact}}(u, y)$
is continuous on $\mathbb{R}$. -/
theorem continuous_boundExact_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : Integrable id μ) (u : ℝ) :
    Continuous (fun y : ℝ ↦ boundExact μ u y) := by
  have hzero_le : ∀ v : ℝ, u < v → 0 ≤ intervalError μ u v := by
    intro v huv
    rw [intervalError_def]
    refine le_csSup_of_le (bddAbove_intervalError_image_loc hμ u v)
      ⟨v, right_mem_Ioc.mpr huv, rfl⟩ ?_
    exact zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ measurableSet_Ioc v
  have hIoc_tendsto_right : ∀ y₀ : ℝ,
      Tendsto (fun y : ℝ ↦ μ.real (Set.Ioc y₀ y)) (𝓝[Set.Ici y₀] y₀) (𝓝 0) := by
    intro y₀
    have hc : Tendsto (fun y : ℝ ↦ μ.real (Set.Ioc y₀ y)) (𝓝 y₀) (𝓝 (μ.real (Set.Ioc y₀ y₀))) :=
      (continuous_measureReal_Ioc_of_noAtoms (μ := μ) y₀).continuousAt (x := y₀) |>.tendsto
    have h0 : μ.real (Set.Ioc y₀ y₀) = 0 := by simp
    rw [h0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hIoc_tendsto_left : ∀ y₀ : ℝ,
      Tendsto (fun y : ℝ ↦ μ.real (Set.Ioc y y₀)) (𝓝[Set.Iic y₀] y₀) (𝓝 0) := by
    intro y₀
    have hcdf := (Measure.continuous_cdf_of_noAtoms μ).continuousAt (x := y₀)
    have hfun : (fun y : ℝ ↦ μ.real (Set.Ioc y y₀)) =ᶠ[𝓝[Set.Iic y₀] y₀]
        (fun y : ℝ ↦ ProbabilityTheory.cdf μ y₀ - ProbabilityTheory.cdf μ y) := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ y₀)
      have hdisj : Disjoint (Set.Iic y) (Set.Ioc y y₀) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
      have hunion : Set.Iic y ∪ Set.Ioc y y₀ = Set.Iic y₀ := Set.Iic_union_Ioc_eq_Iic hy
      have hsum : μ.real (Set.Iic y) + μ.real (Set.Ioc y y₀) = μ.real (Set.Iic y₀) := by
        rw [← measureReal_union hdisj measurableSet_Ioc, hunion]
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
      linarith
    refine Tendsto.congr' hfun.symm ?_
    have ht : Tendsto (fun y : ℝ ↦ ProbabilityTheory.cdf μ y₀ - ProbabilityTheory.cdf μ y)
        (𝓝[Set.Iic y₀] y₀) (𝓝 (ProbabilityTheory.cdf μ y₀ - ProbabilityTheory.cdf μ y₀)) :=
      (tendsto_const_nhds.sub (hcdf.tendsto.mono_left nhdsWithin_le_nhds))
    simpa only [sub_self] using ht
  have hmeas_tendsto_right : ∀ y₀ : ℝ,
      Tendsto (fun y : ℝ ↦ μ (Set.Ioc y₀ y)) (𝓝[Set.Ici y₀] y₀) (𝓝 0) := by
    intro y₀
    have htr := ENNReal.tendsto_ofReal (hIoc_tendsto_right y₀)
    simp only [ENNReal.ofReal_zero] at htr
    refine htr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hmeas_tendsto_left : ∀ y₀ : ℝ,
      Tendsto (fun y : ℝ ↦ μ (Set.Ioc y y₀)) (𝓝[Set.Iic y₀] y₀) (𝓝 0) := by
    intro y₀
    have htl := ENNReal.tendsto_ofReal (hIoc_tendsto_left y₀)
    simp only [ENNReal.ofReal_zero] at htl
    refine htl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hdiff_tendsto_right : ∀ y₀ : ℝ, u < y₀ →
      Tendsto (fun y : ℝ ↦ boundExact μ u y - boundExact μ u y₀) (𝓝[Set.Ici y₀] y₀) (𝓝 0) := by
    intro y₀ hy₀
    set C : ℝ := |u| + |y₀| + 1
    have hint_C : Integrable (fun x : ℝ ↦ C + |x|) μ := (integrable_const C).add hμ.abs
    have hupper : ∀ᶠ y in 𝓝[Set.Ici y₀] y₀,
        boundExact μ u y - boundExact μ u y₀ ≤
          max (∫ x in Set.Ioc y₀ y, (C + |x|) ∂μ) ((y - y₀) * μ.real (Set.Ioc y₀ y)) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_add_one y₀))]
        with y (hy_ge : y₀ ≤ y) (hy_lt : y < y₀ + 1)
      have hsub := intervalError_sub_le_of_le hμ hy₀ hy_ge
      rw [← boundExact_def, ← boundExact_def] at hsub
      refine hsub.trans (max_le_max ?_ (le_rfl))
      refine setIntegral_mono_on ((integrable_const (|u| + |y|)).add hμ.abs).integrableOn
        hint_C.integrableOn measurableSet_Ioc fun x _ ↦ ?_
      have hy_abs : |y| ≤ |y₀| + 1 := by
        have hlo : -(|y₀| + 1) ≤ y := by linarith [neg_abs_le y₀, hy_ge]
        have hhi : y ≤ |y₀| + 1 := by linarith [le_abs_self y₀, hy_lt]
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hy_leC : |u| + |y| ≤ C := by dsimp [C]; linarith
      linarith
    have hlower : ∀ᶠ y in 𝓝[Set.Ici y₀] y₀,
        0 ≤ boundExact μ u y - boundExact μ u y₀ := by
      filter_upwards [self_mem_nhdsWithin] with y (hy_ge : y₀ ≤ y)
      rw [boundExact_def, boundExact_def]
      exact sub_nonneg.mpr (intervalError_mono hμ le_rfl hy₀ hy_ge)
    have hupper_t : Tendsto (fun y : ℝ ↦
        max (∫ x in Set.Ioc y₀ y, (C + |x|) ∂μ) ((y - y₀) * μ.real (Set.Ioc y₀ y)))
        (𝓝[Set.Ici y₀] y₀) (𝓝 0) := by
      have ht1 : Tendsto (fun y : ℝ ↦ ∫ x in Set.Ioc y₀ y, (C + |x|) ∂μ)
          (𝓝[Set.Ici y₀] y₀) (𝓝 0) :=
        hint_C.tendsto_setIntegral_nhds_zero (hmeas_tendsto_right y₀)
      have ht2 : Tendsto (fun y : ℝ ↦ (y - y₀) * μ.real (Set.Ioc y₀ y))
          (𝓝[Set.Ici y₀] y₀) (𝓝 0) := by
        have ht2' : Tendsto (fun y : ℝ ↦ y - y₀) (𝓝[Set.Ici y₀] y₀) (𝓝 (y₀ - y₀)) :=
          ((continuousAt_id.sub (continuousAt_const (y := y₀))).tendsto.mono_left
            nhdsWithin_le_nhds)
        simpa only [sub_self, mul_zero] using ht2'.mul (hIoc_tendsto_right y₀)
      simpa only [max_self] using ht1.max ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_t hlower hupper
  have hdiff_tendsto_left : ∀ y₀ : ℝ, u < y₀ →
      Tendsto (fun y : ℝ ↦ boundExact μ u y₀ - boundExact μ u y) (𝓝[Set.Iic y₀] y₀) (𝓝 0) := by
    intro y₀ hy₀
    set C : ℝ := |u| + |y₀| + 1
    have hint_C : Integrable (fun x : ℝ ↦ C + |x|) μ := (integrable_const C).add hμ.abs
    have hupper : ∀ᶠ y in 𝓝[Set.Iic y₀] y₀,
        boundExact μ u y₀ - boundExact μ u y ≤
          max (∫ x in Set.Ioc y y₀, (C + |x|) ∂μ) ((y₀ - y) * μ.real (Set.Ioc y y₀)) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hy₀)]
        with y (hy_le : y ≤ y₀) (hu_lt : u < y)
      have hsub := intervalError_sub_le_of_le hμ hu_lt hy_le
      rw [← boundExact_def, ← boundExact_def] at hsub
      refine hsub.trans (max_le_max ?_ (le_rfl))
      refine setIntegral_mono_on ((integrable_const (|u| + |y₀|)).add hμ.abs).integrableOn
        hint_C.integrableOn measurableSet_Ioc fun x _ ↦ ?_
      dsimp [C]; linarith
    have hlower : ∀ᶠ y in 𝓝[Set.Iic y₀] y₀,
        0 ≤ boundExact μ u y₀ - boundExact μ u y := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hy₀)]
        with y (hy_le : y ≤ y₀) (hu_lt : u < y)
      rw [boundExact_def, boundExact_def]
      exact sub_nonneg.mpr (intervalError_mono hμ le_rfl hu_lt hy_le)
    have hupper_t : Tendsto (fun y : ℝ ↦
        max (∫ x in Set.Ioc y y₀, (C + |x|) ∂μ) ((y₀ - y) * μ.real (Set.Ioc y y₀)))
        (𝓝[Set.Iic y₀] y₀) (𝓝 0) := by
      have ht1 : Tendsto (fun y : ℝ ↦ ∫ x in Set.Ioc y y₀, (C + |x|) ∂μ)
          (𝓝[Set.Iic y₀] y₀) (𝓝 0) :=
        hint_C.tendsto_setIntegral_nhds_zero (hmeas_tendsto_left y₀)
      have ht2 : Tendsto (fun y : ℝ ↦ (y₀ - y) * μ.real (Set.Ioc y y₀))
          (𝓝[Set.Iic y₀] y₀) (𝓝 0) := by
        have ht2' := (((continuousAt_const (x := y₀) (y := y₀)).sub
          (continuousAt_id (x := y₀))).tendsto.mono_left nhdsWithin_le_nhds).mul
          (hIoc_tendsto_left y₀)
        simpa only [Pi.sub_apply, id_eq, sub_self, zero_mul] using ht2'
      simpa only [max_self] using ht1.max ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_t hlower hupper
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases lt_trichotomy y₀ u with hlt | hy₀_eq | hgt
  · have hconst : (fun y : ℝ ↦ boundExact μ u y) =ᶠ[𝓝 y₀] (fun _ ↦ 0) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      rw [boundExact_def, intervalError_def, Set.Ioc_eq_empty (not_lt.mpr hy.le)]
      simp
    exact ContinuousAt.congr continuousAt_const hconst.symm
  · rw [hy₀_eq]
    have hleft : ContinuousWithinAt (fun y : ℝ ↦ boundExact μ u y) (Set.Iic u) u := by
      have h0 : boundExact μ u u = 0 := by
        rw [boundExact_def, intervalError_def, Set.Ioc_self]; simp
      have hconst : (fun y : ℝ ↦ boundExact μ u y) =ᶠ[𝓝[Set.Iic u] u] (fun _ ↦ 0) := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ u)
        rw [boundExact_def, intervalError_def, Set.Ioc_eq_empty (not_lt.mpr hy)]; simp
      rw [ContinuousWithinAt, h0]
      exact tendsto_const_nhds.congr' hconst.symm
    have hright : ContinuousWithinAt (fun y : ℝ ↦ boundExact μ u y) (Set.Ici u) u := by
      have h0 : boundExact μ u u = 0 := by
        rw [boundExact_def, intervalError_def, Set.Ioc_self]; simp
      have hlow : ∀ᶠ y in 𝓝[Set.Ici u] u, 0 ≤ boundExact μ u y := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : u ≤ y)
        rcases eq_or_lt_of_le hy with rfl | hylt
        · simp [h0]
        · rw [boundExact_def]; exact hzero_le y hylt
      have hupp : ∀ᶠ y in 𝓝[Set.Ici u] u, boundExact μ u y ≤ boundQuarter μ u y := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : u ≤ y)
        rw [boundExact_def]; exact intervalError_le_boundQuarter_of_le hμ hy
      have hqt : Tendsto (fun y : ℝ ↦ boundQuarter μ u y) (𝓝[Set.Ici u] u) (𝓝 0) := by
        have hfn : (fun y : ℝ ↦ boundQuarter μ u y) =
            fun y ↦ μ.real (Set.Ioc u y) * ((y - u) / 4) := by
          ext y; exact boundQuarter_def μ u y
        rw [hfn]
        have hc := (((continuous_measureReal_Ioc_of_noAtoms (μ := μ) u).mul
          ((continuous_id.sub (continuous_const (y := u))).div_const 4)).continuousWithinAt
            (s := Set.Ici u) (x := u)).tendsto
        convert hc using 3
        · rfl
        · change 0 = μ.real (Set.Ioc u u) * ((u - u) / 4)
          simp
      rw [ContinuousWithinAt, h0]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqt hlow hupp
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · have hleft : ContinuousWithinAt (fun y : ℝ ↦ boundExact μ u y) (Set.Iic y₀) y₀ := by
      rw [ContinuousWithinAt]
      have ht := hdiff_tendsto_left y₀ hgt
      have hsub := tendsto_const_nhds (x := boundExact μ u y₀) |>.sub ht
      rw [sub_zero] at hsub
      exact hsub.congr (fun y ↦ by ring)
    have hright : ContinuousWithinAt (fun y : ℝ ↦ boundExact μ u y) (Set.Ici y₀) y₀ := by
      rw [ContinuousWithinAt]
      have ht := hdiff_tendsto_right y₀ hgt
      have hadd := ht.add (tendsto_const_nhds (x := boundExact μ u y₀))
      rw [zero_add] at hadd
      exact hadd.congr (fun y ↦ by ring)
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩

/-- Existence of an output partition for Algorithm $B_{\mathrm{exact}}$ (`main.tex:687`) on any
atomless probability law `μ` with `Integrable id μ`. -/
theorem exists_algorithmOutput_boundExact_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : Integrable id μ) {ε a b : ℝ} (hε : 0 < ε) (hab : a < b) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      IsAlgorithmOutput (boundExact μ) Set.univ ε P := by
  obtain ⟨K, Pq, halg_q⟩ := exists_algorithmOutput_boundQuarter_of_noAtoms μ hε hab
  obtain ⟨hle_q, _⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg_q
  have hfeas_q : IsFeasiblePartition μ ε Pq := by
    rw [isFeasiblePartition_iff]
    intro k
    exact (intervalError_le_boundQuarter_of_le hμ (Pq.leftEnd_lt_rightEnd k).le).trans (hle_q k)
  suffices hgen : ∀ (m : ℕ) (u : ℝ) (hu_lt : u < b) (Pm : IntervalPartition u b m),
      IsFeasiblePartition μ ε Pm →
      ∃ (n : ℕ) (P : IntervalPartition u b n), IsAlgorithmOutput (boundExact μ) Set.univ ε P by
    exact hgen K a hab Pq hfeas_q
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u hub Pm hfeas_m
    by_cases hterm : boundExact μ u b ≤ ε
    · let P1 : IntervalPartition u b 1 :=
        { one_le := le_rfl
          breakpoints := ![u, b]
          strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
            fin_cases i; simpa using hub
          left_eq := rfl
          right_eq := rfl }
      refine ⟨1, P1, (isAlgorithmOutput_iff _ Set.univ ε P1).mpr ⟨?_, ?_⟩⟩
      · intro k; fin_cases k
        rw [P1.leftEnd_def, P1.rightEnd_def]
        exact hterm
      · intro k hk; omega
    · push Not at hterm
      let A : Set ℝ := {y ∈ Set.Ioc u b | boundExact μ u y ≤ ε}
      have hcont : Continuous (fun y : ℝ ↦ boundExact μ u y) :=
        continuous_boundExact_of_noAtoms hμ u
      have hBuu : boundExact μ u u = 0 := by
        rw [boundExact_def, intervalError_def, Set.Ioc_self]; simp
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
        intermediate_value_Icc hub.le hcont.continuousOn ⟨by linarith, hterm.le⟩
      have hy₀_gt_u : u < y₀ := by
        rcases eq_or_lt_of_le hy₀_mem.1 with rfl | hlt_y
        · linarith
        · exact hlt_y
      have hA_ne : A.Nonempty := ⟨y₀, ⟨hy₀_gt_u, hy₀_mem.2⟩, hy₀_eq.le⟩
      have hA_bdd : BddAbove A := ⟨b, fun y hy ↦ hy.1.2⟩
      let y1 := sSup A
      have hy1_ge_y₀ : y₀ ≤ y1 := le_csSup hA_bdd ⟨⟨hy₀_gt_u, hy₀_mem.2⟩, hy₀_eq.le⟩
      have hy1_gt_u : u < y1 := hy₀_gt_u.trans_le hy1_ge_y₀
      have hy1_le_b : y1 ≤ b := csSup_le hA_ne (fun y hy ↦ hy.1.2)
      have hclosed : IsClosed {y : ℝ | boundExact μ u y ≤ ε} := isClosed_le hcont continuous_const
      have hy1_le_eps : boundExact μ u y1 ≤ ε := by
        have hmem_clos : y1 ∈ closure A := csSup_mem_closure hA_ne hA_bdd
        have hsub : A ⊆ {y : ℝ | boundExact μ u y ≤ ε} := fun y hy ↦ hy.2
        exact (hclosed.closure_subset_iff.mpr hsub) hmem_clos
      have hy1_lt_b : y1 < b := by
        rcases eq_or_lt_of_le hy1_le_b with hy1_b | hlt_b
        · exfalso; rw [hy1_b] at hy1_le_eps; linarith
        · exact hlt_b
      have hPm0_le_y1 : Pm.rightEnd ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Pm.one_le⟩ ≤ y1 := by
        let k0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Pm.one_le⟩
        have hk0_eq : k0.castSucc = 0 := rfl
        have hleft0 : Pm.leftEnd k0 = u := by
          rw [Pm.leftEnd_def, hk0_eq, Pm.left_eq]
        have hk0_in : Pm.rightEnd k0 ∈ A := by
          refine ⟨⟨?_, Pm.rightEnd_le_right k0⟩, ?_⟩
          · have hlt0 := Pm.leftEnd_lt_rightEnd k0
            rwa [hleft0] at hlt0
          · have hf0 := (isFeasiblePartition_iff μ ε Pm).mp hfeas_m k0
            rwa [hleft0, ← boundExact_def] at hf0
        exact le_csSup hA_bdd hk0_in
      have hm_gt_one : 1 < m := by
        by_contra hle1
        have hm1 : m = 1 := by have := Pm.one_le; omega
        subst hm1
        have hlast := Pm.rightEnd_last
        have : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Pm.one_le⟩ : Fin 1) =
            ⟨1 - 1, Nat.sub_lt Pm.one_le Nat.zero_lt_one⟩ := rfl
        rw [this, hlast] at hPm0_le_y1
        linarith
      have hrem_ne : ∃ j : Fin m, y1 < Pm.rightEnd j := by
        refine ⟨⟨m - 1, Nat.sub_lt Pm.one_le Nat.zero_lt_one⟩, ?_⟩
        rw [Pm.rightEnd_last]; exact hy1_lt_b
      let j_set : Finset (Fin m) := {j : Fin m | y1 < Pm.rightEnd j}
      have hj_ne : j_set.Nonempty := by
        obtain ⟨j, hj⟩ := hrem_ne
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ : Fin m := j_set.min' hj_ne
      have hj₀_gt : y1 < Pm.rightEnd j₀ := (Finset.mem_filter.mp (Finset.min'_mem j_set hj_ne)).2
      have hj₀_ge1 : 1 ≤ j₀.1 := by
        by_contra h0
        have hj0_eq : j₀ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Pm.one_le⟩ := by
          ext; dsimp; omega
        rw [hj0_eq] at hj₀_gt
        linarith
      have hj₀_left_le : Pm.leftEnd j₀ ≤ y1 := by
        let j_prev : Fin m := ⟨j₀.1 - 1, by omega⟩
        have hle_eq : Pm.leftEnd j₀ = Pm.rightEnd j_prev := by
          rw [Pm.leftEnd_def, Pm.rightEnd_def]; congr 1; ext; dsimp [j_prev]; omega
        rw [hle_eq]
        by_contra hgt_prev
        push Not at hgt_prev
        have hmem_prev : j_prev ∈ j_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_prev⟩
        have hmin_le := Finset.min'_le j_set j_prev hmem_prev
        rw [Fin.le_def] at hmin_le
        dsimp [j_prev] at hmin_le
        omega
      let m' : ℕ := m - j₀.1
      have hm'_pos : 1 ≤ m' := by dsimp [m']; omega
      have hm'_lt : m' < m := by dsimp [m']; omega
      let P' : IntervalPartition y1 b m' :=
        { one_le := hm'_pos
          breakpoints := fun i ↦ if i.1 = 0 then y1 else Pm.breakpoints ⟨j₀.1 + i.1, by omega⟩
          strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
            by_cases hi0 : i.1 = 0
            · have hi_val : i.castSucc.1 = 0 := hi0
              have his_val : i.succ.1 ≠ 0 := by simp
              change (if i.castSucc.1 = 0 then y1 else
                  Pm.breakpoints ⟨j₀.1 + i.castSucc.1, by omega⟩) <
                (if i.succ.1 = 0 then y1 else
                  Pm.breakpoints ⟨j₀.1 + i.succ.1, by omega⟩)
              simp only [hi_val, his_val, ↓reduceIte]
              have hsucc : (⟨j₀.1 + i.succ.1, by omega⟩ : Fin (m + 1)) = j₀.succ := by
                ext; simp [hi0]
              rw [hsucc, ← Pm.rightEnd_def]
              exact hj₀_gt
            · have hi_val : i.castSucc.1 ≠ 0 := hi0
              have his_val : i.succ.1 ≠ 0 := by simp
              change (if i.castSucc.1 = 0 then y1 else
                  Pm.breakpoints ⟨j₀.1 + i.castSucc.1, by omega⟩) <
                (if i.succ.1 = 0 then y1 else
                  Pm.breakpoints ⟨j₀.1 + i.succ.1, by omega⟩)
              simp only [hi_val, his_val, ↓reduceIte]
              exact Pm.strictMono (by rw [Fin.lt_def]; simp)
          left_eq := by simp
          right_eq := by
            have hlast : (Fin.last m').1 ≠ 0 := by dsimp [Fin.last]; omega
            change (if (Fin.last m').1 = 0 then y1 else
                Pm.breakpoints ⟨j₀.1 + (Fin.last m').1, by omega⟩) = b
            simp only [hlast, ↓reduceIte]
            have hfin : (⟨j₀.1 + (Fin.last m').1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
              ext; simp [m']
            rw [hfin, Pm.right_eq] }
      have hfeas' : IsFeasiblePartition μ ε P' := by
        rw [isFeasiblePartition_iff]
        intro k
        have hk_gt : Pm.leftEnd ⟨j₀.1 + k.1, by omega⟩ ≤ P'.leftEnd k := by
          rw [P'.leftEnd_def]
          change Pm.leftEnd ⟨j₀.1 + k.1, by omega⟩ ≤
            (if k.castSucc.1 = 0 then y1 else Pm.breakpoints ⟨j₀.1 + k.castSucc.1, by omega⟩)
          by_cases hk0 : k.1 = 0
          · have hk_val : k.castSucc.1 = 0 := hk0
            simp only [hk_val, ↓reduceIte]
            have hjk : (⟨j₀.1 + k.1, by omega⟩ : Fin m) = j₀ := by ext; simp [hk0]
            rw [hjk]; exact hj₀_left_le
          · have hk_val : k.castSucc.1 ≠ 0 := hk0
            simp only [hk_val, ↓reduceIte]
            rw [Pm.leftEnd_def]
            exact le_rfl
        have hk_right : P'.rightEnd k = Pm.rightEnd ⟨j₀.1 + k.1, by omega⟩ := by
          rw [P'.rightEnd_def, Pm.rightEnd_def]
          change (if k.succ.1 = 0 then y1 else Pm.breakpoints ⟨j₀.1 + k.succ.1, by omega⟩) =
            Pm.breakpoints (⟨j₀.1 + k.1, by omega⟩ : Fin m).succ
          have hks : k.succ.1 ≠ 0 := by simp
          simp only [hks, ↓reduceIte]
          congr 1
        rw [hk_right]
        exact (intervalError_mono hμ hk_gt (hk_right ▸ P'.leftEnd_lt_rightEnd k) le_rfl).trans
          ((isFeasiblePartition_iff μ ε Pm).mp hfeas_m ⟨j₀.1 + k.1, by omega⟩)
      obtain ⟨n', P'', halg''⟩ := ih m' hm'_lt y1 hy1_lt_b P' hfeas'
      obtain ⟨hle'', hmax''⟩ := (isAlgorithmOutput_iff _ Set.univ ε P'').mp halg''
      let P : IntervalPartition u b (n' + 1) :=
        { one_le := Nat.le_add_left 1 n'
          breakpoints := Fin.cons u P''.breakpoints
          strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [P''.left_eq, hy1_gt_u]
            · simpa using P''.strictMono Fin.castSucc_lt_succ
          left_eq := rfl
          right_eq := by
            change Fin.cons (α := fun _ ↦ ℝ) u P''.breakpoints (Fin.last n').succ = b
            rw [Fin.cons_succ]
            exact P''.right_eq }
      refine ⟨n' + 1, P, (isAlgorithmOutput_iff _ Set.univ ε P).mpr ⟨?_, ?_⟩⟩
      · intro k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · rw [P.leftEnd_def, P.rightEnd_def]
          change boundExact μ (Fin.cons (α := fun _ ↦ ℝ) u P''.breakpoints 0)
            (Fin.cons (α := fun _ ↦ ℝ) u P''.breakpoints 1) ≤ ε
          rw [Fin.cons_zero, Fin.cons_one, P''.left_eq]
          exact hy1_le_eps
        · have hleftj : P.leftEnd j.succ = P''.leftEnd j := by
            rw [P.leftEnd_def, P''.leftEnd_def]; rfl
          have hrightj : P.rightEnd j.succ = P''.rightEnd j := by
            rw [P.rightEnd_def, P''.rightEnd_def]; rfl
          rw [hleftj, hrightj]
          exact hle'' j
      · intro k hk_lt
        refine Fin.cases (fun _ ↦ ?_) (fun j hj_lt ↦ ?_) k hk_lt
        · have hleft0 : P.leftEnd 0 = u := by rw [P.leftEnd_def]; rfl
          have hright0 : P.rightEnd 0 = y1 := by
            rw [P.rightEnd_def]
            change Fin.cons (α := fun _ ↦ ℝ) u P''.breakpoints 1 = y1
            rw [Fin.cons_one]
            exact P''.left_eq
          rw [hleft0, hright0]
          refine ⟨hterm, ⟨⟨hy1_gt_u, hy1_lt_b⟩, trivial⟩, ?_⟩
          intro y hy hy_le
          exact le_csSup hA_bdd ⟨hy.1, hy_le⟩
        · have hj' : j.1 + 1 < n' := by simp at hj_lt; omega
          have hleftj : P.leftEnd j.succ = P''.leftEnd j := by
            rw [P.leftEnd_def, P''.leftEnd_def]; rfl
          have hrightj : P.rightEnd j.succ = P''.rightEnd j := by
            rw [P.rightEnd_def, P''.rightEnd_def]; rfl
          rw [hleftj, hrightj]
          exact hmax'' j hj'

/-- Theorem 4.3 (`main.tex:733`), case $B = B_{\mathrm{exact}}$: for an atomless continuous law
`μ` with `Integrable id μ`, Algorithm $B_{\mathrm{exact}}$ outputs $n$ intervals satisfying
$n \le \frac{1 + P}{4} \sqrt{\frac{b - a}{\varepsilon}} + 1 \le
\frac{1}{2} \sqrt{\frac{b - a}{\varepsilon}} + 1$, deduced via optimality comparison against
Algorithm $B_{1/4}$ (`main.tex:730`). -/
theorem continuous_breakpoints_le_boundExact {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : Integrable id μ) {ε a b : ℝ} (hε : 0 < ε) {n : ℕ}
    (P : IntervalPartition a b n)
    (halg : IsAlgorithmOutput (boundExact μ) Set.univ ε P) :
    let prob := μ.real (Set.Ioc a b)
    (n : ℝ) ≤ (1 + prob) / 4 * Real.sqrt ((b - a) / ε) + 1 ∧
      (1 + prob) / 4 * Real.sqrt ((b - a) / ε) + 1 ≤
        (1 / 2 : ℝ) * Real.sqrt ((b - a) / ε) + 1 := by
  obtain ⟨m, P_q, halg_q⟩ := exists_algorithmOutput_boundQuarter_of_noAtoms μ hε P.left_lt_right
  obtain ⟨hle_q, _⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg_q
  have hfeas_q : IsFeasiblePartition μ ε P_q := by
    rw [isFeasiblePartition_iff]
    intro k
    exact (intervalError_le_boundQuarter_of_le hμ (P_q.leftEnd_lt_rightEnd k).le).trans (hle_q k)
  have hn_le_m : n ≤ m :=
    (algorithmOutput_boundExact_optimal hμ P halg P_q hfeas_q (fun _ ↦ trivial)).2
  obtain ⟨hb1, hb2⟩ := continuous_breakpoints_le_boundQuarter hε P_q halg_q
  exact ⟨(Nat.cast_le.mpr hn_le_m).trans hb1, hb2⟩

end ExactContinuousAlgorithm

end Papers.arxiv_2309_10666
