module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Dobson, "Models, metrics, and their
   formulas for typical electric power system resilience events", arXiv:2303.07930 (v1),
   https://arxiv.org/abs/2303.07930, DOI: https://doi.org/10.1109/TPWRS.2023.3300125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2303_07930.ProcessDefs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# General Area and Nadir Metrics for Resilience Processes

Formalizes Section II (`\label{general}`) and the proportional scaling results of Section VI of
Dobson (`arXiv:2303.07930v1`): area formulas via difference of cumulative curves, commutation of
area and stochastic expectation, the first-moment identity
$\overline{A} = n_c(\overline{r} - \overline{o})$, nadir localization on $[o_b, r_a]$ when
$r_a \ge o_b$ and on $[r_a, o_b]$ when $r_a < o_b$, and proportional area scaling.

## Main results

* `Papers.«arxiv-2303.07930».meanPerformanceArea_eq_integral_sub`:
  $\overline{A} = \int_0^\infty (\overline{O}(t) - \overline{R}(t))\,dt$ (Equation `(A)`).
* `Papers.«arxiv-2303.07930».meanPerformanceArea_eq_expectation`:
  $\overline{A} = -\int_0^\infty \mathbb{E}[P(t)]\,dt = \mathbb{E}[-\int_0^\infty P(t)\,dt]$
  (Equation `(112)`).
* `Papers.«arxiv-2303.07930».meanPerformanceArea_eq_mul_mean_time_diff`:
  $\overline{A} = \int_0^\infty (t\lambda_R(t) - t\lambda_O(t))\,dt =
  n_c(\overline{r} - \overline{o})$ (Equation `(generalarea)`).
* `Papers.«arxiv-2303.07930».meanPerformanceNadir_of_disjoint`:
  when $r_a \ge o_b$, $\overline{P}(t) = -n_c$ on $[o_b, r_a]$ and $\overline{N} = n_c$.
* `Papers.«arxiv-2303.07930».meanPerformanceNadir_eq_neg_sInf_Icc`:
  when $r_a < o_b$, $\overline{N} = -\inf_{t \in [r_a, o_b]} \overline{P}(t)$ and the minimum is
  attained in $[r_a, o_b]$.

## Source correspondence

* `relatemetricsARXIV2.tex` (`arXiv:2303.07930v1`), Section II,
  Equations `(A)`, `(112)`, `(generalarea)`, `(126)`, and Section VI, lines 363–365.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2303_07930

section GeneralArea

/-- Equation `(A)`: the area metric $\overline{A} = -\int_0^\infty \overline{P}(t)\,dt$ equals
the area between the mean outage and mean restore curves,
$\int_0^\infty (\overline{O}(t) - \overline{R}(t))\,dt$. -/
theorem meanPerformanceArea_eq_integral_sub (lamO lamR : ℝ → ℝ) :
    meanPerformanceArea lamO lamR =
      ∫ t in Ioi 0, (outageCumulative lamO t - restoreCumulative lamR t) := by
  rw [meanPerformanceArea_def, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [neg_sub]

/-- Equation `(112)`: for stochastic cumulative outage and restore processes `O` and `R` with
expectations $\mathbb{E}[O(t)] = \overline{O}(t)$ and $\mathbb{E}[R(t)] = \overline{R}(t)$, the
area of the mean performance curve equals the expected area of the stochastic performance curve
$P(t) = R(t) - O(t)$. -/
theorem meanPerformanceArea_eq_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (lamO lamR : ℝ → ℝ)
    (O R : Ω → ℝ → ℝ)
    (hmeanO : ∀ t ∈ Ioi 0, ∫ ω, O ω t ∂P = outageCumulative lamO t)
    (hmeanR : ∀ t ∈ Ioi 0, ∫ ω, R ω t ∂P = restoreCumulative lamR t)
    (hintO : ∀ t ∈ Ioi 0, Integrable (fun ω ↦ O ω t) P)
    (hintR : ∀ t ∈ Ioi 0, Integrable (fun ω ↦ R ω t) P)
    (hprod : Integrable (Function.uncurry fun t ω ↦ R ω t - O ω t)
      ((volume.restrict (Ioi 0)).prod P)) :
    meanPerformanceArea lamO lamR =
      -∫ t in Ioi 0, (∫ ω, (R ω t - O ω t) ∂P) ∧
    meanPerformanceArea lamO lamR =
      ∫ ω, (-∫ t in Ioi 0, (R ω t - O ω t)) ∂P := by
  have h1 : meanPerformanceArea lamO lamR = -∫ t in Ioi 0, (∫ ω, (R ω t - O ω t) ∂P) := by
    rw [meanPerformanceArea_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [integral_sub (hintR t ht) (hintO t ht), hmeanR t ht, hmeanO t ht,
      meanPerformanceCurve_apply]
  have h2 : (-∫ t in Ioi 0, (∫ ω, (R ω t - O ω t) ∂P)) =
      ∫ ω, (-∫ t in Ioi 0, (R ω t - O ω t)) ∂P := by
    rw [integral_integral_swap hprod, integral_neg]
  exact ⟨h1, h1.trans h2⟩

/-- Tail-integral identity via Fubini's theorem: for a non-negative rate $\lambda \ge 0$ with
total $n_c = \int_0^\infty \lambda(\tau)\,d\tau$ and finite first moment,
$\int_0^\infty (n_c - \int_0^t \lambda(\tau)\,d\tau)\,dt =
\int_0^\infty \tau \lambda(\tau)\,d\tau$. -/
theorem integrableOn_and_integral_total_sub_cumulative {lam : ℝ → ℝ}
    (hnonneg : ∀ t, 0 ≤ lam t) (hint : IntegrableOn lam (Ioi 0))
    (hmom : IntegrableOn (fun τ ↦ τ * lam τ) (Ioi 0)) :
    IntegrableOn (fun t ↦ (∫ τ in Ioi 0, lam τ) - outageCumulative lam t) (Ioi 0) ∧
    ∫ t in Ioi 0, ((∫ τ in Ioi 0, lam τ) - outageCumulative lam t) =
      ∫ τ in Ioi 0, τ * lam τ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ lam p.1)
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hF_aesm : AEStronglyMeasurable F (μ.prod μ) :=
    (hint.aestronglyMeasurable.comp_fst).indicator hS_meas
  have hslice_norm : ∀ τ : ℝ, 0 < τ → (∫ t, ‖F (τ, t)‖ ∂μ) = ‖τ * lam τ‖ := by
    intro τ hτ_pos
    have hfn : (fun t ↦ ‖F (τ, t)‖) = (Iio τ).indicator (fun _ ↦ ‖lam τ‖) := by
      ext t; by_cases ht : t < τ <;> simp [F, S, ht]
    have hIoo : (Ioi (0 : ℝ)).indicator ((Iio τ).indicator (fun _ ↦ ‖lam τ‖)) =
        (Ioo (0 : ℝ) τ).indicator (fun _ ↦ ‖lam τ‖) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) τ
      · simp [ht.1, ht.2]
      · by_cases ht0 : 0 < t
        · have hnot : ¬ t < τ := fun hlt ↦ ht ⟨ht0, hlt⟩
          simp [ht0, hnot]
        · simp [ht0]
    dsimp only [μ]
    rw [hfn, ← integral_indicator measurableSet_Ioi, hIoo,
      integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hτ_pos.le, sub_zero, Real.norm_of_nonneg (hnonneg τ),
      Real.norm_of_nonneg (mul_nonneg hτ_pos.le (hnonneg τ))]
  have hF_prod : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_aesm]
    refine ⟨?_, ?_⟩
    · dsimp only [μ]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have hfn : (fun t ↦ F (τ, t)) = (Iio τ).indicator (fun _ ↦ lam τ) := by
        ext t; by_cases ht : t < τ <;> simp [F, S, ht]
      rw [hfn, integrable_indicator_iff measurableSet_Iio]
      refine integrableOn_const ?_
      rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    · have hcongr : (fun τ ↦ ∫ t, ‖F (τ, t)‖ ∂μ) =ᵐ[μ] fun τ ↦ ‖τ * lam τ‖ := by
        dsimp only [μ]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        exact hslice_norm τ hτ
      exact hmom.norm.congr hcongr.symm
  have htail_eq : ∀ t : ℝ, 0 < t →
      (∫ τ in Ioi 0, lam τ) - outageCumulative lam t = ∫ τ, F (τ, t) ∂μ := by
    intro t ht
    have hsplit : ∫ τ in Ioi 0, lam τ =
        (∫ τ in Ioc 0 t, lam τ) + ∫ τ in Ioi t, lam τ := by
      rw [← Ioc_union_Ioi_eq_Ioi ht.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht.le))]
    have hfn : (fun τ ↦ F (τ, t)) = (Ioi t).indicator lam := by
      ext τ; by_cases hlt : t < τ <;> simp [F, S, hlt]
    rw [outageCumulative_def]; dsimp only [μ]
    rw [hsplit, add_sub_cancel_left, hfn, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht.le)]
  have hint_left :
      IntegrableOn (fun t ↦ (∫ τ in Ioi 0, lam τ) - outageCumulative lam t) (Ioi 0) := by
    have hcongr_t : (fun t ↦ ∫ τ, F (τ, t) ∂μ) =ᵐ[μ]
        fun t ↦ (∫ τ in Ioi 0, lam τ) - outageCumulative lam t := by
      dsimp only [μ]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (htail_eq t ht).symm
    exact hF_prod.integral_prod_right.congr hcongr_t
  have hint_eq : ∫ t in Ioi 0, ((∫ τ in Ioi 0, lam τ) - outageCumulative lam t) =
      ∫ τ in Ioi 0, τ * lam τ := by
    have hcongr_t : (fun t ↦ (∫ τ in Ioi 0, lam τ) - outageCumulative lam t) =ᵐ[μ]
        fun t ↦ ∫ τ, F (τ, t) ∂μ := by
      dsimp only [μ]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact htail_eq t ht
    have hF_uncurry : Integrable (Function.uncurry fun τ t ↦ F (τ, t)) (μ.prod μ) := hF_prod
    change (∫ t, ((∫ τ in Ioi 0, lam τ) - outageCumulative lam t) ∂μ) = ∫ τ, τ * lam τ ∂μ
    rw [integral_congr_ae hcongr_t, ← integral_integral_swap hF_uncurry]
    refine integral_congr_ae ?_
    dsimp only [μ]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hfn : (fun t ↦ F (τ, t)) = (Iio τ).indicator (fun _ ↦ lam τ) := by
      ext t; by_cases ht : t < τ <;> simp [F, S, ht]
    have hIoo : (Ioi (0 : ℝ)).indicator ((Iio τ).indicator (fun _ ↦ lam τ)) =
        (Ioo (0 : ℝ) τ).indicator (fun _ ↦ lam τ) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) τ
      · simp [ht.1, ht.2]
      · by_cases ht0 : 0 < t
        · have hnot : ¬ t < τ := fun hlt ↦ ht ⟨ht0, hlt⟩
          simp [ht0, hnot]
        · simp [ht0]
    rw [hfn, ← integral_indicator measurableSet_Ioi, hIoo,
      integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hτ.le, sub_zero]
  exact ⟨hint_left, hint_eq⟩

private lemma restoreCumulative_eq_outageCumulative (lam : ℝ → ℝ) :
    restoreCumulative lam = outageCumulative lam := by
  rw [restoreCumulative_def, outageCumulative_def]

/-- Equation `(generalarea)`, first-moment form:
$\overline{A} = \int_0^\infty (t\lambda_R(t) - t\lambda_O(t))\,dt$. -/
theorem meanPerformanceArea_eq_first_moment_diff {lamO lamR : ℝ → ℝ}
    (hnonnegO : ∀ t, 0 ≤ lamO t) (hnonnegR : ∀ t, 0 ≤ lamR t)
    (hintO : IntegrableOn lamO (Ioi 0)) (hintR : IntegrableOn lamR (Ioi 0))
    (hmomO : IntegrableOn (fun τ ↦ τ * lamO τ) (Ioi 0))
    (hmomR : IntegrableOn (fun τ ↦ τ * lamR τ) (Ioi 0))
    (htot : ∫ τ in Ioi 0, lamO τ = ∫ τ in Ioi 0, lamR τ) :
    meanPerformanceArea lamO lamR = ∫ τ in Ioi 0, (τ * lamR τ - τ * lamO τ) := by
  rcases integrableOn_and_integral_total_sub_cumulative hnonnegO hintO hmomO with ⟨hint_tO, heq_tO⟩
  rcases integrableOn_and_integral_total_sub_cumulative hnonnegR hintR hmomR with ⟨hint_tR, heq_tR⟩
  rw [← restoreCumulative_eq_outageCumulative lamR] at hint_tR heq_tR
  have hdiff_fn : (fun t ↦ outageCumulative lamO t - restoreCumulative lamR t) =
      fun t ↦ ((∫ τ in Ioi 0, lamR τ) - restoreCumulative lamR t) -
        ((∫ τ in Ioi 0, lamO τ) - outageCumulative lamO t) := by
    ext t
    rw [htot]
    ring
  rw [meanPerformanceArea_eq_integral_sub, hdiff_fn, integral_sub hint_tR hint_tO, heq_tR, heq_tO,
    integral_sub hmomR hmomO]

/-- Equation `(generalarea)`, mean-time form:
$\overline{A} = n_c \int_0^\infty (t f_r(t) - t f_o(t))\,dt = n_c(\overline{r} - \overline{o})$. -/
theorem meanPerformanceArea_eq_mul_mean_time_diff {lamO lamR : ℝ → ℝ} {nc : ℝ}
    (hnonnegO : ∀ t, 0 ≤ lamO t) (hnonnegR : ∀ t, 0 ≤ lamR t)
    (hintO : IntegrableOn lamO (Ioi 0)) (hintR : IntegrableOn lamR (Ioi 0))
    (hmomO : IntegrableOn (fun τ ↦ τ * lamO τ) (Ioi 0))
    (hmomR : IntegrableOn (fun τ ↦ τ * lamR τ) (Ioi 0))
    (htotO : ∫ τ in Ioi 0, lamO τ = nc) (htotR : ∫ τ in Ioi 0, lamR τ = nc) :
    meanPerformanceArea lamO lamR =
      nc * ∫ τ in Ioi 0, (τ * normalizedDensity lamR nc τ - τ * normalizedDensity lamO nc τ) ∧
    meanPerformanceArea lamO lamR =
      nc * (meanEventTime lamR nc - meanEventTime lamO nc) := by
  have h1 : meanPerformanceArea lamO lamR =
      nc * (meanEventTime lamR nc - meanEventTime lamO nc) := by
    rw [meanPerformanceArea_eq_first_moment_diff hnonnegO hnonnegR hintO hintR hmomO hmomR
      (htotO.trans htotR.symm), integral_sub hmomR hmomO,
      meanEventTime_eq_div nc, meanEventTime_eq_div nc, ← sub_div]
    by_cases hnc : nc = 0
    · subst hnc
      have hzeroO : lamO =ᵐ[volume.restrict (Ioi 0)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonnegO) hintO).mp htotO
      have hzeroR : lamR =ᵐ[volume.restrict (Ioi 0)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonnegR) hintR).mp htotR
      have hmomO0 : ∫ τ in Ioi 0, τ * lamO τ = 0 :=
        integral_eq_zero_of_ae (hzeroO.mono fun τ hτ ↦ by simp [hτ])
      have hmomR0 : ∫ τ in Ioi 0, τ * lamR τ = 0 :=
        integral_eq_zero_of_ae (hzeroR.mono fun τ hτ ↦ by simp [hτ])
      rw [hmomO0, hmomR0]
      simp
    · exact (mul_div_cancel₀ _ hnc).symm
  have h2 : meanPerformanceArea lamO lamR =
      nc * ∫ τ in Ioi 0, (τ * normalizedDensity lamR nc τ - τ * normalizedDensity lamO nc τ) := by
    have hnormO : IntegrableOn (fun τ ↦ τ * normalizedDensity lamO nc τ) (Ioi 0) := by
      have hfn : (fun τ ↦ τ * normalizedDensity lamO nc τ) = fun τ ↦ (τ * lamO τ) * nc⁻¹ := by
        ext τ; simp [normalizedDensity_apply]; ring
      rw [hfn]; exact hmomO.mul_const _
    have hnormR : IntegrableOn (fun τ ↦ τ * normalizedDensity lamR nc τ) (Ioi 0) := by
      have hfn : (fun τ ↦ τ * normalizedDensity lamR nc τ) = fun τ ↦ (τ * lamR τ) * nc⁻¹ := by
        ext τ; simp [normalizedDensity_apply]; ring
      rw [hfn]; exact hmomR.mul_const _
    rw [h1, integral_sub hnormR hnormO, meanEventTime_def, meanEventTime_def]
  exact ⟨h2, h1⟩

/-- Section VI scaling identity: scaling both rates by `α` scales $\overline{A}$ by `α`
(e.g., a 10% reduction $\alpha = 0.9$ in $n_c$ yields a 10% reduction in $\overline{A}$). -/
theorem meanPerformanceArea_scale_rates (lamO lamR : ℝ → ℝ) (α : ℝ) :
    meanPerformanceArea (fun t ↦ α * lamO t) (fun t ↦ α * lamR t) =
      α * meanPerformanceArea lamO lamR := by
  have hO : ∀ t, outageCumulative (fun s ↦ α * lamO s) t = α * outageCumulative lamO t := by
    intro t
    rw [outageCumulative_def, outageCumulative_def]; dsimp only
    exact integral_const_mul α lamO
  have hR : ∀ t, restoreCumulative (fun s ↦ α * lamR s) t = α * restoreCumulative lamR t := by
    intro t
    rw [restoreCumulative_def, restoreCumulative_def]; dsimp only
    exact integral_const_mul α lamR
  rw [meanPerformanceArea_def, meanPerformanceArea_def]
  have hfn : (fun t ↦ meanPerformanceCurve (fun s ↦ α * lamO s) (fun s ↦ α * lamR s) t) =
      fun t ↦ α * meanPerformanceCurve lamO lamR t := by
    ext t; simp [hO t, hR t, mul_sub]
  rw [hfn, integral_const_mul, mul_neg]

end GeneralArea

section GeneralNadir

/-- When restores do not begin until outages end ($o_b \le r_a$), the mean performance curve
takes the constant value $-n_c$ throughout $[o_b, r_a]$. -/
theorem meanPerformanceCurve_eq_neg_total_on_Icc_of_disjoint {lamO lamR : ℝ → ℝ}
    {ob ra nc : ℝ} (hob : 0 ≤ ob) (hintO : IntegrableOn lamO (Ioi 0))
    (hsuppO : ∀ t, ob < t → lamO t = 0) (htotO : ∫ τ in Ioi 0, lamO τ = nc)
    (hsuppR : ∀ t, t < ra → lamR t = 0) {t : ℝ} (ht : t ∈ Icc ob ra) :
    meanPerformanceCurve lamO lamR t = -nc := by
  rw [meanPerformanceCurve_apply, restoreCumulative_eq_zero_of_support hsuppR ht.2,
    outageCumulative_eq_total_of_support hob hintO hsuppO ht.1, htotO, zero_sub]

/-- Section II, lines 130–135: when $r_a \ge o_b$, the nadir occurs throughout $[o_b, r_a]$ and
equals $\overline{N} = n_c$. -/
theorem meanPerformanceNadir_of_disjoint {lamO lamR : ℝ → ℝ} {ob ra nc : ℝ}
    (hob : 0 ≤ ob) (hora : ob ≤ ra)
    (hnonnegO : ∀ t, 0 ≤ lamO t) (hnonnegR : ∀ t, 0 ≤ lamR t)
    (hintO : IntegrableOn lamO (Ioi 0))
    (hsuppO : ∀ t, ob < t → lamO t = 0) (htotO : ∫ τ in Ioi 0, lamO τ = nc)
    (hsuppR : ∀ t, t < ra → lamR t = 0) :
    meanPerformanceNadir lamO lamR = nc := by
  rw [meanPerformanceNadir_def]
  have hmem : -nc ∈ meanPerformanceCurve lamO lamR '' Ici 0 :=
    ⟨ob, hob, meanPerformanceCurve_eq_neg_total_on_Icc_of_disjoint hob hintO hsuppO htotO hsuppR
      ⟨le_rfl, hora⟩⟩
  have hlb : ∀ y ∈ meanPerformanceCurve lamO lamR '' Ici 0, -nc ≤ y := by
    rintro y ⟨t, _, rfl⟩
    have hO : outageCumulative lamO t ≤ nc :=
      (outageCumulative_le_total hnonnegO hintO t).trans_eq htotO
    have hR : 0 ≤ restoreCumulative lamR t := restoreCumulative_nonneg hnonnegR t
    rw [meanPerformanceCurve_apply]
    linarith
  have hsInf : sInf (meanPerformanceCurve lamO lamR '' Ici 0) = -nc :=
    le_antisymm (csInf_le ⟨-nc, hlb⟩ hmem) (le_csInf ⟨-nc, hmem⟩ hlb)
  rw [hsInf, neg_neg]

/-- Section II, lines 139–141: when $0 \le r_a < o_b$, the minimum of $\overline{P}(t)$ over
$t \ge 0$ is attained inside $[r_a, o_b]$ and
$\overline{N} = -\inf_{t \in [r_a, o_b]} \overline{P}(t)$. -/
theorem meanPerformanceNadir_eq_neg_sInf_Icc {lamO lamR : ℝ → ℝ} {ra ob : ℝ}
    (hra : 0 ≤ ra) (hraob : ra < ob)
    (hnonnegO : ∀ t, 0 ≤ lamO t) (hnonnegR : ∀ t, 0 ≤ lamR t)
    (hintO : IntegrableOn lamO (Ioi 0)) (hintR : IntegrableOn lamR (Ioi 0))
    (hsuppO : ∀ t, ob < t → lamO t = 0)
    (hsuppR : ∀ t, t < ra → lamR t = 0) :
    meanPerformanceNadir lamO lamR = -sInf (meanPerformanceCurve lamO lamR '' Icc ra ob) ∧
    ∃ tMin ∈ Icc ra ob, ∀ t ∈ Ici 0,
      meanPerformanceCurve lamO lamR tMin ≤ meanPerformanceCurve lamO lamR t := by
  have hcont : Continuous (meanPerformanceCurve lamO lamR) :=
    continuous_meanPerformanceCurve hintO hintR
  have hne_Icc : (Icc ra ob).Nonempty := ⟨ra, ⟨le_rfl, hraob.le⟩⟩
  obtain ⟨tMin, htMin_mem, htMin_min⟩ :=
    isCompact_Icc.exists_isMinOn hne_Icc hcont.continuousOn
  have hob_nonneg : 0 ≤ ob := hra.trans hraob.le
  have hglob : ∀ t ∈ Ici (0 : ℝ),
      meanPerformanceCurve lamO lamR tMin ≤ meanPerformanceCurve lamO lamR t := by
    intro t _
    by_cases ht1 : t ≤ ra
    · have hle_ra : meanPerformanceCurve lamO lamR ra ≤ meanPerformanceCurve lamO lamR t := by
        rw [meanPerformanceCurve_apply, meanPerformanceCurve_apply,
          restoreCumulative_eq_zero_of_support hsuppR le_rfl,
          restoreCumulative_eq_zero_of_support hsuppR ht1]
        have hmono := outageCumulative_mono hnonnegO hintO ht1
        linarith
      exact (htMin_min ⟨le_rfl, hraob.le⟩).trans hle_ra
    · push Not at ht1
      by_cases ht2 : t ≤ ob
      · exact htMin_min ⟨ht1.le, ht2⟩
      · push Not at ht2
        have hle_ob : meanPerformanceCurve lamO lamR ob ≤ meanPerformanceCurve lamO lamR t := by
          rw [meanPerformanceCurve_apply, meanPerformanceCurve_apply,
            outageCumulative_eq_total_of_support hob_nonneg hintO hsuppO le_rfl,
            outageCumulative_eq_total_of_support hob_nonneg hintO hsuppO ht2.le]
          have hmono := restoreCumulative_mono hnonnegR hintR ht2.le
          linarith
        exact (htMin_min ⟨hraob.le, le_rfl⟩).trans hle_ob
  have htMin_nonneg : tMin ∈ Ici (0 : ℝ) := hra.trans htMin_mem.1
  have hsInf_Ici : sInf (meanPerformanceCurve lamO lamR '' Ici 0) =
      meanPerformanceCurve lamO lamR tMin := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨meanPerformanceCurve lamO lamR tMin, by
        rintro y ⟨t, ht, rfl⟩; exact hglob t ht⟩ ⟨tMin, htMin_nonneg, rfl⟩
    · refine le_csInf ⟨meanPerformanceCurve lamO lamR tMin, ⟨tMin, htMin_nonneg, rfl⟩⟩ ?_
      rintro y ⟨t, ht, rfl⟩; exact hglob t ht
  have hsInf_Icc : sInf (meanPerformanceCurve lamO lamR '' Icc ra ob) =
      meanPerformanceCurve lamO lamR tMin := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨meanPerformanceCurve lamO lamR tMin, by
        rintro y ⟨t, ht, rfl⟩; exact htMin_min ht⟩ ⟨tMin, htMin_mem, rfl⟩
    · refine le_csInf ⟨meanPerformanceCurve lamO lamR tMin, ⟨tMin, htMin_mem, rfl⟩⟩ ?_
      rintro y ⟨t, ht, rfl⟩; exact htMin_min ht
  refine ⟨?_, ⟨tMin, htMin_mem, hglob⟩⟩
  rw [meanPerformanceNadir_def, hsInf_Ici, hsInf_Icc]

end GeneralNadir

end Papers.arxiv_2303_07930
