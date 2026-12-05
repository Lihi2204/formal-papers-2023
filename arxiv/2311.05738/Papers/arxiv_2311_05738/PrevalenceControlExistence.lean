module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05738.PrevalenceControl

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Prevalence Pontryagin / KKT Conditions, Global Existence, and Terminal Decline

This module completes the formalization under standard Lean axioms of Remark 3.2 from
Alexandra Smirnova and Xiaojing Ye, *On Optimal Control at the Onset of a New Viral Outbreak*
(`arXiv:2311.05738`), building on `Papers.arxiv_2311_05738.PrevalenceControl`.

## Main declarations

* `Papers.arxiv_2311_05738.ae_eq_invMarginalCost_of_isOptimalAdmissiblePrevalenceControl`,
  `Papers.arxiv_2311_05738.eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl`,
  `Papers.arxiv_2311_05738.terminal_eq_zero_of_isOptimalClassicalPrevalenceControl`,
  `Papers.arxiv_2311_05738.kkt_of_isOptimalClassicalPrevalenceControl`: Pontryagin / KKT
  characterization $u(t) = (c')^{-1}_+(\tilde{\psi}(t) / \lambda)$, terminal vanishing
  $u(T) = 0$, and full KKT complementarity system `(C1)–(C4)` on $[0, T]$.
* `Papers.arxiv_2311_05738.exists_isOptimalPrevalenceControl`: global existence of a control
  minimizing `sirPrevalenceObjective` simultaneously over all measurable $L^1$ admissible controls
  and over all classical continuous admissible controls.
* `Papers.arxiv_2311_05738.exists_terminal_decline_of_isOptimalClassicalPrevalenceControl`,
  `Papers.arxiv_2311_05738.exists_strict_terminal_decline_of_isOptimalClassicalPrevalenceControl`,
  `Papers.arxiv_2311_05738.
    exists_continuous_rep_terminal_decline_of_isOptimalAdmissiblePrevalenceControl`,
  `Papers.arxiv_2311_05738.exists_costC3_optimalPrevalenceControl_strict_terminal_decline`:
  general and strict positive-state terminal decline of the optimal prevalence control on
  $[\tilde{\tau}, T]$ with $u(T) = 0$ and explicit negative derivative up to $t = T$, measurable
  $L^1$ continuous-representative upgrade, and concrete positive-state instantiation with `costC3`.

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`).
* Remark 3.2, Eq. (3.10) (, lines 214–220):
  `ae_eq_invMarginalCost_of_isOptimalAdmissiblePrevalenceControl`,
  `eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl`,
  `terminal_eq_zero_of_isOptimalClassicalPrevalenceControl`,
  `kkt_of_isOptimalClassicalPrevalenceControl`,
  `exists_isOptimalPrevalenceControl`,
  `exists_terminal_decline_of_isOptimalClassicalPrevalenceControl`,
  `exists_strict_terminal_decline_of_isOptimalClassicalPrevalenceControl`,
  `exists_continuous_rep_terminal_decline_of_isOptimalAdmissiblePrevalenceControl`,
  `exists_costC3_optimalPrevalenceControl_strict_terminal_decline`.

## Formalization Notes

None (uses the two-sided barrier cost predicate `IsBarrierCost` established in
`Papers.arxiv_2311_05738.BarrierCost`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2311_05738

private noncomputable def prevCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma aestronglyMeasurable_comp_Ico {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w μ) (hw_mem : ∀ᵐ t ∂μ, w t ∈ Ico (0 : ℝ) 1) :
    AEStronglyMeasurable (fun t ↦ c (w t)) μ := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    dsimp only [r]
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two h1
    linarith
  have hr_lt : ∀ n, r n < 1 := fun n ↦ by
    dsimp only [r]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  let f : ℕ → ℝ → ℝ := fun n t ↦ c (min (r n) (max 0 (w t)))
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) μ := fun n ↦ by
    let proj : ℝ → Icc (0 : ℝ) (r n) := fun x ↦
      ⟨min (r n) (max 0 x), ⟨le_min (hr_pos n).le (le_max_left 0 x), min_le_left _ _⟩⟩
    have hproj_cont : Continuous proj :=
      Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _
    have hc_sub : Continuous (fun z : Icc (0 : ℝ) (r n) ↦ c z.1) :=
      (hc.continuousOn.mono ((Icc_subset_Ico_right (hr_lt n)).trans hc.Ico_subset)).comp_continuous
        continuous_subtype_val fun z ↦ z.2
    exact (hc_sub.comp hproj_cont).comp_aestronglyMeasurable hw_m
  refine aestronglyMeasurable_of_tendsto_ae atTop hf_meas ?_
  filter_upwards [hw_mem] with t ht
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [r, sub_zero] using tendsto_const_nhds.sub h0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr_tend.eventually (Ioi_mem_nhds ht.2)] with n hn
  dsimp only [f]
  rw [max_eq_right ht.1, min_eq_right hn.le]

private lemma integrableOn_finset_sum_Icc {ι : Type*} (s : Finset ι) {T : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) (Icc 0 T)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Icc 0 T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Icc {ι : Type*} (s : Finset ι) {T : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) (Icc 0 T)) :
    (∫ t in Icc 0 T, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in Icc 0 T, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Icc s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Localized Tent Variations and Pontryagin / KKT Conditions -/

private lemma continuous_sirControlDeriv (β : ℝ) : Continuous (sirControlDeriv β) := by
  have heq : sirControlDeriv β = fun x ↦ -(sirField β 0 x 0) := by
    ext x i; fin_cases i <;> simp [sirField_def, sirControlDeriv_def]
  rw [heq]
  exact ((continuous_sirField β 0).comp (continuous_id.prodMk continuous_const)).neg

private lemma exists_tent_variation_bound {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsAdmissibleControl T u) (hcu : IntegrableOn (fun t ↦ c (u t)) (Icc 0 T))
    (τ : ℝ) {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (0 : ℝ) 1) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      let v : ℝ → ℝ := fun t ↦ u t + ε * prevTent τ ε t * (u₀ - u t)
      IsAdmissibleControl T v ∧ IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) ∧
        (ContinuousOn u (Icc 0 T) → IsClassicalAdmissibleControl T v) ∧
        (ε ^ 2)⁻¹ * (sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v -
            sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u) ≤
          (ε⁻¹ * ∫ t in 0..T, prevTent τ ε t *
            ((lam * c u₀ - prevalenceSwitchingSignal β γ T x₀ u t * u₀) -
              (lam * c (u t) - prevalenceSwitchingSignal β γ T x₀ u t * u t))) +
            C_rem * ε ^ 2 := by
  have hx_mem := sirTraj_mem_probSimplex (β := β) hT hγ.le hx₀ hu.integrableOn
  have hp_cont := continuousOn_prevalenceAdjoint (β := β) hT hγ.le hx₀ hu.integrableOn
  obtain ⟨P₀, hP₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  set P_max : ℝ := max P₀ 0
  have hP_nn : 0 ≤ P_max := le_max_right P₀ 0
  have hP_bdd : ∀ t ∈ Icc 0 T, ‖prevalenceAdjoint β γ T x₀ u t‖ ≤ P_max := fun t ht ↦
    (hP₀ t ht).trans (le_max_left P₀ 0)
  set C_G : ℝ := 2 * |β| * Real.exp ((4 * |β| + 2 * |γ|) * T)
  have hCG_nn : 0 ≤ C_G := by positivity
  set C_rem : ℝ := P_max * (2 * |β| * (T * C_G ^ 2 + 4 * C_G))
  refine ⟨C_rem, by positivity, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let v : ℝ → ℝ := fun t ↦ u t + ε * prevTent τ ε t * (u₀ - u t)
  have hα_mem : ∀ t, ε * prevTent τ ε t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨mul_nonneg hε_pos.le (prevTent_nonneg τ ε t),
      (mul_le_mul hε.2 (prevTent_le_one hε_pos t)
        (prevTent_nonneg τ ε t) zero_le_one).trans_eq (mul_one 1)⟩
  have hv_Ico : ∀ t ∈ Icc 0 T, v t ∈ Ico (0 : ℝ) 1 := fun t ht ↦ by
    have hconv : v t = (1 - ε * prevTent τ ε t) * u t + (ε * prevTent τ ε t) * u₀ := by
      dsimp [v]; ring
    rw [hconv]
    exact convex_Ico (0 : ℝ) 1 (hu.2 t ht) hu₀ (sub_nonneg.mpr (hα_mem t).2)
      (hα_mem t).1 (sub_add_cancel 1 _)
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)) :=
    hu.integrableOn.aestronglyMeasurable.add
      ((aestronglyMeasurable_const.mul (continuous_prevTent τ ε).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.sub hu.integrableOn.aestronglyMeasurable))
  have hv_adm : IsAdmissibleControl T v :=
    isAdmissibleControl_of_aestronglyMeasurable hv_meas hv_Ico
  have hcv_sec : ∀ t ∈ Icc 0 T,
      c (v t) ≤ c (u t) + ε * prevTent τ ε t * (c u₀ - c (u t)) := fun t ht ↦ by
    have hconv : v t = (1 - ε * prevTent τ ε t) * u t + (ε * prevTent τ ε t) * u₀ := by
      dsimp [v]; ring
    have hle := hc.convexOn_Ico.2 (hu.2 t ht) hu₀ (sub_nonneg.mpr (hα_mem t).2)
      (hα_mem t).1 (sub_add_cancel 1 _)
    simp only [smul_eq_mul] at hle
    rw [hconv]; linarith
  have hcv_int : IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) := by
    refine (hcu.add (continuousOn_const (c := max (c u₀) 0).integrableOn_Icc)).mono'
      (aestronglyMeasurable_comp_Ico hc hv_meas
        (ae_restrict_of_forall_mem measurableSet_Icc hv_Ico)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (hc.nonneg_of_mem_Ico (hv_Ico t ht))]
    have h1 := hcv_sec t ht
    have h2 : ε * prevTent τ ε t * (c u₀ - c (u t)) ≤ max (c u₀) 0 := by
      have hcu_nn := hc.nonneg_of_mem_Ico (hu.2 t ht)
      have hle_max : c u₀ - c (u t) ≤ max (c u₀) 0 := by
        linarith [le_max_left (c u₀) 0, le_max_right (c u₀) 0]
      exact (mul_le_mul_of_nonneg_left hle_max (hα_mem t).1).trans
        ((mul_le_mul_of_nonneg_right (hα_mem t).2 (le_max_right _ _)).trans_eq (one_mul _))
    linarith
  have hv_class : ContinuousOn u (Icc 0 T) → IsClassicalAdmissibleControl T v := fun hu_c ↦
    ⟨hu_c.add ((continuousOn_const.mul (continuous_prevTent τ ε).continuousOn).mul
      (continuousOn_const.sub hu_c)), hv_Ico⟩
  refine ⟨hv_adm, hcv_int, hv_class, ?_⟩
  have hvu_bnd : ∀ t ∈ Icc 0 T, |v t - u t| ≤ ε * prevTent τ ε t := fun t ht ↦ by
    have hsub : v t - u t = ε * prevTent τ ε t * (u₀ - u t) := by dsimp [v]; ring
    have hu_diff : |u₀ - u t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hu₀.1, (hu.2 t ht).2], by linarith [hu₀.2, (hu.2 t ht).1]⟩
    rw [hsub, abs_mul, abs_of_nonneg (hα_mem t).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu_diff (hα_mem t).1
  have hint_vu : (∫ s in 0..T, |v s - u s|) ≤ ε ^ 2 := by
    calc (∫ s in 0..T, |v s - u s|)
      _ ≤ ∫ s in 0..T, ε * prevTent τ ε s := intervalIntegral.integral_mono_on hT
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            (hv_adm.integrableOn.sub hu.integrableOn).norm)
          ((continuous_const.mul (continuous_prevTent τ ε)).intervalIntegrable 0 T) hvu_bnd
      _ = ε * ∫ s in 0..T, prevTent τ ε s := intervalIntegral.integral_const_mul _ _
      _ ≤ ε * ε := mul_le_mul_of_nonneg_left (integral_prevTent_le hT hε_pos) hε_pos.le
      _ = ε ^ 2 := (sq ε).symm
  have htraj_bnd : ∀ t ∈ Icc 0 T,
      ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ≤ C_G * ε ^ 2 := fun t ht ↦ by
    calc ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖
      _ ≤ (2 * |β| * ∫ s in 0..T, |v s - u s|) * Real.exp ((4 * |β| + 2 * |γ|) * t) :=
          sirTraj_norm_sub_le (β := β) (γ := γ) hT hγ.le hx₀ hu hv_adm t ht
      _ ≤ (2 * |β| * ε ^ 2) * Real.exp ((4 * |β| + 2 * |γ|) * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hint_vu (by positivity))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
            (Real.exp_nonneg _) (by positivity)
      _ = C_G * ε ^ 2 := by dsimp [C_G]; ring
  let ψ : ℝ → ℝ := prevalenceSwitchingSignal β γ T x₀ u
  let R_rem : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    sirField β γ (sirTraj β γ T x₀ v t) (v t) - sirField β γ (sirTraj β γ T x₀ u t) (u t) -
      sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
        (sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t) -
      (v t - u t) • sirControlDeriv β (sirTraj β γ T x₀ u t)
  have hy_mem := sirTraj_mem_probSimplex (β := β) hT hγ.le hx₀ hv_adm.integrableOn
  have hrem_pt : ∀ t ∈ Icc 0 T,
      inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t) ≤
        P_max * (2 * |β| * (C_G ^ 2 * ε ^ 4 + 4 * C_G * ε ^ 3 * prevTent τ ε t)) := fun t ht ↦ by
    have h1u : |1 - u t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hu.lt_one ht).le], by linarith [hu.nonneg ht]⟩
    have hq1 : |1 - u t| * ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ^ 2 ≤ C_G ^ 2 * ε ^ 4 := by
      calc |1 - u t| * ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ^ 2
        _ ≤ 1 * (C_G * ε ^ 2) ^ 2 := by gcongr; exact htraj_bnd t ht
        _ = C_G ^ 2 * ε ^ 4 := by ring
    have hq2 : 4 * |v t - u t| * ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ≤
        4 * C_G * ε ^ 3 * prevTent τ ε t := by
      calc 4 * |v t - u t| * ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖
        _ ≤ 4 * (ε * prevTent τ ε t) * (C_G * ε ^ 2) := by
            gcongr
            · exact mul_nonneg (by positivity) (mul_nonneg hε_pos.le (prevTent_nonneg τ ε t))
            · exact hvu_bnd t ht
            · exact htraj_bnd t ht
        _ = 4 * C_G * ε ^ 3 * prevTent τ ε t := by ring
    calc inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t)
      _ ≤ ‖prevalenceAdjoint β γ T x₀ u t‖ * ‖R_rem t‖ := real_inner_le_norm _ _
      _ ≤ P_max * (2 * |β| * (|1 - u t| * ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ^ 2 +
            4 * |v t - u t| * ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖)) :=
          mul_le_mul (hP_bdd t ht) (norm_sirTaylorRemainder_le (β := β) (γ := γ)
            (hx_mem t ht) (hy_mem t ht) (u t) (v t)) (norm_nonneg _) hP_nn
      _ ≤ P_max * (2 * |β| * (C_G ^ 2 * ε ^ 4 + 4 * C_G * ε ^ 3 * prevTent τ ε t)) := by gcongr
  have hrem_ii : IntervalIntegrable
      (fun t ↦ inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t)) volume 0 T := by
    have hx_c := (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀
      hu.integrableOn).continuousOn hT
    have hy_c := (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀
      hv_adm.integrableOn).continuousOn hT
    have hxy_c := hy_c.sub hx_c
    have hA_comp : IntegrableOn
        (fun t ↦ sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
          (sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t)) (Icc 0 T) := by
      have hterm := IntegrableOn.mul_continuousOn
        (((continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu.integrableOn).const_mul (-β))
        ((((prevCoord 1).continuous.comp_continuousOn hx_c).mul
            ((prevCoord 0).continuous.comp_continuousOn hxy_c)).add
          (((prevCoord 0).continuous.comp_continuousOn hx_c).mul
            ((prevCoord 1).continuous.comp_continuousOn hxy_c))) isCompact_Icc
      have hdy1 : IntegrableOn (fun t ↦ γ * (sirTraj β γ T x₀ v t 1 - sirTraj β γ T x₀ u t 1))
          (Icc 0 T) :=
        (((prevCoord 1).continuous.comp_continuousOn hxy_c).const_mul γ).integrableOn_Icc
      refine (((hterm.smul_const (sirVec 1 0 0)).add
        ((hterm.neg.sub hdy1).smul_const (sirVec 0 1 0))).add
        (hdy1.smul_const (sirVec 0 0 1))).congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
      ext i; fin_cases i <;> simp [sirStateJacobian_apply, prevCoord]
    have hcd_int : IntegrableOn
        (fun t ↦ (v t - u t) • sirControlDeriv β (sirTraj β γ T x₀ u t)) (Icc 0 T) :=
      (hv_adm.integrableOn.sub hu.integrableOn).smul_continuousOn
        ((continuous_sirControlDeriv β).comp_continuousOn hx_c) isCompact_Icc
    have hR_int := (((integrableOn_sirField_comp β γ hv_adm.integrableOn hy_c).sub
      (integrableOn_sirField_comp β γ hu.integrableOn hx_c)).sub hA_comp).sub hcd_int
    have hcoord_int : ∀ i : Fin 3, IntegrableOn
        (fun t ↦ prevalenceAdjoint β γ T x₀ u t i * R_rem t i) (Icc 0 T) := fun i ↦
      IntegrableOn.continuousOn_mul ((prevCoord i).continuous.comp_continuousOn hp_cont)
        ((prevCoord i).integrable_comp hR_int) isCompact_Icc
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((((hcoord_int 0).add (hcoord_int 1)).add (hcoord_int 2)).congr_fun
        (fun t _ ↦ by simp only [Pi.add_apply]; rw [inner_euclideanThree]) measurableSet_Icc)
  have hrem_int : (∫ t in 0..T, inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t)) ≤
      C_rem * ε ^ 4 := by
    calc (∫ t in 0..T, inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t))
      _ ≤ ∫ t in 0..T, P_max * (2 * |β| * (C_G ^ 2 * ε ^ 4 + 4 * C_G * ε ^ 3 * prevTent τ ε t)) :=
          intervalIntegral.integral_mono_on hT hrem_ii
            ((continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add
              (continuousOn_const.mul
                (continuous_prevTent τ ε).continuousOn)))).intervalIntegrable_of_Icc hT) hrem_pt
      _ = P_max * (2 * |β| * (C_G ^ 2 * ε ^ 4 * T +
            4 * C_G * ε ^ 3 * ∫ t in 0..T, prevTent τ ε t)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (f := fun _ ↦ C_G ^ 2 * ε ^ 4)
              (g := fun t ↦ 4 * C_G * ε ^ 3 * prevTent τ ε t)
              (intervalIntegrable_const (c := C_G ^ 2 * ε ^ 4) (a := 0) (b := T))
              ((continuous_const.mul (continuous_prevTent τ ε)).intervalIntegrable 0 T),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul]; ring
      _ ≤ P_max * (2 * |β| * (C_G ^ 2 * ε ^ 4 * T + 4 * C_G * ε ^ 3 * ε)) := by
          gcongr; exact integral_prevTent_le hT hε_pos
      _ = C_rem * ε ^ 4 := by dsimp [C_rem]; ring
  have hdual := terminal_removed_sub_eq_adjoint_pairing (β := β) hT hγ hx₀ hu hv_adm
  have hψ_cont := continuousOn_prevalenceSwitchingSignal (β := β) hT hγ.le hx₀ hu.integrableOn
  have hobj_sub :
      sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v -
        sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u =
      (sirTraj β γ T x₀ v T 2 - sirTraj β γ T x₀ u T 2) / γ +
        lam * ∫ t in 0..T, (c (v t) - c (u t)) := by
    rw [sirPrevalenceObjective_def, sirPrevalenceObjective_def, sirTraj_zero, sirTraj_zero,
      intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hcv_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hcu)]; ring
  have hmain_int :
      (∫ t in 0..T, ((-ψ t) * (v t - u t) +
        inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t))) +
      lam * ∫ t in 0..T, (c (v t) - c (u t)) ≤
      (ε * ∫ t in 0..T, prevTent τ ε t *
        ((lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t))) + C_rem * ε ^ 4 := by
    have h1 : (∫ t in 0..T, ((-ψ t) * (v t - u t) +
        inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t))) =
        (∫ t in 0..T, (-ψ t) * (v t - u t)) +
        ∫ t in 0..T, inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t) :=
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((hv_adm.integrableOn.sub hu.integrableOn).continuousOn_mul hψ_cont.neg isCompact_Icc))
        hrem_ii
    have hcost_le : (∫ t in 0..T, (c (v t) - c (u t))) ≤
        ∫ t in 0..T, ε * prevTent τ ε t * (c u₀ - c (u t)) :=
      intervalIntegral.integral_mono_on hT
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hcv_int.sub hcu))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          (((continuousOn_const (c := c u₀).integrableOn_Icc).sub hcu).continuousOn_mul
            (continuousOn_const.mul (continuous_prevTent τ ε).continuousOn) isCompact_Icc))
        fun t ht ↦ by linarith [hcv_sec t ht]
    have hsum_eq : (∫ t in 0..T, (-ψ t) * (v t - u t)) +
        lam * ∫ t in 0..T, ε * prevTent τ ε t * (c u₀ - c (u t)) =
        ε * ∫ t in 0..T, prevTent τ ε t *
          ((lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add,
        ← intervalIntegral.integral_const_mul]
      · exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [v]; ring
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((hv_adm.integrableOn.sub hu.integrableOn).continuousOn_mul hψ_cont.neg isCompact_Icc)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((((continuousOn_const (c := c u₀).integrableOn_Icc).sub hcu).continuousOn_mul
            (continuousOn_const.mul (continuous_prevTent τ ε).continuousOn) isCompact_Icc).const_mul
            lam)
    rw [h1]; have hlam_cost := mul_le_mul_of_nonneg_left hcost_le hlam.le; linarith
  rw [hobj_sub, hdual]
  have hmul_inv := mul_le_mul_of_nonneg_left hmain_int (inv_nonneg.mpr (sq_nonneg ε))
  have hpow1 : (ε ^ 2)⁻¹ * (ε * ∫ t in 0..T, prevTent τ ε t *
      ((lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t))) =
      ε⁻¹ * ∫ t in 0..T, prevTent τ ε t *
        ((lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t)) := by
    field_simp [hε_pos.ne']; congr 1; ext t; ring
  have hpow2 : (ε ^ 2)⁻¹ * (C_rem * ε ^ 4) = C_rem * ε ^ 2 := by field_simp [hε_pos.ne']
  calc (ε ^ 2)⁻¹ * ((∫ t in 0..T, ((-ψ t) * (v t - u t) +
          inner ℝ (prevalenceAdjoint β γ T x₀ u t) (R_rem t))) +
        lam * ∫ t in 0..T, (c (v t) - c (u t)))
    _ ≤ (ε ^ 2)⁻¹ * ((ε * ∫ t in 0..T, prevTent τ ε t *
          ((lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t))) + C_rem * ε ^ 4) := hmul_inv
    _ = (ε⁻¹ * ∫ t in 0..T, prevTent τ ε t *
          ((lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t))) +
        C_rem * ε ^ 2 := by rw [mul_add, hpow1, hpow2]

/-- Almost-everywhere Pontryagin / KKT optimality characterization
$u(t) = (c')^{-1}_+(\tilde{\psi}(t) / \lambda)$ on $[0, T]$ for any measurable $L^1$ optimal
prevalence control $u$. -/
theorem ae_eq_invMarginalCost_of_isOptimalAdmissiblePrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      u t = invMarginalCost c (prevalenceSwitchingSignal β γ T x₀ u t / lam) := by
  rw [isOptimalAdmissiblePrevalenceControl_def] at hu
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Ico (0 : ℝ) 1)
  let ψ : ℝ → ℝ := prevalenceSwitchingSignal β γ T x₀ u
  have hψ_cont := continuousOn_prevalenceSwitchingSignal (β := β) hT hγ.le hx₀ hu.1.integrableOn
  have h_each : ∀ q : D₀, ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      0 ≤ (lam * c q.1.1 - ψ τ * q.1.1) - (lam * c (u τ) - ψ τ * u τ) := by
    intro q
    let g : ℝ → ℝ := fun t ↦ (lam * c q.1.1 - ψ t * q.1.1) - (lam * c (u t) - ψ t * u t)
    have hg_int : IntegrableOn g (Icc 0 T) :=
      ((continuousOn_const.sub (hψ_cont.mul continuousOn_const)).integrableOn_Icc).sub
        ((hu.2.1.const_mul lam).sub (hu.1.integrableOn.continuousOn_mul hψ_cont isCompact_Icc))
    filter_upwards [ae_tendsto_inv_mul_integral_prevTent hT hg_int] with τ hτ
    obtain ⟨C_rem, _, hvar⟩ := exists_tent_variation_bound (β := β) hT hγ hlam hx₀ hc
      hu.1 hu.2.1 τ q.1.2
    have hc0 : Continuous (fun ε : ℝ ↦ C_rem * ε ^ 2) := continuous_const.mul (continuous_pow 2)
    have h0 : Tendsto (fun ε : ℝ ↦ C_rem * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto (by simpa only [add_zero] using hτ.add h0) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    obtain ⟨hv_adm, hcv_int, _, hbound⟩ := hvar ε ⟨hε.1, hε.2.le⟩
    exact (mul_nonneg (inv_nonneg.mpr (sq_nonneg ε))
      (sub_nonneg.mpr (hu.2.2 _ hv_adm hcv_int))).trans hbound
  have : Countable D₀ := hD₀_cnt.to_subtype
  filter_upwards [ae_all_iff.mpr h_each, ae_restrict_mem measurableSet_Icc] with τ hτ_all hτ_mem
  refine (penalizedCost_uniqueMin hc hlam (ψ τ)).mp ⟨fun v hv ↦ ?_, hu.1.2 τ hτ_mem⟩
  let φ : Ico (0 : ℝ) 1 → ℝ := fun z ↦
    (lam * c z.1 - ψ τ * z.1) - (lam * c (u τ) - ψ τ * u τ)
  have hφ_cont : Continuous φ :=
    ((continuous_const.mul ((hc.continuousOn.mono hc.Ico_subset).comp_continuous
        continuous_subtype_val fun z ↦ z.2)).sub
      (continuous_const.mul continuous_subtype_val)).sub continuous_const
  have hφ_nn : 0 ≤ φ ⟨v, hv⟩ :=
    (isClosed_le continuous_const hφ_cont).closure_subset_iff.mpr
      (fun x hx ↦ hτ_all ⟨x, hx⟩) (hD₀_dense ⟨v, hv⟩)
  dsimp [φ] at hφ_nn; linarith

/-- Pointwise Pontryagin / KKT characterization $u(t) = (c')^{-1}_+(\tilde{\psi}(t) / \lambda)$
everywhere on $[0, T]$ ($T > 0$) for any continuous optimal prevalence control $u$. -/
theorem eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u) :
    ∀ t ∈ Icc 0 T,
      u t = invMarginalCost c (prevalenceSwitchingSignal β γ T x₀ u t / lam) := by
  rw [isOptimalClassicalPrevalenceControl_def] at hu
  let ψ : ℝ → ℝ := prevalenceSwitchingSignal β γ T x₀ u
  have hψ_cont := continuousOn_prevalenceSwitchingSignal (β := β) hT.le hγ.le hx₀
    hu.1.isAdmissibleControl.integrableOn
  have hcu := integrableOn_cost_of_isClassicalAdmissibleControl hc hu.1
  have h_ioo : EqOn u (fun t ↦ invMarginalCost c (ψ t / lam)) (Ioo 0 T) := by
    intro τ hτ
    refine (penalizedCost_uniqueMin hc hlam (ψ τ)).mp
      ⟨fun u₀ hu₀ ↦ ?_, hu.1.2 τ (Ioo_subset_Icc_self hτ)⟩
    let g : ℝ → ℝ := fun t ↦ (lam * c u₀ - ψ t * u₀) - (lam * c (u t) - ψ t * u t)
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      (continuousOn_const.sub (hψ_cont.mul continuousOn_const)).sub
        ((continuousOn_const.mul ((hc.continuousOn.mono hc.Ico_subset).comp hu.1.1
          fun _ ht ↦ hu.1.2 _ ht)).sub (hψ_cont.mul hu.1.1))
    obtain ⟨C_rem, _, hvar⟩ := exists_tent_variation_bound (β := β) hT.le hγ hlam hx₀ hc
      hu.1.isAdmissibleControl hcu τ hu₀
    have hc0 : Continuous (fun ε : ℝ ↦ C_rem * ε ^ 2) := continuous_const.mul (continuous_pow 2)
    have h0 : Tendsto (fun ε : ℝ ↦ C_rem * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hge : 0 ≤ g τ := by
      refine ge_of_tendsto (by simpa only [add_zero] using
        (tendsto_inv_mul_integral_prevTent_of_continuousOn hg_cont hτ).add h0) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      obtain ⟨_, _, hv_class, hbound⟩ := hvar ε ⟨hε.1, hε.2.le⟩
      exact (mul_nonneg (inv_nonneg.mpr (sq_nonneg ε))
        (sub_nonneg.mpr (hu.2 _ (hv_class hu.1.1)))).trans hbound
    dsimp [g] at hge; linarith
  have hrhs_cont : ContinuousOn (fun t ↦ invMarginalCost c (ψ t / lam)) (Icc 0 T) :=
    (continuous_invMarginalCost hc).comp_continuousOn (hψ_cont.div_const lam)
  intro t ht
  exact h_ioo.of_subset_closure hu.1.1 hrhs_cont Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht

/-- Terminal vanishing $u(T) = 0$ of any optimal classical prevalence control on $[0, T]$ ($T > 0$),
forced by $\tilde{\psi}(T) = 0$ and $(c')^{-1}_+(0) = 0$. -/
theorem terminal_eq_zero_of_isOptimalClassicalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u) :
    u T = 0 := by
  rw [eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl hT hγ hlam hx₀ hc hu T
      ⟨hT.le, le_rfl⟩,
    prevalenceSwitchingSignal_terminal, zero_div, invMarginalCost_of_le hc.deriv_zero_nonneg]

/-- Full Karush–Kuhn–Tucker optimality system `(C1)–(C4)` on $[0, T]$ ($T > 0$) for any continuous
optimal prevalence control $u$, with multiplier $q(t) = \lambda c'(u(t)) - \tilde{\psi}(t)$. -/
theorem kkt_of_isOptimalClassicalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u) :
    let x := sirTraj β γ T x₀ u
    let p := prevalenceAdjoint β γ T x₀ u
    let q : ℝ → ℝ := fun t ↦ lam * deriv c (u t) - prevalenceSwitchingSignal β γ T x₀ u t
    IsClassicalSIRSolution β γ T u x₀ x ∧
      p T = prevalenceTerminalCostate γ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt p
        (-(sirStateJacobian β γ (x t) (u t)).adjoint (p t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,
        lam * deriv c (u t) + inner ℝ (p t) (sirControlDeriv β (x t)) - q t = 0) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ q t ∧ 0 ≤ u t ∧ q t * u t = 0) := by
  have hu_class := (isOptimalClassicalPrevalenceControl_def β γ lam T c x₀ u).mp hu |>.1
  refine ⟨isClassicalSIRSolution_sirTraj (β := β) hT.le hγ.le hx₀ hu_class.1,
    prevalenceAdjoint_terminal β γ T x₀ u,
    hasDerivWithinAt_prevalenceAdjoint (β := β) hT.le hγ.le hx₀ hu_class.1,
    fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [inner_prevalenceAdjoint_sirControlDeriv]; ring
  · have hu_eq :=
      eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl hT hγ hlam hx₀ hc hu t ht
    obtain ⟨hq_nn, hu_nn, hqu⟩ :=
      kkt_invMarginalCost hc hlam (prevalenceSwitchingSignal β γ T x₀ u t)
    dsimp only; rw [hu_eq]; exact ⟨hq_nn, hu_nn, hqu⟩

/-! ### Section 2: Global Optimal Prevalence Control Existence -/

private lemma lowerSemicontinuous_cost_of_weak_tendsto {T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    (hT : 0 < T) (hc : IsNonnegMarginalBarrierCost c D)
    {w_seq : ℕ → ℝ → ℝ} {w_lim : ℝ → ℝ}
    (hw_meas : ∀ r, AEStronglyMeasurable (w_seq r) (volume.restrict (Icc 0 T)))
    (hw_Ico : ∀ r, ∀ t ∈ Icc 0 T, w_seq r t ∈ Ico (0 : ℝ) 1)
    (hcw_int : ∀ r, IntegrableOn (fun t ↦ c (w_seq r t)) (Icc 0 T))
    (hw_lim_meas : AEStronglyMeasurable w_lim (volume.restrict (Icc 0 T)))
    (hw_lim_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 T), w_lim t ∈ Icc (0 : ℝ) 1)
    (hweak : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in 0..T, w_seq r t * ψ t) atTop (𝓝 (∫ t in 0..T, w_lim t * ψ t)))
    {B : ℝ} (hB : ∀ r, (∫ t in 0..T, c (w_seq r t)) ≤ B) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), w_lim t ∈ Ico (0 : ℝ) 1) ∧
      IntegrableOn (fun t ↦ c (w_lim t)) (Icc 0 T) ∧
      (∫ t in 0..T, c (w_lim t)) ≤ B := by
  set μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hB_nn : 0 ≤ B :=
    (intervalIntegral.integral_nonneg hT.le fun t ht ↦
      hc.nonneg_of_mem_Ico (hw_Ico 0 t ht)).trans (hB 0)
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Ico (0 : ℝ) 1)
  have : Countable D₀ := hD₀_cnt.to_subtype
  have hD₀_ne : Nonempty D₀ := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have h0 := hD₀_dense ⟨0, left_mem_Ico.mpr zero_lt_one⟩
    have hD₀_eq : D₀ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hempty.false ⟨x, hx⟩
    simp [hD₀_eq] at h0
  obtain ⟨z_sub, hz_sub_surj⟩ := exists_surjective_nat D₀
  let z : ℕ → ℝ := fun n ↦ (z_sub n).1.1
  have hz_mem : ∀ n, z n ∈ Ico (0 : ℝ) 1 := fun n ↦ (z_sub n).1.2
  have hz_surj : ∀ q : D₀, ∃ n, z n = q.1.1 := fun q ↦ by
    obtain ⟨n, hn⟩ := hz_sub_surj q; exact ⟨n, congrArg (fun x : D₀ ↦ x.1.1) hn⟩
  let L : ℕ → ℝ → ℝ := fun n w ↦ max 0 (c (z n) + deriv c (z n) * (w - z n))
  have hL_le : ∀ (n : ℕ) {w : ℝ}, w ∈ Ico (0 : ℝ) 1 → L n w ≤ c w := fun n w hw ↦ by
    refine max_le (hc.nonneg_of_mem_Ico hw) ?_
    rcases eq_or_ne (z n) w with h_eq | h_ne
    · rw [h_eq]; linarith
    · linarith [hc.deriv_mul_sub_lt_sub (hc.Ico_subset (hz_mem n)) (hc.Ico_subset hw) h_ne]
  let r0 : ∀ N : ℕ, 0 ∈ Finset.range (N + 1) := fun N ↦ Finset.mem_range.mpr (Nat.zero_lt_succ N)
  let Φ_val : ℕ → ℝ → ℝ := fun N w ↦ Finset.sup' (Finset.range (N + 1)) ⟨0, r0 N⟩ (fun n ↦ L n w)
  let Φ : ℕ → ℝ → ℝ := fun N t ↦ Φ_val N (w_lim t)
  have hΦ_nn : ∀ N t, 0 ≤ Φ N t := fun N t ↦
    (le_max_left 0 _).trans (Finset.le_sup' (fun n ↦ L n (w_lim t)) (r0 N))
  have hΦ_mono : ∀ t, Monotone (fun N ↦ Φ N t) := fun t M N hMN ↦
    Finset.sup'_mono (fun n ↦ L n (w_lim t)) (Finset.range_mono (Nat.add_le_add_right hMN 1)) _
  have hL_meas : ∀ n, AEStronglyMeasurable (fun t ↦ L n (w_lim t)) μ := fun n ↦
    (continuous_const.max (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const)))).comp_aestronglyMeasurable
      hw_lim_meas
  have hΦ_meas : ∀ N, AEStronglyMeasurable (Φ N) μ := by
    intro N; induction N with
    | zero =>
      have h0 : Φ 0 = fun t ↦ L 0 (w_lim t) := by ext t; simp [Φ, Φ_val]
      rw [h0]; exact hL_meas 0
    | succ N ih =>
      have hs : Φ (N + 1) = fun t ↦ max (Φ N t) (L (N + 1) (w_lim t)) := by
        ext t; simp [Φ, Φ_val, Finset.range_add_one, Finset.sup'_insert, max_comm]
      rw [hs]; exact continuous_max.comp_aestronglyMeasurable (ih.prodMk (hL_meas (N + 1)))
  have hΦ_int : ∀ N, IntegrableOn (Φ N) (Icc 0 T) := fun N ↦ by
    set M_N := Finset.sup' (Finset.range (N + 1)) ⟨0, r0 N⟩ (fun n ↦ c (z n) + |deriv c (z n)| * 2)
    refine (continuousOn_const (c := M_N).integrableOn_Icc).mono' (hΦ_meas N) ?_
    filter_upwards [hw_lim_Icc] with t ht
    rw [Real.norm_of_nonneg (hΦ_nn N t)]
    refine Finset.sup'_le _ _ fun n hn ↦ (max_le ?_ ?_).trans
      (Finset.le_sup' (fun k ↦ c (z k) + |deriv c (z k)| * 2) hn)
    · linarith [hc.nonneg_of_mem_Ico (hz_mem n), show 0 ≤ |deriv c (z n)| * 2 by positivity]
    · have hdiff : |w_lim t - z n| ≤ 2 :=
        abs_le.mpr ⟨by linarith [ht.1, (hz_mem n).2], by linarith [ht.2, (hz_mem n).1]⟩
      have hmul : deriv c (z n) * (w_lim t - z n) ≤ |deriv c (z n)| * 2 :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)))
      linarith
  have hΦ_int_le : ∀ N, (∫ t in Icc 0 T, Φ N t) ≤ B := by
    intro N
    let f : Fin (N + 2) → ℝ → ℝ := fun k t ↦
      if k.1 = 0 then 0 else c (z (k.1 - 1)) + deriv c (z (k.1 - 1)) * (w_lim t - z (k.1 - 1))
    let f_seq : ℕ → Fin (N + 2) → ℝ → ℝ := fun r k t ↦
      if k.1 = 0 then 0 else c (z (k.1 - 1)) + deriv c (z (k.1 - 1)) * (w_seq r t - z (k.1 - 1))
    have hf_meas : ∀ k, AEStronglyMeasurable (f k) μ := fun k ↦ by
      dsimp only [f]; split_ifs
      · exact aestronglyMeasurable_const
      · exact aestronglyMeasurable_const.add
          (aestronglyMeasurable_const.mul (hw_lim_meas.sub aestronglyMeasurable_const))
    have hΦ_eq_sup : ∀ t, Φ N t = Finset.sup' Finset.univ Finset.univ_nonempty (fun k ↦ f k t) := by
      intro t; apply le_antisymm
      · refine Finset.sup'_le _ _ fun n hn ↦ max_le ?_ ?_
        · have h0 : f ⟨0, Nat.zero_lt_succ _⟩ t = 0 := by simp [f]
          rw [← h0]; exact Finset.le_sup' (fun k ↦ f k t) (Finset.mem_univ _)
        · let k : Fin (N + 2) := ⟨n + 1, by have := Finset.mem_range.mp hn; omega⟩
          have hk : f k t = c (z n) + deriv c (z n) * (w_lim t - z n) := by simp [f, k]
          rw [← hk]; exact Finset.le_sup' (fun k ↦ f k t) (Finset.mem_univ k)
      · refine Finset.sup'_le _ _ fun k _ ↦ ?_
        dsimp only [f]; split_ifs with hk
        · exact hΦ_nn N t
        · exact (le_max_right 0 _).trans (Finset.le_sup' (fun n ↦ L n (w_lim t))
            (Finset.mem_range.mpr (by omega)))
    let g : Fin (N + 2) → ℝ → ℝ := fun k ↦ (hf_meas k).mk (f k)
    have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (hf_meas k).measurable_mk
    have hfg_ae : ∀ k, f k =ᵐ[μ] g k := fun k ↦ (hf_meas k).ae_eq_mk
    let E : Fin (N + 2) → Set ℝ := fun k ↦
      {t | (∀ j : Fin (N + 2), j < k → g j t < g k t) ∧ (∀ j : Fin (N + 2), g j t ≤ g k t)}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
      rw [show E k = (⋂ j : Fin (N + 2), ⋂ _ : j < k, {t | g j t < g k t}) ∩
          (⋂ j : Fin (N + 2), {t | g j t ≤ g k t}) by ext t; simp [E]]
      exact (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hg_meas j) (hg_meas k)).inter
        (MeasurableSet.iInter fun j ↦ measurableSet_le (hg_meas j) (hg_meas k))
    have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
      Set.disjoint_left.mpr fun t hti htj ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact not_lt_of_ge (hti.2 j) (htj.1 i hlt)
        · exact hij rfl
        · exact not_lt_of_ge (htj.2 i) (hti.1 j hgt)
    have hE_cover : ∀ t, ∃ k, t ∈ E k := fun t ↦ by
      obtain ⟨k₀, _, hk₀⟩ :=
        Finset.exists_max_image Finset.univ (fun k ↦ g k t) Finset.univ_nonempty
      let S_max : Finset (Fin (N + 2)) :=
        Finset.univ.filter fun k ↦ ∀ j : Fin (N + 2), g j t ≤ g k t
      have hS_ne : S_max.Nonempty :=
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hk₀ j (Finset.mem_univ j)⟩⟩
      let k := S_max.min' hS_ne
      have hk_mem := Finset.mem_filter.mp (S_max.min'_mem hS_ne)
      refine ⟨k, fun j hjk ↦ ?_, hk_mem.2⟩
      by_contra hnot; exact not_le_of_gt hjk (Finset.min'_le S_max j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i ↦ (hk_mem.2 i).trans (le_of_not_gt hnot)⟩))
    have hΦ_piece : Φ N =ᵐ[μ] fun t ↦ ∑ k : Fin (N + 2), (E k).indicator (f k) t := by
      filter_upwards [ae_all_iff.mpr hfg_ae] with t ht_ae
      rw [hΦ_eq_sup t]; obtain ⟨k₀, hk₀⟩ := hE_cover t
      have hsum : (∑ k : Fin (N + 2), (E k).indicator (f k) t) = f k₀ t :=
        Finset.sum_eq_single k₀
          (fun _ _ hne ↦ Set.indicator_of_notMem
            (fun hk ↦ Set.disjoint_left.mp (hE_disj hne) hk hk₀) _)
          (fun hnot ↦ absurd (Finset.mem_univ k₀) hnot) |>.trans (Set.indicator_of_mem hk₀ _)
      rw [hsum]
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
        (Finset.le_sup' (fun k ↦ f k t) (Finset.mem_univ k₀))
      rw [ht_ae k, ht_ae k₀]; exact hk₀.2 k
    have hpiece_int : ∀ k, IntegrableOn ((E k).indicator (f k)) (Icc 0 T) := fun k ↦ by
      refine (hΦ_int N).mono' ((hf_meas k).indicator (hE_meas k)) ?_
      filter_upwards [ae_all_iff.mpr hfg_ae] with t ht_ae
      by_cases htk : t ∈ E k
      · rw [Set.indicator_of_mem htk, Real.norm_eq_abs, abs_of_nonneg]
        · rw [hΦ_eq_sup t]; exact Finset.le_sup' (fun j ↦ f j t) (Finset.mem_univ k)
        · rw [ht_ae k]; have h0 := htk.2 ⟨0, Nat.zero_lt_succ _⟩
          rw [← ht_ae ⟨0, Nat.zero_lt_succ _⟩] at h0; simpa [f] using h0
      · rw [Set.indicator_of_notMem htk, norm_zero]; exact hΦ_nn N t
    have hweak_k : ∀ k, Tendsto
        (fun r ↦ ∫ t in Icc 0 T, (E k).indicator (f_seq r k) t) atTop
        (𝓝 (∫ t in Icc 0 T, (E k).indicator (f k) t)) := by
      intro k; dsimp only [f, f_seq]; split_ifs with hk
      · simp
      · set n := k.1 - 1
        let ind : ℝ → ℝ := (E k).indicator (fun _ ↦ (1 : ℝ))
        have hind_int : IntegrableOn ind (Icc 0 T) :=
          (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).indicator (hE_meas k)
        have h_rw : ∀ w : ℝ → ℝ, AEStronglyMeasurable w μ → (∀ᵐ t ∂μ, w t ∈ Icc (0 : ℝ) 1) →
            (∫ t in Icc 0 T, (E k).indicator
              (fun s ↦ c (z n) + deriv c (z n) * (w s - z n)) t) =
            (c (z n) - deriv c (z n) * z n) * (∫ t in 0..T, ind t) +
              deriv c (z n) * (∫ t in 0..T, w t * ind t) := fun w hwm hwb ↦ by
          have heq : (fun t ↦ (E k).indicator
              (fun s ↦ c (z n) + deriv c (z n) * (w s - z n)) t) =
              fun t ↦ (c (z n) - deriv c (z n) * z n) * ind t +
                deriv c (z n) * (w t * ind t) := by
            ext t; by_cases ht : t ∈ E k <;> simp [ind, ht]; ring
          rw [heq, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hind_int.const_mul _)
          · refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
              ((hind_int.norm.const_mul (|deriv c (z n)| * 1)).mono'
                (aestronglyMeasurable_const.mul (hwm.mul hind_int.aestronglyMeasurable)) ?_)
            filter_upwards [hwb] with t ht
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1, Real.norm_eq_abs,
              ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) (abs_nonneg _)
        simp_rw [fun r ↦ h_rw (w_seq r) (hw_meas r)
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              ⟨(hw_Ico r t ht).1, (hw_Ico r t ht).2.le⟩),
          h_rw w_lim hw_lim_meas hw_lim_Icc]
        exact tendsto_const_nhds.add ((hweak ind hind_int).const_mul (deriv c (z n)))
    have hsum_tend : Tendsto
        (fun r ↦ ∑ k : Fin (N + 2), ∫ t in Icc 0 T, (E k).indicator (f_seq r k) t) atTop
        (𝓝 (∫ t in Icc 0 T, Φ N t)) := by
      rw [integral_congr_ae hΦ_piece, integral_finset_sum_Icc _ fun k _ ↦ hpiece_int k]
      exact tendsto_finset_sum_atTop _ fun k _ ↦ hweak_k k
    refine le_of_tendsto hsum_tend (Eventually.of_forall fun r ↦ ?_)
    have hr_int : ∀ k, IntegrableOn ((E k).indicator (f_seq r k)) (Icc 0 T) := fun k ↦ by
      dsimp only [f_seq]; split_ifs with hk
      · simp
      · set n := k.1 - 1
        refine ((continuousOn_const (c := c (z n)).integrableOn_Icc).add
          (MeasureTheory.Integrable.of_bound
            (((hw_meas r).sub aestronglyMeasurable_const).const_mul (deriv c (z n)))
            (|deriv c (z n)| * 2) ?_)).indicator (hE_meas k)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [(hw_Ico r t ht).1, (hz_mem n).2],
            by linarith [(hw_Ico r t ht).2, (hz_mem n).1]⟩) (abs_nonneg _)
    rw [← integral_finset_sum_Icc _ fun k _ ↦ hr_int k]
    have hpt_le : ∀ t ∈ Icc 0 T,
        (∑ k : Fin (N + 2), (E k).indicator (f_seq r k) t) ≤ c (w_seq r t) := fun t ht ↦ by
      obtain ⟨k₀, hk₀⟩ := hE_cover t
      have hsum : (∑ k : Fin (N + 2), (E k).indicator (f_seq r k) t) = f_seq r k₀ t :=
        Finset.sum_eq_single k₀
          (fun _ _ hne ↦ Set.indicator_of_notMem
            (fun hk ↦ Set.disjoint_left.mp (hE_disj hne) hk hk₀) _)
          (fun hnot ↦ absurd (Finset.mem_univ k₀) hnot) |>.trans (Set.indicator_of_mem hk₀ _)
      rw [hsum]; dsimp only [f_seq]; split_ifs with hk
      · exact hc.nonneg_of_mem_Ico (hw_Ico r t ht)
      · exact (le_max_right 0 _).trans (hL_le (k₀.1 - 1) (hw_Ico r t ht))
    calc (∫ t in Icc 0 T, ∑ k : Fin (N + 2), (E k).indicator (f_seq r k) t)
      _ ≤ ∫ t in Icc 0 T, c (w_seq r t) :=
          setIntegral_mono_on (integrableOn_finset_sum_Icc _ fun k _ ↦ hr_int k) (hcw_int r)
            measurableSet_Icc hpt_le
      _ = ∫ t in 0..T, c (w_seq r t) := by
          rw [intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      _ ≤ B := hB r
  let Φ_sup : ℝ → ℝ≥0∞ := fun t ↦ ⨆ N : ℕ, ENNReal.ofReal (Φ N t)
  have hΦ_sup_lintegral : (∫⁻ t in Icc 0 T, Φ_sup t) ≤ ENNReal.ofReal B := by
    rw [lintegral_iSup' (fun N ↦ (hΦ_meas N).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun t M N hMN ↦ ENNReal.ofReal_le_ofReal (hΦ_mono t hMN))]
    refine iSup_le fun N ↦ ?_
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hΦ_int N)
      (Eventually.of_forall (hΦ_nn N))]
    exact ENNReal.ofReal_le_ofReal (hΦ_int_le N)
  have hΦ_sup_lt_top : ∀ᵐ t ∂μ, Φ_sup t < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup fun N ↦ (hΦ_meas N).aemeasurable.ennreal_ofReal)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΦ_sup_lintegral)
  have h_sup_one_top : (⨆ N : ℕ, ENNReal.ofReal (Φ_val N 1)) = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt a.toReal
    have hM_pos : 0 < (M : ℝ) + 1 := by positivity
    obtain ⟨l, hl_lt, hl_sub⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.mp (Filter.tendsto_atTop.mp hc.tendsto_one ((M : ℝ) + 2))
    have hl_lt_one : l < 1 := hl_lt
    let w₀ : ℝ := max (1 / 2) ((l + 1) / 2)
    have hw₀_mem : w₀ ∈ Ico (0 : ℝ) 1 := ⟨le_trans (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
    have hw₀_gt : (M : ℝ) + 1 < c w₀ := by
      have hge := hl_sub ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hw₀_mem.2⟩
      dsimp only [Set.mem_ofPred_eq] at hge; linarith
    obtain ⟨q, hqU, hqD⟩ := hD₀_dense.inter_open_nonempty {q : Ico (0 : ℝ) 1 | (M : ℝ) + 1 < c q.1}
      (isOpen_lt continuous_const
        ((hc.continuousOn.mono hc.Ico_subset).comp_continuous continuous_subtype_val fun q ↦ q.2))
      ⟨⟨w₀, hw₀_mem⟩, hw₀_gt⟩
    obtain ⟨n, hzn⟩ := hz_surj ⟨q, hqD⟩
    have hLn_ge : c (z n) ≤ L n 1 := by
      refine le_trans ?_ (le_max_right 0 _)
      have hd_nn := hc.deriv_nonneg_of_nonneg (hc.Ico_subset (hz_mem n)) (hz_mem n).1
      have h1z : 0 ≤ 1 - z n := sub_nonneg.mpr (hz_mem n).2.le
      nlinarith
    have hle_sup : ENNReal.ofReal ((M : ℝ) + 1) ≤ ⨆ N : ℕ, ENNReal.ofReal (Φ_val N 1) :=
      (ENNReal.ofReal_le_ofReal
        ((by rw [hzn]; exact hqU : (M : ℝ) + 1 < c (z n)).le.trans hLn_ge)).trans
        ((ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun k ↦ L k 1)
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans
          (le_iSup (fun N : ℕ ↦ ENNReal.ofReal (Φ_val N 1)) n))
    refine lt_of_lt_of_le ?_ hle_sup
    rw [← ENNReal.ofReal_toReal ha.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)
  have hw_lim_Ico : ∀ᵐ t ∂μ, w_lim t ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [hw_lim_Icc, hΦ_sup_lt_top] with t ht hlt
    refine ⟨ht.1, lt_of_le_of_ne ht.2 fun heq1 ↦ hlt.ne ?_⟩
    dsimp only [Φ_sup, Φ]; rw [heq1]; exact h_sup_one_top
  have h_sup_eq_c : ∀ {w : ℝ}, w ∈ Ico (0 : ℝ) 1 →
      (⨆ N : ℕ, ENNReal.ofReal (Φ_val N w)) = ENNReal.ofReal (c w) := by
    intro w hw
    have htop_ne : (⨆ N : ℕ, ENNReal.ofReal (Φ_val N w)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
        (Finset.sup'_le _ _ fun k _ ↦ hL_le k hw))
    refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
      (Finset.sup'_le _ _ fun n _ ↦ hL_le n hw)) ?_
    rw [ENNReal.ofReal_le_iff_le_toReal htop_ne]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
      ((hc.continuousOn.mono hc.Ico_subset) w hw) (ε / 2) (half_pos hε)
    let r_mid : ℝ := (w + 1) / 2
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r_mid)).exists_bound_of_continuousOn
      (hc.continuousOn_deriv.mono ((Icc_subset_Ico_right (by dsimp [r_mid]; linarith [hw.2])).trans
        hc.Ico_subset))
    set K : ℝ := max K₀ 0 + 1
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := min δ₁ (min ((1 - w) / 2) (ε / (2 * K)))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (by linarith [hw.2]) (div_pos hε (by positivity)))
    obtain ⟨q, hqU, hqD⟩ := hD₀_dense.inter_open_nonempty {q : Ico (0 : ℝ) 1 | dist q.1 w < δ}
      (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
      ⟨⟨w, hw⟩, by simp [hδ_pos]⟩
    obtain ⟨n, hzn⟩ := hz_surj ⟨q, hqD⟩
    dsimp only [Set.mem_ofPred_eq] at hqU
    have hdist_n : |z n - w| < δ := by rw [hzn]; simpa only [Real.dist_eq] using hqU
    have hzn_le_rmid : z n ≤ r_mid := by
      have h1 : z n - w ≤ |z n - w| := le_abs_self _
      have h2 : δ ≤ (1 - w) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [r_mid]; linarith
    have hderiv_bnd : |deriv c (z n)| ≤ K := by
      have h0 := hK₀ (z n) ⟨(hz_mem n).1, hzn_le_rmid⟩
      rw [Real.norm_eq_abs] at h0; dsimp only [K]; linarith [le_max_left K₀ 0]
    have hc_close : |c (z n) - c w| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ₁ (hz_mem n)
        (by rw [Real.dist_eq]; exact hdist_n.trans_le (min_le_left _ _))
    have hlin_close : |deriv c (z n) * (w - z n)| ≤ ε / 2 := by
      rw [abs_mul, abs_sub_comm w (z n)]
      have hK_eq : K * (ε / (2 * K)) = ε / 2 := by field_simp [hK_pos.ne']
      exact (mul_le_mul hderiv_bnd (hdist_n.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (abs_nonneg _) hK_pos.le).trans_eq hK_eq
    have hLn_ge : c w - ε ≤ L n w :=
      le_trans (by linarith [(abs_lt.mp hc_close).1, (abs_le.mp hlin_close).1]) (le_max_right 0 _)
    have hnn_L : 0 ≤ L n w := le_max_left 0 _
    have hle_toReal : L n w ≤ (⨆ N : ℕ, ENNReal.ofReal (Φ_val N w)).toReal := by
      simpa only [ENNReal.toReal_ofReal hnn_L] using ENNReal.toReal_mono htop_ne
        ((ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun k ↦ L k w)
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans
          (le_iSup (fun N : ℕ ↦ ENNReal.ofReal (Φ_val N w)) n))
    linarith
  have hΦ_sup_eq : Φ_sup =ᵐ[μ] fun t ↦ ENNReal.ofReal (c (w_lim t)) := by
    filter_upwards [hw_lim_Ico] with t ht; exact h_sup_eq_c ht
  have hcw_int : IntegrableOn (fun t ↦ c (w_lim t)) (Icc 0 T) := by
    refine ⟨aestronglyMeasurable_comp_Ico hc hw_lim_meas hw_lim_Ico, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t ↦ ‖c (w_lim t)‖ₑ) =ᵐ[μ] fun t ↦ ENNReal.ofReal (c (w_lim t)) := by
      filter_upwards [hw_lim_Ico] with t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hc.nonneg_of_mem_Ico ht)]
    rw [lintegral_congr_ae heq, ← lintegral_congr_ae hΦ_sup_eq]
    exact lt_of_le_of_lt hΦ_sup_lintegral ENNReal.ofReal_lt_top
  refine ⟨hw_lim_Ico, hcw_int, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← ENNReal.ofReal_le_ofReal_iff hB_nn,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcw_int
      (hw_lim_Ico.mono fun _ ht ↦ hc.nonneg_of_mem_Ico ht),
    ← lintegral_congr_ae hΦ_sup_eq]
  exact hΦ_sup_lintegral

private lemma sirField_eq_zero_add_smul (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    sirField β γ x u = sirField β γ x 0 + u • sirControlDeriv β x := by
  ext i; fin_cases i <;> simp [sirField_def, sirControlDeriv_def] <;> ring

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (ht : t ∈ Icc 0 T) {f : ℕ → ℝ → E} {g : ℝ → E}
    (hf_cont : ∀ r, ContinuousOn (f r) (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hunif : TendstoUniformlyOn f g atTop (Icc 0 T)) :
    Tendsto (fun r ↦ ∫ s in 0..t, f r s) atTop (𝓝 (∫ s in 0..t, g s)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε / (T + 1)) (div_pos hε (by positivity)))
  refine ⟨N, fun r hr ↦ ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hf_cont r).mono hsub |>.intervalIntegrable_of_Icc ht.1)
    (hg_cont.mono hsub |>.intervalIntegrable_of_Icc ht.1)]
  calc ‖∫ s in 0..t, (f r s - g s)‖
    _ ≤ (ε / (T + 1)) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          have h0 := (hN r hr s ⟨hs.1.le, hs.2.trans ht.2⟩).le
          rwa [dist_comm, dist_eq_norm] at h0
    _ = (ε / (T + 1)) * t := by rw [sub_zero, abs_of_nonneg ht.1]
    _ ≤ (ε / (T + 1)) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

private lemma tendstoUniformlyOn_comp_probSimplex
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : Continuous g)
    {T : ℝ} {y_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} {y_lim : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hunif : TendstoUniformlyOn y_seq y_lim atTop (Icc 0 T))
    (hmem : ∀ r, ∀ s ∈ Icc 0 T, y_seq r s ∈ probSimplex) :
    TendstoUniformlyOn (fun r s ↦ g (y_seq r s)) (fun s ↦ g (y_lim s)) atTop (Icc 0 T) := by
  have hunif_m := Metric.tendstoUniformlyOn_iff.mp hunif
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_probSimplex.uniformContinuousOn_of_continuous hg.continuousOn) ε hε
  have hlim_mem : ∀ s ∈ Icc 0 T, y_lim s ∈ probSimplex := fun s hs ↦
    isCompact_probSimplex.isClosed.mem_of_tendsto (hunif.tendsto_at hs)
      (Eventually.of_forall fun r ↦ hmem r s hs)
  filter_upwards [hunif_m δ hδ_pos] with r hr s hs
  exact hδ (y_lim s) (hlim_mem s hs) (y_seq r s) (hmem r s hs) (hr s hs)

private lemma exists_classical_rep_of_isOptimalAdmissiblePrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u) :
    let u_star : ℝ → ℝ := fun t ↦
      invMarginalCost c (prevalenceSwitchingSignal β γ T x₀ u t / lam)
    (u =ᵐ[volume.restrict (Icc 0 T)] u_star) ∧
      IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u_star ∧
      IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u_star := by
  have hu_ae := ae_eq_invMarginalCost_of_isOptimalAdmissiblePrevalenceControl
    hT.le hγ hlam hx₀ hc hu
  rw [isOptimalAdmissiblePrevalenceControl_def] at hu
  let u_star : ℝ → ℝ := fun t ↦
    invMarginalCost c (prevalenceSwitchingSignal β γ T x₀ u t / lam)
  have hψ_cont := continuousOn_prevalenceSwitchingSignal (β := β) hT.le hγ.le hx₀
    hu.1.integrableOn
  have hu_star_class : IsClassicalAdmissibleControl T u_star :=
    ⟨(continuous_invMarginalCost hc).comp_continuousOn (hψ_cont.div_const lam),
      fun t _ ↦ invMarginalCost_mem_Ico c _⟩
  have htraj_eq : EqOn (sirTraj β γ T x₀ u_star) (sirTraj β γ T x₀ u) (Icc 0 T) := by
    have hsol := isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀ hu.1.integrableOn
    have hcar : IsCaratheodorySIRSolution β γ T u_star x₀ (sirTraj β γ T x₀ u) := by
      refine ⟨hsol.1, hsol.2.1, ?_⟩
      filter_upwards [hsol.2.2, hu_ae] with t hdt htu
      simpa only [htu] using hdt
    exact (eqOn_sirTraj_of_isCaratheodorySIRSolution (u := u_star) hT.le hγ.le hx₀
      hu_star_class.isAdmissibleControl.integrableOn hcar).symm
  have hobj_eq : sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u_star) u_star =
      sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u := by
    have hce : (fun t ↦ c (u_star t)) =ᵐ[volume.restrict (Icc 0 T)] fun t ↦ c (u t) := by
      filter_upwards [hu_ae] with t ht; exact congrArg c ht.symm
    rw [sirPrevalenceObjective_def, sirPrevalenceObjective_def, sirTraj_zero, sirTraj_zero,
      htraj_eq (right_mem_Icc.mpr hT.le),
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, integral_congr_ae hce]
  have hu_star_adm : IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u_star := by
    rw [isOptimalAdmissiblePrevalenceControl_def]
    exact ⟨hu_star_class.isAdmissibleControl,
      integrableOn_cost_of_isClassicalAdmissibleControl hc hu_star_class,
      fun v hv hcv ↦ by rw [hobj_eq]; exact hu.2.2 v hv hcv⟩
  have hu_star_opt : IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u_star := by
    rw [isOptimalClassicalPrevalenceControl_def]
    rw [isOptimalAdmissiblePrevalenceControl_def] at hu_star_adm
    exact ⟨hu_star_class, fun v hv ↦ hu_star_adm.2.2 v hv.isAdmissibleControl
      (integrableOn_cost_of_isClassicalAdmissibleControl hc hv)⟩
  exact ⟨hu_ae, hu_star_opt, hu_star_adm⟩


/-- Global existence of an optimal prevalence control on $[0, T]$ ($T > 0$) minimizing
`sirPrevalenceObjective` simultaneously over all measurable $L^1$ admissible controls and over
all classical continuous admissible controls. -/
theorem exists_isOptimalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hT : 0 < T) (hγ : 0 < γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D) :
    ∃ u : ℝ → ℝ,
      IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u ∧
        IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u := by
  let F : Set (ℝ → ℝ) :=
    {v | IsAdmissibleControl T v ∧ IntegrableOn (fun t ↦ c (v t)) (Icc 0 T)}
  let J : (ℝ → ℝ) → ℝ := fun v ↦ sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v
  have h0_class : IsClassicalAdmissibleControl T (0 : ℝ → ℝ) :=
    isClassicalAdmissibleControl_const T le_rfl zero_lt_one
  have h0_F : (0 : ℝ → ℝ) ∈ F :=
    ⟨h0_class.isAdmissibleControl, integrableOn_cost_of_isClassicalAdmissibleControl hc h0_class⟩
  have hJ_lb : ∀ v ∈ F, -1 / γ ≤ J v := by
    intro v hv
    have hxT := sirTraj_mem_probSimplex (β := β) hT.le hγ.le hx₀ hv.1.integrableOn T
      ⟨hT.le, le_rfl⟩
    have hcost_nn : 0 ≤ lam * ∫ t in 0..T, c (v t) :=
      mul_nonneg hlam.le
        (intervalIntegral.integral_nonneg hT.le fun t ht ↦ hc.nonneg_of_mem_Ico (hv.1.2 t ht))
    dsimp only [J]; rw [sirPrevalenceObjective_def, sirTraj_zero]
    have hdiv : -1 / γ ≤ ((sirTraj β γ T x₀ v T).ofLp 2 - x₀.ofLp 2) / γ :=
      div_le_div_of_nonneg_right (by linarith [hxT.2.2.1, hx₀.2.2.2, hx₀.1, hx₀.2.1]) hγ.le
    linarith
  have hJ_ne : (J '' F).Nonempty := ⟨J 0, 0, h0_F, rfl⟩
  have hJ_bdd : BddBelow (J '' F) := ⟨-1 / γ, by rintro _ ⟨v, hv, rfl⟩; exact hJ_lb v hv⟩
  set J_star : ℝ := sInf (J '' F)
  have hex_seq : ∀ n : ℕ, ∃ v ∈ F, J v < J_star + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : J_star < J_star + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨v, hv, rfl⟩, hJv⟩ := exists_lt_of_csInf_lt hJ_ne hlt
    exact ⟨v, hv, hJv⟩
  let v_seq : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hex_seq n)
  have hv_F : ∀ n, v_seq n ∈ F := fun n ↦ (Classical.choose_spec (hex_seq n)).1
  have hv_J : ∀ n, J (v_seq n) < J_star + 1 / ((n : ℝ) + 1) := fun n ↦
    (Classical.choose_spec (hex_seq n)).2
  let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
  have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc 0 1
  let F₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ sirField β γ x 0
  let F₁ : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ x ↦
    sirControlDeriv β x
  have hF₀_cont : Continuous F₀ :=
    (continuous_sirField β γ).comp (continuous_id.prodMk continuous_const)
  have hF₁_cont : ∀ k : Fin 1, Continuous (F₁ k) := fun _ ↦ continuous_sirControlDeriv β
  let u_vec : ℕ → ℝ → (Fin 1 → ℝ) := fun j t _ ↦ v_seq j t
  let y_traj : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun j ↦ sirTraj β γ T x₀ (v_seq j)
  have hu_vec_meas : ∀ j, AEStronglyMeasurable (u_vec j) (volume.restrict (Icc 0 T)) := fun j ↦
    (continuous_pi fun _ : Fin 1 ↦ continuous_id).comp_aestronglyMeasurable
      (hv_F j).1.integrableOn.aestronglyMeasurable
  have hu_vec_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), u_vec j t ∈ U := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht _ _
    exact ⟨((hv_F j).1.2 t ht).1, ((hv_F j).1.2 t ht).2.le⟩
  have hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 T, ‖y_traj j t‖ ≤ R :=
    ⟨1, fun j t ht ↦ norm_le_one_of_mem_probSimplex
      (sirTraj_mem_probSimplex (β := β) hT.le hγ.le hx₀ (hv_F j).1.integrableOn t ht)⟩
  have hy_eq : ∀ j, ∀ t ∈ Icc 0 T, y_traj j t = y_traj j 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y_traj j s) + ∑ k : Fin 1, u_vec j s k • F₁ k (y_traj j s)) := by
    intro j t ht
    have hsol := (isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀
      (hv_F j).1.integrableOn).eq_add_intervalIntegral hT.le (hv_F j).1.integrableOn t ht
    dsimp only [y_traj]; rw [hsol, sirTraj_zero]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [F₀, F₁, u_vec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact sirField_eq_zero_add_smul β γ (sirTraj β γ T x₀ (v_seq j) s) (v_seq j s)
  obtain ⟨φ₁, y_lim, _, hφ₁_mono, _, _, hy_ac, hy_unif₁, _⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT hU_comp hU_conv hF₀_cont hF₁_cont
      hu_vec_meas hu_vec_mem hy_bdd hy_eq
  obtain ⟨φ₂, u_lim2, hφ₂_mono, hu_lim2_meas, hu_lim2_mem, hweak₂⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT.le hU_comp hU_conv
      (fun r ↦ hu_vec_meas (φ₁ r)) (fun r ↦ hu_vec_mem (φ₁ r))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  let w_lim : ℝ → ℝ := fun t ↦ u_lim2 t 0
  have hw_lim_meas : AEStronglyMeasurable w_lim (volume.restrict (Icc 0 T)) :=
    (continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hu_lim2_meas
  have hw_lim_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 T), w_lim t ∈ Icc (0 : ℝ) 1 :=
    hu_lim2_mem.mono fun t ht ↦ ht 0 (mem_univ 0)
  have hy_unif : TendstoUniformlyOn (fun r ↦ y_traj (φ r)) y_lim atTop (Icc 0 T) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hy_unif₁ ε hε)
      exact Filter.eventually_atTop.mpr
        ⟨N, fun r hr t ht ↦ hN (φ₂ r) (hr.trans (hφ₂_mono.id_le r)) t ht⟩
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hy_ac.continuousOn
  have hweak_w : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in 0..T, v_seq (φ r) t * ψ t) atTop
        (𝓝 (∫ t in 0..T, w_lim t * ψ t)) := fun ψ hψ ↦ hweak₂ 0 ψ hψ
  have hy_lim_sol : ∀ t ∈ Icc 0 T,
      y_lim t = x₀ + ∫ s in 0..t, sirField β γ (y_lim s) (w_lim s) := by
    intro t ht
    have hy_mem_r : ∀ r, ∀ s ∈ Icc 0 T, y_traj (φ r) s ∈ probSimplex := fun r s hs ↦
      sirTraj_mem_probSimplex (β := β) hT.le hγ.le hx₀ (hv_F (φ r)).1.integrableOn s hs
    have hy_cont_r : ∀ r, ContinuousOn (y_traj (φ r)) (Icc 0 T) := fun r ↦
      (isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀
        (hv_F (φ r)).1.integrableOn).continuousOn hT.le
    have hF₀_unif := tendstoUniformlyOn_comp_probSimplex hF₀_cont hy_unif hy_mem_r
    have hF₁_unif := tendstoUniformlyOn_comp_probSimplex (continuous_sirControlDeriv β)
      hy_unif hy_mem_r
    have hF₀_lim : Tendsto (fun r ↦ ∫ s in 0..t, F₀ (y_traj (φ r) s)) atTop
        (𝓝 (∫ s in 0..t, F₀ (y_lim s))) :=
      tendsto_intervalIntegral_of_tendstoUniformlyOn ht
        (fun r ↦ hF₀_cont.comp_continuousOn (hy_cont_r r))
        (hF₀_cont.comp_continuousOn hy_lim_cont) hF₀_unif
    have hF₁_lim : Tendsto
        (fun r ↦ ∫ s in 0..t, v_seq (φ r) s • sirControlDeriv β (y_traj (φ r) s)) atTop
        (𝓝 (∫ s in 0..t, w_lim s • sirControlDeriv β (y_lim s))) := by
      have hw_bdd_r : ∀ r, ∀ᵐ s ∂volume.restrict (Icc 0 T), |v_seq (φ r) s| ≤ 1 := fun r ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [abs_of_nonneg ((hv_F (φ r)).1.2 s hs).1]; exact ((hv_F (φ r)).1.2 s hs).2.le
      have hw_lim_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 T), |w_lim s| ≤ 1 :=
        hw_lim_Icc.mono fun s hs ↦ by rw [abs_of_nonneg hs.1]; exact hs.2
      have hterm2 := Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul hT.le
        (left_mem_Icc.mpr hT.le) ht ht.1
        (fun r ↦ (hv_F (φ r)).1.integrableOn.aestronglyMeasurable) hw_bdd_r
        hw_lim_meas hw_lim_bdd hweak_w
        (((continuous_sirControlDeriv β).comp_continuousOn hy_lim_cont).integrableOn_Icc)
      have hterm1 : Tendsto
          (fun r ↦ ∫ s in 0..t, v_seq (φ r) s •
            (sirControlDeriv β (y_traj (φ r) s) - sirControlDeriv β (y_lim s)))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hF₁_unif (ε / (T + 1)) (div_pos hε (by positivity)))
        refine ⟨N, fun r hr ↦ ?_⟩
        rw [dist_zero_right]
        calc ‖∫ s in 0..t, v_seq (φ r) s •
              (sirControlDeriv β (y_traj (φ r) s) - sirControlDeriv β (y_lim s))‖
          _ ≤ (ε / (T + 1)) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                rw [uIoc_of_le ht.1] at hs
                have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((hv_F (φ r)).1.2 s hsT).1]
                have h1 := (hN r hr s hsT).le; rw [dist_comm, dist_eq_norm] at h1
                exact (mul_le_mul ((hv_F (φ r)).1.2 s hsT).2.le h1 (norm_nonneg _)
                  zero_le_one).trans_eq (one_mul _)
          _ ≤ (ε / (T + 1)) * T := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      have hsum := hterm1.add hterm2; rw [zero_add] at hsum
      refine hsum.congr fun r ↦ ?_
      have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hc1 : ContinuousOn (fun s ↦ sirControlDeriv β (y_traj (φ r) s)) (Icc 0 t) :=
        ((continuous_sirControlDeriv β).comp_continuousOn (hy_cont_r r)).mono hsub_icc
      have hc2 : ContinuousOn (fun s ↦ sirControlDeriv β (y_lim s)) (Icc 0 t) :=
        ((continuous_sirControlDeriv β).comp_continuousOn hy_lim_cont).mono hsub_icc
      have hc12 : ContinuousOn
          (fun s ↦ sirControlDeriv β (y_traj (φ r) s) - sirControlDeriv β (y_lim s)) (Icc 0 t) :=
        hc1.sub hc2
      dsimp only [Function.comp_apply]
      rw [← intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hv_F (φ r)).1.integrableOn.mono_set hsub_icc).smul_continuousOn hc12 isCompact_Icc))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hv_F (φ r)).1.integrableOn.mono_set hsub_icc).smul_continuousOn hc2 isCompact_Icc))]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [← smul_add, sub_add_cancel]
    have h_int_lim : Tendsto
        (fun r ↦ x₀ + ∫ s in 0..t, sirField β γ (y_traj (φ r) s) (v_seq (φ r) s)) atTop
        (𝓝 (x₀ + ∫ s in 0..t, sirField β γ (y_lim s) (w_lim s))) := by
      have hsum := (tendsto_const_nhds (x := x₀)).add (hF₀_lim.add hF₁_lim)
      have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hw_lim_int : IntegrableOn w_lim (Icc 0 T) :=
        (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).mono' hw_lim_meas
          (hw_lim_Icc.mono fun s hs ↦ by rw [Real.norm_of_nonneg hs.1]; exact hs.2)
      have hlim_eq : x₀ + ((∫ s in 0..t, F₀ (y_lim s)) +
          ∫ s in 0..t, w_lim s • sirControlDeriv β (y_lim s)) =
          x₀ + ∫ s in 0..t, sirField β γ (y_lim s) (w_lim s) := by
        rw [← intervalIntegral.integral_add
          (f := fun s ↦ F₀ (y_lim s))
          (g := fun s ↦ w_lim s • sirControlDeriv β (y_lim s))
          (((hF₀_cont.comp_continuousOn hy_lim_cont).mono hsub_icc).intervalIntegrable_of_Icc ht.1)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hw_lim_int.mono_set hsub_icc).smul_continuousOn
              (((continuous_sirControlDeriv β).comp_continuousOn hy_lim_cont).mono hsub_icc)
              isCompact_Icc))]
        congr 1; exact intervalIntegral.integral_congr fun s _ ↦
          (sirField_eq_zero_add_smul β γ (y_lim s) (w_lim s)).symm
      rw [hlim_eq] at hsum
      refine hsum.congr' (Eventually.of_forall fun r ↦ ?_)
      rw [← intervalIntegral.integral_add
        (f := fun s ↦ F₀ (y_traj (φ r) s))
        (g := fun s ↦ v_seq (φ r) s • sirControlDeriv β (y_traj (φ r) s))
        (((hF₀_cont.comp_continuousOn (hy_cont_r r)).mono hsub_icc).intervalIntegrable_of_Icc ht.1)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hv_F (φ r)).1.integrableOn.mono_set hsub_icc).smul_continuousOn
            (((continuous_sirControlDeriv β).comp_continuousOn (hy_cont_r r)).mono hsub_icc)
            isCompact_Icc))]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦
        (sirField_eq_zero_add_smul β γ (y_traj (φ r) s) (v_seq (φ r) s)).symm
    have h_eq_r : ∀ r, y_traj (φ r) t =
        x₀ + ∫ s in 0..t, sirField β γ (y_traj (φ r) s) (v_seq (φ r) s) := fun r ↦ by
      simpa only [sirTraj_zero] using
        (isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀
          (hv_F (φ r)).1.integrableOn).eq_add_intervalIntegral
          hT.le (hv_F (φ r)).1.integrableOn t ht
    exact tendsto_nhds_unique (hy_unif.tendsto_at ht) (h_int_lim.congr fun r ↦ (h_eq_r r).symm)
  set B_cost : ℝ := (J_star + 1 + 1 / γ) / lam
  have hB_seq : ∀ r, (∫ t in 0..T, c (v_seq (φ r) t)) ≤ B_cost := fun r ↦ by
    have hxT := sirTraj_mem_probSimplex (β := β) hT.le hγ.le hx₀
      (hv_F (φ r)).1.integrableOn T ⟨hT.le, le_rfl⟩
    have hJ_r : J (v_seq (φ r)) ≤ J_star + 1 := by
      have h1 : 1 / (((φ r : ℕ) : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ r)]) (by positivity)
      linarith [hv_J (φ r)]
    dsimp only [J] at hJ_r; rw [sirPrevalenceObjective_def, sirTraj_zero] at hJ_r
    have hdiv : -(1 / γ) ≤ ((sirTraj β γ T x₀ (v_seq (φ r)) T).ofLp 2 - x₀.ofLp 2) / γ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [hxT.2.2.1, hx₀.2.2.2, hx₀.1, hx₀.2.1]) hγ.le
    dsimp only [B_cost]; rw [le_div_iff₀ hlam, mul_comm]; linarith
  obtain ⟨hw_lim_Ico, hcw_lim_int, _⟩ := lowerSemicontinuous_cost_of_weak_tendsto hT hc
    (fun r ↦ (hv_F (φ r)).1.integrableOn.aestronglyMeasurable)
    (fun r ↦ (hv_F (φ r)).1.2) (fun r ↦ (hv_F (φ r)).2)
    hw_lim_meas hw_lim_Icc hweak_w hB_seq
  let u_adm : ℝ → ℝ := fun t ↦ if w_lim t ∈ Ico (0 : ℝ) 1 then w_lim t else 0
  have hu_ae_w : u_adm =ᵐ[volume.restrict (Icc 0 T)] w_lim := by
    filter_upwards [hw_lim_Ico] with t ht; simp only [u_adm, ht, ↓reduceIte]
  have hu_adm_Ico : ∀ t ∈ Icc 0 T, u_adm t ∈ Ico (0 : ℝ) 1 := fun t _ ↦ by
    dsimp only [u_adm]; split_ifs with h
    · exact h
    · exact left_mem_Ico.mpr zero_lt_one
  have hu_adm_ctrl : IsAdmissibleControl T u_adm :=
    isAdmissibleControl_of_aestronglyMeasurable (hw_lim_meas.congr hu_ae_w.symm) hu_adm_Ico
  have hcu_adm_int : IntegrableOn (fun t ↦ c (u_adm t)) (Icc 0 T) :=
    hcw_lim_int.congr_fun_ae (hu_ae_w.symm.mono fun _ ht ↦ congrArg c ht)
  have hy_lim_eq_traj : EqOn y_lim (sirTraj β γ T x₀ u_adm) (Icc 0 T) := by
    have hf_lim_int : IntegrableOn (fun s ↦ sirField β γ (y_lim s) (w_lim s)) (Icc 0 T) :=
      (integrableOn_sirField_comp β γ hu_adm_ctrl.integrableOn hy_lim_cont).congr_fun_ae
        (hu_ae_w.mono fun s hs ↦ by simp only [hs])
    have hy_lim0 : y_lim 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hy_lim_sol 0 ⟨le_rfl, hT.le⟩
    have hae_deriv :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := y_lim) hT.le hf_lim_int).mpr fun t ht ↦ by rw [hy_lim0]; exact hy_lim_sol t ht
    have hcar : IsCaratheodorySIRSolution β γ T u_adm x₀ y_lim := by
      refine ⟨hy_lim0, hy_ac, ?_⟩
      filter_upwards [hae_deriv.2, hu_ae_w] with t hdt htw; simpa only [htw] using hdt
    exact eqOn_sirTraj_of_isCaratheodorySIRSolution (u := u_adm) hT.le hγ.le hx₀
      hu_adm_ctrl.integrableOn hcar
  have hJu_le_star : J u_adm ≤ J_star := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (hy_unif.tendsto_at (right_mem_Icc.mpr hT.le)) ((ε / 2) * γ) (mul_pos hε2 hγ)
    let N : ℕ := max N₁ N₂
    obtain ⟨_, _, hlim_tail⟩ := lowerSemicontinuous_cost_of_weak_tendsto
      (B := (J_star + ε - ((y_lim T).ofLp 2 - x₀.ofLp 2) / γ) / lam) hT hc
      (fun k ↦ (hv_F (φ (N + k))).1.integrableOn.aestronglyMeasurable)
      (fun k ↦ (hv_F (φ (N + k))).1.2) (fun k ↦ (hv_F (φ (N + k))).2)
      hw_lim_meas hw_lim_Icc
      (fun ψ hψ ↦ ((hweak_w ψ hψ).comp (tendsto_add_atTop_nat N)).congr fun k ↦ by
        dsimp [Function.comp_apply]; rw [Nat.add_comm])
      (fun k ↦ by
        have hnk1 : 1 / (((φ (N + k) : ℕ) : ℝ) + 1) ≤ ε / 2 := by
          have h1 : (2 / ε : ℝ) < (φ (N + k) : ℕ) := hN₁.trans_le (Nat.cast_le.mpr
            (((le_max_left N₁ N₂).trans (Nat.le_add_right N k)).trans (hφ_mono.id_le (N + k))))
          have h2 : 2 / ε < ((φ (N + k) : ℕ) : ℝ) + 1 := by linarith
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]; rw [div_lt_iff₀ hε] at h2; nlinarith
        have hJ_nk := (hv_J (φ (N + k))).le.trans (add_le_add_right hnk1 J_star)
        dsimp only [J] at hJ_nk; rw [sirPrevalenceObjective_def, sirTraj_zero] at hJ_nk
        have hy_close : ((y_lim T).ofLp 2 - (y_traj (φ (N + k)) T).ofLp 2) / γ ≤ ε / 2 := by
          rw [div_le_iff₀ hγ]
          have hc2 : |(y_lim T).ofLp 2 - (y_traj (φ (N + k)) T).ofLp 2| ≤
              ‖y_lim T - y_traj (φ (N + k)) T‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
              PiLp.norm_apply_le (y_lim T - y_traj (φ (N + k)) T) 2
          have hd2 := (hN₂ (N + k) ((le_max_right N₁ N₂).trans (Nat.le_add_right N k))).le
          rw [dist_comm, dist_eq_norm] at hd2
          exact (le_abs_self _).trans (hc2.trans hd2)
        have hcost_nk : lam * ∫ t in 0..T, c (v_seq (φ (N + k)) t) ≤
            J_star + ε / 2 - ((y_traj (φ (N + k)) T).ofLp 2 - x₀.ofLp 2) / γ := by
          dsimp only [y_traj]; linarith
        rw [le_div_iff₀ hlam, mul_comm]
        have hdiv_eq : ((y_lim T).ofLp 2 - x₀.ofLp 2) / γ -
            ((y_traj (φ (N + k)) T).ofLp 2 - x₀.ofLp 2) / γ =
            ((y_lim T).ofLp 2 - (y_traj (φ (N + k)) T).ofLp 2) / γ := by ring
        dsimp only [y_traj] at hy_close hdiv_eq hcost_nk
        rw [← hdiv_eq] at hy_close; linarith)
    have heq_int : (∫ t in 0..T, c (u_adm t)) = ∫ t in 0..T, c (w_lim t) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae (hu_ae_w.mono fun _ ht ↦ congrArg c ht)
    dsimp only [J]
    rw [sirPrevalenceObjective_def, sirTraj_zero, ← hy_lim_eq_traj (right_mem_Icc.mpr hT.le),
      heq_int]
    rw [le_div_iff₀ hlam, mul_comm] at hlim_tail
    linarith
  have hu_adm_opt : IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u_adm := by
    rw [isOptimalAdmissiblePrevalenceControl_def]
    exact ⟨hu_adm_ctrl, hcu_adm_int,
      fun v hv hcv ↦ hJu_le_star.trans (csInf_le hJ_bdd ⟨v, ⟨hv, hcv⟩, rfl⟩)⟩
  obtain ⟨_, hu_star_opt, hu_star_adm⟩ :=
    exists_classical_rep_of_isOptimalAdmissiblePrevalenceControl hT hγ hlam hx₀ hc hu_adm_opt
  exact ⟨_, hu_star_opt, hu_star_adm⟩

/-! ### Section 3: Terminal Decline of the Optimal Prevalence Control -/

/-- Strict terminal decline of an optimal classical prevalence control on $[0, T]$ ($T > 0$) when
both initial susceptible and infectious fractions are strictly positive ($S(0) > 0$, $I(0) > 0$)
and $c$ satisfies `IsBarrierCost c D`: there exists $\tilde{\tau} \in [0, T)$ such that on
$[\tilde{\tau}, T]$, $u$ is strictly decreasing with $u(T) = 0$, $0 < u(t) < 1$ on
$[\tilde{\tau}, T)$, $\lambda c'(u(t)) - \tilde{\psi}(t) = 0$, and $u$ is differentiable within
$[\tilde{\tau}, T]$ at every $t \in [\tilde{\tau}, T]$ (including $t = T$) with strictly negative
derivative
\[
  u'(t) = \frac{\beta (\gamma \tilde{p}_1(t) - 1) S(t) I(t)}{\lambda c''(u(t))} < 0.
\] -/
theorem exists_strict_terminal_decline_of_isOptimalClassicalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hT : 0 < T)
    (hx₀ : x₀ ∈ probSimplex) (hS₀ : 0 < x₀ 0) (hI₀ : 0 < x₀ 1)
    (hc : IsBarrierCost c D)
    (hu : IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u) :
    let x := sirTraj β γ T x₀ u
    let p := prevalenceAdjoint β γ T x₀ u
    let ψ := prevalenceSwitchingSignal β γ T x₀ u
    ∃ τ ∈ Ico (0 : ℝ) T,
      StrictAntiOn u (Icc τ T) ∧
      u T = 0 ∧
      (∀ t ∈ Ico τ T, u t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Icc τ T, lam * deriv c (u t) - ψ t = 0) ∧
      ∀ t ∈ Icc τ T,
        HasDerivWithinAt u
          ((β * (γ * p t 0 - 1) * x t 0 * x t 1) / (lam * deriv (deriv c) (u t)))
          (Icc τ T) t ∧
        (β * (γ * p t 0 - 1) * x t 0 * x t 1) / (lam * deriv (deriv c) (u t)) < 0 := by
  have hu_class := (isOptimalClassicalPrevalenceControl_def β γ lam T c x₀ u).mp hu |>.1
  let x := sirTraj β γ T x₀ u
  let p := prevalenceAdjoint β γ T x₀ u
  let ψ := prevalenceSwitchingSignal β γ T x₀ u
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    continuousOn_prevalenceAdjoint (β := β) hT.le hγ.le hx₀
      hu_class.isAdmissibleControl.integrableOn
  have hg_cont : ContinuousOn (fun t ↦ γ * p t 0 - 1) (Icc 0 T) :=
    (continuousOn_const.mul ((prevCoord 0).continuous.comp_continuousOn hp_cont)).sub
      continuousOn_const
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hg_cont T (right_mem_Icc.mpr hT.le)) (1 / 2) (by norm_num)
  let τ : ℝ := max 0 (T - δ / 2)
  have hτ_mem : τ ∈ Ico (0 : ℝ) T := ⟨le_max_left 0 _, max_lt hT (by linarith)⟩
  have hsub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ_mem.1
  have hg_neg : ∀ t ∈ Icc τ T, γ * p t 0 - 1 < 0 := by
    intro t ht
    have hdist : dist t T < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      linarith [(le_max_right 0 (T - δ / 2)).trans ht.1]
    have h0 := hδ (hsub ht) hdist
    rw [Real.dist_eq, abs_lt, prevalenceAdjoint_terminal_zero] at h0
    linarith [h0.2]
  have hcar := isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀
    hu_class.isAdmissibleControl.integrableOn
  have hS_pos : ∀ t ∈ Icc 0 T, 0 < x t 0 := fun t ht ↦
    (susceptible_pos_iff hT.le hu_class.isAdmissibleControl.integrableOn hcar ht).mp hS₀
  have hI_pos : ∀ t ∈ Icc 0 T, 0 < x t 1 := fun t ht ↦
    (infectious_pos_iff hT.le hu_class.isAdmissibleControl.integrableOn hcar ht).mp hI₀
  have hψ_deriv_neg : ∀ t ∈ Icc τ T, β * (γ * p t 0 - 1) * x t 0 * x t 1 < 0 := fun t ht ↦
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ (hg_neg t ht))
      (hS_pos t (hsub ht))) (hI_pos t (hsub ht))
  have hψ_deriv : ∀ t ∈ Icc τ T,
      HasDerivWithinAt ψ (β * (γ * p t 0 - 1) * x t 0 * x t 1) (Icc τ T) t := fun t ht ↦
    (hasDerivWithinAt_prevalenceSwitchingSignal (β := β) hT.le hγ hx₀
      hu_class.isAdmissibleControl.integrableOn (hsub ht)).mono hsub
  have hψ_cont : ContinuousOn ψ (Icc τ T) :=
    (continuousOn_prevalenceSwitchingSignal (β := β) hT.le hγ.le hx₀
      hu_class.isAdmissibleControl.integrableOn).mono hsub
  have hψ_anti : StrictAntiOn ψ (Icc τ T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc τ T) hψ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact ((hψ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv ▸
      hψ_deriv_neg t (Ioo_subset_Icc_self ht)
  have hψ_pos_Ico : ∀ t ∈ Ico τ T, 0 < ψ t := fun t ht ↦ by
    simpa only [ψ, prevalenceSwitchingSignal_terminal] using
      hψ_anti (Ico_subset_Icc_self ht) ⟨hτ_mem.2.le, le_rfl⟩ ht.2
  have hψ_nn_Icc : ∀ t ∈ Icc τ T, 0 ≤ ψ t := fun t ht ↦ by
    simpa only [ψ, prevalenceSwitchingSignal_terminal] using
      hψ_anti.antitoneOn ht ⟨hτ_mem.2.le, le_rfl⟩ ht.2
  have hu_eq : ∀ t ∈ Icc τ T, u t = invMarginalCost c (ψ t / lam) := fun t ht ↦
    eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl hT hγ hlam hx₀
      hc.isNonnegMarginalBarrierCost hu t (hsub ht)
  refine ⟨τ, hτ_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ h12
    rw [hu_eq t₁ ht₁, hu_eq t₂ ht₂]
    refine strictMonoOn_invMarginalCost hc.isNonnegMarginalBarrierCost ?_ ?_
      (div_lt_div_of_pos_right (hψ_anti ht₁ ht₂ h12) hlam)
    · rw [hc.deriv_zero]; exact div_nonneg (hψ_nn_Icc t₂ ht₂) hlam.le
    · rw [hc.deriv_zero]; exact div_nonneg (hψ_nn_Icc t₁ ht₁) hlam.le
  · exact terminal_eq_zero_of_isOptimalClassicalPrevalenceControl hT hγ hlam hx₀
      hc.isNonnegMarginalBarrierCost hu
  · intro t ht
    rw [hu_eq t (Ico_subset_Icc_self ht)]
    refine invMarginalCost_mem_Ioo_of_gt hc.isNonnegMarginalBarrierCost ?_
    rw [hc.deriv_zero]; exact div_pos (hψ_pos_Ico t ht) hlam
  · intro t ht
    rw [hu_eq t ht, deriv_invMarginalCost_of_ge hc.isNonnegMarginalBarrierCost
      (by rw [hc.deriv_zero]; exact div_nonneg (hψ_nn_Icc t ht) hlam.le),
      mul_div_cancel₀ _ hlam.ne', sub_self]
  · intro t ht
    have h_inv := hasDerivWithinAt_invMarginalCost_Ici hc.isNonnegMarginalBarrierCost
      (y := ψ t / lam) (by rw [hc.deriv_zero]; exact div_nonneg (hψ_nn_Icc t ht) hlam.le)
    have h_maps : MapsTo (fun s ↦ ψ s / lam) (Icc τ T) (Ici (deriv c 0)) := fun s hs ↦ by
      rw [mem_Ici, hc.deriv_zero]; exact div_nonneg (hψ_nn_Icc s hs) hlam.le
    have h_comp := (HasDerivWithinAt.scomp t h_inv ((hψ_deriv t ht).div_const lam) h_maps).congr
      (fun s hs ↦ hu_eq s hs) (hu_eq t ht)
    have hd_eq : ((β * (γ * p t 0 - 1) * x t 0 * x t 1) / lam) •
        (1 / deriv (deriv c) (invMarginalCost c (ψ t / lam))) =
        (β * (γ * p t 0 - 1) * x t 0 * x t 1) / (lam * deriv (deriv c) (u t)) := by
      rw [← hu_eq t ht, smul_eq_mul]; ring
    exact ⟨h_comp.congr_deriv hd_eq,
      div_neg_of_neg_of_pos (hψ_deriv_neg t ht)
        (mul_pos hlam (hc.deriv2_pos (hc.Ico_subset (hu_class.2 t (hsub ht)))))⟩

/-- General terminal decline of any optimal classical prevalence control on $[0, T]$ ($T > 0$)
for any initial state $x_0 \in \Delta^2$ and any `IsBarrierCost c D`: there exists
$\tilde{\tau} \in [0, T)$ on which $u$ is antitone with $u(T) = 0$ and has nonpositive derivative
within $[\tilde{\tau}, T]$ at every $t \in [\tilde{\tau}, T]$. -/
theorem exists_terminal_decline_of_isOptimalClassicalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hT : 0 < T)
    (hx₀ : x₀ ∈ probSimplex) (hc : IsBarrierCost c D)
    (hu : IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u) :
    ∃ τ ∈ Ico (0 : ℝ) T,
      AntitoneOn u (Icc τ T) ∧
      u T = 0 ∧
      ∃ du : ℝ → ℝ, ∀ t ∈ Icc τ T, HasDerivWithinAt u (du t) (Icc τ T) t ∧ du t ≤ 0 := by
  by_cases hpos : 0 < x₀ 0 ∧ 0 < x₀ 1
  · obtain ⟨τ, hτ, hanti, huT, _, _, hderiv⟩ :=
      exists_strict_terminal_decline_of_isOptimalClassicalPrevalenceControl
        hβ hγ hlam hT hx₀ hpos.1 hpos.2 hc hu
    exact ⟨τ, hτ, hanti.antitoneOn, huT, _, fun t ht ↦ ⟨(hderiv t ht).1, (hderiv t ht).2.le⟩⟩
  · have hu_class := (isOptimalClassicalPrevalenceControl_def β γ lam T c x₀ u).mp hu |>.1
    have hcar := isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀
      hu_class.isAdmissibleControl.integrableOn
    have hSI0 : ∀ t ∈ Icc 0 T, sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 = 0 := by
      intro t ht
      by_cases hS : x₀ 0 = 0
      · rw [susceptible_eq_mul_exp_neg_integral hT.le hu_class.isAdmissibleControl.integrableOn
          hcar t ht, hS, zero_mul, zero_mul]
      · have hI : x₀ 1 = 0 := by
          by_contra hI_ne
          exact hpos ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hS), lt_of_le_of_ne hx₀.2.1 (Ne.symm hI_ne)⟩
        rw [infectious_eq_mul_exp_integral hT.le hu_class.isAdmissibleControl.integrableOn
          hcar t ht, hI, zero_mul, mul_zero]
    have hu0 : ∀ t ∈ Icc 0 T, u t = 0 := by
      intro t ht
      rw [eq_invMarginalCost_of_isOptimalClassicalPrevalenceControl hT hγ hlam hx₀
        hc.isNonnegMarginalBarrierCost hu t ht, prevalenceSwitchingSignal_def]
      have hψ0 : β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
          (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) = 0 := by
        have hSI := hSI0 t ht
        calc β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
              (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0)
          _ = β * (sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1) *
              (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) := by ring
          _ = 0 := by rw [hSI]; ring
      rw [hψ0, zero_div, invMarginalCost_of_le hc.isNonnegMarginalBarrierCost.deriv_zero_nonneg]
    refine ⟨0, left_mem_Ico.mpr hT, fun t₁ ht₁ t₂ ht₂ _ ↦ by rw [hu0 t₁ ht₁, hu0 t₂ ht₂],
      hu0 T (right_mem_Icc.mpr hT.le), fun _ ↦ 0, fun t ht ↦ ?_⟩
    exact ⟨(hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr (fun s hs ↦ hu0 s hs) (hu0 t ht),
      le_rfl⟩

/-- Continuous-representative upgrade for any measurable $L^1$ optimal prevalence control $u$:
$u$ agrees a.e. on $[0, T]$ with a continuous optimal classical prevalence control
$u_{\mathrm{cont}}$ which exhibits terminal decline on $[\tilde{\tau}, T]$ with
$u_{\mathrm{cont}}(T) = 0$. -/
theorem exists_continuous_rep_terminal_decline_of_isOptimalAdmissiblePrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hT : 0 < T)
    (hx₀ : x₀ ∈ probSimplex) (hc : IsBarrierCost c D)
    (hu : IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u) :
    ∃ u_cont : ℝ → ℝ,
      (u =ᵐ[volume.restrict (Icc 0 T)] u_cont) ∧
      IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u_cont ∧
      IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u_cont ∧
      ∃ τ ∈ Ico (0 : ℝ) T,
        AntitoneOn u_cont (Icc τ T) ∧
        u_cont T = 0 ∧
        ∃ du : ℝ → ℝ,
          ∀ t ∈ Icc τ T, HasDerivWithinAt u_cont (du t) (Icc τ T) t ∧ du t ≤ 0 := by
  obtain ⟨hu_ae, hu_cont_opt, hu_cont_adm⟩ :=
    exists_classical_rep_of_isOptimalAdmissiblePrevalenceControl hT hγ hlam hx₀
      hc.isNonnegMarginalBarrierCost hu
  obtain ⟨τ, hτ, hanti, huT, du, hdu⟩ :=
    exists_terminal_decline_of_isOptimalClassicalPrevalenceControl hβ hγ hlam hT hx₀ hc hu_cont_opt
  exact ⟨_, hu_ae, hu_cont_opt, hu_cont_adm, τ, hτ, hanti, huT, du, hdu⟩

/-- Concrete positive-state realization for the canonical logarithmic barrier cost
$c_3(u) = -(u + \ln(1 - u))$ on $(-\infty, 1)$: for $0 < \beta, \gamma, \lambda, T$ and
$x_0 \in \Delta^2$ with $S(0) > 0, I(0) > 0$, there exists a global optimal control $u$
(simultaneously optimal over $L^1$ and continuous admissible controls) with a terminal decline
interval $[\tilde{\tau}, T]$ on which $u(T) = 0$, $0 < u(t) < 1$ on $[\tilde{\tau}, T)$, and
\[
  u'(t) = \frac{\beta (\gamma \tilde{p}_1(t) - 1) S(t) I(t) (1 - u(t))^2}{\lambda} < 0.
\] -/
theorem exists_costC3_optimalPrevalenceControl_strict_terminal_decline
    {β γ lam T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hT : 0 < T)
    (hx₀ : x₀ ∈ probSimplex) (hS₀ : 0 < x₀ 0) (hI₀ : 0 < x₀ 1) :
    ∃ u : ℝ → ℝ,
      IsOptimalClassicalPrevalenceControl β γ lam T costC3 x₀ u ∧
      IsOptimalAdmissiblePrevalenceControl β γ lam T costC3 x₀ u ∧
      ∃ τ ∈ Ico (0 : ℝ) T,
        StrictAntiOn u (Icc τ T) ∧
        u T = 0 ∧
        (∀ t ∈ Ico τ T, u t ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc τ T,
          HasDerivWithinAt u
            ((β * (γ * prevalenceAdjoint β γ T x₀ u t 0 - 1) *
              sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 * (1 - u t) ^ 2) / lam)
            (Icc τ T) t ∧
          (β * (γ * prevalenceAdjoint β γ T x₀ u t 0 - 1) *
            sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 * (1 - u t) ^ 2) / lam < 0 := by
  obtain ⟨u, hu_class, hu_adm⟩ := exists_isOptimalPrevalenceControl hT hγ hlam hx₀
    isBarrierCost_costC3.isNonnegMarginalBarrierCost
  obtain ⟨τ, hτ, hanti, huT, hioo, _, hderiv⟩ :=
    exists_strict_terminal_decline_of_isOptimalClassicalPrevalenceControl
      hβ hγ hlam hT hx₀ hS₀ hI₀ isBarrierCost_costC3 hu_class
  have hu_lt1 : ∀ t ∈ Icc 0 T, u t < 1 := fun t ht ↦
    ((isOptimalClassicalPrevalenceControl_def β γ lam T costC3 x₀ u).mp hu_class |>.1.2 t ht).2
  have hsub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ.1
  refine ⟨u, hu_class, hu_adm, τ, hτ, hanti, huT, hioo, fun t ht ↦ ?_⟩
  have h1u : 1 - u t ≠ 0 := (sub_pos.mpr (hu_lt1 t (hsub ht))).ne'
  have hd_eq :
      (β * (γ * prevalenceAdjoint β γ T x₀ u t 0 - 1) *
        sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1) /
        (lam * deriv (deriv costC3) (u t)) =
      (β * (γ * prevalenceAdjoint β γ T x₀ u t 0 - 1) *
        sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 * (1 - u t) ^ 2) / lam := by
    rw [deriv2_costC3 (hu_lt1 t (hsub ht))]; field_simp [hlam.ne', h1u]
  exact ⟨(hderiv t ht).1.congr_deriv hd_eq, hd_eq ▸ (hderiv t ht).2⟩
end Papers.arxiv_2311_05738
