module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v4),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09470.Feasibility
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Co-Feasibility Phase Transition for Block-Structured Lotka-Volterra Models

Formalization of the sharp co-feasibility phase transition for the `b`-block (Theorem 5) and
`2`-block (Theorem 3) Lotka-Volterra models, together with constant-proportion specializations and
an explicit intended-domain Gaussian product-measure non-vacuity witness at unequal proportions.

## Main declarations
* `Papers.arxiv_2311_09470.tendsto_cofeasibility_bBlocks_zero`,
  `Papers.arxiv_2311_09470.tendsto_cofeasibility_bBlocks_one`,
  `Papers.arxiv_2311_09470.tendsto_cofeasibility_bBlocks_zero_const_proportions`,
  `Papers.arxiv_2311_09470.tendsto_cofeasibility_bBlocks_one_const_proportions`
* `Papers.arxiv_2311_09470.tendsto_cofeasibility_twoBlocks_zero`,
  `Papers.arxiv_2311_09470.tendsto_cofeasibility_twoBlocks_one`,
  `Papers.arxiv_2311_09470.exists_intended_domain_cofeasibility_model`

## Source correspondence
* `arXiv:2311.09470v4` (`Review2_main_maths.tex`): Section 4 (`\label{th:fea_2b}`, L826–849),
  Appendix D (`\label{app:proof_feasibility_2b}`, L1338–1386), and Appendix E.5 (Theorem 5,
  L1479–1549).

## Formalization Notes
None for the main phase-transition theorems in this module (see
`Papers/arxiv_2311_09470/PhaseDiagram.lean` and the `## Formalization Notes` section of
`Papers/arxiv_2311_09470/README.md` for Remark 7 and Section 4.2 threshold notes).

All definitions and theorems in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_09470

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Gaussian Tail Probability Helpers and Probability-Measure Squeeze Lemmas -/

private lemma tendsto_measure_zero_of_measureReal {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)] {E : ∀ m, Set (Ω m)}
    (h : Tendsto (fun m ↦ (P m).real (E m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ P m (E m)) atTop (𝓝 0) := by
  have heq : (fun m ↦ P m (E m)) = fun m ↦ ENNReal.ofReal ((P m).real (E m)) := by
    ext m; exact (ENNReal.ofReal_toReal (measure_ne_top (P m) (E m))).symm
  rw [heq, ← ENNReal.ofReal_zero]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

private lemma tendsto_measure_one_of_compl_le {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)] {E : ∀ m, Set (Ω m)}
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ᶠ m in atTop, (P m).real (E m)ᶜ ≤ u m) :
    Tendsto (fun m ↦ (P m).real (E m)) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m (E m)) atTop (𝓝 1) := by
  have hcompl : Tendsto (fun m ↦ (P m).real (E m)ᶜ) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun m ↦ measureReal_nonneg) hle hu
  have hlb : ∀ m, 1 - (P m).real (E m)ᶜ ≤ (P m).real (E m) := fun m ↦ by
    have huniv : (1 : ℝ≥0∞) ≤ P m (E m) + P m (E m)ᶜ := by
      calc (1 : ℝ≥0∞) = P m Set.univ := (measure_univ (μ := P m)).symm
        _ = P m (E m ∪ (E m)ᶜ) := by rw [Set.union_compl_self]
        _ ≤ P m (E m) + P m (E m)ᶜ := measure_union_le _ _
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) huniv
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    exact sub_le_iff_le_add.mpr htr
  have hreal : Tendsto (fun m ↦ (P m).real (E m)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlb
      ( fun m ↦ measureReal_le_one )
    simpa using tendsto_const_nhds.sub hcompl
  have heq : (fun m ↦ P m (E m)) = fun m ↦ ENNReal.ofReal ((P m).real (E m)) := by
    ext m; exact (ENNReal.ofReal_toReal (measure_ne_top (P m) (E m))).symm
  refine ⟨hreal, ?_⟩
  rw [heq, ← ENNReal.ofReal_one]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

private lemma measureReal_Ici_neg_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    P.real (X ⁻¹' Set.Ici (-t)) = 1 - gaussianQ (t / Real.sqrt (v : ℝ)) := by
  have h1 : P.real (X ⁻¹' Set.Ici (-t)) = (gaussianReal 0 v).real (Set.Ici (-t)) :=
    hX.measureReal_eq measurableSet_Ici
  have hno : NullSingletonClass (gaussianReal (0 : ℝ) v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have h2 : (gaussianReal 0 v).real (Set.Ici (-t)) = (gaussianReal 0 v).real (Set.Ioi (-t)) := by
    have hle1 :
        (gaussianReal 0 v).real (Set.Ici (-t)) ≤ (gaussianReal 0 v).real (Set.Ioi (-t)) := by
      have hsub : Set.Ici (-t) ⊆ Set.Ioi (-t) ∪ {-t} := fun x hx ↦ by
        rcases eq_or_lt_of_le (show -t ≤ x from hx) with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl hlt
      calc (gaussianReal 0 v).real (Set.Ici (-t))
          ≤ (gaussianReal 0 v).real (Set.Ioi (-t) ∪ {-t}) := measureReal_mono hsub
        _ ≤ (gaussianReal 0 v).real (Set.Ioi (-t)) + (gaussianReal 0 v).real {-t} :=
            measureReal_union_le _ _
        _ = (gaussianReal 0 v).real (Set.Ioi (-t)) := by
            simp [measureReal_def, measure_singleton]
    exact le_antisymm hle1 (measureReal_mono Set.Ioi_subset_Ici_self)
  rw [h1, h2, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv (-t), sub_neg_eq_add,
    zero_add, ← neg_neg (t / Real.sqrt (v : ℝ)), ← gaussianQ_eq_cdf_neg, gaussianQ_neg]
  ring

private lemma measureReal_Iic_neg_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | X ω ≤ -t} ≤
      if (v : ℝ) = 0 then 0 else (1 / 2) * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have h1 : P.real {ω | X ω ≤ -t} = (gaussianReal 0 v).real (Set.Iic (-t)) :=
    hX.measureReal_eq measurableSet_Iic
  rw [h1]
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [NNReal.coe_zero, ↓reduceIte, gaussianReal_zero_var]
    have hnot : (0 : ℝ) ∉ Set.Iic (-t) := by simp [ht]
    simp [measureReal_def, Set.indicator_of_notMem hnot]
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    simp only [hv_pos.ne', ↓reduceIte]
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (-t), sub_zero,
      neg_div, ← gaussianQ_eq_cdf_neg]
    have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg ht.le (Real.sqrt_nonneg (v : ℝ)))
    have hsq : -(t / Real.sqrt (v : ℝ)) ^ 2 / 2 = -t ^ 2 / (2 * (v : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hv_pos.le]; ring
    rwa [hsq] at hq

private lemma gaussianQ_lower_exp_bound {u : ℝ} (hu : 2 ≤ u) :
    (2 / (3 * Real.sqrt (2 * Real.pi))) * Real.exp (-u ^ 2 / 2) / u ≤ gaussianQ u := by
  have hu_pos : 0 < u := by linarith
  have hbirn := (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ u).le
  have hsqrt : Real.sqrt (u ^ 2 + 4) ≤ 2 * u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hden : 0 < Real.sqrt (u ^ 2 + 4) + u := by positivity
  have hpdf : gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]
  refine le_trans ?_ hbirn
  rw [hpdf]
  calc (2 / (3 * Real.sqrt (2 * Real.pi))) * Real.exp (-u ^ 2 / 2) / u
      = 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) / (3 * u) := by
        field_simp [(Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne', hu_pos.ne']
    _ ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) /
          (Real.sqrt (u ^ 2 + 4) + u) :=
        div_le_div_of_nonneg_left (by positivity) hden (by linarith)

private lemma log_gt_one_of_ge_three {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

/-! ### 2. Theorem 5: Sharp Co-Feasibility Threshold for the `b`-Blocks Model -/

/-- **Theorem 5, Part 1 (`b`-blocks supercritical extinction)**: if eventually
`‖(s_m ⊙ s_m) *ᵥ β‖_∞ ≥ (1 + ε) (s_{n_m}^*)^2` for some `ε > 0`, then the probability that all
coordinates of `x_m = (I - B_m)⁻¹ 1` are strictly positive tends to `0`. -/
theorem tendsto_cofeasibility_bBlocks_zero {b : ℕ} [NeZero b]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {blockSize : ℕ → Fin b → ℕ}
    (hn : Tendsto (fun m ↦ totalSpecies (blockSize m)) atTop atTop)
    {β : Fin b → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hprop : Tendsto (fun m ↦ communityProportions (blockSize m)) atTop (𝓝 β))
    {s : ℕ → Matrix (Fin b) (Fin b) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (blockSize m)) × Fin (totalSpecies (blockSize m))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m))
    (hsuper : ∃ ε > 0, ∀ᶠ m in atTop,
      (1 + ε) * (critFeasThreshold (totalSpecies (blockSize m))) ^ 2 ≤
        linftyVecNorm (strengthSqBetaVec (s m) β)) :
    Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ P m {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 0) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_ev⟩ := hsuper
  set ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  let β_min : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  have hβ_min_pos : 0 < β_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hβ_pos j
  have hβ_min_le : ∀ j, β_min ≤ β j := fun j ↦ Finset.inf'_le β (Finset.mem_univ j)
  have hprop_lb : ∀ᶠ m in atTop, ∀ j : Fin b,
      (1 - ε / 8) * β j ≤ communityProportions (blockSize m) j := by
    rw [eventually_all]; intro j
    have hj := (continuous_apply j).continuousAt.tendsto.comp hprop
    exact hj.eventually (Ici_mem_nhds (by nlinarith [hβ_pos j]))
  have hpos_bs : ∀ᶠ m in atTop, ∀ i : Fin b, 0 < blockSize m i := by
    filter_upwards [hprop_lb, hn.eventually_ge_atTop 1] with m hm hnm i
    by_contra h0
    have hzero : blockSize m i = 0 := Nat.eq_zero_of_not_pos h0
    have hcp : communityProportions (blockSize m) i = 0 := by simp [hzero]
    linarith [hm i, mul_pos (by linarith : 0 < 1 - ε / 8) (hβ_pos i)]
  have hsBar_tendsto : Tendsto (fun m ↦ maxAbsStrength (s m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hall : ∀ᶠ m in atTop, ∀ p : Fin b × Fin b, |s m p.1 p.2| < δ := by
      rw [eventually_all]; rintro ⟨i, j⟩
      have hcont_ij : Continuous (fun M : Matrix (Fin b) (Fin b) ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hij : Tendsto (fun m ↦ s m i j) atTop (𝓝 0) := (hcont_ij.tendsto 0).comp hs
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hij δ hδ
    filter_upwards [hall] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxAbsStrength_nonneg (s m)),
      maxAbsStrength_def, Finset.sup'_lt_iff]
    exact fun p _ ↦ hm p
  let σSq (m : ℕ) (i : Fin b) : ℝ :=
    ∑ j : Fin b, communityProportions (blockSize m) j * (s m i j) ^ 2
  let c : ℝ := Real.sqrt (1 - ε / 4)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  let c₀ : ℝ := Real.sqrt (1 - 3 * ε / 8)
  have hc₀_lt_c : c₀ < c := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let C_rem : ℝ :=
    (128 / Real.sqrt (β_min / 2) + 200) / ((1 - ε / 8) * β_min)
  have hC_rem_pos : 0 < C_rem := by
    dsimp [C_rem]; have : 0 < 1 - ε / 8 := by linarith
    positivity
  have hσ_small : ∀ᶠ m in atTop, ∀ i : Fin b,
      C_rem * Real.sqrt (σSq m i) ≤ c - c₀ := by
    have hδ : 0 < (c - c₀) / C_rem := div_pos (sub_pos.mpr hc₀_lt_c) hC_rem_pos
    filter_upwards [hsBar_tendsto.eventually (Iio_mem_nhds hδ),
      hn.eventually_ge_atTop 1] with m hm hnm i
    have hsum_le : σSq m i ≤ (maxAbsStrength (s m)) ^ 2 := by
      calc σSq m i ≤ ∑ j : Fin b, communityProportions (blockSize m) j *
              (maxAbsStrength (s m)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (communityProportions_nonneg _ _)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_maxAbsStrength (s m) i j) 2
        _ = (∑ j : Fin b, communityProportions (blockSize m) j) * (maxAbsStrength (s m)) ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = (maxAbsStrength (s m)) ^ 2 := by
            rw [sum_communityProportions_eq_one hnm, one_mul]
    have hsqrt_le : Real.sqrt (σSq m i) ≤ maxAbsStrength (s m) :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (maxAbsStrength_nonneg (s m)))
    calc C_rem * Real.sqrt (σSq m i) ≤ C_rem * maxAbsStrength (s m) :=
          mul_le_mul_of_nonneg_left hsqrt_le hC_rem_pos.le
      _ ≤ C_rem * ((c - c₀) / C_rem) :=
          mul_le_mul_of_nonneg_left (le_of_lt hm) hC_rem_pos.le
      _ = c - c₀ := mul_div_cancel₀ _ hC_rem_pos.ne'
  have hlog_large : ∀ᶠ m in atTop,
      2 ≤ c * Real.sqrt (2 * Real.log (totalSpecies (blockSize m) : ℝ)) := by
    have h1 : Tendsto (fun m ↦ Real.log (totalSpecies (blockSize m) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    have h2 : Tendsto (fun m ↦ c * Real.sqrt (2 * Real.log (totalSpecies (blockSize m) : ℝ)))
        atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp (h1.const_mul_atTop zero_lt_two)).const_mul_atTop' hc_pos)
    exact h2.eventually_ge_atTop 2
  let K_tail : ℝ :=
    (β_min / 2) * (2 / (3 * Real.sqrt (2 * Real.pi))) / (c * Real.sqrt 2)
  have hK_tail_pos : 0 < K_tail := by dsimp [K_tail]; positivity
  let maj (m : ℕ) : ℝ := 3 / (totalSpecies (blockSize m) : ℝ) ^ 2 +
    Real.exp (-(K_tail * (ε / 8)) *
      Real.exp ((ε / 8) * Real.log (totalSpecies (blockSize m) : ℝ)))
  have hmaj_zero : Tendsto maj atTop (𝓝 0) := by
    have hcast : Tendsto (fun m ↦ (totalSpecies (blockSize m) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    have ht1 : Tendsto (fun m ↦ 3 / (totalSpecies (blockSize m) : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcast)
    have hlog : Tendsto (fun m ↦ Real.log (totalSpecies (blockSize m) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hcast
    have hexp1 : Tendsto (fun m ↦ Real.exp ((ε / 8) *
        Real.log (totalSpecies (blockSize m) : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (hlog.const_mul_atTop' (by positivity))
    have hexp2 : Tendsto (fun m ↦ Real.exp (-(K_tail * (ε / 8)) *
        Real.exp ((ε / 8) * Real.log (totalSpecies (blockSize m) : ℝ)))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun m ↦ -(K_tail * (ε / 8)) *
          Real.exp ((ε / 8) * Real.log (totalSpecies (blockSize m) : ℝ))) atTop atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp
          (hexp1.const_mul_atTop' (by positivity : 0 < K_tail * (ε / 8)))).congr
          fun _ ↦ (neg_mul _ _).symm
      exact Real.tendsto_exp_atBot.comp hneg
    simpa [maj] using ht1.add hexp2
  have hev_bound : ∀ᶠ m in atTop,
      (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k} ≤ maj m := by
    filter_upwards [eventually_measureReal_neumann_remainder_bound hn hpos_bs hs hA_indep hA_law,
      hε₀_ev, hprop_lb, hσ_small, hlog_large, hn.eventually_ge_atTop 3]
      with m ⟨G, _, hGc, hG⟩ hsuper_m hprop_m hσ_m hlog_m hn3
    let n := totalSpecies (blockSize m)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_gt1 : 1 < Real.log (n : ℝ) := log_gt_one_of_ge_three hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
    have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ_pos j).le
    obtain ⟨i_m, _, hi_m_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin b ↦ ∑ j : Fin b, (s m i j) ^ 2 * β j)
    have hlinf_eq : linftyVecNorm (strengthSqBetaVec (s m) β) =
        ∑ j : Fin b, (s m i_m j) ^ 2 * β j := by
      rw [linftyVecNorm_strengthSqBetaVec_eq_sup (s m) hβ_nn, hi_m_eq]
    have hsuper_ε : (1 + ε) / (2 * Real.log (n : ℝ)) ≤
        linftyVecNorm (strengthSqBetaVec (s m) β) := by
      have hcrit : (critFeasThreshold n) ^ 2 = 1 / (2 * Real.log (n : ℝ)) := by
        rw [critFeasThreshold_apply, div_pow, one_pow, Real.sq_sqrt (by positivity)]
      calc (1 + ε) / (2 * Real.log (n : ℝ))
          = (1 + ε) * (critFeasThreshold n) ^ 2 := by rw [hcrit]; ring
        _ ≤ (1 + ε₀) * (critFeasThreshold n) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [min_le_left ε₀ (1 / 2)]) (sq_nonneg _)
        _ ≤ linftyVecNorm (strengthSqBetaVec (s m) β) := hsuper_m
    have hσSq_lb : (1 - ε / 8) * linftyVecNorm (strengthSqBetaVec (s m) β) ≤ σSq m i_m := by
      rw [hlinf_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc (1 - ε / 8) * ((s m i_m j) ^ 2 * β j)
          = ((1 - ε / 8) * β j) * (s m i_m j) ^ 2 := by ring
        _ ≤ communityProportions (blockSize m) j * (s m i_m j) ^ 2 :=
            mul_le_mul_of_nonneg_right (hprop_m j) (sq_nonneg _)
    have hσSq_pos : 0 < σSq m i_m := by
      have h1 : 0 < (1 - ε / 8) * ((1 + ε) / (2 * Real.log (n : ℝ))) :=
        mul_pos (by linarith) (div_pos (by linarith) (by positivity))
      exact h1.trans_le ((mul_le_mul_of_nonneg_left hsuper_ε (by linarith)).trans hσSq_lb)
    set σ := Real.sqrt (σSq m i_m)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσSq_pos
    have hsBar_sq : (maxAbsStrength (s m)) ^ 2 ≤ σ ^ 2 / ((1 - ε / 8) * β_min) := by
      have hsBar_le : maxAbsStrength (s m) ≤
          Real.sqrt (linftyVecNorm (strengthSqBetaVec (s m) β) / β_min) := by
        rw [maxAbsStrength_le_iff]; intro i j
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        refine Real.sqrt_le_sqrt ((le_div_iff₀ hβ_min_pos).mpr ?_)
        calc (s m i j) ^ 2 * β_min ≤ (s m i j) ^ 2 * β j :=
              mul_le_mul_of_nonneg_left (hβ_min_le j) (sq_nonneg _)
          _ ≤ ∑ j' : Fin b, (s m i j') ^ 2 * β j' :=
              Finset.single_le_sum (fun j' _ ↦ mul_nonneg (sq_nonneg _) (hβ_nn j'))
                (Finset.mem_univ j)
          _ ≤ linftyVecNorm (strengthSqBetaVec (s m) β) := by
              rw [linftyVecNorm_strengthSqBetaVec_eq_sup (s m) hβ_nn]
              exact Finset.le_sup' (fun i' : Fin b ↦ ∑ j' : Fin b, (s m i' j') ^ 2 * β j')
                (Finset.mem_univ i)
      have hsq1 : (maxAbsStrength (s m)) ^ 2 ≤
          linftyVecNorm (strengthSqBetaVec (s m) β) / β_min := by
        calc (maxAbsStrength (s m)) ^ 2
            ≤ (Real.sqrt (linftyVecNorm (strengthSqBetaVec (s m) β) / β_min)) ^ 2 :=
              pow_le_pow_left₀ (maxAbsStrength_nonneg _) hsBar_le 2
          _ = linftyVecNorm (strengthSqBetaVec (s m) β) / β_min :=
              Real.sq_sqrt (div_nonneg (linftyVecNorm_nonneg _) hβ_min_pos.le)
      rw [Real.sq_sqrt hσSq_pos.le]
      have h1e : 0 < 1 - ε / 8 := by linarith
      calc (maxAbsStrength (s m)) ^ 2
          ≤ linftyVecNorm (strengthSqBetaVec (s m) β) / β_min := hsq1
        _ ≤ (σSq m i_m / (1 - ε / 8)) / β_min :=
            div_le_div_of_nonneg_right ((le_div_iff₀ h1e).mpr (by linarith)) hβ_min_pos.le
        _ = σSq m i_m / ((1 - ε / 8) * β_min) := div_div _ _ _
    let t_m : ℝ := c * σ * Real.sqrt (2 * Real.log (n : ℝ))
    let Z : Fin n → Ω m → ℝ := fun k ω ↦ (blockInteractionMatrix (blockSize m) (s m) (A m ω) *ᵥ 1) k
    have hincl : {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k} ⊆
        Gᶜ ∪ ⋂ k ∈ communityFinset (blockSize m) i_m, Z k ⁻¹' Set.Ici (-t_m) := by
      intro ω hω
      by_cases hωG : ω ∈ G
      · refine Or.inr (Set.mem_iInter₂.mpr fun k hk ↦ ?_)
        by_contra hlt
        have hZk : Z k ω < -t_m := not_le.mp hlt
        obtain ⟨hB_norm, hrem⟩ := hG ω hωG
        have hunit : IsUnit (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω)) :=
          isUnit_one_sub_of_l2_opNorm_lt_one (hB_norm.trans_lt (by norm_num))
        have hneum := feasibilityEquilibriumCandidate_eq_neumann_two hunit k
        have hcp_lb : β_min / 2 ≤
            communityProportions (blockSize m) (communityOf (blockSize m) k) := by
          calc β_min / 2 ≤ (1 - ε / 8) * β_min := by nlinarith
            _ ≤ (1 - ε / 8) * β (communityOf (blockSize m) k) :=
                mul_le_mul_of_nonneg_left (hβ_min_le _) (by linarith)
            _ ≤ communityProportions (blockSize m) (communityOf (blockSize m) k) := hprop_m _
        have hrem_k : |((blockInteractionMatrix (blockSize m) (s m) (A m ω) ^ 2 *
              (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω))⁻¹) *ᵥ 1) k| ≤
            C_rem * σ ^ 2 * Real.sqrt (Real.log (n : ℝ)) := by
          have h1 := hrem k
          have hsq_cp : Real.sqrt (β_min / 2) ≤ Real.sqrt (communityProportions (blockSize m)
              (communityOf (blockSize m) k)) := Real.sqrt_le_sqrt hcp_lb
          have hdiv_le : 128 * (maxAbsStrength (s m)) ^ 2 /
              Real.sqrt (communityProportions (blockSize m) (communityOf (blockSize m) k)) ≤
              (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 *
                Real.sqrt (Real.log (n : ℝ)) := by
            have h128 : 128 * (maxAbsStrength (s m)) ^ 2 /
                Real.sqrt (communityProportions (blockSize m) (communityOf (blockSize m) k)) ≤
                128 * (maxAbsStrength (s m)) ^ 2 / Real.sqrt (β_min / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_cp
            have hlog1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) :=
              Real.one_le_sqrt.mpr hlog_gt1.le
            calc 128 * (maxAbsStrength (s m)) ^ 2 /
                  Real.sqrt (communityProportions (blockSize m) (communityOf (blockSize m) k))
                ≤ (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 * 1 := by
                  linarith [show 128 * (maxAbsStrength (s m)) ^ 2 / Real.sqrt (β_min / 2) =
                    (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 * 1 by ring]
              _ ≤ (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 *
                    Real.sqrt (Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog1 (by positivity)
          calc |((blockInteractionMatrix (blockSize m) (s m) (A m ω) ^ 2 *
                  (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω))⁻¹) *ᵥ 1) k|
              ≤ (128 / Real.sqrt (β_min / 2) + 200) * (maxAbsStrength (s m)) ^ 2 *
                  Real.sqrt (Real.log (n : ℝ)) := by linarith
            _ ≤ (128 / Real.sqrt (β_min / 2) + 200) * (σ ^ 2 / ((1 - ε / 8) * β_min)) *
                  Real.sqrt (Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsBar_sq (by positivity))
                  (by positivity)
            _ = C_rem * σ ^ 2 * Real.sqrt (Real.log (n : ℝ)) := by dsimp [C_rem]; ring
        have hrem_le2 : C_rem * σ ^ 2 * Real.sqrt (Real.log (n : ℝ)) ≤
            (c - c₀) * σ * Real.sqrt (2 * Real.log (n : ℝ)) := by
          have h2 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (2 * Real.log (n : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
          calc C_rem * σ ^ 2 * Real.sqrt (Real.log (n : ℝ))
              = (C_rem * σ) * (σ * Real.sqrt (Real.log (n : ℝ))) := by ring
            _ ≤ (c - c₀) * (σ * Real.sqrt (Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right (hσ_m i_m) (by positivity)
            _ ≤ (c - c₀) * (σ * Real.sqrt (2 * Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hσ_pos.le)
                  (sub_nonneg.mpr hc₀_lt_c.le)
            _ = (c - c₀) * σ * Real.sqrt (2 * Real.log (n : ℝ)) := by ring
        have hc₀_prod : 1 < c₀ * σ * Real.sqrt (2 * Real.log (n : ℝ)) := by
          rw [← Real.sqrt_one]
          have h13 : 0 ≤ 1 - 3 * ε / 8 := by linarith
          have hprod : c₀ * σ * Real.sqrt (2 * Real.log (n : ℝ)) =
              Real.sqrt ((1 - 3 * ε / 8) * σSq m i_m * (2 * Real.log (n : ℝ))) := by
            dsimp [c₀, σ]
            rw [← Real.sqrt_mul h13, ← Real.sqrt_mul (mul_nonneg h13 hσSq_pos.le)]
          rw [hprod]
          refine Real.sqrt_lt_sqrt zero_le_one ?_
          have h1 : (1 - 3 * ε / 8) * (1 - ε / 8) * (1 + ε) ≤
              (1 - 3 * ε / 8) * σSq m i_m * (2 * Real.log (n : ℝ)) := by
            have h18 : 0 ≤ 1 - ε / 8 := by linarith
            have hmul_ε : (1 - ε / 8) * ((1 + ε) / (2 * Real.log (n : ℝ))) ≤ σSq m i_m :=
              (mul_le_mul_of_nonneg_left hsuper_ε h18).trans hσSq_lb
            have hdiv_le : (1 - ε / 8) * (1 + ε) / (2 * Real.log (n : ℝ)) ≤ σSq m i_m := by
              simpa [mul_div_assoc] using hmul_ε
            have hlb2 : (1 - ε / 8) * (1 + ε) ≤ σSq m i_m * (2 * Real.log (n : ℝ)) :=
              (div_le_iff₀ (by positivity : 0 < 2 * Real.log (n : ℝ))).mp hdiv_le
            calc (1 - 3 * ε / 8) * (1 - ε / 8) * (1 + ε)
                = (1 - 3 * ε / 8) * ((1 - ε / 8) * (1 + ε)) := by ring
              _ ≤ (1 - 3 * ε / 8) * (σSq m i_m * (2 * Real.log (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hlb2 h13
              _ = (1 - 3 * ε / 8) * σSq m i_m * (2 * Real.log (n : ℝ)) := by ring
          nlinarith [sq_nonneg ε, mul_pos hε_pos (sq_pos_of_pos hε_pos)]
        have hpos_x := hω k
        rw [hneum] at hpos_x
        have habs := (abs_le.mp (hrem_k.trans hrem_le2)).2
        dsimp [Z, t_m] at hZk
        linarith
      · exact Or.inl hωG
    have hind_Z := iIndepFun_blockInteractionMatrix_mulVec_one (blockSize m) (s m)
      (hA_indep m) (hA_law m)
    have hprod_meas : P m (⋂ k ∈ communityFinset (blockSize m) i_m, Z k ⁻¹' Set.Ici (-t_m)) =
        ∏ k ∈ communityFinset (blockSize m) i_m, P m (Z k ⁻¹' Set.Ici (-t_m)) :=
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_Z (communityFinset (blockSize m) i_m)
        (sets := fun _ ↦ Set.Ici (-t_m)) (fun _ _ ↦ measurableSet_Ici)
    have hprod_real : (P m).real (⋂ k ∈ communityFinset (blockSize m) i_m,
          Z k ⁻¹' Set.Ici (-t_m)) =
        ∏ k ∈ communityFinset (blockSize m) i_m, (P m).real (Z k ⁻¹' Set.Ici (-t_m)) := by
      simp only [measureReal_def, hprod_meas]
      rw [ENNReal.toReal_prod]
    let u_m := c * Real.sqrt (2 * Real.log (n : ℝ))
    have hfactor : ∀ k ∈ communityFinset (blockSize m) i_m,
        (P m).real (Z k ⁻¹' Set.Ici (-t_m)) = 1 - gaussianQ u_m := fun k hk ↦ by
      have hck : communityOf (blockSize m) k = i_m := mem_communityFinset_iff.mp hk
      have hlaw_k := hasLaw_blockInteractionMatrix_mulVec_one (blockSize m) (s m)
        (hA_indep m) (hA_law m) k
      rw [hck] at hlaw_k
      have hv_ne : (σSq m i_m).toNNReal ≠ 0 := by simp [hσSq_pos]
      rw [measureReal_Ici_neg_of_hasLaw_gaussianReal hv_ne hlaw_k t_m]
      have hcoe : ((σSq m i_m).toNNReal : ℝ) = σSq m i_m := Real.coe_toNNReal _ hσSq_pos.le
      rw [hcoe]
      have hdiv : t_m / σ = u_m := by dsimp [t_m, u_m]; field_simp [hσ_pos.ne']
      rw [hdiv]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_const, card_communityFinset] at hprod_real
    have hpow_le : (1 - gaussianQ u_m) ^ blockSize m i_m ≤
        Real.exp (-(blockSize m i_m : ℝ) * gaussianQ u_m) := by
      have h1 : 0 ≤ 1 - gaussianQ u_m := sub_nonneg.mpr (gaussianQ_lt_one u_m).le
      have h2 : 1 - gaussianQ u_m ≤ Real.exp (-gaussianQ u_m) := by
        linarith [Real.add_one_le_exp (-gaussianQ u_m)]
      calc (1 - gaussianQ u_m) ^ blockSize m i_m
          ≤ (Real.exp (-gaussianQ u_m)) ^ blockSize m i_m := pow_le_pow_left₀ h1 h2 _
        _ = Real.exp (-(blockSize m i_m : ℝ) * gaussianQ u_m) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hbs_lb : (β_min / 2) * (n : ℝ) ≤ (blockSize m i_m : ℝ) := by
      have hcp_i : β_min / 2 ≤ (blockSize m i_m : ℝ) / (n : ℝ) := by
        calc β_min / 2 ≤ (1 - ε / 8) * β_min := by nlinarith
          _ ≤ (1 - ε / 8) * β i_m := mul_le_mul_of_nonneg_left (hβ_min_le i_m) (by linarith)
          _ ≤ (blockSize m i_m : ℝ) / (n : ℝ) :=
              (hprop_m i_m).trans_eq (communityProportions_apply _ _)
      exact (le_div_iff₀ hn_pos).mp hcp_i
    have hexponent_lb : (K_tail * (ε / 8)) * Real.exp ((ε / 8) * Real.log (n : ℝ)) ≤
        (blockSize m i_m : ℝ) * gaussianQ u_m := by
      have hq_lb : (2 / (3 * Real.sqrt (2 * Real.pi))) * Real.exp (-u_m ^ 2 / 2) / u_m ≤
          gaussianQ u_m := gaussianQ_lower_exp_bound hlog_m
      have hu_sq : -u_m ^ 2 / 2 = -(1 - ε / 4) * Real.log (n : ℝ) := by
        dsimp [u_m, c]
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring
      have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      have hprod_exp : (n : ℝ) * Real.exp (-u_m ^ 2 / 2) =
          Real.exp ((ε / 8) * Real.log (n : ℝ)) * Real.exp ((ε / 8) * Real.log (n : ℝ)) := by
        nth_rw 1 [hn_exp]; rw [hu_sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hsqrt_log_le : Real.sqrt (Real.log (n : ℝ)) ≤
          (8 / ε) * Real.exp ((ε / 8) * Real.log (n : ℝ)) := by
        have h1 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
          nlinarith [Real.sq_sqrt hlog_pos.le, Real.one_le_sqrt.mpr hlog_gt1.le]
        have h2 : Real.log (n : ℝ) ≤ (8 / ε) * Real.exp ((ε / 8) * Real.log (n : ℝ)) := by
          have hexp_ge := Real.add_one_le_exp ((ε / 8) * Real.log (n : ℝ))
          have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 8 / ε)
          have hlhs : (8 / ε) * ((ε / 8) * Real.log (n : ℝ) + 1) =
              Real.log (n : ℝ) + 8 / ε := by field_simp [hε_pos.ne']
          linarith [(by positivity : 0 < 8 / ε)]
        exact h1.trans h2
      have hu_eq : u_m = (c * Real.sqrt 2) * Real.sqrt (Real.log (n : ℝ)) := by
        dsimp [u_m]; rw [Real.sqrt_mul zero_le_two]; ring
      have hu_pos : 0 < u_m := by linarith
      calc (K_tail * (ε / 8)) * Real.exp ((ε / 8) * Real.log (n : ℝ))
          = (β_min / 2) * (2 / (3 * Real.sqrt (2 * Real.pi))) *
              (Real.exp ((ε / 8) * Real.log (n : ℝ)) *
                ((ε / 8) / (c * Real.sqrt 2))) := by dsimp [K_tail]; ring
        _ ≤ (β_min / 2) * (2 / (3 * Real.sqrt (2 * Real.pi))) *
              (Real.exp ((ε / 8) * Real.log (n : ℝ)) *
                (Real.exp ((ε / 8) * Real.log (n : ℝ)) / u_m)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)
            rw [hu_eq, le_div_iff₀ (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hsqrt_log_le
              (by positivity : 0 ≤ ((ε / 8) / (c * Real.sqrt 2)) * (c * Real.sqrt 2))
            calc ((ε / 8) / (c * Real.sqrt 2)) * ((c * Real.sqrt 2) * Real.sqrt (Real.log (n : ℝ)))
                = (((ε / 8) / (c * Real.sqrt 2)) * (c * Real.sqrt 2)) *
                    Real.sqrt (Real.log (n : ℝ)) := by ring
              _ ≤ (((ε / 8) / (c * Real.sqrt 2)) * (c * Real.sqrt 2)) *
                    ((8 / ε) * Real.exp ((ε / 8) * Real.log (n : ℝ))) := hmul
              _ = Real.exp ((ε / 8) * Real.log (n : ℝ)) := by
                  field_simp [hc_pos.ne', hε_pos.ne']
        _ = ((β_min / 2) * (n : ℝ)) *
              ((2 / (3 * Real.sqrt (2 * Real.pi))) * Real.exp (-u_m ^ 2 / 2) / u_m) := by
            have heq_exp : Real.exp ((ε / 8) * Real.log (n : ℝ)) *
                (Real.exp ((ε / 8) * Real.log (n : ℝ)) / u_m) =
                (n : ℝ) * Real.exp (-u_m ^ 2 / 2) / u_m := by
              rw [← mul_div_assoc, hprod_exp]
            rw [heq_exp]; ring
        _ ≤ (blockSize m i_m : ℝ) * gaussianQ u_m :=
            mul_le_mul hbs_lb hq_lb (by positivity) (by positivity)
    have hGc_real : (P m).real Gᶜ ≤ 3 / (n : ℝ) ^ 2 := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGc
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hunion_real : (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k} ≤
        (P m).real Gᶜ + (P m).real (⋂ k ∈ communityFinset (blockSize m) i_m,
          Z k ⁻¹' Set.Ici (-t_m)) := by
      have hm := (measure_mono hincl (μ := P m)).trans (measure_union_le _ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top (P m) Gᶜ,
          measure_ne_top (P m) (⋂ k ∈ communityFinset (blockSize m) i_m, Z k ⁻¹' Set.Ici (-t_m))⟩)
        hm
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    calc (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
            (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}
        ≤ (P m).real Gᶜ + (1 - gaussianQ u_m) ^ blockSize m i_m := by
          linarith [hunion_real, hprod_real]
      _ ≤ 3 / (n : ℝ) ^ 2 + Real.exp (-(K_tail * (ε / 8)) *
            Real.exp ((ε / 8) * Real.log (n : ℝ))) :=
          add_le_add hGc_real (hpow_le.trans (Real.exp_le_exp.mpr (by linarith)))
  have hreal : Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
      (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_bound hmaj_zero
  exact ⟨hreal, tendsto_measure_zero_of_measureReal hreal⟩

/-- **Theorem 5, Part 2 (`b`-blocks subcritical co-feasibility)**: if eventually
`‖(s_m ⊙ s_m) *ᵥ β‖_∞ ≤ (1 - ε) (s_{n_m}^*)^2` for some `ε > 0`, then both the probability that
`x_m = (I - B_m)⁻¹ 1` has strictly positive coordinates and the probability that `x_m` is a
feasible Lotka-Volterra equilibrium tend to `1`. -/
theorem tendsto_cofeasibility_bBlocks_one {b : ℕ} [NeZero b]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {blockSize : ℕ → Fin b → ℕ}
    (hn : Tendsto (fun m ↦ totalSpecies (blockSize m)) atTop atTop)
    {β : Fin b → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hprop : Tendsto (fun m ↦ communityProportions (blockSize m)) atTop (𝓝 β))
    {s : ℕ → Matrix (Fin b) (Fin b) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (blockSize m)) × Fin (totalSpecies (blockSize m))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m))
    (hsub : ∃ ε > 0, ∀ᶠ m in atTop,
      linftyVecNorm (strengthSqBetaVec (s m) β) ≤
        (1 - ε) * (critFeasThreshold (totalSpecies (blockSize m))) ^ 2) :
    Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ (P m).real {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (blockSize m) (s m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)))}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (blockSize m) (s m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)))}) atTop (𝓝 1) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_ev⟩ := hsub
  set ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  let β_min : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  have hβ_min_pos : 0 < β_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hβ_pos j
  have hβ_min_le : ∀ j, β_min ≤ β j := fun j ↦ Finset.inf'_le β (Finset.mem_univ j)
  have hprop_bounds : ∀ᶠ m in atTop, ∀ j : Fin b,
      β j / 2 ≤ communityProportions (blockSize m) j ∧
        communityProportions (blockSize m) j ≤ (1 + ε / 4) * β j := by
    rw [eventually_all]; intro j
    have hj := (continuous_apply j).continuousAt.tendsto.comp hprop
    exact (hj.eventually (Ici_mem_nhds (by linarith [hβ_pos j]))).and
      (hj.eventually (Iic_mem_nhds (by nlinarith [hβ_pos j])))
  have hpos_bs : ∀ᶠ m in atTop, ∀ i : Fin b, 0 < blockSize m i := by
    filter_upwards [hprop_bounds] with m hm i
    by_contra h0
    have hcp : communityProportions (blockSize m) i = 0 := by
      simp [Nat.eq_zero_of_not_pos h0]
    linarith [(hm i).1, hβ_pos i]
  let C_sub : ℝ := (128 / Real.sqrt (β_min / 2) + 200) / (2 * β_min)
  have hC_sub_pos : 0 < C_sub := by dsimp [C_sub]; positivity
  have hlog_rem : ∀ᶠ m in atTop,
      C_sub / Real.sqrt (Real.log (totalSpecies (blockSize m) : ℝ)) ≤ ε / 8 := by
    have h1 : Tendsto (fun m ↦ Real.sqrt (Real.log (totalSpecies (blockSize m) : ℝ)))
        atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
    have h2 : Tendsto (fun m ↦ C_sub / Real.sqrt (Real.log (totalSpecies (blockSize m) : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1
    exact h2.eventually (Iic_mem_nhds (by positivity))
  let maj (m : ℕ) : ℝ := 3 / (totalSpecies (blockSize m) : ℝ) ^ 2 +
    (1 / 2) * Real.exp (-(ε / 8) * Real.log (totalSpecies (blockSize m) : ℝ))
  have hmaj_zero : Tendsto maj atTop (𝓝 0) := by
    have hcast : Tendsto (fun m ↦ (totalSpecies (blockSize m) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    have ht1 : Tendsto (fun m ↦ 3 / (totalSpecies (blockSize m) : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcast)
    have hlog : Tendsto (fun m ↦ Real.log (totalSpecies (blockSize m) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hcast
    have ht2 : Tendsto (fun m ↦ (1 / 2) *
        Real.exp (-(ε / 8) * Real.log (totalSpecies (blockSize m) : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun m ↦ -(ε / 8) * Real.log (totalSpecies (blockSize m) : ℝ))
          atTop atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp
          (hlog.const_mul_atTop' (by positivity : 0 < ε / 8))).congr
          fun _ ↦ (neg_mul _ _).symm
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hneg).const_mul (1 / 2 : ℝ)
    simpa [maj] using ht1.add ht2
  have hev_compl : ∀ᶠ m in atTop,
      (P m).real {ω | IsFeasibleLVEquilibrium 1
          (blockInteractionMatrix (blockSize m) (s m) (A m ω))
          (feasibilityEquilibriumCandidate
            (blockInteractionMatrix (blockSize m) (s m) (A m ω)))}ᶜ ≤ maj m ∧
        (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}ᶜ ≤ maj m := by
    filter_upwards [eventually_measureReal_neumann_remainder_bound hn hpos_bs hs hA_indep hA_law,
      hε₀_ev, hprop_bounds, hlog_rem, hn.eventually_ge_atTop 3]
      with m ⟨G, _, hGc, hG⟩ hsub_m hprop_m hrem_small hn3
    let n := totalSpecies (blockSize m)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_gt1 : 1 < Real.log (n : ℝ) := log_gt_one_of_ge_three hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
    have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ_pos j).le
    have hsub_ε : linftyVecNorm (strengthSqBetaVec (s m) β) ≤
        (1 - ε) / (2 * Real.log (n : ℝ)) := by
      have hcrit : (critFeasThreshold n) ^ 2 = 1 / (2 * Real.log (n : ℝ)) := by
        rw [critFeasThreshold_apply, div_pow, one_pow, Real.sq_sqrt (by positivity)]
      calc linftyVecNorm (strengthSqBetaVec (s m) β)
          ≤ (1 - ε₀) * (critFeasThreshold n) ^ 2 := hsub_m
        _ ≤ (1 - ε) * (critFeasThreshold n) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [min_le_left ε₀ (1 / 2)]) (sq_nonneg _)
        _ = (1 - ε) / (2 * Real.log (n : ℝ)) := by rw [hcrit]; ring
    have hsBar_sq : (maxAbsStrength (s m)) ^ 2 ≤ 1 / (2 * β_min * Real.log (n : ℝ)) := by
      have hsBar_le : maxAbsStrength (s m) ≤
          Real.sqrt (linftyVecNorm (strengthSqBetaVec (s m) β) / β_min) := by
        rw [maxAbsStrength_le_iff]; intro i j
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        refine Real.sqrt_le_sqrt ((le_div_iff₀ hβ_min_pos).mpr ?_)
        calc (s m i j) ^ 2 * β_min ≤ (s m i j) ^ 2 * β j :=
              mul_le_mul_of_nonneg_left (hβ_min_le j) (sq_nonneg _)
          _ ≤ ∑ j' : Fin b, (s m i j') ^ 2 * β j' :=
              Finset.single_le_sum (fun j' _ ↦ mul_nonneg (sq_nonneg _) (hβ_nn j'))
                (Finset.mem_univ j)
          _ ≤ linftyVecNorm (strengthSqBetaVec (s m) β) := by
              rw [linftyVecNorm_strengthSqBetaVec_eq_sup (s m) hβ_nn]
              exact Finset.le_sup' (fun i' : Fin b ↦ ∑ j' : Fin b, (s m i' j') ^ 2 * β j')
                (Finset.mem_univ i)
      calc (maxAbsStrength (s m)) ^ 2
          ≤ (Real.sqrt (linftyVecNorm (strengthSqBetaVec (s m) β) / β_min)) ^ 2 :=
            pow_le_pow_left₀ (maxAbsStrength_nonneg _) hsBar_le 2
        _ = linftyVecNorm (strengthSqBetaVec (s m) β) / β_min :=
            Real.sq_sqrt (div_nonneg (linftyVecNorm_nonneg _) hβ_min_pos.le)
        _ ≤ ((1 - ε) / (2 * Real.log (n : ℝ))) / β_min :=
            div_le_div_of_nonneg_right hsub_ε hβ_min_pos.le
        _ ≤ (1 / (2 * Real.log (n : ℝ))) / β_min :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) hβ_min_pos.le
        _ = 1 / (2 * β_min * Real.log (n : ℝ)) := by field_simp [hβ_min_pos.ne', hlog_pos.ne']
    let t : ℝ := 1 - ε / 4
    have ht_pos : 0 < t := by dsimp [t]; linarith
    let Z : Fin n → Ω m → ℝ := fun k ω ↦ (blockInteractionMatrix (blockSize m) (s m) (A m ω) *ᵥ 1) k
    let Bad : Set (Ω m) := Gᶜ ∪ ⋃ k : Fin n, {ω | Z k ω ≤ -t}
    have hincl_feas : {ω | IsFeasibleLVEquilibrium 1
          (blockInteractionMatrix (blockSize m) (s m) (A m ω))
          (feasibilityEquilibriumCandidate
            (blockInteractionMatrix (blockSize m) (s m) (A m ω)))}ᶜ ⊆ Bad := by
      intro ω hω
      by_cases hωG : ω ∈ G
      · by_contra hnot_bad
        have hall_Z : ∀ k : Fin n, -t < Z k ω := fun k ↦
          lt_of_not_ge fun hle ↦ hnot_bad (Or.inr (Set.mem_iUnion.mpr ⟨k, hle⟩))
        obtain ⟨hB_norm, hrem⟩ := hG ω hωG
        have hunit : IsUnit (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω)) :=
          isUnit_one_sub_of_l2_opNorm_lt_one (hB_norm.trans_lt (by norm_num))
        apply hω
        change IsFeasibleLVEquilibrium 1 (blockInteractionMatrix (blockSize m) (s m) (A m ω))
          (feasibilityEquilibriumCandidate
            (blockInteractionMatrix (blockSize m) (s m) (A m ω)))
        rw [← pos_feasibilityEquilibriumCandidate_iff_isFeasibleLVEquilibrium hunit]
        intro k
        rw [feasibilityEquilibriumCandidate_eq_neumann_two hunit k]
        have hcp_lb : β_min / 2 ≤
            communityProportions (blockSize m) (communityOf (blockSize m) k) :=
          (div_le_div_of_nonneg_right (hβ_min_le _) zero_le_two).trans (hprop_m _).1
        have hrem_k : |((blockInteractionMatrix (blockSize m) (s m) (A m ω) ^ 2 *
              (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω))⁻¹) *ᵥ 1) k| ≤ ε / 8 := by
          have h1 := hrem k
          have hdiv_le : 128 * (maxAbsStrength (s m)) ^ 2 /
              Real.sqrt (communityProportions (blockSize m) (communityOf (blockSize m) k)) ≤
              (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 *
                Real.sqrt (Real.log (n : ℝ)) := by
            have h128 : 128 * (maxAbsStrength (s m)) ^ 2 /
                Real.sqrt (communityProportions (blockSize m) (communityOf (blockSize m) k)) ≤
                128 * (maxAbsStrength (s m)) ^ 2 / Real.sqrt (β_min / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hcp_lb)
            have hlog1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr hlog_gt1.le
            calc 128 * (maxAbsStrength (s m)) ^ 2 /
                  Real.sqrt (communityProportions (blockSize m) (communityOf (blockSize m) k))
                ≤ (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 * 1 := by
                  linarith [show 128 * (maxAbsStrength (s m)) ^ 2 / Real.sqrt (β_min / 2) =
                    (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 * 1 by ring]
              _ ≤ (128 / Real.sqrt (β_min / 2)) * (maxAbsStrength (s m)) ^ 2 *
                    Real.sqrt (Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog1 (by positivity)
          have h2 : (128 / Real.sqrt (β_min / 2) + 200) * (maxAbsStrength (s m)) ^ 2 *
              Real.sqrt (Real.log (n : ℝ)) ≤ C_sub / Real.sqrt (Real.log (n : ℝ)) := by
            have hrt_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
            calc (128 / Real.sqrt (β_min / 2) + 200) * (maxAbsStrength (s m)) ^ 2 *
                  Real.sqrt (Real.log (n : ℝ))
                ≤ (128 / Real.sqrt (β_min / 2) + 200) * (1 / (2 * β_min * Real.log (n : ℝ))) *
                    Real.sqrt (Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsBar_sq (by positivity))
                    (by positivity)
              _ = C_sub * (Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
                  dsimp [C_sub]; ring
              _ = C_sub * (Real.sqrt (Real.log (n : ℝ)) /
                    (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)))) := by
                  nth_rw 2 [← Real.mul_self_sqrt hlog_pos.le]
              _ = C_sub / Real.sqrt (Real.log (n : ℝ)) := by field_simp [hrt_ne]
          exact (by linarith : |((blockInteractionMatrix (blockSize m) (s m) (A m ω) ^ 2 *
            (1 - blockInteractionMatrix (blockSize m) (s m) (A m ω))⁻¹) *ᵥ 1) k| ≤
            (128 / Real.sqrt (β_min / 2) + 200) * (maxAbsStrength (s m)) ^ 2 *
              Real.sqrt (Real.log (n : ℝ))).trans (h2.trans hrem_small)
        have hrem_lb := (abs_le.mp hrem_k).1
        have hZk := hall_Z k
        dsimp [Z, t] at hZk
        linarith
      · exact Or.inl hωG
    have hincl_pos : {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}ᶜ ⊆ Bad := by
      intro ω hω
      apply hincl_feas
      intro hfeas
      exact hω (isFeasibleLVEquilibrium_iff.mp hfeas).1
    have hZk_bound : ∀ k : Fin n, (P m).real {ω | Z k ω ≤ -t} ≤
        (1 / 2) * Real.exp (-(1 + ε / 8) * Real.log (n : ℝ)) := fun k ↦ by
      let i := communityOf (blockSize m) k
      let v_k : ℝ := ∑ j : Fin b, communityProportions (blockSize m) j * (s m i j) ^ 2
      have hv_nn : 0 ≤ v_k := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (communityProportions_nonneg _ _) (sq_nonneg _)
      have hv_ub : 2 * v_k ≤ (1 - 3 * ε / 4) / Real.log (n : ℝ) := by
        have hv1 : v_k ≤ (1 + ε / 4) * linftyVecNorm (strengthSqBetaVec (s m) β) := by
          calc v_k ≤ ∑ j : Fin b, ((1 + ε / 4) * β j) * (s m i j) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hprop_m j).2 (sq_nonneg _)
            _ = (1 + ε / 4) * ∑ j : Fin b, (s m i j) ^ 2 * β j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ (1 + ε / 4) * linftyVecNorm (strengthSqBetaVec (s m) β) := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                rw [linftyVecNorm_strengthSqBetaVec_eq_sup (s m) hβ_nn]
                exact Finset.le_sup' (fun i' : Fin b ↦ ∑ j' : Fin b, (s m i' j') ^ 2 * β j')
                  (Finset.mem_univ i)
        have hprod_ε : (1 + ε / 4) * (1 - ε) ≤ 1 - 3 * ε / 4 := by nlinarith [sq_nonneg ε]
        calc 2 * v_k ≤ 2 * ((1 + ε / 4) * ((1 - ε) / (2 * Real.log (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (hv1.trans (mul_le_mul_of_nonneg_left hsub_ε (by linarith))) zero_le_two
          _ = ((1 + ε / 4) * (1 - ε)) / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
          _ ≤ (1 - 3 * ε / 4) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right hprod_ε hlog_pos.le
      have hlaw_k := hasLaw_blockInteractionMatrix_mulVec_one (blockSize m) (s m)
        (hA_indep m) (hA_law m) k
      have htail := measureReal_Iic_neg_le_of_hasLaw_gaussianReal hlaw_k ht_pos
      rw [Real.coe_toNNReal _ hv_nn] at htail
      split_ifs at htail with hv0
      · exact htail.trans (by positivity)
      · have hv_pos : 0 < v_k := lt_of_le_of_ne hv_nn (Ne.symm hv0)
        refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        have hgap : (1 + ε / 8) * (1 - 3 * ε / 4) ≤ t ^ 2 := by
          dsimp [t]; nlinarith [sq_nonneg ε]
        have hquot : (1 + ε / 8) * Real.log (n : ℝ) ≤ t ^ 2 / (2 * v_k) := by
          rw [le_div_iff₀ (mul_pos zero_lt_two hv_pos)]
          have hv_mul : 2 * v_k * Real.log (n : ℝ) ≤ 1 - 3 * ε / 4 :=
            (le_div_iff₀ hlog_pos).mp hv_ub
          calc (1 + ε / 8) * Real.log (n : ℝ) * (2 * v_k)
              = (1 + ε / 8) * (2 * v_k * Real.log (n : ℝ)) := by ring
            _ ≤ (1 + ε / 8) * (1 - 3 * ε / 4) :=
                mul_le_mul_of_nonneg_left hv_mul (by linarith)
            _ ≤ t ^ 2 := hgap
        rw [neg_div]
        linarith
    have hBad_le : (P m).real Bad ≤ maj m := by
      have hm_bad : P m Bad ≤ P m Gᶜ + ∑ k : Fin n, P m {ω | Z k ω ≤ -t} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
      have hfin : P m Gᶜ + ∑ k : Fin n, P m {ω | Z k ω ≤ -t} ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _⟩
      have htr := ENNReal.toReal_mono hfin hm_bad
      rw [ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
      have hGc_real : (P m).real Gᶜ ≤ 3 / (n : ℝ) ^ 2 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGc
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      have hsum_le : (∑ k : Fin n, (P m).real {ω | Z k ω ≤ -t}) ≤
          (1 / 2) * Real.exp (-(ε / 8) * Real.log (n : ℝ)) := by
        calc (∑ k : Fin n, (P m).real {ω | Z k ω ≤ -t})
            ≤ ∑ _ : Fin n, (1 / 2) * Real.exp (-(1 + ε / 8) * Real.log (n : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ hZk_bound k
          _ = (n : ℝ) * ((1 / 2) * Real.exp (-(1 + ε / 8) * Real.log (n : ℝ))) := by simp
          _ = (1 / 2) * Real.exp (-(ε / 8) * Real.log (n : ℝ)) := by
              nth_rw 1 [← Real.exp_log hn_pos]
              rw [← mul_left_comm (1 / 2), ← Real.exp_add]; congr 2; ring
      exact htr.trans (add_le_add hGc_real hsum_le)
    exact ⟨(ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hincl_feas)).trans hBad_le,
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hincl_pos)).trans hBad_le⟩
  obtain ⟨hpos_real, hpos_meas⟩ :=
    tendsto_measure_one_of_compl_le hmaj_zero (hev_compl.mono fun _ h ↦ h.2)
  obtain ⟨hfeas_real, hfeas_meas⟩ :=
    tendsto_measure_one_of_compl_le hmaj_zero (hev_compl.mono fun _ h ↦ h.1)
  exact ⟨hpos_real, hpos_meas, hfeas_real, hfeas_meas⟩

/-! ### 3. Theorem 3 (`2`-Blocks Co-Feasibility) and Intended-Domain Non-Vacuity Witness -/

/-- **Theorem 3, Part 1 (`2`-blocks supercritical extinction)**:
two-community specialization of `tendsto_cofeasibility_bBlocks_zero`. -/
theorem tendsto_cofeasibility_twoBlocks_zero
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    (n₁ n₂ : ℕ → ℕ) (hn : Tendsto (fun m ↦ n₁ m + n₂ m) atTop atTop)
    {β : Fin 2 → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hprop : Tendsto (fun m ↦ communityProportions (twoBlockSizes (n₁ m) (n₂ m))) atTop (𝓝 β))
    {s : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
      (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m))
    (hsuper : ∃ ε > 0, ∀ᶠ m in atTop,
      (1 + ε) * (critFeasThreshold (n₁ m + n₂ m)) ^ 2 ≤
        linftyVecNorm (strengthSqBetaVec (s m) β)) :
    Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω)) k}) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ P m {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω)) k}) atTop (𝓝 0) :=
  tendsto_cofeasibility_bBlocks_zero (by simpa [totalSpecies_twoBlockSizes] using hn)
    hβ_pos hprop hs hA_indep hA_law (by simpa [totalSpecies_twoBlockSizes] using hsuper)

/-- **Theorem 3, Part 2 (`2`-blocks subcritical co-feasibility)**:
two-community specialization of `tendsto_cofeasibility_bBlocks_one`. -/
theorem tendsto_cofeasibility_twoBlocks_one
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    (n₁ n₂ : ℕ → ℕ) (hn : Tendsto (fun m ↦ n₁ m + n₂ m) atTop atTop)
    {β : Fin 2 → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hprop : Tendsto (fun m ↦ communityProportions (twoBlockSizes (n₁ m) (n₂ m))) atTop (𝓝 β))
    {s : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
      (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m))
    (hsub : ∃ ε > 0, ∀ᶠ m in atTop,
      linftyVecNorm (strengthSqBetaVec (s m) β) ≤
        (1 - ε) * (critFeasThreshold (n₁ m + n₂ m)) ^ 2) :
    Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω)) k}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω)) k}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ (P m).real {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω)))}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s m) (A m ω)))}) atTop (𝓝 1) :=
  tendsto_cofeasibility_bBlocks_one (by simpa [totalSpecies_twoBlockSizes] using hn)
    hβ_pos hprop hs hA_indep hA_law (by simpa [totalSpecies_twoBlockSizes] using hsub)

/-- Constant-proportion specialization (`communityProportions (blockSize m) = β` for all `m`) of
`tendsto_cofeasibility_bBlocks_zero`. -/
theorem tendsto_cofeasibility_bBlocks_zero_const_proportions {b : ℕ} [NeZero b]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {blockSize : ℕ → Fin b → ℕ}
    (hn : Tendsto (fun m ↦ totalSpecies (blockSize m)) atTop atTop)
    {β : Fin b → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hprop : ∀ m, communityProportions (blockSize m) = β)
    {s : ℕ → Matrix (Fin b) (Fin b) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (blockSize m)) × Fin (totalSpecies (blockSize m))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m))
    (hsuper : ∃ ε > 0, ∀ᶠ m in atTop,
      (1 + ε) * (critFeasThreshold (totalSpecies (blockSize m))) ^ 2 ≤
        linftyVecNorm (strengthSqBetaVec (s m) β)) :
    Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ P m {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 0) :=
  tendsto_cofeasibility_bBlocks_zero hn hβ_pos (tendsto_const_nhds.congr fun m ↦ (hprop m).symm)
    hs hA_indep hA_law hsuper

/-- Constant-proportion specialization (`communityProportions (blockSize m) = β` for all `m`) of
`tendsto_cofeasibility_bBlocks_one`. -/
theorem tendsto_cofeasibility_bBlocks_one_const_proportions {b : ℕ} [NeZero b]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {blockSize : ℕ → Fin b → ℕ}
    (hn : Tendsto (fun m ↦ totalSpecies (blockSize m)) atTop atTop)
    {β : Fin b → ℝ} (hβ_pos : ∀ i, 0 < β i)
    (hprop : ∀ m, communityProportions (blockSize m) = β)
    {s : ℕ → Matrix (Fin b) (Fin b) ℝ} (hs : Tendsto s atTop (𝓝 0))
    {A : ∀ m, Ω m → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ}
    (hA_indep : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) (P m))
    (hA_law : ∀ m (p : Fin (totalSpecies (blockSize m)) × Fin (totalSpecies (blockSize m))),
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) (P m))
    (hsub : ∃ ε > 0, ∀ᶠ m in atTop,
      linftyVecNorm (strengthSqBetaVec (s m) β) ≤
        (1 - ε) * (critFeasThreshold (totalSpecies (blockSize m))) ^ 2) :
    Tendsto (fun m ↦ (P m).real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (blockSize m) (s m) (A m ω)) k}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ (P m).real {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (blockSize m) (s m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)))}) atTop (𝓝 1) ∧
      Tendsto (fun m ↦ P m {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (blockSize m) (s m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (blockSize m) (s m) (A m ω)))}) atTop (𝓝 1) :=
  tendsto_cofeasibility_bBlocks_one hn hβ_pos (tendsto_const_nhds.congr fun m ↦ (hprop m).symm)
    hs hA_indep hA_law hsub

/-- Concrete intended-domain non-vacuity witness for Theorem 3 on `Measure.infinitePi` of standard
Gaussian variables at unequal proportions `β = ![1 / 3, 2 / 3]`, simultaneously instantiating both
the supercritical (`P → 0`) and subcritical (`P → 1`) critical-scaling regimes. -/
theorem exists_intended_domain_cofeasibility_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n₁ n₂ : ℕ → ℕ) (s_super s_sub : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
        (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ),
      StrictMono (fun m ↦ n₁ m + n₂ m) ∧
      (∀ m, communityProportions (twoBlockSizes (n₁ m) (n₂ m)) = ![1 / 3, 2 / 3]) ∧
      Tendsto s_super atTop (𝓝 0) ∧ Tendsto s_sub atTop (𝓝 0) ∧
      (∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
        Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) P) ∧
      (∀ m (p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
        Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))),
        HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) P) ∧
      Tendsto (fun m ↦ P.real {ω | ∀ k, 0 < feasibilityEquilibriumCandidate
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s_super m) (A m ω)) k})
        atTop (𝓝 0) ∧
      Tendsto (fun m ↦ P.real {ω | IsFeasibleLVEquilibrium 1
        (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s_sub m) (A m ω))
        (feasibilityEquilibriumCandidate
          (blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) (s_sub m) (A m ω)))})
        atTop (𝓝 1) := by
  let Ω := (ℕ × ℕ × ℕ) → ℝ
  let P : Measure Ω := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let n₁ m := m + 1
  let n₂ m := 2 * (m + 1)
  let s_super (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun _ _ ↦ 2 * critFeasThreshold (n₁ m + n₂ m)
  let s_sub (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun _ _ ↦ (1 / 2) * critFeasThreshold (n₁ m + n₂ m)
  let A (m : ℕ) (ω : Ω) : Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
      (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ :=
    Matrix.of fun k ℓ ↦ ω (m, k.val, ℓ.val)
  have hmono : StrictMono (fun m ↦ n₁ m + n₂ m) := fun _ _ hab ↦ by dsimp [n₁, n₂]; omega
  have hprop m : communityProportions (twoBlockSizes (n₁ m) (n₂ m)) = ![1 / 3, 2 / 3] := by
    ext i; have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    fin_cases i <;> simp [communityProportions_apply, n₁, n₂] <;> field_simp [hm] <;> ring
  have hcrit_zero : Tendsto (fun m ↦ critFeasThreshold (n₁ m + n₂ m)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun m ↦ Real.sqrt (2 * Real.log ((n₁ m + n₂ m : ℕ) : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)).const_mul_atTop zero_lt_two)
    simp_rw [critFeasThreshold_apply]
    exact tendsto_const_nhds.div_atTop hlog
  have hs_tendsto (c₀ : ℝ) :
      Tendsto (fun m ↦ Matrix.of fun _ _ : Fin 2 ↦ c₀ * critFeasThreshold (n₁ m + n₂ m))
        atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun _ ↦ tendsto_pi_nhds.mpr fun _ ↦ ?_
    simpa using hcrit_zero.const_mul c₀
  have hnorm_const (c₀ : ℝ) (m : ℕ) :
      linftyVecNorm (strengthSqBetaVec
        (Matrix.of fun _ _ : Fin 2 ↦ c₀ * critFeasThreshold (n₁ m + n₂ m)) ![1 / 3, 2 / 3]) =
        c₀ ^ 2 * (critFeasThreshold (n₁ m + n₂ m)) ^ 2 := by
    rw [linftyVecNorm_strengthSqBetaVec_eq_sup _
      (fun j : Fin 2 ↦ by fin_cases j <;> norm_num)]
    have hrow (i : Fin 2) :
        (∑ j : Fin 2, (Matrix.of fun _ _ : Fin 2 ↦ c₀ * critFeasThreshold (n₁ m + n₂ m)) i j ^ 2 *
          (![1 / 3, 2 / 3] : Fin 2 → ℝ) j) =
          c₀ ^ 2 * (critFeasThreshold (n₁ m + n₂ m)) ^ 2 := by
      rw [Fin.sum_univ_two]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [hrow, Finset.sup'_const]
  have hind m : iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) P :=
    ProbabilityTheory.iIndepFun.precomp (g := fun p ↦ (m, p.1.val, p.2.val))
      (fun _ _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2))
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id)
  have hlaw m (p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) :
      HasLaw (fun ω ↦ A m ω p.1 p.2) (gaussianReal 0 1) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ × ℕ ↦ gaussianReal 0 1)
      (m, p.1.val, p.2.val)).hasLaw
  have hβ_pos : ∀ i : Fin 2, 0 < (![1 / 3, 2 / 3] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hzero := (tendsto_cofeasibility_twoBlocks_zero (P := fun _ ↦ P) n₁ n₂ hmono.tendsto_atTop
    hβ_pos (tendsto_const_nhds.congr fun m ↦ (hprop m).symm) (hs_tendsto 2) hind hlaw
    ⟨1, zero_lt_one, Eventually.of_forall fun m ↦ by
      change (1 + 1) * (critFeasThreshold (n₁ m + n₂ m)) ^ 2 ≤
        linftyVecNorm (strengthSqBetaVec
          (Matrix.of fun _ _ : Fin 2 ↦ 2 * critFeasThreshold (n₁ m + n₂ m)) ![1 / 3, 2 / 3])
      rw [hnorm_const 2 m]; nlinarith [sq_nonneg (critFeasThreshold (n₁ m + n₂ m))]⟩).1
  have hone := (tendsto_cofeasibility_twoBlocks_one (P := fun _ ↦ P) n₁ n₂ hmono.tendsto_atTop
    hβ_pos (tendsto_const_nhds.congr fun m ↦ (hprop m).symm) (hs_tendsto (1 / 2)) hind hlaw
    ⟨1 / 2, by norm_num, Eventually.of_forall fun m ↦ by
      change linftyVecNorm (strengthSqBetaVec
          (Matrix.of fun _ _ : Fin 2 ↦ (1 / 2) * critFeasThreshold (n₁ m + n₂ m))
          ![1 / 3, 2 / 3]) ≤
        (1 - 1 / 2) * (critFeasThreshold (n₁ m + n₂ m)) ^ 2
      rw [hnorm_const (1 / 2) m]
      nlinarith [sq_nonneg (critFeasThreshold (n₁ m + n₂ m))]⟩).2.2.1
  exact ⟨Ω, inferInstance, P, inferInstance, n₁, n₂, s_super, s_sub, A, hmono, hprop,
    hs_tendsto 2, hs_tendsto (1 / 2), hind, hlaw, hzero, hone⟩

end

end Papers.arxiv_2311_09470

end
