module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.RatesUpperLemma4

import Mathlib.Probability.ProductMeasure

/-!
# Cone Identification, Envelope Measurability, and Leave-One-Out Coordinate Bounds

Supporting identification and finite-sample MSE coordinate bounds for Theorem 3
(`eq:mse_decomp`) in Khan, Saveski, and Ugander (2023), "Off-policy evaluation beyond overlap:
partial identification through smoothness" (`arXiv:2305.11812v1`), comprising:

- `Papers.«arxiv-2305.11812».ae_dist_le_of_cone_diam` and `eqOn_overlap_of_cone`:
  overlap-cone deduction of almost-everywhere distance bounds and conditional-mean uniqueness.
- `Papers.«arxiv-2305.11812».psi2Inf_lipschitzFamily_eq_of_cone`: population McShane lower bound
  identification under uniform overlap-cone regularity.
- `Papers.«arxiv-2305.11812».lpPointwiseLower_aestronglyMeasurable`: joint measurability of the
  finite-sample Lipschitz LP envelope across sample draws.
- `Papers.«arxiv-2305.11812».mse_decomp_coord_sq_le`: leave-one-out coordinate MSE upper bound
  relating each sample residual to `supOverlapErr`, nearest-overlap distance, and the empty-overlap
  tail event.

## Source correspondence

- `contents/rates.tex`: Section 5.1 (`\label{eq:mse_decomp}`).
- `contents/proofs.tex`: Appendix A.3 (`\label{eq:oracle_split}`, `\label{eq:cs_sum}`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Cone-regularity diameter deduction and population identification -/

section ConePsi2Inf

/-- Under uniform overlap-cone regularity and an almost-everywhere pairwise covariate diameter `D`,
every point of `overlapSet π_b` lies within distance `D` of `(P₀.map Prod.fst)`-almost every
covariate. -/
theorem ae_dist_le_of_cone_diam {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀]
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} {α b r₀ D : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀)
    (hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀) :
    ∀ y ∈ overlapSet π_b, ∀ᵐ x ∂(P₀.map Prod.fst), dist y x ≤ D := by
  let P_X := P₀.map Prod.fst
  have hS_open : IsOpen {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      D < dist p.1 p.2} :=
    isOpen_lt continuous_const (continuous_fst.dist continuous_snd)
  have hS_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      D < dist p.1 p.2} := hS_open.measurableSet
  have hmeas_fn : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ P_X {y | D < dist x y}) :=
    measurable_measure_prodMk_left hS_meas
  let S_good : Set (EuclideanSpace ℝ (Fin d)) := {x | P_X {y | D < dist x y} = 0}
  have hSgood_meas : MeasurableSet S_good :=
    measurableSet_eq_fun hmeas_fn measurable_const
  have hae_good : ∀ᵐ x ∂P_X, x ∈ S_good := by
    refine (ae_map_iff measurable_fst.aemeasurable hSgood_meas).mpr ?_
    filter_upwards [hdiam] with z hz
    have hpre : Prod.fst ⁻¹' {y : EuclideanSpace ℝ (Fin d) | D < dist z.1 y} =
        {w : EuclideanSpace ℝ (Fin d) × ℝ | D < dist z.1 w.1} := rfl
    have hmeas_y : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | D < dist z.1 y} :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet
    change P_X {y | D < dist z.1 y} = 0
    rw [show P_X = P₀.map Prod.fst from rfl, Measure.map_apply measurable_fst hmeas_y, hpre]
    simpa [ae_iff] using hz
  intro y hy
  filter_upwards [hae_good] with x hx
  have hle_k : ∀ k : ℕ, dist y x ≤ 1 / ((k : ℝ) + 1) + D := by
    intro k
    let ε : ℝ := min r₀ (1 / ((k : ℝ) + 1))
    have hε_pos : 0 < ε := lt_min hr₀ (by positivity)
    have hε_le : ε ≤ r₀ := min_le_left _ _
    have hmass : α * unitBallVol d * b * ε ^ d ≤
        P_X.real {u | dist y u ≤ ε ∧ 0 < π_b u} :=
      (overlapConeLowerBound_iff.mp (hcone y hy)) ε ⟨hε_pos.le, hε_le⟩
    have hpos_real : 0 < P_X.real {u | dist y u ≤ ε ∧ 0 < π_b u} :=
      lt_of_lt_of_le
        (mul_pos (mul_pos (mul_pos hα (unitBallVol_pos d)) hb) (pow_pos hε_pos d)) hmass
    have hpos_meas : 0 < P_X {u | dist y u ≤ ε ∧ 0 < π_b u} :=
      (ENNReal.toReal_pos_iff.mp hpos_real).1
    have hnonempty : ({u | dist y u ≤ ε ∧ 0 < π_b u} ∩ {u | dist x u ≤ D}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : {u : EuclideanSpace ℝ (Fin d) | dist y u ≤ ε ∧ 0 < π_b u} ⊆
          {u | D < dist x u} := by
        intro u hu
        by_contra hle
        exact Set.eq_empty_iff_forall_notMem.mp hempty u
          ⟨hu, show dist x u ≤ D from not_lt.mp hle⟩
      have hzero : P_X {u | dist y u ≤ ε ∧ 0 < π_b u} = 0 :=
        measure_mono_null hsub hx
      exact hpos_meas.ne' hzero
    rcases hnonempty with ⟨u, hu1, hu2⟩
    calc dist y x ≤ dist y u + dist u x := dist_triangle y u x
      _ = dist y u + dist x u := by rw [dist_comm u x]
      _ ≤ ε + D := add_le_add hu1.1 hu2
      _ ≤ 1 / ((k : ℝ) + 1) + D := add_le_add (min_le_right _ _) le_rfl
  have htend : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + D) atTop (𝓝 (0 + D)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.add tendsto_const_nhds
  simpa using ge_of_tendsto htend (Eventually.of_forall hle_k)

private lemma eqOn_overlap_le_of_cone {d : ℕ}
    {P₁ P₂ P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₀]
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb : Measurable π_b)
    (hcons₁ : IsConsistentWith π_b P₁ P₀) (hcons₂ : IsConsistentWith π_b P₂ P₀)
    {α b r₀ : ℝ} (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ₁ : HasCondMean P₁ μ₁) (hμ₂ : HasCondMean P₂ μ₂)
    (hcont₁ : ContinuousOn μ₁ (overlapSet π_b)) (hcont₂ : ContinuousOn μ₂ (overlapSet π_b)) :
    ∀ x ∈ overlapSet π_b, μ₁ x ≤ μ₂ x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < μ₁ x - μ₂ x := sub_pos.mpr hlt
  have hmem : {y ∈ overlapSet π_b | (μ₁ x - μ₂ x) / 2 < μ₁ y - μ₂ y} ∈
      nhdsWithin x (overlapSet π_b) :=
    inter_mem self_mem_nhdsWithin
      (((hcont₁.sub hcont₂).continuousWithinAt hx).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (half_lt_self hdiff_pos)))
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨ε, hε_pos, hsub⟩
  let r : ℝ := min r₀ (ε / 2)
  have hr_pos : 0 < r := lt_min hr₀ (half_pos hε_pos)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ overlapSet π_b | dist y x ≤ r}
  have hS_meas : MeasurableSet S :=
    (measurableSet_overlapSet hπb).inter
      (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const)
  have hS_sub_ov : S ⊆ overlapSet π_b := fun _ hy ↦ hy.1
  have hS_pos : 0 < (P₀.map Prod.fst) S := by
    have hmass := (overlapConeLowerBound_iff.mp (hcone x hx)) r ⟨hr_pos.le, min_le_left _ _⟩
    have hpos_r : 0 < α * unitBallVol d * b * r ^ d :=
      mul_pos (mul_pos (mul_pos hα (unitBallVol_pos d)) hb) (pow_pos hr_pos d)
    have hsub_S : {y : EuclideanSpace ℝ (Fin d) | dist x y ≤ r ∧ 0 < π_b y} ⊆ S := by
      intro y hy
      exact ⟨mem_overlapSet_iff.mpr hy.2, by rw [dist_comm]; exact hy.1⟩
    have hreal : 0 < (P₀.map Prod.fst).real S :=
      (hpos_r.trans_le hmass).trans_le (measureReal_mono hsub_S (measure_ne_top _ _))
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hP₀_prod : 0 < P₀ (S ×ˢ (Set.univ : Set ℝ)) := by
    have hpre : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set ℝ) := by ext z; simp
    rwa [Measure.map_apply measurable_fst hS_meas, hpre] at hS_pos
  have hS_prod : MeasurableSet (S ×ˢ (Set.univ : Set ℝ)) := hS_meas.prod MeasurableSet.univ
  have hS_cov : MeasurableSet[covarSigma (EuclideanSpace ℝ (Fin d))]
      (S ×ˢ (Set.univ : Set ℝ)) := by
    rw [covarSigma_def]
    exact ⟨S, hS_meas, by ext z; simp⟩
  have hsub_ov_prod : S ×ˢ (Set.univ : Set ℝ) ⊆ overlapSet π_b ×ˢ (Set.univ : Set ℝ) :=
    prod_mono_left hS_sub_ov
  have hP₁_res : P₁.restrict (S ×ˢ (Set.univ : Set ℝ)) = P₀.restrict (S ×ˢ Set.univ) := by
    rw [← Measure.restrict_restrict_of_subset hsub_ov_prod,
      (isConsistentWith_iff.mp hcons₁).1, Measure.restrict_restrict_of_subset hsub_ov_prod]
  have hP₂_res : P₂.restrict (S ×ˢ (Set.univ : Set ℝ)) = P₀.restrict (S ×ˢ Set.univ) := by
    rw [← Measure.restrict_restrict_of_subset hsub_ov_prod,
      (isConsistentWith_iff.mp hcons₂).1, Measure.restrict_restrict_of_subset hsub_ov_prod]
  rcases (hasCondMean_def P₁ μ₁) ▸ hμ₁ with ⟨_, hμ₁_snd, hμ₁_ce⟩
  rcases (hasCondMean_def P₂ μ₂) ▸ hμ₂ with ⟨_, hμ₂_snd, hμ₂_ce⟩
  have hce₁ : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ₁ z.1)
      (S ×ˢ Set.univ) P₀ := by
    change Integrable _ (P₀.restrict _)
    rw [← hP₁_res]
    exact (integrable_condExp.congr hμ₁_ce).integrableOn
  have hce₂ : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ₂ z.1)
      (S ×ˢ Set.univ) P₀ := by
    change Integrable _ (P₀.restrict _)
    rw [← hP₂_res]
    exact (integrable_condExp.congr hμ₂_ce).integrableOn
  have hint_eq : ∫ z in S ×ˢ (Set.univ : Set ℝ), (μ₁ z.1 - μ₂ z.1) ∂P₀ = 0 := by
    have h1 : ∫ z in S ×ˢ (Set.univ : Set ℝ), μ₁ z.1 ∂P₀ =
        ∫ z in S ×ˢ (Set.univ : Set ℝ), z.2 ∂P₀ := by
      rw [show ∫ z in S ×ˢ (Set.univ : Set ℝ), μ₁ z.1 ∂P₀ =
            ∫ z in S ×ˢ (Set.univ : Set ℝ), μ₁ z.1 ∂P₁ by rw [hP₁_res],
        setIntegral_congr_ae hS_prod (hμ₁_ce.mono fun z hz _ ↦ hz.symm),
        setIntegral_condExp covarSigma_le hμ₁_snd hS_cov, hP₁_res]
    have h2 : ∫ z in S ×ˢ (Set.univ : Set ℝ), μ₂ z.1 ∂P₀ =
        ∫ z in S ×ˢ (Set.univ : Set ℝ), z.2 ∂P₀ := by
      rw [show ∫ z in S ×ˢ (Set.univ : Set ℝ), μ₂ z.1 ∂P₀ =
            ∫ z in S ×ˢ (Set.univ : Set ℝ), μ₂ z.1 ∂P₂ by rw [hP₂_res],
        setIntegral_congr_ae hS_prod (hμ₂_ce.mono fun z hz _ ↦ hz.symm),
        setIntegral_condExp covarSigma_le hμ₂_snd hS_cov, hP₂_res]
    rw [integral_sub hce₁ hce₂, h1, h2, sub_self]
  have hgt : 0 < ∫ z in S ×ˢ (Set.univ : Set ℝ), (μ₁ z.1 - μ₂ z.1) ∂P₀ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hce₁.sub hce₂)).mpr ?_
    · refine ae_restrict_of_forall_mem hS_prod fun z hz ↦ ?_
      have hmem_s := hsub ⟨by
        simpa [Metric.mem_ball] using hz.1.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self
          hε_pos)), hz.1.1⟩
      change 0 ≤ μ₁ z.1 - μ₂ z.1
      linarith [hmem_s.2]
    · have hsupp : (Function.support fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ₁ z.1 - μ₂ z.1) ∩
          (S ×ˢ (Set.univ : Set ℝ)) = S ×ˢ (Set.univ : Set ℝ) := by
        ext z
        simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_prod, mem_univ,
          and_true]
        refine ⟨fun h ↦ h.2, fun hz ↦ ⟨fun heq ↦ ?_, hz⟩⟩
        have hmem_s := hsub ⟨by
          simpa [Metric.mem_ball] using hz.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self
            hε_pos)), hz.1⟩
        linarith [hmem_s.2]
      change 0 < P₀ ((Function.support fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        μ₁ z.1 - μ₂ z.1) ∩ (S ×ˢ (Set.univ : Set ℝ)))
      rw [hsupp]
      exact hP₀_prod
  linarith

/-- Under uniform overlap-cone regularity, any two continuous conditional-mean versions $\mu_P$ and
$\mu_0$ of consistent laws $P, P_0$ agree everywhere on `overlapSet π_b`. -/
theorem eqOn_overlap_of_cone {d : ℕ}
    {P P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb : Measurable π_b)
    (hcons : IsConsistentWith π_b P P₀)
    {α b r₀ : ℝ} (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀)
    {μ_P μ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hμP : HasCondMean P μ_P) (hμ₀ : HasCondMean P₀ μ₀)
    (hcontP : ContinuousOn μ_P (overlapSet π_b)) (hcont₀ : ContinuousOn μ₀ (overlapSet π_b)) :
    Set.EqOn μ_P μ₀ (overlapSet π_b) := fun x hx ↦
  le_antisymm
    (eqOn_overlap_le_of_cone hπb hcons (isConsistentWith_refl π_b P₀) hα hb hr₀ hcone hμP hμ₀
      hcontP hcont₀ x hx)
    (eqOn_overlap_le_of_cone hπb (isConsistentWith_refl π_b P₀) hcons hα hb hr₀ hcone hμ₀ hμP
      hcont₀ hcontP x hx)

private noncomputable def spliceMeas {𝒳 : Type*} [MeasurableSpace 𝒳] (π_b : 𝒳 → ℝ)
    (P₀ : Measure (𝒳 × ℝ)) (μ_star : 𝒳 → ℝ) : Measure (𝒳 × ℝ) :=
  P₀.restrict (overlapSet π_b ×ˢ Set.univ) +
    ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, μ_star x))

/-- Under overlap-cone regularity and an almost-everywhere covariate support diameter `D`, the
population lower partial identification bound `psi2Inf` over `lipschitzFamily π_b P₀ L` equals the
integral of the McShane lower extension `mcShaneLower π_b μ₀ L`. -/
theorem psi2Inf_lipschitzFamily_eq_of_cone {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {L α b r₀ D : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hπe : Measurable π_e) (hπe_Icc : ∀ x, π_e x ∈ Set.Icc (0 : ℝ) 1)
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hov : (overlapSet π_b).Nonempty) (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀)
    (hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀) :
    psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e =
      ∫ z, π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  let 𝒳 := EuclideanSpace ℝ (Fin d)
  let μ_star : 𝒳 → ℝ := mcShaneLower π_b μ₀ L
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hstar_lip : LipschitzWith L.toNNReal μ_star := lipschitzWith_mcShaneLower hov hL hLipOn₀
  have hstar_meas : Measurable μ_star := measurable_mcShaneLower hov hL hLipOn₀
  have hstar_ov : Set.EqOn μ_star μ₀ (overlapSet π_b) := mcShaneLower_eqOn hL hLipOn₀
  rcases hov with ⟨y₀, hy₀⟩
  have hdist_ae : ∀ᵐ z ∂P₀, dist y₀ z.1 ≤ D := by
    have hpx := ae_dist_le_of_cone_diam hα hb hr₀ hdiam hcone y₀ hy₀
    have hm : MeasurableSet {x : 𝒳 | dist y₀ x ≤ D} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    rwa [ae_map_iff measurable_fst.aemeasurable hm] at hpx
  have hD_nn : 0 ≤ D := by
    rcases hdist_ae.exists with ⟨w, hw⟩
    exact dist_nonneg.trans hw
  have hstar_bdd : ∀ᵐ z ∂P₀, |μ_star z.1| ≤ |μ₀ y₀| + L * D := by
    filter_upwards [hdist_ae] with z hz
    have h1 : |μ_star z.1 - μ_star y₀| ≤ L * dist z.1 y₀ := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hstar_lip.dist_le_mul z.1 y₀
    have h2 : μ_star y₀ = μ₀ y₀ := hstar_ov hy₀
    have h3 : dist z.1 y₀ ≤ D := by rwa [dist_comm]
    have h4 : L * dist z.1 y₀ ≤ L * D := mul_le_mul_of_nonneg_left h3 hL
    have h5 := (abs_sub_abs_le_abs_sub (μ_star z.1) (μ_star y₀)).trans (h1.trans h4)
    rw [h2] at h5
    linarith
  have hint_star : Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P₀ := by
    refine (integrable_const (|μ₀ y₀| + L * D)).mono
      ((hstar_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [hstar_bdd] with z hz
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hL hD_nn))]
    exact hz
  let P_star := spliceMeas π_b P₀ μ_star
  have hφ : Measurable (fun x : 𝒳 ↦ (x, μ_star x)) := measurable_id.prodMk hstar_meas
  have hov_m := measurableSet_overlapSet hπb
  have hno_m := measurableSet_noOverlapSet hπb
  have hprob_star : IsProbabilityMeasure P_star := ⟨by
    dsimp only [P_star, spliceMeas]
    rw [add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      show overlapSet π_b ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' overlapSet π_b by ext z; simp,
      ← Measure.map_apply measurable_fst hov_m, ← compl_overlapSet_eq_noOverlapSet hπb_nonneg,
      measure_add_measure_compl hov_m, measure_univ]⟩
  have hdisj : Disjoint (overlapSet π_b) (noOverlapSet π_b) := Set.disjoint_left.mpr fun _ hx hno ↦
    (mem_overlapSet_iff.mp hx).ne' (mem_noOverlapSet_iff.mp hno)
  have hcons_star : IsConsistentWith π_b P_star P₀ := isConsistentWith_iff.mpr ⟨by
    dsimp only [P_star, spliceMeas]
    rw [Measure.restrict_add, Measure.restrict_restrict_of_subset Set.Subset.rfl]
    refine (congrArg (_ + ·) (Measure.restrict_eq_zero.mpr ?_)).trans (add_zero _)
    rw [Measure.map_apply hφ (hov_m.prod MeasurableSet.univ),
      Measure.restrict_apply ((hov_m.prod MeasurableSet.univ).preimage hφ),
      show (fun x ↦ (x, μ_star x)) ⁻¹' (overlapSet π_b ×ˢ Set.univ) ∩ noOverlapSet π_b = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, hno⟩ ↦ hdisj.le_bot ⟨hx.1, hno⟩,
      measure_empty], by
    dsimp only [P_star, spliceMeas]
    rw [Measure.map_add _ _ measurable_fst, Measure.restrict_add,
      Measure.map_map measurable_fst hφ,
      show Prod.fst ∘ (fun x : 𝒳 ↦ (x, μ_star x)) = id from rfl,
      Measure.map_id, Measure.restrict_restrict_of_subset Set.Subset.rfl]
    refine (congrArg (· + _) (Measure.restrict_eq_zero.mpr ?_)).trans (zero_add _)
    rw [Measure.map_apply measurable_fst hno_m,
      Measure.restrict_apply (hno_m.preimage measurable_fst),
      show Prod.fst ⁻¹' noOverlapSet π_b ∩ (overlapSet π_b ×ˢ Set.univ) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hno, hx⟩ ↦ hdisj.le_bot ⟨hx.1, hno⟩,
      measure_empty]⟩
  have hfst_star : P_star.map Prod.fst = P₀.map Prod.fst :=
    hcons_star.map_fst_eq hπb hπb_nonneg
  have hint_Pstar : Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P_star :=
    (integrable_map_measure hstar_meas.stronglyMeasurable.aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hfst_star ▸ (integrable_map_measure
        hstar_meas.stronglyMeasurable.aestronglyMeasurable measurable_fst.aemeasurable).mpr
        hint_star)
  have hcm_star : HasCondMean P_star μ_star := by
    let P₁ := P₀.restrict (overlapSet π_b ×ˢ Set.univ)
    let P₂ := ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, μ_star x))
    rcases (hasCondMean_def P₀ μ₀) ▸ hμ₀ with ⟨_, hμ₀_snd, hμ₀_ce⟩
    have hint_snd : Integrable Prod.snd P_star := Integrable.add_measure hμ₀_snd.integrableOn
      ((integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
        hφ.aemeasurable).mpr ((integrable_map_measure
          hstar_meas.stronglyMeasurable.aestronglyMeasurable
          measurable_fst.aemeasurable).mpr hint_star).integrableOn)
    have hsm_cov : StronglyMeasurable[covarSigma 𝒳] (fun z : 𝒳 × ℝ ↦ μ_star z.1) :=
      (hstar_meas.comp (covarSigma_def 𝒳 ▸ comap_measurable Prod.fst)).stronglyMeasurable
    refine (hasCondMean_def P_star μ_star).symm ▸ ⟨hstar_meas, hint_snd,
      (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le hint_snd
        (fun _ _ _ ↦ hint_Pstar.integrableOn) (fun s hs _ ↦ ?_)
        hsm_cov.aestronglyMeasurable).symm⟩
    rw [covarSigma_def] at hs
    rcases hs with ⟨T, hT, rfl⟩
    have hT_prod : MeasurableSet (Prod.fst ⁻¹' T : Set (𝒳 × ℝ)) := hT.preimage measurable_fst
    have hsplit (f : 𝒳 × ℝ → ℝ) (hf : Integrable f P_star) : ∫ z in Prod.fst ⁻¹' T, f z ∂P_star =
        ∫ z in Prod.fst ⁻¹' T, f z ∂P₁ + ∫ z in Prod.fst ⁻¹' T, f z ∂P₂ := by
      dsimp only [P_star, spliceMeas]
      exact Measure.restrict_add P₁ P₂ _ ▸ integral_add_measure
        (hf.mono_measure (Measure.le_add_right le_rfl)).integrableOn
        (hf.mono_measure (Measure.le_add_left le_rfl)).integrableOn
    rw [hsplit _ hint_Pstar, hsplit _ hint_snd]
    congr 1
    · rw [show P₁.restrict (Prod.fst ⁻¹' T) = P₀.restrict ((T ∩ overlapSet π_b) ×ˢ Set.univ) by
          dsimp [P₁]
          rw [Measure.restrict_restrict hT_prod,
            show Prod.fst ⁻¹' T = T ×ˢ (Set.univ : Set ℝ) by ext z; simp,
            Set.prod_inter_prod, Set.univ_inter],
        integral_congr_ae (ae_restrict_of_forall_mem ((hT.inter hov_m).prod MeasurableSet.univ)
          fun z hz ↦ hstar_ov hz.1.2)]
      exact (setIntegral_congr_ae ((hT.inter hov_m).prod MeasurableSet.univ)
        (hμ₀_ce.mono fun z hz _ ↦ hz)).symm.trans (setIntegral_condExp covarSigma_le hμ₀_snd
          (covarSigma_def 𝒳 ▸ ⟨T ∩ overlapSet π_b, hT.inter hov_m, by ext z; simp⟩))
    · have hμ_fst : Measurable (fun z : 𝒳 × ℝ ↦ μ_star z.1) := hstar_meas.comp measurable_fst
      dsimp only [P₂]
      rw [← integral_indicator hT_prod, ← integral_indicator hT_prod,
        integral_map hφ.aemeasurable
          (hμ_fst.stronglyMeasurable.indicator hT_prod).aestronglyMeasurable,
        integral_map hφ.aemeasurable
          (measurable_snd.stronglyMeasurable.indicator hT_prod).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ T <;> simp [hx])
  have hmem_star : P_star ∈ lipschitzFamily π_b P₀ L :=
    mem_lipschitzFamily_iff.mpr ⟨hprob_star, hcons_star, ⟨μ_star, hstar_lip, hcm_star⟩⟩
  have hpsi_eq (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] (μ_P : 𝒳 → ℝ)
      (hcm : HasCondMean P μ_P) :
      psi2 P π_b π_e = ∫ z, π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1 ∂P := by
    rcases (hasCondMean_def P μ_P) ▸ hcm with ⟨_, hμ_snd, _⟩
    have hint_P : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * (π_e z.1 * noOverlapInd π_b z.1)) P := by
      refine (hμ_snd.bdd_mul (c := (1 : ℝ))
        ((hπe.mul (measurable_noOverlapInd hπb)).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)).congr (Eventually.of_forall fun z ↦ by
          simp [Function.comp_apply, mul_comm])
      rw [Function.comp_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hπe_Icc z.1).1, abs_of_nonneg (noOverlapInd_nonneg π_b z.1)]
      nlinarith [(hπe_Icc z.1).1, (hπe_Icc z.1).2,
        noOverlapInd_nonneg π_b z.1, noOverlapInd_le_one π_b z.1]
    rw [psi2_def]
    calc ∫ z, z.2 * π_e z.1 * noOverlapInd π_b z.1 ∂P
        = ∫ z, z.2 * (π_e z.1 * noOverlapInd π_b z.1) ∂P :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = ∫ z, μ_P z.1 * (π_e z.1 * noOverlapInd π_b z.1) ∂P :=
          hcm.integral_mul_eq (hπe.mul (measurable_noOverlapInd hπb)) hint_P
      _ = ∫ z, π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1 ∂P :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hm_prod : Measurable (fun x ↦ π_e x * μ_star x * noOverlapInd π_b x) :=
    (hπe.mul hstar_meas).mul (measurable_noOverlapInd hπb)
  have hpsi_star : psi2 P_star π_b π_e =
      ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀ := by
    rw [hpsi_eq P_star μ_star hcm_star, integral_comp_fst_eq hm_prod, hfst_star,
      ← integral_comp_fst_eq hm_prod]
  have h_le_all : ∀ P ∈ lipschitzFamily π_b P₀ L,
      ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀ ≤ psi2 P π_b π_e := by
    intro P hP
    rcases mem_lipschitzFamily_iff.mp hP with ⟨hprobP, hconsP, μ_P, hLipP, hcmP⟩
    rcases (hasCondMean_def P μ_P) ▸ hcmP with ⟨hμP_meas, _, hμP_ce⟩
    have hov_eq := eqOn_overlap_of_cone hπb hconsP hα hb hr₀ hcone hcmP hμ₀
      hLipP.continuous.continuousOn hLip₀.continuous.continuousOn
    have hle_pt : ∀ x, μ_star x ≤ μ_P x := fun x ↦
      mcShaneLower_le ⟨y₀, hy₀⟩ fun y hy ↦ by
        have h1 : |μ_P y - μ_P x| ≤ L * dist y x := by
          simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLipP.dist_le_mul y x
        have h2 := (abs_sub_le_iff.mp h1).1
        rw [hov_eq hy, dist_comm] at h2
        linarith
    have hfstP := hconsP.map_fst_eq hπb hπb_nonneg
    have hint_sP :
        Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1) P := by
      have hint_s_P := (integrable_map_measure hstar_meas.stronglyMeasurable.aestronglyMeasurable
        measurable_fst.aemeasurable).mp (hfstP ▸ (integrable_map_measure
          hstar_meas.stronglyMeasurable.aestronglyMeasurable measurable_fst.aemeasurable).mpr
          hint_star)
      refine (hint_s_P.norm.const_mul 1).mono
        (((hπe.comp measurable_fst).mul (hstar_meas.comp measurable_fst)).mul
          ((measurable_noOverlapInd hπb).comp measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [one_mul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (hπe_Icc z.1).1, abs_of_nonneg (noOverlapInd_nonneg π_b z.1),
        norm_norm, Real.norm_eq_abs]
      calc (π_e z.1 * |μ_star z.1|) * noOverlapInd π_b z.1
          ≤ (1 * |μ_star z.1|) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_right (hπe_Icc z.1).2 (abs_nonneg _))
            (noOverlapInd_le_one _ _) (noOverlapInd_nonneg _ _) (by positivity)
        _ = |μ_star z.1| := by ring
    have hint_μP :
        Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1) P := by
      have hm_P : Measurable (fun z : 𝒳 × ℝ ↦ π_e z.1 * μ_P z.1 * noOverlapInd π_b z.1) :=
        ((hπe.comp measurable_fst).mul (hμP_meas.comp measurable_fst)).mul
          ((measurable_noOverlapInd hπb).comp measurable_fst)
      refine ((integrable_condExp.congr hμP_ce).norm.const_mul 1).mono hm_P.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [one_mul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (hπe_Icc z.1).1, abs_of_nonneg (noOverlapInd_nonneg π_b z.1),
        norm_norm, Real.norm_eq_abs]
      calc (π_e z.1 * |μ_P z.1|) * noOverlapInd π_b z.1
          ≤ (1 * |μ_P z.1|) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_right (hπe_Icc z.1).2 (abs_nonneg _))
            (noOverlapInd_le_one _ _) (noOverlapInd_nonneg _ _) (by positivity)
        _ = |μ_P z.1| := by ring
    rw [hpsi_eq P μ_P hcmP, integral_comp_fst_eq hm_prod, ← hfstP,
      ← integral_comp_fst_eq hm_prod]
    exact integral_mono hint_sP hint_μP fun z ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle_pt z.1) (hπe_Icc z.1).1)
        (noOverlapInd_nonneg π_b z.1)
  rw [psi2Inf_def]
  refine le_antisymm
    (csInf_le ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact h_le_all P hP⟩ ⟨P_star, hmem_star, hpsi_star⟩)
    (le_csInf ⟨_, P_star, hmem_star, rfl⟩ fun _ ⟨P, hP, hy⟩ ↦ hy ▸ h_le_all P hP)

end ConePsi2Inf

/-! ### Joint LP envelope measurability and leave-one-out coordinate bound -/

section EnvelopeAndCoordBound

/-- Almost-everywhere strong measurability of the finite-sample Lipschitz lower envelope
`lpPointwiseLower` in the joint sample vector `ω : Fin n → 𝒳 × Bool × ℝ`. -/
theorem lpPointwiseLower_aestronglyMeasurable {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] [SecondCountableTopology 𝒳]
    {P_obs : Measure (𝒳 × Bool × ℝ)} {π_b : 𝒳 → ℝ} (hπb : Measurable π_b) {n : ℕ}
    {μ_hat : (Fin n → 𝒳 × Bool × ℝ) → 𝒳 → ℝ} (L : ℝ) (i : Fin n)
    (hhat : ∀ j : Fin n, AEStronglyMeasurable
      (fun ω : Fin n → 𝒳 × Bool × ℝ ↦ μ_hat ω (ω j).1) (Measure.pi fun _ ↦ P_obs)) :
    AEStronglyMeasurable
      (fun ω : Fin n → 𝒳 × Bool × ℝ ↦
        lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i)
      (Measure.pi fun _ ↦ P_obs) := by
  classical
  let P_pi := Measure.pi fun _ : Fin n ↦ P_obs
  let A : Finset (Fin n) → Set (Fin n → 𝒳 × Bool × ℝ) :=
    fun T ↦ {ω | Finset.univ.filter (fun j ↦ 0 < π_b (ω j).1) = T}
  let g : Finset (Fin n) → (Fin n → 𝒳 × Bool × ℝ) → ℝ := fun T ω ↦
    if hT : T.Nonempty then
      T.sup' hT (fun j ↦ μ_hat ω (ω j).1 - L * dist (ω i).1 (ω j).1)
    else 0
  have hA_meas (T : Finset (Fin n)) : MeasurableSet (A T) := by
    have hset : A T = ⋂ j : Fin n,
        if j ∈ T then {ω | 0 < π_b (ω j).1} else {ω | ¬ 0 < π_b (ω j).1} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine forall_congr' fun j ↦ ?_
      split_ifs with hj
      · exact ⟨fun h ↦ h.mpr hj, fun h ↦ ⟨fun _ ↦ hj, fun _ ↦ h⟩⟩
      · exact ⟨fun h hpos ↦ hj (h.mp hpos),
          fun h ↦ ⟨fun hpos ↦ absurd hpos h, fun hj' ↦ absurd hj' hj⟩⟩
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt measurable_const
        (hπb.comp (measurable_fst.comp (measurable_pi_apply j)))
    · exact (measurableSet_lt measurable_const
        (hπb.comp (measurable_fst.comp (measurable_pi_apply j)))).compl
  have hg_asm (T : Finset (Fin n)) : AEStronglyMeasurable (g T) P_pi := by
    dsimp only [g]
    split_ifs with hT
    · induction hT using Finset.Nonempty.cons_induction with
      | singleton j =>
        simp only [Finset.sup'_singleton]
        have hdist : Measurable (fun ω : Fin n → 𝒳 × Bool × ℝ ↦ L * dist (ω i).1 (ω j).1) :=
          measurable_const.mul (continuous_dist.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply i)).prodMk
              (measurable_fst.comp (measurable_pi_apply j))))
        exact (hhat j).sub hdist.aestronglyMeasurable
      | cons j T hj hT ih =>
        have hmax : (fun ω : Fin n → 𝒳 × Bool × ℝ ↦ (Finset.cons j T hj).sup'
            (Finset.cons_nonempty hj)
            (fun k ↦ μ_hat ω (ω k).1 - L * dist (ω i).1 (ω k).1)) =
            fun ω ↦ max (μ_hat ω (ω j).1 - L * dist (ω i).1 (ω j).1)
              (T.sup' hT (fun k ↦ μ_hat ω (ω k).1 - L * dist (ω i).1 (ω k).1)) := by
          ext ω
          exact Finset.sup'_cons hT
            (f := fun k ↦ μ_hat ω (ω k).1 - L * dist (ω i).1 (ω k).1)
        rw [hmax]
        have hdist : Measurable (fun ω : Fin n → 𝒳 × Bool × ℝ ↦ L * dist (ω i).1 (ω j).1) :=
          measurable_const.mul (continuous_dist.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply i)).prodMk
              (measurable_fst.comp (measurable_pi_apply j))))
        exact ((hhat j).sub hdist.aestronglyMeasurable).sup ih
    · exact aestronglyMeasurable_const
  have heq : (fun ω : Fin n → 𝒳 × Bool × ℝ ↦
      lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i) =
      fun ω ↦ ∑ T : Finset (Fin n), (A T).indicator (g T) ω := by
    ext ω
    let T₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < π_b (ω j).1
    have hω : ω ∈ A T₀ := rfl
    have hsum : ∑ T : Finset (Fin n), (A T).indicator (g T) ω = (A T₀).indicator (g T₀) ω :=
      Finset.sum_eq_single T₀ (fun T _ hne ↦ Set.indicator_of_notMem
        (fun hmem : ω ∈ A T ↦ hne hmem.symm) _)
        (fun hmem ↦ absurd (Finset.mem_univ T₀) hmem)
    rw [hsum, Set.indicator_of_mem hω, lpPointwiseLower_def]
    dsimp only [g]
    split_ifs with hT
    · rcases Finset.exists_max_image T₀
          (fun j ↦ μ_hat ω (ω j).1 - L * dist (ω i).1 (ω j).1) hT with ⟨j₀, hj₀, hmax⟩
      have hT₀_img : (fun j : Fin n ↦ μ_hat ω (ω j).1 - L * dist (ω i).1 (ω j).1) ''
          {j | 0 < π_b (ω j).1} =
          (fun j : Fin n ↦ μ_hat ω (ω j).1 - L * dist (ω i).1 (ω j).1) '' (T₀ : Set (Fin n)) := by
        congr 1; ext j; simp [T₀]
      rw [hT₀_img]
      refine le_antisymm ?_ ?_
      · exact csSup_le ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun _ ⟨j, hj, h⟩ ↦
          h ▸ (hmax j hj).trans (Finset.le_sup'
            (fun k ↦ μ_hat ω (ω k).1 - L * dist (ω i).1 (ω k).1) hj₀)
      · rcases Finset.exists_mem_eq_sup' hT
            (fun j ↦ μ_hat ω (ω j).1 - L * dist (ω i).1 (ω j).1) with ⟨j₁, hj₁, hj₁_eq⟩
        rw [hj₁_eq]
        exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨j₁, hj₁, rfl⟩
    · have hemp : {j : Fin n | 0 < π_b (ω j).1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun j hj ↦ hT ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      rw [hemp, Set.image_empty, Real.sSup_empty]
  rw [heq]
  exact (Finset.aestronglyMeasurable_sum Finset.univ fun T _ ↦
    (hg_asm T).indicator (hA_meas T)).congr (Eventually.of_forall fun ω ↦ by
    simp only [Finset.sum_apply])

/-- Leave-one-out coordinate residual MSE bound: holding sample `i` fixed and applying
`expected_nnOverlapDistSq_le` to the remaining `m` coordinates bounds the expected squared residual
between `lpPointwiseLower` and `mcShaneLower` by `2 E[supOverlapErr^2]` plus the `m^{-2/d}`
nearest-overlap distance rate and the empty-overlap tail error. -/
theorem mse_decomp_coord_sq_le {d m : ℕ} [NeZero d] (hm : 1 ≤ m) (i : Fin (m + 1))
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ_hat : (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × Bool × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {L α b r₀ D M_err : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hπe_Icc : ∀ x, π_e x ∈ Set.Icc (0 : ℝ) 1)
    (hLip₀ : LipschitzWith L.toNNReal μ₀)
    (hov : (overlapSet π_b).Nonempty)
    (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀) (hr₀D : r₀ ≤ D)
    (hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀)
    (hM_err : ∀ᵐ z ∂P₀, π_b z.1 = 0 → |mcShaneLower π_b μ₀ L z.1| ≤ M_err)
    (hsup_bdd : ∀ᵐ ω ∂(Measure.pi fun _ : Fin (m + 1) ↦ obsLaw π_b P₀),
      BddAbove ((fun x ↦ |μ_hat ω x - μ₀ x|) '' overlapSet π_b))
    (hsup_memLp : MemLp (fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀) 2
      (Measure.pi fun _ : Fin (m + 1) ↦ obsLaw π_b P₀))
    {delta : (Fin (m + 1) → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ}
    (hdelta_eq : ∀ ω, delta ω =
      π_e (ω i).1 * (lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
        mcShaneLower π_b μ₀ L (ω i).1) * noOverlapInd π_b (ω i).1)
    (hdelta_memLp : MemLp delta 2 (Measure.pi fun _ : Fin (m + 1) ↦ obsLaw π_b P₀)) :
    ∫ ω, (delta ω) ^ 2 ∂(Measure.pi fun _ : Fin (m + 1) ↦ obsLaw π_b P₀) ≤
      2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ obsLaw π_b P₀) +
        16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
        (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
  let 𝒳 := EuclideanSpace ℝ (Fin d)
  let P_X := P₀.map Prod.fst
  let P_obs := obsLaw π_b P₀
  let P_pi : Measure (Fin (m + 1) → 𝒳 × Bool × ℝ) := Measure.pi fun _ ↦ P_obs
  let P_pi_m : Measure (Fin m → 𝒳 × Bool × ℝ) := Measure.pi fun _ ↦ P_obs
  have hobs_prob : IsProbabilityMeasure P_obs := isProbabilityMeasure_obsLaw hπb hπb_Icc
  have hfst_obs : P_obs.map Prod.fst = P_X := obsLaw_map_fst hπb hπb_Icc
  have hD_nonneg : 0 ≤ D := hr₀.le.trans hr₀D
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hmc_meas : Measurable (mcShaneLower π_b μ₀ L) := measurable_mcShaneLower hov hL hLipOn₀
  rcases hov with ⟨y₀, hy₀⟩
  have hdist_px (y : 𝒳) (hy : y ∈ overlapSet π_b) : ∀ᵐ x ∂P_X, dist y x ≤ D :=
    ae_dist_le_of_cone_diam hα hb hr₀ hdiam hcone y hy
  have hdist_obs (y : 𝒳) (hy : y ∈ overlapSet π_b) : ∀ᵐ w ∂P_obs, dist y w.1 ≤ D := by
    have hm_set : MeasurableSet {x : 𝒳 | dist y x ≤ D} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    have hpx := hdist_px y hy
    rwa [← hfst_obs, ae_map_iff measurable_fst.aemeasurable hm_set] at hpx
  have hM_obs : ∀ᵐ w ∂P_obs, π_b w.1 = 0 → |mcShaneLower π_b μ₀ L w.1| ≤ M_err := by
    have hm_eq : {x : 𝒳 | π_b x = 0 → |mcShaneLower π_b μ₀ L x| ≤ M_err} =
        {x : 𝒳 | π_b x = 0}ᶜ ∪ {x : 𝒳 | |mcShaneLower π_b μ₀ L x| ≤ M_err} := by
      ext x; simp [imp_iff_not_or]
    have hm_set : MeasurableSet {x : 𝒳 | π_b x = 0 → |mcShaneLower π_b μ₀ L x| ≤ M_err} := by
      rw [hm_eq]
      exact (measurableSet_eq_fun hπb measurable_const).compl.union
        (measurableSet_le (continuous_abs.measurable.comp hmc_meas) measurable_const)
    have h1 : ∀ᵐ x ∂P_X, π_b x = 0 → |mcShaneLower π_b μ₀ L x| ≤ M_err := by
      dsimp only [P_X]
      rw [ae_map_iff measurable_fst.aemeasurable hm_set]
      exact hM_err
    rwa [← hfst_obs, ae_map_iff measurable_fst.aemeasurable hm_set] at h1
  have hcone_r₀ : 1 - α * unitBallVol d * b * r₀ ^ d ≤ 1 ∧
      0 ≤ 1 - α * unitBallVol d * b * r₀ ^ d := by
    have hr₀_bd := (overlapConeLowerBound_iff.mp (hcone y₀ hy₀)) r₀ ⟨hr₀.le, le_rfl⟩
    have hle1 : P_X.real {y | dist y₀ y ≤ r₀ ∧ 0 < π_b y} ≤ 1 := measureReal_le_one
    have hpos : 0 < α * unitBallVol d * b * r₀ ^ d :=
      mul_pos (mul_pos (mul_pos hα (unitBallVol_pos d)) hb) (pow_pos hr₀ d)
    exact ⟨by linarith, by linarith [hr₀_bd.trans hle1]⟩
  let e_i := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝒳 × Bool × ℝ) i).symm
  have he_mp : MeasurePreserving e_i (P_obs.prod P_pi_m) P_pi :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P_obs) i).symm
  have hpi_delta : ∫ ω, (delta ω) ^ 2 ∂P_pi =
      ∫ p : (𝒳 × Bool × ℝ) × (Fin m → 𝒳 × Bool × ℝ), (delta (e_i p)) ^ 2
        ∂(P_obs.prod P_pi_m) :=
    (he_mp.integral_comp' fun ω ↦ (delta ω) ^ 2).symm
  have hdelta_prod_int : Integrable (fun p ↦ (delta (e_i p)) ^ 2) (P_obs.prod P_pi_m) :=
    (he_mp.integrable_comp_emb e_i.measurableEmbedding).mpr hdelta_memLp.integrable_sq
  have hsup_prod_memLp : MemLp (fun p ↦ supOverlapErr π_b (μ_hat (e_i p)) μ₀) 2
      (P_obs.prod P_pi_m) :=
    hsup_memLp.comp_measurePreserving he_mp
  have hsup_prod_sq_int : Integrable (fun p ↦ supOverlapErr π_b (μ_hat (e_i p)) μ₀ ^ 2)
      (P_obs.prod P_pi_m) := hsup_prod_memLp.integrable_sq
  have hsup_prod_int : Integrable (fun p ↦ supOverlapErr π_b (μ_hat (e_i p)) μ₀)
      (P_obs.prod P_pi_m) := hsup_prod_memLp.integrable one_le_two
  have hbdd_prod : ∀ᵐ p ∂(P_obs.prod P_pi_m),
      BddAbove ((fun x ↦ |μ_hat (e_i p) x - μ₀ x|) '' overlapSet π_b) :=
    he_mp.quasiMeasurePreserving.ae hsup_bdd
  have hae_w_bdd := Measure.ae_ae_of_ae_prod hbdd_prod
  have hae_w_sup := hsup_prod_int.prod_right_ae
  have hae_w_sup2 := hsup_prod_sq_int.prod_right_ae
  have hae_w_del2 := hdelta_prod_int.prod_right_ae
  have hinner : ∀ᵐ ω_i ∂P_obs,
      ∫ ω_r : Fin m → 𝒳 × Bool × ℝ, (delta (e_i (ω_i, ω_r))) ^ 2 ∂P_pi_m ≤
        2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
          16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
          (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
    filter_upwards [hM_obs, hae_w_bdd, hae_w_sup, hae_w_sup2, hae_w_del2] with
      ω_i hMi_err hbdd_r hsup_r_int hsup2_r_int hdel2_r_int
    by_cases hno : π_b ω_i.1 = 0
    · have he_apply_i (ω_r : Fin m → 𝒳 × Bool × ℝ) : (e_i (ω_i, ω_r) i) = ω_i := by
        simp [e_i]
      have he_apply_succ (ω_r : Fin m → 𝒳 × Bool × ℝ) (j : Fin m) :
          (e_i (ω_i, ω_r) (i.succAbove j)) = ω_r j := by
        simp [e_i]
      have hP_empty : P_pi_m {ω_r : Fin m → 𝒳 × Bool × ℝ |
          ∀ j : Fin m, ¬ 0 < π_b (ω_r j).1} ≤
          ENNReal.ofReal ((1 - α * unitBallVol d * b * r₀ ^ d) ^ m) := by
        let B₀ : Set (𝒳 × Bool × ℝ) := {w | ¬ 0 < π_b w.1}
        have hB₀_eq : {ω_r : Fin m → 𝒳 × Bool × ℝ | ∀ j : Fin m, ¬ 0 < π_b (ω_r j).1} =
            Set.univ.pi (fun _ ↦ B₀) := by
          ext ω_r; simp [B₀]
        have hB₀_le : P_obs B₀ ≤ ENNReal.ofReal (1 - α * unitBallVol d * b * r₀ ^ d) := by
          have hsub_ov : {u : 𝒳 | dist y₀ u ≤ r₀ ∧ 0 < π_b u} ⊆ overlapSet π_b :=
            fun _ hu ↦ mem_overlapSet_iff.mpr hu.2
          have hmass_ov : α * unitBallVol d * b * r₀ ^ d ≤ P_X.real (overlapSet π_b) :=
            ((overlapConeLowerBound_iff.mp (hcone y₀ hy₀)) r₀ ⟨hr₀.le, le_rfl⟩).trans
              (measureReal_mono hsub_ov (measure_ne_top _ _))
          have hB₀_real : P_obs.real B₀ = 1 - P_X.real (overlapSet π_b) := by
            have hpre : Prod.fst ⁻¹' (overlapSet π_b)ᶜ = B₀ := by
              ext w
              simp only [Set.mem_preimage, Set.mem_compl_iff, mem_overlapSet_iff]
              rfl
            rw [measureReal_def, ← hpre, ← Measure.map_apply measurable_fst
              (measurableSet_overlapSet hπb).compl, hfst_obs, ← measureReal_def,
              measureReal_compl (measurableSet_overlapSet hπb), measureReal_def, measure_univ,
              ENNReal.toReal_one]
          have hB₀_real_le : P_obs.real B₀ ≤ 1 - α * unitBallVol d * b * r₀ ^ d := by
            rw [hB₀_real]; linarith
          rw [← ENNReal.ofReal_toReal (measure_ne_top P_obs B₀)]
          rw [measureReal_def] at hB₀_real_le
          exact ENNReal.ofReal_le_ofReal hB₀_real_le
        dsimp only [P_pi_m]
        rw [hB₀_eq, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_fin]
        calc P_obs B₀ ^ m ≤ (ENNReal.ofReal (1 - α * unitBallVol d * b * r₀ ^ d)) ^ m :=
              pow_le_pow_left' hB₀_le m
          _ = ENNReal.ofReal ((1 - α * unitBallVol d * b * r₀ ^ d) ^ m) :=
              (ENNReal.ofReal_pow hcone_r₀.2 m).symm
      let emptyEv : Set (Fin m → 𝒳 × Bool × ℝ) :=
        {ω_r | ∀ j : Fin m, ¬ 0 < π_b (ω_r j).1}
      have hempty_meas : MeasurableSet emptyEv := by
        have hempty_eq : emptyEv = ⋂ j : Fin m,
            {ω_r : Fin m → 𝒳 × Bool × ℝ | 0 < π_b (ω_r j).1}ᶜ := by
          ext ω_r; simp [emptyEv]
        rw [hempty_eq]
        exact MeasurableSet.iInter fun j ↦
          (measurableSet_lt measurable_const
            (hπb.comp (measurable_fst.comp (measurable_pi_apply j)))).compl
      have hP_empty_real : P_pi_m.real emptyEv ≤ (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_empty
        rwa [ENNReal.toReal_ofReal (pow_nonneg hcone_r₀.2 m), ← measureReal_def] at this
      have h_eps : ∀ ε > 0,
          ∫ ω_r : Fin m → 𝒳 × Bool × ℝ, (delta (e_i (ω_i, ω_r))) ^ 2 ∂P_pi_m ≤
            2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
              16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
              (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m +
              (2 * ε * (∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ∂P_pi_m +
                2 * L * D) + ε ^ 2) := by
        intro ε hε_pos
        have hlt_sup : mcShaneLower π_b μ₀ L ω_i.1 - ε < mcShaneLower π_b μ₀ L ω_i.1 := by
          linarith
        have hne_mc : ((fun y ↦ μ₀ y - L * dist ω_i.1 y) '' overlapSet π_b).Nonempty :=
          ⟨_, y₀, hy₀, rfl⟩
        rw [mcShaneLower_def] at hlt_sup
        rcases exists_lt_of_lt_csSup hne_mc hlt_sup with ⟨_, ⟨y, hy_ov, rfl⟩, hy_lt⟩
        rw [← mcShaneLower_def] at hy_lt
        dsimp only at hy_lt
        have hnn_int_exp :
            ∫ ω_r : Fin m → 𝒳 × Bool × ℝ,
              nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D ∂P_pi_m ≤
            2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
              D ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
          let Φ_m : (Fin m → 𝒳 × Bool × ℝ) → (Fin m → 𝒳) := fun ω_r j ↦ (ω_r j).1
          have hΦ_m_meas : Measurable Φ_m := measurable_pi_iff.mpr fun j ↦
            measurable_fst.comp (measurable_pi_apply j)
          have hpi_m_map : P_pi_m.map Φ_m = Measure.pi fun _ : Fin m ↦ P_X := by
            dsimp only [P_pi_m, Φ_m]
            rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
            exact congrArg Measure.pi (funext fun _ ↦ hfst_obs)
          rw [show (fun ω_r : Fin m → 𝒳 × Bool × ℝ ↦
                nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D) =
              fun ω_r ↦ nnOverlapDistSq π_b (Φ_m ω_r) y D from rfl,
            ← integral_map hΦ_m_meas.aemeasurable
              (measurable_nnOverlapDistSq hπb m y D).aestronglyMeasurable, hpi_m_map]
          exact expected_nnOverlapDistSq_le hπb y hα hb hr₀ hr₀D (hcone y hy_ov)
            ((hdist_px y hy_ov).mono fun x hx _ ↦ hx) hm
        have hae_nn_le : ∀ᵐ ω_r ∂P_pi_m,
            nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D ≤ D ^ 2 := by
          have hcoord : ∀ᵐ ω_r ∂P_pi_m, ∀ j : Fin m, dist y (ω_r j).1 ≤ D :=
            ae_all_iff.mpr fun j ↦
              (measurePreserving_eval (fun _ ↦ P_obs) j).quasiMeasurePreserving.ae
                (hdist_obs y hy_ov)
          filter_upwards [hcoord] with ω_r hω_r
          by_cases hov_r : ∃ j : Fin m, 0 < π_b (ω_r j).1
          · rcases hov_r with ⟨j, hj⟩
            exact (nnOverlapDistSq_le_sq_of_mem π_b hj).trans
              (pow_le_pow_left₀ dist_nonneg (hω_r j) 2)
          · exact (nnOverlapDistSq_eq_fallback_sq π_b y D (fun j hj ↦ hov_r ⟨j, hj⟩)).le
        have hnn_int_obs : Integrable
            (fun ω_r : Fin m → 𝒳 × Bool × ℝ ↦ nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D)
            P_pi_m := by
          refine (integrable_const (D ^ 2)).mono
            ((measurable_nnOverlapDistSq hπb m y D).comp (measurable_pi_iff.mpr fun j ↦
              measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable ?_
          filter_upwards [hae_nn_le] with ω_r hω_r
          rw [Real.norm_eq_abs, abs_of_nonneg (nnOverlapDistSq_nonneg _ _ _ _),
            Real.norm_of_nonneg (sq_nonneg D)]
          exact hω_r
        let rhs_fn : (Fin m → 𝒳 × Bool × ℝ) → ℝ := fun ω_r ↦
          2 * supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 +
            8 * L ^ 2 * nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D +
            M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r +
            (2 * ε * (supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ + 2 * L * D) + ε ^ 2)
        have hrhs_int : Integrable rhs_fn P_pi_m :=
          (((hsup2_r_int.const_mul 2).add (hnn_int_obs.const_mul (8 * L ^ 2))).add
            (((integrable_const (1 : ℝ)).indicator hempty_meas).const_mul (M_err ^ 2))).add
            ((((hsup_r_int.add (integrable_const (2 * L * D))).const_mul (2 * ε))).add
              (integrable_const (ε ^ 2)))
        have hpt_ae : ∀ᵐ ω_r ∂P_pi_m,
            (delta (e_i (ω_i, ω_r))) ^ 2 ≤ rhs_fn ω_r := by
          filter_upwards [hbdd_r, hae_nn_le] with ω_r hbdd hnn_le
          let ω := e_i (ω_i, ω_r)
          have hωi : ω i = ω_i := he_apply_i ω_r
          have hsup_nn : 0 ≤ supOverlapErr π_b (μ_hat ω) μ₀ := by
            rw [supOverlapErr_def]
            exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
          have hdelta_sq_le : (delta ω) ^ 2 ≤
              (lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
                mcShaneLower π_b μ₀ L ω_i.1) ^ 2 := by
            rw [hdelta_eq ω, hωi, noOverlapInd_of_eq_zero hno, mul_one, mul_pow]
            refine mul_le_of_le_one_left (sq_nonneg _) ?_
            have hle1 : π_e ω_i.1 ≤ 1 := (hπe_Icc _).2
            have hnn : 0 ≤ π_e ω_i.1 := (hπe_Icc _).1
            nlinarith
          by_cases hov_r : ∃ j : Fin m, 0 < π_b (ω_r j).1
          · have h_up : lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
                mcShaneLower π_b μ₀ L ω_i.1 ≤ supOverlapErr π_b (μ_hat ω) μ₀ := by
              have hov_full : ∃ k : Fin (m + 1), 0 < π_b (ω k).1 := by
                rcases hov_r with ⟨j, hj⟩
                exact ⟨i.succAbove j, by simpa [ω, he_apply_succ] using hj⟩
              refine sub_le_iff_le_add'.mpr (lpPointwiseLower_le hov_full fun k hk ↦ ?_)
              have hsup_k : μ_hat ω (ω k).1 - μ₀ (ω k).1 ≤ supOverlapErr π_b (μ_hat ω) μ₀ := by
                rw [supOverlapErr_def]
                exact (le_abs_self _).trans
                  (le_csSup hbdd ⟨(ω k).1, mem_overlapSet_iff.mpr hk, rfl⟩)
              have hmc_k : μ₀ (ω k).1 - L * dist (ω k).1 ω_i.1 ≤ mcShaneLower π_b μ₀ L ω_i.1 := by
                have h := le_mcShaneLower ⟨y₀, hy₀⟩ hL hLipOn₀ (x := ω_i.1) (y := (ω k).1)
                  (mem_overlapSet_iff.mpr hk)
                rwa [dist_comm] at h
              rw [hωi]
              rw [dist_comm (ω k).1 ω_i.1] at hmc_k
              linarith
            rcases exists_dist_sq_eq_nnOverlapDistSq π_b
                (X := fun j : Fin m ↦ (ω_r j).1) y D hov_r with ⟨j, hj, hjeq⟩
            have hj_full : 0 < π_b (ω (i.succAbove j)).1 := by
              simpa [ω, he_apply_succ] using hj
            have hlp_ge : μ_hat ω (ω (i.succAbove j)).1 -
                L * dist ω_i.1 (ω (i.succAbove j)).1 ≤
                lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i := by
              simpa [hωi] using le_lpPointwiseLower (μ_hat := μ_hat ω) (L := L)
                (X := fun k ↦ (ω k).1) (i := i) hj_full
            have hsup_j : μ₀ (ω (i.succAbove j)).1 - μ_hat ω (ω (i.succAbove j)).1 ≤
                supOverlapErr π_b (μ_hat ω) μ₀ := by
              rw [supOverlapErr_def]
              have h := le_csSup hbdd ⟨(ω (i.succAbove j)).1,
                mem_overlapSet_iff.mpr hj_full, rfl⟩
              dsimp only at h
              rw [abs_sub_comm] at h
              exact (le_abs_self _).trans h
            have hlip_y : μ₀ y - μ₀ (ω (i.succAbove j)).1 ≤
                L * dist y (ω (i.succAbove j)).1 := by
              have h := hLip₀.dist_le_mul y (ω (i.succAbove j)).1
              simp only [Real.dist_eq, Real.coe_toNNReal L hL] at h
              exact (le_abs_self _).trans h
            have htri : dist ω_i.1 (ω (i.succAbove j)).1 - dist ω_i.1 y ≤
                dist y (ω (i.succAbove j)).1 := by
              linarith [dist_triangle ω_i.1 y (ω (i.succAbove j)).1]
            have h_dist_eq : dist y (ω (i.succAbove j)).1 =
                √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) := by
              rw [← hjeq, show (ω (i.succAbove j)).1 = (ω_r j).1 from by
                simp [ω, he_apply_succ], Real.sqrt_sq dist_nonneg]
            have h_lo : mcShaneLower π_b μ₀ L ω_i.1 -
                lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i ≤
                supOverlapErr π_b (μ_hat ω) μ₀ +
                  2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) + ε := by
              have hm1 : L * (dist ω_i.1 (ω (i.succAbove j)).1 - dist ω_i.1 y) ≤
                  L * dist y (ω (i.succAbove j)).1 := mul_le_mul_of_nonneg_left htri hL
              rw [← h_dist_eq]
              linarith
            have habs : |lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
                mcShaneLower π_b μ₀ L ω_i.1| ≤
                supOverlapErr π_b (μ_hat ω) μ₀ +
                  2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) + ε := by
              refine abs_sub_le_iff.mpr ⟨?_, by linarith⟩
              have h2 : 0 ≤ 2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) := by
                positivity
              linarith
            have hsq_nn : √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) ^ 2 =
                nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D :=
              Real.sq_sqrt (nnOverlapDistSq_nonneg _ _ _ _)
            have h_sqrt_le : √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) ≤ D :=
              (Real.sqrt_le_sqrt hnn_le).trans_eq (Real.sqrt_sq hD_nonneg)
            let u := supOverlapErr π_b (μ_hat ω) μ₀ +
              2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D)
            have hu_le : u ≤ supOverlapErr π_b (μ_hat ω) μ₀ + 2 * L * D := by
              dsimp only [u]
              linarith [mul_le_mul_of_nonneg_left h_sqrt_le (mul_nonneg zero_le_two hL)]
            have hu_sq : u ^ 2 ≤ 2 * supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 +
                8 * L ^ 2 * nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D := by
              have hsq_exp : (2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D)) ^ 2 =
                  4 * L ^ 2 * nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D := by
                calc (2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D)) ^ 2
                    = 4 * L ^ 2 * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) ^ 2 := by ring
                  _ = 4 * L ^ 2 * nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D := by rw [hsq_nn]
              dsimp only [u] at *
              linarith [sq_nonneg (supOverlapErr π_b (μ_hat ω) μ₀ -
                2 * L * √(nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D))]
            have h_u_eps : 2 * ε * u ≤
                2 * ε * (supOverlapErr π_b (μ_hat ω) μ₀ + 2 * L * D) :=
              mul_le_mul_of_nonneg_left hu_le (mul_nonneg zero_le_two hε_pos.le)
            have hind_nn : 0 ≤ M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r :=
              mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            have habs_sq : (lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
                mcShaneLower π_b μ₀ L ω_i.1) ^ 2 ≤ (u + ε) ^ 2 :=
              (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
            calc (delta ω) ^ 2
                ≤ (u + ε) ^ 2 := hdelta_sq_le.trans habs_sq
              _ = u ^ 2 + 2 * ε * u + ε ^ 2 := by ring
              _ ≤ (2 * supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 +
                    8 * L ^ 2 * nnOverlapDistSq π_b (fun k ↦ (ω_r k).1) y D) +
                  M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r +
                  (2 * ε * (supOverlapErr π_b (μ_hat ω) μ₀ + 2 * L * D) + ε ^ 2) := by
                  linarith
          · have hno_full : ∀ k : Fin (m + 1), ¬ 0 < π_b (ω k).1 := by
              intro k hk
              by_cases hki : k = i
              · subst hki; rw [hωi, hno] at hk; exact lt_irrefl 0 hk
              · rcases Fin.exists_succAbove_eq hki with ⟨j, rfl⟩
                rw [show ω (i.succAbove j) = ω_r j from he_apply_succ ω_r j] at hk
                exact hov_r ⟨j, hk⟩
            have hemp : {k : Fin (m + 1) | 0 < π_b (ω k).1} = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hno_full k hk
            have hlp0 : lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i = 0 := by
              rw [lpPointwiseLower_def, hemp, Set.image_empty, Real.sSup_empty]
            have hmem_empty : ω_r ∈ emptyEv := fun j hj ↦ hov_r ⟨j, hj⟩
            have hM_sq : mcShaneLower π_b μ₀ L ω_i.1 ^ 2 ≤ M_err ^ 2 := by
              have h1 := hMi_err hno
              nlinarith [abs_nonneg (mcShaneLower π_b μ₀ L ω_i.1),
                sq_abs (mcShaneLower π_b μ₀ L ω_i.1)]
            have hind1 : emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r = 1 :=
              Set.indicator_of_mem hmem_empty _
            dsimp only [rhs_fn]
            rw [hind1, mul_one]
            have hsq_p : 0 ≤ 2 * supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 :=
              mul_nonneg zero_le_two (sq_nonneg _)
            have hnn_p : 0 ≤ 8 * L ^ 2 * nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D :=
              mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L)) (nnOverlapDistSq_nonneg _ _ _ _)
            have heps_p : 0 ≤ 2 * ε * (supOverlapErr π_b (μ_hat ω) μ₀ + 2 * L * D) + ε ^ 2 := by
              have : 0 ≤ supOverlapErr π_b (μ_hat ω) μ₀ + 2 * L * D :=
                add_nonneg hsup_nn (mul_nonneg (mul_nonneg zero_le_two hL) hD_nonneg)
              nlinarith [hε_pos.le]
            calc (delta ω) ^ 2
                ≤ (0 - mcShaneLower π_b μ₀ L ω_i.1) ^ 2 := by rwa [← hlp0]
              _ = mcShaneLower π_b μ₀ L ω_i.1 ^ 2 := by ring
              _ ≤ M_err ^ 2 := hM_sq
              _ ≤ 2 * supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 +
                    8 * L ^ 2 * nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D + M_err ^ 2 +
                    (2 * ε * (supOverlapErr π_b (μ_hat ω) μ₀ + 2 * L * D) + ε ^ 2) := by
                  linarith
        have hint_mono := integral_mono_ae hdel2_r_int hrhs_int hpt_ae
        have hind_int_val :
            ∫ ω_r : Fin m → 𝒳 × Bool × ℝ,
              M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r ∂P_pi_m ≤
            M_err ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
          rw [integral_const_mul, integral_indicator hempty_meas, setIntegral_const,
            smul_eq_mul, mul_one]
          exact mul_le_mul_of_nonneg_left hP_empty_real (sq_nonneg _)
        have hrhs_eval : ∫ ω_r, rhs_fn ω_r ∂P_pi_m =
            2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
              8 * L ^ 2 * ∫ ω_r, nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D ∂P_pi_m +
              ∫ ω_r, M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r ∂P_pi_m +
              (2 * ε * (∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ∂P_pi_m +
                2 * L * D) + ε ^ 2) := by
          dsimp only [rhs_fn]
          have h1 : Integrable (fun ω_r ↦ 2 * supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2)
              P_pi_m := hsup2_r_int.const_mul 2
          have h2 : Integrable (fun ω_r ↦ 8 * L ^ 2 *
              nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D) P_pi_m :=
            hnn_int_obs.const_mul _
          have h3 : Integrable (fun ω_r ↦ M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r)
              P_pi_m := ((integrable_const (1 : ℝ)).indicator hempty_meas).const_mul _
          have h4 : Integrable (fun ω_r ↦
              2 * ε * (supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ + 2 * L * D) + ε ^ 2)
              P_pi_m := ((hsup_r_int.add (integrable_const _)).const_mul _).add
            (integrable_const _)
          have h12 : Integrable (fun ω_r ↦
              2 * supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 +
                8 * L ^ 2 * nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D) P_pi_m := h1.add h2
          have h123 : Integrable (fun ω_r ↦
              2 * supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 +
                8 * L ^ 2 * nnOverlapDistSq π_b (fun j ↦ (ω_r j).1) y D +
                M_err ^ 2 * emptyEv.indicator (fun _ ↦ (1 : ℝ)) ω_r) P_pi_m := h12.add h3
          have h4a : Integrable (fun ω_r ↦
              2 * ε * (supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ + 2 * L * D)) P_pi_m :=
            (hsup_r_int.add (integrable_const _)).const_mul _
          rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
            integral_const_mul, integral_const_mul, integral_add h4a (integrable_const _),
            integral_const_mul, integral_const_mul, integral_add hsup_r_int (integrable_const _),
            integral_const (2 * L * D), integral_const (ε ^ 2)]
          simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        calc ∫ ω_r, (delta (e_i (ω_i, ω_r))) ^ 2 ∂P_pi_m
            ≤ ∫ ω_r, rhs_fn ω_r ∂P_pi_m := hint_mono
          _ = _ := hrhs_eval
          _ ≤ 2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
                8 * L ^ 2 * (2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
                  D ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) +
                M_err ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m +
                (2 * ε * (∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ∂P_pi_m +
                  2 * L * D) + ε ^ 2) := by
                gcongr
          _ = _ := by ring
      let C_eps : ℝ := ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ∂P_pi_m +
        2 * L * D
      have htend_eps : Tendsto (fun ε : ℝ ↦
          2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
            16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
            (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m +
            (2 * ε * C_eps + ε ^ 2)) (𝓝[>] 0)
          (𝓝 (2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
            16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
            (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m +
            (2 * 0 * C_eps + 0 ^ 2))) :=
        ((tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_id).mul
          tendsto_const_nhds |>.add (tendsto_id.pow 2))).mono_left nhdsWithin_le_nhds)
      have hres := ge_of_tendsto htend_eps (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)
      simpa only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] using hres
    · have he_apply_i (ω_r : Fin m → 𝒳 × Bool × ℝ) : (e_i (ω_i, ω_r) i) = ω_i := by
        simp [e_i]
      have hzero_sq : ∀ ω_r : Fin m → 𝒳 × Bool × ℝ, delta (e_i (ω_i, ω_r)) ^ 2 = 0 := fun ω_r ↦ by
        rw [hdelta_eq (e_i (ω_i, ω_r)), he_apply_i, noOverlapInd_of_ne_zero hno, mul_zero,
          sq, mul_zero]
      simp_rw [hzero_sq, integral_zero]
      have h1 : 0 ≤ 2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m :=
        mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _)
      have h2 : 0 ≤ 16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) := by
        have ha_pos : 0 < α * unitBallVol d * b * (m : ℝ) := by
          have := unitBallVol_pos d
          positivity
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
          (Real.rpow_nonneg ha_pos.le _)
      have h3 : 0 ≤ (8 * L ^ 2 * D ^ 2 + M_err ^ 2) *
          (1 - α * unitBallVol d * b * r₀ ^ d) ^ m :=
        mul_nonneg (by positivity) (pow_nonneg hcone_r₀.2 m)
      linarith
  have houter_int1 : Integrable (fun ω_i : 𝒳 × Bool × ℝ ↦
      ∫ ω_r : Fin m → 𝒳 × Bool × ℝ, (delta (e_i (ω_i, ω_r))) ^ 2 ∂P_pi_m) P_obs :=
    hdelta_prod_int.integral_prod_left
  have houter_int2 : Integrable (fun ω_i : 𝒳 × Bool × ℝ ↦
      2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
        16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
        (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) P_obs :=
    (((hsup_prod_sq_int.integral_prod_left.const_mul 2).add (integrable_const _)).add
      (integrable_const _))
  have hint_outer := integral_mono_ae houter_int1 houter_int2 hinner
  have hleft_eq : ∫ ω_i, ∫ ω_r, (delta (e_i (ω_i, ω_r))) ^ 2 ∂P_pi_m ∂P_obs =
      ∫ ω, (delta ω) ^ 2 ∂P_pi := by
    rw [← integral_prod _ hdelta_prod_int, ← hpi_delta]
  have hright_sup : ∫ ω_i, ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2
        ∂P_pi_m ∂P_obs =
      ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi := by
    rw [← integral_prod _ hsup_prod_sq_int]
    exact he_mp.integral_comp' fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀ ^ 2
  rw [hleft_eq] at hint_outer
  have hsup_mul_int : Integrable (fun ω_i : 𝒳 × Bool × ℝ ↦
      2 * ∫ ω_r : Fin m → 𝒳 × Bool × ℝ,
        supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m) P_obs :=
    hsup_prod_sq_int.integral_prod_left.const_mul 2
  have hconst_int : Integrable (fun _ : 𝒳 × Bool × ℝ ↦
      16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
        (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) P_obs :=
    integrable_const _
  calc ∫ ω, (delta ω) ^ 2 ∂P_pi
      ≤ ∫ ω_i, (2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
          16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
          (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) ∂P_obs :=
        hint_outer
    _ = ∫ ω_i, (2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m +
          (16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
            (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m))
          ∂P_obs := integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    _ = (∫ ω_i, 2 * ∫ ω_r, supOverlapErr π_b (μ_hat (e_i (ω_i, ω_r))) μ₀ ^ 2 ∂P_pi_m ∂P_obs) +
          (16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
            (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) := by
        rw [integral_add hsup_mul_int hconst_int, integral_const]
        simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        rfl
    _ = 2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi +
          16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
          (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
        rw [integral_const_mul, hright_sup]
        ring

end EnvelopeAndCoordBound

end

end Papers.arxiv_2305_11812
