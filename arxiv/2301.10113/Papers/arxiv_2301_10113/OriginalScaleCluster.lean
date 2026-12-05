module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.OriginalScaleApproximation

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Original-Scale Cluster Convergence (Sections 4 and 6, Theorem 3)

Formalizes Theorem 3 of Mads Stehr and Anders Rønn-Nielsen,
*Extremes of regularly varying stochastic volatility fields* (`arXiv:2301.10113v1`), under standard
Lean axioms: for pairwise disjoint subsets `B_n^{(1)}, …, B_n^{(G)} ⊆ D_n` satisfying Assumption 3
(`IsClusterBoxGeometry`) with asymptotic volume fractions `b_1, …, b_G ≥ 0`, the joint vector of
original-scale box-cluster counts `(L_n(B_n^{(1)}), …, L_n(B_n^{(G)}))` and proximity-cluster counts
`(\tilde L_n(B_n^{(1)}), …, \tilde L_n(B_n^{(G)}))` converge conditionally (for `fieldLaw P Y`-a.e.
`y`) and unconditionally (when `Y` is ergodic) to independent Poisson random variables with
parameters `b_g · x^(-α) · η(y)` (respectively `b_g · x^(-α) · η`).

## Main declarations
* `thm_originalScale_box`: Conditional joint Poisson limit for original-scale box-cluster counts.
* `thm_originalScale_prox`: Conditional joint Poisson limit for original-scale proximity-cluster
  counts.
* `thm_originalScale_box_ergodic`: Unconditional ergodic specialization for box-cluster counts.
* `thm_originalScale_prox_ergodic`: Unconditional ergodic specialization for proximity-cluster
  counts.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 4. Theorem 3 (`thm:originalscale`): Original-Scale Cluster Convergence -/

section Theorem3

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {P : Measure Ω}
  [IsProbabilityMeasure P] {C : Set (Fin d → ℝ)} {c k x_seq : ℕ → Fin d → ℝ}
  {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
  {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
  {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus a : ℕ → ℝ}

omit [NeZero d] in
private lemma probabilityMeasure_map_fieldMap_eq' {α' : Type*} [MeasurableSpace α']
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R)
    {g : ((Fin d → ℤ) → ℝ) → α'} (hg : Measurable g) :
    let _ := hR.isProbabilityMeasure_fieldLaw
    ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (fun ω ↦ g (fieldMap R ω)) =
      ProbabilityMeasure.map (⟨fieldLaw P R, hR.isProbabilityMeasure_fieldLaw⟩ :
        ProbabilityMeasure ((Fin d → ℤ) → ℝ)) g := by
  have := hR.isProbabilityMeasure_fieldLaw
  apply ProbabilityMeasure.toMeasure_injective
  change P.map (fun ω ↦ g (fieldMap R ω)) = (fieldLaw P R).map g
  rw [fieldLaw_def, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hR.aemeasurable_fieldMap]
  rfl

/-- **Sections 4 & 6, Theorem 3 (`\label{thm:originalscale}`, first part)**: for `fieldLaw P Y`-a.e.
realization `y` and every `x > 0`, the conditional vector of original-scale box-cluster counts
`(L_n(B_n^{(1)}), …, L_n(B_n^{(G)}))` converges in distribution to independent Poisson random
variables with parameters `b_g · x^(-α) · η(y)`. -/
theorem thm_originalScale_box (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {G : ℕ} {B : Fin G → ℕ → Finset (Fin d → ℤ)} {b : Fin G → ℝ}
    (hB_geom : ∀ g, IsClusterBoxGeometry c (fun n ↦ scaledLatticeFinset (c n) C) (B g) (b g))
    (hB_disj : ∀ n, Pairwise fun g₁ g₂ ↦ Disjoint (B g₁ n) (B g₂ n)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
          (fun ω (g : Fin G) ↦ boxClusterCount (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
            (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
            (B g n)) : ProbabilityMeasure (Fin G → ℕ))) atTop
        (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
          (Real.toNNReal (b g * x ^ (-α) * etaLimit P Y lo α Θt y))), inferInstance⟩) := by
  let D (n : ℕ) := scaledLatticeFinset (c n) C
  let t (n : ℕ) (l : Fin d) := Nat.floor (c n l / k n l)
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox' hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  have hη_nn := etaLimit_nonneg_ae (h.shift N) hgeomC hlo (ha.comp (tendsto_add_atTop_nat N))
  have hcl := thm_clusterConvergence_box hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top hk_o
    hx_seq hlo h ha
  have htail := ae_smallDensity_exceedance_bound hCb hCint hCfr hc_mono hc_top hk_top hk_o
    hx_seq h ha
  have hc_pos_ev :=
    eventually_all.mpr fun l ↦ (tendstoCoordAtTop_iff.mp hc_top l).eventually_gt_atTop 0
  have ht_pos_ev : ∀ᶠ n in atTop, ∀ l, 0 < t n l :=
    (eventually_add_atTop_nat_iff N).mp (Eventually.of_forall fun n l ↦
      (isBoxApproxGeometry_iff.mp hgeomC).2.1 n l)
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).mp hCb
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := by positivity
  have hBg (g : Fin G) := isClusterBoxGeometry_iff.mp (hB_geom g)
  filter_upwards [hη_nn, hcl, htail] with y hηy hy_cl hy_tail x hx
  let rate : ℝ := x ^ (-α) * etaLimit P Y lo α Θt y
  have hrate_nn : 0 ≤ rate := mul_nonneg (Real.rpow_nonneg hx.le _) hηy
  let Λ : Measure (Fin d → ℝ) := Real.toNNReal rate • (volume : Measure (Fin d → ℝ)).restrict C
  let Φ (n : ℕ) (ω : Ω) := exceedanceSet (D n) (fun v ↦ y v * Z v ω) (a n * x)
  let L_n (n : ℕ) (ω : Ω) (g : Fin G) : ℕ := boxClusterCount (t n) (x_seq n) (Φ n ω) (B g n)
  have hL_aem (n : ℕ) : AEMeasurable (L_n n) P :=
    ((Measurable.of_eval fun g ↦ measurable_comp_exceedanceSet (D := D n)
      (X := fun v (z : (Fin d → ℤ) → ℝ) ↦ y v * z v) (fun v _ ↦
      measurable_const.mul (measurable_pi_apply v)) (a n * x)
      (fun Ψ ↦ boxClusterCount (t n) (x_seq n) Ψ (B g n))).comp_aemeasurable
      h.stationary_Z.aemeasurable_fieldMap).congr (ae_of_all _ fun ω ↦ by
        funext g; simp only [Function.comp_apply, L_n, Φ, fieldMap_apply])
  let μLim : ProbabilityMeasure (Fin G → ℕ) :=
    ⟨Measure.pi (fun g ↦ poissonMeasure (Real.toNNReal (b g * rate))), inferInstance⟩
  have hμLim_eq : (⟨Measure.pi (fun g ↦ poissonMeasure
      (Real.toNNReal (b g * x ^ (-α) * etaLimit P Y lo α Θt y))), inferInstance⟩ :
      ProbabilityMeasure (Fin G → ℕ)) = μLim := by
    apply ProbabilityMeasure.toMeasure_injective; change Measure.pi _ = Measure.pi _
    congr 1; funext g; dsimp only [rate]; rw [mul_assoc]
  rw [hμLim_eq, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  rw [Metric.tendsto_nhds]; intro ε hε
  let Mf : ℝ := ‖f‖ + 1; have hMf : 0 < Mf := by positivity
  let ε₁ : ℝ := ε / (6 * Mf * ((G : ℝ) + 1)); have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, htail_δ⟩ := hy_tail x hx ε₁ hε₁
  let Bsum : ℝ := ∑ g : Fin G, b g
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun g _ ↦ (hBg g).2.1
  let η : ℝ := min (min (1 / 2) (δ / (3 * (Bsum + 1)))) (ε / (6 * Mf * (rate + 1) * (Bsum + 1)))
  have hη_pos : 0 < η := by positivity
  have hη_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_δ : η ≤ δ / (3 * (Bsum + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hη_ε : η ≤ ε / (6 * Mf * (rate + 1) * (Bsum + 1)) := min_le_right _ _
  have hm_ev : ∀ᶠ m : ℕ in atTop, 0 < m ∧ ∀ g : Fin G, 0 < b g →
      ENNReal.ofReal ((1 - η) * (b g * (m : ℝ))) <
        Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) m (B g n)).card : ℝ≥0∞)) atTop ∧
      Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) m (B g n)).card : ℝ≥0∞)) atTop <
        ENNReal.ofReal ((1 + η) * (b g * (m : ℝ))) := by
    refine (eventually_gt_atTop 0).and (eventually_all.mpr fun g ↦ ?_)
    by_cases hbg : 0 < b g
    · rcases (hBg g).2.2.2 hbg with ⟨hin, hout⟩
      have h1m : ENNReal.ofReal (1 - η) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
      have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + η) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      filter_upwards [eventually_gt_atTop 0, hin.eventually (Ioi_mem_nhds h1m),
        hout.eventually (Iio_mem_nhds h1p)] with m hm hlo hhi _
      have hden0 : ENNReal.ofReal (b g * (m : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos hbg (Nat.cast_pos.mpr hm))).ne'
      rw [ENNReal.ofReal_mul (p := 1 - η) (by linarith),
        ENNReal.ofReal_mul (p := 1 + η) (by linarith)]
      exact ⟨(ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl ENNReal.ofReal_ne_top)).mp hlo,
        (ENNReal.div_lt_iff (Or.inl hden0) (Or.inl ENNReal.ofReal_ne_top)).mp hhi⟩
    · exact Eventually.of_forall fun _ hpos ↦ (hbg hpos).elim
  obtain ⟨m, hm, hm_bds⟩ := hm_ev.exists
  have hmpos : (0 : ℝ) < (m : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  let Mz : ℤ := ⌈R * (m : ℝ) ^ ((d : ℝ)⁻¹)⌉ + 1
  let Z_m : Finset (Fin d → ℤ) := Finset.Icc (fun _ ↦ -Mz) (fun _ ↦ Mz)
  have hmem_Zm (z : Fin d → ℤ) (hne : (clusterUnitBox m z ∩ C).Nonempty) : z ∈ Z_m := by
    obtain ⟨u, huz, huC⟩ := hne
    have hub := (Metric.mem_ball.trans (dist_pi_lt_iff hR_pos)).mp
      (Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ huC))
    refine Finset.mem_Icc.mpr ⟨fun l ↦ ?_, fun l ↦ ?_⟩
    · have hyl : |u l| < R := by simpa [Real.dist_eq] using hub l
      have hlt := (lt_div_iff₀ hmpos).mp
        ((neg_lt_of_abs_lt hyl).trans (mem_clusterUnitBox_iff.mp huz l).2)
      have : (-Mz : ℝ) < (z l : ℝ) := by
        dsimp [Mz]; push_cast; linarith [Int.le_ceil (R * (m : ℝ) ^ ((d : ℝ)⁻¹))]
      exact_mod_cast this.le
    · have hyl : |u l| < R := by simpa [Real.dist_eq] using hub l
      have hlt := (div_lt_iff₀ hmpos).mp
        ((mem_clusterUnitBox_iff.mp huz l).1.trans_lt (lt_of_abs_lt hyl))
      have : (z l : ℝ) < (Mz : ℝ) := by
        dsimp [Mz]; push_cast; linarith [Int.le_ceil (R * (m : ℝ) ^ ((d : ℝ)⁻¹))]
      exact_mod_cast this.le
  have hc1_ev : ∀ᶠ n in atTop, ∀ l, 1 ≤ clusterSideLength (c n) m l := eventually_all.mpr fun l ↦
    ((tendstoCoordAtTop_iff.mp hc_top l).eventually_ge_atTop ((m : ℝ) ^ ((d : ℝ)⁻¹))).mono
      fun n hn ↦ by rw [clusterSideLength_def, one_le_div hmpos]; exact hn
  have hfull_ev : ∀ᶠ n in atTop, ∀ z ∈ Z_m,
      clusterBox (c n) m z ⊆ D n → volume.real (clusterUnitBox m z ∩ C) = 1 / (m : ℝ) :=
    (eventually_all_finset Z_m).mpr fun z _ ↦ by
      by_cases hvol : volume.real (clusterUnitBox m z ∩ C) = 1 / (m : ℝ)
      · exact Eventually.of_forall fun _ _ ↦ hvol
      · have hle : volume.real (clusterUnitBox m z ∩ C) ≤ 1 / (m : ℝ) := by
          rw [← volume_real_clusterUnitBox hm z]
          exact measureReal_mono Set.inter_subset_left
            (by rw [volume_clusterUnitBox hm z]; exact ENNReal.ofReal_ne_top)
        exact (eventually_not_clusterBox_subset_of_volume_inter_lt hCb hCfr hc_top hm z
          (lt_of_le_of_ne hle hvol)).mono fun _ hnot hsub ↦ (hnot hsub).elim
  have hcard_box_ev : ∀ᶠ n in atTop, ∀ g : Fin G, 0 < b g →
      (1 - η) * (b g * (m : ℝ)) < ((clusterInnerBoxes (c n) m (B g n)).card : ℝ) ∧
        ((clusterInnerBoxes (c n) m (B g n)).card : ℝ) < (1 + η) * (b g * (m : ℝ)) :=
    eventually_all.mpr fun g ↦ by
      by_cases hbg : 0 < b g
      · filter_upwards [eventually_lt_of_lt_liminf (hm_bds g hbg).1,
          eventually_lt_of_limsup_lt (hm_bds g hbg).2] with n hnlo hnhi _
        have hin_le : ((clusterInnerBoxes (c n) m (B g n)).card : ℝ≥0∞) ≤
            ((clusterOuterBoxes (c n) m (B g n)).card : ℝ≥0∞) :=
          Nat.cast_le.mpr (Finset.card_le_card (clusterInnerBoxes_subset_clusterOuterBoxes _ _ _))
        rw [← ENNReal.ofReal_natCast] at hnlo
        have hlo' : (1 - η) * (b g * (m : ℝ)) < ((clusterInnerBoxes (c n) m (B g n)).card : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by
            by_contra h0; push Not at h0
            have h0' : ((clusterInnerBoxes (c n) m (B g n)).card : ℝ) = 0 :=
              le_antisymm h0 (Nat.cast_nonneg _)
            rw [h0', ENNReal.ofReal_zero] at hnlo; exact not_lt_bot hnlo)).mp hnlo
        have hlt := hin_le.trans_lt hnhi; rw [← ENNReal.ofReal_natCast] at hlt
        exact ⟨hlo', (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt⟩
      · exact Eventually.of_forall fun _ hpos ↦ (hbg hpos).elim
  let S_raw (n : ℕ) (g : Fin G) : Finset (Fin d → ℤ) :=
    if b g = 0 then ∅ else clusterInnerBoxes (c n) m (B g n)
  let E_rem (g : Fin G) (n : ℕ) : Finset (Fin d → ℤ) :=
    B g n \ (S_raw n g).biUnion (clusterBox (c n) m)
  have hE_rem_prob (g : Fin G) : ∀ᶠ n in atTop, P.real {ω | (Φ n ω ∩ E_rem g n).Nonempty} < ε₁ := by
    have hbg_le : b g ≤ Bsum := Finset.single_le_sum (fun j _ ↦ (hBg j).2.1) (Finset.mem_univ g)
    have h3η : (2 * b g + 1) * η < δ := by
      calc (2 * b g + 1) * η < 3 * (Bsum + 1) * η :=
            mul_lt_mul_of_pos_right (by linarith) hη_pos
        _ ≤ 3 * (Bsum + 1) * (δ / (3 * (Bsum + 1))) :=
            mul_le_mul_of_nonneg_left hη_δ (by positivity)
        _ = δ := by field_simp
    exact htail_δ (E_rem g) (fun n ↦ Finset.sdiff_subset.trans ((hBg g).1 n))
      (eventually_clusterBox_rem_density_lt hCb hCfr hCvol hc_top (hB_geom g) hm hη_pos hη_half
        hδ h3η (hcard_box_ev.mono fun _ hn hpos ↦ (hn g hpos).1))
  let E_bdry (n : ℕ) : Finset (Fin d → ℤ) :=
    Z_m.biUnion fun z ↦ D n ∩ (outerApprox (t n) (x_seq n) (clusterBox (c n) m z) \
      innerApprox (t n) (x_seq n) (clusterBox (c n) m z))
  have hE_bdry_prob : ∀ᶠ n in atTop, P.real {ω | (Φ n ω ∩ E_bdry n).Nonempty} < ε₁ :=
    htail_δ E_bdry (fun _ ↦ Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
      (eventually_clusterBox_bdry_density_lt hCb hCfr hCvol hc_top hk_top
        (fun n l ↦ (isBoxApproxGeometry_iff.mp hgeomC).2.1 n l) hm Z_m hδ)
  let Φ_m (μ : LocallyFiniteMeasure (Fin d → ℝ)) (z : Z_m) : ℝ :=
    (μ : Measure (Fin d → ℝ)).real (clusterUnitBox m z.1)
  have hΦ_meas : Measurable Φ_m := Measurable.of_eval fun (z : Z_m) ↦
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (measurableSet_clusterUnitBox m z.1)).comp
        LocallyFiniteMeasure.measurable_toMeasure)
  have hvec_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
    (hy_cl x hx) hΦ_meas (ae_continuousAt_eval_clusterUnitBox Z_m)
  let ValidTuple := {S : Fin G → Finset Z_m //
    (Pairwise fun g₁ g₂ ↦ Disjoint (S g₁) (S g₂)) ∧
      ∀ g, ∀ z ∈ S g, volume.real (clusterUnitBox (d := d) m z.1 ∩ C) = 1 / (m : ℝ)}
  have hunif_lim : ∀ᶠ n in atTop, ∀ S : ValidTuple,
      |∫ ω, natExtend f (fun g ↦ ∑ z ∈ S.1 g,
          (boxClusterMeasure (t n) (x_seq n) (Φ n ω) (c n) : Measure (Fin d → ℝ)).real
            (clusterUnitBox m z.1)) ∂P -
        ∫ n', f n' ∂(Measure.pi fun g ↦ poissonMeasure
          (Real.toNNReal (((S.1 g).card : ℝ) / (m : ℝ) * rate)))| < ε / 3 :=
    eventually_all.mpr fun S ↦ by
      let hS : (Z_m → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun v ↦ natExtend f (fun g ↦ ∑ z ∈ S.1 g, v z),
          (natExtend f).continuous.comp (continuous_pi fun g ↦
            continuous_finsetSum (S.1 g) fun z _ ↦ continuous_apply z)⟩
        (2 * ‖f‖) fun v w ↦ (dist_le_norm_add_norm _ _).trans (by
          have hv := ((natExtend f).norm_coe_le_norm (fun g ↦ ∑ z ∈ S.1 g, v z)).trans
            (norm_natExtend_le f)
          have hw := ((natExtend f).norm_coe_le_norm (fun g ↦ ∑ z ∈ S.1 g, w z)).trans
            (norm_natExtend_le f)
          dsimp only [ContinuousMap.coe_mk]; linarith)
      have hlim_S := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hvec_lim) hS
      have hLHS_S (n : ℕ) :
          ∫ v, hS v ∂(((ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
            (fun ω ↦ boxClusterMeasure (t n) (x_seq n) (Φ n ω) (c n))).map Φ_m :
              ProbabilityMeasure (Z_m → ℝ)) : Measure (Z_m → ℝ)) =
          ∫ ω, natExtend f (fun g ↦ ∑ z ∈ S.1 g,
            (boxClusterMeasure (t n) (x_seq n) (Φ n ω) (c n) : Measure (Fin d → ℝ)).real
              (clusterUnitBox m z.1)) ∂P := by
        have hξ_aem : AEMeasurable (fun ω ↦ boxClusterMeasure (t n) (x_seq n) (Φ n ω) (c n)) P :=
          ((measurable_boxClusterMeasure (t n) (x_seq n) (D := D n)
            (X := fun v (z : (Fin d → ℤ) → ℝ) ↦ y v * z v)
            (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) (a n * x)
              (c n)).comp_aemeasurable
            h.stationary_Z.aemeasurable_fieldMap).congr (ae_of_all _ fun ω ↦ by
              simp only [Function.comp_apply, Φ, fieldMap_apply])
        change ∫ v, hS v ∂((P.map _).map Φ_m) = _
        rw [integral_map hΦ_meas.aemeasurable hS.continuous.aestronglyMeasurable]
        exact integral_map hξ_aem (hS.continuous.measurable.comp hΦ_meas).aestronglyMeasurable
      have hRHS_S :
          ∫ v, hS v ∂((Λ.poissonLocallyFiniteLaw.map Φ_m : ProbabilityMeasure (Z_m → ℝ)) :
            Measure (Z_m → ℝ)) =
          ∫ n', f n' ∂(Measure.pi fun g ↦ poissonMeasure
            (Real.toNNReal (((S.1 g).card : ℝ) / (m : ℝ) * rate))) := by
        change ∫ v, hS v ∂((Λ.poissonLocallyFiniteLaw : Measure _).map Φ_m) = _
        rw [integral_map hΦ_meas.aemeasurable hS.continuous.aestronglyMeasurable]
        exact integral_natExtend_poissonLocallyFiniteLaw hm S.2.1 S.2.2 f
      have hlim_S' : Tendsto (fun n ↦ ∫ ω, natExtend f (fun g ↦ ∑ z ∈ S.1 g,
          (boxClusterMeasure (t n) (x_seq n) (Φ n ω) (c n) : Measure (Fin d → ℝ)).real
            (clusterUnitBox m z.1)) ∂P) atTop
          (𝓝 (∫ n', f n' ∂(Measure.pi fun g ↦ poissonMeasure
            (Real.toNNReal (((S.1 g).card : ℝ) / (m : ℝ) * rate))))) := by
        rw [← hRHS_S]
        exact hlim_S.congr hLHS_S
      exact (Metric.tendsto_nhds.mp hlim_S' (ε / 3) (by positivity)).mono fun _ hn ↦ by
        simpa only [Real.dist_eq] using hn
  filter_upwards [hc_pos_ev, ht_pos_ev, hc1_ev, hfull_ev, hcard_box_ev,
    eventually_all.mpr hE_rem_prob, hE_bdry_prob, hunif_lim]
    with n hcn htn hc1 hfull hcb hE_rem_n hE_bdry_n hunif_n
  have hS_sub_Zm (g : Fin G) (z : Fin d → ℤ) (hz : z ∈ S_raw n g) : z ∈ Z_m := by
    by_cases hbg0 : b g = 0
    · simp only [S_raw, hbg0, ↓reduceIte, Finset.notMem_empty] at hz
    · simp only [S_raw, hbg0, ↓reduceIte] at hz
      obtain ⟨u, hu⟩ := clusterBox_nonempty hc1 z
      refine hmem_Zm z ⟨rescaledPoint (c n) u, ?_, (mem_scaledLatticeFinset_iff_rescaledPoint
        (fun l ↦ (hcn l).ne') hCb).mp ((hBg g).1 n ((mem_clusterInnerBoxes_iff hc1).mp hz hu))⟩
      rw [← mem_scaledLatticeFinset_iff_rescaledPoint (fun l ↦ (hcn l).ne')
        (isBounded_clusterUnitBox m z), scaledLatticeFinset_clusterUnitBox hcn hm z]; exact hu
  let emb (g : Fin G) : ↥(S_raw n g) ↪ Z_m :=
    ⟨fun z ↦ ⟨z.1, hS_sub_Zm g z.1 z.2⟩,
      fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : Z_m → Fin d → ℤ) hEq)⟩
  let S_n : ValidTuple :=
    ⟨fun g ↦ (S_raw n g).attach.map (emb g),
      ⟨fun g₁ g₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        rcases Finset.mem_map.mp hz₁ with ⟨⟨z₁, hz₁m⟩, _, hEq₁⟩
        rcases Finset.mem_map.mp hz₂ with ⟨⟨z₂, hz₂m⟩, _, hEq₂⟩
        have hzv : z₁ = z₂ := (congrArg Subtype.val hEq₁).trans (congrArg Subtype.val hEq₂).symm
        by_cases hb₁ : b g₁ = 0
        · simp only [S_raw, hb₁, ↓reduceIte, Finset.notMem_empty] at hz₁m
        · by_cases hb₂ : b g₂ = 0
          · simp only [S_raw, hb₂, ↓reduceIte, Finset.notMem_empty] at hz₂m
          · simp only [S_raw, hb₁, hb₂, ↓reduceIte] at hz₁m hz₂m
            obtain ⟨u, hu⟩ := clusterBox_nonempty hc1 z₁
            exact Finset.disjoint_left.mp (hB_disj n hne)
              ((mem_clusterInnerBoxes_iff hc1).mp hz₁m hu)
              ((mem_clusterInnerBoxes_iff hc1).mp hz₂m (hzv ▸ hu)),
       fun g z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨⟨z₁, hz₁m⟩, _, hEq⟩
        have hzv : z₁ = z.1 := congrArg Subtype.val hEq
        by_cases hbg0 : b g = 0
        · simp only [S_raw, hbg0, ↓reduceIte, Finset.notMem_empty] at hz₁m
        · simp only [S_raw, hbg0, ↓reduceIte] at hz₁m
          exact hfull z.1 z.2 (hzv ▸ ((mem_clusterInnerBoxes_iff hc1).mp hz₁m).trans
            ((hBg g).1 n))⟩⟩
  have hS_n_card (g : Fin G) : (S_n.1 g).card = (S_raw n g).card := by
    dsimp only [S_n]
    rw [Finset.card_map, Finset.card_attach]
  have hS_n_sum (g : Fin G) (F : (Fin d → ℤ) → ℝ) :
      ∑ z ∈ S_n.1 g, F z.1 = ∑ z ∈ S_raw n g, F z := by
    dsimp only [S_n, emb]
    rw [Finset.sum_map]
    exact Finset.sum_attach (S_raw n g) F
  rw [Real.dist_eq, show ∫ n', f n' ∂((ProbabilityMeasure.map (⟨P,
    inferInstance⟩ : ProbabilityMeasure Ω)
      (L_n n) : ProbabilityMeasure (Fin G → ℕ)) : Measure (Fin G → ℕ)) = ∫ ω, f (L_n n ω) ∂P from
    integral_map (hL_aem n) f.continuous.aestronglyMeasurable]
  let ξ_n (ω : Ω) := boxClusterMeasure (t n) (x_seq n) (Φ n ω) (c n)
  let I₁ : ℝ := ∫ ω, f (L_n n ω) ∂P
  let I₂ : ℝ := ∫ ω, natExtend f (fun g ↦ ∑ z ∈ S_n.1 g,
      (ξ_n ω : Measure (Fin d → ℝ)).real (clusterUnitBox m z.1)) ∂P
  let I₃ : ℝ := ∫ n', f n' ∂(Measure.pi fun g ↦ poissonMeasure
      (Real.toNNReal (((S_n.1 g).card : ℝ) / (m : ℝ) * rate)))
  let I₄ : ℝ := ∫ n', f n' ∂(μLim : Measure (Fin G → ℕ))
  have h12 : |I₁ - I₂| < ε / 3 := by
    let g₁ (ω : Ω) : ℝ := f (L_n n ω)
    let g₂ (ω : Ω) : ℝ := natExtend f (fun g ↦ ∑ z ∈ S_n.1 g,
      (ξ_n ω : Measure (Fin d → ℝ)).real (clusterUnitBox m z.1))
    have hg₁_int : Integrable g₁ P :=
      Integrable.of_bound
        (f.continuous.measurable.comp_aemeasurable (hL_aem n)).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
    have hξ_aem : AEMeasurable ξ_n P :=
      ((measurable_boxClusterMeasure (t n) (x_seq n) (D := D n)
        (X := fun v (z : (Fin d → ℤ) → ℝ) ↦ y v * z v)
        (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) (a n * x) (c n)).comp_aemeasurable
        h.stationary_Z.aemeasurable_fieldMap).congr (ae_of_all _ fun ω ↦ by
          simp only [Function.comp_apply, ξ_n, Φ, fieldMap_apply])
    have hg₂_int : Integrable g₂ P :=
      Integrable.of_bound (((natExtend f).continuous.measurable.comp
        (Measurable.of_eval fun g ↦ Finset.measurable_sum (S_n.1 g) fun z _ ↦
          ENNReal.measurable_toReal.comp ((Measure.measurable_coe
            (measurableSet_clusterUnitBox m z.1)).comp
            LocallyFiniteMeasure.measurable_toMeasure))).comp_aemeasurable
        hξ_aem).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun ω ↦ ((natExtend f).norm_coe_le_norm _).trans (norm_natExtend_le f))
    let Bad : Set Ω := (⋃ g : Fin G, {ω | (Φ n ω ∩ E_rem g n).Nonempty}) ∪
      {ω | (Φ n ω ∩ E_bdry n).Nonempty}
    have hBad_eq (ω : Ω) (hgood : ω ∉ Bad) : g₁ ω = g₂ ω := by
      have hcoord (g : Fin G) : (L_n n ω g : ℝ) = ∑ z ∈ S_n.1 g,
          (ξ_n ω : Measure (Fin d → ℝ)).real (clusterUnitBox m z.1) := by
        rw [hS_n_sum g fun z ↦ (ξ_n ω : Measure (Fin d → ℝ)).real (clusterUnitBox m z)]
        have hU_sub : (S_raw n g).biUnion (clusterBox (c n) m) ⊆ B g n :=
          Finset.biUnion_subset.mpr fun z hz ↦ by
            by_cases hbg0 : b g = 0
            · simp only [S_raw, hbg0, ↓reduceIte, Finset.notMem_empty] at hz
            · simp only [S_raw, hbg0, ↓reduceIte] at hz; exact (mem_clusterInnerBoxes_iff hc1).mp hz
        have hinter_eq : Φ n ω ∩ B g n = Φ n ω ∩ (S_raw n g).biUnion (clusterBox (c n) m) := by
          ext v; simp only [Finset.mem_inter]
          exact ⟨fun ⟨hvΦ, hvB⟩ ↦ ⟨hvΦ, by_contra fun hvU ↦ hgood (Or.inl (Set.mem_iUnion.mpr
            ⟨g, v, Finset.mem_inter.mpr ⟨hvΦ, Finset.mem_sdiff.mpr ⟨hvB, hvU⟩⟩⟩))⟩,
            fun ⟨hvΦ, hvU⟩ ↦ ⟨hvΦ, hU_sub hvU⟩⟩
        rw [show L_n n ω g = boxClusterCount (t n) (x_seq n) (Φ n ω)
            ((S_raw n g).biUnion (clusterBox (c n) m)) by
          dsimp only [L_n]; rw [boxClusterCount_eq_card_outerBoxIndices_inter, hinter_eq,
            ← boxClusterCount_eq_card_outerBoxIndices_inter]]
        exact boxClusterCount_biUnion_clusterBox_eq_sum htn (x_seq n)
          (exceedanceSet_subset _ _ _) hcn hm (S_raw n g) fun z hz ⟨v, hv⟩ ↦
            hgood (Or.inr ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
              Finset.mem_biUnion.mpr ⟨z, hS_sub_Zm g z hz, (Finset.mem_inter.mp hv).2⟩⟩⟩)
      dsimp only [g₁, g₂]; rw [← natExtend_natCast f (L_n n ω)]; congr 1; funext g; exact hcoord g
    have hBad_prob : P.real Bad < (G + 1 : ℝ) * ε₁ := by
      have hm1 : P Bad ≤ (∑ g : Fin G, P {ω | (Φ n ω ∩ E_rem g n).Nonempty}) +
          P {ω | (Φ n ω ∩ E_bdry n).Nonempty} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_iUnion_fintype_le _ _) _)
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne, measure_ne_top P _⟩) hm1
      rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne
        (measure_ne_top P _), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at h1
      have hsum_le : ∑ g : Fin G, P.real {ω | (Φ n ω ∩ E_rem g n).Nonempty} ≤ (G : ℝ) * ε₁ :=
        (Finset.sum_le_sum fun g _ ↦ (hE_rem_n g).le).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      change P.real Bad ≤ (∑ g : Fin G, P.real {ω | (Φ n ω ∩ E_rem g n).Nonempty}) +
        P.real {ω | (Φ n ω ∩ E_bdry n).Nonempty} at h1
      linarith [hE_bdry_n]
    have hdiff_le : |I₁ - I₂| ≤ 2 * ‖f‖ * P.real Bad := by
      change |∫ ω, g₁ ω ∂P - ∫ ω, g₂ ω ∂P| ≤ _; rw [← integral_sub hg₁_int hg₂_int]
      have hpt (ω : Ω) : ENNReal.ofReal |g₁ ω - g₂ ω| ≤
          Bad.indicator (fun _ ↦ ENNReal.ofReal (2 * ‖f‖)) ω := by
        by_cases hω : ω ∈ Bad
        · rw [Set.indicator_of_mem hω]; refine ENNReal.ofReal_le_ofReal ?_
          have hle₁ : |g₁ ω| ≤ ‖f‖ := by simpa [Real.norm_eq_abs, g₁] using f.norm_coe_le_norm _
          have hle₂ : |g₂ ω| ≤ ‖f‖ := by
            simpa [Real.norm_eq_abs, g₂] using ((natExtend f).norm_coe_le_norm _).trans
              (norm_natExtend_le f)
          linarith [abs_sub (g₁ ω) (g₂ ω)]
        · rw [hBad_eq ω hω, sub_self, abs_zero, ENNReal.ofReal_zero]; exact zero_le
      have hlint := (lintegral_mono (μ := P) hpt).trans (lintegral_indicator_const_le _ _)
      have hsub_abs : Integrable (fun ω ↦ |g₁ ω - g₂ ω|) P := (hg₁_int.sub hg₂_int).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)] at hlint
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) hlint
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * ‖f‖)] at hto
      exact abs_integral_le_integral_abs.trans hto
    calc |I₁ - I₂| ≤ 2 * ‖f‖ * P.real Bad := hdiff_le
      _ ≤ 2 * Mf * P.real Bad :=
        mul_le_mul_of_nonneg_right (by dsimp [Mf]; linarith) measureReal_nonneg
      _ < 2 * Mf * ((G + 1 : ℝ) * ε₁) := mul_lt_mul_of_pos_left hBad_prob (by positivity)
      _ = ε / 3 := by dsimp [ε₁]; field_simp; ring
  have h23 : |I₂ - I₃| < ε / 3 := hunif_n S_n
  have h34 : |I₃ - I₄| ≤ ε / 3 := by
    have htv := abs_integral_pi_poissonMeasure_sub_le
      (fun g ↦ Real.toNNReal (((S_n.1 g).card : ℝ) / (m : ℝ) * rate))
      (fun g ↦ Real.toNNReal (b g * rate)) (norm_nonneg f) (h := f)
      (fun m' ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm m')
    have hsum_bd : ∑ g : Fin G,
        |((Real.toNNReal (((S_n.1 g).card : ℝ) / (m : ℝ) * rate) : ℝ≥0) : ℝ) -
          ((Real.toNNReal (b g * rate) : ℝ≥0) : ℝ)| ≤ η * rate * Bsum := by
      calc _ = ∑ g : Fin G, |(((S_n.1 g).card : ℝ) / (m : ℝ) - b g) * rate| :=
            Finset.sum_congr rfl fun g _ ↦ by
              have hnn1 : 0 ≤ ((S_n.1 g).card : ℝ) / (m : ℝ) * rate :=
                mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hrate_nn
              have hnn2 : 0 ≤ b g * rate := mul_nonneg (hBg g).2.1 hrate_nn
              rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2, ← sub_mul]
        _ ≤ ∑ g : Fin G, η * rate * b g := Finset.sum_le_sum fun g _ ↦ by
            rw [abs_mul, abs_of_nonneg hrate_nn, hS_n_card]
            by_cases hbg0 : b g = 0
            · simp only [S_raw, hbg0, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_div,
                sub_self, abs_zero, zero_mul, mul_zero, le_rfl]
            · have hbg : 0 < b g := lt_of_le_of_ne (hBg g).2.1 (Ne.symm hbg0)
              simp only [S_raw, hbg0, ↓reduceIte]
              rcases hcb g hbg with ⟨hlo, hhi⟩
              have hdiv_lo := (lt_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith : (1 - η) * b g *
                (m : ℝ) < ((clusterInnerBoxes (c n) m (B g n)).card : ℝ))
              have hdiv_hi := (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith :
                ((clusterInnerBoxes (c n) m (B g n)).card : ℝ) < (1 + η) * b g * (m : ℝ))
              have habs : |((clusterInnerBoxes (c n) m (B g n)).card : ℝ) / (m : ℝ) - b g| ≤
                  η * b g := abs_le.mpr ⟨by linarith, by linarith⟩
              calc _ ≤ (η * b g) * rate := mul_le_mul_of_nonneg_right habs hrate_nn
                _ = η * rate * b g := by ring
        _ = η * rate * Bsum := by rw [← Finset.mul_sum]
    calc |I₃ - I₄|
        ≤ 2 * ‖f‖ * (η * rate * Bsum) :=
          htv.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      _ ≤ 2 * Mf * (η * (rate + 1) * (Bsum + 1)) := by
          have h1 : η * rate * Bsum ≤ η * (rate + 1) * (Bsum + 1) := by nlinarith
          have h2 : 0 ≤ η * (rate + 1) * (Bsum + 1) := by positivity
          have h3 : 2 * ‖f‖ ≤ 2 * Mf := by dsimp [Mf]; linarith
          nlinarith [norm_nonneg f]
      _ ≤ 2 * Mf * ((ε / (6 * Mf * (rate + 1) * (Bsum + 1))) * (rate + 1) * (Bsum + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hη_ε (by positivity)) (by positivity)) (by positivity)
      _ = ε / 3 := by field_simp; ring
  linarith [abs_sub_le I₁ I₂ I₄, abs_sub_le I₂ I₃ I₄]

/-- **Sections 4 & 6, Theorem 3 (`\label{thm:originalscale}`, second part)**: for
`fieldLaw P Y`-a.e. realization `y` and every `x > 0`, the conditional vector of original-scale
proximity-cluster counts `(\tilde L_n(B_n^{(1)}), …, \tilde L_n(B_n^{(G)}))` converges in
distribution to independent Poisson random variables with parameters `b_g · x^(-α) · η(y)`. -/
theorem thm_originalScale_prox (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {G : ℕ} {B : Fin G → ℕ → Finset (Fin d → ℤ)} {b : Fin G → ℝ}
    (hB_geom : ∀ g, IsClusterBoxGeometry c (fun n ↦ scaledLatticeFinset (c n) C) (B g) (b g))
    (hB_disj : ∀ n, Pairwise fun g₁ g₂ ↦ Disjoint (B g₁ n) (B g₂ n)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
          (fun ω (g : Fin G) ↦ proxClusterCount (fun l ↦ Nat.floor (c n l / k n l))
            (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
            (B g n)) : ProbabilityMeasure (Fin G → ℕ))) atTop
        (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
          (Real.toNNReal (b g * x ^ (-α) * etaLimit P Y lo α Θt y))), inferInstance⟩) := by
  have := h.stationary_Z.isProbabilityMeasure_fieldLaw
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox' hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  filter_upwards [thm_originalScale_box hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top hk_o
      hx_seq hlo h ha hB_geom hB_disj,
    tendsto_prob_not_noAdjacentBoxExceedance hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq h ha]
    with y hy_box hy_adj x hx
  let ξ (n : ℕ) (z : (Fin d → ℤ) → ℝ) (g : Fin G) : ℕ :=
    boxClusterCount (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
      (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))
      (B g (n + N))
  let ξ' (n : ℕ) (z : (Fin d → ℤ) → ℝ) (g : Fin G) : ℕ :=
    proxClusterCount (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
      (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))
      (B g (n + N))
  have hξ_meas (n : ℕ) : Measurable (ξ n) := Measurable.of_eval fun g ↦
    measurable_comp_exceedanceSet (fun v _ ↦ measurable_const.mul (measurable_pi_apply v))
      (a (n + N) * x) (fun Φ ↦ boxClusterCount _ (x_seq (n + N)) Φ (B g (n + N)))
  have hξ'_meas (n : ℕ) : Measurable (ξ' n) := Measurable.of_eval fun g ↦
    measurable_comp_exceedanceSet (fun v _ ↦ measurable_const.mul (measurable_pi_apply v))
      (a (n + N) * x) (fun Φ ↦ proxClusterCount _ Φ (B g (n + N)))
  have hbox_shift : Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨fieldLaw P Z,
        h.stationary_Z.isProbabilityMeasure_fieldLaw⟩ : ProbabilityMeasure ((Fin d → ℤ) → ℝ))
        (ξ n) : ProbabilityMeasure (Fin G → ℕ))) atTop
      (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
        (Real.toNNReal (b g * x ^ (-α) * etaLimit P Y lo α Θt y))), inferInstance⟩) :=
    ((hy_box x hx).comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      have hfun : (fun ω ↦ ξ n (fieldMap Z ω)) =
          fun ω (g : Fin G) ↦ boxClusterCount (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
            (x_seq (n + N)) (exceedanceSet (scaledLatticeFinset (c (n + N)) C)
              (fun v ↦ y v * Z v ω) (a (n + N) * x)) (B g (n + N)) := by
        funext ω g; simp only [ξ, fieldMap_apply]
      dsimp only [Function.comp_apply]; rw [← hfun]
      exact probabilityMeasure_map_fieldMap_eq' h.stationary_Z (hξ_meas n)
  have hne : Tendsto (fun n ↦ (fieldLaw P Z).real {z | ξ n z ≠ ξ' n z}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hy_adj x hx).comp (tendsto_add_atTop_nat N))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hE_sub : {z | ξ n z ≠ ξ' n z} ⊆ {z : (Fin d → ℤ) → ℝ | ¬ NoAdjacentBoxExceedance
        (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))} :=
      fun z hz hno ↦ hz (funext fun g ↦
        (proxClusterCount_eq_boxClusterCount_of_noAdjacentBoxExceedance
          ((isBoxApproxGeometry_iff.mp hgeomC).2.1 n) hno (B g (n + N))).symm)
    have hE_meas := measurableSet_pred_exceedanceSet (D := scaledLatticeFinset (c (n + N)) C)
      (X := fun v (z : (Fin d → ℤ) → ℝ) ↦ y v * z v)
      (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) (a (n + N) * x)
      (fun Φ ↦ ¬ NoAdjacentBoxExceedance (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
        (x_seq (n + N)) Φ)
    dsimp only [Function.comp_apply]
    refine (measureReal_mono hE_sub (measure_ne_top _ _)).trans_eq ?_
    rw [Measure.real, Measure.real, fieldLaw_def,
      Measure.map_apply_of_aemeasurable h.stationary_Z.aemeasurable_fieldMap hE_meas]
    congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, fieldMap_apply]
  refine (tendsto_add_atTop_iff_nat N).mp
    ((tendsto_law_of_ae_ne_tendsto_zero hξ_meas hξ'_meas hbox_shift hne).congr fun n ↦ ?_)
  have hfun : (fun ω ↦ ξ' n (fieldMap Z ω)) =
      fun ω (g : Fin G) ↦ proxClusterCount (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * Z v ω) (a (n + N) * x))
        (B g (n + N)) := by funext ω g; simp only [ξ', fieldMap_apply]
  rw [← hfun]; exact (probabilityMeasure_map_fieldMap_eq' h.stationary_Z (hξ'_meas n)).symm

private lemma originalScale_ergodic_of_cond (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {G : ℕ} {b : Fin G → ℝ} (herg : IsErgodicField P Y) {x : ℝ} (hx : 0 < x)
    (cnt : ℕ → Finset (Fin d → ℤ) → Fin G → ℕ)
    (hcond : ∀ᵐ y ∂(fieldLaw P Y), ∀ x' > 0,
      Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
          (fun ω g ↦ cnt n (exceedanceSet (scaledLatticeFinset (c n) C)
            (fun v ↦ y v * Z v ω) (a n * x')) g) : ProbabilityMeasure (Fin G → ℕ))) atTop
        (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
          (Real.toNNReal (b g * x' ^ (-α) * etaLimit P Y lo α Θt y))), inferInstance⟩)) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω g ↦ cnt n (exceedanceSet (scaledLatticeFinset (c n) C)
          (fun v ↦ Y v ω * Z v ω) (a n * x)) g) : ProbabilityMeasure (Fin G → ℕ))) atTop
      (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
        (Real.toNNReal (b g * x ^ (-α) * etaErgodicConst P Y lo α Θt))), inferInstance⟩) := by
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox' hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  have heta_ae := (cor_maxTailErgodic (h.shift N) hgeomC hlo
    (ha.comp (tendsto_add_atTop_nat N)) herg).2.2.2.2.1
  let F (n : ℕ) (q : ((Fin d → ℤ) → ℝ) × ((Fin d → ℤ) → ℝ)) (g : Fin G) : ℕ :=
    cnt n (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ q.1 v * q.2 v) (a n * x)) g
  have hF_meas (n : ℕ) : Measurable (F n) := Measurable.of_eval fun g ↦
    measurable_comp_exceedanceSet (fun v _ ↦ ((measurable_pi_apply v).comp measurable_fst).mul
      ((measurable_pi_apply v).comp measurable_snd)) (a n * x) (fun Φ ↦ cnt n Φ g)
  refine (tendsto_law_ergodic_of_ae_tendsto (hY := h.stationary_Y) (hZ := h.stationary_Z)
    h.indepFun_Y_Z hF_meas _ (by
      filter_upwards [hcond, heta_ae] with y hy heq
      have hy' := hy x hx; rw [heq] at hy'
      exact hy'.congr fun n ↦ congrArg _ (by funext ω g; simp only [F, fieldMap_apply]))).congr
    fun n ↦ congrArg _ (by funext ω g; simp only [F, fieldMap_apply])

/-- **Sections 4 & 6, Theorem 3 (`\label{thm:originalscale}`, ergodic box-cluster limit)**: when `Y`
is ergodic, the unconditional vector of original-scale box-cluster counts
`(L_n(B_n^{(1)}), …, L_n(B_n^{(G)}))` converges in distribution to independent Poisson random
variables with parameters `b_g · x^(-α) · η`. -/
theorem thm_originalScale_box_ergodic (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {G : ℕ} {B : Fin G → ℕ → Finset (Fin d → ℤ)} {b : Fin G → ℝ}
    (hB_geom : ∀ g, IsClusterBoxGeometry c (fun n ↦ scaledLatticeFinset (c n) C) (B g) (b g))
    (hB_disj : ∀ n, Pairwise fun g₁ g₂ ↦ Disjoint (B g₁ n) (B g₂ n))
    (herg : IsErgodicField P Y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω (g : Fin G) ↦ boxClusterCount (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
          (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ Y v ω * Z v ω) (a n * x))
          (B g n)) : ProbabilityMeasure (Fin G → ℕ))) atTop
      (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
        (Real.toNNReal (b g * x ^ (-α) * etaErgodicConst P Y lo α Θt))), inferInstance⟩) :=
  originalScale_ergodic_of_cond hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq hlo h ha herg hx
    (fun n Φ g ↦ boxClusterCount (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) Φ (B g n))
    (thm_originalScale_box hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top hk_o hx_seq hlo h ha
      hB_geom hB_disj)

/-- **Sections 4 & 6, Theorem 3 (`\label{thm:originalscale}`, ergodic proximity-cluster limit)**:
when `Y` is ergodic, the unconditional vector of original-scale proximity-cluster counts
`(\tilde L_n(B_n^{(1)}), …, \tilde L_n(B_n^{(G)}))` converges in distribution to independent Poisson
random variables with parameters `b_g · x^(-α) · η`. -/
theorem thm_originalScale_prox_ergodic (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {G : ℕ} {B : Fin G → ℕ → Finset (Fin d → ℤ)} {b : Fin G → ℝ}
    (hB_geom : ∀ g, IsClusterBoxGeometry c (fun n ↦ scaledLatticeFinset (c n) C) (B g) (b g))
    (hB_disj : ∀ n, Pairwise fun g₁ g₂ ↦ Disjoint (B g₁ n) (B g₂ n))
    (herg : IsErgodicField P Y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω (g : Fin G) ↦ proxClusterCount (fun l ↦ Nat.floor (c n l / k n l))
          (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ Y v ω * Z v ω) (a n * x))
          (B g n)) : ProbabilityMeasure (Fin G → ℕ))) atTop
      (𝓝 ⟨Measure.pi (fun g ↦ ProbabilityTheory.poissonMeasure
        (Real.toNNReal (b g * x ^ (-α) * etaErgodicConst P Y lo α Θt))), inferInstance⟩) :=
  originalScale_ergodic_of_cond hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq hlo h ha herg hx
    (fun n Φ g ↦ proxClusterCount (fun l ↦ Nat.floor (c n l / k n l)) Φ (B g n))
    (thm_originalScale_prox hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top hk_o hx_seq hlo h ha
      hB_geom hB_disj)

end Theorem3

end Papers.arxiv_2301_10113
