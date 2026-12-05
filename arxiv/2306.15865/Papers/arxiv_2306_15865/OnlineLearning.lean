module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v1),
   https://arxiv.org/abs/2306.15865v1, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15865.MVUE

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Online Learning of Expected Values with Differential Privacy

Formalizes Section 4 and Appendices A.3--A.4 of
`arXiv:2306.15865v1`: Alg 4/5 Signal & Network DP, Theorems 4.1 & 4.2,
`erratum_online_network_nonconstant_init`, and `online_learning_joint_witness`.

## Source correspondence
`linear_updates.tex` (`arXiv:2306.15865v1`): lines 459--468, 490--501, 532--541, 762--855.

## Formalization Notes
- Line 466 claims Alg 4 Network DP sensitivity tends to $1$; limit is `maxNeighborWeight G A i`.
- Theorem 4.2(1) (lines 532--537) requires $\nu_0 = c_0 \mathbf{1}$
  (`erratum_online_network_nonconstant_init`).
-/

public section

namespace Papers.arxiv_2306_15865

open Filter MeasureTheory ProbabilityTheory Matrix SimpleGraph
open TauCeti.Probability (laplaceMeasure laplacePDF measurable_laplacePDF laplacePDF_of_pos
  laplaceMeasure_eq_withDensity integral_id_laplaceMeasure variance_id_laplaceMeasure
  isProbabilityMeasure_laplaceMeasure)
open InformationTheory (IsMetricShiftIndistinguishable
  variance_laplaceMeasure_le_of_isMetricShiftIndistinguishable)
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Privacy Frameworks: Signal DP & Algorithm 4 vs Algorithm 5 for Network DP -/

private lemma laplaceMeasure_map_const_mul {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    (laplaceMeasure 0 b).map (c * ·) = laplaceMeasure 0 (c * b) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  ext E hE; rw [Measure.map_apply hm hE, laplaceMeasure_eq_withDensity,
    laplaceMeasure_eq_withDensity, withDensity_apply _ (hm hE), withDensity_apply _ hE,
    ← lintegral_indicator (hm hE), ← lintegral_indicator hE]
  have hvol : ENNReal.ofReal c • (volume : Measure ℝ).map (c * ·) = volume := by
    simpa [abs_of_pos hc] using Real.smul_map_volume_mul_left hc.ne'
  have hlin : ∫⁻ y : ℝ, E.indicator (laplacePDF 0 (c * b)) y ∂volume =
      ENNReal.ofReal c * ∫⁻ x, E.indicator (laplacePDF 0 (c * b)) (c * x) ∂volume := by
    conv_lhs => rw [← hvol]
    rw [lintegral_smul_measure, lintegral_map ((measurable_laplacePDF 0 (c * b)).indicator hE) hm,
      smul_eq_mul]
  refine (lintegral_congr fun x ↦ ?_).trans (hlin.trans (lintegral_const_mul _
    (((measurable_laplacePDF 0 (c * b)).indicator hE).comp hm)).symm).symm
  dsimp only [Function.comp_apply]; by_cases hx : c * x ∈ E
  · rw [Set.indicator_of_mem (show x ∈ (c * ·) ⁻¹' E from hx), Set.indicator_of_mem hx,
      laplacePDF_of_pos hb, laplacePDF_of_pos (mul_pos hc hb), ← ENNReal.ofReal_mul hc.le]
    congr 1; simp only [sub_zero, abs_mul, abs_of_pos hc]
    rw [show -(c * |x|) / (c * b) = -|x| / b by field_simp [hc.ne']]; field_simp [hc.ne', hb.ne']
  · rw [Set.indicator_of_notMem (show x ∉ (c * ·) ⁻¹' E from hx),
      Set.indicator_of_notMem hx, mul_zero]

private lemma isMetricSignalDP_map_const_mul {H : ℝ → ℝ} {μ_d : Measure ℝ} {ε : ℝ}
    (hDP : IsMetricSignalDP H μ_d ε) (c : ℝ) :
    IsMetricSignalDP (fun s : ℝ ↦ c * H s) (μ_d.map (c * ·)) ε := by
  rw [isMetricSignalDP_iff] at hDP ⊢; intro s s'
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hmap (u : ℝ) : signalDPQuery (fun x ↦ c * H x) (μ_d.map (c * ·)) u =
      (signalDPQuery H μ_d u).map (c * ·) := by
    rw [signalDPQuery_def, signalDPQuery_def, Measure.map_map (measurable_const_add _) hm,
      Measure.map_map hm (measurable_const_add _)]
    congr 1; funext x; simp only [Function.comp_apply]; ring
  rw [hmap s, hmap s']; exact (hDP s s').map hm

private lemma isMetricNetworkDP_map_const_mul {k : Type*} [Fintype k] {H : ℝ → ℝ}
    {G_map : (k → ℝ) → ℝ} {μ_d : Measure ℝ} {ε : ℝ} (hDP : IsMetricNetworkDP H G_map μ_d ε)
    (c : ℝ) : IsMetricNetworkDP (fun s ↦ c * H s) (fun ν ↦ c * G_map ν) (μ_d.map (c * ·)) ε := by
  rw [isMetricNetworkDP_iff] at hDP ⊢; intro x x'
  have hm : Measurable (fun y : ℝ ↦ c * y) := measurable_const.mul measurable_id
  have hmap (z) : networkDPQuery (fun s ↦ c * H s) (fun ν ↦ c * G_map ν) (μ_d.map (c * ·)) z =
      (networkDPQuery H G_map μ_d z).map (c * ·) := by
    rw [networkDPQuery_def, networkDPQuery_def, Measure.map_map (measurable_const_add _) hm,
      Measure.map_map hm (measurable_const_add _)]
    congr 1; funext y; simp only [Function.comp_apply]; ring
  rw [hmap x, hmap x']; exact (hDP x x').map hm

private lemma neighborSum_lip {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) (hA_nn : ∀ j, G.Adj i j → 0 ≤ A i j)
    (u v : G.neighborSet i → ℝ) :
    |(∑ j : G.neighborSet i, A i j.1 * u j) - ∑ j : G.neighborSet i, A i j.1 * v j| ≤
      maxNeighborWeight G A i * ∑ j : G.neighborSet i, |u j - v j| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hA_nn j.1 j.2)]
  exact mul_le_mul_of_nonneg_right (neighbor_le_maxNeighborWeight G A j.2) (abs_nonneg _)

private lemma abs_add_sub_add_le {a b c d M A B : ℝ} (h1 : |a - c| ≤ M * A)
    (h2 : |b - d| ≤ M * B) : |(a + b) - (c + d)| ≤ M * (A + B) := by
  rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]; linarith [abs_add_le (a - c) (b - d)]

/-- Algorithm 4 Signal DP sensitivity and metric $\varepsilon$-Signal DP guarantee ($t \ge 1$). -/
theorem onlineSignalDP_step_isMetricSignalDP {ξ : ℝ → ℝ} {Δ ε : ℝ}
    (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    HasGlobalSensitivity (fun s : ℝ ↦ (1 / (t : ℝ)) * ξ s) (Δ / (t : ℝ)) ∧
      IsMetricSignalDP ξ (laplaceMeasure 0 (Δ / ε)) ε ∧
      IsMetricSignalDP (fun s : ℝ ↦ (1 / (t : ℝ)) * ξ s)
        ((laplaceMeasure 0 (Δ / ε)).map ((1 / (t : ℝ)) * ·)) ε ∧
      IsMetricSignalDP (fun s : ℝ ↦ (1 / (t : ℝ)) * ξ s)
        (laplaceMeasure 0 ((Δ / (t : ℝ)) / ε)) ε := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega); have hΔt := div_pos hΔ ht_pos
  have hsens : HasGlobalSensitivity (fun s : ℝ ↦ (1 / (t : ℝ)) * ξ s) (Δ / (t : ℝ)) := by
    refine hasGlobalSensitivity_iff.mpr ⟨hΔt.le, fun s s' ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos),
      show Δ / (t : ℝ) * |s - s'| = (1 / (t : ℝ)) * (Δ * |s - s'|) by ring]
    exact mul_le_mul_of_nonneg_left ((hasGlobalSensitivity_iff.mp hξ).2 s s') (by positivity)
  have hdp := isMetricSignalDP_laplaceMeasure hξ hΔ hε
  exact ⟨hsens, hdp, isMetricSignalDP_map_const_mul hdp _,
    isMetricSignalDP_laplaceMeasure hsens hΔt hε⟩

/-- Algorithm 4 Network DP sensitivity bound ($t \ge 1$). -/
theorem alg4_network_sensitivity_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) (hA_nn : ∀ j, G.Adj i j → 0 ≤ A i j)
    {ξ : ℝ → ℝ} {Δ : ℝ} (hξ : HasGlobalSensitivity ξ Δ) {t : ℕ} (ht : 1 ≤ t)
    (x x' : ℝ × (G.neighborSet i → ℝ)) :
    let H : ℝ → ℝ := fun s ↦ (1 / (t : ℝ)) * ξ s
    let G_map : (G.neighborSet i → ℝ) → ℝ :=
      fun ν_nbr ↦ (((t : ℝ) - 1) / (t : ℝ)) * ∑ j : G.neighborSet i, A i j.1 * ν_nbr j
    |(H x.1 + G_map x.2) - (H x'.1 + G_map x'.2)| ≤
      max (Δ / (t : ℝ)) (((t : ℝ) - 1) / (t : ℝ) * maxNeighborWeight G A i) *
        (|x.1 - x'.1| + ∑ j : G.neighborSet i, |x.2 j - x'.2 j|) := by
  intro H G_map; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht1 : 0 ≤ ((t : ℝ) - 1) / (t : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) ht_pos.le
  refine abs_add_sub_add_le ?_ ?_
  · dsimp [H]; rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos)]
    exact ((mul_le_mul_of_nonneg_left ((hasGlobalSensitivity_iff.mp hξ).2 x.1 x'.1)
      (by positivity : 0 ≤ 1 / (t : ℝ))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · dsimp [G_map]; rw [← mul_sub, abs_mul, abs_of_nonneg ht1]
    exact ((mul_le_mul_of_nonneg_left (neighborSum_lip G i hA_nn x.2 x'.2) ht1).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity : 0 ≤ ∑ j : G.neighborSet i, |x.2 j - x'.2 j|))

/-- Non-vanishing Network DP sensitivity limit of Algorithm 4 as $t \to \infty$. -/
theorem alg4_network_sensitivity_tendsto {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) (hA_nn : ∀ j, G.Adj i j → 0 ≤ A i j) (Δ : ℝ) :
    Tendsto (fun t : ℕ ↦ max (Δ / (t : ℝ)) (((t : ℝ) - 1) / (t : ℝ) * maxNeighborWeight G A i))
      atTop (𝓝 (maxNeighborWeight G A i)) := by
  have hw := maxNeighborWeight_nonneg G i fun j hj ↦ hA_nn j ((G.mem_neighborFinset i j).mp hj)
  have hinv : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have heq : (fun t : ℕ ↦ ((t : ℝ) - 1) / (t : ℝ)) =ᶠ[atTop] fun t : ℕ ↦ 1 - 1 / (t : ℝ) :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ by
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (t : ℝ) ≠ 0)]⟩
  have hrat : Tendsto (fun t : ℕ ↦ ((t : ℝ) - 1) / (t : ℝ)) atTop (𝓝 1) :=
    (Tendsto.congr' heq.symm) (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  simpa [max_eq_right hw] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).max
    (by simpa using hrat.mul_const (maxNeighborWeight G A i) : Tendsto
      (fun t : ℕ ↦ ((t : ℝ) - 1) / (t : ℝ) * maxNeighborWeight G A i) atTop
      (𝓝 (maxNeighborWeight G A i)))

/-- Algorithm 5 Network DP sensitivity and metric $\varepsilon$-Network DP guarantee ($t \ge 1$). -/
theorem onlineNetworkDP_step_isMetricNetworkDP {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n)
    (hA_nn : ∀ j, G.Adj i j → 0 ≤ A i j) {ξ : ℝ → ℝ} {Δ ε : ℝ}
    (hξ : HasGlobalSensitivity ξ Δ) (haΔ : 0 < max (maxNeighborWeight G A i) Δ)
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    let G_map : (G.neighborSet i → ℝ) → ℝ :=
      fun ν_nbr ↦ ∑ j : G.neighborSet i, A i j.1 * ν_nbr j
    let H_t : ℝ → ℝ := fun s ↦ (1 / (t : ℝ)) * ξ s
    let G_t : (G.neighborSet i → ℝ) → ℝ := fun ν_nbr ↦ (1 / (t : ℝ)) * G_map ν_nbr
    let S_t : ℝ := (1 / (t : ℝ)) * max (maxNeighborWeight G A i) Δ
    IsMetricNetworkDP ξ G_map (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) ε ∧
    (∀ x x' : ℝ × (G.neighborSet i → ℝ), |(H_t x.1 + G_t x.2) - (H_t x'.1 + G_t x'.2)| ≤
      S_t * (|x.1 - x'.1| + ∑ j : G.neighborSet i, |x.2 j - x'.2 j|)) ∧
    IsMetricNetworkDP H_t G_t
      ((laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)).map ((1 / (t : ℝ)) * ·)) ε ∧
    IsMetricNetworkDP H_t G_t (laplaceMeasure 0 (S_t / ε)) ε := by
  intro G_map H_t G_t S_t; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hG_lip := neighborSum_lip G i hA_nn
  have hdp := isMetricNetworkDP_laplaceMeasure hξ hG_lip haΔ hε
  refine ⟨hdp, fun x x' ↦ abs_add_sub_add_le ?_ ?_, isMetricNetworkDP_map_const_mul hdp _, ?_⟩
  · dsimp [H_t, S_t]; rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos), mul_assoc]
    exact mul_le_mul_of_nonneg_left (((hasGlobalSensitivity_iff.mp hξ).2 x.1 x'.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))) (by positivity)
  · dsimp [G_t, S_t]; rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr ht_pos), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hG_lip x.2 x'.2).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _)
      (by positivity : 0 ≤ ∑ j : G.neighborSet i, |x.2 j - x'.2 j|))) (by positivity)
  · rw [← show (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)).map ((1 / (t : ℝ)) * ·) =
        laplaceMeasure 0 (S_t / ε) by
      rw [laplaceMeasure_map_const_mul (one_div_pos.mpr ht_pos) (div_pos haΔ hε)]
      congr 1; dsimp [S_t]; ring]
    exact isMetricNetworkDP_map_const_mul hdp (1 / (t : ℝ))

/-- Algorithm 5 Network DP sensitivity vanishes as $t \to \infty$. -/
theorem onlineNetworkDP_sensitivity_tendsto {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (Δ : ℝ) :
    Tendsto (fun t : ℕ ↦ (1 / (t : ℝ)) * max (maxNeighborWeight G A i) Δ) atTop (𝓝 0) := by
  simpa [one_div] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0)).mul_const (max (maxNeighborWeight G A i) Δ)

/-! ### 2. Orthogonal and Uncorrelated Matrix-Vector MSE Helpers -/

/-- Expected squared norm splits over zero-mean pairwise uncorrelated $L^2(P)$ vectors. -/
theorem integral_sq_norm_sum_mulVec_of_uncorr {n t : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Fin t → Matrix (Fin n) (Fin n) ℝ)
    {v : Fin t → Fin n → Ω → ℝ} (hL2 : ∀ r j, MemLp (v r j) 2 P)
    (hmean : ∀ r j, ∫ ω, v r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : Fin t × Fin n ↦ cov[v p.1 p.2, v q.1 q.2; P] = 0) :
    ∫ ω, ‖toEuclid (∑ r : Fin t, M r *ᵥ (fun j ↦ v r j ω))‖ ^ 2 ∂P =
      ∑ r : Fin t, ∫ ω, ‖toEuclid (M r *ᵥ (fun j ↦ v r j ω))‖ ^ 2 ∂P := by
  let X : Fin n → Fin t → Ω → ℝ := fun i r ω ↦ (M r *ᵥ (fun j ↦ v r j ω)) i
  have hX_eq (i r) : X i r = fun ω ↦ ∑ j : Fin n, M r i j * v r j ω :=
    funext fun ω ↦ by simp [X, Matrix.mulVec, dotProduct]
  have hX_L2 (i r) : MemLp (X i r) 2 P := by
    rw [hX_eq i r]; exact memLp_finsetSum Finset.univ fun j _ ↦ (hL2 r j).const_mul (M r i j)
  have hX_mean (i r) : ∫ ω, X i r ω ∂P = 0 := by
    rw [hX_eq i r, integral_finsetSum Finset.univ
      fun j _ ↦ ((hL2 r j).const_mul _).integrable one_le_two]
    simp [integral_const_mul, hmean r]
  have hX_uncorr (i) : Pairwise fun r₁ r₂ : Fin t ↦ cov[X i r₁, X i r₂; P] = 0 := by
    intro r₁ r₂ hne; rw [hX_eq i r₁, hX_eq i r₂, covariance_fun_sum_fun_sum
      (fun j₁ ↦ (hL2 r₁ j₁).const_mul _) (fun j₂ ↦ (hL2 r₂ j₂).const_mul _)]
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      huncorr (i := (r₁, j₁)) (j := (r₂, j₂)) (fun h ↦ hne (congrArg Prod.fst h)),
      mul_zero, mul_zero]
  have hsplit (i : Fin n) :
      ∫ ω, (∑ r : Fin t, X i r ω) ^ 2 ∂P = ∑ r : Fin t, ∫ ω, X i r ω ^ 2 ∂P := by
    rw [integral_sq_sum_eq_sum_variance (hX_L2 i) (hX_mean i) (hX_uncorr i)]
    exact Finset.sum_congr rfl fun r _ ↦ (integral_sq_eq_variance (hX_L2 i r) (hX_mean i r)).symm
  rw [show (fun ω ↦ ‖toEuclid (∑ r : Fin t, M r *ᵥ (fun j ↦ v r j ω))‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, (∑ r : Fin t, X i r ω) ^ 2 from
      funext fun ω ↦ by rw [norm_toEuclid_sq]; simp [Finset.sum_apply, X],
    integral_finsetSum Finset.univ fun i _ ↦ integrable_sq_sum_of_memLp (hX_L2 i)]
  simp_rw [hsplit]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (fun ω ↦ ‖toEuclid (M r *ᵥ (fun j ↦ v r j ω))‖ ^ 2) = fun ω ↦ ∑ i : Fin n, X i r ω ^ 2
    from funext fun ω ↦ by rw [norm_toEuclid_sq], integral_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq (hX_L2 i r).aestronglyMeasurable).mp (hX_L2 i r)]

/-- Pointwise consensus-orthogonal spectral bound for `A ^ τ *ᵥ w`. -/
theorem norm_toEuclid_pow_mulVec_sq_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (w : Fin n → ℝ) (τ : ℕ) :
    ‖toEuclid ((A ^ τ) *ᵥ w)‖ ^ 2 ≤ ⟪unitConsensusVec n, toEuclid w⟫_ℝ ^ 2 +
      spectralBeta A hA ^ (2 * τ) * ‖perpConsensus (toEuclid w)‖ ^ 2 := by
  have hpowDS := (doublyStochastic ℝ (Fin n)).pow_mem hDS τ; set x := toEuclid w
  have hx_split : toEuclid ((A ^ τ) *ᵥ x.ofLp) = ⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n +
      toEuclid ((A ^ τ) *ᵥ (perpConsensus x).ofLp) := by
    have hde : x.ofLp =
        (⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n).ofLp + (perpConsensus x).ofLp := by
      ext i; simp [perpConsensus_def]
    rw [hde, Matrix.mulVec_add, toEuclid_add, WithLp.ofLp_smul, Matrix.mulVec_smul,
      mulVec_unitConsensusVec hpowDS, ← WithLp.ofLp_smul, toEuclid_def, WithLp.toLp_ofLp]
  have horth : ⟪⟪unitConsensusVec n, x⟫_ℝ • unitConsensusVec n,
      toEuclid ((A ^ τ) *ᵥ (perpConsensus x).ofLp)⟫_ℝ = 0 := by
    rw [inner_smul_left, conj_trivial, inner_toEuclid_mulVec_symm (hA.pow τ),
      mulVec_unitConsensusVec hpowDS, toEuclid_ofLp, inner_unitConsensusVec_perpConsensus, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp only [← sq] at hpyth
  rw [← hx_split, norm_smul, norm_unitConsensusVec, mul_one, Real.norm_eq_abs, sq_abs] at hpyth
  have hcon_sq : ‖toEuclid ((A ^ τ) *ᵥ (perpConsensus x).ofLp)‖ ^ 2 ≤
      spectralBeta A hA ^ (2 * τ) * ‖perpConsensus x‖ ^ 2 := by
    simpa [mul_pow, ← pow_mul, mul_comm τ 2] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_pow_mulVec_le_spectralBeta hA hDS (inner_unitConsensusVec_perpConsensus x) τ) 2
  rw [← ofLp_toEuclid w]; linarith

/-- Expected squared norm bound for `A ^ τ *ᵥ v` with zero-mean uncorrelated $L^2(P)$ entries. -/
theorem integral_sq_norm_pow_mulVec_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) {v : Fin n → Ω → ℝ} (hL2 : ∀ j, MemLp (v j) 2 P)
    (hmean : ∀ j, ∫ ω, v j ω ∂P = 0) (huncorr : Pairwise fun i j : Fin n ↦ cov[v i, v j; P] = 0)
    (τ : ℕ) :
    ∫ ω, ‖toEuclid ((A ^ τ) *ᵥ (fun j ↦ v j ω))‖ ^ 2 ∂P ≤
      (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * τ)) *
        ∑ j : Fin n, variance (v j) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let x : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ toEuclid (fun j ↦ v j ω)
  have hu_eq (ω) : ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 = (n : ℝ)⁻¹ * (∑ j : Fin n, v j ω) ^ 2 := by
    rw [inner_unitConsensusVec, mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
    simp_rw [x, toEuclid_apply]
  have hperp_eq (ω) : ‖perpConsensus (x ω)‖ ^ 2 =
      (∑ j : Fin n, v j ω ^ 2) - (n : ℝ)⁻¹ * (∑ j : Fin n, v j ω) ^ 2 := by
    have hpy := norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq (x ω)
    rw [hu_eq ω, norm_toEuclid_sq] at hpy; linarith
  have hint_sum := integrable_sq_sum_of_memLp hL2
  have hint_u : Integrable (fun ω ↦ ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2) P := by
    simpa [hu_eq] using hint_sum.const_mul (n : ℝ)⁻¹
  have hint_sq : Integrable (fun ω ↦ ∑ j : Fin n, v j ω ^ 2) P := integrable_finsetSum Finset.univ
    fun j _ ↦ (memLp_two_iff_integrable_sq (hL2 j).aestronglyMeasurable).mp (hL2 j)
  have hint_perp : Integrable (fun ω ↦ ‖perpConsensus (x ω)‖ ^ 2) P := by
    convert hint_sq.sub (hint_sum.const_mul (n : ℝ)⁻¹) using 1; ext ω; exact hperp_eq ω
  have hint_le := integral_mono (integrable_sq_norm_mulVec (A ^ τ) hL2)
    (hint_u.add (hint_perp.const_mul _))
    fun ω ↦ norm_toEuclid_pow_mulVec_sq_le hA hDS (fun j ↦ v j ω) τ
  change _ ≤ ∫ ω, ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 +
      spectralBeta A hA ^ (2 * τ) * ‖perpConsensus (x ω)‖ ^ 2 ∂P at hint_le
  rw [integral_add hint_u (hint_perp.const_mul _), integral_const_mul] at hint_le
  have hIu :
      ∫ ω, ⟪unitConsensusVec n, x ω⟫_ℝ ^ 2 ∂P = (n : ℝ)⁻¹ * ∑ j : Fin n, variance (v j) P := by
    simp_rw [hu_eq]; rw [integral_const_mul, integral_sq_sum_eq_sum_variance hL2 hmean huncorr]
  have hIperp :
      ∫ ω, ‖perpConsensus (x ω)‖ ^ 2 ∂P =
        ((n : ℝ) - 1) / (n : ℝ) * ∑ j : Fin n, variance (v j) P := by
    have hIsq : ∫ ω, ∑ j : Fin n, v j ω ^ 2 ∂P = ∑ j : Fin n, variance (v j) P := by
      rw [integral_finsetSum Finset.univ fun j _ ↦
        (memLp_two_iff_integrable_sq (hL2 j).aestronglyMeasurable).mp (hL2 j)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_sq_eq_variance (hL2 j) (hmean j)
    simp_rw [hperp_eq]; rw [integral_sub hint_sq (hint_sum.const_mul (n : ℝ)⁻¹), integral_const_mul,
      hIsq, integral_sq_sum_eq_sum_variance hL2 hmean huncorr]; field_simp [hn_pos.ne']
  rw [hIu, hIperp] at hint_le; refine hint_le.trans_eq ?_; rw [one_div]; ring

/-! ### 3. Theorem 4.1: Online Learning with Signal DP -/

private lemma one_div_sq_mul (t X : ℝ) : (1 / t) ^ 2 * X = (1 / t ^ 2) * X := by ring

private lemma geom_sum_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ τ ∈ Finset.range t, r ^ τ ≤ 1 / (1 - r) := by
  have hmul : (1 - r) * ∑ τ ∈ Finset.range t, r ^ τ = 1 - r ^ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm, hmul]; linarith [pow_nonneg hr0 t]

private lemma factor_ntv_laplace {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (v B : ℝ) :
    (1 / (t : ℝ)) * (Real.sqrt ((n : ℝ) * (t : ℝ) * v) + Real.sqrt (2 * (n : ℝ) * (t : ℝ)) * B) =
      (Real.sqrt (n : ℝ) / Real.sqrt (t : ℝ)) * (Real.sqrt v + Real.sqrt 2 * B) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn_pos.le, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num)]
  field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']; rw [Real.sq_sqrt ht_pos.le]

private lemma memLp_sum_mulVec {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {v : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r j, MemLp (v r j) 2 P) (s : Finset ℕ) (c : ℝ) :
    MemLp (fun ω ↦ ‖toEuclid (c • ∑ r ∈ s, M r *ᵥ (fun j ↦ v r j ω))‖) 2 P := by
  have heq (ω) : toEuclid (c • ∑ r ∈ s, M r *ᵥ (fun j ↦ v r j ω)) =
      c • ∑ r ∈ s, toEuclid (M r *ᵥ (fun j ↦ v r j ω)) := by ext i; simp [Finset.sum_apply]
  simp_rw [heq]; refine ((memLp_finsetSum s fun r _ ↦ ?_).const_smul c).norm
  exact (memLp_norm_iff (aesm_toEuclid_mulVec (M r) fun j ↦
    (hL2 r j).aestronglyMeasurable)).mp (memLp_pow_mulVec (M r) (hL2 r))

private lemma centered_props {S : Type*} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ξ : S → ℝ) {s : ℕ → Fin n → Ω → S} {m v : ℝ}
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0) (t : ℕ) :
    let u : ℕ → Fin n → Ω → ℝ := fun r j ω ↦ ξ (s r j ω) - m
    (∀ r j, MemLp (u r j) 2 P) ∧ (∀ r j, ∫ ω, u r j ω ∂P = 0) ∧
      Pairwise (fun p q : ℕ × Fin n ↦ cov[u p.1 p.2, u q.1 q.2; P] = 0) ∧
      ∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (u (t - τ) j) P = (n : ℝ) * (t : ℝ) * v := by
  intro u; have hv (r j) : variance (u r j) P = v := by
    dsimp [u]; rw [variance_sub_const (hs_L2 r j).aestronglyMeasurable, hs_var r j]
  refine ⟨fun r j ↦ (hs_L2 r j).sub (memLp_const m), fun r j ↦ ?_,
    fun p q hpq ↦ ?_, by simp [hv]; ring⟩
  · dsimp [u]
    rw [integral_sub ((hs_L2 r j).integrable one_le_two) (integrable_const m), hs_mean r j]
    simp [probReal_univ]
  · dsimp [u]; rw [covariance_sub_const_left ((hs_L2 p.1 p.2).integrable one_le_two),
      covariance_sub_const_right ((hs_L2 q.1 q.2).integrable one_le_two)]; exact hs_uncorr hpq

private lemma laplace_noise_sum_var_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → Fin n → Ω → ℝ} {b : Fin n → ℝ} {B : ℝ}
    (hb_pos : ∀ i : Fin n, 0 < b i) (hle : ∀ i : Fin n, b i ≤ B) (hB : 0 ≤ B)
    (hd_law : ∀ r i, HasLaw (d r i) (laplaceMeasure 0 (b i)) P) (t : ℕ) :
    (∀ r i, MemLp (d r i) 2 P) ∧ (∀ r i, ∫ ω, d r i ω ∂P = 0) ∧
      Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P) ≤
        Real.sqrt (2 * (n : ℝ) * (t : ℝ)) * B := by
  have hd_var (r i) : variance (d r i) P ≤ 2 * B ^ 2 := by
    rw [(hd_law r i).variance_eq, variance_id_laplaceMeasure (hb_pos i) 0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb_pos i).le (hle i) 2) (by norm_num)
  have hsum :
      ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P ≤
        2 * (n : ℝ) * (t : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ _ ↦ hd_var (t - τ) i).trans_eq
      (by simp; ring)
  exact ⟨fun r i ↦ (hd_law r i).memLp (memLp_two_id_laplaceMeasure_zero _),
    fun r i ↦ by rw [(hd_law r i).integral_eq, integral_id_laplaceMeasure (hb_pos i) 0],
    (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB])⟩

private lemma l2Error_le_add {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y Z : Ω → Fin n → ℝ} {a b : ℝ}
    (ha : expectedL2Error P X Y ≤ a) (hb : expectedL2Error P Y Z ≤ b)
    (h1 : MemLp (fun ω ↦ ‖toEuclid (X ω - Y ω)‖) 2 P)
    (h2 : MemLp (fun ω ↦ ‖toEuclid (Y ω - Z ω)‖) 2 P) : expectedL2Error P X Z ≤ a + b :=
  (expectedL2Error_triangle P (by simpa only [← toEuclid_sub] using h1.integrable one_le_two)
    (by simpa only [← toEuclid_sub] using h2.integrable one_le_two)).trans (add_le_add ha hb)

private lemma onlineSignalDP_sum_l2_bound {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) {v : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r j, MemLp (v r j) 2 P) (hmean : ∀ r j, ∫ ω, v r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[v p.1 p.2, v q.1 q.2; P] = 0) (t : ℕ) :
    let f : Ω → Fin n → ℝ :=
      fun ω ↦ (1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ v (t - τ) j ω)
    MemLp (fun ω ↦ ‖toEuclid (f ω)‖) 2 P ∧ ∫ ω, ‖toEuclid (f ω)‖ ^ 2 ∂P ≤
        (1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) *
          ∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) j) P ∧
      ∫ ω, ‖toEuclid (f ω)‖ ∂P ≤ (1 / (t : ℝ)) *
          Real.sqrt (∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) j) P) *
          (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) := by
  intro f
  have hm := memLp_sum_mulVec (fun τ ↦ A ^ τ) (fun τ j ↦ hL2 (t - τ) j)
    (Finset.range t) (1 / (t : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hβ_nn := spectralBeta_nonneg A hA
  have hden_pos : 0 < 1 - spectralBeta A hA ^ 2 := sub_pos.mpr (by nlinarith)
  let V : ℕ → ℝ := fun τ ↦ ∑ j : Fin n, variance (v (t - τ) j) P
  let S : ℝ := ∑ τ ∈ Finset.range t, V τ
  have hV_nn (τ) : 0 ≤ V τ := Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun τ _ ↦ hV_nn τ
  have h0 := integral_sq_norm_sum_mulVec_of_uncorr (fun τ : Fin t ↦ A ^ τ.val)
    (v := fun τ j ω ↦ v (t - τ.val) j ω) (fun τ j ↦ hL2 (t - τ.val) j)
    (fun τ j ↦ hmean (t - τ.val) j) fun p q hpq ↦
      huncorr (i := (t - p.1.val, p.2)) (j := (t - q.1.val, q.2)) fun h ↦ hpq <| by
        simp only [Prod.mk.injEq] at h; have hp1 := p.1.isLt; have hq1 := q.1.isLt
        exact Prod.ext (Fin.ext (by omega)) h.2
  have hV_le : ∑ τ ∈ Finset.range t, spectralBeta A hA ^ (2 * τ) * V τ ≤
      (1 / (1 - spectralBeta A hA ^ 2)) * S :=
    (Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun m _ ↦ hV_nn m) hτ) (pow_nonneg hβ_nn _)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        (by simpa [pow_mul] using geom_sum_le_one_div (sq_nonneg _) (by nlinarith) t) hS_nn))
  have hsum_mse :
      ∫ ω, ‖toEuclid (∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ fun j ↦ v (t - τ) j ω)‖ ^ 2 ∂P ≤
        (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) * S := by
    rw [show (fun ω ↦
          ‖toEuclid (∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ fun j ↦ v (t - τ) j ω)‖ ^ 2) =
        fun ω ↦ ‖toEuclid (∑ τ : Fin t, (A ^ τ.val) *ᵥ fun j ↦ v (t - τ.val) j ω)‖ ^ 2 from
        funext fun ω ↦ by
          rw [Fin.sum_univ_eq_sum_range (fun τ ↦ A ^ τ *ᵥ fun j ↦ v (t - τ) j ω)], h0,
      Fin.sum_univ_eq_sum_range (fun τ ↦ ∫ ω, ‖toEuclid ((A ^ τ) *ᵥ fun j ↦ v (t - τ) j ω)‖ ^ 2 ∂P)]
    have hstep := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.range t) ↦
      integral_sq_norm_pow_mulVec_le hA hDS (fun j ↦ hL2 (t - τ) j) (fun j ↦ hmean (t - τ) j)
        (fun i j hij ↦ huncorr (i := (t - τ, i)) (j := (t - τ, j))
          fun h ↦ hij (congrArg Prod.snd h)) τ
    have hdec : ∑ τ ∈ Finset.range t,
          (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * τ)) * V τ =
        (1 / (n : ℝ)) * S +
          (((n : ℝ) - 1) / (n : ℝ)) * ∑ τ ∈ Finset.range t, spectralBeta A hA ^ (2 * τ) * V τ := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht1 : (1 / (n : ℝ)) * S ≤ S :=
      mul_le_of_le_one_left hS_nn (div_le_one_of_le₀ hn_ge1 hn_pos.le)
    have ht2 : (((n : ℝ) - 1) / (n : ℝ)) * ∑ τ ∈ Finset.range t, spectralBeta A hA ^ (2 * τ) * V τ ≤
        (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) * S := by
      calc _ ≤ (((n : ℝ) - 1) / (n : ℝ)) * ((1 / (1 - spectralBeta A hA ^ 2)) * S) :=
            mul_le_mul_of_nonneg_left hV_le (div_nonneg (sub_nonneg.mpr hn_ge1) hn_pos.le)
        _ ≤ ((n : ℝ) - 1) * ((1 / (1 - spectralBeta A hA ^ 2)) * S) := mul_le_mul_of_nonneg_right
            (div_le_self (sub_nonneg.mpr hn_ge1) hn_ge1)
            (mul_nonneg (div_nonneg zero_le_one hden_pos.le) hS_nn)
        _ = _ := by ring
    exact hstep.trans (by rw [hdec]; linarith)
  rw [show ∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) j) P = S from Finset.sum_comm]
  have hsq : ∫ ω, ‖toEuclid (f ω)‖ ^ 2 ∂P ≤
      (1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) * S := by
    simp_rw [f, toEuclid_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (t : ℝ)), mul_pow, one_div_sq_mul,
      integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_mse (by positivity)
  have hfac_nn :
      0 ≤ (1 / (t : ℝ)) * (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) := by
    positivity
  have hs1 : 1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2) ≤
      (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) ^ 2 := by
    have ha : 0 ≤ ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2) :=
      div_nonneg (sub_nonneg.mpr hn_ge1) hden_pos.le
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))]
  have hcoeff : (1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) * S ≤
      ((1 / (t : ℝ)) * (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)))) ^ 2 * S := by
    rw [mul_pow, one_div_sq_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (by positivity)) hS_nn
  exact ⟨hm, hsq,
    (integral_le_sqrt_integral_sq hm).trans ((Real.sqrt_le_sqrt (hsq.trans hcoeff)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nn]; ring))⟩

/-- Theorem 4.1(1) Cost of Privacy MSE bound for `onlineSignalDP` ($t \ge 1$). -/
theorem onlineSignalDP_cop_sq_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) (ξ : S → ℝ)
    (s : ℕ → Fin n → Ω → S) {d : ℕ → Fin n → Ω → ℝ} (hL2 : ∀ r j, MemLp (d r j) 2 P)
    (hmean : ∀ r j, ∫ ω, d r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (ν₀ μ₀ : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖toEuclid (onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t) -
        toEuclid (nonPrivateOnline A ξ (fun r j ↦ s r j ω) μ₀ t)‖ ^ 2 ∂P ≤
      (1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) *
        ∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) j) P := by
  simpa only [← toEuclid_sub, onlineSignalDP_sub_nonPrivateOnline A ξ _ _ ν₀ μ₀ ht] using
    (onlineSignalDP_sum_l2_bound hA hDS hβ hL2 hmean huncorr t).2.1

/-- Theorem 4.1(1) Cost of Privacy bound for `onlineSignalDP` ($t \ge 1$). -/
theorem onlineSignalDP_cop_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) (ξ : S → ℝ)
    (s : ℕ → Fin n → Ω → S) {d : ℕ → Fin n → Ω → ℝ} (hL2 : ∀ r j, MemLp (d r j) 2 P)
    (hmean : ∀ r j, ∫ ω, d r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (ν₀ μ₀ : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    expectedL2Error P
        (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t)
        (fun ω ↦ nonPrivateOnline A ξ (fun r j ↦ s r j ω) μ₀ t) ≤
      (1 / (t : ℝ)) * Real.sqrt (∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) j) P) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) := by
  rw [expectedL2Error_def]
  simpa only [← toEuclid_sub, onlineSignalDP_sub_nonPrivateOnline A ξ _ _ ν₀ μ₀ ht]
    using (onlineSignalDP_sum_l2_bound hA hDS hβ hL2 hmean huncorr t).2.2

private lemma nonPrivateOnline_sub_const_eq_sum {S : Type*} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ)
    (m : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    nonPrivateOnline A ξ s μ₀ t - (fun _ : Fin n ↦ m) =
      (1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ ξ (s (t - τ) j) - m) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow (τ : ℕ) : (A ^ τ) *ᵥ (fun _ : Fin n ↦ m) = fun _ : Fin n ↦ m := by
    ext i; have hr := sum_row_of_mem_doublyStochastic ((doublyStochastic ℝ (Fin n)).pow_mem hDS τ) i
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hr, one_mul]
  have hm_eq :
      (fun _ : Fin n ↦ m) = (1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun _ : Fin n ↦ m) :=
    by simp_rw [hpow]; rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ t,
      smul_smul, one_div_mul_cancel ht0, one_smul]
  conv_lhs => rw [nonPrivateOnline_eq_sum A ξ s μ₀ ht, hm_eq]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun τ _ ↦ by
    rw [← Matrix.mulVec_sub]; congr 1; ext j; simp)

/-- Theorem 4.1(1) Cost of Decentralization MSE bound for `nonPrivateOnline` ($t \ge 1$). -/
theorem onlineSignalDP_cod_sq_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) (ξ : S → ℝ)
    {s : ℕ → Fin n → Ω → S} {m v : ℝ} (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0) (μ₀ : Fin n → ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    ∫ ω, ‖toEuclid (nonPrivateOnline A ξ (fun r j ↦ s r j ω) μ₀ t) - consensusVec n m‖ ^ 2 ∂P ≤
      (1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) *
        ((n : ℝ) * (t : ℝ) * v) := by
  obtain ⟨hu_L2, hu_mean, hu_uncorr, hsum⟩ := centered_props ξ hs_L2 hs_mean hs_var hs_uncorr t
  rw [← hsum]; simpa only [consensusVec_eq_toEuclid, ← toEuclid_sub,
    nonPrivateOnline_sub_const_eq_sum hDS ξ _ μ₀ m ht] using
    (onlineSignalDP_sum_l2_bound hA hDS hβ hu_L2 hu_mean hu_uncorr t).2.1

/-- Theorem 4.1(1) Cost of Decentralization bound for `nonPrivateOnline` ($t \ge 1$). -/
theorem onlineSignalDP_cod_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) (ξ : S → ℝ)
    {s : ℕ → Fin n → Ω → S} {m v : ℝ} (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0) (μ₀ : Fin n → ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    expectedL2Error P (fun ω ↦ nonPrivateOnline A ξ (fun r j ↦ s r j ω) μ₀ t) (fun _ _ ↦ m) ≤
      (1 / (t : ℝ)) * Real.sqrt ((n : ℝ) * (t : ℝ) * v) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) := by
  obtain ⟨hu_L2, hu_mean, hu_uncorr, hsum⟩ := centered_props ξ hs_L2 hs_mean hs_var hs_uncorr t
  rw [expectedL2Error_def, ← hsum]
  simpa only [← toEuclid_sub, nonPrivateOnline_sub_const_eq_sum hDS ξ _ μ₀ m ht] using
    (onlineSignalDP_sum_l2_bound hA hDS hβ hu_L2 hu_mean hu_uncorr t).2.2

/-- Theorem 4.1(1) Total Error bound for online learning with Signal DP ($t \ge 1$). -/
theorem onlineSignalDP_totalError_bound {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1)
    (ξ : S → ℝ) {s : ℕ → Fin n → Ω → S} {m v : ℝ}
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0)
    {d : ℕ → Fin n → Ω → ℝ} (hd_L2 : ∀ r j, MemLp (d r j) 2 P)
    (hd_mean : ∀ r j, ∫ ω, d r j ω ∂P = 0)
    (hd_uncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (ν₀ : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    expectedL2Error P
        (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t) (fun _ _ ↦ m) ≤
      (1 / (t : ℝ)) * (Real.sqrt ((n : ℝ) * (t : ℝ) * v) +
          Real.sqrt (∑ j : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) j) P)) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) := by
  obtain ⟨hu_L2, hu_mean, hu_uncorr, _⟩ := centered_props ξ hs_L2 hs_mean hs_var hs_uncorr t
  refine (l2Error_le_add (onlineSignalDP_cop_bound hA hDS hβ ξ s hd_L2 hd_mean hd_uncorr ν₀ ν₀ ht)
    (onlineSignalDP_cod_bound hA hDS hβ ξ hs_L2 hs_mean hs_var hs_uncorr ν₀ ht)
    (by simpa only [onlineSignalDP_sub_nonPrivateOnline A ξ _ _ ν₀ ν₀ ht] using
      (onlineSignalDP_sum_l2_bound hA hDS hβ hd_L2 hd_mean hd_uncorr t).1)
    (by simpa only [nonPrivateOnline_sub_const_eq_sum hDS ξ _ ν₀ m ht] using
      (onlineSignalDP_sum_l2_bound hA hDS hβ hu_L2 hu_mean hu_uncorr t).1)).trans_eq (by ring)

/-- Theorem 4.1(2) Laplace variance and CoP optimality for `onlineSignalDP`. -/
theorem onlineSignalDP_laplace_optimal {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hβ : spectralBeta A hA < 1) (ξ : ℝ → ℝ) {Δ ε : ℝ}
    (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (μ : ℕ → Fin n → Measure ℝ)
    (hμ : ∀ r j, IsMetricShiftIndistinguishable (ε / Δ) (μ r j))
    (hL2 : ∀ r j, MemLp id 2 (μ r j)) {t : ℕ} (ht : 1 ≤ t) :
    IsMetricSignalDP ξ (laplaceMeasure 0 (Δ / ε)) ε ∧
      variance id (laplaceMeasure 0 (Δ / ε)) = 2 * (Δ / ε) ^ 2 ∧
      (∀ r j, variance id (laplaceMeasure 0 (Δ / ε)) ≤ variance id (μ r j)) ∧
      ((1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) *
          ∑ _j : Fin n, ∑ _τ ∈ Finset.range t, variance id (laplaceMeasure 0 (Δ / ε)) ≤
        (1 / (t : ℝ) ^ 2) * (1 + ((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) *
          ∑ j : Fin n, ∑ τ ∈ Finset.range t, variance id (μ (t - τ) j)) ∧
      ((1 / (t : ℝ)) * Real.sqrt (∑ _j : Fin n, ∑ _τ ∈ Finset.range t,
            variance id (laplaceMeasure 0 (Δ / ε))) *
          (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) ≤
        (1 / (t : ℝ)) * Real.sqrt (∑ j : Fin n, ∑ τ ∈ Finset.range t, variance id (μ (t - τ) j)) *
          (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)))) := by
  have hvar_le (r j) :=
    variance_laplaceMeasure_le_of_isMetricShiftIndistinguishable hΔ hε (hμ r j) (hL2 r j)
  have hsum_le : ∑ _j : Fin n, ∑ _τ ∈ Finset.range t, variance id (laplaceMeasure 0 (Δ / ε)) ≤
      ∑ j : Fin n, ∑ τ ∈ Finset.range t, variance id (μ (t - τ) j) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun τ _ ↦ hvar_le (t - τ) j
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hβ_nn := spectralBeta_nonneg A hA
  have hden_pos : 0 < 1 - spectralBeta A hA ^ 2 := sub_pos.mpr (by nlinarith)
  refine ⟨isMetricSignalDP_laplaceMeasure hξ hΔ hε, variance_id_laplaceMeasure (div_pos hΔ hε) 0,
    hvar_le, mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity)
      (add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hn_ge1) hden_pos.le))),
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity))
      (add_nonneg zero_le_one (Real.sqrt_nonneg _))⟩

/-- Theorem 4.1(2) sharp and asymptotic Total Error bounds for `onlineSignalDP`. -/
theorem onlineSignalDP_totalError_laplace {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) (ξ : ℝ → ℝ)
    {s : ℕ → Fin n → Ω → ℝ} {m v Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0)
    {d : ℕ → Fin n → Ω → ℝ} (hd_law : ∀ r j, HasLaw (d r j) (laplaceMeasure 0 (Δ / ε)) P)
    (hd_uncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (ν₀ : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    IsMetricSignalDP ξ (laplaceMeasure 0 (Δ / ε)) ε ∧
      expectedL2Error P
          (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t)
          (fun _ _ ↦ m) ≤
        (1 / (t : ℝ)) *
          (Real.sqrt ((n : ℝ) * (t : ℝ) * v) + Real.sqrt (2 * (n : ℝ) * (t : ℝ)) * (Δ / ε)) *
          (1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) ∧
      expectedL2Error P
          (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t)
          (fun _ _ ↦ m) ≤
        (2 * Real.sqrt 2 / Real.sqrt (1 - spectralBeta A hA ^ 2)) *
          ((n : ℝ) / Real.sqrt (t : ℝ)) * (Real.sqrt v + Δ / ε) := by
  have hb := div_pos hΔ hε
  obtain ⟨hd_L2, hd_mean, hsqrt_le⟩ :=
    laplace_noise_sum_var_le (fun _ ↦ hb) (fun _ ↦ le_rfl) hb.le hd_law t
  have hte := (onlineSignalDP_totalError_bound hA hDS hβ ξ hs_L2 hs_mean hs_var hs_uncorr
    hd_L2 hd_mean hd_uncorr ν₀ ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_le) (by positivity))
    (add_nonneg zero_le_one (Real.sqrt_nonneg _)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hβ_nn := spectralBeta_nonneg A hA
  have hden_pos : 0 < 1 - spectralBeta A hA ^ 2 := sub_pos.mpr (by nlinarith)
  have hsq : 0 < Real.sqrt (1 - spectralBeta A hA ^ 2) := Real.sqrt_pos.mpr hden_pos
  have h1 : 1 ≤ Real.sqrt (n : ℝ) / Real.sqrt (1 - spectralBeta A hA ^ 2) := (one_le_div hsq).mpr
    ((Real.sqrt_le_one.mpr (by linarith [sq_nonneg (spectralBeta A hA)])).trans
      (Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos n)))
  have h2 : Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) ≤
      Real.sqrt (n : ℝ) / Real.sqrt (1 - spectralBeta A hA ^ 2) := by
    rw [Real.sqrt_div (sub_nonneg.mpr (by exact_mod_cast NeZero.pos n))]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsq.le
  have hfac_le : 1 + Real.sqrt (((n : ℝ) - 1) / (1 - spectralBeta A hA ^ 2)) ≤
      2 * Real.sqrt (n : ℝ) / Real.sqrt (1 - spectralBeta A hA ^ 2) := by
    linarith [show 2 * Real.sqrt (n : ℝ) / Real.sqrt (1 - spectralBeta A hA ^ 2) =
      Real.sqrt (n : ℝ) / Real.sqrt (1 - spectralBeta A hA ^ 2) +
      Real.sqrt (n : ℝ) / Real.sqrt (1 - spectralBeta A hA ^ 2) by ring]
  have hA_le : (1 / (t : ℝ)) * (Real.sqrt ((n : ℝ) * (t : ℝ) * v) +
        Real.sqrt (2 * (n : ℝ) * (t : ℝ)) * (Δ / ε)) ≤
      (Real.sqrt (n : ℝ) / Real.sqrt (t : ℝ)) * (Real.sqrt 2 * (Real.sqrt v + Δ / ε)) := by
    rw [factor_ntv_laplace (NeZero.pos n) (by omega : 0 < t)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have : (1 : ℝ) ≤ Real.sqrt 2 := by simp
    nlinarith [Real.sqrt_nonneg v, hb.le]
  refine ⟨isMetricSignalDP_laplaceMeasure hξ hΔ hε, hte, hte.trans ?_⟩
  refine (mul_le_mul hA_le hfac_le (add_nonneg zero_le_one (Real.sqrt_nonneg _))
    (by positivity)).trans_eq ?_
  have hsn := Real.mul_self_sqrt hn_pos.le; field_simp [hsq.ne']; nlinarith [hsn]

/-! ### 4. Theorem 4.2: Online Learning with Network DP -/

/-- Time-varying transition matrix product $\Phi(k, d) = C(k+d) \cdots C(k+1)$. -/
noncomputable def onlineNetworkProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | d + 1 => onlineNetworkStepMatrix A (k + d + 1) * onlineNetworkProd A k d

@[simp] lemma onlineNetworkProd_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    onlineNetworkProd A k 0 = 1 := by rfl

@[simp] lemma onlineNetworkProd_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k d : ℕ) :
    onlineNetworkProd A k (d + 1) =
      onlineNetworkStepMatrix A (k + d + 1) * onlineNetworkProd A k d := by rfl

/-- Exact unrolling $\nu_t = \Phi(0, t)\nu_0 + \sum_{k=1}^t \frac{1}{k}\Phi(k, t-k)(s'_k)$. -/
theorem onlineNetworkDP_eq_sum {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    onlineNetworkDP A ξ s d ν₀ t = onlineNetworkProd A 0 t *ᵥ ν₀ +
      ∑ k ∈ Finset.Ico 1 (t + 1),
        (1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ (statVec ξ (s k) + d k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h0 : onlineNetworkStepMatrix A (t + 1) * onlineNetworkProd A 0 t =
        onlineNetworkProd A 0 (t + 1) := by rw [onlineNetworkProd_succ]; simp
    rw [onlineNetworkDP_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_sum, h0]
    have hshift : (∑ k ∈ Finset.Ico 1 (t + 1), onlineNetworkStepMatrix A (t + 1) *ᵥ
        ((1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ (statVec ξ (s k) + d k)))) =
      ∑ k ∈ Finset.Ico 1 (t + 1),
        (1 / (k : ℝ)) • (onlineNetworkProd A k (t + 1 - k) *ᵥ (statVec ξ (s k) + d k)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 := (Finset.mem_Ico.mp hk).1
        have hkt := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, show t + 1 - k = (t - k) + 1 by omega,
          onlineNetworkProd_succ, show k + (t - k) + 1 = t + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1), Nat.sub_self, onlineNetworkProd_zero,
      one_mulVec, smul_add, hshift]; simp only [Nat.cast_add, Nat.cast_one]; abel

/-- For $A \in \mathrm{doublyStochastic}$ and $t \ge 1$, $\Phi(0, t) (c\mathbf{1}) = 0$. -/
theorem onlineNetworkProd_zero_mulVec_const {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (c : ℝ) :
    onlineNetworkProd A 0 t *ᵥ (fun _ : Fin n ↦ c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  induction m with
  | zero =>
    rw [onlineNetworkProd_succ, onlineNetworkProd_zero, mul_one,
      onlineNetworkStepMatrix_eq A le_rfl,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec]
    ext i; have hr := sum_row_of_mem_doublyStochastic hDS i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      ← Finset.sum_mul, hr, Pi.zero_apply]; ring
  | succ m ih =>
    rw [onlineNetworkProd_succ, ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_zero]

private lemma telescoping_prod_eigen_le {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : |lam| ≤ 1) (d : ℕ) :
    |(1 / (k : ℝ)) *
        ∏ m ∈ Finset.range d, (((k + m + 1 : ℕ) : ℝ) - 2 + lam) / ((k + m + 1 : ℕ) : ℝ)| ≤
      1 / ((k + d : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hstep (m : ℕ) : |(((k + m + 1 : ℕ) : ℝ) - 2 + lam) / ((k + m + 1 : ℕ) : ℝ)| ≤
      ((k + m : ℕ) : ℝ) / ((k + m + 1 : ℕ) : ℝ) := by
    have hr_pos : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_ge2 : (2 : ℝ) ≤ ((k + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + m + 1)
    have hlam_b := abs_le.mp hlam; rw [abs_div, abs_of_pos hr_pos]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    rw [abs_le, show ((k + m : ℕ) : ℝ) = ((k + m + 1 : ℕ) : ℝ) - 1 by
      simp only [Nat.cast_add, Nat.cast_one]; ring]
    constructor <;> linarith
  induction d with
  | zero => simp [abs_of_pos hk_pos]
  | succ d ih =>
    have hkd0 : ((k + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkd1 : ((k + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.prod_range_succ, ← mul_assoc, abs_mul]
    calc _ ≤ (1 / ((k + d : ℕ) : ℝ)) * (((k + d : ℕ) : ℝ) / ((k + d + 1 : ℕ) : ℝ)) :=
            mul_le_mul ih (hstep d) (abs_nonneg _) (by positivity)
      _ = 1 / ((k + (d + 1) : ℕ) : ℝ) := by
          simp only [Nat.cast_add, Nat.cast_one] at hkd0 hkd1 ⊢; field_simp [hkd0, hkd1]; ring

/-- Telescoping spectral norm bound: $\|\frac{1}{k} \Phi(k, t-k) w\|_2 \le \frac{1}{t} \|w\|_2$. -/
theorem norm_onlineNetworkProd_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) {k t : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (w : Fin n → ℝ) :
    ‖toEuclid (((1 / (k : ℝ)) • onlineNetworkProd A k (t - k)) *ᵥ w)‖ ≤
      (1 / (t : ℝ)) * ‖toEuclid w‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA; set v := toEuclid w
  have hnorm_sq (x : EuclideanSpace ℝ (Fin n)) :
      ‖x‖ ^ 2 = ∑ j : Fin n, ⟪hH.eigenvectorBasis j, x⟫_ℝ ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map hH.eigenvectorBasis.repr x, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [OrthonormalBasis.repr_apply_apply]
  have hstep_inner (j : Fin n) {r : ℕ} (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin n)) :
      ⟪hH.eigenvectorBasis j, toEuclid (onlineNetworkStepMatrix A r *ᵥ u.ofLp)⟫_ℝ =
        ((((r : ℝ) - 2 + hH.eigenvalues j) / (r : ℝ)) * ⟪hH.eigenvectorBasis j, u⟫_ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inner_toEuclid_mulVec_symm (by
      rw [onlineNetworkStepMatrix_eq A hr]; exact (Matrix.isSymm_one.smul _).add (hA.smul _))]
    have heig : onlineNetworkStepMatrix A r *ᵥ (hH.eigenvectorBasis j).ofLp =
        ((((r : ℝ) - 2 + hH.eigenvalues j) / (r : ℝ)) • (hH.eigenvectorBasis j).ofLp) := by
      rw [onlineNetworkStepMatrix_eq A hr, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
        Matrix.smul_mulVec, hH.mulVec_eigenvectorBasis j, smul_smul, ← add_smul]
      congr 1; field_simp [hr0]
    rw [heig, toEuclid_smul, toEuclid_ofLp, inner_smul_left, conj_trivial]
  have hprod_inner (j : Fin n) (d : ℕ) :
      ⟪hH.eigenvectorBasis j, toEuclid (onlineNetworkProd A k d *ᵥ v.ofLp)⟫_ℝ =
        (∏ m ∈ Finset.range d, (((k + m + 1 : ℕ) : ℝ) - 2 + hH.eigenvalues j) /
          ((k + m + 1 : ℕ) : ℝ)) * ⟪hH.eigenvectorBasis j, v⟫_ℝ := by
    induction d with
    | zero => simp [toEuclid_ofLp]
    | succ d ih =>
      rw [onlineNetworkProd_succ, ← Matrix.mulVec_mulVec,
        ← ofLp_toEuclid (onlineNetworkProd A k d *ᵥ v.ofLp),
        hstep_inner j (by omega), ih, Finset.prod_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]; ring
  have hcoeff_sq (j : Fin n) : ((1 / (k : ℝ)) * ∏ m ∈ Finset.range (t - k),
      (((k + m + 1 : ℕ) : ℝ) - 2 + hH.eigenvalues j) / ((k + m + 1 : ℕ) : ℝ)) ^ 2 ≤
      (1 / (t : ℝ)) ^ 2 := by
    have hle := telescoping_prod_eigen_le hk
      (abs_eigenvalues_le_one_of_mem_doublyStochastic hA hDS j) (t - k)
    rw [show k + (t - k) = t by omega] at hle; rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsq : ‖toEuclid (((1 / (k : ℝ)) • onlineNetworkProd A k (t - k)) *ᵥ v.ofLp)‖ ^ 2 ≤
      ((1 / (t : ℝ)) * ‖v‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hnorm_sq v, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, toEuclid_smul, inner_smul_right, hprod_inner j (t - k), ← mul_assoc,
      mul_pow]
    exact mul_le_mul_of_nonneg_right (hcoeff_sq j) (sq_nonneg _)
  rw [← ofLp_toEuclid w]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg v)) hsq

private lemma sum_Ico_one_succ_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (t : ℕ) :
    ∑ k ∈ Finset.Ico 1 (t + 1), g k = ∑ r ∈ Finset.range t, g (r + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma onlineNetworkDP_sub_eq_sum {S : Type*} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ)
    (c₀ c₁ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    onlineNetworkDP A ξ s d (fun _ ↦ c₀) t - nonPrivateOnlineNetwork A ξ s (fun _ ↦ c₁) t =
      (1 : ℝ) • ∑ r ∈ Finset.range t,
        ((1 / ((r + 1 : ℕ) : ℝ)) • onlineNetworkProd A (r + 1) (t - (r + 1))) *ᵥ
          (fun j ↦ d (r + 1) j) := by
  rw [one_smul, nonPrivateOnlineNetwork_def, onlineNetworkDP_eq_sum, onlineNetworkDP_eq_sum,
    onlineNetworkProd_zero_mulVec_const hDS ht c₀, onlineNetworkProd_zero_mulVec_const hDS ht c₁,
    zero_add, zero_add, ← Finset.sum_sub_distrib]
  have hsub (k : ℕ) : (1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ (statVec ξ (s k) + d k)) -
      (1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ (statVec ξ (s k) + (0 : ℕ → Fin n → ℝ) k)) =
      ((1 / (k : ℝ)) • onlineNetworkProd A k (t - k)) *ᵥ (fun j ↦ d k j) := by
    have h0 : (0 : ℕ → Fin n → ℝ) k = 0 := rfl
    rw [h0, add_zero, Matrix.mulVec_add, smul_add, add_sub_cancel_left, Matrix.smul_mulVec]
  rw [Finset.sum_congr rfl fun k _ ↦ hsub k, sum_Ico_one_succ_eq_sum_range]

private lemma nonPrivateOnlineNetwork_sub_const_eq_sum {S : Type*} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ)
    (s : ℕ → Fin n → S) (c₀ m : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    nonPrivateOnlineNetwork A ξ s (fun _ ↦ c₀) t - (fun _ : Fin n ↦ m) =
      (1 : ℝ) • ∑ r ∈ Finset.range t,
        ((1 / ((r + 1 : ℕ) : ℝ)) • onlineNetworkProd A (r + 1) (t - (r + 1))) *ᵥ
          (fun j ↦ ξ (s (r + 1) j) - m) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_const {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
      onlineNetworkProd A k d *ᵥ (fun _ : Fin n ↦ m) =
        ((k : ℝ) / ((k + d : ℕ) : ℝ)) • (fun _ : Fin n ↦ m) := by
    induction d with
    | zero => simp [div_self (Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0)]
    | succ d ih =>
      have hkd0 : ((k + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkd1 : ((k + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hstep : onlineNetworkStepMatrix A (k + d + 1) *ᵥ (fun _ : Fin n ↦ m) =
          ((((k + d + 1 : ℕ) : ℝ) - 1) / ((k + d + 1 : ℕ) : ℝ)) • (fun _ : Fin n ↦ m) := by
        rw [onlineNetworkStepMatrix_eq A (by omega), Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, one_mulVec]
        ext i; have hrow := sum_row_of_mem_doublyStochastic hDS i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          ← Finset.sum_mul, hrow]
        field_simp [hkd1]; ring
      rw [onlineNetworkProd_succ, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hstep, smul_smul]
      congr 1; simp only [Nat.cast_add, Nat.cast_one] at hkd0 hkd1 ⊢; field_simp [hkd0, hkd1]; ring
  have hm_sum : ∑ k ∈ Finset.Ico 1 (t + 1),
      (1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ (fun _ : Fin n ↦ m)) = fun _ ↦ m := by
    have hterm : ∀ k ∈ Finset.Ico 1 (t + 1), (1 / (k : ℝ)) •
        (onlineNetworkProd A k (t - k) *ᵥ (fun _ : Fin n ↦ m)) =
          (1 / (t : ℝ)) • (fun _ : Fin n ↦ m) := by
      intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkt := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hprod_const hk1 (t - k), smul_smul, show k + (t - k) = t by omega]
      congr 1; field_simp [hk0, ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, show t + 1 - 1 = t by omega,
      ← Nat.cast_smul_eq_nsmul ℝ t, smul_smul, mul_one_div_cancel ht0, one_smul]
  rw [one_smul, nonPrivateOnlineNetwork_def, onlineNetworkDP_eq_sum,
    onlineNetworkProd_zero_mulVec_const hDS ht c₀, zero_add]
  conv_lhs => arg 2; rw [← hm_sum]
  rw [← Finset.sum_sub_distrib]
  have hsub (k : ℕ) : (1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ
        (statVec ξ (s k) + (0 : ℕ → Fin n → ℝ) k)) -
      (1 / (k : ℝ)) • (onlineNetworkProd A k (t - k) *ᵥ (fun _ : Fin n ↦ m)) =
      ((1 / (k : ℝ)) • onlineNetworkProd A k (t - k)) *ᵥ (fun j ↦ ξ (s k j) - m) := by
    have h0 : (0 : ℕ → Fin n → ℝ) k = 0 := rfl
    rw [h0, add_zero, ← smul_sub, ← Matrix.mulVec_sub, ← Matrix.smul_mulVec]; congr 1; ext j; simp
  rw [Finset.sum_congr rfl fun k _ ↦ hsub k, sum_Ico_one_succ_eq_sum_range]

private lemma onlineNetworkDP_sum_mse_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) {v : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r j, MemLp (v r j) 2 P) (hmean : ∀ r j, ∫ ω, v r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[v p.1 p.2, v q.1 q.2; P] = 0) (t : ℕ) :
    let M : ℕ → Matrix (Fin n) (Fin n) ℝ :=
      fun r ↦ (1 / ((r + 1 : ℕ) : ℝ)) • onlineNetworkProd A (r + 1) (t - (r + 1))
    let f : Ω → Fin n → ℝ := fun ω ↦ (1 : ℝ) • ∑ r ∈ Finset.range t, M r *ᵥ (fun j ↦ v (r + 1) j ω)
    MemLp (fun ω ↦ ‖toEuclid (f ω)‖) 2 P ∧ ∫ ω, ‖toEuclid (f ω)‖ ^ 2 ∂P ≤
        (1 / (t : ℝ) ^ 2) * ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) i) P ∧
      ∫ ω, ‖toEuclid (f ω)‖ ∂P ≤ (1 / (t : ℝ)) *
        Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) i) P) := by
  intro M f; have hm := memLp_sum_mulVec M (fun r j ↦ hL2 (r + 1) j) (Finset.range t) 1
  let Mf : Fin t → Matrix (Fin n) (Fin n) ℝ := fun r ↦ M r.val
  let vf : Fin t → Fin n → Ω → ℝ := fun r j ω ↦ v (r.val + 1) j ω
  have hsplit := integral_sq_norm_sum_mulVec_of_uncorr Mf (v := vf) (fun r j ↦ hL2 (r.val + 1) j)
    (fun r j ↦ hmean (r.val + 1) j) fun p q hpq ↦ huncorr (i := (p.1.val + 1, p.2))
      (j := (q.1.val + 1, q.2)) fun h ↦ hpq <| by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext (by omega)) h.2
  have hint_step (r : Fin t) : ∫ ω, ‖toEuclid (Mf r *ᵥ (fun j ↦ vf r j ω))‖ ^ 2 ∂P ≤
      (1 / (t : ℝ) ^ 2) * ∑ j : Fin n, variance (v (r.val + 1) j) P := by
    have hv_int (j : Fin n) : Integrable (fun ω ↦ v (r.val + 1) j ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hL2 (r.val + 1) j).aestronglyMeasurable).mp (hL2 (r.val + 1) j)
    refine (integral_mono (integrable_sq_norm_mulVec (Mf r) (fun j ↦ hL2 (r.val + 1) j))
      ((integrable_finsetSum Finset.univ fun j _ ↦ hv_int j).const_mul (1 / (t : ℝ) ^ 2))
      fun ω ↦ ?_).trans_eq ?_
    · have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_onlineNetworkProd_mulVec_le hA hDS
        (k := r.val + 1) (t := t) (by omega) (by omega) (fun j ↦ vf r j ω)) 2
      rw [mul_pow, one_div_sq_mul] at hsq; exact hsq.trans_eq (by rw [norm_toEuclid_sq])
    · rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hv_int j]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
        integral_sq_eq_variance (hL2 (r.val + 1) j) (hmean (r.val + 1) j))
  have hsum_idx : ∑ r : Fin t, ∑ j : Fin n, variance (v (r.val + 1) j) P =
      ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) i) P := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ variance (v (r + 1) i) P),
      ← Finset.sum_range_reflect (fun r ↦ variance (v (r + 1) i) P) t]
    exact Finset.sum_congr rfl fun τ hτ ↦ by
      rw [Finset.mem_range] at hτ; rw [show t - 1 - τ + 1 = t - τ by omega]
  have hmse : ∫ ω, ‖toEuclid (f ω)‖ ^ 2 ∂P ≤
      (1 / (t : ℝ) ^ 2) * ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (v (t - τ) i) P := by
    rw [show (fun ω ↦ ‖toEuclid (f ω)‖ ^ 2) =
        fun ω ↦ ‖toEuclid (∑ r : Fin t, Mf r *ᵥ (fun j ↦ vf r j ω))‖ ^ 2 from
        funext fun ω ↦ by
          dsimp only [f]
          rw [one_smul, Fin.sum_univ_eq_sum_range (fun r ↦ M r *ᵥ fun j ↦ v (r + 1) j ω)],
      hsplit]
    exact (Finset.sum_le_sum fun r _ ↦ hint_step r).trans_eq (by rw [← Finset.mul_sum, hsum_idx])
  exact ⟨hm, hmse, (integral_le_sqrt_integral_sq hm).trans ((Real.sqrt_le_sqrt hmse).trans_eq (by
    rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (Nat.cast_nonneg t),
      one_div]))⟩

private lemma le_mul_network_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y) :
    x ≤ y ∧ x ≤ y * (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) :=
  ⟨hxy, hxy.trans (le_mul_of_one_le_right hy
    (le_add_of_nonneg_right (Real.sqrt_nonneg (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA)))))⟩

/-- Cost of Privacy MSE bound for `onlineNetworkDP` ($t \ge 1$, uniform initial beliefs). -/
theorem onlineNetworkDP_cop_sq_bound {S : Type*} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : ℕ → Fin n → Ω → S)
    {d : ℕ → Fin n → Ω → ℝ} (hL2 : ∀ r j, MemLp (d r j) 2 P)
    (hmean : ∀ r j, ∫ ω, d r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (c₀ c₁ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖toEuclid (onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t) -
        toEuclid (nonPrivateOnlineNetwork A ξ (fun r j ↦ s r j ω) (fun _ ↦ c₁) t)‖ ^ 2 ∂P ≤
      (1 / (t : ℝ) ^ 2) * ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P := by
  simpa only [← toEuclid_sub, onlineNetworkDP_sub_eq_sum hDS ξ _ _ c₀ c₁ ht] using
    (onlineNetworkDP_sum_mse_le hA hDS hL2 hmean huncorr t).2.1

/-- Theorem 4.2(1) Cost of Privacy bounds for `onlineNetworkDP` ($t \ge 1$, uniform init). -/
theorem onlineNetworkDP_cop_bound {S : Type*} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : ℕ → Fin n → Ω → S)
    {d : ℕ → Fin n → Ω → ℝ} (hL2 : ∀ r j, MemLp (d r j) 2 P)
    (hmean : ∀ r j, ∫ ω, d r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (c₀ c₁ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun ω ↦ nonPrivateOnlineNetwork A ξ (fun r j ↦ s r j ω) (fun _ ↦ c₁) t) ≤
      (1 / (t : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P) ∧
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun ω ↦ nonPrivateOnlineNetwork A ξ (fun r j ↦ s r j ω) (fun _ ↦ c₁) t) ≤
      (1 / (t : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) := by
  refine le_mul_network_factor hA (by positivity) ?_; rw [expectedL2Error_def]
  simpa only [← toEuclid_sub, onlineNetworkDP_sub_eq_sum hDS ξ _ _ c₀ c₁ ht] using
    (onlineNetworkDP_sum_mse_le hA hDS hL2 hmean huncorr t).2.2

/-- Cost of Decentralization MSE bound for `nonPrivateOnlineNetwork` ($t \ge 1$, uniform init). -/
theorem onlineNetworkDP_cod_sq_bound {S : Type*} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) {s : ℕ → Fin n → Ω → S} {m v : ℝ}
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0) (c₀ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    ∫ ω, ‖toEuclid (nonPrivateOnlineNetwork A ξ (fun r j ↦ s r j ω) (fun _ ↦ c₀) t) -
        consensusVec n m‖ ^ 2 ∂P ≤ (1 / (t : ℝ) ^ 2) * ((n : ℝ) * (t : ℝ) * v) := by
  obtain ⟨hu_L2, hu_mean, hu_uncorr, hsum⟩ := centered_props ξ hs_L2 hs_mean hs_var hs_uncorr t
  have hm := (onlineNetworkDP_sum_mse_le hA hDS hu_L2 hu_mean hu_uncorr t).2.1
  rw [hsum] at hm; simpa only [consensusVec_eq_toEuclid, ← toEuclid_sub,
    nonPrivateOnlineNetwork_sub_const_eq_sum hDS ξ _ c₀ m ht] using hm

/-- Theorem 4.2(1) Cost of Decentralization bounds for `nonPrivateOnlineNetwork` ($t \ge 1$). -/
theorem onlineNetworkDP_cod_bound {S : Type*} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) {s : ℕ → Fin n → Ω → S} {m v : ℝ}
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0) (c₀ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    expectedL2Error P (fun ω ↦ nonPrivateOnlineNetwork A ξ (fun r j ↦ s r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤ (1 / (t : ℝ)) * Real.sqrt ((n : ℝ) * (t : ℝ) * v) ∧
    expectedL2Error P (fun ω ↦ nonPrivateOnlineNetwork A ξ (fun r j ↦ s r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤ (1 / (t : ℝ)) * Real.sqrt ((n : ℝ) * (t : ℝ) * v) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) := by
  obtain ⟨hu_L2, hu_mean, hu_uncorr, hsum⟩ := centered_props ξ hs_L2 hs_mean hs_var hs_uncorr t
  refine le_mul_network_factor hA (by positivity) ?_; rw [expectedL2Error_def, ← hsum]
  simpa only [← toEuclid_sub, nonPrivateOnlineNetwork_sub_const_eq_sum hDS ξ _ c₀ m ht] using
    (onlineNetworkDP_sum_mse_le hA hDS hu_L2 hu_mean hu_uncorr t).2.2

/-- Theorem 4.2(1) Total Error bounds for online learning with Network DP ($t \ge 1$) under
uniform initial beliefs $\nu_0 = c_0 \mathbf{1}$. -/
theorem onlineNetworkDP_totalError_bound {S : Type*} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) {s : ℕ → Fin n → Ω → S} {m v : ℝ}
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0)
    {d : ℕ → Fin n → Ω → ℝ} (hd_L2 : ∀ r j, MemLp (d r j) 2 P)
    (hd_mean : ∀ r j, ∫ ω, d r j ω ∂P = 0)
    (hd_uncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (c₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤
      (1 / (t : ℝ)) * (Real.sqrt ((n : ℝ) * (t : ℝ) * v) +
        Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P)) ∧
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤
      (1 / (t : ℝ)) * (Real.sqrt ((n : ℝ) * (t : ℝ) * v) +
          Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P)) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) := by
  obtain ⟨hu_L2, hu_mean, hu_uncorr, _⟩ := centered_props ξ hs_L2 hs_mean hs_var hs_uncorr t
  refine le_mul_network_factor hA (by positivity) ((l2Error_le_add
    (onlineNetworkDP_cop_bound hA hDS ξ s hd_L2 hd_mean hd_uncorr c₀ c₀ ht).1
    (onlineNetworkDP_cod_bound hA hDS ξ hs_L2 hs_mean hs_var hs_uncorr c₀ ht).1
    (by simpa only [onlineNetworkDP_sub_eq_sum hDS ξ _ _ c₀ c₀ ht] using
      (onlineNetworkDP_sum_mse_le hA hDS hd_L2 hd_mean hd_uncorr t).1)
    (by simpa only [nonPrivateOnlineNetwork_sub_const_eq_sum hDS ξ _ c₀ m ht] using
      (onlineNetworkDP_sum_mse_le hA hDS hu_L2 hu_mean hu_uncorr t).1)).trans_eq (by ring))

/-- Theorem 4.2(2) Laplace variance and CoP optimality for `onlineNetworkDP`. -/
theorem onlineNetworkDP_laplace_optimal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : ℝ → ℝ) {Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ) (hε : 0 < ε)
    (hb_pos : ∀ i : Fin n, 0 < max (maxNeighborWeight G A i) Δ) (μ : ℕ → Fin n → Measure ℝ)
    (hμ : ∀ r i, IsMetricShiftIndistinguishable (ε / max (maxNeighborWeight G A i) Δ) (μ r i))
    (hL2 : ∀ r i, MemLp id 2 (μ r i)) {t : ℕ} (ht : 1 ≤ t) :
    (∀ i : Fin n, IsMetricNetworkDP ξ
      (fun ν_nbr : G.neighborSet i → ℝ ↦ ∑ j : G.neighborSet i, A i j.1 * ν_nbr j)
      (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) ε) ∧
    (∀ i : Fin n, variance id (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) =
      2 * (max (maxNeighborWeight G A i) Δ / ε) ^ 2) ∧
    (∀ r i, variance id (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) ≤
      variance id (μ r i)) ∧
    ((1 / (t : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ _τ ∈ Finset.range t,
          variance id (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε))) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) ≤
      (1 / (t : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ τ ∈ Finset.range t, variance id (μ (t - τ) i)) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA)))) := by
  have hA_nn : ∀ i j : Fin n, G.Adj i j → 0 ≤ A i j :=
    fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hDS
  have hvar_le (r i) :=
    variance_laplaceMeasure_le_of_isMetricShiftIndistinguishable (hb_pos i) hε (hμ r i) (hL2 r i)
  have hsum_le : ∑ i : Fin n, ∑ _τ ∈ Finset.range t,
      variance id (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) ≤
      ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance id (μ (t - τ) i) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ _ ↦ hvar_le (t - τ) i
  exact ⟨fun i ↦ (onlineNetworkDP_step_isMetricNetworkDP G i (hA_nn i) hξ (hb_pos i) hε ht).1,
    fun i ↦ variance_id_laplaceMeasure (div_pos (hb_pos i) hε) 0, hvar_le,
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity))
      (add_nonneg zero_le_one (Real.sqrt_nonneg _))⟩

/-- Theorem 4.2(2) sharp and asymptotic Total Error bounds for `onlineNetworkDP`. -/
theorem onlineNetworkDP_totalError_laplace {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (ξ : ℝ → ℝ) {s : ℕ → Fin n → Ω → ℝ} {m v Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ)
    (hε : 0 < ε) (hb_pos : ∀ i : Fin n, 0 < max (maxNeighborWeight G A i) Δ)
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0)
    {d : ℕ → Fin n → Ω → ℝ} (hd_law : ∀ r i, HasLaw (d r i)
      (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) P)
    (hd_uncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (c₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (∀ i : Fin n, IsMetricNetworkDP ξ
      (fun ν_nbr : G.neighborSet i → ℝ ↦ ∑ j : G.neighborSet i, A i j.1 * ν_nbr j)
      (laplaceMeasure 0 (max (maxNeighborWeight G A i) Δ / ε)) ε) ∧
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤
      (1 / (t : ℝ)) * (Real.sqrt ((n : ℝ) * (t : ℝ) * v) +
          Real.sqrt (2 * (n : ℝ) * (t : ℝ)) * (max (maxOffDiag A) Δ / ε)) *
        (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) ∧
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤
      (Real.sqrt (n : ℝ) / Real.sqrt (t : ℝ)) *
        (Real.sqrt v + Real.sqrt 2 * (max (maxOffDiag A) Δ / ε)) ∧
    expectedL2Error P
        (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) (fun _ ↦ c₀) t)
        (fun _ _ ↦ m) ≤
      (2 * (n : ℝ) / Real.sqrt (t : ℝ)) * (max (maxOffDiag A) Δ / ε + Real.sqrt v) := by
  have hA_nn : ∀ i j : Fin n, G.Adj i j → 0 ≤ A i j :=
    fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hDS
  set B := max (maxOffDiag A) Δ / ε
  have hle (i : Fin n) : max (maxNeighborWeight G A i) Δ / ε ≤ B := div_le_div_of_nonneg_right
    (max_le_max_right Δ
      (maxNeighborWeight_le_maxOffDiag G i fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hDS))
    hε.le
  have hB : 0 < B := lt_of_lt_of_le (div_pos (hb_pos ⟨0, NeZero.pos n⟩) hε) (hle _)
  obtain ⟨hd_L2, hd_mean, hsqrt_le⟩ :=
    laplace_noise_sum_var_le (fun i ↦ div_pos (hb_pos i) hε) hle hB.le hd_law t
  have hte := onlineNetworkDP_totalError_bound hA hDS ξ hs_L2 hs_mean hs_var hs_uncorr
    hd_L2 hd_mean hd_uncorr c₀ ht
  have hsharp_free :=
    hte.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_le) (by positivity))
  have htighter := hsharp_free.trans_eq (factor_ntv_laplace (NeZero.pos n) (by omega : 0 < t) v B)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left hn_pos.le]; nlinarith [(by exact_mod_cast NeZero.pos n : (1 : ℝ) ≤ n)]
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hasymp : (Real.sqrt (n : ℝ) / Real.sqrt (t : ℝ)) * (Real.sqrt v + Real.sqrt 2 * B) ≤
      (2 * (n : ℝ) / Real.sqrt (t : ℝ)) * (B + Real.sqrt v) :=
    (mul_le_mul (div_le_div_of_nonneg_right hsqrt_n_le (Real.sqrt_nonneg (t : ℝ)))
      (by nlinarith [Real.sqrt_nonneg v, hB.le, hsqrt2_le2] :
        Real.sqrt v + Real.sqrt 2 * B ≤ 2 * (B + Real.sqrt v))
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB.le))
      (div_nonneg hn_pos.le (Real.sqrt_nonneg (t : ℝ)))).trans_eq (by ring)
  exact ⟨fun i ↦ (onlineNetworkDP_step_isMetricNetworkDP G i (hA_nn i) hξ (hb_pos i) hε ht).1,
    (le_mul_network_factor hA (by positivity) hsharp_free).2, htighter, htighter.trans hasymp⟩

/-! ### 5. Erratum Counterexample and Joint Non-Vacuity Witness -/

private lemma twoByTwo_spectralBeta_eq_half :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
    ∃ hA : A.IsSymm, A ∈ doublyStochastic ℝ (Fin 2) ∧ spectralBeta A hA = 1 / 2 := by
  intro A
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hDS : A ∈ doublyStochastic ℝ (Fin 2) := mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, A] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two, A] <;> norm_num⟩
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let k₀ : Fin (Fintype.card (Fin 2)) := Fin.cast (Fintype.card_fin 2).symm ⟨0, by omega⟩
  let k₁ : Fin (Fintype.card (Fin 2)) := Fin.cast (Fintype.card_fin 2).symm ⟨1, by omega⟩
  have heig0 : hH.eigenvalues₀ k₀ = 1 := by
    have hle := (le_abs_self _).trans (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hA hDS k₀)
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, ⟪hH.eigenvectorBasis j, unitConsensusVec 2⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : unitConsensusVec 2 = 0 := by
        rw [← hH.eigenvectorBasis.sum_repr' (unitConsensusVec 2)]; simp [hall]
      have hn1 := norm_unitConsensusVec 2; rw [h0, norm_zero] at hn1; norm_num at hn1
    have h12 : ⟪hH.eigenvectorBasis j, unitConsensusVec 2⟫_ℝ =
        hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec 2⟫_ℝ := by
      conv_lhs => rw [← toEuclid_ofLp (unitConsensusVec 2), ← mulVec_unitConsensusVec hDS,
        inner_toEuclid_mulVec_symm hA, hH.mulVec_eigenvectorBasis j, toEuclid_smul, toEuclid_ofLp,
        inner_smul_left, conj_trivial]
    have heig_j : hH.eigenvalues j = 1 := (mul_right_cancel₀ hj (by linarith)).symm
    rw [show hH.eigenvalues j = hH.eigenvalues₀ (σ.symm j) by
      simp [Matrix.IsHermitian.eigenvalues, σ]] at heig_j
    exact le_antisymm hle (by linarith [hH.eigenvalues₀_antitone (by simp [k₀] : k₀ ≤ σ.symm j)])
  have htrace : hH.eigenvalues₀ k₀ + hH.eigenvalues₀ k₁ = 3 / 2 := by
    have htr1 : A.trace = 3 / 2 := by rw [Matrix.trace]; simp [Fin.sum_univ_two, A]; norm_num
    have htr2 : A.trace = ∑ j : Fin 2, hH.eigenvalues j := by
      simpa using hH.trace_eq_sum_eigenvalues
    rw [htr1, ← Equiv.sum_comp σ hH.eigenvalues] at htr2
    have hsum : ∑ k : Fin (Fintype.card (Fin 2)), hH.eigenvalues (σ k) =
        hH.eigenvalues₀ k₀ + hH.eigenvalues₀ k₁ := by
      simp_rw [show ∀ k, hH.eigenvalues (σ k) = hH.eigenvalues₀ k by
        intro k; simp [Matrix.IsHermitian.eigenvalues, σ]]
      rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) hH.eigenvalues₀
        (fun i : Fin 2 ↦ hH.eigenvalues₀ ((finCongr (Fintype.card_fin 2)).symm i))
        (fun _ ↦ rfl), Fin.sum_univ_two]; rfl
    linarith
  have hβ : spectralBeta A hA = 1 / 2 := by
    rw [spectralBeta_def]; simp only [le_refl, ↓reduceDIte]
    rw [show Fin.cast (Fintype.card_fin 2).symm ⟨1, by omega⟩ = k₁ from rfl,
      show hH.eigenvalues₀ k₁ = 1 / 2 by linarith]; norm_num
  exact ⟨hA, hDS, hβ⟩

/-- Erratum counterexample for Theorem 4.2(1) (`arXiv:2306.15865v1`, lines 532--537): with
$\nu_0 = (1, -1)^\top$, $\|\nu_t - \mathbf{1} m\|_2 > 0$ for every $t \ge 1$. -/
theorem erratum_online_network_nonconstant_init (t : ℕ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
    let ν₀ : Fin 2 → ℝ := ![1, -1]
    let traj : Fin 2 → ℝ := onlineNetworkDP A (fun _ : ℝ ↦ (0 : ℝ)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ν₀ t
    A.IsSymm ∧ A ∈ doublyStochastic ℝ (Fin 2) ∧
      traj = (∏ r ∈ Finset.range t, (((r + 1 : ℕ) : ℝ) - 3 / 2) / ((r + 1 : ℕ) : ℝ)) • ν₀ ∧
      0 < ‖toEuclid traj - consensusVec 2 0‖ ∧
      (t = 1 → ‖toEuclid traj - consensusVec 2 0‖ = Real.sqrt 2 / 2) := by
  intro A ν₀ traj; obtain ⟨hA, hDS, _⟩ := twoByTwo_spectralBeta_eq_half
  have hmul : A *ᵥ ν₀ = (1 / 2 : ℝ) • ν₀ := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, ν₀] <;> norm_num
  have hstep (r : ℕ) (hr : 1 ≤ r) :
      onlineNetworkStepMatrix A r *ᵥ ν₀ = (((r : ℝ) - 3 / 2) / (r : ℝ)) • ν₀ := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [onlineNetworkStepMatrix_eq A hr, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
      Matrix.smul_mulVec, hmul, smul_smul, ← add_smul]; congr 1; field_simp [hr0]; ring
  have htraj (k : ℕ) : onlineNetworkDP A (fun _ : ℝ ↦ (0 : ℝ)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ν₀ k =
      (∏ r ∈ Finset.range k, (((r + 1 : ℕ) : ℝ) - 3 / 2) / ((r + 1 : ℕ) : ℝ)) • ν₀ := by
    induction k with | zero => simp | succ k ih =>
      rw [onlineNetworkDP_succ, ih, Matrix.mulVec_smul, hstep (k + 1) (by omega), smul_smul,
        Finset.prod_range_succ, statVec_def]; ext i; simp [mul_comm]
  have hprod_ne : (∏ r ∈ Finset.range t, (((r + 1 : ℕ) : ℝ) - 3 / 2) / ((r + 1 : ℕ) : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro r _; refine div_ne_zero ?_ (Nat.cast_ne_zero.mpr (by omega))
    intro heq
    have h2 : (2 * (r + 1) : ℤ) = 3 := by
      exact_mod_cast (by linarith : (2 : ℝ) * ((r + 1 : ℕ) : ℝ) = 3)
    omega
  have hν₀_norm : ‖toEuclid ν₀‖ = Real.sqrt 2 := by
    rw [norm_toEuclid]; simp [Fin.sum_univ_two, ν₀]; norm_num
  have hnorm_eq : ‖toEuclid traj - consensusVec 2 0‖ =
      |∏ r ∈ Finset.range t, (((r + 1 : ℕ) : ℝ) - 3 / 2) / ((r + 1 : ℕ) : ℝ)| * Real.sqrt 2 := by
    have h0 : consensusVec 2 (0 : ℝ) = 0 := by ext i; simp
    dsimp [traj]; rw [htraj t, h0, sub_zero, toEuclid_smul, norm_smul, Real.norm_eq_abs, hν₀_norm]
  refine ⟨hA, hDS, htraj t, ?_, fun ht1 ↦ ?_⟩
  · rw [hnorm_eq]; exact mul_pos (abs_pos.mpr hprod_ne) (Real.sqrt_pos.mpr (by norm_num))
  · subst ht1; rw [hnorm_eq]; norm_num [Finset.range_one]; ring

/-- Joint intended-domain non-vacuity witness for Theorems 4.1 and 4.2 on $G = K_2$ with
$A = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ ($\beta^\star = 1/2$),
$\xi = \mathrm{id}$, Rademacher signals $s_{r,j} \in \{\pm 1\}$,
and $\mathrm{Lap}(0, 1/\varepsilon)$ noise. -/
theorem online_learning_joint_witness {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
    let μ_s : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)
    ∃ (hA : A.IsSymm) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (s : ℕ → Fin 2 → Ω → ℝ) (d : ℕ → Fin 2 → Ω → ℝ),
      A ∈ doublyStochastic ℝ (Fin 2) ∧ IsGraphCompatible G A ∧
      spectralBeta A hA = 1 / 2 ∧ (∀ i : Fin 2, maxNeighborWeight G A i = 1 / 4) ∧
      HasGlobalSensitivity (id : ℝ → ℝ) 1 ∧ IsProbabilityMeasure P ∧
      iIndepFun (fun p : ℕ × Fin 2 ↦ s p.1 p.2) P ∧
      iIndepFun (fun p : ℕ × Fin 2 ↦ d p.1 p.2) P ∧
      (∀ r j, HasLaw (s r j) μ_s P) ∧ (∀ r j, HasLaw (d r j) (laplaceMeasure 0 (1 / ε)) P) ∧
      (∀ r j, ∫ ω, s r j ω ∂P = 0) ∧ (∀ r j, variance (s r j) P = 1) ∧
      IsMetricSignalDP (id : ℝ → ℝ) (laplaceMeasure 0 (1 / ε)) ε ∧
      (∀ i : Fin 2, IsMetricNetworkDP (id : ℝ → ℝ)
        (fun ν_nbr : G.neighborSet i → ℝ ↦ ∑ j : G.neighborSet i, A i j.1 * ν_nbr j)
        (laplaceMeasure 0 (max (maxNeighborWeight G A i) 1 / ε)) ε) ∧
      expectedL2Error P
          (fun ω ↦ onlineSignalDP A id (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) 0 t)
          (fun _ _ ↦ 0) ≤
        (1 / (t : ℝ)) * (Real.sqrt (2 * (t : ℝ)) + Real.sqrt (4 * (t : ℝ)) * (1 / ε)) *
          (1 + Real.sqrt (4 / 3)) ∧
      expectedL2Error P
          (fun ω ↦ onlineNetworkDP A id (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) 0 t)
          (fun _ _ ↦ 0) ≤
        (1 / (t : ℝ)) * (Real.sqrt (2 * (t : ℝ)) + Real.sqrt (4 * (t : ℝ)) * (1 / ε)) *
          (1 + Real.sqrt (1 / 2)) := by
  intro G A μ_s; obtain ⟨hA, hDS, hβ⟩ := twoByTwo_spectralBeta_eq_half
  have hcompat : IsGraphCompatible G A :=
    isGraphCompatible_iff.mpr fun i j hij hnadj ↦ False.elim (hnadj (by simp [G, hij]))
  have hnbr (i : Fin 2) : maxNeighborWeight G A i = 1 / 4 := by
    have hle (u : Fin 2) : maxNeighborWeight G A u ≤ 1 / 4 := by
      rw [maxNeighborWeight_def]; split_ifs
      · exact Finset.sup'_le _ _ fun j hj ↦ by fin_cases u <;> fin_cases j <;> simp [G, A] at hj ⊢
      · norm_num
    fin_cases i <;> refine le_antisymm (hle _) ?_
    · simpa [A] using neighbor_le_maxNeighborWeight G A (i := (0 : Fin 2)) (j := 1) (by decide)
    · simpa [A] using neighbor_le_maxNeighborWeight G A (i := (1 : Fin 2)) (j := 0) (by decide)
  have hmax_off : maxOffDiag A = 1 / 4 := le_antisymm
    (maxOffDiag_le (by norm_num) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A])
    (by simpa [A] using entry_le_maxOffDiag A (i := (0 : Fin 2)) (j := 1) (by decide))
  have hξ : HasGlobalSensitivity (id : ℝ → ℝ) 1 :=
    hasGlobalSensitivity_iff.mpr ⟨zero_le_one, fun _ _ ↦ by simp⟩
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have _ : IsProbabilityMeasure μ_s := ⟨by simp [μ_s, ENNReal.inv_two_add_inv_two]⟩
  have _ : IsProbabilityMeasure (laplaceMeasure (0 : ℝ) (1 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb 0
  let μ : Bool × ℕ × Fin 2 → Measure ℝ :=
    fun q ↦ if q.1 then μ_s else laplaceMeasure (0 : ℝ) (1 / ε)
  have _ (q) : IsProbabilityMeasure (μ q) := by dsimp [μ]; split_ifs <;> infer_instance
  let Ω := (Bool × ℕ × Fin 2) → ℝ; let P : Measure Ω := Measure.infinitePi μ
  let s : ℕ → Fin 2 → Ω → ℝ := fun r j ω ↦ ω (true, r, j)
  let d : ℕ → Fin 2 → Ω → ℝ := fun r j ω ↦ ω (false, r, j)
  have hindep_all : iIndepFun (fun q (ω : Ω) ↦ ω q) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hindep_s :=
    hindep_all.precomp (g := fun p : ℕ × Fin 2 ↦ (true, p)) fun _ _ h ↦ by simpa using h
  have hindep_d :=
    hindep_all.precomp (g := fun p : ℕ × Fin 2 ↦ (false, p)) fun _ _ h ↦ by simpa using h
  have hs_law (r j) : HasLaw (s r j) μ_s P := ⟨(measurable_pi_apply (true, r, j)).aemeasurable,
    by simpa [μ, s, P] using Measure.infinitePi_map_eval (μ := μ) (true, r, j)⟩
  have hd_law (r j) : HasLaw (d r j) (laplaceMeasure 0 (1 / ε)) P :=
    ⟨(measurable_pi_apply (false, r, j)).aemeasurable,
      by simpa [μ, d, P] using Measure.infinitePi_map_eval (μ := μ) (false, r, j)⟩
  have hμs_int (f : ℝ → ℝ) : Integrable f μ_s ∧ ∫ x, f x ∂μ_s = 2⁻¹ * f 1 + 2⁻¹ * f (-1) := by
    have hi (x : ℝ) : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    exact ⟨(hi 1).add_measure (hi (-1)), by
      rw [show μ_s = _ from rfl, integral_add_measure (hi 1) (hi (-1)), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]; norm_num⟩
  have hμs_L2 : MemLp id 2 μ_s :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (hμs_int (fun x ↦ x ^ 2)).1
  have hμs_mean : ∫ x : ℝ, x ∂μ_s = 0 := by rw [(hμs_int (fun x ↦ x)).2]; norm_num
  have hμs_var : variance (id : ℝ → ℝ) μ_s = 1 := by
    rw [variance_of_integral_eq_zero aestronglyMeasurable_id.aemeasurable hμs_mean]
    change ∫ x : ℝ, x ^ 2 ∂μ_s = 1; rw [(hμs_int (fun x ↦ x ^ 2)).2]; norm_num
  have hs_L2 (r j) : MemLp (fun ω ↦ id (s r j ω)) 2 P := (hs_law r j).memLp hμs_L2
  have hs_mean (r j) : ∫ ω, id (s r j ω) ∂P = 0 := by
    change ∫ ω, s r j ω ∂P = 0; rw [(hs_law r j).integral_eq, hμs_mean]
  have hs_var (r j) : variance (fun ω ↦ id (s r j ω)) P = 1 := by
    change variance (s r j) P = 1; rw [(hs_law r j).variance_eq, hμs_var]
  have hs_uncorr : Pairwise fun p q : ℕ × Fin 2 ↦
      cov[fun ω ↦ id (s p.1 p.2 ω), fun ω ↦ id (s q.1 q.2 ω); P] = 0 :=
    fun p q hpq ↦ (hindep_s.indepFun hpq).covariance_eq_zero (hs_L2 p.1 p.2) (hs_L2 q.1 q.2)
  have hd_L2 (r j) : MemLp (d r j) 2 P :=
    (hd_law r j).memLp (memLp_two_id_laplaceMeasure_zero (1 / ε))
  have hd_uncorr : Pairwise fun p q : ℕ × Fin 2 ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0 :=
    fun p q hpq ↦ (hindep_d.indepFun hpq).covariance_eq_zero (hd_L2 p.1 p.2) (hd_L2 q.1 q.2)
  have hsig := onlineSignalDP_totalError_laplace hA hDS (by linarith : spectralBeta A hA < 1)
    id hξ zero_lt_one hε hs_L2 hs_mean hs_var hs_uncorr hd_law hd_uncorr 0 ht
  have hmax_one (i : Fin 2) : max (maxNeighborWeight G A i) 1 = 1 := by rw [hnbr i]; norm_num
  have hnet := onlineNetworkDP_totalError_laplace G hA hDS id hξ hε
    (fun i ↦ by rw [hmax_one i]; norm_num) hs_L2 hs_mean hs_var hs_uncorr
    (fun r i ↦ by rw [hmax_one i]; exact hd_law r i) hd_uncorr 0 ht
  have hsig_eq : (1 / (t : ℝ)) * (Real.sqrt ((2 : ℝ) * (t : ℝ) * 1) +
        Real.sqrt (2 * (2 : ℝ) * (t : ℝ)) * (1 / ε)) *
      (1 + Real.sqrt (((2 : ℝ) - 1) / (1 - spectralBeta A hA ^ 2))) =
    (1 / (t : ℝ)) * (Real.sqrt (2 * (t : ℝ)) + Real.sqrt (4 * (t : ℝ)) * (1 / ε)) *
      (1 + Real.sqrt (4 / 3)) := by
    rw [hβ]; norm_num
  have hnet_eq : (1 / (t : ℝ)) * (Real.sqrt ((2 : ℝ) * (t : ℝ) * 1) +
        Real.sqrt (2 * (2 : ℝ) * (t : ℝ)) * (max (maxOffDiag A) 1 / ε)) *
      (1 + Real.sqrt (((2 : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) =
    (1 / (t : ℝ)) * (Real.sqrt (2 * (t : ℝ)) + Real.sqrt (4 * (t : ℝ)) * (1 / ε)) *
      (1 + Real.sqrt (1 / 2)) := by
    rw [hβ, hmax_off]; norm_num
  simp only [Nat.cast_ofNat] at hsig hnet; rw [hsig_eq] at hsig; rw [hnet_eq] at hnet
  exact ⟨hA, Ω, inferInstance, P, s, d, hDS, hcompat, hβ, hnbr, hξ, inferInstance, hindep_s,
    hindep_d, hs_law, hd_law, hs_mean, hs_var, hsig.1, hnet.1, hsig.2.1, hnet.2.1⟩

end Papers.arxiv_2306_15865
