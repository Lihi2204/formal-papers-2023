module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v2), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.ComplexityRate

import PaperLib.Optimization.FirstOrder.GaussianSmoothing.NesterovSpokoiny
import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Refutation of Uniform-in-`S` `O(√S ε^{-4})` Complexity Scaling (Erratum 4)

Formal counterexample (`erratum4_remark2_sqrtS_scaling_counterexample`) refuting the preprint's
`O(√S ε^{-4})` `S`-scaling claim (`zosga_arxiv_revision_1.tex:120, 153, 445–453`) uniformly in
`S`: for any uniform constant `C > 0`, there exist `S > 0` and `T = ⌊C √S / ε^4⌋` satisfying all
hypotheses of `zosga_complexity_uniform_dims` (`ε = 1/2`, `μ = (M_U (T + 1))^{-1/2}`, `M_U = 1`,
`B_F = 1/2`, `L_H0 = 1`, `L_H1 = 0`, `B_H = 2`, `rho = 2`, `Δ_f = 2`, `Δ_Θ = 2`) where BOTH
Theorem 2 Eq. `(389)`'s RHS exceeds `ε^2` AND the actual `zoSGATraj` expected Moreau-envelope
gradient norm strictly exceeds `ε`. This motivates the dimension-uniform `O(S^2 ε^{-4})` corollary
`zosga_complexity_uniform_dims`.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Erratum 4: Refutation of Uniform-in-`S` `O(√S ε^{-4})` Complexity Scaling (Remark 2) -/

section Erratum4

private lemma erratum4_weaklyConcave_coord0 (S : ℕ) [NeZero S] {rho : ℝ} (hrho : 0 ≤ rho)
    (s : Set (EuclideanSpace ℝ (Fin S))) (hs : Convex ℝ s) :
    NonsmoothOptimization.IsWeaklyConcaveOn rho s (fun θ ↦ θ 0) := by
  rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  obtain rfl : b = 1 - a := by linarith
  have hnorm_sq : ‖a • x + (1 - a) • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  have hquad : (rho / 2 : ℝ) * ‖a • x + (1 - a) • y‖ ^ 2 ≤
      a * ((rho / 2 : ℝ) * ‖x‖ ^ 2) + (1 - a) * ((rho / 2 : ℝ) * ‖y‖ ^ 2) := by
    nlinarith
  dsimp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma erratum4_c_le (S T : ℕ) (hS : 0 < S) :
    Real.sqrt (2 / (2 * (((S : ℝ) ^ 2 + 2 * (S : ℝ)) / 2) * 2 * ((T : ℝ) + 1))) ≤
      1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1)) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hrad_eq :
      2 / (2 * (((S : ℝ) ^ 2 + 2 * (S : ℝ)) / 2) * 2 * ((T : ℝ) + 1)) =
        1 / (((S : ℝ) ^ 2 + 2 * (S : ℝ)) * ((T : ℝ) + 1)) := by
    field_simp
  have hden_le : (S : ℝ) ^ 2 * ((T : ℝ) + 1) ≤
      ((S : ℝ) ^ 2 + 2 * (S : ℝ)) * ((T : ℝ) + 1) := by
    nlinarith
  have hrad_le : 1 / (((S : ℝ) ^ 2 + 2 * (S : ℝ)) * ((T : ℝ) + 1)) ≤
      (1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1))) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hT_pos.le]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  rw [hrad_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1)))]
  exact Real.sqrt_le_sqrt hrad_le

private lemma erratum4_traj_norm_le {S T : ℕ} [NeZero S]
    {F : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin 1)}
    {Θ : Set (EuclideanSpace ℝ (Fin S))} {μ : ℝ} {η : ℕ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin 1)}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin S)) ∈ Θ) {c : ℝ} (hc_pos : 0 < c)
    (hη : ∀ m, η m = c)
    (hD_eq : ∀ θ u, zoSampleGradEst F μ H θ () u (WOracle θ ()) = (u 0) • u)
    (samples : Fin (T + 1) → Unit × EuclideanSpace ℝ (Fin S)) (k : ℕ) :
    ‖zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples k‖ ≤
      ∑ i : Fin (T + 1), c * (|(samples i).2 0| * ‖(samples i).2‖) := by
  have hproj_norm : ∀ z : EuclideanSpace ℝ (Fin S), ‖Optimization.metricProj Θ z‖ ≤ ‖z‖ :=
    fun z ↦ by
      have hdist := (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul z 0
      rw [NNReal.coe_one, one_mul, Optimization.metricProj_eq_self h0_mem, dist_zero_right,
        dist_zero_right] at hdist
      exact hdist
  have hpref : ∀ m : ℕ, ‖zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples m‖ ≤
      ∑ i : Fin (T + 1),
        if (i : ℕ) < m then c * (|(samples i).2 0| * ‖(samples i).2‖) else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m < T + 1
      · rw [zoSGATraj_succ_of_lt _ _ _ _ _ _ _ _ _ hm, zoSGAStep_apply]
        set θm := zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples m
        have hstep := hproj_norm
          (θm + η m • zoSampleGradEst F μ H θm () (samples ⟨m, hm⟩).2 (WOracle θm ()))
        have hDnorm : ‖zoSampleGradEst F μ H θm () (samples ⟨m, hm⟩).2 (WOracle θm ())‖ =
            |(samples ⟨m, hm⟩).2 0| * ‖(samples ⟨m, hm⟩).2‖ := by
          rw [hD_eq, norm_smul, Real.norm_eq_abs]
        have htri : ‖θm + η m • zoSampleGradEst F μ H θm () (samples ⟨m, hm⟩).2
              (WOracle θm ())‖ ≤
            ‖θm‖ + c * (|(samples ⟨m, hm⟩).2 0| * ‖(samples ⟨m, hm⟩).2‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, hη m, abs_of_pos hc_pos, hDnorm]
        have hsum_succ :
            (∑ i : Fin (T + 1),
              if (i : ℕ) < m then c * (|(samples i).2 0| * ‖(samples i).2‖) else 0) +
              c * (|(samples ⟨m, hm⟩).2 0| * ‖(samples ⟨m, hm⟩).2‖) =
            ∑ i : Fin (T + 1),
              if (i : ℕ) < m + 1 then c * (|(samples i).2 0| * ‖(samples i).2‖) else 0 := by
          have hadd_term : ∑ i : Fin (T + 1),
              (if i = ⟨m, hm⟩ then c * (|(samples ⟨m, hm⟩).2 0| * ‖(samples ⟨m, hm⟩).2‖) else 0) =
              c * (|(samples ⟨m, hm⟩).2 0| * ‖(samples ⟨m, hm⟩).2‖) := by
            simp
          rw [← hadd_term, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = ⟨m, hm⟩
          · subst hi; simp
          · have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
            have hlt_iff : (i : ℕ) < m + 1 ↔ (i : ℕ) < m := by omega
            simp [hi, hlt_iff]
        exact hstep.trans (htri.trans (by linarith))
      · rw [zoSGATraj_succ_of_le _ _ _ _ _ _ _ _ _ (Nat.not_lt.1 hm)]
        refine ih.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · omega
        · exact mul_nonneg hc_pos.le (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        · exact le_rfl
  refine (hpref k).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hc_pos.le (mul_nonneg (abs_nonneg _) (norm_nonneg _))

private lemma erratum4_gaussian_u0_norm_le (S : ℕ) [NeZero S] :
    Integrable (fun u : EuclideanSpace ℝ (Fin S) ↦ |u 0| * ‖u‖)
        (stdGaussian (EuclideanSpace ℝ (Fin S))) ∧
      ∫ u : EuclideanSpace ℝ (Fin S), |u 0| * ‖u‖ ∂stdGaussian (EuclideanSpace ℝ (Fin S)) ≤
        Real.sqrt (S : ℝ) := by
  let e0R : EuclideanSpace ℝ (Fin S) := EuclideanSpace.single (0 : Fin S) (1 : ℝ)
  have he0_norm : ‖e0R‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin S, ‖e0R i‖ ^ 2 = 1 := by
      refine (Finset.sum_eq_single (0 : Fin S) (fun j _ hj ↦ ?_) (by simp)).trans ?_
      · simp [e0R, EuclideanSpace.single, hj]
      · simp [e0R, EuclideanSpace.single]
    rw [hsum, Real.sqrt_one]
  have hgauss_int_sq : Integrable (fun u : EuclideanSpace ℝ (Fin S) ↦ ‖u‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin S))) :=
    NonsmoothOptimization.integrable_pow_norm_stdGaussian 2
  have hgauss_int_u0_sq : Integrable (fun u : EuclideanSpace ℝ (Fin S) ↦ (u 0) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin S))) := by
    refine hgauss_int_sq.mono' ((PiLp.continuous_apply 2 _ 0).pow 2).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    calc (u 0) ^ 2 = |u 0| ^ 2 := (sq_abs _).symm
      _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hgauss_int_prod : Integrable (fun u : EuclideanSpace ℝ (Fin S) ↦ |u 0| * ‖u‖)
      (stdGaussian (EuclideanSpace ℝ (Fin S))) := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin S) ↦ |u 0| * ‖u‖) :=
      ((PiLp.continuous_apply 2 _ 0).abs).mul continuous_norm
    refine hgauss_int_sq.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    calc |u 0| * ‖u‖ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right h0 (norm_nonneg u)
      _ = ‖u‖ ^ 2 := (sq _).symm
  have hgauss_u0_sq_val :
      ∫ u : EuclideanSpace ℝ (Fin S), (u 0) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin S)) = 1 := by
    have heq : (fun u : EuclideanSpace ℝ (Fin S) ↦ (u 0) ^ 2) =
        fun u ↦ ⟪e0R, u⟫_ℝ * ⟪e0R, u⟫_ℝ := by
      ext u
      have hin : ⟪e0R, u⟫_ℝ = u 0 := by
        rw [PiLp.inner_apply]
        refine (Finset.sum_eq_single (0 : Fin S) (fun j _ hj ↦ ?_) (by simp)).trans ?_
        · simp [e0R, EuclideanSpace.single, hj]
        · simp [e0R, EuclideanSpace.single]
      rw [hin, sq]
    rw [heq, PaperLib.Optimization.integral_inner_mul_inner_stdGaussian]
    rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hgauss_norm_sq_val :
      ∫ u : EuclideanSpace ℝ (Fin S), ‖u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin S)) =
        (S : ℝ) := by
    rw [NonsmoothOptimization.integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin]
  have hS_pos : 0 < S := NeZero.pos S
  have hsqrt_pos : 0 < Real.sqrt (S : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hS_pos)
  have hpt : ∀ u : EuclideanSpace ℝ (Fin S),
      2 * (|u 0| * ‖u‖) ≤ Real.sqrt (S : ℝ) * (u 0) ^ 2 + ‖u‖ ^ 2 / Real.sqrt (S : ℝ) := by
    intro u
    have hsq : 0 ≤ (Real.sqrt (Real.sqrt (S : ℝ)) * |u 0| -
        ‖u‖ / Real.sqrt (Real.sqrt (S : ℝ))) ^ 2 := sq_nonneg _
    have ha : (Real.sqrt (Real.sqrt (S : ℝ))) ^ 2 = Real.sqrt (S : ℝ) :=
      Real.sq_sqrt hsqrt_pos.le
    have hsub : 2 * (Real.sqrt (Real.sqrt (S : ℝ)) * |u 0|) *
        (‖u‖ / Real.sqrt (Real.sqrt (S : ℝ))) = 2 * (|u 0| * ‖u‖) := by
      have hne : Real.sqrt (Real.sqrt (S : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hsqrt_pos).ne'
      field_simp [hne]
    have hpow : (Real.sqrt (Real.sqrt (S : ℝ)) * |u 0|) ^ 2 = Real.sqrt (S : ℝ) * (u 0) ^ 2 := by
      rw [mul_pow, ha, sq_abs]
    have hpow2 : (‖u‖ / Real.sqrt (Real.sqrt (S : ℝ))) ^ 2 = ‖u‖ ^ 2 / Real.sqrt (S : ℝ) := by
      rw [div_pow, ha]
    linarith
  have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin S) ↦ 2 * (|u 0| * ‖u‖))
      (stdGaussian (EuclideanSpace ℝ (Fin S))) := hgauss_int_prod.const_mul 2
  have hint2 : Integrable (fun u : EuclideanSpace ℝ (Fin S) ↦
      Real.sqrt (S : ℝ) * (u 0) ^ 2 + ‖u‖ ^ 2 / Real.sqrt (S : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin S))) :=
    (hgauss_int_u0_sq.const_mul _).add (hgauss_int_sq.div_const _)
  have hmono := integral_mono hint1 hint2 hpt
  rw [integral_const_mul, integral_add (hgauss_int_u0_sq.const_mul _)
    (hgauss_int_sq.div_const _), integral_const_mul, integral_div, hgauss_u0_sq_val,
    hgauss_norm_sq_val, mul_one] at hmono
  have hdiv : (S : ℝ) / Real.sqrt (S : ℝ) = Real.sqrt (S : ℝ) := by
    have hne : Real.sqrt (S : ℝ) ≠ 0 := hsqrt_pos.ne'
    rw [div_eq_iff hne, Real.mul_self_sqrt (Nat.cast_nonneg S)]
  exact ⟨hgauss_int_prod, by linarith⟩

private lemma erratum4_expected_traj_norm_le {S T : ℕ} (hS : 0 < S) [NeZero S]
    {F : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin 1)}
    {Θ : Set (EuclideanSpace ℝ (Fin S))} {μ : ℝ} {η : ℕ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin 1)}
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (h0_mem : (0 : EuclideanSpace ℝ (Fin S)) ∈ Θ)
    (hΘ_bd : ∀ θ ∈ Θ, ‖θ‖ ≤ 1)
    (hF_cd1 : ContDiff ℝ 1 (Function.uncurry F))
    (hH_meas : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Unit ↦ H p.1 p.2))
    (hW_meas : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Unit ↦ WOracle p.1 p.2))
    {c : ℝ} (hc_pos : 0 < c)
    (hc_le : c ≤ 1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1)))
    (hη : ∀ m, η m = c)
    (hD_eq : ∀ θ u, zoSampleGradEst F μ H θ () u (WOracle θ ()) = (u 0) • u)
    (hT_lt : (T : ℝ) + 1 < (S : ℝ) / 256)
    (t : Fin (T + 1)) :
    let P : Measure Unit := Measure.dirac ()
    let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦
      P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
    Integrable (fun samples ↦ ‖zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples t‖) μTraj ∧
      ∫ samples, ‖zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples t‖ ∂μTraj ≤ 1 / 16 := by
  intro P μTraj
  have htm := measurable_zoSGATraj T hF_cd1 μ Θ η (ω := fun _ ↦ ()) hH_meas hW_meas 0 t
  have hmem : ∀ samples : Fin (T + 1) → Unit × EuclideanSpace ℝ (Fin S),
      zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples t ∈ Θ := fun s ↦
    zoSGATraj_mem (Ξ := Unit) (ω := fun _ ↦ ()) hΘ_closed hΘ_conv h0_mem s t
  have hint_norm : Integrable (fun samples ↦
      ‖zoSGATraj T F μ H Θ (fun _ ↦ ()) η WOracle 0 samples t‖) μTraj :=
    Integrable.of_bound htm.norm.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hΘ_bd _ (hmem s))
  obtain ⟨hgauss_int_prod, hgauss_prod_le⟩ := erratum4_gaussian_u0_norm_le S
  have hmp_coord : ∀ i : Fin (T + 1),
      MeasurePreserving (fun samples : Fin (T + 1) → Unit × EuclideanSpace ℝ (Fin S) ↦
        (samples i).2) μTraj (stdGaussian (EuclideanSpace ℝ (Fin S))) := fun i ↦
    measurePreserving_snd.comp
      (measurePreserving_eval (fun _ : Fin (T + 1) ↦ P.prod (stdGaussian _)) i)
  have hint_i : ∀ i : Fin (T + 1), Integrable (fun samples ↦
      c * (|(samples i).2 0| * ‖(samples i).2‖)) μTraj := fun i ↦
    ((hmp_coord i).integrable_comp_of_integrable hgauss_int_prod).const_mul c
  have hint_sum : Integrable (fun samples ↦
      ∑ i : Fin (T + 1), c * (|(samples i).2 0| * ‖(samples i).2‖)) μTraj :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  have h1 := integral_mono hint_norm hint_sum
    (fun s ↦ erratum4_traj_norm_le h0_mem hc_pos hη hD_eq s t)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i] at h1
  have hterm_eq : ∀ i : Fin (T + 1),
      ∫ samples, c * (|(samples i).2 0| * ‖(samples i).2‖) ∂μTraj =
        c * ∫ u : EuclideanSpace ℝ (Fin S), |u 0| * ‖u‖
          ∂stdGaussian (EuclideanSpace ℝ (Fin S)) := fun i ↦ by
    rw [integral_const_mul]
    congr 1
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin S) ↦ |u 0| * ‖u‖) :=
      ((PiLp.continuous_apply 2 _ 0).abs).mul continuous_norm
    rw [← (hmp_coord i).map_eq]
    exact (MeasureTheory.integral_map (hmp_coord i).measurable.aemeasurable
      hcont.aestronglyMeasurable).symm
  simp_rw [hterm_eq] at h1
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
  have hprod_nn : 0 ≤ ∫ u : EuclideanSpace ℝ (Fin S), |u 0| * ‖u‖
      ∂stdGaussian (EuclideanSpace ℝ (Fin S)) :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have h3 : ((T : ℝ) + 1) * (c * ∫ u : EuclideanSpace ℝ (Fin S), |u 0| * ‖u‖
      ∂stdGaussian (EuclideanSpace ℝ (Fin S))) ≤
      ((T : ℝ) + 1) * ((1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1))) * Real.sqrt (S : ℝ)) := by
    gcongr
  have h4 : ((T : ℝ) + 1) * ((1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1))) *
      Real.sqrt (S : ℝ)) = Real.sqrt (((T : ℝ) + 1) / (S : ℝ)) := by
    have hTpos : 0 < (T : ℝ) + 1 := by positivity
    have hSpos : 0 < (S : ℝ) := Nat.cast_pos.2 hS
    have hsT : Real.sqrt ((T : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hTpos).ne'
    have hsS : Real.sqrt (S : ℝ) ≠ 0 := (Real.sqrt_pos.2 hSpos).ne'
    rw [Real.sqrt_div hTpos.le]
    have hTsq : Real.sqrt ((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt hTpos.le
    have hSsq : Real.sqrt (S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hSpos.le
    calc ((T : ℝ) + 1) *
          ((1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1))) * Real.sqrt (S : ℝ))
        = (Real.sqrt ((T : ℝ) + 1) ^ 2) *
            ((1 / (Real.sqrt (S : ℝ) ^ 2 * Real.sqrt ((T : ℝ) + 1))) * Real.sqrt (S : ℝ)) := by
          rw [hTsq, hSsq]
      _ = Real.sqrt ((T : ℝ) + 1) / Real.sqrt (S : ℝ) := by
          field_simp [hsT, hsS]
  have h5 : Real.sqrt (((T : ℝ) + 1) / (S : ℝ)) < 1 / 16 := by
    have hSpos : 0 < (S : ℝ) := Nat.cast_pos.2 hS
    have hdiv_lt : ((T : ℝ) + 1) / (S : ℝ) < (1 / 16 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hSpos]
      linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
  have hsum_le : ((T : ℝ) + 1) * (c * ∫ u : EuclideanSpace ℝ (Fin S), |u 0| * ‖u‖
      ∂stdGaussian (EuclideanSpace ℝ (Fin S))) ≤ 1 / 16 := h3.trans (h4 ▸ h5.le)
  exact ⟨hint_norm, h1.trans (by simpa [Nat.cast_add, Nat.cast_one] using hsum_le)⟩

/-- **Erratum 4 Counterexample**: for every `C > 0` independent of `S`, there exist `S > 0` and
`T = ⌊C √S / ε^4⌋` (`ε = 1/2`, `μ = (M_U (T + 1))^{-1/2}`, `M_U = 1`, `B_F = 1/2`, `L_H0 = 1`,
`L_H1 = 0`, `B_H = 2`, `rho = 2`, `Δ_f = 2`, `Δ_Θ = 2`) satisfying all hypotheses of Remark 2 /
`zosga_complexity_uniform_dims`, yet BOTH Theorem 2 Eq. `(389)`'s RHS exceeds `ε^2` AND the actual
algorithm's weighted expected Moreau-envelope gradient norm `E[‖∇ φ^{1/4}(θ_{t*})‖]` strictly
exceeds `ε`. This refutes the preprint's uniform-in-`S` `O(√S ε^{-4})` scaling claim
(`zosga_arxiv_revision_1.tex:120, 153, 445–453`). -/
theorem erratum4_remark2_sqrtS_scaling_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (S T : ℕ) (hS : 0 < S),
      let P : Measure Unit := Measure.dirac ()
      let ω : Unit → Unit := fun _ ↦ ()
      let Θ : Set (EuclideanSpace ℝ (Fin S)) := Metric.closedBall 0 1
      let Θ' : Set (EuclideanSpace ℝ (Fin S)) := Metric.ball 0 2
      let 𝒰 : Set (EuclideanSpace ℝ (Fin S)) := Set.univ
      let Wset : Set (EuclideanSpace ℂ (Fin 1)) := {0}
      let F : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) → ℝ := fun _ z ↦ (z 0).re
      let H : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin 1) :=
        fun θ _ ↦ WithLp.toLp 2 fun _ ↦ ((θ ⟨0, hS⟩ : ℝ) : ℂ)
      let WOracle : EuclideanSpace ℝ (Fin S) → Unit → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ 0
      let B_F : ℝ := 1 / 2
      let B_H : ℝ := 2
      let L_H0 : ℝ := 1
      let L_H1 : ℝ := 0
      let rho : ℝ := 2
      let Δ_f : ℝ := 2
      let Δ_Θ : ℝ := 2
      let ε : ℝ := 1 / 2
      let μ : ℝ := 1 / Real.sqrt ((1 : ℝ) * ((T : ℝ) + 1))
      let lam : ℝ≥0 := Real.toNNReal (2 * rho)⁻¹
      let η : ℕ → ℝ := fun _ ↦
        Real.sqrt (Δ_f / (2 * zosgaC2 B_F L_H0 S * rho * ((T : ℝ) + 1)))
      let μTraj := Measure.pi (fun _ : Fin (T + 1) ↦
        P.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))))
      AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 (fun _ ↦ rho) ∧
      AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 (fun _ ↦ rho) WOracle ∧
      (∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H) ∧
      Metric.diam Θ ≤ Δ_Θ ∧
      (0 : EuclideanSpace ℝ (Fin S)) ∈ Θ ∧
      0 < zosgaC2 B_F L_H0 S ∧
      moreauEnvPhi P ω F Wset Θ H lam 0 -
        sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) ≤ Δ_f ∧
      C * Real.sqrt (S : ℝ) / ε ^ 4 ≤ (T : ℝ) + 1 ∧
      0 < μ ∧
      ε ^ 2 < 8 * (Real.sqrt (Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * ((T : ℝ) + 1))) +
        zosgaC1 (Metric.diam Θ) B_F L_H1 1 S * rho * μ) ∧
      ε < (∑ t : Fin (T + 1), η t *
        ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
          (zoSGATraj T F μ H Θ ω η WOracle 0 samples t)‖ ∂μTraj) /
        (∑ t : Fin (T + 1), η t) := by
  let N : ℕ := Nat.ceil (256 * (16 * C + 1)) + 1
  let S : ℕ := N ^ 2
  let ε0 : ℝ := 1 / 2
  let T : ℕ := Nat.floor (C * Real.sqrt (S : ℝ) / ε0 ^ 4)
  have hN_pos : 0 < N := Nat.succ_pos _
  have hS_pos : 0 < S := sq_pos_of_pos hN_pos
  have : NeZero S := ⟨hS_pos.ne'⟩
  have hN_gt : 256 * (16 * C + 1) < (N : ℝ) := by
    have h1 : 256 * (16 * C + 1) ≤ (Nat.ceil (256 * (16 * C + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (256 * (16 * C + 1)) : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hsqrtS : Real.sqrt (S : ℝ) = (N : ℝ) := by
    simp [S, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg N)]
  have hT_ge : C * Real.sqrt (S : ℝ) / ε0 ^ 4 ≤ (T : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hT_lt_S : (T : ℝ) + 1 < (S : ℝ) / 256 := by
    have harg_eq : C * Real.sqrt (S : ℝ) / ε0 ^ 4 = 16 * C * (N : ℝ) := by
      rw [hsqrtS]; simp [ε0]; ring
    have hT_le : (T : ℝ) ≤ 16 * C * (N : ℝ) := by
      rw [← harg_eq]
      exact Nat.floor_le (by positivity)
    have hS_cast : (S : ℝ) = (N : ℝ) ^ 2 := by simp [S, Nat.cast_pow]
    calc (T : ℝ) + 1 ≤ 16 * C * (N : ℝ) + 1 := by linarith
      _ ≤ 16 * C * (N : ℝ) + (N : ℝ) := by
          have hN_ge_one : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN_pos
          linarith
      _ = (16 * C + 1) * (N : ℝ) := by ring
      _ < ((N : ℝ) / 256) * (N : ℝ) := by
          have hdiv : 16 * C + 1 < (N : ℝ) / 256 := by linarith
          exact mul_lt_mul_of_pos_right hdiv (Nat.cast_pos.2 hN_pos)
      _ = (S : ℝ) / 256 := by rw [hS_cast]; ring
  refine ⟨S, T, hS_pos, ?_⟩
  intro P ω Θ Θ' 𝒰 Wset F H WOracle B_F B_H L_H0 L_H1 rho Δ_f Δ_Θ ε μ lam η μTraj
  let e1C : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let e0R : EuclideanSpace ℝ (Fin S) := EuclideanSpace.single (0 : Fin S) (1 : ℝ)
  let p0R : EuclideanSpace ℝ (Fin S) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin S ↦ ℝ) 0
  let linH : EuclideanSpace ℝ (Fin S) →L[ℝ] EuclideanSpace ℂ (Fin 1) :=
    p0R.smulRight e1C
  have he1C_norm : ‖e1C‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e1C]
  have hH_eq : (fun θ : EuclideanSpace ℝ (Fin S) ↦ H θ ()) = linH := by
    ext θ i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [H, linH, p0R, e1C, Complex.real_smul]
  have hH_cd : ContDiff ℝ 2 (fun θ ↦ H θ ()) := by
    rw [hH_eq]; exact linH.contDiff
  have hH_fd : ∀ θ : EuclideanSpace ℝ (Fin S), fderiv ℝ (fun θ' ↦ H θ' ()) θ = linH :=
    fun θ ↦ by rw [hH_eq]; exact linH.hasFDerivAt.fderiv
  have hH_bd : ∀ θ ∈ Θ', ‖H θ ()‖ ≤ B_H := fun θ hθ ↦ by
    have hθ_lt : ‖θ‖ < 2 := by simpa [Θ', Metric.mem_ball, dist_zero_right] using hθ
    have hHθ : H θ () = (θ 0) • e1C := by
      have := congrFun hH_eq θ; simpa [linH, p0R] using this
    rw [hHθ, norm_smul, Real.norm_eq_abs, he1C_norm, mul_one]
    have h0_le : |θ 0| ≤ ‖θ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0
    exact h0_le.trans hθ_lt.le
  have hH_lip0 : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S),
      ‖H θ₁ () - H θ₂ ()‖ ≤ L_H0 * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    have hsub : H θ₁ () - H θ₂ () = ((θ₁ - θ₂) 0) • e1C := by
      rw [congrFun hH_eq θ₁, congrFun hH_eq θ₂, ← map_sub]
      simp [linH, p0R]
    rw [hsub, norm_smul, Real.norm_eq_abs, he1C_norm, mul_one, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) 0
  have hH_lip1 : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun θ' ↦ H θ' ()) θ₁ - fderiv ℝ (fun θ' ↦ H θ' ()) θ₂‖ ≤
        L_H1 * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    rw [hH_fd θ₁, hH_fd θ₂, sub_self, norm_zero]; positivity
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) := by
    let pZ : (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1)) →L[ℝ] ℝ :=
      Complex.reCLM.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0).comp
          (ContinuousLinearMap.snd ℝ _ _))
    have hfn : Function.uncurry F = pZ := by ext p; rfl
    rw [hfn]; exact pZ.contDiff
  have hval_eq : ∀ θ : EuclideanSpace ℝ (Fin S), secondStageVal F Wset H θ () = θ 0 := fun θ ↦ by
    rw [secondStageVal_apply]; simp [Wset, F, H]
  have hf_eq : (firstStageObj P ω F Wset H) = fun θ ↦ θ 0 := by
    ext θ; rw [firstStageObj_apply]; simp only [P, ω, integral_dirac]; exact hval_eq θ
  have hwconc_Θ' : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ'
      (fun θ ↦ secondStageVal F Wset H θ ()) := by
    have hfn : (fun θ : EuclideanSpace ℝ (Fin S) ↦ secondStageVal F Wset H θ ()) =
        fun θ ↦ θ 0 := funext hval_eq
    rw [hfn]
    exact erratum4_weaklyConcave_coord0 S (by norm_num [rho]) Θ' (convex_ball 0 2)
  have hwconc_Θ : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H) := by
    rw [hf_eq]
    exact erratum4_weaklyConcave_coord0 S (by norm_num [rho]) Θ (convex_closedBall 0 1)
  have hmemLp : ∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P := fun θ _ ↦ by
    have hfn : (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) = fun _ ↦ θ 0 :=
      funext fun _ ↦ hval_eq θ
    rw [hfn]
    exact memLp_const _
  have hlow : ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, (-1 : ℝ) ≤ secondStageVal F Wset H θ (ω ξ) :=
    fun θ hθ ↦ ae_of_all P fun _ ↦ by
      change (-1 : ℝ) ≤ secondStageVal F Wset H θ ()
      rw [hval_eq]
      have hθ1 : ‖θ‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
      have h0 : |θ 0| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0
      linarith [(abs_le.1 (h0.trans hθ1)).1]
  have hAExt : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 (fun _ ↦ rho) := by
    rw [assumptionAExtended_iff]
    refine ⟨hF_cd,
      ⟨isCompact_closedBall 0 1, convex_closedBall 0 1, ⟨0, by simp [Θ]⟩,
        isCompact_singleton, singleton_nonempty 0⟩,
      ⟨isOpen_ball, convex_ball 0 2, isOpen_univ, Metric.closedBall_subset_ball (by norm_num),
        Set.subset_univ _, by norm_num, by norm_num, le_rfl,
        fun _ _ ↦ aestronglyMeasurable_const, ae_of_all P fun _ ↦
          ⟨hH_cd.contDiffOn, hH_bd, fun θ₁ _ θ₂ _ ↦ hH_lip0 θ₁ θ₂,
            fun θ₁ _ θ₂ _ ↦ hH_lip1 θ₁ θ₂⟩⟩,
      ⟨ae_of_all P fun _ ↦ ⟨by norm_num, hwconc_Θ'⟩, integrable_const _⟩,
      ⟨hmemLp, -1, hlow⟩⟩
  have hH_meas : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Unit ↦ H p.1 (ω p.2)) :=
    (hH_cd.continuous.comp continuous_fst).measurable
  have hAZO : AssumptionAZO P ω H L_H0 L_H1 := by
    rw [assumptionAZO_iff]
    exact ⟨by norm_num, le_rfl, hH_meas, ae_of_all P fun _ ↦ ⟨hH_cd, hH_lip0, hH_lip1⟩⟩
  have hW_argmax : ∀ θ : EuclideanSpace ℝ (Fin S),
      WOracle θ () ∈ secondStageArgmax F Wset H θ () := fun θ ↦ by
    rw [mem_secondStageArgmax_iff]
    refine ⟨Set.mem_singleton 0, fun W hW ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hW]; exact le_rfl
  have hAssumpB : AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 (fun _ ↦ rho) WOracle := by
    rw [assumptionB_iff]
    exact ⟨hAExt.toAssumptionA, hAZO, fun θ _ ↦ ae_of_all P fun _ ↦ hW_argmax θ,
      measurable_const⟩
  have hwc_eq : ∀ (W z : EuclideanSpace ℂ (Fin 1)), wirtingerCograd F W z 0 = (1 / 2 : ℂ) := by
    intro W z
    let L_z : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (Complex.reCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0))
    have hfn : (fun z' ↦ (F W z' : ℂ)) = L_z := by ext z'; rfl
    rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply, hfn, L_z.hasFDerivAt.fderiv]
    have h1 : L_z (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 1 := by
      simp [L_z, EuclideanSpace.single]
    have hI : L_z (Complex.I • EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 0 := by
      simp [L_z, EuclideanSpace.single]
    rw [h1, hI, smul_zero, sub_zero, smul_eq_mul, mul_one, one_div]
  have hBF : ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P, ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F := by
    intro θ _ W _
    refine ae_of_all P fun _ ↦ ?_
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hwc_eq, norm_div, norm_one, RCLike.norm_ofNat, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hdiam : Metric.diam Θ ≤ Δ_Θ := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hx1 : dist x 0 ≤ 1 := by simpa [Θ, Metric.mem_closedBall] using hx
    have hy1 : dist y 0 ≤ 1 := by simpa [Θ, Metric.mem_closedBall] using hy
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
      _ ≤ 1 + 1 := add_le_add hx1 hy1
      _ = Δ_Θ := by norm_num [Δ_Θ]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin S)) ∈ Θ := by simp [Θ]
  have hC2_pos : 0 < zosgaC2 B_F L_H0 S := by
    rw [zosgaC2_apply]
    have hdim : (0 : ℝ) < (S : ℝ) ^ 2 + 2 * (S : ℝ) := by positivity
    positivity
  have hA := hAExt.toAssumptionA
  have hlam_pos : 0 < lam := Real.toNNReal_pos.2 (inv_pos.2 (by positivity))
  have hlam_coe : (lam : ℝ) = 1 / 4 := by
    have h : (2 * rho)⁻¹ = (1 / 4 : ℝ) := by norm_num [rho]
    dsimp only [lam]
    rw [h, Real.coe_toNNReal _ (by norm_num)]
  have hρl : 0 < 1 - rho * (lam : ℝ) := by rw [hlam_coe]; norm_num [rho]
  have hsInf_ge : (-1 : ℝ) ≤ sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) := by
    refine le_csInf ⟨-firstStageObj P ω F Wset H 0, 0, h0_mem, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rw [hf_eq]
    have hθ1 : ‖θ‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
    have h0 : |θ 0| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0
    linarith [(abs_le.1 (h0.trans hθ1)).2]
  have hEnv0_le : moreauEnvPhi P ω F Wset Θ H lam 0 ≤ 0 := by
    have hadd := moreauEnvPhi_add_le_self hA hwconc_Θ hlam_pos hρl h0_mem
    have hdrop : 0 ≤ ((1 - rho * (lam : ℝ)) / (2 * (lam : ℝ))) *
        ‖0 - proxMapPhi P ω F Wset Θ H lam 0‖ ^ 2 := by positivity
    have hf0 : -firstStageObj P ω F Wset H 0 = 0 := by rw [hf_eq]; simp
    linarith
  have hΔf_le : moreauEnvPhi P ω F Wset Θ H lam 0 -
      sInf ((fun θ ↦ -firstStageObj P ω F Wset H θ) '' Θ) ≤ Δ_f := by
    dsimp only [Δ_f]; linarith
  have hμ_pos : 0 < μ := by positivity
  have hC2_val : zosgaC2 B_F L_H0 S = ((S : ℝ) ^ 2 + 2 * (S : ℝ)) / 2 := by
    rw [zosgaC2_apply]; norm_num [B_F, L_H0]; ring
  have hRHS_gt : ε ^ 2 < 8 * (Real.sqrt (Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * ((T : ℝ) + 1))) +
      zosgaC1 (Metric.diam Θ) B_F L_H1 1 S * rho * μ) := by
    have hC1_0 : zosgaC1 (Metric.diam Θ) B_F L_H1 1 S = 0 := by
      rw [zosgaC1_apply]; simp [L_H1]
    rw [hC1_0, zero_mul, zero_mul, add_zero]
    have hrad_gt : (1 / 1024 : ℝ) < Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * ((T : ℝ) + 1)) := by
      have hnum : (S : ℝ) ^ 2 < zosgaC2 B_F L_H0 S * 2 := by
        rw [hC2_val]; linarith [show (0 : ℝ) < (S : ℝ) by positivity]
      have hS_ge_one : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS_pos
      have hT_lt_big : (T : ℝ) + 1 < 1024 * (S : ℝ) ^ 2 := by
        have hS_le_sq : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
        linarith
      have heq_rad : Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * ((T : ℝ) + 1)) =
          (zosgaC2 B_F L_H0 S * 2) / ((T : ℝ) + 1) := by
        dsimp only [Δ_f, rho]; field_simp
      rw [heq_rad, lt_div_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)]
      calc 1 / 1024 * ((T : ℝ) + 1) < 1 / 1024 * (1024 * (S : ℝ) ^ 2) := by gcongr
        _ = (S : ℝ) ^ 2 := by ring
        _ < zosgaC2 B_F L_H0 S * 2 := hnum
    have hsqrt_gt : (1 / 32 : ℝ) <
        Real.sqrt (Δ_f * rho * zosgaC2 B_F L_H0 S / (2 * ((T : ℝ) + 1))) := by
      have hsq : (1 / 32 : ℝ) ^ 2 = 1 / 1024 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32), hsq]
      exact Real.sqrt_lt_sqrt (by norm_num) hrad_gt
    dsimp only [ε]; linarith
  have he0_norm : ‖e0R‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin S, ‖e0R i‖ ^ 2 = 1 := by
      refine (Finset.sum_eq_single (0 : Fin S) (fun j _ hj ↦ ?_) (by simp)).trans ?_
      · simp [e0R, EuclideanSpace.single, hj]
      · simp [e0R, EuclideanSpace.single]
    rw [hsum, Real.sqrt_one]
  have he0_zero : e0R 0 = 1 := by simp [e0R, EuclideanSpace.single]
  have hprox0 : proxMapPhi P ω F Wset Θ H lam 0 = (1 / 4 : ℝ) • e0R := by
    set p := proxMapPhi P ω F Wset Θ H lam 0
    set q : EuclideanSpace ℝ (Fin S) := (1 / 4 : ℝ) • e0R
    have hq_norm : ‖q‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
    have hq_mem : q ∈ Θ := by
      rw [Metric.mem_closedBall, dist_zero_right, hq_norm]; norm_num
    have hadd_le := moreauEnvPhi_add_le hA hwconc_Θ hlam_pos hρl 0 hq_mem
    have hcoeff_eq : (1 - rho * (lam : ℝ)) / (2 * (lam : ℝ)) = 1 := by
      rw [hlam_coe]; norm_num [rho]
    have hrhs_eq : -firstStageObj P ω F Wset H q + ‖(0 : EuclideanSpace ℝ (Fin S)) - q‖ ^ 2 /
        (2 * (lam : ℝ)) = -1 / 8 := by
      rw [hf_eq, zero_sub, norm_neg, hq_norm, hlam_coe]
      simp [q, he0_zero]; ring
    rw [hcoeff_eq, one_mul, hrhs_eq] at hadd_le
    have henv_eq := moreauEnvPhi_eq_add_div hA hwconc_Θ hlam_pos hρl 0
    have hp_sq_ge : (p 0) ^ 2 ≤ ‖p‖ ^ 2 := by
      have h0 := PiLp.norm_apply_le p 0
      rw [Real.norm_eq_abs] at h0
      calc (p 0) ^ 2 = |p 0| ^ 2 := (sq_abs _).symm
        _ ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hdiv_eq : ‖(0 : EuclideanSpace ℝ (Fin S)) - p‖ ^ 2 / (2 * (lam : ℝ)) = 2 * ‖p‖ ^ 2 := by
      rw [zero_sub, norm_neg, hlam_coe]; ring
    have henv_ge : -1 / 8 ≤ moreauEnvPhi P ω F Wset Θ H lam 0 := by
      rw [henv_eq, hf_eq, hdiv_eq]
      nlinarith [sq_nonneg (p 0 - 1 / 4)]
    have hq_sub_p : ‖q - p‖ ^ 2 ≤ 0 := by linarith
    have hq_eq_p : q - p = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hq_sub_p (sq_nonneg _)))
    exact (sub_eq_zero.1 hq_eq_p).symm
  have hgrad0 : ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) 0‖ = 1 := by
    rw [gradient_moreauEnvPhi hA hwconc_Θ hlam_pos hρl 0, hprox0, zero_sub, hlam_coe,
      norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num), he0_norm]
    norm_num
  have hlip_grad : LipschitzWith 4 (∇ (moreauEnvPhi P ω F Wset Θ H lam)) := by
    have hl := lipschitzWith_gradient_moreauEnvPhi hA hwconc_Θ hlam_pos hρl
    have hmax : max (lam : ℝ)⁻¹ (|rho| / (1 - rho * (lam : ℝ))) = 4 := by
      rw [hlam_coe]; norm_num [rho]
    have hc : Real.toNNReal (max (lam : ℝ)⁻¹ (|rho| / (1 - rho * (lam : ℝ)))) = (4 : ℝ≥0) := by
      rw [hmax]
      ext
      rw [Real.coe_toNNReal _ (by norm_num)]
      norm_num
    rwa [hc] at hl
  have hgrad_lower : ∀ θ : EuclideanSpace ℝ (Fin S),
      1 - 4 * ‖θ‖ ≤ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) θ‖ := fun θ ↦ by
    have hdist := hlip_grad.dist_le_mul 0 θ
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg] at hdist
    have htri := norm_le_norm_sub_add
      (∇ (moreauEnvPhi P ω F Wset Θ H lam) 0) (∇ (moreauEnvPhi P ω F Wset Θ H lam) θ)
    rw [hgrad0] at htri
    linarith
  have hD_eq : ∀ (θ : EuclideanSpace ℝ (Fin S)) (u : EuclideanSpace ℝ (Fin S)),
      zoSampleGradEst F μ H θ () u (WOracle θ ()) = (u 0) • u := fun θ u ↦ by
    have hpair : cogradPairing (wirtingerCograd F (WOracle θ ()) (H θ ()))
        (zoChannelDelta H θ () μ u) = μ * u 0 := by
      rw [cogradPairing_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hwc_eq]
      have hd0 : zoChannelDelta H θ () μ u 0 = (((2 * μ * u 0 : ℝ) : ℂ)) := by
        have hfin0 : (⟨0, hS_pos⟩ : Fin S) = 0 := rfl
        simp only [zoChannelDelta_apply, PiLp.sub_apply, H, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hfin0]
        push_cast; ring
      rw [hd0]
      norm_num; ring
    rw [zoSampleGradEst_apply, hpair, ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
  let c : ℝ := Real.sqrt (Δ_f / (2 * zosgaC2 B_F L_H0 S * rho * ((T : ℝ) + 1)))
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc_le : c ≤ 1 / ((S : ℝ) * Real.sqrt ((T : ℝ) + 1)) := by
    have hc_eq : c =
        Real.sqrt (2 / (2 * (((S : ℝ) ^ 2 + 2 * (S : ℝ)) / 2) * 2 * ((T : ℝ) + 1))) := by
      dsimp only [c, Δ_f, rho]; rw [hC2_val]
    exact hc_eq ▸ erratum4_c_le S T hS_pos
  have hF_cd1 : ContDiff ℝ 1 (Function.uncurry F) := hF_cd.of_le (by norm_num)
  have hW_meas : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Unit ↦ WOracle p.1 p.2) :=
    measurable_const
  have hH_meas' : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Unit ↦ H p.1 p.2) := hH_meas
  have hcont_grad : Continuous (fun x ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam) x‖) :=
    hlip_grad.continuous.norm
  obtain ⟨M_grad, hM_grad⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin S)) 1 |>.image_of_continuousOn
      hcont_grad.continuousOn).bddAbove
  have hΘ_bd : ∀ θ ∈ Θ, ‖θ‖ ≤ 1 := fun θ hθ ↦ by
    simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
  have hterm_ge : ∀ t : Fin (T + 1),
      (3 / 4 : ℝ) ≤ ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle 0 samples t)‖ ∂μTraj := by
    intro t
    have htm := measurable_zoSGATraj T hF_cd1 μ Θ η (ω := ω) hH_meas' hW_meas 0 t
    have hmem : ∀ samples, zoSGATraj T F μ H Θ ω η WOracle 0 samples t ∈ Θ := fun s ↦
      zoSGATraj_mem (isCompact_closedBall 0 1).isClosed (convex_closedBall 0 1) h0_mem s t
    have hint_grad : Integrable (fun samples ↦ ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle 0 samples t)‖) μTraj :=
      Integrable.of_bound (hcont_grad.measurable.comp htm).aestronglyMeasurable M_grad
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hM_grad ⟨_, hmem s, rfl⟩)
    obtain ⟨hint_norm, hEnorm_le⟩ := erratum4_expected_traj_norm_le hS_pos
      (isCompact_closedBall 0 1).isClosed (convex_closedBall 0 1) h0_mem hΘ_bd
      hF_cd1 hH_meas' hW_meas hc_pos hc_le (fun _ ↦ rfl) hD_eq hT_lt_S t
    have hint_norm' : Integrable (fun samples ↦
        ‖zoSGATraj T F μ H Θ ω η WOracle 0 samples t‖) μTraj := hint_norm
    have hEnorm_le' : (∫ samples,
        ‖zoSGATraj T F μ H Θ ω η WOracle 0 samples t‖ ∂μTraj) ≤ 1 / 16 := hEnorm_le
    have hint_sub : Integrable (fun samples ↦
        1 - 4 * ‖zoSGATraj T F μ H Θ ω η WOracle 0 samples t‖) μTraj :=
      (integrable_const (1 : ℝ)).sub (hint_norm'.const_mul 4)
    have hlow_int := integral_mono hint_sub hint_grad (fun s ↦ hgrad_lower _)
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_norm'.const_mul 4), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul] at hlow_int
    linarith
  have havg_ge : (3 / 4 : ℝ) ≤ (∑ t : Fin (T + 1), η t *
      ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle 0 samples t)‖ ∂μTraj) /
      (∑ t : Fin (T + 1), η t) := by
    have hdenom : 0 < ∑ t : Fin (T + 1), η t := by
      change 0 < ∑ _t : Fin (T + 1), c
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; positivity
    rw [le_div_iff₀ hdenom]
    calc (3 / 4 : ℝ) * ∑ t : Fin (T + 1), η t
        = ∑ t : Fin (T + 1), η t * (3 / 4 : ℝ) := by rw [Finset.mul_sum]; simp_rw [mul_comm]
      _ ≤ ∑ t : Fin (T + 1), η t * ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
            (zoSGATraj T F μ H Θ ω η WOracle 0 samples t)‖ ∂μTraj := by
          refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hterm_ge t) hc_pos.le
  have havg_gt : ε < (∑ t : Fin (T + 1), η t *
      ∫ samples, ‖∇ (moreauEnvPhi P ω F Wset Θ H lam)
        (zoSGATraj T F μ H Θ ω η WOracle 0 samples t)‖ ∂μTraj) /
      (∑ t : Fin (T + 1), η t) := by
    dsimp only [ε]; linarith
  exact ⟨hAExt, hAssumpB, hBF, hwconc_Θ, hdiam, h0_mem, hC2_pos, hΔf_le, hT_ge, hμ_pos,
    hRHS_gt, havg_gt⟩

end Erratum4

end Papers.arxiv_2304_11464

end
