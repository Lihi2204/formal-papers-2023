module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.ControlledTightness

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Probability.Density

/-!
# Weak-Limit Characterization Helpers: Disintegration, Evolution, and Pair Trajectories

This module proves parts `(a)`, `(b)`, and `(g)` of Lemma 4.4 together with
the continuous piecewise-linear hat-basis approximation used for part `(f)` in Section 4.1 of
Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical
measures of self-interacting Markov chains* (`arXiv:2304.01384`,
`main.tex`, lines 772–830 and 958–988). All results hold under
standard Lean axioms.

## Main declarations and source correspondence

- Lemma 4.4 part `(a)` (`\ref{lem:chara}`): `ae_lambda_marginal_eq`.
- Lemma 4.4 part `(b)` (`\ref{lem:charb}`, `\eqref{eq:eq617}`): `ae_evol_L`.
- Lemma 4.4 part `(g)` (`\ref{lem:charg}`, `\eqref{eq:timrevb}`): `ae_traj_T`.
- Continuous partition-of-unity approximation for `(f)`: `hatBasis`, `abs_sub_sum_mul_hatBasis_le`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

section WeakLimitHelpersPart1

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- **Lemma 4.4 part `(a)` (`\ref{lem:chara}`)**: for any weak limit point $Q^*$ of
`controlledTupleLaw`, $Q^*$-almost every tuple satisfies the Lebesgue disintegration identity for
$\check\Lambda^*$. -/
theorem ae_lambda_marginal_eq {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar))
    (x₀ : S) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleLambda z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue := by
  obtain ⟨G_test, hEmb⟩ := LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod (X := ℝ≥0)
  let nnLFM : LocallyFiniteMeasure ℝ≥0 := ⟨nnrealLebesgue, inferInstance⟩
  have heach : ∀ p : ℕ × ℕ, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      (∫ s, G_test p.1 p.2 s ∂(sndLambdaLFM (tupleLambda z) : Measure ℝ≥0)) -
        ∫ s, G_test p.1 p.2 s ∂(nnLFM : Measure ℝ≥0) = 0 := fun p ↦ by
    let h : C_c(ℝ≥0, ℝ) := G_test p.1 p.2
    let liftH : C_c(S × ℝ≥0, ℝ) :=
      ⟨⟨fun w ↦ h w.2, (map_continuous h).comp continuous_snd⟩,
        HasCompactSupport.of_support_subset_isCompact
          ((isCompact_univ : IsCompact (univ : Set S)).prod h.hasCompactSupport)
          fun w hw ↦ ⟨trivial, subset_tsupport h hw⟩⟩
    let Φ : ControlledTupleSpace S → ℝ := fun z ↦
      (∫ w, liftH w ∂(tupleLambda z : Measure (S × ℝ≥0))) - ∫ s, h s ∂nnrealLebesgue
    have hΦ_cont : Continuous Φ :=
      ((LocallyFiniteMeasure.continuous_integral liftH).comp continuous_tupleLambda).sub
        continuous_const
    have hrew_snd : ∀ z : ControlledTupleSpace S,
        (∫ s, (G_test p.1 p.2) s ∂(sndLambdaLFM (tupleLambda z) : Measure ℝ≥0)) -
          ∫ s, (G_test p.1 p.2) s ∂(nnLFM : Measure ℝ≥0) = Φ z := fun z ↦ by
      change (∫ s, h s ∂((tupleLambda z : Measure (S × ℝ≥0)).map Prod.snd)) - _ = _
      rw [integral_map measurable_snd.aemeasurable (map_continuous h).aestronglyMeasurable]
      rfl
    change ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        (∫ s, (G_test p.1 p.2) s ∂(sndLambdaLFM (tupleLambda z) : Measure ℝ≥0)) -
          ∫ s, (G_test p.1 p.2) s ∂(nnLFM : Measure ℝ≥0) = 0
    simp_rw [hrew_snd]
    let T := ccSupportBound h
    refine ae_eq_zero_of_tendsto_ae_bound
      (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
      (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
      (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      (fun _ ↦ rfl) hQ hΦ_cont (b := fun _ ↦ 0) tendsto_const_nhds ?_
    filter_upwards [tendsto_harmonicTime_atTop.comp hn_top |>.eventually_ge_atTop (T : ℝ)]
      with k hTk
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Φ, tupleLambda_controlledTuple]
    have hsum_lam :
        (∫ w, liftH w ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0))) =
        ∑ x : S, ∫ s, h s ∂(fiberMeasure1
          (controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0) := by
      have hpart : ∀ w : S × ℝ≥0, liftH w = ∑ x : S, liftCc1 x h w := fun ⟨y, s⟩ ↦ by
        change h s = ∑ x : S, ({x} : Set S).indicator (fun _ ↦ h s) y
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Ne.symm hxy]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      simp_rw [integral_fiberMeasure1]
      rw [← integral_finsetSum _ fun x _ ↦ (liftCc1 x h).integrable]
      exact integral_congr_ae (Filter.Eventually.of_forall hpart)
    have hsum_cc : (∑ x : S, ∫ s, h s ∂(fiberMeasure1
        (controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0)) =
        ∫ u in (0 : ℝ)..(T : ℝ),
          (∑ x : S, rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u)) * h (Real.toNNReal u) := by
      have hterm : ∀ x : S,
          (∫ s, h s ∂(fiberMeasure1
            (controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0)) =
          ∫ u in (0 : ℝ)..(T : ℝ),
            rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u) * h (Real.toNNReal u) :=
        fun x ↦ integral_cc_of_nnrealDensity (measurable_rhoLambda (Xbar k) (n k) ω x)
          (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).1)
          (fun hB ↦ fiberMeasure1_controlledRevLambda_eq (Xbar k) (n k) ω x hB)
          h (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
      simp_rw [hterm]
      rw [← intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := (T : ℝ))
        (f := fun x u ↦ rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u) * h (Real.toNNReal u))
        fun x _ ↦
        intervalIntegrable_nnrealDensity_mul (measurable_rhoLambda (Xbar k) (n k) ω x)
          (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).1)
          (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).2)
          ((map_continuous h).comp continuous_real_toNNReal) 0 (T : ℝ)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← Finset.sum_mul]
    have hsum_one : EqOn (fun u : ℝ ↦ ∑ x : S, rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u))
        (fun _ ↦ 1) (Ioo 0 (T : ℝ)) := fun u hu ↦ by
      have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hlt : (Real.toNNReal u : ℝ) < harmonicTime (n k) := hcoe.symm ▸ hu.2.trans_le hTk
      dsimp only
      rw [Finset.sum_eq_single (Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω)]
      · rw [rhoLambda_apply]
        have hmem : Real.toNNReal u ∈
            {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
              Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω =
                Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω} :=
          ⟨hlt, by simp [hcoe]⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
      · intro x _ hx; rw [rhoLambda_apply]
        rw [Set.indicator_of_notMem fun hmem ↦ hx (by simpa [hcoe] using hmem.2.symm)]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hrhs_cc : (∫ s, h s ∂nnrealLebesgue) =
        ∫ u in (0 : ℝ)..(T : ℝ), h (Real.toNNReal u) := by
      have h1 := integral_cc_of_nnrealDensity (ν := nnrealLebesgue) (ρ := fun _ ↦ 1)
        measurable_const (fun _ ↦ zero_le_one)
        (fun hB ↦ by simp) h
        (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
      simpa using h1
    have hint_eq : (∫ u in (0 : ℝ)..(T : ℝ),
        (∑ x : S, rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u)) * h (Real.toNNReal u)) =
        ∫ u in (0 : ℝ)..(T : ℝ), h (Real.toNNReal u) := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
        intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have h1 : (∑ x : S, rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u)) = 1 := hsum_one hu
      rw [h1, one_mul]
    rw [hsum_lam, hsum_cc, hint_eq, hrhs_cc, sub_self, abs_zero]
  rw [← ae_all_iff] at heach
  filter_upwards [heach] with z hz
  have hsnd_eq : (sndLambdaLFM (tupleLambda z) : Measure ℝ≥0) = nnrealLebesgue :=
    locallyFiniteMeasure_eq_of_forall_cc hEmb fun i j ↦ sub_eq_zero.mp (hz (i, j))
  refine disintegrateLambda_spec x₀ (tupleLambda z) fun B hB ↦ ?_
  have hpart : (univ : Set S) ×ˢ B = ⋃ x ∈ (Finset.univ : Finset S), ({x} : Set S) ×ˢ B := by
    ext ⟨y, s⟩; simp
  have hsum_meas : (∑ x : S, (fiberMeasure1 (tupleLambda z : Measure (S × ℝ≥0)) x :
      Measure ℝ≥0) B) = (tupleLambda z : Measure (S × ℝ≥0)) (univ ×ˢ B) := by
    simp_rw [fiberMeasure1_apply (tupleLambda z : Measure (S × ℝ≥0)) _ hB]
    rw [hpart, measure_biUnion_finset (fun x _ y _ hxy ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.1.symm ▸ h2.1))
      (fun _ _ ↦ (measurableSet_singleton _).prod hB)]
  rw [hsum_meas, show (univ : Set S) ×ˢ B = Prod.snd ⁻¹' B by ext ⟨_, _⟩; simp,
    ← Measure.map_apply measurable_snd hB]
  exact congrArg (fun μ : Measure ℝ≥0 ↦ μ B) hsnd_eq

private lemma ae_evol_L_rat {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar))
    (x₀ : S)
    (hae_lam : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleLambda z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (q : ℚ) (x : S),
        let t := Real.toNNReal (q : ℝ)
        probMass (tupleL z t) x = probMass (tupleL z 0) x -
          (∫ s in Icc (0 : ℝ) t,
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) +
          ∫ s in Icc (0 : ℝ) t, probMass (tupleL z (Real.toNNReal s)) x := by
  rw [ae_all_iff]; intro q
  rw [ae_all_iff]; intro x
  let t : ℝ≥0 := Real.toNNReal (q : ℝ)
  let IccExpr : ControlledTupleSpace S → ℝ := fun z ↦
    probMass (tupleL z t) x - probMass (tupleL z 0) x +
      (∫ s in Icc (0 : ℝ) t,
        probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) -
      ∫ s in Icc (0 : ℝ) t, probMass (tupleL z (Real.toNNReal s)) x
  let approxExpr : ℕ → ControlledTupleSpace S → ℝ := fun m z ↦
    probMass (tupleL z t) x - probMass (tupleL z 0) x +
      (∫ w, liftCc1 x (tentOuter t m) w ∂(tupleLambda z : Measure (S × ℝ≥0))) -
      ∫ u in (0 : ℝ)..(t : ℝ), probMass (tupleL z (Real.toNNReal u)) x
  have happrox_cont : ∀ m : ℕ, Continuous (approxExpr m) := fun m ↦
    ((((continuous_probMass x).comp ((continuous_eval_const t).comp continuous_tupleL)).sub
      ((continuous_probMass x).comp ((continuous_eval_const 0).comp continuous_tupleL))).add
      ((LocallyFiniteMeasure.continuous_integral (liftCc1 x (tentOuter t m))).comp
        continuous_tupleLambda)).sub
      ((continuous_intL t x).comp continuous_tupleL)
  have hb_det : ∀ (m : ℕ) (k : ℕ) (ω : Ω' k), (t : ℝ) ≤ harmonicTime (n k) →
      |approxExpr m (controlledTuple G hG (Xbar k) (mubar k) (hn k) ω)| ≤
        ((m : ℝ) + 1)⁻¹ +
          (t : ℝ) * (2 / ((stepIndex (harmonicTime (n k) - (t : ℝ)) : ℝ) + 2)) := by
    intro m k ω htk
    have ht_mem : (t : ℝ) ∈ Icc 0 (harmonicTime (n k)) := ⟨NNReal.coe_nonneg t, htk⟩
    have hev := probMass_controlledRevL_sub_zero (Xbar k) (n k) ω ht_mem x
    have ht_nn : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
    rw [ht_nn] at hev
    have hlam_eq : (∫ w, liftCc1 x (tentOuter t m) w
        ∂(controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0))) =
        ∫ s, tentOuter t m s ∂(fiberMeasure1
          (controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0) :=
      (integral_fiberMeasure1 _ x _).symm
    have htent_err := abs_integral_tentOuter_sub_le (measurable_rhoLambda (Xbar k) (n k) ω x)
      (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).1)
      (fun s ↦ (rhoLambda_bounds (Xbar k) (n k) ω x s).2)
      (fun hB ↦ fiberMeasure1_controlledRevLambda_eq (Xbar k) (n k) ω x hB) t m
    have hcomp_tent :
        (∫ u in (0 : ℝ)..(t : ℝ), rhoLambda (Xbar k) (n k) ω x (Real.toNNReal u)) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          ({x} : Set S).indicator (1 : S → ℝ)
            (Xbar k (stepIndex (harmonicTime (n k) - s) + 1) ω) := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
        intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hlt : (Real.toNNReal u : ℝ) < harmonicTime (n k) := hcoe.symm ▸ hu.2.trans_le htk
      rw [rhoLambda_apply]
      by_cases hx : Xbar k (stepIndex (harmonicTime (n k) - u) + 1) ω = x
      · have hmem : Real.toNNReal u ∈
            {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
              Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} :=
          ⟨hlt, by rw [hcoe]; exact hx⟩
        rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hx), Set.indicator_of_mem hmem]
        simp
      · have hnmem : Real.toNNReal u ∉
            {u_1 : ℝ≥0 | (u_1 : ℝ) < harmonicTime (n k) ∧
              Xbar k (stepIndex (harmonicTime (n k) - (u_1 : ℝ)) + 1) ω = x} :=
          fun hmem ↦ hx (by simpa [hcoe] using hmem.2)
        rw [Set.indicator_of_notMem (fun hmem ↦ hx (Set.mem_singleton_iff.mp hmem)),
          Set.indicator_of_notMem hnmem]
    rw [hcomp_tent] at htent_err
    let u : ℕ → PiLp 1 (fun _ : S ↦ ℝ) :=
      fun j ↦ WithLp.toLp 1 (probVec (empiricalMeasure (fun i ↦ Xbar k i ω) j))
    have hu : ∀ j, ‖u (j + 1) - u j‖ ≤ ((2 : ℝ≥0) : ℝ) / ((j : ℝ) + 2) := fun j ↦ by
      have h1 := l1Dist_empiricalMeasure_succ_le (fun i ↦ Xbar k i ω) j
      have hnorm : ‖u (j + 1) - u j‖ = l1Dist (empiricalMeasure (fun i ↦ Xbar k i ω) (j + 1))
          (empiricalMeasure (fun i ↦ Xbar k i ω) j) := by
        rw [PiLp.norm_eq_of_L1, l1Dist_eq_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp [u, Real.norm_eq_abs]
      rw [hnorm]
      exact h1
    have hdisc := norm_integral_harmonicInterp_leftGridTime_sub_le hu (n k) (NNReal.coe_nonneg t)
    have hL_eval : ∀ r : ℝ≥0, probMass (controlledRevL (Xbar k) (n k) ω r) x =
        (harmonicInterp u (harmonicTime (n k) - (r : ℝ))) x := fun r ↦ by
      change probVec (probHarmonicTimeRev (fun i ↦ empiricalMeasure (fun j ↦ Xbar k j ω) i)
        (n k) (r : ℝ)) x = _
      rw [probVec_probHarmonicTimeRev, harmonicTimeRev_of_nonneg _ _ (NNReal.coe_nonneg r)]
      by_cases hle : harmonicTime (n k) - (r : ℝ) ≤ 0
      · simp [u, harmonicInterp_of_nonpos _ hle]
      · push Not at hle; simp [u, harmonicInterp_of_nonneg _ hle.le]
    have hleft_disc : (∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
        probMass (controlledRevL (Xbar k) (n k) ω
          (Real.toNNReal (harmonicTime (n k) - leftGridTime s))) x) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          probMass (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s)) x) =
        ((∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
          harmonicInterp u (leftGridTime s)) -
          ∫ s in (0 : ℝ)..(t : ℝ), harmonicInterp u (harmonicTime (n k) - s)) x := by
      have h1 : ∀ s ∈ uIoc (harmonicTime (n k) - (t : ℝ)) (harmonicTime (n k)),
          probMass (controlledRevL (Xbar k) (n k) ω
            (Real.toNNReal (harmonicTime (n k) - leftGridTime s))) x =
            (harmonicInterp u (leftGridTime s)) x := fun s hs ↦ by
        rw [uIoc_of_le (by linarith [NNReal.coe_nonneg t])] at hs
        have hnn : 0 ≤ harmonicTime (n k) - leftGridTime s :=
          sub_nonneg.mpr ((leftGridTime_le ((sub_nonneg.mpr htk).trans hs.1.le)).trans hs.2)
        rw [hL_eval, Real.coe_toNNReal _ hnn, sub_sub_cancel]
      have h2 : ∀ s ∈ uIoc (0 : ℝ) (t : ℝ),
          probMass (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s)) x =
            (harmonicInterp u (harmonicTime (n k) - s)) x := fun s hs ↦ by
        rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
        rw [hL_eval, Real.coe_toNNReal s hs.1.le]
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h1),
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h2)]
      have hi1 : IntervalIntegrable (fun s ↦ harmonicInterp u (leftGridTime s)) volume
          (harmonicTime (n k) - (t : ℝ)) (harmonicTime (n k)) := by
        simpa using intervalIntegrable_comp_stepIndex u (harmonicTime (n k) - (t : ℝ))
          (harmonicTime (n k))
      have hi2 : IntervalIntegrable (fun s ↦ harmonicInterp u (harmonicTime (n k) - s)) volume
          0 (t : ℝ) :=
        ((continuous_harmonicInterp u).comp (continuous_const.sub continuous_id)).intervalIntegrable
          _ _
      let proj : PiLp 1 (fun _ : S ↦ ℝ) →L[ℝ] ℝ := PiLp.proj 1 (fun _ : S ↦ ℝ) x
      change (∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
          proj (harmonicInterp u (leftGridTime s))) -
          (∫ s in (0 : ℝ)..(t : ℝ), proj (harmonicInterp u (harmonicTime (n k) - s))) =
        proj ((∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
          harmonicInterp u (leftGridTime s)) -
          ∫ s in (0 : ℝ)..(t : ℝ), harmonicInterp u (harmonicTime (n k) - s))
      rw [proj.intervalIntegral_comp_comm hi1, proj.intervalIntegral_comp_comm hi2,
        ← proj.map_sub]
    have hcoord_disc : |(∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
        probMass (controlledRevL (Xbar k) (n k) ω
          (Real.toNNReal (harmonicTime (n k) - leftGridTime s))) x) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          probMass (controlledRevL (Xbar k) (n k) ω (Real.toNNReal s)) x)| ≤
        (t : ℝ) * (2 / ((stepIndex (harmonicTime (n k) - (t : ℝ)) : ℝ) + 2)) := by
      rw [hleft_disc]
      change ‖((∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
          harmonicInterp u (leftGridTime s)) -
          ∫ s in (0 : ℝ)..(t : ℝ), harmonicInterp u (harmonicTime (n k) - s)) x‖ ≤ _
      exact (PiLp.norm_apply_le _ x).trans (by simpa using hdisc)
    dsimp only [approxExpr, tupleL_controlledTuple, tupleLambda_controlledTuple]
    rw [hev, hlam_eq]
    have hsplit : (-(∫ s in (0 : ℝ)..(t : ℝ), ({x} : Set S).indicator (1 : S → ℝ)
          (Xbar k (stepIndex (harmonicTime (n k) - s) + 1) ω)) +
        ∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
          probMass (controlledRevL (Xbar k) (n k) ω
            (Real.toNNReal (harmonicTime (n k) - leftGridTime s))) x) +
        (∫ s, tentOuter t m s ∂(fiberMeasure1
          (controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0)) -
        (∫ u in (0 : ℝ)..(t : ℝ),
          probMass (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x) =
        ((∫ s, tentOuter t m s ∂(fiberMeasure1
          (controlledRevLambda (Xbar k) (n k) ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0)) -
          ∫ s in (0 : ℝ)..(t : ℝ), ({x} : Set S).indicator (1 : S → ℝ)
            (Xbar k (stepIndex (harmonicTime (n k) - s) + 1) ω)) +
        ((∫ s in (harmonicTime (n k) - (t : ℝ))..harmonicTime (n k),
            probMass (controlledRevL (Xbar k) (n k) ω
              (Real.toNNReal (harmonicTime (n k) - leftGridTime s))) x) -
          ∫ u in (0 : ℝ)..(t : ℝ),
            probMass (controlledRevL (Xbar k) (n k) ω (Real.toNNReal u)) x) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add htent_err hcoord_disc)
  have hae_m : ∀ m : ℕ, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      |approxExpr m z| ≤ ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    let err : ℕ → ℝ := fun k ↦
      (t : ℝ) * (2 / ((stepIndex (harmonicTime (n k) - (t : ℝ)) : ℝ) + 2))
    have herr_0 : Tendsto err atTop (𝓝 0) := by
      have hstep := (tendsto_stepIndex_atTop.comp
        ((tendsto_harmonicTime_atTop.comp hn_top).atTop_add
          (tendsto_const_nhds (x := -(t : ℝ)))))
      have hinv : Tendsto (fun k ↦ ((stepIndex (harmonicTime (n k) - (t : ℝ)) : ℝ) + 2)⁻¹)
          atTop (𝓝 0) := by
        simpa [Function.comp_def, ← sub_eq_add_neg] using tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hstep).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa [err, div_eq_mul_inv] using
        (tendsto_const_nhds (x := (t : ℝ))).mul ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
    let Φm : ControlledTupleSpace S → ℝ := fun z ↦ max (|approxExpr m z| - ((m : ℝ) + 1)⁻¹) 0
    have hΦm_cont : Continuous Φm :=
      ((continuous_abs.comp (happrox_cont m)).sub continuous_const).max continuous_const
    have hae_zero := ae_eq_zero_of_tendsto_ae_bound
      (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
      (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
      (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      (fun _ ↦ rfl) hQ hΦm_cont herr_0 (by
        filter_upwards [(tendsto_harmonicTime_atTop.comp hn_top).eventually_ge_atTop (t : ℝ)]
          with k htk
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        have h1 := hb_det m k ω htk
        dsimp [Φm]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (by positivity))
    filter_upwards [hae_zero] with z hz
    dsimp [Φm] at hz
    have hle := le_max_left (|approxExpr m z| - ((m : ℝ) + 1)⁻¹) 0
    linarith [hz]
  rw [← ae_all_iff] at hae_m
  filter_upwards [hae_lam, hae_m] with z hz_lam hz_m
  have hrho_m :
      Measurable (fun s : ℝ≥0 ↦ probMass (disintegrateLambda x₀ (tupleLambda z) s) x) :=
    ((measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z))) x)
  have htent_z : ∀ m : ℕ,
      |(∫ w, liftCc1 x (tentOuter t m) w ∂(tupleLambda z : Measure (S × ℝ≥0))) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x| ≤
        ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    rw [← integral_fiberMeasure1 _ x (tentOuter t m)]
    exact abs_integral_tentOuter_sub_le hrho_m
      (fun s ↦ probMass_nonneg _ x) (fun s ↦ probMass_le_one _ x)
      (fun {B} hB ↦ (fiberMeasure1_apply _ x hB).trans (hz_lam x hB)) t m
  have hdiff_le : ∀ m : ℕ, |IccExpr z| ≤ 2 * ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    have heq_sub : IccExpr z = approxExpr m z +
        ((∫ s in (0 : ℝ)..(t : ℝ),
          probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) -
          ∫ w, liftCc1 x (tentOuter t m) w ∂(tupleLambda z : Measure (S × ℝ≥0))) := by
      dsimp only [IccExpr, approxExpr]
      have h1 : (∫ s in Icc (0 : ℝ) t,
          probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) =
          ∫ s in (0 : ℝ)..(t : ℝ),
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      have h2 : (∫ s in Icc (0 : ℝ) t, probMass (tupleL z (Real.toNNReal s)) x) =
          ∫ u in (0 : ℝ)..(t : ℝ), probMass (tupleL z (Real.toNNReal u)) x := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      rw [h1, h2]; ring
    rw [heq_sub]
    calc |approxExpr m z +
          ((∫ s in (0 : ℝ)..(t : ℝ),
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) -
            ∫ w, liftCc1 x (tentOuter t m) w ∂(tupleLambda z : Measure (S × ℝ≥0)))|
        ≤ |approxExpr m z| +
            |(∫ s in (0 : ℝ)..(t : ℝ),
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) -
              ∫ w, liftCc1 x (tentOuter t m) w ∂(tupleLambda z : Measure (S × ℝ≥0))| :=
          abs_add_le _ _
      _ ≤ ((m : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ :=
          add_le_add (hz_m m) ((abs_sub_comm _ _).trans_le (htent_z m))
      _ = 2 * ((m : ℝ) + 1)⁻¹ := by ring
  have hIcc0 : IccExpr z = 0 := by
    have h2inv : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h2inv
      (fun m ↦ hdiff_le m)) (abs_nonneg _))
  dsimp only [IccExpr] at hIcc0
  linarith

/-- **Lemma 4.4 part `(b)` (`\ref{lem:charb}`, `\eqref{eq:eq617}`)**: $Q^*$-almost every weak
limit tuple satisfies the integral evolution equation for $\check{\mathbf{L}}^*$ driven by
$\check\Lambda^*$. -/
theorem ae_evol_L {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar))
    (x₀ : S)
    (hae_lam : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (x : S) {B : Set ℝ≥0}, MeasurableSet B →
        (tupleLambda z : Measure (S × ℝ≥0)) ({x} ×ˢ B) =
          ∫⁻ s in B, ENNReal.ofReal (probMass (disintegrateLambda x₀ (tupleLambda z) s) x)
            ∂nnrealLebesgue) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ (t : ℝ≥0) (x : S),
        probMass (tupleL z t) x = probMass (tupleL z 0) x -
          (∫ s in Icc (0 : ℝ) t,
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) +
          ∫ s in Icc (0 : ℝ) t, probMass (tupleL z (Real.toNNReal s)) x := by
  filter_upwards [ae_evol_L_rat P' hX hmu G hG hn hn_top hQ x₀ hae_lam] with z hz t x
  let lhsFn : ℝ≥0 → ℝ := fun u ↦ probMass (tupleL z u) x
  let rhsFn : ℝ≥0 → ℝ := fun u ↦ probMass (tupleL z 0) x -
    (∫ s in Icc (0 : ℝ) u,
      probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) +
    ∫ s in Icc (0 : ℝ) u, probMass (tupleL z (Real.toNNReal s)) x
  have hlhs_cont : Continuous lhsFn := (continuous_probMass x).comp (tupleL z).continuous
  have hrhs_cont : Continuous rhsFn := by
    have h1 : Continuous (fun u : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) u,
        probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) := by
      have hm_lam : Measurable (fun s : ℝ≥0 ↦
          probMass (disintegrateLambda x₀ (tupleLambda z) s) x) :=
        (measurable_iff_forall_probMass.mp (measurable_disintegrateLambda x₀ (tupleLambda z))) x
      refine Metric.continuous_iff.mpr fun u₀ ε hε ↦ ⟨ε / 2, half_pos hε, fun u hu ↦ ?_⟩
      rw [Real.dist_eq]
      have hsub_le : ∀ a b : ℝ≥0, a ≤ b →
          |(∫ s in Icc (0 : ℝ) b,
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x) -
            (∫ s in Icc (0 : ℝ) a,
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x)| ≤
            (b : ℝ) - (a : ℝ) := fun a b hab ↦ by
        have hi : ∀ c : ℝ≥0, IntegrableOn (fun s ↦
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x)
            (Icc (0 : ℝ) c) := fun c ↦ by
          refine ⟨(hm_lam.comp continuous_real_toNNReal.measurable).aestronglyMeasurable,
            HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_⟩
          filter_upwards with s
          rw [Real.norm_eq_abs, abs_of_nonneg (probMass_nonneg _ x)]
          exact probMass_le_one _ x
        have hunion : Icc (0 : ℝ) (b : ℝ) = Icc (0 : ℝ) a ∪ Ioc (a : ℝ) b :=
          (Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab)).symm
        have hdisj : Disjoint (Icc (0 : ℝ) (a : ℝ)) (Ioc (a : ℝ) b) :=
          disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
        have hIoc : IntegrableOn (fun s ↦
            probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x)
            (Ioc (a : ℝ) b) :=
          (hi b).mono_set fun _ hs ↦ ⟨(NNReal.coe_nonneg a).trans hs.1.le, hs.2⟩
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hi a) hIoc, add_sub_cancel_left,
          ← Real.norm_eq_abs]
        calc ‖∫ s in Ioc (a : ℝ) b,
              probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x‖
            ≤ ∫ s in Ioc (a : ℝ) b,
                ‖probMass (disintegrateLambda x₀ (tupleLambda z) (Real.toNNReal s)) x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioc (a : ℝ) b, (1 : ℝ) :=
              setIntegral_mono_on hIoc.norm (integrableOn_const measure_Ioc_lt_top.ne)
                measurableSet_Ioc fun s _ ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (probMass_nonneg _ x)]
                  exact probMass_le_one _ x
          _ = (b : ℝ) - (a : ℝ) := by
              simp [Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr hab)]
      rw [NNReal.dist_eq] at hu
      rcases le_total u u₀ with hle | hle
      · rw [abs_sub_comm]
        exact (hsub_le u u₀ hle).trans_lt (by linarith [(abs_sub_lt_iff.mp hu).2])
      · exact (hsub_le u₀ u hle).trans_lt (by linarith [(abs_sub_lt_iff.mp hu).1])
    have h2 : Continuous (fun u : ℝ≥0 ↦
        ∫ s in Icc (0 : ℝ) u, probMass (tupleL z (Real.toNNReal s)) x) := by
      have heq : (fun u : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) u, probMass (tupleL z (Real.toNNReal s)) x) =
          fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), probMass (tupleL z (Real.toNNReal s)) x := by
        ext u
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
      rw [heq]
      have hcont_int : Continuous (fun s : ℝ ↦ probMass (tupleL z (Real.toNNReal s)) x) :=
        (continuous_probMass x).comp ((tupleL z).continuous.comp continuous_real_toNNReal)
      exact (intervalIntegral.continuous_primitive (a := 0) (fun a b ↦
        hcont_int.intervalIntegrable a b)).comp NNReal.continuous_coe
    exact (continuous_const.sub h1).add h2
  exact congrFun (hlhs_cont.ext_on dense_range_rat_toNNReal hrhs_cont
    (fun _ ⟨q, hq⟩ ↦ hq ▸ hz q x)) t

/-- **Lemma 4.4 part `(g)` (`\ref{lem:charg}`)**: $Q^*$-almost every weak limit tuple satisfies
marginal balance $(\check{\boldsymbol{\mathcal{T}}}^*(t))_{(1)} =
(\check{\boldsymbol{\mathcal{T}}}^*(t))_{(2)} = \check{\mathbf{L}}^*(t)$, off-$A_+$
vanishing, and $2$-Lipschitz regularity of $\check{\boldsymbol{\mathcal{T}}}^*$. -/
theorem ae_traj_T {Ω' : ℕ → Type*} [∀ k, MeasurableSpace (Ω' k)]
    (P' : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (P' k)]
    {Xbar : ∀ k, ℕ → Ω' k → S} (hX : ∀ k j, Measurable (Xbar k j))
    {mubar : ∀ k, ℕ → Ω' k → ProbabilityMeasure S} (hmu : ∀ k j, Measurable (mubar k j))
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    (A : Matrix S S ℝ) (x₀ : S)
    (hchain : ∀ k, IsAdaptedControlledChain x₀ (P' k) (Xbar k) (mubar k))
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hn_top : Tendsto n atTop atTop)
    (hadm : ∀ k, IsSupportAdmissibleControl A (P' k) (Xbar k) (mubar k) (n k))
    {Qstar : ProbabilityMeasure (ControlledTupleSpace S)}
    (hQ : Tendsto (fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
      atTop (𝓝 Qstar)) :
    ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      (∀ t : ℝ≥0, fstProb (tupleT z t) = tupleL z t ∧ sndProb (tupleT z t) = tupleL z t) ∧
      (∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (tupleT z t) p = 0) ∧
      (∀ s t : ℝ≥0, l1Dist (tupleT z t) (tupleT z s) ≤ 2 * |(t : ℝ) - (s : ℝ)|) := by
  have hfst : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ t : ℝ≥0, fstProb (tupleT z t) = tupleL z t := by
    have hq : ∀ q : ℚ, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        fstProb (tupleT z (Real.toNNReal (q : ℝ))) = tupleL z (Real.toNNReal (q : ℝ)) := fun q ↦ by
      let t := Real.toNNReal (q : ℝ)
      let F : Set (ControlledTupleSpace S) := {z | fstProb (tupleT z t) = tupleL z t}
      have hclosed : IsClosed F := isClosed_eq
        (continuous_fstProb.comp ((continuous_eval_const t).comp continuous_tupleT))
        ((continuous_eval_const t).comp continuous_tupleL)
      exact ae_mem_of_isClosed_of_forall_ae
        (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
        (fun _ ↦ rfl) hQ hclosed fun k ↦ Filter.Eventually.of_forall fun ω ↦
          fstProb_controlledRevT (Xbar k) (n k) ω t
    rw [← ae_all_iff] at hq
    filter_upwards [hq] with z hz t
    exact congrFun ((continuous_fstProb.comp (tupleT z).continuous).ext_on dense_range_rat_toNNReal
      (tupleL z).continuous fun _ ⟨q, hq⟩ ↦ hq ▸ hz q) t
  have hsnd : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ t : ℝ≥0, sndProb (tupleT z t) = fstProb (tupleT z t) := by
    have hq : ∀ q : ℚ, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        sndProb (tupleT z (Real.toNNReal (q : ℝ))) =
          fstProb (tupleT z (Real.toNNReal (q : ℝ))) := fun q ↦ by
      let t := Real.toNNReal (q : ℝ)
      let Φ : ControlledTupleSpace S → ℝ := fun z ↦
        l1Dist (sndProb (tupleT z t)) (fstProb (tupleT z t))
      have hΦ_cont : Continuous Φ := by
        classical
        simp_rw [Φ, l1Dist_eq_sum]
        refine Finset.univ.induction_on (by simp only [Finset.sum_empty]; exact continuous_const)
          fun y s hy ih ↦ ?_
        simp_rw [Finset.sum_insert hy]
        refine (continuous_abs.comp ?_).add ih
        exact ((continuous_probMass y).comp (continuous_sndProb.comp
          ((continuous_eval_const t).comp continuous_tupleT))).sub
          ((continuous_probMass y).comp (continuous_fstProb.comp
            ((continuous_eval_const t).comp continuous_tupleT)))
      let b : ℕ → ℝ := fun k ↦ 2 / ((stepIndex (harmonicTime (n k) - (t : ℝ)) : ℝ) + 1)
      have hb_tendsto : Tendsto b atTop (𝓝 0) := by
        have hstep := tendsto_stepIndex_atTop.comp
          ((tendsto_harmonicTime_atTop.comp hn_top).atTop_add (tendsto_const_nhds (x := -(t : ℝ))))
        have hinv : Tendsto (fun k ↦ ((stepIndex (harmonicTime (n k) - (t : ℝ)) : ℝ) + 1)⁻¹)
            atTop (𝓝 0) := by
          simpa [Function.comp_def, ← sub_eq_add_neg] using tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hstep).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa [b, div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
      have hae0 := ae_eq_zero_of_tendsto_ae_bound
        (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
        (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
        (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
        (fun _ ↦ rfl) hQ hΦ_cont hb_tendsto (by
          filter_upwards [(tendsto_harmonicTime_atTop.comp hn_top).eventually_ge_atTop (t : ℝ)]
            with k htk
          refine Filter.Eventually.of_forall fun ω ↦ ?_
          dsimp only [Φ, tupleT_controlledTuple]
          rw [abs_of_nonneg (l1Dist_nonneg _ _)]
          exact l1Dist_sndProb_fstProb_controlledRevT_le (Xbar k) (n k) ω htk)
      filter_upwards [hae0] with z hz
      exact l1Dist_eq_zero_iff.mp hz
    rw [← ae_all_iff] at hq
    filter_upwards [hq] with z hz t
    exact congrFun ((continuous_sndProb.comp (tupleT z).continuous).ext_on dense_range_rat_toNNReal
      (continuous_fstProb.comp (tupleT z).continuous) fun _ ⟨q, hq⟩ ↦ hq ▸ hz q) t
  have hoff : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (tupleT z t) p = 0 := by
    have hqp : ∀ q : ℚ, ∀ p : S × S, p ∉ posSupport A →
        ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
          probMass (tupleT z (Real.toNNReal (q : ℝ))) p = 0 := fun q p hp ↦ by
      let t := Real.toNNReal (q : ℝ)
      let Φ : ControlledTupleSpace S → ℝ := fun z ↦ probMass (tupleT z t) p
      have hΦ_cont : Continuous Φ :=
        (continuous_probMass p).comp ((continuous_eval_const t).comp continuous_tupleT)
      let b : ℕ → ℝ := fun k ↦ ((n k + 1 : ℕ) : ℝ)⁻¹
      have hb_tendsto : Tendsto b atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hn_top).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))) |>.congr fun k ↦ by simp [b, Nat.cast_add]
      refine ae_eq_zero_of_tendsto_ae_bound
        (ξ := fun k ↦ controlledTuple G hG (Xbar k) (mubar k) (hn k))
        (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
        (Qs := fun k ↦ controlledTupleLaw G hG (P' k) (hX k) (hmu k) (hn k))
        (fun _ ↦ rfl) hQ hΦ_cont hb_tendsto ?_
      filter_upwards with k
      filter_upwards [ae_probMass_controlledRevT_off_posSupport_le (hchain k) (hadm k)] with ω hω
      dsimp only [Φ, tupleT_controlledTuple]
      rw [abs_of_nonneg (probMass_nonneg _ p)]
      exact hω t p hp
    have hq_all : ∀ q : ℚ, ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
        ∀ p : S × S, p ∉ posSupport A → probMass (tupleT z (Real.toNNReal (q : ℝ))) p = 0 := by
      intro q; rw [ae_all_iff]; intro p
      by_cases hp : p ∉ posSupport A
      · exact Filter.Eventually.mono (hqp q p hp) fun z hz _ ↦ hz
      · exact Filter.Eventually.of_forall fun z h ↦ absurd h hp
    rw [← ae_all_iff] at hq_all
    filter_upwards [hq_all] with z hz t p hp
    exact congrFun (((continuous_probMass p).comp (tupleT z).continuous).ext_on
      dense_range_rat_toNNReal continuous_const fun _ ⟨q, hq⟩ ↦ hq ▸ hz q p hp) t
  have hlip : ∀ᵐ z ∂(Qstar : Measure (ControlledTupleSpace S)),
      ∀ s t : ℝ≥0, l1Dist (tupleT z t) (tupleT z s) ≤ 2 * |(t : ℝ) - (s : ℝ)| := by
    let F_lip : Set (ControlledTupleSpace S) := tupleT ⁻¹' compactL1LipschitzPaths (S × S)
    have hclosed : IsClosed F_lip :=
      (isCompact_compactL1LipschitzPaths (S × S)).isClosed.preimage continuous_tupleT
    exact ae_mem_of_isClosed_of_forall_ae
      (fun k ↦ measurable_controlledTuple G hG (hX k) (hmu k) (hn k))
      (fun _ ↦ rfl) hQ hclosed fun k ↦ Filter.Eventually.of_forall fun ω s t ↦
        l1Dist_controlledRevT_le (Xbar k) (n k) ω s t
  filter_upwards [hfst, hsnd, hoff, hlip] with z hz_fst hz_snd hz_off hz_lip
  exact ⟨fun t ↦ ⟨hz_fst t, (hz_snd t).trans (hz_fst t)⟩, hz_off, hz_lip⟩

end WeakLimitHelpersPart1

section HatPartitionOfUnity

/-- Continuous piecewise-linear hat function of radius `Δ > 0` centered at `(i : ℝ) * Δ`. -/
noncomputable def hatBasis (Δ : ℝ) (i : ℕ) (s : ℝ) : ℝ := max 0 (1 - |s - (i : ℝ) * Δ| / Δ)

theorem hatBasis_nonneg (Δ : ℝ) (i : ℕ) (s : ℝ) : 0 ≤ hatBasis Δ i s := le_max_left _ _

theorem hatBasis_le_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (i : ℕ) (s : ℝ) : hatBasis Δ i s ≤ 1 := by
  refine max_le zero_le_one ?_
  linarith [div_nonneg (abs_nonneg (s - (i : ℝ) * Δ)) hΔ]

theorem continuous_hatBasis (Δ : ℝ) (i : ℕ) : Continuous (hatBasis Δ i) :=
  continuous_const.max <| continuous_const.sub <|
    ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const Δ)

theorem hatBasis_eq_zero_of_abs_sub_ge {Δ : ℝ} (hΔ : 0 < Δ) {i : ℕ} {s : ℝ}
    (hs : Δ ≤ |s - (i : ℝ) * Δ|) : hatBasis Δ i s = 0 := by
  dsimp [hatBasis]
  have h1 : 1 ≤ |s - (i : ℝ) * Δ| / Δ := (one_le_div hΔ).mpr hs
  exact max_eq_left (by linarith)

theorem sum_hatBasis_eq_one {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsN : s ≤ (N : ℝ) * Δ) :
    ∑ i ∈ Finset.range (N + 1), hatBasis Δ i s = 1 := by
  rcases eq_or_lt_of_le hsN with rfl | hltN
  · rw [Finset.sum_eq_single N]
    · simp [hatBasis]
    · intro i hi hne
      have hiN : i + 1 ≤ N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      refine hatBasis_eq_zero_of_abs_sub_ge hΔ ?_
      have hge : ((i + 1 : ℕ) : ℝ) * Δ ≤ (N : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hiN) hΔ.le
      rw [abs_of_nonneg (by push_cast at hge ⊢; linarith)]
      push_cast at hge ⊢; linarith
    · intro hN; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hN
  · let k : ℕ := Nat.floor (s / Δ)
    have hk_lt : k < N := (Nat.floor_lt (div_nonneg hs0 hΔ.le)).mpr ((div_lt_iff₀ hΔ).mpr hltN)
    have hk_le_s : (k : ℝ) * Δ ≤ s := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hs0 hΔ.le))
    have hs_lt_k1 : s < ((k + 1 : ℕ) : ℝ) * Δ :=
      (div_lt_iff₀ hΔ).mp (by push_cast; exact Nat.lt_floor_add_one (s / Δ))
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hzero : ∀ i ∈ Finset.range (N + 1), i ∉ ({k, k + 1} : Finset ℕ) →
        hatBasis Δ i s = 0 := fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      refine hatBasis_eq_zero_of_abs_sub_ge hΔ ?_
      rcases lt_or_gt_of_ne hi.1 with hik | hki
      · have hi1 : i + 1 ≤ k := hik
        have hge : ((i + 1 : ℕ) : ℝ) * Δ ≤ (k : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi1) hΔ.le
        rw [abs_of_nonneg (by push_cast at hge ⊢; linarith)]
        push_cast at hge ⊢; linarith
      · have hk2 : k + 2 ≤ i := by omega
        have hge : ((k + 2 : ℕ) : ℝ) * Δ ≤ (i : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk2) hΔ.le
        have hsk1 : s < ((k : ℝ) + 1) * Δ := by simpa [Nat.cast_add, Nat.cast_one] using hs_lt_k1
        have hge' : ((k : ℝ) + 2) * Δ ≤ (i : ℝ) * Δ := by simpa [Nat.cast_add] using hge
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    rw [← Finset.sum_subset (show ({k, k + 1} : Finset ℕ) ⊆ Finset.range (N + 1) by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption) hzero,
      Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self k))]
    have h1 : hatBasis Δ k s = 1 - (s - (k : ℝ) * Δ) / Δ := by
      dsimp [hatBasis]
      rw [abs_of_nonneg (sub_nonneg.mpr hk_le_s)]
      have hle1 : (s - (k : ℝ) * Δ) / Δ ≤ 1 :=
        (div_le_one hΔ).mpr (by push_cast at hs_lt_k1; linarith)
      exact max_eq_right (by linarith)
    have h2 : hatBasis Δ (k + 1) s = (s - (k : ℝ) * Δ) / Δ := by
      dsimp [hatBasis]
      have hdiff : ((k + 1 : ℕ) : ℝ) * Δ - s = Δ - (s - (k : ℝ) * Δ) := by push_cast; ring
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_lt_k1.le), hdiff]
      have heq : 1 - (Δ - (s - (k : ℝ) * Δ)) / Δ = (s - (k : ℝ) * Δ) / Δ := by
        field_simp; ring
      rw [heq]
      exact max_eq_right (div_nonneg (sub_nonneg.mpr hk_le_s) hΔ.le)
    rw [h1, h2]; ring

/-- Uniform piecewise-linear interpolation error bound on `[0, N * Δ]` for Lipschitz functions. -/
theorem abs_sub_sum_mul_hatBasis_le {g : ℝ → ℝ} {L Δ : ℝ} (hΔ : 0 < Δ) (hL : 0 ≤ L) (N : ℕ)
    (hg : ∀ s t : ℝ, |g s - g t| ≤ L * |s - t|) {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ (N : ℝ) * Δ) :
    |g s - ∑ i ∈ Finset.range (N + 1), g ((i : ℝ) * Δ) * hatBasis Δ i s| ≤ L * Δ := by
  have hsum1 := sum_hatBasis_eq_one hΔ N hs0 hsN
  have hrew : g s - ∑ i ∈ Finset.range (N + 1), g ((i : ℝ) * Δ) * hatBasis Δ i s =
      ∑ i ∈ Finset.range (N + 1), (g s - g ((i : ℝ) * Δ)) * hatBasis Δ i s := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), |(g s - g ((i : ℝ) * Δ)) * hatBasis Δ i s|
      ≤ ∑ i ∈ Finset.range (N + 1), (L * Δ) * hatBasis Δ i s := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hatBasis_nonneg Δ i s)]
        by_cases hlt : |s - (i : ℝ) * Δ| < Δ
        · exact mul_le_mul_of_nonneg_right
            ((hg s ((i : ℝ) * Δ)).trans (mul_le_mul_of_nonneg_left hlt.le hL))
            (hatBasis_nonneg Δ i s)
        · push Not at hlt
          rw [hatBasis_eq_zero_of_abs_sub_ge hΔ hlt, mul_zero, mul_zero]
    _ = L * Δ := by rw [← Finset.mul_sum, hsum1, mul_one]

end HatPartitionOfUnity

end Papers.arxiv_2304_01384
