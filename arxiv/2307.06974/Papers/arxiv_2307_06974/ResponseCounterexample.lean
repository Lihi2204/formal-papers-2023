module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v1), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06974.OrnsteinUhlenbeck

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Switched OU Process Witness and Diffusion Errata Counterexamples (`arXiv:2307.06974v1`)

Provides a non-vacuous joint instantiation of the Section 3 switched semigroup boundary limits and
resolvent stopping formula on the 1D Ornstein–Uhlenbeck diffusion (`ou_adaptedProcess_witness`),
together with genuine OU diffusion counterexamples refuting the literal Eq. (3.17)
(`\label{eq:LRTtauE}`, `resilience.tex` line 288) identity missing $\lambda^{-1}$
(`errata_eq_LRTtauE_counterexample`), Eq. (2.6) (`\label{eq:EpoS}`,
`errata_eq_EpoS_ou_counterexample`), and Eq. (2.4) (`\label{def:Resolvent}`,
`errata_def_Resolvent_ou_counterexample`).

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.ou_adaptedProcess_witness`: non-vacuous instantiation of initial value,
  resolvent representation, and asymptotic stationarity for the switched OU process.
* `Papers.arxiv_2307_06974.errata_eq_LRTtauE_counterexample`: genuine OU diffusion counterexample
  to the literal Eq. (3.17) missing $\lambda^{-1}$.
* `Papers.arxiv_2307_06974.errata_eq_EpoS_ou_counterexample`: OU semigroup/density
  counterexample to the literal Eq. (2.6).
* `Papers.arxiv_2307_06974.errata_def_Resolvent_ou_counterexample`: OU semigroup counterexample
  to the literal Eq. (2.4) on a smooth integrable observable.

## Source correspondence & errata

Compiled source `resilience.tex` (`arXiv:2307.06974v1`):
* `\label{def:Resolvent}` (line 162, Eq. (2.4)): `errata_def_Resolvent_ou_counterexample`.
* `\label{eq:EpoS}` (line 170, Eq. (2.6)): `errata_eq_EpoS_ou_counterexample`.
* `\label{eq:ES0inf}`, `\label{eq:S10tau}` (lines 187–225): `ou_adaptedProcess_witness`.
* `\label{eq:LRTtauE}` (line 288, Eq. (3.17)): literally omits $\lambda^{-1}$, equating
  $\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0}$ with $\mathbb{E}_{\bar{p}_{\epsilon_0,
  \alpha_0}}[r_\epsilon[\bar{p}_{\epsilon_0,\alpha_0}](X(0))\,S(X_{\epsilon_0,\alpha_0}(\tau))]$
  (which actually equals $\lambda\,\Delta_\epsilon \bar{S}^\tau_{\epsilon_0,\alpha_0}$). Disproved
  at $\lambda = 2$ in `errata_eq_LRTtauE_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section OrnsteinUhlenbeckProcessAndErrata

private def e1 : StateSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma e1_symm_eq (u : ℝ) : e1.symm u = WithLp.toLp 2 (fun _ : Fin 1 ↦ u) := rfl

private lemma continuous_e1_symm : Continuous (e1.symm : ℝ → StateSpace 1) := by
  rw [show (e1.symm : ℝ → StateSpace 1) = fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u) from
    funext e1_symm_eq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma measurePreserving_e1 : MeasurePreserving e1 volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma eucPartial_zero_comp {d : ℕ} {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {g' : ℝ} (i : Fin d) (hg : HasDerivAt g g' (x i)) :
    eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y i)) x = g' := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
  have hL_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) = L := by
    ext y; simp [L, EuclideanSpace.inner_single_left]
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) L x := by
    simpa only [← hL_eq] using L.hasFDerivAt
  have hcomp := (hg.hasFDerivAt.comp x hL).fderiv
  change fderiv ℝ (g ∘ fun y ↦ y i) x (EuclideanSpace.single i 1) = g'
  rw [hcomp]; simp [L]

private lemma continuous_ouKernelArg (ε : StressorSpace 1) (α : AdaptationSpace 1) (w : ℝ) :
    Continuous (fun p : ℝ × StateSpace 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
      ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) p.1 (p.2 0) +
        Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 p.1) * w)) := by
  have hm_cont : Continuous (fun p : ℝ × StateSpace 1 ↦
      ornsteinUhlenbeckMean (Real.exp (α 0)) (ε 0) p.1 (p.2 0)) := by
    simp only [ornsteinUhlenbeckMean_def]
    exact continuous_const.add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).sub
          continuous_const))
  have hv_cont : Continuous (fun p : ℝ × StateSpace 1 ↦
      Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α 0)) 1 p.1)) := by
    simp only [ornsteinUhlenbeckVar_def]
    exact Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))))))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ hm_cont.add (hv_cont.mul continuous_const))

/-- Non-vacuous joint instantiation of the Section 3 switched semigroup boundary limits and
resolvent stopping formula on the 1D Ornstein–Uhlenbeck diffusion (`ε₀ = 0`, `ε₁ = 1`, `α₀ = 0`,
`α₁ = 1`, `λ = 2`, and bounded smooth success observable $S(x) = \frac{1}{2} +
\frac{1}{\pi}\arctan(x^{(0)})$). -/
theorem ou_adaptedProcess_witness :
    let ε₀ : StressorSpace 1 := 0
    let ε₁ : StressorSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let α₀ : AdaptationSpace 1 := 0
    let α₁ : AdaptationSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lam : ℝ := 2
    let S : StateSpace 1 → ℝ := fun x ↦ 1 / 2 + Real.pi⁻¹ * Real.arctan (x 0)
    let μ₀ : Measure (StateSpace 1) := lebesgueDensityMeasure (ouStationaryDensity1D ε₀ α₀)
    adaptedProcessExpectation ouSemigroup1D μ₀ lam ε₁ α₀ α₁ S 0 =
        stationaryMean (ouStationaryDensity1D ε₀ α₀) S ∧
      expectedAtAdaptation ouSemigroup1D μ₀ lam ε₁ α₀ S =
        expectedAtAdaptationResolvent ouSemigroup1D (ouStationaryDensity1D ε₀ α₀) lam ε₁ α₀ S ∧
      Tendsto (adaptedProcessExpectation ouSemigroup1D μ₀ lam ε₁ α₀ α₁ S) atTop
        (𝓝 (stationaryMean (ouStationaryDensity1D ε₁ α₁) S)) := by
  intro ε₀ ε₁ α₀ α₁ lam S μ₀
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_meas : Measurable S := hS_cont.measurable
  have hbdd : ∃ M, ∀ y, |S y| ≤ M := ⟨1, fun y ↦ by
    have ha : |Real.arctan (y 0)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (y 0)).le,
        (Real.arctan_lt_pi_div_two (y 0)).le⟩
    have h1 : |Real.pi⁻¹ * Real.arctan (y 0)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      calc Real.pi⁻¹ * |Real.arctan (y 0)| ≤ Real.pi⁻¹ * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left ha (inv_pos.mpr Real.pi_pos).le
        _ = 1 / 2 := by field_simp
    dsimp [S]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num)]; linarith)⟩
  obtain ⟨M, hM⟩ := hbdd
  have hP₀ := isMarkovSemigroup_ouSemigroup1D ε₁ α₀
  have hP₁ := isMarkovSemigroup_ouSemigroup1D ε₁ α₁
  have h0 := adaptedProcessExpectation_zero (Psem := ouSemigroup1D) (ε₁ := ε₁) (α₀ := α₀)
    (α₁ := α₁) hP₀.zero_eq_id (continuous_ouStationaryDensity1D ε₀ α₀)
    (ouStationaryDensity1D_pos ε₀ α₀) (integral_ouStationaryDensity1D_eq_one ε₀ α₀)
    lam hS_meas
  have hm_res : Measurable
      (fun p : ℝ × StateSpace 1 ↦ ∫ y, S y ∂(ouSemigroup1D ε₁ α₀ p.1 p.2)) :=
    (continuous_integral_ouSemigroup1D ε₁ α₀ hS_cont hM).measurable
  have hres := expectedAtAdaptation_eq_resolvent hP₀ (continuous_ouStationaryDensity1D ε₀ α₀)
    (ouStationaryDensity1D_pos ε₀ α₀) (integral_ouStationaryDensity1D_eq_one ε₀ α₀)
    (by norm_num : (0 : ℝ) < lam) hS_meas ⟨M, hM⟩ hm_res
  have hm_switch : ∀ t ≥ 0, AEStronglyMeasurable
      (fun s ↦ ∫ x, (∫ z, (∫ y, S y ∂(ouSemigroup1D ε₁ α₁ (t - s) z)) ∂(ouSemigroup1D ε₁ α₀ s x))
        ∂μ₀) (volume.restrict (Ioi (0 : ℝ))) := by
    intro t _
    let G : ℝ × StateSpace 1 → ℝ := fun q ↦ ∫ y, S y ∂(ouSemigroup1D ε₁ α₁ q.1 q.2)
    have hG_cont : Continuous G := continuous_integral_ouSemigroup1D ε₁ α₁ hS_cont hM
    have hG_bdd : ∀ q : ℝ × StateSpace 1, |G q| ≤ M := fun q ↦ by
      have : IsMarkovKernel (ouSemigroup1D ε₁ α₁ q.1) := isMarkovKernel_ouSemigroup1D ε₁ α₁ q.1
      calc |G q| ≤ ∫ y, ‖S y‖ ∂(ouSemigroup1D ε₁ α₁ q.1 q.2) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : StateSpace 1, M ∂(ouSemigroup1D ε₁ α₁ q.1 q.2) :=
            integral_mono (Integrable.of_bound hS_meas.aestronglyMeasurable M
              (Filter.Eventually.of_forall hM)).norm (integrable_const M) hM
        _ = M := by simp
    let H : ℝ × StateSpace 1 → ℝ :=
      fun p ↦ ∫ z, G (t - p.1, z) ∂(ouSemigroup1D ε₁ α₀ p.1 p.2)
    have hH_cont : Continuous H := by
      have heq : H = fun p ↦ ∫ w, G (t - p.1, WithLp.toLp 2 (fun _ : Fin 1 ↦
          ornsteinUhlenbeckMean (Real.exp (α₀ 0)) (ε₁ 0) p.1 (p.2 0) +
            Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α₀ 0)) 1 p.1) * w))
          ∂(gaussianReal 0 1) :=
        funext fun p ↦ integral_ouSemigroup1D ε₁ α₀ p.1 (fun z ↦ G (t - p.1, z)) p.2
      rw [heq]
      refine continuous_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
      · intro p
        have hcont_w : Continuous (fun w : ℝ ↦ G (t - p.1, WithLp.toLp 2 (fun _ : Fin 1 ↦
            ornsteinUhlenbeckMean (Real.exp (α₀ 0)) (ε₁ 0) p.1 (p.2 0) +
              Real.sqrt (ornsteinUhlenbeckVar (Real.exp (α₀ 0)) 1 p.1) * w))) :=
          hG_cont.comp (continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
            (continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul continuous_id))))
        exact hcont_w.aestronglyMeasurable
      · exact fun p ↦ Filter.Eventually.of_forall fun w ↦ by
          simpa [Real.norm_eq_abs] using hG_bdd _
      · exact Filter.Eventually.of_forall fun w ↦
          hG_cont.comp ((continuous_const.sub continuous_fst).prodMk
            (continuous_ouKernelArg ε₁ α₀ w))
    have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_lebesgueDensityMeasure
      (continuous_ouStationaryDensity1D ε₀ α₀) (ouStationaryDensity1D_pos ε₀ α₀)
      (integrable_of_integral_eq_one (integral_ouStationaryDensity1D_eq_one ε₀ α₀))
    have hs_cont : Continuous (fun s : ℝ ↦ ∫ x, H (s, x) ∂μ₀) :=
      continuous_of_dominated (bound := fun _ ↦ M)
        (fun s ↦ (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun s ↦ Filter.Eventually.of_forall fun x ↦ by
          have : IsMarkovKernel (ouSemigroup1D ε₁ α₀ s) := isMarkovKernel_ouSemigroup1D ε₁ α₀ s
          calc ‖H (s, x)‖ ≤ ∫ z, ‖G (t - s, z)‖ ∂(ouSemigroup1D ε₁ α₀ s x) :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : StateSpace 1, M ∂(ouSemigroup1D ε₁ α₀ s x) := by
                refine integral_mono (Integrable.of_bound
                  (hG_cont.comp ((continuous_const.sub continuous_const).prodMk
                    continuous_id)).aestronglyMeasurable M
                  (Filter.Eventually.of_forall fun z ↦ hG_bdd _)).norm
                  (integrable_const M) fun z ↦ hG_bdd _
            _ = M := by simp)
        (integrable_const M)
        (Filter.Eventually.of_forall fun x ↦
          hH_cont.comp (continuous_id.prodMk continuous_const))
    exact hs_cont.aestronglyMeasurable.restrict
  have htop := tendsto_adaptedProcessExpectation_atTop hP₀ hP₁
    (continuous_ouStationaryDensity1D ε₀ α₀) (ouStationaryDensity1D_pos ε₀ α₀)
    (integral_ouStationaryDensity1D_eq_one ε₀ α₀)
    (continuous_ouStationaryDensity1D ε₁ α₁) (ouStationaryDensity1D_pos ε₁ α₁)
    (integral_ouStationaryDensity1D_eq_one ε₁ α₁)
    (by norm_num : (0 : ℝ) < lam) hS_meas ⟨M, hM⟩ hm_switch
    (tendsto_integral_ouSemigroup1D ε₁ α₁ hS_cont hM)
  exact ⟨h0, hres, htop⟩

/-- **Counterexample to `\label{eq:LRTtauE}` (`resilience.tex`, line 288, Eq. (3.17))**:
On the unit-noise 1D Ornstein–Uhlenbeck diffusion (`ouDrift1D`, `ouStationaryDensity1D`,
`ouSemigroup1D`) at $(\epsilon_0, \alpha_0) = (0, 0)$, with adaptation rate $\lambda = 2$ and
bounded strictly increasing observable $S(x) = \frac{1}{2} + \frac{1}{\pi}\arctan(x^{(0)})$,
the resolvent correction satisfies $\Delta_\epsilon \bar{S}^\tau_{0,0} > 0$, while the literal
Eq. (3.17) expression $\mathbb{E}_{\bar{p}_{0,0}}[r_\epsilon[\bar{p}_{0,0}](X(0))\,S(X(\tau))]$
equals $2\,\Delta_\epsilon \bar{S}^\tau_{0,0} \ne \Delta_\epsilon \bar{S}^\tau_{0,0}$. -/
theorem errata_eq_LRTtauE_counterexample :
    let pbar₀ : StateSpace 1 → ℝ := ouStationaryDensity1D 0 0
    let S : StateSpace 1 → ℝ := fun x ↦ 1 / 2 + Real.pi⁻¹ * Real.arctan (x 0)
    let lam : ℝ := 2
    IsMarkovSemigroup (ouSemigroup1D 0 0) ∧
      (∀ x, fokkerPlanckOperator ouDrift1D 1 0 0 pbar₀ x = 0) ∧
      0 < linearResponseResolventCorrection ouDrift1D ouSemigroup1D lam 0 0 pbar₀ S 0 ∧
      (∫ t, (∫ x, (relativeLinearResponse ouDrift1D 0 0 pbar₀ 0 x *
          (∫ y, S y ∂(ouSemigroup1D 0 0 t x))) * pbar₀ x) ∂(expMeasure lam)) ≠
        linearResponseResolventCorrection ouDrift1D ouSemigroup1D lam 0 0 pbar₀ S 0 := by
  intro pbar₀ S lam
  have hP := isMarkovSemigroup_ouSemigroup1D 0 0
  have hfp : ∀ x, fokkerPlanckOperator ouDrift1D 1 0 0 pbar₀ x = 0 :=
    fokkerPlanckOperator_ouStationaryDensity1D_eq_zero 0 0
  have hp_pos : ∀ x, pbar₀ x ≠ 0 := fun x ↦ (ouStationaryDensity1D_pos 0 0 x).ne'
  have hp₀_eq : ∀ x : StateSpace 1,
      pbar₀ x = (1 / Real.sqrt Real.pi) * Real.exp (-(x 0) ^ 2) := fun x ↦ by
    simp [pbar₀, ouStationaryDensity1D_apply]
  have hp₀_le : ∀ x : StateSpace 1,
      |pbar₀ x| ≤ (1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := fun x ↦ by
    rw [hp₀_eq x, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x 0)]))
      (by positivity)
  have hL_eq : ∀ x : StateSpace 1,
      linearResponseOperator ouDrift1D 0 0 pbar₀ 0 x = 2 * (x 0) * pbar₀ x := fun x ↦ by
    have hδF : ∀ y : StateSpace 1, stressorPartialDrift ouDrift1D 0 0 0 y 0 = 1 := fun y ↦ by
      have hfun : (fun ε : StressorSpace 1 ↦ ouDrift1D ε 0 y 0) = fun ε ↦ -(y 0) + ε 0 := by
        ext ε; simp [ouDrift1D_apply]; ring
      rw [stressorPartialDrift_apply, hfun,
        eucPartial_zero_comp 0 (g := fun e : ℝ ↦ -(y 0) + e)
          ((hasDerivAt_id' (0 : ℝ)).const_add (-(y 0)))]
    have hfun : (fun y : StateSpace 1 ↦ pbar₀ y * stressorPartialDrift ouDrift1D 0 0 0 y 0) =
        fun y ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(y 0) ^ 2) := by
      ext y; rw [hδF y, mul_one, hp₀_eq y]
    have hg : HasDerivAt (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2))
        (-2 * (x 0) * ((1 / Real.sqrt Real.pi) * Real.exp (-(x 0) ^ 2))) (x 0) := by
      have hexp := (hasDerivAt_pow 2 (x 0)).neg.exp
      exact (hexp.const_mul (1 / Real.sqrt Real.pi)).congr_deriv (by norm_num; ring)
    rw [linearResponseOperator_apply, eucDiv_apply, Fin.sum_univ_one]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hfun, eucPartial_zero_comp 0 (g := fun u : ℝ ↦ (1 / Real.sqrt Real.pi) *
      Real.exp (-u ^ 2)) hg, hp₀_eq x]
    ring
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_meas : Measurable S := hS_cont.measurable
  have hbdd : ∃ M, ∀ y, |S y| ≤ M := ⟨1, fun y ↦ by
    have ha : |Real.arctan (y 0)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (y 0)).le,
        (Real.arctan_lt_pi_div_two (y 0)).le⟩
    have h1 : |Real.pi⁻¹ * Real.arctan (y 0)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      calc Real.pi⁻¹ * |Real.arctan (y 0)| ≤ Real.pi⁻¹ * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left ha (inv_pos.mpr Real.pi_pos).le
        _ = 1 / 2 := by field_simp
    dsimp [S]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num)]; linarith)⟩
  obtain ⟨M, hM⟩ := hbdd
  have hm : Measurable (fun p : ℝ × StateSpace 1 ↦ ∫ y, S y ∂(ouSemigroup1D 0 0 p.1 p.2)) :=
    (continuous_integral_ouSemigroup1D 0 0 hS_cont hM).measurable
  have hL_int : Integrable (linearResponseOperator ouDrift1D 0 0 pbar₀ 0) volume := by
    have hcont : Continuous (linearResponseOperator ouDrift1D 0 0 pbar₀ 0) := by
      rw [show linearResponseOperator ouDrift1D 0 0 pbar₀ 0 = fun x ↦ 2 * (x 0) * pbar₀ x from
        funext hL_eq]
      exact (by fun_prop : Continuous _).mul (continuous_ouStationaryDensity1D 0 0)
    refine integrable_of_bound_poly_gauss1D hcont (2 / Real.sqrt Real.pi) 1 fun x ↦ ?_
    rw [hL_eq x, abs_mul, abs_mul, abs_of_pos two_pos, pow_one]
    calc 2 * |x 0| * |pbar₀ x|
        ≤ 2 * (1 + |x 0|) * ((1 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2)) :=
          mul_le_mul (by linarith [abs_nonneg (x 0)]) (hp₀_le x) (abs_nonneg _) (by positivity)
      _ = (2 / Real.sqrt Real.pi) * (1 + |x 0|) * Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) := by ring
  have hres_pos :
      0 < linearResponseResolventCorrection ouDrift1D ouSemigroup1D lam 0 0 pbar₀ S 0 := by
    let Rfun : ℝ → ℝ := fun u ↦ semigroupResolvent ouSemigroup1D lam 0 0 S (e1.symm u)
    let G : ℝ → ℝ := fun u ↦ Rfun u * (2 * u * pbar₀ (e1.symm u))
    have hexp_int_Ioi : Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) * M)
        (volume.restrict (Ioi (0 : ℝ))) := by
      have : IsProbabilityMeasure (expMeasure lam) :=
        isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < lam)
      have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi
        (by norm_num : (0 : ℝ) < lam) (fun _ : ℝ ↦ (1 : ℝ))).mp
        (integrable_const 1)).const_mul (M * lam⁻¹)
      refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
      rw [smul_eq_mul, mul_one]; field_simp [show lam ≠ 0 by norm_num [lam]]
    have hR_cont : Continuous Rfun := by
      have heq : Rfun = fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) :=
        funext fun u ↦ semigroupResolvent_apply _ _ _ _ _ _
      rw [heq]
      refine continuous_of_dominated (bound := fun t ↦ Real.exp (-(lam * t)) * M) ?_ ?_
        hexp_int_Ioi ?_
      · intro u
        exact ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(lam * t))).mul
          (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable.restrict
      · refine fun u ↦ ae_of_all _ fun t ↦ ?_
        have : IsMarkovKernel (ouSemigroup1D 0 0 t) := isMarkovKernel_ouSemigroup1D 0 0 t
        have hm_le : |∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))| ≤ M :=
          (abs_integral_le_integral_abs).trans <|
            (integral_mono (Integrable.of_bound hS_meas.aestronglyMeasurable M
              (Filter.Eventually.of_forall hM)).norm (integrable_const M) hM).trans_eq (by simp)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hm_le (Real.exp_pos _).le
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        exact continuous_const.mul ((continuous_integral_ouSemigroup1D 0 0 hS_cont hM).comp
          (continuous_const.prodMk continuous_e1_symm))
    have hR_bdd : ∀ u : ℝ, |Rfun u| ≤ M / lam := fun u ↦ by
      dsimp [Rfun]
      rw [semigroupResolvent_apply]
      have hm_u : AEStronglyMeasurable
          (fun t ↦ ∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u)))
          (volume.restrict (Ioi (0 : ℝ))) :=
        (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
      exact abs_semigroupResolventFun_le hP (by norm_num : (0 : ℝ) < lam) hS_meas hM
        (e1.symm u) hm_u
    have hG_int : Integrable G volume := by
      have hL_r : Integrable (fun u : ℝ ↦ 2 * u * pbar₀ (e1.symm u)) volume := by
        have hcomp : (fun u : ℝ ↦ 2 * u * pbar₀ (e1.symm u)) =
            fun u ↦ linearResponseOperator ouDrift1D 0 0 pbar₀ 0 (e1.symm u) := by
          ext u; rw [hL_eq (e1.symm u)]; simp [e1_symm_eq]
        rw [hcomp]
        exact (measurePreserving_e1.symm.integrable_comp_emb e1.symm.measurableEmbedding).mpr hL_int
      refine (hL_r.norm.const_mul (M / lam)).mono'
        ((hR_cont.mul ((continuous_const.mul continuous_id).mul
          ((continuous_ouStationaryDensity1D 0 0).comp continuous_e1_symm))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hR_bdd u) (abs_nonneg _)
    have hR_diff_pos : ∀ u : ℝ, 0 < u → 0 < Rfun u - Rfun (-u) := by
      intro u hu
      have hsub_t : ∀ t > 0,
          0 < (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) -
            (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm (-u)))) := by
        intro t _
        rw [integral_ouSemigroup1D, integral_ouSemigroup1D]
        simp only [PiLp.zero_apply]
        let f1 : ℝ → ℝ := fun w ↦ S (WithLp.toLp 2 (fun _ : Fin 1 ↦
          ornsteinUhlenbeckMean (Real.exp 0) 0 t (e1.symm u 0) +
            Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w))
        let f2 : ℝ → ℝ := fun w ↦ S (WithLp.toLp 2 (fun _ : Fin 1 ↦
          ornsteinUhlenbeckMean (Real.exp 0) 0 t (e1.symm (-u) 0) +
            Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w))
        have harg_cont : ∀ v : ℝ, Continuous (fun w : ℝ ↦ S (WithLp.toLp 2 (fun _ : Fin 1 ↦
            ornsteinUhlenbeckMean (Real.exp 0) 0 t v +
              Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w))) := fun v ↦
          hS_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
            (continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul continuous_id)))
        have hf1_int : Integrable f1 (gaussianReal 0 1) :=
          Integrable.of_bound (harg_cont (e1.symm u 0)).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun _ ↦ hM _)
        have hf2_int : Integrable f2 (gaussianReal 0 1) :=
          Integrable.of_bound (harg_cont (e1.symm (-u) 0)).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun _ ↦ hM _)
        change 0 < ∫ w, f1 w ∂(gaussianReal 0 1) - ∫ w, f2 w ∂(gaussianReal 0 1)
        rw [← integral_sub hf1_int hf2_int]
        have hpos_w : ∀ w : ℝ, 0 < f1 w - f2 w := fun w ↦ by
          dsimp [f1, f2, S]
          have hlt : ornsteinUhlenbeckMean (Real.exp 0) 0 t (e1.symm (-u) 0) +
                Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w <
              ornsteinUhlenbeckMean (Real.exp 0) 0 t (e1.symm u 0) +
                Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w := by
            simp only [ornsteinUhlenbeckMean_apply, e1_symm_eq, PiLp.toLp_apply, sub_zero]
            have hexp : 0 < Real.exp (-Real.exp 0 * t) := Real.exp_pos _
            linarith [mul_pos hexp hu]
          have ha : Real.arctan (ornsteinUhlenbeckMean (Real.exp 0) 0 t (e1.symm (-u) 0) +
                Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w) <
              Real.arctan (ornsteinUhlenbeckMean (Real.exp 0) 0 t (e1.symm u 0) +
                Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w) :=
            (Real.arctan_mono hlt.le).lt_of_ne (fun h ↦ hlt.ne (Real.arctan_inj.mp h))
          have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
          simp only [ornsteinUhlenbeckMean_apply] at ha
          linarith [mul_lt_mul_of_pos_left ha hpi]
        rw [integral_pos_iff_support_of_nonneg_ae
          (Filter.Eventually.of_forall fun w ↦ (hpos_w w).le) (hf1_int.sub hf2_int)]
        have hsupp : Function.support (fun w ↦ f1 w - f2 w) = Set.univ :=
          Set.eq_univ_of_forall fun w ↦ (hpos_w w).ne'
        rw [hsupp, measure_univ]; exact one_pos
      have hint_u : ∀ v : ℝ, Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
          ∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm v))) (volume.restrict (Ioi (0 : ℝ))) := by
        intro v
        refine hexp_int_Ioi.mono'
          (((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(lam * t))).mul
            (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable.restrict)
          (ae_of_all _ fun t ↦ ?_)
        have : IsMarkovKernel (ouSemigroup1D 0 0 t) := isMarkovKernel_ouSemigroup1D 0 0 t
        have hm_le : |∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm v))| ≤ M :=
          (abs_integral_le_integral_abs).trans <|
            (integral_mono (Integrable.of_bound hS_meas.aestronglyMeasurable M
              (Filter.Eventually.of_forall hM)).norm (integrable_const M) hM).trans_eq (by simp)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hm_le (Real.exp_pos _).le
      dsimp [Rfun]
      rw [semigroupResolvent_apply, semigroupResolvent_apply,
        ← integral_sub (hint_u u) (hint_u (-u))]
      have hsub_eq : (fun t : ℝ ↦ Real.exp (-(lam * t)) *
          (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) -
          Real.exp (-(lam * t)) * (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm (-u))))) =
          fun t ↦ Real.exp (-(lam * t)) *
            ((∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) -
              (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm (-u))))) := by ext t; ring
      rw [hsub_eq]
      have hnn : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
          Real.exp (-(lam * t)) * ((∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) -
            (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm (-u))))) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        exact mul_nonneg (Real.exp_pos _).le (hsub_t t ht).le
      have hint_sub : Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
          ((∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) -
            (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm (-u)))))) (volume.restrict (Ioi (0 : ℝ))) :=
        ((hint_u u).sub (hint_u (-u))).congr (ae_of_all _ fun t ↦ by dsimp; ring)
      rw [integral_pos_iff_support_of_nonneg_ae hnn hint_sub]
      have hsub_set : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦ Real.exp (-(lam * t)) *
          ((∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm u))) -
            (∫ y, S y ∂(ouSemigroup1D 0 0 t (e1.symm (-u)))))) := fun t (ht : 0 < t) ↦
        (mul_pos (Real.exp_pos _) (hsub_t t ht)).ne'
      have hvol : (0 : ℝ≥0∞) < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by
        rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
        exact ENNReal.coe_lt_top.trans_le le_top
      exact hvol.trans_le (measure_mono hsub_set)
    have hp_symm : ∀ u : ℝ, pbar₀ (e1.symm (-u)) = pbar₀ (e1.symm u) := fun u ↦ by
      rw [hp₀_eq, hp₀_eq]; simp [e1_symm_eq]
    have hsum_pos : ∀ u : ℝ, u ≠ 0 → 0 < G u + G (-u) := fun u hu ↦ by
      have heq_G : G u + G (-u) = (Rfun u - Rfun (-u)) * (2 * u * pbar₀ (e1.symm u)) := by
        dsimp [G]; rw [hp_symm u]; ring
      rw [heq_G]
      rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
      · have h1 : Rfun u - Rfun (-u) < 0 := by
          have := hR_diff_pos (-u) (neg_pos.mpr hu_neg)
          rw [neg_neg] at this; linarith
        have h2 : 2 * u * pbar₀ (e1.symm u) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (ouStationaryDensity1D_pos 0 0 _)
        exact mul_pos_of_neg_of_neg h1 h2
      · have h1 : 0 < Rfun u - Rfun (-u) := hR_diff_pos u hu_pos
        have h2 : 0 < 2 * u * pbar₀ (e1.symm u) :=
          mul_pos (by linarith) (ouStationaryDensity1D_pos 0 0 _)
        exact mul_pos h1 h2
    have hsum_int_pos : 0 < ∫ u : ℝ, G u + G (-u) := by
      have hnn : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume] fun u : ℝ ↦ G u + G (-u) := by
        have hne : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by
          rw [show {u : ℝ | ¬u ≠ (0 : ℝ)} = {(0 : ℝ)} by ext u; simp]
          exact Real.volume_singleton)
        filter_upwards [hne] with u hu
        exact (hsum_pos u hu).le
      have hint_sum : Integrable (fun u : ℝ ↦ G u + G (-u)) volume :=
        hG_int.add hG_int.comp_neg
      rw [integral_pos_iff_support_of_nonneg_ae hnn hint_sum]
      have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ ↦ G u + G (-u)) :=
        fun u (hu : 0 < u) ↦ (hsum_pos u hu.ne').ne'
      have hvol : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by
        rw [Real.volume_Ioi]; simp
      exact hvol.trans_le (measure_mono hsupp)
    have hG_pos : 0 < ∫ u : ℝ, G u := by
      have h2G : ∫ u : ℝ, G u + G (-u) = 2 * ∫ u : ℝ, G u := by
        rw [integral_add hG_int hG_int.comp_neg, integral_neg_eq_self G, two_mul]
      linarith
    have hcor_eq : linearResponseResolventCorrection ouDrift1D ouSemigroup1D lam 0 0 pbar₀ S 0 =
        ∫ u : ℝ, G u := by
      rw [linearResponseResolventCorrection_def]
      have heq_x : (fun x : StateSpace 1 ↦ semigroupResolvent ouSemigroup1D lam 0 0 S x *
            linearResponseOperator ouDrift1D 0 0 pbar₀ 0 x) =
          fun x ↦ G (e1 x) := by
        ext x
        have he1x : e1.symm (e1 x) = x := e1.symm_apply_apply x
        dsimp [G, Rfun]; rw [he1x, hL_eq x]; rfl
      rw [heq_x, measurePreserving_e1.integral_comp']
    rw [hcor_eq]; exact hG_pos
  have hmuleq := integral_expMeasure_relativeLinearResponse_eq_mul_resolvent
    (F := ouDrift1D) (Psem := ouSemigroup1D) (ε₀ := 0) (α₀ := 0)
    hP (by norm_num : (0 : ℝ) < lam) hp_pos hS_meas ⟨M, hM⟩ hm 0 hL_int
  refine ⟨hP, hfp, hres_pos, ?_⟩
  rw [hmuleq]
  dsimp [lam]
  linarith

/-- **Semigroup counterexample to `\label{eq:EpoS}` (`resilience.tex`, line 170, Eq. (2.6))**:
On the unit-noise ($\sigma = 1$) 1D Ornstein–Uhlenbeck semigroup `ouSemigroup1D 0 0` initialized at
its smooth stationary Fokker–Planck equilibrium `pbar := ouStationaryDensity1D 0 0`
($\mathcal{L}^*[\bar{p}] = 0$), with $S \equiv 1$, $x = 0$, and $t = 1$, the true spatial
expectation $\mathbb{E}_{\bar{p}}[S(X(t))]$ equals $1$, whereas the literal time integral
$\int_0^1 S(0)\bar{p}(0)\,\mathrm{d}s = \pi^{-1/2} \ne 1$. -/
theorem errata_eq_EpoS_ou_counterexample :
    let pbar : StateSpace 1 → ℝ := ouStationaryDensity1D 0 0
    let S : StateSpace 1 → ℝ := fun _ ↦ 1
    let x : StateSpace 1 := 0
    let t : ℝ := 1
    IsMarkovSemigroup (ouSemigroup1D 0 0) ∧
      (∀ y, fokkerPlanckOperator ouDrift1D 1 0 0 pbar y = 0) ∧
      (∫ y, pbar y = 1) ∧
      (∫ y, (∫ z, S z ∂(ouSemigroup1D 0 0 t y)) ∂(lebesgueDensityMeasure pbar)) = 1 ∧
      (∫ _ in (0 : ℝ)..t, S x * pbar x) ≠
        ∫ y, (∫ z, S z ∂(ouSemigroup1D 0 0 t y)) ∂(lebesgueDensityMeasure pbar) := by
  intro pbar S x t
  have hP := isMarkovSemigroup_ouSemigroup1D 0 0
  have hfp : ∀ y, fokkerPlanckOperator ouDrift1D 1 0 0 pbar y = 0 :=
    fokkerPlanckOperator_ouStationaryDensity1D_eq_zero 0 0
  have hp_one : ∫ y, pbar y = 1 := integral_ouStationaryDensity1D_eq_one 0 0
  have : IsProbabilityMeasure (lebesgueDensityMeasure pbar) :=
    isProbabilityMeasure_lebesgueDensityMeasure (continuous_ouStationaryDensity1D 0 0)
      (ouStationaryDensity1D_pos 0 0) (integrable_of_integral_eq_one hp_one)
  have : IsMarkovKernel (ouSemigroup1D 0 0 t) := isMarkovKernel_ouSemigroup1D 0 0 t
  have hspatial :
      (∫ y, (∫ z, S z ∂(ouSemigroup1D 0 0 t y)) ∂(lebesgueDensityMeasure pbar)) = 1 := by
    have hinner : ∀ y : StateSpace 1, ∫ z, S z ∂(ouSemigroup1D 0 0 t y) = 1 := fun _ ↦ by
      simp [S]
    simp_rw [hinner]
    simp
  have hp_zero : pbar x = 1 / Real.sqrt Real.pi := by
    simp [pbar, x, ouStationaryDensity1D_apply]
  refine ⟨hP, hfp, hp_one, hspatial, ?_⟩
  rw [hspatial]
  simp only [S, hp_zero, t, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  intro h1
  have hsqrt_eq : Real.sqrt Real.pi = 1 := by
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos] at h1
    linarith
  have hpi_eq : Real.pi = 1 := by
    have hsq := congr_arg (fun r : ℝ ↦ r ^ 2) hsqrt_eq
    simpa [Real.sq_sqrt Real.pi_pos.le] using hsq
  linarith [Real.two_le_pi]

/-- **Semigroup counterexample to `\label{def:Resolvent}` (`resilience.tex`, line 162, Eq. (2.4))**:
On the unit-noise 1D Ornstein–Uhlenbeck semigroup `ouSemigroup1D 0 0` and smooth positive bounded
integrable observable $S(x) = e^{-(x^{(0)})^2} \in \mathrm{Dom}(\mathcal{L}_{0,0})$, at
$\lambda = 1$ and $x = 0$, we have $\mathcal{L}_{0,0}[S](0) = -1$ so
$(\lambda - \mathcal{L}_{0,0}[S](0))^{-1} = \frac{1}{2}$, whereas the true Laplace resolvent
satisfies $\mathcal{R}^{(1)}_{0,0}[S](0) > \frac{1}{2}$ (and hence differs). -/
theorem errata_def_Resolvent_ou_counterexample :
    let S : StateSpace 1 → ℝ := fun y ↦ Real.exp (-(y 0) ^ 2)
    let lam : ℝ := 1
    let x : StateSpace 1 := 0
    ContDiff ℝ ⊤ S ∧
      (∀ y, 0 < S y ∧ S y ≤ 1) ∧
      Integrable S volume ∧
      (lam - kolmogorovGenerator ouDrift1D 1 0 0 S x)⁻¹ = 1 / 2 ∧
      (lam - kolmogorovGenerator ouDrift1D 1 0 0 S x)⁻¹ ≠
        semigroupResolvent ouSemigroup1D lam 0 0 S x := by
  intro S lam x
  let coord0 : StateSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcoord0_eq : (fun y : StateSpace 1 ↦ y 0) = coord0 := by
    ext y; simp [coord0, EuclideanSpace.inner_single_left]
  have hcoord0_cd : ContDiff ℝ ⊤ (fun y : StateSpace 1 ↦ y 0) := by
    rw [hcoord0_eq]; exact coord0.contDiff
  have hS_cd : ContDiff ℝ ⊤ S := ((hcoord0_cd.pow 2).neg).exp
  have hS_bounds : ∀ y, 0 < S y ∧ S y ≤ 1 := fun y ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
  have hS_int : Integrable S volume := by
    refine integrable_of_bound_poly_gauss1D hS_cd.continuous 1 0 fun y ↦ ?_
    rw [abs_of_pos (hS_bounds y).1]
    simp only [pow_zero]
    have hle : Real.exp (-(y 0) ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * (y 0) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y 0)])
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * (y 0) ^ 2) := Real.exp_pos _
    calc S y = Real.exp (-(y 0) ^ 2) := rfl
      _ ≤ Real.exp (-(1 / 2 : ℝ) * (y 0) ^ 2) := hle
      _ ≤ 1 * (1 + 1) * Real.exp (-(1 / 2 : ℝ) * (y 0) ^ 2) := by nlinarith
  have hL_val : kolmogorovGenerator ouDrift1D 1 0 0 S x = -1 := by
    have hp_all : ∀ y : StateSpace 1, eucPartial 0 S y = -2 * (y 0) * S y := fun y ↦ by
      have hg : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
          (-2 * (y 0) * Real.exp (-(y 0) ^ 2)) (y 0) := by
        have h1 := (hasDerivAt_pow 2 (y 0)).neg.exp
        exact h1.congr_deriv (by norm_num; ring)
      exact eucPartial_zero_comp 0 hg
    have hp_eq : eucPartial 0 S = fun y ↦ -2 * (y 0) * S y := funext hp_all
    have hhess : eucHessian 0 0 S x = -2 := by
      rw [eucHessian_apply, hp_eq]
      have hg : HasDerivAt (fun u : ℝ ↦ -2 * u * Real.exp (-u ^ 2)) (-2) (x 0) := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) (x 0) := by
          simpa using (hasDerivAt_id (x 0)).const_mul (-2 : ℝ)
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
            (-2 * (x 0) * Real.exp (-(x 0) ^ 2)) (x 0) := by
          have h1 := (hasDerivAt_pow 2 (x 0)).neg.exp
          exact h1.congr_deriv (by norm_num; ring)
        have hprod : (fun u : ℝ ↦ -2 * u * Real.exp (-u ^ 2)) =
            (fun u ↦ -2 * u) * fun u ↦ Real.exp (-u ^ 2) := rfl
        have hmul := hlin.mul hexp
        have hx0 : x 0 = 0 := rfl
        rw [hx0] at hmul
        rw [hprod, hx0]
        simpa using hmul
      exact eucPartial_zero_comp 0 hg
    rw [kolmogorovGenerator_apply]
    have hF0 : ouDrift1D 0 0 x = 0 := by ext i; fin_cases i; simp [x]
    rw [hF0, inner_zero_left, zero_add, eucLaplacian_apply, Fin.sum_univ_one, hhess]
    norm_num
  have hLHS : (lam - kolmogorovGenerator ouDrift1D 1 0 0 S x)⁻¹ = 1 / 2 := by
    rw [hL_val]; norm_num [lam]
  have hvar1 : ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simpa using hvar
  have hw2_int : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 2).integrable_sq
  have hker_lb : ∀ t > 0,
      1 / 2 + Real.exp (-2 * t) / 2 ≤ ∫ y, S y ∂(ouSemigroup1D 0 0 t x) := fun t ht ↦ by
    rw [integral_ouSemigroup1D]
    simp only [PiLp.zero_apply]
    let v : ℝ := (ornsteinUhlenbeckVar (Real.exp 0) 1 t : ℝ)
    have hv_eq : v = (1 - Real.exp (-2 * t)) / 2 := by
      dsimp [v]
      rw [Real.exp_zero, coe_ornsteinUhlenbeckVar zero_lt_one ht.le 1,
        show (-2 : ℝ) * 1 * t = -2 * t by ring]
      ring
    have hm_zero : ornsteinUhlenbeckMean (Real.exp 0) 0 t (x 0) = 0 := by
      simp [ornsteinUhlenbeckMean_apply, x]
    have hpt : ∀ w : ℝ, 1 - v * w ^ 2 ≤ S (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean (Real.exp 0) 0 t (x 0) +
          Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w)) := fun w ↦ by
      rw [hm_zero, zero_add]
      dsimp [S]
      have hsq : (Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w) ^ 2 = v * w ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
      rw [hsq]
      linarith [Real.add_one_le_exp (-(v * w ^ 2))]
    have hS_int_g : Integrable (fun w : ℝ ↦ S (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ornsteinUhlenbeckMean (Real.exp 0) 0 t (x 0) +
          Real.sqrt (ornsteinUhlenbeckVar (Real.exp 0) 1 t) * w))) (gaussianReal 0 1) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun w ↦ ?_)
      · exact (hS_cd.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
          (continuous_pi fun _ ↦ continuous_const.add
            (continuous_const.mul continuous_id)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (hS_bounds _).1]
        exact (hS_bounds _).2
    have hmono := integral_mono ((integrable_const (1 : ℝ)).sub (hw2_int.const_mul v))
      hS_int_g hpt
    have hsub_eq : ((fun _ : ℝ ↦ (1 : ℝ)) - fun w : ℝ ↦ v * w ^ 2) =
        fun w : ℝ ↦ 1 - v * w ^ 2 := rfl
    have hval : ∫ w : ℝ, (1 - v * w ^ 2) ∂(gaussianReal 0 1) =
        1 / 2 + Real.exp (-2 * t) / 2 := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hw2_int.const_mul v), integral_const,
        integral_const_mul, hvar1, hv_eq]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
      ring
    rw [hsub_eq, hval] at hmono
    exact hmono
  have hm_S : Measurable (fun p : ℝ × StateSpace 1 ↦ ∫ y, S y ∂(ouSemigroup1D 0 0 p.1 p.2)) :=
    (continuous_integral_ouSemigroup1D 0 0 hS_cd.continuous
      (fun y ↦ by rw [abs_of_pos (hS_bounds y).1]; exact (hS_bounds y).2)).measurable
  have hexp_int_Ioi : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Ioi (0 : ℝ)) := fun r hr ↦ by
    have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have h1 := ((integrable_expMeasure_iff_integrableOn_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).const_mul r⁻¹
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_one]; field_simp [hr.ne']
  have h1_int := (hexp_int_Ioi 1 zero_lt_one).const_mul (1 / 2 : ℝ)
  have h3_int := (hexp_int_Ioi 3 (by norm_num)).const_mul (1 / 2 : ℝ)
  have hR_int : Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
      (∫ y, S y ∂(ouSemigroup1D 0 0 t x))) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (hexp_int_Ioi 1 zero_lt_one).mono'
      (((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(lam * t))).mul
        (hm_S.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable.restrict)
      (ae_of_all _ fun t ↦ ?_)
    have : IsMarkovKernel (ouSemigroup1D 0 0 t) := isMarkovKernel_ouSemigroup1D 0 0 t
    have hle : |∫ y, S y ∂(ouSemigroup1D 0 0 t x)| ≤ 1 := by
      calc |∫ y, S y ∂(ouSemigroup1D 0 0 t x)|
          ≤ ∫ y, ‖S y‖ ∂(ouSemigroup1D 0 0 t x) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : StateSpace 1, (1 : ℝ) ∂(ouSemigroup1D 0 0 t x) := by
            refine integral_mono (Integrable.of_bound hS_cd.continuous.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (hS_bounds y).1]; exact (hS_bounds y).2)).norm
              (integrable_const 1) fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (hS_bounds y).1]; exact (hS_bounds y).2
        _ = 1 := by simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa [lam] using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hcomb_int : Integrable (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-(1 * t)) + (1 / 2 : ℝ) * Real.exp (-(3 * t)))
      (volume.restrict (Ioi (0 : ℝ))) := h1_int.add h3_int
  have hcomb_le : (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-(1 * t)) + (1 / 2 : ℝ) * Real.exp (-(3 * t)))
      ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-(lam * t)) * (∫ y, S y ∂(ouSemigroup1D 0 0 t x)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsum : (1 / 2 : ℝ) * Real.exp (-(1 * t)) + (1 / 2 : ℝ) * Real.exp (-(3 * t)) =
        Real.exp (-(lam * t)) * (1 / 2 + Real.exp (-2 * t) / 2) := by
      have hexp3 : Real.exp (-(3 * t)) = Real.exp (-(1 * t)) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [lam]; rw [hexp3]; ring
    dsimp only
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hker_lb t ht) (Real.exp_pos _).le
  have hint_half : ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-(1 * t)) = 1 / 2 := by
    have hconst := laplaceResolventScalar_const zero_lt_one (1 / 2 : ℝ)
    rw [laplaceResolventScalar_def] at hconst
    have hcomm : (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(1 * t))) =
        fun t ↦ Real.exp (-(1 * t)) * (1 / 2 : ℝ) := funext fun t ↦ mul_comm _ _
    rw [hcomm, hconst]; ring
  have hint_pos3 : 0 < ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-(3 * t)) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ by positivity) h3_int]
    have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(3 * t))) :=
      fun t _ ↦ ne_of_gt (by positivity)
    have hvol : (0 : ℝ≥0∞) < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
      exact ENNReal.coe_lt_top.trans_le le_top
    exact hvol.trans_le (measure_mono hsupp)
  have hlt_res : 1 / 2 < semigroupResolvent ouSemigroup1D lam 0 0 S x := by
    rw [semigroupResolvent_apply]
    have hmono := integral_mono_ae hcomb_int hR_int hcomb_le
    rw [integral_add h1_int h3_int, hint_half] at hmono
    linarith
  exact ⟨hS_cd, hS_bounds, hS_int, hLHS, by linarith⟩

end OrnsteinUhlenbeckProcessAndErrata

end Papers.arxiv_2307_06974
