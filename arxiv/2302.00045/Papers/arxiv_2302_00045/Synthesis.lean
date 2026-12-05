module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00045.Approximation
public import Papers.arxiv_2302_00045.NumericalError

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Neural Control Synthesis and Two-Dimensional Multi-Mode Heat Witness

End-to-end neural-control synthesis theorem chaining Proposition 3.3, Theorem 3.5, and Corollary 3.7
of `arXiv:2302.00045`, together with a two-dimensional (`d = 2`, `m = 2`) two-mode Dirichlet heat
witness simultaneously instantiating `SatisfiesROMRegularity` (Assumption 1),
`HasTangentProjectionBound` (Assumption 2), and the end-to-end neural-control PDE and Forward Euler
error bounds (plus a non-tautology witness refuting `SatisfiesROMRegularity` on the same domain).

## Main declarations

- **End-to-end neural-control PDE & Forward Euler synthesis**:
  `exists_neuralControl_semilinearParabolic_error_bounds`.
- **Two-dimensional (`d = 2, m = 2`) multi-mode heat synthesis & regularity witness**:
  `exists_2d_heat_neuralControl_synthesis_witness`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 3.3.1, Assumptions `\label{assump:regularity}` & `\label{assump:tangent_error}` and
  Proposition 3.3 chained with Section 3.3.2, Theorem 3.5 and Corollary 3.7:
  `exists_neuralControl_semilinearParabolic_error_bounds`,
  `exists_2d_heat_neuralControl_synthesis_witness`.

## Formalization Notes

See `README.md#formalization-notes` for the all-sign `gronwallBound` rate in Theorem 3.5 and the
ROM Lipschitz prefactor and discrete subset-invariance condition in Corollary 3.7.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric NeuralNetwork PDE Set
  TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix Real RealInnerProductSpace Topology

/-! ### 1. End-to-End Neural Control Synthesis for Semilinear Parabolic PDEs -/

/-- **End-to-end Neural Control Synthesis for Semilinear Parabolic PDEs (chaining Proposition 3.3,
Theorem 3.5, and Corollary 3.7)**: given `SatisfiesROMRegularity` and `HasTangentProjectionBound`
with tolerance `ε_bar` on a bounded parameter domain `Θ`, for every `ε > ε_bar` there exist a
single-hidden-layer `Real.tanh` neural control network `Φ : NeuralNetwork.ANN` and positive norm
and Lipschitz bounds `M_V, L_V > 0` for `V_ξ = Φ.realizeEuclid Real.tanh hin hout` on `closure Θ`
such that every continuous trajectory `θ : ℝ → EuclideanSpace ℝ (Fin m)` of `θ̇ = V_ξ(θ)` remaining
in `closure Θ` satisfies the Theorem 3.5 `gronwallBound` error estimate, and every Forward Euler
trajectory remaining in `closure Θ` (when `closure Θ` is convex) satisfies the Corollary 3.7 total
`L^2(Ω)` discretization bound. -/
theorem exists_neuralControl_semilinearParabolic_error_bounds {m d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {f : ℝ → ℝ}
    {lam B L_f L_reg ε_bar ε : ℝ} (hlam : 0 ≤ lam)
    (hellip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A x ξ⟫_ℝ)
    (hA_diff : ContDiffOn ℝ 1 A Ω)
    (hA_bdd : ∃ M_A : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A x‖ ≤ M_A)
    (hb_diff : ContDiffOn ℝ 1 b Ω)
    (hb_bdd : ∃ M_b : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ M_b)
    (hdivb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |spatialDiv b x| ≤ B)
    (hf_lip : ∀ s₁ s₂ : ℝ, |f s₁ - f s₂| ≤ L_f * |s₁ - s₂|)
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
    (hu_bdy : ∀ θ' ∈ closure Θ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u θ' x = 0)
    (hu_grad : ∀ θ' ∈ closure Θ, MemLp (spatialGrad (u θ')) 2 (volume.restrict Ω))
    (hu_param_diff : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ')
    (hu_param_grad_cont : ∀ θ' ∈ closure Θ,
      ContinuousOn (fun x ↦ spatialGrad (fun ζ ↦ u ζ x) θ') Ω)
    {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu_grad_le : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ L_u)
    (hreg : SatisfiesROMRegularity u (semilinearParabolicOp A b (fun _ r ↦ f r))
      Ω (volume.restrict Ω) Θ L_reg)
    (hproj : HasTangentProjectionBound u (semilinearParabolicOp A b (fun _ r ↦ f r))
      (volume.restrict Ω) Θ ε_bar)
    (hε : ε_bar < ε) :
    ∃ (C_p : ℝ) (_ : 0 < C_p)
      (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = m)
      (M_V L_V : ℝ),
      Φ.length = 2 ∧ 0 < M_V ∧ 0 < L_V ∧
      ContDiff ℝ ∞ (Φ.realizeEuclid Real.tanh hin hout) ∧
      (∀ θ' ∈ closure Θ, ‖Φ.realizeEuclid Real.tanh hin hout θ'‖ ≤ M_V) ∧
      (∀ θ₁ ∈ closure Θ, ∀ θ₂ ∈ closure Θ,
        ‖Φ.realizeEuclid Real.tanh hin hout θ₁ - Φ.realizeEuclid Real.tanh hin hout θ₂‖ ≤
          L_V * ‖θ₁ - θ₂‖) ∧
      (∀ θ' ∈ closure Θ,
        Real.sqrt (tangentLoss u (semilinearParabolicOp A b (fun _ r ↦ f r))
          (volume.restrict Ω) θ' (Φ.realizeEuclid Real.tanh hin hout θ')) ≤ ε) ∧
      (∀ {T ε_0 : ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
        {u_star : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
        (hT : 0 ≤ T) (hθ_mem : ∀ t ∈ Set.Icc 0 T, θ t ∈ closure Θ)
        (hg_lp : MemLp g 2 (volume.restrict Ω))
        (hu_star_lp : ∀ t ∈ Set.Icc 0 T, MemLp (u_star t) 2 (volume.restrict Ω)),
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt θ (Φ.realizeEuclid Real.tanh hin hout (θ t)) (Set.Icc 0 T) t) →
        ContinuousOn (Function.uncurry u_star)
          (Set.Icc 0 T ×ˢ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        (∀ s ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (u_star s) Ω) →
        (∀ s ∈ Set.Ioo 0 T, MemLp (spatialGrad (u_star s)) 2 (volume.restrict Ω)) →
        (∃ B_star : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B_star 2 (volume.restrict Ω) ∧
          ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
            |semilinearParabolicOp A b (fun _ r ↦ f r) (u_star s) x| ≤ B_star x) →
        IsEvolutionIVPSolution (semilinearParabolicOp A b (fun _ r ↦ f r)) Ω T g u_star →
        ‖(hu_lp (θ 0) (hθ_mem 0 ⟨le_rfl, hT⟩)).toLp (u (θ 0)) - hg_lp.toLp g‖ ≤ ε_0 →
        (∀ t (ht : t ∈ Set.Icc 0 T),
          ‖(hu_lp (θ t) (hθ_mem t ht)).toLp (u (θ t)) - (hu_star_lp t ht).toLp (u_star t)‖ ≤
            gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε t) ∧
        (Convex ℝ (closure Θ) →
          ∀ {h_step : ℝ} {n : ℕ} (hh : 0 ≤ h_step) (hnT : (n : ℝ) * h_step ≤ T)
            (hiter_mem : ∀ k ≤ n,
              eulerControlTrajectory (Φ.realizeEuclid Real.tanh hin hout) h_step (θ 0) k ∈
                closure Θ),
            ‖(hu_lp (eulerControlTrajectory (Φ.realizeEuclid Real.tanh hin hout) h_step (θ 0) n)
                (hiter_mem n le_rfl)).toLp
                (u (eulerControlTrajectory (Φ.realizeEuclid Real.tanh hin hout) h_step (θ 0) n)) -
              (hu_star_lp (n * h_step)
                ⟨mul_nonneg (Nat.cast_nonneg n) hh, hnT⟩).toLp (u_star (n * h_step))‖ ≤
              L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * h_step * M_V /
                  2 * (Real.exp (L_V * (n * h_step)) - 1) +
                gronwallBound ε_0 (L_f + B / 2 - lam / C_p) ε (n * h_step))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨C_p, hCp_pos, hpoinc⟩ := exists_poincare_constant_of_isBounded hd hΩ
  obtain ⟨Φ, hin, hout, hlen, hcd, herr⟩ :=
    exists_neuralControl_of_satisfiesROMRegularity hΘ hreg hproj hε
  obtain ⟨M_V, hMV_pos, L_V, hLV_pos, hMV, _, hLipV⟩ :=
    exists_pos_controlField_bounds_realizeEuclid_tanh hΘ Φ hin hout
  have hu_cont : ∀ θ' ∈ closure Θ,
      ContinuousOn (u θ') (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun θ' hθ' ↦ (hreg.1 θ' hθ').2
  have hu_diff2 : ∀ θ' ∈ closure Θ, ContDiffOn ℝ 2 (u θ') Ω :=
    fun θ' hθ' ↦ (hreg.1 θ' hθ').1.of_le (by decide)
  have hres_lp : ∀ θ' ∈ closure Θ,
      MemLp (semilinearParabolicOp A b (fun _ r ↦ f r) (u θ')) 2 (volume.restrict Ω) :=
    fun θ' hθ' ↦ (hproj θ' hθ').2.1
  have hV_cont : ContinuousOn (Φ.realizeEuclid Real.tanh hin hout) (closure Θ) :=
    hcd.continuous.continuousOn
  refine ⟨C_p, hCp_pos, Φ, hin, hout, M_V, L_V, hlen, hMV_pos, hLV_pos, hcd, hMV, hLipV, herr, ?_⟩
  intro T ε_0 θ g u_star hT hθ_mem hg_lp hu_star_lp hθ_ode hu_star_cont hu_star_diff hu_star_grad
    hu_star_dt_bdd hsol hinit
  refine ⟨fun t ht ↦ norm_toLp_sub_le_gronwallBound_of_lipschitz_poincare hΩ hlam hCp_pos hellip
    hA_diff hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff2 hu_grad hu_param_diff
    hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff
    hu_star_grad hT hdivb ⟨fun _ ↦ L_u, memLp_const L_u, hu_grad_le⟩ hinit hf_lip hu_star_dt_bdd
    hsol hpoinc hres_lp herr t ht, fun hconv {h_step n} hh hnT hiter_mem ↦
      norm_toLp_eulerControlTrajectory_sub_solution_le_gronwallBound hΩ hlam hCp_pos hellip hA_diff
        hA_bdd hb_diff hb_bdd hu_lp hu_cont hu_bdy hu_diff2 hu_grad hu_param_diff
        hu_param_grad_cont hV_cont hθ_mem hθ_ode hg_lp hu_star_lp hu_star_cont hu_star_diff
        hu_star_grad hh hnT hLV_pos.le hL_u hdivb hf_lip hconv hu_grad_le hMV hLipV hiter_mem
        hu_star_dt_bdd hsol hpoinc hinit hres_lp herr⟩

/-! ### 2. Two-Dimensional (`d = 2, m = 2`) Multi-Mode Heat Synthesis & Regularity Witness -/

section TwoDimHeatWitness

private lemma memLp_of_contDiff_on_bounded {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ ⊤ w) : MemLp w 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hw.continuous.continuousOn
  refine MemLp.of_bound (hw.continuous.aestronglyMeasurable.restrict) M ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)

private lemma memLp_spatialGrad_of_contDiff_on_bounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ ⊤ w) : MemLp (spatialGrad w) 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hgw : ContDiff ℝ ⊤ (spatialGrad w) := by
    rw [funext (spatialGrad_eq_gradient w)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hw.fderiv_right le_top)
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hgw.continuous.continuousOn
  refine MemLp.of_bound (hgw.continuous.aestronglyMeasurable.restrict) M ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)

private lemma spatialGrad_linear_comb {d : ℕ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : ContDiff ℝ ⊤ φ₁) (hφ₂ : ContDiff ℝ ⊤ φ₂) (c₁ c₂ : ℝ) :
    spatialGrad (fun y ↦ c₁ * φ₁ y + c₂ * φ₂ y) =
      fun y ↦ c₁ • spatialGrad φ₁ y + c₂ • spatialGrad φ₂ y := by
  ext y i
  have hd₁ : DifferentiableAt ℝ φ₁ y :=
    ((hφ₁.of_le le_top : ContDiff ℝ 1 φ₁).differentiable one_ne_zero).differentiableAt
  have hd₂ : DifferentiableAt ℝ φ₂ y :=
    ((hφ₂.of_le le_top : ContDiff ℝ 1 φ₂).differentiable one_ne_zero).differentiableAt
  have hadd := partialDeriv_add i (hd₁.const_mul c₁) (hd₂.const_mul c₂)
  have hm₁ : partialDeriv i (fun z ↦ c₁ * φ₁ z) y = c₁ * partialDeriv i φ₁ y :=
    partialDeriv_const_smul i c₁ hd₁
  have hm₂ : partialDeriv i (fun z ↦ c₂ * φ₂ z) y = c₂ * partialDeriv i φ₂ y :=
    partialDeriv_const_smul i c₂ hd₂
  simp only [spatialGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact hadd.trans (by rw [hm₁, hm₂])

private lemma laplacian_linear_comb_2d (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let φ₁ := normalizedBoxSineMode (0 : Fin 2 → ℝ) (fun _ ↦ 1) ![1, 1]
    let φ₂ := normalizedBoxSineMode (0 : Fin 2 → ℝ) (fun _ ↦ 1) ![2, 1]
    semilinearParabolicOp A 0 (fun _ _ ↦ 0) (fun y ↦ c₁ * φ₁ y + c₂ * φ₂ y) x =
      (-2 * π ^ 2 * c₁) * φ₁ x + (-5 * π ^ 2 * c₂) * φ₂ x := by
  intro A φ₁ φ₂
  have hφ₁ : ContDiff ℝ ⊤ φ₁ := contDiff_normalizedBoxSineMode _ _ _
  have hφ₂ : ContDiff ℝ ⊤ φ₂ := contDiff_normalizedBoxSineMode _ _ _
  have hg₁ : ContDiff ℝ ⊤ (spatialGrad φ₁) := by
    rw [funext (spatialGrad_eq_gradient φ₁)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hφ₁.fderiv_right le_top)
  have hg₂ : ContDiff ℝ ⊤ (spatialGrad φ₂) := by
    rw [funext (spatialGrad_eq_gradient φ₂)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hφ₂.fderiv_right le_top)
  rw [semilinearParabolicOp_apply]
  simp only [A, ContinuousLinearMap.id_apply, Pi.zero_apply, inner_zero_left, add_zero]
  rw [spatialGrad_linear_comb hφ₁ hφ₂ c₁ c₂]
  have hdiv_lin : spatialDiv (fun y ↦ c₁ • spatialGrad φ₁ y + c₂ • spatialGrad φ₂ y) x =
      c₁ * spatialDiv (spatialGrad φ₁) x + c₂ * spatialDiv (spatialGrad φ₂) x := by
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd₁ : DifferentiableAt ℝ (fun y ↦ spatialGrad φ₁ y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (((hg₁.of_le le_top : ContDiff ℝ 1 _).differentiable one_ne_zero).differentiableAt)
    have hd₂ : DifferentiableAt ℝ (fun y ↦ spatialGrad φ₂ y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (((hg₂.of_le le_top : ContDiff ℝ 1 _).differentiable one_ne_zero).differentiableAt)
    have hadd := partialDeriv_add i (hd₁.const_mul c₁) (hd₂.const_mul c₂)
    have hm₁ : partialDeriv i (fun y ↦ c₁ * spatialGrad φ₁ y i) x =
        c₁ * partialDeriv i (fun y ↦ spatialGrad φ₁ y i) x := partialDeriv_const_smul i c₁ hd₁
    have hm₂ : partialDeriv i (fun y ↦ c₂ * spatialGrad φ₂ y i) x =
        c₂ * partialDeriv i (fun y ↦ spatialGrad φ₂ y i) x := partialDeriv_const_smul i c₂ hd₂
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      hadd.trans (by rw [hm₁, hm₂])
  rw [hdiv_lin,
    spatialDiv_spatialGrad ((hφ₁.of_le le_top : ContDiff ℝ 2 φ₁).contDiffAt),
    spatialDiv_spatialGrad ((hφ₂.of_le le_top : ContDiff ℝ 2 φ₂).contDiffAt),
    laplacian_normalizedBoxSineMode, laplacian_normalizedBoxSineMode,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero,
    div_one, Nat.cast_one, Nat.cast_ofNat, one_mul]
  ring

private lemma exists_local_ode_and_euler_invariance
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {M_V : ℝ}
    (hcd : ContDiff ℝ ∞ V) (hMV_pos : 0 < M_V)
    (hMV : ∀ θ' ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2), ‖V θ'‖ ≤ M_V) :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
    ∃ (T : ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < T ∧ T ≤ 1 ∧ θ 0 = θ₀ ∧
      (∀ t ∈ Set.Icc 0 T, θ t ∈ Θ ∧ HasDerivAt θ (V (θ t)) t) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k ≤ n,
        eulerControlTrajectory V (T / n) (θ 0) k ∈ closure Θ) := by
  intro Θ θ₀
  have hcl_Θ : closure Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    closure_ball 0 (by norm_num)
  have hθ₀_norm : ‖θ₀‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [θ₀, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    exact Real.sqrt_le_one.mpr (by norm_num)
  have hθ₀_in : θ₀ ∈ Θ := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hv_cda : ContDiffAt ℝ 1 V θ₀ := (hcd.of_le (by decide)).contDiffAt
  obtain ⟨θ, hθ0, δ, hδ_pos, hθ_deriv⟩ :=
    hv_cda.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hnhds : θ ⁻¹' Θ ∈ 𝓝 (0 : ℝ) :=
    (hθ_deriv 0 (by simp [hδ_pos])).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (hθ0.symm ▸ hθ₀_in))
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let T : ℝ := min 1 (min (δ / 2) (min (η / 2) (1 / (2 * M_V))))
  have hT_pos : 0 < T := by positivity
  have hT_le1 : T ≤ 1 := min_le_left _ _
  have hT_le_δ : T ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hT_le_η : T ≤ η / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_MV : T * M_V ≤ 1 / 2 := by
    have hT_div : T ≤ 1 / (2 * M_V) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc T * M_V ≤ 1 / (2 * M_V) * M_V := mul_le_mul_of_nonneg_right hT_div hMV_pos.le
      _ = 1 / 2 := by field_simp [hMV_pos.ne']
  have hθ_Icc : ∀ t ∈ Set.Icc 0 T, θ t ∈ Θ ∧ HasDerivAt θ (V (θ t)) t := fun t ht ↦ by
    have ht_Ioo : t ∈ Set.Ioo (0 - δ) (0 + δ) := ⟨by linarith [ht.1], by linarith [ht.2, hT_le_δ]⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, hT_le_η]
    exact ⟨hη_sub ht_ball, hθ_deriv t ht_Ioo⟩
  refine ⟨T, θ, hT_pos, hT_le1, hθ0, hθ_Icc, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh_nonneg : 0 ≤ T / (n : ℝ) := div_nonneg hT_pos.le hn_pos.le
  have hnT_eq : (n : ℝ) * (T / (n : ℝ)) = T := mul_div_cancel₀ T hn_pos.ne'
  have hiter_norm : ∀ k ≤ n,
      ‖eulerControlTrajectory V (T / n) (θ 0) k‖ ≤ 1 + (k : ℝ) * (T / n) * M_V := by
    intro k
    induction k with
    | zero => intro _; simpa [eulerControlTrajectory_zero, hθ0] using hθ₀_norm
    | succ k ih =>
      intro hk1
      have hk_le : k ≤ n := Nat.le_of_succ_le hk1
      have hprev := ih hk_le
      have hkn : (k : ℝ) * (T / n) ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hh_nonneg).trans_eq hnT_eq
      have hprev_cl : eulerControlTrajectory V (T / n) (θ 0) k ∈ closure Θ := by
        rw [hcl_Θ, Metric.mem_closedBall, dist_zero_right]
        have hkm : (k : ℝ) * (T / n) * M_V ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right hkn hMV_pos.le).trans hT_MV
        linarith
      have hV_le : ‖V (eulerControlTrajectory V (T / n) (θ 0) k)‖ ≤ M_V := hMV _ hprev_cl
      calc ‖eulerControlTrajectory V (T / n) (θ 0) (k + 1)‖
          = ‖eulerControlTrajectory V (T / n) (θ 0) k +
              (T / n) • V (eulerControlTrajectory V (T / n) (θ 0) k)‖ := by
            rw [eulerControlTrajectory_succ]
        _ ≤ ‖eulerControlTrajectory V (T / n) (θ 0) k‖ +
              ‖(T / n) • V (eulerControlTrajectory V (T / n) (θ 0) k)‖ := norm_add_le _ _
        _ = ‖eulerControlTrajectory V (T / n) (θ 0) k‖ +
              (T / n) * ‖V (eulerControlTrajectory V (T / n) (θ 0) k)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hh_nonneg]
        _ ≤ (1 + (k : ℝ) * (T / n) * M_V) + (T / n) * M_V :=
            add_le_add hprev (mul_le_mul_of_nonneg_left hV_le hh_nonneg)
        _ = 1 + ((k + 1 : ℕ) : ℝ) * (T / n) * M_V := by push_cast; ring
  intro k hk
  rw [hcl_Θ, Metric.mem_closedBall, dist_zero_right]
  have hkn : (k : ℝ) * (T / n) ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_nonneg).trans_eq hnT_eq
  have hkm : (k : ℝ) * (T / n) * M_V ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hkn hMV_pos.le).trans hT_MV
  linarith [hiter_norm k hk]

/-- **Two-dimensional (`d = 2, m = 2`) intended-domain joint witness on `Ω = (0, 1)^2`**: for the
2D Dirichlet heat operator `F = semilinearParabolicOp (fun _ ↦ id) 0 0` (`λ = 1`, `B = 0`,
`L_f = 0`) and two-mode sine ROM `u θ x = θ 0 * φ₁ x + θ 1 * φ₂ x` (`φ₁` with wave numbers `(1, 1)`
and `φ₂` with wave numbers `(2, 1)`) on `Θ = Metric.ball 0 2 ⊆ EuclideanSpace ℝ (Fin 2)`:
1. `SatisfiesROMRegularity` (Assumption 1) holds for an explicit `L_reg > 0`, while a scaled ROM
   `u_neg` on the same `(F, Ω, Θ, L_reg)` violates `SatisfiesROMRegularity` (non-tautology);
2. `HasTangentProjectionBound` (Assumption 2) holds with exact projection tolerance `ε_bar = 0`;
3. `exists_neuralControl_semilinearParabolic_error_bounds` synthesizes a smooth single-hidden-layer
   `Real.tanh` neural control network `Φ : ANN` (`Φ.inDim = 2`, `Φ.outDim = 2`, `Φ.length = 2`)
   achieving `√(ψ_θ(V_ξ(θ))) ≤ 1 / 10` across `closure Θ`, together with a positive horizon
   `0 < T ≤ 1` and an actual integral curve `θ : ℝ → EuclideanSpace ℝ (Fin 2)` of `θ̇ = V_ξ(θ)`
   from `θ 0 = ![1 / 2, 1 / 2]` (`u (θ 0) = g`) remaining in `Θ` on `[0, T]` such that both the
   Theorem 3.5 continuous-time `gronwallBound` and the Corollary 3.7 Forward Euler `L^2(Ω)` bounds
   (`h_step = T / n`, `n ≥ 1`) hold against the exact 2D heat solution `u_star`. -/
theorem exists_2d_heat_neuralControl_synthesis_witness :
    let Ω := openBox (0 : Fin 2 → ℝ) (fun _ ↦ 1)
    let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let F := semilinearParabolicOp A 0 (fun _ _ ↦ 0)
    let φ₁ := normalizedBoxSineMode (0 : Fin 2 → ℝ) (fun _ ↦ 1) ![1, 1]
    let φ₂ := normalizedBoxSineMode (0 : Fin 2 → ℝ) (fun _ ↦ 1) ![2, 1]
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun θ x ↦ θ 0 * φ₁ x + θ 1 * φ₂ x
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * φ₁ x + (1 / 2 : ℝ) * φ₂ x
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ (1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * t) * φ₁ x +
        (1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * t) * φ₂ x
    ∃ (L_reg : ℝ) (u_neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (C_p : ℝ) (_ : 0 < C_p) (Φ : ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2)
      (M_V L_V L_u T : ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin 2))
      (hu_lp : ∀ θ' : EuclideanSpace ℝ (Fin 2), MemLp (u θ') 2 (volume.restrict Ω))
      (hu_star_lp : ∀ t : ℝ, MemLp (u_star t) 2 (volume.restrict Ω)),
      0 < L_reg ∧ 0 < L_u ∧ 0 < T ∧ T ≤ 1 ∧
      SatisfiesROMRegularity u F Ω (volume.restrict Ω) Θ L_reg ∧
      ¬ SatisfiesROMRegularity u_neg F Ω (volume.restrict Ω) Θ L_reg ∧
      HasTangentProjectionBound u F (volume.restrict Ω) Θ 0 ∧
      IsEvolutionIVPSolution F Ω 1 g u_star ∧
      IsEvolutionIVPSolution F Ω T g u_star ∧
      Φ.length = 2 ∧ 0 < M_V ∧ 0 < L_V ∧
      ContDiff ℝ ∞ (Φ.realizeEuclid Real.tanh hin hout) ∧
      (∀ θ' ∈ closure Θ, ‖Φ.realizeEuclid Real.tanh hin hout θ'‖ ≤ M_V) ∧
      (∀ θ₁ ∈ closure Θ, ∀ θ₂ ∈ closure Θ,
        ‖Φ.realizeEuclid Real.tanh hin hout θ₁ - Φ.realizeEuclid Real.tanh hin hout θ₂‖ ≤
          L_V * ‖θ₁ - θ₂‖) ∧
      (∀ θ' ∈ closure Θ,
        Real.sqrt (tangentLoss u F (volume.restrict Ω) θ'
          (Φ.realizeEuclid Real.tanh hin hout θ')) ≤ 1 / 10) ∧
      θ 0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2] ∧
      u (θ 0) = g ∧
      (∀ t ∈ Set.Icc 0 T,
        θ t ∈ Θ ∧ HasDerivAt θ (Φ.realizeEuclid Real.tanh hin hout (θ t)) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        ‖(hu_lp (θ t)).toLp (u (θ t)) - (hu_star_lp t).toLp (u_star t)‖ ≤
          gronwallBound 0 (-1 / C_p) (1 / 10) t) ∧
      (∀ n : ℕ, 1 ≤ n →
        (∀ k ≤ n,
          eulerControlTrajectory (Φ.realizeEuclid Real.tanh hin hout) (T / n) (θ 0) k ∈
            closure Θ) ∧
        ‖(hu_lp (eulerControlTrajectory (Φ.realizeEuclid Real.tanh hin hout) (T / n) (θ 0) n)).toLp
            (u (eulerControlTrajectory (Φ.realizeEuclid Real.tanh hin hout) (T / n) (θ 0) n)) -
          (hu_star_lp T).toLp (u_star T)‖ ≤
          L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) * (T / n) * M_V / 2 *
              (Real.exp (L_V * T) - 1) +
            gronwallBound 0 (-1 / C_p) (1 / 10) T) := by
  intro Ω A F φ₁ φ₂ Θ u g u_star
  have hab : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < (fun _ : Fin 2 ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  have hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_openBox _ _
  have hΘ : IsBounded Θ := isBounded_ball
  have hcl_Θ : closure Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    closure_ball 0 (by norm_num)
  have hφ₁_cd : ContDiff ℝ ⊤ φ₁ := contDiff_normalizedBoxSineMode _ _ _
  have hφ₂_cd : ContDiff ℝ ⊤ φ₂ := contDiff_normalizedBoxSineMode _ _ _
  have hg₁_cd : ContDiff ℝ ⊤ (spatialGrad φ₁) := by
    rw [funext (spatialGrad_eq_gradient φ₁)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hφ₁_cd.fderiv_right le_top)
  have hg₂_cd : ContDiff ℝ ⊤ (spatialGrad φ₂) := by
    rw [funext (spatialGrad_eq_gradient φ₂)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hφ₂_cd.fderiv_right le_top)
  have hφ₁_lp : MemLp φ₁ 2 (volume.restrict Ω) := memLp_of_contDiff_on_bounded hΩ hφ₁_cd
  have hφ₂_lp : MemLp φ₂ 2 (volume.restrict Ω) := memLp_of_contDiff_on_bounded hΩ hφ₂_cd
  have hφ₁_glp : MemLp (spatialGrad φ₁) 2 (volume.restrict Ω) :=
    memLp_spatialGrad_of_contDiff_on_bounded hΩ hφ₁_cd
  have hφ₂_glp : MemLp (spatialGrad φ₂) 2 (volume.restrict Ω) :=
    memLp_spatialGrad_of_contDiff_on_bounded hΩ hφ₂_cd
  have hpd_u : ∀ (θ' : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') = if i = 0 then φ₁ else φ₂ := fun θ' i ↦ by
    ext x
    have hclm : (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ u ζ x) =
        fun ζ ↦ (φ₁ x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          φ₂ x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ζ := by
      ext ζ; simp [u, mul_comm]
    rw [hclm, partialDeriv_clm]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hFu_eq : ∀ θ' : EuclideanSpace ℝ (Fin 2),
      F (u θ') = fun x ↦ (-2 * π ^ 2 * θ' 0) * φ₁ x + (-5 * π ^ 2 * θ' 1) * φ₂ x :=
    fun θ' ↦ funext (laplacian_linear_comb_2d (θ' 0) (θ' 1))
  obtain ⟨B_v1, hBv1⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hφ₁_cd.continuous.continuousOn
  obtain ⟨B_v2, hBv2⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hφ₂_cd.continuous.continuousOn
  obtain ⟨B_g1, hBg1⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hg₁_cd.continuous.continuousOn
  obtain ⟨B_g2, hBg2⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hg₂_cd.continuous.continuousOn
  let M_base : ℝ := max (max B_v1 B_v2) (max B_g1 B_g2) + 1
  have hBv1_le : B_v1 ≤ M_base := by
    have h1 := (le_max_left B_v1 B_v2).trans (le_max_left (max B_v1 B_v2) (max B_g1 B_g2))
    dsimp only [M_base]; linarith
  have hBv2_le : B_v2 ≤ M_base := by
    have h1 := (le_max_right B_v1 B_v2).trans (le_max_left (max B_v1 B_v2) (max B_g1 B_g2))
    dsimp only [M_base]; linarith
  have hBg1_le : B_g1 ≤ M_base := by
    have h1 := (le_max_left B_g1 B_g2).trans (le_max_right (max B_v1 B_v2) (max B_g1 B_g2))
    dsimp only [M_base]; linarith
  have hBg2_le : B_g2 ≤ M_base := by
    have h1 := (le_max_right B_g1 B_g2).trans (le_max_right (max B_v1 B_v2) (max B_g1 B_g2))
    dsimp only [M_base]; linarith
  have hM_pos : 0 < M_base := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    have hx₀ : x₀ ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := subset_closure <| by
      rw [coe_openBox]; intro _; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num
    have h0 : 0 ≤ B_v1 := (norm_nonneg (φ₁ x₀)).trans (hBv1 x₀ hx₀)
    have h1 := (le_max_left B_v1 B_v2).trans (le_max_left (max B_v1 B_v2) (max B_g1 B_g2))
    dsimp only [M_base]; linarith
  let L_reg : ℝ := 14 * π ^ 2 * M_base
  have hLreg_pos : 0 < L_reg := by positivity
  have hcoord_le : ∀ θ' ∈ closure Θ, |θ' 0| ≤ 2 ∧ |θ' 1| ≤ 2 := fun θ' hθ' ↦ by
    have hn : ‖θ'‖ ≤ 2 := by simpa [hcl_Θ, Metric.mem_closedBall, dist_zero_right] using hθ'
    exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le θ' 0).trans hn,
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le θ' 1).trans hn⟩
  have hgrad_lp : ∀ θ' ∈ closure Θ, ∀ i : Fin 2,
      MemLp (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ') 2 (volume.restrict Ω) := fun θ' _ i ↦ by
    rw [hpd_u θ' i]; split_ifs; exacts [hφ₁_lp, hφ₂_lp]
  have hF_lp : ∀ θ' ∈ closure Θ, MemLp (F (u θ')) 2 (volume.restrict Ω) := fun θ' _ ↦ by
    rw [hFu_eq θ']
    exact (hφ₁_lp.const_mul (-2 * π ^ 2 * θ' 0)).add (hφ₂_lp.const_mul (-5 * π ^ 2 * θ' 1))
  have hreg : SatisfiesROMRegularity u F Ω (volume.restrict Ω) Θ L_reg := by
    refine ⟨fun θ' _ ↦ ?_, fun x _ ↦ ?_, ⟨hgrad_lp, hF_lp, fun i ↦ ?_, ?_⟩, fun θ' hθ' ↦ ?_⟩
    · have hu_cd : ContDiff ℝ ⊤ (u θ') :=
        (contDiff_const.mul hφ₁_cd).add (contDiff_const.mul hφ₂_cd)
      exact ⟨(hu_cd.of_le le_top).contDiffOn, hu_cd.continuous.continuousOn⟩
    · have hx_cd : ContDiff ℝ ⊤ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ u ζ x) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul contDiff_const).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul contDiff_const)
      exact ⟨(hx_cd.of_le le_top).contDiffOn, hx_cd.continuous.continuousOn⟩
    · have hconst_i : (fun θ : closure Θ ↦
          (hgrad_lp θ.1 θ.2 i).toLp (fun x ↦ partialDeriv i (fun ζ ↦ u ζ x) θ.1)) =
          fun _ ↦ if i = 0 then hφ₁_lp.toLp φ₁ else hφ₂_lp.toLp φ₂ := by
        funext θ; split_ifs with hi
        · rw [MemLp.toLp_eq_toLp_iff, hpd_u θ.1 i, ite_eq_left hi]
        · rw [MemLp.toLp_eq_toLp_iff, hpd_u θ.1 i, ite_eq_right hi]
      rw [hconst_i]; exact continuous_const
    · have hlin_F : (fun θ : closure Θ ↦ (hF_lp θ.1 θ.2).toLp (F (u θ.1))) =
          fun θ : closure Θ ↦ (-2 * π ^ 2 * θ.1 0) • hφ₁_lp.toLp φ₁ +
            (-5 * π ^ 2 * θ.1 1) • hφ₂_lp.toLp φ₂ := by
        funext θ
        refine Lp.ext ?_
        filter_upwards [(hF_lp θ.1 θ.2).coeFn_toLp,
          Lp.coeFn_add ((-2 * π ^ 2 * θ.1 0) • hφ₁_lp.toLp φ₁)
            ((-5 * π ^ 2 * θ.1 1) • hφ₂_lp.toLp φ₂),
          Lp.coeFn_smul (-2 * π ^ 2 * θ.1 0) (hφ₁_lp.toLp φ₁),
          Lp.coeFn_smul (-5 * π ^ 2 * θ.1 1) (hφ₂_lp.toLp φ₂),
          hφ₁_lp.coeFn_toLp, hφ₂_lp.coeFn_toLp] with x hxF hxadd hxs1 hxs2 hx1 hx2
        rw [hxF, hFu_eq θ.1, hxadd, Pi.add_apply, hxs1, hxs2, Pi.smul_apply, Pi.smul_apply,
          hx1, hx2, smul_eq_mul, smul_eq_mul]
      rw [hlin_F]
      have hc0 : Continuous (fun θ : closure Θ ↦ -2 * π ^ 2 * θ.1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          continuous_subtype_val)
      have hc1 : Continuous (fun θ : closure Θ ↦ -5 * π ^ 2 * θ.1 1) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          continuous_subtype_val)
      exact (hc0.smul continuous_const).add (hc1.smul continuous_const)
    · rw [hFu_eq θ']
      obtain ⟨hθ0, hθ1⟩ := hcoord_le θ' hθ'
      have hFu_cd : ContDiff ℝ ⊤
          (fun x ↦ (-2 * π ^ 2 * θ' 0) * φ₁ x + (-5 * π ^ 2 * θ' 1) * φ₂ x) :=
        (contDiff_const.mul hφ₁_cd).add (contDiff_const.mul hφ₂_cd)
      have habs2 : |-2 * π ^ 2| = 2 * π ^ 2 := by
        rw [show -2 * π ^ 2 = -(2 * π ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
      have habs5 : |-5 * π ^ 2| = 5 * π ^ 2 := by
        rw [show -5 * π ^ 2 = -(5 * π ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
      refine ⟨(hFu_cd.of_le le_top).contDiffOn, hFu_cd.continuous.continuousOn,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hv1 : |φ₁ x| ≤ M_base := (Real.norm_eq_abs _ ▸ hBv1 x hx).trans hBv1_le
        have hv2 : |φ₂ x| ≤ M_base := (Real.norm_eq_abs _ ▸ hBv2 x hx).trans hBv2_le
        calc |(-2 * π ^ 2 * θ' 0) * φ₁ x + (-5 * π ^ 2 * θ' 1) * φ₂ x|
            ≤ |(-2 * π ^ 2 * θ' 0) * φ₁ x| + |(-5 * π ^ 2 * θ' 1) * φ₂ x| := abs_add_le _ _
          _ = 2 * π ^ 2 * |θ' 0| * |φ₁ x| + 5 * π ^ 2 * |θ' 1| * |φ₂ x| := by
              rw [abs_mul (-2 * π ^ 2 * θ' 0), abs_mul (-5 * π ^ 2 * θ' 1),
                abs_mul (-2 * π ^ 2), abs_mul (-5 * π ^ 2), habs2, habs5]
          _ ≤ 2 * π ^ 2 * 2 * M_base + 5 * π ^ 2 * 2 * M_base := by
              gcongr
          _ = L_reg := by dsimp only [L_reg]; ring
      · rw [spatialGrad_linear_comb hφ₁_cd hφ₂_cd]
        have hxcl := subset_closure hx
        have hg1_le : ‖spatialGrad φ₁ x‖ ≤ M_base := (hBg1 x hxcl).trans hBg1_le
        have hg2_le : ‖spatialGrad φ₂ x‖ ≤ M_base := (hBg2 x hxcl).trans hBg2_le
        calc ‖(-2 * π ^ 2 * θ' 0) • spatialGrad φ₁ x + (-5 * π ^ 2 * θ' 1) • spatialGrad φ₂ x‖
            ≤ ‖(-2 * π ^ 2 * θ' 0) • spatialGrad φ₁ x‖ +
                ‖(-5 * π ^ 2 * θ' 1) • spatialGrad φ₂ x‖ := norm_add_le _ _
          _ = 2 * π ^ 2 * |θ' 0| * ‖spatialGrad φ₁ x‖ +
                5 * π ^ 2 * |θ' 1| * ‖spatialGrad φ₂ x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_mul (-2 * π ^ 2), abs_mul (-5 * π ^ 2), habs2, habs5]
          _ ≤ 2 * π ^ 2 * 2 * M_base + 5 * π ^ 2 * 2 * M_base := by
              gcongr
          _ = L_reg := by dsimp only [L_reg]; ring
  let u_neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun θ x ↦ ((L_reg + 1) * θ 0) * φ₁ x
  have hnot_reg : ¬ SatisfiesROMRegularity u_neg F Ω (volume.restrict Ω) Θ L_reg := by
    intro hbad
    let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hθ₀ : θ₀ ∈ closure Θ := subset_closure (by simp [Θ, θ₀])
    let x_mid : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    have hx_mid : x_mid ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := subset_closure <| by
      rw [coe_openBox]; intro _; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num
    have hval_le := (hbad.2.2.2 θ₀ hθ₀).2.2.1 x_mid hx_mid
    have huneg_eq : u_neg θ₀ = fun y ↦ (L_reg + 1) * φ₁ y + 0 * φ₂ y := by
      ext y; simp [u_neg, θ₀, EuclideanSpace.single]
    have hφ₁_mid : φ₁ x_mid = 2 := by
      dsimp only [φ₁]
      rw [normalizedBoxSineMode_apply, boxSineMode_apply, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        sub_zero, div_one, Nat.cast_one, one_mul]
      have hx0 : x_mid 0 = 1 / 2 := rfl
      have hx1 : x_mid 1 = 1 / 2 := rfl
      rw [hx0, hx1, show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, mul_one,
        Real.mul_self_sqrt zero_le_two, mul_one]
    rw [huneg_eq] at hval_le
    have hF_mid : F (fun y ↦ (L_reg + 1) * φ₁ y + 0 * φ₂ y) x_mid =
        (-2 * π ^ 2 * (L_reg + 1)) * φ₁ x_mid + (-5 * π ^ 2 * 0) * φ₂ x_mid :=
      laplacian_linear_comb_2d (L_reg + 1) 0 x_mid
    rw [hF_mid, hφ₁_mid] at hval_le
    simp only [mul_zero, zero_mul, add_zero] at hval_le
    have habs_eq : |(-2 * π ^ 2 * (L_reg + 1)) * 2| = 4 * π ^ 2 * (L_reg + 1) := by
      have hneg : (-2 * π ^ 2 * (L_reg + 1)) * 2 = -(4 * π ^ 2 * (L_reg + 1)) := by ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
    rw [habs_eq] at hval_le
    have hpi_sq : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right hpi_sq (by linarith : 0 ≤ L_reg + 1)]
  have hproj : HasTangentProjectionBound u F (volume.restrict Ω) Θ 0 := fun θ' hθ' ↦ by
    let α : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![-2 * π ^ 2 * θ' 0, -5 * π ^ 2 * θ' 1]
    refine ⟨hgrad_lp θ' hθ', hF_lp θ' hθ', α, ?_⟩
    have hloss0 : tangentLoss u F (volume.restrict Ω) θ' α = 0 := by
      rw [tangentLoss_def]
      have hz : (fun x ↦ (paramDirectionalDeriv u θ' α x - F (u θ') x) ^ 2) = fun _ ↦ 0 := by
        ext x
        rw [paramDirectionalDeriv_eq_sum, Fin.sum_univ_two,
          congrFun (hpd_u θ' 0) x, congrFun (hpd_u θ' 1) x, hFu_eq θ']
        simp [α]
      rw [hz]; exact integral_zero _ _
    rw [hloss0, Real.sqrt_zero]
  have hsol : IsEvolutionIVPSolution F Ω 1 g u_star := by
    refine isEvolutionIVPSolution_iff.mpr ⟨fun t _ x _ ↦ ?_, fun x _ ↦ ?_, fun t _ x hx ↦ ?_⟩
    · have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s) * φ₁ x)
          ((-2 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * t))) * φ₁ x) t := by
        have he := (((hasDerivAt_id t).const_mul (-2 * π ^ 2)).exp.const_mul (1 / 2 : ℝ)).mul_const
          (φ₁ x)
        exact he.congr_deriv (by simp only [id_eq, mul_one]; ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s) * φ₂ x)
          ((-5 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * t))) * φ₂ x) t := by
        have he := (((hasDerivAt_id t).const_mul (-5 * π ^ 2)).exp.const_mul (1 / 2 : ℝ)).mul_const
          (φ₂ x)
        exact he.congr_deriv (by simp only [id_eq, mul_one]; ring)
      exact (hd1.add hd2).congr_deriv (laplacian_linear_comb_2d _ _ x).symm
    · simp [u_star, g]
    · dsimp only [u_star, φ₁, φ₂]
      rw [normalizedBoxSineMode_eq_zero_on_frontier hab ![1, 1] hx,
        normalizedBoxSineMode_eq_zero_on_frontier hab ![2, 1] hx, mul_zero, mul_zero, add_zero]
  have hu_lp : ∀ θ' : EuclideanSpace ℝ (Fin 2), MemLp (u θ') 2 (volume.restrict Ω) :=
    fun θ' ↦ (hφ₁_lp.const_mul (θ' 0)).add (hφ₂_lp.const_mul (θ' 1))
  have hu_star_lp : ∀ t : ℝ, MemLp (u_star t) 2 (volume.restrict Ω) := fun t ↦
    (hφ₁_lp.const_mul ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * t))).add
      (hφ₂_lp.const_mul ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * t)))
  have hu_bdy : ∀ θ' ∈ closure Θ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      u θ' x = 0 := fun _ _ x hx ↦ by
    dsimp only [u, φ₁, φ₂]
    rw [normalizedBoxSineMode_eq_zero_on_frontier hab ![1, 1] hx,
      normalizedBoxSineMode_eq_zero_on_frontier hab ![2, 1] hx, mul_zero, mul_zero, add_zero]
  have hu_grad : ∀ θ' ∈ closure Θ, MemLp (spatialGrad (u θ')) 2 (volume.restrict Ω) := fun θ' _ ↦ by
    rw [show u θ' = fun y ↦ θ' 0 * φ₁ y + θ' 1 * φ₂ y from rfl,
      spatialGrad_linear_comb hφ₁_cd hφ₂_cd (θ' 0) (θ' 1)]
    exact (hφ₁_glp.const_smul (θ' 0)).add (hφ₂_glp.const_smul (θ' 1))
  have hu_pdiff : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ' := fun _ _ x _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).mul_const (φ₁ x)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).mul_const (φ₂ x))
  have hpgrad_eq : ∀ (θ' x : EuclideanSpace ℝ (Fin 2)),
      spatialGrad (fun ζ ↦ u ζ x) θ' =
        φ₁ x • EuclideanSpace.single 0 1 + φ₂ x • EuclideanSpace.single 1 1 := fun θ' x ↦ by
    ext i
    rw [spatialGrad_apply, congrFun (hpd_u θ' i) x]
    fin_cases i <;> simp [EuclideanSpace.single]
  have hu_pgcont : ∀ θ' ∈ closure Θ,
      ContinuousOn (fun x ↦ spatialGrad (fun ζ ↦ u ζ x) θ') Ω := fun θ' _ ↦ by
    rw [funext (hpgrad_eq θ')]
    exact (hφ₁_cd.continuous.continuousOn.smul continuousOn_const).add
      (hφ₂_cd.continuous.continuousOn.smul continuousOn_const)
  let L_u : ℝ := 2 * M_base
  have hLu_pos : 0 < L_u := by positivity
  have hu_pg_le : ∀ θ' ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ L_u := fun θ' _ x hx ↦ by
    rw [hpgrad_eq θ' x]
    have hxcl := subset_closure hx
    have hv1 : |φ₁ x| ≤ M_base := (Real.norm_eq_abs _ ▸ hBv1 x hxcl).trans hBv1_le
    have hv2 : |φ₂ x| ≤ M_base := (Real.norm_eq_abs _ ▸ hBv2 x hxcl).trans hBv2_le
    calc ‖φ₁ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          φ₂ x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
        ≤ ‖φ₁ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
            ‖φ₂ x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
      _ = |φ₁ x| + |φ₂ x| := by simp [norm_smul]
      _ ≤ M_base + M_base := add_le_add hv1 hv2
      _ = L_u := by dsimp only [L_u]; ring
  obtain ⟨C_p, hCp_pos, Φ, hin, hout, M_V, L_V, hlen, hMV_pos, hLV_pos, hcd, hMV, hLipV, herr,
      herr_ode_euler⟩ := exists_neuralControl_semilinearParabolic_error_bounds
    (A := A) (b := 0) (f := fun _ ↦ 0) (lam := 1) (B := 0) (L_f := 0) (L_reg := L_reg)
    (ε_bar := 0) (ε := 1 / 10) (L_u := L_u)
    (by decide) hΩ zero_le_one (fun _ _ _ ↦ by simp [A]) contDiffOn_const
    ⟨1, fun _ _ ↦ by simp [A]⟩ contDiffOn_const ⟨0, fun _ _ ↦ by simp⟩
    (fun _ _ ↦ by simp [spatialDiv_apply]) (fun _ _ ↦ by simp) hΘ
    (fun θ' _ ↦ hu_lp θ') hu_bdy hu_grad hu_pdiff hu_pgcont hLu_pos.le hu_pg_le hreg hproj
    (by norm_num)
  let V_ξ := Φ.realizeEuclid Real.tanh hin hout
  obtain ⟨T, θ, hT_pos, hT_le1, hθ0, hθ_Icc, hiter_all⟩ :=
    exists_local_ode_and_euler_invariance hcd hMV_pos hMV
  have hu_θ0_eq : u (θ 0) = g := by
    rw [hθ0]; ext x; simp [u, g]
  obtain ⟨hsol1, hsol2, hsol3⟩ := isEvolutionIVPSolution_iff.mp hsol
  have hsol_T : IsEvolutionIVPSolution F Ω T g u_star :=
    isEvolutionIVPSolution_iff.mpr
      ⟨fun t ht ↦ hsol1 t (Set.Ioo_subset_Ioo_right hT_le1 ht), hsol2,
        fun t ht ↦ hsol3 t (Set.Icc_subset_Icc_right hT_le1 ht)⟩
  have hu_star_cont : Continuous (Function.uncurry u_star) := by
    have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * p.1) * φ₁ p.2) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        (hφ₁_cd.continuous.comp continuous_snd)
    have hc2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * p.1) * φ₂ p.2) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        (hφ₂_cd.continuous.comp continuous_snd)
    exact hc1.add hc2
  have hu_star_diff : ∀ s ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (u_star s) Ω := fun s _ ↦
    (((contDiff_const.mul hφ₁_cd).add (contDiff_const.mul hφ₂_cd)).of_le le_top).contDiffOn
  have hu_star_grad : ∀ s ∈ Set.Ioo 0 T,
      MemLp (spatialGrad (u_star s)) 2 (volume.restrict Ω) := fun s _ ↦ by
    let c₁ : ℝ := (1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s)
    let c₂ : ℝ := (1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s)
    rw [show u_star s = fun y ↦ c₁ * φ₁ y + c₂ * φ₂ y from rfl,
      spatialGrad_linear_comb hφ₁_cd hφ₂_cd c₁ c₂]
    exact (hφ₁_glp.const_smul c₁).add (hφ₂_glp.const_smul c₂)
  have hu_star_dt_bdd : ∃ B_star : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemLp B_star 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo 0 T, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        |F (u_star s) x| ≤ B_star x := by
    have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    refine ⟨fun _ ↦ 4 * π ^ 2 * M_base, memLp_const _, fun s hs x hx ↦ ?_⟩
    have hFu_s := laplacian_linear_comb_2d ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s))
      ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s)) x
    change |semilinearParabolicOp A 0 (fun _ _ ↦ 0) (u_star s) x| ≤ 4 * π ^ 2 * M_base
    rw [hFu_s]
    have hxcl := subset_closure hx
    have hv1 : |φ₁ x| ≤ M_base := (Real.norm_eq_abs _ ▸ hBv1 x hxcl).trans hBv1_le
    have hv2 : |φ₂ x| ≤ M_base := (Real.norm_eq_abs _ ▸ hBv2 x hxcl).trans hBv2_le
    have he1 : Real.exp (-2 * π ^ 2 * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, sq_nonneg π])
    have he2 : Real.exp (-5 * π ^ 2 * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, sq_nonneg π])
    have hc1_abs : |-2 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s))| =
        π ^ 2 * Real.exp (-2 * π ^ 2 * s) := by
      rw [show -2 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s)) =
        -(π ^ 2 * Real.exp (-2 * π ^ 2 * s)) by ring, abs_neg, abs_of_nonneg (by positivity)]
    have hc2_abs : |-5 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s))| =
        (5 / 2 : ℝ) * π ^ 2 * Real.exp (-5 * π ^ 2 * s) := by
      rw [show -5 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s)) =
        -((5 / 2 : ℝ) * π ^ 2 * Real.exp (-5 * π ^ 2 * s)) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    calc |(-2 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s))) * φ₁ x +
            (-5 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s))) * φ₂ x|
        ≤ |(-2 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-2 * π ^ 2 * s))) * φ₁ x| +
            |(-5 * π ^ 2 * ((1 / 2 : ℝ) * Real.exp (-5 * π ^ 2 * s))) * φ₂ x| := abs_add_le _ _
      _ = π ^ 2 * Real.exp (-2 * π ^ 2 * s) * |φ₁ x| +
            (5 / 2 : ℝ) * π ^ 2 * Real.exp (-5 * π ^ 2 * s) * |φ₂ x| := by
          rw [abs_mul _ (φ₁ x), abs_mul _ (φ₂ x), hc1_abs, hc2_abs]
      _ ≤ π ^ 2 * 1 * M_base + (5 / 2 : ℝ) * π ^ 2 * 1 * M_base := by gcongr
      _ ≤ 4 * π ^ 2 * M_base := by nlinarith [sq_nonneg π, hM_pos]
  let hg_lp : MemLp g 2 (volume.restrict Ω) := hu_θ0_eq ▸ hu_lp (θ 0)
  have hinit_zero : ‖(hu_lp (θ 0)).toLp (u (θ 0)) - hg_lp.toLp g‖ ≤ 0 := by
    have heq_lp : (hu_lp (θ 0)).toLp (u (θ 0)) = hg_lp.toLp g := by
      rw [MemLp.toLp_eq_toLp_iff]; exact EventuallyEq.of_eq hu_θ0_eq
    rw [heq_lp, sub_self, norm_zero]
  obtain ⟨hcont_err, heuler_err⟩ := herr_ode_euler hT_pos.le
    (fun t ht ↦ subset_closure (hθ_Icc t ht).1) hg_lp (fun t _ ↦ hu_star_lp t)
    (fun t ht ↦ (hθ_Icc t ht).2.hasDerivWithinAt) hu_star_cont.continuousOn hu_star_diff
    hu_star_grad hu_star_dt_bdd hsol_T hinit_zero
  have hrate_eq : (0 : ℝ) + 0 / 2 - 1 / C_p = -1 / C_p := by ring
  have hconv_cl : Convex ℝ (closure Θ) := hcl_Θ ▸ convex_closedBall 0 2
  have heuler_all : ∀ n : ℕ, 1 ≤ n →
      (∀ k ≤ n, eulerControlTrajectory V_ξ (T / n) (θ 0) k ∈ closure Θ) ∧
      ‖(hu_lp (eulerControlTrajectory V_ξ (T / n) (θ 0) n)).toLp
          (u (eulerControlTrajectory V_ξ (T / n) (θ 0) n)) -
        (hu_star_lp T).toLp (u_star T)‖ ≤
        L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) * (T / n) * M_V / 2 *
            (Real.exp (L_V * T) - 1) +
          gronwallBound 0 (-1 / C_p) (1 / 10) T := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hh_nonneg : 0 ≤ T / (n : ℝ) := div_nonneg hT_pos.le hn_pos.le
    have hnT_eq : (n : ℝ) * (T / (n : ℝ)) = T := mul_div_cancel₀ T hn_pos.ne'
    have hiter_cl := hiter_all n hn
    have heb := heuler_err hconv_cl hh_nonneg hnT_eq.le hiter_cl
    have htoLp_T : (hu_star_lp ((n : ℝ) * (T / n))).toLp (u_star ((n : ℝ) * (T / n))) =
        (hu_star_lp T).toLp (u_star T) := by
      rw [MemLp.toLp_eq_toLp_iff]; exact EventuallyEq.of_eq (congrArg u_star hnT_eq)
    rw [hrate_eq] at heb
    simpa only [htoLp_T, hnT_eq] using And.intro hiter_cl heb
  refine ⟨L_reg, u_neg, C_p, hCp_pos, Φ, hin, hout, M_V, L_V, L_u, T, θ, hu_lp, hu_star_lp,
    hLreg_pos, hLu_pos, hT_pos, hT_le1, hreg, hnot_reg, hproj, hsol, hsol_T, hlen, hMV_pos,
    hLV_pos, hcd, hMV, hLipV, herr, hθ0, hu_θ0_eq, hθ_Icc, fun t ht ↦ ?_, heuler_all⟩
  simpa only [hrate_eq] using hcont_err t ht

end TwoDimHeatWitness

end Papers.arxiv_2302_00045

end
