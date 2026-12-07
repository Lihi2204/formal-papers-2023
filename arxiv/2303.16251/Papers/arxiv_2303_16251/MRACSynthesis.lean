module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2303_16251.ApproximateMRAC

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# End-to-End Stochastic MRAC Synthesis and Joint Controllable/Hurwitz Benchmark Witnesses

Combines the multi-output high-probability random neural network `L∞(K)` residual bounds with
approximate linear MRAC closed-loop Lyapunov dissipation under Lipschitz and bounded-oscillation
activation assumptions, and instantiates all standing assumptions jointly on second-order
controllable/Hurwitz double-integrator benchmarks with `Real.relu` and `scaledStep 1` activations
for `arXiv:2303.16251v1`.

## Main declarations

* Combined Section VI.B stochastic MRAC synthesis theorems:
  `one_sub_lt_prob_mrac_lyapunov_of_isLipschitzActOn`,
  `one_sub_lt_prob_mrac_lyapunov_of_isBoundedOscOn`.
* Joint controllable/Hurwitz second-order benchmark witnesses:
  `exists_joint_approximate_mrac_witness`, `exists_joint_approximate_mrac_step_witness`.

## Source correspondence

* Section VI.B (`application.tex:113–191`, `arXiv:2303.16251v1`):
  `one_sub_lt_prob_mrac_lyapunov_of_isLipschitzActOn`,
  `one_sub_lt_prob_mrac_lyapunov_of_isBoundedOscOn`,
  `exists_joint_approximate_mrac_witness`, `exists_joint_approximate_mrac_step_witness`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2303_16251

/-! ### 1. Combined End-to-End Stochastic Section VI.B MRAC Theorems -/

/-- End-to-end approximate linear MRAC synthesis under Lipschitz activation growth on
`insert 0 (feasibleInputSet Υlam K)`: verifies Hurwitz stability of `Ar` and proves that with
probability strictly greater than `1 - ν`, `Θ = optRandomWeightMatrix lam Plam θ γ ω` achieves
both the uniform residual bound on `K` and `Metric.closedBall 0 r_ctrl` and active-region
Lyapunov dissipation along closed-loop MRAC trajectories. -/
theorem one_sub_lt_prob_mrac_lyapunov_of_isLipschitzActOn {n N R ℓ : ℕ} [Nonempty (Fin n)]
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ r_ctrl lam Lσ ν : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {L SN εN : Fin ℓ → ℝ} {θ : Fin ℓ → Fin N → ℝ}
    {γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {A Ar Qx Px : Matrix (Fin n) (Fin n) ℝ} {B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ}
    {Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Γ : Matrix (Fin R) (Fin R) ℝ}
    (hℓ : 0 < ℓ) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) (hK_sub : K ⊆ Metric.closedBall 0 ρ) (hρ : 0 < ρ)
    (hρD : ρ ≤ Metric.diam K) (hball : Metric.closedBall 0 r_ctrl ⊆ K)
    (hL : ∀ i, 0 ≤ L i) (hf : ∀ i, ∀ x ∈ K, ∀ y ∈ K, |f x i - f y i| ≤ L i * ‖x - y‖)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hΥlam_bd : Bornology.IsBounded Υlam)
    (hγ : ∀ i : Fin ℓ, ∀ k : Fin N, γ i k ∈ Υ) (hθ : ∀ i : Fin ℓ, ∑ k : Fin N, |θ i k| ≤ SN i)
    (hbase : ∀ i : Fin ℓ, l2UnifNorm K (fun x ↦ f x i - baseApprox σ (θ i) (γ i) x) ≤ εN i)
    (hεN : ∀ i, 0 < εN i) (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hLip : IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam K)) Lσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hmatch : IsMRACMatched A Ar B Br Kx Kr) (hPx : Px.PosDef) (hQx : Qx.PosDef)
    (hΓ : Γ.PosDef) (hlyap : Arᵀ * Px + Px * Ar = -Qx) :
    let eps2 : Fin ℓ → ℝ := fun i ↦
      εN i + SN i * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm K +
        (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam) (Metric.diam Υlam)
          (paramNormMax Υlam) (augInputL2Norm K) (σ 0) Lσ (ν / ℓ))
    let Lhat_max : Fin ℓ → ℝ := fun i ↦
      Lσ * (SN i * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) / densityMin Υlam Plam) *
        paramNormMax Υlam
    let εBar : Fin ℓ → ℝ := fun i ↦
      max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L i + Lhat_max i) ^ n * (eps2 i) ^ 2) ^ (1 / (n + 2 : ℝ)))
        (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * eps2 i)
    let εTot := Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2)
    let q_min := hQx.isHermitian.minEigenvalue
    let pB := Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, ((Px * B) i j) ^ 2)
    Matrix.IsHurwitzStable Ar ∧ 0 < q_min ∧
      1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
        {ω |
          let Θ := optRandomWeightMatrix lam Plam θ γ ω
          (∀ x ∈ K, ‖mracResidual f σ Θ ω x‖ ≤ εTot) ∧
          (∀ x ∈ Metric.closedBall 0 r_ctrl, ‖mracResidual f σ Θ ω x‖ ≤ εTot) ∧
          (∀ (μ : EuclideanSpace ℝ (Fin n) → ℝ) (uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ)
              (x xr : ℝ → EuclideanSpace ℝ (Fin n)) (Θhat : ℝ → Matrix (Fin R) (Fin ℓ) ℝ)
              (r : ℝ → Fin ℓ → ℝ) (t : ℝ),
            HasDerivAt x (mracPlantVecField A B f (x t)
              (mracControlLaw Kx Kr σ ω μ uTilde (x t) (Θhat t) (r t))) t →
            HasDerivAt xr (mracRefVecField Ar Br (xr t) (r t)) t →
            HasDerivAt Θhat (mracParamUpdate Γ Px B σ ω (x t) (x t - xr t)) t →
            μ (x t) = 0 → x t ∈ Metric.closedBall 0 r_ctrl →
            let dv := -((x t - xr t).ofLp ⬝ᵥ (Qx *ᵥ (x t - xr t).ofLp)) +
              2 * ((x t - xr t).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ ω (x t)).ofLp))
            0 ≤ mracLyapunov Px Γ⁻¹ (x t - xr t) (Θhat t - Θ) ∧
              HasDerivAt (fun s ↦ mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)) dv t ∧
              dv ≤ -‖x t - xr t‖ * (q_min * ‖x t - xr t‖ - 2 * pB * εTot) ∧
              (2 * pB * εTot / q_min < ‖x t - xr t‖ → dv < 0))} := by
  have hn : 0 < n := by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin n))
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  refine ⟨isHurwitzStable_of_lyap_posDef hPx hQx hlyap, hQx.minEigenvalue_pos, ?_⟩
  have hprob := one_sub_lt_prob_mracResidual_le_of_isLipschitzActOn hn hℓ hK_conv hK_comp hvol
    hK_sub hρ hρD hball hL hf hlam hR hσ hExp hΥlam_bd hγ hθ hbase hεN hP hpmin hLip hν
  refine hprob.trans_le (MeasureTheory.measureReal_mono fun ω ⟨hK_res, hball_res⟩ ↦ ?_)
  refine ⟨hK_res, hball_res, fun μ uTilde x xr Θhat r t hx hxr hΘhat hμ hx_ball ↦ ?_⟩
  obtain ⟨hderiv, hle, hneg⟩ := mracLyapunov_deriv_le_of_posDef hmatch hPx hQx hΓ hlyap hx hxr
    hΘhat hμ hx_ball hball_res
  exact ⟨nonneg_mracLyapunov_of_posDef hPx hΓ.inv _ _, hderiv, hle, hneg⟩

/-- End-to-end approximate linear MRAC synthesis under bounded-oscillation activation growth on
`insert 0 (feasibleInputSet Υlam K)`: verifies Hurwitz stability of `Ar` and proves that with
probability strictly greater than `1 - ν`, `Θ = optRandomWeightMatrix lam Plam θ γ ω` achieves
both the uniform residual bound on `K` and `Metric.closedBall 0 r_ctrl` and active-region
Lyapunov dissipation along closed-loop MRAC trajectories. -/
theorem one_sub_lt_prob_mrac_lyapunov_of_isBoundedOscOn {n N R ℓ : ℕ} [Nonempty (Fin n)]
    {K : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ r_ctrl lam Dσ ν : ℝ} {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {L SN εN : Fin ℓ → ℝ} {θ : Fin ℓ → Fin N → ℝ}
    {γ : Fin ℓ → Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {A Ar Qx Px : Matrix (Fin n) (Fin n) ℝ} {B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ}
    {Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Γ : Matrix (Fin R) (Fin R) ℝ}
    (hℓ : 0 < ℓ) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) (hK_sub : K ⊆ Metric.closedBall 0 ρ) (hρ : 0 < ρ)
    (hρD : ρ ≤ Metric.diam K) (hball : Metric.closedBall 0 r_ctrl ⊆ K)
    (hL : ∀ i, 0 ≤ L i) (hf : ∀ i, ∀ x ∈ K, ∀ y ∈ K, |f x i - f y i| ≤ L i * ‖x - y‖)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin ℓ, ∀ k : Fin N, γ i k ∈ Υ) (hθ : ∀ i : Fin ℓ, ∑ k : Fin N, |θ i k| ≤ SN i)
    (hbase : ∀ i : Fin ℓ, l2UnifNorm K (fun x ↦ f x i - baseApprox σ (θ i) (γ i) x) ≤ εN i)
    (hεN : ∀ i, 0 < εN i) (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hOsc : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam K)) Dσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hmatch : IsMRACMatched A Ar B Br Kx Kr) (hPx : Px.PosDef) (hQx : Qx.PosDef)
    (hΓ : Γ.PosDef) (hlyap : Arᵀ * Px + Px * Ar = -Qx) :
    let eps2 : Fin ℓ → ℝ := fun i ↦
      εN i + SN i * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
        mracKD n (densityMin Υlam Plam) (σ 0) Dσ (ν / ℓ))
    let Dhat_max : Fin ℓ → ℝ := fun i ↦
      Dσ * (SN i * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) / densityMin Υlam Plam)
    let εBar : Fin ℓ → ℝ := fun i ↦
      max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L i) ^ n * (eps2 i) ^ 2) ^ (1 / (n + 2 : ℝ)))
        (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * eps2 i) +
        Dhat_max i
    let εTot := Real.sqrt (∑ i : Fin ℓ, (εBar i) ^ 2)
    let q_min := hQx.isHermitian.minEigenvalue
    let pB := Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, ((Px * B) i j) ^ 2)
    Matrix.IsHurwitzStable Ar ∧ 0 < q_min ∧
      1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
        {ω |
          let Θ := optRandomWeightMatrix lam Plam θ γ ω
          (∀ x ∈ K, ‖mracResidual f σ Θ ω x‖ ≤ εTot) ∧
          (∀ x ∈ Metric.closedBall 0 r_ctrl, ‖mracResidual f σ Θ ω x‖ ≤ εTot) ∧
          (∀ (μ : EuclideanSpace ℝ (Fin n) → ℝ) (uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ)
              (x xr : ℝ → EuclideanSpace ℝ (Fin n)) (Θhat : ℝ → Matrix (Fin R) (Fin ℓ) ℝ)
              (r : ℝ → Fin ℓ → ℝ) (t : ℝ),
            HasDerivAt x (mracPlantVecField A B f (x t)
              (mracControlLaw Kx Kr σ ω μ uTilde (x t) (Θhat t) (r t))) t →
            HasDerivAt xr (mracRefVecField Ar Br (xr t) (r t)) t →
            HasDerivAt Θhat (mracParamUpdate Γ Px B σ ω (x t) (x t - xr t)) t →
            μ (x t) = 0 → x t ∈ Metric.closedBall 0 r_ctrl →
            let dv := -((x t - xr t).ofLp ⬝ᵥ (Qx *ᵥ (x t - xr t).ofLp)) +
              2 * ((x t - xr t).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ ω (x t)).ofLp))
            0 ≤ mracLyapunov Px Γ⁻¹ (x t - xr t) (Θhat t - Θ) ∧
              HasDerivAt (fun s ↦ mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)) dv t ∧
              dv ≤ -‖x t - xr t‖ * (q_min * ‖x t - xr t‖ - 2 * pB * εTot) ∧
              (2 * pB * εTot / q_min < ‖x t - xr t‖ → dv < 0))} := by
  have hn : 0 < n := by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin n))
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  refine ⟨isHurwitzStable_of_lyap_posDef hPx hQx hlyap, hQx.minEigenvalue_pos, ?_⟩
  have hprob := one_sub_lt_prob_mracResidual_le_of_isBoundedOscOn hn hℓ hK_conv hK_comp hvol
    hK_sub hρ hρD hball hL hf hlam hR hσ hExp hγ hθ hbase hεN hP hpmin hOsc hν
  refine hprob.trans_le (MeasureTheory.measureReal_mono fun ω ⟨hK_res, hball_res⟩ ↦ ?_)
  refine ⟨hK_res, hball_res, fun μ uTilde x xr Θhat r t hx hxr hΘhat hμ hx_ball ↦ ?_⟩
  obtain ⟨hderiv, hle, hneg⟩ := mracLyapunov_deriv_le_of_posDef hmatch hPx hQx hΓ hlyap hx hxr
    hΘhat hμ hx_ball hball_res
  exact ⟨nonneg_mracLyapunov_of_posDef hPx hΓ.inv _ _, hderiv, hle, hneg⟩

/-! ### 2. Joint Second-Order Controllable/Hurwitz Benchmark Witnesses -/

private def diA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def diB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private def diKx : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then -1 else -2

private def diKr : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def diAr : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then -1 else -2)

private def diPx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else 1

private def diQx : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def diGamma : Matrix (Fin 1) (Fin 1) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma di_system_props :
    Matrix.IsControllable diA diB ∧ Matrix.IsControllable diAr diB ∧
      IsMRACMatched diA diAr diB diB diKx diKr ∧ diPx.PosDef ∧ diQx.PosDef ∧
      diGamma.PosDef ∧ diArᵀ * diPx + diPx * diAr = -diQx ∧
      Matrix.IsHurwitzStable diAr := by
  have hmatch : IsMRACMatched diA diAr diB diB diKx diKr := by
    rw [isMRACMatched_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [diA, diAr, diB, diKx, diKr, Matrix.mul_apply]
  have hPx_herm : diPx.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diPx]
  have hPx : diPx.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hPx_herm fun x hx ↦ by
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      refine hx (by ext i; match i with | 0 => exact h.1 | 1 => exact h.2)
    have hval : star x ⬝ᵥ (diPx *ᵥ x) = 2 * x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, diPx]
      ring
    rw [hval]
    rcases hx_ne with h0 | h1
    · have : 0 < 2 * x 0 ^ 2 := by positivity
      linarith [sq_nonneg (x 0 + x 1)]
    · by_cases h0 : x 0 = 0
      · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        rw [h0]
        nlinarith
      · have : 0 < 2 * x 0 ^ 2 := by positivity
        linarith [sq_nonneg (x 0 + x 1)]
  have hQx : diQx.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hΓ : diGamma.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hlyap : diArᵀ * diPx + diPx * diAr = -diQx := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diAr, diPx, diQx, Matrix.mul_apply, Function.swap] <;> norm_num
  have hAB : Matrix.IsControllable diA diB := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    let u : Fin 1 → ℝ := fun _ ↦ 1
    have h0 : diB *ᵥ u ∈ Matrix.reachableSubmodule diA diB := by
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule diA diB 0 u
    have h1 : (diA * diB) *ᵥ u ∈ Matrix.reachableSubmodule diA diB := by
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule diA diB 1 u
    have hv : v = v 0 • ((diA * diB) *ᵥ u) + v 1 • (diB *ᵥ u) := by
      ext i; fin_cases i <;> simp [diA, diB, u, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h0)
  have hArB : Matrix.IsControllable diAr diB := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    let u : Fin 1 → ℝ := fun _ ↦ 1
    have h0 : diB *ᵥ u ∈ Matrix.reachableSubmodule diAr diB := by
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule diAr diB 0 u
    have h1 : (diAr * diB) *ᵥ u ∈ Matrix.reachableSubmodule diAr diB := by
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule diAr diB 1 u
    have hv : v = v 0 • ((diAr * diB) *ᵥ u) + (v 1 + 2 * v 0) • (diB *ᵥ u) := by
      ext i; fin_cases i <;> simp [diAr, diB, u, Matrix.mulVec, Matrix.mul_apply, dotProduct];
        ring
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h0)
  exact ⟨hAB, hArB, hmatch, hPx, hQx, hΓ, hlyap, isHurwitzStable_of_lyap_posDef hPx hQx hlyap⟩

private lemma singleton_box_density_props (b₀ : ℝ) :
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let γ₀ : EuclideanSpace ℝ (Fin 3) := paramVec w₀ b₀
    let Υ : Set (EuclideanSpace ℝ (Fin 3)) := {γ₀}
    let Υlam : Set (EuclideanSpace ℝ (Fin 3)) := lambdaExpandedSet 1 Υ
    let Plam : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (volume.real Υlam)⁻¹
    IsAdmissibleParamSet Υ ∧ IsLambdaExpansion 1 Υ Υlam ∧ Bornology.IsBounded Υlam ∧
      IsValidParamDensity Υlam Plam ∧ 0 < densityMin Υlam Plam := by
  intro w₀ γ₀ Υ Υlam Plam
  have hAdm : IsAdmissibleParamSet Υ := by
    refine isAdmissibleParamSet_iff.mpr ⟨(Set.finite_singleton γ₀).isBounded, ?_⟩
    intro v hv hw
    rw [Set.mem_singleton_iff.mp hv, paramWeight_paramVec] at hw
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hw
    simp [w₀] at h0
  have hExp : IsLambdaExpansion 1 Υ Υlam := isLambdaExpansion_lambdaExpandedSet
  have hbd : Bornology.IsBounded Υlam :=
    isBounded_lambdaExpandedSet one_pos (Set.finite_singleton γ₀).isBounded
  have hΥ_box : Υ = boxSet γ₀.ofLp γ₀.ofLp := by
    ext γ
    rw [Set.mem_singleton_iff, mem_boxSet_iff]
    constructor
    · rintro rfl k; exact ⟨le_rfl, le_rfl⟩
    · intro h; ext k; exact le_antisymm (h k).2 (h k).1
  have hΥlam_box : Υlam = boxSet (fun k ↦ γ₀ k - 1) (fun k ↦ γ₀ k + 1) := by
    simpa [Υlam, hΥ_box] using lambdaExpandedSet_boxSet (n := 2) one_pos (fun _ ↦ le_rfl)
  have hmeas : MeasurableSet Υlam := hΥlam_box ▸ (isClosed_boxSet _ _).measurableSet
  have hball_sub : Metric.ball γ₀ (1 / 2) ⊆ Υlam := by
    intro γ hγ
    rw [hΥlam_box, mem_boxSet_iff]
    intro k
    have hk : |γ k - γ₀ k| < 1 / 2 := by
      have hk1 : ‖γ k - γ₀ k‖ ≤ ‖γ - γ₀‖ := by
        simpa using PiLp.norm_apply_le (γ - γ₀) k
      exact hk1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hγ)
    rw [Set.mem_Icc]
    exact ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩
  have hvol_pos : 0 < volume Υlam :=
    (Metric.measure_ball_pos volume γ₀ (by norm_num)).trans_le (measure_mono hball_sub)
  have hP : IsValidParamDensity Υlam Plam :=
    isValidParamDensity_const_inv_volumeReal hmeas hvol_pos hbd.measure_lt_top.ne
  have hγ₀_mem : γ₀ ∈ Υlam := subset_lambdaExpandedSet one_pos (Set.mem_singleton γ₀)
  have hmin_eq : densityMin Υlam Plam = (volume.real Υlam)⁻¹ := by
    rw [densityMin_def]
    have himg : Plam '' Υlam = {(volume.real Υlam)⁻¹} := by
      ext y; constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨γ₀, hγ₀_mem, rfl⟩
    rw [himg, csInf_singleton]
  have hpmin : 0 < densityMin Υlam Plam := by
    rw [hmin_eq]
    exact inv_pos.mpr (ENNReal.toReal_pos hvol_pos.ne' hbd.measure_lt_top.ne)
  exact ⟨hAdm, hExp, hbd, hP, hpmin⟩

private lemma k_ball_props :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    Convex ℝ K ∧ IsCompact K ∧ 0 < volume K ∧ K ⊆ Metric.closedBall 0 1 ∧
      (1 : ℝ) ≤ Metric.diam K ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ K := by
  have hK_diam : (1 : ℝ) ≤ Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hpt1 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp
    have hpt0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Metric.mem_closedBall_self zero_le_one
    have hdist : dist (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 0 = 1 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]; simp
    exact hdist.symm.trans_le (Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hpt1 hpt0)
  exact ⟨convex_closedBall 0 1, isCompact_closedBall 0 1,
    Metric.measure_closedBall_pos volume 0 zero_lt_one, subset_rfl, hK_diam,
    Metric.closedBall_subset_closedBall (by norm_num)⟩

/-- Concrete joint witness instantiating all hypotheses of
`one_sub_lt_prob_mrac_lyapunov_of_isLipschitzActOn` simultaneously on a second-order controllable
and Hurwitz-stabilized double-integrator MRAC system with ReLU activations, together with an
explicit closed-loop trajectory inside the high-probability event exhibiting strictly positive
Lyapunov energy and strictly negative active-region Lyapunov drift. -/
theorem exists_joint_approximate_mrac_witness :
    ∃ (A Ar Qx Px : Matrix (Fin 2) (Fin 2) ℝ) (B Kx : Matrix (Fin 2) (Fin 1) ℝ)
      (Kr Γ : Matrix (Fin 1) (Fin 1) ℝ)
      (Υ Υlam : Set (EuclideanSpace ℝ (Fin 3)))
      (Plam : EuclideanSpace ℝ (Fin 3) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (θ : Fin 1 → Fin 1 → ℝ) (γ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3))
      (c εTot : ℝ),
      0 < c ∧ 0 < εTot ∧
      Matrix.IsControllable A B ∧ Matrix.IsControllable Ar B ∧
      Matrix.IsHurwitzStable Ar ∧ IsMRACMatched A Ar B B Kx Kr ∧
      Px.PosDef ∧ Qx.PosDef ∧ Γ.PosDef ∧ Arᵀ * Px + Px * Ar = -Qx ∧
      (∀ i, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |f x i - f y i| ≤ c * ‖x - y‖) ∧
      (∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ≠ f y) ∧
      IsAdmissibleParamSet Υ ∧ IsLambdaExpansion 1 Υ Υlam ∧
      IsValidParamDensity Υlam Plam ∧ 0 < densityMin Υlam Plam ∧
      IsLipschitzActOn Real.relu
        (insert 0 (feasibleInputSet Υlam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)))
        1 ∧
      (1 / 2 : ℝ) < (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real
        {ω |
          let Θ := optRandomWeightMatrix 1 Plam θ γ ω
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖mracResidual f Real.relu Θ ω x‖ ≤ εTot) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            ‖mracResidual f Real.relu Θ ω x‖ ≤ εTot)} ∧
      ∃ ω₀ : Fin 1 → EuclideanSpace ℝ (Fin 3),
        let Θ := optRandomWeightMatrix 1 Plam θ γ ω₀
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ‖mracResidual f Real.relu Θ ω₀ x‖ ≤ εTot) ∧
        ∃ (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (uTilde : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
          (x xr : ℝ → EuclideanSpace ℝ (Fin 2)) (Θhat : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
          (r : ℝ → Fin 1 → ℝ) (dv : ℝ),
          μ (x 0) = 0 ∧ x 0 ∈ Metric.closedBall 0 (1 / 2) ∧
          HasDerivAt x (mracPlantVecField A B f (x 0)
            (mracControlLaw Kx Kr Real.relu ω₀ μ uTilde (x 0) (Θhat 0) (r 0))) 0 ∧
          HasDerivAt xr (mracRefVecField Ar B (xr 0) (r 0)) 0 ∧
          HasDerivAt Θhat (mracParamUpdate Γ Px B Real.relu ω₀ (x 0) (x 0 - xr 0)) 0 ∧
          0 < mracLyapunov Px Γ⁻¹ (x 0 - xr 0) (Θhat 0 - Θ) ∧
          HasDerivAt (fun s ↦ mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)) dv 0 ∧
          dv < 0 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let γ₀ : EuclideanSpace ℝ (Fin 3) := paramVec w₀ 1
  let Υ : Set (EuclideanSpace ℝ (Fin 3)) := {γ₀}
  let Υlam : Set (EuclideanSpace ℝ (Fin 3)) := lambdaExpandedSet 1 Υ
  let Plam : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (volume.real Υlam)⁻¹
  obtain ⟨hAB, hArB, hmatch, hPx, hQx, hΓ, hlyap, hHur⟩ := di_system_props
  obtain ⟨hAdm, hExp, hΥlam_bd, hP, hpmin⟩ := singleton_box_density_props 1
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  obtain ⟨hK_conv, hK_comp, hvol, hK_sub, hρD, hball⟩ := k_ball_props
  let pmin := densityMin Υlam Plam
  let Dtilde := Metric.diam Υlam
  let γmax := paramNormMax Υlam
  let EB := augInputL2Norm K
  let rK := centroidInradius K
  let DK := Metric.diam K
  let eps2_u : ℝ := 1 + 1 * 1 * ((Real.sqrt (2 + 1 : ℝ) / 1) * EB +
    (1 ^ (2 + 1) / Real.sqrt 1) * mracKL 2 pmin Dtilde γmax EB (Real.relu 0) 1 ((1 / 2) / 1))
  let Lhat_u : ℝ := 1 * (1 * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / pmin) * γmax
  let εBar_u : ℝ := max (supNormGeomFactor 2 rK DK *
    ((1 + Lhat_u) ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ)))
    (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * eps2_u)
  have hmracKL0 : 0 ≤ mracKL 2 pmin Dtilde γmax EB (Real.relu 0) 1 ((1 / 2) / 1) := by
    rw [mracKL_def]
    have hlog0 : 0 ≤ Real.log (1 / ((1 / 2 : ℝ) / 1)) := Real.log_nonneg (by norm_num)
    refine mul_nonneg (div_nonneg (pow_nonneg bumpNormConst_pos.le _)
      (mul_pos (pow_pos (Real.exp_pos 1) _) hpmin).le) ?_
    exact add_nonneg (add_nonneg (mul_nonneg (paramNormMax_nonneg _) (augInputL2Norm_nonneg _))
      (div_nonneg (abs_nonneg _) zero_le_one))
      (mul_nonneg (add_nonneg (mul_nonneg (add_nonneg Metric.diam_nonneg
        (by linarith [paramNormMax_nonneg Υlam])) (augInputL2Norm_nonneg _)) (by positivity))
        (Real.sqrt_nonneg _))
  have heps2_u_pos : 0 < eps2_u := by
    have : 0 ≤ ((Real.sqrt (2 + 1 : ℝ) / 1) * EB + (1 ^ (2 + 1) / Real.sqrt 1) *
        mracKL 2 pmin Dtilde γmax EB (Real.relu 0) 1 ((1 / 2) / 1)) := by
      exact add_nonneg (mul_nonneg (by positivity) (augInputL2Norm_nonneg _))
        (mul_nonneg (by positivity) hmracKL0)
    dsimp [eps2_u]; linarith
  have hrK_pos : 0 < rK := centroidInradius_pos (by norm_num) hK_conv hK_comp hvol
  have hDK_pos : 0 < DK := lt_of_lt_of_le zero_lt_one hρD
  have hεBar_u_pos : 0 < εBar_u := lt_max_iff.mpr (Or.inr (by positivity))
  let q_min := hQx.isHermitian.minEigenvalue
  have hq_pos : 0 < q_min := hQx.minEigenvalue_pos
  let pB := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 1, ((diPx * diB) i j) ^ 2)
  have hpB_pos : 0 < pB := by
    have hsum : (∑ i : Fin 2, ∑ j : Fin 1, ((diPx * diB) i j) ^ 2) = 2 := by
      simp [diPx, diB, Matrix.mul_apply]
    rw [show pB = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 1, ((diPx * diB) i j) ^ 2) by rfl, hsum]
    positivity
  let c : ℝ := min 1 ((q_min * (1 / 4)) / (4 * pB * εBar_u))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![c * Real.relu (x 0 + 1)]
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ c
  let γ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ γ₀
  have hf_lip : ∀ i, ∀ x ∈ K, ∀ y ∈ K, |f x i - f y i| ≤ c * ‖x - y‖ := by
    intro i x _ y _
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hdiff : |(x 0 + 1) - (y 0 + 1)| ≤ ‖x - y‖ := by
      rw [show (x 0 + 1) - (y 0 + 1) = (x - y) 0 by simp]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    calc |f x 0 - f y 0|
        = c * |Real.relu (x 0 + 1) - Real.relu (y 0 + 1)| := by
            simp [f, ← mul_sub, abs_mul, abs_of_pos hc_pos]
      _ ≤ c * |(x 0 + 1) - (y 0 + 1)| :=
            mul_le_mul_of_nonneg_left (Real.abs_relu_sub_relu_le _ _) hc_pos.le
      _ ≤ c * ‖x - y‖ := mul_le_mul_of_nonneg_left hdiff hc_pos.le
  have hf_nonconst : ∃ x ∈ K, ∃ y ∈ K, f x ≠ f y := by
    refine ⟨WithLp.toLp 2 ![0, 0], ?_, WithLp.toLp 2 ![-1, 0], ?_, fun heq ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; simp
    · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; simp
    · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) heq
      simp only [f, Matrix.cons_val_zero, neg_add_cancel, Real.relu_zero,
        mul_zero, zero_add, Real.relu_of_nonneg zero_le_one, mul_one] at h0
      exact hc_pos.ne' h0
  have hbase_eq : ∀ i x, f x i = baseApprox Real.relu (θ i) (γ i) x := fun i x ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hinner : ⟪γ₀, augInput x⟫_ℝ = x 0 + 1 := by
      rw [show γ₀ = paramVec w₀ 1 from rfl, inner_paramVec_augInput, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [w₀]
    rw [baseApprox_apply, Fin.sum_univ_one]
    dsimp only [f, θ, γ]
    rw [hinner]
    simp
  have hbase : ∀ i : Fin 1,
      l2UnifNorm K (fun x ↦ f x i - baseApprox Real.relu (θ i) (γ i) x) ≤ c := fun i ↦ by
    have h0 : (fun x ↦ f x i - baseApprox Real.relu (θ i) (γ i) x) = fun _ ↦ (0 : ℝ) := by
      ext x; rw [hbase_eq i x, sub_self]
    rw [h0, l2UnifNorm_zero_fun]
    exact hc_pos.le
  have hLip_act : IsLipschitzActOn Real.relu (insert 0 (feasibleInputSet Υlam K)) 1 :=
    isLipschitzActOn_relu _
  have hmain := one_sub_lt_prob_mrac_lyapunov_of_isLipschitzActOn (n := 2) (N := 1) (R := 1)
    (ℓ := 1) (K := K) (Υ := Υ) (Υlam := Υlam) (ρ := 1) (r_ctrl := 1 / 2) (lam := 1)
    (Lσ := 1) (ν := 1 / 2) (Plam := Plam) (σ := Real.relu) (f := f)
    (L := fun _ ↦ c) (SN := fun _ ↦ c) (εN := fun _ ↦ c) (θ := θ) (γ := γ)
    one_pos hK_conv hK_comp hvol hK_sub one_pos hρD hball (fun _ ↦ hc_pos.le) hf_lip
    one_pos one_pos measurable_relu hExp hΥlam_bd (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [θ, abs_of_pos hc_pos]) hbase (fun _ ↦ hc_pos) hP hpmin hLip_act
    ⟨by norm_num, by norm_num⟩ hmatch hPx hQx hΓ hlyap
  have hεTot_eq : Real.sqrt (∑ i : Fin 1,
      (max (supNormGeomFactor 2 (centroidInradius K) (Metric.diam K) *
        ((c + 1 * (c * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / densityMin Υlam Plam) *
          paramNormMax Υlam) ^ 2 *
          (c + c * 1 * ((Real.sqrt (2 + 1) / 1) * augInputL2Norm K +
            (1 ^ (2 + 1) / Real.sqrt 1) *
              mracKL 2 (densityMin Υlam Plam) (Metric.diam Υlam) (paramNormMax Υlam)
                (augInputL2Norm K) (Real.relu 0) 1 ((1 / 2) / 1))) ^ 2) ^ (1 / (2 + 2 : ℝ)))
        (((2 + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((2 : ℝ) / 2) *
          (c + c * 1 * ((Real.sqrt (2 + 1) / 1) * augInputL2Norm K +
            (1 ^ (2 + 1) / Real.sqrt 1) *
              mracKL 2 (densityMin Υlam Plam) (Metric.diam Υlam) (paramNormMax Υlam)
                (augInputL2Norm K) (Real.relu 0) 1 ((1 / 2) / 1))))) ^ 2) =
      c * εBar_u := by
    change Real.sqrt (∑ i : Fin 1,
      (max (supNormGeomFactor 2 rK DK *
        ((c + (1 * (c * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / pmin) * γmax)) ^ 2 *
          (c + c * 1 * ((Real.sqrt (2 + 1 : ℝ) / 1) * EB +
            (1 ^ (2 + 1) / Real.sqrt 1) *
              mracKL 2 pmin Dtilde γmax EB (Real.relu 0) 1 ((1 / 2) / 1))) ^ 2) ^
            (1 / (2 + 2 : ℝ)))
        (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) *
          (c + c * 1 * ((Real.sqrt (2 + 1 : ℝ) / 1) * EB +
            (1 ^ (2 + 1) / Real.sqrt 1) *
              mracKL 2 pmin Dtilde γmax EB (Real.relu 0) 1 ((1 / 2) / 1))))) ^ 2) =
      c * εBar_u
    have heps2_c : c + c * 1 * ((Real.sqrt (2 + 1 : ℝ) / 1) * EB +
        (1 ^ (2 + 1) / Real.sqrt 1) *
          mracKL 2 pmin Dtilde γmax EB (Real.relu 0) 1 ((1 / 2) / 1)) = c * eps2_u := by
      dsimp [eps2_u]; ring
    have hLhat_c : c + (1 * (c * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / pmin) * γmax) =
        c * (1 + Lhat_u) := by
      dsimp [Lhat_u]; ring
    have hLhat_u0 : 0 ≤ Lhat_u := by
      dsimp [Lhat_u]
      exact mul_nonneg (mul_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_one
        (pow_nonneg (div_nonneg (mul_nonneg bumpNormConst_pos.le zero_le_one)
          (Real.exp_pos 1).le) _)) hpmin.le)) (paramNormMax_nonneg _)
    have hrpow : ((c * (1 + Lhat_u)) ^ 2 * (c * eps2_u) ^ 2) ^ (1 / (2 + 2 : ℝ)) =
        c * (((1 + Lhat_u) ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ))) := by
      rw [show (c * (1 + Lhat_u)) ^ 2 * (c * eps2_u) ^ 2 =
          c ^ (4 : ℕ) * ((1 + Lhat_u) ^ 2 * eps2_u ^ 2) by ring]
      rw [Real.mul_rpow (pow_nonneg hc_pos.le 4) (by positivity)]
      rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc_pos.le]
      norm_num
    rw [heps2_c, hLhat_c, hrpow]
    have hbranch1 : supNormGeomFactor 2 rK DK *
        (c * ((1 + Lhat_u) ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ))) =
        c * (supNormGeomFactor 2 rK DK *
          ((1 + Lhat_u) ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ))) := by ring
    have hbranch2 : ((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * (c * eps2_u) =
        c * (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * eps2_u) := by ring
    rw [hbranch1, hbranch2, ← mul_max_of_nonneg _ _ hc_pos.le, Fin.sum_univ_one,
      Real.sqrt_sq (mul_pos hc_pos hεBar_u_pos).le]
  let E : Set (Fin 1 → EuclideanSpace ℝ (Fin 3)) := {ω |
      let Θ := optRandomWeightMatrix 1 Plam θ γ ω
      (∀ x ∈ K, ‖mracResidual f Real.relu Θ ω x‖ ≤ c * εBar_u) ∧
      (∀ x ∈ Metric.closedBall 0 (1 / 2), ‖mracResidual f Real.relu Θ ω x‖ ≤ c * εBar_u) ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (uTilde : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
          (x xr : ℝ → EuclideanSpace ℝ (Fin 2)) (Θhat : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
          (r : ℝ → Fin 1 → ℝ) (t : ℝ),
        HasDerivAt x (mracPlantVecField diA diB f (x t)
          (mracControlLaw diKx diKr Real.relu ω μ uTilde (x t) (Θhat t) (r t))) t →
        HasDerivAt xr (mracRefVecField diAr diB (xr t) (r t)) t →
        HasDerivAt Θhat (mracParamUpdate diGamma diPx diB Real.relu ω (x t) (x t - xr t)) t →
        μ (x t) = 0 → x t ∈ Metric.closedBall 0 (1 / 2) →
        let dv := -((x t - xr t).ofLp ⬝ᵥ (diQx *ᵥ (x t - xr t).ofLp)) +
          2 * ((x t - xr t).ofLp ⬝ᵥ ((diPx * diB) *ᵥ (mracResidual f Real.relu Θ ω (x t)).ofLp))
        0 ≤ mracLyapunov diPx diGamma⁻¹ (x t - xr t) (Θhat t - Θ) ∧
          HasDerivAt (fun s ↦ mracLyapunov diPx diGamma⁻¹ (x s - xr s) (Θhat s - Θ)) dv t ∧
          dv ≤ -‖x t - xr t‖ * (q_min * ‖x t - xr t‖ - 2 * pB * (c * εBar_u)) ∧
          (2 * pB * (c * εBar_u) / q_min < ‖x t - xr t‖ → dv < 0))}
  have hprob_lt : (1 / 2 : ℝ) <
      (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real E := by
    have h := hmain.2.2
    dsimp only at h
    simp only [Nat.cast_ofNat, Nat.cast_one] at h
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hεTot_eq] at h
    exact h
  have hEv_nonempty : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hprob_lt
    norm_num at hprob_lt
  obtain ⟨ω₀, hK_ω₀, hball_ω₀, htraj_ω₀⟩ := hEv_nonempty
  let Θ₀ := optRandomWeightMatrix 1 Plam θ γ ω₀
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let xr₀ : EuclideanSpace ℝ (Fin 2) := 0
  let Θhat₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let r₀ : Fin 1 → ℝ := 0
  let μ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let uTilde₀ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 0
  let v₀ := mracPlantVecField diA diB f x₀
    (mracControlLaw diKx diKr Real.relu ω₀ μ₀ uTilde₀ x₀ Θhat₀ r₀)
  let vr₀ := mracRefVecField diAr diB xr₀ r₀
  let dΘ₀ := mracParamUpdate diGamma diPx diB Real.relu ω₀ x₀ (x₀ - xr₀)
  let x_tr : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x₀ + s • v₀
  let xr_tr : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ xr₀ + s • vr₀
  let Θhat_tr : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Θhat₀ + s • dΘ₀
  have hx0_norm : ‖x₀‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq]; simp [x₀]
  have hx0_ball : x_tr 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    simp only [x_tr, zero_smul, add_zero, Metric.mem_closedBall, dist_zero_right, hx0_norm]
    norm_num
  have hx_deriv : HasDerivAt x_tr v₀ 0 := by
    simpa [x_tr] using (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀)
  have hxr_deriv : HasDerivAt xr_tr vr₀ 0 := by
    simpa [xr_tr] using (((hasDerivAt_id (0 : ℝ)).smul_const vr₀).const_add xr₀)
  have hΘ_deriv : HasDerivAt Θhat_tr dΘ₀ 0 := by
    refine hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun i ↦ ?_
    simpa [Θhat_tr] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (dΘ₀ j i)).const_add (Θhat₀ j i))
  obtain ⟨_, hdV, _, hneg⟩ := htraj_ω₀ μ₀ uTilde₀ x_tr xr_tr Θhat_tr (fun _ ↦ r₀) 0
    (by simpa [x_tr, xr_tr, Θhat_tr] using hx_deriv)
    (by simpa [xr_tr] using hxr_deriv)
    (by simpa [x_tr, xr_tr, Θhat_tr] using hΘ_deriv)
    rfl hx0_ball
  have hx_ne : x_tr 0 - xr_tr 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp [x_tr, xr_tr, x₀, xr₀] at h00
  have hV_pos : 0 < mracLyapunov diPx diGamma⁻¹ (x_tr 0 - xr_tr 0) (Θhat_tr 0 - Θ₀) :=
    pos_mracLyapunov_of_posDef hPx hΓ.inv (Or.inl hx_ne)
  have herr_small : 2 * pB * (c * εBar_u) / q_min < ‖x_tr 0 - xr_tr 0‖ := by
    have he_eq : ‖x_tr 0 - xr_tr 0‖ = 1 / 4 := by
      simp [x_tr, xr_tr, xr₀, hx0_norm]
    have hc_le : c ≤ (q_min * (1 / 4)) / (4 * pB * εBar_u) := min_le_right _ _
    have hmul_le : 2 * pB * (c * εBar_u) ≤ q_min * (1 / 8) := by
      have hc1 : c * εBar_u ≤ (q_min * (1 / 4)) / (4 * pB) := by
        calc c * εBar_u ≤ ((q_min * (1 / 4)) / (4 * pB * εBar_u)) * εBar_u :=
              mul_le_mul_of_nonneg_right hc_le hεBar_u_pos.le
          _ = (q_min * (1 / 4)) / (4 * pB) := by field_simp [hpB_pos.ne', hεBar_u_pos.ne']
      calc 2 * pB * (c * εBar_u) ≤ 2 * pB * ((q_min * (1 / 4)) / (4 * pB)) :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = q_min * (1 / 8) := by field_simp [hpB_pos.ne']; ring
    rw [he_eq, div_lt_iff₀ hq_pos]
    linarith [show q_min * (1 / 8 : ℝ) < (1 / 4) * q_min by linarith]
  have hprob_res : (1 / 2 : ℝ) <
      (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real
        {ω |
          let Θ := optRandomWeightMatrix 1 Plam θ γ ω
          (∀ x ∈ K, ‖mracResidual f Real.relu Θ ω x‖ ≤ c * εBar_u) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            ‖mracResidual f Real.relu Θ ω x‖ ≤ c * εBar_u)} := by
    refine hprob_lt.trans_le (MeasureTheory.measureReal_mono fun ω ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
  exact ⟨diA, diAr, diQx, diPx, diB, diKx, diKr, diGamma,
    Υ, Υlam, Plam, f, θ, γ, c, c * εBar_u, hc_pos, mul_pos hc_pos hεBar_u_pos,
    hAB, hArB, hHur, hmatch, hPx, hQx, hΓ, hlyap, hf_lip, hf_nonconst,
    hAdm, hExp, hP, hpmin, hLip_act, hprob_res,
    ω₀, hball_ω₀, μ₀, uTilde₀, x_tr, xr_tr, Θhat_tr, (fun _ ↦ r₀), _, rfl, hx0_ball,
    by simpa [x_tr, xr_tr, Θhat_tr] using hx_deriv,
    by simpa [xr_tr] using hxr_deriv,
    by simpa [x_tr, xr_tr, Θhat_tr] using hΘ_deriv,
    hV_pos, hdV, hneg herr_small⟩

/-- Concrete joint witness instantiating all hypotheses of
`one_sub_lt_prob_mrac_lyapunov_of_isBoundedOscOn` simultaneously on the same second-order
controllable and Hurwitz-stabilized double-integrator MRAC system with discontinuous
`scaledStep 1` activations, together with an explicit closed-loop trajectory inside the
high-probability event exhibiting strictly positive Lyapunov energy and strictly negative
active-region Lyapunov drift. -/
theorem exists_joint_approximate_mrac_step_witness :
    ∃ (A Ar Qx Px : Matrix (Fin 2) (Fin 2) ℝ) (B Kx : Matrix (Fin 2) (Fin 1) ℝ)
      (Kr Γ : Matrix (Fin 1) (Fin 1) ℝ)
      (Υ Υlam : Set (EuclideanSpace ℝ (Fin 3)))
      (Plam : EuclideanSpace ℝ (Fin 3) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (θ : Fin 1 → Fin 1 → ℝ) (γ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3))
      (c εTot : ℝ),
      0 < c ∧ 0 < εTot ∧
      Matrix.IsControllable A B ∧ Matrix.IsControllable Ar B ∧
      Matrix.IsHurwitzStable Ar ∧ IsMRACMatched A Ar B B Kx Kr ∧
      Px.PosDef ∧ Qx.PosDef ∧ Γ.PosDef ∧ Arᵀ * Px + Px * Ar = -Qx ∧
      (∀ i, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |f x i - f y i| ≤ c * ‖x - y‖) ∧
      (∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ≠ f y) ∧
      IsAdmissibleParamSet Υ ∧ IsLambdaExpansion 1 Υ Υlam ∧
      IsValidParamDensity Υlam Plam ∧ 0 < densityMin Υlam Plam ∧
      IsBoundedOscOn (scaledStep 1)
        (insert 0 (feasibleInputSet Υlam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)))
        1 ∧
      (1 / 2 : ℝ) < (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real
        {ω |
          let Θ := optRandomWeightMatrix 1 Plam θ γ ω
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖mracResidual f (scaledStep 1) Θ ω x‖ ≤ εTot) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            ‖mracResidual f (scaledStep 1) Θ ω x‖ ≤ εTot)} ∧
      ∃ ω₀ : Fin 1 → EuclideanSpace ℝ (Fin 3),
        let Θ := optRandomWeightMatrix 1 Plam θ γ ω₀
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ‖mracResidual f (scaledStep 1) Θ ω₀ x‖ ≤ εTot) ∧
        ∃ (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (uTilde : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
          (x xr : ℝ → EuclideanSpace ℝ (Fin 2)) (Θhat : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
          (r : ℝ → Fin 1 → ℝ) (dv : ℝ),
          μ (x 0) = 0 ∧ x 0 ∈ Metric.closedBall 0 (1 / 2) ∧
          HasDerivAt x (mracPlantVecField A B f (x 0)
            (mracControlLaw Kx Kr (scaledStep 1) ω₀ μ uTilde (x 0) (Θhat 0) (r 0))) 0 ∧
          HasDerivAt xr (mracRefVecField Ar B (xr 0) (r 0)) 0 ∧
          HasDerivAt Θhat
            (mracParamUpdate Γ Px B (scaledStep 1) ω₀ (x 0) (x 0 - xr 0)) 0 ∧
          0 < mracLyapunov Px Γ⁻¹ (x 0 - xr 0) (Θhat 0 - Θ) ∧
          HasDerivAt (fun s ↦ mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)) dv 0 ∧
          dv < 0 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let γ₀ : EuclideanSpace ℝ (Fin 3) := paramVec w₀ 2
  let Υ : Set (EuclideanSpace ℝ (Fin 3)) := {γ₀}
  let Υlam : Set (EuclideanSpace ℝ (Fin 3)) := lambdaExpandedSet 1 Υ
  let Plam : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (volume.real Υlam)⁻¹
  obtain ⟨hAB, hArB, hmatch, hPx, hQx, hΓ, hlyap, hHur⟩ := di_system_props
  obtain ⟨hAdm, hExp, hΥlam_bd, hP, hpmin⟩ := singleton_box_density_props 2
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  obtain ⟨hK_conv, hK_comp, hvol, hK_sub, hρD, hball⟩ := k_ball_props
  let pmin := densityMin Υlam Plam
  let rK := centroidInradius K
  let DK := Metric.diam K
  let eps2_u : ℝ := 1 + 1 * 1 * (1 + (1 ^ (2 + 1) / Real.sqrt 1) *
    mracKD 2 pmin (scaledStep 1 0) 1 ((1 / 2) / 1))
  let Dhat_u : ℝ := 1 * (1 * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / pmin)
  let εBar_u : ℝ := max (supNormGeomFactor 2 rK DK * (1 ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ)))
    (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * eps2_u) + Dhat_u
  have hmracKD0 : 0 ≤ mracKD 2 pmin (scaledStep 1 0) 1 ((1 / 2) / 1) := by
    rw [mracKD_def]
    have hlog0 : 0 ≤ Real.log (1 / ((1 / 2 : ℝ) / 1)) := Real.log_nonneg (by norm_num)
    refine mul_nonneg (div_nonneg (pow_nonneg bumpNormConst_pos.le _)
      (mul_pos (pow_pos (Real.exp_pos 1) _) hpmin).le) ?_
    exact add_nonneg (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) zero_le_one))
      (mul_nonneg (add_nonneg (by norm_num) (by positivity)) (Real.sqrt_nonneg _))
  have heps2_u_pos : 0 < eps2_u := by
    dsimp [eps2_u]; linarith [mul_nonneg (by positivity : 0 ≤ 1 ^ (2 + 1) / Real.sqrt 1)
      hmracKD0]
  have hDhat_u_nn : 0 ≤ Dhat_u := by
    dsimp [Dhat_u]
    exact mul_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_one
      (pow_nonneg (div_nonneg (mul_nonneg bumpNormConst_pos.le zero_le_one)
        (Real.exp_pos 1).le) _)) hpmin.le)
  have hrK_pos : 0 < rK := centroidInradius_pos (by norm_num) hK_conv hK_comp hvol
  have hDK_pos : 0 < DK := lt_of_lt_of_le zero_lt_one hρD
  have hεBar_u_pos : 0 < εBar_u := by
    have hmax : 0 < max (supNormGeomFactor 2 rK DK * (1 ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ)))
        (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * eps2_u) := lt_max_iff.mpr (Or.inr
      (by positivity))
    dsimp [εBar_u]; linarith
  let q_min := hQx.isHermitian.minEigenvalue
  have hq_pos : 0 < q_min := hQx.minEigenvalue_pos
  let pB := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 1, ((diPx * diB) i j) ^ 2)
  have hpB_pos : 0 < pB := by
    have hsum : (∑ i : Fin 2, ∑ j : Fin 1, ((diPx * diB) i j) ^ 2) = 2 := by
      simp [diPx, diB, Matrix.mul_apply]
    rw [show pB = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 1, ((diPx * diB) i j) ^ 2) by rfl, hsum]
    positivity
  let c : ℝ := min 1 ((q_min * (1 / 4)) / (4 * pB * εBar_u))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![c * (1 + x 0 / 4)]
  let θ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ c
  let γ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ γ₀
  have hf_lip : ∀ i, ∀ x ∈ K, ∀ y ∈ K, |f x i - f y i| ≤ c * ‖x - y‖ := by
    intro i x _ y _
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hx0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hdiff : |f x 0 - f y 0| = (c / 4) * |x 0 - y 0| := by
      simp only [f, Matrix.cons_val_zero]
      rw [show c * (1 + x 0 / 4) - c * (1 + y 0 / 4) = (c / 4) * (x 0 - y 0) by ring, abs_mul,
        abs_of_pos (by positivity)]
    rw [hdiff]
    exact (mul_le_mul_of_nonneg_left hx0 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hf_nonconst : ∃ x ∈ K, ∃ y ∈ K, f x ≠ f y := by
    refine ⟨WithLp.toLp 2 ![0, 0], ?_, WithLp.toLp 2 ![1, 0], ?_, fun heq ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; simp
    · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; simp
    · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) heq
      simp [f] at h0
      exact hc_pos.ne' (by linarith)
  have hbase : ∀ i : Fin 1,
      l2UnifNorm K (fun x ↦ f x i - baseApprox (scaledStep 1) (θ i) (γ i) x) ≤ c := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hstep_val : ∀ x ∈ K, baseApprox (scaledStep 1) (θ 0) (γ 0) x = c := fun x hx ↦ by
      have hx_norm : |x 0| ≤ 1 := by
        have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        exact h1.trans (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx)
      have hpos : 0 < ⟪γ₀, augInput x⟫_ℝ := by
        have hval : ⟪γ₀, augInput x⟫_ℝ = x 0 + 2 := by
          rw [show γ₀ = paramVec w₀ 2 from rfl, inner_paramVec_augInput, PiLp.inner_apply,
            Fin.sum_univ_two]
          simp [w₀]
        linarith [(abs_le.mp hx_norm).1]
      simp [baseApprox_apply, θ, γ, scaledStep_of_pos hpos]
    have hpt : ∀ x ∈ K, |f x 0 - baseApprox (scaledStep 1) (θ 0) (γ 0) x| ≤ c := fun x hx ↦ by
      have hx_norm : |x 0| ≤ 1 := by
        have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        exact h1.trans (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx)
      rw [hstep_val x hx]
      simp only [f, Matrix.cons_val_zero]
      rw [show c * (1 + x 0 / 4) - c = c * (x 0 / 4) by ring, abs_mul, abs_of_pos hc_pos,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    have hf0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x 0) :=
      ((continuous_const.mul (continuous_const.add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).div_const 4))) :
          Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * (1 + x 0 / 4))).measurable
    exact l2UnifNorm_le_of_abs_le measurableSet_closedBall hc_pos.le
      (hf0_meas.sub (measurable_baseApprox (measurable_scaledStep 1) (θ 0)
        (γ 0))).aestronglyMeasurable hpt
  have hOsc_act : IsBoundedOscOn (scaledStep 1) (insert 0 (feasibleInputSet Υlam K)) 1 :=
    isBoundedOscOn_scaledStep zero_lt_one _
  have hmain := one_sub_lt_prob_mrac_lyapunov_of_isBoundedOscOn (n := 2) (N := 1) (R := 1)
    (ℓ := 1) (K := K) (Υ := Υ) (Υlam := Υlam) (ρ := 1) (r_ctrl := 1 / 2) (lam := 1)
    (Dσ := 1) (ν := 1 / 2) (Plam := Plam) (σ := scaledStep 1) (f := f)
    (L := fun _ ↦ c) (SN := fun _ ↦ c) (εN := fun _ ↦ c) (θ := θ) (γ := γ)
    one_pos hK_conv hK_comp hvol hK_sub one_pos hρD hball (fun _ ↦ hc_pos.le) hf_lip
    one_pos one_pos (measurable_scaledStep 1) hExp (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [θ, abs_of_pos hc_pos]) hbase (fun _ ↦ hc_pos) hP hpmin hOsc_act
    ⟨by norm_num, by norm_num⟩ hmatch hPx hQx hΓ hlyap
  have hεTot_eq : Real.sqrt (∑ i : Fin 1,
      (max (supNormGeomFactor 2 (centroidInradius K) (Metric.diam K) *
        (c ^ 2 * (c + c * 1 * (1 + (1 ^ (2 + 1) / Real.sqrt 1) *
          mracKD 2 (densityMin Υlam Plam) (scaledStep 1 0) 1 ((1 / 2) / 1))) ^ 2) ^
            (1 / (2 + 2 : ℝ)))
        (((2 + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((2 : ℝ) / 2) *
          (c + c * 1 * (1 + (1 ^ (2 + 1) / Real.sqrt 1) *
            mracKD 2 (densityMin Υlam Plam) (scaledStep 1 0) 1 ((1 / 2) / 1)))) +
        1 * (c * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / densityMin Υlam Plam)) ^ 2) =
      c * εBar_u := by
    change Real.sqrt (∑ i : Fin 1,
      (max (supNormGeomFactor 2 rK DK * (c ^ 2 * (c + c * 1 * (1 +
          (1 ^ (2 + 1) / Real.sqrt 1) *
            mracKD 2 pmin (scaledStep 1 0) 1 ((1 / 2) / 1))) ^ 2) ^ (1 / (2 + 2 : ℝ)))
        (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * (c + c * 1 * (1 +
          (1 ^ (2 + 1) / Real.sqrt 1) *
            mracKD 2 pmin (scaledStep 1 0) 1 ((1 / 2) / 1)))) +
        1 * (c * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / pmin)) ^ 2) =
      c * εBar_u
    have heps2_c : c + c * 1 * (1 + (1 ^ (2 + 1) / Real.sqrt 1) *
        mracKD 2 pmin (scaledStep 1 0) 1 ((1 / 2) / 1)) = c * eps2_u := by
      dsimp [eps2_u]; ring
    have hDhat_c : 1 * (c * (bumpNormConst * 1 / Real.exp 1) ^ (2 + 1) / pmin) = c * Dhat_u := by
      dsimp [Dhat_u]; ring
    have hrpow : (c ^ 2 * (c * eps2_u) ^ 2) ^ (1 / (2 + 2 : ℝ)) =
        c * ((1 ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ))) := by
      rw [show c ^ 2 * (c * eps2_u) ^ 2 = c ^ (4 : ℕ) * (1 ^ 2 * eps2_u ^ 2) by ring]
      rw [Real.mul_rpow (pow_nonneg hc_pos.le 4) (by positivity)]
      rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc_pos.le]
      norm_num
    rw [heps2_c, hDhat_c, hrpow]
    have hbranch1 : supNormGeomFactor 2 rK DK * (c * (1 ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ))) =
        c * (supNormGeomFactor 2 rK DK * (1 ^ 2 * eps2_u ^ 2) ^ (1 / (2 + 2 : ℝ))) := by ring
    have hbranch2 : ((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * (c * eps2_u) =
        c * (((2 + 2 : ℝ) / 2) * (DK / rK) ^ ((2 : ℝ) / 2) * eps2_u) := by ring
    rw [hbranch1, hbranch2, ← mul_max_of_nonneg _ _ hc_pos.le, ← mul_add, Fin.sum_univ_one,
      Real.sqrt_sq (mul_pos hc_pos hεBar_u_pos).le]
  let E : Set (Fin 1 → EuclideanSpace ℝ (Fin 3)) := {ω |
      let Θ := optRandomWeightMatrix 1 Plam θ γ ω
      (∀ x ∈ K, ‖mracResidual f (scaledStep 1) Θ ω x‖ ≤ c * εBar_u) ∧
      (∀ x ∈ Metric.closedBall 0 (1 / 2), ‖mracResidual f (scaledStep 1) Θ ω x‖ ≤ c * εBar_u) ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (uTilde : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
          (x xr : ℝ → EuclideanSpace ℝ (Fin 2)) (Θhat : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
          (r : ℝ → Fin 1 → ℝ) (t : ℝ),
        HasDerivAt x (mracPlantVecField diA diB f (x t)
          (mracControlLaw diKx diKr (scaledStep 1) ω μ uTilde (x t) (Θhat t) (r t))) t →
        HasDerivAt xr (mracRefVecField diAr diB (xr t) (r t)) t →
        HasDerivAt Θhat
          (mracParamUpdate diGamma diPx diB (scaledStep 1) ω (x t) (x t - xr t)) t →
        μ (x t) = 0 → x t ∈ Metric.closedBall 0 (1 / 2) →
        let dv := -((x t - xr t).ofLp ⬝ᵥ (diQx *ᵥ (x t - xr t).ofLp)) +
          2 * ((x t - xr t).ofLp ⬝ᵥ
            ((diPx * diB) *ᵥ (mracResidual f (scaledStep 1) Θ ω (x t)).ofLp))
        0 ≤ mracLyapunov diPx diGamma⁻¹ (x t - xr t) (Θhat t - Θ) ∧
          HasDerivAt (fun s ↦ mracLyapunov diPx diGamma⁻¹ (x s - xr s) (Θhat s - Θ)) dv t ∧
          dv ≤ -‖x t - xr t‖ * (q_min * ‖x t - xr t‖ - 2 * pB * (c * εBar_u)) ∧
          (2 * pB * (c * εBar_u) / q_min < ‖x t - xr t‖ → dv < 0))}
  have hprob_lt : (1 / 2 : ℝ) <
      (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real E := by
    have h := hmain.2.2
    dsimp only at h
    simp only [Nat.cast_ofNat, Nat.cast_one] at h
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hεTot_eq] at h
    exact h
  have hEv_nonempty : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hprob_lt
    norm_num at hprob_lt
  obtain ⟨ω₀, hK_ω₀, hball_ω₀, htraj_ω₀⟩ := hEv_nonempty
  let Θ₀ := optRandomWeightMatrix 1 Plam θ γ ω₀
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let xr₀ : EuclideanSpace ℝ (Fin 2) := 0
  let Θhat₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let r₀ : Fin 1 → ℝ := 0
  let μ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let uTilde₀ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 0
  let v₀ := mracPlantVecField diA diB f x₀
    (mracControlLaw diKx diKr (scaledStep 1) ω₀ μ₀ uTilde₀ x₀ Θhat₀ r₀)
  let vr₀ := mracRefVecField diAr diB xr₀ r₀
  let dΘ₀ := mracParamUpdate diGamma diPx diB (scaledStep 1) ω₀ x₀ (x₀ - xr₀)
  let x_tr : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x₀ + s • v₀
  let xr_tr : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ xr₀ + s • vr₀
  let Θhat_tr : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Θhat₀ + s • dΘ₀
  have hx0_norm : ‖x₀‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq]; simp [x₀]
  have hx0_ball : x_tr 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    simp only [x_tr, zero_smul, add_zero, Metric.mem_closedBall, dist_zero_right, hx0_norm]
    norm_num
  have hx_deriv : HasDerivAt x_tr v₀ 0 := by
    simpa [x_tr] using (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀)
  have hxr_deriv : HasDerivAt xr_tr vr₀ 0 := by
    simpa [xr_tr] using (((hasDerivAt_id (0 : ℝ)).smul_const vr₀).const_add xr₀)
  have hΘ_deriv : HasDerivAt Θhat_tr dΘ₀ 0 := by
    refine hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun i ↦ ?_
    simpa [Θhat_tr] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (dΘ₀ j i)).const_add (Θhat₀ j i))
  obtain ⟨_, hdV, _, hneg⟩ := htraj_ω₀ μ₀ uTilde₀ x_tr xr_tr Θhat_tr (fun _ ↦ r₀) 0
    (by simpa [x_tr, xr_tr, Θhat_tr] using hx_deriv)
    (by simpa [xr_tr] using hxr_deriv)
    (by simpa [x_tr, xr_tr, Θhat_tr] using hΘ_deriv)
    rfl hx0_ball
  have hx_ne : x_tr 0 - xr_tr 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp [x_tr, xr_tr, x₀, xr₀] at h00
  have hV_pos : 0 < mracLyapunov diPx diGamma⁻¹ (x_tr 0 - xr_tr 0) (Θhat_tr 0 - Θ₀) :=
    pos_mracLyapunov_of_posDef hPx hΓ.inv (Or.inl hx_ne)
  have herr_small : 2 * pB * (c * εBar_u) / q_min < ‖x_tr 0 - xr_tr 0‖ := by
    have he_eq : ‖x_tr 0 - xr_tr 0‖ = 1 / 4 := by
      simp [x_tr, xr_tr, xr₀, hx0_norm]
    have hc_le : c ≤ (q_min * (1 / 4)) / (4 * pB * εBar_u) := min_le_right _ _
    have hmul_le : 2 * pB * (c * εBar_u) ≤ q_min * (1 / 8) := by
      have hc1 : c * εBar_u ≤ (q_min * (1 / 4)) / (4 * pB) := by
        calc c * εBar_u ≤ ((q_min * (1 / 4)) / (4 * pB * εBar_u)) * εBar_u :=
              mul_le_mul_of_nonneg_right hc_le hεBar_u_pos.le
          _ = (q_min * (1 / 4)) / (4 * pB) := by field_simp [hpB_pos.ne', hεBar_u_pos.ne']
      calc 2 * pB * (c * εBar_u) ≤ 2 * pB * ((q_min * (1 / 4)) / (4 * pB)) :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = q_min * (1 / 8) := by field_simp [hpB_pos.ne']; ring
    rw [he_eq, div_lt_iff₀ hq_pos]
    linarith [show q_min * (1 / 8 : ℝ) < (1 / 4) * q_min by linarith]
  have hprob_res : (1 / 2 : ℝ) <
      (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real
        {ω |
          let Θ := optRandomWeightMatrix 1 Plam θ γ ω
          (∀ x ∈ K, ‖mracResidual f (scaledStep 1) Θ ω x‖ ≤ c * εBar_u) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            ‖mracResidual f (scaledStep 1) Θ ω x‖ ≤ c * εBar_u)} := by
    refine hprob_lt.trans_le (MeasureTheory.measureReal_mono fun ω ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
  exact ⟨diA, diAr, diQx, diPx, diB, diKx, diKr, diGamma,
    Υ, Υlam, Plam, f, θ, γ, c, c * εBar_u, hc_pos, mul_pos hc_pos hεBar_u_pos,
    hAB, hArB, hHur, hmatch, hPx, hQx, hΓ, hlyap, hf_lip, hf_nonconst,
    hAdm, hExp, hP, hpmin, hOsc_act, hprob_res,
    ω₀, hball_ω₀, μ₀, uTilde₀, x_tr, xr_tr, Θhat_tr, (fun _ ↦ r₀), _, rfl, hx0_ball,
    by simpa [x_tr, xr_tr, Θhat_tr] using hx_deriv,
    by simpa [xr_tr] using hxr_deriv,
    by simpa [x_tr, xr_tr, Θhat_tr] using hΘ_deriv,
    hV_pos, hdV, hneg herr_small⟩

end Papers.arxiv_2303_16251

end
