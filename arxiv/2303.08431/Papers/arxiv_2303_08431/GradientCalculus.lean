module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.MomentPerturbation
public import Papers.arxiv_2303_08431.RolloutTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Policy Gradient Calculus, Taylor Expansion, and Differentiability

This module defines the explicit policy gradient `gradC` and proves the second-order Taylor
expansion of `costFun`, Fréchet differentiability of `costFun` on the interior of `Lambda`, and
continuity of `costFun` on `Lambda` (Lemma 6.4 of `arXiv:2303.08431v5`) under standard Lean
axioms, re-exporting `MomentPerturbation`.

## Main declarations

* `Papers.arxiv_2303_08431.gradC`, `Papers.arxiv_2303_08431.gradC_def`,
  `Papers.arxiv_2303_08431.gradC_linK`: explicit policy gradient
  and vanishing of its linear factor at `linK`.
* `Papers.arxiv_2303_08431.abs_G_K_sub_sub_inner_le`: local quadratic Taylor remainder bound
  for the nonlinear residual value function `G_K`.
* `Papers.arxiv_2303_08431.costFun_sub_costFun_sub_inner_gradC_sub_quad_le`,
  `Papers.arxiv_2303_08431.abs_costFun_sub_inner_gradC_le`: second-order Taylor remainder bounds
  for `costFun` around `gradC`.
* `Papers.arxiv_2303_08431.hasFDerivAt_costFun`,
  `Papers.arxiv_2303_08431.continuousOn_costFun_lambda`: Fréchet differentiability on
  `interior (Lambda ...)` and continuity on `Lambda` (Lemma 6.4).

## Source correspondence

* `arxiv.tex`, Lemma 6.4 (`\label{lemma: grad of cost function}`, lines 554--595, 608--624),
  `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### Policy Gradient `gradC` and Taylor / Differentiability Calculus (Lemma 6.4) -/

/-- Policy gradient matrix `∇𝒞(K) = 2 E_K Σ_K^{ψψ} - Bᵀ Σ_K^{Gψ}`
(`\label{eq:nabla C-1}`, Lemma 6.4). -/
def gradC {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  2 • (E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K) - Bᵀ * SigmaGPsi μ₀ A B C Q R φ K K

/-- Definitional expansion of `gradC`. -/
theorem gradC_def {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    gradC μ₀ A B C Q R φ K =
      2 • (E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K) -
        Bᵀ * SigmaGPsi μ₀ A B C Q R φ K K := by
  rfl

/-- Policy gradient at `linK`: `∇𝒞(K^{lin}) = -Bᵀ Σ_{K^{lin}}^{Gψ}`. -/
theorem gradC_linK {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    gradC μ₀ A B C Q R φ (linK A B C Q R) =
      -(Bᵀ * SigmaGPsi μ₀ A B C Q R φ (linK A B C Q R) (linK A B C Q R)) := by
  rw [gradC_def, E_K_linK_eq_zero A B C hQ hR hctrl, Matrix.zero_mul, smul_zero, zero_sub]

/-- Second-order Taylor remainder bound for `G_K` on
`closedBall 0 ((c₁ + c₂) * (2 * c₁) * D₀)`. -/
theorem abs_G_K_sub_sub_inner_le {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' c₁ ρ₁ c₂ δ D₀ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) (hv : ‖v‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀) :
    |G_K A B C Q R φ K u - G_K A B C Q R φ K v -
        ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ| ≤
      (L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' / 2) * ‖u - v‖ ^ 2 := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm : Q.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ_pd.isHermitian.eq
  have hR_symm : R.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_pd.isHermitian.eq
  let Rad := (c₁ + c₂) * (2 * c₁) * D₀
  let L := L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ'
  have hL_nn : 0 ≤ L := by
    dsimp [L]; rw [L_G_def]; have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le
    have : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
    positivity
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v + t • (u - v)
  have hγ_rad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ Rad := fun t ht ↦ by
    have hγ_eq : γ t = (1 - t) • v + t • u := by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hγ_eq]
    calc ‖(1 - t) • v + t • u‖ ≤ ‖(1 - t) • v‖ + ‖t • u‖ := norm_add_le _ _
      _ = (1 - t) * ‖v‖ + t * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
            Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * Rad + t * Rad :=
          add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hu ht.1)
      _ = Rad := by ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ G_K A B C Q R φ K (γ s)) ⟪gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ t := by
    intro t _
    have hγ_d : HasDerivAt γ (u - v) t := by
      have hd := (hasDerivAt_const t v).add ((hasDerivAt_id t).smul_const (u - v))
      rw [zero_add, one_smul] at hd
      exact hd
    have hcomp := ((differentiable_G_K hQ_symm hR_symm hFeat hc₁ hρ₁ hK hℓ
      (γ t)).hasFDerivAt).comp_hasDerivAt t hγ_d
    rw [← inner_gradG_K_eq_fderiv] at hcomp
    exact hcomp
  have hcont_g : ContinuousOn (fun t ↦ ⟪gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_
    refine ⟨ε / (L * ‖u - v‖ ^ 2 + 1), by positivity, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, ← inner_sub_left]
    have h1 := norm_gradG_K_sub_le hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ
      (hγ_rad s hs) (hγ_rad t ht)
    have hγ_diff : γ s - γ t = (s - t) • (u - v) := by
      dsimp [γ]; rw [sub_smul]; abel
    calc |⟪gradG_K A B C Q R φ K (γ s) - gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ|
        ≤ ‖gradG_K A B C Q R φ K (γ s) - gradG_K A B C Q R φ K (γ t)‖ * ‖u - v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (L * ‖γ s - γ t‖) * ‖u - v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (L * ‖u - v‖ ^ 2) * |s - t| := by
          rw [hγ_diff, norm_smul, Real.norm_eq_abs]; ring
      _ ≤ (L * ‖u - v‖ ^ 2 + 1) * |s - t| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L * ‖u - v‖ ^ 2 + 1) * (ε / (L * ‖u - v‖ ^ 2 + 1)) := by
          rw [Real.dist_eq] at hdist
          exact mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ1 : γ 1 = u := by simp [γ]
  rw [hγ0, hγ1] at hFTC
  have hconst_int : ∫ _ in (0 : ℝ)..1, ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ =
      ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ := by
    simp
  have hdiff_int : G_K A B C Q R φ K u - G_K A B C Q R φ K v -
      ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ := by
    rw [← hFTC, ← hconst_int, ← intervalIntegral.integral_sub hcont_g.intervalIntegrable
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [inner_sub_left]
  have hcont_bd : ContinuousOn (fun t : ℝ ↦ L * ‖u - v‖ ^ 2 * (1 - t)) (Set.uIcc 0 1) :=
    continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
  have hcont_abs : ContinuousOn
      (fun t : ℝ ↦ |⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ|)
      (Set.uIcc 0 1) := by
    refine ContinuousOn.abs ?_
    have hce : (fun t : ℝ ↦ ⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ) =
        fun t ↦ ⟪gradG_K A B C Q R φ K (γ t), u - v⟫_ℝ - ⟪gradG_K A B C Q R φ K u, u - v⟫_ℝ :=
      funext fun t ↦ inner_sub_left _ _ _
    rw [hce]
    exact hcont_g.sub continuousOn_const
  rw [hdiff_int]
  calc |∫ t in (0 : ℝ)..1, ⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ|
      ≤ ∫ t in (0 : ℝ)..1,
          |⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, L * ‖u - v‖ ^ 2 * (1 - t) := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont_abs.intervalIntegrable
          hcont_bd.intervalIntegrable fun t ht ↦ ?_
        have h1 := norm_gradG_K_sub_le hCost hFeat hc₁ hc₂ hρ₁ hK hK_lam hδ hD₀ hℓ
          (hγ_rad t ht) hu
        have hγ_u : γ t - u = (-(1 - t)) • (u - v) := by
          dsimp [γ]; rw [neg_smul, sub_smul, one_smul]; abel
        calc |⟪gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u, u - v⟫_ℝ|
            ≤ ‖gradG_K A B C Q R φ K (γ t) - gradG_K A B C Q R φ K u‖ * ‖u - v‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (L * ‖γ t - u‖) * ‖u - v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = L * ‖u - v‖ ^ 2 * (1 - t) := by
              rw [hγ_u, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr ht.2)]; ring
    _ = (L / 2) * ‖u - v‖ ^ 2 := by
        have hlin : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
          change (∫ t in (0 : ℝ)..1, ((fun _ ↦ (1 : ℝ)) t - id t)) = 1 / 2
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            continuousOn_id.intervalIntegrable, intervalIntegral.integral_const]
          have hid : ∫ t in (0 : ℝ)..1, id t = (1 ^ 2 - 0 ^ 2) / 2 := integral_id
          rw [hid]
          norm_num
        rw [intervalIntegral.integral_const_mul, hlin]; ring

private lemma stronglyMeasurable_tsum_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ t, StronglyMeasurable (f t)) (hsum : ∀ x, Summable (fun t ↦ f t x)) :
    StronglyMeasurable (fun x ↦ ∑' t : ℕ, f t x) :=
  stronglyMeasurable_of_tendsto (f := fun N x ↦ ∑ t ∈ Finset.range N, f t x) atTop
    (fun N ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
      | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N))
    (tendsto_pi_nhds.mpr fun x ↦ (hsum x).hasSum.tendsto_sum_nat)

private lemma integrable_of_quad_bound_real {n d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {D₀ σ_x : ℝ}
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_sm : StronglyMeasurable f) {M : ℝ} (hbd : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ 2) (hM : 0 ≤ M) :
    Integrable f μ₀ := by
  obtain ⟨_, _, _, hae, _⟩ := initDistrAssump_iff.mp hμ₀
  refine Integrable.of_bound hf_sm.aestronglyMeasurable (M * D₀ ^ 2) ?_
  filter_upwards [hae] with x hx
  exact (hbd x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hM)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def traceMulCLM' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : Matrix κ ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (M * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }

end

private lemma inner_neg_mul_toEuclideanLin_eq_trace {n p d : ℕ}
    (B : Matrix (Fin n) (Fin p) ℝ) (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (ψ : EuclideanSpace ℝ (Fin n ⊕ Fin d)) :
    ⟪g, -((B * Δ).toEuclideanLin ψ)⟫_ℝ =
      -((Δᵀ * Bᵀ) * Matrix.vecMulVec g.ofLp ψ.ofLp).trace := by
  rw [inner_neg_right, inner_toEuclideanLin_eq_trace_vecMulVec]
  congr 1
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul]
  have hvecT : (Matrix.vecMulVec ψ.ofLp g.ofLp)ᵀ = Matrix.vecMulVec g.ofLp ψ.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [hvecT, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma SigmaGPsi_eq_integral_gc {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K K_eval : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaGPsi μ₀ A B C Q R φ K K_eval = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K_eval x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K_eval x₀ t)).ofLp) ∂μ₀ :=
  SigmaGPsi_def μ₀ A B C Q R φ K K_eval

end

private lemma continuous_gradGStage_gc {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' : ℝ}
    (hFeat : FeatureAssump φ ℓ ℓ') :
    Continuous (gradGStage A B C Q R φ K) := by
  have hfn : gradGStage A B C Q R φ K = fun x ↦
      (2 : ℝ) • ((LinearMap.toContinuousLinearMap (F12_K A B C Q R K).toEuclideanLin) (φ x) +
        (fderiv ℝ φ x).adjoint
          ((LinearMap.toContinuousLinearMap (-((k2 K)ᵀ * R)).toEuclideanLin) (policyAct φ K x) +
            (LinearMap.toContinuousLinearMap
              ((C - B * k2 K)ᵀ * P_K1 A B Q R (k1 K)).toEuclideanLin)
              (traj A B C φ K x 1))) := by
    ext x i
    rw [gradGStage_def, two_smul ℕ, ← two_smul ℝ]
    simp [Matrix.toLpLin_apply]
  rw [hfn]
  have hpa : Continuous (policyAct φ K) := by
    have hpe : policyAct φ K = fun x ↦
        -(LinearMap.toContinuousLinearMap K.toEuclideanLin (psi φ x)) :=
      funext (policyAct_def φ K)
    rw [hpe]
    exact ((LinearMap.toContinuousLinearMap K.toEuclideanLin).continuous.comp
      (continuous_psi hFeat.continuous)).neg
  have hadj : Continuous (fun x ↦ (fderiv ℝ φ x).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin d))).continuous.comp hFeat.continuous_fderiv
  have htr1 : Continuous (fun x ↦ traj A B C φ K x 1) :=
    (differentiable_traj_init A B C hFeat K 1).continuous
  refine continuous_const_smul (2 : ℝ) |>.comp ?_
  refine ((LinearMap.toContinuousLinearMap _).continuous.comp hFeat.continuous).add ?_
  refine hadj.clm_apply ?_
  exact ((LinearMap.toContinuousLinearMap _).continuous.comp hpa).add
    ((LinearMap.toContinuousLinearMap _).continuous.comp htr1)

private lemma stronglyMeasurable_gradG_K_gc {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' c₁ ρ₁ c₂ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    StronglyMeasurable (gradG_K A B C Q R φ K) := by
  have heq : gradG_K A B C Q R φ K = fun x ↦
      ∑' t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t)) :=
    funext (gradG_K_eq_tsum hQ hR hFeat hc₁ hρ₁ hK hℓ)
  rw [heq]
  have hsm_all : ∀ t : ℕ, StronglyMeasurable (fun x ↦
      (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t))) := fun t ↦ by
    have hf_lip : Continuous (fun x ↦ fderiv ℝ (fun y ↦ traj A B C φ K y t) x) := by
      let L := c₂ * ℓ' * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) * ((ρ₁ + 1) / 2) ^ (t - 1)
      have hL_nn : 0 ≤ L := by
        have := hFeat.pos_gradLip.le
        have : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hK).2
        have : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
        have : 0 ≤ (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
        positivity
      refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy ⊢
      calc ‖fderiv ℝ (fun z ↦ traj A B C φ K z t) y -
              fderiv ℝ (fun z ↦ traj A B C φ K z t) x‖
          ≤ L * ‖y - x‖ := fderiv_traj_init_sub_norm_le hFeat hc₁ hρ₁ hK hℓ y x t
        _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    have hadj : Continuous (fun x ↦ (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := EuclideanSpace ℝ (Fin n))).continuous.comp hf_lip
    have hgs : Continuous (fun x ↦ gradGStage A B C Q R φ K (traj A B C φ K x t)) :=
      (continuous_gradGStage_gc hFeat).comp (differentiable_traj_init A B C hFeat K t).continuous
    exact (hadj.clm_apply hgs).stronglyMeasurable
  exact stronglyMeasurable_of_tendsto (f := fun N x ↦ ∑ t ∈ Finset.range N,
      (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t))) atTop
    (fun N ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
      | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hsm_all N))
    (tendsto_pi_nhds.mpr fun x ↦
      (summable_adjoint_fderiv_traj_gradGStage hQ hR hFeat hc₁ hρ₁ hK hℓ x).hasSum.tendsto_sum_nat)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma continuous_vecMulVec_gc {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

private lemma integrable_tsum_gradG_psi_gc {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ : ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK' : K' ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    (∀ x₀, Summable (fun t : ℕ ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) ∧
    Integrable (fun x₀ ↦ ∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp) μ₀ := by
  let C_g := 2 * (2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ +
    Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2)
  have hCg_nn : 0 ≤ C_g := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K); positivity
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_pos : 0 < ρ := by linarith [hρ₁.1, hρ₁.2, hρ_eq]
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  let M : ℝ := C_g * (2 * c₁) ^ 2 / (1 - ρ ^ 2)
  have hM : 0 ≤ M := by have : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ_sq_lt; positivity
  have hG : ∀ x, ‖gradG_K A B C Q R φ K x‖ ≤ M * ‖x‖ := fun x ↦ by
    rw [gradG_K_eq_tsum hQ hR hFeat hc₁ hρ₁ hK hℓ x]
    have hterm : ∀ t : ℕ, ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
        (gradGStage A B C Q R φ K (traj A B C φ K x t))‖ ≤
        (C_g * (2 * c₁) ^ 2 * ‖x‖) * (ρ ^ 2) ^ t := fun t ↦ by
      have hJ := opNorm_fderiv_traj_init_le hFeat hc₁ hρ₁ hK hℓ x t
      have hxt := traj_norm_le hFeat hc₁ hρ₁ hK hℓ x t
      have hgs := norm_gradGStage_le hQ hR hFeat hρ₁ hK (traj A B C φ K x t)
      rw [hρ_eq] at hJ hxt
      calc ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
              (gradGStage A B C Q R φ K (traj A B C φ K x t))‖
          ≤ ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint‖ *
              ‖gradGStage A B C Q R φ K (traj A B C φ K x t)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * c₁ * ρ ^ t) * (C_g * (2 * c₁ * ρ ^ t * ‖x‖)) := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul hJ (hgs.trans (mul_le_mul_of_nonneg_left hxt hCg_nn))
              (norm_nonneg _) (by positivity)
        _ = (C_g * (2 * c₁) ^ 2 * ‖x‖) * (ρ ^ 2) ^ t := by ring
    have hgeom := (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
      (C_g * (2 * c₁) ^ 2 * ‖x‖)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
    calc ‖∑' t : ℕ, (fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
            (gradGStage A B C Q R φ K (traj A B C φ K x t))‖
        ≤ ∑' t : ℕ, ‖(fderiv ℝ (fun y ↦ traj A B C φ K y t) x).adjoint
              (gradGStage A B C Q R φ K (traj A B C φ K x t))‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' t : ℕ, (C_g * (2 * c₁) ^ 2 * ‖x‖) * (ρ ^ 2) ^ t := hs.tsum_le_tsum hterm hgeom
      _ = M * ‖x‖ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; dsimp [M]; ring
  have hbd_step : ∀ x₀, (Summable (fun t : ℕ ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) ∧
      ‖∑' t : ℕ, Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp‖ ≤
      ((M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2)) * (2 * c₁) ^ 2 / (1 - ρ ^ 2)) * ‖x₀‖ ^ 2 :=
    fun x₀ ↦ by
      have := hFeat.pos_lip.le
      refine norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK' hℓ (x₀ := x₀) (fun t ↦ ?_) (by positivity)
      rw [frobenius_norm_vecMulVec]
      have hxt1 : ‖traj A B C φ K' x₀ (t + 1)‖ ≤ (2 * c₁) * ‖traj A B C φ K' x₀ t‖ := by
        rw [show traj A B C φ K' x₀ (t + 1) =
            traj A B C φ K' (traj A B C φ K' x₀ t) 1 by rw [← traj_add, Nat.add_comm 1 t]]
        have hbd := traj_norm_le hFeat hc₁ hρ₁ hK' hℓ (traj A B C φ K' x₀ t) 1
        rw [pow_one] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (by linarith [hρ₁.2])) (norm_nonneg _))
      calc ‖gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))‖ *
            ‖psi φ (traj A B C φ K' x₀ t)‖
          ≤ (M * (2 * c₁ * ‖traj A B C φ K' x₀ t‖)) *
              (Real.sqrt (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖) :=
            mul_le_mul ((hG _).trans (mul_le_mul_of_nonneg_left hxt1 hM))
              (norm_psi_le hFeat _) (norm_nonneg _) (by positivity)
        _ = M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by ring
  refine ⟨fun x₀ ↦ (hbd_step x₀).1, ?_⟩
  have hsm_G := stronglyMeasurable_gradG_K_gc hQ hR hFeat hc₁ hρ₁ hK hℓ
  have hsm_all : ∀ t : ℕ, StronglyMeasurable (fun x₀ ↦
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp) := fun t ↦ by
    have h1 := hsm_G.comp_measurable
      (differentiable_traj_init A B C hFeat K' (t + 1)).continuous.measurable
    have h2 := ((continuous_psi hFeat.continuous).comp
      (differentiable_traj_init A B C hFeat K' t).continuous).stronglyMeasurable
    exact (continuous_vecMulVec_gc.stronglyMeasurable.comp_measurable
      (h1.measurable.prodMk h2.measurable))
  have hsm : StronglyMeasurable (fun x₀ ↦ ∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp) :=
    stronglyMeasurable_of_tendsto (f := fun N x₀ ↦ ∑ t ∈ Finset.range N,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp) atTop
      (fun N ↦ by
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
        | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hsm_all N))
      (tendsto_pi_nhds.mpr fun x₀ ↦ (hbd_step x₀).1.hasSum.tendsto_sum_nat)
  obtain ⟨_, _, _, hae, _⟩ := initDistrAssump_iff.mp hμ₀
  have hM_tot : 0 ≤ (M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2)) * (2 * c₁) ^ 2 / (1 - ρ ^ 2) := by
    have := sub_pos.mpr hρ_sq_lt; positivity
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (((M * (2 * c₁) * Real.sqrt (1 + ℓ ^ 2)) * (2 * c₁) ^ 2 / (1 - ρ ^ 2)) * D₀ ^ 2) ?_
  filter_upwards [hae] with x₀ hx₀
  exact (hbd_step x₀).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x₀) hx₀ 2) hM_tot)

end

private lemma traj_norm_le_rad_gc {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {ℓ ℓ' c₁ ρ₁ c₂ D₀ : ℝ}
    (hFeat : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hD₀ : 0 < D₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀) (t : ℕ) :
    ‖traj A B C φ K x₀ t‖ ≤ (c₁ + c₂) * (2 * c₁) * D₀ := by
  have hρ_pos : 0 < (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
  have hρ_lt1 : (ρ₁ + 1) / 2 < 1 := by linarith [hρ₁.2]
  have h1 : ‖traj A B C φ K x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * D₀ :=
    (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x₀ t).trans
      (mul_le_mul_of_nonneg_left hx₀ (by positivity))
  have h2 : (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * D₀ ≤ (2 * c₁) * 1 * D₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by positivity)) hD₀.le
  have h3 : 1 ≤ c₁ + c₂ := by linarith
  calc ‖traj A B C φ K x₀ t‖ ≤ (2 * c₁) * 1 * D₀ := h1.trans h2
    _ = 1 * ((2 * c₁) * D₀) := by ring
    _ ≤ (c₁ + c₂) * ((2 * c₁) * D₀) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (c₁ + c₂) * (2 * c₁) * D₀ := by ring

private lemma rterm_tsum_norm_le_gc {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK_om : K ∈ Omega A B C c₁ ρ₁ c₂) (hK'_om : K' ∈ Omega A B C c₁ ρ₁ c₂)
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hδ1 : δ ≤ 1)
    (hD₀ : 0 < D₀) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀) :
    ‖∑' t : ℕ, (G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin
          (psi φ (traj A B C φ K' x₀ t))) -
        G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin
          (psi φ (traj A B C φ K' x₀ t))) -
        ⟪gradG_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin
          (psi φ (traj A B C φ K' x₀ t))),
          (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t)) -
          (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))⟫_ℝ)‖ ≤
      (Gamma A B C Q R * L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
        C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ / 2) * ‖K' - K‖ ^ 2 := by
  let Γ := Gamma A B C Q R
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  let L := L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hL_nn : 0 ≤ L := by
    dsimp [L]; rw [L_G_def]; have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le; positivity
  have hℓ1 : ℓ ≤ 1 := by
    have h12 : 1 ≤ c₁ * c₂ := by nlinarith
    have hle : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hFeat.pos_lip.le h12
    linarith [hρ₁.1]
  have hsq : Real.sqrt (1 + ℓ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hFeat.pos_lip.le])
  let rterm : ℕ → ℝ := fun t ↦
    G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
    G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
    ⟪gradG_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))),
      (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t)) -
      (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))⟫_ℝ
  have hr_term_le : ∀ t : ℕ,
      ‖rterm t‖ ≤ (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (ρ ^ 2) ^ t := fun t ↦ by
    let ut := (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
    let vt := (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
    have hut_rad : ‖ut‖ ≤ (c₁ + c₂) * c * D₀ := by
      have hu_eq : ut = traj A B C φ K' x₀ (t + 1) := (traj_succ_Hmat A B C φ K' x₀ t).symm
      rw [hu_eq]
      exact traj_norm_le_rad_gc hFeat hc₁ hc₂ hρ₁ hK'_om hℓ hD₀ hx₀ (t + 1)
    have hvt_rad : ‖vt‖ ≤ (c₁ + c₂) * c * D₀ := by
      have hv_split : vt = (A - B * k1 K).toEuclideanLin (traj A B C φ K' x₀ t) +
          (C - B * k2 K).toEuclideanLin (φ (traj A B C φ K' x₀ t)) :=
        Hmat_sub_mul_toEuclideanLin_psi A B C φ K _
      have hA : Matrix.spectralNorm (A - B * k1 K) ≤ c₁ := by
        have h1 := spectralNorm_pow_le_of_mem_omega hc₁ hK_om 1
        rw [pow_one, pow_one] at h1
        exact h1.trans (mul_le_of_le_one_right (zero_le_one.trans hc₁) hρ₁.2.le)
      have hC : Matrix.spectralNorm (C - B * k2 K) ≤ c₂ := (mem_omega_iff.mp hK_om).2
      have hxt : ‖traj A B C φ K' x₀ t‖ ≤ c * D₀ := by
        have h1 := (traj_norm_le hFeat hc₁ hρ₁ hK'_om hℓ x₀ t).trans
          (mul_le_mul_of_nonneg_left hx₀ (by positivity))
        have h2 : c * ρ ^ t * D₀ ≤ c * 1 * D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by positivity)) hD₀.le
        linarith
      have h1 : ‖(A - B * k1 K).toEuclideanLin (traj A B C φ K' x₀ t)‖ ≤
          c₁ * ‖traj A B C φ K' x₀ t‖ :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      have h2 : ‖(C - B * k2 K).toEuclideanLin (φ (traj A B C φ K' x₀ t))‖ ≤
          c₂ * ‖traj A B C φ K' x₀ t‖ :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
          mul_le_mul hC ((hFeat.norm_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ1))
            (norm_nonneg _) ((Matrix.spectralNorm_nonneg _).trans hC)
      rw [hv_split]
      exact (norm_add_le _ _).trans <| by
        calc ‖(A - B * k1 K).toEuclideanLin (traj A B C φ K' x₀ t)‖ +
              ‖(C - B * k2 K).toEuclideanLin (φ (traj A B C φ K' x₀ t))‖
            ≤ (c₁ + c₂) * ‖traj A B C φ K' x₀ t‖ := by linarith
          _ ≤ (c₁ + c₂) * (c * D₀) := mul_le_mul_of_nonneg_left hxt (by linarith)
          _ = (c₁ + c₂) * c * D₀ := by ring
    have hG_step := abs_G_K_sub_sub_inner_le hCost hFeat hc₁ hc₂ hρ₁ hK_om hK hδ1 hD₀ hℓ
      hut_rad hvt_rad
    have huv_eq : ut - vt = -((B * (K' - K)).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) := by
      have hM : (Hmat A C - B * K') - (Hmat A C - B * K) = -(B * (K' - K)) := by
        rw [Matrix.mul_sub]; abel
      dsimp [ut, vt]
      rw [← LinearMap.sub_apply, ← map_sub, hM, map_neg, LinearMap.neg_apply]
    have huv_bd : ‖ut - vt‖ ≤ Γ * ‖K' - K‖ * (Real.sqrt 2 * (c * ρ ^ t * D₀)) := by
      rw [huv_eq, norm_neg]
      have hB : Matrix.spectralNorm (B * (K' - K)) ≤ Γ * ‖K' - K‖ :=
        (Matrix.spectralNorm_mul_le B (K' - K)).trans
          (mul_le_mul (spectralNorm_B_le_gamma A B C Q R) (Matrix.spectralNorm_le_frobenius_norm _)
            (Matrix.spectralNorm_nonneg _) (by positivity))
      have hψ : ‖psi φ (traj A B C φ K' x₀ t)‖ ≤ Real.sqrt 2 * (c * ρ ^ t * D₀) :=
        ((norm_psi_le hFeat _).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left
            ((traj_norm_le hFeat hc₁ hρ₁ hK'_om hℓ x₀ t).trans
              (mul_le_mul_of_nonneg_left hx₀ (by positivity))) (Real.sqrt_nonneg _))
      exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
        ((mul_le_mul hB hψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have huv_sq : ‖ut - vt‖ ^ 2 ≤
        2 * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 * (ρ ^ 2) ^ t := by
      calc ‖ut - vt‖ ^ 2 ≤ (Γ * ‖K' - K‖ * (Real.sqrt 2 * (c * ρ ^ t * D₀))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) huv_bd 2
        _ = (Real.sqrt 2 ^ 2) * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 * (ρ ^ 2) ^ t := by
            rw [← pow_mul, mul_comm 2 t, pow_mul]; ring
        _ = 2 * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 * (ρ ^ 2) ^ t := by
            rw [Real.sq_sqrt (by norm_num)]
    rw [Real.norm_eq_abs]
    calc |rterm t| ≤ (L / 2) * ‖ut - vt‖ ^ 2 := hG_step
      _ ≤ (L / 2) * (2 * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 * (ρ ^ 2) ^ t) :=
          mul_le_mul_of_nonneg_left huv_sq (by positivity)
      _ = (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (ρ ^ 2) ^ t := by ring
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun t : ℕ ↦ (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (ρ ^ 2) ^ t) :=
    (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left _
  have hs_norm : Summable (fun t : ℕ ↦ ‖rterm t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hr_term_le hgeom
  have h1m_sq : (1 - ρ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
  have hgeom_bd : 1 / (1 - ρ ^ 2) ≤ 1 / (1 - ρ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos h1mρ) h1m_sq
  have hc2_c3 : c ^ 2 ≤ 2 * c ^ 3 := by
    have hc1_2 : (2 : ℝ) ≤ c := by dsimp [c]; linarith
    nlinarith [sq_nonneg c]
  have hcoeff_le : L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2 ≤
      L * Γ ^ 2 * (2 * c ^ 3) * D₀ ^ 2 * ‖K' - K‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hc2_c3 (by positivity)
  calc ‖∑' t : ℕ, rterm t‖ ≤ ∑' t : ℕ, ‖rterm t‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' t : ℕ, (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (ρ ^ 2) ^ t :=
        hs_norm.tsum_le_tsum hr_term_le hgeom
    _ = (L * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (1 / (1 - ρ ^ 2)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt, one_div]
    _ ≤ (L * Γ ^ 2 * (2 * c ^ 3) * D₀ ^ 2 * ‖K' - K‖ ^ 2) * (1 / (1 - ρ) ^ 2) :=
        mul_le_mul hcoeff_le hgeom_bd (by positivity) (by positivity)
    _ = (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖K' - K‖ ^ 2 := by
        dsimp [L, c, ρ]; rw [C_1_def]; ring

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- Second-order Taylor remainder bound around the policy gradient `gradC` and Riccati-Hessian
quadratic term (`arxiv.tex:554-595, 608-624`). -/
theorem costFun_sub_costFun_sub_inner_gradC_sub_quad_le {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ) :
    |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
        ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
          SigmaPsiPsi μ₀ A B C φ K').trace| ≤
      (2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) *
          ‖K - linK A B C Q R‖ +
        Gamma A B C Q R * L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
          C_1 c₁ ρ₁ (Gamma A B C Q R) D₀) * ‖K' - K‖ ^ 2 := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm : Q.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ_pd.isHermitian.eq
  have hR_symm : R.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_pd.isHermitian.eq
  have hK_om : K ∈ Omega A B C c₁ ρ₁ c₂ := hLam_om hK
  have hK'_om : K' ∈ Omega A B C c₁ ρ₁ c₂ := hLam_om hK'
  let Γ := Gamma A B C Q R
  let L := L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hδ1 : δ ≤ 1 := hδ.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have hae : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hμ₀).2.2.2.1
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hμ₀).1
  have hcd := costFun_sub_costFun hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om hK'_om hℓ
  have hgradC_ip : policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) =
      2 * ((K' - K)ᵀ * E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K).trace -
        ((K' - K)ᵀ * Bᵀ * SigmaGPsi μ₀ A B C Q R φ K K).trace := by
    rw [policyInnerCLM_apply, gradC_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [two_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_assoc]
    ring
  let Δ := K' - K
  let u : EuclideanSpace ℝ (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) :=
    fun x₀ t ↦ (Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
  let v : EuclideanSpace ℝ (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) :=
    fun x₀ t ↦ (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))
  let gterm : EuclideanSpace ℝ (Fin n) → ℕ → ℝ :=
    fun x₀ t ↦ G_K A B C Q R φ K (u x₀ t) - G_K A B C Q R φ K (v x₀ t)
  let iterm : EuclideanSpace ℝ (Fin n) → ℕ → ℝ :=
    fun x₀ t ↦ ⟪gradG_K A B C Q R φ K (u x₀ t), u x₀ t - v x₀ t⟫_ℝ
  let rterm : EuclideanSpace ℝ (Fin n) → ℕ → ℝ :=
    fun x₀ t ↦ gterm x₀ t - iterm x₀ t
  have hu_eq : ∀ x₀ t, u x₀ t = traj A B C φ K' x₀ (t + 1) :=
    fun x₀ t ↦ (traj_succ_Hmat A B C φ K' x₀ t).symm
  have huv_eq : ∀ x₀ t, u x₀ t - v x₀ t =
      -((B * Δ).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) := fun x₀ t ↦ by
    have hM : (Hmat A C - B * K') - (Hmat A C - B * K) = -(B * Δ) := by
      dsimp [Δ]; rw [Matrix.mul_sub]; abel
    dsimp [u, v]
    rw [← LinearMap.sub_apply, ← map_sub, hM, map_neg, LinearMap.neg_apply]
  let C_G := (Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 +
    2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ) * (2 * c₁) ^ 2 /
    (1 - ((ρ₁ + 1) / 2) ^ 2)
  have h1m_sq2 : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have hCG_nn : 0 ≤ C_G := by
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K); positivity
  have hG_bd : ∀ y : EuclideanSpace ℝ (Fin n), |G_K A B C Q R φ K y| ≤ C_G * ‖y‖ ^ 2 := fun y ↦ by
    rw [G_K_def, ← Real.norm_eq_abs]
    have := hFeat.pos_lip.le; have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
    exact (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK_om hℓ (fun t ↦ by
      simpa only [Real.norm_eq_abs] using abs_gStage_le A B C Q R hFeat K _) (by positivity)).2
  let C_H := C_G * (Matrix.spectralNorm (Hmat A C - B * K') ^ 2 +
    Matrix.spectralNorm (Hmat A C - B * K) ^ 2) * (1 + ℓ ^ 2)
  have hCH_nn : 0 ≤ C_H := by
    have := hFeat.pos_lip.le
    have := Matrix.spectralNorm_nonneg (Hmat A C - B * K')
    have := Matrix.spectralNorm_nonneg (Hmat A C - B * K); positivity
  have hg_bd : ∀ x₀ t, |gterm x₀ t| ≤ C_H * ‖traj A B C φ K' x₀ t‖ ^ 2 := fun x₀ t ↦ by
    have hb : ∀ M : Matrix (Fin n) (Fin n ⊕ Fin d) ℝ,
        |G_K A B C Q R φ K (M.toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))| ≤
          C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 :=
      fun M ↦ by
        have hψ_sq : ‖psi φ (traj A B C φ K' x₀ t)‖ ^ 2 ≤
            (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by
          rw [norm_psi_sq]
          have := pow_le_pow_left₀ (norm_nonneg _) (hFeat.norm_le (traj A B C φ K' x₀ t)) 2
          nlinarith
        calc |G_K A B C Q R φ K (M.toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))|
            ≤ C_G * (Matrix.spectralNorm M * ‖psi φ (traj A B C φ K' x₀ t)‖) ^ 2 :=
              (hG_bd _).trans <| mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _)
                  (Matrix.norm_toEuclideanLin_le_spectralNorm M _) 2) hCG_nn
          _ ≤ C_G * (Matrix.spectralNorm M ^ 2 *
                ((1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2)) := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hψ_sq (sq_nonneg _)) hCG_nn
          _ = C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by
              ring
    exact (abs_sub _ _).trans (by
      dsimp [C_H]; linarith [hb (Hmat A C - B * K'), hb (Hmat A C - B * K)])
  have hsum_g : ∀ x₀, Summable (gterm x₀) := fun x₀ ↦
    (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK'_om hℓ (fun t ↦ by
      simpa only [Real.norm_eq_abs] using hg_bd x₀ t) hCH_nn).1
  have hGK_sm : StronglyMeasurable (G_K A B C Q R φ K) :=
    (differentiable_G_K hQ_symm hR_symm hFeat hc₁ hρ₁ hK_om hℓ).continuous.stronglyMeasurable
  have hint_g : Integrable (fun x₀ ↦ ∑' t : ℕ, gterm x₀ t) μ₀ := by
    have hsm_g := stronglyMeasurable_tsum_real (fun t ↦ by
      have hψc := (continuous_psi hFeat.continuous).comp
        (differentiable_traj_init A B C hFeat K' t).continuous
      exact (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
        (Hmat A C - B * K').toEuclideanLin).continuous.comp hψc).measurable)).sub
        (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
          (Hmat A C - B * K).toEuclideanLin).continuous.comp hψc).measurable))) hsum_g
    exact integrable_of_quad_bound_real hμ₀ hsm_g (fun x₀ ↦
      (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK'_om hℓ (fun t ↦ by
        simpa only [Real.norm_eq_abs] using hg_bd x₀ t) hCH_nn).2) (by positivity)
  obtain ⟨hsum_S', hint_S'⟩ :=
    integrable_tsum_gradG_psi_gc hQ_symm hR_symm hFeat hμ₀ hc₁ hρ₁ hK_om hK'_om hℓ
  have hinner_eq : ∀ x₀ t, iterm x₀ t = -(traceMulCLM' (Δᵀ * Bᵀ)
      (Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) := fun x₀ t ↦ by
    dsimp [iterm, traceMulCLM']
    rw [huv_eq, hu_eq]
    exact inner_neg_mul_toEuclideanLin_eq_trace B Δ _ _
  have hsum_i : ∀ x₀, Summable (iterm x₀) := fun x₀ ↦ by
    change Summable (fun t ↦ iterm x₀ t)
    simp_rw [hinner_eq]
    exact ((hsum_S' x₀).map (traceMulCLM' (Δᵀ * Bᵀ)) (traceMulCLM' (Δᵀ * Bᵀ)).continuous).neg
  have hitsum_i : ∀ x₀, ∑' t : ℕ, iterm x₀ t = -(traceMulCLM' (Δᵀ * Bᵀ) (∑' t : ℕ,
      Matrix.vecMulVec (gradG_K A B C Q R φ K (traj A B C φ K' x₀ (t + 1))).ofLp
        (psi φ (traj A B C φ K' x₀ t)).ofLp)) := fun x₀ ↦ by
    simp_rw [hinner_eq, tsum_neg, (traceMulCLM' (Δᵀ * Bᵀ)).map_tsum (hsum_S' x₀)]
  have hint_i : Integrable (fun x₀ ↦ ∑' t : ℕ, iterm x₀ t) μ₀ := by
    simp_rw [hitsum_i]; exact ((traceMulCLM' (Δᵀ * Bᵀ)).integrable_comp hint_S').neg
  have hint_i_eq : ∫ x₀, (∑' t : ℕ, iterm x₀ t) ∂μ₀ =
      -((Δᵀ * Bᵀ) * SigmaGPsi μ₀ A B C Q R φ K K').trace := by
    simp_rw [hitsum_i]
    rw [integral_neg, (traceMulCLM' (Δᵀ * Bᵀ)).integral_comp_comm hint_S',
      ← SigmaGPsi_eq_integral_gc]
    rfl
  have hint_r : Integrable (fun x₀ ↦ ∑' t : ℕ, rterm x₀ t) μ₀ := by
    have hcongr : (fun x₀ ↦ ∑' t : ℕ, rterm x₀ t) =
        fun x₀ ↦ (∑' t : ℕ, gterm x₀ t) - (∑' t : ℕ, iterm x₀ t) :=
      funext fun x₀ ↦ (hsum_g x₀).tsum_sub (hsum_i x₀)
    rw [hcongr]; exact hint_g.sub hint_i
  have hint_g_split : ∫ x₀, (∑' t : ℕ, gterm x₀ t) ∂μ₀ =
      ∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀ + ∫ x₀, (∑' t : ℕ, iterm x₀ t) ∂μ₀ := by
    rw [← integral_add hint_r hint_i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only [rterm]
    rw [(hsum_g x₀).tsum_sub (hsum_i x₀), sub_add_cancel]
  have hmain_eq : costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
        ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
          SigmaPsiPsi μ₀ A B C φ K').trace =
      2 * (Δᵀ * E_K A B C Q R K * (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace +
        (∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀ +
          (Δᵀ * Bᵀ * (SigmaGPsi μ₀ A B C Q R φ K K -
            SigmaGPsi μ₀ A B C Q R φ K K')).trace) := by
    have hg_eq : (∫ x₀, (∑' t : ℕ, (G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin
            (psi φ (traj A B C φ K' x₀ t))) -
          G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin
            (psi φ (traj A B C φ K' x₀ t))))) ∂μ₀) =
        ∫ x₀, (∑' t : ℕ, gterm x₀ t) ∂μ₀ := rfl
    have h1 : (Δᵀ * E_K A B C Q R K *
          (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace =
        (Δᵀ * E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K').trace -
          (Δᵀ * E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    have h2 : (Δᵀ * Bᵀ *
          (SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K')).trace =
        (Δᵀ * Bᵀ * SigmaGPsi μ₀ A B C Q R φ K K).trace -
          (Δᵀ * Bᵀ * SigmaGPsi μ₀ A B C Q R φ K K').trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [hcd, hgradC_ip, hg_eq, hint_g_split, hint_i_eq, h1, h2]
    dsimp [Δ]; ring
  have hterm1_bd : |2 * (Δᵀ * E_K A B C Q R K *
        (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace| ≤
      (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖) * ‖Δ‖ ^ 2 := by
    have hE := norm_E_K_le hCost hctrl hc₁ hc₂ hρ₁ hK_om hK hlinK hδ
    have hS := norm_SigmaPsiPsi_sub_le hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hLam_om hK hK'
    have hCE_nn : 0 ≤ C_E c₁ ρ₁ c₂ Γ := by
      rw [C_E_def]; have : 0 ≤ c₂ := zero_le_one.trans hc₂; positivity
    have hC1_nn : 0 ≤ C_1 c₁ ρ₁ Γ D₀ := by rw [C_1_def]; positivity
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |(Δᵀ * E_K A B C Q R K *
            (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace|
        ≤ 2 * (‖Δ‖ * Matrix.spectralNorm (E_K A B C Q R K) *
            ‖SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K‖) :=
          mul_le_mul_of_nonneg_left (abs_trace_transpose_mul_mul_le _ _ _) (by norm_num)
      _ ≤ 2 * (‖Δ‖ * (C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖) *
            (C_1 c₁ ρ₁ Γ D₀ * ‖Δ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hE (norm_nonneg _)) hS (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg hCE_nn (norm_nonneg _)))) (by norm_num)
      _ = (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖) * ‖Δ‖ ^ 2 := by ring
  have hterm3_bd : |(Δᵀ * Bᵀ *
        (SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K')).trace| ≤
      (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 := by
    have hB : Matrix.spectralNorm Bᵀ ≤ Γ := by
      rw [Matrix.spectralNorm_transpose]; exact spectralNorm_B_le_gamma A B C Q R
    have hS := norm_SigmaGPsi_sub_le hCost hFeat hμ₀ hc₁ hc₂ hρ₁ hℓ hδ1 hLam_om hK hK'
    have hC2_nn : 0 ≤ C_2 c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' := by
      have : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
      have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le
      have : 0 ≤ c₂ := zero_le_one.trans hc₂
      rw [C_2_def, C_1_def, L_G_def]; positivity
    calc |(Δᵀ * Bᵀ * (SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K')).trace|
        ≤ ‖Δ‖ * Matrix.spectralNorm Bᵀ *
            ‖SigmaGPsi μ₀ A B C Q R φ K K - SigmaGPsi μ₀ A B C Q R φ K K'‖ :=
          abs_trace_transpose_mul_mul_le _ _ _
      _ ≤ ‖Δ‖ * Γ * (C_2 c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * ‖Δ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) hS (norm_nonneg _)
            (by positivity)
      _ = (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 := by dsimp [L]; rw [C_2_def]; ring
  have hterm2_bd : |∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀| ≤
      (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀‖
        ≤ ∫ x₀, ‖∑' t : ℕ, rterm x₀ t‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 ∂μ₀ :=
          integral_mono_ae hint_r.norm (integrable_const _) (hae.mono fun x₀ hx₀ ↦
            rterm_tsum_norm_le_gc hCost hFeat hc₁ hc₂ hρ₁ hK_om hK'_om hK hδ1 hD₀ hℓ hx₀)
      _ = (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 := by simp
  rw [hmain_eq]
  calc |2 * (Δᵀ * E_K A B C Q R K *
            (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace +
          (∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀ +
            (Δᵀ * Bᵀ * (SigmaGPsi μ₀ A B C Q R φ K K -
              SigmaGPsi μ₀ A B C Q R φ K K')).trace)|
      ≤ |2 * (Δᵀ * E_K A B C Q R K *
            (SigmaPsiPsi μ₀ A B C φ K' - SigmaPsiPsi μ₀ A B C φ K)).trace| +
          (|∫ x₀, (∑' t : ℕ, rterm x₀ t) ∂μ₀| +
            |(Δᵀ * Bᵀ * (SigmaGPsi μ₀ A B C Q R φ K K -
              SigmaGPsi μ₀ A B C Q R φ K K')).trace|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖) * ‖Δ‖ ^ 2 +
          ((Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2 +
            (Γ * L * C_1 c₁ ρ₁ Γ D₀ / 2) * ‖Δ‖ ^ 2) :=
        add_le_add hterm1_bd (add_le_add hterm2_bd hterm3_bd)
    _ = (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * ‖K - linK A B C Q R‖ +
          Γ * L * C_1 c₁ ρ₁ Γ D₀) * ‖Δ‖ ^ 2 := by ring

end

/-- Uniform quadratic remainder bound on `costFun` around its first-order linear approximation
`policyInnerCLM (gradC ... K)` on `Lambda (linK A B C Q R) δ`. -/
theorem abs_costFun_sub_inner_gradC_le {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ) :
    |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)| ≤
      ((1 + Gamma A B C Q R ^ 2 * C_P c₁ ρ₁ (Gamma A B C Q R)) *
          (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) +
        2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * δ +
        Gamma A B C Q R * L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
          C_1 c₁ ρ₁ (Gamma A B C Q R) D₀) * ‖K' - K‖ ^ 2 := by
  let Γ := Gamma A B C Q R
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hδ1 : δ ≤ 1 := hδ.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hℓ1 : ℓ ≤ 1 := by
    have h12 : 1 ≤ c₁ * c₂ := by nlinarith
    have hle : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hFeat.pos_lip.le h12
    linarith [hρ₁.1]
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have h1mρ : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hCP_nn : 0 ≤ C_P c₁ ρ₁ Γ := by rw [C_P_def]; positivity
  have hC1_nn : 0 ≤ C_1 c₁ ρ₁ Γ D₀ := by rw [C_1_def]; positivity
  have hCE_nn : 0 ≤ C_E c₁ ρ₁ c₂ Γ := by
    rw [C_E_def]; have : 0 ≤ c₂ := zero_le_one.trans hc₂; positivity
  obtain ⟨_, _, _, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hH_sn : Matrix.spectralNorm (R + Bᵀ * P_K1 A B Q R (k1 K) * B) ≤
      1 + Γ ^ 2 * C_P c₁ ρ₁ Γ := by
    have hBPB : Matrix.spectralNorm (Bᵀ * P_K1 A B Q R (k1 K) * B) ≤ Γ ^ 2 * C_P c₁ ρ₁ Γ :=
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))).trans (by
          rw [Matrix.spectralNorm_transpose]
          exact (mul_le_mul (mul_le_mul (spectralNorm_B_le_gamma A B C Q R)
            (spectralNorm_P_K1_le_C_P hCost hc₁ hρ₁ (hLam_om hK) hK hδ1)
            (Matrix.spectralNorm_nonneg _) (by positivity))
            (spectralNorm_B_le_gamma A B C Q R) (Matrix.spectralNorm_nonneg _)
            (by positivity)).trans_eq (by ring))
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add hR_sn hBPB)
  have hSig : Matrix.spectralNorm (SigmaPsiPsi μ₀ A B C φ K') ≤
      2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) :=
    spectralNorm_SigmaPsiPsi_le hFeat hμ₀ hc₁ hρ₁ (hLam_om hK') hℓ hℓ1
  have hquad_bd : |((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
        SigmaPsiPsi μ₀ A B C φ K').trace| ≤
      ((1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2))) *
        ‖K' - K‖ ^ 2 := by
    rw [Matrix.mul_assoc ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B))]
    have hm1 := abs_trace_transpose_mul_mul_le (K' - K) (R + Bᵀ * P_K1 A B Q R (k1 K) * B)
      ((K' - K) * SigmaPsiPsi μ₀ A B C φ K')
    have hm2 := Matrix.frobenius_norm_mul_le_mul_spectralNorm (K' - K)
      (SigmaPsiPsi μ₀ A B C φ K')
    calc |((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) *
            ((K' - K) * SigmaPsiPsi μ₀ A B C φ K')).trace|
        ≤ ‖K' - K‖ * Matrix.spectralNorm (R + Bᵀ * P_K1 A B Q R (k1 K) * B) *
            ‖(K' - K) * SigmaPsiPsi μ₀ A B C φ K'‖ := hm1
      _ ≤ ‖K' - K‖ * (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) *
            (‖K' - K‖ * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hH_sn (norm_nonneg _))
            (hm2.trans (mul_le_mul_of_nonneg_left hSig (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = ((1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2))) *
            ‖K' - K‖ ^ 2 := by ring
  have hrem := costFun_sub_costFun_sub_inner_gradC_sub_quad_le hCost hFeat hμ₀ hctrl hc₁ hc₂ hρ₁ hℓ
    hLam_om hlinK hδ hK hK'
  have hK_dist : ‖K - linK A B C Q R‖ ≤ δ := mem_lambda_iff.mp hK
  have hrem' : |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
        ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
          SigmaPsiPsi μ₀ A B C φ K').trace| ≤
      (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * δ +
        Γ * L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀) * ‖K' - K‖ ^ 2 :=
    hrem.trans (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hK_dist (by positivity)) le_rfl) (sq_nonneg _))
  calc |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
          policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)|
      = |(costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
            policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
            ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
              SigmaPsiPsi μ₀ A B C φ K').trace) +
          ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
            SigmaPsiPsi μ₀ A B C φ K').trace| := by ring_nf
    _ ≤ |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
            policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) -
            ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
              SigmaPsiPsi μ₀ A B C φ K').trace| +
          |((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
            SigmaPsiPsi μ₀ A B C φ K').trace| := abs_add_le _ _
    _ ≤ (2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * δ +
          Γ * L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀) * ‖K' - K‖ ^ 2 +
        ((1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2))) *
          ‖K' - K‖ ^ 2 := add_le_add hrem' hquad_bd
    _ = ((1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) +
          2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * δ +
          Γ * L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀) * ‖K' - K‖ ^ 2 := by ring

private lemma costFun_quad_const_nonneg {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hFeat : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 ≤ δ) :
    0 ≤ (1 + Gamma A B C Q R ^ 2 * C_P c₁ ρ₁ (Gamma A B C Q R)) *
        (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) +
      2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * δ +
      Gamma A B C Q R * L_G c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
        C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ := by
  have hΓ : 1 ≤ Gamma A B C Q R := one_le_gamma A B C Q R
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hμ₀).2.1
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1mρ : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
  have := hFeat.pos_lip.le; have := hFeat.pos_gradLip.le
  have : 0 ≤ c₂ := zero_le_one.trans hc₂
  rw [C_P_def, C_1_def, C_E_def, L_G_def]; positivity

/-- Fréchet differentiability of `costFun` on `interior (Lambda (linK A B C Q R) δ)` with
gradient `gradC` (Lemma 6.4). -/
theorem hasFDerivAt_costFun {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (hK_int : K ∈ interior (Lambda (linK A B C Q R) δ)) :
    HasFDerivAt (costFun μ₀ A B C Q R φ) (policyInnerCLM (gradC μ₀ A B C Q R φ K)) K := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK_int)
  have hK : K ∈ Lambda (linK A B C Q R) δ := interior_subset hK_int
  let Γ := Gamma A B C Q R
  let M : ℝ := (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) +
    2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * δ +
    Γ * L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀
  have hM_nn : 0 ≤ M := costFun_quad_const_nonneg hFeat hμ₀ hc₁ hc₂ hρ₁
    ((norm_nonneg _).trans (mem_lambda_iff.mp hK))
  refine Metric.eventually_nhds_iff.mpr ⟨min r (ε / (M + 1)), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hKh_ball : K + h ∈ Metric.ball K r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  have hKh : K + h ∈ Lambda (linK A B C Q R) δ := hr_sub hKh_ball
  have hbd := abs_costFun_sub_inner_gradC_le hCost hFeat hμ₀ hctrl hc₁ hc₂ hρ₁ hℓ hLam_om hlinK hδ
    hK hKh
  rw [add_sub_cancel_left] at hbd
  rw [Real.norm_eq_abs]
  have hM_h : M * ‖h‖ ≤ ε := by
    have h1 : ‖h‖ ≤ ε / (M + 1) := hh.le.trans (min_le_right _ _)
    calc M * ‖h‖ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left h1 hM_nn
      _ ≤ (M + 1) * (ε / (M + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  calc |costFun μ₀ A B C Q R φ (K + h) - costFun μ₀ A B C Q R φ K -
          policyInnerCLM (gradC μ₀ A B C Q R φ K) h|
      ≤ M * ‖h‖ ^ 2 := hbd
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hM_h (norm_nonneg _)

/-- Continuity of `costFun` on the closed stabilizing Frobenius ball `Lambda (linK A B C Q R) δ`.
-/
theorem continuousOn_costFun_lambda {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hLam_om : Lambda (linK A B C Q R) δ ⊆ Omega A B C c₁ ρ₁ c₂)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R)) :
    ContinuousOn (costFun μ₀ A B C Q R φ) (Lambda (linK A B C Q R) δ) := by
  refine Metric.continuousOn_iff.mpr fun K hK ε hε ↦ ?_
  let Γ := Gamma A B C Q R
  let M : ℝ := (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) +
    2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * δ +
    Γ * L_G c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀
  let N : ℝ := ‖gradC μ₀ A B C Q R φ K‖
  have hM_nn : 0 ≤ M := costFun_quad_const_nonneg hFeat hμ₀ hc₁ hc₂ hρ₁
    ((norm_nonneg _).trans (mem_lambda_iff.mp hK))
  refine ⟨min 1 (ε / (M + N + 1)), by positivity, fun K' hK' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  rw [Real.dist_eq]
  have hbd := abs_costFun_sub_inner_gradC_le hCost hFeat hμ₀ hctrl hc₁ hc₂ hρ₁ hℓ hLam_om hlinK hδ
    hK hK'
  have hip : |policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)| ≤ N * ‖K' - K‖ := by
    rw [policyInnerCLM_apply]
    exact abs_trace_transpose_mul_le (gradC μ₀ A B C Q R φ K) (K' - K)
  have hsq : ‖K' - K‖ ^ 2 ≤ ‖K' - K‖ := by
    have h1 : ‖K' - K‖ ≤ 1 := hdist.le.trans (min_le_left _ _)
    nlinarith [norm_nonneg (K' - K)]
  calc |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K|
      = |(costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
            policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)) +
          policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)| := by ring_nf
    _ ≤ |costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
            policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)| +
          |policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K)| := abs_add_le _ _
    _ ≤ M * ‖K' - K‖ ^ 2 + N * ‖K' - K‖ := add_le_add hbd hip
    _ ≤ M * ‖K' - K‖ + N * ‖K' - K‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hsq hM_nn) le_rfl
    _ ≤ (M + N + 1) * ‖K' - K‖ := by nlinarith [norm_nonneg (K' - K)]
    _ < (M + N + 1) * (ε / (M + N + 1)) := by
        have hlt : ‖K' - K‖ < ε / (M + N + 1) := hdist.trans_le (min_le_right _ _)
        exact mul_lt_mul_of_pos_left hlt (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Papers.arxiv_2303_08431

end
end
