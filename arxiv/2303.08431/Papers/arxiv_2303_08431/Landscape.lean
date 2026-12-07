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

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2303_08431.LandscapeCounterexample
public import Papers.arxiv_2303_08431.ScaledGradient

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Basic

/-!
# Local Optimization Landscape: Strong Convexity, Smoothness, and Global Minimum

This module establishes the repaired local optimization landscape (Theorem 4.7,
`\label{thm: landscape}` of `arXiv:2303.08431v5`) under standard Lean axioms: the smoothness
constant `smoothConst`, the upper bound `mu_le_smoothConst`, convex-analysis criteria for strong
convexity and localized Baillon--Haddad gradient Lipschitz continuity, and `thm_landscape_repaired`.

## Main declarations

* `Papers.arxiv_2303_08431.smoothConst`, `smoothConst_def`, `smoothConst_pos`,
  `mu_le_smoothConst`: local smoothness constant and lower bound `σ_x * σ ≤ (1 / 72) * h`.
* `Papers.arxiv_2303_08431.strongConvexOn_of_tangent_lower`,
  `Papers.arxiv_2303_08431.grad_lipOn_lambda_of_convex_smooth`: strong convexity from quadratic
  tangent lower bounds and localized Baillon--Haddad gradient Lipschitz continuity.
* `Papers.arxiv_2303_08431.thm_landscape_repaired`: repaired Theorem 4.7 (`Lambda ⊆ Omega`,
  local strong convexity, quadratic upper/lower bounds and `h`-Lipschitz `gradC`, and existence
  and uniqueness of the global optimizer `Kstar ∈ Lambda linK (δ / 3)` with `gradC ... Kstar = 0`).

## Source correspondence

* `arxiv.tex`, Section 4.2 (`\label{thm: landscape}`, lines
  489--502 and 510--673), `arXiv:2303.08431v5`.

## Formalization Notes

* `\label{thm: landscape}` (`arxiv.tex:497, 598`) states `δ ≍ (1 - ρ₁)^4 σ_x σ / ((c₁ + c₂) c₁^6
  Γ^2 D₀)`, missing `Γ^3 D₀` in `μ / (12 C_1 C_E)`; see `LandscapeCounterexample.lean`.
  `thm_landscape_repaired` uses the sharp sufficient conditions on `δ`, `ℓ`, `ℓ'`, and `η₀`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Smoothness Constant `smoothConst` and Curvature Ratio Bound -/

/-- Local smoothness constant `h = 9 Γ⁴ (2 c₁)⁴ D₀² / (1 - (ρ₁ + 1) / 2)²`
(`\label{eq: h}`, `arxiv.tex:629`). -/
def smoothConst (c₁ ρ₁ Γ D₀ : ℝ) : ℝ :=
  9 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2

/-- Definitional expansion of `smoothConst`. -/
theorem smoothConst_def (c₁ ρ₁ Γ D₀ : ℝ) :
    smoothConst c₁ ρ₁ Γ D₀ =
      9 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2 := by
  rfl

/-- Strict positivity of `smoothConst` under positive parameters and `ρ₁ < 1`. -/
theorem smoothConst_pos {c₁ ρ₁ Γ D₀ : ℝ} (hc₁ : 0 < c₁) (hρ₁ : ρ₁ < 1) (hΓ : 0 < Γ)
    (hD₀ : 0 < D₀) :
    0 < smoothConst c₁ ρ₁ Γ D₀ := by
  have h1m : 0 < 1 - (ρ₁ + 1) / 2 := by linarith
  rw [smoothConst_def]
  positivity

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def quadFormCLM_land {ι : Type*} [Fintype ι] (z : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ star z ⬝ᵥ (X *ᵥ z)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r X ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }

private lemma continuous_vecMulVec_land {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

private lemma sigma_x_le_D0_sq {n d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x : ℝ}
    (hn : 1 ≤ n) (hFeat : FeatureAssump φ ℓ ℓ') (hInit : InitDistrAssump μ₀ φ D₀ σ_x) :
    σ_x ≤ D₀ ^ 2 := by
  obtain ⟨hprob, hD₀, _, hae, hpsd⟩ := initDistrAssump_iff.mp hInit
  have hc := continuous_psi hFeat.continuous
  have hsm : StronglyMeasurable (fun x ↦ Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp) :=
    (continuous_vecMulVec_land.comp (hc.prodMk hc)).stronglyMeasurable
  have hint : Integrable (fun x ↦ Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp) μ₀ := by
    have := hFeat.pos_lip.le
    refine Integrable.of_bound hsm.aestronglyMeasurable ((1 + ℓ ^ 2) * D₀ ^ 2) ?_
    filter_upwards [hae] with x hx
    rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
    have hφx : ‖φ x‖ ^ 2 ≤ ℓ ^ 2 * ‖x‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hFeat.norm_le x) 2
    have hxsq : ‖x‖ ^ 2 ≤ D₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith
  let i₀ : Fin n := ⟨0, hn⟩
  let e : EuclideanSpace ℝ (Fin n ⊕ Fin d) :=
    WithLp.toLp 2 (Pi.single (Sum.inl i₀) (1 : ℝ))
  have he_dot : star e.ofLp ⬝ᵥ e.ofLp = 1 := by
    simp [e, dotProduct, Pi.single_apply]
  have hpsd_e := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 e.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, he_dot, mul_one] at hpsd_e
  have hquad_eq : quadFormCLM_land e.ofLp (popPsiSecondMoment μ₀ φ) =
      ∫ x, (x i₀) ^ 2 ∂μ₀ := by
    rw [popPsiSecondMoment_def, ← (quadFormCLM_land e.ofLp).integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change star e.ofLp ⬝ᵥ (Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp *ᵥ e.ofLp) =
      (x i₀) ^ 2
    simp only [e, star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul, psi_inl, sq]
  have hcoord_le : ∀ x : EuclideanSpace ℝ (Fin n), (x i₀) ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 := Finset.single_le_sum (f := fun i : Fin n ↦ ‖x i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i₀) ^ 2) μ₀ := by
    have hsm' : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i₀) ^ 2) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀).pow 2).stronglyMeasurable)
    refine Integrable.of_bound hsm'.aestronglyMeasurable (D₀ ^ 2) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hcoord_le x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hint_le : ∫ x, (x i₀) ^ 2 ∂μ₀ ≤ D₀ ^ 2 := by
    calc ∫ x, (x i₀) ^ 2 ∂μ₀
        ≤ ∫ _ : EuclideanSpace ℝ (Fin n), D₀ ^ 2 ∂μ₀ := by
          refine integral_mono_ae hint_sq (integrable_const _) ?_
          filter_upwards [hae] with x hx
          exact (hcoord_le x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      _ = D₀ ^ 2 := by simp
  have hq : σ_x ≤ quadFormCLM_land e.ofLp (popPsiSecondMoment μ₀ φ) := by
    simpa [quadFormCLM_land] using hpsd_e
  linarith [hquad_eq, hint_le]

end

private lemma sigma_le_one_add_gamma_sq {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin p) ℝ} (C : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ}
    (hp : 1 ≤ p) (hCost : CostAssump B Q R σ) :
    σ ≤ 1 + Gamma A B C Q R ^ 2 := by
  obtain ⟨_, _, _, hQ_sn, hR_sn, hRQB⟩ := costAssump_iff.mp hCost
  let j₀ : Fin p := ⟨0, hp⟩
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    simp [v]
  have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    simp [v, dotProduct, Pi.single_apply]
  have hpsd_v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRQB).2 v.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, hv_dot, mul_one, Matrix.add_mulVec, dotProduct_add] at hpsd_v
  have hR_bd : star v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) ≤ 1 := by
    rw [← inner_toEuclideanLin_eq_dotProduct]
    exact (le_abs_self _).trans <|
      (abs_inner_toEuclideanLin_le R v v).trans (by simp [hv_norm, hR_sn])
  have hB_le : Matrix.spectralNorm B ≤ Gamma A B C Q R := spectralNorm_B_le_gamma A B C Q R
  have hBQB_bd : star v.ofLp ⬝ᵥ ((Bᵀ * Q * B) *ᵥ v.ofLp) ≤ Gamma A B C Q R ^ 2 := by
    rw [← inner_toEuclideanLin_eq_dotProduct, ← inner_toEuclideanLin_conj]
    have hBv : ‖B.toEuclideanLin v‖ ≤ Gamma A B C Q R :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm B v).trans (by simp [hv_norm, hB_le])
    have hΓ : 0 ≤ Gamma A B C Q R := zero_le_one.trans (one_le_gamma A B C Q R)
    calc ⟪B.toEuclideanLin v, Q.toEuclideanLin (B.toEuclideanLin v)⟫_ℝ
        ≤ |⟪B.toEuclideanLin v, Q.toEuclideanLin (B.toEuclideanLin v)⟫_ℝ| := le_abs_self _
      _ ≤ Matrix.spectralNorm Q * ‖B.toEuclideanLin v‖ * ‖B.toEuclideanLin v‖ :=
          abs_inner_toEuclideanLin_le Q _ _
      _ ≤ 1 * Gamma A B C Q R * Gamma A B C Q R :=
          mul_le_mul (mul_le_mul hQ_sn hBv (norm_nonneg _) zero_le_one) hBv (norm_nonneg _)
            (by positivity)
      _ = Gamma A B C Q R ^ 2 := by ring
  linarith

/-- Curvature-to-smoothness ratio bound `σ_x * σ ≤ (1 / 72) * smoothConst c₁ ρ₁ Γ D₀`. -/
theorem mu_le_smoothConst {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin p) ℝ} (C : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {ℓ ℓ' D₀ σ_x σ c₁ ρ₁ : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) :
    σ_x * σ ≤ (1 / 72 : ℝ) * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ := by
  let Γ := Gamma A B C Q R
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hσx_pos : 0 < σ_x := (initDistrAssump_iff.mp hInit).2.2.1
  have hσ_pos : 0 < σ := (costAssump_iff.mp hCost).1
  have hσx_le : σ_x ≤ D₀ ^ 2 := sigma_x_le_D0_sq hn hFeat hInit
  have hΓ2 : 1 ≤ Γ ^ 2 := by nlinarith
  have hσ_le : σ ≤ 2 * Γ ^ 2 := by
    have h1 := sigma_le_one_add_gamma_sq A C hp hCost
    linarith
  have hμ_bd : σ_x * σ ≤ 2 * Γ ^ 2 * D₀ ^ 2 := by
    calc σ_x * σ ≤ D₀ ^ 2 * (2 * Γ ^ 2) := mul_le_mul hσx_le hσ_le hσ_pos.le (by positivity)
      _ = 2 * Γ ^ 2 * D₀ ^ 2 := by ring
  have h1mρ_pos : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
  have h1mρ_lt : 1 - (ρ₁ + 1) / 2 < 1 / 2 := by linarith [hρ₁.1]
  have hsq_lt : (1 - (ρ₁ + 1) / 2) ^ 2 < 1 / 4 := by nlinarith
  have hc1_4 : 16 ≤ (2 * c₁) ^ 4 := by
    have h2 : (2 : ℝ) ≤ 2 * c₁ := by linarith
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (2 * c₁) ^ 4 := by gcongr
  have hΓ_4 : Γ ^ 2 ≤ Γ ^ 4 := by nlinarith [sq_nonneg Γ, hΓ2]
  have hnum : 64 * Γ ^ 2 * D₀ ^ 2 * (1 - (ρ₁ + 1) / 2) ^ 2 ≤
      Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 := by
    have h1 : 64 * Γ ^ 2 * D₀ ^ 2 * (1 - (ρ₁ + 1) / 2) ^ 2 ≤
        64 * Γ ^ 2 * D₀ ^ 2 * (1 / 4) := by gcongr
    have h2 : 16 * Γ ^ 2 * D₀ ^ 2 ≤ Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 := by
      have h16 : 16 * Γ ^ 2 ≤ Γ ^ 4 * (2 * c₁) ^ 4 := by
        calc 16 * Γ ^ 2 ≤ (2 * c₁) ^ 4 * Γ ^ 2 := by gcongr
          _ ≤ (2 * c₁) ^ 4 * Γ ^ 4 := by gcongr
          _ = Γ ^ 4 * (2 * c₁) ^ 4 := by ring
      calc 16 * Γ ^ 2 * D₀ ^ 2 ≤ (Γ ^ 4 * (2 * c₁) ^ 4) * D₀ ^ 2 := by gcongr
        _ = Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 := by ring
    linarith
  have hdiv : 64 * Γ ^ 2 * D₀ ^ 2 ≤
      Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos h1mρ_pos)).mpr hnum
  rw [smoothConst_def]
  have hmul : 8 * Γ ^ 2 * D₀ ^ 2 ≤
      (1 / 72 : ℝ) * (9 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2) := by
    calc 8 * Γ ^ 2 * D₀ ^ 2
        = (1 / 8 : ℝ) * (64 * Γ ^ 2 * D₀ ^ 2) := by ring
      _ ≤ (1 / 8 : ℝ) * (Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2) := by gcongr
      _ = (1 / 72 : ℝ) * (9 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ^ 2) := by ring
  have h28 : 2 * Γ ^ 2 * D₀ ^ 2 ≤ 8 * Γ ^ 2 * D₀ ^ 2 := by
    have hnn : 0 ≤ Γ ^ 2 * D₀ ^ 2 := by positivity
    linarith
  exact hμ_bd.trans (h28.trans hmul)

/-! ### 2. Convex-Analysis Building Blocks -/

/-- Strong convexity on a convex set `s` from a uniform quadratic lower bound relative to a first-
order tangent functional `policyInnerCLM (g u)`. -/
theorem strongConvexOn_of_tangent_lower {p n d : ℕ}
    {s : Set (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)} (hs : Convex ℝ s)
    {f : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → ℝ}
    {g : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {m : ℝ}
    (hf : ∀ u ∈ s, ∀ v ∈ s,
      (m / 2) * ‖v - u‖ ^ 2 ≤ f v - f u - policyInnerCLM (g u) (v - u)) :
    StrongConvexOn s m f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hz : z ∈ s := hs hx hy ha hb hab
  have hzx := hf z hz x hx
  have hzy := hf z hz y hy
  have hxz_eq : x - z = b • (x - y) := by
    have h1a : 1 - a = b := by linarith
    calc x - z = (1 - a) • x - b • y := by dsimp [z]; rw [sub_smul, one_smul]; abel
      _ = b • x - b • y := by rw [h1a]
      _ = b • (x - y) := (smul_sub b x y).symm
  have hyz_eq : y - z = -(a • (x - y)) := by
    have h1b : 1 - b = a := by linarith
    calc y - z = (1 - b) • y - a • x := by dsimp [z]; rw [sub_smul, one_smul]; abel
      _ = a • y - a • x := by rw [h1b]
      _ = -(a • (x - y)) := by rw [smul_sub, neg_sub]
  have hxz_norm : ‖x - z‖ = b * ‖x - y‖ := by
    rw [hxz_eq, norm_smul, Real.norm_of_nonneg hb]
  have hyz_norm : ‖y - z‖ = a * ‖x - y‖ := by
    rw [hyz_eq, norm_neg, norm_smul, Real.norm_of_nonneg ha]
  have hcomb_lin : a • (x - z) + b • (y - z) = 0 := by
    rw [hxz_eq, hyz_eq, smul_neg, smul_smul, smul_smul, mul_comm b a, add_neg_cancel]
  have hinner_zero :
      a * policyInnerCLM (g z) (x - z) + b * policyInnerCLM (g z) (y - z) = 0 := by
    have h1 : a * policyInnerCLM (g z) (x - z) + b * policyInnerCLM (g z) (y - z) =
        policyInnerCLM (g z) (a • (x - z) + b • (y - z)) := by
      simp only [map_add, map_smul, smul_eq_mul]
    rw [h1, hcomb_lin, map_zero]
  have hax := mul_le_mul_of_nonneg_left hzx ha
  have hby := mul_le_mul_of_nonneg_left hzy hb
  have hsum : a * ((m / 2) * ‖x - z‖ ^ 2) + b * ((m / 2) * ‖y - z‖ ^ 2) ≤
      (a * f x + b * f y - f z) -
        (a * policyInnerCLM (g z) (x - z) + b * policyInnerCLM (g z) (y - z)) := by
    have hadd := add_le_add hax hby
    have heq : a * (f x - f z - policyInnerCLM (g z) (x - z)) +
        b * (f y - f z - policyInnerCLM (g z) (y - z)) =
        (a * f x + b * f y - (a + b) * f z) -
          (a * policyInnerCLM (g z) (x - z) + b * policyInnerCLM (g z) (y - z)) := by ring
    rw [heq, hab, one_mul] at hadd
    exact hadd
  rw [hinner_zero, sub_zero, hxz_norm, hyz_norm] at hsum
  have hlhs : a * ((m / 2) * (b * ‖x - y‖) ^ 2) + b * ((m / 2) * (a * ‖x - y‖) ^ 2) =
      a * b * (m / 2 * ‖x - y‖ ^ 2) := by
    calc a * ((m / 2) * (b * ‖x - y‖) ^ 2) + b * ((m / 2) * (a * ‖x - y‖) ^ 2)
        = a * b * (a + b) * (m / 2 * ‖x - y‖ ^ 2) := by ring
      _ = a * b * (m / 2 * ‖x - y‖ ^ 2) := by rw [hab, mul_one]
  rw [hlhs] at hsum
  change f z ≤ a * f x + b * f y - a * b * (m / 2 * ‖x - y‖ ^ 2)
  linarith

/-- Localized Baillon--Haddad gradient Lipschitz continuity on `Lambda Klin δ` from convex lower
and `h`-quadratic upper bounds on `Lambda Klin (3 * δ)`. -/
theorem grad_lipOn_lambda_of_convex_smooth {p n d : ℕ}
    {Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {δ h : ℝ}
    {f : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → ℝ}
    {g : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hδ : 0 < δ) (hh : 0 < h)
    (hquad : ∀ u ∈ Lambda Klin (3 * δ), ∀ v ∈ Lambda Klin (3 * δ),
      0 ≤ f v - f u - policyInnerCLM (g u) (v - u) ∧
        f v - f u - policyInnerCLM (g u) (v - u) ≤ (h / 2) * ‖v - u‖ ^ 2) :
    ∀ x ∈ Lambda Klin δ, ∀ y ∈ Lambda Klin δ, ‖g x - g y‖ ≤ h * ‖x - y‖ := by
  intro x hx y hy
  let Δg := g x - g y
  by_cases hzero : Δg = 0
  · rw [show g x - g y = Δg from rfl, hzero, norm_zero]
    exact mul_nonneg hh.le (norm_nonneg _)
  have hΔ_pos : 0 < ‖Δg‖ := norm_pos_iff.mpr hzero
  have hx3 : x ∈ Lambda Klin (3 * δ) := by
    rw [mem_lambda_iff] at hx ⊢; linarith
  have hy3 : y ∈ Lambda Klin (3 * δ) := by
    rw [mem_lambda_iff] at hy ⊢; linarith
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * δ / ‖Δg‖ →
      2 * t * (1 - h * t / 2) * ‖Δg‖ ≤ ‖x - y‖ := fun t ht0 ht_le ↦ by
    let z := y + t • Δg
    let w := x - t • Δg
    have htnorm : ‖t • Δg‖ ≤ 2 * δ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_right ht_le hΔ_pos.le).trans_eq (div_mul_cancel₀ _ hΔ_pos.ne')
    have hz3 : z ∈ Lambda Klin (3 * δ) := by
      rw [mem_lambda_iff] at hy ⊢
      rw [show z - Klin = (y - Klin) + t • Δg by dsimp [z]; abel]
      exact (norm_add_le _ _).trans ((add_le_add hy htnorm).trans_eq (by ring))
    have hw3 : w ∈ Lambda Klin (3 * δ) := by
      rw [mem_lambda_iff] at hx ⊢
      rw [show w - Klin = (x - Klin) - t • Δg by dsimp [w]; abel]
      exact (norm_sub_le _ _).trans ((add_le_add hx htnorm).trans_eq (by ring))
    have h1 := (hquad x hx3 z hz3).1
    have h2 := (hquad y hy3 z hz3).2
    have h3 := (hquad y hy3 w hw3).1
    have h4 := (hquad x hx3 w hw3).2
    have hzw : z - w = (2 * t) • Δg - (x - y) := by
      dsimp [z, w]
      rw [two_mul, add_smul]
      abel
    have hzy_norm : ‖z - y‖ = t * ‖Δg‖ := by
      rw [show z - y = t • Δg by dsimp [z]; abel, norm_smul, Real.norm_of_nonneg ht0]
    have hwx_norm : ‖w - x‖ = t * ‖Δg‖ := by
      rw [show w - x = -(t • Δg) by dsimp [w]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0]
    have hsum := add_le_add (sub_le_sub h2 h1) (sub_le_sub h4 h3)
    have hlhs : (f z - f y - policyInnerCLM (g y) (z - y)) -
          (f z - f x - policyInnerCLM (g x) (z - x)) +
          ((f w - f x - policyInnerCLM (g x) (w - x)) -
            (f w - f y - policyInnerCLM (g y) (w - y))) =
        policyInnerCLM (g x) (z - w) - policyInnerCLM (g y) (z - w) := by
      simp only [map_sub]
      ring
    have hinner_diff : policyInnerCLM (g x) (z - w) - policyInnerCLM (g y) (z - w) =
        2 * t * ‖Δg‖ ^ 2 - policyInnerCLM Δg (x - y) := by
      have hlin : policyInnerCLM (g x) (z - w) - policyInnerCLM (g y) (z - w) =
          policyInnerCLM Δg (z - w) := by
        dsimp [Δg]
        simp only [policyInnerCLM_apply, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
      rw [hlin, hzw, map_sub, map_smul, smul_eq_mul]
      have hself : policyInnerCLM Δg Δg = ‖Δg‖ ^ 2 := by
        rw [policyInnerCLM_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
      rw [hself]
    have hrhs : (h / 2) * ‖z - y‖ ^ 2 - 0 + ((h / 2) * ‖w - x‖ ^ 2 - 0) =
        h * t ^ 2 * ‖Δg‖ ^ 2 := by
      rw [hzy_norm, hwx_norm]; ring
    rw [hlhs, hinner_diff, hrhs] at hsum
    have hcs : policyInnerCLM Δg (x - y) ≤ ‖Δg‖ * ‖x - y‖ := by
      rw [policyInnerCLM_apply]
      exact (le_abs_self _).trans (abs_trace_transpose_mul_le Δg (x - y))
    have hquad_ineq : 2 * t * (1 - h * t / 2) * ‖Δg‖ ^ 2 ≤ ‖Δg‖ * ‖x - y‖ := by
      linarith
    have hmul_eq : 2 * t * (1 - h * t / 2) * ‖Δg‖ ^ 2 =
        (2 * t * (1 - h * t / 2) * ‖Δg‖) * ‖Δg‖ := by ring
    rw [hmul_eq, mul_comm ‖Δg‖ ‖x - y‖] at hquad_ineq
    exact le_of_mul_le_mul_right hquad_ineq hΔ_pos
  have hxy_le : ‖x - y‖ ≤ 2 * δ := by
    rw [mem_lambda_iff] at hx hy
    calc ‖x - y‖ = ‖(x - Klin) - (y - Klin)‖ := by abel_nf
      _ ≤ ‖x - Klin‖ + ‖y - Klin‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  have hΔ_le : 1 / h ≤ 2 * δ / ‖Δg‖ := by
    by_contra hlt
    push Not at hlt
    let t := 2 * δ / ‖Δg‖
    have ht_pos : 0 < t := div_pos (by positivity) hΔ_pos
    have hhalf : 1 / 2 < 1 - h * t / 2 := by
      have hht : h * t < 1 := (lt_div_iff₀' hh).mp hlt
      linarith
    have h1 := hstep t ht_pos.le le_rfl
    have h2 : 2 * δ < 2 * t * (1 - h * t / 2) * ‖Δg‖ := by
      have hmul_pos : 0 < 2 * t * ‖Δg‖ := by positivity
      calc 2 * δ = (2 * t * ‖Δg‖) * (1 / 2) := by
            dsimp [t]; field_simp [hΔ_pos.ne']
        _ < (2 * t * ‖Δg‖) * (1 - h * t / 2) := mul_lt_mul_of_pos_left hhalf hmul_pos
        _ = 2 * t * (1 - h * t / 2) * ‖Δg‖ := by ring
    linarith
  have h1 := hstep (1 / h) (by positivity) hΔ_le
  have hsimp : 2 * (1 / h) * (1 - h * (1 / h) / 2) * ‖Δg‖ = (1 / h) * ‖Δg‖ := by
    field_simp [hh.ne']; ring
  rw [hsimp] at h1
  calc ‖Δg‖ = h * ((1 / h) * ‖Δg‖) := by field_simp [hh.ne']
    _ ≤ h * ‖x - y‖ := mul_le_mul_of_nonneg_left h1 hh.le

/-! ### 3. Repaired Landscape Theorem (Theorem 4.7) -/

private lemma quad_upper_le_smoothConst_half {c₁ ρ₁ Γ D₀ μ err : ℝ} (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hΓ : 1 ≤ Γ) (hD₀ : 0 < D₀)
    (hμ_sm : μ ≤ (1 / 72 : ℝ) * smoothConst c₁ ρ₁ Γ D₀) (herr : err ≤ μ / 2) :
    (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2)) + err ≤
      smoothConst c₁ ρ₁ Γ D₀ / 2 := by
  let omρ := 1 - (ρ₁ + 1) / 2
  have homρ_pos : 0 < omρ := by dsimp [omρ]; linarith [hρ₁.2]
  have homρ_lt : omρ < 1 / 2 := by dsimp [omρ]; linarith [hρ₁.1]
  have h1m_eq : 1 - ρ₁ = 2 * omρ := by dsimp [omρ]; ring
  have hCP_le : C_P c₁ ρ₁ Γ ≤ (2 * c₁) ^ 2 * Γ ^ 2 / omρ := by
    rw [C_P_def, h1m_eq]
    have hG2 : (1 + Γ) ^ 2 ≤ 4 * Γ ^ 2 := by nlinarith
    have hnum : 2 * c₁ ^ 2 * (1 + Γ) ^ 2 ≤ 2 * ((2 * c₁) ^ 2 * Γ ^ 2) := by
      calc 2 * c₁ ^ 2 * (1 + Γ) ^ 2 ≤ 2 * c₁ ^ 2 * (4 * Γ ^ 2) := by gcongr
        _ = 2 * ((2 * c₁) ^ 2 * Γ ^ 2) := by ring
    calc 2 * c₁ ^ 2 * (1 + Γ) ^ 2 / (2 * omρ)
        ≤ 2 * ((2 * c₁) ^ 2 * Γ ^ 2) / (2 * omρ) := by gcongr
      _ = (2 * c₁) ^ 2 * Γ ^ 2 / omρ := by ring
  have hΓ2 : 1 ≤ Γ ^ 2 := by nlinarith
  have hΓ4 : 1 ≤ Γ ^ 4 := one_le_pow₀ hΓ
  have hone_le : 1 ≤ Γ ^ 4 * (2 * c₁) ^ 2 / omρ := by
    rw [le_div_iff₀ homρ_pos]
    have hc4 : 4 ≤ (2 * c₁) ^ 2 := by nlinarith
    nlinarith
  have hH_le : 1 + Γ ^ 2 * C_P c₁ ρ₁ Γ ≤ 2 * Γ ^ 4 * (2 * c₁) ^ 2 / omρ := by
    have h2 : Γ ^ 2 * C_P c₁ ρ₁ Γ ≤ Γ ^ 4 * (2 * c₁) ^ 2 / omρ := by
      have hΓ24 : Γ ^ 2 ≤ Γ ^ 4 := by nlinarith [sq_nonneg Γ, hΓ2]
      calc Γ ^ 2 * C_P c₁ ρ₁ Γ
          ≤ Γ ^ 2 * ((2 * c₁) ^ 2 * Γ ^ 2 / omρ) := by gcongr
        _ = Γ ^ 4 * (2 * c₁) ^ 2 / omρ := by ring
    calc 1 + Γ ^ 2 * C_P c₁ ρ₁ Γ
        ≤ Γ ^ 4 * (2 * c₁) ^ 2 / omρ + Γ ^ 4 * (2 * c₁) ^ 2 / omρ := add_le_add hone_le h2
      _ = 2 * Γ ^ 4 * (2 * c₁) ^ 2 / omρ := by ring
  have hquad_le :
      (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / omρ) ≤
        4 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / omρ ^ 2 := by
    calc (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / omρ)
        ≤ (2 * Γ ^ 4 * (2 * c₁) ^ 2 / omρ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / omρ) := by
          gcongr
      _ = 4 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / omρ ^ 2 := by ring
  have h49 : 4 * Γ ^ 4 * (2 * c₁) ^ 4 * D₀ ^ 2 / omρ ^ 2 =
      (4 / 9 : ℝ) * smoothConst c₁ ρ₁ Γ D₀ := by
    rw [smoothConst_def]; dsimp [omρ]; ring
  have hs_nn : 0 ≤ smoothConst c₁ ρ₁ Γ D₀ :=
    (smoothConst_pos (zero_lt_one.trans_le hc₁) hρ₁.2 (zero_lt_one.trans_le hΓ) hD₀).le
  change (1 + Γ ^ 2 * C_P c₁ ρ₁ Γ) * (2 * (2 * c₁) ^ 2 * D₀ ^ 2 / omρ) + err ≤ _
  linarith [hquad_le, h49, hs_nn]

private lemma sqrt_two_mul_rho_div_one_sub_sq_le {ρ : ℝ} (hρ_half : 1 / 2 < ρ) (hρ_lt1 : ρ < 1) :
    Real.sqrt 2 * ρ / (1 - ρ ^ 2) ≤ 1 / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have h1pρ : 0 < 1 + ρ := by linarith
  have hsq : Real.sqrt 2 * ρ ≤ 1 + ρ := by
    refine (sq_le_sq₀ (by positivity) h1pρ.le).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hfact : 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) := by ring
  rw [hfact, div_le_div_iff₀ (mul_pos h1pρ h1mρ) h1mρ]
  exact (mul_le_mul_of_nonneg_right hsq h1mρ.le).trans_eq (by ring)

private lemma stronglyMeasurable_tsum_land {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ t, StronglyMeasurable (f t)) (hsum : ∀ x, Summable (fun t ↦ f t x)) :
    StronglyMeasurable (fun x ↦ ∑' t : ℕ, f t x) :=
  stronglyMeasurable_of_tendsto (f := fun N x ↦ ∑ t ∈ Finset.range N, f t x) atTop
    (fun N ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
      | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N))
    (tendsto_pi_nhds.mpr fun x ↦ (hsum x).hasSum.tendsto_sum_nat)

private lemma integrable_gdiff_linK {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    (∀ x₀, Summable (fun t : ℕ ↦
      G_K A B C Q R φ (linK A B C Q R)
          ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
        G_K A B C Q R φ (linK A B C Q R)
          ((Hmat A C - B * linK A B C Q R).toEuclideanLin
            (psi φ (traj A B C φ K x₀ t))))) ∧
    Integrable (fun x₀ ↦ ∑' t : ℕ,
      (G_K A B C Q R φ (linK A B C Q R)
          ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
        G_K A B C Q R φ (linK A B C Q R)
          ((Hmat A C - B * linK A B C Q R).toEuclideanLin
            (psi φ (traj A B C φ K x₀ t))))) μ₀ := by
  obtain ⟨_, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm : Q.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ_pd.isHermitian.eq
  have hR_symm : R.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_pd.isHermitian.eq
  let lin := linK A B C Q R
  let C_G := (Matrix.spectralNorm (F22_K A B C Q R lin) * ℓ ^ 2 +
    2 * Matrix.spectralNorm (F12_K A B C Q R lin) * ℓ) * (2 * c₁) ^ 2 /
    (1 - ((ρ₁ + 1) / 2) ^ 2)
  have h1m_sq2 : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have hCG_nn : 0 ≤ C_G := by
    have := hFeat.pos_lip.le
    have := Matrix.spectralNorm_nonneg (F22_K A B C Q R lin)
    have := Matrix.spectralNorm_nonneg (F12_K A B C Q R lin)
    positivity
  have hG_bd : ∀ y : EuclideanSpace ℝ (Fin n), |G_K A B C Q R φ lin y| ≤ C_G * ‖y‖ ^ 2 :=
    fun y ↦ by
      rw [G_K_def, ← Real.norm_eq_abs]
      have := hFeat.pos_lip.le
      have := Matrix.spectralNorm_nonneg (F22_K A B C Q R lin)
      have := Matrix.spectralNorm_nonneg (F12_K A B C Q R lin)
      exact (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hlinK hℓ (fun t ↦ by
        simpa only [Real.norm_eq_abs] using abs_gStage_le A B C Q R hFeat lin _)
        (by positivity)).2
  let C_H := C_G * (Matrix.spectralNorm (Hmat A C - B * K) ^ 2 +
    Matrix.spectralNorm (Hmat A C - B * lin) ^ 2) * (1 + ℓ ^ 2)
  have hCH_nn : 0 ≤ C_H := by
    have := Matrix.spectralNorm_nonneg (Hmat A C - B * K)
    have := Matrix.spectralNorm_nonneg (Hmat A C - B * lin)
    positivity
  let gdiff : EuclideanSpace ℝ (Fin n) → ℕ → ℝ := fun x₀ t ↦
    G_K A B C Q R φ lin ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
      G_K A B C Q R φ lin ((Hmat A C - B * lin).toEuclideanLin (psi φ (traj A B C φ K x₀ t)))
  have hg_bd : ∀ x₀ t, |gdiff x₀ t| ≤ C_H * ‖traj A B C φ K x₀ t‖ ^ 2 := fun x₀ t ↦ by
    have hb : ∀ M : Matrix (Fin n) (Fin n ⊕ Fin d) ℝ,
        |G_K A B C Q R φ lin (M.toEuclideanLin (psi φ (traj A B C φ K x₀ t)))| ≤
          C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K x₀ t‖ ^ 2 :=
      fun M ↦ by
        have hψ_sq : ‖psi φ (traj A B C φ K x₀ t)‖ ^ 2 ≤
            (1 + ℓ ^ 2) * ‖traj A B C φ K x₀ t‖ ^ 2 := by
          rw [norm_psi_sq]
          have := pow_le_pow_left₀ (norm_nonneg _) (hFeat.norm_le (traj A B C φ K x₀ t)) 2
          nlinarith
        calc |G_K A B C Q R φ lin (M.toEuclideanLin (psi φ (traj A B C φ K x₀ t)))|
            ≤ C_G * (Matrix.spectralNorm M * ‖psi φ (traj A B C φ K x₀ t)‖) ^ 2 :=
              (hG_bd _).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                (Matrix.norm_toEuclideanLin_le_spectralNorm M _) 2) hCG_nn
          _ ≤ C_G * (Matrix.spectralNorm M ^ 2 *
                ((1 + ℓ ^ 2) * ‖traj A B C φ K x₀ t‖ ^ 2)) := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hψ_sq (sq_nonneg _)) hCG_nn
          _ = C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K x₀ t‖ ^ 2 := by
              ring
    exact (abs_sub _ _).trans
      (by dsimp [C_H]; linarith [hb (Hmat A C - B * K), hb (Hmat A C - B * lin)])
  have hsum : ∀ x₀, Summable (gdiff x₀) := fun x₀ ↦
    (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK hℓ (fun t ↦ by
      simpa only [Real.norm_eq_abs] using hg_bd x₀ t) hCH_nn).1
  refine ⟨hsum, ?_⟩
  have hGK_sm : StronglyMeasurable (G_K A B C Q R φ lin) :=
    (differentiable_G_K hQ_symm hR_symm hFeat hc₁ hρ₁ hlinK hℓ).continuous.stronglyMeasurable
  have hsm := stronglyMeasurable_tsum_land (fun t ↦ by
    have hψc := (continuous_psi hFeat.continuous).comp
      (differentiable_traj_init A B C hFeat K t).continuous
    exact (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
      (Hmat A C - B * K).toEuclideanLin).continuous.comp hψc).measurable)).sub
      (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
        (Hmat A C - B * lin).toEuclideanLin).continuous.comp hψc).measurable))) hsum
  obtain ⟨_, hD₀, _, hae, _⟩ := initDistrAssump_iff.mp hInit
  refine Integrable.of_bound hsm.aestronglyMeasurable
    ((C_H * (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * D₀ ^ 2) ?_
  filter_upwards [hae] with x₀ hx₀
  exact (norm_tsum_le_of_traj_sq hFeat hc₁ hρ₁ hK hℓ (fun t ↦ by
    simpa only [Real.norm_eq_abs] using hg_bd x₀ t) hCH_nn).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x₀) hx₀ 2) (by positivity))

private lemma exterior_gdiff_term_lower {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ c₁ ρ₁ c₂ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀) (t : ℕ) :
    -((nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
          Gamma A B C Q R * (2 * c₁) ^ 2 * D₀ ^ 2 * ‖K - linK A B C Q R‖) *
        (Real.sqrt 2 * ((ρ₁ + 1) / 2) ^ (2 * t + 1)) +
      (nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
          Gamma A B C Q R ^ 2 * (2 * c₁) ^ 2 * D₀ ^ 2 * ‖K - linK A B C Q R‖ ^ 2) *
        (((ρ₁ + 1) / 2) ^ 2) ^ t) ≤
      G_K A B C Q R φ (linK A B C Q R)
          ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
        G_K A B C Q R φ (linK A B C Q R)
          ((Hmat A C - B * linK A B C Q R).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) := by
  let lin := linK A B C Q R
  let Γ := Gamma A B C Q R
  let η₀ := nlScale B C lin
  let L_sc := L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  let c := 2 * c₁
  let ρ := (ρ₁ + 1) / 2
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hη₀ : 0 ≤ η₀ := nlScale_nonneg B C lin
  have hL_nn : 0 ≤ L_sc := L_G_scaled_nonneg (zero_le_one.trans hc₁) (zero_le_one.trans hc₂)
    hρ₁.2 (zero_le_one.trans hΓ) hD₀.le hFeat.pos_lip.le hFeat.pos_gradLip.le
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have hlin_lam0 : lin ∈ Lambda lin 0 := by rw [mem_lambda_iff, sub_self, norm_zero]
  have hsq : Real.sqrt (1 + ℓ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hFeat.pos_lip.le])
  have hlinA : Matrix.spectralNorm (A - B * k1 lin) ≤ c₁ := by
    have h1 := spectralNorm_pow_le_of_mem_omega hc₁ hlinK 1
    rw [pow_one, pow_one] at h1
    exact h1.trans (mul_le_of_le_one_right (zero_le_one.trans hc₁) hρ₁.2.le)
  have hlinC : Matrix.spectralNorm (C - B * k2 lin) ≤ c₂ := (mem_omega_iff.mp hlinK).2
  let xt := traj A B C φ K x₀ t
  let ut := (Hmat A C - B * K).toEuclideanLin (psi φ xt)
  let vt := (Hmat A C - B * lin).toEuclideanLin (psi φ xt)
  have hut_eq : ut = traj A B C φ K x₀ (t + 1) := (traj_succ_Hmat A B C φ K x₀ t).symm
  have hxt_bd : ‖xt‖ ≤ c * ρ ^ t * D₀ :=
    (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x₀ t).trans (mul_le_mul_of_nonneg_left hx₀ (by positivity))
  have hut_bd : ‖ut‖ ≤ c * ρ ^ (t + 1) * D₀ := by
    rw [hut_eq]
    exact (traj_norm_le hFeat hc₁ hρ₁ hK hℓ x₀ (t + 1)).trans
      (mul_le_mul_of_nonneg_left hx₀ (by positivity))
  have hut_rad : ‖ut‖ ≤ (c₁ + c₂) * c * D₀ := by
    have h1 : c * ρ ^ (t + 1) * D₀ ≤ c * 1 * D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by positivity)) hD₀.le
    have h1c : 1 ≤ c₁ + c₂ := by linarith
    calc ‖ut‖ ≤ c * 1 * D₀ := hut_bd.trans h1
      _ = 1 * (c * D₀) := by ring
      _ ≤ (c₁ + c₂) * (c * D₀) := mul_le_mul_of_nonneg_right h1c (by positivity)
      _ = (c₁ + c₂) * c * D₀ := by ring
  have hvt_rad : ‖vt‖ ≤ (c₁ + c₂) * c * D₀ := by
    have hsplit : vt = (A - B * k1 lin).toEuclideanLin xt +
        (C - B * k2 lin).toEuclideanLin (φ xt) :=
      Hmat_sub_mul_toEuclideanLin_psi A B C φ lin xt
    have h1 : ‖(A - B * k1 lin).toEuclideanLin xt‖ ≤ c₁ * ‖xt‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
        (mul_le_mul_of_nonneg_right hlinA (norm_nonneg _))
    have h2 : ‖(C - B * k2 lin).toEuclideanLin (φ xt)‖ ≤ c₂ * ‖xt‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
        mul_le_mul hlinC ((hFeat.norm_le xt).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ1))
          (norm_nonneg _) ((Matrix.spectralNorm_nonneg _).trans hlinC)
    have hxt_rad : ‖xt‖ ≤ c * D₀ := by
      have hle1 : c * ρ ^ t * D₀ ≤ c * 1 * D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_one₀ hρ_pos.le hρ_lt1.le) (by positivity)) hD₀.le
      linarith [hxt_bd, hle1]
    rw [hsplit]
    exact (norm_add_le _ _).trans (by nlinarith)
  have htay := abs_G_K_sub_sub_inner_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hlinK hlin_lam0 zero_le_one
    hD₀ hℓ hut_rad hvt_rad
  have hgrad_bd : ‖gradG_K A B C Q R φ lin ut‖ ≤ η₀ * L_sc * (c * ρ ^ (t + 1) * D₀) :=
    (norm_gradG_K_le_scaled hCost hFeat hc₁ hc₂ hρ₁ hlinK hlin_lam0 zero_le_one hD₀ hℓ
      hut_rad).trans (mul_le_mul_of_nonneg_left hut_bd (by positivity))
  have huv_eq : ut - vt = -((B * (K - lin)).toEuclideanLin (psi φ xt)) := by
    dsimp [ut, vt]
    rw [← LinearMap.sub_apply, ← map_sub,
      show (Hmat A C - B * K) - (Hmat A C - B * lin) = -(B * (K - lin)) by
        rw [Matrix.mul_sub]; abel, map_neg, LinearMap.neg_apply]
  have huv_bd : ‖ut - vt‖ ≤ Γ * ‖K - lin‖ * (Real.sqrt 2 * (c * ρ ^ t * D₀)) := by
    rw [huv_eq, norm_neg]
    have hB := (Matrix.spectralNorm_mul_le B (K - lin)).trans
      (mul_le_mul (spectralNorm_B_le_gamma A B C Q R) (Matrix.spectralNorm_le_frobenius_norm _)
        (Matrix.spectralNorm_nonneg _) (zero_le_one.trans hΓ))
    have hψ := ((norm_psi_le hFeat xt).trans
      (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hxt_bd (Real.sqrt_nonneg _))
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
      ((mul_le_mul hB hψ (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hlin_t : ‖gradG_K A B C Q R φ lin ut‖ * ‖ut - vt‖ ≤
      (η₀ * L_sc * Γ * c ^ 2 * D₀ ^ 2 * ‖K - lin‖) * (Real.sqrt 2 * ρ ^ (2 * t + 1)) :=
    (mul_le_mul hgrad_bd huv_bd (norm_nonneg _) (by positivity)).trans_eq <| by
      rw [show 2 * t + 1 = (t + 1) + t by omega, pow_add]; ring
  have hquad_t : (η₀ * L_sc / 2) * ‖ut - vt‖ ^ 2 ≤
      (η₀ * L_sc * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K - lin‖ ^ 2) * (ρ ^ 2) ^ t := by
    have h1 : ‖ut - vt‖ ^ 2 ≤
        2 * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K - lin‖ ^ 2 * (ρ ^ 2) ^ t :=
      (pow_le_pow_left₀ (norm_nonneg _) huv_bd 2).trans_eq <| by
        rw [show (Γ * ‖K - lin‖ * (Real.sqrt 2 * (c * ρ ^ t * D₀))) ^ 2 =
          Real.sqrt 2 ^ 2 * Γ ^ 2 * c ^ 2 * D₀ ^ 2 * ‖K - lin‖ ^ 2 * (ρ ^ 2) ^ t by
            rw [← pow_mul, mul_comm 2 t, pow_mul]; ring, Real.sq_sqrt (by norm_num)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hcs := abs_real_inner_le_norm (gradG_K A B C Q R φ lin ut) (ut - vt)
  have hlow := (abs_sub_le_iff.mp htay).2
  have hinner_low : -(‖gradG_K A B C Q R φ lin ut‖ * ‖ut - vt‖) ≤
      ⟪gradG_K A B C Q R φ lin ut, ut - vt⟫_ℝ :=
    (neg_abs_le ⟪gradG_K A B C Q R φ lin ut, ut - vt⟫_ℝ).trans' (neg_le_neg hcs)
  linarith [hlow, hinner_low, hlin_t, hquad_t]

private lemma exterior_cost_gt_linK {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {σ ℓ ℓ' D₀ σ_x c₁ ρ₁ c₂ δ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hctrl : Matrix.IsControllable A B)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ_pos : 0 < δ)
    (h_glob_quad : nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * Gamma A B C Q R ^ 2 *
      (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) / 2)
    (h_glob_lin : nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * Gamma A B C Q R *
      (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) * δ / 6)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_out : δ / 3 < ‖K - linK A B C Q R‖) :
    costFun μ₀ A B C Q R φ (linK A B C Q R) < costFun μ₀ A B C Q R φ K := by
  let lin := linK A B C Q R
  let Γ := Gamma A B C Q R
  let μ := σ_x * σ
  let η₀ := nlScale B C lin
  let L_sc := L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ'
  let ρ := (ρ₁ + 1) / 2
  obtain ⟨hσ, hQ_pd, hR_pd, _, _, _⟩ := costAssump_iff.mp hCost
  have hQ_symm : Q.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ_pd.isHermitian.eq
  have hR_symm : R.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_pd.isHermitian.eq
  obtain ⟨_, hD₀, hσx, hae, _⟩ := initDistrAssump_iff.mp hInit
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hη₀ : 0 ≤ η₀ := nlScale_nonneg B C lin
  have hL_nn : 0 ≤ L_sc := L_G_scaled_nonneg (zero_le_one.trans hc₁) (zero_le_one.trans hc₂)
    hρ₁.2 (zero_le_one.trans hΓ) hD₀.le hFeat.pos_lip.le hFeat.pos_gradLip.le
  have hρ_half : 1 / 2 < ρ := by dsimp [ρ]; linarith [hρ₁.1]
  have hρ_pos : 0 < ρ := by linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith
  have hcd := costFun_sub_costFun hQ_symm hR_symm hFeat hInit hc₁ hρ₁ hlinK hK hℓ
  have hE0 : E_K A B C Q R lin = 0 := E_K_linK_eq_zero A B C hQ_pd hR_pd hctrl
  have hhess := hessianQuad_lower_bound hCost hFeat hInit hc₁ hρ₁ hlinK hK hℓ (K - lin)
  obtain ⟨hsum_gdiff, hint_gdiff⟩ :=
    integrable_gdiff_linK hCost hFeat hInit hc₁ hρ₁ hlinK hK hℓ
  let Bnd : ℝ := (μ * δ / 6) * ‖K - lin‖ + (μ / 2) * ‖K - lin‖ ^ 2
  have hpt : ∀ x₀, ‖x₀‖ ≤ D₀ →
      -Bnd ≤ ∑' t : ℕ,
        (G_K A B C Q R φ lin ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
          G_K A B C Q R φ lin
            ((Hmat A C - B * lin).toEuclideanLin (psi φ (traj A B C φ K x₀ t)))) :=
    fun x₀ hx₀ ↦ by
      let A_lin : ℝ := η₀ * L_sc * Γ * (2 * c₁) ^ 2 * D₀ ^ 2 * ‖K - lin‖
      let A_quad : ℝ := η₀ * L_sc * Γ ^ 2 * (2 * c₁) ^ 2 * D₀ ^ 2 * ‖K - lin‖ ^ 2
      have hAlin_nn : 0 ≤ A_lin := by positivity
      have hAquad_nn : 0 ≤ A_quad := by positivity
      have hs_lin : Summable (fun t : ℕ ↦ A_lin * (Real.sqrt 2 * ρ ^ (2 * t + 1))) :=
        (((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
          (Real.sqrt 2 * ρ)).congr fun t ↦ by
            rw [pow_add, pow_one, ← pow_mul, mul_comm 2 t]; ring).mul_left A_lin
      have hs_quad : Summable (fun t : ℕ ↦ A_quad * (ρ ^ 2) ^ t) :=
        (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left A_quad
      have hts_lin : (∑' t : ℕ, A_lin * (Real.sqrt 2 * ρ ^ (2 * t + 1))) ≤
          (μ * δ / 6) * ‖K - lin‖ := by
        have hgeom_eq : (∑' t : ℕ, Real.sqrt 2 * ρ ^ (2 * t + 1)) =
            Real.sqrt 2 * ρ / (1 - ρ ^ 2) := by
          have hcongr : (fun t : ℕ ↦ Real.sqrt 2 * ρ ^ (2 * t + 1)) =
              fun t : ℕ ↦ (Real.sqrt 2 * ρ) * (ρ ^ 2) ^ t := by
            ext t; rw [pow_add, pow_one, ← pow_mul, mul_comm 2 t]; ring
          rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring
        rw [tsum_mul_left, hgeom_eq]
        calc A_lin * (Real.sqrt 2 * ρ / (1 - ρ ^ 2))
            ≤ A_lin * (1 / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left (sqrt_two_mul_rho_div_one_sub_sq_le hρ_half hρ_lt1)
                hAlin_nn
          _ = (η₀ * L_sc * Γ * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - ρ)) * ‖K - lin‖ := by
              dsimp [A_lin]; ring
          _ ≤ (μ * δ / 6) * ‖K - lin‖ :=
              mul_le_mul_of_nonneg_right h_glob_lin (norm_nonneg _)
      have hts_quad : (∑' t : ℕ, A_quad * (ρ ^ 2) ^ t) ≤ (μ / 2) * ‖K - lin‖ ^ 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]
        have h1m_sq : 1 - ρ ≤ 1 - ρ ^ 2 := by nlinarith
        have hdiv_le : 1 / (1 - ρ ^ 2) ≤ 1 / (1 - ρ) :=
          one_div_le_one_div_of_le h1mρ h1m_sq
        calc A_quad * (1 - ρ ^ 2)⁻¹
            = A_quad * (1 / (1 - ρ ^ 2)) := by rw [one_div]
          _ ≤ A_quad * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hdiv_le hAquad_nn
          _ = (η₀ * L_sc * Γ ^ 2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - ρ)) * ‖K - lin‖ ^ 2 := by
              dsimp [A_quad]; ring
          _ ≤ (μ / 2) * ‖K - lin‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h_glob_quad (sq_nonneg _)
      have hterm_low := fun t ↦ exterior_gdiff_term_lower hCost hFeat hc₁ hc₂ hρ₁ hD₀ hℓ hℓ1
        hlinK hK hx₀ t
      have hts_le := (hs_lin.add hs_quad).neg.tsum_le_tsum hterm_low (hsum_gdiff x₀)
      rw [tsum_neg, hs_lin.tsum_add hs_quad] at hts_le
      dsimp [Bnd]
      linarith [hts_le, hts_lin, hts_quad]
  have hint_low : -Bnd ≤ ∫ x₀, (∑' t : ℕ,
      (G_K A B C Q R φ lin ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
        G_K A B C Q R φ lin
          ((Hmat A C - B * lin).toEuclideanLin (psi φ (traj A B C φ K x₀ t))))) ∂μ₀ := by
    calc -Bnd
        = ∫ _ : EuclideanSpace ℝ (Fin n), -Bnd ∂μ₀ := by simp
      _ ≤ ∫ x₀, (∑' t : ℕ,
          (G_K A B C Q R φ lin ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))) -
            G_K A B C Q R φ lin
              ((Hmat A C - B * lin).toEuclideanLin
                (psi φ (traj A B C φ K x₀ t))))) ∂μ₀ := by
          refine integral_mono_ae (integrable_const _) hint_gdiff ?_
          filter_upwards [hae] with x₀ hx₀
          exact hpt x₀ hx₀
  have hdiff_ge : (μ / 2) * ‖K - lin‖ ^ 2 - (μ * δ / 6) * ‖K - lin‖ ≤
      costFun μ₀ A B C Q R φ K - costFun μ₀ A B C Q R φ lin := by
    rw [hcd, hE0]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero]
    dsimp [Bnd] at hint_low
    linarith [hhess, hint_low]
  have hμ_pos : 0 < μ := mul_pos hσx hσ
  have hnorm_pos : 0 < ‖K - lin‖ := lt_trans (by positivity) hK_out
  have hfac_pos : 0 < (μ / 2) * ‖K - lin‖ - μ * δ / 6 :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hK_out (half_pos hμ_pos)).trans_eq' (by ring))
  have hprod_pos : 0 < ‖K - lin‖ * ((μ / 2) * ‖K - lin‖ - μ * δ / 6) :=
    mul_pos hnorm_pos hfac_pos
  have hprod_eq : ‖K - lin‖ * ((μ / 2) * ‖K - lin‖ - μ * δ / 6) =
      (μ / 2) * ‖K - lin‖ ^ 2 - (μ * δ / 6) * ‖K - lin‖ := by ring
  linarith [hdiff_ge, hprod_pos, hprod_eq]

/-- **Repaired Landscape Theorem (Theorem 4.7)**: under Assumption 4.1,
Assumptions 4.3--4.5, and sharp smallness conditions on `δ`, `ℓ`, `ℓ'`, and `η₀ := nlScale B C
(linK A B C Q R)`:
1. `Lambda (linK A B C Q R) (3 * δ) ⊆ Omega A B C c₁ ρ₁ c₂` (and `δ ≤ 1 / 3`, `ℓ ≤ 1`).
2. `costFun` is `(σ_x * σ)`-strongly convex on `Lambda (linK A B C Q R) (3 * δ)`.
3. `costFun` satisfies simultaneous `(σ_x * σ)`-strong convexity lower bounds and `h`-smoothness
   upper bounds on `Lambda (linK A B C Q R) (3 * δ)`, and `gradC` is `h`-Lipschitz on `Lambda
   (linK A B C Q R) δ`, where `h = smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀`.
4. There exists a unique global minimizer `Kstar ∈ Lambda (linK A B C Q R) (δ / 3)` of `costFun`
   over `Omega A B C c₁ ρ₁ c₂`, and it satisfies `gradC μ₀ A B C Q R φ Kstar = 0`. -/
theorem thm_landscape_repaired {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ ℓ' D₀ σ_x c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ δ : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hCtrl : InitAssump A B)
    (hc₁Lin : 1 ≤ c₁Lin) (hρ₁Lin : ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1) (hc₂Lin : 1 ≤ c₂Lin)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin)
    (hc₁ : 2 * c₁Lin ≤ c₁) (hρ₁_ge : (ρ₁Lin + 1) / 2 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1)
    (hc₂ : 2 * c₂Lin ≤ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hδ_pos : 0 < δ)
    (hδ_omega : 3 * δ ≤ min ((1 - ρ₁) / (2 * Gamma A B C Q R * c₁Lin))
      (c₂Lin / Gamma A B C Q R))
    (hδ_inv : 3 * δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (h_lin_step : 2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ *
      C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * (3 * δ) ≤ (σ_x * σ) / 4)
    (h_nl_step_delta : Gamma A B C Q R ^ 2 *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * (3 * δ) ≤ (σ_x * σ) / 8)
    (h_nl_step_eta0 : Gamma A B C Q R * nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ ≤ (σ_x * σ) / 8)
    (h_glob_quad : nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * Gamma A B C Q R ^ 2 *
      (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) / 2)
    (h_glob_lin : nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' * Gamma A B C Q R *
      (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) * δ / 6) :
    (Lambda (linK A B C Q R) (3 * δ) ⊆ Omega A B C c₁ ρ₁ c₂ ∧ δ ≤ 1 / 3 ∧ ℓ ≤ 1) ∧
      StrongConvexOn (Lambda (linK A B C Q R) (3 * δ)) (σ_x * σ) (costFun μ₀ A B C Q R φ) ∧
      ((∀ K ∈ Lambda (linK A B C Q R) (3 * δ), ∀ K' ∈ Lambda (linK A B C Q R) (3 * δ),
        (σ_x * σ / 2) * ‖K' - K‖ ^ 2 ≤
          costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
            policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ∧
        costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
          policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ≤
          (smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ / 2) * ‖K' - K‖ ^ 2) ∧
       (∀ K₁ ∈ Lambda (linK A B C Q R) δ, ∀ K₂ ∈ Lambda (linK A B C Q R) δ,
        ‖gradC μ₀ A B C Q R φ K₁ - gradC μ₀ A B C Q R φ K₂‖ ≤
          smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ * ‖K₁ - K₂‖)) ∧
      (∃! Kstar ∈ Lambda (linK A B C Q R) (δ / 3),
        IsMinOn (costFun μ₀ A B C Q R φ) (Omega A B C c₁ ρ₁ c₂) Kstar ∧
          gradC μ₀ A B C Q R φ Kstar = 0) := by
  let Γ := Gamma A B C Q R
  let μ := σ_x * σ
  let h := smoothConst c₁ ρ₁ Γ D₀
  let lin := linK A B C Q R
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ
  have hc₁_ge : 1 ≤ c₁ := by linarith
  have hc₂_ge : 1 ≤ c₂ := by linarith
  have hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hρ₁Lin.1], hρ₁_lt⟩
  have hctrl : Matrix.IsControllable A B := initAssump_iff.mp hCtrl
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hσx : 0 < σ_x := (initDistrAssump_iff.mp hInit).2.2.1
  have hσ : 0 < σ := (costAssump_iff.mp hCost).1
  have hμ_pos : 0 < μ := mul_pos hσx hσ
  have hδ13 : δ ≤ 1 / 3 := by
    have h1 : (1 : ℝ) ≤ c₁ * Γ := by nlinarith
    have h2 : 1 / (c₁ * Γ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hℓ1 : ℓ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ c₁ * c₂ := by nlinarith
    have h2 : ℓ ≤ c₁ * c₂ * ℓ := le_mul_of_one_le_left hFeat.pos_lip.le h1
    linarith [hρ₁.1]
  have hLam_om : Lambda lin (3 * δ) ⊆ Omega A B C c₁ ρ₁ c₂ :=
    lambda_subset_omega hlinK hc₁Lin hρ₁Lin hc₁ hc₂ hρ₁_ge (by positivity) hδ_omega
  have hlin_om : lin ∈ Omega A B C c₁ ρ₁ c₂ :=
    linK_mem_omega hlinK hc₁Lin hρ₁Lin hc₁ hc₂ hρ₁_ge hρ₁_lt
  have hμ_sm : μ ≤ (1 / 72 : ℝ) * h :=
    mu_le_smoothConst A C hn hp hCost hFeat hInit hc₁_ge hρ₁
  have hh_pos : 0 < h := smoothConst_pos (zero_lt_one.trans_le hc₁_ge) hρ₁_lt hΓ_pos hD₀
  have hquad : ∀ K ∈ Lambda lin (3 * δ), ∀ K' ∈ Lambda lin (3 * δ),
      (μ / 2) * ‖K' - K‖ ^ 2 ≤
        costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
          policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ∧
      costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ≤
        (h / 2) * ‖K' - K‖ ^ 2 := fun K hK K' hK' ↦ by
    have hqb := costFun_quad_bounds_on_lambda hCost hFeat hInit hctrl hc₁_ge hc₂_ge hρ₁ hℓ
      hLam_om hlin_om hδ_inv hK hK'
    let err := 2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * (3 * δ) +
      Γ * (nlScale B C lin + Γ * (3 * δ)) * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀
    have herr_le : err ≤ μ / 2 := by
      have hexp : err = 2 * C_1 c₁ ρ₁ Γ D₀ * C_E c₁ ρ₁ c₂ Γ * (3 * δ) +
          Γ * nlScale B C lin * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀ +
          Γ ^ 2 * L_G_scaled c₁ ρ₁ c₂ Γ D₀ ℓ ℓ' * C_1 c₁ ρ₁ Γ D₀ * (3 * δ) := by
        dsimp [err]; ring
      linarith [hexp, h_lin_step, h_nl_step_eta0, h_nl_step_delta]
    have hlow : μ / 2 ≤ μ - err := by linarith
    have hup := quad_upper_le_smoothConst_half hc₁_ge hρ₁ hΓ hD₀ hμ_sm herr_le
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans hqb.1
    · exact hqb.2.trans (mul_le_mul_of_nonneg_right hup (sq_nonneg _))
  have hconv : Convex ℝ (Lambda lin (3 * δ)) := by
    rw [lambda_def]; exact convex_closedBall lin (3 * δ)
  have hSC : StrongConvexOn (Lambda lin (3 * δ)) μ (costFun μ₀ A B C Q R φ) :=
    strongConvexOn_of_tangent_lower hconv (fun K hK K' hK' ↦ (hquad K hK K' hK').1)
  have hquad_nn : ∀ K ∈ Lambda lin (3 * δ), ∀ K' ∈ Lambda lin (3 * δ),
      0 ≤ costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
          policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ∧
      costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K -
        policyInnerCLM (gradC μ₀ A B C Q R φ K) (K' - K) ≤
        (h / 2) * ‖K' - K‖ ^ 2 := fun K hK K' hK' ↦
    ⟨(mul_nonneg (by positivity) (sq_nonneg _)).trans (hquad K hK K' hK').1,
      (hquad K hK K' hK').2⟩
  have hLip : ∀ K₁ ∈ Lambda lin δ, ∀ K₂ ∈ Lambda lin δ,
      ‖gradC μ₀ A B C Q R φ K₁ - gradC μ₀ A B C Q R φ K₂‖ ≤ h * ‖K₁ - K₂‖ :=
    grad_lipOn_lambda_of_convex_smooth hδ_pos hh_pos hquad_nn
  have hcompact : IsCompact (Lambda lin (δ / 3)) := by
    rw [lambda_def]; exact isCompact_closedBall lin (δ / 3)
  have hne : (Lambda lin (δ / 3)).Nonempty :=
    ⟨lin, by rw [mem_lambda_iff, sub_self, norm_zero]; positivity⟩
  have hsub3 : Lambda lin (δ / 3) ⊆ Lambda lin (3 * δ) := fun K hK ↦ by
    rw [mem_lambda_iff] at hK ⊢; linarith
  have hcont : ContinuousOn (costFun μ₀ A B C Q R φ) (Lambda lin (δ / 3)) :=
    (continuousOn_costFun_lambda hCost hFeat hInit hctrl hc₁_ge hc₂_ge hρ₁ hℓ hLam_om
      hlin_om hδ_inv).mono hsub3
  obtain ⟨Kstar, hKstar_mem, hKstar_min_lam⟩ := hcompact.exists_isMinOn hne hcont
  have hKstar_min_om : IsMinOn (costFun μ₀ A B C Q R φ) (Omega A B C c₁ ρ₁ c₂) Kstar := by
    intro K hK
    by_cases hK_lam : K ∈ Lambda lin (δ / 3)
    · exact hKstar_min_lam hK_lam
    · have hK_out : δ / 3 < ‖K - lin‖ := by
        rw [mem_lambda_iff] at hK_lam; exact lt_of_not_ge hK_lam
      have hlt := exterior_cost_gt_linK hCost hFeat hInit hctrl hc₁_ge hc₂_ge hρ₁ hℓ hℓ1
        hlin_om hδ_pos h_glob_quad h_glob_lin hK hK_out
      have hlin_mem : lin ∈ Lambda lin (δ / 3) := by
        rw [mem_lambda_iff, sub_self, norm_zero]; positivity
      exact (hKstar_min_lam hlin_mem).trans hlt.le
  have hKstar_ball : Kstar ∈ Metric.ball lin (3 * δ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := mem_lambda_iff.mp hKstar_mem
    linarith
  have hKstar_int : Kstar ∈ interior (Lambda lin (3 * δ)) := by
    rw [lambda_def]
    exact mem_interior.mpr ⟨Metric.ball lin (3 * δ), Metric.ball_subset_closedBall,
      Metric.isOpen_ball, hKstar_ball⟩
  have hlocal : IsLocalMin (costFun μ₀ A B C Q R φ) Kstar := by
    rw [IsLocalMin, IsMinFilter]
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hKstar_ball) fun K hK ↦ ?_
    exact hKstar_min_om (hLam_om (by rw [lambda_def]; exact Metric.ball_subset_closedBall hK))
  have hfderiv := hasFDerivAt_costFun hCost hFeat hInit hctrl hc₁_ge hc₂_ge hρ₁ hℓ hLam_om
    hlin_om hδ_inv hKstar_int
  have hgrad0 : gradC μ₀ A B C Q R φ Kstar = 0 := by
    have hclm0 : policyInnerCLM (gradC μ₀ A B C Q R φ Kstar) = 0 :=
      hlocal.hasFDerivAt_eq_zero hfderiv
    have hself0 : policyInnerCLM (gradC μ₀ A B C Q R φ Kstar) (gradC μ₀ A B C Q R φ Kstar) = 0 :=
      by rw [hclm0]; rfl
    rw [policyInnerCLM_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq] at hself0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself0)
  have huniq : ∀ K', (K' ∈ Lambda lin (δ / 3) ∧
      IsMinOn (costFun μ₀ A B C Q R φ) (Omega A B C c₁ ρ₁ c₂) K' ∧
        gradC μ₀ A B C Q R φ K' = 0) → K' = Kstar := by
    intro K' ⟨hK'_mem, hK'_min, _⟩
    have hK'_3 : K' ∈ Lambda lin (3 * δ) := hsub3 hK'_mem
    have hKstar_3 : Kstar ∈ Lambda lin (3 * δ) := hsub3 hKstar_mem
    have hlow := (hquad Kstar hKstar_3 K' hK'_3).1
    rw [hgrad0, show policyInnerCLM (0 : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (K' - Kstar) = 0 by
      rw [policyInnerCLM_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero],
      sub_zero] at hlow
    have hle1 : costFun μ₀ A B C Q R φ K' ≤ costFun μ₀ A B C Q R φ Kstar :=
      hK'_min (hLam_om hKstar_3)
    have hnorm0 : ‖K' - Kstar‖ = 0 := by
      have hsq0 : ‖K' - Kstar‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact ⟨⟨hLam_om, hδ13, hℓ1⟩, hSC, ⟨hquad, hLip⟩,
    ⟨Kstar, ⟨hKstar_mem, hKstar_min_om, hgrad0⟩, huniq⟩⟩

end Papers.arxiv_2303_08431

end
end
