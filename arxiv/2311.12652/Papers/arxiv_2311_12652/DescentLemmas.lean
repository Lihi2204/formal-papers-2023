module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12652.StochasticProcess
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix G Function-Value Descent, Client-Drift, and Embedding-Tracking Lemmas

Proves all intermediate pointwise and measure-theoretic bounds of Appendix G (Lemmas G.3, G.4, and
G.5) on `(FedDROHistSpace, fedDROHistMeasure)` for Algorithm 2 (`FedDRO`, arXiv:2311.12652v1) under
standard Lean axioms, in both verbatim/repaired and tightened Cauchy-Schwarz variants.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace
namespace Papers.arxiv_2311_12652
universe u₁ u₂
local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure

/-! ## Section 1: Algebraic, Integral, and Pointwise Bounds (Terms I, III, IX, X, XII) -/

private lemma norm_add₃_sq_le_weighted {E : Type*} [SeminormedAddCommGroup E] (u v w : E)
    {c₁ c₂ c₃ : ℝ} (hw : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ c₁ * a ^ 2 + c₂ * b ^ 2 + c₃ * c ^ 2) :
    ‖u + v + w‖ ^ 2 ≤ c₁ * ‖u‖ ^ 2 + c₂ * ‖v‖ ^ 2 + c₃ * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_add_le (u + v) w, norm_add_le u v]) 2).trans
    (hw ‖u‖ ‖v‖ ‖w‖)
private lemma norm_add_sq_le_weighted {E : Type*} [SeminormedAddCommGroup E] (u v : E) {c₁ c₂ : ℝ}
    (hw : ∀ a b : ℝ, (a + b) ^ 2 ≤ c₁ * a ^ 2 + c₂ * b ^ 2) :
    ‖u + v‖ ^ 2 ≤ c₁ * ‖u‖ ^ 2 + c₂ * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans (hw ‖u‖ ‖v‖)
private lemma relax3 {x a₁ a₂ b₁ b₂ c₁ c₂ d : ℝ} (h : x ≤ a₁ * d + b₁ + c₁) (hd : 0 ≤ d)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) : x ≤ a₂ * d + b₂ + c₂ :=
  h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha hd) hb) hc)
private lemma int_le_lin₂ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ₁ ψ₂ : Ω → ℝ}
    {a₁ a₂ : ℝ} (hφ : Integrable φ μ) (h₁ : Integrable ψ₁ μ) (h₂ : Integrable ψ₂ μ)
    (hpt : ∀ ω, φ ω ≤ a₁ * ψ₁ ω + a₂ * ψ₂ ω) :
    (∫ ω, φ ω ∂μ) ≤ a₁ * (∫ ω, ψ₁ ω ∂μ) + a₂ * (∫ ω, ψ₂ ω ∂μ) := by
  refine (integral_mono hφ ((h₁.const_mul a₁).add (h₂.const_mul a₂)) hpt).trans_eq ?_
  change (∫ ω, (a₁ * ψ₁ ω + a₂ * ψ₂ ω) ∂μ) = _
  rw [integral_add (h₁.const_mul a₁) (h₂.const_mul a₂), integral_const_mul, integral_const_mul]
private lemma int_le_lin₂_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ ψ₁ ψ₂ : Ω → ℝ} {a₁ a₂ c : ℝ} (hφ : Integrable φ μ)
    (h₁ : Integrable ψ₁ μ) (h₂ : Integrable ψ₂ μ) (hpt : ∀ ω, φ ω ≤ (a₁ * ψ₁ ω + a₂ * ψ₂ ω) + c) :
    (∫ ω, φ ω ∂μ) ≤ a₁ * (∫ ω, ψ₁ ω ∂μ) + a₂ * (∫ ω, ψ₂ ω ∂μ) + c := by
  have h12 : Integrable (fun ω ↦ a₁ * ψ₁ ω + a₂ * ψ₂ ω) μ := (h₁.const_mul a₁).add (h₂.const_mul a₂)
  have hm := int_le_lin₂ (a₁ := 1) (a₂ := 1) hφ h12 (integrable_const c) fun ω ↦ by
    simpa only [one_mul] using hpt ω
  rw [one_mul, one_mul, integral_const, probReal_univ, one_smul] at hm
  linarith [int_le_lin₂ h12 h₁ h₂ fun _ ↦ le_rfl]
private lemma two_mul_integral_inner_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : Ω → E} (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ)
    (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) : 2 * (∫ ω, inner ℝ (u ω) (v ω) ∂μ) =
      (∫ ω, ‖u ω‖ ^ 2 ∂μ) + (∫ ω, ‖v ω‖ ^ 2 ∂μ) - (∫ ω, ‖u ω - v ω‖ ^ 2 ∂μ) := by
  have hci : Integrable (fun ω ↦ 2 * inner ℝ (u ω) (v ω)) μ :=
    (integrable_inner_of_sq hu hv hu2 hv2).const_mul 2
  have hdiff : Integrable (fun ω ↦ ‖u ω‖ ^ 2 - 2 * inner ℝ (u ω) (v ω)) μ := hu2.sub hci
  have h1 : (∫ ω, ‖u ω - v ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖u ω‖ ^ 2 ∂μ) - 2 * (∫ ω, inner ℝ (u ω) (v ω) ∂μ) + (∫ ω, ‖v ω‖ ^ 2 ∂μ) := by
    simp_rw [norm_sub_sq_real]
    rw [integral_add hdiff hv2, integral_sub hu2 hci, integral_const_mul]
  linarith

section Pointwise
variable {K d d_g : ℕ}
private lemma norm_sub_clientAverage_sq_le_of_lip_hetero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ψ : Fin K → ℝ^d → E) {L Δ : ℝ}
    (hlip : ∀ (k : Fin K) (x₁ x₂ : ℝ^d), ‖Ψ k x₁ - Ψ k x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hhet : ∀ (k : Fin K) (x : ℝ^d), ‖Ψ k x - clientAverage (fun m ↦ Ψ m x)‖ ^ 2 ≤ Δ ^ 2)
    (x : Fin K → ℝ^d) (k : Fin K) :
    ‖Ψ k (x k) - clientAverage (fun m ↦ Ψ m (x m))‖ ^ 2 ≤ 3 * L ^ 2 * ‖x k - clientAverage x‖ ^ 2 +
      3 * L ^ 2 * ((K : ℝ)⁻¹ * ∑ m : Fin K, ‖x m - clientAverage x‖ ^ 2) + 3 * Δ ^ 2 := by
  rw [show Ψ k (x k) - clientAverage (fun m ↦ Ψ m (x m)) = (Ψ k (x k) - Ψ k (clientAverage x)) +
      clientAverage (fun m ↦ Ψ m (clientAverage x) - Ψ m (x m)) +
      (Ψ k (clientAverage x) - clientAverage (fun m ↦ Ψ m (clientAverage x))) by
    rw [clientAverage_sub]; abel]
  have h3 := norm_add₃_sq_le_three_mul (Ψ k (x k) - Ψ k (clientAverage x))
    (clientAverage (fun m ↦ Ψ m (clientAverage x) - Ψ m (x m)))
    (Ψ k (clientAverage x) - clientAverage (fun m ↦ Ψ m (clientAverage x)))
  have ha : ‖Ψ k (x k) - Ψ k (clientAverage x)‖ ^ 2 ≤ L ^ 2 * ‖x k - clientAverage x‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hlip k (x k) (clientAverage x)) 2,
      mul_pow L ‖x k - clientAverage x‖ 2]
  have hb2 : ∑ m, ‖Ψ m (clientAverage x) - Ψ m (x m)‖ ^ 2 ≤
      L ^ 2 * ∑ m, ‖x m - clientAverage x‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_; rw [norm_sub_rev (Ψ m _)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hlip m (x m) (clientAverage x)) 2,
      mul_pow L ‖x m - clientAverage x‖ 2]
  have hb : ‖clientAverage (fun m ↦ Ψ m (clientAverage x) - Ψ m (x m))‖ ^ 2 ≤
      L ^ 2 * ((K : ℝ)⁻¹ * ∑ m, ‖x m - clientAverage x‖ ^ 2) :=
    (norm_clientAverage_sq_le _).trans
      ((mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr (Nat.cast_nonneg K))).trans_eq (by ring))
  linarith [hhet k (clientAverage x)]
/-- Pointwise bound on Term III ($\|\bar{y} - g(\bar{x})\|^2$) in Lemma G.3. -/
theorem termIII_pointwise_bound (g : Fin K → ℝ^d → ℝ^d_g) {B_g : ℝ}
    (hg : ∀ k : Fin K, IsLipschitzFun (g k) B_g) (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ‖barY - globalInnerObj g (clientAverage x)‖ ^ 2 ≤
      2 * ‖barY - clientAverage (fun k ↦ g k (x k))‖ ^ 2 +
        2 * B_g ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖x k - clientAverage x‖ ^ 2) := by
  rw [show barY - globalInnerObj g (clientAverage x) = (barY - clientAverage (fun k ↦ g k (x k))) +
      clientAverage (fun k ↦ g k (x k) - g k (clientAverage x)) by
    rw [globalInnerObj_def, clientAverage_sub]; abel]
  have h1 := norm_add_sq_le_two_mul (barY - clientAverage (fun k ↦ g k (x k)))
    (clientAverage (fun k ↦ g k (x k) - g k (clientAverage x)))
  have h2 := norm_clientAverage_sq_le (fun k ↦ g k (x k) - g k (clientAverage x))
  have h3 : ∑ k, ‖g k (x k) - g k (clientAverage x)‖ ^ 2 ≤
      B_g ^ 2 * ∑ k, ‖x k - clientAverage x‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [pow_le_pow_left₀ (norm_nonneg _) ((hg k).2 (x k) (clientAverage x)) 2,
      mul_pow B_g ‖x k - clientAverage x‖ 2]
  linarith [h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Nat.cast_nonneg K)))]
variable {h : Fin K → ℝ^d → ℝ} {f : ℝ^d_g → ℝ} {g : Fin K → ℝ^d → ℝ^d_g}
  {L_f L_h L_g B_f B_g Δ_h Δ_g : ℝ}
private lemma lip_grad_adj_sq (hLip : LipAssump h f g L_f L_h L_g B_f B_g) (k : Fin K)
    (x₁ x₂ : ℝ^d) (y : ℝ^d_g) :
    ‖gradient (h k) x₁ - gradient (h k) x₂‖ ^ 2 ≤ L_h ^ 2 * ‖x₁ - x₂‖ ^ 2 ∧
      ‖(adjointJacobian (g k) x₁ - adjointJacobian (g k) x₂) (gradient f y)‖ ^ 2 ≤
        B_f ^ 2 * L_g ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
  refine ⟨by
      linarith [pow_le_pow_left₀ (norm_nonneg _) ((hLip.smooth_h k).2.2 x₁ x₂) 2,
        mul_pow L_h ‖x₁ - x₂‖ 2], ?_⟩
  have hop := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hLip.smooth_g k).2.2 x₁ x₂)
    (norm_gradient_le_of_lipschitz f B_f hLip.lip_f.1.le hLip.lip_f.2 y) (norm_nonneg _)
    (mul_nonneg (hLip.smooth_g k).2.1.le (norm_nonneg _)))
  linarith [pow_le_pow_left₀ (norm_nonneg _) hop 2,
    show (L_g * ‖x₁ - x₂‖ * B_f) ^ 2 = B_f ^ 2 * L_g ^ 2 * ‖x₁ - x₂‖ ^ 2 by ring]
private lemma termI_pointwise_bound_aux (hK : 0 < K) {c₁ c₂ c₃ : ℝ}
    (hLip : LipAssump h f g L_f L_h L_g B_f B_g) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hw : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ c₁ * a ^ 2 + c₂ * b ^ 2 + c₃ * c ^ 2)
    (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ‖gradient (fedCompositeObj h f g) (clientAverage x) -
      clientAverage (fun k ↦ expectedLocalGrad (h k) f (g k) (x k) barY)‖ ^ 2 ≤
      (c₁ * L_h ^ 2 + c₂ * B_f ^ 2 * L_g ^ 2) * ((K : ℝ)⁻¹ * ∑ k, ‖x k - clientAverage x‖ ^ 2) +
        c₃ * B_g ^ 2 * L_f ^ 2 * ‖barY - globalInnerObj g (clientAverage x)‖ ^ 2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let xb := clientAverage x; let gxb := globalInnerObj g xb
  rw [gradient_fedCompositeObj h f g xb (fun k ↦ (hLip.smooth_h k).1 _)
    (fun k ↦ (hLip.smooth_g k).1 _) (hLip.smooth_f.1 _), ← clientAverage_sub]
  have hterm : ∀ k : Fin K, ‖(gradient (h k) xb + adjointJacobian (g k) xb (gradient f gxb)) -
      expectedLocalGrad (h k) f (g k) (x k) barY‖ ^ 2 ≤
      (c₁ * L_h ^ 2 + c₂ * B_f ^ 2 * L_g ^ 2) * ‖x k - xb‖ ^ 2 +
        c₃ * B_g ^ 2 * L_f ^ 2 * ‖barY - gxb‖ ^ 2 := fun k ↦ by
    rw [expectedLocalGrad_def, show (gradient (h k) xb + adjointJacobian (g k) xb (gradient f gxb))
        - (gradient (h k) (x k) + adjointJacobian (g k) (x k) (gradient f barY)) =
      (gradient (h k) xb - gradient (h k) (x k)) +
        (adjointJacobian (g k) xb - adjointJacobian (g k) (x k)) (gradient f gxb) +
        adjointJacobian (g k) (x k) (gradient f gxb - gradient f barY) by
      simp [map_sub]; abel]
    have h_w := norm_add₃_sq_le_weighted (gradient (h k) xb - gradient (h k) (x k))
      ((adjointJacobian (g k) xb - adjointJacobian (g k) (x k)) (gradient f gxb))
      (adjointJacobian (g k) (x k) (gradient f gxb - gradient f barY)) hw
    obtain ⟨h_u, h_v1⟩ := lip_grad_adj_sq hLip k (x k) xb gxb
    rw [norm_sub_rev (gradient (h k) (x k))] at h_u
    rw [← neg_sub (adjointJacobian (g k) xb), neg_apply, norm_neg] at h_v1
    have hop2 : ‖adjointJacobian (g k) (x k) (gradient f gxb - gradient f barY)‖ ≤
        B_g * (L_f * ‖barY - gxb‖) := by
      refine (norm_adjointJacobian_apply_le_of_lipschitz (g k) B_g (hLip.lip_g k).1.le
        (hLip.lip_g k).2 (x k) _).trans ?_; rw [norm_sub_rev (gradient f gxb)]
      exact mul_le_mul_of_nonneg_left (hLip.smooth_f.2.2 barY gxb) (hLip.lip_g k).1.le
    have h_v2 : ‖adjointJacobian (g k) (x k) (gradient f gxb - gradient f barY)‖ ^ 2 ≤
        B_g ^ 2 * L_f ^ 2 * ‖barY - gxb‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hop2 2,
        show (B_g * (L_f * ‖barY - gxb‖)) ^ 2 = B_g ^ 2 * L_f ^ 2 * ‖barY - gxb‖ ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_left h_u hc₁, mul_le_mul_of_nonneg_left h_v1 hc₂,
      mul_le_mul_of_nonneg_left h_v2 hc₃]
  refine (norm_clientAverage_sq_le _).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ hterm k) (inv_nonneg.mpr hKpos.le)).trans_eq ?_)
  dsimp only [xb, gxb]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hKpos.ne']
/-- Pointwise bound on Term I in Lemma G.3 with standard $(2, 4, 4)$ weights. -/
theorem termI_pointwise_bound (hK : 0 < K) (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ‖gradient (fedCompositeObj h f g) (clientAverage x) -
      clientAverage (fun k ↦ expectedLocalGrad (h k) f (g k) (x k) barY)‖ ^ 2 ≤
      (2 * L_h ^ 2 + 4 * B_f ^ 2 * L_g ^ 2) * ((K : ℝ)⁻¹ * ∑ k, ‖x k - clientAverage x‖ ^ 2) +
        4 * B_g ^ 2 * L_f ^ 2 * ‖barY - globalInnerObj g (clientAverage x)‖ ^ 2 :=
  termI_pointwise_bound_aux hK hLip (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by linarith [sq_nonneg (a - (b + c)), sq_nonneg (b - c)]) x barY
/-- Tightened pointwise bound on Term I using $(12, 3/2, 4)$ Cauchy-Schwarz weights. -/
theorem termI_pointwise_bound_tight (hK : 0 < K) (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ‖gradient (fedCompositeObj h f g) (clientAverage x) -
      clientAverage (fun k ↦ expectedLocalGrad (h k) f (g k) (x k) barY)‖ ^ 2 ≤
      (12 * L_h ^ 2 + (3 / 2) * B_f ^ 2 * L_g ^ 2) *
        ((K : ℝ)⁻¹ * ∑ k, ‖x k - clientAverage x‖ ^ 2) +
      4 * B_g ^ 2 * L_f ^ 2 * ‖barY - globalInnerObj g (clientAverage x)‖ ^ 2 :=
  termI_pointwise_bound_aux hK hLip (by norm_num) (by norm_num) (by norm_num)
    (fun a b c ↦ by
      linarith [sq_nonneg (a - b / 8), sq_nonneg (a - c / 3), sq_nonneg (b - (8 / 3) * c)]) x barY
/-- Pointwise bound on Term IX ($\|\nabla h_k(x_k) - \frac{1}{K}\sum_m \nabla h_m(x_m)\|^2$). -/
theorem termIX_pointwise_bound (hh : ∀ k : Fin K, IsLipschitzSmoothScalar (h k) L_h)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (x : Fin K → ℝ^d) (k : Fin K) :
    ‖gradient (h k) (x k) - clientAverage (fun m ↦ gradient (h m) (x m))‖ ^ 2 ≤
      3 * L_h ^ 2 * ‖x k - clientAverage x‖ ^ 2 +
        3 * L_h ^ 2 * ((K : ℝ)⁻¹ * ∑ m : Fin K, ‖x m - clientAverage x‖ ^ 2) + 3 * Δ_h ^ 2 :=
  norm_sub_clientAverage_sq_le_of_lip_hetero (fun m ↦ gradient (h m)) (fun m ↦ (hh m).2.2)
    (fun m y ↦ by
      rw [← gradient_globalNonCompObj h y (fun j ↦ (hh j).1 y)]; exact hHet.hetero_h m y) x k
/-- Pointwise bound on Term X (local minus mean adjoint Jacobian squared). -/
theorem termX_pointwise_bound (hg : ∀ k : Fin K, IsLipschitzSmoothVec (g k) L_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (x : Fin K → ℝ^d) (k : Fin K) :
    ‖adjointJacobian (g k) (x k) - clientAverage (fun m ↦ adjointJacobian (g m) (x m))‖ ^ 2 ≤
      3 * L_g ^ 2 * ‖x k - clientAverage x‖ ^ 2 +
        3 * L_g ^ 2 * ((K : ℝ)⁻¹ * ∑ m : Fin K, ‖x m - clientAverage x‖ ^ 2) + 3 * Δ_g ^ 2 :=
  norm_sub_clientAverage_sq_le_of_lip_hetero (fun m ↦ adjointJacobian (g m)) (fun m ↦ (hg m).2.2)
    (fun m y ↦ by
      rw [← adjointJacobian_globalInnerObj g y (fun j ↦ (hg j).1 y)]; exact hHet.hetero_g m y) x k
/-- Pointwise bound on Term XII in Lemma G.5. -/
theorem termXII_pointwise_bound (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (x : Fin K → ℝ^d) (barY : ℝ^d_g) (k : Fin K) :
    ‖expectedLocalGrad (h k) f (g k) (x k) barY -
      clientAverage (fun m ↦ expectedLocalGrad (h m) f (g m) (x m) barY)‖ ^ 2 ≤
      (6 * L_h ^ 2 + 6 * B_f ^ 2 * L_g ^ 2) * ‖x k - clientAverage x‖ ^ 2 +
        (6 * L_h ^ 2 + 6 * B_f ^ 2 * L_g ^ 2) * ((K : ℝ)⁻¹ * ∑ m, ‖x m - clientAverage x‖ ^ 2) +
        6 * Δ_h ^ 2 + 6 * B_f ^ 2 * Δ_g ^ 2 := by
  let Dg := adjointJacobian (g k) (x k) - clientAverage (fun m ↦ adjointJacobian (g m) (x m))
  rw [show expectedLocalGrad (h k) f (g k) (x k) barY -
      clientAverage (fun m ↦ expectedLocalGrad (h m) f (g m) (x m) barY) =
      (gradient (h k) (x k) - clientAverage (fun m ↦ gradient (h m) (x m))) +
        Dg (gradient f barY) by
    simp_rw [expectedLocalGrad_def]; rw [clientAverage_add, ← clientAverage_clm_apply]
    dsimp only [Dg]; rw [sub_apply]; abel]
  have h2 := norm_add_sq_le_two_mul
    (gradient (h k) (x k) - clientAverage (fun m ↦ gradient (h m) (x m))) (Dg (gradient f barY))
  have hle := (ContinuousLinearMap.le_opNorm Dg (gradient f barY)).trans (mul_le_mul_of_nonneg_left
    (norm_gradient_le_of_lipschitz f B_f hLip.lip_f.1.le hLip.lip_f.2 barY) (norm_nonneg Dg))
  have hop : ‖Dg (gradient f barY)‖ ^ 2 ≤ B_f ^ 2 * ‖Dg‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, mul_pow ‖Dg‖ B_f 2]
  dsimp only [Dg] at hop; linarith [termIX_pointwise_bound hLip.smooth_h hHet x k,
    mul_le_mul_of_nonneg_left (termX_pointwise_bound hLip.smooth_g hHet x k) (sq_nonneg B_f)]
private lemma sum_termXII_aux {c₁ c₂ : ℝ} (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hw : ∀ a b : ℝ, (a + b) ^ 2 ≤ c₁ * a ^ 2 + c₂ * b ^ 2) (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ∑ k : Fin K, ‖expectedLocalGrad (h k) f (g k) (x k) barY -
      clientAverage (fun m ↦ expectedLocalGrad (h m) f (g m) (x m) barY)‖ ^ 2 ≤
      (2 * c₁ * L_h ^ 2 + 2 * c₁ * B_f ^ 2 * L_g ^ 2) * (∑ k, ‖x k - clientAverage x‖ ^ 2) +
        (K : ℝ) * (2 * c₂ * Δ_h ^ 2 + 2 * c₂ * B_f ^ 2 * Δ_g ^ 2) := by
  let xb := clientAverage x
  let ref := gradient (globalNonCompObj h) xb +
    adjointJacobian (globalInnerObj g) xb (gradient f barY)
  have hv_norm := norm_gradient_le_of_lipschitz f B_f hLip.lip_f.1.le hLip.lip_f.2 barY
  have hpt : ∀ k : Fin K, ‖expectedLocalGrad (h k) f (g k) (x k) barY - ref‖ ^ 2 ≤
      (2 * c₁ * L_h ^ 2 + 2 * c₁ * B_f ^ 2 * L_g ^ 2) * ‖x k - xb‖ ^ 2 +
        (2 * c₂ * Δ_h ^ 2 + 2 * c₂ * B_f ^ 2 * Δ_g ^ 2) := fun k ↦ by
    let u := (gradient (h k) (x k) - gradient (h k) xb) +
      (adjointJacobian (g k) (x k) - adjointJacobian (g k) xb) (gradient f barY)
    let v := (gradient (h k) xb - gradient (globalNonCompObj h) xb) +
      (adjointJacobian (g k) xb - adjointJacobian (globalInnerObj g) xb) (gradient f barY)
    rw [show expectedLocalGrad (h k) f (g k) (x k) barY - ref = u + v by
      rw [expectedLocalGrad_def]; dsimp only [ref, u, v]; simp only [sub_apply]; abel]
    have hw_uv := norm_add_sq_le_weighted u v hw
    obtain ⟨ha1, ha2⟩ := lip_grad_adj_sq hLip k (x k) xb barY
    have ha := norm_add_sq_le_two_mul (gradient (h k) (x k) - gradient (h k) xb)
      ((adjointJacobian (g k) (x k) - adjointJacobian (g k) xb) (gradient f barY))
    have hu_le : ‖u‖ ^ 2 ≤ (2 * L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2) * ‖x k - xb‖ ^ 2 := by
      dsimp only [u]; linarith
    have hb := norm_add_sq_le_two_mul (gradient (h k) xb - gradient (globalNonCompObj h) xb)
      ((adjointJacobian (g k) xb - adjointJacobian (globalInnerObj g) xb) (gradient f barY))
    have hop2 := (ContinuousLinearMap.le_opNorm
      (adjointJacobian (g k) xb - adjointJacobian (globalInnerObj g) xb) (gradient f barY)).trans
      (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
    have hb2 : ‖(adjointJacobian (g k) xb - adjointJacobian (globalInnerObj g) xb)
        (gradient f barY)‖ ^ 2 ≤ B_f ^ 2 * Δ_g ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hop2 2,
        mul_pow ‖adjointJacobian (g k) xb - adjointJacobian (globalInnerObj g) xb‖ B_f 2,
        hHet.hetero_g k xb, sq_nonneg B_f]
    have hv_le : ‖v‖ ^ 2 ≤ 2 * Δ_h ^ 2 + 2 * B_f ^ 2 * Δ_g ^ 2 := by
      dsimp only [v]; linarith [hHet.hetero_h k xb]
    linarith [mul_le_mul_of_nonneg_left hu_le hc₁, mul_le_mul_of_nonneg_left hv_le hc₂]
  refine (sum_norm_sub_clientAverage_sq_le_sub_const _ ref).trans
    ((Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq ?_)
  dsimp only [xb]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- Tightened client-summed Term XII bound using $(a + b)^2 \le 3 a^2 + \frac{3}{2} b^2$. -/
theorem sum_termXII_tight (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ∑ k : Fin K, ‖expectedLocalGrad (h k) f (g k) (x k) barY -
      clientAverage (fun m ↦ expectedLocalGrad (h m) f (g m) (x m) barY)‖ ^ 2 ≤
      (6 * L_h ^ 2 + 6 * B_f ^ 2 * L_g ^ 2) * (∑ k, ‖x k - clientAverage x‖ ^ 2) +
        (K : ℝ) * (3 * Δ_h ^ 2 + 3 * B_f ^ 2 * Δ_g ^ 2) :=
  (sum_termXII_aux (c₁ := 3) (c₂ := 3 / 2) hLip hHet (by norm_num) (by norm_num)
    (fun a b ↦ by linarith [sq_nonneg (2 * a - b)]) x barY).trans_eq (by ring)
/-- Tightened client-summed Term XII bound with symmetric $(2, 2)$ weights. -/
theorem sum_termXII_even (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (x : Fin K → ℝ^d) (barY : ℝ^d_g) :
    ∑ k : Fin K, ‖expectedLocalGrad (h k) f (g k) (x k) barY -
      clientAverage (fun m ↦ expectedLocalGrad (h m) f (g m) (x m) barY)‖ ^ 2 ≤
      (4 * L_h ^ 2 + 4 * B_f ^ 2 * L_g ^ 2) * (∑ k, ‖x k - clientAverage x‖ ^ 2) +
        (K : ℝ) * (4 * Δ_h ^ 2 + 4 * B_f ^ 2 * Δ_g ^ 2) :=
  (sum_termXII_aux (c₁ := 2) (c₂ := 2) hLip hHet (by norm_num) (by norm_num)
    (fun a b ↦ by linarith [sq_nonneg (a - b)]) x barY).trans_eq (by ring)
end Pointwise
/-- Block offset $t - \lfloor t / I \rfloor I$ is at most $I - 1$ for $I > 0$. -/
theorem sub_div_mul_le_pred {I : ℕ} (hI : 0 < I) (t : ℕ) :
    ((t - (t / I) * I : ℕ) : ℝ) ≤ (I : ℝ) - 1 := by
  have h1 : t % I + (t / I) * I = t := by rw [mul_comm]; exact Nat.mod_add_div t I
  have hcast : ((t - (t / I) * I : ℕ) : ℝ) ≤ ((I - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by have := Nat.mod_lt t hI; omega)
  rwa [Nat.cast_sub hI, Nat.cast_one] at hcast

/-! ## Section 2: Measure-Theoretic Bounds on `fedDROHistMeasure` (Lemmas G.3, G.4, G.5) -/

section FedDROProcess
variable {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} {f : ℝ^d_g → ℝ}
  {gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g}
  {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)} {η β : ℕ → ℝ} {I : ℕ}
  {x₀ : ℝ^d} {y₀ : ℝ^d_g} [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
  {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
  [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)]
  {h : Fin K → ℝ^d → ℝ} {g : Fin K → ℝ^d → ℝ^d_g} {L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g : ℝ}
local notation "H_" => FedDROHistSpace K b_h b_g Ω_h Ω_g
local notation "S_" => FedDROStepSpace K b_h b_g Ω_h Ω_g
local notation "X_" =>
  fedDROX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "bX_" =>
  fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "bY_" =>
  fedDROBarY (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "gS_" =>
  fedDROGradPhiStoch (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "μH_" => fedDROHistMeasure b_h b_g μ_h μ_g
local notation "μS_" => fedDROStepMeasure b_h b_g μ_h μ_g
local notation "gC_" =>
  fedDROGradPhiCond (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ h g
local notation "LΦ_" => phiSmoothConst L_h B_f L_g B_g L_f
local notation "D_" t:max => (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖X_ t ω k - bX_ t ω‖ ^ 2 ∂(μH_ t)
local notation "DSum_" t:max => ∑ k : Fin K, ∫ ω, ‖X_ t ω k - bX_ t ω‖ ^ 2 ∂(μH_ t)
local notation "YErr_" t:max => ∫ ω, ‖bY_ t ω - clientAverage (fun k ↦ g k (X_ t ω k))‖ ^ 2 ∂(μH_ t)
local notation "CAvg_" t:max => ∫ ω, ‖clientAverage (gC_ t ω)‖ ^ 2 ∂(μH_ t)
local notation "GPhi_" t:max => ∫ ω, ‖gradient (fedCompositeObj h f g) (bX_ t ω)‖ ^ 2 ∂(μH_ t)
local notation "ΦDiff_" t:max => (∫ ω', fedCompositeObj h f g (bX_ (t + 1) ω') ∂(μH_ (t + 1))) -
  (∫ ω, fedCompositeObj h f g (bX_ t ω) ∂(μH_ t))
local notation "Var1_" => σ_h ^ 2 / (b_h : ℝ) + B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)
local notation "Het1_" => Δ_h ^ 2 + B_f ^ 2 * Δ_g ^ 2
local notation "Ico_" t:max => Finset.Ico ((t / I) * I) t
local notation "rem_" t:max => ((t - (t / I) * I : ℕ) : ℝ)
local notation "cβ_" t:max => (1 - β (t + 1)) ^ 2
local notation "Kbg_" => (b_g : ℝ) * (K : ℝ)
local notation "Kbg2_" => (b_g : ℝ) * (K : ℝ) ^ 2
local notation "Kbh_" => (b_h : ℝ) * (K : ℝ)
local notation "pSh_" t:max => 2 * (η t) ^ 2 * LΦ_ * σ_h ^ 2 / ((K : ℝ) * (b_h : ℝ))
local notation "pSg_" t:max => 2 * (η t) ^ 2 * LΦ_ * B_f ^ 2 * σ_g ^ 2 / ((K : ℝ) * (b_g : ℝ))
local notation "yCAvg_" t:max => 8 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 / Kbg_ * (CAvg_ t)
local notation "ySh_" t:max => 4 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * σ_h ^ 2 / Kbh_
local notation "ySg_" t:max =>
  (2 * (β (t + 1)) ^ 2 + 4 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * B_f ^ 2) * σ_g ^ 2 / Kbg_
local notation "yDh_" t:max => 48 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * Δ_h ^ 2 / Kbg_
local notation "yDg_" t:max => 48 * (η t) ^ 2 * (cβ_ t) * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2 / Kbg_
local notation "smX_" => stronglyMeasurable_fedDROX (b_h := b_h) (b_g := b_g) (η := η) (β := β)
  (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "smGS_" => stronglyMeasurable_fedDROGradPhiStoch (b_h := b_h) (b_g := b_g) (η := η)
  (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "smGC_" => stronglyMeasurable_fedDROGradPhiCond (b_h := b_h) (b_g := b_g) (η := η)
  (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "intGS2_" => integrable_norm_gradPhiStoch_sq (b_h := b_h) (b_g := b_g) (η := η)
  (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "intGC2_" => integrable_norm_gradPhiCond_sq (b_h := b_h) (b_g := b_g) (η := η)
  (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "intCAvg2_" => integrable_norm_gradPhiCond_avg_sq (b_h := b_h) (b_g := b_g) (η := η)
  (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "intDr2_" => integrable_norm_drift_sq (b_h := b_h) (b_g := b_g) (η := η) (β := β)
  (I := I) (x₀ := x₀) (y₀ := y₀)

private lemma integral_sq_add_hist_orth (t : ℕ) {δ : H_ (t + 1) → ℝ^d} {u : H_ t → ℝ^d}
    (hmδ : StronglyMeasurable δ) (hmu : StronglyMeasurable u)
    (hiδ : Integrable (fun ω' ↦ ‖δ ω'‖ ^ 2) (μH_ (t + 1)))
    (hiu : Integrable (fun ω ↦ ‖u ω‖ ^ 2) (μH_ t))
    (hs_int : ∀ ω, Integrable (fun s : S_ ↦ δ (ω, s)) μS_)
    (hs0 : ∀ ω, (∫ s : S_, δ (ω, s) ∂μS_) = 0) :
    (∫ ω', ‖δ ω' + u ω'.1‖ ^ 2 ∂(μH_ (t + 1))) =
      (∫ ω', ‖δ ω'‖ ^ 2 ∂(μH_ (t + 1))) + ∫ ω, ‖u ω‖ ^ 2 ∂(μH_ t) := by
  have hiup : Integrable (fun ω' : H_ (t + 1) ↦ ‖u ω'.1‖ ^ 2) (μH_ (t + 1)) := by
    rw [fedDROHistMeasure_succ]; exact hiu.comp_fst _
  have hint : Integrable (fun ω' : H_ (t + 1) ↦ inner ℝ (u ω'.1) (δ ω')) (μH_ (t + 1)) :=
    integrable_inner_of_sq (hmu.comp_measurable measurable_fst) hmδ hiup hiδ
  have hci : Integrable (fun ω' : H_ (t + 1) ↦ 2 * inner ℝ (u ω'.1) (δ ω')) (μH_ (t + 1)) :=
    hint.const_mul 2
  have h1 : Integrable (fun ω' : H_ (t + 1) ↦ ‖u ω'.1‖ ^ 2 + 2 * inner ℝ (u ω'.1) (δ ω'))
      (μH_ (t + 1)) := hiup.add hci
  have hcross : (∫ ω', inner ℝ (u ω'.1) (δ ω') ∂(μH_ (t + 1))) = 0 := by
    have hint' : Integrable (fun z : H_ t × S_ ↦ inner ℝ (u z.1) (δ z)) ((μH_ t).prod μS_) := by
      simpa only [fedDROHistMeasure_succ] using hint
    change (∫ z : H_ t × S_, inner ℝ (u z.1) (δ z) ∂((μH_ t).prod μS_)) = 0
    rw [integral_prod _ hint']
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcomm := (innerSL ℝ (u ω)).integral_comp_comm (hs_int ω)
    dsimp only [innerSL_apply_apply] at hcomm
    change (∫ s : S_, inner ℝ (u ω) (δ (ω, s)) ∂μS_) = 0; rw [hcomm, hs0 ω, inner_zero_right]
  simp_rw [show ∀ ω' : H_ (t + 1), ‖δ ω' + u ω'.1‖ ^ 2 = ‖u ω'.1 + δ ω'‖ ^ 2 from
    fun _ ↦ by rw [add_comm], norm_add_sq_real]
  rw [integral_add h1 hiδ, integral_add hiup hci, integral_const_mul, hcross, mul_zero, add_zero,
    fedDROHistMeasure_succ, integral_fun_fst (fun ω ↦ ‖u ω‖ ^ 2), probReal_univ, one_smul,
    ← fedDROHistMeasure_succ, add_comm]
private lemma gradPhiStoch_sub_cond_step
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ) (ω : H_ t) (k : Fin K) :
    Integrable (fun s : S_ ↦ gS_ t (ω, s) k - gC_ t ω k) μS_ ∧
      (∫ s : S_, (gS_ t (ω, s) k - gC_ t ω k) ∂μS_) = 0 := by
  have hIH : ∀ i, Integrable (fun s : S_ ↦ gradHStoch k (X_ t ω k) (s.1.1 k i)) μS_ := fun i ↦
    integrable_fedDROStepMeasure_h k i (hVar.integrable_gradHStoch k (X_ t ω k))
  have hIG : ∀ j, Integrable (fun s : S_ ↦ adjJacGStoch k (X_ t ω k) (s.1.2 k j)
      (gradient f (bY_ t ω))) μS_ := fun j ↦ integrable_fedDROStepMeasure_g k j
    ((ContinuousLinearMap.apply ℝ _ (gradient f (bY_ t ω))).integrable_comp
      (hVar.integrable_adjJacGStoch k (X_ t ω k)))
  have hI1 : Integrable (fun s : S_ ↦ (b_h : ℝ)⁻¹ • ∑ i, gradHStoch k (X_ t ω k) (s.1.1 k i)) μS_ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hIH i).smul (b_h : ℝ)⁻¹
  have hI2 : Integrable (fun s : S_ ↦ (b_g : ℝ)⁻¹ •
      ∑ j, adjJacGStoch k (X_ t ω k) (s.1.2 k j) (gradient f (bY_ t ω))) μS_ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hIG j).smul (b_g : ℝ)⁻¹
  have hIS : Integrable (fun s : S_ ↦ gS_ t (ω, s) k) μS_ := by
    simp_rw [fedDROGradPhiStoch_def, localStochGrad_def, clientAverage_def]; exact hI1.add hI2
  refine ⟨hIS.sub (integrable_const _), ?_⟩
  rw [integral_sub hIS (integrable_const _), integral_const, probReal_univ, one_smul]
  simp_rw [fedDROGradPhiStoch_def, localStochGrad_def, fedDROGradPhiCond_def, expectedLocalGrad_def,
    clientAverage_def]
  rw [integral_add hI1 hI2, integral_smul, integral_smul,
    integral_finsetSum Finset.univ fun i _ ↦ hIH i, integral_finsetSum Finset.univ fun j _ ↦ hIG j]
  have hEh : ∀ i, (∫ s : S_, gradHStoch k (X_ t ω k) (s.1.1 k i) ∂μS_) =
      gradient (h k) (X_ t ω k) := fun i ↦ (integral_fedDROStepMeasure_h (b_g := b_g) (μ_g := μ_g)
    k i (hVar.meas_grad_h k (X_ t ω k))).trans (hVar.unbiased_grad_h k _)
  have hEg : ∀ j, (∫ s : S_, adjJacGStoch k (X_ t ω k) (s.1.2 k j) (gradient f (bY_ t ω)) ∂μS_) =
      adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω)) := fun j ↦
    (integral_fedDROStepMeasure_g (b_h := b_h) (μ_h := μ_h) k j
      ((ContinuousLinearMap.apply ℝ _ (gradient f (bY_ t ω))).continuous.comp_stronglyMeasurable
        (hVar.meas_adjJac_g k (X_ t ω k)))).trans (hVar.unbiased_comp k _ _)
  simp_rw [hEh, hEg]; have h1 := clientAverage_const hb_h (gradient (h k) (X_ t ω k))
  have h2 := clientAverage_const hb_g (adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω)))
  rw [clientAverage_def] at h1 h2; rw [h1, h2, sub_self]

section DescentPhi
variable (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
  (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
include hSLip hVar
private lemma integral_norm_gradPhiStoch_sq_le_two (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ)
    (k : Fin K) : (∫ ω', ‖gS_ t ω' k‖ ^ 2 ∂(μH_ (t + 1))) ≤
      2 * Var1_ + 2 * ∫ ω, ‖gC_ t ω k‖ ^ 2 ∂(μH_ t) := by
  have hiC' : Integrable (fun ω' : H_ (t + 1) ↦ ‖gC_ t ω'.1 k‖ ^ 2) (μH_ (t + 1)) := by
    rw [fedDROHistMeasure_succ]; exact (intGC2_ hSLip hVar t k).comp_fst _
  have hm := int_le_lin₂ (a₁ := 2) (a₂ := 2) (intGS2_ hSLip hVar t k)
    (integrable_norm_sub_sq (smGS_ hSLip hVar t k)
      ((smGC_ hSLip hVar t k).comp_measurable measurable_fst) (intGS2_ hSLip hVar t k) hiC') hiC'
    fun ω' ↦ by
      simpa only [Function.comp_apply, sub_add_cancel, mul_add] using
        norm_add_sq_le_two_mul (gS_ t ω' k - gC_ t ω'.1 k) (gC_ t ω'.1 k)
  rw [show (∫ ω', ‖gC_ t ω'.1 k‖ ^ 2 ∂(μH_ (t + 1))) = ∫ ω, ‖gC_ t ω k‖ ^ 2 ∂(μH_ t) by
    rw [fedDROHistMeasure_succ, integral_fun_fst (fun ω ↦ ‖gC_ t ω k‖ ^ 2), probReal_univ,
      one_smul]] at hm
  exact hm.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (integral_norm_gradPhiStoch_sub_cond_sq_le_one (b_h := b_h) (b_g := b_g) (η := η) (β := β)
      (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hb_h hb_g t k) zero_le_two) _)
private lemma descent_phi_aux (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) {c₁ c₂ : ℝ}
    (htermI : ∀ (x : Fin K → ℝ^d) (barY : ℝ^d_g),
      ‖gradient (fedCompositeObj h f g) (clientAverage x) -
        clientAverage (fun k ↦ expectedLocalGrad (h k) f (g k) (x k) barY)‖ ^ 2 ≤
        (c₁ * L_h ^ 2 + c₂ * B_f ^ 2 * L_g ^ 2) * ((K : ℝ)⁻¹ * ∑ k, ‖x k - clientAverage x‖ ^ 2) +
          4 * B_g ^ 2 * L_f ^ 2 * ‖barY - globalInnerObj g (clientAverage x)‖ ^ 2)
    (t : ℕ) (hη : 0 ≤ η t) : ΦDiff_ t ≤
      -(η t / 2) * (GPhi_ t) - (η t / 2 - (η t) ^ 2 * LΦ_) * (CAvg_ t) +
      η t * ((c₁ / 2) * L_h ^ 2 + (c₂ / 2) * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (D_ t) +
      4 * B_g ^ 2 * L_f ^ 2 * η t * (YErr_ t) + (pSh_ t) + (pSg_ t) := by
  have hLip := hSLip.toLipAssump hVar; have hSPhi := isLipschitzSmoothScalar_fedCompositeObj hK hLip
  have hLpos : 0 < LΦ_ := hSPhi.2.1; have hiCAvgSq := intCAvg2_ hSLip hVar t
  have hmGrad : StronglyMeasurable (fun ω ↦ gradient (fedCompositeObj h f g) (bX_ t ω)) :=
    hSPhi.continuous_gradient.comp_stronglyMeasurable (stronglyMeasurable_fedDROBarX hSLip hVar t)
  have hmCAvg := stronglyMeasurable_clientAverage (smGC_ hSLip hVar t)
  have hmSAvg := stronglyMeasurable_clientAverage (smGS_ hSLip hVar t)
  have hiGradSq := integrable_norm_grad_fedCompositeObj_sq (b_h := b_h) (b_g := b_g) (η := η)
    (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hK t
  have hiSAvgSq := integrable_norm_gradPhiStoch_avg_sq (b_h := b_h) (b_g := b_g) (η := η) (β := β)
    (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar t
  have hiPhiCurr := integrable_fedCompositeObj_barX (b_h := b_h) (b_g := b_g) (η := η) (β := β)
    (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hK (t + 1)
  have hiPhiPrev : Integrable (fun ω' : H_ (t + 1) ↦ fedCompositeObj h f g (bX_ t ω'.1))
      (μH_ (t + 1)) := by
    rw [fedDROHistMeasure_succ]; exact (integrable_fedCompositeObj_barX hSLip hVar hK t).comp_fst _
  have hiInner := integrable_inner_of_sq (hmGrad.comp_measurable measurable_fst) hmSAvg
    (by rw [fedDROHistMeasure_succ]; exact hiGradSq.comp_fst _) hiSAvgSq
  have hstep1 : ΦDiff_ t ≤ -η t * (∫ ω, inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω))
        (clientAverage (gC_ t ω)) ∂(μH_ t)) +
      ((η t) ^ 2 * LΦ_ / 2) * (∫ ω', ‖clientAverage (gS_ t ω')‖ ^ 2 ∂(μH_ (t + 1))) := by
    rw [show (∫ ω, fedCompositeObj h f g (bX_ t ω) ∂(μH_ t)) =
        ∫ ω', fedCompositeObj h f g (bX_ t ω'.1) ∂(μH_ (t + 1)) by
      rw [fedDROHistMeasure_succ, integral_fun_fst (fun ω ↦ fedCompositeObj h f g (bX_ t ω)),
        probReal_univ, one_smul], ← integral_sub hiPhiCurr hiPhiPrev,
      ← integral_inner_grad_gradPhiStoch_eq_cond hSLip hVar hK hb_h hb_g t]
    exact int_le_lin₂ (hiPhiCurr.sub hiPhiPrev) hiInner hiSAvgSq fun ω' ↦ by
      have h1 := hSPhi.sub_le_inner_gradient_add_half_mul_norm_sq (bX_ t ω'.1) (bX_ (t + 1) ω')
      rw [show bX_ (t + 1) ω' - bX_ t ω'.1 = -(η t • clientAverage (gS_ t ω')) by
        rw [fedDROBarX_succ hK t ω', sub_sub_cancel_left], inner_neg_right, real_inner_smul_right,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
      exact h1.trans_eq (by ring)
  have hInnerEq : -η t * (∫ ω, inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω))
        (clientAverage (gC_ t ω)) ∂(μH_ t)) = -(η t / 2) * (GPhi_ t) - (η t / 2) * (CAvg_ t) +
      (η t / 2) * (∫ ω, ‖gradient (fedCompositeObj h f g) (bX_ t ω) -
        clientAverage (gC_ t ω)‖ ^ 2 ∂(μH_ t)) := by
    rw [show -η t * (∫ ω, inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω))
        (clientAverage (gC_ t ω)) ∂(μH_ t)) = -(η t / 2) * (2 * ∫ ω,
          inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω)) (clientAverage (gC_ t ω)) ∂(μH_ t))
      by ring, two_mul_integral_inner_eq hmGrad hmCAvg hiGradSq hiCAvgSq]; ring
  have hiCPull : Integrable (fun ω' : H_ (t + 1) ↦ ‖clientAverage (gC_ t ω'.1)‖ ^ 2)
      (μH_ (t + 1)) := by rw [fedDROHistMeasure_succ]; exact hiCAvgSq.comp_fst _
  have hStochSq : (∫ ω', ‖clientAverage (gS_ t ω')‖ ^ 2 ∂(μH_ (t + 1))) ≤ 2 * (CAvg_ t) +
      2 * (∫ ω', ‖clientAverage (gS_ t ω') - clientAverage (gC_ t ω'.1)‖ ^ 2 ∂(μH_ (t + 1))) := by
    have hle := integral_norm_add_sq_le (u := fun ω' : H_ (t + 1) ↦ clientAverage (gC_ t ω'.1))
      (v := fun ω' : H_ (t + 1) ↦ clientAverage (gS_ t ω') - clientAverage (gC_ t ω'.1))
      (hmCAvg.comp_measurable measurable_fst) (hmSAvg.sub (hmCAvg.comp_measurable measurable_fst))
      hiCPull (integrable_norm_sub_sq hmSAvg (hmCAvg.comp_measurable measurable_fst) hiSAvgSq
        hiCPull)
    simp_rw [add_sub_cancel] at hle
    rwa [fedDROHistMeasure_succ, integral_fun_fst (fun ω ↦ ‖clientAverage (gC_ t ω)‖ ^ 2),
      probReal_univ, one_smul, ← fedDROHistMeasure_succ] at hle
  have hTermI : (∫ ω, ‖gradient (fedCompositeObj h f g) (bX_ t ω) -
        clientAverage (gC_ t ω)‖ ^ 2 ∂(μH_ t)) ≤
      (c₁ * L_h ^ 2 + c₂ * B_f ^ 2 * L_g ^ 2 + 8 * B_g ^ 4 * L_f ^ 2) * (D_ t) +
        8 * B_g ^ 2 * L_f ^ 2 * (YErr_ t) := by
    have hm := int_le_lin₂ (a₁ := c₁ * L_h ^ 2 + c₂ * B_f ^ 2 * L_g ^ 2 + 8 * B_g ^ 4 * L_f ^ 2)
      (a₂ := 8 * B_g ^ 2 * L_f ^ 2) (integrable_norm_sub_sq hmGrad hmCAvg hiGradSq hiCAvgSq)
      ((integrable_finsetSum Finset.univ fun k _ ↦ intDr2_ hSLip hVar t k).const_mul (K : ℝ)⁻¹)
      (integrable_norm_tracking_sq hSLip hVar t) fun ω ↦ by
        have hI := htermI (X_ t ω) (bY_ t ω)
        have hIII := mul_le_mul_of_nonneg_left
          (termIII_pointwise_bound g hLip.lip_g (X_ t ω) (bY_ t ω))
          (by positivity : 0 ≤ 4 * B_g ^ 2 * L_f ^ 2)
        rw [show (fun k ↦ expectedLocalGrad (h k) f (g k) (X_ t ω k) (bY_ t ω)) = gC_ t ω from
          funext fun k ↦ (fedDROGradPhiCond_def t ω k).symm] at hI
        simp_rw [← fedDROBarX_def] at hI hIII; linarith
    rwa [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ intDr2_ hSLip hVar t k] at hm
  have hII := integral_norm_avg_gradPhiStoch_sub_cond_sq_le (b_h := b_h) (b_g := b_g) (η := η)
    (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hK hb_h hb_g t
  rw [hInnerEq] at hstep1
  refine (hstep1.trans (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left hTermI (by positivity : 0 ≤ η t / 2)) _)
    (mul_le_mul_of_nonneg_left (hStochSq.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hII zero_le_two) _))
      (by positivity : 0 ≤ (η t) ^ 2 * LΦ_ / 2)))).trans_eq (by ring)
/-- Repaired one-step function-value descent bound (Lemma G.3) for general $B_g > 0$. -/
theorem descent_phi_repaired (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ)
    (hη : 0 ≤ η t) : ΦDiff_ t ≤
      -(η t / 2) * (GPhi_ t) - (η t / 2 - (η t) ^ 2 * LΦ_) * (CAvg_ t) +
      η t * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (D_ t) +
      4 * B_g ^ 2 * L_f ^ 2 * η t * (YErr_ t) + (pSh_ t) + (pSg_ t) :=
  (descent_phi_aux hSLip hVar hK hb_h hb_g (c₁ := 2) (c₂ := 4)
    (termI_pointwise_bound hK (hSLip.toLipAssump hVar)) t hη).trans_eq (by ring)
/-- Verbatim Lemma G.3 bound with coefficient $4 B_g^4 L_f^2 \eta^t$ whenever $1 \le B_g$. -/
theorem descent_phi_of_one_le_bg (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hBg1 : 1 ≤ B_g)
    (t : ℕ) (hη : 0 ≤ η t) : ΦDiff_ t ≤
      -(η t / 2) * (GPhi_ t) - (η t / 2 - (η t) ^ 2 * LΦ_) * (CAvg_ t) +
      η t * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (D_ t) +
      4 * B_g ^ 4 * L_f ^ 2 * η t * (YErr_ t) + (pSh_ t) + (pSg_ t) := by
  refine (descent_phi_repaired hSLip hVar hK hb_h hb_g t hη).trans
    (add_le_add_left (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun _ ↦ sq_nonneg _)) _) _) _)
  have : B_g ^ 2 ≤ B_g ^ 4 := by nlinarith [sq_nonneg (B_g - 1), hBg1]
  have : 0 ≤ 4 * L_f ^ 2 * η t := by positivity
  nlinarith
/-- Tightened one-step function-value descent bound using `termI_pointwise_bound_tight`. -/
theorem descent_phi_repaired_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ)
    (hη : 0 ≤ η t) : ΦDiff_ t ≤
      -(η t / 2) * (GPhi_ t) - (η t / 2 - (η t) ^ 2 * LΦ_) * (CAvg_ t) +
      η t * (6 * L_h ^ 2 + (3 / 4) * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (D_ t) +
      4 * B_g ^ 2 * L_f ^ 2 * η t * (YErr_ t) + (pSh_ t) + (pSg_ t) :=
  (descent_phi_aux hSLip hVar hK hb_h hb_g (c₁ := 12) (c₂ := 3 / 2)
    (termI_pointwise_bound_tight hK (hSLip.toLipAssump hVar)) t hη).trans_eq (by ring)
end DescentPhi

section DriftAndTracking
variable (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
  (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
  (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
include hSLip hVar hHet
/-- Tightened client-averaged Term VI bound on `fedDROHistMeasure`. -/
theorem sum_termVI_bound_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (ℓ : ℕ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
      (∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1))) ≤
    (18 * L_h ^ 2 + 18 * B_f ^ 2 * L_g ^ 2) * (D_ ℓ) + (3 / 2) * Var1_ + (9 / 2) * Het1_ := by
  have := isProbabilityMeasure_fedDROHistMeasure b_h b_g μ_h μ_g ℓ
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK; have hLip := hSLip.toLipAssump hVar
  have hst := fun ω m ↦ gradPhiStoch_sub_cond_step (f := f) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) hVar hb_h hb_g ℓ ω m
  let δ : Fin K → H_ (ℓ + 1) → ℝ^d := fun k ω' ↦ gS_ ℓ ω' k - gC_ ℓ ω'.1 k
  let δc : Fin K → H_ (ℓ + 1) → ℝ^d := fun k ω' ↦ δ k ω' - clientAverage (fun m ↦ δ m ω')
  let uc : Fin K → H_ ℓ → ℝ^d := fun k ω ↦ gC_ ℓ ω k - clientAverage (gC_ ℓ ω)
  have hmδ : ∀ k, StronglyMeasurable (δ k) := fun k ↦
    (smGS_ hSLip hVar ℓ k).sub ((smGC_ hSLip hVar ℓ k).comp_measurable measurable_fst)
  have hiδ : ∀ k, Integrable (fun ω' ↦ ‖δ k ω'‖ ^ 2) (μH_ (ℓ + 1)) := fun k ↦
    integrable_norm_sub_sq (smGS_ hSLip hVar ℓ k)
      ((smGC_ hSLip hVar ℓ k).comp_measurable measurable_fst) (intGS2_ hSLip hVar ℓ k)
      (by rw [fedDROHistMeasure_succ]; exact (intGC2_ hSLip hVar ℓ k).comp_fst _)
  have hiδc : ∀ k, Integrable (fun ω' ↦ ‖δc k ω'‖ ^ 2) (μH_ (ℓ + 1)) := fun k ↦
    integrable_norm_sub_sq (hmδ k) (stronglyMeasurable_clientAverage hmδ) (hiδ k)
      (integrable_norm_clientAverage_sq hmδ hiδ)
  have hiuc : ∀ k, Integrable (fun ω ↦ ‖uc k ω‖ ^ 2) (μH_ ℓ) := fun k ↦
    integrable_norm_sub_sq (smGC_ hSLip hVar ℓ k)
      (stronglyMeasurable_clientAverage (smGC_ hSLip hVar ℓ)) (intGC2_ hSLip hVar ℓ k)
      (intCAvg2_ hSLip hVar ℓ)
  have horth : ∀ k, (∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1))) =
      (∫ ω', ‖δc k ω'‖ ^ 2 ∂(μH_ (ℓ + 1))) + ∫ ω, ‖uc k ω‖ ^ 2 ∂(μH_ ℓ) := fun k ↦ by
    simp_rw [show ∀ ω', gS_ ℓ ω' k - clientAverage (gS_ ℓ ω') = δc k ω' + uc k ω'.1 from fun ω' ↦ by
      dsimp only [δc, uc, δ]; rw [clientAverage_sub]; abel]
    have hIAvg : ∀ ω, Integrable (fun s : S_ ↦ (K : ℝ)⁻¹ •
        ∑ m : Fin K, (gS_ ℓ (ω, s) m - gC_ ℓ ω m)) μS_ := fun ω ↦
      (integrable_finsetSum Finset.univ fun m _ ↦ (hst ω m).1).smul (K : ℝ)⁻¹
    exact integral_sq_add_hist_orth ℓ ((hmδ k).sub (stronglyMeasurable_clientAverage hmδ))
      ((smGC_ hSLip hVar ℓ k).sub (stronglyMeasurable_clientAverage (smGC_ hSLip hVar ℓ)))
      (hiδc k) (hiuc k)
      (fun ω ↦ by dsimp only [δc, δ]; simp_rw [clientAverage_def]; exact (hst ω k).1.sub (hIAvg ω))
      fun ω ↦ by
        dsimp only [δc, δ]; simp_rw [clientAverage_def]
        rw [integral_sub (hst ω k).1 (hIAvg ω), (hst ω k).2, integral_smul,
          integral_finsetSum Finset.univ fun m _ ↦ (hst ω m).1]; simp [(hst ω _).2]
  have hFluct : ∑ k, (∫ ω', ‖δc k ω'‖ ^ 2 ∂(μH_ (ℓ + 1))) ≤ (K : ℝ) * Var1_ := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hiδc k]
    refine (integral_mono (integrable_finsetSum Finset.univ fun k _ ↦ hiδc k)
      (integrable_finsetSum Finset.univ fun k _ ↦ hiδ k)
      fun ω' ↦ sum_norm_sub_clientAverage_sq_le (fun k ↦ δ k ω')).trans ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hiδ k]
    exact (Finset.sum_le_sum fun k _ ↦ integral_norm_gradPhiStoch_sub_cond_sq_le_one
      (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
      hSLip hVar hb_h hb_g ℓ k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hCond : ∑ k, (∫ ω, ‖uc k ω‖ ^ 2 ∂(μH_ ℓ)) ≤
      (6 * L_h ^ 2 + 6 * B_f ^ 2 * L_g ^ 2) * (DSum_ ℓ) +
        (K : ℝ) * (3 * Δ_h ^ 2 + 3 * B_f ^ 2 * Δ_g ^ 2) := by
    have hm := int_le_lin₂_const (a₁ := 6 * L_h ^ 2 + 6 * B_f ^ 2 * L_g ^ 2) (a₂ := 0)
      (c := (K : ℝ) * (3 * Δ_h ^ 2 + 3 * B_f ^ 2 * Δ_g ^ 2))
      (integrable_finsetSum Finset.univ fun k _ ↦ hiuc k)
      (integrable_finsetSum Finset.univ fun k _ ↦ intDr2_ hSLip hVar ℓ k)
      (integrable_const 0) fun ω ↦ by
        have h3 := sum_termXII_tight hLip hHet (X_ ℓ ω) (bY_ ℓ ω)
        rw [show (fun m ↦ expectedLocalGrad (h m) f (g m) (X_ ℓ ω m) (bY_ ℓ ω)) = gC_ ℓ ω from
          funext fun m ↦ (fedDROGradPhiCond_def ℓ ω m).symm] at h3
        simp_rw [← fedDROGradPhiCond_def, ← fedDROBarX_def] at h3; dsimp only [uc]; linarith
    rwa [integral_finsetSum Finset.univ fun k _ ↦ hiuc k,
      integral_finsetSum Finset.univ fun k _ ↦ intDr2_ hSLip hVar ℓ k, zero_mul, add_zero] at hm
  have hBase : (K : ℝ)⁻¹ * ∑ k, (∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1))) ≤
      (6 * L_h ^ 2 + 6 * B_f ^ 2 * L_g ^ 2) * (D_ ℓ) + Var1_ +
        (3 * Δ_h ^ 2 + 3 * B_f ^ 2 * Δ_g ^ 2) := by
    simp_rw [horth, Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add hFluct hCond)
      (inv_nonneg.mpr hKpos.le)).trans_eq (by field_simp [hKpos.ne']; ring)
  exact relax3 hBase (mul_nonneg (inv_nonneg.mpr hKpos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    (by nlinarith [sq_nonneg L_h, mul_nonneg (sq_nonneg B_f) (sq_nonneg L_g)])
    (by have : 0 ≤ Var1_ := by positivity
        linarith)
    (by nlinarith [sq_nonneg Δ_h, mul_nonneg (sq_nonneg B_f) (sq_nonneg Δ_g)])
/-- Client-averaged Term VI bound matching Appendix G Lemma G.4. -/
theorem sum_termVI_bound (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (ℓ : ℕ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K,
      (∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1))) ≤
    (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) * (D_ ℓ) +
      (4 * σ_h ^ 2 / (b_h : ℝ) + 4 * B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) +
      (12 * Δ_h ^ 2 + 12 * B_f ^ 2 * Δ_g ^ 2) := by
  refine relax3 (sum_termVI_bound_tight hSLip hVar hHet hK hb_h hb_g ℓ)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    (by nlinarith [sq_nonneg L_h, mul_nonneg (sq_nonneg B_f) (sq_nonneg L_g)]) ?_
    (by nlinarith [sq_nonneg Δ_h, mul_nonneg (sq_nonneg B_f) (sq_nonneg Δ_g)])
  rw [show 4 * σ_h ^ 2 / (b_h : ℝ) + 4 * B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ) =
    4 * (σ_h ^ 2 / (b_h : ℝ)) + 4 * (B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) by ring]
  have : 0 ≤ σ_h ^ 2 / (b_h : ℝ) := by positivity
  have : 0 ≤ B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ) := by positivity
  linarith
omit hHet in
private lemma client_drift_step_sum (hK : 0 < K) (hI : 0 < I) (t : ℕ) :
    D_ t ≤ (rem_ t) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 * ((K : ℝ)⁻¹ * ∑ k,
      ∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hcard : ((Ico_ t).attach.card : ℝ) = rem_ t := by rw [Finset.card_attach, Nat.card_Ico]
  have hint_k : ∀ k : Fin K, (∫ ω, ‖X_ t ω k - bX_ t ω‖ ^ 2 ∂(μH_ t)) ≤
      (rem_ t) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 *
        ∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1)) := fun k ↦ by
    have hpt : ∀ ω : H_ t, ‖X_ t ω k - bX_ t ω‖ ^ 2 ≤
        (rem_ t) * ∑ ℓ ∈ (Ico_ t).attach, (η ℓ.1) ^ 2 *
          ‖gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω) k -
            clientAverage (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω))‖ ^ 2 :=
      fun ω ↦ by
        rw [fedDRODrift_unroll hK hI t ω k, norm_neg]
        have h1 := norm_sum_sq_le_card_mul_sum_norm_sq (Ico_ t).attach (fun ℓ ↦ η ℓ.1 •
          (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω) k -
            clientAverage (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω))))
        rw [hcard] at h1
        refine h1.trans_eq (congrArg ((rem_ t) * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_))
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hiTerm : ∀ ℓ ∈ (Ico_ t).attach, Integrable (fun ω : H_ t ↦ (η ℓ.1) ^ 2 *
        ‖gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω) k -
          clientAverage (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω))‖ ^ 2) (μH_ t) :=
      fun ℓ _ ↦ (integrable_comp_fedDROHistPrefix μ_h μ_g (Finset.mem_Ico.mp ℓ.2).2
        (integrable_norm_gradPhiStoch_sub_avg_sq hSLip hVar ℓ.1 k)).const_mul ((η ℓ.1) ^ 2)
    have hm := integral_mono (intDr2_ hSLip hVar t k)
      ((integrable_finsetSum (Ico_ t).attach hiTerm).const_mul (rem_ t)) hpt
    rw [integral_const_mul, integral_finsetSum (Ico_ t).attach hiTerm] at hm
    refine hm.trans_eq (congrArg ((rem_ t) * ·) ?_)
    rw [show ∑ ℓ ∈ (Ico_ t).attach, (∫ ω : H_ t, (η ℓ.1) ^ 2 *
          ‖gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω) k -
            clientAverage (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω))‖ ^ 2 ∂(μH_ t)) =
        ∑ ℓ ∈ (Ico_ t).attach, (η ℓ.1) ^ 2 *
          ∫ ω', ‖gS_ ℓ.1 ω' k - clientAverage (gS_ ℓ.1 ω')‖ ^ 2 ∂(μH_ (ℓ.1 + 1)) from
      Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [integral_const_mul, integral_comp_fedDROHistPrefix μ_h μ_g (Finset.mem_Ico.mp ℓ.2).2
          (integrable_norm_gradPhiStoch_sub_avg_sq hSLip hVar ℓ.1 k)]]
    exact Finset.sum_attach (Ico_ t) fun ℓ ↦
      (η ℓ) ^ 2 * ∫ ω', ‖gS_ ℓ ω' k - clientAverage (gS_ ℓ ω')‖ ^ 2 ∂(μH_ (ℓ + 1))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hint_k k)
    (inv_nonneg.mpr hKpos.le)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Tightened communication-block client-drift bound retaining $t - \lfloor t / I \rfloor I$. -/
theorem client_drift_bound_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I)
    (t : ℕ) : D_ t ≤
      (rem_ t) * (18 * L_h ^ 2 + 18 * B_f ^ 2 * L_g ^ 2) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 * (D_ ℓ) +
      (rem_ t) * ((3 / 2) * Var1_) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 +
      (rem_ t) * ((9 / 2) * Het1_) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 := by
  refine (client_drift_step_sum hSLip hVar hK hI t).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      (sum_termVI_bound_tight (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I) (x₀ := x₀)
        (y₀ := y₀) hSLip hVar hHet hK hb_h hb_g ℓ) (sq_nonneg _))
    (Nat.cast_nonneg _)).trans_eq ?_)
  simp_rw [fun ℓ : ℕ ↦ (by ring : (η ℓ) ^ 2 * ((18 * L_h ^ 2 + 18 * B_f ^ 2 * L_g ^ 2) * (D_ ℓ) +
        (3 / 2) * Var1_ + (9 / 2) * Het1_) =
      (18 * L_h ^ 2 + 18 * B_f ^ 2 * L_g ^ 2) * ((η ℓ) ^ 2 * (D_ ℓ)) +
        ((3 / 2) * Var1_) * (η ℓ) ^ 2 + ((9 / 2) * Het1_) * (η ℓ) ^ 2),
    Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- Verbatim Appendix G client-drift bound (Lemma G.4) on `fedDROHistMeasure`. -/
theorem client_drift_bound (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I)
    (t : ℕ) : D_ t ≤
      ((I : ℝ) - 1) * (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 * (D_ ℓ) +
      ((I : ℝ) - 1) * (4 * σ_h ^ 2 / (b_h : ℝ) + 4 * B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) *
        ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 +
      ((I : ℝ) - 1) * (12 * Δ_h ^ 2 + 12 * B_f ^ 2 * Δ_g ^ 2) * ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 := by
  have hr := sub_div_mul_le_pred hI t
  refine (client_drift_step_sum hSLip hVar hK hI t).trans ((mul_le_mul hr
    (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      (sum_termVI_bound (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
        hSLip hVar hHet hK hb_h hb_g ℓ) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
    ((Nat.cast_nonneg _).trans hr)).trans_eq ?_)
  simp_rw [fun ℓ : ℕ ↦ (by ring : (η ℓ) ^ 2 * ((24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) * (D_ ℓ) +
        (4 * σ_h ^ 2 / (b_h : ℝ) + 4 * B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) +
        (12 * Δ_h ^ 2 + 12 * B_f ^ 2 * Δ_g ^ 2)) =
      (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) * ((η ℓ) ^ 2 * (D_ ℓ)) +
        (4 * σ_h ^ 2 / (b_h : ℝ) + 4 * B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) * (η ℓ) ^ 2 +
        (12 * Δ_h ^ 2 + 12 * B_f ^ 2 * Δ_g ^ 2) * (η ℓ) ^ 2),
    Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- Single-client Term XI bound matching Appendix G Lemma G.5. -/
theorem termXI_bound (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ) (k : Fin K) :
    (∫ ω', ‖gS_ t ω' k‖ ^ 2 ∂(μH_ (t + 1))) ≤ 4 * (CAvg_ t) +
      (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) * (∫ ω, ‖X_ t ω k - bX_ t ω‖ ^ 2 ∂(μH_ t)) +
      (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) * (D_ t) +
      2 * (σ_h ^ 2 / (b_h : ℝ)) + 2 * (B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) +
      24 * Δ_h ^ 2 + 24 * B_f ^ 2 * Δ_g ^ 2 := by
  have := isProbabilityMeasure_fedDROHistMeasure b_h b_g μ_h μ_g t
  have hLip := hSLip.toLipAssump hVar
  have hbase := integral_norm_gradPhiStoch_sq_le_two (b_h := b_h) (b_g := b_g) (η := η) (β := β)
    (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hb_h hb_g t k
  have hiAvg : Integrable (fun ω ↦ (K : ℝ)⁻¹ * ∑ m : Fin K, ‖X_ t ω m - bX_ t ω‖ ^ 2) (μH_ t) :=
    (integrable_finsetSum Finset.univ fun m _ ↦ intDr2_ hSLip hVar t m).const_mul (K : ℝ)⁻¹
  have hiSum : Integrable (fun ω ↦ ‖X_ t ω k - bX_ t ω‖ ^ 2 +
      (K : ℝ)⁻¹ * ∑ m : Fin K, ‖X_ t ω m - bX_ t ω‖ ^ 2) (μH_ t) :=
    (intDr2_ hSLip hVar t k).add hiAvg
  have hm := int_le_lin₂_const (a₁ := 2) (a₂ := 12 * L_h ^ 2 + 12 * B_f ^ 2 * L_g ^ 2)
    (c := 12 * Δ_h ^ 2 + 12 * B_f ^ 2 * Δ_g ^ 2) (intGC2_ hSLip hVar t k)
    (intCAvg2_ hSLip hVar t) hiSum fun ω ↦ by
      have hb := norm_add_sq_le_two_mul (gC_ t ω k - clientAverage (gC_ t ω))
        (clientAverage (gC_ t ω))
      rw [sub_add_cancel] at hb; have hXII := termXII_pointwise_bound hLip hHet (X_ t ω) (bY_ t ω) k
      rw [show (fun m ↦ expectedLocalGrad (h m) f (g m) (X_ t ω m) (bY_ t ω)) = gC_ t ω from
        funext fun m ↦ (fedDROGradPhiCond_def t ω m).symm] at hXII
      simp_rw [← fedDROGradPhiCond_def, ← fedDROBarX_def] at hXII; linarith
  rw [integral_add (intDr2_ hSLip hVar t k) hiAvg, integral_const_mul,
    integral_finsetSum Finset.univ fun m _ ↦ intDr2_ hSLip hVar t m] at hm
  exact (hbase.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm zero_le_two) _)).trans_eq
    (by ring)
/-- Tightened client-summed Term XI bound using `sum_termXII_even`. -/
theorem sum_termXI_bound_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ) :
    ∑ k : Fin K, (∫ ω', ‖gS_ t ω' k‖ ^ 2 ∂(μH_ (t + 1))) ≤
      2 * (K : ℝ) * (CAvg_ t) + (8 * L_h ^ 2 + 8 * B_f ^ 2 * L_g ^ 2) * (DSum_ t) +
        2 * (K : ℝ) * Var1_ + (K : ℝ) * (8 * Δ_h ^ 2 + 8 * B_f ^ 2 * Δ_g ^ 2) := by
  have := isProbabilityMeasure_fedDROHistMeasure b_h b_g μ_h μ_g t
  have hLip := hSLip.toLipAssump hVar
  have hsum1 : ∑ k, (∫ ω', ‖gS_ t ω' k‖ ^ 2 ∂(μH_ (t + 1))) ≤
      2 * (K : ℝ) * Var1_ + 2 * ∑ k, ∫ ω, ‖gC_ t ω k‖ ^ 2 ∂(μH_ t) :=
    (Finset.sum_le_sum fun k _ ↦ integral_norm_gradPhiStoch_sq_le_two (b_h := b_h) (b_g := b_g)
      (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hb_h hb_g t k).trans_eq
      (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring)
  have hm := int_le_lin₂_const (a₁ := (K : ℝ)) (a₂ := 4 * L_h ^ 2 + 4 * B_f ^ 2 * L_g ^ 2)
    (c := (K : ℝ) * (4 * Δ_h ^ 2 + 4 * B_f ^ 2 * Δ_g ^ 2))
    (integrable_finsetSum Finset.univ fun k _ ↦ intGC2_ hSLip hVar t k)
    (intCAvg2_ hSLip hVar t)
    (integrable_finsetSum Finset.univ fun k _ ↦ intDr2_ hSLip hVar t k) fun ω ↦ by
      have heq := sum_norm_sub_clientAverage_sq_eq hK (gC_ t ω)
      have hXII := sum_termXII_even hLip hHet (X_ t ω) (bY_ t ω)
      rw [show (fun m ↦ expectedLocalGrad (h m) f (g m) (X_ t ω m) (bY_ t ω)) = gC_ t ω from
        funext fun m ↦ (fedDROGradPhiCond_def t ω m).symm] at hXII
      simp_rw [← fedDROGradPhiCond_def, ← fedDROBarX_def] at hXII; linarith
  rw [integral_finsetSum Finset.univ fun k _ ↦ intGC2_ hSLip hVar t k,
    integral_finsetSum Finset.univ fun k _ ↦ intDr2_ hSLip hVar t k] at hm
  exact (hsum1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm zero_le_two) _)).trans_eq
    (by ring)
private lemma descent_y_aux (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) {cD : ℝ}
    (hcD : 16 ≤ cD) (t : ℕ) :
    YErr_ (t + 1) ≤ (cβ_ t) * (YErr_ t) + (yCAvg_ t) +
      (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg2_ * (DSum_ t) +
      (if (t + 1) % I = 0 then 2 * (cβ_ t) * B_g ^ 2 / Kbg2_ * (DSum_ t) else 0) +
      (ySh_ t) + (ySg_ t) + (yDh_ t) + (yDg_ t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbg_pos : (0 : ℝ) < b_g := Nat.cast_pos.mpr hb_g
  have hstep0 := integral_y_tracking_succ_bound (b_h := b_h) (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hSLip hVar hK hb_g t
  have hiDisp : ∀ k, Integrable (fun ω' : H_ (t + 1) ↦ ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2)
      (μH_ (t + 1)) := fun k ↦
    integrable_norm_sub_sq (smX_ hSLip hVar (t + 1) k)
      ((smX_ hSLip hVar t k).comp_measurable measurable_fst)
      (integrable_norm_fedDROX_sq hSLip hVar (t + 1) k)
      (by rw [fedDROHistMeasure_succ]; exact (integrable_norm_fedDROX_sq hSLip hVar t k).comp_fst _)
  have hDispLe : ∑ k, (∫ ω', ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 ∂(μH_ (t + 1))) ≤
      (η t) ^ 2 * (∑ k, ∫ ω', ‖gS_ t ω' k‖ ^ 2 ∂(μH_ (t + 1))) +
        (if (t + 1) % I = 0 then DSum_ t else 0) := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hiDisp k]; split_ifs with hsync
    · have hiDP : ∀ k, Integrable (fun ω' : H_ (t + 1) ↦ ‖X_ t ω'.1 k - bX_ t ω'.1‖ ^ 2)
          (μH_ (t + 1)) := fun k ↦ by
        rw [fedDROHistMeasure_succ]; exact (intDr2_ hSLip hVar t k).comp_fst _
      have hm := int_le_lin₂ (a₁ := (η t) ^ 2) (a₂ := 1)
        (integrable_finsetSum Finset.univ fun k _ ↦ hiDisp k)
        (integrable_finsetSum Finset.univ fun k _ ↦ intGS2_ hSLip hVar t k)
        (integrable_finsetSum Finset.univ fun k _ ↦ hiDP k) fun ω' ↦ by
          simpa only [one_mul] using sum_norm_fedDROX_succ_sub_sq_le_sync hK t hsync ω'
      rw [one_mul, integral_finsetSum Finset.univ fun k _ ↦ intGS2_ hSLip hVar t k,
        integral_finsetSum Finset.univ fun k _ ↦ hiDP k] at hm
      simpa only [fun k : Fin K ↦ show (∫ ω', ‖X_ t ω'.1 k - bX_ t ω'.1‖ ^ 2 ∂(μH_ (t + 1))) =
          ∫ ω, ‖X_ t ω k - bX_ t ω‖ ^ 2 ∂(μH_ t) by
        rw [fedDROHistMeasure_succ, integral_fun_fst (fun ω ↦ ‖X_ t ω k - bX_ t ω‖ ^ 2),
          probReal_univ, one_smul]] using hm
    · rw [add_zero]; simp_rw [sum_norm_fedDROX_succ_sub_sq_eq_not_sync t hsync]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ intGS2_ hSLip hVar t k]
  have hXI : ∑ k, (∫ ω', ‖gS_ t ω' k‖ ^ 2 ∂(μH_ (t + 1))) ≤
      4 * (K : ℝ) * (CAvg_ t) + ((cD / 2) * L_h ^ 2 + (cD / 2) * B_f ^ 2 * L_g ^ 2) * (DSum_ t) +
        2 * (K : ℝ) * (b_g : ℝ) * Var1_ + (K : ℝ) * (24 * Δ_h ^ 2 + 24 * B_f ^ 2 * Δ_g ^ 2) := by
    have h0 := sum_termXI_bound_tight (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
      (x₀ := x₀) (y₀ := y₀) hSLip hVar hHet hK hb_h hb_g t
    have hv_le := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hb_g : (1 : ℝ) ≤ b_g)
      (by positivity : 0 ≤ 2 * (K : ℝ) * Var1_)
    have hc0 : 0 ≤ (K : ℝ) * (CAvg_ t) :=
      mul_nonneg hKpos.le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hD0 : 0 ≤ (L_h ^ 2 + B_f ^ 2 * L_g ^ 2) * (DSum_ t) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hh0 : 0 ≤ (K : ℝ) * Δ_h ^ 2 := by positivity
    have hg0 : 0 ≤ (K : ℝ) * (B_f ^ 2 * Δ_g ^ 2) := by positivity
    nlinarith
  refine (hstep0.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (hDispLe.trans (add_le_add_left (mul_le_mul_of_nonneg_left hXI (sq_nonneg _)) _))
    (by positivity : 0 ≤ 2 * (cβ_ t) * B_g ^ 2 / Kbg2_)) _)).trans_eq ?_
  split_ifs <;> · field_simp [hKpos.ne', hbg_pos.ne']; ring
/-- Tightened one-step inner-embedding tracking bound valid for all $t \in \mathbb{N}$. -/
theorem descent_y_repaired_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ) :
    YErr_ (t + 1) ≤ (cβ_ t) * (YErr_ t) + (yCAvg_ t) +
      (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (16 * L_h ^ 2 + 16 * B_f ^ 2 * L_g ^ 2) / Kbg2_ * (DSum_ t) +
      (if (t + 1) % I = 0 then 2 * (cβ_ t) * B_g ^ 2 / Kbg2_ * (DSum_ t) else 0) +
      (ySh_ t) + (ySg_ t) + (yDh_ t) + (yDg_ t) :=
  descent_y_aux hSLip hVar hHet hK hb_h hb_g le_rfl t
/-- Sharp repaired Lemma G.5 bound valid for all iterations $t \in \mathbb{N}$. -/
theorem descent_y_repaired (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ) :
    YErr_ (t + 1) ≤ (cβ_ t) * (YErr_ t) + (yCAvg_ t) +
      (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) / Kbg2_ * (DSum_ t) +
      (if (t + 1) % I = 0 then 2 * (cβ_ t) * B_g ^ 2 / Kbg2_ * (DSum_ t) else 0) +
      (ySh_ t) + (ySg_ t) + (yDh_ t) + (yDg_ t) :=
  descent_y_aux hSLip hVar hHet hK hb_h hb_g (by norm_num) t
/-- Verbatim Appendix G Lemma G.5 bound on non-synchronization steps $(t + 1) \bmod I \ne 0$. -/
theorem descent_y_of_not_sync (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ)
    (hns : (t + 1) % I ≠ 0) :
    YErr_ (t + 1) ≤ (cβ_ t) * (YErr_ t) + (yCAvg_ t) +
      (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) / Kbg2_ * (DSum_ t) +
      (ySh_ t) + (ySg_ t) + (yDh_ t) + (yDg_ t) := by
  have hr := descent_y_repaired (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) hSLip hVar hHet hK hb_h hb_g t
  split_ifs at hr with hs
  · exact absurd hs hns
  · rwa [add_zero] at hr
end DriftAndTracking
end FedDROProcess
end Papers.arxiv_2311_12652
