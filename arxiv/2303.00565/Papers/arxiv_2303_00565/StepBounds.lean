module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00565.StochasticStep

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# One-Step Descent Term Bounds for AdaSAM (Lemmas 5–10)

Formalizes the six per-step inner-product and quadratic-increment bounds (`Lemmas 5–10`,
`6-appendix.tex:244-389`) for AdaSAM (`arXiv:2303.00565v1`):

1. **Lemmas 5 and 6 (`lemma:term1`, `lemma:term1-1`)**: `term1_le` and `term1_momentum_le`,
   bounding the delayed adaptive learning-rate mismatch terms against `‖η_{t-1} - η_t‖₁`.
2. **Lemma 7 (`lemma:term2`)**: `term2_le`, bounding the mismatch between true-direction and
   stochastic-direction SAM perturbations.
3. **Lemma 8 (`lemma:term3`)**: `term3_le`, bounding the first-order descent inner product
   along the true-gradient SAM perturbation via conditional expectation freezing.
4. **Lemma 9 (`lemma:term-m`)**: `term_m_le`, bounding the momentum correction inner product
   `𝔼⟪∇f(z_t) - ∇f(x_t), -γ g_t ⊙ η_{t-1}⟫` via Young's inequality and freezing.
5. **Repaired Lemma 10 (`lemma:term4-0`)**: `term4_repaired_le`, proving the sharp quadratic
   bound `(L / 2) 𝔼‖z_{t+1} - z_t‖²` with the corrected perturbation error `L² ρ² / ε`.

## Main declarations

- `Papers.arxiv_2303_00565.term1_le`
- `Papers.arxiv_2303_00565.term1_momentum_le`
- `Papers.arxiv_2303_00565.term2_le`
- `Papers.arxiv_2303_00565.term3_le`
- `Papers.arxiv_2303_00565.term_m_le`
- `Papers.arxiv_2303_00565.term4_repaired_le`

## Source correspondence

- `6-appendix.tex`,  (lines 244–261): `term1_le`.
- `6-appendix.tex`,  (lines 263–278): `term1_momentum_le`.
- `6-appendix.tex`,  (lines 281–302): `term2_le`.
- `6-appendix.tex`,  (lines 304–325): `term3_le`.
- `6-appendix.tex`,  (lines 327–352): `term_m_le`.
- `6-appendix.tex`,  (lines 354–389): `term4_repaired_le`.

## Formalization Notes

- Lemma 10 (`6-appendix.tex`, , lines 354–389) prints `L ρ_t² / ε` instead
  of `L² ρ_t² / ε` (missing one factor of `L` from lines 384–386). We formalize the corrected
  bound `L² ρ² / ε` in `term4_repaired_le`; see `README.md#formalization-notes` and
  `WitnessesAndErrata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00565

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

section DeterministicTermBounds

variable {d b : ℕ} {Ξ Ω : Type*}

private lemma inner_smul_hadamard_le_of_abs_le {c G : ℝ} (hc : 0 ≤ c) (hG0 : 0 ≤ G)
    {a bVec u : EuclideanSpace ℝ (Fin d)} (ha : ∀ j, |a j| ≤ G) (hbVec : ∀ j, |bVec j| ≤ G) :
    ⟪a, c • hadamard bVec u⟫ ≤ c * G ^ 2 * EuclideanSpace.l1Norm u := by
  rw [real_inner_smul_right, inner_eq_sum_mul, EuclideanSpace.l1Norm_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc a j * hadamard bVec u j
      ≤ |a j * (bVec j * u j)| := le_abs_self _
    _ = |a j| * |bVec j| * |u j| := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ G * G * |u j| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (ha j) (hbVec j) (abs_nonneg _) hG0) (abs_nonneg _)
    _ = G ^ 2 * |u j| := by ring

private lemma norm_batchGrad_sub_le {L : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : 0 < b) (hLip : ∀ ξ x y, ‖gradF ξ x - gradF ξ y‖ ≤ L * ‖x - y‖)
    (y : Fin b → Ξ) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖batchGrad gradF y u - batchGrad gradF y v‖ ≤ L * ‖u - v‖ := by
  have hdiff : batchGrad gradF y u - batchGrad gradF y v =
      (b : ℝ)⁻¹ • ∑ ℓ : Fin b, (gradF (y ℓ) u - gradF (y ℓ) v) := by
    simp_rw [batchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b))]
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  calc (b : ℝ)⁻¹ * ‖∑ ℓ : Fin b, (gradF (y ℓ) u - gradF (y ℓ) v)‖
      ≤ (b : ℝ)⁻¹ * ∑ ℓ : Fin b, ‖gradF (y ℓ) u - gradF (y ℓ) v‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg b))
    _ ≤ (b : ℝ)⁻¹ * ∑ _ℓ : Fin b, (L * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hLip (y ℓ) u v)
            (inv_nonneg.mpr (Nat.cast_nonneg b))
    _ = L * ‖u - v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hbpos.ne', one_mul]

/-- Pointwise step-change inner-product bound for the perturbed mini-batch gradient term:
`⟪grad(z_t), γ g_t ⊙ (η_{t-1} - η_t)⟫ ≤ γ G² ‖η_{t-1} - η_t‖₁` for admissible `cfg`, `0 < b`,
`0 ≤ G`, and uniform coordinate bounds `G` on `gradF` and `grad`. -/
theorem term1_le {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hG0 : 0 ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hG_grad : ∀ x j, |grad x j| ≤ G)
    (t : ℕ) (ω : Ω) :
    ⟪grad (auxSeq cfg gradF B x₀ t ω),
        cfg.lr • hadamard
          (batchGrad gradF (B t ω)
            ((adaSAMTraj cfg gradF B x₀ t ω).params +
              samPerturb cfg.rho
                (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)))
          ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
            (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)⟫ ≤
      cfg.lr * G ^ 2 *
        EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) :=
  inner_smul_hadamard_le_of_abs_le hcfg.lr_pos.le hG0
    (hG_grad (auxSeq cfg gradF B x₀ t ω)) (abs_batchGrad_le hb hG (B t ω) _)

/-- Pointwise step-change inner-product bound for the momentum term:
`⟪grad(z_t), (γ β₁ / (1 - β₁)) m_{t-1} ⊙ (η_{t-1} - η_t)⟫ ≤ (γ β₁ / (1 - β₁)) G² ‖η_{t-1} - η_t‖₁`
for admissible `cfg`, `0 < b`, `0 ≤ G`, and uniform coordinate bounds `G` on `gradF` and `grad`. -/
theorem term1_momentum_le {cfg : AdaSAMParams}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hG0 : 0 ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hG_grad : ∀ x j, |grad x j| ≤ G)
    (t : ℕ) (ω : Ω) :
    ⟪grad (auxSeq cfg gradF B x₀ t ω),
        (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
          hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment
            ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
              (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep)⟫ ≤
      (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) * G ^ 2 *
        EuclideanSpace.l1Norm ((adaSAMTraj cfg gradF B x₀ t ω).effStep -
          (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep) :=
  inner_smul_hadamard_le_of_abs_le
    (div_nonneg (mul_nonneg hcfg.lr_pos.le hcfg.beta1_nonneg) hcfg.one_sub_beta1_pos.le)
    hG0 (hG_grad (auxSeq cfg gradF B x₀ t ω))
    (abs_adaSAMTraj_firstMoment_le hcfg hb hG0 hG t ω)

/-- Pointwise SAM perturbation-direction mismatch bound for `mu ≠ 0`, admissible `cfg` with
`cfg.eps ≤ G`, `0 < b`, `0 ≤ L`, uniform coordinate bound `G` on `gradF`, and `L`-Lipschitz
`gradF ξ`. -/
theorem term2_le {cfg : AdaSAMParams} {L G mu : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hL : 0 ≤ L) (hεG : cfg.eps ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hLip : ∀ ξ x y, ‖gradF ξ x - gradF ξ y‖ ≤ L * ‖x - y‖)
    (hmu : mu ≠ 0) (t : ℕ) (ω : Ω) :
    ⟪grad (adaSAMTraj cfg gradF B x₀ t ω).params,
        cfg.lr • hadamard
          (batchGrad gradF (B t ω)
            ((adaSAMTraj cfg gradF B x₀ t ω).params +
              samPerturb cfg.rho (grad (adaSAMTraj cfg gradF B x₀ t ω).params)))
          (adaSAMTraj cfg gradF B x₀ t ω).effStep -
        cfg.lr • hadamard
          (batchGrad gradF (B t ω)
            ((adaSAMTraj cfg gradF B x₀ t ω).params +
              samPerturb cfg.rho
                (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)))
          (adaSAMTraj cfg gradF B x₀ t ω).effStep⟫ ≤
      (cfg.lr / (2 * mu ^ 2)) *
          ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
            (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 +
        2 * mu ^ 2 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
  set x := (adaSAMTraj cfg gradF B x₀ t ω).params
  set η := (adaSAMTraj cfg gradF B x₀ t ω).effStep
  set g₁ := batchGrad gradF (B t ω) (x + samPerturb cfg.rho (grad x))
  set g₂ := batchGrad gradF (B t ω) (x + samPerturb cfg.rho (batchGrad gradF (B t ω) x))
  have hη₀ : ∀ j, 0 ≤ η j := adaSAMTraj_effStep_nonneg hcfg hb hεG hG t ω
  have hηε : ∀ j, η j ≤ cfg.eps⁻¹ := fun j ↦ (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).2
  have hlhs : ⟪grad x, cfg.lr • hadamard g₁ η - cfg.lr • hadamard g₂ η⟫ =
      cfg.lr * ⟪hadamard (grad x) (elemSqrt η), hadamard (g₁ - g₂) (elemSqrt η)⟫ := by
    rw [← smul_sub, ← hadamard_sub_left, real_inner_smul_right,
      inner_hadamard_eq_inner_hadamard_elemSqrt (grad x) (g₁ - g₂) hη₀]
  have hyoung := inner_le_young (hadamard (grad x) (elemSqrt η)) (hadamard (g₁ - g₂) (elemSqrt η))
    (inv_ne_zero hmu)
  have hpert : ‖(x + samPerturb cfg.rho (grad x)) -
      (x + samPerturb cfg.rho (batchGrad gradF (B t ω) x))‖ ≤ 2 * cfg.rho := by
    rw [add_sub_add_left_eq_sub]
    calc ‖samPerturb cfg.rho (grad x) - samPerturb cfg.rho (batchGrad gradF (B t ω) x)‖
        ≤ ‖samPerturb cfg.rho (grad x)‖ +
            ‖samPerturb cfg.rho (batchGrad gradF (B t ω) x)‖ := norm_sub_le _ _
      _ ≤ cfg.rho + cfg.rho := add_le_add (norm_samPerturb_le hcfg.rho_nonneg _)
            (norm_samPerturb_le hcfg.rho_nonneg _)
      _ = 2 * cfg.rho := by ring
  have hg_norm : ‖g₁ - g₂‖ ≤ 2 * L * cfg.rho := by
    calc ‖g₁ - g₂‖
        ≤ L * ‖(x + samPerturb cfg.rho (grad x)) -
            (x + samPerturb cfg.rho (batchGrad gradF (B t ω) x))‖ :=
          norm_batchGrad_sub_le hb hLip (B t ω) _ _
      _ ≤ L * (2 * cfg.rho) := mul_le_mul_of_nonneg_left hpert hL
      _ = 2 * L * cfg.rho := by ring
  have hg_sq : ‖hadamard (g₁ - g₂) (elemSqrt η)‖ ^ 2 ≤
      4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
    calc ‖hadamard (g₁ - g₂) (elemSqrt η)‖ ^ 2
        ≤ cfg.eps⁻¹ * ‖g₁ - g₂‖ ^ 2 := norm_hadamard_elemSqrt_sq_le (g₁ - g₂) hη₀ hηε
      _ ≤ cfg.eps⁻¹ * (2 * L * cfg.rho) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg_norm 2)
            (inv_nonneg.mpr hcfg.eps_pos.le)
      _ = 4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring
  have h1 : (mu⁻¹) ^ 2 / 2 = 1 / (2 * mu ^ 2) := by field_simp [hmu]
  have h2 : 1 / (2 * (mu⁻¹) ^ 2) = mu ^ 2 / 2 := by field_simp [hmu]
  have hcomb : ⟪hadamard (grad x) (elemSqrt η), hadamard (g₁ - g₂) (elemSqrt η)⟫ ≤
      (1 / (2 * mu ^ 2)) * ‖hadamard (grad x) (elemSqrt η)‖ ^ 2 +
        (mu ^ 2 / 2) * (4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps) := by
    calc ⟪hadamard (grad x) (elemSqrt η), hadamard (g₁ - g₂) (elemSqrt η)⟫
        ≤ ((mu⁻¹) ^ 2 / 2) * ‖hadamard (grad x) (elemSqrt η)‖ ^ 2 +
            (1 / (2 * (mu⁻¹) ^ 2)) * ‖hadamard (g₁ - g₂) (elemSqrt η)‖ ^ 2 := hyoung
      _ = (1 / (2 * mu ^ 2)) * ‖hadamard (grad x) (elemSqrt η)‖ ^ 2 +
            (mu ^ 2 / 2) * ‖hadamard (g₁ - g₂) (elemSqrt η)‖ ^ 2 := by rw [h1, h2]
      _ ≤ (1 / (2 * mu ^ 2)) * ‖hadamard (grad x) (elemSqrt η)‖ ^ 2 +
            (mu ^ 2 / 2) * (4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps) := by
          gcongr
  calc ⟪grad x, cfg.lr • hadamard g₁ η - cfg.lr • hadamard g₂ η⟫
      = cfg.lr * ⟪hadamard (grad x) (elemSqrt η), hadamard (g₁ - g₂) (elemSqrt η)⟫ := hlhs
    _ ≤ cfg.lr * ((1 / (2 * mu ^ 2)) * ‖hadamard (grad x) (elemSqrt η)‖ ^ 2 +
          (mu ^ 2 / 2) * (4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps)) :=
        mul_le_mul_of_nonneg_left hcomb hcfg.lr_pos.le
    _ = (cfg.lr / (2 * mu ^ 2)) * ‖hadamard (grad x) (elemSqrt η)‖ ^ 2 +
          2 * mu ^ 2 * cfg.lr * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring

private lemma adaSAMTraj_effStep_norm_le {cfg : AdaSAMParams} {G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (t : ℕ) (ω : Ω) :
    ‖(adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ≤ Real.sqrt (d : ℝ) * cfg.eps⁻¹ :=
  norm_le_sqrt_card_mul_of_abs_le (inv_nonneg.mpr hcfg.eps_pos.le) fun j ↦ by
    rw [abs_of_nonneg (adaSAMTraj_effStep_nonneg hcfg hb hεG hG t ω j)]
    exact (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).2

end DeterministicTermBounds

section StochasticTermBounds

variable {d b : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}

private lemma continuous_of_lipschitz {L : ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) :
    Continuous grad :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal L hL]
    exact hgradLip x y).continuous

private lemma integrable_norm_grad_hadamard_elemSqrt_sq {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {cfg : AdaSAMParams} {L G : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G) (hG_grad : ∀ x j, |grad x j| ≤ G)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ)) :
    Integrable (fun ω ↦ ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2) P := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have htraj := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_meas x₀ t le_rfl
  have hx_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params) :=
    htraj.1.mono (ℱ.le t) le_rfl
  have hη_m : Measurable (fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep) :=
    htraj.2.2.2.2.mono (ℱ.le t) le_rfl
  have hgrad_m : Measurable (fun ω ↦ grad (adaSAMTraj cfg gradF B x₀ t ω).params) :=
    (continuous_of_lipschitz hL hgradLip).measurable.comp hx_m
  have hm : Measurable (fun ω ↦ ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
      (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2) :=
    ((continuous_hadamard.measurable.comp
      (hgrad_m.prodMk (continuous_elemSqrt.measurable.comp hη_m))).norm).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable
    (cfg.eps⁻¹ * (Real.sqrt (d : ℝ) * G) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := norm_hadamard_elemSqrt_sq_le (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
    (adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω)
    (fun j ↦ (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω j).2)
  have h2 : ‖grad (adaSAMTraj cfg gradF B x₀ t ω).params‖ ^ 2 ≤
      (Real.sqrt (d : ℝ) * G) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _)) 2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcfg.eps_pos.le))

private lemma integrable_inner_hadamard_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {A g η : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hg : Measurable g) (hη : Measurable η)
    {CA CG Cη : ℝ} (hCA : 0 ≤ CA) (hCG : 0 ≤ CG) (hCη : 0 ≤ Cη)
    (hA_bd : ∀ ω, ‖A ω‖ ≤ CA) (hg_bd : ∀ ω, ‖g ω‖ ≤ CG) (hη_bd : ∀ ω, ‖η ω‖ ≤ Cη) :
    Integrable (fun ω ↦ ⟪A ω, hadamard (g ω) (η ω)⟫) P := by
  have hm : Measurable (fun ω ↦ ⟪A ω, hadamard (g ω) (η ω)⟫) :=
    hA.stronglyMeasurable.inner
      (continuous_hadamard.measurable.comp (hg.prodMk hη)).stronglyMeasurable |>.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable (CA * (CG * Cη))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hhad : ‖hadamard (g ω) (η ω)‖ ≤ CG * Cη := by
    have hsq : ‖hadamard (g ω) (η ω)‖ ^ 2 ≤ (CG * Cη) ^ 2 := by
      calc ‖hadamard (g ω) (η ω)‖ ^ 2
          ≤ ‖g ω‖ ^ 2 * ‖η ω‖ ^ 2 :=
            (norm_hadamard_sq_le_norm_sq_mul_piNorm_sq _ _).trans
              (mul_le_mul_of_nonneg_left (piNorm_sq_le_norm_sq _) (sq_nonneg _))
        _ ≤ CG ^ 2 * Cη ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hg_bd ω) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hη_bd ω) 2) (sq_nonneg _) (sq_nonneg _)
        _ = (CG * Cη) ^ 2 := by ring
    nlinarith [norm_nonneg (hadamard (g ω) (η ω)), mul_nonneg hCG hCη]
  calc ‖⟪A ω, hadamard (g ω) (η ω)⟫‖
      = |⟪A ω, hadamard (g ω) (η ω)⟫| := Real.norm_eq_abs _
    _ ≤ ‖A ω‖ * ‖hadamard (g ω) (η ω)‖ := abs_real_inner_le_norm _ _
    _ ≤ CA * (CG * Cη) := mul_le_mul (hA_bd ω) hhad (norm_nonneg _) hCA

/-- Expected first-order descent bound along the population-gradient SAM perturbation for
`alpha ≠ 0`, admissible `cfg` with `cfg.eps ≤ G`, `0 < b`, `0 ≤ L`, `L`-Lipschitz `grad`,
strongly measurable unbiased `G`-bounded `gradF`, and adapted batch `B t` independent of `ℱ t`
with marginal law `D`. -/
theorem term3_le {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G alpha : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hBt_indep : Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hBt_law : ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D)
    (halpha : alpha ≠ 0) :
    ∫ ω, ⟪grad (adaSAMTraj cfg gradF B x₀ t ω).params,
        -cfg.lr • hadamard
          (batchGrad gradF (B t ω)
            ((adaSAMTraj cfg gradF B x₀ t ω).params +
              samPerturb cfg.rho (grad (adaSAMTraj cfg gradF B x₀ t ω).params)))
          (adaSAMTraj cfg gradF B x₀ t ω).effStep⟫ ∂P ≤
      -cfg.lr * ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
          (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
        (cfg.lr / (2 * alpha ^ 2)) *
          ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
            (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
        cfg.lr * alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := by
  have hgrad_cont : Continuous grad := continuous_of_lipschitz hL hgradLip
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hG_grad : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  have hB_past : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s hs.le ℓ
  have htraj := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_past x₀ t le_rfl
  let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params
  let η : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ grad (X ω)
  let X' : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ω + samPerturb cfg.rho (A ω)
  have hX_f : Measurable[ℱ t] X := htraj.1
  have hη_f : Measurable[ℱ t] η := htraj.2.2.2.2
  have hA_f : Measurable[ℱ t] A := hgrad_cont.measurable.comp hX_f
  have hX'_f : Measurable[ℱ t] X' := hX_f.add ((measurable_samPerturb cfg.rho).comp hA_f)
  have hA_bd : ∀ ω, ‖A ω‖ ≤ Real.sqrt (d : ℝ) * G :=
    fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad (X ω))
  have hη_bd : ∀ ω, ‖η ω‖ ≤ Real.sqrt (d : ℝ) * cfg.eps⁻¹ :=
    adaSAMTraj_effStep_norm_le hcfg hb hεG hG t
  have hBt_m : ∀ ℓ, Measurable (fun ω ↦ B t ω ℓ) :=
    fun ℓ ↦ (hB_meas t le_rfl ℓ).mono (ℱ.le (t + 1)) le_rfl
  have hfreeze := integral_inner_hadamard_batchGrad_eq ℱ hgradF_uncurry hgradFMeas hG0 hG
    hUnbiased hb hBt_m hBt_indep hBt_law hX'_f hA_f hη_f
    (mul_nonneg (Real.sqrt_nonneg _) hG0)
    (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hcfg.eps_pos.le)) hA_bd hη_bd
  have hlhs_eq : ∫ ω, ⟪A ω, -cfg.lr • hadamard (batchGrad gradF (B t ω) (X' ω)) (η ω)⟫ ∂P =
      -cfg.lr * ∫ ω, ⟪A ω, hadamard (grad (X' ω)) (η ω)⟫ ∂P := by
    have hpt : ∀ ω, ⟪A ω, -cfg.lr • hadamard (batchGrad gradF (B t ω) (X' ω)) (η ω)⟫ =
        (-cfg.lr) * ⟪A ω, hadamard (batchGrad gradF (B t ω) (X' ω)) (η ω)⟫ := fun ω ↦ by
      rw [real_inner_smul_right]
    simp_rw [hpt, integral_const_mul, hfreeze]
  have hmain_int : Integrable (fun ω ↦ ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2) P :=
    integrable_norm_grad_hadamard_elemSqrt_sq ℱ hgradF_uncurry hL hgradLip hG hG_grad
      hcfg hb hεG hB_past
  have hgradX'_int : Integrable (fun ω ↦ ⟪A ω, hadamard (grad (X' ω)) (η ω)⟫) P :=
    integrable_inner_hadamard_bound (hA_f.mono (ℱ.le t) le_rfl)
      (hgrad_cont.measurable.comp (hX'_f.mono (ℱ.le t) le_rfl))
      (hη_f.mono (ℱ.le t) le_rfl)
      (mul_nonneg (Real.sqrt_nonneg _) hG0) (mul_nonneg (Real.sqrt_nonneg _) hG0)
      (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hcfg.eps_pos.le))
      hA_bd (fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad (X' ω))) hη_bd
  have hpt_le : ∀ ω, -cfg.lr * ⟪A ω, hadamard (grad (X' ω)) (η ω)⟫ ≤
      (-cfg.lr + cfg.lr / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
        cfg.lr * alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := fun ω ↦ by
    have hη₀ : ∀ j, 0 ≤ η ω j := adaSAMTraj_effStep_nonneg hcfg hb hεG hG t ω
    have hηε : ∀ j, η ω j ≤ cfg.eps⁻¹ :=
      fun j ↦ (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).2
    have hsplit : -⟪A ω, hadamard (grad (X' ω)) (η ω)⟫ =
        -‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
          ⟪hadamard (A ω) (elemSqrt (η ω)), hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))⟫ := by
      rw [← inner_hadamard_self_eq_norm_sq (A ω) hη₀,
        ← inner_hadamard_eq_inner_hadamard_elemSqrt (A ω) (A ω - grad (X' ω)) hη₀,
        hadamard_sub_left, inner_sub_right]
      ring
    have hyoung := inner_le_young (hadamard (A ω) (elemSqrt (η ω)))
      (hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))) (inv_ne_zero halpha)
    have hdiff_norm : ‖A ω - grad (X' ω)‖ ≤ L * cfg.rho := by
      calc ‖grad (X ω) - grad (X ω + samPerturb cfg.rho (A ω))‖
          ≤ L * ‖X ω - (X ω + samPerturb cfg.rho (A ω))‖ := hgradLip _ _
        _ = L * ‖samPerturb cfg.rho (A ω)‖ := by rw [sub_add_cancel_left, norm_neg]
        _ ≤ L * cfg.rho := mul_le_mul_of_nonneg_left (norm_samPerturb_le hcfg.rho_nonneg _) hL
    have herr_sq : ‖hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))‖ ^ 2 ≤
        L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
      calc ‖hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))‖ ^ 2
          ≤ cfg.eps⁻¹ * ‖A ω - grad (X' ω)‖ ^ 2 :=
            norm_hadamard_elemSqrt_sq_le _ hη₀ hηε
        _ ≤ cfg.eps⁻¹ * (L * cfg.rho) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2)
              (inv_nonneg.mpr hcfg.eps_pos.le)
        _ = L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring
    have h1 : (alpha⁻¹) ^ 2 / 2 = 1 / (2 * alpha ^ 2) := by field_simp [halpha]
    have h2 : 1 / (2 * (alpha⁻¹) ^ 2) = alpha ^ 2 / 2 := by field_simp [halpha]
    have hy2 : ⟪hadamard (A ω) (elemSqrt (η ω)), hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))⟫ ≤
        (1 / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
          alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := by
      calc ⟪hadamard (A ω) (elemSqrt (η ω)), hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))⟫
          ≤ ((alpha⁻¹) ^ 2 / 2) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
              (1 / (2 * (alpha⁻¹) ^ 2)) * ‖hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))‖ ^ 2 :=
            hyoung
        _ = (1 / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
              (alpha ^ 2 / 2) * ‖hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))‖ ^ 2 := by
            rw [h1, h2]
        _ ≤ (1 / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
              (alpha ^ 2 / 2) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) := by gcongr
        _ = (1 / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
              alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := by ring
    calc -cfg.lr * ⟪A ω, hadamard (grad (X' ω)) (η ω)⟫
        = cfg.lr * (-⟪A ω, hadamard (grad (X' ω)) (η ω)⟫) := by ring
      _ = cfg.lr * (-‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
            ⟪hadamard (A ω) (elemSqrt (η ω)),
              hadamard (A ω - grad (X' ω)) (elemSqrt (η ω))⟫) := by rw [hsplit]
      _ ≤ cfg.lr * (-‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
            ((1 / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
              alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hy2) hcfg.lr_pos.le
      _ = (-cfg.lr + cfg.lr / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
            cfg.lr * alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := by ring
  rw [hlhs_eq]
  have hrhs_int : Integrable (fun ω ↦
      (-cfg.lr + cfg.lr / (2 * alpha ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
        cfg.lr * alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) P :=
    (hmain_int.const_mul _).add (integrable_const _)
  have hint_mono := integral_mono (hgradX'_int.const_mul (-cfg.lr)) hrhs_int hpt_le
  rw [integral_add (hmain_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint_mono
  calc -cfg.lr * ∫ ω, ⟪A ω, hadamard (grad (X' ω)) (η ω)⟫ ∂P
      ≤ (-cfg.lr + cfg.lr / (2 * alpha ^ 2)) * ∫ ω, ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 ∂P +
          cfg.lr * alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := hint_mono
    _ = -cfg.lr * ∫ ω, ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 ∂P +
          (cfg.lr / (2 * alpha ^ 2)) * ∫ ω, ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 ∂P +
          cfg.lr * alpha ^ 2 * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps) := by ring

/-- Expected momentum discrepancy bound `𝔼⟪∇f(z_t) - ∇f(x_t), -γ g_t ⊙ η_{t-1}⟫` for nonzero
weights `lam₁, lam₂, lam₃`, admissible `cfg` with `cfg.eps ≤ G`, `0 < b`, `0 ≤ L`,
`L`-Lipschitz `grad` and `gradF ξ`, strongly measurable unbiased `G`-bounded `gradF`, and
adapted batch `B t` independent of `ℱ t` with marginal law `D`. -/
theorem term_m_le {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G lam₁ lam₂ lam₃ : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hgradFLip : ∀ ξ x y, ‖gradF ξ x - gradF ξ y‖ ≤ L * ‖x - y‖)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hBt_indep : Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hBt_law : ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D)
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hlam₃ : lam₃ ≠ 0) :
    ∫ ω, ⟪grad (auxSeq cfg gradF B x₀ t ω) - grad (adaSAMTraj cfg gradF B x₀ t ω).params,
        -cfg.lr • hadamard
          (batchGrad gradF (B t ω)
            ((adaSAMTraj cfg gradF B x₀ t ω).params +
              samPerturb cfg.rho
                (batchGrad gradF (B t ω) (adaSAMTraj cfg gradF B x₀ t ω).params)))
          (adaSAMTraj cfg gradF B x₀ t ω).effStep⟫ ∂P ≤
      (cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (2 * cfg.eps * (1 - cfg.beta1) ^ 2)) *
          (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 2) +
        (cfg.lr * lam₁ ^ 2 / 2) *
          ∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
            (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
        (cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2) := by
  have hz_f : Measurable[ℱ t] (auxSeq cfg gradF B x₀ t) :=
    measurable_auxSeq ℱ cfg hgradF_uncurry (fun s hs ℓ ↦ hB_meas s hs.le ℓ) x₀ t le_rfl
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hG_grad : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  have hB_past : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s hs.le ℓ
  have hgrad_cont : Continuous grad := continuous_of_lipschitz hL hgradLip
  have htraj := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_past x₀ t le_rfl
  let x : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params
  let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ auxSeq cfg gradF B x₀ t ω
  let η : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ grad (x ω) - grad (z ω)
  let s : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ batchGrad gradF (B t ω) (x ω)
  let g₁ : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ batchGrad gradF (B t ω) (x ω + samPerturb cfg.rho (grad (x ω)))
  let g_t : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ batchGrad gradF (B t ω) (x ω + samPerturb cfg.rho (s ω))
  have hx_f : Measurable[ℱ t] x := htraj.1
  have hη_f : Measurable[ℱ t] η := htraj.2.2.2.2
  have hA_f : Measurable[ℱ t] A :=
    (hgrad_cont.measurable.comp hx_f).sub (hgrad_cont.measurable.comp hz_f)
  have hA_bd : ∀ ω, ‖A ω‖ ≤ 2 * (Real.sqrt (d : ℝ) * G) := fun ω ↦ by
    calc ‖grad (x ω) - grad (z ω)‖
        ≤ ‖grad (x ω)‖ + ‖grad (z ω)‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (d : ℝ) * G + Real.sqrt (d : ℝ) * G :=
          add_le_add (norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _))
            (norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _))
      _ = 2 * (Real.sqrt (d : ℝ) * G) := by ring
  have hη_bd : ∀ ω, ‖η ω‖ ≤ Real.sqrt (d : ℝ) * cfg.eps⁻¹ :=
    adaSAMTraj_effStep_norm_le hcfg hb hεG hG t
  have hBt_m : ∀ ℓ, Measurable (fun ω ↦ B t ω ℓ) :=
    fun ℓ ↦ (hB_meas t le_rfl ℓ).mono (ℱ.le (t + 1)) le_rfl
  have hx_m : Measurable x := hx_f.mono (ℱ.le t) le_rfl
  have hz_m : Measurable z := hz_f.mono (ℱ.le t) le_rfl
  have hη_m : Measurable η := hη_f.mono (ℱ.le t) le_rfl
  have hA_m : Measurable A := hA_f.mono (ℱ.le t) le_rfl
  have hs_m : Measurable s := measurable_batchGrad_comp hgradF_uncurry hBt_m hx_m
  have hg₁_m : Measurable g₁ := measurable_batchGrad_comp hgradF_uncurry hBt_m
    (hx_m.add ((measurable_samPerturb cfg.rho).comp (hgrad_cont.measurable.comp hx_m)))
  have hgt_m : Measurable g_t := measurable_batchGrad_comp hgradF_uncurry hBt_m
    (hx_m.add ((measurable_samPerturb cfg.rho).comp hs_m))
  have hfreeze := integral_inner_hadamard_batchGrad_eq ℱ hgradF_uncurry hgradFMeas hG0 hG
    hUnbiased hb hBt_m hBt_indep hBt_law hx_f hA_f hη_f
    (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) hG0))
    (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hcfg.eps_pos.le)) hA_bd hη_bd
  have hCG0 : 0 ≤ Real.sqrt (d : ℝ) * G := mul_nonneg (Real.sqrt_nonneg _) hG0
  have hCA0 : 0 ≤ 2 * (Real.sqrt (d : ℝ) * G) := mul_nonneg zero_le_two hCG0
  have hCη0 : 0 ≤ Real.sqrt (d : ℝ) * cfg.eps⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hcfg.eps_pos.le)
  have hgradx_bd : ∀ ω, ‖grad (x ω)‖ ≤ Real.sqrt (d : ℝ) * G :=
    fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _)
  have hs_bd : ∀ ω, ‖s ω‖ ≤ Real.sqrt (d : ℝ) * G :=
    fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG _ _)
  have hg₁_bd : ∀ ω, ‖g₁ ω‖ ≤ Real.sqrt (d : ℝ) * G :=
    fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG _ _)
  have hgt_bd : ∀ ω, ‖g_t ω‖ ≤ Real.sqrt (d : ℝ) * G :=
    fun ω ↦ norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG _ _)
  have hI_gt : Integrable (fun ω ↦ ⟪A ω, hadamard (g_t ω) (η ω)⟫) P :=
    integrable_inner_hadamard_bound hA_m hgt_m hη_m hCA0 hCG0 hCη0 hA_bd hgt_bd hη_bd
  have hI_gx : Integrable (fun ω ↦ ⟪A ω, hadamard (grad (x ω)) (η ω)⟫) P :=
    integrable_inner_hadamard_bound hA_m (hgrad_cont.measurable.comp hx_m) hη_m
      hCA0 hCG0 hCη0 hA_bd hgradx_bd hη_bd
  have hI_s : Integrable (fun ω ↦ ⟪A ω, hadamard (s ω) (η ω)⟫) P :=
    integrable_inner_hadamard_bound hA_m hs_m hη_m hCA0 hCG0 hCη0 hA_bd hs_bd hη_bd
  have hI_g₁ : Integrable (fun ω ↦ ⟪A ω, hadamard (g₁ ω) (η ω)⟫) P :=
    integrable_inner_hadamard_bound hA_m hg₁_m hη_m hCA0 hCG0 hCη0 hA_bd hg₁_bd hη_bd
  let R : Ω → ℝ := fun ω ↦ ⟪A ω, hadamard (grad (x ω)) (η ω)⟫ +
    ⟪A ω, hadamard (g₁ ω - s ω) (η ω)⟫ + ⟪A ω, hadamard (g_t ω - g₁ ω) (η ω)⟫
  have hR_int : Integrable R P := by
    have h1 : Integrable (fun ω ↦ ⟪A ω, hadamard (g₁ ω - s ω) (η ω)⟫) P := by
      simp only [hadamard_sub_left, inner_sub_right]
      exact hI_g₁.sub hI_s
    have h2 : Integrable (fun ω ↦ ⟪A ω, hadamard (g_t ω - g₁ ω) (η ω)⟫) P := by
      simp only [hadamard_sub_left, inner_sub_right]
      exact hI_gt.sub hI_g₁
    exact (hI_gx.add h1).add h2
  have hR_eq : ∫ ω, ⟪A ω, hadamard (g_t ω) (η ω)⟫ ∂P = ∫ ω, R ω ∂P := by
    have hzero : ∫ ω, (R ω - ⟪A ω, hadamard (g_t ω) (η ω)⟫) ∂P = 0 := by
      have hpt : ∀ ω, R ω - ⟪A ω, hadamard (g_t ω) (η ω)⟫ =
          ⟪A ω, hadamard (grad (x ω)) (η ω)⟫ - ⟪A ω, hadamard (s ω) (η ω)⟫ := fun ω ↦ by
        dsimp only [R]
        simp only [hadamard_sub_left, inner_sub_right]
        ring
      simp_rw [hpt]
      rw [integral_sub hI_gx hI_s, hfreeze, sub_self]
    rw [integral_sub hR_int hI_gt, sub_eq_zero] at hzero
    exact hzero.symm
  have hlhs_rew : ∫ ω, ⟪grad (z ω) - grad (x ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫ ∂P =
      cfg.lr * ∫ ω, R ω ∂P := by
    have hpt : ∀ ω, ⟪grad (z ω) - grad (x ω), -cfg.lr • hadamard (g_t ω) (η ω)⟫ =
        cfg.lr * ⟪A ω, hadamard (g_t ω) (η ω)⟫ := fun ω ↦ by
      have hneg : grad (z ω) - grad (x ω) = -A ω := by dsimp only [A]; abel
      rw [hneg, inner_neg_left, real_inner_smul_right]
      ring
    simp_rw [hpt, integral_const_mul, hR_eq]
  have hA_elem_bound : ∀ ω, ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 ≤
      L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
        ((d : ℝ) * G ^ 2 / cfg.eps ^ 2) := fun ω ↦ by
    have hη₀ := adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω
    have hηε := fun j ↦
      (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω j).2
    have hm_bd := abs_adaSAMTraj_firstMoment_le (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hG0 hG t ω
    have hprod_bd : ∀ j, |hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment (η ω) j| ≤
        G / cfg.eps := fun j ↦ by
      rw [hadamard_apply, abs_mul, abs_of_nonneg (hη₀ j), div_eq_mul_inv]
      exact mul_le_mul (hm_bd j) (hηε j) (hη₀ j) hG0
    have hprod_norm : ‖hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment (η ω)‖ ^ 2 ≤
        (d : ℝ) * G ^ 2 / cfg.eps ^ 2 := by
      have hn := norm_le_sqrt_card_mul_of_abs_le (div_nonneg hG0 hcfg.eps_pos.le) hprod_bd
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_pow] at hsq
      exact hsq.trans_eq (by ring)
    have hzx : ‖z ω - x ω‖ ^ 2 ≤
        (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) ^ 2 * ((d : ℝ) * G ^ 2 / cfg.eps ^ 2) := by
      rw [show z ω - x ω = -(cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
          hadamard (adaSAMTraj cfg gradF B x₀ t ω).firstMoment (η ω) from
        auxSeq_sub_params cfg gradF B x₀ t ω]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg
        (div_nonneg (mul_nonneg hcfg.lr_pos.le hcfg.beta1_nonneg) hcfg.one_sub_beta1_pos.le),
        mul_pow]
      exact mul_le_mul_of_nonneg_left hprod_norm (sq_nonneg _)
    have hgrad_xz : ‖A ω‖ ^ 2 ≤ L ^ 2 * ‖z ω - x ω‖ ^ 2 := by
      have h1 : ‖A ω‖ ≤ L * ‖z ω - x ω‖ := by
        simpa only [A, norm_sub_rev] using hgradLip (x ω) (z ω)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    have hbound1 : cfg.eps⁻¹ * (L ^ 2 * ‖z ω - x ω‖ ^ 2) ≤
        cfg.eps⁻¹ * (L ^ 2 * ((cfg.lr * cfg.beta1 / (1 - cfg.beta1)) ^ 2 *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzx (sq_nonneg _))
        (inv_nonneg.mpr hcfg.eps_pos.le)
    calc ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2
        ≤ cfg.eps⁻¹ * ‖A ω‖ ^ 2 := norm_hadamard_elemSqrt_sq_le _ hη₀ hηε
      _ ≤ cfg.eps⁻¹ * (L ^ 2 * ‖z ω - x ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad_xz (inv_nonneg.mpr hcfg.eps_pos.le)
      _ ≤ cfg.eps⁻¹ * (L ^ 2 * ((cfg.lr * cfg.beta1 / (1 - cfg.beta1)) ^ 2 *
            ((d : ℝ) * G ^ 2 / cfg.eps ^ 2))) := hbound1
      _ = L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
            ((d : ℝ) * G ^ 2 / cfg.eps ^ 2) := by
          field_simp [hcfg.eps_pos.ne', hcfg.one_sub_beta1_ne_zero]
  have hpt_bound : ∀ ω, cfg.lr * R ω ≤
      (cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (2 * cfg.eps * (1 - cfg.beta1) ^ 2)) *
          (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
          ((d : ℝ) * G ^ 2 / cfg.eps ^ 2) +
        (cfg.lr * lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
        (cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2) := fun ω ↦ by
    have hη₀ := adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀)
      hcfg hb hεG hG t ω
    have hηε := fun j ↦
      (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω j).2
    have h1 : ⟪A ω, hadamard (grad (x ω)) (η ω)⟫ ≤
        (lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          (1 / (2 * lam₁ ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 := by
      rw [inner_hadamard_eq_inner_hadamard_elemSqrt _ _ hη₀, real_inner_comm]
      exact inner_le_young (hadamard (grad (x ω)) (elemSqrt (η ω)))
        (hadamard (A ω) (elemSqrt (η ω))) hlam₁
    have h2_norm : ‖g₁ ω - s ω‖ ≤ L * cfg.rho := by
      calc ‖g₁ ω - s ω‖
          ≤ L * ‖(x ω + samPerturb cfg.rho (grad (x ω))) - x ω‖ :=
            norm_batchGrad_sub_le hb hgradFLip (B t ω) _ _
        _ = L * ‖samPerturb cfg.rho (grad (x ω))‖ := by rw [add_sub_cancel_left]
        _ ≤ L * cfg.rho := mul_le_mul_of_nonneg_left (norm_samPerturb_le hcfg.rho_nonneg _) hL
    have h2_sq : ‖hadamard (g₁ ω - s ω) (elemSqrt (η ω))‖ ^ 2 ≤
        L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
      calc ‖hadamard (g₁ ω - s ω) (elemSqrt (η ω))‖ ^ 2
          ≤ cfg.eps⁻¹ * ‖g₁ ω - s ω‖ ^ 2 := norm_hadamard_elemSqrt_sq_le _ hη₀ hηε
        _ ≤ cfg.eps⁻¹ * (L * cfg.rho) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2_norm 2)
              (inv_nonneg.mpr hcfg.eps_pos.le)
        _ = L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring
    have h2 : ⟪A ω, hadamard (g₁ ω - s ω) (η ω)⟫ ≤
        (lam₂ ^ 2 / 2) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) +
          (1 / (2 * lam₂ ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 := by
      rw [inner_hadamard_eq_inner_hadamard_elemSqrt _ _ hη₀, real_inner_comm]
      have hy := inner_le_young (hadamard (g₁ ω - s ω) (elemSqrt (η ω)))
        (hadamard (A ω) (elemSqrt (η ω))) hlam₂
      exact hy.trans (add_le_add (mul_le_mul_of_nonneg_left h2_sq (by positivity)) le_rfl)
    have h3_pert : ‖(x ω + samPerturb cfg.rho (s ω)) -
        (x ω + samPerturb cfg.rho (grad (x ω)))‖ ≤ 2 * cfg.rho := by
      rw [add_sub_add_left_eq_sub]
      calc ‖samPerturb cfg.rho (s ω) - samPerturb cfg.rho (grad (x ω))‖
          ≤ ‖samPerturb cfg.rho (s ω)‖ + ‖samPerturb cfg.rho (grad (x ω))‖ := norm_sub_le _ _
        _ ≤ cfg.rho + cfg.rho := add_le_add (norm_samPerturb_le hcfg.rho_nonneg _)
              (norm_samPerturb_le hcfg.rho_nonneg _)
        _ = 2 * cfg.rho := by ring
    have h3_norm : ‖g_t ω - g₁ ω‖ ≤ 2 * L * cfg.rho := by
      calc ‖g_t ω - g₁ ω‖
          ≤ L * ‖(x ω + samPerturb cfg.rho (s ω)) -
              (x ω + samPerturb cfg.rho (grad (x ω)))‖ :=
            norm_batchGrad_sub_le hb hgradFLip (B t ω) _ _
        _ ≤ L * (2 * cfg.rho) := mul_le_mul_of_nonneg_left h3_pert hL
        _ = 2 * L * cfg.rho := by ring
    have h3_sq : ‖hadamard (g_t ω - g₁ ω) (elemSqrt (η ω))‖ ^ 2 ≤
        4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
      calc ‖hadamard (g_t ω - g₁ ω) (elemSqrt (η ω))‖ ^ 2
          ≤ cfg.eps⁻¹ * ‖g_t ω - g₁ ω‖ ^ 2 := norm_hadamard_elemSqrt_sq_le _ hη₀ hηε
        _ ≤ cfg.eps⁻¹ * (2 * L * cfg.rho) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3_norm 2)
              (inv_nonneg.mpr hcfg.eps_pos.le)
        _ = 4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring
    have h3 : ⟪A ω, hadamard (g_t ω - g₁ ω) (η ω)⟫ ≤
        (lam₃ ^ 2 / 2) * (4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps) +
          (1 / (2 * lam₃ ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 := by
      rw [inner_hadamard_eq_inner_hadamard_elemSqrt _ _ hη₀, real_inner_comm]
      have hy := inner_le_young (hadamard (g_t ω - g₁ ω) (elemSqrt (η ω)))
        (hadamard (A ω) (elemSqrt (η ω))) hlam₃
      exact hy.trans (add_le_add (mul_le_mul_of_nonneg_left h3_sq (by positivity)) le_rfl)
    have hA_coeff : 0 ≤ 1 / (2 * lam₁ ^ 2) + 1 / (2 * lam₂ ^ 2) + 1 / (2 * lam₃ ^ 2) := by
      positivity
    have hA_term : (1 / (2 * lam₁ ^ 2) + 1 / (2 * lam₂ ^ 2) + 1 / (2 * lam₃ ^ 2)) *
          ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 ≤
        (1 / 2) * (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
          (L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
            ((d : ℝ) * G ^ 2 / cfg.eps ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left (hA_elem_bound ω) hA_coeff
      calc (1 / (2 * lam₁ ^ 2) + 1 / (2 * lam₂ ^ 2) + 1 / (2 * lam₃ ^ 2)) *
            ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2
          ≤ (1 / (2 * lam₁ ^ 2) + 1 / (2 * lam₂ ^ 2) + 1 / (2 * lam₃ ^ 2)) *
              (L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
                ((d : ℝ) * G ^ 2 / cfg.eps ^ 2)) := hmul
        _ = (1 / 2) * (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
              (L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
                ((d : ℝ) * G ^ 2 / cfg.eps ^ 2)) := by ring
    have hsum_R : R ω ≤
        (1 / 2) * (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
            (L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
              ((d : ℝ) * G ^ 2 / cfg.eps ^ 2)) +
          (lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          (L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2) := by
      have hadd := add_le_add (add_le_add h1 h2) h3
      have hrhs_eq :
          (lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
              (1 / (2 * lam₁ ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
            ((lam₂ ^ 2 / 2) * (L ^ 2 * cfg.rho ^ 2 / cfg.eps) +
              (1 / (2 * lam₂ ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2) +
            ((lam₃ ^ 2 / 2) * (4 * L ^ 2 * cfg.rho ^ 2 / cfg.eps) +
              (1 / (2 * lam₃ ^ 2)) * ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2) =
          (1 / (2 * lam₁ ^ 2) + 1 / (2 * lam₂ ^ 2) + 1 / (2 * lam₃ ^ 2)) *
              ‖hadamard (A ω) (elemSqrt (η ω))‖ ^ 2 +
            (lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
            (L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2) := by ring
      dsimp only [R]
      rw [hrhs_eq] at hadd
      exact hadd.trans (add_le_add (add_le_add hA_term le_rfl) le_rfl)
    calc cfg.lr * R ω
        ≤ cfg.lr * ((1 / 2) * (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
              (L ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (cfg.eps * (1 - cfg.beta1) ^ 2) *
                ((d : ℝ) * G ^ 2 / cfg.eps ^ 2)) +
            (lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
            (L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_R hcfg.lr_pos.le
      _ = (cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (2 * cfg.eps * (1 - cfg.beta1) ^ 2)) *
            (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) *
            ((d : ℝ) * G ^ 2 / cfg.eps ^ 2) +
          (cfg.lr * lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          (cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2) := by
          field_simp [hcfg.eps_pos.ne', hcfg.one_sub_beta1_ne_zero, hlam₁, hlam₂, hlam₃]
  have hmain_int : Integrable (fun ω ↦ ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2) P :=
    integrable_norm_grad_hadamard_elemSqrt_sq ℱ hgradF_uncurry hL hgradLip hG hG_grad
      hcfg hb hεG hB_past
  let c₁ : ℝ :=
    (cfg.lr ^ 3 * L ^ 2 * cfg.beta1 ^ 2 / (2 * cfg.eps * (1 - cfg.beta1) ^ 2)) *
      (1 / lam₁ ^ 2 + 1 / lam₂ ^ 2 + 1 / lam₃ ^ 2) * ((d : ℝ) * G ^ 2 / cfg.eps ^ 2)
  let c₃ : ℝ := (cfg.lr * L ^ 2 * cfg.rho ^ 2 / (2 * cfg.eps)) * (lam₂ ^ 2 + 4 * lam₃ ^ 2)
  have h12_int : Integrable
      (fun ω ↦ c₁ + (cfg.lr * lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2) P :=
    (integrable_const c₁).add (hmain_int.const_mul _)
  have hint_rhs : Integrable (fun ω ↦
      c₁ + (cfg.lr * lam₁ ^ 2 / 2) * ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 + c₃) P :=
    h12_int.add (integrable_const c₃)
  rw [hlhs_rew]
  have hint := integral_mono (hR_int.const_mul cfg.lr) hint_rhs hpt_bound
  rw [integral_add h12_int (integrable_const c₃),
    integral_add (integrable_const c₁) (hmain_int.const_mul _)] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
  exact hint

/-- Expected quadratic increment bound `(L / 2) 𝔼‖z_{t+1} - z_t‖²` for `0 < beta`, admissible
`cfg` with `cfg.eps ≤ G`, `0 < b`, `0 ≤ L`, `L`-Lipschitz `grad` and `gradF ξ`, strongly measurable
unbiased `G`-bounded `gradF` with variance bound `σ²`, and adapted i.i.d. batch `B t` independent
of `ℱ t` with marginal law `D` (carrying the corrected `L² ρ² / ε` perturbation term). -/
theorem term4_repaired_le {D : Measure Ξ} [IsProbabilityMeasure D]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {cfg : AdaSAMParams} {L G σ beta : ℝ}
    {gradF : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF_uncurry : StronglyMeasurable (Function.uncurry gradF))
    (hgradFMeas : ∀ x, Measurable (fun ξ ↦ gradF ξ x))
    (hL : 0 ≤ L) (hgradLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (hgradFLip : ∀ ξ x y, ‖gradF ξ x - gradF ξ y‖ ≤ L * ‖x - y‖)
    (hG : ∀ ξ x j, |gradF ξ x j| ≤ G)
    (hUnbiased : ∀ x, (∫ ξ, gradF ξ x ∂D) = grad x)
    (hVar : ∀ x, ∫ ξ, ‖gradF ξ x - grad x‖ ^ 2 ∂D ≤ σ ^ 2)
    (hcfg : cfg.IsAdmissible) (hb : 0 < b) (hεG : cfg.eps ≤ G)
    {B : ℕ → Ω → Fin b → Ξ} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hB_meas : ∀ s ≤ t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ))
    (hBt_indep : Indep (MeasurableSpace.pi.comap (B t)) (ℱ t) P)
    (hBt_iid : iIndepFun (fun ℓ ω ↦ B t ω ℓ) P)
    (hBt_law : ∀ ℓ, Measure.map (fun ω ↦ B t ω ℓ) P = D)
    (hbeta : 0 < beta) :
    (L / 2) * ∫ ω, ‖auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω‖ ^ 2 ∂P ≤
      (L * G ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
            (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P +
        cfg.lr ^ 2 * L *
          (3 * (1 + beta) / (beta * cfg.eps) *
              (∫ ω, ‖hadamard (grad (adaSAMTraj cfg gradF B x₀ t ω).params)
                  (elemSqrt (adaSAMTraj cfg gradF B x₀ t ω).effStep)‖ ^ 2 ∂P +
                L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps)) +
            (1 + beta) * G ^ 2 *
              ∫ ω, ‖(adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep -
                (adaSAMTraj cfg gradF B x₀ t ω).effStep‖ ^ 2 ∂P) := by
  have hG0 : 0 ≤ G := hcfg.eps_pos.le.trans hεG
  have hG_grad : ∀ x j, |grad x j| ≤ G := abs_grad_le_of_unbiased hgradFMeas hG0 hG hUnbiased
  have hB_past : ∀ s < t, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s hs.le ℓ
  have hB_succ : ∀ s < t + 1, ∀ ℓ, Measurable[ℱ (s + 1)] (fun ω ↦ B s ω ℓ) :=
    fun s hs ℓ ↦ hB_meas s (Nat.lt_succ_iff.mp hs) ℓ
  have hgrad_cont : Continuous grad := continuous_of_lipschitz hL hgradLip
  have htraj_t := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_past x₀ t le_rfl
  have htraj_s := measurable_adaSAMTraj ℱ cfg hgradF_uncurry hB_succ x₀ (t + 1) le_rfl
  have hz_t : Measurable (auxSeq cfg gradF B x₀ t) :=
    (measurable_auxSeq ℱ cfg hgradF_uncurry hB_past x₀ t le_rfl).mono (ℱ.le t) le_rfl
  have hz_s : Measurable (auxSeq cfg gradF B x₀ (t + 1)) :=
    (measurable_auxSeq ℱ cfg hgradF_uncurry hB_succ x₀ (t + 1) le_rfl).mono
      (ℱ.le (t + 1)) le_rfl
  let x : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).params
  let η : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).effStep
  let η' : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ (t + 1) ω).effStep
  let m : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (adaSAMTraj cfg gradF B x₀ t ω).firstMoment
  let s_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ batchGrad gradF (B t ω) (x ω)
  let g_t : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ batchGrad gradF (B t ω) (x ω + samPerturb cfg.rho (s_t ω))
  have hx_m : Measurable x := htraj_t.1.mono (ℱ.le t) le_rfl
  have hη_m : Measurable η := htraj_t.2.2.2.2.mono (ℱ.le t) le_rfl
  have hη'_m : Measurable η' := htraj_s.2.2.2.2.mono (ℱ.le (t + 1)) le_rfl
  have hBt_m : ∀ ℓ, Measurable (fun ω ↦ B t ω ℓ) :=
    fun ℓ ↦ (hB_meas t le_rfl ℓ).mono (ℱ.le (t + 1)) le_rfl
  have hs_m : Measurable s_t := measurable_batchGrad_comp hgradF_uncurry hBt_m hx_m
  have hz_diff_int : Integrable
      (fun ω ↦ ‖auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω‖ ^ 2) P := by
    let C := (((t + 1 : ℕ) : ℝ) + cfg.beta1 / (1 - cfg.beta1)) *
        (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps) +
      ((t : ℝ) + cfg.beta1 / (1 - cfg.beta1)) * (cfg.lr * Real.sqrt (d : ℝ) * G / cfg.eps)
    refine Integrable.of_bound ((hz_s.sub hz_t).norm.pow_const 2).aestronglyMeasurable
      (C ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hn : ‖auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω‖ ≤ C := by
      have htri := norm_add_le
        (auxSeq cfg gradF B x₀ (t + 1) ω - x₀) (x₀ - auxSeq cfg gradF B x₀ t ω)
      rw [sub_add_sub_cancel] at htri
      rw [norm_sub_rev x₀] at htri
      exact htri.trans (add_le_add
        (norm_auxSeq_sub_init_le (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG (t + 1) ω)
        (norm_auxSeq_sub_init_le (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hη_diff_int : Integrable (fun ω ↦ ‖η' ω - η ω‖ ^ 2) P := by
    refine Integrable.of_bound ((hη'_m.sub hη_m).norm.pow_const 2).aestronglyMeasurable
      ((Real.sqrt (d : ℝ) * cfg.eps⁻¹) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbd : ∀ j, |η' ω j - η ω j| ≤ cfg.eps⁻¹ := fun j ↦ by
      have h0 := adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀)
        hcfg hb hεG hG (t + 1) ω j
      have h1 := adaSAMTraj_effStep_succ_le (gradF := gradF) (B := B) (x₀ := x₀)
        hcfg hb hεG hG t ω j
      have h2 := (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
        hcfg hb hεG hG t ω j).2
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_sqrt_card_mul_of_abs_le (inv_nonneg.mpr hcfg.eps_pos.le) hbd) 2
  have hmain_int : Integrable (fun ω ↦ ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2) P :=
    integrable_norm_grad_hadamard_elemSqrt_sq ℱ hgradF_uncurry hL hgradLip hG hG_grad
      hcfg hb hεG hB_past
  have hvar_int : Integrable
      (fun ω ↦ ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) P := by
    have hm : Measurable (fun ω ↦ ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) :=
      ((continuous_hadamard.measurable.comp
        ((hs_m.sub (hgrad_cont.measurable.comp hx_m)).prodMk
          (continuous_elemSqrt.measurable.comp hη_m))).norm).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable
      (cfg.eps⁻¹ * (2 * (Real.sqrt (d : ℝ) * G)) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbd : ‖s_t ω - grad (x ω)‖ ≤ 2 * (Real.sqrt (d : ℝ) * G) := by
      calc ‖s_t ω - grad (x ω)‖
          ≤ ‖s_t ω‖ + ‖grad (x ω)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (d : ℝ) * G + Real.sqrt (d : ℝ) * G :=
            add_le_add (norm_le_sqrt_card_mul_of_abs_le hG0 (abs_batchGrad_le hb hG _ _))
              (norm_le_sqrt_card_mul_of_abs_le hG0 (hG_grad _))
        _ = 2 * (Real.sqrt (d : ℝ) * G) := by ring
    have hpt := (norm_hadamard_elemSqrt_sq_le (s_t ω - grad (x ω))
      (adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t ω)
      (fun j ↦ (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
        hcfg hb hεG hG t ω j).2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
        (inv_nonneg.mpr hcfg.eps_pos.le))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt
  have hvar_bound : ∫ ω, ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P ≤
      σ ^ 2 / ((b : ℝ) * cfg.eps) :=
    integral_norm_hadamard_batchGrad_sub_sq_le ℱ hgradF_uncurry hgradFMeas hL hG0 hcfg.eps_pos
      hG hgradLip hUnbiased hVar hb hBt_m hBt_indep hBt_iid hBt_law htraj_t.1 hη_m
      (adaSAMTraj_effStep_nonneg (gradF := gradF) (B := B) (x₀ := x₀) hcfg hb hεG hG t)
      (fun ω j ↦ (adaSAMTraj_effStep_bounds (gradF := gradF) (B := B) (x₀ := x₀)
        hcfg hb hεG hG t ω j).2)
  have hpt : ∀ ω, (L / 2) * ‖auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω‖ ^ 2 ≤
      (L * G ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) * ‖η' ω - η ω‖ ^ 2 +
        cfg.lr ^ 2 * L *
          (3 * (1 + beta) / (beta * cfg.eps) *
              (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
                L ^ 2 * cfg.rho ^ 2 / cfg.eps +
                ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) +
            (1 + beta) * G ^ 2 * ‖η' ω - η ω‖ ^ 2) := fun ω ↦ by
    have hη₀ : ∀ j, 0 ≤ η ω j := adaSAMTraj_effStep_nonneg hcfg hb hεG hG t ω
    have hηε : ∀ j, η ω j ≤ cfg.eps⁻¹ :=
      fun j ↦ (adaSAMTraj_effStep_bounds hcfg hb hεG hG t ω j).2
    have hsplit : auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω =
        (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) • hadamard (m ω) (η ω - η' ω) -
          cfg.lr • hadamard (g_t ω) (η' ω) :=
      auxSeq_succ_sub hcfg gradF B x₀ t ω
    have h2sq : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 :=
      fun u v ↦ by
        have h0 : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real] at h0
        rw [norm_sub_sq_real]
        linarith
    have hz_step1 := h2sq ((cfg.lr * cfg.beta1 / (1 - cfg.beta1)) • hadamard (m ω) (η ω - η' ω))
      (cfg.lr • hadamard (g_t ω) (η' ω))
    rw [← hsplit] at hz_step1
    have hm_had : ‖(cfg.lr * cfg.beta1 / (1 - cfg.beta1)) • hadamard (m ω) (η ω - η' ω)‖ ^ 2 ≤
        (cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) * G ^ 2 * ‖η' ω - η ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hm2 := norm_hadamard_sq_le_mul_sq hG0 (η ω - η' ω) (m ω)
        (abs_adaSAMTraj_firstMoment_le hcfg hb hG0 hG t ω)
      rw [hadamard_comm, norm_sub_rev (η ω)] at hm2
      calc (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) ^ 2 * ‖hadamard (m ω) (η ω - η' ω)‖ ^ 2
          ≤ (cfg.lr * cfg.beta1 / (1 - cfg.beta1)) ^ 2 * (G ^ 2 * ‖η' ω - η ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)
        _ = (cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) * G ^ 2 * ‖η' ω - η ω‖ ^ 2 := by
            field_simp [hcfg.one_sub_beta1_ne_zero]
    have hg_split : hadamard (g_t ω) (η' ω) =
        hadamard (g_t ω) (η ω) + hadamard (g_t ω) (η' ω - η ω) := by
      rw [← hadamard_add_right, add_sub_cancel]
    have hg_young : ‖hadamard (g_t ω) (η' ω)‖ ^ 2 ≤
        (1 + beta⁻¹) * ‖hadamard (g_t ω) (η ω)‖ ^ 2 +
          (1 + beta) * ‖hadamard (g_t ω) (η' ω - η ω)‖ ^ 2 := by
      rw [hg_split]
      exact norm_add_sq_le_one_add_inv _ _ hbeta
    have hg_diff_eta : ‖hadamard (g_t ω) (η' ω - η ω)‖ ^ 2 ≤ G ^ 2 * ‖η' ω - η ω‖ ^ 2 := by
      simpa only [hadamard_comm] using
        norm_hadamard_sq_le_mul_sq hG0 (η' ω - η ω) (g_t ω) (abs_batchGrad_le hb hG _ _)
    have hg_eta_sq : ‖hadamard (g_t ω) (η ω)‖ ^ 2 ≤
        cfg.eps⁻¹ * ‖hadamard (g_t ω) (elemSqrt (η ω))‖ ^ 2 := by
      have hfac : hadamard (g_t ω) (η ω) =
          hadamard (hadamard (g_t ω) (elemSqrt (η ω))) (elemSqrt (η ω)) := by
        rw [hadamard_assoc, hadamard_elemSqrt_self hη₀]
      rw [hfac]
      exact norm_hadamard_elemSqrt_sq_le _ hη₀ hηε
    have hg_tri : ‖hadamard (g_t ω) (elemSqrt (η ω))‖ ^ 2 ≤
        3 * (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          ‖hadamard (g_t ω - s_t ω) (elemSqrt (η ω))‖ ^ 2) := by
      have hvec : hadamard (g_t ω) (elemSqrt (η ω)) =
          hadamard (grad (x ω)) (elemSqrt (η ω)) +
            hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω)) +
            hadamard (g_t ω - s_t ω) (elemSqrt (η ω)) := by
        rw [← hadamard_add_left, ← hadamard_add_left]
        congr 1
        abel
      rw [hvec]
      exact norm_add_add_sq_le _ _ _
    have hg_sam_norm : ‖g_t ω - s_t ω‖ ≤ L * cfg.rho := by
      calc ‖g_t ω - s_t ω‖
          ≤ L * ‖(x ω + samPerturb cfg.rho (s_t ω)) - x ω‖ :=
            norm_batchGrad_sub_le hb hgradFLip (B t ω) _ _
        _ = L * ‖samPerturb cfg.rho (s_t ω)‖ := by rw [add_sub_cancel_left]
        _ ≤ L * cfg.rho := mul_le_mul_of_nonneg_left (norm_samPerturb_le hcfg.rho_nonneg _) hL
    have hg_sam_sq : ‖hadamard (g_t ω - s_t ω) (elemSqrt (η ω))‖ ^ 2 ≤
        L ^ 2 * cfg.rho ^ 2 / cfg.eps := by
      calc ‖hadamard (g_t ω - s_t ω) (elemSqrt (η ω))‖ ^ 2
          ≤ cfg.eps⁻¹ * ‖g_t ω - s_t ω‖ ^ 2 := norm_hadamard_elemSqrt_sq_le _ hη₀ hηε
        _ ≤ cfg.eps⁻¹ * (L * cfg.rho) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg_sam_norm 2)
              (inv_nonneg.mpr hcfg.eps_pos.le)
        _ = L ^ 2 * cfg.rho ^ 2 / cfg.eps := by ring
    have hg_eta_final : ‖hadamard (g_t ω) (η ω)‖ ^ 2 ≤
        3 / cfg.eps * (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
          L ^ 2 * cfg.rho ^ 2 / cfg.eps +
          ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) := by
      have h1 := hg_eta_sq.trans (mul_le_mul_of_nonneg_left hg_tri (inv_nonneg.mpr hcfg.eps_pos.le))
      have h2 := h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg_sam_sq) zero_le_three)
        (inv_nonneg.mpr hcfg.eps_pos.le))
      exact h2.trans_eq (by ring)
    have hcoeff_eq : (1 + beta⁻¹) * (3 / cfg.eps) = 3 * (1 + beta) / (beta * cfg.eps) := by
      field_simp [hbeta.ne', hcfg.eps_pos.ne']
      ring
    have hg_term : ‖cfg.lr • hadamard (g_t ω) (η' ω)‖ ^ 2 ≤
        cfg.lr ^ 2 * (3 * (1 + beta) / (beta * cfg.eps) *
            (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 + L ^ 2 * cfg.rho ^ 2 / cfg.eps +
              ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) +
          (1 + beta) * G ^ 2 * ‖η' ω - η ω‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hcfg.lr_pos.le, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hcomb := hg_young.trans (add_le_add
        (mul_le_mul_of_nonneg_left hg_eta_final (by positivity))
        (mul_le_mul_of_nonneg_left hg_diff_eta (by positivity)))
      rw [← mul_assoc, hcoeff_eq, ← mul_assoc] at hcomb
      exact hcomb
    calc (L / 2) * ‖auxSeq cfg gradF B x₀ (t + 1) ω - auxSeq cfg gradF B x₀ t ω‖ ^ 2
        ≤ (L / 2) * (2 * ‖(cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
              hadamard (m ω) (η ω - η' ω)‖ ^ 2 +
            2 * ‖cfg.lr • hadamard (g_t ω) (η' ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz_step1 (div_nonneg hL zero_le_two)
      _ = L * ‖(cfg.lr * cfg.beta1 / (1 - cfg.beta1)) •
              hadamard (m ω) (η ω - η' ω)‖ ^ 2 +
            L * ‖cfg.lr • hadamard (g_t ω) (η' ω)‖ ^ 2 := by ring
      _ ≤ L * ((cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) * G ^ 2 * ‖η' ω - η ω‖ ^ 2) +
            L * (cfg.lr ^ 2 * (3 * (1 + beta) / (beta * cfg.eps) *
                (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
                  L ^ 2 * cfg.rho ^ 2 / cfg.eps +
                  ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) +
              (1 + beta) * G ^ 2 * ‖η' ω - η ω‖ ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hm_had hL) (mul_le_mul_of_nonneg_left hg_term hL)
      _ = (L * G ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) * ‖η' ω - η ω‖ ^ 2 +
            cfg.lr ^ 2 * L * (3 * (1 + beta) / (beta * cfg.eps) *
                (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
                  L ^ 2 * cfg.rho ^ 2 / cfg.eps +
                  ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) +
              (1 + beta) * G ^ 2 * ‖η' ω - η ω‖ ^ 2) := by ring
  let rhsFn : Ω → ℝ := fun ω ↦
    (L * G ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) * ‖η' ω - η ω‖ ^ 2 +
      cfg.lr ^ 2 * L * (3 * (1 + beta) / (beta * cfg.eps) *
          (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 + L ^ 2 * cfg.rho ^ 2 / cfg.eps +
            ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) +
        (1 + beta) * G ^ 2 * ‖η' ω - η ω‖ ^ 2)
  have hinner_add : Integrable (fun ω ↦ ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
      L ^ 2 * cfg.rho ^ 2 / cfg.eps) P := hmain_int.add (integrable_const _)
  have hinner_int : Integrable (fun ω ↦ ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 +
      L ^ 2 * cfg.rho ^ 2 / cfg.eps +
      ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) P := hinner_add.add hvar_int
  have hmid_int : Integrable (fun ω ↦ 3 * (1 + beta) / (beta * cfg.eps) *
        (‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 + L ^ 2 * cfg.rho ^ 2 / cfg.eps +
          ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2) +
      (1 + beta) * G ^ 2 * ‖η' ω - η ω‖ ^ 2) P :=
    (hinner_int.const_mul _).add (hη_diff_int.const_mul _)
  have hrhs_int : Integrable rhsFn P := (hη_diff_int.const_mul _).add (hmid_int.const_mul _)
  have hint_mono := integral_mono (hz_diff_int.const_mul (L / 2)) hrhs_int hpt
  rw [integral_const_mul (L / 2)] at hint_mono
  have hrhs_eq : ∫ ω, rhsFn ω ∂P =
      (L * G ^ 2 * cfg.lr ^ 2 * cfg.beta1 ^ 2 / (1 - cfg.beta1) ^ 2) *
          ∫ ω, ‖η' ω - η ω‖ ^ 2 ∂P +
        cfg.lr ^ 2 * L * (3 * (1 + beta) / (beta * cfg.eps) *
            (∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
              L ^ 2 * cfg.rho ^ 2 / cfg.eps +
              ∫ ω, ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P) +
          (1 + beta) * G ^ 2 * ∫ ω, ‖η' ω - η ω‖ ^ 2 ∂P) := by
    dsimp only [rhsFn]
    rw [integral_add (hη_diff_int.const_mul _) (hmid_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (hinner_int.const_mul _) (hη_diff_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add hinner_add hvar_int,
      integral_add hmain_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hrhs_eq] at hint_mono
  refine hint_mono.trans ?_
  have hle_var : 3 * (1 + beta) / (beta * cfg.eps) *
        (∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
          L ^ 2 * cfg.rho ^ 2 / cfg.eps +
          ∫ ω, ‖hadamard (s_t ω - grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P) ≤
      3 * (1 + beta) / (beta * cfg.eps) *
        (∫ ω, ‖hadamard (grad (x ω)) (elemSqrt (η ω))‖ ^ 2 ∂P +
          L ^ 2 * cfg.rho ^ 2 / cfg.eps + σ ^ 2 / ((b : ℝ) * cfg.eps)) := by
    gcongr
    exact div_nonneg (mul_nonneg zero_le_three (by linarith))
      (mul_nonneg hbeta.le hcfg.eps_pos.le)
  gcongr

end StochasticTermBounds

end Papers.arxiv_2303_00565

end
