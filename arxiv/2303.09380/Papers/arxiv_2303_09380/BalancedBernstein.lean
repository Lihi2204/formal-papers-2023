module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Bernhard Farquhar,
   Martin Fuchs, "A small remark on Bernstein's theorem", arXiv:2303.09380 (v1),
   https://arxiv.org/abs/2303.09380. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09380.Caccioppoli

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bernstein-Type Rigidity for Balanced and $\mu$-Balanced Splitting Solutions

Global weighted Hessian integrability and Bernstein-type affine rigidity theorems for balanced and
$\mu$-balanced entire $C^2$ solutions of two-dimensional splitting-type Euler–Lagrange equations,
from Sections 1–3 of Michael Bildhauer, Bernhard Farquhar, and Martin Fuchs, *A small remark on
Bernstein's theorem* (`arXiv:2303.09380v1`).

## Main declarations

* **Global weighted Hessian integrability**:
  `integrable_hessian_directionalEnergyWeight_of_rpow_bound`,
  `integrable_hessian_directionalEnergyWeight_of_linear_bound`.
* **Bernstein-type rigidity for $\mu$-balanced and balanced solutions**:
  `isAffineFun_of_isMuBalanced`, `isAffineFun_of_isBalanced`, `isAffineFun_or_isUnbalanced`.
* **Intended-domain non-vacuity and sharpness**: `intended_domain_witnesses_balancedBernstein`.

## Source correspondence

* `SmallRemarkBernstein.tex`, Section 1 (lines 202–205, 234–237),
  Section 2 (lines 314–413), and Section 3 (lines 416–422):
  `\label{23}`, lines 416–422
  (`integrable_hessian_directionalEnergyWeight_of_rpow_bound`,
  `integrable_hessian_directionalEnergyWeight_of_linear_bound`);
  lines 234–237, 416–422 (`isAffineFun_of_isMuBalanced`);
  lines 202–205, `\label{14}`–`\label{20}` (`isAffineFun_of_isBalanced`,
  `isAffineFun_or_isUnbalanced`);
  `\label{1}`, `\label{21}` (`intended_domain_witnesses_balancedBernstein`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09380

open Filter InnerProductSpace MeasureTheory PaperLib Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Part 1: Pointwise Decay Bounds and Radial Ball Cutoff Estimates -/

private lemma contDiff_one_partialDeriv_of_two {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) : ContDiff ℝ 1 (Curvilinear.partialDeriv i u) := by
  rw [show Curvilinear.partialDeriv i u = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (∇ u) from
    funext fun x ↦ (gradient_apply_eq_partialDeriv u x i).symm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hu.gradient_right (m := 1) (by norm_num))

private lemma continuous_hessian_diag {f₁ f₂ : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    {g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u) (hg : Continuous g) :
    Continuous (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![g x, g x]) := by
  simp_rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hgu := hu.continuous_gradient (by norm_num)
  exact (((hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.continuous_deriv_one.comp
    (π₀.continuous.comp hgu)).mul ((π₀.continuous.comp hg).mul (π₀.continuous.comp hg))).add
    (((hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.continuous_deriv_one.comp
      (π₁.continuous.comp hgu)).mul ((π₁.continuous.comp hg).mul (π₁.continuous.comp hg)))

private lemma continuous_weightedHessian {f₁ f₂ : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    {g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u) (hg : Continuous g)
    (i : Fin 2) (β : ℝ) :
    Continuous (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![g x, g x] *
      directionalEnergyWeight i u x ^ β) :=
  (continuous_hessian_diag hf₁ hf₂ hu hg).mul
    ((contDiff_directionalEnergyWeight hu).continuous.rpow_const fun x ↦
      Or.inl (directionalEnergyWeight_pos i u x).ne')

private lemma integrable_of_forall_ball_integral_le {F : TauCeti.CoordinateSpace 2 → ℝ} {B : ℝ}
    (hF_cont : Continuous F) (hF_nn : ∀ x, 0 ≤ F x)
    (hball : ∀ R > 0, ∫ x in Metric.ball 0 R, F x ≤ B) :
    Integrable F volume := by
  refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖F x‖ₑ ∂volume < ⊤
  let G : ℕ → TauCeti.CoordinateSpace 2 → ENNReal := fun n ↦
    (Metric.ball 0 ((n : ℝ) + 1)).indicator fun x ↦ ENNReal.ofReal (F x)
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦
    (ENNReal.continuous_ofReal.comp hF_cont).measurable.indicator Metric.isOpen_ball.measurableSet
  have hG_mono : Monotone G := fun m n hmn x ↦ Set.indicator_le_indicator_of_subset
    (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)) (fun _ ↦ zero_le) x
  have h_eq : (fun x ↦ ‖F x‖ₑ) = fun x ↦ ⨆ n, G n x := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal (hF_nn x)]
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ x)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine le_trans ?_ (le_iSup (fun k ↦ G k x) n)
    have hmem : x ∈ Metric.ball (0 : TauCeti.CoordinateSpace 2) ((n : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    simp [G, hmem]
  rw [h_eq, lintegral_iSup hG_meas hG_mono]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := B))
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hF_intOn : IntegrableOn F (Metric.ball 0 R) volume :=
    (hF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hF_intOn (Eventually.of_forall hF_nn)]
  exact ENNReal.ofReal_le_ofReal (hball R hR_pos)

private lemma rpow_le_one_of_one_le_nonpos {w β : ℝ} (hw : 1 ≤ w) (hβ : β ≤ 0) : w ^ β ≤ 1 := by
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hw hβ

private lemma directionalEnergyWeight_cross_rpow_le {u : TauCeti.CoordinateSpace 2 → ℝ}
    {i j : Fin 2} {μᵢ μⱼ c ρ α : ℝ} (hμⱼ : 1 < μⱼ) (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hα_lb : -1 / 2 < α) (hα_i : α < -1 + μᵢ / 2) (hα_j : α < 1 / (2 * ρ) - 1)
    (hbound : ∀ x : TauCeti.CoordinateSpace 2,
      |Curvilinear.partialDeriv i u x| ≤ c * (|Curvilinear.partialDeriv j u x| ^ (ρ * μⱼ) + 1))
    (x : TauCeti.CoordinateSpace 2) :
    directionalEnergyWeight i u x ^ (-μᵢ / 2) * directionalEnergyWeight i u x ^ (α + 1) ≤ 1 ∧
      directionalEnergyWeight j u x ^ (-μⱼ / 2) * directionalEnergyWeight i u x ^ (α + 1) ≤
        (1 + 4 * c ^ 2) ^ (α + 1) := by
  let Γᵢ := directionalEnergyWeight i u x
  let Γⱼ := directionalEnergyWeight j u x
  have hΓᵢ_pos := directionalEnergyWeight_pos i u x
  have hΓⱼ_pos := directionalEnergyWeight_pos j u x
  have h1_i := one_le_directionalEnergyWeight i u x
  have h1_j := one_le_directionalEnergyWeight j u x
  have hμⱼ_pos : 0 < μⱼ := by linarith
  have hα1_pos : 0 < α + 1 := by linarith
  constructor
  · rw [← Real.rpow_add hΓᵢ_pos]
    exact rpow_le_one_of_one_le_nonpos h1_i (by linarith)
  · let s := |Curvilinear.partialDeriv j u x|
    have hs_pow : s ^ (ρ * μⱼ) ≤ Γⱼ ^ (ρ * μⱼ / 2) := by
      rw [show s ^ (ρ * μⱼ) = (s ^ 2) ^ (ρ * μⱼ / 2) by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring]
      exact Real.rpow_le_rpow (sq_nonneg s)
        (by dsimp [Γⱼ, s]; rw [directionalEnergyWeight_apply]; linarith) (by positivity)
    have h1_pow : 1 ≤ Γⱼ ^ (ρ * μⱼ / 2) := Real.one_le_rpow h1_j (by positivity)
    have hpd_le : |Curvilinear.partialDeriv i u x| ≤ 2 * c * Γⱼ ^ (ρ * μⱼ / 2) :=
      (hbound x).trans (by nlinarith)
    have hsq_le : |Curvilinear.partialDeriv i u x| ^ 2 ≤ 4 * c ^ 2 * Γⱼ ^ (ρ * μⱼ) := by
      have hmul := mul_self_le_mul_self (abs_nonneg _) hpd_le
      have hrp_sq : (Γⱼ ^ (ρ * μⱼ / 2)) ^ 2 = Γⱼ ^ (ρ * μⱼ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hΓⱼ_pos.le]; congr 1; push_cast; ring
      nlinarith
    have hΓᵢ_le : Γᵢ ≤ (1 + 4 * c ^ 2) * Γⱼ ^ (ρ * μⱼ) := by
      have h1_pow' : 1 ≤ Γⱼ ^ (ρ * μⱼ) := Real.one_le_rpow h1_j (by positivity)
      dsimp [Γᵢ]; rw [directionalEnergyWeight_apply]; nlinarith
    have hΓᵢ_rpow : Γᵢ ^ (α + 1) ≤ (1 + 4 * c ^ 2) ^ (α + 1) * Γⱼ ^ (ρ * μⱼ * (α + 1)) := by
      refine (Real.rpow_le_rpow hΓᵢ_pos.le hΓᵢ_le hα1_pos.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hΓⱼ_pos.le _),
        ← Real.rpow_mul hΓⱼ_pos.le]
    have h_exp_neg : -μⱼ / 2 + ρ * μⱼ * (α + 1) ≤ 0 := by
      have h2ρ : 2 * ρ * (α + 1) < 1 := (lt_div_iff₀' (by positivity)).mp (by linarith)
      nlinarith
    calc Γⱼ ^ (-μⱼ / 2) * Γᵢ ^ (α + 1)
        ≤ Γⱼ ^ (-μⱼ / 2) * ((1 + 4 * c ^ 2) ^ (α + 1) * Γⱼ ^ (ρ * μⱼ * (α + 1))) :=
          mul_le_mul_of_nonneg_left hΓᵢ_rpow (Real.rpow_nonneg hΓⱼ_pos.le _)
      _ = (1 + 4 * c ^ 2) ^ (α + 1) * (Γⱼ ^ (-μⱼ / 2) * Γⱼ ^ (ρ * μⱼ * (α + 1))) := by ring
      _ = (1 + 4 * c ^ 2) ^ (α + 1) * Γⱼ ^ (-μⱼ / 2 + ρ * μⱼ * (α + 1)) := by
          rw [← Real.rpow_add hΓⱼ_pos]
      _ ≤ (1 + 4 * c ^ 2) ^ (α + 1) * 1 :=
          mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_nonpos h1_j h_exp_neg) (by positivity)
      _ = (1 + 4 * c ^ 2) ^ (α + 1) := mul_one _

private lemma integral_ball_hessian_radialBallCutoff_le {f₁ f₂ : ℝ → ℝ}
    {C₁ C₂ μ₁ μ₂ c ρ α : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ} {i j : Fin 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hij : i ≠ j) (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hbound : ∀ x : TauCeti.CoordinateSpace 2,
      |Curvilinear.partialDeriv i u x| ≤
        c * (|Curvilinear.partialDeriv j u x| ^ (ρ * (if j = 0 then μ₁ else μ₂)) + 1))
    (hα : -1 / 2 < α ∧ α < min (-1 + (if i = 0 then μ₁ else μ₂) / 2) (1 / (2 * ρ) - 1))
    {R : ℝ} (hR : 0 < R) :
    let M₀ := (C₁ + C₂) * (1 + (1 + 4 * c ^ 2) ^ (α + 1))
    let K_rhs := 4 * radialBallCutoffGradConst ^ 2 *
      volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * M₀
    IntegrableOn (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (radialBallCutoff R) x, ∇ (radialBallCutoff R) x] *
      radialBallCutoff R x ^ 0 * directionalEnergyWeight i u x ^ (α + 1))
      (Metric.ball 0 (2 * R)) volume ∧
    ∫ x in Metric.ball 0 (2 * R),
      iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (radialBallCutoff R) x, ∇ (radialBallCutoff R) x] *
        radialBallCutoff R x ^ 0 * directionalEnergyWeight i u x ^ (α + 1) ≤ K_rhs := by
  dsimp only
  let η := radialBallCutoff R
  let M₀ := (C₁ + C₂) * (1 + (1 + 4 * c ^ 2) ^ (α + 1))
  let G : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
      η x ^ 0 * directionalEnergyWeight i u x ^ (α + 1)
  have hG_cont : Continuous G := by
    rw [show G = fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
      directionalEnergyWeight i u x ^ (α + 1) from funext fun _ ↦ by dsimp [G]; ring]
    exact continuous_weightedHessian hf₁ hf₂ hu
      ((contDiff_radialBallCutoff R).continuous_gradient (by simp)) i (α + 1)
  have hG_int : IntegrableOn G (Metric.ball 0 (2 * R)) volume :=
    (hG_cont.integrable_of_hasCompactSupport
      ((hasCompactSupport_radialBallCutoff hR).gradient.mono fun x hx h0 ↦ hx <| by
        change G x = 0; dsimp [G]; rw [h0, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
        simp)).integrableOn
  have hpt : ∀ x, G x ≤ (radialBallCutoffGradConst / R) ^ 2 * M₀ := fun x ↦ by
    have hgrad_le : ∀ k : Fin 2, (∇ η x) k * (∇ η x) k ≤ (radialBallCutoffGradConst / R) ^ 2 :=
      fun k ↦ by
        have hnorm : |(∇ η x) k| ≤ ‖∇ η x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ η x) k
        have hk : |(∇ η x) k| ≤ radialBallCutoffGradConst / R :=
          hnorm.trans (norm_gradient_radialBallCutoff_le hR x)
        simpa [sq] using mul_self_le_mul_self (abs_nonneg _) hk
    have hd₁ : deriv (deriv f₁) ((∇ u x) 0) ≤ C₁ * directionalEnergyWeight 0 u x ^ (-μ₁ / 2) := by
      rw [gradient_apply_eq_partialDeriv, directionalEnergyWeight_apply, sq_abs]
      exact (hdecay₁ _).2
    have hd₂ : deriv (deriv f₂) ((∇ u x) 1) ≤ C₂ * directionalEnergyWeight 1 u x ^ (-μ₂ / 2) := by
      rw [gradient_apply_eq_partialDeriv, directionalEnergyWeight_apply, sq_abs]
      exact (hdecay₂ _).2
    have hhess_le : iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] ≤
        (radialBallCutoffGradConst / R) ^ 2 *
          (C₁ * directionalEnergyWeight 0 u x ^ (-μ₁ / 2) +
            C₂ * directionalEnergyWeight 1 u x ^ (-μ₂ / 2)) := by
      rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
      have ht₁ := mul_le_mul hd₁ (hgrad_le 0) (mul_self_nonneg _)
        (mul_nonneg hC₁.le (Real.rpow_nonneg (directionalEnergyWeight_pos 0 u x).le _))
      have ht₂ := mul_le_mul hd₂ (hgrad_le 1) (mul_self_nonneg _)
        (mul_nonneg hC₂.le (Real.rpow_nonneg (directionalEnergyWeight_pos 1 u x).le _))
      linarith
    have hw_sum : (C₁ * directionalEnergyWeight 0 u x ^ (-μ₁ / 2) +
        C₂ * directionalEnergyWeight 1 u x ^ (-μ₂ / 2)) *
        directionalEnergyWeight i u x ^ (α + 1) ≤ M₀ := by
      have hα_i : α < -1 + (if i = 0 then μ₁ else μ₂) / 2 := lt_of_lt_of_le hα.2 (min_le_left _ _)
      have hα_j : α < 1 / (2 * ρ) - 1 := lt_of_lt_of_le hα.2 (min_le_right _ _)
      have hμj : 1 < (if j = 0 then μ₁ else μ₂) := by split_ifs <;> assumption
      obtain ⟨hii, hji⟩ := directionalEnergyWeight_cross_rpow_le hμj hc hρ₀ hα.1 hα_i hα_j hbound x
      have hrp_pos : 0 ≤ (1 + 4 * c ^ 2) ^ (α + 1) := by positivity
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact absurd rfl hij
      · dsimp at hii hji; dsimp [M₀]; nlinarith
      · dsimp at hii hji; dsimp [M₀]; nlinarith
      · exact absurd rfl hij
    dsimp [G]
    rw [pow_zero, mul_one]
    calc iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
          directionalEnergyWeight i u x ^ (α + 1)
        ≤ ((radialBallCutoffGradConst / R) ^ 2 *
            (C₁ * directionalEnergyWeight 0 u x ^ (-μ₁ / 2) +
              C₂ * directionalEnergyWeight 1 u x ^ (-μ₂ / 2))) *
            directionalEnergyWeight i u x ^ (α + 1) :=
          mul_le_mul_of_nonneg_right hhess_le
            (Real.rpow_nonneg (directionalEnergyWeight_pos i u x).le _)
      _ = (radialBallCutoffGradConst / R) ^ 2 *
            ((C₁ * directionalEnergyWeight 0 u x ^ (-μ₁ / 2) +
              C₂ * directionalEnergyWeight 1 u x ^ (-μ₂ / 2)) *
              directionalEnergyWeight i u x ^ (α + 1)) := by ring
      _ ≤ (radialBallCutoffGradConst / R) ^ 2 * M₀ :=
          mul_le_mul_of_nonneg_left hw_sum (sq_nonneg _)
  refine ⟨hG_int, ?_⟩
  have hint_le := setIntegral_mono_on hG_int
    (integrableOn_const (hs := measure_ball_lt_top.ne))
    Metric.isOpen_ball.measurableSet fun x _ ↦ hpt x
  have hvol : volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) (2 * R)) =
      (2 * R) ^ 2 * volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  rw [setIntegral_const, smul_eq_mul, hvol] at hint_le
  exact hint_le.trans_eq (by field_simp [hR.ne']; ring)

/-! ### Part 2: Global Weighted Hessian Integrability -/

/-- Global integrability of the weighted splitting Hessian energy
`D²(splittingDensity f₁ f₂)(∇ u)[∇ ∂ᵢ u, ∇ ∂ᵢ u] * Γᵢ^α` on `ℝ²` under power-decaying strictly
positive second derivatives `0 < fₖ''(t) ≤ Cₖ (1 + t²)^(-μₖ / 2)` (`μₖ > 1`), a cross-directional
power bound `|∂ᵢ u| ≤ c (|∂ⱼ u|^(ρ μⱼ) + 1)` (`i ≠ j`, `0 < ρ`), and exponent
`-1 / 2 < α < min (-1 + μᵢ / 2) (1 / (2 * ρ) - 1)` (which entails `ρ < 1`). -/
theorem integrable_hessian_directionalEnergyWeight_of_rpow_bound {f₁ f₂ : ℝ → ℝ}
    {C₁ C₂ μ₁ μ₂ c ρ α : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ} {i j : Fin 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hij : i ≠ j) (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hbound : ∀ x : TauCeti.CoordinateSpace 2,
      |Curvilinear.partialDeriv i u x| ≤
        c * (|Curvilinear.partialDeriv j u x| ^ (ρ * (if j = 0 then μ₁ else μ₂)) + 1))
    (hα : -1 / 2 < α ∧ α < min (-1 + (if i = 0 then μ₁ else μ₂) / 2) (1 / (2 * ρ) - 1)) :
    Integrable (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (Curvilinear.partialDeriv i u) x, ∇ (Curvilinear.partialDeriv i u) x] *
      directionalEnergyWeight i u x ^ α) volume := by
  let p := Curvilinear.partialDeriv i u
  let F : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ p x] *
      directionalEnergyWeight i u x ^ α
  have hF_cont : Continuous F := continuous_weightedHessian hf₁ hf₂ hu
    ((contDiff_one_partialDeriv_of_two hu i).continuous_gradient one_ne_zero) i α
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg
    (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ (fun t ↦ (hdecay₁ t).1)
      (fun t ↦ (hdecay₂ t).1) (∇ u x) (∇ p x))
    (Real.rpow_nonneg (directionalEnergyWeight_pos i u x).le α)
  let M₀ := (C₁ + C₂) * (1 + (1 + 4 * c ^ 2) ^ (α + 1))
  let K_rhs := 4 * radialBallCutoffGradConst ^ 2 *
    volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * M₀
  refine integrable_of_forall_ball_integral_le hF_cont hF_nn (B := caccioppoliConst 1 α * K_rhs)
    fun R hR ↦ ?_
  let η := radialBallCutoff R
  have hcacc := caccioppoli_ineq (Ω := Metric.ball 0 (2 * R)) (l := 1) Metric.isOpen_ball
    hf₁ hf₂ (fun t ↦ (hdecay₁ t).1) (fun t ↦ (hdecay₂ t).1) hu
    (by rw [isEulerLagrangeSolOn_def]; rw [isEulerLagrangeSol_def] at hsol; exact fun x _ ↦ hsol x)
    le_rfl hα.1 i (contDiff_radialBallCutoff R) (hasCompactSupport_radialBallCutoff hR)
    (tsupport_radialBallCutoff_subset_ball hR) (radialBallCutoff_mem_Icc R)
  obtain ⟨_, hrhs⟩ := integral_ball_hessian_radialBallCutoff_le hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂
    hdecay₁ hdecay₂ hu hij hc hρ₀ hbound hα hR
  let H : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ p x] *
      η x ^ (2 * 1) * directionalEnergyWeight i u x ^ α
  have hH_cont : Continuous H := by
    rw [show H = fun x ↦ F x * η x ^ 2 from funext fun _ ↦ by dsimp [F, H]; ring]
    exact hF_cont.mul ((contDiff_radialBallCutoff R).continuous.pow 2)
  have hH_int : IntegrableOn H (Metric.ball 0 (2 * R)) volume :=
    (hH_cont.integrable_of_hasCompactSupport
      ((hasCompactSupport_radialBallCutoff hR).mono fun x hx h0 ↦ hx <| by
        change H x = 0; dsimp [H, η]; rw [h0]; ring)).integrableOn
  have hlhs : ∫ x in Metric.ball 0 R, F x ≤ ∫ x in Metric.ball 0 (2 * R), H x := by
    rw [show ∫ x in Metric.ball 0 R, F x = ∫ x in Metric.ball 0 R, H x from
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
        have h1 := radialBallCutoff_eq_one_of_mem_closedBall hR (Metric.ball_subset_closedBall hx)
        dsimp [F, H, η]; rw [h1]; ring]
    exact setIntegral_mono_set hH_int
      (Eventually.of_forall fun x ↦ by
        rw [show H x = F x * η x ^ 2 by dsimp [F, H]; ring]
        exact mul_nonneg (hF_nn x) (sq_nonneg _))
      (Eventually.of_forall (Metric.ball_subset_ball (by linarith)))
  exact hlhs.trans (hcacc.trans (mul_le_mul_of_nonneg_left hrhs
    (caccioppoliConst_pos le_rfl hα.1).le))

/-- Global integrability of `D²(splittingDensity f₁ f₂)(∇ u)[∇ ∂₀ u, ∇ ∂₀ u] * Γ₀^α` on `ℝ²` under
a linear partial-derivative bound `|∂₀ u| ≤ m |∂₁ u| + M` (`m, M > 0`) for every exponent
`α ∈ (-1 / 2, min (-1 + μ₁ / 2) (-1 + μ₂ / 2))`. -/
theorem integrable_hessian_directionalEnergyWeight_of_linear_bound {f₁ f₂ : ℝ → ℝ}
    {C₁ C₂ μ₁ μ₂ m M α : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hm : 0 < m) (hM : 0 < M)
    (hbound : ∀ x : TauCeti.CoordinateSpace 2,
      |Curvilinear.partialDeriv 0 u x| ≤ m * |Curvilinear.partialDeriv 1 u x| + M)
    (hα : α ∈ Set.Ioo (-1 / 2) (min (-1 + μ₁ / 2) (-1 + μ₂ / 2))) :
    Integrable (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] *
      directionalEnergyWeight 0 u x ^ α) volume := by
  have hμ₂_pos : 0 < μ₂ := by linarith
  refine integrable_hessian_directionalEnergyWeight_of_rpow_bound (i := 0) (j := 1)
    (c := m + M) (ρ := 1 / μ₂) hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂ hdecay₁ hdecay₂ hu hsol
    (by decide) (by positivity) (by positivity) (fun x ↦ ?_) ?_
  · split_ifs with h10
    · exact absurd h10 (by decide)
    · rw [one_div_mul_cancel hμ₂_pos.ne', Real.rpow_one]
      nlinarith [hbound x, abs_nonneg (Curvilinear.partialDeriv 1 u x)]
  · split_ifs with h00
    · rw [show 1 / (2 * (1 / μ₂)) - 1 = -1 + μ₂ / 2 by field_simp [hμ₂_pos.ne']; ring]
      exact hα
    · exact absurd rfl h00

/-! ### Part 3: Bernstein-Type Rigidity for `μ`-Balanced and Balanced Solutions -/

private lemma isAffineFun_of_rpow_bound {f₁ f₂ : ℝ → ℝ}
    {C₁ C₂ μ₁ μ₂ c ρ : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ} {i j : Fin 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hij : i ≠ j) (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hbound : ∀ x : TauCeti.CoordinateSpace 2,
      |Curvilinear.partialDeriv i u x| ≤
        c * (|Curvilinear.partialDeriv j u x| ^ (ρ * (if j = 0 then μ₁ else μ₂)) + 1)) :
    IsAffineFun u := by
  let μᵢ := if i = 0 then μ₁ else μ₂
  have hμᵢ : 1 < μᵢ := by dsimp [μᵢ]; split_ifs <;> assumption
  have hρ_ub : -1 / 2 < 1 / (2 * ρ) - 1 := by
    have : 1 / 2 < 1 / (2 * ρ) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  let U := min (-1 + μᵢ / 2) (1 / (2 * ρ) - 1)
  have hU : -1 / 2 < U := lt_min (by linarith) hρ_ub
  let α := (-1 / 2 + U) / 2
  have hα : -1 / 2 < α ∧ α < min (-1 + (if i = 0 then μ₁ else μ₂) / 2) (1 / (2 * ρ) - 1) :=
    ⟨by dsimp [α]; linarith, by dsimp [α, U, μᵢ]; linarith⟩
  have hF_int := integrable_hessian_directionalEnergyWeight_of_rpow_bound
    hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂ hdecay₁ hdecay₂ hu hsol hij hc hρ₀ hbound hα
  let p := Curvilinear.partialDeriv i u
  let F : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ p x] *
      directionalEnergyWeight i u x ^ α
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg
    (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ (fun t ↦ (hdecay₁ t).1)
      (fun t ↦ (hdecay₂ t).1) (∇ u x) (∇ p x))
    (Real.rpow_nonneg (directionalEnergyWeight_pos i u x).le α)
  refine isAffineFun_of_setIntegral_ball_hessian_nonpos (α := α) hf₁ hf₂
    (fun t ↦ (hdecay₁ t).1) (fun t ↦ (hdecay₂ t).1) hu hsol i fun r hr ↦ ?_
  let Rseq : ℕ → ℝ := fun n ↦ r + (n : ℝ) + 1
  let K_cs := 2 * ((1 : ℕ) : ℝ) * max 1 (1 / (2 * α + 1))
  let M₀ := (C₁ + C₂) * (1 + (1 + 4 * c ^ 2) ^ (α + 1))
  let K_rhs := 4 * radialBallCutoffGradConst ^ 2 *
    volume.real (Metric.ball (0 : TauCeti.CoordinateSpace 2) 1) * M₀
  let tail : ℕ → TauCeti.CoordinateSpace 2 → ℝ := fun n ↦
    (Metric.ball (0 : TauCeti.CoordinateSpace 2) (Rseq n))ᶜ.indicator F
  have h_le_seq : ∀ n : ℕ, ∫ x in Metric.ball 0 r, F x ≤
      K_cs * Real.sqrt (∫ x, tail n x) * Real.sqrt K_rhs := fun n ↦ by
    let R := Rseq n
    have hR : 0 < R := by dsimp [R, Rseq]; positivity
    let Ω := Metric.ball (0 : TauCeti.CoordinateSpace 2) (2 * R)
    let η := radialBallCutoff R
    have hsol_Ω : IsEulerLagrangeSolOn Ω (splittingDensity f₁ f₂) u := by
      rw [isEulerLagrangeSolOn_def]; rw [isEulerLagrangeSol_def] at hsol; exact fun x _ ↦ hsol x
    have hcs := caccioppoli_cauchy_schwarz_support_grad (Ω := Ω) (l := 1) (α := α)
      Metric.isOpen_ball hf₁ hf₂ (fun t ↦ (hdecay₁ t).1) (fun t ↦ (hdecay₂ t).1) hu hsol_Ω
      le_rfl hα.1 i (contDiff_radialBallCutoff R) (hasCompactSupport_radialBallCutoff hR)
      (tsupport_radialBallCutoff_subset_ball hR) (radialBallCutoff_mem_Icc R)
    let H : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦
      iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ p x, ∇ p x] *
        η x ^ (2 * 1) * directionalEnergyWeight i u x ^ α
    have hH_le_F : ∀ x, H x ≤ F x := fun x ↦ by
      rw [show H x = F x * η x ^ 2 by dsimp [F, H]; ring]
      exact mul_le_of_le_one_right (hF_nn x)
        (pow_le_one₀ (radialBallCutoff_mem_Icc R x).1 (radialBallCutoff_mem_Icc R x).2)
    have hH_nn : ∀ x, 0 ≤ H x := fun x ↦ by
      rw [show H x = F x * η x ^ 2 by dsimp [F, H]; ring]
      exact mul_nonneg (hF_nn x) (sq_nonneg _)
    have hH_int : Integrable H volume := hF_int.mono'
      (((continuous_weightedHessian hf₁ hf₂ hu
        ((contDiff_one_partialDeriv_of_two hu i).continuous_gradient one_ne_zero) i α).mul
          ((contDiff_radialBallCutoff R).continuous.pow 2)).aestronglyMeasurable.congr
            (Eventually.of_forall fun x ↦ by dsimp [F, H]; ring))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn x)]; exact hH_le_F x)
    have hlhs : ∫ x in Metric.ball 0 r, F x ≤ ∫ x in Ω, H x := by
      rw [show ∫ x in Metric.ball 0 r, F x = ∫ x in Metric.ball 0 r, H x from
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
          have hxR : x ∈ Metric.closedBall 0 R := Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by dsimp [R, Rseq]; linarith) hx)
          have h1 := radialBallCutoff_eq_one_of_mem_closedBall hR hxR
          dsimp [F, H, η]; rw [h1]; ring]
      exact setIntegral_mono_set hH_int.integrableOn (Eventually.of_forall hH_nn)
        (Eventually.of_forall (Metric.ball_subset_ball (by dsimp [R, Rseq]; linarith)))
    have hsupp_sub : Ω ∩ Function.support (∇ η) ⊆ (Metric.ball 0 R)ᶜ := fun x hx hx_in ↦
      (support_gradient_radialBallCutoff_subset_annulus hR hx.2).2 hx_in
    have hA_le : ∫ x in Ω ∩ Function.support (∇ η), H x ≤ ∫ x, tail n x := by
      calc ∫ x in Ω ∩ Function.support (∇ η), H x
          ≤ ∫ x in Ω ∩ Function.support (∇ η), F x :=
            integral_mono hH_int.integrableOn hF_int.integrableOn hH_le_F
        _ ≤ ∫ x in (Metric.ball 0 R)ᶜ, F x :=
            setIntegral_mono_set hF_int.integrableOn (Eventually.of_forall hF_nn)
              (Eventually.of_forall hsupp_sub)
        _ = ∫ x, tail n x := (integral_indicator Metric.isOpen_ball.measurableSet.compl).symm
    obtain ⟨hG_int, hB_bound⟩ := integral_ball_hessian_radialBallCutoff_le hf₁ hf₂
      hC₁ hC₂ hμ₁ hμ₂ hdecay₁ hdecay₂ hu hij hc hρ₀ hbound hα hR
    have hB_le : ∫ x in Ω ∩ Function.support (∇ η),
        iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
          η x ^ (2 * 1 - 2) * directionalEnergyWeight i u x ^ (α + 1) ≤ K_rhs :=
      (setIntegral_mono_set hG_int
        (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg
          (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ (fun t ↦ (hdecay₁ t).1)
            (fun t ↦ (hdecay₂ t).1) (∇ u x) (∇ η x)) (by simp))
          (Real.rpow_nonneg (directionalEnergyWeight_pos i u x).le _))
        (Eventually.of_forall Set.inter_subset_left)).trans hB_bound
    have hK_nn : 0 ≤ K_cs := mul_nonneg (by positivity)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
    dsimp only [K_cs, H, η, Ω, p] at hcs hA_le hB_le hK_nn hlhs ⊢
    exact hlhs.trans (hcs.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA_le) hK_nn)
      (Real.sqrt_le_sqrt hB_le) (Real.sqrt_nonneg _) (mul_nonneg hK_nn (Real.sqrt_nonneg _))))
  have htail_lim : Tendsto (fun n ↦ ∫ x, tail n x) atTop (𝓝 (0 : ℝ)) := by
    have hdct := tendsto_integral_of_dominated_convergence (F := tail) (f := fun _ ↦ (0 : ℝ)) F
      (fun n ↦ hF_int.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
      hF_int
      (fun n ↦ Eventually.of_forall fun x ↦ (norm_indicator_le_norm_self _ x).trans_eq
        (by rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn x)]))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hx_in : x ∈ Metric.ball (0 : TauCeti.CoordinateSpace 2) (Rseq n) := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [Rseq]
          linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx_in) F).symm)
    rwa [integral_zero] at hdct
  have hrhs_lim : Tendsto (fun n ↦ K_cs * Real.sqrt (∫ x, tail n x) * Real.sqrt K_rhs)
      atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using
      ((tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp htail_lim)).mul
        tendsto_const_nhds)
  exact ge_of_tendsto' hrhs_lim h_le_seq

/-- Every `(μ₁, μ₂)`-balanced entire `C²` solution `u : ℝ² → ℝ` of the splitting Euler–Lagrange
equation `div(D(splittingDensity f₁ f₂)(∇ u)) = 0` under strictly positive power-decaying second
derivatives `0 < fᵢ''(t) ≤ Cᵢ (1 + t²)^(-μᵢ / 2)` (`Cᵢ > 0`, `μᵢ > 1`) is affine. -/
theorem isAffineFun_of_isMuBalanced {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hbal : IsMuBalanced μ₁ μ₂ u) :
    IsAffineFun u := by
  rw [isMuBalanced_def] at hbal
  rcases hbal with ⟨c, hc, ρ, hρ, h01⟩ | ⟨c, hc, ρ, hρ, h10⟩
  · exact isAffineFun_of_rpow_bound (i := 0) (j := 1) hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂
      hdecay₁ hdecay₂ hu hsol (by decide)
      hc (lt_trans (div_pos one_pos (by linarith)) hρ.1) hρ.2 fun x ↦ by simpa using h01 x
  · exact isAffineFun_of_rpow_bound (i := 1) (j := 0) hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂
      hdecay₁ hdecay₂ hu hsol (by decide)
      hc (lt_trans (div_pos one_pos (by linarith)) hρ.1) hρ.2 fun x ↦ by simpa using h10 x

/-- Every balanced entire `C²` solution `u : ℝ² → ℝ` of the splitting Euler–Lagrange equation
`div(D(splittingDensity f₁ f₂)(∇ u)) = 0` under strictly positive power-decaying second derivatives
`0 < fᵢ''(t) ≤ Cᵢ (1 + t²)^(-μᵢ / 2)` (`Cᵢ > 0`, `μᵢ > 1`) is affine. -/
theorem isAffineFun_of_isBalanced {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hbal : IsBalanced u) :
    IsAffineFun u :=
  isAffineFun_of_isMuBalanced hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂ hdecay₁ hdecay₂ hu hsol
    (hbal.isMuBalanced hμ₁ hμ₂ (hu.of_le (by norm_num)))

/-- Dichotomy for entire `C²` solutions of the splitting Euler–Lagrange equation
`div(D(splittingDensity f₁ f₂)(∇ u)) = 0` under strictly positive power-decaying second derivatives
`0 < fᵢ''(t) ≤ Cᵢ (1 + t²)^(-μᵢ / 2)` (`Cᵢ > 0`, `μᵢ > 1`): every entire solution `u` is either
affine or unbalanced. -/
theorem isAffineFun_or_isUnbalanced {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ}
    {u : TauCeti.CoordinateSpace 2 → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧
      deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧
      deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u) :
    IsAffineFun u ∨ IsUnbalanced u := by
  by_cases hunb : IsUnbalanced u
  · exact Or.inr hunb
  · exact Or.inl (isAffineFun_of_isBalanced hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂ hdecay₁ hdecay₂ hu hsol
      (isBalanced_iff_not_isUnbalanced.mpr hunb))

/-! ### Part 4: Intended-Domain Witnesses and Dichotomy Sharpness -/

/-- Joint non-vacuity and sharpness witness for the splitting area density
`splittingDensity oneDimAreaDensity oneDimAreaDensity` (`C₁ = C₂ = 1`, `μ₁ = μ₂ = 3`): the
non-constant affine solution `u₁ = bilinearSolution 0 2 (-3) 5` is balanced, `(3, 3)`-balanced,
and affine, whereas the hyperbolic paraboloid solution `u₂ = bilinearSolution 1 2 (-3) 5` is
unbalanced, not `(3, 3)`-balanced, and not affine. -/
theorem intended_domain_witnesses_balancedBernstein :
    let u₁ : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 0 2 (-3) 5
    let u₂ : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 1 2 (-3) 5
    ContDiff ℝ 2 oneDimAreaDensity ∧
    (∀ t : ℝ, 0 < deriv (deriv oneDimAreaDensity) t ∧
      deriv (deriv oneDimAreaDensity) t ≤ 1 * (1 + t ^ 2) ^ (-(3 : ℝ) / 2)) ∧
    ContDiff ℝ 2 u₁ ∧
    IsEulerLagrangeSol (splittingDensity oneDimAreaDensity oneDimAreaDensity) u₁ ∧
    IsBalanced u₁ ∧ IsMuBalanced 3 3 u₁ ∧ IsAffineFun u₁ ∧ u₁ 0 ≠ u₁ (coordPt 1 0) ∧
    ContDiff ℝ 2 u₂ ∧
    IsEulerLagrangeSol (splittingDensity oneDimAreaDensity oneDimAreaDensity) u₂ ∧
    IsUnbalanced u₂ ∧ ¬ IsMuBalanced 3 3 u₂ ∧ ¬ IsAffineFun u₂ := by
  dsimp only
  let u₁ : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 0 2 (-3) 5
  let u₂ : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 1 2 (-3) 5
  have hd : ∀ t : ℝ, 0 < deriv (deriv oneDimAreaDensity) t ∧
      deriv (deriv oneDimAreaDensity) t ≤ 1 * (1 + t ^ 2) ^ (-(3 : ℝ) / 2) :=
    fun t ↦ ⟨deriv_deriv_oneDimAreaDensity_pos t, deriv_deriv_oneDimAreaDensity_le t⟩
  have hbal₁ : IsBalanced u₁ := by
    rw [isBalanced_iff_linear_bound (contDiff_bilinearSolution 0 2 (-3) 5)]
    refine Or.inl ⟨1, zero_lt_one, 2, zero_lt_two, fun x ↦ ?_⟩
    rw [partialDeriv_bilinearSolution_zero, zero_mul, zero_add, abs_of_pos zero_lt_two]
    linarith [abs_nonneg (Curvilinear.partialDeriv 1 u₁ x)]
  have hnot_aff₂ : ¬ IsAffineFun u₂ := mt isAffineFun_bilinearSolution_iff.mp one_ne_zero
  have hnot_mu₂ : ¬ IsMuBalanced 3 3 u₂ := fun hmu ↦ hnot_aff₂
    (isAffineFun_of_isMuBalanced contDiff_oneDimAreaDensity contDiff_oneDimAreaDensity
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) hd hd
      (contDiff_bilinearSolution 1 2 (-3) 5)
      (isEulerLagrangeSol_bilinearSolution contDiff_oneDimAreaDensity
        contDiff_oneDimAreaDensity 1 2 (-3) 5) hmu)
  refine ⟨contDiff_oneDimAreaDensity, hd, contDiff_bilinearSolution 0 2 (-3) 5,
    isEulerLagrangeSol_bilinearSolution contDiff_oneDimAreaDensity
      contDiff_oneDimAreaDensity 0 2 (-3) 5,
    hbal₁, hbal₁.isMuBalanced (by norm_num) (by norm_num) (contDiff_bilinearSolution 0 2 (-3) 5),
    isAffineFun_bilinearSolution_iff.mpr rfl, ?_, contDiff_bilinearSolution 1 2 (-3) 5,
    isEulerLagrangeSol_bilinearSolution contDiff_oneDimAreaDensity
      contDiff_oneDimAreaDensity 1 2 (-3) 5,
    isUnbalanced_bilinearSolution_of_ne_zero one_ne_zero, hnot_mu₂, hnot_aff₂⟩
  simp

end Papers.arxiv_2303_09380

end
