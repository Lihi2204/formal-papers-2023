/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valdines Leite de Sousa Junior, Lucas Vidal
   de Meireles, Samara Costa Lima, Gilson do Nascimento Silva, "Local convergence of an inexact
   proximal algorithm for weakly convex functions", arXiv:2308.02014,
   https://arxiv.org/abs/2308.02014v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02014.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Convexity Criteria, Nonconvex Example, Joint Witness, and Complexity Bound

Formalizes sufficient criteria for local convexity of the Moreau envelope (via firm nonexpansiveness
of the proximal mapping in the convex case and Lipschitz localization of `[∂f]⁻¹`), the explicit
1D nonconvex weakly convex example with a locally convex Moreau envelope, a 2D joint non-vacuity
witness inhabiting all convergence and complexity hypotheses, the adjacent-pair averaging lemma,
and the `O(ε⁻²)` iteration-complexity bound for Algorithm 1.

## Main declarations

- `Papers.arxiv_2308_02014.remark_4_1_monotone_gradient`,
  `Papers.arxiv_2308_02014.remark_4_1_convexOn_moreauEnvelope`,
  `Papers.arxiv_2308_02014.remark_4_1_convex`.
- `Papers.arxiv_2308_02014.remark_4_2_lipschitz_localization_monotone`,
  `Papers.arxiv_2308_02014.remark_4_2_lipschitz_localization_nhds`.
- `Papers.arxiv_2308_02014.example41Fun`, `Papers.arxiv_2308_02014.example41Fun_def`,
  `Papers.arxiv_2308_02014.example41Fun_apply`, `Papers.arxiv_2308_02014.example_4_1`.
- `Papers.arxiv_2308_02014.example_4_1_joint_nonvacuity_witness`.
- `Papers.arxiv_2308_02014.lemma_4_4`.
- `Papers.arxiv_2308_02014.theorem_4_2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02014v1`):
- Convex Moreau envelope monotonicity and convexity: `remark_4_1_monotone_gradient`,
  `remark_4_1_convexOn_moreauEnvelope`, `remark_4_1_convex`.
- Nonconvex weakly convex example: `example41Fun`, `example_4_1`, and the 2D
  non-stationary witness `example_4_1_joint_nonvacuity_witness`.
- Lipschitz localization of `[∂f]⁻¹`: `remark_4_2_lipschitz_localization_monotone`,
  `remark_4_2_lipschitz_localization_nhds`.
- Adjacent-pair averaging lemma: `lemma_4_4`.
- Iteration-complexity bound: `theorem_4_2`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2308_02014

/-! ### Local Convexity Criteria for the Moreau Envelope -/

section LocalConvexityCriteria

/-- Monotonicity of `∇ (TauCeti.moreauEnvelope f lam)` on `U` whenever `TauCeti.proximalMap f lam`
is `1`-Lipschitz on `U` and `∇ (TauCeti.moreauEnvelope f lam) x = λ⁻¹ • (x - P_λ f x)` on `U`. -/
theorem remark_4_1_monotone_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ≥0}
    (hlip : LipschitzOnWith 1 (TauCeti.proximalMap f lam) U)
    (hgrad : ∀ x ∈ U, ∇ (TauCeti.moreauEnvelope f lam) x =
      (lam : ℝ)⁻¹ • (x - TauCeti.proximalMap f lam x)) :
    ∀ z ∈ U, ∀ w ∈ U,
      0 ≤ ⟪∇ (TauCeti.moreauEnvelope f lam) z - ∇ (TauCeti.moreauEnvelope f lam) w, z - w⟫ := by
  intro z hz w hw
  rw [hgrad z hz, hgrad w hw,
    show (lam : ℝ)⁻¹ • (z - TauCeti.proximalMap f lam z) -
        (lam : ℝ)⁻¹ • (w - TauCeti.proximalMap f lam w) =
      (lam : ℝ)⁻¹ • ((z - w) -
        (TauCeti.proximalMap f lam z - TauCeti.proximalMap f lam w)) by module,
    real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have hp_lip : ‖TauCeti.proximalMap f lam z - TauCeti.proximalMap f lam w‖ ≤ ‖z - w‖ := by
    have hdist := hlip.dist_le_mul z hz w hw
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hdist
  have hinner : ⟪TauCeti.proximalMap f lam z - TauCeti.proximalMap f lam w, z - w⟫ ≤
      ‖z - w‖ ^ 2 := by
    calc ⟪TauCeti.proximalMap f lam z - TauCeti.proximalMap f lam w, z - w⟫
        ≤ ‖TauCeti.proximalMap f lam z - TauCeti.proximalMap f lam w‖ * ‖z - w‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖z - w‖ * ‖z - w‖ := mul_le_mul_of_nonneg_right hp_lip (norm_nonneg _)
      _ = ‖z - w‖ ^ 2 := (sq _).symm
  exact mul_nonneg (inv_nonneg.2 lam.coe_nonneg) (sub_nonneg.2 hinner)

/-- Convexity of `TauCeti.moreauEnvelope f lam` on a convex set `U` whenever
`TauCeti.proximalMap f lam` is `1`-Lipschitz on `U` and
`HasGradientAt (TauCeti.moreauEnvelope f lam) (λ⁻¹ • (x - P_λ f x)) x` on `U`. -/
theorem remark_4_1_convexOn_moreauEnvelope {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ≥0} (hU : Convex ℝ U)
    (hlip : LipschitzOnWith 1 (TauCeti.proximalMap f lam) U)
    (hgrad : ∀ x ∈ U, HasGradientAt (TauCeti.moreauEnvelope f lam)
      ((lam : ℝ)⁻¹ • (x - TauCeti.proximalMap f lam x)) x) :
    ConvexOn ℝ U (TauCeti.moreauEnvelope f lam) := by
  refine NonsmoothOptimization.convexOn_of_monotone_gradient hU hgrad fun z hz w hw ↦ ?_
  rw [← (hgrad z hz).gradient, ← (hgrad w hw).gradient]
  exact remark_4_1_monotone_gradient hlip (fun x hx ↦ (hgrad x hx).gradient) z hz w hw

/-- For any proper lower semicontinuous convex functional `f : EuclideanSpace ℝ (Fin n) → EReal`
(`NonsmoothOptimization.IsErealWeaklyConvex 0 f`) and `lam > 0`,
`∇ (TauCeti.moreauEnvelope f lam)` is monotone and `TauCeti.moreauEnvelope f lam` is convex on
every convex set `U`. -/
theorem remark_4_1_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : NonsmoothOptimization.IsErealWeaklyConvex 0 f) {lam : ℝ≥0} (hlam : 0 < lam)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U) :
    (∀ z ∈ U, ∀ w ∈ U,
      0 ≤ ⟪∇ (TauCeti.moreauEnvelope f lam) z - ∇ (TauCeti.moreauEnvelope f lam) w, z - w⟫) ∧
      ConvexOn ℝ U (TauCeti.moreauEnvelope f lam) := by
  have h0l : 0 < 1 - (0 : ℝ) * (lam : ℝ) := by norm_num
  have hlip_univ := NonsmoothOptimization.lipschitzWith_proximalMap_of_isErealWeaklyConvex
    hprop hlsc hconv hlam h0l
  have hlip : LipschitzOnWith 1 (TauCeti.proximalMap f lam) U := by
    have h1 : Real.toNNReal (1 - (0 : ℝ) * (lam : ℝ))⁻¹ = 1 := by norm_num
    rw [h1] at hlip_univ
    exact hlip_univ.lipschitzOnWith.mono (Set.subset_univ U)
  have hgrad : ∀ x ∈ U, HasGradientAt (TauCeti.moreauEnvelope f lam)
      ((lam : ℝ)⁻¹ • (x - TauCeti.proximalMap f lam x)) x :=
    fun x _ ↦ NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hconv hlam h0l x
  exact ⟨remark_4_1_monotone_gradient hlip (fun x hx ↦ (hgrad x hx).gradient),
    remark_4_1_convexOn_moreauEnvelope hU hlip hgrad⟩

/-- If `[∂f]⁻¹` admits a `κ`-Lipschitz localization `s` on a dual neighborhood `V` with `κ ≤ λ`
such that `∇ (e_λ f)` maps a convex primal set `U` into `V`, `s (∇ (e_λ f) z) = P_λ f z` on `U`,
and `HasGradientAt (e_λ f) (λ⁻¹ • (z - P_λ f z)) z` on `U`, then `∇ (e_λ f)` is monotone on `U`
and `e_λ f` is convex on `U`. -/
theorem remark_4_2_lipschitz_localization_monotone {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    {lam κ : ℝ≥0} (hκ : (κ : ℝ) ≤ (lam : ℝ))
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs_lip : LipschitzOnWith κ s V)
    (hgrad_mem : ∀ z ∈ U, ∇ (TauCeti.moreauEnvelope f lam) z ∈ V)
    (hs_eq : ∀ z ∈ U, s (∇ (TauCeti.moreauEnvelope f lam) z) = TauCeti.proximalMap f lam z)
    (hgrad : ∀ z ∈ U, HasGradientAt (TauCeti.moreauEnvelope f lam)
      ((lam : ℝ)⁻¹ • (z - TauCeti.proximalMap f lam z)) z) :
    (∀ z ∈ U, ∀ w ∈ U,
      0 ≤ ⟪∇ (TauCeti.moreauEnvelope f lam) z - ∇ (TauCeti.moreauEnvelope f lam) w, z - w⟫) ∧
      ConvexOn ℝ U (TauCeti.moreauEnvelope f lam) := by
  have hmono : ∀ z ∈ U, ∀ w ∈ U,
      0 ≤ ⟪∇ (TauCeti.moreauEnvelope f lam) z - ∇ (TauCeti.moreauEnvelope f lam) w, z - w⟫ := by
    intro z hz w hw
    rcases eq_or_lt_of_le lam.coe_nonneg with hlam0 | hlam_pos
    · have hgz : ∇ (TauCeti.moreauEnvelope f lam) z = 0 := by
        rw [(hgrad z hz).gradient, ← hlam0, inv_zero, zero_smul]
      have hgw : ∇ (TauCeti.moreauEnvelope f lam) w = 0 := by
        rw [(hgrad w hw).gradient, ← hlam0, inv_zero, zero_smul]
      rw [hgz, hgw, sub_self, inner_zero_left]
    · set gz := ∇ (TauCeti.moreauEnvelope f lam) z
      set gw := ∇ (TauCeti.moreauEnvelope f lam) w
      have hgz_def : gz = ∇ (TauCeti.moreauEnvelope f lam) z := rfl
      have hgw_def : gw = ∇ (TauCeti.moreauEnvelope f lam) w := rfl
      have hz_eq : z = s gz + (lam : ℝ) • gz := by
        have h1 : gz = (lam : ℝ)⁻¹ • (z - s gz) := by
          rw [hgz_def, hs_eq z hz]
          exact (hgrad z hz).gradient
        have h2 : (lam : ℝ) • gz = z - s gz := by
          calc (lam : ℝ) • gz = (lam : ℝ) • ((lam : ℝ)⁻¹ • (z - s gz)) := by rw [← h1]
            _ = z - s gz := smul_inv_smul₀ hlam_pos.ne' (z - s gz)
        calc z = (z - s gz) + s gz := by abel
          _ = (lam : ℝ) • gz + s gz := by rw [h2]
          _ = s gz + (lam : ℝ) • gz := by abel
      have hw_eq : w = s gw + (lam : ℝ) • gw := by
        have h1 : gw = (lam : ℝ)⁻¹ • (w - s gw) := by
          rw [hgw_def, hs_eq w hw]
          exact (hgrad w hw).gradient
        have h2 : (lam : ℝ) • gw = w - s gw := by
          calc (lam : ℝ) • gw = (lam : ℝ) • ((lam : ℝ)⁻¹ • (w - s gw)) := by rw [← h1]
            _ = w - s gw := smul_inv_smul₀ hlam_pos.ne' (w - s gw)
        calc w = (w - s gw) + s gw := by abel
          _ = (lam : ℝ) • gw + s gw := by rw [h2]
          _ = s gw + (lam : ℝ) • gw := by abel
      have hzw : z - w = (lam : ℝ) • (gz - gw) + (s gz - s gw) := by
        rw [hz_eq, hw_eq]
        module
      have hlip_s : ‖s gz - s gw‖ ≤ (κ : ℝ) * ‖gz - gw‖ := by
        have hd := hs_lip.dist_le_mul gz (hgrad_mem z hz) gw (hgrad_mem w hw)
        simpa only [dist_eq_norm] using hd
      have hcs : -⟪gz - gw, s gz - s gw⟫ ≤ (κ : ℝ) * ‖gz - gw‖ ^ 2 := by
        calc -⟪gz - gw, s gz - s gw⟫
            = ⟪gz - gw, -(s gz - s gw)⟫ := (inner_neg_right _ _).symm
          _ ≤ ‖gz - gw‖ * ‖-(s gz - s gw)‖ := real_inner_le_norm _ _
          _ = ‖gz - gw‖ * ‖s gz - s gw‖ := by rw [norm_neg]
          _ ≤ ‖gz - gw‖ * ((κ : ℝ) * ‖gz - gw‖) :=
              mul_le_mul_of_nonneg_left hlip_s (norm_nonneg _)
          _ = (κ : ℝ) * ‖gz - gw‖ ^ 2 := by ring
      rw [hzw, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [mul_nonneg (sub_nonneg.2 hκ) (sq_nonneg ‖gz - gw‖)]
  refine ⟨hmono, NonsmoothOptimization.convexOn_of_monotone_gradient hU hgrad fun z hz w hw ↦ ?_⟩
  rw [← (hgrad z hz).gradient, ← (hgrad w hw).gradient]
  exact hmono z hz w hw

/-- Neighborhood Lipschitz localization criterion (Remark 4.2): if `f` is proper, lower
semicontinuous, and `ρ`-weakly convex (`ρ > 0`), and `[∂f]⁻¹` admits a `κ`-Lipschitz localization
`s` at `(0, x̄)` on neighborhoods `V ∈ 𝓝 0` and `U ∈ 𝓝 x̄` (`s 0 = x̄` and
`v ∈ ∂f(p) ↔ p = s v` for all `v ∈ V, p ∈ U`), then for any `κ ≤ λ < 1 / ρ` (`0 < λ`) there
exists `r > 0` such that `e_λ f` is convex on `B[x̄, r]`. -/
theorem remark_4_2_lipschitz_localization_nhds {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    {ρ : ℝ} (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f) (hρ : 0 < ρ)
    {xbar : EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 xbar)
    (hV : V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)))
    {κ : ℝ≥0} {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs_lip : LipschitzOnWith κ s V) (hs0 : s 0 = xbar)
    (hs_loc : ∀ v ∈ V, ∀ p ∈ U, v ∈ VariationalAnalysis.innerLimitingSubdiff f p ↔ p = s v)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / ρ) (hκ : (κ : ℝ) ≤ (lam : ℝ)) :
    ∃ r > 0, Metric.closedBall xbar r ⊆ U ∧
      ConvexOn ℝ (Metric.closedBall xbar r) (TauCeti.moreauEnvelope f lam) := by
  have hρl : 0 < 1 - ρ * (lam : ℝ) := by
    have hmul : (lam : ℝ) * ρ < 1 := (lt_div_iff₀ hρ).1 hlam_lt
    linarith
  have hstat_xbar : IsStationary f xbar := by
    rw [isStationary_iff, hs_loc 0 (mem_of_mem_nhds hV) xbar (mem_of_mem_nhds hU)]
    exact hs0.symm
  have hprox_xbar : TauCeti.proximalMap f lam xbar = xbar :=
    ((NonsmoothOptimization.eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl).2 (by
        simpa [sub_self, smul_zero, isStationary_iff] using hstat_xbar)).symm
  have hgrad_xbar : ∇ (TauCeti.moreauEnvelope f lam) xbar = 0 := by
    rw [NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl xbar, hprox_xbar, sub_self, smul_zero]
  have hprox_cont : Continuous (TauCeti.proximalMap f lam) :=
    (NonsmoothOptimization.lipschitzWith_proximalMap_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl).continuous
  have hgrad_cont : Continuous (∇ (TauCeti.moreauEnvelope f lam)) :=
    (NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl).continuous
  have hnhds : U ∩ (TauCeti.proximalMap f lam ⁻¹' U ∩
      ∇ (TauCeti.moreauEnvelope f lam) ⁻¹' V) ∈ 𝓝 xbar :=
    Filter.inter_mem hU (Filter.inter_mem
      (hprox_cont.continuousAt.preimage_mem_nhds (by rw [hprox_xbar]; exact hU))
      (hgrad_cont.continuousAt.preimage_mem_nhds (by rw [hgrad_xbar]; exact hV)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  refine ⟨r, hr_pos, fun z hz ↦ (hr_sub hz).1, ?_⟩
  refine (remark_4_2_lipschitz_localization_monotone (convex_closedBall xbar r) hκ hs_lip
    (fun z hz ↦ (hr_sub hz).2.2) (fun z hz ↦ ?_)
    (fun z _ ↦ NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl z)).2
  have hv_mem : ∇ (TauCeti.moreauEnvelope f lam) z ∈ V := (hr_sub hz).2.2
  have hp_mem : TauCeti.proximalMap f lam z ∈ U := (hr_sub hz).2.1
  have hsub_mem : ∇ (TauCeti.moreauEnvelope f lam) z ∈
      VariationalAnalysis.innerLimitingSubdiff f (TauCeti.proximalMap f lam z) := by
    rw [NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl z]
    exact NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff
      hprop hlsc hwc hlam_pos hρl z
  exact ((hs_loc _ hv_mem _ hp_mem).1 hsub_mem).symm

end LocalConvexityCriteria

/-! ### Explicit Nonconvex Example and 2D Joint Non-Vacuity Witness -/

section ExampleAndWitness

/-- Scalar objective `x ↦ max (2 - x ^ 2) (x ^ 2)` of the nonconvex Moreau-regularization
example. -/
def example41Fun (x : ℝ) : ℝ :=
  max (2 - x ^ 2) (x ^ 2)

/-- Definitional unfolding of `example41Fun`. -/
theorem example41Fun_def (x : ℝ) :
    example41Fun x = max (2 - x ^ 2) (x ^ 2) := rfl

/-- Evaluation rule for `example41Fun`. -/
@[simp, grind =]
theorem example41Fun_apply (x : ℝ) :
    example41Fun x = max (2 - x ^ 2) (x ^ 2) := rfl

private lemma continuous_example41Fun : Continuous example41Fun :=
  (continuous_const.sub (continuous_pow 2)).max (continuous_pow 2)

private lemma one_le_example41Fun (x : ℝ) : 1 ≤ example41Fun x := by
  rw [example41Fun_apply, le_max_iff]
  by_cases hx : x ^ 2 ≤ 1
  · left; linarith
  · right; linarith

private lemma example41Fun_quad_lower {c : ℝ} (hc : c ∈ Set.Icc (-2 : ℝ) 2) (t : ℝ) :
    1 + c * (t - 1) - (t - 1) ^ 2 ≤ example41Fun t := by
  rw [example41Fun_apply, le_max_iff]
  rcases le_total t 1 with ht | ht
  · left
    have h1 : (2 - t ^ 2) - (1 + c * (t - 1) - (t - 1) ^ 2) = (2 + c) * (1 - t) := by ring
    have h2 : 0 ≤ (2 + c) * (1 - t) := mul_nonneg (by linarith [hc.1]) (by linarith)
    linarith
  · right
    have h1 : t ^ 2 - (1 + c * (t - 1) - (t - 1) ^ 2) = (t - 1) * (2 * t - c) := by ring
    have h2 : 0 ≤ (t - 1) * (2 * t - c) := mul_nonneg (by linarith) (by linarith [hc.2])
    linarith

private lemma convexOn_sq_sub_const {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) (hs : Convex ℝ s)
    (i : Fin n) (c : ℝ) :
    ConvexOn ℝ s (fun u : EuclideanSpace ℝ (Fin n) ↦ (u i - c) ^ 2) := by
  refine ⟨hs, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  obtain rfl : b = 1 - a := by linarith
  have hnn : 0 ≤ a * (1 - a) * (u i - v i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma convexOn_max_two_two_sq :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ max (2 : ℝ) (2 * t ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, max_le_iff]
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : a * (2 : ℝ) ≤ a * max 2 (2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : (1 - a) * (2 : ℝ) ≤ (1 - a) * max 2 (2 * y ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hb
    linarith
  · have hnn : 0 ≤ a * (1 - a) * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have h1 : a * (2 * x ^ 2) ≤ a * max 2 (2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) ha
    have h2 : (1 - a) * (2 * y ^ 2) ≤ (1 - a) * max 2 (2 * y ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    linarith

/-- Nonconvex `2`-weakly convex function `f_ex(x) = max (2 - x₀ ^ 2) (x₀ ^ 2)` on `ℝ^1` whose
limiting subdifferential at `x̄ = 1` is `[-2, 2]`, whose proximal map is locally constant `1` on
`B[1, 2λ]` for `0 < λ < 1 / 2`, and whose Moreau envelope at `λ = 3 / 8` is convex on `B[1, 3 / 4]`
even though `f_ex` is not convex on `B[1, 3 / 4]`. -/
theorem example_4_1 :
    let f_ex : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (example41Fun (x 0) : EReal)
    (∀ ρ : ℝ, 2 ≤ ρ → NonsmoothOptimization.IsErealWeaklyConvex ρ f_ex) ∧
      VariationalAnalysis.innerLimitingSubdiff f_ex (EuclideanSpace.single 0 1) =
        {v | v 0 ∈ Set.Icc (-2 : ℝ) 2} ∧
      IsStationary f_ex (EuclideanSpace.single 0 1) ∧
      (∀ {lam : ℝ≥0}, 0 < lam → (lam : ℝ) < 1 / 2 →
        ∀ x ∈ Metric.closedBall (EuclideanSpace.single 0 (1 : ℝ)) (2 * (lam : ℝ)),
          TauCeti.proximalMap f_ex lam x = EuclideanSpace.single 0 1 ∧
            TauCeti.moreauEnvelope f_ex lam x = 1 + (1 / (2 * (lam : ℝ))) * (x 0 - 1) ^ 2) ∧
      ¬ ConvexOn ℝ (Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 4 : ℝ))
          (fun x ↦ example41Fun (x 0)) ∧
      ConvexOn ℝ (Metric.closedBall (EuclideanSpace.single 0 (1 : ℝ)) (3 / 4 : ℝ))
        (TauCeti.moreauEnvelope f_ex ⟨3 / 8, by norm_num⟩) := by
  intro f_ex
  have hprop : TauCeti.IsProper f_ex := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous f_ex :=
    (continuous_coe_real_ereal.comp
      (continuous_example41Fun.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).lowerSemicontinuous
  have hwc2_ereal : NonsmoothOptimization.IsErealWeaklyConvex 2 f_ex := by
    rw [NonsmoothOptimization.isErealWeaklyConvex_coe_iff, NonsmoothOptimization.isWeaklyConvex_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin 1),
        example41Fun (z 0) + (2 / 2) * ‖z‖ ^ 2 = max (2 : ℝ) (2 * (z 0) ^ 2) := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
        Finset.sum_singleton, example41Fun_apply]
      rw [show (2 / 2 : ℝ) * (z 0) ^ 2 = (z 0) ^ 2 by ring, ← max_add_add_right, sub_add_cancel,
        ← two_mul]
    have hc := convexOn_max_two_two_sq.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
    dsimp only
    rw [hnorm (a • x + b • y), hnorm x, hnorm y]
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hc ⊢
    exact hc
  have hwc : ∀ ρ : ℝ, 2 ≤ ρ → NonsmoothOptimization.IsErealWeaklyConvex ρ f_ex := fun ρ hρ ↦
    hwc2_ereal.mono hρ
  have hsubdiff : VariationalAnalysis.innerLimitingSubdiff f_ex (EuclideanSpace.single 0 1) =
      {v | v 0 ∈ Set.Icc (-2 : ℝ) 2} := by
    ext v
    rw [NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower
      (fun _ ↦ EReal.coe_ne_bot _) hwc2_ereal, Set.mem_ofPred_eq]
    simp only [EReal.coe_ne_bot, EReal.coe_ne_top, ne_eq, not_false_eq_true, true_and]
    have hxbar0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    have hfxbar : example41Fun ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = 1 := by
      rw [hxbar0, example41Fun_apply]
      norm_num
    constructor
    · intro hquad
      refine ⟨?_, ?_⟩
      · set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
        have hy := hquad y
        change (example41Fun ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) : EReal) +
            ((⟪v, y - EuclideanSpace.single 0 1⟫ - (2 / 2) * ‖y - EuclideanSpace.single 0 1‖ ^ 2 :
              ℝ) : EReal) ≤
            (example41Fun (y 0) : EReal) at hy
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, hfxbar, EuclideanSpace.norm_sq_eq,
          PiLp.inner_apply] at hy
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, Finset.sum_singleton] at hy
        have hy0 : y 0 = 1 / 2 := by simp [y]
        have hfy : example41Fun (1 / 2 : ℝ) = 7 / 4 := by
          rw [example41Fun_apply]
          norm_num
        rw [hy0, hxbar0, hfy] at hy
        linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set t : ℝ := min (ε / 2) (1 / 2)
        have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
        have ht_le : t ≤ 1 / 2 := min_le_right _ _
        set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 + t)
        have hy := hquad y
        change (example41Fun ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) : EReal) +
            ((⟪v, y - EuclideanSpace.single 0 1⟫ - (2 / 2) * ‖y - EuclideanSpace.single 0 1‖ ^ 2 :
              ℝ) : EReal) ≤
            (example41Fun (y 0) : EReal) at hy
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, hfxbar, EuclideanSpace.norm_sq_eq,
          PiLp.inner_apply] at hy
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, Finset.sum_singleton] at hy
        have hy0 : y 0 = 1 + t := by simp [y]
        have hfy : example41Fun (1 + t) = (1 + t) ^ 2 := by
          rw [example41Fun_apply, max_eq_right_iff]
          nlinarith
        rw [hy0, hxbar0, add_sub_cancel_left, hfy] at hy
        have hmul : t * v 0 ≤ t * (2 + 2 * t) := by linarith
        have hdiv : v 0 ≤ 2 + 2 * t := le_of_mul_le_mul_left hmul ht_pos
        have ht_eps : 2 * t ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
        linarith
    · intro hv y
      change (example41Fun ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) : EReal) +
          ((⟪v, y - EuclideanSpace.single 0 1⟫ - (2 / 2) * ‖y - EuclideanSpace.single 0 1‖ ^ 2 :
            ℝ) : EReal) ≤
          (example41Fun (y 0) : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hfxbar, EuclideanSpace.norm_sq_eq,
        PiLp.inner_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, Finset.sum_singleton]
      rw [hxbar0]
      have hq := example41Fun_quad_lower hv (y 0)
      linarith [show (2 / 2 : ℝ) * (y 0 - 1) ^ 2 = (y 0 - 1) ^ 2 by ring,
        show (y 0 - 1) * v 0 = v 0 * (y 0 - 1) by ring]
  have hstat : IsStationary f_ex (EuclideanSpace.single 0 1) := by
    rw [isStationary_iff, hsubdiff, Set.mem_ofPred_eq]
    simp
  have hprox_env : ∀ {lam : ℝ≥0}, 0 < lam → (lam : ℝ) < 1 / 2 →
      ∀ x ∈ Metric.closedBall (EuclideanSpace.single 0 (1 : ℝ)) (2 * (lam : ℝ)),
        TauCeti.proximalMap f_ex lam x = EuclideanSpace.single 0 1 ∧
          TauCeti.moreauEnvelope f_ex lam x = 1 + (1 / (2 * (lam : ℝ))) * (x 0 - 1) ^ 2 := by
    intro lam hlam_pos hlam_lt x hx
    have h2l : 0 < 1 - (2 : ℝ) * (lam : ℝ) := by linarith
    have hlam_r : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.2 hlam_pos
    have hx_norm : |x 0 - 1| ≤ 2 * (lam : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
      calc (x 0 - 1) ^ 2
          = ‖x - EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp
        _ ≤ (2 * (lam : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hv_mem : (lam : ℝ)⁻¹ • (x - EuclideanSpace.single 0 (1 : ℝ)) ∈
        VariationalAnalysis.innerLimitingSubdiff f_ex (EuclideanSpace.single 0 1) := by
      rw [hsubdiff, Set.mem_ofPred_eq]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hxbar0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
      rw [hxbar0, Set.mem_Icc, ← abs_le]
      calc |(lam : ℝ)⁻¹ * (x 0 - 1)|
          = (lam : ℝ)⁻¹ * |x 0 - 1| := by rw [abs_mul, abs_of_pos (inv_pos.2 hlam_r)]
        _ ≤ (lam : ℝ)⁻¹ * (2 * (lam : ℝ)) :=
            mul_le_mul_of_nonneg_left hx_norm (inv_pos.2 hlam_r).le
        _ = 2 := by field_simp
    have hp : TauCeti.proximalMap f_ex lam x = EuclideanSpace.single 0 1 :=
      ((NonsmoothOptimization.eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
        hprop hlsc hwc2_ereal hlam_pos h2l).2 hv_mem).symm
    refine ⟨hp, ?_⟩
    rw [NonsmoothOptimization.moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
      hprop hlsc hwc2_ereal hlam_pos h2l x, hp]
    have hfxbar : (f_ex (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toReal = 1 := by
      simp [f_ex, example41Fun_apply]
      norm_num
    have hdist_sq : ‖x - EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = (x 0 - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [hfxbar, hdist_sq]
    ring
  have hnot_conv : ¬ ConvexOn ℝ (Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (3 / 4 : ℝ)) (fun x ↦ example41Fun (x 0)) := by
    intro hconv
    set x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    set x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hx₁ : x₁ ∈ Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 4 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq]
      simp [x₁]
      norm_num
    have hx₂ : x₂ ∈ Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 4 : ℝ) :=
      Metric.mem_closedBall_self (by norm_num)
    have hcomb := hconv.2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) 0 = 3 / 4 := by
      simp [x₁, x₂]
      norm_num
    have hx₁0 : x₁ 0 = 1 / 2 := by simp [x₁]
    have hx₂0 : x₂ 0 = 1 := by simp [x₂]
    simp only [smul_eq_mul] at hcomb
    rw [hmid, hx₁0, hx₂0] at hcomb
    simp only [example41Fun_apply] at hcomb
    norm_num at hcomb
  have henv_conv : ConvexOn ℝ (Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (3 / 4 : ℝ)) (TauCeti.moreauEnvelope f_ex ⟨3 / 8, by norm_num⟩) := by
    set lam : ℝ≥0 := ⟨3 / 8, by norm_num⟩
    have hlam_coe : (lam : ℝ) = 3 / 8 := rfl
    have hlam_pos : 0 < lam := NNReal.coe_pos.1 (by rw [hlam_coe]; norm_num)
    have hlam_lt : (lam : ℝ) < 1 / 2 := by rw [hlam_coe]; norm_num
    have h2l : 0 < 1 - (2 : ℝ) * (lam : ℝ) := by rw [hlam_coe]; norm_num
    have hball_eq : Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 4 : ℝ) =
        Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (2 * (lam : ℝ)) := by
      rw [hlam_coe]
      norm_num
    have hlip : LipschitzOnWith 1 (TauCeti.proximalMap f_ex lam)
        (Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 4 : ℝ)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [hball_eq] at hx hy
      rw [(hprox_env hlam_pos hlam_lt x hx).1, (hprox_env hlam_pos hlam_lt y hy).1, dist_self]
      exact mul_nonneg (by norm_num) dist_nonneg
    have hgrad : ∀ x ∈ Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 4 : ℝ),
        HasGradientAt (TauCeti.moreauEnvelope f_ex lam)
          ((lam : ℝ)⁻¹ • (x - TauCeti.proximalMap f_ex lam x)) x :=
      fun x _ ↦ NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
        hprop hlsc hwc2_ereal hlam_pos h2l x
    exact remark_4_1_convexOn_moreauEnvelope (convex_closedBall _ _) hlip hgrad
  exact ⟨hwc, hsubdiff, hstat, hprox_env, hnot_conv, henv_conv⟩

/-- Instantiation of `remark_4_2_lipschitz_localization_nhds` on `example41Fun`: on
`U = B(1, 1 / 2)` and `V = B(0, 1)`, `[∂ f_ex]⁻¹` has the `0`-Lipschitz localization
`s _ = 1` at `(0, 1)`, yielding local convexity of `e_λ f_ex` for every `0 < λ < 1 / 2`. -/
theorem example_4_1_lipschitz_localization :
    let f_ex : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (example41Fun (x 0) : EReal)
    let xbar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball xbar (1 / 2)
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let s : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ xbar
    LipschitzOnWith 0 s V ∧
      s 0 = xbar ∧
      (∀ v ∈ V, ∀ p ∈ U, v ∈ VariationalAnalysis.innerLimitingSubdiff f_ex p ↔ p = s v) ∧
      ∀ {lam : ℝ≥0}, 0 < lam → (lam : ℝ) < 1 / 2 →
        ∃ r > 0, ConvexOn ℝ (Metric.closedBall xbar r) (TauCeti.moreauEnvelope f_ex lam) := by
  intro f_ex xbar U V s
  obtain ⟨hwc_all, hsubdiff, _, _, _, _⟩ := example_4_1
  have hprop : TauCeti.IsProper f_ex := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous f_ex :=
    (continuous_coe_real_ereal.comp
      (continuous_example41Fun.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).lowerSemicontinuous
  have hwc2 : NonsmoothOptimization.IsErealWeaklyConvex 2 f_ex := hwc_all 2 le_rfl
  have hs_lip : LipschitzOnWith 0 s V :=
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [s]
  have hs_loc : ∀ v ∈ V, ∀ p ∈ U,
      v ∈ VariationalAnalysis.innerLimitingSubdiff f_ex p ↔ p = s v := by
    intro v hv p hp
    have hv_abs : |v 0| < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hsq : (v 0) ^ 2 < 1 ^ 2 := by
        have hnv : ‖v‖ ^ 2 = (v 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp
        rw [← hnv]
        exact pow_lt_pow_left₀ hv (norm_nonneg v) (by norm_num)
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hp_abs : |p 0 - 1| < 1 / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have hsq : (p 0 - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        have hnp : ‖p - xbar‖ ^ 2 = (p 0 - 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [xbar]
        rw [← hnp]
        exact pow_lt_pow_left₀ hp (norm_nonneg _) (by norm_num)
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    constructor
    · intro hsub
      obtain ⟨_, _, hquad⟩ :=
        (NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower
          (fun _ ↦ EReal.coe_ne_bot _) hwc2).1 hsub
      have hp0_eq : p 0 = 1 := by
        rcases lt_trichotomy (p 0) 1 with hlt | heq | hgt
        · exfalso
          set t : ℝ := (1 - p 0) / 2
          have ht_pos : 0 < t := by simp only [t]; linarith
          set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (p 0 + t)
          have hy := hquad y
          change (example41Fun (p 0) : EReal) +
              ((⟪v, y - p⟫ - (2 / 2) * ‖y - p‖ ^ 2 : ℝ) : EReal) ≤
              (example41Fun (y 0) : EReal) at hy
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, EuclideanSpace.norm_sq_eq,
            PiLp.inner_apply] at hy
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
            RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
            Finset.sum_singleton] at hy
          have hy0 : y 0 = p 0 + t := by simp [y]
          have hfp : example41Fun (p 0) = 2 - (p 0) ^ 2 := by
            rw [example41Fun_apply, max_eq_left_iff]
            have hp0_lo : 1 / 2 < p 0 := (abs_lt.1 hp_abs).1 |> fun h ↦ by linarith
            nlinarith
          have hfy : example41Fun (p 0 + t) = 2 - (p 0 + t) ^ 2 := by
            rw [example41Fun_apply, max_eq_left_iff]
            have hp0_lo : 1 / 2 < p 0 := (abs_lt.1 hp_abs).1 |> fun h ↦ by linarith
            nlinarith [show p 0 + t < 1 by simp only [t]; linarith]
          rw [hy0, add_sub_cancel_left, hfp, hfy] at hy
          have hmul : t * v 0 ≤ t * (-2 * p 0) := by linarith
          have hdiv : v 0 ≤ -2 * p 0 := le_of_mul_le_mul_left hmul ht_pos
          have hp0_lo : 1 / 2 < p 0 := (abs_lt.1 hp_abs).1 |> fun h ↦ by linarith
          linarith [(abs_lt.1 hv_abs).1]
        · exact heq
        · exfalso
          set t : ℝ := (p 0 - 1) / 2
          have ht_pos : 0 < t := by simp only [t]; linarith
          set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (p 0 - t)
          have hy := hquad y
          change (example41Fun (p 0) : EReal) +
              ((⟪v, y - p⟫ - (2 / 2) * ‖y - p‖ ^ 2 : ℝ) : EReal) ≤
              (example41Fun (y 0) : EReal) at hy
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, EuclideanSpace.norm_sq_eq,
            PiLp.inner_apply] at hy
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
            RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
            Finset.sum_singleton] at hy
          have hy0 : y 0 = p 0 - t := by simp [y]
          have hfp : example41Fun (p 0) = (p 0) ^ 2 := by
            rw [example41Fun_apply, max_eq_right_iff]
            nlinarith
          have hfy : example41Fun (p 0 - t) = (p 0 - t) ^ 2 := by
            rw [example41Fun_apply, max_eq_right_iff]
            nlinarith [show 1 < p 0 - t by simp only [t]; linarith]
          rw [hy0, sub_sub_cancel_left, hfp, hfy] at hy
          have hmul : t * (2 * p 0 - 2 * t) ≤ t * v 0 := by linarith
          have hdiv : 2 * p 0 - 2 * t ≤ v 0 := le_of_mul_le_mul_left hmul ht_pos
          have hv_hi : v 0 < 1 := (abs_lt.1 hv_abs).2
          simp only [t] at hdiv
          linarith
      ext i
      fin_cases i
      simpa [s, xbar] using hp0_eq
    · rintro rfl
      rw [hsubdiff, Set.mem_ofPred_eq]
      exact ⟨by linarith [(abs_lt.1 hv_abs).1], by linarith [(abs_lt.1 hv_abs).2]⟩
  refine ⟨hs_lip, rfl, hs_loc, fun {lam} hlam_pos hlam_lt ↦ ?_⟩
  obtain ⟨r, hr_pos, _, hconv⟩ := remark_4_2_lipschitz_localization_nhds hprop hlsc hwc2
    (by norm_num : (0 : ℝ) < 2) (Metric.ball_mem_nhds xbar (by norm_num))
    (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num))
    hs_lip rfl hs_loc hlam_pos hlam_lt (by norm_num)
  exact ⟨r, hr_pos, hconv⟩

private lemma isErealWeaklyConvex_ex2d :
    NonsmoothOptimization.IsErealWeaklyConvex 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((example41Fun (x 0) + (x 1) ^ 2 : ℝ) : EReal)) := by
  rw [NonsmoothOptimization.isErealWeaklyConvex_coe_iff, NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2),
      example41Fun (z 0) + (z 1) ^ 2 + (2 / 2) * ‖z‖ ^ 2 =
        max (2 : ℝ) (2 * (z 0) ^ 2) + 2 * (z 1) ^ 2 := by
    intro z
    rw [show example41Fun (z 0) + (z 1) ^ 2 + (2 / 2) * ‖z‖ ^ 2 =
        (max (2 - (z 0) ^ 2) ((z 0) ^ 2) + (z 0) ^ 2) + 2 * (z 1) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, example41Fun_apply]
      ring]
    congr 1
    rw [← max_add_add_right, sub_add_cancel, ← two_mul]
  have h1 := convexOn_max_two_two_sq.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
  have h2 := (convexOn_sq_sub_const Set.univ convex_univ 1 0).2 (mem_univ x) (mem_univ y) ha hb hab
  dsimp only
  rw [hnorm (a • x + b • y), hnorm x, hnorm y]
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, sub_zero] at h1 h2 ⊢
  linarith

private lemma ex2d_prox_env {τ : ℝ≥0} (hτ_pos : 0 < τ) (hτ_lt : (τ : ℝ) < 1 / 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : |u 0 - 1| ≤ 2 * (τ : ℝ)) :
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ ((example41Fun (x 0) + (x 1) ^ 2 : ℝ) : EReal)
    let p : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 ((1 + 2 * (τ : ℝ))⁻¹ * u 1)
    TauCeti.proximalMap f τ u = p ∧
      TauCeti.moreauEnvelope f τ u =
        1 + (1 / (2 * (τ : ℝ))) * (u 0 - 1) ^ 2 + (1 / (1 + 2 * (τ : ℝ))) * (u 1) ^ 2 := by
  intro f p
  have hprop : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp
      ((continuous_example41Fun.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).pow 2))).lowerSemicontinuous
  have hwc2_ereal : NonsmoothOptimization.IsErealWeaklyConvex 2 f := isErealWeaklyConvex_ex2d
  have hτ_r : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ_pos
  have h2τ : 0 < 1 - (2 : ℝ) * (τ : ℝ) := by linarith
  have h12τ : 0 < 1 + 2 * (τ : ℝ) := by positivity
  have hp0 : p 0 = 1 := by simp [p]
  have hp1 : p 1 = (1 + 2 * (τ : ℝ))⁻¹ * u 1 := by simp [p]
  have hc_mem : (τ : ℝ)⁻¹ * (u 0 - 1) ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [Set.mem_Icc, ← abs_le]
    calc |(τ : ℝ)⁻¹ * (u 0 - 1)|
        = (τ : ℝ)⁻¹ * |u 0 - 1| := by rw [abs_mul, abs_of_pos (inv_pos.2 hτ_r)]
      _ ≤ (τ : ℝ)⁻¹ * (2 * (τ : ℝ)) := mul_le_mul_of_nonneg_left hu (inv_pos.2 hτ_r).le
      _ = 2 := by field_simp
  have hmin : IsMinOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
      f w + ((‖u - w‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ p := by
    rw [isMinOn_univ_iff]
    intro w
    simp only [f, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hp0, hp1]
    have hfp : example41Fun 1 = 1 := by
      rw [example41Fun_apply]
      norm_num
    rw [hfp]
    have hcoord0 : 1 + (u 0 - 1) ^ 2 / (2 * (τ : ℝ)) ≤
        example41Fun (w 0) + (u 0 - w 0) ^ 2 / (2 * (τ : ℝ)) := by
      have hq := example41Fun_quad_lower hc_mem (w 0)
      have hdiv_eq : (u 0 - w 0) ^ 2 / (2 * (τ : ℝ)) - (u 0 - 1) ^ 2 / (2 * (τ : ℝ)) =
          -((τ : ℝ)⁻¹ * (u 0 - 1)) * (w 0 - 1) + (w 0 - 1) ^ 2 / (2 * (τ : ℝ)) := by
        field_simp
        ring
      have hinv_ge : (w 0 - 1) ^ 2 ≤ (w 0 - 1) ^ 2 / (2 * (τ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (w 0 - 1)]
      linarith
    have hcoord1 : ((1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 +
        (u 1 - (1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 / (2 * (τ : ℝ)) ≤
        (w 1) ^ 2 + (u 1 - w 1) ^ 2 / (2 * (τ : ℝ)) := by
      have hdiff : ((w 1) ^ 2 + (u 1 - w 1) ^ 2 / (2 * (τ : ℝ))) -
          (((1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 +
            (u 1 - (1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 / (2 * (τ : ℝ))) =
          ((1 + 2 * (τ : ℝ)) / (2 * (τ : ℝ))) * (w 1 - (1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 := by
        field_simp
        ring
      have hnn : 0 ≤ ((1 + 2 * (τ : ℝ)) / (2 * (τ : ℝ))) *
          (w 1 - (1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 := by positivity
      linarith
    have hadd_div : ((u 0 - 1) ^ 2 + (u 1 - (1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2) / (2 * (τ : ℝ)) =
        (u 0 - 1) ^ 2 / (2 * (τ : ℝ)) +
          (u 1 - (1 + 2 * (τ : ℝ))⁻¹ * u 1) ^ 2 / (2 * (τ : ℝ)) := by ring
    have hadd_div2 : ((u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2) / (2 * (τ : ℝ)) =
        (u 0 - w 0) ^ 2 / (2 * (τ : ℝ)) + (u 1 - w 1) ^ 2 / (2 * (τ : ℝ)) := by ring
    linarith
  have hp_res : p ∈ TauCeti.moreauYosidaResolvent f τ u := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
    convert hmin using 2 with w
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, dist_eq_norm]
  have hp_eq : TauCeti.proximalMap f τ u = p :=
    ((NonsmoothOptimization.eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
      hprop hlsc hwc2_ereal hτ_pos h2τ).2 hp_res).symm
  refine ⟨hp_eq, ?_⟩
  rw [NonsmoothOptimization.moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
    hprop hlsc hwc2_ereal hτ_pos h2τ u, hp_eq]
  simp only [f, EReal.toReal_coe]
  have hfp : example41Fun 1 = 1 := by
    rw [example41Fun_apply]
    norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hp0, hp1, hfp]
  field_simp
  ring

end ExampleAndWitness

/-! ### Adjacent-Pair Averaging Lemma and Iteration-Complexity Bound -/

section ComplexityBound

/-- Adjacent-pair averaging bound: for `τ > 0`, `lam > 0`, `k ≥ 2`, and `z : ℕ → ℝ` nonnegative on
`{1, ..., k}` with `∑_{j=1}^k (z j)^τ ≤ lam`, there exists `m ∈ {1, ..., k - 1}` minimizing
`(z j)^τ + (z (j + 1))^τ`, and every such minimizer satisfies
`max (z m) (z (m + 1)) ≤ (2 * lam / (k - 1)) ^ (1 / τ)`. -/
theorem lemma_4_4 {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) {k : ℕ} (hk : 2 ≤ k)
    {z : ℕ → ℝ} (hz_nn : ∀ j ∈ Finset.Icc 1 k, 0 ≤ z j)
    (hz_sum : ∑ j ∈ Finset.Icc 1 k, (z j) ^ τ ≤ lam) :
    (∃ m ∈ Finset.Icc 1 (k - 1),
      ∀ j ∈ Finset.Icc 1 (k - 1),
        (z m) ^ τ + (z (m + 1)) ^ τ ≤ (z j) ^ τ + (z (j + 1)) ^ τ) ∧
      (∀ m ∈ Finset.Icc 1 (k - 1),
        (∀ j ∈ Finset.Icc 1 (k - 1),
          (z m) ^ τ + (z (m + 1)) ^ τ ≤ (z j) ^ τ + (z (j + 1)) ^ τ) →
        max (z m) (z (m + 1)) ≤ (2 * lam / ((k : ℝ) - 1)) ^ (1 / τ)) := by
  have hne : (Finset.Icc 1 (k - 1)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  refine ⟨?_, fun m hm_mem hm_min ↦ ?_⟩
  · obtain ⟨m, hm_mem, hm_min⟩ :=
      Finset.exists_min_image (Finset.Icc 1 (k - 1)) (fun j ↦ (z j) ^ τ + (z (j + 1)) ^ τ) hne
    exact ⟨m, hm_mem, fun j hj ↦ hm_min j hj⟩
  · have hcard : ((Finset.Icc 1 (k - 1)).card : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsum_le : ((k : ℝ) - 1) * ((z m) ^ τ + (z (m + 1)) ^ τ) ≤
        ∑ j ∈ Finset.Icc 1 (k - 1), ((z j) ^ τ + (z (j + 1)) ^ τ) := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ hm_min j hj
    have hsum_split : ∑ j ∈ Finset.Icc 1 (k - 1), ((z j) ^ τ + (z (j + 1)) ^ τ) =
        (∑ j ∈ Finset.Icc 1 (k - 1), (z j) ^ τ) + (∑ j ∈ Finset.Icc 2 k, (z j) ^ τ) := by
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j _
        exact Nat.add_sub_cancel j 1
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Nat.sub_add_cancel (by omega)
      · intro _ _
        rfl
    have hpow_nn : ∀ j ∈ Finset.Icc 1 k, 0 ≤ (z j) ^ τ :=
      fun j hj ↦ Real.rpow_nonneg (hz_nn j hj) τ
    have hsum1 : ∑ j ∈ Finset.Icc 1 (k - 1), (z j) ^ τ ≤ lam :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le k 1))
        fun j hj _ ↦ hpow_nn j hj).trans hz_sum
    have hsum2 : ∑ j ∈ Finset.Icc 2 k, (z j) ^ τ ≤ lam :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
        fun j hj _ ↦ hpow_nn j hj).trans hz_sum
    have hpair_le : (z m) ^ τ + (z (m + 1)) ^ τ ≤ 2 * lam / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ hk1_pos]
      linarith
    have hm_icc : m ∈ Finset.Icc 1 k :=
      Finset.Icc_subset_Icc_right (Nat.sub_le k 1) hm_mem
    have hm1_icc : m + 1 ∈ Finset.Icc 1 k := by
      rw [Finset.mem_Icc] at hm_mem ⊢
      omega
    have h2lam_nn : 0 ≤ 2 * lam / ((k : ℝ) - 1) := div_nonneg (by positivity) hk1_pos.le
    have hzm_le : z m ≤ (2 * lam / ((k : ℝ) - 1)) ^ (1 / τ) := by
      have h1 : (z m) ^ τ ≤ 2 * lam / ((k : ℝ) - 1) := by
        linarith [hpow_nn (m + 1) hm1_icc]
      rw [one_div, ← Real.rpow_le_rpow_iff (hz_nn m hm_icc)
        (Real.rpow_nonneg h2lam_nn _) hτ, Real.rpow_inv_rpow h2lam_nn hτ.ne']
      exact h1
    have hzm1_le : z (m + 1) ≤ (2 * lam / ((k : ℝ) - 1)) ^ (1 / τ) := by
      have h1 : (z (m + 1)) ^ τ ≤ 2 * lam / ((k : ℝ) - 1) := by
        linarith [hpow_nn m hm_icc]
      rw [one_div, ← Real.rpow_le_rpow_iff (hz_nn (m + 1) hm1_icc)
        (Real.rpow_nonneg h2lam_nn _) hτ, Real.rpow_inv_rpow h2lam_nn hτ.ne']
      exact h1
    exact max_le hzm_le hzm1_le

/-- Iteration complexity bound of `O(ε⁻²)` for Algorithm 1: if `(x, z)` is an Algorithm 1
sequence with `x 0 ∈ effectiveDomain f` and `ε < ‖x (k + 1) - x k‖` for all `k ≤ T`, then
`(T : ℝ) < 2 + (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) * ε ^ (-2 : ℤ)` where
`fstar := sInf (f '' Metric.closedBall xbar β)`. -/
theorem theorem_4_2 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar_dom : xbar ∈ effectiveDomain f)
    (hxbar_stat : IsStationary f xbar)
    {ρ : ℝ} (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f) (hρ : 0 < ρ)
    {δ : ℝ} (hδ : 0 < δ)
    {γ lam : ℕ → ℝ≥0}
    (hγ : ∀ k, 0 < γ k) (h2γ : ∀ k, 2 * (γ k : ℝ) < (lam k : ℝ))
    (hlam : ∀ k, (lam k : ℝ) < 1 / ρ)
    (hconv_eg : ∀ k, ConvexOn ℝ (Metric.closedBall xbar δ) (TauCeti.moreauEnvelope f (γ k)))
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : ∀ k, σ < 2 / lemma31L ρ (γ k) (lam k) ^ 2)
    {β : ℝ} (hβ_lt : ∀ k, β < min δ ((δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ (γ k) (lam k) σ))))
    {x z : ℕ → EuclideanSpace ℝ (Fin n)}
    (halgo : IsAlgo1Sequence f xbar δ β γ lam x z)
    {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hx0_dom : x 0 ∈ effectiveDomain f)
    (hstep : ∀ k ≤ T, ε < ‖x (k + 1) - x k‖) :
    let fstar : EReal := sInf (f '' Metric.closedBall xbar β)
    (T : ℝ) < 2 + (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) * ε ^ (-2 : ℤ) := by
  intro fstar
  have hspec := algo1_step_spec hbot hlsc hxbar_dom hxbar_stat hwc hρ hδ
    hγ h2γ hlam hconv_eg hσ_pos hσ_lt hβ_lt halgo
  have hprop : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨hbot, ⟨xbar, mem_effectiveDomain_iff_ne_top.1 hxbar_dom⟩⟩
  have hfx_ne_top : ∀ k, f (x k) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact mem_effectiveDomain_iff_ne_top.1 hx0_dom
    | succ k => exact (hspec k).2.2
  have hfx_coe : ∀ k, ((f (x k)).toReal : EReal) = f (x k) :=
    fun k ↦ EReal.coe_toReal (hfx_ne_top k) (hbot _)
  have hdesc : ∀ j : ℕ,
      ‖x (j + 1) - x j‖ ^ 2 ≤ (2 / ρ) * ((f (x j)).toReal - (f (x (j + 1))).toReal) := by
    intro j
    have hlam_j : 0 < lam j := by
      rw [← NNReal.coe_pos]
      linarith [NNReal.coe_pos.2 (hγ j), h2γ j]
    have hρl_j : 0 < 1 - ρ * (lam j : ℝ) := by
      have hmul : (lam j : ℝ) * ρ < 1 := (lt_div_iff₀ hρ).1 (hlam j)
      linarith
    have hmin := proximalMap_mem_argmin hprop hlsc hwc hlam_j hρl_j (x j) (mem_univ (x j))
    have hmin_le : f (x (j + 1)) +
        ((‖x j - x (j + 1)‖ ^ 2 / (2 * (lam j : ℝ)) : ℝ) : EReal) ≤ f (x j) := by
      have h1 : f (TauCeti.proximalMap f (lam j) (x j)) +
          ((‖x j - TauCeti.proximalMap f (lam j) (x j)‖ ^ 2 / (2 * (lam j : ℝ)) : ℝ) : EReal) ≤
          f (x j) + ((‖x j - x j‖ ^ 2 / (2 * (lam j : ℝ)) : ℝ) : EReal) := hmin
      rw [← (hspec j).2.1, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, EReal.coe_zero, add_zero] at h1
      exact h1
    rw [← hfx_coe j, ← hfx_coe (j + 1), ← EReal.coe_add, EReal.coe_le_coe_iff,
      norm_sub_rev (x j) (x (j + 1))] at hmin_le
    have hlam_r_pos : (0 : ℝ) < (lam j : ℝ) := NNReal.coe_pos.2 hlam_j
    have hmul1 : ‖x (j + 1) - x j‖ ^ 2 ≤
        2 * (lam j : ℝ) * ((f (x j)).toReal - (f (x (j + 1))).toReal) := by
      have hdiv : ‖x (j + 1) - x j‖ ^ 2 / (2 * (lam j : ℝ)) ≤
          (f (x j)).toReal - (f (x (j + 1))).toReal := by linarith
      rw [div_le_iff₀ (by positivity)] at hdiv
      linarith
    have hdiff_nn : 0 ≤ (f (x j)).toReal - (f (x (j + 1))).toReal := by
      have h1 : 0 ≤ ‖x (j + 1) - x j‖ ^ 2 / (2 * (lam j : ℝ)) := by positivity
      linarith
    have hlam_upper : 2 * (lam j : ℝ) ≤ 2 / ρ := by
      have hlt : 2 * (lam j : ℝ) < 2 * (1 / ρ) := mul_lt_mul_of_pos_left (hlam j) (by norm_num)
      rw [mul_one_div] at hlt
      exact hlt.le
    exact hmul1.trans (mul_le_mul_of_nonneg_right hlam_upper hdiff_nn)
  have hfstar_ne_bot : fstar ≠ ⊥ := by
    obtain ⟨hxbar_bot, hxbar_top, hquad⟩ :=
      (NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower hbot hwc).1 hxbar_stat
    set m : ℝ := (f xbar).toReal - (ρ / 2) * β ^ 2
    have hm_le : (m : EReal) ≤ fstar := by
      refine le_sInf ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_norm : ‖u - xbar‖ ≤ β := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hq := hquad u
      rw [← EReal.coe_toReal hxbar_top hxbar_bot, ← EReal.coe_add] at hq
      have hm_le_real : m ≤ (f xbar).toReal +
          (⟪(0 : EuclideanSpace ℝ (Fin n)), u - xbar⟫ - (ρ / 2) * ‖u - xbar‖ ^ 2) := by
        simp only [m, inner_zero_left, zero_sub]
        have hsq : ‖u - xbar‖ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
        nlinarith
      exact (EReal.coe_le_coe_iff.2 hm_le_real).trans hq
    intro hbot_eq
    rw [hbot_eq] at hm_le
    exact EReal.coe_ne_bot m (le_bot_iff.1 hm_le)
  have hfstar_ne_top : fstar ≠ ⊤ := by
    have hlt : fstar < ⊤ :=
      lt_of_le_of_lt (sInf_le (mem_image_of_mem f (hspec 0).1)) (mem_effectiveDomain_iff.1 hx0_dom)
    exact hlt.ne
  have hfstar_coe : (fstar.toReal : EReal) = fstar :=
    EReal.coe_toReal hfstar_ne_top hfstar_ne_bot
  have hfstar_le_fx : ∀ k, fstar.toReal ≤ (f (x k)).toReal := by
    intro k
    have hle : fstar ≤ f (x k) := sInf_le (mem_image_of_mem f (hspec k).1)
    rwa [← hfstar_coe, ← hfx_coe k, EReal.coe_le_coe_iff] at hle
  have hsum_le : (T : ℝ) * ε ^ 2 ≤ (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) := by
    calc (T : ℝ) * ε ^ 2
        = ∑ _j ∈ Finset.range T, ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range T, ‖x (j + 1) - x j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ T := (Finset.mem_range.1 hj).le
            exact pow_le_pow_left₀ hε.le (hstep j hj_le).le 2
      _ ≤ ∑ j ∈ Finset.range T, (2 / ρ) * ((f (x j)).toReal - (f (x (j + 1))).toReal) :=
            Finset.sum_le_sum fun j _ ↦ hdesc j
      _ = (2 / ρ) * ∑ j ∈ Finset.range T, ((f (x j)).toReal - (f (x (j + 1))).toReal) := by
            rw [← Finset.mul_sum]
      _ = (2 / ρ) * ((f (x 0)).toReal - (f (x T)).toReal) := by
            rw [Finset.sum_range_sub']
      _ ≤ (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) := by
            exact mul_le_mul_of_nonneg_left (by linarith [hfstar_le_fx T]) (by positivity)
  have h0_pos : 0 < (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) := by
    have h0_step := hstep 0 (Nat.zero_le T)
    have h0_sq : 0 < ‖x 1 - x 0‖ ^ 2 := sq_pos_of_pos (lt_trans hε h0_step)
    have h0_desc := hdesc 0
    have h1_le : (f (x 1)).toReal ≥ fstar.toReal := hfstar_le_fx 1
    have h01 : (2 / ρ) * ((f (x 0)).toReal - (f (x 1)).toReal) ≤
        (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hT_le : (T : ℝ) ≤ (2 / ρ) * ((f (x 0)).toReal - fstar.toReal) * ε ^ (-2 : ℤ) := by
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hmul := mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.2 hε2_pos.le)
    have hleft : (T : ℝ) * ε ^ 2 * (ε ^ 2)⁻¹ = (T : ℝ) := by
      rw [mul_assoc, mul_inv_cancel₀ hε2_pos.ne', mul_one]
    have hright : (ε ^ 2)⁻¹ = ε ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    rwa [hleft, mul_assoc, hright, ← mul_assoc] at hmul
  linarith [h0_pos]

end ComplexityBound

/-! ### Joint Non-Vacuity Witness Instantiation -/

section JointNonVacuityWitness

/-- Concrete 2D non-stationary witness `(x₀ ≠ x̄)` on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting
all hypotheses of `lemma_3_1`, `proposition_4_1`, `lemma_4_1`, `theorem_4_1`, and `theorem_4_2`. -/
theorem example_4_1_joint_nonvacuity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ ((example41Fun (x 0) + (x 1) ^ 2 : ℝ) : EReal)
    let ρ : ℝ := 2
    let xbar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let δ : ℝ := 3 / 8
    let γ : ℕ → ℝ≥0 := fun _ ↦ ⟨3 / 16, by norm_num⟩
    let lam : ℕ → ℝ≥0 := fun _ ↦ ⟨7 / 16, by norm_num⟩
    let lam_bar : ℝ := 1 / 4
    let σ : ℝ := 1 / 100
    let β : ℝ := 1 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (1 / 2000)
    x₀ ≠ xbar ∧
      ¬ IsStationary f x₀ ∧
      (∀ x, f x ≠ ⊥) ∧
      LowerSemicontinuous f ∧
      (∃ m : ℝ, ∀ u, (m : EReal) ≤ f u) ∧
      xbar ∈ effectiveDomain f ∧
      IsStationary f xbar ∧
      NonsmoothOptimization.IsErealWeaklyConvex ρ f ∧
      0 < ρ ∧
      0 < δ ∧
      0 < lam_bar ∧
      (∀ k, 0 < γ k) ∧
      (∀ k, lam_bar < 2 * (γ k : ℝ)) ∧
      (∀ k, 2 * (γ k : ℝ) < (lam k : ℝ)) ∧
      (∀ k, (lam k : ℝ) < 1 / ρ) ∧
      (∀ k, ConvexOn ℝ (Metric.closedBall xbar δ) (TauCeti.moreauEnvelope f (γ k))) ∧
      0 < σ ∧
      (∀ k, σ < 2 / lemma31L ρ (γ k) (lam k) ^ 2) ∧
      (∀ k, β < min δ ((δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ (γ k) (lam k) σ)))) ∧
      x₀ ∈ Metric.closedBall xbar β ∧
      ∃ x z : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧
        IsAlgo1Sequence f xbar δ β γ lam x z ∧
        x 0 ∈ effectiveDomain f ∧
        ∃ ε > 0, ∃ T : ℕ, 3 ≤ T ∧ ∀ k ≤ T, ε < ‖x (k + 1) - x k‖ := by
  intro f ρ xbar δ γ lam lam_bar σ β x₀
  have hx0_ne : x₀ ≠ xbar := by
    intro h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    simp [x₀, xbar] at h1
  have hbot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hlsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp
      ((continuous_example41Fun.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).add
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).pow 2))).lowerSemicontinuous
  have hbdd : ∃ m : ℝ, ∀ u, (m : EReal) ≤ f u := ⟨1, fun u ↦ by
    rw [EReal.coe_le_coe_iff]
    linarith [one_le_example41Fun (u 0), sq_nonneg (u 1)]⟩
  have hxbar_dom : xbar ∈ effectiveDomain f := by
    rw [mem_effectiveDomain_iff]
    exact EReal.coe_lt_top _
  have hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f := isErealWeaklyConvex_ex2d
  have hx0_not_stat : ¬ IsStationary f x₀ := by
    rw [isStationary_iff,
      NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower hbot hwc]
    rintro ⟨_, _, hquad⟩
    set y : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (1 / 4000)
    have hy := hquad y
    change (example41Fun (x₀ 0) + (x₀ 1) ^ 2 : EReal) +
        ((⟪(0 : EuclideanSpace ℝ (Fin 2)), y - x₀⟫ - (2 / 2) * ‖y - x₀‖ ^ 2 : ℝ) : EReal) ≤
        (example41Fun (y 0) + (y 1) ^ 2 : EReal) at hy
    simp only [← EReal.coe_pow, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two] at hy
    simp only [PiLp.sub_apply, PiLp.zero_apply, RCLike.inner_apply, conj_trivial, mul_zero,
      Real.norm_eq_abs, sq_abs] at hy
    have hx00 : x₀ 0 = 1 := by simp [x₀]
    have hx01 : x₀ 1 = 1 / 2000 := by simp [x₀]
    have hy0 : y 0 = 1 := by simp [y]
    have hy1 : y 1 = 1 / 4000 := by simp [y]
    rw [hx00, hx01, hy0, hy1] at hy
    simp only [example41Fun_apply] at hy
    norm_num at hy
  have hxbar_stat : IsStationary f xbar := by
    rw [isStationary_iff,
      NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower hbot hwc]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    change (example41Fun (xbar 0) + (xbar 1) ^ 2 : EReal) +
        ((⟪(0 : EuclideanSpace ℝ (Fin 2)), y - xbar⟫ - (2 / 2) * ‖y - xbar‖ ^ 2 : ℝ) : EReal) ≤
        (example41Fun (y 0) + (y 1) ^ 2 : EReal)
    simp only [← EReal.coe_pow, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.zero_apply, RCLike.inner_apply, conj_trivial, mul_zero,
      add_zero, Real.norm_eq_abs, sq_abs]
    have hxbar0 : xbar 0 = 1 := by simp [xbar]
    have hxbar1 : xbar 1 = 0 := by simp [xbar]
    have hfxbar : example41Fun 1 + (0 : ℝ) ^ 2 = 1 := by
      rw [example41Fun_apply]
      norm_num
    have hq := example41Fun_quad_lower (c := 0) (by norm_num) (y 0)
    rw [hxbar0, hxbar1, hfxbar]
    linarith [sq_nonneg (y 1)]
  have hγ_coe : ∀ k, ((γ k : ℝ≥0) : ℝ) = 3 / 16 := fun _ ↦ rfl
  have hlam_coe : ∀ k, ((lam k : ℝ≥0) : ℝ) = 7 / 16 := fun _ ↦ rfl
  have hρ : 0 < ρ := by norm_num [ρ]
  have hδ : 0 < δ := by norm_num [δ]
  have hlam_bar : 0 < lam_bar := by norm_num [lam_bar]
  have hγ : ∀ k, 0 < γ k := fun k ↦ NNReal.coe_pos.1 (by rw [hγ_coe k]; norm_num)
  have h2γ_bar : ∀ k, lam_bar < 2 * (γ k : ℝ) := fun k ↦ by rw [hγ_coe k]; norm_num [lam_bar]
  have h2γ : ∀ k, 2 * (γ k : ℝ) < (lam k : ℝ) := fun k ↦ by
    rw [hγ_coe k, hlam_coe k]
    norm_num
  have hlam : ∀ k, (lam k : ℝ) < 1 / ρ := fun k ↦ by rw [hlam_coe k]; norm_num [ρ]
  have hconv_eg : ∀ k, ConvexOn ℝ (Metric.closedBall xbar δ) (TauCeti.moreauEnvelope f (γ k)) := by
    intro k
    have hquad_conv : ConvexOn ℝ (Metric.closedBall xbar δ)
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          1 + (8 / 3 : ℝ) * (u 0 - 1) ^ 2 + (8 / 11 : ℝ) * (u 1 - 0) ^ 2) :=
      ((convexOn_const (1 : ℝ) (convex_closedBall xbar δ)).add
        ((convexOn_sq_sub_const (Metric.closedBall xbar δ) (convex_closedBall xbar δ) 0 1).smul
          (by norm_num : (0 : ℝ) ≤ 8 / 3))).add
        ((convexOn_sq_sub_const (Metric.closedBall xbar δ) (convex_closedBall xbar δ) 1 0).smul
          (by norm_num : (0 : ℝ) ≤ 8 / 11))
    refine hquad_conv.congr fun u hu ↦ ?_
    have hu_abs : |u 0 - 1| ≤ 2 * ((γ k : ℝ≥0) : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
      have hsq : (u 0 - 1) ^ 2 ≤ δ ^ 2 := by
        calc (u 0 - 1) ^ 2 ≤ (u 0 - 1) ^ 2 + (u 1 - 0) ^ 2 := by linarith [sq_nonneg (u 1 - 0)]
          _ = ‖u - xbar‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [xbar]
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      have hδ_eq : δ = 2 * ((γ k : ℝ≥0) : ℝ) := by rw [hγ_coe k]; norm_num [δ]
      rwa [← hδ_eq]
    have henv := (ex2d_prox_env (hγ k) (by rw [hγ_coe k]; norm_num) hu_abs).2
    dsimp only at henv
    rw [henv, hγ_coe k]
    ring
  have hσ_pos : 0 < σ := by norm_num [σ]
  have hσ_lt : ∀ k, σ < 2 / lemma31L ρ (γ k) (lam k) ^ 2 := fun k ↦ by
    simp only [lemma31L_apply, hγ_coe k, hlam_coe k, ρ, σ]
    norm_num
  have hβ_lt : ∀ k, β < min δ ((δ / σ) * (1 - Real.sqrt (lemma31Kappa ρ (γ k) (lam k) σ))) := by
    intro k
    refine lt_min (by norm_num [β, δ]) ?_
    have hsqrt_lt : Real.sqrt (lemma31Kappa ρ (γ k) (lam k) σ) < 37499 / 37500 := by
      rw [Real.sqrt_lt' (by norm_num)]
      simp only [lemma31Kappa_apply, lemma31L_apply, hγ_coe k, hlam_coe k, ρ, σ]
      norm_num
    have hds : (δ / σ) = 75 / 2 := by norm_num [δ, σ]
    rw [hds]
    linarith [show (β : ℝ) = 1 / 1000 by rfl]
  have hx0_ball : x₀ ∈ Metric.closedBall xbar β := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [β]),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₀, xbar, β]
    norm_num
  obtain ⟨⟨x, z⟩, ⟨hx0_eq, halgo⟩, _⟩ := existsUnique_algo1Sequence hbot hlsc hxbar_dom hxbar_stat
    hwc hρ hδ hγ h2γ hlam hconv_eg hσ_pos hσ_lt hβ_lt hx0_ball
  change x 0 = x₀ at hx0_eq
  change IsAlgo1Sequence f xbar δ β γ lam x z at halgo
  have hx0_dom : x 0 ∈ effectiveDomain f := by
    rw [hx0_eq, mem_effectiveDomain_iff]
    exact EReal.coe_lt_top _
  have h31 := lemma_3_1 hbot hlsc hxbar_dom hxbar_stat hwc hρ hδ (hγ 0) (h2γ 0) (hlam 0)
    (hconv_eg 0) hσ_pos (hσ_lt 0) (hβ_lt 0) hx0_ball
  obtain ⟨hwell, _⟩ := proposition_4_1 hbot hlsc hbdd hxbar_dom hxbar_stat hwc hρ hδ
    hγ h2γ hlam hconv_eg hσ_pos hσ_lt hβ_lt halgo
  have h41_fejer := lemma_4_1 hbot hlsc hxbar_dom hxbar_stat hwc hρ hδ hγ h2γ hlam
    hconv_eg hσ_pos hσ_lt hβ_lt halgo (Metric.mem_closedBall_self (by norm_num [β])) 0
  have h41_conv := theorem_4_1 hbot hlsc hbdd hxbar_dom hxbar_stat hwc hρ hδ hlam_bar
    h2γ_bar h2γ hlam hconv_eg hσ_pos hσ_lt hβ_lt halgo
  have hx_coord : ∀ k : ℕ, x k 0 = 1 ∧ x k 1 = (8 / 15 : ℝ) ^ k * (1 / 2000) := by
    intro k
    induction k with
    | zero =>
      rw [hx0_eq]
      simp [x₀]
    | succ k ih =>
      have hk_abs : |x k 0 - 1| ≤ 2 * ((lam k : ℝ≥0) : ℝ) := by
        rw [ih.1, sub_self, abs_zero]
        positivity
      have hlam_k_pos : 0 < lam k := by
        rw [← NNReal.coe_pos]
        linarith [NNReal.coe_pos.2 (hγ k), h2γ k]
      have hprox := (ex2d_prox_env hlam_k_pos (by rw [hlam_coe k]; norm_num) hk_abs).1
      have hxk1 : x (k + 1) = TauCeti.proximalMap f (lam k) (x k) := (hwell k).1
      rw [hxk1, hprox, hlam_coe k]
      simp only [PiLp.add_apply, PiLp.single_apply, Fin.isValue]
      refine ⟨by norm_num, ?_⟩
      rw [ih.2]
      norm_num
      ring
  have hstep : ∀ k ≤ 3, (1 / 100000 : ℝ) < ‖x (k + 1) - x k‖ := by
    intro k hk
    have hnorm_eq : ‖x (k + 1) - x k‖ = (7 / 30000 : ℝ) * (8 / 15 : ℝ) ^ k := by
      have hsq : ‖x (k + 1) - x k‖ ^ 2 = ((7 / 30000 : ℝ) * (8 / 15 : ℝ) ^ k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, (hx_coord (k + 1)).1,
          (hx_coord k).1, (hx_coord (k + 1)).2, (hx_coord k).2]
        ring
      have hnn : 0 ≤ (7 / 30000 : ℝ) * (8 / 15 : ℝ) ^ k := by positivity
      calc ‖x (k + 1) - x k‖
          = Real.sqrt (‖x (k + 1) - x k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (((7 / 30000 : ℝ) * (8 / 15 : ℝ) ^ k) ^ 2) := by rw [hsq]
        _ = (7 / 30000 : ℝ) * (8 / 15 : ℝ) ^ k := Real.sqrt_sq hnn
    rw [hnorm_eq]
    have hpow : (8 / 15 : ℝ) ^ 3 ≤ (8 / 15 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    nlinarith
  have h42_comp := theorem_4_2 hbot hlsc hxbar_dom hxbar_stat hwc hρ hδ hγ h2γ hlam
    hconv_eg hσ_pos hσ_lt hβ_lt halgo (by norm_num : (0 : ℝ) < 1 / 100000) hx0_dom hstep
  obtain ⟨_, _, _, _⟩ := h31
  obtain ⟨_, _⟩ := h41_conv
  exact ⟨hx0_ne, hx0_not_stat, hbot, hlsc, hbdd, hxbar_dom, hxbar_stat, hwc, hρ, hδ, hlam_bar,
    hγ, h2γ_bar, h2γ, hlam, hconv_eg, hσ_pos, hσ_lt, hβ_lt, hx0_ball,
    x, z, hx0_eq, halgo, hx0_dom, 1 / 100000, by norm_num, 3, le_rfl, hstep⟩

end JointNonVacuityWitness

end Papers.arxiv_2308_02014
