module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Rastegaev, "On the sufficient
   conditions for the S-shaped Buckley--Leverett function", arXiv:2303.16803,
   https://arxiv.org/abs/2303.16803. Original paper copyright (c) 2023 Nikita Rastegaev,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_16803.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Counterexamples for the Convex Mobility Conjecture

This module formalizes the counterexample theory for the Buckley--Leverett fractional flow function
associated with equal convex mobilities $m_a = m_b = m$ not satisfying condition `(C4)`:

- General inflection-point criterion showing that if $m$ is a convex mobility twice differentiable
  around $1/2$ with $(m'' / m^3)'(1/2) > 0$, then $f(s) = m(s) / (m(s) + m(1 - s))$ satisfies
  $f''(1/2) = 0$ and $f'''(1/2) > 0$, forcing at least two further inflection points in $(0, 1/2)$
  and $(1/2, 1)$ and hence refuting S-shapedness.
- First counterexample $m_1(s) = s^{11/10} \exp(s^{10})$: satisfies `IsConvexMobility`, fails
  `IsMobilityClass`, satisfies $(m_1'' / m_1^3)'(1/2) > 0$, and produces at least three inflection
  points.
- Second counterexample $m_2(s) = s^{11/10} (1 + 15 s^{10})$: satisfies `IsConvexMobility`, fails
  `IsMobilityClass`, satisfies $(m_2'' / m_2^3)'(1/2) > 0$, and produces at least three inflection
  points.
- Third counterexample $m_3(s) = s^{11/10} (1 + 15 s^{30})$: satisfies `IsConvexMobility`, fails
  `IsMobilityClass`, and satisfies $f'''(1/2) < 0$, yet still fails to be S-shaped by exhibiting at
  least five inflection points in $(0, 1)$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2303.16803»`:

- `Papers.«arxiv-2303.16803».exists_three_inflection_points_of_deriv_deriv_div_cube_pos`,
  `Papers.«arxiv-2303.16803».not_isSShaped_of_deriv_deriv_div_cube_pos`.
- `Papers.«arxiv-2303.16803».ceExpMob`, `Papers.«arxiv-2303.16803».ceExpMob_def`,
  `Papers.«arxiv-2303.16803».isConvexMobility_ceExpMob`,
  `Papers.«arxiv-2303.16803».not_isMobilityClass_ceExpMob`,
  `Papers.«arxiv-2303.16803».deriv_deriv_div_cube_ceExpMob_half_pos`,
  `Papers.«arxiv-2303.16803».exists_three_inflection_points_ceExpMob`,
  `Papers.«arxiv-2303.16803».not_isSShaped_ceExpMob`.
- `Papers.«arxiv-2303.16803».cePolyMob`, `Papers.«arxiv-2303.16803».cePolyMob_def`,
  `Papers.«arxiv-2303.16803».isConvexMobility_cePolyMob`,
  `Papers.«arxiv-2303.16803».not_isMobilityClass_cePolyMob`,
  `Papers.«arxiv-2303.16803».deriv_deriv_div_cube_cePolyMob_half_pos`,
  `Papers.«arxiv-2303.16803».exists_three_inflection_points_cePolyMob`,
  `Papers.«arxiv-2303.16803».not_isSShaped_cePolyMob`.
- `Papers.«arxiv-2303.16803».ceFiveMob`, `Papers.«arxiv-2303.16803».ceFiveMob_def`,
  `Papers.«arxiv-2303.16803».isConvexMobility_ceFiveMob`,
  `Papers.«arxiv-2303.16803».not_isMobilityClass_ceFiveMob`,
  `Papers.«arxiv-2303.16803».deriv_deriv_deriv_fractionalFlow_ceFiveMob_half_neg`,
  `Papers.«arxiv-2303.16803».exists_five_inflection_points_ceFiveMob`,
  `Papers.«arxiv-2303.16803».not_isSShaped_ceFiveMob`.

## Source correspondence

- `main.tex`:
  - Section 3, `\label{sec:counter}` and `\label{counterexample_property}` (general instability
    criterion at $s = 1/2$):
    `Papers.«arxiv-2303.16803».exists_three_inflection_points_of_deriv_deriv_div_cube_pos`,
    `Papers.«arxiv-2303.16803».not_isSShaped_of_deriv_deriv_div_cube_pos`.
  - Section 3, `\label{sec:counter}` and Appendix `\label{ap:A}` (first counterexample
    $m_1(s) = s^{1.1} e^{s^{10}}$): `Papers.«arxiv-2303.16803».ceExpMob`,
    `Papers.«arxiv-2303.16803».isConvexMobility_ceExpMob`,
    `Papers.«arxiv-2303.16803».not_isMobilityClass_ceExpMob`,
    `Papers.«arxiv-2303.16803».deriv_deriv_div_cube_ceExpMob_half_pos`,
    `Papers.«arxiv-2303.16803».exists_three_inflection_points_ceExpMob`,
    `Papers.«arxiv-2303.16803».not_isSShaped_ceExpMob`.
  - Section 3, `\label{sec:counter}` and Appendix `\label{ap:A}` (second counterexample
    $m_2(s) = s^{1.1}(1 + 15 s^{10})$): `Papers.«arxiv-2303.16803».cePolyMob`,
    `Papers.«arxiv-2303.16803».isConvexMobility_cePolyMob`,
    `Papers.«arxiv-2303.16803».not_isMobilityClass_cePolyMob`,
    `Papers.«arxiv-2303.16803».deriv_deriv_div_cube_cePolyMob_half_pos`,
    `Papers.«arxiv-2303.16803».exists_three_inflection_points_cePolyMob`,
    `Papers.«arxiv-2303.16803».not_isSShaped_cePolyMob`.
  - Section 3, `\label{sec:counter}` and Appendix `\label{ap:A}` (five-inflection-point
    counterexample $m_3(s) = s^{1.1}(1 + 15 s^{30})$): `Papers.«arxiv-2303.16803».ceFiveMob`,
    `Papers.«arxiv-2303.16803».isConvexMobility_ceFiveMob`,
    `Papers.«arxiv-2303.16803».not_isMobilityClass_ceFiveMob`,
    `Papers.«arxiv-2303.16803».deriv_deriv_deriv_fractionalFlow_ceFiveMob_half_neg`,
    `Papers.«arxiv-2303.16803».exists_five_inflection_points_ceFiveMob`,
    `Papers.«arxiv-2303.16803».not_isSShaped_ceFiveMob`.
-/

public section

namespace Papers.arxiv_2303_16803

noncomputable section

open Set
open scoped Topology

/-! ### General instability criterion at `1 / 2` -/

section InflectionCriterion

private lemma differentiableAt_deriv_deriv_fractionalFlow_half {m : ℝ → ℝ}
    (hm : IsConvexMobility m) (hm'' : DifferentiableAt ℝ (deriv (deriv m)) (1 / 2)) :
    DifferentiableAt ℝ (deriv (deriv (fractionalFlow m m))) (1 / 2) := by
  have hs₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hev_f'' : deriv (deriv (fractionalFlow m m)) =ᶠ[𝓝 (1 / 2)]
      fun y ↦ (deriv (fluxNumer m m) y * sumMob m m y -
        2 * deriv (sumMob m m) y * fluxNumer m m y) / sumMob m m y ^ 3 := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with y hy
    exact deriv_deriv_fractionalFlow hm hm hy
  have hev_h' : deriv (fluxNumer m m) =ᶠ[𝓝 (1 / 2)]
      fun y ↦ deriv (deriv m) y * m (1 - y) - m y * deriv (deriv m) (1 - y) := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with y hy
    exact deriv_fluxNumer hm hm hy
  have hm_at : DifferentiableAt ℝ m (1 / 2) := (hm.hasDerivAt_of_mem_Ioo hs₀).differentiableAt
  have hsub : DifferentiableAt ℝ (fun y : ℝ ↦ 1 - y) (1 / 2) :=
    (differentiableAt_const (1 : ℝ)).fun_sub differentiableAt_id
  have hm_sub : DifferentiableAt ℝ (fun y ↦ m (1 - y)) (1 / 2) := by
    have hm1 : DifferentiableAt ℝ m (1 - 1 / 2) := by rwa [h12]
    exact hm1.comp (1 / 2) hsub
  have hm''_sub : DifferentiableAt ℝ (fun y ↦ deriv (deriv m) (1 - y)) (1 / 2) := by
    have hm2 : DifferentiableAt ℝ (deriv (deriv m)) (1 - 1 / 2) := by rwa [h12]
    exact hm2.comp (1 / 2) hsub
  have hh' : DifferentiableAt ℝ (deriv (fluxNumer m m)) (1 / 2) :=
    ((hm''.mul hm_sub).sub (hm_at.mul hm''_sub)).congr_of_eventuallyEq hev_h'
  have hM : DifferentiableAt ℝ (sumMob m m) (1 / 2) :=
    (hasDerivAt_sumMob hm hm hs₀).differentiableAt
  have hM' : DifferentiableAt ℝ (deriv (sumMob m m)) (1 / 2) :=
    (hasDerivAt_deriv_sumMob hm hm hs₀).differentiableAt
  have hh : DifferentiableAt ℝ (fluxNumer m m) (1 / 2) :=
    (hasDerivAt_fluxNumer hm hm hs₀).differentiableAt
  have hM3 : sumMob m m (1 / 2) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (sumMob_pos_of_mem_Icc hm hm (Ioo_subset_Icc_self hs₀)).ne'
  have hnum : DifferentiableAt ℝ (fun y ↦ deriv (fluxNumer m m) y * sumMob m m y -
      2 * deriv (sumMob m m) y * fluxNumer m m y) (1 / 2) :=
    (hh'.mul hM).sub (((differentiableAt_const _).mul hM').mul hh)
  exact (hnum.div (DifferentiableAt.pow hM 3) hM3).congr_of_eventuallyEq hev_f''

/-- If a convex mobility `m` satisfies `0 < deriv (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2)`,
then `fractionalFlow m m` has an inflection point at `1 / 2` with positive third derivative and
at least two additional inflection points in `(0, 1 / 2)` and `(1 / 2, 1)`. -/
theorem exists_three_inflection_points_of_deriv_deriv_div_cube_pos {m : ℝ → ℝ}
    (hm : IsConvexMobility m)
    (hpos : 0 < deriv (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2)) :
    deriv (deriv (fractionalFlow m m)) (1 / 2) = 0 ∧
      0 < deriv (deriv (deriv (fractionalFlow m m))) (1 / 2) ∧
      ∃ s₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ s₂ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        deriv (deriv (fractionalFlow m m)) s₁ = 0 ∧
        deriv (deriv (fractionalFlow m m)) s₂ = 0 := by
  have hs₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hq_diff : DifferentiableAt ℝ (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2) :=
    differentiableAt_of_deriv_ne_zero hpos.ne'
  have hm_pow : DifferentiableAt ℝ (fun s ↦ m s ^ 3) (1 / 2) :=
    (hm.hasDerivAt_of_mem_Ioo hs₀).differentiableAt.pow 3
  have hev_m'' : (fun s ↦ (deriv (deriv m) s / m s ^ 3) * m s ^ 3) =ᶠ[𝓝 (1 / 2 : ℝ)]
      deriv (deriv m) := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    exact div_mul_cancel₀ _ (pow_ne_zero 3 (hm.pos_of_mem_Ioo hs).ne')
  have hm'' : DifferentiableAt ℝ (deriv (deriv m)) (1 / 2) :=
    (hq_diff.mul hm_pow).congr_of_eventuallyEq hev_m''.symm
  have hf''_half : deriv (deriv (fractionalFlow m m)) (1 / 2) = 0 :=
    deriv_deriv_fractionalFlow_half_self hm
  have hm_half : 0 < m (1 / 2) := hm.pos_of_mem_Ioo hs₀
  have hf'''_half : 0 < deriv (deriv (deriv (fractionalFlow m m))) (1 / 2) := by
    rw [deriv_deriv_deriv_fractionalFlow_half_self hm hm'']
    exact mul_pos (by positivity) hpos
  have hf''_diff : DifferentiableAt ℝ (deriv (deriv (fractionalFlow m m))) (1 / 2) :=
    differentiableAt_deriv_deriv_fractionalFlow_half hm hm''
  have hlt_nhds : ∀ᶠ x in 𝓝[<] (1 / 2 : ℝ),
      deriv (deriv (fractionalFlow m m)) x < deriv (deriv (fractionalFlow m m)) (1 / 2) :=
    hf''_diff.hasDerivAt.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos hf'''_half
  have hIoo_mem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) :=
    Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨a, ha_lt, ha_mem⟩ := (hlt_nhds.and hIoo_mem).exists
  rw [hf''_half] at ha_lt
  have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_mem.1, lt_trans ha_mem.2 (by norm_num)⟩
  let g : ℝ → ℝ := derivWithin (fractionalFlow m m) (Set.Icc 0 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 a) :=
    (continuousOn_derivWithin_fractionalFlow_Icc hm hm).mono
      (Icc_subset_Icc_right (le_trans ha_mem.2.le (by norm_num)))
  have hg_deriv : ∀ x ∈ Set.Ioo 0 a,
      HasDerivAt g (deriv (deriv (fractionalFlow m m)) x) x := by
    intro x hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hx.1, lt_trans hx.2 (lt_trans ha_mem.2 (by norm_num))⟩
    have hev : g =ᶠ[𝓝 x] deriv (fractionalFlow m m) := by
      filter_upwards [Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hfd : HasDerivAt (deriv (fractionalFlow m m))
        (deriv (deriv (fractionalFlow m m)) x) x :=
      (hasDerivAt_deriv_fractionalFlow hm hm hx_Ioo).differentiableAt.hasDerivAt
    exact hfd.congr_of_eventuallyEq hev
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
    (deriv (deriv (fractionalFlow m m))) ha_mem.1 hg_cont hg_deriv
  have hg0 : g 0 = 0 := derivWithin_fractionalFlow_Icc_zero hm hm
  have hga : 0 < g a := by
    have hga_eq : g a = deriv (fractionalFlow m m) a :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ha_Ioo.1 ha_Ioo.2)
    rw [hga_eq, deriv_fractionalFlow hm hm ha_Ioo]
    exact div_pos (fluxNumer_pos_of_mem_Ioo hm hm ha_Ioo)
      (pow_pos (sumMob_pos_of_mem_Icc hm hm (Ioo_subset_Icc_self ha_Ioo)) 2)
  have hc_pos : 0 < deriv (deriv (fractionalFlow m m)) c := by
    rw [hc_eq]
    exact div_pos (by linarith) (sub_pos.mpr ha_mem.1)
  have hca_sub : Set.Icc c a ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le hc_mem.1 hx.1, lt_of_le_of_lt hx.2 ha_Ioo.2⟩
  have hf''_cont : ContinuousOn (deriv (deriv (fractionalFlow m m))) (Set.Icc c a) :=
    (continuousOn_deriv_deriv_fractionalFlow_Ioo hm hm).mono hca_sub
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc' hc_mem.2.le hf''_cont
    ⟨ha_lt.le, hc_pos.le⟩
  have hs₁_ne_c : s₁ ≠ c := by
    rintro rfl
    linarith
  have hs₁_ne_a : s₁ ≠ a := by
    rintro rfl
    linarith
  have hs₁_Ioo : s₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_trans hc_mem.1 (lt_of_le_of_ne hs₁_mem.1 hs₁_ne_c.symm),
      lt_trans (lt_of_le_of_ne hs₁_mem.2 hs₁_ne_a) ha_mem.2⟩
  have hs₂_Ioo : 1 - s₁ ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    ⟨by linarith [hs₁_Ioo.2], by linarith [hs₁_Ioo.1]⟩
  have hs₂_eq : deriv (deriv (fractionalFlow m m)) (1 - s₁) = 0 := by
    rw [deriv_deriv_fractionalFlow_one_sub_self hm
      ⟨hs₁_Ioo.1, lt_trans hs₁_Ioo.2 (by norm_num)⟩, hs₁_eq, neg_zero]
  exact ⟨hf''_half, hf'''_half, s₁, hs₁_Ioo, 1 - s₁, hs₂_Ioo, hs₁_eq, hs₂_eq⟩

/-- Under the hypotheses of `exists_three_inflection_points_of_deriv_deriv_div_cube_pos`,
`fractionalFlow m m` is not S-shaped on `(0, 1)`. -/
theorem not_isSShaped_of_deriv_deriv_div_cube_pos {m : ℝ → ℝ}
    (hm : IsConvexMobility m)
    (hpos : 0 < deriv (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2)) :
    ¬ IsSShaped (fractionalFlow m m) := by
  intro hS
  rw [isSShaped_iff] at hS
  obtain ⟨hf''_half, _, s₁, hs₁_Ioo, _, _, hs₁_eq, _⟩ :=
    exists_three_inflection_points_of_deriv_deriv_div_cube_pos hm hpos
  have hs₁_01 : s₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁_Ioo.1, lt_trans hs₁_Ioo.2 (by norm_num)⟩
  have hhalf_01 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have heq : s₁ = 1 / 2 := hS.unique ⟨hs₁_01, hs₁_eq⟩ ⟨hhalf_01, hf''_half⟩
  linarith [hs₁_Ioo.2]

end InflectionCriterion

/-! ### Shared `s^(11/10) * g(s)` helpers -/

section SharedHelpers

private lemma isConvexMobility_rpow_mul {g : ℝ → ℝ}
    (hg1 : ContDiffOn ℝ 1 g (Set.Icc 0 1)) (hg2 : ContDiffOn ℝ 2 g (Set.Ioo 0 1))
    (hm'' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv (fun t ↦ t ^ (11 / 10 : ℝ) * g t)) s) :
    IsConvexMobility (fun s ↦ s ^ (11 / 10 : ℝ) * g s) := by
  have hrpow1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ (11 / 10 : ℝ)) (Set.Icc 0 1) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (p := (11 / 10 : ℝ)) (by norm_num)).contDiffOn
  have hrpow2 : ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ (11 / 10 : ℝ)) (Set.Ioo 0 1) :=
    contDiffOn_id.rpow_const_of_ne (fun s hs ↦ hs.1.ne')
  refine isConvexMobility_of_contDiffOn (hrpow1.mul hg1) (hrpow2.mul hg2) ?_ ?_ hm''
  · simp [Real.zero_rpow (by norm_num : (11 / 10 : ℝ) ≠ 0)]
  · have hr0 : HasDerivWithinAt (fun s : ℝ ↦ s ^ (11 / 10 : ℝ)) 0 (Set.Icc 0 1) 0 := by
      have h := (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := (11 / 10 : ℝ))
        (Or.inr (by norm_num))).hasDerivWithinAt (s := Set.Icc 0 1)
      rw [show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 10 : ℝ) ≠ 0), mul_zero] at h
      exact h
    have hg0 : HasDerivWithinAt g (derivWithin g (Set.Icc 0 1) 0) (Set.Icc 0 1) 0 :=
      (hg1.differentiableOn one_ne_zero 0 (left_mem_Icc.2 zero_le_one)).hasDerivWithinAt
    have hmul : HasDerivWithinAt (fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * g s) 0 (Set.Icc 0 1) 0 := by
      have h0 := hr0.fun_mul hg0
      rwa [zero_mul, Real.zero_rpow (by norm_num : (11 / 10 : ℝ) ≠ 0), zero_mul, add_zero] at h0
    exact hmul.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))

private lemma rpow_add_one_sub {s p : ℝ} (hs : 0 < s) : s ^ p = s * s ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring]
  rw [Real.rpow_add hs, Real.rpow_one]

private lemma rpow_inv_mul_rpow {s p : ℝ} (hs : 0 < s) : s ^ (p - 1) = s⁻¹ * s ^ p := by
  have h := rpow_add_one_sub (s := s) (p := p) hs
  have hs0 : s ≠ 0 := hs.ne'
  field_simp at h ⊢
  linarith

end SharedHelpers

/-! ### Exponential counterexample `s^(11/10) * exp(s^10)` -/

section ExpCounterexample

/-- First counterexample mobility `ceExpMob s = s ^ (11 / 10 : ℝ) * Real.exp (s ^ 10)`. -/
def ceExpMob (s : ℝ) : ℝ :=
  s ^ (11 / 10 : ℝ) * Real.exp (s ^ 10)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».ceExpMob`. -/
theorem ceExpMob_def (s : ℝ) :
    ceExpMob s = s ^ (11 / 10 : ℝ) * Real.exp (s ^ 10) := by rfl

private lemma hasDerivAt_ceExpMob {s : ℝ} (hs : 0 < s) :
    HasDerivAt ceExpMob
      (s ^ (1 / 10 : ℝ) * Real.exp (s ^ 10) * (11 / 10 + 10 * s ^ 10)) s := by
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (11 / 10 : ℝ))
      ((11 / 10 : ℝ) * s ^ (1 / 10 : ℝ)) s := by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (11 / 10 : ℝ)) (Or.inl hs.ne')
    rwa [show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num] at h
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 10))
      (Real.exp (s ^ 10) * (10 * s ^ 9)) s := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 10) (10 * s ^ 9) s := by
      simpa using hasDerivAt_pow 10 s
    exact (Real.hasDerivAt_exp (s ^ 10)).comp s hp
  refine (hrpow.fun_mul hexp).congr_deriv ?_
  have hs_id : s ^ (11 / 10 : ℝ) = s * s ^ (1 / 10 : ℝ) := by
    have h := rpow_add_one_sub (p := (11 / 10 : ℝ)) hs
    rwa [show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num] at h
  rw [hs_id]
  ring

private lemma hasDerivAt_deriv_ceExpMob {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv ceExpMob)
      (s ^ (-9 / 10 : ℝ) * Real.exp (s ^ 10) * (11 / 100 + 112 * s ^ 10 + 100 * s ^ 20)) s := by
  have hev : deriv ceExpMob =ᶠ[𝓝 s]
      fun x ↦ x ^ (1 / 10 : ℝ) * Real.exp (x ^ 10) * (11 / 10 + 10 * x ^ 10) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (hasDerivAt_ceExpMob hx).deriv
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 10 : ℝ))
      ((1 / 10 : ℝ) * s ^ (-9 / 10 : ℝ)) s := by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 10 : ℝ)) (Or.inl hs.ne')
    rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 10))
      (Real.exp (s ^ 10) * (10 * s ^ 9)) s := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 10) (10 * s ^ 9) s := by
      simpa using hasDerivAt_pow 10 s
    exact (Real.hasDerivAt_exp (s ^ 10)).comp s hp
  have hpoly : HasDerivAt (fun x : ℝ ↦ (11 / 10 : ℝ) + 10 * x ^ 10) (100 * s ^ 9) s := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 10) (10 * s ^ 9) s := by
      simpa using hasDerivAt_pow 10 s
    have h := (hasDerivAt_const s (11 / 10 : ℝ)).fun_add (hp.const_mul 10)
    refine h.congr_deriv ?_
    ring
  refine ((hrpow.fun_mul hexp).fun_mul hpoly).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hs_id : s ^ (1 / 10 : ℝ) = s * s ^ (-9 / 10 : ℝ) := by
    have h := rpow_add_one_sub (p := (1 / 10 : ℝ)) hs
    rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h
  rw [hs_id]
  ring

/-- `ceExpMob` is a convex mobility satisfying `(C1)`--`(C3)`. -/
theorem isConvexMobility_ceExpMob : IsConvexMobility ceExpMob := by
  have hg : ContDiff ℝ 2 (fun s : ℝ ↦ Real.exp (s ^ 10)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 10)
  have hce : ceExpMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * Real.exp (s ^ 10) :=
    funext ceExpMob_def
  rw [hce]
  refine isConvexMobility_rpow_mul (hg.of_le one_le_two).contDiffOn hg.contDiffOn fun s hs ↦ ?_
  rw [← hce, (hasDerivAt_deriv_ceExpMob hs.1).deriv]
  have hs_pos : 0 < s := hs.1
  positivity

/-- `ceExpMob` fails condition `(C4)` and therefore does not belong to `IsMobilityClass`. -/
theorem not_isMobilityClass_ceExpMob : ¬ IsMobilityClass ceExpMob := by
  intro hm
  have hanti := hm.strictAntiOn_deriv_deriv_div_deriv
  have hs₁ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hs₂ : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt : deriv (deriv ceExpMob) (3 / 4) / deriv ceExpMob (3 / 4) <
      deriv (deriv ceExpMob) (1 / 2) / deriv ceExpMob (1 / 2) :=
    hanti hs₁ hs₂ (by norm_num)
  have hratio : ∀ s : ℝ, 0 < s → deriv (deriv ceExpMob) s / deriv ceExpMob s =
      (11 / 100 + 112 * s ^ 10 + 100 * s ^ 20) / (s * (11 / 10 + 10 * s ^ 10)) := by
    intro s hs
    rw [(hasDerivAt_deriv_ceExpMob hs).deriv, (hasDerivAt_ceExpMob hs).deriv]
    have h1 : s ^ (1 / 10 : ℝ) = s * s ^ (-9 / 10 : ℝ) := by
      have h := rpow_add_one_sub (p := (1 / 10 : ℝ)) hs
      rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h
    have hsr : s ^ (-9 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hexp : Real.exp (s ^ 10) ≠ 0 := Real.exp_ne_zero _
    have hden : 11 / 10 + 10 * s ^ 10 ≠ 0 := by positivity
    rw [h1]
    field_simp
  rw [hratio (3 / 4) (by norm_num), hratio (1 / 2) (by norm_num)] at hlt
  norm_num at hlt

/-- At `s = 1 / 2`, the derivative of `ceExpMob'' / ceExpMob ^ 3` is positive. -/
theorem deriv_deriv_div_cube_ceExpMob_half_pos :
    0 < deriv (fun s ↦ deriv (deriv ceExpMob) s / ceExpMob s ^ 3) (1 / 2) := by
  have hev : (fun s ↦ deriv (deriv ceExpMob) s / ceExpMob s ^ 3) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun s ↦ s ^ (-21 / 5 : ℝ) * Real.exp (-2 * s ^ 10) *
        (11 / 100 + 112 * s ^ 10 + 100 * s ^ 20) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    rw [(hasDerivAt_deriv_ceExpMob hs).deriv, ceExpMob_def]
    have hp1 : (s ^ (11 / 10 : ℝ)) ^ 3 = s ^ (33 / 10 : ℝ) := by
      rw [← Real.rpow_mul_natCast hs.le]
      norm_num
    have hp2 : s ^ (-9 / 10 : ℝ) / s ^ (33 / 10 : ℝ) = s ^ (-21 / 5 : ℝ) := by
      rw [← Real.rpow_sub hs]
      norm_num
    have hexp1 : Real.exp (s ^ 10) ^ 3 = Real.exp (3 * s ^ 10) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp2 : Real.exp (s ^ 10) / Real.exp (3 * s ^ 10) = Real.exp (-2 * s ^ 10) := by
      rw [← Real.exp_sub]
      ring_nf
    rw [mul_pow, hp1, hexp1]
    calc
      s ^ (-9 / 10 : ℝ) * Real.exp (s ^ 10) * (11 / 100 + 112 * s ^ 10 + 100 * s ^ 20) /
          (s ^ (33 / 10 : ℝ) * Real.exp (3 * s ^ 10))
          = (s ^ (-9 / 10 : ℝ) / s ^ (33 / 10 : ℝ)) *
              (Real.exp (s ^ 10) / Real.exp (3 * s ^ 10)) *
              (11 / 100 + 112 * s ^ 10 + 100 * s ^ 20) := by ring
      _ = s ^ (-21 / 5 : ℝ) * Real.exp (-2 * s ^ 10) *
            (11 / 100 + 112 * s ^ 10 + 100 * s ^ 20) := by rw [hp2, hexp2]
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-21 / 5 : ℝ))
      ((-21 / 5 : ℝ) * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ)) (1 / 2) := by
    have h := Real.hasDerivAt_rpow_const (x := (1 / 2 : ℝ)) (p := (-21 / 5 : ℝ)) (Or.inl hs.ne')
    rwa [show (-21 / 5 : ℝ) - 1 = -26 / 5 by norm_num] at h
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x ^ 10))
      (Real.exp (-2 * (1 / 2 : ℝ) ^ 10) * (-20 * (1 / 2 : ℝ) ^ 9)) (1 / 2) := by
    have hp : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 10) (-20 * (1 / 2 : ℝ) ^ 9) (1 / 2) := by
      refine ((hasDerivAt_pow 10 (1 / 2 : ℝ)).const_mul (-2)).congr_deriv ?_
      ring
    exact (Real.hasDerivAt_exp _).comp (1 / 2) hp
  have hpoly : HasDerivAt (fun x : ℝ ↦ (11 / 100 : ℝ) + 112 * x ^ 10 + 100 * x ^ 20)
      (1120 * (1 / 2 : ℝ) ^ 9 + 2000 * (1 / 2 : ℝ) ^ 19) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (11 / 100 : ℝ) + 112 * x ^ 10)
        (1120 * (1 / 2 : ℝ) ^ 9) (1 / 2) := by
      have hp := (hasDerivAt_const (1 / 2 : ℝ) (11 / 100 : ℝ)).fun_add
        ((hasDerivAt_pow 10 (1 / 2 : ℝ)).const_mul 112)
      refine hp.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 100 * x ^ 20) (2000 * (1 / 2 : ℝ) ^ 19) (1 / 2) := by
      refine ((hasDerivAt_pow 20 (1 / 2 : ℝ)).const_mul 100).congr_deriv ?_
      ring
    exact h1.fun_add h2
  have hd := ((hrpow.fun_mul hexp).fun_mul hpoly).congr_of_eventuallyEq hev
  rw [hd.deriv]
  have h12 : (1 / 2 : ℝ) ^ (-21 / 5 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) := by
    have h := rpow_add_one_sub (p := (-21 / 5 : ℝ)) hs
    rwa [show (-21 / 5 : ℝ) - 1 = -26 / 5 by norm_num] at h
  rw [h12]
  have hfac : (-21 / 5 * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) * Real.exp (-2 * (1 / 2 : ℝ) ^ 10) +
        (1 / 2 * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ)) *
          (Real.exp (-2 * (1 / 2 : ℝ) ^ 10) * (-20 * (1 / 2 : ℝ) ^ 9))) *
        (11 / 100 + 112 * (1 / 2 : ℝ) ^ 10 + 100 * (1 / 2 : ℝ) ^ 20) +
      (1 / 2 * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ)) * Real.exp (-2 * (1 / 2 : ℝ) ^ 10) *
        (1120 * (1 / 2 : ℝ) ^ 9 + 2000 * (1 / 2 : ℝ) ^ 19)
      = (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) * Real.exp (-2 * (1 / 2 : ℝ) ^ 10) *
          ((-21 / 5) * (11 / 100 + 112 * (1 / 2 : ℝ) ^ 10 + 100 * (1 / 2 : ℝ) ^ 20) +
            (-20 * (1 / 2 : ℝ) ^ 10) *
              (11 / 100 + 112 * (1 / 2 : ℝ) ^ 10 + 100 * (1 / 2 : ℝ) ^ 20) +
            (1120 * (1 / 2 : ℝ) ^ 10 + 2000 * (1 / 2 : ℝ) ^ 20)) := by ring
  rw [hfac]
  have hnum : 0 < (-21 / 5 : ℝ) *
        (11 / 100 + 112 * (1 / 2 : ℝ) ^ 10 + 100 * (1 / 2 : ℝ) ^ 20) +
      (-20 * (1 / 2 : ℝ) ^ 10) *
        (11 / 100 + 112 * (1 / 2 : ℝ) ^ 10 + 100 * (1 / 2 : ℝ) ^ 20) +
      (1120 * (1 / 2 : ℝ) ^ 10 + 2000 * (1 / 2 : ℝ) ^ 20) := by norm_num
  positivity

/-- The fractional flow for `ceExpMob` has an inflection point at `1 / 2` with positive third
derivative and at least two further inflection points in `(0, 1 / 2)` and `(1 / 2, 1)`. -/
theorem exists_three_inflection_points_ceExpMob :
    deriv (deriv (fractionalFlow ceExpMob ceExpMob)) (1 / 2) = 0 ∧
      0 < deriv (deriv (deriv (fractionalFlow ceExpMob ceExpMob))) (1 / 2) ∧
      ∃ s₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ s₂ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        deriv (deriv (fractionalFlow ceExpMob ceExpMob)) s₁ = 0 ∧
        deriv (deriv (fractionalFlow ceExpMob ceExpMob)) s₂ = 0 :=
  exists_three_inflection_points_of_deriv_deriv_div_cube_pos isConvexMobility_ceExpMob
    deriv_deriv_div_cube_ceExpMob_half_pos

/-- The fractional flow for `ceExpMob` is not S-shaped on `(0, 1)`. -/
theorem not_isSShaped_ceExpMob : ¬ IsSShaped (fractionalFlow ceExpMob ceExpMob) :=
  not_isSShaped_of_deriv_deriv_div_cube_pos isConvexMobility_ceExpMob
    deriv_deriv_div_cube_ceExpMob_half_pos

end ExpCounterexample

/-! ### Polynomial-factor counterexamples `s^(11/10) * (1 + 15 * s^n)` -/

section PolyCounterexamples

private lemma hasDerivAt_rpow_poly {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n))
      (s ^ (1 / 10 : ℝ) * (11 / 10 + 15 * ((n : ℝ) + 11 / 10) * s ^ n)) s := by
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (11 / 10 : ℝ))
      ((11 / 10 : ℝ) * s ^ (1 / 10 : ℝ)) s := by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (11 / 10 : ℝ)) (Or.inl hs.ne')
    rwa [show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num] at h
  have hpoly : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + 15 * x ^ n)
      (15 * (n : ℝ) * s ^ (n - 1)) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_pow n s).const_mul 15)
    refine h.congr_deriv ?_
    ring
  refine (hrpow.fun_mul hpoly).congr_deriv ?_
  have hs_id : s ^ (11 / 10 : ℝ) = s * s ^ (1 / 10 : ℝ) := by
    have h := rpow_add_one_sub (p := (11 / 10 : ℝ)) hs
    rwa [show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num] at h
  have hpow : s * s ^ (n - 1) = s ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hs_id]
  calc
    11 / 10 * s ^ (1 / 10 : ℝ) * (1 + 15 * s ^ n) +
        s * s ^ (1 / 10 : ℝ) * (15 * (n : ℝ) * s ^ (n - 1))
        = s ^ (1 / 10 : ℝ) * (11 / 10 * (1 + 15 * s ^ n) +
            15 * (n : ℝ) * (s * s ^ (n - 1))) := by ring
    _ = s ^ (1 / 10 : ℝ) * (11 / 10 + 15 * ((n : ℝ) + 11 / 10) * s ^ n) := by
        rw [hpow]; ring

private lemma hasDerivAt_deriv_rpow_poly {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n))
      (s ^ (-9 / 10 : ℝ) *
        (11 / 100 + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * s ^ n)) s := by
  have hev : deriv (fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n)) =ᶠ[𝓝 s]
      fun x ↦ x ^ (1 / 10 : ℝ) * (11 / 10 + 15 * ((n : ℝ) + 11 / 10) * x ^ n) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (hasDerivAt_rpow_poly hn hx).deriv
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 10 : ℝ))
      ((1 / 10 : ℝ) * s ^ (-9 / 10 : ℝ)) s := by
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 10 : ℝ)) (Or.inl hs.ne')
    rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h
  have hpoly : HasDerivAt (fun x : ℝ ↦ (11 / 10 : ℝ) + 15 * ((n : ℝ) + 11 / 10) * x ^ n)
      (15 * ((n : ℝ) + 11 / 10) * (n : ℝ) * s ^ (n - 1)) s := by
    have h := (hasDerivAt_const s (11 / 10 : ℝ)).fun_add
      ((hasDerivAt_pow n s).const_mul (15 * ((n : ℝ) + 11 / 10)))
    refine h.congr_deriv ?_
    ring
  refine (hrpow.fun_mul hpoly).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hs_id : s ^ (1 / 10 : ℝ) = s * s ^ (-9 / 10 : ℝ) := by
    have h := rpow_add_one_sub (p := (1 / 10 : ℝ)) hs
    rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h
  have hpow : s * s ^ (n - 1) = s ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hs_id]
  calc
    1 / 10 * s ^ (-9 / 10 : ℝ) * (11 / 10 + 15 * ((n : ℝ) + 11 / 10) * s ^ n) +
        s * s ^ (-9 / 10 : ℝ) * (15 * ((n : ℝ) + 11 / 10) * (n : ℝ) * s ^ (n - 1))
        = s ^ (-9 / 10 : ℝ) * (1 / 10 * (11 / 10 + 15 * ((n : ℝ) + 11 / 10) * s ^ n) +
            15 * ((n : ℝ) + 11 / 10) * (n : ℝ) * (s * s ^ (n - 1))) := by ring
    _ = s ^ (-9 / 10 : ℝ) *
          (11 / 100 + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * s ^ n) := by
        rw [hpow]; ring

private lemma isConvexMobility_rpow_poly {n : ℕ} (hn : 1 ≤ n) :
    IsConvexMobility (fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ n)) := by
  have hg : ContDiff ℝ 2 (fun s : ℝ ↦ (1 : ℝ) + 15 * s ^ n) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow n))
  refine isConvexMobility_rpow_mul (hg.of_le one_le_two).contDiffOn hg.contDiffOn fun s hs ↦ ?_
  rw [(hasDerivAt_deriv_rpow_poly hn hs.1).deriv]
  have hs_pos : 0 < s := hs.1
  positivity

private lemma differentiableAt_deriv_deriv_rpow_poly_half {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableAt ℝ
      (deriv (deriv fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ n))) (1 / 2) := by
  have hev : deriv (deriv fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ n)) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun s ↦ s ^ (-9 / 10 : ℝ) *
        (11 / 100 + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * s ^ n) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact (hasDerivAt_deriv_rpow_poly hn hs).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hr : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (-9 / 10 : ℝ)) (1 / 2) :=
    (Real.hasDerivAt_rpow_const (x := (1 / 2 : ℝ)) (p := -9 / 10)
      (Or.inl (by norm_num))).differentiableAt
  have hp : DifferentiableAt ℝ
      (fun s : ℝ ↦ (11 / 100 : ℝ) + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * s ^ n)
      (1 / 2) := by fun_prop
  exact hr.mul hp

private lemma deriv_deriv_div_cube_rpow_poly_half {n : ℕ} (hn : 1 ≤ n) :
    deriv (fun s ↦ deriv (deriv fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n)) s /
      (s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ n)) ^ 3) (1 / 2) =
      (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) *
        ((-21 / 5 * (11 / 100 + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) *
            (1 / 2 : ℝ) ^ n) +
          15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * (n : ℝ) * (1 / 2 : ℝ) ^ n) *
          (1 + 15 * (1 / 2 : ℝ) ^ n) -
          45 * (n : ℝ) * (1 / 2 : ℝ) ^ n *
            (11 / 100 + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * (1 / 2 : ℝ) ^ n)) /
        (1 + 15 * (1 / 2 : ℝ) ^ n) ^ 4 := by
  let b : ℝ := 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10)
  have hev : (fun s : ℝ ↦ deriv (deriv fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n)) s /
      (s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ n)) ^ 3) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun s ↦ s ^ (-21 / 5 : ℝ) * (11 / 100 + b * s ^ n) / (1 + 15 * s ^ n) ^ 3 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    rw [(hasDerivAt_deriv_rpow_poly hn hs).deriv]
    have hp1 : (s ^ (11 / 10 : ℝ)) ^ 3 = s ^ (33 / 10 : ℝ) := by
      rw [← Real.rpow_mul_natCast hs.le]
      norm_num
    have hp2 : s ^ (-9 / 10 : ℝ) / s ^ (33 / 10 : ℝ) = s ^ (-21 / 5 : ℝ) := by
      rw [← Real.rpow_sub hs]
      norm_num
    rw [mul_pow, hp1, ← div_mul_div_comm, hp2]
    ring
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-21 / 5 : ℝ))
      ((-21 / 5 : ℝ) * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ)) (1 / 2) := by
    have h := Real.hasDerivAt_rpow_const (x := (1 / 2 : ℝ)) (p := (-21 / 5 : ℝ)) (Or.inl hs.ne')
    rwa [show (-21 / 5 : ℝ) - 1 = -26 / 5 by norm_num] at h
  have hB : HasDerivAt (fun x : ℝ ↦ (11 / 100 : ℝ) + b * x ^ n)
      (b * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1)) (1 / 2) := by
    have h := (hasDerivAt_const (1 / 2 : ℝ) (11 / 100 : ℝ)).fun_add
      ((hasDerivAt_pow n (1 / 2 : ℝ)).const_mul b)
    refine h.congr_deriv ?_
    ring
  have hD : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + 15 * x ^ n)
      (15 * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1)) (1 / 2) := by
    have h := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_pow n (1 / 2 : ℝ)).const_mul 15)
    refine h.congr_deriv ?_
    ring
  have hD3 : HasDerivAt (fun x : ℝ ↦ ((1 : ℝ) + 15 * x ^ n) ^ 3)
      (3 * ((1 : ℝ) + 15 * (1 / 2 : ℝ) ^ n) ^ 2 * (15 * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1))) (1 / 2) :=
    hD.fun_pow 3
  have hden : ((1 : ℝ) + 15 * (1 / 2 : ℝ) ^ n) ^ 3 ≠ 0 := by positivity
  have hd := (((hrpow.fun_mul hB).fun_div hD3 hden).congr_of_eventuallyEq hev).deriv
  rw [hd]
  have h12 : (1 / 2 : ℝ) ^ (-21 / 5 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) := by
    have h := rpow_add_one_sub (p := (-21 / 5 : ℝ)) hs
    rwa [show (-21 / 5 : ℝ) - 1 = -26 / 5 by norm_num] at h
  have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h12, div_eq_div_iff (by positivity) (by positivity)]
  calc
    ((-21 / 5 * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) * (11 / 100 + b * (1 / 2 : ℝ) ^ n) +
          1 / 2 * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) * (b * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1))) *
          (1 + 15 * (1 / 2 : ℝ) ^ n) ^ 3 -
        1 / 2 * (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) * (11 / 100 + b * (1 / 2 : ℝ) ^ n) *
          (3 * (1 + 15 * (1 / 2 : ℝ) ^ n) ^ 2 * (15 * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1)))) *
        (1 + 15 * (1 / 2 : ℝ) ^ n) ^ 4
        = (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) *
            ((-21 / 5 * (11 / 100 + b * (1 / 2 : ℝ) ^ n) +
                b * (n : ℝ) * (1 / 2 * (1 / 2 : ℝ) ^ (n - 1))) *
              (1 + 15 * (1 / 2 : ℝ) ^ n) -
              45 * (n : ℝ) * (1 / 2 * (1 / 2 : ℝ) ^ (n - 1)) * (11 / 100 + b * (1 / 2 : ℝ) ^ n)) *
            ((1 + 15 * (1 / 2 : ℝ) ^ n) ^ 3) ^ 2 := by ring
    _ = (1 / 2 : ℝ) ^ (-26 / 5 : ℝ) *
          ((-21 / 5 * (11 / 100 + b * (1 / 2 : ℝ) ^ n) + b * (n : ℝ) * (1 / 2 : ℝ) ^ n) *
            (1 + 15 * (1 / 2 : ℝ) ^ n) -
            45 * (n : ℝ) * (1 / 2 : ℝ) ^ n * (11 / 100 + b * (1 / 2 : ℝ) ^ n)) *
          ((1 + 15 * (1 / 2 : ℝ) ^ n) ^ 3) ^ 2 := by rw [hpow]

private lemma deriv_deriv_div_deriv_rpow_poly {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    deriv (deriv fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n)) s /
        deriv (fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ n)) s =
      (11 / 100 + 15 * ((n : ℝ) + 11 / 10) * ((n : ℝ) + 1 / 10) * s ^ n) /
        (s * (11 / 10 + 15 * ((n : ℝ) + 11 / 10) * s ^ n)) := by
  rw [(hasDerivAt_deriv_rpow_poly hn hs).deriv, (hasDerivAt_rpow_poly hn hs).deriv]
  have h1 : s ^ (1 / 10 : ℝ) = s * s ^ (-9 / 10 : ℝ) := by
    have h := rpow_add_one_sub (p := (1 / 10 : ℝ)) hs
    rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h
  have hsr : s ^ (-9 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hden : 11 / 10 + 15 * ((n : ℝ) + 11 / 10) * s ^ n ≠ 0 := by positivity
  rw [h1]
  field_simp

/-- Second counterexample mobility `cePolyMob s = s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 10)`. -/
def cePolyMob (s : ℝ) : ℝ :=
  s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 10)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».cePolyMob`. -/
theorem cePolyMob_def (s : ℝ) :
    cePolyMob s = s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 10) := by rfl

/-- `cePolyMob` is a convex mobility satisfying `(C1)`--`(C3)`. -/
theorem isConvexMobility_cePolyMob : IsConvexMobility cePolyMob := by
  have hce : cePolyMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 10) :=
    funext cePolyMob_def
  rw [hce]
  exact isConvexMobility_rpow_poly (n := 10) (by decide)

/-- `cePolyMob` fails condition `(C4)` and therefore does not belong to `IsMobilityClass`. -/
theorem not_isMobilityClass_cePolyMob : ¬ IsMobilityClass cePolyMob := by
  intro hm
  have hanti := hm.strictAntiOn_deriv_deriv_div_deriv
  have hs₁ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hs₂ : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt : deriv (deriv cePolyMob) (3 / 4) / deriv cePolyMob (3 / 4) <
      deriv (deriv cePolyMob) (1 / 2) / deriv cePolyMob (1 / 2) :=
    hanti hs₁ hs₂ (by norm_num)
  have hce : cePolyMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 10) :=
    funext cePolyMob_def
  rw [hce, deriv_deriv_div_deriv_rpow_poly (n := 10) (by decide) (s := 3 / 4) (by norm_num),
    deriv_deriv_div_deriv_rpow_poly (n := 10) (by decide) (s := 1 / 2) (by norm_num)] at hlt
  norm_num at hlt

/-- At `s = 1 / 2`, the derivative of `cePolyMob'' / cePolyMob ^ 3` is positive. -/
theorem deriv_deriv_div_cube_cePolyMob_half_pos :
    0 < deriv (fun s ↦ deriv (deriv cePolyMob) s / cePolyMob s ^ 3) (1 / 2) := by
  have hce : cePolyMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 10) :=
    funext cePolyMob_def
  rw [hce, deriv_deriv_div_cube_rpow_poly_half (n := 10) (by decide)]
  have hnum : 0 < (-21 / 5 *
        (11 / 100 + 15 * ((10 : ℝ) + 11 / 10) * ((10 : ℝ) + 1 / 10) * (1 / 2 : ℝ) ^ 10) +
        15 * ((10 : ℝ) + 11 / 10) * ((10 : ℝ) + 1 / 10) * (10 : ℝ) * (1 / 2 : ℝ) ^ 10) *
        (1 + 15 * (1 / 2 : ℝ) ^ 10) -
        45 * (10 : ℝ) * (1 / 2 : ℝ) ^ 10 *
          (11 / 100 + 15 * ((10 : ℝ) + 11 / 10) * ((10 : ℝ) + 1 / 10) *
            (1 / 2 : ℝ) ^ 10) := by norm_num
  positivity

/-- The fractional flow for `cePolyMob` has an inflection point at `1 / 2` with positive third
derivative and at least two further inflection points in `(0, 1 / 2)` and `(1 / 2, 1)`. -/
theorem exists_three_inflection_points_cePolyMob :
    deriv (deriv (fractionalFlow cePolyMob cePolyMob)) (1 / 2) = 0 ∧
      0 < deriv (deriv (deriv (fractionalFlow cePolyMob cePolyMob))) (1 / 2) ∧
      ∃ s₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ s₂ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        deriv (deriv (fractionalFlow cePolyMob cePolyMob)) s₁ = 0 ∧
        deriv (deriv (fractionalFlow cePolyMob cePolyMob)) s₂ = 0 :=
  exists_three_inflection_points_of_deriv_deriv_div_cube_pos isConvexMobility_cePolyMob
    deriv_deriv_div_cube_cePolyMob_half_pos

/-- The fractional flow for `cePolyMob` is not S-shaped on `(0, 1)`. -/
theorem not_isSShaped_cePolyMob : ¬ IsSShaped (fractionalFlow cePolyMob cePolyMob) :=
  not_isSShaped_of_deriv_deriv_div_cube_pos isConvexMobility_cePolyMob
    deriv_deriv_div_cube_cePolyMob_half_pos

/-- Third counterexample mobility `ceFiveMob s = s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 30)`. -/
def ceFiveMob (s : ℝ) : ℝ :=
  s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 30)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».ceFiveMob`. -/
theorem ceFiveMob_def (s : ℝ) :
    ceFiveMob s = s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 30) := by rfl

/-- `ceFiveMob` is a convex mobility satisfying `(C1)`--`(C3)`. -/
theorem isConvexMobility_ceFiveMob : IsConvexMobility ceFiveMob := by
  have hce : ceFiveMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 30) :=
    funext ceFiveMob_def
  rw [hce]
  exact isConvexMobility_rpow_poly (n := 30) (by decide)

/-- `ceFiveMob` fails condition `(C4)` and therefore does not belong to `IsMobilityClass`. -/
theorem not_isMobilityClass_ceFiveMob : ¬ IsMobilityClass ceFiveMob := by
  intro hm
  have hanti := hm.strictAntiOn_deriv_deriv_div_deriv
  have hs₁ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hs₂ : (9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt : deriv (deriv ceFiveMob) (9 / 10) / deriv ceFiveMob (9 / 10) <
      deriv (deriv ceFiveMob) (1 / 2) / deriv ceFiveMob (1 / 2) :=
    hanti hs₁ hs₂ (by norm_num)
  have hce : ceFiveMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 30) :=
    funext ceFiveMob_def
  rw [hce, deriv_deriv_div_deriv_rpow_poly (n := 30) (by decide) (s := 9 / 10) (by norm_num),
    deriv_deriv_div_deriv_rpow_poly (n := 30) (by decide) (s := 1 / 2) (by norm_num)] at hlt
  norm_num at hlt

/-- At `s = 1 / 2`, the third derivative of `fractionalFlow ceFiveMob ceFiveMob` is negative. -/
theorem deriv_deriv_deriv_fractionalFlow_ceFiveMob_half_neg :
    deriv (deriv (deriv (fractionalFlow ceFiveMob ceFiveMob))) (1 / 2) < 0 := by
  have hce : ceFiveMob = fun s : ℝ ↦ s ^ (11 / 10 : ℝ) * (1 + 15 * s ^ 30) :=
    funext ceFiveMob_def
  have hm'' : DifferentiableAt ℝ (deriv (deriv ceFiveMob)) (1 / 2) := by
    rw [hce]
    exact differentiableAt_deriv_deriv_rpow_poly_half (n := 30) (by decide)
  rw [deriv_deriv_deriv_fractionalFlow_half_self isConvexMobility_ceFiveMob hm'']
  have hneg : deriv (fun s ↦ deriv (deriv ceFiveMob) s / ceFiveMob s ^ 3) (1 / 2) < 0 := by
    rw [hce, deriv_deriv_div_cube_rpow_poly_half (n := 30) (by decide)]
    have hnum : (-21 / 5 *
          (11 / 100 + 15 * ((30 : ℝ) + 11 / 10) * ((30 : ℝ) + 1 / 10) * (1 / 2 : ℝ) ^ 30) +
          15 * ((30 : ℝ) + 11 / 10) * ((30 : ℝ) + 1 / 10) * (30 : ℝ) * (1 / 2 : ℝ) ^ 30) *
          (1 + 15 * (1 / 2 : ℝ) ^ 30) -
          45 * (30 : ℝ) * (1 / 2 : ℝ) ^ 30 *
            (11 / 100 + 15 * ((30 : ℝ) + 11 / 10) * ((30 : ℝ) + 1 / 10) *
              (1 / 2 : ℝ) ^ 30) < 0 := by norm_num
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hnum) (by positivity)
  have hm_pos : 0 < ceFiveMob (1 / 2) ^ 2 / 2 := by
    have h := isConvexMobility_ceFiveMob.pos_of_mem_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    positivity
  exact mul_neg_of_pos_of_neg hm_pos hneg

private def ceFiveM (s : ℝ) : ℝ := s * (1 + 15 * s ^ 30)
private def ceFiveD (s : ℝ) : ℝ := 11 / 10 + 933 / 2 * s ^ 30
private def ceFiveS (s : ℝ) : ℝ := (11 / 100 + 280833 / 20 * s ^ 30) / s

private def ceFiveC1 (s : ℝ) : ℝ :=
  (ceFiveS s * ceFiveM (1 - s) - ceFiveM s * ceFiveS (1 - s)) * ceFiveM s -
    2 * ceFiveD s * (ceFiveD s * ceFiveM (1 - s) + ceFiveM s * ceFiveD (1 - s))

private def ceFiveC2 (s : ℝ) : ℝ :=
  (ceFiveS s * ceFiveM (1 - s) - ceFiveM s * ceFiveS (1 - s)) * ceFiveM (1 - s) +
    2 * ceFiveD (1 - s) * (ceFiveD s * ceFiveM (1 - s) + ceFiveM s * ceFiveD (1 - s))

private lemma ceFiveMob_factor {s : ℝ} (hs : 0 < s) :
    ceFiveMob s = s ^ (1 / 10 : ℝ) * ceFiveM s ∧
      deriv ceFiveMob s = s ^ (1 / 10 : ℝ) * ceFiveD s ∧
      deriv (deriv ceFiveMob) s = s ^ (1 / 10 : ℝ) * ceFiveS s := by
  have hce : ceFiveMob = fun x : ℝ ↦ x ^ (11 / 10 : ℝ) * (1 + 15 * x ^ 30) :=
    funext ceFiveMob_def
  have hm_eq : ceFiveMob s = s ^ (1 / 10 : ℝ) * ceFiveM s := by
    rw [ceFiveMob_def, ceFiveM]
    have h11 : s ^ (11 / 10 : ℝ) = s * s ^ (1 / 10 : ℝ) := by
      simpa [show (11 / 10 : ℝ) - 1 = 1 / 10 by norm_num] using
        rpow_add_one_sub (p := 11 / 10) hs
    rw [h11]
    ring
  have hd_eq : deriv ceFiveMob s = s ^ (1 / 10 : ℝ) * ceFiveD s := by
    have h := (hasDerivAt_rpow_poly (n := 30) (by decide) hs).deriv
    rw [← hce] at h
    rw [h, ceFiveD]
    norm_num
  have hdd_eq : deriv (deriv ceFiveMob) s = s ^ (1 / 10 : ℝ) * ceFiveS s := by
    have h := (hasDerivAt_deriv_rpow_poly (n := 30) (by decide) hs).deriv
    rw [← hce] at h
    rw [h, ceFiveS]
    have h9 : s ^ (-9 / 10 : ℝ) = s⁻¹ * s ^ (1 / 10 : ℝ) := by
      have h' := rpow_inv_mul_rpow (p := (1 / 10 : ℝ)) hs
      rwa [show (1 / 10 : ℝ) - 1 = -9 / 10 by norm_num] at h'
    rw [h9]
    norm_num
    ring
  exact ⟨hm_eq, hd_eq, hdd_eq⟩

private lemma deriv_deriv_fractionalFlow_ceFiveMob_factor {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s =
      (s ^ (1 / 10 : ℝ) * (1 - s) ^ (1 / 10 : ℝ) *
        (s ^ (1 / 10 : ℝ) * ceFiveC1 s + (1 - s) ^ (1 / 10 : ℝ) * ceFiveC2 s)) /
        sumMob ceFiveMob ceFiveMob s ^ 3 := by
  have hs' : 0 < 1 - s := sub_pos.mpr hs.2
  obtain ⟨hm1, hd1, hdd1⟩ := ceFiveMob_factor hs.1
  obtain ⟨hm2, hd2, hdd2⟩ := ceFiveMob_factor hs'
  rw [deriv_deriv_fractionalFlow isConvexMobility_ceFiveMob isConvexMobility_ceFiveMob hs,
    deriv_fluxNumer isConvexMobility_ceFiveMob isConvexMobility_ceFiveMob hs,
    deriv_sumMob isConvexMobility_ceFiveMob isConvexMobility_ceFiveMob hs,
    fluxNumer_def, sumMob_def, hm1, hd1, hdd1, hm2, hd2, hdd2, ceFiveC1, ceFiveC2]
  congr 1
  ring

private lemma deriv_deriv_ceFiveMob_pos_of_comb {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hcomb : 0 < s ^ (1 / 10 : ℝ) * ceFiveC1 s + (1 - s) ^ (1 / 10 : ℝ) * ceFiveC2 s) :
    0 < deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s := by
  rw [deriv_deriv_fractionalFlow_ceFiveMob_factor hs]
  have hu : 0 < s ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hs.1 _
  have hv : 0 < (1 - s) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
  have hden : 0 < sumMob ceFiveMob ceFiveMob s ^ 3 :=
    pow_pos (sumMob_pos_of_mem_Icc isConvexMobility_ceFiveMob isConvexMobility_ceFiveMob
      (Ioo_subset_Icc_self hs)) 3
  positivity

private lemma deriv_deriv_ceFiveMob_neg_of_comb {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hcomb : s ^ (1 / 10 : ℝ) * ceFiveC1 s + (1 - s) ^ (1 / 10 : ℝ) * ceFiveC2 s < 0) :
    deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s < 0 := by
  rw [deriv_deriv_fractionalFlow_ceFiveMob_factor hs]
  have hu : 0 < s ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hs.1 _
  have hv : 0 < (1 - s) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
  have hden : 0 < sumMob ceFiveMob ceFiveMob s ^ 3 :=
    pow_pos (sumMob_pos_of_mem_Icc isConvexMobility_ceFiveMob isConvexMobility_ceFiveMob
      (Ioo_subset_Icc_self hs)) 3
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hu hv) hcomb) hden

private lemma one_half_lt_rpow_one_tenth {x : ℝ} (hx : (1 / 2 : ℝ) ^ 10 < x) :
    1 / 2 < x ^ (1 / 10 : ℝ) := by
  have hhalf : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ 10) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hhalf]
  exact Real.rpow_lt_rpow (by positivity) hx (by norm_num)

/-- The fractional flow for `ceFiveMob` vanishes in its second derivative at `1 / 2` and at
least four more points in `(0, 1 / 5)`, `(1 / 5, 1 / 2)`, `(1 / 2, 4 / 5)`, and `(4 / 5, 1)`,
so it has at least five inflection points in `(0, 1)`. -/
theorem exists_five_inflection_points_ceFiveMob :
    deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (1 / 2) = 0 ∧
      ∃ s₁ ∈ Set.Ioo (0 : ℝ) (1 / 5), ∃ s₂ ∈ Set.Ioo (1 / 5 : ℝ) (1 / 2),
      ∃ s₄ ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5), ∃ s₅ ∈ Set.Ioo (4 / 5 : ℝ) 1,
        deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s₁ = 0 ∧
        deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s₂ = 0 ∧
        deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s₄ = 0 ∧
        deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) s₅ = 0 := by
  have hf''_half : deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (1 / 2) = 0 :=
    deriv_deriv_fractionalFlow_half_self isConvexMobility_ceFiveMob
  have hf''_1_16 : 0 < deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (1 / 16) := by
    refine deriv_deriv_ceFiveMob_pos_of_comb (by norm_num) ?_
    have hu : (1 / 16 : ℝ) ^ (1 / 10 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hv : 1 / 2 < (1 - (1 / 16 : ℝ)) ^ (1 / 10 : ℝ) :=
      one_half_lt_rpow_one_tenth (by norm_num)
    have hc1 : ceFiveC1 (1 / 16) < 0 := by
      dsimp only [ceFiveC1, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    have hc2 : 0 < ceFiveC2 (1 / 16) := by
      dsimp only [ceFiveC2, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    have hcomb : 0 < ceFiveC1 (1 / 16) + 1 / 2 * ceFiveC2 (1 / 16) := by
      dsimp only [ceFiveC1, ceFiveC2, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    nlinarith
  have hf''_1_5 : deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (1 / 5) < 0 := by
    refine deriv_deriv_ceFiveMob_neg_of_comb (by norm_num) ?_
    have hu : 1 / 2 < (1 / 5 : ℝ) ^ (1 / 10 : ℝ) := one_half_lt_rpow_one_tenth (by norm_num)
    have hv : (1 - (1 / 5 : ℝ)) ^ (1 / 10 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hc1 : ceFiveC1 (1 / 5) < 0 := by
      dsimp only [ceFiveC1, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    have hc2 : 0 < ceFiveC2 (1 / 5) := by
      dsimp only [ceFiveC2, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    have hcomb : 1 / 2 * ceFiveC1 (1 / 5) + ceFiveC2 (1 / 5) < 0 := by
      dsimp only [ceFiveC1, ceFiveC2, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    nlinarith
  have hf''_2_5 : 0 < deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (2 / 5) := by
    refine deriv_deriv_ceFiveMob_pos_of_comb (by norm_num) ?_
    have hu_pos : 0 < (2 / 5 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have huv : (2 / 5 : ℝ) ^ (1 / 10 : ℝ) < (1 - (2 / 5 : ℝ)) ^ (1 / 10 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hc2 : 0 < ceFiveC2 (2 / 5) := by
      dsimp only [ceFiveC2, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    have hcomb : 0 < ceFiveC1 (2 / 5) + ceFiveC2 (2 / 5) := by
      dsimp only [ceFiveC1, ceFiveC2, ceFiveM, ceFiveD, ceFiveS]
      norm_num
    nlinarith
  have hcont := continuousOn_deriv_deriv_fractionalFlow_Ioo
    isConvexMobility_ceFiveMob isConvexMobility_ceFiveMob
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 16 : ℝ) ≤ 1 / 5)
    (hcont.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨hf''_1_5.le, hf''_1_16.le⟩
  have hs₁_ne1 : s₁ ≠ 1 / 16 := by
    rintro rfl
    linarith
  have hs₁_ne2 : s₁ ≠ 1 / 5 := by
    rintro rfl
    linarith
  have hs₁_Ioo : s₁ ∈ Set.Ioo (0 : ℝ) (1 / 5) :=
    ⟨by linarith [lt_of_le_of_ne hs₁_mem.1 hs₁_ne1.symm],
      lt_of_le_of_ne hs₁_mem.2 hs₁_ne2⟩
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5)
    (hcont.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨hf''_1_5.le, hf''_2_5.le⟩
  have hs₂_ne1 : s₂ ≠ 1 / 5 := by
    rintro rfl
    linarith
  have hs₂_ne2 : s₂ ≠ 2 / 5 := by
    rintro rfl
    linarith
  have hs₂_Ioo : s₂ ∈ Set.Ioo (1 / 5 : ℝ) (1 / 2) :=
    ⟨lt_of_le_of_ne hs₂_mem.1 hs₂_ne1.symm,
      by linarith [lt_of_le_of_ne hs₂_mem.2 hs₂_ne2]⟩
  have hs₄_Ioo : 1 - s₂ ∈ Set.Ioo (1 / 2 : ℝ) (4 / 5) :=
    ⟨by linarith [hs₂_Ioo.2], by linarith [hs₂_Ioo.1]⟩
  have hs₅_Ioo : 1 - s₁ ∈ Set.Ioo (4 / 5 : ℝ) 1 :=
    ⟨by linarith [hs₁_Ioo.2], by linarith [hs₁_Ioo.1]⟩
  have hs₄_eq : deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (1 - s₂) = 0 := by
    rw [deriv_deriv_fractionalFlow_one_sub_self isConvexMobility_ceFiveMob
      ⟨by linarith [hs₂_Ioo.1], by linarith [hs₂_Ioo.2]⟩, hs₂_eq, neg_zero]
  have hs₅_eq : deriv (deriv (fractionalFlow ceFiveMob ceFiveMob)) (1 - s₁) = 0 := by
    rw [deriv_deriv_fractionalFlow_one_sub_self isConvexMobility_ceFiveMob
      ⟨hs₁_Ioo.1, by linarith [hs₁_Ioo.2]⟩, hs₁_eq, neg_zero]
  exact ⟨hf''_half, s₁, hs₁_Ioo, s₂, hs₂_Ioo, 1 - s₂, hs₄_Ioo, 1 - s₁, hs₅_Ioo,
    hs₁_eq, hs₂_eq, hs₄_eq, hs₅_eq⟩

/-- The fractional flow for `ceFiveMob` is not S-shaped on `(0, 1)`. -/
theorem not_isSShaped_ceFiveMob : ¬ IsSShaped (fractionalFlow ceFiveMob ceFiveMob) := by
  intro hS
  rw [isSShaped_iff] at hS
  obtain ⟨hf''_half, s₁, hs₁_Ioo, _, _, _, _, _, _, hs₁_eq, _, _, _⟩ :=
    exists_five_inflection_points_ceFiveMob
  have hs₁_01 : s₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁_Ioo.1, lt_trans hs₁_Ioo.2 (by norm_num)⟩
  have hhalf_01 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have heq : s₁ = 1 / 2 := hS.unique ⟨hs₁_01, hs₁_eq⟩ ⟨hhalf_01, hf''_half⟩
  linarith [hs₁_Ioo.2]

end PolyCounterexamples

end

end Papers.arxiv_2303_16803

end
