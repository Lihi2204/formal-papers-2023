module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_05589.DelayOperators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Directional Orbital Variations, the Elsgolts Equation, and Local Extremal Equations

Directional variation of first-order delay functionals `∫ t in a..b, L(t, t⁻, u, u⁻, u̇, u̇⁻) dt`
along planar point vector fields `X = ξ(t, u) ∂_t + η(t, u) ∂_u`, Lagrange-Green integration by
parts, the one-dimensional fundamental lemma of the calculus of variations, the local extremal
equation, vertical (Elsgolts) and horizontal specializations, and the disproof and repair of the
printed horizontal variational operator
in `arXiv:2302.05589v1` under standard Lean axioms.

## Main declarations

- **Directional orbital variation and integration by parts**: `orbitalVarIntegrand`,
  `deriv_eta_sub_xi_eq_prolong1`, `orbitalVarIntegrand_eq_prolong1`, `perturbedOrbitalAction`,
  `hasDerivAt_perturbedOrbitalAction`, `deriv_perturbedOrbitalAction_zero`,
  `orbitalVarIntegrand_eq_localExtremalCurve_add_deriv`,
  `orbitalVarIntegrand_profile_eq_localExtremalCurve_add_deriv`,
  `continuous_localExtremalCurve`, `integral_orbitalVarIntegrand_profile_eq`.
- **Fundamental lemma and local extremal equation**: `fundamental_lemma_calculus_of_variations`,
  `orbitalVarIntegrand_integral_eq_zero_iff_localExtremalCurve`,
  `firstVariation_eq_zero_iff_localExtremalCurve`,
  `localExtremalCurve_integral_subinterval_eq_zero_iff`.
- **Vertical and horizontal variational equations**: `localExtremalCurve_vertical`,
  `localExtremalCurve_stateTrans`, `elsgoltsCurve_eq_shiftPlus`,
  `localExtremalCurve_temporal`, `localExtremalCurve_paramTrans`.
- **Horizontal operator disproof and repair**: `horizOperatorPrinted`,
  `exists_horizOperatorPrinted_ne_horizCurve`, `horizOperatorRepaired`,
  `horizOperatorRepaired_eq_horizCurve`, `horizOperatorPrinted_sub_horizCurve`,
  `coupledVelocityLag_extremal_and_nonextremal`.

## Source correspondence

All results are proved under standard Lean axioms. Read against
`main.tex` (`arXiv:2302.05589v1`, Section 4):

- `\label{eq:feb09.2}`: `orbitalVarIntegrand`, `perturbedOrbitalAction`,
  `hasDerivAt_perturbedOrbitalAction`, `orbitalVarIntegrand_eq_localExtremalCurve_add_deriv`,
  `orbitalVarIntegrand_profile_eq_localExtremalCurve_add_deriv`,
  `integral_orbitalVarIntegrand_profile_eq`.
- `\label{localextremal}`: `fundamental_lemma_calculus_of_variations`,
  `orbitalVarIntegrand_integral_eq_zero_iff_localExtremalCurve`,
  `firstVariation_eq_zero_iff_localExtremalCurve`,
  `localExtremalCurve_integral_subinterval_eq_zero_iff`.
- `\label{Euler}`: `localExtremalCurve_vertical`, `localExtremalCurve_stateTrans`.
- `\label{Elsgolts}`: `elsgoltsCurve_eq_shiftPlus`.
- `\label{Horizont}`: `localExtremalCurve_temporal`, `localExtremalCurve_paramTrans`.
- `\label{operator_variational_t}`: `horizOperatorPrinted`,
  `exists_horizOperatorPrinted_ne_horizCurve`, `horizOperatorRepaired`,
  `horizOperatorRepaired_eq_horizCurve`, `horizOperatorPrinted_sub_horizCurve`.
- `\label{quasi}`: `firstVariation_eq_zero_iff_localExtremalCurve`.

## Formalization notes

- **Note 1 (`\label{operator_variational_t}`, line 738)**: The paper writes the horizontal
  variational operator as
  `δ/δt = ∂/∂t + D(u̇ ∂/∂u̇) + S₊(∂/∂t⁻ + D(u̇ ∂/∂u̇⁻)) - D`, where `S₊` shifts all arguments
  (line 708). Shifting `u̇` inside `S₊` produces `D(u̇⁺ (∂L/∂u̇⁻)⁺)` instead of the term
  `D(u̇ (∂L/∂u̇⁻)⁺) = D(u̇ ∂L⁺/∂u̇)` required by `\label{Horizont}`. We formalize the printed
  operator as `horizOperatorPrinted`, refute equality with `horizCurve` on the smooth coupled
  Lagrangian `L = u̇ u̇⁻` and `u(t) = t²` at `τ = 1, t = 0` (`8 ≠ 4`) in
  `exists_horizOperatorPrinted_ne_horizCurve`, and prove that replacing `u̇` by `u̇⁻` inside `S₊`
  (`horizOperatorRepaired`) matches `horizCurve` identically for all `C²` data in
  `horizOperatorRepaired_eq_horizCurve`.
-/

@[expose] public section

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2302_05589

/-! ### Private calculus, bump-function, and parametric-integral helpers -/
section PrivateHelpers

private theorem contDiff_one_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hu
  exact (contDiff_succ_iff_deriv.mp hu).2.2

private theorem continuous_delayJet1_of_one {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ : ℝ) :
    Continuous (delayJet1 u τ) := by
  rw [funext (delayJet1_def u τ)]
  have htm : Continuous (fun t : ℝ ↦ t - τ) := continuous_id.sub continuous_const
  exact continuous_id.prodMk (htm.prodMk (hu.continuous.prodMk
    ((hu.continuous.comp htm).prodMk
      (hu.continuous_deriv_one.prodMk (hu.continuous_deriv_one.comp htm)))))

private theorem contDiff_delayJet1_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    ContDiff ℝ 1 (delayJet1 u τ) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu : ContDiff ℝ 1 (deriv u) := contDiff_one_deriv_of_two hu
  rw [funext (delayJet1_def u τ)]
  have htm : ContDiff ℝ 1 (fun t : ℝ ↦ t - τ) := contDiff_id.sub contDiff_const
  exact contDiff_id.prodMk (htm.prodMk (hu1.prodMk
    ((hu1.comp htm).prodMk (hdu.prodMk (hdu.comp htm)))))

private theorem contDiff_lagPartialV_of_two {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) : ContDiff ℝ 1 (lagPartialV L) := by
  have hL11 : ContDiff ℝ (1 + 1 : ℕ) L := by exact_mod_cast hL
  simpa using contDiff_lagPartialV hL11

private theorem contDiff_lagPartialVm_of_two {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) : ContDiff ℝ 1 (lagPartialVm L) := by
  have hL11 : ContDiff ℝ (1 + 1 : ℕ) L := by exact_mod_cast hL
  simpa using contDiff_lagPartialVm hL11

private theorem contDiff_planarCurve_comp {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun s ↦ F s (u s)) :=
  hF.comp (contDiff_id.prodMk hu)

private theorem hasDerivAt_intervalIntegral_of_continuous {F F' : ℝ → ℝ → ℝ}
    (hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2))
    (h_diff : ∀ ε t : ℝ, HasDerivAt (fun r ↦ F r t) (F' ε t) ε) (a b ε₀ : ℝ) :
    HasDerivAt (fun ε ↦ ∫ t in a..b, F ε t) (∫ t in a..b, F' ε₀ t) ε₀ := by
  let s : Set ℝ := Icc (ε₀ - 1) (ε₀ + 1)
  have hs : s ∈ 𝓝 ε₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (s ×ˢ uIcc a b) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C) hs
    (Eventually.of_forall fun ε ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t ht ε hε ↦ hC (ε, t) ⟨hε, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ ε _ ↦ h_diff ε t)).2

private lemma deriv_eq_zero_of_outside_Ioo {a c : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : ∀ t ∉ Ioo a c, g t = 0) {s : ℝ} (hs : s ∉ Ioo a c) :
    deriv g s = 0 := by
  have hclosed : IsClosed {t : ℝ | deriv g t = 0} :=
    isClosed_eq hg.continuous_deriv_one continuous_const
  have hleft : Iio a ⊆ {t : ℝ | deriv g t = 0} := fun t ht ↦ by
    have heq : g =ᶠ[𝓝 t] 0 := eventually_of_mem (isOpen_Iio.mem_nhds ht) fun r hr ↦
      hsupp r fun hrm ↦ (lt_irrefl r (hr.trans hrm.1)).elim
    simpa using heq.deriv_eq
  have hright : Ioi c ⊆ {t : ℝ | deriv g t = 0} := fun t ht ↦ by
    have heq : g =ᶠ[𝓝 t] 0 := eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun r hr ↦
      hsupp r fun hrm ↦ (lt_irrefl r (hrm.2.trans hr)).elim
    simpa using heq.deriv_eq
  rcases le_or_gt s a with hsa | has
  · exact closure_minimal hleft hclosed (by rw [closure_Iio]; exact hsa)
  · have hcs : c ≤ s := le_of_not_gt fun hsc ↦ hs ⟨has, hsc⟩
    exact closure_minimal hright hclosed (by rw [closure_Ioi]; exact hcs)

private def quarticBump (t₀ δ t : ℝ) : ℝ := (max 0 (δ ^ 2 - (t - t₀) ^ 2)) ^ 2

private lemma quarticBump_pos_of_mem_Ioo {t₀ δ t : ℝ} (ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)) :
    0 < quarticBump t₀ δ t := by
  have hpos : 0 < δ ^ 2 - (t - t₀) ^ 2 := by nlinarith [ht.1, ht.2]
  rw [quarticBump, max_eq_right hpos.le]
  positivity

private lemma quarticBump_eq_zero_of_not_mem_Ioo {t₀ δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∉ Ioo (t₀ - δ) (t₀ + δ)) : quarticBump t₀ δ t = 0 := by
  have hsub : δ ^ 2 ≤ (t - t₀) ^ 2 := by
    rcases le_or_gt t (t₀ - δ) with h1 | h1
    · nlinarith
    · have h2 : t₀ + δ ≤ t := le_of_not_gt fun h2 ↦ ht ⟨h1, h2⟩
      nlinarith
  simp [quarticBump, max_eq_left (by linarith : δ ^ 2 - (t - t₀) ^ 2 ≤ 0)]

private lemma hasDerivAt_quarticBump (t₀ δ t : ℝ) :
    HasDerivAt (quarticBump t₀ δ) (-4 * (t - t₀) * max 0 (δ ^ 2 - (t - t₀) ^ 2)) t := by
  let p : ℝ → ℝ := fun s ↦ δ ^ 2 - (s - t₀) ^ 2
  have hp_cont : Continuous p := continuous_const.sub ((continuous_id.sub continuous_const).pow 2)
  have hp_deriv : HasDerivAt p (-2 * (t - t₀)) t := by
    refine ((((hasDerivAt_id t).sub_const t₀).pow 2).const_sub (δ ^ 2)).congr_deriv ?_
    simp only [id_eq]; ring
  have hp2_deriv : HasDerivAt (fun s ↦ (p s) ^ 2) (-4 * (t - t₀) * p t) t :=
    (hp_deriv.pow 2).congr_deriv (by ring)
  rcases lt_trichotomy (p t) 0 with hlt | heq | hgt
  · have hev : quarticBump t₀ δ =ᶠ[𝓝 t] 0 :=
      eventually_of_mem ((isOpen_lt hp_cont continuous_const).mem_nhds hlt) fun s hs ↦ by
        change (max 0 (p s)) ^ 2 = 0
        rw [max_eq_left (le_of_lt hs), zero_pow (by norm_num)]
    rw [show max 0 (δ ^ 2 - (t - t₀) ^ 2) = max 0 (p t) from rfl, max_eq_left (le_of_lt hlt),
      mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show max 0 (δ ^ 2 - (t - t₀) ^ 2) = max 0 (p t) from rfl, heq, max_self, mul_zero]
    have hp2_zero : HasDerivAt (fun s ↦ (p s) ^ 2) 0 t := by simpa [heq] using hp2_deriv
    have hbt : quarticBump t₀ δ t = 0 := by change (max 0 (p t)) ^ 2 = 0; simp [heq]
    have hpt : (p t) ^ 2 = 0 := by simp [heq]
    rw [hasDerivAt_iff_tendsto] at hp2_zero ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp2_zero
      (fun _ ↦ by positivity) fun s ↦
        mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
    simp only [hbt, hpt, sub_zero, smul_zero]
    rw [quarticBump, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    change (max 0 (p s)) ^ 2 ≤ (p s) ^ 2
    rcases le_total 0 (p s) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow (by norm_num)]; exact sq_nonneg _
  · have hev : quarticBump t₀ δ =ᶠ[𝓝 t] fun s ↦ (p s) ^ 2 :=
      eventually_of_mem ((isOpen_lt continuous_const hp_cont).mem_nhds hgt) fun s hs ↦ by
        change (max 0 (p s)) ^ 2 = (p s) ^ 2; rw [max_eq_right (le_of_lt hs)]
    rw [show max 0 (δ ^ 2 - (t - t₀) ^ 2) = max 0 (p t) from rfl, max_eq_right (le_of_lt hgt)]
    exact hp2_deriv.congr_of_eventuallyEq hev

private lemma contDiff_quarticBump (t₀ δ : ℝ) : ContDiff ℝ 1 (quarticBump t₀ δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_quarticBump t₀ δ t).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_quarticBump t₀ δ t).deriv]
  exact (continuous_const.mul (continuous_id.sub continuous_const)).mul
    (continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))

private lemma exists_radius_pos_on_Ioo {a c : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a c) (hgt₀ : 0 < g t₀) :
    ∃ r > 0, a ≤ t₀ - r ∧ t₀ + r ≤ c ∧ ∀ t ∈ Ioo (t₀ - r) (t₀ + r), 0 < g t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.inter (isOpen_lt continuous_const hg)) t₀ ⟨ht₀, hgt₀⟩
  let r := min (δ / 2) (min (t₀ - a) (c - t₀) / 2)
  have hr : 0 < r := by
    have h1 : 0 < t₀ - a := sub_pos.mpr ht₀.1
    have h2 : 0 < c - t₀ := sub_pos.mpr ht₀.2
    positivity
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1 : r ≤ (t₀ - a) / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hr2 : r ≤ (c - t₀) / 2 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  refine ⟨r, hr, by linarith [ht₀.1], by linarith [ht₀.2], fun t ht ↦ (hball ?_).2⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma exists_bump_integral_pos {a b τ : ℝ} (hτ : 0 < τ)
    {g : ℝ → ℝ} (hg : Continuous g) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a (b - τ)) (hgt₀ : 0 < g t₀) :
    ∃ α : ℝ → ℝ, ContDiff ℝ 1 α ∧ (∀ t ∉ Ioo a (b - τ), α t = 0) ∧
      0 < ∫ t in a..b, α t * g t := by
  obtain ⟨δ, hδ, ha_le, hb_le, hpos_on⟩ := exists_radius_pos_on_Ioo hg ht₀ hgt₀
  let α := quarticBump t₀ δ
  have hα_cd : ContDiff ℝ 1 α := contDiff_quarticBump t₀ δ
  refine ⟨α, hα_cd, fun t ht ↦ quarticBump_eq_zero_of_not_mem_Ioo hδ
    fun hm ↦ ht ⟨ha_le.trans_lt hm.1, hm.2.trans_le hb_le⟩, ?_⟩
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t ↦ α t * g t) volume x y :=
    fun x y ↦ (hα_cd.continuous.mul hg).intervalIntegrable x y
  have hz1 : ∫ t in a..(t₀ - δ), α t * g t = 0 := by
    have heq : EqOn (fun t ↦ α t * g t) (fun _ ↦ 0) (uIcc a (t₀ - δ)) := by
      rw [uIcc_of_le ha_le]
      exact fun t ht ↦ by
        simp [α, quarticBump_eq_zero_of_not_mem_Ioo hδ fun hm ↦ not_lt_of_ge ht.2 hm.1]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hz2 : ∫ t in (t₀ + δ)..b, α t * g t = 0 := by
    have heq : EqOn (fun t ↦ α t * g t) (fun _ ↦ 0) (uIcc (t₀ + δ) b) := by
      rw [uIcc_of_le (by linarith)]
      exact fun t ht ↦ by
        simp [α, quarticBump_eq_zero_of_not_mem_Ioo hδ fun hm ↦ not_lt_of_ge ht.1 hm.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (t₀ - δ)) (hint (t₀ - δ) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (t₀ - δ) (t₀ + δ)) (hint (t₀ + δ) b),
    hz1, hz2, zero_add, add_zero]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hint (t₀ - δ) (t₀ + δ))
    (fun t ht ↦ mul_pos (quarticBump_pos_of_mem_Ioo ht) (hpos_on t ht)) (by linarith)

private lemma integral_subinterval_eq_zero_iff_of_continuous {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, f t = 0) ↔
      (∀ t ∈ Icc a b, f t = 0) := by
  refine ⟨fun hint ↦ ?_, fun hzero t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_⟩
  · have hpos_false : ∀ g : ℝ → ℝ, Continuous g →
        (∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, g t = 0) →
        ∀ t₀ ∈ Ioo a b, ¬ 0 < g t₀ := fun g hg hgint t₀ ht₀ hgt₀ ↦ by
      obtain ⟨r, hr, hle1, hle2, hpos_on⟩ := exists_radius_pos_on_Ioo hg ht₀ hgt₀
      exact (intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
        hpos_on (by linarith)).ne' (hgint (t₀ - r) (t₀ + r) hle1 (by linarith) hle2)
    have hIoo : Ioo a b ⊆ {t : ℝ | f t = 0} := fun t ht ↦ by
      rcases lt_trichotomy (f t) 0 with hlt | heq | hgt
      · exfalso
        refine hpos_false (fun s ↦ -f s) hf.neg (fun t₁ t₂ h1 h12 h2 ↦ ?_) t ht (neg_pos.mpr hlt)
        rw [intervalIntegral.integral_neg, hint t₁ t₂ h1 h12 h2, neg_zero]
      · exact heq
      · exact (hpos_false f hf hint t ht hgt).elim
    rw [(closure_Ioo hab.ne).symm]
    exact closure_minimal hIoo (isClosed_eq hf continuous_const)
  · have heq : EqOn f (fun _ ↦ 0) (uIcc t₁ t₂) := by
      rw [uIcc_of_le ht₁₂]; exact fun t ht ↦ hzero t ⟨ht₁.trans ht.1, ht.2.trans ht₂⟩
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

end PrivateHelpers

/-! ### 1. Directional Orbital Variation and Integration by Parts -/

/-- Unintegrated directional orbital variation integrand along a planar point vector field `X`
evaluated on a curve `u : ℝ → ℝ` at `t`. -/
noncomputable def orbitalVarIntegrand (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  X.xi t (u t) * (lagPartialT L (delayJet1 u τ t) + lagPartialTm L (delayJet1 u τ (t + τ))) +
    X.eta t (u t) * (lagPartialU L (delayJet1 u τ t) + lagPartialUm L (delayJet1 u τ (t + τ))) +
    (deriv (fun s ↦ X.eta s (u s)) t - deriv u t * deriv (fun s ↦ X.xi s (u s)) t) *
      delayMomentumSum L τ u t +
    L (delayJet1 u τ t) * deriv (fun s ↦ X.xi s (u s)) t

lemma orbitalVarIntegrand_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    orbitalVarIntegrand X L τ u t =
      X.xi t (u t) * (lagPartialT L (delayJet1 u τ t) + lagPartialTm L (delayJet1 u τ (t + τ))) +
        X.eta t (u t) * (lagPartialU L (delayJet1 u τ t) + lagPartialUm L (delayJet1 u τ (t + τ))) +
        (deriv (fun s ↦ X.eta s (u s)) t - deriv u t * deriv (fun s ↦ X.xi s (u s)) t) *
          delayMomentumSum L τ u t +
        L (delayJet1 u τ t) * deriv (fun s ↦ X.xi s (u s)) t := rfl

@[simp] lemma orbitalVarIntegrand_zero_left (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : orbitalVarIntegrand 0 L τ u t = 0 := by
  simp [orbitalVarIntegrand_def]

@[simp] lemma orbitalVarIntegrand_zero_lag (X : PlanarVectorField) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    orbitalVarIntegrand X 0 τ u t = 0 := by simp [orbitalVarIntegrand_def, delayMomentumSum_def]

/-- Along a differentiable curve `u` and differentiable generator components `X.xi`, `X.eta`,
the curve-level velocity variation `d/dt (η(t, u(t))) - u̇(t) d/dt (ξ(t, u(t)))` agrees with the
first prolongation `X.prolong1 t (u t) (deriv u t)`. -/
theorem deriv_eta_sub_xi_eq_prolong1 {X : PlanarVectorField} {u : ℝ → ℝ} {t : ℝ}
    (hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) (t, u t))
    (heta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) (t, u t))
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ X.eta s (u s)) t - deriv u t * deriv (fun s ↦ X.xi s (u s)) t =
      X.prolong1 t (u t) (deriv u t) := by
  rw [(hasDerivAt_comp_planarCurve heta hu).deriv, (hasDerivAt_comp_planarCurve hxi hu).deriv,
    PlanarVectorField.prolong1_def]

/-- Prolongation form of `orbitalVarIntegrand` when `X.xi`, `X.eta`, and `u` are differentiable
at `t`. -/
theorem orbitalVarIntegrand_eq_prolong1 {X : PlanarVectorField}
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) {u : ℝ → ℝ} {t : ℝ}
    (hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) (t, u t))
    (heta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) (t, u t))
    (hu : DifferentiableAt ℝ u t) :
    orbitalVarIntegrand X L τ u t =
      X.xi t (u t) * (lagPartialT L (delayJet1 u τ t) + lagPartialTm L (delayJet1 u τ (t + τ))) +
        X.eta t (u t) * (lagPartialU L (delayJet1 u τ t) + lagPartialUm L (delayJet1 u τ (t + τ))) +
        X.prolong1 t (u t) (deriv u t) * delayMomentumSum L τ u t +
        L (delayJet1 u τ t) * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t (u t) (deriv u t) := by
  rw [orbitalVarIntegrand_def, deriv_eta_sub_xi_eq_prolong1 hxi heta hu,
    (hasDerivAt_comp_planarCurve hxi hu).deriv]

/-- One-parameter orbital perturbation of the delay action functional on `[a, b]` along `X`
weighted by a profile `α : ℝ → ℝ`. -/
noncomputable def perturbedOrbitalAction (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u α : ℝ → ℝ) (a b ε : ℝ) : ℝ :=
  ∫ t in a..b,
    L (t + ε * α t * X.xi t (u t), (t - τ) + ε * α (t - τ) * X.xi (t - τ) (u (t - τ)),
       u t + ε * α t * X.eta t (u t), u (t - τ) + ε * α (t - τ) * X.eta (t - τ) (u (t - τ)),
       deriv u t + ε * (deriv (fun s ↦ α s * X.eta s (u s)) t -
         deriv u t * deriv (fun s ↦ α s * X.xi s (u s)) t),
       deriv u (t - τ) + ε * (deriv (fun s ↦ α s * X.eta s (u s)) (t - τ) -
         deriv u (t - τ) * deriv (fun s ↦ α s * X.xi s (u s)) (t - τ))) *
      (1 + ε * deriv (fun s ↦ α s * X.xi s (u s)) t)

lemma perturbedOrbitalAction_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u α : ℝ → ℝ) (a b ε : ℝ) :
    perturbedOrbitalAction X L τ u α a b ε =
      ∫ t in a..b,
        L (t + ε * α t * X.xi t (u t), (t - τ) + ε * α (t - τ) * X.xi (t - τ) (u (t - τ)),
           u t + ε * α t * X.eta t (u t), u (t - τ) + ε * α (t - τ) * X.eta (t - τ) (u (t - τ)),
           deriv u t + ε * (deriv (fun s ↦ α s * X.eta s (u s)) t -
             deriv u t * deriv (fun s ↦ α s * X.xi s (u s)) t),
           deriv u (t - τ) + ε * (deriv (fun s ↦ α s * X.eta s (u s)) (t - τ) -
             deriv u (t - τ) * deriv (fun s ↦ α s * X.xi s (u s)) (t - τ))) *
          (1 + ε * deriv (fun s ↦ α s * X.xi s (u s)) t) := rfl

@[simp] lemma perturbedOrbitalAction_zero (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u α : ℝ → ℝ) (a b : ℝ) :
    perturbedOrbitalAction X L τ u α a b 0 = ∫ t in a..b, L (delayJet1 u τ t) := by
  simp [perturbedOrbitalAction_def, delayJet1_def]

/-- **First orbital variation formula.** For `0 < τ`, `C¹` Lagrangian `L`, `C¹` curve `u`, `C¹`
generator components `X.xi`, `X.eta`, and a `C¹` variation profile `α` vanishing outside `(a, b
- τ)`, the derivative of `perturbedOrbitalAction` at `ε = 0` equals the integral of
`orbitalVarIntegrand` along the `α`-weighted generator. -/
theorem hasDerivAt_perturbedOrbitalAction {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u α : ℝ → ℝ} {a b : ℝ} (hτ : 0 < τ)
    (hL : ContDiff ℝ 1 L) (hu : ContDiff ℝ 1 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hα : ContDiff ℝ 1 α) (hsupp : ∀ t ∉ Ioo a (b - τ), α t = 0) :
    HasDerivAt (perturbedOrbitalAction X L τ u α a b)
      (∫ t in a..b,
        orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t) 0 := by
  let ξα : ℝ → ℝ := fun s ↦ α s * X.xi s (u s)
  let ηα : ℝ → ℝ := fun s ↦ α s * X.eta s (u s)
  let ψα : ℝ → ℝ := deriv ξα
  let φα : ℝ → ℝ := fun s ↦ deriv ηα s - deriv u s * ψα s
  have hξα_cd : ContDiff ℝ 1 ξα := hα.mul (contDiff_planarCurve_comp hxi hu)
  have hηα_cd : ContDiff ℝ 1 ηα := hα.mul (contDiff_planarCurve_comp heta hu)
  have hψα_cont : Continuous ψα := hξα_cd.continuous_deriv_one
  have hφα_cont : Continuous φα :=
    hηα_cd.continuous_deriv_one.sub (hu.continuous_deriv_one.mul hψα_cont)
  let q : ℝ → ℝ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun ε t ↦
    (t + ε * α t * X.xi t (u t), (t - τ) + ε * α (t - τ) * X.xi (t - τ) (u (t - τ)),
     u t + ε * α t * X.eta t (u t), u (t - τ) + ε * α (t - τ) * X.eta (t - τ) (u (t - τ)),
     deriv u t + ε * φα t, deriv u (t - τ) + ε * φα (t - τ))
  have hq_cont : Continuous (fun p : ℝ × ℝ ↦ q p.1 p.2) := by
    have he : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
    have ht : Continuous (fun p : ℝ × ℝ ↦ p.2) := continuous_snd
    have htm : Continuous (fun p : ℝ × ℝ ↦ p.2 - τ) := ht.sub continuous_const
    exact (ht.add ((he.mul (hα.continuous.comp ht)).mul
        ((contDiff_planarCurve_comp hxi hu).continuous.comp ht))).prodMk
      ((htm.add ((he.mul (hα.continuous.comp htm)).mul
        ((contDiff_planarCurve_comp hxi hu).continuous.comp htm))).prodMk
      (((hu.continuous.comp ht).add ((he.mul (hα.continuous.comp ht)).mul
        ((contDiff_planarCurve_comp heta hu).continuous.comp ht))).prodMk
      (((hu.continuous.comp htm).add ((he.mul (hα.continuous.comp htm)).mul
        ((contDiff_planarCurve_comp heta hu).continuous.comp htm))).prodMk
      (((hu.continuous_deriv_one.comp ht).add (he.mul (hφα_cont.comp ht))).prodMk
        ((hu.continuous_deriv_one.comp htm).add (he.mul (hφα_cont.comp htm)))))))
  let G : ℝ → ℝ → ℝ := fun ε t ↦
    lagPartialT L (q ε t) * ξα t + lagPartialTm L (q ε t) * ξα (t - τ) +
      lagPartialU L (q ε t) * ηα t + lagPartialUm L (q ε t) * ηα (t - τ) +
      lagPartialV L (q ε t) * φα t + lagPartialVm L (q ε t) * φα (t - τ)
  let F : ℝ → ℝ → ℝ := fun ε t ↦ L (q ε t) * (1 + ε * ψα t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦ G ε t * (1 + ε * ψα t) + L (q ε t) * ψα t
  have hL01 : ContDiff ℝ (0 + 1 : ℕ) L := by simpa using hL
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := by
    have ht : Continuous (fun p : ℝ × ℝ ↦ p.2) := continuous_snd
    have htm : Continuous (fun p : ℝ × ℝ ↦ p.2 - τ) := ht.sub continuous_const
    exact (((((((contDiff_lagPartialT hL01).continuous.comp hq_cont).mul
          (hξα_cd.continuous.comp ht)).add
        (((contDiff_lagPartialTm hL01).continuous.comp hq_cont).mul
          (hξα_cd.continuous.comp htm))).add
        (((contDiff_lagPartialU hL01).continuous.comp hq_cont).mul
          (hηα_cd.continuous.comp ht))).add
        (((contDiff_lagPartialUm hL01).continuous.comp hq_cont).mul
          (hηα_cd.continuous.comp htm))).add
        (((contDiff_lagPartialV hL01).continuous.comp hq_cont).mul (hφα_cont.comp ht))).add
      (((contDiff_lagPartialVm hL01).continuous.comp hq_cont).mul (hφα_cont.comp htm))
  have hjac_cont : Continuous (fun p : ℝ × ℝ ↦ 1 + p.1 * ψα p.2) :=
    continuous_const.add (continuous_fst.mul (hψα_cont.comp continuous_snd))
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    (hL.continuous.comp hq_cont).mul hjac_cont
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) :=
    (hG_cont.mul hjac_cont).add ((hL.continuous.comp hq_cont).mul (hψα_cont.comp continuous_snd))
  have h_diff : ∀ ε t : ℝ, HasDerivAt (fun r ↦ F r t) (F' ε t) ε := fun ε t ↦ by
    have hd_aff : ∀ c d : ℝ, HasDerivAt (fun r : ℝ ↦ c + r * d) d ε := fun c d ↦
      (((hasDerivAt_id ε).mul_const d).const_add c).congr_deriv (one_mul d)
    have hd_mul3 : ∀ c a₁ a₂ : ℝ, HasDerivAt (fun r : ℝ ↦ c + r * a₁ * a₂) (a₁ * a₂) ε :=
      fun c a₁ a₂ ↦
        (hd_aff c (a₁ * a₂)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
    have hq_d : HasDerivAt (fun r ↦ q r t)
        (ξα t, ξα (t - τ), ηα t, ηα (t - τ), φα t, φα (t - τ)) ε :=
      (hd_mul3 t (α t) (X.xi t (u t))).prodMk
        ((hd_mul3 (t - τ) (α (t - τ)) (X.xi (t - τ) (u (t - τ)))).prodMk
          ((hd_mul3 (u t) (α t) (X.eta t (u t))).prodMk
            ((hd_mul3 (u (t - τ)) (α (t - τ)) (X.eta (t - τ) (u (t - τ)))).prodMk
              ((hd_aff (deriv u t) (φα t)).prodMk (hd_aff (deriv u (t - τ)) (φα (t - τ)))))))
    have hLd : DifferentiableAt ℝ L (q ε t) := hL.differentiable one_ne_zero (q ε t)
    have hL_comp : HasDerivAt (fun r ↦ L (q r t)) (G ε t) ε :=
      (hLd.hasFDerivAt.comp_hasDerivAt ε hq_d).congr_deriv (fderiv_delayLag_eq hLd _ _ _ _ _ _)
    exact hL_comp.mul (hd_aff 1 (ψα t))
  have hmain := hasDerivAt_intervalIntegral_of_continuous hF_cont hF'_cont h_diff a b 0
  rw [show perturbedOrbitalAction X L τ u α a b = fun ε ↦ ∫ t in a..b, F ε t from
    funext fun ε ↦ perturbedOrbitalAction_def X L τ u α a b ε]
  refine hmain.congr_deriv ?_
  let A : ℝ → ℝ := fun t ↦
    ξα t * lagPartialT L (delayJet1 u τ t) + ηα t * lagPartialU L (delayJet1 u τ t) +
      φα t * lagPartialV L (delayJet1 u τ t) + L (delayJet1 u τ t) * ψα t
  let B : ℝ → ℝ := fun t ↦
    ξα (t - τ) * lagPartialTm L (delayJet1 u τ t) +
      ηα (t - τ) * lagPartialUm L (delayJet1 u τ t) +
      φα (t - τ) * lagPartialVm L (delayJet1 u τ t)
  have hj_cont : Continuous (delayJet1 u τ) := continuous_delayJet1_of_one hu τ
  have htm_cont : Continuous (fun t : ℝ ↦ t - τ) := continuous_id.sub continuous_const
  have hB_cont : Continuous B :=
    (((hξα_cd.continuous.comp htm_cont).mul
      ((contDiff_lagPartialTm hL01).continuous.comp hj_cont)).add
      ((hηα_cd.continuous.comp htm_cont).mul
        ((contDiff_lagPartialUm hL01).continuous.comp hj_cont))).add
      ((hφα_cont.comp htm_cont).mul ((contDiff_lagPartialVm hL01).continuous.comp hj_cont))
  have hF'0 : (fun t ↦ F' 0 t) = fun t ↦ A t + B t := by
    ext t
    have hq0 : q 0 t = delayJet1 u τ t := by simp [q, delayJet1_def]
    simp only [F', G, A, B, hq0, zero_mul, add_zero, mul_one]; ring
  have hA_cont : Continuous A := by
    have hA_eq : A = fun t ↦ F' 0 t - B t := funext fun t ↦ by linarith [congr_fun hF'0 t]
    rw [hA_eq]
    exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).sub hB_cont
  have horb : (fun t ↦
      orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t) =
      fun t ↦ A t + B (t + τ) := by
    ext t
    rw [orbitalVarIntegrand_def, delayMomentumSum_def]
    simp only [A, B, ξα, ηα, φα, ψα, add_sub_cancel_right]; ring
  have hB_zero : ∀ r : ℝ, r - τ ∉ Ioo a (b - τ) → B r = 0 := fun r hr ↦ by
    have hξ0 : ∀ s ∉ Ioo a (b - τ), ξα s = 0 := fun s hs ↦ by simp [ξα, hsupp s hs]
    have hη0 : ∀ s ∉ Ioo a (b - τ), ηα s = 0 := fun s hs ↦ by simp [ηα, hsupp s hs]
    have hdξ0 : deriv ξα (r - τ) = 0 := deriv_eq_zero_of_outside_Ioo hξα_cd hξ0 hr
    have hdη0 : deriv ηα (r - τ) = 0 := deriv_eq_zero_of_outside_Ioo hηα_cd hη0 hr
    have hφ0 : φα (r - τ) = 0 := by simp [φα, ψα, hdη0, hdξ0]
    simp [B, hξ0 (r - τ) hr, hη0 (r - τ) hr, hφ0]
  have hB_shift : ∫ t in a..b, B t = ∫ t in a..b, B (t + τ) := by
    have hzL : ∫ t in a..(a + τ), B t = 0 := by
      have heq : EqOn B (fun _ ↦ 0) (uIcc a (a + τ)) := by
        rw [uIcc_of_le (by linarith)]
        exact fun r hr ↦ hB_zero r fun hm ↦ by linarith [hr.2, hm.1]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    have hzR : ∫ r in b..(b + τ), B r = 0 := by
      have heq : EqOn B (fun _ ↦ 0) (uIcc b (b + τ)) := by
        rw [uIcc_of_le (by linarith)]
        exact fun r hr ↦ hB_zero r fun hm ↦ by linarith [hr.1, hm.2]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hB_cont.intervalIntegrable a (a + τ)) (hB_cont.intervalIntegrable (a + τ) b),
      hzL, zero_add, intervalIntegral.integral_comp_add_right,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hB_cont.intervalIntegrable (a + τ) b) (hB_cont.intervalIntegrable b (b + τ)),
      hzR, add_zero]
  have hBp_int : IntervalIntegrable (fun t ↦ B (t + τ)) volume a b :=
    (hB_cont.comp (continuous_id.add continuous_const)).intervalIntegrable a b
  rw [hF'0, horb,
    intervalIntegral.integral_add (hA_cont.intervalIntegrable a b) (hB_cont.intervalIntegrable a b),
    intervalIntegral.integral_add (f := A) (g := fun t ↦ B (t + τ))
      (hA_cont.intervalIntegrable a b) hBp_int,
    hB_shift]

/-- Derivative form of `hasDerivAt_perturbedOrbitalAction` at `ε = 0`. -/
theorem deriv_perturbedOrbitalAction_zero {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u α : ℝ → ℝ} {a b : ℝ} (hτ : 0 < τ)
    (hL : ContDiff ℝ 1 L) (hu : ContDiff ℝ 1 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hα : ContDiff ℝ 1 α) (hsupp : ∀ t ∉ Ioo a (b - τ), α t = 0) :
    deriv (perturbedOrbitalAction X L τ u α a b) 0 =
      ∫ t in a..b,
        orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t :=
  (hasDerivAt_perturbedOrbitalAction hτ hL hu hxi heta hα hsupp).deriv

/-- **Pointwise Lagrange-Green identity.** For `C²` `L`, `C²` `u`, and `C¹` components `X.xi`,
`X.eta`, the directional orbital variation integrand decomposes into the sum of
`localExtremalCurve X L τ u t` and the total time derivative of `delayNoetherCharge X L τ u`. -/
theorem orbitalVarIntegrand_eq_localExtremalCurve_add_deriv {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} (τ t : ℝ)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    orbitalVarIntegrand X L τ u t =
      localExtremalCurve X L τ u t + deriv (delayNoetherCharge X L τ u) t := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu_diff : ∀ s : ℝ, DifferentiableAt ℝ u s := hu1.differentiable one_ne_zero
  have hdu_diff : ∀ s : ℝ, DifferentiableAt ℝ (deriv u) s :=
    (contDiff_one_deriv_of_two hu).differentiable one_ne_zero
  have hξc : DifferentiableAt ℝ (fun s ↦ X.xi s (u s)) t :=
    (contDiff_planarCurve_comp hxi hu1).differentiable one_ne_zero t
  have hηc : DifferentiableAt ℝ (fun s ↦ X.eta s (u s)) t :=
    (contDiff_planarCurve_comp heta hu1).differentiable one_ne_zero t
  have hLc := (hasDerivAt_comp_delayJet1
    ((hL.of_le (by norm_num)).differentiable one_ne_zero _)
    (hu_diff t) (hu_diff (t - τ)) (hdu_diff t) (hdu_diff (t - τ))).differentiableAt
  have hm := (hasDerivAt_delayMomentumSum hL.contDiffAt hL.contDiffAt
    (hu_diff (t + τ)) (hu_diff t) (hu_diff (t - τ))
    (hdu_diff (t + τ)) (hdu_diff t) (hdu_diff (t - τ))).differentiableAt
  have hQ : HasDerivAt (delayNoetherCharge X L τ u)
      ((deriv (fun s ↦ X.xi s (u s)) t * L (delayJet1 u τ t) +
          X.xi t (u t) * deriv (fun s ↦ L (delayJet1 u τ s)) t) +
        ((deriv (fun s ↦ X.eta s (u s)) t -
            (deriv (deriv u) t * X.xi t (u t) +
              deriv u t * deriv (fun s ↦ X.xi s (u s)) t)) *
          delayMomentumSum L τ u t +
          (X.eta t (u t) - deriv u t * X.xi t (u t)) *
            deriv (delayMomentumSum L τ u) t)) t := by
    rw [funext (delayNoetherCharge_def X L τ u)]
    exact (hξc.hasDerivAt.mul hLc.hasDerivAt).add
      ((hηc.hasDerivAt.sub ((hdu_diff t).hasDerivAt.mul hξc.hasDerivAt)).mul hm.hasDerivAt)
  have hup_prod : HasDerivAt (fun s ↦ deriv u s * delayMomentumSum L τ u s)
      (deriv (deriv u) t * delayMomentumSum L τ u t +
        deriv u t * deriv (delayMomentumSum L τ u) t) t :=
    (hdu_diff t).hasDerivAt.mul hm.hasDerivAt
  rw [orbitalVarIntegrand_def, localExtremalCurve_def, horizCurve_def, elsgoltsCurve_def,
    hQ.deriv, hup_prod.deriv]
  ring

/-- **Weighted pointwise Lagrange-Green identity.** Scaling `X` by a `C¹` time profile `α`
separates the variation integrand into `α t * localExtremalCurve X L τ u t` plus the exact
derivative `deriv (fun s ↦ α s * delayNoetherCharge X L τ u s) t`. -/
theorem orbitalVarIntegrand_profile_eq_localExtremalCurve_add_deriv {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u α : ℝ → ℝ} (τ t : ℝ)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hα : ContDiff ℝ 1 α) :
    orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t =
      α t * localExtremalCurve X L τ u t +
        deriv (fun s ↦ α s * delayNoetherCharge X L τ u s) t := by
  let Xα : PlanarVectorField := ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩
  have h := orbitalVarIntegrand_eq_localExtremalCurve_add_deriv (X := Xα) τ t hL hu
    ((hα.comp contDiff_fst).mul hxi) ((hα.comp contDiff_fst).mul heta)
  have hloc : localExtremalCurve Xα L τ u t = α t * localExtremalCurve X L τ u t := by
    simp only [localExtremalCurve_def, Xα]; ring
  have hch : delayNoetherCharge Xα L τ u = fun s ↦ α s * delayNoetherCharge X L τ u s := by
    ext s; simp only [delayNoetherCharge_def, Xα]; ring
  rw [h, hloc, hch]

private theorem contDiff_delayNoetherCharge {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    ContDiff ℝ 1 (delayNoetherCharge X L τ u) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hj : ContDiff ℝ 1 (delayJet1 u τ) := contDiff_delayJet1_of_two hu τ
  have hm : ContDiff ℝ 1 (delayMomentumSum L τ u) := by
    rw [funext (delayMomentumSum_def L τ u)]
    exact ((contDiff_lagPartialV_of_two hL).comp hj).add
      ((contDiff_lagPartialVm_of_two hL).comp (hj.comp (contDiff_id.add contDiff_const)))
  rw [funext (delayNoetherCharge_def X L τ u)]
  have hξc := contDiff_planarCurve_comp hxi hu1
  have hηc := contDiff_planarCurve_comp heta hu1
  exact (hξc.mul ((hL.of_le (by norm_num)).comp hj)).add
    ((hηc.sub ((contDiff_one_deriv_of_two hu).mul hξc)).mul hm)

/-- Continuity of `localExtremalCurve X L τ u` for `C²` `L`, `C²` `u`, and `C¹` generator
components `X.xi`, `X.eta`. -/
theorem continuous_localExtremalCurve {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    Continuous (localExtremalCurve X L τ u) := by
  have heq : localExtremalCurve X L τ u =
      fun t ↦ orbitalVarIntegrand X L τ u t - deriv (delayNoetherCharge X L τ u) t := by
    ext t; linarith [orbitalVarIntegrand_eq_localExtremalCurve_add_deriv τ t hL hu hxi heta]
  rw [heq]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hj : Continuous (delayJet1 u τ) := continuous_delayJet1_of_one hu1 τ
  have hjp : Continuous (fun t ↦ delayJet1 u τ (t + τ)) :=
    hj.comp (continuous_id.add continuous_const)
  have hL01 : ContDiff ℝ (0 + 1 : ℕ) L := by simpa using (hL.of_le (by norm_num) : ContDiff ℝ 1 L)
  have hξc := contDiff_planarCurve_comp hxi hu1
  have hηc := contDiff_planarCurve_comp heta hu1
  have hm_cont : Continuous (delayMomentumSum L τ u) := by
    rw [funext (delayMomentumSum_def L τ u)]
    exact ((contDiff_lagPartialV hL01).continuous.comp hj).add
      ((contDiff_lagPartialVm hL01).continuous.comp hjp)
  have horb_cont : Continuous (orbitalVarIntegrand X L τ u) := by
    rw [funext (orbitalVarIntegrand_def X L τ u)]
    exact (((hξc.continuous.mul (((contDiff_lagPartialT hL01).continuous.comp hj).add
          ((contDiff_lagPartialTm hL01).continuous.comp hjp))).add
        (hηc.continuous.mul (((contDiff_lagPartialU hL01).continuous.comp hj).add
          ((contDiff_lagPartialUm hL01).continuous.comp hjp)))).add
        ((hηc.continuous_deriv_one.sub
          (hu1.continuous_deriv_one.mul hξc.continuous_deriv_one)).mul hm_cont)).add
      ((hL.continuous.comp hj).mul hξc.continuous_deriv_one)
  exact horb_cont.sub (contDiff_delayNoetherCharge hL hu hxi heta).continuous_deriv_one

/-- **Integral integration-by-parts formula.** When the variation profile `α` vanishes at the
endpoints `a` and `b`, the boundary Noether charge terms vanish and the integral of
`orbitalVarIntegrand` reduces to `∫ t in a..b, α t * localExtremalCurve X L τ u t`. -/
theorem integral_orbitalVarIntegrand_profile_eq {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u α : ℝ → ℝ} {a b : ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hα : ContDiff ℝ 1 α) (hαa : α a = 0) (hαb : α b = 0) :
    ∫ t in a..b,
      orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t =
        ∫ t in a..b, α t * localExtremalCurve X L τ u t := by
  have hpt : (fun t ↦
      orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t) =
      fun t ↦ α t * localExtremalCurve X L τ u t +
        deriv (fun s ↦ α s * delayNoetherCharge X L τ u s) t :=
    funext fun t ↦ orbitalVarIntegrand_profile_eq_localExtremalCurve_add_deriv τ t hL hu hxi heta hα
  have hloc_cont : Continuous (fun t ↦ α t * localExtremalCurve X L τ u t) :=
    hα.continuous.mul (continuous_localExtremalCurve hL hu hxi heta)
  have hQ_cd : ContDiff ℝ 1 (fun s ↦ α s * delayNoetherCharge X L τ u s) :=
    hα.mul (contDiff_delayNoetherCharge hL hu hxi heta)
  rw [hpt, intervalIntegral.integral_add (hloc_cont.intervalIntegrable a b)
    (hQ_cd.continuous_deriv_one.intervalIntegrable a b),
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc hQ_cd.contDiffOn,
    hαa, hαb, zero_mul, zero_mul, sub_zero, add_zero]

/-! ### 2. Fundamental Lemma of the Calculus of Variations and Local Extremal Equation -/

/-- **One-dimensional Fundamental Lemma of the Calculus of Variations on `(a, b - τ)`.** For `0
< τ` and continuous `f : ℝ → ℝ`, `∫ t in a..b, α t * f t = 0` holds for all `C¹` test functions
`α` supported in `(a, b - τ)` if and only if `f = 0` on `(a, b - τ)`. -/
theorem fundamental_lemma_calculus_of_variations {a b τ : ℝ} (hτ : 0 < τ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∀ α : ℝ → ℝ, ContDiff ℝ 1 α → (∀ t ∉ Ioo a (b - τ), α t = 0) →
      ∫ t in a..b, α t * f t = 0) ↔
      (∀ t ∈ Ioo a (b - τ), f t = 0) := by
  refine ⟨fun h t₀ ht₀ ↦ ?_, fun hf₀ α _ hsupp ↦ ?_⟩
  · rcases lt_trichotomy (f t₀) 0 with hlt | heq | hgt
    · obtain ⟨α, hα, hsupp, hpos⟩ :=
        exists_bump_integral_pos (g := fun s ↦ -f s) hτ (continuous_neg.comp hf) ht₀
          (neg_pos.mpr hlt)
      have hneg : ∫ t in a..b, α t * -f t = -(∫ t in a..b, α t * f t) := by
        rw [show (fun t ↦ α t * -f t) = fun t ↦ -(α t * f t) from funext fun t ↦ mul_neg _ _,
          intervalIntegral.integral_neg]
      rw [hneg, h α hα hsupp, neg_zero] at hpos
      exact (lt_irrefl (0 : ℝ) hpos).elim
    · exact heq
    · obtain ⟨α, hα, hsupp, hpos⟩ := exists_bump_integral_pos hτ hf ht₀ hgt
      exact (hpos.ne' (h α hα hsupp)).elim
  · have hall : ∀ t : ℝ, α t * f t = 0 := fun t ↦ by
      by_cases ht : t ∈ Ioo a (b - τ)
      · rw [hf₀ t ht, mul_zero]
      · rw [hsupp t ht, zero_mul]
    simp [hall]

/-- Vanishing of the integrated directional orbital variation for all `C¹` profiles `α`
supported in `(a, b - τ)` is equivalent to the pointwise local extremal equation on `(a, b -
τ)`. -/
theorem orbitalVarIntegrand_integral_eq_zero_iff_localExtremalCurve {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ} {a b : ℝ} (hτ : 0 < τ)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    (∀ α : ℝ → ℝ, ContDiff ℝ 1 α → (∀ t ∉ Ioo a (b - τ), α t = 0) →
      ∫ t in a..b,
        orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t = 0) ↔
      (∀ t ∈ Ioo a (b - τ), localExtremalCurve X L τ u t = 0) := by
  have hcongr : ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → (∀ t ∉ Ioo a (b - τ), α t = 0) →
      ∫ t in a..b,
        orbitalVarIntegrand ⟨fun s w ↦ α s * X.xi s w, fun s w ↦ α s * X.eta s w⟩ L τ u t =
        ∫ t in a..b, α t * localExtremalCurve X L τ u t := fun α hα hsupp ↦
    integral_orbitalVarIntegrand_profile_eq hL hu hxi heta hα
      (hsupp a fun hm ↦ lt_irrefl a hm.1) (hsupp b fun hm ↦ by linarith [hm.2])
  rw [← fundamental_lemma_calculus_of_variations hτ
    (continuous_localExtremalCurve hL hu hxi heta)]
  exact ⟨fun h α hα hsupp ↦ (hcongr α hα hsupp) ▸ h α hα hsupp,
    fun h α hα hsupp ↦ (hcongr α hα hsupp).symm ▸ h α hα hsupp⟩

/-- **Local extremal equation theorem.** For `0 < τ`, `C²` `L`, `C²` `u`, and `C¹` generator
components `X.xi`, `X.eta`, the first orbital variation `deriv (perturbedOrbitalAction X L τ u α
a b) 0` vanishes for all `C¹` profiles `α` supported in `(a, b - τ)` if and only if
`localExtremalCurve X L τ u t = 0` for all `t ∈ (a, b - τ)`. -/
theorem firstVariation_eq_zero_iff_localExtremalCurve {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ} {a b : ℝ} (hτ : 0 < τ)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    (∀ α : ℝ → ℝ, ContDiff ℝ 1 α → (∀ t ∉ Ioo a (b - τ), α t = 0) →
      deriv (perturbedOrbitalAction X L τ u α a b) 0 = 0) ↔
      (∀ t ∈ Ioo a (b - τ), localExtremalCurve X L τ u t = 0) := by
  rw [← orbitalVarIntegrand_integral_eq_zero_iff_localExtremalCurve hτ hL hu hxi heta]
  refine ⟨fun h α hα hsupp ↦ ?_, fun h α hα hsupp ↦ ?_⟩
  · rw [← deriv_perturbedOrbitalAction_zero hτ
      (hL.of_le (by norm_num)) (hu.of_le (by norm_num)) hxi heta hα hsupp]
    exact h α hα hsupp
  · rw [deriv_perturbedOrbitalAction_zero hτ
      (hL.of_le (by norm_num)) (hu.of_le (by norm_num)) hxi heta hα hsupp]
    exact h α hα hsupp

/-- **Arbitrary-subinterval characterization.** For `a < b`, `C²` `L`, `C²` `u`, and `C¹`
generator components `X.xi`, `X.eta`, the integral of `localExtremalCurve X L τ u` vanishes over
every subinterval `[t₁, t₂] ⊆ [a, b]` if and only if `localExtremalCurve X L τ u` vanishes
everywhere on `[a, b]`. -/
theorem localExtremalCurve_integral_subinterval_eq_zero_iff {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    (∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      ∫ t in t₁..t₂, localExtremalCurve X L τ u t = 0) ↔
      (∀ t ∈ Icc a b, localExtremalCurve X L τ u t = 0) :=
  integral_subinterval_eq_zero_iff_of_continuous hab (continuous_localExtremalCurve hL hu hxi heta)

/-! ### 3. Vertical and Horizontal Variational Equations (`\label{Euler}`–`\label{Horizont}`) -/

/-- Vertical specialization of `localExtremalCurve` along `f(t, u) ∂_u`. -/
@[simp] theorem localExtremalCurve_vertical (f : ℝ → ℝ → ℝ)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    localExtremalCurve (PlanarVectorField.vertical f) L τ u t =
      f t (u t) * elsgoltsCurve L τ u t := by simp [localExtremalCurve_def]

/-- Pure state-translation specialization `X = ∂_u` yields `elsgoltsCurve`. -/
@[simp] theorem localExtremalCurve_stateTrans
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    localExtremalCurve PlanarVectorField.stateTrans L τ u t = elsgoltsCurve L τ u t := by
  simp [localExtremalCurve_def]

/-- **Shift-operator decomposition of the Elsgolts variational derivative.** For `C²` `L` and
`C²` `u`, `elsgoltsCurve` decomposes into the classical Euler-Lagrange operator at `(u, u̇)`
plus the forward shift `S₊` of the Euler-Lagrange operator at `(u⁻, u̇⁻)`. -/
theorem elsgoltsCurve_eq_shiftPlus {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    elsgoltsCurve L τ u t =
      (lagPartialU L (delayJet1 u τ t) - deriv (fun s ↦ lagPartialV L (delayJet1 u τ s)) t) +
      shiftPlus τ (fun s ↦ lagPartialUm L (delayJet1 u τ s) -
        deriv (fun r ↦ lagPartialVm L (delayJet1 u τ r)) s) t := by
  have hj : ContDiff ℝ 1 (delayJet1 u τ) := contDiff_delayJet1_of_two hu τ
  have hd1 : DifferentiableAt ℝ (fun s ↦ lagPartialV L (delayJet1 u τ s)) t :=
    ((contDiff_lagPartialV_of_two hL).comp hj).differentiable one_ne_zero t
  have hd2 : DifferentiableAt ℝ (shiftPlus τ (fun r ↦ lagPartialVm L (delayJet1 u τ r))) t :=
    (((contDiff_lagPartialVm_of_two hL).comp hj).comp
      (contDiff_id.add contDiff_const)).differentiable one_ne_zero t
  have hm_eq : delayMomentumSum L τ u = fun s ↦ lagPartialV L (delayJet1 u τ s) +
      shiftPlus τ (fun r ↦ lagPartialVm L (delayJet1 u τ r)) s := by
    ext s; rw [delayMomentumSum_def, shiftPlus_def]
  rw [elsgoltsCurve_def, hm_eq, deriv_fun_add hd1 hd2, deriv_shiftPlus, shiftPlus_def,
    shiftPlus_def]; ring

/-- Horizontal specialization of `localExtremalCurve` along `g(t) ∂_t`. -/
@[simp] theorem localExtremalCurve_temporal (g : ℝ → ℝ)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    localExtremalCurve (PlanarVectorField.temporal g) L τ u t = g t * horizCurve L τ u t := by
  simp [localExtremalCurve_def]

/-- Pure time-translation specialization `X = ∂_t` yields `horizCurve`. -/
@[simp] theorem localExtremalCurve_paramTrans
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    localExtremalCurve PlanarVectorField.paramTrans L τ u t = horizCurve L τ u t := by
  simp [localExtremalCurve_def]

/-! ### 4. Note 1 Disproof and Repaired Horizontal Variational Operator -/

/-- Horizontal variational operator candidate placing `u̇` (rather than `u̇⁻`) inside the
forward shift `S₊`. -/
noncomputable def horizOperatorPrinted (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagPartialT L (delayJet1 u τ t) + deriv (fun s ↦ deriv u s * lagPartialV L (delayJet1 u τ s)) t +
    shiftPlus τ (fun s ↦ lagPartialTm L (delayJet1 u τ s) +
      deriv (fun r ↦ deriv u r * lagPartialVm L (delayJet1 u τ r)) s) t -
    deriv (fun s ↦ L (delayJet1 u τ s)) t

lemma horizOperatorPrinted_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    horizOperatorPrinted L τ u t = lagPartialT L (delayJet1 u τ t) +
      deriv (fun s ↦ deriv u s * lagPartialV L (delayJet1 u τ s)) t +
      shiftPlus τ (fun s ↦ lagPartialTm L (delayJet1 u τ s) +
        deriv (fun r ↦ deriv u r * lagPartialVm L (delayJet1 u τ r)) s) t -
      deriv (fun s ↦ L (delayJet1 u τ s)) t := rfl

@[simp] lemma horizOperatorPrinted_zero (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    horizOperatorPrinted 0 τ u t = 0 := by simp [horizOperatorPrinted_def, shiftPlus_def]

/-- Repaired horizontal variational operator replacing `u̇` by `u̇⁻` (`deriv u (r - τ)`) inside
the forward shift `S₊`. -/
noncomputable def horizOperatorRepaired (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagPartialT L (delayJet1 u τ t) + deriv (fun s ↦ deriv u s * lagPartialV L (delayJet1 u τ s)) t +
    shiftPlus τ (fun s ↦ lagPartialTm L (delayJet1 u τ s) +
      deriv (fun r ↦ deriv u (r - τ) * lagPartialVm L (delayJet1 u τ r)) s) t -
    deriv (fun s ↦ L (delayJet1 u τ s)) t

lemma horizOperatorRepaired_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    horizOperatorRepaired L τ u t = lagPartialT L (delayJet1 u τ t) +
      deriv (fun s ↦ deriv u s * lagPartialV L (delayJet1 u τ s)) t +
      shiftPlus τ (fun s ↦ lagPartialTm L (delayJet1 u τ s) +
        deriv (fun r ↦ deriv u (r - τ) * lagPartialVm L (delayJet1 u τ r)) s) t -
      deriv (fun s ↦ L (delayJet1 u τ s)) t := rfl

@[simp] lemma horizOperatorRepaired_zero (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    horizOperatorRepaired 0 τ u t = 0 := by simp [horizOperatorRepaired_def, shiftPlus_def]

/-- **Equivalence of `horizOperatorRepaired` and `horizCurve`.** With `u̇⁻` inside `S₊`,
`horizOperatorRepaired` agrees identically with `horizCurve` for all `C²` `L` and `C²` `u`. -/
theorem horizOperatorRepaired_eq_horizCurve {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    horizOperatorRepaired L τ u t = horizCurve L τ u t := by
  have hdu1 : ContDiff ℝ 1 (deriv u) := contDiff_one_deriv_of_two hu
  have hj : ContDiff ℝ 1 (delayJet1 u τ) := contDiff_delayJet1_of_two hu τ
  let f₁ : ℝ → ℝ := fun s ↦ deriv u s * lagPartialV L (delayJet1 u τ s)
  let f₂ : ℝ → ℝ := fun r ↦ deriv u (r - τ) * lagPartialVm L (delayJet1 u τ r)
  have hd1 : DifferentiableAt ℝ f₁ t :=
    (hdu1.mul ((contDiff_lagPartialV_of_two hL).comp hj)).differentiable one_ne_zero t
  have hd2 : DifferentiableAt ℝ (shiftPlus τ f₂) t :=
    (((hdu1.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_lagPartialVm_of_two hL).comp hj)).comp
      (contDiff_id.add contDiff_const)).differentiable one_ne_zero t
  have hsh_deriv : deriv f₂ (t + τ) = deriv (shiftPlus τ f₂) t := by
    rw [deriv_shiftPlus, shiftPlus_def]
  have hsum_fn : (fun s ↦ f₁ s + shiftPlus τ f₂ s) =
      fun s ↦ deriv u s * delayMomentumSum L τ u s := by
    ext s; simp only [f₁, f₂, shiftPlus_def, delayMomentumSum_def, add_sub_cancel_right]; ring
  have hderiv_sum : deriv f₁ t + deriv (shiftPlus τ f₂) t =
      deriv (fun s ↦ deriv u s * delayMomentumSum L τ u s) t := by
    rw [← deriv_fun_add hd1 hd2, hsum_fn]
  rw [horizOperatorRepaired_def, horizCurve_def, shiftPlus_def]
  change lagPartialT L (delayJet1 u τ t) + deriv f₁ t +
      (lagPartialTm L (delayJet1 u τ (t + τ)) + deriv f₂ (t + τ)) -
      deriv (fun s ↦ L (delayJet1 u τ s)) t = _
  rw [hsh_deriv]
  linarith [hderiv_sum]

/-- Exact discrepancy between the printed operator `horizOperatorPrinted` and `horizCurve` for
`C²` `L` and `C²` `u`. -/
theorem horizOperatorPrinted_sub_horizCurve {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    horizOperatorPrinted L τ u t - horizCurve L τ u t =
      deriv (fun s ↦
        (deriv u (s + τ) - deriv u s) * lagPartialVm L (delayJet1 u τ (s + τ))) t := by
  rw [← horizOperatorRepaired_eq_horizCurve hL hu t,
    horizOperatorPrinted_def, horizOperatorRepaired_def, shiftPlus_def, shiftPlus_def]
  have hdu1 : ContDiff ℝ 1 (deriv u) := contDiff_one_deriv_of_two hu
  have hj : ContDiff ℝ 1 (delayJet1 u τ) := contDiff_delayJet1_of_two hu τ
  have hLVm : ContDiff ℝ 1 (lagPartialVm L) := contDiff_lagPartialVm_of_two hL
  let g₁ : ℝ → ℝ := fun r ↦ deriv u r * lagPartialVm L (delayJet1 u τ r)
  let g₂ : ℝ → ℝ := fun r ↦ deriv u (r - τ) * lagPartialVm L (delayJet1 u τ r)
  have hdg₁ : DifferentiableAt ℝ (shiftPlus τ g₁) t :=
    ((hdu1.mul (hLVm.comp hj)).comp (contDiff_id.add contDiff_const)).differentiable one_ne_zero t
  have hdg₂ : DifferentiableAt ℝ (shiftPlus τ g₂) t :=
    (((hdu1.comp (contDiff_id.sub contDiff_const)).mul (hLVm.comp hj)).comp
      (contDiff_id.add contDiff_const)).differentiable one_ne_zero t
  have hs1 : deriv g₁ (t + τ) = deriv (shiftPlus τ g₁) t := by rw [deriv_shiftPlus, shiftPlus_def]
  have hs2 : deriv g₂ (t + τ) = deriv (shiftPlus τ g₂) t := by rw [deriv_shiftPlus, shiftPlus_def]
  have hfn : (fun s ↦ shiftPlus τ g₁ s - shiftPlus τ g₂ s) =
      fun s ↦ (deriv u (s + τ) - deriv u s) * lagPartialVm L (delayJet1 u τ (s + τ)) := by
    ext s; simp only [g₁, g₂, shiftPlus_def, add_sub_cancel_right]; ring
  have hsub_d : deriv (shiftPlus τ g₁) t - deriv (shiftPlus τ g₂) t =
      deriv (fun s ↦
        (deriv u (s + τ) - deriv u s) * lagPartialVm L (delayJet1 u τ (s + τ))) t := by
    rw [← deriv_fun_sub hdg₁ hdg₂, hfn]
  change (_ + _ + (_ + deriv g₁ (t + τ)) - _) - (_ + _ + (_ + deriv g₂ (t + τ)) - _) = _
  rw [hs1, hs2]
  linarith [hsub_d]

private theorem contDiff_coupledVelLag :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.2.1 * q.2.2.2.2.2) := by
  have hv : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hvm : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact hv.mul hvm

private lemma lagPartialVm_coupledVelLag :
    lagPartialVm (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.2.1 * q.2.2.2.2.2) =
      fun q ↦ q.2.2.2.2.1 := by
  ext ⟨t, tm, u0, um, v, vm⟩
  rw [lagPartialVm_def]; have hd := ((hasDerivAt_id vm).const_mul v).deriv; simp at hd ⊢

private lemma deriv_sq_eq : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := by
  ext s; have hd := (hasDerivAt_pow 2 s).deriv; simp at hd ⊢

/-- **Inequivalence of `horizOperatorPrinted` and `horizCurve`.** There exist a smooth delay
Lagrangian `L(t, tm, u, um, v, vm) = v * vm`, positive delay `τ = 1`, smooth curve `u(t) = t²`,
and time `t = 0` at which `horizOperatorPrinted L τ u t ≠ horizCurve L τ u t`. -/
theorem exists_horizOperatorPrinted_ne_horizCurve :
    ∃ (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ),
      ContDiff ℝ ⊤ L ∧ 0 < τ ∧ ContDiff ℝ ⊤ u ∧
        horizOperatorPrinted L τ u t ≠ horizCurve L τ u t := by
  let L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.1 * q.2.2.2.2.2
  let u : ℝ → ℝ := fun s ↦ s ^ 2
  have hu : ContDiff ℝ ⊤ u := contDiff_id.pow 2
  refine ⟨L, 1, u, 0, contDiff_coupledVelLag, zero_lt_one, hu, fun heq ↦ ?_⟩
  have hdiff := horizOperatorPrinted_sub_horizCurve
    (L := L) (u := u) (contDiff_coupledVelLag.of_le le_top) (hu.of_le le_top) (τ := 1) (t := 0)
  rw [heq, sub_self] at hdiff
  have hfn : (fun s : ℝ ↦ (deriv u (s + 1) - deriv u s) * lagPartialVm L (delayJet1 u 1 (s + 1))) =
      fun s ↦ 4 * s + 4 := by
    ext s; rw [lagPartialVm_coupledVelLag, delayJet1_def]; simp only [u, deriv_sq_eq]; ring
  have hd4 : deriv (fun s : ℝ ↦ 4 * s + 4) 0 = 4 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul 4).add (hasDerivAt_const 0 4)).deriv
    simp at h1 ⊢
  rw [hfn, hd4] at hdiff; norm_num at hdiff

/-- **Intended-domain joint non-vacuity benchmark.** For the genuinely delay-coupled smooth
Lagrangian `L(t, tm, u, um, v, vm) = v * vm` (`∂²L / ∂v ∂vm = 1 ≠ 0`) on `[0, 2]` with `τ = 1 >
0` (`0 + 1 < 2`), the non-constant affine curve `u₁(t) = t` satisfies zero first orbital
variation for every `C¹` generator `X` and every `C¹` profile `α` supported in `(0, 1)`, whereas
`u₂(t) = t²` has nonzero Elsgolts variational derivative `elsgoltsCurve L 1 u₂ t = -4`. -/
theorem coupledVelocityLag_extremal_and_nonextremal :
    let L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.1 * q.2.2.2.2.2
    (∀ q, lagPartialVm (lagPartialV L) q = 1) ∧
    (∀ (X : PlanarVectorField),
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) →
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) →
      ∀ α : ℝ → ℝ, ContDiff ℝ 1 α → (∀ t ∉ Ioo (0 : ℝ) (2 - 1), α t = 0) →
        deriv (perturbedOrbitalAction X L 1 (fun t ↦ t) α 0 2) 0 = 0) ∧
    (∀ t : ℝ, elsgoltsCurve L 1 (fun s ↦ s ^ 2) t = -4) := by
  intro L
  have hLV : lagPartialV L = fun q ↦ q.2.2.2.2.2 := by
    ext ⟨t, tm, u0, um, v, vm⟩
    rw [lagPartialV_def]; have hd := ((hasDerivAt_id v).mul_const vm).deriv; simp [L] at hd ⊢
  have hLU : lagPartialU L = 0 := by ext ⟨t, tm, u0, um, v, vm⟩; simp [lagPartialU_def, L]
  have hLUm : lagPartialUm L = 0 := by ext ⟨t, tm, u0, um, v, vm⟩; simp [lagPartialUm_def, L]
  have hLT : lagPartialT L = 0 := by ext ⟨t, tm, u0, um, v, vm⟩; simp [lagPartialT_def, L]
  have hLTm : lagPartialTm L = 0 := by ext ⟨t, tm, u0, um, v, vm⟩; simp [lagPartialTm_def, L]
  refine ⟨fun ⟨t, tm, u0, um, v, vm⟩ ↦ ?_, fun X hxi heta α hα hsupp ↦ ?_, fun t ↦ ?_⟩
  · rw [hLV, lagPartialVm_def]; simp
  · refine (firstVariation_eq_zero_iff_localExtremalCurve (X := X) (L := L) (τ := 1)
      (u := fun t ↦ t) (a := 0) (b := 2) zero_lt_one
      (contDiff_coupledVelLag.of_le le_top) contDiff_id hxi heta).mpr
      (fun t _ ↦ ?_) α hα hsupp
    have hm1 : delayMomentumSum L 1 (fun s ↦ s) = fun _ ↦ 2 := by
      ext s; rw [delayMomentumSum_def, hLV, lagPartialVm_coupledVelLag, delayJet1_def,
        delayJet1_def]; simp; norm_num
    have hL1 : (fun s ↦ L (delayJet1 (fun r ↦ r) 1 s)) = fun _ ↦ 1 := by
      ext s; rw [delayJet1_def]; simp [L]
    have hprod1 : (fun s ↦ deriv (fun r : ℝ ↦ r) s * delayMomentumSum L 1 (fun r ↦ r) s) =
        fun _ ↦ 2 := by ext s; rw [hm1]; simp
    rw [localExtremalCurve_def, horizCurve_def, elsgoltsCurve_def, hprod1, hLT, hLTm, hLU, hLUm,
      hm1, hL1]; simp
  · have hm2 : delayMomentumSum L 1 (fun s : ℝ ↦ s ^ 2) = fun s ↦ 4 * s := by
      ext s; rw [delayMomentumSum_def, hLV, lagPartialVm_coupledVelLag, delayJet1_def,
        delayJet1_def, deriv_sq_eq]; ring
    have hdm2 : deriv (fun s : ℝ ↦ 4 * s) t = 4 := by
      have hd := ((hasDerivAt_id t).const_mul (4 : ℝ)).deriv; simp at hd ⊢
    rw [elsgoltsCurve_def, hLU, hLUm, hm2, hdm2]; simp

end Papers.arxiv_2302_05589
