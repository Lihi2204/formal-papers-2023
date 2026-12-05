module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10508.RoucheLocalization

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Singularity Interlacing, Sectors, PDE Speed, and Erratum 2 (`arXiv:2307.10508`, §§2, 6–7)

Formalizes the main qualitative consequences for the exact inner solution `exactInnerSol μ` and
its lift `outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)` to the complexified viscous Burgers
equation (`\eqref{e:burger}`) in Lustri, Aniceto, VandenHeuvel, and McCue (`arXiv:2307.10508`)
under standard Lean axioms:

* Exact parameter offsets `zeroParam_sub_poleParam` and `zeroParamQ2_sub_poleParamQ2` explaining
  pole-zero pairing (`main.tex` line 701).
* Quadrant-1 ($M \to +\infty$) radial interlacing and sector separation:
  `tendsto_norm_sq_exactZeroQ1_sub_exactPoleQ1`, `tendsto_norm_sq_exactPoleQ1_sub_exactZeroQ1`,
  `tendsto_norm_sq_exactPoleQ1_step`, `eventually_norm_exactPoleQ1_interlacing`,
  `eventually_exactPoleQ1_mem_sector3`, and `eventually_exactZeroQ1_mem_sector2`.
* Quadrant-2 ($M \to -\infty$) radial pairing and sector separation:
  `tendsto_norm_sq_exactZeroQ2_sub_exactPoleQ2`, `tendsto_norm_sq_exactPoleQ2_step`,
  `eventually_norm_exactPoleQ2_step_lt`, `eventually_exactPoleQ2_mem_sector3`, and
  `eventually_exactZeroQ2_mem_sector4`.
* Far-field pole-freeness and zero-freeness in the closed lower half-plane and Sector ② / ④
  wedges, plus existence of a small-time pole-free classical Burgers solution on
  `{x : ℂ | x.im < 1 - c}` (`exists_smallTime_burgers_pole_free_halfPlane`).
* PDE singularity trajectories `pdeSingularityPath`, $\mathcal{O}(t^{-1/2})$ propagation speed,
  simple-pole residue $-2\mu$, and zero tracking (`main.tex` lines 138, 187, 720).
* Counterexample to the source-literal advection term $U\,\partial_\xi\bar{U}$ printed in
  `\eqref{e.intermediate}` (`not_source_literal_intermediate_pde`).

## Formalization Notes

1. Eq. `(11)` (, `main.tex` line 218): the nonlinear advection term is
   printed literally as $U\,\partial_\xi\bar{U}$ rather than $\bar{U}\,\partial_\xi\bar{U}$.
   The theorem `Papers.arxiv_2307_10508.not_source_literal_intermediate_pde` constructs the
   explicit classical Burgers solution `outerFromInner Ubar` with
   `Ubar ξ t = (t / (t + 1)) * ξ` on $\mathbb{C} \times (0, \infty)$ for $\mu = 1$ and proves
   that no time-independent function `U : ℂ → ℂ` satisfies the literal printed equation.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Set Topology
open scoped Real

section SingularityLocations

/-! ### 1. Exact pole-zero parameter offsets (`main.tex` line 701) -/

private lemma log_two_mul {σ : ℂ} (hσ : σ ≠ 0) :
    Complex.log (2 * σ) = (Real.log 2 : ℂ) + Complex.log σ := by
  have harg : (2 : ℂ).arg + σ.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h2 : (2 : ℂ).arg = 0 := by simp
    rw [h2, zero_add]; exact ⟨Complex.neg_pi_lt_arg σ, Complex.arg_le_pi σ⟩
  rw [(Complex.log_mul_eq_add_log_iff (by norm_num) hσ).mpr harg, ← Complex.ofReal_ofNat,
    Complex.ofReal_log (by norm_num)]

/-- **Quadrant-1 pole-zero parameter offset**:
`zeroParam σ M - poleParam σ (M - 1) = log 2 + π i / 2` for every nonzero $\sigma \in \mathbb{C}$
and $M \in \mathbb{Z}$. -/
theorem zeroParam_sub_poleParam {σ : ℂ} (hσ : σ ≠ 0) (M : ℤ) :
    zeroParam σ M - poleParam σ (M - 1) = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I / 2 := by
  rw [zeroParam_apply, poleParam_apply, log_two_mul hσ]; push_cast; ring

/-- **Quadrant-2 pole-zero parameter offset**:
`zeroParamQ2 σ M - poleParamQ2 σ M = log 2 + π i / 2` for every nonzero $\sigma \in \mathbb{C}$
and $M \in \mathbb{Z}$. -/
theorem zeroParamQ2_sub_poleParamQ2 {σ : ℂ} (hσ : σ ≠ 0) (M : ℤ) :
    zeroParamQ2 σ M - poleParamQ2 σ M = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I / 2 := by
  rw [zeroParamQ2_apply, poleParamQ2_apply, log_two_mul hσ]; ring

/-! ### 2. Shared asymptotic radius and quadratic sector estimates -/

private lemma tendsto_abs_intCast_atTop' : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) atTop atTop :=
  (tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop).congr fun _ ↦ rfl

private lemma tendsto_abs_intCast_atBot' : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) atBot atTop :=
  (tendsto_abs_intCast_atTop'.comp Filter.tendsto_neg_atBot_atTop).congr fun M ↦ by simp

private lemma tendsto_sub_one_atTop : Tendsto (fun M : ℤ ↦ M - 1) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b + 1, fun _ ha ↦ by omega⟩

private lemma tendsto_sub_one_atBot : Tendsto (fun M : ℤ ↦ M - 1) atBot atBot :=
  Filter.tendsto_atBot.mpr fun b ↦ Filter.eventually_atBot.mpr ⟨b + 1, fun _ ha ↦ by omega⟩

private lemma real_log_le_four_sqrt_sqrt' {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow, Nat.cast_ofNat]
  have h2 : Real.log (Real.sqrt x) = 2 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← Real.sq_sqrt hs_pos.le, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs_pos)]

private lemma real_log_le_two_sqrt' {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma norm_leadingSingularityLoc' {μ : ℝ} (hμ : 0 < μ) {M : ℤ} (hM : M ≠ 0) :
    ‖leadingSingularityLoc μ M‖ = Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi) := by
  set w : ℂ := 8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ)
  have hw_norm : ‖w‖ = 8 * μ * |(M : ℝ)| * Real.pi := by
    dsimp only [w]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hμ.le, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hw_ne : w ≠ 0 := by
    rw [← norm_pos_iff, hw_norm]
    have hM_pos : 0 < |(M : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hM)
    positivity
  have hsq : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
    have hpow : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
      rw [sq, ← Complex.cpow_add _ _ hw_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]
    have h1 := congrArg norm hpow; rw [norm_pow] at h1; rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hsgn : ‖if 0 ≤ M then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
  rw [leadingSingularityLoc_apply, norm_mul, hsgn, one_mul]; exact hsq.trans (by rw [hw_norm])

private lemma asymp_quad_sub_tendsto_zero {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) {z z₀ : ℤ → ℂ}
    (hball : ∀ᶠ M : ℤ in F, z M ∈ Metric.ball (z₀ M) (1 / |(M : ℝ)|))
    (hlead : Tendsto (fun M : ℤ ↦ z₀ M - leadingSingularityLoc μ M) F (𝓝 0)) :
    Tendsto (fun M : ℤ ↦ z M ^ 2 - z₀ M ^ 2) F (𝓝 0) := by
  set a8 : ℝ := Real.sqrt (8 * μ * Real.pi)
  have hub1 : Tendsto (fun M : ℤ ↦ 2 * a8 / Real.sqrt |(M : ℝ)|) F (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp habs)).congr fun _ ↦ rfl
  have hub2 : Tendsto (fun M : ℤ ↦ 3 / |(M : ℝ)|) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop habs
  have hub : Tendsto (fun M : ℤ ↦ 2 * a8 / Real.sqrt |(M : ℝ)| + 3 / |(M : ℝ)|) F (𝓝 0) := by
    have h := hub1.add hub2
    rwa [add_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
  filter_upwards [hball, habs.eventually_ge_atTop (1 : ℝ),
    (tendsto_zero_iff_norm_tendsto_zero.mp hlead).eventually (gt_mem_nhds one_pos)] with
    M hMb hM1 _
  have hM_pos : 0 < |(M : ℝ)| := lt_of_lt_of_le zero_lt_one hM1
  have hM_ne : M ≠ 0 := fun h0 ↦ by rw [h0, Int.cast_zero, abs_zero] at hM1; linarith
  have hdiff : ‖z M - z₀ M‖ ≤ 1 / |(M : ℝ)| := by
    rw [Metric.mem_ball, dist_eq_norm] at hMb; exact hMb.le
  have hdiff1 : ‖z M - z₀ M‖ ≤ 1 := hdiff.trans (div_le_one_of_le₀ hM1 hM_pos.le)
  have hlead_norm : ‖leadingSingularityLoc μ M‖ = a8 * Real.sqrt |(M : ℝ)| := by
    rw [norm_leadingSingularityLoc' hμ hM_ne, show 8 * μ * |(M : ℝ)| * Real.pi =
      (8 * μ * Real.pi) * |(M : ℝ)| by ring, Real.sqrt_mul (by positivity)]
  have hz₀_le : ‖z₀ M‖ ≤ a8 * Real.sqrt |(M : ℝ)| + 1 := by
    have htri := norm_add_le (leadingSingularityLoc μ M) (z₀ M - leadingSingularityLoc μ M)
    rw [add_sub_cancel, hlead_norm] at htri; linarith
  have h2z : ‖2 * z₀ M‖ = 2 * ‖z₀ M‖ := by rw [norm_mul, RCLike.norm_ofNat]
  have hsum_le : ‖2 * z₀ M + (z M - z₀ M)‖ ≤ 2 * (a8 * Real.sqrt |(M : ℝ)|) + 3 := by
    have htri := (norm_add_le (2 * z₀ M) (z M - z₀ M)).trans (add_le_add h2z.le hdiff1)
    linarith
  rw [show z M ^ 2 - z₀ M ^ 2 = (z M - z₀ M) * (2 * z₀ M + (z M - z₀ M)) by ring, norm_mul]
  refine (mul_le_mul hdiff hsum_le (norm_nonneg _) (by positivity)).trans_eq ?_
  have hs_ne : Real.sqrt |(M : ℝ)| ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
  have hdiv : Real.sqrt |(M : ℝ)| / |(M : ℝ)| = 1 / Real.sqrt |(M : ℝ)| := by
    rw [div_eq_div_iff hM_pos.ne' hs_ne, one_mul, Real.mul_self_sqrt hM_pos.le]
  calc (1 / |(M : ℝ)|) * (2 * (a8 * Real.sqrt |(M : ℝ)|) + 3)
      = 2 * a8 * (Real.sqrt |(M : ℝ)| / |(M : ℝ)|) + 3 / |(M : ℝ)| := by ring
    _ = 2 * a8 / Real.sqrt |(M : ℝ)| + 3 / |(M : ℝ)| := by rw [hdiv]; ring

private def seqImLead (μ : ℝ) (M : ℤ) : ℝ :=
  8 * μ * Real.pi * (M : ℝ) - Real.log (8 * μ * Real.pi * |(M : ℝ)|)

private lemma tendsto_seqImLead_sub_shift {μ : ℝ} (hμ : μ ≠ 0) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) :
    Tendsto (fun M : ℤ ↦ seqImLead μ M - seqImLead μ (M - 1)) F (𝓝 (8 * μ * Real.pi)) := by
  have hrat : Tendsto (fun M : ℤ ↦ |(M : ℝ)| / |((M - 1 : ℤ) : ℝ)|) F (𝓝 1) := by
    have hdiff : Tendsto (fun M : ℤ ↦ |(M : ℝ)| / |((M - 1 : ℤ) : ℝ)| - 1) F (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_nhds.div_atTop (habs.atTop_add tendsto_const_nhds) :
          Tendsto (fun M : ℤ ↦ 1 / (|(M : ℝ)| - 1)) F (𝓝 0))
      filter_upwards [habs.eventually_ge_atTop (2 : ℝ)] with M hM2
      have htri1 := abs_sub_abs_le_abs_sub (M : ℝ) ((M - 1 : ℤ) : ℝ)
      rw [show (M : ℝ) - ((M - 1 : ℤ) : ℝ) = 1 by push_cast; ring, abs_one] at htri1
      have hM1_pos : 0 < |((M - 1 : ℤ) : ℝ)| := by linarith
      rw [Real.norm_eq_abs, show |(M : ℝ)| / |((M - 1 : ℤ) : ℝ)| - 1 =
        (|(M : ℝ)| - |((M - 1 : ℤ) : ℝ)|) / |((M - 1 : ℤ) : ℝ)| by
          field_simp [hM1_pos.ne'], abs_div, abs_of_pos hM1_pos]
      have habs_diff : |(|(M : ℝ)| - |((M - 1 : ℤ) : ℝ)|)| ≤ 1 := by
        have htri := abs_abs_sub_abs_le_abs_sub (M : ℝ) ((M - 1 : ℤ) : ℝ)
        rwa [show (M : ℝ) - ((M - 1 : ℤ) : ℝ) = 1 by push_cast; ring, abs_one] at htri
      exact (div_le_div_of_nonneg_right habs_diff hM1_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))
    have hadd := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    exact hadd.congr fun M ↦ by ring
  have hlog : Tendsto (fun M : ℤ ↦ Real.log (|(M : ℝ)| / |((M - 1 : ℤ) : ℝ)|)) F (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rwa [Real.log_one] at h
  have hsub := (tendsto_const_nhds (x := 8 * μ * Real.pi)).sub hlog
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [habs.eventually_ge_atTop (2 : ℝ)] with M hM2
  have htri1 := abs_sub_abs_le_abs_sub (M : ℝ) ((M - 1 : ℤ) : ℝ)
  rw [show (M : ℝ) - ((M - 1 : ℤ) : ℝ) = 1 by push_cast; ring, abs_one] at htri1
  have hM_pos : 0 < |(M : ℝ)| := by linarith
  have hM1_pos : 0 < |((M - 1 : ℤ) : ℝ)| := by linarith
  have h8 : 8 * μ * Real.pi ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hμ) Real.pi_pos.ne'
  have hdiv : Real.log (8 * μ * Real.pi * |(M : ℝ)|) -
      Real.log (8 * μ * Real.pi * |((M - 1 : ℤ) : ℝ)|) =
      Real.log (|(M : ℝ)| / |((M - 1 : ℤ) : ℝ)|) := by
    rw [← Real.log_div (mul_ne_zero h8 hM_pos.ne') (mul_ne_zero h8 hM1_pos.ne')]
    congr 1; field_simp [h8]
  dsimp only [seqImLead]; push_cast at hdiv ⊢; linarith

private lemma complex_log_split (z : ℂ) :
    Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
  rw [← Complex.log_re z, ← Complex.log_im z, Complex.re_add_im]

private lemma tendsto_seqW_analysis {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hMsgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ)) (c₀ : ℂ) {k : ℝ} (hk : k ≠ 0)
    (rem : ℤ → ℂ) (hrem : Tendsto rem F (𝓝 0)) (z : ℤ → ℂ)
    (hzw : Tendsto (fun M : ℤ ↦ z M ^ 2 -
      (4 * (μ : ℂ) * (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I) +
        ((k : ℂ) - Complex.I) *
          Complex.log (4 * (μ : ℂ) * (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)) +
        rem M)) F (𝓝 0)) :
    Tendsto (fun M : ℤ ↦ ‖z M‖ ^ 2 - sgn * seqImLead μ M) F
        (𝓝 (sgn * (4 * μ * c₀.im + k * (sgn * Real.pi / 2)))) ∧
      (k < 0 → Tendsto (fun M : ℤ ↦ (z M ^ 2).re) F atBot) ∧
      (0 < k → Tendsto (fun M : ℤ ↦ (z M ^ 2).re) F atTop) := by
  set r : ℤ → ℂ := fun M ↦ c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
  set u : ℤ → ℂ := fun M ↦ c₀ / (2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)
  set w : ℤ → ℂ := fun M ↦
    4 * (μ : ℂ) * r M + ((k : ℂ) - Complex.I) * Complex.log (4 * (μ : ℂ) * r M) + rem M
  have hu_lim : Tendsto u F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_const_nhds (x := ‖c₀‖ / (2 * Real.pi))).div_atTop habs).congr' ?_
    filter_upwards [habs.eventually_ge_atTop (1 : ℝ)] with M _
    dsimp only [u]
    rw [norm_div, norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]; ring
  have hu_norm : Tendsto (fun M : ℤ ↦ ‖u M‖) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hu_lim
  have hsgn_mul : ∀ M : ℤ, 0 < sgn * (M : ℝ) → sgn * |(M : ℝ)| = (M : ℝ) := fun M hM ↦ by
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hM ⊢; exact abs_of_pos hM
    · rw [neg_one_mul, neg_pos] at hM; rw [abs_of_neg hM]; ring
  have h1u_lim : Tendsto (fun M : ℤ ↦ 1 + u M) F (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add hu_lim; rwa [add_zero] at h
  have hlog_1u_lim : Tendsto (fun M : ℤ ↦ Real.log ‖1 + u M‖) F (𝓝 0) := by
    have h1 : Tendsto (fun M : ℤ ↦ ‖1 + u M‖) F (𝓝 1) := by
      have hn := h1u_lim.norm; rwa [norm_one] at hn
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at h
  have harg_1u_lim : Tendsto (fun M : ℤ ↦ (1 + u M).arg) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun M : ℤ ↦ (3 / 2 : ℝ) * ‖u M‖) F (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hu_norm; rwa [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
    filter_upwards [hu_norm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with M hu
    rw [Real.norm_eq_abs, ← Complex.log_im]
    exact (Complex.abs_im_le_norm _).trans (Complex.norm_log_one_add_half_le_self hu.le)
  have hfac_ev : ∀ᶠ M : ℤ in F,
      Real.log ‖4 * (μ : ℂ) * r M‖ - Real.log (8 * μ * Real.pi * |(M : ℝ)|) =
        Real.log ‖1 + u M‖ ∧
      (4 * (μ : ℂ) * r M).arg = sgn * (Real.pi / 2) + (1 + u M).arg := by
    filter_upwards [hMsgn, habs.eventually_ge_atTop (1 : ℝ),
      hu_norm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with M hMs hM1 hu4
    have hM_ne : (M : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 ↦ by simp [h0] at hMs)
    set a_M : ℂ := ((8 * μ * Real.pi * |(M : ℝ)| : ℝ) : ℂ) * ((sgn : ℂ) * Complex.I)
    have h4r : 4 * (μ : ℂ) * r M = a_M * (1 + u M) := by
      have hm_eq : (sgn : ℂ) * ((|(M : ℝ)| : ℝ) : ℂ) = (M : ℂ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, hsgn_mul M hMs]
      have ha_eq : a_M = 8 * (μ : ℂ) * (Real.pi : ℂ) * ((sgn : ℂ) * ((|(M : ℝ)| : ℝ) : ℂ)) *
          Complex.I := by
        dsimp only [a_M]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      dsimp only [r, u]; rw [ha_eq, hm_eq]
      field_simp [hM_ne, Real.pi_pos.ne', Complex.I_ne_zero]; ring
    have ha_norm : ‖a_M‖ = 8 * μ * Real.pi * |(M : ℝ)| := by
      dsimp only [a_M]
      have hs1 : ‖(sgn : ℂ) * Complex.I‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hs1, mul_one]
    have ha_ne : a_M ≠ 0 := norm_pos_iff.mp (ha_norm.symm ▸ by positivity)
    have h1u_pos : 0 < ‖1 + u M‖ := by
      have htri := norm_add_le (1 + u M) (-u M)
      rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
    have ha_arg : a_M.arg = sgn * (Real.pi / 2) := by
      dsimp only [a_M]; rw [Complex.arg_real_mul _ (by positivity)]
      rcases hsgn with rfl | rfl <;> simp
    have h1u_arg : |(1 + u M).arg| ≤ 3 / 8 := by
      rw [← Complex.log_im]
      exact (Complex.abs_im_le_norm _).trans
        ((Complex.norm_log_one_add_half_le_self (hu4.le.trans (by norm_num))).trans (by linarith))
    have harg_sum : a_M.arg + (1 + u M).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [abs_le] at h1u_arg
      rcases hsgn with rfl | rfl <;> rw [ha_arg] <;>
        exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    exact ⟨by rw [h4r, norm_mul, ha_norm, Real.log_mul (by positivity) h1u_pos.ne',
        add_sub_cancel_left],
      by rw [h4r, Complex.arg_mul ha_ne (norm_pos_iff.mp h1u_pos) harg_sum, ha_arg]⟩
  have hlog_sub_lim : Tendsto (fun M : ℤ ↦
      Real.log ‖4 * (μ : ℂ) * r M‖ - Real.log (8 * μ * Real.pi * |(M : ℝ)|)) F (𝓝 0) :=
    hlog_1u_lim.congr' (hfac_ev.mono fun _ h ↦ h.1.symm)
  have harg_lim : Tendsto (fun M : ℤ ↦ (4 * (μ : ℂ) * r M).arg) F (𝓝 (sgn * (Real.pi / 2))) := by
    have h := (tendsto_const_nhds (x := sgn * (Real.pi / 2))).add harg_1u_lim
    rw [add_zero] at h; exact h.congr' (hfac_ev.mono fun _ h ↦ h.2.symm)
  have h4μr_eq : ∀ M : ℤ, 4 * (μ : ℂ) * r M =
      ((4 * μ * c₀.re : ℝ) : ℂ) + ((4 * μ * c₀.im + 8 * μ * Real.pi * (M : ℝ) : ℝ) : ℂ) *
        Complex.I := fun M ↦ by
    dsimp only [r]; apply Complex.ext <;> simp; ring
  have hre_eq : ∀ M : ℤ, (w M).re = 4 * μ * c₀.re + k * Real.log ‖4 * (μ : ℂ) * r M‖ +
      (4 * (μ : ℂ) * r M).arg + (rem M).re := fun M ↦ by
    dsimp only [w]; rw [Complex.add_re, Complex.add_re, h4μr_eq M, complex_log_split]; simp; ring
  have him_eq : ∀ M : ℤ, (w M).im = 4 * μ * c₀.im + 8 * μ * Real.pi * (M : ℝ) -
      Real.log ‖4 * (μ : ℂ) * r M‖ + k * (4 * (μ : ℂ) * r M).arg + (rem M).im := fun M ↦ by
    dsimp only [w]; rw [Complex.add_im, Complex.add_im, h4μr_eq M, complex_log_split]; simp; ring
  have hlog8_top : Tendsto (fun M : ℤ ↦ Real.log (8 * μ * Real.pi * |(M : ℝ)|)) F atTop :=
    Real.tendsto_log_atTop.comp (habs.const_mul_atTop (by positivity))
  have him_sub_lim : Tendsto (fun M : ℤ ↦ (w M).im - seqImLead μ M) F
      (𝓝 (4 * μ * c₀.im + k * (sgn * (Real.pi / 2)))) := by
    have h1 := ((tendsto_const_nhds (x := 4 * μ * c₀.im)).sub hlog_sub_lim).add
      ((tendsto_const_nhds (x := k)).mul harg_lim)
    have hrem_im : Tendsto (fun M : ℤ ↦ (rem M).im) F (𝓝 0) := by
      have h := Complex.continuous_im.continuousAt.tendsto.comp hrem
      rwa [Complex.zero_im] at h
    have h2 := h1.add hrem_im
    rw [sub_zero, add_zero] at h2
    exact h2.congr fun M ↦ by rw [him_eq, seqImLead]; ring
  have hw_im_lower : ∀ᶠ M : ℤ in F, 4 * μ * Real.pi * |(M : ℝ)| ≤ sgn * (w M).im ∧
      |(w M).im| = sgn * (w M).im := by
    have hlog_bd : ∀ᶠ M : ℤ in F,
        |Real.log (8 * μ * Real.pi * |(M : ℝ)|)| ≤ 2 * μ * Real.pi * |(M : ℝ)| := by
      have h8_top : Tendsto (fun M : ℤ ↦ 8 * μ * Real.pi * |(M : ℝ)|) F atTop :=
        habs.const_mul_atTop (by positivity)
      filter_upwards [h8_top.eventually_ge_atTop (64 : ℝ)] with M h8M
      set x : ℝ := 8 * μ * Real.pi * |(M : ℝ)|
      have hs8 : 8 ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2s : 2 * Real.sqrt x ≤ x / 4 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact (real_log_le_two_sqrt' (by linarith)).trans (h2s.trans_eq (by dsimp only [x]; ring))
    filter_upwards [hMsgn, habs.eventually_ge_atTop
        ((|4 * μ * c₀.im + k * (sgn * (Real.pi / 2))| + 1) / (2 * μ * Real.pi)),
      hlog_bd, (Metric.tendsto_nhds.mp him_sub_lim) 1 zero_lt_one] with
      M hMs hM_thr hlog2 hsub1
    have hsub_le : |(w M).im - seqImLead μ M| ≤
        |4 * μ * c₀.im + k * (sgn * (Real.pi / 2))| + 1 := by
      rw [Real.dist_eq] at hsub1
      linarith [abs_sub_abs_le_abs_sub ((w M).im - seqImLead μ M)
        (4 * μ * c₀.im + k * (sgn * (Real.pi / 2)))]
    have hthr : |4 * μ * c₀.im + k * (sgn * (Real.pi / 2))| + 1 ≤
        2 * μ * Real.pi * |(M : ℝ)| := by
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * μ * Real.pi)).mp hM_thr]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hlead_eq : sgn * seqImLead μ M =
        8 * μ * Real.pi * |(M : ℝ)| - sgn * Real.log (8 * μ * Real.pi * |(M : ℝ)|) := by
      dsimp only [seqImLead]; rw [mul_sub, mul_comm sgn (8 * μ * Real.pi * (M : ℝ))]
      rw [show 8 * μ * Real.pi * (M : ℝ) * sgn = 8 * μ * Real.pi * (sgn * (M : ℝ)) by ring,
        ← abs_of_pos hMs, abs_mul, hsgn_abs, one_mul]
    have hs_sub : -sgn * ((w M).im - seqImLead μ M) ≤ |(w M).im - seqImLead μ M| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, hsgn_abs, one_mul])
    have hs_log : sgn * Real.log (8 * μ * Real.pi * |(M : ℝ)|) ≤
        |Real.log (8 * μ * Real.pi * |(M : ℝ)|)| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, hsgn_abs, one_mul])
    have hlow : 4 * μ * Real.pi * |(M : ℝ)| ≤ sgn * (w M).im := by
      have hsplit : sgn * (w M).im = sgn * seqImLead μ M + sgn * ((w M).im - seqImLead μ M) := by
        ring
      linarith
    refine ⟨hlow, ?_⟩
    have hpos : 0 < sgn * (w M).im := lt_of_lt_of_le (by
      have : 0 < |(M : ℝ)| := abs_pos.mpr (fun h0 ↦ by simp [h0] at hMs); positivity) hlow
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul, neg_pos] at hpos; rw [abs_of_neg hpos]; ring
  have hw_norm_sub_im : Tendsto (fun M : ℤ ↦ ‖w M‖ - |(w M).im|) F (𝓝 0) := by
    set C_re : ℝ := |k| + 1
    have hre_bd : ∀ᶠ M : ℤ in F, |(w M).re| ≤ C_re * Real.log (8 * μ * Real.pi * |(M : ℝ)|) := by
      have hrem_re : Tendsto (fun M : ℤ ↦ (rem M).re) F (𝓝 0) := by
        have h := Complex.continuous_re.continuousAt.tendsto.comp hrem
        rwa [Complex.zero_re] at h
      filter_upwards [(Metric.tendsto_nhds.mp hlog_sub_lim) 1 zero_lt_one,
        (Metric.tendsto_nhds.mp harg_lim) 1 zero_lt_one,
        (Metric.tendsto_nhds.mp hrem_re) 1 zero_lt_one,
        hlog8_top.eventually_ge_atTop (4 * μ * |c₀.re| + |k| + |sgn * (Real.pi / 2)| + 2)] with
        M hl1 ha1 hr1 hL
      have hl_abs :
          |Real.log ‖4 * (μ : ℂ) * r M‖ - Real.log (8 * μ * Real.pi * |(M : ℝ)|)| ≤ 1 := by
        rw [Real.dist_eq, sub_zero] at hl1; exact hl1.le
      have ha_abs : |(4 * (μ : ℂ) * r M).arg| ≤ |sgn * (Real.pi / 2)| + 1 := by
        rw [Real.dist_eq] at ha1
        linarith [abs_sub_abs_le_abs_sub (4 * (μ : ℂ) * r M).arg (sgn * (Real.pi / 2))]
      have hr_abs : |(rem M).re| ≤ 1 := by rw [Real.dist_eq, sub_zero] at hr1; exact hr1.le
      have hL_nn : 0 ≤ Real.log (8 * μ * Real.pi * |(M : ℝ)|) := by
        have : 0 ≤ 4 * μ * |c₀.re| + |k| + |sgn * (Real.pi / 2)| + 2 := by positivity
        linarith
      rw [show (w M).re = k * Real.log (8 * μ * Real.pi * |(M : ℝ)|) + (4 * μ * c₀.re +
        k * (Real.log ‖4 * (μ : ℂ) * r M‖ - Real.log (8 * μ * Real.pi * |(M : ℝ)|)) +
        (4 * (μ : ℂ) * r M).arg + (rem M).re) by rw [hre_eq]; ring]
      have h1 : |k * Real.log (8 * μ * Real.pi * |(M : ℝ)|)| =
          |k| * Real.log (8 * μ * Real.pi * |(M : ℝ)|) := by rw [abs_mul, abs_of_nonneg hL_nn]
      have h2 : |4 * μ * c₀.re + k * (Real.log ‖4 * (μ : ℂ) * r M‖ -
            Real.log (8 * μ * Real.pi * |(M : ℝ)|)) +
            (4 * (μ : ℂ) * r M).arg + (rem M).re| ≤ Real.log (8 * μ * Real.pi * |(M : ℝ)|) := by
        have h4μ : |4 * μ * c₀.re| = 4 * μ * |c₀.re| := by rw [abs_mul, abs_of_pos (by positivity)]
        have hk_mul : |k * (Real.log ‖4 * (μ : ℂ) * r M‖ -
            Real.log (8 * μ * Real.pi * |(M : ℝ)|))| ≤ |k| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hl_abs
        have h12 := abs_add_le (4 * μ * c₀.re) (k * (Real.log ‖4 * (μ : ℂ) * r M‖ -
          Real.log (8 * μ * Real.pi * |(M : ℝ)|)))
        have h123 := abs_add_le (4 * μ * c₀.re + k * (Real.log ‖4 * (μ : ℂ) * r M‖ -
          Real.log (8 * μ * Real.pi * |(M : ℝ)|))) ((4 * (μ : ℂ) * r M).arg)
        have h1234 := abs_add_le (4 * μ * c₀.re + k * (Real.log ‖4 * (μ : ℂ) * r M‖ -
          Real.log (8 * μ * Real.pi * |(M : ℝ)|)) + (4 * (μ : ℂ) * r M).arg) ((rem M).re)
        linarith
      exact (abs_add_le _ _).trans ((add_le_add h1.le h2).trans_eq (by dsimp only [C_re]; ring))
    set C_sq : ℝ := 16 * C_re ^ 2 / (4 * μ * Real.pi)
    have hub : Tendsto (fun M : ℤ ↦
        C_sq * Real.sqrt (8 * μ * Real.pi * |(M : ℝ)|) / |(M : ℝ)|) F (𝓝 0) := by
      have hcon : (fun M : ℤ ↦ C_sq * Real.sqrt (8 * μ * Real.pi * |(M : ℝ)|) / |(M : ℝ)|) =ᶠ[F]
          fun M : ℤ ↦ (C_sq * Real.sqrt (8 * μ * Real.pi)) / Real.sqrt |(M : ℝ)| := by
        filter_upwards [habs.eventually_ge_atTop (1 : ℝ)] with M hM1
        have hM_pos : 0 < |(M : ℝ)| := by linarith
        rw [show 8 * μ * Real.pi * |(M : ℝ)| = (8 * μ * Real.pi) * |(M : ℝ)| by ring,
          Real.sqrt_mul (by positivity)]
        have hs_ne : Real.sqrt |(M : ℝ)| ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
        have hdiv : Real.sqrt |(M : ℝ)| / |(M : ℝ)| = 1 / Real.sqrt |(M : ℝ)| := by
          rw [div_eq_div_iff hM_pos.ne' hs_ne, one_mul, Real.mul_self_sqrt hM_pos.le]
        calc C_sq * (Real.sqrt (8 * μ * Real.pi) * Real.sqrt |(M : ℝ)|) / |(M : ℝ)|
            = C_sq * Real.sqrt (8 * μ * Real.pi) * (Real.sqrt |(M : ℝ)| / |(M : ℝ)|) := by ring
          _ = C_sq * Real.sqrt (8 * μ * Real.pi) / Real.sqrt |(M : ℝ)| := by rw [hdiv]; ring
      exact ((tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp habs)).congr
        fun _ ↦ rfl).congr' hcon.symm
    refine squeeze_zero' (Eventually.of_forall fun M ↦
        sub_nonneg.mpr (Complex.abs_im_le_norm (w M))) ?_ hub
    filter_upwards [hw_im_lower, hre_bd, habs.eventually_ge_atTop (1 : ℝ),
      hlog8_top.eventually_ge_atTop (0 : ℝ)] with M ⟨hlow, him_abs⟩ hre_M hM1 hL0
    have hM_pos : 0 < |(M : ℝ)| := by linarith
    set x : ℝ := 8 * μ * Real.pi * |(M : ℝ)|
    have him_pos : 0 < |(w M).im| := by
      linarith [show 0 < 4 * μ * Real.pi * |(M : ℝ)| by positivity]
    have hnorm_sq : ‖w M‖ ^ 2 - |(w M).im| ^ 2 = (w M).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]; ring
    have hdiff_le : ‖w M‖ - |(w M).im| ≤ (w M).re ^ 2 / |(w M).im| := by
      rw [le_div_iff₀ him_pos]
      have hmul := mul_le_mul_of_nonneg_left (show |(w M).im| ≤ ‖w M‖ + |(w M).im| by
        linarith [norm_nonneg (w M)]) (sub_nonneg.mpr (Complex.abs_im_le_norm (w M)))
      linarith
    have hlog_sq : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
      have hs4 : (4 * Real.sqrt (Real.sqrt x)) ^ 2 = 16 * Real.sqrt x := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
      exact (pow_le_pow_left₀ hL0
        (real_log_le_four_sqrt_sqrt' (by dsimp only [x]; positivity)) 2).trans_eq hs4
    have hre_sq : (w M).re ^ 2 ≤ 16 * C_re ^ 2 * Real.sqrt x := by
      calc (w M).re ^ 2 = |(w M).re| ^ 2 := (sq_abs _).symm
        _ ≤ (C_re * Real.log x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre_M 2
        _ = C_re ^ 2 * (Real.log x) ^ 2 := by ring
        _ ≤ C_re ^ 2 * (16 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg _)
        _ = 16 * C_re ^ 2 * Real.sqrt x := by ring
    exact hdiff_le.trans ((div_le_div₀ (by positivity) hre_sq (by positivity)
      (him_abs.symm ▸ hlow)).trans_eq (by dsimp only [C_sq, x]; ring))
  have hnorm_sq_diff : Tendsto (fun M : ℤ ↦ ‖z M ^ 2‖ - ‖w M‖) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun M ↦ abs_norm_sub_norm_le (z M ^ 2) (w M))
      (tendsto_zero_iff_norm_tendsto_zero.mp hzw)
  have hmain_lim : Tendsto (fun M : ℤ ↦ ‖z M‖ ^ 2 - sgn * seqImLead μ M) F
      (𝓝 (sgn * (4 * μ * c₀.im + k * (sgn * Real.pi / 2)))) := by
    have hcomb := (hnorm_sq_diff.add hw_norm_sub_im).add
      ((tendsto_const_nhds (x := sgn)).mul him_sub_lim)
    rw [zero_add, zero_add, ← mul_div_assoc] at hcomb
    refine hcomb.congr' (hw_im_lower.mono fun M ⟨_, him_abs⟩ ↦ ?_)
    dsimp only; rw [norm_pow, him_abs]; ring
  have hre_z_sub_w : Tendsto (fun M : ℤ ↦ (z M ^ 2).re - (w M).re) F (𝓝 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hzw
    rw [Complex.zero_re] at h
    exact h.congr fun _ ↦ rfl
  have hrem_re' : Tendsto (fun M : ℤ ↦ (rem M).re) F (𝓝 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hrem
    rwa [Complex.zero_re] at h
  have hw_re_rest : Tendsto (fun M : ℤ ↦ 4 * μ * c₀.re +
      k * (Real.log ‖4 * (μ : ℂ) * r M‖ - Real.log (8 * μ * Real.pi * |(M : ℝ)|)) +
      (4 * (μ : ℂ) * r M).arg + (rem M).re) F (𝓝 (4 * μ * c₀.re + k * 0 +
        sgn * (Real.pi / 2) + 0)) :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_sub_lim)).add harg_lim).add hrem_re')
  refine ⟨hmain_lim, ?_, ?_⟩
  · intro hk_neg
    have hkL : Tendsto (fun M : ℤ ↦ k * Real.log (8 * μ * Real.pi * |(M : ℝ)|)) F atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp
        (hlog8_top.const_mul_atTop (neg_pos.mpr hk_neg))).congr fun M ↦ by simp [neg_mul]
    have hw_re_bot : Tendsto (fun M : ℤ ↦ (w M).re) F atBot :=
      (hkL.atBot_add hw_re_rest).congr fun M ↦ by rw [hre_eq]; ring
    exact (hre_z_sub_w.add_atBot hw_re_bot).congr fun M ↦ by ring
  · intro hk_pos
    have hw_re_top : Tendsto (fun M : ℤ ↦ (w M).re) F atTop :=
      ((hlog8_top.const_mul_atTop hk_pos).atTop_add hw_re_rest).congr fun M ↦ by
        rw [hre_eq]; ring
    exact (hre_z_sub_w.add_atTop hw_re_top).congr fun M ↦ by ring

private lemma tendsto_rem_zero {μ : ℝ} (hμ : 0 < μ) (c₀ a₂ a₃ : ℂ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) :
    let r : ℤ → ℂ := fun M ↦ c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    Tendsto (fun M : ℤ ↦ (a₂ * Complex.log (4 * (μ : ℂ) * r M) + a₃) / r M) F (𝓝 0) := by
  intro r
  set C_a : ℝ := ‖a₂‖
  set C_τ : ℝ := ‖a₃‖
  have hr_top : Tendsto (fun M : ℤ ↦ ‖r M‖) F atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [habs.eventually_ge_atTop ((B + ‖c₀‖) / (2 * Real.pi))] with M hM
    have htri := norm_add_le (r M) (-c₀)
    have hterm : ‖2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi * |(M : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]; ring
    rw [show r M + -c₀ = 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I by dsimp only [r]; ring,
      hterm, norm_neg] at htri
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hM]
  have hub1 : Tendsto (fun M : ℤ ↦ 8 * μ * C_a / Real.sqrt (4 * μ * ‖r M‖)) F (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (hr_top.const_mul_atTop (by positivity)))).congr
      fun _ ↦ rfl
  have hub2 : Tendsto (fun M : ℤ ↦ (C_a * Real.pi + C_τ) / ‖r M‖) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr_top
  have hub : Tendsto (fun M : ℤ ↦
      8 * μ * C_a / Real.sqrt (4 * μ * ‖r M‖) + (C_a * Real.pi + C_τ) / ‖r M‖) F (𝓝 0) := by
    have h := hub1.add hub2
    rwa [add_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
  filter_upwards [hr_top.eventually_ge_atTop (max 1 (1 / (4 * μ)))] with M hMr
  have hr1 : 1 ≤ ‖r M‖ := (le_max_left _ _).trans hMr
  have h4r1 : 1 ≤ 4 * μ * ‖r M‖ := by
    linarith [(div_le_iff₀ (by positivity : 0 < 4 * μ)).mp ((le_max_right _ _).trans hMr)]
  have hr_pos : 0 < ‖r M‖ := lt_of_lt_of_le zero_lt_one hr1
  have h4r_pos : 0 < 4 * μ * ‖r M‖ := lt_of_lt_of_le zero_lt_one h4r1
  have hlog_bd : ‖Complex.log (4 * (μ : ℂ) * r M)‖ ≤ Real.log (4 * μ * ‖r M‖) + Real.pi := by
    have hnorm4 : ‖4 * (μ : ℂ) * r M‖ = 4 * μ * ‖r M‖ := by
      rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    have hre : ‖(Real.log ‖4 * (μ : ℂ) * r M‖ : ℂ)‖ = Real.log (4 * μ * ‖r M‖) := by
      rw [Complex.norm_real, Real.norm_eq_abs, hnorm4, abs_of_nonneg (Real.log_nonneg h4r1)]
    have him : ‖((4 * (μ : ℂ) * r M).arg : ℂ) * Complex.I‖ ≤ Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact Complex.abs_arg_le_pi _
    rw [complex_log_split]; exact (norm_add_le _ _).trans (add_le_add hre.le him)
  have hlog_sqrt : Real.log (4 * μ * ‖r M‖) / ‖r M‖ ≤ 8 * μ / Real.sqrt (4 * μ * ‖r M‖) := by
    have hs := real_log_le_two_sqrt' h4r_pos
    have hmul : Real.log (4 * μ * ‖r M‖) * Real.sqrt (4 * μ * ‖r M‖) ≤ 8 * μ * ‖r M‖ := by
      calc Real.log (4 * μ * ‖r M‖) * Real.sqrt (4 * μ * ‖r M‖)
          ≤ (2 * Real.sqrt (4 * μ * ‖r M‖)) * Real.sqrt (4 * μ * ‖r M‖) :=
            mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (4 * μ * ‖r M‖) * Real.sqrt (4 * μ * ‖r M‖)) := by ring
        _ = 2 * (4 * μ * ‖r M‖) := by rw [Real.mul_self_sqrt h4r_pos.le]
        _ = 8 * μ * ‖r M‖ := by ring
    rwa [div_le_div_iff₀ hr_pos (Real.sqrt_pos.mpr h4r_pos)]
  rw [norm_div]
  have hnum : ‖a₂ * Complex.log (4 * (μ : ℂ) * r M) + a₃‖ ≤
      C_a * Real.log (4 * μ * ‖r M‖) + (C_a * Real.pi + C_τ) := by
    have htri : ‖a₂ * Complex.log (4 * (μ : ℂ) * r M) + a₃‖ ≤
        ‖a₂‖ * (Real.log (4 * μ * ‖r M‖) + Real.pi) + ‖a₃‖ :=
      (norm_add_le (a₂ * Complex.log (4 * (μ : ℂ) * r M)) a₃).trans
        (add_le_add ((norm_mul a₂ _).trans_le
          (mul_le_mul_of_nonneg_left hlog_bd (norm_nonneg a₂))) le_rfl)
    dsimp only [C_a, C_τ]; linarith
  refine (div_le_div_of_nonneg_right hnum hr_pos.le).trans ?_
  rw [add_div, mul_div_assoc]
  have hmul_le : C_a * (Real.log (4 * μ * ‖r M‖) / ‖r M‖) ≤
      8 * μ * C_a / Real.sqrt (4 * μ * ‖r M‖) :=
    (mul_le_mul_of_nonneg_left hlog_sqrt (norm_nonneg a₂)).trans_eq (by ring)
  linarith

private lemma seq_quad_analysis {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hMsgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ)) (c₀ a₂ a₃ : ℂ) {k : ℝ} (hk : k ≠ 0)
    {z z₀ : ℤ → ℂ}
    (hz₀_sq : ∀ M : ℤ, z₀ M = (sgn : ℂ) *
      (4 * (μ : ℂ) * (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I) +
        ((k : ℂ) - Complex.I) *
          Complex.log (4 * (μ : ℂ) * (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)) +
        (a₂ * Complex.log (4 * (μ : ℂ) * (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)) + a₃) /
          (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)) ^ (1 / 2 : ℂ))
    (hball : ∀ᶠ M : ℤ in F, z M ∈ Metric.ball (z₀ M) (1 / |(M : ℝ)|))
    (hz₀_lead : Tendsto (fun M : ℤ ↦ z₀ M - leadingSingularityLoc μ M) F (𝓝 0)) :
    Tendsto (fun M : ℤ ↦ ‖z M‖ ^ 2 - sgn * seqImLead μ M) F
        (𝓝 (sgn * (4 * μ * c₀.im + k * (sgn * Real.pi / 2)))) ∧
      (k < 0 → Tendsto (fun M : ℤ ↦ (z M ^ 2).re) F atBot) ∧
      (0 < k → Tendsto (fun M : ℤ ↦ (z M ^ 2).re) F atTop) := by
  set r : ℤ → ℂ := fun M ↦ c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
  set g : ℤ → ℂ := fun M ↦ 4 * (μ : ℂ) * r M +
    ((k : ℂ) - Complex.I) * Complex.log (4 * (μ : ℂ) * r M) +
    (a₂ * Complex.log (4 * (μ : ℂ) * r M) + a₃) / r M
  have hlead_top : Tendsto (fun M : ℤ ↦ ‖leadingSingularityLoc μ M‖) F atTop := by
    have hsqrt : Tendsto (fun M : ℤ ↦ Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi)) F atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((habs.const_mul_atTop (by positivity : 0 < 8 * μ * Real.pi)).congr fun M ↦ by ring)
    refine hsqrt.congr' ?_
    filter_upwards [habs.eventually_ge_atTop (1 : ℝ)] with M hM1
    have hM_ne : M ≠ 0 := fun h0 ↦ by rw [h0, Int.cast_zero, abs_zero] at hM1; linarith
    exact (norm_leadingSingularityLoc' hμ hM_ne).symm
  have hz₀_sq_eq : ∀ᶠ M : ℤ in F, z₀ M ^ 2 = g M := by
    filter_upwards [hlead_top.eventually_ge_atTop (2 : ℝ),
      (tendsto_zero_iff_norm_tendsto_zero.mp hz₀_lead).eventually (gt_mem_nhds one_pos)] with
      M hL2 hdiff1
    have hz₀_ne : z₀ M ≠ 0 := by
      have htri := norm_add_le (z₀ M) (-(z₀ M - leadingSingularityLoc μ M))
      rw [show z₀ M + -(z₀ M - leadingSingularityLoc μ M) = leadingSingularityLoc μ M by ring,
        norm_neg] at htri
      exact norm_pos_iff.mp (by linarith)
    have hz₀_eq : z₀ M = (sgn : ℂ) * (g M) ^ (1 / 2 : ℂ) := hz₀_sq M
    have hg_ne : g M ≠ 0 := fun h0 ↦ by
      rw [hz₀_eq, h0, Complex.zero_cpow (by norm_num), mul_zero] at hz₀_ne; exact hz₀_ne rfl
    have hsgn_sq : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hz₀_eq, mul_pow, hsgn_sq, one_mul, sq, ← Complex.cpow_add _ _ hg_ne,
      show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]
  have hzw : Tendsto (fun M : ℤ ↦ z M ^ 2 - g M) F (𝓝 0) :=
    (asymp_quad_sub_tendsto_zero hμ habs hball hz₀_lead).congr'
      (hz₀_sq_eq.mono fun M h ↦ by rw [h])
  exact tendsto_seqW_analysis hμ habs hsgn hMsgn c₀ hk
    (fun M ↦ (a₂ * Complex.log (4 * (μ : ℂ) * r M) + a₃) / r M)
    (tendsto_rem_zero hμ c₀ a₂ a₃ habs) z hzw

private lemma pole_log_sub {μ : ℝ} (hμ : 0 < μ) (r : ℂ) :
    4 * (μ : ℂ) * r - 2 * (μ : ℂ) * alphaExp (μ : ℂ) * Complex.log (4 * (μ : ℂ) * r) =
      4 * (μ : ℂ) * r + (((-2 * μ : ℝ) : ℂ) - Complex.I) * Complex.log (4 * (μ : ℂ) * r) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [alphaExp_apply]; field_simp [hμc]; push_cast; ring

private lemma zero_log_sub {μ : ℝ} (hμ : 0 < μ) (r : ℂ) :
    4 * (μ : ℂ) * r -
        2 * (alphaExp (μ : ℂ) - 2) * (μ : ℂ) * Complex.log (4 * (μ : ℂ) * r) =
      4 * (μ : ℂ) * r + (((2 * μ : ℝ) : ℂ) - Complex.I) * Complex.log (4 * (μ : ℂ) * r) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [alphaExp_apply]; field_simp [hμc]; push_cast; ring

private lemma mul_pi_I_im (x : ℝ) : ((x : ℂ) * (Real.pi : ℂ) * Complex.I).im = x * Real.pi := by
  simp

private lemma exactPoleQ1_analysis {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactPoleQ1 μ M‖ ^ 2 - seqImLead μ M) atTop
        (𝓝 (4 * μ * (Complex.log (exactSigma μ)).im + 3 * μ * Real.pi)) ∧
      Tendsto (fun M : ℤ ↦ (exactPoleQ1 μ M ^ 2).re) atTop atBot := by
  set c₀ : ℂ := Complex.log (exactSigma μ) + ((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I
  have hc₀_im : 4 * μ * c₀.im + (-2 * μ) * (1 * Real.pi / 2) =
      4 * μ * (Complex.log (exactSigma μ)).im + 3 * μ * Real.pi := by
    dsimp only [c₀]; rw [Complex.add_im, mul_pi_I_im]; ring
  have h := seq_quad_analysis hμ tendsto_abs_intCast_atTop' (sgn := 1) (Or.inl rfl)
    ((eventually_gt_atTop (0 : ℤ)).mono fun M hM ↦ by rw [one_mul]; exact Int.cast_pos.mpr hM)
    c₀ (alphaExp (μ : ℂ) ^ 2 * (μ : ℂ)) (poleTau1 (μ : ℂ)) (k := -2 * μ) (by linarith)
    (fun M ↦ by
      have hp : poleParam (exactSigma μ) M = c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := by
        dsimp only [c₀]; rw [poleParam_apply]; push_cast; ring
      rw [poleXiAsympQ1_apply, poleXiSqAsymp_apply, pole_log_sub hμ, hp,
        Complex.ofReal_one, one_mul])
    ((exactPoleQ1_spec hμ).mono fun _ h1 ↦ h1.1) (tendsto_poleXiAsympQ1_sub_leading hμ)
  rw [hc₀_im] at h
  simp only [one_mul] at h
  exact ⟨h.1, h.2.1 (by linarith)⟩

private lemma exactZeroQ1_analysis {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactZeroQ1 μ M‖ ^ 2 - seqImLead μ M) atTop
        (𝓝 (4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi)) ∧
      Tendsto (fun M : ℤ ↦ (exactZeroQ1 μ M ^ 2).re) atTop atTop := by
  set c₀ : ℂ := Complex.log (2 * exactSigma μ) - ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I
  have hc₀_im : 4 * μ * c₀.im + (2 * μ) * (1 * Real.pi / 2) =
      4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi := by
    dsimp only [c₀]
    rw [Complex.sub_im, log_two_mul (exactSigma_ne_zero hμ), Complex.add_im, Complex.ofReal_im,
      zero_add, mul_pi_I_im]
    ring
  have h := seq_quad_analysis hμ tendsto_abs_intCast_atTop' (sgn := 1) (Or.inl rfl)
    ((eventually_gt_atTop (0 : ℤ)).mono fun M hM ↦ by rw [one_mul]; exact Int.cast_pos.mpr hM)
    c₀ 0 0 (k := 2 * μ) (by linarith)
    (fun M ↦ by
      have hz : zeroParam (exactSigma μ) M = c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := by
        dsimp only [c₀]; rw [zeroParam_apply]; push_cast; ring
      rw [zeroXiAsympQ1_apply, zeroXiSqAsymp_apply, zero_log_sub hμ, hz, Complex.ofReal_one,
        one_mul, zero_mul, zero_add, zero_div, add_zero])
    ((exactZeroQ1_spec hμ).mono fun _ h1 ↦ h1.1) (tendsto_zeroXiAsympQ1_sub_leading hμ)
  rw [hc₀_im] at h
  simp only [one_mul] at h
  exact ⟨h.1, h.2.2 (by linarith)⟩

private lemma exactPoleQ2_analysis {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactPoleQ2 μ M‖ ^ 2 - (-1) * seqImLead μ M) atBot
        (𝓝 (-4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi)) ∧
      Tendsto (fun M : ℤ ↦ (exactPoleQ2 μ M ^ 2).re) atBot atBot := by
  set c₀ : ℂ := Complex.log (exactSigma μ)
  have hc₀_im : (-1 : ℝ) * (4 * μ * c₀.im + (-2 * μ) * (-1 * Real.pi / 2)) =
      -4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi := by ring
  have h := seq_quad_analysis hμ tendsto_abs_intCast_atBot' (sgn := -1) (Or.inr rfl)
    ((eventually_lt_atBot (0 : ℤ)).mono fun M hM ↦ by
      have : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM; linarith)
    c₀ (alphaExp (μ : ℂ) ^ 2 * (μ : ℂ)) (poleTau1 (μ : ℂ)) (k := -2 * μ) (by linarith)
    (fun M ↦ by
      have hp : poleParamQ2 (exactSigma μ) M = c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := by
        dsimp only [c₀]; rw [poleParamQ2_apply]
      rw [poleXiAsympQ2_apply, poleXiSqAsymp_apply, pole_log_sub hμ, hp, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_mul])
    ((exactPoleQ2_spec hμ).mono fun _ h1 ↦ h1.1) (tendsto_poleXiAsympQ2_sub_leading hμ)
  rw [hc₀_im] at h
  exact ⟨h.1, h.2.1 (by linarith)⟩

private lemma exactZeroQ2_analysis {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactZeroQ2 μ M‖ ^ 2 - (-1) * seqImLead μ M) atBot
        (𝓝 (-4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi)) ∧
      Tendsto (fun M : ℤ ↦ (exactZeroQ2 μ M ^ 2).re) atBot atTop := by
  set c₀ : ℂ := Complex.log (2 * exactSigma μ) + ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I
  have hc₀_im : (-1 : ℝ) * (4 * μ * c₀.im + (2 * μ) * (-1 * Real.pi / 2)) =
      -4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi := by
    dsimp only [c₀]
    rw [Complex.add_im, log_two_mul (exactSigma_ne_zero hμ), Complex.add_im, Complex.ofReal_im,
      zero_add, mul_pi_I_im]
    ring
  have h := seq_quad_analysis hμ tendsto_abs_intCast_atBot' (sgn := -1) (Or.inr rfl)
    ((eventually_lt_atBot (0 : ℤ)).mono fun M hM ↦ by
      have : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM; linarith)
    c₀ 0 0 (k := 2 * μ) (by linarith)
    (fun M ↦ by
      have hz : zeroParamQ2 (exactSigma μ) M = c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := by
        dsimp only [c₀]; rw [zeroParamQ2_apply]; push_cast; ring
      rw [zeroXiAsympQ2_apply, zeroXiSqAsymp_apply, zero_log_sub hμ, hz, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_mul, zero_mul, zero_add, zero_div, add_zero])
    ((exactZeroQ2_spec hμ).mono fun _ h1 ↦ h1.1) (tendsto_zeroXiAsympQ2_sub_leading hμ)
  rw [hc₀_im] at h
  exact ⟨h.1, h.2.2 (by linarith)⟩

private lemma leadingSingularityLoc_re_im {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hMsgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ)) :
    Tendsto (fun M : ℤ ↦ sgn * (leadingSingularityLoc μ M).re) F atTop ∧
      Tendsto (fun M : ℤ ↦ (leadingSingularityLoc μ M).im) F atTop := by
  set c : ℝ := Real.sqrt (8 * μ * Real.pi) * (Real.sqrt 2 / 2)
  have htop : Tendsto (fun M : ℤ ↦ c * Real.sqrt |(M : ℝ)|) F atTop :=
    (Real.tendsto_sqrt_atTop.comp habs).const_mul_atTop (by positivity)
  have hev : ∀ᶠ M : ℤ in F,
      sgn * (leadingSingularityLoc μ M).re = c * Real.sqrt |(M : ℝ)| ∧
      (leadingSingularityLoc μ M).im = c * Real.sqrt |(M : ℝ)| := by
    filter_upwards [hMsgn] with M hMs
    have hM_ne : M ≠ 0 := fun h0 ↦ by simp [h0] at hMs
    have hnorm := norm_leadingSingularityLoc' hμ hM_ne
    have hne : leadingSingularityLoc μ M ≠ 0 := norm_pos_iff.mp (hnorm ▸ by
      have : 0 < |(M : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hM_ne); positivity)
    have hnorm' : ‖leadingSingularityLoc μ M‖ = Real.sqrt (8 * μ * Real.pi) * Real.sqrt |(M : ℝ)| :=
      hnorm.trans (by rw [show 8 * μ * |(M : ℝ)| * Real.pi = (8 * μ * Real.pi) * |(M : ℝ)| by
        ring, Real.sqrt_mul (by positivity)])
    have hpos_n : ‖leadingSingularityLoc μ M‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hcos : Real.cos (leadingSingularityLoc μ M).arg =
        (leadingSingularityLoc μ M).re / ‖leadingSingularityLoc μ M‖ := Complex.cos_arg hne
    have hsin : Real.sin (leadingSingularityLoc μ M).arg =
        (leadingSingularityLoc μ M).im / ‖leadingSingularityLoc μ M‖ := Complex.sin_arg _
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hMs
      rw [arg_leadingSingularityLoc_pos hμ (Int.cast_pos.mp hMs), Real.cos_pi_div_four] at hcos
      rw [arg_leadingSingularityLoc_pos hμ (Int.cast_pos.mp hMs), Real.sin_pi_div_four] at hsin
      refine ⟨?_, ?_⟩
      · rw [one_mul, ← div_mul_cancel₀ (leadingSingularityLoc μ M).re hpos_n, ← hcos, hnorm']
        dsimp only [c]; ring
      · rw [← div_mul_cancel₀ (leadingSingularityLoc μ M).im hpos_n, ← hsin, hnorm']
        dsimp only [c]; ring
    · rw [neg_one_mul, neg_pos] at hMs
      rw [arg_leadingSingularityLoc_neg hμ (Int.cast_lt_zero.mp hMs),
        show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four] at hcos
      rw [arg_leadingSingularityLoc_neg hμ (Int.cast_lt_zero.mp hMs),
        show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four] at hsin
      refine ⟨?_, ?_⟩
      · rw [← div_mul_cancel₀ (leadingSingularityLoc μ M).re hpos_n]
        have hre : (leadingSingularityLoc μ M).re / ‖leadingSingularityLoc μ M‖ =
            -(Real.sqrt 2 / 2) := by linarith
        rw [hre, hnorm']; dsimp only [c]; ring
      · rw [← div_mul_cancel₀ (leadingSingularityLoc μ M).im hpos_n, ← hsin, hnorm']
        dsimp only [c]; ring
  exact ⟨htop.congr' (hev.mono fun _ h ↦ h.1.symm), htop.congr' (hev.mono fun _ h ↦ h.2.symm)⟩

private lemma arg_Q1_bounds {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi / 2 := by
  have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
  have hne0 : z.arg ≠ 0 := fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0).2
  exact ⟨lt_of_le_of_ne hnn hne0.symm,
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2⟩

private lemma arg_Q2_bounds {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    Real.pi / 2 < z.arg ∧ z.arg < Real.pi := by
  have hle : ¬ (z.arg ≤ Real.pi / 2) := by
    rw [Complex.arg_le_pi_div_two_iff]; push Not; exact ⟨hre, him.le⟩
  exact ⟨lt_of_not_ge hle, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

private lemma pos_sub_of_sin_sub_pos {a b : ℝ} (hbd : b - a ≤ Real.pi)
    (hsin : 0 < Real.sin (a - b)) : b < a := by
  by_contra hle; push Not at hle
  have hnn : 0 ≤ Real.sin (b - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) hbd
  rw [show b - a = -(a - b) by ring, Real.sin_neg] at hnn; linarith

private lemma mem_sector3_Q1_of_re_im {z : ℂ} (hre : 0 < z.re) (hsq : (z ^ 2).re < 0)
    (him : 0 < z.im) :
    0 < z.re ∧ z.re < z.im ∧ Real.pi / 4 < z.arg ∧ z.arg < Real.pi / 2 := by
  have hsq_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hlt : z.re < z.im := by nlinarith
  obtain ⟨h0, hpi2⟩ := arg_Q1_bounds hre him
  have hz : z ≠ 0 := fun h0' ↦ by simp [h0'] at hre
  have hsin_diff : 0 < Real.sin (z.arg - Real.pi / 4) := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.sin_arg,
      Complex.cos_arg hz, show z.im / ‖z‖ * (Real.sqrt 2 / 2) - z.re / ‖z‖ * (Real.sqrt 2 / 2) =
        (Real.sqrt 2 / 2) * ((z.im - z.re) / ‖z‖) by ring]
    exact mul_pos (by positivity) (div_pos (by linarith) (norm_pos_iff.mpr hz))
  exact ⟨hre, hlt, pos_sub_of_sin_sub_pos (by linarith [Real.pi_pos]) hsin_diff, hpi2⟩

private lemma mem_sector2_Q1_of_re_im {z : ℂ} (hre : 0 < z.re) (hsq : 0 < (z ^ 2).re)
    (him : 0 < z.im) :
    0 < z.im ∧ z.im < z.re ∧ 0 < z.arg ∧ z.arg < Real.pi / 4 := by
  have hsq_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hlt : z.im < z.re := by nlinarith
  obtain ⟨h0, hpi2⟩ := arg_Q1_bounds hre him
  have hz : z ≠ 0 := fun h0' ↦ by simp [h0'] at hre
  have hsin_diff : 0 < Real.sin (Real.pi / 4 - z.arg) := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.sin_arg,
      Complex.cos_arg hz, show Real.sqrt 2 / 2 * (z.re / ‖z‖) - Real.sqrt 2 / 2 * (z.im / ‖z‖) =
        (Real.sqrt 2 / 2) * ((z.re - z.im) / ‖z‖) by ring]
    exact mul_pos (by positivity) (div_pos (by linarith) (norm_pos_iff.mpr hz))
  exact ⟨him, hlt, h0, pos_sub_of_sin_sub_pos (by linarith [Real.pi_pos]) hsin_diff⟩

private lemma mem_sector3_Q2_of_re_im {z : ℂ} (hre : z.re < 0) (hsq : (z ^ 2).re < 0)
    (him : 0 < z.im) :
    z.re < 0 ∧ -z.re < z.im ∧ Real.pi / 2 < z.arg ∧ z.arg < 3 * Real.pi / 4 := by
  have hsq_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hlt : -z.re < z.im := by nlinarith
  obtain ⟨hpi2, hpi⟩ := arg_Q2_bounds hre him
  have hz : z ≠ 0 := fun h0' ↦ by simp [h0'] at him
  have hsin_diff : 0 < Real.sin (3 * Real.pi / 4 - z.arg) := by
    rw [Real.sin_sub, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.cos_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.sin_arg,
      Complex.cos_arg hz, show Real.sqrt 2 / 2 * (z.re / ‖z‖) - -(Real.sqrt 2 / 2) * (z.im / ‖z‖) =
        (Real.sqrt 2 / 2) * ((z.im + z.re) / ‖z‖) by ring]
    exact mul_pos (by positivity) (div_pos (by linarith) (norm_pos_iff.mpr hz))
  exact ⟨hre, hlt, hpi2, pos_sub_of_sin_sub_pos (by linarith [Real.pi_pos]) hsin_diff⟩

private lemma mem_sector4_Q2_of_re_im {z : ℂ} (hre : z.re < 0) (hsq : 0 < (z ^ 2).re)
    (him : 0 < z.im) :
    0 < z.im ∧ z.im < -z.re ∧ 3 * Real.pi / 4 < z.arg ∧ z.arg < Real.pi := by
  have hsq_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hlt : z.im < -z.re := by nlinarith
  obtain ⟨hpi2, hpi⟩ := arg_Q2_bounds hre him
  have hz : z ≠ 0 := fun h0' ↦ by simp [h0'] at him
  have hsin_diff : 0 < Real.sin (z.arg - 3 * Real.pi / 4) := by
    rw [Real.sin_sub, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.cos_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.sin_arg,
      Complex.cos_arg hz, show z.im / ‖z‖ * -(Real.sqrt 2 / 2) - z.re / ‖z‖ * (Real.sqrt 2 / 2) =
        (Real.sqrt 2 / 2) * ((-z.re - z.im) / ‖z‖) by ring]
    exact mul_pos (by positivity) (div_pos (by linarith) (norm_pos_iff.mpr hz))
  exact ⟨him, hlt, pos_sub_of_sin_sub_pos (by linarith [Real.pi_pos]) hsin_diff, hpi⟩

private lemma eventually_sgn_re_im_pos_of_sub_leading {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hMsgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ)) {z : ℤ → ℂ}
    (hlead : Tendsto (fun M : ℤ ↦ z M - leadingSingularityLoc μ M) F (𝓝 0)) :
    ∀ᶠ M : ℤ in F, 0 < sgn * (z M).re ∧ 0 < (z M).im := by
  obtain ⟨hl_re, hl_im⟩ := leadingSingularityLoc_re_im hμ habs hsgn hMsgn
  have hre_diff : Tendsto (fun M : ℤ ↦ sgn * (z M).re - sgn * (leadingSingularityLoc μ M).re)
      F (𝓝 0) := by
    have hre_lead : Tendsto (fun M : ℤ ↦ (z M - leadingSingularityLoc μ M).re) F (𝓝 0) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp hlead
      rwa [Complex.zero_re] at h
    have h := (tendsto_const_nhds (x := sgn)).mul hre_lead
    rw [mul_zero] at h
    exact h.congr fun M ↦ by rw [Complex.sub_re]; ring
  have him_diff : Tendsto (fun M : ℤ ↦ (z M).im - (leadingSingularityLoc μ M).im) F (𝓝 0) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp hlead
    rw [Complex.zero_im] at h
    exact h.congr fun _ ↦ rfl
  have hre_top : Tendsto (fun M : ℤ ↦ sgn * (z M).re) F atTop :=
    (hre_diff.add_atTop hl_re).congr fun M ↦ by ring
  have him_top : Tendsto (fun M : ℤ ↦ (z M).im) F atTop :=
    (him_diff.add_atTop hl_im).congr fun M ↦ by ring
  exact (hre_top.eventually_gt_atTop 0).and (him_top.eventually_gt_atTop 0)

/-! ### 3. Quadrant-1 radial interlacing and sector separation (`M → +∞`) -/

/-- **Quadrant-1 radial interlacing (zero-to-previous-pole step)**:
$\|\xi_{\mathrm{z},1}^{\mathrm{ex}}(M)\|^2 - \|\xi_{\mathrm{p},1}^{\mathrm{ex}}(M - 1)\|^2 \to
4\mu\pi$ as $M \to +\infty$. -/
theorem tendsto_norm_sq_exactZeroQ1_sub_exactPoleQ1 {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactZeroQ1 μ M‖ ^ 2 - ‖exactPoleQ1 μ (M - 1)‖ ^ 2)
      atTop (𝓝 (4 * μ * Real.pi)) := by
  have hz := (exactZeroQ1_analysis hμ).1
  have hp : Tendsto (fun M : ℤ ↦ ‖exactPoleQ1 μ (M - 1)‖ ^ 2 - seqImLead μ (M - 1))
      atTop (𝓝 (4 * μ * (Complex.log (exactSigma μ)).im + 3 * μ * Real.pi)) :=
    (exactPoleQ1_analysis hμ).1.comp tendsto_sub_one_atTop
  have hcomb := (hz.sub hp).add (tendsto_seqImLead_sub_shift hμ.ne' tendsto_abs_intCast_atTop')
  rw [show 4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi -
      (4 * μ * (Complex.log (exactSigma μ)).im + 3 * μ * Real.pi) + 8 * μ * Real.pi =
    4 * μ * Real.pi by ring] at hcomb
  exact hcomb.congr fun M ↦ by ring

/-- **Quadrant-1 radial interlacing (pole-to-same-index-zero step)**:
$\|\xi_{\mathrm{p},1}^{\mathrm{ex}}(M)\|^2 - \|\xi_{\mathrm{z},1}^{\mathrm{ex}}(M)\|^2 \to
4\mu\pi$ as $M \to +\infty$. -/
theorem tendsto_norm_sq_exactPoleQ1_sub_exactZeroQ1 {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactPoleQ1 μ M‖ ^ 2 - ‖exactZeroQ1 μ M‖ ^ 2)
      atTop (𝓝 (4 * μ * Real.pi)) := by
  have hcomb := (exactPoleQ1_analysis hμ).1.sub (exactZeroQ1_analysis hμ).1
  rw [show 4 * μ * (Complex.log (exactSigma μ)).im + 3 * μ * Real.pi -
      (4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi) = 4 * μ * Real.pi by ring] at hcomb
  exact hcomb.congr fun M ↦ by ring

/-- **Quadrant-1 pole-to-pole squared-modulus step**:
$\|\xi_{\mathrm{p},1}^{\mathrm{ex}}(M)\|^2 - \|\xi_{\mathrm{p},1}^{\mathrm{ex}}(M - 1)\|^2 \to
8\mu\pi$ as $M \to +\infty$. -/
theorem tendsto_norm_sq_exactPoleQ1_step {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactPoleQ1 μ M‖ ^ 2 - ‖exactPoleQ1 μ (M - 1)‖ ^ 2)
      atTop (𝓝 (8 * μ * Real.pi)) := by
  have hcomb := (tendsto_norm_sq_exactPoleQ1_sub_exactZeroQ1 hμ).add
    (tendsto_norm_sq_exactZeroQ1_sub_exactPoleQ1 hμ)
  rw [show 4 * μ * Real.pi + 4 * μ * Real.pi = 8 * μ * Real.pi by ring] at hcomb
  exact hcomb.congr fun M ↦ by ring

/-- **Quadrant-1 strict radial interlacing**: eventually as $M \to +\infty$,
$\|\xi_{\mathrm{p},1}^{\mathrm{ex}}(M - 1)\| < \|\xi_{\mathrm{z},1}^{\mathrm{ex}}(M)\| <
\|\xi_{\mathrm{p},1}^{\mathrm{ex}}(M)\|$. -/
theorem eventually_norm_exactPoleQ1_interlacing {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      ‖exactPoleQ1 μ (M - 1)‖ < ‖exactZeroQ1 μ M‖ ∧
        ‖exactZeroQ1 μ M‖ < ‖exactPoleQ1 μ M‖ := by
  have h1 := (tendsto_norm_sq_exactZeroQ1_sub_exactPoleQ1 hμ).eventually
    (lt_mem_nhds (by positivity : 0 < 4 * μ * Real.pi))
  have h2 := (tendsto_norm_sq_exactPoleQ1_sub_exactZeroQ1 hμ).eventually
    (lt_mem_nhds (by positivity : 0 < 4 * μ * Real.pi))
  filter_upwards [h1, h2] with M hM1 hM2
  exact ⟨by nlinarith [norm_nonneg (exactPoleQ1 μ (M - 1)), norm_nonneg (exactZeroQ1 μ M)],
    by nlinarith [norm_nonneg (exactZeroQ1 μ M), norm_nonneg (exactPoleQ1 μ M)]⟩

/-- **Quadrant-1 pole sector ③ membership**: eventually as $M \to +\infty$,
$\xi_{\mathrm{p},1}^{\mathrm{ex}}(M)$ lies strictly in Sector ③ ($\pi / 4 < \arg \xi < \pi / 2$). -/
theorem eventually_exactPoleQ1_mem_sector3 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      0 < (exactPoleQ1 μ M).re ∧ (exactPoleQ1 μ M).re < (exactPoleQ1 μ M).im ∧
        Real.pi / 4 < (exactPoleQ1 μ M).arg ∧ (exactPoleQ1 μ M).arg < Real.pi / 2 := by
  have hev := eventually_sgn_re_im_pos_of_sub_leading hμ tendsto_abs_intCast_atTop' (sgn := 1)
    (Or.inl rfl) ((eventually_gt_atTop (0 : ℤ)).mono fun M hM ↦ by
      rw [one_mul]; exact Int.cast_pos.mpr hM) (tendsto_exactPoleQ1_sub_leading hμ)
  filter_upwards [hev, (exactPoleQ1_analysis hμ).2.eventually_lt_atBot 0] with M ⟨hre, him⟩ hsq
  rw [one_mul] at hre
  exact mem_sector3_Q1_of_re_im hre hsq him

/-- **Quadrant-1 zero sector ② membership**: eventually as $M \to +\infty$,
$\xi_{\mathrm{z},1}^{\mathrm{ex}}(M)$ lies strictly in Sector ② ($0 < \arg \xi < \pi / 4$). -/
theorem eventually_exactZeroQ1_mem_sector2 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      0 < (exactZeroQ1 μ M).im ∧ (exactZeroQ1 μ M).im < (exactZeroQ1 μ M).re ∧
        0 < (exactZeroQ1 μ M).arg ∧ (exactZeroQ1 μ M).arg < Real.pi / 4 := by
  have hev := eventually_sgn_re_im_pos_of_sub_leading hμ tendsto_abs_intCast_atTop' (sgn := 1)
    (Or.inl rfl) ((eventually_gt_atTop (0 : ℤ)).mono fun M hM ↦ by
      rw [one_mul]; exact Int.cast_pos.mpr hM) (tendsto_exactZeroQ1_sub_leading hμ)
  filter_upwards [hev, (exactZeroQ1_analysis hμ).2.eventually_gt_atTop 0] with M ⟨hre, him⟩ hsq
  rw [one_mul] at hre
  exact mem_sector2_Q1_of_re_im hre hsq him

/-! ### 4. Quadrant-2 radial pairing and sector separation (`M → -∞`) -/

/-- **Quadrant-2 pole-zero radial pairing**:
$\|\xi_{\mathrm{z},2}^{\mathrm{ex}}(M)\|^2 - \|\xi_{\mathrm{p},2}^{\mathrm{ex}}(M)\|^2 \to 0$
as $M \to -\infty$. -/
theorem tendsto_norm_sq_exactZeroQ2_sub_exactPoleQ2 {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactZeroQ2 μ M‖ ^ 2 - ‖exactPoleQ2 μ M‖ ^ 2) atBot (𝓝 0) := by
  have hcomb := (exactZeroQ2_analysis hμ).1.sub (exactPoleQ2_analysis hμ).1
  rw [sub_self] at hcomb
  exact hcomb.congr fun M ↦ by ring

/-- **Quadrant-2 pole-to-pole squared-modulus step**:
$\|\xi_{\mathrm{p},2}^{\mathrm{ex}}(M - 1)\|^2 - \|\xi_{\mathrm{p},2}^{\mathrm{ex}}(M)\|^2 \to
8\mu\pi$ as $M \to -\infty$. -/
theorem tendsto_norm_sq_exactPoleQ2_step {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ ‖exactPoleQ2 μ (M - 1)‖ ^ 2 - ‖exactPoleQ2 μ M‖ ^ 2)
      atBot (𝓝 (8 * μ * Real.pi)) := by
  have hp1 : Tendsto (fun M : ℤ ↦ ‖exactPoleQ2 μ (M - 1)‖ ^ 2 - (-1) * seqImLead μ (M - 1))
      atBot (𝓝 (-4 * μ * (Complex.log (exactSigma μ)).im - μ * Real.pi)) :=
    (exactPoleQ2_analysis hμ).1.comp tendsto_sub_one_atBot
  have hcomb := (hp1.sub (exactPoleQ2_analysis hμ).1).add
    (tendsto_seqImLead_sub_shift hμ.ne' tendsto_abs_intCast_atBot')
  rw [sub_self, zero_add] at hcomb
  exact hcomb.congr fun M ↦ by ring

/-- **Quadrant-2 strict radial monotonicity**: eventually as $M \to -\infty$,
$\|\xi_{\mathrm{p},2}^{\mathrm{ex}}(M)\| < \|\xi_{\mathrm{p},2}^{\mathrm{ex}}(M - 1)\|$. -/
theorem eventually_norm_exactPoleQ2_step_lt {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot, ‖exactPoleQ2 μ M‖ < ‖exactPoleQ2 μ (M - 1)‖ := by
  have h := (tendsto_norm_sq_exactPoleQ2_step hμ).eventually
    (lt_mem_nhds (by positivity : 0 < 8 * μ * Real.pi))
  filter_upwards [h] with M hM
  nlinarith [norm_nonneg (exactPoleQ2 μ M), norm_nonneg (exactPoleQ2 μ (M - 1))]

/-- **Quadrant-2 pole sector ③ membership**: eventually as $M \to -\infty$,
$\xi_{\mathrm{p},2}^{\mathrm{ex}}(M)$ lies strictly in Sector ③
($\pi / 2 < \arg \xi < 3\pi / 4$). -/
theorem eventually_exactPoleQ2_mem_sector3 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      (exactPoleQ2 μ M).re < 0 ∧ -(exactPoleQ2 μ M).re < (exactPoleQ2 μ M).im ∧
        Real.pi / 2 < (exactPoleQ2 μ M).arg ∧ (exactPoleQ2 μ M).arg < 3 * Real.pi / 4 := by
  have hev := eventually_sgn_re_im_pos_of_sub_leading hμ tendsto_abs_intCast_atBot' (sgn := -1)
    (Or.inr rfl) ((eventually_lt_atBot (0 : ℤ)).mono fun M hM ↦ by
      have : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM; linarith) (tendsto_exactPoleQ2_sub_leading hμ)
  filter_upwards [hev, (exactPoleQ2_analysis hμ).2.eventually_lt_atBot 0] with M ⟨hre, him⟩ hsq
  exact mem_sector3_Q2_of_re_im (by linarith) hsq him

/-- **Quadrant-2 zero sector ④ membership**: eventually as $M \to -\infty$,
$\xi_{\mathrm{z},2}^{\mathrm{ex}}(M)$ lies strictly in Sector ④ ($3\pi / 4 < \arg \xi < \pi$). -/
theorem eventually_exactZeroQ2_mem_sector4 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      0 < (exactZeroQ2 μ M).im ∧ (exactZeroQ2 μ M).im < -(exactZeroQ2 μ M).re ∧
        3 * Real.pi / 4 < (exactZeroQ2 μ M).arg ∧ (exactZeroQ2 μ M).arg < Real.pi := by
  have hev := eventually_sgn_re_im_pos_of_sub_leading hμ tendsto_abs_intCast_atBot' (sgn := -1)
    (Or.inr rfl) ((eventually_lt_atBot (0 : ℤ)).mono fun M hM ↦ by
      have : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM; linarith) (tendsto_exactZeroQ2_sub_leading hμ)
  filter_upwards [hev, (exactZeroQ2_analysis hμ).2.eventually_gt_atTop 0] with M ⟨hre, him⟩ hsq
  exact mem_sector4_Q2_of_re_im (by linarith) hsq him

/-! ### 5. Far-field pole-freeness, zero-freeness, and small-time classical Burgers solution -/

private lemma exactInnerSol_ne_zero {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ}
    (hden : exactInnerDenom μ ξ ≠ 0) (hnum : exactInnerNum μ ξ ≠ 0) :
    exactInnerSol μ ξ ≠ 0 := by
  have hs : (Real.sqrt (2 * μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [exactInnerSol_apply]
  exact div_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hs)) hnum) hden

private lemma arg_exactInnerArg_eq {μ : ℝ} (hμ : 0 < μ) (ξ : ℂ) :
    (exactInnerArg μ ξ).arg = (Complex.I * ξ).arg := by
  have hs_pos : 0 < (Real.sqrt (2 * μ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  rw [exactInnerArg_apply, div_eq_inv_mul,
    show (Real.sqrt (2 * μ) : ℂ)⁻¹ = (((Real.sqrt (2 * μ))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.arg_real_mul _ hs_pos]

private lemma abs_arg_le_pi_div_two_of_re_nonneg {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    |z.arg| ≤ Real.pi / 2 := by
  have hcos : 0 ≤ Real.cos z.arg := by
    rw [Complex.cos_arg hz]; exact div_nonneg hre (norm_nonneg _)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hpos := Real.cos_pos_of_mem_Ioo (x := z.arg + Real.pi)
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    rw [Real.cos_add_pi] at hpos; linarith
  · by_contra hgt; push Not at hgt
    have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi - z.arg)
      ⟨by linarith [Complex.arg_le_pi z], by linarith⟩
    rw [Real.cos_pi_sub] at hpos; linarith

/-- **Closed lower half-plane far-field pole-freeness and zero-freeness**:
for $\mu > 0$, there exists $R > 0$ such that for all $\xi$ with $\|\xi\| \ge R$ and
$\mathrm{Im}\xi \le 0$, `exactInnerDenom μ ξ`, `exactInnerNum μ ξ`, and
`exactInnerSol μ ξ` are nonzero. -/
theorem exists_exactInner_ne_zero_closedLHP {μ : ℝ} (hμ : 0 < μ) :
    ∃ R > 0, ∀ ξ : ℂ, R ≤ ‖ξ‖ → ξ.im ≤ 0 →
      exactInnerDenom μ ξ ≠ 0 ∧ exactInnerNum μ ξ ≠ 0 ∧ exactInnerSol μ ξ ≠ 0 := by
  obtain ⟨R, hR, hne⟩ := exists_exactInnerDenom_ne_zero_and_num_ne_zero hμ (δ := Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨R, hR, fun ξ hξ him ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hξ)
  have harg : |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - Real.pi / 8 := by
    rw [arg_exactInnerArg_eq hμ]
    exact (abs_arg_le_pi_div_two_of_re_nonneg (mul_ne_zero Complex.I_ne_zero hξ_ne)
      (by simpa using him)).trans (by linarith [Real.pi_pos])
  obtain ⟨hd, hn⟩ := hne ξ hξ harg
  exact ⟨hd, hn, exactInnerSol_ne_zero hμ hd hn⟩

/-- **Sector ② wedge far-field pole-freeness and zero-freeness**:
for $\mu > 0$ and $\delta \in (0, \pi / 4]$, there exists $R > 0$ such that for all $\xi$ with
$\|\xi\| \ge R$ and $0 \le \arg \xi \le \pi / 4 - \delta$, `exactInnerDenom μ ξ`,
`exactInnerNum μ ξ`, and `exactInnerSol μ ξ` are nonzero. -/
theorem exists_exactInner_ne_zero_sector2_wedge {μ δ : ℝ} (hμ : 0 < μ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.pi / 4) :
    ∃ R > 0, ∀ ξ : ℂ, R ≤ ‖ξ‖ → 0 ≤ ξ.arg → ξ.arg ≤ Real.pi / 4 - δ →
      exactInnerDenom μ ξ ≠ 0 ∧ exactInnerNum μ ξ ≠ 0 ∧ exactInnerSol μ ξ ≠ 0 := by
  obtain ⟨R, hR, hne⟩ := exists_exactInnerDenom_ne_zero_and_num_ne_zero hμ hδ₀
    (lt_of_le_of_lt hδ₁ (by linarith [Real.pi_pos]))
  refine ⟨R, hR, fun ξ hξ harg0 harg1 ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hξ)
  have harg_sum : Complex.I.arg + ξ.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]; exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have harg : |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - δ := by
    rw [arg_exactInnerArg_eq hμ, Complex.arg_mul Complex.I_ne_zero hξ_ne harg_sum, Complex.arg_I,
      abs_of_nonneg (by linarith [Real.pi_pos])]
    linarith
  obtain ⟨hd, hn⟩ := hne ξ hξ harg
  exact ⟨hd, hn, exactInnerSol_ne_zero hμ hd hn⟩

/-- **Sector ④ wedge far-field pole-freeness and zero-freeness**:
for $\mu > 0$ and $\delta \in (0, \pi / 4]$, there exists $R > 0$ such that for all $\xi$ with
$\|\xi\| \ge R$ and $3\pi / 4 + \delta \le \arg \xi \le \pi$, `exactInnerDenom μ ξ`,
`exactInnerNum μ ξ`, and `exactInnerSol μ ξ` are nonzero. -/
theorem exists_exactInner_ne_zero_sector4_wedge {μ δ : ℝ} (hμ : 0 < μ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.pi / 4) :
    ∃ R > 0, ∀ ξ : ℂ, R ≤ ‖ξ‖ → 3 * Real.pi / 4 + δ ≤ ξ.arg → ξ.arg ≤ Real.pi →
      exactInnerDenom μ ξ ≠ 0 ∧ exactInnerNum μ ξ ≠ 0 ∧ exactInnerSol μ ξ ≠ 0 := by
  obtain ⟨R, hR, hne⟩ := exists_exactInnerDenom_ne_zero_and_num_ne_zero hμ hδ₀
    (lt_of_le_of_lt hδ₁ (by linarith [Real.pi_pos]))
  refine ⟨R, hR, fun ξ hξ harg0 harg1 ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hξ)
  have hI_exp : Complex.I = Complex.exp ((-(3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show ((-(3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) / 2 * Complex.I + -(2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  have hIξ : Complex.I * ξ = (‖ξ‖ : ℂ) *
      (Complex.cos ((ξ.arg - 3 * Real.pi / 2 : ℝ) : ℂ) +
        Complex.sin ((ξ.arg - 3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [hI_exp, ← Complex.norm_mul_exp_arg_mul_I ξ, ← mul_assoc, mul_comm _ (‖ξ‖ : ℂ),
        mul_assoc, ← Complex.exp_add,
        show ((-(3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) + (ξ.arg : ℂ) * Complex.I =
          ((ξ.arg - 3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
  have harg_Iξ : (Complex.I * ξ).arg = ξ.arg - 3 * Real.pi / 2 := by
    rw [hIξ]
    exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hξ_ne)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg : |(exactInnerArg μ ξ).arg| ≤ 3 * Real.pi / 4 - δ := by
    rw [arg_exactInnerArg_eq hμ, harg_Iξ, abs_le]
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  obtain ⟨hd, hn⟩ := hne ξ hξ harg
  exact ⟨hd, hn, exactInnerSol_ne_zero hμ hd hn⟩

/-- **Small-time classical Burgers solution on a lower half-plane**:
for every $\mu > 0$ and $c > 0$, there exists $T > 0$ such that
`outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)` is a classical complex Burgers solution on
$\{x \in \mathbb{C} \mid \mathrm{Im} x < 1 - c\} \times (0, T)$ and `exactInnerDenom μ` is
nonvanishing along `innerXi x t` there. -/
theorem exists_smallTime_burgers_pole_free_halfPlane {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) :
    ∃ T > 0, IsClassicalBurgersℂOn (μ : ℂ) (outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ))
        {x : ℂ | x.im < 1 - c} (Ioo 0 T) ∧
      ∀ x : ℂ, x.im < 1 - c → ∀ t ∈ Ioo 0 T, exactInnerDenom μ (innerXi x t) ≠ 0 := by
  obtain ⟨R, hR, hfree⟩ := exists_exactInner_ne_zero_closedLHP hμ
  set S : Set ℂ := {ξ : ℂ | ξ.im < 0 ∧ R < ‖ξ‖}
  have hS : IsOpen S := (isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)
  have hden : ∀ ξ ∈ S, exactInnerDenom μ ξ ≠ 0 := fun ξ hξ ↦ (hfree ξ hξ.2.le hξ.1.le).1
  set T : ℝ := (c / (R + 1)) ^ 2
  have hT : 0 < T := by positivity
  have hmap : ∀ x ∈ {x : ℂ | x.im < 1 - c}, ∀ t ∈ Ioo 0 T, innerXi x t ∈ S := by
    intro x (hx : x.im < 1 - c) t ⟨ht0, htT⟩
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hs_lt : Real.sqrt t < c / (R + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c / (R + 1))]
      exact Real.sqrt_lt_sqrt ht0.le htT
    have him : (innerXi x t).im < 0 := by
      rw [innerXi_apply, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.I_im, mul_zero, zero_add]
      exact mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hs_pos)
    have hnorm : R < ‖innerXi x t‖ := by
      have him_abs : c < |(x - Complex.I).im| := by
        rw [Complex.sub_im, Complex.I_im, abs_of_neg (by linarith)]; linarith
      have hdiv : c / Real.sqrt t < ‖x - Complex.I‖ / Real.sqrt t :=
        div_lt_div_of_pos_right (lt_of_lt_of_le him_abs (Complex.abs_im_le_norm _)) hs_pos
      have hc_div : R + 1 < c / Real.sqrt t := by
        rw [lt_div_iff₀ hs_pos]
        exact (mul_lt_mul_of_pos_left hs_lt (by positivity : 0 < R + 1)).trans_eq
          (mul_div_cancel₀ c (by positivity))
      rw [innerXi_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      linarith
    exact ⟨him, hnorm⟩
  exact ⟨T, hT, isClassicalBurgersℂOn_exactInnerSol hμ hS (fun _ ht ↦ ht.1) hden hmap,
    fun x hx t ht ↦ hden _ (hmap x hx t ht)⟩

/-! ### 6. PDE singularity paths, propagation speed, residue `-2μ`, and zero tracking -/

/-- Exact PDE singularity or zero trajectory $x_0(t) = \mathrm{i} + \sqrt{t}\,\xi_0$. -/
def pdeSingularityPath (ξ₀ : ℂ) (t : ℝ) : ℂ := Complex.I + (Real.sqrt t : ℂ) * ξ₀

/-- Explicit defining formula for `Papers.arxiv_2307_10508.pdeSingularityPath`. -/
theorem pdeSingularityPath_def (ξ₀ : ℂ) :
    pdeSingularityPath ξ₀ = fun t : ℝ ↦ Complex.I + (Real.sqrt t : ℂ) * ξ₀ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.pdeSingularityPath`. -/
@[simp, grind =] theorem pdeSingularityPath_apply (ξ₀ : ℂ) (t : ℝ) :
    pdeSingularityPath ξ₀ t = Complex.I + (Real.sqrt t : ℂ) * ξ₀ := by rfl

/-- Value of `pdeSingularityPath ξ₀` at initial time $t = 0$: $x_0(0) = \mathrm{i}$. -/
theorem pdeSingularityPath_zero (ξ₀ : ℂ) : pdeSingularityPath ξ₀ 0 = Complex.I := by simp

/-- Time derivative of `pdeSingularityPath ξ₀` at $t > 0$: $\dot{x}_0(t) = \xi_0 / (2\sqrt{t})$. -/
theorem hasDerivAt_pdeSingularityPath (ξ₀ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pdeSingularityPath ξ₀) (ξ₀ / (2 * (Real.sqrt t : ℂ))) t := by
  rw [pdeSingularityPath_def]
  have hs := ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp.mul_const ξ₀).const_add Complex.I
  refine hs.congr_deriv ?_
  push_cast; ring

/-- Small-time convergence of `pdeSingularityPath ξ₀ t` to $\mathrm{i}$ as $t \to 0^+$. -/
theorem tendsto_pdeSingularityPath_nhdsGT (ξ₀ : ℂ) :
    Tendsto (pdeSingularityPath ξ₀) (𝓝[>] 0) (𝓝 Complex.I) := by
  have hcont : ContinuousAt (pdeSingularityPath ξ₀) 0 := by
    rw [pdeSingularityPath_def]
    exact continuousAt_const.add
      ((Complex.continuous_ofReal.continuousAt.comp Real.continuous_sqrt.continuousAt).mul
        continuousAt_const)
  have ht : Tendsto (pdeSingularityPath ξ₀) (𝓝[>] 0) (𝓝 (pdeSingularityPath ξ₀ 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [pdeSingularityPath_zero] at ht

/-- Small-time propagation speed:
`deriv (pdeSingularityPath ξ₀) =O[𝓝[>] 0] fun t ↦ t ^ (-(1 / 2 : ℝ))`. -/
theorem isBigO_deriv_pdeSingularityPath (ξ₀ : ℂ) :
    deriv (pdeSingularityPath ξ₀) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
  refine IsBigO.of_bound (‖ξ₀‖ / 2) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [(hasDerivAt_pdeSingularityPath ξ₀ ht).deriv, norm_div, norm_mul, RCLike.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

/-- Simple-pole residue of `exactInnerSol μ` at any zero $\xi_{\mathrm{p}}$ of `exactInnerDenom μ`:
$(\xi - \xi_{\mathrm{p}}) U(\xi) \to -2\mu$ as $\xi \to \xi_{\mathrm{p}}$. -/
theorem tendsto_sub_mul_exactInnerSol_pole {μ : ℝ} (hμ : 0 < μ) {ξ_p : ℂ}
    (hden : exactInnerDenom μ ξ_p = 0) :
    Tendsto (fun ξ : ℂ ↦ (ξ - ξ_p) * exactInnerSol μ ξ) (𝓝[≠] ξ_p) (𝓝 (-2 * (μ : ℂ))) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hs_ne : (Real.sqrt (2 * μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hnum_ne := exactInnerNum_ne_zero_of_denom_eq_zero hμ hden
  set d : ℂ := (-1 / (4 * (μ : ℂ) * (Real.sqrt (2 * μ) : ℂ))) * exactInnerNum μ ξ_p
  have hd_ne : d ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (by norm_num) hμc) hs_ne)) hnum_ne
  have harg_deriv : HasDerivAt (exactInnerArg μ) (Complex.I / (Real.sqrt (2 * μ) : ℂ)) ξ_p := by
    have heq : exactInnerArg μ = fun ξ ↦ (Complex.I / (Real.sqrt (2 * μ) : ℂ)) * ξ :=
      funext fun ξ ↦ by rw [exactInnerArg_apply]; ring
    rw [heq]; simpa using (hasDerivAt_id ξ_p).const_mul (Complex.I / (Real.sqrt (2 * μ) : ℂ))
  have hden_deriv : HasDerivAt (exactInnerDenom μ) d ξ_p := by
    have hcomp := (Complex.hasDerivAt_parabolicCylinderU_add (innerOrder (μ : ℂ))
      (exactInnerArg μ ξ_p)).comp ξ_p harg_deriv
    rw [← exactInnerDenom_apply, hden, mul_zero, zero_sub, ← exactInnerNum_apply,
      show innerOrder (μ : ℂ) + 1 / 2 = -Complex.I / (4 * (μ : ℂ)) by
        rw [innerOrder_apply]; ring] at hcomp
    rw [exactInnerDenom_def]
    refine hcomp.congr_deriv ?_
    dsimp only [d]; field_simp [hs_ne, hμc]; rw [Complex.I_sq]
  have hslope := hden_deriv.tendsto_slope
  have hnum_cont : Tendsto (exactInnerNum μ) (𝓝[≠] ξ_p) (𝓝 (exactInnerNum μ ξ_p)) :=
    ((analyticOnNhd_exactInnerNum μ ξ_p (Set.mem_univ _)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hquot := ((tendsto_const_nhds (x := 1 / (2 * (Real.sqrt (2 * μ) : ℂ)))).mul hnum_cont).div
    hslope hd_ne
  have hlim : (1 / (2 * (Real.sqrt (2 * μ) : ℂ)) * exactInnerNum μ ξ_p) / d = -2 * (μ : ℂ) := by
    dsimp only [d]; field_simp [hs_ne, hμc, hnum_ne]; ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ ≠ ξ_p)
  have hsub : ξ - ξ_p ≠ 0 := sub_ne_zero.mpr hξ
  rw [Pi.div_apply, slope_def_field, hden, sub_zero, exactInnerSol_apply]
  by_cases hden0 : exactInnerDenom μ ξ = 0
  · simp only [hden0, zero_div, div_zero, mul_zero]
  · field_simp [hsub, hden0]

/-- Simple-pole residue $-2\mu$ of the PDE solution `outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)`
along any moving pole path `pdeSingularityPath ξ_p t` for $t > 0$. -/
theorem tendsto_sub_mul_outerFromInner_exactInnerSol_pole {μ : ℝ} (hμ : 0 < μ) {ξ_p : ℂ}
    (hden : exactInnerDenom μ ξ_p = 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℂ ↦ (x - pdeSingularityPath ξ_p t) *
        outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ) x t)
      (𝓝[≠] (pdeSingularityPath ξ_p t)) (𝓝 (-2 * (μ : ℂ))) := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hinner_lim : Tendsto (fun x : ℂ ↦ innerXi x t)
      (𝓝[≠] (pdeSingularityPath ξ_p t)) (𝓝[≠] ξ_p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℂ ↦ innerXi x t) (pdeSingularityPath ξ_p t) := by
        rw [innerXi_def]; exact (continuousAt_id.sub continuousAt_const).div_const _
      have hlim : Tendsto (fun x : ℂ ↦ innerXi x t) (𝓝[≠] (pdeSingularityPath ξ_p t))
          (𝓝 (innerXi (pdeSingularityPath ξ_p t) t)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [pdeSingularityPath_apply, innerXi_I_add_sqrt_mul ht] at hlim
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ pdeSingularityPath ξ_p t) h0
      apply hx
      have h1 : x - Complex.I = (Real.sqrt t : ℂ) * ξ_p := by
        rw [← h0, innerXi_apply]; field_simp [hs_ne]
      rw [pdeSingularityPath_apply]; linear_combination h1
  refine ((tendsto_sub_mul_exactInnerSol_pole hμ hden).comp hinner_lim).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [outerFromInner_apply, innerXi_apply, pdeSingularityPath_apply]
  field_simp [hs_ne]; ring

/-- Eventually as $M \to +\infty$, `outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)` has a simple
pole of residue $-2\mu$ along $x = \mathrm{i} + \sqrt{t}\,\xi_{\mathrm{p},1}^{\mathrm{ex}}(M)$
for all $t > 0$. -/
theorem eventually_burgers_pole_Q1 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop, ∀ {t : ℝ}, 0 < t →
      Tendsto (fun x : ℂ ↦ (x - pdeSingularityPath (exactPoleQ1 μ M) t) *
          outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ) x t)
        (𝓝[≠] (pdeSingularityPath (exactPoleQ1 μ M) t)) (𝓝 (-2 * (μ : ℂ))) := by
  filter_upwards [exactPoleQ1_spec hμ] with M hM t ht
  exact tendsto_sub_mul_outerFromInner_exactInnerSol_pole hμ hM.2.1 ht

/-- Eventually as $M \to -\infty$, `outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)` has a simple
pole of residue $-2\mu$ along $x = \mathrm{i} + \sqrt{t}\,\xi_{\mathrm{p},2}^{\mathrm{ex}}(M)$
for all $t > 0$. -/
theorem eventually_burgers_pole_Q2 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot, ∀ {t : ℝ}, 0 < t →
      Tendsto (fun x : ℂ ↦ (x - pdeSingularityPath (exactPoleQ2 μ M) t) *
          outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ) x t)
        (𝓝[≠] (pdeSingularityPath (exactPoleQ2 μ M) t)) (𝓝 (-2 * (μ : ℂ))) := by
  filter_upwards [exactPoleQ2_spec hμ] with M hM t ht
  exact tendsto_sub_mul_outerFromInner_exactInnerSol_pole hμ hM.2.1 ht

/-- Eventually as $M \to +\infty$, `outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)` vanishes along
$x = \mathrm{i} + \sqrt{t}\,\xi_{\mathrm{z},1}^{\mathrm{ex}}(M)$ for all $t > 0$. -/
theorem eventually_burgers_zero_Q1 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop, ∀ t : ℝ, 0 < t →
      outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)
        (pdeSingularityPath (exactZeroQ1 μ M) t) t = 0 := by
  filter_upwards [exactZeroQ1_spec hμ] with M hM t ht
  rw [outerFromInner_apply, pdeSingularityPath_apply, innerXi_I_add_sqrt_mul ht, hM.2.2.2.2,
    zero_div]

/-- Eventually as $M \to -\infty$, `outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)` vanishes along
$x = \mathrm{i} + \sqrt{t}\,\xi_{\mathrm{z},2}^{\mathrm{ex}}(M)$ for all $t > 0$. -/
theorem eventually_burgers_zero_Q2 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot, ∀ t : ℝ, 0 < t →
      outerFromInner (fun ξ _ ↦ exactInnerSol μ ξ)
        (pdeSingularityPath (exactZeroQ2 μ M) t) t = 0 := by
  filter_upwards [exactZeroQ2_spec hμ] with M hM t ht
  rw [outerFromInner_apply, pdeSingularityPath_apply, innerXi_I_add_sqrt_mul ht, hM.2.2.2.2,
    zero_div]

/-! ### 7. Erratum 2 counterexample (`\eqref{e.intermediate}`, `main.tex` line 218) -/

/-- **Source-advection counterexample**: for $\bar{U}(\xi, t) = \frac{t}{t + 1} \xi$ with
$\mu = 1$, `outerFromInner Ubar` is a genuine classical complex Burgers solution on
$\mathbb{C} \times (0, \infty)$, yet no time-independent function `U : ℂ → ℂ` satisfies the
time-independent advection term $U(\xi)\,\partial_\xi\bar{U}$ in place of
$\bar{U}\,\partial_\xi\bar{U}$ in the transformed inner PDE. -/
theorem not_source_literal_intermediate_pde :
    let Ubar : ℂ → ℝ → ℂ := fun ξ t ↦ ((t : ℂ) / ((t : ℂ) + 1)) * ξ
    IsClassicalBurgersℂOn 1 (outerFromInner Ubar) Set.univ (Set.Ioi 0) ∧
      ¬ ∃ U : ℂ → ℂ, ∀ ξ : ℂ, ∀ t : ℝ, 0 < t →
        (t : ℂ) * deriv (fun s : ℝ ↦ Ubar ξ s) t - (1 / 2 : ℂ) * Ubar ξ t -
          (1 / 2 : ℂ) * ξ * deriv (fun w : ℂ ↦ Ubar w t) ξ +
          U ξ * deriv (fun w : ℂ ↦ Ubar w t) ξ =
          1 * deriv (deriv (fun w : ℂ ↦ Ubar w t)) ξ := by
  intro Ubar
  have ht1_ne : ∀ {t : ℝ}, 0 < t → (t : ℂ) + 1 ≠ 0 := fun {t} ht h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have houter_eq : ∀ y : ℂ, ∀ t : ℝ, 0 < t →
      outerFromInner Ubar y t = (y - Complex.I) / ((t : ℂ) + 1) := by
    intro y t ht
    have hs_ne : (Real.sqrt t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    have hsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
    dsimp only [Ubar]; rw [outerFromInner_apply, innerXi_apply]
    field_simp [hs_ne]; rw [hsq]; ring
  refine ⟨?_, ?_⟩
  · rw [isClassicalBurgersℂOn_iff]
    intro x _ t (ht : 0 < t)
    have hsp_pt : ∀ z : ℂ,
        HasDerivAt (fun y : ℂ ↦ outerFromInner Ubar y t) (((t : ℂ) + 1)⁻¹) z := fun z ↦ by
      have heq : (fun y : ℂ ↦ outerFromInner Ubar y t) =
          fun y : ℂ ↦ (y - Complex.I) * ((t : ℂ) + 1)⁻¹ :=
        funext fun y ↦ (houter_eq y t ht).trans (div_eq_mul_inv _ _)
      rw [heq]; simpa using ((hasDerivAt_id z).sub_const Complex.I).mul_const ((t : ℂ) + 1)⁻¹
    have hsp_fun : deriv (fun y : ℂ ↦ outerFromInner Ubar y t) = fun _ ↦ ((t : ℂ) + 1)⁻¹ :=
      funext fun z ↦ (hsp_pt z).deriv
    have htime : HasDerivAt (fun s : ℝ ↦ outerFromInner Ubar x s)
        (-(x - Complex.I) / ((t : ℂ) + 1) ^ 2) t := by
      have hev : (fun s : ℝ ↦ outerFromInner Ubar x s) =ᶠ[𝓝 t]
          fun s : ℝ ↦ (x - Complex.I) * ((s : ℂ) + 1)⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
        exact (houter_eq x s hs).trans (div_eq_mul_inv _ _)
      have hden : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + 1) 1 t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).add_const (1 : ℂ)
      exact ((hden.inv (ht1_ne ht)).const_mul (x - Complex.I)).congr_of_eventuallyEq hev
        |>.congr_deriv (by ring)
    refine ⟨(hsp_pt x).differentiableAt, ?_, htime.differentiableAt, ?_⟩
    · rw [hsp_fun]; exact differentiableAt_const _
    · rw [burgersResidualℂ_apply, htime.deriv, (hsp_pt x).deriv, hsp_fun, deriv_const,
        houter_eq x t ht]
      field_simp [ht1_ne ht]; ring
  · rintro ⟨U, hU⟩
    have hderiv_sp : ∀ t : ℝ, ∀ ξ : ℂ,
        deriv (fun w : ℂ ↦ Ubar w t) ξ = (t : ℂ) / ((t : ℂ) + 1) := fun t ξ ↦ by
      have hd := (hasDerivAt_id ξ).const_mul ((t : ℂ) / ((t : ℂ) + 1))
      dsimp only [Ubar]; exact hd.deriv.trans (mul_one _)
    have hderiv_sp2 : ∀ t : ℝ, deriv (deriv (fun w : ℂ ↦ Ubar w t)) 1 = 0 := fun t ↦ by
      rw [show deriv (fun w : ℂ ↦ Ubar w t) = fun _ : ℂ ↦ (t : ℂ) / ((t : ℂ) + 1) from
        funext (hderiv_sp t), deriv_const]
    have hderiv_time : ∀ {t : ℝ}, 0 < t →
        deriv (fun s : ℝ ↦ Ubar 1 s) t = 1 / ((t : ℂ) + 1) ^ 2 := fun {t} ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + 1) 1 t := by
        simpa using h1.add_const (1 : ℂ)
      have hq : HasDerivAt (fun s : ℝ ↦ Ubar 1 s)
          ((1 * ((t : ℂ) + 1) - (t : ℂ) * 1) / ((t : ℂ) + 1) ^ 2) t :=
        (h1.div h2 (ht1_ne ht)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp only [Ubar]; rw [mul_one]; rfl)
      rw [hq.deriv]; ring
    have heq : ∀ {t : ℝ}, 0 < t → U 1 = (t : ℂ) / ((t : ℂ) + 1) := fun {t} ht ↦ by
      have h := hU 1 t ht
      rw [hderiv_time ht, hderiv_sp t 1, hderiv_sp2 t] at h
      dsimp only [Ubar] at h
      rw [mul_one, mul_one, mul_zero] at h
      have hmul : U 1 * ((t : ℂ) / ((t : ℂ) + 1)) =
          ((t : ℂ) / ((t : ℂ) + 1)) * ((t : ℂ) / ((t : ℂ) + 1)) := by
        calc U 1 * ((t : ℂ) / ((t : ℂ) + 1))
            = (t : ℂ) / ((t : ℂ) + 1) - (t : ℂ) / ((t : ℂ) + 1) ^ 2 := by
              linear_combination h
          _ = ((t : ℂ) / ((t : ℂ) + 1)) * ((t : ℂ) / ((t : ℂ) + 1)) := by
              field_simp [ht1_ne ht]; ring
      exact mul_right_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (ht1_ne ht)) hmul
    have h12 := (heq (t := 1) one_pos).symm.trans (heq (t := 2) two_pos)
    norm_num at h12

end SingularityLocations

end Papers.arxiv_2307_10508

end
