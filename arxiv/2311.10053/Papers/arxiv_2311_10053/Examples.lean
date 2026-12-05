module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, Peter Ochs,
   "Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
   arXiv:2311.10053, https://arxiv.org/abs/2311.10053v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, and Peter Ochs,
"Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
arXiv:2311.10053 (v1), https://arxiv.org/abs/2311.10053v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_10053/README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2311_10053.Algorithm
public import Papers.arxiv_2311_10053.Convergence
public import Papers.arxiv_2311_10053.Existence

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lyapunov Damping for Convex Optimization: Coercive Pipeline and Benchmark Potentials

End-to-end coercivity bridges and concrete Hilbert-space, 2D Euclidean, and 1D benchmark
instantiations for Severin Maier, Camille Castera, and Peter Ochs, *Near-optimal Closed-loop Method
via Lyapunov Damping for Convex Optimization* (`arXiv:2311.10053v1`).

## Main declarations

* `Papers.arxiv_2311_10053.bdd_sublevels_of_tendsto_cobounded_atTop`,
  `Papers.arxiv_2311_10053.IsLDSolution.isBounded_of_bdd_sublevels`,
  `Papers.arxiv_2311_10053.IsLDSolution.isBounded_of_coercive`,
  `Papers.arxiv_2311_10053.IsLDSolution.exists_ne_init_of_notMem_argminSet`,
  `Papers.arxiv_2311_10053.ldTrajectory_fastrate_of_coercive`,
  `Papers.arxiv_2311_10053.isBounded_range_lydiaIter_of_coercive`,
  `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero_of_coercive`: bounded-sublevel and
  coercive
  trajectory boundedness, non-constancy, and end-to-end `(LD)` and `LYDIA` convergence.
* `Papers.arxiv_2311_10053.halfDistSq`,
  `Papers.arxiv_2311_10053.isSmoothConvexLowerBounded_halfDistSq`,
  `Papers.arxiv_2311_10053.gradient_halfDistSq`,
  `Papers.arxiv_2311_10053.lipschitzWith_gradient_halfDistSq`,
  `Papers.arxiv_2311_10053.argminSet_halfDistSq`, `Papers.arxiv_2311_10053.fStar_halfDistSq`,
  `Papers.arxiv_2311_10053.tendsto_halfDistSq_cobounded_atTop`,
  `Papers.arxiv_2311_10053.not_finiteDimensional_lp2_nat`,
  `Papers.arxiv_2311_10053.lp2_halfDistSq_joint_witness`: Hilbert quadratic and
  infinite-dimensional `ℓ²(ℕ)`
  joint witness.
* `Papers.arxiv_2311_10053.anisoQuartic2D`,
  `Papers.arxiv_2311_10053.isSmoothConvexLowerBounded_anisoQuartic2D`,
  `Papers.arxiv_2311_10053.argminSet_anisoQuartic2D`,
  `Papers.arxiv_2311_10053.fStar_anisoQuartic2D`,
  `Papers.arxiv_2311_10053.tendsto_anisoQuartic2D_cobounded_atTop`,
  `Papers.arxiv_2311_10053.not_exists_strongConvexOn_anisoQuartic2D`,
  `Papers.arxiv_2311_10053.not_exists_lipschitzWith_gradient_anisoQuartic2D`,
  `Papers.arxiv_2311_10053.anisoQuartic2D_ldTrajectory_witness`: non-strongly-convex,
  non-globally-smooth 2D
  anisotropic quartic benchmark.
* `Papers.arxiv_2311_10053.flatPoly`,
  `Papers.arxiv_2311_10053.isSmoothConvexLowerBounded_flatPoly`,
  `Papers.arxiv_2311_10053.argminSet_flatPoly`, `Papers.arxiv_2311_10053.fStar_flatPoly`,
  `Papers.arxiv_2311_10053.tendsto_flatPoly_cobounded_atTop`,
  `Papers.arxiv_2311_10053.flatPoly_ldTrajectory_witness`,
  `Papers.arxiv_2311_10053.unevenPot`, `Papers.arxiv_2311_10053.unevenPot_neg_two_ne`,
  `Papers.arxiv_2311_10053.isSmoothConvexLowerBounded_unevenPot`,
  `Papers.arxiv_2311_10053.not_contDiff_two_unevenPot`,
  `Papers.arxiv_2311_10053.argminSet_unevenPot`, `Papers.arxiv_2311_10053.fStar_unevenPot`,
  `Papers.arxiv_2311_10053.tendsto_unevenPot_cobounded_atTop`,
  `Papers.arxiv_2311_10053.unevenPot_ldTrajectory_witness`,
  `Papers.arxiv_2311_10053.deadzoneQuad`,
  `Papers.arxiv_2311_10053.isSmoothConvexLowerBounded_deadzoneQuad`,
  `Papers.arxiv_2311_10053.argminSet_deadzoneQuad`,
  `Papers.arxiv_2311_10053.nonSingleton_argminSet_deadzoneQuad`,
  `Papers.arxiv_2311_10053.fStar_deadzoneQuad`,
  `Papers.arxiv_2311_10053.norm_gradient_deadzoneQuad_sub_le`,
  `Papers.arxiv_2311_10053.tendsto_deadzoneQuad_cobounded_atTop`,
  `Papers.arxiv_2311_10053.deadzoneQuad_joint_witness`,
  `Papers.arxiv_2311_10053.not_convexOn_rawContMin_and_argminSet_eq`,
  `Papers.arxiv_2311_10053.not_convexOn_nonKL`:
  1D benchmarks (`x ^ 24`, non-even `C¹ \ C²` piecewise power, continuum-minimizer deadzone, and
  counterexamples for the literal Section 5.2 $f_{\mathrm{contmin}}$ and
  $f_{\mathrm{non\text{-}KL}}$ formulas).

## Source correspondence

Read against `arxiv.tex` (`arXiv:2311.10053v1`):

* Section 1, Figure 1 (`\label{fig::NAGwithoffset}`, `line 168`):
  `Papers.arxiv_2311_10053.anisoQuartic2D`,
  `Papers.arxiv_2311_10053.anisoQuartic2D_ldTrajectory_witness`.
* Section 4.2 Remark (`line 334`) with `\label{thm::existence}`, and `\label{thm::LYDIAconv}`:
  `Papers.arxiv_2311_10053.bdd_sublevels_of_tendsto_cobounded_atTop`,
  `Papers.arxiv_2311_10053.IsLDSolution.isBounded_of_bdd_sublevels`,
  `Papers.arxiv_2311_10053.IsLDSolution.isBounded_of_coercive`,
  `Papers.arxiv_2311_10053.IsLDSolution.exists_ne_init_of_notMem_argminSet`,
  `Papers.arxiv_2311_10053.ldTrajectory_fastrate_of_coercive`,
  `Papers.arxiv_2311_10053.isBounded_range_lydiaIter_of_coercive`,
  `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero_of_coercive`,
  `Papers.arxiv_2311_10053.halfDistSq`,
  `Papers.arxiv_2311_10053.lp2_halfDistSq_joint_witness`.
* Section 5.2 (`lines 747–775`): `Papers.arxiv_2311_10053.flatPoly`,
  `Papers.arxiv_2311_10053.unevenPot`,
  `Papers.arxiv_2311_10053.deadzoneQuad`,
  `Papers.arxiv_2311_10053.not_convexOn_rawContMin_and_argminSet_eq`,
  `Papers.arxiv_2311_10053.not_convexOn_nonKL`.

## Formalization Notes

* In Section 5.2 (`line 760`), $f_{\mathrm{contmin}}(x)$ prints $x < \varepsilon$ rather than
  $x < -\varepsilon$; for $\varepsilon > 0$ we disprove global convexity and
  $[-\varepsilon, \varepsilon]$ minimality of the literal expression in
  `not_convexOn_rawContMin_and_argminSet_eq` and formalize the repaired `(max (|x| - ε) 0) ^ 2` as
  `deadzoneQuad` (matching `line 771`).
* The Section 5.2 display $f_{\mathrm{non\text{-}KL}}(x) = \exp(-1/x^2)$ (`line 750`) is only
  locally convex near `0`, not globally convex on `ℝ` (`not_convexOn_nonKL`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped Asymptotics ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2311_10053

/-! ### Coercivity, bounded sublevels, and end-to-end `(LD)` / `LYDIA` pipelines -/
section CoerciveSublevels

/-- Every sublevel set `{x : H | f x ≤ c}` of a coercive function `f : H → ℝ` is bounded. -/
theorem bdd_sublevels_of_tendsto_cobounded_atTop {H : Type*} [Bornology H] {f : H → ℝ}
    (hcoerc : Tendsto f (Bornology.cobounded H) atTop) (c : ℝ) :
    Bornology.IsBounded {x : H | f x ≤ c} := by
  rw [Bornology.isBounded_def]
  filter_upwards [hcoerc.eventually (eventually_gt_atTop c)] with _ hx using not_le_of_gt hx

end CoerciveSublevels
section CoerciveODEPipeline

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma locallyLipschitz_gradient_of_contDiff_two {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    LocallyLipschitz (gradient f) :=
  ((InnerProductSpace.toDual ℝ H).symm.contDiff.comp
    (hf.fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ 2))).locallyLipschitz

namespace IsLDSolution

/-- Any `LD` trajectory of a `C¹` objective `f : H → ℝ` with bounded sublevel sets has bounded
forward image `x '' Set.Ici t₀`. -/
theorem isBounded_of_bdd_sublevels {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hc1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hsub : ∀ c : ℝ, Bornology.IsBounded {y : H | f y ≤ c}) :
    Bornology.IsBounded (x '' Set.Ici t₀) :=
  (hsub (fStar f + ldEnergy f t₀ x t₀)).subset <| by
    rintro _ ⟨t, ht, rfl⟩
    change f (x t) ≤ fStar f + ldEnergy f t₀ x t₀
    linarith [sub_fStar_le_ldEnergy (f := f) (t₀ := t₀) (x := x) (t := t),
      hx.ldEnergy_le_init hc1 ht]

/-- Any `LD` trajectory of a `C¹` coercive objective `f : H → ℝ` has bounded forward image
`x '' Set.Ici t₀`. -/
theorem isBounded_of_coercive {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hc1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hcoerc : Tendsto f (Bornology.cobounded H) atTop) :
    Bornology.IsBounded (x '' Set.Ici t₀) :=
  hx.isBounded_of_bdd_sublevels hc1 (bdd_sublevels_of_tendsto_cobounded_atTop hcoerc)

/-- Along any `LD` trajectory of a `C¹` convex objective `f : H → ℝ`, if `x₀ ∉ argminSet f` or
`v₀ ≠ 0`, then `x` is non-constant on `Set.Ici t₀`. -/
theorem exists_ne_init_of_notMem_argminSet {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hinit : x₀ ∉ argminSet f ∨ v₀ ≠ 0) :
    ∃ t ∈ Set.Ici t₀, x t ≠ x₀ := by
  by_contra hconst; push Not at hconst
  have heq_ici : Set.EqOn x (fun _ ↦ x₀) (Set.Ici t₀) := fun t ht ↦ hconst t ht
  have hv₀ : v₀ = 0 := by
    rw [← hx.derivWithin_init, derivWithin_congr heq_ici (heq_ici self_mem_Ici)]
    exact (hasDerivWithinAt_const t₀ (Set.Ici t₀) x₀).derivWithin
      (uniqueDiffOn_Ici t₀ t₀ self_mem_Ici)
  have hdx_ev : deriv x =ᶠ[𝓝 (t₀ + 1)] fun _ ↦ (0 : H) := by
    filter_upwards [Ioi_mem_nhds (lt_add_one t₀)] with s hs
    rw [(Filter.eventuallyEq_of_mem (Ici_mem_nhds hs) heq_ici).deriv_eq, deriv_const]
  have hode := hx.ode_eq (lt_add_one t₀)
  rw [hdx_ev.deriv_eq, deriv_const, hdx_ev.self_of_nhds, hconst (t₀ + 1) (lt_add_one t₀).le,
    smul_zero, add_zero, zero_add] at hode
  exact hinit.elim
    (fun hnot ↦ hnot ((mem_argminSet_iff_gradient_eq_zero hconv
      (hc1.differentiable one_ne_zero)).mpr hode))
    (fun hne ↦ hne hv₀)

end IsLDSolution

/-- **End-to-end coercive `(LD)` convergence theorem**: for any smooth convex lower-bounded
coercive objective `f : H → ℝ` with `(argminSet f).Nonempty`, `ldTrajectory f t₀ x₀ v₀` is the
unique global `(LD)` solution on `[t₀, +∞)`, satisfies `IsBoundedMinSolution`, drives `ldEnergy` to
`0` and `f (x t) - fStar f` at rate `o(1 / t ^ (2 - δ))` for every `δ > 0`, and whenever
`x₀ ∉ argminSet f ∨ v₀ ≠ 0` its damping `√(ldEnergy)` cannot decay as `o(1 / t ^ α)` for `α > 1`. -/
theorem ldTrajectory_fastrate_of_coercive {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f)
    (hmin : (argminSet f).Nonempty) (hcoerc : Tendsto f (Bornology.cobounded H) atTop)
    (t₀ : ℝ) (x₀ v₀ : H) :
    let x := ldTrajectory f t₀ x₀ v₀
    IsLDSolution f t₀ x₀ v₀ x ∧
      (∀ y : ℝ → H, IsLDSolution f t₀ x₀ v₀ y → Set.EqOn y x (Set.Ici t₀)) ∧
      IsBoundedMinSolution f t₀ x ∧
      Tendsto (ldEnergy f t₀ x) atTop (𝓝 0) ∧
      (∀ δ > (0 : ℝ), (fun t ↦ f (x t) - fStar f) =o[atTop] fun t ↦ 1 / t ^ (2 - δ)) ∧
      ((x₀ ∉ argminSet f ∨ v₀ ≠ 0) →
        ¬ ∃ α > (1 : ℝ),
          (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) =o[atTop] fun t ↦ 1 / t ^ α) := by
  dsimp only
  have hx := isLDSolution_ldTrajectory hf t₀ x₀ v₀
  have hbdd_x := hx.isBounded_of_coercive hf.contDiff hcoerc
  have hsol : IsBoundedMinSolution f t₀ _ := isBoundedMinSolution_iff.mpr ⟨hmin, hbdd_x⟩
  exact ⟨hx, fun _ hy ↦ eqOn_ldTrajectory hf hy, hsol, (hx.tendsto_ldEnergy_zero hf hsol).1,
    fun _ hδ ↦ hx.sub_fStar_isLittleO_rpow_two_sub hf.convexOn hf.contDiff hmin hbdd_x hδ,
    fun hinit ↦ hx.not_exists_sqrt_ldEnergy_isLittleO_of_gt_one_of_smooth hf hbdd_x
      (hx.exists_ne_init_of_notMem_argminSet hf.convexOn hf.contDiff hinit)⟩

/-- Under `0 < s ≤ 1 / L` and coercivity `Tendsto f (Bornology.cobounded H) atTop`, the `LYDIA`
iterate sequence `lydiaIter f s x₀ xPrev` is metrically bounded on any real Hilbert space `H`. -/
theorem isBounded_range_lydiaIter_of_coercive {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hcoerc : Tendsto f (Bornology.cobounded H) atTop) (x₀ xPrev : H) :
    Bornology.IsBounded (Set.range (lydiaIter f s x₀ xPrev)) :=
  (bdd_sublevels_of_tendsto_cobounded_atTop hcoerc
    (fStar f + lydiaEnergy f s x₀ xPrev 0)).subset <| by
    rintro _ ⟨k, rfl⟩
    have hgap : f (lydiaIter f s x₀ xPrev k) - fStar f ≤ lydiaEnergy f s x₀ xPrev k := by
      rw [lydiaEnergy_def]; exact sub_fStar_le_discreteLDEnergy
    change f (lydiaIter f s x₀ xPrev k) ≤ fStar f + lydiaEnergy f s x₀ xPrev 0
    linarith [lydiaEnergy_le_init hconv hc1 hL hlip hs_pos hs_le x₀ xPrev k]

end CoerciveODEPipeline
section CoerciveFiniteDimensionalLydia

/-- In finite dimension, any coercive `C¹` convex lower-bounded objective `f : H → ℝ` with
`L`-Lipschitz gradient (`0 < L`) and `0 < s ≤ 1 / L` satisfies `f (lydiaIter f s x₀ xPrev k) →
fStar f` and `lydiaEnergy f s x₀ xPrev k → 0` for arbitrary `x₀, xPrev : H`. -/
theorem lydia_tendsto_fStar_and_energy_zero_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hcoerc : Tendsto f (Bornology.cobounded H) atTop) (x₀ xPrev : H) :
    Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 (fStar f)) ∧
      Tendsto (lydiaEnergy f s x₀ xPrev) atTop (𝓝 0) :=
  lydia_tendsto_fStar_and_energy_zero_of_isBounded hconv hc1 hbdd hL hlip hs_pos hs_le
    (isBounded_range_lydiaIter_of_coercive hconv hc1 hL hlip hs_pos hs_le hcoerc x₀ xPrev)

end CoerciveFiniteDimensionalLydia

/-! ### Shifted squared-distance potential and infinite-dimensional `ℓ²(ℕ)` witness -/
section HalfDistSqNormed

variable {H : Type*} [NormedAddCommGroup H]

/-- Shifted quadratic potential `(1 / 2) * ‖x - z‖ ^ 2` centered at `z : H`. -/
noncomputable def halfDistSq (z x : H) : ℝ := (1 / 2) * ‖x - z‖ ^ 2

/-- Defining formula for `Papers.arxiv_2311_10053.halfDistSq`. -/
theorem halfDistSq_def (z x : H) : halfDistSq z x = (1 / 2) * ‖x - z‖ ^ 2 := rfl

@[simp, grind =]
theorem halfDistSq_apply (z x : H) : halfDistSq z x = (1 / 2) * ‖x - z‖ ^ 2 := rfl

/-- Coercivity `halfDistSq z x → +∞` along `Bornology.cobounded H` on any normed group `H`. -/
theorem tendsto_halfDistSq_cobounded_atTop (z : H) :
    Tendsto (halfDistSq z) (Bornology.cobounded H) atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x z)
      (tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds))).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)

end HalfDistSqNormed
section HalfDistSqHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise `HasGradientAt` identity `HasGradientAt (halfDistSq z) (x - z) x` on a real Hilbert
space. -/
theorem hasGradientAt_halfDistSq (z x : H) : HasGradientAt (halfDistSq z) (x - z) x := by
  have hd_sq : HasFDerivAt (fun y : H ↦ (2 : ℝ)⁻¹ • ‖y - z‖ ^ 2)
      ((2 : ℝ)⁻¹ • ((2 • innerSL ℝ (x - z)).comp (ContinuousLinearMap.id ℝ H))) x :=
    (((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const z)).const_smul (2 : ℝ)⁻¹
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    ((hd_sq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul])).congr_fderiv
      ?_)
  ext v; simp [nsmul_eq_mul]

/-- Explicit gradient `gradient (halfDistSq z) x = x - z` on any real Hilbert space. -/
@[simp, grind =]
theorem gradient_halfDistSq (z x : H) : gradient (halfDistSq z) x = x - z :=
  (hasGradientAt_halfDistSq z x).gradient

/-- Global `1`-Lipschitz continuity of `gradient (halfDistSq z)` on any real Hilbert space. -/
theorem lipschitzWith_gradient_halfDistSq (z : H) : LipschitzWith 1 (gradient (halfDistSq z)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simp [dist_eq_norm]

/-- Strong convexity with modulus `1` of `halfDistSq z` on any real Hilbert space. -/
theorem strongConvexOn_halfDistSq (z : H) : StrongConvexOn Set.univ 1 (halfDistSq z) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_halfDistSq z x)]
  intro _ _ _ _; rw [sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq, one_mul]

/-- Standing assumption `IsSmoothConvexLowerBounded (halfDistSq z)` on any real Hilbert space. -/
theorem isSmoothConvexLowerBounded_halfDistSq (z : H) :
    IsSmoothConvexLowerBounded (halfDistSq z) := by
  rw [isSmoothConvexLowerBounded_iff]
  have hc1 : ContDiff ℝ 1 (halfDistSq z) := by
    rw [show halfDistSq z = fun x : H ↦ (1 / 2 : ℝ) * ⟪x - z, x - z⟫_ℝ from
      funext fun x ↦ by rw [halfDistSq_def, real_inner_self_eq_norm_sq]]
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))
  refine ⟨((strongConvexOn_halfDistSq z).strictConvexOn zero_lt_one).convexOn, hc1,
    (lipschitzWith_gradient_halfDistSq z).locallyLipschitz, ⟨0, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; rw [halfDistSq_apply]; positivity

/-- The global minimizer set of `halfDistSq z` is `{z}`. -/
@[simp]
theorem argminSet_halfDistSq (z : H) : argminSet (halfDistSq z) = {z} := by
  ext x
  rw [mem_argminSet_iff_gradient_eq_zero (isSmoothConvexLowerBounded_halfDistSq z).convexOn
      (isSmoothConvexLowerBounded_halfDistSq z).differentiable,
    gradient_halfDistSq, Set.mem_singleton_iff, sub_eq_zero]

/-- The optimal value `fStar (halfDistSq z)` equals `0`. -/
@[simp]
theorem fStar_halfDistSq (z : H) : fStar (halfDistSq z) = 0 := by
  rw [fStar_eq_of_mem_argminSet (by simp : z ∈ argminSet (halfDistSq z))]; simp

end HalfDistSqHilbert
section InfiniteDimensionalLp2Witness

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` (`ℓ²(ℕ)`) is infinite-dimensional. -/
theorem not_finiteDimensional_lp2_nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_sep : ∀ {i j : ℕ}, i ≠ j → (1 : ℝ) ≤ ‖e i - e j‖ := fun {i j} hij ↦ by
    have hinn : ⟪e i, e j⟫_ℝ = 0 := by
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]
    have hsq : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hinn]; simp [e, lp.norm_single]; norm_num
    nlinarith [norm_nonneg (e i - e j)]
  obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).tendsto_subseq (x := e) fun n ↦ by
      simp [e, Metric.mem_closedBall, dist_zero_right, lp.norm_single]
  have hdist_zero : Tendsto (fun k ↦ ‖e (φ k) - e (φ (k + 1))‖) atTop (𝓝 0) := by
    simpa using (hφ_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr hφ_lim)).norm
  obtain ⟨k, hk⟩ := (hdist_zero.eventually (Iio_mem_nhds zero_lt_one)).exists
  linarith [he_sep (hφ_mono (lt_add_one k)).ne, Set.mem_Iio.mp hk]

/-- **Joint infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`**: at `z = 0`,
`x₀ = lp.single 2 0 (1 : ℝ)`, `v₀ = 0`, `t₀ = 0`, and `s = 1 / 2`, the Hilbert space is
infinite-dimensional, `x₀ ≠ 0`, `ldTrajectory` is the unique global `(LD)` trajectory, bounded,
non-constant, achieving `o(1 / t ^ (2 - δ))` function-value decay for every `δ > 0` with damping no
faster than `1 / t`, and `LYDIA` simultaneously has non-increasing energy, convergent objective
values, vanishing step and gradient norms, and bounded iterates. -/
theorem lp2_halfDistSq_joint_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let f : H → ℝ := halfDistSq 0
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    let x := ldTrajectory f 0 x₀ 0
    ¬ FiniteDimensional ℝ H ∧ x₀ ≠ 0 ∧ IsLDSolution f 0 x₀ 0 x ∧
      (∀ y : ℝ → H, IsLDSolution f 0 x₀ 0 y → Set.EqOn y x (Set.Ici 0)) ∧
      IsBoundedMinSolution f 0 x ∧ (∃ t ∈ Set.Ici (0 : ℝ), x t ≠ x₀) ∧
      Tendsto (ldEnergy f 0 x) atTop (𝓝 0) ∧
      (∀ δ > (0 : ℝ), (fun t ↦ f (x t) - fStar f) =o[atTop] fun t ↦ 1 / t ^ (2 - δ)) ∧
      (¬ ∃ α > (1 : ℝ),
        (fun t ↦ Real.sqrt (ldEnergy f 0 x t)) =o[atTop] fun t ↦ 1 / t ^ α) ∧
      (Antitone (lydiaEnergy f (1 / 2) x₀ x₀) ∧
        ((∃ fLim : ℝ, Tendsto (fun k ↦ f (lydiaIter f (1 / 2) x₀ x₀ k)) atTop (𝓝 fLim)) ∧
          Tendsto (fun k ↦ ‖lydiaIter f (1 / 2) x₀ x₀ k - lydiaPrev f (1 / 2) x₀ x₀ k‖)
            atTop (𝓝 0)) ∧
        Tendsto (fun k ↦ ‖gradient f (lydiaIter f (1 / 2) x₀ x₀ k)‖) atTop (𝓝 0)) ∧
      Bornology.IsBounded (Set.range (lydiaIter f (1 / 2) x₀ x₀)) := by
  dsimp only
  set f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := halfDistSq 0
  set x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hf : IsSmoothConvexLowerBounded f := isSmoothConvexLowerBounded_halfDistSq 0
  have hcoerc := tendsto_halfDistSq_cobounded_atTop (0 : lp (fun _ : ℕ ↦ ℝ) 2)
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖x₀‖ = 1 := by simp [x₀, lp.norm_single]
    rw [h0, norm_zero] at hn; norm_num at hn
  have hx₀_notMem : x₀ ∉ argminSet f := by simp [f, hx₀_ne]
  obtain ⟨hx, huniq, hsol, hE0, hrate, hbar⟩ :=
    ldTrajectory_fastrate_of_coercive hf ⟨0, by simp [f]⟩ hcoerc 0 x₀ 0
  have hlip1 : ∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, ‖gradient f u - gradient f v‖ ≤ 1 * ‖u - v‖ :=
    fun u v ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one] using
        (lipschitzWith_gradient_halfDistSq (0 : lp (fun _ : ℕ ↦ ℝ) 2)).dist_le_mul u v
  exact ⟨not_finiteDimensional_lp2_nat, hx₀_ne, hx, huniq, hsol,
    hx.exists_ne_init_of_notMem_argminSet hf.convexOn hf.contDiff (Or.inl hx₀_notMem),
    hE0, hrate, hbar (Or.inl hx₀_notMem),
    lydia_convergence hf.convexOn hf.contDiff hf.bddBelow zero_lt_one hlip1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 1) x₀ x₀,
    isBounded_range_lydiaIter_of_coercive hf.convexOn hf.contDiff zero_lt_one hlip1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 1) hcoerc x₀ x₀⟩

end InfiniteDimensionalLp2Witness

/-! ### 2D non-strongly-convex anisotropic quartic on `EuclideanSpace ℝ (Fin 2)` -/
section AnisotropicQuartic2D

/-- Anisotropic 2D quartic objective `(x 0) ^ 4 + (1 / 10) * (x 1) ^ 4` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def anisoQuartic2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 4 + (1 / 10) * (x 1) ^ 4

/-- Defining formula for `Papers.arxiv_2311_10053.anisoQuartic2D`. -/
theorem anisoQuartic2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuartic2D x = (x 0) ^ 4 + (1 / 10) * (x 1) ^ 4 := rfl

@[simp, grind =]
theorem anisoQuartic2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuartic2D x = (x 0) ^ 4 + (1 / 10) * (x 1) ^ 4 := rfl

private lemma hasGradientAt_anisoQuartic2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisoQuartic2D
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 4 * (x 0) ^ 3 else (2 / 5) * (x 1) ^ 3) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd_pow : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * r ^ 3) r := fun r ↦ by
    simpa using hasDerivAt_pow 4 r
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4)
      ((4 * (x 0) ^ 3) • p0) x := by
    refine ((hd_pow (x 0)).hasFDerivAt.comp x p0.hasFDerivAt).congr_fderiv ?_
    ext v; simp [p0]; ring
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * (y 1) ^ 4)
      (((2 / 5 : ℝ) * (x 1) ^ 3) • p1) x := by
    refine (((hd_pow (x 1)).const_mul (1 / 10 : ℝ)).hasFDerivAt.comp x
      p1.hasFDerivAt).congr_fderiv ?_
    ext v; simp [p1]; ring
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hd0.add hd1).congr_fderiv ?_)
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, p0, p1]; ring

private lemma strictConvexOn_pow_four : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4) := by
  refine (strictConvexOn_iff_strictMono_deriv
    (fun x ↦ by simpa using hasDerivAt_pow 4 x)).mpr fun a b hab ↦ ?_
  exact mul_lt_mul_of_pos_left ((Odd.strictMono_pow (by decide : Odd 3)) hab) (by norm_num)

private lemma not_exists_strongConvexOn_pow_four :
    ¬ ∃ m > 0, StrongConvexOn Set.univ m (fun x : ℝ ↦ x ^ 4) := by
  rintro ⟨m, hm, hsc⟩
  have hmono := (strongConvexOn_iff_monotoneOn_deriv_sub convex_univ
    (fun x _ ↦ by simpa using hasDerivAt_pow 4 x)).mp hsc
  let t : ℝ := min 1 (m / 8)
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_m : t ≤ m / 8 := min_le_right _ _
  have h0t := hmono (Set.mem_univ 0) (Set.mem_univ t) ht_pos.le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self] at h0t
  nlinarith [sq_nonneg t]

private lemma not_exists_lipschitzWith_four_mul_cube :
    ¬ ∃ L : ℝ≥0, LipschitzWith L (fun x : ℝ ↦ (4 : ℝ) * x ^ 3) := by
  rintro ⟨L, hL⟩
  let s : ℝ := (L : ℝ) + 1
  have h := hL.dist_le_mul s 0
  have hs_pos : 0 < s := by positivity
  rw [Real.dist_eq, Real.dist_eq] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    abs_of_pos hs_pos, abs_of_pos (show 0 < 4 * s ^ 3 by positivity)] at h
  have hs_def : s = (L : ℝ) + 1 := rfl
  have hs_ge : 1 ≤ s := by linarith [L.coe_nonneg]
  nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left hs_ge hs_pos.le]

/-- Standing assumption `IsSmoothConvexLowerBounded anisoQuartic2D` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSmoothConvexLowerBounded_anisoQuartic2D :
    IsSmoothConvexLowerBounded anisoQuartic2D := by
  rw [isSmoothConvexLowerBounded_iff]
  have hconv : ConvexOn ℝ Set.univ anisoQuartic2D :=
    (strictConvexOn_pow_four.convexOn.comp_linearMap (EuclideanSpace.projₗ 0)).add
      ((strictConvexOn_pow_four.convexOn.comp_linearMap (EuclideanSpace.projₗ 1)).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 10))
  have hc_top : ContDiff ℝ ⊤ anisoQuartic2D :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 4).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 4)))
  refine ⟨hconv, hc_top.of_le le_top,
    locallyLipschitz_gradient_of_contDiff_two (hc_top.of_le le_top), ⟨0, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; rw [anisoQuartic2D_apply]; positivity

/-- The global minimizer set of `anisoQuartic2D` is `{0}`. -/
@[simp]
theorem argminSet_anisoQuartic2D : argminSet anisoQuartic2D = {0} := by
  ext x
  rw [mem_argminSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · have h0 : anisoQuartic2D x ≤ 0 := by simpa using hx 0
    rw [anisoQuartic2D_apply] at h0
    have hx0_nn : 0 ≤ (x 0) ^ 4 := by positivity
    have hx1_nn : 0 ≤ (1 / 10 : ℝ) * (x 1) ^ 4 := by positivity
    have hx0 : x 0 = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith)
    have hx1 : x 1 = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith)
    ext i; fin_cases i <;> simp [hx0, hx1]
  · subst hx
    have hnn : 0 ≤ (y 0) ^ 4 + (1 / 10 : ℝ) * (y 1) ^ 4 := by positivity
    simpa [anisoQuartic2D_apply] using hnn

/-- The optimal value `fStar anisoQuartic2D` equals `0`. -/
@[simp]
theorem fStar_anisoQuartic2D : fStar anisoQuartic2D = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ argminSet anisoQuartic2D := by simp
  rw [fStar_eq_of_mem_argminSet h0]; simp

/-- Coercivity `anisoQuartic2D x → +∞` along `Bornology.cobounded (EuclideanSpace ℝ (Fin 2))`. -/
theorem tendsto_anisoQuartic2D_cobounded_atTop :
    Tendsto anisoQuartic2D (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) atTop := by
  refine tendsto_atTop_mono (fun x : EuclideanSpace ℝ (Fin 2) ↦ ?_) <|
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_norm_cobounded_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 20)
  have hnsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  dsimp only [Function.comp_def]
  rw [show ‖x‖ ^ 4 = ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 by rw [← hnsq]; ring, anisoQuartic2D_apply]
  nlinarith [sq_nonneg ((x 0) ^ 2 - (x 1) ^ 2), sq_nonneg (x 0)]

/-- `anisoQuartic2D` is not globally `m`-strongly convex on `EuclideanSpace ℝ (Fin 2)` (`m > 0`). -/
theorem not_exists_strongConvexOn_anisoQuartic2D :
    ¬ ∃ m > 0, StrongConvexOn Set.univ m anisoQuartic2D := by
  rintro ⟨m, hm, hsc⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0
  have he_comb : ∀ a b s t : ℝ, a • e s + b • e t = e (a * s + b * t) := fun a b s t ↦ by
    ext i; fin_cases i <;> simp [e]
  have he_norm : ∀ s t : ℝ, ‖e s - e t‖ = ‖s - t‖ := fun s t ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, e])
  refine not_exists_strongConvexOn_pow_four ⟨m, hm, convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  simpa [he_comb, he_norm, e, smul_eq_mul] using
    hsc.2 (Set.mem_univ (e s)) (Set.mem_univ (e t)) ha hb hab

/-- `gradient anisoQuartic2D` is not globally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_lipschitzWith_gradient_anisoQuartic2D :
    ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient anisoQuartic2D) := by
  rintro ⟨L, hL⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0
  have hgrad_e : ∀ r : ℝ, gradient anisoQuartic2D (e r) 0 = 4 * r ^ 3 := fun r ↦ by
    rw [(hasGradientAt_anisoQuartic2D (e r)).gradient]; simp [e]
  have he_norm : ∀ s t : ℝ, ‖e s - e t‖ = ‖s - t‖ := fun s t ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, e])
  refine not_exists_lipschitzWith_four_mul_cube
    ⟨L, lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_⟩
  have hcoord : ‖(4 : ℝ) * s ^ 3 - 4 * t ^ 3‖ ≤
      ‖gradient anisoQuartic2D (e s) - gradient anisoQuartic2D (e t)‖ := by
    simpa only [PiLp.sub_apply, hgrad_e] using
      PiLp.norm_apply_le (gradient anisoQuartic2D (e s) - gradient anisoQuartic2D (e t)) 0
  have hdist : ‖gradient anisoQuartic2D (e s) - gradient anisoQuartic2D (e t)‖ ≤
      (L : ℝ) * ‖s - t‖ := by
    simpa only [dist_eq_norm, he_norm] using hL.dist_le_mul (e s) (e t)
  simpa only [dist_eq_norm] using hcoord.trans hdist

/-- **End-to-end `(LD)` instantiation on `anisoQuartic2D`** starting at
`x₀ = EuclideanSpace.single 0 (1 : ℝ)` and `v₀ = 0` for any initial time `t₀ : ℝ`. -/
theorem anisoQuartic2D_ldTrajectory_witness (t₀ : ℝ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let x := ldTrajectory anisoQuartic2D t₀ x₀ 0
    x₀ ≠ 0 ∧ IsLDSolution anisoQuartic2D t₀ x₀ 0 x ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsLDSolution anisoQuartic2D t₀ x₀ 0 y → Set.EqOn y x (Set.Ici t₀)) ∧
      IsBoundedMinSolution anisoQuartic2D t₀ x ∧ (∃ t ∈ Set.Ici t₀, x t ≠ x₀) ∧
      Tendsto (ldEnergy anisoQuartic2D t₀ x) atTop (𝓝 0) ∧
      (∀ δ > (0 : ℝ),
        (fun t ↦ anisoQuartic2D (x t) - fStar anisoQuartic2D) =o[atTop]
          fun t ↦ 1 / t ^ (2 - δ)) ∧
      ¬ ∃ α > (1 : ℝ),
        (fun t ↦ Real.sqrt (ldEnergy anisoQuartic2D t₀ x t)) =o[atTop] fun t ↦ 1 / t ^ α := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hf := isSmoothConvexLowerBounded_anisoQuartic2D
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h1 : x₀ 0 = 1 := by simp [x₀]
    rw [h0] at h1; simp at h1
  have hx₀_notMem : x₀ ∉ argminSet anisoQuartic2D := by simp [hx₀_ne]
  obtain ⟨hx, huniq, hsol, hE0, hrate, hbar⟩ :=
    ldTrajectory_fastrate_of_coercive hf ⟨0, by simp⟩ tendsto_anisoQuartic2D_cobounded_atTop
      t₀ x₀ 0
  exact ⟨hx₀_ne, hx, huniq, hsol,
    hx.exists_ne_init_of_notMem_argminSet hf.convexOn hf.contDiff (Or.inl hx₀_notMem),
    hE0, hrate, hbar (Or.inl hx₀_notMem)⟩

end AnisotropicQuartic2D

/-! ### Concrete 1D benchmark potentials (`flatPoly`, `unevenPot`, `deadzoneQuad`) -/
section FlatPoly1D

/-- Flat 1D polynomial benchmark `flatPoly x = x ^ 24`. -/
def flatPoly (x : ℝ) : ℝ := x ^ 24

/-- Defining formula for `Papers.arxiv_2311_10053.flatPoly`. -/
theorem flatPoly_def (x : ℝ) : flatPoly x = x ^ 24 := rfl

@[simp, grind =]
theorem flatPoly_apply (x : ℝ) : flatPoly x = x ^ 24 := rfl

/-- Standing assumption `IsSmoothConvexLowerBounded flatPoly` on `ℝ`. -/
theorem isSmoothConvexLowerBounded_flatPoly : IsSmoothConvexLowerBounded flatPoly := by
  rw [isSmoothConvexLowerBounded_iff]
  have hd : ∀ x : ℝ, HasDerivAt flatPoly (24 * x ^ 23) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 24) (24 * x ^ 23) x := by simpa using hasDerivAt_pow 24 x
    exact hp
  have hconv : ConvexOn ℝ Set.univ flatPoly :=
    ((strictConvexOn_iff_strictMono_deriv hd).mpr fun x y hxy ↦ by
      linarith [Odd.strictMono_pow (n := 23) (by decide) hxy]).convexOn
  have hc_top : ContDiff ℝ ⊤ flatPoly := contDiff_id.pow 24
  refine ⟨hconv, hc_top.of_le le_top,
    locallyLipschitz_gradient_of_contDiff_two (hc_top.of_le le_top), ⟨0, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; exact Even.pow_nonneg ⟨12, by norm_num⟩ x

/-- The global minimizer set of `flatPoly` is `{0}`. -/
@[simp]
theorem argminSet_flatPoly : argminSet flatPoly = {0} := by
  ext x
  rw [mem_argminSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ by subst hx; simpa using Even.pow_nonneg ⟨12, by norm_num⟩ y⟩
  exact (pow_eq_zero_iff (by norm_num : 24 ≠ 0)).mp
    (le_antisymm (by simpa using hx 0) (Even.pow_nonneg ⟨12, by norm_num⟩ x))

/-- The optimal value `fStar flatPoly` equals `0`. -/
@[simp]
theorem fStar_flatPoly : fStar flatPoly = 0 := by
  rw [fStar_eq_of_mem_argminSet (by simp : (0 : ℝ) ∈ argminSet flatPoly)]; simp

/-- Coercivity `flatPoly x → +∞` along `Bornology.cobounded ℝ`. -/
theorem tendsto_flatPoly_cobounded_atTop : Tendsto flatPoly (Bornology.cobounded ℝ) atTop :=
  ((tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp tendsto_norm_cobounded_atTop).congr fun x ↦ by
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, Even.pow_abs ⟨12, by norm_num⟩, flatPoly_apply]

/-- End-to-end `(LD)` instantiation on `flatPoly` from `x₀ = 1`, `v₀ = 0` for any `t₀ : ℝ`. -/
theorem flatPoly_ldTrajectory_witness (t₀ : ℝ) :
    let x := ldTrajectory flatPoly t₀ 1 0
    IsLDSolution flatPoly t₀ 1 0 x ∧
      (∀ y : ℝ → ℝ, IsLDSolution flatPoly t₀ 1 0 y → Set.EqOn y x (Set.Ici t₀)) ∧
      IsBoundedMinSolution flatPoly t₀ x ∧ (∃ t ∈ Set.Ici t₀, x t ≠ 1) ∧
      Tendsto (ldEnergy flatPoly t₀ x) atTop (𝓝 0) ∧
      (∀ δ > (0 : ℝ),
        (fun t ↦ flatPoly (x t) - fStar flatPoly) =o[atTop] fun t ↦ 1 / t ^ (2 - δ)) ∧
      ¬ ∃ α > (1 : ℝ),
        (fun t ↦ Real.sqrt (ldEnergy flatPoly t₀ x t)) =o[atTop] fun t ↦ 1 / t ^ α := by
  dsimp only
  have hf := isSmoothConvexLowerBounded_flatPoly
  have hnotMem : (1 : ℝ) ∉ argminSet flatPoly := by simp
  obtain ⟨hx, huniq, hsol, hE0, hrate, hbar⟩ :=
    ldTrajectory_fastrate_of_coercive hf ⟨0, by simp⟩ tendsto_flatPoly_cobounded_atTop t₀ 1 0
  exact ⟨hx, huniq, hsol,
    hx.exists_ne_init_of_notMem_argminSet hf.convexOn hf.contDiff (Or.inl hnotMem),
    hE0, hrate, hbar (Or.inl hnotMem)⟩

end FlatPoly1D

section UnevenPot1D

/-- Non-even `C^{1,1}_loc \ C²` piecewise benchmark `if 0 < x then x ^ 3 else x ^ 2` on `ℝ`. -/
noncomputable def unevenPot (x : ℝ) : ℝ := if 0 < x then x ^ 3 else x ^ 2

/-- Defining formula for `Papers.arxiv_2311_10053.unevenPot`. -/
theorem unevenPot_def (x : ℝ) : unevenPot x = if 0 < x then x ^ 3 else x ^ 2 := rfl

theorem unevenPot_apply (x : ℝ) : unevenPot x = if 0 < x then x ^ 3 else x ^ 2 := rfl

/-- `unevenPot` is not an even function: `unevenPot (-2) ≠ unevenPot 2`. -/
theorem unevenPot_neg_two_ne : unevenPot (-2) ≠ unevenPot 2 := by norm_num [unevenPot_def]

private noncomputable def unevenPotDeriv (x : ℝ) : ℝ := if 0 < x then 3 * x ^ 2 else 2 * x

private lemma unevenPotDeriv_of_nonneg {x : ℝ} (hx : 0 ≤ x) : unevenPotDeriv x = 3 * x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hpos <;> simp [unevenPotDeriv, *]

private lemma unevenPotDeriv_of_nonpos {x : ℝ} (hx : x ≤ 0) : unevenPotDeriv x = 2 * x := by
  simp [unevenPotDeriv, not_lt.mpr hx]

/-- Pointwise derivative `HasDerivAt unevenPot (if 0 < x then 3 * x ^ 2 else 2 * x) x` on `ℝ`. -/
theorem hasDerivAt_unevenPot (x : ℝ) :
    HasDerivAt unevenPot (if 0 < x then 3 * x ^ 2 else 2 * x) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le)]
    refine (by simpa using hasDerivAt_pow 2 x :
      HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy
    rw [unevenPot_def, ite_eq_right (not_lt.mpr (Set.mem_Iio.mp hy).le)]
  · simp only [lt_irrefl, ↓reduceIte, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ ‖y‖) ?_
      (by simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
      self_mem_nhdsWithin] with y hy_ball hy_ne
    have hy_lt1 : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
    have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy_ne
    rw [slope_def_field, unevenPot_def, unevenPot_def, ite_eq_right (not_lt_of_ge le_rfl),
      zero_pow (by norm_num), sub_zero, sub_zero]
    split_ifs with hy_pos
    · rw [show y ^ 3 / y = y ^ 2 by field_simp [hy0], Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg y]
    · rw [show y ^ 2 / y = y by field_simp [hy0]]
  · rw [ite_eq_left hpos]
    refine (by simpa using hasDerivAt_pow 3 x :
      HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy
    rw [unevenPot_def, ite_eq_left (Set.mem_Ioi.mp hy)]

/-- Explicit gradient `gradient unevenPot x = if 0 < x then 3 * x ^ 2 else 2 * x` on `ℝ`. -/
theorem gradient_unevenPot (x : ℝ) :
    gradient unevenPot x = if 0 < x then 3 * x ^ 2 else 2 * x :=
  (hasDerivAt_unevenPot x).hasGradientAt'.gradient

private lemma strictMono_unevenPotDeriv : StrictMono unevenPotDeriv := by
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · rw [unevenPotDeriv_of_nonpos (hab.le.trans hb), unevenPotDeriv_of_nonpos hb]; linarith
  · rcases le_or_gt a 0 with ha | ha
    · rw [unevenPotDeriv_of_nonpos ha, unevenPotDeriv_of_nonneg hb.le]
      linarith [show 0 < 3 * b ^ 2 by positivity]
    · rw [unevenPotDeriv_of_nonneg ha.le, unevenPotDeriv_of_nonneg hb.le]; nlinarith

private lemma locallyLipschitz_unevenPotDeriv : LocallyLipschitz unevenPotDeriv := by
  intro x₀
  let R : ℝ := |x₀| + 1
  let L : ℝ := max (6 * R) 2
  have hstep : ∀ {a b : ℝ}, a ≤ b → b ≤ R →
      0 ≤ unevenPotDeriv b - unevenPotDeriv a ∧
        unevenPotDeriv b - unevenPotDeriv a ≤ L * (b - a) := fun {a b} hab hbR ↦ by
    refine ⟨sub_nonneg.mpr (strictMono_unevenPotDeriv.monotone hab), ?_⟩
    rcases le_or_gt b 0 with hb0 | hb0
    · rw [unevenPotDeriv_of_nonpos hb0, unevenPotDeriv_of_nonpos (hab.trans hb0)]
      nlinarith [le_max_right (6 * R) 2]
    · rcases le_or_gt 0 a with ha0 | ha0
      · rw [unevenPotDeriv_of_nonneg hb0.le, unevenPotDeriv_of_nonneg ha0,
          show 3 * b ^ 2 - 3 * a ^ 2 = 3 * (b + a) * (b - a) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (6 * R) 2]) (sub_nonneg.mpr hab)
      · have hp1 : unevenPotDeriv b - unevenPotDeriv 0 ≤ L * (b - 0) := by
          rw [unevenPotDeriv_of_nonneg hb0.le, unevenPotDeriv_of_nonneg le_rfl]
          nlinarith [le_max_left (6 * R) 2]
        have hp2 : unevenPotDeriv 0 - unevenPotDeriv a ≤ L * (0 - a) := by
          rw [unevenPotDeriv_of_nonpos le_rfl, unevenPotDeriv_of_nonpos ha0.le]
          nlinarith [le_max_right (6 * R) 2]
        linarith
  let K : ℝ≥0 := ⟨L, le_trans zero_le_two (le_max_right _ _)⟩
  refine ⟨K, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ one_pos,
    lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hu hv
  have huR : u ≤ R := by linarith [le_abs_self u, abs_sub_abs_le_abs_sub u x₀]
  have hvR : v ≤ R := by linarith [le_abs_self v, abs_sub_abs_le_abs_sub v x₀]
  rcases le_total u v with huv | hvu
  · obtain ⟨h0, hle⟩ := hstep huv hvR
    rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg h0,
      abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
  · obtain ⟨h0, hle⟩ := hstep hvu huR
    rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hvu)]

/-- Standing assumption `IsSmoothConvexLowerBounded unevenPot` on `ℝ`. -/
theorem isSmoothConvexLowerBounded_unevenPot : IsSmoothConvexLowerBounded unevenPot := by
  rw [isSmoothConvexLowerBounded_iff]
  have hderiv_eq : deriv unevenPot = unevenPotDeriv :=
    funext fun x ↦ (hasDerivAt_unevenPot x).deriv
  have hgrad_eq : gradient unevenPot = unevenPotDeriv := funext gradient_unevenPot
  refine ⟨((strictConvexOn_iff_strictMono_deriv hasDerivAt_unevenPot).mpr
      strictMono_unevenPotDeriv).convexOn,
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_unevenPot x).differentiableAt,
      hderiv_eq ▸ locallyLipschitz_unevenPotDeriv.continuous⟩,
    hgrad_eq ▸ locallyLipschitz_unevenPotDeriv, ⟨0, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; rw [unevenPot_apply]; split_ifs <;> positivity

/-- `unevenPot` is genuinely not `C²` (`¬ ContDiff ℝ 2 unevenPot`). -/
theorem not_contDiff_two_unevenPot : ¬ ContDiff ℝ 2 unevenPot := by
  intro hc2
  obtain ⟨hleft, hright⟩ :=
    hasDerivAt_iff_tendsto_slope_left_right.mp (hc2.differentiable_deriv_two 0).hasDerivAt
  have hderiv_eq : deriv unevenPot = unevenPotDeriv :=
    funext fun x ↦ (hasDerivAt_unevenPot x).deriv
  have hl2 : Tendsto (slope (deriv unevenPot) 0) (𝓝[<] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := (Set.mem_Iio.mp hy).ne
    rw [slope_def_field, hderiv_eq, unevenPotDeriv_of_nonpos (Set.mem_Iio.mp hy).le,
      unevenPotDeriv_of_nonpos le_rfl]
    field_simp [hy0]
  have hr0 : Tendsto (slope (deriv unevenPot) 0) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ 3 * y) := continuous_const.mul continuous_id
    refine (by simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun y : ℝ ↦ 3 * y) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
    rw [slope_def_field, hderiv_eq, unevenPotDeriv_of_nonneg (Set.mem_Ioi.mp hy).le,
      unevenPotDeriv_of_nonneg le_rfl]
    field_simp [hy0]; ring
  have : NeBot (𝓝[<] (0 : ℝ)) := nhdsLT_neBot 0
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  linarith [tendsto_nhds_unique hleft hl2, tendsto_nhds_unique hright hr0]

/-- The global minimizer set of `unevenPot` is `{0}`. -/
@[simp]
theorem argminSet_unevenPot : argminSet unevenPot = {0} := by
  ext x
  rw [mem_argminSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · have h0 : unevenPot x ≤ 0 := by simpa [unevenPot_def] using hx 0
    rw [unevenPot_def] at h0
    split_ifs at h0 with hpos
    · exfalso; linarith [pow_pos hpos 3]
    · exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg x))
  · subst hx
    simp only [unevenPot_def, lt_irrefl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    split_ifs <;> positivity

/-- The optimal value `fStar unevenPot` equals `0`. -/
@[simp]
theorem fStar_unevenPot : fStar unevenPot = 0 := by
  rw [fStar_eq_of_mem_argminSet (by simp : (0 : ℝ) ∈ argminSet unevenPot), unevenPot_def]; simp

/-- Coercivity `unevenPot x → +∞` along `Bornology.cobounded ℝ`. -/
theorem tendsto_unevenPot_cobounded_atTop : Tendsto unevenPot (Bornology.cobounded ℝ) atTop := by
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs] at hx ⊢
  rw [sq_abs, unevenPot_def]
  split_ifs with hpos
  · rw [abs_of_pos hpos] at hx; nlinarith
  · exact le_rfl

/-- End-to-end `(LD)` instantiation on `unevenPot` from `x₀ = 1`, `v₀ = 0` for any `t₀ : ℝ`. -/
theorem unevenPot_ldTrajectory_witness (t₀ : ℝ) :
    let x := ldTrajectory unevenPot t₀ 1 0
    IsLDSolution unevenPot t₀ 1 0 x ∧
      (∀ y : ℝ → ℝ, IsLDSolution unevenPot t₀ 1 0 y → Set.EqOn y x (Set.Ici t₀)) ∧
      IsBoundedMinSolution unevenPot t₀ x ∧ (∃ t ∈ Set.Ici t₀, x t ≠ 1) ∧
      Tendsto (ldEnergy unevenPot t₀ x) atTop (𝓝 0) ∧
      (∀ δ > (0 : ℝ),
        (fun t ↦ unevenPot (x t) - fStar unevenPot) =o[atTop] fun t ↦ 1 / t ^ (2 - δ)) ∧
      ¬ ∃ α > (1 : ℝ),
        (fun t ↦ Real.sqrt (ldEnergy unevenPot t₀ x t)) =o[atTop] fun t ↦ 1 / t ^ α := by
  dsimp only
  have hf := isSmoothConvexLowerBounded_unevenPot
  have hnotMem : (1 : ℝ) ∉ argminSet unevenPot := by simp
  obtain ⟨hx, huniq, hsol, hE0, hrate, hbar⟩ :=
    ldTrajectory_fastrate_of_coercive hf ⟨0, by simp⟩ tendsto_unevenPot_cobounded_atTop t₀ 1 0
  exact ⟨hx, huniq, hsol,
    hx.exists_ne_init_of_notMem_argminSet hf.convexOn hf.contDiff (Or.inl hnotMem),
    hE0, hrate, hbar (Or.inl hnotMem)⟩

end UnevenPot1D

section DeadzoneQuad1D

/-- Deadzone quadratic benchmark `(max (|x| - ε) 0) ^ 2` on `ℝ` with flat valley on `[-ε, ε]`. -/
def deadzoneQuad (ε x : ℝ) : ℝ := (max (|x| - ε) 0) ^ 2

/-- Defining formula for `Papers.arxiv_2311_10053.deadzoneQuad`. -/
theorem deadzoneQuad_def (ε x : ℝ) : deadzoneQuad ε x = (max (|x| - ε) 0) ^ 2 := rfl

theorem deadzoneQuad_apply (ε x : ℝ) : deadzoneQuad ε x = (max (|x| - ε) 0) ^ 2 := rfl

/-- Right-branch evaluation `deadzoneQuad ε x = (x - ε) ^ 2` for `0 ≤ ε` and `ε < x`. -/
theorem deadzoneQuad_of_gt {ε x : ℝ} (hε : 0 ≤ ε) (hx : ε < x) :
    deadzoneQuad ε x = (x - ε) ^ 2 := by
  rw [deadzoneQuad_def, abs_of_pos (hε.trans_lt hx), max_eq_left (sub_nonneg.mpr hx.le)]

/-- Left-branch evaluation `deadzoneQuad ε x = (x + ε) ^ 2` for `0 ≤ ε` and `x < -ε`. -/
theorem deadzoneQuad_of_lt_neg {ε x : ℝ} (hε : 0 ≤ ε) (hx : x < -ε) :
    deadzoneQuad ε x = (x + ε) ^ 2 := by
  rw [deadzoneQuad_def, abs_of_neg (by linarith : x < 0), max_eq_left (by linarith)]; ring

/-- Deadzone evaluation `deadzoneQuad ε x = 0` for `x ∈ Set.Icc (-ε) ε`. -/
theorem deadzoneQuad_of_mem_Icc {ε x : ℝ} (hx : x ∈ Set.Icc (-ε) ε) : deadzoneQuad ε x = 0 := by
  rw [deadzoneQuad_def, max_eq_right (sub_nonpos.mpr (abs_le.mpr hx)), zero_pow (by norm_num)]

private lemma hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · rw [max_eq_right hneg.le, mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    simp [max_eq_right (Set.mem_Iio.mp ht).le]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ ‖t‖) ?_
      (by simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
    rw [slope_def_field, max_self, zero_pow (by norm_num), sub_zero, sub_zero]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, zero_pow (by norm_num), zero_div, norm_zero]; exact norm_nonneg t
    · rw [show (max t 0) ^ 2 / t = t by rw [max_eq_left ht.le]; field_simp [ht0]]
  · rw [max_eq_left hpos.le]
    refine (by simpa using hasDerivAt_pow 2 u :
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    simp [max_eq_left (Set.mem_Ioi.mp ht).le]

private def softThresh (ε x : ℝ) : ℝ := max (x - ε) 0 - max (-x - ε) 0

private lemma softThresh_eq_sub_clamp {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    softThresh ε x = x - max (-ε) (min ε x) := by
  dsimp only [softThresh]
  rcases lt_or_ge x (-ε) with hx1 | hx1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_left hx1.le]; ring
  · rcases le_or_gt x ε with hx2 | hx2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right hx2,
        max_eq_right hx1]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left hx2.le,
        max_eq_right (by linarith)]; ring

private lemma deadzoneQuad_eq_sum_sq {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    deadzoneQuad ε x = (max (x - ε) 0) ^ 2 + (max (-x - ε) 0) ^ 2 := by
  rcases lt_or_ge x (-ε) with hx1 | hx1
  · rw [deadzoneQuad_of_lt_neg hε hx1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_or_gt x ε with hx2 | hx2
    · rw [deadzoneQuad_of_mem_Icc ⟨hx1, hx2⟩, max_eq_right (by linarith),
        max_eq_right (by linarith)]; norm_num
    · rw [deadzoneQuad_of_gt hε hx2, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma hasDerivAt_deadzoneQuad {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    HasDerivAt (deadzoneQuad ε) (2 * softThresh ε x) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (max (t - ε) 0) ^ 2) (2 * max (x - ε) 0) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_max_zero_sq (x - ε)).scomp x ((hasDerivAt_id x).sub_const ε)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (max (-t - ε) 0) ^ 2) (-(2 * max (-x - ε) 0)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_max_zero_sq (-x - ε)).scomp x ((hasDerivAt_id x).neg.sub_const ε)
  have hsum : HasDerivAt (fun t : ℝ ↦ (max (t - ε) 0) ^ 2 + (max (-t - ε) 0) ^ 2)
      (2 * softThresh ε x) x := by
    convert hd1.fun_add hd2 using 1; dsimp only [softThresh]; ring
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall (deadzoneQuad_eq_sum_sq hε))

private lemma monotone_softThresh (ε : ℝ) : Monotone (softThresh ε) := fun _ _ hxy ↦
  sub_le_sub (max_le_max_right 0 (sub_le_sub_right hxy ε))
    (max_le_max_right 0 (sub_le_sub_right (neg_le_neg hxy) ε))

private lemma abs_softThresh_sub_le {ε : ℝ} (hε : 0 ≤ ε) (x y : ℝ) :
    |softThresh ε x - softThresh ε y| ≤ |x - y| := by
  have hstep : ∀ {a b : ℝ}, a ≤ b →
      0 ≤ softThresh ε b - softThresh ε a ∧ softThresh ε b - softThresh ε a ≤ b - a :=
    fun {a b} hab ↦ ⟨sub_nonneg.mpr (monotone_softThresh ε hab), by
      have hc := max_le_max_left (-ε) (min_le_min_left ε hab)
      rw [softThresh_eq_sub_clamp hε b, softThresh_eq_sub_clamp hε a]; linarith⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hle⟩ := hstep hxy
    rwa [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · obtain ⟨h0, hle⟩ := hstep hyx
    rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- Global `2`-Lipschitz bound on `gradient (deadzoneQuad ε)` for `0 ≤ ε`. -/
theorem norm_gradient_deadzoneQuad_sub_le {ε : ℝ} (hε : 0 ≤ ε) (x y : ℝ) :
    ‖gradient (deadzoneQuad ε) x - gradient (deadzoneQuad ε) y‖ ≤ 2 * ‖x - y‖ := by
  rw [(hasDerivAt_deadzoneQuad hε x).hasGradientAt'.gradient,
    (hasDerivAt_deadzoneQuad hε y).hasGradientAt'.gradient,
    Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (abs_softThresh_sub_le hε x y) (by norm_num)

/-- Standing assumption `IsSmoothConvexLowerBounded (deadzoneQuad ε)` for `0 ≤ ε`. -/
theorem isSmoothConvexLowerBounded_deadzoneQuad {ε : ℝ} (hε : 0 ≤ ε) :
    IsSmoothConvexLowerBounded (deadzoneQuad ε) := by
  rw [isSmoothConvexLowerBounded_iff]
  have hconv : ConvexOn ℝ Set.univ (deadzoneQuad ε) := by
    rw [← strongConvexOn_zero, strongConvexOn_iff_monotoneOn_deriv_sub convex_univ
      (fun x _ ↦ hasDerivAt_deadzoneQuad hε x)]
    intro _ _ _ _ hxy
    simpa using mul_le_mul_of_nonneg_left (monotone_softThresh ε hxy) zero_le_two
  have hlip : LipschitzWith 2 (gradient (deadzoneQuad ε)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm] using norm_gradient_deadzoneQuad_sub_le hε x y
  have hderiv_eq : deriv (deadzoneQuad ε) = gradient (deadzoneQuad ε) := funext fun x ↦
    (hasDerivAt_deadzoneQuad hε x).deriv.trans
      (hasDerivAt_deadzoneQuad hε x).hasGradientAt'.gradient.symm
  refine ⟨hconv, contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_deadzoneQuad hε x).differentiableAt, hderiv_eq ▸ hlip.continuous⟩,
    hlip.locallyLipschitz, ⟨0, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; rw [deadzoneQuad_def]; positivity

/-- For `0 ≤ ε`, `argminSet (deadzoneQuad ε) = Set.Icc (-ε) ε`. -/
theorem argminSet_deadzoneQuad {ε : ℝ} (hε : 0 ≤ ε) :
    argminSet (deadzoneQuad ε) = Set.Icc (-ε) ε := by
  ext x
  rw [mem_argminSet_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · have h0 : deadzoneQuad ε x ≤ 0 := (hx 0).trans_eq (deadzoneQuad_of_mem_Icc ⟨by linarith, hε⟩)
    rw [deadzoneQuad_def] at h0
    have hmax0 : max (|x| - ε) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    exact abs_le.mp (sub_nonpos.mp ((le_max_left (|x| - ε) 0).trans_eq hmax0))
  · rw [deadzoneQuad_of_mem_Icc hx, deadzoneQuad_def]; positivity

/-- For `0 < ε`, `argminSet (deadzoneQuad ε)` contains two distinct global minimizers `-ε ≠ ε`. -/
theorem nonSingleton_argminSet_deadzoneQuad {ε : ℝ} (hε : 0 < ε) :
    -ε ∈ argminSet (deadzoneQuad ε) ∧ ε ∈ argminSet (deadzoneQuad ε) ∧ -ε ≠ ε := by
  rw [argminSet_deadzoneQuad hε.le]
  exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, by linarith⟩

/-- For `0 ≤ ε`, the optimal value `fStar (deadzoneQuad ε)` equals `0`. -/
theorem fStar_deadzoneQuad {ε : ℝ} (hε : 0 ≤ ε) : fStar (deadzoneQuad ε) = 0 := by
  have h0 : (0 : ℝ) ∈ argminSet (deadzoneQuad ε) := by
    rw [argminSet_deadzoneQuad hε]; exact ⟨by linarith, hε⟩
  rw [fStar_eq_of_mem_argminSet h0, deadzoneQuad_of_mem_Icc ⟨by linarith, hε⟩]

/-- Coercivity `deadzoneQuad ε x → +∞` along `Bornology.cobounded ℝ` for every `ε : ℝ`. -/
theorem tendsto_deadzoneQuad_cobounded_atTop (ε : ℝ) :
    Tendsto (deadzoneQuad ε) (Bornology.cobounded ℝ) atTop := by
  have hsub : Tendsto (fun x : ℝ ↦ ‖x‖ - ε) (Bornology.cobounded ℝ) atTop :=
    tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)
  filter_upwards [hsub.eventually_ge_atTop 0] with x hx
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs] at hx ⊢
  rw [deadzoneQuad_def, max_eq_left hx]

/-- **Joint continuous `(LD)` and discrete `LYDIA` witness on `deadzoneQuad ε`** for `0 < ε`
starting at `x₀ = ε + 1` (`xPrev = ε + 1`, `v₀ = 0`, `s = 1 / 2`) and arbitrary `t₀ : ℝ`. -/
theorem deadzoneQuad_joint_witness {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) :
    let f := deadzoneQuad ε
    let x₀ : ℝ := ε + 1
    let x := ldTrajectory f t₀ x₀ 0
    (-ε ∈ argminSet f ∧ ε ∈ argminSet f ∧ -ε ≠ ε) ∧ IsLDSolution f t₀ x₀ 0 x ∧
      (∀ y : ℝ → ℝ, IsLDSolution f t₀ x₀ 0 y → Set.EqOn y x (Set.Ici t₀)) ∧
      IsBoundedMinSolution f t₀ x ∧ (∃ t ∈ Set.Ici t₀, x t ≠ x₀) ∧
      Tendsto (ldEnergy f t₀ x) atTop (𝓝 0) ∧
      (∀ δ > (0 : ℝ), (fun t ↦ f (x t) - fStar f) =o[atTop] fun t ↦ 1 / t ^ (2 - δ)) ∧
      (¬ ∃ α > (1 : ℝ),
        (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) =o[atTop] fun t ↦ 1 / t ^ α) ∧
      Bornology.IsBounded (Set.range (lydiaIter f (1 / 2) x₀ x₀)) ∧
      Tendsto (fun k ↦ f (lydiaIter f (1 / 2) x₀ x₀ k)) atTop (𝓝 0) ∧
      Tendsto (lydiaEnergy f (1 / 2) x₀ x₀) atTop (𝓝 0) := by
  dsimp only
  set f := deadzoneQuad ε
  set x₀ : ℝ := ε + 1
  have hf := isSmoothConvexLowerBounded_deadzoneQuad hε.le
  have hnonSing := nonSingleton_argminSet_deadzoneQuad hε
  have hcoerc := tendsto_deadzoneQuad_cobounded_atTop ε
  have hx₀_notMem : x₀ ∉ argminSet f := by
    rw [argminSet_deadzoneQuad hε.le, Set.mem_Icc]; intro hx; linarith [hx.2]
  obtain ⟨hx, huniq, hsol, hE0, hrate, hbar⟩ :=
    ldTrajectory_fastrate_of_coercive hf ⟨ε, hnonSing.2.1⟩ hcoerc t₀ x₀ 0
  have hs_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hs_le : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  have hbdd_iter := isBounded_range_lydiaIter_of_coercive hf.convexOn hf.contDiff two_pos
    (norm_gradient_deadzoneQuad_sub_le hε.le) hs_pos hs_le hcoerc x₀ x₀
  obtain ⟨hf_lim, hE_lim⟩ := lydia_tendsto_fStar_and_energy_zero hf.convexOn hf.contDiff
    hf.bddBelow two_pos (norm_gradient_deadzoneQuad_sub_le hε.le) hs_pos hs_le
    ⟨id, strictMono_id, hbdd_iter⟩
  rw [fStar_deadzoneQuad hε.le] at hf_lim
  exact ⟨hnonSing, hx, huniq, hsol,
    hx.exists_ne_init_of_notMem_argminSet hf.convexOn hf.contDiff (Or.inl hx₀_notMem),
    hE0, hrate, hbar (Or.inl hx₀_notMem), hbdd_iter, hf_lim, hE_lim⟩

/-- Counterexample for the literal Section 5.2 formula of $f_{\mathrm{contmin}}$ (`line 760`):
for `0 < ε`, the printed branch `x < ε` (instead of `x < -ε`) fails global convexity on `ℝ`
(violating midpoint convexity between `0` and `ε`) and has two-point minimizer set `{-ε, ε}`
(excluding `0`, rather than `[-ε, ε]`). -/
theorem not_convexOn_rawContMin_and_argminSet_eq {ε : ℝ} (hε : 0 < ε) :
    let raw : ℝ → ℝ := fun x ↦ if ε < x then (x - ε) ^ 2 else if x < ε then (x + ε) ^ 2 else 0
    ¬ ConvexOn ℝ Set.univ raw ∧ argminSet raw = {-ε, ε} := by
  dsimp only
  set raw : ℝ → ℝ := fun x ↦ if ε < x then (x - ε) ^ 2 else if x < ε then (x + ε) ^ 2 else 0
  have h0 : raw 0 = ε ^ 2 := by
    simp [raw, not_lt.mpr hε.le, hε]
  have heps : raw ε = 0 := by
    simp [raw]
  have hmid : raw (ε / 2) = (3 * ε / 2) ^ 2 := by
    have h1 : ¬ ε < ε / 2 := by linarith
    have h2 : ε / 2 < ε := by linarith
    simp only [raw, ite_eq_right, ite_eq_left, h1, h2, not_false_eq_true]
    ring
  refine ⟨fun hconv ↦ ?_, ?_⟩
  · have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ε)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hsmul : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • ε = ε / 2 := by simp; ring
    rw [hsmul, smul_eq_mul, smul_eq_mul, hmid, h0, heps] at hineq
    nlinarith [sq_pos_of_pos hε]
  · ext x
    rw [mem_argminSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
    · have hxle : raw x ≤ 0 := (hx ε).trans_eq heps
      by_cases h1 : ε < x
      · simp only [raw, ite_eq_left, h1] at hxle
        linarith [sq_pos_of_pos (sub_pos.mpr h1)]
      · by_cases h2 : x < ε
        · simp only [raw, ite_eq_right, ite_eq_left, h1, h2, not_false_eq_true] at hxle
          have hsq : x + ε = 0 := sq_eq_zero_iff.mp (le_antisymm hxle (sq_nonneg _))
          exact Or.inl (by linarith)
        · exact Or.inr (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    · have hraw_x : raw x = 0 := by
        rcases hx with rfl | rfl
        · have h1 : ¬ ε < -ε := by linarith
          simp [raw, h1]
        · exact heps
      rw [hraw_x]
      dsimp only [raw]
      split_ifs <;> positivity

/-- Counterexample for the Section 5.2 display $f_{\mathrm{non\text{-}KL}}(x) = \exp(-1/x^2)$
(`line 750`): although smooth and locally convex near `0`, it fails global convexity on `ℝ`
(for example, midpoint convexity fails between `0` and `3`). -/
theorem not_convexOn_nonKL :
    ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ if x = 0 then 0 else Real.exp (-1 / x ^ 2)) := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (3 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 3 / 2 := by norm_num
  rw [hmid] at hineq
  have hne1 : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have hne2 : (3 : ℝ) ≠ 0 := by norm_num
  simp only [↓reduceIte, hne1, hne2, smul_eq_mul, mul_zero, zero_add] at hineq
  have hexp_ge : (5 / 9 : ℝ) ≤ Real.exp (-1 / (3 / 2 : ℝ) ^ 2) := by
    have hlin := Real.add_one_le_exp (-1 / (3 / 2 : ℝ) ^ 2)
    linarith
  have hexp_le : Real.exp (-1 / (3 : ℝ) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  linarith
end DeadzoneQuad1D
end Papers.arxiv_2311_10053
