module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.MainTheorem

import PaperLib.Analysis.BoundedVariation.EssentialVariation.WholeLine
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Non-Vacuity Witnesses, Exponential Relaxation Identity, and Display Remarks (`arXiv:2311.14528`)

This module supplements the formalization of `arXiv:2311.14528v1`
(`JEDP20.tex`) with three components:

* **Concrete non-vacuity witness** (`\S\ref{s:intro}`, `\eqref{e:V}`–`\eqref{eqn:convex}`,
  `\eqref{e:hpkernel}`–`\eqref{e:hpdato}`): `witnessV u := 1 - u`,
  `witnessEta x := if x ≤ 0 then Real.exp x else 0`, and `witnessU0 x := max 0 (min 1 x)`,
  satisfying all standing and regular hypotheses jointly with `TotVar witnessU0 = 1` and
  `0 < TotVar (nonlocalConv 1 witnessEta witnessU0) < ⊤`, together with an explicit instantiation
  of `theorem_2_1_lagrangian` and `theorem_2_1_totalVariation_nonincreasing`.
* **Exponential kernel relaxation identity** (`\S\ref{s:intro}`, `\eqref{e:w}`): for `ε > 0` and
  any continuous bounded `u`, `w_ε := nonlocalConv ε witnessEta u` satisfies
  `w_ε'(x) = (w_ε(x) - u(x)) / ε` and `w_ε - ε ∂_x w_ε = u`.
* **Illustrations of minor proof-display typos in `JEDP20.tex`**: formal checks of the reversed
  inequality displayed in `Step 2B` of `\S\ref{s:complete}` and of the frozen-time vs.
  material-derivative display in `\eqref{e:f}` (`\S\ref{s:heu}`) and `\eqref{e:effe}`
  (`\S\ref{s:complete}`). These document harmless proof-display typos in the source notes rather
  than theorem-statement errata.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  simpa [max_comm] using abs_max_sub_max_le_abs a b 0

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_comm.mpr (le_min (by linarith [min_le_left c a, abs_nonneg (a - b)])
       (by linarith [min_le_right c a, le_abs_self (a - b)])),
     sub_le_comm.mpr (le_min (by linarith [min_le_left c b, abs_nonneg (a - b)])
       (by linarith [min_le_right c b, neg_le_abs (a - b)]))⟩

private lemma abs_mul_sub_mul_prod_le {f g : ℝ → ℝ} {Lf Bf Lg Bg : ℝ}
    (hf_lip : ∀ t₁ t₂, |f t₁ - f t₂| ≤ Lf * |t₁ - t₂|) (hf_bd : ∀ t, |f t| ≤ Bf)
    (hg_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ Lg * |x₁ - x₂|) (hg_bd : ∀ x, |g x| ≤ Bg)
    (hLf : 0 ≤ Lf) (hBf : 0 ≤ Bf) (p₁ p₂ : ℝ × ℝ) :
    |f p₁.1 * g p₁.2 - f p₂.1 * g p₂.2| ≤
      (Lf * Bg + Bf * Lg) * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := by
  have hBg : 0 ≤ Bg := (abs_nonneg (g p₁.2)).trans (hg_bd p₁.2)
  have hLg : 0 ≤ Lg := (abs_nonneg (g 1 - g 0)).trans (by simpa using hg_lip 1 0)
  have h1 : |f p₁.1 - f p₂.1| * |g p₁.2| ≤ (Lf * max |p₁.1 - p₂.1| |p₁.2 - p₂.2|) * Bg :=
    mul_le_mul ((hf_lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hLf)) (hg_bd _)
      (abs_nonneg _) (mul_nonneg hLf (by positivity))
  have h2 : |f p₂.1| * |g p₁.2 - g p₂.2| ≤ Bf * (Lg * max |p₁.1 - p₂.1| |p₁.2 - p₂.2|) :=
    mul_le_mul (hf_bd _) ((hg_lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hLg))
      (abs_nonneg _) hBf
  rw [show f p₁.1 * g p₁.2 - f p₂.1 * g p₂.2 =
    (f p₁.1 - f p₂.1) * g p₁.2 + f p₂.1 * (g p₁.2 - g p₂.2) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; linarith

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete traffic velocity `V(u) := 1 - u` from `\S\ref{s:intro}` of `JEDP20.tex`. -/
def witnessV (u : ℝ) : ℝ := 1 - u

/-- Definitional unfolding of `witnessV`. -/
theorem witnessV_def : witnessV = fun u ↦ 1 - u := by rfl

/-- Evaluation formula for `witnessV`. -/
@[simp]
theorem witnessV_apply (u : ℝ) : witnessV u = 1 - u := by rfl

/-- Concrete exponential look-ahead kernel `\eta(x) := e^x \mathbbm{1}_{\mathbb{R}_-}(x)` from
`\S\ref{s:intro}` of `JEDP20.tex`. -/
def witnessEta (x : ℝ) : ℝ := if x ≤ 0 then Real.exp x else 0

/-- Definitional unfolding of `witnessEta`. -/
theorem witnessEta_def : witnessEta = fun x ↦ if x ≤ 0 then Real.exp x else 0 := by rfl

/-- Evaluation formula for `witnessEta`. -/
@[simp]
theorem witnessEta_apply (x : ℝ) : witnessEta x = if x ≤ 0 then Real.exp x else 0 := by rfl

/-- Concrete Lipschitz initial ramp `u₀(x) := max 0 (min 1 x)` with `[0, 1]` bounds and
`TotVar u₀ = 1`. -/
def witnessU0 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional unfolding of `witnessU0`. -/
theorem witnessU0_def : witnessU0 = fun x ↦ max 0 (min 1 x) := by rfl

/-- Evaluation formula for `witnessU0`. -/
@[simp]
theorem witnessU0_apply (x : ℝ) : witnessU0 x = max 0 (min 1 x) := by rfl

private lemma witnessEta_eq_indicator :
    witnessEta = (Iic (0 : ℝ)).indicator Real.exp := by
  ext x; by_cases hx : x ≤ 0 <;> simp [witnessEta_apply, hx]

private lemma witnessEta_eq_exp {x : ℝ} (hx : x < 0) : witnessEta x = Real.exp x := by
  rw [witnessEta_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]

private lemma continuous_witnessU0 : Continuous witnessU0 := by rw [witnessU0_def]; fun_prop

private lemma lipschitzWith_witnessU0 : LipschitzWith 1 witnessU0 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, witnessU0_apply, witnessU0_apply]
  exact (abs_max_zero_sub_le _ _).trans (abs_min_const_sub_le 1 x y)

private lemma witnessU0_bounds (x : ℝ) : 0 ≤ witnessU0 x ∧ witnessU0 x ≤ 1 := by
  rw [witnessU0_apply]; exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma monotone_witnessU0 : Monotone witnessU0 := fun x y hxy ↦ by
  rw [witnessU0_apply, witnessU0_apply]; exact max_le_max le_rfl (min_le_min le_rfl hxy)

/-- `witnessV u := 1 - u` satisfies the standing velocity hypothesis `\eqref{e:V}`. -/
theorem isAdmissibleVelocity_witnessV : IsAdmissibleVelocity witnessV := by
  rw [isAdmissibleVelocity_iff]
  refine ⟨⟨1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, witnessV_apply, witnessV_apply,
      show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]
  · rw [witnessV_apply, witnessV_apply]; linarith

/-- `witnessEta` satisfies the standing look-ahead kernel hypothesis `\eqref{e:eta}`. -/
theorem isAdmissibleKernel_witnessEta : IsAdmissibleKernel witnessEta := by
  rw [isAdmissibleKernel_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessEta_eq_indicator]
    exact (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
  · refine memLp_top_of_bound ?_ 1 (Eventually.of_forall fun x ↦ ?_)
    · rw [witnessEta_eq_indicator]
      exact (Real.continuous_exp.measurable.indicator measurableSet_Iic).aestronglyMeasurable
    · rw [Real.norm_eq_abs, witnessEta_apply]
      split_ifs with hx
      · exact (abs_of_pos (Real.exp_pos x)).trans_le (Real.exp_le_one_iff.mpr hx)
      · norm_num
  · intro x; rw [witnessEta_apply]; split_ifs <;> positivity
  · rw [witnessEta_eq_indicator, integral_indicator measurableSet_Iic, integral_exp_Iic_zero]
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_Iic
    rw [mem_support, witnessEta_apply] at hx
    by_contra hnot; exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  · intro x hx y hy hxy
    rw [witnessEta_eq_exp (mem_Iio.mp hx), witnessEta_eq_exp (mem_Iio.mp hy)]
    exact Real.exp_le_exp.mpr hxy

/-- `witnessEta` satisfies the kernel convexity hypothesis `\eqref{eqn:convex}` on `(-∞, 0)`. -/
theorem isConvexKernel_witnessEta : IsConvexKernel witnessEta := by
  rw [isConvexKernel_iff]
  exact (convexOn_exp.subset (subset_univ _) (convex_Iio 0)).congr
    fun _ hx ↦ (witnessEta_eq_exp (mem_Iio.mp hx)).symm

/-- `witnessEta` satisfies the kernel regularity hypothesis `\eqref{e:hpkernel}`. -/
theorem isRegularKernel_witnessEta : IsRegularKernel witnessEta := by
  rw [isRegularKernel_iff]
  have hcont : ContDiffOn ℝ 2 witnessEta (Iio 0) :=
    (Real.contDiff_exp.of_le le_top).contDiffOn.congr
      fun _ hx ↦ witnessEta_eq_exp (mem_Iio.mp hx)
  have hderiv1 : ∀ x ∈ Iio (0 : ℝ), deriv witnessEta x = Real.exp x := fun x hx ↦ by
    have hev : witnessEta =ᶠ[𝓝 x] Real.exp :=
      eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ hy ↦ witnessEta_eq_exp (mem_Iio.mp hy)
    rw [hev.deriv_eq, Real.deriv_exp]
  have hderiv2 : ∀ x ∈ Iio (0 : ℝ), deriv (deriv witnessEta) x = Real.exp x := fun x hx ↦ by
    have hev : deriv witnessEta =ᶠ[𝓝 x] Real.exp :=
      eventually_of_mem (isOpen_Iio.mem_nhds hx) hderiv1
    rw [hev.deriv_eq, Real.deriv_exp]
  exact ⟨hcont, ((integrableOn_exp_Iic 0).mono_set Iio_subset_Iic_self).congr_fun
    (fun x hx ↦ (hderiv2 x hx).symm) measurableSet_Iio⟩

/-- `witnessU0` has exact whole-line distributional total variation equal to `1`. -/
theorem totalVariationOn_witnessU0 : TauCeti.totalVariationOn volume ⊤ witnessU0 = 1 := by
  rw [TauCeti.totalVariationOn_top_eq_eVariationOn_of_continuous continuous_witnessU0]
  refine le_antisymm ?_ ?_
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_
    have hsum :
        (∑ i ∈ Finset.range n, edist (witnessU0 (u (i + 1))) (witnessU0 (u i))) ≤
          eVariationOn witnessU0 (Set.univ ∩ Icc (u 0) (u n)) :=
      eVariationOn.sum_le_of_monotoneOn_Iic (hu_mono.monotoneOn (Iic n)) fun i hi ↦
        ⟨mem_univ _, hu_mono (Nat.zero_le i), hu_mono hi⟩
    have hmon := (monotone_witnessU0.monotoneOn Set.univ).eVariationOn_eq
      (mem_univ (u 0)) (mem_univ (u n))
    have hbd : witnessU0 (u n) - witnessU0 (u 0) ≤ 1 := by
      linarith [(witnessU0_bounds (u n)).2, (witnessU0_bounds (u 0)).1]
    exact hsum.trans (hmon.le.trans ((ENNReal.ofReal_le_ofReal hbd).trans_eq ENNReal.ofReal_one))
  · have hle := eVariationOn.edist_le witnessU0 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    have h0 : witnessU0 0 = 0 := by simp [witnessU0_apply]
    have h1 : witnessU0 1 = 1 := by simp [witnessU0_apply]
    rwa [h0, h1, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one, ENNReal.ofReal_one] at hle

/-- `witnessU0` satisfies the standing initial-datum hypothesis `\eqref{e:u0}` with finite
whole-line total variation. -/
theorem isAdmissibleDatum_witnessU0 : IsAdmissibleDatum witnessU0 := by
  rw [isAdmissibleDatum_iff]
  refine ⟨continuous_witnessU0.aestronglyMeasurable, Eventually.of_forall witnessU0_bounds, ?_⟩
  rw [totalVariationOn_witnessU0]; exact ENNReal.one_lt_top

/-- `witnessU0` satisfies the regular initial-datum hypothesis `\eqref{e:hpdato}` with `uPlus = 1`
and `R = 1`. -/
theorem isRegularDatum_witnessU0 : IsRegularDatum witnessU0 1 1 := by
  rw [isRegularDatum_iff]
  refine ⟨one_pos, ⟨1, lipschitzWith_witnessU0⟩, fun x hx ↦ ?_⟩
  rw [witnessU0_apply, min_eq_left hx, max_eq_right zero_le_one]

/-! ### Exponential Kernel Relaxation Identity (`\eqref{e:w}`) -/

section ExponentialRelaxation

/-- **Exponential kernel relaxation identity** (`\S\ref{s:intro}`, `\eqref{e:w}`): for every
`ε > 0`, bounded continuous `u : ℝ → ℝ`, and `x : ℝ`, the look-ahead exponential convolution
`w_ε := nonlocalConv ε witnessEta u` is differentiable at `x` with
`w_ε'(x) = (w_ε(x) - u(x)) / ε`, equivalently `w_ε(x) - ε * deriv w_ε x = u(x)`. -/
theorem exponentialKernel_conv_deriv_identity {ε : ℝ} (hε : 0 < ε)
    {u : ℝ → ℝ} (hu_cont : Continuous u) {M : ℝ} (hu_bd : ∀ x : ℝ, |u x| ≤ M) (x : ℝ) :
    HasDerivAt (nonlocalConv ε witnessEta u)
      ((nonlocalConv ε witnessEta u x - u x) / ε) x ∧
    nonlocalConv ε witnessEta u x - ε * deriv (nonlocalConv ε witnessEta u) x = u x := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-y / ε) * u y
  let F : ℝ → ℝ := fun z ↦ ∫ y in Ioi z, g y
  let H : ℝ → ℝ := fun z ↦ (1 / ε) * Real.exp (z / ε)
  have hrep : ∀ z : ℝ, nonlocalConv ε witnessEta u z = H z * F z := fun z ↦ by
    rw [nonlocalConv_eq_setIntegral_Ioi hε isAdmissibleKernel_witnessEta.tsupport_subset u z]
    have hcongr : ∫ y in Ioi z, (1 / ε) * witnessEta ((z - y) / ε) * u y =
        ∫ y in Ioi z, H z * g y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [witnessEta_eq_exp (div_neg_of_neg_of_pos (sub_neg.mpr (mem_Ioi.mp hy)) hε)]
      dsimp only [H, g]; rw [show (z - y) / ε = z / ε + -y / ε by ring, Real.exp_add]; ring
    rw [hcongr, integral_const_mul]
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_neg.div_const ε)).mul hu_cont
  let a : ℝ := x - 1
  have hg_int_a : IntegrableOn g (Ioi a) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hε)) a).const_mul M).mono'
      hg_cont.aestronglyMeasurable.restrict (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -y / ε = -ε⁻¹ * y by ring]
    exact (mul_le_mul_of_nonneg_left (hu_bd y) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  let G : ℝ → ℝ := fun z ↦ (∫ y in Ioi a, g y) - ∫ y in a..z, g y
  have hFG : F =ᶠ[𝓝 x] G := by
    have hax : x ∈ Ioi a := by rw [mem_Ioi]; dsimp only [a]; linarith
    refine eventually_of_mem (isOpen_Ioi.mem_nhds hax) fun z hz ↦ ?_
    have haz : a ≤ z := (mem_Ioi.mp hz).le
    have hsplit : ∫ y in Ioi a, g y = (∫ y in Ioc a z, g y) + ∫ y in Ioi z, g y := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi haz]
      exact MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (mem_Ioi.mp h2) h1.2)
        measurableSet_Ioi (hg_int_a.mono_set Ioc_subset_Ioi_self)
        (hg_int_a.mono_set (Ioi_subset_Ioi haz))
    have hint_eq : ∫ y in a..z, g y = ∫ y in Ioc a z, g y := intervalIntegral.integral_of_le haz
    dsimp only [F, G]; linarith
  have hG : HasDerivAt G (-g x) x := by
    have hprim := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
    convert (hasDerivAt_const x (∫ y in Ioi a, g y)).sub hprim using 1; ring
  have hH : HasDerivAt H ((1 / ε) * (Real.exp (x / ε) * (1 / ε))) x :=
    (((hasDerivAt_id x).div_const ε).exp).const_mul (1 / ε)
  have hval : ((1 / ε) * (Real.exp (x / ε) * (1 / ε))) * F x + H x * (-g x) =
      (H x * F x - u x) / ε := by
    dsimp only [H, g]
    have hexp : Real.exp (x / ε) * Real.exp (-x / ε) = 1 := by
      rw [← Real.exp_add, show x / ε + -x / ε = 0 by ring, Real.exp_zero]
    linear_combination -u x * hexp / ε
  have hderiv : HasDerivAt (nonlocalConv ε witnessEta u)
      ((nonlocalConv ε witnessEta u x - u x) / ε) x := by
    rw [hrep x, ← hval, show nonlocalConv ε witnessEta u = fun z ↦ H z * F z from funext hrep]
    exact hH.mul (hG.congr_of_eventuallyEq hFG)
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv, mul_div_cancel₀ _ hε.ne']; ring

end ExponentialRelaxation

private lemma nonlocalConv_witness_pos :
    0 < TauCeti.totalVariationOn volume ⊤ (nonlocalConv 1 witnessEta witnessU0) := by
  let w₀ : ℝ → ℝ := nonlocalConv 1 witnessEta witnessU0
  have hcont : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦
    (exponentialKernel_conv_deriv_identity one_pos continuous_witnessU0
      (fun y ↦ (abs_of_nonneg (witnessU0_bounds y).1).trans_le (witnessU0_bounds y).2)
      x).1.continuousAt
  rw [show nonlocalConv 1 witnessEta witnessU0 = w₀ by rfl,
    TauCeti.totalVariationOn_top_eq_eVariationOn_of_continuous hcont]
  have hw1 : w₀ 1 = 1 := by
    dsimp only [w₀]
    rw [nonlocalConv_eq_setIntegral_Ioi one_pos isAdmissibleKernel_witnessEta.tsupport_subset
      witnessU0 1]
    have hcongr : ∫ y in Ioi (1 : ℝ), (1 / 1) * witnessEta ((1 - y) / 1) * witnessU0 y =
        ∫ y in Ioi (1 : ℝ), Real.exp 1 * Real.exp ((-1 : ℝ) * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy1 : (1 : ℝ) ≤ y := (mem_Ioi.mp hy).le
      rw [one_div_one, one_mul, witnessEta_eq_exp (by linarith [mem_Ioi.mp hy]),
        witnessU0_apply, min_eq_left hy1, max_eq_right zero_le_one, mul_one,
        show (1 - y) / 1 = 1 + (-1 : ℝ) * y by ring, Real.exp_add]
    rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1,
      neg_one_mul, neg_div_neg_eq, div_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hwm1 : w₀ (-1) ≤ Real.exp (-1) := by
    let f : ℝ → ℝ := fun y ↦ (1 / 1) * witnessEta ((-1 - y) / 1) * witnessU0 y
    let g : ℝ → ℝ := fun y ↦ Real.exp (-1) * Real.exp ((-1 : ℝ) * y)
    have hint_g0 : IntegrableOn g (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    have h_eq : EqOn f (fun y ↦ Real.exp (-1 - y) * witnessU0 y) (Ioi (-1 : ℝ)) := fun y hy ↦ by
      dsimp only [f]
      rw [one_div_one, one_mul, witnessEta_eq_exp (by linarith [mem_Ioi.mp hy]), div_one]
    have hint_f : IntegrableOn f (Ioi (-1 : ℝ)) volume := by
      have hint_fn : IntegrableOn (fun y : ℝ ↦ Real.exp (-1 - y) * witnessU0 y)
          (Ioi (-1 : ℝ)) volume := by
        refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (-1)).const_mul
          (Real.exp (-1))).mono'
          ((Real.continuous_exp.comp (by fun_prop)).mul
            continuous_witnessU0).aestronglyMeasurable.restrict
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          show -1 - y = -1 + (-1 : ℝ) * y by ring, Real.exp_add]
        exact mul_le_of_le_one_right (by positivity)
          ((abs_of_nonneg (witnessU0_bounds y).1).trans_le (witnessU0_bounds y).2)
      exact hint_fn.congr_fun (fun y hy ↦ (h_eq hy).symm) measurableSet_Ioi
    have hle :
        ∫ y in Ioi (-1 : ℝ), f y ≤ ∫ y in Ioi (-1 : ℝ), (Ioi (0 : ℝ)).indicator g y := by
      refine setIntegral_mono_on hint_f
        (hint_g0.integrable_indicator measurableSet_Ioi).integrableOn measurableSet_Ioi
        fun y hy ↦ ?_
      by_cases hy0 : 0 < y
      · rw [indicator_of_mem (mem_Ioi.mpr hy0), h_eq hy]
        dsimp only [g]
        rw [show -1 - y = -1 + (-1 : ℝ) * y by ring, Real.exp_add]
        exact mul_le_of_le_one_right (by positivity) (witnessU0_bounds y).2
      · rw [indicator_of_notMem hy0, h_eq hy]
        have hy_le : y ≤ 0 := not_lt.mp hy0
        have hu0 : witnessU0 y = 0 := by
          rw [witnessU0_apply, min_eq_right (hy_le.trans zero_le_one), max_eq_left hy_le]
        dsimp only; rw [hu0, mul_zero]
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (-1 : ℝ) ≤ 0))] at hle
    have hint_val : ∫ y in Ioi (0 : ℝ), g y = Real.exp (-1) := by
      dsimp only [g]
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
      simp [Real.exp_zero]
    dsimp only [w₀]
    rw [nonlocalConv_eq_setIntegral_Ioi one_pos isAdmissibleKernel_witnessEta.tsupport_subset
      witnessU0 (-1)]
    exact hle.trans_eq hint_val
  have hlt : w₀ (-1) < w₀ 1 :=
    hwm1.trans_lt (by rw [hw1]; exact Real.exp_lt_one_iff.mpr (by norm_num))
  exact (edist_pos.mpr hlt.ne).trans_le (eVariationOn.edist_le w₀ (mem_univ _) (mem_univ _))

/-- **Joint non-vacuity of all hypotheses in Theorem 2.1 and §4.1**: `ε = 1`, `V = witnessV`,
`η = witnessEta`, and `u₀ = witnessU0` (`uPlus = 1`, `R₀ = 1`) simultaneously satisfy every
standing, convexity, regularity, and nontriviality assumption (`0 < TotVar u₀ < ⊤` and
`0 < TotVar (nonlocalConv ε η u₀) < ⊤`). -/
theorem witness_all_hypotheses_nonvacuous :
    ∃ (ε : ℝ) (V η u₀ : ℝ → ℝ) (uPlus R₀ : ℝ),
      0 < ε ∧ IsAdmissibleVelocity V ∧
      IsAdmissibleKernel η ∧ IsConvexKernel η ∧ IsRegularKernel η ∧
      IsAdmissibleDatum u₀ ∧ IsRegularDatum u₀ uPlus R₀ ∧
      0 < TauCeti.totalVariationOn volume ⊤ u₀ ∧
      TauCeti.totalVariationOn volume ⊤ u₀ < ⊤ ∧
      0 < TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) ∧
      TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) < ⊤ := by
  refine ⟨1, witnessV, witnessEta, witnessU0, 1, 1, one_pos, isAdmissibleVelocity_witnessV,
    isAdmissibleKernel_witnessEta, isConvexKernel_witnessEta, isRegularKernel_witnessEta,
    isAdmissibleDatum_witnessU0, isRegularDatum_witnessU0, ?_, ?_, nonlocalConv_witness_pos, ?_⟩
  · rw [totalVariationOn_witnessU0]; exact zero_lt_one
  · rw [totalVariationOn_witnessU0]; exact ENNReal.one_lt_top
  · have hle :=
      totalVariationOn_nonlocalConv_le_of_admissible one_pos isAdmissibleKernel_witnessEta
        isAdmissibleDatum_witnessU0.memLp_top
    rw [totalVariationOn_witnessU0] at hle
    exact hle.trans_lt ENNReal.one_lt_top

/-- **Concrete Theorem 2.1 instantiation**: applying `theorem_2_1_lagrangian` and
`theorem_2_1_totalVariation_nonincreasing` to `(ε := 1, V := witnessV, η := witnessEta,
u₀ := witnessU0)` yields a global nontrivial solution `(uStar, wStar)` with
`0 < TotVar (wStar 0) ≤ 1`, `TotVar (wStar t) ≤ TotVar (wStar 0)` for every `t ≥ 0`, and
`TotVar (nonlocalConv 1 witnessEta (uStar t)) ≤ TotVar (nonlocalConv 1 witnessEta witnessU0)`
for a.e. `t > 0`. -/
theorem witness_satisfies_theorem_2_1 :
    ∃ uStar wStar : ℝ → ℝ → ℝ,
      IsWeakNonlocalLwrSolution 1 witnessV witnessEta witnessU0 uStar ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, nonlocalConv 1 witnessEta (uStar t) x = wStar t x) ∧
      (∀ x : ℝ, wStar 0 x = nonlocalConv 1 witnessEta witnessU0 x) ∧
      (∀ t x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1) ∧
      0 < TauCeti.totalVariationOn volume ⊤ (wStar 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        TauCeti.totalVariationOn volume ⊤ (wStar t) ≤
          TauCeti.totalVariationOn volume ⊤ (wStar 0)) ∧
      TauCeti.totalVariationOn volume ⊤ (wStar 0) ≤ 1 ∧
      (∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        TauCeti.totalVariationOn volume ⊤ (nonlocalConv 1 witnessEta (uStar t)) ≤
          TauCeti.totalVariationOn volume ⊤ (nonlocalConv 1 witnessEta witnessU0)) := by
  obtain ⟨uStar, wStar, huStar_weak, _, huStar_conv, hwStar_bd, hwStar0, _, _, htv_t, htv_0⟩ :=
    theorem_2_1_lagrangian one_pos isAdmissibleVelocity_witnessV isAdmissibleKernel_witnessEta
      isConvexKernel_witnessEta isAdmissibleDatum_witnessU0
  have hae := theorem_2_1_totalVariation_nonincreasing one_pos isAdmissibleVelocity_witnessV
    isAdmissibleKernel_witnessEta isConvexKernel_witnessEta
    isAdmissibleDatum_witnessU0 huStar_weak
  refine ⟨uStar, wStar, huStar_weak, huStar_conv, hwStar0, hwStar_bd, ?_, htv_t, ?_, hae⟩
  · rw [show wStar 0 = nonlocalConv 1 witnessEta witnessU0 from funext hwStar0]
    exact nonlocalConv_witness_pos
  · exact htv_0.trans_eq totalVariationOn_witnessU0

end NonVacuityWitness

/-! ### Explicit Illustrations of Minor Proof-Display Typos in `JEDP20.tex` -/

section DisplayRemarks

private lemma tent_bounds (c x : ℝ) :
    0 ≤ max 0 (1 - |x - c|) ∧ max 0 (1 - |x - c|) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (x - c)])⟩

private lemma abs_tent_sub_le (c x₁ x₂ : ℝ) :
    |max 0 (1 - |x₁ - c|) - max 0 (1 - |x₂ - c|)| ≤ |x₁ - x₂| := by
  refine (abs_max_zero_sub_le _ _).trans ?_
  rw [show (1 - |x₁ - c|) - (1 - |x₂ - c|) = -(|x₁ - c| - |x₂ - c|) by ring, abs_neg]
  simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (x₁ - c) (x₂ - c)

private lemma gridVariation_two_eq {f : ℝ → ℝ} (hf2 : f 2 = 0) {x : Fin 2 → ℝ}
    (hx : IsTruncGrid (-2) 2 x) : gridVariation 0 f x = 2 * |f (x 0)| := by
  rcases isTruncGrid_iff.mp hx with ⟨_, _, _, hx1⟩
  have hx1' : x 1 = 2 := by simpa using hx1
  rw [gridVariation_of_pos 0 f (by norm_num : 0 < 2)]
  have hsum : (∑ i : Fin (2 - 1), |f (x ⟨i.1 + 1, by omega⟩) - f (x ⟨i.1, by omega⟩)|) =
      |f (x 1) - f (x 0)| := by simp
  rw [hsum, hx1', hf2, sub_zero, zero_sub, abs_neg]
  change |f (x 0)| + |f (x 0)| = 2 * |f (x 0)|; ring

private lemma truncTotVar_two_eq {f : ℝ → ℝ} {c p : ℝ} (hf2 : f 2 = 0)
    (hbd : ∀ y : ℝ, 0 ≤ f y ∧ f y ≤ c) (hp : p ∈ Icc (-2 : ℝ) 2) (hfp : f p = c) :
    truncTotVar 0 f (-2) 2 2 = 2 * c := by
  have hc : 0 ≤ c := (hbd 0).1.trans (hbd 0).2
  have hp_grid : IsTruncGrid (-2) 2 ![p, 2] := isTruncGrid_iff.mpr
    ⟨by norm_num, Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact hp.2,
      by simpa using hp.1, rfl⟩
  have hupp : ∀ v ∈ { v : ℝ | ∃ x : Fin 2 → ℝ, IsTruncGrid (-2) 2 x ∧ gridVariation 0 f x = v },
      v ≤ 2 * c := by
    rintro v ⟨x, hx, rfl⟩
    rw [gridVariation_two_eq hf2 hx, abs_of_nonneg (hbd (x 0)).1]; linarith [(hbd (x 0)).2]
  rw [truncTotVar_def]
  refine le_antisymm (csSup_le ⟨_, ![p, 2], hp_grid, rfl⟩ hupp)
    (le_csSup ⟨2 * c, hupp⟩ ⟨![p, 2], hp_grid, ?_⟩)
  rw [gridVariation_two_eq hf2 hp_grid]; simp [hfp, abs_of_nonneg hc]

/-- **Illustration of the reversed inequality display in `Step 2B` (`\S\ref{s:complete}`)**:
this documents a harmless proof-display typo in the source notes rather than a theorem-statement
erratum. In `Step 2B` of `\S\ref{s:complete}`, given a maximizer `x` of `g(t₁)` at `t₁`,
evaluating `gridVariation uMinus (w t₂)` at the forward-transported grid
`y i := charLine V w t₂ (x i) t₁` produces a *lower* bound `gridVariation ≤ g(t₂)` by definition
of `truncTotVar` as a `sSup` (whereas the valid proof in `TVRegular.lean` maximizes at `t₂` and
pulls back to `t₁`). This concrete 1D example satisfies all `Step 2B` regularity hypotheses and
shows that `gridVariation ≤ g(t₂)` holds for every `t₂ ≥ 0`, while the displayed reversal
`g(t₂) ≤ gridVariation(w(t₂), X(t₂, x, t₁))` fails both when `g(t₁) > g(t₂)` (`t₁ = 0`,
`t₂ = 1/2`) and when `g(t₁) ≤ g(t₂)` (`t₁ = 0`, `t₂ = 1`). -/
theorem display_step2B_forward_transport_negation :
    let V : ℝ → ℝ := fun _ ↦ 0
    let w : ℝ → ℝ → ℝ := fun t x ↦
      min (1 / 2) (max 0 (1 / 2 - t)) * max 0 (1 - |x + 1|) +
        min 1 (max 0 (t / 2) + max 0 (t - 1 / 2)) * max 0 (1 - |x - 1|)
    IsAdmissibleVelocity V ∧
    (∀ t x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1) ∧
    (∀ t x : ℝ, 2 ≤ x → w t x = 0) ∧
    (∃ L : NNReal, LipschitzWith L (Function.uncurry w)) ∧
    truncTVAt V 0 0 w 2 0 = 1 ∧
    truncTVAt V 0 0 w 2 (1 / 2) = 1 / 2 ∧
    truncTVAt V 0 0 w 2 1 = 2 ∧
    (∀ x : Fin 2 → ℝ,
      IsTruncGrid (charLine V w 0 (-2) 0) (2 + V 0 * 0) x →
      gridVariation 0 (w 0) x = truncTVAt V 0 0 w 2 0 →
      (∀ t : ℝ, 0 ≤ t →
        let y : Fin 2 → ℝ := fun i ↦ charLine V w t (x i) 0
        IsTruncGrid (charLine V w t (-2) 0) (2 + V 0 * t) y ∧
        gridVariation 0 (w t) y ≤ truncTVAt V 0 0 w 2 t) ∧
      ¬ (truncTVAt V 0 0 w 2 (1 / 2) ≤
          gridVariation 0 (w (1 / 2)) (fun i ↦ charLine V w (1 / 2) (x i) 0)) ∧
      ¬ (truncTVAt V 0 0 w 2 1 ≤
          gridVariation 0 (w 1) (fun i ↦ charLine V w 1 (x i) 0))) := by
  let V : ℝ → ℝ := fun _ ↦ 0
  let a₁ : ℝ → ℝ := fun t ↦ min (1 / 2) (max 0 (1 / 2 - t))
  let a₂ : ℝ → ℝ := fun t ↦ min 1 (max 0 (t / 2) + max 0 (t - 1 / 2))
  let b₁ : ℝ → ℝ := fun x ↦ max 0 (1 - |x + 1|)
  let b₂ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - 1|)
  let w : ℝ → ℝ → ℝ := fun t x ↦ a₁ t * b₁ x + a₂ t * b₂ x
  have hV_adm : IsAdmissibleVelocity V := by
    rw [isAdmissibleVelocity_iff]; exact ⟨⟨0, LipschitzWith.const 0⟩, fun _ _ _ ↦ le_rfl⟩
  have ha₁_bd : ∀ t : ℝ, 0 ≤ a₁ t ∧ a₁ t ≤ 1 / 2 := fun t ↦
    ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left _ _⟩
  have ha₂_bd : ∀ t : ℝ, 0 ≤ a₂ t ∧ a₂ t ≤ 1 := fun t ↦
    ⟨le_min zero_le_one (add_nonneg (le_max_left 0 _) (le_max_left 0 _)), min_le_left _ _⟩
  have hb₁_bd : ∀ x : ℝ, 0 ≤ b₁ x ∧ b₁ x ≤ 1 := fun x ↦ by
    simpa only [b₁, sub_neg_eq_add] using tent_bounds (-1) x
  have hb₂_bd : ∀ x : ℝ, 0 ≤ b₂ x ∧ b₂ x ≤ 1 := fun x ↦ tent_bounds 1 x
  have hb₁_zero : ∀ x : ℝ, 0 ≤ x → b₁ x = 0 := fun x hx ↦ by
    dsimp only [b₁]; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  have hb₂_zero : ∀ x : ℝ, x ≤ 0 → b₂ x = 0 := fun x hx ↦ by
    dsimp only [b₂]; rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
  have hw_bd : ∀ t x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1 := fun t x ↦ by
    refine ⟨add_nonneg (mul_nonneg (ha₁_bd t).1 (hb₁_bd x).1)
      (mul_nonneg (ha₂_bd t).1 (hb₂_bd x).1), ?_⟩
    rcases le_total x 0 with hx | hx
    · dsimp only [w]; rw [hb₂_zero x hx, mul_zero, add_zero]
      exact (mul_le_mul (ha₁_bd t).2 (hb₁_bd x).2 (hb₁_bd x).1 (by norm_num)).trans (by norm_num)
    · dsimp only [w]; rw [hb₁_zero x hx, mul_zero, zero_add]
      exact (mul_le_of_le_one_left (hb₂_bd x).1 (ha₂_bd t).2).trans (hb₂_bd x).2
  have hw_tail : ∀ t x : ℝ, 2 ≤ x → w t x = 0 := fun t x hx ↦ by
    have h2 : b₂ x = 0 := by
      dsimp only [b₂]; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    dsimp only [w]; rw [hb₁_zero x (by linarith), h2, mul_zero, mul_zero, add_zero]
  have hw_lip : ∃ L : NNReal, LipschitzWith L (Function.uncurry w) := by
    have h1 := abs_mul_sub_mul_prod_le (f := a₁) (g := b₁)
      (Lf := 1) (Bf := 1 / 2) (Lg := 1) (Bg := 1)
      (fun t₁ t₂ ↦ (abs_min_const_sub_le (1 / 2) _ _).trans ((abs_max_zero_sub_le _ _).trans_eq
        (by rw [show (1 / 2 - t₁) - (1 / 2 - t₂) = -(t₁ - t₂) by ring, abs_neg, one_mul])))
      (fun t ↦ (abs_of_nonneg (ha₁_bd t).1).trans_le (ha₁_bd t).2)
      (fun x₁ x₂ ↦ by simpa only [b₁, sub_neg_eq_add, one_mul] using abs_tent_sub_le (-1) x₁ x₂)
      (fun x ↦ (abs_of_nonneg (hb₁_bd x).1).trans_le (hb₁_bd x).2) zero_le_one (by norm_num)
    have h2 := abs_mul_sub_mul_prod_le (f := a₂) (g := b₂)
      (Lf := 3 / 2) (Bf := 1) (Lg := 1) (Bg := 1)
      (fun t₁ t₂ ↦ by
        have hm1 := (abs_max_zero_sub_le (t₁ / 2) (t₂ / 2)).trans_eq (by
          rw [show t₁ / 2 - t₂ / 2 = (1 / 2) * (t₁ - t₂) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
        have hm2 := (abs_max_zero_sub_le (t₁ - 1 / 2) (t₂ - 1 / 2)).trans_eq
          (congrArg abs (sub_sub_sub_cancel_right t₁ t₂ (1 / 2)))
        refine (abs_min_const_sub_le 1 _ _).trans ?_
        rw [show (max 0 (t₁ / 2) + max 0 (t₁ - 1 / 2)) - (max 0 (t₂ / 2) + max 0 (t₂ - 1 / 2)) =
          (max 0 (t₁ / 2) - max 0 (t₂ / 2)) + (max 0 (t₁ - 1 / 2) - max 0 (t₂ - 1 / 2)) by ring]
        exact (abs_add_le _ _).trans (by linarith))
      (fun t ↦ (abs_of_nonneg (ha₂_bd t).1).trans_le (ha₂_bd t).2)
      (fun x₁ x₂ ↦ by simpa only [one_mul] using abs_tent_sub_le 1 x₁ x₂)
      (fun x ↦ (abs_of_nonneg (hb₂_bd x).1).trans_le (hb₂_bd x).2) (by norm_num) zero_le_one
    refine ⟨4, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat,
      uncurry_apply_pair, uncurry_apply_pair]
    dsimp only [w]
    rw [show (a₁ p₁.1 * b₁ p₁.2 + a₂ p₁.1 * b₂ p₁.2) - (a₁ p₂.1 * b₁ p₂.2 + a₂ p₂.1 * b₂ p₂.2) =
        (a₁ p₁.1 * b₁ p₁.2 - a₁ p₂.1 * b₁ p₂.2) + (a₂ p₁.1 * b₂ p₁.2 - a₂ p₂.1 * b₂ p₂.2) by ring]
    exact (abs_add_le _ _).trans (by linarith [h1 p₁ p₂, h2 p₁ p₂])
  obtain ⟨Lw, hw_lip_val⟩ := hw_lip
  have hw_cont : Continuous (Function.uncurry w) := hw_lip_val.continuous
  have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ (Lw : ℝ) * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa [Prod.dist_eq, Real.dist_eq] using hw_lip_val.dist_le_mul (τ, x₁) (τ, x₂)
  have hchar : ∀ t y s : ℝ, charLine V w t y s = y := fun t y s ↦ by
    have hbd := charLine_time_diff_le (LipschitzWith.const 0) hw_cont hw_space (M := 0)
      (fun _ _ ↦ by simp) t y s
    rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at hbd
  have hw_eval_0 : ∀ x : ℝ, w 0 x = (1 / 2) * b₁ x := fun x ↦ by dsimp only [w, a₁, a₂]; norm_num
  have hw_eval_half : ∀ x : ℝ, w (1 / 2) x = (1 / 4) * b₂ x := fun x ↦ by
    dsimp only [w, a₁, a₂]; norm_num
  have hw_eval_1 : ∀ x : ℝ, w 1 x = b₂ x := fun x ↦ by dsimp only [w, a₁, a₂]; norm_num
  have hg_eval : ∀ {t c p : ℝ}, (∀ y, 0 ≤ w t y ∧ w t y ≤ c) → p ∈ Icc (-2 : ℝ) 2 → w t p = c →
      truncTVAt V 0 0 w 2 t = 2 * c := fun hbd hp hwp ↦ by
    rw [truncTVAt_apply, hchar, show V 0 = 0 from rfl, zero_mul, add_zero]
    exact truncTotVar_two_eq (hw_tail _ 2 le_rfl) hbd hp hwp
  have hg0 : truncTVAt V 0 0 w 2 0 = 1 :=
    (hg_eval (c := 1 / 2) (p := -1) (fun y ↦ by rw [hw_eval_0]; exact
      ⟨mul_nonneg (by norm_num) (hb₁_bd y).1, by linarith [(hb₁_bd y).2]⟩)
      (by constructor <;> norm_num) (by rw [hw_eval_0]; simp [b₁])).trans (by norm_num)
  have hg_half : truncTVAt V 0 0 w 2 (1 / 2) = 1 / 2 :=
    (hg_eval (c := 1 / 4) (p := 1) (fun y ↦ by rw [hw_eval_half]; exact
      ⟨mul_nonneg (by norm_num) (hb₂_bd y).1, by linarith [(hb₂_bd y).2]⟩)
      (by constructor <;> norm_num) (by rw [hw_eval_half]; simp [b₂])).trans (by norm_num)
  have hg1 : truncTVAt V 0 0 w 2 1 = 2 :=
    (hg_eval (c := 1) (p := 1) (fun y ↦ by rw [hw_eval_1]; exact hb₂_bd y)
      (by constructor <;> norm_num) (by rw [hw_eval_1]; simp [b₂])).trans (by norm_num)
  refine ⟨hV_adm, hw_bd, hw_tail, ⟨Lw, hw_lip_val⟩, hg0, hg_half, hg1, fun x hx hmax ↦ ?_⟩
  have hx' : IsTruncGrid (-2) 2 x := by simpa [hchar, show V 0 = 0 from rfl] using hx
  have hx0_eq : x 0 = -1 := by
    rw [hg0, gridVariation_two_eq (hw_tail 0 2 le_rfl) hx', hw_eval_0,
      abs_of_nonneg (mul_nonneg (by norm_num) (hb₁_bd _).1)] at hmax
    have hb1_eq : b₁ (x 0) = 1 := by linarith
    dsimp only [b₁] at hb1_eq
    have hnonneg : 0 ≤ 1 - |x 0 + 1| := by
      by_contra hneg; rw [max_eq_left (by linarith)] at hb1_eq; norm_num at hb1_eq
    rw [max_eq_right hnonneg] at hb1_eq; linarith [abs_eq_zero.mp (by linarith : |x 0 + 1| = 0)]
  have hchar_grid : ∀ t : ℝ, (fun i ↦ charLine V w t (x i) 0) = x :=
    fun t ↦ funext fun i ↦ hchar _ _ _
  have hy_grid : ∀ t : ℝ, IsTruncGrid (charLine V w t (-2) 0) (2 + V 0 * t)
      (fun i ↦ charLine V w t (x i) 0) := fun t ↦ by
    rw [hchar_grid, hchar, show V 0 = 0 from rfl, zero_mul, add_zero]; exact hx'
  have hb2_x0 : b₂ (x 0) = 0 := by rw [hx0_eq]; dsimp only [b₂]; norm_num
  have hgrid_half : gridVariation 0 (w (1 / 2)) (fun i ↦ charLine V w (1 / 2) (x i) 0) = 0 := by
    rw [hchar_grid, gridVariation_two_eq (hw_tail (1 / 2) 2 le_rfl) hx', hw_eval_half, hb2_x0]
    norm_num
  have hgrid_1 : gridVariation 0 (w 1) (fun i ↦ charLine V w 1 (x i) 0) = 0 := by
    rw [hchar_grid, gridVariation_two_eq (hw_tail 1 2 le_rfl) hx', hw_eval_1, hb2_x0]; norm_num
  refine ⟨fun t _ ↦ ⟨hy_grid t, ?_⟩, by rw [hg_half, hgrid_half]; norm_num,
      by rw [hg1, hgrid_1]; norm_num⟩
  rw [truncTVAt_apply, truncTotVar_def]
  have hwt : Continuous (w t) := hw_cont.comp (continuous_const.prodMk continuous_id)
  have hab : charLine V w t (-2) 0 ≤ 2 + V 0 * t := by rw [hchar, show V 0 = 0 from rfl]; norm_num
  obtain ⟨_, _, _, hbdd, _⟩ := truncTotVar_eq_max_gridVariation 0 hwt hab (by norm_num : 0 < 2)
  exact le_csSup hbdd ⟨_, hy_grid t, rfl⟩

/-- **Illustration of frozen-time vs. material-derivative display** (`\eqref{e:f}` in
`\S\ref{s:heu}` and `\eqref{e:effe}` in `\S\ref{s:complete}`): this documents a harmless
proof-display typo in the source notes rather than a theorem-statement erratum. For
`w(t, x) = x + t` and `V = witnessV`, differentiating `t ↦ w(t_*, X(t, x, t_*))` at `t = t_*`
yields only the spatial advection term `∂_x w · V(w) = V(w(t_*, x))`, omitting the Eulerian
time derivative `∂_t w = 1`, whereas the true material-derivative evaluation
`t ↦ w(t, X(t, x, t_*))` (as formalized in `TVRegular.lean`) has derivative `1 + V(w(t_*, x))`. -/
theorem display_frozen_time_vs_material_deriv (t₀ x : ℝ) :
    let V : ℝ → ℝ := witnessV
    let w : ℝ → ℝ → ℝ := fun t y ↦ y + t
    IsAdmissibleVelocity V ∧
    HasDerivAt (fun t ↦ w t₀ (charLine V w t x t₀)) (V (w t₀ x)) t₀ ∧
    HasDerivAt (fun t ↦ w t (charLine V w t x t₀)) (1 + V (w t₀ x)) t₀ ∧
    deriv (fun t ↦ w t₀ (charLine V w t x t₀)) t₀ = V (w t₀ x) ∧
    deriv (fun t ↦ w t (charLine V w t x t₀)) t₀ = 1 + V (w t₀ x) ∧
    deriv (fun t ↦ w t (charLine V w t x t₀)) t₀ -
      deriv (fun t ↦ w t₀ (charLine V w t x t₀)) t₀ = 1 := by
  let V : ℝ → ℝ := witnessV
  let w : ℝ → ℝ → ℝ := fun t y ↦ y + t
  obtain ⟨K_V, hV_lip⟩ := isAdmissibleVelocity_witnessV.exists_lipschitzWith
  have hX : HasDerivAt (fun t ↦ charLine V w t x t₀) (V (w t₀ x)) t₀ := by
    simpa only [charLine_self] using charLine_hasDerivAt_of_lip hV_lip
      (show Continuous (Function.uncurry w) by
        change Continuous (fun p : ℝ × ℝ ↦ p.2 + p.1); fun_prop)
      (fun τ y₁ y₂ ↦ by dsimp only [w]; rw [one_mul, show (y₁ + τ) - (y₂ + τ) = y₁ - y₂ by ring])
      x t₀ t₀
  have hFrozen : HasDerivAt (fun t ↦ w t₀ (charLine V w t x t₀)) (V (w t₀ x)) t₀ :=
    hX.add_const t₀
  have hMat : HasDerivAt (fun t ↦ w t (charLine V w t x t₀)) (1 + V (w t₀ x)) t₀ := by
    rw [add_comm (1 : ℝ)]; exact hX.add (hasDerivAt_id t₀)
  refine ⟨isAdmissibleVelocity_witnessV, hFrozen, hMat, hFrozen.deriv, hMat.deriv, ?_⟩
  rw [hMat.deriv, hFrozen.deriv]; ring

end DisplayRemarks

end Papers.arxiv_2311_14528
