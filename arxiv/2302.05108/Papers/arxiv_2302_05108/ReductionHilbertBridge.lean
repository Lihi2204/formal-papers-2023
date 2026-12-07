module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v2), https://arxiv.org/abs/2302.05108v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.MultiphaseTheorem
public import Papers.arxiv_2302_05108.HilbertTransform

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# General Analytic Principal-Value Hilbert Transform Bridges

Establishes two general analytic Hilbert transform theorems used to obtain unconditional
statements for the `N`-soliton and pole-dynamics reductions of `arXiv:2302.05108v2`:

1. **`C^1` + outer-integrable equivalence**:
   `matsunoHilbertPV_eq_hilbertTransform_of_differentiableAt_of_integrableOn` equates Matsuno's
   principal value `matsunoHilbertPV` `(1.1b)` with the canonical `hilbertTransform`
   (`-Complex.hilbertTransformPV`) for any continuous function differentiable at `x` with outer
   integrable `(u y) / (y - x)`.
2. **Upper-half-plane `O(1/|z|)` evaluation**:
   `hasMatsunoHilbertPVAt_of_decay_upperHalfPlane` and
   `matsunoHilbertPV_eq_I_mul_of_decay_upperHalfPlane` evaluate
   `matsunoHilbertPV g x = {\rm i}\,g(x)` when `g` is continuous on `{\rm Im}\,z \ge 0`,
   holomorphic on `{\rm Im}\,z > 0`, differentiable at `x \in \mathbb{R}`, and satisfies
   `‖z‖ * ‖g z‖ \le C` on the closed upper half-plane.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory intervalIntegral Topology

public section

noncomputable section

/-! ### Part 1: `C^1` + `IntegrableOn` equivalence of `matsunoHilbertPV` and `hilbertTransform` -/

/-- If `f : ℝ → ℂ` is continuous and satisfies `(1 + |y|) * ‖f y‖ ≤ C`, then `f y / (y - x)`
is integrable on the outer region `{y | 1 ≤ |x - y|}`. -/
theorem integrableOn_div_sub_of_decay {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf_bd : ∀ y : ℝ, (1 + |y|) * ‖f y‖ ≤ C) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ f y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|} := by
  have hm : MeasurableSet {y : ℝ | 1 ≤ |x - y|} :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  have hcont : ContinuousOn (fun y : ℝ ↦ f y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|} := by
    refine hf_cont.continuousOn.div (by fun_prop) fun y (hy : 1 ≤ |x - y|) h0 ↦ ?_
    have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
    rw [abs_sub_comm, hre, abs_zero] at hy; linarith
  let K : ℝ := 3 * (1 + 4 * x ^ 2) * C
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K).integrableOn
    (hcont.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with y (hy : 1 ≤ |x - y|)
  have h1y_pos : 0 < 1 + |y| := by positivity
  have hxy_pos : 0 < |x - y| := by linarith
  have h1y2_pos : 0 < 1 + y ^ 2 := by positivity
  have hden_pos : 0 < (1 + |y|) * |x - y| := mul_pos h1y_pos hxy_pos
  have hpoly : 1 + y ^ 2 ≤ 3 * (1 + 4 * x ^ 2) * ((1 + |y|) * |x - y|) := by
    rcases le_or_gt |y| (2 * |x|) with hyx | hyx
    · have h1 : 1 + y ^ 2 ≤ 1 + 4 * x ^ 2 := by
        nlinarith [sq_abs y, sq_abs x, abs_nonneg y, abs_nonneg x]
      have hden1 : 1 ≤ (1 + |y|) * |x - y| := by nlinarith [abs_nonneg y]
      have h3 : 1 + 4 * x ^ 2 ≤ 3 * (1 + 4 * x ^ 2) := by nlinarith [sq_nonneg x]
      nlinarith [show 0 ≤ 3 * (1 + 4 * x ^ 2) by positivity]
    · have hxy_half : |y| ≤ 2 * |x - y| := by
        have htri := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm] at htri; linarith
      have hden1 : 1 ≤ (1 + |y|) * |x - y| := by nlinarith [abs_nonneg y]
      have hden2 : y ^ 2 ≤ 2 * ((1 + |y|) * |x - y|) := by
        calc y ^ 2 = |y| * |y| := by rw [← sq_abs y, sq]
          _ ≤ (1 + |y|) * (2 * |x - y|) :=
              mul_le_mul (by linarith) hxy_half (abs_nonneg y) (by positivity)
          _ = 2 * ((1 + |y|) * |x - y|) := by ring
      have h13 : 1 + y ^ 2 ≤ 3 * ((1 + |y|) * |x - y|) := by linarith
      have hmul : 1 ≤ 1 + 4 * x ^ 2 := by nlinarith [sq_nonneg x]
      nlinarith
  have hfy : ‖f y‖ ≤ C / (1 + |y|) := (le_div_iff₀ h1y_pos).mpr (by linarith [hf_bd y])
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc ‖f y‖ / |x - y|
      ≤ (C / (1 + |y|)) / |x - y| := div_le_div_of_nonneg_right hfy hxy_pos.le
    _ = C / ((1 + |y|) * |x - y|) := by rw [div_div]
    _ ≤ K * (1 + y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h1y2_pos, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        calc C * (1 + y ^ 2) ≤ C * (3 * (1 + 4 * x ^ 2) * ((1 + |y|) * |x - y|)) :=
              mul_le_mul_of_nonneg_left hpoly hC
          _ = K * ((1 + |y|) * |x - y|) := by dsimp only [K]; ring

/-- Equivalence of `matsunoHilbertPV` and `hilbertTransform` for any continuous function
differentiable at `x` whose quotient `(u y) / (y - x)` is integrable outside `{|x - y| < 1}`. -/
theorem matsunoHilbertPV_eq_hilbertTransform_of_differentiableAt_of_integrableOn
    {u : ℝ → ℂ} {x : ℝ} (hu : Continuous u) (hd : DifferentiableAt ℝ u x)
    (hint : IntegrableOn (fun y : ℝ ↦ u y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|}) :
    matsunoHilbertPV u x = hilbertTransform u x := by
  let f : ℝ → ℂ := fun y ↦ u y / ((y - x : ℝ) : ℂ)
  let g : ℝ → ℂ := fun y ↦ if y = x then deriv u x else (u y - u x) / ((y - x : ℝ) : ℂ)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro y₀
    by_cases hy₀ : y₀ = x
    · subst hy₀
      rw [← continuousWithinAt_compl_self]
      have hslope : Tendsto (slope u y₀) (𝓝[≠] y₀) (𝓝 (deriv u y₀)) := hd.hasDerivAt.tendsto_slope
      have hcong : Tendsto g (𝓝[≠] y₀) (𝓝 (deriv u y₀)) := by
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ y₀)
        dsimp only [g, slope]
        simp only [hy, ↓reduceIte, vsub_eq_sub, Complex.real_smul, Complex.ofReal_inv,
          Complex.ofReal_sub]; ring
      simpa [ContinuousWithinAt, g] using hcong
    · have hne : y₀ - x ≠ 0 := sub_ne_zero.mpr hy₀
      have hca : ContinuousAt (fun y : ℝ ↦ (u y - u x) / ((y - x : ℝ) : ℂ)) y₀ :=
        (hu.continuousAt.sub continuousAt_const).div
          ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt)
          (Complex.ofReal_ne_zero.mpr hne)
      refine hca.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hy₀] with y (hy : y ≠ x)
      simp [g, hy]
  have hodd_zero (δ : ℝ) :
      (∫ y in (x - 1)..(x - δ), u x / ((y - x : ℝ) : ℂ)) +
        (∫ y in (x + δ)..(x + 1), u x / ((y - x : ℝ) : ℂ)) = 0 := by
    have hL : (∫ y in (x - 1)..(x - δ), u x / ((y - x : ℝ) : ℂ)) =
        ∫ s in δ..1, u x / ((-s : ℝ) : ℂ) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun y : ℝ ↦ u x / ((y - x : ℝ) : ℂ)) x (a := δ) (b := 1)
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [sub_sub_cancel_left]
    have hL' : (∫ s in δ..1, u x / ((-s : ℝ) : ℂ)) = -∫ s in δ..1, u x / (s : ℂ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Complex.ofReal_neg, div_neg]
    have hR : (∫ y in (x + δ)..(x + 1), u x / ((y - x : ℝ) : ℂ)) =
        ∫ s in δ..1, u x / (s : ℂ) := by
      have h := intervalIntegral.integral_comp_add_left
        (fun y : ℝ ↦ u x / ((y - x : ℝ) : ℂ)) x (a := δ) (b := 1)
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [add_sub_cancel_left]
    rw [hL, hL', hR, neg_add_cancel]
  have htrunc {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
      (∫ y in {y : ℝ | δ ≤ |x - y|}, f y) =
        ((∫ y in (x - 1)..(x - δ), g y) + (∫ y in (x + δ)..(x + 1), g y)) +
          ∫ y in {y : ℝ | 1 ≤ |x - y|}, f y := by
    have hset : {y : ℝ | δ ≤ |x - y|} =
        (Set.Ioc (x - 1) (x - δ) ∪ Set.Ico (x + δ) (x + 1)) ∪ {y : ℝ | 1 ≤ |x - y|} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ico, le_abs]
      constructor
      · rintro (h | h)
        · rcases le_or_gt y (x - 1) with _ | _
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inl (Or.inl ⟨‹_›, by linarith⟩)
        · rcases le_or_gt (x + 1) y with _ | _
          · exact Or.inr (Or.inr (by linarith))
          · exact Or.inl (Or.inr ⟨by linarith, ‹_›⟩)
      · rintro ((⟨_, _⟩ | ⟨_, _⟩) | (h | h)) <;> [left; right; left; right] <;> linarith
    have hf_cont_Ioc : ContinuousOn f (Set.Icc (x - 1) (x - δ)) :=
      hu.continuousOn.div (by fun_prop) fun y hy h0 ↦ by
        have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
        linarith [hy.2]
    have hf_cont_Ico : ContinuousOn f (Set.Icc (x + δ) (x + 1)) :=
      hu.continuousOn.div (by fun_prop) fun y hy h0 ↦ by
        have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
        linarith [hy.1]
    have hi_L : IntegrableOn f (Set.Ioc (x - 1) (x - δ)) :=
      hf_cont_Ioc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi_R : IntegrableOn f (Set.Ico (x + δ) (x + 1)) :=
      hf_cont_Ico.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hdisj_LR : Disjoint (Set.Ioc (x - 1) (x - δ)) (Set.Ico (x + δ) (x + 1)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hdisj_all : Disjoint (Set.Ioc (x - 1) (x - δ) ∪ Set.Ico (x + δ) (x + 1))
        {y : ℝ | 1 ≤ |x - y|} :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico, Set.mem_ofPred_eq, le_abs]
          at hy1 hy2
        rcases hy1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy2 with _ | _ <;> linarith
    have hm1 : MeasurableSet {y : ℝ | 1 ≤ |x - y|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
    rw [hset, setIntegral_union hdisj_all hm1 (hi_L.union hi_R) hint,
      setIntegral_union hdisj_LR measurableSet_Ico hi_L hi_R]
    have hL_int : (∫ y in Set.Ioc (x - 1) (x - δ), f y) =
        (∫ y in (x - 1)..(x - δ), g y) + ∫ y in (x - 1)..(x - δ), u x / ((y - x : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x - δ),
        ← intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)]
      · refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hy
        have hne : y ≠ x := by linarith [hy.2]
        simp only [f, g, hne, ↓reduceIte]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact continuousOn_const.div (by fun_prop) fun y hy h0 ↦ by
          have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
          linarith [hy.2]
    have hR_int : (∫ y in Set.Ico (x + δ) (x + 1), f y) =
        (∫ y in (x + δ)..(x + 1), g y) + ∫ y in (x + δ)..(x + 1), u x / ((y - x : ℝ) : ℂ) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc (μ := volume) (x := x + δ) (y := x + 1),
        ← intervalIntegral.integral_of_le (by linarith : x + δ ≤ x + 1),
        ← intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)]
      · refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hy
        have hne : y ≠ x := by linarith [hy.1]
        simp only [f, g, hne, ↓reduceIte]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact continuousOn_const.div (by fun_prop) fun y hy h0 ↦ by
          have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
          linarith [hy.1]
    rw [hL_int, hR_int]
    linear_combination hodd_zero δ
  have hg_prim1 : Continuous fun b : ℝ ↦ ∫ y in (x - 1)..b, g y :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) (x - 1)
  have hg_prim2 : Continuous fun a : ℝ ↦ ∫ y in a..(x + 1), g y := by
    have hp : Continuous fun b : ℝ ↦ ∫ y in (x + 1)..b, g y :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) (x + 1)
    rw [show (fun a : ℝ ↦ ∫ y in a..(x + 1), g y) = fun a ↦ -∫ y in (x + 1)..a, g y from
      funext fun a ↦ intervalIntegral.integral_symm (x + 1) a]
    exact hp.neg
  have hlim_L : Tendsto (fun δ : ℝ ↦ ∫ y in (x - 1)..(x - δ), g y) (𝓝[>] 0)
      (𝓝 (∫ y in (x - 1)..x, g y)) := by
    have hc : Continuous fun δ : ℝ ↦ ∫ y in (x - 1)..(x - δ), g y :=
      hg_prim1.comp (continuous_const.sub continuous_id)
    simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun δ : ℝ ↦ ∫ y in (x + δ)..(x + 1), g y) (𝓝[>] 0)
      (𝓝 (∫ y in x..(x + 1), g y)) := by
    have hc : Continuous fun δ : ℝ ↦ ∫ y in (x + δ)..(x + 1), g y :=
      hg_prim2.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hadj : (∫ y in (x - 1)..x, g y) + ∫ y in x..(x + 1), g y = ∫ y in (x - 1)..(x + 1), g y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hlim_tot : Tendsto (fun δ : ℝ ↦ ∫ y in {y : ℝ | δ ≤ |x - y|}, f y) (𝓝[>] 0)
      (𝓝 ((∫ y in (x - 1)..(x + 1), g y) + ∫ y in {y : ℝ | 1 ≤ |x - y|}, f y)) := by
    have h0 := (hlim_L.add hlim_R).add_const (∫ y in {y : ℝ | 1 ≤ |x - y|}, f y)
    rw [hadj] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
    exact (htrunc hδ.1 hδ.2).symm
  exact matsunoHilbertPV_eq_hilbertTransform_of_integrable hu hint ⟨_, hlim_tot⟩

/-! ### Part 2: Upper-half-plane `O(1/|z|)` Hilbert evaluation -/

private noncomputable def rectOuterIntegral (h : ℂ → ℂ) (x R : ℝ) : ℂ :=
  (∫ u in (x - R)..(x + R), h ((u : ℂ) + (R : ℂ) * Complex.I)) -
    Complex.I * (∫ v in (0 : ℝ)..R, h (((x + R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) +
    Complex.I * (∫ v in (0 : ℝ)..R, h (((x - R : ℝ) : ℂ) + (v : ℂ) * Complex.I))

/-- Principal value evaluation `H g(x) = {\rm i} g(x)` for any function `g` continuous on
`{\rm Im}\,z \ge 0`, holomorphic on `{\rm Im}\,z > 0`, differentiable at `x \in \mathbb{R}`,
and decaying as `O(1 / |z|)` in the closed upper half-plane. -/
theorem hasMatsunoHilbertPVAt_of_decay_upperHalfPlane {g : ℂ → ℂ} {x : ℝ}
    (hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hg_at : DifferentiableAt ℂ g (x : ℂ))
    (hg_decay : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ * ‖g z‖ ≤ C) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ g (y : ℂ)) x (Complex.I * g (x : ℂ)) := by
  obtain ⟨C, hC⟩ := hg_decay
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀_bd : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ * ‖g z‖ ≤ C₀ :=
    fun z hz ↦ (hC z hz).trans (le_max_left C 0)
  let φ : ℂ → ℂ := fun z ↦ g z - g (x : ℂ) * (Complex.I / (z - (x : ℂ) + Complex.I))
  let h : ℂ → ℂ := fun z ↦ if z = (x : ℂ) then deriv φ (x : ℂ) else φ z / (z - (x : ℂ))
  have hden_ne {z : ℂ} (hz : 0 ≤ z.im) : z - (x : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.I_im,
      Complex.zero_im] at him
    linarith
  have hφ_x : φ (x : ℂ) = 0 := by
    dsimp only [φ]
    rw [sub_self, zero_add, div_self Complex.I_ne_zero, mul_one, sub_self]
  have hφ_cont : ContinuousOn φ {z : ℂ | 0 ≤ z.im} :=
    hg_cont.sub (continuousOn_const.mul (continuousOn_const.div
      ((continuous_id.sub continuous_const).add continuous_const).continuousOn
      fun _ hz ↦ hden_ne hz))
  have hφ_diff : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} :=
    hg_diff.sub ((differentiableOn_const _).mul ((differentiableOn_const _).div
      ((differentiable_id.sub (differentiable_const _)).add
        (differentiable_const _)).differentiableOn
      fun _ hz ↦ hden_ne (le_of_lt hz)))
  have hφ_at : DifferentiableAt ℂ φ (x : ℂ) := by
    refine hg_at.sub ((differentiableAt_const _).mul ((differentiableAt_const _).div ?_ ?_))
    · exact ((differentiableAt_id.sub (differentiableAt_const _)).add (differentiableAt_const _))
    · simp [Complex.I_ne_zero]
  have hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im} := by
    intro z₀ hz₀
    by_cases hzx : z₀ = (x : ℂ)
    · subst hzx
      have hat : ContinuousAt h (x : ℂ) := by
        rw [← continuousWithinAt_compl_self]
        have hslope := hφ_at.hasDerivAt.tendsto_slope
        have hcong : Tendsto h (𝓝[≠] (x : ℂ)) (𝓝 (deriv φ (x : ℂ))) := by
          refine hslope.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ (x : ℂ))
          dsimp only [h, slope]
          simp only [hz, ↓reduceIte, vsub_eq_sub, hφ_x, sub_zero, smul_eq_mul, div_eq_inv_mul]
        simpa [ContinuousWithinAt, h] using hcong
      exact hat.continuousWithinAt
    · have hc_div : ContinuousWithinAt (fun z ↦ φ z / (z - (x : ℂ))) {z : ℂ | 0 ≤ z.im} z₀ :=
        (hφ_cont z₀ hz₀).div (continuous_id.sub continuous_const).continuousWithinAt
          (sub_ne_zero.mpr hzx)
      refine hc_div.congr_of_eventuallyEq ?_ (by simp [h, hzx])
      have hmem : ({z : ℂ | z ≠ (x : ℂ)}) ∈ nhdsWithin z₀ {z : ℂ | 0 ≤ z.im} :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzx)
      filter_upwards [hmem] with z (hz : z ≠ (x : ℂ))
      simp [h, hz]
  have hh_cont_real : Continuous (fun y : ℝ ↦ h (y : ℂ)) :=
    hh_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp
  have hh_diff_open : DifferentiableOn ℂ h {z : ℂ | 0 < z.im} := by
    have heq : Set.EqOn h (fun z ↦ φ z / (z - (x : ℂ))) {z : ℂ | 0 < z.im} := by
      intro z (hz : 0 < z.im)
      have hzx : z ≠ (x : ℂ) := fun h0 ↦ by rw [h0, Complex.ofReal_im] at hz; exact lt_irrefl 0 hz
      simp [h, hzx]
    refine (hφ_diff.div (differentiable_id.sub (differentiable_const _)).differentiableOn
      fun z (hz : 0 < z.im) h0 ↦ ?_).congr heq
    have him := congrArg Complex.im h0
    dsimp only [Pi.sub_apply, id_eq] at him
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
    linarith
  have hrect_zero {R : ℝ} (hR : 0 < R) :
      (∫ y in (x - R)..(x + R), h (y : ℂ)) = rectOuterIntegral h x R := by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn h
      ((x - R : ℝ) : ℂ) ((x + R : ℝ) + (R : ℂ) * Complex.I)
      (by
        refine hh_cont.mono fun z hz ↦ ?_
        rw [Complex.mem_reProdIm] at hz
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          Set.uIcc_of_le hR.le, Set.mem_Icc] at hz
        exact hz.2.1)
      (by
        refine hh_diff_open.mono fun z hz ↦ ?_
        rw [Complex.mem_reProdIm] at hz
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          min_eq_left hR.le, max_eq_right hR.le, Set.mem_Ioo] at hz
        exact hz.2.1)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_mul, Complex.ofReal_zero, zero_add, smul_eq_mul] at hrect
    dsimp only [rectOuterIntegral]
    linear_combination hrect
  have hden_R_im (s : ℝ) : (s : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him
  have hden_x_im (y : ℝ) : ((y - x : ℝ) : ℂ) + Complex.I ≠ 0 := by
    simpa [Complex.ofReal_sub] using hden_R_im (y - x)
  have hinner {R : ℝ} (hR : 0 < R) :
      Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - δ), g (y : ℂ) / ((y - x : ℝ) : ℂ)) +
          (∫ y in (x + δ)..(x + R), g (y : ℂ) / ((y - x : ℝ) : ℂ)))) (𝓝[>] 0)
        (𝓝 ((Real.pi : ℂ)⁻¹ * (rectOuterIntegral h x R +
          g (x : ℂ) * (Complex.I * ((2 * Real.arctan R : ℝ) : ℂ))))) := by
    have hh_prim1 : Continuous fun b : ℝ ↦ ∫ y in (x - R)..b, h (y : ℂ) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hh_cont_real.intervalIntegrable a b) (x - R)
    have hh_prim2 : Continuous fun a : ℝ ↦ ∫ y in a..(x + R), h (y : ℂ) := by
      have hp : Continuous fun b : ℝ ↦ ∫ y in (x + R)..b, h (y : ℂ) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hh_cont_real.intervalIntegrable a b)
          (x + R)
      rw [show (fun a : ℝ ↦ ∫ y in a..(x + R), h (y : ℂ)) =
          fun a ↦ -∫ y in (x + R)..a, h (y : ℂ) from
        funext fun a ↦ intervalIntegral.integral_symm (x + R) a]
      exact hp.neg
    have hk_cont : Continuous (fun y : ℝ ↦ (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) :=
      continuous_const.div (by fun_prop) hden_x_im
    have hk_prim1 : Continuous fun b : ℝ ↦
        ∫ y in (x - R)..b, (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hk_cont.intervalIntegrable a b) (x - R)
    have hk_prim2 : Continuous fun a : ℝ ↦
        ∫ y in a..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) := by
      have hp : Continuous fun b : ℝ ↦
          ∫ y in (x + R)..b, (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hk_cont.intervalIntegrable a b) (x + R)
      rw [show (fun a : ℝ ↦ ∫ y in a..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) =
          fun a ↦ -∫ y in (x + R)..a, (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) from
        funext fun a ↦ intervalIntegral.integral_symm (x + R) a]
      exact hp.neg
    have hlim_h1 : Tendsto (fun δ : ℝ ↦ ∫ y in (x - R)..(x - δ), h (y : ℂ)) (𝓝[>] 0)
        (𝓝 (∫ y in (x - R)..x, h (y : ℂ))) := by
      have hc : Continuous fun δ : ℝ ↦ ∫ y in (x - R)..(x - δ), h (y : ℂ) :=
        hh_prim1.comp (continuous_const.sub continuous_id)
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_h2 : Tendsto (fun δ : ℝ ↦ ∫ y in (x + δ)..(x + R), h (y : ℂ)) (𝓝[>] 0)
        (𝓝 (∫ y in x..(x + R), h (y : ℂ))) := by
      have hc : Continuous fun δ : ℝ ↦ ∫ y in (x + δ)..(x + R), h (y : ℂ) :=
        hh_prim2.comp (continuous_const.add continuous_id)
      simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_h : Tendsto (fun δ : ℝ ↦
        (∫ y in (x - R)..(x - δ), h (y : ℂ)) + ∫ y in (x + δ)..(x + R), h (y : ℂ))
        (𝓝[>] 0) (𝓝 (rectOuterIntegral h x R)) := by
      have hadj : (∫ y in (x - R)..x, h (y : ℂ)) + ∫ y in x..(x + R), h (y : ℂ) =
          rectOuterIntegral h x R := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hh_cont_real.intervalIntegrable _ _)
          (hh_cont_real.intervalIntegrable _ _), hrect_zero hR]
      exact hadj ▸ hlim_h1.add hlim_h2
    have hlim_k1 : Tendsto (fun δ : ℝ ↦
        ∫ y in (x - R)..(x - δ), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) (𝓝[>] 0)
        (𝓝 (∫ y in (x - R)..x, (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I))) := by
      have hc : Continuous fun δ : ℝ ↦
          ∫ y in (x - R)..(x - δ), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) :=
        hk_prim1.comp (continuous_const.sub continuous_id)
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_k2 : Tendsto (fun δ : ℝ ↦
        ∫ y in (x + δ)..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) (𝓝[>] 0)
        (𝓝 (∫ y in x..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I))) := by
      have hc : Continuous fun δ : ℝ ↦
          ∫ y in (x + δ)..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) :=
        hk_prim2.comp (continuous_const.add continuous_id)
      simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hk_eval : (∫ y in (x - R)..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) =
        Complex.I * ((2 * Real.arctan R : ℝ) : ℂ) := by
      have hshift : (∫ y in (x - R)..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) =
          ∫ s in (-R)..R, (-1 : ℂ) / ((s : ℂ) + Complex.I) := by
        simpa [sub_sub_cancel_left, add_sub_cancel_left] using
          intervalIntegral.integral_comp_sub_right
            (fun s : ℝ ↦ (-1 : ℂ) / ((s : ℂ) + Complex.I)) x (a := x - R) (b := x + R)
      have hsplit : (∫ s in (-R)..R, (-1 : ℂ) / ((s : ℂ) + Complex.I)) =
          (∫ s in (-R)..R, ((-s / (s ^ 2 + 1) : ℝ) : ℂ)) +
            Complex.I * ∫ s in (-R)..R, ((1 / (s ^ 2 + 1) : ℝ) : ℂ) := by
        have hc1 : Continuous (fun s : ℝ ↦ ((-s / (s ^ 2 + 1) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (continuous_id.neg.div (by fun_prop) fun s ↦ ne_of_gt (by positivity))
        have hc2 : Continuous (fun s : ℝ ↦ Complex.I * ((1 / (s ^ 2 + 1) : ℝ) : ℂ)) :=
          continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.div (by fun_prop) fun s ↦ ne_of_gt (by positivity)))
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hden_neg : (s : ℂ) - Complex.I ≠ 0 := by
          intro h0; have him := congrArg Complex.im h0; simp at him
        have hmul : ((s : ℂ) + Complex.I) * ((s : ℂ) - Complex.I) = (s : ℂ) ^ 2 + 1 := by
          linear_combination -Complex.I_sq
        rw [← mul_div_mul_right (-1 : ℂ) _ hden_neg, hmul]
        push_cast; ring
      have hodd : (∫ s in (-R)..R, -s / (s ^ 2 + 1)) = 0 := by
        have h := intervalIntegral.integral_comp_neg
          (fun s : ℝ ↦ s / (s ^ 2 + 1)) (a := -R) (b := R)
        have h0 : (∫ s in (-R)..R, s / (s ^ 2 + 1)) = 0 := by
          simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at h
          linarith
        rw [show (fun s : ℝ ↦ -s / (s ^ 2 + 1)) = fun s ↦ -(s / (s ^ 2 + 1)) from
          funext fun s ↦ neg_div _ _, intervalIntegral.integral_neg, h0, neg_zero]
      have heven : (∫ s in (-R)..R, (1 : ℝ) / (s ^ 2 + 1)) = 2 * Real.arctan R := by
        have hc : Continuous (fun s : ℝ ↦ (1 : ℝ) / (s ^ 2 + 1)) :=
          continuous_const.div (by fun_prop) fun s ↦ ne_of_gt (by positivity)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ by simpa [add_comm] using Real.hasDerivAt_arctan s)
            (hc.intervalIntegrable _ _),
          Real.arctan_neg]; ring
      rw [hshift, hsplit, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
        hodd, heven, Complex.ofReal_zero, zero_add]
    have hlim_k : Tendsto (fun δ : ℝ ↦
        (∫ y in (x - R)..(x - δ), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) +
          ∫ y in (x + δ)..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I))
        (𝓝[>] 0) (𝓝 (Complex.I * ((2 * Real.arctan R : ℝ) : ℂ))) := by
      have hadj : (∫ y in (x - R)..x, (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) +
          ∫ y in x..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I) =
          Complex.I * ((2 * Real.arctan R : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hk_cont.intervalIntegrable _ _) (hk_cont.intervalIntegrable _ _), hk_eval]
      exact hadj ▸ hlim_k1.add hlim_k2
    have htot := ((hlim_h.add (hlim_k.const_mul (g (x : ℂ)))).const_mul (Real.pi : ℂ)⁻¹)
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
    have hodd_x :
        (∫ y in (x - R)..(x - δ), (1 : ℂ) / ((y - x : ℝ) : ℂ)) +
          ∫ y in (x + δ)..(x + R), (1 : ℂ) / ((y - x : ℝ) : ℂ) = 0 := by
      have hL : (∫ y in (x - R)..(x - δ), (1 : ℂ) / ((y - x : ℝ) : ℂ)) =
          ∫ s in δ..R, (1 : ℂ) / ((-s : ℝ) : ℂ) := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ (1 : ℂ) / ((y - x : ℝ) : ℂ)) x (a := δ) (b := R)
        rw [← h]; refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp [sub_sub_cancel_left]
      have hL' : (∫ s in δ..R, (1 : ℂ) / ((-s : ℝ) : ℂ)) = -∫ s in δ..R, (1 : ℂ) / (s : ℂ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [Complex.ofReal_neg, div_neg]
      have hR' : (∫ y in (x + δ)..(x + R), (1 : ℂ) / ((y - x : ℝ) : ℂ)) =
          ∫ s in δ..R, (1 : ℂ) / (s : ℂ) := by
        have h := intervalIntegral.integral_comp_add_left
          (fun y : ℝ ↦ (1 : ℂ) / ((y - x : ℝ) : ℂ)) x (a := δ) (b := R)
        rw [← h]; refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp [add_sub_cancel_left]
      rw [hL, hL', hR', neg_add_cancel]
    have hinv_int_L : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y - x : ℝ) : ℂ)) volume
        (x - R) (x - δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith [hδ.2])]
      exact continuousOn_const.div (by fun_prop) fun y hy h0 ↦ by
        have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
        linarith [hy.2, hδ.1]
    have hinv_int_R : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y - x : ℝ) : ℂ)) volume
        (x + δ) (x + R) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith [hδ.2])]
      exact continuousOn_const.div (by fun_prop) fun y hy h0 ↦ by
        have hre : y - x = 0 := Complex.ofReal_injective (by simpa using h0)
        linarith [hy.1, hδ.1]
    have hsplit_L : (∫ y in (x - R)..(x - δ), g (y : ℂ) / ((y - x : ℝ) : ℂ)) =
        (∫ y in (x - R)..(x - δ), h (y : ℂ)) +
          g (x : ℂ) * (∫ y in (x - R)..(x - δ), (1 : ℂ) / ((y - x : ℝ) : ℂ)) +
          g (x : ℂ) * (∫ y in (x - R)..(x - δ), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hh_cont_real.intervalIntegrable _ _)
          (hinv_int_L.const_mul _),
        ← intervalIntegral.integral_add ((hh_cont_real.intervalIntegrable _ _).add
          (hinv_int_L.const_mul _)) (hk_cont.intervalIntegrable _ _ |>.const_mul _)]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hδ.2])] at hy
      have hne : (y : ℂ) ≠ (x : ℂ) := Complex.ofReal_injective.ne (by linarith [hy.2, hδ.1])
      have hsub : ((y - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.2, hδ.1])
      have hden : (y : ℂ) - (x : ℂ) + Complex.I ≠ 0 := by
        simpa [Complex.ofReal_sub] using hden_x_im y
      dsimp only [h, φ]
      simp only [hne, ↓reduceIte]
      push_cast at hsub ⊢
      field_simp [hsub, hden]
      ring
    have hsplit_R : (∫ y in (x + δ)..(x + R), g (y : ℂ) / ((y - x : ℝ) : ℂ)) =
        (∫ y in (x + δ)..(x + R), h (y : ℂ)) +
          g (x : ℂ) * (∫ y in (x + δ)..(x + R), (1 : ℂ) / ((y - x : ℝ) : ℂ)) +
          g (x : ℂ) * (∫ y in (x + δ)..(x + R), (-1 : ℂ) / (((y - x : ℝ) : ℂ) + Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hh_cont_real.intervalIntegrable _ _)
          (hinv_int_R.const_mul _),
        ← intervalIntegral.integral_add ((hh_cont_real.intervalIntegrable _ _).add
          (hinv_int_R.const_mul _)) (hk_cont.intervalIntegrable _ _ |>.const_mul _)]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hδ.2])] at hy
      have hne : (y : ℂ) ≠ (x : ℂ) := Complex.ofReal_injective.ne (by linarith [hy.1, hδ.1])
      have hsub : ((y - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1, hδ.1])
      have hden : (y : ℂ) - (x : ℂ) + Complex.I ≠ 0 := by
        simpa [Complex.ofReal_sub] using hden_x_im y
      dsimp only [h, φ]
      simp only [hne, ↓reduceIte]
      push_cast at hsub ⊢
      field_simp [hsub, hden]
      ring
    rw [hsplit_L, hsplit_R]
    linear_combination -((Real.pi : ℂ)⁻¹ * g (x : ℂ) * hodd_x)
  have houter_zero : Tendsto (rectOuterIntegral h x) Filter.atTop (𝓝 0) := by
    let B : ℝ := 2 * C₀ + ‖g (x : ℂ)‖
    have hB : 0 ≤ B := by positivity
    have hbd : ∀ R : ℝ, 2 * |x| + 2 ≤ R → ‖rectOuterIntegral h x R‖ ≤ 4 * B / R := by
      intro R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg x]
      have hR_half : R / 2 ≤ R - |x| := by linarith
      have hh_bd {z : ℂ} (hz_im : 0 ≤ z.im) (hz_x : R ≤ ‖z - (x : ℂ)‖) : ‖h z‖ ≤ B / R ^ 2 := by
        have hzx : z ≠ (x : ℂ) := fun h0 ↦ by
          rw [h0, sub_self, norm_zero] at hz_x; linarith
        have hz_norm : R / 2 ≤ ‖z‖ := by
          have htri := norm_sub_le z (x : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith
        have hz_pos : 0 < ‖z‖ := by linarith
        have hg_bd : ‖g z‖ ≤ 2 * C₀ / R := by
          have := hC₀_bd z hz_im
          calc ‖g z‖ = (‖z‖ * ‖g z‖) / ‖z‖ := by field_simp [hz_pos.ne']
            _ ≤ C₀ / (R / 2) := div_le_div₀ hC₀_nonneg this (by positivity) hz_norm
            _ = 2 * C₀ / R := by ring
        have hden_ge : R ≤ ‖z - (x : ℂ) + Complex.I‖ := by
          have hsq : ‖z - (x : ℂ)‖ ^ 2 ≤ ‖z - (x : ℂ) + Complex.I‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.normSq_apply]
            simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, add_zero,
              Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.I_im, ← sq]
            nlinarith
          have : 0 ≤ ‖z - (x : ℂ) + Complex.I‖ := norm_nonneg _
          nlinarith
        have hφ_bd : ‖φ z‖ ≤ B / R := by
          dsimp only [φ]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_div, Complex.norm_I]
          have hq : 1 / ‖z - (x : ℂ) + Complex.I‖ ≤ 1 / R :=
            one_div_le_one_div_of_le hR_pos hden_ge
          calc ‖g z‖ + ‖g (x : ℂ)‖ * (1 / ‖z - (x : ℂ) + Complex.I‖)
              ≤ 2 * C₀ / R + ‖g (x : ℂ)‖ * (1 / R) := by gcongr
            _ = B / R := by dsimp only [B]; ring
        dsimp only [h]
        simp only [hzx, ↓reduceIte, norm_div]
        calc ‖φ z‖ / ‖z - (x : ℂ)‖ ≤ (B / R) / R := div_le_div₀ (by positivity) hφ_bd hR_pos hz_x
          _ = B / R ^ 2 := by ring
      have htop : ‖∫ u in (x - R)..(x + R), h ((u : ℂ) + (R : ℂ) * Complex.I)‖ ≤ 2 * B / R := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - R) (b := x + R)
          (C := B / R ^ 2) (f := fun u : ℝ ↦ h ((u : ℂ) + (R : ℂ) * Complex.I)) fun u _ ↦
            hh_bd (by simp [hR_pos.le]) (by
              have := Complex.abs_im_le_norm (((u : ℂ) + (R : ℂ) * Complex.I) - (x : ℂ))
              simpa [abs_of_pos hR_pos] using this)
        rw [show |(x + R) - (x - R)| = 2 * R by
          rw [show (x + R) - (x - R) = 2 * R by ring, abs_of_pos (by positivity)]] at hle
        exact hle.trans_eq (by field_simp [hR_pos.ne'])
      have hright :
          ‖Complex.I * ∫ v in (0 : ℝ)..R, h (((x + R : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B / R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
          (C := B / R ^ 2) (f := fun v : ℝ ↦ h (((x + R : ℝ) : ℂ) + (v : ℂ) * Complex.I))
          fun v hv ↦ by
            rw [Set.uIoc_of_le hR_pos.le, Set.mem_Ioc] at hv
            refine hh_bd (by simp [hv.1.le]) ?_
            have := Complex.abs_re_le_norm ((((x + R : ℝ) : ℂ) + (v : ℂ) * Complex.I) - (x : ℂ))
            simpa [abs_of_pos hR_pos] using this
        rw [sub_zero, abs_of_pos hR_pos] at hle
        exact hle.trans_eq (by field_simp [hR_pos.ne'])
      have hleft :
          ‖Complex.I * ∫ v in (0 : ℝ)..R, h (((x - R : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B / R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
          (C := B / R ^ 2) (f := fun v : ℝ ↦ h (((x - R : ℝ) : ℂ) + (v : ℂ) * Complex.I))
          fun v hv ↦ by
            rw [Set.uIoc_of_le hR_pos.le, Set.mem_Ioc] at hv
            refine hh_bd (by simp [hv.1.le]) ?_
            have := Complex.abs_re_le_norm ((((x - R : ℝ) : ℂ) + (v : ℂ) * Complex.I) - (x : ℂ))
            simpa [abs_neg, abs_of_pos hR_pos] using this
        rw [sub_zero, abs_of_pos hR_pos] at hle
        exact hle.trans_eq (by field_simp [hR_pos.ne'])
      dsimp only [rectOuterIntegral]
      rw [show (4 * B / R : ℝ) = 2 * B / R + B / R + B / R by ring]
      exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨2 * |x| + 2, hbd⟩) ?_)
    exact tendsto_const_nhds.div_atTop tendsto_id
  have harctan : Tendsto (fun R : ℝ ↦ (Real.pi : ℂ)⁻¹ * (rectOuterIntegral h x R +
      g (x : ℂ) * (Complex.I * ((2 * Real.arctan R : ℝ) : ℂ)))) Filter.atTop
      (𝓝 (Complex.I * g (x : ℂ))) := by
    have harct : Tendsto (fun R : ℝ ↦ (2 * Real.arctan R : ℝ)) Filter.atTop
        (𝓝 (2 * (Real.pi / 2))) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
    have hlim_rhs : Tendsto (fun R : ℝ ↦ (Real.pi : ℂ)⁻¹ * (rectOuterIntegral h x R +
        g (x : ℂ) * (Complex.I * ((2 * Real.arctan R : ℝ) : ℂ)))) Filter.atTop
        (𝓝 ((Real.pi : ℂ)⁻¹ * (0 + g (x : ℂ) * (Complex.I * ((2 * (Real.pi / 2) : ℝ) : ℂ))))) :=
      ((houter_zero.add (((Complex.continuous_ofReal.continuousAt.tendsto.comp harct).const_mul
        Complex.I).const_mul (g (x : ℂ)))).const_mul (Real.pi : ℂ)⁻¹)
    have heq : (Real.pi : ℂ)⁻¹ * (0 + g (x : ℂ) * (Complex.I * ((2 * (Real.pi / 2) : ℝ) : ℂ))) =
        Complex.I * g (x : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]; ring
    rwa [heq] at hlim_rhs
  rw [HasMatsunoHilbertPVAt_def]
  refine ⟨eventually_atTop.mpr ⟨1, fun R hR ↦ ⟨_, hinner (by linarith)⟩⟩, harctan.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hinner hR).limUnder_eq.symm

/-- Real-line principal value `matsunoHilbertPV (fun y ↦ g (y : ℂ)) x = {\rm i} g(x)` under
`O(1/|z|)` upper-half-plane decay. -/
theorem matsunoHilbertPV_eq_I_mul_of_decay_upperHalfPlane {g : ℂ → ℂ} {x : ℝ}
    (hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hg_at : DifferentiableAt ℂ g (x : ℂ))
    (hg_decay : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ * ‖g z‖ ≤ C) :
    matsunoHilbertPV (fun y : ℝ ↦ g (y : ℂ)) x = Complex.I * g (x : ℂ) :=
  (hasMatsunoHilbertPVAt_of_decay_upperHalfPlane hg_cont hg_diff hg_at hg_decay).eq

end

end

end Papers.arxiv_2302_05108
