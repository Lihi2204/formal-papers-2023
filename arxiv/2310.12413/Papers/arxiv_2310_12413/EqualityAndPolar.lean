module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12413.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Equality Rigidity, Classical LYZ Polar Inequality, and Radial-Splitting Counterexample

This module completes the formalization of Zengle Zhang and Jiazu Zhou, *An affine isoperimetric
inequality for log-concave functions* (`arXiv:2310.12413`, Section 1 `L111--156` and Section 5
`L863--931`):

1. **Infinite-product & `ℝ≥0∞` Main Theorem**: `functional_lyz_strict_of_polarSupportSup_eq_top`
   and `functional_lyz_polar_inequality_ennreal`.
2. **Simplex equality & polar rigidity**: `polarSupportSup_and_criticalPolarLevel_gauge_sub`,
   `functional_lyz_eq_of_isCenteredSimplex`, and `isCenteredSimplex_polar_of_functional_lyz_eq`.
3. **Classical LYZ polar inequality**: `lyz_polar_inequality`,
   `lyz_polar_eq_iff`.
4. **Repaired functional `iff` & radial-splitting counterexample (`README.md#formalization-notes`
   Discrepancy 2)**:
   `functional_lyz_eq_iff_gauge_of_const_on_support`, `radialSplitSimplexPotential`,
   `functional_lyz_equality_counterexample`, and `functional_lyz_equality_counterexample_dim2`.

## Main declarations

- `Papers.arxiv_2310_12413.functional_lyz_strict_of_polarSupportSup_eq_top`,
  `Papers.arxiv_2310_12413.functional_lyz_polar_inequality_ennreal`
- `Papers.arxiv_2310_12413.functional_lyz_eq_of_isCenteredSimplex`,
  `Papers.arxiv_2310_12413.isCenteredSimplex_polar_of_functional_lyz_eq`
- `Papers.arxiv_2310_12413.lyzPolarLowerBound`,
  `Papers.arxiv_2310_12413.lyz_polar_inequality`,
  `Papers.arxiv_2310_12413.lyz_polar_eq_iff`
- `Papers.arxiv_2310_12413.functional_lyz_eq_iff_gauge_of_const_on_support`
- `Papers.arxiv_2310_12413.radialSplitSimplexPotential`,
  `Papers.arxiv_2310_12413.functional_lyz_equality_counterexample`,
  `Papers.arxiv_2310_12413.functional_lyz_equality_counterexample_dim2`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 1 (`L111--156`) and
Section 5 (`L863--931`).

## Formalization Notes

Documents and resolves Discrepancy 2 (`L146`, `L863`): in the equality step of Theorem 5.1 (`L863`),
$\bar{h}_{n+1}(x) = (n + 1)^{-1/2}$ constrains $|x| / \varphi^*(x)$ rather than $\varphi^*(x)$
alone, permitting piecewise-homogeneous radial splittings over dual-simplex rays such as
`radialSplitSimplexPotential`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix Pointwise RealInnerProductSpace
  Topology

/-! ### 1. Strict infinite-product case (`polarSupportSup φ = ⊤`) and unconditional `ℝ≥0∞` form -/

/-- **Strict infinite-product theorem when `polarSupportSup φ = ⊤`** (`L154--155`): at $t = 0$,
$K_0(f^\circ) = \mathbb{R}^n$ has infinite volume ($n \ge 1$) and the Lebesgue mass of
$\Gamma_{-2} f$ is strictly positive, so the extended-real volume-mass product equals $\top$ and
strictly exceeds `functionalLyzLowerBound n`. -/
theorem functional_lyz_strict_of_polarSupportSup_eq_top {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (htop : polarSupportSup φ = ⊤) :
    criticalPolarLevel φ = 0 ∧
      volume (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) = ⊤ ∧
      0 < (∫⁻ x, ENNReal.ofReal (functionalLyzEllipsoid φ x)) ∧
      ENNReal.ofReal (functionalLyzLowerBound n) <
        volume (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
          ∫⁻ x, ENNReal.ofReal (functionalLyzEllipsoid φ x) := by
  let E := EuclideanSpace ℝ (Fin n)
  have ht0 : criticalPolarLevel φ = 0 := by simp [criticalPolarLevel_def, htop]
  have hvol_univ : volume (Set.univ : Set E) = ⊤ := by
    by_contra hne_top
    have hpos_u : 0 < volume (Set.univ : Set E) := isOpen_univ.measure_pos volume ⟨0, trivial⟩
    have hsmul_u : (2 : ℝ) • (Set.univ : Set E) = Set.univ :=
      Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨2⁻¹ • x, trivial, smul_inv_smul₀ two_ne_zero x⟩⟩
    have hhaar := Measure.addHaar_smul (volume : Measure E) (2 : ℝ) Set.univ
    rw [hsmul_u, finrank_euclideanSpace_fin, abs_pow, abs_of_pos two_pos] at hhaar
    have hv_pos : 0 < (volume (Set.univ : Set E)).toReal :=
      ENNReal.toReal_pos hpos_u.ne' hne_top
    have hreal := congrArg ENNReal.toReal hhaar
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ≤ 2 ^ n := le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos hn)
      exact_mod_cast this
    nlinarith
  have hmeas_lyz : Measurable (functionalLyzEllipsoid φ) := by
    have : IsFiniteMeasure (surfaceAreaMeasure φ) := (isFiniteMeasure_surfaceAreaMeasure hφ).1
    have hfun : functionalLyzEllipsoid φ = fun x : E ↦
        Real.exp (-(((n : ℝ) ^ 2 / (8 * firstVariation φ φ)) *
          ∫ y, |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹ ∂(surfaceAreaMeasure φ))) :=
      funext fun x ↦ by rw [functionalLyzEllipsoid_def, lyzExponent_def]
    rw [hfun]
    exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul
        (StronglyMeasurable.integral_prod_right'
          (f := fun p : E × E ↦ |⟪p.1, p.2⟫| ^ 2 * ((legendreTransform φ p.2).toReal)⁻¹)
          ((((continuous_abs.comp
            (continuous_fst.inner (𝕜 := ℝ) continuous_snd)).measurable).pow_const 2).mul
            (((lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv).comp
              measurable_snd)).stronglyMeasurable).measurable).neg)
  have hlint_pos : 0 < ∫⁻ x : E, ENNReal.ofReal (functionalLyzEllipsoid φ x) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hae0 := (lintegral_eq_zero_iff hmeas_lyz.ennreal_ofReal).mp hzero
    have hall_ne : ∀ x : E, ENNReal.ofReal (functionalLyzEllipsoid φ x) ≠ 0 := fun x ↦ by
      rw [functionalLyzEllipsoid_def]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have huniv0 : volume (Set.univ : Set E) = 0 := by
      have hset : {x : E | ENNReal.ofReal (functionalLyzEllipsoid φ x) ≠ 0} = Set.univ :=
        eq_univ_of_forall hall_ne
      rw [← hset]
      exact ae_iff.mp hae0
    rw [hvol_univ] at huniv0
    exact ENNReal.top_ne_zero huniv0
  have hvol_t : volume (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) = ⊤ := by
    rw [ht0, upperLevelSet_polarLogConcave_zero, hvol_univ]
  refine ⟨ht0, hvol_t, hlint_pos, ?_⟩
  rw [hvol_t, ENNReal.top_mul hlint_pos.ne']
  exact ENNReal.ofReal_lt_top

/-- **Unconditional extended-real (`ℝ≥0∞`) Main Theorem**: holds for every $n \ge 1$ and every
$f = e^{-\varphi} \in \mathrm{LC}_n$ with $\varphi^*(x) > 0$ ($x \ne 0$), covering both finite and
infinite `polarSupportSup φ`. -/
theorem functional_lyz_polar_inequality_ennreal {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x) :
    ENNReal.ofReal (functionalLyzLowerBound n) ≤
      volume (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
        ∫⁻ x, ENNReal.ofReal (functionalLyzEllipsoid φ x) := by
  by_cases htop : polarSupportSup φ = ⊤
  · exact (functional_lyz_strict_of_polarSupportSup_eq_top hn hφ htop).2.2.2.le
  · obtain ⟨ht, hint, hineq⟩ := functional_lyz_polar_inequality hn hφ hpos htop
    obtain ⟨hcpt, _⟩ := isCompact_and_convex_upperLevelSet_polarLogConcave hφ.convexOn ht
    rw [← ENNReal.ofReal_toReal hcpt.measure_lt_top.ne, ← measureReal_def,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ by rw [functionalLyzEllipsoid_def]; exact (Real.exp_pos _).le),
      ← totalMass_def, ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hineq

/-! ### 2. Linear-gauge critical level, simplex sufficiency, and unconditional polar rigidity -/

private lemma continuous_innerSupportFun {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Continuous K.innerSupportFun :=
  (LipschitzWith.of_dist_le_mul
    (K := ⟨sSup ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin n)))), K.sSup_norm_image_nonneg⟩)
    fun v w ↦ by
      rw [Real.dist_eq, dist_eq_norm, K.innerSupportFun_eq_supportFun_toDual,
        K.innerSupportFun_eq_supportFun_toDual]
      have h := K.abs_supportFun_sub_le
        (InnerProductSpace.toDual ℝ _ v) (InnerProductSpace.toDual ℝ _ w)
      rwa [← map_sub, LinearIsometryEquiv.norm_map] at h).continuous

/-- Exact evaluation of `polarSupportSup` and `criticalPolarLevel` on linear-gauge potentials
$\varphi(y) = \|y\|_K - c_0$ ($n \ge 1$, $K \in \mathcal{K}_o^n$, $c_0 > 0$):
- if $c_0 \ge 1$, `polarSupportSup φ = c₀` and `criticalPolarLevel φ = exp(-c₀)`;
- if $0 < c_0 < 1$, `polarSupportSup φ = ⊤` and `criticalPolarLevel φ = 0`. -/
theorem polarSupportSup_and_criticalPolarLevel_gauge_sub {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (1 ≤ c₀ →
      polarSupportSup (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - c₀) = (c₀ : EReal) ∧
        criticalPolarLevel (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - c₀) =
          Real.exp (-c₀) ∧
        upperLevelSet
          (polarLogConcave (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - c₀))
          (Real.exp (-c₀)) =
          (K.polarBody hK : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (c₀ < 1 →
      polarSupportSup (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - c₀) = ⊤ ∧
        criticalPolarLevel (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - c₀) = 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let g := gauge (K : Set E)
  let φ : E → ℝ := fun y ↦ g y - c₀
  have hφ : IsLogConcavePotential φ := (isLogConcavePotential_half_gauge_sq_and_sub K hK c₀).2
  let S_bdry : Set E := {z : E | K.innerSupportFun z = 1}
  have hS_closed : IsClosed S_bdry := isClosed_eq (continuous_innerSupportFun K) continuous_const
  have hsupp_sub : (surfaceAreaMeasure φ).support ⊆ S_bdry := by
    intro z hz
    by_contra hnot
    have hnull_vol : volume (gradient φ ⁻¹' S_bdryᶜ) = 0 := by
      have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
      have hae_in : ∀ᵐ y : E ∂volume, gradient φ y ∈ S_bdry := by
        filter_upwards [hne0_ae,
          ae_differentiableAt_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1] with y hy0 hd
        have hfd : HasFDerivAt φ (fderiv ℝ g y) y := hd.hasFDerivAt.sub_const c₀
        have hgrad_eq : gradient φ y = gradient g y := by
          apply ext_inner_right ℝ; intro v
          rw [inner_gradient_left, hfd.fderiv, ← inner_gradient_left]
        change K.innerSupportFun (gradient φ y) = 1
        rw [hgrad_eq]
        exact (gradient_gauge_properties K hK hy0 hd).2.1
      exact ae_iff.mp hae_in
    have hnull_μ : (surfaceAreaMeasure φ) S_bdryᶜ = 0 := by
      have hgrad_m : Measurable (gradient φ) := measurable_gradient φ
      rw [surfaceAreaMeasure_def, Measure.map_apply hgrad_m hS_closed.isOpen_compl.measurableSet,
        withDensity_apply _ (hS_closed.isOpen_compl.measurableSet.preimage hgrad_m)]
      exact setLIntegral_measure_zero _ _ hnull_vol
    exact notMem_support_of_isOpen_measure_zero hS_closed.isOpen_compl hnull_μ hnot hz
  have hsupp_ne : (surfaceAreaMeasure φ).support.Nonempty := by
    have : IsFiniteMeasure (surfaceAreaMeasure φ) := (isFiniteMeasure_surfaceAreaMeasure hφ).1
    have hpos_m : 0 < (surfaceAreaMeasure φ) Set.univ := by
      rw [surfaceAreaMeasure_def, Measure.map_apply (measurable_gradient φ) MeasurableSet.univ,
        preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hpos_vol : 0 < ∫ x : E, Real.exp (-φ x) := by
        rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hφ.integrable]
        have hsupp_e : Function.support (fun x : E ↦ Real.exp (-φ x)) = Set.univ :=
          Set.ext fun x ↦ by simp [(Real.exp_pos _).ne']
        rw [hsupp_e]
        exact isOpen_univ.measure_pos volume ⟨0, trivial⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hφ.integrable
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_pos.mpr hpos_vol
    obtain ⟨x₀, _, hx₀⟩ := Measure.nonempty_inter_support_of_pos hpos_m
    exact ⟨x₀, hx₀⟩
  have hmem_polar_iff : ∀ w : E, w ∈ K.polarBody hK ↔ K.innerSupportFun w ≤ 1 := fun w ↦ by
    rw [ConvexBody.mem_polarBody]
    exact ⟨fun h ↦ K.innerSupportFun_le_iff.mpr h,
      fun h y hy ↦ (K.inner_le_innerSupportFun w hy).trans h⟩
  have hsmul_supp : ∀ (r : ℝ), 0 ≤ r → ∀ x : E,
      K.innerSupportFun (r • x) = r * K.innerSupportFun x := fun r hr x ↦ by
    rw [K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual, map_smul,
      K.supportFun_smul_of_nonneg _ hr]
  constructor
  · intro hc1
    have hval : ∀ x ∈ (surfaceAreaMeasure φ).support,
        legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) = (c₀ : EReal) := by
      intro x hx
      have hx1 : K.innerSupportFun x = 1 := hsupp_sub hx
      have hx_pol : x ∈ K.polarBody hK := (hmem_polar_iff x).mpr hx1.le
      have hlt_x : legendreTransform φ x = (c₀ : EReal) := by
        dsimp [φ, g]; rw [legendreTransform_gauge_sub K hK c₀ x]; simp only [hx_pol, ↓reduceIte]
      rw [hlt_x, EReal.toReal_coe]
      have hx_sc : c₀⁻¹ • x ∈ K.polarBody hK := by
        rw [hmem_polar_iff, hsmul_supp c₀⁻¹ (inv_nonneg.mpr hc₀.le), hx1, mul_one]
        exact inv_le_one_of_one_le₀ hc1
      dsimp [φ, g]
      rw [legendreTransform_gauge_sub K hK c₀ (c₀⁻¹ • x)]; simp only [hx_sc, ↓reduceIte]
    have hsup_eq : polarSupportSup φ = (c₀ : EReal) := by
      rw [polarSupportSup_def]
      refine le_antisymm (iSup₂_le fun x hx ↦ (hval x hx).le) ?_
      obtain ⟨x₀, hx₀⟩ := hsupp_ne
      exact (hval x₀ hx₀).symm.trans_le
        (le_biSup (fun x ↦ legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x)) hx₀)
    have hcrit_eq : criticalPolarLevel φ = Real.exp (-c₀) := by
      rw [criticalPolarLevel_def, hsup_eq]
      simp only [EReal.coe_ne_top c₀, ↓reduceIte, EReal.toReal_coe]
    have hlevel_eq : upperLevelSet (polarLogConcave φ) (Real.exp (-c₀)) =
        (K.polarBody hK : Set E) := by
      ext z
      rw [mem_upperLevelSet_polarLogConcave_iff φ (Real.exp_pos (-c₀)), Real.log_exp, neg_neg]
      dsimp [φ, g]
      rw [legendreTransform_gauge_sub K hK c₀ z]
      by_cases hz : z ∈ K.polarBody hK
      · simp only [hz, ↓reduceIte, le_rfl, SetLike.mem_coe]
      · simp only [hz, ↓reduceIte, top_le_iff, EReal.coe_ne_top, SetLike.mem_coe]
    exact ⟨hsup_eq, hcrit_eq, hlevel_eq⟩
  · intro hlt1
    obtain ⟨x₀, hx₀⟩ := hsupp_ne
    have hx1 : K.innerSupportFun x₀ = 1 := hsupp_sub hx₀
    have hx_pol : x₀ ∈ K.polarBody hK := (hmem_polar_iff x₀).mpr hx1.le
    have hlt_x : legendreTransform φ x₀ = (c₀ : EReal) := by
      dsimp [φ, g]; rw [legendreTransform_gauge_sub K hK c₀ x₀]; simp only [hx_pol, ↓reduceIte]
    have hx_not_pol : c₀⁻¹ • x₀ ∉ K.polarBody hK := by
      rw [hmem_polar_iff, hsmul_supp c₀⁻¹ (inv_nonneg.mpr hc₀.le), hx1, mul_one, not_le]
      calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀.ne').symm
        _ < 1 * c₀⁻¹ := mul_lt_mul_of_pos_right hlt1 (inv_pos.mpr hc₀)
        _ = c₀⁻¹ := one_mul _
    have hval_top :
        legendreTransform φ (((legendreTransform φ x₀).toReal)⁻¹ • x₀) = ⊤ := by
      rw [hlt_x, EReal.toReal_coe]
      dsimp [φ, g]
      rw [legendreTransform_gauge_sub K hK c₀ (c₀⁻¹ • x₀)]; simp only [hx_not_pol, ↓reduceIte]
    have hsup_top : polarSupportSup φ = ⊤ := by
      rw [polarSupportSup_def, eq_top_iff, ← hval_top]
      exact le_biSup (fun x ↦ legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x)) hx₀
    exact ⟨hsup_top, by rw [criticalPolarLevel_def, hsup_top]; simp⟩

/-- Specialization of `polarSupportSup_and_criticalPolarLevel_gauge_sub` to $c_0 = 1$
(`f(x) = e^{-\|x\|_K + 1}`, `L146`). -/
theorem polarSupportSup_and_criticalPolarLevel_gauge_sub_one {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    polarSupportSup (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - 1) = 1 ∧
      criticalPolarLevel (fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - 1) =
        Real.exp (-1) := by
  obtain ⟨h1, _⟩ := polarSupportSup_and_criticalPolarLevel_gauge_sub hn K hK zero_lt_one
  obtain ⟨hs, hc, _⟩ := h1 le_rfl
  exact ⟨hs, hc⟩

/-- **Equality sufficiency in Theorem 5.1 (`L146`)**: if $K \subset \mathbb{R}^n$ ($n \ge 1$) is an
origin-centered simplex (`IsCenteredSimplex K`), then $f(x) = e^{-\|x\|_K + 1}$ has critical level
$t = e^{-1}$ and attains equality in `functional_lyz_polar_inequality`:
$$|K_t(f^\circ)| \, J(\Gamma_{-2} f) = C_{\mathrm{LYZ}}(n).$$ -/
theorem functional_lyz_eq_of_isCenteredSimplex {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK_simp : IsCenteredSimplex K) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - 1
    criticalPolarLevel φ = Real.exp (-1) ∧
      volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
        totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n := by
  intro φ
  have hK := zero_mem_interior_of_isCenteredSimplex hK_simp
  obtain ⟨_, hcrit⟩ := polarSupportSup_and_criticalPolarLevel_gauge_sub_one hn K hK
  refine ⟨hcrit, ?_⟩
  rw [hcrit, functionalLyzLowerBound_def]
  exact volume_polar_mul_totalMass_lyz_of_isCenteredSimplex hn hK_simp

/-- **Unconditional polar-simplex rigidity in Theorem 5.1**: whenever `polarSupportSup φ ≠ ⊤`
(equivalently `0 < criticalPolarLevel φ`) and equality
$|K_t(f^\circ)| \, J(\Gamma_{-2} f) = C_{\mathrm{LYZ}}(n)$ holds at
$t = \mathrm{criticalPolarLevel}\,\varphi$, the polar level body $K_t(f^\circ)$ is an
origin-centered simplex (`IsCenteredSimplex`). -/
theorem isCenteredSimplex_polar_of_functional_lyz_eq {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x)
    (hfin : polarSupportSup φ ≠ ⊤)
    (heq : volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
      totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n) :
    ∃ K_pol : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (K_pol : Set (EuclideanSpace ℝ (Fin n))) =
        upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ) ∧
      IsCenteredSimplex K_pol := by
  obtain ⟨_, hiff, hbound⟩ := criticalPolarLevel_nonneg_and_bound hφ
  have ht : 0 < criticalPolarLevel φ := hiff.mp hfin
  exact (functional_lyz_polar_inequality_of_level hn hφ hpos ht (hbound ht)).2.2 heq

/-! ### 3. Classical Lutwak--Yang--Zhang Polar Inequality -/

/-- Sharp right-hand side constant of the classical Lutwak--Yang--Zhang polar inequality
(`\label{In.LYZpolar}`, `L111--116`):
$$C_{\mathrm{LYZ}}^{\mathrm{geom}}(n)
  = \frac{(n + 1)^{(n+1)/2} \omega_n}{n! \, n^{n/2}}.$$ -/
def lyzPolarLowerBound (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * unitBallVolume n /
    ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2))

/-- Definitional unfolding of `lyzPolarLowerBound`. -/
theorem lyzPolarLowerBound_def (n : ℕ) :
    lyzPolarLowerBound n =
      ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * unitBallVolume n /
        ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) := by
  rfl

private lemma functionalLyzLowerBound_eq_mul_lyzPolarLowerBound {n : ℕ} (hn : 1 ≤ n) :
    functionalLyzLowerBound n =
      (((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) *
        lyzPolarLowerBound n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h8n : ((8 : ℝ) / n) ^ ((n : ℝ) / 2) =
      (8 : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) :=
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 8) hn_pos.le ((n : ℝ) / 2)
  have hnpow : (n : ℝ) ^ n = (n : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
      Real.rpow_natCast]
  have hnhalf_ne : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [functionalLyzLowerBound_def, lyzPolarLowerBound_def, h8n, hnpow]
  field_simp [hnhalf_ne, hfac_ne]

/-- **Lutwak--Yang--Zhang polar inequality (`\label{In.LYZpolar}`, `L111--116`, `L915--930`)**:
for every $n \ge 1$ and every origin-interior convex body $K \in \mathcal{K}_o^n$,
$$\frac{(n + 1)^{(n+1)/2} \omega_n}{n! \, n^{n/2}}
  \le |K^\circ| \, |\Gamma_{-2} K|.$$ -/
theorem lyz_polar_inequality {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    lyzPolarLowerBound n ≤
      volume.real (K.polarBody hK : Set (EuclideanSpace ℝ (Fin n))) *
        volume.real (lyzEllipsoidBody K hK : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let φ : E → ℝ := fun y ↦ gauge (K : Set E) y - 1
  have hφ : IsLogConcavePotential φ := (isLogConcavePotential_half_gauge_sq_and_sub K hK 1).2
  have hpos : ∀ x : E, x ≠ 0 → 0 < legendreTransform φ x := fun x _ ↦ by
    dsimp [φ]; rw [legendreTransform_gauge_sub K hK 1 x]
    split_ifs <;> [exact_mod_cast zero_lt_one; exact EReal.zero_lt_top]
  obtain ⟨hs, hc, hlev⟩ :=
    (polarSupportSup_and_criticalPolarLevel_gauge_sub hn K hK zero_lt_one).1 le_rfl
  have hfin : polarSupportSup φ ≠ ⊤ := by rw [hs]; exact EReal.coe_ne_top 1
  obtain ⟨_, _, hineq⟩ := functional_lyz_polar_inequality hn hφ hpos hfin
  rw [hc, hlev, (totalMass_functionalLyzEllipsoid_gauge_sub_one hn K hK).2,
    functionalLyzLowerBound_eq_mul_lyzPolarLowerBound hn] at hineq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac_pos : 0 < ((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hn_pos) _)
      (Real.Gamma_pos_of_pos (by positivity))
  have hineq' : (((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) *
      lyzPolarLowerBound n ≤
      (((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) *
        (volume.real (K.polarBody hK : Set E) *
          volume.real (lyzEllipsoidBody K hK : Set E)) := by linarith
  exact le_of_mul_le_mul_left hineq' hfac_pos

/-- **Full equality characterization for the Lutwak--Yang--Zhang polar inequality**
(`\label{In.LYZpolar}`, `L115--116`, `L929--930`): for every $n \ge 1$ and $K \in \mathcal{K}_o^n$,
$|K^\circ| \, |\Gamma_{-2} K| = C_{\mathrm{LYZ}}^{\mathrm{geom}}(n)$ if and only if $K$ is an
origin-centered simplex (`IsCenteredSimplex K`). -/
theorem lyz_polar_eq_iff {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    volume.real (K.polarBody hK : Set (EuclideanSpace ℝ (Fin n))) *
      volume.real (lyzEllipsoidBody K hK : Set (EuclideanSpace ℝ (Fin n))) =
      lyzPolarLowerBound n ↔ IsCenteredSimplex K := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  constructor
  · intro heq
    let φ : E → ℝ := fun y ↦ gauge (K : Set E) y - 1
    have hφ : IsLogConcavePotential φ := (isLogConcavePotential_half_gauge_sq_and_sub K hK 1).2
    have hpos : ∀ x : E, x ≠ 0 → 0 < legendreTransform φ x := fun x _ ↦ by
      dsimp [φ]; rw [legendreTransform_gauge_sub K hK 1 x]
      split_ifs <;> [exact_mod_cast zero_lt_one; exact EReal.zero_lt_top]
    obtain ⟨hs, hc, hlev⟩ :=
      (polarSupportSup_and_criticalPolarLevel_gauge_sub hn K hK zero_lt_one).1 le_rfl
    have hfin : polarSupportSup φ ≠ ⊤ := by rw [hs]; exact EReal.coe_ne_top 1
    have heq_func : volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
        totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n := by
      rw [hc, hlev, (totalMass_functionalLyzEllipsoid_gauge_sub_one hn K hK).2,
        functionalLyzLowerBound_eq_mul_lyzPolarLowerBound hn, ← heq]
      ring
    obtain ⟨K_pol, hK_pol_set, hK_pol_simp⟩ :=
      isCenteredSimplex_polar_of_functional_lyz_eq hn hφ hpos hfin heq_func
    rw [hc, hlev] at hK_pol_set
    have hK_pol_eq : K_pol = K.polarBody hK := ConvexBody.ext hK_pol_set
    rw [← isCenteredSimplex_polarBody_iff K hK, ← hK_pol_eq]
    exact hK_pol_simp
  · intro hK_simp
    rw [lyzPolarLowerBound_def]
    exact lyz_polar_volume_product_of_isCenteredSimplex hn hK_simp

/-! ### 4. Repaired Functional Equality `iff` (`L863--931`) -/

private lemma ae_gradient_mem_support_surfaceAreaMeasure {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      gradient φ y ∈ (surfaceAreaMeasure φ).support := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set E := {y : E | gradient φ y ∉ (surfaceAreaMeasure φ).support}
  have hμ0 : (surfaceAreaMeasure φ) (surfaceAreaMeasure φ).supportᶜ = 0 :=
    ae_iff.mp (surfaceAreaMeasure φ).support_mem_ae
  rw [surfaceAreaMeasure_apply hφ Measure.isClosed_support.isOpen_compl.measurableSet] at hμ0
  have hint0 : ∫ y in A, Real.exp (-φ y) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hμ0) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    hφ.integrable.integrableOn).mp hint0
  have huniv : {y : E | (fun z ↦ Real.exp (-φ z)) y ≠ 0} = Set.univ :=
    eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
  have hvolA : volume A = 0 := by
    have h1 := ae_iff.mp hae0
    change (volume.restrict A) {y : E | (fun z ↦ Real.exp (-φ z)) y ≠ 0} = 0 at h1
    rwa [huniv, Measure.restrict_apply_univ] at h1
  exact ae_iff.mpr hvolA

/-- Total mass of $\Gamma_{-2}(e^{-\|\cdot\|_K + c_0})$ (`L894`):
$$J\!\left(\Gamma_{-2}(e^{-\|\cdot\|_K + c_0})\right)
  = c_0^n \left(\frac{8}{n}\right)^{n/2} \Gamma\!\left(\frac{n}{2} + 1\right) |\Gamma_{-2} K|.$$ -/
theorem totalMass_functionalLyzEllipsoid_gauge_sub {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    totalMass (functionalLyzEllipsoid
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - c₀)) =
      c₀ ^ n * ((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
        volume.real (lyzEllipsoidBody K hK : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0L := zero_mem_interior_lyzEllipsoidBody K hK
  have hrad := integral_exp_neg_mul_gauge_sq (lyzEllipsoidBody K hK) h0L
    (c := (n : ℝ) / (8 * c₀ ^ 2)) (div_pos hn_pos (by positivity))
  have heq : functionalLyzEllipsoid (fun y : E ↦ gauge (K : Set E) y - c₀) =
      fun x : E ↦
        Real.exp (-((n : ℝ) / (8 * c₀ ^ 2)) * gauge (lyzEllipsoidBody K hK : Set E) x ^ 2) := by
    ext x
    rw [functionalLyzEllipsoid_def, lyzExponent_gauge_sub hn K hK hc₀ x]
    congr 1; ring
  have hpow : ((n : ℝ) / (8 * c₀ ^ 2)) ^ (-(n : ℝ) / 2) =
      c₀ ^ n * ((8 : ℝ) / n) ^ ((n : ℝ) / 2) := by
    have hc_eq : (n : ℝ) / (8 * c₀ ^ 2) = ((n : ℝ) / 8) * (c₀ ^ 2)⁻¹ := by ring
    rw [hc_eq, Real.mul_rpow (by positivity) (by positivity),
      neg_div, Real.rpow_neg (div_nonneg hn_pos.le (by norm_num)),
      ← Real.inv_rpow (div_nonneg hn_pos.le (by norm_num)), inv_div,
      Real.inv_rpow (sq_nonneg c₀), ← Real.rpow_neg (sq_nonneg c₀), neg_neg,
      ← Real.rpow_natCast c₀ 2, ← Real.rpow_mul hc₀.le,
      show (2 : ℕ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring,
      Real.rpow_natCast c₀ n, mul_comm]
  rw [heq, totalMass_def, hrad.2, hpow]

/-- **Repaired equality characterization in Theorem 5.1 (`L863--931`)**: for $n \ge 1$ and
$f = e^{-\varphi} \in \mathrm{LC}_n$ with $\varphi^*(x) > 0$ ($x \ne 0$) and
$\varphi(y) > \varphi(0)$ ($y \ne 0$), if $\varphi^*$ is constant on
$\mathrm{supp}(\mu_f) \setminus \{0\}$ (`hconst`), then finite-level equality in Theorem 5.1 holds
if and only if $\varphi(y) = \|y\|_K - 1$ for an origin-centered simplex $K$. -/
theorem functional_lyz_eq_iff_gauge_of_const_on_support {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x)
    (hgt : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → φ 0 < φ y)
    (hconst : ∃ c₀ : ℝ, ∀ x ∈ (surfaceAreaMeasure φ).support,
      x ≠ 0 → legendreTransform φ x = (c₀ : EReal)) :
    polarSupportSup φ ≠ ⊤ ∧
      volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
        totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n ↔
      ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        IsCenteredSimplex K ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          φ y = gauge (K : Set (EuclideanSpace ℝ (Fin n))) y - 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  constructor
  · rintro ⟨hfin, heq⟩
    obtain ⟨c₀, hc₀_supp⟩ := hconst
    have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hgood_ae : ∀ᵐ y : E ∂volume,
        y ≠ 0 ∧ DifferentiableAt ℝ φ y ∧ gradient φ y ∈ (surfaceAreaMeasure φ).support := by
      filter_upwards [hne0_ae, ae_differentiableAt_of_convexOn_univ hφ.convexOn,
        ae_gradient_mem_support_surfaceAreaMeasure hφ] with y hy0 hd hsupp
      exact ⟨hy0, hd, hsupp⟩
    have hgrad_ne0 : ∀ y : E, y ≠ 0 → DifferentiableAt ℝ φ y → gradient φ y ≠ 0 := by
      intro y hy0 hd hg0
      have hfy := inner_le_add_legendreTransform φ 0 (gradient φ y)
      rw [legendreTransform_gradient_eq hφ.convexOn hd, hg0, inner_zero_left, inner_zero_right,
        zero_sub, ← EReal.coe_add] at hfy
      have hreal : (0 : ℝ) ≤ φ 0 + -φ y := EReal.coe_le_coe_iff.mp hfy
      linarith [hgt y hy0]
    have hex_y : ∃ y : E,
        y ≠ 0 ∧ DifferentiableAt ℝ φ y ∧ gradient φ y ∈ (surfaceAreaMeasure φ).support := by
      by_contra hall
      push Not at hall
      refine (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
        (measure_mono_null (fun y _ ↦ ?_) (ae_iff.mp hgood_ae))
      rintro ⟨hy0, hd, hs⟩; exact hall y hy0 hd hs
    obtain ⟨y₀, hy₀_ne, hd_y₀, hs_y₀⟩ := hex_y
    have hc₀_pos : 0 < c₀ := by
      have h1 := hpos (gradient φ y₀) (hgrad_ne0 y₀ hy₀_ne hd_y₀)
      rw [hc₀_supp _ hs_y₀ (hgrad_ne0 y₀ hy₀_ne hd_y₀)] at h1
      exact EReal.coe_pos.mp h1
    have hae_euler : ∀ᵐ y : E ∂volume, φ y = ⟪y, gradient φ y⟫ - c₀ := by
      filter_upwards [hgood_ae] with y ⟨hy0, hd, hs⟩
      have hlt := legendreTransform_gradient_eq hφ.convexOn hd
      rw [hc₀_supp _ hs (hgrad_ne0 y hy0 hd), EReal.coe_eq_coe_iff] at hlt
      linarith
    obtain ⟨K, hK, hφ_eq⟩ := exists_convexBody_gauge_sub_of_ae_gradient_eq hφ.convexOn hgt hae_euler
    have hφ_fun : φ = fun y : E ↦ gauge (K : Set E) y - c₀ := funext hφ_eq
    obtain ⟨hge1, hlt1⟩ := polarSupportSup_and_criticalPolarLevel_gauge_sub hn K hK hc₀_pos
    have hc₀_ge1 : 1 ≤ c₀ := by
      by_contra hnot
      push Not at hnot
      exact hfin (hφ_fun ▸ (hlt1 hnot).1)
    obtain ⟨_, hcrit, hlev⟩ := hge1 hc₀_ge1
    rw [hφ_fun, hcrit, hlev, totalMass_functionalLyzEllipsoid_gauge_sub hn K hK hc₀_pos,
      functionalLyzLowerBound_eq_mul_lyzPolarLowerBound hn] at heq
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set F_n : ℝ := ((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)
    have hFn_pos : 0 < F_n := mul_pos
      (Real.rpow_pos_of_pos (div_pos (by norm_num) hn_pos) _)
      (Real.Gamma_pos_of_pos (by positivity))
    have hP_ge := lyz_polar_inequality hn K hK
    have hlb_pos : 0 < lyzPolarLowerBound n := by
      rw [lyzPolarLowerBound_def]
      have := unitBallVolume_pos n; have : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr
        (Nat.factorial_pos n)
      positivity
    have heq_rearr : c₀ ^ n *
        (volume.real (K.polarBody hK : Set E) * volume.real (lyzEllipsoidBody K hK : Set E)) =
        lyzPolarLowerBound n := by
      apply mul_left_cancel₀ hFn_pos.ne'; dsimp [F_n] at heq ⊢; linarith
    have hc₀_le1 : c₀ ≤ 1 := by
      by_contra hgt1; push Not at hgt1
      have h1 := lt_mul_of_one_lt_left hlb_pos (one_lt_pow₀ hgt1 (by omega : n ≠ 0))
      have h2 := mul_le_mul_of_nonneg_left hP_ge (pow_nonneg hc₀_pos.le n)
      linarith
    have hc₀_eq1 : c₀ = 1 := le_antisymm hc₀_le1 hc₀_ge1
    rw [hc₀_eq1, one_pow, one_mul] at heq_rearr
    exact ⟨K, (lyz_polar_eq_iff hn K hK).mp heq_rearr, fun y ↦ by rw [hφ_eq y, hc₀_eq1]⟩
  · rintro ⟨K, hK_simp, hφ_eq⟩
    have hφ_fun : φ = fun y : E ↦ gauge (K : Set E) y - 1 := funext hφ_eq
    rw [hφ_fun]
    have hK := zero_mem_interior_of_isCenteredSimplex hK_simp
    obtain ⟨hs, _⟩ := polarSupportSup_and_criticalPolarLevel_gauge_sub_one hn K hK
    exact ⟨by rw [hs]; exact EReal.coe_ne_top 1,
      (functional_lyz_eq_of_isCenteredSimplex hn hK_simp).2⟩

/-! ### 5. Radial-Splitting Counterexample (`README.md#formalization-notes` Discrepancy 2) -/

/-- Piecewise-radial convex potential over the canonical origin-centered simplex $\Delta_c^n$:
$$\varphi(y) = \max(\|y\|_{\Delta_c^n} - 1, \, 2\|y\|_{\Delta_c^n} - 2).$$
For every $n \ge 1$, $f = e^{-\varphi} \in \mathrm{LC}_n$ attains exact equality in Theorem 5.1 at
$t = e^{-1}$, while $\varphi^*$ takes both values $1$ and $2$ on
$\mathrm{supp}(\mu_f) \setminus \{0\}$ and $\varphi$ is not of the form $\|y\|_K - c_0$. -/
def radialSplitSimplexPotential (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (gauge (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) y - 1)
    (2 * gauge (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) y - 2)

/-- Definitional unfolding of `radialSplitSimplexPotential`. -/
theorem radialSplitSimplexPotential_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    radialSplitSimplexPotential n y =
      max (gauge (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) y - 1)
        (2 * gauge (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) y - 2) := by
  rfl

private lemma pow_mul_exp_neg_two_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ k * Real.exp (-2 * s) ≤ (k : ℝ) ^ k * Real.exp (-s) := by
  have h1 : s ^ k ≤ (k : ℝ) ^ k * Real.exp s := by
    cases k with
    | zero =>
      simp only [pow_zero, one_mul]
      exact Real.one_le_exp hs
    | succ m =>
      set K_r : ℝ := ((m + 1 : ℕ) : ℝ)
      have hK_pos : 0 < K_r := by positivity
      have hdiv_le : s / K_r ≤ Real.exp (s / K_r) :=
        le_trans (by linarith) (Real.add_one_le_exp (s / K_r))
      have hpow_le : (s / K_r) ^ (m + 1) ≤ (Real.exp (s / K_r)) ^ (m + 1) :=
        pow_le_pow_left₀ (div_nonneg hs hK_pos.le) hdiv_le (m + 1)
      rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hK_pos.ne'] at hpow_le
      have hmul := (div_le_iff₀ (pow_pos hK_pos _)).mp hpow_le
      rwa [mul_comm] at hmul
  calc s ^ k * Real.exp (-2 * s)
      = (s ^ k * Real.exp (-s)) * Real.exp (-s) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((k : ℝ) ^ k) * Real.exp (-s) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc s ^ k * Real.exp (-s)
            ≤ ((k : ℝ) ^ k * Real.exp s) * Real.exp (-s) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (k : ℝ) ^ k := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              mul_one]

private lemma integrableOn_pow_mul_exp_two_sub_two (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (2 - 2 * s)) (Ioi u) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi u) := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u
  have hmeas : Measurable (fun s : ℝ ↦ s ^ k * Real.exp (2 - 2 * s)) :=
    (measurable_id.pow_const k).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.sub (measurable_const.mul measurable_id)))
  refine ((hbase.const_mul (Real.exp 2 * (k : ℝ) ^ k))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_trans hu (le_of_lt hs)
  rw [Real.norm_of_nonneg (by positivity), show 2 - 2 * s = 2 + (-2 * s) by ring, Real.exp_add]
  calc s ^ k * (Real.exp 2 * Real.exp (-2 * s))
      = Real.exp 2 * (s ^ k * Real.exp (-2 * s)) := by ring
    _ ≤ Real.exp 2 * ((k : ℝ) ^ k * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_two_le k hs0) (Real.exp_pos 2).le
    _ = Real.exp 2 * (k : ℝ) ^ k * Real.exp (-s) := by ring

private lemma legendreTransform_radialSplitSimplexPotential {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) :
    let Δ := canonicalCenteredSimplex n
    let s := Δ.innerSupportFun z
    legendreTransform (radialSplitSimplexPotential n) z =
      if s ≤ 1 then (1 : EReal) else if s ≤ 2 then (s : EReal) else ⊤ := by
  intro Δ s
  let hΔ := zero_mem_interior_canonicalCenteredSimplex n
  let g := gauge (Δ : Set (EuclideanSpace ℝ (Fin n)))
  have hs_nn : 0 ≤ s := by
    simpa using Δ.inner_le_innerSupportFun z (interior_subset hΔ)
  have hinner_bound : ∀ y : EuclideanSpace ℝ (Fin n), ⟪y, z⟫ ≤ g y * s := fun y ↦ by
    by_cases hy0 : y = 0
    · simp [hy0, g]
    · have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hΔ).mpr hy0
      have hw_mem : (g y)⁻¹ • y ∈ Δ := by
        change (g y)⁻¹ • y ∈ (Δ : Set (EuclideanSpace ℝ (Fin n)))
        have hgw : g ((g y)⁻¹ • y) ≤ 1 := by
          dsimp [g]
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgy_pos.le), smul_eq_mul,
            inv_mul_cancel₀ hgy_pos.ne']
        have hm := (ConvexBody.gauge_le_iff_mem_smul hΔ zero_lt_one).mp hgw
        rwa [one_smul] at hm
      have hle := Δ.inner_le_innerSupportFun z hw_mem
      have hid : ⟪y, z⟫ = g y * ⟪(g y)⁻¹ • y, z⟫ := by
        rw [real_inner_smul_left, mul_inv_cancel_left₀ hgy_pos.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_left hle hgy_pos.le
  obtain ⟨w, hwΔ, hw_max⟩ := Δ.isCompact.exists_isMaxOn Δ.nonempty
    ((continuous_id.inner (𝕜 := ℝ)
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ z)).continuousOn)
  have hsupp_w : ⟪w, z⟫ = s :=
    le_antisymm (Δ.innerSupportFun_le_iff.mpr fun x hx ↦ by simpa using hw_max hx)
      (Δ.inner_le_innerSupportFun z hwΔ) |> fun h ↦ h.symm
  have hgw_le1 : g w ≤ 1 :=
    (ConvexBody.gauge_le_iff_mem_smul hΔ zero_lt_one).mpr (by rw [one_smul]; exact hwΔ)
  have hub : s ≤ 2 → ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪y, z⟫ - radialSplitSimplexPotential n y ≤ max 1 s := fun hs2 y ↦ by
    have h1 := hinner_bound y
    have hgy0 : 0 ≤ g y := gauge_nonneg y
    have hm1 : 1 ≤ max 1 s := le_max_left 1 s
    have hms : s ≤ max 1 s := le_max_right 1 s
    dsimp [radialSplitSimplexPotential]
    by_cases hgy1 : g y ≤ 1
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]; nlinarith
  rw [legendreTransform_apply]
  split_ifs with hs1 hs2
  · refine le_antisymm (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr
        ((hub (hs1.trans one_le_two) y).trans_eq (max_eq_left hs1))) ?_
    refine le_trans ?_
      (le_iSup (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((⟪y, z⟫ - radialSplitSimplexPotential n y : ℝ) : EReal)) 0)
    simp [radialSplitSimplexPotential]
  · push Not at hs1
    have hgw_eq1 : g w = 1 :=
      le_antisymm hgw_le1 (by have hle := hinner_bound w; rw [hsupp_w] at hle; nlinarith)
    refine le_antisymm (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr
        ((hub hs2 y).trans_eq (max_eq_right hs1.le))) ?_
    refine le_trans ?_
      (le_iSup (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((⟪y, z⟫ - radialSplitSimplexPotential n y : ℝ) : EReal)) w)
    rw [EReal.coe_le_coe_iff, hsupp_w]
    dsimp [radialSplitSimplexPotential]
    change s ≤ s - max (g w - 1) (2 * g w - 2)
    rw [hgw_eq1]; norm_num
  · push Not at hs1 hs2
    have hgw_eq1 : g w = 1 := by
      have hle := hinner_bound w
      rw [hsupp_w] at hle
      exact le_antisymm hgw_le1 (by nlinarith)
    by_contra hne_top
    have hne_bot : (⨆ y : EuclideanSpace ℝ (Fin n),
        ((⟪y, z⟫ - radialSplitSimplexPotential n y : ℝ) : EReal)) ≠ ⊥ := by
      intro hb
      have hle := le_iSup (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((⟪y, z⟫ - radialSplitSimplexPotential n y : ℝ) : EReal)) 0
      rw [hb, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    lift (⨆ y : EuclideanSpace ℝ (Fin n),
      ((⟪y, z⟫ - radialSplitSimplexPotential n y : ℝ) : EReal)) to ℝ using ⟨hne_top, hne_bot⟩
      with M hM
    let r : ℝ := max 1 ((max 0 M + 1) / (s - 2))
    have hr_ge1 : 1 ≤ r := le_max_left _ _
    have hle_M := le_iSup (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((⟪y, z⟫ - radialSplitSimplexPotential n y : ℝ) : EReal)) (r • w)
    rw [← hM, EReal.coe_le_coe_iff, real_inner_smul_left, hsupp_w] at hle_M
    have hgrw : g (r • w) = r := by
      dsimp only [g] at hgw_eq1 ⊢
      rw [gauge_smul_of_nonneg (zero_le_one.trans hr_ge1), smul_eq_mul, hgw_eq1, mul_one]
    have hφ_rw : radialSplitSimplexPotential n (r • w) = 2 * r - 2 := by
      rw [radialSplitSimplexPotential]
      change max (g (r • w) - 1) (2 * g (r • w) - 2) = 2 * r - 2
      rw [hgrw]
      exact max_eq_right (by linarith)
    rw [hφ_rw] at hle_M
    have hr_lb : (max 0 M + 1) / (s - 2) ≤ r := le_max_right _ _
    have hmul : max 0 M + 1 ≤ r * (s - 2) := (div_le_iff₀ (by linarith)).mp hr_lb
    have hM_le : M ≤ max 0 M := le_max_right 0 M
    linarith

private lemma volume_gauge_lt_canonical {n : ℕ} {s : ℝ} (hs : 0 < s) :
    volume {y : EuclideanSpace ℝ (Fin n) |
      gauge (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) y < s} =
      ENNReal.ofReal (s ^ n) *
        volume (canonicalCenteredSimplex n : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Δ := canonicalCenteredSimplex n
  let hΔ := zero_mem_interior_canonicalCenteredSimplex n
  have hle_set : {y : E | gauge (Δ : Set E) y ≤ s} = s • (Δ : Set E) := by
    ext y; exact ConvexBody.gauge_le_iff_mem_smul hΔ hs
  have hint_sub : interior (s • (Δ : Set E)) ⊆ {y : E | gauge (Δ : Set E) y < s} := by
    intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    by_cases hy0 : y = 0
    · subst hy0; simpa using hs
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hgy_pos : 0 < gauge (Δ : Set E) y := (ConvexBody.gauge_pos_iff hΔ).mpr hy0
      set lam : ℝ := 1 + δ / (2 * ‖y‖)
      have hlam_gt : 1 < lam := lt_add_of_pos_right 1 (by positivity)
      have hmem_ball : lam • y ∈ Metric.ball y δ := by
        rw [Metric.mem_ball, dist_eq_norm, show lam • y - y = (δ / (2 * ‖y‖)) • y by
          dsimp [lam]; module, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by field_simp [hy_pos.ne']
        linarith
      have hle_s : gauge (Δ : Set E) (lam • y) ≤ s := by
        change lam • y ∈ {z : E | gauge (Δ : Set E) z ≤ s}
        rw [hle_set]
        exact hball hmem_ball
      rw [gauge_smul_of_nonneg (zero_lt_one.trans hlam_gt).le, smul_eq_mul] at hle_s
      exact lt_of_lt_of_le (lt_mul_of_one_lt_left hgy_pos hlam_gt) hle_s
  have hlt_sub : {y : E | gauge (Δ : Set E) y < s} ⊆ s • (Δ : Set E) := fun y hy ↦ by
    have hlt : gauge (Δ : Set E) y < s := hy
    rw [← hle_set]; exact hlt.le
  have hnull_diff : volume ((s • (Δ : Set E)) \ interior (s • (Δ : Set E))) = 0 := by
    have hsub_fr : (s • (Δ : Set E)) \ interior (s • (Δ : Set E)) ⊆
        frontier (s • (Δ : Set E)) := fun y ⟨hy1, hy2⟩ ↦ ⟨subset_closure hy1, hy2⟩
    exact measure_mono_null hsub_fr ((Δ.convex.smul s).addHaar_frontier volume)
  have hvol_eq : volume {y : E | gauge (Δ : Set E) y < s} = volume (s • (Δ : Set E)) := by
    refine le_antisymm (measure_mono hlt_sub) ?_
    calc volume (s • (Δ : Set E))
        = volume (interior (s • (Δ : Set E)) ∪
            ((s • (Δ : Set E)) \ interior (s • (Δ : Set E)))) :=
          congrArg volume (union_sdiff_cancel interior_subset).symm
      _ ≤ volume (interior (s • (Δ : Set E))) +
            volume ((s • (Δ : Set E)) \ interior (s • (Δ : Set E))) :=
          measure_union_le _ _
      _ = volume (interior (s • (Δ : Set E))) := by rw [hnull_diff, add_zero]
      _ ≤ volume {y : E | gauge (Δ : Set E) y < s} := measure_mono hint_sub
  rw [hvol_eq, Measure.addHaar_smul_of_nonneg volume hs.le, finrank_euclideanSpace_fin]

/-- **Counterexample to the unconditional functional `iff` in Theorem 5.1**
(`README.md#formalization-notes` Discrepancy 2, `L146`, `L863`): for every dimension $n \ge 1$,
$\varphi = \mathrm{radialSplitSimplexPotential}\,n$ satisfies every hypothesis of Theorem 5.1 (as
well as $\varphi(y) > \varphi(0)$ for all $y \ne 0$), has finite `polarSupportSup φ = 1` and
`criticalPolarLevel φ = exp(-1)`, and achieves exact equality
$$|K_t(f^\circ)| \, J(\Gamma_{-2} f) = C_{\mathrm{LYZ}}(n),$$
yet $\varphi^*$ takes both values $1$ and $2$ on $\mathrm{supp}(\mu_f) \setminus \{0\}$ and
$\varphi$ is not of the form $y \mapsto \|y\|_K - c_0$ for any set $K \subseteq \mathbb{R}^n$ and
constant $c_0 \in \mathbb{R}$. -/
theorem functional_lyz_equality_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let φ := radialSplitSimplexPotential n
    IsLogConcavePotential φ ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → φ 0 < φ y) ∧
      polarSupportSup φ = 1 ∧
      criticalPolarLevel φ = Real.exp (-1) ∧
      volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
        totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n ∧
      ((∃ x₁ ∈ (surfaceAreaMeasure φ).support, x₁ ≠ 0 ∧ legendreTransform φ x₁ = 1) ∧
        (∃ x₂ ∈ (surfaceAreaMeasure φ).support, x₂ ≠ 0 ∧ legendreTransform φ x₂ = 2)) ∧
      ¬ ∃ (K : Set (EuclideanSpace ℝ (Fin n))) (c₀ : ℝ),
          ∀ y : EuclideanSpace ℝ (Fin n), φ y = gauge K y - c₀ := by
  intro φ
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Δ := canonicalCenteredSimplex n
  let hΔ := zero_mem_interior_canonicalCenteredSimplex n
  let g := gauge (Δ : Set E)
  have hg_conv := (convexOn_and_lipschitz_gauge Δ hΔ).1
  have hg_cont : Continuous g := continuous_of_convexOn_univ hg_conv
  -- 1. `IsLogConcavePotential φ`
  have hφ1 : IsLogConcavePotential (fun y : E ↦ g y - 1) :=
    (isLogConcavePotential_half_gauge_sq_and_sub Δ hΔ 1).2
  have hconv2 : ConvexOn ℝ Set.univ (fun y : E ↦ 2 * g y - 2) := by
    have hsm := hφ1.convexOn.smul (zero_le_two : (0 : ℝ) ≤ 2)
    refine hsm.congr fun y _ ↦ ?_
    simp [smul_eq_mul]; ring
  have hφ_conv : ConvexOn ℝ Set.univ φ := hφ1.convexOn.sup hconv2
  have hφ_int : Integrable (fun y : E ↦ Real.exp (-φ y)) volume := by
    have hcont : Continuous (fun y : E ↦ Real.exp (-φ y)) :=
      Real.continuous_exp.comp (continuous_of_convexOn_univ hφ_conv).neg
    refine hφ1.integrable.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_max_left (g y - 1) (2 * g y - 2)))
  have hφ : IsLogConcavePotential φ := isLogConcavePotential_iff.mpr ⟨hφ_conv, hφ_int⟩
  -- 2. `hpos` and `hgt`
  have hpos : ∀ x : E, x ≠ 0 → 0 < legendreTransform φ x := fun x _ ↦ by
    dsimp [φ]
    rw [legendreTransform_radialSplitSimplexPotential x]
    split_ifs with hs1 hs2
    · exact_mod_cast zero_lt_one
    · push Not at hs1; exact EReal.coe_pos.mpr (zero_lt_one.trans hs1)
    · exact EReal.zero_lt_top
  have hgt : ∀ y : E, y ≠ 0 → φ 0 < φ y := fun y hy0 ↦ by
    have hφ0 : φ 0 = -1 := by simp [φ, radialSplitSimplexPotential]
    have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hΔ).mpr hy0
    have hle : g y - 1 ≤ φ y := le_max_left _ _
    linarith
  -- 3. Shell structure, `volume {g = 1} = 0`, and a.e. gradient formulas on `U₁` & `U₂`
  have hvol_g1 : volume {y : E | g y = 1} = 0 := by
    have hdiff_eq : {y : E | g y = 1} = (Δ : Set E) \ {y : E | g y < 1} := by
      ext y
      have hm : y ∈ (Δ : Set E) ↔ g y ≤ 1 := by
        have h1 := ConvexBody.gauge_le_iff_mem_smul hΔ zero_lt_one (x := y)
        rw [one_smul] at h1; exact h1.symm
      simp only [mem_ofPred_eq, Set.mem_sdiff, hm, not_lt]
      exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
    have hsub : {y : E | g y < 1} ⊆ (Δ : Set E) := fun y hy ↦ by
      have hm := ConvexBody.gauge_le_iff_mem_smul hΔ zero_lt_one (x := y)
      rw [one_smul] at hm
      exact hm.mp (le_of_lt hy)
    have hlt_vol := volume_gauge_lt_canonical (n := n) zero_lt_one
    rw [one_pow, ENNReal.ofReal_one, one_mul] at hlt_vol
    rw [hdiff_eq,
      measure_sdiff hsub (measurableSet_lt hg_cont.measurable measurable_const).nullMeasurableSet
        (hlt_vol.trans_lt Δ.isCompact.measure_lt_top).ne,
      hlt_vol, tsub_self]
  have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    rw [ae_iff]; simp
  have hg_ne1_ae : ∀ᵐ y : E ∂volume, g y ≠ 1 := ae_iff.mpr (by simpa [compl_ofPred] using hvol_g1)
  let U₁ : Set E := {y : E | 0 < g y ∧ g y < 1}
  let U₂ : Set E := {y : E | 1 < g y}
  have hU₁_open : IsOpen U₁ := (isOpen_lt continuous_const hg_cont).inter
    (isOpen_lt hg_cont continuous_const)
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const hg_cont
  have hU₁_grad : ∀ y ∈ U₁, DifferentiableAt ℝ g y →
      gradient φ y = gradient g y ∧ Δ.innerSupportFun (gradient φ y) = 1 ∧
        (legendreTransform φ (gradient φ y)).toReal = 1 := by
    intro y hy hd
    have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0, U₁, g] at hy
    have heq_nhds : φ =ᶠ[𝓝 y] fun z : E ↦ g z - 1 := by
      refine eventuallyEq_of_mem (hU₁_open.mem_nhds hy) fun z hz ↦ ?_
      dsimp [φ, radialSplitSimplexPotential, g]
      exact max_eq_left (by linarith [hz.2])
    have hfd : HasFDerivAt φ (fderiv ℝ g y) y :=
      (hd.hasFDerivAt.sub_const 1).congr_of_eventuallyEq heq_nhds
    have hgr : gradient φ y = gradient g y := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hfd.fderiv, ← inner_gradient_left]
    have hs1 : Δ.innerSupportFun (gradient φ y) = 1 := by
      rw [hgr]; exact (gradient_gauge_properties Δ hΔ hy0 hd).2.1
    have hlt1 : (legendreTransform φ (gradient φ y)).toReal = 1 := by
      dsimp [φ]
      rw [legendreTransform_radialSplitSimplexPotential, hs1]
      simp only [le_rfl, ↓reduceIte, EReal.toReal_one]
    exact ⟨hgr, hs1, hlt1⟩
  have hU₂_grad : ∀ y ∈ U₂, DifferentiableAt ℝ g y →
      gradient φ y = (2 : ℝ) • gradient g y ∧ Δ.innerSupportFun (gradient φ y) = 2 ∧
        (legendreTransform φ (gradient φ y)).toReal = 2 := by
    intro y hy hd
    have hy1 : 1 < g y := hy
    have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0, g] at hy1; linarith
    have heq_nhds : φ =ᶠ[𝓝 y] fun z : E ↦ (2 : ℝ) * g z - 2 := by
      refine eventuallyEq_of_mem (hU₂_open.mem_nhds hy) fun z hz ↦ ?_
      have hz1 : 1 < g z := hz
      dsimp [φ, radialSplitSimplexPotential, g]
      exact max_eq_right (by linarith)
    have hfd : HasFDerivAt φ ((2 : ℝ) • fderiv ℝ g y) y :=
      (((hd.hasFDerivAt.const_smul (2 : ℝ)).sub_const 2).congr_of_eventuallyEq
        (heq_nhds.trans (Eventually.of_forall fun z ↦ by simp [smul_eq_mul])))
    have hgr : gradient φ y = (2 : ℝ) • gradient g y := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hfd.fderiv, smul_apply, real_inner_smul_left, ← inner_gradient_left,
        smul_eq_mul]
    have hs2 : Δ.innerSupportFun (gradient φ y) = 2 := by
      rw [hgr, Δ.innerSupportFun_eq_supportFun_toDual, map_smul,
        Δ.supportFun_smul_of_nonneg _ zero_le_two, ← Δ.innerSupportFun_eq_supportFun_toDual,
        (gradient_gauge_properties Δ hΔ hy0 hd).2.1, mul_one]
    have hlt2 : (legendreTransform φ (gradient φ y)).toReal = 2 := by
      dsimp [φ]
      rw [legendreTransform_radialSplitSimplexPotential, hs2]
      simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte, EReal.toReal_coe]
    exact ⟨hgr, hs2, hlt2⟩
  -- 4. Support of `surfaceAreaMeasure φ`: in `{s ≤ 2}` and meets `{s = 1}` & `{s = 2}`
  have hsupp_le2 : ∀ z ∈ (surfaceAreaMeasure φ).support, Δ.innerSupportFun z ≤ 2 := by
    intro z hz
    by_contra hgt2
    push Not at hgt2
    let V_gt2 : Set E := {w : E | 2 < Δ.innerSupportFun w}
    have hV_open : IsOpen V_gt2 := isOpen_lt continuous_const (continuous_innerSupportFun Δ)
    have hnull_vol : volume (gradient φ ⁻¹' V_gt2) = 0 := by
      have hae_le2 : ∀ᵐ y : E ∂volume, gradient φ y ∉ V_gt2 := by
        filter_upwards [hne0_ae, hg_ne1_ae, ae_differentiableAt_of_convexOn_univ hg_conv]
          with y hy0 hne1 hd
        have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hΔ).mpr hy0
        change ¬ (2 < Δ.innerSupportFun (gradient φ y))
        rcases lt_trichotomy (g y) 1 with hlt1 | heq1 | hgt1
        · rw [(hU₁_grad y ⟨hgy_pos, hlt1⟩ hd).2.1]; norm_num
        · exact absurd heq1 hne1
        · rw [(hU₂_grad y hgt1 hd).2.1]; norm_num
      have hset : gradient φ ⁻¹' V_gt2 = {a : E | ¬gradient φ a ∉ V_gt2} := by ext a; simp; rfl
      rw [hset]; exact ae_iff.mp hae_le2
    have hnull_μ : (surfaceAreaMeasure φ) V_gt2 = 0 := by
      have hgrad_m : Measurable (gradient φ) := measurable_gradient φ
      rw [surfaceAreaMeasure_def, Measure.map_apply hgrad_m hV_open.measurableSet,
        withDensity_apply _ (hV_open.measurableSet.preimage hgrad_m)]
      exact setLIntegral_measure_zero _ _ hnull_vol
    exact notMem_support_of_isOpen_measure_zero hV_open hnull_μ hgt2 hz
  let e_first : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he_ne0 : e_first ≠ 0 := fun h0 ↦ by
    simpa [e_first] using congrArg (fun v : E ↦ v ⟨0, by omega⟩) h0
  have hge_pos : 0 < g e_first := (ConvexBody.gauge_pos_iff hΔ).mpr he_ne0
  let u₀ : E := (g e_first)⁻¹ • e_first
  have hgu₀ : g u₀ = 1 := by
    dsimp [u₀, g]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hge_pos.le), smul_eq_mul, inv_mul_cancel₀ hge_pos.ne']
  have hex_open_pt : ∀ U : Set E, IsOpen U → U.Nonempty →
      ∃ y ∈ U, gradient φ y ∈ (surfaceAreaMeasure φ).support ∧ DifferentiableAt ℝ g y := by
    intro U hUo hUne
    have hpos_U : 0 < volume U := hUo.measure_pos volume hUne
    have hae_good := (ae_gradient_mem_support_surfaceAreaMeasure hφ).and
      (ae_differentiableAt_of_convexOn_univ hg_conv)
    by_contra hall; push Not at hall
    refine hpos_U.ne' (measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae_good))
    rintro ⟨h1, h2⟩; exact hall y hy h1 h2
  have hsupp0 : Δ.innerSupportFun 0 = 0 := by
    rw [Δ.innerSupportFun_eq_supportFun_toDual, map_zero]; simp
  have hex_x₁ : ∃ x₁ ∈ (surfaceAreaMeasure φ).support,
      x₁ ≠ 0 ∧ legendreTransform φ x₁ = 1 := by
    obtain ⟨y₁, hy₁_U, hy₁_supp, hd₁⟩ := hex_open_pt U₁ hU₁_open ⟨(1 / 2 : ℝ) • u₀, by
      change 0 < g ((1 / 2 : ℝ) • u₀) ∧ g ((1 / 2 : ℝ) • u₀) < 1; dsimp only [g] at hgu₀ ⊢
      rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgu₀, mul_one]; norm_num⟩
    obtain ⟨_, hs1, _⟩ := hU₁_grad y₁ hy₁_U hd₁
    refine ⟨gradient φ y₁, hy₁_supp, fun h0 ↦ by linarith [h0 ▸ hs1, hsupp0], ?_⟩
    dsimp [φ]; rw [legendreTransform_radialSplitSimplexPotential, hs1]
    simp only [le_rfl, ↓reduceIte]
  have hex_x₂ : ∃ x₂ ∈ (surfaceAreaMeasure φ).support,
      x₂ ≠ 0 ∧ legendreTransform φ x₂ = 2 := by
    obtain ⟨y₂, hy₂_U, hy₂_supp, hd₂⟩ := hex_open_pt U₂ hU₂_open ⟨(2 : ℝ) • u₀, by
      change 1 < g ((2 : ℝ) • u₀); dsimp only [g] at hgu₀ ⊢
      rw [gauge_smul_of_nonneg zero_le_two, smul_eq_mul, hgu₀, mul_one]; norm_num⟩
    obtain ⟨_, hs2, _⟩ := hU₂_grad y₂ hy₂_U hd₂
    refine ⟨gradient φ y₂, hy₂_supp, fun h0 ↦ by linarith [h0 ▸ hs2, hsupp0], ?_⟩
    dsimp [φ]; rw [legendreTransform_radialSplitSimplexPotential, hs2]
    simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte]; rfl
  -- 5. `polarSupportSup φ = 1`, `criticalPolarLevel φ = exp(-1)`, and `K_t(f^\circ) = Δ^\circ`
  have hval_supp : ∀ x ∈ (surfaceAreaMeasure φ).support,
      legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) = 1 := by
    intro x hx
    have hs_le2 : Δ.innerSupportFun x ≤ 2 := hsupp_le2 x hx
    by_cases hs1 : Δ.innerSupportFun x ≤ 1
    · have hlt_x : legendreTransform φ x = 1 := by
        dsimp [φ]; rw [legendreTransform_radialSplitSimplexPotential]
        dsimp only [Δ] at hs1; simp only [hs1, ↓reduceIte]
      rw [hlt_x, EReal.toReal_one, inv_one, one_smul, hlt_x]
    · push Not at hs1
      have hlt_x : legendreTransform φ x = (Δ.innerSupportFun x : EReal) := by
        dsimp [φ]; rw [legendreTransform_radialSplitSimplexPotential]
        dsimp only [Δ] at hs1 hs_le2; simp only [not_le.mpr hs1, hs_le2, ↓reduceIte]; rfl
      rw [hlt_x, EReal.toReal_coe]
      have hs_pos : 0 < Δ.innerSupportFun x := zero_lt_one.trans hs1
      have hsc_eq1 : Δ.innerSupportFun ((Δ.innerSupportFun x)⁻¹ • x) = 1 := by
        rw [Δ.innerSupportFun_eq_supportFun_toDual, map_smul,
          Δ.supportFun_smul_of_nonneg _ (inv_nonneg.mpr hs_pos.le),
          ← Δ.innerSupportFun_eq_supportFun_toDual, inv_mul_cancel₀ hs_pos.ne']
      dsimp [φ]
      rw [legendreTransform_radialSplitSimplexPotential, hsc_eq1]
      simp only [le_rfl, ↓reduceIte]
  have hsup_eq1 : polarSupportSup φ = 1 := by
    obtain ⟨x₁, hx₁_s, _⟩ := hex_x₁
    rw [polarSupportSup_def]
    refine le_antisymm (iSup₂_le fun x hx ↦ (hval_supp x hx).le) ?_
    exact (hval_supp x₁ hx₁_s).symm.trans_le
      (le_biSup (fun x ↦ legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x)) hx₁_s)
  have hcrit_eq : criticalPolarLevel φ = Real.exp (-1) := by
    rw [criticalPolarLevel_def, hsup_eq1]
    simp only [show (1 : EReal) ≠ ⊤ by decide, ↓reduceIte, EReal.toReal_one]
  have hlevel_eq : upperLevelSet (polarLogConcave φ) (Real.exp (-1)) =
      (Δ.polarBody hΔ : Set E) := by
    ext z
    rw [mem_upperLevelSet_polarLogConcave_iff φ (Real.exp_pos (-1)), Real.log_exp, neg_neg]
    dsimp [φ]
    rw [legendreTransform_radialSplitSimplexPotential, SetLike.mem_coe, ConvexBody.mem_polarBody]
    have hmem_iff : (∀ x ∈ Δ, ⟪x, z⟫ ≤ 1) ↔ Δ.innerSupportFun z ≤ 1 :=
      ⟨fun h ↦ Δ.innerSupportFun_le_iff.mpr h,
        fun h x hx ↦ (Δ.inner_le_innerSupportFun z hx).trans h⟩
    rw [hmem_iff]
    dsimp only [Δ]
    by_cases hs1 : (canonicalCenteredSimplex n).innerSupportFun z ≤ 1
    · simp [hs1]
    · by_cases hs2 : (canonicalCenteredSimplex n).innerSupportFun z ≤ 2
      · simp only [hs1, ↓reduceIte, hs2]
        exact ⟨fun h ↦ hs1 (EReal.coe_le_coe_iff.mp h), False.elim⟩
      · simp only [hs1, ↓reduceIte, hs2, top_le_iff]
        exact ⟨fun h ↦ (by decide : (1 : EReal) ≠ ⊤) h, False.elim⟩
  -- 6. Jump-free radial computation of `lyzExponent φ = lyzExponent (fun y ↦ g y - 1)`
  let η : ℝ → ℝ := fun r ↦ if r ≤ 1 then Real.exp 1 else 2 * Real.exp (2 - r)
  have hη_meas : Measurable η :=
    Measurable.ite measurableSet_Iic measurable_const
      (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.sub measurable_id)))
  let A₁ : ℝ := ∫ r in (0 : ℝ)..1, r ^ (n - 1) * Real.exp (1 - r)
  let A₂ : ℝ := ∫ r in Ioi (1 : ℝ), 2 * r ^ (n - 1) * Real.exp (2 - 2 * r)
  let B₁ : ℝ := ∫ s in (0 : ℝ)..1, s ^ n * Real.exp (1 - s)
  let B₂ : ℝ := ∫ s in Ioi (1 : ℝ), 4 * s ^ n * Real.exp (2 - 2 * s)
  have hint_A₂ : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (n - 1) * Real.exp (2 - 2 * r)) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_two_sub_two (n - 1) zero_le_one).const_mul 2).congr
      (ae_of_all _ fun r ↦ by dsimp; ring)
  have hint_B₂ : IntegrableOn (fun s : ℝ ↦ 4 * s ^ n * Real.exp (2 - 2 * s)) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_two_sub_two n zero_le_one).const_mul 4).congr
      (ae_of_all _ fun s ↦ by dsimp; ring)
  have hA₁_nn : 0 ≤ A₁ :=
    intervalIntegral.integral_nonneg zero_le_one fun r hr ↦
      mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le
  have hA₂_pos : 0 < A₂ := by
    dsimp [A₂]
    have hae_nn : 0 ≤ᶠ[ae (volume.restrict (Ioi (1 : ℝ)))]
        fun r : ℝ ↦ 2 * r ^ (n - 1) * Real.exp (2 - 2 * r) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        have : 0 < r := zero_lt_one.trans hr; positivity
    rw [integral_pos_iff_support_of_nonneg_ae hae_nn hint_A₂]
    have hsub : Ioi (1 : ℝ) ⊆
        Function.support (fun r : ℝ ↦ 2 * r ^ (n - 1) * Real.exp (2 - 2 * r)) := fun r hr ↦ by
      have : 0 < r := zero_lt_one.trans hr
      exact (by positivity : 0 < 2 * r ^ (n - 1) * Real.exp (2 - 2 * r)).ne'
    have hpos_Ioi : 0 < volume (Ioi (1 : ℝ)) := isOpen_Ioi.measure_pos volume ⟨2, by norm_num⟩
    exact hpos_Ioi.trans_le (by
      rw [Measure.restrict_apply' measurableSet_Ioi]
      exact measure_mono (subset_inter hsub Subset.rfl))
  have hA_sum_pos : 0 < A₁ + A₂ := add_pos_of_nonneg_of_pos hA₁_nn hA₂_pos
  have hIoi_split : ∀ u : ℝ, u ≤ 1 → Ioi u = Ioc u 1 ∪ Ioi 1 := fun u hu ↦ by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hr ↦ (le_or_gt r 1).imp (fun h1 ↦ ⟨hr, h1⟩) id,
      fun h ↦ h.elim And.left (hu.trans_lt ·)⟩
  have hIoi_disj : ∀ u : ℝ, Disjoint (Ioc u 1) (Ioi (1 : ℝ)) :=
    fun u ↦ disjoint_left.mpr fun _ hr1 hr2 ↦ not_lt_of_ge hr1.2 hr2
  have hrad_η : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r)) =
      ENNReal.ofReal (A₁ + A₂) := by
    rw [hIoi_split 0 zero_le_one, lintegral_union measurableSet_Ioi (hIoi_disj 0)]
    have hp1 : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r)) =
        ENNReal.ofReal A₁ := by
      have hc1 : ∀ r ∈ Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r) =
            ENNReal.ofReal (r ^ (n - 1) * Real.exp (1 - r)) := fun r hr ↦ by
        have hle1 : r ≤ 1 := hr.2
        simp only [η, hle1, ↓reduceIte]; rw [mul_assoc, ← Real.exp_add]; congr 3; ring
      have hc_int : Continuous (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (1 - r)) :=
        (continuous_pow (n - 1)).mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))
      rw [setLIntegral_congr_fun measurableSet_Ioc hc1,
        ← ofReal_integral_eq_lintegral_ofReal hc_int.integrableOn_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
            mul_nonneg (pow_nonneg hr.1.le _) (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le zero_le_one]
    have hp2 : (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r)) =
        ENNReal.ofReal A₂ := by
      have hc2 : ∀ r ∈ Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r) =
            ENNReal.ofReal (2 * r ^ (n - 1) * Real.exp (2 - 2 * r)) := fun r hr ↦ by
        have hnot : ¬ r ≤ 1 := not_le.mpr hr
        simp only [η, hnot, ↓reduceIte]
        congr 1
        calc r ^ (n - 1) * Real.exp (-r) * (2 * Real.exp (2 - r))
            = 2 * r ^ (n - 1) * (Real.exp (-r) * Real.exp (2 - r)) := by ring
          _ = 2 * r ^ (n - 1) * Real.exp (2 - 2 * r) := by rw [← Real.exp_add]; congr 2; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hc2,
        ← ofReal_integral_eq_lintegral_ofReal hint_A₂
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
            have : 0 < r := zero_lt_one.trans hr; positivity)]
    rw [hp1, hp2, ← ENNReal.ofReal_add hA₁_nn hA₂_pos.le]
  -- Integration by parts relating `(B₁ + B₂) - 1 = n * (A₁ + A₂)`
  have hIBP1 : B₁ = (n : ℝ) * A₁ - 1 := by
    let G₁ : ℝ → ℝ := fun s ↦ -s ^ n * Real.exp (1 - s)
    have hd_G₁ : ∀ s : ℝ,
        HasDerivAt G₁ (s ^ n * Real.exp (1 - s) -
          (n : ℝ) * (s ^ (n - 1) * Real.exp (1 - s))) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ n)) (-(n : ℝ) * s ^ (n - 1)) s := by
        convert (hasDerivAt_pow n s).neg using 1; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (1 - x)) (Real.exp (1 - s) * (-1)) s := by
        have hin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        exact HasDerivAt.exp hin
      exact ((h1.mul h2).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp [G₁])).congr_deriv (by ring)
    have hc_B₁ : IntervalIntegrable (fun s : ℝ ↦ s ^ n * Real.exp (1 - s)) volume 0 1 :=
      ((continuous_pow n).mul
        (Real.continuous_exp.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    have hc_A₁ : IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) * (s ^ (n - 1) * Real.exp (1 - s))) volume 0 1 :=
      (continuous_const.mul ((continuous_pow (n - 1)).mul
        (Real.continuous_exp.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd_G₁ s) (hc_B₁.sub hc_A₁)
    rw [intervalIntegral.integral_sub hc_B₁ hc_A₁, intervalIntegral.integral_const_mul] at hftc
    have hG₁_1 : G₁ 1 = -1 := by simp [G₁]
    have hG₁_0 : G₁ 0 = 0 := by simp [G₁, zero_pow (by omega : n ≠ 0)]
    dsimp [B₁, A₁]
    linarith
  have hIBP2 : B₂ = (n : ℝ) * A₂ + 2 := by
    let G₂ : ℝ → ℝ := fun s ↦ -2 * s ^ n * Real.exp (2 - 2 * s)
    have hd_G₂ : ∀ s ∈ Ici (1 : ℝ),
        HasDerivAt G₂ (4 * s ^ n * Real.exp (2 - 2 * s) -
          (n : ℝ) * (2 * s ^ (n - 1) * Real.exp (2 - 2 * s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x ^ n) (-2 * ((n : ℝ) * s ^ (n - 1))) s :=
        (hasDerivAt_pow n s).const_mul (-2)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 - 2 * x)) (Real.exp (2 - 2 * s) * (-2)) s := by
        have hin : HasDerivAt (fun x : ℝ ↦ 2 - 2 * x) (-2) s := by
          simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub (2 : ℝ)
        exact HasDerivAt.exp hin
      exact ((h1.mul h2).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp [G₂])).congr_deriv (by ring)
    have htend_G₂ : Tendsto G₂ atTop (𝓝 0) := by
      have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))
      have hmul := hbase.const_mul (-2 * Real.exp 2 * ((2 : ℝ) ^ n)⁻¹)
      rw [mul_zero] at hmul
      refine hmul.congr fun s ↦ ?_
      dsimp [Function.comp_apply, G₂]
      rw [mul_pow, show 2 - 2 * s = 2 + -(2 * s) by ring, Real.exp_add]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp [h2ne]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd_G₂
      (hint_B₂.sub (hint_A₂.const_mul (n : ℝ))) htend_G₂
    rw [integral_sub hint_B₂ (hint_A₂.const_mul (n : ℝ)), integral_const_mul] at hftc
    have hG₂_1 : G₂ 1 = -2 := by simp [G₂]
    dsimp [B₂, A₂]
    linarith
  -- Layer-cake evaluation of `∫ Real.exp (-g y) * η (g y) dy = n * (A₁ + A₂) * |Δ|`
  let F_cont : ℝ → ℝ := fun u ↦ if u ≤ 1 then Real.exp (1 - u) + 1 else 2 * Real.exp (2 - 2 * u)
  let f'_cont : ℝ → ℝ := fun s ↦ if s ≤ 1 then Real.exp (1 - s) else 4 * Real.exp (2 - 2 * s)
  have hf'_meas : Measurable f'_cont :=
    Measurable.ite measurableSet_Iic
      (Real.continuous_exp.measurable.comp (measurable_const.sub measurable_id))
      (measurable_const.mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.sub (measurable_const.mul measurable_id))))
  have hF_ftc : ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (F_cont u) = ∫⁻ s in Ioi u, ENNReal.ofReal (f'_cont s) := by
    have htail : ∀ v : ℝ, 1 ≤ v →
        (∫⁻ s in Ioi v, ENNReal.ofReal (f'_cont s)) =
          ENNReal.ofReal (2 * Real.exp (2 - 2 * v)) := fun v hv ↦ by
      have hc2 : ∀ s ∈ Ioi v,
          ENNReal.ofReal (f'_cont s) =
            ENNReal.ofReal ((4 * Real.exp 2) * Real.exp ((-2 : ℝ) * s)) := fun s hs ↦ by
        have hnot : ¬ s ≤ 1 := not_le.mpr (hv.trans_lt hs)
        simp only [f'_cont, hnot, ↓reduceIte]
        congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hint2 : IntegrableOn
          (fun s : ℝ ↦ (4 * Real.exp 2) * Real.exp ((-2 : ℝ) * s)) (Ioi v) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) v).const_mul _
      rw [setLIntegral_congr_fun measurableSet_Ioi hc2,
        ← ofReal_integral_eq_lintegral_ofReal hint2
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity),
        integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) v]
      congr 1
      rw [show -Real.exp (-2 * v) / (-2 : ℝ) = Real.exp (-2 * v) / 2 by ring,
        mul_div_assoc', mul_assoc, ← Real.exp_add]
      calc (4 : ℝ) * Real.exp (2 + -2 * v) / 2 = 2 * Real.exp (2 + -2 * v) := by ring
        _ = 2 * Real.exp (2 - 2 * v) := by congr 2; ring
    intro u _
    by_cases hu1 : u ≤ 1
    · rw [hIoi_split u hu1, lintegral_union measurableSet_Ioi (hIoi_disj u)]
      have hq1 : (∫⁻ s in Ioc u 1, ENNReal.ofReal (f'_cont s)) =
          ENNReal.ofReal (Real.exp (1 - u) - 1) := by
        have hc1 : ∀ s ∈ Ioc u 1,
            ENNReal.ofReal (f'_cont s) = ENNReal.ofReal (Real.exp (1 - s)) :=
          fun s hs ↦ by have hle1 : s ≤ 1 := hs.2; simp only [f'_cont, hle1, ↓reduceIte]
        have hcont1 : Continuous (fun s : ℝ ↦ Real.exp (1 - s)) :=
          Real.continuous_exp.comp (continuous_const.sub continuous_id)
        have hval1 : (∫ s in u..1, Real.exp (1 - s)) = Real.exp (1 - u) - 1 := by
          have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.exp (1 - x)) (Real.exp (1 - s)) s :=
            fun s ↦ (HasDerivAt.exp
              (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ))).neg.congr_deriv (by ring)
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
            (hcont1.intervalIntegrable u 1)
          simp only [sub_self, Real.exp_zero] at hsub
          linarith
        rw [setLIntegral_congr_fun measurableSet_Ioc hc1,
          ← ofReal_integral_eq_lintegral_ofReal hcont1.integrableOn_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le),
          ← intervalIntegral.integral_of_le hu1, hval1]
      have hq2 := htail 1 le_rfl
      simp only [mul_one, sub_self, Real.exp_zero] at hq2
      have hexp_ge1 : 0 ≤ Real.exp (1 - u) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hu1))
      rw [hq1, hq2, ← ENNReal.ofReal_add hexp_ge1 zero_le_two]
      simp only [F_cont, hu1, ↓reduceIte]; congr 1; ring
    · push Not at hu1
      rw [htail u hu1.le]
      simp only [F_cont, not_le.mpr hu1, ↓reduceIte]
  have hlint_Fcont : (∫⁻ y : E, ENNReal.ofReal (F_cont (g y))) =
      volume (Δ : Set E) * ENNReal.ofReal (B₁ + B₂) := by
    have h1 : ∀ y : E,
        ENNReal.ofReal (F_cont (g y)) =
          ∫⁻ s in Ioi (0 : ℝ), (Ioi (g y)).indicator (fun s ↦ ENNReal.ofReal (f'_cont s)) s := by
      intro y
      rw [hF_ftc (g y) (gauge_nonneg y), lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left (gauge_nonneg y)]
    simp_rw [h1]
    have hmeas_pair : Measurable (fun p : E × ℝ ↦
        (Ioi (g p.1)).indicator (fun s ↦ ENNReal.ofReal (f'_cont s)) p.2) := by
      have hset : MeasurableSet {p : E × ℝ | g p.1 < p.2} :=
        measurableSet_lt (hg_cont.measurable.comp measurable_fst) measurable_snd
      have heq : (fun p : E × ℝ ↦
          (Ioi (g p.1)).indicator (fun s ↦ ENNReal.ofReal (f'_cont s)) p.2) =
          {p : E × ℝ | g p.1 < p.2}.indicator (fun p ↦ ENNReal.ofReal (f'_cont p.2)) := by
        ext ⟨y, s⟩; by_cases hys : g y < s <;> simp [hys]
      rw [heq]
      exact (hf'_meas.ennreal_ofReal.comp measurable_snd).indicator hset
    rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
    have hinner : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ y : E, (Ioi (g y)).indicator (fun t ↦ ENNReal.ofReal (f'_cont t)) s) =
          ENNReal.ofReal (s ^ n * f'_cont s) * volume (Δ : Set E) := by
      intro s hs
      have hs_pos : 0 < s := hs
      have hind_y : (fun y : E ↦ (Ioi (g y)).indicator (fun t ↦ ENNReal.ofReal (f'_cont t)) s) =
          {y : E | g y < s}.indicator (fun _ ↦ ENNReal.ofReal (f'_cont s)) := by
        ext y; by_cases hys : g y < s <;> simp [hys]
      have hf'_nn : 0 ≤ f'_cont s := by dsimp [f'_cont]; split_ifs <;> positivity
      rw [hind_y, lintegral_indicator (measurableSet_lt hg_cont.measurable measurable_const),
        setLIntegral_const, volume_gauge_lt_canonical hs_pos, ← mul_assoc,
        ← ENNReal.ofReal_mul hf'_nn, mul_comm (f'_cont s)]
    have hsn_m : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ n * f'_cont s)) :=
      ((measurable_id.pow_const n).mul hf'_meas).ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_mul_const _ hsn_m, mul_comm]
    congr 1
    rw [hIoi_split 0 zero_le_one, lintegral_union measurableSet_Ioi (hIoi_disj 0)]
    have hb1 : (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n * f'_cont s)) =
        ENNReal.ofReal B₁ := by
      have hc1 : ∀ s ∈ Ioc (0 : ℝ) 1,
          ENNReal.ofReal (s ^ n * f'_cont s) = ENNReal.ofReal (s ^ n * Real.exp (1 - s)) :=
        fun s hs ↦ by have hle1 : s ≤ 1 := hs.2; simp only [f'_cont, hle1, ↓reduceIte]
      have hc_int : Continuous (fun s : ℝ ↦ s ^ n * Real.exp (1 - s)) :=
        (continuous_pow n).mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))
      rw [setLIntegral_congr_fun measurableSet_Ioc hc1,
        ← ofReal_integral_eq_lintegral_ofReal hc_int.integrableOn_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
            mul_nonneg (pow_nonneg hs.1.le _) (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le zero_le_one]
    have hb2 : (∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ n * f'_cont s)) =
        ENNReal.ofReal B₂ := by
      have hc2 : ∀ s ∈ Ioi (1 : ℝ),
          ENNReal.ofReal (s ^ n * f'_cont s) =
            ENNReal.ofReal (4 * s ^ n * Real.exp (2 - 2 * s)) := fun s hs ↦ by
        simp only [f'_cont, not_le.mpr hs, ↓reduceIte]; congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hc2,
        ← ofReal_integral_eq_lintegral_ofReal hint_B₂
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
            have : 0 < s := zero_lt_one.trans hs; positivity)]
    have hB1_nn : 0 ≤ B₁ :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (pow_nonneg hs.1 _) (Real.exp_pos _).le
    have hB2_nn : 0 ≤ B₂ :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
        have : 0 < s := zero_lt_one.trans hs; positivity
    rw [hb1, hb2, ← ENNReal.ofReal_add hB1_nn hB2_nn]
  have hB_sum_ge1 : 1 ≤ B₁ + B₂ := by linarith [hIBP1, hIBP2, mul_pos hn_pos hA_sum_pos]
  have hFcont_meas : Measurable (fun y : E ↦ F_cont (g y)) :=
    (Measurable.ite measurableSet_Iic
      ((Real.continuous_exp.measurable.comp (measurable_const.sub measurable_id)).add
        measurable_const)
      (measurable_const.mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.sub (measurable_const.mul measurable_id))))).comp hg_cont.measurable
  have hFcont_nn : ∀ y : E, 0 ≤ F_cont (g y) := fun y ↦ by
    dsimp [F_cont]; split_ifs <;> positivity
  have hint_Fcont : Integrable (fun y : E ↦ F_cont (g y)) volume :=
    ⟨hFcont_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hFcont_nn)).mpr
        (by rw [hlint_Fcont]
            exact ENNReal.mul_lt_top Δ.isCompact.measure_lt_top ENNReal.ofReal_lt_top)⟩
  have hval_Fcont : ∫ y : E, F_cont (g y) = (B₁ + B₂) * volume.real (Δ : Set E) := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg hFcont_nn),
      ofReal_integral_eq_lintegral_ofReal hint_Fcont (ae_of_all _ hFcont_nn),
      hlint_Fcont, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), mul_comm,
      measureReal_def]
  have hfv_φ : firstVariation φ φ = (n : ℝ) * (A₁ + A₂) * volume.real (Δ : Set E) := by
    have hlsc : Measurable (fun z : E ↦ (legendreTransform φ z).toReal) :=
      (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
    rw [firstVariation_def, integral_surfaceAreaMeasure_eq hφ hlsc.aestronglyMeasurable]
    have hae_fv : (fun y : E ↦ Real.exp (-φ y) • (legendreTransform φ (gradient φ y)).toReal) =ᵐ[
        volume] fun y : E ↦ F_cont (g y) - (Δ : Set E).indicator (fun _ ↦ (1 : ℝ)) y := by
      filter_upwards [hne0_ae, hg_ne1_ae, ae_differentiableAt_of_convexOn_univ hg_conv]
        with y hy0 hne1 hd
      have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hΔ).mpr hy0
      have hmem_Δ : y ∈ (Δ : Set E) ↔ g y ≤ 1 := by
        have hm := ConvexBody.gauge_le_iff_mem_smul hΔ zero_lt_one (x := y)
        rw [one_smul] at hm
        exact hm.symm
      rw [smul_eq_mul]
      rcases lt_trichotomy (g y) 1 with hlt1 | heq1 | hgt1
      · obtain ⟨_, _, hlt⟩ := hU₁_grad y ⟨hgy_pos, hlt1⟩ hd
        have hφ_y : φ y = g y - 1 := by
          dsimp [φ, radialSplitSimplexPotential, g]; exact max_eq_left (by linarith)
        rw [hlt, mul_one, hφ_y, indicator_of_mem (hmem_Δ.mpr hlt1.le)]
        simp only [F_cont, hlt1.le, ↓reduceIte]; ring_nf
      · exact absurd heq1 hne1
      · obtain ⟨_, _, hlt⟩ := hU₂_grad y hgt1 hd
        have hφ_y : φ y = 2 * g y - 2 := by
          dsimp [φ, radialSplitSimplexPotential, g]; exact max_eq_right (by linarith)
        rw [hlt, hφ_y, indicator_of_notMem (by rw [hmem_Δ]; linarith)]
        simp only [F_cont, not_le.mpr hgt1, ↓reduceIte]; ring_nf
    have hint_ind : Integrable ((Δ : Set E).indicator (fun _ : E ↦ (1 : ℝ))) volume :=
      (integrableOn_const Δ.isCompact.measure_lt_top.ne).integrable_indicator
        Δ.isClosed.measurableSet
    rw [integral_congr_ae hae_fv, integral_sub hint_Fcont hint_ind, hval_Fcont,
      integral_indicator Δ.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    calc (B₁ + B₂) * volume.real (Δ : Set E) - volume.real (Δ : Set E)
        = ((B₁ + B₂) - 1) * volume.real (Δ : Set E) := by ring
      _ = (n : ℝ) * (A₁ + A₂) * volume.real (Δ : Set E) := by
          rw [hIBP1, hIBP2]; ring
  have hlyz_eq : ∀ x : E,
      lyzExponent φ x = lyzExponent (fun y : E ↦ g y - 1) x := fun x ↦ by
    have hlint_num := lintegral_inner_gradient_gauge_sq_mul_exp hn Δ hΔ hη_meas
      (fun _ _ ↦ by dsimp [η]; split_ifs <;> positivity) x
    rw [hrad_η] at hlint_num
    have hnum_meas : Measurable
        (fun y : E ↦ |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y)) :=
      ((((continuous_abs.comp
        (continuous_const.inner (𝕜 := ℝ) continuous_id)).measurable.comp
        (measurable_gradient g)).pow_const 2).mul
          (Real.continuous_exp.comp hg_cont.neg).measurable).mul
            (hη_meas.comp hg_cont.measurable)
    have hnum_nn : ∀ y : E, 0 ≤ |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y) := fun y ↦ by
      have : 0 ≤ η (g y) := by dsimp [η]; split_ifs <;> positivity
      positivity
    have hint_num : Integrable
        (fun y : E ↦ |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y)) volume :=
      ⟨hnum_meas.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnum_nn)).mpr
          (by rw [hlint_num]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
    have hlyz_nn : 0 ≤ volume.real (Δ : Set E) * lyzSupportSq Δ x := by
      rw [lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq Δ hΔ x]; positivity
    have hval_num : ∫ y : E, |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y) =
        (A₁ + A₂) * (volume.real (Δ : Set E) * lyzSupportSq Δ x) := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg hnum_nn),
        ofReal_integral_eq_lintegral_ofReal hint_num (ae_of_all _ hnum_nn),
        hlint_num, ← ENNReal.ofReal_mul hA_sum_pos.le,
        ENNReal.toReal_ofReal (mul_nonneg hA_sum_pos.le hlyz_nn)]
    have hae_num : (fun y : E ↦
        |⟪x, gradient φ y⟫| ^ 2 *
          ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) =ᵐ[volume]
        fun y : E ↦ |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y) := by
      filter_upwards [hne0_ae, hg_ne1_ae, ae_differentiableAt_of_convexOn_univ hg_conv]
        with y hy0 hne1 hd
      have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hΔ).mpr hy0
      rcases lt_trichotomy (g y) 1 with hlt1 | heq1 | hgt1
      · obtain ⟨hgr, _, hlt⟩ := hU₁_grad y ⟨hgy_pos, hlt1⟩ hd
        have hφ_y : φ y = g y - 1 := by
          dsimp [φ, radialSplitSimplexPotential, g]; exact max_eq_left (by linarith)
        rw [hlt, hgr, inv_one, mul_one, hφ_y]
        simp only [η, hlt1.le, ↓reduceIte]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · exact absurd heq1 hne1
      · obtain ⟨hgr, _, hlt⟩ := hU₂_grad y hgt1 hd
        have hφ_y : φ y = 2 * g y - 2 := by
          dsimp [φ, radialSplitSimplexPotential, g]; exact max_eq_right (by linarith)
        rw [hlt, hgr, real_inner_smul_right, abs_mul, abs_of_pos two_pos, mul_pow, hφ_y]
        simp only [η, not_le.mpr hgt1, ↓reduceIte]
        calc (2 ^ 2 * |⟪x, gradient g y⟫| ^ 2) * 2⁻¹ * Real.exp (-(2 * g y - 2))
            = |⟪x, gradient g y⟫| ^ 2 * (2 * Real.exp (-(2 * g y - 2))) := by ring
          _ = |⟪x, gradient g y⟫| ^ 2 * (2 * (Real.exp (-g y) * Real.exp (2 - g y))) := by
              rw [← Real.exp_add]; congr 3; ring
          _ = |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * (2 * Real.exp (2 - g y)) := by ring
    have hvol_pos := volume_real_pos_of_zero_mem_interior Δ hΔ
    rw [lyzExponent_eq_integral_gradient hφ x, hfv_φ, integral_congr_ae hae_num, hval_num,
      lyzExponent_gauge_sub hn Δ hΔ zero_lt_one x, one_pow, mul_one, gauge_lyzEllipsoidBody_sq Δ hΔ]
    field_simp [hn_pos.ne', hA_sum_pos.ne', hvol_pos.ne']
  have hlyz_fun : functionalLyzEllipsoid φ = functionalLyzEllipsoid (fun y : E ↦ g y - 1) := by
    ext x; rw [functionalLyzEllipsoid_def, functionalLyzEllipsoid_def, hlyz_eq x]
  have heq_prod : volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
      totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n := by
    rw [hcrit_eq, hlevel_eq, hlyz_fun, ← upperLevelSet_polarLogConcave_gauge_sub_one Δ hΔ,
      functionalLyzLowerBound_def]
    exact volume_polar_mul_totalMass_lyz_of_isCenteredSimplex hn
      (isCenteredSimplex_canonicalCenteredSimplex n)
  -- 7. Refutation of `∃ K c₀, ∀ y, φ y = gauge K y - c₀`
  have hnot_gauge : ¬ ∃ (K : Set E) (c₀ : ℝ), ∀ y : E, φ y = gauge K y - c₀ := by
    rintro ⟨K, c₀, hK_eq⟩
    have h0 := hK_eq 0; have h1 := hK_eq u₀; have h2 := hK_eq ((2 : ℝ) • u₀)
    have hφ0 : φ 0 = -1 := by simp [φ, radialSplitSimplexPotential]
    have hφ1 : φ u₀ = 0 := by
      dsimp [φ, radialSplitSimplexPotential]; change max (g u₀ - 1) (2 * g u₀ - 2) = 0
      rw [hgu₀]; norm_num
    have hφ2 : φ ((2 : ℝ) • u₀) = 2 := by
      have hg2 : g ((2 : ℝ) • u₀) = 2 := by
        dsimp only [g] at hgu₀ ⊢; rw [gauge_smul_of_nonneg zero_le_two, smul_eq_mul, hgu₀, mul_one]
      dsimp [φ, radialSplitSimplexPotential]
      change max (g ((2 : ℝ) • u₀) - 1) (2 * g ((2 : ℝ) • u₀) - 2) = 2; rw [hg2]; norm_num
    rw [hφ0, gauge_zero] at h0; rw [hφ1] at h1
    rw [hφ2, gauge_smul_of_nonneg zero_le_two, smul_eq_mul] at h2; linarith
  exact ⟨hφ, hpos, hgt, hsup_eq1, hcrit_eq, heq_prod, ⟨hex_x₁, hex_x₂⟩, hnot_gauge⟩

/-- Concrete dimension-$2$ (`\mathbb{R}^2`) instance of `functional_lyz_equality_counterexample`. -/
theorem functional_lyz_equality_counterexample_dim2 :
    let φ := radialSplitSimplexPotential 2
    IsLogConcavePotential φ ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < legendreTransform φ x) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → φ 0 < φ y) ∧
      polarSupportSup φ = 1 ∧
      criticalPolarLevel φ = Real.exp (-1) ∧
      volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
        totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound 2 ∧
      ((∃ x₁ ∈ (surfaceAreaMeasure φ).support, x₁ ≠ 0 ∧ legendreTransform φ x₁ = 1) ∧
        (∃ x₂ ∈ (surfaceAreaMeasure φ).support, x₂ ≠ 0 ∧ legendreTransform φ x₂ = 2)) ∧
      ¬ ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (c₀ : ℝ),
          ∀ y : EuclideanSpace ℝ (Fin 2), φ y = gauge K y - c₀ :=
  functional_lyz_equality_counterexample (by decide : 1 ≤ 2)

end Papers.arxiv_2310_12413
