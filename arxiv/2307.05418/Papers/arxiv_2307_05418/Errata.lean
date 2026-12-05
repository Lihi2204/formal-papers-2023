module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05418.Clustering
public import Papers.arxiv_2307_05418.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2307_05418.WeakCompactness

/-!
# Errata Counterexamples for `arXiv:2307.05418`

This module formalizes the two counterexamples for Domínguez Corella and
Wachsmuth (`arXiv:2307.05418`), verified under standard Lean axioms only:

1. `exissequ_counterexample_unbounded`: Lemma `exissequ` (`stability_bang_bang.tex:1295-1306`)
   fails on `X = ℝ` with Lebesgue measure, `p = 1`, and constant compact convex multifunction
   `F(x) = [-1, 1]` if no `L^p`-integrable domination hypothesis is imposed on `F`, because
   `lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) 1 volume` is empty.
2. `regloc_counterexample_open_ball`: Theorem `regloc` (`stability_bang_bang.tex:915-931`) fails
   under the open-ball hypothesis `‖u_η - u*‖_{L¹} < \hat\kappa_{u*}` on a 1D problem with
   `U = [-1, 1]` and `μ = volume.restrict [0, 1]`: a $C^1$ potential with isolated zero derivative
   at `0` produces `subregularityRadius Q u* = 1` while `pRegObjective J 2 η_k` admits local
   minimizers `u_k` with `‖u_k - u*‖_{L¹} ∈ [1/2, 1)` for arbitrarily small `η_k > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section GeometryAndExtremePoints

private noncomputable def unitE : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma unitE_apply : unitE 0 = 1 := by simp [unitE, EuclideanSpace.single]

private lemma smul_unitE_apply (c : ℝ) : (c • unitE) 0 = c := by simp [unitE_apply]

private lemma norm_unitE : ‖unitE‖ = 1 := by simp [unitE, EuclideanSpace.single]

private def symmIntervalU : Set (EuclideanSpace ℝ (Fin 1)) :=
  {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma mem_symmIntervalU_iff {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ symmIntervalU ↔ v 0 ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

private lemma unitE_mem_symmIntervalU {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    c • unitE ∈ symmIntervalU := by rw [mem_symmIntervalU_iff, smul_unitE_apply]; exact hc

private lemma eq_smul_unitE (v : EuclideanSpace ℝ (Fin 1)) : v = (v 0) • unitE := by
  ext i; fin_cases i; simp [unitE, EuclideanSpace.single]

private lemma norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  conv_lhs => rw [eq_smul_unitE v]
  rw [norm_smul, Real.norm_eq_abs, norm_unitE, mul_one]

private lemma convex_symmIntervalU : Convex ℝ symmIntervalU := fun _ hu _ hv a b ha hb hab ↦ by
  simpa only [mem_symmIntervalU_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    convex_Icc (-1 : ℝ) 1 hu hv ha hb hab

private lemma isCompact_symmIntervalU : IsCompact symmIntervalU := by
  have himg : symmIntervalU = (fun t : ℝ ↦ t • unitE) '' Set.Icc (-1 : ℝ) 1 := by
    ext v; exact ⟨fun hv ↦ ⟨v 0, hv, (eq_smul_unitE v).symm⟩,
      fun ⟨_, ht, htv⟩ ↦ htv ▸ unitE_mem_symmIntervalU ht⟩
  exact himg ▸ isCompact_Icc.image (continuous_id.smul continuous_const)

private lemma coord_eq_neg_one_or_one_of_extremePoints {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ Set.extremePoints ℝ symmIntervalU) : v 0 = -1 ∨ v 0 = 1 := by
  by_contra hnot
  push Not at hnot
  have hlt1 : -1 < v 0 := lt_of_le_of_ne hv.1.1 hnot.1.symm
  have hlt2 : v 0 < 1 := lt_of_le_of_ne hv.1.2 hnot.2
  have hopen : v ∈ openSegment ℝ ((-1 : ℝ) • unitE) ((1 : ℝ) • unitE) := by
    refine ⟨(1 - v 0) / 2, (v 0 + 1) / 2,
      div_pos (sub_pos.mpr hlt2) two_pos, div_pos (by linarith) two_pos, by ring, ?_⟩
    ext i; fin_cases i; simp [unitE_apply]; ring
  have heq := (mem_extremePoints.mp hv).2 ((-1 : ℝ) • unitE)
    (unitE_mem_symmIntervalU ⟨le_rfl, by norm_num⟩) ((1 : ℝ) • unitE)
    (unitE_mem_symmIntervalU ⟨by norm_num, le_rfl⟩) hopen
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (heq.1.trans heq.2.symm)
  rw [smul_unitE_apply (-1 : ℝ), smul_unitE_apply (1 : ℝ)] at hcoord
  norm_num at hcoord

private lemma neg_unit_mem_extremePoints_symmIntervalU :
    (-1 : ℝ) • unitE ∈ Set.extremePoints ℝ symmIntervalU := by
  refine mem_extremePoints.mpr ⟨unitE_mem_symmIntervalU ⟨le_rfl, by norm_num⟩, ?_⟩
  rintro v₁ hv₁ v₂ hv₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have h0 : a * v₁ 0 + b * v₂ 0 = -1 := by
    simpa [unitE_apply] using congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hcomb
  have hv₁_eq : v₁ 0 = -1 := by nlinarith [hv₁.1, hv₂.1]
  have hv₂_eq : v₂ 0 = -1 := by nlinarith [hv₁.1, hv₂.1]
  exact ⟨by rw [eq_smul_unitE v₁, hv₁_eq], by rw [eq_smul_unitE v₂, hv₂_eq]⟩

end GeometryAndExtremePoints

section CounterexampleExissequ

/-- **Erratum Counterexample 1 (`exissequ` without an $L^p$-integrable bound)**: on `(ℝ, volume)`
with `p = 1` and constant compact convex multifunction `F(x) = [-1, 1]`, the zero control lies in
`lpSelectionSet F 1 volume`, yet no sequence in `lpSelectionSet (fun x ↦ ext (F x)) 1 volume`
exists because every pointwise extreme selection has norm `1` a.e. and is not `L^1`-integrable on
`ℝ`. -/
theorem exissequ_counterexample_unbounded :
    ∃ (m : ℕ) (F : ℝ → Set (EuclideanSpace ℝ (Fin m))) (p : ℝ≥0∞)
      (f : Lp (EuclideanSpace ℝ (Fin m)) p volume),
      IsAtomless (volume : Measure ℝ) ∧ SigmaFinite (volume : Measure ℝ) ∧
      IsEffrosMeasurable F ∧ (∀ x, (F x).Nonempty) ∧ (∀ x, IsCompact (F x)) ∧
      (∀ x, Convex ℝ (F x)) ∧ 1 ≤ p ∧ p ≠ ∞ ∧ f ∈ lpSelectionSet F p volume ∧
      ∃ (_ : Fact (1 ≤ p)),
        ¬ ∃ fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) p volume,
          (∀ n, fSeq n ∈ lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p volume) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ _ (fSeq n)) atTop (𝓝 (toWeakSpace ℝ _ f)) := by
  refine ⟨1, fun _ ↦ symmIntervalU, 1, 0, inferInstance, inferInstance,
    isEffrosMeasurable_const symmIntervalU, fun _ ↦ ⟨0, by simp [mem_symmIntervalU_iff]⟩,
    fun _ ↦ isCompact_symmIntervalU, fun _ ↦ convex_symmIntervalU,
    le_rfl, ENNReal.one_ne_top, ?_, ⟨le_rfl⟩, ?_⟩
  · rw [mem_lpSelectionSet_iff]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 1 volume] with x hx
    rw [hx]; simp [mem_symmIntervalU_iff]
  · rintro ⟨fSeq, hfSeq, -⟩
    have hg_ae : (fun x : ℝ ↦ ‖(fSeq 0 : ℝ → EuclideanSpace ℝ (Fin 1)) x‖) =ᵐ[volume]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [mem_lpSelectionSet_iff.mp (hfSeq 0)] with x hx
      rw [norm_fin_one]
      rcases coord_eq_neg_one_or_one_of_extremePoints hx with h0 | h0 <;> simp [h0]
    have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (fSeq 0))).norm.congr hg_ae
    have hfin := ((integrable_const_iff.mp h1_int).resolve_left one_ne_zero).measure_univ_lt_top
    rw [Real.volume_univ] at hfin
    exact lt_irrefl ∞ hfin

end CounterexampleExissequ

section ScalarPotential

private noncomputable def cePhi (x : ℝ) : ℝ :=
  if x < 0 then x ^ 3 + (1 / 2 : ℝ) * x ^ 4 * Real.sin (1 / x) else x ^ 3

private noncomputable def cePhiDeriv (x : ℝ) : ℝ :=
  if x < 0 then
    3 * x ^ 2 + 2 * x ^ 3 * Real.sin (1 / x) - (1 / 2 : ℝ) * x ^ 2 * Real.cos (1 / x)
  else 3 * x ^ 2

private lemma cePhi_zero : cePhi 0 = 0 := by simp [cePhi]
private lemma cePhiDeriv_zero : cePhiDeriv 0 = 0 := by simp [cePhiDeriv]

private lemma cePhi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cePhi x = x ^ 3 := by
  rw [cePhi, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

private lemma cePhiDeriv_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cePhiDeriv x = 3 * x ^ 2 := by
  rw [cePhiDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

private lemma cePhiDeriv_neg {t : ℝ} (ht : 0 < t) :
    cePhiDeriv (-t) = 3 * t ^ 2 + 2 * t ^ 3 * Real.sin (1 / t) -
      (1 / 2 : ℝ) * t ^ 2 * Real.cos (1 / t) := by
  rw [cePhiDeriv, ite_eq_left_iff.mpr fun h ↦ absurd (neg_lt_zero.mpr ht) h,
    show (1 : ℝ) / (-t) = -(1 / t) by ring, Real.sin_neg, Real.cos_neg]; ring

private lemma hasDerivAt_cePhi (x : ℝ) : HasDerivAt cePhi (cePhiDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 4) (2 * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (1 / 2 : ℝ) using 1; ring
    have hinv : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) / y) (-(1 / x ^ 2)) x :=
      ((hasDerivAt_inv hx.ne).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by rw [one_div])
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (1 / y))
        (Real.cos (1 / x) * (-(1 / x ^ 2))) x :=
      (Real.hasDerivAt_sin (1 / x)).comp x hinv
    have hcomb : HasDerivAt (fun y : ℝ ↦ y ^ 3 + (1 / 2 : ℝ) * y ^ 4 * Real.sin (1 / y))
        (cePhiDeriv x) x := by
      convert h1.add (h2.mul hsin) using 1
      rw [cePhiDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; field_simp [hx.ne]; ring
    exact hcomb.congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx)
      fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h)
  · rw [hasDerivAt_iff_tendsto_slope_zero, cePhiDeriv_zero]
    have hlim : Tendsto (fun t : ℝ ↦ t ^ 2 + (1 / 2 : ℝ) * |t| ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + (1 / 2 : ℝ) * |t| ^ 3).tendsto 0
    refine squeeze_zero_norm' ?_ (hlim.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    rw [zero_add, cePhi_zero, sub_zero, smul_eq_mul, inv_mul_eq_div, Real.norm_eq_abs]
    by_cases hneg : t < 0
    · rw [cePhi, ite_eq_left_iff.mpr fun h ↦ absurd hneg h,
        show (t ^ 3 + (1 / 2 : ℝ) * t ^ 4 * Real.sin (1 / t)) / t =
          t ^ 2 + (1 / 2 : ℝ) * t ^ 3 * Real.sin (1 / t) by field_simp [ht0]]
      calc |t ^ 2 + (1 / 2 : ℝ) * t ^ 3 * Real.sin (1 / t)|
          ≤ |t ^ 2| + |(1 / 2 : ℝ) * t ^ 3 * Real.sin (1 / t)| := abs_add_le _ _
        _ = t ^ 2 + (1 / 2 : ℝ) * |t| ^ 3 * |Real.sin (1 / t)| := by
            rw [abs_pow, sq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
        _ ≤ t ^ 2 + (1 / 2 : ℝ) * |t| ^ 3 := by
            linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (1 / 2 : ℝ) * |t| ^ 3)
              (Real.abs_sin_le_one (1 / t))]
    · rw [cePhi, ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
        show t ^ 3 / t = t ^ 2 by field_simp [ht0], abs_of_nonneg (sq_nonneg t)]
      linarith [pow_nonneg (abs_nonneg t) 3]
  · exact ((by rw [cePhiDeriv_of_nonneg hx.le]; simpa using hasDerivAt_pow 3 x :
      HasDerivAt (fun y : ℝ ↦ y ^ 3) (cePhiDeriv x) x)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ (hy : 0 < _) ↦ cePhi_of_nonneg hy.le)

private lemma continuous_cePhi : Continuous cePhi :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cePhi x).continuousAt

private lemma continuous_cePhiDeriv : Continuous cePhiDeriv := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hdiv : ContinuousAt (fun y : ℝ ↦ (1 : ℝ) / y) x :=
      continuousAt_const.div continuousAt_id hx.ne
    have hcont : ContinuousAt (fun y : ℝ ↦ 3 * y ^ 2 + 2 * y ^ 3 * Real.sin (1 / y) -
        (1 / 2 : ℝ) * y ^ 2 * Real.cos (1 / y)) x :=
      (((continuous_const.mul (continuous_id.pow 2)).continuousAt.add
        ((continuous_const.mul (continuous_id.pow 3)).continuousAt.mul
          (Real.continuous_sin.continuousAt.comp hdiv))).sub
        ((continuous_const.mul (continuous_id.pow 2)).continuousAt.mul
          (Real.continuous_cos.continuousAt.comp hdiv)))
    exact hcont.congr (eventually_of_mem (isOpen_Iio.mem_nhds hx)
      fun _ hy ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hy h).symm)
  · rw [ContinuousAt, cePhiDeriv_zero]
    have hlim : Tendsto (fun y : ℝ ↦ (7 / 2 : ℝ) * y ^ 2 + 2 * |y| ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using
        (by fun_prop : Continuous fun y : ℝ ↦ (7 / 2 : ℝ) * y ^ 2 + 2 * |y| ^ 3).tendsto 0
    refine squeeze_zero_norm (fun y ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    by_cases hy : y < 0
    · rw [cePhiDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      have h1 : |3 * y ^ 2| = 3 * y ^ 2 := abs_of_nonneg (by positivity)
      have h2 : |2 * y ^ 3 * Real.sin (1 / y)| ≤ 2 * |y| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      have h3 : |(1 / 2 : ℝ) * y ^ 2 * Real.cos (1 / y)| ≤ (1 / 2 : ℝ) * y ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      linarith [abs_sub (3 * y ^ 2 + 2 * y ^ 3 * Real.sin (1 / y))
        ((1 / 2 : ℝ) * y ^ 2 * Real.cos (1 / y)),
        abs_add_le (3 * y ^ 2) (2 * y ^ 3 * Real.sin (1 / y))]
    · rw [cePhiDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hy, abs_of_nonneg (by positivity)]
      linarith [sq_nonneg y, pow_nonneg (abs_nonneg y) 3]
  · exact (continuous_const.mul (continuous_id.pow 2)).continuousAt.congr
      (eventually_of_mem (isOpen_Ioi.mem_nhds hx)
        fun _ (hy : 0 < _) ↦ (cePhiDeriv_of_nonneg hy.le).symm)

private lemma cePhiDeriv_ge_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (-1 : ℝ) 0) :
    (1 / 2 : ℝ) * x ^ 2 ≤ cePhiDeriv x := by
  rw [cePhiDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2.le.trans (by norm_num)⟩
  have hle : |2 * x ^ 3 * Real.sin (1 / x)| ≤ 2 * x ^ 2 := by
    calc |2 * x ^ 3 * Real.sin (1 / x)|
        = 2 * |x| ^ 2 * |x| * |Real.sin (1 / x)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow, pow_succ]; ring
      _ ≤ 2 * |x| ^ 2 * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = 2 * x ^ 2 := by rw [sq_abs]; ring
  have h2 : -((1 / 2 : ℝ) * x ^ 2) ≤ -((1 / 2 : ℝ) * x ^ 2 * Real.cos (1 / x)) := by
    nlinarith [Real.cos_le_one (1 / x), show (0 : ℝ) ≤ (1 / 2 : ℝ) * x ^ 2 by positivity]
  linarith [(abs_le.mp hle).1]

private lemma strictMonoOn_cePhi : StrictMonoOn cePhi (Set.Icc (-1 : ℝ) 1) := by
  have hleft : StrictMonoOn cePhi (Set.Icc (-1 : ℝ) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 0) continuous_cePhi.continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hasDerivAt_cePhi x).deriv]
    exact lt_of_lt_of_le (by have := hx.2.ne; positivity)
      (cePhiDeriv_ge_of_mem_Ico ⟨hx.1.le, hx.2⟩)
  have hright : StrictMonoOn cePhi (Set.Icc (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    rw [cePhi_of_nonneg ha.1, cePhi_of_nonneg hb.1]; exact pow_lt_pow_left₀ hab ha.1 (by norm_num)
  intro a ha b hb hab
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hleft ⟨ha.1, hab.le.trans hb0⟩ ⟨ha.1.trans hab.le, hb0⟩ hab
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact hright ⟨ha0, ha.2⟩ ⟨ha0.trans hab.le, hb.2⟩ hab
    · exact (hleft ⟨ha.1, ha0.le⟩ ⟨by norm_num, le_rfl⟩ ha0).trans
        (hright ⟨le_rfl, by norm_num⟩ ⟨hb0.le, hb.2⟩ hb0)

end ScalarPotential

section MeasureAndLpWitness

private noncomputable def ceMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

private lemma ceMeasure_univ : ceMeasure Set.univ = 1 := by
  rw [ceMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma ceMeasure_real_univ : ceMeasure.real Set.univ = 1 := by
  simp [Measure.real, ceMeasure_univ]

private lemma isFiniteMeasure_ceMeasure : IsFiniteMeasure ceMeasure := ⟨by simp [ceMeasure_univ]⟩
private lemma isAtomless_ceMeasure : IsAtomless ceMeasure := IsAtomless.restrict measurableSet_Icc

private noncomputable def constLp1 (c : ℝ) : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure :=
  have := isFiniteMeasure_ceMeasure; (memLp_const (c • unitE)).toLp (fun _ ↦ c • unitE)

private lemma constLp1_coeFn (c : ℝ) :
    (constLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[ceMeasure] fun _ ↦ c • unitE :=
  have := isFiniteMeasure_ceMeasure; (memLp_const (c • unitE)).coeFn_toLp

private noncomputable def constLpInf (c : ℝ) : Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeasure :=
  have := isFiniteMeasure_ceMeasure; (memLp_const (p := ∞) (c • unitE)).toLp (fun _ ↦ c • unitE)

private lemma constLpInf_coeFn (c : ℝ) :
    (constLpInf c : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[ceMeasure] fun _ ↦ c • unitE :=
  have := isFiniteMeasure_ceMeasure; (memLp_const (p := ∞) (c • unitE)).coeFn_toLp

private noncomputable def constFeasible {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    feasibleSet symmIntervalU ceMeasure :=
  ⟨constLp1 c, by
    rw [mem_feasibleSet_iff]
    filter_upwards [constLp1_coeFn c] with x hx; rw [hx]; exact unitE_mem_symmIntervalU hc⟩

private noncomputable def intCoord (u : feasibleSet symmIntervalU ceMeasure) : ℝ :=
  ∫ x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 ∂ceMeasure

private lemma integrable_coord (w : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure) :
    Integrable (fun x ↦ (w : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) ceMeasure :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).integrable_comp (L1.integrable_coeFn w)

private lemma dualityPairing_constLpInf (c : ℝ) (w : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure) :
    dualityPairing (constLpInf c) w =
      c * ∫ x, (w : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 ∂ceMeasure := by
  rw [dualityPairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [constLpInf_coeFn c] with x hx
  rw [hx, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitE, EuclideanSpace.single]

private lemma intCoord_eq_dualityPairing (u : feasibleSet symmIntervalU ceMeasure) :
    intCoord u = dualityPairing (constLpInf 1) u.1 := by
  simpa [one_mul, intCoord] using (dualityPairing_constLpInf 1 u.1).symm

private lemma intCoord_constFeasible {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    intCoord (constFeasible hc) = c := by
  rw [intCoord]
  have hae : (fun x ↦ ((constFeasible hc).1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) =ᵐ[ceMeasure]
      fun _ ↦ c := by
    filter_upwards [constLp1_coeFn c] with x hx
    change ((constLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) x) 0 = c
    rw [hx, smul_unitE_apply]
  rw [integral_congr_ae hae, integral_const, ceMeasure_real_univ, smul_eq_mul, one_mul]

private lemma intCoord_mem_Icc (u : feasibleSet symmIntervalU ceMeasure) :
    intCoord u ∈ Set.Icc (-1 : ℝ) 1 := by
  have := isFiniteMeasure_ceMeasure
  have hle : ∫ _ : ℝ, (-1 : ℝ) ∂ceMeasure ≤ intCoord u := integral_mono_ae
    (integrable_const _) (integrable_coord u.1) ((mem_feasibleSet_iff.mp u.2).mono fun _ h ↦ h.1)
  have hge : intCoord u ≤ ∫ _ : ℝ, (1 : ℝ) ∂ceMeasure := integral_mono_ae
    (integrable_coord u.1) (integrable_const _) ((mem_feasibleSet_iff.mp u.2).mono fun _ h ↦ h.2)
  simp only [integral_const, ceMeasure_real_univ, smul_eq_mul, one_mul] at hle hge
  exact ⟨hle, hge⟩

private lemma norm_sub_constFeasible_eq (u : feasibleSet symmIntervalU ceMeasure)
    {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (hge : ∀ᵐ x ∂ceMeasure, c ≤ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) :
    ‖u.1 - (constFeasible hc).1‖ = intCoord u - c := by
  have := isFiniteMeasure_ceMeasure
  rw [L1.norm_eq_integral_norm]
  have hae : (fun x ↦ ‖((u.1 - (constFeasible hc).1 : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure) :
      ℝ → EuclideanSpace ℝ (Fin 1)) x‖) =ᵐ[ceMeasure]
      fun x ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 - c := by
    filter_upwards [Lp.coeFn_sub u.1 (constFeasible hc).1, constLp1_coeFn c, hge] with x hs h1 hcx
    rw [hs, Pi.sub_apply, norm_fin_one, PiLp.sub_apply]
    change |((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x) 0 -
      ((constLp1 c : ℝ → EuclideanSpace ℝ (Fin 1)) x) 0| = _
    rw [h1, smul_unitE_apply, abs_of_nonneg (sub_nonneg.mpr hcx)]
  rw [integral_congr_ae hae, integral_sub (integrable_coord u.1) (integrable_const c),
    integral_const, ceMeasure_real_univ, smul_eq_mul, one_mul]; rfl

private lemma abs_intCoord_sub_le_norm (u : feasibleSet symmIntervalU ceMeasure)
    {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    |intCoord u - c| ≤ ‖u.1 - (constFeasible hc).1‖ := by
  have := isFiniteMeasure_ceMeasure
  have heq : intCoord u - c = ∫ x, ((u.1 - (constFeasible hc).1 :
      Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure) : ℝ → EuclideanSpace ℝ (Fin 1)) x 0
      ∂ceMeasure := by
    conv_lhs => rw [← intCoord_constFeasible hc, intCoord, intCoord,
      ← integral_sub (integrable_coord u.1) (integrable_coord (constFeasible hc).1)]
    refine integral_congr_ae ((Lp.coeFn_sub u.1 (constFeasible hc).1).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.sub_apply, PiLp.sub_apply]
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_mono_ae (integrable_coord _).norm (L1.integrable_coeFn _).norm ?_
  filter_upwards with x; rw [Real.norm_eq_abs, norm_fin_one]

private lemma sq_intCoord_le_integral_norm_rpow (u : feasibleSet symmIntervalU ceMeasure) :
    (intCoord u) ^ 2 ≤
      ∫ x, ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x‖ ^ (2 : ℝ) ∂ceMeasure := by
  have := isFiniteMeasure_ceMeasure
  have hsq_int :
      Integrable (fun x ↦ ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) ^ 2) ceMeasure := by
    refine Integrable.of_mem_Icc (-1 : ℝ) 1
      ((integrable_coord u.1).aestronglyMeasurable.pow 2).aemeasurable ?_
    filter_upwards [mem_feasibleSet_iff.mp u.2] with x hx
    exact ⟨by linarith [sq_nonneg ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0)],
      by nlinarith [hx.1, hx.2]⟩
  have hrhs : ∫ x, ‖(u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x‖ ^ (2 : ℝ) ∂ceMeasure =
      ∫ x, ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) ^ 2 ∂ceMeasure := by
    refine integral_congr_ae ?_; filter_upwards with x; rw [norm_fin_one, Real.rpow_two, sq_abs]
  rw [hrhs]
  let c := intCoord u
  have h0 : 0 ≤ ∫ x, ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 - c) ^ 2 ∂ceMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 - c) ^ 2) =
      fun x ↦ ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) ^ 2 -
        (2 * c * (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 - c ^ 2) := by ext x; ring
  have hlin : Integrable (fun x ↦ 2 * c * (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 - c ^ 2)
      ceMeasure := ((integrable_coord u.1).const_mul (2 * c)).sub (integrable_const (c ^ 2))
  rw [hexp, integral_sub hsq_int hlin,
    integral_sub ((integrable_coord u.1).const_mul (2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, ceMeasure_real_univ, smul_eq_mul, one_mul] at h0
  change 0 ≤ (∫ x, ((u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0) ^ 2 ∂ceMeasure) -
    (2 * c * c - c ^ 2) at h0
  linarith

private lemma norm_constLpInf_sub_le (c₁ c₂ : ℝ) :
    ‖constLpInf c₁ - constLpInf c₂‖ ≤ |c₁ - c₂| := by
  rw [Lp.norm_def]
  have hae : ((constLpInf c₁ - constLpInf c₂ : Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeasure) :
      ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[ceMeasure] fun _ ↦ (c₁ - c₂) • unitE := by
    filter_upwards [Lp.coeFn_sub (constLpInf c₁) (constLpInf c₂),
      constLpInf_coeFn c₁, constLpInf_coeFn c₂] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, ← sub_smul]
  rw [eLpNorm_congr_ae hae]
  have hm : AEStronglyMeasurable (fun _ : ℝ ↦ (c₁ - c₂) • unitE) ceMeasure :=
    aestronglyMeasurable_const
  have hle : eLpNorm (fun _ : ℝ ↦ (c₁ - c₂) • unitE) ∞ ceMeasure ≤ ENNReal.ofReal |c₁ - c₂| := by
    simpa using eLpNorm_le_of_ae_bound (p := ∞) hm
      (Eventually.of_forall fun _ ↦ by rw [norm_fin_one, smul_unitE_apply])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (abs_nonneg _))

end MeasureAndLpWitness

section CounterexampleRegloc

private noncomputable def ceObj (u : feasibleSet symmIntervalU ceMeasure) : ℝ :=
  cePhi (intCoord u)

private noncomputable def ceSwitch (u : feasibleSet symmIntervalU ceMeasure) :
    Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeasure :=
  constLpInf (cePhiDeriv (intCoord u))

private lemma ceStandingAssumption : StandingAssumption symmIntervalU ceMeasure ceObj where
  isFiniteMeasure := isFiniteMeasure_ceMeasure
  isAtomless := isAtomless_ceMeasure
  isCompact := isCompact_symmIntervalU
  convex := convex_symmIntervalU
  nontrivial := ⟨⟨(-1 : ℝ) • unitE, unitE_mem_symmIntervalU ⟨le_rfl, by norm_num⟩⟩,
    ⟨(1 : ℝ) • unitE, unitE_mem_symmIntervalU ⟨by norm_num, le_rfl⟩⟩, fun h ↦ by
      have h0 := congrArg (fun x : symmIntervalU ↦ x.1 0) h
      rw [smul_unitE_apply (-1 : ℝ), smul_unitE_apply (1 : ℝ)] at h0; norm_num at h0⟩
  weakSeqContinuous u u₀ hlim :=
    (continuous_cePhi.continuousAt.tendsto).comp (by
      simp_rw [intCoord_eq_dualityPairing]
      exact tendsto_dualityPairing_of_tendsto_toWeakSpace _ hlim)

private lemma ceSwitchingAssumption :
    SwitchingAssumption ceStandingAssumption.convex ceObj ceSwitch where
  hasGateauxDeriv u v huv := by
    let a : ℝ := intCoord u
    let b : ℝ := ∫ x, (v : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 ∂ceMeasure
    have hd : HasDerivAt (fun t : ℝ ↦ cePhi (a + t * b)) (cePhiDeriv a * b) 0 := by
      have hc : HasDerivAt (cePhi ∘ fun t : ℝ ↦ a + t * b) (cePhiDeriv (a + 0 * b) * b) 0 :=
        (hasDerivAt_cePhi (a + 0 * b)).comp 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)
      rwa [zero_mul, add_zero] at hc
    have htend : Tendsto (fun t : ℝ ↦ (cePhi (a + t * b) - cePhi a) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (cePhiDeriv a * b)) := by
      have hsl := hd.tendsto_slope_zero
      simp only [zero_add, zero_mul, add_zero, smul_eq_mul, inv_mul_eq_div] at hsl
      exact hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    dsimp only [ceSwitch]; rw [dualityPairing_constLpInf (cePhiDeriv a) v]
    refine htend.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    split_ifs
    have hcoord : intCoord ⟨u.1 + t • v, add_smul_mem_feasibleSet ceStandingAssumption.convex
        huv htIcc.1 htIcc.2⟩ = a + t * b := by
      rw [intCoord]
      have hae : (fun x ↦ ((u.1 + t • v : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure) :
          ℝ → EuclideanSpace ℝ (Fin 1)) x 0) =ᵐ[ceMeasure]
          fun x ↦ (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 +
            t * (v : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 := by
        filter_upwards [Lp.coeFn_add u.1 (t • v), Lp.coeFn_smul t v] with x ha hs
        rw [ha, Pi.add_apply, PiLp.add_apply, hs, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      rw [integral_congr_ae hae, integral_add (integrable_coord u.1)
        ((integrable_coord v).const_mul t), integral_const_mul]; rfl
    rw [ceObj, ceObj, hcoord]
  weakStrongContinuous u u₀ hlim := by
    have hcoord : Tendsto (fun n ↦ intCoord (u n)) atTop (𝓝 (intCoord u₀)) := by
      simp_rw [intCoord_eq_dualityPairing]
      exact tendsto_dualityPairing_of_tendsto_toWeakSpace _ hlim
    have h0 : Tendsto (fun n ↦ |cePhiDeriv (intCoord (u n)) - cePhiDeriv (intCoord u₀)|)
        atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        tendsto_iff_norm_sub_tendsto_zero.mp
          ((continuous_cePhiDeriv.continuousAt.tendsto).comp hcoord)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_constLpInf_sub_le _ _) h0)

private lemma ceUStar_isStronglySubregular_and_radius :
    let hNeg : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    let uStar := constFeasible hNeg
    IsCriticalPoint ceSwitch uStar ∧
    IsStronglySubregular ceSwitch uStar ∧
    subregularityRadius ceSwitch uStar = 1 := by
  have hNeg : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  let uStar := constFeasible hNeg
  have huStar_coord : intCoord uStar = -1 := intCoord_constFeasible hNeg
  have hnorm_eq : ∀ u : feasibleSet symmIntervalU ceMeasure,
      ‖u.1 - uStar.1‖ = intCoord u + 1 := fun u ↦ by
    rw [norm_sub_constFeasible_eq u hNeg ((mem_feasibleSet_iff.mp u.2).mono fun _ hx ↦ hx.1),
      sub_neg_eq_add]
  have hcrit : IsCriticalPoint ceSwitch uStar := by
    refine ⟨-ceSwitch uStar, ⟨uStar.2, fun u hu ↦ ?_⟩, (add_neg_cancel (ceSwitch uStar)).symm⟩
    have hneg : ∀ w : Lp (EuclideanSpace ℝ (Fin 1)) 1 ceMeasure,
        dualityPairing (-ceSwitch uStar) w = -dualityPairing (ceSwitch uStar) w := fun w ↦ by
      simpa using dualityPairing_smul_left (-1 : ℝ) (ceSwitch uStar) w
    let u' : feasibleSet symmIntervalU ceMeasure := ⟨u, hu⟩
    have hp1 : dualityPairing (ceSwitch uStar) u = cePhiDeriv (-1) * intCoord u' := by
      rw [ceSwitch, huStar_coord]; exact dualityPairing_constLpInf (cePhiDeriv (-1)) u
    have hp2 : dualityPairing (ceSwitch uStar) uStar.1 = cePhiDeriv (-1) * (-1) := by
      rw [ceSwitch, huStar_coord]
      simpa [intCoord] using (dualityPairing_constLpInf (cePhiDeriv (-1)) uStar.1).trans
        (congrArg (cePhiDeriv (-1) * ·) huStar_coord)
    rw [dualityPairing_sub_right, hneg u, hneg uStar.1, hp1, hp2]
    nlinarith [cePhiDeriv_ge_of_mem_Ico ⟨le_rfl, by norm_num⟩, (intCoord_mem_Icc u').1]
  have hsubreg : ∀ κ : ℝ, 0 < κ → κ < 1 → IsStronglySubregularWith ceSwitch uStar κ := by
    intro κ hκ0 hκ1 ε hε
    let δ : ℝ := (1 / 2 : ℝ) * (1 - κ) ^ 2
    refine ⟨δ, mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hκ1)), fun u ξ hle hmem hξ ↦ ?_⟩
    by_cases heq : u = uStar
    · subst heq; simpa using hε
    · exfalso
      have hpos : 0 < ‖u.1 - uStar.1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ heq (Subtype.ext h))
      rw [hnorm_eq u] at hpos hle
      have hphi_ge : δ ≤ cePhiDeriv (intCoord u) := by
        have h1 := cePhiDeriv_ge_of_mem_Ico
          (⟨by linarith, by linarith⟩ : intCoord u ∈ Set.Ico (-1) 0)
        have h3 : (1 - κ) ^ 2 ≤ (intCoord u) ^ 2 := by nlinarith [sub_pos.mpr hκ1]
        dsimp only [δ]; linarith
      obtain ⟨η, hη, rfl⟩ := hmem
      have hpair_ge : cePhiDeriv (intCoord u) * ‖u.1 - uStar.1‖ ≤
          dualityPairing (ceSwitch u) (u.1 - uStar.1) := by
        have h1 : ∫ x, (u.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 ∂ceMeasure = intCoord u := rfl
        have h2 : ∫ x, (uStar.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x 0 ∂ceMeasure = -1 :=
          huStar_coord
        rw [ceSwitch, dualityPairing_sub_right, dualityPairing_constLpInf _ u.1,
          dualityPairing_constLpInf _ uStar.1, h1, h2, hnorm_eq u]; ring_nf; rfl
      have hpair_le : dualityPairing (ceSwitch u) (u.1 - uStar.1) ≤
          ‖ceSwitch u + η‖ * ‖u.1 - uStar.1‖ := by
        have hle0 : 0 ≤ dualityPairing η (u.1 - uStar.1) := by
          have hs := hη.2 uStar.1 uStar.2
          rw [show uStar.1 - u.1 = (-1 : ℝ) • (u.1 - uStar.1) by module,
            dualityPairing_smul_right] at hs
          linarith
        have hsum : dualityPairing (ceSwitch u) (u.1 - uStar.1) ≤
            dualityPairing (ceSwitch u + η) (u.1 - uStar.1) := by
          rw [dualityPairing_add_left]; linarith
        exact hsum.trans ((le_abs_self _).trans (abs_dualityPairing_le _ _))
      linarith [le_of_mul_le_mul_right (hpair_ge.trans hpair_le) (by rw [hnorm_eq u]; exact hpos)]
  have hsubreg_exists : IsStronglySubregular ceSwitch uStar :=
    ⟨hcrit, 1 / 2, by norm_num, hsubreg (1 / 2) (by norm_num) (by norm_num)⟩
  have hrad_ge : (1 : ℝ≥0∞) ≤ subregularityRadius ceSwitch uStar := by
    refine le_sSup_iff.mpr fun b hb ↦ ?_
    by_contra! hlt
    cases b with
    | top => exact not_lt_of_ge le_top hlt
    | coe r =>
      have hr1 : (r : ℝ) < 1 := by exact_mod_cast hlt
      let k : ℝ := ((r : ℝ) + 1) / 2
      have hk0 : 0 < k := div_pos (add_pos_of_nonneg_of_pos r.2 one_pos) two_pos
      have hk1 : k < 1 := by dsimp [k]; linarith
      let kr : ℝ≥0 := ⟨k, hk0.le⟩
      have hle : (kr : ℝ≥0∞) ≤ (r : ℝ≥0∞) := hb ⟨kr, ⟨hk0, hsubreg k hk0 hk1⟩, rfl⟩
      have hle' : k ≤ (r : ℝ) := by exact_mod_cast hle
      dsimp [k] at hle'; linarith
  have hrad_le : subregularityRadius ceSwitch uStar ≤ 1 := by
    refine sSup_le ?_; rintro _ ⟨κ, ⟨_, hκ_sub⟩, rfl⟩
    have hZero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let uZero := constFeasible hZero
    have hdist0 : ‖uZero.1 - uStar.1‖ = 1 := by
      rw [hnorm_eq uZero, intCoord_constFeasible hZero]; norm_num
    have hQ0 : ceSwitch uZero = 0 := by
      rw [ceSwitch, intCoord_constFeasible hZero, cePhiDeriv_zero]
      exact Lp.ext (by
        filter_upwards [constLpInf_coeFn 0,
          Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) ∞ ceMeasure] with x h1 h2
        rw [h1, h2, zero_smul, Pi.zero_apply])
    have hmem0 : (0 : Lp (EuclideanSpace ℝ (Fin 1)) ∞ ceMeasure) ∈ optimalityMap ceSwitch uZero :=
      ⟨0, ⟨uZero.2, fun u _ ↦ by simp [dualityPairing_zero_left]⟩, by rw [hQ0, add_zero]⟩
    by_contra! hgt
    have hκ_ge : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hgt.le
    obtain ⟨δ, hδ0, hδ⟩ := hκ_sub (1 / 2) (by norm_num)
    linarith [hδ uZero 0 (by rw [hdist0]; exact hκ_ge) hmem0 (by simpa using hδ0)]
  exact ⟨hcrit, hsubreg_exists, le_antisymm hrad_le hrad_ge⟩

/-- **Erratum Counterexample 2 (`regloc` on the open ball `‖u_η - u*‖_{L¹} < \hat\kappa_{u*}`)**:
under `StandingAssumption` and `SwitchingAssumption` on `U = [-1, 1]` and `μ = volume|_{[0, 1]}`,
with `u* ≡ -1` a strongly subregular bang-bang local minimizer (`subregularityRadius Q u* = 1`),
and `p = 2`, there exist arbitrarily small `η > 0` and local minimizers `u_η` of
`pRegObjective J 2 η` with `1 / 2 ≤ ‖u_η - u*‖_{L¹} < 1 = subregularityRadius Q u*`. -/
theorem regloc_counterexample_open_ball :
    ∃ (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (μ : Measure ℝ)
      (J : feasibleSet U μ → ℝ) (Q : feasibleSet U μ → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
      (uStar : feasibleSet U μ) (p : ℝ) (hSA : StandingAssumption U μ J),
      SwitchingAssumption hSA.convex J Q ∧ IsLocalMinimizer J uStar ∧
      IsBangBang U μ uStar.1 ∧ IsStronglySubregular Q uStar ∧ 1 < p ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧
        ∃ uη : feasibleSet U μ, IsLocalMinimizer (pRegObjective J p η) uη ∧
          ENNReal.ofReal ‖uη.1 - uStar.1‖ < subregularityRadius Q uStar ∧
          ε ≤ ‖uη.1 - uStar.1‖ := by
  have hNeg : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  let uStar := constFeasible hNeg
  obtain ⟨_, hSubreg, hRad⟩ := ceUStar_isStronglySubregular_and_radius
  have hLocMin : IsLocalMinimizer ceObj uStar := by
    refine isLocalMinimizer_iff.mpr ⟨1, one_pos, fun u _ ↦ ?_⟩
    rw [ceObj, ceObj, intCoord_constFeasible hNeg]
    exact strictMonoOn_cePhi.monotoneOn hNeg (intCoord_mem_Icc u) (intCoord_mem_Icc u).1
  have hBB : IsBangBang symmIntervalU ceMeasure uStar.1 := by
    rw [isBangBang_iff]
    filter_upwards [constLp1_coeFn (-1 : ℝ)] with x hx
    change ((constLp1 (-1 : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1)) x) ∈
      Set.extremePoints ℝ symmIntervalU
    rw [hx]; exact neg_unit_mem_extremePoints_symmIntervalU
  refine ⟨1, symmIntervalU, ceMeasure, ceObj, ceSwitch, uStar, 2, ceStandingAssumption,
    ceSwitchingAssumption, hLocMin, hBB, hSubreg, by norm_num, 1 / 2, by norm_num, ?_⟩
  intro η₀ hη₀
  let k : ℕ := max 3 (Nat.ceil (11 / (8 * Real.pi * η₀)) + 1)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 3 _
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ceil : 11 / (8 * Real.pi * η₀) < (k : ℝ) := (Nat.le_ceil _).trans_lt (by
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 3 _))
  let tK : ℝ := 1 / (2 * (k : ℝ) * Real.pi)
  let sK : ℝ := 1 / ((2 * (k : ℝ) + 1) * Real.pi)
  let ηK : ℝ := (11 / 4 : ℝ) * tK
  have hsK0 : 0 < sK := by positivity
  have htK0 : 0 < tK := by positivity
  have hs_lt_t : sK < tK := one_div_lt_one_div_of_lt (by positivity) (by nlinarith [Real.pi_pos])
  have htK_half : tK < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by have := Real.two_le_pi; nlinarith)
  have hηK_lt : ηK < η₀ := by
    have hmul : 11 < (k : ℝ) * (8 * Real.pi * η₀) :=
      (div_lt_iff₀ (by positivity : 0 < 8 * Real.pi * η₀)).mp hk_ceil
    rw [show ηK = 11 / (8 * (k : ℝ) * Real.pi) by dsimp [ηK, tK]; ring]
    exact (div_lt_iff₀ (by positivity : 0 < 8 * (k : ℝ) * Real.pi)).mpr (by linarith)
  let G : ℝ → ℝ := fun t ↦ cePhi (-t) + (ηK / 2) * t ^ 2
  have hG_cont : Continuous G :=
    (continuous_cePhi.comp continuous_neg).add (continuous_const.mul (continuous_id.pow 2))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-cePhiDeriv (-t) + ηK * t) t := fun t ↦
    (by simpa [Function.comp_def] using (hasDerivAt_cePhi (-t)).comp t (hasDerivAt_id t).neg :
      HasDerivAt (fun s : ℝ ↦ cePhi (-s)) (-cePhiDeriv (-t)) t).add
      (by convert (hasDerivAt_pow 2 t).const_mul (ηK / 2) using 1; ring)
  have hGsK_neg : -cePhiDeriv (-sK) + ηK * sK < 0 := by
    have hsK_eq : 1 / sK = ((2 * k : ℕ) : ℝ) * Real.pi + Real.pi := by
      dsimp [sK]; rw [one_div_one_div]; push_cast; ring
    have hphi' : cePhiDeriv (-sK) = (7 / 2 : ℝ) * sK ^ 2 := by
      rw [cePhiDeriv_neg hsK0, hsK_eq, Real.sin_add_pi, Real.sin_nat_mul_pi, neg_zero,
        Real.cos_add_pi, Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]; ring
    have hrel : 2 * (k : ℝ) * tK = (2 * (k : ℝ) + 1) * sK := by
      dsimp [tK, sK]; field_simp [hk0.ne', Real.pi_pos.ne']
    have ht_le_s : tK ≤ (7 / 6 : ℝ) * sK := by nlinarith
    have hηs : ηK * sK ≤ (77 / 24 : ℝ) * sK ^ 2 := by dsimp [ηK]; nlinarith [hsK0]
    nlinarith [sq_pos_of_pos hsK0]
  have hGtK_pos : 0 < -cePhiDeriv (-tK) + ηK * tK := by
    have htK_eq : 1 / tK = ((2 * k : ℕ) : ℝ) * Real.pi := by
      dsimp [tK]; rw [one_div_one_div]; push_cast; ring
    have hphi' : cePhiDeriv (-tK) = (5 / 2 : ℝ) * tK ^ 2 := by
      rw [cePhiDeriv_neg htK0, htK_eq, Real.sin_nat_mul_pi,
        Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow]; ring
    dsimp [ηK]; nlinarith [sq_pos_of_pos htK0]
  obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs_lt_t.le) hG_cont.continuousOn
  have htStar_ne_s : tStar ≠ sK := by
    rintro rfl
    have hlim : Tendsto (fun t ↦ (G t - G sK) / (t - sK)) (𝓝[>] sK)
        (𝓝 (-cePhiDeriv (-sK) + ηK * sK)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hG_deriv sK)).mono_left
        (nhdsWithin_mono sK fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ slope_def_field G sK t
    linarith [ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hs_lt_t) fun _ ht ↦
      div_nonneg (sub_nonneg.mpr (htStar_min ⟨ht.1.le, ht.2.le⟩)) (sub_pos.mpr ht.1).le)]
  have htStar_ne_t : tStar ≠ tK := by
    rintro rfl
    have hlim : Tendsto (fun t ↦ (G t - G tK) / (t - tK)) (𝓝[<] tK)
        (𝓝 (-cePhiDeriv (-tK) + ηK * tK)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hG_deriv tK)).mono_left
        (nhdsWithin_mono tK fun _ ht ↦ ne_of_lt ht)).congr fun t ↦ slope_def_field G tK t
    linarith [le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hs_lt_t) fun _ ht ↦
      div_nonpos_iff.mpr
        (Or.inl ⟨sub_nonneg.mpr (htStar_min ⟨ht.1.le, ht.2.le⟩), (sub_neg.mpr ht.2).le⟩))]
  have hs_lt_tStar : sK < tStar := lt_of_le_of_ne htStar_mem.1 htStar_ne_s.symm
  have htStar_lt_t : tStar < tK := lt_of_le_of_ne htStar_mem.2 htStar_ne_t
  have hNegT : -tStar ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let uη := constFeasible hNegT
  have hloc_uη : IsLocalMinimizer (pRegObjective ceObj 2 ηK) uη := by
    refine isLocalMinimizer_iff.mpr ⟨min (tStar - sK) (tK - tStar),
      lt_min (sub_pos.mpr hs_lt_tStar) (sub_pos.mpr htStar_lt_t), fun u hu ↦ ?_⟩
    have habs := abs_le.mp ((abs_intCoord_sub_le_norm u hNegT).trans hu)
    have hG_le : G tStar ≤ G (-intCoord u) := htStar_min
      ⟨by linarith [min_le_left (tStar - sK) (tK - tStar)],
       by linarith [min_le_right (tStar - sK) (tK - tStar)]⟩
    have huη_int : ∫ x, ‖(uη.1 : ℝ → EuclideanSpace ℝ (Fin 1)) x‖ ^ (2 : ℝ) ∂ceMeasure =
        tStar ^ 2 := by
      rw [integral_congr_ae (by
        filter_upwards [constLp1_coeFn (-tStar)] with x hx
        change ‖(constLp1 (-tStar) : ℝ → EuclideanSpace ℝ (Fin 1)) x‖ ^ (2 : ℝ) = tStar ^ 2
        rw [hx, norm_fin_one, smul_unitE_apply, Real.rpow_two, sq_abs, neg_sq]),
        integral_const, ceMeasure_real_univ, smul_eq_mul, one_mul]
    rw [pRegObjective_apply, ceObj, intCoord_constFeasible hNegT, huη_int]
    refine hG_le.trans ?_
    dsimp only [G]; rw [pRegObjective_apply, ceObj, neg_neg, neg_sq]
    linarith [mul_le_mul_of_nonneg_left (sq_intCoord_le_integral_norm_rpow u)
      (by positivity : 0 ≤ ηK / 2)]
  have huη_dist : ‖uη.1 - uStar.1‖ = 1 - tStar := by
    rw [norm_sub_constFeasible_eq uη hNeg ((mem_feasibleSet_iff.mp uη.2).mono fun _ hx ↦ hx.1),
      intCoord_constFeasible hNegT]; ring
  refine ⟨ηK, by positivity, hηK_lt, uη, hloc_uη, ?_, ?_⟩
  · rw [hRad, huη_dist, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
  · rw [huη_dist]; linarith

end CounterexampleRegloc

end Papers.arxiv_2307_05418
