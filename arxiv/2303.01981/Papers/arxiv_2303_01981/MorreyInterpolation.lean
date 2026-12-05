module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhe Zhang, Hua Wang, "Several
   inequalities concerning interpolation in classical Fourier analysis", arXiv:2303.01981,
   https://arxiv.org/abs/2303.01981. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01981.MorreySpaces

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2303_01981.Foundations
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Interpolation Inequalities Between Morrey and $L^\infty$ Spaces

This module formalizes under standard Lean axioms the Morrey–$L^\infty$ and weak Morrey–$L^\infty$
interpolation inequalities and embedding-constant optimality results on `EuclideanSpace ℝ (Fin n)`
equipped with Lebesgue measure (`volume`) from Runzhe Zhang and Hua Wang, *Several inequalities
concerning interpolation in classical Fourier analysis* (`arXiv:2303.01981`, Section 2.2).

## Main declarations

* `Papers.«arxiv-2303.01981».memCubeMorrey_and_norm_le_of_inter_top`: strong Morrey–$L^\infty$
  interpolation $L^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq
  L^{q,\kappa}(\mathbb{R}^n)$ with constant $1$.
* `Papers.«arxiv-2303.01981».memCubeMorrey_and_norm_le_of_weak_inter_top`: weak Morrey–$L^\infty$
  interpolation $WL^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq
  L^{q,\kappa}(\mathbb{R}^n)$ with constant $(q / (q - p))^{1/q}$.
* `Papers.«arxiv-2303.01981».exists_attained_morrey_inter_top_const_one`,
  `Papers.«arxiv-2303.01981».optimal_weakMorrey_inter_top_const`: optimality of the embedding
  constants $1$ and $(q / (q - p))^{1/q}$ on Morrey and weak Morrey spaces.

## Source correspondence

* `main.tex`, Subsection 2.2:
  - Theorem 2.7 (lines 408–425): `memCubeMorrey_and_norm_le_of_inter_top`.
  - Theorem 2.8 (lines 427–457): `memCubeMorrey_and_norm_le_of_weak_inter_top`.
  - Remark 2.9 (lines 458–460): `exists_attained_morrey_inter_top_const_one` and
    `optimal_weakMorrey_inter_top_const`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_01981

private theorem setLIntegral_Ioc_rpow {B r : ℝ} (hB : 0 < B) (hr : 0 < r) :
    ∫⁻ lam in Set.Ioc 0 B, ENNReal.ofReal (lam ^ (r - 1)) = ENNReal.ofReal (B ^ r / r) := by
  have hr1 : -1 < r - 1 := by linarith
  have hint : IntegrableOn (fun lam : ℝ ↦ lam ^ (r - 1)) (Set.Ioc 0 B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).1
      (intervalIntegral.intervalIntegrable_rpow' hr1)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 B)] fun lam : ℝ ↦ lam ^ (r - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with lam hlam
    exact Real.rpow_nonneg hlam.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hB.le,
    integral_rpow (Or.inl hr1), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]

/-! ### 1. Morrey and Weak Morrey Interpolation with $L^\infty$ -/

/-- **Morrey–$L^\infty$ interpolation**: if $1 \le p < q$ and
$f \in L^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$, then
$f \in L^{q,\kappa}(\mathbb{R}^n)$ and
$\|f\|_{L^{q,\kappa}} \le \|f\|_{L^{p,\kappa}}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$. -/
theorem memCubeMorrey_and_norm_le_of_inter_top {n : ℕ} {p q κ : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MemCubeMorrey f p κ) (hftop : MeasureTheory.MemLp f ⊤ volume) :
    MemCubeMorrey f q κ ∧
      cubeMorreyNorm f q κ ≤
        (cubeMorreyNorm f p κ) ^ (p / q) * (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hq1 : 1 ≤ q := hp.trans hpq.le
  have hqp : 0 < q - p := sub_pos.2 hpq
  set M : ℝ≥0∞ := MeasureTheory.eLpNorm f ⊤ volume
  have hM_top : M ^ (q - p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hqp.le hftop.eLpNorm_ne_top
  have hae : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ M := by
    rw [show M = MeasureTheory.eLpNormEssSup f volume from
      MeasureTheory.eLpNorm_exponent_top hftop.aestronglyMeasurable]
    exact MeasureTheory.ae_le_eLpNormEssSup
  have hpow : eCubeMorreyPow f q κ ≤ eCubeMorreyPow f p κ * M ^ (q - p) := by
    refine eCubeMorreyPow_le_iff.2 fun Q hQ ↦ ?_
    have hint : ∫⁻ y in Q, ‖f y‖ₑ ^ q ∂volume ≤
        (∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume) * M ^ (q - p) := by
      rw [← lintegral_mul_const' _ _ hM_top]
      refine lintegral_mono_ae ((ae_restrict_of_ae hae).mono fun y hy ↦ ?_)
      rcases eq_or_ne ‖f y‖ₑ 0 with hy0 | hy0
      · simp [hy0, ENNReal.zero_rpow_of_pos hq0]
      · have hsplit : q = p + (q - p) := (add_sub_cancel p q).symm
        calc ‖f y‖ₑ ^ q = ‖f y‖ₑ ^ (p + (q - p)) := by rw [← hsplit]
          _ = ‖f y‖ₑ ^ p * ‖f y‖ₑ ^ (q - p) := ENNReal.rpow_add p (q - p) hy0 eNorm_ne_top
          _ ≤ ‖f y‖ₑ ^ p * M ^ (q - p) := mul_le_mul_right (ENNReal.rpow_le_rpow hy hqp.le) _
    calc (volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ q ∂volume
        ≤ (volume Q) ^ (-κ) * ((∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume) * M ^ (q - p)) :=
          mul_le_mul_right hint _
      _ = ((volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume) * M ^ (q - p) :=
          (mul_assoc _ _ _).symm
      _ ≤ eCubeMorreyPow f p κ * M ^ (q - p) :=
          mul_le_mul_left (le_eCubeMorreyPow f p κ hQ) _
  have hmorrey : eCubeMorrey f q κ ≤
      (eCubeMorrey f p κ) ^ (p / q) * M ^ (1 - p / q) := by
    rw [eCubeMorrey_def]
    refine (ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hq0.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), ← eCubeMorrey_rpow_eq f hp0 κ,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2 <;> field_simp [hq0.ne']
  have hrhs_lt : (eCubeMorrey f p κ) ^ (p / q) * M ^ (1 - p / q) < ∞ := by
    have h1 : 0 ≤ p / q := div_nonneg hp0.le hq0.le
    have h2 : 0 ≤ 1 - p / q := sub_nonneg.2 ((div_le_one hq0).2 hpq.le)
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg h1 hfp.eCubeMorrey_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg h2 hftop.eLpNorm_ne_top)
  refine ⟨(memCubeMorrey_iff_aestronglyMeasurable hq1).2
      ⟨hfp.aestronglyMeasurable, hmorrey.trans_lt hrhs_lt⟩, ?_⟩
  rw [cubeMorreyNorm_def, cubeMorreyNorm_def, ← MeasureTheory.toReal_eLpNorm]
  refine (ENNReal.toReal_mono hrhs_lt.ne hmorrey).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]

/-- **Weak Morrey–$L^\infty$ interpolation**: if $1 \le p < q$ and
$f \in WL^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$, then
$f \in L^{q,\kappa}(\mathbb{R}^n)$ and
$\|f\|_{L^{q,\kappa}} \le (q / (q - p))^{1/q} \|f\|_{WL^{p,\kappa}}^{p/q}
\|f\|_{L^\infty}^{1 - p/q}$. -/
theorem memCubeMorrey_and_norm_le_of_weak_inter_top {n : ℕ} {p q κ : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MemWeakCubeMorrey f p κ) (hftop : MeasureTheory.MemLp f ⊤ volume) :
    MemCubeMorrey f q κ ∧
      cubeMorreyNorm f q κ ≤
        (q / (q - p)) ^ (1 / q) * (weakCubeMorreyNorm f p κ) ^ (p / q) *
          (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hq1 : 1 ≤ q := hp.trans hpq.le
  have hqp : 0 < q - p := sub_pos.2 hpq
  set W : ℝ := weakCubeMorreyNorm f p κ
  set M : ℝ := MeasureTheory.lpNorm f ⊤ volume
  have hW_nn : 0 ≤ W := weakCubeMorreyNorm_nonneg f p κ
  have hM_nn : 0 ≤ M := MeasureTheory.lpNorm_nonneg
  have haeM : ∀ᵐ y ∂volume, |f y| ≤ M := by
    have h0 : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ MeasureTheory.eLpNorm f ⊤ volume := by
      rw [MeasureTheory.eLpNorm_exponent_top hftop.aestronglyMeasurable]
      exact MeasureTheory.ae_le_eLpNormEssSup
    rw [← MeasureTheory.ofReal_lpNorm hftop] at h0
    filter_upwards [h0] with y hy
    rw [Real.eNorm_eq_ofReal_abs] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hM_nn).1 hy
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hae0 : f =ᵐ[volume] 0 := haeM.mono fun y hy ↦ abs_nonpos_iff.1 (hM0 ▸ hy)
    refine ⟨(memCubeMorrey_zero hq0 κ).congr_ae hae0.symm, ?_⟩
    rw [cubeMorreyNorm_congr_ae hae0, cubeMorreyNorm_zero hq0]
    positivity
  have hpow : eCubeMorreyPow f q κ ≤
      ENNReal.ofReal (q / (q - p) * W ^ p * M ^ (q - p)) := by
    rw [eCubeMorreyPow_eq_iSup_closedCube]
    refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    set Q := closedCube c r
    have hQ : IsAxisCube Q := isAxisCube_closedCube c hr
    have hQ_meas : MeasurableSet Q := measurableSet_closedCube c r
    have hQ_pos : 0 < volume.real Q := hQ.volumeReal_pos
    rw [setLIntegral_rpow_eq_lintegral_meas_lt hQ_meas
      hfp.aestronglyMeasurable.aemeasurable.restrict hq0]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M :=
      (Set.Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
    rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hhigh : ∫⁻ lam in Set.Ioi M,
        volume {y ∈ Q | lam < |f y|} * ENNReal.ofReal (q * lam ^ (q - 1)) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_).trans lintegral_zero
      rw [mem_Ioi] at hlam
      have hv0 : volume {y ∈ Q | lam < |f y|} = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (haeM.mono fun y hy ⟨_, hlt⟩ ↦ not_lt_of_ge hy
          (hlam.trans hlt))
      rw [hv0, zero_mul]
    rw [hhigh, add_zero]
    have hlow : ∫⁻ lam in Set.Ioc 0 M,
        volume {y ∈ Q | lam < |f y|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
          ENNReal.ofReal ((volume.real Q) ^ κ * (q / (q - p) * W ^ p * M ^ (q - p))) := by
      have hstep : ∀ lam ∈ Set.Ioc 0 M,
          volume {y ∈ Q | lam < |f y|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
            ENNReal.ofReal ((volume.real Q) ^ κ * W ^ p * q) *
              ENNReal.ofReal (lam ^ (q - p - 1)) := by
        intro lam ⟨hlam0, _⟩
        have hfin : volume {y ∈ Q | lam < |f y|} ≠ ∞ :=
          ((measure_mono (sep_subset _ _)).trans_lt hQ.volume_lt_top).ne
        have hv : volume {y ∈ Q | lam < |f y|} ≤
            ENNReal.ofReal ((volume.real Q) ^ κ * (W / lam) ^ p) := by
          rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal
            (volumeReal_gt_le_weakCubeMorreyNorm hp0 hlam0 hfp hQ)
        refine (mul_le_mul_left hv _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, Real.mul_rpow hW_nn (inv_nonneg.2 hlam0.le),
          Real.inv_rpow hlam0.le, ← Real.rpow_neg hlam0.le]
        have hlam_pow : lam ^ (-p) * lam ^ (q - 1) = lam ^ (q - p - 1) := by
          rw [← Real.rpow_add hlam0]
          congr 1; ring
        calc (volume.real Q) ^ κ * (W ^ p * lam ^ (-p)) * (q * lam ^ (q - 1))
            = (volume.real Q) ^ κ * W ^ p * q * (lam ^ (-p) * lam ^ (q - 1)) := by ring
          _ = (volume.real Q) ^ κ * W ^ p * q * lam ^ (q - p - 1) := by rw [hlam_pow]
      calc ∫⁻ lam in Set.Ioc 0 M,
            volume {y ∈ Q | lam < |f y|} * ENNReal.ofReal (q * lam ^ (q - 1))
          ≤ ∫⁻ lam in Set.Ioc 0 M,
              ENNReal.ofReal ((volume.real Q) ^ κ * W ^ p * q) *
                ENNReal.ofReal (lam ^ (q - p - 1)) :=
            setLIntegral_mono (by fun_prop) hstep
        _ = ENNReal.ofReal ((volume.real Q) ^ κ * W ^ p * q) *
              ∫⁻ lam in Set.Ioc 0 M, ENNReal.ofReal (lam ^ (q - p - 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((volume.real Q) ^ κ * (q / (q - p) * W ^ p * M ^ (q - p))) := by
            rw [setLIntegral_Ioc_rpow hM_pos hqp, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hvol_pow : (volume Q) ^ (-κ) = ENNReal.ofReal ((volume.real Q) ^ (-κ)) := by
      rw [← ENNReal.ofReal_rpow_of_pos hQ_pos, measureReal_def,
        ENNReal.ofReal_toReal hQ.volume_ne_top]
    refine (mul_le_mul_right hlow _).trans_eq ?_
    rw [hvol_pow, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      ← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hmorrey : eCubeMorrey f q κ ≤
      ENNReal.ofReal ((q / (q - p)) ^ (1 / q) * W ^ (p / q) * M ^ (1 - p / q)) := by
    rw [eCubeMorrey_def]
    refine (ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hq0.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq0.le)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hW_nn, ← Real.rpow_mul hM_pos.le]
    congr 2 <;> field_simp [hq0.ne']
  refine ⟨(memCubeMorrey_iff_aestronglyMeasurable hq1).2
      ⟨hfp.aestronglyMeasurable, hmorrey.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [cubeMorreyNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmorrey).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### 2. Optimality of Morrey and Weak Morrey Embedding Constants -/

/-- **Attainment of the Morrey–$L^\infty$ constant $1$**: for every dimension $n$, $1 \le p < q$,
and $0 \le \kappa \le 1$, the indicator function of the unit half-open cube $[0, 1)^n$ belongs to
$L^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$, has strictly positive $L^{q,\kappa}$
norm, and attains equality
$\|f\|_{L^{q,\kappa}} = \|f\|_{L^{p,\kappa}}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$. -/
theorem exists_attained_morrey_inter_top_const_one (n : ℕ) {p q κ : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCubeMorrey f p κ ∧ MeasureTheory.MemLp f ⊤ volume ∧
        0 < cubeMorreyNorm f q κ ∧
        cubeMorreyNorm f q κ =
          (cubeMorreyNorm f p κ) ^ (p / q) * (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  set Q₀ := halfOpenCube (0 : Fin n → ℝ) 1
  have hQ₀ : IsAxisCube Q₀ := isAxisCube_halfOpenCube 0 one_pos
  have hvQ₀ : volume Q₀ = 1 := by
    rw [volume_halfOpenCube 0 zero_le_one, one_pow, ENNReal.ofReal_one]
  set f : EuclideanSpace ℝ (Fin n) → ℝ := Q₀.indicator fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const.indicator hQ₀.measurableSet
  have htop_eq : MeasureTheory.eLpNorm f ⊤ volume = 1 := by
    rw [MeasureTheory.eLpNorm_exponent_top hf_meas.aestronglyMeasurable]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Q₀ <;> simp [f, hx]
    · by_contra hlt
      push Not at hlt
      have hae := MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := volume)
      have hsub : Q₀ ⊆ {x | ¬ ‖f x‖ₑ ≤ MeasureTheory.eLpNormEssSup f volume} := by
        intro x hx
        simp only [mem_ofPred_eq, not_le, f, indicator_of_mem hx, eNorm_one]
        exact hlt
      exact hQ₀.volume_ne_zero (measure_mono_null hsub hae)
  have hftop : MeasureTheory.MemLp f ⊤ volume := by
    rw [memLp_iff, htop_eq]
    exact ENNReal.one_lt_top
  have hlp_top : MeasureTheory.lpNorm f ⊤ volume = 1 := by
    rw [← MeasureTheory.toReal_eLpNorm, htop_eq, ENNReal.toReal_one]
  have hmorrey_eq : ∀ {r : ℝ}, 1 ≤ r → MemCubeMorrey f r κ ∧ cubeMorreyNorm f r κ = 1 := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hind_int : ∀ Q : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Q →
        ∫⁻ y in Q, ‖f y‖ₑ ^ r ∂volume = volume (Q ∩ Q₀) := by
      intro Q hQm
      have hfun : (fun y ↦ ‖f y‖ₑ ^ r) = Q₀.indicator fun _ ↦ 1 := by
        ext y
        by_cases hy : y ∈ Q₀
        · simp [f, hy]
        · simp [f, hy, ENNReal.zero_rpow_of_pos hr0]
      rw [hfun, lintegral_indicator hQ₀.measurableSet, lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply hQ₀.measurableSet, one_mul,
        inter_comm]
    have hpow_eq : eCubeMorreyPow f r κ = 1 := by
      refine le_antisymm (eCubeMorreyPow_le_iff.2 fun Q hQ ↦ ?_) ?_
      · rw [hind_int Q hQ.measurableSet]
        rcases le_total (volume Q) 1 with hv_le | hv_ge
        · calc (volume Q) ^ (-κ) * volume (Q ∩ Q₀)
              ≤ (volume Q) ^ (-κ) * volume Q :=
                mul_le_mul_right (measure_mono inter_subset_left) _
            _ = (volume Q) ^ (-κ + 1) := by
                nth_rw 2 [← ENNReal.rpow_one (volume Q)]
                rw [← ENNReal.rpow_add (-κ) 1 hQ.volume_ne_zero hQ.volume_ne_top]
            _ ≤ 1 ^ (-κ + 1) := ENNReal.rpow_le_rpow hv_le (by linarith)
            _ = 1 := ENNReal.one_rpow _
        · have hpow_le : (volume Q) ^ (-κ) ≤ 1 := by
            have h1 : (1 : ℝ≥0∞) ^ κ ≤ (volume Q) ^ κ := ENNReal.rpow_le_rpow hv_ge hκ₀
            rw [ENNReal.one_rpow] at h1
            have hinv : ((volume Q) ^ κ)⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.2 h1
            rwa [ENNReal.rpow_neg]
          calc (volume Q) ^ (-κ) * volume (Q ∩ Q₀)
              ≤ 1 * volume Q₀ :=
                mul_le_mul' hpow_le (measure_mono inter_subset_right)
            _ = 1 := by rw [one_mul, hvQ₀]
      · have hle := le_eCubeMorreyPow f r κ hQ₀
        rwa [hind_int Q₀ hQ₀.measurableSet, inter_self, hvQ₀, ENNReal.one_rpow, one_mul] at hle
    have he_eq : eCubeMorrey f r κ = 1 := by
      rw [eCubeMorrey_def, hpow_eq, ENNReal.one_rpow]
    refine ⟨(memCubeMorrey_iff_aestronglyMeasurable hr).2
        ⟨hf_meas.aestronglyMeasurable, he_eq.trans_lt ENNReal.one_lt_top⟩, ?_⟩
    rw [cubeMorreyNorm_def, he_eq, ENNReal.toReal_one]
  obtain ⟨hfp, hnorm_p⟩ := hmorrey_eq hp
  obtain ⟨_, hnorm_q⟩ := hmorrey_eq (hp.trans hpq.le)
  refine ⟨f, hfp, hftop, by rw [hnorm_q]; exact one_pos, ?_⟩
  rw [hnorm_q, hnorm_p, hlp_top, Real.one_rpow, Real.one_rpow, mul_one]

section WeakMorreyOptimality

private noncomputable def cellCenter {n K : ℕ} (m : Fin n → Fin K) : Fin n → ℝ :=
  fun i ↦ ((m i : ℕ) : ℝ) + 1 / 2

private noncomputable def cellCube {n K : ℕ} (m : Fin n → Fin K) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  openCube (cellCenter m) (1 / 4)

private noncomputable def cellBump {n K : ℕ} (r p : ℝ) (m : Fin n → Fin K) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (cellCube m).indicator fun x ↦
    (max r (dist x.ofLp (cellCenter m)) / r) ^ (-(n : ℝ) / p)

private noncomputable def bumpSum {n : ℕ} (K : ℕ) (r p : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ ∑ m : Fin n → Fin K, cellBump r p m x

private theorem dist_gt_half_of_mem_cellCube_ne {n K : ℕ} {m₁ m₂ : Fin n → Fin K} (hne : m₁ ≠ m₂)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cellCube m₁) (hy : y ∈ cellCube m₂) :
    (1 : ℝ) / 2 < dist x.ofLp y.ofLp := by
  have hex : ∃ i : Fin n, m₁ i ≠ m₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |((m₁ i : ℕ) : ℝ) - ((m₂ i : ℕ) : ℝ)| := by
    have hne_nat : (m₁ i : ℕ) ≠ (m₂ i : ℕ) := fun h ↦ hi (Fin.ext h)
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have hle : ((m₁ i : ℕ) : ℝ) + 1 ≤ ((m₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : ((m₂ i : ℕ) : ℝ) + 1 ≤ ((m₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hcent : (1 : ℝ) ≤ dist (cellCenter m₁) (cellCenter m₂) := by
    refine h1.trans ?_
    have heq : |((m₁ i : ℕ) : ℝ) - ((m₂ i : ℕ) : ℝ)| =
        dist (cellCenter m₁ i) (cellCenter m₂ i) := by
      simp only [cellCenter, Real.dist_eq]
      ring_nf
    rw [heq]
    exact dist_le_pi_dist (cellCenter m₁) (cellCenter m₂) i
  rw [cellCube, openCube_def, mem_preimage, mem_ball] at hx hy
  have htri1 := dist_triangle (cellCenter m₁) x.ofLp (cellCenter m₂)
  have htri2 := dist_triangle x.ofLp y.ofLp (cellCenter m₂)
  have hx' : dist (cellCenter m₁) x.ofLp < 1 / 4 := by rwa [dist_comm]
  linarith

private theorem disjoint_cellCube {n K : ℕ} {m₁ m₂ : Fin n → Fin K} (hne : m₁ ≠ m₂) :
    Disjoint (cellCube m₁) (cellCube m₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h := dist_gt_half_of_mem_cellCube_ne hne hx1 hx2
  norm_num at h

private theorem cellCube_subset_halfOpenCube {n K : ℕ} (m : Fin n → Fin K) :
    cellCube m ⊆ halfOpenCube (0 : Fin n → ℝ) (K : ℝ) := by
  intro x hx
  rw [cellCube, openCube_def, mem_preimage, mem_ball, dist_pi_lt_iff (by positivity)] at hx
  rw [halfOpenCube_def]
  intro i
  have hi := hx i
  rw [cellCenter, Real.dist_eq, abs_sub_lt_iff] at hi
  have hm_lt : ((m i : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (m i).isLt
  have hm_nn : (0 : ℝ) ≤ ((m i : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Pi.zero_apply, zero_add]
  constructor <;> linarith

private theorem cellBump_bounds {n K : ℕ} {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (m : Fin n → Fin K) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cellBump r p m x ∧ cellBump r p m x ≤ 1 := by
  unfold cellBump
  by_cases hx : x ∈ cellCube m
  · rw [indicator_of_mem hx]
    have hbase : 1 ≤ max r (dist x.ofLp (cellCenter m)) / r :=
      (one_le_div hr).2 (le_max_left _ _)
    refine ⟨by positivity, ?_⟩
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg n)) hp.le)
  · simp [hx]

private theorem bumpSum_bounds {n K : ℕ} {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bumpSum K r p x ∧ bumpSum K r p x ≤ 1 := by
  classical
  unfold bumpSum
  by_cases hex : ∃ m : Fin n → Fin K, x ∈ cellCube m
  · obtain ⟨m₀, hm₀⟩ := hex
    have hsum : (∑ m : Fin n → Fin K, cellBump r p m x) = cellBump r p m₀ x := by
      refine Finset.sum_eq_single m₀ (fun m _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hnot : x ∉ cellCube m := Set.disjoint_left.1 (disjoint_cellCube hne.symm) hm₀
      simp [cellBump, hnot]
    rw [hsum]
    exact cellBump_bounds hr hp m₀ x
  · push Not at hex
    have hsum : (∑ m : Fin n → Fin K, cellBump r p m x) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [cellBump, hex m]
    rw [hsum]
    exact ⟨le_rfl, zero_le_one⟩

private theorem measurable_cellBump {n K : ℕ} {r p : ℝ} (m : Fin n → Fin K) :
    Measurable (cellBump r p m) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      max r (dist x.ofLp (cellCenter m)) / r) := by
    fun_prop
  exact (hcont.measurable.pow_const _).indicator (measurableSet_openCube _ _)

private theorem setOf_lt_cellBump_eq {n K : ℕ} (hn : 1 ≤ n) {r p lam : ℝ} (hr : 0 < r)
    (hp : 0 < p) (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : Fin n → Fin K) :
    {x | lam < cellBump r p m x} =
      cellCube m ∩ openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)
  have hα : 0 < (n : ℝ) / p := div_pos hn_pos hp
  have hlam_gt1 : 1 < lam ^ (-p / (n : ℝ)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hlam0 hlam1
      (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hn_pos)
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff]
  unfold cellBump
  by_cases hx : x ∈ cellCube m
  · simp only [indicator_of_mem hx, hx, true_and, openCube_def, mem_preimage, mem_ball]
    set B := max r (dist x.ofLp (cellCenter m)) / r
    have hB_pos : 0 < B := div_pos (lt_of_lt_of_le hr (le_max_left _ _)) hr
    have hrpow_eq : B ^ (-(n : ℝ) / p) = (B ^ ((n : ℝ) / p))⁻¹ := by
      rw [neg_div, Real.rpow_neg hB_pos.le]
    rw [hrpow_eq, lt_inv_comm₀ hlam0 (Real.rpow_pos_of_pos hB_pos _)]
    have hiff1 : B ^ ((n : ℝ) / p) < lam⁻¹ ↔ B < (lam⁻¹) ^ (p / (n : ℝ)) := by
      have hexp1 : ((n : ℝ) / p) * (p / (n : ℝ)) = 1 := by
        field_simp [hn_pos.ne', hp.ne']
      have hexp2 : (p / (n : ℝ)) * ((n : ℝ) / p) = 1 := by
        field_simp [hn_pos.ne', hp.ne']
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := Real.rpow_lt_rpow (by positivity) h (div_pos hp hn_pos)
        rwa [← Real.rpow_mul hB_pos.le, hexp1, Real.rpow_one] at h1
      · have h1 := Real.rpow_lt_rpow hB_pos.le h hα
        rwa [← Real.rpow_mul (by positivity), hexp2, Real.rpow_one] at h1
    have hinv_pow : (lam⁻¹) ^ (p / (n : ℝ)) = lam ^ (-p / (n : ℝ)) := by
      rw [Real.inv_rpow hlam0.le, ← Real.rpow_neg hlam0.le, neg_div]
    rw [hiff1, hinv_pow, div_lt_iff₀ hr, mul_comm _ r, max_lt_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_mul_of_one_lt_right hr hlam_gt1, h⟩⟩
  · simp only [indicator_of_notMem hx, hx, false_and, iff_false, not_lt]
    exact hlam0.le

private theorem setOf_lt_abs_bumpSum_eq {n K : ℕ} {r p lam : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hlam0 : 0 < lam) (Q : Set (EuclideanSpace ℝ (Fin n))) :
    {x ∈ Q | lam < |bumpSum K r p x|} =
      ⋃ m : Fin n → Fin K, {x ∈ Q | lam < cellBump r p m x} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_and_left]
  refine and_congr_right fun _ ↦ ?_
  rw [abs_of_nonneg (bumpSum_bounds hr hp x).1]
  constructor
  · intro hlt
    have hex : ∃ m : Fin n → Fin K, x ∈ cellCube m := by
      by_contra hnone
      push Not at hnone
      have h0 : bumpSum K r p x = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [cellBump, hnone m]
      linarith
    obtain ⟨m₀, hm₀⟩ := hex
    refine ⟨m₀, ?_⟩
    have hsum : bumpSum K r p x = cellBump r p m₀ x := by
      refine Finset.sum_eq_single m₀ (fun m _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hnot : x ∉ cellCube m := Set.disjoint_left.1 (disjoint_cellCube hne.symm) hm₀
      simp [cellBump, hnot]
    rwa [← hsum]
  · rintro ⟨m₀, hm₀_lt⟩
    have hm₀ : x ∈ cellCube m₀ := by
      by_contra hnot
      simp only [cellBump, indicator_of_notMem hnot] at hm₀_lt
      linarith
    have hsum : bumpSum K r p x = cellBump r p m₀ x := by
      refine Finset.sum_eq_single m₀ (fun m _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hnot : x ∉ cellCube m := Set.disjoint_left.1 (disjoint_cellCube hne.symm) hm₀
      simp [cellBump, hnot]
    rwa [hsum]

private theorem card_inter_cellCube_le {n K : ℕ} (c : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    [DecidablePred fun m : Fin n → Fin K ↦ (closedCube c ρ ∩ cellCube m).Nonempty] :
    ((Finset.univ.filter fun m : Fin n → Fin K ↦
        (closedCube c ρ ∩ cellCube m).Nonempty).card : ℝ) ≤ (2 * ρ + 2) ^ n := by
  classical
  set L : ℝ := 2 * ρ
  have hL : 0 < L := by positivity
  set N : ℕ := ⌊L⌋₊ + 2
  have hN_le : (N : ℝ) ≤ L + 2 := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.floor_le hL.le]
  let T : Fin n → Finset (Fin K) := fun i ↦
    Finset.univ.filter fun k : Fin K ↦
      c i - ρ - 3 / 4 < ((k : ℕ) : ℝ) ∧ ((k : ℕ) : ℝ) < c i + ρ - 1 / 4
  have hT_card : ∀ i : Fin n, (T i).card ≤ N := by
    intro i
    set a : ℤ := ⌊c i - ρ - 3 / 4⌋
    have ha_le : (a : ℝ) ≤ c i - ρ - 3 / 4 := Int.floor_le _
    have ha_gt : c i - ρ - 3 / 4 - 1 < (a : ℝ) := Int.sub_one_lt_floor _
    let φ : Fin K → ℕ := fun k ↦ Int.toNat (((k : ℕ) : ℤ) - (a + 1))
    have hmaps : ∀ k ∈ T i, φ k ∈ Finset.range N := by
      intro k hk
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_range]
      have hgt_int : a < ((k : ℕ) : ℤ) := by
        by_contra hle
        push Not at hle
        have hle_real : (((k : ℕ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
        simp only [Int.cast_natCast] at hle_real
        linarith
      have hlt_real : ((((k : ℕ) : ℤ) - (a + 1) : ℤ) : ℝ) < (N : ℝ) := by
        have hfloor : L < (⌊L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one L
        simp only [N, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
          Nat.cast_add, Nat.cast_ofNat]
        linarith
      have hlt_int : ((k : ℕ) : ℤ) - (a + 1) < (N : ℤ) := by exact_mod_cast hlt_real
      have hφ_lt : (φ k : ℤ) < (N : ℤ) := by
        dsimp only [φ]
        rw [Int.toNat_of_nonneg (by omega)]
        exact hlt_int
      exact Int.ofNat_lt.1 hφ_lt
    have hinj : Set.InjOn φ (T i) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hgt1 : a < ((k₁ : ℕ) : ℤ) := by
        by_contra hle; push Not at hle
        have hle_real : (((k₁ : ℕ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
        simp only [Int.cast_natCast] at hle_real; linarith
      have hgt2 : a < ((k₂ : ℕ) : ℤ) := by
        by_contra hle; push Not at hle
        have hle_real : (((k₂ : ℕ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
        simp only [Int.cast_natCast] at hle_real; linarith
      have h1 : (((φ k₁ : ℕ) : ℤ)) = ((k₁ : ℕ) : ℤ) - (a + 1) :=
        Int.toNat_of_nonneg (by omega)
      have h2 : (((φ k₂ : ℕ) : ℤ)) = ((k₂ : ℕ) : ℤ) - (a + 1) :=
        Int.toNat_of_nonneg (by omega)
      have hnat : (k₁ : ℕ) = (k₂ : ℕ) := by omega
      exact Fin.ext hnat
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn φ hmaps hinj
  have hsub : (Finset.univ.filter fun m : Fin n → Fin K ↦
      (closedCube c ρ ∩ cellCube m).Nonempty) ⊆ Fintype.piFinset T := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨x, hxQ, hxm⟩ := hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [closedCube_def, mem_preimage, mem_closedBall, dist_pi_le_iff hρ.le] at hxQ
    rw [cellCube, openCube_def, mem_preimage, mem_ball, dist_pi_lt_iff (by positivity)] at hxm
    have h1 := hxQ i
    have h2 := hxm i
    rw [Real.dist_eq, abs_sub_le_iff] at h1
    rw [cellCenter, Real.dist_eq, abs_sub_lt_iff] at h2
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> linarith
  have hcard_nat : (Finset.univ.filter fun m : Fin n → Fin K ↦
      (closedCube c ρ ∩ cellCube m).Nonempty).card ≤ N ^ n := by
    calc _ ≤ (Fintype.piFinset T).card := Finset.card_le_card hsub
      _ = ∏ i : Fin n, (T i).card := Fintype.card_piFinset T
      _ ≤ ∏ _ : Fin n, N := Finset.prod_le_prod fun i _ ↦ hT_card i
      _ = N ^ n := by simp
  calc ((Finset.univ.filter fun m : Fin n → Fin K ↦
          (closedCube c ρ ∩ cellCube m).Nonempty).card : ℝ)
      ≤ ((N ^ n : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (N : ℝ) ^ n := Nat.cast_pow N n
    _ ≤ (L + 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le n

private theorem bumpSum_weakMorrey_and_lower_bound {n : ℕ} (hn : 1 ≤ n) {p q κ : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) {K : ℕ} (hK3 : 3 ≤ K)
    (hKr : (K : ℝ) ^ (κ - 1) < 1 / 2) :
    let r := (K : ℝ) ^ (κ - 1) / 2
    let f := bumpSum (n := n) K r p
    MemWeakCubeMorrey f p κ ∧
      MeasureTheory.MemLp f ⊤ volume ∧
      MeasureTheory.lpNorm f ⊤ volume = 1 ∧
      weakCubeMorreyNorm f p κ ≤ (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) / p) ∧
      ((q / (q - p)) * (1 - (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p))) ^ (1 / q) ≤
        cubeMorreyNorm f q κ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set r : ℝ := (K : ℝ) ^ (κ - 1) / 2
  have h2r : 2 * r = (K : ℝ) ^ (κ - 1) := by ring
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 4 := by linarith
  set f : EuclideanSpace ℝ (Fin n) → ℝ := bumpSum K r p
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun m _ ↦ measurable_cellBump m
  -- 1. `L^∞` membership and norm `= 1`.
  have htop_eq : MeasureTheory.eLpNorm f ⊤ volume = 1 := by
    rw [MeasureTheory.eLpNorm_exponent_top hf_meas.aestronglyMeasurable]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (bumpSum_bounds hr_pos hp0 x).1]
      exact ENNReal.ofReal_le_one.2 (bumpSum_bounds hr_pos hp0 x).2
    · let m₀ : Fin n → Fin K := fun _ ↦ ⟨0, by omega⟩
      set S := openCube (cellCenter m₀) r
      have hS_pos : volume S ≠ 0 := (isAxisCube_openCube _ hr_pos).volume_ne_zero
      by_contra hlt
      push Not at hlt
      have hae := MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := volume)
      have hsub : S ⊆ {x | ¬ ‖f x‖ₑ ≤ MeasureTheory.eLpNormEssSup f volume} := by
        intro x hx
        have hx_cell : x ∈ cellCube m₀ :=
          preimage_mono (Metric.ball_subset_ball hr_lt.le) hx
        have hsum : f x = cellBump r p m₀ x := by
          refine Finset.sum_eq_single m₀ (fun m _ hne ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ _) h)
          have hnot : x ∉ cellCube m := Set.disjoint_left.1 (disjoint_cellCube hne.symm) hx_cell
          simp [cellBump, hnot]
        simp only [S, openCube_def, mem_preimage, mem_ball] at hx
        have hbump1 : cellBump r p m₀ x = 1 := by
          rw [cellBump, indicator_of_mem hx_cell, max_eq_left hx.le, div_self hr_pos.ne',
            Real.one_rpow]
        simp only [mem_ofPred_eq, not_le, hsum, hbump1, eNorm_one]
        exact hlt
      exact hS_pos (measure_mono_null hsub hae)
  have hftop : MeasureTheory.MemLp f ⊤ volume := by
    rw [memLp_iff, htop_eq]
    exact ENNReal.one_lt_top
  have hlp_top : MeasureTheory.lpNorm f ⊤ volume = 1 := by
    rw [← MeasureTheory.toReal_eLpNorm, htop_eq, ENNReal.toReal_one]
  -- 2. Single-bump superlevel measure identity / bound for `0 < lam < 1`.
  have hsingle_vol : ∀ (lam : ℝ), 0 < lam → lam < 1 → ∀ m : Fin n → Fin K,
      volume (openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ)))) =
        ENNReal.ofReal (((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p)) := by
    intro lam hlam0 _ m
    have hrad : 0 < r * lam ^ (-p / (n : ℝ)) := mul_pos hr_pos (Real.rpow_pos_of_pos hlam0 _)
    rw [volume_openCube _ hrad]
    congr 1
    calc (2 * (r * lam ^ (-p / (n : ℝ)))) ^ n
        = (2 * r) ^ n * (lam ^ (-p / (n : ℝ))) ^ n := by rw [← mul_assoc, mul_pow]
      _ = ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p) := by
          rw [h2r, ← Real.rpow_natCast (lam ^ _) n, ← Real.rpow_mul hlam0.le]
          congr 2
          field_simp [hn_pos.ne']
  -- 3. Upper bound on `eWeakCubeMorrey f p κ`.
  set B_const : ℝ := (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) / p)
  have heweak : eWeakCubeMorrey f p κ ≤ ENNReal.ofReal B_const := by
    rw [eWeakCubeMorrey_eq_iSup_closedCube]
    refine iSup_le fun c ↦ iSup_le fun ρ ↦ iSup_le fun hρ ↦ iSup₂_le fun lam (hlam0 : 0 < lam) ↦ ?_
    set Q := closedCube c ρ
    set L : ℝ := 2 * ρ
    have hL_pos : 0 < L := by positivity
    have hvQ : volume Q = ENNReal.ofReal (L ^ n) := volume_closedCube c hρ.le
    rcases le_or_gt 1 lam with hlam_ge | hlam_lt
    · have hempty : {y ∈ Q | lam < |f y|} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [abs_of_nonneg (bumpSum_bounds hr_pos hp0 y).1]
        exact (bumpSum_bounds hr_pos hp0 y).2.trans hlam_ge
      rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), mul_zero]
      exact bot_le
    · suffices hmeas_bound : volume {y ∈ Q | lam < |f y|} ≤
          ENNReal.ofReal (L ^ ((n : ℝ) * κ) * lam ^ (-p) * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n) by
        calc (volume Q) ^ (-κ / p) * ENNReal.ofReal lam * (volume {y ∈ Q | lam < |f y|}) ^ (1 / p)
            ≤ (volume Q) ^ (-κ / p) * ENNReal.ofReal lam *
                (ENNReal.ofReal
                  (L ^ ((n : ℝ) * κ) * lam ^ (-p) * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n)) ^ (1 / p) :=
              mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_bound (one_div_nonneg.2 hp0.le)) _
          _ = ENNReal.ofReal B_const := by
              rw [hvQ, ENNReal.ofReal_rpow_of_pos (by positivity),
                ENNReal.ofReal_rpow_of_pos (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hbase_pos : 0 < 1 + 2 * (K : ℝ) ^ (κ - 1) := by positivity
              have h1 : (L ^ ((n : ℝ) * κ) * lam ^ (-p)) ^ (1 / p) =
                  L ^ ((n : ℝ) * κ * (1 / p)) * lam ^ (-p * (1 / p)) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hlam0.le]
              have h2 : ((1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n) ^ (1 / p) =
                  (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (1 / p)) := by
                rw [← Real.rpow_natCast (1 + 2 * (K : ℝ) ^ (κ - 1)) n,
                  ← Real.rpow_mul hbase_pos.le]
              rw [← Real.rpow_natCast L n, ← Real.rpow_mul hL_pos.le,
                Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hL_pos.le _)
                  (Real.rpow_nonneg hlam0.le _))
                  (pow_nonneg hbase_pos.le n),
                h1, h2]
              have hL_cancel : L ^ ((n : ℝ) * (-κ / p)) * L ^ ((n : ℝ) * κ * (1 / p)) = 1 := by
                rw [← Real.rpow_add hL_pos]
                convert Real.rpow_zero L using 2
                ring
              have hlam_cancel : lam * lam ^ (-p * (1 / p)) = 1 := by
                have h1 : -p * (1 / p) = -1 := by field_simp [hp0.ne']
                rw [h1, Real.rpow_neg_one, mul_inv_cancel₀ hlam0.ne']
              calc L ^ ((n : ℝ) * (-κ / p)) * lam *
                    (L ^ ((n : ℝ) * κ * (1 / p)) * lam ^ (-p * (1 / p)) *
                      (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (1 / p)))
                  = (L ^ ((n : ℝ) * (-κ / p)) * L ^ ((n : ℝ) * κ * (1 / p))) *
                      (lam * lam ^ (-p * (1 / p))) * B_const := by
                    simp only [B_const, div_eq_mul_inv, one_mul]
                    ring
                _ = B_const := by rw [hL_cancel, hlam_cancel, one_mul, one_mul]
      rcases le_or_gt L 1 with hL1 | hL1
      · refine (measure_mono (sep_subset _ _)).trans ?_
        rw [hvQ]
        refine ENNReal.ofReal_le_ofReal ?_
        have hL_pow : L ^ n ≤ L ^ ((n : ℝ) * κ) := by
          rw [← Real.rpow_natCast L n]
          exact Real.rpow_le_rpow_of_exponent_ge hL_pos hL1
            (mul_le_of_le_one_right (Nat.cast_nonneg n) hκ₁.le)
        have hlam_ge1 : 1 ≤ lam ^ (-p) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam0 hlam_lt.le (neg_nonpos.2 hp0.le)
        have h1_le_base : 1 ≤ (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n :=
          one_le_pow₀ (by linarith [Real.rpow_pos_of_pos hK_pos (κ - 1)])
        calc L ^ n ≤ L ^ ((n : ℝ) * κ) * 1 * 1 := by linarith
          _ ≤ L ^ ((n : ℝ) * κ) * lam ^ (-p) * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n := by gcongr
      · set S_Q : Finset (Fin n → Fin K) :=
          Finset.univ.filter fun m ↦ (Q ∩ cellCube m).Nonempty
        have hunion_sub : {y ∈ Q | lam < |f y|} ⊆
            ⋃ m ∈ S_Q, openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ))) := by
          rw [setOf_lt_abs_bumpSum_eq hr_pos hp0 hlam0 Q]
          intro y hy
          rw [mem_iUnion] at hy
          obtain ⟨m, hyQ, hym⟩ := hy
          have hy_both : y ∈ cellCube m ∩ openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ))) := by
            rw [← setOf_lt_cellBump_eq hn hr_pos hp0 hlam0 hlam_lt m]
            exact hym
          refine mem_biUnion ?_ hy_both.2
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, y, hyQ, hy_both.1⟩
        have hv_sum : volume {y ∈ Q | lam < |f y|} ≤
            ENNReal.ofReal ((S_Q.card : ℝ) * ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p)) := by
          calc volume {y ∈ Q | lam < |f y|}
              ≤ volume (⋃ m ∈ S_Q, openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ)))) :=
                measure_mono hunion_sub
            _ ≤ ∑ m ∈ S_Q, volume (openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ)))) :=
                measure_biUnion_finset_le S_Q _
            _ = ENNReal.ofReal ((S_Q.card : ℝ) * ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p)) := by
                simp_rw [hsingle_vol lam hlam0 hlam_lt]
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
        refine hv_sum.trans (ENNReal.ofReal_le_ofReal ?_)
        rcases le_or_gt L (K : ℝ) with hLK | hKL
        · have hcard : (S_Q.card : ℝ) ≤ (L + 2) ^ n := card_inter_cellCube_le c hρ
          have hbase_le : L ^ (-κ) * (L + 2) * (K : ℝ) ^ (κ - 1) ≤
              1 + 2 * (K : ℝ) ^ (κ - 1) := by
            have h1 : L ^ (-κ) * L * (K : ℝ) ^ (κ - 1) ≤ 1 := by
              have hLL : L ^ (-κ) * L = L ^ (1 - κ) := by
                nth_rw 2 [← Real.rpow_one L]
                rw [← Real.rpow_add hL_pos]
                congr 1; ring
              rw [hLL]
              calc L ^ (1 - κ) * (K : ℝ) ^ (κ - 1)
                  ≤ (K : ℝ) ^ (1 - κ) * (K : ℝ) ^ (κ - 1) := by
                    exact mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow hL_pos.le hLK (sub_pos.2 hκ₁).le) (by positivity)
                _ = 1 := by
                    rw [← Real.rpow_add hK_pos]
                    convert Real.rpow_zero (K : ℝ) using 2
                    ring
            have h2 : L ^ (-κ) * 2 * (K : ℝ) ^ (κ - 1) ≤ 2 * (K : ℝ) ^ (κ - 1) := by
              have hLneg : L ^ (-κ) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hL1.le (neg_nonpos.2 hκ₀.le)
              calc L ^ (-κ) * 2 * (K : ℝ) ^ (κ - 1)
                  ≤ 1 * 2 * (K : ℝ) ^ (κ - 1) := by gcongr
                _ = 2 * (K : ℝ) ^ (κ - 1) := by ring
            linarith [show L ^ (-κ) * (L + 2) * (K : ℝ) ^ (κ - 1) =
              L ^ (-κ) * L * (K : ℝ) ^ (κ - 1) + L ^ (-κ) * 2 * (K : ℝ) ^ (κ - 1) by ring]
          have hpow_le : (L ^ (-κ) * (L + 2) * (K : ℝ) ^ (κ - 1)) ^ n ≤
              (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase_le n
          have hident : L ^ ((n : ℝ) * κ) * (L ^ (-κ) * (L + 2) * (K : ℝ) ^ (κ - 1)) ^ n =
              (L + 2) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (L ^ (-κ)) n, ← Real.rpow_mul hL_pos.le]
            have hcancel : L ^ ((n : ℝ) * κ) * L ^ (-κ * (n : ℝ)) = 1 := by
              rw [← Real.rpow_add hL_pos]
              convert Real.rpow_zero L using 2
              ring
            calc L ^ ((n : ℝ) * κ) * (L ^ (-κ * (n : ℝ)) * (L + 2) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n)
                = (L ^ ((n : ℝ) * κ) * L ^ (-κ * (n : ℝ))) *
                    ((L + 2) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n) := by ring
              _ = (L + 2) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n := by rw [hcancel, one_mul]
          calc (S_Q.card : ℝ) * ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p)
              ≤ (L + 2) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p) := by gcongr
            _ = L ^ ((n : ℝ) * κ) * (L ^ (-κ) * (L + 2) * (K : ℝ) ^ (κ - 1)) ^ n *
                  lam ^ (-p) := by rw [hident]
            _ ≤ L ^ ((n : ℝ) * κ) * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p) := by gcongr
            _ = L ^ ((n : ℝ) * κ) * lam ^ (-p) * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n := by ring
        · have hcard : (S_Q.card : ℝ) ≤ (K : ℝ) ^ n := by
            have hc : S_Q.card ≤ K ^ n :=
              (Finset.card_le_univ S_Q).trans_eq (by simp)
            exact (Nat.cast_le.2 hc).trans_eq (Nat.cast_pow K n)
          have hK_prod : (K : ℝ) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n = (K : ℝ) ^ ((n : ℝ) * κ) := by
            rw [← Real.rpow_natCast (K : ℝ) n, ← Real.rpow_natCast ((K : ℝ) ^ (κ - 1)) n,
              ← Real.rpow_mul hK_pos.le, ← Real.rpow_add hK_pos]
            congr 1; ring
          have h1_le_base : 1 ≤ (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n :=
            one_le_pow₀ (by linarith [Real.rpow_pos_of_pos hK_pos (κ - 1)])
          calc (S_Q.card : ℝ) * ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p)
              ≤ (K : ℝ) ^ n * ((K : ℝ) ^ (κ - 1)) ^ n * lam ^ (-p) := by gcongr
            _ = (K : ℝ) ^ ((n : ℝ) * κ) * lam ^ (-p) * 1 := by rw [hK_prod, mul_one]
            _ ≤ L ^ ((n : ℝ) * κ) * lam ^ (-p) * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ n := by gcongr
  have hf_weak : MemWeakCubeMorrey f p κ :=
    ⟨hf_meas.aestronglyMeasurable, heweak.trans_lt ENNReal.ofReal_lt_top⟩
  have hweak_norm : weakCubeMorreyNorm f p κ ≤ B_const := by
    rw [weakCubeMorreyNorm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heweak).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  -- 4. Lower bound on `cubeMorreyNorm f q κ` over `Q_K = halfOpenCube 0 K`.
  have hfq : MemCubeMorrey f q κ :=
    (memCubeMorrey_and_norm_le_of_weak_inter_top hp hpq hf_weak hftop).1
  set Q_K := halfOpenCube (0 : Fin n → ℝ) (K : ℝ)
  have hQ_K : IsAxisCube Q_K := isAxisCube_halfOpenCube 0 hK_pos
  set lam₀ : ℝ := (4 * r) ^ ((n : ℝ) / p)
  have h4r_pos : 0 < 4 * r := by positivity
  have h4r_lt1 : 4 * r < 1 := by linarith
  have hlam₀_pos : 0 < lam₀ := Real.rpow_pos_of_pos h4r_pos _
  have hlam₀_lt1 : lam₀ < 1 := Real.rpow_lt_one h4r_pos.le h4r_lt1 (div_pos hn_pos hp0)
  have hvol_QK_exact : ∀ lam ∈ Set.Ioo lam₀ 1,
      volume {y ∈ Q_K | lam < |f y|} = ENNReal.ofReal ((K : ℝ) ^ ((n : ℝ) * κ) * lam ^ (-p)) := by
    intro lam ⟨hlam_gt, hlam_lt⟩
    have hlam0 : 0 < lam := hlam₀_pos.trans hlam_gt
    rw [setOf_lt_abs_bumpSum_eq hr_pos hp0 hlam0 Q_K]
    have hrad_lt : r * lam ^ (-p / (n : ℝ)) < 1 / 4 := by
      have hlt_pow : lam ^ (-p / (n : ℝ)) < lam₀ ^ (-p / (n : ℝ)) :=
        Real.rpow_lt_rpow_of_neg hlam₀_pos hlam_gt
          (div_neg_of_neg_of_pos (neg_neg_of_pos hp0) hn_pos)
      have hlam₀_inv : lam₀ ^ (-p / (n : ℝ)) = (4 * r)⁻¹ := by
        simp only [lam₀]
        rw [← Real.rpow_mul h4r_pos.le]
        have hexp : ((n : ℝ) / p) * (-p / (n : ℝ)) = -1 := by
          field_simp [hn_pos.ne', hp0.ne']
        rw [hexp, Real.rpow_neg_one]
      calc r * lam ^ (-p / (n : ℝ))
          < r * (4 * r)⁻¹ := mul_lt_mul_of_pos_left (hlt_pow.trans_eq hlam₀_inv) hr_pos
        _ = 1 / 4 := by field_simp [hr_pos.ne']
    have hpiece : ∀ m : Fin n → Fin K,
        {y ∈ Q_K | lam < cellBump r p m y} =
          openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ))) := by
      intro m
      have hsub_cell : openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ))) ⊆ cellCube m :=
        preimage_mono (Metric.ball_subset_ball hrad_lt.le)
      have hsub_QK : openCube (cellCenter m) (r * lam ^ (-p / (n : ℝ))) ⊆ Q_K :=
        hsub_cell.trans (cellCube_subset_halfOpenCube m)
      ext y
      simp only [mem_ofPred_eq]
      have heq_m := Set.ext_iff.1 (setOf_lt_cellBump_eq hn hr_pos hp0 hlam0 hlam_lt m) y
      simp only [mem_ofPred_eq, mem_inter_iff] at heq_m
      rw [heq_m]
      exact ⟨fun h ↦ h.2.2, fun hy ↦ ⟨hsub_QK hy, hsub_cell hy, hy⟩⟩
    simp_rw [hpiece]
    have hdisj : Pairwise fun m₁ m₂ : Fin n → Fin K ↦
        Disjoint (openCube (cellCenter m₁) (r * lam ^ (-p / (n : ℝ))))
          (openCube (cellCenter m₂) (r * lam ^ (-p / (n : ℝ)))) := fun m₁ m₂ hne ↦
      (disjoint_cellCube hne).mono
        (preimage_mono (Metric.ball_subset_ball hrad_lt.le))
        (preimage_mono (Metric.ball_subset_ball hrad_lt.le))
    rw [measure_iUnion hdisj fun _ ↦ measurableSet_openCube _ _, tsum_fintype]
    simp_rw [hsingle_vol lam hlam0 hlam_lt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_assoc, ← Real.rpow_natCast (K : ℝ) n, ← Real.rpow_natCast ((K : ℝ) ^ (κ - 1)) n,
      ← Real.rpow_mul hK_pos.le, ← Real.rpow_add hK_pos]
    congr 2; ring
  have hlower_pow : ENNReal.ofReal
      ((q / (q - p)) * (1 - (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p))) ≤
        eCubeMorreyPow f q κ := by
    refine le_trans ?_ (le_eCubeMorreyPow f q κ hQ_K)
    rw [setLIntegral_rpow_eq_lintegral_meas_lt hQ_K.measurableSet
      hf_meas.aemeasurable.restrict hq0]
    have hsub_Ioo : Set.Ioo lam₀ 1 ⊆ Set.Ioi (0 : ℝ) :=
      fun _ h ↦ hlam₀_pos.trans h.1
    have hint_Ioo : ∫⁻ lam in Set.Ioo lam₀ 1,
          ENNReal.ofReal ((K : ℝ) ^ ((n : ℝ) * κ) * q * lam ^ (q - p - 1)) =
        ENNReal.ofReal ((K : ℝ) ^ ((n : ℝ) * κ) *
          ((q / (q - p)) * (1 - lam₀ ^ (q - p)))) := by
      have hr1 : -1 < q - p - 1 := by linarith
      have hintble : IntegrableOn
          (fun lam : ℝ ↦ (K : ℝ) ^ ((n : ℝ) * κ) * q * lam ^ (q - p - 1))
          (Set.Ioc lam₀ 1) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlam₀_lt1.le).1
          (intervalIntegral.intervalIntegrable_rpow' hr1)).const_mul _
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc lam₀ 1)]
          fun lam : ℝ ↦ (K : ℝ) ^ ((n : ℝ) * κ) * q * lam ^ (q - p - 1) := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with lam hlam
        have hlam_pos : 0 < lam := hlam₀_pos.trans hlam.1
        positivity
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hintble hnn,
        ← intervalIntegral.integral_of_le hlam₀_lt1.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr1), sub_add_cancel,
        Real.one_rpow]
      congr 1; ring
    have hIoo_le : ∫⁻ lam in Set.Ioo lam₀ 1,
          ENNReal.ofReal ((K : ℝ) ^ ((n : ℝ) * κ) * q * lam ^ (q - p - 1)) ≤
        ∫⁻ lam in Set.Ioi (0 : ℝ),
          volume {y ∈ Q_K | lam < |f y|} * ENNReal.ofReal (q * lam ^ (q - 1)) := by
      refine (le_of_eq ?_).trans (lintegral_mono_set hsub_Ioo)
      refine setLIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
      have hlam0 : 0 < lam := hlam₀_pos.trans hlam.1
      rw [hvol_QK_exact lam hlam, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_lam : lam ^ (-p) * lam ^ (q - 1) = lam ^ (q - p - 1) := by
        rw [← Real.rpow_add hlam0]; congr 1; ring
      calc (K : ℝ) ^ ((n : ℝ) * κ) * q * lam ^ (q - p - 1)
          = (K : ℝ) ^ ((n : ℝ) * κ) * (lam ^ (-p) * lam ^ (q - 1)) * q := by
            rw [hpow_lam]; ring
        _ = (K : ℝ) ^ ((n : ℝ) * κ) * lam ^ (-p) * (q * lam ^ (q - 1)) := by ring
    refine (le_of_eq ?_).trans (mul_le_mul_right (hint_Ioo.symm.trans_le hIoo_le) _)
    rw [volume_halfOpenCube 0 hK_pos.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hlam₀_pow : lam₀ ^ (q - p) = (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p) := by
      simp only [lam₀]
      have h4r_eq : 4 * r = 2 * (K : ℝ) ^ (κ - 1) := by linarith
      rw [h4r_eq, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hlam₀_pow, ← Real.rpow_natCast (K : ℝ) n, ← Real.rpow_mul hK_pos.le, ← mul_assoc,
      ← Real.rpow_add hK_pos]
    have hzero : (n : ℝ) * (-κ) + (n : ℝ) * κ = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  have hlower_norm :
      ((q / (q - p)) * (1 - (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p))) ^ (1 / q) ≤
        cubeMorreyNorm f q κ := by
    have hbase_nn : 0 ≤ (q / (q - p)) *
        (1 - (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p)) := by
      have hlt1 : (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p) < 1 :=
        Real.rpow_lt_one (by positivity) (by linarith) (by positivity)
      exact mul_nonneg (by positivity) (by linarith)
    have hrpow := ENNReal.rpow_le_rpow hlower_pow (one_div_nonneg.2 hq0.le)
    rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (one_div_nonneg.2 hq0.le),
      ← eCubeMorrey_def, ← ofReal_cubeMorreyNorm hfq] at hrpow
    exact (ENNReal.ofReal_le_ofReal_iff (cubeMorreyNorm_nonneg f q κ)).1 hrpow
  exact ⟨hf_weak, hftop, hlp_top, hweak_norm, hlower_norm⟩

end WeakMorreyOptimality

/-- **Optimality of the weak Morrey–$L^\infty$ constant $(q / (q - p))^{1/q}$**: for $n \ge 1$,
$1 \le p < q$, and $0 < \kappa < 1$, any constant $C$ such that
$\|f\|_{L^{q,\kappa}} \le C \|f\|_{WL^{p,\kappa}}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$ holds for all
$f \in WL^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$ satisfies
$(q / (q - p))^{1/q} \le C$. -/
theorem optimal_weakMorrey_inter_top_const {n : ℕ} (hn : 1 ≤ n) {p q κ C : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWeakCubeMorrey f p κ → MeasureTheory.MemLp f ⊤ volume →
        cubeMorreyNorm f q κ ≤
          C * (weakCubeMorreyNorm f p κ) ^ (p / q) *
            (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q)) :
    (q / (q - p)) ^ (1 / q) ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)
  have htend_K : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (κ - 1)) atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ (K : ℝ) ^ (κ - 1)) = fun K : ℕ ↦ (K : ℝ) ^ (-(1 - κ)) := by
      ext K; congr 1; ring
    rw [heq]
    exact (tendsto_rpow_neg_atTop (sub_pos.2 hκ₁)).comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ K : ℕ in atTop, 3 ≤ K ∧ (K : ℝ) ^ (κ - 1) < 1 / 2 :=
    (eventually_ge_atTop 3).and (htend_K.eventually (gt_mem_nhds (by positivity)))
  have hC_nn : 0 ≤ C := by
    obtain ⟨K₀, hK₀3, hK₀r⟩ := hev_small.exists
    obtain ⟨hf_w, hf_t, hlp1, _, hlow⟩ :=
      bumpSum_weakMorrey_and_lower_bound hn hp hpq hκ₀ hκ₁ hK₀3 hK₀r
    have hK₀_pos : (0 : ℝ) < K₀ := by exact_mod_cast (by omega : 0 < K₀)
    have hlt1 : (2 * (K₀ : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p) < 1 :=
      Real.rpow_lt_one (by positivity) (by linarith) (by positivity)
    have hpos_lhs : 0 <
        ((q / (q - p)) * (1 - (2 * (K₀ : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p))) ^ (1 / q) :=
      Real.rpow_pos_of_pos (mul_pos (by positivity) (by linarith)) _
    have hle := hlow.trans (hC _ hf_w hf_t)
    rw [hlp1, Real.one_rpow, mul_one] at hle
    by_contra hneg
    push Not at hneg
    have hW_nn : 0 ≤
        (weakCubeMorreyNorm (bumpSum (n := n) K₀ ((K₀ : ℝ) ^ (κ - 1) / 2) p) p κ) ^ (p / q) :=
      Real.rpow_nonneg (weakCubeMorreyNorm_nonneg _ _ _) _
    have hrhs_np : C *
        (weakCubeMorreyNorm (bumpSum (n := n) K₀ ((K₀ : ℝ) ^ (κ - 1) / 2) p) p κ) ^ (p / q) ≤
        0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le hW_nn
    linarith
  let lhs : ℕ → ℝ := fun K ↦
    ((q / (q - p)) * (1 - (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p))) ^ (1 / q)
  let rhs : ℕ → ℝ := fun K ↦
    C * (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) / q)
  have hev_le : lhs ≤ᶠ[atTop] rhs := by
    filter_upwards [hev_small] with K ⟨hK3, hKr⟩
    obtain ⟨hf_w, hf_t, hlp1, hweak_le, hlow⟩ :=
      bumpSum_weakMorrey_and_lower_bound hn hp hpq hκ₀ hκ₁ hK3 hKr
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    calc lhs K
        ≤ C * (weakCubeMorreyNorm _ p κ) ^ (p / q) * 1 := by
          have h := hlow.trans (hC _ hf_w hf_t)
          rwa [hlp1, Real.one_rpow] at h
      _ ≤ C * ((1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) / p)) ^ (p / q) * 1 := by
          gcongr
          exact weakCubeMorreyNorm_nonneg _ _ _
      _ = rhs K := by
          simp only [rhs, mul_one]
          rw [← Real.rpow_mul (by positivity)]
          congr 2
          field_simp [hp0.ne']
  have htend_lhs : Tendsto lhs atTop (𝓝 ((q / (q - p)) ^ (1 / q))) := by
    have h0 : Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p))
        atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) ^ (κ - 1)) atTop (𝓝 0) := by
        simpa using htend_K.const_mul 2
      have hpow0 := (Real.continuous_rpow_const (by positivity :
        0 ≤ (n : ℝ) * (q - p) / p)).tendsto 0
      rw [Real.zero_rpow (by positivity)] at hpow0
      exact hpow0.comp hmul0
    have h1 : Tendsto
        (fun K : ℕ ↦ (q / (q - p)) * (1 - (2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) * (q - p) / p)))
        atTop (𝓝 (q / (q - p))) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul (q / (q - p))
    exact (Real.continuous_rpow_const (one_div_nonneg.2 hq0.le)).tendsto _ |>.comp h1
  have htend_rhs : Tendsto rhs atTop (𝓝 C) := by
    have h1 : Tendsto (fun K : ℕ ↦ 1 + 2 * (K : ℝ) ^ (κ - 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (htend_K.const_mul 2)
    have h2 : Tendsto (fun K : ℕ ↦ (1 + 2 * (K : ℝ) ^ (κ - 1)) ^ ((n : ℝ) / q)) atTop (𝓝 1) := by
      have ht := ((Real.continuous_rpow_const (by positivity : 0 ≤ (n : ℝ) / q)).tendsto 1).comp h1
      simpa only [Function.comp_def, Real.one_rpow] using ht
    simpa using h2.const_mul C
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le

end Papers.arxiv_2303_01981
