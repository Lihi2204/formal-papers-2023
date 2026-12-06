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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Papers.arxiv_2303_01981.Spaces

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Papers.arxiv_2303_01981.Foundations
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Interpolation Inequalities in Lebesgue, Weak Lebesgue, and BMO Spaces

This module formalizes under standard Lean axioms the Lebesgue-space, weak Lebesgue-space, and
bounded mean oscillation interpolation inequalities on `EuclideanSpace ℝ (Fin n)` equipped with
Lebesgue measure (`volume`) from Runzhe Zhang and Hua Wang, *Several inequalities concerning
interpolation in classical Fourier analysis* (`arXiv:2303.01981`), together with exact optimality
witnesses, the Euclidean John–Nirenberg inequality on axis-parallel cubes, linear growth $O(q)$ as
$q \to \infty$ and its logarithmic sharpness, and the Kozono–Taniuchi bilinear estimates on
$L^r(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$.

## Main declarations

* `Papers.«arxiv-2303.01981».memLp_and_lpNorm_le_of_inter_top`: interpolation inclusion
  $L^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$ for $1 \le p < q$
  with sharp constant $1$.
* `Papers.«arxiv-2303.01981».memLp_and_lpNorm_le_of_memWeakLp_inter_top`: Marcinkiewicz-type
  endpoint interpolation $WL^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq
  L^q(\mathbb{R}^n)$ for $1 \le p < q$ with sharp constant $(q / (q - p))^{1/q}$.
* `Papers.«arxiv-2303.01981».exists_attained_lp_inter_top_const_one`,
  `Papers.«arxiv-2303.01981».exists_attained_weakLp_inter_top_const`: nonvanishing witnesses
  attaining equality for the embedding constants $1$ and $(q / (q - p))^{1/q}$.
* `Papers.«arxiv-2303.01981».volumeReal_gt_sub_cubeAvg_le`,
  `Papers.«arxiv-2303.01981».volumeReal_gt_sub_cubeAvg_eq_zero_of_bmo_eq_zero`,
  `Papers.«arxiv-2303.01981».exists_john_nirenberg_cube`: the John–Nirenberg exponential
  oscillation tail bound on axis-parallel cubes in `EuclideanSpace ℝ (Fin n)` with explicit
  Grafakos constants $C_1 = e$ and $C_2 = (2^n e)^{-1}$ as well as existential dimension-dependent
  form.
* `Papers.«arxiv-2303.01981».lebesgueBMOConst`,
  `Papers.«arxiv-2303.01981».lebesgueBMOConst_def`,
  `Papers.«arxiv-2303.01981».lebesgueBMOConst_pos`,
  `Papers.«arxiv-2303.01981».lebesgueBMOConst_eq_conjExponent`,
  `Papers.«arxiv-2303.01981».memLp_and_lpNorm_le_of_inter_bmo`: interpolation inclusion
  $L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$ ($1 \le n$,
  $1 \le p < q$) with explicit Calderón–Zygmund–John–Nirenberg constant $C(p, q, n)$.
* `Papers.«arxiv-2303.01981».exists_lebesgueBMOConst_le_mul_q`,
  `Papers.«arxiv-2303.01981».isBigO_lebesgueBMOConst_atTop`,
  `Papers.«arxiv-2303.01981».exists_memLp_inter_bmo_lpNorm_ge_mul_q`: linear $O(q)$ growth of
  $C(p, q, n)$ as $q \to \infty$ and sharpness of the linear order in $q$ witnessed by the
  truncated logarithmic singularity $\max(0, -\log \|x\|_\infty)$.
* `Papers.«arxiv-2303.01981».memLp_mul_and_lpNorm_le_geom_bmo`,
  `Papers.«arxiv-2303.01981».lpNorm_mul_le_add_bmo`,
  `Papers.«arxiv-2303.01981».lpNorm_mul_le_mul_add_bmo`: Kozono–Taniuchi bilinear estimates on
  $L^r(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ for $1 \le n$ and $1 \le r$.

## Source correspondence

* `main.tex`, Subsection 2.1 (lines 174–404):
  - Theorem 2.1 (lines 177–193): `memLp_and_lpNorm_le_of_inter_top`.
  - Theorem 2.2 (lines 195–223): `memLp_and_lpNorm_le_of_memWeakLp_inter_top`.
  - Remark 2.3 (lines 225–227): `exists_attained_lp_inter_top_const_one` and
    `exists_attained_weakLp_inter_top_const`.
  - Theorem 2.4 (lines 230–236): `volumeReal_gt_sub_cubeAvg_le`,
    `volumeReal_gt_sub_cubeAvg_eq_zero_of_bmo_eq_zero`, and `exists_john_nirenberg_cube`.
  - Theorem 2.5 (lines 240–365): `lebesgueBMOConst` and
    `memLp_and_lpNorm_le_of_inter_bmo`.
  - Remark 2.6(1) (lines 369–382): `exists_lebesgueBMOConst_le_mul_q`,
    `isBigO_lebesgueBMOConst_atTop`, and `exists_memLp_inter_bmo_lpNorm_ge_mul_q`.
  - Remark 2.6(3) (lines 386–402): `memLp_mul_and_lpNorm_le_geom_bmo`,
    `lpNorm_mul_le_add_bmo`, and `lpNorm_mul_le_mul_add_bmo`.
-/

public section

namespace Papers.arxiv_2303_01981

open Asymptotics Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

/-! ### 1. Auxiliary integration and measure-transfer helpers -/

/-- Lower integral of `lam ^ (r - 1)` on `(0, B]` for `0 < B` and `0 < r`. -/
private theorem setLIntegral_Ioc_rpow_eq {B r : ℝ} (hB : 0 < B) (hr : 0 < r) :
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

/-- Turn a `q`-th moment upper bound `∫⁻ x, ‖f x‖ₑ ^ q ≤ ofReal B` (`0 ≤ B`, `0 < q`) on an a.e.
strongly measurable function into `MemLp f (ofReal q) volume` and `lpNorm f (ofReal q) ≤ B ^ (1/q)`.
-/
private theorem memLp_and_lpNorm_le_of_lintegral_rpow_le {n : ℕ} {q B : ℝ} (hq : 0 < q)
    (hB : 0 ≤ B) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hint : ∫⁻ x, ‖f x‖ₑ ^ q ∂volume ≤ ENNReal.ofReal B) :
    MeasureTheory.MemLp f (ENNReal.ofReal q) volume ∧
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume ≤ B ^ (1 / q) := by
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have heLp : eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (B ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal hq.le, ← ENNReal.ofReal_rpow_of_nonneg hB (one_div_nonneg.2 hq.le)]
    exact ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hq.le)
  have hmem : MemLp f (ENNReal.ofReal q) volume :=
    memLp_iff.2 (heLp.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  rw [← MeasureTheory.toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hB _))

private theorem map_volume_ofLp_eq_smul (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = (1 : ℝ≥0∞) • volume := by
  rw [one_smul]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq

/-! ### 2. `L^p ∩ L^∞ ⊆ L^q` and `WL^p ∩ L^∞ ⊆ L^q` Interpolation -/

/-- **Interpolation inequality $L^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq
L^q(\mathbb{R}^n)$**: for $1 \le p < q$ and $f \in L^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$,
we have $f \in L^q(\mathbb{R}^n)$ and
$\|f\|_{L^q} \le \|f\|_{L^p}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$. -/
theorem memLp_and_lpNorm_le_of_inter_top {n : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MeasureTheory.MemLp f (ENNReal.ofReal p) volume)
    (hftop : MeasureTheory.MemLp f ⊤ volume) :
    MeasureTheory.MemLp f (ENNReal.ofReal q) volume ∧
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume ≤
        (MeasureTheory.lpNorm f (ENNReal.ofReal p) volume) ^ (p / q) *
          (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  set Lp := MeasureTheory.lpNorm f (ENNReal.ofReal p) volume
  set M := MeasureTheory.lpNorm f ⊤ volume
  have hLp_nn : 0 ≤ Lp := MeasureTheory.lpNorm_nonneg
  have hM_nn : 0 ≤ M := MeasureTheory.lpNorm_nonneg
  have hae_top : ∀ᵐ x ∂volume, |f x| ≤ M := by
    filter_upwards [MeasureTheory.ae_le_lpNorm_exponent_top hftop] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hpt : ∀ᵐ x ∂volume, ‖f x‖ₑ ^ q ≤ ‖f x‖ₑ ^ p * ENNReal.ofReal (M ^ (q - p)) := by
    filter_upwards [hae_top] with x hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne', zero_mul]
    · have hsplit : |f x| ^ q = |f x| ^ p * |f x| ^ (q - p) := by
        rw [← Real.rpow_add hpos, add_sub_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hx hqp.le)
        (Real.rpow_nonneg hpos.le _)
  have hint_p : ∫⁻ x, ‖f x‖ₑ ^ p ∂volume = ENNReal.ofReal (Lp ^ p) := by
    have heq := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p)
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      hfp.aestronglyMeasurable.aemeasurable.eNorm
    rw [eLpNorm_eNorm f hfp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at heq
    rw [← heq, ← MeasureTheory.ofReal_lpNorm hfp, ENNReal.ofReal_rpow_of_nonneg hLp_nn hp0.le]
  have hint_q : ∫⁻ x, ‖f x‖ₑ ^ q ∂volume ≤ ENNReal.ofReal (Lp ^ p * M ^ (q - p)) := by
    calc ∫⁻ x, ‖f x‖ₑ ^ q ∂volume
        ≤ ∫⁻ x, ‖f x‖ₑ ^ p * ENNReal.ofReal (M ^ (q - p)) ∂volume := lintegral_mono_ae hpt
      _ = (∫⁻ x, ‖f x‖ₑ ^ p ∂volume) * ENNReal.ofReal (M ^ (q - p)) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Lp ^ p * M ^ (q - p)) := by
          rw [hint_p, ← ENNReal.ofReal_mul (Real.rpow_nonneg hLp_nn _)]
  obtain ⟨hmem, hnorm⟩ := memLp_and_lpNorm_le_of_lintegral_rpow_le hq0 (by positivity)
    hfp.aestronglyMeasurable hint_q
  refine ⟨hmem, hnorm.trans_eq ?_⟩
  rw [Real.mul_rpow (Real.rpow_nonneg hLp_nn _) (Real.rpow_nonneg hM_nn _),
    ← Real.rpow_mul hLp_nn, ← Real.rpow_mul hM_nn]
  have hexp1 : p * (1 / q) = p / q := by ring
  have hexp2 : (q - p) * (1 / q) = 1 - p / q := by
    field_simp [hq0.ne']
  rw [hexp1, hexp2]

/-- **Interpolation inequality $WL^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq
L^q(\mathbb{R}^n)$**: for $1 \le p < q$ and $f \in WL^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n)$,
we have $f \in L^q(\mathbb{R}^n)$ and
$\|f\|_{L^q} \le (q / (q - p))^{1/q} \|f\|_{WL^p}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$. -/
theorem memLp_and_lpNorm_le_of_memWeakLp_inter_top {n : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MemWeakLp f p)
    (hftop : MeasureTheory.MemLp f ⊤ volume) :
    MeasureTheory.MemLp f (ENNReal.ofReal q) volume ∧
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume ≤
        (q / (q - p)) ^ (1 / q) * (weakLpNorm f p) ^ (p / q) *
          (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  set W := weakLpNorm f p
  set M := MeasureTheory.lpNorm f ⊤ volume
  have hW_nn : 0 ≤ W := weakLpNorm_nonneg f p
  have hM_nn : 0 ≤ M := MeasureTheory.lpNorm_nonneg
  have hae_top : ∀ᵐ x ∂volume, |f x| ≤ M := by
    filter_upwards [MeasureTheory.ae_le_lpNorm_exponent_top hftop] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hnull_above : ∀ lam : ℝ, M ≤ lam → volume {x | lam < |f x|} = 0 := by
    intro lam hlam
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae_top] with x hx hxS
    exact not_lt_of_ge (hx.trans hlam) hxS
  have hint_q : ∫⁻ x, ‖f x‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal ((q / (q - p)) * W ^ p * M ^ (q - p)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt hfp.aestronglyMeasurable.aemeasurable hq0]
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hzero : ∫⁻ lam in Set.Ioi (0 : ℝ),
          volume {x | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_).trans lintegral_zero
        rw [hnull_above lam (hM0.symm.trans_lt hlam).le, zero_mul]
      rw [hzero]
      exact zero_le
    · have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M :=
        (Set.Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
      rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
      have hhigh : ∫⁻ lam in Set.Ioi M,
          volume {x | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_).trans lintegral_zero
        rw [hnull_above lam (le_of_lt hlam), zero_mul]
      rw [hhigh, add_zero]
      have hlow_pt : ∀ lam ∈ Set.Ioc 0 M,
          volume {x | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) ≤
            ENNReal.ofReal (W ^ p * q) * ENNReal.ofReal (lam ^ (q - p - 1)) := by
        intro lam hlam
        have hlam0 : 0 < lam := hlam.1
        have htail := distFun_le_eWeakLp f hp0 hlam0
        rw [distFun_def, ← ofReal_weakLpNorm hfp, ← ENNReal.ofReal_div_of_pos hlam0,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at htail
        refine (mul_le_mul_left htail _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow hW_nn hlam0.le, div_eq_mul_inv, ← Real.rpow_neg hlam0.le]
        have hpow_eq : lam ^ (-p) * lam ^ (q - 1) = lam ^ (q - p - 1) := by
          rw [← Real.rpow_add hlam0]
          congr 1
          ring
        calc W ^ p * lam ^ (-p) * (q * lam ^ (q - 1))
            = W ^ p * q * (lam ^ (-p) * lam ^ (q - 1)) := by ring
          _ = W ^ p * q * lam ^ (q - p - 1) := by rw [hpow_eq]
      calc ∫⁻ lam in Set.Ioc 0 M,
            volume {x | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1))
          ≤ ∫⁻ lam in Set.Ioc 0 M,
              ENNReal.ofReal (W ^ p * q) * ENNReal.ofReal (lam ^ (q - p - 1)) :=
            setLIntegral_mono (by fun_prop) hlow_pt
        _ = ENNReal.ofReal (W ^ p * q) *
              ∫⁻ lam in Set.Ioc 0 M, ENNReal.ofReal (lam ^ (q - p - 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((q / (q - p)) * W ^ p * M ^ (q - p)) := by
            rw [setLIntegral_Ioc_rpow_eq hM_pos hqp, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
  obtain ⟨hmem, hnorm⟩ := memLp_and_lpNorm_le_of_lintegral_rpow_le hq0 (by positivity)
    hfp.aestronglyMeasurable hint_q
  refine ⟨hmem, hnorm.trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_nn _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hW_nn _),
    ← Real.rpow_mul hW_nn, ← Real.rpow_mul hM_nn]
  have hexp1 : p * (1 / q) = p / q := by ring
  have hexp2 : (q - p) * (1 / q) = 1 - p / q := by
    field_simp [hq0.ne']
  rw [hexp1, hexp2]

/-! ### 3. Exact Optimality of the Embedding Constants `1` and `(q / (q - p)) ^ (1 / q)` -/

/-- **Optimality of the constant $1$ in $L^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq
L^q(\mathbb{R}^n)$**: for $1 \le p < q$, the indicator function of the unit half-open cube
attains equality $\|f\|_{L^q} = \|f\|_{L^p}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$ with
$\|f\|_{L^q} > 0$. -/
theorem exists_attained_lp_inter_top_const_one {n : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MeasureTheory.MemLp f (ENNReal.ofReal p) volume ∧
      MeasureTheory.MemLp f ⊤ volume ∧
      0 < MeasureTheory.lpNorm f (ENNReal.ofReal q) volume ∧
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume =
        (MeasureTheory.lpNorm f (ENNReal.ofReal p) volume) ^ (p / q) *
          (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  set Q : Set (EuclideanSpace ℝ (Fin n)) := halfOpenCube (0 : Fin n → ℝ) 1
  set f : EuclideanSpace ℝ (Fin n) → ℝ := Q.indicator fun _ ↦ (1 : ℝ)
  have hQ_meas : MeasurableSet Q := measurableSet_halfOpenCube 0 1
  have hQ_vol : volume Q = 1 := by
    rw [volume_halfOpenCube 0 zero_le_one, one_pow, ENNReal.ofReal_one]
  have hQ_ne0 : volume Q ≠ 0 := by rw [hQ_vol]; exact one_ne_zero
  have hf_asm : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_const.indicator hQ_meas
  have heLp (r : ℝ≥0∞) (hr : r ≠ 0) : eLpNorm f r volume = 1 := by
    rw [eLpNorm_indicator_const' hQ_meas.nullMeasurableSet hQ_ne0 hr, hQ_vol, eNorm_one, one_mul,
      ENNReal.one_rpow]
  have heLp_p : eLpNorm f (ENNReal.ofReal p) volume = 1 := heLp _ (ENNReal.ofReal_pos.2 hp0).ne'
  have heLp_q : eLpNorm f (ENNReal.ofReal q) volume = 1 := heLp _ (ENNReal.ofReal_pos.2 hq0).ne'
  have heLp_top : eLpNorm f ⊤ volume = 1 := heLp ⊤ ENNReal.top_ne_zero
  have hnorm_p : MeasureTheory.lpNorm f (ENNReal.ofReal p) volume = 1 := by
    rw [← MeasureTheory.toReal_eLpNorm, heLp_p, ENNReal.toReal_one]
  have hnorm_q : MeasureTheory.lpNorm f (ENNReal.ofReal q) volume = 1 := by
    rw [← MeasureTheory.toReal_eLpNorm, heLp_q, ENNReal.toReal_one]
  have hnorm_top : MeasureTheory.lpNorm f ⊤ volume = 1 := by
    rw [← MeasureTheory.toReal_eLpNorm, heLp_top, ENNReal.toReal_one]
  refine ⟨f, memLp_iff.2 (by rw [heLp_p]; exact ENNReal.one_lt_top),
    memLp_iff.2 (by rw [heLp_top]; exact ENNReal.one_lt_top), ?_, ?_⟩
  · rw [hnorm_q]
    exact one_pos
  · rw [hnorm_q, hnorm_p, hnorm_top, Real.one_rpow, Real.one_rpow, mul_one]

/-- Truncated power-law profile `min(1, ‖x‖_∞^{-n/p})` witnessing optimality of `(q/(q-p))^{1/q}` in
`WL^p(ℝ^n) ∩ L^∞(ℝ^n) ⊆ L^q(ℝ^n)`. -/
private noncomputable def weakLpOptimalProfile (n : ℕ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x.ofLp‖ ≤ 1 then 1 else ‖x.ofLp‖ ^ (-(n : ℝ) / p)

private theorem weakLpOptimalProfile_pos_and_le_one {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < weakLpOptimalProfile n p x ∧ weakLpOptimalProfile n p x ≤ 1 := by
  dsimp only [weakLpOptimalProfile]
  split_ifs with hx
  · exact ⟨one_pos, le_rfl⟩
  · push Not at hx
    have hx0 : 0 < ‖x.ofLp‖ := one_pos.trans hx
    refine ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_one_iff]
    have hlog : 0 ≤ Real.log ‖x.ofLp‖ := Real.log_nonneg hx.le
    have hexp : -(n : ℝ) / p ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 n.cast_nonneg) hp.le
    exact mul_nonpos_of_nonneg_of_nonpos hlog hexp

private theorem measurable_weakLpOptimalProfile {n : ℕ} (p : ℝ) :
    Measurable (weakLpOptimalProfile n p) := by
  have hnorm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x.ofLp‖ :=
    measurable_norm.comp (PiLp.continuous_ofLp 2 _).measurable
  exact Measurable.ite (hnorm measurableSet_Iic) measurable_const (hnorm.pow_const _)

private theorem setOf_lt_abs_weakLpOptimalProfile {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    {x : EuclideanSpace ℝ (Fin n) | lam < |weakLpOptimalProfile n p x|} =
      openCube (0 : Fin n → ℝ) (lam ^ (-p / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set R : ℝ := lam ^ (-p / (n : ℝ))
  have hR1 : 1 < R := by
    rw [show R = Real.exp (Real.log lam * (-p / (n : ℝ))) from Real.rpow_def_of_pos hlam0 _,
      Real.one_lt_exp_iff]
    have hlog : Real.log lam < 0 := Real.log_neg hlam0 hlam1
    have hexp : -p / (n : ℝ) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp) hn_pos
    exact mul_pos_of_neg_of_neg hlog hexp
  ext x
  have hpos := (weakLpOptimalProfile_pos_and_le_one hp x).1
  rw [openCube_def, mem_preimage, mem_ball_zero_iff, mem_ofPred_eq, abs_of_pos hpos]
  dsimp only [weakLpOptimalProfile]
  split_ifs with hx
  · exact ⟨fun _ ↦ hx.trans_lt hR1, fun _ ↦ hlam1⟩
  · push Not at hx
    have hx0 : 0 < ‖x.ofLp‖ := one_pos.trans hx
    have hR0 : 0 < R := one_pos.trans hR1
    rw [← Real.log_lt_log_iff hlam0 (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0,
      ← Real.log_lt_log_iff hx0 hR0, Real.log_rpow hlam0]
    constructor <;> intro h
    · have hmul := mul_lt_mul_of_neg_left h (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hn_pos)
      have hcancel : -p / (n : ℝ) * (-(n : ℝ) / p * Real.log ‖x.ofLp‖) = Real.log ‖x.ofLp‖ := by
        field_simp [hp.ne', hn_pos.ne']
      linarith
    · have hmul := mul_lt_mul_of_neg_left h (div_neg_of_neg_of_pos (neg_neg_of_pos hn_pos) hp)
      have hcancel : -(n : ℝ) / p * (-p / (n : ℝ) * Real.log lam) = Real.log lam := by
        field_simp [hp.ne', hn_pos.ne']
      linarith

/-- **Optimality of the constant $(q / (q - p))^{1/q}$ in $WL^p(\mathbb{R}^n) \cap
L^\infty(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$**: for $1 \le n$ and $1 \le p < q$, the
truncated radial-sup profile $f(x) = \min(1, \|x\|_\infty^{-n/p})$ satisfies $f \in WL^p \cap
L^\infty$, $\|f\|_{L^q} > 0$, and
$\|f\|_{L^q} = (q / (q - p))^{1/q} \|f\|_{WL^p}^{p/q} \|f\|_{L^\infty}^{1 - p/q}$. -/
theorem exists_attained_weakLp_inter_top_const {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWeakLp f p ∧
      MeasureTheory.MemLp f ⊤ volume ∧
      0 < MeasureTheory.lpNorm f (ENNReal.ofReal q) volume ∧
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume =
        (q / (q - p)) ^ (1 / q) * (weakLpNorm f p) ^ (p / q) *
          (MeasureTheory.lpNorm f ⊤ volume) ^ (1 - p / q) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  set f := weakLpOptimalProfile n p
  have hf_asm : AEStronglyMeasurable f volume :=
    (measurable_weakLpOptimalProfile p).aestronglyMeasurable
  -- Exact distribution function for `0 < lam < 1` and `1 ≤ lam`.
  have hdist_lt1 : ∀ {lam : ℝ}, 0 < lam → lam < 1 →
      distFun f lam = ENNReal.ofReal ((2 : ℝ) ^ n * lam ^ (-p)) := by
    intro lam hlam0 hlam1
    set R : ℝ := lam ^ (-p / (n : ℝ))
    have hR0 : 0 < R := Real.rpow_pos_of_pos hlam0 _
    rw [distFun_def, setOf_lt_abs_weakLpOptimalProfile hn hp0 hlam0 hlam1, volume_openCube 0 hR0]
    congr 1
    rw [mul_pow, ← Real.rpow_natCast R n, ← Real.rpow_mul hlam0.le]
    have hexp : -p / (n : ℝ) * (n : ℝ) = -p := div_mul_cancel₀ (-p) hn_pos.ne'
    rw [hexp]
  have hdist_ge1 : ∀ {lam : ℝ}, 1 ≤ lam → distFun f lam = 0 := by
    intro lam hlam1
    have hempty : {x : EuclideanSpace ℝ (Fin n) | lam < |f x|} = ∅ := by
      ext x
      obtain ⟨hpos, hle1⟩ : 0 < f x ∧ f x ≤ 1 := weakLpOptimalProfile_pos_and_le_one hp0 x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, abs_of_pos hpos]
      exact hle1.trans hlam1
    rw [distFun_def, hempty, measure_empty]
  -- Exact `eWeakLp` and `weakLpNorm`.
  have heWeak : eWeakLp f p = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) := by
    rw [eWeakLp_def]
    refine le_antisymm (iSup₂_le fun lam (hlam0 : 0 < lam) ↦ ?_) ?_
    · rcases lt_or_ge lam 1 with hlam1 | hlam1
      · rw [hdist_lt1 hlam0 hlam1,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp0.le),
          ← ENNReal.ofReal_mul hlam0.le]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 n,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hlam0.le,
          show -p * (1 / p) = -1 by field_simp [hp0.ne'], Real.rpow_neg_one,
          mul_left_comm, mul_inv_cancel₀ hlam0.ne', mul_one]
        congr 2
        ring
      · rw [hdist_ge1 hlam1, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), mul_zero]
        exact zero_le
    · refine le_iSup₂_of_le (1 / 2 : ℝ) one_half_pos ?_
      rw [hdist_lt1 one_half_pos one_half_lt_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp0.le),
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 n,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity),
        show -p * (1 / p) = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
      ring_nf
  have hf_wlp : MemWeakLp f p := memWeakLp_iff.2 ⟨hf_asm, heWeak ▸ ENNReal.ofReal_lt_top⟩
  have hnorm_wlp : weakLpNorm f p = (2 : ℝ) ^ ((n : ℝ) / p) := by
    rw [weakLpNorm_def, heWeak, ENNReal.toReal_ofReal (by positivity)]
  -- Exact `eLpNorm f ⊤` and `lpNorm f ⊤`.
  have heLp_top : eLpNorm f ⊤ volume = 1 := by
    rw [eLpNorm_exponent_top hf_asm]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le 1 (.of_forall fun x ↦ ?_)
      obtain ⟨hpos, hle1⟩ : 0 < f x ∧ f x ≤ 1 := weakLpOptimalProfile_pos_and_le_one hp0 x
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hpos]
      exact ENNReal.ofReal_le_one.2 hle1
    · by_contra! hlt
      have hae := ae_lt_of_essSup_lt hlt
      have hsub : openCube (0 : Fin n → ℝ) 1 ⊆ {x | ¬ ‖f x‖ₑ < 1} := by
        intro x hx
        rw [openCube_def, mem_preimage, mem_ball_zero_iff] at hx
        have hfx : f x = 1 := by
          dsimp only [f, weakLpOptimalProfile]
          split_ifs with hle
          · rfl
          · exact absurd hx.le hle
        simp [hfx]
      have hvol0 := measure_mono_null hsub (ae_iff.1 hae)
      rw [volume_openCube 0 one_pos] at hvol0
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne' hvol0
  have hf_top : MemLp f ⊤ volume := memLp_iff.2 (heLp_top ▸ ENNReal.one_lt_top)
  have hnorm_top : MeasureTheory.lpNorm f ⊤ volume = 1 := by
    rw [← MeasureTheory.toReal_eLpNorm, heLp_top, ENNReal.toReal_one]
  -- Exact `q`-th moment via layer-cake.
  have hint_q : ∫⁻ x, ‖f x‖ₑ ^ q ∂volume = ENNReal.ofReal ((2 : ℝ) ^ n * (q / (q - p))) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt hf_asm.aemeasurable hq0]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hhigh : ∫⁻ lam in Set.Ioi (1 : ℝ),
        volume {x | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_).trans lintegral_zero
      rw [← distFun_def, hdist_ge1 (le_of_lt hlam), zero_mul]
    rw [hhigh, add_zero, ← setLIntegral_congr Ioo_ae_eq_Ioc]
    have hcongr : ∫⁻ lam in Set.Ioo (0 : ℝ) 1,
        volume {x | lam < |f x|} * ENNReal.ofReal (q * lam ^ (q - 1)) =
      ∫⁻ lam in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((2 : ℝ) ^ n * q) * ENNReal.ofReal (lam ^ (q - p - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
      have hlam0 : 0 < lam := hlam.1
      rw [← distFun_def, hdist_lt1 hlam0 hlam.2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_eq : lam ^ (-p) * lam ^ (q - 1) = lam ^ (q - p - 1) := by
        rw [← Real.rpow_add hlam.1]
        congr 1
        ring
      calc (2 : ℝ) ^ n * lam ^ (-p) * (q * lam ^ (q - 1))
          = (2 : ℝ) ^ n * q * (lam ^ (-p) * lam ^ (q - 1)) := by ring
        _ = (2 : ℝ) ^ n * q * lam ^ (q - p - 1) := by rw [hpow_eq]
    rw [hcongr, setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_Ioc_rpow_eq one_pos hqp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.one_rpow]
    ring
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have heLp_q : eLpNorm f (ENNReal.ofReal q) volume =
      ENNReal.ofReal (((2 : ℝ) ^ n * (q / (q - p))) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hf_asm,
      ENNReal.toReal_ofReal hq0.le, hint_q,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq0.le)]
  have hnorm_q : MeasureTheory.lpNorm f (ENNReal.ofReal q) volume =
      ((2 : ℝ) ^ n * (q / (q - p))) ^ (1 / q) := by
    rw [← MeasureTheory.toReal_eLpNorm, heLp_q, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨f, hf_wlp, hf_top, ?_, ?_⟩
  · rw [hnorm_q]
    positivity
  · rw [hnorm_q, hnorm_wlp, hnorm_top, Real.one_rpow, mul_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 n,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    have hexp : (n : ℝ) / p * (p / q) = (n : ℝ) * (1 / q) := by
      field_simp [hp0.ne', hq0.ne']
    rw [hexp, mul_comm]

/-! ### 4. The John–Nirenberg Inequality on Axis-Parallel Cubes in `EuclideanSpace ℝ (Fin n)` -/

/-- When `cubeBMONorm f = 0`, the oscillation superlevel set `{x ∈ Q | lam < |f x - cubeAvg f Q|}`
has zero Lebesgue measure on every axis-parallel cube `Q` for every `0 < lam`. -/
theorem volumeReal_gt_sub_cubeAvg_eq_zero_of_bmo_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCubeBMO f) (hbmo : cubeBMONorm f = 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) {lam : ℝ} (hlam : 0 < lam) :
    volume.real {x ∈ Q | lam < |f x - cubeAvg f Q|} = 0 := by
  obtain ⟨b, hb⟩ := (cubeBMONorm_eq_zero_iff hf).1 hbmo
  have havg : cubeAvg f Q = b := by
    rw [cubeAvg_eq_inv_volumeReal_mul_integral,
      setIntegral_congr_ae hQ.measurableSet (hb.mono fun x hx _ ↦ hx),
      ← cubeAvg_eq_inv_volumeReal_mul_integral, cubeAvg_const hQ b]
  have hvol0 : volume {x ∈ Q | lam < |f x - cubeAvg f Q|} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hb] with x hx hxS
    rw [havg, hx, sub_self, abs_zero] at hxS
    exact not_lt_of_ge hlam.le hxS.2
  rw [measureReal_def, hvol0, ENNReal.toReal_zero]

/-- **The John–Nirenberg inequality on `EuclideanSpace ℝ (Fin n)` (Grafakos constants)**:
for every $f \in \mathrm{BMO}(\mathbb{R}^n)$, every axis-parallel cube $Q \subseteq \mathbb{R}^n$,
and every $\lambda > 0$,
$|\{x \in Q : |f(x) - f_Q| > \lambda\}| \le e |Q| \exp(-\lambda / (2^n e \|f\|_{\mathrm{BMO}}))$.
-/
theorem volumeReal_gt_sub_cubeAvg_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q)
    {lam : ℝ} (hlam : 0 < lam) :
    volume.real {x ∈ Q | lam < |f x - cubeAvg f Q|} ≤
      Real.exp 1 * volume.real Q *
        Real.exp (-(lam / ((2 : ℝ) ^ n * Real.exp 1 * cubeBMONorm f))) := by
  rcases eq_or_ne (cubeBMONorm f) 0 with hbmo0 | _
  · rw [volumeReal_gt_sub_cubeAvg_eq_zero_of_bmo_eq_zero hf hbmo0 hQ hlam]
    exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le measureReal_nonneg) (Real.exp_pos _).le
  set g : (Fin n → ℝ) → ℝ := f ∘ WithLp.toLp 2
  have hg : TauCeti.MemBMO g volume := (memCubeBMO_iff_memBMO_comp_toLp f).1 hf
  have hnorm_eq : (TauCeti.bmoSeminorm g volume).toReal = cubeBMONorm f := by
    rw [cubeBMONorm_def, eCubeBMO_eq_bmoSeminorm]
  obtain ⟨c, r, _, hae, _⟩ := hQ.exists_ae_eq_closedCube
  set e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he_map : (volume : Measure (EuclideanSpace ℝ (Fin n))).map e = volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq
  have he_smul := map_volume_ofLp_eq_smul n
  have havg_eq : cubeAvg f Q = ⨍ z in Metric.closedBall c r, g z ∂volume := by
    rw [cubeAvg_congr_set f hae, cubeAvg_def, closedCube_def]
    simpa only [MeasurableEquiv.coe_toLp_symm, Function.comp_def, g] using
      TauCeti.setAverage_comp_preimage_of_map_eq_smul he_smul one_ne_zero ENNReal.one_ne_top
        g (Metric.closedBall c r)
  have hvol_Q : volume Q = volume (Metric.closedBall c r) := by
    rw [measure_congr hae, closedCube_def]
    change volume (e ⁻¹' Metric.closedBall c r) = volume (Metric.closedBall c r)
    rw [← e.map_apply, he_map]
  have hvol_sub : volume {x ∈ Q | lam < |f x - cubeAvg f Q|} =
      volume {y ∈ Metric.closedBall c r |
        lam < |g y - ⨍ z in Metric.closedBall c r, g z ∂volume|} := by
    have hae_sub : {x ∈ Q | lam < |f x - cubeAvg f Q|} =ᵐ[volume]
        {x ∈ closedCube c r | lam < |f x - cubeAvg f Q|} :=
      hae.mono fun _ hx ↦ and_congr_left' hx
    rw [measure_congr hae_sub, havg_eq, closedCube_def]
    change volume (e ⁻¹' {y ∈ Metric.closedBall c r |
      lam < |g y - ⨍ z in Metric.closedBall c r, g z ∂volume|}) = _
    rw [← e.map_apply, he_map]
  have hJN := volume_gt_sub_setAverage_closedBall_le_of_memBMO hg c r lam
  rw [← hvol_sub, ← hvol_Q, hnorm_eq] at hJN
  have hfin : ENNReal.ofReal (Real.exp 1 * Real.exp
      (-(lam / ((2 : ℝ) ^ n * Real.exp 1 * cubeBMONorm f)))) * volume Q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.volume_ne_top
  rw [measureReal_def]
  refine (ENNReal.toReal_mono hfin hJN).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  ring

/-- **Existential dimension-dependent John–Nirenberg inequality on `EuclideanSpace ℝ (Fin n)`**:
for every dimension $n$, there exist constants $C_1 > 0$ and $C_2 > 0$ depending only on $n$ such
that $|\{x \in Q : |f(x) - f_Q| > \lambda\}| \le C_1 |Q| \exp(-C_2 \lambda / \|f\|_{\mathrm{BMO}})$
for all $f \in \mathrm{BMO}(\mathbb{R}^n)$, axis-parallel cubes $Q$, and $\lambda > 0$. -/
theorem exists_john_nirenberg_cube (n : ℕ) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemCubeBMO f →
      ∀ Q : Set (EuclideanSpace ℝ (Fin n)), IsAxisCube Q →
      ∀ lam > 0,
        volume.real {x ∈ Q | lam < |f x - cubeAvg f Q|} ≤
          C₁ * volume.real Q * Real.exp (-(C₂ * lam / cubeBMONorm f)) := by
  refine ⟨Real.exp 1, Real.exp_pos 1, ((2 : ℝ) ^ n * Real.exp 1)⁻¹, by positivity,
    fun f hf Q hQ lam hlam ↦ ?_⟩
  refine (volumeReal_gt_sub_cubeAvg_le hf hQ hlam).trans_eq ?_
  rw [inv_mul_eq_div, div_div]

/-! ### 5. `L^p ∩ BMO ⊆ L^q` Interpolation with Explicit Constant `C(p, q, n)` -/

/-- Explicit embedding constant $C(p, q, n)$ for the interpolation inclusion
$L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$. -/
@[nolint defsWithUnderscore]
noncomputable def lebesgueBMOConst (p q : ℝ) (n : ℕ) : ℝ :=
  (czBMOMomentConst p q n) ^ (1 / q)

/-- Explicit closed-form unfolding of `lebesgueBMOConst`. -/
theorem lebesgueBMOConst_def (p q : ℝ) (n : ℕ) :
    lebesgueBMOConst p q n =
      (q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
        (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
          Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1)) ^ (1 / q) := by
  rw [lebesgueBMOConst, czBMOMomentConst_def]

/-- `lebesgueBMOConst p q n` is strictly positive whenever `0 < p` and `p < q`. -/
theorem lebesgueBMOConst_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) (n : ℕ) :
    0 < lebesgueBMOConst p q n :=
  Real.rpow_pos_of_pos (czBMOMomentConst_pos hp hpq n) (1 / q)

/-- Conjugate-exponent representation of `lebesgueBMOConst`: for `1 < p`, writing `p'` as
`p.conjExponent` identifies `(n : ℝ) * (1 - 1 / p)` with `(n : ℝ) / p.conjExponent`. -/
theorem lebesgueBMOConst_eq_conjExponent {p : ℝ} (hp : 1 < p) (q : ℝ) (n : ℕ) :
    lebesgueBMOConst p q n =
      (q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
        (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
          Real.exp (((2 : ℝ) ^ ((n : ℝ) / p.conjExponent) * Real.exp 1)⁻¹ + q + 1)) ^ (1 / q) := by
  rw [lebesgueBMOConst_def]
  have hconj := (Real.HolderConjugate.conjExponent hp).inv_add_inv_eq_one
  have hexp : (n : ℝ) * (1 - 1 / p) = (n : ℝ) / p.conjExponent := by
    have hsub : 1 - 1 / p = (p.conjExponent)⁻¹ := by
      rw [one_div]
      linarith
    rw [hsub, div_eq_mul_inv]
  rw [hexp]

/-- **Interpolation inequality $L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n) \subseteq
L^q(\mathbb{R}^n)$**: for $1 \le n$, $1 \le p < q$, and
$f \in L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$, we have $f \in L^q(\mathbb{R}^n)$ and
$\|f\|_{L^q} \le C(p, q, n) \|f\|_{L^p}^{p/q} \|f\|_{\mathrm{BMO}}^{1 - p/q}$. -/
theorem memLp_and_lpNorm_le_of_inter_bmo {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MeasureTheory.MemLp f (ENNReal.ofReal p) volume)
    (hfbmo : MemCubeBMO f) :
    MeasureTheory.MemLp f (ENNReal.ofReal q) volume ∧
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume ≤
        lebesgueBMOConst p q n * (MeasureTheory.lpNorm f (ENNReal.ofReal p) volume) ^ (p / q) *
          (cubeBMONorm f) ^ (1 - p / q) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  set g : (Fin n → ℝ) → ℝ := f ∘ WithLp.toLp 2
  have hmp_of : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (volume : Measure (Fin n → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hmp_to : MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Fin n → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hmp_of.symm
  have hg_lp : MeasureTheory.MemLp g (ENNReal.ofReal p) volume :=
    hfp.comp_measurePreserving hmp_to
  have hg_bmo : TauCeti.MemBMO g volume := (memCubeBMO_iff_memBMO_comp_toLp f).1 hfbmo
  have hnorm_p : MeasureTheory.lpNorm g (ENNReal.ofReal p) volume =
      MeasureTheory.lpNorm f (ENNReal.ofReal p) volume := by
    rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm,
      eLpNorm_comp_measurePreserving hfp.aestronglyMeasurable hmp_to]
  have hnorm_bmo : (TauCeti.bmoSeminorm g volume).toReal = cubeBMONorm f := by
    rw [cubeBMONorm_def, eCubeBMO_eq_bmoSeminorm]
  have hlint_eq : ∫⁻ x, ‖f x‖ₑ ^ q ∂volume = ∫⁻ y, ‖g y‖ₑ ^ q ∂volume := by
    simpa [g] using hmp_of.lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun y : Fin n → ℝ ↦ ‖g y‖ₑ ^ q)
  have hcz := lintegral_rpow_le_czBMOMomentConst_of_memLp_memBMO hn hp hpq hg_lp hg_bmo
  rw [← hlint_eq, hnorm_p, hnorm_bmo] at hcz
  have hC_pos : 0 < czBMOMomentConst p q n := czBMOMomentConst_pos hp0 hpq n
  have hLp_nn : 0 ≤ MeasureTheory.lpNorm f (ENNReal.ofReal p) volume :=
    MeasureTheory.lpNorm_nonneg
  have hBMO_nn : 0 ≤ cubeBMONorm f := cubeBMONorm_nonneg f
  obtain ⟨hmem, hnorm⟩ := memLp_and_lpNorm_le_of_lintegral_rpow_le hq0 (by positivity)
    hfp.aestronglyMeasurable hcz
  refine ⟨hmem, hnorm.trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hBMO_nn _),
    Real.mul_rpow hC_pos.le (Real.rpow_nonneg hLp_nn _),
    ← lebesgueBMOConst, ← Real.rpow_mul hLp_nn, ← Real.rpow_mul hBMO_nn]
  have hexp1 : p * (1 / q) = p / q := by ring
  have hexp2 : (q - p) * (1 / q) = 1 - p / q := by
    field_simp [hq0.ne']
  rw [hexp1, hexp2]

/-! ### 6. Linear Growth `O(q)`, Logarithmic Sharpness, and Bilinear Estimates -/

/-- **Uniform dimension-dependent linear upper bound on $C(p, q, n)$**: for every dimension $n$,
there exists $C_n > 0$ depending only on $n$ such that $C(p, q, n) \le C_n q$ whenever $1 \le p$
and $p + 1 \le q$. -/
theorem exists_lebesgueBMOConst_le_mul_q (n : ℕ) :
    ∃ C_n > 0, ∀ {p q : ℝ}, 1 ≤ p → p + 1 ≤ q → lebesgueBMOConst p q n ≤ C_n * q := by
  set C_n : ℝ := 4 * (2 : ℝ) ^ n * Real.exp 3
  refine ⟨C_n, by positivity, fun {p q} hp hpq1 ↦ ?_⟩
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq2 : 2 ≤ q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hqp1 : 1 ≤ q - p := by linarith
  set a : ℝ := ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹
  have ha_le1 : a ≤ 1 := by
    have h1p : 0 ≤ (n : ℝ) * (1 - 1 / p) :=
      mul_nonneg n.cast_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hp hp0.le))
    have h2 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) := Real.one_le_rpow one_le_two h1p
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h2 he)
  set B : ℝ := (2 : ℝ) ^ n * Real.exp 3 * q
  have hB_ge_q : q ≤ B := by
    have h1 : 1 ≤ (2 : ℝ) ^ n * Real.exp 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (Real.one_le_exp (by norm_num))
    calc q = 1 * q := (one_mul q).symm
      _ ≤ (2 : ℝ) ^ n * Real.exp 3 * q := mul_le_mul_of_nonneg_right h1 hq0.le
  have hB_ge_one : 1 ≤ B := hq1.trans hB_ge_q
  -- Bound each of the three summands of `czBMOMomentConst p q n`.
  have hterm1 : q / (q - p) ≤ B ^ q := by
    calc q / (q - p) ≤ q / 1 := div_le_div_of_nonneg_left hq0.le one_pos hqp1
      _ = q := div_one q
      _ ≤ B := hB_ge_q
      _ = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      _ ≤ B ^ q := Real.rpow_le_rpow_of_exponent_le hB_ge_one hq1
  have hterm2 : (2 : ℝ) ^ ((n : ℝ) * q / p) ≤ B ^ q := by
    have hexp_le : (n : ℝ) * q / p ≤ (n : ℝ) * q :=
      div_le_self (mul_nonneg n.cast_nonneg hq0.le) hp
    have h2B : (2 : ℝ) ^ n ≤ B := by
      calc (2 : ℝ) ^ n = (2 : ℝ) ^ n * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ n * Real.exp 3 * q := by
          gcongr
          exact Real.one_le_exp (by norm_num)
    calc (2 : ℝ) ^ ((n : ℝ) * q / p)
        ≤ (2 : ℝ) ^ ((n : ℝ) * q) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = ((2 : ℝ) ^ n) ^ q := by
          rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
      _ ≤ B ^ q := Real.rpow_le_rpow (by positivity) h2B hq0.le
  have hterm3 : (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) * Real.exp (a + q + 1) ≤
      2 * B ^ q := by
    have hgam := gamma_add_one_le_two_mul_rpow hq0
    have hexp_le : Real.exp (a + q + 1) ≤ (Real.exp 3) ^ q := by
      rw [← Real.exp_mul]
      exact Real.exp_le_exp.2 (by linarith)
    calc (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) * Real.exp (a + q + 1)
        ≤ ((2 : ℝ) ^ n) ^ q * (2 * q ^ q) * (Real.exp 3) ^ q := by
          rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
          gcongr
      _ = 2 * (((2 : ℝ) ^ n * Real.exp 3) ^ q * q ^ q) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ = 2 * B ^ q := by
          rw [← Real.mul_rpow (by positivity) hq0.le]
  have hsum : czBMOMomentConst p q n ≤ (C_n * q) ^ q := by
    rw [czBMOMomentConst_def]
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ q := by
      calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
        _ ≤ (4 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
    calc q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
          (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) * Real.exp (a + q + 1)
        ≤ B ^ q + B ^ q + 2 * B ^ q := add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = 4 * B ^ q := by ring
      _ ≤ (4 : ℝ) ^ q * B ^ q := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (4 * B) ^ q := (Real.mul_rpow (by norm_num) (by positivity)).symm
      _ = (C_n * q) ^ q := by simp only [C_n, B]; ring_nf
  rw [lebesgueBMOConst]
  calc (czBMOMomentConst p q n) ^ (1 / q)
      ≤ ((C_n * q) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (czBMOMomentConst_pos hp0 (by linarith) n).le hsum (by positivity)
    _ = C_n * q := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- **Asymptotic linear growth $C(p, q, n) = O(q)$ as $q \to \infty$**: for $1 \le p$,
`fun q ↦ lebesgueBMOConst p q n` is `=O[Filter.atTop] id`. -/
theorem isBigO_lebesgueBMOConst_atTop {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    (fun q : ℝ ↦ lebesgueBMOConst p q n) =O[Filter.atTop] id := by
  obtain ⟨C_n, _, hC⟩ := exists_lebesgueBMOConst_le_mul_q n
  refine IsBigO.of_bound C_n ?_
  filter_upwards [eventually_ge_atTop (p + 1)] with q hq
  have hp0 : 0 < p := one_pos.trans_le hp
  have hpq : p < q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hpos := lebesgueBMOConst_pos hp0 hpq n
  rw [Real.norm_of_nonneg hpos.le, id_eq, Real.norm_of_nonneg hq0]
  exact hC hp hq

/-- Truncated logarithmic singularity `max 0 (-log ‖x‖_∞)` witnessing the sharp linear `q`-growth in
`L^p(ℝ^n) ∩ BMO(ℝ^n) ⊆ L^q(ℝ^n)`. -/
private noncomputable def logTruncProfile (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (-Real.log ‖x.ofLp‖)

private theorem setOf_lt_abs_logTruncProfile {n : ℕ} {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin n) | t < |logTruncProfile n x|} =
      openCube (0 : Fin n → ℝ) (Real.exp (-t)) \ {0} := by
  ext x
  have hnn : 0 ≤ logTruncProfile n x := le_max_left 0 _
  rw [mem_ofPred_eq, abs_of_nonneg hnn, Set.mem_sdiff, openCube_def, mem_preimage,
    mem_ball_zero_iff, mem_singleton_iff]
  dsimp only [logTruncProfile]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [ht.not_gt]
  · have hofLp_ne : x.ofLp ≠ 0 := fun h ↦ hx0 ((WithLp.ofLp_injective 2) h)
    have hnorm_pos : 0 < ‖x.ofLp‖ := norm_pos_iff.2 hofLp_ne
    conv_lhs =>
      rw [lt_max_iff, or_iff_right ht.not_gt, lt_neg, ← Real.log_exp (-t),
        Real.log_lt_log_iff hnorm_pos (Real.exp_pos (-t))]
    exact ⟨fun h ↦ ⟨h, hx0⟩, fun h ↦ h.1⟩

private theorem volume_gt_abs_logTruncProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    volume {x : EuclideanSpace ℝ (Fin n) | t < |logTruncProfile n x|} =
      ENNReal.ofReal ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) * t))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rw [setOf_lt_abs_logTruncProfile ht, measure_sdiff_null (measure_singleton 0),
    volume_openCube 0 (Real.exp_pos (-t))]
  congr 1
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- **Sharpness of the linear growth order $q$ in $L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)
\subseteq L^q(\mathbb{R}^n)$**: for $1 \le n$ and $1 \le p$, there exist
$f \in L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ and $c > 0$ with $\|f\|_{L^p} > 0$,
$\|f\|_{\mathrm{BMO}} > 0$, and
$c \, q \, \|f\|_{L^p}^{p/q} \|f\|_{\mathrm{BMO}}^{1 - p/q} \le \|f\|_{L^q}$ for all $q > p$. -/
theorem exists_memLp_inter_bmo_lpNorm_ge_mul_q {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      0 < c ∧
      MeasureTheory.MemLp f (ENNReal.ofReal p) volume ∧
      MemCubeBMO f ∧
      0 < MeasureTheory.lpNorm f (ENNReal.ofReal p) volume ∧
      0 < cubeBMONorm f ∧
      ∀ q : ℝ, p < q →
        c * q * (MeasureTheory.lpNorm f (ENNReal.ofReal p) volume) ^ (p / q) *
          (cubeBMONorm f) ^ (1 - p / q) ≤
          MeasureTheory.lpNorm f (ENNReal.ofReal q) volume := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : 0 < p := one_pos.trans_le hp
  set f := logTruncProfile n
  -- Step 1: `f ∈ BMO(ℝ^n)` via `TauCeti.memBMO_log_norm` and 1-Lipschitz truncation.
  have hf_bmo : MemCubeBMO f := by
    set f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log ‖x.ofLp‖
    have hf₀_bmo : MemCubeBMO f₀ :=
      (memCubeBMO_iff_memBMO_comp_toLp f₀).2 TauCeti.memBMO_log_norm
    set Φ : ℝ → ℝ := fun t ↦ max 0 (-t)
    have hΦ : LipschitzWith 1 Φ := by
      simpa using (LipschitzWith.const (0 : ℝ)).max LipschitzWith.id.neg
    exact (hf₀_bmo.comp_lipschitzWith hΦ).1
  -- Step 2: Exact `p`-th moment via layer-cake, giving `f ∈ L^p(ℝ^n)` and `0 < ‖f‖_{L^p}`.
  have hint_p : ∫⁻ x, ‖f x‖ₑ ^ p ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ n * p * ((1 / (n : ℝ)) ^ p * Real.Gamma p)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt hf_bmo.aestronglyMeasurable.aemeasurable hp0]
    have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ),
        volume {x | t < |f x|} * ENNReal.ofReal (p * t ^ (p - 1)) =
      ENNReal.ofReal ((2 : ℝ) ^ n * p) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) * Real.exp (-((n : ℝ) * t))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [volume_gt_abs_logTruncProfile hn ht, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hp0 hn_pos
    have hval_pos : 0 < (1 / (n : ℝ)) ^ p * Real.Gamma p := by positivity
    have hintble : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-((n : ℝ) * t)))
        (Set.Ioi 0) volume := by
      by_contra hnot
      rw [integral_undef hnot] at hval
      exact hval_pos.ne hval
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-((n : ℝ) * t)) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hintble hnn, hval,
      ← ENNReal.ofReal_mul (by positivity)]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have heLp_p : eLpNorm f (ENNReal.ofReal p) volume =
      ENNReal.ofReal (((2 : ℝ) ^ n * p * ((1 / (n : ℝ)) ^ p * Real.Gamma p)) ^ (1 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hf_bmo.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, hint_p,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hp0.le)]
  have hf_lp : MeasureTheory.MemLp f (ENNReal.ofReal p) volume :=
    memLp_iff.2 (heLp_p ▸ ENNReal.ofReal_lt_top)
  have hLp_pos : 0 < MeasureTheory.lpNorm f (ENNReal.ofReal p) volume := by
    rw [← MeasureTheory.toReal_eLpNorm, heLp_p, ENNReal.toReal_ofReal (by positivity)]
    positivity
  -- Step 3: `0 < cubeBMONorm f` (vanishing BMO seminorm would force `f` a.e. constant hence `0`).
  have hBMO_pos : 0 < cubeBMONorm f := by
    rcases eq_or_lt_of_le (cubeBMONorm_nonneg f) with hbmo0 | hpos
    · exfalso
      obtain ⟨b, hb⟩ := (cubeBMONorm_eq_zero_iff hf_bmo).1 hbmo0.symm
      have hb0 : b = 0 := by
        set Qfar := openCube (fun _ : Fin n ↦ (3 : ℝ)) 1
        have hvol_pos : 0 < volume Qfar := (isAxisCube_openCube _ one_pos).volume_pos
        have hf_zero_on : ∀ x ∈ Qfar, f x = 0 := by
          intro x hx
          dsimp only [Qfar] at hx
          rw [openCube_def, mem_preimage, mem_ball, dist_pi_lt_iff one_pos] at hx
          have hx0 := hx ⟨0, hn⟩
          rw [Real.dist_eq, abs_sub_lt_iff] at hx0
          have hge1 : 1 ≤ ‖x.ofLp‖ := by
            calc (1 : ℝ) ≤ |x.ofLp ⟨0, hn⟩| := by
                  exact (by linarith : (1 : ℝ) ≤ x.ofLp ⟨0, hn⟩).trans (le_abs_self _)
              _ ≤ ‖x.ofLp‖ := norm_le_pi_norm x.ofLp ⟨0, hn⟩
          dsimp only [f, logTruncProfile]
          exact max_eq_left (neg_nonpos.2 (Real.log_nonneg hge1))
        by_contra hb_ne
        have hsub : Qfar ⊆ {x | f x ≠ b} := fun x hx hfb ↦ hb_ne (hfb.symm.trans (hf_zero_on x hx))
        exact hvol_pos.ne' (measure_mono_null hsub (ae_iff.1 hb))
      subst hb0
      have hnorm0 : MeasureTheory.lpNorm f (ENNReal.ofReal p) volume = 0 := by
        rw [← MeasureTheory.toReal_eLpNorm, eLpNorm_congr_ae hb]
        simp
      exact hLp_pos.ne' hnorm0
    · exact hpos
  -- Step 4: Lower bound on `‖f‖_{L^q}` at scale `t = q / n`.
  set A := MeasureTheory.lpNorm f (ENNReal.ofReal p) volume
  set B := cubeBMONorm f
  set M := max A B
  have hM_pos : 0 < M := lt_max_of_lt_left hLp_pos
  set c : ℝ := Real.exp (-1) / ((n : ℝ) * M)
  refine ⟨f, c, by positivity, hf_lp, hf_bmo, hLp_pos, hBMO_pos, fun q hpq ↦ ?_⟩
  have hq0 : 0 < q := hp0.trans hpq
  obtain ⟨hf_lq, _⟩ := memLp_and_lpNorm_le_of_inter_bmo hn hp hpq hf_lp hf_bmo
  -- Chebyshev / Markov lower bound on `{x | q / n < |f x|}`.
  set t : ℝ := q / (n : ℝ)
  have ht_pos : 0 < t := div_pos hq0 hn_pos
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | t < |f x|}
  have hS_meas : MeasurableSet S := by
    dsimp only [S, f]
    rw [setOf_lt_abs_logTruncProfile ht_pos]
    exact (measurableSet_openCube 0 _).diff (measurableSet_singleton 0)
  have hvol_S : ENNReal.ofReal (Real.exp (-q)) ≤ volume S := by
    dsimp only [S, f]
    rw [volume_gt_abs_logTruncProfile hn ht_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnt : (n : ℝ) * t = q := mul_div_cancel₀ q hn_pos.ne'
    rw [hnt]
    exact le_mul_of_one_le_left (Real.exp_pos (-q)).le (one_le_pow₀ one_le_two)
  have hlint_ge : ENNReal.ofReal ((Real.exp (-1) / (n : ℝ) * q) ^ q) ≤
      ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
    calc ENNReal.ofReal ((Real.exp (-1) / (n : ℝ) * q) ^ q)
        = ENNReal.ofReal (t ^ q) * ENNReal.ofReal (Real.exp (-q)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show Real.exp (-1) / (n : ℝ) * q = t * Real.exp (-1) by simp only [t]; ring,
            Real.mul_rpow ht_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
          ring_nf
      _ ≤ ENNReal.ofReal (t ^ q) * volume S := mul_le_mul_right hvol_S _
      _ = ∫⁻ _ in S, ENNReal.ofReal (t ^ q) ∂volume := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ x in S, ‖f x‖ₑ ^ q ∂volume := by
          refine setLIntegral_mono' hS_meas fun x hx ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht_pos.le (le_of_lt hx) hq0.le)
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := setLIntegral_le_lintegral S _
  have hint_q_eq : ∫⁻ x, ‖f x‖ₑ ^ q ∂volume =
      ENNReal.ofReal ((MeasureTheory.lpNorm f (ENNReal.ofReal q) volume) ^ q) := by
    have heq := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal q)
      (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      hf_lq.aestronglyMeasurable.aemeasurable.eNorm
    rw [eLpNorm_eNorm f hf_lq.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at heq
    rw [← heq, ← MeasureTheory.ofReal_lpNorm hf_lq,
      ENNReal.ofReal_rpow_of_nonneg MeasureTheory.lpNorm_nonneg hq0.le]
  rw [hint_q_eq] at hlint_ge
  have hq_norm_ge : Real.exp (-1) / (n : ℝ) * q ≤
      MeasureTheory.lpNorm f (ENNReal.ofReal q) volume := by
    have hrpow := (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg q)).1 hlint_ge
    exact (Real.rpow_le_rpow_iff (by positivity) MeasureTheory.lpNorm_nonneg hq0).1 hrpow
  -- Bound `A ^ (p / q) * B ^ (1 - p / q) ≤ M`.
  have h1mpq : 0 < 1 - p / q := by
    have : p / q < 1 := (div_lt_one hq0).2 hpq
    linarith
  have hinterp_le_M : A ^ (p / q) * B ^ (1 - p / q) ≤ M := by
    calc A ^ (p / q) * B ^ (1 - p / q)
        ≤ M ^ (p / q) * M ^ (1 - p / q) :=
          mul_le_mul (Real.rpow_le_rpow hLp_pos.le (le_max_left A B) (div_pos hp0 hq0).le)
            (Real.rpow_le_rpow hBMO_pos.le (le_max_right A B) h1mpq.le)
            (Real.rpow_nonneg hBMO_pos.le _) (Real.rpow_nonneg hM_pos.le _)
      _ = M ^ (p / q + (1 - p / q)) := (Real.rpow_add hM_pos _ _).symm
      _ = M := by rw [add_sub_cancel, Real.rpow_one]
  calc c * q * A ^ (p / q) * B ^ (1 - p / q)
      = c * q * (A ^ (p / q) * B ^ (1 - p / q)) := by ring
    _ ≤ c * q * M := mul_le_mul_of_nonneg_left hinterp_le_M (by positivity)
    _ = Real.exp (-1) / (n : ℝ) * q := by
        simp only [c]
        field_simp [hn_pos.ne', hM_pos.ne']
    _ ≤ MeasureTheory.lpNorm f (ENNReal.ofReal q) volume := hq_norm_ge

/-- **Kozono–Taniuchi geometric-mean bilinear estimate in $L^r(\mathbb{R}^n) \cap
\mathrm{BMO}(\mathbb{R}^n)$**: for $1 \le n$, $1 \le r$, and
$F, G \in L^r(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$, we have $F \cdot G \in
L^r(\mathbb{R}^n)$ and
$\|F \cdot G\|_{L^r} \le C(r, 2r, n)^2 (\|F\|_{L^r} \|G\|_{\mathrm{BMO}} \cdot \|G\|_{L^r}
\|F\|_{\mathrm{BMO}})^{1/2}$. -/
theorem memLp_mul_and_lpNorm_le_geom_bmo {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 ≤ r)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFp : MeasureTheory.MemLp F (ENNReal.ofReal r) volume)
    (hFbmo : MemCubeBMO F)
    (hGp : MeasureTheory.MemLp G (ENNReal.ofReal r) volume)
    (hGbmo : MemCubeBMO G) :
    MeasureTheory.MemLp (F * G) (ENNReal.ofReal r) volume ∧
      MeasureTheory.lpNorm (F * G) (ENNReal.ofReal r) volume ≤
        (lebesgueBMOConst r (2 * r) n) ^ 2 *
          (MeasureTheory.lpNorm F (ENNReal.ofReal r) volume * cubeBMONorm G *
            (MeasureTheory.lpNorm G (ENNReal.ofReal r) volume *
              cubeBMONorm F)) ^ ((1 : ℝ) / 2) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr2 : r < 2 * r := by linarith
  obtain ⟨hF2r, hFnorm⟩ := memLp_and_lpNorm_le_of_inter_bmo hn hr hr2 hFp hFbmo
  obtain ⟨hG2r, hGnorm⟩ := memLp_and_lpNorm_le_of_inter_bmo hn hr hr2 hGp hGbmo
  have hholder : ENNReal.HolderTriple (ENNReal.ofReal (2 * r)) (ENNReal.ofReal (2 * r))
      (ENNReal.ofReal r) :=
    ⟨by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_inv_of_pos hr0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp [hr0.ne']
      ring⟩
  have hmem : MeasureTheory.MemLp (F * G) (ENNReal.ofReal r) volume :=
    hF2r.mul hG2r
  have hFG : F * G = F • G := funext fun x ↦ (smul_eq_mul (F x) (G x)).symm
  have heLp_le : eLpNorm (F * G) (ENNReal.ofReal r) volume ≤
      eLpNorm F (ENNReal.ofReal (2 * r)) volume * eLpNorm G (ENNReal.ofReal (2 * r)) volume := by
    rw [hFG]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hr0)
  have hlp_holder : MeasureTheory.lpNorm (F * G) (ENNReal.ofReal r) volume ≤
      MeasureTheory.lpNorm F (ENNReal.ofReal (2 * r)) volume *
        MeasureTheory.lpNorm G (ENNReal.ofReal (2 * r)) volume := by
    rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm,
      ← MeasureTheory.toReal_eLpNorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF2r.eLpNorm_ne_top hG2r.eLpNorm_ne_top) heLp_le
  have hexp1 : r / (2 * r) = (1 : ℝ) / 2 := by field_simp [hr0.ne']
  have hexp2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hexp1, hexp2] at hFnorm hGnorm
  have hC_pos : 0 < lebesgueBMOConst r (2 * r) n := lebesgueBMOConst_pos hr0 hr2 n
  have hFr : 0 ≤ MeasureTheory.lpNorm F (ENNReal.ofReal r) volume := MeasureTheory.lpNorm_nonneg
  have hGr : 0 ≤ MeasureTheory.lpNorm G (ENNReal.ofReal r) volume := MeasureTheory.lpNorm_nonneg
  have hFb : 0 ≤ cubeBMONorm F := cubeBMONorm_nonneg F
  have hGb : 0 ≤ cubeBMONorm G := cubeBMONorm_nonneg G
  refine ⟨hmem, (hlp_holder.trans (mul_le_mul hFnorm hGnorm MeasureTheory.lpNorm_nonneg
    (by positivity))).trans_eq ?_⟩
  rw [Real.mul_rpow (mul_nonneg hFr hGb) (mul_nonneg hGr hFb),
    Real.mul_rpow hFr hGb, Real.mul_rpow hGr hFb]
  ring

/-- **Kozono–Taniuchi additive bilinear estimate in $L^r(\mathbb{R}^n) \cap
\mathrm{BMO}(\mathbb{R}^n)$ (sharp AM–GM factor $1 / 2$)**: for $1 \le n$, $1 \le r$, and
$F, G \in L^r(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$,
$\|F \cdot G\|_{L^r} \le \frac{1}{2} C(r, 2r, n)^2 (\|F\|_{L^r} \|G\|_{\mathrm{BMO}} +
\|G\|_{L^r} \|F\|_{\mathrm{BMO}})$. -/
theorem lpNorm_mul_le_add_bmo {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 ≤ r)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFp : MeasureTheory.MemLp F (ENNReal.ofReal r) volume)
    (hFbmo : MemCubeBMO F)
    (hGp : MeasureTheory.MemLp G (ENNReal.ofReal r) volume)
    (hGbmo : MemCubeBMO G) :
    MeasureTheory.lpNorm (F * G) (ENNReal.ofReal r) volume ≤
      (lebesgueBMOConst r (2 * r) n) ^ 2 / 2 *
        (MeasureTheory.lpNorm F (ENNReal.ofReal r) volume * cubeBMONorm G +
          MeasureTheory.lpNorm G (ENNReal.ofReal r) volume * cubeBMONorm F) := by
  obtain ⟨_, hgeom⟩ := memLp_mul_and_lpNorm_le_geom_bmo hn hr hFp hFbmo hGp hGbmo
  set a := MeasureTheory.lpNorm F (ENNReal.ofReal r) volume * cubeBMONorm G
  set b := MeasureTheory.lpNorm G (ENNReal.ofReal r) volume * cubeBMONorm F
  have ha : 0 ≤ a := mul_nonneg MeasureTheory.lpNorm_nonneg (cubeBMONorm_nonneg G)
  have hb : 0 ≤ b := mul_nonneg MeasureTheory.lpNorm_nonneg (cubeBMONorm_nonneg F)
  have hamgm : (a * b) ^ ((1 : ℝ) / 2) ≤ (a + b) / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ha]
    have hsq : 0 ≤ (√a - √b) ^ 2 := sq_nonneg _
    have hexpand : (√a - √b) ^ 2 = a - 2 * (√a * √b) + b := by
      calc (√a - √b) ^ 2 = √a ^ 2 - 2 * (√a * √b) + √b ^ 2 := by ring
        _ = a - 2 * (√a * √b) + b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  refine hgeom.trans ?_
  calc (lebesgueBMOConst r (2 * r) n) ^ 2 * (a * b) ^ ((1 : ℝ) / 2)
      ≤ (lebesgueBMOConst r (2 * r) n) ^ 2 * ((a + b) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)
    _ = (lebesgueBMOConst r (2 * r) n) ^ 2 / 2 * (a + b) := by ring

/-- **Kozono–Taniuchi additive bilinear estimate (un-halved constant $C(r, n) = C(r, 2r, n)^2$)**:
for $1 \le n$, $1 \le r$, and $F, G \in L^r(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$,
$\|F \cdot G\|_{L^r} \le C(r, 2r, n)^2 (\|F\|_{L^r} \|G\|_{\mathrm{BMO}} +
\|G\|_{L^r} \|F\|_{\mathrm{BMO}})$. -/
theorem lpNorm_mul_le_mul_add_bmo {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 ≤ r)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFp : MeasureTheory.MemLp F (ENNReal.ofReal r) volume)
    (hFbmo : MemCubeBMO F)
    (hGp : MeasureTheory.MemLp G (ENNReal.ofReal r) volume)
    (hGbmo : MemCubeBMO G) :
    MeasureTheory.lpNorm (F * G) (ENNReal.ofReal r) volume ≤
      (lebesgueBMOConst r (2 * r) n) ^ 2 *
        (MeasureTheory.lpNorm F (ENNReal.ofReal r) volume * cubeBMONorm G +
          MeasureTheory.lpNorm G (ENNReal.ofReal r) volume * cubeBMONorm F) := by
  refine (lpNorm_mul_le_add_bmo hn hr hFp hFbmo hGp hGbmo).trans ?_
  have hsum_nn : 0 ≤ MeasureTheory.lpNorm F (ENNReal.ofReal r) volume * cubeBMONorm G +
      MeasureTheory.lpNorm G (ENNReal.ofReal r) volume * cubeBMONorm F :=
    add_nonneg (mul_nonneg MeasureTheory.lpNorm_nonneg (cubeBMONorm_nonneg G))
      (mul_nonneg MeasureTheory.lpNorm_nonneg (cubeBMONorm_nonneg F))
  exact mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) hsum_nn

end Papers.arxiv_2303_01981
