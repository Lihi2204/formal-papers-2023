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
public import Papers.arxiv_2303_01981.Foundations
public import Papers.arxiv_2303_01981.MorreySpaces

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Morrey–BMO Interpolation, Linear Growth, and Bilinear Estimates

This module formalizes under standard Lean axioms the Morrey–$\mathrm{BMO}$ interpolation
inequality, $\mathcal{O}(q)$ growth bound and sharpness as $q \to \infty$, and Morrey /
Morrey–$\mathrm{BMO}$ bilinear product estimates on `EuclideanSpace ℝ (Fin n)` equipped with
Lebesgue measure (`volume`) from Runzhe Zhang and Hua Wang, *Several inequalities concerning
interpolation in classical Fourier analysis* (`arXiv:2303.01981`, Section 2.2).

## Main declarations

* `Papers.«arxiv-2303.01981».morreyBMOConst`,
  `Papers.«arxiv-2303.01981».memCubeMorrey_and_norm_le_of_inter_bmo`: explicit $\kappa$-dependent
  interpolation constant and the embedding $L^{p,\kappa}(\mathbb{R}^n) \cap
  \mathrm{BMO}(\mathbb{R}^n) \subseteq L^{q,\kappa}(\mathbb{R}^n)$ for $n \ge 1$, $1 \le p < q$,
  and $\kappa < 1$.
* `Papers.«arxiv-2303.01981».exists_morreyBMOConst_le_mul_q`,
  `Papers.«arxiv-2303.01981».isBigO_morreyBMOConst_atTop`,
  `Papers.«arxiv-2303.01981».exists_memCubeMorrey_inter_bmo_norm_ge_mul_q`: linear $\mathcal{O}(q)$
  upper bound on `morreyBMOConst` as $q \to \infty$ and sharpness of linear growth in $q$ witnessed
  by $\max(0, -\log \|x\|_\infty)$.
* `Papers.«arxiv-2303.01981».memCubeMorrey_mul_and_norm_le`,
  `Papers.«arxiv-2303.01981».memCubeMorrey_mul_and_norm_le_geom_bmo`,
  `Papers.«arxiv-2303.01981».cubeMorreyNorm_mul_le_add_bmo`,
  `Papers.«arxiv-2303.01981».cubeMorreyNorm_mul_le_mul_add_bmo`: Hölder product inequality in
  $L^{2p,\kappa}(\mathbb{R}^n)$ and bilinear product estimates in
  $L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$.

## Source correspondence

* `main.tex`, Subsection 2.2:
  - Theorem 2.10 (lines 462–625): `morreyBMOConst`, `morreyBMOConst_def`,
    `morreyBMOConst_pos`, and `memCubeMorrey_and_norm_le_of_inter_bmo`.
  - Remark 2.11(1) (lines 628–638): `exists_morreyBMOConst_le_mul_q`,
    `isBigO_morreyBMOConst_atTop`, and `exists_memCubeMorrey_inter_bmo_norm_ge_mul_q`.
  - Bilinear applications (lines 643–669): `memCubeMorrey_mul_and_norm_le`,
    `memCubeMorrey_mul_and_norm_le_geom_bmo`, `cubeMorreyNorm_mul_le_add_bmo`, and
    `cubeMorreyNorm_mul_le_mul_add_bmo`.

## Formalization notes

* In `main.tex` (`arXiv:2303.01981v1`), the proof of Theorem 2.10
  asserts in equation (2.9) (lines 571–585) that indicator
  truncation preserves bounded mean oscillation with
  $\|f \chi_Q\|_{\mathrm{BMO}} \le 2 \|f\|_{\mathrm{BMO}}$, yielding a $\kappa$-independent
  constant $\widetilde{C}(p, q, n)$ and downstream bilinear constant $C(p, n)$. Indicator
  truncation of $\mathrm{BMO}$ functions does not in general preserve $\mathrm{BMO}$, and as
  $\kappa \to 1^-$ the optimal Morrey–$\mathrm{BMO}$ embedding constant necessarily depends on
  $(1 - \kappa)^{-1}$ because $L^{p,1}(\mathbb{R}^n) = L^\infty(\mathbb{R}^n)$ while
  $L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ contains unbounded logarithmic
  functions for every $0 \le \kappa < 1$. Here Theorem 2.10 and its bilinear
  corollaries are proved with the explicit $\kappa$-dependent constant `morreyBMOConst p q n κ` by
  combining localized Calderón–Zygmund moment bounds on cubes of sufficiently large volume with
  dyadic $\mathrm{BMO}$ average telescoping and John–Nirenberg oscillation moments on small cubes,
  preserving linear $\mathcal{O}(q)$ growth as $q \to \infty$ for every fixed $\kappa < 1$.
-/

public section

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_01981

/-! ### 1. Coordinate-Space Measure Bridges and Elementary Integral Helpers -/

private theorem map_volume_ofLp_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = (1 : ℝ≥0∞) • volume := by
  rw [one_smul]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq

private theorem setLIntegral_closedCube_rpow_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : Fin n → ℝ) (r s : ℝ) :
    ∫⁻ y in closedCube c r, ‖f y‖ₑ ^ s ∂volume =
      ∫⁻ z in Metric.closedBall c r, ‖(f ∘ WithLp.toLp 2) z‖ₑ ^ s ∂volume := by
  have h0 := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
    (e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) (map_volume_ofLp_eq n)
    (fun z ↦ ‖(f ∘ WithLp.toLp 2) z‖ₑ ^ s) (Metric.closedBall c r)
  simpa only [MeasurableEquiv.coe_toLp_symm, Function.comp_def, closedCube_def, one_mul,
    ENNReal.toReal_one] using h0

private theorem setIntegral_closedCube_abs_rpow_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hp : 1 ≤ p) (hf : MemCubeMorrey f p κ) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z ↦ |(f ∘ WithLp.toLp 2) z| ^ p) (Metric.closedBall c r) volume ∧
      ∫ y in closedCube c r, |f y| ^ p ∂volume =
        ∫ z in Metric.closedBall c r, |(f ∘ WithLp.toLp 2) z| ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hf_int := hf.integrableOn_rpow hp (isAxisCube_closedCube c hr)
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let g : (Fin n → ℝ) → ℝ := fun z ↦ |(f ∘ WithLp.toLp 2) z| ^ p
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ |f y| ^ p) =
      g ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm := rfl
  have hg_int : IntegrableOn g (Metric.closedBall c r) volume := by
    rw [← hmp.map_eq, integrableOn_map_equiv]
    simpa only [hcomp, closedCube_def, MeasurableEquiv.coe_toLp_symm] using hf_int
  refine ⟨hg_int, ?_⟩
  have heq1 : ENNReal.ofReal (∫ y in closedCube c r, |f y| ^ p ∂volume) =
      ∫⁻ y in closedCube c r, ‖f y‖ₑ ^ p ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.eNorm_eq_ofReal_abs]
  have heq2 : ENNReal.ofReal (∫ z in Metric.closedBall c r, g z ∂volume) =
      ∫⁻ z in Metric.closedBall c r, ‖(f ∘ WithLp.toLp 2) z‖ₑ ^ p ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.eNorm_eq_ofReal_abs]
  have hnn1 : 0 ≤ ∫ y in closedCube c r, |f y| ^ p ∂volume :=
    setIntegral_nonneg (measurableSet_closedCube c r) fun _ _ ↦ by positivity
  have hnn2 : 0 ≤ ∫ z in Metric.closedBall c r, g z ∂volume :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ by positivity
  have heq_enn : ENNReal.ofReal (∫ y in closedCube c r, |f y| ^ p ∂volume) =
      ENNReal.ofReal (∫ z in Metric.closedBall c r, g z ∂volume) := by
    rw [heq1, heq2, setLIntegral_closedCube_rpow_eq]
  have hto := congrArg ENNReal.toReal heq_enn
  rw [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hto
  exact hto

/-! ### 2. Morrey–$\mathrm{BMO}$ Interpolation (`L^{p,κ} ∩ BMO ⊆ L^{q,κ}`) -/

/-- Explicit $\kappa$-dependent embedding constant for the Morrey–$\mathrm{BMO}$ interpolation
inequality $L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n) \subseteq
L^{q,\kappa}(\mathbb{R}^n)$, combining the localized Calderón–Zygmund moment constant
`czBMOMomentConst p q n` on large cubes with the John–Nirenberg oscillation and dyadic
$\mathrm{BMO}$ average-telescoping constant on small cubes. -/
@[expose, nolint defsWithUnderscore]
noncomputable def morreyBMOConst (p q : ℝ) (n : ℕ) (κ : ℝ) : ℝ :=
  max ((czBMOMomentConst p q n) ^ (1 / q))
    (Real.exp (1 / q) * (2 : ℝ) ^ n * Real.exp 1 * (Real.Gamma (q + 1)) ^ (1 / q) +
      (1 + (2 : ℝ) ^ n) +
      (2 : ℝ) ^ n / (Real.exp 1 * (n : ℝ) * Real.log 2 * (1 - κ)) * q)

/-- Definitional unfolding of `morreyBMOConst`. -/
theorem morreyBMOConst_def (p q : ℝ) (n : ℕ) (κ : ℝ) :
    morreyBMOConst p q n κ =
      max ((czBMOMomentConst p q n) ^ (1 / q))
        (Real.exp (1 / q) * (2 : ℝ) ^ n * Real.exp 1 * (Real.Gamma (q + 1)) ^ (1 / q) +
          (1 + (2 : ℝ) ^ n) +
          (2 : ℝ) ^ n / (Real.exp 1 * (n : ℝ) * Real.log 2 * (1 - κ)) * q) :=
  rfl

/-- `morreyBMOConst p q n κ` is strictly positive whenever $0 < p < q$. -/
theorem morreyBMOConst_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) (n : ℕ) (κ : ℝ) :
    0 < morreyBMOConst p q n κ := by
  rw [morreyBMOConst_def]
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (czBMOMomentConst_pos hp hpq n) _) (le_max_left _ _)

private theorem ae_eq_zero_of_cubeMorreyNorm_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p κ : ℝ} (hp : 0 < p) (hf : MemCubeMorrey f p κ) (hzero : cubeMorreyNorm f p κ = 0) :
    f =ᵐ[volume] 0 := by
  have he0 : eCubeMorrey f p κ = 0 := by
    rw [← ofReal_cubeMorreyNorm hf, hzero, ENNReal.ofReal_zero]
  have hpow0 : eCubeMorreyPow f p κ = 0 := by
    rw [← eCubeMorrey_rpow_eq f hp κ, he0, ENNReal.zero_rpow_of_pos hp]
  have hcube (k : ℕ) : ∀ᵐ y ∂volume.restrict (closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1)),
      f y = 0 := by
    set Q := closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1)
    have hQ : IsAxisCube Q := isAxisCube_closedCube 0 (by positivity)
    have hv_ne : (volume Q) ^ (-κ) ≠ 0 := (ENNReal.rpow_pos hQ.volume_pos hQ.volume_ne_top).ne'
    have hle := (le_eCubeMorreyPow f p κ hQ).trans_eq hpow0
    have hint0 : ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume = 0 := by
      rcases mul_eq_zero.1 (le_antisymm hle zero_le) with h | h
      · exact absurd h hv_ne
      · exact h
    have hae_pow := (lintegral_eq_zero_iff'
      (hf.aestronglyMeasurable.aemeasurable.restrict.eNorm.pow_const p)).1 hint0
    filter_upwards [hae_pow] with y hy
    have henorm0 : ‖f y‖ₑ = 0 := by
      by_contra hne
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hne) eNorm_ne_top).ne' hy
    exact eNorm_eq_zero.1 henorm0
  have huniv : (⋃ k : ℕ, closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1)) = Set.univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (dist y.ofLp 0)
    refine ⟨k, ?_⟩
    rw [closedCube_def, mem_preimage, mem_closedBall]
    exact hk.trans (by linarith)
  have hall := (ae_restrict_iUnion_iff
    (fun k : ℕ ↦ closedCube (0 : Fin n → ℝ) ((k : ℝ) + 1)) (fun y ↦ f y = 0)).2 hcube
  rwa [huniv, Measure.restrict_univ] at hall

private theorem memCubeMorrey_inter_bmo_small_cube {n : ℕ} (hn : 1 ≤ n) {p q κ : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hκ : κ < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MemCubeMorrey f p κ) (hfbmo : MemCubeBMO f) (hA_pos : 0 < cubeMorreyNorm f p κ)
    (hM_pos : 0 < cubeBMONorm f) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hsmall : volume.real (closedCube c r) <
      (cubeMorreyNorm f p κ / cubeBMONorm f) ^ (p / (1 - κ))) :
    (volume (closedCube c r)) ^ (-κ) * ∫⁻ y in closedCube c r, ‖f y‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal ((morreyBMOConst p q n κ *
        (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q)) ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hq1 : 1 ≤ q := hp.trans hpq.le
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)
  set A : ℝ := cubeMorreyNorm f p κ
  set M : ℝ := cubeBMONorm f
  let g : (Fin n → ℝ) → ℝ := f ∘ WithLp.toLp 2
  have hg_bmo : TauCeti.MemBMO g volume := (memCubeBMO_iff_memBMO_comp_toLp f).1 hfbmo
  have hg_M : (TauCeti.bmoSeminorm g volume).toReal = M := by
    simp only [M, cubeBMONorm_def, eCubeBMO_eq_bmoSeminorm, g]
  set V₀ : ℝ := (A / M) ^ (p / (1 - κ))
  have hV₀_pos : 0 < V₀ := Real.rpow_pos_of_pos (div_pos hA_pos hM_pos) _
  have hV₀_ident : V₀ ^ (κ - 1) * A ^ p = M ^ p := by
    simp only [V₀]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : (p / (1 - κ)) * (κ - 1) = -p := by field_simp [h1κ.ne']; ring
    rw [hexp, Real.rpow_neg (by positivity), Real.div_rpow hA_pos.le hM_pos.le, inv_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos p).ne']
  set Q₀ := closedCube c r
  set B₀ := Metric.closedBall c r
  have hQ₀ : IsAxisCube Q₀ := isAxisCube_closedCube c hr
  have hvQ₀ : volume Q₀ = ENNReal.ofReal ((2 * r) ^ n) := volume_closedCube c hr.le
  have hvB₀ : volume B₀ = ENNReal.ofReal ((2 * r) ^ n) := by
    simpa [B₀] using Real.volume_pi_closedBall c hr.le
  have hv_real : volume.real Q₀ = (2 * r) ^ n := by
    rw [measureReal_def, hvQ₀, ENNReal.toReal_ofReal (by positivity)]
  have hv_pos : 0 < volume.real Q₀ := hQ₀.volumeReal_pos
  set R_target : ℝ := morreyBMOConst p q n κ * A ^ (p / q) * M ^ (1 - p / q)
  have hC_pos : 0 < morreyBMOConst p q n κ := morreyBMOConst_pos hp0 hpq n κ
  have hR_pos : 0 < R_target := by positivity
  set t : ℝ := V₀ / volume.real Q₀
  have ht1 : 1 < t := (one_lt_div hv_pos).2 hsmall
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnlog2_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
  set m : ℕ := ⌈Real.log t / ((n : ℝ) * Real.log 2)⌉₊
  have hm_ge : Real.log t / ((n : ℝ) * Real.log 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 1 + Real.log t / ((n : ℝ) * Real.log 2) := by
    have hlt := Nat.ceil_lt_add_one (div_nonneg (Real.log_pos ht1).le hnlog2_pos.le)
    linarith
  set r_m : ℝ := (2 : ℝ) ^ m * r
  have hr_m : 0 < r_m := by positivity
  set Q_m := closedCube c r_m
  set B_m := Metric.closedBall c r_m
  have hQ_m : IsAxisCube Q_m := isAxisCube_closedCube c hr_m
  have hvQm_ge : V₀ ≤ volume.real Q_m := by
    have hvQm : volume.real Q_m = (2 : ℝ) ^ ((n : ℝ) * (m : ℝ)) * volume.real Q₀ := by
      rw [measureReal_def, volume_closedCube c hr_m.le, ENNReal.toReal_ofReal (by positivity),
        hv_real]
      have h2m : ((2 : ℝ) ^ m) ^ n = (2 : ℝ) ^ ((n : ℝ) * (m : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast 2 (m * n)]
        congr 1; push_cast; ring
      calc (2 * ((2 : ℝ) ^ m * r)) ^ n
          = (((2 : ℝ) ^ m) ^ n) * (2 * r) ^ n := by ring
        _ = (2 : ℝ) ^ ((n : ℝ) * (m : ℝ)) * (2 * r) ^ n := by rw [h2m]
    have ht_le : t ≤ (2 : ℝ) ^ ((n : ℝ) * (m : ℝ)) := by
      have hlog_le : Real.log t ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (m : ℝ))) := by
        rw [Real.log_rpow two_pos]
        have h := (div_le_iff₀ hnlog2_pos).1 hm_ge
        linarith
      exact (Real.log_le_log_iff (zero_lt_one.trans ht1) (by positivity)).1 hlog_le
    rw [hvQm]
    calc V₀ = t * volume.real Q₀ := (div_mul_cancel₀ V₀ hv_pos.ne').symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (m : ℝ)) * volume.real Q₀ :=
          mul_le_mul_of_nonneg_right ht_le hv_pos.le
  have havg_Bm : |⨍ z in B_m, g z ∂volume| ≤ M := by
    have hholder := TauCeti.enorm_setAverage_rpow_le (mu := volume) (f := g) (s := B_m) hp
    have hvBm : volume B_m = volume Q_m := by
      rw [volume_closedCube c hr_m.le]
      simpa [B_m] using Real.volume_pi_closedBall c hr_m.le
    have hmorrey_m : ∫⁻ z in B_m, ‖g z‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal ((volume.real Q_m) ^ κ * A ^ p) := by
      rw [← setLIntegral_closedCube_rpow_eq f c r_m p]
      have hle := le_eCubeMorreyPow f p κ hQ_m
      have hv_neg : (volume Q_m) ^ (-κ) = ENNReal.ofReal ((volume.real Q_m) ^ (-κ)) := by
        rw [← ENNReal.ofReal_rpow_of_pos hQ_m.volumeReal_pos, measureReal_def,
          ENNReal.ofReal_toReal hQ_m.volume_ne_top]
      have heA : eCubeMorreyPow f p κ = ENNReal.ofReal (A ^ p) := by
        rw [← eCubeMorrey_rpow_eq f hp0 κ, ← ofReal_cubeMorreyNorm hfp,
          ENNReal.ofReal_rpow_of_pos hA_pos]
      rw [hv_neg, heA] at hle
      have hmul := mul_le_mul_right hle (ENNReal.ofReal ((volume.real Q_m) ^ κ))
      refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
      · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hQ_m.volumeReal_pos, add_neg_cancel, Real.rpow_zero,
          ENNReal.ofReal_one, one_mul]
      · rw [← ENNReal.ofReal_mul (by positivity)]
    have hbound_enorm : ‖⨍ z in B_m, g z ∂volume‖ₑ ^ p ≤ ENNReal.ofReal (M ^ p) := by
      refine hholder.trans ?_
      rw [hvBm]
      have hvQm_inv : (volume Q_m)⁻¹ = ENNReal.ofReal ((volume.real Q_m) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hQ_m.volumeReal_pos, measureReal_def,
          ENNReal.ofReal_toReal hQ_m.volume_ne_top]
      calc (volume Q_m)⁻¹ * ∫⁻ z in B_m, ‖g z‖ₑ ^ p ∂volume
          ≤ ENNReal.ofReal ((volume.real Q_m) ^ (-1 : ℝ)) *
              ENNReal.ofReal ((volume.real Q_m) ^ κ * A ^ p) := by
            rw [hvQm_inv]
            exact mul_le_mul_right hmorrey_m _
        _ = ENNReal.ofReal ((volume.real Q_m) ^ (κ - 1) * A ^ p) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
              ← Real.rpow_add hQ_m.volumeReal_pos]
            congr 1
            rw [show -1 + κ = κ - 1 by ring]
        _ ≤ ENNReal.ofReal (V₀ ^ (κ - 1) * A ^ p) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact Real.rpow_le_rpow_of_nonpos hV₀_pos hvQm_ge (by linarith)
        _ = ENNReal.ofReal (M ^ p) := by rw [hV₀_ident]
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      at hbound_enorm
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) hM_pos.le hp0).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound_enorm)
  set avg₀ : ℝ := ⨍ z in B₀, g z ∂volume
  have havg_B0 : |avg₀| ≤
      ((1 + (2 : ℝ) ^ n) + (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) * M := by
    have htele := abs_setAverage_closedBall_sub_le hg_bmo c hr m
    rw [hg_M] at htele
    have htri : |avg₀| ≤ |avg₀ - ⨍ z in B_m, g z ∂volume| + |⨍ z in B_m, g z ∂volume| := by
      simpa using abs_add_le (avg₀ - ⨍ z in B_m, g z ∂volume) (⨍ z in B_m, g z ∂volume)
    calc |avg₀|
        ≤ (m : ℝ) * (2 : ℝ) ^ n * M + M := by linarith
      _ ≤ (1 + Real.log t / ((n : ℝ) * Real.log 2)) * (2 : ℝ) ^ n * M + M := by gcongr
      _ = ((1 + (2 : ℝ) ^ n) + (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) * M := by ring
  set q_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hq_enn_ne0 : q_enn ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hg_meas : AEStronglyMeasurable g (volume.restrict B₀) :=
    hg_bmo.locallyIntegrable.aestronglyMeasurable.restrict
  have hmink : MeasureTheory.eLpNorm g q_enn (volume.restrict B₀) ≤
      MeasureTheory.eLpNorm (fun z ↦ g z - avg₀) q_enn (volume.restrict B₀) +
        MeasureTheory.eLpNorm (fun _ ↦ avg₀) q_enn (volume.restrict B₀) := by
    have hadd : g = (fun z ↦ g z - avg₀) + (fun _ ↦ avg₀) :=
      funext fun z ↦ (sub_add_cancel (g z) avg₀).symm
    nth_rw 1 [hadd]
    exact MeasureTheory.eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq1)
  have heLp_eq (h : (Fin n → ℝ) → ℝ) (hm : AEStronglyMeasurable h (volume.restrict B₀)) :
      MeasureTheory.eLpNorm h q_enn (volume.restrict B₀) =
        (∫⁻ z in B₀, ‖h z‖ₑ ^ q ∂volume) ^ (1 / q) := by
    rw [MeasureTheory.eLpNorm_eq_eLpNorm' hq_enn_ne0 ENNReal.ofReal_ne_top hm,
      MeasureTheory.eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le, one_div]
  set K_osc : ℝ := Real.exp (1 / q) * (2 : ℝ) ^ n * Real.exp 1 * (Real.Gamma (q + 1)) ^ (1 / q)
  have hosc_bound : MeasureTheory.eLpNorm (fun z ↦ g z - avg₀) q_enn (volume.restrict B₀) ≤
      ENNReal.ofReal (K_osc * M) * (volume B₀) ^ (1 / q) := by
    have hlhs := heLp_eq (fun z ↦ g z - avg₀) (hg_meas.sub aestronglyMeasurable_const)
    rw [hlhs]
    have hJN := setLIntegral_sub_setAverage_closedBall_rpow_le_of_memBMO hg_bmo c r hq0
    change ∫⁻ x in B₀, ‖g x - avg₀‖ₑ ^ q ∂volume ≤ _ at hJN
    rw [hg_M] at hJN
    refine (ENNReal.rpow_le_rpow hJN (one_div_nonneg.2 hq0.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq0.le)]
    congr 2
    simp only [K_osc]
    rw [Real.mul_rpow (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le,
      Real.mul_rpow (Real.exp_pos _).le (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.exp_mul, one_mul]
    ring
  have hconst_bound : MeasureTheory.eLpNorm (fun _ ↦ avg₀) q_enn (volume.restrict B₀) ≤
      ENNReal.ofReal (((1 + (2 : ℝ) ^ n) +
        (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) * M) * (volume B₀) ^ (1 / q) := by
    rw [heLp_eq _ aestronglyMeasurable_const, setLIntegral_const,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
      Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal havg_B0) _
  have hv_eq : volume B₀ = volume Q₀ := hvB₀.trans hvQ₀.symm
  have hq_root : ((volume Q₀) ^ (-κ) * ∫⁻ y in Q₀, ‖f y‖ₑ ^ q ∂volume) ^ (1 / q) ≤
      ENNReal.ofReal R_target := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
      setLIntegral_closedCube_rpow_eq f c r q, ← heLp_eq g hg_meas]
    calc ((volume Q₀) ^ (-κ)) ^ (1 / q) * MeasureTheory.eLpNorm g q_enn (volume.restrict B₀)
        ≤ ((volume Q₀) ^ (-κ)) ^ (1 / q) *
            ((ENNReal.ofReal (K_osc * M) +
              ENNReal.ofReal (((1 + (2 : ℝ) ^ n) +
                (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) * M)) *
              (volume Q₀) ^ (1 / q)) := by
          refine mul_le_mul_right ?_ _
          rw [← hv_eq, add_mul]
          exact hmink.trans (add_le_add hosc_bound hconst_bound)
      _ = ENNReal.ofReal (((K_osc + (1 + (2 : ℝ) ^ n)) +
            (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) * M *
            (volume.real Q₀) ^ ((1 - κ) / q)) := by
          have hlog_pos : 0 < Real.log t := Real.log_pos ht1
          have hv_prod : ((volume Q₀) ^ (-κ)) ^ (1 / q) * (volume Q₀) ^ (1 / q) =
              ENNReal.ofReal ((volume.real Q₀) ^ ((1 - κ) / q)) := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hQ₀.volume_ne_zero
              hQ₀.volume_ne_top, ← ENNReal.ofReal_rpow_of_pos hv_pos, measureReal_def,
              ENNReal.ofReal_toReal hQ₀.volume_ne_top]
            congr 2; ring
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            mul_left_comm _ _ ((volume Q₀) ^ (1 / q)), hv_prod,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal R_target := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hv_t : (volume.real Q₀) ^ ((1 - κ) / q) =
              (A / M) ^ (p / q) * t ^ (-((1 - κ) / q)) := by
            have hQt : volume.real Q₀ = V₀ * t⁻¹ := by
              simp only [t]
              field_simp [hv_pos.ne', hV₀_pos.ne']
            rw [hQt, Real.mul_rpow hV₀_pos.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 1
            simp only [V₀]
            rw [← Real.rpow_mul (by positivity)]
            congr 1
            field_simp [h1κ.ne']
          have hMA : M * (A / M) ^ (p / q) = A ^ (p / q) * M ^ (1 - p / q) := by
            rw [Real.div_rpow hA_pos.le hM_pos.le]
            have hM_split : M = M ^ (p / q) * M ^ (1 - p / q) := by
              rw [← Real.rpow_add hM_pos, add_sub_cancel, Real.rpow_one]
            nth_rw 1 [hM_split]
            field_simp [(Real.rpow_pos_of_pos hM_pos (p / q)).ne']
          have ht_le1 : t ^ (-((1 - κ) / q)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos ht1.le (neg_nonpos.2 (by positivity))
          have ht_log := rpow_neg_mul_log_le (α := (1 - κ) / q) (by positivity) ht1.le
          have hcoef_le : ((K_osc + (1 + (2 : ℝ) ^ n)) +
                (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) *
              t ^ (-((1 - κ) / q)) ≤ morreyBMOConst p q n κ := by
            refine le_trans ?_ (le_max_right _ _)
            calc ((K_osc + (1 + (2 : ℝ) ^ n)) +
                    (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) *
                  t ^ (-((1 - κ) / q))
                = (K_osc + (1 + (2 : ℝ) ^ n)) * t ^ (-((1 - κ) / q)) +
                    (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) *
                      (t ^ (-((1 - κ) / q)) * Real.log t) := by ring
              _ ≤ (K_osc + (1 + (2 : ℝ) ^ n)) * 1 +
                    (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) *
                      (Real.exp 1 * ((1 - κ) / q))⁻¹ := by
                  have hlog_nn : 0 ≤ Real.log t := (Real.log_pos ht1).le
                  gcongr
              _ = K_osc + (1 + (2 : ℝ) ^ n) +
                    (2 : ℝ) ^ n / (Real.exp 1 * (n : ℝ) * Real.log 2 * (1 - κ)) * q := by
                  field_simp [(Real.exp_pos 1).ne', hn_pos.ne', hlog2_pos.ne', h1κ.ne', hq0.ne']
          rw [hv_t]
          calc ((K_osc + (1 + (2 : ℝ) ^ n)) +
                  (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) * M *
                ((A / M) ^ (p / q) * t ^ (-((1 - κ) / q)))
              = (((K_osc + (1 + (2 : ℝ) ^ n)) +
                  (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) *
                  t ^ (-((1 - κ) / q))) * (M * (A / M) ^ (p / q)) := by ring
            _ = (((K_osc + (1 + (2 : ℝ) ^ n)) +
                  (2 : ℝ) ^ n / ((n : ℝ) * Real.log 2) * Real.log t) *
                  t ^ (-((1 - κ) / q))) * (A ^ (p / q) * M ^ (1 - p / q)) := by rw [hMA]
            _ ≤ morreyBMOConst p q n κ * (A ^ (p / q) * M ^ (1 - p / q)) :=
                mul_le_mul_of_nonneg_right hcoef_le (by positivity)
            _ = R_target := by simp only [R_target]; ring
  have hrpow_q := ENNReal.rpow_le_rpow hq_root hq0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hR_pos] at hrpow_q
  exact hrpow_q

/-- **Morrey–$\mathrm{BMO}$ interpolation**: for $n \ge 1$, $1 \le p < q$, and $\kappa < 1$, every
$f \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ belongs to
$L^{q,\kappa}(\mathbb{R}^n)$ and satisfies
$\|f\|_{L^{q,\kappa}} \le \mathrm{morreyBMOConst}(p, q, n, \kappa) \,
\|f\|_{L^{p,\kappa}}^{p/q} \, \|f\|_{\mathrm{BMO}}^{1 - p/q}$. -/
theorem memCubeMorrey_and_norm_le_of_inter_bmo {n : ℕ} (hn : 1 ≤ n) {p q κ : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hκ : κ < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfp : MemCubeMorrey f p κ) (hfbmo : MemCubeBMO f) :
    MemCubeMorrey f q κ ∧
      cubeMorreyNorm f q κ ≤
        morreyBMOConst p q n κ * (cubeMorreyNorm f p κ) ^ (p / q) *
          (cubeBMONorm f) ^ (1 - p / q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans hpq
  have hq1 : 1 ≤ q := hp.trans hpq.le
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ
  have hC_pos : 0 < morreyBMOConst p q n κ := morreyBMOConst_pos hp0 hpq n κ
  set A : ℝ := cubeMorreyNorm f p κ
  set M : ℝ := cubeBMONorm f
  rcases eq_or_lt_of_le (cubeBMONorm_nonneg f) with hM0 | hM_pos
  · have hae0 := ae_eq_zero_of_memCubeMorrey_of_bmo_eq_zero hn hp hκ hfp hfbmo hM0.symm
    refine ⟨(memCubeMorrey_zero hq0 κ).congr_ae hae0.symm, ?_⟩
    rw [cubeMorreyNorm_congr_ae hae0, cubeMorreyNorm_zero hq0]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (cubeMorreyNorm_nonneg _ _ _) _))
      (Real.rpow_nonneg (cubeBMONorm_nonneg _) _)
  rcases eq_or_lt_of_le (cubeMorreyNorm_nonneg f p κ) with hA0 | hA_pos
  · have hae0 := ae_eq_zero_of_cubeMorreyNorm_eq_zero hp0 hfp hA0.symm
    refine ⟨(memCubeMorrey_zero hq0 κ).congr_ae hae0.symm, ?_⟩
    rw [cubeMorreyNorm_congr_ae hae0, cubeMorreyNorm_zero hq0]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (cubeMorreyNorm_nonneg _ _ _) _))
      (Real.rpow_nonneg (cubeBMONorm_nonneg _) _)
  let g : (Fin n → ℝ) → ℝ := f ∘ WithLp.toLp 2
  have hg_bmo : TauCeti.MemBMO g volume := (memCubeBMO_iff_memBMO_comp_toLp f).1 hfbmo
  have hg_M : (TauCeti.bmoSeminorm g volume).toReal = M := by
    simp only [M, cubeBMONorm_def, eCubeBMO_eq_bmoSeminorm, g]
  set V₀ : ℝ := (A / M) ^ (p / (1 - κ))
  have hV₀_pos : 0 < V₀ := Real.rpow_pos_of_pos (div_pos hA_pos hM_pos) _
  have hV₀_ident : V₀ ^ (κ - 1) * A ^ p = M ^ p := by
    simp only [V₀]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : (p / (1 - κ)) * (κ - 1) = -p := by field_simp [h1κ.ne']; ring
    rw [hexp, Real.rpow_neg (by positivity), Real.div_rpow hA_pos.le hM_pos.le, inv_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos p).ne']
  set R_target : ℝ := morreyBMOConst p q n κ * A ^ (p / q) * M ^ (1 - p / q)
  have hR_pos : 0 < R_target := by positivity
  have hR_pow : R_target ^ q = (morreyBMOConst p q n κ) ^ q * A ^ p * M ^ (q - p) := by
    simp only [R_target]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC_pos.le (by positivity),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hM_pos.le,
      div_mul_cancel₀ p hq0.ne', sub_mul, one_mul, div_mul_cancel₀ p hq0.ne']
  have hpow : eCubeMorreyPow f q κ ≤ ENNReal.ofReal (R_target ^ q) := by
    rw [eCubeMorreyPow_eq_iSup_closedCube]
    refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    set Q₀ := closedCube c r
    set B₀ := Metric.closedBall c r
    have hQ₀ : IsAxisCube Q₀ := isAxisCube_closedCube c hr
    have hvQ₀ : volume Q₀ = ENNReal.ofReal ((2 * r) ^ n) := volume_closedCube c hr.le
    have hvB₀ : volume B₀ = ENNReal.ofReal ((2 * r) ^ n) := by
      simpa [B₀] using Real.volume_pi_closedBall c hr.le
    have hv_real : volume.real Q₀ = (2 * r) ^ n := by
      rw [measureReal_def, hvQ₀, ENNReal.toReal_ofReal (by positivity)]
    have hvB_real : volume.real B₀ = volume.real Q₀ := by
      rw [measureReal_def, hvB₀, hv_real, ENNReal.toReal_ofReal (by positivity)]
    have hv_pos : 0 < volume.real Q₀ := hQ₀.volumeReal_pos
    rcases le_or_gt V₀ (volume.real Q₀) with hlarge | hsmall
    · obtain ⟨hg_p, hint_eq⟩ := setIntegral_closedCube_abs_rpow_eq hp hfp c hr
      have hmorrey_p := setIntegral_rpow_le_cubeMorreyNorm hp hfp hQ₀
      have havg : (volume.real B₀)⁻¹ * ∫ z in B₀, |g z| ^ p ∂volume ≤
          ((TauCeti.bmoSeminorm g volume).toReal) ^ p := by
        rw [hvB_real, ← hint_eq, hg_M]
        have h1 : (volume.real Q₀)⁻¹ * ∫ y in Q₀, |f y| ^ p ∂volume =
            (volume.real Q₀) ^ (κ - 1) *
              ((volume.real Q₀) ^ (-κ) * ∫ y in Q₀, |f y| ^ p ∂volume) := by
          rw [← mul_assoc, ← Real.rpow_add hv_pos]
          have hexp : κ - 1 + -κ = -1 := by ring
          rw [hexp, Real.rpow_neg_one]
        rw [h1]
        calc (volume.real Q₀) ^ (κ - 1) *
              ((volume.real Q₀) ^ (-κ) * ∫ y in Q₀, |f y| ^ p ∂volume)
            ≤ V₀ ^ (κ - 1) * A ^ p := by
              refine mul_le_mul ?_ hmorrey_p (mul_nonneg (by positivity)
                (setIntegral_nonneg hQ₀.measurableSet fun _ _ ↦ by positivity)) (by positivity)
              exact Real.rpow_le_rpow_of_nonpos hV₀_pos hlarge (by linarith)
          _ = M ^ p := hV₀_ident
      have hcz := setLIntegral_closedBall_rpow_le_czBMOMomentConst_of_avg_le hn hp hpq hr
        hg_bmo hg_p havg
      rw [← setLIntegral_closedCube_rpow_eq f c r q, ← hint_eq, hg_M] at hcz
      have hvol_neg : (volume Q₀) ^ (-κ) = ENNReal.ofReal ((volume.real Q₀) ^ (-κ)) := by
        rw [← ENNReal.ofReal_rpow_of_pos hv_pos, measureReal_def,
          ENNReal.ofReal_toReal hQ₀.volume_ne_top]
      have hcz_le : czBMOMomentConst p q n ≤ (morreyBMOConst p q n κ) ^ q := by
        have h1 : (czBMOMomentConst p q n) ^ (1 / q) ≤ morreyBMOConst p q n κ :=
          le_max_left _ _
        have h2 := Real.rpow_le_rpow
          (Real.rpow_nonneg (czBMOMomentConst_pos hp0 hpq n).le _) h1 hq0.le
        rwa [← Real.rpow_mul (czBMOMomentConst_pos hp0 hpq n).le, one_div_mul_cancel hq0.ne',
          Real.rpow_one] at h2
      calc (volume Q₀) ^ (-κ) * ∫⁻ y in Q₀, ‖f y‖ₑ ^ q ∂volume
          ≤ ENNReal.ofReal ((volume.real Q₀) ^ (-κ)) *
              ENNReal.ofReal (czBMOMomentConst p q n *
                (∫ y in Q₀, |f y| ^ p ∂volume) * M ^ (q - p)) := by
            rw [hvol_neg]
            exact mul_le_mul_right hcz _
        _ = ENNReal.ofReal (czBMOMomentConst p q n *
              ((volume.real Q₀) ^ (-κ) * ∫ y in Q₀, |f y| ^ p ∂volume) * M ^ (q - p)) := by
            have h1nn : 0 ≤ (volume.real Q₀) ^ (-κ) := by positivity
            rw [← ENNReal.ofReal_mul h1nn]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((morreyBMOConst p q n κ) ^ q * A ^ p * M ^ (q - p)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hIp_nn : 0 ≤ (volume.real Q₀) ^ (-κ) * ∫ y in Q₀, |f y| ^ p ∂volume :=
              mul_nonneg (by positivity)
                (setIntegral_nonneg hQ₀.measurableSet fun _ _ ↦ by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hcz_le hmorrey_p hIp_nn (by positivity))
              (Real.rpow_nonneg hM_pos.le _)
        _ = ENNReal.ofReal (R_target ^ q) := by rw [hR_pow]
    · exact memCubeMorrey_inter_bmo_small_cube hn hp hpq hκ hfp hfbmo hA_pos hM_pos c hr hsmall
  have hmorrey : eCubeMorrey f q κ ≤ ENNReal.ofReal R_target := by
    rw [eCubeMorrey_def]
    refine (ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hq0.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq0.le),
      ← Real.rpow_mul hR_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  refine ⟨(memCubeMorrey_iff_aestronglyMeasurable hq1).2
      ⟨hfp.aestronglyMeasurable, hmorrey.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [cubeMorreyNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmorrey).trans_eq
    (ENNReal.toReal_ofReal hR_pos.le)

/-! ### 3. Linear Growth $\mathcal{O}(q)$ and Sharpness as $q \to \infty$ -/

/-- **Uniform linear upper bound on `morreyBMOConst`**: for $n \ge 1$ and $\kappa < 1$, there exists
a constant $C > 0$ depending only on $(n, \kappa)$ such that
$\mathrm{morreyBMOConst}(p, q, n, \kappa) \le C q$ whenever $1 \le p$ and $p + 1 \le q$. -/
theorem exists_morreyBMOConst_le_mul_q {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : κ < 1) :
    ∃ C > 0, ∀ {p q : ℝ}, 1 ≤ p → p + 1 ≤ q → morreyBMOConst p q n κ ≤ C * q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ
  set C₁ : ℝ := 3 * (2 : ℝ) ^ (n + 1) * Real.exp 2
  set K₃ : ℝ := (2 : ℝ) ^ n / (Real.exp 1 * (n : ℝ) * Real.log 2 * (1 - κ))
  have hK₃_pos : 0 < K₃ := div_pos (by positivity)
    (mul_pos (mul_pos (mul_pos (Real.exp_pos 1) hn_pos) (Real.log_pos one_lt_two)) h1κ)
  set C₂ : ℝ := 2 * (2 : ℝ) ^ n * (Real.exp 1) ^ 2 + (1 + (2 : ℝ) ^ n) + K₃
  refine ⟨C₁ + C₂, add_pos (by positivity) (by positivity), ?_⟩
  intro p q hp hpq1
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hqp1 : 1 ≤ q - p := by linarith
  have hbranch1 : (czBMOMomentConst p q n) ^ (1 / q) ≤ C₁ * q := by
    set B : ℝ := (2 : ℝ) ^ (n + 1) * Real.exp 2 * q
    have hB_ge1 : 1 ≤ (2 : ℝ) ^ (n + 1) * Real.exp 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ one_le_two
      have h2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by positivity)
      nlinarith
    have hterm1 : q / (q - p) ≤ B ^ q := by
      calc q / (q - p) ≤ q / 1 := div_le_div_of_nonneg_left hq0.le one_pos hqp1
        _ = q ^ (1 : ℝ) := by rw [div_one, Real.rpow_one]
        _ ≤ q ^ q := Real.rpow_le_rpow_of_exponent_le hq1 hq1
        _ ≤ B ^ q := Real.rpow_le_rpow hq0.le (le_mul_of_one_le_left hq0.le hB_ge1) hq0.le
    have hterm2 : (2 : ℝ) ^ ((n : ℝ) * q / p) ≤ B ^ q := by
      have hexp_le : (n : ℝ) * q / p ≤ (n : ℝ) * q := div_le_self (by positivity) hp
      calc (2 : ℝ) ^ ((n : ℝ) * q / p)
          ≤ (2 : ℝ) ^ ((n : ℝ) * q) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
        _ = ((2 : ℝ) ^ n * 1 * 1) ^ q := by
            rw [mul_one, mul_one, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two]
        _ ≤ B ^ q := by
            refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
            simp only [B]
            have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.le_succ n)
            have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by positivity)
            exact mul_le_mul (mul_le_mul h2le he2 zero_le_one (by positivity)) hq1 zero_le_one
              (by positivity)
    have hterm3 : (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
        Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1) ≤ B ^ q := by
      have ha_le1 : ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp)
        have h2ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) :=
          Real.one_le_rpow one_le_two (by positivity)
        have hege1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      have hexp_le : Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1) ≤
          (Real.exp 2) ^ q := by
        rw [← Real.exp_mul]
        exact Real.exp_le_exp.2 (by linarith)
      have hgam_le : Real.Gamma (q + 1) ≤ (2 * q) ^ q := by
        refine (gamma_add_one_le_two_mul_rpow hq0).trans ?_
        rw [Real.mul_rpow zero_le_two hq0.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le one_le_two hq1
      calc (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
              Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1)
          ≤ ((2 : ℝ) ^ n) ^ q * (2 * q) ^ q * (Real.exp 2) ^ q := by
            have h2eq : (2 : ℝ) ^ ((n : ℝ) * q) = ((2 : ℝ) ^ n) ^ q := by
              rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two]
            rw [h2eq]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hgam_le (by positivity))
              hexp_le (by positivity) (by positivity)
        _ = B ^ q := by
            simp only [B]
            calc ((2 : ℝ) ^ n) ^ q * (2 * q) ^ q * (Real.exp 2) ^ q
                = (((2 : ℝ) ^ n) ^ q * (2 : ℝ) ^ q) * (Real.exp 2) ^ q * q ^ q := by
                  rw [Real.mul_rpow zero_le_two hq0.le]; ring
              _ = ((2 : ℝ) ^ (n + 1)) ^ q * (Real.exp 2) ^ q * q ^ q := by
                  rw [← Real.mul_rpow (pow_nonneg zero_le_two n) zero_le_two, ← pow_succ]
              _ = ((2 : ℝ) ^ (n + 1) * Real.exp 2 * q) ^ q := by
                  rw [← Real.mul_rpow (pow_nonneg zero_le_two (n + 1)) (Real.exp_pos 2).le,
                    ← Real.mul_rpow (by positivity) hq0.le]
    have hcz_le : czBMOMomentConst p q n ≤ (C₁ * q) ^ q := by
      rw [czBMOMomentConst_def]
      have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ q := by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ ≤ (3 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
      calc q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
              (2 : ℝ) ^ ((n : ℝ) * q) * Real.Gamma (q + 1) *
                Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * Real.exp 1)⁻¹ + q + 1)
          ≤ B ^ q + B ^ q + B ^ q := add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = 3 * B ^ q := by ring
        _ ≤ (3 : ℝ) ^ q * B ^ q := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (C₁ * q) ^ q := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; simp only [C₁, B]; ring
    have hrpow := Real.rpow_le_rpow (czBMOMomentConst_pos hp0 (by linarith) n).le
      hcz_le (one_div_nonneg.2 hq0.le)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at hrpow
  have hbranch2 : Real.exp (1 / q) * (2 : ℝ) ^ n * Real.exp 1 * (Real.Gamma (q + 1)) ^ (1 / q) +
      (1 + (2 : ℝ) ^ n) + K₃ * q ≤ C₂ * q := by
    have hexp_q : Real.exp (1 / q) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 ((div_le_one hq0).2 hq1)
    have hgam_q : (Real.Gamma (q + 1)) ^ (1 / q) ≤ 2 * q := by
      have h1 : Real.Gamma (q + 1) ≤ (2 * q) ^ q := by
        refine (gamma_add_one_le_two_mul_rpow hq0).trans ?_
        rw [Real.mul_rpow zero_le_two hq0.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le one_le_two hq1
      have h2 := Real.rpow_le_rpow (Real.Gamma_pos_of_pos (by positivity)).le h1
        (one_div_nonneg.2 hq0.le)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at h2
    have ht1 : Real.exp (1 / q) * (2 : ℝ) ^ n * Real.exp 1 * (Real.Gamma (q + 1)) ^ (1 / q) ≤
        2 * (2 : ℝ) ^ n * (Real.exp 1) ^ 2 * q := by
      calc Real.exp (1 / q) * (2 : ℝ) ^ n * Real.exp 1 * (Real.Gamma (q + 1)) ^ (1 / q)
          ≤ Real.exp 1 * (2 : ℝ) ^ n * Real.exp 1 * (2 * q) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_q (by positivity)) (by positivity))
              hgam_q (by positivity) (by positivity)
        _ = 2 * (2 : ℝ) ^ n * (Real.exp 1) ^ 2 * q := by ring
    have ht2 : 1 + (2 : ℝ) ^ n ≤ (1 + (2 : ℝ) ^ n) * q :=
      le_mul_of_one_le_right (by positivity) hq1
    simp only [C₂]
    linarith
  rw [morreyBMOConst_def]
  refine max_le ?_ ?_
  · exact hbranch1.trans (by nlinarith [show 0 ≤ C₂ from by positivity])
  · exact hbranch2.trans (by nlinarith [show 0 ≤ C₁ from by positivity])

/-- **Asymptotic $\mathcal{O}(q)$ bound on `morreyBMOConst`**: for fixed $n \ge 1$, $p \ge 1$, and
$\kappa < 1$, `fun q ↦ morreyBMOConst p q n κ` is $\mathcal{O}(q)$ as $q \to \infty$. -/
theorem isBigO_morreyBMOConst_atTop {n : ℕ} (hn : 1 ≤ n) {p κ : ℝ} (hp : 1 ≤ p) (hκ : κ < 1) :
    (fun q : ℝ ↦ morreyBMOConst p q n κ) =O[atTop] (fun q : ℝ ↦ q) := by
  obtain ⟨C, _, hC⟩ := exists_morreyBMOConst_le_mul_q hn hκ
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (p + 1)] with q hq
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpq : p < q := by linarith
  have hq0 : 0 < q := hp0.trans hpq
  rw [Real.norm_of_nonneg (morreyBMOConst_pos hp0 hpq n κ).le, Real.norm_of_nonneg hq0.le]
  exact hC hp hq

/-- **Sharpness of linear $\mathcal{O}(q)$ growth in Morrey–$\mathrm{BMO}$ interpolation**: for
$n \ge 1$, $1 \le p$, and $0 \le \kappa < 1$, there exist
$f \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ and $c > 0$ with
$\|f\|_{L^{p,\kappa}} > 0$ and $\|f\|_{\mathrm{BMO}} > 0$ such that
$c \, q \, \|f\|_{L^{p,\kappa}}^{p/q} \, \|f\|_{\mathrm{BMO}}^{1 - p/q} \le \|f\|_{L^{q,\kappa}}$
for every $q > p$. -/
theorem exists_memCubeMorrey_inter_bmo_norm_ge_mul_q {n : ℕ} (hn : 1 ≤ n) {p κ : ℝ}
    (hp : 1 ≤ p) (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      0 < c ∧ MemCubeMorrey f p κ ∧ MemCubeBMO f ∧
        0 < cubeMorreyNorm f p κ ∧ 0 < cubeBMONorm f ∧
        ∀ q : ℝ, p < q →
          c * q * (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q) ≤
            cubeMorreyNorm f q κ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hn |> Nat.pos_of_ne_zero)
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ₁
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -Real.log ‖x.ofLp‖
  have hf₀_bmo : MemCubeBMO f₀ := by
    have hlog : MemCubeBMO (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖x.ofLp‖) := by
      rw [memCubeBMO_iff_memBMO_comp_toLp]
      exact TauCeti.memBMO_log_norm
    exact hlog.neg
  let Φ : ℝ → ℝ := fun t ↦ max 0 t
  have hΦ_lip : LipschitzWith 1 Φ := LipschitzWith.id.const_max 0
  set f : EuclideanSpace ℝ (Fin n) → ℝ := Φ ∘ f₀
  have hfbmo : MemCubeBMO f := (hf₀_bmo.comp_lipschitzWith hΦ_lip).1
  have hf_meas : Measurable f :=
    (continuous_const.max continuous_id).measurable.comp
      ((Real.measurable_log.comp (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable).neg)
  have hsupp : Function.support f ⊆ closedCube (0 : Fin n → ℝ) 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [closedCube_def, mem_preimage, mem_closedBall, dist_zero_right, not_le] at hx_not
    have hlog_nn : 0 ≤ Real.log ‖x.ofLp‖ := Real.log_nonneg hx_not.le
    have hf0 : f x = 0 := max_eq_left (neg_nonpos.2 hlog_nn)
    exact hx hf0
  have hf_int : Integrable f volume := by
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact hfbmo.integrableOn_cube (isAxisCube_closedCube 0 one_pos)
  have hf_m10 : MemCubeMorrey f 1 0 := by
    rw [memCubeMorrey_zero_kappa_iff_memLp le_rfl, ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.2 hf_int
  have hf_mp0 : MemCubeMorrey f p 0 := by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · exact hf_m10
    · exact (memCubeMorrey_and_norm_le_of_inter_bmo hn le_rfl hp1 zero_lt_one hf_m10 hfbmo).1
  set s : ℝ := (p + 1) / (1 - κ)
  have hs_gt1 : 1 < s := by
    have h1κ_le1 : 1 - κ ≤ 1 := by linarith
    calc (1 : ℝ) < p + 1 := by linarith
      _ ≤ (p + 1) / (1 - κ) := (le_div_iff₀ h1κ).2 (by nlinarith)
  have hps : p ≤ s := by
    have h1κ_le1 : 1 - κ ≤ 1 := by linarith
    calc p ≤ p + 1 := by linarith
      _ ≤ s := (le_div_iff₀ h1κ).2 (by nlinarith)
  have hs0 : 0 < s := zero_lt_one.trans hs_gt1
  have hf_ms : MeasureTheory.MemLp f (ENNReal.ofReal s) volume :=
    (memCubeMorrey_zero_kappa_iff_memLp hs_gt1.le).1
      (memCubeMorrey_and_norm_le_of_inter_bmo hn le_rfl hs_gt1 zero_lt_one hf_m10 hfbmo).1
  have hfp : MemCubeMorrey f p κ := by
    refine (memCubeMorrey_iff_aestronglyMeasurable hp).2 ⟨hf_meas.aestronglyMeasurable, ?_⟩
    set K_bound : ℝ≥0∞ :=
      max (eCubeMorreyPow f p 0) ((MeasureTheory.eLpNorm f (ENNReal.ofReal s) volume) ^ p)
    have hK_fin : K_bound < ∞ :=
      max_lt (hf_mp0.eCubeMorreyPow_lt_top hp0)
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hf_ms.eLpNorm_ne_top)
    rw [eCubeMorrey_def]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le)
      ((eCubeMorreyPow_le_iff.2 fun Q hQ ↦ ?_).trans_lt hK_fin).ne
    rcases le_total 1 (volume Q) with hv_ge | hv_le
    · have hv_pow : (volume Q) ^ (-κ) ≤ 1 := by
        have h1 : (1 : ℝ≥0∞) ^ κ ≤ (volume Q) ^ κ := ENNReal.rpow_le_rpow hv_ge hκ₀
        rw [ENNReal.one_rpow] at h1
        have hinv : ((volume Q) ^ κ)⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.2 h1
        rwa [ENNReal.rpow_neg]
      have hQ0 := le_eCubeMorreyPow f p 0 hQ
      simp only [neg_zero, ENNReal.rpow_zero, one_mul] at hQ0
      exact (mul_le_mul' hv_pow hQ0).trans (by simp [K_bound])
    · have hholder := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict Q) (p := ENNReal.ofReal p) (q := ENNReal.ofReal s)
        (ENNReal.ofReal_le_ofReal hps) hf_meas.aestronglyMeasurable.restrict
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal hs0.le] at hholder
      have hrpow_p := ENNReal.rpow_le_rpow hholder hp0.le
      have heLp_p : (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Q)) ^ p =
          ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume := by
        have h := TauCeti.eLpNorm_rpow_eq_lintegral (μ := volume.restrict Q)
          (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
          hf_meas.aemeasurable.restrict.eNorm
        rwa [MeasureTheory.eLpNorm_eNorm f hf_meas.aestronglyMeasurable.restrict,
          ENNReal.toReal_ofReal hp0.le] at h
      rw [heLp_p, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul] at hrpow_p
      have heLp_mono : MeasureTheory.eLpNorm f (ENNReal.ofReal s) (volume.restrict Q) ≤
          MeasureTheory.eLpNorm f (ENNReal.ofReal s) volume :=
        MeasureTheory.eLpNorm_mono_measure f Measure.restrict_le_self
      have hexp_nn : 0 ≤ -κ + (1 / p - 1 / s) * p := by
        have h1 : (1 / p - 1 / s) * p = 1 - p / s := by field_simp [hp0.ne']
        have h2 : p / s ≤ 1 - κ := by
          simp only [s]
          rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      calc (volume Q) ^ (-κ) * ∫⁻ y in Q, ‖f y‖ₑ ^ p ∂volume
          ≤ (volume Q) ^ (-κ) *
              ((MeasureTheory.eLpNorm f (ENNReal.ofReal s) volume) ^ p *
                (volume Q) ^ ((1 / p - 1 / s) * p)) :=
            mul_le_mul_right (hrpow_p.trans
              (mul_le_mul_left (ENNReal.rpow_le_rpow heLp_mono hp0.le) _)) _
        _ = (MeasureTheory.eLpNorm f (ENNReal.ofReal s) volume) ^ p *
              (volume Q) ^ (-κ + (1 / p - 1 / s) * p) := by
            rw [mul_left_comm, ← ENNReal.rpow_add _ _ hQ.volume_ne_zero hQ.volume_ne_top,
              mul_comm]
        _ ≤ (MeasureTheory.eLpNorm f (ENNReal.ofReal s) volume) ^ p * 1 := by
            gcongr
            exact (ENNReal.rpow_le_rpow hv_le hexp_nn).trans_eq (ENNReal.one_rpow _)
        _ ≤ K_bound := by rw [mul_one]; exact le_max_right _ _
  have hA_pos : 0 < cubeMorreyNorm f p κ := by
    set Q_pos := openCube (fun _ : Fin n ↦ (1 : ℝ) / 4) (1 / 8)
    have hQ_pos : IsAxisCube Q_pos := isAxisCube_openCube _ (by positivity)
    have hpt : ∀ x ∈ Q_pos, ENNReal.ofReal (Real.log 2) ^ p ≤ ‖f x‖ₑ ^ p := by
      intro x hx
      simp only [Q_pos, openCube_def, mem_preimage, mem_ball] at hx
      rw [dist_pi_lt_iff (by positivity)] at hx
      let i₀ : Fin n := Classical.arbitrary (Fin n)
      have hi₀ := hx i₀
      rw [Real.dist_eq, abs_sub_lt_iff] at hi₀
      have hnorm_pos : 0 < ‖x.ofLp‖ := by
        have hpos_i0 : (0 : ℝ) < x.ofLp i₀ := by linarith
        refine lt_of_lt_of_le hpos_i0 ?_
        rw [← Real.norm_of_nonneg hpos_i0.le]
        exact norm_le_pi_norm x.ofLp i₀
      have hnorm_le : ‖x.ofLp‖ ≤ 1 / 2 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have hi := hx i
        rw [Real.dist_eq, abs_sub_lt_iff] at hi
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hlog_le : Real.log ‖x.ofLp‖ ≤ -Real.log 2 := by
        have h := Real.log_le_log hnorm_pos hnorm_le
        rwa [one_div, Real.log_inv] at h
      have hfx : Real.log 2 ≤ f x := le_max_of_le_right (by simp only [f₀]; linarith)
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_left 0 _)]
      exact ENNReal.ofReal_le_ofReal hfx
    have hpos_pow : 0 < eCubeMorreyPow f p κ := by
      refine lt_of_lt_of_le ?_ (le_eCubeMorreyPow f p κ hQ_pos)
      have hint_ge : ENNReal.ofReal (Real.log 2) ^ p * volume Q_pos ≤
          ∫⁻ x in Q_pos, ‖f x‖ₑ ^ p ∂volume := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hQ_pos.measurableSet hpt
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hint_ge _)
      exact ENNReal.mul_pos (ENNReal.rpow_pos hQ_pos.volume_pos hQ_pos.volume_ne_top).ne'
        (ENNReal.mul_pos
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two))
            ENNReal.ofReal_ne_top).ne' hQ_pos.volume_ne_zero).ne'
    have he_pos : 0 < eCubeMorrey f p κ :=
      ENNReal.rpow_pos hpos_pow (hfp.eCubeMorreyPow_lt_top hp0).ne
    exact ENNReal.toReal_pos he_pos.ne' hfp.eCubeMorrey_ne_top
  have hM_pos : 0 < cubeBMONorm f := by
    by_contra hle
    have hzero : cubeBMONorm f = 0 := le_antisymm (not_lt.1 hle) (cubeBMONorm_nonneg f)
    have hae0 := ae_eq_zero_of_memCubeMorrey_of_bmo_eq_zero hn hp hκ₁ hfp hfbmo hzero
    have hA0 : cubeMorreyNorm f p κ = 0 := by
      rw [cubeMorreyNorm_congr_ae hae0, cubeMorreyNorm_zero hp0]
    exact hA_pos.ne' hA0
  set B_max : ℝ := max (cubeMorreyNorm f p κ) (cubeBMONorm f)
  have hB_pos : 0 < B_max := lt_max_of_lt_left hA_pos
  set c : ℝ := Real.exp (-1) / ((n : ℝ) * (1 - κ) * B_max)
  refine ⟨f, c, div_pos (Real.exp_pos _) (by positivity), hfp, hfbmo, hA_pos, hM_pos, ?_⟩
  intro q hpq
  have hq0 : 0 < q := hp0.trans hpq
  have hfq : MemCubeMorrey f q κ :=
    (memCubeMorrey_and_norm_le_of_inter_bmo hn hp hpq hκ₁ hfp hfbmo).1
  set r_q : ℝ := Real.exp (-q / ((n : ℝ) * (1 - κ)))
  have hr_q : 0 < r_q := Real.exp_pos _
  set Q_q := closedCube (0 : Fin n → ℝ) r_q
  have hQ_q : IsAxisCube Q_q := isAxisCube_closedCube 0 hr_q
  have hv0 : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
    exact MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin n))
  have hae_Qq : ∀ᵐ x ∂volume.restrict Q_q,
      ENNReal.ofReal (q / ((n : ℝ) * (1 - κ))) ^ q ≤ ‖f x‖ₑ ^ q := by
    have hne0 : ∀ᵐ x ∂volume.restrict Q_q, x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 hv0)
    filter_upwards [ae_restrict_mem hQ_q.measurableSet, hne0] with x hxQ hx0
    have hnorm_pos : 0 < ‖x.ofLp‖ :=
      norm_pos_iff.2 fun h ↦ hx0 ((WithLp.ofLp_eq_zero 2).1 h)
    simp only [Q_q, closedCube_def, mem_preimage, mem_closedBall, dist_zero_right] at hxQ
    have hlog_le : Real.log ‖x.ofLp‖ ≤ -q / ((n : ℝ) * (1 - κ)) :=
      (Real.log_le_log hnorm_pos hxQ).trans_eq (Real.log_exp _)
    have hfx : q / ((n : ℝ) * (1 - κ)) ≤ f x := by
      refine le_max_of_le_right ?_
      change q / ((n : ℝ) * (1 - κ)) ≤ -Real.log ‖x.ofLp‖
      linarith [show -q / ((n : ℝ) * (1 - κ)) = -(q / ((n : ℝ) * (1 - κ))) by ring]
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_left 0 _)]
    exact ENNReal.ofReal_le_ofReal hfx
  have hpow_ge : ENNReal.ofReal ((q / ((n : ℝ) * (1 - κ))) ^ q * Real.exp (-q)) ≤
      eCubeMorreyPow f q κ := by
    refine le_trans ?_ (le_eCubeMorreyPow f q κ hQ_q)
    have hint_ge : ENNReal.ofReal (q / ((n : ℝ) * (1 - κ))) ^ q * volume Q_q ≤
        ∫⁻ x in Q_q, ‖f x‖ₑ ^ q ∂volume := by
      rw [← setLIntegral_const]
      exact lintegral_mono_ae hae_Qq
    refine le_trans ?_ (mul_le_mul_right hint_ge _)
    rw [volume_closedCube 0 hr_q.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    calc ENNReal.ofReal ((q / ((n : ℝ) * (1 - κ))) ^ q * Real.exp (-q))
        ≤ ENNReal.ofReal ((q / ((n : ℝ) * (1 - κ))) ^ q *
            ((2 * r_q) ^ ((n : ℝ) * (1 - κ)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrq_pow : r_q ^ ((n : ℝ) * (1 - κ)) = Real.exp (-q) := by
            simp only [r_q, ← Real.exp_mul]
            congr 1
            field_simp [hn_pos.ne', h1κ.ne']
          have h2_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - κ)) :=
            Real.one_le_rpow one_le_two (by positivity)
          rw [Real.mul_rpow zero_le_two hr_q.le, hrq_pow]
          calc (q / ((n : ℝ) * (1 - κ))) ^ q * Real.exp (-q)
              = (q / ((n : ℝ) * (1 - κ))) ^ q * (1 * Real.exp (-q)) := by ring
            _ ≤ (q / ((n : ℝ) * (1 - κ))) ^ q *
                  ((2 : ℝ) ^ ((n : ℝ) * (1 - κ)) * Real.exp (-q)) := by gcongr
      _ = ENNReal.ofReal ((q / ((n : ℝ) * (1 - κ))) ^ q) *
            (ENNReal.ofReal ((2 * r_q) ^ ((n : ℝ) * -κ)) *
              ENNReal.ofReal ((2 * r_q) ^ n)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_natCast (2 * r_q) n, ← Real.rpow_add (by positivity)]
          have hexp_eq : (n : ℝ) * -κ + (n : ℝ) = (n : ℝ) * (1 - κ) := by ring
          rw [hexp_eq]
      _ = ENNReal.ofReal ((2 * r_q) ^ n) ^ (-κ) *
            (ENNReal.ofReal (q / ((n : ℝ) * (1 - κ))) ^ q * ENNReal.ofReal ((2 * r_q) ^ n)) := by
          have hr1 : ENNReal.ofReal ((2 * r_q) ^ ((n : ℝ) * -κ)) =
              ENNReal.ofReal ((2 * r_q) ^ n) ^ (-κ) := by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast (2 * r_q) n,
              ← Real.rpow_mul (by positivity)]
          have hr2 : ENNReal.ofReal ((q / ((n : ℝ) * (1 - κ))) ^ q) =
              ENNReal.ofReal (q / ((n : ℝ) * (1 - κ))) ^ q :=
            (ENNReal.ofReal_rpow_of_pos (by positivity)).symm
          rw [hr1, hr2, mul_left_comm]
  have hnorm_ge : q / ((n : ℝ) * (1 - κ)) * Real.exp (-1) ≤ cubeMorreyNorm f q κ := by
    have hrpow := ENNReal.rpow_le_rpow hpow_ge (one_div_nonneg.2 hq0.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq0.le),
      ← eCubeMorrey_def, ← ofReal_cubeMorreyNorm hfq] at hrpow
    refine le_trans ?_ ((ENNReal.ofReal_le_ofReal_iff (cubeMorreyNorm_nonneg f q κ)).1 hrpow)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.exp_mul]
    have h1 : -q * (1 / q) = -1 := by field_simp [hq0.ne']
    rw [h1]
  have hprod_le : (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q) ≤ B_max := by
    have h1 : 0 ≤ p / q := div_nonneg hp0.le hq0.le
    have h2 : 0 ≤ 1 - p / q := sub_nonneg.2 ((div_le_one hq0).2 hpq.le)
    calc (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q)
        ≤ B_max ^ (p / q) * B_max ^ (1 - p / q) :=
          mul_le_mul (Real.rpow_le_rpow hA_pos.le (le_max_left _ _) h1)
            (Real.rpow_le_rpow hM_pos.le (le_max_right _ _) h2) (by positivity) (by positivity)
      _ = B_max := by rw [← Real.rpow_add hB_pos, add_sub_cancel, Real.rpow_one]
  calc c * q * (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q)
      = c * q * ((cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q)) := by ring
    _ ≤ c * q * B_max := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = q / ((n : ℝ) * (1 - κ)) * Real.exp (-1) := by
        simp only [c]
        field_simp [hn_pos.ne', h1κ.ne', hB_pos.ne']
    _ ≤ cubeMorreyNorm f q κ := hnorm_ge

/-! ### 4. Bilinear Product Estimates in Morrey and $\mathrm{BMO}$ Spaces -/

/-- **Hölder product inequality in Morrey spaces**: for $1 \le p$ and $\kappa \in \mathbb{R}$, if
$F, G \in L^{2p,\kappa}(\mathbb{R}^n)$, then $F \cdot G \in L^{p,\kappa}(\mathbb{R}^n)$ and
$\|F \cdot G\|_{L^{p,\kappa}} \le \|F\|_{L^{2p,\kappa}} \|G\|_{L^{2p,\kappa}}$. -/
theorem memCubeMorrey_mul_and_norm_le {n : ℕ} {p κ : ℝ} (hp : 1 ≤ p)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : MemCubeMorrey F (2 * p) κ) (hG : MemCubeMorrey G (2 * p) κ) :
    MemCubeMorrey (F * G) p κ ∧
      cubeMorreyNorm (F * G) p κ ≤
        cubeMorreyNorm F (2 * p) κ * cubeMorreyNorm G (2 * p) κ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : eCubeMorreyPow (F * G) p κ ≤
      (eCubeMorreyPow F (2 * p) κ) ^ (1 / (2 : ℝ)) *
        (eCubeMorreyPow G (2 * p) κ) ^ (1 / (2 : ℝ)) := by
    refine eCubeMorreyPow_le_iff.2 fun Q hQ ↦ ?_
    let u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ‖F y‖ₑ ^ p
    let v : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ‖G y‖ₑ ^ p
    have hu : AEMeasurable u (volume.restrict Q) :=
      hF.aestronglyMeasurable.aemeasurable.restrict.eNorm.pow_const p
    have hv : AEMeasurable v (volume.restrict Q) :=
      hG.aestronglyMeasurable.aemeasurable.restrict.eNorm.pow_const p
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q)
      Real.HolderConjugate.two_two hu hv
    have hfg_eq : ∫⁻ y in Q, ‖(F * G) y‖ₑ ^ p ∂volume = ∫⁻ y in Q, (u * v) y ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      simp only [Pi.mul_apply, u, v, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    have hu2 : (∫⁻ y in Q, u y ^ (2 : ℝ) ∂volume) = ∫⁻ y in Q, ‖F y‖ₑ ^ (2 * p) ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      simp only [u, ← ENNReal.rpow_mul, mul_comm p 2]
    have hv2 : (∫⁻ y in Q, v y ^ (2 : ℝ) ∂volume) = ∫⁻ y in Q, ‖G y‖ₑ ^ (2 * p) ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      simp only [v, ← ENNReal.rpow_mul, mul_comm p 2]
    rw [hfg_eq]
    have hvQ_split : (volume Q) ^ (-κ) =
        ((volume Q) ^ (-κ)) ^ (1 / (2 : ℝ)) * ((volume Q) ^ (-κ)) ^ (1 / (2 : ℝ)) := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.rpow_pos hQ.volume_pos hQ.volume_ne_top).ne'
        (by simp [ENNReal.rpow_eq_top_iff, hQ.volume_ne_zero, hQ.volume_ne_top])]
      norm_num
    calc (volume Q) ^ (-κ) * ∫⁻ y in Q, (u * v) y ∂volume
        ≤ (((volume Q) ^ (-κ)) ^ (1 / (2 : ℝ)) * ((volume Q) ^ (-κ)) ^ (1 / (2 : ℝ))) *
            ((∫⁻ y in Q, ‖F y‖ₑ ^ (2 * p) ∂volume) ^ (1 / (2 : ℝ)) *
              (∫⁻ y in Q, ‖G y‖ₑ ^ (2 * p) ∂volume) ^ (1 / (2 : ℝ))) := by
          rw [← hvQ_split, ← hu2, ← hv2]
          exact mul_le_mul_right hcs _
      _ = ((volume Q) ^ (-κ) * ∫⁻ y in Q, ‖F y‖ₑ ^ (2 * p) ∂volume) ^ (1 / (2 : ℝ)) *
            ((volume Q) ^ (-κ) * ∫⁻ y in Q, ‖G y‖ₑ ^ (2 * p) ∂volume) ^ (1 / (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          ring
      _ ≤ (eCubeMorreyPow F (2 * p) κ) ^ (1 / (2 : ℝ)) *
            (eCubeMorreyPow G (2 * p) κ) ^ (1 / (2 : ℝ)) :=
          mul_le_mul'
            (ENNReal.rpow_le_rpow (le_eCubeMorreyPow F (2 * p) κ hQ) (by positivity))
            (ENNReal.rpow_le_rpow (le_eCubeMorreyPow G (2 * p) κ hQ) (by positivity))
  have hmorrey : eCubeMorrey (F * G) p κ ≤
      eCubeMorrey F (2 * p) κ * eCubeMorrey G (2 * p) κ := by
    rw [eCubeMorrey_def]
    refine (ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hp0.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, eCubeMorrey_def, eCubeMorrey_def]
    congr 2 <;> ring
  have hfin : eCubeMorrey F (2 * p) κ * eCubeMorrey G (2 * p) κ < ∞ :=
    ENNReal.mul_lt_top hF.eCubeMorrey_lt_top hG.eCubeMorrey_lt_top
  refine ⟨(memCubeMorrey_iff_aestronglyMeasurable hp).2
      ⟨hF.aestronglyMeasurable.mul hG.aestronglyMeasurable, hmorrey.trans_lt hfin⟩, ?_⟩
  rw [cubeMorreyNorm_def, cubeMorreyNorm_def, cubeMorreyNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin.ne hmorrey

/-- **Geometric-mean Morrey–$\mathrm{BMO}$ bilinear estimate**: for $n \ge 1$, $1 \le p$, and
$\kappa < 1$, if $F, G \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$, then
$F \cdot G \in L^{p,\kappa}(\mathbb{R}^n)$ and
$\|F \cdot G\|_{L^{p,\kappa}} \le \mathrm{morreyBMOConst}(p, 2p, n, \kappa)^2
(\|F\|_{L^{p,\kappa}} \|G\|_{\mathrm{BMO}} \cdot
\|G\|_{L^{p,\kappa}} \|F\|_{\mathrm{BMO}})^{1/2}$. -/
theorem memCubeMorrey_mul_and_norm_le_geom_bmo {n : ℕ} (hn : 1 ≤ n) {p κ : ℝ}
    (hp : 1 ≤ p) (hκ : κ < 1) {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFp : MemCubeMorrey F p κ) (hFbmo : MemCubeBMO F)
    (hGp : MemCubeMorrey G p κ) (hGbmo : MemCubeBMO G) :
    MemCubeMorrey (F * G) p κ ∧
      cubeMorreyNorm (F * G) p κ ≤
        (morreyBMOConst p (2 * p) n κ) ^ 2 *
          (cubeMorreyNorm F p κ * cubeBMONorm G *
            (cubeMorreyNorm G p κ * cubeBMONorm F)) ^ ((1 : ℝ) / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp2p : p < 2 * p := by linarith
  obtain ⟨hF2p, hF_le⟩ := memCubeMorrey_and_norm_le_of_inter_bmo hn hp hp2p hκ hFp hFbmo
  obtain ⟨hG2p, hG_le⟩ := memCubeMorrey_and_norm_le_of_inter_bmo hn hp hp2p hκ hGp hGbmo
  obtain ⟨hFG, hFG_le⟩ := memCubeMorrey_mul_and_norm_le hp hF2p hG2p
  refine ⟨hFG, hFG_le.trans ?_⟩
  have hdiv : p / (2 * p) = (1 : ℝ) / 2 := by field_simp [hp0.ne']
  have hsub : 1 - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by ring
  rw [hdiv, hsub] at hF_le hG_le
  calc cubeMorreyNorm F (2 * p) κ * cubeMorreyNorm G (2 * p) κ
      ≤ (morreyBMOConst p (2 * p) n κ * (cubeMorreyNorm F p κ) ^ ((1 : ℝ) / 2) *
          (cubeBMONorm F) ^ ((1 : ℝ) / 2)) *
        (morreyBMOConst p (2 * p) n κ * (cubeMorreyNorm G p κ) ^ ((1 : ℝ) / 2) *
          (cubeBMONorm G) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hF_le hG_le (cubeMorreyNorm_nonneg _ _ _)
          (mul_nonneg (mul_nonneg (morreyBMOConst_pos hp0 hp2p n κ).le
            (Real.rpow_nonneg (cubeMorreyNorm_nonneg _ _ _) _))
            (Real.rpow_nonneg (cubeBMONorm_nonneg _) _))
    _ = (morreyBMOConst p (2 * p) n κ) ^ 2 *
          ((cubeMorreyNorm F p κ) ^ ((1 : ℝ) / 2) * (cubeBMONorm G) ^ ((1 : ℝ) / 2) *
            ((cubeMorreyNorm G p κ) ^ ((1 : ℝ) / 2) * (cubeBMONorm F) ^ ((1 : ℝ) / 2))) := by
        ring
    _ = (morreyBMOConst p (2 * p) n κ) ^ 2 *
          (cubeMorreyNorm F p κ * cubeBMONorm G *
            (cubeMorreyNorm G p κ * cubeBMONorm F)) ^ ((1 : ℝ) / 2) := by
        congr 1
        rw [Real.mul_rpow (mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _))
            (mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _)),
          Real.mul_rpow (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _),
          Real.mul_rpow (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _)]

/-- **Additive Morrey–$\mathrm{BMO}$ bilinear estimate**: for $n \ge 1$, $1 \le p$, and
$\kappa < 1$, if $F, G \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$, then
$\|F \cdot G\|_{L^{p,\kappa}} \le \frac{1}{2} \mathrm{morreyBMOConst}(p, 2p, n, \kappa)^2
(\|F\|_{L^{p,\kappa}} \|G\|_{\mathrm{BMO}} + \|G\|_{L^{p,\kappa}} \|F\|_{\mathrm{BMO}})$. -/
theorem cubeMorreyNorm_mul_le_add_bmo {n : ℕ} (hn : 1 ≤ n) {p κ : ℝ}
    (hp : 1 ≤ p) (hκ : κ < 1) {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFp : MemCubeMorrey F p κ) (hFbmo : MemCubeBMO F)
    (hGp : MemCubeMorrey G p κ) (hGbmo : MemCubeBMO G) :
    cubeMorreyNorm (F * G) p κ ≤
      (morreyBMOConst p (2 * p) n κ) ^ 2 / 2 *
        (cubeMorreyNorm F p κ * cubeBMONorm G + cubeMorreyNorm G p κ * cubeBMONorm F) := by
  have hgeom := (memCubeMorrey_mul_and_norm_le_geom_bmo hn hp hκ hFp hFbmo hGp hGbmo).2
  set a : ℝ := cubeMorreyNorm F p κ * cubeBMONorm G
  set b : ℝ := cubeMorreyNorm G p κ * cubeBMONorm F
  have ha : 0 ≤ a := mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _)
  have hamgm : (a * b) ^ ((1 : ℝ) / 2) ≤ (a + b) / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ha]
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt a - Real.sqrt b) ^ 2 =
        a - 2 * (Real.sqrt a * Real.sqrt b) + b := by
      calc (Real.sqrt a - Real.sqrt b) ^ 2
          = (Real.sqrt a) ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) + (Real.sqrt b) ^ 2 := by ring
        _ = a - 2 * (Real.sqrt a * Real.sqrt b) + b := by
            rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  refine hgeom.trans ?_
  calc (morreyBMOConst p (2 * p) n κ) ^ 2 * (a * b) ^ ((1 : ℝ) / 2)
      ≤ (morreyBMOConst p (2 * p) n κ) ^ 2 * ((a + b) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)
    _ = (morreyBMOConst p (2 * p) n κ) ^ 2 / 2 * (a + b) := by ring

/-- **Additive Morrey–$\mathrm{BMO}$ bilinear estimate (un-halved constant
$\mathrm{morreyBMOConst}(p, 2p, n, \kappa)^2$)**: for $n \ge 1$, $1 \le p$, and $\kappa < 1$, if
$F, G \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$, then
$\|F \cdot G\|_{L^{p,\kappa}} \le \mathrm{morreyBMOConst}(p, 2p, n, \kappa)^2
(\|F\|_{L^{p,\kappa}} \|G\|_{\mathrm{BMO}} + \|G\|_{L^{p,\kappa}} \|F\|_{\mathrm{BMO}})$. -/
theorem cubeMorreyNorm_mul_le_mul_add_bmo {n : ℕ} (hn : 1 ≤ n) {p κ : ℝ}
    (hp : 1 ≤ p) (hκ : κ < 1) {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFp : MemCubeMorrey F p κ) (hFbmo : MemCubeBMO F)
    (hGp : MemCubeMorrey G p κ) (hGbmo : MemCubeBMO G) :
    cubeMorreyNorm (F * G) p κ ≤
      (morreyBMOConst p (2 * p) n κ) ^ 2 *
        (cubeMorreyNorm F p κ * cubeBMONorm G + cubeMorreyNorm G p κ * cubeBMONorm F) := by
  refine (cubeMorreyNorm_mul_le_add_bmo hn hp hκ hFp hFbmo hGp hGbmo).trans ?_
  have hsum_nn : 0 ≤ cubeMorreyNorm F p κ * cubeBMONorm G +
      cubeMorreyNorm G p κ * cubeBMONorm F :=
    add_nonneg (mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _))
      (mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _))
  exact mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) hsum_nn

end Papers.arxiv_2303_01981
