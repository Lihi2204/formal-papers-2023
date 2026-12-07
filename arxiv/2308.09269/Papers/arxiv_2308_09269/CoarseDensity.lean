module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v2), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09269.Basic
public import Papers.arxiv_2308_09269.InvariantDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse-Grained Invariant Density Curve, Asymptotic Limits, and Convexity Transitions

Coarse-grained midpoint interpolation curve $\tilde{\rho}_p(x)$, affine specialization at $p = 4/5$,
asymptotic limits $p \to 1^-$ and $p \to (1/2)^+$, strict monotonicity and concavity/convexity
regimes, and the symmetric-slope generalization $\tilde{\rho}_{s,p}(x)$ for the Pelikan random
dynamical system (`arXiv:2308.09269v2`, Sections 2.2–2.3 and Appendices A–B).

## Main declarations

- `Papers.arxiv_2308_09269.coarseA`, `Papers.arxiv_2308_09269.coarseB`,
  `Papers.arxiv_2308_09269.coarseC`, `Papers.arxiv_2308_09269.coarseDensity`: prefactor
  $A(p)$, scale coefficient $B(p)$, scaling exponent $C(p)$, and coarse-grained curve
  $\tilde{\rho}_p(x)$.
- `Papers.arxiv_2308_09269.coarseDensity_dyadicMidpoint`,
  `Papers.arxiv_2308_09269.coarseDensity_four_fifths`: exact midpoint interpolation
  $\tilde{\rho}_p(3 / 2^{n+2}) = a_n$ and affine specialization $\tilde{\rho}_{4/5}(x) = 3/2 - x$.
- `Papers.arxiv_2308_09269.tendsto_coarseDensity_one_left`,
  `Papers.arxiv_2308_09269.tendsto_coarseC_half_right`,
  `Papers.arxiv_2308_09269.tendsto_coarseDensity_div_half_right`: doubling-map limit $p \to 1^-$
  and critical $1/x$ scaling as $p \to (1/2)^+$.
- `Papers.arxiv_2308_09269.strictAntiOn_coarseDensity`,
  `Papers.arxiv_2308_09269.strictConcaveOn_coarseDensity`,
  `Papers.arxiv_2308_09269.strictConvexOn_coarseDensity`: monotonicity and concavity/convexity
  transition across $p = 4/5$.
- `Papers.arxiv_2308_09269.genB`, `Papers.arxiv_2308_09269.genC`,
  `Papers.arxiv_2308_09269.genCoarseDensity`,
  `Papers.arxiv_2308_09269.genCoarseDensity_midpoint`,
  `Papers.arxiv_2308_09269.genC_bounded_threshold`,
  `Papers.arxiv_2308_09269.genC_convex_threshold`,
  `Papers.arxiv_2308_09269.strictConcaveOn_genCoarseDensity`,
  `Papers.arxiv_2308_09269.strictConvexOn_genCoarseDensity`: symmetric generalization
  $s_1 = s = 1 / s_2$ with boundedness threshold $p = s / (s + 1)$ and convexity threshold
  $p = s^2 / (s^2 + 1)$.

## Source correspondence

- `rds_arxiv.tex:425-461`: coarse-grained curve
  $\tilde{\rho}_p(x)$, limits $p \to 1^-$ and $p \to (1/2)^+$, linearity at $p = 4/5$, and
  convexity transition.
- `rds_arxiv.tex:653-662`, `1160-1208` (`Appendices A & B`): midpoint interpolation derivation and
  general symmetric slope thresholds.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2308_09269/ErrataExamples.lean` for
Appendix B normalization factor $(s - 1)$ affecting $A_s(p)$ when $s \neq 2$.
-/

public section

namespace Papers.arxiv_2308_09269

open Set

noncomputable section

/-! ### Coarse-grained midpoint interpolation curve and parameter limits -/

/-- Prefactor $A(p) = \frac{2p - 1}{3p - 2}$ of the coarse-grained invariant density curve. -/
def coarseA (p : ℝ) : ℝ := (2 * p - 1) / (3 * p - 2)

lemma coarseA_def (p : ℝ) : coarseA p = (2 * p - 1) / (3 * p - 2) := by
  unfold coarseA; rfl

@[simp]
lemma coarseA_apply (p : ℝ) : coarseA p = (2 * p - 1) / (3 * p - 2) := by
  unfold coarseA; rfl

/-- Scale coefficient $B(p) = \left(\frac{2(1 - p)}{p}\right)^{\ln 3 / \ln 2 - 1}$ of the
coarse-grained invariant density curve. -/
def coarseB (p : ℝ) : ℝ :=
  (2 * (1 - p) / p) ^ (Real.log 3 / Real.log 2 - 1)

lemma coarseB_def (p : ℝ) :
    coarseB p = (2 * (1 - p) / p) ^ (Real.log 3 / Real.log 2 - 1) := by
  unfold coarseB; rfl

@[simp]
lemma coarseB_apply (p : ℝ) :
    coarseB p = (2 * (1 - p) / p) ^ (Real.log 3 / Real.log 2 - 1) := by
  unfold coarseB; rfl

/-- Scaling exponent $C(p) = \frac{1}{\ln 2} \ln \frac{p}{1 - p}$ of the coarse-grained
invariant density curve. -/
def coarseC (p : ℝ) : ℝ :=
  Real.log (p / (1 - p)) / Real.log 2

lemma coarseC_def (p : ℝ) : coarseC p = Real.log (p / (1 - p)) / Real.log 2 := by
  unfold coarseC; rfl

@[simp]
lemma coarseC_apply (p : ℝ) : coarseC p = Real.log (p / (1 - p)) / Real.log 2 := by
  unfold coarseC; rfl

/-- Coarse-grained invariant density curve $\tilde{\rho}_p(x) = A(p)(1 - B(p) x^{-1 + C(p)})$
interpolating the dyadic midpoints $(3 / 2^{n+2}, a_n)$. -/
def coarseDensity (p x : ℝ) : ℝ :=
  coarseA p * (1 - coarseB p * x ^ (-1 + coarseC p))

lemma coarseDensity_def (p x : ℝ) :
    coarseDensity p x = coarseA p * (1 - coarseB p * x ^ (-1 + coarseC p)) := by
  unfold coarseDensity; rfl

@[simp]
lemma coarseDensity_apply (p x : ℝ) :
    coarseDensity p x = coarseA p * (1 - coarseB p * x ^ (-1 + coarseC p)) := by
  unfold coarseDensity; rfl

private lemma coarseB_pos {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) : 0 < coarseB p := by
  rw [coarseB_apply]
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

private lemma coarseA_pos_of_gt {p : ℝ} (hp23 : 2 / 3 < p) : 0 < coarseA p := by
  rw [coarseA_apply]
  exact div_pos (by linarith) (by linarith)

private lemma coarseA_neg_of_lt {p : ℝ} (hp0 : 1 / 2 < p) (hp23 : p < 2 / 3) : coarseA p < 0 := by
  rw [coarseA_apply]
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)

private lemma coarseC_gt_one {p : ℝ} (hp23 : 2 / 3 < p) (hp1 : p < 1) : 1 < coarseC p := by
  rw [coarseC_apply, one_lt_div (Real.log_pos (by norm_num))]
  refine Real.log_lt_log (by norm_num) ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma coarseC_lt_one {p : ℝ} (hp0 : 1 / 2 < p) (hp23 : p < 2 / 3) : coarseC p < 1 := by
  rw [coarseC_apply, div_lt_one (Real.log_pos (by norm_num))]
  refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma coarseC_gt_two {p : ℝ} (hp45 : 4 / 5 < p) (hp1 : p < 1) : 2 < coarseC p := by
  rw [coarseC_apply, lt_div_iff₀ (Real.log_pos (by norm_num))]
  have hlog4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hlog4]
  refine Real.log_lt_log (by norm_num) ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma coarseC_lt_two {p : ℝ} (hp0 : 1 / 2 < p) (hp45 : p < 4 / 5) : coarseC p < 2 := by
  rw [coarseC_apply, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlog4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [hlog4]
  refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Exact midpoint interpolation $\tilde{\rho}_p(3 / 2^{n+2}) = a_n$ for all $n \in \mathbb{N}_0$
and $p \in (1/2, 1) \setminus \{2/3\}$ (`Appendix A`). -/
theorem coarseDensity_dyadicMidpoint {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (hp23 : p ≠ 2 / 3)
    (n : ℕ) : coarseDensity p (dyadicMidpoint n) = pelikanAmplitude p n := by
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hr_pos : 0 < 2 * (1 - p) / p := div_pos (by linarith) hp_pos
  have hm_pos : 0 < dyadicMidpoint n := dyadicMidpoint_pos n
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hpow_eq : coarseB p * (dyadicMidpoint n) ^ (-1 + coarseC p) =
      (2 * (1 - p) / p) ^ (n + 1) := by
    rw [coarseB_apply, Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
    conv_rhs => rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
    congr 1
    have hlog_mid : Real.log (dyadicMidpoint n) =
        Real.log 3 - ((n + 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [dyadicMidpoint_def, Real.log_div (by norm_num) (by positivity), Real.log_pow]
    have hlog_r : Real.log (2 * (1 - p) / p) =
        Real.log 2 + Real.log (1 - p) - Real.log p := by
      rw [Real.log_div (by linarith) (ne_of_gt hp_pos),
        Real.log_mul (by norm_num) (ne_of_gt h1p_pos)]
    have hC : coarseC p = (Real.log p - Real.log (1 - p)) / Real.log 2 := by
      rw [coarseC_apply, Real.log_div (ne_of_gt hp_pos) (ne_of_gt h1p_pos)]
    rw [hlog_mid, hlog_r, hC]
    push_cast
    field_simp
    ring
  rw [coarseDensity_apply, hpow_eq, coarseA_apply, pelikanAmplitude_eq (ne_of_gt hp_pos) hp23 n]

/-- Special affine parameters $A(4/5) = 3/2$, $B(4/5) = 2/3$, $C(4/5) = 2$, and linear formula
$\tilde{\rho}_{4/5}(x) = 3/2 - x$ (`rds_arxiv.tex:443-445`). -/
theorem coarseA_four_fifths : coarseA (4 / 5) = 3 / 2 := by
  rw [coarseA_apply]
  norm_num

theorem coarseB_four_fifths : coarseB (4 / 5) = 2 / 3 := by
  rw [coarseB_apply]
  have hbase : 2 * (1 - (4 / 5 : ℝ)) / (4 / 5) = 1 / 2 := by norm_num
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [hbase, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
  have hexp : -Real.log 2 * (Real.log 3 / Real.log 2 - 1) = Real.log (2 / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp
    ring
  rw [hexp, Real.exp_log (by norm_num)]

theorem coarseC_four_fifths : coarseC (4 / 5) = 2 := by
  rw [coarseC_apply]
  have hratio : (4 / 5 : ℝ) / (1 - 4 / 5) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hratio, Real.log_pow]
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp

theorem coarseDensity_four_fifths {x : ℝ} (hx : 0 < x) :
    coarseDensity (4 / 5) x = 3 / 2 - x := by
  rw [coarseDensity_apply, coarseA_four_fifths, coarseB_four_fifths, coarseC_four_fifths]
  have hexp : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [Real.rpow_def_of_pos hx, hexp, mul_one, Real.exp_log hx]
  ring

/-- Doubling-map limit $\lim_{p \to 1^-} \tilde{\rho}_p(x) = 1$ for $x \in (0, 1]$
(`rds_arxiv.tex:438-440`). -/
theorem tendsto_coarseDensity_one_left {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Filter.Tendsto (fun p ↦ coarseDensity p x) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
  have hA : Filter.Tendsto coarseA (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    rw [show coarseA = fun p ↦ (2 * p - 1) / (3 * p - 2) from funext coarseA_def]
    have hcont : ContinuousAt (fun p : ℝ ↦ (2 * p - 1) / (3 * p - 2)) 1 :=
      ((continuousAt_id.const_mul 2).sub continuousAt_const).div
        ((continuousAt_id.const_mul 3).sub continuousAt_const) (by norm_num)
    have hval : (2 * (1 : ℝ) - 1) / (3 * 1 - 2) = 1 := by norm_num
    have hlim : Filter.Tendsto (fun p : ℝ ↦ (2 * p - 1) / (3 * p - 2))
        (nhdsWithin 1 (Iio 1)) (nhds ((2 * (1 : ℝ) - 1) / (3 * 1 - 2))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at hlim
  have hratio : Filter.Tendsto (fun p : ℝ ↦ 2 * (1 - p) / p) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ 2 * (1 - p) / p) 1 :=
      ((continuousAt_const.sub continuousAt_id).const_mul 2).div continuousAt_id one_ne_zero
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_pos : 0 < Real.log 3 / Real.log 2 - 1 := by
    rw [sub_pos, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hB : Filter.Tendsto coarseB (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    rw [show coarseB = fun p ↦ (2 * (1 - p) / p) ^ (Real.log 3 / Real.log 2 - 1) from
      funext coarseB_def]
    exact hratio.rpow_const_nhds_zero hexp_pos
  have hgt : ∀ᶠ p in nhdsWithin (1 : ℝ) (Iio 1), (2 / 3 : ℝ) < p :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num))
  have hlt : ∀ᶠ p in nhdsWithin (1 : ℝ) (Iio 1), p < 1 := self_mem_nhdsWithin
  have hprod : Filter.Tendsto (fun p ↦ coarseB p * x ^ (-1 + coarseC p))
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
    · filter_upwards [hgt, hlt] with p hp0 hp1
      exact mul_nonneg (le_of_lt (coarseB_pos (by linarith) hp1))
        (Real.rpow_nonneg (le_of_lt hx0) _)
    · filter_upwards [hgt, hlt] with p hp0 hp1
      have hC : 0 ≤ -1 + coarseC p := le_of_lt (by linarith [coarseC_gt_one hp0 hp1])
      exact mul_le_of_le_one_right (le_of_lt (coarseB_pos (by linarith) hp1))
        (Real.rpow_le_one (le_of_lt hx0) hx1 hC)
  simpa using hA.mul (tendsto_const_nhds.sub hprod)

/-- Critical scaling exponent limit $\lim_{p \to (1/2)^+} C(p) = 0$ (`rds_arxiv.tex:441`). -/
theorem tendsto_coarseC_half_right :
    Filter.Tendsto coarseC (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds 0) := by
  rw [show coarseC = fun p ↦ Real.log (p / (1 - p)) / Real.log 2 from funext coarseC_def]
  have hcont : ContinuousAt (fun p : ℝ ↦ Real.log (p / (1 - p)) / Real.log 2) (1 / 2) := by
    have hr : ContinuousAt (fun p : ℝ ↦ p / (1 - p)) (1 / 2) :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact (hr.log (by norm_num)).div_const (Real.log 2)
  have hval : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) / Real.log 2 = 0 := by norm_num
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Critical $1/x$ singularity scaling $\lim_{p \to (1/2)^+} \frac{\tilde{\rho}_p(x)}{4p - 2} =
\frac{3}{2x} - 1$ for $x > 0$ (`rds_arxiv.tex:441-442`). -/
theorem tendsto_coarseDensity_div_half_right {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun p ↦ coarseDensity p x / (4 * p - 2))
      (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (3 / (2 * x) - 1)) := by
  have hhalf : ∀ᶠ p in nhdsWithin (1 / 2) (Ioi (1 / 2)),
      coarseDensity p x / (4 * p - 2) =
        (1 - coarseB p * x ^ (-1 + coarseC p)) / (2 * (3 * p - 2)) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp_half : (1 / 2 : ℝ) < p := hp
    rw [coarseDensity_apply, coarseA_apply]
    field (disch := linarith)
  refine Filter.Tendsto.congr' (hhalf.mono fun _ h ↦ h.symm) ?_
  have hB : Filter.Tendsto coarseB (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (3 / 2)) := by
    rw [show coarseB = fun p ↦ (2 * (1 - p) / p) ^ (Real.log 3 / Real.log 2 - 1) from
      funext coarseB_def]
    have hr : Filter.Tendsto (fun p : ℝ ↦ 2 * (1 - p) / p)
        (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds 2) := by
      have hcont : ContinuousAt (fun p : ℝ ↦ 2 * (1 - p) / p) (1 / 2) :=
        ((continuousAt_const.sub continuousAt_id).const_mul 2).div continuousAt_id (by norm_num)
      have hval : 2 * (1 - (1 / 2 : ℝ)) / (1 / 2) = 2 := by norm_num
      have hlim : Filter.Tendsto (fun p : ℝ ↦ 2 * (1 - p) / p)
          (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (2 * (1 - (1 / 2 : ℝ)) / (1 / 2))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hval] at hlim
    have hpow := hr.rpow_const (p := Real.log 3 / Real.log 2 - 1) (Or.inl (by norm_num))
    have hval : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 1) = 3 / 2 := by
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [Real.rpow_def_of_pos (by norm_num), mul_sub, mul_div_cancel₀ _ hlog2, mul_one,
        Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    rwa [hval] at hpow
  have hpow_x : Filter.Tendsto (fun p ↦ x ^ (-1 + coarseC p))
      (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds x⁻¹) := by
    have hexp : Filter.Tendsto (fun p ↦ -1 + coarseC p)
        (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (-1)) := by
      simpa using tendsto_const_nhds.add tendsto_coarseC_half_right
    have hrp := (tendsto_const_nhds (x := x)).rpow hexp (Or.inl (ne_of_gt hx))
    simpa [Real.rpow_neg_one] using hrp
  have hden : Filter.Tendsto (fun p : ℝ ↦ 2 * (3 * p - 2))
      (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (-1)) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ 2 * (3 * p - 2)) (1 / 2) :=
      ((continuousAt_id.const_mul 3).sub continuousAt_const).const_mul 2
    have hval : 2 * (3 * (1 / 2 : ℝ) - 2) = -1 := by norm_num
    have hlim : Filter.Tendsto (fun p : ℝ ↦ 2 * (3 * p - 2))
        (nhdsWithin (1 / 2) (Ioi (1 / 2))) (nhds (2 * (3 * (1 / 2 : ℝ) - 2))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at hlim
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hB.mul hpow_x)).div hden (by norm_num)
  have heq : (1 - (3 / 2 : ℝ) * x⁻¹) / (-1 : ℝ) = 3 / (2 * x) - 1 := by
    field_simp [hx.ne']
    ring
  rwa [heq] at hlim

/-! ### Monotonicity, concavity, and convexity of `coarseDensity` -/

/-- Strict anti-monotonicity of $\tilde{\rho}_p(x)$ on $(0, \infty)$ for all
$p \in (1/2, 1) \setminus \{2/3\}$. -/
theorem strictAntiOn_coarseDensity {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (hp23 : p ≠ 2 / 3) :
    StrictAntiOn (coarseDensity p) (Ioi 0) := by
  intro x hx y hy hxy
  rw [coarseDensity_apply, coarseDensity_apply]
  have hB : 0 < coarseB p := coarseB_pos hp0 hp1
  rcases lt_or_gt_of_ne hp23 with hlt | hgt
  · have hA : coarseA p < 0 := coarseA_neg_of_lt hp0 hlt
    have hexp : -1 + coarseC p < 0 := by linarith [coarseC_lt_one hp0 hlt]
    have hrpow : y ^ (-1 + coarseC p) < x ^ (-1 + coarseC p) :=
      Real.rpow_lt_rpow_of_neg (mem_Ioi.mp hx) hxy hexp
    have hmul : coarseB p * y ^ (-1 + coarseC p) < coarseB p * x ^ (-1 + coarseC p) :=
      mul_lt_mul_of_pos_left hrpow hB
    exact mul_lt_mul_of_neg_left (by linarith) hA
  · have hA : 0 < coarseA p := coarseA_pos_of_gt hgt
    have hexp : 0 < -1 + coarseC p := by linarith [coarseC_gt_one hgt hp1]
    have hrpow : x ^ (-1 + coarseC p) < y ^ (-1 + coarseC p) :=
      Real.rpow_lt_rpow (le_of_lt (mem_Ioi.mp hx)) hxy hexp
    have hmul : coarseB p * x ^ (-1 + coarseC p) < coarseB p * y ^ (-1 + coarseC p) :=
      mul_lt_mul_of_pos_left hrpow hB
    exact mul_lt_mul_of_pos_left (by linarith) hA

private lemma strictConvexOn_rpow_Ioi_of_neg {q : ℝ} (hq : q < 0) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_
  · exact continuousOn_of_forall_continuousAt fun x hx ↦
      Real.continuousAt_rpow_const x q (Or.inl (ne_of_gt hx))
  · intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hd1 : ∀ᶠ y in nhds x, HasDerivAt (fun z : ℝ ↦ z ^ q) (q * y ^ (q - 1)) y := by
      filter_upwards [eventually_ne_nhds hx_ne] with y hy
      exact Real.hasDerivAt_rpow_const (Or.inl hy)
    have hderiv1 : deriv (fun z : ℝ ↦ z ^ q) =ᶠ[nhds x] fun y : ℝ ↦ q * y ^ (q - 1) :=
      hd1.mono fun y hy ↦ hy.deriv
    have hd2 : HasDerivAt (fun y : ℝ ↦ q * y ^ (q - 1)) (q * ((q - 1) * x ^ (q - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_ne)).const_mul q
    rw [Function.iterate_succ_apply', Function.iterate_one, hderiv1.deriv_eq, hd2.deriv]
    have hpow_pos : 0 < x ^ (q - 1 - 1) := Real.rpow_pos_of_pos hx _
    have hqq : 0 < q * (q - 1) := mul_pos_of_neg_of_neg hq (by linarith)
    nlinarith

private lemma strictConcaveOn_const_sub_mul_of_strictConvexOn {a b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi (0 : ℝ)) f) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (fun x ↦ a - b * f x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hconv := hf.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hconv ⊢
  have hid : u * (a - b * f x) + v * (a - b * f y) =
      (u + v) * a - b * (u * f x + v * f y) := by ring
  rw [hid, huv, one_mul]
  nlinarith

private lemma strictConvexOn_const_sub_mul_of_strictConcaveOn {a b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Ioi (0 : ℝ)) f) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x ↦ a - b * f x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hconc := hf.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hconc ⊢
  have hid : u * (a - b * f x) + v * (a - b * f y) =
      (u + v) * a - b * (u * f x + v * f y) := by ring
  rw [hid, huv, one_mul]
  nlinarith

private lemma strictConvexOn_const_add_mul_of_strictConvexOn {a b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi (0 : ℝ)) f) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x ↦ a + b * f x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hconv := hf.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hconv ⊢
  have hid : u * (a + b * f x) + v * (a + b * f y) =
      (u + v) * a + b * (u * f x + v * f y) := by ring
  rw [hid, huv, one_mul]
  nlinarith

/-- Strict concavity of $\tilde{\rho}_p(x)$ on $(0, \infty)$ for $4/5 < p < 1$. -/
theorem strictConcaveOn_coarseDensity {p : ℝ} (hp45 : 4 / 5 < p) (hp1 : p < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (coarseDensity p) := by
  have hA : 0 < coarseA p := coarseA_pos_of_gt (by linarith)
  have hB : 0 < coarseB p := coarseB_pos (by linarith) hp1
  have hr : 1 < -1 + coarseC p := by linarith [coarseC_gt_two hp45 hp1]
  have hfun : coarseDensity p =
      fun x ↦ coarseA p - (coarseA p * coarseB p) * x ^ (-1 + coarseC p) := by
    ext x
    rw [coarseDensity_apply]
    ring
  rw [hfun]
  exact strictConcaveOn_const_sub_mul_of_strictConvexOn (mul_pos hA hB)
    ((strictConvexOn_rpow hr).subset Ioi_subset_Ici_self (convex_Ioi 0))

/-- Strict convexity of $\tilde{\rho}_p(x)$ on $(0, \infty)$ for
$p \in (1/2, 4/5) \setminus \{2/3\}$. -/
theorem strictConvexOn_coarseDensity {p : ℝ} (hp0 : 1 / 2 < p) (hp45 : p < 4 / 5)
    (hp23 : p ≠ 2 / 3) : StrictConvexOn ℝ (Ioi (0 : ℝ)) (coarseDensity p) := by
  have hB : 0 < coarseB p := coarseB_pos hp0 (by linarith)
  rcases lt_or_gt_of_ne hp23 with hlt | hgt
  · have hA : coarseA p < 0 := coarseA_neg_of_lt hp0 hlt
    have hr : -1 + coarseC p < 0 := by linarith [coarseC_lt_one hp0 hlt]
    have hfun : coarseDensity p =
        fun x ↦ coarseA p + (-coarseA p * coarseB p) * x ^ (-1 + coarseC p) := by
      ext x
      rw [coarseDensity_apply]
      ring
    rw [hfun]
    exact strictConvexOn_const_add_mul_of_strictConvexOn (mul_pos (by linarith) hB)
      (strictConvexOn_rpow_Ioi_of_neg hr)
  · have hA : 0 < coarseA p := coarseA_pos_of_gt hgt
    have hr0 : 0 < -1 + coarseC p := by linarith [coarseC_gt_one hgt (by linarith)]
    have hr1 : -1 + coarseC p < 1 := by linarith [coarseC_lt_two hp0 hp45]
    have hfun : coarseDensity p =
        fun x ↦ coarseA p - (coarseA p * coarseB p) * x ^ (-1 + coarseC p) := by
      ext x
      rw [coarseDensity_apply]
      ring
    rw [hfun]
    exact strictConvexOn_const_sub_mul_of_strictConcaveOn (mul_pos hA hB)
      ((Real.strictConcaveOn_rpow hr0 hr1).subset Ioi_subset_Ici_self (convex_Ioi 0))

/-! ### Generalized coarse-grained curve and convexity threshold (`Appendix B`) -/

lemma genA_two (p : ℝ) : genA 2 p = coarseA p := by
  rw [genA_apply, coarseA_apply]
  ring

/-- Scale coefficient $B_s(p) = \left(\frac{s(1 - p)}{p}\right)^{\ln((s + 1)/2) / \ln s}$ of
the generalized coarse-grained curve. -/
def genB (s p : ℝ) : ℝ :=
  (s * (1 - p) / p) ^ (Real.log ((s + 1) / 2) / Real.log s)

lemma genB_def (s p : ℝ) :
    genB s p = (s * (1 - p) / p) ^ (Real.log ((s + 1) / 2) / Real.log s) := by
  unfold genB; rfl

@[simp]
lemma genB_apply (s p : ℝ) :
    genB s p = (s * (1 - p) / p) ^ (Real.log ((s + 1) / 2) / Real.log s) := by
  unfold genB; rfl

lemma genB_two (p : ℝ) : genB 2 p = coarseB p := by
  rw [genB_apply, coarseB_apply]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp : Real.log ((2 + 1) / 2) / Real.log 2 = Real.log 3 / Real.log 2 - 1 := by
    have h32 : ((2 : ℝ) + 1) / 2 = 3 / 2 := by norm_num
    rw [h32, Real.log_div (by norm_num) (by norm_num)]
    field_simp
  rw [hexp]

/-- Scaling exponent $C_s(p) = \frac{1}{\ln s} \ln \frac{p}{1 - p}$ of the generalized
coarse-grained curve. -/
def genC (s p : ℝ) : ℝ :=
  Real.log (p / (1 - p)) / Real.log s

lemma genC_def (s p : ℝ) : genC s p = Real.log (p / (1 - p)) / Real.log s := by
  unfold genC; rfl

@[simp]
lemma genC_apply (s p : ℝ) : genC s p = Real.log (p / (1 - p)) / Real.log s := by
  unfold genC; rfl

lemma genC_two (p : ℝ) : genC 2 p = coarseC p := by
  rw [genC_apply, coarseC_apply]

/-- Generalized coarse-grained density curve $\tilde{\rho}_{s, p}(x) =
A_s(p)(1 - B_s(p) x^{-1 + C_s(p)})$ interpolating the subinterval midpoints
$\left(\frac{s + 1}{2 s^{n+1}}, a_n\right)$ (`Appendix B`). -/
def genCoarseDensity (s p x : ℝ) : ℝ :=
  genA s p * (1 - genB s p * x ^ (-1 + genC s p))

lemma genCoarseDensity_def (s p x : ℝ) :
    genCoarseDensity s p x = genA s p * (1 - genB s p * x ^ (-1 + genC s p)) := by
  unfold genCoarseDensity; rfl

@[simp]
lemma genCoarseDensity_apply (s p x : ℝ) :
    genCoarseDensity s p x = genA s p * (1 - genB s p * x ^ (-1 + genC s p)) := by
  unfold genCoarseDensity; rfl

lemma genCoarseDensity_two (p x : ℝ) : genCoarseDensity 2 p x = coarseDensity p x := by
  rw [genCoarseDensity_apply, coarseDensity_apply, genA_two, genB_two, genC_two]

/-- Midpoint interpolation $\tilde{\rho}_{s, p}\left(\frac{s + 1}{2 s^{n+1}}\right) = a_n$ for
general symmetric slopes $s_1 = s = 1 / s_2 > 1$ (`Appendix B`). -/
theorem genCoarseDensity_midpoint {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    (hp_crit : p ≠ s / (s + 1)) (n : ℕ) :
    genCoarseDensity s p ((s + 1) / (2 * s ^ (n + 1))) = genAmplitude s p n := by
  have hs_pos : 0 < s := by linarith
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hr_pos : 0 < s * (1 - p) / p := div_pos (mul_pos hs_pos (by linarith)) hp_pos
  have hm_pos : 0 < (s + 1) / (2 * s ^ (n + 1)) := by positivity
  have hlogs_ne : Real.log s ≠ 0 := ne_of_gt (Real.log_pos hs)
  have hpow_eq : genB s p * ((s + 1) / (2 * s ^ (n + 1))) ^ (-1 + genC s p) =
      (s * (1 - p) / p) ^ (n + 1) := by
    rw [genB_apply, Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
    conv_rhs => rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
    congr 1
    have hlog_mid : Real.log ((s + 1) / (2 * s ^ (n + 1))) =
        Real.log ((s + 1) / 2) - ((n + 1 : ℕ) : ℝ) * Real.log s := by
      have hrew : (s + 1) / (2 * s ^ (n + 1)) = ((s + 1) / 2) / s ^ (n + 1) := by ring
      rw [hrew, Real.log_div (by linarith) (by positivity), Real.log_pow]
    have hlog_r : Real.log (s * (1 - p) / p) =
        Real.log s + Real.log (1 - p) - Real.log p := by
      rw [Real.log_div (ne_of_gt (mul_pos hs_pos (by linarith))) (ne_of_gt hp_pos),
        Real.log_mul (ne_of_gt hs_pos) (ne_of_gt h1p_pos)]
    have hC : genC s p = (Real.log p - Real.log (1 - p)) / Real.log s := by
      rw [genC_apply, Real.log_div (ne_of_gt hp_pos) (ne_of_gt h1p_pos)]
    rw [hlog_mid, hlog_r, hC]
    push_cast
    field_simp
    ring
  rw [genCoarseDensity_apply, hpow_eq, genA_apply, genAmplitude_eq hs (ne_of_gt hp_pos) hp_crit n]

/-- Boundedness threshold $C_s(s / (s + 1)) = 1$ for general symmetric slopes $s > 1$
(`rds_arxiv.tex:660`). -/
theorem genC_bounded_threshold {s : ℝ} (hs : 1 < s) : genC s (s / (s + 1)) = 1 := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s + 1 ≠ 0 := by linarith
  have hlogs_ne : Real.log s ≠ 0 := ne_of_gt (Real.log_pos hs)
  have hratio : (s / (s + 1)) / (1 - s / (s + 1)) = s := by
    field_simp
    ring
  rw [genC_apply, hratio, div_self hlogs_ne]

/-- Convexity-transition threshold $C_s(s^2 / (s^2 + 1)) = 2$ for general symmetric slopes $s > 1$
(`rds_arxiv.tex:661`, `1205-1207`). -/
theorem genC_convex_threshold {s : ℝ} (hs : 1 < s) : genC s (s ^ 2 / (s ^ 2 + 1)) = 2 := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hs21 : s ^ 2 + 1 ≠ 0 := by linarith
  have hlogs_ne : Real.log s ≠ 0 := ne_of_gt (Real.log_pos hs)
  have hratio : (s ^ 2 / (s ^ 2 + 1)) / (1 - s ^ 2 / (s ^ 2 + 1)) = s ^ (2 : ℕ) := by
    field_simp
    ring
  rw [genC_apply, hratio, Real.log_pow]
  push_cast
  field_simp

/-- Strict concavity of $\tilde{\rho}_{s, p}(x)$ on $(0, \infty)$ for $s > 1$ and
$s^2 / (s^2 + 1) < p < 1$. -/
theorem strictConcaveOn_genCoarseDensity {s p : ℝ} (hs : 1 < s)
    (hp_conv : s ^ 2 / (s ^ 2 + 1) < p) (hp1 : p < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (genCoarseDensity s p) := by
  have hs_pos : 0 < s := by linarith
  have hs21 : 0 < s ^ 2 + 1 := by positivity
  have hp0 : 1 / 2 < p := by
    have hhalf : (1 : ℝ) / 2 < s ^ 2 / (s ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) hs21]
      nlinarith
    linarith
  have hp_gt_crit : s / (s + 1) < p := by
    have hlt : s / (s + 1) < s ^ 2 / (s ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by linarith) hs21]
      nlinarith
    linarith
  have hden : 0 < (s + 1) * p - s := by
    rw [div_lt_iff₀ (by linarith)] at hp_gt_crit
    linarith
  have hA : 0 < genA s p := by
    rw [genA_apply]
    exact div_pos (by linarith) hden
  have hB : 0 < genB s p := by
    rw [genB_apply]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hs_pos (by linarith)) (by linarith)) _
  have hC : 2 < genC s p := by
    rw [genC_apply, lt_div_iff₀ (Real.log_pos hs)]
    have hlog_sq : 2 * Real.log s = Real.log (s ^ (2 : ℕ)) := by
      rw [Real.log_pow]
      norm_num
    rw [hlog_sq]
    refine Real.log_lt_log (by positivity) ?_
    rw [lt_div_iff₀ (by linarith)]
    rw [div_lt_iff₀ hs21] at hp_conv
    nlinarith
  have hfun : genCoarseDensity s p =
      fun x ↦ genA s p - (genA s p * genB s p) * x ^ (-1 + genC s p) := by
    ext x
    rw [genCoarseDensity_apply]
    ring
  rw [hfun]
  exact strictConcaveOn_const_sub_mul_of_strictConvexOn (mul_pos hA hB)
    ((strictConvexOn_rpow (by linarith)).subset Ioi_subset_Ici_self (convex_Ioi 0))

/-- Strict convexity of $\tilde{\rho}_{s, p}(x)$ on $(0, \infty)$ for $s > 1$ and
$p \in (1/2, s^2 / (s^2 + 1)) \setminus \{s / (s + 1)\}$. -/
theorem strictConvexOn_genCoarseDensity {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p)
    (hp_conv : p < s ^ 2 / (s ^ 2 + 1)) (hp_crit : p ≠ s / (s + 1)) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (genCoarseDensity s p) := by
  have hs_pos : 0 < s := by linarith
  have hs21 : 0 < s ^ 2 + 1 := by positivity
  have hp1 : p < 1 := by
    have hlt : s ^ 2 / (s ^ 2 + 1) < 1 := by
      rw [div_lt_one hs21]
      linarith
    linarith
  have hB : 0 < genB s p := by
    rw [genB_apply]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hs_pos (by linarith)) (by linarith)) _
  rcases lt_or_gt_of_ne hp_crit with hlt | hgt
  · have hden : (s + 1) * p - s < 0 := by
      rw [lt_div_iff₀ (by linarith)] at hlt
      linarith
    have hA : genA s p < 0 := by
      rw [genA_apply]
      exact div_neg_of_pos_of_neg (by linarith) hden
    have hC : genC s p < 1 := by
      rw [genC_apply, div_lt_one (Real.log_pos hs)]
      refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hfun : genCoarseDensity s p =
        fun x ↦ genA s p + (-genA s p * genB s p) * x ^ (-1 + genC s p) := by
      ext x
      rw [genCoarseDensity_apply]
      ring
    rw [hfun]
    exact strictConvexOn_const_add_mul_of_strictConvexOn (mul_pos (by linarith) hB)
      (strictConvexOn_rpow_Ioi_of_neg (by linarith))
  · have hden : 0 < (s + 1) * p - s := by
      rw [div_lt_iff₀ (by linarith)] at hgt
      linarith
    have hA : 0 < genA s p := by
      rw [genA_apply]
      exact div_pos (by linarith) hden
    have hC1 : 1 < genC s p := by
      rw [genC_apply, one_lt_div (Real.log_pos hs)]
      refine Real.log_lt_log hs_pos ?_
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hC2 : genC s p < 2 := by
      rw [genC_apply, div_lt_iff₀ (Real.log_pos hs)]
      have hlog_sq : 2 * Real.log s = Real.log (s ^ (2 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      rw [hlog_sq]
      refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_lt_iff₀ (by linarith)]
      rw [lt_div_iff₀ hs21] at hp_conv
      nlinarith
    have hfun : genCoarseDensity s p =
        fun x ↦ genA s p - (genA s p * genB s p) * x ^ (-1 + genC s p) := by
      ext x
      rw [genCoarseDensity_apply]
      ring
    rw [hfun]
    exact strictConvexOn_const_sub_mul_of_strictConcaveOn (mul_pos hA hB)
      ((Real.strictConcaveOn_rpow (by linarith) (by linarith)).subset
        Ioi_subset_Ici_self (convex_Ioi 0))

end

end Papers.arxiv_2308_09269
