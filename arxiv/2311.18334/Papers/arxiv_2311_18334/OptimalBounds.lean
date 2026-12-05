module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2311_18334.SystemModel
public import Papers.arxiv_2311_18334.ApproxEigenvalues
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certified Uniqueness and Numerical Bounds for Optimal Aperture Ratios

This module certifies the numerical optimization claims of Lemma IV.1 (`lm:Capacity_highSNR`,
`eq:op_sep_antenna`, `eq:alpha_3x3`, `eq:alpha_3x2`) in Agustin and Mestre, *Near-Field
Beamfocusing with Polarized Antennas* (`arXiv:2311.18334v1`, 2023), using only elementary
analytic Taylor bounds and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, we prove:
* For the $(3, 3)$ tripole-tripole configuration, $\alpha^{3 \times 3}$ admits a unique global
  maximizer $\epsilon^* \in (0, \infty)$, with
  $\epsilon^* \in (0.90575, 0.90585)$ and $\alpha^{3 \times 3}(\epsilon^*) \in (-0.77945, -0.77935)$
  (certifying $\epsilon^* \approx 0.9058$ and $\alpha^{3 \times 3}(\epsilon^*) \approx -0.7794$).
* For the $(3, 2)$ tripole-dipole configuration, $\alpha^{3 \times 2}$ admits a unique global
  maximizer $\epsilon^* \in (0, \infty)$, with
  $\epsilon^* \in (0.71435, 0.71445)$ and $\alpha^{3 \times 2}(\epsilon^*) \in (4.63385, 4.63395)$
  (certifying $\epsilon^* \approx 0.7144$ and $\alpha^{3 \times 2}(\epsilon^*) \approx 4.6339$).

## Main declarations

* `Papers.«arxiv-2311.18334».existsUnique_isMaxOn_alpha3x3`,
  `Papers.«arxiv-2311.18334».isMaxOn_alpha3x3_bounds`,
  `Papers.«arxiv-2311.18334».exists_isMaxOn_alpha3x3_certified`
* `Papers.«arxiv-2311.18334».existsUnique_isMaxOn_alpha3x2`,
  `Papers.«arxiv-2311.18334».isMaxOn_alpha3x2_bounds`,
  `Papers.«arxiv-2311.18334».exists_isMaxOn_alpha3x2_certified`

## Source correspondence

* `lm:Capacity_highSNR`, `eq:op_sep_antenna`, `eq:alpha_3x3` ->
  `existsUnique_isMaxOn_alpha3x3`, `isMaxOn_alpha3x3_bounds`, `exists_isMaxOn_alpha3x3_certified`
* `lm:Capacity_highSNR`, `eq:op_sep_antenna`, `eq:alpha_3x2` ->
  `existsUnique_isMaxOn_alpha3x2`, `isMaxOn_alpha3x2_bounds`, `exists_isMaxOn_alpha3x2_certified`
-/

public section

namespace Papers.arxiv_2311_18334

/-! ### Part 1: Elementary Taylor bounds for $\arctan$, $\pi/4$, and $\log$ -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f' x) : 0 ≤ f b := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x (interior_subset hx)).deriv]
        exact hpos x (interior_subset hx))
  simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) hb hb

private noncomputable def arctanPoly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1)

private lemma arctanPoly_zero (n : ℕ) : arctanPoly n 0 = 0 := by
  dsimp [arctanPoly]
  exact Finset.sum_eq_zero fun k _ ↦ by simp

private lemma hasDerivAt_arctanPoly (n : ℕ) (t : ℝ) :
    HasDerivAt (arctanPoly n) ((1 - (-(t ^ 2)) ^ n) / (1 + t ^ 2)) t := by
  change HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1)) _ t
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1))
      (∑ k ∈ Finset.range n, (-(t ^ 2)) ^ k) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)
    have hdiv := hpow.div_const ((2 * (k : ℝ) + 1))
    convert hdiv using 1
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [show (-(t ^ 2)) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) by
      rw [neg_eq_neg_one_mul, mul_pow, pow_mul]]
    field_simp [hne]
  convert hsum using 1
  have hne : -(t ^ 2) ≠ 1 := by nlinarith [sq_nonneg t]
  rw [geom_sum_eq hne]
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  have hd' : -(t ^ 2) - 1 ≠ 0 := by nlinarith [sq_nonneg t]
  field_simp [hd, hd']
  ring

private lemma arctanPoly_even_le_arctan (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanPoly (2 * m) x ≤ Real.arctan x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.arctan t - arctanPoly (2 * m) t)
    (f' := fun t ↦ (t ^ 2) ^ (2 * m) / (1 + t ^ 2)) hx
    (by simp [arctanPoly_zero])
    (fun t _ ↦ by
      convert (Real.hasDerivAt_arctan' t).fun_sub (hasDerivAt_arctanPoly (2 * m) t) using 1
      rw [Even.neg_pow (even_two_mul m)]
      have hd : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hd]; ring)
    (fun t _ ↦ by positivity)
  linarith

private lemma arctan_le_arctanPoly_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ arctanPoly (2 * m + 1) x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ arctanPoly (2 * m + 1) t - Real.arctan t)
    (f' := fun t ↦ (t ^ 2) ^ (2 * m + 1) / (1 + t ^ 2)) hx
    (by simp [arctanPoly_zero])
    (fun t _ ↦ by
      convert (hasDerivAt_arctanPoly (2 * m + 1) t).fun_sub (Real.hasDerivAt_arctan' t) using 1
      rw [Odd.neg_pow ⟨m, rfl⟩]
      have hd : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hd]; ring)
    (fun t _ ↦ by positivity)
  linarith

private lemma arctan_taylor_lower_3 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  have h := arctanPoly_even_le_arctan 1 hx
  dsimp [arctanPoly] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h; linarith

private lemma arctan_taylor_upper_5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have h := arctan_le_arctanPoly_odd 1 hx
  dsimp [arctanPoly] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h; linarith

private lemma arctan_taylor_lower_7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  have h := arctanPoly_even_le_arctan 2 hx
  dsimp [arctanPoly] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h; linarith

private lemma arctan_taylor_upper_9 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  have h := arctan_le_arctanPoly_odd 2 hx
  dsimp [arctanPoly] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h; linarith

private lemma arctan_taylor_lower_11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 ≤ Real.arctan x := by
  have h := arctanPoly_even_le_arctan 3 hx
  dsimp [arctanPoly] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h; linarith

private lemma pi_div_four_eq_machin :
    Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h3 : Real.arctan 1 + Real.arctan (1 / 239) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  rw [Real.arctan_one] at h3
  linarith

private lemma pi_div_four_bounds :
    78539816 / 100000000 < Real.pi / 4 ∧ Real.pi / 4 < 78539818 / 100000000 := by
  rw [pi_div_four_eq_machin]
  have h5l := arctan_taylor_lower_11 (x := (1 / 5 : ℝ)) (by norm_num)
  have h5u := arctan_taylor_upper_9 (x := (1 / 5 : ℝ)) (by norm_num)
  have h239l := arctan_taylor_lower_11 (x := (1 / 239 : ℝ)) (by norm_num)
  have h239u := arctan_taylor_upper_9 (x := (1 / 239 : ℝ)) (by norm_num)
  constructor <;> linarith

private lemma arctan_eq_pi_div_four_sub {x : ℝ} (hx : 0 < x) :
    Real.arctan x = Real.pi / 4 - Real.arctan ((1 - x) / (1 + x)) := by
  have hmul : x * ((1 - x) / (1 + x)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    nlinarith [sq_nonneg x]
  have hadd := Real.arctan_add hmul
  have harg : (x + (1 - x) / (1 + x)) / (1 - x * ((1 - x) / (1 + x))) = 1 := by
    have h1 : 1 + x ≠ 0 := by linarith
    have hden : 1 - x * ((1 - x) / (1 + x)) ≠ 0 := by linarith
    rw [div_eq_one_iff_eq hden]
    field_simp [h1]; ring
  rw [harg, Real.arctan_one] at hadd
  linarith

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + t ^ 9 / 4 := by
  have hlog_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hq : (1 + x) / (1 - x) ≠ 0 := div_ne_zero h1 h2
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hdiv := hnum.fun_div hden h2
    convert hdiv.log hq using 1
    have hd : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [h1, h2, hd]; ring
  have hpoly_deriv : ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
    intro x
    have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1; ring
    have hp5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).div_const (5 : ℝ) using 1; ring
    have hp7 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 7) (x ^ 6) x := by
      convert (hasDerivAt_pow 7 x).div_const (7 : ℝ) using 1; ring
    exact ((((hasDerivAt_id x).fun_add hp3).fun_add hp5).fun_add hp7).const_mul 2
  have hmono_of : ∀ (f f' : ℝ → ℝ), f 0 = 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), 0 ≤ f' x) → 0 ≤ f t := by
    intro f f' hf0 hfd hfp
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
        (fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hfd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hfd x (interior_subset hx)).deriv]; exact hfp x (interior_subset hx))
    simpa [hf0] using hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  constructor
  · have h := hmono_of
      (fun s ↦ Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7))
      (fun x ↦ 2 * x ^ 8 / (1 - x ^ 2)) (by simp)
      (fun x hx ↦ by
        convert (hlog_deriv x hx).fun_sub (hpoly_deriv x) using 1
        have hd : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
        field_simp [hd]; ring)
      (fun x hx ↦ by
        have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        positivity)
    linarith
  · have h := hmono_of
      (fun s ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7) + s ^ 9 / 4 -
        Real.log ((1 + s) / (1 - s)))
      (fun x ↦ x ^ 8 * (1 - 9 * x ^ 2) / (4 * (1 - x ^ 2))) (by simp)
      (fun x hx ↦ by
        have hp9 : HasDerivAt (fun s : ℝ ↦ s ^ 9 / 4) (9 * x ^ 8 / 4) x := by
          convert (hasDerivAt_pow 9 x).div_const (4 : ℝ) using 1
        convert ((hpoly_deriv x).fun_add hp9).fun_sub (hlog_deriv x hx) using 1
        have hd : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
        field_simp [hd]; ring)
      (fun x hx ↦ by
        have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hnum : 0 ≤ 1 - 9 * x ^ 2 := by nlinarith [hx.1, hx.2]
        positivity)
    linarith

private lemma log_two_bounds :
    69314716 / 100000000 < Real.log 2 ∧ Real.log 2 < 69314719 / 100000000 := by
  have h1 := log_one_add_div_one_sub_bounds (t := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
  have h2 := log_one_add_div_one_sub_bounds (t := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 by norm_num] at h1
  rw [show (1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ)) = 9 / 8 by norm_num] at h2
  have hlog2 : Real.log (2 : ℝ) = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    conv_lhs => rw [show (2 : ℝ) = (4 / 3) ^ 2 * (9 / 8) by norm_num]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hlog2]
  constructor <;> linarith

/-! ### Part 2: Reduced variables $u(\epsilon) = (\epsilon^2 + 1)\zeta(\epsilon)$ and
$w(\epsilon) = (\epsilon^2 + 1)^{-1}$ -/

private noncomputable def uAux (ε : ℝ) : ℝ := (ε ^ 2 + 1) * zeta ε

private noncomputable def wAux (ε : ℝ) : ℝ := 1 / (ε ^ 2 + 1)

private lemma one_lt_uAux {ε : ℝ} (hε : 0 < ε) : 1 < uAux ε := by
  dsimp [uAux]
  have hd : 0 < ε ^ 2 + 1 := by positivity
  have hm := mul_lt_mul_of_pos_left (one_div_sq_add_one_lt_zeta hε) hd
  rwa [mul_one_div_cancel hd.ne'] at hm

private lemma wAux_pos (ε : ℝ) : 0 < wAux ε := by dsimp [wAux]; positivity

private lemma wAux_lt_one {ε : ℝ} (hε : 0 < ε) : wAux ε < 1 := by
  dsimp [wAux]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hε]

private lemma hasDerivAt_zeta {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt zeta ((wAux ε - zeta ε) / ε) ε := by
  have heq : zeta =ᶠ[nhds ε] fun t ↦ Real.arctan t / t := by
    filter_upwards [eventually_ne_nhds hε.ne'] with t ht
    exact zeta_of_ne_zero ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert (Real.hasDerivAt_arctan' ε).fun_div (hasDerivAt_id' ε) hε.ne' using 1
  rw [zeta_of_ne_zero hε.ne']
  dsimp [wAux]
  have h1 : ε ^ 2 + 1 ≠ 0 := by positivity
  have h2 : 1 + ε ^ 2 ≠ 0 := by positivity
  field_simp [hε.ne', h1, h2]; ring

private lemma hasDerivAt_uAux {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt uAux ((1 + uAux ε - 2 * uAux ε * wAux ε) / ε) ε := by
  change HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) * zeta t) _ ε
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * ε) ε := by
    simpa using (hasDerivAt_pow 2 ε).add_const (1 : ℝ)
  convert h1.fun_mul (hasDerivAt_zeta hε) using 1
  dsimp [uAux, wAux]
  have hd : ε ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hε.ne', hd]; ring

private lemma hasDerivAt_wAux_div {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt wAux (-2 * wAux ε * (1 - wAux ε) / ε) ε := by
  change HasDerivAt (fun t : ℝ ↦ 1 / (t ^ 2 + 1)) _ ε
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * ε) ε := by
    simpa using (hasDerivAt_pow 2 ε).add_const (1 : ℝ)
  have hd : ε ^ 2 + 1 ≠ 0 := by positivity
  convert (hasDerivAt_const ε (1 : ℝ)).fun_div h1 hd using 1
  dsimp [wAux]
  field_simp [hε.ne', hd]; ring

private lemma uAux_deriv_num_eq {ε : ℝ} :
    1 + uAux ε - 2 * uAux ε * wAux ε = 1 + (ε ^ 2 - 1) * zeta ε := by
  dsimp [uAux, wAux]
  have hd : ε ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]; ring

private lemma uAux_deriv_num_pos {ε : ℝ} (hε : 0 < ε) :
    0 < 1 + uAux ε - 2 * uAux ε * wAux ε := by
  rw [uAux_deriv_num_eq]
  have hz1 : zeta ε < 1 := zeta_lt_one_of_pos hε
  have hz0 : 0 < zeta ε := zeta_pos ε
  nlinarith [sq_pos_of_pos hε]

private lemma strictMonoOn_uAux : StrictMonoOn uAux (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_uAux hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
  have hx0 : 0 < x := interior_subset hx
  rw [(hasDerivAt_uAux hx0).deriv]
  exact div_pos (uAux_deriv_num_pos hx0) hx0

private lemma uAux_le_one_add_two_thirds_sq {ε : ℝ} (hε : 0 < ε) (hsq : ε ^ 2 ≤ 2 / 3) :
    uAux ε ≤ 1 + 2 / 3 * ε ^ 2 := by
  dsimp [uAux]
  rw [zeta_of_ne_zero hε.ne']
  have hup := arctan_taylor_upper_5 hε.le
  have hz : Real.arctan ε / ε ≤ 1 - ε ^ 2 / 3 + ε ^ 4 / 5 := by
    rw [div_le_iff₀ hε]
    linarith [show (1 - ε ^ 2 / 3 + ε ^ 4 / 5) * ε = ε - ε ^ 3 / 3 + ε ^ 5 / 5 by ring]
  have hprod : (ε ^ 2 + 1) * (Real.arctan ε / ε) ≤
      (ε ^ 2 + 1) * (1 - ε ^ 2 / 3 + ε ^ 4 / 5) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have hrem : (ε ^ 2 + 1) * (1 - ε ^ 2 / 3 + ε ^ 4 / 5) =
      1 + 2 / 3 * ε ^ 2 - ε ^ 4 * (2 - 3 * ε ^ 2) / 15 := by ring
  rw [hrem] at hprod
  have hneg : 0 ≤ ε ^ 4 * (2 - 3 * ε ^ 2) / 15 := by
    have : 0 ≤ 2 - 3 * ε ^ 2 := by linarith
    positivity
  linarith

private lemma uAux_bounds_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let v : ℝ := (1 - x) / (1 + x)
    (x ^ 2 + 1) / x * (78539816 / 100000000 -
        (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9)) < uAux x ∧
      uAux x < (x ^ 2 + 1) / x * (78539818 / 100000000 -
        (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)) := by
  intro v
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have hpi := pi_div_four_bounds
  have hvl := arctan_taylor_lower_7 hv0
  have hvu := arctan_taylor_upper_9 hv0
  have hu_eq : uAux x = (x ^ 2 + 1) / x * Real.arctan x := by
    dsimp [uAux]; rw [zeta_of_ne_zero hx0.ne']; ring
  rw [hu_eq, arctan_eq_pi_div_four_sub hx0]
  have hc : 0 < (x ^ 2 + 1) / x := by positivity
  exact ⟨mul_lt_mul_of_pos_left (by linarith) hc, mul_lt_mul_of_pos_left (by linarith) hc⟩

/-! ### Part 3: Generic unimodal maximizer criterion -/

private lemma existsUnique_isMaxOn_of_derivFactor {G c H : ℝ → ℝ} {x₀ a b : ℝ}
    (hx₀ : 0 < x₀) (ha : x₀ ≤ a) (hab : a < b)
    (hG : ∀ x > 0, HasDerivAt G (c x * H x) x)
    (hc : ∀ x > 0, 0 < c x)
    (hH_pos_left : ∀ x, 0 < x → x ≤ x₀ → 0 < H x)
    (hH_cont : ContinuousOn H (Set.Ici x₀))
    (hH_anti : StrictAntiOn H (Set.Ici x₀))
    (hHa : 0 < H a) (hHb : H b < 0) :
    ∃ ε_star : ℝ, a < ε_star ∧ ε_star < b ∧ H ε_star = 0 ∧
      IsMaxOn G (Set.Ioi 0) ε_star ∧
      (∀ ε', 0 < ε' → IsMaxOn G (Set.Ioi 0) ε' → ε' = ε_star) := by
  have hH_cont_ab : ContinuousOn H (Set.Icc a b) :=
    hH_cont.mono (fun x hx ↦ ha.trans hx.1)
  obtain ⟨ε_star, hε_mem, hH_star⟩ :=
    intermediate_value_Icc' hab.le hH_cont_ab ⟨hHb.le, hHa.le⟩
  have ha_lt : a < ε_star := lt_of_le_of_ne hε_mem.1 (fun h ↦ by linarith [h ▸ hH_star])
  have hlt_b : ε_star < b := lt_of_le_of_ne hε_mem.2 (fun h ↦ by linarith [h ▸ hH_star])
  have hε_x₀ : x₀ < ε_star := ha.trans_lt ha_lt
  have hε_pos : 0 < ε_star := hx₀.trans hε_x₀
  have hH_pos : ∀ x, 0 < x → x < ε_star → 0 < H x := by
    intro x hx0 hxlt
    by_cases hle : x ≤ x₀
    · exact hH_pos_left x hx0 hle
    · have h := hH_anti (Set.mem_Ici.mpr (not_le.mp hle).le) (Set.mem_Ici.mpr hε_x₀.le) hxlt
      linarith
  have hH_neg : ∀ x, ε_star < x → H x < 0 := by
    intro x hxgt
    have h := hH_anti (Set.mem_Ici.mpr hε_x₀.le) (Set.mem_Ici.mpr (hε_x₀.trans hxgt).le) hxgt
    linarith
  have hG_inc : StrictMonoOn G (Set.Ioc 0 ε_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ε_star)
      (fun x hx ↦ (hG x hx.1).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
    rw [interior_Ioc] at hx
    rw [(hG x hx.1).deriv]
    exact mul_pos (hc x hx.1) (hH_pos x hx.1 hx.2)
  have hG_dec : StrictAntiOn G (Set.Ici ε_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici ε_star)
      (fun x hx ↦ (hG x (hε_pos.trans_le hx)).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hε_pos.trans (Set.mem_Ioi.mp hx)
    rw [(hG x hxpos).deriv]
    exact mul_neg_of_pos_of_neg (hc x hxpos) (hH_neg x (Set.mem_Ioi.mp hx))
  have hstrict : ∀ ε' > 0, ε' ≠ ε_star → G ε' < G ε_star := by
    intro ε' hε' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hG_inc ⟨hε', hlt.le⟩ ⟨hε_pos, le_rfl⟩ hlt
    · exact hG_dec (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
  refine ⟨ε_star, ha_lt, hlt_b, hH_star, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro ε' hε'
    by_cases hne : ε' = ε_star
    · rw [hne]
    · exact (hstrict ε' (Set.mem_Ioi.mp hε') hne).le
  · intro ε' hε' hmax'
    rw [isMaxOn_iff] at hmax'
    by_contra hne
    linarith [hstrict ε' hε' hne, hmax' ε_star hε_pos]

private lemma isMaxOn_logb_two_iff {G : ℝ → ℝ} (hGpos : ∀ ε > 0, 0 < G ε) {ε_star : ℝ}
    (hε : 0 < ε_star) :
    IsMaxOn (fun ε ↦ Real.logb 2 (G ε)) (Set.Ioi 0) ε_star ↔
      IsMaxOn G (Set.Ioi 0) ε_star := by
  simp only [isMaxOn_iff]
  constructor
  · intro h ε hε0
    exact (Real.logb_le_logb (by norm_num) (hGpos ε hε0) (hGpos ε_star hε)).mp (h ε hε0)
  · intro h ε hε0
    exact (Real.logb_le_logb (by norm_num) (hGpos ε hε0) (hGpos ε_star hε)).mpr (h ε hε0)

/-! ### Part 4: Certified uniqueness and numerical bounds for $\alpha^{3 \times 3}$ -/

private noncomputable def gainProd3x3 (ε : ℝ) : ℝ :=
  2 * zeta ε * (zeta ε + 1 / (ε ^ 2 + 1)) * (zeta ε - 1 / (ε ^ 2 + 1))

private lemma alpha3x3_eq_logb_gainProd3x3 (ε : ℝ) :
    alpha3x3 ε = Real.logb 2 (gainProd3x3 ε) := by
  rw [alpha3x3_def]; rfl

private lemma gainProd3x3_pos {ε : ℝ} (hε : 0 < ε) : 0 < gainProd3x3 ε := by
  dsimp [gainProd3x3]
  have hz := zeta_pos ε
  have hs := sub_one_div_sq_add_one_pos hε
  positivity

private lemma gainProd3x3_eq_uw (ε : ℝ) :
    gainProd3x3 ε = 2 * wAux ε ^ 3 * uAux ε * (uAux ε ^ 2 - 1) := by
  dsimp [gainProd3x3, uAux, wAux]
  have hd : ε ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]; ring

private noncomputable def derivFactor3x3 (ε : ℝ) : ℝ :=
  -3 * uAux ε ^ 2 + 3 * uAux ε + 5 - 1 / uAux ε - 4 * wAux ε

private lemma hasDerivAt_gainProd3x3 {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt gainProd3x3 (2 * wAux ε ^ 3 * uAux ε / ε * derivFactor3x3 ε) ε := by
  rw [show gainProd3x3 = fun t ↦ 2 * wAux t ^ 3 * uAux t * (uAux t ^ 2 - 1) from
    funext gainProd3x3_eq_uw]
  have hu := hasDerivAt_uAux hε
  have hw := hasDerivAt_wAux_div hε
  have h1 := ((hw.pow 3).const_mul 2).fun_mul hu
  have h2 := (hu.pow 2).sub_const (1 : ℝ)
  convert h1.fun_mul h2 using 1
  dsimp [derivFactor3x3]
  have hu_ne : uAux ε ≠ 0 := (zero_lt_one.trans (one_lt_uAux hε)).ne'
  field_simp [hε.ne', hu_ne]; ring

private lemma derivFactor3x3_pos_of_le {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 3 / 4) :
    0 < derivFactor3x3 ε := by
  have hsq : ε ^ 2 ≤ 9 / 16 := by nlinarith
  have hu1 : 1 < uAux ε := one_lt_uAux hε
  have hu_pos : 0 < uAux ε := zero_lt_one.trans hu1
  have hu_hi : uAux ε ≤ 1 + 2 / 3 * ε ^ 2 := uAux_le_one_add_two_thirds_sq hε (by linarith)
  have hz_lo : 1 - ε ^ 2 / 3 ≤ zeta ε := by
    rw [zeta_of_ne_zero hε.ne', le_div_iff₀ hε]
    linarith [arctan_taylor_lower_3 hε.le,
      show (1 - ε ^ 2 / 3) * ε = ε - ε ^ 3 / 3 by ring]
  have hnum : uAux ε * derivFactor3x3 ε =
      (uAux ε - 1) * (1 - 3 * uAux ε ^ 2) + 4 * ε ^ 2 * zeta ε := by
    dsimp [derivFactor3x3, uAux, wAux]
    have hd : ε ^ 2 + 1 ≠ 0 := by positivity
    have hz_ne : zeta ε ≠ 0 := (zeta_pos ε).ne'
    field_simp [hd, hz_ne]; ring
  suffices hpos : 0 < uAux ε * derivFactor3x3 ε from pos_of_mul_pos_right hpos hu_pos.le
  rw [hnum]
  set u := uAux ε
  set uhi := 1 + 2 / 3 * ε ^ 2
  have hmono_u : (uhi - 1) * (1 - 3 * uhi ^ 2) ≤ (u - 1) * (1 - 3 * u ^ 2) := by
    have hdiff : (u - 1) * (1 - 3 * u ^ 2) - (uhi - 1) * (1 - 3 * uhi ^ 2) =
        (uhi - u) * (3 * (u ^ 2 + u * uhi + uhi ^ 2) - 3 * (u + uhi) - 1) := by ring
    have h1 : 0 ≤ uhi - u := sub_nonneg.mpr hu_hi
    have h2 : 0 ≤ 3 * (u ^ 2 + u * uhi + uhi ^ 2) - 3 * (u + uhi) - 1 := by
      nlinarith [hu1, hu_hi]
    nlinarith [mul_nonneg h1 h2]
  have hz_mul : 4 * ε ^ 2 * (1 - ε ^ 2 / 3) ≤ 4 * ε ^ 2 * zeta ε :=
    mul_le_mul_of_nonneg_left hz_lo (by positivity)
  have hpoly : (uhi - 1) * (1 - 3 * uhi ^ 2) + 4 * ε ^ 2 * (1 - ε ^ 2 / 3) =
      4 / 9 * ε ^ 2 * (6 - 9 * ε ^ 2 - 2 * ε ^ 4) := by dsimp [uhi]; ring
  have ht_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hquad : 0 < 6 - 9 * ε ^ 2 - 2 * ε ^ 4 := by nlinarith [sq_nonneg (ε ^ 2 - 9 / 16)]
  have hmain : 0 < 4 / 9 * ε ^ 2 * (6 - 9 * ε ^ 2 - 2 * ε ^ 4) := by positivity
  linarith

private lemma uAux_three_fourths_gt : 132 / 100 < uAux (3 / 4) := by
  have h := (uAux_bounds_of_Ioc (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).1
  norm_num at h; linarith

private lemma hasDerivAt_derivFactor3x3 {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt derivFactor3x3
      (((-6 * uAux ε + 3 + 1 / uAux ε ^ 2) * (1 + uAux ε - 2 * uAux ε * wAux ε) +
        8 * wAux ε * (1 - wAux ε)) / ε) ε := by
  change HasDerivAt (fun t : ℝ ↦
    -3 * uAux t ^ 2 + 3 * uAux t + 5 - 1 / uAux t - 4 * wAux t) _ ε
  have hu := hasDerivAt_uAux hε
  have hw := hasDerivAt_wAux_div hε
  have hu_ne : uAux ε ≠ 0 := (zero_lt_one.trans (one_lt_uAux hε)).ne'
  have hu2 : HasDerivAt (fun t ↦ uAux t ^ 2) _ ε := hu.pow 2
  have hinv := (hasDerivAt_const ε (1 : ℝ)).fun_div hu hu_ne
  have h1 := (((((hu2.const_mul (-3)).fun_add (hu.const_mul 3)).add_const 5).fun_sub
    hinv).fun_sub (hw.const_mul 4))
  convert h1 using 1
  field_simp [hε.ne', hu_ne]; ring

private lemma strictAntiOn_derivFactor3x3 : StrictAntiOn derivFactor3x3 (Set.Ici (3 / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (3 / 4))
    (fun x hx ↦ (hasDerivAt_derivFactor3x3
      (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx
  have hx' : 3 / 4 < x := Set.mem_Ioi.mp hx
  have hx0 : 0 < x := by linarith
  rw [(hasDerivAt_derivFactor3x3 hx0).deriv]
  refine div_neg_of_neg_of_pos ?_ hx0
  have hu_ge : 132 / 100 < uAux x :=
    uAux_three_fourths_gt.trans (strictMonoOn_uAux (by norm_num) hx0 hx')
  have hcoef : -6 * uAux x + 3 + 1 / uAux x ^ 2 < -43 / 10 := by
    have hinv : 1 / uAux x ^ 2 < 1 / (132 / 100 : ℝ) ^ 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
    linarith
  have hdu : 9 / 16 < 1 + uAux x - 2 * uAux x * wAux x := by
    rw [uAux_deriv_num_eq]
    have hz1 : zeta x < 1 := zeta_lt_one_of_pos hx0
    have hz0 : 0 < zeta x := zeta_pos x
    have hxsq : 9 / 16 < x ^ 2 := by nlinarith
    by_cases hx1 : x ^ 2 ≤ 1 <;> nlinarith
  have hw_bnd : 8 * wAux x * (1 - wAux x) ≤ 2 := by nlinarith [sq_nonneg (2 * wAux x - 1)]
  nlinarith

private lemma uAux_a33_bounds :
    14791837 / 10000000 < uAux (90575 / 100000) ∧
      uAux (90575 / 100000) < 14791838 / 10000000 := by
  have h := uAux_bounds_of_Ioc (x := (90575 / 100000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma uAux_m33_bounds :
    14792308 / 10000000 < uAux (90580 / 100000) ∧
      uAux (90580 / 100000) < 14792310 / 10000000 := by
  have h := uAux_bounds_of_Ioc (x := (90580 / 100000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma uAux_b33_bounds :
    14792780 / 10000000 < uAux (90585 / 100000) ∧
      uAux (90585 / 100000) < 14792781 / 10000000 := by
  have h := uAux_bounds_of_Ioc (x := (90585 / 100000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma derivFactor3x3_a33_bounds :
    0 < derivFactor3x3 (90575 / 100000) ∧
      derivFactor3x3 (90575 / 100000) < 21 / 100000 := by
  obtain ⟨hul, huh⟩ := uAux_a33_bounds
  dsimp [derivFactor3x3, wAux]
  have hinv_u : 1 / (14791838 / 10000000 : ℝ) < 1 / uAux (90575 / 100000) :=
    one_div_lt_one_div_of_lt (by linarith) huh
  have hinv_l : 1 / uAux (90575 / 100000) < 1 / (14791837 / 10000000 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hul
  constructor <;> nlinarith

private lemma derivFactor3x3_b33_neg : derivFactor3x3 (90585 / 100000) < 0 := by
  obtain ⟨hul, huh⟩ := uAux_b33_bounds
  dsimp [derivFactor3x3, wAux]
  have hinv_u : 1 / (14792781 / 10000000 : ℝ) < 1 / uAux (90585 / 100000) :=
    one_div_lt_one_div_of_lt (by linarith) huh
  nlinarith

private lemma gainProd3x3_existsUnique_and_bounds :
    ∃ ε_star : ℝ,
      90575 / 100000 < ε_star ∧ ε_star < 90585 / 100000 ∧
      58260 / 100000 < gainProd3x3 ε_star ∧ gainProd3x3 ε_star < 58261 / 100000 ∧
      IsMaxOn gainProd3x3 (Set.Ioi 0) ε_star ∧
      (∀ ε', 0 < ε' → IsMaxOn gainProd3x3 (Set.Ioi 0) ε' → ε' = ε_star) := by
  have hcont : ContinuousOn derivFactor3x3 (Set.Ici (3 / 4)) := fun x hx ↦
    (hasDerivAt_derivFactor3x3 (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  obtain ⟨ε_star, ha, hb, _, hmax, huniq⟩ := existsUnique_isMaxOn_of_derivFactor
    (G := gainProd3x3) (c := fun ε ↦ 2 * wAux ε ^ 3 * uAux ε / ε) (H := derivFactor3x3)
    (x₀ := 3 / 4) (a := 90575 / 100000) (b := 90585 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx ↦ hasDerivAt_gainProd3x3 hx)
    (fun x hx ↦ by
      have hw := wAux_pos x; have hu := zero_lt_one.trans (one_lt_uAux hx); positivity)
    (fun x hx0 hxle ↦ derivFactor3x3_pos_of_le hx0 hxle)
    hcont strictAntiOn_derivFactor3x3
    derivFactor3x3_a33_bounds.1 derivFactor3x3_b33_neg
  have hlo : 58260 / 100000 < gainProd3x3 ε_star := by
    have hm_le : gainProd3x3 (90580 / 100000) ≤ gainProd3x3 ε_star :=
      isMaxOn_iff.mp hmax _ (by norm_num)
    have hgm : 58260 / 100000 < gainProd3x3 (90580 / 100000) := by
      rw [gainProd3x3_eq_uw]; obtain ⟨hul, _⟩ := uAux_m33_bounds; dsimp [wAux]
      have hprod : (14792308 / 10000000 : ℝ) * ((14792308 / 10000000) ^ 2 - 1) <
          uAux (90580 / 100000) * (uAux (90580 / 100000) ^ 2 - 1) := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hprod
        (by positivity : (0 : ℝ) < 2 * (1 / ((90580 / 100000 : ℝ) ^ 2 + 1)) ^ 3)
      norm_num at hmul; linarith
    exact hgm.trans_le hm_le
  have hhi : gainProd3x3 ε_star < 58261 / 100000 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gainProd3x3 _ ha
      (fun x hx ↦ (hasDerivAt_gainProd3x3 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_gainProd3x3 (by linarith [hx.1]))
    have hξ0 : 0 < ξ := by linarith [hξ.1]
    have hw_le : wAux ξ ≤ wAux (90575 / 100000) := by
      dsimp [wAux]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hξ.1])
    have hu_le : uAux ξ < 14792781 / 10000000 :=
      (strictMonoOn_uAux hξ0 (by norm_num) (hξ.2.trans hb)).trans uAux_b33_bounds.2
    have hH_le : derivFactor3x3 ξ < 21 / 100000 :=
      (strictAntiOn_derivFactor3x3 (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr (by linarith [hξ.1])) hξ.1).trans derivFactor3x3_a33_bounds.2
    have hslope_le : 2 * wAux ξ ^ 3 * uAux ξ / ξ * derivFactor3x3 ξ < 1 / 1000 := by
      have hw_pos := wAux_pos ξ; have hu_pos := zero_lt_one.trans (one_lt_uAux hξ0)
      have hw3 : wAux ξ ^ 3 ≤ (1 / ((90575 / 100000 : ℝ) ^ 2 + 1)) ^ 3 :=
        pow_le_pow_left₀ hw_pos.le hw_le 3
      have hdiv : 2 * wAux ξ ^ 3 * uAux ξ / ξ ≤
          2 * (1 / ((90575 / 100000 : ℝ) ^ 2 + 1)) ^ 3 * (14792781 / 10000000) /
            (90575 / 100000) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (by linarith) hu_le.le hu_pos.le (by positivity)) (by norm_num) hξ.1.le
      have hdiv_num : 2 * wAux ξ ^ 3 * uAux ξ / ξ < 1 := by norm_num at hdiv; linarith
      have hc_pos : 0 < 2 * wAux ξ ^ 3 * uAux ξ / ξ := by positivity
      by_cases hHs : 0 ≤ derivFactor3x3 ξ <;> nlinarith
    have hdiff_le : gainProd3x3 ε_star - gainProd3x3 (90575 / 100000) <
        1 / 1000 * (ε_star - 90575 / 100000) :=
      (div_lt_iff₀ (sub_pos.mpr ha)).mp (hslope.symm ▸ hslope_le)
    have hga : gainProd3x3 (90575 / 100000) < 582606 / 1000000 := by
      rw [gainProd3x3_eq_uw]; obtain ⟨hul, huh⟩ := uAux_a33_bounds; dsimp [wAux]
      have hprod : uAux (90575 / 100000) * (uAux (90575 / 100000) ^ 2 - 1) <
          (14791838 / 10000000 : ℝ) * ((14791838 / 10000000) ^ 2 - 1) := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hprod
        (by positivity : (0 : ℝ) < 2 * (1 / ((90575 / 100000 : ℝ) ^ 2 + 1)) ^ 3)
      norm_num at hmul; linarith
    linarith
  exact ⟨ε_star, ha, hb, hlo, hhi, hmax, huniq⟩

private lemma logb_two_bounds_3x3 {y : ℝ}
    (hlo : 58260 / 100000 < y) (hhi : y < 58261 / 100000) :
    -77945 / 100000 < Real.logb 2 y ∧ Real.logb 2 y < -77935 / 100000 := by
  have hy_pos : 0 < y := by linarith
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith [hlog2.1]
  have hrew : ∀ z : ℝ, 0 < z → Real.logb 2 z = Real.log (2 * z) / Real.log 2 - 1 := by
    intro z hz
    rw [Real.logb, Real.log_mul (by norm_num) hz.ne', add_div, div_self hlog2_pos.ne']; ring
  have hmono_lo := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) hlo
  have hmono_hi := Real.logb_lt_logb (b := 2) (by norm_num) hy_pos hhi
  constructor
  · rw [hrew (58260 / 100000) (by norm_num)] at hmono_lo
    set t : ℝ := 1652 / 21652
    have htb := (log_one_add_div_one_sub_bounds (t := t) (by dsimp [t]; norm_num)
      (by dsimp [t]; norm_num)).1
    rw [show (1 + t) / (1 - t) = 2 * (58260 / 100000 : ℝ) by dsimp [t]; norm_num] at htb
    have hlog_lo : 15289 / 100000 < Real.log (2 * (58260 / 100000)) := by
      dsimp [t] at htb; norm_num at htb; linarith
    have hdiv : 22055 / 100000 < Real.log (2 * (58260 / 100000)) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]; nlinarith
    linarith
  · rw [hrew (58261 / 100000) (by norm_num)] at hmono_hi
    set t : ℝ := 16522 / 216522
    have htb := (log_one_add_div_one_sub_bounds (t := t) (by dsimp [t]; norm_num)
      (by dsimp [t]; norm_num)).2
    rw [show (1 + t) / (1 - t) = 2 * (58261 / 100000 : ℝ) by dsimp [t]; norm_num] at htb
    have hlog_hi : Real.log (2 * (58261 / 100000)) < 15291 / 100000 := by
      dsimp [t] at htb; norm_num at htb; linarith
    have hdiv : Real.log (2 * (58261 / 100000)) / Real.log 2 < 22065 / 100000 := by
      rw [div_lt_iff₀ hlog2_pos]; nlinarith
    linarith

/-! ### Part 5: Certified uniqueness and numerical bounds for $\alpha^{3 \times 2}$ -/

private noncomputable def gainProd3x2 (ε : ℝ) : ℝ :=
  8 * zeta ε * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) *
    (zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2)

private lemma alpha3x2_eq_logb_gainProd3x2 (ε : ℝ) :
    alpha3x2 ε = Real.logb 2 (gainProd3x2 ε) := by
  rw [alpha3x2_def]; rfl

private lemma gainProd3x2_pos {ε : ℝ} (hε : 0 < ε) : 0 < gainProd3x2 ε := by
  dsimp [gainProd3x2]
  have hz := zeta_pos ε; have h3 := add_sq_sub_one_div_sq_pos hε; positivity

private lemma gainProd3x2_eq_uw (ε : ℝ) :
    gainProd3x2 ε =
      8 * wAux ε ^ 3 * uAux ε * (3 * uAux ε + 3 + 2 * wAux ε) * (uAux ε + 1 - 2 * wAux ε) := by
  dsimp [gainProd3x2, uAux, wAux]
  have hd : ε ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]; ring

private noncomputable def derivFactor3x2 (ε : ℝ) : ℝ :=
  -9 * uAux ε ^ 2 - 16 * uAux ε * wAux ε ^ 2 + 36 * uAux ε * wAux ε - 15 * uAux ε -
    32 * wAux ε ^ 3 + 12 * wAux ε ^ 2 + 32 * wAux ε - 3 +
    (-4 * wAux ε ^ 2 - 4 * wAux ε + 3) / uAux ε

private lemma hasDerivAt_gainProd3x2 {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt gainProd3x2 (8 * wAux ε ^ 3 * uAux ε / ε * derivFactor3x2 ε) ε := by
  rw [show gainProd3x2 = fun t ↦
      8 * wAux t ^ 3 * uAux t * (3 * uAux t + 3 + 2 * wAux t) * (uAux t + 1 - 2 * wAux t) from
    funext gainProd3x2_eq_uw]
  have hu := hasDerivAt_uAux hε
  have hw := hasDerivAt_wAux_div hε
  have h1 := ((hw.pow 3).const_mul 8).fun_mul hu
  have h2 := ((hu.const_mul 3).add_const 3).fun_add (hw.const_mul 2)
  have h3 := (hu.add_const 1).fun_sub (hw.const_mul 2)
  convert (h1.fun_mul h2).fun_mul h3 using 1
  dsimp [derivFactor3x2]
  have hu_ne : uAux ε ≠ 0 := (zero_lt_one.trans (one_lt_uAux hε)).ne'
  field_simp [hε.ne', hu_ne]; ring

private lemma derivFactor3x2_pos_of_le {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 3 / 5) :
    0 < derivFactor3x2 ε := by
  have ht_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have ht_le : ε ^ 2 ≤ 9 / 25 := by nlinarith
  have hu1 : 1 < uAux ε := one_lt_uAux hε
  have hu_pos : 0 < uAux ε := zero_lt_one.trans hu1
  have hu_hi : uAux ε ≤ 1 + 2 / 3 * ε ^ 2 := uAux_le_one_add_two_thirds_sq hε (by linarith)
  set a : ℝ := uAux ε - 1
  set b : ℝ := 1 - wAux ε
  have ha0 : 0 < a := sub_pos.mpr hu1
  have ha_le : a ≤ 2 / 3 * ε ^ 2 := by dsimp [a]; linarith
  have hb_eq : b = ε ^ 2 / (ε ^ 2 + 1) := by
    dsimp [b, wAux]
    have hd : ε ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hd]; ring
  have hb0 : 0 < b := by rw [hb_eq]; positivity
  suffices hpos : 0 < uAux ε * derivFactor3x2 ε from pos_of_mul_pos_right hpos hu_pos.le
  have hnum : uAux ε * derivFactor3x2 ε =
      (48 * b - 104 * b ^ 2 + 32 * b ^ 3) + (32 * a * b + 32 * a * b ^ 3) -
        (9 * a ^ 3 + 16 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b + 22 * a ^ 2 +
          116 * a * b ^ 2 + 8 * a) := by
    have hu_eq : uAux ε = 1 + a := by dsimp [a]; ring
    have hw_eq : wAux ε = 1 - b := by dsimp [b]; ring
    have hu_ne : uAux ε ≠ 0 := hu_pos.ne'
    dsimp [derivFactor3x2]; field_simp [hu_ne]; rw [hu_eq, hw_eq]; ring
  rw [hnum]
  set ah : ℝ := 2 / 3 * ε ^ 2
  have hneg_le : 9 * a ^ 3 + 16 * a ^ 2 * b ^ 2 + 4 * a ^ 2 * b + 22 * a ^ 2 +
      116 * a * b ^ 2 + 8 * a ≤
      9 * ah ^ 3 + 16 * ah ^ 2 * b ^ 2 + 4 * ah ^ 2 * b + 22 * ah ^ 2 +
        116 * ah * b ^ 2 + 8 * ah := by
    have ha2 : a ^ 2 ≤ ah ^ 2 := by nlinarith
    have ha3 : a ^ 3 ≤ ah ^ 3 := by nlinarith
    nlinarith [sq_nonneg b]
  have hpos_drop : 0 ≤ 32 * a * b + 32 * a * b ^ 3 := by positivity
  have hlb : (48 * b - 104 * b ^ 2 + 32 * b ^ 3) -
      (9 * ah ^ 3 + 16 * ah ^ 2 * b ^ 2 + 4 * ah ^ 2 * b + 22 * ah ^ 2 +
        116 * ah * b ^ 2 + 8 * ah) =
      8 * ε ^ 2 * (48 - 38 * ε ^ 2 - 170 * ε ^ 4 - 147 * ε ^ 6 - 30 * ε ^ 8 - 3 * ε ^ 10) /
        (9 * (ε ^ 2 + 1) ^ 3) := by
    rw [hb_eq]; dsimp [ah]
    have hd : ε ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hd]; ring
  have hpoly_pos :
      0 < 48 - 38 * ε ^ 2 - 170 * ε ^ 4 - 147 * ε ^ 6 - 30 * ε ^ 8 - 3 * ε ^ 10 := by
    set t : ℝ := ε ^ 2
    have ht2 : t ^ 2 ≤ (9 / 25) ^ 2 := by nlinarith
    have ht3 : t ^ 3 ≤ (9 / 25) ^ 3 := by nlinarith
    have ht4 : t ^ 4 ≤ (9 / 25) ^ 4 := by nlinarith
    have ht5 : t ^ 5 ≤ (9 / 25) ^ 5 := by nlinarith
    have heq : 48 - 38 * ε ^ 2 - 170 * ε ^ 4 - 147 * ε ^ 6 - 30 * ε ^ 8 - 3 * ε ^ 10 =
        48 - 38 * t - 170 * t ^ 2 - 147 * t ^ 3 - 30 * t ^ 4 - 3 * t ^ 5 := by dsimp [t]; ring
    rw [heq]; linarith
  have hfrac_pos : 0 < 8 * ε ^ 2 *
      (48 - 38 * ε ^ 2 - 170 * ε ^ 4 - 147 * ε ^ 6 - 30 * ε ^ 8 - 3 * ε ^ 10) /
      (9 * (ε ^ 2 + 1) ^ 3) := by positivity
  linarith

private lemma uAux_three_fifths_gt : 122 / 100 < uAux (3 / 5) := by
  have h := (uAux_bounds_of_Ioc (x := (3 / 5 : ℝ)) (by norm_num) (by norm_num)).1
  norm_num at h; linarith

private lemma hasDerivAt_derivFactor3x2 {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt derivFactor3x2
      (((-18 * uAux ε - 16 * wAux ε ^ 2 + 36 * wAux ε - 15 +
          (4 * wAux ε ^ 2 + 4 * wAux ε - 3) / uAux ε ^ 2) *
          (1 + uAux ε - 2 * uAux ε * wAux ε) +
        (-32 * uAux ε * wAux ε + 36 * uAux ε - 96 * wAux ε ^ 2 + 24 * wAux ε + 32 -
          (8 * wAux ε + 4) / uAux ε) * (-2 * wAux ε * (1 - wAux ε))) / ε) ε := by
  change HasDerivAt (fun t : ℝ ↦
    -9 * uAux t ^ 2 - 16 * uAux t * wAux t ^ 2 + 36 * uAux t * wAux t - 15 * uAux t -
      32 * wAux t ^ 3 + 12 * wAux t ^ 2 + 32 * wAux t - 3 +
      (-4 * wAux t ^ 2 - 4 * wAux t + 3) / uAux t) _ ε
  have hu := hasDerivAt_uAux hε
  have hw := hasDerivAt_wAux_div hε
  have hu_ne : uAux ε ≠ 0 := (zero_lt_one.trans (one_lt_uAux hε)).ne'
  have hu2 : HasDerivAt (fun t ↦ uAux t ^ 2) _ ε := hu.pow 2
  have hw2 : HasDerivAt (fun t ↦ wAux t ^ 2) _ ε := hw.pow 2
  have hw3 : HasDerivAt (fun t ↦ wAux t ^ 3) _ ε := hw.pow 3
  have hfrac := (((hw2.const_mul (-4)).fun_sub (hw.const_mul 4)).add_const 3).fun_div hu hu_ne
  have ha1 := hu2.const_mul (-9)
  have ha2 := (hu.const_mul 16).fun_mul hw2
  have ha3 := (hu.const_mul 36).fun_mul hw
  have ha4 := hu.const_mul 15
  have ha5 := hw3.const_mul 32
  have ha6 := hw2.const_mul 12
  have ha7 := hw.const_mul 32
  have hcomb := (((((((ha1.fun_sub ha2).fun_add ha3).fun_sub ha4).fun_sub ha5).fun_add
    ha6).fun_add ha7).sub_const 3).fun_add hfrac
  convert hcomb using 1
  field_simp [hε.ne', hu_ne]; ring

private lemma strictAntiOn_derivFactor3x2 : StrictAntiOn derivFactor3x2 (Set.Ici (3 / 5)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (3 / 5))
    (fun x hx ↦ (hasDerivAt_derivFactor3x2
      (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx
  have hx' : 3 / 5 < x := Set.mem_Ioi.mp hx
  have hx0 : 0 < x := by linarith
  rw [(hasDerivAt_derivFactor3x2 hx0).deriv]
  refine div_neg_of_neg_of_pos ?_ hx0
  have hu_ge : 122 / 100 < uAux x :=
    uAux_three_fifths_gt.trans (strictMonoOn_uAux (by norm_num) hx0 hx')
  have hw0 : 0 < wAux x := wAux_pos x
  have hw_le : wAux x < 25 / 34 := by
    dsimp [wAux]
    rw [show (25 / 34 : ℝ) = 1 / ((3 / 5 : ℝ) ^ 2 + 1) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  have hw1 : wAux x < 1 := wAux_lt_one hx0
  have hdu : 0 < 1 + uAux x - 2 * uAux x * wAux x := uAux_deriv_num_pos hx0
  have hdw : -2 * wAux x * (1 - wAux x) < 0 := by nlinarith
  have hpart_u : -18 * uAux x - 16 * wAux x ^ 2 + 36 * wAux x - 15 +
      (4 * wAux x ^ 2 + 4 * wAux x - 3) / uAux x ^ 2 < 0 := by
    have hq1 : -16 * wAux x ^ 2 + 36 * wAux x ≤ 21 := by nlinarith [sq_nonneg (4 * wAux x - 9 / 2)]
    have hq2 : (4 * wAux x ^ 2 + 4 * wAux x - 3) / uAux x ^ 2 ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hpart_w : 0 < -32 * uAux x * wAux x + 36 * uAux x - 96 * wAux x ^ 2 + 24 * wAux x + 32 -
      (8 * wAux x + 4) / uAux x := by
    have h1 : 15 < (36 - 32 * wAux x) * uAux x := by nlinarith
    have h2 : 96 * wAux x ^ 2 - 24 * wAux x < 35 := by
      have hfac : 0 < (25 / 34 - wAux x) * (96 * wAux x + 48) := by nlinarith
      nlinarith
    have h3 : (8 * wAux x + 4) / uAux x < 9 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  linarith [mul_neg_of_neg_of_pos hpart_u hdu, mul_neg_of_pos_of_neg hpart_w hdw]

private lemma uAux_a32_bounds :
    13114363 / 10000000 < uAux (71435 / 100000) ∧
      uAux (71435 / 100000) < 13114365 / 10000000 := by
  have h := uAux_bounds_of_Ioc (x := (71435 / 100000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma uAux_m32_bounds :
    13114765 / 10000000 < uAux (71440 / 100000) ∧
      uAux (71440 / 100000) < 13114767 / 10000000 := by
  have h := uAux_bounds_of_Ioc (x := (71440 / 100000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma uAux_b32_bounds :
    13115168 / 10000000 < uAux (71445 / 100000) ∧
      uAux (71445 / 100000) < 13115169 / 10000000 := by
  have h := uAux_bounds_of_Ioc (x := (71445 / 100000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma derivFactor3x2_a32_bounds :
    0 < derivFactor3x2 (71435 / 100000) ∧
      derivFactor3x2 (71435 / 100000) < 13 / 10000 := by
  obtain ⟨hul, huh⟩ := uAux_a32_bounds
  dsimp [derivFactor3x2, wAux]
  set u := uAux (71435 / 100000)
  have hinv_u : (13114365 / 10000000 : ℝ)⁻¹ < u⁻¹ := inv_strictAnti₀ (by linarith) huh
  have hinv_l : u⁻¹ < (13114363 / 10000000 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hul
  set c : ℝ := -4 * (1 / ((71435 / 100000 : ℝ) ^ 2 + 1)) ^ 2 -
    4 * (1 / ((71435 / 100000 : ℝ) ^ 2 + 1)) + 3
  have hc_neg : c < 0 := by dsimp [c]; norm_num
  have hc_div_lo : c * (13114363 / 10000000 : ℝ)⁻¹ < c / u := by
    rw [div_eq_mul_inv]; exact mul_lt_mul_of_neg_left hinv_l hc_neg
  have hc_div_hi : c / u < c * (13114365 / 10000000 : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_lt_mul_of_neg_left hinv_u hc_neg
  dsimp [c] at hc_div_lo hc_div_hi
  constructor <;> nlinarith

private lemma derivFactor3x2_b32_neg : derivFactor3x2 (71445 / 100000) < 0 := by
  obtain ⟨hul, huh⟩ := uAux_b32_bounds
  dsimp [derivFactor3x2, wAux]
  set u := uAux (71445 / 100000)
  have hinv_u : (13115169 / 10000000 : ℝ)⁻¹ < u⁻¹ := inv_strictAnti₀ (by linarith) huh
  set c : ℝ := -4 * (1 / ((71445 / 100000 : ℝ) ^ 2 + 1)) ^ 2 -
    4 * (1 / ((71445 / 100000 : ℝ) ^ 2 + 1)) + 3
  have hc_neg : c < 0 := by dsimp [c]; norm_num
  have hc_div_hi : c / u < c * (13115169 / 10000000 : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_lt_mul_of_neg_left hinv_u hc_neg
  dsimp [c] at hc_div_hi
  nlinarith

private lemma gainProd3x2_existsUnique_and_bounds :
    ∃ ε_star : ℝ,
      71435 / 100000 < ε_star ∧ ε_star < 71445 / 100000 ∧
      248288 / 10000 < gainProd3x2 ε_star ∧ gainProd3x2 ε_star < 248289 / 10000 ∧
      IsMaxOn gainProd3x2 (Set.Ioi 0) ε_star ∧
      (∀ ε', 0 < ε' → IsMaxOn gainProd3x2 (Set.Ioi 0) ε' → ε' = ε_star) := by
  have hcont : ContinuousOn derivFactor3x2 (Set.Ici (3 / 5)) := fun x hx ↦
    (hasDerivAt_derivFactor3x2 (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  obtain ⟨ε_star, ha, hb, _, hmax, huniq⟩ := existsUnique_isMaxOn_of_derivFactor
    (G := gainProd3x2) (c := fun ε ↦ 8 * wAux ε ^ 3 * uAux ε / ε) (H := derivFactor3x2)
    (x₀ := 3 / 5) (a := 71435 / 100000) (b := 71445 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx ↦ hasDerivAt_gainProd3x2 hx)
    (fun x hx ↦ by
      have hw := wAux_pos x; have hu := zero_lt_one.trans (one_lt_uAux hx); positivity)
    (fun x hx0 hxle ↦ derivFactor3x2_pos_of_le hx0 hxle)
    hcont strictAntiOn_derivFactor3x2
    derivFactor3x2_a32_bounds.1 derivFactor3x2_b32_neg
  have hlo : 248288 / 10000 < gainProd3x2 ε_star := by
    have hm_le : gainProd3x2 (71440 / 100000) ≤ gainProd3x2 ε_star :=
      isMaxOn_iff.mp hmax _ (by norm_num)
    have hgm : 248288 / 10000 < gainProd3x2 (71440 / 100000) := by
      rw [gainProd3x2_eq_uw]; obtain ⟨hul, _⟩ := uAux_m32_bounds; dsimp [wAux]
      set u := uAux (71440 / 100000)
      set w : ℝ := 1 / ((71440 / 100000 : ℝ) ^ 2 + 1)
      have h1 : 0 < 3 * (13114765 / 10000000 : ℝ) + 3 + 2 * w := by dsimp [w]; norm_num
      have h2 : 0 < (13114765 / 10000000 : ℝ) + 1 - 2 * w := by dsimp [w]; norm_num
      have hprod : (13114765 / 10000000 : ℝ) * (3 * (13114765 / 10000000) + 3 + 2 * w) *
          ((13114765 / 10000000) + 1 - 2 * w) <
          u * (3 * u + 3 + 2 * w) * (u + 1 - 2 * w) := by
        have hp1 : (13114765 / 10000000 : ℝ) * (3 * (13114765 / 10000000) + 3 + 2 * w) <
            u * (3 * u + 3 + 2 * w) := by nlinarith
        nlinarith
      have hmul := mul_lt_mul_of_pos_left hprod (by dsimp [w]; positivity : 0 < 8 * w ^ 3)
      have hval : 248288 / 10000 < 8 * w ^ 3 *
          ((13114765 / 10000000 : ℝ) * (3 * (13114765 / 10000000) + 3 + 2 * w) *
            ((13114765 / 10000000) + 1 - 2 * w)) := by dsimp [w]; norm_num
      linarith
    exact hgm.trans_le hm_le
  have hhi : gainProd3x2 ε_star < 248289 / 10000 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gainProd3x2 _ ha
      (fun x hx ↦ (hasDerivAt_gainProd3x2 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_gainProd3x2 (by linarith [hx.1]))
    have hξ0 : 0 < ξ := by linarith [hξ.1]
    have hw_le : wAux ξ ≤ wAux (71435 / 100000) := by
      dsimp [wAux]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hξ.1])
    have hu_le : uAux ξ < 13115169 / 10000000 :=
      (strictMonoOn_uAux hξ0 (by norm_num) (hξ.2.trans hb)).trans uAux_b32_bounds.2
    have hH_le : derivFactor3x2 ξ < 13 / 10000 :=
      (strictAntiOn_derivFactor3x2 (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr (by linarith [hξ.1])) hξ.1).trans derivFactor3x2_a32_bounds.2
    have hslope_le : 8 * wAux ξ ^ 3 * uAux ξ / ξ * derivFactor3x2 ξ < 1 / 100 := by
      have hw_pos := wAux_pos ξ; have hu_pos := zero_lt_one.trans (one_lt_uAux hξ0)
      have hw3 : wAux ξ ^ 3 ≤ (1 / ((71435 / 100000 : ℝ) ^ 2 + 1)) ^ 3 :=
        pow_le_pow_left₀ hw_pos.le hw_le 3
      have hdiv : 8 * wAux ξ ^ 3 * uAux ξ / ξ ≤
          8 * (1 / ((71435 / 100000 : ℝ) ^ 2 + 1)) ^ 3 * (13115169 / 10000000) /
            (71435 / 100000) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (by linarith) hu_le.le hu_pos.le (by positivity)) (by norm_num) hξ.1.le
      have hdiv_num : 8 * wAux ξ ^ 3 * uAux ξ / ξ < 5 := by norm_num at hdiv; linarith
      have hc_pos : 0 < 8 * wAux ξ ^ 3 * uAux ξ / ξ := by positivity
      by_cases hHs : 0 ≤ derivFactor3x2 ξ <;> nlinarith
    have hdiff_le : gainProd3x2 ε_star - gainProd3x2 (71435 / 100000) <
        1 / 100 * (ε_star - 71435 / 100000) :=
      (div_lt_iff₀ (sub_pos.mpr ha)).mp (hslope.symm ▸ hslope_le)
    have hga : gainProd3x2 (71435 / 100000) < 2482888 / 100000 := by
      rw [gainProd3x2_eq_uw]; obtain ⟨hul, huh⟩ := uAux_a32_bounds; dsimp [wAux]
      set u := uAux (71435 / 100000)
      set w : ℝ := 1 / ((71435 / 100000 : ℝ) ^ 2 + 1)
      have h1 : 0 < 3 * u + 3 + 2 * w := by dsimp [w]; linarith
      have h2 : 0 < u + 1 - 2 * w := by dsimp [w]; linarith
      have hprod : u * (3 * u + 3 + 2 * w) * (u + 1 - 2 * w) <
          (13114365 / 10000000 : ℝ) * (3 * (13114365 / 10000000) + 3 + 2 * w) *
            ((13114365 / 10000000) + 1 - 2 * w) := by
        have hp1 : u * (3 * u + 3 + 2 * w) <
            (13114365 / 10000000 : ℝ) * (3 * (13114365 / 10000000) + 3 + 2 * w) := by nlinarith
        nlinarith
      have hmul := mul_lt_mul_of_pos_left hprod (by dsimp [w]; positivity : 0 < 8 * w ^ 3)
      have hval : 8 * w ^ 3 *
          ((13114365 / 10000000 : ℝ) * (3 * (13114365 / 10000000) + 3 + 2 * w) *
            ((13114365 / 10000000) + 1 - 2 * w)) < 2482888 / 100000 := by dsimp [w]; norm_num
      linarith
    linarith
  exact ⟨ε_star, ha, hb, hlo, hhi, hmax, huniq⟩

private lemma logb_two_bounds_3x2 {y : ℝ}
    (hlo : 248288 / 10000 < y) (hhi : y < 248289 / 10000) :
    463385 / 100000 < Real.logb 2 y ∧ Real.logb 2 y < 463395 / 100000 := by
  have hy_pos : 0 < y := by linarith
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith [hlog2.1]
  have hrew : ∀ z : ℝ, 0 < z → Real.logb 2 z = 5 - Real.log (32 / z) / Real.log 2 := by
    intro z hz
    have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [Real.logb, Real.log_div (by norm_num) hz.ne', h32, sub_div,
      mul_div_cancel_right₀ _ hlog2_pos.ne']
    ring
  have hmono_lo := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) hlo
  have hmono_hi := Real.logb_lt_logb (b := 2) (by norm_num) hy_pos hhi
  constructor
  · rw [hrew (248288 / 10000) (by norm_num)] at hmono_lo
    set t : ℝ := 71712 / 568288
    have htb := (log_one_add_div_one_sub_bounds (t := t) (by dsimp [t]; norm_num)
      (by dsimp [t]; norm_num)).2
    rw [show (1 + t) / (1 - t) = 32 / (248288 / 10000 : ℝ) by dsimp [t]; norm_num] at htb
    have hlog_hi : Real.log (32 / (248288 / 10000)) < 25374 / 100000 := by
      dsimp [t] at htb; norm_num at htb; linarith
    have hdiv : Real.log (32 / (248288 / 10000)) / Real.log 2 < 36615 / 100000 := by
      rw [div_lt_iff₀ hlog2_pos]; nlinarith
    linarith
  · rw [hrew (248289 / 10000) (by norm_num)] at hmono_hi
    set t : ℝ := 71711 / 568289
    have htb := (log_one_add_div_one_sub_bounds (t := t) (by dsimp [t]; norm_num)
      (by dsimp [t]; norm_num)).1
    rw [show (1 + t) / (1 - t) = 32 / (248289 / 10000 : ℝ) by dsimp [t]; norm_num] at htb
    have hlog_lo : 253726 / 1000000 < Real.log (32 / (248289 / 10000)) := by
      dsimp [t] at htb; norm_num at htb; linarith
    have hdiv : 36605 / 100000 < Real.log (32 / (248289 / 10000)) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]; nlinarith
    linarith

/-! ### Part 6: Public certified uniqueness and 4-decimal bound theorems -/

/-- The $(3, 3)$ aperture gain function $\alpha^{3 \times 3}$ admits a unique global maximizer on
$(0, \infty)$ (Lemma IV.1, `eq:op_sep_antenna`). -/
theorem existsUnique_isMaxOn_alpha3x3 :
    ∃! ε_star : ℝ, 0 < ε_star ∧ IsMaxOn alpha3x3 (Set.Ioi 0) ε_star := by
  obtain ⟨ε_star, ha, _, _, _, hmax, huniq⟩ := gainProd3x3_existsUnique_and_bounds
  have hε_pos : 0 < ε_star := by linarith
  have heq : alpha3x3 = fun ε ↦ Real.logb 2 (gainProd3x3 ε) := funext alpha3x3_eq_logb_gainProd3x3
  refine ⟨ε_star, ⟨hε_pos, ?_⟩, ?_⟩
  · rw [heq]
    exact (isMaxOn_logb_two_iff (fun _ h ↦ gainProd3x3_pos h) hε_pos).mpr hmax
  · intro ε' ⟨hε'pos, hmax'⟩
    rw [heq] at hmax'
    exact huniq ε' hε'pos ((isMaxOn_logb_two_iff (fun _ h ↦ gainProd3x3_pos h) hε'pos).mp hmax')

/-- Any global maximizer $\epsilon^* > 0$ of $\alpha^{3 \times 3}$ satisfies the four-decimal
certified bounds $\epsilon^* \in (0.90575, 0.90585)$ and
$\alpha^{3 \times 3}(\epsilon^*) \in (-0.77945, -0.77935)$ (Lemma IV.1, `eq:op_sep_antenna`). -/
theorem isMaxOn_alpha3x3_bounds {ε_star : ℝ} (hε : 0 < ε_star)
    (hmax : IsMaxOn alpha3x3 (Set.Ioi 0) ε_star) :
    90575 / 100000 < ε_star ∧ ε_star < 90585 / 100000 ∧
      -77945 / 100000 < alpha3x3 ε_star ∧ alpha3x3 ε_star < -77935 / 100000 := by
  obtain ⟨ε₀, ha, hb, hglo, hghi, _, huniq⟩ := gainProd3x3_existsUnique_and_bounds
  have heq : alpha3x3 = fun ε ↦ Real.logb 2 (gainProd3x3 ε) := funext alpha3x3_eq_logb_gainProd3x3
  rw [heq] at hmax
  have hε_eq : ε_star = ε₀ :=
    huniq ε_star hε ((isMaxOn_logb_two_iff (fun _ h ↦ gainProd3x3_pos h) hε).mp hmax)
  subst hε_eq
  rw [alpha3x3_eq_logb_gainProd3x3]
  obtain ⟨hl, hu⟩ := logb_two_bounds_3x3 hglo hghi
  exact ⟨ha, hb, hl, hu⟩

/-- Certified Lemma IV.1 (`eq:op_sep_antenna`, `eq:alpha_3x3`) for the $(3, 3)$ tripole-tripole
configuration: there exists a unique global maximizer $\epsilon^* > 0$ of $\alpha^{3 \times 3}$,
satisfying $\epsilon^* \in (0.90575, 0.90585)$ and
$\alpha^{3 \times 3}(\epsilon^*) \in (-0.77945, -0.77935)$. -/
theorem exists_isMaxOn_alpha3x3_certified :
    ∃ ε_star : ℝ, (0 < ε_star ∧ IsMaxOn alpha3x3 (Set.Ioi 0) ε_star) ∧
      (∀ ε', 0 < ε' → IsMaxOn alpha3x3 (Set.Ioi 0) ε' → ε' = ε_star) ∧
      90575 / 100000 < ε_star ∧ ε_star < 90585 / 100000 ∧
      -77945 / 100000 < alpha3x3 ε_star ∧ alpha3x3 ε_star < -77935 / 100000 := by
  obtain ⟨ε_star, ⟨hε, hmax⟩, huniq⟩ := existsUnique_isMaxOn_alpha3x3
  obtain ⟨ha, hb, hl, hu⟩ := isMaxOn_alpha3x3_bounds hε hmax
  exact ⟨ε_star, ⟨hε, hmax⟩, fun ε' hε' hmax' ↦ huniq ε' ⟨hε', hmax'⟩, ha, hb, hl, hu⟩

/-- The $(3, 2)$ aperture gain function $\alpha^{3 \times 2}$ admits a unique global maximizer on
$(0, \infty)$ (Lemma IV.1, `eq:op_sep_antenna`). -/
theorem existsUnique_isMaxOn_alpha3x2 :
    ∃! ε_star : ℝ, 0 < ε_star ∧ IsMaxOn alpha3x2 (Set.Ioi 0) ε_star := by
  obtain ⟨ε_star, ha, _, _, _, hmax, huniq⟩ := gainProd3x2_existsUnique_and_bounds
  have hε_pos : 0 < ε_star := by linarith
  have heq : alpha3x2 = fun ε ↦ Real.logb 2 (gainProd3x2 ε) := funext alpha3x2_eq_logb_gainProd3x2
  refine ⟨ε_star, ⟨hε_pos, ?_⟩, ?_⟩
  · rw [heq]
    exact (isMaxOn_logb_two_iff (fun _ h ↦ gainProd3x2_pos h) hε_pos).mpr hmax
  · intro ε' ⟨hε'pos, hmax'⟩
    rw [heq] at hmax'
    exact huniq ε' hε'pos ((isMaxOn_logb_two_iff (fun _ h ↦ gainProd3x2_pos h) hε'pos).mp hmax')

/-- Any global maximizer $\epsilon^* > 0$ of $\alpha^{3 \times 2}$ satisfies the four-decimal
certified bounds $\epsilon^* \in (0.71435, 0.71445)$ and
$\alpha^{3 \times 2}(\epsilon^*) \in (4.63385, 4.63395)$ (Lemma IV.1, `eq:op_sep_antenna`). -/
theorem isMaxOn_alpha3x2_bounds {ε_star : ℝ} (hε : 0 < ε_star)
    (hmax : IsMaxOn alpha3x2 (Set.Ioi 0) ε_star) :
    71435 / 100000 < ε_star ∧ ε_star < 71445 / 100000 ∧
      463385 / 100000 < alpha3x2 ε_star ∧ alpha3x2 ε_star < 463395 / 100000 := by
  obtain ⟨ε₀, ha, hb, hglo, hghi, _, huniq⟩ := gainProd3x2_existsUnique_and_bounds
  have heq : alpha3x2 = fun ε ↦ Real.logb 2 (gainProd3x2 ε) := funext alpha3x2_eq_logb_gainProd3x2
  rw [heq] at hmax
  have hε_eq : ε_star = ε₀ :=
    huniq ε_star hε ((isMaxOn_logb_two_iff (fun _ h ↦ gainProd3x2_pos h) hε).mp hmax)
  subst hε_eq
  rw [alpha3x2_eq_logb_gainProd3x2]
  obtain ⟨hl, hu⟩ := logb_two_bounds_3x2 hglo hghi
  exact ⟨ha, hb, hl, hu⟩

/-- Certified Lemma IV.1 (`eq:op_sep_antenna`, `eq:alpha_3x2`) for the $(3, 2)$ tripole-dipole
configuration: there exists a unique global maximizer $\epsilon^* > 0$ of $\alpha^{3 \times 2}$,
satisfying $\epsilon^* \in (0.71435, 0.71445)$ and
$\alpha^{3 \times 2}(\epsilon^*) \in (4.63385, 4.63395)$. -/
theorem exists_isMaxOn_alpha3x2_certified :
    ∃ ε_star : ℝ, (0 < ε_star ∧ IsMaxOn alpha3x2 (Set.Ioi 0) ε_star) ∧
      (∀ ε', 0 < ε' → IsMaxOn alpha3x2 (Set.Ioi 0) ε' → ε' = ε_star) ∧
      71435 / 100000 < ε_star ∧ ε_star < 71445 / 100000 ∧
      463385 / 100000 < alpha3x2 ε_star ∧ alpha3x2 ε_star < 463395 / 100000 := by
  obtain ⟨ε_star, ⟨hε, hmax⟩, huniq⟩ := existsUnique_isMaxOn_alpha3x2
  obtain ⟨ha, hb, hl, hu⟩ := isMaxOn_alpha3x2_bounds hε hmax
  exact ⟨ε_star, ⟨hε, hmax⟩, fun ε' hε' hmax' ↦ huniq ε' ⟨hε', hmax'⟩, ha, hb, hl, hu⟩

end Papers.arxiv_2311_18334
