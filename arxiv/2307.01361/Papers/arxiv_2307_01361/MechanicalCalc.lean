module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.Merging

/-!
# Mechanical Calculus Inequalities

This module formalizes all sixteen auxiliary calculus inequality lemmas (`\label{mech:1}` through
`\label{mech:17}`, noting that `\label{mech:4}` does not appear in the source) from Appendix C.3
(`auxiliary.tex`, lines 410–1053) of Christof Schötz, *Quadruple Inequalities: Between
Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`), together with a machine-checked counterexample
and sharp repair for `\label{mech:17}`.

## Main declarations

* `mech_one`, `mech_two`, `mech_three`, `mech_five`, `mech_six`,
  `mech_seven`, `mech_eight`, `mech_nine`, `mech_ten`, `mech_eleven`,
  `mech_twelve`, `mech_thirteen`, `mech_fourteen`, `mech_fifteen`,
  `mech_sixteen`, `mech_seventeen`.
* `mech_seventeen_source_counterexample`, `not_mech_seventeen_source`.

## Source correspondence

* `\label{mech:1}` (`auxiliary.tex:415–468`): `mech_one`.
* `\label{mech:2}` (`auxiliary.tex:472–513`): `mech_two`.
* `\label{mech:3}` (`auxiliary.tex:517–548`): `mech_three`.
* `\label{mech:5}` (`auxiliary.tex:553–585`): `mech_five`.
* `\label{mech:6}` (`auxiliary.tex:589–636`): `mech_six`.
* `\label{mech:7}` (`auxiliary.tex:638–675`): `mech_seven`.
* `\label{mech:8}` (`auxiliary.tex:679–710`): `mech_eight`.
* `\label{mech:9}` (`auxiliary.tex:713–747`): `mech_nine`.
* `\label{mech:10}` (`auxiliary.tex:751–789`): `mech_ten`.
* `\label{mech:11}` (`auxiliary.tex:793–825`): `mech_eleven`.
* `\label{mech:12}` (`auxiliary.tex:829–863`): `mech_twelve` (with explicit positivity
  guard `0 < c` per `proof.tex:3`, matching the denominator `2c` of
  $\tau_{\sqrt{}}'(c^2) = \tau'(c)/(2c)$).
* `\label{mech:13}` (`auxiliary.tex:867–901`): `mech_thirteen`.
* `\label{mech:14}` (`auxiliary.tex:905–932`): `mech_fourteen`.
* `\label{mech:15}` (`auxiliary.tex:936–975`): `mech_fifteen`.
* `\label{mech:16}` (`auxiliary.tex:980–1008`): `mech_sixteen`.
* `\label{mech:17}` (`auxiliary.tex:1012–1048`): `mech_seventeen` (repaired form),
  `mech_seventeen_source_counterexample`, `not_mech_seventeen_source`.

## Formalization Notes

* `\label{mech:17}` (`auxiliary.tex`, lines 1012–1048; see also
  `proof.tex`, lines 478 and 483 in the proof of `\label{lmm:gbcs}`): four first-derivative
  coefficients appear with an extraneous factor `c`, writing `\frac{(1-s)c}{2}` and
  `\frac{(1+s)c}{2}` instead of `\frac{1-s}{2}` and `\frac{1+s}{2}` as computed in
  $\partial_b g + \partial_c g$ (`proof.tex`, lines 468–473) and used in $c f(c - u, c, s_{\min})$
  (`proof.tex`, lines 508–511). For $c = 1$ the verbatim expression coincides with the intended
  bound, whereas for $c \neq 1$ the verbatim inequality in `auxiliary.tex` lines 1017–1036 can
  fail under all standing and local hypotheses (witnessed by
  `mech_seventeen_source_counterexample` at $\tau(x) = x$, $b = 1/2$, $c = 3$, $s = 1/2$, and
  negated universally in `not_mech_seventeen_source`). Removing the extraneous factor `c`
  yields the sharp repaired inequality `mech_seventeen`.
-/

public section

namespace Papers.arxiv_2307_01361

open Set Filter
open scoped Topology

/-! ### Private helper lemmas -/

private lemma mul_deriv_sqrtComp_sq {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {x y : ℝ} (hy : 0 < y) :
    2 * x * deriv (sqrtComp τ) (y ^ 2) = (x / y) * derivWithin τ (Set.Ici 0) y := by
  rw [hτ.deriv_sqrtComp_eq_derivWithin (sq_pos_of_pos hy), Real.sqrt_sq hy.le]
  field_simp [hy.ne']

private lemma two_mul_sub_mul_deriv_sqrtComp_le {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {x c s : ℝ} (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1) (hscx : s * c ≤ x) :
    2 * (x - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * x + x ^ 2) ≤
      derivWithin τ (Set.Ici 0) (x - s * c) := by
  rcases (sub_nonneg.mpr hscx).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul]
    exact hτ.isConvexConcaveDeriv.derivWithin_nonneg le_rfl
  · have hsq_pos : 0 < (x - s * c) ^ 2 := sq_pos_of_pos hpos
    have hdiff_nn : 0 ≤ (1 - s) * c * ((1 + s) * c) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hc) (mul_nonneg (by linarith [hs.1]) hc)
    have hle : (x - s * c) ^ 2 ≤ c ^ 2 - 2 * s * c * x + x ^ 2 := by linarith
    have hanti := hτ.antitoneOn_deriv_sqrtComp hsq_pos (hsq_pos.trans_le hle) hle
    have hmul : 2 * (x - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * x + x ^ 2) ≤
        2 * (x - s * c) * deriv (sqrtComp τ) ((x - s * c) ^ 2) :=
      mul_le_mul_of_nonneg_left hanti (by positivity)
    rwa [mul_deriv_sqrtComp_sq hτ hpos, div_self hpos.ne', one_mul] at hmul

private lemma iteratedDeriv_two_sqrtComp_zero (τ : ℝ → ℝ) :
    iteratedDeriv 2 (sqrtComp τ) 0 = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  by_cases hd : DifferentiableAt ℝ (deriv (sqrtComp τ)) 0
  · have hneg : ∀ y < (0 : ℝ), deriv (sqrtComp τ) y = 0 := by
      intro y hy
      have hev : sqrtComp τ =ᶠ[𝓝 y] fun _ ↦ τ 0 := by
        filter_upwards [Iio_mem_nhds hy] with z (hz : z < 0)
        rw [sqrtComp_apply, Real.sqrt_eq_zero_of_nonpos hz.le]
      rw [hev.deriv_eq, deriv_const']
    have hlim : Tendsto (deriv (sqrtComp τ)) (𝓝[<] 0) (𝓝 (deriv (sqrtComp τ) 0)) :=
      hd.continuousAt.continuousWithinAt
    have hlim0 : Tendsto (deriv (sqrtComp τ)) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
        exact (hneg y hy).symm)
    have hd0 : deriv (sqrtComp τ) 0 = 0 := tendsto_nhds_unique hlim hlim0
    have hda_io : HasDerivWithinAt (deriv (sqrtComp τ)) (deriv (deriv (sqrtComp τ)) 0)
        (Set.Iio 0) 0 := hd.hasDerivAt.hasDerivWithinAt
    have hda_c : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Iio 0) 0 :=
      hasDerivWithinAt_const 0 (Set.Iio 0) 0
    have hda_io' : HasDerivWithinAt (deriv (sqrtComp τ)) 0 (Set.Iio 0) 0 :=
      hda_c.congr (fun y (hy : y < 0) ↦ hneg y hy) hd0
    rw [← hda_io.derivWithin (uniqueDiffWithinAt_Iio 0),
      hda_io'.derivWithin (uniqueDiffWithinAt_Iio 0)]
  · exact deriv_zero_of_not_differentiableAt hd

/-! ### Mechanical inequality lemmas (`\label{mech:1}`–`\label{mech:17}`) -/

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `a, b, c ≥ 0` with
`c ≤ a` and `0 ≤ a - b - 2 * c`,
`2 * (a - b - 2 * c) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) +
  derivWithin τ (Set.Ici 0) (c + b) - 2 * derivWithin τ (Set.Ici 0) (a - c) ≤ 0`. -/
theorem mech_one {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hca : c ≤ a)
    (hdiff : 0 ≤ a - b - 2 * c) :
    2 * (a - b - 2 * c) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) +
        derivWithin τ (Set.Ici 0) (c + b) - 2 * derivWithin τ (Set.Ici 0) (a - c) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hcb_le_ac : c + b ≤ a - c := by linarith
  have hd_cb : derivWithin τ (Set.Ici 0) (c + b) ≤ derivWithin τ (Set.Ici 0) (a - c) :=
    hcc.monotoneOn_derivWithin (add_nonneg hc hb) (sub_nonneg.mpr hca) hcb_le_ac
  rcases hdiff.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul, zero_add]
    have hd_nn : 0 ≤ derivWithin τ (Set.Ici 0) (a - c) :=
      hcc.derivWithin_nonneg (sub_nonneg.mpr hca)
    linarith
  · have hab_pos : 0 < a - b := by linarith
    have ha_pos : 0 < a := by linarith
    have hq_pos : 0 < (a - b) ^ 2 + 4 * c * b := by positivity
    have hanti1 : deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) ≤
        deriv (sqrtComp τ) ((a - b) ^ 2) :=
      hzc.antitoneOn_deriv_sqrtComp (sq_pos_of_pos hab_pos) hq_pos
        (le_add_of_nonneg_right (by positivity))
    have hterm1 : 2 * (a - b) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) ≤
        derivWithin τ (Set.Ici 0) (a - b) := by
      have h := mul_le_mul_of_nonneg_left hanti1 (by linarith : 0 ≤ 2 * (a - b))
      rwa [mul_deriv_sqrtComp_sq hzc hab_pos, div_self hab_pos.ne', one_mul] at h
    have hle_sq : (a - b) ^ 2 + 4 * c * b ≤ a ^ 2 := by
      have hrem : 0 ≤ b * ((a - 2 * c) + (a - b - 2 * c)) :=
        mul_nonneg hb (by linarith)
      linarith
    have hanti2 : deriv (sqrtComp τ) (a ^ 2) ≤
        deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) :=
      hzc.antitoneOn_deriv_sqrtComp hq_pos (sq_pos_of_pos ha_pos) hle_sq
    have hterm2 : 2 * c / a * derivWithin τ (Set.Ici 0) a ≤
        4 * c * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) := by
      have h := mul_le_mul_of_nonneg_left hanti2 (by linarith : 0 ≤ 4 * c)
      rw [show 4 * c * deriv (sqrtComp τ) (a ^ 2) =
          2 * (2 * c) * deriv (sqrtComp τ) (a ^ 2) by ring,
        mul_deriv_sqrtComp_sq hzc ha_pos] at h
      exact h
    have hd_ab_a : derivWithin τ (Set.Ici 0) (a - b) ≤ derivWithin τ (Set.Ici 0) a :=
      hcc.monotoneOn_derivWithin hab_pos.le ha (by linarith)
    have hscale : (1 - 2 * c / a) * derivWithin τ (Set.Ici 0) a ≤
        derivWithin τ (Set.Ici 0) (a - 2 * c) := by
      have h0 : 0 ≤ 1 - 2 * c / a := by
        rw [sub_nonneg, div_le_one ha_pos]
        linarith
      have h1 : 1 - 2 * c / a ≤ 1 := by
        have : 0 ≤ 2 * c / a := div_nonneg (by positivity) ha_pos.le
        linarith
      have hs := hcc.mul_derivWithin_le_derivWithin_mul_of_le_one h0 h1 ha_pos.le
      have harg : (1 - 2 * c / a) * a = a - 2 * c := by
        field_simp [ha_pos.ne']
      rwa [harg] at hs
    have hd_a2c_ac : derivWithin τ (Set.Ici 0) (a - 2 * c) ≤
        derivWithin τ (Set.Ici 0) (a - c) :=
      hcc.monotoneOn_derivWithin (show 0 ≤ a - 2 * c by linarith)
        (sub_nonneg.mpr hca) (by linarith)
    have hexp1 : 2 * (a - b - 2 * c) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) =
        2 * (a - b) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) -
          4 * c * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) := by ring
    have hexp2 : (1 - 2 * c / a) * derivWithin τ (Set.Ici 0) a =
        derivWithin τ (Set.Ici 0) a - 2 * c / a * derivWithin τ (Set.Ici 0) a := by ring
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `a, b, c ≥ 0` with
`c ≤ a` and `a - b - 2 * c ≤ 0`,
`-2 * (b + 2 * c - a) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) +
  derivWithin τ (Set.Ici 0) (c + b) - 2 * derivWithin τ (Set.Ici 0) (a - c) ≤ 0`. -/
theorem mech_two {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hca : c ≤ a)
    (hdiff : a - b - 2 * c ≤ 0) :
    -2 * (b + 2 * c - a) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) +
        derivWithin τ (Set.Ici 0) (c + b) - 2 * derivWithin τ (Set.Ici 0) (a - c) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  by_cases hq_pos : 0 < (a - b) ^ 2 + 4 * c * b
  · have hab_pos : 0 < a + b := by
      by_contra! hle
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      simp [ha0, hb0, hc0] at hq_pos
    have hle_sq : (a - b) ^ 2 + 4 * c * b ≤ (a + b) ^ 2 := by
      have hrem : 0 ≤ 4 * b * (a - c) := mul_nonneg (by positivity) (sub_nonneg.mpr hca)
      linarith
    have hanti : deriv (sqrtComp τ) ((a + b) ^ 2) ≤
        deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) :=
      hzc.antitoneOn_deriv_sqrtComp hq_pos (sq_pos_of_pos hab_pos) hle_sq
    have hterm1 : -2 * (b + 2 * c - a) * deriv (sqrtComp τ) ((a - b) ^ 2 + 4 * c * b) ≤
        -((b + 2 * c - a) / (a + b)) * derivWithin τ (Set.Ici 0) (a + b) := by
      have h := mul_le_mul_of_nonneg_left hanti (by linarith : 0 ≤ 2 * (b + 2 * c - a))
      rw [mul_deriv_sqrtComp_sq hzc hab_pos] at h
      linarith
    have hd_cb_ab : derivWithin τ (Set.Ici 0) (c + b) ≤ derivWithin τ (Set.Ici 0) (a + b) :=
      hcc.monotoneOn_derivWithin (add_nonneg hc hb) (add_nonneg ha hb) (by linarith)
    have hscale : (a - c) / (a + b) * derivWithin τ (Set.Ici 0) (a + b) ≤
        derivWithin τ (Set.Ici 0) (a - c) := by
      have h0 : 0 ≤ (a - c) / (a + b) := div_nonneg (sub_nonneg.mpr hca) hab_pos.le
      have h1 : (a - c) / (a + b) ≤ 1 := by
        rw [div_le_one hab_pos]
        linarith
      have hs := hcc.mul_derivWithin_le_derivWithin_mul_of_le_one h0 h1 hab_pos.le
      have harg : (a - c) / (a + b) * (a + b) = a - c := by
        field_simp [hab_pos.ne']
      rwa [harg] at hs
    have hcoeff : 1 - (b + 2 * c - a) / (a + b) = 2 * ((a - c) / (a + b)) := by
      field_simp [hab_pos.ne']
      ring
    have hsum1 : -((b + 2 * c - a) / (a + b)) * derivWithin τ (Set.Ici 0) (a + b) +
        derivWithin τ (Set.Ici 0) (a + b) =
        2 * ((a - c) / (a + b) * derivWithin τ (Set.Ici 0) (a + b)) := by
      calc -((b + 2 * c - a) / (a + b)) * derivWithin τ (Set.Ici 0) (a + b) +
            derivWithin τ (Set.Ici 0) (a + b)
          = (1 - (b + 2 * c - a) / (a + b)) * derivWithin τ (Set.Ici 0) (a + b) := by ring
        _ = 2 * ((a - c) / (a + b) * derivWithin τ (Set.Ici 0) (a + b)) := by
            rw [hcoeff]; ring
    linarith
  · have hq0 : (a - b) ^ 2 + 4 * c * b = 0 :=
      le_antisymm (not_lt.mp hq_pos) (add_nonneg (sq_nonneg _) (by positivity))
    have hab0 : a - b = 0 := by nlinarith [mul_nonneg hc hb]
    have hcb0 : c * b = 0 := by nlinarith [sq_nonneg (a - b)]
    have hb2ca : b + 2 * c - a = 0 := by
      rcases mul_eq_zero.mp hcb0 with hc0 | hb0
      · linarith
      · have ha0 : a = 0 := by linarith
        have hc0 : c = 0 := by linarith
        linarith
    have hcb_eq : c + b = a - c := by linarith
    rw [hb2ca, mul_zero, zero_mul, zero_add, hcb_eq]
    have hd_nn : 0 ≤ derivWithin τ (Set.Ici 0) (a - c) :=
      hcc.derivWithin_nonneg (sub_nonneg.mpr hca)
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3`, `a, b, c ≥ 0`, and
`s ∈ [-1, 1]` with `s * c ≤ b` and `b ≤ a`,
`derivWithin τ (Set.Ici 0) (a - b) +
  2 * (b - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
  2 * derivWithin τ (Set.Ici 0) (a - s * c) ≤ 0`. -/
theorem mech_three {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hscb : s * c ≤ b) (hba : b ≤ a) :
    derivWithin τ (Set.Ici 0) (a - b) +
        2 * (b - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * derivWithin τ (Set.Ici 0) (a - s * c) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hsq := two_mul_sub_mul_deriv_sqrtComp_le hτ.isZeroConvexConcaveDeriv hc hs hscb
  rcases le_or_gt (s * c) 0 with hsc_nonpos | hsc_pos
  · have hasc : 0 ≤ a - s * c := sub_nonneg.mpr (hsc_nonpos.trans ha)
    have hbsc : 0 ≤ b - s * c := sub_nonneg.mpr (hsc_nonpos.trans hb)
    have hd1 : derivWithin τ (Set.Ici 0) (a - b) ≤ derivWithin τ (Set.Ici 0) (a - s * c) :=
      hcc.monotoneOn_derivWithin (sub_nonneg.mpr hba) hasc (by linarith)
    have hd2 : derivWithin τ (Set.Ici 0) (b - s * c) ≤ derivWithin τ (Set.Ici 0) (a - s * c) :=
      hcc.monotoneOn_derivWithin hbsc hasc (by linarith)
    linarith
  · have hasc : 0 ≤ a - s * c := by linarith
    have hd1 : derivWithin τ (Set.Ici 0) (a - b) ≤ derivWithin τ (Set.Ici 0) (a - s * c) :=
      hcc.monotoneOn_derivWithin (sub_nonneg.mpr hba) hasc (by linarith)
    have hd2 : derivWithin τ (Set.Ici 0) (b - s * c) ≤ derivWithin τ (Set.Ici 0) (a - s * c) :=
      hcc.monotoneOn_derivWithin (sub_nonneg.mpr hscb) hasc (by linarith)
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `0 ≤ v ≤ u`,
`derivWithin τ (Set.Ici 0) u - derivWithin τ (Set.Ici 0) (u + v) +
  4 * v * deriv (sqrtComp τ) (4 * u * v) - 2 * derivWithin τ (Set.Ici 0) v ≤ 0`. -/
theorem mech_five {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) :
    derivWithin τ (Set.Ici 0) u - derivWithin τ (Set.Ici 0) (u + v) +
        4 * v * deriv (sqrtComp τ) (4 * u * v) - 2 * derivWithin τ (Set.Ici 0) v ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hd_u : derivWithin τ (Set.Ici 0) u ≤ derivWithin τ (Set.Ici 0) (u + v) :=
    hcc.monotoneOn_derivWithin hu (add_nonneg hu hv) (le_add_of_nonneg_right hv)
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hd0 : 0 ≤ derivWithin τ (Set.Ici 0) 0 := hcc.derivWithin_nonneg le_rfl
    linarith
  · have h2v_pos : 0 < 2 * v := by positivity
    have hle_sq : (2 * v) ^ 2 ≤ 4 * u * v := by
      have hrem : 0 ≤ 4 * v * (u - v) := mul_nonneg (by positivity) (sub_nonneg.mpr hvu)
      linarith
    have hanti : deriv (sqrtComp τ) (4 * u * v) ≤ deriv (sqrtComp τ) ((2 * v) ^ 2) :=
      hzc.antitoneOn_deriv_sqrtComp (sq_pos_of_pos h2v_pos)
        ((sq_pos_of_pos h2v_pos).trans_le hle_sq) hle_sq
    have hterm : 4 * v * deriv (sqrtComp τ) (4 * u * v) ≤
        derivWithin τ (Set.Ici 0) (2 * v) := by
      have h := mul_le_mul_of_nonneg_left hanti (by positivity : 0 ≤ 4 * v)
      rw [show 4 * v * deriv (sqrtComp τ) ((2 * v) ^ 2) =
          2 * (2 * v) * deriv (sqrtComp τ) ((2 * v) ^ 2) by ring,
        mul_deriv_sqrtComp_sq hzc h2v_pos, div_self h2v_pos.ne', one_mul] at h
      exact h
    have hsub : derivWithin τ (Set.Ici 0) (2 * v) ≤ 2 * derivWithin τ (Set.Ici 0) v := by
      simpa only [two_mul] using hcc.derivWithin_add_le_add_derivWithin hv_pos.le hv_pos.le
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3`, `a, b, c ≥ 0`, and
`s ∈ [-1, 1]` with `(s + 1) * c ≤ 2 * a` and `a ≤ b`,
`-derivWithin τ (Set.Ici 0) (b - a) +
  2 * (b - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
  2 * derivWithin τ (Set.Ici 0) (a - s * c) ≤ 0`. -/
theorem mech_six {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) (hab : a ≤ b) :
    -derivWithin τ (Set.Ici 0) (b - a) +
        2 * (b - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * derivWithin τ (Set.Ici 0) (a - s * c) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have h1s_c : 0 ≤ (1 - s) * c := mul_nonneg (sub_nonneg.mpr hs.2) hc
  have hasc : 0 ≤ a - s * c := by
    rcases le_or_gt s 0 with hs_nonpos | _
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hs_nonpos hc).trans ha)
    · linarith
  have hbsc : s * c ≤ b := by
    rcases le_or_gt s 0 with hs_nonpos | _
    · exact (mul_nonpos_of_nonpos_of_nonneg hs_nonpos hc).trans hb
    · linarith
  have hsub1 : derivWithin τ (Set.Ici 0) (b + a - 2 * s * c) ≤
      derivWithin τ (Set.Ici 0) (b - a) + derivWithin τ (Set.Ici 0) (2 * (a - s * c)) := by
    have heq : (b - a) + 2 * (a - s * c) = b + a - 2 * s * c := by ring
    simpa only [heq] using
      hcc.derivWithin_add_le_add_derivWithin (sub_nonneg.mpr hab)
        (by linarith : 0 ≤ 2 * (a - s * c))
  have hsub2 : derivWithin τ (Set.Ici 0) (2 * (a - s * c)) ≤
      2 * derivWithin τ (Set.Ici 0) (a - s * c) := by
    simpa only [two_mul] using hcc.derivWithin_add_le_add_derivWithin hasc hasc
  have hmono : derivWithin τ (Set.Ici 0) (b - s * c) ≤
      derivWithin τ (Set.Ici 0) (b + a - 2 * s * c) :=
    hcc.monotoneOn_derivWithin (sub_nonneg.mpr hbsc)
      (show 0 ≤ b + a - 2 * s * c by linarith) (by linarith)
  have hsq := two_mul_sub_mul_deriv_sqrtComp_le hτ.isZeroConvexConcaveDeriv hc hs hbsc
  linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3`, `a, c ≥ 0`, and
`s ∈ [-1, 1]` with `s * c ≤ a`,
`derivWithin τ (Set.Ici 0) a +
  2 * (a - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * a + a ^ 2) -
  2 * derivWithin τ (Set.Ici 0) (a - s * c) -
  2 * a * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) ≤ 0`. -/
theorem mech_seven {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a c s : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1) (hsca : s * c ≤ a) :
    derivWithin τ (Set.Ici 0) a +
        2 * (a - s * c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * a + a ^ 2) -
        2 * derivWithin τ (Set.Ici 0) (a - s * c) -
        2 * a * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hs3 : IsSmoothConvexConcaveDeriv 3 τ := hτ.isSmoothConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hs3.of_le (by norm_num)
  have hasc : 0 ≤ a - s * c := sub_nonneg.mpr hsca
  have hsq := two_mul_sub_mul_deriv_sqrtComp_le hτ.isZeroConvexConcaveDeriv hc hs hsca
  have hdd_nn : 0 ≤ iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) :=
    hs2.iteratedDerivWithin_two_nonneg hasc
  rcases le_or_gt (s * c) 0 with hsc_nonpos | hsc_pos
  · have hmono : derivWithin τ (Set.Ici 0) a ≤ derivWithin τ (Set.Ici 0) (a - s * c) :=
      hcc.monotoneOn_derivWithin ha hasc (by linarith)
    have hprod : 0 ≤ 2 * a * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) :=
      mul_nonneg (by positivity) hdd_nn
    linarith
  · have hdt := hs3.derivWithin_add_le hasc hsc_pos.le
    have heq : a - s * c + s * c = a := by ring
    rw [heq] at hdt
    have hmul : s * c * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) ≤
        2 * a * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) :=
      mul_le_mul_of_nonneg_right (by linarith) hdd_nn
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `u, v ≥ 0`,
`derivWithin τ (Set.Ici 0) u - derivWithin τ (Set.Ici 0) (u + v) +
  4 * v * deriv (sqrtComp τ) (4 * u * v + v ^ 2) - 2 * derivWithin τ (Set.Ici 0) v ≤ 0`. -/
theorem mech_eight {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    derivWithin τ (Set.Ici 0) u - derivWithin τ (Set.Ici 0) (u + v) +
        4 * v * deriv (sqrtComp τ) (4 * u * v + v ^ 2) - 2 * derivWithin τ (Set.Ici 0) v ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hd_u : derivWithin τ (Set.Ici 0) u ≤ derivWithin τ (Set.Ici 0) (u + v) :=
    hcc.monotoneOn_derivWithin hu (add_nonneg hu hv) (le_add_of_nonneg_right hv)
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hd0 : 0 ≤ derivWithin τ (Set.Ici 0) 0 := hcc.derivWithin_nonneg le_rfl
    linarith
  · have hq_pos : 0 < 4 * u * v + v ^ 2 := by positivity
    set r : ℝ := √(4 * u * v + v ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
    have hv_le_r : v ≤ r := by
      rw [hr_def]
      exact Real.le_sqrt_of_sq_le (by linarith [mul_nonneg hu hv_pos.le])
    have hbal := hcc.mul_derivWithin_le_mul_derivWithin hv_pos.le hv_le_r
    have hd_sq : deriv (sqrtComp τ) (4 * u * v + v ^ 2) =
        derivWithin τ (Set.Ici 0) r / (2 * r) := by
      rw [hzc.deriv_sqrtComp_eq_derivWithin hq_pos, ← hr_def]
    have hterm : 4 * v * deriv (sqrtComp τ) (4 * u * v + v ^ 2) ≤
        2 * derivWithin τ (Set.Ici 0) v := by
      rw [hd_sq, show 4 * v * (derivWithin τ (Set.Ici 0) r / (2 * r)) =
          2 * (v * derivWithin τ (Set.Ici 0) r) / r by ring,
        div_le_iff₀ hr_pos]
      linarith
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3`, `a, b, c ≥ 0`, and
`s ∈ [-1, 1]` with `b ≤ s * c` and `s * c ≤ a`,
`derivWithin τ (Set.Ici 0) a - derivWithin τ (Set.Ici 0) (a - b) -
  2 * b * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) ≤ 0`. -/
theorem mech_nine {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hbsc : b ≤ s * c) (hsca : s * c ≤ a) :
    derivWithin τ (Set.Ici 0) a - derivWithin τ (Set.Ici 0) (a - b) -
        2 * b * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) ≤ 0 := by
  rcases ha.eq_or_lt with rfl | _
  · have hb0 : b = 0 := by linarith
    simp [hb0]
  · rcases le_or_gt s 0 with hs_nonpos | _
    · have hsc_nonpos : s * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_nonpos hc
      have hb0 : b = 0 := le_antisymm (hbsc.trans hsc_nonpos) hb
      simp [hb0]
    · have hs3 : IsSmoothConvexConcaveDeriv 3 τ := hτ.isSmoothConvexConcaveDeriv
      have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hs3.of_le (by norm_num)
      have hasc : 0 ≤ a - s * c := by
        rcases le_or_gt c a with hca | _
        · have heq : a - s * c = (a - c) + (1 - s) * c := by ring
          rw [heq]
          exact add_nonneg (sub_nonneg.mpr hca) (mul_nonneg (sub_nonneg.mpr hs.2) hc)
        · exact sub_nonneg.mpr hsca
      have hab : 0 ≤ a - b := by linarith
      have hanti : iteratedDerivWithin 2 τ (Set.Ici 0) (a - b) ≤
          iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) :=
        hs2.antitoneOn_iteratedDerivWithin_two hasc hab (by linarith)
      have hdt := hs3.derivWithin_add_le hab hb
      have heq : a - b + b = a := by ring
      rw [heq] at hdt
      have hdd_nn : 0 ≤ iteratedDerivWithin 2 τ (Set.Ici 0) (a - b) :=
        hs2.iteratedDerivWithin_two_nonneg hab
      have hmul1 : 2 * b * iteratedDerivWithin 2 τ (Set.Ici 0) (a - b) ≤
          2 * b * iteratedDerivWithin 2 τ (Set.Ici 0) (a - s * c) :=
        mul_le_mul_of_nonneg_left hanti (by positivity)
      have hmul2 : 0 ≤ b * iteratedDerivWithin 2 τ (Set.Ici 0) (a - b) :=
        mul_nonneg hb hdd_nn
      linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `b, c ≥ 0` with
`3 * b ≤ 2 * c`,
`derivWithin τ (Set.Ici 0) c - derivWithin τ (Set.Ici 0) (c - b) -
  2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * (c - b) * b + b ^ 2) ≤ 0`. -/
theorem mech_ten {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 3 * b ≤ 2 * c) :
    derivWithin τ (Set.Ici 0) c - derivWithin τ (Set.Ici 0) (c - b) -
        2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * (c - b) * b + b ^ 2) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hb0 : b = 0 := by linarith
    simp [hb0]
  · have hq_pos : 0 < c ^ 2 - 2 * (c - b) * b + b ^ 2 := by
      have hid : c ^ 2 - 2 * (c - b) * b + b ^ 2 = (c - b) ^ 2 + 2 * b ^ 2 := by ring
      rw [hid]
      rcases hb.eq_or_lt with rfl | hb_pos
      · positivity
      · positivity
    have hle_sq : c ^ 2 - 2 * (c - b) * b + b ^ 2 ≤ c ^ 2 := by
      have hrem : 0 ≤ b * (2 * c - 3 * b) := mul_nonneg hb (sub_nonneg.mpr hbc)
      linarith
    have hanti : deriv (sqrtComp τ) (c ^ 2) ≤
        deriv (sqrtComp τ) (c ^ 2 - 2 * (c - b) * b + b ^ 2) :=
      hzc.antitoneOn_deriv_sqrtComp hq_pos (sq_pos_of_pos hc_pos) hle_sq
    have hterm : b / c * derivWithin τ (Set.Ici 0) c ≤
        2 * b * deriv (sqrtComp τ) (c ^ 2 - 2 * (c - b) * b + b ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hanti (by positivity : 0 ≤ 2 * b)
      rwa [mul_deriv_sqrtComp_sq hzc hc_pos] at h
    have hscale : (c - b) / c * derivWithin τ (Set.Ici 0) c ≤
        derivWithin τ (Set.Ici 0) (c - b) := by
      have h0 : 0 ≤ (c - b) / c := div_nonneg (by linarith) hc_pos.le
      have h1 : (c - b) / c ≤ 1 := by
        rw [div_le_one hc_pos]
        linarith
      have hs := hcc.mul_derivWithin_le_derivWithin_mul_of_le_one h0 h1 hc_pos.le
      have harg : (c - b) / c * c = c - b := by
        field_simp [hc_pos.ne']
      rwa [harg] at hs
    have hcoeff : 1 - b / c = (c - b) / c := by
      field_simp [hc_pos.ne']
    have hsum1 : derivWithin τ (Set.Ici 0) c - b / c * derivWithin τ (Set.Ici 0) c =
        (c - b) / c * derivWithin τ (Set.Ici 0) c := by
      calc derivWithin τ (Set.Ici 0) c - b / c * derivWithin τ (Set.Ici 0) c
          = (1 - b / c) * derivWithin τ (Set.Ici 0) c := by ring
        _ = (c - b) / c * derivWithin τ (Set.Ici 0) c := by rw [hcoeff]
    linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `0 ≤ b ≤ c`,
`sqrtComp τ ((c - b) ^ 2 + 2 * b ^ 2) - τ (c - b) - 2 * τ b ≤ 0`. -/
theorem mech_eleven {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    sqrtComp τ ((c - b) ^ 2 + 2 * b ^ 2) - τ (c - b) - 2 * τ b ≤ 0 := by
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hs0 : 0 ≤ sqrtComp τ 0 := by rw [sqrtComp_zero, hτ.map_zero]
  have h1 := apply_add_le_of_concaveOn hzc.concaveOn_sqrtComp hs0
    (sq_nonneg (c - b)) (by positivity : 0 ≤ 2 * b ^ 2)
  have h2 := apply_add_le_of_concaveOn hzc.concaveOn_sqrtComp hs0
    (sq_nonneg b) (sq_nonneg b)
  rw [← two_mul] at h2
  rw [sqrtComp_sq_of_nonneg τ (sub_nonneg.mpr hbc)] at h1
  rw [sqrtComp_sq_of_nonneg τ hb] at h2
  linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3`, `0 ≤ b`, and `0 < c` with
`2 * c ≤ 3 * b` (the positivity guard `0 < c` excludes the degenerate denominator `2c = 0` in
$\tau_{\sqrt{}}'(c^2) = \tau'(c)/(2c)$),
`derivWithin τ (Set.Ici 0) (3 / 2 * b) - derivWithin τ (Set.Ici 0) (1 / 2 * b) -
  2 * b * deriv (sqrtComp τ) (c ^ 2) ≤ 0`. -/
theorem mech_twelve {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hcb : 2 * c ≤ 3 * b) :
    derivWithin τ (Set.Ici 0) (3 / 2 * b) - derivWithin τ (Set.Ici 0) (1 / 2 * b) -
        2 * b * deriv (sqrtComp τ) (c ^ 2) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have h32b_pos : 0 < 3 / 2 * b := by linarith
  have hle_sq : c ^ 2 ≤ (3 / 2 * b) ^ 2 := by nlinarith
  have hanti : deriv (sqrtComp τ) ((3 / 2 * b) ^ 2) ≤ deriv (sqrtComp τ) (c ^ 2) :=
    hzc.antitoneOn_deriv_sqrtComp (sq_pos_of_pos hc) (sq_pos_of_pos h32b_pos) hle_sq
  have hterm : 2 / 3 * derivWithin τ (Set.Ici 0) (3 / 2 * b) ≤
      2 * b * deriv (sqrtComp τ) (c ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hanti (by positivity : 0 ≤ 2 * b)
    rw [mul_deriv_sqrtComp_sq hzc h32b_pos] at h
    have hb_ne : b ≠ 0 := by linarith
    have hcoeff : b / (3 / 2 * b) = 2 / 3 := by
      field_simp [hb_ne]
    rwa [hcoeff] at h
  have hscale := hcc.mul_derivWithin_le_derivWithin_mul_of_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) h32b_pos.le
  have harg : (1 / 3 : ℝ) * (3 / 2 * b) = 1 / 2 * b := by ring
  rw [harg] at hscale
  linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `0 ≤ b`,
`τ (3 / 2 * b) - τ (1 / 2 * b) - 2 * τ b ≤ 0`. -/
theorem mech_thirteen {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b : ℝ} (hb : 0 ≤ b) :
    τ (3 / 2 * b) - τ (1 / 2 * b) - 2 * τ b ≤ 0 := by
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hs0 : 0 ≤ sqrtComp τ 0 := by rw [sqrtComp_zero, hτ.map_zero]
  have h1 := apply_add_le_of_concaveOn hzc.concaveOn_sqrtComp hs0
    (by positivity : 0 ≤ (1 / 2 * b) ^ 2) (by positivity : 0 ≤ 2 * b ^ 2)
  have h2 := apply_add_le_of_concaveOn hzc.concaveOn_sqrtComp hs0
    (sq_nonneg b) (sq_nonneg b)
  rw [← two_mul] at h2
  have hsum : (1 / 2 * b) ^ 2 + 2 * b ^ 2 = (3 / 2 * b) ^ 2 := by ring
  rw [hsum, sqrtComp_sq_of_nonneg τ (by linarith),
    sqrtComp_sq_of_nonneg τ (by linarith)] at h1
  rw [sqrtComp_sq_of_nonneg τ hb] at h2
  linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `0 ≤ x ≤ c` with
`0 ≤ b`,
`iteratedDerivWithin 2 τ (Set.Ici 0) (x + b) - iteratedDerivWithin 2 τ (Set.Ici 0) x +
  4 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (c ^ 2 - 2 * x * b + b ^ 2) ≤ 0`. -/
theorem mech_fourteen {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {x b c : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hxc : x ≤ c) :
    iteratedDerivWithin 2 τ (Set.Ici 0) (x + b) - iteratedDerivWithin 2 τ (Set.Ici 0) x +
        4 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (c ^ 2 - 2 * x * b + b ^ 2) ≤ 0 := by
  have hzs2 : IsZeroSmoothConvexConcaveDeriv 2 τ := hτ.of_le (by norm_num)
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hzs2.isSmoothConvexConcaveDeriv
  have hanti : iteratedDerivWithin 2 τ (Set.Ici 0) (x + b) ≤
      iteratedDerivWithin 2 τ (Set.Ici 0) x :=
    hs2.antitoneOn_iteratedDerivWithin_two hx (add_nonneg hx hb) (le_add_of_nonneg_right hb)
  have harg_nn : 0 ≤ c ^ 2 - 2 * x * b + b ^ 2 := by
    have h1 : (c - b) ^ 2 ≤ c ^ 2 - 2 * x * b + b ^ 2 := by
      have hrem : 0 ≤ 2 * b * (c - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxc)
      linarith
    exact (sq_nonneg (c - b)).trans h1
  have hdd_nonpos : iteratedDeriv 2 (sqrtComp τ) (c ^ 2 - 2 * x * b + b ^ 2) ≤ 0 := by
    rcases harg_nn.eq_or_lt with h0 | hpos
    · rw [← h0, iteratedDeriv_two_sqrtComp_zero]
    · exact hzs2.iteratedDeriv_two_sqrtComp_nonpos hpos
  have hprod : 4 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (c ^ 2 - 2 * x * b + b ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hdd_nonpos
  linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `u, c ≥ 0`,
`2 * derivWithin τ (Set.Ici 0) u - 2 * derivWithin τ (Set.Ici 0) (u / 2) -
  (u / 2) * iteratedDerivWithin 2 τ (Set.Ici 0) c -
  u * iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2) ≤ 0`. -/
theorem mech_fifteen {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    2 * derivWithin τ (Set.Ici 0) u - 2 * derivWithin τ (Set.Ici 0) (u / 2) -
        (u / 2) * iteratedDerivWithin 2 τ (Set.Ici 0) c -
        u * iteratedDerivWithin 2 τ (Set.Ici 0) (u / 2) ≤ 0 := by
  have hs3 : IsSmoothConvexConcaveDeriv 3 τ := hτ.isSmoothConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hs3.of_le (by norm_num)
  have hdd_c : 0 ≤ (u / 2) * iteratedDerivWithin 2 τ (Set.Ici 0) c :=
    mul_nonneg (by linarith) (hs2.iteratedDerivWithin_two_nonneg hc)
  have hdt := hs3.derivWithin_add_le (by linarith : 0 ≤ u / 2) (by linarith : 0 ≤ u / 2)
  have heq : u / 2 + u / 2 = u := by ring
  rw [heq] at hdt
  linarith

/-- Auxiliary calculus inequality: for `τ ∈ \mathcal{S}_0^3` and `0 ≤ u`,
`u * derivWithin τ (Set.Ici 0) u - 2 * u * derivWithin τ (Set.Ici 0) (u / 2) ≤ 0`. -/
theorem mech_sixteen {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {u : ℝ} (hu : 0 ≤ u) :
    u * derivWithin τ (Set.Ici 0) u - 2 * u * derivWithin τ (Set.Ici 0) (u / 2) ≤ 0 := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hsub := hcc.derivWithin_add_le_add_derivWithin
    (by linarith : 0 ≤ u / 2) (by linarith : 0 ≤ u / 2)
  have heq : u / 2 + u / 2 = u := by ring
  rw [heq] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub hu
  linarith

/-- Auxiliary calculus inequality for `τ ∈ \mathcal{S}_0^3`, `b, c ≥ 0`, and `s ∈ [-1, 1]` with
`b ≤ s * c`:
`(1 - s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) +
  2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
  2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) +
  (1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) - derivWithin τ (Set.Ici 0) c -
  b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2) ≤
(1 - s) / 2 * derivWithin τ (Set.Ici 0) (c - b) +
  2 * (1 - s) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
  2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) -
  (1 - s) / 2 * derivWithin τ (Set.Ici 0) c -
  b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2)`. -/
theorem mech_seventeen {τ : ℝ → ℝ} (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ)
    {b c s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1) (hbsc : b ≤ s * c) :
    (1 - s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) +
        2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
        2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) +
        (1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) -
        derivWithin τ (Set.Ici 0) c -
        b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2) ≤
      (1 - s) / 2 * derivWithin τ (Set.Ici 0) (c - b) +
        2 * (1 - s) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
        2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) -
        (1 - s) / 2 * derivWithin τ (Set.Ici 0) c -
        b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2) := by
  have hcc : IsConvexConcaveDeriv τ := hτ.isConvexConcaveDeriv
  have hzc : IsZeroConvexConcaveDeriv τ := hτ.isZeroConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.isSmoothConvexConcaveDeriv.of_le (by norm_num)
  have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1ps_nn : 0 ≤ 1 + s := by linarith [hs.1]
  have h1ps_le2 : 1 + s ≤ 2 := by linarith [hs.2]
  have hmid_nn : 0 ≤ (1 + s) * c / 2 - b := by nlinarith
  have hcb_nn : 0 ≤ c - b := by nlinarith
  have hd1 : derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) ≤
      derivWithin τ (Set.Ici 0) (c - b) :=
    hcc.monotoneOn_derivWithin hmid_nn hcb_nn (by nlinarith)
  have hterm1 : (1 - s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) ≤
      (1 - s) / 2 * derivWithin τ (Set.Ici 0) (c - b) :=
    mul_le_mul_of_nonneg_left hd1 (by positivity)
  have hterm2 : 2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * (1 - s) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) := by
    rcases (mul_nonneg h1s_nn (add_nonneg hb hc)).eq_or_lt with h0 | hpos
    · have hzero : 2 * (1 - s) * (b + c) = 0 := by linarith
      rw [hzero, zero_mul, zero_mul]
    · have h1s_pos : 0 < 1 - s := by
        by_contra! hle
        have h1s0 : 1 - s = 0 := le_antisymm hle h1s_nn
        rw [h1s0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hbc_pos : 0 < b + c := by
        by_contra! hle
        have hbc0 : b + c = 0 := le_antisymm hle (add_nonneg hb hc)
        rw [hbc0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hcb_pos : 0 < c - b := by
        rcases hcb_nn.eq_or_lt with h0 | hgt
        · exfalso
          have hcb_eq : c = b := by linarith
          have hc_pos : 0 < c := by linarith
          have h1_le_s : 1 ≤ s := by
            by_contra! hlt
            nlinarith
          linarith
        · exact hgt
      have hle_sq : (c - b) ^ 2 ≤ c ^ 2 - 2 * s * c * b + b ^ 2 := by
        have hrem : 0 ≤ 2 * (1 - s) * c * b :=
          mul_nonneg (mul_nonneg (by positivity) hc) hb
        linarith
      have hanti := hzc.antitoneOn_deriv_sqrtComp (sq_pos_of_pos hcb_pos)
        ((sq_pos_of_pos hcb_pos).trans_le hle_sq) hle_sq
      exact mul_le_mul_of_nonneg_left hanti (by positivity)
  have hd3 : derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) ≤ derivWithin τ (Set.Ici 0) c :=
    hcc.monotoneOn_derivWithin (show 0 ≤ (1 + s) * c / 2 by positivity) hc (by nlinarith)
  have hterm3 : (1 + s) / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) -
      derivWithin τ (Set.Ici 0) c ≤ -((1 - s) / 2) * derivWithin τ (Set.Ici 0) c := by
    have h := mul_le_mul_of_nonneg_left hd3 (by positivity : 0 ≤ (1 + s) / 2)
    linarith
  have hdd : iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2) ≤
      iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2) :=
    hs2.antitoneOn_iteratedDerivWithin_two (show 0 ≤ (1 - s) * c / 2 by positivity)
      (show 0 ≤ (c - b) / 2 by positivity) (by linarith)
  have hterm4 : -b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2) ≤
      -b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2) := by
    have h := mul_le_mul_of_nonneg_left hdd (mul_nonneg hb h1s_nn)
    linarith
  linarith

/-- Explicit counterexample showing that multiplying the four first-derivative coefficients
`(1 - s) / 2` and `(1 + s) / 2` by `c` in `mech_seventeen` makes the inequality false: for
`τ = id ∈ \mathcal{S}_0^\infty`, `b = 1 / 2`, `c = 3`, and `s = 1 / 2`, all hypotheses hold
(including `0 < c - b`), yet the left-hand side `7 / (2 * √31) > 0` strictly exceeds `-13 / 10`. -/
theorem mech_seventeen_source_counterexample :
    IsZeroSmoothConvexConcaveDeriv ⊤ (id : ℝ → ℝ) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 3 ∧ (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * 3 ∧ (0 : ℝ) < 3 - 1 / 2 ∧
      (1 - (1 / 2 : ℝ)) * 3 / 2 *
          derivWithin (id : ℝ → ℝ) (Set.Ici 0) ((1 + (1 / 2 : ℝ)) * 3 / 2 - 1 / 2) +
          2 * (1 - (1 / 2 : ℝ)) * (1 / 2 + 3) *
            deriv (sqrtComp (id : ℝ → ℝ)) (3 ^ 2 - 2 * (1 / 2) * 3 * (1 / 2) + (1 / 2) ^ 2) -
          2 * derivWithin (id : ℝ → ℝ) (Set.Ici 0) ((1 - (1 / 2 : ℝ)) * 3 / 2) +
          (1 + (1 / 2 : ℝ)) * 3 / 2 *
            derivWithin (id : ℝ → ℝ) (Set.Ici 0) ((1 + (1 / 2 : ℝ)) * 3 / 2) -
          derivWithin (id : ℝ → ℝ) (Set.Ici 0) 3 -
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
            iteratedDerivWithin 2 (id : ℝ → ℝ) (Set.Ici 0) ((1 - (1 / 2 : ℝ)) * 3 / 2) >
        (1 - (1 / 2 : ℝ)) * 3 / 2 * derivWithin (id : ℝ → ℝ) (Set.Ici 0) (3 - 1 / 2) +
          2 * (1 - (1 / 2 : ℝ)) * (1 / 2 + 3) *
            deriv (sqrtComp (id : ℝ → ℝ)) ((3 - 1 / 2) ^ 2) -
          2 * derivWithin (id : ℝ → ℝ) (Set.Ici 0) ((1 - (1 / 2 : ℝ)) * 3 / 2) -
          (1 - (1 / 2 : ℝ)) * 3 / 2 * derivWithin (id : ℝ → ℝ) (Set.Ici 0) 3 -
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
            iteratedDerivWithin 2 (id : ℝ → ℝ) (Set.Ici 0) ((3 - 1 / 2) / 2) := by
  have hid : IsZeroSmoothConvexConcaveDeriv ⊤ (id : ℝ → ℝ) := isZeroSmoothConvexConcaveDeriv_id
  have hzc : IsZeroConvexConcaveDeriv (id : ℝ → ℝ) := hid.isZeroConvexConcaveDeriv
  have hd_id : ∀ x ∈ Set.Ici (0 : ℝ), derivWithin (id : ℝ → ℝ) (Set.Ici 0) x = 1 := fun x hx ↦
    (hasDerivWithinAt_id x (Set.Ici 0)).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hdd_id : ∀ x ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 2 (id : ℝ → ℝ) (Set.Ici 0) x = 0 := by
    intro x hx
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr : derivWithin (derivWithin (id : ℝ → ℝ) (Set.Ici 0)) (Set.Ici 0) x =
        derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici 0) x :=
      derivWithin_congr hd_id (hd_id x hx)
    rw [hcongr]
    exact (hasDerivWithinAt_const x (Set.Ici 0) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hds1 :
      0 < deriv (sqrtComp (id : ℝ → ℝ)) (3 ^ 2 - 2 * (1 / 2) * 3 * (1 / 2) + (1 / 2) ^ 2) := by
    have hpos : 0 < (3 ^ 2 - 2 * (1 / 2) * 3 * (1 / 2) + (1 / 2) ^ 2 : ℝ) := by norm_num
    rw [hzc.deriv_sqrtComp_eq_derivWithin hpos, hd_id _ (Real.sqrt_nonneg _)]
    positivity
  have hds2 : deriv (sqrtComp (id : ℝ → ℝ)) ((3 - 1 / 2 : ℝ) ^ 2) = 1 / 5 := by
    have hpos : 0 < (3 - 1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hzc.deriv_sqrtComp_eq_derivWithin hpos, hd_id _ (Real.sqrt_nonneg _),
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hid, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  rw [hd_id _ (by norm_num), hd_id _ (by norm_num), hd_id _ (by norm_num),
    hd_id _ (by norm_num), hd_id _ (by norm_num), hdd_id _ (by norm_num),
    hdd_id _ (by norm_num), hds2]
  linarith

/-- Negation of the universal variant of `mech_seventeen` with first-derivative coefficients
`(1 - s) * c / 2` and `(1 + s) * c / 2`. -/
theorem not_mech_seventeen_source :
    ¬ ∀ (τ : ℝ → ℝ) (b c s : ℝ),
        IsZeroSmoothConvexConcaveDeriv 3 τ →
        0 ≤ b → 0 ≤ c → s ∈ Set.Icc (-1) 1 → b ≤ s * c →
        (1 - s) * c / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2 - b) +
            2 * (1 - s) * (b + c) * deriv (sqrtComp τ) (c ^ 2 - 2 * s * c * b + b ^ 2) -
            2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) +
            (1 + s) * c / 2 * derivWithin τ (Set.Ici 0) ((1 + s) * c / 2) -
            derivWithin τ (Set.Ici 0) c -
            b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((1 - s) * c / 2) ≤
          (1 - s) * c / 2 * derivWithin τ (Set.Ici 0) (c - b) +
            2 * (1 - s) * (b + c) * deriv (sqrtComp τ) ((c - b) ^ 2) -
            2 * derivWithin τ (Set.Ici 0) ((1 - s) * c / 2) -
            (1 - s) * c / 2 * derivWithin τ (Set.Ici 0) c -
            b * (1 - s) * iteratedDerivWithin 2 τ (Set.Ici 0) ((c - b) / 2) := by
  intro hforall
  obtain ⟨hid, hb, hc, hs, hbsc, _, hgt⟩ := mech_seventeen_source_counterexample
  have hle := hforall id (1 / 2) 3 (1 / 2) (hid.of_le (by norm_num)) hb hc hs hbsc
  linarith

end Papers.arxiv_2307_01361
