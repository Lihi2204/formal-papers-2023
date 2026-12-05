module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.Region4Lemma43

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Region 4 Return Estimate: Nine-Interval Bound (`α < 0.2`) and Statement 4

Proves the uniform bound `α(m) < 0.2` across all `m > 0` for both parameter regimes of `(**)`
by combining the monotonicity/unimodality properties from `Region4Lemma43` with rigorous
degree-9 Taylor polynomial exponential bounds on nine subintervals, and deduces **Statement 4**:
under `IsSmallParam` and `0.8 ≤ s₀ < 1`, the Region 4 exit point `(s₄, h(s₄))` satisfies
`0.8 < s₄ < 1`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.alphaProd_etaHat2_lt_one_fifth`
* `Papers.«arxiv-2311.16735».Params.alphaProd_etaHat1_lt_one_fifth`
* `Papers.«arxiv-2311.16735».Params.CycleCrossings.statement4`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 4 ("Estimates in Region 4", lines 1599–1602 and 1900–2049): Statement 4 and
    verification of `α(m) < 0.2`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 5. Verification of `α(m) < 0.2` on All Nine Subintervals and Proof of Statement 4 -/

private lemma etaHat2_lt_74_1000 {m : ℝ} : etaHat2 m < 74 / 1000 := by
  rw [etaHat2_def]
  split_ifs with hm3
  · have h_mon : (350 / 1000 + 563 / 1000 * m) * Real.exp (1113 / 1000 * m - 2295 / 1000) ≤
        (350 / 1000 + 563 / 1000 * (3 / 10)) *
          Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)
    have h_e := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (3 / 10) - 2295 / 1000) (by norm_num)
    norm_num [expPoly9_def] at h_e; nlinarith
  · have hm_ge : 3 / 10 ≤ m := (not_le.mp hm3).le
    have h_anti : StrictAntiOn
        (fun r : ℝ ↦ (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r))
        (Ici (3 / 10)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun r ↦
          (832 / 1000 - (2048 / 1000) * (201 / 1000 + 832 / 1000 * r)) *
            Real.exp (-(2048 / 1000) * r)) (convex_Ici (3 / 10)) ?_ (fun r hr ↦ ?_)
        (fun r hr ↦ ?_)
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
      · have hd1 : HasDerivAt (fun t : ℝ ↦ 201 / 1000 + 832 / 1000 * t) (832 / 1000) r :=
          ((hasDerivAt_const r _).add ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2048 / 1000) * t))
            (-(2048 / 1000) * Real.exp (-(2048 / 1000) * r)) r :=
          ((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
        exact ((hd1.mul hd2).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Ici] at hr; change 3 / 10 < r at hr
        exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
    have h_le := h_anti.antitoneOn (le_refl _) hm_ge hm_ge
    have h_e := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1652 / 1000) (by norm_num)
    norm_num [expPoly9_def] at h_e
    have h_eq : ∀ r : ℝ,
        (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r - 1652 / 1000) =
        (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r) *
          Real.exp (-(1652 / 1000)) :=
      fun r ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [h_eq m]
    have h_mul := mul_le_mul_of_nonneg_right h_le (Real.exp_pos (-(1652 / 1000))).le
    rw [← h_eq (3 / 10)] at h_mul
    nlinarith

private lemma alphaProd_lt_one_fifth_of_exps {x_gamma : ℝ → ℝ} {m : ℝ} (L1 L2 L3 : ℝ)
    (ha2_nn : 0 ≤ alpha2 x_gamma (7 / 10) m)
    (ha3_nn : 0 ≤ alpha3 (7 / 10) m)
    (h1 : alpha1 x_gamma (7 / 10) (7 / 10) m ≤ Real.exp L1)
    (h2 : alpha2 x_gamma (7 / 10) m ≤ Real.exp L2)
    (h3 : alpha3 (7 / 10) m ≤ Real.exp L3)
    (hsum : L1 + L2 + L3 ≤ -161 / 100) :
    alphaProd x_gamma (7 / 10) (7 / 10) m < 1 / 5 := by
  rw [alphaProd_def]
  have h12 : alpha1 x_gamma (7 / 10) (7 / 10) m * alpha2 x_gamma (7 / 10) m ≤
      Real.exp L1 * Real.exp L2 :=
    mul_le_mul h1 h2 ha2_nn (Real.exp_pos _).le
  have h123 : alpha1 x_gamma (7 / 10) (7 / 10) m * alpha2 x_gamma (7 / 10) m * alpha3 (7 / 10) m ≤
      Real.exp L1 * Real.exp L2 * Real.exp L3 :=
    mul_le_mul h12 h3 ha3_nn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hexp_eq : Real.exp L1 * Real.exp L2 * Real.exp L3 = Real.exp (L1 + L2 + L3) := by
    rw [← Real.exp_add, ← Real.exp_add]
  have h_fifth : Real.exp (L1 + L2 + L3) < 1 / 5 := by
    rw [show (1 / 5 : ℝ) = Real.exp (-Real.log 5) from by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
    exact Real.exp_lt_exp.mpr (by linarith [Real.log_five_lt_d9])
  exact h123.trans_lt (hexp_eq ▸ h_fifth)

private lemma alpha1_small_ub {lo L1 : ℝ} (hlo0 : 0 < lo) (hlo3 : lo ≤ 3 / 10)
    (hexp : (350 / 1000 + 563 / 1000 * lo) *
        Real.exp (1113 / 1000 * lo - 2295 / 1000) ≥
      (3 / 10 - Real.exp ((lo + 7 / 10) / lo * L1)) * (lo + 7 / 10)) :
    alpha1 etaHat2 (7 / 10) (7 / 10) lo ≤ Real.exp L1 := by
  rw [alpha1_def, deltaReg4_def, etaHat2_eq_small hlo3]
  have h_nn : 0 ≤ 1 - (7 / 10 : ℝ) -
      linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000) lo /
        (lo + 7 / 10) := by
    have h_e := exp_le_taylor4 (x := 1113 / 1000 * (3 / 10) - 2295 / 1000) (by norm_num)
    norm_num [expPoly9_def] at h_e
    have h_e_m : Real.exp (1113 / 1000 * lo - 2295 / 1000) ≤
        Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) := Real.exp_le_exp.mpr (by linarith)
    rw [linExpShifted_def]
    have h_ub : (350 / 1000 + 563 / 1000 * lo) *
        Real.exp (-( -(1113 / 1000)) * lo - 2295 / 1000) ≤ 1 / 10 := by
      have h1 : -( -(1113 / 1000)) * lo - 2295 / 1000 = 1113 / 1000 * lo - 2295 / 1000 := by ring
      rw [h1]; nlinarith [Real.exp_pos (1113 / 1000 * lo - 2295 / 1000)]
    have hdiv : (350 / 1000 + 563 / 1000 * lo) *
        Real.exp (-( -(1113 / 1000)) * lo - 2295 / 1000) / (lo + 7 / 10) ≤ 1 / 10 / (7 / 10) :=
      div_le_div₀ (by positivity) h_ub (by norm_num) (by linarith)
    linarith
  have h_le : 1 - (7 / 10 : ℝ) -
      linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000) lo / (lo + 7 / 10) ≤
      Real.exp ((lo + 7 / 10) / lo * L1) := by
    rw [linExpShifted_def]
    have h1 : -( -(1113 / 1000)) * lo - 2295 / 1000 = 1113 / 1000 * lo - 2295 / 1000 := by ring
    rw [h1]
    have hdiv : (3 / 10 - Real.exp ((lo + 7 / 10) / lo * L1)) ≤
        (350 / 1000 + 563 / 1000 * lo) *
          Real.exp (1113 / 1000 * lo - 2295 / 1000) / (lo + 7 / 10) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hloM : 0 < lo + 7 / 10 := add_pos hlo0 (by norm_num)
  have hpow := Real.rpow_le_rpow h_nn h_le (div_pos hlo0 hloM).le
  refine hpow.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hlo0.ne', hloM.ne']

private lemma alpha1_g_ub {lo L1 : ℝ} (hlo3 : 3 / 10 ≤ lo)
    (hexp : (201 / 1000 + 832 / 1000 * lo) *
        Real.exp (-(2048 / 1000) * lo - 1652 / 1000) ≥
      (3 / 10 - Real.exp ((lo + 7 / 10) / lo * L1)) * (lo + 7 / 10)) :
    alpha1 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000))
      (7 / 10) (7 / 10) lo ≤ Real.exp L1 := by
  have hlo0 : 0 < lo := by linarith
  have h_nn : 0 ≤ deltaReg4 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000)
      (1652 / 1000)) (7 / 10) (7 / 10) lo := by
    rw [deltaReg4_def]
    have h_ub : linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) lo ≤
        1 / 10 := by
      have h_e1 := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1652 / 1000) (by norm_num)
      norm_num [expPoly9_def] at h_e1
      have h_anti : StrictAntiOn
          (fun r : ℝ ↦ (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r))
          (Ici (3 / 10)) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun r ↦
            (832 / 1000 - (2048 / 1000) * (201 / 1000 + 832 / 1000 * r)) *
              Real.exp (-(2048 / 1000) * r)) (convex_Ici (3 / 10)) ?_ (fun r hr ↦ ?_)
          (fun r hr ↦ ?_)
        · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
            (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
        · have hd1 : HasDerivAt (fun t : ℝ ↦ 201 / 1000 + 832 / 1000 * t) (832 / 1000) r :=
            ((hasDerivAt_const r _).add ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(2048 / 1000) * t))
              (-(2048 / 1000) * Real.exp (-(2048 / 1000) * r)) r :=
            ((Real.hasDerivAt_exp _).comp r ((hasDerivAt_id' r).const_mul _)).congr_deriv (by ring)
          exact ((hd1.mul hd2).congr_deriv (by ring)).hasDerivWithinAt
        · rw [interior_Ici] at hr; change 3 / 10 < r at hr
          exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
      have h_le := h_anti.antitoneOn (le_refl _) hlo3 hlo3
      rw [linExpShifted_def]
      have h1 : ∀ r : ℝ, -(2048 / 1000 : ℝ) * r - 1652 / 1000 =
          -(2048 / 1000) * r + -(1652 / 1000) := fun r ↦ by ring
      rw [h1 lo, Real.exp_add]
      have h_mul := mul_le_mul_of_nonneg_right h_le (Real.exp_pos (-(1652 / 1000))).le
      have h_at03 : (201 / 1000 + 832 / 1000 * (3 / 10 : ℝ)) *
          Real.exp (-(2048 / 1000) * (3 / 10)) *
          Real.exp (-(1652 / 1000)) ≤ 1 / 10 := by
        rw [mul_assoc, ← Real.exp_add, ← h1 (3 / 10)]; nlinarith
      linarith [show (201 / 1000 + 832 / 1000 * lo) *
          (Real.exp (-(2048 / 1000) * lo) * Real.exp (-(1652 / 1000))) =
          (201 / 1000 + 832 / 1000 * lo) * Real.exp (-(2048 / 1000) * lo) *
            Real.exp (-(1652 / 1000)) by ring]
    have hdiv : linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) lo /
        (lo + 7 / 10) ≤ 1 / 10 :=
      div_le_of_le_mul₀ (by linarith) (by norm_num) (by nlinarith)
    linarith
  have h_le : deltaReg4 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000))
      (7 / 10) (7 / 10) lo ≤ Real.exp ((lo + 7 / 10) / lo * L1) := by
    rw [deltaReg4_def]
    have h_eq : linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) lo =
        (201 / 1000 + 832 / 1000 * lo) * Real.exp (-(2048 / 1000) * lo - 1652 / 1000) := by
      rw [linExpShifted_def]
    have hdiv : (3 / 10 - Real.exp ((lo + 7 / 10) / lo * L1)) ≤
        linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) lo / (lo + 7 / 10) :=
      (le_div_iff₀ (by linarith)).mpr (by rw [h_eq]; linarith)
    linarith
  rw [alpha1_def]
  have hloM : 0 < lo + 7 / 10 := add_pos hlo0 (by norm_num)
  have hpow := Real.rpow_le_rpow h_nn h_le (div_pos hlo0 hloM).le
  refine hpow.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hlo0.ne', hloM.ne']

private lemma alpha2_small_ub {hi L2 : ℝ} (hhi0 : 0 < hi) (hhi3 : hi ≤ 3 / 10)
    (hexp : (350 / 1000 + 563 / 1000 * hi) *
        Real.exp (1113 / 1000 * hi - 2295 / 1000) ≤
      (7 / 10) * Real.exp ((hi + 7 / 10) / (7 / 10) * L2)) :
    alpha2 etaHat2 (7 / 10) hi ≤ Real.exp L2 := by
  rw [alpha2_def, etaHat2_eq_small hhi3]
  have h_nn : 0 ≤
      linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000) hi / (7 / 10) :=
    div_nonneg (linExpShifted_pos (by norm_num) (by norm_num) hhi0.le).le (by norm_num)
  have h_le : linExpShifted (563 / 1000) (350 / 1000) (-(1113 / 1000)) (2295 / 1000) hi / (7 / 10) ≤
      Real.exp ((hi + 7 / 10) / (7 / 10) * L2) := by
    rw [linExpShifted_def]
    have h1 : -( -(1113 / 1000)) * hi - 2295 / 1000 = 1113 / 1000 * hi - 2295 / 1000 := by ring
    rw [h1]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hhiM : 0 < hi + 7 / 10 := by linarith
  have hpow := Real.rpow_le_rpow h_nn h_le (div_pos (by norm_num : (0 : ℝ) < 7 / 10) hhiM).le
  refine hpow.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hhiM.ne']

private lemma alpha2_large_ub {hi L2 : ℝ} (hhi3 : 3 / 10 < hi)
    (hexp : (201 / 1000 + 832 / 1000 * hi) *
        Real.exp (-(2048 / 1000) * hi - 1652 / 1000) ≤
      (7 / 10) * Real.exp ((hi + 7 / 10) / (7 / 10) * L2)) :
    alpha2 etaHat2 (7 / 10) hi ≤ Real.exp L2 := by
  rw [alpha2_def, etaHat2_eq_large hhi3]
  have h_nn : 0 ≤
      linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) hi / (7 / 10) :=
    div_nonneg (linExpShifted_pos (by norm_num) (by norm_num) (by linarith)).le (by norm_num)
  have h_le : linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000) (1652 / 1000) hi / (7 / 10) ≤
      Real.exp ((hi + 7 / 10) / (7 / 10) * L2) := by
    rw [linExpShifted_def]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hhiM : 0 < hi + 7 / 10 := by linarith
  have hpow := Real.rpow_le_rpow h_nn h_le (div_pos (by norm_num : (0 : ℝ) < 7 / 10) hhiM).le
  refine hpow.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hhiM.ne']

private lemma alpha3_ub {hi L3 : ℝ} (hhi : 0 < hi)
    (hexp : (hi + 7 / 10) / hi ≤ Real.exp ((hi + 7 / 10) / hi * L3)) :
    alpha3 (7 / 10) hi ≤ Real.exp L3 := by
  rw [alpha3_def]
  have hhiM : 0 < hi + 7 / 10 := by linarith
  have hpow := Real.rpow_le_rpow (div_pos hhiM hhi).le hexp (div_pos hhi hhiM).le
  refine hpow.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hhi.ne', hhiM.ne']

private lemma alpha_nonneg {m : ℝ} (hm : 0 < m) :
    0 ≤ alpha1 etaHat2 (7 / 10) (7 / 10) m ∧
      0 ≤ alpha2 etaHat2 (7 / 10) m ∧ 0 ≤ alpha3 (7 / 10) m := by
  have hδ : 0 ≤ deltaReg4 etaHat2 (7 / 10) (7 / 10) m := by
    rw [deltaReg4_def]
    have h_ub := etaHat2_lt_74_1000 (m := m)
    have hdiv1 : etaHat2 m / (m + 7 / 10) < (74 / 1000) / (m + 7 / 10) :=
      div_lt_div_of_pos_right h_ub (by linarith)
    have hdiv2 : (74 / 1000 : ℝ) / (m + 7 / 10) ≤ (74 / 1000) / (7 / 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  exact ⟨Real.rpow_nonneg hδ _, Real.rpow_nonneg (div_pos (etaHat2_pos hm.le) (by norm_num)).le _,
    Real.rpow_nonneg (div_pos (by linarith) hm).le _⟩

private lemma alpha1_le_one {m : ℝ} (hm : 0 < m) :
    alpha1 etaHat2 (7 / 10) (7 / 10) m ≤ 1 := by
  rw [alpha1_def, deltaReg4_def]
  have h_nn : 0 ≤ 1 - 7 / 10 - etaHat2 m / (m + 7 / 10) := by
    have h_ub := etaHat2_lt_74_1000 (m := m)
    have hdiv1 : etaHat2 m / (m + 7 / 10) < (74 / 1000) / (m + 7 / 10) :=
      div_lt_div_of_pos_right h_ub (by linarith)
    have hdiv2 : (74 / 1000 : ℝ) / (m + 7 / 10) ≤ (74 / 1000) / (7 / 10) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  exact Real.rpow_le_one h_nn
    (by linarith [div_pos (etaHat2_pos hm.le) (by linarith : 0 < m + 7 / 10)])
    (by positivity)

private lemma exp_neg_one_le_37_100 : Real.exp (-1) ≤ 37 / 100 := by
  linarith [Real.exp_neg_one_lt_d9]

/-- Uniform upper bound `α(m) < 0.2` for `etaHat2` across all `m > 0`. -/
theorem alphaProd_etaHat2_lt_one_fifth {m : ℝ} (hm : 0 < m) :
    alphaProd etaHat2 (7 / 10) (7 / 10) m < 1 / 5 := by
  obtain ⟨_, ha2_nn, ha3_nn⟩ := alpha_nonneg hm
  have h_mstar_gt : 3 / 10 < (7 / 10 : ℝ) / (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ (sub_pos.mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1))]
    linarith [Real.exp_one_lt_d9]
  by_cases h01 : m ≤ 1 / 10
  · refine alphaProd_lt_one_fifth_of_exps 0 (-2384 / 1000) (262 / 1000) ha2_nn ha3_nn
      ((alpha1_le_one hm).trans (by norm_num)) ?_ ?_ (by norm_num)
    · have hm2 := alpha2_etaHat2_small_mono.monotoneOn
        ⟨hm, h01.trans (by linarith)⟩ ⟨by norm_num, by norm_num⟩ h01
      refine hm2.trans (alpha2_small_ub (by norm_num) (by norm_num) ?_)
      have h1 := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (1 / 10) - 2295 / 1000) (by norm_num)
      have h2 := taylor4_le_exp (x := ((1 / 10 + 7 / 10 : ℝ) / (7 / 10) * (-2384 / 1000)))
        (by norm_num) (by norm_num [expPoly9_def])
      norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
    · have hm3 := (alpha3_strictMonoOn (by norm_num : (0 : ℝ) < 7 / 10)).monotoneOn
        ⟨hm, h01.trans (by linarith)⟩ ⟨by norm_num, by linarith⟩ h01
      refine hm3.trans (alpha3_ub (by norm_num) ?_)
      have h2 := taylor4_le_exp (x := ((1 / 10 + 7 / 10 : ℝ) / (1 / 10) * (262 / 1000)))
        (by norm_num) (by norm_num [expPoly9_def])
      norm_num [expPoly9_def] at h2 ⊢; linarith
  · have hm_gt01 : 1 / 10 < m := lt_of_not_ge h01
    by_cases h02 : m ≤ 2 / 10
    · refine alphaProd_lt_one_fifth_of_exps (-174 / 1000) (-1932 / 1000) (337 / 1000)
        ha2_nn ha3_nn ?_ ?_ ?_ (by norm_num)
      · have hm1 := alpha1_etaHat2_small_anti.antitoneOn ⟨by norm_num, by norm_num⟩
          ⟨hm, h02.trans (by norm_num)⟩ hm_gt01.le
        refine hm1.trans (alpha1_small_ub (by norm_num) (by norm_num) ?_)
        have h1 := taylor4_le_exp (x := (1113 / 1000 : ℝ) * (1 / 10) - 2295 / 1000) (by norm_num)
          (by norm_num [expPoly9_def])
        have h2 := taylor4_le_exp (x := ((1 / 10 + 7 / 10 : ℝ) / (1 / 10) * (-174 / 1000)))
          (by norm_num) (by norm_num [expPoly9_def])
        norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
      · have hm2 := alpha2_etaHat2_small_mono.monotoneOn ⟨hm, h02.trans (by norm_num)⟩
          ⟨by norm_num, by norm_num⟩ h02
        refine hm2.trans (alpha2_small_ub (by norm_num) (by norm_num) ?_)
        have h1 := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (2 / 10) - 2295 / 1000) (by norm_num)
        have h2 := taylor4_le_exp (x := ((2 / 10 + 7 / 10 : ℝ) / (7 / 10) * (-1932 / 1000)))
          (by norm_num) (by norm_num [expPoly9_def])
        norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
      · have hm3 := (alpha3_strictMonoOn (by norm_num : (0 : ℝ) < 7 / 10)).monotoneOn
          ⟨hm, h02.trans (by linarith)⟩ ⟨by norm_num, by linarith⟩ h02
        refine hm3.trans (alpha3_ub (by norm_num) ?_)
        have h2 := taylor4_le_exp (x := ((2 / 10 + 7 / 10 : ℝ) / (2 / 10) * (337 / 1000)))
          (by norm_num) (by norm_num [expPoly9_def])
        norm_num [expPoly9_def] at h2 ⊢; linarith
    · have hm_gt02 : 2 / 10 < m := lt_of_not_ge h02
      by_cases h25 : m ≤ 25 / 100
      · refine alphaProd_lt_one_fifth_of_exps (-319 / 1000) (-1745 / 1000) (354 / 1000)
          ha2_nn ha3_nn ?_ ?_ ?_ (by norm_num)
        · have hm1 := alpha1_etaHat2_small_anti.antitoneOn ⟨by norm_num, by norm_num⟩
            ⟨hm, h25.trans (by norm_num)⟩ hm_gt02.le
          refine hm1.trans (alpha1_small_ub (by norm_num) (by norm_num) ?_)
          have h1 := taylor4_le_exp (x := (1113 / 1000 : ℝ) * (2 / 10) - 2295 / 1000) (by norm_num)
            (by norm_num [expPoly9_def])
          have h2 := taylor4_le_exp (x := ((2 / 10 + 7 / 10 : ℝ) / (2 / 10) * (-319 / 1000)))
            (by norm_num) (by norm_num [expPoly9_def])
          norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
        · have hm2 := alpha2_etaHat2_small_mono.monotoneOn ⟨hm, h25.trans (by norm_num)⟩
            ⟨by norm_num, by norm_num⟩ h25
          refine hm2.trans (alpha2_small_ub (by norm_num) (by norm_num) ?_)
          have h1 := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (25 / 100) - 2295 / 1000)
            (by norm_num)
          have h2 := taylor4_le_exp (x := ((25 / 100 + 7 / 10 : ℝ) / (7 / 10) * (-1745 / 1000)))
            (by norm_num) (by norm_num [expPoly9_def])
          norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
        · have hm3 := (alpha3_strictMonoOn (by norm_num : (0 : ℝ) < 7 / 10)).monotoneOn
            ⟨hm, h25.trans (by linarith)⟩ ⟨by norm_num, by linarith⟩ h25
          refine hm3.trans (alpha3_ub (by norm_num) ?_)
          have h2 := taylor4_le_exp (x := ((25 / 100 + 7 / 10 : ℝ) / (25 / 100) * (354 / 1000)))
            (by norm_num) (by norm_num [expPoly9_def])
          norm_num [expPoly9_def] at h2 ⊢; linarith
      · have hm_gt25 : 25 / 100 < m := lt_of_not_ge h25
        by_cases h28 : m ≤ 28 / 100
        · refine alphaProd_lt_one_fifth_of_exps (-383 / 1000) (-1644 / 1000) (360 / 1000)
            ha2_nn ha3_nn ?_ ?_ ?_ (by norm_num)
          · have hm1 := alpha1_etaHat2_small_anti.antitoneOn ⟨by norm_num, by norm_num⟩
              ⟨hm, h28.trans (by norm_num)⟩ hm_gt25.le
            refine hm1.trans (alpha1_small_ub (by norm_num) (by norm_num) ?_)
            have h1 := taylor4_le_exp (x := (1113 / 1000 : ℝ) * (25 / 100) - 2295 / 1000)
              (by norm_num) (by norm_num [expPoly9_def])
            have h2 := taylor4_le_exp (x := ((25 / 100 + 7 / 10 : ℝ) / (25 / 100) * (-383 / 1000)))
              (by norm_num) (by norm_num [expPoly9_def])
            norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
          · have hm2 := alpha2_etaHat2_small_mono.monotoneOn ⟨hm, h28.trans (by norm_num)⟩
              ⟨by norm_num, by norm_num⟩ h28
            refine hm2.trans (alpha2_small_ub (by norm_num) (by norm_num) ?_)
            have h1 := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (28 / 100) - 2295 / 1000)
              (by norm_num)
            have h2 := taylor4_le_exp (x := ((28 / 100 + 7 / 10 : ℝ) / (7 / 10) * (-1644 / 1000)))
              (by norm_num) (by norm_num [expPoly9_def])
            norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
          · have hm3 := (alpha3_strictMonoOn (by norm_num : (0 : ℝ) < 7 / 10)).monotoneOn
              ⟨hm, h28.trans (by linarith)⟩ ⟨by norm_num, by linarith⟩ h28
            refine hm3.trans (alpha3_ub (by norm_num) ?_)
            have h2 := taylor4_le_exp (x := ((28 / 100 + 7 / 10 : ℝ) / (28 / 100) * (360 / 1000)))
              (by norm_num) (by norm_num [expPoly9_def])
            norm_num [expPoly9_def] at h2 ⊢; linarith
        · have hm_gt28 : 28 / 100 < m := lt_of_not_ge h28
          by_cases h30 : m ≤ 3 / 10
          · refine alphaProd_lt_one_fifth_of_exps (-419 / 1000) (-1580 / 1000) (364 / 1000)
              ha2_nn ha3_nn ?_ ?_ ?_ (by norm_num)
            · have hm1 := alpha1_etaHat2_small_anti.antitoneOn ⟨by norm_num, by norm_num⟩
                ⟨hm, h30⟩ hm_gt28.le
              refine hm1.trans (alpha1_small_ub (by norm_num) (by norm_num) ?_)
              have h1 := taylor4_le_exp (x := (1113 / 1000 : ℝ) * (28 / 100) - 2295 / 1000)
                (by norm_num) (by norm_num [expPoly9_def])
              have h2 := taylor4_le_exp (x := ((28 / 100 + 7 / 10 : ℝ) / (28 / 100) *
                (-419 / 1000))) (by norm_num)
              norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
            · have hm2 := alpha2_etaHat2_small_mono.monotoneOn ⟨hm, h30⟩
                ⟨by norm_num, by norm_num⟩ h30
              refine hm2.trans (alpha2_small_ub (by norm_num) (by norm_num) ?_)
              have h1 := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (3 / 10) - 2295 / 1000)
                (by norm_num)
              have h2 := taylor4_le_exp (x := ((3 / 10 + 7 / 10 : ℝ) / (7 / 10) * (-1580 / 1000)))
                (by norm_num) (by norm_num [expPoly9_def])
              norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
            · have hm3 := (alpha3_strictMonoOn (by norm_num : (0 : ℝ) < 7 / 10)).monotoneOn
                ⟨hm, h30.trans h_mstar_gt.le⟩ ⟨by norm_num, h_mstar_gt.le⟩ h30
              refine hm3.trans (alpha3_ub (by norm_num) ?_)
              have h2 := taylor4_le_exp (x := ((3 / 10 + 7 / 10 : ℝ) / (3 / 10) * (364 / 1000)))
                (by norm_num) (by norm_num [expPoly9_def])
              norm_num [expPoly9_def] at h2 ⊢; linarith
          · have hm_gt30 : 3 / 10 < m := lt_of_not_ge h30
            have ha3_mid : alpha3 (7 / 10) m ≤ Real.exp (37 / 100) :=
              (alpha3_le_exp_exp_neg_one (by norm_num) hm).trans
                (Real.exp_le_exp.mpr exp_neg_one_le_37_100)
            by_cases h05 : m ≤ 5 / 10
            · refine alphaProd_lt_one_fifth_of_exps (-409 / 1000) (-1632 / 1000) (37 / 100)
                ha2_nn ha3_nn ?_ ?_ ha3_mid (by norm_num)
              · have hm1 := (alpha1_etaHat2_large_anti.2 m hm_gt30).le
                refine hm1.trans (alpha1_g_ub le_rfl ?_)
                have h1 := taylor4_le_exp (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1652 / 1000)
                  (by norm_num) (by norm_num [expPoly9_def])
                have h2 := taylor4_le_exp (x := ((3 / 10 + 7 / 10 : ℝ) / (3 / 10) * (-409 / 1000)))
                  (by norm_num) (by norm_num [expPoly9_def])
                norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
              · have h_mono := alpha2_etaHat2_large_mono hm_gt30 h05
                  (by norm_num : (5 / 10 : ℝ) ≤ 29 / 10)
                have hm2 := h_mono.monotoneOn ⟨le_rfl, h05⟩ ⟨h05, le_rfl⟩ h05
                refine hm2.trans (alpha2_large_ub (by norm_num) ?_)
                have h1 := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (5 / 10) - 1652 / 1000)
                  (by norm_num)
                have h2 := taylor4_le_exp (x := ((5 / 10 + 7 / 10 : ℝ) / (7 / 10) * (-1632 / 1000)))
                  (by norm_num) (by norm_num [expPoly9_def])
                norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
            · have hm_gt05 : 5 / 10 < m := lt_of_not_ge h05
              by_cases h07 : m ≤ 7 / 10
              · refine alphaProd_lt_one_fifth_of_exps (-551 / 1000) (-1484 / 1000) (37 / 100)
                  ha2_nn ha3_nn ?_ ?_ ha3_mid (by norm_num)
                · have hm1 := alpha1_etaHat2_large_anti.1.antitoneOn
                    (by norm_num : (5 / 10 : ℝ) ∈ Ioi (3 / 10))
                    (by linarith : (3 / 10 : ℝ) < m) hm_gt05.le
                  have hm1_eq : alpha1 etaHat2 (7 / 10) (7 / 10) (5 / 10) =
                      alpha1 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000)
                        (1652 / 1000)) (7 / 10) (7 / 10) (5 / 10) := by
                    rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def,
                      etaHat2_eq_large (by norm_num)]
                  refine hm1.trans (hm1_eq ▸ alpha1_g_ub (by norm_num) ?_)
                  have h1 := taylor4_le_exp (x := -(2048 / 1000 : ℝ) * (5 / 10) - 1652 / 1000)
                    (by norm_num) (by norm_num [expPoly9_def])
                  have h2 := taylor4_le_exp (x := ((5 / 10 + 7 / 10 : ℝ) / (5 / 10) *
                    (-551 / 1000))) (by norm_num)
                  norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
                · have h_mono := alpha2_etaHat2_large_mono (by linarith : (3 / 10 : ℝ) < m)
                    h07 (by norm_num : (7 / 10 : ℝ) ≤ 29 / 10)
                  have hm2 := h_mono.monotoneOn ⟨le_rfl, h07⟩ ⟨h07, le_rfl⟩ h07
                  refine hm2.trans (alpha2_large_ub (by norm_num) ?_)
                  have h1 := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (7 / 10) - 1652 / 1000)
                    (by norm_num)
                  have h2 := taylor4_le_exp (x := ((7 / 10 + 7 / 10 : ℝ) / (7 / 10) *
                    (-1484 / 1000))) (by norm_num) (by norm_num [expPoly9_def])
                  norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
              · have hm_gt07 : 7 / 10 < m := lt_of_not_ge h07
                by_cases h10 : m ≤ 1
                · refine alphaProd_lt_one_fifth_of_exps (-644 / 1000) (-1361 / 1000) (37 / 100)
                    ha2_nn ha3_nn ?_ ?_ ha3_mid (by norm_num)
                  · have hm1 := alpha1_etaHat2_large_anti.1.antitoneOn
                      (by norm_num : (7 / 10 : ℝ) ∈ Ioi (3 / 10))
                      (by linarith : (3 / 10 : ℝ) < m) hm_gt07.le
                    have hm1_eq : alpha1 etaHat2 (7 / 10) (7 / 10) (7 / 10) =
                        alpha1 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000)
                          (1652 / 1000)) (7 / 10) (7 / 10) (7 / 10) := by
                      rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def,
                        etaHat2_eq_large (by norm_num)]
                    refine hm1.trans (hm1_eq ▸ alpha1_g_ub (by norm_num) ?_)
                    have h1 := taylor4_le_exp (x := -(2048 / 1000 : ℝ) * (7 / 10) - 1652 / 1000)
                      (by norm_num) (by norm_num [expPoly9_def])
                    have h2 := taylor4_le_exp (x := ((7 / 10 + 7 / 10 : ℝ) / (7 / 10) *
                      (-644 / 1000))) (by norm_num)
                    norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
                  · have h_mono := alpha2_etaHat2_large_mono (by linarith : (3 / 10 : ℝ) < m)
                      h10 (by norm_num : (1 : ℝ) ≤ 29 / 10)
                    have hm2 := h_mono.monotoneOn ⟨le_rfl, h10⟩ ⟨h10, le_rfl⟩ h10
                    refine hm2.trans (alpha2_large_ub (by norm_num) ?_)
                    have h1 := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * 1 - 1652 / 1000)
                      (by norm_num)
                    have h2 := taylor4_le_exp (x := ((1 + 7 / 10 : ℝ) / (7 / 10) * (-1361 / 1000)))
                      (by norm_num) (by norm_num [expPoly9_def])
                    norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
                · have hm_gt10 : 1 < m := lt_of_not_ge h10
                  refine alphaProd_lt_one_fifth_of_exps (-736 / 1000) (-1208 / 1000) (315 / 1000)
                    ha2_nn ha3_nn ?_ (alpha2_etaHat2_peak hm_gt10.le) ?_ (by norm_num)
                  · have hm1 := alpha1_etaHat2_large_anti.1.antitoneOn
                      (by norm_num : (1 : ℝ) ∈ Ioi (3 / 10))
                      (by change (3 / 10 : ℝ) < m; linarith) hm_gt10.le
                    have hm1_eq : alpha1 etaHat2 (7 / 10) (7 / 10) (1 : ℝ) =
                        alpha1 (linExpShifted (832 / 1000) (201 / 1000) (2048 / 1000)
                          (1652 / 1000)) (7 / 10) (7 / 10) (1 : ℝ) := by
                      rw [alpha1_def, alpha1_def, deltaReg4_def, deltaReg4_def,
                        etaHat2_eq_large (by norm_num)]
                    refine hm1.trans (hm1_eq ▸ alpha1_g_ub (by norm_num) ?_)
                    have h1 := taylor4_le_exp (x := -(2048 / 1000 : ℝ) * 1 - 1652 / 1000)
                      (by norm_num) (by norm_num [expPoly9_def])
                    have h2 := taylor4_le_exp (x := ((1 + 7 / 10 : ℝ) / 1 * (-736 / 1000)))
                      (by norm_num) (by norm_num [expPoly9_def])
                    norm_num [expPoly9_def] at h1 h2 ⊢; nlinarith
                  · have h_mstar_lt1 : (7 / 10 : ℝ) / (Real.exp 1 - 1) ≤ 1 := by
                      rw [div_le_one (sub_pos.mpr
                        (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1))]
                      linarith [Real.exp_one_gt_d9]
                    have hm3 := (alpha3_strictAntiOn (by norm_num : (0 : ℝ) < 7 / 10)).antitoneOn
                      h_mstar_lt1 (h_mstar_lt1.trans hm_gt10.le) hm_gt10.le
                    refine hm3.trans (alpha3_ub (by norm_num) ?_)
                    have h2 := taylor4_le_exp (x := ((1 + 7 / 10 : ℝ) / 1 * (315 / 1000)))
                      (by norm_num) (by norm_num [expPoly9_def])
                    norm_num [expPoly9_def] at h2 ⊢; linarith

/-- Uniform upper bound `α(m) < 0.2` for `etaHat1` across all `m > 0`. -/
theorem alphaProd_etaHat1_lt_one_fifth {m : ℝ} (hm : 0 < m) :
    alphaProd etaHat1 (7 / 10) (7 / 10) m < 1 / 5 := by
  have h1 := alphaProd_mono_eta (M := 7 / 10) (s_gamma := 7 / 10) (by norm_num) hm
    (by norm_num) (etaHat1_pos hm.le) (etaHat1_le_etaHat2 hm.le)
    (etaHat2_lt_74_1000.trans (by norm_num))
  exact h1.trans_lt (alphaProd_etaHat2_lt_one_fifth hm)

/-- **Statement 4**: under `IsSmallParam` and `0.8 ≤ s₀ < 1`, any `CycleCrossings` trajectory
starting at `(s₀, h s₀)` exits Region 4 at `(s₄, h(s₄))` with `0.8 < s₄ < 1`. -/
theorem CycleCrossings.statement4 {p : Params} (hp : p.IsSmallParam)
    {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} (c : p.CycleCrossings γ t₀ s₀)
    (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₄)) (hs₀_ge : 4 / 5 ≤ s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) :
    4 / 5 < (γ c.t₄).1 ∧ (γ c.t₄).1 < 1 := by
  refine ⟨?_, c.hs₄_lt⟩
  have h_step1 := c.lemma4_1_step1 hγ hs₀_ge hs₀_lt hinit
  have h_common : ∀ {ub : ℝ},
      (∃ t_gamma ∈ Ioo c.t₃ c.t₄, (γ t_gamma).1 = 7 / 10 ∧ (γ t_gamma).2 < ub) →
      ub < 21 / 100 →
      alphaProd (fun _ ↦ ub) (7 / 10) (7 / 10) p.m < 1 / 5 →
      4 / 5 < (γ c.t₄).1 := by
    intro ub ⟨t_gamma, htm, hsg, hxt⟩ hub_lt halpha
    have ht_ge : t₀ ≤ t_gamma := (c.ht₀₁.trans (c.ht₁₂.trans c.ht₂₃)).le.trans htm.1.le
    have hγ_sub : p.IsPositiveSolOn γ (Icc t_gamma c.t₄) :=
      hγ.mono (Icc_subset_Icc ht_ge le_rfl)
    have hx_pos : 0 < (γ t_gamma).2 := hγ_sub.x_pos (left_mem_Icc.mpr htm.2.le)
    have hx_lt : (γ t_gamma).2 < (7 / 10 : ℝ) * (1 - 7 / 10) := by linarith
    have hx_lt_h : ∀ t ∈ Ioo t_gamma c.t₄, (γ t).2 < p.h (γ t).1 :=
      fun t ht ↦ (c.hR4 t ⟨htm.1.trans ht.1, ht.2⟩).1
    have hinit_g : γ t_gamma = (7 / 10, (γ t_gamma).2) := Prod.ext hsg rfl
    have h_step2 := p.lemma4_2_step2 hγ_sub htm.2 (by norm_num) (by norm_num)
      le_rfl hx_pos hx_lt hinit_g c.hx₄ hx_lt_h
    have hδ_pos : 0 < 1 - (7 / 10 : ℝ) - (γ t_gamma).2 / (p.m + 7 / 10) := by
      have hdiv1 : (γ t_gamma).2 / (p.m + 7 / 10) < (21 / 100) / (p.m + 7 / 10) :=
        div_lt_div_of_pos_right (hxt.trans hub_lt) (by linarith [p.hm])
      have hdiv2 : (21 / 100 : ℝ) / (p.m + 7 / 10) < (21 / 100) / (7 / 10) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [p.hm])
      linarith
    have h_eq := step2_rhs_eq_alphaProd (by norm_num : (0 : ℝ) < 7 / 10) p.hm hx_pos hδ_pos
    have h_mono := alphaProd_mono_eta (M := 7 / 10) (s_gamma := 7 / 10) (by norm_num) p.hm
      (by norm_num) hx_pos hxt.le (by linarith)
    have h_rhs_lt : alphaProd (fun _ ↦ (γ t_gamma).2) (7 / 10) (7 / 10) p.m < 1 / 5 :=
      h_mono.trans_lt halpha
    rw [h_eq] at h_step2
    linarith
  rcases hp with h1 | h2
  · refine h_common (h_step1.1 h1) (etaHat1_lt.trans (by norm_num)) ?_
    simpa only [alphaProd_def, alpha1_def, alpha2_def, deltaReg4_def] using
      alphaProd_etaHat1_lt_one_fifth p.hm
  · refine h_common (h_step1.2 h2) (etaHat2_lt_74_1000.trans (by norm_num)) ?_
    simpa only [alphaProd_def, alpha1_def, alpha2_def, deltaReg4_def] using
      alphaProd_etaHat2_lt_one_fifth p.hm

end Params

end Papers.arxiv_2311_16735
