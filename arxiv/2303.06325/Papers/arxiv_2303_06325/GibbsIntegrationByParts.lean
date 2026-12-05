module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.GibbsMeasures

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integration-by-Parts Dyson–Schwinger Identities for Finite-Box Gibbs Measures

Quartic one-dimensional radial integration by parts (`ibp_quartic_radial_1d`), coordinate splitting
of site `0 ∈ Λ_L` from the remaining lattice (`siteSplitBack`, `gibbs_energy_split`), and the
exact even-moment Dyson–Schwinger identity `finiteGibbs_even_moment_identity` together with
cross-moment and hopping-sum bounds needed for uniform-in-`L` moment estimates, proved under
standard Lean axioms.

## Source correspondence

* `arXiv:2303.06325v1`, Section 7 (`sec:random-initial-data`), lines 959–999:
  Dyson–Schwinger / Gaussian-quartic integration by parts underlying the uniform moment bounds
  for finite-box grand canonical Gibbs measures (`Definition 7.5`, `Theorem 7.3(3)`).
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2303_06325

private lemma abs_pow_mul_exp_neg_sq_le' (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-x ^ 2) ≤
      (1 + (2 * ((m : ℝ) + 1)) ^ m) * Real.exp (-(1 / 2) * x ^ 2) := by
  have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hexp_ge : x ^ 2 / (2 * ((m : ℝ) + 1)) ≤ Real.exp (x ^ 2 / (2 * ((m : ℝ) + 1))) := by
    linarith [Real.add_one_le_exp (x ^ 2 / (2 * ((m : ℝ) + 1)))]
  have h1 : (x ^ 2 / (2 * ((m : ℝ) + 1))) ^ m ≤ Real.exp ((1 / 2) * x ^ 2) := by
    have ha := pow_le_pow_left₀ (by positivity) hexp_ge m
    rw [← Real.exp_nat_mul] at ha
    refine ha.trans (Real.exp_le_exp.mpr ?_)
    have hm_le : (m : ℝ) / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden two_pos]; linarith
    calc (m : ℝ) * (x ^ 2 / (2 * ((m : ℝ) + 1)))
        = ((m : ℝ) / (2 * ((m : ℝ) + 1))) * x ^ 2 := by ring
      _ ≤ (1 / 2) * x ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg x)
  have hpow : |x| ^ (2 * m) ≤ (2 * ((m : ℝ) + 1)) ^ m * Real.exp ((1 / 2) * x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hden.le m)
    have heq : (2 * ((m : ℝ) + 1)) ^ m * (x ^ 2 / (2 * ((m : ℝ) + 1))) ^ m = |x| ^ (2 * m) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hden.ne'), ← sq_abs x, ← pow_mul]
    exact heq.symm.trans_le hmul
  have hx_le := abs_pow_le_one_add (by omega : m ≤ 2 * m) x
  have hone : (1 : ℝ) ≤ Real.exp ((1 / 2) * x ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hexp_eq : Real.exp ((1 / 2) * x ^ 2) * Real.exp (-x ^ 2) = Real.exp (-(1 / 2) * x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc |x| ^ m * Real.exp (-x ^ 2)
      ≤ (1 * Real.exp ((1 / 2) * x ^ 2) +
          (2 * ((m : ℝ) + 1)) ^ m * Real.exp ((1 / 2) * x ^ 2)) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = (1 + (2 * ((m : ℝ) + 1)) ^ m) * Real.exp (-(1 / 2) * x ^ 2) := by
        rw [← hexp_eq]; ring

private lemma ibp_quartic_radial_1d (k : ℕ) {c4 : ℝ} (hc4 : 0 < c4) (c2 c1 c0 v : ℝ) :
    ∫ u : ℝ,
      ((u ^ 2 + v ^ 2) ^ k +
        2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1) -
        u * (u ^ 2 + v ^ 2) ^ k * (4 * c4 * u ^ 3 + 2 * c2 * u + c1)) *
      Real.exp (-(c4 * u ^ 4 + c2 * u ^ 2 + c1 * u + c0)) = 0 := by
  let E : ℝ → ℝ := fun u ↦ c4 * u ^ 4 + c2 * u ^ 2 + c1 * u + c0
  let F : ℝ → ℝ := fun u ↦ u * (u ^ 2 + v ^ 2) ^ k * Real.exp (-E u)
  let F' : ℝ → ℝ := fun u ↦
    ((u ^ 2 + v ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1) -
      u * (u ^ 2 + v ^ 2) ^ k * (4 * c4 * u ^ 3 + 2 * c2 * u + c1)) * Real.exp (-E u)
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
    have hpoly : HasDerivAt (fun t : ℝ ↦ t * (t ^ 2 + v ^ 2) ^ k)
        ((u ^ 2 + v ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1)) u := by
      refine ((hasDerivAt_id' u).mul (hq.pow k)).congr_deriv ?_
      simp only [one_mul, Pi.pow_apply]; ring
    have hE : HasDerivAt E (4 * c4 * u ^ 3 + 2 * c2 * u + c1) u := by
      have hsum := ((((hasDerivAt_pow 4 u).const_mul c4).add
        ((hasDerivAt_pow 2 u).const_mul c2)).add ((hasDerivAt_id' u).const_mul c1)).add_const c0
      refine hsum.congr_deriv ?_; norm_num; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-E t))
        (-(4 * c4 * u ^ 3 + 2 * c2 * u + c1) * Real.exp (-E u)) u :=
      hE.neg.exp.congr_deriv (by dsimp [Pi.neg_apply]; ring)
    exact (hpoly.mul hexp).congr_deriv (by dsimp [F']; ring)
  let K : ℝ := c1 ^ 2 / 4 - c0 + (|c2| + 2) ^ 2 / (4 * c4)
  have hexp_bound : ∀ u : ℝ, Real.exp (-E u) ≤ Real.exp K * Real.exp (-u ^ 2) := fun u ↦ by
    have h1 : -c1 * u ≤ c1 ^ 2 / 4 + u ^ 2 := by nlinarith [sq_nonneg (c1 / 2 + u)]
    have h2 : -c2 * u ^ 2 ≤ |c2| * u ^ 2 := by nlinarith [neg_le_abs c2, sq_nonneg u]
    have h3 : 0 ≤ c4 * (u ^ 2 - (|c2| + 2) / (2 * c4)) ^ 2 := mul_nonneg hc4.le (sq_nonneg _)
    have hid : c4 * (u ^ 2 - (|c2| + 2) / (2 * c4)) ^ 2 =
        c4 * u ^ 4 - (|c2| + 2) * u ^ 2 + (|c2| + 2) ^ 2 / (4 * c4) := by
      field_simp [hc4.ne']; ring
    have hE_le : -E u ≤ K - u ^ 2 := by dsimp [E, K]; linarith
    exact (Real.exp_le_exp.mpr hE_le).trans_eq (by rw [sub_eq_add_neg, Real.exp_add])
  let CN : ℝ := 1 + (1 + (2 * (((2 * k + 4 : ℕ) : ℝ) + 1)) ^ (2 * k + 4))
  let B0 : ℝ := (1 + v ^ 2) ^ k * 2 ^ k
  have hphi_le : ∀ u : ℝ,
      (u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) * Real.exp (-E u) ≤
        (Real.exp K * B0 * 4 * CN) * Real.exp (-(1 / 2) * u ^ 2) := fun u ↦ by
    have h1 : (u ^ 2 + v ^ 2) ^ k ≤ ((1 + v ^ 2) * (1 + u ^ 2)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg u, sq_nonneg v]) k
    have h2 : (1 + u ^ 2) ^ k ≤ 2 ^ k * (1 + |u| ^ (2 * k)) := by
      rw [← sq_abs u]
      by_cases h : |u| ^ 2 ≤ 1
      · have hle2 : 1 + |u| ^ 2 ≤ 2 := by linarith
        exact (pow_le_pow_left₀ (by positivity) hle2 k).trans
          (by nlinarith [pow_nonneg (abs_nonneg u) (2 * k),
            pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k])
      · have hle2 : 1 + |u| ^ 2 ≤ 2 * |u| ^ 2 := by linarith
        calc (1 + |u| ^ 2) ^ k ≤ (2 * |u| ^ 2) ^ k := pow_le_pow_left₀ (by positivity) hle2 k
          _ = 2 ^ k * |u| ^ (2 * k) := by rw [mul_pow, ← pow_mul]
          _ ≤ 2 ^ k * (1 + |u| ^ (2 * k)) := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hrad : (u ^ 2 + v ^ 2) ^ k ≤ B0 * (1 + |u| ^ (2 * k)) :=
      (h1.trans_eq (mul_pow _ _ _)).trans
        (by dsimp [B0]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
    have hmul4 : (1 + |u| ^ (2 * k)) * (1 + |u| ^ 4) ≤ 4 * (1 + |u| ^ (2 * k + 4)) := by
      have h2k := abs_pow_le_one_add (by omega : 2 * k ≤ 2 * k + 4) u
      have h4 := abs_pow_le_one_add (by omega : 4 ≤ 2 * k + 4) u
      have heq : (1 + |u| ^ (2 * k)) * (1 + |u| ^ 4) =
          1 + |u| ^ (2 * k) + |u| ^ 4 + |u| ^ (2 * k) * |u| ^ 4 := by ring
      rw [← pow_add] at heq; linarith [pow_nonneg (abs_nonneg u) (2 * k + 4)]
    have hCN : (1 + |u| ^ (2 * k + 4)) * Real.exp (-u ^ 2) ≤
        CN * Real.exp (-(1 / 2) * u ^ 2) := by
      have h0 : Real.exp (-u ^ 2) ≤ Real.exp (-(1 / 2) * u ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
      have hN := abs_pow_mul_exp_neg_sq_le' (2 * k + 4) u; dsimp [CN]; linarith
    have hA : (u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) ≤ B0 * 4 * (1 + |u| ^ (2 * k + 4)) := by
      have := mul_le_mul_of_nonneg_right hrad (by positivity : 0 ≤ 1 + |u| ^ 4)
      have := mul_le_mul_of_nonneg_left hmul4 (by positivity : 0 ≤ B0)
      linarith
    calc (u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) * Real.exp (-E u)
        ≤ (B0 * 4 * (1 + |u| ^ (2 * k + 4))) * (Real.exp K * Real.exp (-u ^ 2)) :=
          mul_le_mul hA (hexp_bound u) (Real.exp_pos _).le (by positivity)
      _ = Real.exp K * B0 * 4 * ((1 + |u| ^ (2 * k + 4)) * Real.exp (-u ^ 2)) := by ring
      _ ≤ (Real.exp K * B0 * 4 * CN) * Real.exp (-(1 / 2) * u ^ 2) := by
          have := mul_le_mul_of_nonneg_left hCN (by positivity : 0 ≤ Real.exp K * B0 * 4)
          linarith
  have hF_le : ∀ u : ℝ, ‖F u‖ ≤ (Real.exp K * B0 * 4 * CN) * Real.exp (-(1 / 2) * u ^ 2) := by
    intro u; rw [Real.norm_eq_abs]; dsimp [F]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (pow_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) k)]
    have h14 := abs_pow_le_one_add (by omega : 1 ≤ 4) u; rw [pow_one] at h14
    calc |u| * (u ^ 2 + v ^ 2) ^ k * Real.exp (-E u)
        ≤ (1 + |u| ^ 4) * (u ^ 2 + v ^ 2) ^ k * Real.exp (-E u) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h14 (pow_nonneg (by positivity) k))
            (Real.exp_pos (-E u)).le
      _ = (u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) * Real.exp (-E u) := by ring
      _ ≤ (Real.exp K * B0 * 4 * CN) * Real.exp (-(1 / 2) * u ^ 2) := hphi_le u
  let M : ℝ := 1 + 2 * (k : ℝ) + 4 * c4 + 2 * |c2| + |c1|
  have hF'_le : ∀ u : ℝ, ‖F' u‖ ≤ (M * (Real.exp K * B0 * 4 * CN)) * Real.exp (-(1 / 2) * u ^ 2) :=
    fun u ↦ by
      have hk_term :
          (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1) ≤ (k : ℝ) * (u ^ 2 + v ^ 2) ^ k := by
        rcases k with _ | k'
        · simp
        · have huv : u ^ 2 ≤ u ^ 2 + v ^ 2 := by linarith [sq_nonneg v]
          have hpow_nn : 0 ≤ (u ^ 2 + v ^ 2) ^ k' := pow_nonneg (by positivity) k'
          have hle : u ^ 2 * (u ^ 2 + v ^ 2) ^ k' ≤ (u ^ 2 + v ^ 2) ^ (k' + 1) := by
            rw [pow_succ' (u ^ 2 + v ^ 2) k']; exact mul_le_mul_of_nonneg_right huv hpow_nn
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (k' + 1))
      have htri1 : |4 * c4 * u ^ 3| = 4 * c4 * |u| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hc4, abs_pow]
      have htri2 : |2 * c2 * u| = 2 * |c2| * |u| := by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have htri : |4 * c4 * u ^ 3 + 2 * c2 * u + c1| ≤
          4 * c4 * |u| ^ 3 + 2 * |c2| * |u| + |c1| :=
        (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add htri1.le htri2.le)) le_rfl)
      have h14 := abs_pow_le_one_add (by omega : 1 ≤ 4) u; rw [pow_one] at h14
      have h24 := abs_pow_le_one_add (by omega : 2 ≤ 4) u
      have hpoly : |4 * c4 * u ^ 3 + 2 * c2 * u + c1| * |u| ≤
          (4 * c4 + 2 * |c2| + |c1|) * (1 + |u| ^ 4) := by
        have hmul := mul_le_mul_of_nonneg_right htri (abs_nonneg u)
        have h31 : |u| ^ 3 * |u| = |u| ^ 4 := by ring
        have h11 : |u| * |u| = |u| ^ 2 := by ring
        have hle4 : |u| ^ 4 ≤ 1 + |u| ^ 4 := le_add_of_nonneg_left zero_le_one
        nlinarith [abs_nonneg c1, abs_nonneg c2, hc4.le]
      have hleft : |(u ^ 2 + v ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1)| ≤
          (1 + 2 * (k : ℝ)) * (u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : (u ^ 2 + v ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1) ≤
            (1 + 2 * (k : ℝ)) * (u ^ 2 + v ^ 2) ^ k := by nlinarith
        exact h1.trans (le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg (abs_nonneg u) 4]))
      have hright : |u * (u ^ 2 + v ^ 2) ^ k * (4 * c4 * u ^ 3 + 2 * c2 * u + c1)| ≤
          (4 * c4 + 2 * |c2| + |c1|) * (u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) k)]
        calc |u| * (u ^ 2 + v ^ 2) ^ k * |4 * c4 * u ^ 3 + 2 * c2 * u + c1|
            = (u ^ 2 + v ^ 2) ^ k * (|4 * c4 * u ^ 3 + 2 * c2 * u + c1| * |u|) := by ring
          _ ≤ (u ^ 2 + v ^ 2) ^ k * ((4 * c4 + 2 * |c2| + |c1|) * (1 + |u| ^ 4)) :=
              mul_le_mul_of_nonneg_left hpoly (by positivity)
          _ = _ := by ring
      have hsub := (abs_sub _ _).trans (add_le_add hleft hright)
      have hM : |(u ^ 2 + v ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1) -
          u * (u ^ 2 + v ^ 2) ^ k * (4 * c4 * u ^ 3 + 2 * c2 * u + c1)| ≤
          M * ((u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4)) := by dsimp [M]; linarith
      rw [Real.norm_eq_abs]; dsimp [F']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ M * ((u ^ 2 + v ^ 2) ^ k * (1 + |u| ^ 4) * Real.exp (-E u)) := by
            have := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-E u)).le; linarith
        _ ≤ M * ((Real.exp K * B0 * 4 * CN) * Real.exp (-(1 / 2) * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (hphi_le u) (by dsimp [M]; positivity)
        _ = _ := by ring
  have hE_cont : Continuous E := by fun_prop
  have hF'_cont : Continuous F' := by dsimp [F']; fun_prop
  have hF'_int : Integrable F' volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (M * (Real.exp K * B0 * 4 * CN))).mono' hF'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hF'_le)
  have htend_exp : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / 2) * R ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (by norm_num : -(1 / 2 : ℝ) < 0) (tendsto_pow_atTop (by norm_num)))
  have htend_pos : Tendsto F atTop (𝓝 0) := squeeze_zero_norm hF_le
    (by simpa using htend_exp.const_mul (Real.exp K * B0 * 4 * CN))
  have htend_neg : Tendsto (fun R : ℝ ↦ F (-R)) atTop (𝓝 0) := squeeze_zero_norm
    (fun R ↦ by simpa using hF_le (-R))
    (by simpa using htend_exp.const_mul (Real.exp K * B0 * 4 * CN))
  have htend_diff : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, F' u) atTop (𝓝 0) := by
    have hder_eq : deriv F = F' := funext fun u ↦ (hderiv u).deriv
    have heq : (fun R : ℝ ↦ ∫ u in (-R)..R, F' u) = fun R : ℝ ↦ F R - F (-R) := funext fun R ↦ by
      rw [← hder_eq]
      exact intervalIntegral.integral_deriv_eq_sub
        (fun u _ ↦ (hderiv u).differentiableAt) (hder_eq ▸ hF'_int.intervalIntegrable)
    rw [heq]; simpa using htend_pos.sub htend_neg
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hF'_int tendsto_neg_atTop_atBot tendsto_id) htend_diff

private lemma boxCardSucc (d L : ℕ) :
    Fintype.card (PeriodicBox d L) = (Fintype.card (PeriodicBox d L) - 1) + 1 := by
  rw [card_periodicBox]; have hpos : 0 < (2 * L + 1) ^ d := Nat.pow_pos (by omega); omega

private noncomputable def boxEquiv (d L : ℕ) :
    Fin ((Fintype.card (PeriodicBox d L) - 1) + 1) ≃ PeriodicBox d L :=
  let e0 := Fintype.equivFinOfCardEq (boxCardSucc d L)
  (Equiv.swap (0 : Fin ((Fintype.card (PeriodicBox d L) - 1) + 1)) (e0 0)).trans e0.symm

private lemma boxEquiv_zero (d L : ℕ) : boxEquiv d L 0 = 0 := by dsimp [boxEquiv]; simp

private lemma sum_boxEquiv_succ {d L : ℕ} (f : PeriodicBox d L → ℝ) :
    (∑ j : Fin (Fintype.card (PeriodicBox d L) - 1), f (boxEquiv d L j.succ)) =
      ∑ y ∈ Finset.univ.erase (0 : PeriodicBox d L), f y := by
  have h1 := (boxEquiv d L).sum_comp f
  rw [Fin.sum_univ_succ, boxEquiv_zero,
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : PeriodicBox d L))] at h1
  linarith

private noncomputable def siteSplitBack (d L : ℕ) :
    (ℝ × ℝ) × (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) ≃ᵐ (PeriodicBox d L → ℂ) :=
  ((Complex.measurableEquivRealProd.symm.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) 0).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : PeriodicBox d L ↦ ℂ) (boxEquiv d L))

private lemma measurePreserving_siteSplitBack (d L : ℕ) :
    MeasurePreserving (siteSplitBack d L) volume volume := by
  have hm1 : MeasurePreserving
      (Complex.measurableEquivRealProd.symm.prodCongr
        (MeasurableEquiv.refl (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ)))
      (volume : Measure ((ℝ × ℝ) × (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ)))
      (volume : Measure (ℂ × (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Complex.volume_preserving_equiv_real_prod.symm.prod (MeasurePreserving.id _)
  have hm2 := (volume_preserving_piFinSuccAbove
    (fun _ : Fin ((Fintype.card (PeriodicBox d L) - 1) + 1) ↦ ℂ) 0).symm
  have hm3 := volume_measurePreserving_piCongrLeft (fun _ : PeriodicBox d L ↦ ℂ) (boxEquiv d L)
  exact hm3.comp (hm2.comp hm1)

private lemma siteSplitBack_apply_zero (d L : ℕ) (u v : ℝ)
    (φ : Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) :
    siteSplitBack d L ((u, v), φ) 0 = ⟨u, v⟩ := by
  have h0 : (0 : PeriodicBox d L) = boxEquiv d L 0 := (boxEquiv_zero d L).symm
  rw [h0]
  simp only [siteSplitBack, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    MeasurableEquiv.prodCongr]
  rfl

private lemma siteSplitBack_apply_succ (d L : ℕ) (u v : ℝ)
    (φ : Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ)
    (j : Fin (Fintype.card (PeriodicBox d L) - 1)) :
    siteSplitBack d L ((u, v), φ) (boxEquiv d L j.succ) = φ j := by
  simp only [siteSplitBack, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    MeasurableEquiv.prodCongr, ← Fin.zero_succAbove j]
  rfl

private lemma gibbs_energy_split {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ) :
    (∀ (v : ℝ) (φ : Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ), ∃ c0 : ℝ, ∀ u : ℝ,
      beta * (finiteHamiltonian α lam L (siteSplitBack d L ((u, v), φ)) -
        nu * finiteParticleNumber (siteSplitBack d L ((u, v), φ))) =
        (beta * lam / 2) * u ^ 4 + (beta * (periodicHopping α L 0 - nu + lam * v ^ 2)) * u ^ 2 +
          (beta * ∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
            (periodicHopping α L (-(boxEquiv d L j.succ)) +
              periodicHopping α L (boxEquiv d L j.succ)) * (φ j).re) * u + c0) ∧
    (∀ (u : ℝ) (φ : Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ), ∃ c0 : ℝ, ∀ v : ℝ,
      beta * (finiteHamiltonian α lam L (siteSplitBack d L ((u, v), φ)) -
        nu * finiteParticleNumber (siteSplitBack d L ((u, v), φ))) =
        (beta * lam / 2) * v ^ 4 + (beta * (periodicHopping α L 0 - nu + lam * u ^ 2)) * v ^ 2 +
          (beta * ∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
            (periodicHopping α L (-(boxEquiv d L j.succ)) +
              periodicHopping α L (boxEquiv d L j.succ)) * (φ j).im) * v + c0) := by
  let a0 := periodicHopping α L 0 - nu
  let bu : (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) → ℝ := fun φ ↦
    ∑ j, (periodicHopping α L (-(boxEquiv d L j.succ)) +
      periodicHopping α L (boxEquiv d L j.succ)) * (φ j).re
  let bv : (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) → ℝ := fun φ ↦
    ∑ j, (periodicHopping α L (-(boxEquiv d L j.succ)) +
      periodicHopping α L (boxEquiv d L j.succ)) * (φ j).im
  let rest : (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) → ℝ := fun φ ↦
    (∑ i, ∑ j, periodicHopping α L (boxEquiv d L i.succ - boxEquiv d L j.succ) *
      (φ i * conj (φ j)).re) + (lam / 2) * (∑ j, ‖φ j‖ ^ 4) - nu * (∑ j, ‖φ j‖ ^ 2)
  have hmain : ∀ (u v : ℝ) (φ : Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ),
      beta * (finiteHamiltonian α lam L (siteSplitBack d L ((u, v), φ)) -
        nu * finiteParticleNumber (siteSplitBack d L ((u, v), φ))) =
      beta * ((lam / 2) * (u ^ 2 + v ^ 2) ^ 2 + a0 * (u ^ 2 + v ^ 2) +
        bu φ * u + bv φ * v + rest φ) := fun u v φ ↦ by
    let ψ := siteSplitBack d L ((u, v), φ)
    have h0 : ψ 0 = ⟨u, v⟩ := siteSplitBack_apply_zero d L u v φ
    have hj : ∀ j, ψ (boxEquiv d L j.succ) = φ j := siteSplitBack_apply_succ d L u v φ
    have hn0 : ‖ψ 0‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, h0, Complex.normSq_apply]; ring
    have hN : finiteParticleNumber ψ = (u ^ 2 + v ^ 2) + ∑ j, ‖φ j‖ ^ 2 := by
      rw [finiteParticleNumber_apply, ← (boxEquiv d L).sum_comp, Fin.sum_univ_succ,
        boxEquiv_zero, hn0]
      simp_rw [hj]
    have hQ4 : (∑ x : PeriodicBox d L, ‖ψ x‖ ^ 4) = (u ^ 2 + v ^ 2) ^ 2 + ∑ j, ‖φ j‖ ^ 4 := by
      rw [← (boxEquiv d L).sum_comp, Fin.sum_univ_succ, boxEquiv_zero]
      have h04 : ‖ψ 0‖ ^ 4 = (u ^ 2 + v ^ 2) ^ 2 := by
        calc ‖ψ 0‖ ^ 4 = (‖ψ 0‖ ^ 2) ^ 2 := by ring
          _ = (u ^ 2 + v ^ 2) ^ 2 := by rw [hn0]
      rw [h04]; simp_rw [hj]
    have hhop :
        (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
          periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re) =
        periodicHopping α L 0 * (u ^ 2 + v ^ 2) + bu φ * u + bv φ * v +
          ∑ i, ∑ j, periodicHopping α L (boxEquiv d L i.succ - boxEquiv d L j.succ) *
            (φ i * conj (φ j)).re := by
      rw [← (boxEquiv d L).sum_comp]
      have hsplit_row : ∀ x : PeriodicBox d L,
          (∑ y : PeriodicBox d L, periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re) =
          periodicHopping α L (x - 0) * (ψ x * conj (ψ 0)).re +
            ∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
              periodicHopping α L (x - boxEquiv d L j.succ) *
                (ψ x * conj (ψ (boxEquiv d L j.succ))).re := fun x ↦ by
        rw [← (boxEquiv d L).sum_comp, Fin.sum_univ_succ, boxEquiv_zero]
      simp_rw [hsplit_row, Fin.sum_univ_succ, boxEquiv_zero]
      have h00 : periodicHopping α L (0 - 0) * (ψ 0 * conj (ψ 0)).re =
          periodicHopping α L 0 * (u ^ 2 + v ^ 2) := by
        rw [sub_self, Complex.mul_conj, Complex.ofReal_re, h0, Complex.normSq_apply]; ring
      have h0j : (∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
          periodicHopping α L (0 - boxEquiv d L j.succ) *
            (ψ 0 * conj (ψ (boxEquiv d L j.succ))).re) =
          ∑ j, periodicHopping α L (-(boxEquiv d L j.succ)) * (u * (φ j).re + v * (φ j).im) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [zero_sub, h0, hj j]
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hi0 : (∑ i : Fin (Fintype.card (PeriodicBox d L) - 1),
          periodicHopping α L (boxEquiv d L i.succ - 0) *
            (ψ (boxEquiv d L i.succ) * conj (ψ 0)).re) =
          ∑ i, periodicHopping α L (boxEquiv d L i.succ) * (u * (φ i).re + v * (φ i).im) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sub_zero, h0, hj i]
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hij : (∑ i : Fin (Fintype.card (PeriodicBox d L) - 1),
          ∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
            periodicHopping α L (boxEquiv d L i.succ - boxEquiv d L j.succ) *
              (ψ (boxEquiv d L i.succ) * conj (ψ (boxEquiv d L j.succ))).re) =
          ∑ i, ∑ j, periodicHopping α L (boxEquiv d L i.succ - boxEquiv d L j.succ) *
            (φ i * conj (φ j)).re :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hj i, hj j]
      have hcross :
          (∑ j, periodicHopping α L (-(boxEquiv d L j.succ)) * (u * (φ j).re + v * (φ j).im)) +
          (∑ i, periodicHopping α L (boxEquiv d L i.succ) * (u * (φ i).re + v * (φ i).im)) =
          bu φ * u + bv φ * v := by
        dsimp [bu, bv]; simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h00, h0j, Finset.sum_add_distrib, hi0, hij]; linarith [hcross]
    change beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ) = _
    rw [finiteHamiltonian_def, hhop, hQ4, hN]; dsimp [a0, rest]; ring
  exact ⟨fun v φ ↦ ⟨beta * ((lam / 2) * v ^ 4 + a0 * v ^ 2 + bv φ * v + rest φ),
      fun u ↦ (hmain u v φ).trans (by ring)⟩,
    fun u φ ↦ ⟨beta * ((lam / 2) * u ^ 4 + a0 * u ^ 2 + bu φ * u + rest φ),
      fun v ↦ (hmain u v φ).trans (by ring)⟩⟩

private noncomputable def gibbsIBPIntegrand {d : ℕ} (α : (Fin d → ℤ) → ℝ)
    (lam beta nu : ℝ) (L k : ℕ) (p : ℂ → ℝ) (ψ : PeriodicBox d L → ℂ) : ℝ :=
  let a0 := periodicHopping α L 0 - nu
  let b := ∑ y ∈ Finset.univ.erase (0 : PeriodicBox d L),
    (periodicHopping α L (-y) + periodicHopping α L y) * p (ψ y)
  (‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1)) -
    p (ψ 0) * ‖ψ 0‖ ^ (2 * k) *
      (2 * beta * lam * p (ψ 0) * ‖ψ 0‖ ^ 2 + 2 * beta * a0 * p (ψ 0) + beta * b)) *
    finiteGibbsWeight α lam beta nu L ψ

private lemma gibbsIBPIntegrand_integrable {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L k : ℕ) {p : ℂ → ℝ} (hp_cont : Continuous p) (hp_le : ∀ z : ℂ, |p z| ≤ ‖z‖) :
    Integrable (gibbsIBPIntegrand α lam beta nu L k p) volume := by
  let a0 := periodicHopping α L 0 - nu
  let cy : PeriodicBox d L → ℝ := fun y ↦ periodicHopping α L (-y) + periodicHopping α L y
  let S' := Finset.univ.erase (0 : PeriodicBox d L)
  have hdom_int : ∀ (x : PeriodicBox d L) (m : ℕ),
      Integrable (fun ψ ↦ ‖ψ x‖ ^ m * finiteGibbsWeight α lam beta nu L ψ) volume :=
    fun x m ↦ integrable_norm_pow_mul_finiteGibbsWeight hα_range hlam hbeta nu L m x
  have hxy_dom : ∀ y ∈ S', Integrable (fun ψ ↦
      (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) * finiteGibbsWeight α lam beta nu L ψ) volume :=
    fun y _ ↦ by simpa only [Pi.add_def, add_mul] using
      ((hdom_int 0 (2 * k + 2)).add (hdom_int y (2 * k + 2)))
  have hcont : Continuous (gibbsIBPIntegrand α lam beta nu L k p) := by
    have hpoly : Continuous fun ψ : PeriodicBox d L → ℂ ↦
        ‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1)) -
          p (ψ 0) * ‖ψ 0‖ ^ (2 * k) *
            (2 * beta * lam * p (ψ 0) * ‖ψ 0‖ ^ 2 + 2 * beta * a0 * p (ψ 0) +
              beta * ∑ y ∈ S', cy y * p (ψ y)) := by fun_prop
    exact hpoly.mul (continuous_finiteGibbsWeight α lam beta nu L)
  let dom := fun ψ ↦ (1 + 2 * (k : ℝ)) * (‖ψ 0‖ ^ (2 * k) * finiteGibbsWeight α lam beta nu L ψ) +
    (2 * beta * lam) * (‖ψ 0‖ ^ (2 * k + 4) * finiteGibbsWeight α lam beta nu L ψ) +
    (2 * beta * |a0|) * (‖ψ 0‖ ^ (2 * k + 2) * finiteGibbsWeight α lam beta nu L ψ) +
    beta * ∑ y ∈ S', |cy y| * ((‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) *
      finiteGibbsWeight α lam beta nu L ψ)
  have hdom : Integrable dom volume :=
    ((((hdom_int 0 (2 * k)).const_mul _).add ((hdom_int 0 (2 * k + 4)).const_mul _)).add
      ((hdom_int 0 (2 * k + 2)).const_mul _)).add
      ((integrable_finsetSum S' fun y hy ↦ (hxy_dom y hy).const_mul |cy y|).const_mul beta)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ψ ↦ ?_)
  have hw := (finiteGibbsWeight_pos α lam beta nu L ψ).le
  have hp0_sq : (p (ψ 0)) ^ 2 ≤ ‖ψ 0‖ ^ 2 := by
    rw [← sq_abs (p (ψ 0))]; exact pow_le_pow_left₀ (abs_nonneg _) (hp_le (ψ 0)) 2
  have hterm_k : 2 * (k : ℝ) * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1)) ≤
      2 * (k : ℝ) * ‖ψ 0‖ ^ (2 * k) := by
    rcases k with _ | k'
    · simp
    · have heq : ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k') = ‖ψ 0‖ ^ (2 * (k' + 1)) := by
        rw [← pow_add]; congr 1; omega
      simp only [Nat.add_sub_cancel]
      calc 2 * ((k' + 1 : ℕ) : ℝ) * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k')
          ≤ 2 * ((k' + 1 : ℕ) : ℝ) * ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k') := by gcongr
        _ = 2 * ((k' + 1 : ℕ) : ℝ) * ‖ψ 0‖ ^ (2 * (k' + 1)) := by rw [mul_assoc, heq]
  have hb_le : |p (ψ 0)| * ‖ψ 0‖ ^ (2 * k) * |∑ y ∈ S', cy y * p (ψ y)| ≤
      ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) := by
    calc |p (ψ 0)| * ‖ψ 0‖ ^ (2 * k) * |∑ y ∈ S', cy y * p (ψ y)|
        ≤ ‖ψ 0‖ * ‖ψ 0‖ ^ (2 * k) * ∑ y ∈ S', |cy y| * |p (ψ y)| := by
          gcongr
          · exact hp_le (ψ 0)
          · exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun y _ ↦ (abs_mul (cy y) (p (ψ y))).le)
      _ ≤ ‖ψ 0‖ ^ (2 * k + 1) * ∑ y ∈ S', |cy y| * ‖ψ y‖ := by
          rw [pow_succ']; gcongr with y _; exact hp_le (ψ y)
      _ = ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 1) * ‖ψ y‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (pow_succ_mul_le_add_pow (2 * k + 1) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hlin : |p (ψ 0) * ‖ψ 0‖ ^ (2 * k) *
      (2 * beta * lam * p (ψ 0) * ‖ψ 0‖ ^ 2 + 2 * beta * a0 * p (ψ 0) +
        beta * ∑ y ∈ S', cy y * p (ψ y))| ≤
      2 * beta * lam * ‖ψ 0‖ ^ (2 * k + 4) + 2 * beta * |a0| * ‖ψ 0‖ ^ (2 * k + 2) +
        beta * ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) := by
    have hA1 : |2 * beta * lam * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k + 2)| ≤
        2 * beta * lam * ‖ψ 0‖ ^ (2 * k + 4) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hbeta,
        abs_of_pos hlam, abs_of_nonneg (sq_nonneg (p (ψ 0))),
        abs_of_nonneg (pow_nonneg (norm_nonneg (ψ 0)) _)]
      calc 2 * beta * lam * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k + 2)
          ≤ 2 * beta * lam * ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k + 2) := by gcongr
        _ = 2 * beta * lam * ‖ψ 0‖ ^ (2 * k + 4) := by rw [mul_assoc, ← pow_add]; congr 2; omega
    have hA2 : |2 * beta * a0 * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k)| ≤
        2 * beta * |a0| * ‖ψ 0‖ ^ (2 * k + 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hbeta,
        abs_of_nonneg (sq_nonneg (p (ψ 0))), abs_of_nonneg (pow_nonneg (norm_nonneg (ψ 0)) _)]
      calc 2 * beta * |a0| * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k)
          ≤ 2 * beta * |a0| * ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k) := by gcongr
        _ = 2 * beta * |a0| * ‖ψ 0‖ ^ (2 * k + 2) := by rw [mul_assoc, ← pow_add]; congr 2; omega
    have hA3 : |beta * (p (ψ 0) * ‖ψ 0‖ ^ (2 * k) * ∑ y ∈ S', cy y * p (ψ y))| ≤
        beta * ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) := by
      rw [abs_mul, abs_of_pos hbeta, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (norm_nonneg (ψ 0)) _)]
      exact mul_le_mul_of_nonneg_left hb_le hbeta.le
    calc _ = |(2 * beta * lam * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k + 2) +
            2 * beta * a0 * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * k)) +
            beta * (p (ψ 0) * ‖ψ 0‖ ^ (2 * k) * ∑ y ∈ S', cy y * p (ψ y))| := by
            congr 1; rw [pow_add]; ring
      _ ≤ _ := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hA3)).trans
            (add_le_add (add_le_add hA1 hA2) le_rfl)
  have hhead : |‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1))| ≤
      (1 + 2 * (k : ℝ)) * ‖ψ 0‖ ^ (2 * k) := by
    rw [abs_of_nonneg (by positivity)]; linarith
  rw [Real.norm_eq_abs]; dsimp [gibbsIBPIntegrand, dom]; rw [abs_mul, abs_of_nonneg hw]
  calc |‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * (p (ψ 0)) ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1)) -
        p (ψ 0) * ‖ψ 0‖ ^ (2 * k) *
          (2 * beta * lam * p (ψ 0) * ‖ψ 0‖ ^ 2 + 2 * beta * a0 * p (ψ 0) +
            beta * ∑ y ∈ S', cy y * p (ψ y))| *
        finiteGibbsWeight α lam beta nu L ψ
      ≤ ((1 + 2 * (k : ℝ)) * ‖ψ 0‖ ^ (2 * k) +
          (2 * beta * lam * ‖ψ 0‖ ^ (2 * k + 4) + 2 * beta * |a0| * ‖ψ 0‖ ^ (2 * k + 2) +
            beta * ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)))) *
          finiteGibbsWeight α lam beta nu L ψ :=
        mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hhead hlin)) hw
    _ = _ := by
        have hfs :
            (beta * ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2))) *
              finiteGibbsWeight α lam beta nu L ψ =
            beta * ∑ y ∈ S', |cy y| * ((‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)) *
              finiteGibbsWeight α lam beta nu L ψ) := by
          rw [mul_assoc, Finset.sum_mul]
          exact congr_arg (beta * ·) (Finset.sum_congr rfl fun y _ ↦ by ring)
        calc ((1 + 2 * (k : ℝ)) * ‖ψ 0‖ ^ (2 * k) +
                (2 * beta * lam * ‖ψ 0‖ ^ (2 * k + 4) + 2 * beta * |a0| * ‖ψ 0‖ ^ (2 * k + 2) +
                  beta * ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2)))) *
                finiteGibbsWeight α lam beta nu L ψ
            = (1 + 2 * (k : ℝ)) * (‖ψ 0‖ ^ (2 * k) * finiteGibbsWeight α lam beta nu L ψ) +
                2 * beta * lam * (‖ψ 0‖ ^ (2 * k + 4) * finiteGibbsWeight α lam beta nu L ψ) +
                2 * beta * |a0| * (‖ψ 0‖ ^ (2 * k + 2) * finiteGibbsWeight α lam beta nu L ψ) +
                (beta * ∑ y ∈ S', |cy y| * (‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2))) *
                  finiteGibbsWeight α lam beta nu L ψ := by ring
          _ = _ := by rw [hfs]

private lemma integral_gibbsIBPIntegrand_re_eq_zero {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L k : ℕ) :
    ∫ ψ, gibbsIBPIntegrand α lam beta nu L k Complex.re ψ = 0 := by
  have hGu_int := gibbsIBPIntegrand_integrable hα_range hlam hbeta nu L k
    Complex.continuous_re Complex.abs_re_le_norm
  have hmp := measurePreserving_siteSplitBack d L
  rw [← hmp.integral_comp']
  have hcomp_int : Integrable (fun q : (ℝ × ℝ) × (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) ↦
      gibbsIBPIntegrand α lam beta nu L k Complex.re (siteSplitBack d L q)) volume :=
    (hmp.integrable_comp_emb (siteSplitBack d L).measurableEmbedding).mpr hGu_int
  rw [Measure.volume_eq_prod] at hcomp_int ⊢
  rw [integral_prod_symm _ hcomp_int]
  refine integral_eq_zero_of_ae (hcomp_int.prod_left_ae.mono fun φ hφ ↦ ?_)
  dsimp only at hφ ⊢; rw [Measure.volume_eq_prod] at hφ ⊢; rw [integral_prod_symm _ hφ]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  obtain ⟨c0, hc0⟩ := (gibbs_energy_split α lam beta nu L).1 v φ
  let c2 := beta * (periodicHopping α L 0 - nu + lam * v ^ 2)
  let c1 := beta * ∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
    (periodicHopping α L (-(boxEquiv d L j.succ)) + periodicHopping α L (boxEquiv d L j.succ)) *
      (φ j).re
  have hsplit : (fun u : ℝ ↦
      gibbsIBPIntegrand α lam beta nu L k Complex.re (siteSplitBack d L ((u, v), φ))) =
      fun u : ℝ ↦
        ((u ^ 2 + v ^ 2) ^ k + 2 * (k : ℝ) * u ^ 2 * (u ^ 2 + v ^ 2) ^ (k - 1) -
          u * (u ^ 2 + v ^ 2) ^ k * (4 * (beta * lam / 2) * u ^ 3 + 2 * c2 * u + c1)) *
        Real.exp (-((beta * lam / 2) * u ^ 4 + c2 * u ^ 2 + c1 * u + c0)) := by
    ext u
    have h0 := siteSplitBack_apply_zero d L u v φ
    have hn : ‖siteSplitBack d L ((u, v), φ) 0‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, h0, Complex.normSq_apply]; ring
    have hn_pow : ∀ m : ℕ, ‖siteSplitBack d L ((u, v), φ) 0‖ ^ (2 * m) = (u ^ 2 + v ^ 2) ^ m :=
      fun m ↦ by rw [pow_mul, hn]
    have hb : (∑ y ∈ Finset.univ.erase (0 : PeriodicBox d L),
        (periodicHopping α L (-y) + periodicHopping α L y) *
          (siteSplitBack d L ((u, v), φ) y).re) =
        ∑ j, (periodicHopping α L (-(boxEquiv d L j.succ)) +
          periodicHopping α L (boxEquiv d L j.succ)) * (φ j).re := by
      rw [← sum_boxEquiv_succ]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [siteSplitBack_apply_succ]
    have hw : finiteGibbsWeight α lam beta nu L (siteSplitBack d L ((u, v), φ)) =
        Real.exp (-((beta * lam / 2) * u ^ 4 + c2 * u ^ 2 + c1 * u + c0)) := by
      rw [finiteGibbsWeight_apply, neg_mul, hc0 u]
    dsimp [gibbsIBPIntegrand]; rw [hw, hb, hn_pow k, hn_pow (k - 1), hn, h0]
    dsimp only [c2, c1]; ring
  dsimp only; rw [hsplit]; exact ibp_quartic_radial_1d k (by positivity) c2 c1 c0 v

private lemma integral_gibbsIBPIntegrand_im_eq_zero {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L k : ℕ) :
    ∫ ψ, gibbsIBPIntegrand α lam beta nu L k Complex.im ψ = 0 := by
  have hGv_int := gibbsIBPIntegrand_integrable hα_range hlam hbeta nu L k
    Complex.continuous_im Complex.abs_im_le_norm
  have hmp := measurePreserving_siteSplitBack d L
  rw [← hmp.integral_comp']
  have hcomp_int : Integrable (fun q : (ℝ × ℝ) × (Fin (Fintype.card (PeriodicBox d L) - 1) → ℂ) ↦
      gibbsIBPIntegrand α lam beta nu L k Complex.im (siteSplitBack d L q)) volume :=
    (hmp.integrable_comp_emb (siteSplitBack d L).measurableEmbedding).mpr hGv_int
  rw [Measure.volume_eq_prod] at hcomp_int ⊢
  rw [integral_prod_symm _ hcomp_int]
  refine integral_eq_zero_of_ae (hcomp_int.prod_left_ae.mono fun φ hφ ↦ ?_)
  dsimp only at hφ ⊢; rw [Measure.volume_eq_prod] at hφ ⊢; rw [integral_prod _ hφ]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  obtain ⟨c0, hc0⟩ := (gibbs_energy_split α lam beta nu L).2 u φ
  let c2 := beta * (periodicHopping α L 0 - nu + lam * u ^ 2)
  let c1 := beta * ∑ j : Fin (Fintype.card (PeriodicBox d L) - 1),
    (periodicHopping α L (-(boxEquiv d L j.succ)) + periodicHopping α L (boxEquiv d L j.succ)) *
      (φ j).im
  have hsplit : (fun v : ℝ ↦
      gibbsIBPIntegrand α lam beta nu L k Complex.im (siteSplitBack d L ((u, v), φ))) =
      fun v : ℝ ↦
        ((v ^ 2 + u ^ 2) ^ k + 2 * (k : ℝ) * v ^ 2 * (v ^ 2 + u ^ 2) ^ (k - 1) -
          v * (v ^ 2 + u ^ 2) ^ k * (4 * (beta * lam / 2) * v ^ 3 + 2 * c2 * v + c1)) *
        Real.exp (-((beta * lam / 2) * v ^ 4 + c2 * v ^ 2 + c1 * v + c0)) := by
    ext v
    have h0 := siteSplitBack_apply_zero d L u v φ
    have hn : ‖siteSplitBack d L ((u, v), φ) 0‖ ^ 2 = v ^ 2 + u ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, h0, Complex.normSq_apply]; ring
    have hn_pow : ∀ m : ℕ, ‖siteSplitBack d L ((u, v), φ) 0‖ ^ (2 * m) = (v ^ 2 + u ^ 2) ^ m :=
      fun m ↦ by rw [pow_mul, hn]
    have hb : (∑ y ∈ Finset.univ.erase (0 : PeriodicBox d L),
        (periodicHopping α L (-y) + periodicHopping α L y) *
          (siteSplitBack d L ((u, v), φ) y).im) =
        ∑ j, (periodicHopping α L (-(boxEquiv d L j.succ)) +
          periodicHopping α L (boxEquiv d L j.succ)) * (φ j).im := by
      rw [← sum_boxEquiv_succ]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [siteSplitBack_apply_succ]
    have hw : finiteGibbsWeight α lam beta nu L (siteSplitBack d L ((u, v), φ)) =
        Real.exp (-((beta * lam / 2) * v ^ 4 + c2 * v ^ 2 + c1 * v + c0)) := by
      rw [finiteGibbsWeight_apply, neg_mul, hc0 v]
    dsimp [gibbsIBPIntegrand]; rw [hw, hb, hn_pow k, hn_pow (k - 1), hn, h0]
    dsimp only [c2, c1]; ring
  dsimp only; rw [hsplit]; exact ibp_quartic_radial_1d k (by positivity) c2 c1 c0 u

/-- Exact Dyson–Schwinger / integration-by-parts identity for all even single-site moments
`E[‖ψ 0‖^{2k + 4}]` under the finite-box grand canonical Gibbs measure (`Definition 7.5`). -/
theorem finiteGibbs_even_moment_identity {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L k : ℕ) :
    let μL := finiteGibbsMeasure α lam beta nu L
    2 * beta * lam * (∫ ψ, ‖ψ 0‖ ^ (2 * k + 4) ∂μL) =
      2 * ((k : ℝ) + 1) * (∫ ψ, ‖ψ 0‖ ^ (2 * k) ∂μL) -
      2 * beta * (periodicHopping α L 0 - nu) * (∫ ψ, ‖ψ 0‖ ^ (2 * k + 2) ∂μL) -
      beta * ∑ y ∈ Finset.univ.erase (0 : PeriodicBox d L),
        (periodicHopping α L (-y) + periodicHopping α L y) *
          (∫ ψ, ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re ∂μL) := by
  intro μL
  let S' := Finset.univ.erase (0 : PeriodicBox d L)
  let a0 := periodicHopping α L 0 - nu
  let cy : PeriodicBox d L → ℝ := fun y ↦ periodicHopping α L (-y) + periodicHopping α L y
  have hsum_zero : ∫ ψ, (gibbsIBPIntegrand α lam beta nu L k Complex.re ψ +
      gibbsIBPIntegrand α lam beta nu L k Complex.im ψ) = 0 := by
    rw [integral_add
      (gibbsIBPIntegrand_integrable hα_range hlam hbeta nu L k
        Complex.continuous_re Complex.abs_re_le_norm)
      (gibbsIBPIntegrand_integrable hα_range hlam hbeta nu L k
        Complex.continuous_im Complex.abs_im_le_norm),
      integral_gibbsIBPIntegrand_re_eq_zero hα_range hlam hbeta nu L k,
      integral_gibbsIBPIntegrand_im_eq_zero hα_range hlam hbeta nu L k, add_zero]
  have hdom_int : ∀ (x : PeriodicBox d L) (m : ℕ),
      Integrable (fun ψ ↦ finiteGibbsWeight α lam beta nu L ψ * ‖ψ x‖ ^ m) volume := fun x m ↦ by
    simpa only [mul_comm] using
      integrable_norm_pow_mul_finiteGibbsWeight hα_range hlam hbeta nu L m x
  have hcross_int : ∀ y ∈ S', Integrable (fun ψ ↦
      finiteGibbsWeight α lam beta nu L ψ * (‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re)) volume :=
    fun y _ ↦ by
      have hcont : Continuous fun ψ : PeriodicBox d L → ℂ ↦
          finiteGibbsWeight α lam beta nu L ψ * (‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re) :=
        (continuous_finiteGibbsWeight α lam beta nu L).mul
          (((continuous_apply 0).norm.pow (2 * k)).mul
            (Complex.continuous_re.comp ((continuous_apply 0).mul
              (Complex.continuous_conj.comp (continuous_apply y)))))
      refine (((hdom_int 0 (2 * k + 2)).add (hdom_int y (2 * k + 2))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ψ ↦ ?_))
      have hw := (finiteGibbsWeight_pos α lam beta nu L ψ).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_mul,
        abs_of_nonneg (pow_nonneg (norm_nonneg (ψ 0)) _)]
      have hre : |(ψ 0 * conj (ψ y)).re| ≤ ‖ψ 0‖ * ‖ψ y‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj])
      have hmul : ‖ψ 0‖ ^ (2 * k) * |(ψ 0 * conj (ψ y)).re| ≤
          ‖ψ 0‖ ^ (2 * k + 2) + ‖ψ y‖ ^ (2 * k + 2) :=
        (mul_le_mul_of_nonneg_left hre (pow_nonneg (norm_nonneg _) _)).trans_eq
          (by rw [pow_succ']; ring) |>.trans
          (pow_succ_mul_le_add_pow (2 * k + 1) (norm_nonneg _) (norm_nonneg _))
      dsimp only [Pi.add_apply]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left hmul hw
  let f0 : (PeriodicBox d L → ℂ) → ℝ :=
    fun ψ ↦ (2 * ((k : ℝ) + 1)) * (finiteGibbsWeight α lam beta nu L ψ * ‖ψ 0‖ ^ (2 * k))
  let f4 : (PeriodicBox d L → ℂ) → ℝ :=
    fun ψ ↦ (2 * beta * lam) * (finiteGibbsWeight α lam beta nu L ψ * ‖ψ 0‖ ^ (2 * k + 4))
  let f2 : (PeriodicBox d L → ℂ) → ℝ :=
    fun ψ ↦ (2 * beta * a0) * (finiteGibbsWeight α lam beta nu L ψ * ‖ψ 0‖ ^ (2 * k + 2))
  let fs : (PeriodicBox d L → ℂ) → ℝ := fun ψ ↦
    beta * ∑ y ∈ S', cy y * (finiteGibbsWeight α lam beta nu L ψ *
      (‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re))
  have hsum_eq : (fun ψ ↦ gibbsIBPIntegrand α lam beta nu L k Complex.re ψ +
      gibbsIBPIntegrand α lam beta nu L k Complex.im ψ) =
      (f0 - f4 - f2) - fs := by
    ext ψ
    have hsq : (ψ 0).re ^ 2 + (ψ 0).im ^ 2 = ‖ψ 0‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hk_term : 2 * (k : ℝ) * ((ψ 0).re ^ 2 + (ψ 0).im ^ 2) * ‖ψ 0‖ ^ (2 * (k - 1)) =
        2 * (k : ℝ) * ‖ψ 0‖ ^ (2 * k) := by
      rw [hsq]; rcases k with _ | k'
      · simp
      · have heq : ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k') = ‖ψ 0‖ ^ (2 * (k' + 1)) := by
          rw [← pow_add]; congr 1; omega
        simp only [Nat.add_sub_cancel]
        calc _ = 2 * ((k' + 1 : ℕ) : ℝ) * (‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k')) := by ring
          _ = _ := by rw [heq]
    have hre_dot : (ψ 0).re * (∑ y ∈ S', cy y * (ψ y).re) +
        (ψ 0).im * (∑ y ∈ S', cy y * (ψ y).im) =
        ∑ y ∈ S', cy y * (ψ 0 * conj (ψ y)).re := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hpow4 : ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k) * ‖ψ 0‖ ^ 2 = ‖ψ 0‖ ^ (2 * k + 4) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow2 : ‖ψ 0‖ ^ 2 * ‖ψ 0‖ ^ (2 * k) = ‖ψ 0‖ ^ (2 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    dsimp [gibbsIBPIntegrand, f0, f4, f2, fs]
    have hstep1 :
        (‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * (ψ 0).re ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1)) -
          (ψ 0).re * ‖ψ 0‖ ^ (2 * k) *
            (2 * beta * lam * (ψ 0).re * ‖ψ 0‖ ^ 2 + 2 * beta * a0 * (ψ 0).re +
              beta * ∑ y ∈ S', cy y * (ψ y).re)) *
          finiteGibbsWeight α lam beta nu L ψ +
        (‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * (ψ 0).im ^ 2 * ‖ψ 0‖ ^ (2 * (k - 1)) -
          (ψ 0).im * ‖ψ 0‖ ^ (2 * k) *
            (2 * beta * lam * (ψ 0).im * ‖ψ 0‖ ^ 2 + 2 * beta * a0 * (ψ 0).im +
              beta * ∑ y ∈ S', cy y * (ψ y).im)) *
          finiteGibbsWeight α lam beta nu L ψ =
        (2 * ‖ψ 0‖ ^ (2 * k) + 2 * (k : ℝ) * ((ψ 0).re ^ 2 + (ψ 0).im ^ 2) *
            ‖ψ 0‖ ^ (2 * (k - 1)) -
          2 * beta * lam * (((ψ 0).re ^ 2 + (ψ 0).im ^ 2) * ‖ψ 0‖ ^ (2 * k) * ‖ψ 0‖ ^ 2) -
          2 * beta * a0 * (((ψ 0).re ^ 2 + (ψ 0).im ^ 2) * ‖ψ 0‖ ^ (2 * k)) -
          beta * ‖ψ 0‖ ^ (2 * k) *
            ((ψ 0).re * ∑ y ∈ S', cy y * (ψ y).re + (ψ 0).im * ∑ y ∈ S', cy y * (ψ y).im)) *
          finiteGibbsWeight α lam beta nu L ψ := by ring
    have hfs :
        (beta * ‖ψ 0‖ ^ (2 * k) * ∑ y ∈ S', cy y * (ψ 0 * conj (ψ y)).re) *
          finiteGibbsWeight α lam beta nu L ψ =
        beta * ∑ y ∈ S', cy y * (finiteGibbsWeight α lam beta nu L ψ *
          (‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re)) := by
      calc (beta * ‖ψ 0‖ ^ (2 * k) * ∑ y ∈ S', cy y * (ψ 0 * conj (ψ y)).re) *
            finiteGibbsWeight α lam beta nu L ψ
          = beta * (‖ψ 0‖ ^ (2 * k) *
              ((∑ y ∈ S', cy y * (ψ 0 * conj (ψ y)).re) *
                finiteGibbsWeight α lam beta nu L ψ)) := by ring
        _ = beta * ∑ y ∈ S', cy y * (finiteGibbsWeight α lam beta nu L ψ *
              (‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact congr_arg (beta * ·) (Finset.sum_congr rfl fun y _ ↦ by ring)
    rw [hstep1, hk_term, hsq, hpow4, hpow2, hre_dot, sub_mul, sub_mul, sub_mul, hfs]
    ring
  have h0 : Integrable f0 volume := (hdom_int 0 (2 * k)).const_mul _
  have h4 : Integrable f4 volume := (hdom_int 0 (2 * k + 4)).const_mul _
  have h2 : Integrable f2 volume := (hdom_int 0 (2 * k + 2)).const_mul _
  have hs : Integrable fs volume :=
    (integrable_finsetSum S' fun y hy ↦ (hcross_int y hy).const_mul (cy y)).const_mul beta
  rw [hsum_eq] at hsum_zero
  change (∫ ψ, (f0 - f4 - f2) ψ - fs ψ) = 0 at hsum_zero
  rw [integral_sub ((h0.sub h4).sub h2) hs] at hsum_zero
  change (∫ ψ, (f0 - f4) ψ - f2 ψ) - ∫ ψ, fs ψ = 0 at hsum_zero
  rw [integral_sub (h0.sub h4) h2] at hsum_zero
  change ((∫ ψ, f0 ψ - f4 ψ) - ∫ ψ, f2 ψ) - ∫ ψ, fs ψ = 0 at hsum_zero
  rw [integral_sub h0 h4] at hsum_zero
  have hS_int : ∫ ψ, fs ψ =
      beta * ∑ y ∈ S', cy y * ∫ ψ, finiteGibbsWeight α lam beta nu L ψ *
        (‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re) := by
    dsimp [fs]
    rw [integral_const_mul, integral_finsetSum S' fun y hy ↦ (hcross_int y hy).const_mul (cy y)]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ integral_const_mul (cy y) _
  rw [hS_int] at hsum_zero
  simp only [f0, f4, f2, integral_const_mul] at hsum_zero
  have hmulZ := congrArg ((finiteGibbsPartition α lam beta nu L)⁻¹ * ·) hsum_zero
  simp only [mul_zero, mul_sub] at hmulZ
  rw [mul_left_comm _ (2 * ((k : ℝ) + 1)), mul_left_comm _ (2 * beta * lam),
    mul_left_comm _ (2 * beta * a0), mul_left_comm _ beta, Finset.mul_sum] at hmulZ
  simp_rw [mul_left_comm (finiteGibbsPartition α lam beta nu L)⁻¹ (cy _),
    ← integral_finiteGibbsMeasure hα_range hlam hbeta nu L] at hmulZ
  linarith

theorem sum_abs_periodicHopping_symm_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (L : ℕ) :
    ∑ y : PeriodicBox d L, |periodicHopping α L (-y) + periodicHopping α L y| ≤
      2 * ∑ w ∈ latticeBall d 0 ℓ, |α w| := by
  let L1 : ℝ := ∑ w ∈ latticeBall d 0 ℓ, |α w|
  calc ∑ y : PeriodicBox d L, |periodicHopping α L (-y) + periodicHopping α L y|
      ≤ ∑ y : PeriodicBox d L, (|periodicHopping α L (-y)| + |periodicHopping α L y|) :=
        Finset.sum_le_sum fun y _ ↦ abs_add_le _ _
    _ = (∑ z : PeriodicBox d L, |periodicHopping α L z|) +
          ∑ z : PeriodicBox d L, |periodicHopping α L z| := by
        rw [Finset.sum_add_distrib]
        congr 1; exact Equiv.sum_comp (Equiv.neg _) fun z ↦ |periodicHopping α L z|
    _ ≤ L1 + L1 := add_le_add (sum_abs_periodicHopping_le hα_range L)
        (sum_abs_periodicHopping_le hα_range L)
    _ = 2 * L1 := by ring

theorem gibbs_cross_moment_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L k : ℕ) {C2 : ℝ}
    (hC2 : ∀ y : PeriodicBox d L,
      (∫ ψ, ‖ψ y‖ ^ (2 * (k + 1)) ∂finiteGibbsMeasure α lam beta nu L) ≤ C2)
    (y : PeriodicBox d L) :
    |∫ ψ, ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re ∂finiteGibbsMeasure α lam beta nu L| ≤
      2 * C2 := by
  let μL := finiteGibbsMeasure α lam beta nu L
  have hint : ∀ (m : ℕ) (z : PeriodicBox d L), Integrable (fun ψ ↦ ‖ψ z‖ ^ m) μL := fun m z ↦
    integrable_finiteGibbsMeasure α lam beta nu L
      (by simpa only [mul_comm] using
        integrable_norm_pow_mul_finiteGibbsWeight hα_range hlam hbeta nu L m z)
  have hcont : Continuous fun ψ : PeriodicBox d L → ℂ ↦ ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re :=
    ((continuous_apply 0).norm.pow (2 * k)).mul (Complex.continuous_re.comp
      ((continuous_apply 0).mul (Complex.continuous_conj.comp (continuous_apply y))))
  have hpt : ∀ ψ : PeriodicBox d L → ℂ, |‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re| ≤
      ‖ψ 0‖ ^ (2 * (k + 1)) + ‖ψ y‖ ^ (2 * (k + 1)) := fun ψ ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, norm_conj])) (pow_nonneg (norm_nonneg _) _)).trans_eq
      (by rw [pow_succ']; ring) |>.trans
      (pow_succ_mul_le_add_pow (2 * k + 1) (norm_nonneg _) (norm_nonneg _))
  have hint_c : Integrable (fun ψ ↦ ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re) μL :=
    ((hint (2 * (k + 1)) 0).add (hint (2 * (k + 1)) y)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ψ ↦ by simpa [Real.norm_eq_abs] using hpt ψ)
  calc |∫ ψ, ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re ∂μL|
      ≤ ∫ ψ, |‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re| ∂μL := abs_integral_le_integral_abs
    _ ≤ ∫ ψ, (‖ψ 0‖ ^ (2 * (k + 1)) + ‖ψ y‖ ^ (2 * (k + 1))) ∂μL :=
        integral_mono hint_c.abs ((hint (2 * (k + 1)) 0).add (hint (2 * (k + 1)) y)) hpt
    _ = (∫ ψ, ‖ψ 0‖ ^ (2 * (k + 1)) ∂μL) + ∫ ψ, ‖ψ y‖ ^ (2 * (k + 1)) ∂μL :=
        integral_add (hint (2 * (k + 1)) 0) (hint (2 * (k + 1)) y)
    _ ≤ C2 + C2 := add_le_add (hC2 0) (hC2 y)
    _ = 2 * C2 := by ring

end Papers.arxiv_2303_06325
