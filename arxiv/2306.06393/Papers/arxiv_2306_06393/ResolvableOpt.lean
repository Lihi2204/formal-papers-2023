module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilberto Berardinelli, Ramoni Adeogun, "On
   the required radio resources for ultra-reliable communication in highly interfered
   scenarios", arXiv:2306.06393 (v1), https://arxiv.org/abs/2306.06393, DOI:
   https://doi.org/10.1109/LCOMM.2023.3265265. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06393.CollisionFreeOpt
public import Papers.arxiv_2306_06393.ResolvableCollision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimization for Single-Collision Resolution and Validation Benchmarks

This module formalizes Subsection IV-A (Theorem IV.2, Equations (18)–(20), and the reduction factor
comparison) and the analytical validation benchmarks of Section V of Gilberto Berardinelli and
Ramoni Adeogun, *On the required radio resources for ultra-reliable communication in highly
interfered scenarios* (`arXiv:2306.06393v1`), under standard Lean axioms.

## Source correspondence

* Equation (19) (`\label{eq:thirdproof}`, `main.tex:287-294`) -> `lambertDenominatorG`,
  `lambertDenominatorG_pos`, `continuousRequiredRU1Param`, `continuousRequiredRU1_eq_param`,
  `continuousRequiredRU1Param_le_iff`
* Unimodality and global maximizer of $g(z)$ (`main.tex:294`) -> `optimalZ1`, `optimalZ1_mem_Ioo`,
  `strictMonoOn_lambertDenominatorG_left`, `strictAntiOn_lambertDenominatorG_right`,
  `lambertDenominatorG_lt_optimalZ1`, `isMaxOn_lambertDenominatorG_optimalZ1`,
  `deriv_lambertDenominatorG_optimalZ1`, `not_convexOn_lambertDenominatorG`
* Optimal repetitions and Equation (20) (`\label{eq:thirdproof2}`, `main.tex:294-299`) ->
  `optimalRepetitions1`, `optimalRepetitions1_pos`, `continuousRequiredRU1_optimalRepetitions1`,
  `continuousRequiredRU1_optimalRepetitions1_lt`,
  `isMinOn_continuousRequiredRU1_optimalRepetitions1`, `optimalRepetitions1Decimal`
* Theorem IV.2, Equation (18), and reduction factor (`\label{eq:thirdproof0}`,
  `main.tex:274-305`) -> `minRequiredRU1Decimal`, `continuousRequiredRU1_at_repetitions`,
  `optimalZ1_approx`, `singleCollision_coefficients_at_optimalZ1`,
  `singleCollision_coefficients_at_z0`, `singleCollision_reduction_factor_bounds`,
  `poissonFailureProb1_ceil_continuousRequiredRU1_le`,
  `poissonFailureProb1_requiredRU1_gt_of_not_int`
* Section V analytical benchmark (`main.tex:307-336`) -> `section5_benchmark_validation`
-/

public section

namespace Papers.arxiv_2306_06393

open Filter Set

/-! ### Parameterization of Single-Collision Resource Dimensioning -/

/-- Denominator function $g(z) = \ln(1 + e z) (W_{-1}(z) + 1)$ appearing in the parameterized
single-collision resource formula. -/
noncomputable def lambertDenominatorG (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp 1 * z) * (Real.lambertWNeg z + 1)

theorem lambertDenominatorG_def (z : ℝ) :
    lambertDenominatorG z = Real.log (1 + Real.exp 1 * z) * (Real.lambertWNeg z + 1) := by
  rfl

/-- For $z \in (-e^{-1}, 0)$, $g(z) = \ln(1 + e z) (W_{-1}(z) + 1)$ is strictly positive. -/
theorem lambertDenominatorG_pos {z : ℝ} (hz : z ∈ Ioo (-Real.exp (-1)) 0) :
    0 < lambertDenominatorG z := by
  rw [lambertDenominatorG_def]
  have h1 : 0 < 1 + Real.exp 1 * z := by
    have hmul : -1 < Real.exp 1 * z := by
      have h := mul_lt_mul_of_pos_left hz.1 (Real.exp_pos 1)
      rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      exact h
    linarith
  have h2 : 1 + Real.exp 1 * z < 1 := by
    linarith [mul_neg_of_pos_of_neg (Real.exp_pos 1) hz.2]
  have hlog : Real.log (1 + Real.exp 1 * z) < 0 := Real.log_neg h1 h2
  have hw : Real.lambertWNeg z + 1 < 0 := by linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]
  exact mul_pos_of_neg_of_neg hlog hw

/-- Parameterized continuous required resource units $-d \ln(P_f^{(\mathrm{T})}) / g(z)$. -/
noncomputable def continuousRequiredRU1Param (pf d z : ℝ) : ℝ :=
  -d * Real.log pf / lambertDenominatorG z

theorem continuousRequiredRU1Param_def (pf d z : ℝ) :
    continuousRequiredRU1Param pf d z = -d * Real.log pf / lambertDenominatorG z := by
  rfl

/-- Substituting $z = ((P_f^{(\mathrm{T})})^{1/n} - 1) / e$ yields
$n = \ln(P_f^{(\mathrm{T})}) / \ln(1 + e z)$ and expresses `continuousRequiredRU1 pf n d` as
`continuousRequiredRU1Param pf d z`. -/
theorem continuousRequiredRU1_eq_param {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) :
    let z := (pf ^ (1 / n) - 1) / Real.exp 1;
    n = Real.log pf / Real.log (1 + Real.exp 1 * z) ∧
      continuousRequiredRU1 pf n d = continuousRequiredRU1Param pf d z := by
  intro z
  have harg : 1 + Real.exp 1 * z = pf ^ (1 / n) := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
    ring
  have hlog_eq : Real.log (1 + Real.exp 1 * z) = Real.log pf / n := by
    rw [harg, Real.log_rpow hpf0, one_div, inv_mul_eq_div]
  have hlogpf_ne : Real.log pf ≠ 0 := (Real.log_neg hpf0 hpf1).ne
  have hlog_ne : Real.log (1 + Real.exp 1 * z) ≠ 0 := by
    rw [hlog_eq]
    exact div_ne_zero hlogpf_ne hn.ne'
  have hn_eq : n = Real.log pf / Real.log (1 + Real.exp 1 * z) := by
    rw [hlog_eq, div_div_cancel₀ hlogpf_ne]
  refine ⟨hn_eq, ?_⟩
  rw [continuousRequiredRU1_def, continuousRequiredRU1Param_def, lambertDenominatorG_def]
  have hz := arg_lambertWNeg_mem_Ioo hpf0 hpf1 hn
  have hw_ne : Real.lambertWNeg z + 1 ≠ 0 := by
    linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]
  change -(n * d / (Real.lambertWNeg z + 1)) =
    -d * Real.log pf / (Real.log (1 + Real.exp 1 * z) * (Real.lambertWNeg z + 1))
  rw [hlog_eq]
  field_simp [hn.ne', hw_ne, hlogpf_ne]

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$ and $d > 0$, minimizing `continuousRequiredRU1Param` over
$z \in (-e^{-1}, 0)$ is equivalent to maximizing `lambertDenominatorG`. -/
theorem continuousRequiredRU1Param_le_iff {pf d z₁ z₂ : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 0 < d)
    (hz₁ : z₁ ∈ Ioo (-Real.exp (-1)) 0) (hz₂ : z₂ ∈ Ioo (-Real.exp (-1)) 0) :
    continuousRequiredRU1Param pf d z₁ ≤ continuousRequiredRU1Param pf d z₂ ↔
      lambertDenominatorG z₂ ≤ lambertDenominatorG z₁ := by
  rw [continuousRequiredRU1Param_def, continuousRequiredRU1Param_def]
  have hnum : 0 < -d * Real.log pf :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd) (Real.log_neg hpf0 hpf1)
  have hg₁ : 0 < lambertDenominatorG z₁ := lambertDenominatorG_pos hz₁
  have hg₂ : 0 < lambertDenominatorG z₂ := lambertDenominatorG_pos hz₂
  rw [div_le_div_iff₀ hg₁ hg₂]
  constructor <;> intro h <;> nlinarith

/-! ### Reparameterization, Certified Bounds, and Unimodality of $g(z)$ -/

private lemma exp_bound_7 {x : ℝ} (hx : |x| ≤ 1) :
    let p := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720
    let e := |x| ^ 7 * (8 / (5040 * 7))
    p - e ≤ Real.exp x ∧ Real.exp x ≤ p + e := by
  have hb := Real.exp_bound hx (n := 7) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have herr : |x| ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) =
      |x| ^ 7 * (8 / (5040 * 7)) := by
    norm_num [Nat.factorial]
  rw [herr, abs_sub_le_iff] at hb
  exact ⟨by linarith, by linarith⟩

private lemma exp_pow_bounds {x lo hi : ℝ} {k : ℕ} (hk : 0 < k)
    (hx : |x / (k : ℝ)| ≤ 1) (hlo0 : 0 ≤ lo)
    (hlo : lo ≤ (1 + x / (k : ℝ) + (x / (k : ℝ)) ^ 2 / 2 + (x / (k : ℝ)) ^ 3 / 6 +
        (x / (k : ℝ)) ^ 4 / 24 + (x / (k : ℝ)) ^ 5 / 120 + (x / (k : ℝ)) ^ 6 / 720) -
        |x / (k : ℝ)| ^ 7 * (8 / (5040 * 7)))
    (hhi : (1 + x / (k : ℝ) + (x / (k : ℝ)) ^ 2 / 2 + (x / (k : ℝ)) ^ 3 / 6 +
        (x / (k : ℝ)) ^ 4 / 24 + (x / (k : ℝ)) ^ 5 / 120 + (x / (k : ℝ)) ^ 6 / 720) +
        |x / (k : ℝ)| ^ 7 * (8 / (5040 * 7)) ≤ hi) :
    lo ^ k ≤ Real.exp x ∧ Real.exp x ≤ hi ^ k := by
  have hb := exp_bound_7 hx
  have h1 : lo ≤ Real.exp (x / (k : ℝ)) := le_trans hlo hb.1
  have h2 : Real.exp (x / (k : ℝ)) ≤ hi := le_trans hb.2 hhi
  have heq : Real.exp x = (Real.exp (x / (k : ℝ))) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk']
  rw [heq]
  exact ⟨pow_le_pow_left₀ hlo0 h1 k, pow_le_pow_left₀ (Real.exp_pos _).le h2 k⟩

private noncomputable def zOfLam (lam : ℝ) : ℝ :=
  -(1 + lam) * Real.exp (-(1 + lam))

private noncomputable def lamOfZ (z : ℝ) : ℝ :=
  -(Real.lambertWNeg z + 1)

private noncomputable def H (lam : ℝ) : ℝ :=
  -lam * Real.log (1 - (1 + lam) * Real.exp (-lam))

private noncomputable def H' (lam : ℝ) : ℝ :=
  -Real.log (1 - (1 + lam) * Real.exp (-lam)) -
    lam ^ 2 * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam))

private lemma one_sub_s_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < 1 - (1 + lam) * Real.exp (-lam) := by
  have h2 : 1 + lam + lam ^ 2 / 2 ≤ Real.exp lam := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hlam.le 3
  have hlt : 1 + lam < Real.exp lam := by nlinarith [sq_pos_of_pos hlam]
  have hdiv : (1 + lam) * Real.exp (-lam) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos lam)]
    exact hlt
  linarith

private lemma zOfLam_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    zOfLam lam ∈ Ioo (-Real.exp (-1)) 0 := by
  dsimp only [zOfLam]
  have h1s : 0 < 1 - (1 + lam) * Real.exp (-lam) := one_sub_s_pos hlam
  have hmul : (1 + lam) * Real.exp (-(1 + lam)) = (1 + lam) * Real.exp (-lam) * Real.exp (-1) := by
    rw [neg_add, Real.exp_add]
    ring
  refine ⟨?_, ?_⟩
  · have hlt : (1 + lam) * Real.exp (-(1 + lam)) < Real.exp (-1) := by
      rw [hmul]
      nlinarith [Real.exp_pos (-1)]
    linarith
  · exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

private lemma zOfLam_eq_neg_div_exp (lam : ℝ) :
    zOfLam lam = -((1 + lam) * Real.exp (-lam)) / Real.exp 1 := by
  dsimp only [zOfLam]
  rw [neg_add, Real.exp_add, Real.exp_neg]
  ring

private lemma one_add_exp_mul_zOfLam (lam : ℝ) :
    1 + Real.exp 1 * zOfLam lam = 1 - (1 + lam) * Real.exp (-lam) := by
  rw [zOfLam_eq_neg_div_exp, mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  ring

private lemma lamOfZ_zOfLam {lam : ℝ} (hlam : 0 < lam) : lamOfZ (zOfLam lam) = lam := by
  dsimp only [lamOfZ, zOfLam]
  have hw : Real.lambertWNeg (-(1 + lam) * Real.exp (-(1 + lam))) = -(1 + lam) :=
    Real.lambertWNeg_mul_exp_self (by linarith)
  rw [hw]
  ring

private lemma zOfLam_lamOfZ {z : ℝ} (hz : z ∈ Ioo (-Real.exp (-1)) 0) :
    zOfLam (lamOfZ z) = z := by
  dsimp only [zOfLam, lamOfZ]
  have harg : -(1 + -(Real.lambertWNeg z + 1)) = Real.lambertWNeg z := by ring
  rw [harg]
  exact Real.lambertWNeg_mul_exp hz.1.le hz.2

private lemma lamOfZ_pos {z : ℝ} (hz : z ∈ Ioo (-Real.exp (-1)) 0) : 0 < lamOfZ z := by
  dsimp only [lamOfZ]
  linarith [Real.lambertWNeg_lt_neg_one hz.1 hz.2]

private lemma strictMonoOn_zOfLam : StrictMonoOn zOfLam (Ioi 0) := by
  have hderiv : ∀ x : ℝ, HasDerivAt zOfLam (x * Real.exp (-(1 + x))) x := fun x ↦ by
    change HasDerivAt (fun t : ℝ ↦ -(1 + t) * Real.exp (-(1 + t))) (x * Real.exp (-(1 + x))) x
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + t)) (-1) x :=
      ((hasDerivAt_id x).const_add 1).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 + t))) (-Real.exp (-(1 + x))) x :=
      h1.exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  exact strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ioi, mem_Ioi] at hx
      rw [(hderiv x).deriv]
      exact mul_pos hx (Real.exp_pos _)

private lemma strictMonoOn_lamOfZ : StrictMonoOn lamOfZ (Ioo (-Real.exp (-1)) 0) := by
  intro x hx y hy hxy
  dsimp only [lamOfZ]
  have h := Real.lambertWNeg_strictAntiOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  linarith

private lemma lambertDenominatorG_zOfLam {lam : ℝ} (hlam : 0 < lam) :
    lambertDenominatorG (zOfLam lam) = H lam := by
  rw [lambertDenominatorG_def, one_add_exp_mul_zOfLam]
  have hw : Real.lambertWNeg (zOfLam lam) = -(1 + lam) :=
    Real.lambertWNeg_mul_exp_self (by linarith)
  rw [hw]
  dsimp only [H]
  ring

private lemma hasDerivAt_H {lam : ℝ} (hlam : 0 < lam) : HasDerivAt H (H' lam) lam := by
  have h1s : 0 < 1 - (1 + lam) * Real.exp (-lam) := one_sub_s_pos hlam
  have hs : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t) * Real.exp (-t)) (lam * Real.exp (-lam)) lam := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (-lam * Real.exp (-lam)) lam :=
      (((hasDerivAt_id lam).const_add 1).mul (hasDerivAt_neg lam).exp).congr_deriv
        (by dsimp [id]; ring)
    exact (h1.const_sub 1).congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - (1 + t) * Real.exp (-t)))
      (lam * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam))) lam :=
    hs.log h1s.ne'
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) lam := (hasDerivAt_id lam).neg
  refine (hneg.mul hlog).congr_deriv ?_
  dsimp only [H']
  ring

private lemma hasDerivAt_H' {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt H'
      (lam * Real.exp (-lam) * ((lam - 3) + (2 * lam + 3) * Real.exp (-lam)) /
        (1 - (1 + lam) * Real.exp (-lam)) ^ 2) lam := by
  have h1s : 0 < 1 - (1 + lam) * Real.exp (-lam) := one_sub_s_pos hlam
  have hs : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t) * Real.exp (-t)) (lam * Real.exp (-lam)) lam := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (-lam * Real.exp (-lam)) lam :=
      (((hasDerivAt_id lam).const_add 1).mul (hasDerivAt_neg lam).exp).congr_deriv
        (by dsimp [id]; ring)
    exact (h1.const_sub 1).congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - (1 + t) * Real.exp (-t)))
      (-(lam * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)))) lam :=
    (hs.log h1s.ne').neg
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.exp (-t))
      ((2 * lam - lam ^ 2) * Real.exp (-lam)) lam := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * lam) lam := by
      simpa using (hasDerivAt_pow 2 lam)
    exact (hp.mul (hasDerivAt_neg lam).exp).congr_deriv (by ring)
  have hquot := hnum.div hs h1s.ne'
  refine (hlog.sub hquot).congr_deriv ?_
  field_simp [h1s.ne']
  ring

private lemma H''_neg_on_Ioc {lam : ℝ} (h0 : 0 < lam) (h2 : lam ≤ 2) :
    lam * Real.exp (-lam) * ((lam - 3) + (2 * lam + 3) * Real.exp (-lam)) /
      (1 - (1 + lam) * Real.exp (-lam)) ^ 2 < 0 := by
  have h1s : 0 < 1 - (1 + lam) * Real.exp (-lam) := one_sub_s_pos h0
  have hexp6 : 1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24 + lam ^ 5 / 120 ≤
      Real.exp lam := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg h0.le 6
  have hpoly : 0 < 60 - 5 * lam ^ 2 - 2 * lam ^ 3 - lam ^ 4 := by
    have hsq : lam ^ 2 ≤ 4 := by nlinarith
    have hcu : lam ^ 3 ≤ 8 := by nlinarith
    have hqu : lam ^ 4 ≤ 16 := by nlinarith
    linarith
  have hmul_pos : 0 < (3 - lam) * Real.exp lam - (2 * lam + 3) := by
    have h1 : (3 - lam) * (1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24 + lam ^ 5 / 120) -
        (2 * lam + 3) = lam ^ 2 / 120 * (60 - 5 * lam ^ 2 - 2 * lam ^ 3 - lam ^ 4) := by ring
    have h2' : (3 - lam) * (1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24 + lam ^ 5 / 120) ≤
        (3 - lam) * Real.exp lam :=
      mul_le_mul_of_nonneg_left hexp6 (by linarith)
    nlinarith [sq_pos_of_pos h0]
  have hfac : (lam - 3) + (2 * lam + 3) * Real.exp (-lam) < 0 := by
    have hmul := mul_pos hmul_pos (Real.exp_pos (-lam))
    have hcancel : Real.exp lam * Real.exp (-lam) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos h0 (Real.exp_pos _)) hfac) (sq_pos_of_pos h1s)

private lemma strictAntiOn_H'_Ioc : StrictAntiOn H' (Ioc 0 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 2) ?_ ?_
  · intro x hx
    exact (hasDerivAt_H' hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_H' hx.1).deriv]
    exact H''_neg_on_Ioc hx.1 hx.2.le

private lemma H'_neg_of_two_le {lam : ℝ} (hlam : 2 ≤ lam) : H' lam < 0 := by
  have h0 : 0 < lam := by linarith
  have h1s : 0 < 1 - (1 + lam) * Real.exp (-lam) := one_sub_s_pos h0
  have hlog : -Real.log (1 - (1 + lam) * Real.exp (-lam)) ≤
      (1 + lam) * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s)
    rw [Real.log_inv] at h1
    have heq : (1 - (1 + lam) * Real.exp (-lam))⁻¹ - 1 =
        (1 + lam) * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)) := by
      field_simp [h1s.ne']
      ring
    linarith
  have hquad : (1 + lam - lam ^ 2) * Real.exp (-lam) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos (-lam))
  have hsub : (1 + lam) * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)) -
      lam ^ 2 * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)) =
      (1 + lam - lam ^ 2) * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)) := by
    ring
  dsimp only [H']
  have hlt : (1 + lam - lam ^ 2) * Real.exp (-lam) / (1 - (1 + lam) * Real.exp (-lam)) < 0 :=
    div_neg_of_neg_of_pos hquad h1s
  linarith

private lemma exp_neg_0932_bounds :
    (0.393765 : ℝ) < Real.exp (-0.932) ∧ Real.exp (-0.932) < 0.393768 := by
  have hb := exp_pow_bounds (x := (-0.932 : ℝ)) (lo := 0.627507) (hi := 0.6275093) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) hb.1, lt_of_le_of_lt hb.2 (by norm_num)⟩

private lemma exp_neg_0933_bounds :
    (0.393371 : ℝ) < Real.exp (-0.933) ∧ Real.exp (-0.933) < 0.393375 := by
  have hb := exp_pow_bounds (x := (-0.933 : ℝ)) (lo := 0.6271933) (hi := 0.6271957) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) hb.1, lt_of_le_of_lt hb.2 (by norm_num)⟩

private lemma log_one_sub_s_0932_bounds :
    (-1.4304 : ℝ) < Real.log (1 - (1 + 0.932) * Real.exp (-0.932)) ∧
      Real.log (1 - (1 + 0.932) * Real.exp (-0.932)) < -1.4302 := by
  have he := exp_neg_0932_bounds
  have hu_pos : 0 < 1 - (1 + (0.932 : ℝ)) * Real.exp (-0.932) := by linarith
  have hlo := exp_pow_bounds (x := (-1.4304 : ℝ)) (lo := 0.62076) (hi := 0.62077) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhi := exp_pow_bounds (x := (-1.4302 : ℝ)) (lo := 0.620807) (hi := 0.62082) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hu_pos]
    have h1 : Real.exp (-1.4304) ≤ (0.62077 : ℝ) ^ 3 := hlo.2
    linarith [show (0.62077 : ℝ) ^ 3 < 0.23922 by norm_num]
  · rw [Real.log_lt_iff_lt_exp hu_pos]
    have h2 : (0.620807 : ℝ) ^ 3 ≤ Real.exp (-1.4302) := hhi.1
    linarith [show (0.23925 : ℝ) < (0.620807 : ℝ) ^ 3 by norm_num]

private lemma log_one_sub_s_0933_bounds :
    (-1.4289 : ℝ) < Real.log (1 - (1 + 0.933) * Real.exp (-0.933)) ∧
      Real.log (1 - (1 + 0.933) * Real.exp (-0.933)) < -1.4287 := by
  have he := exp_neg_0933_bounds
  have hu_pos : 0 < 1 - (1 + (0.933 : ℝ)) * Real.exp (-0.933) := by linarith
  have hlo := exp_pow_bounds (x := (-1.4289 : ℝ)) (lo := 0.62107) (hi := 0.62108) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhi := exp_pow_bounds (x := (-1.4287 : ℝ)) (lo := 0.621116) (hi := 0.62113) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hu_pos]
    have h1 : Real.exp (-1.4289) ≤ (0.62108 : ℝ) ^ 3 := hlo.2
    linarith [show (0.62108 : ℝ) ^ 3 < 0.23958 by norm_num]
  · rw [Real.log_lt_iff_lt_exp hu_pos]
    have h2 : (0.621116 : ℝ) ^ 3 ≤ Real.exp (-1.4287) := hhi.1
    linarith [show (0.239615 : ℝ) < (0.621116 : ℝ) ^ 3 by norm_num]

private lemma H'_0932_bounds : 0 < H' 0.932 ∧ H' 0.932 < 0.001 := by
  have he := exp_neg_0932_bounds
  have hl := log_one_sub_s_0932_bounds
  have hu_pos : 0 < 1 - (1 + (0.932 : ℝ)) * Real.exp (-0.932) := by linarith
  have hratio_hi : (0.932 : ℝ) ^ 2 * Real.exp (-0.932) /
      (1 - (1 + 0.932) * Real.exp (-0.932)) < 1.4297 := by
    rw [div_lt_iff₀ hu_pos]
    nlinarith
  have hratio_lo : (1.4296 : ℝ) < (0.932 : ℝ) ^ 2 * Real.exp (-0.932) /
      (1 - (1 + 0.932) * Real.exp (-0.932)) := by
    rw [lt_div_iff₀ hu_pos]
    nlinarith
  dsimp only [H']
  exact ⟨by linarith, by linarith⟩

private lemma H'_0933_neg : H' 0.933 < 0 := by
  have he := exp_neg_0933_bounds
  have hl := log_one_sub_s_0933_bounds
  have hu_pos : 0 < 1 - (1 + (0.933 : ℝ)) * Real.exp (-0.933) := by linarith
  have hratio_lo : (1.4290 : ℝ) < (0.933 : ℝ) ^ 2 * Real.exp (-0.933) /
      (1 - (1 + 0.933) * Real.exp (-0.933)) := by
    rw [lt_div_iff₀ hu_pos]
    nlinarith
  dsimp only [H']
  linarith

private lemma existsUnique_optimalLam1 :
    ∃! lam : ℝ, lam ∈ Ioo (0.932 : ℝ) 0.933 ∧ H' lam = 0 := by
  have hcont : ContinuousOn H' (Icc (0.932 : ℝ) 0.933) := fun x hx ↦
    (hasDerivAt_H' (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0.932 : ℝ) ≤ 0.933) hcont
      ⟨H'_0933_neg.le, H'_0932_bounds.1.le⟩
  have hlam_ioo : lam ∈ Ioo (0.932 : ℝ) 0.933 :=
    ⟨lt_of_le_of_ne hlam_mem.1 fun h ↦ by rw [← h] at hlam_eq; linarith [H'_0932_bounds.1],
      lt_of_le_of_ne hlam_mem.2 fun h ↦ by rw [h] at hlam_eq; linarith [H'_0933_neg]⟩
  refine ⟨lam, ⟨hlam_ioo, hlam_eq⟩, fun y ⟨hy_ioo, hy_eq⟩ ↦ ?_⟩
  exact strictAntiOn_H'_Ioc.injOn
    ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩
    ⟨by linarith [hlam_ioo.1], by linarith [hlam_ioo.2]⟩
    (hy_eq.trans hlam_eq.symm)

private noncomputable def optimalLam1 : ℝ :=
  Classical.choose existsUnique_optimalLam1.exists

private lemma optimalLam1_spec :
    optimalLam1 ∈ Ioo (0.932 : ℝ) 0.933 ∧ H' optimalLam1 = 0 :=
  Classical.choose_spec existsUnique_optimalLam1.exists

private lemma optimalLam1_pos : 0 < optimalLam1 := by
  linarith [optimalLam1_spec.1.1]

private lemma H'_pos_of_lt_optimalLam1 {lam : ℝ} (h0 : 0 < lam) (hlt : lam < optimalLam1) :
    0 < H' lam := by
  have hmem1 : lam ∈ Ioc (0 : ℝ) 2 := ⟨h0, by linarith [optimalLam1_spec.1.2]⟩
  have hmem2 : optimalLam1 ∈ Ioc (0 : ℝ) 2 :=
    ⟨optimalLam1_pos, by linarith [optimalLam1_spec.1.2]⟩
  linarith [strictAntiOn_H'_Ioc hmem1 hmem2 hlt, optimalLam1_spec.2]

private lemma H'_neg_of_optimalLam1_lt {lam : ℝ} (hlt : optimalLam1 < lam) : H' lam < 0 := by
  by_cases h2 : lam ≤ 2
  · have hmem1 : optimalLam1 ∈ Ioc (0 : ℝ) 2 :=
      ⟨optimalLam1_pos, by linarith [optimalLam1_spec.1.2]⟩
    have hmem2 : lam ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans optimalLam1_pos hlt, h2⟩
    linarith [strictAntiOn_H'_Ioc hmem1 hmem2 hlt, optimalLam1_spec.2]
  · exact H'_neg_of_two_le (le_of_not_ge h2)

private lemma strictMonoOn_H_left : StrictMonoOn H (Ioc 0 optimalLam1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 optimalLam1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_H hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_H hx.1).deriv]
    exact H'_pos_of_lt_optimalLam1 hx.1 hx.2

private lemma strictAntiOn_H_right : StrictAntiOn H (Ici optimalLam1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici optimalLam1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_H (lt_of_lt_of_le optimalLam1_pos hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_H (lt_trans optimalLam1_pos hx)).deriv]
    exact H'_neg_of_optimalLam1_lt hx

/-- Unique global maximizer $z^* \in (-e^{-1}, 0)$ of `lambertDenominatorG`. -/
noncomputable def optimalZ1 : ℝ :=
  -(1 + optimalLam1) * Real.exp (-(1 + optimalLam1))

/-- The global maximizer `optimalZ1` lies in $(-e^{-1}, 0)$. -/
theorem optimalZ1_mem_Ioo : optimalZ1 ∈ Ioo (-Real.exp (-1)) 0 :=
  zOfLam_mem_Ioo optimalLam1_pos

/-- `lambertDenominatorG` is strictly increasing on $(-e^{-1}, z^*]$. -/
theorem strictMonoOn_lambertDenominatorG_left :
    StrictMonoOn lambertDenominatorG (Ioc (-Real.exp (-1)) optimalZ1) := by
  intro x hx y hy hxy
  have hx_ioo : x ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨hx.1, lt_of_le_of_lt hx.2 optimalZ1_mem_Ioo.2⟩
  have hy_ioo : y ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨hy.1, lt_of_le_of_lt hy.2 optimalZ1_mem_Ioo.2⟩
  have hlam_opt : lamOfZ optimalZ1 = optimalLam1 := lamOfZ_zOfLam optimalLam1_pos
  have hlx : lamOfZ x ∈ Ioc 0 optimalLam1 :=
    ⟨lamOfZ_pos hx_ioo, hlam_opt ▸ strictMonoOn_lamOfZ.monotoneOn hx_ioo optimalZ1_mem_Ioo hx.2⟩
  have hly : lamOfZ y ∈ Ioc 0 optimalLam1 :=
    ⟨lamOfZ_pos hy_ioo, hlam_opt ▸ strictMonoOn_lamOfZ.monotoneOn hy_ioo optimalZ1_mem_Ioo hy.2⟩
  have hlt := strictMonoOn_H_left hlx hly (strictMonoOn_lamOfZ hx_ioo hy_ioo hxy)
  rwa [← lambertDenominatorG_zOfLam (lamOfZ_pos hx_ioo), zOfLam_lamOfZ hx_ioo,
    ← lambertDenominatorG_zOfLam (lamOfZ_pos hy_ioo), zOfLam_lamOfZ hy_ioo] at hlt

/-- `lambertDenominatorG` is strictly decreasing on $[z^*, 0)$. -/
theorem strictAntiOn_lambertDenominatorG_right :
    StrictAntiOn lambertDenominatorG (Ico optimalZ1 0) := by
  intro x hx y hy hxy
  have hx_ioo : x ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨lt_of_lt_of_le optimalZ1_mem_Ioo.1 hx.1, hx.2⟩
  have hy_ioo : y ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨lt_of_lt_of_le optimalZ1_mem_Ioo.1 hy.1, hy.2⟩
  have hlam_opt : lamOfZ optimalZ1 = optimalLam1 := lamOfZ_zOfLam optimalLam1_pos
  have hlx : lamOfZ x ∈ Ici optimalLam1 :=
    hlam_opt ▸ strictMonoOn_lamOfZ.monotoneOn optimalZ1_mem_Ioo hx_ioo hx.1
  have hly : lamOfZ y ∈ Ici optimalLam1 :=
    hlam_opt ▸ strictMonoOn_lamOfZ.monotoneOn optimalZ1_mem_Ioo hy_ioo hy.1
  have hlt := strictAntiOn_H_right hlx hly (strictMonoOn_lamOfZ hx_ioo hy_ioo hxy)
  rwa [← lambertDenominatorG_zOfLam (lamOfZ_pos hx_ioo), zOfLam_lamOfZ hx_ioo,
    ← lambertDenominatorG_zOfLam (lamOfZ_pos hy_ioo), zOfLam_lamOfZ hy_ioo] at hlt

/-- For every $z \in (-e^{-1}, 0)$ with $z \ne z^*$, `lambertDenominatorG z` is strictly less than
`lambertDenominatorG optimalZ1`. -/
theorem lambertDenominatorG_lt_optimalZ1 {z : ℝ} (hz : z ∈ Ioo (-Real.exp (-1)) 0)
    (hne : z ≠ optimalZ1) : lambertDenominatorG z < lambertDenominatorG optimalZ1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_lambertDenominatorG_left ⟨hz.1, hlt.le⟩
      ⟨optimalZ1_mem_Ioo.1, le_rfl⟩ hlt
  · exact strictAntiOn_lambertDenominatorG_right ⟨le_rfl, optimalZ1_mem_Ioo.2⟩
      ⟨hgt.le, hz.2⟩ hgt

/-- `optimalZ1` is the global maximizer of `lambertDenominatorG` on $(-e^{-1}, 0)$. -/
theorem isMaxOn_lambertDenominatorG_optimalZ1 :
    IsMaxOn lambertDenominatorG (Ioo (-Real.exp (-1)) 0) optimalZ1 := by
  intro z hz
  by_cases h : z = optimalZ1
  · subst h; exact le_rfl
  · exact (lambertDenominatorG_lt_optimalZ1 hz h).le

/-- The derivative of `lambertDenominatorG` vanishes at `optimalZ1`. -/
theorem deriv_lambertDenominatorG_optimalZ1 : deriv lambertDenominatorG optimalZ1 = 0 :=
  (isMaxOn_lambertDenominatorG_optimalZ1.isLocalMax
    (isOpen_Ioo.mem_nhds optimalZ1_mem_Ioo)).deriv_eq_zero

/-! ### Non-Convexity of $g(z)$ and Exact Global Minimization over $n > 0$ -/

/-- Certified approximation $|z^* - (-0.2798)| < 10^{-4}$ for the unique global maximizer
`optimalZ1`. -/
theorem optimalZ1_approx : |optimalZ1 - (-0.2798)| < 1 / 10 ^ 4 := by
  have he1_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h932 := exp_neg_0932_bounds
  have h933 := exp_neg_0933_bounds
  have hz_lo : (-0.2799 : ℝ) < zOfLam 0.932 := by
    rw [zOfLam_eq_neg_div_exp, lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith
  have hz_hi : zOfLam 0.933 < (-0.2797 : ℝ) := by
    rw [zOfLam_eq_neg_div_exp, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith
  have h1 : zOfLam 0.932 < optimalZ1 :=
    strictMonoOn_zOfLam (by norm_num) optimalLam1_pos optimalLam1_spec.1.1
  have h2 : optimalZ1 < zOfLam 0.933 :=
    strictMonoOn_zOfLam optimalLam1_pos (by norm_num) optimalLam1_spec.1.2
  rw [abs_lt]
  constructor <;> linarith

/-- Disproof of convexity of $g(z)$ on $(-e^{-1}, 0)$: `lambertDenominatorG` has a strict interior
maximum at `optimalZ1`, violating Jensen's inequality on a symmetric neighborhood. -/
theorem not_convexOn_lambertDenominatorG :
    ¬ ConvexOn ℝ (Ioo (-Real.exp (-1)) 0) lambertDenominatorG := by
  intro hconv
  have happ := abs_lt.mp optimalZ1_approx
  have hexp_neg : -Real.exp (-1) < (-0.36 : ℝ) := by
    have he1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.exp_neg, neg_lt]
    have hinv : (0.36 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    linarith
  have hz₁ : optimalZ1 - 0.01 ∈ Ioo (-Real.exp (-1)) 0 := ⟨by linarith, by linarith⟩
  have hz₂ : optimalZ1 + 0.01 ∈ Ioo (-Real.exp (-1)) 0 := ⟨by linarith, by linarith⟩
  have hmid := hconv.2 hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • (optimalZ1 - 0.01) + (1 / 2 : ℝ) • (optimalZ1 + 0.01) = optimalZ1 := by
    simp only [smul_eq_mul]
    ring
  rw [heq] at hmid
  simp only [smul_eq_mul] at hmid
  have hlt1 := lambertDenominatorG_lt_optimalZ1 hz₁ (by linarith)
  have hlt2 := lambertDenominatorG_lt_optimalZ1 hz₂ (by linarith)
  linarith

/-- Exact optimal repetition count $n^* = \ln(P_f^{(\mathrm{T})}) / \ln(1 + e z^*)$ for single
resolvable collisions. -/
noncomputable def optimalRepetitions1 (pf : ℝ) : ℝ :=
  Real.log pf / Real.log (1 + Real.exp 1 * optimalZ1)

theorem optimalRepetitions1_def (pf : ℝ) :
    optimalRepetitions1 pf = Real.log pf / Real.log (1 + Real.exp 1 * optimalZ1) := by
  rfl

private lemma log_one_add_exp_optimalZ1_neg :
    Real.log (1 + Real.exp 1 * optimalZ1) < 0 := by
  have hz := optimalZ1_mem_Ioo
  have h1 : 0 < 1 + Real.exp 1 * optimalZ1 := by
    have h := mul_lt_mul_of_pos_left hz.1 (Real.exp_pos 1)
    rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have h2 : 1 + Real.exp 1 * optimalZ1 < 1 := by
    linarith [mul_neg_of_pos_of_neg (Real.exp_pos 1) hz.2]
  exact Real.log_neg h1 h2

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, `optimalRepetitions1 pf` is strictly positive. -/
theorem optimalRepetitions1_pos {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    0 < optimalRepetitions1 pf := by
  rw [optimalRepetitions1_def]
  exact div_pos_of_neg_of_neg (Real.log_neg hpf0 hpf1) log_one_add_exp_optimalZ1_neg

/-- Evaluating `continuousRequiredRU1` at `optimalRepetitions1 pf` yields
$-d \ln(P_f^{(\mathrm{T})}) / g(z^*)$. -/
theorem continuousRequiredRU1_optimalRepetitions1 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    continuousRequiredRU1 pf (optimalRepetitions1 pf) d =
      -d * Real.log pf / lambertDenominatorG optimalZ1 := by
  have hn_pos : 0 < optimalRepetitions1 pf := optimalRepetitions1_pos hpf0 hpf1
  have hz_eq : (pf ^ (1 / optimalRepetitions1 pf) - 1) / Real.exp 1 = optimalZ1 := by
    have hlog_ne : Real.log pf ≠ 0 := (Real.log_neg hpf0 hpf1).ne
    have h1pos : 0 < 1 + Real.exp 1 * optimalZ1 := by
      have h := mul_lt_mul_of_pos_left optimalZ1_mem_Ioo.1 (Real.exp_pos 1)
      rw [mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      linarith
    have hrpow : pf ^ (1 / optimalRepetitions1 pf) = 1 + Real.exp 1 * optimalZ1 := by
      rw [Real.rpow_def_of_pos hpf0, optimalRepetitions1_def, one_div_div,
        mul_div_cancel₀ _ hlog_ne, Real.exp_log h1pos]
    rw [hrpow, add_sub_cancel_left, mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
  have hparam := (continuousRequiredRU1_eq_param (d := d) hpf0 hpf1 hn_pos).2
  rw [hparam, hz_eq, continuousRequiredRU1Param_def]

/-- For $P_f^{(\mathrm{T})} \in (0, 1)$, $d > 0$, and any $n > 0$ with
$n \ne n^*$, `continuousRequiredRU1 pf n d` is strictly greater than its value at
`optimalRepetitions1 pf`. -/
theorem continuousRequiredRU1_optimalRepetitions1_lt {pf d n : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 0 < d) (hn : 0 < n)
    (hne : n ≠ optimalRepetitions1 pf) :
    continuousRequiredRU1 pf (optimalRepetitions1 pf) d < continuousRequiredRU1 pf n d := by
  have hparam := continuousRequiredRU1_eq_param (d := d) hpf0 hpf1 hn
  dsimp only at hparam
  set z := (pf ^ (1 / n) - 1) / Real.exp 1
  have hz : z ∈ Ioo (-Real.exp (-1)) 0 := arg_lambertWNeg_mem_Ioo hpf0 hpf1 hn
  have hz_ne : z ≠ optimalZ1 := by
    intro heq
    apply hne
    rw [hparam.1, heq, optimalRepetitions1_def]
  rw [continuousRequiredRU1_optimalRepetitions1 hpf0 hpf1, hparam.2, continuousRequiredRU1Param_def]
  have hnum : 0 < -d * Real.log pf :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd) (Real.log_neg hpf0 hpf1)
  exact div_lt_div_of_pos_left hnum (lambertDenominatorG_pos hz)
    (lambertDenominatorG_lt_optimalZ1 hz hz_ne)

/-- `optimalRepetitions1 pf` is the unique global minimizer of
`n ↦ continuousRequiredRU1 pf n d` on $(0, \infty)$. -/
theorem isMinOn_continuousRequiredRU1_optimalRepetitions1 {pf d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hd : 0 < d) :
    IsMinOn (fun n ↦ continuousRequiredRU1 pf n d) (Ioi 0) (optimalRepetitions1 pf) := by
  intro n hn
  by_cases h : n = optimalRepetitions1 pf
  · subst h; exact le_rfl
  · exact (continuousRequiredRU1_optimalRepetitions1_lt hpf0 hpf1 hd hn h).le

/-! ### Decimal Constants, Certified Bounds, Reduction Factor, and Ceiling-Sign Note -/

/-- Decimal approximation $n \approx -0.6995 \cdot \ln(P_f^{(\mathrm{T})})$ for the optimal
repetition count with single-collision resolution. -/
noncomputable def optimalRepetitions1Decimal (pf : ℝ) : ℝ :=
  -0.6995 * Real.log pf

theorem optimalRepetitions1Decimal_def (pf : ℝ) :
    optimalRepetitions1Decimal pf = -0.6995 * Real.log pf := by
  rfl

/-- Decimal approximation $N_{\mathrm{RU}}^{\min} \approx -\lceil 0.7502 \cdot d \cdot
\ln(P_f^{(\mathrm{T})}) \rceil$ for the minimum required resource units. -/
noncomputable def minRequiredRU1Decimal (pf d : ℝ) : ℤ :=
  -⌈(0.7502 : ℝ) * d * Real.log pf⌉

theorem minRequiredRU1Decimal_def (pf d : ℝ) :
    minRequiredRU1Decimal pf d = -⌈(0.7502 : ℝ) * d * Real.log pf⌉ := by
  rfl

/-- Substituting $n = -c \ln(P_f^{(\mathrm{T})})$ with $c > 0$ into `continuousRequiredRU1`
cancels $\ln(P_f^{(\mathrm{T})})$ inside the Lambert $W$ argument and yields a linear formula in
$d \ln(P_f^{(\mathrm{T})})$. -/
theorem continuousRequiredRU1_at_repetitions {pf d c : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hc : 0 < c) :
    let z := (Real.exp (-1 / c) - 1) / Real.exp 1;
    continuousRequiredRU1 pf (-c * Real.log pf) d =
      -(c / -(Real.lambertWNeg z + 1)) * d * Real.log pf := by
  intro z
  rw [continuousRequiredRU1_def]
  have hlog_ne : Real.log pf ≠ 0 := (Real.log_neg hpf0 hpf1).ne
  have hrpow : pf ^ (1 / (-c * Real.log pf)) = Real.exp (-1 / c) := by
    rw [Real.rpow_def_of_pos hpf0]
    congr 1
    field_simp [hc.ne', hlog_ne]
  rw [hrpow]
  change -(-c * Real.log pf * d / (Real.lambertWNeg z + 1)) =
    -(c / -(Real.lambertWNeg z + 1)) * d * Real.log pf
  rw [div_neg, neg_neg]
  ring

/-- Certified numerical bounds confirming the four-decimal coefficients $0.6995$ and $0.7502$ at
the exact global maximizer `optimalZ1`. -/
theorem singleCollision_coefficients_at_optimalZ1 :
    |-1 / Real.log (1 + Real.exp 1 * optimalZ1) - 0.6995| < 5 / 10 ^ 4 ∧
      |1 / lambertDenominatorG optimalZ1 - 0.7502| < 1 / 10 ^ 4 := by
  have hs_anti : StrictAntiOn (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (Ioi 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.exp (-x))
        (-t * Real.exp (-t)) t := fun t ↦
      (((hasDerivAt_id t).const_add 1).mul (hasDerivAt_neg t).exp).congr_deriv
        (by dsimp [id]; ring)
    exact strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioi, mem_Ioi] at hx
        rw [(hd x).deriv]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) (Real.exp_pos _)
  have h1s_lo : 1 - (1 + (0.932 : ℝ)) * Real.exp (-0.932) <
      1 + Real.exp 1 * optimalZ1 := by
    rw [show optimalZ1 = zOfLam optimalLam1 from rfl, one_add_exp_mul_zOfLam]
    linarith [hs_anti (by norm_num) optimalLam1_pos optimalLam1_spec.1.1]
  have h1s_hi : 1 + Real.exp 1 * optimalZ1 <
      1 - (1 + (0.933 : ℝ)) * Real.exp (-0.933) := by
    rw [show optimalZ1 = zOfLam optimalLam1 from rfl, one_add_exp_mul_zOfLam]
    linarith [hs_anti optimalLam1_pos (by norm_num) optimalLam1_spec.1.2]
  have hpos_0932 : 0 < 1 - (1 + (0.932 : ℝ)) * Real.exp (-0.932) :=
    one_sub_s_pos (by norm_num)
  have hpos_opt : 0 < 1 + Real.exp 1 * optimalZ1 := lt_trans hpos_0932 h1s_lo
  have hlog_lo : (-1.4304 : ℝ) < Real.log (1 + Real.exp 1 * optimalZ1) :=
    lt_trans log_one_sub_s_0932_bounds.1 (Real.log_lt_log hpos_0932 h1s_lo)
  have hlog_hi : Real.log (1 + Real.exp 1 * optimalZ1) < (-1.4287 : ℝ) :=
    lt_trans (Real.log_lt_log hpos_opt h1s_hi) log_one_sub_s_0933_bounds.2
  have hpart1 : |-1 / Real.log (1 + Real.exp 1 * optimalZ1) - 0.6995| < 5 / 10 ^ 4 := by
    have hneg : 0 < -Real.log (1 + Real.exp 1 * optimalZ1) := by linarith
    have heq : -1 / Real.log (1 + Real.exp 1 * optimalZ1) =
        1 / (-Real.log (1 + Real.exp 1 * optimalZ1)) := by ring
    rw [heq, abs_lt]
    constructor
    · have : (0.699 : ℝ) < 1 / (-Real.log (1 + Real.exp 1 * optimalZ1)) := by
        rw [lt_div_iff₀ hneg]; linarith
      linarith
    · have : 1 / (-Real.log (1 + Real.exp 1 * optimalZ1)) < (0.7 : ℝ) := by
        rw [div_lt_iff₀ hneg]; linarith
      linarith
  -- Bound H(optimalLam1) via MVT on [0.932, optimalLam1]
  have hH0932_lo : (1.3329 : ℝ) < H 0.932 := by
    dsimp only [H]
    linarith [log_one_sub_s_0932_bounds.2]
  have hH0932_hi : H 0.932 < (1.33314 : ℝ) := by
    dsimp only [H]
    linarith [log_one_sub_s_0932_bounds.1]
  have hHopt_lo : (1.3329 : ℝ) < H optimalLam1 :=
    lt_trans hH0932_lo
      (strictMonoOn_H_left ⟨by norm_num, optimalLam1_spec.1.1.le⟩
        ⟨optimalLam1_pos, le_rfl⟩ optimalLam1_spec.1.1)
  have hHopt_hi : H optimalLam1 < (1.33315 : ℝ) := by
    obtain ⟨c, hc, hderiv_eq⟩ := exists_hasDerivAt_eq_slope H H' optimalLam1_spec.1.1
      (fun x hx ↦ (hasDerivAt_H (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_H (by linarith [hx.1]))
    have hc_le : H' c < H' 0.932 :=
      strictAntiOn_H'_Ioc ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hc.1], by linarith [hc.2, optimalLam1_spec.1.2]⟩ hc.1
    have hdiff_pos : 0 < optimalLam1 - 0.932 := by linarith [optimalLam1_spec.1.1]
    have hdiff_lt : optimalLam1 - 0.932 < 0.001 := by linarith [optimalLam1_spec.1.2]
    have hslope : H optimalLam1 - H 0.932 = H' c * (optimalLam1 - 0.932) := by
      exact (eq_div_iff hdiff_pos.ne').mp hderiv_eq |>.symm
    have hprod : H' c * (optimalLam1 - 0.932) < 0.001 * 0.001 := by
      have hc_lt : H' c < 0.001 := lt_trans hc_le H'_0932_bounds.2
      have hc_pos : 0 < H' c := H'_pos_of_lt_optimalLam1 (by linarith [hc.1]) hc.2
      nlinarith
    linarith
  have hg_eq : lambertDenominatorG optimalZ1 = H optimalLam1 :=
    lambertDenominatorG_zOfLam optimalLam1_pos
  have hpart2 : |1 / lambertDenominatorG optimalZ1 - 0.7502| < 1 / 10 ^ 4 := by
    rw [hg_eq, abs_lt]
    have hHpos : 0 < H optimalLam1 := by linarith
    constructor
    · have : (0.7501 : ℝ) < 1 / H optimalLam1 := by rw [lt_div_iff₀ hHpos]; linarith
      linarith
    · have : 1 / H optimalLam1 < (0.7503 : ℝ) := by rw [div_lt_iff₀ hHpos]; linarith
      linarith
  exact ⟨hpart1, hpart2⟩

/-- Certified numerical bounds at the rounded point $z_0 = -0.2798$:
$z_0 \in (-e^{-1}, 0)$, $|-1 / \ln(1 + e z_0) - 0.6995| < 10^{-4}$, and
$|1 / g(z_0) - 0.7502| < 10^{-4}$. -/
theorem singleCollision_coefficients_at_z0 :
    (-0.2798 : ℝ) ∈ Ioo (-Real.exp (-1)) 0 ∧
      |-1 / Real.log (1 + Real.exp 1 * (-0.2798)) - 0.6995| < 1 / 10 ^ 4 ∧
      |1 / lambertDenominatorG (-0.2798) - 0.7502| < 1 / 10 ^ 4 := by
  have he1_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hz0_mem : (-0.2798 : ℝ) ∈ Ioo (-Real.exp (-1)) 0 := by
    refine ⟨?_, by norm_num⟩
    rw [Real.exp_neg, neg_lt]
    have hinv : (0.2798 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    linarith
  have h1ez0_pos : 0 < 1 + Real.exp 1 * (-0.2798 : ℝ) := by linarith
  have hexp_lo := exp_pow_bounds (x := (-1.42956 : ℝ)) (lo := 0.62094) (hi := 0.620943) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp_hi := exp_pow_bounds (x := (-1.42946 : ℝ)) (lo := 0.62096) (hi := 0.62097) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_lo : (-1.42956 : ℝ) < Real.log (1 + Real.exp 1 * (-0.2798)) := by
    rw [Real.lt_log_iff_exp_lt h1ez0_pos]
    have h1 : Real.exp (-1.42956) ≤ (0.620943 : ℝ) ^ 3 := hexp_lo.2
    linarith [show (0.620943 : ℝ) ^ 3 < 0.239423 by norm_num]
  have hlog_hi : Real.log (1 + Real.exp 1 * (-0.2798)) < (-1.42946 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp h1ez0_pos]
    have h2 : (0.62096 : ℝ) ^ 3 ≤ Real.exp (-1.42946) := hexp_hi.1
    linarith [show (0.23943 : ℝ) < (0.62096 : ℝ) ^ 3 by norm_num]
  have hpart1 : |-1 / Real.log (1 + Real.exp 1 * (-0.2798)) - 0.6995| < 1 / 10 ^ 4 := by
    have hneg : 0 < -Real.log (1 + Real.exp 1 * (-0.2798)) := by linarith
    have heq : -1 / Real.log (1 + Real.exp 1 * (-0.2798)) =
        1 / (-Real.log (1 + Real.exp 1 * (-0.2798))) := by ring
    rw [heq, abs_lt]
    constructor
    · have : (0.6994 : ℝ) < 1 / (-Real.log (1 + Real.exp 1 * (-0.2798))) := by
        rw [lt_div_iff₀ hneg]; linarith
      linarith
    · have : 1 / (-Real.log (1 + Real.exp 1 * (-0.2798))) < (0.6996 : ℝ) := by
        rw [div_lt_iff₀ hneg]; linarith
      linarith
  -- Bound W_{-1}(-0.2798) in (-1.93253, -1.93247)
  have hw1 := exp_pow_bounds (x := (-1.93253 : ℝ)) (lo := 0.616845) (hi := 0.6168507) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw2 := exp_pow_bounds (x := (-1.93247 : ℝ)) (lo := 0.616857) (hi := 0.616862) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hprod1 : (-0.2798 : ℝ) < (-1.93253) * Real.exp (-1.93253) := by
    have h1 := mul_le_mul_of_nonpos_left hw1.2 (by norm_num : (-1.93253 : ℝ) ≤ 0)
    exact lt_of_lt_of_le (by norm_num) h1
  have hprod2 : (-1.93247 : ℝ) * Real.exp (-1.93247) < (-0.2798 : ℝ) := by
    have h2 := mul_le_mul_of_nonpos_left hw2.1 (by norm_num : (-1.93247 : ℝ) ≤ 0)
    exact lt_of_le_of_lt h2 (by norm_num)
  have hW_lo : (-1.93253 : ℝ) < Real.lambertWNeg (-0.2798) := by
    have hm1 : (-1.93253 : ℝ) * Real.exp (-1.93253) ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)⟩
    have h := Real.lambertWNeg_strictAntiOn ⟨hz0_mem.1.le, hz0_mem.2⟩ hm1 hprod1
    rwa [Real.lambertWNeg_mul_exp_self (by norm_num)] at h
  have hW_hi : Real.lambertWNeg (-0.2798) < (-1.93247 : ℝ) := by
    have hm2 : (-1.93247 : ℝ) * Real.exp (-1.93247) ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)⟩
    have h := Real.lambertWNeg_strictAntiOn hm2 ⟨hz0_mem.1.le, hz0_mem.2⟩ hprod2
    rwa [Real.lambertWNeg_mul_exp_self (by norm_num)] at h
  have hpart2 : |1 / lambertDenominatorG (-0.2798) - 0.7502| < 1 / 10 ^ 4 := by
    have hg_eq : lambertDenominatorG (-0.2798) =
        (-Real.log (1 + Real.exp 1 * (-0.2798))) * (-(Real.lambertWNeg (-0.2798) + 1)) := by
      rw [lambertDenominatorG_def]; ring
    have hg_lo : (1.3329 : ℝ) < lambertDenominatorG (-0.2798) := by
      rw [hg_eq]; nlinarith
    have hg_hi : lambertDenominatorG (-0.2798) < (1.33315 : ℝ) := by
      rw [hg_eq]; nlinarith
    have hg_pos : 0 < lambertDenominatorG (-0.2798) := by linarith
    rw [abs_lt]
    constructor
    · have : (0.7501 : ℝ) < 1 / lambertDenominatorG (-0.2798) := by
        rw [lt_div_iff₀ hg_pos]; linarith
      linarith
    · have : 1 / lambertDenominatorG (-0.2798) < (0.7503 : ℝ) := by
        rw [div_lt_iff₀ hg_pos]; linarith
      linarith
  exact ⟨hz0_mem, hpart1, hpart2⟩

/-- Certified bounds confirming that single-collision resolution reduces the required radio
resources by a factor of $\approx 2.77$ relative to the collision-free baseline. -/
theorem singleCollision_reduction_factor_bounds :
    |(2.0814 : ℝ) / 0.7502 - 2.77| < 1 / 10 ^ 2 ∧
      |(1 / (Real.log 2) ^ 2) / 0.7502 - 2.77| < 1 / 10 ^ 2 ∧
      |(1 / (Real.log 2) ^ 2) / (1 / lambertDenominatorG optimalZ1) - 2.77| < 1 / 10 ^ 2 := by
  have hlog2 := inv_log_two_sq_bounds
  have hg := abs_lt.mp singleCollision_coefficients_at_optimalZ1.2
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_lt]
    constructor
    · have : (2.76 : ℝ) < (1 / (Real.log 2) ^ 2) / 0.7502 := by
        rw [lt_div_iff₀ (by norm_num)]; linarith
      linarith
    · have : (1 / (Real.log 2) ^ 2) / 0.7502 < (2.78 : ℝ) := by
        rw [div_lt_iff₀ (by norm_num)]; linarith
      linarith
  · have hpos : 0 < 1 / lambertDenominatorG optimalZ1 := by linarith
    rw [abs_lt]
    constructor
    · have : (2.76 : ℝ) < (1 / (Real.log 2) ^ 2) / (1 / lambertDenominatorG optimalZ1) := by
        rw [lt_div_iff₀ hpos]; nlinarith
      linarith
    · have : (1 / (Real.log 2) ^ 2) / (1 / lambertDenominatorG optimalZ1) < (2.78 : ℝ) := by
        rw [div_lt_iff₀ hpos]; nlinarith
      linarith

/-- Rounding `continuousRequiredRU1 pf n d` up via `⌈continuousRequiredRU1 pf n d⌉` guarantees
that the Poisson-limit failure probability is at most $P_f^{(\mathrm{T})}$. -/
theorem poissonFailureProb1_ceil_continuousRequiredRU1_le {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d) :
    poissonFailureProb1 (n * d / (⌈continuousRequiredRU1 pf n d⌉ : ℝ)) n ≤ pf := by
  have hcont_pos : 0 < continuousRequiredRU1 pf n d :=
    continuousRequiredRU1_pos hpf0 hpf1 hn hd
  have hceil_ge : continuousRequiredRU1 pf n d ≤ (⌈continuousRequiredRU1 pf n d⌉ : ℝ) :=
    Int.le_ceil _
  have hceil_pos : 0 < (⌈continuousRequiredRU1 pf n d⌉ : ℝ) := lt_of_lt_of_le hcont_pos hceil_ge
  have hlam_le : n * d / (⌈continuousRequiredRU1 pf n d⌉ : ℝ) ≤
      n * d / continuousRequiredRU1 pf n d :=
    div_le_div_of_nonneg_left (mul_pos hn hd).le hcont_pos hceil_ge
  have heq := (poissonFailureProb1_eq_iff_continuousRequiredRU1
    hpf0 hpf1 hn hd hcont_pos).mpr rfl
  exact le_trans ((strictMonoOn_poissonFailureProb1 hn).monotoneOn
    (div_pos (mul_pos hn hd) hceil_pos) (div_pos (mul_pos hn hd) hcont_pos) hlam_le) heq.le

/-- When `continuousRequiredRU1 pf n d` is not an integer and `requiredRU1 pf n d > 0`, pulling
the minus sign outside the ceiling evaluates to the floor and strictly violates the Poisson-limit
target failure probability $P_f^{(\mathrm{T})}$. -/
theorem poissonFailureProb1_requiredRU1_gt_of_not_int {pf n d : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) (hn : 0 < n) (hd : 0 < d)
    (hpos : 0 < (requiredRU1 pf n d : ℝ))
    (hnotint : ¬ ∃ k : ℤ, (k : ℝ) = continuousRequiredRU1 pf n d) :
    pf < poissonFailureProb1 (n * d / (requiredRU1 pf n d : ℝ)) n := by
  have hcont_pos : 0 < continuousRequiredRU1 pf n d :=
    continuousRequiredRU1_pos hpf0 hpf1 hn hd
  have hfloor_lt : (requiredRU1 pf n d : ℝ) < continuousRequiredRU1 pf n d := by
    rw [requiredRU1_eq_floor]
    exact lt_of_le_of_ne (Int.floor_le _) fun h ↦ hnotint ⟨⌊continuousRequiredRU1 pf n d⌋, h⟩
  have hlam_gt : n * d / continuousRequiredRU1 pf n d < n * d / (requiredRU1 pf n d : ℝ) :=
    div_lt_div_of_pos_left (mul_pos hn hd) hpos hfloor_lt
  have heq := (poissonFailureProb1_eq_iff_continuousRequiredRU1
    hpf0 hpf1 hn hd hcont_pos).mpr rfl
  exact lt_of_eq_of_lt heq.symm (strictMonoOn_poissonFailureProb1 hn
    (div_pos (mul_pos hn hd) hcont_pos) (div_pos (mul_pos hn hd) hpos) hlam_gt)

/-! ### Analytical Validation Benchmarks -/

private lemma log_ten_bounds : (2.3025845 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.3025856 := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h10 : (10 : ℝ) = (2 : ℝ) ^ 3 * (5 / 4 : ℝ) := by norm_num
  have hlog10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [h10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hexp_lo := exp_bound_7 (x := (0.223143 : ℝ)) (by norm_num)
  have hexp_hi := exp_bound_7 (x := (0.223144 : ℝ)) (by norm_num)
  have h54_lo : (0.223143 : ℝ) < Real.log (5 / 4) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [hexp_lo.2]
  have h54_hi : Real.log (5 / 4) < (0.223144 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [hexp_hi.1]
  rw [hlog10]
  exact ⟨by linarith, by linarith⟩

/-- Analytical benchmark validation at $P_f^{(\mathrm{T})} = 10^{-6}$ and $d = 100$:
$n^*_0 \in (19, 20)$, $n^*_1 \in (9, 10)$, $n^*_{1,\mathrm{dec}} \in (9, 10)$,
$N_{\mathrm{RU},0}^{\min} = 2875$, and $N_{\mathrm{RU},1}^{\min} = 1036$. -/
theorem section5_benchmark_validation :
    (0 : ℝ) < 10⁻¹ ^ 6 ∧ (10⁻¹ ^ 6 : ℝ) < 1 ∧
      19 < optimalRepetitions0 (10⁻¹ ^ 6) ∧ optimalRepetitions0 (10⁻¹ ^ 6) < 20 ∧
      9 < optimalRepetitions1 (10⁻¹ ^ 6) ∧ optimalRepetitions1 (10⁻¹ ^ 6) < 10 ∧
      9 < optimalRepetitions1Decimal (10⁻¹ ^ 6) ∧ optimalRepetitions1Decimal (10⁻¹ ^ 6) < 10 ∧
      maclaurinMinRU0Decimal (10⁻¹ ^ 6) 100 = 2875 ∧
      minRequiredRU1Decimal (10⁻¹ ^ 6) 100 = 1036 := by
  have hpf0 : (0 : ℝ) < 10⁻¹ ^ 6 := by norm_num
  have hpf1 : (10⁻¹ ^ 6 : ℝ) < 1 := by norm_num
  have hlogpf : Real.log (10⁻¹ ^ 6 : ℝ) = -6 * Real.log 10 := by
    rw [Real.log_pow, Real.log_inv]
    ring
  have h10 := log_ten_bounds
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn0_lo : 19 < optimalRepetitions0 (10⁻¹ ^ 6) := by
    rw [optimalRepetitions0_def, hlogpf, lt_div_iff₀ hlog2_pos]
    linarith
  have hn0_hi : optimalRepetitions0 (10⁻¹ ^ 6) < 20 := by
    rw [optimalRepetitions0_def, hlogpf, div_lt_iff₀ hlog2_pos]
    linarith
  have hc1 := abs_lt.mp singleCollision_coefficients_at_optimalZ1.1
  have hn1_eq : optimalRepetitions1 (10⁻¹ ^ 6) =
      (6 * Real.log 10) * (-1 / Real.log (1 + Real.exp 1 * optimalZ1)) := by
    rw [optimalRepetitions1_def, hlogpf]
    ring
  have hn1_lo : 9 < optimalRepetitions1 (10⁻¹ ^ 6) := by
    rw [hn1_eq]; nlinarith
  have hn1_hi : optimalRepetitions1 (10⁻¹ ^ 6) < 10 := by
    rw [hn1_eq]; nlinarith
  have hn1d_lo : 9 < optimalRepetitions1Decimal (10⁻¹ ^ 6) := by
    rw [optimalRepetitions1Decimal_def, hlogpf]; linarith
  have hn1d_hi : optimalRepetitions1Decimal (10⁻¹ ^ 6) < 10 := by
    rw [optimalRepetitions1Decimal_def, hlogpf]; linarith
  have hru0 : maclaurinMinRU0Decimal (10⁻¹ ^ 6) 100 = 2875 := by
    rw [maclaurinMinRU0Decimal_def, hlogpf]
    have heq : (2.0814 : ℝ) * 100 * (-6 * Real.log 10) = -(2.0814 * 100 * (6 * Real.log 10)) := by
      ring
    rw [heq, neg_ceil_neg_eq_floor, Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  have hru1 : minRequiredRU1Decimal (10⁻¹ ^ 6) 100 = 1036 := by
    rw [minRequiredRU1Decimal_def, hlogpf]
    have heq : (0.7502 : ℝ) * 100 * (-6 * Real.log 10) = -(0.7502 * 100 * (6 * Real.log 10)) := by
      ring
    rw [heq, neg_ceil_neg_eq_floor, Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  exact ⟨hpf0, hpf1, hn0_lo, hn0_hi, hn1_lo, hn1_hi, hn1d_lo, hn1d_hi, hru0, hru1⟩

end Papers.arxiv_2306_06393
