module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of Logarithmic coefficients for Starlike and Convex functions associated
   with lune", arXiv:2307.02741 (v1), https://arxiv.org/abs/2307.02741. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Logarithmic Coefficients, Koebe Sequence, and Second Hankel Determinant Identities

Formalizes under standard Lean axioms the logarithmic-coefficient and Hankel-determinant
identities in Section 1 of Mandal and Ahamed
(`arXiv:2307.02741v1`):

* Explicit Taylor-coefficient formulas for the first five logarithmic coefficients
  $\gamma_1(f), \dots, \gamma_5(f)$ of any normalized analytic function $f \in \mathcal{A}$
  (`IsNormalizedAnalytic.logCoeff_one_formula`–`IsNormalizedAnalytic.logCoeff_five`).
* Exact evaluation $\gamma_n(\mathrm{koebeFun}) = 1 / n$ for every $n \ge 1$ on the Koebe function
  $k(z) = z / (1 - z)^2$ (`logCoeff_koebeFun`).
* The second Hankel determinant identity
  $H_{2,1}(F_f / 2) = \frac{1}{48}(a_2^4 - 12 a_3^2 + 12 a_2 a_4)$ (`logHankelDet_two_one_formula`)
  together with rotational equivariance (`logHankelDet_rotateNormalized_eq`) and modulus invariance
  (`norm_logHankelDet_rotateNormalized`).

## Main declarations

* `Papers.arxiv_2307_02741.IsNormalizedAnalytic.logCoeff_one_formula`–`logCoeff_five`:
  formulas for $\gamma_1, \dots, \gamma_5$ in terms of $a_2, \dots, a_6$.
* `Papers.arxiv_2307_02741.logCoeff_koebeFun`: $\gamma_n(k) = 1 / n$ for $n \ge 1$.
* `Papers.arxiv_2307_02741.logHankelDet_two_one_formula`,
  `Papers.arxiv_2307_02741.logHankelDet_rotateNormalized_eq`,
  `Papers.arxiv_2307_02741.norm_logHankelDet_rotateNormalized`: second logarithmic Hankel
  determinant formula and rotational invariance.

## Source correspondence

In `main.tex` (Section 1):

* `\label{eq-1.3}`: `IsNormalizedAnalytic.logCoeff_one_formula`,
  `IsNormalizedAnalytic.logCoeff_two_formula`, `IsNormalizedAnalytic.logCoeff_three_formula`,
  `IsNormalizedAnalytic.logCoeff_four`, `IsNormalizedAnalytic.logCoeff_five`, `logCoeff_koebeFun`.
* `\label{eq-1.4}`: `logHankelDet_two_one_formula`, `logHankelDet_rotateNormalized_eq`,
  `norm_logHankelDet_rotateNormalized`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

/-- First logarithmic coefficient $\gamma_1(f) = a_2 / 2$ of $f \in \mathcal{A}$. -/
theorem IsNormalizedAnalytic.logCoeff_one_formula {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 1 = taylorCoeffZero f 2 / 2 :=
  hf.logCoeff_one_eq_taylorCoeffZero

/-- Second logarithmic coefficient $\gamma_2(f) = (a_3 - a_2^2 / 2) / 2$ of $f \in \mathcal{A}$. -/
theorem IsNormalizedAnalytic.logCoeff_two_formula {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 2 = (taylorCoeffZero f 3 - (taylorCoeffZero f 2) ^ 2 / 2) / 2 :=
  hf.logCoeff_two_eq_taylorCoeffZero

/-- Third logarithmic coefficient $\gamma_3(f) = (a_4 - a_2 a_3 + a_2^3 / 3) / 2$ of
$f \in \mathcal{A}$. -/
theorem IsNormalizedAnalytic.logCoeff_three_formula {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 3 =
      (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 3 / 3) / 2 :=
  hf.logCoeff_three

private lemma iteratedDeriv_id_mul_zero {q : ℂ → ℂ} (hq : AnalyticAt ℂ q 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z : ℂ ↦ z * q z) 0 =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k q 0 := by
  have hid : ContDiffAt ℂ (k + 1) (id : ℂ → ℂ) 0 := contDiffAt_id
  rw [show (fun z : ℂ ↦ z * q z) = (id : ℂ → ℂ) * q from rfl,
    iteratedDeriv_mul hid hq.contDiffAt, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (id : ℂ → ℂ) 0 = 0 := by simp
  have h1 : iteratedDeriv 1 (id : ℂ → ℂ) 0 = 1 := by simp
  have hrest : ∀ i ∈ Finset.range k,
      ((k + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) (id : ℂ → ℂ) 0 *
        iteratedDeriv (k + 1 - (i + 2)) q 0 = 0 := fun i _ ↦ by
    have hd1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    have hd2 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := funext fun _ ↦ deriv_const _ _
    have hd_zero : iteratedDeriv (i + 2) (id : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2]
      simp
    rw [hd_zero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hrest, h0, h1]
  have hch : (k + 1).choose 1 = k + 1 := Nat.choose_one_right (k + 1)
  simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, mul_zero, add_zero, hch]
  push_cast
  ring

private lemma dslope_log_deriv_setup {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    let q := dslope f 0
    let L := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
    AnalyticAt ℂ q 0 ∧ AnalyticAt ℂ L 0 ∧ q 0 = 1 ∧
      (∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * iteratedDeriv k q 0 =
        ((k + 1).factorial : ℂ) * taylorCoeffZero f (k + 1)) ∧
      (∀ k : ℕ, iteratedDeriv k L 0 = (k.factorial : ℂ) * logCoeff f k) ∧
      (fun z ↦ 2 * q z * deriv L z) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
  intro q L
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_an : AnalyticAt ℂ q 0 := hf.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds h0)
  have hq0 : q 0 = 1 := hf.dslope_zero
  have hf_eq : f = fun z ↦ z * q z := funext hf.eq_mul_dslope
  have hd_f : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * iteratedDeriv k q 0 =
      ((k + 1).factorial : ℂ) * taylorCoeffZero f (k + 1) := fun k ↦ by
    have hev : (fun z ↦ z * q z) =ᶠ[𝓝 (0 : ℂ)] f := Filter.EventuallyEq.of_eq hf_eq.symm
    rw [← iteratedDeriv_id_mul_zero hq_an k, hev.iteratedDeriv_eq (k + 1), taylorCoeffZero_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)))]
  have hL_an : AnalyticAt ℂ L 0 :=
    analyticAt_const.mul (hq_an.clog (hq0.symm ▸ Complex.one_mem_slitPlane))
  have hexp_ev : (fun z ↦ Complex.exp (2 * L z)) =ᶠ[𝓝 (0 : ℂ)] q := by
    have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
      hq_an.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (hq0.symm ▸ Complex.one_mem_slitPlane))
    filter_upwards [hslit] with z hz
    dsimp only [L]
    rw [show 2 * ((1 / 2 : ℂ) * Complex.log (q z)) = Complex.log (q z) by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  have hrel1 : (fun z ↦ 2 * q z * deriv L z) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [hL_an.eventually_analyticAt, hexp_ev, hexp_ev.eventuallyEq_nhds]
      with z hLa hexp hev
    have h := ((hLa.differentiableAt.hasDerivAt.const_mul 2).cexp).deriv.symm.trans hev.deriv_eq
    rw [hexp] at h
    linear_combination h
  have hL_k : ∀ k : ℕ, iteratedDeriv k L 0 = (k.factorial : ℂ) * logCoeff f k := fun k ↦ by
    rw [logCoeff_def]
    change iteratedDeriv k L 0 = (k.factorial : ℂ) * (iteratedDeriv k L 0 / (k.factorial : ℂ))
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  exact ⟨hq_an, hL_an, hq0, hd_f, hL_k, hrel1⟩

/-- Fourth logarithmic coefficient $\gamma_4(f)$ of $f \in \mathcal{A}$ in terms of its origin
Taylor coefficients $a_2, a_3, a_4, a_5$. -/
theorem IsNormalizedAnalytic.logCoeff_four {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 =
      (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 3 -
        (taylorCoeffZero f 3) ^ 2 / 2 - (taylorCoeffZero f 2) ^ 4 / 4) / 2 := by
  obtain ⟨hq_an, hL_an, hq0, hd_f, hL_k, hrel1⟩ := dslope_log_deriv_setup hf
  let q : ℂ → ℂ := dslope f 0
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hq0' : q 0 = 1 := hq0
  have hq1 : iteratedDeriv 1 q 0 = taylorCoeffZero f 2 := by
    have h := hd_f 1; norm_num [Nat.factorial] at h; rw [iteratedDeriv_one]; exact h
  have hq2 : iteratedDeriv 2 q 0 = 2 * taylorCoeffZero f 3 := by
    have h := hd_f 2; norm_num [Nat.factorial] at h; linear_combination h / 3
  have hq3 : iteratedDeriv 3 q 0 = 6 * taylorCoeffZero f 4 := by
    have h := hd_f 3; norm_num [Nat.factorial] at h; linear_combination h / 4
  have hq4 : iteratedDeriv 4 q 0 = 24 * taylorCoeffZero f 5 := by
    have h := hd_f 4; norm_num [Nat.factorial] at h; linear_combination h / 5
  have hrel3 : iteratedDeriv 3 (fun z ↦ 2 * q z * deriv L z) 0 = iteratedDeriv 4 q 0 := by
    have h := hrel1.iteratedDeriv_eq 3; rwa [← iteratedDeriv_succ'] at h
  have hleib : iteratedDeriv 3 (fun z ↦ 2 * q z * deriv L z) 0 =
      2 * (q 0 * iteratedDeriv 4 L 0 + 3 * iteratedDeriv 1 q 0 * iteratedDeriv 3 L 0 +
        3 * iteratedDeriv 2 q 0 * iteratedDeriv 2 L 0 +
        iteratedDeriv 3 q 0 * iteratedDeriv 1 L 0) := by
    have hq_cd : ContDiffAt ℂ 3 (fun z ↦ 2 * q z) 0 := (analyticAt_const.mul hq_an).contDiffAt
    have hL_cd : ContDiffAt ℂ 3 (deriv L) 0 := hL_an.deriv.contDiffAt
    rw [show (fun z ↦ 2 * q z * deriv L z) = (fun z ↦ 2 * q z) * deriv L from rfl,
      iteratedDeriv_mul hq_cd hL_cd, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0' : iteratedDeriv 0 (fun z ↦ 2 * q z) 0 = 2 * q 0 := by simp
    have hsmul : ∀ m : ℕ, iteratedDeriv m (fun z ↦ 2 * q z) 0 = 2 * iteratedDeriv m q 0 :=
      fun m ↦ by
        rw [show (fun z ↦ 2 * q z) = (2 : ℂ) • q from rfl, iteratedDeriv_const_smul_field,
          smul_eq_mul]
    have hL_sh : ∀ m : ℕ, iteratedDeriv m (deriv L) 0 = iteratedDeriv (m + 1) L 0 :=
      fun m ↦ congrFun (iteratedDeriv_succ' (n := m) (f := L)).symm 0
    rw [h0', hsmul 1, hsmul 2, hsmul 3, hL_sh 0, hL_sh 1, hL_sh 2, hL_sh 3]
    norm_num [Nat.choose]; ring
  have hL1 : iteratedDeriv 1 L 0 = logCoeff f 1 := by
    change iteratedDeriv 1 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 1]; norm_num [Nat.factorial]
  have hL2 : iteratedDeriv 2 L 0 = 2 * logCoeff f 2 := by
    change iteratedDeriv 2 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 2]; norm_num [Nat.factorial]
  have hL3 : iteratedDeriv 3 L 0 = 6 * logCoeff f 3 := by
    change iteratedDeriv 3 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 3]; norm_num [Nat.factorial]
  have hL4 : iteratedDeriv 4 L 0 = 24 * logCoeff f 4 := by
    change iteratedDeriv 4 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 4]; norm_num [Nat.factorial]
  rw [hleib, hq0', hq1, hq2, hq3, hq4, hL1, hL2, hL3, hL4,
    hf.logCoeff_one_eq_taylorCoeffZero, hf.logCoeff_two_eq_taylorCoeffZero,
    hf.logCoeff_three] at hrel3
  linear_combination hrel3 / 48

/-- Fifth logarithmic coefficient $\gamma_5(f)$ of $f \in \mathcal{A}$ in terms of its origin
Taylor coefficients $a_2, a_3, a_4, a_5, a_6$. -/
theorem IsNormalizedAnalytic.logCoeff_five {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 5 =
      (taylorCoeffZero f 6 - taylorCoeffZero f 2 * taylorCoeffZero f 5 -
        taylorCoeffZero f 3 * taylorCoeffZero f 4 +
        taylorCoeffZero f 2 * (taylorCoeffZero f 3) ^ 2 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 4 -
        (taylorCoeffZero f 2) ^ 3 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 5 / 5) / 2 := by
  obtain ⟨hq_an, hL_an, hq0, hd_f, hL_k, hrel1⟩ := dslope_log_deriv_setup hf
  let q : ℂ → ℂ := dslope f 0
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hq0' : q 0 = 1 := hq0
  have hq1 : iteratedDeriv 1 q 0 = taylorCoeffZero f 2 := by
    have h := hd_f 1; norm_num [Nat.factorial] at h; rw [iteratedDeriv_one]; exact h
  have hq2 : iteratedDeriv 2 q 0 = 2 * taylorCoeffZero f 3 := by
    have h := hd_f 2; norm_num [Nat.factorial] at h; linear_combination h / 3
  have hq3 : iteratedDeriv 3 q 0 = 6 * taylorCoeffZero f 4 := by
    have h := hd_f 3; norm_num [Nat.factorial] at h; linear_combination h / 4
  have hq4 : iteratedDeriv 4 q 0 = 24 * taylorCoeffZero f 5 := by
    have h := hd_f 4; norm_num [Nat.factorial] at h; linear_combination h / 5
  have hq5 : iteratedDeriv 5 q 0 = 120 * taylorCoeffZero f 6 := by
    have h := hd_f 5; norm_num [Nat.factorial] at h; linear_combination h / 6
  have hrel4 : iteratedDeriv 4 (fun z ↦ 2 * q z * deriv L z) 0 = iteratedDeriv 5 q 0 := by
    have h := hrel1.iteratedDeriv_eq 4; rwa [← iteratedDeriv_succ'] at h
  have hleib : iteratedDeriv 4 (fun z ↦ 2 * q z * deriv L z) 0 =
      2 * (q 0 * iteratedDeriv 5 L 0 + 4 * iteratedDeriv 1 q 0 * iteratedDeriv 4 L 0 +
        6 * iteratedDeriv 2 q 0 * iteratedDeriv 3 L 0 +
        4 * iteratedDeriv 3 q 0 * iteratedDeriv 2 L 0 +
        iteratedDeriv 4 q 0 * iteratedDeriv 1 L 0) := by
    have hq_cd : ContDiffAt ℂ 4 (fun z ↦ 2 * q z) 0 := (analyticAt_const.mul hq_an).contDiffAt
    have hL_cd : ContDiffAt ℂ 4 (deriv L) 0 := hL_an.deriv.contDiffAt
    rw [show (fun z ↦ 2 * q z * deriv L z) = (fun z ↦ 2 * q z) * deriv L from rfl,
      iteratedDeriv_mul hq_cd hL_cd, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0' : iteratedDeriv 0 (fun z ↦ 2 * q z) 0 = 2 * q 0 := by simp
    have hsmul : ∀ m : ℕ, iteratedDeriv m (fun z ↦ 2 * q z) 0 = 2 * iteratedDeriv m q 0 :=
      fun m ↦ by
        rw [show (fun z ↦ 2 * q z) = (2 : ℂ) • q from rfl, iteratedDeriv_const_smul_field,
          smul_eq_mul]
    have hL_sh : ∀ m : ℕ, iteratedDeriv m (deriv L) 0 = iteratedDeriv (m + 1) L 0 :=
      fun m ↦ congrFun (iteratedDeriv_succ' (n := m) (f := L)).symm 0
    rw [h0', hsmul 1, hsmul 2, hsmul 3, hsmul 4, hL_sh 0, hL_sh 1, hL_sh 2, hL_sh 3, hL_sh 4]
    norm_num [Nat.choose]; ring
  have hL1 : iteratedDeriv 1 L 0 = logCoeff f 1 := by
    change iteratedDeriv 1 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 1]; norm_num [Nat.factorial]
  have hL2 : iteratedDeriv 2 L 0 = 2 * logCoeff f 2 := by
    change iteratedDeriv 2 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 2]; norm_num [Nat.factorial]
  have hL3 : iteratedDeriv 3 L 0 = 6 * logCoeff f 3 := by
    change iteratedDeriv 3 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 3]; norm_num [Nat.factorial]
  have hL4 : iteratedDeriv 4 L 0 = 24 * logCoeff f 4 := by
    change iteratedDeriv 4 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 4]; norm_num [Nat.factorial]
  have hL5 : iteratedDeriv 5 L 0 = 120 * logCoeff f 5 := by
    change iteratedDeriv 5 (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 = _
    rw [hL_k 5]; norm_num [Nat.factorial]
  rw [hleib, hq0', hq1, hq2, hq3, hq4, hq5, hL1, hL2, hL3, hL4, hL5,
    hf.logCoeff_one_eq_taylorCoeffZero, hf.logCoeff_two_eq_taylorCoeffZero,
    hf.logCoeff_three, IsNormalizedAnalytic.logCoeff_four hf] at hrel4
  linear_combination hrel4 / 240

/-- Logarithmic coefficients of the Koebe function $k(z) = z / (1 - z)^2$ equal `1 / n` for
all `n ≥ 1`. -/
theorem logCoeff_koebeFun {n : ℕ} (hn : 1 ≤ n) :
    logCoeff koebeFun n = 1 / (n : ℂ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hd_koebe0 : HasDerivAt koebeFun 1 0 := by
    have hq := (hasDerivAt_id' (0 : ℂ)).fun_div
      (((hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)).fun_pow 2) (by norm_num)
    rw [← koebeFun_def] at hq
    refine hq.congr_deriv ?_
    norm_num
  have hdslope_koebe : Set.EqOn (dslope koebeFun 0) (fun z ↦ ((1 - z) ^ 2)⁻¹)
      (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hd_koebe0.deriv]
      norm_num
    · have hnorm : IsNormalizedAnalytic koebeFun := by
        refine isNormalizedAnalytic_iff.mpr ⟨?_, koebeFun_zero, hd_koebe0.deriv⟩
        intro w hw
        have hw_ne := h1z w hw
        have hsub : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u) w :=
          (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
        refine (differentiableAt_id.div (hsub.pow 2)
          (pow_ne_zero 2 hw_ne)).differentiableWithinAt.congr (fun u _ ↦ ?_) ?_
        · simp [koebeFun_apply]
        · simp [koebeFun_apply]
      rw [hnorm.dslope_eq_div hz0, koebeFun_apply]
      field_simp [hz0, h1z z hz]
  let L : ℂ → ℂ := fun z ↦ -Complex.log (1 - z)
  have h1z_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - z).re := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have := (abs_le.mp (Complex.abs_re_le_norm z)).2
    simp only [sub_re, one_re]
    linarith
  have h1z_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (h1z_re z hz))
  have hL_ev : (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope koebeFun 0 z)) =ᶠ[𝓝 (0 : ℂ)] L := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    rw [hdslope_koebe hz]
    have h2L_exp : Complex.exp (2 * L z) = ((1 - z) ^ 2)⁻¹ := by
      dsimp only [L]
      rw [show 2 * -Complex.log (1 - z) = -((2 : ℕ) * Complex.log (1 - z)) by push_cast; ring,
        Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log (h1z z hz)]
    have harg_lt : |(1 - z).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (h1z_re z hz))
    have him : (2 * L z).im ∈ Ioc (-Real.pi) Real.pi := by
      dsimp only [L]
      rw [show 2 * -Complex.log (1 - z) = ((-2 : ℝ) : ℂ) * Complex.log (1 - z) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
      rcases abs_lt.mp harg_lt with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    dsimp only
    rw [← h2L_exp, Complex.log_exp him.1 him.2]
    ring
  have hd_L : ∀ (k : ℕ) (z : ℂ), 1 - z ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ (k.factorial : ℂ) / (1 - w) ^ (k + 1))
        (((k + 1).factorial : ℂ) / (1 - z) ^ (k + 2)) z := fun k z hne ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    have h2 := h1.fun_pow (k + 1)
    have h3 := h2.inv (pow_ne_zero (k + 1) hne)
    have h4 := h3.const_mul (k.factorial : ℂ)
    refine h4.congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hne]
    ring
  have hderiv_L : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k L =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ((k - 1).factorial : ℂ) / (1 - z) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      rw [iteratedDeriv_one]
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
      have h2 : HasDerivAt L (-(-1 / (1 - z))) z := (h1.clog (h1z_slit z hz)).neg
      rw [h2.deriv]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_one]
      field_simp [h1z z hz]
    | succ m hm ih =>
      filter_upwards [isOpen_ball.mem_nhds h0, ih, ih.eventuallyEq_nhds] with z hz _ hev
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd := hd_L (m - 1) z (h1z z hz)
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have hm2 : m - 1 + 2 = m + 1 := by omega
      have hm3 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm1, hm2, ← hm3] at hd
      exact hd.deriv
  rw [logCoeff_def, hL_ev.iteratedDeriv_eq n, (hderiv_L n hn).self_of_nhds]
  simp only [sub_zero, one_pow, div_one]
  conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, Nat.factorial_succ]
  push_cast
  have hfac_ne : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
    have := Nat.sub_add_cancel hn
    exact_mod_cast this
  rw [hn1]
  field_simp [hfac_ne, hn_ne]

/-- Second logarithmic Hankel determinant identity for $f \in \mathcal{A}$:
$H_{2,1}(F_f / 2) = \gamma_1 \gamma_3 - \gamma_2^2 =
\frac{1}{48}(a_2^4 - 12 a_3^2 + 12 a_2 a_4)$. -/
theorem logHankelDet_two_one_formula {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logHankelDet f 2 1 =
      (1 / 48 : ℂ) * ((taylorCoeffZero f 2) ^ 4 - 12 * (taylorCoeffZero f 3) ^ 2 +
        12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) :=
  hf.logHankelDet_two_one_eq_taylorCoeffZero

/-- Rotational equivariance of the second logarithmic Hankel determinant:
$H_{2,1}(F_{f_\theta} / 2) = e^{4 i \theta} H_{2,1}(F_f / 2)$. -/
theorem logHankelDet_rotateNormalized_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    logHankelDet (rotateNormalized θ f) 2 1 =
      Complex.exp (4 * I * (θ : ℂ)) * logHankelDet f 2 1 :=
  hf.logHankelDet_rotateNormalized_two_one θ

/-- Rotational invariance of the modulus of the second logarithmic Hankel determinant:
$|H_{2,1}(F_{f_\theta} / 2)| = |H_{2,1}(F_f / 2)|$. -/
theorem norm_logHankelDet_rotateNormalized {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    ‖logHankelDet (rotateNormalized θ f) 2 1‖ = ‖logHankelDet f 2 1‖ :=
  hf.norm_logHankelDet_rotateNormalized_two_one θ

end Papers.arxiv_2307_02741
