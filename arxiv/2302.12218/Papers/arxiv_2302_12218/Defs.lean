module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Pan, "An Elementary Proof of the
   Prime Number Theorem based on M\"obius Function", arXiv:2302.12218 (v1),
   https://arxiv.org/abs/2302.12218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.AbelSummation

/-!
# Core Mertens and Logarithmic-Average Definitions for `arXiv:2302.12218v1`

This module uses the canonical Mertens function `ArithmeticFunction.mertens` ($M(x)$) and defines
its logarithmic average $\mathcal{F}(x) = \sum_{n \le x} \mu(n) \log(x / n)$, the rescaled
functions $\mathcal{H}(x) = e^{-\sqrt{x}} \mathcal{F}(e^{\sqrt{x}})$ and
$H(x) = e^{-\sqrt{x}} M(e^{\sqrt{x}})$, the logarithmic coordinate
$g(u) = e^{-u} \mathcal{F}(e^u)$, and the signed second von Mangoldt function
$\Lambda_2^- = \Lambda * \Lambda - \Lambda \log$ from Junda Pan's paper
*"An Elementary Proof of the Prime Number Theorem based on Möbius Function"* (`arXiv:2302.12218v1`).

All definitions and analytic properties in this file are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace Papers.arxiv_2302_12218

/-! ### Summatory Möbius Function $M(x)$ -/

/-- Increment bound $|M(y) - M(x)| \le y - x + 1$ for $1 \le x \le y$. -/
theorem abs_mertens_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |ArithmeticFunction.mertens y - ArithmeticFunction.mertens x| ≤ y - x + 1 := by
  have hy0 : 0 ≤ y := by linarith
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hdiff : ArithmeticFunction.mertens y - ArithmeticFunction.mertens x =
      ((ArithmeticFunction.mertensNat (⌊x⌋₊ + (⌊y⌋₊ - ⌊x⌋₊)) -
        ArithmeticFunction.mertensNat ⌊x⌋₊ : ℤ) : ℝ) := by
    rw [ArithmeticFunction.mertens_eq_cast_mertensNat,
      ArithmeticFunction.mertens_eq_cast_mertensNat, Nat.add_sub_cancel' hfl]
    push_cast
    rfl
  have hsum : |ArithmeticFunction.mertens y - ArithmeticFunction.mertens x| ≤
      (⌊y⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
    rw [hdiff, ← Int.cast_abs]
    have hbd := (Int.cast_le (R := ℝ)).mpr
      (ArithmeticFunction.abs_mertensNat_add_sub_le ⌊x⌋₊ (⌊y⌋₊ - ⌊x⌋₊))
    rwa [Int.cast_natCast, Nat.cast_sub hfl] at hbd
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  linarith

/-! ### Logarithmic Average $\mathcal{F}(x)$ -/

/-- The logarithmic average $\mathcal{F}(x) = \sum_{1 \le n \le x} \mu(n) \log(x / n)$. -/
noncomputable def mertensLogAvg (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n)

/-- Defining equation for `mertensLogAvg`. -/
theorem mertensLogAvg_def :
    mertensLogAvg = fun x ↦
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) := by
  rfl

/-- Evaluation of `mertensLogAvg` at a real argument. -/
@[simp]
theorem mertensLogAvg_apply (x : ℝ) :
    mertensLogAvg x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n) := by
  rfl

/-- For $x \le 1$, $\mathcal{F}(x) = 0$. -/
theorem mertensLogAvg_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : mertensLogAvg x = 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · simp [mertensLogAvg_apply, Nat.floor_eq_zero.mpr hlt]
  · simp [mertensLogAvg_apply]

/-- At $x = 1$, $\mathcal{F}(1) = 0$. -/
theorem mertensLogAvg_one : mertensLogAvg 1 = 0 :=
  mertensLogAvg_eq_zero_of_le_one le_rfl

private lemma sum_Icc_moebius_eq_mertens (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℝ) =
      ArithmeticFunction.mertens t := by
  have hIcc : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.mertens_def]
  simp

private lemma differentiableAt_log_div_self {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ Real.log (x / s)) t :=
  ((differentiableAt_const x).div differentiableAt_id ht.ne').log (div_pos hx ht).ne'

private lemma deriv_log_div_self {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s ↦ Real.log (x / s)) t = -t⁻¹ := by
  have heq : (fun s ↦ Real.log (x / s)) =ᶠ[nhds t] (fun s ↦ Real.log x - Real.log s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact Real.log_div hx.ne' hs.ne'
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun _ : ℝ ↦ Real.log x) 0 t := hasDerivAt_const t (Real.log x)
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hsub : HasDerivAt (fun s ↦ Real.log x - Real.log s) (0 - t⁻¹) t := h1.sub h2
  rw [hsub.deriv, zero_sub]

/-- Abel summation identity $\mathcal{F}(x) = \int_1^x \frac{M(y)}{y} \, dy$ for $x \ge 1$. -/
theorem mertensLogAvg_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    mertensLogAvg x = ∫ y in (1 : ℝ)..x, ArithmeticFunction.mertens y / y := by
  have hx0 : 0 < x := by linarith
  let c : ℕ → ℝ := fun n ↦ (ArithmeticFunction.moebius n : ℝ)
  let f : ℝ → ℝ := fun t ↦ Real.log (x / t)
  have hc : c 0 = 0 := by simp [c]
  have hf_diff : ∀ t ∈ Icc (1 : ℝ) x, DifferentiableAt ℝ f t := fun t ht ↦
    differentiableAt_log_div_self hx0 (by linarith [ht.1])
  have hf_int : IntegrableOn (deriv f) (Icc (1 : ℝ) x) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -t⁻¹) (Icc (1 : ℝ) x) :=
      (continuousOn_id.inv₀ fun t ht ↦ by change t ≠ 0; linarith [ht.1]).neg
    refine hcont.integrableOn_Icc.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    exact (deriv_log_div_self hx0 (by linarith [ht.1])).symm
  have habel := sum_mul_eq_sub_integral_mul₀ c hc x hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = mertensLogAvg x := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc, mul_zero, zero_add,
      mertensLogAvg_apply]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm (f n) (c n)
  have hterm0 : f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k = 0 := by
    simp [f]
  have hint : ∫ t in Ioc (1 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Ioc (1 : ℝ) x, ArithmeticFunction.mertens t / t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    rw [deriv_log_div_self hx0 ht0, sum_Icc_moebius_eq_mertens]
    ring
  rw [hlhs, hterm0, hint, zero_sub, neg_neg, ← intervalIntegral.integral_of_le hx] at habel
  exact habel

private lemma intervalIntegrable_mertens_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y ↦ ArithmeticFunction.mertens y / y) volume a b := by
  have ha0 : 0 ≤ a := by linarith
  have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Icc a b) :=
    (continuousOn_id.inv₀ fun y hy ↦ by change y ≠ 0; linarith [hy.1]).integrableOn_Icc
  have hmul := integrableOn_mul_sum_Icc (c := fun k ↦ (ArithmeticFunction.moebius k : ℝ))
    (m := 1) ha0 hinv
  have hcongr : IntegrableOn (fun y ↦ ArithmeticFunction.mertens y / y) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Icc
    rw [ArithmeticFunction.mertens_def, div_eq_inv_mul]
  exact hcongr.intervalIntegrable

/-- Linear upper bound $|\mathcal{F}(x)| \le x$ for $x \ge 0$. -/
theorem abs_mertensLogAvg_le {x : ℝ} (hx : 0 ≤ x) : |mertensLogAvg x| ≤ x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [mertensLogAvg_eq_zero_of_le_one hx1, abs_zero]
    exact hx
  · have hx1' : 1 ≤ x := hx1.le
    rw [mertensLogAvg_eq_integral hx1']
    have hint := intervalIntegrable_mertens_div le_rfl hx1'
    calc
      |∫ y in (1 : ℝ)..x, ArithmeticFunction.mertens y / y|
          ≤ ∫ y in (1 : ℝ)..x, |ArithmeticFunction.mertens y / y| :=
        intervalIntegral.abs_integral_le_integral_abs hx1'
      _ ≤ ∫ _y in (1 : ℝ)..x, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hx1' hint.norm intervalIntegrable_const ?_
        intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        rw [abs_div, abs_of_pos hy0, div_le_one hy0]
        exact ArithmeticFunction.abs_mertens_le hy0.le
      _ = x - 1 := by simp
      _ ≤ x := by linarith

/-- One-Lipschitz bound $|\mathcal{F}(y) - \mathcal{F}(x)| \le y - x$ for $1 \le x \le y$. -/
theorem abs_mertensLogAvg_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |mertensLogAvg y - mertensLogAvg x| ≤ y - x := by
  have hy : 1 ≤ y := hx.trans hxy
  rw [mertensLogAvg_eq_integral hy, mertensLogAvg_eq_integral hx]
  have h1 := intervalIntegrable_mertens_div le_rfl hx
  have h2 := intervalIntegrable_mertens_div hx hxy
  have hsub : (∫ t in (1 : ℝ)..y, ArithmeticFunction.mertens t / t) -
        (∫ t in (1 : ℝ)..x, ArithmeticFunction.mertens t / t) =
      ∫ t in x..y, ArithmeticFunction.mertens t / t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  rw [hsub]
  calc
    |∫ t in x..y, ArithmeticFunction.mertens t / t|
        ≤ ∫ t in x..y, |ArithmeticFunction.mertens t / t| :=
      intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ _t in x..y, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hxy h2.norm intervalIntegrable_const ?_
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [abs_div, abs_of_pos ht0, div_le_one ht0]
      exact ArithmeticFunction.abs_mertens_le ht0.le
    _ = y - x := by simp

/-- Symmetric $1$-Lipschitz bound $|\mathcal{F}(y) - \mathcal{F}(x)| \le |y - x|$
for $x, y \ge 1$. -/
theorem abs_mertensLogAvg_sub_le' {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |mertensLogAvg y - mertensLogAvg x| ≤ |y - x| := by
  rcases le_total x y with hxy | hyx
  · exact (abs_mertensLogAvg_sub_le hx hxy).trans (le_abs_self _)
  · rw [abs_sub_comm (mertensLogAvg y), abs_sub_comm y x]
    exact (abs_mertensLogAvg_sub_le hy hyx).trans (le_abs_self _)

/-- Continuity of the logarithmic average $\mathcal{F}(x) = \sum_{1 \le n \le x} \mu(n) \log(x / n)$
on $\mathbb{R}$. -/
theorem continuous_mertensLogAvg : Continuous mertensLogAvg := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact continuousOn_const.congr fun y hy ↦ mertensLogAvg_eq_zero_of_le_one hy
  · rw [Metric.continuousOn_iff]
    intro y hy ε hε
    refine ⟨ε, hε, fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact (abs_mertensLogAvg_sub_le' hy hz).trans_lt hdist

/-! ### Logarithmic Coordinate $g(u)$ and Rescaled Averages $\mathcal{H}(x)$, $H(x)$ -/

/-- The logarithmic-coordinate average $g(u) = e^{-u} \mathcal{F}(e^u)$. -/
noncomputable def logCoordMertensAvg (u : ℝ) : ℝ :=
  Real.exp (-u) * mertensLogAvg (Real.exp u)

/-- Defining equation for `logCoordMertensAvg`. -/
theorem logCoordMertensAvg_def :
    logCoordMertensAvg = fun u ↦ Real.exp (-u) * mertensLogAvg (Real.exp u) := by
  rfl

/-- Evaluation of `logCoordMertensAvg` at a real argument. -/
@[simp]
theorem logCoordMertensAvg_apply (u : ℝ) :
    logCoordMertensAvg u = Real.exp (-u) * mertensLogAvg (Real.exp u) := by
  rfl

/-- For $u \le 0$, $g(u) = 0$. -/
theorem logCoordMertensAvg_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    logCoordMertensAvg u = 0 := by
  rw [logCoordMertensAvg_apply, mertensLogAvg_eq_zero_of_le_one (Real.exp_le_one_iff.mpr hu),
    mul_zero]

/-- Global bound $|g(u)| \le 1$ for all $u \in \mathbb{R}$. -/
theorem abs_logCoordMertensAvg_le_one (u : ℝ) : |logCoordMertensAvg u| ≤ 1 := by
  rw [logCoordMertensAvg_apply, abs_mul, abs_of_pos (Real.exp_pos (-u))]
  calc
    Real.exp (-u) * |mertensLogAvg (Real.exp u)|
        ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_left (abs_mertensLogAvg_le (Real.exp_nonneg u))
        (Real.exp_pos (-u)).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma abs_logCoordMertensAvg_sub_le_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |logCoordMertensAvg v - logCoordMertensAvg u| ≤ 2 * (v - u) := by
  have heu1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have heuv : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have hexp_diff : 1 - Real.exp (-(v - u)) ≤ v - u := by
    have h1 := Real.add_one_le_exp (-(v - u))
    linarith
  have hsplit : logCoordMertensAvg v - logCoordMertensAvg u =
      Real.exp (-v) * (mertensLogAvg (Real.exp v) - mertensLogAvg (Real.exp u)) +
        (Real.exp (-v) - Real.exp (-u)) * mertensLogAvg (Real.exp u) := by
    simp only [logCoordMertensAvg_apply]
    ring
  rw [hsplit]
  have hterm1 :
      |Real.exp (-v) * (mertensLogAvg (Real.exp v) - mertensLogAvg (Real.exp u))| ≤ v - u := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-v))]
    calc
      Real.exp (-v) * |mertensLogAvg (Real.exp v) - mertensLogAvg (Real.exp u)|
          ≤ Real.exp (-v) * (Real.exp v - Real.exp u) :=
        mul_le_mul_of_nonneg_left (abs_mertensLogAvg_sub_le heu1 heuv) (Real.exp_pos (-v)).le
      _ = Real.exp (-v) * Real.exp v - Real.exp (-v) * Real.exp u := mul_sub _ _ _
      _ = 1 - Real.exp (-(v - u)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add]
        ring_nf
      _ ≤ v - u := hexp_diff
  have hterm2 :
      |(Real.exp (-v) - Real.exp (-u)) * mertensLogAvg (Real.exp u)| ≤ v - u := by
    have hneg_le : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huv)
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hneg_le), neg_sub]
    calc
      (Real.exp (-u) - Real.exp (-v)) * |mertensLogAvg (Real.exp u)|
          ≤ (Real.exp (-u) - Real.exp (-v)) * Real.exp u :=
        mul_le_mul_of_nonneg_left (abs_mertensLogAvg_le (Real.exp_nonneg u))
          (sub_nonneg.mpr hneg_le)
      _ = Real.exp (-u) * Real.exp u - Real.exp (-v) * Real.exp u := sub_mul _ _ _
      _ = 1 - Real.exp (-(v - u)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add]
        ring_nf
      _ ≤ v - u := hexp_diff
  exact (abs_add_le _ _).trans (by linarith)

/-- Global $2$-Lipschitz bound $|g(v) - g(u)| \le 2 |v - u|$ on $[0, \infty)$. -/
theorem abs_logCoordMertensAvg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |logCoordMertensAvg v - logCoordMertensAvg u| ≤ 2 * |v - u| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_logCoordMertensAvg_sub_le_of_le hu huv
  · rw [abs_sub_comm (logCoordMertensAvg v), abs_sub_comm v u,
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact abs_logCoordMertensAvg_sub_le_of_le hv hvu

/-- Continuity of $g(u) = e^{-u} \mathcal{F}(e^u)$ on all of $\mathbb{R}$. -/
theorem continuous_logCoordMertensAvg : Continuous logCoordMertensAvg := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact continuousOn_const.congr fun u hu ↦ logCoordMertensAvg_eq_zero_of_nonpos hu
  · rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / 2, half_pos hε, fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc
      |logCoordMertensAvg v - logCoordMertensAvg u| ≤ 2 * |v - u| :=
        abs_logCoordMertensAvg_sub_le hu hv
      _ < 2 * (ε / 2) := by linarith
      _ = ε := mul_div_cancel₀ ε two_ne_zero

/-- The rescaled logarithmic average $\mathcal{H}(x) = e^{-\sqrt{x}} \mathcal{F}(e^{\sqrt{x}})$. -/
noncomputable def scaledMertensLogAvg (x : ℝ) : ℝ :=
  Real.exp (-Real.sqrt x) * mertensLogAvg (Real.exp (Real.sqrt x))

/-- Defining equation for `scaledMertensLogAvg`. -/
theorem scaledMertensLogAvg_def :
    scaledMertensLogAvg =
      fun x ↦ Real.exp (-Real.sqrt x) * mertensLogAvg (Real.exp (Real.sqrt x)) := by
  rfl

/-- Evaluation of `scaledMertensLogAvg` at a real argument. -/
@[simp]
theorem scaledMertensLogAvg_apply (x : ℝ) :
    scaledMertensLogAvg x =
      Real.exp (-Real.sqrt x) * mertensLogAvg (Real.exp (Real.sqrt x)) := by
  rfl

/-- For $x \le 0$, $\mathcal{H}(x) = 0$. -/
theorem scaledMertensLogAvg_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    scaledMertensLogAvg x = 0 := by
  simp [scaledMertensLogAvg_apply, Real.sqrt_eq_zero_of_nonpos hx]

/-- Inverse coordinate relation $g(u) = \mathcal{H}(u^2)$ for $u \ge 0$. -/
theorem logCoordMertensAvg_eq_scaledMertensLogAvg_sq {u : ℝ} (hu : 0 ≤ u) :
    logCoordMertensAvg u = scaledMertensLogAvg (u ^ 2) := by
  rw [scaledMertensLogAvg_apply, Real.sqrt_sq hu, logCoordMertensAvg_apply]

/-- Relation $\mathcal{H}(x) = g(\sqrt{x})$ for $x \ge 0$. -/
theorem scaledMertensLogAvg_eq_logCoordMertensAvg {x : ℝ} (hx : 0 ≤ x) :
    scaledMertensLogAvg x = logCoordMertensAvg (Real.sqrt x) := by
  rw [logCoordMertensAvg_eq_scaledMertensLogAvg_sq (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-- Global bound $|\mathcal{H}(x)| \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_scaledMertensLogAvg_le_one (x : ℝ) : |scaledMertensLogAvg x| ≤ 1 := by
  rw [scaledMertensLogAvg_apply, ← logCoordMertensAvg_apply]
  exact abs_logCoordMertensAvg_le_one (Real.sqrt x)

/-- Continuity of $\mathcal{H}(x) = e^{-\sqrt{x}} \mathcal{F}(e^{\sqrt{x}})$ on $\mathbb{R}$. -/
theorem continuous_scaledMertensLogAvg : Continuous scaledMertensLogAvg := by
  have heq : scaledMertensLogAvg = logCoordMertensAvg ∘ Real.sqrt := by
    ext x
    rw [scaledMertensLogAvg_apply, Function.comp_apply, logCoordMertensAvg_apply]
  rw [heq]
  exact continuous_logCoordMertensAvg.comp Real.continuous_sqrt

/-- The rescaled summatory Möbius function $H(x) = e^{-\sqrt{x}} M(e^{\sqrt{x}})$. -/
noncomputable def scaledMertens (x : ℝ) : ℝ :=
  Real.exp (-Real.sqrt x) * ArithmeticFunction.mertens (Real.exp (Real.sqrt x))

/-- Defining equation for `scaledMertens`. -/
theorem scaledMertens_def :
    scaledMertens =
      fun x ↦ Real.exp (-Real.sqrt x) * ArithmeticFunction.mertens (Real.exp (Real.sqrt x)) := by
  rfl

/-- Evaluation of `scaledMertens` at a real argument. -/
@[simp]
theorem scaledMertens_apply (x : ℝ) :
    scaledMertens x =
      Real.exp (-Real.sqrt x) * ArithmeticFunction.mertens (Real.exp (Real.sqrt x)) := by
  rfl

/-- At $x = 0$, $H(0) = M(1) = 1$. -/
theorem scaledMertens_zero : scaledMertens 0 = 1 := by
  simp [scaledMertens_apply]

/-- Global bound $|H(x)| \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_scaledMertens_le_one (x : ℝ) : |scaledMertens x| ≤ 1 := by
  rw [scaledMertens_apply, abs_mul, abs_of_pos (Real.exp_pos (-Real.sqrt x))]
  calc
    Real.exp (-Real.sqrt x) * |ArithmeticFunction.mertens (Real.exp (Real.sqrt x))|
        ≤ Real.exp (-Real.sqrt x) * Real.exp (Real.sqrt x) :=
      mul_le_mul_of_nonneg_left (ArithmeticFunction.abs_mertens_le (Real.exp_nonneg _))
        (Real.exp_pos (-Real.sqrt x)).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ### Signed Second von Mangoldt Function $\Lambda_2^-$ -/

/-- The signed second von Mangoldt function
$\Lambda_2^-(n) = (\Lambda * \Lambda)(n) - \Lambda(n) \log n$. -/
noncomputable def signedLambdaTwo (n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
    ArithmeticFunction.vonMangoldt n * Real.log n

/-- Defining equation for `signedLambdaTwo`. -/
theorem signedLambdaTwo_def :
    signedLambdaTwo = fun n ↦
      (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
        ArithmeticFunction.vonMangoldt n * Real.log n := by
  rfl

/-- Evaluation of `signedLambdaTwo` at $n \in \mathbb{N}$. -/
@[simp]
theorem signedLambdaTwo_apply (n : ℕ) :
    signedLambdaTwo n =
      (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
        ArithmeticFunction.vonMangoldt n * Real.log n := by
  rfl

/-- Triangle bound $|\Lambda_2^-(n)| \le (\Lambda * \Lambda)(n) + \Lambda(n) \log n$. -/
theorem abs_signedLambdaTwo_le (n : ℕ) :
    |signedLambdaTwo n| ≤
      (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n +
        ArithmeticFunction.vonMangoldt n * Real.log n := by
  have hconv : 0 ≤ (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n := by
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hmul : 0 ≤ ArithmeticFunction.vonMangoldt n * Real.log n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)))
  rw [signedLambdaTwo_apply, sub_eq_add_neg]
  calc
    |(ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n +
        -(ArithmeticFunction.vonMangoldt n * Real.log n)|
        ≤ |(ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n| +
          |-(ArithmeticFunction.vonMangoldt n * Real.log n)| :=
      abs_add_le _ _
    _ = (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n +
          ArithmeticFunction.vonMangoldt n * Real.log n := by
      rw [abs_neg, abs_of_nonneg hconv, abs_of_nonneg hmul]

end Papers.arxiv_2302_12218
