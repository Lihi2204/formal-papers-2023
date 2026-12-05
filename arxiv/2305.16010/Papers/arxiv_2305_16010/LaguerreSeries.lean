module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v1), https://arxiv.org/abs/2305.16010v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2305_16010.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Laguerre Series Convergence, Laplace Transforms, and Positivity of the Green's Kernel

This module establishes the analytical properties of the Erlang basis `psiKernel`, the finite
Laguerre-type sums `innerLaguerreSum`, the regular Green's kernel `greenRegKernel`, and the full
Green's measure `greenMeasure` from Section 2 of Olga S. Rozanova, *"On the solution of the
Kolmogorov-Feller equation arising in the model of biological evolution"*, `arXiv:2305.16010v1`
(`Vestnik_eng.tex`, lines 175–218), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_16010.integrableOn_psiKernel_exp_neg_mul`,
  `Papers.arxiv_2305_16010.laplaceTransform_psiKernel`: exponential integrability and Laplace
  transform of the Erlang basis `Ψ_s`.
* `Papers.arxiv_2305_16010.innerLaguerreSum_mul_exp_eq_sum_psiKernel`,
  `Papers.arxiv_2305_16010.laplaceTransform_innerLaguerreSum`,
  `Papers.arxiv_2305_16010.laplaceTransform_dirac_add_innerLaguerreSum`: finite Erlang expansion
  and Laplace identity for `δ_0 + e^{-k u} innerLaguerreSum k i u`.
* `Papers.arxiv_2305_16010.abs_iteratedDeriv_innerLaguerreSum_le`,
  `Papers.arxiv_2305_16010.abs_innerLaguerreSum_le`,
  `Papers.arxiv_2305_16010.abs_deriv_innerLaguerreSum_le`: sub-exponential `e^{k u / 2}` Cauchy
  contour estimates for `innerLaguerreSum` and its spatial derivatives.
* `Papers.arxiv_2305_16010.summable_greenRegTerm`,
  `Papers.arxiv_2305_16010.greenRegKernel_zero_time`,
  `Papers.arxiv_2305_16010.abs_greenRegKernel_le_exp_half`,
  `Papers.arxiv_2305_16010.continuousOn_greenRegKernel`,
  `Papers.arxiv_2305_16010.continuousOn_greenRegKernel_space`,
  `Papers.arxiv_2305_16010.hasDerivAt_greenRegKernel_time`,
  `Papers.arxiv_2305_16010.hasDerivAt_greenRegKernel_space`,
  `Papers.arxiv_2305_16010.abs_deriv_greenRegKernel_time_le_exp_half`,
  `Papers.arxiv_2305_16010.abs_deriv_greenRegKernel_space_le_exp_half`,
  `Papers.arxiv_2305_16010.integrableOn_greenRegKernel_exp_neg_mul`: absolute convergence,
  exponential decay, continuity, and termwise differentiability of `greenRegKernel`.
* `Papers.arxiv_2305_16010.laplaceTransform_greenRegKernel`,
  `Papers.arxiv_2305_16010.greenRegKernel_eq_posSeries`,
  `Papers.arxiv_2305_16010.greenRegKernel_nonneg`,
  `Papers.arxiv_2305_16010.greenReg_nonneg`,
  `Papers.arxiv_2305_16010.integral_greenRegKernel`,
  `Papers.arxiv_2305_16010.laplaceTransform_greenReg`,
  `Papers.arxiv_2305_16010.measureLaplaceTransform_greenMeasure`,
  `Papers.arxiv_2305_16010.isProbabilityMeasure_greenMeasure`: exact Laplace transform,
  positive Bessel-type representation and nonnegativity via Lerch uniqueness, total mass
  `1 - A(t)`, and probability-measure structure of `greenMeasure`.

## Source correspondence

* `Vestnik_eng.tex`, lines 185–192 (`\label{G2}`, Eq. (5)): `laplaceTransform_psiKernel`,
  `innerLaguerreSum_mul_exp_eq_sum_psiKernel`, `laplaceTransform_dirac_add_innerLaguerreSum`.
* `Vestnik_eng.tex`, lines 176–204 (`\label{G1}`, Eq. (4) & Eq. (6)):
  `summable_greenRegTerm`, `laplaceTransform_greenRegKernel`, `greenRegKernel_nonneg`,
  `integral_greenRegKernel`, `measureLaplaceTransform_greenMeasure`,
  `isProbabilityMeasure_greenMeasure`.

## Formalization Notes

None in Section 2 series and Laplace identities; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory
open scoped Real ENNReal

/-! ### 1. Erlang Basis and Finite Laguerre Sum Laplace Transforms -/

private lemma greenSingAmp_pos (p : KFRates) (t : ℝ) : 0 < greenSingAmp p t := by
  rw [greenSingAmp_def]; exact Real.exp_pos _

private lemma exp_neg_mul_integrableOn_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ c * Real.exp (-(a * u))) (Ioi 0) :=
  IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 ha).const_mul c)
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

private lemma laplaceTransform_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (w : ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (fun u ↦ Real.exp (-(w * u)) * f i u) (Ioi 0)) :
    laplaceTransform (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, laplaceTransform (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int : IntegrableOn (fun u ↦ Real.exp (-(w * u)) • ∑ i ∈ s, f i u) (Ioi 0) := by
      rw [show (fun u ↦ Real.exp (-(w * u)) • ∑ i ∈ s, f i u) =
        fun u ↦ ∑ i ∈ s, Real.exp (-(w * u)) * f i u from funext fun _ ↦ by simp [Finset.mul_sum]]
      exact integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun u ↦ ∑ i ∈ insert a s, f i u) = f a + fun u ↦ ∑ i ∈ s, f i u from
      funext fun _ ↦ by simp [Finset.sum_insert ha],
      laplaceTransform_add (hf a (Finset.mem_insert_self a s)) hs_int, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Exponential integrability of the Erlang basis function `psiKernel k s` on `(0, ∞)` for every
transform parameter `w > -k`. -/
theorem integrableOn_psiKernel_exp_neg_mul {k w : ℝ} (hw : -k < w) (s : ℕ) :
    IntegrableOn (fun u ↦ Real.exp (-(w * u)) * psiKernel k s u) (Ioi 0) := by
  rcases s with _ | m
  · simp
  · have hwk : 0 < w + k := by linarith
    have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-((w + k) / 2 * u)) • (1 : ℝ)) (Ioi 0) := by
      simpa using exp_neg_mul_integrableOn_Ioi (half_pos hwk) 1
    refine IntegrableOn.congr_fun
      ((integrableOn_mul_pow_exp_neg_mul_of_lt (half_lt_self hwk) m hbase).const_mul
        ((1 / (Nat.factorial m : ℝ)) * k ^ (m + 1))) (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [psiKernel_succ, smul_eq_mul, mul_one]
    rw [show Real.exp (-((w + k) * u)) = Real.exp (-(w * u)) * Real.exp (-(k * u)) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

/-- One-sided Laplace transform of the Erlang basis function `psiKernel k (m + 1)` for `w > -k`. -/
theorem laplaceTransform_psiKernel {k w : ℝ} (hw : -k < w) (m : ℕ) :
    laplaceTransform (psiKernel k (m + 1)) w = (k / (w + k)) ^ (m + 1) := by
  rw [show psiKernel k (m + 1) = fun u ↦ ((1 / (Nat.factorial m : ℝ)) * k ^ (m + 1)) •
      (u ^ m * Real.exp (-(k * u))) from funext fun _ ↦ by simp [psiKernel_succ, mul_assoc],
    laplaceTransform_smul, laplaceTransform_pow_mul_exp_neg m hw, smul_eq_mul, div_pow]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac, (by linarith : w + k ≠ 0)]

/-- Expansion of the damped Laguerre sum `e^{-k u} innerLaguerreSum k i u` in the Erlang basis
`psiKernel k s u`. -/
theorem innerLaguerreSum_mul_exp_eq_sum_psiKernel (k : ℝ) (i : ℕ) (u : ℝ) :
    Real.exp (-(k * u)) * innerLaguerreSum k i u =
      ∑ s ∈ Finset.Icc 1 i, (-1 : ℝ) ^ s * (i.choose s : ℝ) * psiKernel k s u := by
  rw [innerLaguerreSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
  rw [psiKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs0]; ring

/-- One-sided Laplace transform of `u ↦ e^{-k u} innerLaguerreSum k i u` for `w > -k`. -/
theorem laplaceTransform_innerLaguerreSum {k w : ℝ} (hw : -k < w) (i : ℕ) :
    laplaceTransform (fun u ↦ Real.exp (-(k * u)) * innerLaguerreSum k i u) w =
      (w / (w + k)) ^ i - 1 := by
  rw [show (fun u ↦ Real.exp (-(k * u)) * innerLaguerreSum k i u) =
      fun u ↦ ∑ s ∈ Finset.Icc 1 i, (-1 : ℝ) ^ s * (i.choose s : ℝ) * psiKernel k s u
      from funext (innerLaguerreSum_mul_exp_eq_sum_psiKernel k i), laplaceTransform_finset_sum]
  · have hsum : (∑ s ∈ Finset.Icc 1 i,
        laplaceTransform (fun u ↦ (-1 : ℝ) ^ s * (i.choose s : ℝ) * psiKernel k s u) w) =
        ∑ s ∈ Finset.Icc 1 i, (-(k / (w + k))) ^ s * (i.choose s : ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (by have := (Finset.mem_Icc.mp hs).1; omega : s ≠ 0)
      have hsmul := laplaceTransform_smul (f := psiKernel k (m + 1))
        ((-1 : ℝ) ^ (m + 1) * (i.choose (m + 1) : ℝ)) w
      simp only [smul_eq_mul] at hsmul
      change laplaceTransform (fun x ↦ (-1 : ℝ) ^ (m + 1) * (i.choose (m + 1) : ℝ) *
        psiKernel k (m + 1) x) w = _
      rw [hsmul, laplaceTransform_psiKernel hw m, neg_eq_neg_one_mul (k / (w + k)), mul_pow]
      simp only [Nat.succ_eq_add_one]; ring
    rw [hsum]
    have hbin := add_pow (-(k / (w + k))) (1 : ℝ) i
    rw [show Finset.range (i + 1) = insert 0 (Finset.Icc 1 i) by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)] at hbin
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
    rw [show -(k / (w + k)) + 1 = w / (w + k) by field_simp [(by linarith : w + k ≠ 0)]; ring]
      at hbin
    linarith
  · intro s _
    exact IntegrableOn.congr_fun
      ((integrableOn_psiKernel_exp_neg_mul hw s).const_mul ((-1 : ℝ) ^ s * (i.choose s : ℝ)))
      (fun _ _ ↦ by ring) measurableSet_Ioi

/-- Laplace identity `ℒ{δ_0}(w) + ℒ{e^{-k ·} innerLaguerreSum k i}(w) = (w / (w + k))^i` for
`w > -k`. -/
theorem laplaceTransform_dirac_add_innerLaguerreSum {k w : ℝ} (hw : -k < w) (i : ℕ) :
    measureLaplaceTransform (Measure.dirac 0) w +
      laplaceTransform (fun u ↦ Real.exp (-(k * u)) * innerLaguerreSum k i u) w =
      (w / (w + k)) ^ i := by
  rw [measureLaplaceTransform_dirac le_rfl w, mul_zero, neg_zero, Real.exp_zero,
    laplaceTransform_innerLaguerreSum hw i]; ring

/-! ### 2. Shifted-Circle Cauchy Estimate for `innerLaguerreSum` and Its Derivatives -/

private lemma iteratedDeriv_const_mul_cexp (b a : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w ↦ b * Complex.exp (a * w)) z = b * a ^ m * Complex.exp (a * z) := by
  induction m generalizing b z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun w ↦ b * Complex.exp (a * w)) =
      fun w ↦ (b * a ^ m) * Complex.exp (a * w) from funext (ih b)]
    have h1 : HasDerivAt (fun w : ℂ ↦ a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    rw [(h1.cexp.const_mul (b * a ^ m)).deriv, pow_succ]; ring

private lemma iteratedDeriv_pow_real (d : ℕ) :
    ∀ (n : ℕ) (u : ℝ), iteratedDeriv d (fun v : ℝ ↦ v ^ n) u =
      if n < d then 0 else ((Nat.factorial n : ℝ) / (Nat.factorial (n - d) : ℝ)) * u ^ (n - d) := by
  induction d with
  | zero => intro n u; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  | succ d ih =>
    intro n u
    rw [iteratedDeriv_succ, show iteratedDeriv d (fun v : ℝ ↦ v ^ n) = fun v : ℝ ↦
      if n < d then 0 else ((Nat.factorial n : ℝ) / (Nat.factorial (n - d) : ℝ)) * v ^ (n - d)
      from funext (ih n)]
    by_cases hlt : n ≤ d
    · rcases eq_or_lt_of_le hlt with h_eq | hlt'
      · simp [h_eq]
      · simp [hlt', show n < d + 1 by omega]
    · simp only [show ¬ n < d by omega, show ¬ n < d + 1 by omega, ↓reduceIte]
      have hsub : n - d = (n - (d + 1)) + 1 := by omega
      set c := (Nat.factorial n : ℝ) / (Nat.factorial (n - d) : ℝ)
      have hd : HasDerivAt (fun v : ℝ ↦ c * v ^ (n - d))
          (c * (((n - (d + 1) + 1 : ℕ) : ℝ) * u ^ (n - (d + 1)))) u := by
        rw [hsub]; simpa using (hasDerivAt_pow ((n - (d + 1)) + 1) u).const_mul c
      rw [hd.deriv]; dsimp [c]; rw [hsub, Nat.factorial_succ, Nat.cast_mul]
      field_simp [show ((n - (d + 1) + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (d + 1)))]

private lemma iteratedDeriv_innerLaguerreSum_eq (k : ℝ) (i d : ℕ) (u : ℝ) :
    iteratedDeriv d (innerLaguerreSum k i) u =
      ∑ s ∈ Finset.Icc 1 i,
        if s - 1 < d then 0
        else (i.choose s : ℝ) * ((-1 : ℝ) ^ s / (Nat.factorial (s - 1 - d) : ℝ)) *
          k ^ s * u ^ (s - 1 - d) := by
  have hsum : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℝ), (∀ s ∈ S, ContDiff ℝ ⊤ (g s)) →
      iteratedDeriv d (fun v ↦ ∑ s ∈ S, g s v) u = ∑ s ∈ S, iteratedDeriv d (g s) u := by
    intro S g hg; classical
    induction S using Finset.induction_on with
    | empty => cases d <;> simp
    | insert a S ha ih =>
      rw [show (fun v ↦ ∑ s ∈ insert a S, g s v) = g a + fun v ↦ ∑ s ∈ S, g s v from
          funext fun _ ↦ by simp [Finset.sum_insert ha],
        iteratedDeriv_add ((hg a (Finset.mem_insert_self a S)).contDiffAt.of_le le_top)
          ((ContDiff.sum fun s hs ↦ hg s (Finset.mem_insert_of_mem hs)).contDiffAt.of_le le_top),
        Finset.sum_insert ha, ih (fun s hs ↦ hg s (Finset.mem_insert_of_mem hs))]
  rw [show innerLaguerreSum k i = fun v ↦ ∑ s ∈ Finset.Icc 1 i,
      ((i.choose s : ℝ) * ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) * k ^ s) * v ^ (s - 1)
      from funext fun _ ↦ by simp [innerLaguerreSum_def, mul_assoc],
    hsum _ _ (fun _ _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [iteratedDeriv_const_mul _ ((contDiff_id.pow (s - 1)).contDiffAt.of_le le_top),
    iteratedDeriv_pow_real]
  split_ifs with hlt
  · simp
  · field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - 1)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - 1 - d))]

private lemma shifted_circle_geom {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.sphere (c : ℂ) (c + 1 / 2)) :
    1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * c + 1 / 2 ∧ -1 / 2 ≤ z.re ∧
      ‖1 + z⁻¹‖ ≤ Real.sqrt ((c + 1) / c) := by
  have hdist : ‖z - (c : ℂ)‖ = c + 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hc_norm : ‖(c : ℂ)‖ = c := by simp [Complex.norm_real, abs_of_pos hc]
  have hlow : 1 / 2 ≤ ‖z‖ := by linarith [norm_sub_le z (c : ℂ)]
  have hupp : ‖z‖ ≤ 2 * c + 1 / 2 := by
    linarith [show ‖z‖ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ)‖ by simpa using norm_add_le (z - (c : ℂ)) (c : ℂ)]
  have hre : -1 / 2 ≤ z.re := by
    have h1 := Complex.re_le_norm ((c : ℂ) - z)
    rw [norm_sub_rev, hdist] at h1; simp only [Complex.sub_re, Complex.ofReal_re] at h1; linarith
  have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsq_sp : (z.re - c) ^ 2 + z.im ^ 2 = (c + 1 / 2) ^ 2 := by
    have hns := congrArg (· ^ 2) hdist
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at hns
    linarith
  have hsq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_z1 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hid : 2 * c * ((z.re + 1) ^ 2 + z.im ^ 2) = 2 * (c + 1) * (z.re ^ 2 + z.im ^ 2) -
      2 * ((z.re - c) ^ 2 + z.im ^ 2 - (c + 1 / 2) ^ 2) - 1 / 2 := by ring
  have hsq_le : ‖1 + z⁻¹‖ ^ 2 ≤ (c + 1) / c := by
    rw [show 1 + z⁻¹ = (z + 1) / z by field_simp [hzne], norm_div, div_pow,
      div_le_div_iff₀ (by positivity) hc, hsq_z1, hsq_z]; linarith
  exact ⟨hlow, hupp, hre, Real.le_sqrt_of_sq_le hsq_le⟩

private lemma innerLaguerreSum_iteratedDeriv_eq_circleIntegral (k u : ℝ) (i d : ℕ) {c : ℝ}
    (hc : 0 < c) :
    ((iteratedDeriv d (innerLaguerreSum k i) u : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((c : ℂ), c + 1 / 2),
          (1 + z⁻¹) ^ i *
            ((-(k : ℂ) * z) ^ d * (-(k : ℂ) * Complex.exp (-(k : ℂ) * (u : ℂ) * z))) := by
  set R : ℝ := c + 1 / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have h0_mem : (0 : ℂ) ∈ Metric.ball (c : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_left, Complex.norm_real, abs_of_pos hc, R]
  let F₀ : ℂ → ℂ := fun z ↦ -(k : ℂ) * Complex.exp (-(k : ℂ) * (u : ℂ) * z)
  let g : ℕ → ℂ → ℂ := fun s z ↦ (i.choose s : ℂ) * (z⁻¹ ^ s * ((-(k : ℂ) * z) ^ d * F₀ z))
  have hcongr : EqOn (fun z : ℂ ↦ (1 + z⁻¹) ^ i * ((-(k : ℂ) * z) ^ d * F₀ z))
      (fun z ↦ ∑ s ∈ Finset.range (i + 1), g s z) (Metric.sphere (c : ℂ) R) := fun z _ ↦ by
    dsimp only [g]; rw [add_comm (1 : ℂ) z⁻¹, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [one_pow, mul_one]; ring
  have hg_int : ∀ s ∈ Finset.range (i + 1), CircleIntegrable (g s) (c : ℂ) R := fun s _ ↦ by
    refine ContinuousOn.circleIntegrable hR.le ?_
    have hzne : ∀ z ∈ Metric.sphere (c : ℂ) R, z ≠ 0 := fun z hz ↦
      norm_pos_iff.mp (by linarith [(shifted_circle_geom hc hz).1])
    exact continuousOn_const.mul (((continuousOn_id.inv₀ hzne).pow s).mul
      (Continuous.continuousOn (by dsimp [F₀]; fun_prop)))
  rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral.integral_fun_sum hg_int,
    Finset.mul_sum]
  have hterm : ∀ s ∈ Finset.range (i + 1),
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C((c : ℂ), R), g s z) =
        if s = 0 ∨ s - 1 < d then 0
        else (i.choose s : ℂ) * ((-1 : ℂ) ^ s / (Nat.factorial (s - 1 - d) : ℂ)) *
          (k : ℂ) ^ s * (u : ℂ) ^ (s - 1 - d) := by
    intro s _
    by_cases hsd : s ≤ d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : s = 0 ∨ s - 1 < d) h]
      let H : ℂ → ℂ := fun z ↦ (i.choose s : ℂ) * ((-(k : ℂ)) ^ d * z ^ (d - s) * F₀ z)
      have hH_diff : Differentiable ℂ H := by dsimp [H, F₀]; fun_prop
      have heq_s : EqOn (g s) H (Metric.sphere (c : ℂ) R) := fun z hz ↦ by
        have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith [(shifted_circle_geom hc hz).1])
        dsimp only [g, H]
        have hinv : z⁻¹ ^ s * z ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hzne, one_pow]
        rw [mul_pow, show z ^ d = z ^ (d - s) * z ^ s by rw [← pow_add, Nat.sub_add_cancel hsd]]
        linear_combination (i.choose s : ℂ) * (-(k : ℂ)) ^ d * z ^ (d - s) * F₀ z * hinv
      rw [circleIntegral.integral_congr hR.le heq_s,
        (hH_diff.differentiableOn.mono Metric.closure_ball_subset_closedBall).diffContOnCl
          |>.circleIntegral_eq_zero hR.le, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (s = 0 ∨ s - 1 < d))]
      set n := s - 1 - d
      let H : ℂ → ℂ := fun z ↦ (i.choose s : ℂ) * ((-(k : ℂ)) ^ d * F₀ z)
      have hH_diff : Differentiable ℂ H := by dsimp [H, F₀]; fun_prop
      have heq_s : EqOn (g s) (fun z ↦ (1 / (z - 0) ^ (n + 1)) • H z)
          (Metric.sphere (c : ℂ) R) := fun z hz ↦ by
        have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith [(shifted_circle_geom hc hz).1])
        dsimp only [g, H, smul_eq_mul]
        have hinv_d : z⁻¹ ^ d * z ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hzne, one_pow]
        rw [sub_zero, show s = (n + 1) + d by omega, pow_add z⁻¹, mul_pow, one_div, ← inv_pow]
        linear_combination (i.choose (n + 1 + d) : ℂ) * z⁻¹ ^ (n + 1) *
          (-(k : ℂ)) ^ d * F₀ z * hinv_d
      rw [circleIntegral.integral_congr hR.le heq_s,
        DifferentiableOn.circleIntegral_one_div_sub_pow_smul hH_diff.differentiableOn n h0_mem,
        show H = fun z ↦ (-(i.choose s : ℂ) * (-(k : ℂ)) ^ d * (k : ℂ)) *
          Complex.exp ((-(k : ℂ) * (u : ℂ)) * z) from funext fun _ ↦ by dsimp [H, F₀]; ring,
        iteratedDeriv_const_mul_cexp, mul_zero, Complex.exp_zero, mul_one]
      simp only [smul_eq_mul]
      rw [show -(i.choose s : ℂ) * (-(k : ℂ)) ^ d * (k : ℂ) * (-(k : ℂ) * (u : ℂ)) ^ n =
          (i.choose s : ℂ) * (-1 : ℂ) ^ s * (k : ℂ) ^ s * (u : ℂ) ^ n by
        rw [show -(k : ℂ) * (u : ℂ) = (-1 : ℂ) * (k : ℂ) * (u : ℂ) by ring, mul_pow, mul_pow,
          neg_eq_neg_one_mul (k : ℂ), mul_pow, show s = d + n + 1 by omega,
          pow_add (-1 : ℂ), pow_add (-1 : ℂ), pow_one, pow_add (k : ℂ), pow_add (k : ℂ), pow_one]
        ring]
      field_simp [show (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 by
        simp [Real.pi_ne_zero, Complex.I_ne_zero], Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [Finset.sum_congr rfl hterm, show Finset.range (i + 1) = insert 0 (Finset.Icc 1 i) by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h,
    zero_add, iteratedDeriv_innerLaguerreSum_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
  by_cases hlt : s - 1 < d <;> simp [hs0, hlt]

/-- Shifted-circle Cauchy bound for the `d`-th spatial derivative of `innerLaguerreSum k i` on
`[0, ∞)` with arbitrary geometric growth base `r > 1` and sub-exponential factor `e^{k u / 2}`. -/
theorem abs_iteratedDeriv_innerLaguerreSum_le {k r u : ℝ} (hk : 0 ≤ k) (hr : 1 < r)
    (hu : 0 ≤ u) (i d : ℕ) :
    |iteratedDeriv d (innerLaguerreSum k i) u| ≤
      (1 / (r ^ 2 - 1) + 1 / 2) * k ^ (d + 1) * (2 / (r ^ 2 - 1) + 1 / 2) ^ d *
        r ^ i * Real.exp (k * u / 2) := by
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  set c : ℝ := 1 / (r ^ 2 - 1)
  have hc : 0 < c := div_pos zero_lt_one hr2
  have hsqrt : Real.sqrt ((c + 1) / c) = r := by
    rw [show (c + 1) / c = r ^ 2 by dsimp [c]; field_simp [hr2.ne']; ring,
      Real.sqrt_sq (by linarith)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real (iteratedDeriv d (innerLaguerreSum k i) u),
    innerLaguerreSum_iteratedDeriv_eq_circleIntegral k u i d hc, ← smul_eq_mul]
  set M : ℝ := k ^ (d + 1) * (2 * c + 1 / 2) ^ d * r ^ i * Real.exp (k * u / 2)
  rw [show (1 / (r ^ 2 - 1) + 1 / 2) * k ^ (d + 1) * (2 / (r ^ 2 - 1) + 1 / 2) ^ d *
      r ^ i * Real.exp (k * u / 2) = (c + 1 / 2) * M by dsimp [M, c]; ring]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by linarith)
    fun z hz ↦ ?_
  obtain ⟨_, hupp, hre, h1z⟩ := shifted_circle_geom hc hz
  rw [hsqrt] at h1z
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk,
    Complex.norm_exp]
  have hexp_le : Real.exp (-(k : ℂ) * (u : ℂ) * z).re ≤ Real.exp (k * u / 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show (-(k : ℂ) * (u : ℂ) * z).re = -(k * u) * z.re by simp [mul_assoc]]
    nlinarith [mul_nonneg hk hu]
  have hpow1 : ‖1 + z⁻¹‖ ^ i ≤ r ^ i := pow_le_pow_left₀ (norm_nonneg _) h1z i
  have hpow2 : (k * ‖z‖) ^ d ≤ (k * (2 * c + 1 / 2)) ^ d :=
    pow_le_pow_left₀ (mul_nonneg hk (norm_nonneg _)) (mul_le_mul_of_nonneg_left hupp hk) d
  calc
    ‖1 + z⁻¹‖ ^ i * ((k * ‖z‖) ^ d * (k * Real.exp (-(k : ℂ) * (u : ℂ) * z).re))
        ≤ r ^ i * ((k * (2 * c + 1 / 2)) ^ d * (k * Real.exp (k * u / 2))) := by gcongr
    _ = M := by dsimp [M]; rw [mul_pow, pow_succ]; ring

/-- Sub-exponential growth estimate for `innerLaguerreSum k i u` on `[0, ∞)` with arbitrary
geometric base `r > 1`. -/
theorem abs_innerLaguerreSum_le {k r u : ℝ} (hk : 0 ≤ k) (hr : 1 < r) (hu : 0 ≤ u) (i : ℕ) :
    |innerLaguerreSum k i u| ≤
      (1 / (r ^ 2 - 1) + 1 / 2) * k * r ^ i * Real.exp (k * u / 2) := by
  simpa using abs_iteratedDeriv_innerLaguerreSum_le hk hr hu i 0

/-- Sub-exponential growth estimate for the spatial derivative `deriv (innerLaguerreSum k i) u`
on `[0, ∞)` with arbitrary geometric base `r > 1`. -/
theorem abs_deriv_innerLaguerreSum_le {k r u : ℝ} (hk : 0 ≤ k) (hr : 1 < r) (hu : 0 ≤ u)
    (i : ℕ) :
    |deriv (innerLaguerreSum k i) u| ≤
      (1 / (r ^ 2 - 1) + 1 / 2) * k ^ 2 * (2 / (r ^ 2 - 1) + 1 / 2) *
        r ^ i * Real.exp (k * u / 2) := by
  simpa [iteratedDeriv_one] using abs_iteratedDeriv_innerLaguerreSum_le hk hr hu i 1

/-! ### 3. Polynomial Bounds on Generalized Binomial Coefficients and Series Regularity -/

private lemma ring_choose_succ_eq (α : ℝ) (n : ℕ) :
    Ring.choose α (n + 1) = (α - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) * Ring.choose α n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_zero, pow_one, smul_eq_mul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
  simp only [Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]

private lemma nat_choose_add_le_pow (M i : ℕ) : Nat.choose (M + i) i ≤ (i + 1) ^ M := by
  induction M generalizing i with
  | zero => simp
  | succ m ihm =>
    rw [← Nat.choose_symm_add (a := m + 1) (b := i), show m + 1 + i = m + i + 1 by omega]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [← Nat.add_one_mul_choose_eq (m + i) m, Nat.choose_symm_add]
    have h1 : m + i + 1 ≤ (m + 1) * (i + 1) := by nlinarith
    exact (Nat.mul_le_mul h1 (ihm i)).trans_eq (by rw [pow_succ, Nat.succ_eq_add_one]; ring)

private lemma abs_ring_choose_le_pow (α : ℝ) (i : ℕ) :
    |Ring.choose α i| ≤ ((i + 1 : ℝ) ^ (Nat.ceil |α|)) := by
  set M : ℕ := Nat.ceil |α|
  have hM : |α| ≤ (M : ℝ) := Nat.le_ceil |α|
  refine (?_ : |Ring.choose α i| ≤ (Nat.choose (M + i) i : ℝ)).trans
    (by exact_mod_cast nat_choose_add_le_pow M i)
  induction i with
  | zero => simp
  | succ n ih =>
    rw [ring_choose_succ_eq, abs_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    have hnum : |α - (n : ℝ)| ≤ ((M + n + 1 : ℕ) : ℝ) := by
      have htri := abs_sub α (n : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at htri; push_cast; linarith
    have hstepR : ((M + n + 1 : ℕ) : ℝ) * (Nat.choose (M + n) n : ℝ) =
        (Nat.choose (M + (n + 1)) (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      rw [show M + (n + 1) = M + n + 1 by omega]; exact_mod_cast Nat.add_one_mul_choose_eq (M + n) n
    calc
      |α - (n : ℝ)| / ((n + 1 : ℕ) : ℝ) * |Ring.choose α n|
          ≤ ((M + n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (Nat.choose (M + n) n : ℝ) := by gcongr
      _ = (Nat.choose (M + (n + 1)) (n + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, hstepR, mul_div_cancel_right₀ _ (by positivity)]

private lemma summable_succ_pow_mul_geometric (M : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun i : ℕ ↦ ((i + 1 : ℝ) ^ M) * q ^ i := by
  by_cases hq : q = 0
  · subst hq; refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    rw [zero_pow (by simpa using hi), mul_zero]
  · have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
    have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ M * q ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one M hnorm
    have hshift : Summable fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ M * q ^ (i + 1) :=
      (summable_nat_add_iff 1).mpr h0
    refine (hshift.mul_left q⁻¹).congr fun i ↦ ?_
    push_cast; rw [pow_succ]; field_simp [hq]

private lemma greenRegTerm_uniform_bound (p : KFRates) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ (B B_t B_u : ℕ → ℝ),
      Summable B ∧ Summable B_t ∧ Summable B_u ∧
      (∀ i, 0 ≤ B i) ∧ (∀ i, 0 ≤ B_t i) ∧ (∀ i, 0 ≤ B_u i) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, ∀ u ≥ 0, ∀ i : ℕ,
        |greenRegTerm p t u i| ≤ B i * Real.exp (p.k * u / 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, ∀ u ≥ 0, ∀ i : ℕ,
        |deriv (fun s ↦ greenRegTerm p s u i) t| ≤ B_t i * Real.exp (p.k * u / 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, ∀ u ≥ 0, ∀ i : ℕ,
        |deriv (fun v ↦ greenRegTerm p t v i) u| ≤ B_u i * Real.exp (p.k * u / 2)) := by
  set q : ℝ := 1 - Real.exp (-(p.β * t₁))
  have hq_pos : 0 < q := by
    dsimp [q]; linarith [Real.exp_lt_one_iff.mpr (by nlinarith [p.β_pos] : -(p.β * t₁) < 0)]
  have hq_lt : q < 1 := by dsimp [q]; linarith [Real.exp_pos (-(p.β * t₁))]
  set r : ℝ := 1 / Real.sqrt q
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsq_lt : Real.sqrt q < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq_pos.le hq_lt
  have hr_gt : 1 < r := (one_lt_div hsq_pos).mpr hsq_lt
  set ρ : ℝ := q * r
  have hρ_pos : 0 ≤ ρ := by dsimp [ρ, r]; positivity
  have hρ_lt : ρ < 1 := by
    rwa [show ρ = Real.sqrt q by
      dsimp [ρ, r]; rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hq_pos.le]]
  set M : ℕ := Nat.ceil |p.α|
  set C0 : ℝ := (1 / (r ^ 2 - 1) + 1 / 2) * p.k
  set C1 : ℝ := (1 / (r ^ 2 - 1) + 1 / 2) * p.k ^ 2 * (2 / (r ^ 2 - 1) + 1 / 2)
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hk_pos : 0 < p.k := p.k_pos
  have hβ_pos : 0 < p.β := p.β_pos
  let B : ℕ → ℝ := fun i ↦ C0 * ((i + 1 : ℝ) ^ M * ρ ^ i)
  let B_t : ℕ → ℝ := fun i ↦ (p.β * q⁻¹ * C0) * ((i + 1 : ℝ) ^ (M + 1) * ρ ^ i)
  let B_u : ℕ → ℝ := fun i ↦ C1 * ((i + 1 : ℝ) ^ M * ρ ^ i)
  have habs_e : ∀ t ∈ Icc (0 : ℝ) t₁, |Real.exp (-(p.β * t)) - 1| ≤ q := fun t ht ↦ by
    have hle1 : Real.exp (-(p.β * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hge : Real.exp (-(p.β * t₁)) ≤ Real.exp (-(p.β * t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    rw [abs_of_nonpos (by linarith)]; dsimp [q]; linarith
  refine ⟨B, B_t, B_u,
    (summable_succ_pow_mul_geometric M hρ_pos hρ_lt).mul_left C0,
    (summable_succ_pow_mul_geometric (M + 1) hρ_pos hρ_lt).mul_left (p.β * q⁻¹ * C0),
    (summable_succ_pow_mul_geometric M hρ_pos hρ_lt).mul_left C1,
    fun _ ↦ by dsimp [B, C0]; positivity, fun _ ↦ by dsimp [B_t, C0]; positivity,
    fun _ ↦ by dsimp [B_u, C1]; positivity, ?_, ?_, ?_⟩
  · intro t ht u hu i; rcases i with _ | m
    · simp only [greenRegTerm_zero, abs_zero]; dsimp [B, C0]; positivity
    · rw [greenRegTerm_succ, abs_mul, abs_mul, abs_pow]
      have h1 := habs_e t ht; have h2 := abs_ring_choose_le_pow p.α (m + 1)
      have h3 := abs_innerLaguerreSum_le p.k_pos.le hr_gt hu (m + 1)
      have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
      calc |Ring.choose p.α (m + 1)| * |Real.exp (-(p.β * t)) - 1| ^ (m + 1) *
            |innerLaguerreSum p.k (m + 1) u|
          ≤ (((m + 1 : ℕ) + 1 : ℝ) ^ M) * q ^ (m + 1) *
              (C0 * r ^ (m + 1) * Real.exp (p.k * u / 2)) := by gcongr
        _ = B (m + 1) * Real.exp (p.k * u / 2) := by dsimp [B, ρ]; rw [mul_pow]; push_cast; ring
  · intro t ht u hu i; rcases i with _ | m
    · rw [show (fun s ↦ greenRegTerm p s u 0) = fun _ ↦ 0 from funext fun _ ↦ greenRegTerm_zero ..,
        deriv_const, abs_zero]; dsimp [B_t, C0]; positivity
    · have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(p.β * s)) - 1)
          (-(p.β * Real.exp (-(p.β * t)))) t := by
        have h0 : HasDerivAt (fun s : ℝ ↦ p.β * s) p.β t := by
          simpa using (hasDerivAt_id t).const_mul p.β
        simpa [mul_comm] using h0.neg.exp.sub_const 1
      have hd_pow : HasDerivAt
          (fun s : ℝ ↦ (Ring.choose p.α (m + 1) * innerLaguerreSum p.k (m + 1) u) *
            (Real.exp (-(p.β * s)) - 1) ^ (m + 1))
          ((Ring.choose p.α (m + 1) * innerLaguerreSum p.k (m + 1) u) *
            (((m + 1 : ℕ) : ℝ) * (Real.exp (-(p.β * t)) - 1) ^ m *
              (-(p.β * Real.exp (-(p.β * t)))))) t := by
        simpa using (hd_exp.pow (m + 1)).const_mul _
      rw [show (fun s ↦ greenRegTerm p s u (m + 1)) = fun s ↦
          (Ring.choose p.α (m + 1) * innerLaguerreSum p.k (m + 1) u) *
            (Real.exp (-(p.β * s)) - 1) ^ (m + 1) from
            funext fun _ ↦ by rw [greenRegTerm_succ]; ring,
        hd_pow.deriv, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hβ_pos,
        abs_of_pos (Real.exp_pos _), abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
      have h1 := habs_e t ht; have h2 := abs_ring_choose_le_pow p.α (m + 1)
      have h3 := abs_innerLaguerreSum_le p.k_pos.le hr_gt hu (m + 1)
      have hexp1 : Real.exp (-(p.β * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
      have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
      calc |Ring.choose p.α (m + 1)| * |innerLaguerreSum p.k (m + 1) u| *
            (((m + 1 : ℕ) : ℝ) * |Real.exp (-(p.β * t)) - 1| ^ m * (p.β * Real.exp (-(p.β * t))))
          ≤ (((m + 1 : ℕ) + 1 : ℝ) ^ M) * (C0 * r ^ (m + 1) * Real.exp (p.k * u / 2)) *
              (((m + 1 : ℕ) + 1 : ℝ) * q ^ m * (p.β * 1)) := by gcongr
        _ = B_t (m + 1) * Real.exp (p.k * u / 2) := by
          dsimp [B_t, ρ]
          rw [show q ^ m = q⁻¹ * q ^ (m + 1) by rw [pow_succ]; field_simp [hq_pos.ne'],
            mul_pow, pow_succ (((m + 1 : ℕ) + 1 : ℝ)) M]; push_cast; ring
  · intro t ht u hu i; rcases i with _ | m
    · rw [show (fun v ↦ greenRegTerm p t v 0) = fun _ ↦ 0 from funext fun _ ↦ greenRegTerm_zero ..,
        deriv_const, abs_zero]; dsimp [B_u, C1]; positivity
    · rw [show (fun v ↦ greenRegTerm p t v (m + 1)) = fun v ↦
          (Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1)) *
            innerLaguerreSum p.k (m + 1) v from funext fun _ ↦ greenRegTerm_succ ..,
        deriv_const_mul_field', abs_mul, abs_mul, abs_pow]
      have h1 := habs_e t ht; have h2 := abs_ring_choose_le_pow p.α (m + 1)
      have h3 := abs_deriv_innerLaguerreSum_le p.k_pos.le hr_gt hu (m + 1)
      have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
      calc |Ring.choose p.α (m + 1)| * |Real.exp (-(p.β * t)) - 1| ^ (m + 1) *
            |deriv (innerLaguerreSum p.k (m + 1)) u|
          ≤ (((m + 1 : ℕ) + 1 : ℝ) ^ M) * q ^ (m + 1) *
              (C1 * r ^ (m + 1) * Real.exp (p.k * u / 2)) := by gcongr
        _ = B_u (m + 1) * Real.exp (p.k * u / 2) := by dsimp [B_u, ρ]; rw [mul_pow]; push_cast; ring

/-- Absolute summability of the Laguerre series terms `greenRegTerm p t u i` for all `t ≥ 0` and
`u ≥ 0`. -/
theorem summable_greenRegTerm (p : KFRates) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Summable (greenRegTerm p t u) := by
  obtain ⟨B, _, _, hB, _, _, _, _, _, hbound, _, _⟩ :=
    greenRegTerm_uniform_bound p (t₁ := t + 1) (by linarith)
  exact Summable.of_norm_bounded (hB.mul_right (Real.exp (p.k * u / 2))) fun i ↦ by
    rw [Real.norm_eq_abs]; exact hbound t ⟨ht, by linarith⟩ u hu i

/-- At `t = 0`, the regular Green's kernel `greenRegKernel p 0 u` vanishes identically. -/
theorem greenRegKernel_zero_time (p : KFRates) (u : ℝ) : greenRegKernel p 0 u = 0 := by
  rw [greenRegKernel_def]
  split_ifs with hu
  · rw [show greenRegTerm p 0 u = fun _ ↦ 0 from funext fun i ↦ by rcases i with _ | m <;> simp,
      tsum_zero, mul_zero]
  · rfl

private lemma abs_tsum_le_mul_exp {f B : ℕ → ℝ} {c : ℝ} (hB : Summable B)
    (hfb : ∀ i, |f i| ≤ B i * c) : |∑' i, f i| ≤ (∑' i, B i) * c := by
  have hf : Summable f := Summable.of_norm_bounded (hB.mul_right c) fun i ↦ by
    rw [Real.norm_eq_abs]; exact hfb i
  have h1 : |∑' i, f i| ≤ ∑' i, |f i| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf.norm
  refine h1.trans ?_
  rw [← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun i ↦ by simpa [Real.norm_eq_abs] using hfb i)
    hf.norm (hB.mul_right c)

private lemma exp_neg_mul_exp_half (k u : ℝ) :
    Real.exp (-(k * u)) * Real.exp (k * u / 2) = Real.exp (-(k * u / 2)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Uniform exponential decay `|greenRegKernel p t u| ≤ C * e^{-k u / 2}` for `t ∈ [t₀, t₁]` and
`u ≥ 0`. -/
theorem abs_greenRegKernel_le_exp_half (p : KFRates) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ u ≥ 0, |greenRegKernel p t u| ≤ C * Real.exp (-(p.k * u / 2)) := by
  obtain ⟨B, _, _, hB, _, _, hB0, _, _, hbound, _, _⟩ :=
    greenRegTerm_uniform_bound p (t₁ := t₁ + 1) (by linarith)
  have hBsum_nn : 0 ≤ ∑' i, B i := tsum_nonneg hB0
  refine ⟨(∑' i, B i) + 1, by linarith, fun t ht u hu ↦ ?_⟩
  rw [greenRegKernel_of_nonneg p t hu, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htsum := abs_tsum_le_mul_exp hB
    (fun i ↦ hbound t ⟨ht₀.trans ht.1, by linarith [ht.2]⟩ u hu i)
  calc Real.exp (-(p.k * u)) * |∑' i, greenRegTerm p t u i|
      ≤ Real.exp (-(p.k * u)) * ((∑' i, B i) * Real.exp (p.k * u / 2)) := by gcongr
    _ = (∑' i, B i) * Real.exp (-(p.k * u / 2)) := by rw [← exp_neg_mul_exp_half]; ring
    _ ≤ ((∑' i, B i) + 1) * Real.exp (-(p.k * u / 2)) := by gcongr; linarith

private lemma continuous_innerLaguerreSum (k : ℝ) (i : ℕ) : Continuous (innerLaguerreSum k i) := by
  rw [show innerLaguerreSum k i = fun v ↦ ∑ s ∈ Finset.Icc 1 i,
    (i.choose s : ℝ) * ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) * k ^ s * v ^ (s - 1)
    from funext (innerLaguerreSum_def k i)]
  fun_prop

/-- Joint continuity of `(t, u) ↦ greenRegKernel p t u` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_greenRegKernel (p : KFRates) :
    ContinuousOn (fun q : ℝ × ℝ ↦ greenRegKernel p q.1 q.2) (Ici 0 ×ˢ Ici 0) := by
  intro ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩
  have ht₀' : 0 ≤ t₀ := ht₀
  have hu₀' : 0 ≤ u₀ := hu₀
  set T : ℝ := t₀ + 1; set U : ℝ := u₀ + 1
  obtain ⟨B, _, _, hB, _, _, hB0, _, _, hbound, _, _⟩ :=
    greenRegTerm_uniform_bound p (t₁ := T) (by dsimp [T]; linarith)
  have hsum_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ∑' i : ℕ, greenRegTerm p q.1 q.2 i)
      (Icc 0 T ×ˢ Icc 0 U) := by
    refine continuousOn_tsum (u := fun i ↦ B i * Real.exp (p.k * U / 2))
      (fun i ↦ ?_) (hB.mul_right _) (fun i q hq ↦ ?_)
    · rcases i with _ | m
      · simp only [greenRegTerm_zero]; exact continuousOn_const
      · simp only [greenRegTerm_succ]
        exact ((continuous_const.mul (by fun_prop)).mul
          ((continuous_innerLaguerreSum p.k (m + 1)).comp continuous_snd)).continuousOn
    · rw [Real.norm_eq_abs]; refine (hbound q.1 hq.1 q.2 hq.2.1 i).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [p.k_pos, hq.2.2])) (hB0 i)
  have hfull : ContinuousOn (fun q : ℝ × ℝ ↦ greenRegKernel p q.1 q.2) (Icc 0 T ×ˢ Icc 0 U) :=
    ((Continuous.continuousOn (by fun_prop)).mul hsum_cont).congr
      fun q hq ↦ greenRegKernel_of_nonneg p q.1 hq.2.1
  have hnhds : Icc 0 T ×ˢ Icc 0 U ∈ 𝓝[Ici 0 ×ˢ Ici 0] (t₀, u₀) := by
    refine mem_nhdsWithin.mpr ⟨Iio T ×ˢ Iio U, isOpen_Iio.prod isOpen_Iio,
      ⟨by change t₀ < T; dsimp [T]; linarith, by change u₀ < U; dsimp [U]; linarith⟩, ?_⟩
    rintro ⟨t, u⟩ ⟨⟨htT, huU⟩, ⟨ht0, hu0⟩⟩; exact ⟨⟨ht0, htT.le⟩, ⟨hu0, huU.le⟩⟩
  exact (hfull (t₀, u₀) ⟨⟨ht₀', by dsimp [T]; linarith⟩, ⟨hu₀', by dsimp [U]; linarith⟩⟩)
    |>.mono_of_mem_nhdsWithin hnhds

/-- Continuity of `u ↦ greenRegKernel p t u` on `[0, ∞)` for every `t ≥ 0`. -/
theorem continuousOn_greenRegKernel_space (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (greenRegKernel p t) (Ici 0) :=
  (continuousOn_greenRegKernel p).comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hu ↦ ⟨ht, hu⟩

/-- Termwise time differentiability of `t ↦ greenRegKernel p t u` at every `t > 0`, `u ≥ 0`. -/
theorem hasDerivAt_greenRegKernel_time (p : KFRates) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    HasDerivAt (fun s ↦ greenRegKernel p s u)
      (Real.exp (-(p.k * u)) * ∑' i : ℕ, deriv (fun s ↦ greenRegTerm p s u i) t) t := by
  set T : ℝ := t + 1
  obtain ⟨_, B_t, _, _, hBt, _, _, _, _, _, hbound_t, _⟩ :=
    greenRegTerm_uniform_bound p (t₁ := T) (by dsimp [T]; linarith)
  have hdiff_each : ∀ i : ℕ, ∀ s : ℝ,
      HasDerivAt (fun r ↦ greenRegTerm p r u i) (deriv (fun r ↦ greenRegTerm p r u i) s) s := by
    intro i s; rcases i with _ | m
    · rw [show (fun r ↦ greenRegTerm p r u 0) = fun _ ↦ 0 from funext fun _ ↦ greenRegTerm_zero ..]
      exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp)
    · rw [show (fun r ↦ greenRegTerm p r u (m + 1)) = fun r ↦ Ring.choose p.α (m + 1) *
        (Real.exp (-(p.β * r)) - 1) ^ (m + 1) * innerLaguerreSum p.k (m + 1) u
        from funext fun _ ↦ greenRegTerm_succ ..]
      exact (by fun_prop : DifferentiableAt ℝ _ s).hasDerivAt
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 T)
    (u := fun i ↦ B_t i * Real.exp (p.k * u / 2)) (y₀ := t)
    (hBt.mul_right _) isOpen_Ioo isPreconnected_Ioo (fun i s _ ↦ hdiff_each i s)
    (fun i s hs ↦ by rw [Real.norm_eq_abs]; exact hbound_t s ⟨hs.1.le, hs.2.le⟩ u hu i)
    ⟨ht, by dsimp [T]; linarith⟩ (summable_greenRegTerm p ht.le hu) ⟨ht, by dsimp [T]; linarith⟩
  exact (htsum.const_mul (Real.exp (-(p.k * u)))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ greenRegKernel_of_nonneg p s hu)

/-- Termwise spatial differentiability of `u ↦ greenRegKernel p t u` at every `t ≥ 0`, `u > 0`. -/
theorem hasDerivAt_greenRegKernel_space (p : KFRates) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    HasDerivAt (greenRegKernel p t)
      (-p.k * greenRegKernel p t u +
        Real.exp (-(p.k * u)) * ∑' i : ℕ, deriv (fun v ↦ greenRegTerm p t v i) u) u := by
  set U : ℝ := u + 1
  obtain ⟨_, _, B_u, _, _, hBu, _, _, hBu0, _, _, hbound_u⟩ :=
    greenRegTerm_uniform_bound p (t₁ := t + 1) (by linarith)
  have hdiff_each : ∀ i : ℕ, ∀ v : ℝ,
      HasDerivAt (fun w ↦ greenRegTerm p t w i) (deriv (fun w ↦ greenRegTerm p t w i) v) v := by
    intro i v; rcases i with _ | m
    · rw [show (fun w ↦ greenRegTerm p t w 0) = fun _ ↦ 0 from funext fun _ ↦ greenRegTerm_zero ..]
      exact (hasDerivAt_const v (0 : ℝ)).congr_deriv (by simp)
    · rw [show (fun w ↦ greenRegTerm p t w (m + 1)) =
        fun w ↦ Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1) *
          ∑ s ∈ Finset.Icc 1 (m + 1), ((m + 1).choose s : ℝ) *
            ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) * p.k ^ s * w ^ (s - 1)
        from funext fun _ ↦ by rw [greenRegTerm_succ, innerLaguerreSum_def]]
      exact (by fun_prop : DifferentiableAt ℝ _ v).hasDerivAt
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 U)
    (u := fun i ↦ B_u i * Real.exp (p.k * U / 2)) (y₀ := u)
    (hBu.mul_right _) isOpen_Ioo isPreconnected_Ioo (fun i v _ ↦ hdiff_each i v)
    (fun i v hv ↦ by
      rw [Real.norm_eq_abs]; refine (hbound_u t ⟨ht, by linarith⟩ v hv.1.le i).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [p.k_pos, hv.2])) (hBu0 i))
    ⟨hu, by dsimp [U]; linarith⟩ (summable_greenRegTerm p ht hu.le) ⟨hu, by dsimp [U]; linarith⟩
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-(p.k * v))) (-p.k * Real.exp (-(p.k * u))) u := by
    have h0 : HasDerivAt (fun v : ℝ ↦ p.k * v) p.k u := by
      simpa using (hasDerivAt_id u).const_mul p.k
    simpa [mul_comm] using h0.neg.exp
  have hev : greenRegKernel p t =ᶠ[𝓝 u]
      fun v ↦ Real.exp (-(p.k * v)) * ∑' i : ℕ, greenRegTerm p t v i := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact greenRegKernel_of_nonneg p t hv.le
  refine ((hexp.mul htsum).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [greenRegKernel_of_nonneg p t hu.le]; ring

/-- Uniform exponential decay of the time derivative `∂_t greenRegKernel p t u` on
`[t₀, t₁] × [0, ∞)` for `0 < t₀ ≤ t₁`. -/
theorem abs_deriv_greenRegKernel_time_le_exp_half (p : KFRates) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ u ≥ 0,
      |deriv (fun s ↦ greenRegKernel p s u) t| ≤ C * Real.exp (-(p.k * u / 2)) := by
  obtain ⟨_, B_t, _, _, hBt, _, _, hBt0, _, _, hbound_t, _⟩ :=
    greenRegTerm_uniform_bound p (t₁ := t₁ + 1) (by linarith)
  have hBt_nn : 0 ≤ ∑' i, B_t i := tsum_nonneg hBt0
  refine ⟨(∑' i, B_t i) + 1, by linarith, fun t ht u hu ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  rw [(hasDerivAt_greenRegKernel_time p ht_pos hu).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htsum := abs_tsum_le_mul_exp hBt (fun i ↦ hbound_t t ⟨ht_pos.le, by linarith [ht.2]⟩ u hu i)
  calc Real.exp (-(p.k * u)) * |∑' i, deriv (fun s ↦ greenRegTerm p s u i) t|
      ≤ Real.exp (-(p.k * u)) * ((∑' i, B_t i) * Real.exp (p.k * u / 2)) := by gcongr
    _ = (∑' i, B_t i) * Real.exp (-(p.k * u / 2)) := by rw [← exp_neg_mul_exp_half]; ring
    _ ≤ ((∑' i, B_t i) + 1) * Real.exp (-(p.k * u / 2)) := by gcongr; linarith

/-- Uniform exponential decay of the spatial derivative `∂_u greenRegKernel p t u` on
`[t₀, t₁] × (0, ∞)` for `0 ≤ t₀ ≤ t₁`. -/
theorem abs_deriv_greenRegKernel_space_le_exp_half (p : KFRates) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ u > 0,
      |deriv (greenRegKernel p t) u| ≤ C * Real.exp (-(p.k * u / 2)) := by
  obtain ⟨C0, hC0, hG⟩ := abs_greenRegKernel_le_exp_half p ht₀ ht₁
  obtain ⟨_, _, B_u, _, _, hBu, _, _, hBu0, _, _, hbound_u⟩ :=
    greenRegTerm_uniform_bound p (t₁ := t₁ + 1) (by linarith)
  have hBu_nn : 0 ≤ ∑' i, B_u i := tsum_nonneg hBu0
  refine ⟨p.k * C0 + (∑' i, B_u i) + 1, by have := p.k_pos; positivity, fun t ht u hu ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₀.trans ht.1
  rw [(hasDerivAt_greenRegKernel_space p ht0 hu).deriv]
  have htsum := abs_tsum_le_mul_exp hBu (fun i ↦ hbound_u t ⟨ht0, by linarith [ht.2]⟩ u hu.le i)
  have htri := abs_add_le (-p.k * greenRegKernel p t u)
    (Real.exp (-(p.k * u)) * ∑' i, deriv (fun v ↦ greenRegTerm p t v i) u)
  rw [abs_mul, abs_neg, abs_of_pos p.k_pos, abs_mul, abs_of_pos (Real.exp_pos _)] at htri
  have h1 : p.k * |greenRegKernel p t u| ≤ p.k * C0 * Real.exp (-(p.k * u / 2)) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hG t ht u hu.le) p.k_pos.le
  have h2 : Real.exp (-(p.k * u)) * |∑' i, deriv (fun v ↦ greenRegTerm p t v i) u| ≤
      (∑' i, B_u i) * Real.exp (-(p.k * u / 2)) := by
    calc Real.exp (-(p.k * u)) * |∑' i, deriv (fun v ↦ greenRegTerm p t v i) u|
        ≤ Real.exp (-(p.k * u)) * ((∑' i, B_u i) * Real.exp (p.k * u / 2)) := by gcongr
      _ = (∑' i, B_u i) * Real.exp (-(p.k * u / 2)) := by rw [← exp_neg_mul_exp_half]; ring
  exact (htri.trans (add_le_add h1 h2)).trans
    (by nlinarith [Real.exp_pos (-(p.k * u / 2))])

/-- Exponential integrability of `u ↦ e^{-w u} greenRegKernel p t u` on `(0, ∞)` for every
`t ≥ 0` and `w > -p.k / 2`. -/
theorem integrableOn_greenRegKernel_exp_neg_mul (p : KFRates) {t w : ℝ} (ht : 0 ≤ t)
    (hw : -p.k / 2 < w) :
    IntegrableOn (fun u ↦ Real.exp (-(w * u)) * greenRegKernel p t u) (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ := abs_greenRegKernel_le_exp_half p ht le_rfl
  refine Integrable.mono' (exp_neg_mul_integrableOn_Ioi (by linarith : 0 < w + p.k / 2) C)
    (((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_greenRegKernel_space p ht).mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(w * u)) * |greenRegKernel p t u|
      ≤ Real.exp (-(w * u)) * (C * Real.exp (-(p.k * u / 2))) := by
        gcongr; exact hbound t ⟨le_rfl, le_rfl⟩ u hu.le
    _ = C * Real.exp (-((w + p.k / 2) * u)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ### 4. Exact Laplace Transform, Positive Series Representation, and Probability Measure -/

private lemma hasSum_ring_choose_mul_pow (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ Ring.choose a i * x ^ i) ((1 + x) ^ a) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hball
  rw [zero_add] at hs
  exact hs.congr_fun fun i ↦ by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

/-- Exact one-sided Laplace transform of the regular Green's kernel `greenRegKernel p t` for all
`t ≥ 0` and `w > -p.k / 2`. -/
theorem laplaceTransform_greenRegKernel (p : KFRates) {t w : ℝ} (ht : 0 ≤ t)
    (hw : -p.k / 2 < w) :
    laplaceTransform (greenRegKernel p t) w =
      ((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α - greenSingAmp p t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [show greenRegKernel p 0 = fun _ ↦ 0 from funext (greenRegKernel_zero_time p),
      laplaceTransform_zero, greenSingAmp_def]
    simp [div_self (by linarith [p.k_pos] : w + p.k ≠ 0)]
  · obtain ⟨B, _, _, hB, _, _, _, _, _, hbound, _, _⟩ :=
      greenRegTerm_uniform_bound p (t₁ := t + 1) (by linarith)
    let F : ℕ → ℝ → ℝ := fun i u ↦
      Real.exp (-(w * u)) * (Real.exp (-(p.k * u)) * greenRegTerm p t u i)
    have hwk2 : 0 < w + p.k / 2 := by linarith [p.k_pos]
    have hwk_pos : 0 < w + p.k := by linarith [p.k_pos]
    have hF_dom : ∀ i : ℕ, ∀ u ∈ Ioi (0 : ℝ), ‖F i u‖ ≤ B i * Real.exp (-((w + p.k / 2) * u)) :=
      fun i u hu ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _)]
        have hb := hbound t ⟨ht, by linarith⟩ u hu.le i
        calc Real.exp (-(w * u)) * (Real.exp (-(p.k * u)) * |greenRegTerm p t u i|)
            ≤ Real.exp (-(w * u)) * (Real.exp (-(p.k * u)) * (B i * Real.exp (p.k * u / 2))) := by
              gcongr
          _ = B i * Real.exp (-((w + p.k / 2) * u)) := by
              rw [show Real.exp (-(p.k * u)) * (B i * Real.exp (p.k * u / 2)) =
                B i * Real.exp (-(p.k * u / 2)) by rw [← exp_neg_mul_exp_half]; ring,
                mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hF_int : ∀ i : ℕ, Integrable (F i) (volume.restrict (Ioi 0)) := fun i ↦ by
      refine Integrable.mono' (exp_neg_mul_integrableOn_Ioi hwk2 (B i)) ?_
        (ae_restrict_of_forall_mem measurableSet_Ioi (hF_dom i))
      refine Continuous.aestronglyMeasurable ?_
      rcases i with _ | m
      · rw [show F 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [F]]; exact continuous_const
      · rw [show F (m + 1) = fun u ↦ Real.exp (-(w * u)) * (Real.exp (-(p.k * u)) *
          (Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1) *
            innerLaguerreSum p.k (m + 1) u)) from funext fun _ ↦ by simp [F, greenRegTerm_succ]]
        have := continuous_innerLaguerreSum p.k (m + 1); fun_prop
    have hF_sum : Summable fun i : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖F i u‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) (hB.mul_right (w + p.k / 2)⁻¹)
      refine (setIntegral_mono_on (hF_int i).norm (exp_neg_mul_integrableOn_Ioi hwk2 (B i))
        measurableSet_Ioi (hF_dom i)).trans_eq ?_
      rw [integral_const_mul, show (fun u : ℝ ↦ Real.exp (-((w + p.k / 2) * u))) =
        fun u ↦ Real.exp (-(w * u)) • Real.exp (-(p.k / 2 * u)) from
        funext fun _ ↦ by rw [smul_eq_mul, ← Real.exp_add]; congr 1; ring]
      have hlap := laplaceTransform_exp_neg (k := p.k / 2) (w := w) (by linarith)
      rw [laplaceTransform_def] at hlap
      rw [hlap]
    have htsum_eq : laplaceTransform (greenRegKernel p t) w =
        ∑' i : ℕ, ∫ u in Ioi (0 : ℝ), F i u := by
      have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(w * x)) • greenRegKernel p t x =
          ∫ x in Ioi (0 : ℝ), ∑' i : ℕ, F i x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        dsimp only [F]
        rw [smul_eq_mul, greenRegKernel_of_nonneg p t hu.le, ← tsum_mul_left, ← tsum_mul_left]
      rw [laplaceTransform_def, hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    rw [htsum_eq]
    have hterm_int : ∀ i : ℕ, ∫ u in Ioi (0 : ℝ), F i u =
        Ring.choose p.α i * (w * (Real.exp (-(p.β * t)) - 1) / (w + p.k)) ^ i -
          Ring.choose p.α i * (Real.exp (-(p.β * t)) - 1) ^ i := fun i ↦ by
      rcases i with _ | m
      · simp [show F 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [F]]
      · rw [show F (m + 1) = fun u ↦ (Ring.choose p.α (m + 1) *
            (Real.exp (-(p.β * t)) - 1) ^ (m + 1)) *
            (Real.exp (-(w * u)) * (Real.exp (-(p.k * u)) * innerLaguerreSum p.k (m + 1) u))
            from funext fun _ ↦ by dsimp only [F]; rw [greenRegTerm_succ]; ring, integral_const_mul]
        have hlap := laplaceTransform_innerLaguerreSum (k := p.k) (w := w)
          (by linarith [p.k_pos]) (m + 1)
        rw [laplaceTransform_def] at hlap; simp only [smul_eq_mul] at hlap
        rw [hlap, mul_sub, mul_one, mul_assoc,
          show (Real.exp (-(p.β * t)) - 1) ^ (m + 1) * (w / (w + p.k)) ^ (m + 1) =
            (w * (Real.exp (-(p.β * t)) - 1) / (w + p.k)) ^ (m + 1) by
            rw [← mul_pow]; congr 1; ring]
    simp_rw [hterm_int]
    set q : ℝ := Real.exp (-(p.β * t)) - 1
    set W : ℝ := w * q / (w + p.k)
    have hq_abs : |q| < 1 := by
      have he_lt1 : Real.exp (-(p.β * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [p.β_pos])
      dsimp [q]; rw [abs_of_neg (by linarith)]; linarith [Real.exp_pos (-(p.β * t))]
    have hW_abs : |W| < 1 := by
      dsimp [W]; rw [abs_div, abs_mul, abs_of_pos hwk_pos]
      have hdiv : |w| / (w + p.k) < 1 := (div_lt_one hwk_pos).mpr (by
        rcases le_or_gt 0 w with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [p.k_pos]
        · rw [abs_of_neg h0]; linarith)
      calc |w| * |q| / (w + p.k) = (|w| / (w + p.k)) * |q| := by ring
        _ ≤ 1 * |q| := by gcongr
        _ < 1 := by linarith
    rw [((hasSum_ring_choose_mul_pow p.α hW_abs).sub
      (hasSum_ring_choose_mul_pow p.α hq_abs)).tsum_eq,
      show 1 + W = (w * Real.exp (-(p.β * t)) + p.k) / (w + p.k) by
        dsimp [W, q]; field_simp [hwk_pos.ne']; ring,
      show (1 + q) ^ p.α = greenSingAmp p t by
        dsimp [q]; rw [add_sub_cancel, greenSingAmp_def, ← Real.exp_mul]; congr 1; ring]

private lemma neg_one_pow_mul_choose_neg_nonneg {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * Ring.choose (-a) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ring_choose_succ_eq, pow_succ,
      show (-1 : ℝ) ^ m * (-1) * ((-a - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) * Ring.choose (-a) m) =
        ((a + (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ m * Ring.choose (-a) m) by ring]
    exact mul_nonneg (by positivity) ih

/-- Positive Bessel-type power series representation of `greenRegKernel p t u` on `[0, ∞)` for
`t > 0`, obtained by expanding `((w e^{-β t} + k)/(w + k))^α` in powers of
`k (e^{β t} - 1) / (w + k e^{β t})` and applying Lerch uniqueness. -/
theorem greenRegKernel_eq_posSeries (p : KFRates) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    greenRegKernel p t u =
      greenSingAmp p t * Real.exp (-(p.k * Real.exp (p.β * t) * u)) *
        ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * Ring.choose (-p.α) (m + 1) *
          (p.k * (Real.exp (p.β * t) - 1)) ^ (m + 1) / (Nat.factorial m : ℝ) * u ^ m := by
  set c : ℝ := p.k * (Real.exp (p.β * t) - 1)
  set κ : ℝ := p.k * Real.exp (p.β * t)
  have he_gt1 : 1 < Real.exp (p.β * t) := Real.one_lt_exp_iff.mpr (mul_pos p.β_pos ht)
  have hc_pos : 0 < c := mul_pos p.k_pos (sub_pos.mpr he_gt1)
  have hκ_pos : 0 < κ := mul_pos p.k_pos (Real.exp_pos _)
  have hκ_sub_c : κ - c = p.k := by dsimp [c, κ]; ring
  have hA_pos : 0 < greenSingAmp p t := greenSingAmp_pos p t
  set M : ℕ := Nat.ceil |p.α|
  let a : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ (m + 1) * Ring.choose (-p.α) (m + 1) *
    c ^ (m + 1) / (Nat.factorial m : ℝ)
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun m ↦
    div_nonneg (mul_nonneg (neg_one_pow_mul_choose_neg_nonneg p.α_pos (m + 1))
      (pow_nonneg hc_pos.le _)) (Nat.cast_nonneg _)
  set c' : ℝ := c + p.k / 2
  have hc'_pos : 0 < c' := by dsimp [c']; linarith [p.k_pos]
  have hratio_lt : c / c' < 1 := (div_lt_one hc'_pos).mpr (by dsimp [c']; linarith [p.k_pos])
  obtain ⟨K, hK_pos, hK⟩ : ∃ K > 0, ∀ m : ℕ, ((m + 2 : ℝ) ^ M) * (c / c') ^ m ≤ K := by
    have hshift : Summable fun m : ℕ ↦ ((m + 2 : ℝ) ^ M) * (c / c') ^ m := by
      refine (((summable_nat_add_iff 1).mpr
        (summable_succ_pow_mul_geometric M (div_nonneg hc_pos.le hc'_pos.le) hratio_lt)).mul_left
        (c' / c)).congr fun m ↦ ?_
      push_cast; rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, pow_succ]
      field_simp [hc_pos.ne', hc'_pos.ne']
    have hts_nn : 0 ≤ ∑' m : ℕ, ((m + 2 : ℝ) ^ M) * (c / c') ^ m :=
      tsum_nonneg fun _ ↦ by positivity
    exact ⟨(∑' m : ℕ, ((m + 2 : ℝ) ^ M) * (c / c') ^ m) + 1, by linarith,
      fun m ↦ by linarith [Summable.le_tsum hshift m fun _ _ ↦ by positivity]⟩
  have ha_exp : ∀ m : ℕ, a m ≤ (K * c) * (c' ^ m / (Nat.factorial m : ℝ)) := fun m ↦ by
    have hch : (-1 : ℝ) ^ (m + 1) * Ring.choose (-p.α) (m + 1) ≤ ((m + 2 : ℝ) ^ M) := by
      have h1 := le_abs_self ((-1 : ℝ) ^ (m + 1) * Ring.choose (-p.α) (m + 1))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
      have h2 := abs_ring_choose_le_pow (-p.α) (m + 1)
      rw [abs_neg] at h2; push_cast at h2 ⊢
      exact h1.trans (by simpa [add_assoc, one_add_one_eq_two] using h2)
    have hpow : c ^ (m + 1) = c * ((c / c') ^ m * c' ^ m) := by
      rw [pow_succ', div_pow, div_mul_cancel₀ _ (pow_pos hc'_pos m).ne']
    calc a m ≤ ((m + 2 : ℝ) ^ M) * c ^ (m + 1) / (Nat.factorial m : ℝ) := by dsimp [a]; gcongr
      _ = (((m + 2 : ℝ) ^ M) * (c / c') ^ m) * c * (c' ^ m / (Nat.factorial m : ℝ)) := by
        rw [hpow]; ring
      _ ≤ K * c * (c' ^ m / (Nat.factorial m : ℝ)) := by have := hK m; gcongr
  let H : ℝ → ℝ := fun v ↦ greenSingAmp p t * Real.exp (-(κ * v)) * ∑' m : ℕ, a m * v ^ m
  have hH_cont : ContinuousOn H (Ici 0) := by
    intro v₀ hv₀; set V : ℝ := v₀ + 1
    have hc_sum : ContinuousOn (fun v : ℝ ↦ ∑' m : ℕ, a m * v ^ m) (Icc 0 V) := by
      refine continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
        ((Real.summable_pow_div_factorial (c' * V)).mul_left (K * c)) fun m v hv ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_nonneg m) (pow_nonneg hv.1 m))]
      exact (mul_le_mul (ha_exp m) (pow_le_pow_left₀ hv.1 hv.2 m) (pow_nonneg hv.1 m)
        (by positivity)).trans_eq (by rw [mul_pow]; ring)
    have hnhds : Icc 0 V ∈ 𝓝[Ici 0] v₀ :=
      mem_nhdsWithin.mpr ⟨Iio V, isOpen_Iio, by change v₀ < V; dsimp [V]; linarith,
        fun _ ⟨hvV, hv0⟩ ↦ ⟨hv0, hvV.le⟩⟩
    exact (((Continuous.continuousOn (by fun_prop)).mul hc_sum) v₀
      ⟨hv₀, by dsimp [V]; linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hH_int : IntegrableOn (fun v ↦ Real.exp (-(0 * v)) * H v) (Ioi 0) := by
    refine Integrable.mono'
      (exp_neg_mul_integrableOn_Ioi (half_pos p.k_pos) (greenSingAmp p t * (K * c)))
      (((Continuous.continuousOn (by fun_prop)).mul
        (hH_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hsumm_r := (Real.summable_pow_div_factorial (c' * v)).mul_left (K * c)
    have hle_pt : ∀ m : ℕ, a m * v ^ m ≤ (K * c) * ((c' * v) ^ m / (Nat.factorial m : ℝ)) :=
      fun m ↦ (mul_le_mul_of_nonneg_right (ha_exp m) (pow_nonneg hv.le m)).trans_eq
        (by rw [mul_pow]; ring)
    have htsum_le : ∑' m : ℕ, a m * v ^ m ≤ (K * c) * Real.exp (c' * v) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
      exact Summable.tsum_le_tsum hle_pt (Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (ha_nonneg m) (pow_nonneg hv.le m)) hle_pt hsumm_r) hsumm_r
    have hH_nn : 0 ≤ H v := mul_nonneg (mul_nonneg hA_pos.le (Real.exp_pos _).le)
      (tsum_nonneg fun m ↦ mul_nonneg (ha_nonneg m) (pow_nonneg hv.le m))
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg hH_nn]
    calc H v ≤ greenSingAmp p t * Real.exp (-(κ * v)) * ((K * c) * Real.exp (c' * v)) :=
          mul_le_mul_of_nonneg_left htsum_le (mul_nonneg hA_pos.le (Real.exp_pos _).le)
      _ = greenSingAmp p t * (K * c) * (Real.exp (-(κ * v)) * Real.exp (c' * v)) := by ring
      _ = greenSingAmp p t * (K * c) * Real.exp (-(p.k / 2 * v)) := by
          rw [← Real.exp_add]; congr 2; dsimp [c']; linarith
  have hH_lap : ∀ w > 0, laplaceTransform H w = laplaceTransform (greenRegKernel p t) w := by
    intro w hw
    rw [laplaceTransform_greenRegKernel p ht.le (by linarith [p.k_pos])]
    let G : ℕ → ℝ → ℝ := fun m v ↦
      Real.exp (-(w * v)) * (greenSingAmp p t * Real.exp (-(κ * v)) * (a m * v ^ m))
    have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Ioi 0)) := fun m ↦ by
      rw [show G m = fun v ↦ (greenSingAmp p t * a m * (Nat.factorial m : ℝ) / κ ^ (m + 1)) *
          (Real.exp (-(w * v)) * psiKernel κ (m + 1) v) from funext fun v ↦ by
        dsimp only [G]; rw [psiKernel_succ]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), (pow_pos hκ_pos (m + 1)).ne']]
      exact (integrableOn_psiKernel_exp_neg_mul (by linarith : -κ < w) (m + 1)).const_mul _
    have hG_eval : ∀ m : ℕ, ∫ v in Ioi (0 : ℝ), G m v =
        greenSingAmp p t * ((-1 : ℝ) ^ (m + 1) * Ring.choose (-p.α) (m + 1) *
          (c / (w + κ)) ^ (m + 1)) := fun m ↦ by
      rw [show G m = fun v ↦ (greenSingAmp p t * a m) *
          (Real.exp (-(w * v)) * (v ^ m * Real.exp (-(κ * v)))) from
          funext fun _ ↦ by dsimp only [G]; ring, integral_const_mul]
      have hlap := laplaceTransform_pow_mul_exp_neg m (k := κ) (w := w) (by linarith)
      rw [laplaceTransform_def] at hlap; simp only [smul_eq_mul] at hlap
      rw [hlap, div_pow]; dsimp only [a]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), (by linarith : w + κ ≠ 0)]
    have hy_abs : |-(c / (w + κ))| < 1 := by
      rw [abs_neg, abs_of_pos (div_pos hc_pos (by linarith))]
      exact (div_lt_one (by linarith)).mpr (by linarith [p.k_pos])
    have hs_tail : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * Ring.choose (-p.α) (m + 1) *
        (c / (w + κ)) ^ (m + 1)) ((1 - c / (w + κ)) ^ (-p.α) - 1) := by
      have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_ring_choose_mul_pow (-p.α) hy_abs)
      simp only [Finset.sum_range_one, pow_zero, Ring.choose_zero_right, mul_one,
        sub_eq_add_neg] at h0 ⊢
      exact h0.congr_fun fun m ↦ by rw [neg_eq_neg_one_mul (c / (w + κ)), mul_pow]; ring
    have hG_sum : Summable fun m : ℕ ↦ ∫ v in Ioi (0 : ℝ), ‖G m v‖ := by
      have heq_norm : ∀ m : ℕ, ∫ v in Ioi (0 : ℝ), ‖G m v‖ = ∫ v in Ioi (0 : ℝ), G m v :=
        fun m ↦ setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ Real.norm_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hA_pos.le (Real.exp_pos _).le)
            (mul_nonneg (ha_nonneg m) (pow_nonneg hv.le m))))
      simp_rw [heq_norm, hG_eval]; exact (hs_tail.mul_left (greenSingAmp p t)).summable
    have hcongr_G : ∫ x in Ioi (0 : ℝ), Real.exp (-(w * x)) • H x =
        ∫ x in Ioi (0 : ℝ), ∑' m : ℕ, G m x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp only [H, G]; rw [smul_eq_mul, ← tsum_mul_left, ← tsum_mul_left]
    rw [laplaceTransform_def, hcongr_G, ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
    simp_rw [hG_eval]; rw [(hs_tail.mul_left (greenSingAmp p t)).tsum_eq]
    have hwκ : 0 < w + κ := by linarith
    have hwk : 0 < w + p.k := by linarith [p.k_pos]
    rw [show 1 - c / (w + κ) = (w + p.k) / (w + κ) by
        rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hwκ.ne']; linarith [hκ_sub_c],
      Real.rpow_neg (div_pos hwk hwκ).le, ← Real.inv_rpow (div_pos hwk hwκ).le, inv_div,
      mul_sub, mul_one, show greenSingAmp p t = (Real.exp (-(p.β * t))) ^ p.α by
        rw [greenSingAmp_def, ← Real.exp_mul]; congr 1; ring,
      ← Real.mul_rpow (Real.exp_pos _).le (div_pos hwκ hwk).le]
    congr 2; dsimp [κ]
    have he_cancel : Real.exp (-(p.β * t)) * Real.exp (p.β * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hwk.ne']; linear_combination p.k * he_cancel
  exact laplaceTransform_injective_of_continuousOn (continuousOn_greenRegKernel_space p ht.le)
    hH_cont (integrableOn_greenRegKernel_exp_neg_mul p ht.le (by linarith [p.k_pos]))
    hH_int (fun w hw ↦ (hH_lap w hw).symm) hu

/-- Pointwise nonnegativity of the regular Green's kernel `greenRegKernel p t u` for all `t ≥ 0`
and all `u : ℝ`. -/
theorem greenRegKernel_nonneg (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    0 ≤ greenRegKernel p t u := by
  by_cases hu : 0 ≤ u
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [greenRegKernel_zero_time]
    · rw [greenRegKernel_eq_posSeries p ht_pos hu]
      have he_ge1 : 1 ≤ Real.exp (p.β * t) := Real.one_le_exp (mul_pos p.β_pos ht_pos).le
      exact mul_nonneg (mul_nonneg (greenSingAmp_pos p t).le (Real.exp_pos _).le)
        (tsum_nonneg fun m ↦ mul_nonneg
          (div_nonneg (mul_nonneg (neg_one_pow_mul_choose_neg_nonneg p.α_pos (m + 1))
            (pow_nonneg (mul_nonneg p.k_pos.le (sub_nonneg.mpr he_ge1)) _)) (Nat.cast_nonneg _))
          (pow_nonneg hu m))
  · rw [greenRegKernel_of_neg p t (not_le.mp hu)]

/-- Pointwise nonnegativity of the two-point regular Green's kernel `greenReg p t x y` for all
`t ≥ 0` and `x, y : ℝ`. -/
theorem greenReg_nonneg (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    0 ≤ greenReg p t x y := by
  rw [greenReg_def]; exact greenRegKernel_nonneg p ht _

/-- Total mass of the regular Green's kernel on `(0, ∞)` is `1 - greenSingAmp p t`. -/
theorem integral_greenRegKernel (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Ioi (0 : ℝ), greenRegKernel p t u = 1 - greenSingAmp p t := by
  have hlap := laplaceTransform_greenRegKernel p ht (w := 0) (by linarith [p.k_pos])
  rw [laplaceTransform_def] at hlap; simpa [div_self p.k_pos.ne'] using hlap

private lemma aemeasurable_greenReg (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    AEMeasurable (fun x ↦ greenReg p t x y) volume := by
  have hmeas_k : Measurable (greenRegKernel p t) := by
    rw [show greenRegKernel p t = Set.piecewise (Ici 0) (greenRegKernel p t) 0 from
        funext fun u ↦ by
      by_cases hu : 0 ≤ u
      · simp [Set.piecewise, hu]
      · simp [Set.piecewise, hu, greenRegKernel_of_neg p t (not_le.mp hu)]]
    exact ContinuousOn.measurable_piecewise (continuousOn_greenRegKernel_space p ht)
      continuousOn_const measurableSet_Ici
  rw [show (fun x ↦ greenReg p t x y) = fun x ↦ greenRegKernel p t (x - y * Real.exp (-(p.β * t)))
    from funext fun _ ↦ by simp [greenReg_def]]
  exact (hmeas_k.comp (measurable_id.sub measurable_const)).aemeasurable

/-- One-sided Laplace transform of `x ↦ greenReg p t x y` for `t ≥ 0`, `y ≥ 0`, and
`w > -p.k / 2`. -/
theorem laplaceTransform_greenReg (p : KFRates) {t y w : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hw : -p.k / 2 < w) :
    laplaceTransform (fun x ↦ greenReg p t x y) w =
      Real.exp (-(w * (y * Real.exp (-(p.β * t))))) *
        (((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α - greenSingAmp p t) := by
  set a : ℝ := y * Real.exp (-(p.β * t))
  have ha : 0 ≤ a := mul_nonneg hy (Real.exp_pos _).le
  rw [laplaceTransform_def, ← integral_indicator measurableSet_Ioi]
  have hcongr : (Set.indicator (Ioi (0 : ℝ))
      fun x ↦ Real.exp (-(w * x)) • greenReg p t x y) =ᵐ[volume]
      fun x ↦ Set.indicator (Ioi (0 : ℝ))
        (fun u ↦ Real.exp (-(w * a)) * (Real.exp (-(w * u)) * greenRegKernel p t u))
        (x + -a) := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ a} = 0)] with x hxa
    by_cases hx : a < x
    · rw [Set.indicator_of_mem (lt_of_le_of_lt ha hx),
        Set.indicator_of_mem (show 0 < x + -a by linarith), smul_eq_mul, greenReg_def,
        shiftedCoord_apply, show x + -a = x - a by ring, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · have hx_lt : x < a := lt_of_le_of_ne (not_lt.mp hx) hxa
      have hnot_mem : x + -a ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
      rw [Set.indicator_of_notMem (f := fun u ↦ Real.exp (-(w * a)) *
          (Real.exp (-(w * u)) * greenRegKernel p t u)) hnot_mem]
      by_cases hx0 : 0 < x
      · rw [Set.indicator_of_mem hx0, smul_eq_mul, greenReg_def, shiftedCoord_apply,
          greenRegKernel_of_neg p t (sub_neg.mpr hx_lt), mul_zero]
      · rw [Set.indicator_of_notMem hx0]
  rw [integral_congr_ae hcongr, integral_add_right_eq_self _ (-a),
    integral_indicator measurableSet_Ioi, integral_const_mul,
    ← laplaceTransform_greenRegKernel p ht hw, laplaceTransform_def]
  simp only [smul_eq_mul]

/-- Exact one-sided Laplace transform of the full Green's measure `greenMeasure p t y` for all
`t ≥ 0`, `y ≥ 0`, and `w > -p.k / 2`. -/
theorem measureLaplaceTransform_greenMeasure (p : KFRates) {t y w : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hw : -p.k / 2 < w) :
    measureLaplaceTransform (greenMeasure p t y) w = laplaceGreenImage p t w y := by
  set a : ℝ := y * Real.exp (-(p.β * t))
  have ha : 0 ≤ a := mul_nonneg hy (Real.exp_pos _).le
  set μ₁ : Measure ℝ := ENNReal.ofReal (greenSingAmp p t) • Measure.dirac a
  set μ₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (greenReg p t x y))
  have hint_μ₁ : Integrable (fun x : ℝ ↦ Real.exp (-(w * x))) (μ₁.restrict (Ici 0)) := by
    dsimp only [μ₁]
    rw [Measure.restrict_smul, restrict_dirac' measurableSet_Ici,
      ite_eq_left_iff.mpr fun h ↦ absurd (show a ∈ Ici 0 from ha) h]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_reg : IntegrableOn (fun x ↦ Real.exp (-(w * x)) * greenReg p t x y) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
    have hshift : Integrable (fun x ↦ Set.indicator (Ioi (0 : ℝ))
        (fun u ↦ Real.exp (-(w * a)) * (Real.exp (-(w * u)) * greenRegKernel p t u))
        (x + -a)) volume := by
      have h0 : Integrable (Set.indicator (Ioi (0 : ℝ))
          fun u ↦ Real.exp (-(w * a)) * (Real.exp (-(w * u)) * greenRegKernel p t u)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          ((integrableOn_greenRegKernel_exp_neg_mul p ht hw).const_mul _)
      exact h0.comp_add_right (-a)
    refine hshift.congr ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ a} = 0)] with x hxa
    by_cases hx : a < x
    · rw [Set.indicator_of_mem (show 0 < x + -a by linarith),
        Set.indicator_of_mem (lt_of_le_of_lt ha hx), greenReg_def, shiftedCoord_apply,
        show x + -a = x - a by ring, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · have hx_lt : x < a := lt_of_le_of_ne (not_lt.mp hx) hxa
      have hnot_mem : x + -a ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
      rw [Set.indicator_of_notMem (f := fun u ↦ Real.exp (-(w * a)) *
          (Real.exp (-(w * u)) * greenRegKernel p t u)) hnot_mem]
      by_cases hx0 : 0 < x
      · rw [Set.indicator_of_mem hx0, greenReg_def, shiftedCoord_apply,
          greenRegKernel_of_neg p t (sub_neg.mpr hx_lt), mul_zero]
      · rw [Set.indicator_of_notMem hx0]
  have hint_μ₂ : Integrable (fun x : ℝ ↦ Real.exp (-(w * x))) (μ₂.restrict (Ici 0)) := by
    dsimp only [μ₂]
    rw [restrict_withDensity measurableSet_Ici]
    change Integrable (fun x ↦ Real.exp (-(w * x)))
      ((volume.restrict (Ici 0)).withDensity (ENNReal.ofReal ∘ fun x ↦ greenReg p t x y))
    rw [integrable_withDensity_iff_integrable_smul₀'
        (ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_greenReg p ht y).restrict)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_reg.congr_fun (fun x _ ↦ ?_) measurableSet_Ici
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (greenReg_nonneg p ht x y),
      smul_eq_mul, mul_comm]
  rw [measureLaplaceTransform_def, greenMeasure_def]
  change ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) ∂(μ₁ + μ₂) = laplaceGreenImage p t w y
  rw [Measure.restrict_add, integral_add_measure hint_μ₁ hint_μ₂]
  have h1 : ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) ∂μ₁ =
      greenSingAmp p t * Real.exp (-(w * a)) := by
    dsimp only [μ₁]
    rw [Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (greenSingAmp_pos p t).le, smul_eq_mul,
      ← measureLaplaceTransform_def, measureLaplaceTransform_dirac ha w]
  have h2 : ∫ x in Ici (0 : ℝ), Real.exp (-(w * x)) ∂μ₂ =
      laplaceTransform (fun x ↦ greenReg p t x y) w := by
    dsimp only [μ₂]; rw [← measureLaplaceTransform_def]
    exact measureLaplaceTransform_withDensity (aemeasurable_greenReg p ht y)
      (Eventually.of_forall fun x ↦ greenReg_nonneg p ht x y) w
  rw [h1, h2, laplaceTransform_greenReg p ht hy hw, laplaceGreenImage_def,
    show Real.exp (-(w * a)) = Real.exp (-(y * w * Real.exp (-(p.β * t)))) by
      congr 1; dsimp [a]; ring]
  ring

/-- For all `t ≥ 0` and `y ≥ 0`, the Green's measure `greenMeasure p t y` is a Borel probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_greenMeasure (p : KFRates) {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    IsProbabilityMeasure (greenMeasure p t y) := by
  constructor
  set a : ℝ := y * Real.exp (-(p.β * t))
  have ha : 0 ≤ a := mul_nonneg hy (Real.exp_pos _).le
  have hcompl : greenMeasure p t y (Ici (0 : ℝ))ᶜ = 0 := by
    rw [greenMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ici.compl,
      Set.indicator_of_notMem (show a ∉ (Ici (0 : ℝ))ᶜ by simp [ha]), smul_zero, zero_add,
      withDensity_apply _ measurableSet_Ici.compl,
      setLIntegral_congr_fun measurableSet_Ici.compl fun x hx ↦ by
        rw [greenReg_def, greenRegKernel_of_neg p t
          (by rw [shiftedCoord_apply]; linarith [not_le.mp hx]), ENNReal.ofReal_zero],
      lintegral_zero]
  have huniv : greenMeasure p t y univ = greenMeasure p t y (Ici 0) := by
    have hadd := measure_add_measure_compl (μ := greenMeasure p t y) (s := Ici (0 : ℝ))
      measurableSet_Ici
    rw [hcompl, add_zero] at hadd; exact hadd.symm
  have hlap0 := measureLaplaceTransform_greenMeasure p ht hy (w := 0) (by linarith [p.k_pos])
  rw [measureLaplaceTransform_def, laplaceGreenImage_def] at hlap0
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_zero, zero_add, div_self p.k_pos.ne',
    Real.one_rpow, mul_one, integral_const, Measure.real, smul_eq_mul,
    Measure.restrict_apply_univ] at hlap0
  have hfin : greenMeasure p t y (Ici 0) ≠ ⊤ := by
    rw [greenMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_mem (show a ∈ Ici 0 from ha),
      Pi.one_apply, smul_eq_mul, mul_one, withDensity_apply _ measurableSet_Ici]
    refine (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩).ne
    have hint_Ioi : IntegrableOn (fun x ↦ greenReg p t x y) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have hk0 : -p.k / 2 < (0 : ℝ) := by linarith [p.k_pos]
      have h0 : Integrable (Set.indicator (Ioi (0 : ℝ)) (greenRegKernel p t)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          (by simpa using integrableOn_greenRegKernel_exp_neg_mul p ht hk0)
      refine (h0.comp_add_right (-a)).congr ?_
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ a} = 0)] with x hxa
      by_cases hx : a < x
      · rw [Set.indicator_of_mem (show 0 < x + -a by linarith),
          Set.indicator_of_mem (lt_of_le_of_lt ha hx), greenReg_def, shiftedCoord_apply,
          show x + -a = x - a by ring]
      · have hx_lt : x < a := lt_of_le_of_ne (not_lt.mp hx) hxa
        have hnot_mem : x + -a ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
        rw [Set.indicator_of_notMem (f := greenRegKernel p t) hnot_mem]
        by_cases hx0 : 0 < x
        · rw [Set.indicator_of_mem hx0, greenReg_def, shiftedCoord_apply,
            greenRegKernel_of_neg p t (sub_neg.mpr hx_lt)]
        · rw [Set.indicator_of_notMem hx0]
    have hint : IntegrableOn (fun x ↦ greenReg p t x y) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (f := fun x ↦ greenReg p t x y) (b := 0)).mpr hint_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ici 0)) hint
      (Eventually.of_forall fun x ↦ greenReg_nonneg p ht x y)]
    exact ENNReal.ofReal_lt_top
  rw [huniv, ← ENNReal.ofReal_toReal hfin, hlap0, ENNReal.ofReal_one]

end Papers.arxiv_2305_16010
