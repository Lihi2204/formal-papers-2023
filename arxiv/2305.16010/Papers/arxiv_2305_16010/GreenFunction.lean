module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.LaguerreSeries

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laplace PDE, Series Representation, and Inhomogeneous PDE for the Green's Function

Formalization of Sections 2.1–2.2 of Olga S. Rozanova, *"On the solution of the Kolmogorov-Feller
equation arising in the model of biological evolution"*, `arXiv:2305.16010v2`
(`Vestnik_eng.tex`, lines 166–207), under standard Lean axioms:

* Laplace transform of `kfOperator`, repaired Laplace PDE, initial data, and
  counterexample to the printed `+ λ k / (w + k)` term (`paper_FPL_counterexample`).
* Binomial series, Dirac weight `e^{-α β t}`, Dirac initial data,
  distribution pairing, and finite-sum truncation for `α = n ∈ ℕ`.
* Inhomogeneous Kolmogorov–Feller PDE for `greenRegKernel` and `greenReg` (`y ≥ 0`,
  `x > y e^{-β t}`) with jump-induced source `λ k A(t) e^{-k (x - y e^{-β t})}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory
open scoped Real ENNReal Distributions

/-! ### 1. Private Helpers and Uniform Series Bounds -/

private lemma exp_neg_mul_integrableOn_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ c * Real.exp (-(a * u))) (Ioi 0) :=
  IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 ha).const_mul c)
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s))) (-(a * Real.exp (-(a * t)))) t := by
  simpa [neg_mul, mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp

private lemma abs_exp_neg_sub_one_lt_one {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    |Real.exp (-(a * t)) - 1| < 1 := by
  have he1 : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [abs_of_nonpos (by linarith)]; linarith [Real.exp_pos (-(a * t))]

private lemma contDiff_innerLaguerreSum (k : ℝ) (i : ℕ) :
    ContDiff ℝ 1 (innerLaguerreSum k i) := by
  rw [show innerLaguerreSum k i = fun v ↦ ∑ s ∈ Finset.Icc 1 i, (i.choose s : ℝ) *
    ((-1 : ℝ) ^ s / (Nat.factorial (s - 1) : ℝ)) * k ^ s * v ^ (s - 1)
    from funext (innerLaguerreSum_def k i)]
  fun_prop

private lemma hasSum_ring_choose_mul_pow (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ Ring.choose a i * x ^ i) ((1 + x) ^ a) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hball
  rw [zero_add] at hs
  exact hs.congr_fun fun i ↦ by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

private lemma abs_ring_choose_le_pow (α : ℝ) (i : ℕ) :
    |Ring.choose α i| ≤ ((i + 1 : ℝ) ^ (Nat.ceil |α|)) := by
  set M : ℕ := Nat.ceil |α|; have hM : |α| ≤ (M : ℝ) := Nat.le_ceil |α|
  have hnat : ∀ (j m : ℕ), Nat.choose (m + j) j ≤ (j + 1) ^ m := fun j m ↦ by
    induction m generalizing j with
    | zero => simp
    | succ m ihm =>
      rw [← Nat.choose_symm_add (a := m + 1) (b := j), show m + 1 + j = m + j + 1 by omega]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
      rw [← Nat.add_one_mul_choose_eq (m + j) m, Nat.choose_symm_add]
      exact (Nat.mul_le_mul (by nlinarith : m + j + 1 ≤ (m + 1) * (j + 1)) (ihm j)).trans_eq
        (by simp only [Nat.succ_eq_add_one]; rw [pow_succ]; ring)
  refine (?_ : |Ring.choose α i| ≤ (Nat.choose (M + i) i : ℝ)).trans (by exact_mod_cast hnat i M)
  induction i with
  | zero => simp
  | succ n ih =>
    have hsucc : Ring.choose α (n + 1) = (α - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) * Ring.choose α n := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_zero, pow_one, smul_eq_mul, smul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul]
      simp only [Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    have hnum : |α - (n : ℝ)| ≤ ((M + n + 1 : ℕ) : ℝ) := by
      have htri := abs_sub α (n : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at htri; push_cast; linarith
    have hstep : ((M + n + 1 : ℕ) : ℝ) * (Nat.choose (M + n) n : ℝ) =
        (Nat.choose (M + (n + 1)) (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast show (M + n + 1) * Nat.choose (M + n) n =
        Nat.choose (M + (n + 1)) (n + 1) * (n + 1) from Nat.add_one_mul_choose_eq (M + n) n
    rw [hsucc, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    calc |α - (n : ℝ)| / ((n + 1 : ℕ) : ℝ) * |Ring.choose α n|
        ≤ ((M + n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (Nat.choose (M + n) n : ℝ) := by gcongr
      _ = (Nat.choose (M + (n + 1)) (n + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, hstep, mul_div_cancel_right₀ _ (by positivity)]

private lemma summable_succ_pow_mul_geometric (M : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun i : ℕ ↦ ((i + 1 : ℝ) ^ M) * q ^ i := by
  by_cases hq : q = 0
  · subst hq; exact summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
      rw [zero_pow (by simpa using hi), mul_zero]
  · have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ M * q ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one M (by rwa [Real.norm_of_nonneg hq0])
    refine (((summable_nat_add_iff 1).mpr h0).mul_left q⁻¹).congr fun i ↦ ?_
    push_cast; rw [pow_succ]; field_simp [hq]

private lemma hasDerivAt_greenRegTerm_time (p : KFRates) (t u : ℝ) (m : ℕ) :
    HasDerivAt (fun s ↦ greenRegTerm p s u (m + 1))
      (Ring.choose p.α (m + 1) * (((m + 1 : ℕ) : ℝ) * (Real.exp (-(p.β * t)) - 1) ^ m *
        (-(p.β * Real.exp (-(p.β * t))))) * innerLaguerreSum p.k (m + 1) u) t :=
  ((((((hasDerivAt_exp_neg_mul p.β t).sub_const 1).pow (m + 1)).const_mul
    (Ring.choose p.α (m + 1))).mul_const (innerLaguerreSum p.k (m + 1) u)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ greenRegTerm_succ p s u m)).congr_deriv
    (by simp only [Nat.add_sub_cancel])

private lemma greenRegTerm_deriv_uniform_bound (p : KFRates) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ (B_t B_u : ℕ → ℝ), Summable B_t ∧ Summable B_u ∧ (∀ i, 0 ≤ B_t i) ∧ (∀ i, 0 ≤ B_u i) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, ∀ u ≥ 0, ∀ i : ℕ,
        |deriv (fun s ↦ greenRegTerm p s u i) t| ≤ B_t i * Real.exp (p.k * u / 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, ∀ u ≥ 0, ∀ i : ℕ,
        |deriv (fun v ↦ greenRegTerm p t v i) u| ≤ B_u i * Real.exp (p.k * u / 2)) := by
  set q : ℝ := 1 - Real.exp (-(p.β * t₁)); have hβ_pos := p.β_pos; have hk_pos := p.k_pos
  have hq_pos : 0 < q := by
    dsimp [q]; linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(p.β * t₁) < 0)]
  have hq_lt : q < 1 := by dsimp [q]; linarith [Real.exp_pos (-(p.β * t₁))]
  set r : ℝ := 1 / Real.sqrt q; set ρ : ℝ := q * r; set M : ℕ := Nat.ceil |p.α|
  have hsq_pos := Real.sqrt_pos.mpr hq_pos
  have hr_gt : 1 < r := (one_lt_div hsq_pos).mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq_pos.le hq_lt)
  have hρ_pos : 0 ≤ ρ := by dsimp [ρ, r]; positivity
  have hρ_lt : ρ < 1 := by
    rw [show ρ = Real.sqrt q by
      dsimp [ρ, r]; rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hq_pos.le],
      ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq_pos.le hq_lt
  set C0 : ℝ := (1 / (r ^ 2 - 1) + 1 / 2) * p.k
  set C1 : ℝ := (1 / (r ^ 2 - 1) + 1 / 2) * p.k ^ 2 * (2 / (r ^ 2 - 1) + 1 / 2)
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  let B_t : ℕ → ℝ := fun i ↦ (p.β * q⁻¹ * C0) * ((i + 1 : ℝ) ^ (M + 1) * ρ ^ i)
  let B_u : ℕ → ℝ := fun i ↦ C1 * ((i + 1 : ℝ) ^ M * ρ ^ i)
  have habs_e : ∀ t ∈ Icc (0 : ℝ) t₁, |Real.exp (-(p.β * t)) - 1| ≤ q := fun t ht ↦ by
    have := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -(p.β * t) ≤ 0)
    have := Real.exp_le_exp.mpr (by nlinarith [ht.2] : -(p.β * t₁) ≤ -(p.β * t))
    rw [abs_of_nonpos (by linarith)]; dsimp [q]; linarith
  refine ⟨B_t, B_u,
    (summable_succ_pow_mul_geometric (M + 1) hρ_pos hρ_lt).mul_left (p.β * q⁻¹ * C0),
    (summable_succ_pow_mul_geometric M hρ_pos hρ_lt).mul_left C1,
    fun _ ↦ by dsimp [B_t]; positivity, fun _ ↦ by dsimp [B_u]; positivity, ?_, ?_⟩
  · intro t ht u hu i; rcases i with _ | m
    · rw [show (fun s ↦ greenRegTerm p s u 0) = fun _ ↦ 0 from
        funext fun _ ↦ greenRegTerm_zero .., deriv_const, abs_zero]; dsimp [B_t]; positivity
    · rw [(hasDerivAt_greenRegTerm_time p t u m).deriv]
      simp only [abs_mul, abs_neg, abs_pow, abs_of_pos hβ_pos, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
      have h1 := habs_e t ht; have h2 := abs_ring_choose_le_pow p.α (m + 1)
      have h3 := abs_innerLaguerreSum_le hk_pos.le hr_gt hu (m + 1)
      have hexp1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -(p.β * t) ≤ 0)
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
      calc |Ring.choose p.α (m + 1)| * (((m + 1 : ℕ) : ℝ) *
              |Real.exp (-(p.β * t)) - 1| ^ m * (p.β * Real.exp (-(p.β * t)))) *
              |innerLaguerreSum p.k (m + 1) u|
          ≤ (((m + 1 : ℕ) + 1 : ℝ) ^ M) * (((m + 1 : ℕ) + 1 : ℝ) * q ^ m * (p.β * 1)) *
              (C0 * r ^ (m + 1) * Real.exp (p.k * u / 2)) := by gcongr
        _ = B_t (m + 1) * Real.exp (p.k * u / 2) := by
          dsimp [B_t, ρ]
          rw [show q ^ m = q⁻¹ * q ^ (m + 1) by rw [pow_succ]; field_simp [hq_pos.ne'],
            mul_pow, pow_succ (((m + 1 : ℕ) + 1 : ℝ)) M]; push_cast; ring
  · intro t ht u hu i; rcases i with _ | m
    · rw [show (fun v ↦ greenRegTerm p t v 0) = fun _ ↦ 0 from
        funext fun _ ↦ greenRegTerm_zero .., deriv_const, abs_zero]; dsimp [B_u]; positivity
    · rw [show (fun v ↦ greenRegTerm p t v (m + 1)) = fun v ↦
          (Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1)) *
            innerLaguerreSum p.k (m + 1) v from funext fun _ ↦ greenRegTerm_succ ..,
        deriv_const_mul_field', abs_mul, abs_mul, abs_pow]
      have h1 := habs_e t ht; have h2 := abs_ring_choose_le_pow p.α (m + 1)
      have h3 := abs_deriv_innerLaguerreSum_le hk_pos.le hr_gt hu (m + 1)
      calc |Ring.choose p.α (m + 1)| * |Real.exp (-(p.β * t)) - 1| ^ (m + 1) *
              |deriv (innerLaguerreSum p.k (m + 1)) u|
          ≤ (((m + 1 : ℕ) + 1 : ℝ) ^ M) * q ^ (m + 1) *
              (C1 * r ^ (m + 1) * Real.exp (p.k * u / 2)) := by gcongr
        _ = B_u (m + 1) * Real.exp (p.k * u / 2) := by
          dsimp [B_u, ρ]; rw [mul_pow]; push_cast; ring

private lemma expJumpIntegral_eqOn_posConvolution (k : ℝ) (f : ℝ → ℝ) :
    EqOn (expJumpIntegral k f)
      (posConvolution f (fun z ↦ Real.exp (-(k * z))) (ContinuousLinearMap.mul ℝ ℝ) volume)
      (Ioi 0) := fun x hx ↦ by
  rw [expJumpIntegral_def, posConvolution, indicator_of_mem hx,
    intervalIntegral.integral_of_le hx.le]; rfl

/-! ### 2. Forward Laplace Transform of `kfOperator` -/

/-- Forward Laplace transform of `kfOperator p f` at `w > max w₀ (-p.k)`. -/
theorem laplaceTransform_kfOperator (p : KFRates) {f f' : ℝ → ℝ} {w₀ w : ℝ}
    (hw₀ : w₀ < w) (hwk : -p.k < w)
    (hzero : Tendsto (fun x : ℝ ↦ x * f x) (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf_int : IntegrableOn (fun x ↦ Real.exp (-(w₀ * x)) * f x) (Ioi 0))
    (hderiv_int : IntegrableOn (fun x ↦ Real.exp (-(w * x)) * (f x + x * f' x)) (Ioi 0))
    (htop : Tendsto (fun x ↦ Real.exp (-(w * x)) * (x * f x)) atTop (𝓝 0)) :
    laplaceTransform (kfOperator p f) w =
      -p.β * w * deriv (laplaceTransform f) w -
        (p.rate * w / (w + p.k)) * laplaceTransform f w := by
  have hfw_int := integrableOn_exp_neg_mul_of_le hw₀.le hf_int
  have hxf_int : IntegrableOn (fun x ↦ Real.exp (-(w * x)) • (x • f x)) (Ioi 0) :=
    (integrableOn_mul_pow_exp_neg_mul_of_lt hw₀ 1 hf_int).congr_fun
      (fun x _ ↦ by simp only [pow_one, smul_eq_mul]; ring) measurableSet_Ioi
  have hdlap := hasDerivAt_laplaceTransform hw₀ hf_int
  have h_ibp := laplaceTransform_deriv_mul_id hzero hderiv hxf_int hderiv_int htop
  simp only [smul_eq_mul] at h_ibp hdlap
  have hdrift_eq : EqOn (fun x ↦ deriv (fun u ↦ p.β * u * f u) x)
      (fun x ↦ p.β * (f x + x * f' x)) (Ioi 0) := fun x hx ↦
    ((((hasDerivAt_id x).const_mul p.β).mul (hderiv x hx)).congr_deriv (by simp; ring)).deriv
  have hdrift_int : IntegrableOn
      (fun x ↦ Real.exp (-(w * x)) * deriv (fun u ↦ p.β * u * f u) x) (Ioi 0) :=
    IntegrableOn.congr_fun (hderiv_int.const_mul p.β)
      (fun x hx ↦ by have h := hdrift_eq hx; dsimp only at h; rw [h]; ring) measurableSet_Ioi
  have hdrift_lap : laplaceTransform (fun x ↦ deriv (fun u ↦ p.β * u * f u) x) w =
      -p.β * w * deriv (laplaceTransform f) w := by
    rw [laplaceTransform_congr hdrift_eq,
      show (fun x ↦ p.β * (f x + x * f' x)) = fun x ↦ p.β • (f x + x * f' x) from rfl,
      laplaceTransform_smul, h_ibp, hdlap.deriv]; simp only [smul_eq_mul]; ring
  have hexp_int : IntegrableOn (fun x ↦ Real.exp (-(w * x)) * Real.exp (-(p.k * x))) (Ioi 0) :=
    IntegrableOn.congr_fun (exp_neg_mul_integrableOn_Ioi (by linarith : 0 < w + p.k) 1)
      (fun x _ ↦ by rw [one_mul, ← Real.exp_add]; congr 1; ring) measurableSet_Ioi
  have hconv_int : IntegrableOn (fun x ↦ Real.exp (-(w * x)) * expJumpIntegral p.k f x)
      (Ioi 0) := IntegrableOn.congr_fun (integrableOn_posConvolution_exp_neg_mul
    (ContinuousLinearMap.mul ℝ ℝ) hfw_int hexp_int)
      (fun x hx ↦ by simp only [smul_eq_mul, expJumpIntegral_eqOn_posConvolution p.k f hx])
      measurableSet_Ioi
  have hj_int : IntegrableOn (fun x ↦
      Real.exp (-(w * x)) * (p.rate * (p.k * expJumpIntegral p.k f x - f x))) (Ioi 0) :=
    IntegrableOn.congr_fun (((hconv_int.const_mul p.k).sub hfw_int).const_mul p.rate)
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hconv_lap : laplaceTransform (expJumpIntegral p.k f) w =
      laplaceTransform f w * (w + p.k)⁻¹ := by
    rw [show expJumpIntegral p.k f = fun x ↦ ∫ z in Ioc (0 : ℝ) x,
        f z * Real.exp (-(p.k * (x - z))) from funext (expJumpIntegral_def p.k f),
      laplaceTransform_posConvolution_mul hfw_int hexp_int, laplaceTransform_exp_neg hwk]
  have hconv_int_k : IntegrableOn
      (fun x ↦ Real.exp (-(w * x)) • (p.k • expJumpIntegral p.k f x)) (Ioi 0) :=
    IntegrableOn.congr_fun (hconv_int.const_mul p.k) (fun _ _ ↦ by simp only [smul_eq_mul]; ring)
      measurableSet_Ioi
  have hj_lap : laplaceTransform (fun x ↦ p.rate * (p.k * expJumpIntegral p.k f x - f x)) w =
      -(p.rate * w / (w + p.k)) * laplaceTransform f w := by
    rw [show (fun x ↦ p.rate * (p.k * expJumpIntegral p.k f x - f x)) =
        fun x ↦ p.rate • ((fun z ↦ p.k • expJumpIntegral p.k f z) - f) x from rfl,
      laplaceTransform_smul, laplaceTransform_sub hconv_int_k hfw_int,
      laplaceTransform_smul, smul_eq_mul, smul_eq_mul, hconv_lap]
    field_simp [(by linarith : w + p.k ≠ 0)]; ring
  rw [show kfOperator p f = (fun x ↦ deriv (fun u ↦ p.β * u * f u) x) +
      fun x ↦ p.rate * (p.k * expJumpIntegral p.k f x - f x) from funext (kfOperator_def p f),
    laplaceTransform_add hdrift_int hj_int, hdrift_lap, hj_lap]; ring

/-! ### 3. Repaired Laplace PDE and Erratum Counterexample -/

private lemma laplaceGreenImage_base_pos (p : KFRates) {t w : ℝ} (ht : 0 ≤ t) (hw : -p.k < w) :
    0 < (w * Real.exp (-(p.β * t)) + p.k) / (w + p.k) := by
  refine div_pos ?_ (by linarith)
  rcases le_or_gt 0 w with hw0 | hw0
  · nlinarith [Real.exp_pos (-(p.β * t)), p.k_pos]
  · nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [p.β_pos] : -(p.β * t) ≤ 0)]

private lemma laplaceGreenImage_num_ne_zero (p : KFRates) {t w : ℝ} (ht : 0 ≤ t) (hw : -p.k < w) :
    w * Real.exp (-(p.β * t)) + p.k ≠ 0 := by
  have := mul_pos (laplaceGreenImage_base_pos p ht hw) (by linarith : 0 < w + p.k)
  rw [div_mul_cancel₀ _ (by linarith)] at this; exact this.ne'

/-- Exact time derivative of `laplaceGreenImage p t w y` for `t ≥ 0` and `w > -p.k`. -/
theorem hasDerivAt_laplaceGreenImage_time (p : KFRates) {t w : ℝ} (ht : 0 ≤ t) (hw : -p.k < w)
    (y : ℝ) :
    HasDerivAt (fun s ↦ laplaceGreenImage p s w y)
      ((-(p.rate * w * Real.exp (-(p.β * t)) / (w * Real.exp (-(p.β * t)) + p.k)) +
        p.β * y * w * Real.exp (-(p.β * t))) * laplaceGreenImage p t w y) t := by
  set e : ℝ := Real.exp (-(p.β * t)); set Q : ℝ := (w * e + p.k) / (w + p.k)
  set E : ℝ := Real.exp (-(y * w * e))
  have hQ_pos := laplaceGreenImage_base_pos p ht hw
  have hnum0 : w * e + p.k ≠ 0 := laplaceGreenImage_num_ne_zero p ht hw
  have he := hasDerivAt_exp_neg_mul p.β t
  have hQp := (((he.const_mul w).add_const p.k).div_const (w + p.k)).rpow_const (p := p.α)
    (Or.inl hQ_pos.ne')
  have hE : HasDerivAt (fun s ↦ Real.exp (-(y * w * Real.exp (-(p.β * s)))))
      (-(y * w * (-p.β * e)) * E) t :=
    (((he.const_mul (-(y * w))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).exp).congr_deriv (by simp [E, e]; ring)
  refine ((hQp.mul hE).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Pi.mul_apply]; rw [laplaceGreenImage_def])).congr_deriv ?_
  rw [laplaceGreenImage_def, Real.rpow_sub hQ_pos, Real.rpow_one, ← p.α_mul_β]
  dsimp only [Q, e, E]; field_simp [(by linarith : w + p.k ≠ 0), hnum0]

/-- Exact `w`-derivative of `laplaceGreenImage p t w y` for `t ≥ 0` and `w > -p.k`. -/
theorem hasDerivAt_laplaceGreenImage_w (p : KFRates) {t w : ℝ} (ht : 0 ≤ t) (hw : -p.k < w)
    (y : ℝ) :
    HasDerivAt (fun u ↦ laplaceGreenImage p t u y)
      ((p.α * p.k * (Real.exp (-(p.β * t)) - 1) /
          ((w + p.k) * (w * Real.exp (-(p.β * t)) + p.k)) -
        y * Real.exp (-(p.β * t))) * laplaceGreenImage p t w y) w := by
  set e : ℝ := Real.exp (-(p.β * t)); set Q : ℝ := (w * e + p.k) / (w + p.k)
  set E : ℝ := Real.exp (-(y * w * e))
  have hQ_pos := laplaceGreenImage_base_pos p ht hw; have hwk0 : w + p.k ≠ 0 := by linarith
  have hnum0 : w * e + p.k ≠ 0 := laplaceGreenImage_num_ne_zero p ht hw
  have hQ : HasDerivAt (fun u : ℝ ↦ (u * e + p.k) / (u + p.k))
      ((1 * e * (w + p.k) - (w * e + p.k) * 1) / (w + p.k) ^ 2) w :=
    (((hasDerivAt_id w).mul_const e).add_const p.k).div ((hasDerivAt_id w).add_const p.k) hwk0
  have hE : HasDerivAt (fun u : ℝ ↦ Real.exp (-(y * u * e))) (-(y * e) * E) w :=
    ((((hasDerivAt_id w).const_mul (-(y * e))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)).exp).congr_deriv (by simp [E]; ring)
  refine (((hQ.rpow_const (p := p.α) (Or.inl hQ_pos.ne')).mul hE).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.mul_apply]; rw [laplaceGreenImage_def])).congr_deriv ?_
  rw [laplaceGreenImage_def, Real.rpow_sub hQ_pos, Real.rpow_one]
  dsimp only [Q, e, E]; field_simp [hwk0, hnum0]; ring

/-- Repaired Laplace-space PDE (`\label{FPL}`, `Vestnik_eng.tex`, lines 170–178). -/
theorem laplaceGreenImage_pde (p : KFRates) {t w : ℝ} (ht : 0 ≤ t) (hw : -p.k < w) (y : ℝ) :
    deriv (fun s ↦ laplaceGreenImage p s w y) t +
      p.β * w * deriv (fun u ↦ laplaceGreenImage p t u y) w +
      (p.rate * w / (w + p.k)) * laplaceGreenImage p t w y = 0 := by
  rw [(hasDerivAt_laplaceGreenImage_time p ht hw y).deriv,
    (hasDerivAt_laplaceGreenImage_w p ht hw y).deriv, ← p.α_mul_β]
  field_simp [(by linarith : w + p.k ≠ 0), laplaceGreenImage_num_ne_zero p ht hw]; ring

/-- Initial value of the Laplace-space Green's function at `t = 0` for `w > -p.k`. -/
theorem laplaceGreenImage_zero_time (p : KFRates) {w : ℝ} (hw : -p.k < w) (y : ℝ) :
    laplaceGreenImage p 0 w y = Real.exp (-(w * y)) := by
  rw [laplaceGreenImage_def, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one,
    div_self (by linarith : w + p.k ≠ 0), Real.one_rpow, one_mul, mul_comm y w]

/-- Counterexample to the printed zero-order coefficient `+ λ k / (w + k)` in `\label{FPL}`
(`Vestnik_eng.tex`, line 172): evaluating at `w = 0` gives `p.rate ≠ 0`. -/
theorem paper_FPL_counterexample (p : KFRates) (t y : ℝ) :
    deriv (fun s ↦ laplaceGreenImage p s 0 y) t +
        p.β * 0 * deriv (fun u ↦ laplaceGreenImage p t u y) 0 +
        (p.rate * p.k / (0 + p.k)) * laplaceGreenImage p t 0 y = p.rate ∧
      deriv (fun s ↦ laplaceGreenImage p s 0 y) t +
        p.β * 0 * deriv (fun u ↦ laplaceGreenImage p t u y) 0 +
        (p.rate * p.k / (0 + p.k)) * laplaceGreenImage p t 0 y ≠ 0 := by
  have hconst : (fun s : ℝ ↦ laplaceGreenImage p s 0 y) = fun _ ↦ 1 := by
    ext s; simp [laplaceGreenImage_def, p.k_pos.ne']
  have hval : deriv (fun s ↦ laplaceGreenImage p s 0 y) t +
      p.β * 0 * deriv (fun u ↦ laplaceGreenImage p t u y) 0 +
      (p.rate * p.k / (0 + p.k)) * laplaceGreenImage p t 0 y = p.rate := by
    rw [hconst, deriv_const, show laplaceGreenImage p t 0 y = 1 from congrFun hconst t]
    simp [p.k_pos.ne']
  exact ⟨hval, by rw [hval]; exact p.rate_pos.ne'⟩

/-! ### 4. Binomial Series, Dirac Initial Data, Distribution Pairing, and Integer Sum -/

/-- Convergent binomial expansion (`\label{G1}`, `Vestnik_eng.tex`, lines 179–183). -/
theorem laplaceGreenImage_binomial_hasSum (p : KFRates) {t w : ℝ} (ht : 0 ≤ t)
    (hw : -p.k / 2 < w) :
    |w * (Real.exp (-(p.β * t)) - 1) / (w + p.k)| < 1 ∧
      HasSum
        (fun i : ℕ ↦ Ring.choose p.α i * (Real.exp (-(p.β * t)) - 1) ^ i *
          (w / (w + p.k)) ^ i)
        (((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α) := by
  set q : ℝ := Real.exp (-(p.β * t)) - 1; set W : ℝ := w * q / (w + p.k)
  have hwk_pos : 0 < w + p.k := by linarith [p.k_pos]
  have hq_abs : |q| < 1 := abs_exp_neg_sub_one_lt_one p.β_pos ht
  have hW_abs : |W| < 1 := by
    dsimp [W]; rw [abs_div, abs_mul, abs_of_pos hwk_pos]
    have hdiv : |w| / (w + p.k) < 1 := (div_lt_one hwk_pos).mpr (by
      rcases le_or_gt 0 w with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [p.k_pos]
      · rw [abs_of_neg h0]; linarith)
    calc |w| * |q| / (w + p.k) = (|w| / (w + p.k)) * |q| := by ring
      _ ≤ 1 * |q| := by gcongr
      _ < 1 := by linarith
  refine ⟨hW_abs, ?_⟩
  have hs := hasSum_ring_choose_mul_pow p.α hW_abs
  rw [show 1 + W = (w * Real.exp (-(p.β * t)) + p.k) / (w + p.k) by
    dsimp [W, q]; field_simp [hwk_pos.ne']; ring] at hs
  exact hs.congr_fun fun i ↦ by dsimp [W, q]; rw [mul_assoc, ← mul_pow]; congr 1; ring

/-- Singular Dirac weight identity (`Vestnik_eng.tex`, line 194) for `t ≥ 0`. -/
theorem one_add_tsum_choose_exp_neg_sub_one (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    1 + ∑' m : ℕ, Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1) =
      greenSingAmp p t := by
  have hs := (hasSum_nat_add_iff' 1).mpr
    (hasSum_ring_choose_mul_pow p.α (abs_exp_neg_sub_one_lt_one p.β_pos ht))
  simp only [Finset.sum_range_one, pow_zero, Ring.choose_zero_right, mul_one] at hs
  rw [hs.tsum_eq, add_sub_cancel, add_sub_cancel, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, greenSingAmp_def]
  congr 1; ring

/-- Initial condition for `greenMeasure`:
`greenMeasure p 0 y = Measure.dirac y`. -/
theorem greenMeasure_zero_time (p : KFRates) (y : ℝ) :
    greenMeasure p 0 y = Measure.dirac y := by
  have hreg0 : (fun x ↦ ENNReal.ofReal (greenReg p 0 x y)) = 0 := by
    ext x; simp only [Pi.zero_apply, greenReg_def, greenRegKernel_zero_time, ENNReal.ofReal_zero]
  rw [greenMeasure_def, greenSingAmp_def, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
    one_smul, hreg0, withDensity_zero, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- When `y < 0`, `measureLaplaceTransform (greenMeasure p 0 y) w = 0`, matching `Θ(y) e^{-w y}`
(`Vestnik_eng.tex`, line 172). -/
theorem measureLaplaceTransform_greenMeasure_zero_time_of_neg (p : KFRates) {y : ℝ} (hy : y < 0)
    (w : ℝ) :
    measureLaplaceTransform (greenMeasure p 0 y) w = 0 := by
  rw [greenMeasure_zero_time, measureLaplaceTransform_dirac_of_neg hy w]

/-- Initial condition in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem greenDistribution_zero_time (p : KFRates) (y : ℝ) :
    greenDistribution p 0 y = Distribution.delta y := by
  have hreg0 : (fun x ↦ greenReg p 0 x y) = 0 := by
    ext x; simp only [Pi.zero_apply, greenReg_def, greenRegKernel_zero_time]
  rw [greenDistribution_def, greenSingAmp_def, mul_zero, neg_zero, Real.exp_zero, one_smul,
    mul_zero, neg_zero, Real.exp_zero, mul_one, hreg0, Distribution.ofFun_zero, add_zero]

/-- Global Lebesgue integrability of `x ↦ greenReg p t x y` on `ℝ` for `t ≥ 0`. -/
theorem integrable_greenReg (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Integrable (fun x ↦ greenReg p t x y) := by
  set a : ℝ := y * Real.exp (-(p.β * t))
  have h0 : Integrable (Set.indicator (Ioi (0 : ℝ)) (greenRegKernel p t)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (by
      simpa using integrableOn_greenRegKernel_exp_neg_mul p ht (w := 0) (by linarith [p.k_pos]))
  refine (h0.comp_add_right (-a)).congr ?_
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ a} = 0)] with x hxa
  by_cases hx : a < x
  · rw [Set.indicator_of_mem (show 0 < x + -a by linarith), greenReg_def, shiftedCoord_apply,
      show x + -a = x - a by ring]
  · rw [Set.indicator_of_notMem (show x + -a ∉ Ioi (0 : ℝ) by simp; linarith),
      greenReg_def, shiftedCoord_apply,
      greenRegKernel_of_neg p t (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hx) hxa))]

/-- Evaluation of `greenDistribution p t y` on `φ : 𝓓((⊤ : Opens ℝ), ℝ)` for `t ≥ 0`
(`\label{Gfull}`, `Vestnik_eng.tex`, lines 198–202). -/
theorem greenDistribution_apply (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (y : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    greenDistribution p t y φ =
      greenSingAmp p t * φ (y * Real.exp (-(p.β * t))) + ∫ x, φ x * greenReg p t x y := by
  have hloc : LocallyIntegrableOn (fun x ↦ greenReg p t x y) ((⊤ : Opens ℝ) : Set ℝ) volume :=
    (integrable_greenReg p ht y).locallyIntegrable.locallyIntegrableOn _
  simp only [greenDistribution_def, add_apply, smul_apply, Distribution.delta_apply,
    Distribution.ofFun_apply hloc, smul_eq_mul]

/-- Finite-sum reduction (`Vestnik_eng.tex`, Section 2.2, line 205) for `p.α = (n : ℝ)`. -/
theorem greenRegKernel_eq_sum_of_natCast (p : KFRates) {n : ℕ} (hα : p.α = (n : ℝ)) (t : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    greenRegKernel p t u =
      Real.exp (-(p.k * u)) * ∑ i ∈ Finset.Icc 1 n, greenRegTerm p t u i := by
  rw [greenRegKernel_of_nonneg p t hu, tsum_eq_sum (s := Finset.Icc 1 n)]
  intro i hi; rcases eq_or_ne i 0 with rfl | hi0
  · exact greenRegTerm_zero p t u
  · have hni : n < i := by simp only [Finset.mem_Icc, not_and, not_le] at hi; omega
    rw [greenRegTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi0, hα, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt hni, Nat.cast_zero, zero_mul, zero_mul]

/-! ### 5. Inhomogeneous Kolmogorov–Feller PDE for `greenRegKernel` and `greenReg` -/

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (hf : ∀ U > (0 : ℝ), ContinuousOn f (Icc 0 U)) : ContinuousOn f (Ici 0) :=
  fun u₀ (hu₀ : 0 ≤ u₀) ↦ (hf (u₀ + 1) (by linarith) u₀ ⟨hu₀, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (u₀ + 1), isOpen_Iio, by change u₀ < u₀ + 1; linarith,
      fun _ ⟨h1, h0⟩ ↦ ⟨h0, h1.le⟩⟩)

private lemma continuousOn_deriv_greenRegKernel_time (p : KFRates) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun u ↦ deriv (fun s ↦ greenRegKernel p s u) t) (Ici 0) := by
  refine continuousOn_Ici_of_Icc fun U _ ↦ ?_
  obtain ⟨B_t, _, hBt, _, hBt0, _, hbound_t, _⟩ :=
    greenRegTerm_deriv_uniform_bound p (t₁ := t + 1) (by linarith)
  have hsum : ContinuousOn (fun u ↦ ∑' i : ℕ, deriv (fun s ↦ greenRegTerm p s u i) t) (Icc 0 U) :=
    continuousOn_tsum (u := fun i ↦ B_t i * Real.exp (p.k * U / 2)) (fun i ↦ by
      rcases i with _ | m
      · rw [show (fun u ↦ deriv (fun s ↦ greenRegTerm p s u 0) t) = fun _ ↦ 0 from by
          ext u; rw [show (fun s ↦ greenRegTerm p s u 0) = fun _ ↦ 0 from
            funext fun _ ↦ greenRegTerm_zero .., deriv_const]]
        exact continuousOn_const
      · simp_rw [fun u ↦ (hasDerivAt_greenRegTerm_time p t u m).deriv]
        exact (continuous_const.mul
          (contDiff_innerLaguerreSum p.k (m + 1)).continuous).continuousOn)
      (hBt.mul_right _) (fun i u hu ↦ by
        rw [Real.norm_eq_abs]; exact (hbound_t t ⟨ht.le, by linarith⟩ u hu.1 i).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [p.k_pos, hu.2]))
            (hBt0 i)))
  exact ((Continuous.continuousOn (by fun_prop : Continuous fun u ↦ Real.exp (-(p.k * u)))).mul
    hsum).congr fun u hu ↦ (hasDerivAt_greenRegKernel_time p ht hu.1).deriv

private lemma continuousOn_deriv_greenRegKernel_space_ext (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun u ↦ -p.k * greenRegKernel p t u +
      Real.exp (-(p.k * u)) * ∑' i : ℕ, deriv (fun v ↦ greenRegTerm p t v i) u) (Ici 0) := by
  refine ((continuousOn_greenRegKernel_space p ht).const_mul (-p.k)).add
    ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_Ici_of_Icc fun U _ ↦ ?_))
  obtain ⟨_, B_u, _, hBu, _, hBu0, _, hbound_u⟩ :=
    greenRegTerm_deriv_uniform_bound p (t₁ := t + 1) (by linarith)
  refine continuousOn_tsum (u := fun i ↦ B_u i * Real.exp (p.k * U / 2)) (fun i ↦ ?_)
    (hBu.mul_right _) (fun i u hu ↦ ?_)
  · rcases i with _ | m
    · rw [show (deriv fun v ↦ greenRegTerm p t v 0) = fun _ ↦ 0 from by
        ext u; rw [show (fun v ↦ greenRegTerm p t v 0) = fun _ ↦ 0 from
          funext fun _ ↦ greenRegTerm_zero .., deriv_const]]
      exact continuousOn_const
    · have hc : ContDiff ℝ 1 (fun v ↦ greenRegTerm p t v (m + 1)) := by
        rw [show (fun v ↦ greenRegTerm p t v (m + 1)) = fun v ↦
          (Ring.choose p.α (m + 1) * (Real.exp (-(p.β * t)) - 1) ^ (m + 1)) *
            innerLaguerreSum p.k (m + 1) v from funext fun _ ↦ greenRegTerm_succ ..]
        exact contDiff_const.mul (contDiff_innerLaguerreSum p.k (m + 1))
      exact hc.continuous_deriv_one.continuousOn
  · rw [Real.norm_eq_abs]; exact (hbound_u t ⟨ht, by linarith⟩ u hu.1 i).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [p.k_pos, hu.2])) (hBu0 i))

private lemma continuousOn_expJumpIntegral (p : KFRates) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) : ContinuousOn (expJumpIntegral p.k f) (Ici 0) := by
  let g : ℝ → ℝ := fun z ↦ f (max 0 z) * Real.exp (p.k * max 0 z)
  have hg : Continuous g :=
    (hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _).mul
      (by fun_prop)
  have hprim : Continuous (fun u : ℝ ↦ ∫ z in (0 : ℝ)..u, g z) :=
    continuous_iff_continuousAt.mpr fun u ↦ (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 u) (hg.stronglyMeasurableAtFilter volume (𝓝 u))
      hg.continuousAt).continuousAt
  refine ((Continuous.continuousOn (by fun_prop : Continuous fun u ↦ Real.exp (-(p.k * u)))).mul
    hprim.continuousOn).congr fun u hu ↦ ?_
  rw [Pi.mul_apply, expJumpIntegral_def, intervalIntegral.integral_of_le hu, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  dsimp only [g]; rw [max_eq_right hz.1.le, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma laplaceTransform_deriv_time_greenRegKernel (p : KFRates) {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w)
    (hT_cont : ContinuousOn (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t) (Ici 0)) :
    laplaceTransform (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t) w =
      deriv (fun s ↦ laplaceGreenImage p s w 0) t + p.rate * greenSingAmp p t := by
  obtain ⟨C, _, hbd_t⟩ := abs_deriv_greenRegKernel_time_le_exp_half p (half_pos ht)
    (by linarith : t / 2 ≤ 3 * t / 2)
  have hball_s0 : ∀ {s}, s ∈ Metric.ball t (t / 2) → 0 < s := fun {s} hs ↦ by
    have := (abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).1; linarith
  let F : ℝ → ℝ → ℝ := fun s v ↦ Real.exp (-(w * v)) * greenRegKernel p s v
  let F' : ℝ → ℝ → ℝ := fun s v ↦ Real.exp (-(w * v)) * deriv (fun r ↦ greenRegKernel p r v) s
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds t (half_pos ht))
    (eventually_of_mem (Metric.ball_mem_nhds t (half_pos ht)) fun s hs ↦
      ((Continuous.continuousOn (by fun_prop)).mul ((continuousOn_greenRegKernel_space p
        (hball_s0 hs).le).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_greenRegKernel_exp_neg_mul p ht.le (by linarith [p.k_pos]))
    (((Continuous.continuousOn (by fun_prop)).mul
      (hT_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
        have habs := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
        dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(w * v)) * |deriv (fun r ↦ greenRegKernel p r v) s|
            ≤ Real.exp (-(w * v)) * (C * Real.exp (-(p.k * v / 2))) := by
              gcongr; exact hbd_t s ⟨by linarith, by linarith⟩ v hv.le
          _ = C * Real.exp (-((w + p.k / 2) * v)) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
    (exp_neg_mul_integrableOn_Ioi (by linarith [p.k_pos] : 0 < w + p.k / 2) C)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
        exact ((hasDerivAt_greenRegKernel_time p (hball_s0 hs) hv.le).differentiableAt.hasDerivAt
          ).const_mul _)).2
  have heq_s : (fun s ↦ laplaceTransform (greenRegKernel p s) w) =ᶠ[𝓝 t]
      (fun s ↦ laplaceGreenImage p s w 0) - fun s ↦ greenSingAmp p s :=
    eventually_of_mem (Metric.ball_mem_nhds t (half_pos ht)) fun s hs ↦ by
      dsimp only [Pi.sub_apply]
      rw [laplaceTransform_greenRegKernel p (hball_s0 hs).le (by linarith [p.k_pos, hw]),
        laplaceGreenImage_def]; simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  have hsing : HasDerivAt (fun s ↦ greenSingAmp p s) (-(p.rate * greenSingAmp p t)) t := by
    simpa [greenSingAmp_eq_exp_rate] using hasDerivAt_exp_neg_mul p.rate t
  have hd_rhs : HasDerivAt (fun s ↦ laplaceTransform (greenRegKernel p s) w)
      (deriv (fun s ↦ laplaceGreenImage p s w 0) t + p.rate * greenSingAmp p t) t := by
    refine (((hasDerivAt_laplaceGreenImage_time p ht.le (w := w)
      (by linarith [p.k_pos, hw]) 0).sub hsing).congr_of_eventuallyEq heq_s).congr_deriv ?_
    rw [(hasDerivAt_laplaceGreenImage_time p ht.le (w := w) (by linarith [p.k_pos, hw]) 0).deriv]
    ring
  have hF_eq : (fun s ↦ ∫ v in Ioi (0 : ℝ), F s v) =
      fun s ↦ laplaceTransform (greenRegKernel p s) w := by
    ext s
    rw [laplaceTransform_def]
    simp only [F, smul_eq_mul]
  have hF'_eq : ∫ v in Ioi (0 : ℝ), F' t v =
      laplaceTransform (fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t) w := by
    rw [laplaceTransform_def]
    simp only [F', smul_eq_mul]
  rw [hF_eq, hF'_eq] at hd_int
  exact hd_int.unique hd_rhs

/-- Inhomogeneous Kolmogorov–Feller PDE (`\label{FPF}` / `\label{Gfull}`) for `greenRegKernel p t`
on `(0, ∞) × (0, ∞)`. -/
theorem greenRegKernel_pde (p : KFRates) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    deriv (fun s ↦ greenRegKernel p s u) t =
      kfOperator p (greenRegKernel p t) u +
        p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * u)) := by
  let G' : ℝ → ℝ := fun v ↦ -p.k * greenRegKernel p t v +
    Real.exp (-(p.k * v)) * ∑' i : ℕ, deriv (fun r ↦ greenRegTerm p t r i) v
  let K : ℝ → ℝ := fun v ↦ p.β * greenRegKernel p t v + p.β * v * G' v +
    p.rate * (p.k * expJumpIntegral p.k (greenRegKernel p t) v - greenRegKernel p t v)
  let T : ℝ → ℝ := fun v ↦ deriv (fun s ↦ greenRegKernel p s v) t
  let S : ℝ → ℝ := fun v ↦ p.rate * p.k * greenSingAmp p t * Real.exp (-(p.k * v))
  have hG'_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (greenRegKernel p t) (G' v) v :=
    fun v hv ↦ hasDerivAt_greenRegKernel_space p ht.le hv
  have hK_eq_kf : EqOn K (kfOperator p (greenRegKernel p t)) (Ioi 0) := fun v hv ↦ by
    have hd : HasDerivAt (fun z ↦ p.β * z * greenRegKernel p t z)
        (p.β * greenRegKernel p t v + p.β * v * G' v) v :=
      (((hasDerivAt_id v).const_mul p.β).mul (hG'_deriv v hv)).congr_deriv (by simp)
    rw [kfOperator_def, hd.deriv]
  have hG'_cont : ContinuousOn G' (Ici 0) := continuousOn_deriv_greenRegKernel_space_ext p ht.le
  have hK_cont : ContinuousOn K (Ici 0) :=
    ((continuousOn_greenRegKernel_space p ht.le).const_mul p.β |>.add
      ((continuousOn_id.const_mul p.β).mul hG'_cont)).add
      ((((continuousOn_expJumpIntegral p
        (continuousOn_greenRegKernel_space p ht.le)).const_mul p.k).sub
        (continuousOn_greenRegKernel_space p ht.le)).const_mul p.rate)
  have hT_cont : ContinuousOn T (Ici 0) := continuousOn_deriv_greenRegKernel_time p ht
  have hT_int : IntegrableOn (fun v ↦ Real.exp (-(0 * v)) * T v) (Ioi 0) := by
    obtain ⟨C, _, hbound⟩ := abs_deriv_greenRegKernel_time_le_exp_half p ht le_rfl
    refine Integrable.mono' (exp_neg_mul_integrableOn_Ioi (half_pos p.k_pos) C)
      ((hT_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.congr
        (Eventually.of_forall fun v ↦ by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, Real.norm_eq_abs]
    exact (hbound t ⟨le_rfl, le_rfl⟩ v hv.le).trans_eq (by congr 2; ring)
  have hG_int0 : IntegrableOn (fun v ↦ Real.exp (-(0 * v)) * greenRegKernel p t v) (Ioi 0) :=
    integrableOn_greenRegKernel_exp_neg_mul p ht.le (by linarith [p.k_pos])
  obtain ⟨C₁, _, hbd₁⟩ := abs_deriv_greenRegKernel_space_le_exp_half p ht.le le_rfl
  obtain ⟨C₀, _, hbd₀⟩ := abs_greenRegKernel_le_exp_half p ht.le le_rfl
  have h_vG'_int : ∀ w ≥ (0 : ℝ),
      IntegrableOn (fun v ↦ Real.exp (-(w * v)) * (v * G' v)) (Ioi 0) := fun w hw ↦ by
    have hbase : IntegrableOn (fun v : ℝ ↦ Real.exp (-((p.k / 4) * v)) • (1 : ℝ)) (Ioi 0) := by
      simpa using exp_neg_mul_integrableOn_Ioi (by linarith [p.k_pos] : 0 < p.k / 4) 1
    have hmul : IntegrableOn (fun v ↦ C₁ * (v * Real.exp (-((w + p.k / 2) * v)))) (Ioi 0) :=
      ((integrableOn_mul_pow_exp_neg_mul_of_lt
        (by linarith [p.k_pos] : p.k / 4 < w + p.k / 2) 1 hbase).congr_fun
        (fun v _ ↦ by simp only [pow_one, smul_eq_mul, mul_one]) measurableSet_Ioi).const_mul C₁
    refine Integrable.mono' hmul (((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_id.mul (hG'_cont.mono Ioi_subset_Ici_self))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    have hG'v : |G' v| ≤ C₁ * Real.exp (-(p.k * v / 2)) :=
      (hG'_deriv v hv0).deriv ▸ hbd₁ t ⟨le_rfl, le_rfl⟩ v hv0
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hv0]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG'v hv0.le)
      (Real.exp_pos _).le).trans_eq ?_
    rw [show Real.exp (-(w * v)) * (v * (C₁ * Real.exp (-(p.k * v / 2)))) =
      C₁ * (v * (Real.exp (-(w * v)) * Real.exp (-(p.k * v / 2)))) by ring, ← Real.exp_add]
    congr 3; ring
  have hK_int : IntegrableOn (fun v ↦ Real.exp (-(0 * v)) * K v) (Ioi 0) := by
    have hexp0 : IntegrableOn (fun v ↦ Real.exp (-(0 * v)) * Real.exp (-(p.k * v))) (Ioi 0) :=
      (exp_neg_mul_integrableOn_Ioi p.k_pos 1).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    have hconv_int : IntegrableOn (expJumpIntegral p.k (greenRegKernel p t)) (Ioi 0) :=
      (integrableOn_posConvolution_exp_neg_mul (ContinuousLinearMap.mul ℝ ℝ) hG_int0
        hexp0).congr_fun (fun v hv ↦ by
          simp [expJumpIntegral_eqOn_posConvolution p.k (greenRegKernel p t) hv])
        measurableSet_Ioi
    have h1 : IntegrableOn (fun v ↦ p.β * greenRegKernel p t v) (Ioi 0) :=
      IntegrableOn.congr_fun (hG_int0.const_mul p.β) (fun _ _ ↦ by simp) measurableSet_Ioi
    have h2 : IntegrableOn (fun v ↦ p.β * v * G' v) (Ioi 0) :=
      IntegrableOn.congr_fun ((h_vG'_int 0 le_rfl).const_mul p.β)
        (fun _ _ ↦ by simp; ring) measurableSet_Ioi
    have hG_int : IntegrableOn (greenRegKernel p t) (Ioi 0) :=
      IntegrableOn.congr_fun hG_int0 (fun _ _ ↦ by simp) measurableSet_Ioi
    have h3 : IntegrableOn (fun v ↦
        p.rate * (p.k * expJumpIntegral p.k (greenRegKernel p t) v - greenRegKernel p t v))
        (Ioi 0) :=
      IntegrableOn.congr_fun (((hconv_int.const_mul p.k).sub hG_int).const_mul p.rate)
        (fun _ _ ↦ by dsimp only [Pi.sub_apply]) measurableSet_Ioi
    exact IntegrableOn.congr_fun ((h1.add h2).add h3)
      (fun _ _ ↦ by simp only [Pi.add_apply, zero_mul, neg_zero, Real.exp_zero, one_mul, K])
      measurableSet_Ioi
  have hS_int : IntegrableOn (fun v ↦ Real.exp (-(0 * v)) * S v) (Ioi 0) := by
    simpa [S] using exp_neg_mul_integrableOn_Ioi p.k_pos (p.rate * p.k * greenSingAmp p t)
  have h_lap_zero : ∀ w > (0 : ℝ), laplaceTransform (T - K - S) w = 0 := by
    intro w hw; have hw_nn : 0 ≤ w := hw.le
    have hT_int_w := integrableOn_exp_neg_mul_of_le hw_nn hT_int
    have hK_int_w := integrableOn_exp_neg_mul_of_le hw_nn hK_int
    have hS_int_w := integrableOn_exp_neg_mul_of_le hw_nn hS_int
    have hT_lap := laplaceTransform_deriv_time_greenRegKernel p ht hw hT_cont
    have hK_lap : laplaceTransform K w =
        -p.β * w * deriv (fun u ↦ laplaceGreenImage p t u 0) w -
          (p.rate * w / (w + p.k)) * (laplaceGreenImage p t w 0 - greenSingAmp p t) := by
      have hzero_lim : Tendsto (fun v : ℝ ↦ v * greenRegKernel p t v) (𝓝[>] 0) (𝓝 0) := by
        have hc0 : ContinuousWithinAt (fun v : ℝ ↦ v * greenRegKernel p t v) (Ici 0) 0 :=
          ((Continuous.continuousOn (by fun_prop : Continuous fun v : ℝ ↦ v)).mul
            (continuousOn_greenRegKernel_space p ht.le)) 0 le_rfl
        simpa using hc0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hderiv_int_w : IntegrableOn
          (fun v ↦ Real.exp (-(w * v)) * (greenRegKernel p t v + v * G' v)) (Ioi 0) :=
        ((integrableOn_exp_neg_mul_of_le hw_nn hG_int0).add (h_vG'_int w hw_nn)).congr_fun
          (fun v _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      have htop_lim : Tendsto (fun v ↦ Real.exp (-(w * v)) * (v * greenRegKernel p t v))
          atTop (𝓝 0) := by
        set c : ℝ := w + p.k / 2; have hc_pos : 0 < c := by dsimp [c]; linarith [p.k_pos]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
            simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
              (tendsto_id.const_mul_atTop hc_pos)).const_mul (C₀ / c)))
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hv,
          show C₀ / c * (c * v * Real.exp (-(c * v))) = C₀ * v * Real.exp (-(c * v)) by
            field_simp [hc_pos.ne']]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hbd₀ t ⟨le_rfl, le_rfl⟩ v hv) hv) (Real.exp_pos _).le).trans_eq ?_
        rw [show Real.exp (-(w * v)) * (v * (C₀ * Real.exp (-(p.k * v / 2)))) =
          C₀ * v * (Real.exp (-(w * v)) * Real.exp (-(p.k * v / 2))) by ring, ← Real.exp_add]
        congr 2; dsimp [c]; ring
      have heq_u : laplaceTransform (greenRegKernel p t) =ᶠ[𝓝 w]
          fun u ↦ laplaceGreenImage p t u 0 - greenSingAmp p t :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hw) fun u (hu : 0 < u) ↦ by
          dsimp only; rw [laplaceTransform_greenRegKernel p ht.le (by linarith [p.k_pos]),
            laplaceGreenImage_def]; simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
      rw [laplaceTransform_congr hK_eq_kf,
        laplaceTransform_kfOperator p hw (by linarith [p.k_pos]) hzero_lim hG'_deriv hG_int0
          hderiv_int_w htop_lim,
        show deriv (laplaceTransform (greenRegKernel p t)) w =
          deriv (fun u ↦ laplaceGreenImage p t u 0) w by rw [heq_u.deriv_eq, deriv_sub_const],
        laplaceTransform_greenRegKernel p ht.le (by linarith [p.k_pos]), laplaceGreenImage_def]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    have hS_lap : laplaceTransform S w = p.rate * p.k * greenSingAmp p t / (w + p.k) := by
      rw [show S = fun v ↦ (p.rate * p.k * greenSingAmp p t) • Real.exp (-(p.k * v)) from rfl,
        laplaceTransform_smul, laplaceTransform_exp_neg (by linarith [p.k_pos]), smul_eq_mul,
        div_eq_mul_inv]
    rw [show T - K - S = (T - K) + fun v ↦ (-1 : ℝ) • S v from funext fun _ ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring,
      laplaceTransform_add (IntegrableOn.congr_fun (hT_int_w.sub hK_int_w)
        (fun _ _ ↦ by dsimp only [Pi.sub_apply]; simp only [smul_eq_mul]; ring) measurableSet_Ioi)
        (IntegrableOn.congr_fun (hS_int_w.smul (-1 : ℝ))
          (fun _ _ ↦ by dsimp only [Pi.smul_apply]; simp only [smul_eq_mul]; ring)
          measurableSet_Ioi),
      laplaceTransform_sub hT_int_w hK_int_w, laplaceTransform_smul, smul_eq_mul,
      hT_lap, hK_lap, hS_lap]
    have hpde := laplaceGreenImage_pde p ht.le (w := w) (by linarith [p.k_pos, hw]) 0
    have hwk0 : w + p.k ≠ 0 := by linarith [p.k_pos]
    field_simp [hwk0] at hpde ⊢; linear_combination hpde
  have h0 := (eqOn_zero_of_laplaceTransform_eq_zero
    ((hT_cont.sub hK_cont).sub (Continuous.continuousOn (by fun_prop)))
    (((hT_int.sub hK_int).sub hS_int).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (fun n ↦ h_lap_zero (0 + 1 + n) (by positivity))) hu.le
  simp only [Pi.sub_apply, Pi.zero_apply] at h0
  change T u - K u - S u = 0 at h0; rw [hK_eq_kf hu] at h0; linarith

/-- Joint time differentiability of `s ↦ greenReg p s x y` for `t > 0` and
`x > y * Real.exp (-(p.β * t))`. -/
theorem hasDerivAt_greenReg_time (p : KFRates) {t x y : ℝ} (ht : 0 < t)
    (hx : y * Real.exp (-(p.β * t)) < x) :
    HasDerivAt (fun s ↦ greenReg p s x y)
      (deriv (fun s ↦ greenRegKernel p s (shiftedCoord p.β t x y)) t +
        deriv (greenRegKernel p t) (shiftedCoord p.β t x y) *
          (p.β * y * Real.exp (-(p.β * t)))) t := by
  let u : ℝ → ℝ := fun s ↦ shiftedCoord p.β s x y
  have hu_cont : Continuous u := by dsimp [u]; simp_rw [shiftedCoord_apply]; fun_prop
  have hu_pos : 0 < u t := by dsimp [u]; rw [shiftedCoord_apply]; linarith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_Ioi.preimage hu_cont).inter isOpen_Ioi).mem_nhds ⟨hu_pos, ht⟩)
  set t₀ : ℝ := t - δ; set t₁ : ℝ := t + δ; set U : ℝ := |x| + |y| + 1
  obtain ⟨B_t, B_u, hBt, hBu, hBt0, hBu0, hbound_t, hbound_u⟩ :=
    greenRegTerm_deriv_uniform_bound p (t₁ := t₁) (by dsimp [t₁]; linarith)
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (p.β * y * Real.exp (-(p.β * s))) s := fun s ↦
    (((hasDerivAt_const s x).sub
      ((hasDerivAt_exp_neg_mul p.β s).const_mul y)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp [u]; rw [shiftedCoord_apply])).congr_deriv (by ring)
  have hterm_diff : ∀ i : ℕ, ∀ s : ℝ, HasDerivAt (fun r ↦ greenRegTerm p r (u r) i)
      (deriv (fun r ↦ greenRegTerm p r (u s) i) s +
        deriv (fun v ↦ greenRegTerm p s v i) (u s) * (p.β * y * Real.exp (-(p.β * s)))) s := by
    intro i s; rcases i with _ | m
    · simp only [show ∀ r v, greenRegTerm p r v 0 = 0 from fun _ _ ↦ greenRegTerm_zero ..,
        deriv_const, zero_mul, add_zero]; exact hasDerivAt_const s 0
    · set c : ℝ := Ring.choose p.α (m + 1)
      have hg := (((hasDerivAt_exp_neg_mul p.β s).sub_const 1).pow (m + 1)).const_mul c
      have hh := ((contDiff_innerLaguerreSum p.k (m + 1)).differentiable
        one_ne_zero (u s)).hasDerivAt
      refine ((hg.mul (hh.comp s (hu_deriv s))).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, c]
          rw [greenRegTerm_succ])).congr_deriv ?_
      rw [(hasDerivAt_greenRegTerm_time p s (u s) m).deriv,
        show (fun v ↦ greenRegTerm p s v (m + 1)) = fun v ↦
          (c * (Real.exp (-(p.β * s)) - 1) ^ (m + 1)) * innerLaguerreSum p.k (m + 1) v
          from funext fun v ↦ greenRegTerm_succ p s v m,
        deriv_const_mul _ hh.differentiableAt]
      dsimp [c]; ring
  let B_comb : ℕ → ℝ := fun i ↦ (B_t i + p.β * |y| * B_u i) * Real.exp (p.k * U / 2)
  have hsum_diff : HasDerivAt (fun s ↦ ∑' i : ℕ, greenRegTerm p s (u s) i)
      (∑' i : ℕ, (deriv (fun r ↦ greenRegTerm p r (u t) i) t +
        deriv (fun v ↦ greenRegTerm p t v i) (u t) * (p.β * y * Real.exp (-(p.β * t))))) t :=
    hasDerivAt_tsum_of_isPreconnected (t := Ioo t₀ t₁) (u := B_comb) (y₀ := t)
      ((hBt.add (hBu.mul_left (p.β * |y|))).mul_right (Real.exp (p.k * U / 2)))
      isOpen_Ioo isPreconnected_Ioo (fun i s _ ↦ hterm_diff i s) (fun i s hs ↦ by
        have hs_in := hδ_sub (show s ∈ Metric.ball t δ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have habs_e : |Real.exp (-(p.β * s))| ≤ 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [p.β_pos, hs_in.2.le])
        have hu_le : u s ≤ U := by
          dsimp [u, U]; rw [shiftedCoord_apply]
          have := abs_sub x (y * Real.exp (-(p.β * s))); rw [abs_mul] at this
          nlinarith [le_abs_self (x - y * Real.exp (-(p.β * s))), abs_nonneg y]
        have habs_v : |p.β * y * Real.exp (-(p.β * s))| ≤ p.β * |y| := by
          rw [abs_mul, abs_mul, abs_of_pos p.β_pos]
          nlinarith [mul_nonneg p.β_pos.le (abs_nonneg y)]
        have hexpU := Real.exp_le_exp.mpr (by nlinarith [p.k_pos] : p.k * u s / 2 ≤ p.k * U / 2)
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have ht_le := (hbound_t s ⟨hs_in.2.le, hs.2.le⟩ (u s) hs_in.1.le i).trans
          (mul_le_mul_of_nonneg_left hexpU (hBt0 i))
        have hu_le' := mul_le_mul ((hbound_u s ⟨hs_in.2.le, hs.2.le⟩ (u s) hs_in.1.le i).trans
          (mul_le_mul_of_nonneg_left hexpU (hBu0 i))) habs_v (abs_nonneg _)
          (mul_nonneg (hBu0 i) (Real.exp_pos _).le)
        dsimp [B_comb]; linarith)
      ⟨by dsimp [t₀]; linarith, by dsimp [t₁]; linarith⟩
      (summable_greenRegTerm p ht.le hu_pos.le)
      ⟨by dsimp [t₀]; linarith, by dsimp [t₁]; linarith⟩
  have hexp_u : HasDerivAt (fun s ↦ Real.exp (-(p.k * u s)))
      (-(p.k * (p.β * y * Real.exp (-(p.β * t)))) * Real.exp (-(p.k * u t))) t :=
    ((((hu_deriv t).const_mul (-p.k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [neg_mul])).exp).congr_deriv
      (by rw [neg_mul]; ring)
  have hev : (fun s ↦ greenReg p s x y) =ᶠ[𝓝 t]
      fun s ↦ Real.exp (-(p.k * u s)) * ∑' i : ℕ, greenRegTerm p s (u s) i :=
    eventually_of_mem (Metric.ball_mem_nhds t hδ_pos) fun s hs ↦ by
      dsimp only; rw [greenReg_def]; exact greenRegKernel_of_nonneg p s (hδ_sub hs).1.le
  have hsum_t : Summable fun i : ℕ ↦ deriv (fun r ↦ greenRegTerm p r (u t) i) t :=
    Summable.of_norm_bounded (hBt.mul_right (Real.exp (p.k * u t / 2))) fun i ↦ by
      rw [Real.norm_eq_abs]; exact hbound_t t ⟨ht.le, by dsimp [t₁]; linarith⟩ (u t) hu_pos.le i
  have hsum_u : Summable fun i : ℕ ↦ deriv (fun v ↦ greenRegTerm p t v i) (u t) :=
    Summable.of_norm_bounded (hBu.mul_right (Real.exp (p.k * u t / 2))) fun i ↦ by
      rw [Real.norm_eq_abs]; exact hbound_u t ⟨ht.le, by dsimp [t₁]; linarith⟩ (u t) hu_pos.le i
  refine ((hexp_u.mul hsum_diff).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hasDerivAt_greenRegKernel_time p ht hu_pos.le).deriv,
    (hasDerivAt_greenRegKernel_space p ht.le hu_pos).deriv,
    greenRegKernel_of_nonneg p t hu_pos.le, hsum_t.tsum_add (hsum_u.mul_right _), tsum_mul_right]
  dsimp [u]; ring

/-- Spatial differentiability of `z ↦ greenReg p t z y` for `t ≥ 0` and
`x > y * Real.exp (-(p.β * t))`. -/
theorem hasDerivAt_greenReg_space (p : KFRates) {t x y : ℝ} (ht : 0 ≤ t)
    (hx : y * Real.exp (-(p.β * t)) < x) :
    HasDerivAt (fun z ↦ greenReg p t z y)
      (deriv (greenRegKernel p t) (shiftedCoord p.β t x y)) x := by
  have hu : 0 < shiftedCoord p.β t x y := by rw [shiftedCoord_apply]; linarith
  have hker := (hasDerivAt_greenRegKernel_space p ht hu).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun z : ℝ ↦ shiftedCoord p.β t z y) 1 x := by
    simpa [shiftedCoord_apply] using (hasDerivAt_id x).sub_const (y * Real.exp (-(p.β * t)))
  exact ((hker.comp x hlin).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    greenReg_def p t z y)).congr_deriv (mul_one _)

/-- Inhomogeneous Kolmogorov–Feller PDE for `greenReg p t x y` when `t > 0`, `y ≥ 0`, and
`x > y * Real.exp (-(p.β * t))`. -/
theorem greenReg_pde (p : KFRates) {t x y : ℝ} (ht : 0 < t) (hy : 0 ≤ y)
    (hx : y * Real.exp (-(p.β * t)) < x) :
    deriv (fun s ↦ greenReg p s x y) t =
      kfOperator p (fun z ↦ greenReg p t z y) x +
        p.rate * p.k * greenSingAmp p t *
          Real.exp (-(p.k * (x - y * Real.exp (-(p.β * t))))) := by
  set a : ℝ := y * Real.exp (-(p.β * t)); set u : ℝ := shiftedCoord p.β t x y
  have ha : 0 ≤ a := mul_nonneg hy (Real.exp_pos _).le
  have hu : 0 < u := by dsimp [u]; rw [shiftedCoord_apply]; linarith
  have hpde := greenRegKernel_pde p ht hu
  have hd_u : HasDerivAt (fun v ↦ p.β * v * greenRegKernel p t v)
      (p.β * greenRegKernel p t u + p.β * u * deriv (greenRegKernel p t) u) u :=
    ((((hasDerivAt_id u).const_mul p.β).mul
      (hasDerivAt_greenRegKernel_space p ht.le hu).differentiableAt.hasDerivAt).congr_deriv
      (by simp))
  have hd_x : HasDerivAt (fun z ↦ p.β * z * greenReg p t z y)
      (p.β * greenReg p t x y + p.β * x * deriv (greenRegKernel p t) u) x :=
    ((((hasDerivAt_id x).const_mul p.β).mul (hasDerivAt_greenReg_space p ht.le hx)).congr_deriv
      (by dsimp [u]; simp only [mul_one]))
  have hj_eq : expJumpIntegral p.k (fun z ↦ greenReg p t z y) x =
      expJumpIntegral p.k (greenRegKernel p t) u := by
    rw [expJumpIntegral_def, expJumpIntegral_def,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    have hcongr : (Set.indicator (Ioc (0 : ℝ) x)
        (fun z ↦ greenReg p t z y * Real.exp (-(p.k * (x - z))))) =ᵐ[volume]
        fun z ↦ Set.indicator (Ioc (0 : ℝ) u)
          (fun v ↦ greenRegKernel p t v * Real.exp (-(p.k * (u - v)))) (z + -a) := by
      filter_upwards [ae_iff.mpr (by simp : volume {z : ℝ | ¬ z ≠ a} = 0)] with z hza
      by_cases hz : a < z
      · by_cases hzx : z ≤ x
        · rw [Set.indicator_of_mem (s := Ioc (0 : ℝ) x) ⟨lt_of_le_of_lt ha hz, hzx⟩,
            Set.indicator_of_mem (s := Ioc (0 : ℝ) u)
              ⟨by linarith, by dsimp [u]; rw [shiftedCoord_apply]; linarith⟩,
            greenReg_def, shiftedCoord_apply]
          dsimp [u, a]; rw [shiftedCoord_apply]; congr 2; ring
        · rw [Set.indicator_of_notMem fun (h : z ∈ Ioc (0 : ℝ) x) ↦ hzx h.2,
            Set.indicator_of_notMem fun (h : z + -a ∈ Ioc (0 : ℝ) u) ↦ hzx (by
              have h2 := h.2; dsimp [u] at h2; rw [shiftedCoord_apply] at h2; linarith)]
      · rw [Set.indicator_of_notMem fun (h : z + -a ∈ Ioc (0 : ℝ) u) ↦ by linarith [h.1]]
        by_cases hzx : z ∈ Ioc (0 : ℝ) x
        · rw [Set.indicator_of_mem hzx, greenReg_def, shiftedCoord_apply,
            greenRegKernel_of_neg p t (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hz) hza)), zero_mul]
        · rw [Set.indicator_of_notMem hzx]
    rw [integral_congr_ae hcongr, integral_add_right_eq_self _ (-a)]
  rw [kfOperator_def, hd_u.deriv] at hpde
  rw [(hasDerivAt_greenReg_time p ht hx).deriv, hpde, kfOperator_def, hd_x.deriv, hj_eq,
    greenReg_def]
  have hux : shiftedCoord p.β t x y = u := rfl
  have hux' : u = x - a := by dsimp [u, a]; rw [shiftedCoord_apply]
  rw [hux, show p.β * y * Real.exp (-(p.β * t)) = p.β * a from by dsimp [a]; ring, hux']; ring

end Papers.arxiv_2305_16010
