module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10290.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2303_10290.GeneratingFunctions
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Polynomial Moments and Zonal Series for the Bingham Normalizing Constant

Sphere polynomial moment identity via Gaussian-to-polar integration, absolute summability and
uniform convergence on compact sets for the zonal polynomial series expansion of
$\Psi_d(\Sigma)$, and partial-sum decomposition with remainder $R_m(\Sigma)$ under standard Lean
axioms.

## Main declarations

- `sphere_quadForm_pow_integral`: exact spherical expectation
  $\int_{\mathcal{S}^{d-1}} (x'\Sigma x)^k\,\mathrm{d}x =
  \frac{(1/2)_k}{(d/2)_k} C_{(k)}(\Sigma)$.
- `binghamNormalizingConst_eq_tsum`, `binghamNormalizingConst_series_summable_norm`,
  `binghamNormalizingConst_tendstoUniformlyOn`, and
  `binghamNormalizingConst_eq_partial_sum_add_remainder`: convergent zonal polynomial expansion
  of $\Psi_d(\Sigma)$, absolute and compact-uniform convergence, and partial-sum decomposition
  with remainder $R_m(\Sigma)$.

## Source correspondence

- `main.tex` (`arXiv:2303.10290` v1), Section 2:
  `\label{eq_c_series}`, and `\label{eq_remainder_term}`.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_10290

/-! ### Gaussian Moment Generating Function for Diagonal Quadratic Forms -/

private lemma iteratedDeriv_re_ofReal {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) δ, AnalyticAt ℂ f z) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (f (t : ℂ)).re) 0 = (iteratedDeriv n f 0).re := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ ↦ (f (t : ℂ)).re) =ᶠ[nhds 0]
        fun t : ℝ ↦ (deriv f (t : ℂ)).re := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hfd := (hf (t : ℂ)
        (by simpa [Metric.mem_ball, dist_zero_right] using ht)).differentiableAt.hasDerivAt
      exact (by simpa [Function.comp_def] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hfd.comp t Complex.ofRealCLM.hasDerivAt)).deriv)
    rw [hev.iteratedDeriv_eq]
    exact ih fun z hz ↦ (hf z hz).deriv

private lemma iteratedDeriv_finset_prod_sub_eq_zero {ι : Type*} (s : Finset ι)
    (A B : ι → ℂ → ℂ) {k : ℕ}
    (hA : ∀ i ∈ s, AnalyticAt ℂ (A i) 0) (hB : ∀ i ∈ s, AnalyticAt ℂ (B i) 0)
    (hsub : ∀ i ∈ s, ∀ m < k + 1, iteratedDeriv m (fun u : ℂ ↦ A i u - B i u) 0 = 0) :
    ∀ m < k + 1, iteratedDeriv m (fun u : ℂ ↦ ∏ i ∈ s, A i u - ∏ i ∈ s, B i u) 0 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    have hAa := hA a (Finset.mem_insert_self a s)
    have hBa := hB a (Finset.mem_insert_self a s)
    have hAs : AnalyticAt ℂ (fun u ↦ ∏ i ∈ s, A i u) 0 := by
      convert Finset.analyticAt_prod s fun i hi ↦ hA i (Finset.mem_insert_of_mem hi) using 1
      ext u; simp
    have hBs : AnalyticAt ℂ (fun u ↦ ∏ i ∈ s, B i u) 0 := by
      convert Finset.analyticAt_prod s fun i hi ↦ hB i (Finset.mem_insert_of_mem hi) using 1
      ext u; simp
    rw [show (fun u : ℂ ↦ ∏ i ∈ insert a s, A i u - ∏ i ∈ insert a s, B i u) =
        fun u : ℂ ↦ (A a u - B a u) * ∏ i ∈ s, A i u +
          B a u * (∏ i ∈ s, A i u - ∏ i ∈ s, B i u) from
      funext fun u ↦ by simp only [Finset.prod_insert ha]; ring]
    refine (iteratedDeriv_fun_add (n := m) ((hAa.sub hBa).mul hAs).contDiffAt
      (hBa.mul (hAs.sub hBs)).contDiffAt).trans ?_
    have h1 : iteratedDeriv m ((A a - B a) * fun u ↦ ∏ i ∈ s, A i u) 0 = 0 :=
      (iteratedDeriv_fun_mul (n := m) (hAa.sub hBa).contDiffAt hAs.contDiffAt).trans
        (Finset.sum_eq_zero fun r hr ↦ by
          have hz : iteratedDeriv r (A a - B a) 0 = 0 :=
            hsub a (Finset.mem_insert_self a s) r
              (lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hr) hm)
          rw [hz]; ring)
    have h2 : iteratedDeriv m
        (B a * ((fun u ↦ ∏ i ∈ s, A i u) - fun u ↦ ∏ i ∈ s, B i u)) 0 = 0 :=
      (iteratedDeriv_fun_mul (n := m) hBa.contDiffAt (hAs.sub hBs).contDiffAt).trans
        (Finset.sum_eq_zero fun r hr ↦ by
          have := Finset.mem_range_succ_iff.mp hr
          have hz : iteratedDeriv (m - r)
              ((fun u ↦ ∏ i ∈ s, A i u) - fun u ↦ ∏ i ∈ s, B i u) 0 = 0 :=
            ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)) (m - r) (by omega)
          rw [hz]; ring)
    rw [h1, h2, add_zero]

private lemma zonalPolyOnePart_matrix_one (d k : ℕ) :
    zonalPolyOnePart k (1 : Matrix (Fin d) (Fin d) ℝ) =
      risingFactorial ((d : ℝ) / 2) k / risingFactorial (1 / 2) k := by
  by_cases hk : k = 0
  · subst hk; simp
  rw [zonalPolyOnePart_def]
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  suffices hsum_eq :
      (∑ idx ∈ partitionIndexSet k, ∏ j : Fin k, ((d : ℝ) ^ (idx j).val) /
        (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)) =
      risingFactorial ((d : ℝ) / 2) k / (k.factorial : ℝ) by
    have htr1 : ∀ j : Fin k, ((1 : Matrix (Fin d) (Fin d) ℝ) ^ (j.val + 1)).trace = (d : ℝ) :=
      fun _ ↦ by simp [Matrix.trace_one]
    simp_rw [htr1]; rw [hsum_eq]; field_simp [hkf_ne]
  apply Complex.ofReal_injective
  let c : ℂ := (d : ℂ) / 2
  let f₁ : ℂ → ℂ := fun u ↦ 1 / (1 - u) ^ c
  let f₂ : ℂ → ℂ := fun u ↦
    ∏ j : Fin k, Complex.exp ((c / ((j.val + 1 : ℕ) : ℂ)) * u ^ (j.val + 1))
  let a₁ : ℕ → ℂ := fun n ↦ Ring.choose (c + (n : ℂ) - 1) n
  let b : Fin k → ℕ → ℂ := fun j m ↦
    if (j.val + 1) ∣ m then
      (c / ((j.val + 1 : ℕ) : ℂ)) ^ (m / (j.val + 1)) / (((m / (j.val + 1)).factorial : ℂ))
    else 0
  let a₂ : ℕ → ℂ := fun n ↦
    ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
      (fun m ↦ ∑ j : Fin k, m j = n), ∏ j : Fin k, b j (m j)
  have hf₁_ps : HasFPowerSeriesOnBall f₁ (.ofScalars ℂ a₁) 0 1 := by
    simpa [f₁, a₁] using Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero c
  have hf₂_ps : HasFPowerSeriesOnBall f₂ (.ofScalars ℂ a₂) 0 1 :=
    hasFPowerSeriesOnBall_fin_prod k _ b zero_lt_one fun j ↦
      (hasFPowerSeriesOnBall_exp_monomial (c / ((j.val + 1 : ℕ) : ℂ)) (by omega)).mono
        zero_lt_one le_top
  have hrel : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      f₂ u - f₁ u = f₁ u *
        (Complex.exp (c * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
          (1 - u) ^ c - 1) := by
    intro u hu; rw [Metric.mem_ball, dist_zero_right] at hu
    have hslit : 1 - u ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one (by simpa using hu : ‖-u‖ < 1)
    have hcp_ne : (1 - u) ^ c ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit)]
      exact Complex.exp_ne_zero _
    have hf₂_eq : f₂ u =
        Complex.exp (c * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) := by
      dsimp only [f₂]; rw [← Complex.exp_sum, Finset.mul_sum]
      exact congr_arg Complex.exp (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hf₂_eq]; dsimp only [f₁]; field_simp [hcp_ne]
  have hderiv_k : iteratedDeriv k f₂ 0 = iteratedDeriv k f₁ 0 := by
    have hev : (fun u : ℂ ↦ f₂ u - f₁ u) =ᶠ[nhds 0] fun u : ℂ ↦ f₁ u *
        (Complex.exp (c * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
          (1 - u) ^ c - 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u hu using hrel u hu
    have hsub : iteratedDeriv k (fun u : ℂ ↦ f₂ u - f₁ u) 0 = 0 := by
      have hexp_an : AnalyticAt ℂ
          (fun u : ℂ ↦ Complex.exp (c * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)))
          0 := AnalyticAt.cexp (by fun_prop)
      rw [hev.iteratedDeriv_eq]
      refine (iteratedDeriv_fun_mul (n := k) hf₁_ps.analyticAt.contDiffAt
        ((hexp_an.mul (one_sub_cpow_hasFPowerSeriesOnBall c).analyticAt).sub
          analyticAt_const).contDiffAt).trans ?_
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hz : iteratedDeriv (k - r) (((fun u : ℂ ↦ Complex.exp
            (c * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ))) *
            fun u : ℂ ↦ (1 - u) ^ c) - fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 :=
          exp_log_series_remainder_order (k := k) c (k - r) (by omega)
        rw [hz, mul_zero]
    rw [iteratedDeriv_fun_sub hf₂_ps.analyticAt.contDiffAt hf₁_ps.analyticAt.contDiffAt] at hsub
    exact sub_eq_zero.mp hsub
  rw [iteratedDeriv_ofScalars_zero hf₂_ps k, iteratedDeriv_ofScalars_zero hf₁_ps k] at hderiv_k
  have ha₁_cast : a₁ k = ((risingFactorial ((d : ℝ) / 2) k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    simp only [a₁, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), mul_comm, ← nsmul_eq_mul,
      ← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_smeval_eq_ascPochhammer,
      risingFactorial_def, ← (by simp [c] : (((d : ℝ) / 2 : ℝ) : ℂ) = c),
      ascPochhammer_eval_ofReal]
  have ha₂_cast : a₂ k =
      ((∑ idx ∈ partitionIndexSet k, ∏ j : Fin k, ((d : ℝ) ^ (idx j).val) /
        (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) : ℝ) : ℂ) := by
    let S_all := (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
      (fun m ↦ ∑ j : Fin k, m j = k)
    have ha₂_sub : a₂ k =
        ∑ m ∈ S_all.filter (fun m ↦ ∀ j : Fin k, (j.val + 1) ∣ m j), ∏ j : Fin k, b j (m j) := by
      refine (Finset.sum_subset (Finset.filter_subset _ S_all) ?_).symm
      intro m hm hndvd; rw [Finset.mem_filter] at hndvd; push Not at hndvd
      obtain ⟨j₀, hj₀⟩ := hndvd hm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [b, hj₀])
    rw [ha₂_sub, sum_piFinset_dvd_eq_partitionIndexSet]
    simp only [Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [b, dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < j.val + 1), c]
    push_cast; rw [div_pow, mul_pow, div_pow, div_div, div_div]; ring
  rw [← ha₂_cast, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hderiv_k,
    ha₁_cast]

private lemma gaussian_quadForm_pow_integral {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, lam i * (z.ofLp i) ^ 2) ^ k *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) =
    2 ^ k * risingFactorial (1 / 2) k * zonalPolyOnePart k (Matrix.diagonal lam) := by
  let Q : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, lam i * (x i) ^ 2
  let Q_abs : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, |lam i| * (x i) ^ 2
  let φ : (Fin d → ℝ) → ℝ := fun x ↦
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ i : Fin d, (x i) ^ 2) / 2)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun _ ↦ by dsimp [φ]; positivity
  have hqa_nn : ∀ x, 0 ≤ Q_abs x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hQ_abs_le : ∀ (n : ℕ) (x : Fin d → ℝ), |Q x ^ n * φ x| ≤ Q_abs x ^ n * φ x := by
    intro n x
    have hQ_le : |Q x| ≤ Q_abs x := (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_sq])
    rw [abs_mul, abs_pow, abs_of_nonneg (hφ_nn x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hQ_le n) (hφ_nn x)
  have heq_pi :
      (∫ z : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, lam i * (z.ofLp i) ^ 2) ^ k *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))) =
      ∫ x : Fin d → ℝ, Q x ^ k * φ x := by
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      have hnorm : ‖z‖ ^ 2 = ∑ i : Fin d, (z.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
      simp [Q, φ, hnorm])
  rw [heq_pi]
  set M : ℝ := ∑ i : Fin d, |lam i|
  set δ : ℝ := 1 / (4 * (M + 1))
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hδ_pos : 0 < δ := by positivity
  have hlam_le : ∀ i : Fin d, |lam i| ≤ M := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)
  have habs_le : ∀ i : Fin d, |(|lam i|)| ≤ M := fun i ↦ by rw [abs_abs]; exact hlam_le i
  have hbound_small : ∀ (w : Fin d → ℝ) {s : ℝ},
      (∀ i, |w i| ≤ M) → |s| < δ → ∀ i : Fin d, 1 / 2 < 1 - 2 * s * w i := by
    intro w s hw hs i
    have habs : |2 * s * w i| ≤ 2 * δ * M := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs.le zero_le_two) (hw i) (abs_nonneg _)
        (by positivity)
    have h2 : δ * M < 1 / 4 := by
      dsimp [δ]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [(lt_of_abs_lt (by linarith : |2 * s * w i| < 1 / 2))]
  have hgauss_prod : ∀ (w : Fin d → ℝ) {s : ℝ},
      (∀ i, |w i| ≤ M) → |s| < δ →
        Integrable (fun x : Fin d → ℝ ↦ Real.exp (s * ∑ i : Fin d, w i * (x i) ^ 2) * φ x) ∧
        (∫ x : Fin d → ℝ, Real.exp (s * ∑ i : Fin d, w i * (x i) ^ 2) * φ x) =
          ∏ i : Fin d, (1 - 2 * s * w i) ^ (-(1 / 2 : ℝ)) := by
    intro w s hw hs
    let f1d : Fin d → ℝ → ℝ := fun i y ↦
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 - 2 * s * w i) / 2) * y ^ 2)
    have hprod_eq : (fun x : Fin d → ℝ ↦ Real.exp (s * ∑ i : Fin d, w i * (x i) ^ 2) * φ x) =
        fun x : Fin d → ℝ ↦ ∏ i : Fin d, f1d i (x i) := by
      ext x; dsimp only [f1d, φ]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi), ← Real.exp_sum, mul_comm, mul_assoc,
        ← Real.exp_add, show -(1 / 2 : ℝ) * (d : ℝ) = -(d : ℝ) / 2 by ring]
      congr 2; simp only [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hprod_eq]
    refine ⟨Integrable.fintype_prod fun i ↦
      (integrable_exp_neg_mul_sq (by linarith [hbound_small w hw hs i])).const_mul _, ?_⟩
    rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi_pos : 0 < 1 - 2 * s * w i := by linarith [hbound_small w hw hs i]
    dsimp only [f1d]
    rw [integral_const_mul, integral_gaussian ((1 - 2 * s * w i) / 2),
      show Real.pi / ((1 - 2 * s * w i) / 2) = (2 * Real.pi) * (1 - 2 * s * w i)⁻¹ by
        field_simp [hi_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.inv_rpow hi_pos.le, ← Real.rpow_neg hi_pos.le, ← mul_assoc,
      ← Real.rpow_add (by positivity)]
    norm_num
  have hQ_int : ∀ n : ℕ, Integrable (fun x : Fin d → ℝ ↦ Q_abs x ^ n * φ x) := by
    intro n; set s₀ : ℝ := δ / 2; have hs₀_pos : 0 < s₀ := half_pos hδ_pos
    obtain ⟨hint_exp, _⟩ := hgauss_prod (fun i ↦ |lam i|) habs_le
      (by rw [abs_of_pos hs₀_pos]; exact half_lt_self hδ_pos)
    refine (hint_exp.const_mul ((n.factorial : ℝ) / s₀ ^ n)).mono'
      (by unfold Q_abs φ; fun_prop : Continuous fun x ↦ Q_abs x ^ n * φ x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hqa_nn x) n) (hφ_nn x))]
    have hpow_le : (s₀ * Q_abs x) ^ n / (n.factorial : ℝ) ≤ Real.exp (s₀ * Q_abs x) :=
      (Real.sum_le_exp_of_nonneg (mul_nonneg hs₀_pos.le (hqa_nn x)) (n + 1)).trans'
        (Finset.single_le_sum
          (fun r _ ↦ div_nonneg (pow_nonneg (mul_nonneg hs₀_pos.le (hqa_nn x)) r)
            (Nat.cast_nonneg _)) (Finset.self_mem_range_succ n))
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc Q_abs x ^ n * φ x = ((n.factorial : ℝ) / s₀ ^ n) *
            (((s₀ * Q_abs x) ^ n / (n.factorial : ℝ)) * φ x) := by
          rw [mul_pow]; field_simp [hs₀_pos.ne', hfac_pos.ne']
      _ ≤ ((n.factorial : ℝ) / s₀ ^ n) * (Real.exp (s₀ * Q_abs x) * φ x) := by gcongr
  have hseries_real : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      (∏ i : Fin d, (1 - 2 * t * lam i) ^ (-(1 / 2 : ℝ))) =
        ∑' n : ℕ, ((∫ x : Fin d → ℝ, Q x ^ n * φ x) / (n.factorial : ℝ)) * t ^ n := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right] at ht
    obtain ⟨_, hmgf⟩ := hgauss_prod lam hlam_le ht
    obtain ⟨hint_abs, _⟩ := hgauss_prod (fun i ↦ |lam i|) habs_le (by rwa [abs_abs])
    rw [← hmgf]
    have hexp_tsum : (fun x : Fin d → ℝ ↦ Real.exp (t * Q x) * φ x) =
        fun x : Fin d → ℝ ↦ ∑' n : ℕ, (Q x ^ n / (n.factorial : ℝ)) * t ^ n * φ x := by
      ext x; rw [Real.exp_eq_exp_ℝ]
      have hsum_exp := (NormedSpace.expSeries_div_hasSum_exp (t * Q x)).congr_fun
        fun n ↦ by rw [mul_pow, mul_comm (t ^ n), mul_div_assoc]
      rw [← hsum_exp.tsum_eq, ← tsum_mul_right]; exact tsum_congr fun n ↦ by ring
    rw [hexp_tsum, MeasureTheory.integral_tsum]
    · refine tsum_congr fun n ↦ ?_
      rw [show (fun x : Fin d → ℝ ↦ (Q x ^ n / (n.factorial : ℝ)) * t ^ n * φ x) =
        fun x : Fin d → ℝ ↦ (t ^ n / (n.factorial : ℝ)) * (Q x ^ n * φ x) by ext x; ring,
        integral_const_mul]; ring
    · intro n; exact (by unfold Q φ; fun_prop : Continuous fun x : Fin d → ℝ ↦
        (Q x ^ n / (n.factorial : ℝ)) * t ^ n * φ x).aestronglyMeasurable
    · have hdom_tsum :
          (∑' n : ℕ, ∫⁻ x : Fin d → ℝ, ‖(Q x ^ n / (n.factorial : ℝ)) * t ^ n * φ x‖ₑ) ≤
          ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (|t| * Q_abs x) * φ x) := by
        calc (∑' n : ℕ, ∫⁻ x : Fin d → ℝ, ‖(Q x ^ n / (n.factorial : ℝ)) * t ^ n * φ x‖ₑ)
            ≤ ∑' n : ℕ, ∫⁻ x : Fin d → ℝ,
                ENNReal.ofReal ((Q_abs x ^ n / (n.factorial : ℝ)) * |t| ^ n * φ x) := by
              refine tsum_le_tsum fun n ↦ lintegral_mono fun x ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul, abs_div, abs_pow,
                abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ _)]
              calc (|Q x| ^ n / (n.factorial : ℝ)) * |t ^ n| * |φ x|
                  = |Q x ^ n * φ x| * (|t| ^ n / (n.factorial : ℝ)) := by
                    simp only [φ, abs_mul, abs_pow]; ring
                _ ≤ (Q_abs x ^ n * φ x) * (|t| ^ n / (n.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_right (hQ_abs_le n x) (by positivity)
                _ = (Q_abs x ^ n / (n.factorial : ℝ)) * |t| ^ n * φ x := by ring
          _ = ∫⁻ x : Fin d → ℝ,
                ∑' n : ℕ, ENNReal.ofReal ((Q_abs x ^ n / (n.factorial : ℝ)) * |t| ^ n * φ x) :=
            (lintegral_tsum fun n ↦ (ENNReal.measurable_ofReal.comp
              (by unfold Q_abs φ; fun_prop : Continuous fun x : Fin d → ℝ ↦
                (Q_abs x ^ n / (n.factorial : ℝ)) * |t| ^ n * φ x).measurable).aemeasurable).symm
          _ = ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (|t| * Q_abs x) * φ x) := by
            refine lintegral_congr fun x ↦ ?_
            have hsum_exp : HasSum (fun n : ℕ ↦ (Q_abs x ^ n / (n.factorial : ℝ)) * |t| ^ n * φ x)
                (Real.exp (|t| * Q_abs x) * φ x) := by
              rw [Real.exp_eq_exp_ℝ]
              exact ((NormedSpace.expSeries_div_hasSum_exp (|t| * Q_abs x)).mul_right
                (φ x)).congr_fun fun n ↦ by rw [mul_pow]; ring
            exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              hsum_exp.summable).symm.trans (congr_arg ENNReal.ofReal hsum_exp.tsum_eq)
      have hfin : (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (|t| * Q_abs x) * φ x)) ≠ ⊤ := by
        rw [show (fun x : Fin d → ℝ ↦ ENNReal.ofReal (Real.exp (|t| * Q_abs x) * φ x)) =
          fun x ↦ ‖Real.exp (|t| * ∑ i : Fin d, |lam i| * (x i) ^ 2) * φ x‖ₑ from
            funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn x))]]
        exact hint_abs.2.ne
      exact ne_top_of_le_ne_top hfin hdom_tsum
  let H : ℂ → ℂ := fun u ↦ ∏ i : Fin d, (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ))
  have hball_map : ∀ (i : Fin d) {u : ℂ}, u ∈ Metric.ball (0 : ℂ) δ →
      2 * (lam i : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
    intro i u hu; rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 2 * |lam i| * ‖u‖ ≤ 2 * M * δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hlam_le i) zero_le_two) hu.le (norm_nonneg u)
        (by positivity)
    have h2 : 2 * M * δ < 1 := by
      dsimp [δ]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hH_ball : ∀ u ∈ Metric.ball (0 : ℂ) δ, ∀ i : Fin d,
      1 - 2 * (lam i : ℂ) * u ∈ Complex.slitPlane := fun u hu i ↦ by
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
      (by rw [norm_neg]; simpa [Metric.mem_ball, dist_zero_right] using hball_map i hu :
        ‖-(2 * (lam i : ℂ) * u)‖ < 1)
  have hH_an : ∀ u ∈ Metric.ball (0 : ℂ) δ, AnalyticAt ℂ H u := fun u hu ↦
    Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
      (analyticAt_const.sub ((analyticAt_const.mul analyticAt_const).mul analyticAt_id)).cpow
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (-(1 / 2 : ℂ))) u) (hH_ball u hu i)
  have hH_real : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      (H (t : ℂ)).re = ∏ i : Fin d, (1 - 2 * t * lam i) ^ (-(1 / 2 : ℝ)) := by
    intro t ht; rw [Metric.mem_ball, dist_zero_right] at ht
    have hfactor : ∀ i : Fin d, (1 - 2 * (lam i : ℂ) * (t : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (((1 - 2 * t * lam i) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := fun i ↦ by
      have hpos : 0 < 1 - 2 * t * lam i := by linarith [hbound_small lam hlam_le ht i]
      rw [show 1 - 2 * (lam i : ℂ) * (t : ℂ) = ((1 - 2 * t * lam i : ℝ) : ℂ) by push_cast; ring,
        show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hpos.le]
    dsimp only [H]; simp_rw [hfactor]; rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hderiv_re : iteratedDeriv k (fun t : ℝ ↦ (H (t : ℂ)).re) 0 =
      ∫ x : Fin d → ℝ, Q x ^ k * φ x := by
    let c : ℕ → ℝ := fun n ↦ (∫ x : Fin d → ℝ, Q x ^ n * φ x) / (n.factorial : ℝ)
    have hsumm_c : ∀ r' : NNReal, (r' : ℝ) < δ →
        Summable fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℝ c n‖ * (r' : ℝ) ^ n := by
      intro r' hr'
      obtain ⟨hint_abs, _⟩ := hgauss_prod (fun i ↦ |lam i|) habs_le
        (by rw [abs_abs, abs_of_nonneg r'.coe_nonneg]; exact hr')
      have hsum_dom : Summable fun n : ℕ ↦
          ((∫ x : Fin d → ℝ, Q_abs x ^ n * φ x) / (n.factorial : ℝ)) * (r' : ℝ) ^ n := by
        refine summable_of_sum_range_le
          (c := ∫ x : Fin d → ℝ, Real.exp ((r' : ℝ) * Q_abs x) * φ x)
          (fun n ↦ mul_nonneg (div_nonneg (integral_nonneg fun x ↦
            mul_nonneg (pow_nonneg (hqa_nn x) n) (hφ_nn x)) (Nat.cast_nonneg _))
            (pow_nonneg r'.coe_nonneg n)) (fun N ↦ ?_)
        have hterm_int : ∀ n : ℕ, Integrable
            (fun x : Fin d → ℝ ↦ ((r' : ℝ) ^ n / (n.factorial : ℝ)) * (Q_abs x ^ n * φ x)) :=
          fun n ↦ (hQ_int n).const_mul _
        have hint_sum : ∀ M, Integrable (fun x : Fin d → ℝ ↦
            ∑ n ∈ Finset.range M,
              ((r' : ℝ) ^ n / (n.factorial : ℝ)) * (Q_abs x ^ n * φ x)) := by
          intro M; induction M with
          | zero => simp
          | succ M ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hterm_int M)
        have hsum_eq :
            (∑ n ∈ Finset.range N,
              ((∫ x : Fin d → ℝ, Q_abs x ^ n * φ x) / (n.factorial : ℝ)) * (r' : ℝ) ^ n) =
            ∫ x : Fin d → ℝ, ∑ n ∈ Finset.range N,
              ((r' : ℝ) ^ n / (n.factorial : ℝ)) * (Q_abs x ^ n * φ x) := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]; simp_rw [Finset.sum_range_succ]
            rw [integral_add (hint_sum N) (hterm_int N), integral_const_mul]; ring
        rw [hsum_eq]
        refine integral_mono (hint_sum N)
          (by simpa [abs_of_nonneg r'.coe_nonneg] using hint_abs) fun x ↦ ?_
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hφ_nn x)
        exact (Real.sum_le_exp_of_nonneg (mul_nonneg r'.coe_nonneg (hqa_nn x)) N).trans_eq'
          (Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow]; ring)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_dom
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ _)]
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n.factorial)) (pow_nonneg r'.coe_nonneg n)
      calc |∫ x : Fin d → ℝ, Q x ^ n * φ x| ≤ ∫ x : Fin d → ℝ, |Q x ^ n * φ x| :=
          abs_integral_le_integral_abs
        _ ≤ ∫ x : Fin d → ℝ, Q_abs x ^ n * φ x :=
          integral_mono ((hQ_int n).mono' (by unfold Q φ; fun_prop :
              Continuous fun x ↦ Q x ^ n * φ x).abs.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_abs]; exact hQ_abs_le n y)) (hQ_int n) (hQ_abs_le n)
    have hps : HasFPowerSeriesOnBall (fun t : ℝ ↦ (H (t : ℂ)).re) (.ofScalars ℝ c) 0
        (ENNReal.ofReal δ) := by
      refine ⟨?_, ENNReal.ofReal_pos.mpr hδ_pos, fun {t} ht ↦ ?_⟩
      · refine ENNReal.le_of_forall_pos_nnreal_lt fun r' _ hlt ↦ ?_
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hlt
        exact FormalMultilinearSeries.le_radius_of_summable_norm _ (hsumm_c r' hlt)
      · rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_lt_ofReal_iff hδ_pos] at ht
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
          simpa [Metric.mem_ball, dist_zero_right] using ht
        rw [zero_add, hH_real t ht_ball, hseries_real t ht_ball]
        let r' : NNReal := ⟨|t|, abs_nonneg t⟩
        have hsumm_t : Summable fun n : ℕ ↦ c n * t ^ n :=
          Summable.of_norm ((hsumm_c r' ht).congr fun n ↦ by
            rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs]
            rfl)
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, c] using
          hsumm_t.hasSum
    rw [iteratedDeriv_eq_iteratedFDeriv, hps.iteratedFDeriv_eq_sum_of_completeSpace _]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, c]
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hkf_ne]; simp
  have hderiv_complex :
      (iteratedDeriv k H 0).re =
        2 ^ k * risingFactorial (1 / 2) k * zonalPolyOnePart k (Matrix.diagonal lam) := by
    let psum : Fin k → ℂ := fun j ↦ ∑ i : Fin d, (lam i : ℂ) ^ (j.val + 1)
    let coeff : Fin k → ℂ := fun j ↦
      ((2 : ℂ) ^ (j.val + 1) * psum j) / (2 * ((j.val + 1 : ℕ) : ℂ))
    let F : ℂ → ℂ := fun u ↦ ∏ j : Fin k, Complex.exp (coeff j * u ^ (j.val + 1))
    let b : Fin k → ℕ → ℂ := fun j m ↦
      if (j.val + 1) ∣ m then
        (coeff j) ^ (m / (j.val + 1)) / (((m / (j.val + 1)).factorial : ℂ))
      else 0
    let aF : ℕ → ℂ := fun n ↦
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
        (fun m ↦ ∑ j : Fin k, m j = n), ∏ j : Fin k, b j (m j)
    have hF_ps : HasFPowerSeriesOnBall F (.ofScalars ℂ aF) 0 ⊤ :=
      hasFPowerSeriesOnBall_fin_prod k (fun j u ↦ Complex.exp (coeff j * u ^ (j.val + 1))) b
        ENNReal.coe_lt_top fun j ↦ hasFPowerSeriesOnBall_exp_monomial (coeff j) (by omega)
    let P : Fin d → ℂ → ℂ := fun i u ↦
      Complex.exp ((1 / 2 : ℂ) *
        ∑ j : Fin k, (2 * (lam i : ℂ) * u) ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ))
    have hP_prod : ∀ u : ℂ, ∏ i : Fin d, P i u = F u := by
      intro u; dsimp only [P, F, coeff, psum]
      rw [← Complex.exp_sum, ← Complex.exp_sum]; refine congr_arg Complex.exp ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_pow]; rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    have hH_F_deriv : iteratedDeriv k H 0 = iteratedDeriv k F 0 := by
      have hdiff : iteratedDeriv k (fun u : ℂ ↦ H u - F u) 0 = 0 := by
        rw [show (fun u : ℂ ↦ H u - F u) = fun u : ℂ ↦
          ∏ i : Fin d, (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)) - ∏ i : Fin d, P i u by
          ext u; rw [hP_prod]]
        refine iteratedDeriv_finset_prod_sub_eq_zero Finset.univ
          (fun i u ↦ (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ))) P
          (fun i _ ↦ AnalyticAt.cpow (by fun_prop) analyticAt_const (by simp))
          (fun i _ ↦ by unfold P; fun_prop) (fun i _ m hm ↦ ?_) k (Nat.lt_succ_self k)
        let g₀ : ℂ → ℂ := fun w ↦
          Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin k, w ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
            (1 - w) ^ (1 / 2 : ℂ) - 1
        have hg₀_an_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ g₀ w := by
          intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
          have hslit : 1 - w ∈ Complex.slitPlane := by
            simpa [sub_eq_add_neg] using
              Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw : ‖-w‖ < 1)
          exact ((AnalyticAt.cexp (by fun_prop)).mul
            (AnalyticAt.cpow (by fun_prop) analyticAt_const hslit)).sub analyticAt_const
        have hev_i : (fun u : ℂ ↦ (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)) - P i u) =ᶠ[nhds 0]
            fun u : ℂ ↦
              -((1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ))) * g₀ (2 * (lam i : ℂ) * u) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with u hu
          have h1u_ne : 1 - 2 * (lam i : ℂ) * u ≠ 0 := Complex.slitPlane_ne_zero (hH_ball u hu i)
          have hcp_mul : (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)) *
              (1 - 2 * (lam i : ℂ) * u) ^ (1 / 2 : ℂ) = 1 := by
            rw [← Complex.cpow_add _ _ h1u_ne]; norm_num
          calc (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)) - P i u
              = (1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)) -
                  P i u * ((1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)) *
                    (1 - 2 * (lam i : ℂ) * u) ^ (1 / 2 : ℂ)) := by rw [hcp_mul, mul_one]
            _ = -((1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ))) * g₀ (2 * (lam i : ℂ) * u) := by
                dsimp only [g₀, P]; ring
        have hpre_an : AnalyticAt ℂ
            (fun u : ℂ ↦ -((1 - 2 * (lam i : ℂ) * u) ^ (-(1 / 2 : ℂ)))) 0 :=
          (AnalyticAt.cpow (by fun_prop) analyticAt_const (by simp)).neg
        have hcomp_an : AnalyticAt ℂ (fun u : ℂ ↦ g₀ (2 * (lam i : ℂ) * u)) (0 : ℂ) :=
          (by simpa using hg₀_an_ball 0 (Metric.mem_ball_self zero_lt_one) :
            AnalyticAt ℂ g₀ (2 * (lam i : ℂ) * 0)).comp (by fun_prop)
        rw [hev_i.iteratedDeriv_eq, iteratedDeriv_fun_mul hpre_an.contDiffAt hcomp_an.contDiffAt]
        have hcomp_deriv : ∀ (n : ℕ) (f : ℂ → ℂ),
              (∀ w ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ f w) → ∀ x ∈ Metric.ball (0 : ℂ) δ,
                iteratedDeriv n (fun u : ℂ ↦ f (2 * (lam i : ℂ) * u)) x =
                  (2 * (lam i : ℂ)) ^ n * iteratedDeriv n f (2 * (lam i : ℂ) * x) := by
          intro n; induction n with
          | zero => intro _ _ _ _; simp
          | succ n ihn =>
            intro f hf x hx; rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have hev_d : deriv (fun u : ℂ ↦ f (2 * (lam i : ℂ) * u)) =ᶠ[nhds x]
                fun u : ℂ ↦ (2 * (lam i : ℂ)) * deriv f (2 * (lam i : ℂ) * u) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hx] with u hu
              have hfd := (hf _ (hball_map i hu)).differentiableAt.hasDerivAt
              have hlin : HasDerivAt (fun z : ℂ ↦ 2 * (lam i : ℂ) * z) (2 * (lam i : ℂ)) u := by
                simpa using (hasDerivAt_id u).const_mul (2 * (lam i : ℂ))
              simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
                (hfd.comp u hlin).deriv
            have hderiv_an : AnalyticAt ℂ (fun u : ℂ ↦ deriv f (2 * (lam i : ℂ) * u)) x :=
              ((hf _ (hball_map i hx)).deriv).comp (by fun_prop)
            rw [hev_d.iteratedDeriv_eq, iteratedDeriv_const_mul _ hderiv_an.contDiffAt,
              ihn (deriv f) (fun w hw ↦ (hf w hw).deriv) x hx]; ring
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have := Finset.mem_range_succ_iff.mp hr
        rw [hcomp_deriv (m - r) g₀ hg₀_an_ball 0 (Metric.mem_ball_self hδ_pos), mul_zero,
          exp_log_series_remainder_order (1 / 2 : ℂ) (m - r) (by omega)]; ring
      rw [iteratedDeriv_fun_sub (hH_an 0 (Metric.mem_ball_self hδ_pos)).contDiffAt
        hF_ps.analyticAt.contDiffAt] at hdiff
      exact sub_eq_zero.mp hdiff
    rw [hH_F_deriv, iteratedDeriv_ofScalars_zero hF_ps k]
    have haF_cast : aF k = (((2 ^ k * risingFactorial (1 / 2) k *
          zonalPolyOnePart k (Matrix.diagonal lam)) / (k.factorial : ℝ) : ℝ) : ℂ) := by
      let S_all := (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
        (fun m ↦ ∑ j : Fin k, m j = k)
      have haF_sub : aF k =
          ∑ m ∈ S_all.filter (fun m ↦ ∀ j : Fin k, (j.val + 1) ∣ m j),
            ∏ j : Fin k, b j (m j) := by
        refine (Finset.sum_subset (Finset.filter_subset _ S_all) ?_).symm
        intro m hm hndvd; rw [Finset.mem_filter] at hndvd; push Not at hndvd
        obtain ⟨j₀, hj₀⟩ := hndvd hm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [b, hj₀])
      have hdiag_tr : ∀ j : Fin k,
          ((Matrix.diagonal lam) ^ (j.val + 1)).trace = ∑ i : Fin d, lam i ^ (j.val + 1) :=
        fun j ↦ by simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
      rw [haF_sub, sum_piFinset_dvd_eq_partitionIndexSet, zonalPolyOnePart_def]
      simp_rw [hdiag_tr]
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hrf_ne : risingFactorial (1 / 2) k ≠ 0 := (risingFactorial_pos (by norm_num) k).ne'
      rw [show (2 ^ k * risingFactorial (1 / 2) k *
            (((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
              ∑ idx ∈ partitionIndexSet k, ∏ j : Fin k,
                ((∑ i : Fin d, lam i ^ (j.val + 1)) ^ (idx j).val) /
                  (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val))) /
            (k.factorial : ℝ) =
          2 ^ k * ∑ idx ∈ partitionIndexSet k, ∏ j : Fin k,
            ((∑ i : Fin d, lam i ^ (j.val + 1)) ^ (idx j).val) /
              (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) by
        field_simp [hkf_ne, hrf_ne]]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum,
        Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have hpow2 : (2 : ℂ) ^ k = ∏ j : Fin k, ((2 : ℂ) ^ (j.val + 1)) ^ (idx j).val := by
        conv_lhs => rw [← (mem_partitionIndexSet.mp hidx)]
        rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_mul]
      rw [hpow2, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [b, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < j.val + 1), coeff, psum]; rw [div_pow, mul_pow]; ring
    rw [haF_cast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)]
  rw [← hderiv_re, iteratedDeriv_re_ofReal hδ_pos hH_an k, hderiv_complex]

/-! ### Sphere Polynomial Moment Identity -/

private lemma zonalPolyOnePart_eq_diagonal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (k : ℕ) :
    zonalPolyOnePart k S = zonalPolyOnePart k
        (Matrix.diagonal (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues) := by
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  rw [zonalPolyOnePart_def, zonalPolyOnePart_def]
  refine congr_arg _ (Finset.sum_congr rfl fun idx _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
  have htr : (S ^ (j.val + 1)).trace = ∑ i : Fin d, hH.eigenvalues i ^ (j.val + 1) := by
    simpa using hH.trace_pow_eq_sum_eigenvalues_pow (j.val + 1)
  rw [htr]; simp [Matrix.diagonal_pow]

private lemma sphere_quadForm_pow_eq_diagonal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (k : ℕ) :
    (∫ x : UnitSphere d, (quadForm S x.1) ^ k
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∫ x : UnitSphere d,
        (∑ i : Fin d, (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues i * (x.1.ofLp i) ^ 2) ^ k
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  let eig : Fin d → ℝ := hH.eigenvalues
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hspec : S = U * Matrix.diagonal eig * star U := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  let T_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 (star U *ᵥ x.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hT_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖T_lin x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖T_lin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        show (∑ i : Fin d, ‖(T_lin x).ofLp i‖ ^ 2) =
          (star U *ᵥ x.ofLp) ⬝ᵥ (star U *ᵥ x.ofLp) by simp [T_lin, dotProduct, sq],
        show (star U *ᵥ x.ofLp) ⬝ᵥ (star U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp by
          rw [hstar, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, Matrix.mulVec_mulVec, ← hstar, hU_mul_star,
            Matrix.one_mulVec]]
      simp [dotProduct, sq]
    nlinarith [norm_nonneg (T_lin x), norm_nonneg x]
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (⟨T_lin, hT_norm⟩ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] _).toLinearIsometryEquiv rfl
  let hφ_homeo : Homeomorph (UnitSphere d) (UnitSphere d) :=
    { toFun := Subtype.map T fun x hx ↦ by simpa using hx
      invFun := Subtype.map T.symm fun x hx ↦ by simpa using hx
      left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (T.apply_symm_apply x.1)
      continuous_toFun := Continuous.subtype_map T.continuous _
      continuous_invFun := Continuous.subtype_map T.symm.continuous _ }
  have hφ_mp :
      MeasurePreserving hφ_homeo (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hφ_homeo.continuous.measurable, ?_⟩
    rw [show (hφ_homeo : UnitSphere d → UnitSphere d) =
      Subtype.map T fun x hx ↦ by simpa using hx from rfl]
    exact T.map_uniformSphereMeasure
  conv_rhs => rw [← hφ_mp.integral_comp hφ_homeo.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg (· ^ k) ?_)
  calc quadForm S x.1 = x.1.ofLp ⬝ᵥ ((U * Matrix.diagonal eig * star U) *ᵥ x.1.ofLp) := by
        rw [quadForm_apply, hspec]; simp [dotProduct, Matrix.mulVec, mul_assoc, Finset.mul_sum]
    _ = (x.1.ofLp ᵥ* U) ⬝ᵥ (Matrix.diagonal eig *ᵥ (star U *ᵥ x.1.ofLp)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = (star U *ᵥ x.1.ofLp) ⬝ᵥ (Matrix.diagonal eig *ᵥ (star U *ᵥ x.1.ofLp)) := by
      rw [← Matrix.mulVec_transpose, ← hstar]
    _ = ∑ i : Fin d, eig i * ((hφ_homeo x).1.ofLp i) ^ 2 := by
      change (star U *ᵥ x.1.ofLp) ⬝ᵥ (Matrix.diagonal eig *ᵥ (star U *ᵥ x.1.ofLp)) =
        ∑ i : Fin d, eig i * (star U *ᵥ x.1.ofLp) i ^ 2
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact spherical polynomial moment identity: for $d \ge 1$, $k \ge 0$, and real symmetric
$S \in \mathbb{R}^{d \times d}$,
$\int_{\mathcal{S}^{d-1}} (x' S x)^k\,\mathrm{d}x =
\frac{(1/2)_k}{(d/2)_k} C_{(k)}(S)$. -/
theorem sphere_quadForm_pow_integral {d : ℕ} [NeZero d] (k : ℕ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ∫ x : UnitSphere d, (quadForm S x.1) ^ k ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) * zonalPolyOnePart k S := by
  rw [sphere_quadForm_pow_eq_diagonal hS k, zonalPolyOnePart_eq_diagonal hS k]
  let eig : Fin d → ℝ := (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (∑ i : Fin d, eig i * (z.ofLp i) ^ 2) ^ k
  let P₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z‖ ^ (2 * k)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hP₁_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ P₁ z * g z) := by
    refine (MeasureTheory.integrable_fun_norm_addHaar (μ := volume) (f := fun r : ℝ ↦
      r ^ (2 * k) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2)))).mpr ?_
    rw [hfinrank]
    have hbase : Integrable (fun r : ℝ ↦ r ^ (((d - 1 : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * r ^ 2)) (volume.restrict (Set.Ioi 0)) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity))
    refine (hbase.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    dsimp only; rw [smul_eq_mul, Real.rpow_add hr, Real.rpow_natCast, Real.rpow_natCast,
      show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]; ring
  have hP_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ P z * g z) := by
    let M : ℝ := ∑ i : Fin d, |eig i|
    refine (hP₁_int.const_mul (M ^ k)).mono'
      (by unfold P g; fun_prop : Continuous fun z ↦ P z * g z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hg_nn : 0 ≤ g z := by dsimp [g]; positivity
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hbase : |∑ i : Fin d, eig i * (z.ofLp i) ^ 2| ≤ M * ‖z‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      rw [abs_mul, abs_sq, ← sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le z i) 2) (abs_nonneg _)
    have hP_abs : |P z| ≤ M ^ k * P₁ z := by
      dsimp only [P, P₁]; rw [abs_pow, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hbase k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
    exact (mul_le_mul_of_nonneg_right hP_abs hg_nn).trans_eq (by ring)
  let R : ℝ := ∫ r in Set.Ioi (0 : ℝ),
    r ^ (d - 1) * (r ^ (2 * k) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2)))
  have hpolar_P : (∫ z : EuclideanSpace ℝ (Fin d), P z * g z) =
      R * ∫ u : UnitSphere d, P u.1 ∂volume.toSphere := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hP_int, hfinrank,
      setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_, integral_mul_const]
    have hru : ∀ u : UnitSphere d, P (r • u.1) * g (r • u.1) =
        (r ^ (2 * k) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2))) * P u.1 := by
      intro u
      have hnorm_ru : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, (by simp : ‖u.1‖ = 1), mul_one]
      have hP_ru : P (r • u.1) = r ^ (2 * k) * P u.1 := by
        dsimp only [P]
        rw [show (∑ i : Fin d, eig i * ((r • u.1).ofLp i) ^ 2) =
            r ^ 2 * ∑ i : Fin d, eig i * (u.1.ofLp i) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul]; ring, mul_pow, ← pow_mul]
      dsimp only [g]; rw [hP_ru, hnorm_ru]; ring
    simp_rw [hru]; rw [integral_const_mul, smul_eq_mul]; ring
  have hpolar_P₁ : (∫ z : EuclideanSpace ℝ (Fin d), P₁ z * g z) =
      R * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hP₁_int, hfinrank,
      setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_, integral_mul_const]
    have hru : ∀ u : UnitSphere d, P₁ (r • u.1) * g (r • u.1) =
        r ^ (2 * k) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2)) := fun u ↦ by
      dsimp only [P₁, g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, (by simp : ‖u.1‖ = 1), mul_one]
    simp_rw [hru]; rw [integral_const, Measure.real_def, smul_eq_mul, smul_eq_mul]; ring
  have hgauss_P₁ : (∫ z : EuclideanSpace ℝ (Fin d), P₁ z * g z) =
      2 ^ k * risingFactorial ((d : ℝ) / 2) k := by
    have hP₁_eq : (∫ z : EuclideanSpace ℝ (Fin d), P₁ z * g z) =
        ∫ z : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, (1 : ℝ) * (z.ofLp i) ^ 2) ^ k * g z :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        have hnorm : ‖z‖ ^ 2 = ∑ i : Fin d, (1 : ℝ) * (z.ofLp i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
        dsimp only [P₁]; rw [pow_mul, hnorm])
    rw [hP₁_eq, gaussian_quadForm_pow_integral (fun _ : Fin d ↦ (1 : ℝ)) k,
      show Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ)) = (1 : Matrix (Fin d) (Fin d) ℝ) by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
      zonalPolyOnePart_matrix_one d k, mul_assoc]
    exact congr_arg _
      (mul_div_cancel₀ _ (risingFactorial_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne')
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hR_vol_ne :
      R * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ ≠ 0 := by
    rw [← hpolar_P₁, hgauss_P₁]
    exact (mul_pos (by positivity) (risingFactorial_pos (by positivity) k)).ne'
  rw [uniformSphereMeasure_def (EuclideanSpace ℝ (Fin d)), integral_smul_measure,
    ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  calc ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ)⁻¹ *
        ∫ u : UnitSphere d, P u.1 ∂volume.toSphere
      = (R * ∫ u : UnitSphere d, P u.1 ∂volume.toSphere) /
          (R * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ) := by
        field_simp [left_ne_zero_of_mul hR_vol_ne, right_ne_zero_of_mul hR_vol_ne]
    _ = (2 ^ k * risingFactorial (1 / 2) k * zonalPolyOnePart k (Matrix.diagonal eig)) /
          (2 ^ k * risingFactorial ((d : ℝ) / 2) k) := by
        rw [← hpolar_P, gaussian_quadForm_pow_integral eig k, ← hpolar_P₁, hgauss_P₁]
    _ = (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
          zonalPolyOnePart k (Matrix.diagonal eig) := by
        field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0),
          (risingFactorial_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2) k).ne']

/-! ### Zonal Polynomial Series for the Normalizing Constant -/

private lemma abs_quadForm_le_frobNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : UnitSphere d) : |quadForm S x.1| ≤ ‖S‖ := by
  have hsum_sq : ∑ i : Fin d, (x.1.ofLp i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x.1
    rw [(by simp : ‖x.1‖ = 1), one_pow] at h; simpa [sq_abs] using h.symm
  rw [quadForm_apply, show (∑ i : Fin d, ∑ j : Fin d, x.1.ofLp i * S i j * x.1.ofLp j) =
      ∑ i : Fin d, x.1.ofLp i * ∑ j : Fin d, S i j * x.1.ofLp j from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  have h1 := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d ↦ x.1.ofLp i) (fun i : Fin d ↦ ∑ j : Fin d, S i j * x.1.ofLp j))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), hsum_sq,
    Real.sqrt_one, one_mul] at h1
  have hcs2 : (∑ i : Fin d, (∑ j : Fin d, S i j * x.1.ofLp j) ^ 2) ≤ ‖S‖ ^ 2 := by
    calc (∑ i : Fin d, (∑ j : Fin d, S i j * x.1.ofLp j) ^ 2)
        ≤ ∑ i : Fin d, (∑ j : Fin d, S i j ^ 2) * (∑ j : Fin d, (x.1.ofLp j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ S i j) (fun j ↦ x.1.ofLp j)
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖S i j‖ ^ (2 : ℝ) := by
          simp only [hsum_sq, mul_one, Real.norm_eq_abs, sq_abs, Real.rpow_two]
      _ = ((∑ i : Fin d, ∑ j : Fin d, ‖S i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          symm; rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity)]; norm_num
      _ = ‖S‖ ^ 2 := by rw [Matrix.frobenius_norm_def]
  exact h1.trans ((Real.sqrt_le_sqrt hcs2).trans_eq (Real.sqrt_sq (norm_nonneg S)))

private lemma norm_zonal_term_le {d : ℕ} [NeZero d] (k : ℕ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ‖(risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ))‖ ≤
      ‖S‖ ^ k / (k.factorial : ℝ) := by
  have heq :
      (∫ x : UnitSphere d, (quadForm S x.1) ^ k / (k.factorial : ℝ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ)) := by
    rw [integral_div, sphere_quadForm_pow_integral k hS]; ring
  have hpt : ∀ x : UnitSphere d,
      |(quadForm S x.1) ^ k / (k.factorial : ℝ)| ≤ ‖S‖ ^ k / (k.factorial : ℝ) := fun x ↦ by
    rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_quadForm_le_frobNorm S x) k) (Nat.cast_nonneg _)
  rw [← heq, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall hpt)).trans_eq (by simp))

/-- Zonal polynomial series expansion of the Bingham normalizing constant
$\Psi_d(S) = \sum_{k=0}^\infty \frac{(1/2)_k}{(d/2)_k} \frac{C_{(k)}(S)}{k!}$ for $d \ge 1$ and
real symmetric $S$. -/
theorem binghamNormalizingConst_eq_tsum {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    Summable (fun k : ℕ ↦
      (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ))) ∧
    binghamNormalizingConst d S =
      ∑' k : ℕ,
        (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
          (zonalPolyOnePart k S / (k.factorial : ℝ)) := by
  have hterm_eq : ∀ k : ℕ,
      (∫ x : UnitSphere d, (quadForm S x.1) ^ k / (k.factorial : ℝ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ)) := fun k ↦ by
    rw [integral_div, sphere_quadForm_pow_integral k hS]; ring
  have hpt_le : ∀ (k : ℕ) (x : UnitSphere d),
      |(quadForm S x.1) ^ k / (k.factorial : ℝ)| ≤ ‖S‖ ^ k / (k.factorial : ℝ) := fun k x ↦ by
    rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_quadForm_le_frobNorm S x) k) (Nat.cast_nonneg _)
  have hsumm : Summable fun k : ℕ ↦
      (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ)) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖S‖)
      fun k ↦ norm_zonal_term_le k hS
  refine ⟨hsumm, ?_⟩
  rw [binghamNormalizingConst_def,
    show (fun x : UnitSphere d ↦ Real.exp (quadForm S x.1)) =
      fun x : UnitSphere d ↦ ∑' k : ℕ, (quadForm S x.1) ^ k / (k.factorial : ℝ) from
      funext fun x ↦ by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp (quadForm S x.1)).tsum_eq.symm,
    MeasureTheory.integral_tsum]
  · exact tsum_congr hterm_eq
  · intro k; exact (by simp only [quadForm_apply]; fun_prop :
      Continuous fun x : UnitSphere d ↦
        (quadForm S x.1) ^ k / (k.factorial : ℝ)).aestronglyMeasurable
  · refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k ↦
      (lintegral_mono (g := fun _ : UnitSphere d ↦ ENNReal.ofReal (‖S‖ ^ k / (k.factorial : ℝ)))
        fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hpt_le k x)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one]))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (Real.summable_pow_div_factorial ‖S‖)]; exact ENNReal.ofReal_ne_top

/-- Absolute convergence of the zonal polynomial series for $\Psi_d(S)$:
for $d \ge 1$ and real symmetric $S$,
$\sum_{k=0}^\infty \left|\frac{(1/2)_k}{(d/2)_k} \frac{C_{(k)}(S)}{k!}\right| < \infty$. -/
theorem binghamNormalizingConst_series_summable_norm {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    Summable fun k : ℕ ↦
      ‖(risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ))‖ :=
  (binghamNormalizingConst_eq_tsum hS).1.norm

/-- Uniform convergence on compact sets of symmetric matrices for the zonal polynomial series
expansion of $\Psi_d(\Sigma)$. -/
theorem binghamNormalizingConst_tendstoUniformlyOn {d : ℕ} [NeZero d]
    {K : Set (Matrix (Fin d) (Fin d) ℝ)} (hK : IsCompact K)
    (hK_symm : ∀ S ∈ K, S.IsSymm) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun S : Matrix (Fin d) (Fin d) ℝ ↦
        ∑ k ∈ Finset.range N,
          (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
            (zonalPolyOnePart k S / (k.factorial : ℝ)))
      (binghamNormalizingConst d) Filter.atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  have hfu : ∀ (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ), S ∈ K →
      ‖(risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
        (zonalPolyOnePart k S / (k.factorial : ℝ))‖ ≤ M ^ k / (k.factorial : ℝ) := by
    intro k S hSK
    refine (norm_zonal_term_le k (hK_symm S hSK)).trans ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg S) ((Real.norm_of_nonneg (norm_nonneg S)) ▸ hM S hSK) k)
      (Nat.cast_nonneg _)
  have htend := tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial M) hfu
  refine htend.congr_right fun S hSK ↦ ?_
  exact (binghamNormalizingConst_eq_tsum (hK_symm S hSK)).2.symm

/-- Partial-sum decomposition $\Psi_d(S) = \sum_{k=0}^{m-1} \frac{(1/2)_k}{(d/2)_k}
\frac{C_{(k)}(S)}{k!} + R_m(S)$. -/
theorem binghamNormalizingConst_eq_partial_sum_add_remainder {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (m : ℕ) :
    binghamNormalizingConst d S =
      (∑ k ∈ Finset.range m,
        (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
          (zonalPolyOnePart k S / (k.factorial : ℝ))) +
        binghamTailRemainder d m S := by
  obtain ⟨hsumm, heq⟩ := binghamNormalizingConst_eq_tsum hS
  rw [heq, binghamTailRemainder_def, ← hsumm.sum_add_tsum_nat_add m]

end Papers.arxiv_2303_10290
