module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Rath, K. Sanjay Kumar, D. Vamshee
   Krishna, "The sharp bound of the third order Hankel determinant for inverse of Ozaki
   close-to-convex functions", arXiv:2310.02666, https://arxiv.org/abs/2310.02666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02666.InverseCoefficients

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ozaki–Kaplan Global Univalence and the Extremal Sharpness Witness

Proves that every Ozaki close-to-convex function $f \in \mathcal{F}$ belongs to Kaplan's
close-to-convex class `Complex.IsCloseToConvex` ($\mathcal{F} \subset \mathcal{K}$) and hence to
the univalent class `Complex.IsSchlicht` ($\mathcal{F} \subset \mathcal{S}$), identifying the third
Hankel determinant of the global inverse `Function.invFunOn f (Metric.ball 0 1)` with that of
`Complex.localInvZero f`. Constructs the extremal sharpness witness
$f_0(z) = z / \sqrt{1 - z^2} \in \mathcal{F}$, computes its Taylor coefficients $a_2, \dots, a_5$
and inverse Taylor coefficients $t_2, \dots, t_5$, and evaluates $|H_{3,1}(f_0^{-1})| = 1 / 16$.

## Main declarations

- `Papers.arxiv_2310_02666.IsOzakiCloseToConvex.isCloseToConvex`: inclusion
  $\mathcal{F} \subset \mathcal{K}$ into Kaplan's close-to-convex class.
- `Papers.arxiv_2310_02666.IsOzakiCloseToConvex.isSchlicht`: global univalence
  $\mathcal{F} \subset \mathcal{S}$ on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2310_02666.thirdHankelDet_invFunOn_eq_localInvZero`: equality of
  `thirdHankelDet` for `Function.invFunOn f (Metric.ball 0 1)` and `Complex.localInvZero f`.
- `Papers.arxiv_2310_02666.extremalOzakiFun`: extremal function $f_0(z) = z / \sqrt{1 - z^2}$,
  with `isOzakiCloseToConvex_extremalOzakiFun`.
- `Papers.arxiv_2310_02666.extremalOzakiFun_taylorCoeff`, `extremalOzakiFun_inv_taylorCoeff`:
  Taylor and inverse Taylor coefficients of $f_0$ up to degree five.
- `Papers.arxiv_2310_02666.thirdHankelDet_inv_extremalOzakiFun`,
  `norm_thirdHankelDet_inv_extremalOzakiFun`: evaluation $H_{3,1}(f_0^{-1}) = -1 / 16$ and
  $|H_{3,1}(f_0^{-1})| = 1 / 16$.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Section 1 (`main.tex` lines 116–125, Eq. (1.5)): `IsOzakiCloseToConvex.isCloseToConvex`,
  `IsOzakiCloseToConvex.isSchlicht`, `thirdHankelDet_invFunOn_eq_localInvZero`.
- Section 2, Theorem 2.1 sharpness (`main.tex` lines 331, 696): `extremalOzakiFun`,
  `isOzakiCloseToConvex_extremalOzakiFun`, `extremalOzakiFun_taylorCoeff`,
  `extremalOzakiFun_inv_taylorCoeff`, `thirdHankelDet_inv_extremalOzakiFun`,
  `norm_thirdHankelDet_inv_extremalOzakiFun`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2310_02666

noncomputable section

/-! ### Ozaki–Kaplan inclusion $\mathcal{F} \subset \mathcal{K} \subset \mathcal{S}$ -/

private lemma exists_ozaki_log_third {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    ∃ M : ℂ → ℂ,
      M 0 = 0 ∧
      DifferentiableOn ℂ M (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (3 * M z) = deriv f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        2 * z * deriv M z = ozakiCaratheodoryTransform f z - 1 := by
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf_diff.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  have hq_diff : DifferentiableOn ℂ (fun z ↦ deriv (deriv f) z / deriv f z) (Metric.ball 0 1) :=
    hd2.div hd1 fun _ hz ↦ hf.deriv_ne_zero hz
  obtain ⟨L₀, hL₀⟩ := hq_diff.isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0
  have hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt L (deriv (deriv f) z / deriv f z) z := fun z hz ↦ by
    simpa [L] using (hL₀ z hz).sub_const (L₀ 0)
  have hL0 : L 0 = 0 := sub_self (L₀ 0)
  let h : ℂ → ℂ := fun z ↦ deriv f z * Complex.exp (-L z)
  have hh_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h 0 z := fun z hz ↦ by
    have hd_df : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      (hd1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd_exp : HasDerivAt (fun w ↦ Complex.exp (-L w))
        (Complex.exp (-L z) * -(deriv (deriv f) z / deriv f z)) z :=
      Complex.hasDerivAt_exp (-L z) |>.comp z ((hL_deriv z hz).neg)
    have hd_prod := hd_df.mul hd_exp
    convert hd_prod using 1
    have hne : deriv f z ≠ 0 := hf.deriv_ne_zero hz
    field_simp [hne]
    ring
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := fun z hz ↦
    (hh_deriv z hz).differentiableAt.differentiableWithinAt
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z = h 0 := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hh_diff
      (fun w hw ↦ (hh_deriv w hw).deriv) hz h0_mem
  have hh0 : h 0 = 1 := by
    simp [h, hL0, hf.isNormalizedAnalytic.deriv_zero]
  have hexp_L : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z := fun z hz ↦ by
    have heq : deriv f z * Complex.exp (-L z) = 1 := (hh_const z hz).trans hh0
    calc
      Complex.exp (L z) = 1 * Complex.exp (L z) := (one_mul _).symm
      _ = deriv f z * Complex.exp (-L z) * Complex.exp (L z) := by rw [heq]
      _ = deriv f z * Complex.exp (-L z + L z) := by rw [mul_assoc, ← Complex.exp_add]
      _ = deriv f z := by simp
  let M : ℂ → ℂ := fun z ↦ (1 / 3 : ℂ) * L z
  have hM_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt M ((1 / 3 : ℂ) * (deriv (deriv f) z / deriv f z)) z := fun z hz ↦
    (hL_deriv z hz).const_mul (1 / 3 : ℂ)
  refine ⟨M, by simp [M, hL0],
    fun z hz ↦ (hM_hasDeriv z hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h3 : 3 * M z = L z := by dsimp [M]; ring
    rw [h3, hexp_L z hz]
  · rw [(hM_hasDeriv z hz).deriv]
    have hrel := hf.two_mul_id_mul_deriv_deriv_eq hz
    have hne : deriv f z ≠ 0 := hf.deriv_ne_zero hz
    calc
      2 * z * ((1 / 3 : ℂ) * (deriv (deriv f) z / deriv f z))
        = (2 * z * deriv (deriv f) z) / (3 * deriv f z) := by ring
      _ = (3 * (ozakiCaratheodoryTransform f z - 1) * deriv f z) / (3 * deriv f z) := by
            rw [hrel]
      _ = ozakiCaratheodoryTransform f z - 1 := by
            field_simp [hne]

private lemma exists_convex_companion_of_log_third {M p : ℂ → ℂ}
    (hM0 : M 0 = 0) (hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1))
    (hp : Complex.IsNormalizedCaratheodory p)
    (hMp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * z * deriv M z = p z - 1) :
    ∃ g : ℂ → ℂ,
      Complex.IsConvexAnalytic g ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = Complex.exp (2 * M z) := by
  have hexp_diff : DifferentiableOn ℂ (fun z ↦ Complex.exp (2 * M z)) (Metric.ball 0 1) :=
    (hM_diff.const_mul 2).cexp
  obtain ⟨g₀, hg₀⟩ := hexp_diff.isExactOn_ball
  let g : ℂ → ℂ := fun z ↦ g₀ z - g₀ 0
  have hg_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (Complex.exp (2 * M z)) z := fun z hz ↦ by
    simpa [g] using (hg₀ z hz).sub_const (g₀ 0)
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = Complex.exp (2 * M z) :=
    fun z hz ↦ (hg_hasDeriv z hz).deriv
  have hgA : Complex.IsNormalizedAnalytic g := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨fun z hz ↦ (hg_hasDeriv z hz).differentiableAt.differentiableWithinAt,
      sub_self (g₀ 0), ?_⟩
    rw [hg_deriv 0 (mem_ball_self one_pos), hM0, mul_zero, Complex.exp_zero]
  refine ⟨g, Complex.isConvexAnalytic_iff.mpr ⟨hgA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hg_deriv⟩
  · rw [hg_deriv z hz]
    exact Complex.exp_ne_zero _
  · have hev : deriv g =ᶠ[𝓝 z] fun w ↦ Complex.exp (2 * M w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hg_deriv w hw
    have hdM : HasDerivAt M (deriv M z) z :=
      (hM_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd_exp : HasDerivAt (fun w ↦ Complex.exp (2 * M w))
        (Complex.exp (2 * M z) * (2 * deriv M z)) z :=
      (Complex.hasDerivAt_exp (2 * M z)).comp z (hdM.const_mul 2)
    have hddg : deriv (deriv g) z = Complex.exp (2 * M z) * (2 * deriv M z) :=
      hev.deriv_eq.trans hd_exp.deriv
    have hne : Complex.exp (2 * M z) ≠ 0 := Complex.exp_ne_zero _
    have hquot : 1 + z * deriv (deriv g) z / deriv g z = p z := by
      rw [hg_deriv z hz, hddg]
      calc
        1 + z * (Complex.exp (2 * M z) * (2 * deriv M z)) / Complex.exp (2 * M z)
          = 1 + 2 * z * deriv M z := by field_simp [hne]
        _ = 1 + (p z - 1) := by rw [hMp z hz]
        _ = p z := by ring
    rw [hquot]
    exact hp.re_pos hz

private lemma iteratedDeriv_two_mul_id_mul_deriv_zero {M : ℂ → ℂ}
    (hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1)) (n : ℕ) :
    iteratedDeriv (n + 1) (fun w ↦ 2 * w * deriv M w) 0 =
      2 * (n + 1 : ℂ) * iteratedDeriv (n + 1) M 0 := by
  have hdM : DifferentiableOn ℂ (deriv M) (Metric.ball 0 1) := hM_diff.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k (deriv M)) (Metric.ball 0 1) := by
    intro k
    induction k with
    | zero => simpa using hdM
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball
  have hleib : ∀ m : ℕ, ∀ᶠ z in 𝓝 (0 : ℂ),
      iteratedDeriv m (fun w ↦ w * deriv M w) z =
        z * iteratedDeriv m (deriv M) z +
          (m : ℂ) * iteratedDeriv (m - 1) (deriv M) z := by
    intro m
    induction m with
    | zero =>
        filter_upwards with z
        simp
    | succ m ih =>
        filter_upwards [isOpen_ball.mem_nhds h0, ih.eventually_nhds] with z hz hev
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
        have hd_m : HasDerivAt (iteratedDeriv m (deriv M))
            (iteratedDeriv (m + 1) (deriv M) z) z := by
          rw [iteratedDeriv_succ]
          exact ((hd_iter m).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hd1 : HasDerivAt (fun w ↦ w * iteratedDeriv m (deriv M) w)
            (1 * iteratedDeriv m (deriv M) z + z * iteratedDeriv (m + 1) (deriv M) z) z :=
          (hasDerivAt_id z).mul hd_m
        by_cases hm : m = 0
        · subst hm
          convert hd1.deriv using 1
          · simp
          · ring
        · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
          have hd_prev : HasDerivAt (iteratedDeriv (m - 1) (deriv M))
              (iteratedDeriv m (deriv M) z) z := by
            rw [← hm1, iteratedDeriv_succ]
            exact ((hd_iter (m - 1)).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
          have hd2 := hd_prev.const_mul (m : ℂ)
          convert (hd1.add hd2).deriv using 1
          push_cast
          ring
  have hconst : (fun w ↦ 2 * w * deriv M w) = fun w ↦ (2 : ℂ) * (w * deriv M w) := by
    ext w; ring
  have hcd : ContDiffAt ℂ (n + 1 : ℕ) (fun w ↦ w * deriv M w) 0 :=
    ((differentiableOn_id.mul hdM).analyticAt (isOpen_ball.mem_nhds h0)).contDiffAt
  rw [hconst, iteratedDeriv_const_mul (2 : ℂ) hcd]
  have hval : iteratedDeriv (n + 1) (fun w ↦ w * deriv M w) 0 =
      (n + 1 : ℂ) * iteratedDeriv n (deriv M) 0 := by
    simpa using (hleib (n + 1)).self_of_nhds
  rw [hval, ← iteratedDeriv_succ']
  ring

private lemma eq_integral_neg_log_of_herglotz {M : ℂ → ℂ} (μ : Measure Circle)
    [IsProbabilityMeasure μ] (hM0 : M 0 = 0)
    (hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1))
    (hMp : ∀ w ∈ Metric.ball (0 : ℂ) 1, 2 * w * deriv M w = μ.herglotzTransform w - 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    M z = ∫ ζ : Circle, -Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ)) ∂μ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev : (fun w ↦ 2 * w * deriv M w) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ μ.herglotzTransform w - 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact hMp w hw
  have hcoeff_succ : ∀ n : ℕ,
      Complex.taylorCoeffZero M (n + 1) = Complex.circleMoment μ (n + 1) / (n + 1 : ℂ) := by
    intro n
    have hiter := hev.iteratedDeriv_eq (n + 1)
    rw [iteratedDeriv_two_mul_id_mul_deriv_zero hM_diff n] at hiter
    have hsub : iteratedDeriv (n + 1) (fun w ↦ μ.herglotzTransform w - 1) 0 =
        iteratedDeriv (n + 1) μ.herglotzTransform 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext w
      exact deriv_sub_const (f := μ.herglotzTransform) 1
    rw [hsub] at hiter
    have hmom := Complex.iteratedDeriv_herglotzTransform_zero_div_factorial μ (Nat.succ_pos n)
    have hn1_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : 2 * (n + 1 : ℂ) * Complex.taylorCoeffZero M (n + 1) =
        2 * Complex.circleMoment μ (n + 1) := by
      rw [Complex.taylorCoeffZero_def, ← hmom]
      calc
        2 * (n + 1 : ℂ) * (iteratedDeriv (n + 1) M 0 / ((n + 1).factorial : ℂ))
          = (2 * (n + 1 : ℂ) * iteratedDeriv (n + 1) M 0) / ((n + 1).factorial : ℂ) :=
            (mul_div_assoc _ _ _).symm
        _ = iteratedDeriv (n + 1) μ.herglotzTransform 0 / ((n + 1).factorial : ℂ) := by
            rw [hiter]
    calc
      Complex.taylorCoeffZero M (n + 1)
        = (2 * (n + 1 : ℂ) * Complex.taylorCoeffZero M (n + 1)) / (2 * (n + 1 : ℂ)) := by
            field_simp [hn1_ne]
      _ = (2 * Complex.circleMoment μ (n + 1)) / (2 * (n + 1 : ℂ)) := by rw [h2]
      _ = Complex.circleMoment μ (n + 1) / (n + 1 : ℂ) := by field_simp [hn1_ne]
  have hsum_M0 := Complex.hasSum_taylorCoeffZero_mul_pow hM_diff hz
  have hsum_M : HasSum (fun n : ℕ ↦
      (Complex.circleMoment μ (n + 1) / (n + 1 : ℂ)) * z ^ (n + 1)) (M z) := by
    rw [← hasSum_nat_add_iff' 1] at hsum_M0
    simp only [Finset.sum_range_one, Complex.taylorCoeffZero_zero, hM0, pow_zero, mul_one,
      sub_zero, hcoeff_succ] at hsum_M0
    exact hsum_M0
  let F : ℕ → Circle → ℂ := fun n ζ ↦ (z * starRingEnd ℂ (ζ : ℂ)) ^ (n + 1) / (n + 1 : ℂ)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    refine Continuous.aestronglyMeasurable ?_
    dsimp [F]
    fun_prop
  have hF_bound : ∀ n : ℕ, ∀ᵐ ζ ∂μ, ‖F n ζ‖ ≤ ‖z‖ ^ (n + 1) := fun n ↦
    Filter.Eventually.of_forall fun ζ ↦ by
      dsimp [F]
      rw [norm_div, norm_pow, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
      have hn1 : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
        have : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
        rw [← this, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos n
      exact div_le_self (pow_nonneg (norm_nonneg z) _) hn1
  have hgeom : Summable (fun n : ℕ ↦ ‖z‖ ^ (n + 1)) := by
    simp only [pow_succ']
    exact (summable_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left ‖z‖
  have h_sum_bound : ∀ᵐ _ : Circle ∂μ, Summable (fun n : ℕ ↦ ‖z‖ ^ (n + 1)) :=
    Filter.Eventually.of_forall fun _ ↦ hgeom
  have h_int_bound : Integrable (fun _ : Circle ↦ ∑' n : ℕ, ‖z‖ ^ (n + 1)) μ :=
    integrable_const _
  have hF_hasSum : ∀ᵐ ζ ∂μ,
      HasSum (fun n : ℕ ↦ F n ζ) (-Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ))) :=
    Filter.Eventually.of_forall fun ζ ↦ by
      have hnorm : ‖z * starRingEnd ℂ (ζ : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
        exact hz_lt
      simpa [F] using Complex.hasSum_taylorSeries_neg_log' hnorm
  have h_dom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ ‖z‖ ^ (n + 1)) hF_meas hF_bound h_sum_bound h_int_bound hF_hasSum
  have h_int_eq : ∀ n : ℕ,
      (∫ ζ : Circle, F n ζ ∂μ) =
        (Complex.circleMoment μ (n + 1) / (n + 1 : ℂ)) * z ^ (n + 1) := fun n ↦ by
    have hrew : (fun ζ : Circle ↦ F n ζ) =
        fun ζ : Circle ↦ (z ^ (n + 1) / (n + 1 : ℂ)) * (starRingEnd ℂ (ζ : ℂ)) ^ (n + 1) := by
      ext ζ
      dsimp [F]
      rw [mul_pow]
      ring
    rw [hrew, integral_const_mul, ← Complex.circleMoment_def]
    ring
  simp_rw [h_int_eq] at h_dom
  exact hsum_M.unique h_dom

private lemma abs_im_integral_neg_log_lt_pi_div_two (μ : Measure Circle) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |(∫ ζ : Circle, -Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ)) ∂μ).im| < Real.pi / 2 := by
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  let δ : ℝ := min (Real.pi / 4) ((1 - r) / (2 * (1 + r)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) ?_
    exact div_pos (by linarith) (by linarith)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_frac : δ ≤ (1 - r) / (2 * (1 + r)) := min_le_right _ _
  let u : Circle → ℂ := fun ζ ↦ 1 - z * starRingEnd ℂ (ζ : ℂ)
  have hu_re : ∀ ζ : Circle, 1 - r ≤ (u ζ).re := fun ζ ↦ by
    have hnorm : ‖z * starRingEnd ℂ (ζ : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    have hle := Complex.re_le_norm (z * starRingEnd ℂ (ζ : ℂ))
    simp only [u, Complex.sub_re, Complex.one_re]
    linarith
  have hu_norm : ∀ ζ : Circle, ‖u ζ‖ ≤ 1 + r := fun ζ ↦ by
    have hnorm : ‖z * starRingEnd ℂ (ζ : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    calc
      ‖1 - z * starRingEnd ℂ (ζ : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖z * starRingEnd ℂ (ζ : ℂ)‖ := norm_sub_le _ _
      _ = 1 + r := by rw [norm_one, hnorm]
  have hu_slit : ∀ ζ : Circle, u ζ ∈ Complex.slitPlane := fun ζ ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hu_re ζ]))
  have hcont_log : Continuous (fun ζ : Circle ↦ -Complex.log (u ζ)) := by
    have hu_cont : Continuous u := by
      dsimp [u]
      fun_prop
    rw [continuous_iff_continuousAt]
    intro ζ
    exact ((Complex.hasDerivAt_log (hu_slit ζ)).continuousAt.comp hu_cont.continuousAt).neg
  have hint : Integrable (fun ζ : Circle ↦ -Complex.log (u ζ)) μ :=
    hcont_log.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have him_comm : (∫ ζ : Circle, -Complex.log (u ζ) ∂μ).im =
      ∫ ζ : Circle, (-Complex.log (u ζ)).im ∂μ := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  have hpt_bound : ∀ ζ : Circle, ‖(-Complex.log (u ζ)).im‖ ≤ Real.pi / 2 - δ := by
    intro ζ
    have hre_pos : 0 < (u ζ).re := by linarith [hu_re ζ]
    have hne : u ζ ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
    have hu_norm_pos : 0 < ‖u ζ‖ := norm_pos_iff.mpr hne
    have hcos_ge : (1 - r) / (1 + r) ≤ Real.cos |(u ζ).arg| := by
      rw [Real.cos_abs, Complex.cos_arg hne, div_le_div_iff₀ (by linarith) hu_norm_pos]
      nlinarith [hu_re ζ, hu_norm ζ]
    have harg_le : |(u ζ).arg| ≤ Real.pi / 2 - δ := by
      by_contra hgt_not
      have hgt : Real.pi / 2 - δ < |(u ζ).arg| := not_le.mp hgt_not
      have hcos_lt : Real.cos |(u ζ).arg| < Real.cos (Real.pi / 2 - δ) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (Complex.abs_arg_le_pi (u ζ)) hgt
      rw [Real.cos_pi_div_two_sub] at hcos_lt
      have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
      have hhalf_lt : (1 - r) / (2 * (1 + r)) < (1 - r) / (1 + r) :=
        div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
      linarith
    simpa [Complex.neg_im, Complex.log_im, Real.norm_eq_abs] using harg_le
  rw [him_comm, ← Real.norm_eq_abs]
  calc
    ‖∫ ζ : Circle, (-Complex.log (u ζ)).im ∂μ‖
      ≤ ∫ ζ : Circle, ‖(-Complex.log (u ζ)).im‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Circle, (Real.pi / 2 - δ) ∂μ := by
        refine integral_mono ?_ (integrable_const _) hpt_bound
        exact (Complex.continuous_im.comp hcont_log).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = Real.pi / 2 - δ := by simp [integral_const]
    _ < Real.pi / 2 := by linarith

/-- Every Ozaki close-to-convex function belongs to Kaplan's close-to-convex class
`Complex.IsCloseToConvex` ($\mathcal{F} \subset \mathcal{K}$). -/
theorem IsOzakiCloseToConvex.isCloseToConvex {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    Complex.IsCloseToConvex f := by
  let p := ozakiCaratheodoryTransform f
  have hp : Complex.IsNormalizedCaratheodory p :=
    hf.isNormalizedCaratheodory_ozakiCaratheodoryTransform
  obtain ⟨M, hM0, hM_diff, hM_exp, hMp⟩ := exists_ozaki_log_third hf
  obtain ⟨g, hg_conv, hg_deriv⟩ := exists_convex_companion_of_log_third hM0 hM_diff hp hMp
  obtain ⟨μ, hprob, hp_eq⟩ := Complex.exists_isProbabilityMeasure_herglotzTransform_eq hp
  have : IsProbabilityMeasure μ := hprob
  rw [Complex.isCloseToConvex_iff]
  refine ⟨hf.isNormalizedAnalytic, g, hg_conv, fun z hz ↦ ?_⟩
  have hquot : deriv f z / deriv g z = Complex.exp (M z) := by
    rw [← hM_exp z hz, hg_deriv z hz, ← Complex.exp_sub]
    congr 1
    ring
  have hMp_μ : ∀ w ∈ Metric.ball (0 : ℂ) 1, 2 * w * deriv M w = μ.herglotzTransform w - 1 :=
    fun w hw ↦ (hMp w hw).trans (by
      change p w - 1 = μ.herglotzTransform w - 1
      rw [hp_eq w hw])
  have hM_int : M z = ∫ ζ : Circle, -Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ)) ∂μ :=
    eq_integral_neg_log_of_herglotz μ hM0 hM_diff hMp_μ hz
  have him_lt : |(M z).im| < Real.pi / 2 := by
    rw [hM_int]
    exact abs_im_integral_neg_log_lt_pi_div_two μ hz
  obtain ⟨him_gt, him_lt'⟩ := abs_lt.mp him_lt
  rw [hquot, Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨him_gt, him_lt'⟩)

/-- Every Ozaki close-to-convex function is univalent on the open unit disc
(`Complex.IsSchlicht`, $\mathcal{F} \subset \mathcal{S}$). -/
theorem IsOzakiCloseToConvex.isSchlicht {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    Complex.IsSchlicht f :=
  hf.isCloseToConvex.isSchlicht

/-- For `f ∈ IsOzakiCloseToConvex`, the global inverse `Function.invFunOn f (Metric.ball 0 1)`
has the same third Hankel determinant as `Complex.localInvZero f`. -/
theorem thirdHankelDet_invFunOn_eq_localInvZero {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    thirdHankelDet (Function.invFunOn f (Metric.ball 0 1)) =
      thirdHankelDet (Complex.localInvZero f) :=
  thirdHankelDet_congr_nhds
    (hf.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero
      hf.isSchlicht.isLocalInverseAtZero_invFunOn
      hf.isNormalizedAnalytic.localInvZero_spec)

/-! ### Extremal sharpness witness $f_0(z) = z / \sqrt{1 - z^2}$ -/

/-- The extremal Ozaki close-to-convex function `f₀(z) = z / √(1 - z²)`. -/
def extremalOzakiFun (z : ℂ) : ℂ :=
  z / (1 - z ^ 2) ^ (1 / 2 : ℂ)

/-- Definitional formula for `extremalOzakiFun`. -/
theorem extremalOzakiFun_def :
    extremalOzakiFun = fun z : ℂ ↦ z / (1 - z ^ 2) ^ (1 / 2 : ℂ) := by
  ext z
  rw [extremalOzakiFun]

/-- Pointwise evaluation of `extremalOzakiFun`. -/
@[simp]
theorem extremalOzakiFun_apply (z : ℂ) :
    extremalOzakiFun z = z / (1 - z ^ 2) ^ (1 / 2 : ℂ) := by
  rw [extremalOzakiFun]

private lemma sq_mem_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  nlinarith [norm_nonneg z]

private lemma one_sub_sq_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ∈ Complex.slitPlane :=
  Complex.one_sub_mem_slitPlane_iff.mpr
    (Complex.ball_zero_one_subset_slitPlaneOne (sq_mem_ball_zero_one hz))

private lemma hasDerivAt_extremalOzakiFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt extremalOzakiFun ((1 - z ^ 2) ^ (-(3 / 2 : ℂ))) z := by
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane := one_sub_sq_mem_slitPlane hz
  have hne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hu : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℂ))
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(1 / 2 : ℂ)))
      (-(1 / 2 : ℂ) * (1 - z ^ 2) ^ (-(1 / 2 : ℂ) - 1) * -(2 * z)) z :=
    hu.cpow_const hslit
  have hprod := (hasDerivAt_id' z).fun_mul hcpow
  have hfun : extremalOzakiFun = fun w : ℂ ↦ w * (1 - w ^ 2) ^ (-(1 / 2 : ℂ)) := by
    ext w
    rw [extremalOzakiFun_apply, div_eq_mul_inv, Complex.cpow_neg]
  rw [hfun]
  refine hprod.congr_deriv ?_
  have hexp1 : (-(1 / 2 : ℂ) : ℂ) - 1 = -(3 / 2 : ℂ) := by ring
  have hexp2 : (-(1 / 2 : ℂ) : ℂ) = -(3 / 2 : ℂ) + 1 := by ring
  rw [hexp1, hexp2, Complex.cpow_add _ _ hne, Complex.cpow_one]
  ring

private lemma hasDerivAt_deriv_extremalOzakiFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (deriv extremalOzakiFun) (3 * z * (1 - z ^ 2) ^ (-(5 / 2 : ℂ))) z := by
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane := one_sub_sq_mem_slitPlane hz
  have hu : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℂ))
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(3 / 2 : ℂ)))
      (-(3 / 2 : ℂ) * (1 - z ^ 2) ^ (-(3 / 2 : ℂ) - 1) * -(2 * z)) z :=
    hu.cpow_const hslit
  have hev : deriv extremalOzakiFun =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - w ^ 2) ^ (-(3 / 2 : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_extremalOzakiFun hw).deriv
  refine (hcpow.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp : (-(3 / 2 : ℂ) : ℂ) - 1 = -(5 / 2 : ℂ) := by ring
  rw [hexp]
  ring

private lemma ozakiCaratheodoryTransform_extremalOzakiFun_eq {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ozakiCaratheodoryTransform extremalOzakiFun z = (1 + z ^ 2) / (1 - z ^ 2) := by
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane := one_sub_sq_mem_slitPlane hz
  have hne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd1 : deriv extremalOzakiFun z = (1 - z ^ 2) ^ (-(3 / 2 : ℂ)) :=
    (hasDerivAt_extremalOzakiFun hz).deriv
  have hd2 : deriv (deriv extremalOzakiFun) z = 3 * z * (1 - z ^ 2) ^ (-(5 / 2 : ℂ)) :=
    (hasDerivAt_deriv_extremalOzakiFun hz).deriv
  have hpow_split : (1 - z ^ 2) ^ (-(3 / 2 : ℂ)) =
      (1 - z ^ 2) ^ (-(5 / 2 : ℂ)) * (1 - z ^ 2) := by
    have hexp : (-(3 / 2 : ℂ) : ℂ) = -(5 / 2 : ℂ) + 1 := by ring
    rw [hexp, Complex.cpow_add _ _ hne, Complex.cpow_one]
  have hc5_ne : (1 - z ^ 2) ^ (-(5 / 2 : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hne]
    exact Complex.exp_ne_zero _
  rw [ozakiCaratheodoryTransform_apply, hd1, hd2, hpow_split]
  field_simp [hne, hc5_ne]
  ring

/-- The extremal function `extremalOzakiFun` (`f₀(z) = z / √(1 - z²)`) belongs to the Ozaki
close-to-convex class `IsOzakiCloseToConvex`. -/
theorem isOzakiCloseToConvex_extremalOzakiFun : IsOzakiCloseToConvex extremalOzakiFun := by
  have hdiff : DifferentiableOn ℂ extremalOzakiFun (Metric.ball 0 1) := fun z hz ↦
    (hasDerivAt_extremalOzakiFun hz).differentiableAt.differentiableWithinAt
  have hf0 : extremalOzakiFun 0 = 0 := by simp
  have hdf0 : deriv extremalOzakiFun 0 = 1 := by
    rw [(hasDerivAt_extremalOzakiFun (mem_ball_self one_pos)).deriv]
    simp
  rw [isOzakiCloseToConvex_iff, Complex.isNormalizedAnalytic_iff]
  refine ⟨⟨hdiff, hf0, hdf0⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [(hasDerivAt_extremalOzakiFun hz).deriv]
    have hne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)
    rw [Complex.cpow_def_of_ne_zero hne]
    exact Complex.exp_ne_zero _
  · have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := sq_mem_ball_zero_one hz
    have hp_pos : 0 < (ozakiCaratheodoryTransform extremalOzakiFun z).re := by
      rw [ozakiCaratheodoryTransform_extremalOzakiFun_eq hz,
        ← Complex.cayleyCaratheodoryKernel_apply]
      exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz2
    simp only [ozakiCaratheodoryTransform_apply, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
      zero_div, zero_mul, sub_zero] at hp_pos ⊢
    linarith

private lemma taylorCoeffZero_ozakiCaratheodoryTransform_extremalOzakiFun :
    let c := Complex.taylorCoeffZero (ozakiCaratheodoryTransform extremalOzakiFun)
    c 1 = 0 ∧ c 2 = 2 ∧ c 3 = 0 ∧ c 4 = 2 := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n % 2 = 0 then 2 else 0
  have hsum_all : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (ozakiCaratheodoryTransform extremalOzakiFun z) := by
    intro z hz
    have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := sq_mem_ball_zero_one hz
    have hker := Complex.hasSum_cayleyCaratheodoryKernel hz2
    rw [Complex.cayleyCaratheodoryKernel_apply,
      ← ozakiCaratheodoryTransform_extremalOzakiFun_eq hz] at hker
    let e : ℕ → ℕ := fun k ↦ 2 * k
    have he_inj : Function.Injective e := fun _ _ h ↦ by dsimp [e] at h; omega
    have hcomp : (fun n : ℕ ↦ a n * z ^ n) ∘ e =
        fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 2) * (z ^ 2) ^ k := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [a, e]
      · have h2k0 : 2 * k ≠ 0 := by omega
        have h2kmod : (2 * k) % 2 = 0 := by omega
        simp only [Function.comp_apply, e, a, h2k0, ↓reduceIte, h2kmod, hk, pow_mul]
    rw [← hcomp] at hker
    refine (he_inj.hasSum_iff ?_).mp hker
    intro n hn
    have hn0 : n ≠ 0 := fun h0 ↦ hn ⟨0, by dsimp [e]; omega⟩
    have hnmod : n % 2 ≠ 0 := fun hmod ↦ hn ⟨n / 2, by dsimp [e]; omega⟩
    simp [a, hn0, hnmod]
  have hcoeff : ∀ n : ℕ,
      Complex.taylorCoeffZero (ozakiCaratheodoryTransform extremalOzakiFun) n = a n :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum_all
  intro c
  dsimp only [c]
  rw [hcoeff 1, hcoeff 2, hcoeff 3, hcoeff 4]
  norm_num [a]

/-- Taylor coefficients `a₂, a₃, a₄, a₅` of `extremalOzakiFun` at the origin (`a₂ = 0`,
`a₃ = 1 / 2`, `a₄ = 0`, `a₅ = 3 / 8`). -/
theorem extremalOzakiFun_taylorCoeff :
    Complex.taylorCoeffZero extremalOzakiFun 2 = 0 ∧
    Complex.taylorCoeffZero extremalOzakiFun 3 = 1 / 2 ∧
    Complex.taylorCoeffZero extremalOzakiFun 4 = 0 ∧
    Complex.taylorCoeffZero extremalOzakiFun 5 = 3 / 8 := by
  obtain ⟨ha2, ha3, ha4, ha5⟩ := ozaki_taylorCoeff_two_to_five isOzakiCloseToConvex_extremalOzakiFun
  obtain ⟨hc1, hc2, hc3, hc4⟩ := taylorCoeffZero_ozakiCaratheodoryTransform_extremalOzakiFun
  rw [ha2, ha3, ha4, ha5, hc1, hc2, hc3, hc4]
  norm_num

/-- Inverse Taylor coefficients `t₂, t₃, t₄, t₅` of `Function.invFunOn extremalOzakiFun
(Metric.ball 0 1)` at the origin (`t₂ = 0`, `t₃ = -1 / 2`, `t₄ = 0`, `t₅ = 3 / 8`). -/
theorem extremalOzakiFun_inv_taylorCoeff :
    let finv := Function.invFunOn extremalOzakiFun (Metric.ball 0 1)
    Complex.taylorCoeffZero finv 2 = 0 ∧
    Complex.taylorCoeffZero finv 3 = -1 / 2 ∧
    Complex.taylorCoeffZero finv 4 = 0 ∧
    Complex.taylorCoeffZero finv 5 = 3 / 8 := by
  intro finv
  dsimp only [finv]
  obtain ⟨_, ht2, ht3, ht4, ht5⟩ :=
    ozaki_inv_taylorCoeff_two_to_five isOzakiCloseToConvex_extremalOzakiFun
      isOzakiCloseToConvex_extremalOzakiFun.isSchlicht.isLocalInverseAtZero_invFunOn
  obtain ⟨hc1, hc2, hc3, hc4⟩ := taylorCoeffZero_ozakiCaratheodoryTransform_extremalOzakiFun
  rw [ht2, ht3, ht4, ht5, hc1, hc2, hc3, hc4]
  norm_num

/-- The third Hankel determinant of the inverse of `extremalOzakiFun` equals `-1 / 16`. -/
theorem thirdHankelDet_inv_extremalOzakiFun :
    thirdHankelDet (Function.invFunOn extremalOzakiFun (Metric.ball 0 1)) = -(1 / 16 : ℂ) := by
  have hdet := thirdHankelDet_invFunOn_eq_caratheodory isOzakiCloseToConvex_extremalOzakiFun
    isOzakiCloseToConvex_extremalOzakiFun.isSchlicht
  obtain ⟨hc1, hc2, hc3, hc4⟩ := taylorCoeffZero_ozakiCaratheodoryTransform_extremalOzakiFun
  dsimp only at hdet
  rw [hdet, hc1, hc2, hc3, hc4]
  norm_num

/-- The extremal function `extremalOzakiFun` attains `‖H_{3, 1}(f₀⁻¹)‖ = 1 / 16`. -/
theorem norm_thirdHankelDet_inv_extremalOzakiFun :
    ‖thirdHankelDet (Function.invFunOn extremalOzakiFun (Metric.ball 0 1))‖ = 1 / 16 := by
  rw [thirdHankelDet_inv_extremalOzakiFun]
  norm_num

end

end Papers.arxiv_2310_02666
