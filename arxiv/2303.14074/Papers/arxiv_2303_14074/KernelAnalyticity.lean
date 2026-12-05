module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Random sampling and unisolvent interpolation by almost everywhere analytic
   functions", arXiv:2303.14074, https://arxiv.org/abs/2303.14074. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14074.MainTheorem
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real Analyticity and Center Singularities of Radial Basis Kernels

This module establishes the entire real analyticity and off-center real analyticity properties of
classical radial basis function (RBF) kernels on $\mathbb{R}^d$, as well as the non-analyticity of
polyharmonic spline kernels at their centers:

1. **Entire real analyticity on $\mathbb{R}^d$**:
   * Squared Euclidean distance $x \mapsto \|x - \xi\|_2^2$ (`analyticOnNhd_norm_sub_sq`).
   * Gaussian RBF $x \mapsto \exp(-\|x - \xi\|_2^2)$ (`analyticOnNhd_gaussianKernel`).
   * Multiquadric RBF $x \mapsto (1 + \|x - \xi\|_2^2)^{1/2}$
     (`analyticOnNhd_unnormalizedMultiquadric`).
   * Inverse multiquadric RBF $x \mapsto (1 + \|x - \xi\|_2^2)^{-1/2}$
     (`analyticOnNhd_inverseMultiquadric`).
2. **Off-center real analyticity and center singularity of polyharmonic splines**:
   * Off-center real analyticity on $\mathbb{R}^d \setminus \{\xi\}$ for all $k \in \mathbb{N}$
     (`analyticAt_polyharmonicKernel_of_ne`), covering both radial powers ($k$ odd) and
     thin-plate splines ($k$ even).
   * Non-analyticity at the center $\xi$ for non-polynomial radial powers ($k \ge 1$ odd) and
     thin-plate splines ($k \ge 2$ even) in dimension $d \ge 1$
     (`not_analyticAt_polyharmonicKernel_self`), proved via power-series coefficient shifting and
     isolated-zero identity arguments along a radial ray.

## Main declarations

* `Papers.arxiv_2303_14074.analyticOnNhd_norm_sub_sq`: entire real analyticity of squared
  Euclidean distance.
* `Papers.arxiv_2303_14074.analyticOnNhd_gaussianKernel`: entire real analyticity of the Gaussian
  RBF.
* `Papers.arxiv_2303_14074.analyticOnNhd_unnormalizedMultiquadric`: entire real analyticity of
  the multiquadric RBF.
* `Papers.arxiv_2303_14074.analyticOnNhd_inverseMultiquadric`: entire real analyticity of the
  inverse multiquadric RBF.
* `Papers.arxiv_2303_14074.analyticAt_polyharmonicKernel_of_ne`,
  `Papers.arxiv_2303_14074.not_analyticAt_polyharmonicKernel_self`: off-center real analyticity
  and center non-analyticity of radial powers and thin-plate splines.

## Source correspondence

`mainAML.tex` (`arXiv:2303.14074`):
* Lines 217–225 (proof of Corollary 0.1 for Gaussians, MQ, IMQ, RP, and TPS):
  `analyticOnNhd_gaussianKernel`, `analyticOnNhd_unnormalizedMultiquadric`,
  `analyticOnNhd_inverseMultiquadric`, `analyticAt_polyharmonicKernel_of_ne`,
  `not_analyticAt_polyharmonicKernel_self`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Topology Filter
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2303_14074

/-! ### 1. Real Analyticity of Squared Distance and Radial Basis Kernels -/

private lemma analyticAt_finset_sum_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ S, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∑ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticAt_const (v := (0 : ℝ)) (x := x)
  | insert a s ha ih =>
    have hrew : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sub_sq_eq_sum {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖x - ξ‖ ^ 2 = ∑ r : Fin d, (x r - ξ r) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The squared Euclidean distance $x \mapsto \|x - \xi\|_2^2$ is entire real-analytic on
`EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_norm_sub_sq {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - ξ‖ ^ 2) Set.univ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - ξ‖ ^ 2) =
      fun x ↦ ∑ r : Fin d, (x r - ξ r) ^ 2 := funext fun x ↦ norm_sub_sq_eq_sum x ξ
  rw [heq]
  intro x _
  refine analyticAt_finset_sum_kernel Finset.univ fun r _ ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) r).analyticAt x
  exact (hproj.sub analyticAt_const).pow 2

private lemma analyticAt_rpow_const_of_pos {t : ℝ} (ht : 0 < t) (p : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ s ^ p) t := by
  have hev : (fun s : ℝ ↦ Real.exp (p * Real.log s)) =ᶠ[𝓝 t] (fun s : ℝ ↦ s ^ p) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.rpow_def_of_pos hs p, mul_comm]
  exact ((analyticAt_const.mul (analyticAt_log ht)).rexp).congr hev

/-- The Gaussian radial basis function $x \mapsto \exp(-\|x - \xi\|_2^2)$ is entire
real-analytic on `EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_gaussianKernel {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.gaussianKernel 1 x ξ)
      Set.univ := by
  intro x _
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.gaussianKernel 1 y ξ) =
      fun y ↦ Real.exp (-(‖y - ξ‖ ^ 2)) := by
    ext y; simp [RadialBasis.gaussianKernel_def]
  rw [heq]
  exact (analyticOnNhd_norm_sub_sq ξ x (mem_univ x)).neg.rexp

/-- The multiquadric radial basis function $x \mapsto (1 + \|x - \xi\|_2^2)^{1/2}$ is entire
real-analytic on `EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_unnormalizedMultiquadric {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.unnormalizedMultiquadric 1 1 ‖x - ξ‖)
      Set.univ := by
  intro x _
  have heq :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.unnormalizedMultiquadric 1 1 ‖y - ξ‖) =
        fun y ↦ (1 + ‖y - ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    ext y; simp [RadialBasis.unnormalizedMultiquadric_def]
  rw [heq]
  have hpos : 0 < 1 + ‖x - ξ‖ ^ 2 := by positivity
  exact AnalyticAt.comp (g := fun s : ℝ ↦ s ^ ((1 : ℝ) / 2))
    (analyticAt_rpow_const_of_pos hpos ((1 : ℝ) / 2))
    (analyticAt_const.add (analyticOnNhd_norm_sub_sq ξ x (mem_univ x)))

/-- The inverse multiquadric radial basis function $x \mapsto (1 + \|x - \xi\|_2^2)^{-1/2}$ is
entire real-analytic on `EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_inverseMultiquadric {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.inverseMultiquadric 1 ‖x - ξ‖)
      Set.univ := by
  intro x _
  have heq :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.inverseMultiquadric 1 ‖y - ξ‖) =
        fun y ↦ (1 + ‖y - ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) := by
    ext y; simp [RadialBasis.inverseMultiquadric_def, RadialBasis.unnormalizedMultiquadric_def]
  rw [heq]
  have hpos : 0 < 1 + ‖x - ξ‖ ^ 2 := by positivity
  exact AnalyticAt.comp (g := fun s : ℝ ↦ s ^ ((-1 : ℝ) / 2))
    (analyticAt_rpow_const_of_pos hpos ((-1 : ℝ) / 2))
    (analyticAt_const.add (analyticOnNhd_norm_sub_sq ξ x (mem_univ x)))

/-- Off-center real analyticity of polyharmonic spline kernels: for any $k \in \mathbb{N}$ and
$x \ne \xi$ in `EuclideanSpace ℝ (Fin d)`, $z \mapsto \phi_k(\|z - \xi\|_2)$ is real-analytic at
$x$. -/
theorem analyticAt_polyharmonicKernel_of_ne {d : ℕ} (k : ℕ)
    {x ξ : EuclideanSpace ℝ (Fin d)} (hxξ : x ≠ ξ) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel k z ξ) x := by
  have hsq_pos : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxξ))
  have hsq_an := analyticOnNhd_norm_sub_sq ξ x (mem_univ x)
  rcases Nat.even_or_odd k with hev | hodd
  · rcases hev with ⟨m, rfl⟩
    have hev_eq :
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * (‖z - ξ‖ ^ 2) ^ m * Real.log (‖z - ξ‖ ^ 2)) =ᶠ[𝓝 x]
        (fun z : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel (m + m) z ξ) := by
      filter_upwards [hsq_an.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hsq_pos)] with z hz
      simp only [Set.mem_preimage, Set.mem_Ioi] at hz
      have hzn : 0 < ‖z - ξ‖ := by
        by_contra h0
        have hzeq : ‖z - ξ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [hzeq] at hz; simp at hz
      rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_even ⟨m, rfl⟩,
        ← pow_mul, mul_comm 2 m, Real.log_pow]
      push_cast; ring
    have h1 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * (‖z - ξ‖ ^ 2) ^ m * Real.log (‖z - ξ‖ ^ 2)) x :=
      ((analyticAt_const.mul (hsq_an.pow m)).mul
        (AnalyticAt.comp (g := Real.log) (analyticAt_log hsq_pos) hsq_an))
    exact h1.congr hev_eq
  · have hev_eq :
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z - ξ‖ ^ 2) ^ ((k : ℝ) / 2)) =ᶠ[𝓝 x]
        (fun z : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel k z ξ) := by
      filter_upwards [hsq_an.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hsq_pos)] with z _
      rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd hodd,
        ← Real.rpow_natCast ‖z - ξ‖ 2, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_natCast ‖z - ξ‖ k]
      congr 1; ring
    exact (AnalyticAt.comp (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - ξ‖ ^ 2)
      (g := fun t : ℝ ↦ t ^ ((k : ℝ) / 2))
      (analyticAt_rpow_const_of_pos hsq_pos ((k : ℝ) / 2)) hsq_an).congr hev_eq

/-! ### 2. Non-Analyticity of Radial Powers and Thin-Plate Splines at the Center -/

/-- Shifting a univariate real power series at $0$ with vanishing constant term by one index
yields a power series on the same open ball of convergence. -/
lemma hasFPowerSeriesOnBall_shift_one {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r) (hp0 : p.coeff 0 = 0) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ ∑' n : ℕ, p.coeff (n + 1) * t ^ n)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ p.coeff (n + 1)) 0 r := by
  have hseries_apply : ∀ (s : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (x : ℝ),
      s n (fun _ ↦ x) = s.coeff n * x ^ n := by
    intro s n x
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine
    { r_le := by
        refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
        have hmem : (r' : ℝ) ∈ Metric.eball 0 p.radius := by
          simp only [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero,
            abs_of_nonneg r'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          exact hr'.trans_le hf.r_le
        have hnorm := p.summable_norm_apply hmem
        have hnorm_shift : Summable (fun n : ℕ ↦ ‖p.coeff (n + 1)‖ * (r' : ℝ) ^ (n + 1)) := by
          refine (hnorm.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).congr fun n ↦ ?_
          dsimp only [Function.comp_apply]
          simp only [hseries_apply, norm_mul, norm_pow, Real.norm_eq_abs,
            abs_of_nonneg r'.coe_nonneg]
        have hnorm_div : Summable (fun n : ℕ ↦
            ‖(FormalMultilinearSeries.ofScalars ℝ fun k ↦ p.coeff (k + 1)) n‖ * (r' : ℝ) ^ n) := by
          by_cases hr0 : (r' : ℝ) = 0
          · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
            have hn0 : n ≠ 0 := by simpa using hn
            simp [hr0, hn0]
          · have hdiv := hnorm_shift.div_const (r' : ℝ)
            refine hdiv.congr fun n ↦ ?_
            simp only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, pow_succ]
            field_simp [hr0]
        exact
          (FormalMultilinearSeries.ofScalars ℝ fun k ↦ p.coeff (k + 1)).le_radius_of_summable_norm
            hnorm_div
      r_pos := hf.r_pos
      hasSum := fun {y} hy ↦ ?_ }
  rw [zero_add]
  have hcongr :
      (fun n : ℕ ↦ (FormalMultilinearSeries.ofScalars ℝ fun k ↦ p.coeff (k + 1)) n (fun _ ↦ y)) =
      fun n : ℕ ↦ p.coeff (n + 1) * y ^ n := by
    ext n; simp [hseries_apply]
  rw [hcongr]
  by_cases hy0 : y = 0
  · subst hy0
    have hsingle : HasSum (fun n : ℕ ↦ p.coeff (n + 1) * (0 : ℝ) ^ n) (p.coeff 1) := by
      simpa using hasSum_single 0
        (fun n hn ↦ by simp [hn] : ∀ n ≠ 0, p.coeff (n + 1) * (0 : ℝ) ^ n = 0)
    rwa [hsingle.tsum_eq]
  · have hsum := hf.hasSum (y := y) hy
    simp only [zero_add, hseries_apply] at hsum
    have hsum' : HasSum (fun n : ℕ ↦ p.coeff n * y ^ n)
        (f y + ∑ i ∈ Finset.range 1, p.coeff i * y ^ i) := by
      simpa [hp0] using hsum
    rw [← hasSum_nat_add_iff 1] at hsum'
    have hmul : HasSum (fun n : ℕ ↦ y * (p.coeff (n + 1) * y ^ n)) (f y) := by
      refine hsum'.congr_fun fun n ↦ by rw [pow_succ]; ring
    have hdiv := hmul.div_const y
    have heq : (fun n : ℕ ↦ y * (p.coeff (n + 1) * y ^ n) / y) =
        fun n : ℕ ↦ p.coeff (n + 1) * y ^ n := by
      ext n; exact mul_div_cancel_left₀ _ hy0
    rw [heq] at hdiv
    rwa [hdiv.tsum_eq]

private lemma not_analyticAt_abs_pow_odd {k : ℕ} (hk : Odd k) :
    ¬ AnalyticAt ℝ (fun t : ℝ ↦ |t| ^ k) 0 := by
  intro h
  obtain ⟨r, hr_pos, hr_an⟩ := h.exists_ball_analyticOnNhd
  have hsub_pos : Set.Ioo (0 : ℝ) r ⊆ Metric.ball 0 r := by
    intro t ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  have hsub_neg : Set.Ioo (-r) 0 ⊆ Metric.ball 0 r := by
    intro t ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]
  have heq_pos : EqOn (fun t : ℝ ↦ |t| ^ k) (fun t : ℝ ↦ t ^ k) (Set.Ioo (0 : ℝ) r) :=
    fun t ht ↦ by simp [abs_of_pos ht.1]
  have hfreq : ∃ᶠ t in 𝓝[≠] (r / 2), |t| ^ k = t ^ k := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds
      (Ioo_mem_nhds (by linarith : (0 : ℝ) < r / 2) (by linarith : r / 2 < r))] with t ht
    exact heq_pos ht
  have heq_ball : EqOn (fun t : ℝ ↦ |t| ^ k) (fun t : ℝ ↦ t ^ k) (Metric.ball 0 r) :=
    hr_an.eqOn_of_preconnected_of_frequently_eq (fun t _ ↦ analyticAt_id.pow k)
      (convex_ball 0 r).isPreconnected (hsub_pos ⟨by linarith, by linarith⟩) hfreq
  have ht0 : -r / 2 ∈ Metric.ball (0 : ℝ) r := hsub_neg ⟨by linarith, by linarith⟩
  have hval := heq_ball ht0
  dsimp only at hval
  have hneg_eq : -r / 2 = -(r / 2) := by ring
  rw [hneg_eq, abs_of_neg (by linarith : -(r / 2) < 0)] at hval
  simp only [neg_neg, hk.neg_pow] at hval
  have hpos_pow : 0 < (r / 2) ^ k := pow_pos (by linarith) k
  linarith

private lemma not_analyticAt_abs_pow_even_mul_log {m : ℕ} (hm : 1 ≤ m) :
    ¬ AnalyticAt ℝ (fun t : ℝ ↦ |t| ^ (2 * m) * Real.log |t|) 0 := by
  intro h
  obtain ⟨r, hf⟩ := h.hasFPowerSeriesAt
  set p := FormalMultilinearSeries.ofScalars ℝ fun n ↦
    iteratedDeriv n (fun t : ℝ ↦ |t| ^ (2 * m) * Real.log |t|) 0 / (n.factorial : ℝ)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Metric.eball_mem_nhds (0 : ℝ) hf.r_pos)
  have hseries_apply : ∀ (s : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (x : ℝ),
      s n (fun _ ↦ x) = s.coeff n * x ^ n := by
    intro s n x
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  suffices hvanish : ∀ j : ℕ, j ≤ 2 * m →
      ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
        HasFPowerSeriesOnBall
          (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - j) * Real.log |t|) q 0
          (ENNReal.ofReal δ) by
    obtain ⟨q, hq⟩ := hvanish (2 * m) le_rfl
    have hcont : ContinuousAt
        (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - 2 * m) * Real.log |t|) 0 :=
      hq.analyticAt.continuousAt
    have hlim : Tendsto
        (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - 2 * m) * Real.log |t|)
        (𝓝[>] (0 : ℝ)) (𝓝 (q.coeff 0)) := by
      have h0 :
          (if (0 : ℝ) = 0 then q.coeff 0 else (0 : ℝ) ^ (2 * m - 2 * m) * Real.log |(0 : ℝ)|) =
            q.coeff 0 := by simp
      have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at htend
    have hlog_eq :
        (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - 2 * m) * Real.log |t|) =ᶠ[𝓝[>] 0]
        Real.log := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      simp [ht0, abs_of_pos ht]
    have hlog_lim : Tendsto Real.log (𝓝[>] (0 : ℝ)) (𝓝 (q.coeff 0)) := hlim.congr' hlog_eq
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero (q.coeff 0) hlog_lim
  intro j
  induction j with
  | zero =>
    intro _
    have hball_le : ENNReal.ofReal δ ≤ r := by
      by_cases hr_top : r = ⊤
      · simp [hr_top]
      · rw [← ENNReal.ofReal_toReal hr_top]
        apply ENNReal.ofReal_le_ofReal
        by_contra hlt
        push Not at hlt
        have hmem : r.toReal ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
          exact hlt
        have heb := hδ_ball hmem
        rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero,
          abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr_top] at heb
        exact lt_irrefl r heb
    have hp0 : p.coeff 0 = 0 := by
      have h0 := hf.hasSum (y := 0) (Metric.mem_eball_self hf.r_pos)
      simp only [zero_add, hseries_apply, abs_zero, zero_pow (by omega : 2 * m ≠ 0), zero_mul] at h0
      have hsingle : HasSum (fun n : ℕ ↦ p.coeff n * (0 : ℝ) ^ n) (p.coeff 0) := by
        simpa using hasSum_single 0 (fun n hn ↦ by simp [hn] : ∀ n ≠ 0, p.coeff n * (0 : ℝ) ^ n = 0)
      exact hsingle.unique h0
    have hf' : HasFPowerSeriesOnBall (fun t : ℝ ↦ |t| ^ (2 * m) * Real.log |t|) p 0
        (ENNReal.ofReal δ) := hf.mono (ENNReal.ofReal_pos.mpr hδ_pos) hball_le
    refine ⟨p, hf'.congr fun {t} _ ↦ ?_⟩
    by_cases ht0 : t = 0
    · simp [ht0, hp0]
    · have heven : |t| ^ (2 * m) = t ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
      simp [ht0, heven]
  | succ j ih =>
    intro hj
    obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hj)
    have hsub_pos : 1 ≤ 2 * m - j := by omega
    have hq0 : q.coeff 0 = 0 := by
      have hcont := hq.analyticAt.continuousAt
      have h0 :
          (if (0 : ℝ) = 0 then q.coeff 0 else (0 : ℝ) ^ (2 * m - j) * Real.log |(0 : ℝ)|) =
            q.coeff 0 := by simp
      have hlim1 : Tendsto
          (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - j) * Real.log |t|)
          (𝓝[>] (0 : ℝ)) (𝓝 (q.coeff 0)) := by
        have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [h0] at htend
      have hlim2 : Tendsto
          (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - j) * Real.log |t|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have heq :
            (fun t : ℝ ↦ if t = 0 then q.coeff 0 else t ^ (2 * m - j) * Real.log |t|) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ t ^ (2 * m - j - 1) * (t * Real.log t) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t ≠ 0 := ne_of_gt ht
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht0), abs_of_pos ht, ← mul_assoc, ← pow_succ,
            Nat.sub_add_cancel hsub_pos]
        refine Tendsto.congr' heq.symm ?_
        have hmul0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * t ^ ((1 / 2 : ℝ))) ?_ ?_
          · filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)] with t ⟨ht0, ht1⟩
            have ht0' : 0 < t := ht0
            have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0'.le ht1.le
            have hlog_bound : -(1 / 2 : ℝ) * Real.log t ≤ t ^ (-(1 / 2 : ℝ)) - 1 := by
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0' (-(1 / 2 : ℝ)))
              rwa [Real.log_rpow ht0'] at h1
            have habs : ‖t * Real.log t‖ = -(t * Real.log t) := by
              rw [Real.norm_eq_abs,
                abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0'.le hlog_nonpos)]
            rw [habs]
            have h2t : 0 < 2 * t := by linarith
            have hstep := mul_le_mul_of_nonneg_left hlog_bound h2t.le
            have hmul_le : -(t * Real.log t) ≤ 2 * (t * t ^ (-(1 / 2 : ℝ))) := by linarith
            have hpow_eq : t * t ^ (-(1 / 2 : ℝ)) = t ^ ((1 / 2 : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one t]
              rw [← Real.rpow_add ht0']
              congr 1; norm_num
            linarith
          · simpa using (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
              (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul 2
        have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (2 * m - j - 1)) (𝓝[>] (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (2 * m - j - 1))) :=
          ((continuous_pow (2 * m - j - 1)).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hpow0.mul hmul0
      exact tendsto_nhds_unique hlim1 hlim2
    have hshift := hasFPowerSeriesOnBall_shift_one hq hq0
    set q' := FormalMultilinearSeries.ofScalars ℝ fun n ↦ q.coeff (n + 1)
    refine ⟨q', hshift.congr fun {t} ht_ball ↦ ?_⟩
    dsimp only
    by_cases ht0 : t = 0
    · subst ht0
      have h0 := hshift.hasSum (y := 0) (Metric.mem_eball_self hshift.r_pos)
      simp only [zero_add, hseries_apply] at h0
      have hsingle : HasSum (fun n : ℕ ↦ q'.coeff n * (0 : ℝ) ^ n) (q'.coeff 0) := by
        simpa using hasSum_single 0
          (fun n hn ↦ by simp [hn] : ∀ n ≠ 0, q'.coeff n * (0 : ℝ) ^ n = 0)
      have heq0 : (∑' n : ℕ, q.coeff (n + 1) * (0 : ℝ) ^ n) = q'.coeff 0 :=
        (hsingle.unique h0).symm
      simp [heq0]
    · have hqsum := hq.hasSum (y := t) ht_ball
      simp only [zero_add, hseries_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0)] at hqsum
      have hqsum' : HasSum (fun n : ℕ ↦ q.coeff n * t ^ n)
          (t ^ (2 * m - j) * Real.log |t| + ∑ i ∈ Finset.range 1, q.coeff i * t ^ i) := by
        simpa [hq0] using hqsum
      rw [← hasSum_nat_add_iff 1] at hqsum'
      have hmul : HasSum (fun n : ℕ ↦ t * (q.coeff (n + 1) * t ^ n))
          (t ^ (2 * m - j) * Real.log |t|) := by
        refine hqsum'.congr_fun fun n ↦ by rw [pow_succ]; ring
      have hdiv_sum : HasSum (fun n : ℕ ↦ q.coeff (n + 1) * t ^ n)
          ((t ^ (2 * m - j) * Real.log |t|) / t) := by
        have hd := hmul.div_const t
        have heq_f : (fun n : ℕ ↦ t * (q.coeff (n + 1) * t ^ n) / t) =
            fun n : ℕ ↦ q.coeff (n + 1) * t ^ n := by
          ext n; exact mul_div_cancel_left₀ _ ht0
        rwa [heq_f] at hd
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht0), hdiv_sum.tsum_eq]
      have hdiv : (t ^ (2 * m - j) * Real.log |t|) / t =
          t ^ (2 * m - (j + 1)) * Real.log |t| := by
        rw [show 2 * m - j = (2 * m - (j + 1)) + 1 by omega, pow_succ]
        field_simp [ht0]
      exact hdiv

/-- Non-analyticity of polyharmonic spline kernels at their center: in dimension $d \ge 1$, for
every $k \ge 1$ (odd radial powers $r^k$ or even thin-plate splines $r^k \log r$ with $k \ge 2$),
$z \mapsto \phi_k(\|z - \xi\|_2)$ is not real-analytic at $\xi$. -/
theorem not_analyticAt_polyharmonicKernel_self {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ¬ AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel k z ξ) ξ := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ξ + t • e₀
  have hγ : AnalyticAt ℝ γ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ0 : γ 0 = ξ := by simp [γ]
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t|) 0 := by
    have h' : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
        RadialBasis.polyharmonicKernel k z ξ) (γ 0) := by rwa [hγ0]
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ RadialBasis.polyharmonicKernel k (γ t) ξ) 0 := h'.comp hγ
    have heq : (fun t : ℝ ↦ RadialBasis.polyharmonicKernel k (γ t) ξ) =
        fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t| := by
      ext t
      simp [γ, RadialBasis.polyharmonicKernel_def, norm_smul, he₀, Real.norm_eq_abs]
    rwa [heq] at h1
  rcases Nat.even_or_odd k with hev | hodd
  · rcases hev with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have heq : (fun t : ℝ ↦ RadialBasis.polyharmonicProfile (m + m) |t|) =
        fun t : ℝ ↦ |t| ^ (2 * m) * Real.log |t| := by
      ext t
      rw [RadialBasis.polyharmonicProfile_of_even ⟨m, rfl⟩, show m + m = 2 * m by omega]
    rw [heq] at hcomp
    exact not_analyticAt_abs_pow_even_mul_log hm hcomp
  · have heq : (fun t : ℝ ↦ RadialBasis.polyharmonicProfile k |t|) =
        fun t : ℝ ↦ |t| ^ k := by
      ext t
      rw [RadialBasis.polyharmonicProfile_of_odd hodd]
    rw [heq] at hcomp
    exact not_analyticAt_abs_pow_odd hodd hcomp

end Papers.arxiv_2303_14074
