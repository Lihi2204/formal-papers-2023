module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.MittagLeffler
public import Papers.arxiv_2302_04674.BasicRelationship
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Nabla Laplace Transform of Tempered Fractional Operators and Eigenvalue Solutions

This module formalizes the power-series foundations of the nabla Laplace transform, the frequency-
shifting and convolution laws, the nabla Laplace transforms of exponentially tempered Grünwald--
Letnikov, integer-order, Riemann--Liouville, and Caputo operators, and the closed-form solution of
the `w`-tempered Caputo fractional eigenvalue equation from Section 3.3 of Yiheng Wei, Linlin Zhao,
Xuan Zhao, and Jinde Cao, *"On some analytic properties of nabla tempered fractional calculus"*
(`arXiv:2302.04674v1`).

## Main declarations

* `Papers.arxiv_2302_04674.summable_norm_nablaLaplace_of_ball`,
  `Papers.arxiv_2302_04674.invNablaLaplace_nablaLaplace`,
  `Papers.arxiv_2302_04674.eq_of_nablaLaplace_eq_on_ball`: absolute convergence on open disks
  around `s = 1`, analytic Taylor-coefficient inversion via `invNablaLaplace`, and uniqueness of
  the nabla Laplace transform along `discreteRay (a + 1)`.
* `Papers.arxiv_2302_04674.nablaLaplace_nablaConv`,
  `Papers.arxiv_2302_04674.nablaLaplace_expWeight_mul`,
  `Papers.arxiv_2302_04674.nablaLaplace_inv_expWeight_mul`,
  `Papers.arxiv_2302_04674.hasSum_binomial_one_sub`: discrete Cauchy-product convolution theorem,
  exponential weight frequency shifts, and complex binomial series expansion around `u = 1`.
* `Papers.arxiv_2302_04674.nablaLaplace_grunwaldNabla`,
  `Papers.arxiv_2302_04674.nablaLaplace_expGrunwaldNabla`: nabla Laplace transforms of untempered
  and exponentially tempered Grünwald--Letnikov operators (valid for all `α : ℝ`, including
  `α ∉ posInts`).
* `Papers.arxiv_2302_04674.nablaLaplace_expNablaDiff_rev`,
  `Papers.arxiv_2302_04674.nablaLaplace_expNablaDiff`,
  `Papers.arxiv_2302_04674.nablaLaplace_expRLNabla`,
  `Papers.arxiv_2302_04674.nablaLaplace_expCaputoNabla`,
  `Papers.arxiv_2302_04674.nablaLaplace_exp_operators`: nabla Laplace transforms of exponentially
  tempered integer-order, Riemann--Liouville, and Caputo differences.
* `Papers.arxiv_2302_04674.temperedCaputoNabla_eigenvalue_solution`,
  `Papers.arxiv_2302_04674.nablaLaplaceKernel_eq_discreteNablaMLOne`,
  `Papers.arxiv_2302_04674.errata_corollary3_1_missing_base_weight_counterexample`: closed-form
  eigenfunction formula for `temperedCaputoNabla`, identification of `nablaLaplaceKernel` with
  `Real.discreteNablaMLOne` for `|μ| < 1`, and non-normalized base-weight counterexample.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Definition3.3}`, `\label{Eq3.85}`: `summable_norm_nablaLaplace_of_ball`,
    `invNablaLaplace_nablaLaplace`, `eq_of_nablaLaplace_eq_on_ball`.
  - `\label{Theorem3.14}`, `\label{Eq3.86}`--`\label{Eq3.89}`: `nablaLaplace_expWeight_mul`,
    `nablaLaplace_inv_expWeight_mul`, `nablaLaplace_nablaConv`, `hasSum_binomial_one_sub`,
    `nablaLaplace_grunwaldNabla`, `nablaLaplace_expGrunwaldNabla`.
  - `\label{Theorem3.15}`, `\label{Eq3.90}`--`\label{Eq3.99}`:
    `nablaLaplace_iter_backwardDiff_rev`, `nablaLaplace_iter_backwardDiff`,
    `nablaLaplace_expNablaDiff_rev`, `nablaLaplace_expNablaDiff`, `nablaLaplace_expRLNabla`,
    `nablaLaplace_expCaputoNabla`, `nablaLaplace_exp_operators`.
  - `\label{Corollary3.1}`: `temperedCaputoNabla_eigenvalue_solution`,
    `temperedCaputoNabla_eigenvalue_solution_unit_base`,
    `nablaLaplaceKernel_eq_discreteNablaMLOne`.

## Formalization Notes

In `\label{Corollary3.1}` (`TEquation.tex`, line 1339), substituting `z(k) := w(k) x(k)` into the
untempered Caputo initial-value problem `{}_a^{\mathrm{C}}\nabla_k^\alpha z(k) = \mu z(k)` yields
`z(k) = \mathcal{F}_{\alpha, 1}(\mu, k, a) z(a) = w(a) \mathcal{F}_{\alpha, 1}(\mu, k, a) x(a)`, so
dividing by `w(k)` gives `x(k) = (w(a) / w(k)) \mathcal{F}_{\alpha, 1}(\mu, k, a) x(a)`. The
printed formula `x(k) = w^{-1}(k) \mathcal{F}_{\alpha, 1}(\mu, k, a) x(a)` holds when `w(a) = 1`
(such as `w(k) = (1 - \lambda)^{k - a}`), whereas for unnormalized nonzero weights (`w(a) = 2`), it
omits the factor `w(a)`, as witnessed by `errata_corollary3_1_missing_base_weight_counterexample`.
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial Filter
open scoped Topology ENNReal NNReal

/-! ### Foundational power-series, convolution, and frequency-shift API -/

/-- Congruence of `nablaLaplaceSummable` for functions agreeing on `discreteRay (a + 1)`. -/
theorem nablaLaplaceSummable_congr {a : ℝ} {x y : ℝ → ℝ}
    (hxy : ∀ k ∈ discreteRay (a + 1), x k = y k) (s : ℂ) :
    nablaLaplaceSummable a x s ↔ nablaLaplaceSummable a y s := by
  rw [nablaLaplaceSummable_iff, nablaLaplaceSummable_iff]
  refine summable_congr fun j ↦ ?_
  rw [hxy _ ⟨j, by push_cast; ring⟩]

/-- Congruence of `nablaLaplace` for functions agreeing on `discreteRay (a + 1)`. -/
theorem nablaLaplace_congr {a : ℝ} {x y : ℝ → ℝ}
    (hxy : ∀ k ∈ discreteRay (a + 1), x k = y k) (s : ℂ) :
    nablaLaplace a x s = nablaLaplace a y s := by
  rw [nablaLaplace_def, nablaLaplace_def]
  refine tsum_congr fun j ↦ ?_
  rw [hxy _ ⟨j, by push_cast; ring⟩]

/-- Additivity of `nablaLaplaceSummable`. -/
theorem nablaLaplaceSummable_add {a : ℝ} {x y : ℝ → ℝ} {s : ℂ}
    (hx : nablaLaplaceSummable a x s) (hy : nablaLaplaceSummable a y s) :
    nablaLaplaceSummable a (fun k ↦ x k + y k) s := by
  rw [nablaLaplaceSummable_iff] at hx hy ⊢
  exact (hx.add hy).congr fun j ↦ by push_cast; ring

/-- Additivity of `nablaLaplace` at any convergent frequency `s`. -/
theorem nablaLaplace_add {a : ℝ} {x y : ℝ → ℝ} {s : ℂ}
    (hx : nablaLaplaceSummable a x s) (hy : nablaLaplaceSummable a y s) :
    nablaLaplace a (fun k ↦ x k + y k) s = nablaLaplace a x s + nablaLaplace a y s := by
  rw [nablaLaplaceSummable_iff] at hx hy
  rw [nablaLaplace_def, nablaLaplace_def, nablaLaplace_def, ← hx.tsum_add hy]
  exact tsum_congr fun j ↦ by push_cast; ring

/-- Subtractivity of `nablaLaplaceSummable`. -/
theorem nablaLaplaceSummable_sub {a : ℝ} {x y : ℝ → ℝ} {s : ℂ}
    (hx : nablaLaplaceSummable a x s) (hy : nablaLaplaceSummable a y s) :
    nablaLaplaceSummable a (fun k ↦ x k - y k) s := by
  rw [nablaLaplaceSummable_iff] at hx hy ⊢
  exact (hx.sub hy).congr fun j ↦ by push_cast; ring

/-- Subtractivity of `nablaLaplace` at any convergent frequency `s`. -/
theorem nablaLaplace_sub {a : ℝ} {x y : ℝ → ℝ} {s : ℂ}
    (hx : nablaLaplaceSummable a x s) (hy : nablaLaplaceSummable a y s) :
    nablaLaplace a (fun k ↦ x k - y k) s = nablaLaplace a x s - nablaLaplace a y s := by
  rw [nablaLaplaceSummable_iff] at hx hy
  rw [nablaLaplace_def, nablaLaplace_def, nablaLaplace_def, ← hx.tsum_sub hy]
  exact tsum_congr fun j ↦ by push_cast; ring

/-- Scalar homogeneity of `nablaLaplaceSummable`. -/
theorem nablaLaplaceSummable_const_mul {a : ℝ} (c : ℝ) {x : ℝ → ℝ} {s : ℂ}
    (hx : nablaLaplaceSummable a x s) :
    nablaLaplaceSummable a (fun k ↦ c * x k) s := by
  rw [nablaLaplaceSummable_iff] at hx ⊢
  exact (hx.mul_left (c : ℂ)).congr fun j ↦ by push_cast; ring

/-- Unconditional real scalar homogeneity of `nablaLaplace`. -/
theorem nablaLaplace_const_mul (a c : ℝ) (x : ℝ → ℝ) (s : ℂ) :
    nablaLaplace a (fun k ↦ c * x k) s = (c : ℂ) * nablaLaplace a x s := by
  rw [nablaLaplace_def, nablaLaplace_def, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by push_cast; ring

/-- Finite-sum closure of `nablaLaplaceSummable`. -/
theorem nablaLaplaceSummable_finset_sum {ι : Type*} (S : Finset ι) {a : ℝ} {f : ι → ℝ → ℝ}
    {s : ℂ} (hf : ∀ i ∈ S, nablaLaplaceSummable a (f i) s) :
    nablaLaplaceSummable a (fun k ↦ ∑ i ∈ S, f i k) s := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [nablaLaplaceSummable_iff]; simp
  | insert b S hbS ih =>
    simpa only [Finset.sum_insert hbS] using nablaLaplaceSummable_add
      (hf b (Finset.mem_insert_self b S))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of `nablaLaplace`. -/
theorem nablaLaplace_finset_sum {ι : Type*} (S : Finset ι) {a : ℝ} {f : ι → ℝ → ℝ} {s : ℂ}
    (hf : ∀ i ∈ S, nablaLaplaceSummable a (f i) s) :
    nablaLaplace a (fun k ↦ ∑ i ∈ S, f i k) s =
      ∑ i ∈ S, nablaLaplace a (f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nablaLaplace_def]
  | insert b S hbS ih =>
    have hb := hf b (Finset.mem_insert_self b S)
    have hS := nablaLaplaceSummable_finset_sum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hbS]
    rw [nablaLaplace_add hb hS, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- If the nabla Laplace series of `x` converges on an open disk `‖z - 1‖ < r` (`0 < r`), then it
converges absolutely at every point of that disk. -/
theorem summable_norm_nablaLaplace_of_ball {a r : ℝ} (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) {s : ℂ}
    (hs : ‖s - 1‖ < r) :
    Summable fun j : ℕ ↦ ‖(1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ := by
  let r' : ℝ := (‖s - 1‖ + r) / 2
  have hr'_pos : 0 < r' := by dsimp [r']; linarith [norm_nonneg (s - 1)]
  have hs_lt : ‖s - 1‖ < r' := by dsimp [r']; linarith
  have hr'_lt : r' < r := by dsimp [r']; linarith
  let z : ℂ := 1 - (r' : ℂ)
  have hz_norm : ‖z - 1‖ < r := by
    have hsub : z - 1 = -(r' : ℂ) := by dsimp [z]; ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
    exact hr'_lt
  have hz_sum : Summable fun j : ℕ ↦
      (r' : ℂ) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have h1 := (nablaLaplaceSummable_iff a x z).mp (hconv z hz_norm)
    have hsub : 1 - z = (r' : ℂ) := by dsimp [z]; ring
    simpa only [hsub] using h1
  have h_ev : ∀ᶠ j : ℕ in atTop,
      ‖(r' : ℂ) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ < 1 := by
    have ht := hz_sum.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    exact ht.eventually_lt_const zero_lt_one
  have hgeom : Summable fun j : ℕ ↦ (‖s - 1‖ / r') ^ j :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr'_pos.le)
      ((div_lt_one hr'_pos).mpr hs_lt)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [h_ev] with j hj
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_sub_rev]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le] at hj
  have hdiv : ‖s - 1‖ ^ j * ‖((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ =
      (‖s - 1‖ / r') ^ j * (r' ^ j * ‖((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖) := by
    rw [div_pow]
    field_simp [pow_ne_zero j hr'_pos.ne']
  rw [hdiv]
  exact mul_le_of_le_one_right (pow_nonneg (div_nonneg (norm_nonneg _) hr'_pos.le) j) hj.le

private lemma hasFPowerSeriesOnBall_nablaLaplace_one_sub {a r : ℝ} (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ nablaLaplace a x (1 - w))
      (FormalMultilinearSeries.ofScalars ℂ
        fun j : ℕ ↦ ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
      0 (ENNReal.ofReal r) := by
  let c : ℕ → ℂ := fun j ↦ ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun ρ _ hρ_lt ↦ ?_
    have hρ_real : (ρ : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp
      (by simpa [ENNReal.ofReal_coe_nnreal] using hρ_lt)
    let s : ℂ := 1 - ((ρ : ℝ) : ℂ)
    have hs : ‖s - 1‖ < r := by
      have hsub : s - 1 = -((ρ : ℝ) : ℂ) := by dsimp [s]; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact hρ_real
    refine p.le_radius_of_summable_norm ((summable_norm_nablaLaplace_of_ball hr hconv hs).congr ?_)
    intro j
    have hsub : 1 - s = ((ρ : ℝ) : ℂ) := by dsimp [s]; ring
    rw [hsub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg,
      FormalMultilinearSeries.ofScalars_norm, mul_comm]
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  refine ((p.hasFPowerSeriesOnBall (hr_pos.trans_le hrad)).mono hr_pos hrad).congr fun w _ ↦ ?_
  rw [nablaLaplace_def, FormalMultilinearSeries.sum]
  refine tsum_congr fun j ↦ ?_
  have h1 : 1 - (1 - w) = w := by ring
  rw [h1, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- Taylor-coefficient inversion of `nablaLaplace`: if `x` has a convergent nabla Laplace transform
on `‖z - 1‖ < r` (`0 < r`), then `invNablaLaplace (nablaLaplace a x) a k = x k` for every
`k ∈ discreteRay (a + 1)`. -/
theorem invNablaLaplace_nablaLaplace {a r : ℝ} (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) {k : ℝ}
    (hk : k ∈ discreteRay (a + 1)) :
    invNablaLaplace (nablaLaplace a x) a k = x k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  have hle : a + 1 ≤ a + 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsub : a + 1 + (m : ℝ) - (a + 1) = (m : ℝ) := by ring
  have hp := hasFPowerSeriesOnBall_nablaLaplace_one_sub hr hconv
  let G : ℂ → ℂ := fun w ↦ nablaLaplace a x (1 - w)
  have hG_ps := (hp.analyticAt (f := G)).hasFPowerSeriesAt
  have heq := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hG_ps
  have hcoeff := (FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℂ)
    (fun j : ℕ ↦ ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) _).mp heq
  have hm := congrFun hcoeff m
  rw [invNablaLaplace_def]
  simp only [hle, ↓reduceIte, hsub, Nat.floor_natCast]
  change (iteratedDeriv m G 0 / (m.factorial : ℂ)).re = _
  rw [← hm, Complex.ofReal_re]
  congr 1; push_cast; ring

/-- Uniqueness of the nabla Laplace transform: two functions whose nabla Laplace series converge and
agree on `‖s - 1‖ < r` (`0 < r`) coincide everywhere on `discreteRay (a + 1)`. -/
theorem eq_of_nablaLaplace_eq_on_ball {a r : ℝ} (hr : 0 < r) {x y : ℝ → ℝ}
    (hx : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z)
    (hy : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a y z)
    (hxy : ∀ s : ℂ, ‖s - 1‖ < r → nablaLaplace a x s = nablaLaplace a y s)
    {k : ℝ} (hk : k ∈ discreteRay (a + 1)) :
    x k = y k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  have hpx := (hasFPowerSeriesOnBall_nablaLaplace_one_sub hr hx).hasFPowerSeriesAt
  have hpy := (hasFPowerSeriesOnBall_nablaLaplace_one_sub hr hy).hasFPowerSeriesAt
  have hev : ∀ᶠ w : ℂ in 𝓝 0, nablaLaplace a x (1 - w) = nablaLaplace a y (1 - w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    apply hxy
    have hsub : 1 - w - 1 = -w := by ring
    rw [hsub, norm_neg]
    simpa [Metric.mem_ball] using hw
  have hser := hpx.eq_formalMultilinearSeries_of_eventually hpy hev
  have hcoeff := congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℂ)
    (fun j : ℕ ↦ ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) _).mp hser) m
  have hreal := Complex.ofReal_inj.mp hcoeff
  have hidx : a + ((m + 1 : ℕ) : ℝ) = a + 1 + (m : ℝ) := by push_cast; ring
  simpa only [hidx] using hreal

/-- Pointwise norm-summable Cauchy product theorem for `nablaConv` and `nablaLaplace`. -/
theorem nablaLaplace_nablaConv_of_summable_norm {a : ℝ} {x y : ℝ → ℝ} {s : ℂ}
    (hx : Summable fun j : ℕ ↦ ‖(1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖)
    (hy : Summable fun j : ℕ ↦ ‖(1 - s) ^ j * ((y (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖) :
    nablaLaplaceSummable a (nablaConv a x y) s ∧
      nablaLaplace a (nablaConv a x y) s = nablaLaplace a x s * nablaLaplace a y s := by
  let fx : ℕ → ℂ := fun j ↦ (1 - s) ^ j * ((x (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  let fy : ℕ → ℂ := fun j ↦ (1 - s) ^ j * ((y (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  have hterm : ∀ m : ℕ,
      (1 - s) ^ m * ((nablaConv a x y (a + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
        ∑ i ∈ Finset.range (m + 1), fx i * fy (m - i) := by
    intro m
    have harg : a + ((m + 1 : ℕ) : ℝ) = a + 1 + (m : ℝ) := by push_cast; ring
    rw [harg, nablaConv_def, raySum_add_natCast, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hx_arg : a + 1 + (m : ℝ) + a + 1 - (a + 1 + ((m - i : ℕ) : ℝ)) =
        a + ((i + 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hi']; push_cast; ring
    have hy_arg : a + 1 + ((m - i : ℕ) : ℝ) = a + ((m - i + 1 : ℕ) : ℝ) := by push_cast; ring
    have hpow : (1 - s) ^ m = (1 - s) ^ i * (1 - s) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    dsimp only [fx, fy]
    rw [hx_arg, hy_arg, hpow, Complex.ofReal_mul]; ring
  have hsum_norm := summable_norm_sum_mul_range_of_summable_norm (f := fx) (g := fy) hx hy
  refine ⟨(nablaLaplaceSummable_iff _ _ _).mpr (hsum_norm.of_norm.congr fun m ↦ (hterm m).symm),
    ?_⟩
  rw [nablaLaplace_def, nablaLaplace_def, nablaLaplace_def]
  change (∑' m : ℕ, (1 - s) ^ m * ((nablaConv a x y (a + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =
    (∑' i : ℕ, fx i) * (∑' j : ℕ, fy j)
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hx hy]
  exact tsum_congr hterm

/-- Disk-convergence Cauchy product theorem for `nablaConv`: if `x` and `y` have convergent nabla
Laplace transforms on `‖z - 1‖ < r` (`0 < r`), then `nablaConv a x y` converges on `‖s - 1‖ < r`
with transform equal to the product of their transforms. -/
theorem nablaLaplace_nablaConv {a r : ℝ} (hr : 0 < r) {x y : ℝ → ℝ}
    (hx : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z)
    (hy : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a y z) {s : ℂ}
    (hs : ‖s - 1‖ < r) :
    nablaLaplaceSummable a (nablaConv a x y) s ∧
      nablaLaplace a (nablaConv a x y) s = nablaLaplace a x s * nablaLaplace a y s :=
  nablaLaplace_nablaConv_of_summable_norm
    (summable_norm_nablaLaplace_of_ball hr hx hs)
    (summable_norm_nablaLaplace_of_ball hr hy hs)

private lemma one_sub_ofReal_ne_zero {lam : ℝ} (hlam : lam ≠ 1) : (1 - (lam : ℂ)) ≠ 0 := by
  intro h0
  apply hlam
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

/-- Exponential forward-weight frequency-shift equivalence for `nablaLaplaceSummable`. -/
theorem nablaLaplaceSummable_expWeight_mul_iff {a lam : ℝ} (hlam : lam ≠ 1) (x : ℝ → ℝ)
    (s : ℂ) :
    nablaLaplaceSummable a (fun k ↦ expWeight a lam k * x k) s ↔
      nablaLaplaceSummable a x (s + (lam : ℂ) - (lam : ℂ) * s) := by
  rw [nablaLaplaceSummable_iff, nablaLaplaceSummable_iff]
  conv_rhs => rw [← summable_mul_left_iff (one_sub_ofReal_ne_zero hlam)]
  refine summable_congr fun j ↦ ?_
  have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
    simpa only [Int.cast_natCast, zpow_natCast] using expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
  have hbase : 1 - (s + (lam : ℂ) - (lam : ℂ) * s) = (1 - (lam : ℂ)) * (1 - s) := by ring
  rw [hw, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    pow_succ, hbase, mul_pow]
  ring

/-- Exponential forward-weight frequency-shift identity for `nablaLaplace`. -/
theorem nablaLaplace_expWeight_mul (a lam : ℝ) (x : ℝ → ℝ) (s : ℂ) :
    nablaLaplace a (fun k ↦ expWeight a lam k * x k) s =
      (1 - (lam : ℂ)) * nablaLaplace a x (s + (lam : ℂ) - (lam : ℂ) * s) := by
  rw [nablaLaplace_def, nablaLaplace_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
    simpa only [Int.cast_natCast, zpow_natCast] using expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
  have hbase : 1 - (s + (lam : ℂ) - (lam : ℂ) * s) = (1 - (lam : ℂ)) * (1 - s) := by ring
  rw [hw, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    pow_succ, hbase, mul_pow]
  ring

/-- Exponential inverse-weight frequency-shift equivalence for `nablaLaplaceSummable`. -/
theorem nablaLaplaceSummable_inv_expWeight_mul_iff {a lam : ℝ} (hlam : lam ≠ 1) (g : ℝ → ℝ)
    (s : ℂ) :
    nablaLaplaceSummable a (fun k ↦ (expWeight a lam k)⁻¹ * g k) s ↔
      nablaLaplaceSummable a g ((s - (lam : ℂ)) / (1 - (lam : ℂ))) := by
  have h1lam := one_sub_ofReal_ne_zero hlam
  rw [nablaLaplaceSummable_iff, nablaLaplaceSummable_iff]
  conv_rhs => rw [← summable_mul_left_iff (inv_ne_zero h1lam)]
  refine summable_congr fun j ↦ ?_
  have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
    simpa only [Int.cast_natCast, zpow_natCast] using expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
  have hbase : 1 - (s - (lam : ℂ)) / (1 - (lam : ℂ)) = (1 - s) / (1 - (lam : ℂ)) := by
    field_simp [h1lam]; ring
  rw [hw, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, pow_succ, mul_inv, hbase, div_eq_mul_inv, mul_pow]
  ring

/-- Exponential inverse-weight frequency-shift identity for `nablaLaplace`. -/
theorem nablaLaplace_inv_expWeight_mul {a lam : ℝ} (hlam : lam ≠ 1) (g : ℝ → ℝ) (s : ℂ) :
    nablaLaplace a (fun k ↦ (expWeight a lam k)⁻¹ * g k) s =
      (1 - (lam : ℂ))⁻¹ * nablaLaplace a g ((s - (lam : ℂ)) / (1 - (lam : ℂ))) := by
  have h1lam := one_sub_ofReal_ne_zero hlam
  rw [nablaLaplace_def, nablaLaplace_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hw : expWeight a lam (a + ((j + 1 : ℕ) : ℝ)) = (1 - lam) ^ (j + 1) := by
    simpa only [Int.cast_natCast, zpow_natCast] using expWeight_add_intCast a lam ((j + 1 : ℕ) : ℤ)
  have hbase : 1 - (s - (lam : ℂ)) / (1 - (lam : ℂ)) = (1 - s) / (1 - (lam : ℂ)) := by
    field_simp [h1lam]; ring
  rw [hw, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, pow_succ, mul_inv, hbase, div_eq_mul_inv, mul_pow]
  ring

/-- Complex binomial series expansion around `u = 1`: for `‖1 - u‖ < 1` and `α : ℝ`, the series
`∑_{i=0}^∞ (-1)^i \binom{α}{i} (1 - u)^i` is norm-summable and converges to `u ^ (α : ℂ)`. -/
theorem hasSum_binomial_one_sub (α : ℝ) {u : ℂ} (hu : ‖1 - u‖ < 1) :
    Summable (fun i : ℕ ↦ ‖((-1 : ℂ) ^ i * (Ring.choose α i : ℂ)) * (1 - u) ^ i‖) ∧
      HasSum (fun i : ℕ ↦ ((-1 : ℂ) ^ i * (Ring.choose α i : ℂ)) * (1 - u) ^ i)
        (u ^ (α : ℂ)) := by
  have hmem : u - 1 ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one]
    rw [norm_sub_rev] at hu
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu |>.trans_le' (by simp [eNorm_eq_nnNorm])
  have hterm : ∀ i : ℕ,
      binomialSeries ℂ (α : ℂ) i (fun _ : Fin i ↦ u - 1) =
        ((-1 : ℂ) ^ i * (Ring.choose α i : ℂ)) * (1 - u) ^ i := by
    intro i
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
      ← Complex.ofReal_choose]
    have hneg : u - 1 = (-1 : ℂ) * (1 - u) := by ring
    rw [hneg, mul_pow]; ring
  have hrad : u - 1 ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (α : ℂ)).radius :=
    Metric.eball_subset_eball binomialSeries_radius_ge_one hmem
  have hnorm : Summable fun i : ℕ ↦ ‖((-1 : ℂ) ^ i * (Ring.choose α i : ℂ)) * (1 - u) ^ i‖ :=
    ((binomialSeries ℂ (α : ℂ)).summable_norm_apply hrad).congr fun i ↦ by rw [hterm i]
  have hsum := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ)).hasSum hmem
  have h1 : (0 : ℂ) + (u - 1) = u - 1 := zero_add _
  have h2 : 1 + (u - 1) = u := by ring
  rw [h1, h2] at hsum
  exact ⟨hnorm, hsum.congr_fun fun i ↦ (hterm i).symm⟩

/-! ### Nabla Laplace transform of Grünwald--Letnikov operators -/

private lemma grunwaldNabla_eq_nablaConv_impulse {a α k : ℝ} (hk : k ∈ discreteRay (a + 1))
    (z : ℝ → ℝ) :
    grunwaldNabla a α z k =
      nablaConv a (grunwaldNabla a α (fun t ↦ if t = a + 1 then (1 : ℝ) else 0)) z k := by
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [grunwaldNabla_add_one_add_natCast, nablaConv_def, raySum_add_natCast]
  conv_rhs => rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have harg1 : a + 1 + (m : ℝ) + a + 1 - (a + 1 + ((m - i : ℕ) : ℝ)) = a + 1 + (i : ℝ) := by
    rw [Nat.cast_sub hi']; ring
  have harg2 : a + 1 + ((m - i : ℕ) : ℝ) = a + 1 + (m : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub hi']; ring
  rw [harg1, harg2, grunwaldNabla_delta_succ, ← neg_one_pow_mul_choose_eq_multichoose]

/-- Untempered Grünwald--Letnikov Laplace transform: if `z` has a convergent nabla Laplace
transform on `‖w - 1‖ < r` (`0 < r`), then `grunwaldNabla a α z` converges on
`‖s - 1‖ < min 1 r` with transform `s ^ (α : ℂ) * nablaLaplace a z s`. -/
theorem nablaLaplace_grunwaldNabla {a α r : ℝ} (hr : 0 < r) {z : ℝ → ℝ}
    (hconv : ∀ w : ℂ, ‖w - 1‖ < r → nablaLaplaceSummable a z w) {s : ℂ}
    (hs : ‖s - 1‖ < min 1 r) :
    nablaLaplaceSummable a (grunwaldNabla a α z) s ∧
      nablaLaplace a (grunwaldNabla a α z) s = s ^ (α : ℂ) * nablaLaplace a z s := by
  let K : ℝ → ℝ := grunwaldNabla a α (fun t ↦ if t = a + 1 then (1 : ℝ) else 0)
  have hs1 : ‖1 - s‖ < 1 := by rw [norm_sub_rev]; exact (lt_min_iff.mp hs).1
  have hsr : ‖s - 1‖ < r := (lt_min_iff.mp hs).2
  obtain ⟨hK_norm, hK_sum⟩ := hasSum_binomial_one_sub α hs1
  have hK_term : ∀ j : ℕ,
      (1 - s) ^ j * ((K (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
        ((-1 : ℂ) ^ j * (Ring.choose α j : ℂ)) * (1 - s) ^ j := by
    intro j
    have hidx : a + ((j + 1 : ℕ) : ℝ) = a + 1 + (j : ℝ) := by push_cast; ring
    dsimp only [K]
    rw [hidx, grunwaldNabla_delta_succ, ← neg_one_pow_mul_choose_eq_multichoose]
    push_cast; ring
  have hK_norm' : Summable fun j : ℕ ↦ ‖(1 - s) ^ j * ((K (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)‖ :=
    hK_norm.congr fun j ↦ by rw [hK_term j]
  obtain ⟨hconv_Kz, heq_Kz⟩ := nablaLaplace_nablaConv_of_summable_norm hK_norm'
    (summable_norm_nablaLaplace_of_ball hr hconv hsr)
  have hK_lap : nablaLaplace a K s = s ^ (α : ℂ) := by
    rw [nablaLaplace_def]
    exact (hK_sum.congr_fun hK_term).tsum_eq
  have hcongr_ray : ∀ k ∈ discreteRay (a + 1), grunwaldNabla a α z k = nablaConv a K z k :=
    fun k hk ↦ grunwaldNabla_eq_nablaConv_impulse hk z
  refine ⟨(nablaLaplaceSummable_congr hcongr_ray s).mpr hconv_Kz, ?_⟩
  rw [nablaLaplace_congr hcongr_ray s, heq_Kz, hK_lap]

private lemma shifted_freq_properties {lam r : ℝ} (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
    (1 - (lam : ℂ)) ≠ 0 ∧ u ≠ 0 ∧
      ‖u - 1‖ < min 1 (|1 - lam|⁻¹ * r) ∧
      u + (lam : ℂ) - (lam : ℂ) * u = s := by
  intro u
  have h1lam_pos : 0 < |1 - lam| := abs_pos.mpr (sub_ne_zero.mpr hlam.symm)
  have h1lam_c := one_sub_ofReal_ne_zero hlam
  have hu_sub : u - 1 = (s - 1) / (1 - (lam : ℂ)) := by dsimp [u]; field_simp [h1lam_c]; ring
  have hu_norm : ‖u - 1‖ = ‖s - 1‖ / |1 - lam| := by
    rw [hu_sub, norm_div]
    congr 1
    have hcast : (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hs_r : ‖s - 1‖ < r := (lt_min_iff.mp hs).1
  have hs_l : ‖s - 1‖ < |1 - lam| := (lt_min_iff.mp hs).2
  have hu_lt1 : ‖u - 1‖ < 1 := by rw [hu_norm]; exact (div_lt_one h1lam_pos).mpr hs_l
  have hu_ltr : ‖u - 1‖ < |1 - lam|⁻¹ * r := by
    rw [hu_norm, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hs_r (inv_pos.mpr h1lam_pos)
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, zero_sub, norm_neg, norm_one] at hu_lt1; exact lt_irrefl 1 hu_lt1
  have hu_inv : u + (lam : ℂ) - (lam : ℂ) * u = s := by dsimp [u]; field_simp [h1lam_c]; ring
  exact ⟨h1lam_c, hu_ne, lt_min hu_lt1 hu_ltr, hu_inv⟩

/-- Nabla Laplace transform of `expGrunwaldNabla`: for every real order `α : ℝ` (including all
`α ∉ posInts`) and `lam ≠ 1`, if `x` has a convergent nabla Laplace series on `‖z - 1‖ < r`
(`0 < r`), then `expGrunwaldNabla a α lam x` converges on `‖s - 1‖ < min r |1 - lam|` with
transform `((s - lam) / (1 - lam)) ^ α * nablaLaplace a x s`. -/
theorem nablaLaplace_expGrunwaldNabla {a α lam r : ℝ} (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    nablaLaplaceSummable a (expGrunwaldNabla a α lam x) s ∧
      nablaLaplace a (expGrunwaldNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s := by
  have h1lam_pos : 0 < |1 - lam| := abs_pos.mpr (sub_ne_zero.mpr hlam.symm)
  obtain ⟨h1lam_c, _, hu_min, hu_inv⟩ := shifted_freq_properties hlam hs
  have hz_conv : ∀ w : ℂ, ‖w - 1‖ < |1 - lam|⁻¹ * r →
      nablaLaplaceSummable a (fun m ↦ expWeight a lam m * x m) w := by
    intro w hw
    rw [nablaLaplaceSummable_expWeight_mul_iff hlam]
    apply hconv
    have hw_sub : w + (lam : ℂ) - (lam : ℂ) * w - 1 =
        ((1 - lam : ℝ) : ℂ) * (w - 1) := by push_cast; ring
    rw [hw_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_inv_mul_iff₀ h1lam_pos).mp hw
  have hr' : 0 < |1 - lam|⁻¹ * r := mul_pos (inv_pos.mpr h1lam_pos) hr
  obtain ⟨hG_sum, hG_eq⟩ := nablaLaplace_grunwaldNabla (α := α) hr' hz_conv hu_min
  have hexp_eq : expGrunwaldNabla a α lam x =
      fun k ↦ (expWeight a lam k)⁻¹ *
        grunwaldNabla a α (fun m ↦ expWeight a lam m * x m) k := by
    ext k; rw [expGrunwaldNabla_def, temperedGrunwaldNabla_def]
  rw [hexp_eq]
  refine ⟨(nablaLaplaceSummable_inv_expWeight_mul_iff hlam _ s).mpr hG_sum, ?_⟩
  rw [nablaLaplace_inv_expWeight_mul hlam, hG_eq, nablaLaplace_expWeight_mul, hu_inv]
  field_simp [h1lam_c]

/-! ### Nabla Laplace transforms of difference, Riemann--Liouville, and Caputo operators -/

private lemma nablaLaplace_backwardDiff_one {a : ℝ} {z : ℝ → ℝ} {s : ℂ}
    (hz : nablaLaplaceSummable a z s) :
    nablaLaplaceSummable a (backwardDiff (1 : ℝ) z) s ∧
      nablaLaplace a (backwardDiff (1 : ℝ) z) s =
        s * nablaLaplace a z s - ((z a : ℝ) : ℂ) := by
  let f : ℕ → ℂ := fun j ↦ (1 - s) ^ j * ((z (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
  have hf : HasSum f (nablaLaplace a z s) := by
    rw [nablaLaplace_def]; exact ((nablaLaplaceSummable_iff a z s).mp hz).hasSum
  let g : ℕ → ℂ := fun j ↦ (1 - s) ^ j * ((z (a + (j : ℝ)) : ℝ) : ℂ)
  have hg_shift : HasSum (fun m : ℕ ↦ g (m + 1)) ((1 - s) * nablaLaplace a z s) :=
    (hf.mul_left (1 - s)).congr_fun fun m ↦ by dsimp [f, g]; rw [pow_succ]; ring
  have hg : HasSum g (((z a : ℝ) : ℂ) + (1 - s) * nablaLaplace a z s) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have hg0 : g 0 = ((z a : ℝ) : ℂ) := by simp [g]
    rw [hg0]
    convert hg_shift using 1; ring
  have hdiff : HasSum
      (fun j : ℕ ↦ (1 - s) ^ j * ((backwardDiff (1 : ℝ) z (a + ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
      (s * nablaLaplace a z s - ((z a : ℝ) : ℂ)) := by
    convert hf.sub hg using 1
    · ext j
      have hsub : a + ((j + 1 : ℕ) : ℝ) - 1 = a + (j : ℝ) := by push_cast; ring
      dsimp only [f, g]; rw [backwardDiff_apply, hsub, Complex.ofReal_sub]; ring
    · ring
  exact ⟨(nablaLaplaceSummable_iff _ _ _).mpr hdiff.summable, by
    rw [nablaLaplace_def]; exact hdiff.tsum_eq⟩

/-- Untempered `n`-th backward difference Laplace transform (standard index order). -/
theorem nablaLaplace_iter_backwardDiff (n : ℕ) {a : ℝ} {z : ℝ → ℝ} {s : ℂ}
    (hz : nablaLaplaceSummable a z s) :
    nablaLaplaceSummable a ((backwardDiff (1 : ℝ))^[n] z) s ∧
      nablaLaplace a ((backwardDiff (1 : ℝ))^[n] z) s =
        s ^ n * nablaLaplace a z s -
          ∑ i ∈ Finset.range n,
            s ^ (n - 1 - i) * ((((backwardDiff (1 : ℝ))^[i] z a) : ℝ) : ℂ) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    obtain ⟨hsum_n, heq_n⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨hsum_succ, heq_succ⟩ := nablaLaplace_backwardDiff_one hsum_n
    refine ⟨hsum_succ, ?_⟩
    rw [heq_succ, heq_n, Finset.sum_range_succ]
    have hsum_mul :
        s * (∑ i ∈ Finset.range n,
          s ^ (n - 1 - i) * ((((backwardDiff (1 : ℝ))^[i] z a) : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range n,
          s ^ (n - i) * ((((backwardDiff (1 : ℝ))^[i] z a) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hexp : n - i = (n - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hlast : n + 1 - 1 - n = 0 := by omega
    have hcast :
        (∑ i ∈ Finset.range n,
          s ^ (n + 1 - 1 - i) * ((((backwardDiff (1 : ℝ))^[i] z a) : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range n,
          s ^ (n - i) * ((((backwardDiff (1 : ℝ))^[i] z a) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hsub : n + 1 - 1 - i = n - i := by omega
        rw [hsub]
    rw [hlast, pow_zero, one_mul, hcast, mul_sub, ← hsum_mul, pow_succ']; ring

/-- Untempered `n`-th backward difference Laplace transform (reversed index order). -/
theorem nablaLaplace_iter_backwardDiff_rev (n : ℕ) {a : ℝ} {z : ℝ → ℝ} {s : ℂ}
    (hz : nablaLaplaceSummable a z s) :
    nablaLaplace a ((backwardDiff (1 : ℝ))^[n] z) s =
      s ^ n * nablaLaplace a z s -
        ∑ i ∈ Finset.range n,
          s ^ i * ((((backwardDiff (1 : ℝ))^[n - 1 - i] z a) : ℝ) : ℂ) := by
  rw [(nablaLaplace_iter_backwardDiff n hz).2]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have h1 : m + 1 - 1 - (m - i) = i := by omega
    have h2 : m + 1 - 1 - i = m - i := by omega
    rw [h1, h2]

/-- Pointwise nabla Laplace transform of `expNablaDiff` (standard index order) at any convergent
frequency `s : ℂ`. -/
theorem nablaLaplace_expNablaDiff_of_summable (n : ℕ) {a lam : ℝ} (hlam : lam ≠ 1) {x : ℝ → ℝ}
    {s : ℂ} (hs : nablaLaplaceSummable a x s) :
    nablaLaplaceSummable a (expNablaDiff a n lam x) s ∧
      nablaLaplace a (expNablaDiff a n lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ n) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (n - i - 1) *
                (expNablaDiff a i lam x a : ℂ) := by
  have h1lam_c := one_sub_ofReal_ne_zero hlam
  let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
  have hu_inv : u + (lam : ℂ) - (lam : ℂ) * u = s := by dsimp [u]; field_simp [h1lam_c]; ring
  let z : ℝ → ℝ := fun m ↦ expWeight a lam m * x m
  have hz_sum : nablaLaplaceSummable a z u := by
    rw [nablaLaplaceSummable_expWeight_mul_iff hlam, hu_inv]; exact hs
  obtain ⟨hbd_sum, hbd_eq⟩ := nablaLaplace_iter_backwardDiff n hz_sum
  have hexp_eq : expNablaDiff a n lam x =
      fun k ↦ (expWeight a lam k)⁻¹ * (backwardDiff (1 : ℝ))^[n] z k := by
    ext k; rw [expNablaDiff_def, temperedNablaDiff_def]
  rw [hexp_eq]
  refine ⟨(nablaLaplaceSummable_inv_expWeight_mul_iff hlam _ s).mpr hbd_sum, ?_⟩
  rw [nablaLaplace_inv_expWeight_mul hlam]
  change (1 - (lam : ℂ))⁻¹ * nablaLaplace a ((backwardDiff (1 : ℝ))^[n] z) u = _
  rw [hbd_eq, nablaLaplace_expWeight_mul, hu_inv]
  have hsum_eq :
      (∑ i ∈ Finset.range n, u ^ (n - 1 - i) * ((((backwardDiff (1 : ℝ))^[i] z a) : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range n, u ^ (n - i - 1) * (expNablaDiff a i lam x a : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n - 1 - i = n - i - 1 := by omega
    rw [hsub, expNablaDiff_def, temperedNablaDiff_def, expWeight_self, inv_one, one_mul]
  rw [hsum_eq]
  dsimp only [u]
  field_simp [h1lam_c]

/-- Nabla Laplace transform of `expNablaDiff` with reversed boundary index order on
`‖s - 1‖ < min r |1 - lam|`. -/
theorem nablaLaplace_expNablaDiff_rev (n : ℕ) {a lam r : ℝ} {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    nablaLaplaceSummable a (expNablaDiff a n lam x) s ∧
      nablaLaplace a (expNablaDiff a n lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ n) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ i *
                (expNablaDiff a (n - i - 1) lam x a : ℂ) := by
  obtain ⟨hsum, heq⟩ := nablaLaplace_expNablaDiff_of_summable n hlam
    (hconv s (lt_min_iff.mp hs).1)
  refine ⟨hsum, ?_⟩
  rw [heq]
  congr 2
  cases n with
  | zero => simp
  | succ m =>
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have h1 : m + 1 - (m - i) - 1 = i := by omega
    have h2 : m + 1 - i - 1 = m - i := by omega
    rw [h1, h2]

/-- Nabla Laplace transform of `expNablaDiff` with standard boundary index order on
`‖s - 1‖ < min r |1 - lam|`. -/
theorem nablaLaplace_expNablaDiff (n : ℕ) {a lam r : ℝ} {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    nablaLaplaceSummable a (expNablaDiff a n lam x) s ∧
      nablaLaplace a (expNablaDiff a n lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ n) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (n - i - 1) *
                (expNablaDiff a i lam x a : ℂ) :=
  nablaLaplace_expNablaDiff_of_summable n hlam (hconv s (lt_min_iff.mp hs).1)

/-- At the basepoint `k = a`, `expRLNabla a β lam x a` vanishes identically for every real order
`β`. -/
@[simp]
theorem expRLNabla_at_base_eq_zero (a β lam : ℝ) (x : ℝ → ℝ) :
    expRLNabla a β lam x a = 0 := by
  rw [expRLNabla_def, temperedRLNabla_def, nablaRLDiff_at_base_eq_zero, mul_zero]

/-- Nabla Laplace transform of `expRLNabla` on `α ∈ (n - 1, n)` (`1 ≤ n`), preserving the formal
initial-value sum (whose terms vanish at `k = a`). -/
theorem nablaLaplace_expRLNabla {n : ℕ} (hn : 1 ≤ n) {a α lam r : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    nablaLaplaceSummable a (expRLNabla a α lam x) s ∧
      nablaLaplace a (expRLNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ i *
                (expRLNabla a (α - (i : ℝ) - 1) lam x a : ℂ) := by
  have hcongr_ray : ∀ k ∈ discreteRay (a + 1),
      expRLNabla a α lam x k = expGrunwaldNabla a α lam x k := by
    intro k hk
    rw [expRLNabla_def, expGrunwaldNabla_def]
    exact temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk (expWeight a lam) x
  obtain ⟨hsum, heq⟩ := nablaLaplace_expGrunwaldNabla (α := α) hr hconv hlam hs
  refine ⟨(nablaLaplaceSummable_congr hcongr_ray s).mpr hsum, ?_⟩
  rw [nablaLaplace_congr hcongr_ray s, heq]
  simp [expRLNabla_at_base_eq_zero]

/-- Nabla Laplace transform of `expCaputoNabla` on `α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem nablaLaplace_expCaputoNabla {n : ℕ} (hn : 1 ≤ n) {a α lam r : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    nablaLaplaceSummable a (expCaputoNabla a α lam x) s ∧
      nablaLaplace a (expCaputoNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ ((α - (i : ℝ) - 1 : ℝ) : ℂ)) *
                (expNablaDiff a i lam x a : ℂ) := by
  have hw_ray : ∀ m ∈ discreteRay (a + 1), expWeight a lam m ≠ 0 :=
    fun m hm ↦ expWeight_ne_zero_of_mem_discreteGrid hlam
      (discreteRay_succ_subset_discreteGrid a hm)
  have hed : expNablaDiff a n lam x = temperedNablaDiff n (expWeight a lam) x :=
    funext fun t ↦ expNablaDiff_def a n lam x t
  have hcongr_ray : ∀ k ∈ discreteRay (a + 1),
      expCaputoNabla a α lam x k =
        expGrunwaldNabla a (α - (n : ℝ)) lam (expNablaDiff a n lam x) k := by
    intro k hk
    rw [expCaputoNabla_def, expGrunwaldNabla_def, hed]
    exact temperedCaputoNabla_eq_temperedGrunwaldNabla_temperedNablaDiff hn hα hw_ray hk x
  have hy_conv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a (expNablaDiff a n lam x) z :=
    fun z hz ↦ (nablaLaplace_expNablaDiff_of_summable n hlam (hconv z hz)).1
  obtain ⟨hG_sum, hG_eq⟩ :=
    nablaLaplace_expGrunwaldNabla (α := α - (n : ℝ)) hr hy_conv hlam hs
  obtain ⟨_, hu_ne, _, _⟩ := shifted_freq_properties hlam hs
  let u : ℂ := (s - (lam : ℂ)) / (1 - (lam : ℂ))
  have hy_eq := (nablaLaplace_expNablaDiff n hconv hlam hs).2
  refine ⟨(nablaLaplaceSummable_congr hcongr_ray s).mpr hG_sum, ?_⟩
  rw [nablaLaplace_congr hcongr_ray s, hG_eq, hy_eq]
  change u ^ ((α - (n : ℝ) : ℝ) : ℂ) *
      (u ^ n * nablaLaplace a x s -
        1 / (1 - (lam : ℂ)) *
          ∑ i ∈ Finset.range n, u ^ (n - i - 1) * (expNablaDiff a i lam x a : ℂ)) =
    u ^ (α : ℂ) * nablaLaplace a x s -
      1 / (1 - (lam : ℂ)) *
        ∑ i ∈ Finset.range n, u ^ ((α - (i : ℝ) - 1 : ℝ) : ℂ) * (expNablaDiff a i lam x a : ℂ)
  have hmain : u ^ ((α - (n : ℝ) : ℝ) : ℂ) * u ^ n = u ^ (α : ℂ) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu_ne]
    congr 1; push_cast; ring
  rw [mul_sub, ← mul_assoc, hmain]
  congr 1
  rw [← mul_assoc, mul_comm (u ^ ((α - (n : ℝ) : ℝ) : ℂ)) (1 / (1 - (lam : ℂ))),
    mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i + 1 ≤ n := Finset.mem_range.mp hi
  rw [← mul_assoc, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu_ne]
  congr 2
  have hsub : ((n - i - 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) - 1 := by
    have h1 : n - i - 1 = n - (i + 1) := by omega
    rw [h1, Nat.cast_sub hi_le]; push_cast; ring
  rw [← Complex.ofReal_natCast, hsub]
  push_cast; ring

/-- Combined statement of the four exponentially tempered nabla Laplace transform formulas on
`α ∈ (n - 1, n)` (`1 ≤ n`). -/
theorem nablaLaplace_exp_operators {n : ℕ} (hn : 1 ≤ n) {a α lam r : ℝ}
    (hα : α ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ)) (hr : 0 < r) {x : ℝ → ℝ}
    (hconv : ∀ z : ℂ, ‖z - 1‖ < r → nablaLaplaceSummable a x z) (hlam : lam ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ < min r |1 - lam|) :
    (nablaLaplace a (expNablaDiff a n lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ n) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ i *
                (expNablaDiff a (n - i - 1) lam x a : ℂ)) ∧
      (nablaLaplace a (expNablaDiff a n lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ n) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (n - i - 1) *
                (expNablaDiff a i lam x a : ℂ)) ∧
      (nablaLaplace a (expRLNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              ((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ i *
                (expRLNabla a (α - (i : ℝ) - 1) lam x a : ℂ)) ∧
      (nablaLaplace a (expCaputoNabla a α lam x) s =
        (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ (α : ℂ)) * nablaLaplace a x s -
          (1 / (1 - (lam : ℂ))) *
            ∑ i ∈ Finset.range n,
              (((s - (lam : ℂ)) / (1 - (lam : ℂ))) ^ ((α - (i : ℝ) - 1 : ℝ) : ℂ)) *
                (expNablaDiff a i lam x a : ℂ)) :=
  ⟨(nablaLaplace_expNablaDiff_rev n hconv hlam hs).2,
    (nablaLaplace_expNablaDiff n hconv hlam hs).2,
    (nablaLaplace_expRLNabla hn hα hr hconv hlam hs).2,
    (nablaLaplace_expCaputoNabla hn hα hr hconv hlam hs).2⟩

/-! ### Eigenvalue solution for `temperedCaputoNabla` and Mittag-Leffler kernel bridge -/

private lemma analyticAt_resolvent_one_sub (α : ℝ) {μ : ℝ} (hμ : μ ≠ 1) :
    AnalyticAt ℂ
      (fun w : ℂ ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) / ((1 - w) ^ (α : ℂ) - (μ : ℂ))) 0 := by
  have h1w : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) 0 := analyticAt_const.sub analyticAt_id
  have hslit : (1 : ℂ) - (0 : ℂ) ∈ Complex.slitPlane := by simp
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ)) 0 :=
    h1w.cpow analyticAt_const hslit
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (α : ℂ) - (μ : ℂ)) 0 :=
    (h1w.cpow analyticAt_const hslit).sub analyticAt_const
  have hden0 : (1 - (0 : ℂ)) ^ (α : ℂ) - (μ : ℂ) ≠ 0 := by
    rw [sub_zero, Complex.one_cpow]
    exact one_sub_ofReal_ne_zero hμ
  have hdiv : (fun w : ℂ ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) / ((1 - w) ^ (α : ℂ) - (μ : ℂ))) =
      fun w : ℂ ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) * ((1 - w) ^ (α : ℂ) - (μ : ℂ))⁻¹ := by
    ext w; rw [div_eq_mul_inv]
  rw [hdiv]
  exact hnum.mul (hden.inv hden0)

private lemma resolvent_taylor_coeff_im_eq_zero (α : ℝ) {μ : ℝ} (hμ : μ ≠ 1) (m : ℕ) :
    (iteratedDeriv m
        (fun w : ℂ ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) / ((1 - w) ^ (α : ℂ) - (μ : ℂ))) 0 /
      (m.factorial : ℂ)).im = 0 := by
  let G : ℂ → ℂ := fun w ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) / ((1 - w) ^ (α : ℂ) - (μ : ℂ))
  let d : ℕ → ℂ := fun n ↦ iteratedDeriv n G 0 / (n.factorial : ℂ)
  obtain ⟨R, hR⟩ := (analyticAt_resolvent_one_sub α hμ).hasFPowerSeriesAt
  have hR' : HasFPowerSeriesOnBall G
      ((FormalMultilinearSeries.ofScalars ℂ d).restrictScalars ℝ)
      (Complex.ofRealCLM 0) R := by
    simpa [G, d] using hR.restrictScalars (𝕜 := ℝ)
  have him_ps :=
    (Complex.imCLM.comp_hasFPowerSeriesOnBall hR'.compContinuousLinearMap).hasFPowerSeriesAt
  have hev : (Complex.imCLM ∘ G ∘ Complex.ofRealCLM) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht_nonneg : 0 ≤ 1 - t := by linarith [show t < 1 from ht]
    have h1t : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    have hreal : G (t : ℂ) =
        ((((1 - t) ^ (α - 1) / ((1 - t) ^ α - μ)) : ℝ) : ℂ) := by
      dsimp only [G]
      rw [h1t, ← Complex.ofReal_cpow ht_nonneg, ← Complex.ofReal_cpow ht_nonneg,
        ← Complex.ofReal_sub, ← Complex.ofReal_div]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, Pi.zero_apply,
      hreal, Complex.ofReal_im]
  have hzero := him_ps.eq_zero_of_eventually hev
  have hm := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p m (fun _ : Fin m ↦ (1 : ℝ)))
    hzero
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    FormalMultilinearSeries.compContinuousLinearMap_apply,
    FormalMultilinearSeries.restrictScalars, ContinuousMultilinearMap.coe_restrictScalars,
    Complex.imCLM_apply, FormalMultilinearSeries.zero_apply, zero_apply] at hm
  simpa [G, d, Function.comp_def, FormalMultilinearSeries.ofScalars_apply_eq] using hm

private lemma nablaCaputoDiff_eigenvalue_kernel {a α μ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ ≠ 1) :
    let u : ℝ → ℝ := fun k ↦ if k = a then 1 else nablaLaplaceKernel α 1 μ k a
    ∀ k ∈ discreteRay (a + 1), nablaCaputoDiff a α u k = μ * u k := by
  intro u
  let G : ℂ → ℂ := fun w ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) / ((1 - w) ^ (α : ℂ) - (μ : ℂ))
  let d : ℕ → ℂ := fun m ↦ iteratedDeriv m G 0 / (m.factorial : ℂ)
  obtain ⟨R, hR⟩ := (analyticAt_resolvent_one_sub α hμ).hasFPowerSeriesAt
  obtain ⟨r₀, -, hr₀_pos_enn, hr₀_lt⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (lt_min hR.r_pos zero_lt_one)
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos_enn
  have hr₀_R : ENNReal.ofReal r₀ < R := hr₀_lt.trans_le (min_le_left _ _)
  have hr₀_1 : r₀ < 1 := by
    have h := hr₀_lt.trans_le (min_le_right _ _)
    rw [← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h
  have hu_coeff : ∀ m : ℕ, ((u (a + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = d m := by
    intro m
    have hne : a + ((m + 1 : ℕ) : ℝ) ≠ a := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hle : a + 1 ≤ a + ((m + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast; linarith
    have hsub : a + ((m + 1 : ℕ) : ℝ) - (a + 1) = (m : ℝ) := by push_cast; ring
    dsimp only [u]
    simp only [hne, ↓reduceIte]
    rw [nablaLaplaceKernel_def, invNablaLaplace_def]
    simp only [hle, ↓reduceIte, hsub, Nat.floor_natCast]
    have him0 : (d m).im = 0 := resolvent_taylor_coeff_im_eq_zero α hμ m
    have h := Complex.re_add_im (d m)
    rw [him0, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h
  have hu_lap : ∀ s : ℂ, ‖s - 1‖ < r₀ →
      nablaLaplaceSummable a u s ∧
        nablaLaplace a u s = s ^ ((α - 1 : ℝ) : ℂ) / (s ^ (α : ℂ) - (μ : ℂ)) := by
    intro s hs
    have hmem : 1 - s ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      have hlt : ENNReal.ofReal ‖1 - s‖ < ENNReal.ofReal r₀ := by
        rw [norm_sub_rev]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hs
      refine (lt_of_le_of_lt ?_ hlt).trans hr₀_R
      simp [eNorm_eq_nnNorm]
    have hsum := hR.hasSum hmem
    rw [zero_add] at hsum
    have hGs : G (1 - s) = s ^ ((α - 1 : ℝ) : ℂ) / (s ^ (α : ℂ) - (μ : ℂ)) := by
      have h1s : 1 - (1 - s) = s := by ring
      dsimp only [G]; rw [h1s]
    have hsum' : HasSum
        (fun m : ℕ ↦ (1 - s) ^ m * ((u (a + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
        (s ^ ((α - 1 : ℝ) : ℂ) / (s ^ (α : ℂ) - (μ : ℂ))) := by
      rw [← hGs]
      refine hsum.congr_fun fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hu_coeff m, mul_comm]
    exact ⟨(nablaLaplaceSummable_iff _ _ _).mpr hsum'.summable, by
      rw [nablaLaplace_def]; exact hsum'.tsum_eq⟩
  have hden_cont : ContinuousAt (fun s : ℂ ↦ s ^ (α : ℂ) - (μ : ℂ)) 1 :=
    ((analyticAt_id.cpow analyticAt_const Complex.one_mem_slitPlane).sub
      analyticAt_const).continuousAt
  have hden_1 : (1 : ℂ) ^ (α : ℂ) - (μ : ℂ) ≠ 0 := by
    rw [Complex.one_cpow]; exact one_sub_ofReal_ne_zero hμ
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.mem_nhds_iff.mp (hden_cont.eventually_ne hden_1)
  let ρ : ℝ := min r₀ r₁
  have hρ_pos : 0 < ρ := lt_min hr₀_pos hr₁_pos
  have hα' : α ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by simpa using hα
  have hcap_eq_exp : ∀ k : ℝ, nablaCaputoDiff a α u k = expCaputoNabla a α 0 u k := by
    intro k
    rw [expCaputoNabla_def, temperedCaputoNabla_def]
    have hw0 : (fun m : ℝ ↦ expWeight a 0 m * u m) = u := by ext m; simp [expWeight_def]
    rw [hw0]; simp [expWeight_def]
  have hcap_conv : ∀ z : ℂ, ‖z - 1‖ < ρ → nablaLaplaceSummable a (nablaCaputoDiff a α u) z := by
    intro z hz
    have hz0 : ‖z - 1‖ < r₀ := hz.trans_le (min_le_left _ _)
    have hz_min : ‖z - 1‖ < min r₀ |1 - (0 : ℝ)| :=
      lt_min hz0 (by simpa using hz0.trans hr₀_1)
    have h := (nablaLaplace_expCaputoNabla (le_refl 1) hα' hr₀_pos
      (fun w hw ↦ (hu_lap w hw).1) (by norm_num : (0 : ℝ) ≠ 1) hz_min).1
    exact (nablaLaplaceSummable_congr (fun k _ ↦ hcap_eq_exp k) z).mpr h
  have hmul_conv : ∀ z : ℂ, ‖z - 1‖ < ρ → nablaLaplaceSummable a (fun k ↦ μ * u k) z :=
    fun z hz ↦ nablaLaplaceSummable_const_mul μ (hu_lap z (hz.trans_le (min_le_left _ _))).1
  refine fun k hk ↦ eq_of_nablaLaplace_eq_on_ball hρ_pos hcap_conv hmul_conv (fun s hs ↦ ?_) hk
  have hs0 : ‖s - 1‖ < r₀ := hs.trans_le (min_le_left _ _)
  have hs1 : ‖s - 1‖ < r₁ := hs.trans_le (min_le_right _ _)
  have hs_min : ‖s - 1‖ < min r₀ |1 - (0 : ℝ)| := lt_min hs0 (by simpa using hs0.trans hr₀_1)
  have hcap_s := (nablaLaplace_expCaputoNabla (le_refl 1) hα' hr₀_pos
    (fun w hw ↦ (hu_lap w hw).1) (by norm_num : (0 : ℝ) ≠ 1) hs_min).2
  rw [nablaLaplace_congr (fun t _ ↦ hcap_eq_exp t) s, hcap_s, nablaLaplace_const_mul,
    (hu_lap s hs0).2]
  have hua : expNablaDiff a 0 0 u a = 1 := by
    simp [expNablaDiff_def, temperedNablaDiff_def, expWeight_def, u]
  rw [Finset.sum_range_one, hua]
  simp only [Complex.ofReal_zero, sub_zero, div_one, Nat.cast_zero, Complex.ofReal_one, mul_one]
  have hden_s : s ^ (α : ℂ) - (μ : ℂ) ≠ 0 :=
    hr₁_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hs1)
  field_simp [hden_s]; ring

private lemma nablaCaputoDiff_eigenvalue_unique {a α μ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ ≠ 1) {z₁ z₂ : ℝ → ℝ} (hza : z₁ a = z₂ a)
    (hz₁ : ∀ k ∈ discreteRay (a + 1), nablaCaputoDiff a α z₁ k = μ * z₁ k)
    (hz₂ : ∀ k ∈ discreteRay (a + 1), nablaCaputoDiff a α z₂ k = μ * z₂ k) :
    ∀ k ∈ discreteRay (a + 1), z₁ k = z₂ k := by
  let v : ℝ → ℝ := fun k ↦ z₁ k - z₂ k
  have hva : v a = 0 := sub_eq_zero.mpr hza
  have hv_eq : ∀ k ∈ discreteRay (a + 1), nablaCaputoDiff a α v k = μ * v k := by
    intro k hk
    have hv_def : v = fun t ↦ z₁ t + (-1 : ℝ) * z₂ t := by ext t; dsimp [v]; ring
    rw [hv_def, nablaCaputoDiff_add, nablaCaputoDiff_smul, hz₁ k hk, hz₂ k hk]
    dsimp [v]; ring
  have hα' : α ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by simpa using hα
  have hv_zero : ∀ m : ℕ, v (a + 1 + (m : ℝ)) = 0 := by
    intro m
    refine Nat.strong_induction_on m fun m ih ↦ ?_
    have hk : a + 1 + (m : ℝ) ∈ discreteRay (a + 1) := ⟨m, rfl⟩
    have hk_grid : a + 1 + (m : ℝ) ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
    have hcap := hv_eq (a + 1 + (m : ℝ)) hk
    rw [nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff (le_refl 1) hα' hk_grid,
      Function.iterate_one, grunwaldNabla_add_one_add_natCast, Finset.sum_range_succ'] at hcap
    have hpred : ∀ r : ℕ, r ≤ m → v (a + (r : ℝ)) = 0 := by
      intro r hr
      cases r with
      | zero => simpa using hva
      | succ r' =>
        have hidx : a + ((r' + 1 : ℕ) : ℝ) = a + 1 + (r' : ℝ) := by push_cast; ring
        rw [hidx]; exact ih r' (by omega)
    have htail :
        (∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (j + 1) * Ring.choose (α - (1 : ℕ)) (j + 1) *
            backwardDiff (1 : ℝ) v (a + 1 + (m : ℝ) - ((j + 1 : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
      have hm1 : j ≤ m := by omega
      have h1 : a + 1 + (m : ℝ) - ((j + 1 : ℕ) : ℝ) = a + ((m - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm1]; push_cast; ring
      have h2 : a + ((m - j : ℕ) : ℝ) - 1 = a + ((m - (j + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_sub hj']; push_cast; ring
      rw [backwardDiff_apply, h1, h2, hpred (m - j) (by omega),
        hpred (m - (j + 1)) (by omega), sub_self, mul_zero]
    have h0 :
        (-1 : ℝ) ^ 0 * Ring.choose (α - (1 : ℕ)) 0 *
          backwardDiff (1 : ℝ) v (a + 1 + (m : ℝ) - ((0 : ℕ) : ℝ)) =
          v (a + 1 + (m : ℝ)) := by
      simp only [pow_zero, Ring.choose_zero_right, one_mul, Nat.cast_zero, sub_zero,
        backwardDiff_apply]
      have hm0 : a + 1 + (m : ℝ) - 1 = a + (m : ℝ) := by ring
      rw [hm0, hpred m (le_refl m), sub_zero]
    rw [htail, h0, zero_add] at hcap
    have hmul : (1 - μ) * v (a + 1 + (m : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hμ.symm)
  intro k hk
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  exact sub_eq_zero.mp (hv_zero m)

/-- Closed-form solution of the `w`-tempered Caputo fractional eigenvalue problem on
`α ∈ (0, 1)` when `μ ≠ 1` and `w` is nonvanishing on `discreteRay a`. -/
theorem temperedCaputoNabla_eigenvalue_solution {a α μ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ ≠ 1) {w x : ℝ → ℝ} (hw : ∀ k ∈ discreteRay a, w k ≠ 0)
    (heq : ∀ k ∈ discreteRay (a + 1), temperedCaputoNabla a α w x k = μ * x k)
    {k : ℝ} (hk : k ∈ discreteRay (a + 1)) :
    x k = (w a / w k) * nablaLaplaceKernel α 1 μ k a * x a := by
  let u : ℝ → ℝ := fun t ↦ if t = a then 1 else nablaLaplaceKernel α 1 μ t a
  have hu := nablaCaputoDiff_eigenvalue_kernel (a := a) hα hμ
  let z₁ : ℝ → ℝ := fun t ↦ w t * x t
  let z₂ : ℝ → ℝ := fun t ↦ (w a * x a) * u t
  have hza : z₁ a = z₂ a := by simp [z₁, z₂, u]
  have hz₁ : ∀ t ∈ discreteRay (a + 1), nablaCaputoDiff a α z₁ t = μ * z₁ t := by
    intro t ht
    have hwt : w t ≠ 0 := hw t (discreteRay_add_one_subset a ht)
    have htc := heq t ht
    rw [temperedCaputoNabla_def] at htc
    calc
      nablaCaputoDiff a α z₁ t = w t * ((w t)⁻¹ * nablaCaputoDiff a α z₁ t) := by
        rw [mul_inv_cancel_left₀ hwt]
      _ = w t * (μ * x t) := by rw [htc]
      _ = μ * z₁ t := by dsimp [z₁]; ring
  have hz₂ : ∀ t ∈ discreteRay (a + 1), nablaCaputoDiff a α z₂ t = μ * z₂ t := by
    intro t ht; dsimp only [z₂]; rw [nablaCaputoDiff_smul, hu t ht]; ring
  have huniq := nablaCaputoDiff_eigenvalue_unique hα hμ hza hz₁ hz₂ k hk
  have hwk : w k ≠ 0 := hw k (discreteRay_add_one_subset a hk)
  have hk_ne_a : k ≠ a := by linarith [le_of_mem_discreteRay hk]
  have huk : u k = nablaLaplaceKernel α 1 μ k a := by simp [u, hk_ne_a]
  dsimp only [z₁, z₂] at huniq
  rw [huk] at huniq
  calc
    x k = (w k)⁻¹ * (w k * x k) := by rw [inv_mul_cancel_left₀ hwk]
    _ = (w k)⁻¹ * (w a * x a * nablaLaplaceKernel α 1 μ k a) := by rw [huniq]
    _ = (w a / w k) * nablaLaplaceKernel α 1 μ k a * x a := by rw [div_eq_mul_inv]; ring

/-- Unit-base specialization of `temperedCaputoNabla_eigenvalue_solution` when `w a = 1`. -/
theorem temperedCaputoNabla_eigenvalue_solution_unit_base {a α μ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : μ ≠ 1) {w x : ℝ → ℝ}
    (hw : ∀ k ∈ discreteRay a, w k ≠ 0) (hwa : w a = 1)
    (heq : ∀ k ∈ discreteRay (a + 1), temperedCaputoNabla a α w x k = μ * x k)
    {k : ℝ} (hk : k ∈ discreteRay (a + 1)) :
    x k = (w k)⁻¹ * nablaLaplaceKernel α 1 μ k a * x a := by
  rw [temperedCaputoNabla_eigenvalue_solution hα hμ hw heq hk, hwa, one_div]

private lemma multichoose_nonneg_of_pos {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    0 ≤ Ring.multichoose γ m := by
  have hp : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval γ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
      exact mul_nonneg ih (by positivity)
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hp_m := hp m
  rw [← hm] at hp_m
  exact nonneg_of_mul_nonneg_right hp_m hfac

private lemma hasSum_multichoose_real_pow {γ ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun m : ℕ ↦ Ring.multichoose γ m * ρ ^ m) ((1 - ρ) ^ (-γ)) := by
  have h1ρ_lt : ‖1 - (1 - (ρ : ℂ))‖ < 1 := by
    have hsub : 1 - (1 - (ρ : ℂ)) = (ρ : ℂ) := by ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact hρ1
  have hc := (hasSum_binomial_one_sub (-γ) h1ρ_lt).2
  have h1ρ_nonneg : 0 ≤ 1 - ρ := by linarith
  have hcast_pow : ((1 - (ρ : ℂ)) ^ ((-γ : ℝ) : ℂ)).re = (1 - ρ) ^ (-γ) := by
    have hsub : (1 : ℂ) - (ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← Complex.ofReal_cpow h1ρ_nonneg, Complex.ofReal_re]
  rw [← hcast_pow]
  refine (Complex.reCLM.hasSum hc).congr_fun fun m ↦ ?_
  have h1 : 1 - (1 - (ρ : ℂ)) = (ρ : ℂ) := by ring
  have hmc : (-1 : ℝ) ^ m * Ring.choose (-γ) m = Ring.multichoose γ m := by
    simpa using neg_one_pow_mul_choose_eq_multichoose (-γ) m
  have hterm : ((-1 : ℂ) ^ m * Ring.choose ((-γ : ℝ) : ℂ) m) * (ρ : ℂ) ^ m =
      ((Ring.multichoose γ m * ρ ^ m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_choose, Complex.ofReal_mul, ← hmc]
    push_cast; ring
  rw [Complex.reCLM_apply, h1, hterm, Complex.ofReal_re]

/-- Identification of the inverse-Laplace Mittag-Leffler kernel `nablaLaplaceKernel α 1 μ k a`
with the convergent discrete nabla Mittag-Leffler series `Real.discreteNablaMLOne α μ (k - a)` for
`0 < α`, `|μ| < 1`, and `k ∈ discreteRay (a + 1)`. -/
theorem nablaLaplaceKernel_eq_discreteNablaMLOne {a α μ k : ℝ} (hα : 0 < α) (hμ : |μ| < 1)
    (hk : k ∈ discreteRay (a + 1)) :
    nablaLaplaceKernel α 1 μ k a = Real.discreteNablaMLOne α μ (k - a) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ |μ| * (1 - t) ^ (-α)) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := continuousAt_const.sub continuousAt_id
    exact continuousAt_const.mul (h1.rpow continuousAt_const (Or.inl (by norm_num)))
  have hval0 : |μ| * (1 - (0 : ℝ)) ^ (-α) < 1 := by simpa using hμ
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.mem_nhds_iff.mp (hcont.eventually_lt_const hval0)
  let r₀ : ℝ := min (1 / 2) r₁
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) hr₁_pos
  let f : ℝ → ℝ := fun t ↦ Real.discreteNablaMLOne α μ (t - a)
  have hf_lap : ∀ s : ℂ, ‖s - 1‖ < r₀ →
      nablaLaplaceSummable a f s ∧
        nablaLaplace a f s = s ^ ((α - 1 : ℝ) : ℂ) / (s ^ (α : ℂ) - (μ : ℂ)) := by
    intro s hs
    let ρ : ℝ := ‖1 - s‖
    have hρ_eq : ρ = ‖s - 1‖ := norm_sub_rev 1 s
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hρ1 : ρ < 1 := by linarith [hs.trans_le (min_le_left _ _), hρ_eq]
    have hρ_r1 : ρ < r₁ := by linarith [hs.trans_le (min_le_right _ _), hρ_eq]
    have hq_lt1 : |μ| * (1 - ρ) ^ (-α) < 1 := by
      apply hr₁_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ0]
      exact hρ_r1
    let T : ℕ → ℕ → ℂ := fun m j ↦
      (1 - s) ^ m * ((μ ^ j * Ring.multichoose (α * (j : ℝ) + 1) m : ℝ) : ℂ)
    have hT_norm : ∀ m j : ℕ,
        ‖T m j‖ = |μ| ^ j * (Ring.multichoose (α * (j : ℝ) + 1) m * ρ ^ m) := by
      intro m j
      dsimp only [T, ρ]
      have hnn := multichoose_nonneg_of_pos (by positivity : 0 < α * (j : ℝ) + 1) m
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg hnn]
      ring
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    have hprod_norm : Summable fun mj : ℕ × ℕ ↦ ‖T mj.2 mj.1‖ := by
      rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
      refine ⟨fun j ↦ ?_, ?_⟩
      · exact ((hasSum_multichoose_real_pow (γ := α * (j : ℝ) + 1) hρ0 hρ1).mul_left
          (|μ| ^ j)).summable.congr fun m ↦ (hT_norm m j).symm
      · have hrow : ∀ j : ℕ, (∑' m : ℕ, ‖T m j‖) =
            (1 - ρ)⁻¹ * (|μ| * (1 - ρ) ^ (-α)) ^ j := by
          intro j
          have hs_row := (hasSum_multichoose_real_pow (γ := α * (j : ℝ) + 1) hρ0 hρ1).mul_left
            (|μ| ^ j)
          rw [(hs_row.congr_fun fun m ↦ hT_norm m j).tsum_eq]
          have hexp : -(α * (j : ℝ) + 1) = (-α) * (j : ℝ) + (-1 : ℝ) := by ring
          rw [hexp, Real.rpow_add h1ρ_pos, Real.rpow_neg_one, Real.rpow_mul h1ρ_pos.le,
            Real.rpow_natCast, mul_pow]; ring
        exact ((summable_geometric_of_lt_one (by positivity) hq_lt1).mul_left
          (1 - ρ)⁻¹).congr fun j ↦ (hrow j).symm
    have hprod_swap : Summable (Function.uncurry T) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_norm.of_norm
    have hfm_eq : ∀ m : ℕ,
        (1 - s) ^ m * ((f (a + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = ∑' j : ℕ, T m j := by
      intro m
      have harg : a + ((m + 1 : ℕ) : ℝ) - a = (m : ℝ) + 1 := by push_cast; ring
      have hml := Real.summable_discreteNablaML_term hα.le zero_lt_one hμ m
      have hterm_j : ∀ j : ℕ,
          μ ^ j * Ring.multichoose (α * (j : ℝ) + 1) m =
            μ ^ j * Real.risingPow ((m : ℝ) + 1) (α * (j : ℝ) + 1 - 1) /
              Real.Gamma (α * (j : ℝ) + 1) := by
        intro j
        have hpos : 0 < α * (j : ℝ) + 1 := by positivity
        rw [mul_div_assoc,
          Real.risingPow_natCast_sub_one_div_Gamma (Real.Gamma_pos_of_pos hpos).ne' m]
      have hsum_real : HasSum (fun j : ℕ ↦ μ ^ j * Ring.multichoose (α * (j : ℝ) + 1) m)
          (f (a + ((m + 1 : ℕ) : ℝ))) := by
        dsimp only [f]
        rw [harg, Real.discreteNablaMLOne_def, Real.discreteNablaML_def]
        exact hml.hasSum.congr_fun hterm_j
      exact ((Complex.ofRealCLM.hasSum hsum_real).mul_left ((1 - s) ^ m)).tsum_eq.symm
    have hf_sum : nablaLaplaceSummable a f s := by
      rw [nablaLaplaceSummable_iff]
      exact hprod_swap.prod.congr fun m ↦ (hfm_eq m).symm
    refine ⟨hf_sum, ?_⟩
    rw [nablaLaplace_def, tsum_congr hfm_eq, ← Summable.tsum_comm (f := T) hprod_swap]
    have hs_ne : s ≠ 0 := by
      intro hs0; dsimp only [ρ] at hρ1; rw [hs0, sub_zero, norm_one] at hρ1; exact lt_irrefl 1 hρ1
    have hcol : ∀ j : ℕ,
        (∑' m : ℕ, T m j) = s ^ (-1 : ℂ) * ((μ : ℂ) * s ^ (-(α : ℂ))) ^ j := by
      intro j
      have hbin := (hasSum_binomial_one_sub (-(α * (j : ℝ) + 1)) hρ1).2.mul_left ((μ : ℂ) ^ j)
      have hbin' : HasSum (fun m : ℕ ↦ T m j)
          ((μ : ℂ) ^ j * s ^ ((-(α * (j : ℝ) + 1) : ℝ) : ℂ)) := by
        refine hbin.congr_fun fun m ↦ ?_
        dsimp only [T]
        have hmc : (-1 : ℝ) ^ m * Ring.choose (-(α * (j : ℝ) + 1)) m =
            Ring.multichoose (α * (j : ℝ) + 1) m := by
          simpa using neg_one_pow_mul_choose_eq_multichoose (-(α * (j : ℝ) + 1)) m
        rw [Complex.ofReal_mul, ← hmc, ← Complex.ofReal_choose]; push_cast; ring
      rw [hbin'.tsum_eq]
      have hexp : ((-(α * (j : ℝ) + 1) : ℝ) : ℂ) = (-1 : ℂ) + (j : ℂ) * (-(α : ℂ)) := by
        push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hs_ne, Complex.cpow_nat_mul, mul_pow]; ring
    have hq_c : ‖(μ : ℂ) * s ^ (-(α : ℂ))‖ < 1 := by
      have hbin_α := (hasSum_binomial_one_sub (-α) hρ1).2
      have hmaj := hasSum_multichoose_real_pow (γ := α) hρ0 hρ1
      have hs_le : ‖s ^ (-(α : ℂ))‖ ≤ (1 - ρ) ^ (-α) := by
        have hcast : (-(α : ℂ)) = ((-α : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, ← hbin_α.tsum_eq, ← hmaj.tsum_eq]
        refine (norm_tsum_le_tsum_norm (hasSum_binomial_one_sub (-α) hρ1).1).trans ?_
        refine le_of_eq (tsum_congr fun m ↦ ?_)
        have hmc : (-1 : ℝ) ^ m * Ring.choose (-α) m = Ring.multichoose α m := by
          simpa using neg_one_pow_mul_choose_eq_multichoose (-α) m
        have hnn := multichoose_nonneg_of_pos hα m
        have hterm_eq : ((-1 : ℂ) ^ m * Ring.choose ((-α : ℝ) : ℂ) m) * (1 - s) ^ m =
            ((Ring.multichoose α m : ℝ) : ℂ) * (1 - s) ^ m := by
          rw [← Complex.ofReal_choose, ← hmc]; push_cast; ring
        rw [hterm_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hs_le (abs_nonneg μ)).trans_lt hq_lt1
    rw [tsum_congr hcol, tsum_mul_left, tsum_geometric_of_norm_lt_one hq_c]
    have hmul_s : s ^ (α : ℂ) * s ^ (-1 : ℂ) = s ^ ((α - 1 : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hs_ne]; congr 1; push_cast; ring
    have hmul_inv : s ^ (α : ℂ) * s ^ (-(α : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hs_ne, add_neg_cancel, Complex.cpow_zero]
    have hden_ne : 1 - (μ : ℂ) * s ^ (-(α : ℂ)) ≠ 0 := by
      intro h0
      have h1 : (1 : ℂ) = (μ : ℂ) * s ^ (-(α : ℂ)) := sub_eq_zero.mp h0
      rw [← h1, norm_one] at hq_c
      exact lt_irrefl 1 hq_c
    have hden2_ne : s ^ (α : ℂ) - (μ : ℂ) ≠ 0 := by
      intro h0
      apply hden_ne
      rw [← sub_eq_zero.mp h0, hmul_inv, sub_self]
    field_simp [hden_ne, hden2_ne]
    calc
      s ^ (-1 : ℂ) * (s ^ (α : ℂ) - (μ : ℂ)) =
          (s ^ (α : ℂ) * s ^ (-1 : ℂ)) -
            (μ : ℂ) * s ^ (-(α : ℂ)) * (s ^ (α : ℂ) * s ^ (-1 : ℂ)) := by
              linear_combination (μ : ℂ) * s ^ (-1 : ℂ) * hmul_inv
      _ = (1 - (μ : ℂ) * s ^ (-(α : ℂ))) * s ^ ((α - 1 : ℝ) : ℂ) := by
            rw [hmul_s]; ring
  have hker_eq : nablaLaplaceKernel α 1 μ k a = invNablaLaplace (nablaLaplace a f) a k := by
    rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
    have hle : a + 1 ≤ a + 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [nablaLaplaceKernel_def, invNablaLaplace_def, invNablaLaplace_def]
    simp only [hle, ↓reduceIte]
    have hev : (fun w : ℂ ↦ (1 - w) ^ ((α - 1 : ℝ) : ℂ) / ((1 - w) ^ (α : ℂ) - (μ : ℂ))) =ᶠ[𝓝 0]
        fun w : ℂ ↦ nablaLaplace a f (1 - w) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_pos] with w hw
      have hw_norm : ‖(1 - w) - 1‖ < r₀ := by
        have hsub : 1 - w - 1 = -w := by ring
        rw [hsub, norm_neg]; simpa [Metric.mem_ball] using hw
      exact ((hf_lap (1 - w) hw_norm).2).symm
    rw [hev.iteratedDeriv_eq]
  rw [hker_eq]
  exact invNablaLaplace_nablaLaplace hr₀_pos (fun z hz ↦ (hf_lap z hz).1) hk

/-- Counterexample demonstrating that when `w a ≠ 1` (`w = 2`, `x = 1`, `a = 0`, `α = 1 / 2`,
`μ = 0 ≠ 1`), omitting the base-weight numerator `w a` produces `1 / 2 ≠ 1 = x 1`. -/
theorem errata_corollary3_1_missing_base_weight_counterexample :
    let a : ℝ := 0
    let α : ℝ := 1 / 2
    let μ : ℝ := 0
    let w : ℝ → ℝ := fun _ ↦ 2
    let x : ℝ → ℝ := fun _ ↦ 1
    α ∈ Set.Ioo (0 : ℝ) 1 ∧ μ ≠ 1 ∧ (∀ k : ℝ, w k ≠ 0) ∧
      (∀ k ∈ discreteRay (a + 1), temperedCaputoNabla a α w x k = μ * x k) ∧
      (1 : ℝ) ∈ discreteRay (a + 1) ∧
      x 1 ≠ (w 1)⁻¹ * nablaLaplaceKernel α 1 μ 1 a * x a := by
  refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, ?_, ⟨0, by norm_num⟩, ?_⟩
  · intro k _
    rw [temperedCaputoNabla_def, nablaCaputoDiff_def]
    dsimp only
    have hfl : Nat.floor (1 / 2 : ℝ) + 1 = 1 := by
      have h0 : Nat.floor (1 / 2 : ℝ) = 0 :=
        (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      omega
    rw [hfl, Function.iterate_one]
    have hbd : backwardDiff (1 : ℝ) (fun _ : ℝ ↦ (2 : ℝ) * 1) = fun _ ↦ 0 := by
      ext t; simp [backwardDiff_apply]
    rw [hbd, nablaFracSum_zero]
    norm_num
  · have hker : nablaLaplaceKernel (1 / 2) 1 0 1 0 = 1 := by
      have hk1 : (1 : ℝ) ∈ discreteRay ((0 : ℝ) + 1) := ⟨0, by norm_num⟩
      rw [nablaLaplaceKernel_eq_discreteNablaMLOne (by norm_num) (by norm_num) hk1, sub_zero,
        Real.discreteNablaMLOne_at_one (by norm_num) (by norm_num)]
      norm_num
    rw [hker]
    norm_num

end Papers.arxiv_2302_04674
