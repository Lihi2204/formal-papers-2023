module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2303_10290.Defs

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex Power-Series and Generating-Function Identities

Shared complex analytic generating-function lemmas, partition-index bijection, Pochhammer
evaluation identities, and ratio-test summability supporting the Comtet partition identity,
Gaussian moment generating functions, and gradient remainder bounds under standard Lean axioms.

## Main declarations

- `hasFPowerSeriesOnBall_ofScalars_mul`, `hasFPowerSeriesOnBall_exp_monomial`,
  `hasFPowerSeriesOnBall_fin_prod`: Cauchy product and exponential monomial power series on
  $\mathbb{C}$.
- `iteratedDeriv_ofScalars_zero`, `iteratedDeriv_pow_mul_eq_zero`,
  `one_sub_cpow_hasFPowerSeriesOnBall`, `exp_log_series_remainder_order`: coefficient extraction
  and Taylor vanishing order for $\exp(a\sum_{j=1}^k u^j / j)(1 - u)^a - 1$.
- `descPochhammer_smeval_eq_ascPochhammer`, `ascPochhammer_eval_ofReal`: bridges between
  descending/ascending Pochhammer polynomials over $\mathbb{Z}$, $\mathbb{R}$, and $\mathbb{C}$.
- `sum_piFinset_dvd_eq_partitionIndexSet`: bijection between divisibility-filtered compositions
  and `partitionIndexSet k`.
- `summable_pow_div_sqrt_factorial`: absolute summability of $q^{k+s} / \sqrt{(k+s)!}$.

## Source correspondence

- `main.tex` (`arXiv:2303.10290` v1), Appendix A.2 and Appendix A.3
  (supporting `\label{lem_ak_formula}`, and `\label{prop_termwise_diff}`).

## Formalization notes

None in this module.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2303_10290

/-- Cauchy product of two scalar formal power series on a complex ball around $0$. -/
theorem hasFPowerSeriesOnBall_ofScalars_mul {f g : ℂ → ℂ} {a b : ℕ → ℂ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ a) 0 r)
    (hg : HasFPowerSeriesOnBall g (.ofScalars ℂ b) 0 r) :
    HasFPowerSeriesOnBall (fun u ↦ f u * g u)
      (.ofScalars ℂ fun n ↦ ∑ l ∈ Finset.range (n + 1), a l * b (n - l)) 0 r := by
  have hsum {h : ℂ → ℂ} {x : ℕ → ℂ} (hx : HasFPowerSeriesOnBall h (.ofScalars ℂ x) 0 r)
      {u : ℂ} (hu : u ∈ Metric.eball (0 : ℂ) r) : Summable fun n ↦ ‖x n * u ^ n‖ := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      (FormalMultilinearSeries.ofScalars ℂ x).summable_norm_apply (lt_of_lt_of_le hu hx.r_le)
  have hp (u : ℂ) {n l : ℕ} (hl : l ∈ Finset.range (n + 1)) : u ^ l * u ^ (n - l) = u ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]
  refine ⟨?_, hf.r_pos, fun {u} hu ↦ ?_⟩
  · refine ENNReal.le_of_forall_pos_nnreal_lt fun r' _ hlt ↦ ?_
    let u : ℂ := (r' : ℝ)
    have hu_norm : ‖u‖ = (r' : ℝ) := by simp [u, abs_of_nonneg r'.coe_nonneg]
    have hu_ball : u ∈ Metric.eball (0 : ℂ) r := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, hu_norm, ENNReal.ofReal_coe_nnreal]
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((summable_norm_sum_mul_range_of_summable_norm (hsum hf hu_ball) (hsum hg hu_ball)).congr
        fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, ← hu_norm, ← norm_pow, ← norm_mul, Finset.sum_mul]
    refine congr_arg norm (Finset.sum_congr rfl fun l hl ↦ ?_)
    linear_combination a l * b (n - l) * hp u hl
  · have hfa := hf.hasSum hu
    have hgb := hg.hasSum hu
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hfa hgb ⊢
    have hprod := hasSum_sum_range_mul_of_summable_norm (hsum hf hu) (hsum hg hu)
    rw [hfa.tsum_eq, hgb.tsum_eq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← hp u hl]
    ring

/-- Power series expansion of $\exp(a u^m)$ around $0$ for $m \ge 1$. -/
theorem hasFPowerSeriesOnBall_exp_monomial (a : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    HasFPowerSeriesOnBall (fun u : ℂ ↦ Complex.exp (a * u ^ m))
      (.ofScalars ℂ fun n ↦ if m ∣ n then a ^ (n / m) / ((n / m).factorial : ℂ) else 0) 0 ⊤ := by
  set c : ℕ → ℂ := fun n ↦ if m ∣ n then a ^ (n / m) / ((n / m).factorial : ℂ) else 0
  have hinj : Function.Injective (fun r : ℕ ↦ m * r) := mul_right_injective₀ (by omega : m ≠ 0)
  have hndvd : ∀ n, n ∉ Set.range (fun r ↦ m * r) → c n = 0 := fun n hn ↦ by
    simp [c, show ¬ m ∣ n from fun ⟨r, hr⟩ ↦ hn ⟨r, hr.symm⟩]
  have hmem : ∀ z : ℂ, z ∈ Metric.eball (0 : ℂ) ⊤ := fun _ ↦
    Metric.mem_eball.mpr (by rw [edist_zero_right]; exact ENNReal.coe_lt_top)
  refine ⟨?_, by simp, fun {u} _ ↦ ?_⟩
  · refine ENNReal.le_of_forall_pos_nnreal_lt fun r' _ _ ↦
      FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hexp := (NormedSpace.expSeries ℂ ℂ).summable_norm_apply
      (NormedSpace.expSeries_radius_eq_top ℂ ℂ ▸ hmem ((‖a‖ : ℂ) * ((r' : ℝ) : ℂ) ^ m))
    simp only [NormedSpace.expSeries_apply_eq, smul_eq_mul] at hexp
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      (hinj.summable_iff fun n hn ↦ by simp [hndvd n hn]).mp
        (hexp.congr fun r ↦ by
          simp [c, dvd_mul_right, Nat.mul_div_right r (by omega : 0 < m), mul_pow, pow_mul]
          ring)
  · simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hexp := Complex.exp_eq_exp_ℂ.symm ▸
      (NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := ℂ)).hasSum (hmem (a * u ^ m))
    simp only [zero_add, NormedSpace.expSeries_apply_eq, smul_eq_mul] at hexp
    simpa [mul_comm] using (hinj.hasSum_iff fun n hn ↦ by simp [hndvd n hn]).mp
      (hexp.congr_fun fun r ↦ by
        simp only [Function.comp_apply, c, dvd_mul_right, ↓reduceIte,
          Nat.mul_div_right r (by omega : 0 < m), mul_pow, pow_mul]
        ring)

/-- Finite product of scalar formal power series on a complex ball around $0$. -/
theorem hasFPowerSeriesOnBall_fin_prod (k : ℕ)
    (f : Fin k → ℂ → ℂ) (c : Fin k → ℕ → ℂ) {r : ENNReal} (hr : 0 < r)
    (hf : ∀ j : Fin k, HasFPowerSeriesOnBall (f j) (.ofScalars ℂ (c j)) 0 r) :
    HasFPowerSeriesOnBall (fun u ↦ ∏ j : Fin k, f j u)
      (.ofScalars ℂ fun n ↦
        ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
          (fun m ↦ ∑ j : Fin k, m j = n), ∏ j : Fin k, c j (m j)) 0 r := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
    have hconst : (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        ∑ _ ∈ (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (n + 1)).filter
          (fun _ ↦ (0 : ℕ) = n), (1 : ℂ)) =
        FormalMultilinearSeries.ofScalars ℂ fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n
      cases n <;> simp [FormalMultilinearSeries.ofScalars]
    rw [hconst]
    refine ⟨ENNReal.le_of_forall_pos_nnreal_lt fun r' _ _ ↦
      FormalMultilinearSeries.le_radius_of_summable_norm _
        ((summable_of_ne_finset_zero (f := fun n : ℕ ↦
          ‖(if n = 0 then (1 : ℂ) else 0)‖ * (r' : ℝ) ^ n) (s := {0}) fun n hn ↦ by
          simp [Finset.mem_singleton.not.mp hn]).congr fun n ↦ by cases n <;> simp),
      hr, fun {u} _ ↦ ?_⟩
    rw [show (fun n : ℕ ↦ (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ if n = 0 then (1 : ℂ) else 0)) n (fun _ ↦ u)) =
      fun n ↦ if n = 0 then (1 : ℂ) else 0 from funext fun n ↦ by cases n <;> simp]
    exact hasSum_ite_eq 0 1
  | succ k ih =>
    have hmul := hasFPowerSeriesOnBall_ofScalars_mul (hf 0)
      (ih (fun j ↦ f j.succ) (fun j ↦ c j.succ) (fun j ↦ hf j.succ))
    rw [show (fun u ↦ ∏ j : Fin (k + 1), f j u) = fun u ↦ f 0 u * ∏ j : Fin k, f j.succ u from
      funext fun u ↦ Fin.prod_univ_succ _]
    suffices hseries :
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦
          ∑ l ∈ Finset.range (n + 1), c 0 l *
            ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n - l + 1)).filter
              (fun m ↦ ∑ j : Fin k, m j = n - l), ∏ j : Fin k, c j.succ (m j)) =
        FormalMultilinearSeries.ofScalars ℂ fun n ↦
          ∑ m ∈ (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (n + 1)).filter
            (fun m ↦ ∑ j : Fin (k + 1), m j = n), ∏ j : Fin (k + 1), c j (m j) by
      rwa [← hseries]
    congr 1
    ext n
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2) (fun m ↦ ⟨m 0, fun j ↦ m j.succ⟩)
      ?_ ?_ (fun p _ ↦ by ext <;> simp) (fun m _ ↦ by ext j; cases j using Fin.cases <;> simp)
      (fun p _ ↦ by rw [Fin.prod_univ_succ]; simp)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun j ↦ ?_, by rw [Fin.sum_univ_succ]; simp [hp.2.2]; omega⟩
      cases j using Fin.cases with
      | zero => simp [hp.1]
      | succ j =>
        have := hp.2.1 j
        simp only [Fin.cons_succ]
        omega
    · intro m hm
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_sigma] at hm ⊢
      have hsum_m : m 0 + ∑ j : Fin k, m j.succ = n := by simpa [Fin.sum_univ_succ] using hm.2
      refine ⟨hm.1 0, ⟨fun j ↦ ?_, by omega⟩⟩
      have := Finset.single_le_sum (f := fun i : Fin k ↦ m i.succ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega

/-- Taylor coefficient extraction from a scalar power series at $0$. -/
theorem iteratedDeriv_ofScalars_zero {c : ℕ → ℂ} {f : ℂ → ℂ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  rw [iteratedDeriv_eq_iteratedFDeriv, hf.iteratedFDeriv_eq_sum_of_completeSpace _]
  simp [smul_eq_mul, Fintype.card_perm, Fintype.card_fin]

/-- Vanishing of derivatives of order $< k$ for $u^k g(u)$ at $0$. -/
theorem iteratedDeriv_pow_mul_eq_zero {k : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    {i : ℕ} (hi : i < k) :
    iteratedDeriv i (fun u : ℂ ↦ u ^ k * g u) 0 = 0 := by
  have hpow : ContDiffAt ℂ ω (fun u : ℂ ↦ u ^ k) 0 := by fun_prop
  rw [iteratedDeriv_fun_mul (hpow.of_le le_top) hg.contDiffAt]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrk : r < k := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hr) hi
  rw [iteratedDeriv_fun_pow_zero]
  simp [Nat.ne_of_lt hrk]

/-- Binomial power series for $(1 - u)^a$ on the unit complex disk. -/
theorem one_sub_cpow_hasFPowerSeriesOnBall (a : ℂ) :
    HasFPowerSeriesOnBall (fun u : ℂ ↦ (1 - u) ^ a)
      ((binomialSeries ℂ a).compContinuousLinearMap (-1)) 0 1 := by
  have h1 := (by simpa using Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a) :
    HasFPowerSeriesOnBall (fun x : ℂ ↦ (1 + x) ^ a) (binomialSeries ℂ a)
      ((-1 : ℂ →L[ℂ] ℂ) 0) 1).compContinuousLinearMap (u := (-1 : ℂ →L[ℂ] ℂ))
  rw [show ((fun x : ℂ ↦ (1 + x) ^ a) ∘ ((-1 : ℂ →L[ℂ] ℂ) : ℂ → ℂ)) =
    fun u : ℂ ↦ (1 - u) ^ a from funext fun u ↦ by simp [sub_eq_add_neg]] at h1
  simpa using h1

/-- Derivatives of order $\le k$ at $0$ vanish for
$\exp\big(a \sum_{j=1}^k u^j / j\big)(1 - u)^a - 1$. -/
theorem exp_log_series_remainder_order (a : ℂ) {k : ℕ} :
    ∀ i < k + 1, iteratedDeriv i (fun u : ℂ ↦
      Complex.exp (a * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)) *
        (1 - u) ^ a - 1) 0 = 0 := by
  let S : ℂ → ℂ := fun u ↦ a * ∑ j : Fin k, u ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ)
  let h : ℂ → ℂ := fun u ↦ Complex.exp (S u) * (1 - u) ^ a
  let g : ℂ → ℂ := fun u ↦ h u - 1
  change ∀ i < k + 1, iteratedDeriv i g 0 = 0
  have hh_an : AnalyticAt ℂ h 0 := (AnalyticAt.cexp (by unfold S; fun_prop)).mul
    (one_sub_cpow_hasFPowerSeriesOnBall a).analyticAt
  have hg_an : AnalyticAt ℂ g 0 := hh_an.sub analyticAt_const
  have hderiv_eq : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv g u = u ^ k * (-a * h u / (1 - u)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hslit : 1 - u ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one (by simpa using hu : ‖-u‖ < 1)
    have h1u_ne : 1 - u ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hS_deriv : HasDerivAt S (a * ∑ j : Fin k, u ^ j.val) u := by
      have hsum : HasDerivAt (fun z : ℂ ↦ ∑ j : Fin k, z ^ (j.val + 1) / ((j.val + 1 : ℕ) : ℂ))
          (∑ j : Fin k, u ^ j.val) u := HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_pow (j.val + 1) u).div_const _).congr_deriv (by
          have hne : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hne])
      simpa [S] using hsum.const_mul a
    have hp_deriv : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ a) (-a * (1 - u) ^ a / (1 - u)) u := by
      refine ((by simpa using (hasDerivAt_id u).const_sub (1 : ℂ) :
        HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) u).cpow_const hslit (c := a)).congr_deriv ?_
      have hsplit : (1 - u) ^ a = (1 - u) ^ (a - 1) * (1 - u) := by
        conv_lhs =>
          rw [show a = (a - 1) + 1 by ring, Complex.cpow_add _ _ h1u_ne, Complex.cpow_one]
      rw [hsplit]
      field_simp [h1u_ne]
    dsimp only [g, h]
    have hgd := ((hS_deriv.cexp.mul hp_deriv).sub_const 1).deriv
    change deriv (fun u ↦ Complex.exp (S u) * (1 - u) ^ a - 1) u = _ at hgd
    have hgeom : (1 - u) * ∑ j : Fin k, u ^ j.val = 1 - u ^ k := by
      rw [Fin.sum_univ_eq_sum_range, mul_comm]
      exact geom_sum_mul_neg u k
    have hfactor :
        Complex.exp (S u) * (a * ∑ j : Fin k, u ^ j.val) * (1 - u) ^ a +
          Complex.exp (S u) * (-a * (1 - u) ^ a / (1 - u)) =
        a * Complex.exp (S u) * (1 - u) ^ a / (1 - u) *
          ((1 - u) * ∑ j : Fin k, u ^ j.val - 1) := by
      field_simp [h1u_ne]
      ring
    rw [hgd, hfactor, hgeom]
    ring
  have hQ_an : AnalyticAt ℂ (fun u : ℂ ↦ -a * h u / (1 - u)) 0 :=
    (analyticAt_const.mul hh_an).div (analyticAt_const.sub analyticAt_id) (by norm_num)
  have hev : deriv g =ᶠ[nhds 0] fun u : ℂ ↦ u ^ k * (-a * h u / (1 - u)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) hderiv_eq
  have hord_deriv : (k : ℕ∞) ≤ analyticOrderAt (deriv g) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg_an.deriv]
    exact fun i hi ↦ by
      rw [hev.iteratedDeriv_eq]
      exact iteratedDeriv_pow_mul_eq_zero hQ_an hi
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg_an).mp
    ((analyticOrderAt_deriv_ge_iff hg_an (by simp [g, h, S])).mp hord_deriv)

/-- Bridge between `descPochhammer ℤ n` evaluated at $a + n - 1$ and `ascPochhammer ℂ n` at $a$. -/
theorem descPochhammer_smeval_eq_ascPochhammer (a : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval (a + n - 1) = (ascPochhammer ℂ n).eval a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
    rw [show a + ↑(n + 1) - 1 - ↑n = a by push_cast; ring,
      show a + ↑(n + 1) - 1 = (a + 1) + ↑n - 1 by push_cast; ring, ih (a + 1), mul_comm]

/-- Compatibility of `ascPochhammer` evaluation with the coercion
$\mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem ascPochhammer_eval_ofReal (x : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

/-- Bijection between divisibility-filtered integer compositions of $k$ and
`partitionIndexSet k`. -/
theorem sum_piFinset_dvd_eq_partitionIndexSet {β : Type*} [AddCommMonoid β] (k : ℕ)
    (w : (Fin k → ℕ) → β) :
    ∑ m ∈ ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
      (fun m ↦ ∑ j : Fin k, m j = k)).filter (fun m ↦ ∀ j : Fin k, j.val + 1 ∣ m j), w m =
    ∑ idx ∈ partitionIndexSet k, w (fun j : Fin k ↦ (j.val + 1) * (idx j).val) := by
  let S_all := (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
    (fun m ↦ ∑ j : Fin k, m j = k)
  let S_dvd := S_all.filter (fun m ↦ ∀ j : Fin k, (j.val + 1) ∣ m j)
  let inv : (Fin k → ℕ) → Fin k → Fin (k + 1) := fun m j ↦
    if hm : m ∈ S_dvd then ⟨m j / (j.val + 1), by
      simp only [S_dvd, S_all, Finset.mem_filter, Fintype.mem_piFinset] at hm
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Finset.mem_range.mp (hm.1.1 j))⟩
    else ⟨0, Nat.zero_lt_succ k⟩
  have hinv_val : ∀ m ∈ S_dvd, ∀ j : Fin k, (inv m j).val = m j / (j.val + 1) := fun m hm j ↦ by
    dsimp only [inv]
    split_ifs
    rfl
  have hg_mem : ∀ idx ∈ partitionIndexSet k,
      (fun j : Fin k ↦ (j.val + 1) * (idx j).val) ∈ S_dvd := by
    intro idx hidx
    rw [mem_partitionIndexSet] at hidx
    simp only [S_dvd, S_all, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨fun j ↦ ?_, hidx⟩, fun j ↦ dvd_mul_right _ _⟩
    have := Finset.single_le_sum (f := fun i : Fin k ↦ (i.val + 1) * (idx i).val)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  refine Finset.sum_nbij' inv (fun idx j ↦ (j.val + 1) * (idx j).val) ?_ hg_mem
    (fun m hm ↦ funext fun j ↦ by
      rw [hinv_val m hm j]
      exact Nat.mul_div_cancel' ((Finset.mem_filter.mp hm).2 j))
    (fun idx hidx ↦ funext fun j ↦ Fin.ext (by
      rw [hinv_val _ (hg_mem idx hidx) j]
      exact Nat.mul_div_right _ (by omega)))
    (fun m hm ↦ by
      congr 1
      funext j
      rw [hinv_val m hm j]
      exact (Nat.mul_div_cancel' ((Finset.mem_filter.mp hm).2 j)).symm)
  intro m hm
  have hfn : (fun j : Fin k ↦ (j.val + 1) * (inv m j).val) =
      fun j : Fin k ↦ (j.val + 1) * (m j / (j.val + 1)) :=
    funext fun j ↦ by rw [hinv_val m hm j]
  rw [mem_partitionIndexSet, hfn]
  simp only [Finset.mem_filter] at hm
  exact (Finset.sum_congr rfl fun j _ ↦ Nat.mul_div_cancel' (hm.2 j)).trans hm.1.2

/-- Ratio-test summability of $q^{k+s} / \sqrt{(k+s)!}$ for any $q \in \mathbb{R}$ and
shift $s \in \mathbb{N}$. -/
theorem summable_pow_div_sqrt_factorial (q : ℝ) (s : ℕ) :
    Summable fun k : ℕ ↦ q ^ (k + s) / Real.sqrt ((k + s).factorial : ℝ) := by
  have hnorm : Summable fun k : ℕ ↦ ‖q ^ (k + s) / Real.sqrt ((k + s).factorial : ℝ)‖ := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * |q|) ^ 2)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hsqrt_pos : 0 < Real.sqrt ((k + s).factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hsqrt_succ_pos : 0 < Real.sqrt (((k + 1 + s).factorial : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hsqrt_succ :
        Real.sqrt (((k + 1 + s).factorial : ℕ) : ℝ) =
          Real.sqrt ((k + s + 1 : ℕ) : ℝ) * Real.sqrt ((k + s).factorial : ℝ) := by
      rw [show k + 1 + s = (k + s) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg _)]
    have hbig : 2 * |q| ≤ Real.sqrt ((k + s + 1 : ℕ) : ℝ) := by
      have h1 : (2 * |q|) ^ 2 ≤ ((k + s + 1 : ℕ) : ℝ) := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hks : (k : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        linarith
      calc
        2 * |q| = Real.sqrt ((2 * |q|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((k + s + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
    conv_lhs =>
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hsqrt_succ_pos,
        hsqrt_succ, show k + 1 + s = (k + s) + 1 by omega, pow_succ]
    conv_rhs =>
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hsqrt_pos]
    have hnn1 : 0 ≤ |q| ^ (k + s) * |q| /
        (Real.sqrt ((k + s + 1 : ℕ) : ℝ) * Real.sqrt ((k + s).factorial : ℝ)) := by positivity
    have hnn2 : 0 ≤ |q| ^ (k + s) / Real.sqrt ((k + s).factorial : ℝ) := by positivity
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have hstep_pos : 0 < Real.sqrt ((k + s + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [div_le_iff₀ (mul_pos hstep_pos hsqrt_pos)]
    have hcancel :
        (|q| ^ (k + s) / Real.sqrt ((k + s).factorial : ℝ)) *
          (Real.sqrt ((k + s + 1 : ℕ) : ℝ) * Real.sqrt ((k + s).factorial : ℝ)) =
        |q| ^ (k + s) * Real.sqrt ((k + s + 1 : ℕ) : ℝ) := by
      field_simp [hsqrt_pos.ne']
    rw [mul_assoc, hcancel]
    nlinarith [pow_nonneg (abs_nonneg q) (k + s)]
  exact hnorm.of_norm

end Papers.arxiv_2303_10290
