module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01190.GenFun
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Part (a) Analytic Estimates, Half-Angle Phase Bounds, and Stirling Ratio

This module formalizes the analytic bounds needed for the upper tail of twin subtree sizes
in Bóna–Costin–Pittel (`arXiv:2312.01190`, Section 2.1) under standard Lean axioms.

## Main declarations

* `jCutA`, `jCutA_def`: the logarithmic truncation index
  $J(k, \varepsilon) = \lfloor \varepsilon \log x_1(k) / \log \log x_1(k) \rfloor$.
* `prod_XTerm_ge_of_eventually`: super-polynomial product lower bound `\eqref{3.0315}` for
  $\prod_{j < J} X_j(k)$.
* `prod_besselBound_le_of_eventually`: Bessel-product upper bound `\eqref{3.032}` on
  $\prod_{j < k} \exp(2\sqrt{X_j(k)}) / \max(1, \alpha X_j(k)^{1/4})$.
* `phaseHalfCos`, `phaseHalfCos_eq_abs_cos_half`, `exists_quad_bound_phaseHalfCos`: the
  half-angle phase factor $\cos(\arg(e^{i\theta})/2) = |\cos(\theta/2)|$ and its quadratic
  upper bound `\eqref{star}`–`\eqref{3star}` on $[-\pi, \pi]^2$.
* `integral_exp_neg_mul_sq_box`: 2D Gaussian box integral bound `\eqref{4star}`.
* `stirling_combinatorial_ratio_le`: Stirling bound on the combinatorial ratio for
  $S_n(k) / n^{n-1}$.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`, Section 2.1:
  * `\eqref{3.031}`, `\eqref{3.0315}`: `jCutA`, `prod_XTerm_ge_of_eventually`.
  * `\eqref{3.032}`: `prod_besselBound_le_of_eventually`.
  * `\eqref{star}`–`\eqref{4star}` (repaired sharp half-angle form): `phaseHalfCos`,
    `exists_quad_bound_phaseHalfCos`, `integral_exp_neg_mul_sq_box`.
  * Display following `\eqref{4star}`: `stirling_combinatorial_ratio_le`.

## Formalization Notes

Equations `\eqref{star}`–`\eqref{4star}` in `main.tex` are stated with $\cos \xi_1$ and
$\cos(\xi_1 + \xi_2)$, omitting the half-angle factor from Lemma `\ref{lem1}`. Here they are
formalized using the exact half-angle phase factor `phaseHalfCos`.
-/

public section

namespace Papers.arxiv_2312_01190

open Filter Topology MeasureTheory
open scoped Nat

/-! ### Truncated product bounds `\eqref{3.031}`–`\eqref{3.032}` -/

/-- Logarithmic truncation index
$J(k, \varepsilon) = \lfloor \varepsilon \log x_1(k) / \log \log x_1(k) \rfloor$. -/
noncomputable def jCutA (k : ℕ) (ε : ℝ) : ℕ :=
  ⌊ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))⌋₊

/-- Definitional formula for `jCutA`. -/
theorem jCutA_def (k : ℕ) (ε : ℝ) :
    jCutA k ε = ⌊ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))⌋₊ := by rfl

/-- Evaluation of `jCutA` at `k = 0`. -/
@[simp]
theorem jCutA_zero (ε : ℝ) : jCutA 0 ε = 0 := by
  simp [jCutA_def]

/-- Evaluation of `jCutA` at `k = 1`. -/
@[simp]
theorem jCutA_one (ε : ℝ) : jCutA 1 ε = 0 := by
  simp [jCutA_def]

/-- Evaluation of `jCutA` at `ε = 0`. -/
@[simp]
theorem jCutA_zero_right (k : ℕ) : jCutA k 0 = 0 := by
  simp [jCutA_def]

/-- Floor upper bound for `jCutA` whenever the inner argument is nonnegative. -/
theorem jCutA_le {k : ℕ} {ε : ℝ}
    (hnn : 0 ≤ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) :
    (jCutA k ε : ℝ) ≤ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) := by
  rw [jCutA_def]
  exact Nat.floor_le hnn

private theorem x2Opt_ge_quarter {k : ℕ} (hk : 2 ≤ k) : (1 / 4 : ℝ) ≤ x2Opt k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hq : (1 / 2 : ℝ) ≤ ((k : ℝ) - 1) / k := by
    rw [le_div_iff₀ hk_pos]
    linarith
  rw [x2Opt_def]
  nlinarith

private theorem x1Opt_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * Real.exp (-2) ≤ x1Opt k ∧ x1Opt k ≤ (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have h0 : (0 : ℝ) ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) hk_pos.le
  have h1 : ((k : ℝ) - 1) / k ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
  have hexp_lo : Real.exp (-2) ≤ Real.exp (-2 * ((k : ℝ) - 1) / k) := by
    apply Real.exp_le_exp.mpr
    rw [show -2 * ((k : ℝ) - 1) / k = -2 * (((k : ℝ) - 1) / k) by ring]
    linarith
  have hexp_hi : Real.exp (-2 * ((k : ℝ) - 1) / k) ≤ 1 := by
    rw [Real.exp_le_one_iff, show -2 * ((k : ℝ) - 1) / k = -2 * (((k : ℝ) - 1) / k) by ring]
    linarith
  rw [x1Opt_def]
  constructor
  · exact mul_le_mul_of_nonneg_left hexp_lo (sq_nonneg _)
  · simpa using mul_le_mul_of_nonneg_left hexp_hi (sq_nonneg (k : ℝ))

private theorem XTerm_ge_div_pow {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    x1Opt k / ((j + 1 : ℝ) ^ (2 * j)) ≤ XTerm k j := by
  have hx1 : 0 ≤ x1Opt k := x1Opt_nonneg k
  have hx2 : (1 / 4 : ℝ) ≤ x2Opt k := x2Opt_ge_quarter hk
  have hx2_pow : (1 / 4 : ℝ) ^ j ≤ x2Opt k ^ j :=
    pow_le_pow_left₀ (by norm_num) hx2 j
  have hfac : (j ! : ℝ) ≤ (((j : ℝ) + 1) / 2) ^ j := factorial_le_half_add_one_pow j
  have hfac_sq : (j ! : ℝ) ^ 2 ≤ ((j + 1 : ℝ) ^ (2 * j)) * (1 / 4 : ℝ) ^ j := by
    have hsq := pow_le_pow_left₀ (by positivity) hfac 2
    have h24 : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by
      rw [pow_mul]
      norm_num
    calc
      (j ! : ℝ) ^ 2 ≤ ((((j : ℝ) + 1) / 2) ^ j) ^ 2 := hsq
      _ = ((j + 1 : ℝ) / 2) ^ (2 * j) := by rw [← pow_mul, mul_comm j 2]
      _ = (j + 1 : ℝ) ^ (2 * j) * (1 / 4 : ℝ) ^ j := by
        rw [div_pow, h24, div_eq_mul_inv, ← inv_pow, one_div]
  have hden_pos : (0 : ℝ) < (j ! : ℝ) ^ 2 := by positivity
  have hpow4_pos : (0 : ℝ) < (j + 1 : ℝ) ^ (2 * j) * (1 / 4 : ℝ) ^ j := by positivity
  have hinv : ((j + 1 : ℝ) ^ (2 * j) * (1 / 4 : ℝ) ^ j)⁻¹ ≤ ((j ! : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ hden_pos hfac_sq
  rw [XTerm_def, div_eq_mul_inv, div_eq_mul_inv]
  calc
    x1Opt k * ((j + 1 : ℝ) ^ (2 * j))⁻¹
        = x1Opt k * (1 / 4 : ℝ) ^ j * ((j + 1 : ℝ) ^ (2 * j) * (1 / 4 : ℝ) ^ j)⁻¹ := by
          have h4 : (1 / 4 : ℝ) ^ j ≠ 0 := by positivity
          have hj : (j + 1 : ℝ) ^ (2 * j) ≠ 0 := by positivity
          field_simp [h4, hj]
    _ ≤ x1Opt k * x2Opt k ^ j * ((j ! : ℝ) ^ 2)⁻¹ := by
          gcongr

private theorem two_mul_sum_range_eq (J : ℕ) :
    2 * ∑ j ∈ Finset.range J, j = J * (J - 1) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

private theorem tendsto_x1Opt_atTop : Tendsto x1Opt atTop atTop := by
  have hsq : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * Real.exp (-2)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (Real.exp_pos (-2))
  refine tendsto_atTop_mono' atTop ?_ hsq
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (x1Opt_bounds hk).1

private theorem tendsto_log_x1Opt_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (x1Opt k)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_x1Opt_atTop

private theorem tendsto_log_log_x1Opt_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (x1Opt k))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_x1Opt_atTop

private theorem tendsto_log_x1Opt_div_log_log_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  let δ : ℝ := (max M 1)⁻¹
  have hδ : 0 < δ := by positivity
  have hlim : Tendsto (fun k : ℕ ↦ Real.log (Real.log (x1Opt k)) / Real.log (x1Opt k))
      atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_log_x1Opt_atTop
  filter_upwards [tendsto_log_x1Opt_atTop.eventually_gt_atTop 1,
    tendsto_log_log_x1Opt_atTop.eventually_gt_atTop 0,
    (tendsto_order.mp hlim).2 δ hδ] with k hk_u hk_ll hk_lt
  have hdiv_pos : 0 < Real.log (Real.log (x1Opt k)) / Real.log (x1Opt k) :=
    div_pos hk_ll (by linarith)
  have hinv : δ⁻¹ < (Real.log (Real.log (x1Opt k)) / Real.log (x1Opt k))⁻¹ :=
    inv_strictAnti₀ hdiv_pos hk_lt
  have hM : M ≤ δ⁻¹ := by
    dsimp [δ]
    rw [inv_inv]
    exact le_max_left M 1
  rw [inv_div] at hinv
  exact hM.trans hinv.le

/-- Truncated product lower bound `\eqref{3.0315}`: for `0 < ε' < ε < 1 / 2`, eventually
$$
  \exp\left(\varepsilon'(1 - \varepsilon)\frac{(\log x_1(k))^2}{\log\log x_1(k)}\right)
    \le \prod_{j < J(k, \varepsilon)} X_j(k).
$$ -/
theorem prod_XTerm_ge_of_eventually {ε ε' : ℝ}
    (hε'0 : 0 < ε') (hε' : ε' < ε) (hε : ε < 1 / 2) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp (ε' * (1 - ε) * (Real.log (x1Opt k)) ^ 2 / Real.log (Real.log (x1Opt k))) ≤
        ∏ j ∈ Finset.range (jCutA k ε), XTerm k j := by
  have hε0 : 0 < ε := hε'0.trans hε'
  have hsub_pos : 0 < ε - ε' := sub_pos.mpr hε'
  have hdiv_lim :
      Tendsto (fun k : ℕ ↦ (ε - ε') * (Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))))
        atTop atTop :=
    tendsto_log_x1Opt_div_log_log_atTop.const_mul_atTop hsub_pos
  have hJ_lim :
      Tendsto (fun k : ℕ ↦ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)))
        atTop atTop := by
    simpa only [mul_div_assoc] using tendsto_log_x1Opt_div_log_log_atTop.const_mul_atTop hε0
  filter_upwards [eventually_ge_atTop 2,
    tendsto_x1Opt_atTop.eventually_gt_atTop 0,
    tendsto_log_x1Opt_atTop.eventually_gt_atTop 1,
    tendsto_log_log_x1Opt_atTop.eventually_gt_atTop 1,
    hdiv_lim.eventually_ge_atTop 1,
    hJ_lim.eventually_ge_atTop 1] with k hk2 hx1_pos hlog_gt1 hll_gt1 hgap hJ1
  let J : ℕ := jCutA k ε
  have hq_nn : 0 ≤ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) := by linarith
  have hJ_ge1 : 1 ≤ J := by
    dsimp [J, jCutA]
    exact Nat.le_floor (by exact_mod_cast hJ1)
  have hJ_le_q : (J : ℝ) ≤ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) :=
    jCutA_le hq_nn
  have hJ_gt : ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) - 1 < (J : ℝ) := by
    dsimp [J, jCutA]
    exact Nat.sub_one_lt_floor _
  have hJ_ge_lo :
      ε' * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) ≤ (J : ℝ) := by
    have h1 : 1 ≤ (ε - ε') * (Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) := hgap
    linarith [show (ε - ε') * (Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) =
      ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) -
        ε' * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) by ring]
  have hJ_le_log : (J : ℝ) ≤ Real.log (x1Opt k) := by
    have hdiv_le : Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) ≤ Real.log (x1Opt k) :=
      div_le_self (by linarith) (by linarith)
    have hmul_le : ε * (Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) ≤
        1 * Real.log (x1Opt k) := by
      gcongr
      linarith
    linarith [show ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) =
      ε * (Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) by ring]
  have hlogJ_nn : 0 ≤ Real.log (J : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hJ_ge1
  have hlogJ_le : Real.log (J : ℝ) ≤ Real.log (Real.log (x1Opt k)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) hJ_le_log
  have hJ_logJ : (J : ℝ) * Real.log (J : ℝ) ≤ ε * Real.log (x1Opt k) := by
    calc
      (J : ℝ) * Real.log (J : ℝ)
          ≤ (ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) *
              Real.log (Real.log (x1Opt k)) := by gcongr
      _ = ε * Real.log (x1Opt k) := by
        have hne : Real.log (Real.log (x1Opt k)) ≠ 0 := by linarith
        field_simp [hne]
  have hexp_bound :
      ε' * (1 - ε) * (Real.log (x1Opt k)) ^ 2 / Real.log (Real.log (x1Opt k)) ≤
        (J : ℝ) * Real.log (x1Opt k) - (J : ℝ) ^ 2 * Real.log (J : ℝ) := by
    have h1m_nn : 0 ≤ 1 - ε := by linarith
    have hdiff : (1 - ε) * Real.log (x1Opt k) ≤
        Real.log (x1Opt k) - (J : ℝ) * Real.log (J : ℝ) := by linarith
    have hdiff_nn : 0 ≤ (1 - ε) * Real.log (x1Opt k) := by positivity
    calc
      ε' * (1 - ε) * (Real.log (x1Opt k)) ^ 2 / Real.log (Real.log (x1Opt k))
          = (ε' * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) *
              ((1 - ε) * Real.log (x1Opt k)) := by ring
      _ ≤ (J : ℝ) * (Real.log (x1Opt k) - (J : ℝ) * Real.log (J : ℝ)) := by
          exact mul_le_mul hJ_ge_lo hdiff hdiff_nn (by positivity)
      _ = (J : ℝ) * Real.log (x1Opt k) - (J : ℝ) ^ 2 * Real.log (J : ℝ) := by ring
  have hsum_bound :
      (J : ℝ) * Real.log (x1Opt k) - (J : ℝ) ^ 2 * Real.log (J : ℝ) ≤
        ∑ j ∈ Finset.range J, (Real.log (x1Opt k) - 2 * (j : ℝ) * Real.log ((j : ℝ) + 1)) := by
    have hsum_const : ∑ _j ∈ Finset.range J, Real.log (x1Opt k) =
        (J : ℝ) * Real.log (x1Opt k) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_j : ∑ j ∈ Finset.range J, 2 * (j : ℝ) * Real.log ((j : ℝ) + 1) ≤
        (J : ℝ) ^ 2 * Real.log (J : ℝ) := by
      calc
        ∑ j ∈ Finset.range J, 2 * (j : ℝ) * Real.log ((j : ℝ) + 1)
            ≤ ∑ j ∈ Finset.range J, 2 * (j : ℝ) * Real.log (J : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjJ : j < J := Finset.mem_range.mp hj
              have hle : ((j : ℝ) + 1) ≤ (J : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ J)
              have hlog_le : Real.log ((j : ℝ) + 1) ≤ Real.log (J : ℝ) :=
                Real.log_le_log (by positivity) hle
              gcongr
        _ = (∑ j ∈ Finset.range J, 2 * (j : ℝ)) * Real.log (J : ℝ) := by
              rw [Finset.sum_mul]
        _ = ((2 * ∑ j ∈ Finset.range J, j : ℕ) : ℝ) * Real.log (J : ℝ) := by
              push_cast
              rw [Finset.mul_sum]
        _ = ((J * (J - 1) : ℕ) : ℝ) * Real.log (J : ℝ) := by
              rw [two_mul_sum_range_eq J]
        _ ≤ (J : ℝ) ^ 2 * Real.log (J : ℝ) := by
              have hnat : ((J * (J - 1) : ℕ) : ℝ) ≤ (J : ℝ) ^ 2 := by
                exact_mod_cast (by nlinarith [Nat.sub_le J 1] : J * (J - 1) ≤ J ^ 2)
              gcongr
    rw [Finset.sum_sub_distrib, hsum_const]
    linarith
  have hexp_le :
      Real.exp (ε' * (1 - ε) * (Real.log (x1Opt k)) ^ 2 / Real.log (Real.log (x1Opt k))) ≤
        ∏ j ∈ Finset.range J, (x1Opt k / ((j + 1 : ℝ) ^ (2 * j))) := by
    refine (Real.exp_le_exp.mpr (hexp_bound.trans hsum_bound)).trans_eq ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.exp_sub, Real.exp_log hx1_pos, show 2 * (j : ℝ) * Real.log ((j : ℝ) + 1) =
      ((2 * j : ℕ) : ℝ) * Real.log ((j : ℝ) + 1) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine hexp_le.trans ?_
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  exact XTerm_ge_div_pow hk2 j

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow ha0 hprod0, ih hs0]

private theorem tendsto_log_x1Opt_div_two_log_nat :
    Tendsto (fun k : ℕ ↦ Real.log (x1Opt k) / (2 * Real.log (k : ℝ))) atTop (nhds 1) := by
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun k : ℕ ↦ 1 - 1 / Real.log (k : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / Real.log (k : ℝ)) atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog_nat
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hlog_nat.eventually_gt_atTop 0] with k hk2 hlog_pos
    have hxb := (x1Opt_bounds (le_trans (by decide : 1 ≤ 2) hk2)).1
    have hlog_ge : 2 * Real.log (k : ℝ) - 2 ≤ Real.log (x1Opt k) := by
      have hpos : 0 < (k : ℝ) ^ 2 * Real.exp (-2) := by positivity
      have hl := Real.log_le_log hpos hxb
      rw [Real.log_mul (by positivity) (Real.exp_pos (-2)).ne', Real.log_pow, Real.log_exp] at hl
      norm_num at hl
      linarith
    have hdiv := div_le_div_of_nonneg_right hlog_ge (by linarith : 0 ≤ 2 * Real.log (k : ℝ))
    have heq : (2 * Real.log (k : ℝ) - 2) / (2 * Real.log (k : ℝ)) =
        1 - 1 / Real.log (k : ℝ) := by
      field_simp [hlog_pos.ne']
    rwa [heq] at hdiv
  · filter_upwards [eventually_ge_atTop 2, hlog_nat.eventually_gt_atTop 0,
      tendsto_x1Opt_atTop.eventually_gt_atTop 0] with k hk2 hlog_pos hx1_pos
    have hxb := (x1Opt_bounds (le_trans (by decide : 1 ≤ 2) hk2)).2
    have hlog_le : Real.log (x1Opt k) ≤ 2 * Real.log (k : ℝ) := by
      have hl := Real.log_le_log hx1_pos hxb
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    exact (div_le_one (by linarith)).mpr hlog_le

private theorem tendsto_log_log_x1Opt_div_log_log_nat :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (x1Opt k)) / Real.log (Real.log (k : ℝ)))
      atTop (nhds 1) := by
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hhi : Tendsto (fun k : ℕ ↦ 1 + Real.log 2 / Real.log (Real.log (k : ℝ)))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ Real.log 2 / Real.log (Real.log (k : ℝ)))
        atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hll_nat).const_mul (Real.log 2)
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hlog_nat.eventually_gt_atTop 2,
      hll_nat.eventually_gt_atTop 0] with k hk2 hlog_gt2 hll_pos
    have hxb := (x1Opt_bounds (le_trans (by decide : 1 ≤ 2) hk2)).1
    have hlog_ge : Real.log (k : ℝ) ≤ Real.log (x1Opt k) := by
      have hpos : 0 < (k : ℝ) ^ 2 * Real.exp (-2) := by positivity
      have hl := Real.log_le_log hpos hxb
      rw [Real.log_mul (by positivity) (Real.exp_pos (-2)).ne', Real.log_pow, Real.log_exp] at hl
      norm_num at hl
      linarith
    have hll_ge : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (x1Opt k)) :=
      Real.log_le_log (by linarith) hlog_ge
    exact (one_le_div hll_pos).mpr hll_ge
  · filter_upwards [eventually_ge_atTop 2, hlog_nat.eventually_gt_atTop 1,
      hll_nat.eventually_gt_atTop 0, tendsto_log_x1Opt_atTop.eventually_gt_atTop 0]
      with k hk2 hlog_gt1 hll_pos hlx_pos
    have hxb := (x1Opt_bounds (le_trans (by decide : 1 ≤ 2) hk2)).2
    have hlog_le : Real.log (x1Opt k) ≤ 2 * Real.log (k : ℝ) := by
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hx1_pos : 0 < x1Opt k := x1Opt_pos (le_trans (by decide : 1 ≤ 2) hk2)
      have hl := Real.log_le_log hx1_pos hxb
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    have hll_le : Real.log (Real.log (x1Opt k)) ≤ Real.log 2 + Real.log (Real.log (k : ℝ)) := by
      have hl := Real.log_le_log hlx_pos hlog_le
      rwa [Real.log_mul (by norm_num) (by linarith)] at hl
    have hdiv := div_le_div_of_nonneg_right hll_le hll_pos.le
    have heq : (Real.log 2 + Real.log (Real.log (k : ℝ))) / Real.log (Real.log (k : ℝ)) =
        1 + Real.log 2 / Real.log (Real.log (k : ℝ)) := by
      field_simp [hll_pos.ne']
      ring
    rwa [heq] at hdiv

/-- Bessel-product upper bound `\eqref{3.032}`: for any `α > 0` and `ε'' ∈ (0, 1/2)`, eventually
$$
  \prod_{j < k} \frac{\exp(2\sqrt{X_j(k)})}{\max(1, \alpha X_j(k)^{1/4})}
    \le \exp(2k)\exp\left(-\varepsilon''(1 - \varepsilon'')\frac{(\log k)^2}{\log\log k}\right).
$$ -/
theorem prod_besselBound_le_of_eventually {α ε'' : ℝ}
    (hα : 0 < α) (hε'' : ε'' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ k : ℕ in atTop,
      ∏ j ∈ Finset.range k,
        (Real.exp (2 * Real.sqrt (XTerm k j)) / max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) ≤
        Real.exp (2 * (k : ℝ)) *
          Real.exp
            (-(ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ)))) := by
  have hε''0 : 0 < ε'' := hε''.1
  have hε''half : ε'' < 1 / 2 := hε''.2
  let ε : ℝ := (1 / 2 + ε'') / 2
  have hε_gt : ε'' < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 1 / 2 := by dsimp [ε]; linarith
  have hε0 : 0 < ε := hε''0.trans hε_gt
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hquad_lt : ε'' * (1 - ε'') < ε * (1 - ε) := by
    have hdiff : ε * (1 - ε) - ε'' * (1 - ε'') = (ε - ε'') * (1 - ε - ε'') := by ring
    have hpos1 : 0 < ε - ε'' := sub_pos.mpr hε_gt
    have hpos2 : 0 < 1 - ε - ε'' := by linarith
    nlinarith
  let a : ℝ := ε'' * (1 - ε'') / (1 - ε)
  have ha0 : 0 < a := by
    have : 0 < 1 - ε'' := by linarith
    exact div_pos (mul_pos hε''0 this) h1mε_pos
  have ha_lt : a < ε := (div_lt_iff₀ h1mε_pos).mpr hquad_lt
  let ε' : ℝ := (a + ε) / 2
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'_lt : ε' < ε := by dsimp [ε']; linarith
  have hc₀_lt : ε'' * (1 - ε'') < ε' * (1 - ε) := by
    have ha_lt_ε' : a < ε' := by dsimp [ε']; linarith
    have heq : a * (1 - ε) = ε'' * (1 - ε'') := div_mul_cancel₀ _ h1mε_pos.ne'
    nlinarith
  let c₀ : ℝ := ε'' * (1 - ε'')
  let c : ℝ := ε' * (1 - ε)
  let Q : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))
  let R : ℕ → ℝ := fun k ↦
    (jCutA k ε : ℝ) * Real.log α +
      c * (Real.log (x1Opt k)) ^ 2 / (4 * Real.log (Real.log (x1Opt k)))
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop
  have hmain_lim :
      Tendsto
        (fun k : ℕ ↦
          c * (Real.log (x1Opt k) / (2 * Real.log (k : ℝ))) ^ 2 *
            (Real.log (Real.log (k : ℝ)) / Real.log (Real.log (x1Opt k))))
        atTop (nhds c) := by
    have h1 := (tendsto_log_x1Opt_div_two_log_nat.pow 2).const_mul c
    have h2 := tendsto_log_log_x1Opt_div_log_log_nat.inv₀ one_ne_zero
    simpa only [one_pow, mul_one, inv_one, inv_div] using h1.mul h2
  have herr_lim : Tendsto (fun k : ℕ ↦ (jCutA k ε : ℝ) * Real.log α / Q k) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (2 * ε * |Real.log α|) / Real.log (k : ℝ)) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hlog_nat).const_mul (2 * ε * |Real.log α|)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 2, hlog_nat.eventually_gt_atTop 2,
      hll_nat.eventually_gt_atTop 0, tendsto_log_x1Opt_atTop.eventually_gt_atTop 0,
      tendsto_log_log_x1Opt_atTop.eventually_gt_atTop 0]
      with k hk2 hlog_gt2 hll_pos hlx_pos hllx_pos
    have hxb := (x1Opt_bounds (le_trans (by decide : 1 ≤ 2) hk2)).1
    have hlog_ge : Real.log (k : ℝ) ≤ Real.log (x1Opt k) := by
      have hpos : 0 < (k : ℝ) ^ 2 * Real.exp (-2) := by positivity
      have hl := Real.log_le_log hpos hxb
      rw [Real.log_mul (by positivity) (Real.exp_pos (-2)).ne', Real.log_pow, Real.log_exp] at hl
      norm_num at hl
      linarith
    have hll_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (x1Opt k)) :=
      Real.log_le_log (by linarith) hlog_ge
    have hx1_le : Real.log (x1Opt k) ≤ 2 * Real.log (k : ℝ) := by
      have hx1_pos := x1Opt_pos (le_trans (by decide : 1 ≤ 2) hk2)
      have hl := Real.log_le_log hx1_pos (x1Opt_bounds (le_trans (by decide : 1 ≤ 2) hk2)).2
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    have hJ_le : (jCutA k ε : ℝ) ≤ 2 * ε * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
      have hfl := jCutA_le (k := k) (ε := ε)
        (div_nonneg (mul_nonneg hε0.le hlx_pos.le) hllx_pos.le)
      have hnum : ε * Real.log (x1Opt k) ≤ 2 * ε * Real.log (k : ℝ) := by nlinarith
      calc
        (jCutA k ε : ℝ) ≤ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) := hfl
        _ ≤ (2 * ε * Real.log (k : ℝ)) / Real.log (Real.log (k : ℝ)) := by
          exact div_le_div₀ (by positivity) hnum hll_pos hll_le
    have hQ_pos : 0 < Q k := by
      dsimp [Q]
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hQ_pos, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (jCutA k ε : ℝ) * |Real.log α| / Q k
          ≤ (2 * ε * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) * |Real.log α| / Q k := by
            gcongr
      _ = 2 * ε * |Real.log α| / Real.log (k : ℝ) := by
            dsimp [Q]
            field_simp [hlog_gt2.ne', hll_pos.ne']
  have htot_lim : Tendsto (fun k : ℕ ↦ R k / Q k) atTop (nhds c) := by
    have hsum := herr_lim.add hmain_lim
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hlog_nat.eventually_gt_atTop 0, hll_nat.eventually_gt_atTop 0,
      tendsto_log_log_x1Opt_atTop.eventually_gt_atTop 0] with k hlog_pos hll_pos hllx_pos
    dsimp [R, Q]
    field_simp [hlog_pos.ne', hll_pos.ne', hllx_pos.ne']
    ring
  filter_upwards [eventually_ge_atTop 2,
    prod_XTerm_ge_of_eventually hε'0 hε'_lt hε_lt,
    hlog_nat.eventually_gt_atTop 0,
    hll_nat.eventually_gt_atTop 1,
    tendsto_log_x1Opt_atTop.eventually_gt_atTop 0,
    tendsto_log_log_x1Opt_atTop.eventually_gt_atTop 1,
    (tendsto_order.mp hlog_div).2 (1 / 2) (by norm_num),
    (tendsto_order.mp htot_lim).1 c₀ hc₀_lt]
    with k hk2 hprod_ge hlog_pos hll_gt1 hlx_pos hllx_gt1 hlogk_half hR_gt
  let J : ℕ := jCutA k ε
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hJ_le_k : J ≤ k := by
    have hfl := jCutA_le (k := k) (ε := ε)
      (div_nonneg (mul_nonneg hε0.le hlx_pos.le) (by linarith))
    have hx1_le : Real.log (x1Opt k) ≤ 2 * Real.log (k : ℝ) := by
      have hl := Real.log_le_log (x1Opt_pos hk1) (x1Opt_bounds hk1).2
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    have h2log : 2 * Real.log (k : ℝ) ≤ (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have : Real.log (k : ℝ) < (1 / 2 : ℝ) * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hlogk_half
      linarith
    have hJ_le_real : (J : ℝ) ≤ (k : ℝ) := by
      calc
        (J : ℝ) ≤ ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) := hfl
        _ ≤ 1 * Real.log (x1Opt k) := by
          have hdiv_le :
              Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) ≤ Real.log (x1Opt k) :=
            div_le_self hlx_pos.le (by linarith)
          have hmul_eq : ε * Real.log (x1Opt k) / Real.log (Real.log (x1Opt k)) =
              ε * (Real.log (x1Opt k) / Real.log (Real.log (x1Opt k))) := by ring
          rw [hmul_eq]
          exact mul_le_mul (by linarith) hdiv_le
            (div_nonneg hlx_pos.le (by linarith)) (by norm_num)
        _ = Real.log (x1Opt k) := one_mul _
        _ ≤ 2 * Real.log (k : ℝ) := hx1_le
        _ ≤ (k : ℝ) := h2log
    exact_mod_cast hJ_le_real
  have hnum_le :
      ∏ j ∈ Finset.range k, Real.exp (2 * Real.sqrt (XTerm k j)) ≤ Real.exp (2 * (k : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hsum_le : ∑ j ∈ Finset.range k, Real.sqrt (XTerm k j) ≤ (k : ℝ) := by
      have hs := hasSum_sqrt_XTerm hk1
      calc
        ∑ j ∈ Finset.range k, Real.sqrt (XTerm k j)
            ≤ ∑' j : ℕ, Real.sqrt (XTerm k j) :=
              hs.summable.sum_le_tsum (Finset.range k) fun _ _ ↦ Real.sqrt_nonneg _
        _ = (k : ℝ) := hs.tsum_eq
    linarith
  have hden_ge :
      Real.exp (R k) ≤ ∏ j ∈ Finset.range k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := by
    have hsplit := Finset.prod_range_mul_prod_Ico
      (fun j ↦ max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) hJ_le_k
    have htail_ge : 1 ≤ ∏ j ∈ Finset.Ico J k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := by
      have h1prod : (1 : ℝ) = ∏ _j ∈ Finset.Ico J k, (1 : ℝ) := by simp
      exact le_trans h1prod.le
        (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_max_left _ _)
    have hhead_ge :
        ∏ j ∈ Finset.range J, (α * (XTerm k j) ^ (1 / 4 : ℝ)) ≤
          ∏ j ∈ Finset.range J, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦
        mul_nonneg hα.le (Real.rpow_nonneg (XTerm_nonneg k j) _)) fun j _ ↦ le_max_right _ _
    have hhead_eq :
        ∏ j ∈ Finset.range J, (α * (XTerm k j) ^ (1 / 4 : ℝ)) =
          α ^ J * (∏ j ∈ Finset.range J, XTerm k j) ^ (1 / 4 : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← finset_prod_rpow _ _ _ fun j _ ↦ XTerm_nonneg k j]
    have hprod_rpow :
        Real.exp (c * (Real.log (x1Opt k)) ^ 2 / (4 * Real.log (Real.log (x1Opt k)))) ≤
          (∏ j ∈ Finset.range J, XTerm k j) ^ (1 / 4 : ℝ) := by
      have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.exp_mul] at hpow
      have heq : c * (Real.log (x1Opt k)) ^ 2 / Real.log (Real.log (x1Opt k)) * (1 / 4 : ℝ) =
          c * (Real.log (x1Opt k)) ^ 2 / (4 * Real.log (Real.log (x1Opt k))) := by ring
      rwa [heq] at hpow
    have hα_eq : α ^ J = Real.exp ((J : ℝ) * Real.log α) := by
      rw [Real.exp_nat_mul, Real.exp_log hα]
    have hR_eq :
        Real.exp (R k) =
          α ^ J *
            Real.exp (c * (Real.log (x1Opt k)) ^ 2 / (4 * Real.log (Real.log (x1Opt k)))) := by
      dsimp [R]
      rw [Real.exp_add, hα_eq]
    calc
      Real.exp (R k)
          ≤ α ^ J * (∏ j ∈ Finset.range J, XTerm k j) ^ (1 / 4 : ℝ) := by
            rw [hR_eq]
            gcongr
      _ = ∏ j ∈ Finset.range J, (α * (XTerm k j) ^ (1 / 4 : ℝ)) := hhead_eq.symm
      _ ≤ ∏ j ∈ Finset.range J, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := hhead_ge
      _ ≤ (∏ j ∈ Finset.range J, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))) *
            ∏ j ∈ Finset.Ico J k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := by
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) htail_ge
      _ = ∏ j ∈ Finset.range k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ)) := hsplit
  have hQ_pos : 0 < Q k := by
    dsimp [Q]
    positivity
  have hc₀_le_R : c₀ * Q k ≤ R k := (le_div_iff₀ hQ_pos).mp hR_gt.le
  rw [Finset.prod_div_distrib]
  calc
    (∏ j ∈ Finset.range k, Real.exp (2 * Real.sqrt (XTerm k j))) /
        ∏ j ∈ Finset.range k, max 1 (α * (XTerm k j) ^ (1 / 4 : ℝ))
        ≤ Real.exp (2 * (k : ℝ)) / Real.exp (R k) := by
          gcongr
    _ = Real.exp (2 * (k : ℝ)) * Real.exp (-R k) := by rw [div_eq_mul_inv, ← Real.exp_neg]
    _ ≤ Real.exp (2 * (k : ℝ)) * Real.exp (-(c₀ * Q k)) := by
          gcongr
    _ = Real.exp (2 * (k : ℝ)) *
          Real.exp
            (-(ε'' * (1 - ε'') * (Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ)))) := by
          dsimp [c₀, Q]
          ring_nf

/-! ### Half-angle cosine quadratic bound and 2D box integral `\eqref{star}`–`\eqref{4star}` -/

/-- The half-angle phase cosine $\cos(\arg(e^{i\theta}) / 2)$. -/
noncomputable def phaseHalfCos (θ : ℝ) : ℝ :=
  Real.cos ((Complex.exp (Complex.I * (θ : ℂ))).arg / 2)

/-- Definitional formula for `phaseHalfCos`. -/
theorem phaseHalfCos_def (θ : ℝ) :
    phaseHalfCos θ = Real.cos ((Complex.exp (Complex.I * (θ : ℂ))).arg / 2) := by rfl

/-- Identification `phaseHalfCos θ = |Real.cos (θ / 2)|` for all `θ : ℝ`. -/
theorem phaseHalfCos_eq_abs_cos_half (θ : ℝ) :
    phaseHalfCos θ = |Real.cos (θ / 2)| := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [Complex.norm_exp]
    simp
  have hz_re : z.re = Real.cos θ := by
    dsimp [z]
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hcos_arg : Real.cos z.arg = Real.cos θ := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one, hz_re]
  have hsq : Real.cos (z.arg / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
    have h1 : Real.cos z.arg = 2 * Real.cos (z.arg / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (z.arg / 2)
    have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (θ / 2)
    linarith [hcos_arg, h1, h2]
  have harg_mem : z.arg / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hm := Complex.arg_mem_Ioc z
    constructor <;> linarith [hm.1, hm.2]
  have hcos_nn : 0 ≤ Real.cos (z.arg / 2) := Real.cos_nonneg_of_mem_Icc harg_mem
  rw [phaseHalfCos_def]
  change Real.cos (z.arg / 2) = |Real.cos (θ / 2)|
  rw [← Real.sqrt_sq hcos_nn, hsq, Real.sqrt_sq_eq_abs]

/-- Evaluation at zero: `phaseHalfCos 0 = 1`. -/
@[simp]
theorem phaseHalfCos_zero : phaseHalfCos 0 = 1 := by
  rw [phaseHalfCos_eq_abs_cos_half]
  simp

/-- Parity symmetry: `phaseHalfCos (-θ) = phaseHalfCos θ`. -/
@[simp]
theorem phaseHalfCos_neg (θ : ℝ) : phaseHalfCos (-θ) = phaseHalfCos θ := by
  rw [phaseHalfCos_eq_abs_cos_half, phaseHalfCos_eq_abs_cos_half, neg_div, Real.cos_neg]

/-- Nonnegativity of `phaseHalfCos θ`. -/
theorem phaseHalfCos_nonneg (θ : ℝ) : 0 ≤ phaseHalfCos θ := by
  rw [phaseHalfCos_eq_abs_cos_half]
  exact abs_nonneg _

/-- Upper bound `phaseHalfCos θ ≤ 1`. -/
theorem phaseHalfCos_le_one (θ : ℝ) : phaseHalfCos θ ≤ 1 := by
  rw [phaseHalfCos_eq_abs_cos_half]
  exact Real.abs_cos_le_one _

/-- Simplification `phaseHalfCos θ = Real.cos (θ / 2)` on `[-π, π]`. -/
theorem phaseHalfCos_eq_cos_half_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    phaseHalfCos θ = Real.cos (θ / 2) := by
  rw [phaseHalfCos_eq_abs_cos_half]
  apply abs_of_nonneg
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private theorem one_sub_phaseHalfCos_ge_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 3 * Real.pi / 2) :
    θ ^ 2 / (9 * Real.pi ^ 2) ≤ 1 - phaseHalfCos θ := by
  rw [phaseHalfCos_eq_abs_cos_half]
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt |θ| Real.pi with hle | hgt
  · have hcos_nn : 0 ≤ Real.cos (θ / 2) := by
      apply Real.cos_nonneg_of_mem_Icc
      have habs : |θ / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact ⟨by linarith [neg_le_of_abs_le habs], by linarith [le_of_abs_le habs]⟩
    have hcos_le := Real.cos_le_one_sub_mul_cos_sq (x := θ / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
    rw [abs_of_nonneg hcos_nn]
    have hmain : θ ^ 2 / (2 * Real.pi ^ 2) ≤ 1 - Real.cos (θ / 2) := by
      have : 2 / Real.pi ^ 2 * (θ / 2) ^ 2 = θ ^ 2 / (2 * Real.pi ^ 2) := by ring
      linarith [hcos_le, this]
    have h29 : θ ^ 2 / (9 * Real.pi ^ 2) ≤ θ ^ 2 / (2 * Real.pi ^ 2) := by
      gcongr
      norm_num
    exact h29.trans hmain
  · have hmid_lo : Real.pi / 2 ≤ |θ| / 2 := by linarith
    have hmid_hi : |θ| / 2 ≤ 3 * Real.pi / 4 := by linarith
    have hcos_nonpos : Real.cos (|θ| / 2) ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hmid_lo
    have hcos_ge : -Real.sqrt 2 / 2 ≤ Real.cos (|θ| / 2) := by
      have h3pi4 : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
        have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
        ring
      rw [← h3pi4]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hmid_hi
    have habs_eq : |Real.cos (θ / 2)| = -Real.cos (|θ| / 2) := by
      rcases le_or_gt 0 θ with h0 | h0
      · have h1 : |θ| = θ := abs_of_nonneg h0
        rw [h1] at hcos_nonpos
        rw [h1, abs_of_nonpos hcos_nonpos]
      · have h1 : |θ| = -θ := abs_of_neg h0
        rw [h1, neg_div, Real.cos_neg] at hcos_nonpos
        rw [h1, neg_div, Real.cos_neg, abs_of_nonpos hcos_nonpos]
    have hsqrt_lt : Real.sqrt 2 / 2 < 3 / 4 := by
      have h8 : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hs : Real.sqrt 2 < 3 / 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp h8
      linarith
    have hsub_ge : (1 / 4 : ℝ) ≤ 1 - |Real.cos (θ / 2)| := by linarith
    have hth_sq : θ ^ 2 ≤ 9 * Real.pi ^ 2 / 4 := by
      have habs_sq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      rw [habs_sq]
      nlinarith
    have hdiv_le : θ ^ 2 / (9 * Real.pi ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hdiv_le.trans hsub_ge

/-- Quadratic phase lower bound `\eqref{star}`–`\eqref{3star}` in its repaired sharp
half-angle form: there exists `d' > 0` such that for all `k ≥ 2` and `ξ₁, ξ₂ ∈ [-π, π]`,
$$
  2\sqrt{X_0(k)}(\mathrm{phaseHalfCos}\,\xi_1 - 1) +
    2\sqrt{X_1(k)}(\mathrm{phaseHalfCos}(\xi_1 + \xi_2) - 1)
    \le -d' k (\xi_1^2 + \xi_2^2).
$$ -/
theorem exists_quad_bound_phaseHalfCos :
    ∃ d' > 0, ∀ k : ℕ, 2 ≤ k →
      ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ξ₂ ∈ Set.Icc (-Real.pi) Real.pi,
        2 * Real.sqrt (XTerm k 0) * (phaseHalfCos ξ₁ - 1) +
          2 * Real.sqrt (XTerm k 1) * (phaseHalfCos (ξ₁ + ξ₂) - 1) ≤
          -d' * (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
  refine ⟨Real.exp (-1) / (27 * Real.pi ^ 2), by positivity, fun k hk2 ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-((k : ℝ) - 1) / k) := by
    apply Real.exp_le_exp.mpr
    have hle : ((k : ℝ) - 1) / k ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    rw [show -((k : ℝ) - 1) / k = -(((k : ℝ) - 1) / k) by ring]
    linarith
  have hX0 : (k : ℝ) * Real.exp (-1) ≤ Real.sqrt (XTerm k 0) := by
    rw [XTerm_zero, sqrt_x1Opt hk1]
    gcongr
  have hX1 : (1 / 2 : ℝ) * (k : ℝ) * Real.exp (-1) ≤ Real.sqrt (XTerm k 1) := by
    have hdef1 : XTerm k 1 = x1Opt k * x2Opt k := by simp [XTerm_def]
    have hx2_half : (1 / 2 : ℝ) ≤ Real.sqrt (x2Opt k) := by
      rw [sqrt_x2Opt hk1, le_div_iff₀ hk_pos]
      have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    rw [hdef1, Real.sqrt_mul (x1Opt_nonneg k)]
    calc
      (1 / 2 : ℝ) * (k : ℝ) * Real.exp (-1)
          = ((k : ℝ) * Real.exp (-1)) * (1 / 2) := by ring
      _ ≤ Real.sqrt (x1Opt k) * Real.sqrt (x2Opt k) := by
        apply mul_le_mul _ hx2_half (by norm_num) (Real.sqrt_nonneg _)
        rw [sqrt_x1Opt hk1]
        gcongr
  have hp1_nonpos : phaseHalfCos ξ₁ - 1 ≤ 0 := by linarith [phaseHalfCos_le_one ξ₁]
  have hp2_nonpos : phaseHalfCos (ξ₁ + ξ₂) - 1 ≤ 0 := by
    linarith [phaseHalfCos_le_one (ξ₁ + ξ₂)]
  have hterm1 :
      2 * Real.sqrt (XTerm k 0) * (phaseHalfCos ξ₁ - 1) ≤
        2 * ((k : ℝ) * Real.exp (-1)) * (phaseHalfCos ξ₁ - 1) :=
    mul_le_mul_of_nonpos_right (by linarith [hX0]) hp1_nonpos
  have hterm2 :
      2 * Real.sqrt (XTerm k 1) * (phaseHalfCos (ξ₁ + ξ₂) - 1) ≤
        ((k : ℝ) * Real.exp (-1)) * (phaseHalfCos (ξ₁ + ξ₂) - 1) :=
    mul_le_mul_of_nonpos_right (by linarith [hX1]) hp2_nonpos
  have hξ₁_abs : |ξ₁| ≤ Real.pi := abs_le.mpr ⟨hξ₁.1, hξ₁.2⟩
  have hξ₂_abs : |ξ₂| ≤ Real.pi := abs_le.mpr ⟨hξ₂.1, hξ₂.2⟩
  have htrig :
      (ξ₁ ^ 2 + ξ₂ ^ 2) / (27 * Real.pi ^ 2) ≤
        2 * (1 - phaseHalfCos ξ₁) + (1 - phaseHalfCos (ξ₁ + ξ₂)) := by
    have h1 := one_sub_phaseHalfCos_ge_of_abs_le (hξ₁_abs.trans (by linarith [Real.pi_pos]))
    have h2_nn : 0 ≤ 1 - phaseHalfCos (ξ₁ + ξ₂) := by linarith [phaseHalfCos_le_one (ξ₁ + ξ₂)]
    rcases le_or_gt (Real.pi / 2) |ξ₁| with hbig | hsmall
    · have h1_ge : (1 / 4 : ℝ) ≤ 2 * (1 - phaseHalfCos ξ₁) := by
        have hsq : Real.pi ^ 2 / 4 ≤ ξ₁ ^ 2 := by
          have : |ξ₁| ^ 2 = ξ₁ ^ 2 := sq_abs ξ₁
          nlinarith [Real.pi_pos]
        have hcos_nn : 0 ≤ Real.cos (ξ₁ / 2) := by
          apply Real.cos_nonneg_of_mem_Icc
          exact ⟨by linarith [hξ₁.1], by linarith [hξ₁.2]⟩
        have hcos_le := Real.cos_le_one_sub_mul_cos_sq (x := ξ₁ / 2) (by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith)
        rw [phaseHalfCos_eq_abs_cos_half, abs_of_nonneg hcos_nn]
        have hquad : ξ₁ ^ 2 / (2 * Real.pi ^ 2) ≤ 1 - Real.cos (ξ₁ / 2) := by
          have : 2 / Real.pi ^ 2 * (ξ₁ / 2) ^ 2 = ξ₁ ^ 2 / (2 * Real.pi ^ 2) := by ring
          linarith
        have hdiv : Real.pi ^ 2 / 4 / (2 * Real.pi ^ 2) ≤ ξ₁ ^ 2 / (2 * Real.pi ^ 2) := by
          gcongr
        have heq : Real.pi ^ 2 / 4 / (2 * Real.pi ^ 2) = 1 / 8 := by
          field_simp [Real.pi_ne_zero]
          norm_num
        linarith
      have hsum_sq : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 2 * Real.pi ^ 2 := by
        have h1sq : ξ₁ ^ 2 ≤ Real.pi ^ 2 := by
          nlinarith [sq_abs ξ₁, abs_nonneg ξ₁, Real.pi_pos]
        have h2sq : ξ₂ ^ 2 ≤ Real.pi ^ 2 := by
          nlinarith [sq_abs ξ₂, abs_nonneg ξ₂, Real.pi_pos]
        linarith
      have hle_quarter : (ξ₁ ^ 2 + ξ₂ ^ 2) / (27 * Real.pi ^ 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg Real.pi]
      linarith
    · have hsum_abs : |ξ₁ + ξ₂| ≤ 3 * Real.pi / 2 := by
        calc
          |ξ₁ + ξ₂| ≤ |ξ₁| + |ξ₂| := abs_add_le ξ₁ ξ₂
          _ ≤ 3 * Real.pi / 2 := by linarith
      have h2 := one_sub_phaseHalfCos_ge_of_abs_le hsum_abs
      have hsq_rel : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 * (2 * ξ₁ ^ 2 + (ξ₁ + ξ₂) ^ 2) := by
        nlinarith [sq_nonneg (ξ₁ + ξ₂), sq_nonneg (2 * ξ₁ + ξ₂), sq_nonneg ξ₁]
      have h21 : 2 * (ξ₁ ^ 2 / (9 * Real.pi ^ 2)) + (ξ₁ + ξ₂) ^ 2 / (9 * Real.pi ^ 2) =
          (2 * ξ₁ ^ 2 + (ξ₁ + ξ₂) ^ 2) / (9 * Real.pi ^ 2) := by ring
      have h27 : (ξ₁ ^ 2 + ξ₂ ^ 2) / (27 * Real.pi ^ 2) ≤
          (2 * ξ₁ ^ 2 + (ξ₁ + ξ₂) ^ 2) / (9 * Real.pi ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hsq_rel (sq_nonneg Real.pi)
        linarith
      linarith
  have hmul := mul_le_mul_of_nonneg_left htrig (by positivity : 0 ≤ (k : ℝ) * Real.exp (-1))
  linarith [hterm1, hterm2, hmul,
    show -(Real.exp (-1) / (27 * Real.pi ^ 2)) * (k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) =
      -((k : ℝ) * Real.exp (-1) * ((ξ₁ ^ 2 + ξ₂ ^ 2) / (27 * Real.pi ^ 2))) by ring,
    show 2 * ((k : ℝ) * Real.exp (-1)) * (phaseHalfCos ξ₁ - 1) +
        ((k : ℝ) * Real.exp (-1)) * (phaseHalfCos (ξ₁ + ξ₂) - 1) =
      -((k : ℝ) * Real.exp (-1) * (2 * (1 - phaseHalfCos ξ₁) + (1 - phaseHalfCos (ξ₁ + ξ₂))))
      by ring]

/-- 2D Gaussian box integral bound `\eqref{4star}`:
$$
  \int_{-\pi}^{\pi} \int_{-\pi}^{\pi} \exp(-c(\xi_1^2 + \xi_2^2))\,d\xi_2\,d\xi_1
    \le \frac{\pi}{c}
$$
for any `c > 0`. -/
theorem integral_exp_neg_mul_sq_box {c : ℝ} (hc : 0 < c) :
    ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
      Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)) ≤ Real.pi / c := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hfac :
      (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
        Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2))) =
      (∫ x in (-Real.pi)..Real.pi, Real.exp (-c * x ^ 2)) ^ 2 := by
    calc
      (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          Real.exp (-c * (ξ₁ ^ 2 + ξ₂ ^ 2)))
          = ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
              Real.exp (-c * ξ₁ ^ 2) * Real.exp (-c * ξ₂ ^ 2) := by
            refine intervalIntegral.integral_congr fun ξ₁ _ ↦ ?_
            refine intervalIntegral.integral_congr fun ξ₂ _ ↦ ?_
            rw [mul_add, Real.exp_add]
      _ = ∫ ξ₁ in (-Real.pi)..Real.pi,
            Real.exp (-c * ξ₁ ^ 2) * ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-c * ξ₂ ^ 2) := by
          refine intervalIntegral.integral_congr fun ξ₁ _ ↦ ?_
          exact intervalIntegral.integral_const_mul _ _
      _ = (∫ ξ₁ in (-Real.pi)..Real.pi, Real.exp (-c * ξ₁ ^ 2)) *
            ∫ ξ₂ in (-Real.pi)..Real.pi, Real.exp (-c * ξ₂ ^ 2) :=
          intervalIntegral.integral_mul_const _ _
      _ = (∫ x in (-Real.pi)..Real.pi, Real.exp (-c * x ^ 2)) ^ 2 := (sq _).symm
  have h1d_nn : 0 ≤ ∫ x in (-Real.pi)..Real.pi, Real.exp (-c * x ^ 2) :=
    intervalIntegral.integral_nonneg hpi fun x _ ↦ (Real.exp_pos _).le
  have h1d_le :
      ∫ x in (-Real.pi)..Real.pi, Real.exp (-c * x ^ 2) ≤ Real.sqrt (Real.pi / c) := by
    rw [intervalIntegral.integral_of_le hpi]
    have hle := MeasureTheory.setIntegral_le_integral (μ := MeasureTheory.volume)
      (s := Set.Ioc (-Real.pi) Real.pi) (integrable_exp_neg_mul_sq hc)
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
    exact hle.trans_eq (integral_gaussian c)
  have hsq : (∫ x in (-Real.pi)..Real.pi, Real.exp (-c * x ^ 2)) ^ 2 ≤
      (Real.sqrt (Real.pi / c)) ^ 2 :=
    pow_le_pow_left₀ h1d_nn h1d_le 2
  rw [Real.sq_sqrt (div_pos Real.pi_pos hc).le] at hsq
  exact hfac.trans_le hsq

/-! ### Stirling combinatorial ratio bound for $S_n(k) / n^{n-1}$ -/

/-- Stirling upper bound on the combinatorial ratio bounding $S_n(k) / n^{n-1}$:
there exists `C > 0` such that for all `1 ≤ k` and `2 * k < n`,
$$
  \frac{\binom{n}{k}\binom{n - k}{k} (n - 2k)^{n - 2k + 1}}{n^{n - 1}}
    \cdot \frac{(k!)^4 e^{4k}}{k^{2k + 3}}
    \le C \frac{n^2}{k^2}.
$$ -/
theorem stirling_combinatorial_ratio_le :
    ∃ C > 0, ∀ n k : ℕ, 1 ≤ k → 2 * k < n →
      ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) *
          ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) /
        (n : ℝ) ^ (n - 1) ≤
        C * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  refine ⟨2 * Real.pi * Real.exp (1 / 4), by positivity, fun n k hk hkn ↦ ?_⟩
  let m : ℕ := n - 2 * k
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn : 1 ≤ n := by omega
  have hmn : m ≤ n := Nat.sub_le n (2 * k)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hch_nat :
      Nat.choose n k * Nat.choose (n - k) k * (k ! ^ 2 * m !) = n ! := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
    have hsub : n - k - k = m := by dsimp [m]; omega
    rw [hsub] at h2
    calc
      Nat.choose n k * Nat.choose (n - k) k * (k ! ^ 2 * m !)
          = (Nat.choose n k * k !) * (Nat.choose (n - k) k * k ! * m !) := by ring
      _ = Nat.choose n k * k ! * (n - k)! := by rw [h2]
      _ = n ! := h1
  have hch_real :
      ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) =
        (n ! : ℝ) / ((k ! : ℝ) ^ 2 * (m ! : ℝ)) := by
    have hcast : ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) *
        ((k ! : ℝ) ^ 2 * (m ! : ℝ)) = (n ! : ℝ) := by
      exact_mod_cast hch_nat
    have hden_ne : (k ! : ℝ) ^ 2 * (m ! : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden_ne hcast
  have hlhs_simp :
      ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) *
          (m : ℝ) ^ (m + 1) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) /
        (n : ℝ) ^ (n - 1) =
      (n ! : ℝ) * (m : ℝ) ^ (m + 1) * (k ! : ℝ) ^ 2 * Real.exp (4 * (k : ℝ)) /
        ((m ! : ℝ) * (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) := by
    rw [hch_real]
    have hk_fac_ne : (k ! : ℝ) ≠ 0 := by positivity
    have hm_fac_ne : (m ! : ℝ) ≠ 0 := by positivity
    have hk_pow_ne : (k : ℝ) ^ (2 * k + 3) ≠ 0 := by positivity
    have hn_pow_ne : (n : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hk_fac_ne, hm_fac_ne, hk_pow_ne, hn_pow_ne]
  have hn_st := stirling_factorial_upper hn
  have hk_st := stirling_factorial_upper hk
  have hm_st := stirling_factorial_lower m
  have hk_sq :
      (k ! : ℝ) ^ 2 ≤
        (Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hk_st 2
  have hnum_le :
      (n ! : ℝ) * (m : ℝ) ^ (m + 1) * (k ! : ℝ) ^ 2 * Real.exp (4 * (k : ℝ)) ≤
        (Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) *
          (m : ℝ) ^ (m + 1) *
          (Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
          Real.exp (4 * (k : ℝ)) := by
    gcongr
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hden_mul_pos :
      0 < (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
          (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1) := by positivity
  have hratio_le :
      (n ! : ℝ) * (m : ℝ) ^ (m + 1) * (k ! : ℝ) ^ 2 * Real.exp (4 * (k : ℝ)) /
          ((m ! : ℝ) * (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) ≤
        ((Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) *
            (m : ℝ) ^ (m + 1) *
            (Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
            Real.exp (4 * (k : ℝ))) /
          ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
            (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) := by
    refine div_le_div₀ (by positivity) hnum_le hden_mul_pos ?_
    gcongr
  have hexp_cancel :
      Real.exp (4 * (k : ℝ)) * (Real.exp 1) ^ m =
        (Real.exp 1) ^ n * ((Real.exp 1) ^ k) ^ 2 := by
    have hmnk : 4 * k + m = n + 2 * k := by dsimp [m]; omega
    have hexp_m : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_n : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_k : ((Real.exp 1) ^ k) ^ 2 = Real.exp (2 * (k : ℝ)) := by
      rw [← pow_mul, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one, mul_comm]
    rw [hexp_m, hexp_n, hexp_k, ← Real.exp_add, ← Real.exp_add]
    congr 1
    exact_mod_cast hmnk
  have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    have hpow_n : n = n - 1 + 1 := by omega
    conv_lhs => rhs; rw [hpow_n]
    exact pow_succ (n : ℝ) (n - 1)
  have hsqrt_mn : Real.sqrt n * Real.sqrt m ≤ (n : ℝ) := by
    have hle : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
    calc
      Real.sqrt n * Real.sqrt m ≤ Real.sqrt n * Real.sqrt n := by gcongr
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hrhs_eq :
      ((Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) *
          (m : ℝ) ^ (m + 1) *
          (Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
          Real.exp (4 * (k : ℝ))) /
        ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
          (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) =
        2 * Real.pi * Real.exp (1 / 4) * ((n : ℝ) * Real.sqrt n * Real.sqrt m) / (k : ℝ) ^ 2 := by
    have hsqrt2pi_n : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
      Real.sqrt_mul hpi_pos.le _
    have hsqrt2pi_m : Real.sqrt (2 * Real.pi * m) = Real.sqrt (2 * Real.pi) * Real.sqrt m :=
      Real.sqrt_mul hpi_pos.le _
    have hsqrt2pi_k : Real.sqrt (2 * Real.pi * k) ^ 2 = 2 * Real.pi * k :=
      Real.sq_sqrt (by positivity)
    have hexp_quarter : Real.exp (1 / 12) * (Real.exp (1 / 12)) ^ 2 = Real.exp (1 / 4) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      norm_num
    have he1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hsqrt_2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hsqrt_m_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsplit_k : (k : ℝ) ^ (2 * k + 3) = ((k : ℝ) ^ k) ^ 2 * (k : ℝ) * (k : ℝ) ^ 2 := by
      rw [pow_add, pow_mul, show (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 by ring]
      ring
    have hm_div : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
      rw [div_eq_iff hsqrt_m_ne, Real.mul_self_sqrt hm_pos.le]
    rw [hsqrt2pi_n, hsqrt2pi_m, mul_pow, mul_pow, hsqrt2pi_k]
    simp only [div_pow]
    rw [hn_pow, pow_succ (m : ℝ) m, hsplit_k]
    have hrearr :
        ((Real.exp (1 / 12) * (Real.sqrt (2 * Real.pi) * Real.sqrt n) *
            ((n : ℝ) ^ (n - 1) * (n : ℝ) / Real.exp 1 ^ n)) * ((m : ℝ) ^ m * (m : ℝ)) *
            ((Real.exp (1 / 12)) ^ 2 * (2 * Real.pi * (k : ℝ)) *
              (((k : ℝ) ^ k) ^ 2 / (Real.exp 1 ^ k) ^ 2)) * Real.exp (4 * (k : ℝ))) /
          ((Real.sqrt (2 * Real.pi) * Real.sqrt m * ((m : ℝ) ^ m / Real.exp 1 ^ m)) *
            (((k : ℝ) ^ k) ^ 2 * (k : ℝ) * (k : ℝ) ^ 2) * (n : ℝ) ^ (n - 1)) =
        (Real.exp (1 / 12) * (Real.exp (1 / 12)) ^ 2) * (2 * Real.pi) *
            ((n : ℝ) * Real.sqrt n * ((m : ℝ) / Real.sqrt m)) *
            (Real.exp (4 * (k : ℝ)) * Real.exp 1 ^ m /
              (Real.exp 1 ^ n * (Real.exp 1 ^ k) ^ 2)) / (k : ℝ) ^ 2 := by
      field_simp [he1_ne, hsqrt_2pi_ne, hsqrt_m_ne, hm_ne, hk_ne, hn_ne]
    rw [hrearr, hexp_quarter, hexp_cancel, div_self (by positivity), mul_one, hm_div]
    ring
  have hfinal_le :
      2 * Real.pi * Real.exp (1 / 4) * ((n : ℝ) * Real.sqrt n * Real.sqrt m) / (k : ℝ) ^ 2 ≤
        2 * Real.pi * Real.exp (1 / 4) * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hmul : (n : ℝ) * Real.sqrt n * Real.sqrt m ≤ (n : ℝ) ^ 2 := by
      calc
        (n : ℝ) * Real.sqrt n * Real.sqrt m = (n : ℝ) * (Real.sqrt n * Real.sqrt m) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 2 := (sq _).symm
    gcongr
  change ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) * (m : ℝ) ^ (m + 1) *
      ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) / (n : ℝ) ^ (n - 1) ≤
    2 * Real.pi * Real.exp (1 / 4) * (n : ℝ) ^ 2 / (k : ℝ) ^ 2
  rw [hlhs_simp]
  exact (hratio_le.trans_eq hrhs_eq).trans hfinal_le

end Papers.arxiv_2312_01190
