module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986, https://arxiv.org/abs/2304.11986. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11986.Defs
public import Papers.arxiv_2304_11986.ZTensorSparse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Sequences

/-!
# `ℓ_p`-Regularized Minimization Model and Asymptotic Sparse Recovery

Formalization of Theorems 3.3, 3.4, Corollary 3.1, and Theorems 3.5 (nonemptiness and global
minimizer boundedness), 3.6, and 3.7 of `arXiv:2304.11986` (*On sparse solution of tensor
complementarity problem*, R. Deb and A. K. Das, 2023). (Full unconditional boundedness of the
local minimizer set `S_p^*` in Theorem 3.5 is formalized in
`Papers.arxiv_2304_11986.LocalMinimizerBoundedness`.)

## Main declarations

* `regObj_coercive_box`: coercivity bound showing that for `p > 0` and `t > 0`, every global
  minimizer of `regObj p t A q` lies in a compact coordinate box `[-R, R]^V`.
* `regGlobalMinimizerSet_nonempty_and_bounded`: Theorem 3.3 & Theorem 3.5 (global minimizer set) —
  for any fixed `t > 0` and `p > 0`, the set of global minimizers of `regObj p t A q` is nonempty
  and bounded.
* `regLocalMinimizerSet_nonempty`: Theorem 3.5 (nonemptiness) — the set `S_p^*` of local
  minimizers of `regObj p t A q` is nonempty (full boundedness of `S_p^*` is proved in
  `LocalMinimizerBoundedness.lean`).
* `exists_clusterPt_regMinimizer`, `clusterPt_regMinimizer_isLeastLpSolution`: Theorem 3.4 — if
  `SOL(q, 𝒜)` is nonempty and `t_k → 0⁺`, any
  sequence `u_{t_k}` of global minimizers has at least one accumulation point, and every
  accumulation point is a minimal `ℓ_p` norm solution of `TCP(q, 𝒜)`.
* `zTensor_isLeastLpSolution_isSparseSolution`, `zTensor_clusterPt_regMinimizer_isSparseSolution`:
  Corollary 3.1 — when `A` is a `Z`-tensor of any order `m : ℕ`, every minimal `ℓ_p` norm solution
  (and hence every accumulation point `u*` in Theorem 3.4) is a sparse solution of `TCP(q, 𝒜)`.
* `regGlobalMinimizer_norm_le_of_sol_bounded`, `regGlobalMinimizer_sum_sq_le_of_sol_bounded`:
  Theorem 3.6 — when `SOL(q, 𝒜)` is nonempty and bounded in Euclidean norm by `B > 0`, every
  global minimizer `y` of `regObj p t A q` satisfies `‖WithLp.toLp 2 y‖ ≤ n^{1/p - 1/2} B`.
* `zero_not_isGlobalMinimizer_of_t_le`, `ne_zero_of_isGlobalMinimizer_of_t_le`: Theorem 3.7 — when
  `0 < t ≤ 2 ‖q̃‖_2^2 / ‖ū‖_p^p` for some nonzero `ū ∈ SOL(q, 𝒜)`, `0` is not a global minimizer
  of `regObj p t A q` (and hence every global minimizer `u*` is nonzero).

## Source correspondence

* `main.tex` (`arXiv:2304.11986v1`):
  - Section 3, Theorem 3.3 (`main.tex:336-342`): `regGlobalMinimizerSet_nonempty_and_bounded`.
  - Section 3, Theorem 3.4 (`\label{minimal l_p norm theorem}`, `main.tex:344-371`):
    `exists_clusterPt_regMinimizer`, `clusterPt_regMinimizer_isLeastLpSolution`.
  - Section 3, Corollary 3.1 (`main.tex:373-384`):
    `zTensor_isLeastLpSolution_isSparseSolution`, `zTensor_clusterPt_regMinimizer_isSparseSolution`.
  - Section 3, Theorem 3.5 (`\label{Solution set S^* is bounded}`, `main.tex:388-395`):
    `regLocalMinimizerSet_nonempty`, `regGlobalMinimizerSet_nonempty_and_bounded` (full local
    minimizer boundedness is in `LocalMinimizerBoundedness.lean`).
  - Section 3, Theorem 3.6 (`main.tex:398-417`): `regGlobalMinimizer_norm_le_of_sol_bounded`,
    `regGlobalMinimizer_sum_sq_le_of_sol_bounded`.
  - Section 3, Theorem 3.7 (`main.tex:421-434`): `zero_not_isGlobalMinimizer_of_t_le`,
    `ne_zero_of_isGlobalMinimizer_of_t_le`.

## Formalization notes

* Theorem 3.5 (`\label{Solution set S^* is bounded}`, `main.tex:388-395`) states that the local
  minimizer set `S_p^*` of `(\ref{l_p regularized equation})` is nonempty and bounded; this holds
  unconditionally (via coercivity and o-minimal curve selection) and is formalized in
  `Papers.arxiv_2304_11986.LocalMinimizerBoundedness`
  (`regLocalMinimizerSet_nonempty_and_bounded`).
* In Theorem 3.6 (`main.tex:398-417`), the source states the explicit norm bound
  `\bar{B} = n^{1/p - 1/2} B` for `S_p^*`, while its proof (`main.tex:410`) explicitly selects
  `y` with `f(y) = \min_{u \in \mathbb{R}^n} f(u)` (a global minimizer). This explicit bound holds
  for all global minimizers (`regGlobalMinimizer_norm_le_of_sol_bounded`), whereas non-global local
  minimizers can violate `n^{1/p - 1/2} B` (`ErrataVerification.lean`,
  `errata_thm36_localMinimizer_exceeds_bound`). See `Papers/arxiv_2304_11986/README.md`
  (`## Formalization Notes`).
-/

open Filter
open scoped Topology NNReal

namespace Papers.arxiv_2304_11986

/-! ### Private Analytic Helpers for Coercivity and Local Perturbations -/

section PrivateHelpers

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Two-dimensional Cauchy–Schwarz inequality for Euclidean norms. -/
private lemma two_dim_cauchy_schwarz (x₁ y₁ x₂ y₂ : ℝ) :
    x₁ * x₂ + y₁ * y₂ ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  rcases le_total (x₁ * x₂ + y₁ * y₂) 0 with hneg | hpos
  · exact hneg.trans (by positivity)
  · have hsq_le : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
      nlinarith [sq_nonneg (x₁ * y₂ - y₁ * x₂)]
    have hprod_nonneg : 0 ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
      positivity
    rw [← Real.sqrt_sq hpos, ← Real.sqrt_sq hprod_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hsq_le

/-- Global Lipschitz bound `|ϕ_FB(a₁, b₁) - ϕ_FB(a₂, b₂)| ≤ 2 (|a₁ - a₂| + |b₁ - b₂|)`. -/
private lemma abs_fischerBurmeister_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |Complementarity.fischerBurmeister a₁ b₁ - Complementarity.fischerBurmeister a₂ b₂| ≤
      2 * (|a₁ - a₂| + |b₁ - b₂|) := by
  have hsqrt : |Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - Real.sqrt (a₂ ^ 2 + b₂ ^ 2)| ≤
      |a₁ - a₂| + |b₁ - b₂| := by
    have hnorm : Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) ≤ |a₁ - a₂| + |b₁ - b₂| := by
      rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (a₁ - a₂) ^ 2 = |a₁ - a₂| ^ 2 := (sq_abs _).symm
      have h2 : (b₁ - b₂) ^ 2 = |b₁ - b₂| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
    have htri1 : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≤
        Real.sqrt (a₂ ^ 2 + b₂ ^ 2) + Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
      have hnonneg :
          0 ≤ Real.sqrt (a₂ ^ 2 + b₂ ^ 2) + Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
        positivity
      rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_le_sqrt ?_
      have hsq1 := Real.sq_sqrt (show 0 ≤ a₂ ^ 2 + b₂ ^ 2 by positivity)
      have hsq2 := Real.sq_sqrt (show 0 ≤ (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 by positivity)
      have hcs := two_dim_cauchy_schwarz a₂ b₂ (a₁ - a₂) (b₁ - b₂)
      nlinarith [hsq1, hsq2, hcs]
    have htri2 : Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ≤
        Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
      have hnonneg :
          0 ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
        positivity
      rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_le_sqrt ?_
      have hsq1 := Real.sq_sqrt (show 0 ≤ a₁ ^ 2 + b₁ ^ 2 by positivity)
      have hsq2 := Real.sq_sqrt (show 0 ≤ (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 by positivity)
      have hcs := two_dim_cauchy_schwarz a₁ b₁ (a₂ - a₁) (b₂ - b₁)
      have hsqrt_eq :
          Real.sqrt ((a₂ - a₁) ^ 2 + (b₂ - b₁) ^ 2) =
            Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
        congr 1
        ring
      rw [hsqrt_eq] at hcs
      nlinarith [hsq1, hsq2, hcs]
    rw [abs_le]
    constructor <;> linarith
  rw [Complementarity.fischerBurmeister_def, Complementarity.fischerBurmeister_def]
  have habs_lin : |(a₁ + b₁) - (a₂ + b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
    calc
      |(a₁ + b₁) - (a₂ + b₂)| = |(a₁ - a₂) + (b₁ - b₂)| := by ring_nf
      _ ≤ |a₁ - a₂| + |b₁ - b₂| := abs_add_le _ _
  calc
    |Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - (a₁ + b₁) - (Real.sqrt (a₂ ^ 2 + b₂ ^ 2) - (a₂ + b₂))|
      = |(Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) -
          ((a₁ + b₁) - (a₂ + b₂))| := by ring_nf
    _ ≤ |Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - Real.sqrt (a₂ ^ 2 + b₂ ^ 2)| +
          |(a₁ + b₁) - (a₂ + b₂)| := abs_sub _ _
    _ ≤ (|a₁ - a₂| + |b₁ - b₂|) + (|a₁ - a₂| + |b₁ - b₂|) := add_le_add hsqrt habs_lin
    _ = 2 * (|a₁ - a₂| + |b₁ - b₂|) := by ring

/-- Smoothness (`ContDiff ℝ 1`) of `tcpMap A q`. -/
private lemma contDiff_tcpMap (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    ContDiff ℝ 1 (tcpMap A q) := by
  have hdef : tcpMap A q = fun u ↦ Hypermatrix.contract A u + q := by
    ext u i
    rw [tcpMap_apply, tensorMulVec_eq_contract]
    rfl
  rw [hdef]
  refine ContDiff.add ?_ contDiff_const
  cases m with
  | zero =>
    have h0 : Hypermatrix.contract A = fun _ : V → ℝ ↦ (0 : V → ℝ) := by
      ext u i
      simp
    rw [h0]
    exact contDiff_const
  | succ r =>
    rw [contDiff_pi]
    intro i
    simp only [Hypermatrix.contract_apply_succ]
    fun_prop

/-- Local Lipschitz bound for `tcpMap A q` along `u - ε • Pi.single i 1` (`0 ≤ ε ≤ 1`). -/
private lemma tcpMap_ray_lipschitz [DecidableEq V] (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ j : V,
      |tcpMap A q (u - ε • Pi.single i 1) j - tcpMap A q u j| ≤ L * ε := by
  have hcd : ContDiff ℝ 1 (tcpMap A q) := contDiff_tcpMap A q
  have hcont_fderiv : Continuous fun x : V → ℝ ↦ ‖fderiv ℝ (tcpMap A q) x‖₊ :=
    (hcd.continuous_fderiv one_ne_zero).nnNorm
  have hcomp : IsCompact (Metric.closedBall u 1) := isCompact_closedBall u 1
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn (Metric.nonempty_closedBall.mpr zero_le_one)
    hcont_fderiv.continuousOn
  let L : ℝ≥0 := ‖fderiv ℝ (tcpMap A q) x₀‖₊
  have hdiff_tcp : Differentiable ℝ (tcpMap A q) :=
    hcd.differentiable (𝕜 := ℝ) one_ne_zero
  have hlip : LipschitzOnWith L (tcpMap A q) (Metric.closedBall u 1) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x _ ↦ hdiff_tcp x) (fun x hx ↦ hx₀ hx) (convex_closedBall u (1 : ℝ))
  refine ⟨(L : ℝ), L.coe_nonneg, fun ε hε0 hε1 j ↦ ?_⟩
  set w : V → ℝ := u - ε • Pi.single i 1
  have hdist : dist w u ≤ ε := by
    rw [dist_pi_le_iff hε0]
    intro k
    by_cases hki : k = i
    · subst hki
      simp [w, abs_of_nonneg hε0]
    · simp [w, hki, hε0]
  have hw_mem : w ∈ Metric.closedBall u 1 := by
    rw [Metric.mem_closedBall]
    exact hdist.trans hε1
  have hu_mem : u ∈ Metric.closedBall u 1 := Metric.mem_closedBall_self zero_le_one
  have hdist_map := hlip.dist_le_mul w hw_mem u hu_mem
  have hj_le : |tcpMap A q w j - tcpMap A q u j| ≤ dist (tcpMap A q w) (tcpMap A q u) := by
    simpa [Real.dist_eq] using dist_le_pi_dist (tcpMap A q w) (tcpMap A q u) j
  exact hj_le.trans (hdist_map.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))

/-- Quadratic upper bound `Ψ_FB(u - ε e_i) ≤ C ε^2` near a solution `u ∈ SOL(q, 𝒜)`. -/
private lemma psiFB_ray_quad_bound [DecidableEq V] {A : Hypermatrix m V ℝ} {q u : V → ℝ}
    (hu : u ∈ Complementarity.tcpSolutionSet A q) (i : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      psiFB A q (u - ε • Pi.single i 1) ≤ C * ε ^ 2 := by
  obtain ⟨L, hL0, hlip⟩ := tcpMap_ray_lipschitz A q u i
  have hfb0 : Complementarity.fischerBurmeisterVec u (tcpMap A q u) = 0 :=
    Complementarity.isNCPSolution_iff_fischerBurmeisterVec_eq_zero.mp
      ((Complementarity.isTCPSolution_def A q u).mp (Complementarity.mem_tcpSolutionSet.mp hu))
  let C : ℝ := (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (2 * (1 + L)) ^ 2
  refine ⟨C, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  set w : V → ℝ := u - ε • Pi.single i 1
  have hcoord : ∀ j : V,
      Complementarity.fischerBurmeister (w j) (tcpMap A q w j) ^ 2 ≤
        (2 * (1 + L)) ^ 2 * ε ^ 2 := by
    intro j
    have hwj0 : Complementarity.fischerBurmeister (u j) (tcpMap A q u j) = 0 := by
      simpa [Complementarity.fischerBurmeisterVec_apply] using congrFun hfb0 j
    have hw_sub : |w j - u j| ≤ ε := by
      by_cases hji : j = i
      · subst hji
        simp [w, abs_of_nonneg hε0]
      · simp [w, hji, hε0]
    have habs : |Complementarity.fischerBurmeister (w j) (tcpMap A q w j)| ≤
        2 * (1 + L) * ε := by
      calc
        |Complementarity.fischerBurmeister (w j) (tcpMap A q w j)|
          = |Complementarity.fischerBurmeister (w j) (tcpMap A q w j) -
              Complementarity.fischerBurmeister (u j) (tcpMap A q u j)| := by
            rw [hwj0, sub_zero]
        _ ≤ 2 * (|w j - u j| + |tcpMap A q w j - tcpMap A q u j|) :=
            abs_fischerBurmeister_sub_le _ _ _ _
        _ ≤ 2 * (ε + L * ε) := by linarith [hw_sub, hlip ε hε0 hε1 j]
        _ = 2 * (1 + L) * ε := by ring
    calc
      Complementarity.fischerBurmeister (w j) (tcpMap A q w j) ^ 2
        = |Complementarity.fischerBurmeister (w j) (tcpMap A q w j)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (1 + L) * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (2 * (1 + L)) ^ 2 * ε ^ 2 := by ring
  rw [psiFB_def]
  calc
    (1 / 2 : ℝ) * ∑ j : V, Complementarity.fischerBurmeister (w j) (tcpMap A q w j) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ _j : V, (2 * (1 + L)) ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord j) (by positivity)
    _ = C * ε ^ 2 := by
        simp [C]
        ring

/-- Mean-value upper bound `(a - ε)^p - a^p ≤ - p a^{p-1} ε` for `0 < p < 1` and `0 < ε < a`. -/
private lemma rpow_sub_le_tangent {p a ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hεa : ε < a) :
    (a - ε) ^ p - a ^ p ≤ -p * a ^ (p - 1) * ε := by
  have hab : a - ε < a := sub_lt_self a hε0
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc (a - ε) a) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ p) (Set.Ioo (a - ε) a) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans (sub_pos.mpr hεa) hx.1
    exact (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ p) hab hcont hdiff
  have hc_pos : 0 < c := lt_trans (sub_pos.mpr hεa) hc.1
  have hderiv_c : deriv (fun x : ℝ ↦ x ^ p) c = p * c ^ (p - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv
  rw [hderiv_c] at hslope
  have hrpow_ge : a ^ (p - 1) ≤ c ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hden : a - (a - ε) = ε := by ring
  rw [hden, eq_div_iff hε0.ne'] at hslope
  nlinarith [mul_le_mul_of_nonneg_left hrpow_ge hp0.le]

/-- Outside the coercivity box `[-R, R]^V` with `R = ((f(0) + 1) / t)^{1/p}`, `f(v) > f(0) + 1`. -/
private lemma regObj_gt_zero_add_one_of_not_mem_box {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (A : Hypermatrix m V ℝ) (q v : V → ℝ)
    (hv : v ∉ Set.pi Set.univ
      fun _ : V ↦ Set.Icc (-(((regObj p t A q 0 + 1) / t) ^ ((1 : ℝ) / p)))
        (((regObj p t A q 0 + 1) / t) ^ ((1 : ℝ) / p))) :
    regObj p t A q 0 + 1 < regObj p t A q v :=
  regObj_gt_of_not_mem_box hp ht (regObj_nonneg p ht.le A q 0) A q v hv

end PrivateHelpers

public section

/-! ### Theorems 3.3, 3.4, Corollary 3.1, and Theorems 3.5, 3.6, 3.7 -/

section MainRegularizationTheorems

variable {m : ℕ} {V : Type*} [Fintype V]

/-- **Coercivity Box Lemma**: For `p > 0` and `t > 0`, every global minimizer of `regObj p t A q`
has all coordinates bounded in absolute value by `((regObj p t A q 0 + 1) / t)^{1/p}`. -/
theorem regObj_coercive_box {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    ∃ R : ℝ, 0 < R ∧
      {u : V → ℝ | IsGlobalMinimizer (regObj p t A q) u} ⊆
        Set.pi Set.univ fun _ : V ↦ Set.Icc (-R) R := by
  let c₀ : ℝ := regObj p t A q 0
  have hc₀ : 0 ≤ c₀ := regObj_nonneg p ht.le A q 0
  let R : ℝ := ((c₀ + 1) / t) ^ ((1 : ℝ) / p)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨R, hR_pos, fun u hu ↦ ?_⟩
  by_contra huK
  have hgt := regObj_gt_zero_add_one_of_not_mem_box hp ht A q u huK
  have hu0 : regObj p t A q u ≤ regObj p t A q 0 := hu (Set.mem_univ 0)
  linarith

/-- **Theorem 3.3 (Global minimizer set)**: For any fixed `t > 0` and `p > 0`,
the set of global minimizers of `regObj p t A q` is nonempty and bounded. -/
theorem regGlobalMinimizerSet_nonempty_and_bounded {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    {u : V → ℝ | IsGlobalMinimizer (regObj p t A q) u}.Nonempty ∧
      Bornology.IsBounded {u : V → ℝ | IsGlobalMinimizer (regObj p t A q) u} := by
  let c₀ : ℝ := regObj p t A q 0
  have hc₀ : 0 ≤ c₀ := regObj_nonneg p ht.le A q 0
  let R : ℝ := ((c₀ + 1) / t) ^ ((1 : ℝ) / p)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let K : Set (V → ℝ) := Set.pi Set.univ fun _ : V ↦ Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (0 : V → ℝ) ∈ K :=
    Set.mem_univ_pi.mpr fun _ ↦ ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩ (continuous_regObj hp t A q).continuousOn
  have huStar_glob : IsGlobalMinimizer (regObj p t A q) uStar := by
    intro v _
    by_cases hvK : v ∈ K
    · exact huStar_min hvK
    · have huStar_le0 : regObj p t A q uStar ≤ regObj p t A q 0 := huStar_min h0_mem
      have hgt : regObj p t A q 0 + 1 < regObj p t A q v :=
        regObj_gt_zero_add_one_of_not_mem_box hp ht A q v hvK
      calc
        regObj p t A q uStar ≤ regObj p t A q 0 := huStar_le0
        _ ≤ regObj p t A q 0 + 1 := by norm_num
        _ ≤ regObj p t A q v := hgt.le
  have hsub : {u : V → ℝ | IsGlobalMinimizer (regObj p t A q) u} ⊆ K := by
    intro u hu
    by_contra huK
    have hgt := regObj_gt_zero_add_one_of_not_mem_box hp ht A q u huK
    have hu0 : regObj p t A q u ≤ regObj p t A q 0 := hu (Set.mem_univ 0)
    linarith
  exact ⟨⟨uStar, huStar_glob⟩, hK_compact.isBounded.subset hsub⟩

/-- **Theorem 3.5 (Nonemptiness of `S_p^*`)**: For any fixed `t > 0` and `p > 0`, the set `S_p^*`
of local minimizers of `regObj p t A q` is nonempty. -/
theorem regLocalMinimizerSet_nonempty {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    {u : V → ℝ | IsLocalMinimizer (regObj p t A q) u}.Nonempty := by
  obtain ⟨uStar, huStar⟩ := (regGlobalMinimizerSet_nonempty_and_bounded hp ht A q).1
  exact ⟨uStar, huStar.isLocalMin Filter.univ_mem⟩

/-- **Theorem 3.4 (Existence of accumulation point)**:
Let `u_{t_k}` be a global minimizer of `regObj p (t k) A q` for a positive sequence `t_k → 0`.
If `SOL(q, 𝒜)` is nonempty, then `{u_{t_k}}` has at least one accumulation point. -/
theorem exists_clusterPt_regMinimizer {p : ℝ} (hp : 0 < p)
    {A : Hypermatrix m V ℝ} {q : V → ℝ}
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    {u : ℕ → V → ℝ} (hu : ∀ k, IsGlobalMinimizer (regObj p (t k) A q) (u k))
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty) :
    ∃ uStar : V → ℝ, MapClusterPt uStar atTop u := by
  obtain ⟨uBar, huBar⟩ := hne
  let R : ℝ := (lpPowNorm p uBar) ^ ((1 : ℝ) / p)
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (lpPowNorm_nonneg p uBar) _
  let K : Set (V → ℝ) := Set.pi Set.univ fun _ : V ↦ Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hu_mem : ∀ k : ℕ, u k ∈ K := by
    intro k
    refine Set.mem_univ_pi.mpr fun i ↦ ?_
    rw [Set.mem_Icc, ← abs_le]
    have hobj : regObj p (t k) A q (u k) ≤ regObj p (t k) A q uBar := hu k (Set.mem_univ uBar)
    rw [regObj_def, regObj_eq_of_mem_tcpSolutionSet p (t k) huBar] at hobj
    have hpsi : 0 ≤ psiFB A q (u k) := psiFB_nonneg A q (u k)
    have hlp_le : lpPowNorm p (u k) ≤ lpPowNorm p uBar :=
      le_of_mul_le_mul_left (by linarith) (ht_pos k)
    have hcoord_le : |u k i| ^ p ≤ lpPowNorm p uBar :=
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (u k j)) p)
        (Finset.mem_univ i)).trans hlp_le
    calc
      |u k i| = (|u k i| ^ p) ^ ((1 : ℝ) / p) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ R := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hcoord_le (by positivity)
  obtain ⟨uStar, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hu_mem
  refine ⟨uStar, ?_⟩
  have hle : Filter.map (u ∘ φ) atTop ≤ 𝓝 uStar ⊓ Filter.map u atTop := by
    refine le_inf hφ_tendsto ?_
    calc
      Filter.map (u ∘ φ) atTop = Filter.map u (Filter.map φ atTop) := Filter.map_map.symm
      _ ≤ Filter.map u atTop := Filter.map_mono hφ_mono.tendsto_atTop
  have hnebot : (Filter.map (u ∘ φ) atTop).NeBot := Filter.map_neBot
  exact hnebot.mono hle

/-- **Theorem 3.4 (Optimality of accumulation points)**:
Every accumulation point `u*` of a sequence `{u_{t_k}}` of global minimizers of
`regObj p (t k) A q` (with `t_k > 0`, `t_k → 0`) is a minimal `ℓ_p` norm solution of
`TCP(q, 𝒜)`. -/
theorem clusterPt_regMinimizer_isLeastLpSolution {p : ℝ} (hp : 0 < p)
    {A : Hypermatrix m V ℝ} {q : V → ℝ}
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {u : ℕ → V → ℝ} (hu : ∀ k, IsGlobalMinimizer (regObj p (t k) A q) (u k))
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty)
    {uStar : V → ℝ} (hclust : MapClusterPt uStar atTop u) :
    IsLeastLpSolution p A q uStar := by
  obtain ⟨φ, hφ_mono, hφ_tendsto⟩ := subseq_tendsto_of_neBot hclust
  have hbound : ∀ v ∈ Complementarity.tcpSolutionSet A q, ∀ k : ℕ,
      psiFB A q (u k) ≤ t k * lpPowNorm p v ∧ lpPowNorm p (u k) ≤ lpPowNorm p v := by
    intro v hv k
    have hobj : regObj p (t k) A q (u k) ≤ regObj p (t k) A q v := hu k (Set.mem_univ v)
    rw [regObj_def, regObj_eq_of_mem_tcpSolutionSet p (t k) hv] at hobj
    have hpsi : 0 ≤ psiFB A q (u k) := psiFB_nonneg A q (u k)
    have hlp : 0 ≤ lpPowNorm p (u k) := lpPowNorm_nonneg p (u k)
    refine ⟨by nlinarith [ht_pos k], ?_⟩
    exact le_of_mul_le_mul_left (by linarith) (ht_pos k)
  obtain ⟨u₀, hu₀⟩ := hne
  have hpsi_tendsto : Tendsto (fun j ↦ psiFB A q (u (φ j))) atTop (𝓝 (psiFB A q uStar)) :=
    (continuous_psiFB A q).continuousAt.tendsto.comp hφ_tendsto
  have hpsi_zero_lim : Tendsto (fun j ↦ psiFB A q (u (φ j))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ht_zero.comp hφ_mono.tendsto_atTop).mul_const (lpPowNorm p u₀))
      (fun j ↦ psiFB_nonneg A q (u (φ j)))
      (fun j ↦ (hbound u₀ hu₀ (φ j)).1)
  have huStar_sol : uStar ∈ Complementarity.tcpSolutionSet A q :=
    psiFB_eq_zero_iff.mp (tendsto_nhds_unique hpsi_tendsto hpsi_zero_lim)
  refine ⟨huStar_sol, fun v hv ↦ ?_⟩
  have hlp_tendsto : Tendsto (fun j ↦ lpPowNorm p (u (φ j))) atTop (𝓝 (lpPowNorm p uStar)) :=
    (continuous_lpPowNorm hp).continuousAt.tendsto.comp hφ_tendsto
  exact le_of_tendsto' hlp_tendsto fun j ↦ (hbound v hv (φ j)).2

/-- **Corollary 3.1 (Minimal `ℓ_p` norm solution of a `Z`-tensor TCP is sparse)**:
If `A` is a `Z`-tensor and `p > 0`, then any minimal `ℓ_p` norm solution `u*` of `TCP(q, 𝒜)` is a
sparse solution of `TCP(q, 𝒜)`. -/
theorem zTensor_isLeastLpSolution_isSparseSolution {p : ℝ} (hp : 0 < p)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {q uStar : V → ℝ}
    (huStar : IsLeastLpSolution p A q uStar) :
    IsSparseSolution A q uStar := by
  have hfeas : (Complementarity.tcpFeasibleSet A q).Nonempty :=
    ⟨uStar, Complementarity.tcpSolutionSet_subset_tcpFeasibleSet A q huStar.1⟩
  obtain ⟨y, ⟨hy_least, hy_sol⟩, _⟩ := zTensor_existsUnique_leastElement_and_sol hA hfeas
  have hy_eq : y = uStar := by
    by_contra hne
    have hlt := lpPowNorm_lt_of_le_of_ne hp hy_least.1.1
      (fun i ↦ hy_least.2 uStar
        (Complementarity.tcpSolutionSet_subset_tcpFeasibleSet A q huStar.1) i) hne
    linarith [huStar.2 y hy_sol]
  rw [← hy_eq]
  exact zTensor_leastElement_isSparseSolution hA hy_least

/-- **Corollary 3.1 (Accumulation point form)**: When `A` is a `Z`-tensor and `p > 0`, every
accumulation point `u*` in Theorem 3.4 is a sparse solution of `TCP(q, 𝒜)`. -/
theorem zTensor_clusterPt_regMinimizer_isSparseSolution {p : ℝ} (hp : 0 < p)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {q : V → ℝ}
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {u : ℕ → V → ℝ} (hu : ∀ k, IsGlobalMinimizer (regObj p (t k) A q) (u k))
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty)
    {uStar : V → ℝ} (hclust : MapClusterPt uStar atTop u) :
    IsSparseSolution A q uStar :=
  zTensor_isLeastLpSolution_isSparseSolution hp hA
    (clusterPt_regMinimizer_isLeastLpSolution hp ht_pos ht_zero hu hne hclust)

/-- **Theorem 3.6**: Suppose `SOL(q, 𝒜)` is nonempty and bounded in Euclidean norm by `B > 0`
(`‖WithLp.toLp 2 u‖ ≤ B` for all `u ∈ SOL(q, 𝒜)`). For `0 < p < 1` and `t > 0`, every global
minimizer `y` of `regObj p t A q` satisfies `‖WithLp.toLp 2 y‖ ≤ n^{1/p - 1/2} B`. -/
theorem regGlobalMinimizer_norm_le_of_sol_bounded {p t B : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hB : 0 < B)
    {A : Hypermatrix m V ℝ} {q : V → ℝ}
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty)
    (hbnd : ∀ u ∈ Complementarity.tcpSolutionSet A q, ‖WithLp.toLp 2 u‖ ≤ B)
    {y : V → ℝ} (hy : IsGlobalMinimizer (regObj p t A q) y) :
    ‖WithLp.toLp 2 y‖ ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / p - (1 : ℝ) / 2) * B := by
  by_cases hV : IsEmpty V
  · have hy0 : y = 0 := funext fun i ↦ hV.elim i
    subst hy0
    simp only [WithLp.toLp_zero, norm_zero]
    positivity
  · have : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨u₀, hu₀⟩ := hne
    set n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set BBar : ℝ := n ^ ((1 : ℝ) / p - (1 : ℝ) / 2) * B
    have hBBar_pos : 0 < BBar := mul_pos (Real.rpow_pos_of_pos hn_pos _) hB
    have hBBar_pow : BBar ^ p = n ^ (1 - p / 2) * B ^ p := by
      dsimp only [BBar]
      rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hB.le, ← Real.rpow_mul hn_pos.le]
      congr 2
      field_simp [hp0.ne']
    have hu₀_lp : lpPowNorm p u₀ ≤ BBar ^ p := by
      calc
        lpPowNorm p u₀ ≤ n ^ (1 - p / 2) * ‖WithLp.toLp 2 u₀‖ ^ p :=
          lpPowNorm_le_card_rpow_mul_euclideanNorm_rpow hp0 (by linarith) u₀
        _ ≤ n ^ (1 - p / 2) * B ^ p :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hbnd u₀ hu₀) hp0.le)
            (Real.rpow_nonneg hn_pos.le _)
        _ = BBar ^ p := hBBar_pow.symm
    have hy_obj : regObj p t A q y ≤ regObj p t A q u₀ := hy (Set.mem_univ u₀)
    rw [regObj_def, regObj_eq_of_mem_tcpSolutionSet p t hu₀] at hy_obj
    have hpsi_y : 0 ≤ psiFB A q y := psiFB_nonneg A q y
    have hy_lp : lpPowNorm p y ≤ BBar ^ p :=
      (le_of_mul_le_mul_left (by linarith) ht).trans hu₀_lp
    have hy_l2_rpow : ‖WithLp.toLp 2 y‖ ^ p ≤ BBar ^ p :=
      (euclideanNorm_rpow_le_lpPowNorm hp0 (by linarith) y).trans hy_lp
    calc
      ‖WithLp.toLp 2 y‖ = (‖WithLp.toLp 2 y‖ ^ p) ^ ((1 : ℝ) / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (BBar ^ p) ^ ((1 : ℝ) / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hy_l2_rpow (by positivity)
      _ = BBar := by
        rw [← Real.rpow_mul hBBar_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Sum-of-squares form of Theorem 3.6. -/
theorem regGlobalMinimizer_sum_sq_le_of_sol_bounded {p t B : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hB : 0 < B)
    {A : Hypermatrix m V ℝ} {q : V → ℝ}
    (hne : (Complementarity.tcpSolutionSet A q).Nonempty)
    (hbnd : ∀ u ∈ Complementarity.tcpSolutionSet A q, ∑ i : V, u i ^ 2 ≤ B ^ 2)
    {y : V → ℝ} (hy : IsGlobalMinimizer (regObj p t A q) y) :
    ∑ i : V, y i ^ 2 ≤ ((Fintype.card V : ℝ) ^ ((1 : ℝ) / p - (1 : ℝ) / 2) * B) ^ 2 := by
  have hBBar_nonneg : 0 ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / p - (1 : ℝ) / 2) * B := by positivity
  exact (euclideanNorm_le_iff_sum_sq_le hBBar_nonneg).mp
    (regGlobalMinimizer_norm_le_of_sol_bounded hp0 hp1 ht hB hne
      (fun u hu ↦ (euclideanNorm_le_iff_sum_sq_le hB.le).mpr (hbnd u hu)) hy)

/-- **Theorem 3.7**: For `m ≥ 2`, `0 < p < 1`, and `t > 0`, if there exists a nonzero solution
`ū ∈ SOL(q, 𝒜)` such that `t ≤ 2 ‖q̃‖_2^2 / ‖ū‖_p^p`, then `0` is not a global minimizer of
`regObj p t A q`. -/
theorem zero_not_isGlobalMinimizer_of_t_le (hm : 2 ≤ m) {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix m V ℝ} {q uBar : V → ℝ}
    (huBar_sol : uBar ∈ Complementarity.tcpSolutionSet A q) (huBar_ne : uBar ≠ 0)
    (ht_le : t ≤ (2 * ‖WithLp.toLp 2 (qNegPart q)‖ ^ 2) / lpPowNorm p uBar) :
    ¬ IsGlobalMinimizer (regObj p t A q) 0 := by
  classical
  have hlp_pos : 0 < lpPowNorm p uBar := (lpPowNorm_pos_iff hp0).mpr huBar_ne
  have hf0_ge : regObj p t A q uBar ≤ regObj p t A q 0 := by
    rw [regObj_eq_of_mem_tcpSolutionSet p t huBar_sol, regObj_zero hm hp0 t A q]
    exact (le_div_iff₀ hlp_pos).mp ht_le
  have hex : ∃ i : V, uBar i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact huBar_ne (funext hall)
  obtain ⟨i, hi_ne⟩ := hex
  have hi_pos : 0 < uBar i := lt_of_le_of_ne (huBar_sol.1 i) hi_ne.symm
  obtain ⟨C, hC0, hquad⟩ := psiFB_ray_quad_bound huBar_sol i
  let slope : ℝ := t * p * uBar i ^ (p - 1)
  have hslope_pos : 0 < slope := mul_pos (mul_pos ht hp0) (Real.rpow_pos_of_pos hi_pos _)
  let ε : ℝ := min (min (uBar i / 2) (1 / 2)) (slope / (2 * (C + 1)))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hi_pos) (by norm_num)) (by positivity)
  have hε_lt_u : ε < uBar i :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hi_pos))
  have hε_le_one : ε ≤ 1 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hε_lt_slope : C * ε < slope := by
    have hε_le : ε ≤ slope / (2 * (C + 1)) := min_le_right _ _
    have hmul : ε * (2 * (C + 1)) ≤ slope :=
      (le_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by positivity)).mp hε_le
    nlinarith [hC0, hε_pos]
  let uTilde : V → ℝ := uBar - ε • Pi.single i 1
  have hlp_diff : lpPowNorm p uTilde - lpPowNorm p uBar ≤ -p * uBar i ^ (p - 1) * ε := by
    have hsplit : lpPowNorm p uTilde - lpPowNorm p uBar =
        |uTilde i| ^ p - |uBar i| ^ p := by
      rw [lpPowNorm_def, lpPowNorm_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      simp [uTilde, hji]
    rw [hsplit]
    have huTilde_i : uTilde i = uBar i - ε := by simp [uTilde]
    rw [huTilde_i, abs_of_pos (sub_pos.mpr hε_lt_u), abs_of_pos hi_pos]
    exact rpow_sub_le_tangent hp0 hp1 hε_pos hε_lt_u
  have hf_lt : regObj p t A q uTilde < regObj p t A q uBar := by
    have hpsi_le : psiFB A q uTilde ≤ C * ε ^ 2 := hquad ε hε_pos.le hε_le_one
    rw [regObj_def, regObj_eq_of_mem_tcpSolutionSet p t huBar_sol]
    have hlin : t * (lpPowNorm p uTilde - lpPowNorm p uBar) ≤ -slope * ε := by
      have := mul_le_mul_of_nonneg_left hlp_diff ht.le
      dsimp only [slope]
      linarith
    have hquad_strict : C * ε ^ 2 - slope * ε < 0 := by
      have : C * ε ^ 2 - slope * ε = ε * (C * ε - slope) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg hε_pos (sub_neg.mpr hε_lt_slope)
    linarith
  intro h0_glob
  exact not_lt_of_ge (hf0_ge.trans (h0_glob (Set.mem_univ uTilde))) hf_lt

/-- **Theorem 3.7 (Nonzero global minimizer form)**: Under the hypotheses of Theorem 3.7, every
global minimizer `u*` of `regObj p t A q` is nonzero. -/
theorem ne_zero_of_isGlobalMinimizer_of_t_le (hm : 2 ≤ m) {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix m V ℝ} {q uBar uStar : V → ℝ}
    (huBar_sol : uBar ∈ Complementarity.tcpSolutionSet A q) (huBar_ne : uBar ≠ 0)
    (ht_le : t ≤ (2 * ‖WithLp.toLp 2 (qNegPart q)‖ ^ 2) / lpPowNorm p uBar)
    (huStar : IsGlobalMinimizer (regObj p t A q) uStar) :
    uStar ≠ 0 := by
  intro h0
  exact zero_not_isGlobalMinimizer_of_t_le hm hp0 hp1 ht huBar_sol huBar_ne ht_le (h0 ▸ huStar)

end MainRegularizationTheorems

end

end Papers.arxiv_2304_11986
