module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.QuarterMixing

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Topological Mixing and Necessary Conditions on the Quarter-Plane Lattice

This module formalizes Section 4 of `arXiv:2312.13934v2` for backward shifts on the rooted
quarter-plane lattice graph $G_\infty$ over $\mathbb{N} \times \mathbb{N}$. All results in this
module are proved under standard Lean axioms:

- **Exponential $\limsup$ mixing criterion (`\label{nxn}`, Part 1)**: if the backward shift $B$ is
  bounded on $\ell^p(V_\infty, \mu)$ ($1 \le p < \infty$) or $c_0(V_\infty, \mu)$ and the
  $[0, \infty]$-valued weighted-root $\limsup$ satisfies
  $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ (using `ENNReal.ofReal` with no
  extra boundedness hypothesis, alongside real-valued `Filter.limsup` and eventual-bound variants),
  then $B$ is topologically mixing (hence weakly mixing and hypercyclic).
- **Exponential lower-bound obstruction (`\label{nxn}`, Part 2 / `\eqref{who}`)**: if there exists
  $c > 0$ such that $|\mu_{v_{i,j}}| \ge c \cdot 2^{i+j}$ for all $i, j \in \mathbb{N}$, then $B$
  is not hypercyclic on $\ell^p(V_\infty, \mu)$ ($1 \le p < \infty$) or $c_0(V_\infty, \mu)$.
- **Conjugate-exponent divergence necessity**: if $B$ is bounded and hypercyclic
  on $\ell^p(V_\infty, \mu)$ ($1 < p < \infty$, $1/p + 1/q = 1$), then there exists a strictly
  increasing sequence $(n_k)$ of positive integers such that for all $i, j \in \mathbb{N}$,
  $\sum_{l=0}^{n_k} \binom{n_k}{l}^q / |\mu_{v_{i+l, j+n_k-l}}|^q \to \infty$, which also implies
  Statement 2 of `\label{nxn}` for $1 < p < \infty$.
- **Concrete intended-domain witnesses on $G_\infty$**: subcritical mixing weight
  $(i, j) \mapsto (3/2)^{i+j}$ and critical non-hypercyclic weight $(i, j) \mapsto 2^{i+j}$ in
  both $\ell^2(V_\infty, \mu)$ and $c_0(V_\infty, \mu)$.

## Main declarations

- **Quarter-plane mixing (`\label{nxn}`, Part 1)**:
  `Papers.arxiv_2312_13934.exists_quarter_eventually_lt_two_of_ennreal_limsup_lt_two`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_lp`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyWeaklyMixing_lp`,
  `Papers.arxiv_2312_13934.rootedQuarter_isHypercyclic_lp`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_c0`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyWeaklyMixing_c0`,
  `Papers.arxiv_2312_13934.rootedQuarter_isHypercyclic_c0`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_lp_of_eventually_le`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_c0_of_eventually_le`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_lp_of_limsup_lt_two`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyWeaklyMixing_lp_of_limsup_lt_two`,
  `Papers.arxiv_2312_13934.rootedQuarter_isHypercyclic_lp_of_limsup_lt_two`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyMixing_c0_of_limsup_lt_two`,
  `Papers.arxiv_2312_13934.rootedQuarter_isTopologicallyWeaklyMixing_c0_of_limsup_lt_two`,
  `Papers.arxiv_2312_13934.rootedQuarter_isHypercyclic_c0_of_limsup_lt_two`.
- **Quarter-plane non-hypercyclicity (`\label{nxn}`, Part 2 / `\eqref{who}`)**:
  `Papers.arxiv_2312_13934.rootedQuarter_not_isHypercyclic_lp`,
  `Papers.arxiv_2312_13934.rootedQuarter_not_isHypercyclic_c0`.
- **Conjugate-exponent necessity**:
  `Papers.arxiv_2312_13934.rootedQuarter_sum_choose_div_norm_rpow_tendsto_atTop`,
  `Papers.arxiv_2312_13934.rootedQuarter_not_isHypercyclic_lp_of_nec`.
- **Concrete $G_\infty$ witnesses**:
  `Papers.arxiv_2312_13934.rootedQuarterPosWeight`,
  `Papers.arxiv_2312_13934.exists_rootedQuarter_pos_isTopologicallyMixing_lp`,
  `Papers.arxiv_2312_13934.exists_rootedQuarter_pos_isTopologicallyMixing_c0`,
  `Papers.arxiv_2312_13934.rootedQuarterCritWeight`,
  `Papers.arxiv_2312_13934.exists_rootedQuarter_crit_not_isHypercyclic_lp`,
  `Papers.arxiv_2312_13934.exists_rootedQuarter_crit_not_isHypercyclic_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Section 4):
`\label{nxn}` (Statements 1 and 2, `\eqref{who}`) and `\label{nec}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Topological mixing and non-hypercyclicity on $G_\infty$ -/

section QuarterMainNxN

/-- **Quarter-plane topological mixing (`\label{nxn}`, Part 1, eventual exponential bound) on
$\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`)**: if $B$ is bounded on `WeightedLp μ hμ p` and
`‖μ (i, j)‖ ^ (1 / (i + j)) ≤ q'` for all sufficiently large `i + j` with `q' < 2`, then `B` is
topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_lp_of_eventually_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {q' : ℝ} (hq' : q' < 2) {M₀ : ℕ}
    (hbound : ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q') :
    Dynamics.IsTopologicallyMixing ⇑B := by
  classical
  obtain ⟨r₀, hr₀_gt1, hr₀_lt2, C, hC, hmu⟩ :=
    exists_quarter_weight_pow_bound_of_eventually hq' hbound
  let eigFun : ℝ → ℂ → ℕ × ℕ → ℂ :=
    fun r s v ↦ (r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)
  let eigvec : ℝ → ℂ → WeightedLp μ hμ p := fun r s ↦
    if h : 1 ≤ r ∧ r₀ * r ^ 2 * ‖s‖ < 1 then
      mkWeightedLp (μ := μ) (hμ := hμ) (eigFun r s)
        (quarter_eigen_memℓp hp hr₀_gt1 hC hmu h.1 h.2)
    else 0
  have hasSum_eig : ∀ (r : ℝ) (s : ℂ), 1 ≤ r → r₀ * r ^ 2 * ‖s‖ < 1 →
      HasSum (fun v : ℕ × ℕ ↦
          ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • weightedLpBasisVec μ hμ p v)
        (eigvec r s) := fun r s hr hqr ↦ by
    have heq : eigvec r s = mkWeightedLp (μ := μ) (hμ := hμ) (eigFun r s)
        (quarter_eigen_memℓp hp hr₀_gt1 hC hmu hr hqr) := dite_eq_left ⟨hr, hqr⟩
    rw [heq]
    refine (hasSum_weightedLpBasisVec hp
      (mkWeightedLp (μ := μ) (hμ := hμ) (eigFun r s)
        (quarter_eigen_memℓp hp hr₀_gt1 hC hmu hr hqr))).congr_fun fun v ↦ ?_
    rw [mkWeightedLp_apply]
  have hB_eig : ∀ (r : ℝ) (s : ℂ), 1 ≤ r → r₀ * r ^ 2 * ‖s‖ < 1 →
      B (eigvec r s) = (s * ((r : ℂ) ^ 2 + (r : ℂ))) • eigvec r s := fun r s hr hqr ↦ by
    have heq : eigvec r s = mkWeightedLp (μ := μ) (hμ := hμ) (eigFun r s)
        (quarter_eigen_memℓp hp hr₀_gt1 hC hmu hr hqr) := dite_eq_left ⟨hr, hqr⟩
    rw [heq]; refine SequenceSpace.WeightedLp.ext fun ⟨i, j⟩ ↦ ?_
    rw [hB _ (i, j), backwardShiftFun_congr_finite rootedQuarterDigraph hfin
      chi_finite_rootedQuarter, backwardShiftFun_rootedQuarter]
    simp only [mkWeightedLp_apply, SequenceSpace.WeightedLp.coe_smul, Pi.smul_apply, smul_eq_mul,
      eigFun]
    exact quarter_eigen_formula r s i j
  exact quarter_isTopologicallyMixing_of_pow_bound hr₀_gt1 hr₀_lt2 hC hmu
    (weightedLpBasisVec μ hμ p) norm_weightedLpBasisVec eigvec hasSum_eig hB_eig
    (dense_span_weightedLpBasisVec hp)

/-- **Quarter-plane topological mixing (`\label{nxn}`, Part 1, eventual exponential bound) on
$c_0(V_\infty, \mu)$**: if $B$ is bounded on `WeightedC0 μ hμ` and
`‖μ (i, j)‖ ^ (1 / (i + j)) ≤ q'` for all sufficiently large `i + j` with `q' < 2`, then `B` is
topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_c0_of_eventually_le
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {q' : ℝ} (hq' : q' < 2) {M₀ : ℕ}
    (hbound : ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q') :
    Dynamics.IsTopologicallyMixing ⇑B := by
  classical
  obtain ⟨r₀, hr₀_gt1, hr₀_lt2, C, hC, hmu⟩ :=
    exists_quarter_weight_pow_bound_of_eventually hq' hbound
  let eigFun : ℝ → ℂ → ℕ × ℕ → ℂ :=
    fun r s v ↦ (r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)
  let eigvec : ℝ → ℂ → WeightedC0 μ hμ := fun r s ↦
    if h : 1 ≤ r ∧ r₀ * r ^ 2 * ‖s‖ < 1 then
      ⟨eigFun r s, quarter_eigen_tendsto_cofinite hr₀_gt1 hmu h.1 h.2⟩
    else 0
  have hasSum_eig : ∀ (r : ℝ) (s : ℂ), 1 ≤ r → r₀ * r ^ 2 * ‖s‖ < 1 →
      HasSum (fun v : ℕ × ℕ ↦
          ((r : ℂ) ^ (v.1 + 2 * v.2) * s ^ (v.1 + v.2)) • WeightedC0.basisVec μ hμ v)
        (eigvec r s) := fun r s hr hqr ↦ by
    have heq : eigvec r s =
        ⟨eigFun r s, quarter_eigen_tendsto_cofinite hr₀_gt1 hmu hr hqr⟩ := dite_eq_left ⟨hr, hqr⟩
    rw [heq]
    exact WeightedC0.hasSum_basisVec
      (⟨eigFun r s, quarter_eigen_tendsto_cofinite hr₀_gt1 hmu hr hqr⟩ : WeightedC0 μ hμ)
  have hB_eig : ∀ (r : ℝ) (s : ℂ), 1 ≤ r → r₀ * r ^ 2 * ‖s‖ < 1 →
      B (eigvec r s) = (s * ((r : ℂ) ^ 2 + (r : ℂ))) • eigvec r s := fun r s hr hqr ↦ by
    have heq : eigvec r s =
        ⟨eigFun r s, quarter_eigen_tendsto_cofinite hr₀_gt1 hmu hr hqr⟩ := dite_eq_left ⟨hr, hqr⟩
    rw [heq]; refine WeightedC0.ext fun ⟨i, j⟩ ↦ ?_
    rw [hB _ (i, j), backwardShiftFun_congr_finite rootedQuarterDigraph hfin
      chi_finite_rootedQuarter, backwardShiftFun_rootedQuarter]
    simp only [WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul, eigFun]
    exact quarter_eigen_formula r s i j
  exact quarter_isTopologicallyMixing_of_pow_bound hr₀_gt1 hr₀_lt2 hC hmu
    (WeightedC0.basisVec μ hμ) WeightedC0.norm_basisVec eigvec hasSum_eig hB_eig
    WeightedC0.dense_span_basisVec

/-- **Quarter-plane topological mixing (`\label{nxn}`, Part 1) on $\ell^p(V_\infty, \mu)$
(`1 ≤ p < ∞`)**: if $B$ is bounded and `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above
along `i + j → ∞` with $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$, then $B$ is
topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_lp_of_limsup_lt_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q₀, hq₀_lt2, M₀, hM₀⟩ :=
    exists_quarter_eventually_lt_two_of_limsup_lt_two hbdd_limsup hlim
  exact rootedQuarter_isTopologicallyMixing_lp_of_eventually_le hp hB hq₀_lt2 hM₀

/-- **Quarter-plane weak mixing (`\label{nxn}`, Part 1) on $\ell^p(V_\infty, \mu)$
(`1 ≤ p < ∞`)**: if $B$ is bounded and `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above
along `i + j → ∞` with $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$, then $B$ is
topologically weakly mixing. -/
theorem rootedQuarter_isTopologicallyWeaklyMixing_lp_of_limsup_lt_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedQuarter_isTopologicallyMixing_lp_of_limsup_lt_two hp hB hbdd_limsup
    hlim).isTopologicallyWeaklyMixing

/-- **Quarter-plane hypercyclicity (`\label{nxn}`, Part 1) on $\ell^p(V_\infty, \mu)$
(`1 ≤ p < ∞`)**: if $B$ is bounded and `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above
along `i + j → ∞` with $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$, then $B$ is
hypercyclic. -/
theorem rootedQuarter_isHypercyclic_lp_of_limsup_lt_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    Dynamics.IsHypercyclic B :=
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  (rootedQuarter_isTopologicallyMixing_lp_of_limsup_lt_two hp hB hbdd_limsup
    hlim).isTopologicallyTransitive.isHypercyclic

/-- **Quarter-plane topological mixing (`\label{nxn}`, Part 1) on $c_0(V_\infty, \mu)$**: if $B$
is bounded and `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above along `i + j → ∞` with
$\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$, then $B$ is topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_c0_of_limsup_lt_two
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q₀, hq₀_lt2, M₀, hM₀⟩ :=
    exists_quarter_eventually_lt_two_of_limsup_lt_two hbdd_limsup hlim
  exact rootedQuarter_isTopologicallyMixing_c0_of_eventually_le hB hq₀_lt2 hM₀

/-- **Quarter-plane weak mixing (`\label{nxn}`, Part 1) on $c_0(V_\infty, \mu)$**: if $B$ is
bounded and `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above along `i + j → ∞` with
$\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$, then $B$ is topologically weakly
mixing. -/
theorem rootedQuarter_isTopologicallyWeaklyMixing_c0_of_limsup_lt_two
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedQuarter_isTopologicallyMixing_c0_of_limsup_lt_two hB hbdd_limsup
    hlim).isTopologicallyWeaklyMixing

/-- **Quarter-plane hypercyclicity (`\label{nxn}`, Part 1) on $c_0(V_\infty, \mu)$**: if $B$ is
bounded and `(i, j) ↦ ‖μ (i, j)‖ ^ (1 / (i + j))` is bounded above along `i + j → ∞` with
$\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$, then $B$ is hypercyclic. -/
theorem rootedQuarter_isHypercyclic_c0_of_limsup_lt_two
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·)
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop)
      (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
    (hlim : Filter.limsup (fun p : ℕ × ℕ ↦ ‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < 2) :
    Dynamics.IsHypercyclic B :=
  (rootedQuarter_isTopologicallyMixing_c0_of_limsup_lt_two hB hbdd_limsup
    hlim).isTopologicallyTransitive.isHypercyclic

/-- Extraction of a uniform eventual root bound `< 2` from the `[0, ∞]`-valued `Filter.limsup`
condition `Filter.limsup (fun p ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / (p.1 + p.2)))) _ < 2`, with no
prior boundedness assumption. -/
theorem exists_quarter_eventually_lt_two_of_ennreal_limsup_lt_two {μ : ℕ × ℕ → ℂ}
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    ∃ q₀ : ℝ, q₀ < 2 ∧ ∃ M₀ : ℕ,
      ∀ i j : ℕ, M₀ ≤ i + j → ‖μ (i, j)‖ ^ (1 / ((i + j : ℕ) : ℝ)) ≤ q₀ := by
  let F : Filter (ℕ × ℕ) := Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop
  let u : ℕ × ℕ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ)))
  obtain ⟨c, hLc, hc2⟩ := exists_between hlim
  have hc_top : c ≠ ⊤ := hc2.ne_top
  have hc_pos : 0 < c := lt_of_le_of_lt bot_le hLc
  have hc_toReal_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top
  have hc_toReal_lt : c.toReal < 2 := by
    have h := ENNReal.toReal_strict_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hc2
    simpa using h
  have hev : ∀ᶠ p : ℕ × ℕ in F, u p < c := Filter.eventually_lt_of_limsup_lt hLc
  rw [Filter.eventually_comap] at hev
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c.toReal, hc_toReal_lt, M₀, fun i j hij ↦ ?_⟩
  have hlt : u (i, j) < ENNReal.ofReal c.toReal := by
    simpa [u, ENNReal.ofReal_toReal hc_top] using hM₀ (i + j) hij (i, j) rfl
  exact ((ENNReal.ofReal_lt_ofReal_iff hc_toReal_pos).mp hlt).le

/-- **Quarter-plane topological mixing (`\label{nxn}`, Part 1) on $\ell^p(V_\infty, \mu)$
(`1 ≤ p < ∞`)**: if $B$ is bounded and
$\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$ is topologically
mixing. -/
theorem rootedQuarter_isTopologicallyMixing_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q₀, hq₀, M₀, hM₀⟩ := exists_quarter_eventually_lt_two_of_ennreal_limsup_lt_two hlim
  exact rootedQuarter_isTopologicallyMixing_lp_of_eventually_le hp hB hq₀ hM₀

/-- **Quarter-plane weak mixing (`\label{nxn}`, Part 1) on $\ell^p(V_\infty, \mu)$
(`1 ≤ p < ∞`)**: if $B$ is bounded and
$\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$ is topologically
weakly mixing. -/
theorem rootedQuarter_isTopologicallyWeaklyMixing_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedQuarter_isTopologicallyMixing_lp hp hB hlim).isTopologicallyWeaklyMixing

/-- **Quarter-plane hypercyclicity (`\label{nxn}`, Part 1) on $\ell^p(V_\infty, \mu)$
(`1 ≤ p < ∞`)**: if $B$ is bounded and
$\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$ is hypercyclic. -/
theorem rootedQuarter_isHypercyclic_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ}
    {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsHypercyclic B :=
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  (rootedQuarter_isTopologicallyMixing_lp hp hB hlim).isTopologicallyTransitive.isHypercyclic

/-- **Quarter-plane topological mixing (`\label{nxn}`, Part 1) on $c_0(V_\infty, \mu)$**: if $B$
is bounded and $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$
is topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q₀, hq₀, M₀, hM₀⟩ := exists_quarter_eventually_lt_two_of_ennreal_limsup_lt_two hlim
  exact rootedQuarter_isTopologicallyMixing_c0_of_eventually_le hB hq₀ hM₀

/-- **Quarter-plane weak mixing (`\label{nxn}`, Part 1) on $c_0(V_\infty, \mu)$**: if $B$ is
bounded and $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$ is
topologically weakly mixing. -/
theorem rootedQuarter_isTopologicallyWeaklyMixing_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedQuarter_isTopologicallyMixing_c0 hB hlim).isTopologicallyWeaklyMixing

/-- **Quarter-plane hypercyclicity (`\label{nxn}`, Part 1) on $c_0(V_\infty, \mu)$**: if $B$ is
bounded and $\limsup_{i+j \to \infty} |\mu_{v_{i,j}}|^{1/(i+j)} < 2$ in `[0, ∞]`, then $B$ is
hypercyclic. -/
theorem rootedQuarter_isHypercyclic_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite} {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hlim : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖μ p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞)) :
    Dynamics.IsHypercyclic B :=
  (rootedQuarter_isTopologicallyMixing_c0 hB hlim).isTopologicallyTransitive.isHypercyclic

private lemma quarter_not_isHypercyclic_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {μ : ℕ × ℕ → ℂ} (hμ : ∀ v, μ v ≠ 0)
    (eval : X → ℕ × ℕ → ℂ) (basis : ℕ × ℕ → X)
    (heval_sub : ∀ f g v, eval (f - g) v = eval f v - eval g v)
    (heval_basis_self : ∀ v, eval (basis v) v = 1)
    (hnorm_mul_le : ∀ f v, ‖μ v * eval f v‖ ≤ ‖f‖)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X) (i j : ℕ),
      eval ((B ^ n) f) (i, j) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * eval f (i + k, j + (n - k)))
    {c : ℝ} (hc_pos : 0 < c) (hc_bd : ∀ i j : ℕ, c * (2 : ℝ) ^ (i + j) ≤ ‖μ (i, j)‖) :
    ¬ Dynamics.IsHypercyclic B := by
  classical
  have : Nontrivial X := ⟨⟨basis (0, 0), 0, fun heq ↦ by
    have h1 := congrArg (fun g : X ↦ eval g (0, 0)) heq
    have h0 : eval (0 : X) (0, 0) = 0 := by
      have h := heval_sub (0 : X) 0 (0, 0); rw [sub_zero, sub_self] at h; exact h
    rw [heval_basis_self, h0] at h1; exact one_ne_zero h1⟩⟩
  intro hB_hyp
  let ε : ℝ := min (c / 4) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hm0_pos : 0 < ‖μ (0, 0)‖ := norm_pos_iff.mpr (hμ (0, 0))
  obtain ⟨n, _, f, hfU, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hB_hyp
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε_pos⟩
    Metric.isOpen_ball ⟨basis (0, 0), Metric.mem_ball_self (mul_pos hε_pos hm0_pos)⟩ 0
  rw [Metric.mem_ball, dist_zero_right] at hfU
  rw [Metric.mem_ball, dist_eq_norm] at hfV
  have hf_sum_gt : (1 / 2 : ℝ) < ‖eval ((B ^ n) f) (0, 0)‖ := by
    have hdiff : ‖eval ((B ^ n) f) (0, 0) - 1‖ < ε := by
      have hmul_le : ‖μ (0, 0)‖ * ‖eval ((B ^ n) f - basis (0, 0)) (0, 0)‖ ≤
          ‖(B ^ n) f - basis (0, 0)‖ := by
        rw [← norm_mul]; exact hnorm_mul_le _ _
      have hlt : ‖(B ^ n) f - basis (0, 0)‖ < ε * ‖μ (0, 0)‖ := hfV
      have hdiv : ‖eval ((B ^ n) f - basis (0, 0)) (0, 0)‖ < ε :=
        lt_of_mul_lt_mul_left (hmul_le.trans_lt (hlt.trans_eq (mul_comm _ _))) hm0_pos.le
      simpa only [heval_sub, heval_basis_self] using hdiv
    have hε_half : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have htri := norm_sub_norm_le (1 : ℂ) (eval ((B ^ n) f) (0, 0))
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hcoord_le : ∀ k ∈ Finset.range (n + 1),
      ‖eval f (k, n - k)‖ < ε / (c * (2 : ℝ) ^ n) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsum_k : k + (n - k) = n := Nat.add_sub_cancel' hkn
    have hmu_ge : c * (2 : ℝ) ^ n ≤ ‖μ (k, n - k)‖ := by simpa [hsum_k] using hc_bd k (n - k)
    have hmul : (c * (2 : ℝ) ^ n) * ‖eval f (k, n - k)‖ ≤ ‖f‖ := by
      calc (c * (2 : ℝ) ^ n) * ‖eval f (k, n - k)‖
          ≤ ‖μ (k, n - k)‖ * ‖eval f (k, n - k)‖ :=
            mul_le_mul_of_nonneg_right hmu_ge (norm_nonneg _)
        _ = ‖μ (k, n - k) * eval f (k, n - k)‖ := (norm_mul _ _).symm
        _ ≤ ‖f‖ := hnorm_mul_le f (k, n - k)
    exact (lt_div_iff₀' (by positivity : 0 < c * (2 : ℝ) ^ n)).mpr (hmul.trans_lt hfU)
  have hsum_le : ‖eval ((B ^ n) f) (0, 0)‖ ≤ (2 : ℝ) ^ n * (ε / (c * (2 : ℝ) ^ n)) := by
    rw [hBpow n f 0 0]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (n + 1),
          ‖(Nat.choose n k : ℂ) * eval f (0 + k, 0 + (n - k))‖
        = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * ‖eval f (k, n - k)‖ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, Complex.norm_natCast, zero_add, zero_add]
      _ ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (ε / (c * (2 : ℝ) ^ n)) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hcoord_le k hk).le (Nat.cast_nonneg _)
      _ = (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) * (ε / (c * (2 : ℝ) ^ n)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ n * (ε / (c * (2 : ℝ) ^ n)) := by
          congr 1; exact_mod_cast Nat.sum_range_choose n
  have hright_eq : (2 : ℝ) ^ n * (ε / (c * (2 : ℝ) ^ n)) = ε / c := by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2, hc_pos.ne']
  have hcontra : (1 / 2 : ℝ) < ε / c := hf_sum_gt.trans_le (hsum_le.trans_eq hright_eq)
  have hε_le : ε / c ≤ 1 / 4 := (div_le_iff₀ hc_pos).mpr (by
    calc ε ≤ c / 4 := min_le_left _ _
      _ = (1 / 4) * c := by ring)
  linarith

/-- **Quarter-plane non-hypercyclicity (`\label{nxn}`, Part 2 / `\eqref{who}`) on
$\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`)**: if $B$ is bounded and there exists $c > 0$ such that
$|\mu_{v_{i,j}}| \ge c \cdot 2^{i+j}$ for all $i, j \in \mathbb{N}$, then $B$ is not
hypercyclic. -/
theorem rootedQuarter_not_isHypercyclic_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {c : ℝ} (hc_pos : 0 < c) (hc_bd : ∀ i j : ℕ, c * (2 : ℝ) ^ (i + j) ≤ ‖μ (i, j)‖) :
    ¬ Dynamics.IsHypercyclic B :=
  quarter_not_isHypercyclic_aux hμ (fun f v ↦ f v) (weightedLpBasisVec μ hμ p)
    (fun f g v ↦ by simp [SequenceSpace.WeightedLp.coe_sub])
    weightedLpBasisVec_self weightedLp_norm_mul_apply_le_norm
    (rootedQuarter_pow_apply_lp hB) hc_pos hc_bd

/-- **Quarter-plane non-hypercyclicity (`\label{nxn}`, Part 2 / `\eqref{who}`) on
$c_0(V_\infty, \mu)$**: if $B$ is bounded and there exists $c > 0$ such that
$|\mu_{v_{i,j}}| \ge c \cdot 2^{i+j}$ for all $i, j \in \mathbb{N}$, then $B$ is not
hypercyclic. -/
theorem rootedQuarter_not_isHypercyclic_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {c : ℝ} (hc_pos : 0 < c) (hc_bd : ∀ i j : ℕ, c * (2 : ℝ) ^ (i + j) ≤ ‖μ (i, j)‖) :
    ¬ Dynamics.IsHypercyclic B :=
  quarter_not_isHypercyclic_aux hμ (fun f v ↦ f v) (WeightedC0.basisVec μ hμ)
    (fun f g v ↦ by simp [WeightedC0.coe_sub])
    WeightedC0.basisVec_self WeightedC0.norm_mul_apply_le_norm
    (rootedQuarter_pow_apply_c0 hB) hc_pos hc_bd

end QuarterMainNxN

/-! ### 2. Conjugate-exponent necessary condition on $\ell^p(V_\infty, \mu)$ -/

section QuarterNecessary

private lemma rootedQuarter_pow_apply_le_norm_mul_choose_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hpq : Real.HolderConjugate p.toReal q)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (i j : ℕ) :
    ‖(B ^ n) f (i, j)‖ ≤ ‖f‖ *
      (∑ l ∈ Finset.range (n + 1),
        ((Nat.choose n l : ℝ) ^ q) / (‖μ (i + l, j + (n - l))‖ ^ q)) ^ (1 / q) := by
  have hp_pos : 0 < p.toReal := hpq.pos
  rw [rootedQuarter_pow_apply_lp hB n f i j]
  let a : ℕ → ℝ := fun l ↦ ‖μ (i + l, j + (n - l)) * f (i + l, j + (n - l))‖
  let b : ℕ → ℝ := fun l ↦ (Nat.choose n l : ℝ) / ‖μ (i + l, j + (n - l))‖
  have hterm_eq : ∑ l ∈ Finset.range (n + 1),
        ‖(Nat.choose n l : ℂ) * f (i + l, j + (n - l))‖ =
      ∑ l ∈ Finset.range (n + 1), a l * b l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmu0 : ‖μ (i + l, j + (n - l))‖ ≠ 0 := norm_ne_zero_iff.mpr (hμ _)
    dsimp only [a, b]
    calc ‖(Nat.choose n l : ℂ) * f (i + l, j + (n - l))‖
        = ‖(Nat.choose n l : ℂ)‖ * ‖f (i + l, j + (n - l))‖ := norm_mul _ _
      _ = (Nat.choose n l : ℝ) * ‖f (i + l, j + (n - l))‖ := by rw [Complex.norm_natCast]
      _ = (‖μ (i + l, j + (n - l))‖ * ‖f (i + l, j + (n - l))‖) *
            ((Nat.choose n l : ℝ) / ‖μ (i + l, j + (n - l))‖) := by field_simp [hmu0]
      _ = ‖μ (i + l, j + (n - l)) * f (i + l, j + (n - l))‖ *
            ((Nat.choose n l : ℝ) / ‖μ (i + l, j + (n - l))‖) := by rw [norm_mul]
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range (n + 1)) (f := a) (g := b)
    hpq (fun l _ ↦ norm_nonneg _) (fun l _ ↦ div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  have ha_le : (∑ l ∈ Finset.range (n + 1), a l ^ p.toReal) ^ (1 / p.toReal) ≤ ‖f‖ := by
    let g : ℕ × ℕ → ℝ := fun v ↦ ‖μ v * f v‖ ^ p.toReal
    have hmap : ∑ l ∈ Finset.range (n + 1), a l ^ p.toReal =
        ∑ v ∈ (Finset.range (n + 1)).image (fun l ↦ (i + l, j + (n - l))), g v := by
      refine (Finset.sum_image (f := g) fun l₁ _ l₂ _ heq ↦ ?_).symm
      have := congrArg Prod.fst heq; dsimp only at this; omega
    have hsum_le : ∑ l ∈ Finset.range (n + 1), a l ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
      rw [hmap, ← norm_toUnweightedLp f]
      simpa only [toUnweightedLp_apply] using
        lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp f) _
    calc (∑ l ∈ Finset.range (n + 1), a l ^ p.toReal) ^ (1 / p.toReal)
        ≤ (‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
      _ = ‖f‖ := by
          rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hb_eq : ∑ l ∈ Finset.range (n + 1), b l ^ q =
      ∑ l ∈ Finset.range (n + 1),
        ((Nat.choose n l : ℝ) ^ q) / (‖μ (i + l, j + (n - l))‖ ^ q) :=
    Finset.sum_congr rfl fun l _ ↦ Real.div_rpow (Nat.cast_nonneg _) (norm_nonneg _) q
  calc ‖∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * f (i + l, j + (n - l))‖
      ≤ ∑ l ∈ Finset.range (n + 1), ‖(Nat.choose n l : ℂ) * f (i + l, j + (n - l))‖ :=
        norm_sum_le _ _
    _ = ∑ l ∈ Finset.range (n + 1), a l * b l := hterm_eq
    _ ≤ (∑ l ∈ Finset.range (n + 1), a l ^ p.toReal) ^ (1 / p.toReal) *
          (∑ l ∈ Finset.range (n + 1), b l ^ q) ^ (1 / q) := hhold
    _ ≤ ‖f‖ * (∑ l ∈ Finset.range (n + 1),
          ((Nat.choose n l : ℝ) ^ q) / (‖μ (i + l, j + (n - l))‖ ^ q)) ^ (1 / q) := by
        rw [hb_eq]
        exact mul_le_mul_of_nonneg_right ha_le (Real.rpow_nonneg (Finset.sum_nonneg
          fun _ _ ↦ div_nonneg (by positivity) (by positivity)) _)

/-- **Conjugate-exponent divergence necessity**: if the backward shift $B$ is
bounded and hypercyclic on $\ell^p(V_\infty, \mu)$ with $1 < p < \infty$ and conjugate exponent
$1/p + 1/q = 1$, then there exists a strictly increasing sequence $(n_k)$ of positive integers such
that for all $i, j \in \mathbb{N}$,
$\sum_{l=0}^{n_k} \binom{n_k}{l}^q / |\mu_{v_{i+l, j+n_k-l}}|^q \to \infty$ as $k \to \infty$. -/
theorem rootedQuarter_sum_choose_div_norm_rpow_tendsto_atTop {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hpq : Real.HolderConjugate p.toReal q)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    (hB_hyp : Dynamics.IsHypercyclic B) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ i j : ℕ,
      Filter.Tendsto (fun k : ℕ ↦ ∑ l ∈ Finset.range (n k + 1),
          ((Nat.choose (n k) l : ℝ) ^ q) / (‖μ (i + l, j + (n k - l))‖ ^ q))
        Filter.atTop Filter.atTop := by
  classical
  have hq_pos : 0 < q := hpq.symm.pos
  have : Nontrivial (WeightedLp μ hμ p) := ⟨⟨weightedLpBasisVec μ hμ p (0, 0), 0, fun heq ↦ by
    have h := congrArg (fun g : WeightedLp μ hμ p ↦ g (0, 0)) heq
    rw [weightedLpBasisVec_self, SequenceSpace.WeightedLp.coe_zero, Pi.zero_apply] at h
    exact one_ne_zero h⟩⟩
  have hclaim : ∀ K N : ℕ, ∃ n > N, ∀ i < K, ∀ j < K,
      ((K + 1 : ℕ) : ℝ) < ∑ l ∈ Finset.range (n + 1),
        ((Nat.choose n l : ℝ) ^ q) / (‖μ (i + l, j + (n - l))‖ ^ q) := by
    intro K N
    let F : Finset (ℕ × ℕ) := (Finset.range (K + 1)).product (Finset.range (K + 1))
    have hF_ne : F.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩⟩
    let mMin : ℝ := F.inf' hF_ne fun v ↦ ‖μ v‖
    have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff hF_ne).mpr fun v _ ↦ norm_pos_iff.mpr (hμ v)
    let ε : ℝ := min (1 / (4 * (((K + 1 : ℕ) : ℝ) ^ (1 / q)))) (1 / 4)
    have hε_pos : 0 < ε := by positivity
    let tgt : WeightedLp μ hμ p := ∑ v ∈ F, weightedLpBasisVec μ hμ p v
    obtain ⟨n, hn_gt, f, hfU, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hB_hyp
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε_pos⟩
      Metric.isOpen_ball ⟨tgt, Metric.mem_ball_self (mul_pos hε_pos hmMin_pos)⟩ N
    rw [Metric.mem_ball, dist_zero_right] at hfU
    rw [Metric.mem_ball, dist_eq_norm] at hfV
    refine ⟨n, hn_gt, fun i hi j hj ↦ ?_⟩
    have hij_mem : (i, j) ∈ F := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have htgt_ij : tgt (i, j) = 1 := by
      rw [SequenceSpace.WeightedLp.coe_sum, Finset.sum_apply, Finset.sum_eq_single (i, j)]
      · exact weightedLpBasisVec_self (i, j)
      · intro v _ hv; exact weightedLpBasisVec_ne hv.symm
      · intro hnot; exact absurd hij_mem hnot
    have hmMin_le : mMin ≤ ‖μ (i, j)‖ := Finset.inf'_le _ hij_mem
    have hbn_diff : ‖(B ^ n) f (i, j) - 1‖ < ε := by
      have h1 := weightedLp_norm_apply_le_div_norm ((B ^ n) f - tgt) (i, j)
      have hlt : ‖(B ^ n) f - tgt‖ / ‖μ (i, j)‖ < ε :=
        (div_lt_iff₀ (norm_pos_iff.mpr (hμ (i, j)))).mpr
          (hfV.trans_le (mul_le_mul_of_nonneg_left hmMin_le hε_pos.le))
      simpa only [SequenceSpace.WeightedLp.coe_sub, Pi.sub_apply, htgt_ij] using h1.trans_lt hlt
    have hε_half : ε ≤ 1 / 4 := min_le_right _ _
    have htri := norm_sub_norm_le (1 : ℂ) ((B ^ n) f (i, j))
    rw [norm_one, norm_sub_rev] at htri
    have hbn_ge : (1 / 2 : ℝ) < ‖(B ^ n) f (i, j)‖ := by linarith
    have hholder := rootedQuarter_pow_apply_le_norm_mul_choose_rpow hpq hB n f i j
    let S : ℝ := ∑ l ∈ Finset.range (n + 1),
      ((Nat.choose n l : ℝ) ^ q) / (‖μ (i + l, j + (n - l))‖ ^ q)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ div_nonneg (by positivity) (by positivity)
    have hS_rpow_gt : ((K + 1 : ℕ) : ℝ) ^ (1 / q) < S ^ (1 / q) := by
      have hf_lt : ‖f‖ < 1 / (4 * (((K + 1 : ℕ) : ℝ) ^ (1 / q))) :=
        hfU.trans_le (min_le_left _ _)
      have h1 : (1 / 2 : ℝ) < ‖f‖ * S ^ (1 / q) :=
        lt_of_lt_of_le hbn_ge (by simpa [S] using hholder)
      have h2 : ‖f‖ * S ^ (1 / q) ≤ (1 / (4 * (((K + 1 : ℕ) : ℝ) ^ (1 / q)))) * S ^ (1 / q) :=
        mul_le_mul_of_nonneg_right hf_lt.le (Real.rpow_nonneg hS_nn _)
      have h3 : (1 / 2 : ℝ) < (1 / (4 * (((K + 1 : ℕ) : ℝ) ^ (1 / q)))) * S ^ (1 / q) :=
        h1.trans_le h2
      have hk_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ (1 / q) := by positivity
      calc ((K + 1 : ℕ) : ℝ) ^ (1 / q)
          < 2 * ((K + 1 : ℕ) : ℝ) ^ (1 / q) := by linarith
        _ < S ^ (1 / q) := by
            rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at h3; linarith
    calc ((K + 1 : ℕ) : ℝ)
        = (((K + 1 : ℕ) : ℝ) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ < (S ^ (1 / q)) ^ q := Real.rpow_lt_rpow (by positivity) hS_rpow_gt hq_pos
      _ = S := by rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  let seq : ℕ → ℕ := Nat.rec (Classical.choose (hclaim 0 0)) fun k prev ↦
    Classical.choose (hclaim (k + 1) prev)
  have hseq_gt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦
    (Classical.choose_spec (hclaim (k + 1) (seq k))).1
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_gt
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦
    Nat.lt_of_lt_of_le (Classical.choose_spec (hclaim 0 0)).1 (hseq_mono.monotone (Nat.zero_le k))
  have hseq_bd : ∀ k : ℕ, ∀ i < k + 1, ∀ j < k + 1,
      ((k + 2 : ℕ) : ℝ) < ∑ l ∈ Finset.range (seq (k + 1) + 1),
        ((Nat.choose (seq (k + 1)) l : ℝ) ^ q) / (‖μ (i + l, j + (seq (k + 1) - l))‖ ^ q) :=
    fun k ↦ (Classical.choose_spec (hclaim (k + 1) (seq k))).2
  refine ⟨seq, hseq_mono, hseq_pos, fun i j ↦ Filter.tendsto_atTop_atTop.mpr fun B₀ ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt B₀
  refine ⟨max K₀ (max i j) + 1, fun k hk ↦ ?_⟩
  rcases k with _ | k
  · omega
  · have hlt := hseq_bd k i (by omega) j (by omega)
    have hK_le : B₀ ≤ ((k + 2 : ℕ) : ℝ) :=
      hK₀.le.trans (by exact_mod_cast (by omega : K₀ ≤ k + 2))
    exact hK_le.trans hlt.le

/-- **Statement 2 of `\label{nxn}` deduced directly from `\label{nec}` for `1 < p < ∞`**:
if `c * 2 ^ (i + j) ≤ ‖μ (i, j)‖` for some `c > 0`, then for `1 < p < ∞` with conjugate exponent
`q > 1`, the sum at `(0, 0)` in `rootedQuarter_sum_choose_div_norm_rpow_tendsto_atTop` is
uniformly bounded above by `c ^ (-q)` and hence cannot diverge to `+∞`, so `B` is not
hypercyclic. -/
theorem rootedQuarter_not_isHypercyclic_lp_of_nec {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {c : ℝ} (hc_pos : 0 < c) (hc_bd : ∀ i j : ℕ, c * (2 : ℝ) ^ (i + j) ≤ ‖μ (i, j)‖) :
    ¬ Dynamics.IsHypercyclic B := by
  have hp_lt : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hpq : p.toReal.HolderConjugate p.toReal.conjExponent :=
    Real.HolderConjugate.conjExponent hp_lt
  let q : ℝ := p.toReal.conjExponent
  have hq_gt1 : 1 < q := hpq.symm.lt
  intro hB_hyp
  obtain ⟨n, _, _, hlim⟩ := rootedQuarter_sum_choose_div_norm_rpow_tendsto_atTop hpq hB hB_hyp
  have hle_all : ∀ m : ℕ, ∑ l ∈ Finset.range (m + 1),
      ((Nat.choose m l : ℝ) ^ q) / (‖μ (0 + l, 0 + (m - l))‖ ^ q) ≤ c ^ (-q) := fun m ↦ by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hterm_le : ∀ l ∈ Finset.range (m + 1),
        ((Nat.choose m l : ℝ) ^ q) / (‖μ (0 + l, 0 + (m - l))‖ ^ q) ≤
          c ^ (-q) * ((Nat.choose m l : ℝ) / (2 : ℝ) ^ m) := fun l hl ↦ by
      have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsum_idx : (0 + l) + (0 + (m - l)) = m := by omega
      have hmu_ge : c * (2 : ℝ) ^ m ≤ ‖μ (0 + l, 0 + (m - l))‖ := by
        simpa only [hsum_idx] using hc_bd (0 + l) (0 + (m - l))
      have hdiv_le : ((Nat.choose m l : ℝ) ^ q) / (‖μ (0 + l, 0 + (m - l))‖ ^ q) ≤
          ((Nat.choose m l : ℝ) ^ q) / ((c * (2 : ℝ) ^ m) ^ q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow (by positivity) hmu_ge (by positivity))
      have hratio_eq : ((Nat.choose m l : ℝ) ^ q) / ((c * (2 : ℝ) ^ m) ^ q) =
          c ^ (-q) * ((Nat.choose m l : ℝ) / (2 : ℝ) ^ m) ^ q := by
        rw [Real.mul_rpow hc_pos.le h2m_pos.le, Real.div_rpow (Nat.cast_nonneg _) h2m_pos.le,
          Real.rpow_neg hc_pos.le]
        ring
      have hch_le : Nat.choose m l ≤ 2 ^ m := by
        calc Nat.choose m l ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose m j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
          _ = 2 ^ m := Nat.sum_range_choose m
      have hprob_le : (Nat.choose m l : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
        (div_le_one h2m_pos).mpr (by exact_mod_cast hch_le)
      have hrpow_le : ((Nat.choose m l : ℝ) / (2 : ℝ) ^ m) ^ q ≤
          (Nat.choose m l : ℝ) / (2 : ℝ) ^ m :=
        Real.rpow_le_self_of_le_one (div_nonneg (Nat.cast_nonneg _) h2m_pos.le) hprob_le
          hq_gt1.le
      exact hdiv_le.trans (hratio_eq ▸ mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    calc ∑ l ∈ Finset.range (m + 1),
          ((Nat.choose m l : ℝ) ^ q) / (‖μ (0 + l, 0 + (m - l))‖ ^ q)
        ≤ ∑ l ∈ Finset.range (m + 1), c ^ (-q) * ((Nat.choose m l : ℝ) / (2 : ℝ) ^ m) :=
          Finset.sum_le_sum hterm_le
      _ = c ^ (-q) * ((∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ)) / (2 : ℝ) ^ m) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ = c ^ (-q) := by
          have hsum2 : ∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ) = (2 : ℝ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [hsum2, div_self h2m_pos.ne', mul_one]
  obtain ⟨k, hk⟩ := ((hlim 0 0).eventually (Filter.eventually_gt_atTop (c ^ (-q)))).exists
  exact not_lt_of_ge (hle_all (n k)) hk

end QuarterNecessary

/-! ### 3. Concrete intended-domain witnesses on $G_\infty$ -/

section QuarterWitnesses

/-- Subcritical exponential weight `(i, j) ↦ (3 / 2) ^ (i + j)` on $G_\infty$. -/
noncomputable def rootedQuarterPosWeight (v : ℕ × ℕ) : ℂ := ((3 / 2 : ℝ) : ℂ) ^ (v.1 + v.2)

lemma rootedQuarterPosWeight_ne_zero (v : ℕ × ℕ) : rootedQuarterPosWeight v ≠ 0 := by
  dsimp only [rootedQuarterPosWeight]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by norm_num))

private lemma norm_rootedQuarterPosWeight (v : ℕ × ℕ) :
    ‖rootedQuarterPosWeight v‖ = (3 / 2 : ℝ) ^ (v.1 + v.2) := by
  rw [rootedQuarterPosWeight, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

private lemma rootedQuarterPosWeight_adj_bdd {v u : ℕ × ℕ}
    (hadj : rootedQuarterDigraph.Adj v u) :
    ‖rootedQuarterPosWeight v‖ ≤ 1 * ‖rootedQuarterPosWeight u‖ := by
  rw [norm_rootedQuarterPosWeight, norm_rootedQuarterPosWeight, one_mul]
  rw [rootedQuarterDigraph_adj] at hadj
  have hsum : v.1 + v.2 ≤ u.1 + u.2 := by rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega
  exact pow_le_pow_right₀ (by norm_num) hsum

private lemma rootedQuarterPosWeight_limsup_lt_two :
    Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖rootedQuarterPosWeight p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) < (2 : ℝ≥0∞) := by
  have hle : Filter.limsup
      (fun p : ℕ × ℕ ↦ ENNReal.ofReal (‖rootedQuarterPosWeight p‖ ^ (1 / ((p.1 + p.2 : ℕ) : ℝ))))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.atTop) ≤ ENNReal.ofReal (3 / 2) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk p hp ↦ ?_⟩
    subst hp
    have hpos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hk
    rw [norm_rootedQuarterPosWeight, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mul_one_div_cancel hpos.ne', Real.rpow_one]
  refine hle.trans_lt ?_
  have hlt : ENNReal.ofReal (3 / 2) < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  simpa using hlt

/-- Concrete positive witness on $G_\infty$ in $\ell^2$: for `μ (i, j) = (3 / 2) ^ (i + j)`, the
backward shift `B` is bounded and topologically mixing (hence weakly mixing and hypercyclic). -/
theorem exists_rootedQuarter_pos_isTopologicallyMixing_lp :
    ∃ B : WeightedLp rootedQuarterPosWeight rootedQuarterPosWeight_ne_zero 2 →L[ℂ]
        WeightedLp rootedQuarterPosWeight rootedQuarterPosWeight_ne_zero 2,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧
          Dynamics.IsHypercyclic B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedQuarter_lp_of_bdd (p := 2) hp
    (μ := rootedQuarterPosWeight) (hμ := rootedQuarterPosWeight_ne_zero) zero_lt_one
    fun _ _ hadj ↦ rootedQuarterPosWeight_adj_bdd hadj
  have hmix : Dynamics.IsTopologicallyMixing ⇑B :=
    rootedQuarter_isTopologicallyMixing_lp hp hB rootedQuarterPosWeight_limsup_lt_two
  have : TopologicalSpace.SeparableSpace
      (WeightedLp rootedQuarterPosWeight rootedQuarterPosWeight_ne_zero 2) :=
    separableSpace_weightedLp hp
  exact ⟨B, hB, hmix, hmix.isTopologicallyWeaklyMixing,
    hmix.isTopologicallyTransitive.isHypercyclic⟩

/-- Concrete positive witness on $G_\infty$ in $c_0$: for `μ (i, j) = (3 / 2) ^ (i + j)`, the
backward shift `B` is bounded and topologically mixing (hence weakly mixing and hypercyclic). -/
theorem exists_rootedQuarter_pos_isTopologicallyMixing_c0 :
    ∃ B : WeightedC0 rootedQuarterPosWeight rootedQuarterPosWeight_ne_zero →L[ℂ]
        WeightedC0 rootedQuarterPosWeight rootedQuarterPosWeight_ne_zero,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧
          Dynamics.IsHypercyclic B := by
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedQuarter_c0_of_bdd
    (μ := rootedQuarterPosWeight) (hμ := rootedQuarterPosWeight_ne_zero) zero_lt_one
    fun _ _ hadj ↦ rootedQuarterPosWeight_adj_bdd hadj
  have hmix : Dynamics.IsTopologicallyMixing ⇑B :=
    rootedQuarter_isTopologicallyMixing_c0 hB rootedQuarterPosWeight_limsup_lt_two
  exact ⟨B, hB, hmix, hmix.isTopologicallyWeaklyMixing,
    hmix.isTopologicallyTransitive.isHypercyclic⟩

/-- Critical exponential weight `(i, j) ↦ 2 ^ (i + j)` on $G_\infty$. -/
noncomputable def rootedQuarterCritWeight (v : ℕ × ℕ) : ℂ := (2 : ℂ) ^ (v.1 + v.2)

lemma rootedQuarterCritWeight_ne_zero (v : ℕ × ℕ) : rootedQuarterCritWeight v ≠ 0 := by
  dsimp only [rootedQuarterCritWeight]; exact pow_ne_zero _ (by norm_num)

private lemma norm_rootedQuarterCritWeight (v : ℕ × ℕ) :
    ‖rootedQuarterCritWeight v‖ = (2 : ℝ) ^ (v.1 + v.2) := by
  rw [rootedQuarterCritWeight, norm_pow]; norm_num

private lemma rootedQuarterCritWeight_adj_bdd {v u : ℕ × ℕ}
    (hadj : rootedQuarterDigraph.Adj v u) :
    ‖rootedQuarterCritWeight v‖ ≤ 1 * ‖rootedQuarterCritWeight u‖ := by
  rw [norm_rootedQuarterCritWeight, norm_rootedQuarterCritWeight, one_mul]
  rw [rootedQuarterDigraph_adj] at hadj
  have hsum : v.1 + v.2 ≤ u.1 + u.2 := by rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega
  exact pow_le_pow_right₀ (by norm_num) hsum

/-- Concrete critical witness on $G_\infty$ in $\ell^2$: for `μ (i, j) = 2 ^ (i + j)`, the
backward shift `B` is bounded yet not hypercyclic. -/
theorem exists_rootedQuarter_crit_not_isHypercyclic_lp :
    ∃ B : WeightedLp rootedQuarterCritWeight rootedQuarterCritWeight_ne_zero 2 →L[ℂ]
        WeightedLp rootedQuarterCritWeight rootedQuarterCritWeight_ne_zero 2,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        ¬ Dynamics.IsHypercyclic B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedQuarter_lp_of_bdd (p := 2) hp
    (μ := rootedQuarterCritWeight) (hμ := rootedQuarterCritWeight_ne_zero) zero_lt_one
    fun _ _ hadj ↦ rootedQuarterCritWeight_adj_bdd hadj
  refine ⟨B, hB, rootedQuarter_not_isHypercyclic_lp_of_nec (by norm_num) hp hB zero_lt_one
    fun i j ↦ ?_⟩
  rw [one_mul, norm_rootedQuarterCritWeight]

/-- Concrete critical witness on $G_\infty$ in $c_0$: for `μ (i, j) = 2 ^ (i + j)`, the backward
shift `B` is bounded yet not hypercyclic. -/
theorem exists_rootedQuarter_crit_not_isHypercyclic_c0 :
    ∃ B : WeightedC0 rootedQuarterCritWeight rootedQuarterCritWeight_ne_zero →L[ℂ]
        WeightedC0 rootedQuarterCritWeight rootedQuarterCritWeight_ne_zero,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        ¬ Dynamics.IsHypercyclic B := by
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedQuarter_c0_of_bdd
    (μ := rootedQuarterCritWeight) (hμ := rootedQuarterCritWeight_ne_zero) zero_lt_one
    fun _ _ hadj ↦ rootedQuarterCritWeight_adj_bdd hadj
  refine ⟨B, hB, rootedQuarter_not_isHypercyclic_c0 hB zero_lt_one fun i j ↦ ?_⟩
  rw [one_mul, norm_rootedQuarterCritWeight]

end QuarterWitnesses

end Papers.arxiv_2312_13934
