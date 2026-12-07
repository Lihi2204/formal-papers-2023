module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramona Anton, Nicolae Mihalache, and François
Vigneron, "A short ODE proof of the Fundamental Theorem of Algebra", arXiv:2304.03776 (v2),
https://arxiv.org/abs/2304.03776v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_03776.NewtonFlow
public import Papers.arxiv_2304_03776.PolynomialLoci

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# ODE Proof of the Fundamental Theorem of Algebra via the Continuous Newton Flow

This module completes the continuous Newton-flow ordinary differential equation proof of the
Fundamental Theorem of Algebra from `FTA.tex` (`arXiv:2304.03776v2`),
working under standard Lean axioms and without assuming algebraic closedness of $\mathbb{C}$:

1. **Sublevel trapping**: for every non-critical starting point $z \notin \mathrm{Crit}(P)$ and
   forward time $t \in [0, T(z))$, the Newton trajectory point $\varphi_z(t)$ lies in the compact
   polynomial sublevel set $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le |P(z)|\}$
   (`Papers.arxiv_2304_03776.newtonFlow_mem_newtonSublevel`).
2. **Finite-time blow-up to critical points and critical-value rays**: if $T(z) < \infty$ for
   $z \notin \mathrm{Crit}(P)$ and $0 < \deg P$, then $P(z) \ne 0$, a sequence of times
   $t_n \in [0, T(z))$ converging to $T(z)$ sends $\varphi_z(t_n)$ to a critical point
   $c \in \mathrm{Crit}(P)$ with $P(c) = e^{-T(z)} P(z) \ne 0$, and hence
   $\arg P(z) = \arg P(c) \in \arg(\mathcal{V}(P))$
   (`Papers.arxiv_2304_03776.eval_ne_zero_of_maximalNewtonTime_lt_top`,
   `Papers.arxiv_2304_03776.exists_tendsto_criticalPoints_of_maximalNewtonTime_lt_top`,
   `Papers.arxiv_2304_03776.arg_eval_mem_image_criticalValues_of_maximalNewtonTime_lt_top`).
3. **Global existence off critical-value rays and discrete orbit accumulation**: whenever
   $0 < \deg P$ and $\arg P(z_0) \notin \arg(\mathcal{V}(P))$, the maximal forward Newton horizon
   satisfies $T(z_0) = \infty$, and the integer-time orbit $(\varphi_{z_0}(n))_{n \in \mathbb{N}}$
   in $\mathcal{B}(z_0)$ admits a subsequence converging to a root $z_\ast \in \mathcal{Z}(P)$
   (`Papers.arxiv_2304_03776.maximalNewtonTime_eq_top_of_arg_eval_notMem_image_criticalValues`,
   `Papers.arxiv_2304_03776.exists_subseq_newtonFlow_nat_tendsto_newtonZeroSet`).
4. **The Fundamental Theorem of Algebra**: handling the immediate case $0 \in \mathcal{V}(P)$ and
   combining asymptotic ray selection outside $\arg(\mathcal{V}(P))$ with global Newton-flow
   accumulation otherwise shows that every non-constant complex polynomial $P \in \mathbb{C}[X]$
   admits a root in $\mathbb{C}$
   (`Papers.arxiv_2304_03776.exists_mem_newtonZeroSet_of_degree_pos`,
   `Papers.arxiv_2304_03776.exists_isRoot_of_degree_pos`,
   `Papers.arxiv_2304_03776.exists_isRoot_of_forall_ne_C`).
5. **Intended-domain regime witnesses on $X^2 + 1 \in \mathbb{C}[X]$**: concrete verification of
   infinite maximal Newton time $T(2i) = \infty$ off the critical-value ray and finite blow-up time
   $T(1) = \log 2 \in (0, \infty)$ ($e^{T(1)} = 2$) along the critical-value ray
   (`Papers.arxiv_2304_03776.maximalNewtonTime_X_sq_add_one_two_mul_I`,
   `Papers.arxiv_2304_03776.exists_maximalNewtonTime_X_sq_add_one_one`).

## Main declarations

- `Papers.arxiv_2304_03776.newtonFlow_mem_newtonSublevel`: forward sublevel confinement
  $\varphi_z(t) \in \mathcal{B}(z)$ for $z \notin \mathrm{Crit}(P)$ and $t \in [0, T(z))$.
- `Papers.arxiv_2304_03776.eval_ne_zero_of_maximalNewtonTime_lt_top`,
  `Papers.arxiv_2304_03776.exists_tendsto_criticalPoints_of_maximalNewtonTime_lt_top`,
  `Papers.arxiv_2304_03776.arg_eval_mem_image_criticalValues_of_maximalNewtonTime_lt_top`:
  finite-horizon non-vanishing, subsequential convergence of $\varphi_z(t_n)$ to $\mathrm{Crit}(P)$
  with nonzero limiting critical value, and inclusion $\arg P(z) \in \arg(\mathcal{V}(P))$.
- `Papers.arxiv_2304_03776.maximalNewtonTime_eq_top_of_arg_eval_notMem_image_criticalValues`,
  `Papers.arxiv_2304_03776.exists_subseq_newtonFlow_nat_tendsto_newtonZeroSet`: infinite forward
  existence off critical-value rays and subsequential convergence of
  $(\varphi_{z_0}(n))_{n \in \mathbb{N}}$ to $\mathcal{Z}(P)$.
- `Papers.arxiv_2304_03776.exists_mem_newtonZeroSet_of_degree_pos`,
  `Papers.arxiv_2304_03776.exists_isRoot_of_degree_pos`,
  `Papers.arxiv_2304_03776.exists_isRoot_of_forall_ne_C`: the Fundamental Theorem of Algebra for
  non-constant complex polynomials.
- `Papers.arxiv_2304_03776.maximalNewtonTime_X_sq_add_one_two_mul_I`,
  `Papers.arxiv_2304_03776.exists_maximalNewtonTime_X_sq_add_one_one`: non-degenerate
  global-existence and finite-time-blow-up witnesses on $X^2 + 1 \in \mathbb{C}[X]$.

## Source correspondence

- Specification file: `FTA.tex` (`arXiv:2304.03776v2`).
- Sublevel trapping of Newton trajectories (`\label{eq:Lyapunov}` discussion, lines 188–190):
  `Papers.arxiv_2304_03776.newtonFlow_mem_newtonSublevel`.
- Finite-time blow-up to $\mathrm{Crit}(P)$ and $\arg P(z) \in \arg(\mathcal{V}(P))$ (lines
  200–201): `Papers.arxiv_2304_03776.eval_ne_zero_of_maximalNewtonTime_lt_top`,
  `Papers.arxiv_2304_03776.exists_tendsto_criticalPoints_of_maximalNewtonTime_lt_top`,
  `Papers.arxiv_2304_03776.arg_eval_mem_image_criticalValues_of_maximalNewtonTime_lt_top`.
- Global existence for $\arg P(z_0) \notin \arg(\mathcal{V}(P))$ and accumulation of
  $(\varphi_{z_0}(n))_{n \in \mathbb{N}}$ at a root (lines 207–208):
  `Papers.arxiv_2304_03776.maximalNewtonTime_eq_top_of_arg_eval_notMem_image_criticalValues`,
  `Papers.arxiv_2304_03776.exists_subseq_newtonFlow_nat_tendsto_newtonZeroSet`.
- Main theorem, root existence for non-constant $P \in \mathbb{C}[X]$ (lines 192–209):
  `Papers.arxiv_2304_03776.exists_mem_newtonZeroSet_of_degree_pos`,
  `Papers.arxiv_2304_03776.exists_isRoot_of_degree_pos`,
  `Papers.arxiv_2304_03776.exists_isRoot_of_forall_ne_C`.
- Concrete dynamical regime benchmarks on $X^2 + 1 \in \mathbb{C}[X]$:
  `Papers.arxiv_2304_03776.maximalNewtonTime_X_sq_add_one_two_mul_I`,
  `Papers.arxiv_2304_03776.exists_maximalNewtonTime_X_sq_add_one_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03776

open Polynomial
open scoped ENNReal NNReal Polynomial Topology

/-! ### 1. Sublevel Trapping of Newton Trajectories -/

/-- For any complex polynomial $P \in \mathbb{C}[X]$, non-critical starting point
$z \notin \mathrm{Crit}(P)$, and time $t \ge 0$ with $\mathrm{ofReal}(t) < T(z)$, the Newton
trajectory point $\varphi_z(t)$ (`Papers.arxiv_2304_03776.newtonFlow`) belongs to the polynomial
sublevel set $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le |P(z)|\}$
(`Papers.arxiv_2304_03776.newtonSublevel`). -/
theorem newtonFlow_mem_newtonSublevel {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < maximalNewtonTime P z) :
    newtonFlow P z t ∈ newtonSublevel P z :=
  mem_newtonSublevel.mpr (norm_eval_newtonFlow_le hz ht0 ht)

/-! ### 2. Finite-Time Blow-Up to Critical Points and Critical-Value Rays -/

/-- If a non-critical starting point $z \notin \mathrm{Crit}(P)$ of $P \in \mathbb{C}[X]$ has finite
maximal forward Newton time $T(z) < \infty$ (`Papers.arxiv_2304_03776.maximalNewtonTime`), then
$P(z) \ne 0$. -/
theorem eval_ne_zero_of_maximalNewtonTime_lt_top {P : ℂ[X]} {z : ℂ} (hz : z ∉ P.criticalPoints)
    (hfin : maximalNewtonTime P z < ⊤) :
    P.eval z ≠ 0 := fun h0 ↦
  hfin.ne (maximalNewtonTime_eq_top_of_eval_eq_zero hz h0)

/-- Finite-time blow-up to a critical point: for every non-constant complex polynomial
$P \in \mathbb{C}[X]$ ($0 < \deg P$) and every $z \notin \mathrm{Crit}(P)$ with $T(z) < \infty$,
there exist $T > 0$ with $T(z) = \mathrm{ofReal}(T)$, a sequence $t : \mathbb{N} \to \mathbb{R}$ in
$[0, T)$ converging to $T$, and a critical point $c \in \mathrm{Crit}(P)$
(`Polynomial.criticalPoints`) such that $\varphi_z(t_n) \to c$, $P(c) = e^{-T} P(z)$, and
$P(c) \ne 0$. -/
theorem exists_tendsto_criticalPoints_of_maximalNewtonTime_lt_top {P : ℂ[X]} (hP : 0 < P.degree)
    {z : ℂ} (hz : z ∉ P.criticalPoints) (hfin : maximalNewtonTime P z < ⊤) :
    ∃ (T : ℝ) (t : ℕ → ℝ) (c : ℂ),
      0 < T ∧
        maximalNewtonTime P z = ENNReal.ofReal T ∧
          (∀ n, t n ∈ Set.Ico 0 T) ∧
            Filter.Tendsto t Filter.atTop (𝓝 T) ∧
              c ∈ P.criticalPoints ∧
                Filter.Tendsto (fun n ↦ newtonFlow P z (t n)) Filter.atTop (𝓝 c) ∧
                  P.eval c = (Real.exp (-T) : ℂ) * P.eval z ∧
                    P.eval c ≠ 0 := by
  obtain ⟨T, hTpos, hTeq, hexit⟩ :=
    exists_compact_exit_newtonFlow_of_maximalNewtonTime_lt_top hz hfin
  let s : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
  have hs_mem : ∀ n : ℕ, s n ∈ Set.Ico 0 T := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    refine ⟨sub_nonneg.mpr (div_le_self hTpos.le hn_ge_one), sub_lt_self T (div_pos hTpos hn_pos)⟩
  have hs_lt : ∀ n : ℕ, ENNReal.ofReal (s n) < maximalNewtonTime P z := fun n ↦ by
    rw [hTeq]
    exact (ENNReal.ofReal_lt_ofReal_iff hTpos).mpr (hs_mem n).2
  have hs_lim : Filter.Tendsto s Filter.atTop (𝓝 T) := by
    have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [s, sub_zero] using tendsto_const_nhds.sub hdiv
  have hs_sub : ∀ n : ℕ, newtonFlow P z (s n) ∈ newtonSublevel P z := fun n ↦
    newtonFlow_mem_newtonSublevel hz (hs_mem n).1 (hs_lt n)
  obtain ⟨c, _, ψ, hψ, hlim_flow⟩ := (isCompact_newtonSublevel hP z).tendsto_subseq hs_sub
  let t : ℕ → ℝ := fun n ↦ s (ψ n)
  have ht_mem : ∀ n : ℕ, t n ∈ Set.Ico 0 T := fun n ↦ hs_mem (ψ n)
  have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 T) := hs_lim.comp hψ.tendsto_atTop
  have hc_crit : c ∈ P.criticalPoints := by
    by_contra hc_not
    obtain ⟨ε, hε, hball_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_compl_criticalPoints P).mem_nhds hc_not)
    obtain ⟨t₀, ht₀, hout⟩ := hexit (Metric.closedBall c ε) (isCompact_closedBall c ε) hball_sub
    have hev_in : ∀ᶠ n : ℕ in Filter.atTop, newtonFlow P z (t n) ∈ Metric.closedBall c ε :=
      hlim_flow.eventually (Metric.closedBall_mem_nhds c hε)
    have hev_out : ∀ᶠ n : ℕ in Filter.atTop, newtonFlow P z (t n) ∉ Metric.closedBall c ε := by
      filter_upwards [ht_lim.eventually (Ioi_mem_nhds ht₀.2)] with n hn
      exact hout (t n) ⟨hn.le, (ht_mem n).2⟩
    obtain ⟨n, hn_in, hn_out⟩ := (hev_in.and hev_out).exists
    exact hn_out hn_in
  have heval_lim₁ :
      Filter.Tendsto (fun n ↦ P.eval (newtonFlow P z (t n))) Filter.atTop (𝓝 (P.eval c)) :=
    (P.continuous.tendsto c).comp hlim_flow
  have heval_lim₂ :
      Filter.Tendsto (fun n ↦ P.eval (newtonFlow P z (t n))) Filter.atTop
        (𝓝 ((Real.exp (-T) : ℂ) * P.eval z)) := by
    have hexp_lim :
        Filter.Tendsto (fun n ↦ (Real.exp (-t n) : ℂ) * P.eval z) Filter.atTop
          (𝓝 ((Real.exp (-T) : ℂ) * P.eval z)) :=
      ((Complex.continuous_ofReal.tendsto (Real.exp (-T))).comp
        ((Real.continuous_exp.tendsto (-T)).comp ht_lim.neg)).mul_const (P.eval z)
    refine hexp_lim.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    exact (eval_newtonFlow hz (ht_mem n).1 (hs_lt (ψ n))).symm
  have heval_eq : P.eval c = (Real.exp (-T) : ℂ) * P.eval z :=
    tendsto_nhds_unique heval_lim₁ heval_lim₂
  have heval_ne : P.eval c ≠ 0 := by
    rw [heval_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-T)).ne')
      (eval_ne_zero_of_maximalNewtonTime_lt_top hz hfin)
  exact ⟨T, t, c, hTpos, hTeq, ht_mem, ht_lim, hc_crit, hlim_flow, heval_eq, heval_ne⟩

/-- If $0 < \deg P$, $z \notin \mathrm{Crit}(P)$, and $T(z) < \infty$, then the evaluation argument
$\arg P(z)$ belongs to the critical-value argument set $\arg(\mathcal{V}(P))$
(`Polynomial.criticalValues`). -/
theorem arg_eval_mem_image_criticalValues_of_maximalNewtonTime_lt_top {P : ℂ[X]}
    (hP : 0 < P.degree) {z : ℂ} (hz : z ∉ P.criticalPoints)
    (hfin : maximalNewtonTime P z < ⊤) :
    Complex.arg (P.eval z) ∈ Complex.arg '' P.criticalValues ℂ := by
  obtain ⟨T, _, c, _, _, _, _, hc, _, heval, _⟩ :=
    exists_tendsto_criticalPoints_of_maximalNewtonTime_lt_top hP hz hfin
  have hz_eval : P.eval z = (Real.exp T : ℂ) * P.eval c := by
    calc
      P.eval z
          = ((Real.exp T : ℂ) * (Real.exp (-T) : ℂ)) * P.eval z := by
            rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              Complex.ofReal_one, one_mul]
      _ = (Real.exp T : ℂ) * ((Real.exp (-T) : ℂ) * P.eval z) := by ring
      _ = (Real.exp T : ℂ) * P.eval c := by rw [heval]
  have harg_eq : Complex.arg (P.eval z) = Complex.arg (P.eval c) := by
    rw [hz_eval, Complex.arg_real_mul (P.eval c) (Real.exp_pos T)]
  rw [harg_eq, ← image_eval_criticalPoints_eq_criticalValues_of_degree_pos hP]
  exact Set.mem_image_of_mem Complex.arg (Set.mem_image_of_mem P.eval hc)

/-! ### 3. Global Existence Off Critical-Value Rays and Discrete Orbit Accumulation -/

/-- Global forward existence off critical-value rays: for every non-constant complex polynomial
$P \in \mathbb{C}[X]$ ($0 < \deg P$) and every $z_0 \in \mathbb{C}$ satisfying
$\arg P(z_0) \notin \arg(\mathcal{V}(P))$, the maximal forward Newton existence time
(`Papers.arxiv_2304_03776.maximalNewtonTime`) is $T(z_0) = \infty$. -/
theorem maximalNewtonTime_eq_top_of_arg_eval_notMem_image_criticalValues {P : ℂ[X]}
    (hP : 0 < P.degree) {z₀ : ℂ}
    (harg : Complex.arg (P.eval z₀) ∉ Complex.arg '' P.criticalValues ℂ) :
    maximalNewtonTime P z₀ = ⊤ := by
  have hz₀ : z₀ ∉ P.criticalPoints :=
    notMem_criticalPoints_of_arg_eval_notMem_image_criticalValues hP harg
  by_contra hne
  exact harg
    (arg_eval_mem_image_criticalValues_of_maximalNewtonTime_lt_top hP hz₀
      (lt_top_iff_ne_top.mpr hne))

/-- Discrete-time accumulation at a root: if $0 < \deg P$, $z_0 \notin \mathrm{Crit}(P)$, and
$T(z_0) = \infty$, then the integer-time Newton orbit $(\varphi_{z_0}(n))_{n \in \mathbb{N}}$
(`Papers.arxiv_2304_03776.newtonFlow`) admits a strictly increasing subsequence
$\varphi : \mathbb{N} \to \mathbb{N}$ converging to a point $z_\ast \in \mathcal{B}(z_0) \cap
\mathcal{Z}(P)$ (`Papers.arxiv_2304_03776.newtonSublevel`,
`Papers.arxiv_2304_03776.newtonZeroSet`). -/
theorem exists_subseq_newtonFlow_nat_tendsto_newtonZeroSet {P : ℂ[X]} (hP : 0 < P.degree)
    {z₀ : ℂ} (hz₀ : z₀ ∉ P.criticalPoints) (htop : maximalNewtonTime P z₀ = ⊤) :
    ∃ (φ : ℕ → ℕ) (zStar : ℂ),
      StrictMono φ ∧
        zStar ∈ newtonSublevel P z₀ ∧
          zStar ∈ newtonZeroSet P ∧
            Filter.Tendsto (fun k ↦ newtonFlow P z₀ (φ k)) Filter.atTop (𝓝 zStar) := by
  have hlt : ∀ n : ℕ, ENNReal.ofReal (n : ℝ) < maximalNewtonTime P z₀ := fun n ↦ by
    rw [htop]
    exact ENNReal.ofReal_lt_top
  have hmem : ∀ n : ℕ, newtonFlow P z₀ n ∈ newtonSublevel P z₀ := fun n ↦
    newtonFlow_mem_newtonSublevel hz₀ (Nat.cast_nonneg n) (hlt n)
  obtain ⟨zStar, hzSub, φ, hφ, hlim⟩ := (isCompact_newtonSublevel hP z₀).tendsto_subseq hmem
  have heval_lim₁ :
      Filter.Tendsto (fun k ↦ P.eval (newtonFlow P z₀ (φ k))) Filter.atTop (𝓝 (P.eval zStar)) :=
    (P.continuous.tendsto zStar).comp hlim
  have heval_lim₂ :
      Filter.Tendsto (fun k ↦ P.eval (newtonFlow P z₀ (φ k))) Filter.atTop (𝓝 0) := by
    have hnat_top : Filter.Tendsto (fun k : ℕ ↦ (φ k : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    have hexp_zero :
        Filter.Tendsto (fun k : ℕ ↦ (Real.exp (-(φ k : ℝ)) : ℂ) * P.eval z₀)
          Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
        ((Complex.continuous_ofReal.tendsto 0).comp
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat_top)).mul_const (P.eval z₀)
    refine hexp_zero.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    exact (eval_newtonFlow hz₀ (Nat.cast_nonneg (φ k)) (hlt (φ k))).symm
  exact ⟨φ, zStar, hφ, hzSub, mem_newtonZeroSet.mpr (tendsto_nhds_unique heval_lim₁ heval_lim₂),
    hlim⟩

/-! ### 4. The Fundamental Theorem of Algebra via the Newton Flow -/

/-- Every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$) has non-empty zero
locus $\mathcal{Z}(P)$ (`Papers.arxiv_2304_03776.newtonZeroSet`). -/
theorem exists_mem_newtonZeroSet_of_degree_pos {P : ℂ[X]} (hP : 0 < P.degree) :
    ∃ z : ℂ, z ∈ newtonZeroSet P := by
  by_cases h0 : (0 : ℂ) ∈ P.criticalValues ℂ
  · obtain ⟨c, _, hc_zero⟩ :=
      (zero_mem_criticalValues_iff_exists_mem_criticalPoints_newtonZeroSet hP).mp h0
    exact ⟨c, hc_zero⟩
  · obtain ⟨z₀, hz₀, _, harg⟩ :=
      exists_notMem_criticalPoints_and_arg_eval_notMem_image_criticalValues hP
    have htop : maximalNewtonTime P z₀ = ⊤ :=
      maximalNewtonTime_eq_top_of_arg_eval_notMem_image_criticalValues hP harg
    obtain ⟨_, zStar, _, _, hzStar, _⟩ :=
      exists_subseq_newtonFlow_nat_tendsto_newtonZeroSet hP hz₀ htop
    exact ⟨zStar, hzStar⟩

/-- Fundamental Theorem of Algebra (degree form): every complex polynomial $P \in \mathbb{C}[X]$ of
positive degree ($0 < \deg P$) has at least one root (`Polynomial.IsRoot`) in $\mathbb{C}$. -/
theorem exists_isRoot_of_degree_pos {P : ℂ[X]} (hP : 0 < P.degree) :
    ∃ z : ℂ, P.IsRoot z := by
  obtain ⟨z, hz⟩ := exists_mem_newtonZeroSet_of_degree_pos hP
  exact ⟨z, mem_newtonZeroSet_iff_isRoot.mp hz⟩

/-- Fundamental Theorem of Algebra (non-constant form): every complex polynomial
$P \in \mathbb{C}[X]$ not equal to any constant polynomial $C(c)$ ($c \in \mathbb{C}$) has at least
one root (`Polynomial.IsRoot`) in $\mathbb{C}$. -/
theorem exists_isRoot_of_forall_ne_C {P : ℂ[X]} (hP : ∀ c : ℂ, P ≠ Polynomial.C c) :
    ∃ z : ℂ, P.IsRoot z :=
  exists_isRoot_of_degree_pos (degree_pos_iff_forall_ne_C.mpr hP)

/-! ### 5. Concrete Intended-Domain Dynamical Witnesses on $X^2 + 1 \in \mathbb{C}[X]$ -/

/-- Off the critical-value ray of $X^2 + 1 \in \mathbb{C}[X]$, the starting point $2i \in
\mathbb{C}$ satisfies $(X^2 + 1)(2i) = -3$ with $\arg(-3) = \pi \notin \arg(\{1\}) = \{0\}$, hence
has infinite maximal forward Newton existence time $T(2i) = \infty$
(`Papers.arxiv_2304_03776.maximalNewtonTime`). -/
theorem maximalNewtonTime_X_sq_add_one_two_mul_I :
    maximalNewtonTime (X ^ 2 + 1 : ℂ[X]) (2 * Complex.I) = ⊤ := by
  refine maximalNewtonTime_eq_top_of_arg_eval_notMem_image_criticalValues
    degree_X_sq_add_one_complex_pos ?_
  rw [criticalValues_X_sq_add_one_complex, Set.image_singleton, Complex.arg_one,
    Set.mem_singleton_iff]
  have heval : (X ^ 2 + 1 : ℂ[X]).eval (2 * Complex.I) = ((-3 : ℝ) : ℂ) := by
    simp only [eval_add, eval_pow, eval_X, eval_one, mul_pow, Complex.I_sq]
    norm_num
  rw [heval, Complex.arg_ofReal_of_neg (by norm_num : (-3 : ℝ) < 0)]
  exact Real.pi_ne_zero

private lemma isLocalForwardODESol_X_sq_add_one_one {S : ℝ} (hS0 : 0 ≤ S) (hS : Real.exp S < 2) :
    ODE.IsLocalForwardODESol (newtonVectorField (X ^ 2 + 1 : ℂ[X]))
      (X ^ 2 + 1 : ℂ[X]).criticalPointsᶜ 1 S
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.exp (-t) - 1) : ℂ)) := by
  let γ : ℝ → ℂ := fun t ↦ (Real.sqrt (2 * Real.exp (-t) - 1) : ℂ)
  have hrad_pos : ∀ {t : ℝ}, t ≤ S → 0 < 2 * Real.exp (-t) - 1 := fun {t} ht ↦ by
    have hexp_le : Real.exp t ≤ Real.exp S := Real.exp_le_exp.mpr ht
    have hexp_lt : Real.exp t < 2 := hexp_le.trans_lt hS
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlt_mul : Real.exp t * Real.exp (-t) < 2 * Real.exp (-t) :=
      mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-t))
    linarith
  rw [ODE.isLocalForwardODESol_iff]
  refine ⟨hS0, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [neg_zero, Real.exp_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one,
      Complex.ofReal_one]
  · rw [criticalPoints_X_sq_add_one_complex, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hrad_pos ht.2)).ne'
  · have hpos : 0 < 2 * Real.exp (-t) - 1 := hrad_pos ht.2
    let u : ℝ := Real.sqrt (2 * Real.exp (-t) - 1)
    have hu_sq : u ^ 2 = 2 * Real.exp (-t) - 1 := Real.sq_sqrt hpos.le
    have hd_inner :
        HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s) - 1) (-2 * Real.exp (-t)) t := by
      have hd := ((hasDerivAt_id' t).neg.exp.const_mul 2).sub_const 1
      exact hd.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
    have hd_γ : HasDerivAt γ (((-2 * Real.exp (-t)) / (2 * u) : ℝ) : ℂ) t :=
      (hd_inner.sqrt hpos.ne').ofReal_comp
    have hv_eq :
        newtonVectorField (X ^ 2 + 1 : ℂ[X]) (γ t) =
          (((-2 * Real.exp (-t)) / (2 * u) : ℝ) : ℂ) := by
      rw [newtonVectorField_apply]
      have heval_P : (X ^ 2 + 1 : ℂ[X]).eval (γ t) = ((2 * Real.exp (-t) : ℝ) : ℂ) := by
        have h1 : (X ^ 2 + 1 : ℂ[X]).eval (γ t) = ((u ^ 2 + 1 : ℝ) : ℂ) := by
          simp only [γ, u, eval_add, eval_pow, eval_X, eval_one, Complex.ofReal_add,
            Complex.ofReal_pow, Complex.ofReal_one]
        rw [h1, hu_sq]
        norm_num
      have heval_dP : (X ^ 2 + 1 : ℂ[X]).derivative.eval (γ t) = ((2 * u : ℝ) : ℂ) := by
        simp only [γ, u, derivative_add, derivative_X_pow, derivative_one, add_zero,
          Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_mul, eval_C, eval_X,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [heval_P, heval_dP]
      push_cast
      ring
    rw [hv_eq]
    exact hd_γ.hasDerivWithinAt

/-- On the critical-value ray of $X^2 + 1 \in \mathbb{C}[X]$, the starting point $1 \in \mathbb{C}$
has finite maximal forward Newton existence time $T(1) = \mathrm{ofReal}(T)$
(`Papers.arxiv_2304_03776.maximalNewtonTime`) for a real horizon $T > 0$ satisfying $e^T = 2$. -/
theorem exists_maximalNewtonTime_X_sq_add_one_one :
    ∃ T : ℝ, 0 < T ∧ Real.exp T = 2 ∧
      maximalNewtonTime (X ^ 2 + 1 : ℂ[X]) 1 = ENNReal.ofReal T := by
  let P : ℂ[X] := X ^ 2 + 1
  let T : ℝ := Real.log 2
  have hT_pos : 0 < T := Real.log_pos one_lt_two
  have hexpT : Real.exp T = 2 := Real.exp_log zero_lt_two
  have h1_not_crit : (1 : ℂ) ∉ P.criticalPoints := by
    rw [criticalPoints_X_sq_add_one_complex, Set.mem_singleton_iff]
    exact one_ne_zero
  refine ⟨T, hT_pos, hexpT, ?_⟩
  change maximalNewtonTime P 1 = ENNReal.ofReal T
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have heval := eval_newtonFlow h1_not_crit hT_pos.le hlt
    have hexp_neg : Real.exp (-T) = 2⁻¹ := by
      rw [Real.exp_neg, hexpT]
    have hP1 : P.eval 1 = 2 := by
      simp only [P, eval_add, eval_pow, eval_X, eval_one]
      norm_num
    have hPt : P.eval (newtonFlow P 1 T) = 1 := by
      rw [heval, hexp_neg, hP1]
      norm_num
    have hsq : (newtonFlow P 1 T) ^ 2 + 1 = 1 := by
      simpa only [P, eval_add, eval_pow, eval_X, eval_one] using hPt
    have hzero : newtonFlow P 1 T = 0 :=
      sq_eq_zero_iff.mp (add_right_cancel (hsq.trans (zero_add (1 : ℂ)).symm))
    have hcrit : newtonFlow P 1 T ∈ P.criticalPoints := by
      rw [criticalPoints_X_sq_add_one_complex, Set.mem_singleton_iff]
      exact hzero
    exact newtonFlow_notMem_criticalPoints h1_not_crit hT_pos.le hlt hcrit
  · by_contra! hgt
    lift maximalNewtonTime P 1 to ℝ≥0 using hgt.ne_top with q hq
    rw [← ENNReal.ofReal_coe_nnreal] at hgt
    have hq_lt : (q : ℝ) < T := (ENNReal.ofReal_lt_ofReal_iff hT_pos).mp hgt
    have hexp_q : Real.exp (q : ℝ) < 2 := by
      rw [← hexpT]
      exact Real.exp_lt_exp.mpr hq_lt
    have hlt_max :=
      (eqOn_newtonFlow_of_isLocalForwardODESol
        (isLocalForwardODESol_X_sq_add_one_one q.coe_nonneg hexp_q)).1
    rw [ENNReal.ofReal_coe_nnreal] at hlt_max
    exact (hq ▸ hlt_max).false

end Papers.arxiv_2304_03776
