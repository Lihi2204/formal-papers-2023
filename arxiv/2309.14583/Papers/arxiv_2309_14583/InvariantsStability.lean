module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "On the dynamic behavior of the network SIR epidemic model",
   arXiv:2309.14583v2, https://arxiv.org/abs/2309.14583v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14583.RankOneAggregate

/-!
# Invariants of Motion, Limit Equilibria, and Stability of the Rank-One Network SIR Model

This module formalizes Subsection 3.2 and Appendix B of Martina Alutto, Leonardo Cianfanelli,
Giacomo Como, and Fabio Fagnani, *On the dynamic behavior of the network SIR epidemic model*
(`arXiv:2309.14583v2`, `TCNS-Revision6.tex`): existence, uniqueness, boundary characterizations,
and continuity of the limiting weighted susceptible aggregate $\varphi(x, y)$ on the subcritical
domain $\mathcal{S} \setminus \{(x, \mathbf{0}) : \tilde{x} \ge \gamma\}$; the $n$ motion
invariants $h_i(x, y) = x_i \exp(-a_i(\bar{x} + \bar{y}) / \gamma)$; convergence of $x(t)$ as
$t \to +\infty$ to the limit map $\Phi(x(0), y(0))$ for all initial states in $\mathcal{S}$; and
Lyapunov stability of subcritical disease-free equilibria together with the
subcritical/supercritical stability dichotomy.

## Main declarations

* `Papers.arxiv_2309_14583.sirSubcriticalDomain`, `Papers.arxiv_2309_14583.sirFixedPointRHS`,
  `Papers.arxiv_2309_14583.existsUnique_sirFixedPoint_in_Icc`:
  domain $\mathcal{S} \setminus \{(x, \mathbf{0}) : \tilde{x} \ge \gamma\}$, fixed-point right-hand
  side $\sum_i b_i x_i \exp(a_i(\xi - \bar{x} - \bar{y}) / \gamma)$, and unique solvability in
  $[0, \bar{x}]$.
* `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_mem_Icc_and_eq`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_unique`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_eq_sirWeightedSusceptible_iff`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_eq_zero_iff`,
  `Papers.arxiv_2309_14583.continuousOn_sirLimitSusceptibleAgg`:
  limiting weighted susceptible aggregate $\varphi(x, y)$ and its fixed-point, boundary, and
  continuity properties.
* `Papers.arxiv_2309_14583.exists_counterexample_lemma_varphi_printed_rhs`,
  `Papers.arxiv_2309_14583.exists_two_fixedPoints_supercritical_equilibrium`: explicit `Fin 2`
  counterexamples for the printed right-hand side of `\eqref{eq:barx*}` and for non-uniqueness in
  $[0, \bar{x}]$ at supercritical disease-free equilibria.
* `Papers.arxiv_2309_14583.sirMotionInvariant`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirMotionInvariant`,
  `Papers.arxiv_2309_14583.sirMotionInvariant_eq_init`,
  `Papers.arxiv_2309_14583.susceptible_eq_sirMotionInvariant_mul_exp`:
  subpopulation motion invariants $h_i(x, y)$ and exact conservation along forward trajectories.
* `Papers.arxiv_2309_14583.sirLimitMap`,
  `Papers.arxiv_2309_14583.sirLimitMap_mem_sirEquilibriumSet`,
  `Papers.arxiv_2309_14583.sirLimitMap_le_susceptible`,
  `Papers.arxiv_2309_14583.tendsto_susceptible_sirLimitMap`,
  `Papers.arxiv_2309_14583.continuousOn_sirLimitMap`:
  asymptotic susceptible profile map $\Phi(x, y)$ and convergence $\lim_{t \to +\infty} x(t) =
  \Phi(x(0), y(0))$ across all $(x(0), y(0)) \in \mathcal{S}$.
* `Papers.arxiv_2309_14583.isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_lt`,
  `Papers.arxiv_2309_14583.not_isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_gt`,
  `Papers.arxiv_2309_14583.not_isLyapunovStable_of_sirEffectiveSusceptible_gt`,
  `Papers.arxiv_2309_14583.rankOne_stability_dichotomy`:
  Lyapunov stability for $\tilde{x}^* < \gamma$ and stability dichotomy for disease-free equilibria.

## Source correspondence

Corresponds to `arXiv:2309.14583v2` (`TCNS-Revision6.tex`, Subsection 3.2 and Appendix B):
* `\label{lemma:varphi}`, `\label{eq:barx*}`, and `\label{sec:proof-lemmavarphi}`:
  `Papers.arxiv_2309_14583.sirSubcriticalDomain`, `Papers.arxiv_2309_14583.sirFixedPointRHS`,
  `Papers.arxiv_2309_14583.existsUnique_sirFixedPoint_in_Icc`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_mem_Icc_and_eq`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_unique`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_eq_sirWeightedSusceptible_iff`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_eq_zero_iff`,
  `Papers.arxiv_2309_14583.continuousOn_sirLimitSusceptibleAgg`.
* `\label{theo:invariant}` (i) and `\label{eq:hi-def}`:
  `Papers.arxiv_2309_14583.sirMotionInvariant`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirMotionInvariant`,
  `Papers.arxiv_2309_14583.sirMotionInvariant_eq_init`,
  `Papers.arxiv_2309_14583.susceptible_eq_sirMotionInvariant_mul_exp`.
* `\label{theo:invariant}` (ii) and `\label{eq:limit}`: `Papers.arxiv_2309_14583.sirLimitMap`,
  `Papers.arxiv_2309_14583.sirLimitMap_mem_sirEquilibriumSet`,
  `Papers.arxiv_2309_14583.sirLimitMap_le_susceptible`,
  `Papers.arxiv_2309_14583.tendsto_susceptible_sirLimitMap`.
* `\label{theo:invariant}` (iii), `\label{stability-cond}`, and the concluding stability remark of
  Subsection 3.2:
  `Papers.arxiv_2309_14583.isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_lt`,
  `Papers.arxiv_2309_14583.not_isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_gt`,
  `Papers.arxiv_2309_14583.not_isLyapunovStable_of_sirEffectiveSusceptible_gt`,
  `Papers.arxiv_2309_14583.rankOne_stability_dichotomy`.

## Formalization notes

* In `\label{lemma:varphi}` (i) (`arXiv:2309.14583v2`, line 542), equation `\eqref{eq:barx*}`
  prints $x_i$ in place of $\xi$ inside the exponential, writing
  $\xi = \sum_{i=1}^n b_i x_i \exp(a_i (x_i - \bar{x} - \bar{y}) / \gamma)$, whereas Appendix B
  (`\label{sec:proof-lemmavarphi}`, lines 1208–1210) and the proof of `\label{theo:invariant}` (ii)
  (lines 623–626) use the fixed-point equation
  $\xi = \sum_{i=1}^n b_i x_i \exp(a_i (\xi - \bar{x} - \bar{y}) / \gamma)$
  (`Papers.arxiv_2309_14583.sirFixedPointRHS`). For the printed right-hand side, the solution can
  exceed $\bar{x}$ so that no solution exists in $[0, \bar{x}]$
  (`Papers.arxiv_2309_14583.exists_counterexample_lemma_varphi_printed_rhs`).
* `\label{theo:invariant}` (ii) (`arXiv:2309.14583v2`, lines 577–581) quantifies over all initial
  states $(x(0), y(0)) \in \mathcal{S}$, whereas `\label{lemma:varphi}` (i) defines $\varphi(x, y)$
  on $\mathcal{S} \setminus \{(x, \mathbf{0}) : \tilde{x} \ge \gamma\}$ because on
  $\{(x, \mathbf{0}) \in \mathcal{S} : \tilde{x} > \gamma\}$ the fixed-point equation admits two
  distinct solutions in $[0, \bar{x}]$
  (`Papers.arxiv_2309_14583.exists_two_fixedPoints_supercritical_equilibrium`).
  Setting $\varphi(x, \mathbf{0}) = \bar{x}$ across all disease-free states
  (`sirLimitSusceptibleAgg`) agrees with the unique root in $[0, \bar{x}]$ on
  $\mathcal{S} \setminus \{(x, \mathbf{0}) : \tilde{x} \ge \gamma\}$
  (`Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_mem_Icc_and_eq`,
  `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg_unique`) and yields
  $\lim_{t \to +\infty} x(t) = \Phi(x(0), y(0))$ for every $(x(0), y(0)) \in \mathcal{S}$
  (`Papers.arxiv_2309_14583.tendsto_susceptible_sirLimitMap`).
-/

@[expose] public section

open Filter Matrix Metric ODE Set
open scoped Topology

namespace Papers.arxiv_2309_14583

/-! ### 1. Limiting Weighted Susceptible Aggregate and Fixed-Point Equation -/

section FixedPointFunction

/-- Subcritical state-space domain
$\mathcal{S} \setminus \{(x, \mathbf{0}) : \tilde{x} \ge \gamma\}$ on which the fixed-point
equation for the limiting weighted susceptible aggregate admits a unique solution in
$[0, \bar{x}]$. -/
def sirSubcriticalDomain {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  sirStateSpace n \ {z | z.2 = 0 ∧ γ ≤ sirEffectiveSusceptible a b z.1}

/-- Defining equality for `Papers.arxiv_2309_14583.sirSubcriticalDomain`. -/
theorem sirSubcriticalDomain_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) :
    sirSubcriticalDomain a b γ =
      sirStateSpace n \ {z | z.2 = 0 ∧ γ ≤ sirEffectiveSusceptible a b z.1} := rfl

@[simp, grind =]
theorem mem_sirSubcriticalDomain_iff {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} :
    z ∈ sirSubcriticalDomain a b γ ↔
      z ∈ sirStateSpace n ∧ ¬ (z.2 = 0 ∧ γ ≤ sirEffectiveSusceptible a b z.1) := Iff.rfl

/-- Every state in `Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ` belongs to
`Papers.arxiv_2309_14583.sirStateSpace n`. -/
theorem sirSubcriticalDomain_subset_sirStateSpace {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) :
    sirSubcriticalDomain a b γ ⊆ sirStateSpace n :=
  fun _ hz ↦ hz.1

/-- Any state in `Papers.arxiv_2309_14583.sirStateSpace n` with nonzero infected fraction belongs to
`Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ`. -/
theorem mem_sirSubcriticalDomain_of_snd_ne_zero {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z ∈ sirStateSpace n) (hy : z.2 ≠ 0) :
    z ∈ sirSubcriticalDomain a b γ :=
  ⟨hz, fun h ↦ hy h.1⟩

/-- Any state in `Papers.arxiv_2309_14583.sirStateSpace n` with
`sirEffectiveSusceptible a b z.1 < γ` belongs to
`Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ`. -/
theorem mem_sirSubcriticalDomain_of_sirEffectiveSusceptible_lt {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z ∈ sirStateSpace n)
    (hlt : sirEffectiveSusceptible a b z.1 < γ) :
    z ∈ sirSubcriticalDomain a b γ :=
  ⟨hz, fun h ↦ hlt.not_ge h.2⟩

/-- Right-hand side $\sum_{i=1}^n b_i x_i \exp(a_i (\xi - \bar{x} - \bar{y}) / \gamma)$ of the
fixed-point equation for the limiting weighted susceptible aggregate. -/
noncomputable def sirFixedPointRHS {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (ξ : ℝ) : ℝ :=
  ∑ i, b i * z.1 i *
    Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)

/-- Defining equality for `Papers.arxiv_2309_14583.sirFixedPointRHS`. -/
theorem sirFixedPointRHS_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (ξ : ℝ) :
    sirFixedPointRHS a b γ z ξ =
      ∑ i, b i * z.1 i *
        Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ) := rfl

@[simp, grind =]
theorem sirFixedPointRHS_apply {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (ξ : ℝ) :
    sirFixedPointRHS a b γ z ξ =
      ∑ i, b i * z.1 i *
        Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ) := rfl

private lemma continuous_sirFixedPointRHS_uncurry {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) :
    Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ sirFixedPointRHS a b γ p.1 p.2) := by
  have h2 : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      sirWeightedSusceptible b p.1.1) :=
    (continuous_sirWeightedSusceptible b).comp (continuous_fst.comp continuous_fst)
  have h3 : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      sirWeightedInfected b p.1.2) :=
    (continuous_sirWeightedInfected b).comp (continuous_snd.comp continuous_fst)
  simp_rw [sirFixedPointRHS_def]
  fun_prop

private lemma hasDerivAt_sirFixedPointRHS_sub {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (ξ : ℝ) :
    HasDerivAt (fun u ↦ sirFixedPointRHS a b γ z u - u)
      ((∑ i, b i * z.1 i * (a i / γ) *
        Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)) - 1)
      ξ := by
  have hsum : HasDerivAt (fun u ↦ sirFixedPointRHS a b γ z u)
      (∑ i, b i * z.1 i * (a i / γ) *
        Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)) ξ := by
    simp_rw [sirFixedPointRHS_def]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt
        (fun u ↦ a i * (u - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)
        (a i / γ) ξ := by
      have hd := (((hasDerivAt_id ξ).sub_const (sirWeightedSusceptible b z.1)).sub_const
        (sirWeightedInfected b z.2)).const_mul (a i) |>.div_const γ
      exact hd.congr_deriv (by ring)
    exact (hlin.exp.const_mul (b i * z.1 i)).congr_deriv (by ring)
  exact hsum.sub (hasDerivAt_id ξ)

private lemma strictMono_deriv_sirFixedPointRHS_sub {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hx_nn : ∀ i, 0 ≤ z.1 i) (hx_ne : z.1 ≠ 0) :
    StrictMono (fun ξ ↦ (∑ i, b i * z.1 i * (a i / γ) *
      Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 -
        sirWeightedInfected b z.2) / γ)) - 1) := by
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hx_ne
  have hj₀_pos : 0 < z.1 j₀ := lt_of_le_of_ne (hx_nn j₀) hj₀_ne.symm
  let g' : ℝ → ℝ := fun ξ ↦ (∑ i, b i * z.1 i * (a i / γ) *
    Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)) - 1
  have hg'_deriv : ∀ ξ, HasDerivAt g'
      (∑ i, b i * z.1 i * (a i / γ) ^ 2 *
        Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)) ξ := by
    intro ξ
    have hsum : HasDerivAt (fun u ↦ ∑ i, b i * z.1 i * (a i / γ) *
        Real.exp (a i * (u - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ))
        (∑ i, b i * z.1 i * (a i / γ) ^ 2 *
          Real.exp (a i * (ξ - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)) ξ :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hlin : HasDerivAt
            (fun u ↦ a i * (u - sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)
            (a i / γ) ξ := by
          have hd := (((hasDerivAt_id ξ).sub_const (sirWeightedSusceptible b z.1)).sub_const
            (sirWeightedInfected b z.2)).const_mul (a i) |>.div_const γ
          exact hd.congr_deriv (by ring)
        exact (hlin.exp.const_mul (b i * z.1 i * (a i / γ))).congr_deriv (by ring)
    simpa only [g', sub_zero] using hsum.sub_const 1
  refine strictMono_of_deriv_pos fun ξ ↦ ?_
  rw [(hg'_deriv ξ).deriv]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hb i).le (hx_nn i)) (sq_nonneg _))
      (Real.exp_pos _).le
  · exact mul_pos (mul_pos (mul_pos (hb j₀) hj₀_pos) (sq_pos_of_pos (div_pos (ha j₀) hγ)))
      (Real.exp_pos _)

private lemma sirFixedPointRHS_pos_of_ne_zero {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hb : ∀ i, 0 < b i)
    (hx_nn : ∀ i, 0 ≤ z.1 i) (hx_ne : z.1 ≠ 0) (ξ : ℝ) :
    0 < sirFixedPointRHS a b γ z ξ := by
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hx_ne
  have hj₀_pos : 0 < z.1 j₀ := lt_of_le_of_ne (hx_nn j₀) hj₀_ne.symm
  rw [sirFixedPointRHS_def]
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (mul_nonneg (hb i).le (hx_nn i)) (Real.exp_pos _).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos (hb j₀) hj₀_pos) (Real.exp_pos _)⟩

private lemma sirFixedPointRHS_lt_sirWeightedSusceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hx_nn : ∀ i, 0 ≤ z.1 i) (hy_nn : ∀ i, 0 ≤ z.2 i) (hx_ne : z.1 ≠ 0) (hy_ne : z.2 ≠ 0) :
    sirFixedPointRHS a b γ z (sirWeightedSusceptible b z.1) <
      sirWeightedSusceptible b z.1 := by
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hx_ne
  have hj₀_pos : 0 < z.1 j₀ := lt_of_le_of_ne (hx_nn j₀) hj₀_ne.symm
  have hyBar_pos : 0 < sirWeightedInfected b z.2 :=
    sirWeightedInfected_pos_of_ne_zero hb hy_nn hy_ne
  rw [sirFixedPointRHS_def]
  conv_rhs => rw [sirWeightedSusceptible_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · have hexp_le : Real.exp
        (a i * (sirWeightedSusceptible b z.1 - sirWeightedSusceptible b z.1 -
          sirWeightedInfected b z.2) / γ) ≤ 1 := by
      rw [sub_self, zero_sub, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (ha i).le (neg_nonpos.mpr hyBar_pos.le)) hγ.le
    exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (hb i).le (hx_nn i))).trans_eq (mul_one _)
  · have hexp_lt : Real.exp
        (a j₀ * (sirWeightedSusceptible b z.1 - sirWeightedSusceptible b z.1 -
          sirWeightedInfected b z.2) / γ) < 1 := by
      rw [sub_self, zero_sub, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (ha j₀) (neg_neg_of_pos hyBar_pos)) hγ
    exact (mul_lt_mul_of_pos_left hexp_lt (mul_pos (hb j₀) hj₀_pos)).trans_eq (mul_one _)

/-- **Existence and uniqueness of the limiting susceptible aggregate**: for positive vectors
`a > 0` and `b > 0`, recovery rate `0 < γ`, and any state `z ∈ sirSubcriticalDomain a b γ`, the
fixed-point equation `ξ = sirFixedPointRHS a b γ z ξ` admits a unique solution `ξ` in
`[0, sirWeightedSusceptible b z.1]`. -/
theorem existsUnique_sirFixedPoint_in_Icc {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz : z ∈ sirSubcriticalDomain a b γ) :
    ∃! ξ, ξ ∈ Icc 0 (sirWeightedSusceptible b z.1) ∧ ξ = sirFixedPointRHS a b γ z ξ := by
  have hzS : z ∈ sirStateSpace n := hz.1
  have hx_nn : ∀ i, 0 ≤ z.1 i := susceptible_nonneg_of_mem_sirStateSpace hzS
  have hy_nn : ∀ i, 0 ≤ z.2 i := infected_nonneg_of_mem_sirStateSpace hzS
  by_cases hx0 : z.1 = 0
  · refine ⟨0, ⟨?_, ?_⟩, fun ξ ⟨hξ_mem, _⟩ ↦ ?_⟩
    · simp [hx0]
    · simp [hx0]
    · simp only [hx0, sirWeightedSusceptible_zero_right, Icc_self, mem_singleton_iff] at hξ_mem
      exact hξ_mem
  · let xBar : ℝ := sirWeightedSusceptible b z.1
    have hxBar_pos : 0 < xBar := sirWeightedSusceptible_pos_of_ne_zero hb hx_nn hx0
    let g : ℝ → ℝ := fun ξ ↦ sirFixedPointRHS a b γ z ξ - ξ
    let g' : ℝ → ℝ := fun ξ ↦ (∑ i, b i * z.1 i * (a i / γ) *
      Real.exp (a i * (ξ - xBar - sirWeightedInfected b z.2) / γ)) - 1
    have hg_deriv : ∀ ξ, HasDerivAt g (g' ξ) ξ :=
      fun ξ ↦ hasDerivAt_sirFixedPointRHS_sub a b γ z ξ
    have hg_diff : Differentiable ℝ g := fun ξ ↦ (hg_deriv ξ).differentiableAt
    have hg'_mono : StrictMono g' :=
      strictMono_deriv_sirFixedPointRHS_sub ha hb hγ hx_nn hx0
    have hroot_iff : ∀ ξ, ξ = sirFixedPointRHS a b γ z ξ ↔ g ξ = 0 := fun ξ ↦ by
      dsimp [g]
      constructor <;> intro h <;> linarith
    by_cases hy0 : z.2 = 0
    · have htilde_lt : sirEffectiveSusceptible a b z.1 < γ := by
        by_contra hge
        exact hz.2 ⟨hy0, not_lt.mp hge⟩
      have hg_xBar : g xBar = 0 := by
        dsimp [g, xBar]
        rw [hy0, sirWeightedInfected_zero_right]
        simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
        rw [← sirWeightedSusceptible_def, sub_self]
      have hg'_xBar : g' xBar < 0 := by
        dsimp [g', xBar]
        rw [hy0, sirWeightedInfected_zero_right]
        simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
        have hsum_eq : ∑ i, b i * z.1 i * (a i / γ) = sirEffectiveSusceptible a b z.1 / γ := by
          rw [sirEffectiveSusceptible_def, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_eq]
        have hdiv : sirEffectiveSusceptible a b z.1 / γ < 1 := (div_lt_one hγ).mpr htilde_lt
        linarith
      have hanti : StrictAntiOn g (Iic xBar) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic xBar)
          hg_diff.continuous.continuousOn
          (f' := g') (fun ξ _ ↦ (hg_deriv ξ).hasDerivWithinAt) (fun ξ hξ ↦ ?_)
        rw [interior_Iic, mem_Iio] at hξ
        exact (hg'_mono hξ).trans hg'_xBar
      refine ⟨xBar, ⟨⟨hxBar_pos.le, le_rfl⟩, (hroot_iff xBar).mpr hg_xBar⟩,
        fun ξ ⟨hξ_mem, hξ_eq⟩ ↦ ?_⟩
      have hgξ : g ξ = 0 := (hroot_iff ξ).mp hξ_eq
      exact hanti.injOn hξ_mem.2 le_rfl (hgξ.trans hg_xBar.symm)
    · have hg0_pos : 0 < g 0 := by
        simpa only [g, sub_zero] using sirFixedPointRHS_pos_of_ne_zero hb hx_nn hx0 0
      have hg_xBar_neg : g xBar < 0 :=
        sub_neg.mpr (sirFixedPointRHS_lt_sirWeightedSusceptible ha hb hγ hx_nn hy_nn hx0 hy0)
      obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := intermediate_value_Icc' hxBar_pos.le
        hg_diff.continuous.continuousOn ⟨hg_xBar_neg.le, hg0_pos.le⟩
      have huniq_zero : ∀ u v, u ∈ Icc 0 xBar → v ∈ Icc 0 xBar → u < v →
          g u = 0 → g v = 0 → False := by
        intro u v _ hv huv hgu hgv
        have hv_lt : v < xBar := lt_of_le_of_ne hv.2 fun hv_eq ↦ by
          rw [hv_eq] at hgv
          exact hg_xBar_neg.ne hgv
        obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g g' huv
          hg_diff.continuous.continuousOn (fun x _ ↦ hg_deriv x)
        obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g g' hv_lt
          hg_diff.continuous.continuousOn (fun x _ ↦ hg_deriv x)
        have hc₁_zero : g' c₁ = 0 := by
          rw [hc₁_eq, hgv, hgu, sub_self, zero_div]
        have hc₂_neg : g' c₂ < 0 := by
          rw [hc₂_eq, hgv, sub_zero]
          exact div_neg_of_neg_of_pos hg_xBar_neg (sub_pos.mpr hv_lt)
        have hlt_g' : g' c₁ < g' c₂ := hg'_mono (hc₁_mem.2.trans hc₂_mem.1)
        linarith
      refine ⟨ξ₀, ⟨hξ₀_mem, (hroot_iff ξ₀).mpr hξ₀_eq⟩, fun ξ ⟨hξ_mem, hξ_eq⟩ ↦ ?_⟩
      have hgξ : g ξ = 0 := (hroot_iff ξ).mp hξ_eq
      rcases lt_trichotomy ξ ξ₀ with hlt | rfl | hgt
      · exact False.elim (huniq_zero ξ ξ₀ hξ_mem hξ₀_mem hlt hgξ hξ₀_eq)
      · rfl
      · exact False.elim (huniq_zero ξ₀ ξ hξ₀_mem hξ_mem hgt hξ₀_eq hgξ)

/-- Limiting weighted susceptible aggregate $\varphi(x, y)$ of the rank-one network SIR model:
equal to $\bar{x}$ on disease-free states $y = \mathbf{0}$, and equal to the unique solution in
$[0, \bar{x}]$ of $\xi = \sum_{i=1}^n b_i x_i \exp(a_i (\xi - \bar{x} - \bar{y}) / \gamma)$ on
`sirSubcriticalDomain a b γ` (defaulting to `0` outside the valid parameter and state
domain). -/
noncomputable def sirLimitSusceptibleAgg {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := by
  classical
  exact if z.2 = 0 then sirWeightedSusceptible b z.1
    else if h : (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ 0 < γ ∧ z ∈ sirSubcriticalDomain a b γ then
      Classical.choose (existsUnique_sirFixedPoint_in_Icc h.1 h.2.1 h.2.2.1 h.2.2.2).exists
    else 0

/-- Defining equality for `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg`. -/
theorem sirLimitSusceptibleAgg_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    sirLimitSusceptibleAgg a b γ z = by
      classical
      exact if z.2 = 0 then sirWeightedSusceptible b z.1
        else if h : (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ 0 < γ ∧ z ∈ sirSubcriticalDomain a b γ then
          Classical.choose (existsUnique_sirFixedPoint_in_Icc h.1 h.2.1 h.2.2.1 h.2.2.2).exists
        else 0 := rfl

/-- On any state with zero infected fraction `z.2 = 0`,
`Papers.arxiv_2309_14583.sirLimitSusceptibleAgg a b γ z` equals
`Papers.arxiv_2309_14583.sirWeightedSusceptible b z.1`. -/
theorem sirLimitSusceptibleAgg_of_snd_eq_zero {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    {z : (Fin n → ℝ) × (Fin n → ℝ)} (hz : z.2 = 0) :
    sirLimitSusceptibleAgg a b γ z = sirWeightedSusceptible b z.1 := by
  classical
  rw [sirLimitSusceptibleAgg_def, ite_eq_left hz]

@[simp, grind =]
theorem sirLimitSusceptibleAgg_zero_right {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) (x : Fin n → ℝ) :
    sirLimitSusceptibleAgg a b γ (x, 0) = sirWeightedSusceptible b x :=
  sirLimitSusceptibleAgg_of_snd_eq_zero a b γ rfl

/-- For every state `z ∈ sirStateSpace n` (both subcritical and supercritical),
`Papers.arxiv_2309_14583.sirLimitSusceptibleAgg a b γ z` lies in
`[0, sirWeightedSusceptible b z.1]` and satisfies the
fixed-point equation `ξ = sirFixedPointRHS a b γ z ξ`. -/
theorem sirLimitSusceptibleAgg_mem_Icc_and_eq_of_mem_sirStateSpace {n : ℕ} {a b : Fin n → ℝ}
    {γ : ℝ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ) (hz : z ∈ sirStateSpace n) :
    sirLimitSusceptibleAgg a b γ z ∈ Icc 0 (sirWeightedSusceptible b z.1) ∧
      sirLimitSusceptibleAgg a b γ z =
        sirFixedPointRHS a b γ z (sirLimitSusceptibleAgg a b γ z) := by
  classical
  by_cases hy0 : z.2 = 0
  · rw [sirLimitSusceptibleAgg_of_snd_eq_zero a b γ hy0]
    refine ⟨⟨sirWeightedSusceptible_nonneg (fun i ↦ (hb i).le)
      (susceptible_nonneg_of_mem_sirStateSpace hz), le_rfl⟩, ?_⟩
    rw [sirFixedPointRHS_def, hy0, sirWeightedInfected_zero_right]
    simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one,
      sirWeightedSusceptible_def]
  · have hsub : z ∈ sirSubcriticalDomain a b γ := mem_sirSubcriticalDomain_of_snd_ne_zero hz hy0
    have hcond : (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ 0 < γ ∧ z ∈ sirSubcriticalDomain a b γ :=
      ⟨ha, hb, hγ, hsub⟩
    rw [sirLimitSusceptibleAgg_def, ite_eq_right hy0, dite_eq_left hcond]
    exact Classical.choose_spec (existsUnique_sirFixedPoint_in_Icc ha hb hγ hsub).exists

/-- On `Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ`,
`Papers.arxiv_2309_14583.sirLimitSusceptibleAgg a b γ z` belongs to
`[0, sirWeightedSusceptible b z.1]` and satisfies the fixed-point equation
`ξ = sirFixedPointRHS a b γ z ξ`. -/
theorem sirLimitSusceptibleAgg_mem_Icc_and_eq {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz : z ∈ sirSubcriticalDomain a b γ) :
    sirLimitSusceptibleAgg a b γ z ∈ Icc 0 (sirWeightedSusceptible b z.1) ∧
      sirLimitSusceptibleAgg a b γ z =
        sirFixedPointRHS a b γ z (sirLimitSusceptibleAgg a b γ z) :=
  sirLimitSusceptibleAgg_mem_Icc_and_eq_of_mem_sirStateSpace ha hb hγ hz.1

/-- Uniqueness characterization of `Papers.arxiv_2309_14583.sirLimitSusceptibleAgg` on
`Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ`: any solution of
`ξ = sirFixedPointRHS a b γ z ξ` in
`[0, sirWeightedSusceptible b z.1]` equals `sirLimitSusceptibleAgg a b γ z`. -/
theorem sirLimitSusceptibleAgg_unique {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)} {ξ : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz : z ∈ sirSubcriticalDomain a b γ)
    (hξ_mem : ξ ∈ Icc 0 (sirWeightedSusceptible b z.1))
    (hξ_eq : ξ = sirFixedPointRHS a b γ z ξ) :
    ξ = sirLimitSusceptibleAgg a b γ z :=
  (existsUnique_sirFixedPoint_in_Icc ha hb hγ hz).unique ⟨hξ_mem, hξ_eq⟩
    (sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hz)

/-- **Upper-endpoint characterization**: for `z ∈ sirSubcriticalDomain a b γ`,
`sirLimitSusceptibleAgg a b γ z = sirWeightedSusceptible b z.1` if and only if
`z.2 = 0 ∨ z.1 = 0`. -/
theorem sirLimitSusceptibleAgg_eq_sirWeightedSusceptible_iff {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz : z ∈ sirSubcriticalDomain a b γ) :
    sirLimitSusceptibleAgg a b γ z = sirWeightedSusceptible b z.1 ↔ z.2 = 0 ∨ z.1 = 0 := by
  have ⟨hmem, heq⟩ := sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hz
  constructor
  · intro htop
    by_contra hneither
    push Not at hneither
    obtain ⟨hy_ne, hx_ne⟩ := hneither
    rw [htop] at heq
    exact (sirFixedPointRHS_lt_sirWeightedSusceptible ha hb hγ
      (susceptible_nonneg_of_mem_sirStateSpace hz.1)
      (infected_nonneg_of_mem_sirStateSpace hz.1) hx_ne hy_ne).ne' heq
  · rintro (hy0 | hx0)
    · exact sirLimitSusceptibleAgg_of_snd_eq_zero a b γ hy0
    · rw [hx0, sirWeightedSusceptible_zero_right] at hmem ⊢
      exact le_antisymm hmem.2 hmem.1

/-- **Lower-endpoint characterization**: for `z ∈ sirSubcriticalDomain a b γ`,
`sirLimitSusceptibleAgg a b γ z = 0` if and only if `z.1 = 0`. -/
theorem sirLimitSusceptibleAgg_eq_zero_iff {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz : z ∈ sirSubcriticalDomain a b γ) :
    sirLimitSusceptibleAgg a b γ z = 0 ↔ z.1 = 0 := by
  have ⟨hmem, heq⟩ := sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hz
  constructor
  · intro hzero
    by_contra hx_ne
    rw [hzero] at heq
    exact (sirFixedPointRHS_pos_of_ne_zero hb
      (susceptible_nonneg_of_mem_sirStateSpace hz.1) hx_ne 0).ne' heq.symm
  · intro hx0
    rw [hx0, sirWeightedSusceptible_zero_right] at hmem
    exact le_antisymm hmem.2 hmem.1

/-- **Continuity on the subcritical domain**: for `a > 0`, `b > 0`, and `0 < γ`,
`Papers.arxiv_2309_14583.sirLimitSusceptibleAgg a b γ` is continuous on
`Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ`. -/
theorem continuousOn_sirLimitSusceptibleAgg {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ) :
    ContinuousOn (sirLimitSusceptibleAgg a b γ) (sirSubcriticalDomain a b γ) := by
  intro z₀ hz₀
  rw [ContinuousWithinAt]
  let B : ℝ := ∑ i, b i
  have hmem_compact : ∀ᶠ w in 𝓝[sirSubcriticalDomain a b γ] z₀,
      sirLimitSusceptibleAgg a b γ w ∈ Icc 0 B := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have ⟨hw_icc, _⟩ := sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hw
    refine ⟨hw_icc.1, hw_icc.2.trans ?_⟩
    rw [sirWeightedSusceptible_def]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (susceptible_le_one_of_mem_sirStateSpace hw.1 i)
        (hb i).le).trans_eq (mul_one _)
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem_compact ?_
  intro ξ _ hpt
  obtain ⟨U, hU_le, hU_lim⟩ := mapClusterPt_iff_ultrafilter.mp hpt
  have hw_dom : ∀ᶠ w in (U : Filter ((Fin n → ℝ) × (Fin n → ℝ))),
      w ∈ sirSubcriticalDomain a b γ := hU_le self_mem_nhdsWithin
  have hw_lim : Tendsto id (U : Filter ((Fin n → ℝ) × (Fin n → ℝ))) (𝓝 z₀) :=
    hU_le.trans nhdsWithin_le_nhds
  have hxBar_lim : Tendsto (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirWeightedSusceptible b w.1)
      (U : Filter ((Fin n → ℝ) × (Fin n → ℝ))) (𝓝 (sirWeightedSusceptible b z₀.1)) :=
    (((continuous_sirWeightedSusceptible b).comp continuous_fst).tendsto z₀).comp hw_lim
  have hξ_nonneg : 0 ≤ ξ := ge_of_tendsto hU_lim (by
    filter_upwards [hw_dom] with w hw
    exact (sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hw).1.1)
  have hξ_le : ξ ≤ sirWeightedSusceptible b z₀.1 := le_of_tendsto_of_tendsto hU_lim hxBar_lim (by
    filter_upwards [hw_dom] with w hw
    exact (sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hw).1.2)
  have hrhs_lim : Tendsto
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦
        sirFixedPointRHS a b γ w (sirLimitSusceptibleAgg a b γ w))
      (U : Filter ((Fin n → ℝ) × (Fin n → ℝ))) (𝓝 (sirFixedPointRHS a b γ z₀ ξ)) := by
    have hpair : Tendsto (fun w ↦ (w, sirLimitSusceptibleAgg a b γ w))
        (U : Filter ((Fin n → ℝ) × (Fin n → ℝ))) (𝓝 (z₀, ξ)) :=
      hw_lim.prodMk_nhds hU_lim
    exact ((continuous_sirFixedPointRHS_uncurry a b γ).tendsto (z₀, ξ)).comp hpair
  have hU_rhs : Tendsto (sirLimitSusceptibleAgg a b γ)
      (U : Filter ((Fin n → ℝ) × (Fin n → ℝ))) (𝓝 (sirFixedPointRHS a b γ z₀ ξ)) :=
    hrhs_lim.congr' (by
      filter_upwards [hw_dom] with w hw
      exact (sirLimitSusceptibleAgg_mem_Icc_and_eq ha hb hγ hw).2.symm)
  have hξ_eq : ξ = sirFixedPointRHS a b γ z₀ ξ := tendsto_nhds_unique hU_lim hU_rhs
  exact sirLimitSusceptibleAgg_unique ha hb hγ hz₀ ⟨hξ_nonneg, hξ_le⟩ hξ_eq

/-- **Counterexample for the non-fixed-point exponential expression**: on `Fin 2` with
`a = ![1, 1]`, `b = ![1 / 4, 1 / 4]`, `γ = 1`, and `z = (![1, 1], ![0, 0])`, all positivity and
subcritical-domain assumptions hold (`z ∈ sirSubcriticalDomain a b γ`), yet no `ξ` in
`[0, sirWeightedSusceptible b z.1]` equals the expression
`∑ i, b i * z.1 i * exp (a i * (z.1 i - x̄ - ȳ) / γ)` where `z.1 i` replaces `ξ` inside the
exponential. -/
theorem exists_counterexample_lemma_varphi_printed_rhs :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let γ : ℝ := 1
    let z : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 1], ![0, 0])
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ 0 < γ ∧ z ∈ sirSubcriticalDomain a b γ ∧
      ¬ ∃ ξ ∈ Icc 0 (sirWeightedSusceptible b z.1),
        ξ = ∑ i, b i * z.1 i *
          Real.exp (a i * (z.1 i - sirWeightedSusceptible b z.1 -
            sirWeightedInfected b z.2) / γ) := by
  intro a b γ z
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hzS : z ∈ sirStateSpace 2 := by
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> norm_num [z]
    · fin_cases i <;> norm_num [z]
    · fin_cases i <;> norm_num [z]
  have hxBar : sirWeightedSusceptible b z.1 = 1 / 2 := by
    rw [sirWeightedSusceptible_def, Fin.sum_univ_two]
    norm_num [b, z]
  have hyBar : sirWeightedInfected b z.2 = 0 := by
    rw [sirWeightedInfected_def, Fin.sum_univ_two]
    norm_num [b, z]
  have htilde : sirEffectiveSusceptible a b z.1 < γ := by
    rw [sirEffectiveSusceptible_def, Fin.sum_univ_two]
    norm_num [a, b, γ, z]
  refine ⟨ha, hb, zero_lt_one,
    mem_sirSubcriticalDomain_of_sirEffectiveSusceptible_lt hzS htilde, ?_⟩
  rintro ⟨ξ, hξ_mem, hξ_eq⟩
  rw [hxBar] at hξ_mem hξ_eq
  rw [hyBar, Fin.sum_univ_two] at hξ_eq
  simp only [a, b, γ, z, Matrix.cons_val_zero, Matrix.cons_val_one] at hξ_eq
  have hexp_gt : 1 < Real.exp (1 * (1 - 1 / 2 - 0) / 1) :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  linarith [hξ_mem.2]

/-- **Two fixed points in `[0, x̄]` at a supercritical disease-free equilibrium**: on `Fin 2` with
`a = ![2, 2]`, `b = ![1, 1]`, `γ = 1`, and `z = (![1, 1], ![0, 0]) ∈ sirStateSpace 2`, one has
`γ < sirEffectiveSusceptible a b z.1` and the fixed-point equation `ξ = sirFixedPointRHS a b γ z ξ`
admits two distinct solutions `ξ₁ < ξ₂` in `[0, sirWeightedSusceptible b z.1]`. -/
theorem exists_two_fixedPoints_supercritical_equilibrium :
    let a : Fin 2 → ℝ := ![2, 2]
    let b : Fin 2 → ℝ := ![1, 1]
    let γ : ℝ := 1
    let z : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 1], ![0, 0])
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ 0 < γ ∧ z ∈ sirStateSpace 2 ∧
      γ < sirEffectiveSusceptible a b z.1 ∧
      ∃ ξ₁ ξ₂ : ℝ,
        ξ₁ ∈ Icc 0 (sirWeightedSusceptible b z.1) ∧
        ξ₂ ∈ Icc 0 (sirWeightedSusceptible b z.1) ∧
        ξ₁ < ξ₂ ∧
        ξ₁ = sirFixedPointRHS a b γ z ξ₁ ∧
        ξ₂ = sirFixedPointRHS a b γ z ξ₂ := by
  intro a b γ z
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hzS : z ∈ sirStateSpace 2 := by
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> norm_num [z]
    · fin_cases i <;> norm_num [z]
    · fin_cases i <;> norm_num [z]
  have hxBar : sirWeightedSusceptible b z.1 = 2 := by
    rw [sirWeightedSusceptible_def, Fin.sum_univ_two]
    norm_num [b, z]
  have hyBar : sirWeightedInfected b z.2 = 0 := by
    rw [sirWeightedInfected_def, Fin.sum_univ_two]
    norm_num [b, z]
  have htilde : γ < sirEffectiveSusceptible a b z.1 := by
    rw [sirEffectiveSusceptible_def, Fin.sum_univ_two]
    norm_num [a, b, γ, z]
  have hrhs : ∀ ξ, sirFixedPointRHS a b γ z ξ = 2 * Real.exp (2 * (ξ - 2)) := fun ξ ↦ by
    rw [sirFixedPointRHS_def, hxBar, hyBar, Fin.sum_univ_two]
    simp only [a, b, γ, z, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one]
    ring
  let g : ℝ → ℝ := fun ξ ↦ 2 * Real.exp (2 * (ξ - 2)) - ξ
  have hg_cont : ContinuousOn g (Icc 0 1) := by fun_prop
  have hg0 : 0 ≤ g 0 := by
    dsimp [g]
    linarith [Real.exp_pos (2 * ((0 : ℝ) - 2))]
  have hg1 : g 1 ≤ 0 := by
    dsimp [g]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hexp_neg : Real.exp (2 * ((1 : ℝ) - 2)) = (Real.exp 2)⁻¹ := by
      rw [show (2 : ℝ) * (1 - 2) = -2 by ring, Real.exp_neg]
    rw [hexp_neg]
    have hinv : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
      rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_zero⟩ := intermediate_value_Icc' zero_le_one hg_cont ⟨hg1, hg0⟩
  refine ⟨ha, hb, zero_lt_one, hzS, htilde, ξ₁, 2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxBar]; exact ⟨hξ₁_mem.1, hξ₁_mem.2.trans (by norm_num)⟩
  · rw [hxBar]; norm_num
  · linarith [hξ₁_mem.2]
  · rw [hrhs]; dsimp [g] at hξ₁_zero; linarith
  · rw [hrhs]; simp

end FixedPointFunction

/-! ### 2. Motion Invariants, Limit Equilibrium Map, and Lyapunov Stability -/

section InvariantsAndStability

/-- Subpopulation motion invariant
$h_i(x, y) = x_i \exp(-a_i (\bar{x} + \bar{y}) / \gamma)$ of the rank-one network SIR epidemic
model. -/
noncomputable def sirMotionInvariant {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) : ℝ :=
  z.1 i * Real.exp (-a i * (sirWeightedSusceptible b z.1 + sirWeightedInfected b z.2) / γ)

/-- Defining equality for `Papers.arxiv_2309_14583.sirMotionInvariant`. -/
theorem sirMotionInvariant_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirMotionInvariant a b γ z i =
      z.1 i * Real.exp (-a i * (sirWeightedSusceptible b z.1 + sirWeightedInfected b z.2) / γ) :=
  rfl

@[simp, grind =]
theorem sirMotionInvariant_apply {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirMotionInvariant a b γ z i =
      z.1 i * Real.exp (-a i * (sirWeightedSusceptible b z.1 + sirWeightedInfected b z.2) / γ) :=
  rfl

/-- Evaluation of `Papers.arxiv_2309_14583.sirMotionInvariant` at a disease-free state `(x, 0)`. -/
theorem sirMotionInvariant_zero_right {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    sirMotionInvariant a b γ (x, 0) i =
      x i * Real.exp (-a i * sirWeightedSusceptible b x / γ) := by
  simp

/-- Continuity of `z ↦ sirMotionInvariant a b γ z i`. -/
theorem continuous_sirMotionInvariant {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) (i : Fin n) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirMotionInvariant a b γ z i) := by
  simp_rw [sirMotionInvariant_def]
  have h1 : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h2 : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirWeightedSusceptible b z.1) :=
    (continuous_sirWeightedSusceptible b).comp continuous_fst
  have h3 : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirWeightedInfected b z.2) :=
    (continuous_sirWeightedInfected b).comp continuous_snd
  exact h1.mul (Real.continuous_exp.comp ((continuous_const.mul (h2.add h3)).div_const γ))

/-- Along any global forward solution of `networkSIRField (Matrix.vecMulVec a b) γ` with `0 < γ`,
each subpopulation motion invariant `sirMotionInvariant a b γ (z s) i` has derivative `0` within
`Set.Ici 0`. -/
theorem hasDerivWithinAt_sirMotionInvariant {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hγ : 0 < γ)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ sirMotionInvariant a b γ (z s) i) 0 (Ici 0) t := by
  have hx_d := hasDerivWithinAt_vecMulVec_susceptible hz ht i
  have hsum_d : HasDerivWithinAt
      (fun s ↦ sirWeightedSusceptible b (z s).1 + sirWeightedInfected b (z s).2)
      (-γ * sirWeightedInfected b (z t).2) (Ici 0) t :=
    ((hasDerivWithinAt_sirWeightedSusceptible hz ht).add
      (hasDerivWithinAt_sirWeightedInfected hz ht)).congr_deriv (by ring)
  have hexp_arg_d : HasDerivWithinAt
      (fun s ↦ -a i * (sirWeightedSusceptible b (z s).1 + sirWeightedInfected b (z s).2) / γ)
      (a i * sirWeightedInfected b (z t).2) (Ici 0) t :=
    ((hsum_d.const_mul (-a i)).div_const γ).congr_deriv (by field_simp [hγ.ne'])
  exact (hx_d.mul hexp_arg_d.exp).congr_deriv (by ring)

/-- Interior derivative `0` of `sirMotionInvariant a b γ (z s) i` at `t > 0` along any global
forward solution with `0 < γ`. -/
theorem hasDerivAt_sirMotionInvariant {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hγ : 0 < γ)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ sirMotionInvariant a b γ (z s) i) 0 t :=
  (hasDerivWithinAt_sirMotionInvariant hγ hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- **Conservation of subpopulation motion invariants**: for `0 < γ`, along any global forward
solution `z` of `networkSIRField (Matrix.vecMulVec a b) γ`, each `sirMotionInvariant a b γ (z t) i`
is constant on `[0, ∞)`. -/
theorem sirMotionInvariant_eq_init {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hγ : 0 < γ)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) :
    ∀ t ≥ 0, sirMotionInvariant a b γ (z t) i = sirMotionInvariant a b γ (z 0) i := by
  let f : ℝ → ℝ := fun s ↦ sirMotionInvariant a b γ (z s) i
  have hf_cont : ContinuousOn f (Ici 0) :=
    (continuous_sirMotionInvariant a b γ i).comp_continuousOn hz.continuousOn
  have hf_deriv : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt f 0 (interior (Ici 0)) s := by
    intro s hs
    rw [interior_Ici] at hs ⊢
    exact (hasDerivAt_sirMotionInvariant hγ hz hs i).hasDerivWithinAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv fun _ _ ↦ le_rfl
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hf_cont hf_deriv fun _ _ ↦ le_rfl
  intro t ht
  exact le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)

/-- Exact representation of `(z t).1 i` in terms of the conserved initial invariant
`sirMotionInvariant a b γ (z 0) i` and the aggregate sum `x̄(t) + ȳ(t)`. -/
theorem susceptible_eq_sirMotionInvariant_mul_exp {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hγ : 0 < γ)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 i = sirMotionInvariant a b γ (z 0) i *
      Real.exp (a i * (sirWeightedSusceptible b (z t).1 + sirWeightedInfected b (z t).2) / γ) := by
  rw [← sirMotionInvariant_eq_init hγ hz i t ht, sirMotionInvariant_def, mul_assoc,
    ← Real.exp_add]
  have hadd : -a i * (sirWeightedSusceptible b (z t).1 + sirWeightedInfected b (z t).2) / γ +
      a i * (sirWeightedSusceptible b (z t).1 + sirWeightedInfected b (z t).2) / γ = 0 := by ring
  rw [hadd, Real.exp_zero, mul_one]

/-- Asymptotic susceptible profile map $\Phi(x, y)$ with coordinates
$\Phi_i(x, y) = x_i \exp(a_i (\varphi(x, y) - \bar{x} - \bar{y}) / \gamma)$. -/
noncomputable def sirLimitMap {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ z.1 i *
    Real.exp (a i * (sirLimitSusceptibleAgg a b γ z -
      sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ)

/-- Defining equality for `Papers.arxiv_2309_14583.sirLimitMap`. -/
theorem sirLimitMap_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    sirLimitMap a b γ z = fun i ↦ z.1 i *
      Real.exp (a i * (sirLimitSusceptibleAgg a b γ z -
        sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ) := rfl

@[simp, grind =]
theorem sirLimitMap_apply {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirLimitMap a b γ z i = z.1 i *
      Real.exp (a i * (sirLimitSusceptibleAgg a b γ z -
        sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ) := rfl

@[simp]
theorem sirLimitMap_zero_right {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ) (x : Fin n → ℝ) :
    sirLimitMap a b γ (x, 0) = x := by
  ext i
  simp

/-- On `Papers.arxiv_2309_14583.sirStateSpace n`, `(sirLimitMap a b γ z, 0)` belongs to
`Papers.arxiv_2309_14583.sirEquilibriumSet n`. -/
theorem sirLimitMap_mem_sirEquilibriumSet {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ) (hz : z ∈ sirStateSpace n) :
    (sirLimitMap a b γ z, 0) ∈ sirEquilibriumSet n := by
  rw [mem_sirEquilibriumSet_iff]
  refine ⟨fun i ↦ ?_, rfl⟩
  dsimp only
  rw [sirLimitMap_apply]
  have hx_nn : 0 ≤ z.1 i := susceptible_nonneg_of_mem_sirStateSpace hz i
  have hx_le : z.1 i ≤ 1 := susceptible_le_one_of_mem_sirStateSpace hz i
  have ⟨hmem, _⟩ := sirLimitSusceptibleAgg_mem_Icc_and_eq_of_mem_sirStateSpace ha hb hγ hz
  have hyBar_nn : 0 ≤ sirWeightedInfected b z.2 :=
    sirWeightedInfected_nonneg (fun j ↦ (hb j).le) (infected_nonneg_of_mem_sirStateSpace hz)
  have hexp_le : Real.exp (a i * (sirLimitSusceptibleAgg a b γ z -
      sirWeightedSusceptible b z.1 - sirWeightedInfected b z.2) / γ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (ha i).le (by linarith [hmem.2])) hγ.le
  exact ⟨mul_nonneg hx_nn (Real.exp_pos _).le,
    ((mul_le_mul_of_nonneg_left hexp_le hx_nn).trans_eq (mul_one _)).trans hx_le⟩

/-- Continuity of `Papers.arxiv_2309_14583.sirLimitMap a b γ` on
`Papers.arxiv_2309_14583.sirSubcriticalDomain a b γ` for `a > 0`, `b > 0`, and `0 < γ`. -/
theorem continuousOn_sirLimitMap {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ) :
    ContinuousOn (sirLimitMap a b γ) (sirSubcriticalDomain a b γ) := by
  rw [continuousOn_pi]
  intro i
  simp_rw [sirLimitMap_apply]
  have h1 : ContinuousOn (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 i)
      (sirSubcriticalDomain a b γ) :=
    ((continuous_apply i).comp continuous_fst).continuousOn
  have hφ : ContinuousOn (sirLimitSusceptibleAgg a b γ) (sirSubcriticalDomain a b γ) :=
    continuousOn_sirLimitSusceptibleAgg ha hb hγ
  have h2 : ContinuousOn (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirWeightedSusceptible b z.1)
      (sirSubcriticalDomain a b γ) :=
    ((continuous_sirWeightedSusceptible b).comp continuous_fst).continuousOn
  have h3 : ContinuousOn (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirWeightedInfected b z.2)
      (sirSubcriticalDomain a b γ) :=
    ((continuous_sirWeightedInfected b).comp continuous_snd).continuousOn
  exact h1.mul (Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul ((hφ.sub h2).sub h3)).div_const γ))

/-- **Asymptotic convergence of the susceptible profile**: for `a > 0`, `b > 0`, `0 < γ`, and any
initial state `z 0 ∈ sirStateSpace n`, along any global forward solution `z` of
`networkSIRField (Matrix.vecMulVec a b) γ`, `(z t).1` converges as `t → +∞` to
`sirLimitMap a b γ (z 0)`. -/
theorem tendsto_susceptible_sirLimitMap {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    Tendsto (fun t ↦ (z t).1) atTop (𝓝 (sirLimitMap a b γ (z 0))) := by
  by_cases hy0 : (z 0).2 = 0
  · have hz0_eq : z 0 = ((z 0).1, 0) := Prod.ext rfl hy0
    have hconst : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ)
        univ (z 0) (fun _ ↦ z 0) := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
      rw [hz0_eq, networkSIRField_zero_right]
      exact hasDerivWithinAt_const s (Ici 0) _
    have heqOn := eqOn_Ici_of_locallyLipschitzOn
      (locallyLipschitzOn_univ_networkSIRField (Matrix.vecMulVec a b) γ) hz hconst
    have hmap : sirLimitMap a b γ (z 0) = (z 0).1 := by
      rw [hz0_eq, sirLimitMap_zero_right]
    rw [hmap]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact congrArg Prod.fst (heqOn ht).symm)
  · have hz0_sub : z 0 ∈ sirSubcriticalDomain a b γ :=
      mem_sirSubcriticalDomain_of_snd_ne_zero hz0 hy0
    obtain ⟨xStar, hxStar_nn, hxStar_le, hx_lim, hy_lim⟩ :=
      exists_tendsto_sir_limit (isIrreducible_vecMulVec ha hb) hγ hz0 hz
    have hxBar_lim : Tendsto (fun t ↦ sirWeightedSusceptible b (z t).1)
        atTop (𝓝 (sirWeightedSusceptible b xStar)) :=
      ((continuous_sirWeightedSusceptible b).tendsto xStar).comp hx_lim
    have hyBar_lim : Tendsto (fun t ↦ sirWeightedInfected b (z t).2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sirWeightedInfected_zero_right] using
        ((continuous_sirWeightedInfected b).tendsto 0).comp hy_lim
    have hxStar_formula : ∀ i, xStar i = (z 0).1 i *
        Real.exp (a i * (sirWeightedSusceptible b xStar -
          sirWeightedSusceptible b (z 0).1 - sirWeightedInfected b (z 0).2) / γ) := fun i ↦ by
      have hcoord_lim : Tendsto (fun t ↦ (z t).1 i) atTop (𝓝 (xStar i)) :=
        (tendsto_pi_nhds.mp hx_lim) i
      have hrhs_lim : Tendsto
          (fun t ↦ sirMotionInvariant a b γ (z 0) i *
            Real.exp (a i * (sirWeightedSusceptible b (z t).1 +
              sirWeightedInfected b (z t).2) / γ))
          atTop
          (𝓝 (sirMotionInvariant a b γ (z 0) i *
            Real.exp (a i * (sirWeightedSusceptible b xStar + 0) / γ))) :=
        ((Real.continuous_exp.tendsto _).comp
          (((hxBar_lim.add hyBar_lim).const_mul (a i)).div_const γ)).const_mul
          (sirMotionInvariant a b γ (z 0) i)
      have hev_eq : Tendsto (fun t ↦ (z t).1 i) atTop
          (𝓝 (sirMotionInvariant a b γ (z 0) i *
            Real.exp (a i * (sirWeightedSusceptible b xStar + 0) / γ))) :=
        hrhs_lim.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (susceptible_eq_sirMotionInvariant_mul_exp hγ hz i ht).symm)
      have huniq := tendsto_nhds_unique hcoord_lim hev_eq
      rw [add_zero, sirMotionInvariant_def, mul_assoc, ← Real.exp_add] at huniq
      rw [huniq]
      congr 2
      ring
    have hxBar_mem : sirWeightedSusceptible b xStar ∈
        Icc 0 (sirWeightedSusceptible b (z 0).1) :=
      ⟨sirWeightedSusceptible_nonneg (fun j ↦ (hb j).le) hxStar_nn,
        sirWeightedSusceptible_mono (fun j ↦ (hb j).le) hxStar_le⟩
    have hxBar_fp : sirWeightedSusceptible b xStar =
        sirFixedPointRHS a b γ (z 0) (sirWeightedSusceptible b xStar) := by
      conv_lhs => rw [sirWeightedSusceptible_def]
      rw [sirFixedPointRHS_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hxStar_formula i, ← mul_assoc]
    have hxBar_eq_φ : sirWeightedSusceptible b xStar = sirLimitSusceptibleAgg a b γ (z 0) :=
      sirLimitSusceptibleAgg_unique ha hb hγ hz0_sub hxBar_mem hxBar_fp
    have hxStar_eq_Φ : xStar = sirLimitMap a b γ (z 0) := by
      ext i
      rw [hxStar_formula i, hxBar_eq_φ, sirLimitMap_apply]
    rwa [← hxStar_eq_Φ]

/-- Along any global forward solution starting in `Papers.arxiv_2309_14583.sirStateSpace n`, the
asymptotic limit `Papers.arxiv_2309_14583.sirLimitMap a b γ (z 0)` bounds `(z t).1` from below for
all `t ≥ 0`. -/
theorem sirLimitMap_le_susceptible {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : 0 ≤ t) :
    sirLimitMap a b γ (z 0) ≤ (z t).1 := by
  have hlim := tendsto_susceptible_sirLimitMap ha hb hγ hz0 hz
  intro i
  have hanti := susceptible_antitoneOn (isIrreducible_vecMulVec ha hb) hγ hz0 hz i
  exact le_of_tendsto ((tendsto_pi_nhds.mp hlim) i) (by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hanti ht (ht.trans hs) hs)

/-- **Subcritical Lyapunov stability in $\mathcal{S}$**: for positive rank-one weights `a > 0`,
`b > 0`, recovery rate `0 < γ`, and any disease-free equilibrium
`(xStar, 0) ∈ sirEquilibriumSet n` satisfying `sirEffectiveSusceptible a b xStar < γ`, `(xStar, 0)`
is Lyapunov stable relative to `sirStateSpace n`. -/
theorem isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_lt
    {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ} {xStar : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hxStar : (xStar, 0) ∈ sirEquilibriumSet n)
    (hlt : sirEffectiveSusceptible a b xStar < γ) :
    IsLyapunovStableOn (networkSIRField (Matrix.vecMulVec a b) γ)
      (sirStateSpace n) (xStar, 0) := by
  rw [isLyapunovStableOn_iff]
  intro ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun _ _ _ z _ t _ ↦ ?_⟩
    have heq : z t = (xStar, 0) := by
      ext i <;> exact Fin.elim0 i
    rw [heq, dist_self]
    exact hε
  · let univ_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let bMin : ℝ := Finset.univ.inf' univ_ne b
    have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff univ_ne).mpr fun i _ ↦ hb i
    have hbMin_le : ∀ i, bMin ≤ b i := fun i ↦ Finset.inf'_le b (Finset.mem_univ i)
    let bSum : ℝ := ∑ i, b i
    have hbSum_pos : 0 < bSum := Finset.sum_pos (fun i _ ↦ hb i) univ_ne
    have hxStar_S : (xStar, 0) ∈ sirStateSpace n :=
      sirEquilibriumSet_subset_sirStateSpace n hxStar
    have hxStar_sub : (xStar, 0) ∈ sirSubcriticalDomain a b γ :=
      mem_sirSubcriticalDomain_of_sirEffectiveSusceptible_lt hxStar_S hlt
    have hdiff_cont : ContinuousWithinAt
        (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirLimitMap a b γ w - w.1)
        (sirSubcriticalDomain a b γ) (xStar, 0) :=
      ((continuousOn_sirLimitMap ha hb hγ).sub continuous_fst.continuousOn) (xStar, 0) hxStar_sub
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hdiff_cont (ε / 2) (half_pos hε)
    have htilde_cont : ContinuousAt
        (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ sirEffectiveSusceptible a b w.1) (xStar, 0) :=
      ((continuous_sirEffectiveSusceptible a b).comp continuous_fst).continuousAt
    have htilde_ev : ∀ᶠ w : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (xStar, 0),
        sirEffectiveSusceptible a b w.1 < γ :=
      htilde_cont.eventually (Iio_mem_nhds hlt)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp htilde_ev
    let δ : ℝ := min (min δ₁ δ₂) (min (ε / 2) (ε * bMin / bSum))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos)
      (lt_min (half_pos hε) (div_pos (mul_pos hε hbMin_pos) hbSum_pos))
    refine ⟨δ, hδ_pos, fun z₀ hz₀ hdist z hz_S t ht ↦ ?_⟩
    have hz0_eq : z 0 = z₀ := hz_S.apply_zero
    have hz_univ : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ)
        univ (z 0) z :=
      hz0_eq.symm ▸ hz_S.mono_domain (subset_univ _)
    have hz0_S : z 0 ∈ sirStateSpace n := hz0_eq.symm ▸ hz₀
    have hz_mem : ∀ s ≥ 0, z s ∈ sirStateSpace n :=
      isPositivelyInvariant_sirStateSpace (isIrreducible_vecMulVec ha hb) hγ z hz_univ hz0_S
    have hdist_δ₁ : dist z₀ (xStar, 0) < δ₁ :=
      hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdist_δ₂ : dist z₀ (xStar, 0) < δ₂ :=
      hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdist_half : dist z₀ (xStar, 0) < ε / 2 :=
      hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdist_y : dist z₀ (xStar, 0) < ε * bMin / bSum :=
      hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hz₀_tilde : sirEffectiveSusceptible a b z₀.1 < γ := hδ₂ hdist_δ₂
    have hz₀_sub : z₀ ∈ sirSubcriticalDomain a b γ :=
      mem_sirSubcriticalDomain_of_sirEffectiveSusceptible_lt hz₀ hz₀_tilde
    have hΦ_diff : ‖sirLimitMap a b γ z₀ - z₀.1‖ < ε / 2 := by
      have hd := hδ₁ hz₀_sub hdist_δ₁
      rwa [sirLimitMap_zero_right, sub_self, dist_zero_right] at hd
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hxt_z₀ : dist (z t).1 z₀.1 ≤ ‖sirLimitMap a b γ z₀ - z₀.1‖ := by
        rw [dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        have hlow : sirLimitMap a b γ z₀ i ≤ (z t).1 i := by
          rw [← hz0_eq]
          exact sirLimitMap_le_susceptible ha hb hγ hz0_S hz_univ ht i
        have hhigh : (z t).1 i ≤ z₀.1 i := by
          rw [← hz0_eq]
          exact susceptible_antitoneOn (isIrreducible_vecMulVec ha hb) hγ hz0_S hz_univ i
            self_mem_Ici ht ht
        have hcoord : |(sirLimitMap a b γ z₀ - z₀.1) i| ≤ ‖sirLimitMap a b γ z₀ - z₀.1‖ :=
          norm_le_pi_norm (sirLimitMap a b γ z₀ - z₀.1) i
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hcoord ⊢
        rw [abs_of_nonpos (by linarith)] at hcoord
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hz₀_xStar : dist z₀.1 xStar < ε / 2 := by
        rw [Prod.dist_eq, max_lt_iff] at hdist_half
        exact hdist_half.1
      calc dist (z t).1 xStar
          ≤ dist (z t).1 z₀.1 + dist z₀.1 xStar := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hxt_z₀.trans_lt hΦ_diff) hz₀_xStar
        _ = ε := add_halves ε
    · rw [dist_zero_right]
      refine (pi_norm_lt_iff hε).mpr fun i ↦ ?_
      have hyt_nn : 0 ≤ (z t).2 i :=
        infected_nonneg_of_mem_sirStateSpace (hz_mem t ht) i
      rw [Real.norm_of_nonneg hyt_nn]
      have hy_anti : sirWeightedInfected b (z t).2 ≤ sirWeightedInfected b z₀.2 := by
        rw [← hz0_eq]
        exact antitoneOn_sirWeightedInfected_of_le
          (fun j ↦ (ha j).le) (fun j ↦ (hb j).le) hγ.le hz0_S hz_univ
          (hz0_eq.symm ▸ hz₀_tilde.le) self_mem_Ici ht ht
      have hbi_le : bMin * (z t).2 i ≤ sirWeightedInfected b (z t).2 := by
        rw [sirWeightedInfected_def]
        calc bMin * (z t).2 i
            ≤ b i * (z t).2 i := mul_le_mul_of_nonneg_right (hbMin_le i) hyt_nn
          _ ≤ ∑ j, b j * (z t).2 j := Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (hb j).le
                (infected_nonneg_of_mem_sirStateSpace (hz_mem t ht) j))
              (Finset.mem_univ i)
      have hy0_ub : sirWeightedInfected b z₀.2 ≤ bSum * ‖z₀.2‖ := by
        rw [sirWeightedInfected_def, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hb j).le
        exact (le_abs_self _).trans (norm_le_pi_norm z₀.2 j)
      have hy0_norm : ‖z₀.2‖ < ε * bMin / bSum := by
        rw [Prod.dist_eq, max_lt_iff, dist_zero_right] at hdist_y
        exact hdist_y.2
      have hprod_lt : bSum * ‖z₀.2‖ < ε * bMin := by
        calc bSum * ‖z₀.2‖
            < bSum * (ε * bMin / bSum) := mul_lt_mul_of_pos_left hy0_norm hbSum_pos
          _ = ε * bMin := mul_div_cancel₀ (ε * bMin) hbSum_pos.ne'
      have hlt_mul : bMin * (z t).2 i < bMin * ε := by
        linarith
      exact lt_of_mul_lt_mul_left hlt_mul hbMin_pos.le

/-- **Supercritical Lyapunov instability in $\mathcal{S}$ for rank-one interactions**: if
`a > 0`, `b > 0`, `0 < γ`, `(xStar, 0) ∈ sirEquilibriumSet n`, and
`γ < sirEffectiveSusceptible a b xStar`, then `(xStar, 0)` is not Lyapunov stable relative to
`sirStateSpace n`. -/
theorem not_isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_gt
    {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ} {xStar : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hxStar : (xStar, 0) ∈ sirEquilibriumSet n)
    (hgt : γ < sirEffectiveSusceptible a b xStar) :
    ¬ IsLyapunovStableOn (networkSIRField (Matrix.vecMulVec a b) γ)
      (sirStateSpace n) (xStar, 0) := by
  have hne : NeZero n := ⟨fun hn ↦ by
    subst hn
    simp [sirEffectiveSusceptible_def] at hgt
    linarith⟩
  have hroot : γ < Matrix.perronRoot (Matrix.diagonal xStar * Matrix.vecMulVec a b) := by
    rw [perronRoot_diagonal_mul_vecMulVec (fun i ↦ (ha i).le) (fun i ↦ (hb i).le)
      (fun i ↦ (hxStar.1 i).1)]
    exact hgt
  exact not_isLyapunovStableOn_sirStateSpace_of_perronRoot_gt
    (isIrreducible_vecMulVec ha hb) hγ hxStar hroot

/-- **Supercritical Lyapunov instability on the ambient space for rank-one interactions**: if
`a > 0`, `b > 0`, `0 < γ`, `(xStar, 0) ∈ sirEquilibriumSet n`, and
`γ < sirEffectiveSusceptible a b xStar`, then `(xStar, 0)` is not Lyapunov stable for
`networkSIRField (Matrix.vecMulVec a b) γ`. -/
theorem not_isLyapunovStable_of_sirEffectiveSusceptible_gt
    {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ} {xStar : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hxStar : (xStar, 0) ∈ sirEquilibriumSet n)
    (hgt : γ < sirEffectiveSusceptible a b xStar) :
    ¬ IsLyapunovStable (networkSIRField (Matrix.vecMulVec a b) γ) (xStar, 0) := by
  have hne : NeZero n := ⟨fun hn ↦ by
    subst hn
    simp [sirEffectiveSusceptible_def] at hgt
    linarith⟩
  have hroot : γ < Matrix.perronRoot (Matrix.diagonal xStar * Matrix.vecMulVec a b) := by
    rw [perronRoot_diagonal_mul_vecMulVec (fun i ↦ (ha i).le) (fun i ↦ (hb i).le)
      (fun i ↦ (hxStar.1 i).1)]
    exact hgt
  exact not_isLyapunovStable_of_perronRoot_gt
    (isIrreducible_vecMulVec ha hb) hγ hxStar hroot

/-- **Rank-one disease-free equilibrium stability dichotomy**: for `a > 0`, `b > 0`, `0 < γ`, and
any equilibrium `(xStar, 0) ∈ sirEquilibriumSet n`, `(xStar, 0)` is Lyapunov stable relative to
`sirStateSpace n` when `sirEffectiveSusceptible a b xStar < γ`, and Lyapunov unstable (both
relative to `sirStateSpace n` and on the ambient space) when
`γ < sirEffectiveSusceptible a b xStar`. -/
theorem rankOne_stability_dichotomy
    {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ} {xStar : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hγ : 0 < γ)
    (hxStar : (xStar, 0) ∈ sirEquilibriumSet n) :
    (sirEffectiveSusceptible a b xStar < γ →
      IsLyapunovStableOn (networkSIRField (Matrix.vecMulVec a b) γ)
        (sirStateSpace n) (xStar, 0)) ∧
    (γ < sirEffectiveSusceptible a b xStar →
      ¬ IsLyapunovStableOn (networkSIRField (Matrix.vecMulVec a b) γ)
        (sirStateSpace n) (xStar, 0) ∧
      ¬ IsLyapunovStable (networkSIRField (Matrix.vecMulVec a b) γ) (xStar, 0)) :=
  ⟨isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_lt ha hb hγ hxStar,
    fun hgt ↦ ⟨not_isLyapunovStableOn_sirStateSpace_of_sirEffectiveSusceptible_gt ha hb hγ hxStar
      hgt, not_isLyapunovStable_of_sirEffectiveSusceptible_gt ha hb hγ hxStar hgt⟩⟩

end InvariantsAndStability

end Papers.arxiv_2309_14583

end
