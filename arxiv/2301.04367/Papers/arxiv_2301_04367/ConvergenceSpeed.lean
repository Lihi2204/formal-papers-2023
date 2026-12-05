module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "An MCMC sampling of
   densest $k$-sub-graphs of regular graphs with connected complement graph", arXiv:2301.04367,
   https://arxiv.org/abs/2301.04367. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2301_04367.ExclusionProcess
public import Papers.arxiv_2301_04367.TokenGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Speed, Lazy Phase Transition, Repaired Mixing Bounds, and Counterexamples

This module formalizes the holding-probability phase transition, stationary log-inverse bounds,
token-chain conductance and isoperimetric estimates, repaired spectral and total-variation mixing
bounds, standing-assumption-compliant counterexamples to the literal convergence-speed inequalities,
and joint intended-domain witnesses from Sections 3 and 5.2 of Jens Walter Fischer, *An MCMC
sampling of densest $k$-sub-graphs of regular graphs with connected complement graph*
(`arXiv:2301.04367v1`), under standard Lean axioms.

## Main declarations

- **Parameters, minimum induced average degree, holding lower bound, and lazy criterion**:
  `paperRho`, `paperXi`, `minInducedAvgDegree`, `holdingLowerBound`,
  `tokenChainMatrix_self_eq_inv_sub_inducedAvgDegree`, `isLazy_tokenChainMatrix_iff`,
  `holdingLowerBound_pos`, `holdingLowerBound_le_tokenChainMatrix_self`,
  `exists_tokenChainMatrix_self_eq_holdingLowerBound`,
  `one_sub_holdingLowerBound_div_eq_maxDegree_div`.
- **Unconditional stationary log-inverse bound**:
  `inv_tokenStationaryDist_le_exp_paperXi`, `log_inv_tokenStationaryDist_le_paperXi`.
- **Matrix conductance, Cheeger bridge, token-graph conductance, and Mohar bounds**:
  `matrixConductance`, `half_sq_matrixConductance_le_spectralGap`,
  `edgeIsoperimetric_div_maxDegree_add_le_matrixConductance`,
  `two_mul_le_edgeIsoperimetric_of_le_edgeConnectivity`,
  `two_mul_le_edgeIsoperimetric_of_le_vertexConnectivity`.
- **Pointwise relative-error contraction, holding spectral gap, and repaired mixing bounds**:
  `abs_pow_sub_div_le`, `min_half_sq_matrixConductance_two_mul_le_absSpectralGap`,
  `sq_div_mul_sq_matrixConductance_le_absSpectralGap`,
  `convergence_speed_relaxationTime_repaired`, `convergence_speed_nonlazy_repaired`,
  `mixingTime_lazy_repaired`, `mixingTime_lazy_logb_repaired`.
- **Counterexamples under full standing assumptions and joint domain witnesses**:
  `not_literal_convergence_speed_case_one`, `not_literal_mixingTime_case_two`,
  `figOneGraph_nonlazy_domain_witness`, `cycleGraph_five_lazy_domain_witness`.

## Source correspondence

- Section 3 (`montecarlo_RES.tex:9–27`): Theorem `\label{thm:convergence_speed_S_MC_evolving_sets}`
  constants `paperRho` ($\rho(\bar{n}, \bar{d}, k)$) and `paperXi` ($\xi(\bar{n}, \bar{d}, k)$),
  repaired non-lazy relative-error bounds `convergence_speed_relaxationTime_repaired` and
  `convergence_speed_nonlazy_repaired`, and repaired lazy total-variation mixing bounds
  `mixingTime_lazy_repaired` and `mixingTime_lazy_logb_repaired`.
- Section 5.2 (`montecarlo_Proofs.tex:12–96`):
  - Lemma `\label{lem:lazy_S_MC_geom_cond}` (`montecarlo_Proofs.tex:12–28`):
    `minInducedAvgDegree`, `tokenChainMatrix_self_eq_inv_sub_inducedAvgDegree`,
    `isLazy_tokenChainMatrix_iff`, `isLazy_tokenChainMatrix_iff_forall`.
  - Holding-probability bound (`montecarlo_Proofs.tex:36, 87–90`): `holdingLowerBound`,
    `holdingLowerBound_pos`, `holdingLowerBound_le_tokenChainMatrix_self`,
    `exists_tokenChainMatrix_self_eq_holdingLowerBound`,
    `one_sub_holdingLowerBound_div_eq_maxDegree_div`.
  - Mohar connectivity-isoperimetry estimate (`montecarlo_Proofs.tex:46`):
    `two_mul_le_edgeIsoperimetric_of_le_edgeConnectivity`,
    `two_mul_le_edgeIsoperimetric_of_le_vertexConnectivity`.
  - Stationary log-inverse bound (`montecarlo_Proofs.tex:64–70`):
    `inv_tokenStationaryDist_le_exp_paperXi`, `log_inv_tokenStationaryDist_le_paperXi`.
  - Conductance lower bound (`montecarlo_Proofs.tex:76–86`): `matrixConductance`,
    `edgeIsoperimetric_div_maxDegree_add_le_matrixConductance`.

## Formalization Notes

- **Non-lazy relative-error bound in `\label{thm:convergence_speed_S_MC_evolving_sets}`
  (`montecarlo_RES.tex:15–22`, `montecarlo_Proofs.tex:48–86`)**: lines `75–86` define $\Phi_k(u)$
  via unnormalized cut size $\partial(\bar{S}, \bar{S}^c)$ instead of ergodic edge flow
  $\partial(\bar{S}, \bar{S}^c) / (2|\mathfrak{E}_k| + k|\mathfrak{V}_k|)$, and lines `48, 58`
  invoke unguarded $\kappa(\mathfrak{L}_k) = \min \mathrm{deg}_k \ge \bar{d}$. On $L = C_{27}^c$
  ($\bar{n} = 27$, $\bar{d} = 24$, $k = 24$, $\varepsilon = 1/2$, $t = 2$), $L$ and $L^c$ are
  connected, $L$ is $24$-regular, and $\min \mathrm{avg\,deg}_k < 23$, yet
  $1 + \rho(27, 24, 24)(\log 8 + \xi(27, 24, 24)) \le 2$ while disjoint $3$-hole complements have
  $2$-step transition probability $0$ and relative error $1 > 1/2$
  (`not_literal_convergence_speed_case_one`), repaired in `convergence_speed_nonlazy_repaired`.
- **Lazy mixing-time bound in `\label{thm:convergence_speed_S_MC_evolving_sets}`
  (`montecarlo_RES.tex:23–26`)**: the literal factor $\xi(\bar{n}, \bar{d}, k) -
  (\bar{n} - 1)^2 / \bar{d}^4$ can be strictly negative in the lazy regime: for $L = C_{10}$
  ($\bar{n} = 10$, $\bar{d} = 2$, $k = 9$, $\varepsilon = 1/4$), $L$ and $L^c$ are connected,
  $\min \mathrm{avg\,deg}_9 = 16/9 \ge 1$, and $\tau_{\mathrm{mix}}(1/4) \ge 1$, whereas
  $\xi(10, 2, 9) - 81/16 = \log 55 - 81/16 < 0$, refuting the inequality for every $C > 0$
  (`not_literal_mixingTime_case_two`). Repaired in `mixingTime_lazy_repaired` and
  `mixingTime_lazy_logb_repaired`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix ProbabilityTheory

namespace Papers.arxiv_2301_04367

/-! ### 1. Constants, Minimum Induced Average Degree, Holding Bound, and Lazy Criterion -/

section LazyCriterion

/-- Polynomial rate parameter $\rho(n, d, k) = 4 (n - 1)^2 (n - k)^2 / d^4$ on an $n$-vertex
$d$-regular graph at subset size $k$. -/
noncomputable def paperRho (n d k : ℕ) : ℝ :=
  4 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - (k : ℝ)) ^ 2 / (d : ℝ) ^ 4
/-- Definitional unfolding of `paperRho`. -/
theorem paperRho_def (n d k : ℕ) :
    paperRho n d k = 4 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - (k : ℝ)) ^ 2 / (d : ℝ) ^ 4 := rfl

/-- Logarithmic stationary-distribution parameter
$\xi(n, d, k) = \log \binom{n}{k} + \log\bigl(\frac{k(n - k)}{n - 1} + \frac{k}{d}\bigr)$. -/
noncomputable def paperXi (n d k : ℕ) : ℝ :=
  Real.log (n.choose k : ℝ) +
    Real.log (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1) + (k : ℝ) / (d : ℝ))
/-- Definitional unfolding of `paperXi`. -/
theorem paperXi_def (n d k : ℕ) :
    paperXi n d k = Real.log (n.choose k : ℝ) +
      Real.log (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1) + (k : ℝ) / (d : ℝ)) := rfl

/-- Minimum induced average degree $\min_{\mathfrak{v}} \mathrm{avg\,deg}(L[\mathfrak{v}])$
over $k$-element subsets of $V$, defaulting to $0$ when `tokenVerts V k` is empty. -/
noncomputable def minInducedAvgDegree {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (k : ℕ) : ℝ :=
  if h : (Finset.univ : Finset (tokenVerts V k)).Nonempty then
    Finset.univ.inf' h (fun s ↦ inducedAvgDegree L s.1)
  else 0
/-- Definitional unfolding of `minInducedAvgDegree`. -/
theorem minInducedAvgDegree_def {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (k : ℕ) :
    minInducedAvgDegree L k =
      if h : (Finset.univ : Finset (tokenVerts V k)).Nonempty then
        Finset.univ.inf' h (fun s ↦ inducedAvgDegree L s.1)
      else 0 := rfl

/-- `Finset.univ` on `tokenVerts V k` is nonempty whenever $k \le |V|$. -/
lemma tokenVerts_univ_nonempty {V : Type*} [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    (Finset.univ : Finset (tokenVerts V k)).Nonempty := by
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hk)
  exact ⟨⟨s, hs⟩, Finset.mem_univ _⟩

/-- When $k \le |V|$, `minInducedAvgDegree L k` equals the `Finset.inf'` of `inducedAvgDegree` over
all $k$-element subsets. -/
theorem minInducedAvgDegree_eq_inf' {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    minInducedAvgDegree L k = Finset.univ.inf' (tokenVerts_univ_nonempty hk)
      (fun s : tokenVerts V k ↦ inducedAvgDegree L s.1) := by
  rw [minInducedAvgDegree_def]; split_ifs with h
  · rfl
  · exact absurd (tokenVerts_univ_nonempty hk) h

/-- Every $k$-subset has induced average degree at least `minInducedAvgDegree L k`. -/
theorem minInducedAvgDegree_le {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} (s : tokenVerts V k) :
    minInducedAvgDegree L k ≤ inducedAvgDegree L s.1 := by
  have hne : (Finset.univ : Finset (tokenVerts V k)).Nonempty := ⟨s, Finset.mem_univ s⟩
  rw [minInducedAvgDegree_def]; split_ifs; exact Finset.inf'_le _ (Finset.mem_univ s)

/-- Lower-bound characterization of `minInducedAvgDegree L k` when $k \le |V|$. -/
theorem le_minInducedAvgDegree_iff {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) {c : ℝ} :
    c ≤ minInducedAvgDegree L k ↔ ∀ s : tokenVerts V k, c ≤ inducedAvgDegree L s.1 := by
  rw [minInducedAvgDegree_eq_inf' L hk, Finset.le_inf'_iff]
  exact ⟨fun h s ↦ h s (Finset.mem_univ s), fun h s _ ↦ h s⟩

/-- Attainment of `minInducedAvgDegree L k` by some $k$-element subset when $k \le |V|$. -/
theorem exists_inducedAvgDegree_eq_minInducedAvgDegree {V : Type*} [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ s : tokenVerts V k, inducedAvgDegree L s.1 = minInducedAvgDegree L k := by
  rw [minInducedAvgDegree_eq_inf' L hk]
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' (tokenVerts_univ_nonempty hk)
    (fun s : tokenVerts V k ↦ inducedAvgDegree L s.1)
  exact ⟨s, hs.symm⟩

/-- Uniform holding-probability lower bound
$\gamma = (d + 1 - \min_{\mathfrak{v}} \mathrm{avg\,deg}(L[\mathfrak{v}]))^{-1}$ for the
$k$-token Markov chain on a $d$-regular graph $L$. -/
noncomputable def holdingLowerBound {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d k : ℕ) : ℝ := ((d : ℝ) + 1 - minInducedAvgDegree L k)⁻¹
/-- Definitional unfolding of `holdingLowerBound`. -/
theorem holdingLowerBound_def {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d k : ℕ) :
    holdingLowerBound L d k = ((d : ℝ) + 1 - minInducedAvgDegree L k)⁻¹ := rfl

/-- On a $d$-regular graph $L$ with $1 \le k$, the self-loop transition probability at any
$s \in \mathfrak{V}_k$ satisfies
$P_k^{\mathrm{MC}}(s, s) = 1 / (d + 1 - \mathrm{avg\,deg}(L[s]))$. -/
theorem tokenChainMatrix_self_eq_inv_sub_inducedAvgDegree {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk : 1 ≤ k) (s : tokenVerts V k) :
    tokenChainMatrix L k s s = 1 / ((d : ℝ) + 1 - inducedAvgDegree L s.1) := by
  rw [tokenChainMatrix_self L hk s, ← degree_tokenGraph_eq_card_interedges L k s,
    degree_tokenGraph_eq_real L hreg k s]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have had_le : inducedAvgDegree L s.1 ≤ d := inducedAvgDegree_le_of_isRegular L hreg s.1
  have hden_pos : 0 < (d : ℝ) + 1 - inducedAvgDegree L s.1 := by linarith
  have hden2 : (k : ℝ) * ((d : ℝ) - inducedAvgDegree L s.1) + (k : ℝ) =
      (k : ℝ) * ((d : ℝ) + 1 - inducedAvgDegree L s.1) := by ring
  rw [hden2, div_mul_eq_div_div, div_self hk_pos.ne']

/-- Pointwise lazy-chain characterization on a $d$-regular graph with $1 \le k$: every diagonal
entry of `tokenChainMatrix L k` is at least $1 / 2$ if and only if every $k$-subset has induced
average degree at least $d - 1$. -/
theorem isLazy_tokenChainMatrix_iff_forall {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk : 1 ≤ k) :
    (∀ s : tokenVerts V k, (1 / 2 : ℝ) ≤ tokenChainMatrix L k s s) ↔
      ∀ s : tokenVerts V k, (d : ℝ) - 1 ≤ inducedAvgDegree L s.1 := by
  refine forall_congr' fun s ↦ ?_
  rw [tokenChainMatrix_self_eq_inv_sub_inducedAvgDegree hreg hk s]
  have had_le : inducedAvgDegree L s.1 ≤ d := inducedAvgDegree_le_of_isRegular L hreg s.1
  have hden_pos : 0 < (d : ℝ) + 1 - inducedAvgDegree L s.1 := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  constructor <;> intro h <;> linarith

/-- Geometric phase-transition criterion for laziness of `tokenChainMatrix L k` on a $d$-regular
graph with $1 \le k \le |V|$: all self-transition probabilities are at least $1 / 2$ if and only if
`d - 1 ≤ minInducedAvgDegree L k`. -/
theorem isLazy_tokenChainMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (∀ s : tokenVerts V k, (1 / 2 : ℝ) ≤ tokenChainMatrix L k s s) ↔
      (d : ℝ) - 1 ≤ minInducedAvgDegree L k := by
  rw [isLazy_tokenChainMatrix_iff_forall hreg hk1, le_minInducedAvgDegree_iff L hkn]

/-- On a $d$-regular graph with $k \le |V|$, `holdingLowerBound L d k` is strictly positive. -/
theorem holdingLowerBound_pos {V : Type*} [Fintype V] {L : SimpleGraph V}
    [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hkn : k ≤ Fintype.card V) :
    0 < holdingLowerBound L d k := by
  obtain ⟨s, hs⟩ := exists_inducedAvgDegree_eq_minInducedAvgDegree L hkn
  rw [holdingLowerBound_def, inv_pos]
  linarith [hs ▸ inducedAvgDegree_le_of_isRegular L hreg s.1]

/-- On a $d$-regular graph with $1 \le k$, every diagonal entry of `tokenChainMatrix L k` is
bounded below by `holdingLowerBound L d k`. -/
theorem holdingLowerBound_le_tokenChainMatrix_self {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk : 1 ≤ k) (s : tokenVerts V k) :
    holdingLowerBound L d k ≤ tokenChainMatrix L k s s := by
  rw [holdingLowerBound_def, tokenChainMatrix_self_eq_inv_sub_inducedAvgDegree hreg hk s, one_div]
  exact inv_anti₀ (by linarith [inducedAvgDegree_le_of_isRegular L hreg s.1])
    (by linarith [minInducedAvgDegree_le L s])

/-- On a $d$-regular graph with $1 \le k \le |V|$, some $k$-element subset attains the holding
probability `holdingLowerBound L d k`. -/
theorem exists_tokenChainMatrix_self_eq_holdingLowerBound {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ s : tokenVerts V k, tokenChainMatrix L k s s = holdingLowerBound L d k := by
  obtain ⟨s, hs⟩ := exists_inducedAvgDegree_eq_minInducedAvgDegree L hkn
  exact ⟨s, by rw [tokenChainMatrix_self_eq_inv_sub_inducedAvgDegree hreg hk1 s,
    holdingLowerBound_def, hs, one_div]⟩

/-- Exact relation between the holding lower bound $\gamma = \mathrm{holdingLowerBound}\ L\ d\ k$
and the maximum degree of `tokenGraph L k`:
$(1 - \gamma) / \gamma = \Delta(\mathfrak{L}_k) / k$. -/
theorem one_sub_holdingLowerBound_div_eq_maxDegree_div {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (1 - holdingLowerBound L d k) / holdingLowerBound L d k =
      ((tokenGraph L k).maxDegree : ℝ) / (k : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := exists_inducedAvgDegree_eq_minInducedAvgDegree L hkn
  have hden_pos : 0 < (d : ℝ) + 1 - minInducedAvgDegree L k := by
    linarith [hs₀ ▸ inducedAvgDegree_le_of_isRegular L hreg s₀.1]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [show (1 - holdingLowerBound L d k) / holdingLowerBound L d k =
      (d : ℝ) - minInducedAvgDegree L k by
      rw [holdingLowerBound_def]; field_simp [hden_pos.ne']; ring, eq_div_iff hk_pos.ne']
  apply le_antisymm
  · have hdeg_s₀ := degree_tokenGraph_eq_real L hreg k s₀
    have hle_max : ((tokenGraph L k).degree s₀ : ℝ) ≤ (tokenGraph L k).maxDegree := by
      exact_mod_cast (tokenGraph L k).degree_le_maxDegree s₀
    rw [hs₀, mul_comm] at hdeg_s₀; linarith
  · have : Nonempty (tokenVerts V k) := ⟨s₀⟩
    obtain ⟨s₁, hs₁⟩ := (tokenGraph L k).exists_maximal_degree_vertex
    rw [hs₁, degree_tokenGraph_eq_real L hreg k s₁, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [minInducedAvgDegree_le L s₁]) hk_pos.le

end LazyCriterion

/-! ### 2. Unconditional Stationary Log-Inverse Bound -/

section StationaryLogBound

private lemma denom_tokenStationaryDist_eq_choose_mul {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hkn : k ≤ Fintype.card V) :
    (∑ t : tokenVerts V k, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k)) =
      ((Fintype.card V).choose k : ℝ) * (avgDegree (tokenGraph L k) + k) := by
  have hchoose_pos : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  rw [sum_denom_tokenStationaryDist, avgDegree_eq_sum_degree_div, card_tokenVerts,
    show (∑ t : tokenVerts V k, ((L.interedges t.1 t.1ᶜ).card : ℝ)) =
      ∑ t : tokenVerts V k, ((tokenGraph L k).degree t : ℝ) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [degree_tokenGraph_eq_card_interedges],
    mul_add, mul_div_cancel₀ _ hchoose_pos.ne', mul_comm (k : ℝ)]

private lemma inv_tokenStationaryDist_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hkn : k ≤ Fintype.card V)
    (w : tokenVerts V k) :
    (tokenStationaryDist L k w)⁻¹ =
      ((Fintype.card V).choose k : ℝ) * (avgDegree (tokenGraph L k) + k) /
        (((tokenGraph L k).degree w : ℝ) + k) := by
  rw [tokenStationaryDist_apply, inv_div, denom_tokenStationaryDist_eq_choose_mul L hkn,
    degree_tokenGraph_eq_card_interedges]

private lemma le_choose_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with hkm | hkm
      · subst hkm
        rw [← Nat.choose_symm (Nat.le_succ k), show k + 1 - k = 1 by omega, Nat.choose_one_right]
      · have hpas := Nat.choose_succ_succ m (k - 1)
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show k - 1 + 1 = k by omega] at hpas
        have := Nat.choose_pos (n := m) (k := k - 1) (by omega)
        have := ih (by omega) hkm; omega

/-- For $1 \le d$ and $1 \le k < n$, `paperXi n d k` exceeds $\log 2 > 1 / 2$. -/
theorem log_two_lt_paperXi {n d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k < n) :
    Real.log 2 < paperXi n d k := by
  have hchoose : 2 ≤ n.choose k := by have := le_choose_of_lt hk1 hkn; omega
  have hlog1 : Real.log 2 ≤ Real.log (n.choose k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hchoose)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hnk : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiv1 : 1 ≤ ((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1) :=
    (one_le_div hn1).mpr (by nlinarith)
  have hdiv2 : 0 < (k : ℝ) / (d : ℝ) := by positivity
  rw [paperXi_def]; linarith [Real.log_pos (by linarith :
    1 < ((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1) + (k : ℝ) / d)]

/-- Unconditional upper bound on the inverse stationary probability of any $k$-subset $w$:
$(\pi_k^{\mathrm{MC}}(w))^{-1} \le \exp(\xi(|V|, d, k))$ for every $d$-regular graph $L$ with
$1 \le d$ and $1 \le k < |V|$. -/
theorem inv_tokenStationaryDist_le_exp_paperXi {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) (w : tokenVerts V k) :
    (tokenStationaryDist L k w)⁻¹ ≤ Real.exp (paperXi (Fintype.card V) d k) := by
  set n := Fintype.card V
  set α : ℝ := ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)
  have hn2 : 2 ≤ n := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    linarith
  have hα_nn : 0 ≤ α := div_nonneg hnk_nn hn1_pos.le
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have harg_pos : 0 < ((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1) + (k : ℝ) / (d : ℝ) := by
    positivity
  have hexp : Real.exp (paperXi n d k) = (n.choose k : ℝ) * ((k : ℝ) * α + (k : ℝ) / (d : ℝ)) := by
    rw [paperXi_def, Real.exp_add, Real.exp_log hchoose_pos, Real.exp_log harg_pos]
    dsimp [α]; ring
  rw [inv_tokenStationaryDist_eq L hkn.le w, hexp, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hchoose_pos.le
  rw [avgDegree_tokenGraph L hreg hk1 hkn.le hn2,
    show (d : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) = (d : ℝ) * (k : ℝ) * α by
      dsimp [α]; ring]
  have hnum_nn : 0 ≤ (d : ℝ) * (k : ℝ) * α + (k : ℝ) := by positivity
  by_cases hdk : d ≤ k
  · have hdeg_ge : (k : ℝ) ≤ ((tokenGraph L k).degree w : ℝ) + (k : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) ((tokenGraph L k).degree w)]
    have hdR : (d : ℝ) ≤ k := by exact_mod_cast hdk
    calc
      ((d : ℝ) * (k : ℝ) * α + (k : ℝ)) / (((tokenGraph L k).degree w : ℝ) + (k : ℝ))
          ≤ ((d : ℝ) * (k : ℝ) * α + (k : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hk_pos hdeg_ge
      _ = (d : ℝ) * α + 1 := by field_simp [hk_pos.ne']
      _ ≤ (k : ℝ) * α + (k : ℝ) / (d : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hdR hα_nn) ((one_le_div hd_pos).mpr hdR)
  · push Not at hdk
    have h2e : 2 * inducedEdgeCount L w.1 ≤ k * (k - 1) := by
      have hle0 : inducedEdgeCount L w.1 ≤ w.1.card.choose 2 := by
        rw [inducedEdgeCount_def]
        simpa [Fintype.card_coe] using (L.induce (w.1 : Set V)).card_edgeFinset_le_card_choose_two
      rw [w.2] at hle0
      have hch : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      omega
    have hdeg_id := degree_tokenGraph_add_twice_inducedEdgeCount L hreg k w
    have hdeg_nat : k * (d + 1 - k) ≤ (tokenGraph L k).degree w := by
      have : k * (d + 1 - k) + k * (k - 1) = k * d := by
        rw [← Nat.mul_add, show d + 1 - k + (k - 1) = d by omega]
      omega
    set m : ℝ := (d : ℝ) + 2 - (k : ℝ)
    have hdkR : (k : ℝ) + 1 ≤ d := by exact_mod_cast hdk
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hdeg_ge : (k : ℝ) * m ≤ ((tokenGraph L k).degree w : ℝ) + (k : ℝ) := by
      have hR : ((k * (d + 1 - k) : ℕ) : ℝ) ≤ ((tokenGraph L k).degree w : ℝ) := by
        exact_mod_cast hdeg_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ d + 1), Nat.cast_add, Nat.cast_one] at hR
      dsimp [m]; linarith
    have hdm : (d : ℝ) ≤ (k : ℝ) * m := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (k : ℝ) * m - (d : ℝ) = ((k : ℝ) - 1) * ((d : ℝ) - (k : ℝ)) + (k : ℝ) := by
        dsimp [m]; ring
      nlinarith
    calc
      ((d : ℝ) * (k : ℝ) * α + (k : ℝ)) / (((tokenGraph L k).degree w : ℝ) + (k : ℝ))
          ≤ ((d : ℝ) * (k : ℝ) * α + (k : ℝ)) / ((k : ℝ) * m) :=
        div_le_div_of_nonneg_left hnum_nn (mul_pos hk_pos hm_pos) hdeg_ge
      _ = ((d : ℝ) / m) * α + 1 / m := by field_simp [hk_pos.ne', hm_pos.ne']
      _ ≤ (k : ℝ) * α + (k : ℝ) / (d : ℝ) := add_le_add
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr hdm) hα_nn)
        ((div_le_div_iff₀ hm_pos hd_pos).mpr (by linarith))

/-- Unconditional logarithmic stationary-distribution bound:
$\log(\pi_k^{\mathrm{MC}}(w)^{-1}) \le \xi(|V|, d, k)$ for every $d$-regular graph $L$ with
$1 \le d$, $1 \le k < |V|$, and any $w \in \mathfrak{V}_k$. -/
theorem log_inv_tokenStationaryDist_le_paperXi {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) (w : tokenVerts V k) :
    Real.log ((tokenStationaryDist L k w)⁻¹) ≤ paperXi (Fintype.card V) d k :=
  (Real.log_le_log (inv_pos.mpr (tokenStationaryDist_pos L hk1 hkn.le w))
    (inv_tokenStationaryDist_le_exp_paperXi hreg hd hk1 hkn w)).trans_eq (Real.log_exp _)

end StationaryLogBound

/-! ### 3. Conductance, Cheeger Spectral-Gap Bridge, and Mohar Connectivity Bounds -/

section ConductanceAndIsoperimetry

/-- Bottleneck conductance $\Phi_*(P, \pi)$ of a matrix $P$ with respect to weights $\pi$ on a
finite state space $S$: the infimum of $(\sum_{x \in A} \sum_{y \in A^c} \pi(x) P(x, y)) /
(\sum_{x \in A} \pi(x))$ over subsets $A \subseteq S$ with $0 < \sum_{x \in A} \pi(x) \le 1 / 2$,
or $1$ when no such subset exists. -/
noncomputable def matrixConductance {S : Type*} [Fintype S] (P : Matrix S S ℝ) (π : S → ℝ) : ℝ := by
  classical
  exact if {A : Set S | 0 < ∑ x : S, A.indicator π x ∧
      ∑ x : S, A.indicator π x ≤ 1 / 2}.Nonempty then
    sInf ((fun A : Set S ↦
      (∑ x : S, ∑ y : S, A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ π x * P x y) y) x) /
        ∑ x : S, A.indicator π x) ''
      {A : Set S | 0 < ∑ x : S, A.indicator π x ∧ ∑ x : S, A.indicator π x ≤ 1 / 2})
  else 1

/-- Definitional unfolding of `matrixConductance`. -/
theorem matrixConductance_def {S : Type*} [Fintype S] (P : Matrix S S ℝ) (π : S → ℝ)
    [Decidable ({A : Set S | 0 < ∑ x : S, A.indicator π x ∧
      ∑ x : S, A.indicator π x ≤ 1 / 2}.Nonempty)] :
    matrixConductance P π =
      if {A : Set S | 0 < ∑ x : S, A.indicator π x ∧
          ∑ x : S, A.indicator π x ≤ 1 / 2}.Nonempty then
        sInf ((fun A : Set S ↦
          (∑ x : S, ∑ y : S, A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ π x * P x y) y) x) /
            ∑ x : S, A.indicator π x) ''
          {A : Set S | 0 < ∑ x : S, A.indicator π x ∧ ∑ x : S, A.indicator π x ≤ 1 / 2})
      else 1 := by
  unfold matrixConductance; split_ifs <;> rfl

private lemma sum_indicator_coe_finset {S : Type*} [Fintype S] (π : S → ℝ) (A : Finset S) :
    (∑ x : S, (A : Set S).indicator π x) = ∑ x ∈ A, π x := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem hx _
  · intro x _ hx; exact Set.indicator_of_notMem hx _

private lemma sum_indicator_cut_coe_finset {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) :
    (∑ x : S, ∑ y : S,
      (A : Set S).indicator (fun x ↦ (A : Set S)ᶜ.indicator (fun y ↦ π x * P x y) y) x) =
      ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxA : x ∈ (A : Set S) := hx
    simp_rw [show ∀ y : S,
        (A : Set S).indicator (fun x ↦ (A : Set S)ᶜ.indicator (fun y ↦ π x * P x y) y) x =
          (A : Set S)ᶜ.indicator (fun y ↦ π x * P x y) y from fun _ ↦ Set.indicator_of_mem hxA _]
    rw [← Finset.sum_subset (Finset.subset_univ Aᶜ)]
    · refine Finset.sum_congr rfl fun y hy ↦
        Set.indicator_of_mem (by simpa using Finset.mem_compl.mp hy) _
    · intro y _ hy; exact Set.indicator_of_notMem (by simpa [Finset.mem_compl] using hy) _
  · intro x _ hx
    exact Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem (show x ∉ (A : Set S) from hx) _

/-- Finite-subset formula for `matrixConductance` on a type with `[DecidableEq S]`. -/
theorem matrixConductance_eq_finset_ite {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ)
    [Decidable ({B : Finset S | 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2}.Nonempty)] :
    matrixConductance P π =
      if {B : Finset S | 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2}.Nonempty then
        sInf ((fun B : Finset S ↦ (∑ x ∈ B, ∑ y ∈ Bᶜ, π x * P x y) / ∑ x ∈ B, π x) ''
          {B : Finset S | 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2})
      else 1 := by
  classical
  have himg : (fun A : Set S ↦
      (∑ x : S, ∑ y : S, A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ π x * P x y) y) x) /
        ∑ x : S, A.indicator π x) ''
        {A : Set S | 0 < ∑ x : S, A.indicator π x ∧ ∑ x : S, A.indicator π x ≤ 1 / 2} =
      (fun B : Finset S ↦ (∑ x ∈ B, ∑ y ∈ Bᶜ, π x * P x y) / ∑ x ∈ B, π x) ''
        {B : Finset S | 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2} := by
    ext r; constructor
    · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
      let B : Finset S := Finset.univ.filter (· ∈ A)
      have hBA : (B : Set S) = A := by ext x; simp [B]
      rw [← hBA, sum_indicator_coe_finset] at h1 h2
      refine ⟨B, ⟨h1, h2⟩, ?_⟩
      dsimp only; rw [← hBA, sum_indicator_cut_coe_finset, sum_indicator_coe_finset]
    · rintro ⟨B, ⟨h1, h2⟩, rfl⟩
      refine ⟨(B : Set S), by rw [Set.mem_ofPred_eq, sum_indicator_coe_finset]; exact ⟨h1, h2⟩, ?_⟩
      dsimp only; rw [sum_indicator_cut_coe_finset, sum_indicator_coe_finset]
  rw [matrixConductance_def, himg]
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨_, ⟨B, hB, _⟩⟩ := himg ▸ h1.image _; exact absurd ⟨B, hB⟩ h2
  · obtain ⟨_, ⟨A, hA, _⟩⟩ := himg.symm ▸ h2.image _; exact absurd ⟨A, hA⟩ h1
  · rfl

/-- Every valid cut $A \subseteq S$ with $0 < \pi(A) \le 1 / 2$ bounds `matrixConductance P π`
above. -/
theorem matrixConductance_le_div {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) {A : Finset S}
    (hpos : 0 < ∑ x ∈ A, π x) (hhalf : ∑ x ∈ A, π x ≤ 1 / 2) :
    matrixConductance P π ≤ (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y) / ∑ x ∈ A, π x := by
  classical
  have hne : {B : Finset S | 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2}.Nonempty :=
    ⟨A, hpos, hhalf⟩
  rw [matrixConductance_eq_finset_ite P π]
  split_ifs
  exact csInf_le (Set.toFinite _).bddBelow ⟨A, ⟨hpos, hhalf⟩, rfl⟩

/-- When a valid cut exists, `matrixConductance P π` is attained by some finite subset $A$. -/
theorem exists_finset_matrixConductance_eq {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ)
    (hne : {A : Finset S | 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2}.Nonempty) :
    ∃ A : Finset S, (0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2) ∧
      (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y) / ∑ x ∈ A, π x = matrixConductance P π := by
  classical
  obtain ⟨A, hA, hEq⟩ := (hne.image fun B : Finset S ↦
    (∑ x ∈ B, ∑ y ∈ Bᶜ, π x * P x y) / ∑ x ∈ B, π x).csInf_mem (Set.toFinite _)
  exact ⟨A, hA, by rw [matrixConductance_eq_finset_ite P π]; split_ifs; exact hEq⟩

/-- Nonnegativity of `matrixConductance P π` when $P$ and $\pi$ have nonnegative entries. -/
theorem matrixConductance_nonneg {S : Type*} [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) : 0 ≤ matrixConductance P π := by
  classical
  by_cases hne : {A : Finset S | 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2}.Nonempty
  · obtain ⟨A, ⟨hA0, _⟩, hEq⟩ := exists_finset_matrixConductance_eq P π hne
    rw [← hEq]
    exact div_nonneg (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hπ x) (hP x y)) hA0.le
  · rw [matrixConductance_eq_finset_ite P π]; split_ifs; norm_num

private lemma toRowStochastic_mem {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Matrix.of (fun x y : S ↦ Real.toNNReal (P x y)) ∈ Matrix.rowStochastic ℝ≥0 S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun x ↦ ?_⟩
  ext; simp only [Matrix.of_apply, NNReal.coe_sum, NNReal.coe_one]
  exact (Finset.sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (hP.nonneg x y)).trans (hP.row_sum x)

private lemma matrixConductance_eq_bottleneckRatio_aux {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) :
    let M : Matrix.rowStochastic ℝ≥0 S :=
      ⟨Matrix.of (fun x y : S ↦ Real.toNNReal (P x y)), toRowStochastic_mem hP⟩
    (Matrix.rowStochastic.toKernel M).bottleneckRatio hπ_prob.toPMF.toMeasure =
      matrixConductance P π := by
  classical
  intro M; set κ := Matrix.rowStochastic.toKernel M; set μ := hπ_prob.toPMF.toMeasure
  have hμ_single : ∀ x : S, μ.real {x} = π x := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
  have hκ_single : ∀ x y : S, (κ x).real {y} = P x y := fun x y ↦ by
    rw [Measure.real, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]
    exact Real.coe_toNNReal _ (hP.nonneg x y)
  have hμ_set : ∀ A : Set S, μ.real A = ∑ x : S, A.indicator π x := fun A ↦ by
    rw [← show ((Finset.univ.filter (· ∈ A) : Finset S) : Set S) = A by ext x; simp,
      ← MeasureTheory.sum_measureReal_singleton]
    simp_rw [hμ_single]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have hflow_set : ∀ A : Set S, κ.edgeFlow μ A Aᶜ =
      ∑ x : S, ∑ y : S, A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ π x * P x y) y) x := fun A ↦ by
    rw [ProbabilityTheory.Kernel.edgeFlow_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp_rw [hμ_single, hκ_single]
  have hset_eq : {A : Set S | 0 < μ.real A ∧ μ.real A ≤ 1 / 2} =
      {A : Set S | 0 < ∑ x : S, A.indicator π x ∧ ∑ x : S, A.indicator π x ≤ 1 / 2} := by
    ext A; simp [hμ_set]
  rw [ProbabilityTheory.Kernel.bottleneckRatio_def, matrixConductance_def, show
    κ.conductanceRatio μ = fun A : Set S ↦
      (∑ x : S, ∑ y : S, A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ π x * P x y) y) x) /
        ∑ x : S, A.indicator π x by
      ext A; rw [ProbabilityTheory.Kernel.conductanceRatio_def, hflow_set, hμ_set]]
  split_ifs with h1 h2 h2
  · rw [hset_eq]
  · exact absurd (hset_eq ▸ h1) h2
  · exact absurd (hset_eq.symm ▸ h2) h1
  · rfl

private lemma matrixConductance_of_subsingleton {S : Type*} [Fintype S] [Subsingleton S]
    (P : Matrix S S ℝ) {π : S → ℝ} (hπ_prob : IsProbDist π) : matrixConductance P π = 1 := by
  classical
  have : Nonempty S := hπ_prob.nonempty
  have hempty : ¬ {A : Finset S | 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2}.Nonempty := by
    rintro ⟨A, h1, h2⟩; obtain ⟨x₀⟩ := ‹Nonempty S›
    by_cases hx₀ : x₀ ∈ A
    · have hA : A = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
      rw [hA, hπ_prob.sum_eq_one] at h2; norm_num at h2
    · have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hx₀ (Subsingleton.elim x x₀ ▸ hx)
      rw [hA, Finset.sum_empty] at h1; exact lt_irrefl 0 h1
  rw [matrixConductance_eq_finset_ite P π]; split_ifs; rfl

private lemma half_sq_matrixConductance_le_spectralGap_aux {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    matrixConductance P π ^ 2 / 2 ≤ P.spectralGap := by
  by_cases hsub : Subsingleton S
  · have : Nonempty S := hπ_prob.nonempty
    rw [Matrix.spectralGap_of_subsingleton hP, matrixConductance_of_subsingleton P hπ_prob]
    norm_num
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    let M : Matrix.rowStochastic ℝ≥0 S :=
      ⟨Matrix.of (fun x y : S ↦ Real.toNNReal (P x y)), toRowStochastic_mem hP⟩
    set κ := Matrix.rowStochastic.toKernel M
    set μ := hπ_prob.toPMF.toMeasure
    have hμ_single : ∀ x : S, μ.real {x} = π x := fun x ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ_prob.nonneg x)]
    have hκ_single : ∀ x y : S, (κ x).real {y} = P x y := fun x y ↦ by
      rw [Measure.real, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal]
      exact Real.coe_toNNReal _ (hP.nonneg x y)
    have hrev_κ : κ.IsReversible μ := by
      rw [isReversible_toKernel_iff_isReversibleMeasure]; intro x y; ext
      have hμx : ((μ {x}).toNNReal : ℝ) = π x := hμ_single x
      have hμy : ((μ {y}).toNNReal : ℝ) = π y := hμ_single y
      have hMx : (M.val x y : ℝ) = P x y := Real.coe_toNNReal _ (hP.nonneg x y)
      have hMy : (M.val y x : ℝ) = P y x := Real.coe_toNNReal _ (hP.nonneg y x)
      simp only [NNReal.coe_mul, hμx, hμy, hMx, hMy]; exact hrev x y
    rw [← matrixConductance_eq_bottleneckRatio_aux hP hπ_prob,
      Matrix.le_spectralGap_iff_forall_mul_l2Var_le hP hrev hπ_prob hπ]
    intro f
    have hvar : ProbabilityTheory.Kernel.stationaryVar μ f = l2Var π f := by
      rw [ProbabilityTheory.Kernel.stationaryVar_eq_sub_sq_mean, l2Var_def,
        ProbabilityTheory.Kernel.stationaryInner_def, ProbabilityTheory.Kernel.stationaryMean_def,
        l2Inner_def, l2Inner_def]
      simp_rw [hμ_single, mul_one]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdir : κ.dirichletEnergy μ f = P.dirichletEnergy π f := by
      rw [hrev_κ.invariant.dirichletEnergy_eq_half_sum_sq_sub,
        Matrix.dirichletEnergy_eq_half_sum_sq_sub hP (hrev.isStationaryMeasure hP)]
      simp_rw [hμ_single, hκ_single]
    rw [← hvar, ← hdir]
    exact (mul_le_mul_of_nonneg_right hrev_κ.half_sq_bottleneckRatio_le_spectralGap
      (ProbabilityTheory.Kernel.stationaryVar_nonneg μ f)).trans
        (hrev_κ.invariant.isPoincareConstant_spectralGap f)

/-- Discrete Cheeger inequality for reversible row-stochastic matrices with strictly positive
stationary probability distribution $\pi$:
$\Phi_*(P, \pi)^2 / 2 \le \gamma(P)$. -/
theorem half_sq_matrixConductance_le_spectralGap {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    matrixConductance P π ^ 2 / 2 ≤ P.spectralGap :=
  @half_sq_matrixConductance_le_spectralGap_aux S _ _ (⊤ : MeasurableSpace S)
    (@MeasurableSingletonClass.mk S (⊤ : MeasurableSpace S)
      fun _ ↦ MeasurableSpace.measurableSet_top) P π hP hrev hπ_prob hπ

private lemma nontrivial_tokenVerts {V : Type*} [Fintype V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) : Nontrivial (tokenVerts V k) := by
  classical
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hkn.le)
  obtain ⟨u, hus⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨v, hvs⟩ := Finset.card_pos.mp (by rw [Finset.card_compl, hs]; omega : 0 < sᶜ.card)
  rw [Finset.mem_compl] at hvs
  refine ⟨⟨s, hs⟩, ⟨insert v (s.erase u), card_insert_erase_of_mem_notMem hs hus hvs⟩, fun heq ↦ ?_⟩
  have hst : s = insert v (s.erase u) := congrArg Subtype.val heq
  exact hvs (hst ▸ Finset.mem_insert_self v (s.erase u))

private lemma outCutArcCount_compl_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (A : Finset W) :
    G.toDigraph.outCutArcCount Aᶜ = G.toDigraph.outCutArcCount A := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        not_not, SimpleGraph.toDigraph_adj] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun q hq ↦ ⟨(q.2, q.1), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        not_not, SimpleGraph.toDigraph_adj] at hq ⊢
      exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩)

private lemma outCutArcCount_eq_sum_ite {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) :
    (G.toDigraph.outCutArcCount A : ℝ) =
      ∑ x ∈ A, ∑ y ∈ Aᶜ, if G.Adj x y then (1 : ℝ) else 0 := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, show
    (Finset.univ.filter fun p : W × W ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ G.toDigraph.Adj p.1 p.2) =
      (A ×ˢ Aᶜ).filter (fun p : W × W ↦ G.Adj p.1 p.2) by
      ext ⟨x, y⟩; simp [SimpleGraph.toDigraph_adj, and_assoc],
    Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma div_div_div_cancel {a b c z : ℝ} (hb : b ≠ 0) (hz : z ≠ 0) :
    a / c = (a * b / z) / (b * c / z) := by
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp [hb, hz, hc]

/-- Lower bound on the conductance of `tokenChainMatrix L k` in terms of the edge-isoperimetric
constant and maximum degree of `tokenGraph L k`:
$h_E(\mathfrak{L}_k) / (\Delta(\mathfrak{L}_k) + k) \le
\Phi_*(P_k^{\mathrm{MC}}, \pi_k^{\mathrm{MC}})$ for $1 \le k < |V|$. -/
theorem edgeIsoperimetric_div_maxDegree_add_le_matrixConductance
    {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) :
    (tokenGraph L k).edgeIsoperimetric / (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ≤
      matrixConductance (tokenChainMatrix L k) (tokenStationaryDist L k) := by
  let Z : ℝ := ∑ u : tokenVerts V k, (((L.interedges u.1 u.1ᶜ).card : ℝ) + k)
  have hZ_pos : 0 < Z := denom_tokenStationaryDist_pos L hk1 hkn.le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmax_pos : 0 < ((tokenGraph L k).maxDegree : ℝ) + (k : ℝ) := by positivity
  have hπ_prob : IsProbDist (tokenStationaryDist L k) := isProbDist_tokenStationaryDist L hk1 hkn.le
  have hnt : Nontrivial (tokenVerts V k) := nontrivial_tokenVerts hk1 hkn
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (tokenStationaryDist L k)
  have hne : {A : Finset (tokenVerts V k) |
      0 < ∑ s ∈ A, tokenStationaryDist L k s ∧
        ∑ s ∈ A, tokenStationaryDist L k s ≤ 1 / 2}.Nonempty :=
    ⟨{s₀}, by rw [Finset.sum_singleton]; exact tokenStationaryDist_pos L hk1 hkn.le s₀,
      by rw [Finset.sum_singleton, ← hs₀]; exact hπ_prob.inf'_le_half⟩
  obtain ⟨A, ⟨hA_pos, hA_half⟩, hA_eq⟩ :=
    exists_finset_matrixConductance_eq (tokenChainMatrix L k) (tokenStationaryDist L k) hne
  rw [← hA_eq]
  have hflow : (∑ s ∈ A, ∑ t ∈ Aᶜ, tokenStationaryDist L k s * tokenChainMatrix L k s t) =
      ((tokenGraph L k).toDigraph.outCutArcCount A : ℝ) / Z := by
    rw [outCutArcCount_eq_sum_ite (tokenGraph L k) A, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne_st : s ≠ t := fun h ↦ (Finset.mem_compl.mp ht) (h ▸ hs)
    by_cases hadj : (tokenGraph L k).Adj s t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      exact tokenStationaryDist_mul_tokenChainMatrix_of_adj_symmDiff L hk1 hadj
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, zero_div,
        tokenChainMatrix_of_not_adj_of_ne L hne_st hadj, mul_zero]
  have hπ_le : ∀ B : Finset (tokenVerts V k),
      ∑ s ∈ B, tokenStationaryDist L k s ≤
        (B.card : ℝ) * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) / Z := fun B ↦ by
    refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc])
    rw [tokenStationaryDist_apply, ← degree_tokenGraph_eq_card_interedges L k s]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right ((tokenGraph L k).degree_le_maxDegree s) k) hZ_pos.le
  rw [hflow]
  have hcut_ge : ∀ B : Finset (tokenVerts V k),
      0 < B.card → 2 * B.card ≤ Fintype.card (tokenVerts V k) →
      (tokenGraph L k).toDigraph.outCutArcCount B =
        (tokenGraph L k).toDigraph.outCutArcCount A →
      ∑ s ∈ A, tokenStationaryDist L k s ≤ ∑ s ∈ B, tokenStationaryDist L k s →
      (tokenGraph L k).edgeIsoperimetric / (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ≤
        (((tokenGraph L k).toDigraph.outCutArcCount A : ℝ) / Z) /
          ∑ s ∈ A, tokenStationaryDist L k s := fun B hBc hB2 hBeq hBmass ↦ by
    have hBR_pos : (0 : ℝ) < B.card := by exact_mod_cast hBc
    have hiso := (tokenGraph L k).edgeIsoperimetric_le_div hBc hB2
    rw [hBeq, le_div_iff₀ hBR_pos] at hiso
    exact (div_div_div_cancel hBR_pos.ne' hZ_pos.ne').trans_le
      ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hiso hZ_pos.le)
        (div_nonneg (mul_nonneg hBR_pos.le hmax_pos.le) hZ_pos.le)).trans
        (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) hZ_pos.le) hA_pos
          (hBmass.trans (hπ_le B))))
  by_cases hcard : 2 * A.card ≤ Fintype.card (tokenVerts V k)
  · exact hcut_ge A (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty fun h0 ↦ by
      rw [h0, Finset.sum_empty] at hA_pos; exact lt_irrefl 0 hA_pos)) hcard rfl le_rfl
  · have hcompl_sum :
        ∑ s ∈ Aᶜ, tokenStationaryDist L k s = 1 - ∑ s ∈ A, tokenStationaryDist L k s := by
      linarith [Finset.sum_add_sum_compl A (tokenStationaryDist L k), hπ_prob.sum_eq_one]
    have hAc_pos_sum : 0 < ∑ s ∈ Aᶜ, tokenStationaryDist L k s := by linarith
    have hAc_card : 2 * Aᶜ.card ≤ Fintype.card (tokenVerts V k) := by
      have : Fintype.card (tokenVerts V k) = Fintype.card {s : Finset V // s.card = k} := rfl
      have := Finset.card_add_card_compl A; omega
    exact hcut_ge Aᶜ (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty fun h0 ↦ by
      rw [h0, Finset.sum_empty] at hAc_pos_sum; exact lt_irrefl 0 hAc_pos_sum)) hAc_card
      (outCutArcCount_compl_eq (tokenGraph L k) A) (by linarith)

private lemma walk_exists_crossing_edge {W : Type*} {G : SimpleGraph W} {A : Finset W}
    {u v : W} (w : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a b : W, G.Adj a b ∧ a ∈ A ∧ b ∉ A := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ A
    · exact ih hy hv
    · exact ⟨x, y, hxy, hu, hy⟩

/-- Mohar's edge-connectivity lower bound on the edge-isoperimetric constant: on any finite simple
graph $G$ with $|W| \ge 2$ and edge connectivity at least $m$,
$2 m / |W| \le h_E(G)$. -/
theorem two_mul_le_edgeIsoperimetric_of_le_edgeConnectivity {W : Type*} [Fintype W]
    (G : SimpleGraph W) {m : ℕ} (hW : 2 ≤ Fintype.card W)
    (hm : (m : ℕ∞) ≤ G.edgeConnectivity) :
    2 * (m : ℝ) / (Fintype.card W : ℝ) ≤ G.edgeIsoperimetric := by
  classical
  obtain ⟨A, hA_pos, hA_half, hA_eq⟩ := G.exists_finset_edgeIsoperimetric_eq hW
  rw [hA_eq]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hA_pos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_compl]; omega : 0 < Aᶜ.card)
  rw [Finset.mem_compl] at hv
  let F : Finset (Sym2 W) := G.edgeFinset.filter fun e ↦ ∃ a ∈ A, ∃ b ∉ A, e = s(a, b)
  have hm_le : m ≤ G.toDigraph.outCutArcCount A := by
    by_contra! hlt
    have hF_lt : (F : Set (Sym2 W)).encard < (m : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, ← G.outCutArcCount_toDigraph_eq_card_crossingEdges A]
      exact_mod_cast hlt
    obtain ⟨w⟩ := (SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mpr hm u v) hF_lt
    obtain ⟨a, b, hadj_del, ha, hb⟩ := walk_exists_crossing_edge w hu hv
    rw [SimpleGraph.deleteEdges_adj] at hadj_del
    exact hadj_del.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr hadj_del.1, a, ha, b, hb, rfl⟩))
  have hAR_pos : (0 : ℝ) < A.card := by exact_mod_cast hA_pos
  have h2R : 2 * (A.card : ℝ) ≤ Fintype.card W := by exact_mod_cast hA_half
  refine le_trans ((div_le_div_iff₀ (by positivity) hAR_pos).mpr (by nlinarith) :
    _ ≤ (m : ℝ) / (A.card : ℝ)) ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hAR_pos.le

/-- Mohar's vertex-connectivity lower bound on the edge-isoperimetric constant: on any finite
simple graph $G$ with $|W| \ge 2$ and vertex connectivity at least $m$,
$2 m / |W| \le h_E(G)$. -/
theorem two_mul_le_edgeIsoperimetric_of_le_vertexConnectivity {W : Type*} [Fintype W]
    (G : SimpleGraph W) {m : ℕ} (hW : 2 ≤ Fintype.card W)
    (hm : (m : ℕ∞) ≤ G.vertexConnectivity) :
    2 * (m : ℝ) / (Fintype.card W : ℝ) ≤ G.edgeIsoperimetric :=
  two_mul_le_edgeIsoperimetric_of_le_edgeConnectivity G hW
    (hm.trans G.vertexConnectivity_le_edgeConnectivity)

/-- Every connected finite simple graph on at least $2$ vertices has strictly positive
edge-isoperimetric constant. -/
theorem edgeIsoperimetric_pos_of_connected {W : Type*} [Fintype W] {G : SimpleGraph W}
    (hG : G.Connected) (hW : 2 ≤ Fintype.card W) : 0 < G.edgeIsoperimetric := by
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty W := hG.nonempty
  have hvc := (G.isVertexConnected_iff_le_vertexConnectivity 1).mp
    (G.isVertexConnected_one.mpr ⟨hG, hnt⟩)
  exact (by positivity : (0 : ℝ) < 2 * ((1 : ℕ) : ℝ) / (Fintype.card W : ℝ)).trans_le
    (two_mul_le_edgeIsoperimetric_of_le_vertexConnectivity G hW hvc)

/-- On a connected graph $L$ with $1 \le k < |V|$, `tokenGraph L k` has strictly positive
edge-isoperimetric constant and `tokenChainMatrix L k` has strictly positive conductance. -/
theorem edgeIsoperimetric_and_matrixConductance_pos {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) :
    0 < (tokenGraph L k).edgeIsoperimetric ∧
      0 < matrixConductance (tokenChainMatrix L k) (tokenStationaryDist L k) := by
  have hnt : Nontrivial (tokenVerts V k) := nontrivial_tokenVerts hk1 hkn
  have he_pos : 0 < (tokenGraph L k).edgeIsoperimetric :=
    edgeIsoperimetric_pos_of_connected (connected_tokenGraph hL hkn.le) Fintype.one_lt_card
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  exact ⟨he_pos, (div_pos he_pos (by positivity)).trans_le
    (edgeIsoperimetric_div_maxDegree_add_le_matrixConductance L hk1 hkn)⟩

end ConductanceAndIsoperimetry

/-! ### 4. Pointwise Relative-Error Contraction, Holding Gap, and Repaired Mixing Bounds -/

section RepairedConvergenceSpeed

/-- Pointwise relative-error contraction for a finite reversible row-stochastic matrix $P$ with
strictly positive stationary distribution $\pi$:
$|(P^t)(v, w) - \pi(w)| / \pi(w) \le \lambda_*(P)^t / \sqrt{\pi(v)\,\pi(w)}$. -/
theorem abs_pow_sub_div_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (t : ℕ) (v w : S) :
    |((P ^ t) v w - π w) / π w| ≤ P.secondEigenvalueAbs ^ t / √(π v * π w) := by
  set f : S → ℝ := Matrix.pointwiseTestFun π v
  have hsingle : π w * ((P ^ t *ᵥ f) w) ^ 2 ≤ l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) := by
    rw [l2Inner_def]
    simpa [sq] using Finset.single_le_sum
      (fun y _ ↦ mul_nonneg (hπ y).le (mul_self_nonneg ((P ^ t *ᵥ f) y))) (Finset.mem_univ w)
  have hcontr : l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) ≤
      P.secondEigenvalueAbs ^ (2 * t) * ((1 - π v) / π v) :=
    Matrix.l2Inner_pointwiseTestFun_self hπ_prob (hπ v) ▸
      Matrix.l2Inner_pow_mulVec_le hP hrev hπ_prob hπ t
        (Matrix.l2Inner_pointwiseTestFun_one hπ_prob (hπ v))
  have h1sub : (1 - π v) / π v ≤ 1 / π v :=
    div_le_div_of_nonneg_right (by linarith [hπ v]) (hπ v).le
  have hprod_pos : 0 < π v * π w := mul_pos (hπ v) (hπ w)
  have hstep : π w * ((P ^ t *ᵥ f) w) ^ 2 ≤ P.secondEigenvalueAbs ^ (2 * t) / π v :=
    (hsingle.trans hcontr).trans
      ((mul_le_mul_of_nonneg_left h1sub
        (pow_nonneg (Matrix.secondEigenvalueAbs_nonneg P) _)).trans_eq (mul_one_div _ _))
  have hsq : ((P ^ t *ᵥ f) w) ^ 2 ≤ (P.secondEigenvalueAbs ^ t / √(π v * π w)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hprod_pos.le, ← pow_mul, mul_comm t 2, le_div_iff₀ hprod_pos]
    linarith [(le_div_iff₀ (hπ v)).mp hstep]
  have habs : |(P ^ t *ᵥ f) w| ≤ P.secondEigenvalueAbs ^ t / √(π v * π w) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq
      (div_nonneg (pow_nonneg (Matrix.secondEigenvalueAbs_nonneg P) t) (Real.sqrt_nonneg _)))
  rwa [Matrix.pow_mulVec_pointwiseTestFun hP hrev hπ t v w] at habs

/-- Gershgorin diagonal holding lower bound on real eigenvalues of a row-stochastic matrix:
if $P(x, x) \ge \gamma$ for all $x \in S$, then every $r \in \mathrm{spectrum}\ \mathbb{R}\ P$
satisfies $2 \gamma - 1 \le r$. -/
theorem two_mul_sub_one_le_of_mem_spectrum_of_le_diag {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {γ : ℝ} (hP : IsStochasticMatrix P) (hdiag : ∀ x, γ ≤ P x x)
    {r : ℝ} (hr : r ∈ spectrum ℝ P) : 2 * γ - 1 ≤ r := by
  obtain ⟨f, hf_ne, hPf⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hf_ne
  have : Nonempty S := ⟨y₀⟩
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : S ↦ |f x|)
  set M : ℝ := |f x₀|
  have hM_ge : ∀ y : S, |f y| ≤ M := fun y ↦
    hx₀ ▸ Finset.le_sup' (fun x : S ↦ |f x|) (Finset.mem_univ y)
  have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hy₀) (hM_ge y₀)
  have heq : (r - P x₀ x₀) * f x₀ = ∑ y ∈ Finset.univ.erase x₀, P x₀ y * f y := by
    have hrow := congrFun hPf x₀
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at hrow; linarith
  have habs : |r - P x₀ x₀| * M ≤ (1 - P x₀ x₀) * M := calc
    |r - P x₀ x₀| * M = |∑ y ∈ Finset.univ.erase x₀, P x₀ y * f y| := by rw [← abs_mul, heq]
    _ ≤ ∑ y ∈ Finset.univ.erase x₀, P x₀ y * M := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg x₀ y)]
        exact mul_le_mul_of_nonneg_left (hM_ge y) (hP.nonneg x₀ y))
    _ = (1 - P x₀ x₀) * M := by
      rw [← Finset.sum_mul]; congr 1
      have hsum := Finset.add_sum_erase Finset.univ (fun y ↦ P x₀ y) (Finset.mem_univ x₀)
      rw [hP.row_sum x₀] at hsum; linarith
  linarith [(abs_le.mp (le_of_mul_le_mul_right habs hM_pos)).1, hdiag x₀]

/-- On a nontrivial finite space, if a row-stochastic matrix $P$ satisfies $P(x, x) \ge \gamma$
for all $x$, then $\Phi_*(P, \pi) \le 1 - \gamma$. -/
theorem matrixConductance_le_one_sub_of_le_diag {S : Type*} [Fintype S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {γ : ℝ} (hdiag : ∀ x, γ ≤ P x x) :
    matrixConductance P π ≤ 1 - γ := by
  classical
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty π
  refine (matrixConductance_le_div P π (A := {x₀}) (by rw [Finset.sum_singleton]; exact hπ x₀)
    (by rw [Finset.sum_singleton, ← hx₀]; exact hπ_prob.inf'_le_half)).trans ?_
  rw [Finset.sum_singleton, Finset.sum_singleton, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ (hπ x₀).ne',
    show ({x₀} : Finset S)ᶜ = Finset.univ.erase x₀ by ext y; simp [eq_comm]]
  have hsum := Finset.add_sum_erase Finset.univ (fun y ↦ P x₀ y) (Finset.mem_univ x₀)
  rw [hP.row_sum x₀] at hsum; linarith [hdiag x₀]

/-- Combined Cheeger and holding-probability lower bound on `absSpectralGap`:
$\min(\Phi_*(P, \pi)^2 / 2, 2 \gamma) \le \gamma_*(P)$ for every reversible row-stochastic matrix
with $P(x, x) \ge \gamma$ on a finite space with $\pi > 0$. -/
theorem min_half_sq_matrixConductance_two_mul_le_absSpectralGap {S : Type*} [Fintype S]
    [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ} {γ : ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hdiag : ∀ x, γ ≤ P x x) :
    min (matrixConductance P π ^ 2 / 2) (2 * γ) ≤ P.absSpectralGap := by
  by_cases hsub : Subsingleton S
  · rw [Matrix.absSpectralGap_def, Matrix.secondEigenvalueAbs_eq_zero_of_subsingleton
      hP hrev hπ_prob hπ, sub_zero, matrixConductance_of_subsingleton P hπ_prob]
    exact (min_le_left _ _).trans (by norm_num)
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Matrix.meanZeroFin_nonempty hπ_prob)
      (fun i ↦ |Matrix.meanZeroEigenvalues hP hrev hπ i|)
    set r := Matrix.meanZeroEigenvalues hP hrev hπ j
    have hr_abs : |r| = P.secondEigenvalueAbs := by
      rw [Matrix.secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues hP hrev hπ_prob hπ, hj]
    have hr_low : 2 * γ - 1 ≤ r := two_mul_sub_one_le_of_mem_spectrum_of_le_diag hP hdiag
      (Matrix.meanZeroEigenvalues_mem_spectrum_real hP hrev hπ_prob hπ j)
    have hr_le : r ≤ P.secondEigenvalue := by
      rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
      exact Finset.le_sup' (Matrix.meanZeroEigenvalues hP hrev hπ) (Finset.mem_univ j)
    have hcheeger := half_sq_matrixConductance_le_spectralGap hP hrev hπ_prob hπ
    rw [Matrix.spectralGap_def] at hcheeger
    rw [Matrix.absSpectralGap_def, ← hr_abs]
    rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0]; exact (min_le_left _ _).trans (by linarith)
    · rw [abs_of_neg hr0]; exact (min_le_right _ _).trans (by linarith)

/-- Non-lazy conductance spectral-gap inequality on a nontrivial finite state space: when
$0 \le \gamma \le 1 / 2$ and $P(x, x) \ge \gamma$ for all $x \in S$,
$\frac{\gamma^2}{2 (1 - \gamma)^2} \Phi_*(P, \pi)^2 \le \gamma_*(P)$. -/
theorem sq_div_mul_sq_matrixConductance_le_absSpectralGap {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ} {γ : ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hγ0 : 0 ≤ γ) (hγ_half : γ ≤ 1 / 2) (hdiag : ∀ x, γ ≤ P x x) :
    (γ ^ 2 / (2 * (1 - γ) ^ 2)) * matrixConductance P π ^ 2 ≤ P.absSpectralGap := by
  refine le_trans ?_ (min_half_sq_matrixConductance_two_mul_le_absSpectralGap hP hrev hπ_prob hπ
    hdiag)
  set Φ := matrixConductance P π
  have hΦ_nn : 0 ≤ Φ := matrixConductance_nonneg hP.nonneg hπ_prob.nonneg
  have hΦ_le : Φ ≤ 1 - γ := matrixConductance_le_one_sub_of_le_diag hP hπ_prob hπ hdiag
  have h1γ_pos : 0 < 1 - γ := by linarith
  refine le_min ?_ ?_
  · have hrat : γ ^ 2 / (1 - γ) ^ 2 ≤ 1 :=
      (div_le_one (pow_pos h1γ_pos 2)).mpr (pow_le_pow_left₀ hγ0 (by linarith) 2)
    rw [show (γ ^ 2 / (2 * (1 - γ) ^ 2)) * Φ ^ 2 = (γ ^ 2 / (1 - γ) ^ 2) * (Φ ^ 2 / 2) by
      field_simp [h1γ_pos.ne']]
    exact (mul_le_mul_of_nonneg_right hrat (by positivity)).trans_eq (one_mul _)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΦ_nn hΦ_le 2) (by positivity)).trans
      ((by field_simp [h1γ_pos.ne'] : _ = γ ^ 2 / 2).trans_le (by nlinarith))

private lemma one_le_degree_of_connected_regular {V : Type*} [Fintype V] {L : SimpleGraph V}
    [DecidableRel L.Adj] {d : ℕ} (hL : L.Connected) (hreg : L.IsRegularOfDegree d)
    (hV : 2 ≤ Fintype.card V) : 1 ≤ d := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hL u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ y _ hadj _ =>
    have hdeg_pos : 0 < L.degree u := Finset.card_pos.mpr ⟨y, (L.mem_neighborFinset u y).mpr hadj⟩
    rw [hreg u] at hdeg_pos; omega

/-- Repaired spectral relaxation-time convergence bound for `tokenChainMatrix L k` on any connected
$d$-regular graph $L$ with $1 \le k < |V|$: for every $\varepsilon > 0$, $v, w \in \mathfrak{V}_k$,
and $t \ge \tau_{\mathrm{rel}}(P_k^{\mathrm{MC}}) (\log(1 / \varepsilon) + \xi(|V|, d, k))$,
the $t$-step relative error at $(v, w)$ is at most $\varepsilon$. -/
theorem convergence_speed_relaxationTime_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) (v w : tokenVerts V k) {t : ℕ}
    (ht : (tokenChainMatrix L k).relaxationTime *
      (Real.log (1 / ε) + paperXi (Fintype.card V) d k) ≤ (t : ℝ)) :
    |((tokenChainMatrix L k ^ t) v w - tokenStationaryDist L k w) /
      tokenStationaryDist L k w| ≤ ε := by
  have hd : 1 ≤ d := one_le_degree_of_connected_regular hL hreg (by omega)
  have hP := isStochasticMatrix_tokenChainMatrix L hk1
  have hrev := isReversibleMeasure_tokenChainMatrix L k
  have hπ_prob := isProbDist_tokenStationaryDist L hk1 hkn.le
  have hπ := tokenStationaryDist_pos L hk1 hkn.le
  have hgap_pos := Matrix.absSpectralGap_pos_of_isPrimitive hP (isPrimitive_tokenChainMatrix hL hk1)
  have hpt := abs_pow_sub_div_le hP hrev hπ_prob hπ t v w
  rw [div_eq_mul_one_div ((tokenChainMatrix L k).secondEigenvalueAbs ^ t)] at hpt
  have hexp_pow : (tokenChainMatrix L k).secondEigenvalueAbs ^ t ≤
      Real.exp (-((t : ℝ) * (tokenChainMatrix L k).absSpectralGap)) := by
    have h1 : (tokenChainMatrix L k).secondEigenvalueAbs ≤
        Real.exp (-(tokenChainMatrix L k).absSpectralGap) := by
      have := Real.add_one_le_exp (-(tokenChainMatrix L k).absSpectralGap)
      rw [Matrix.absSpectralGap_def] at this ⊢; linarith
    exact (pow_le_pow_left₀ (Matrix.secondEigenvalueAbs_nonneg _) h1 t).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  have hsqrt_inv : 1 / √(tokenStationaryDist L k v * tokenStationaryDist L k w) ≤
      Real.exp (paperXi (Fintype.card V) d k) := by
    rw [one_div, ← Real.sqrt_inv, mul_inv]
    exact (Real.sqrt_le_sqrt (mul_le_mul
      (inv_tokenStationaryDist_le_exp_paperXi hreg hd hk1 hkn v)
      (inv_tokenStationaryDist_le_exp_paperXi hreg hd hk1 hkn w)
      (inv_nonneg.mpr (hπ w).le) (Real.exp_pos _).le)).trans_eq
      (Real.sqrt_mul_self (Real.exp_pos _).le)
  have htg : Real.log (1 / ε) + paperXi (Fintype.card V) d k ≤
      (t : ℝ) * (tokenChainMatrix L k).absSpectralGap := by
    have hmul := mul_le_mul_of_nonneg_right ht hgap_pos.le
    rwa [mul_right_comm, Matrix.relaxationTime_mul_absSpectralGap hgap_pos.ne', one_mul] at hmul
  exact (hpt.trans (mul_le_mul hexp_pow hsqrt_inv (by positivity) (Real.exp_pos _).le)).trans
    ((by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith) :
      _ ≤ Real.exp (-Real.log (1 / ε))).trans_eq
      (by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]))

/-- Repaired geometric rate factor in the non-lazy regime:
$R_{\mathrm{nonlazy}}(L, k) = 2 \bigl(\frac{\Delta(\mathfrak{L}_k)}{k}\bigr)^2
\bigl(\frac{\Delta(\mathfrak{L}_k) + k}{h_E(\mathfrak{L}_k)}\bigr)^2$. -/
noncomputable def repairedNonlazyRate {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) : ℝ :=
  2 * (((tokenGraph L k).maxDegree : ℝ) / (k : ℝ)) ^ 2 *
    ((((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) / (tokenGraph L k).edgeIsoperimetric) ^ 2

/-- Definitional unfolding of `repairedNonlazyRate`. -/
theorem repairedNonlazyRate_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    repairedNonlazyRate L k = 2 * (((tokenGraph L k).maxDegree : ℝ) / (k : ℝ)) ^ 2 *
      ((((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) / (tokenGraph L k).edgeIsoperimetric) ^ 2 := rfl

/-- Upper bound on the relaxation time of `tokenChainMatrix L k` in the non-lazy regime
($\min_{\mathfrak{v}} \mathrm{avg\,deg}(L[\mathfrak{v}]) < d - 1$). -/
theorem relaxationTime_le_repairedNonlazyRate {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V)
    (hnonlazy : minInducedAvgDegree L k < (d : ℝ) - 1) :
    (tokenChainMatrix L k).relaxationTime ≤ repairedNonlazyRate L k := by
  have hnt : Nontrivial (tokenVerts V k) := nontrivial_tokenVerts hk1 hkn
  have hγ_pos : 0 < holdingLowerBound L d k := holdingLowerBound_pos hreg hkn.le
  have hγ_lt : holdingLowerBound L d k < 1 / 2 := by
    rw [holdingLowerBound_def, one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hgap_ge := sq_div_mul_sq_matrixConductance_le_absSpectralGap
    (isStochasticMatrix_tokenChainMatrix L hk1) (isReversibleMeasure_tokenChainMatrix L k)
    (isProbDist_tokenStationaryDist L hk1 hkn.le) (tokenStationaryDist_pos L hk1 hkn.le)
    hγ_pos.le hγ_lt.le (holdingLowerBound_le_tokenChainMatrix_self hreg hk1)
  obtain ⟨he_pos, _⟩ := edgeIsoperimetric_and_matrixConductance_pos hL hk1 hkn
  have hcond_ge := edgeIsoperimetric_div_maxDegree_add_le_matrixConductance L hk1 hkn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hratio := one_sub_holdingLowerBound_div_eq_maxDegree_div hreg hk1 hkn.le
  have h1γ_pos : 0 < 1 - holdingLowerBound L d k := by linarith
  have hΔ_pos : 0 < ((tokenGraph L k).maxDegree : ℝ) := by
    have hgt1 : 1 < (1 - holdingLowerBound L d k) / holdingLowerBound L d k :=
      (one_lt_div hγ_pos).mpr (by linarith)
    rw [hratio, one_lt_div hk_pos] at hgt1; linarith
  have hmax_pos : 0 < ((tokenGraph L k).maxDegree : ℝ) + (k : ℝ) := by positivity
  have hinv_ratio : holdingLowerBound L d k / (1 - holdingLowerBound L d k) =
      (k : ℝ) / ((tokenGraph L k).maxDegree : ℝ) := by
    have := congrArg Inv.inv hratio; rwa [inv_div, inv_div] at this
  have hlow : 1 / repairedNonlazyRate L k ≤ (tokenChainMatrix L k).absSpectralGap := by
    have h1 : 1 / repairedNonlazyRate L k =
        (holdingLowerBound L d k ^ 2 / (2 * (1 - holdingLowerBound L d k) ^ 2)) *
          ((tokenGraph L k).edgeIsoperimetric /
            (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ))) ^ 2 := by
      have hsq : holdingLowerBound L d k ^ 2 / (2 * (1 - holdingLowerBound L d k) ^ 2) =
          (1 / 2 : ℝ) * (holdingLowerBound L d k / (1 - holdingLowerBound L d k)) ^ 2 := by
        field_simp [h1γ_pos.ne']
      rw [hsq, hinv_ratio, repairedNonlazyRate_def]
      field_simp [hk_pos.ne', hΔ_pos.ne', hmax_pos.ne', he_pos.ne']
    rw [h1]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hcond_ge 2) (by positivity)).trans hgap_ge
  have hrate_pos : 0 < repairedNonlazyRate L k := by rw [repairedNonlazyRate_def]; positivity
  rw [Matrix.relaxationTime_def]
  exact (one_div_le_one_div_of_le (div_pos zero_lt_one hrate_pos) hlow).trans_eq (one_div_one_div _)

/-- Repaired Case 1 convergence-speed bound in the non-lazy regime
($\min_{\mathfrak{v}} \mathrm{avg\,deg}(L[\mathfrak{v}]) < d - 1$): whenever
$t \ge 1 + R_{\mathrm{nonlazy}}(L, k) (\log(4 / \varepsilon) + \xi(|V|, d, k))$,
the $t$-step relative error at $(v, w)$ is at most $\varepsilon$. -/
theorem convergence_speed_nonlazy_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V)
    (hnonlazy : minInducedAvgDegree L k < (d : ℝ) - 1)
    {ε : ℝ} (hε : 0 < ε) (v w : tokenVerts V k) {t : ℕ}
    (ht : 1 + repairedNonlazyRate L k *
      (Real.log (4 / ε) + paperXi (Fintype.card V) d k) ≤ (t : ℝ)) :
    |((tokenChainMatrix L k ^ t) v w - tokenStationaryDist L k w) /
      tokenStationaryDist L k w| ≤ ε := by
  have hrel := relaxationTime_le_repairedNonlazyRate hL hreg hk1 hkn hnonlazy
  have hlog_le : Real.log (1 / ε) ≤ Real.log (4 / ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have hτ_pos := Matrix.relaxationTime_pos_of_isPrimitive
    (isStochasticMatrix_tokenChainMatrix L hk1) (isPrimitive_tokenChainMatrix hL hk1)
  refine convergence_speed_relaxationTime_repaired hL hreg hk1 hkn hε v w ?_
  by_cases hsum : 0 ≤ Real.log (1 / ε) + paperXi (Fintype.card V) d k
  · have hsum_le : Real.log (1 / ε) + paperXi (Fintype.card V) d k ≤
        Real.log (4 / ε) + paperXi (Fintype.card V) d k := by linarith
    linarith [mul_le_mul hrel hsum_le hsum (hτ_pos.le.trans hrel)]
  · push Not at hsum
    linarith [mul_neg_of_pos_of_neg hτ_pos hsum, Nat.cast_nonneg (α := ℝ) t]

/-- Repaired Case 2 total-variation mixing-time bound in the lazy regime
($d - 1 \le \min_{\mathfrak{v}} \mathrm{avg\,deg}(L[\mathfrak{v}])$) for $0 < \varepsilon \le 1$:
$\tau_{\mathrm{mix}}(\varepsilon) \le \frac{2 (\Delta(\mathfrak{L}_k) + k)^2}{h_E(\mathfrak{L}_k)^2}
(\log(\varepsilon^{-1}) + \xi(|V|, d, k))$. -/
theorem mixingTime_lazy_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V)
    (hlazy : (d : ℝ) - 1 ≤ minInducedAvgDegree L k)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((tokenChainMatrix L k).mixingTime (tokenStationaryDist L k) ε : ℝ) ≤
      (2 * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ^ 2 /
        (tokenGraph L k).edgeIsoperimetric ^ 2) *
        (Real.log (ε⁻¹) + paperXi (Fintype.card V) d k) := by
  have hd : 1 ≤ d := one_le_degree_of_connected_regular hL hreg (by omega)
  have hP := isStochasticMatrix_tokenChainMatrix L hk1
  have hrev := isReversibleMeasure_tokenChainMatrix L k
  have hπ_prob := isProbDist_tokenStationaryDist L hk1 hkn.le
  have hπ := tokenStationaryDist_pos L hk1 hkn.le
  have hprim := isPrimitive_tokenChainMatrix hL hk1
  have : Nonempty (tokenVerts V k) := hπ_prob.nonempty
  have hgap_eq := Matrix.absSpectralGap_eq_spectralGap_of_half_le_diag hP hrev hπ_prob hπ
    ((isLazy_tokenChainMatrix_iff hreg hk1 hkn.le).mpr hlazy)
  have hcheeger := half_sq_matrixConductance_le_spectralGap hP hrev hπ_prob hπ
  have hcond := edgeIsoperimetric_div_maxDegree_add_le_matrixConductance L hk1 hkn
  obtain ⟨he_pos, _⟩ := edgeIsoperimetric_and_matrixConductance_pos hL hk1 hkn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hgap_ge : (tokenGraph L k).edgeIsoperimetric ^ 2 /
      (2 * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ^ 2) ≤
      (tokenChainMatrix L k).absSpectralGap := by
    rw [hgap_eq, show (tokenGraph L k).edgeIsoperimetric ^ 2 /
        (2 * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ^ 2) =
        ((tokenGraph L k).edgeIsoperimetric /
          (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ))) ^ 2 / 2 by
      rw [div_pow, div_div, mul_comm 2]]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcond 2)
      (by norm_num)).trans hcheeger
  have hrel_le : (tokenChainMatrix L k).relaxationTime ≤
      2 * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ^ 2 /
        (tokenGraph L k).edgeIsoperimetric ^ 2 := by
    rw [Matrix.relaxationTime_def]
    exact (one_div_le_one_div_of_le (by positivity) hgap_ge).trans_eq (one_div_div _ _)
  have hmix := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one
    hP hprim hrev hπ_prob hε hε1
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (tokenStationaryDist L k)
  have hlog_inf : Real.log ((ε * Finset.univ.inf' Finset.univ_nonempty
      (tokenStationaryDist L k))⁻¹) ≤ Real.log (ε⁻¹) + paperXi (Fintype.card V) d k := by
    rw [hs₀, mul_inv, Real.log_mul (inv_pos.mpr hε).ne' (inv_pos.mpr (hπ s₀)).ne']
    linarith [log_inv_tokenStationaryDist_le_paperXi hreg hd hk1 hkn s₀]
  have hlog_nn : 0 ≤ Real.log ((ε * Finset.univ.inf' Finset.univ_nonempty
      (tokenStationaryDist L k))⁻¹) := by
    rw [hs₀]
    exact Real.log_nonneg ((one_le_inv₀ (mul_pos hε (hπ s₀))).mpr
      (by nlinarith [hπ_prob.le_one s₀, (hπ s₀).le]))
  exact hmix.trans (mul_le_mul hrel_le hlog_inf hlog_nn (by positivity))

/-- Multiplicative $\log_2(\varepsilon^{-1})$ lazy mixing-time bound for $0 < \varepsilon \le 1 / 2$
on a connected $d$-regular graph $L$:
$\tau_{\mathrm{mix}}(\varepsilon) \le \frac{4 (\Delta(\mathfrak{L}_k) + k)^2}{h_E(\mathfrak{L}_k)^2}
\log_2(\varepsilon^{-1}) \xi(|V|, d, k)$. -/
theorem mixingTime_lazy_logb_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hL : L.Connected) {d k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V)
    (hlazy : (d : ℝ) - 1 ≤ minInducedAvgDegree L k)
    {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((tokenChainMatrix L k).mixingTime (tokenStationaryDist L k) ε : ℝ) ≤
      (4 * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ^ 2 /
        (tokenGraph L k).edgeIsoperimetric ^ 2) *
        Real.logb 2 (ε⁻¹) * paperXi (Fintype.card V) d k := by
  have hd : 1 ≤ d := one_le_degree_of_connected_regular hL hreg (by omega)
  have hbase := mixingTime_lazy_repaired hL hreg hk1 hkn hlazy hε (by linarith)
  have hxi_gt := log_two_lt_paperXi hd hk1 hkn
  have h2_le_inv : (2 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hε]; norm_num; exact hε_half
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_ge_one : 1 ≤ Real.logb 2 (ε⁻¹) := by
    rw [Real.logb, one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) h2_le_inv
  have hsum_le : Real.log (ε⁻¹) + paperXi (Fintype.card V) d k ≤
      2 * Real.logb 2 (ε⁻¹) * paperXi (Fintype.card V) d k := by
    rw [show Real.log (ε⁻¹) = Real.log 2 * Real.logb 2 (ε⁻¹) by
      rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']]; nlinarith
  obtain ⟨he_pos, _⟩ := edgeIsoperimetric_and_matrixConductance_pos hL hk1 hkn
  have hpref_nn : 0 ≤ 2 * (((tokenGraph L k).maxDegree : ℝ) + (k : ℝ)) ^ 2 /
      (tokenGraph L k).edgeIsoperimetric ^ 2 := by positivity
  exact hbase.trans ((mul_le_mul_of_nonneg_left hsum_le hpref_nn).trans_eq (by ring))

end RepairedConvergenceSpeed

/-! ### 5. Counterexamples to Literal Source Formulas and Intended-Domain Witnesses -/

section CounterexamplesAndWitnesses

private lemma connected_compl_cycleGraph_succ {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph (n + 1))ᶜ.Connected := by
  have h1val : (1 : Fin (n + 1)).val = 1 :=
    (Fin.val_one' (n + 1)).trans (Nat.mod_eq_of_lt (by omega))
  have hadj_iff : ∀ u v : Fin (n + 1), (SimpleGraph.cycleGraph (n + 1))ᶜ.Adj u v ↔
      u ≠ v ∧ u ≠ v + 1 ∧ v ≠ u + 1 := fun u v ↦ by
    rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj']
    have hsub : ∀ x y : Fin (n + 1), (x - y).val = 1 ↔ x = y + 1 := fun x y ↦
      (Iff.of_eq (congrArg ((x - y).val = ·) h1val.symm)).trans
        (Fin.val_inj.trans (sub_eq_iff_eq_add.trans (by rw [add_comm (1 : Fin (n + 1))])))
    rw [hsub, hsub]; tauto
  let d₃ : Fin (n + 1) := ⟨3, by omega⟩
  let d₂ : Fin (n + 1) := ⟨2, by omega⟩
  have hstep : ∀ x : Fin (n + 1), (SimpleGraph.cycleGraph (n + 1))ᶜ.Reachable x (x + 1) :=
    fun x ↦ by
      have h1 : (SimpleGraph.cycleGraph (n + 1))ᶜ.Adj x (x + d₃) := by
        rw [hadj_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg Fin.val (add_left_cancel (a := x) (b := 0) (c := d₃) (by simpa using h))
          simp [d₃] at this
        · have := congrArg Fin.val (add_left_cancel (a := x) (b := 0) (c := d₃ + 1)
            (by simpa [add_assoc] using h))
          rw [Fin.val_zero, Fin.val_add, h1val, Nat.mod_eq_of_lt (by dsimp [d₃]; omega)] at this
          dsimp [d₃] at this; omega
        · have := congrArg Fin.val (add_left_cancel (a := x) (b := d₃) (c := 1) (by simpa using h))
          rw [h1val] at this; dsimp [d₃] at this; omega
      have h2 : (SimpleGraph.cycleGraph (n + 1))ᶜ.Adj (x + d₃) (x + 1) := by
        rw [show x + d₃ = (x + 1) + d₂ by ext; simp [d₃, d₂, Fin.val_add, add_assoc], hadj_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg Fin.val (add_left_cancel (a := x + 1) (b := d₂) (c := 0)
            (by simpa using h)); simp [d₂] at this
        · have := congrArg Fin.val (add_left_cancel (a := x + 1) (b := d₂) (c := 1)
            (by simpa [add_assoc] using h)); rw [h1val] at this; dsimp [d₂] at this; omega
        · have := congrArg Fin.val (add_left_cancel (a := x + 1) (b := 0) (c := d₂ + 1)
            (by simpa [add_assoc] using h))
          rw [Fin.val_zero, Fin.val_add, h1val, Nat.mod_eq_of_lt (by dsimp [d₂]; omega)] at this
          dsimp [d₂] at this; omega
      exact h1.reachable.trans h2.reachable
  have hreach0 : ∀ (m : ℕ) (hm : m < n + 1),
      (SimpleGraph.cycleGraph (n + 1))ᶜ.Reachable 0 ⟨m, hm⟩ := fun m hm ↦ by
    induction m with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ m ih =>
      exact (show (⟨m + 1, hm⟩ : Fin (n + 1)) = ⟨m, by omega⟩ + 1 by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]) ▸
        (ih (by omega)).trans (hstep ⟨m, by omega⟩)
  exact (SimpleGraph.cycleGraph (n + 1))ᶜ.connected_iff_exists_forall_reachable.mpr
    ⟨0, fun v ↦ hreach0 v.val v.isLt⟩

private lemma card_sdiff_le_one_of_tokenChainMatrix_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {k : ℕ} {s t : tokenVerts V k}
    (h : tokenChainMatrix L k s t ≠ 0) : (t.1 \ s.1).card ≤ 1 := by
  rcases eq_or_ne s t with rfl | hne
  · simp
  · by_cases hadj : (tokenGraph L k).Adj s t
    · obtain ⟨_, _, v, _, _, ht_eq⟩ := (tokenGraph_adj_iff_insert_erase L s t).mp hadj
      refine (Finset.card_le_card fun x hx ↦ ?_).trans_eq (Finset.card_singleton v)
      rw [ht_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx
      exact Finset.mem_singleton.mpr (hx.1.resolve_right fun h ↦ hx.2 h.2)
    · exact absurd (tokenChainMatrix_of_not_adj_of_ne L hne hadj) h

private lemma lazy_cycleGraph_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) - 1 ≤ minInducedAvgDegree (SimpleGraph.cycleGraph (m + 3)) (m + 2) := by
  set L := SimpleGraph.cycleGraph (m + 3)
  have hreg : L.IsRegularOfDegree 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := m)
  rw [le_minInducedAvgDegree_iff L (by rw [Fintype.card_fin]; omega)]; intro s
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega : s.1ᶜ.card = 1)
  have hle2 : (L.interedges s.1 s.1ᶜ).card ≤ 2 := by
    have hsub : L.interedges s.1 s.1ᶜ ⊆ (L.neighborFinset x) ×ˢ {x} := fun p hp ↦ by
      rw [L.mem_interedges_iff, hx, Finset.mem_singleton] at hp
      exact Finset.mem_product.mpr ⟨(L.mem_neighborFinset x p.1).mpr (hp.2.1 ▸ hp.2.2.symm),
        Finset.mem_singleton.mpr hp.2.1⟩
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_product, Finset.card_singleton, mul_one]; exact hreg x)
  have hdeg_id := degree_tokenGraph_eq_real L hreg (m + 2) s
  rw [degree_tokenGraph_eq_card_interedges] at hdeg_id
  have hle2R : ((L.interedges s.1 s.1ᶜ).card : ℝ) ≤ 2 := by exact_mod_cast hle2
  have hmR : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 2)
  have hle_reg := inducedAvgDegree_le_of_isRegular L hreg s.1
  push_cast at hdeg_id hmR hle_reg; nlinarith

private lemma card_compl_triple_fin27 {c : Finset (Fin 27)} (hc : c.card = 3) : cᶜ.card = 24 := by
  rw [Finset.card_compl, Fintype.card_fin, hc]

/-- Explicit genuine counterexample on $L = C_{27}^c$ ($n = 27$, $d = 24$, $k = 24$,
$\varepsilon = 1 / 2$, $t = 2$) refuting the literal Case 1 convergence bound under all standing
and local hypotheses ($L$ and $L^c$ connected, $24$-regular, non-lazy). -/
theorem not_literal_convergence_speed_case_one :
    let L : SimpleGraph (Fin 27) := (SimpleGraph.cycleGraph 27)ᶜ
    L.Connected ∧ Lᶜ.Connected ∧ L.IsRegularOfDegree 24 ∧
      minInducedAvgDegree L 24 < (24 : ℝ) - 1 ∧
      1 + paperRho 27 24 24 * (Real.log (4 / (1 / 2 : ℝ)) + paperXi 27 24 24) ≤ (2 : ℝ) ∧
      ∃ v w : tokenVerts (Fin 27) 24,
        (1 / 2 : ℝ) < |((tokenChainMatrix L 24 ^ 2) v w - tokenStationaryDist L 24 w) /
          tokenStationaryDist L 24 w| := by
  intro L
  have hcyc_reg : (SimpleGraph.cycleGraph 27).IsRegularOfDegree 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 24)
  have hreg : L.IsRegularOfDegree 24 := by simpa [L] using hcyc_reg.compl
  have hconn : L.Connected := connected_compl_cycleGraph_succ (n := 26) (by omega)
  have hc_conn : Lᶜ.Connected := by
    rw [show Lᶜ = SimpleGraph.cycleGraph 27 from compl_compl _]
    exact SimpleGraph.connected_cycleGraph_add_one (n := 26)
  have hnonlazy : minInducedAvgDegree L 24 < (24 : ℝ) - 1 := by
    let c₀ : Finset (Fin 27) := {0, 3, 6}
    have hc₀ : c₀.card = 3 := by decide
    let s₀ : tokenVerts (Fin 27) 24 := ⟨c₀ᶜ, card_compl_triple_fin27 hc₀⟩
    let t₀ : tokenVerts (Fin 27) 3 := ⟨c₀, hc₀⟩
    have hsym : (L.interedges s₀.1 s₀.1ᶜ).card = (L.interedges c₀ c₀ᶜ).card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          rw [L.mem_interedges_iff] at hp ⊢
          exact ⟨compl_compl c₀ ▸ hp.2.1, hp.1, hp.2.2.symm⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq ↦ ⟨(q.2, q.1), by
          rw [L.mem_interedges_iff] at hq ⊢
          exact ⟨hq.2.1, (compl_compl c₀).symm ▸ hq.1, hq.2.2.symm⟩, rfl⟩)
    have hid3 := degree_tokenGraph_add_twice_inducedEdgeCount L hreg 3 t₀
    rw [degree_tokenGraph_eq_card_interedges] at hid3
    have hle_ch : inducedEdgeCount L c₀ ≤ 3 := by
      have h1 : inducedEdgeCount L c₀ ≤ c₀.card.choose 2 := by
        rw [inducedEdgeCount_def]
        simpa [Fintype.card_coe] using (L.induce (c₀ : Set _)).card_edgeFinset_le_card_choose_two
      rw [hc₀] at h1; exact h1
    have h25 : (25 : ℝ) ≤ (L.interedges s₀.1 s₀.1ᶜ).card := by
      exact_mod_cast (by dsimp [t₀] at hid3; omega : 25 ≤ (L.interedges s₀.1 s₀.1ᶜ).card)
    have hdeg_id := degree_tokenGraph_eq_real L hreg 24 s₀
    rw [degree_tokenGraph_eq_card_interedges] at hdeg_id
    push_cast at hdeg_id; linarith [minInducedAvgDegree_le L s₀]
  have htime : 1 + paperRho 27 24 24 * (Real.log (4 / (1 / 2 : ℝ)) + paperXi 27 24 24) ≤ 2 := by
    have hrho : paperRho 27 24 24 = 169 / 2304 := by rw [paperRho_def]; norm_num
    have hch : ((27 : ℕ).choose 24 : ℝ) = 2925 := by norm_num [Nat.choose]
    have hxi : Real.log (4 / (1 / 2 : ℝ)) + paperXi 27 24 24 = Real.log 88200 := by
      rw [paperXi_def, hch]; push_cast
      rw [show (4 / (1 / 2 : ℝ)) = 8 by norm_num,
        show (24 : ℝ) * (27 - 24) / (27 - 1) + 24 / 24 = 49 / 13 by norm_num,
        ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog_le : Real.log 88200 ≤ 17 * Real.log 2 :=
      (Real.log_le_log (by norm_num) (by norm_num : (88200 : ℝ) ≤ 2 ^ 17)).trans_eq
        (Real.log_pow 2 17)
    rw [hrho, hxi]; nlinarith [Real.log_two_lt_d9]
  let v : tokenVerts (Fin 27) 24 := ⟨({0, 1, 2} : Finset (Fin 27))ᶜ,
    card_compl_triple_fin27 (by decide)⟩
  let w : tokenVerts (Fin 27) 24 := ⟨({3, 4, 5} : Finset (Fin 27))ᶜ,
    card_compl_triple_fin27 (by decide)⟩
  have hzero : (tokenChainMatrix L 24 ^ 2) v w = 0 := by
    rw [sq, Matrix.mul_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_contra hmul
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hmul
    have hs1 := card_sdiff_le_one_of_tokenChainMatrix_ne_zero h1
    have hs2 := card_sdiff_le_one_of_tokenChainMatrix_ne_zero h2
    have hsub0 : ({0, 1, 2} : Finset (Fin 27)) ⊆ w.1 \ v.1 := fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_compl, not_not]
      exact ⟨(by decide : ∀ y ∈ ({0, 1, 2} : Finset (Fin 27)),
        y ∉ ({3, 4, 5} : Finset (Fin 27))) x hx, hx⟩
    have h3 : 3 ≤ (w.1 \ v.1).card :=
      (by decide : ({0, 1, 2} : Finset (Fin 27)).card = 3) ▸ Finset.card_le_card hsub0
    have hsub : w.1 \ v.1 ⊆ (w.1 \ u.1) ∪ (u.1 \ v.1) := fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx; rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases hxu : x ∈ u.1
      · exact Or.inr ⟨hxu, hx.2⟩
      · exact Or.inl ⟨hx.1, hxu⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hπw := tokenStationaryDist_pos L (by omega) (by rw [Fintype.card_fin]; omega) w
  refine ⟨hconn, hc_conn, hreg, hnonlazy, htime, v, w, ?_⟩
  rw [hzero, zero_sub, neg_div, abs_neg, div_self hπw.ne', abs_one]; norm_num

/-- Explicit genuine counterexample on $L = C_{10}$ ($n = 10$, $d = 2$, $k = 9$,
$\varepsilon = 1/4$) refuting the literal Case 2 mixing-time bound for every positive constant
$C > 0$ under all standing and local hypotheses. -/
theorem not_literal_mixingTime_case_two :
    let L : SimpleGraph (Fin 10) := SimpleGraph.cycleGraph 10
    L.Connected ∧ Lᶜ.Connected ∧ L.IsRegularOfDegree 2 ∧
      (2 : ℝ) - 1 ≤ minInducedAvgDegree L 9 ∧
      ∀ C : ℝ, 0 < C →
        C * Real.logb 2 ((1 / 4 : ℝ)⁻¹) *
          (paperXi 10 2 9 - ((10 : ℝ) - 1) ^ 2 / (2 : ℝ) ^ 4) <
          ((tokenChainMatrix L 9).mixingTime (tokenStationaryDist L 9) (1 / 4) : ℝ) := by
  intro L
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 9),
    connected_compl_cycleGraph_succ (n := 9) (by omega),
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 7),
    lazy_cycleGraph_sub_one (m := 7) (by omega), fun C hC ↦ ?_⟩
  have hxi_neg : paperXi 10 2 9 - ((10 : ℝ) - 1) ^ 2 / (2 : ℝ) ^ 4 < 0 := by
    have hch : ((10 : ℕ).choose 9 : ℝ) = 10 := by norm_num [Nat.choose]
    have hxi : paperXi 10 2 9 = Real.log 55 := by
      rw [paperXi_def, hch]; push_cast
      rw [show (9 : ℝ) * (10 - 9) / (10 - 1) + 9 / 2 = 11 / 2 by norm_num,
        ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog55 : Real.log 55 ≤ 6 * Real.log 2 :=
      (Real.log_le_log (by norm_num) (by norm_num : (55 : ℝ) ≤ 2 ^ 6)).trans_eq
        (Real.log_pow 2 6)
    rw [hxi]; linarith [Real.log_two_lt_d9]
  have hlogb_pos : 0 < Real.logb 2 ((1 / 4 : ℝ)⁻¹) := Real.logb_pos (by norm_num) (by norm_num)
  exact (mul_neg_of_pos_of_neg (mul_pos hC hlogb_pos) hxi_neg).trans_le (Nat.cast_nonneg _)

/-- Joint intended-domain non-vacuity witness for the non-lazy convergence regime on `figOneGraph`
($n = 6$, $d = 3$, $k = 3$). -/
theorem figOneGraph_nonlazy_domain_witness :
    figOneGraph.Connected ∧ figOneGraphᶜ.Connected ∧ figOneGraph.IsRegularOfDegree 3 ∧
      minInducedAvgDegree figOneGraph 3 < (3 : ℝ) - 1 ∧
      (tokenChainMatrix figOneGraph 3).relaxationTime ≤ repairedNonlazyRate figOneGraph 3 := by
  have hnonlazy : minInducedAvgDegree figOneGraph 3 < (3 : ℝ) - 1 := by
    let s₀ : tokenVerts (Fin 6) 3 := ⟨figOneConfig, card_figOneConfig⟩
    have hdeg := degree_tokenGraph_eq_real figOneGraph isRegularOfDegree_figOneGraph 3 s₀
    rw [degree_tokenGraph_eq_card_interedges, card_interedges_figOneConfig] at hdeg
    push_cast at hdeg; linarith [minInducedAvgDegree_le figOneGraph s₀]
  exact ⟨connected_figOneGraph, connected_compl_figOneGraph, isRegularOfDegree_figOneGraph,
    hnonlazy, relaxationTime_le_repairedNonlazyRate connected_figOneGraph
      isRegularOfDegree_figOneGraph (by omega) (by rw [Fintype.card_fin]; omega) hnonlazy⟩

/-- Joint intended-domain non-vacuity witness for the lazy mixing-time regime on $C_5$
($n = 5$, $d = 2$, $k = 4$). -/
theorem cycleGraph_five_lazy_domain_witness :
    let L := SimpleGraph.cycleGraph 5
    L.Connected ∧ Lᶜ.Connected ∧ L.IsRegularOfDegree 2 ∧
      (2 : ℝ) - 1 ≤ minInducedAvgDegree L 4 ∧
      ((tokenChainMatrix L 4).mixingTime (tokenStationaryDist L 4) (1 / 4) : ℝ) ≤
        (4 * (((tokenGraph L 4).maxDegree : ℝ) + 4) ^ 2 /
          (tokenGraph L 4).edgeIsoperimetric ^ 2) *
          Real.logb 2 ((1 / 4 : ℝ)⁻¹) * paperXi 5 2 4 := by
  intro L
  have hconn : L.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 4)
  have hc_conn : Lᶜ.Connected := connected_compl_cycleGraph_succ (n := 4) (by omega)
  have hreg : L.IsRegularOfDegree 2 := fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 2)
  have hlazy : (2 : ℝ) - 1 ≤ minInducedAvgDegree L 4 := lazy_cycleGraph_sub_one (m := 2) (by omega)
  have hmix := mixingTime_lazy_logb_repaired hconn hreg (k := 4) (by omega)
    (by rw [Fintype.card_fin]; omega) hlazy (ε := 1 / 4) (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at hmix
  exact ⟨hconn, hc_conn, hreg, hlazy, by exact_mod_cast hmix⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2301_04367
