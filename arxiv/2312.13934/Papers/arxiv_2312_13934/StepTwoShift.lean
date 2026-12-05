module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v1,
   https://arxiv.org/abs/2312.13934v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2312_13934.LatticeGraphs

import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Golden-Ratio Threshold for the Two-Step Shift $B_0 (I + B_0)$

This module formalizes the fourth item of Section 6 of `arXiv:2312.13934v1` under
standard Lean axioms: on the directed graph on $\mathbb{N}$ with outgoing edges $j \to j + 1$ and
$j \to j + 2$, the unweighted backward shift $(B f)(j) = f(j + 1) + f(j + 2)$ coincides with
$B_0 (I + B_0)$ where $B_0$ is the unilateral backward shift on $\mathbb{N}$, its $n$-fold iterate
satisfies $(B^n f)(j) = \sum_{k=0}^n \binom{n}{k} f(j + n + k)$, and `Real.goldenRatio`
$(1 + \sqrt{5})/2$ is the sharp exponential threshold for topological mixing and hypercyclicity on
$\ell^p(\mathbb{N}, \mu)$ ($1 \le p < \infty$) and $c_0(\mathbb{N}, \mu)$:

1. **Boundedness criteria**: both $B_0$ and $B = B_0(I + B_0)$ are bounded on
   $\ell^p(\mathbb{N}, \mu)$ ($1 \le p < \infty$) and $c_0(\mathbb{N}, \mu)$ iff
   $\sup_j |\mu_j| / |\mu_{j+1}| < \infty$ (and for `stepTwoNatDigraph`, edgewise weight ratios).
2. **Subcritical mixing**: if $\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in
   $[0, \infty]$ (`ENNReal.ofReal`, with no extra boundedness hypothesis, alongside real-valued
   `Filter.limsup` and eventual-bound variants), then $B = B_0 (I + B_0)$ is topologically mixing
   (and hence weakly mixing and hypercyclic).
3. **Critical lower-bound obstruction**: if $|\mu_n| \ge C ((1 + \sqrt{5})/2)^n$ for some $C > 0$
   and all $n \in \mathbb{N}$, then $B = B_0 (I + B_0)$ is not hypercyclic.
4. **Concrete intended-domain witnesses**: subcritical mixing weight $n \mapsto (3/2)^n$ and
   critical non-hypercyclic weight $n \mapsto ((1 + \sqrt{5})/2)^n$ in both $\ell^2$ and $c_0$.

## Main declarations

- **Two-step digraph, boundedness, and polynomial identity**: `stepTwoNatDigraph`,
  `chi_finite_stepTwoNatDigraph`, `backwardShiftFun_stepTwoNatDigraph`,
  `exists_unilateralShiftCLM_lp_of_bdd`, `exists_unilateralShiftCLM_c0_of_bdd`,
  `exists_unilateralShiftCLM_lp_iff`, `exists_unilateralShiftCLM_c0_iff`,
  `exists_backwardShiftCLM_stepTwoNat_lp_of_bdd`, `exists_backwardShiftCLM_stepTwoNat_c0_of_bdd`,
  `exists_backwardShiftCLM_stepTwoNat_lp_iff`, `exists_backwardShiftCLM_stepTwoNat_c0_iff`,
  `stepTwoNat_comp_apply_lp`, `stepTwoNat_comp_apply_c0`,
  `stepTwoNat_eq_shift_comp_one_add_lp`, `stepTwoNat_eq_shift_comp_one_add_c0`,
  `stepTwoNat_pow_apply_lp`, `stepTwoNat_pow_apply_c0`.
- **Golden-ratio subcritical mixing**:
  `exists_stepTwo_eventually_lt_goldenRatio_of_ennreal_limsup`,
  `stepTwoNat_isTopologicallyMixing_lp`, `stepTwoNat_isTopologicallyMixing_c0`,
  `stepTwoNat_isTopologicallyWeaklyMixing_lp`, `stepTwoNat_isTopologicallyWeaklyMixing_c0`,
  `stepTwoNat_isHypercyclic_lp`, `stepTwoNat_isHypercyclic_c0`,
  `stepTwoNat_comp_isTopologicallyMixing_lp`, `stepTwoNat_comp_isTopologicallyMixing_c0`,
  `stepTwoNat_comp_isHypercyclic_lp`, `stepTwoNat_comp_isHypercyclic_c0`,
  `stepTwoNat_isTopologicallyMixing_lp_of_eventually_le`,
  `stepTwoNat_isTopologicallyMixing_c0_of_eventually_le`,
  `stepTwoNat_isTopologicallyMixing_lp_of_limsup_lt_goldenRatio`,
  `stepTwoNat_isTopologicallyMixing_c0_of_limsup_lt_goldenRatio`,
  `stepTwoNat_isHypercyclic_lp_of_limsup_lt_goldenRatio`,
  `stepTwoNat_isHypercyclic_c0_of_limsup_lt_goldenRatio`.
- **Golden-ratio critical non-hypercyclicity**:
  `stepTwoNat_not_isHypercyclic_lp`, `stepTwoNat_not_isHypercyclic_c0`.
- **Concrete witnesses**: `stepTwoPosWeight`, `exists_stepTwoNat_pos_isTopologicallyMixing_lp`,
  `exists_stepTwoNat_pos_isTopologicallyMixing_c0`, `stepTwoCritWeight`,
  `exists_stepTwoNat_crit_not_isHypercyclic_lp`, `exists_stepTwoNat_crit_not_isHypercyclic_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v1`, Section 6, final
example on $B_0 (I + B_0)$ and critical threshold $q_0 = (1 + \sqrt{5})/2$).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Two-step digraph on $\mathbb{N}$, $B_0 (I + B_0)$ factorization, and binomial iterates -/

section StepTwoDigraph

/-- Directed graph on `ℕ` (0-indexed form of `{v_j}_{j ≥ 1}`) with edges `j → j + 1` and
`j → j + 2`. -/
def stepTwoNatDigraph : Digraph ℕ where
  Adj j k := k = j + 1 ∨ k = j + 2

lemma stepTwoNatDigraph_def : stepTwoNatDigraph = ⟨fun j k ↦ k = j + 1 ∨ k = j + 2⟩ := by rfl

@[simp, grind =] lemma stepTwoNatDigraph_adj (j k : ℕ) :
    stepTwoNatDigraph.Adj j k ↔ k = j + 1 ∨ k = j + 2 := by
  rfl

/-- Every vertex in `stepTwoNatDigraph` has finite out-degree `2` (`{j + 1, j + 2}`). -/
theorem chi_finite_stepTwoNatDigraph (j : ℕ) : (chi stepTwoNatDigraph j).Finite := by
  refine ({j + 1, j + 2} : Finset ℕ).finite_toSet.subset fun k hk ↦ ?_
  have hadj := (stepTwoNatDigraph_adj j k).mp (mem_chi_iff.mp hk)
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  exact hadj

/-- Pointwise formula `(B f)(j) = f (j + 1) + f (j + 2)` on `stepTwoNatDigraph`. -/
theorem backwardShiftFun_stepTwoNatDigraph (hfin : ∀ j, (chi stepTwoNatDigraph j).Finite)
    (f : ℕ → ℂ) (j : ℕ) :
    backwardShiftFun stepTwoNatDigraph hfin f j = f (j + 1) + f (j + 2) := by
  have hs : ∀ k : ℕ, k ∈ ({j + 1, j + 2} : Finset ℕ) ↔ stepTwoNatDigraph.Adj j k := fun k ↦ by
    simp [stepTwoNatDigraph_adj]
  rw [backwardShiftFun_eq_sum_finset _ hfin f hs, Finset.sum_pair (by omega)]

/-- On `WeightedLp μ hμ p`, any operator `B` realizing `backwardShiftFun stepTwoNatDigraph`
coincides with `B₀.comp (1 + B₀)` whenever `B₀ f j = f (j + 1)`. -/
theorem stepTwoNat_eq_shift_comp_one_add_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hB₀ : ∀ f j, B₀ f j = f (j + 1)) :
    B = B₀.comp (1 + B₀) := by
  ext f j
  rw [hB f j, backwardShiftFun_stepTwoNatDigraph, ContinuousLinearMap.comp_apply, hB₀,
    add_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply, one_apply_eq_self, hB₀ f (j + 1)]

/-- On `WeightedC0 μ hμ`, any operator `B` realizing `backwardShiftFun stepTwoNatDigraph`
coincides with `B₀.comp (1 + B₀)` whenever `B₀ f j = f (j + 1)`. -/
theorem stepTwoNat_eq_shift_comp_one_add_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hB₀ : ∀ f j, B₀ f j = f (j + 1)) :
    B = B₀.comp (1 + B₀) := by
  ext f j
  rw [hB f j, backwardShiftFun_stepTwoNatDigraph, ContinuousLinearMap.comp_apply, hB₀,
    add_apply, WeightedC0.coe_add, Pi.add_apply, one_apply_eq_self, hB₀ f (j + 1)]

/-- On `WeightedLp μ hμ p`, `B₀.comp (1 + B₀)` realizes `backwardShiftFun stepTwoNatDigraph`
whenever `B₀ f j = f (j + 1)`. -/
theorem stepTwoNat_comp_apply_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB₀ : ∀ f j, B₀ f j = f (j + 1)) (f : WeightedLp μ hμ p) (j : ℕ) :
    (B₀.comp (1 + B₀)) f j = backwardShiftFun stepTwoNatDigraph hfin f j := by
  rw [backwardShiftFun_stepTwoNatDigraph, ContinuousLinearMap.comp_apply, hB₀,
    add_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply, one_apply_eq_self, hB₀ f (j + 1)]

/-- On `WeightedC0 μ hμ`, `B₀.comp (1 + B₀)` realizes `backwardShiftFun stepTwoNatDigraph`
whenever `B₀ f j = f (j + 1)`. -/
theorem stepTwoNat_comp_apply_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB₀ : ∀ f j, B₀ f j = f (j + 1)) (f : WeightedC0 μ hμ) (j : ℕ) :
    (B₀.comp (1 + B₀)) f j = backwardShiftFun stepTwoNatDigraph hfin f j := by
  rw [backwardShiftFun_stepTwoNatDigraph, ContinuousLinearMap.comp_apply, hB₀,
    add_apply, WeightedC0.coe_add, Pi.add_apply, one_apply_eq_self, hB₀ f (j + 1)]

private lemma sum_natShift_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} (d : ℕ) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + d)‖) (f : WeightedLp μ hμ p) (s : Finset ℕ) :
    ∑ j ∈ s, ‖μ j * f (j + d)‖ ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hinj : Set.InjOn (fun j : ℕ ↦ j + d) (s : Set ℕ) := (add_left_injective d).injOn
  calc ∑ j ∈ s, ‖μ j * f (j + d)‖ ^ p.toReal
      ≤ ∑ j ∈ s, (C * ‖μ (j + d) * f (j + d)‖) ^ p.toReal := Finset.sum_le_sum fun j _ ↦ by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbdd j) (norm_nonneg _)
    _ = C ^ p.toReal * ∑ j ∈ s, ‖μ (j + d) * f (j + d)‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow hC.le (norm_nonneg _)
    _ = C ^ p.toReal * ∑ u ∈ s.image (fun j : ℕ ↦ j + d), ‖μ u * f u‖ ^ p.toReal := by
        rw [Finset.sum_image (f := fun u : ℕ ↦ ‖μ u * f u‖ ^ p.toReal) hinj]
    _ ≤ C ^ p.toReal * ‖f‖ ^ p.toReal := by
        rw [← norm_toUnweightedLp f]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC.le _)
        simpa only [toUnweightedLp_apply] using
          lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp f) (s.image fun j : ℕ ↦ j + d)
    _ = (C * ‖f‖) ^ p.toReal := (Real.mul_rpow hC.le (norm_nonneg f)).symm

private noncomputable def natShiftLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ → ℂ) (hμ : ∀ j, μ j ≠ 0) (d : ℕ) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + d)‖) :
    WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkWeightedLp (μ := μ) (hμ := hμ) (fun j ↦ f (j + d))
        (mem_of_forall_sum_le_weightedLp (sum_natShift_rpow_le hp d hC hbdd f))
      map_add' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp }
    C fun f ↦ norm_le_of_forall_sum_le_weightedLp
      (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp)
      (mul_nonneg hC.le (norm_nonneg f)) fun s ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply] using
          sum_natShift_rpow_le hp d hC hbdd f s

private lemma natShiftLpCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ → ℂ) (hμ : ∀ j, μ j ≠ 0) (d : ℕ) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + d)‖) (f : WeightedLp μ hμ p) (j : ℕ) :
    natShiftLpCLM hp μ hμ d hC hbdd f j = f (j + d) := by
  dsimp only [natShiftLpCLM]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply]

private noncomputable def natShiftC0CLM (μ : ℕ → ℂ) (hμ : ∀ j, μ j ≠ 0) (d : ℕ)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + d)‖) :
    WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun j ↦ f (j + d), by
        have hcomp : Filter.Tendsto (fun j : ℕ ↦ μ (j + d) * f (j + d))
            Filter.cofinite (nhds 0) :=
          f.tendsto_mul.comp (add_left_injective d).tendsto_cofinite
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun j ↦ ?_) (by simpa only [norm_zero, mul_zero] using hcomp.norm.const_mul C))
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbdd j) (norm_nonneg _)⟩
      map_add' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl }
    C fun f ↦ WeightedC0.norm_le_of_forall_le (mul_nonneg hC.le (norm_nonneg f)) fun j ↦ by
      have h1 : ‖μ j * f (j + d)‖ ≤ C * ‖μ (j + d) * f (j + d)‖ := by
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbdd j) (norm_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (WeightedC0.norm_mul_apply_le_norm f (j + d)) hC.le)

private lemma natShiftC0CLM_apply (μ : ℕ → ℂ) (hμ : ∀ j, μ j ≠ 0) (d : ℕ)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + d)‖)
    (f : WeightedC0 μ hμ) (j : ℕ) :
    natShiftC0CLM μ hμ d hC hbdd f j = f (j + d) := by
  rfl

/-- Sufficiency of the weight-ratio bound for boundedness of the unilateral shift $B_0$ on
`WeightedLp μ hμ p` (`1 ≤ p < ∞`). -/
theorem exists_unilateralShiftCLM_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + 1)‖) :
    ∃ B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f j, B₀ f j = f (j + 1)) ∧ ‖B₀‖ ≤ C :=
  ⟨natShiftLpCLM hp μ hμ 1 hC hbdd, natShiftLpCLM_apply hp μ hμ 1 hC hbdd,
    LinearMap.mkContinuous_norm_le _ hC.le _⟩

/-- Sufficiency of the weight-ratio bound for boundedness of the unilateral shift $B_0$ on
`WeightedC0 μ hμ`. -/
theorem exists_unilateralShiftCLM_c0_of_bdd {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + 1)‖) :
    ∃ B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f j, B₀ f j = f (j + 1)) ∧ ‖B₀‖ ≤ C :=
  ⟨natShiftC0CLM μ hμ 1 hC hbdd, natShiftC0CLM_apply μ hμ 1 hC hbdd,
    LinearMap.mkContinuous_norm_le _ hC.le _⟩

/-- Boundedness characterization for the unilateral shift $B_0$ on `WeightedLp μ hμ p`
(`1 ≤ p < ∞`). -/
theorem exists_unilateralShiftCLM_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} :
    (∃ B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p, ∀ f j, B₀ f j = f (j + 1)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + 1)‖ := by
  constructor
  · rintro ⟨B₀, hB₀⟩
    refine ⟨‖B₀‖ + 1, by positivity, fun j ↦ ?_⟩
    have h1 : ‖μ j‖ = ‖μ j * B₀ (weightedLpBasisVec μ hμ p (j + 1)) j‖ := by
      rw [hB₀, weightedLpBasisVec_self, mul_one]
    have hle : ‖μ j‖ ≤ ‖B₀‖ * ‖μ (j + 1)‖ := by
      calc ‖μ j‖ = ‖μ j * B₀ (weightedLpBasisVec μ hμ p (j + 1)) j‖ := h1
        _ ≤ ‖B₀ (weightedLpBasisVec μ hμ p (j + 1))‖ :=
          weightedLp_norm_mul_apply_le_norm _ j
        _ ≤ ‖B₀‖ * ‖weightedLpBasisVec μ hμ p (j + 1)‖ := B₀.le_opNorm _
        _ = ‖B₀‖ * ‖μ (j + 1)‖ := by rw [norm_weightedLpBasisVec]
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro ⟨_, hC, hbdd⟩
    obtain ⟨B₀, hB₀, _⟩ := exists_unilateralShiftCLM_lp_of_bdd hp hC hbdd
    exact ⟨B₀, hB₀⟩

/-- Boundedness characterization for the unilateral shift $B_0$ on `WeightedC0 μ hμ`. -/
theorem exists_unilateralShiftCLM_c0_iff {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} :
    (∃ B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ, ∀ f j, B₀ f j = f (j + 1)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ‖μ j‖ ≤ C * ‖μ (j + 1)‖ := by
  constructor
  · rintro ⟨B₀, hB₀⟩
    refine ⟨‖B₀‖ + 1, by positivity, fun j ↦ ?_⟩
    have h1 : ‖μ j‖ = ‖μ j * B₀ (WeightedC0.basisVec μ hμ (j + 1)) j‖ := by
      rw [hB₀, WeightedC0.basisVec_self, mul_one]
    have hle : ‖μ j‖ ≤ ‖B₀‖ * ‖μ (j + 1)‖ := by
      calc ‖μ j‖ = ‖μ j * B₀ (WeightedC0.basisVec μ hμ (j + 1)) j‖ := h1
        _ ≤ ‖B₀ (WeightedC0.basisVec μ hμ (j + 1))‖ :=
          WeightedC0.norm_mul_apply_le_norm _ j
        _ ≤ ‖B₀‖ * ‖WeightedC0.basisVec μ hμ (j + 1)‖ := B₀.le_opNorm _
        _ = ‖B₀‖ * ‖μ (j + 1)‖ := by rw [WeightedC0.norm_basisVec]
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro ⟨_, hC, hbdd⟩
    obtain ⟨B₀, hB₀, _⟩ := exists_unilateralShiftCLM_c0_of_bdd hC hbdd
    exact ⟨B₀, hB₀⟩

/-- Sufficiency of the edgewise weight bound for boundedness of `stepTwoNatDigraph`'s backward
shift on `WeightedLp μ hμ p` (`1 ≤ p < ∞`). -/
theorem exists_backwardShiftCLM_stepTwoNat_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j k : ℕ, stepTwoNatDigraph.Adj j k → ‖μ j‖ ≤ C * ‖μ k‖) :
    ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ∧
        ‖B‖ ≤ 2 * C := by
  let T₁ := natShiftLpCLM hp μ hμ 1 hC fun j ↦ hbdd j (j + 1) (Or.inl rfl)
  let T₂ := natShiftLpCLM hp μ hμ 2 hC fun j ↦ hbdd j (j + 2) (Or.inr rfl)
  refine ⟨T₁ + T₂, fun f j ↦ ?_, ?_⟩
  · rw [add_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply,
      natShiftLpCLM_apply, natShiftLpCLM_apply, backwardShiftFun_stepTwoNatDigraph]
  · have h1 : ‖T₁‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    have h2 : ‖T₂‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    linarith [norm_add_le T₁ T₂]

/-- Sufficiency of the edgewise weight bound for boundedness of `stepTwoNatDigraph`'s backward
shift on `WeightedC0 μ hμ`. -/
theorem exists_backwardShiftCLM_stepTwoNat_c0_of_bdd {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ j k : ℕ, stepTwoNatDigraph.Adj j k → ‖μ j‖ ≤ C * ‖μ k‖) :
    ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ∧
        ‖B‖ ≤ 2 * C := by
  let T₁ := natShiftC0CLM μ hμ 1 hC fun j ↦ hbdd j (j + 1) (Or.inl rfl)
  let T₂ := natShiftC0CLM μ hμ 2 hC fun j ↦ hbdd j (j + 2) (Or.inr rfl)
  refine ⟨T₁ + T₂, fun f j ↦ ?_, ?_⟩
  · rw [add_apply, WeightedC0.coe_add, Pi.add_apply,
      natShiftC0CLM_apply, natShiftC0CLM_apply, backwardShiftFun_stepTwoNatDigraph]
  · have h1 : ‖T₁‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    have h2 : ‖T₂‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    linarith [norm_add_le T₁ T₂]

/-- **Boundedness criterion on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`) for `stepTwoNatDigraph`**:
both boundedness of `B` and boundedness of `B₀` are equivalent to edgewise weight bounds. -/
theorem exists_backwardShiftCLM_stepTwoNat_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ j k : ℕ, stepTwoNatDigraph.Adj j k → ‖μ j‖ ≤ C * ‖μ k‖ :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨‖B‖ + 1, by positivity, fun _ k hadj ↦
    (norm_mul_le_opNorm_mul_adj_lp hB hadj).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (μ k)))⟩,
    fun ⟨_, hC, hbdd⟩ ↦ let ⟨B, hB, _⟩ := exists_backwardShiftCLM_stepTwoNat_lp_of_bdd hp hC hbdd
      ⟨B, hB⟩⟩

/-- **Boundedness criterion on $c_0(\mathbb{N}, \mu)$ for `stepTwoNatDigraph`**. -/
theorem exists_backwardShiftCLM_stepTwoNat_c0_iff {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ j k : ℕ, stepTwoNatDigraph.Adj j k → ‖μ j‖ ≤ C * ‖μ k‖ :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨‖B‖ + 1, by positivity, fun _ k hadj ↦
    (norm_mul_le_opNorm_mul_adj_c0 hB hadj).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (μ k)))⟩,
    fun ⟨_, hC, hbdd⟩ ↦ let ⟨B, hB, _⟩ := exists_backwardShiftCLM_stepTwoNat_c0_of_bdd hC hbdd
      ⟨B, hB⟩⟩

private def stepTwoAux (f : ℕ → ℂ) (j : ℕ) : ℂ := f (j + 1) + f (j + 2)

private lemma stepTwoAux_iterate_apply (n : ℕ) (f : ℕ → ℂ) (j : ℕ) :
    (stepTwoAux^[n] f) j =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + n + k) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', stepTwoAux, ih (j + 1), ih (j + 2)]
    have h1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + 1 + n + k) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + (n + 1) + k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show j + 1 + n + k = j + (n + 1) + k by omega]
    have h2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + 2 + n + k) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + (n + 1) + (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show j + 2 + n + k = j + (n + 1) + (k + 1) by omega]
    rw [h1, h2, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, Nat.choose_self]
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℂ) * f (j + (n + 1) + (k + 1))) +
          (∑ k ∈ Finset.range n, (Nat.choose n k : ℂ) * f (j + (n + 1) + (k + 1))) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℂ) * f (j + (n + 1) + (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.choose_succ_succ n k, Nat.cast_add, add_mul]; ring
    linear_combination hmid

/-- Explicit binomial iterate formula `(B^n f)(j) = ∑_{k=0}^n C(n, k) f(j + n + k)` on
`WeightedLp`. -/
theorem stepTwoNat_pow_apply_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (n : ℕ) (f : WeightedLp μ hμ p) (j : ℕ) :
    (B ^ n) f j = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + n + k) := by
  have hsem : Function.Semiconj (fun g : WeightedLp μ hμ p ↦ ⇑g) (⇑B) stepTwoAux :=
    fun g ↦ funext fun i ↦ (hB g i).trans (backwardShiftFun_stepTwoNatDigraph hfin g i)
  rw [Dynamics.clm_pow_apply_eq_iterate]
  exact (congrFun ((hsem.iterate_right n).eq f) j).trans (stepTwoAux_iterate_apply n f j)

/-- Explicit binomial iterate formula `(B^n f)(j) = ∑_{k=0}^n C(n, k) f(j + n + k)` on
`WeightedC0`. -/
theorem stepTwoNat_pow_apply_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (n : ℕ) (f : WeightedC0 μ hμ) (j : ℕ) :
    (B ^ n) f j = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * f (j + n + k) := by
  have hsem : Function.Semiconj (fun g : WeightedC0 μ hμ ↦ ⇑g) (⇑B) stepTwoAux :=
    fun g ↦ funext fun i ↦ (hB g i).trans (backwardShiftFun_stepTwoNatDigraph hfin g i)
  rw [Dynamics.clm_pow_apply_eq_iterate]
  exact (congrFun ((hsem.iterate_right n).eq f) j).trans (stepTwoAux_iterate_apply n f j)

end StepTwoDigraph

/-! ### 2. Subcritical topological mixing via Godefroy--Shapiro -/

section StepTwoMixing

private lemma goldenRatio_inv_mul_one_add_inv :
    Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) = 1 := by
  let g := Real.goldenRatio
  have hsq : g ^ 2 = g + 1 := Real.goldenRatio_sq
  have hne : g ≠ 0 := Real.goldenRatio_ne_zero
  change g⁻¹ * (1 + g⁻¹) = 1
  field_simp [hne]; linarith

private lemma exists_stepTwo_pow_bound_of_eventually {μ : ℕ → ℂ} {q' : ℝ}
    (hq' : q' < Real.goldenRatio) {M₀ : ℕ}
    (hbound : ∀ n : ℕ, M₀ ≤ n → ‖μ n‖ ^ (1 / (n : ℝ)) ≤ q') :
    ∃ r : ℝ, 1 < r ∧ r < Real.goldenRatio ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖μ n‖ ≤ C * r ^ n := by
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  let q₀ : ℝ := max ((1 + Real.goldenRatio) / 2) q'
  have hq₀_lt : q₀ < Real.goldenRatio := max_lt (by linarith) hq'
  let r : ℝ := (q₀ + Real.goldenRatio) / 2
  have hr_gt1 : 1 < r := by
    have : (1 + Real.goldenRatio) / 2 ≤ q₀ := le_max_left _ _
    dsimp only [r]; linarith
  have hr_lt : r < Real.goldenRatio := by dsimp only [r]; linarith
  let M : ℕ := max M₀ 1
  have hfar : ∀ n : ℕ, M ≤ n → ‖μ n‖ ≤ r ^ n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by dsimp [M]; omega) hn
    have hle : ‖μ n‖ ^ (1 / (n : ℝ)) ≤ q₀ :=
      (hbound n ((le_max_left M₀ 1).trans hn)).trans (le_max_right ((1 + Real.goldenRatio) / 2) q')
    calc ‖μ n‖ = (‖μ n‖ ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ q₀ ^ (n : ℝ) := Real.rpow_le_rpow (by positivity) hle hn_pos.le
      _ = q₀ ^ n := Real.rpow_natCast q₀ n
      _ ≤ r ^ n := pow_le_pow_left₀
          (by linarith [le_max_left ((1 + Real.goldenRatio) / 2) q']) (by dsimp [r]; linarith) n
  let C : ℝ := max 1 ((Finset.range M).sup'
    ⟨0, Finset.mem_range.mpr (by dsimp [M]; omega)⟩ fun n ↦ ‖μ n‖ / r ^ n)
  refine ⟨r, hr_gt1, hr_lt, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : M ≤ n
  · exact (hfar n hn).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hmem : n ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hle : ‖μ n‖ / r ^ n ≤ C :=
      (Finset.le_sup' (fun k : ℕ ↦ ‖μ k‖ / r ^ k) hmem).trans (le_max_right _ _)
    exact (div_le_iff₀ (by positivity)).mp hle

private lemma stepTwo_eigen_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {r C : ℝ} (hr_pos : 0 < r) (hC : 0 < C)
    (hmu : ∀ n : ℕ, ‖μ n‖ ≤ C * r ^ n) {s : ℂ} (hs : r * ‖s‖ < 1) :
    Memℓp (fun n : ℕ ↦ μ n * s ^ n) p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hθ_nn : 0 ≤ r * ‖s‖ := mul_nonneg hr_pos.le (norm_nonneg s)
  have hθp : (r * ‖s‖) ^ p.toReal < 1 := Real.rpow_lt_one hθ_nn hs hp_pos
  refine (memℓp_gen_iff hp_pos).mpr ?_
  refine ((summable_geometric_of_lt_one (Real.rpow_nonneg hθ_nn _) hθp).mul_left
    (C ^ p.toReal)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hbd : ‖μ n * s ^ n‖ ≤ C * (r * ‖s‖) ^ n := by
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmu n) (by positivity)
  calc ‖μ n * s ^ n‖ ^ p.toReal
      ≤ (C * (r * ‖s‖) ^ n) ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) hbd hp_pos.le
    _ = C ^ p.toReal * ((r * ‖s‖) ^ n) ^ p.toReal := Real.mul_rpow hC.le (by positivity)
    _ = C ^ p.toReal * ((r * ‖s‖) ^ p.toReal) ^ n := by
        rw [← Real.rpow_natCast (r * ‖s‖) n, ← Real.rpow_mul hθ_nn, mul_comm (n : ℝ),
          Real.rpow_mul hθ_nn, Real.rpow_natCast]

private lemma stepTwo_eigen_tendsto_cofinite {μ : ℕ → ℂ} {r C : ℝ} (hr_pos : 0 < r)
    (hmu : ∀ n : ℕ, ‖μ n‖ ≤ C * r ^ n) {s : ℂ} (hs : r * ‖s‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ μ n * s ^ n) Filter.cofinite (nhds 0) := by
  have hsum : Summable fun n : ℕ ↦ ‖μ n * s ^ n‖ :=
    ((summable_geometric_of_lt_one (mul_nonneg hr_pos.le (norm_nonneg s)) hs).mul_left
      C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmu n) (by positivity)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_cofinite_zero

private lemma stepTwo_dense_span_eigenvectors_of_interval {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : ℕ → ℂ} {r C : ℝ}
    (hr_gt1 : 1 < r) (hC : 0 < C) (hmu : ∀ n : ℕ, ‖μ n‖ ≤ C * r ^ n)
    (basis : ℕ → X) (hnorm : ∀ n, ‖basis n‖ = ‖μ n‖)
    {B : X →L[ℂ] X} (eigvec : ℂ → X)
    (hasSum_eig : ∀ s : ℂ, r * ‖s‖ < 1 → HasSum (fun n : ℕ ↦ s ^ n • basis n) (eigvec s))
    (hB_eig : ∀ s : ℂ, r * ‖s‖ < 1 → B (eigvec s) = (s * (1 + s)) • eigvec s)
    (hDense_basis : Dense (Submodule.span ℂ (Set.range basis) : Set X))
    {a b : ℝ} (ha_nn : 0 ≤ a) (hab : a < b) (hb_le : b ≤ r⁻¹)
    (P : ℂ → Prop) (hP : ∀ t ∈ Set.Ioo a b, P ((t : ℂ) * (1 + (t : ℂ)))) :
    Dense (Submodule.span ℂ {v : X | ∃ lam : ℂ, P lam ∧ B v = lam • v} : Set X) := by
  let S : Submodule ℂ X := Submodule.span ℂ {v : X | ∃ lam : ℂ, P lam ∧ B v = lam • v}
  rw [Dense]; intro z; by_contra hz
  let Sc : Submodule ℂ X := S.topologicalClosure
  have hmk_ne : Sc.mkQL z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero Sc).mp h0)
  have hSc_closed : IsClosed (Sc : Set X) := S.isClosed_topologicalClosure
  let _instQuot : NormedAddCommGroup (X ⧸ Sc) := Submodule.Quotient.normedAddCommGroup Sc
  have hmk_norm_ne : ‖Sc.mkQL z‖ ≠ 0 := norm_ne_zero_iff.mpr hmk_ne
  obtain ⟨lf, _, hlf_eq⟩ := exists_dual_vector ℂ (Sc.mkQL z) hmk_norm_ne
  let φ_dual : StrongDual ℂ X := lf.comp Sc.mkQL
  have hφ_z : φ_dual z ≠ 0 := by
    change lf (Sc.mkQL z) ≠ 0; rw [hlf_eq]; exact Complex.ofReal_ne_zero.mpr hmk_norm_ne
  have hφ_S : ∀ w ∈ S, φ_dual w = 0 := fun w hw ↦ by
    simp [φ_dual, (Submodule.Quotient.mk_eq_zero Sc).mpr (S.le_topologicalClosure hw)]
  let coeff : ℕ → ℂ := fun n ↦ φ_dual (basis n)
  let pser : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ coeff
  let r₁ : ℝ≥0 := ⟨(a + b) / 2, by linarith⟩
  have hr₁_val : (r₁ : ℝ) = (a + b) / 2 := rfl
  have hr₁_lt_b : (r₁ : ℝ) < b := by rw [hr₁_val]; linarith
  have hr₁_gt_a : a < (r₁ : ℝ) := by rw [hr₁_val]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hθ₁_lt1 : r * (r₁ : ℝ) < 1 := by
    have hlt : (r₁ : ℝ) < 1 / r := by simpa [one_div] using hr₁_lt_b.trans_le hb_le
    simpa [mul_comm r] using (lt_div_iff₀ hr_pos).mp hlt
  have hr₁_le : (r₁ : ℝ≥0∞) ≤ pser.radius := by
    refine pser.le_radius_of_bound (max 1 (‖φ_dual‖ * C)) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hc_bd : ‖coeff n‖ ≤ ‖φ_dual‖ * C * r ^ n := by
      calc ‖φ_dual (basis n)‖ ≤ ‖φ_dual‖ * ‖basis n‖ := φ_dual.le_opNorm _
        _ = ‖φ_dual‖ * ‖μ n‖ := by rw [hnorm]
        _ ≤ ‖φ_dual‖ * (C * r ^ n) := mul_le_mul_of_nonneg_left (hmu n) (norm_nonneg _)
        _ = ‖φ_dual‖ * C * r ^ n := by ring
    have hpow_le : (r * (r₁ : ℝ)) ^ n ≤ 1 :=
      pow_le_one₀ (mul_nonneg hr_pos.le r₁.2) hθ₁_lt1.le
    calc ‖coeff n‖ * (r₁ : ℝ) ^ n
        ≤ (‖φ_dual‖ * C * r ^ n) * (r₁ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hc_bd (pow_nonneg r₁.2 n)
      _ = (‖φ_dual‖ * C) * (r * (r₁ : ℝ)) ^ n := by rw [mul_pow]; ring
      _ ≤ (‖φ_dual‖ * C) * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ max 1 (‖φ_dual‖ * C) := by rw [mul_one]; exact le_max_right _ _
  have hp_pos : 0 < pser.radius := lt_of_lt_of_le
    (ENNReal.coe_pos.mpr (by exact_mod_cast (by rw [hr₁_val]; linarith : 0 < (r₁ : ℝ)))) hr₁_le
  have hsum_eq : ∀ s : ℂ, ‖s‖ < (r₁ : ℝ) → pser.sum s = φ_dual (eigvec s) := fun s hs ↦ by
    have hrs : r * ‖s‖ < 1 := by
      have hlt : ‖s‖ < 1 / r := by simpa [one_div] using (hs.trans hr₁_lt_b).trans_le hb_le
      simpa [mul_comm r] using (lt_div_iff₀ hr_pos).mp hlt
    have hhas : HasSum (fun n : ℕ ↦ coeff n * s ^ n) (φ_dual (eigvec s)) := by
      refine ((hasSum_eig s hrs).map φ_dual φ_dual.continuous).congr_fun fun n ↦ ?_
      simp [coeff, map_smul, smul_eq_mul, mul_comm]
    exact (tsum_congr fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).trans hhas.tsum_eq
  let t₀ : ℝ := (a + (r₁ : ℝ)) / 2
  let s₀ : ℂ := (t₀ : ℂ)
  have ht₀_gt_a : a < t₀ := by dsimp only [t₀]; linarith
  have ht₀_lt_r₁ : t₀ < (r₁ : ℝ) := by dsimp only [t₀]; linarith
  have hs₀_norm : ‖s₀‖ = t₀ := by
    dsimp only [s₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hs₀_eb : s₀ ∈ Metric.eball (0 : ℂ) pser.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact (by exact_mod_cast (hs₀_norm.trans_lt ht₀_lt_r₁) : (‖s₀‖₊ : ℝ≥0∞) < r₁).trans_le hr₁_le
  have hfreq : ∃ᶠ s in nhdsWithin s₀ {s₀}ᶜ, pser.sum s = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hs₀V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open s₀ hs₀V
    let δ' : ℝ := min (δ / 2) ((r₁ : ℝ) - t₀) / 2
    have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
    let s₁ : ℂ := ((t₀ + δ') : ℝ)
    have hs₁_ne : s₁ ≠ s₀ := fun h ↦ by
      have := Complex.ofReal_injective h; linarith
    have hs₁_dist : dist s₁ s₀ < δ := by
      dsimp only [s₁, s₀]
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), add_sub_cancel_left]
      have : δ' ≤ δ / 4 := by
        dsimp only [δ']; linarith [min_le_left (δ / 2) ((r₁ : ℝ) - t₀)]
      linarith
    have hs₁_U : s₁ ∈ U := hVU ⟨hball hs₁_dist, hs₁_ne⟩
    have ht₁_gt_a : a < t₀ + δ' := by linarith
    have ht₁_lt_r₁ : t₀ + δ' < (r₁ : ℝ) := by
      have : δ' ≤ ((r₁ : ℝ) - t₀) / 2 := by
        dsimp only [δ']; linarith [min_le_right (δ / 2) ((r₁ : ℝ) - t₀)]
      linarith
    have hs₁_norm : ‖s₁‖ = t₀ + δ' := by
      dsimp only [s₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hrs₁ : r * ‖s₁‖ < 1 := by
      have hlt : ‖s₁‖ < 1 / r := by
        simpa [one_div] using (hs₁_norm.trans_lt (ht₁_lt_r₁.trans hr₁_lt_b)).trans_le hb_le
      simpa [mul_comm r] using (lt_div_iff₀ hr_pos).mp hlt
    refine ⟨s₁, hs₁_U, ?_⟩
    rw [hsum_eq s₁ (hs₁_norm.trans_lt ht₁_lt_r₁)]
    exact hφ_S _ (Submodule.subset_span
      ⟨s₁ * (1 + s₁), hP (t₀ + δ') ⟨ht₁_gt_a, ht₁_lt_r₁.trans hr₁_lt_b⟩, hB_eig s₁ hrs₁⟩)
  have heqOn :=
    (pser.hasFPowerSeriesOnBall
      hp_pos).analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball (0 : ℂ) pser.radius).isPreconnected hs₀_eb hfreq
  have hp0 : HasFPowerSeriesAt 0 pser 0 :=
    ((pser.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt).congr
      (Filter.eventually_of_mem (Metric.eball_mem_nhds (0 : ℂ) hp_pos) heqOn)
  have hφ_basis : ∀ n : ℕ, φ_dual (basis n) = 0 := fun n ↦
    congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0.eq_zero) n
  have hφ_zero : φ_dual = 0 := by
    ext w
    have hker : ∀ y ∈ (Submodule.span ℂ (Set.range basis) : Set X), φ_dual y = 0 := by
      intro y hy; obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
      simp only [Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_eq_zero fun n _ ↦ by rw [hφ_basis n, smul_zero]
    have hcl := (isClosed_singleton.preimage φ_dual.continuous).closure_subset_iff.mpr hker
    rw [hDense_basis.closure_eq] at hcl; exact hcl (Set.mem_univ w)
  exact hφ_z (by simp [hφ_zero])

private lemma stepTwo_isTopologicallyMixing_of_pow_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : ℕ → ℂ} {r C : ℝ}
    (hr_gt1 : 1 < r) (hr_lt : r < Real.goldenRatio) (hC : 0 < C)
    (hmu : ∀ n : ℕ, ‖μ n‖ ≤ C * r ^ n)
    (basis : ℕ → X) (hnorm : ∀ n, ‖basis n‖ = ‖μ n‖)
    {B : X →L[ℂ] X} (eigvec : ℂ → X)
    (hasSum_eig : ∀ s : ℂ, r * ‖s‖ < 1 → HasSum (fun n : ℕ ↦ s ^ n • basis n) (eigvec s))
    (hB_eig : ∀ s : ℂ, r * ‖s‖ < 1 → B (eigvec s) = (s * (1 + s)) • eigvec s)
    (hDense_basis : Dense (Submodule.span ℂ (Set.range basis) : Set X)) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hrinv_gt : Real.goldenRatio⁻¹ < r⁻¹ := inv_strictAnti₀ hr_pos hr_lt
  have hφ_inv_rel := goldenRatio_inv_mul_one_add_inv
  have hnorm_poly : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * (1 + (t : ℂ))‖ = t * (1 + t) := fun t ht ↦ by
    have hc : (t : ℂ) * (1 + (t : ℂ)) = ((t * (1 + t) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let b₁ : ℝ := min r⁻¹ (1 / 2)
  have hb₁_pos : 0 < b₁ := lt_min (inv_pos.mpr hr_pos) (by norm_num)
  have hlt1 : Dense (Submodule.span ℂ {v : X | ∃ lam : ℂ, ‖lam‖ < 1 ∧ B v = lam • v} : Set X) :=
    stepTwo_dense_span_eigenvectors_of_interval hr_gt1 hC hmu basis hnorm eigvec hasSum_eig hB_eig
      hDense_basis le_rfl hb₁_pos (min_le_left _ _) (fun lam ↦ ‖lam‖ < 1) fun t ht ↦ by
        rw [hnorm_poly t ht.1.le]
        have ht2 : t < 1 / 2 := ht.2.trans_le (min_le_right _ _)
        nlinarith [ht.1]
  have hgt1 : Dense (Submodule.span ℂ {v : X | ∃ lam : ℂ, 1 < ‖lam‖ ∧ B v = lam • v} : Set X) :=
    stepTwo_dense_span_eigenvectors_of_interval hr_gt1 hC hmu basis hnorm eigvec hasSum_eig hB_eig
      hDense_basis (inv_nonneg.mpr hφ_pos.le) hrinv_gt le_rfl (fun lam ↦ 1 < ‖lam‖) fun t ht ↦ by
        rw [hnorm_poly t ((inv_nonneg.mpr hφ_pos.le).trans ht.1.le)]
        have hpos_inv : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hφ_pos
        nlinarith [ht.1, hφ_inv_rel]
  exact Dynamics.isTopologicallyMixing_of_dense_span_eigenvectors hlt1 hgt1

/-- **Subcritical topological mixing of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`,
eventual root bound)**: if `‖μ n‖ ^ (1 / n) ≤ q'` eventually with `q' < Real.goldenRatio`, then `B`
is topologically mixing. -/
theorem stepTwoNat_isTopologicallyMixing_lp_of_eventually_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    {q' : ℝ} (hq' : q' < Real.goldenRatio) {M₀ : ℕ}
    (hbound : ∀ n : ℕ, M₀ ≤ n → ‖μ n‖ ^ (1 / (n : ℝ)) ≤ q') :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨r, hr_gt1, hr_lt, C, hC, hmu⟩ := exists_stepTwo_pow_bound_of_eventually hq' hbound
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  let eigvec : ℂ → WeightedLp μ hμ p := fun s ↦
    if hs : r * ‖s‖ < 1 then
      mkWeightedLp (μ := μ) (hμ := hμ) (fun n ↦ s ^ n) (stepTwo_eigen_memℓp hp hr_pos hC hmu hs)
    else 0
  have hasSum_eig : ∀ s : ℂ, r * ‖s‖ < 1 →
      HasSum (fun n : ℕ ↦ s ^ n • weightedLpBasisVec μ hμ p n) (eigvec s) := fun s hs ↦ by
    have heq : eigvec s = mkWeightedLp (μ := μ) (hμ := hμ) (fun n ↦ s ^ n)
        (stepTwo_eigen_memℓp hp hr_pos hC hmu hs) := by simp [eigvec, hs]
    rw [heq]
    exact (hasSum_weightedLpBasisVec hp _).congr_fun fun n ↦ by simp
  have hB_eig : ∀ s : ℂ, r * ‖s‖ < 1 → B (eigvec s) = (s * (1 + s)) • eigvec s := fun s hs ↦ by
    have heq : eigvec s = mkWeightedLp (μ := μ) (hμ := hμ) (fun n ↦ s ^ n)
        (stepTwo_eigen_memℓp hp hr_pos hC hmu hs) := by simp [eigvec, hs]
    rw [heq]; refine SequenceSpace.WeightedLp.ext fun j ↦ ?_
    rw [hB _ j, backwardShiftFun_stepTwoNatDigraph, SequenceSpace.WeightedLp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    simp only [mkWeightedLp_apply, pow_add, pow_one]; ring
  exact stepTwo_isTopologicallyMixing_of_pow_bound hr_gt1 hr_lt hC hmu
    (weightedLpBasisVec μ hμ p) norm_weightedLpBasisVec eigvec hasSum_eig hB_eig
    (dense_span_weightedLpBasisVec hp)

/-- **Subcritical topological mixing of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$ (eventual root
bound)**: if `‖μ n‖ ^ (1 / n) ≤ q'` eventually with `q' < Real.goldenRatio`, then `B` is
topologically mixing. -/
theorem stepTwoNat_isTopologicallyMixing_c0_of_eventually_le
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    {q' : ℝ} (hq' : q' < Real.goldenRatio) {M₀ : ℕ}
    (hbound : ∀ n : ℕ, M₀ ≤ n → ‖μ n‖ ^ (1 / (n : ℝ)) ≤ q') :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨r, hr_gt1, hr_lt, C, hC, hmu⟩ := exists_stepTwo_pow_bound_of_eventually hq' hbound
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  let eigvec : ℂ → WeightedC0 μ hμ := fun s ↦
    if hs : r * ‖s‖ < 1 then ⟨fun n ↦ s ^ n, stepTwo_eigen_tendsto_cofinite hr_pos hmu hs⟩ else 0
  have hasSum_eig : ∀ s : ℂ, r * ‖s‖ < 1 →
      HasSum (fun n : ℕ ↦ s ^ n • WeightedC0.basisVec μ hμ n) (eigvec s) := fun s hs ↦ by
    have heq : eigvec s = ⟨fun n ↦ s ^ n, stepTwo_eigen_tendsto_cofinite hr_pos hmu hs⟩ := by
      simp [eigvec, hs]
    rw [heq]; exact WeightedC0.hasSum_basisVec _
  have hB_eig : ∀ s : ℂ, r * ‖s‖ < 1 → B (eigvec s) = (s * (1 + s)) • eigvec s := fun s hs ↦ by
    have heq : eigvec s = ⟨fun n ↦ s ^ n, stepTwo_eigen_tendsto_cofinite hr_pos hmu hs⟩ := by
      simp [eigvec, hs]
    rw [heq]; refine WeightedC0.ext fun j ↦ ?_
    rw [hB _ j, backwardShiftFun_stepTwoNatDigraph, WeightedC0.coe_smul, Pi.smul_apply,
      smul_eq_mul, WeightedC0.coe_mk]
    simp only [pow_add, pow_one]; ring
  exact stepTwo_isTopologicallyMixing_of_pow_bound hr_gt1 hr_lt hC hmu
    (WeightedC0.basisVec μ hμ) WeightedC0.norm_basisVec eigvec hasSum_eig hB_eig
    WeightedC0.dense_span_basisVec

private lemma exists_eventually_le_of_limsup_lt_goldenRatio {μ : ℕ → ℂ}
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))))
    (hlim : Filter.limsup (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))) Filter.atTop <
      Real.goldenRatio) :
    ∃ q' : ℝ, q' < Real.goldenRatio ∧ ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → ‖μ n‖ ^ (1 / (n : ℝ)) ≤ q' := by
  let L := Filter.limsup (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))) Filter.atTop
  let q' := (L + Real.goldenRatio) / 2
  have hlt : L < q' := by dsimp only [q']; linarith
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt hbdd_limsup)
  exact ⟨q', by dsimp only [q']; linarith, M₀, fun n hn ↦ (hM₀ n hn).le⟩

/-- **Subcritical topological mixing of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`)**
when $\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$. -/
theorem stepTwoNat_isTopologicallyMixing_lp_of_limsup_lt_goldenRatio {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))))
    (hlim : Filter.limsup (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))) Filter.atTop <
      Real.goldenRatio) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q', hq', M₀, hM₀⟩ := exists_eventually_le_of_limsup_lt_goldenRatio hbdd_limsup hlim
  exact stepTwoNat_isTopologicallyMixing_lp_of_eventually_le hp hB hq' hM₀

/-- **Subcritical topological mixing of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$** when
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$. -/
theorem stepTwoNat_isTopologicallyMixing_c0_of_limsup_lt_goldenRatio
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))))
    (hlim : Filter.limsup (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))) Filter.atTop <
      Real.goldenRatio) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q', hq', M₀, hM₀⟩ := exists_eventually_le_of_limsup_lt_goldenRatio hbdd_limsup hlim
  exact stepTwoNat_isTopologicallyMixing_c0_of_eventually_le hB hq' hM₀

/-- Hypercyclicity of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`) when
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$. -/
theorem stepTwoNat_isHypercyclic_lp_of_limsup_lt_goldenRatio {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))))
    (hlim : Filter.limsup (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))) Filter.atTop <
      Real.goldenRatio) :
    Dynamics.IsHypercyclic B :=
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  isHypercyclic_of_prodMap (isHypercyclic_prodMap_of_isTopologicallyMixing
    (stepTwoNat_isTopologicallyMixing_lp_of_limsup_lt_goldenRatio hp hB hbdd_limsup hlim))

/-- Hypercyclicity of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$ when
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$. -/
theorem stepTwoNat_isHypercyclic_c0_of_limsup_lt_goldenRatio
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))))
    (hlim : Filter.limsup (fun n : ℕ ↦ ‖μ n‖ ^ (1 / (n : ℝ))) Filter.atTop <
      Real.goldenRatio) :
    Dynamics.IsHypercyclic B :=
  isHypercyclic_of_prodMap (isHypercyclic_prodMap_of_isTopologicallyMixing
    (stepTwoNat_isTopologicallyMixing_c0_of_limsup_lt_goldenRatio hB hbdd_limsup hlim))

/-- Extraction of a uniform eventual root bound `< Real.goldenRatio` from the `[0, ∞]`-valued
`Filter.limsup` condition
`Filter.limsup (fun n ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / n))) Filter.atTop < ENNReal.ofReal φ`,
with no prior boundedness assumption. -/
theorem exists_stepTwo_eventually_lt_goldenRatio_of_ennreal_limsup {μ : ℕ → ℂ}
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    ∃ q' : ℝ, q' < Real.goldenRatio ∧ ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → ‖μ n‖ ^ (1 / (n : ℝ)) ≤ q' := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))
  obtain ⟨c, hLc, hc_lt⟩ := exists_between hlim
  have hc_top : c ≠ ⊤ := hc_lt.ne_top
  have hc_pos : 0 < c := lt_of_le_of_lt bot_le hLc
  have hc_toReal_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top
  have hc_toReal_lt : c.toReal < Real.goldenRatio :=
    (ENNReal.lt_ofReal_iff_toReal_lt hc_top).mp hc_lt
  have hev : ∀ᶠ n : ℕ in Filter.atTop, u n < c := Filter.eventually_lt_of_limsup_lt hLc
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c.toReal, hc_toReal_lt, M₀, fun n hn ↦ ?_⟩
  have hlt : u n < ENNReal.ofReal c.toReal := by
    simpa only [ENNReal.ofReal_toReal hc_top] using hM₀ n hn
  exact ((ENNReal.ofReal_lt_ofReal_iff hc_toReal_pos).mp hlt).le

/-- **Subcritical topological mixing of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`)**
when $\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in `[0, ∞]`. -/
theorem stepTwoNat_isTopologicallyMixing_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q', hq', M₀, hM₀⟩ := exists_stepTwo_eventually_lt_goldenRatio_of_ennreal_limsup hlim
  exact stepTwoNat_isTopologicallyMixing_lp_of_eventually_le hp hB hq' hM₀

/-- **Subcritical topological mixing of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$** when
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in `[0, ∞]`. -/
theorem stepTwoNat_isTopologicallyMixing_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  obtain ⟨q', hq', M₀, hM₀⟩ := exists_stepTwo_eventually_lt_goldenRatio_of_ennreal_limsup hlim
  exact stepTwoNat_isTopologicallyMixing_c0_of_eventually_le hB hq' hM₀

/-- **Subcritical weak mixing of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`)**
when $\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in `[0, ∞]`. -/
theorem stepTwoNat_isTopologicallyWeaklyMixing_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (stepTwoNat_isTopologicallyMixing_lp hp hB hlim).isTopologicallyWeaklyMixing

/-- **Subcritical weak mixing of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$** when
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in `[0, ∞]`. -/
theorem stepTwoNat_isTopologicallyWeaklyMixing_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (stepTwoNat_isTopologicallyMixing_c0 hB hlim).isTopologicallyWeaklyMixing

/-- **Subcritical hypercyclicity of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`)**
when $\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in `[0, ∞]`. -/
theorem stepTwoNat_isHypercyclic_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsHypercyclic B :=
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  isHypercyclic_of_prodMap (isHypercyclic_prodMap_of_isTopologicallyMixing
    (stepTwoNat_isTopologicallyMixing_lp hp hB hlim))

/-- **Subcritical hypercyclicity of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$** when
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$ in `[0, ∞]`. -/
theorem stepTwoNat_isHypercyclic_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite}
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsHypercyclic B :=
  isHypercyclic_of_prodMap (isHypercyclic_prodMap_of_isTopologicallyMixing
    (stepTwoNat_isTopologicallyMixing_c0 hB hlim))

/-- Direct $B_0(I + B_0)$ topological mixing statement on $\ell^p(\mathbb{N}, \mu)$
(`1 ≤ p < ∞`) assuming only that $B_0$ is bounded and
$\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$. -/
theorem stepTwoNat_comp_isTopologicallyMixing_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB₀ : ∀ f j, B₀ f j = f (j + 1))
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsTopologicallyMixing ⇑(B₀.comp (1 + B₀)) :=
  stepTwoNat_isTopologicallyMixing_lp hp
    (hfin := chi_finite_stepTwoNatDigraph) (stepTwoNat_comp_apply_lp hB₀) hlim

/-- Direct $B_0(I + B_0)$ topological mixing statement on $c_0(\mathbb{N}, \mu)$ assuming only that
$B_0$ is bounded and $\limsup_{n \to \infty} |\mu_n|^{1/n} < (1 + \sqrt{5})/2$. -/
theorem stepTwoNat_comp_isTopologicallyMixing_c0
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB₀ : ∀ f j, B₀ f j = f (j + 1))
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsTopologicallyMixing ⇑(B₀.comp (1 + B₀)) :=
  stepTwoNat_isTopologicallyMixing_c0
    (hfin := chi_finite_stepTwoNatDigraph) (stepTwoNat_comp_apply_c0 hB₀) hlim

/-- Direct $B_0(I + B_0)$ hypercyclicity statement on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`). -/
theorem stepTwoNat_comp_isHypercyclic_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB₀ : ∀ f j, B₀ f j = f (j + 1))
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsHypercyclic (B₀.comp (1 + B₀)) :=
  stepTwoNat_isHypercyclic_lp hp
    (hfin := chi_finite_stepTwoNatDigraph) (stepTwoNat_comp_apply_lp hB₀) hlim

/-- Direct $B_0(I + B_0)$ hypercyclicity statement on $c_0(\mathbb{N}, \mu)$. -/
theorem stepTwoNat_comp_isHypercyclic_c0
    {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB₀ : ∀ f j, B₀ f j = f (j + 1))
    (hlim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖μ n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio) :
    Dynamics.IsHypercyclic (B₀.comp (1 + B₀)) :=
  stepTwoNat_isHypercyclic_c0
    (hfin := chi_finite_stepTwoNatDigraph) (stepTwoNat_comp_apply_c0 hB₀) hlim

end StepTwoMixing

/-! ### 3. Critical lower-bound non-hypercyclicity at $q_0 = (1 + \sqrt{5})/2$ -/

section StepTwoObstruction

private lemma sum_choose_goldenRatio_inv_eq_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (Real.goldenRatio⁻¹) ^ (n + k) = 1 := by
  have h1 := goldenRatio_inv_mul_one_add_inv
  calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (Real.goldenRatio⁻¹) ^ (n + k)
      = (Real.goldenRatio⁻¹) ^ n *
          ∑ k ∈ Finset.range (n + 1), (Real.goldenRatio⁻¹) ^ k * 1 ^ (n - k) *
            (Nat.choose n k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_pow, pow_add]; ring
    _ = (Real.goldenRatio⁻¹) ^ n * (Real.goldenRatio⁻¹ + 1) ^ n := by
        rw [← add_pow (Real.goldenRatio⁻¹) (1 : ℝ) n]
    _ = (Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹)) ^ n := by
        rw [← mul_pow, add_comm]
    _ = 1 := by rw [h1, one_pow]

private lemma stepTwoNat_not_isHypercyclic_aux {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {μ : ℕ → ℂ} (hμ : ∀ j, μ j ≠ 0) (eval : X → ℕ → ℂ) (basis : ℕ → X)
    (heval_sub : ∀ f g j, eval (f - g) j = eval f j - eval g j)
    (heval_basis_zero : eval (basis 0) 0 = 1)
    (hnorm_mul_le : ∀ f j, ‖μ j * eval f j‖ ≤ ‖f‖)
    {B : X →L[ℂ] X}
    (hBpow : ∀ (n : ℕ) (f : X),
      eval ((B ^ n) f) 0 = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * eval f (n + k))
    {C : ℝ} (hC_pos : 0 < C) (hC_bd : ∀ n : ℕ, C * Real.goldenRatio ^ n ≤ ‖μ n‖) :
    ¬ Dynamics.IsHypercyclic B := by
  intro hhyp
  have : Nontrivial X := ⟨⟨basis 0, 0, fun h0 ↦ by
    have h1 := congrArg (fun g : X ↦ eval g 0) h0
    have hz : eval (0 : X) 0 = 0 := by
      have hs := heval_sub (0 : X) 0 0; rw [sub_zero, sub_self] at hs; exact hs
    rw [heval_basis_zero, hz] at h1; exact one_ne_zero h1⟩⟩
  let ε : ℝ := min (C / 4) (1 / 4)
  have hε_pos : 0 < ε := lt_min (div_pos hC_pos (by norm_num)) (by norm_num)
  have hμ0_pos : 0 < ‖μ 0‖ := norm_pos_iff.mpr (hμ 0)
  obtain ⟨n, _, f, hfU, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hhyp
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε_pos⟩
    Metric.isOpen_ball ⟨basis 0, Metric.mem_ball_self (mul_pos hε_pos hμ0_pos)⟩ 0
  rw [Metric.mem_ball, dist_zero_right] at hfU
  rw [Metric.mem_ball, dist_eq_norm] at hfV
  have hdiff : ‖eval ((B ^ n) f) 0 - 1‖ < ε := by
    have h1 : ‖μ 0‖ * ‖eval ((B ^ n) f - basis 0) 0‖ ≤ ‖(B ^ n) f - basis 0‖ := by
      simpa only [norm_mul] using hnorm_mul_le ((B ^ n) f - basis 0) 0
    rw [heval_sub, heval_basis_zero] at h1
    exact (le_div_iff₀' hμ0_pos).mpr h1 |>.trans_lt ((div_lt_iff₀ hμ0_pos).mpr
      (by linarith [hfV]))
  have htri := norm_sub_norm_le (1 : ℂ) (eval ((B ^ n) f) 0)
  rw [norm_one, norm_sub_rev] at htri
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hsum_gt : (1 / 2 : ℝ) < ‖eval ((B ^ n) f) 0‖ := by linarith
  have hcoord : ∀ m : ℕ, ‖eval f m‖ ≤ (ε / C) * (Real.goldenRatio⁻¹) ^ m := fun m ↦ by
    have hφm_pos : 0 < Real.goldenRatio ^ m := pow_pos Real.goldenRatio_pos m
    have hm1 : (C * Real.goldenRatio ^ m) * ‖eval f m‖ ≤ ε := by
      calc (C * Real.goldenRatio ^ m) * ‖eval f m‖
          ≤ ‖μ m‖ * ‖eval f m‖ := mul_le_mul_of_nonneg_right (hC_bd m) (norm_nonneg _)
        _ = ‖μ m * eval f m‖ := (norm_mul _ _).symm
        _ ≤ ‖f‖ := hnorm_mul_le f m
        _ ≤ ε := hfU.le
    rw [inv_pow]
    exact (le_div_iff₀' (mul_pos hC_pos hφm_pos)).mpr hm1 |>.trans_eq (by
      field_simp [hC_pos.ne', hφm_pos.ne'])
  have hsum_le : ‖eval ((B ^ n) f) 0‖ ≤ ε / C := by
    rw [hBpow n f]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (n + 1), ‖(Nat.choose n k : ℂ) * eval f (n + k)‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * ((ε / C) * (Real.goldenRatio⁻¹) ^ (n + k)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hcoord (n + k)) (Nat.cast_nonneg _)
      _ = (ε / C) * ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (Real.goldenRatio⁻¹) ^ (n + k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ε / C := by rw [sum_choose_goldenRatio_inv_eq_one, mul_one]
  have hεC_le : ε / C ≤ 1 / 4 := (div_le_iff₀ hC_pos).mpr (by
    calc ε ≤ C / 4 := min_le_left _ _
      _ = (1 / 4) * C := by ring)
  linarith

/-- **Critical non-hypercyclicity of $B_0 (I + B_0)$ on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p`)**:
if `C * ((1 + √5) / 2) ^ n ≤ ‖μ n‖` for some `C > 0` and all `n : ℕ`, then `B` is not
hypercyclic. -/
theorem stepTwoNat_not_isHypercyclic_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    {C : ℝ} (hC_pos : 0 < C) (hC_bd : ∀ n : ℕ, C * Real.goldenRatio ^ n ≤ ‖μ n‖) :
    ¬ Dynamics.IsHypercyclic B :=
  stepTwoNat_not_isHypercyclic_aux hμ (fun f j ↦ f j) (weightedLpBasisVec μ hμ p)
    (fun _ _ _ ↦ rfl) (weightedLpBasisVec_self 0) weightedLp_norm_mul_apply_le_norm
    (fun n f ↦ by simpa only [zero_add] using stepTwoNat_pow_apply_lp hB n f 0) hC_pos hC_bd

/-- **Critical non-hypercyclicity of $B_0 (I + B_0)$ on $c_0(\mathbb{N}, \mu)$**:
if `C * ((1 + √5) / 2) ^ n ≤ ‖μ n‖` for some `C > 0` and all `n : ℕ`, then `B` is not
hypercyclic. -/
theorem stepTwoNat_not_isHypercyclic_c0
    {hfin : ∀ j, (chi stepTwoNatDigraph j).Finite} {μ : ℕ → ℂ} {hμ : ∀ j, μ j ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f j, B f j = backwardShiftFun stepTwoNatDigraph hfin f j)
    {C : ℝ} (hC_pos : 0 < C) (hC_bd : ∀ n : ℕ, C * Real.goldenRatio ^ n ≤ ‖μ n‖) :
    ¬ Dynamics.IsHypercyclic B :=
  stepTwoNat_not_isHypercyclic_aux hμ (fun f j ↦ f j) (WeightedC0.basisVec μ hμ)
    (fun _ _ _ ↦ rfl) (WeightedC0.basisVec_self 0) WeightedC0.norm_mul_apply_le_norm
    (fun n f ↦ by simpa only [zero_add] using stepTwoNat_pow_apply_c0 hB n f 0) hC_pos hC_bd

end StepTwoObstruction

/-! ### 4. Concrete intended-domain witnesses for $B_0 (I + B_0)$ -/

section StepTwoWitnesses

/-- Subcritical exponential weight `n ↦ (3 / 2) ^ n` on $\mathbb{N}$ (`3 / 2 < (1 + √5) / 2`). -/
noncomputable def stepTwoPosWeight (n : ℕ) : ℂ := ((3 / 2 : ℝ) : ℂ) ^ n

lemma stepTwoPosWeight_ne_zero (n : ℕ) : stepTwoPosWeight n ≠ 0 := by
  dsimp only [stepTwoPosWeight]
  exact pow_ne_zero n (Complex.ofReal_ne_zero.mpr (by norm_num))

private lemma norm_stepTwoPosWeight (n : ℕ) :
    ‖stepTwoPosWeight n‖ = (3 / 2 : ℝ) ^ n := by
  rw [stepTwoPosWeight, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

private lemma three_halves_lt_goldenRatio : (3 / 2 : ℝ) < Real.goldenRatio := by
  have hsq := Real.goldenRatio_sq
  have hgt1 := Real.one_lt_goldenRatio
  nlinarith

private lemma stepTwoPosWeight_limsup_lt_goldenRatio :
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (‖stepTwoPosWeight n‖ ^ (1 / (n : ℝ)))) Filter.atTop <
      ENNReal.ofReal Real.goldenRatio := by
  have hle : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (‖stepTwoPosWeight n‖ ^ (1 / (n : ℝ)))) Filter.atTop ≤
      ENNReal.ofReal (3 / 2) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [norm_stepTwoPosWeight, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  exact hle.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff Real.goldenRatio_pos).mpr three_halves_lt_goldenRatio)

/-- Concrete positive witness on $\ell^2(\mathbb{N}, \mu)$ for `μ n = (3 / 2) ^ n`: both `B₀` and
`B = B₀ (I + B₀)` are bounded, and `B` is topologically mixing (hence weakly mixing and
hypercyclic). -/
theorem exists_stepTwoNat_pos_isTopologicallyMixing_lp :
    ∃ B₀ B : WeightedLp stepTwoPosWeight stepTwoPosWeight_ne_zero 2 →L[ℂ]
        WeightedLp stepTwoPosWeight stepTwoPosWeight_ne_zero 2,
      (∀ f j, B₀ f j = f (j + 1)) ∧ B = B₀.comp (1 + B₀) ∧
        (∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧
        Dynamics.IsHypercyclic B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B₀, hB₀, _⟩ := exists_unilateralShiftCLM_lp_of_bdd (p := 2) hp
    (μ := stepTwoPosWeight) (hμ := stepTwoPosWeight_ne_zero) zero_lt_one fun j ↦ by
      rw [one_mul, norm_stepTwoPosWeight, norm_stepTwoPosWeight]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  let B := B₀.comp (1 + B₀)
  have hB : ∀ f j,
      B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j :=
    stepTwoNat_comp_apply_lp hB₀
  have hmix : Dynamics.IsTopologicallyMixing ⇑B :=
    stepTwoNat_isTopologicallyMixing_lp hp hB stepTwoPosWeight_limsup_lt_goldenRatio
  have : TopologicalSpace.SeparableSpace
      (WeightedLp stepTwoPosWeight stepTwoPosWeight_ne_zero 2) :=
    separableSpace_weightedLp hp
  exact ⟨B₀, B, hB₀, rfl, hB, hmix, hmix.isTopologicallyWeaklyMixing,
    isHypercyclic_of_prodMap (isHypercyclic_prodMap_of_isTopologicallyMixing hmix)⟩

/-- Concrete positive witness on $c_0(\mathbb{N}, \mu)$ for `μ n = (3 / 2) ^ n`: both `B₀` and
`B = B₀ (I + B₀)` are bounded, and `B` is topologically mixing (hence weakly mixing and
hypercyclic). -/
theorem exists_stepTwoNat_pos_isTopologicallyMixing_c0 :
    ∃ B₀ B : WeightedC0 stepTwoPosWeight stepTwoPosWeight_ne_zero →L[ℂ]
        WeightedC0 stepTwoPosWeight stepTwoPosWeight_ne_zero,
      (∀ f j, B₀ f j = f (j + 1)) ∧ B = B₀.comp (1 + B₀) ∧
        (∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧
        Dynamics.IsHypercyclic B := by
  obtain ⟨B₀, hB₀, _⟩ := exists_unilateralShiftCLM_c0_of_bdd
    (μ := stepTwoPosWeight) (hμ := stepTwoPosWeight_ne_zero) zero_lt_one fun j ↦ by
      rw [one_mul, norm_stepTwoPosWeight, norm_stepTwoPosWeight]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  let B := B₀.comp (1 + B₀)
  have hB : ∀ f j,
      B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j :=
    stepTwoNat_comp_apply_c0 hB₀
  have hmix : Dynamics.IsTopologicallyMixing ⇑B :=
    stepTwoNat_isTopologicallyMixing_c0 hB stepTwoPosWeight_limsup_lt_goldenRatio
  exact ⟨B₀, B, hB₀, rfl, hB, hmix, hmix.isTopologicallyWeaklyMixing,
    isHypercyclic_of_prodMap (isHypercyclic_prodMap_of_isTopologicallyMixing hmix)⟩

/-- Critical golden-ratio exponential weight `n ↦ ((1 + √5) / 2) ^ n` on $\mathbb{N}$. -/
noncomputable def stepTwoCritWeight (n : ℕ) : ℂ := (Real.goldenRatio : ℂ) ^ n

lemma stepTwoCritWeight_ne_zero (n : ℕ) : stepTwoCritWeight n ≠ 0 := by
  dsimp only [stepTwoCritWeight]
  exact pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero)

private lemma norm_stepTwoCritWeight (n : ℕ) :
    ‖stepTwoCritWeight n‖ = Real.goldenRatio ^ n := by
  rw [stepTwoCritWeight, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.goldenRatio_pos.le]

/-- Concrete critical witness on $\ell^2(\mathbb{N}, \mu)$ for `μ n = ((1 + √5) / 2) ^ n`: both
`B₀` and `B = B₀ (I + B₀)` are bounded, yet `B` is not hypercyclic. -/
theorem exists_stepTwoNat_crit_not_isHypercyclic_lp :
    ∃ B₀ B : WeightedLp stepTwoCritWeight stepTwoCritWeight_ne_zero 2 →L[ℂ]
        WeightedLp stepTwoCritWeight stepTwoCritWeight_ne_zero 2,
      (∀ f j, B₀ f j = f (j + 1)) ∧ B = B₀.comp (1 + B₀) ∧
        (∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ∧
        ¬ Dynamics.IsHypercyclic B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B₀, hB₀, _⟩ := exists_unilateralShiftCLM_lp_of_bdd (p := 2) hp
    (μ := stepTwoCritWeight) (hμ := stepTwoCritWeight_ne_zero) zero_lt_one fun j ↦ by
      rw [one_mul, norm_stepTwoCritWeight, norm_stepTwoCritWeight]
      exact pow_le_pow_right₀ Real.one_lt_goldenRatio.le (Nat.le_succ j)
  let B := B₀.comp (1 + B₀)
  have hB : ∀ f j,
      B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j :=
    stepTwoNat_comp_apply_lp hB₀
  refine ⟨B₀, B, hB₀, rfl, hB, stepTwoNat_not_isHypercyclic_lp hB zero_lt_one fun n ↦ ?_⟩
  rw [one_mul, norm_stepTwoCritWeight]

/-- Concrete critical witness on $c_0(\mathbb{N}, \mu)$ for `μ n = ((1 + √5) / 2) ^ n`: both
`B₀` and `B = B₀ (I + B₀)` are bounded, yet `B` is not hypercyclic. -/
theorem exists_stepTwoNat_crit_not_isHypercyclic_c0 :
    ∃ B₀ B : WeightedC0 stepTwoCritWeight stepTwoCritWeight_ne_zero →L[ℂ]
        WeightedC0 stepTwoCritWeight stepTwoCritWeight_ne_zero,
      (∀ f j, B₀ f j = f (j + 1)) ∧ B = B₀.comp (1 + B₀) ∧
        (∀ f j, B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j) ∧
        ¬ Dynamics.IsHypercyclic B := by
  obtain ⟨B₀, hB₀, _⟩ := exists_unilateralShiftCLM_c0_of_bdd
    (μ := stepTwoCritWeight) (hμ := stepTwoCritWeight_ne_zero) zero_lt_one fun j ↦ by
      rw [one_mul, norm_stepTwoCritWeight, norm_stepTwoCritWeight]
      exact pow_le_pow_right₀ Real.one_lt_goldenRatio.le (Nat.le_succ j)
  let B := B₀.comp (1 + B₀)
  have hB : ∀ f j,
      B f j = backwardShiftFun stepTwoNatDigraph chi_finite_stepTwoNatDigraph f j :=
    stepTwoNat_comp_apply_c0 hB₀
  refine ⟨B₀, B, hB₀, rfl, hB, stepTwoNat_not_isHypercyclic_c0 hB zero_lt_one fun n ↦ ?_⟩
  rw [one_mul, norm_stepTwoCritWeight]

end StepTwoWitnesses

end Papers.arxiv_2312_13934
