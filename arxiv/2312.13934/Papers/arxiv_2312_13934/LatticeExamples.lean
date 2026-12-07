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

public import PaperLib.Analysis.Normed.BanachFrame.Grunblum
public import Mathlib.Analysis.Normed.Module.Bases
public import Papers.arxiv_2312_13934.LatticeGraphs

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Empty-Child Obstacle, Parent Bottlenecks, Cyclic Rolewicz Shifts, and Schauder Shifts

This module formalizes the Section 1 empty-child non-hypercyclicity obstacle and the first three
items of Section 6 of `arXiv:2312.13934v2` under standard Lean axioms:

1. **Empty-child obstacle (Section 1)**: if `chi G v = ∅`, then `(B f) v = 0` and
   `(B^n f) v = 0` (`n ≥ 1`), so no bounded backward shift on $\ell^p(V, \mu)$ or $c_0(V, \mu)$ is
   hypercyclic.
2. **Parent-bottleneck obstruction**: if `v` has two distinct parents `u₁ ≠ u₂` whose children
   are `{v}`, no bounded backward shift on $\ell^p(V, \mu)$ or $c_0(V, \mu)$ is hypercyclic;
   instantiated on `bottleneckDigraph` with $\mu = 1$ witnesses.
3. **Rolewicz shift on $\mathbb{N}$ with a 2-cycle**: on the digraph with edges $i \to i + 1$ and
   $1 \to 0$, parity formulas for $B^{2n+1}, B^{2n+2}$, density in $\ell^p(\mathbb{N})$
   ($1 < p < \infty$) of finitely supported sequences with zero even/odd sums, and topological
   mixing of $\alpha \cdot B$ for $|\alpha| > 1$ (with $\alpha = 2, p = 2$).
4. **Schauder-basis weighted shift representation**: any `T : X →L[ℂ] X` with `SchauderBasis ℂ X`
   is isometrically conjugate via `b.coordSeqLinearIsometryEquiv` to a weighted shift on
   `b.CoordSeqSpace` over the matrix support digraph
   $i \to n \iff b.\mathrm{coord}\, i\, (T (b\, n)) \ne 0$.

## Main declarations

- **Empty-child obstacle**: `backwardShiftFun_eq_zero_of_chi_eq_empty`,
  `not_isHypercyclic_of_chi_eq_empty_lp`, `not_isHypercyclic_of_chi_eq_empty_c0`.
- **Example 1**: `not_isHypercyclic_of_nontrivial_par_chiSet_singleton_lp`,
  `not_isHypercyclic_of_nontrivial_par_chiSet_singleton_c0`, `bottleneckVertexSet`,
  `bottleneckDigraph`, `chi_finite_bottleneckDigraph`, `bottleneck_not_isHypercyclic_lp`,
  `bottleneck_not_isHypercyclic_c0`, `bottleneck_exists_backwardShift_not_isHypercyclic_lp`,
  `bottleneck_exists_backwardShift_not_isHypercyclic_c0`.
- **Example 2**: `cycleNatDigraph`, `chi_finite_cycleNatDigraph`,
  `backwardShiftFun_cycleNatDigraph`, `cycleNatShiftLp`, `cycleNatShiftLp_eq_backwardShiftFun`,
  `cycleNatShiftLp_pow_odd_apply`, `cycleNatShiftLp_pow_even_succ_apply`,
  `evenOddZeroSumSubmodule`, `dense_evenOddZeroSumSubmodule`,
  `cycleNatRolewicz_isTopologicallyMixing`, `cycleNatRolewicz_isHypercyclic`,
  `cycleNatRolewicz_two_isTopologicallyMixing`.
- **Remark (Schauder basis)**: `schauderMatrixDigraph`, `schauderEdgeWeight`,
  `schauderCoord_map_hasSum`, `schauderWeightedShiftCLM`, `schauderWeightedShiftCLM_apply`,
  `schauderWeightedShiftCLM_apply_hasSum`, `schauderCoordSeq_conj_weightedShift`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Sections 1, 6):
Section 1 `Chi(v) = \emptyset`, Example 1 (`bottleneckDigraph`), Example 2 (`cycleNatShiftLp`),
and the Schauder-basis remark (`schauderCoordSeq_conj_weightedShift`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 0. Section 1 empty-child obstruction (`Chi(v) = \emptyset`) -/

section EmptyChiObstacle

/-- If `chi G v = ∅`, then `backwardShiftFun G hfin f v = 0` for every `f`. -/
theorem backwardShiftFun_eq_zero_of_chi_eq_empty {V : Type*} {G : Digraph V}
    {hfin : ∀ w, (chi G w).Finite} {v : V} (hchi : chi G v = ∅) (f : V → ℂ) :
    backwardShiftFun G hfin f v = 0 := by
  rw [backwardShiftFun_def]
  exact Finset.sum_eq_zero fun u hu ↦ by
    have hu' : u ∈ chi G v := (hfin v).mem_toFinset.mp hu
    rw [hchi] at hu'; exact hu'.elim

private lemma nontrivial_of_eval_basis {X V : Type*} [AddGroup X] (eval : X → V → ℂ)
    (basis : V → X) (v : V) (hsub : ∀ f g w, eval (f - g) w = eval f w - eval g w)
    (hself : ∀ w, eval (basis w) w = 1) : Nontrivial X :=
  ⟨⟨basis v, 0, fun h0 ↦ by
    have h1 := congrArg (fun g : X ↦ eval g v) h0
    have he0 : eval (0 : X) v = 0 := by simpa using hsub (0 : X) 0 v
    rw [hself, he0] at h1; exact one_ne_zero h1⟩⟩

private lemma not_isHypercyclic_of_coord_zero {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : V → ℂ} (hμ : ∀ w, μ w ≠ 0)
    (eval : X → V → ℂ) (basis : V → X) (hsub : ∀ f g w, eval (f - g) w = eval f w - eval g w)
    (hself : ∀ w, eval (basis w) w = 1) (hdiv : ∀ f w, ‖eval f w‖ ≤ ‖f‖ / ‖μ w‖)
    {B : X →L[ℂ] X} {v : V} (hzero : ∀ (n : ℕ), 0 < n → ∀ f : X, eval ((B ^ n) f) v = 0) :
    ¬ Dynamics.IsHypercyclic B := by
  intro hhyp
  have := nontrivial_of_eval_basis eval basis v hsub hself
  have hr : 0 < (1 / 2) * ‖μ v‖ := mul_pos (by norm_num) (norm_pos_iff.mpr (hμ v))
  obtain ⟨n, hn, f, _, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hhyp isOpen_univ
    ⟨0, trivial⟩ Metric.isOpen_ball ⟨basis v, Metric.mem_ball_self hr⟩ 0
  rw [Metric.mem_ball, dist_eq_norm] at hfV
  have hd : ‖eval ((B ^ n) f) v - 1‖ < 1 / 2 := by
    simpa only [hsub, hself] using (hdiv ((B ^ n) f - basis v) v).trans_lt
      ((div_lt_iff₀ (norm_pos_iff.mpr (hμ v))).mpr hfV)
  rw [hzero n hn f, zero_sub, norm_neg, norm_one] at hd; norm_num at hd

private lemma pow_apply_eq_zero_of_chi_eq_empty {V X : Type*}
    [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    {G : Digraph V} {hfin : ∀ w, (chi G w).Finite} (eval : X → V → ℂ) {B : X →L[ℂ] X}
    (hB : ∀ f w, eval (B f) w = backwardShiftFun G hfin (eval f) w)
    {v : V} (hchi : chi G v = ∅) {n : ℕ} (hn : 0 < n) (f : X) :
    eval ((B ^ n) f) v = 0 := by
  rcases n with _ | m
  · omega
  · rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply',
      ← Dynamics.clm_pow_apply_eq_iterate, hB ((B ^ m) f) v]
    exact backwardShiftFun_eq_zero_of_chi_eq_empty hchi (eval ((B ^ m) f))

/-- **Section 1 empty-child obstacle on $\ell^p(V, \mu)$**: if there exists a vertex `v` with
`chi G v = ∅`, then no bounded backward shift on `WeightedLp μ hμ p` (`1 ≤ p`) is hypercyclic. -/
theorem not_isHypercyclic_of_chi_eq_empty_lp {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : Digraph V} {hfin : ∀ w, (chi G w).Finite}
    {μ : V → ℂ} {hμ : ∀ w, μ w ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f w, B f w = backwardShiftFun G hfin f w) (hchi : ∃ v : V, chi G v = ∅) :
    ¬ Dynamics.IsHypercyclic B := by
  classical
  obtain ⟨v, hv⟩ := hchi
  exact not_isHypercyclic_of_coord_zero hμ (fun f w ↦ f w) (weightedLpBasisVec μ hμ p)
    (fun _ _ _ ↦ rfl) weightedLpBasisVec_self weightedLp_norm_apply_le_div_norm
    fun n hn f ↦ pow_apply_eq_zero_of_chi_eq_empty (fun g w ↦ g w) hB hv hn f

/-- **Section 1 empty-child obstacle on $c_0(V, \mu)$**: if there exists a vertex `v` with
`chi G v = ∅`, then no bounded backward shift on `WeightedC0 μ hμ` is hypercyclic. -/
theorem not_isHypercyclic_of_chi_eq_empty_c0 {V : Type*}
    {G : Digraph V} {hfin : ∀ w, (chi G w).Finite}
    {μ : V → ℂ} {hμ : ∀ w, μ w ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f w, B f w = backwardShiftFun G hfin f w) (hchi : ∃ v : V, chi G v = ∅) :
    ¬ Dynamics.IsHypercyclic B := by
  classical
  obtain ⟨v, hv⟩ := hchi
  exact not_isHypercyclic_of_coord_zero hμ (fun f w ↦ f w) (WeightedC0.basisVec μ hμ)
    (fun _ _ _ ↦ rfl) WeightedC0.basisVec_self WeightedC0.norm_apply_le_div_norm
    fun n hn f ↦ pow_apply_eq_zero_of_chi_eq_empty (fun g w ↦ g w) hB hv hn f

end EmptyChiObstacle

/-! ### 1. Example 1: Parent-bottleneck obstruction to hypercyclicity -/

section BottleneckExample

private lemma not_isHypercyclic_of_equal_coords {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : V → ℂ} (hμ : ∀ w, μ w ≠ 0)
    (eval : X → V → ℂ) (basis : V → X) (hsub : ∀ f g w, eval (f - g) w = eval f w - eval g w)
    (hself : ∀ w, eval (basis w) w = 1) (hne_b : ∀ {w₁ w₂}, w₂ ≠ w₁ → eval (basis w₁) w₂ = 0)
    (hdiv : ∀ f w, ‖eval f w‖ ≤ ‖f‖ / ‖μ w‖) {B : X →L[ℂ] X} {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (heq_pos : ∀ (n : ℕ), 0 < n → ∀ f : X, eval ((B ^ n) f) u₁ = eval ((B ^ n) f) u₂) :
    ¬ Dynamics.IsHypercyclic B := by
  intro hhyp
  have := nontrivial_of_eval_basis eval basis u₁ hsub hself
  have hr : 0 < (1 / 3) * min ‖μ u₁‖ ‖μ u₂‖ :=
    mul_pos (by norm_num) (lt_min (norm_pos_iff.mpr (hμ u₁)) (norm_pos_iff.mpr (hμ u₂)))
  obtain ⟨n, hn, f, _, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hhyp isOpen_univ
    ⟨0, trivial⟩ Metric.isOpen_ball ⟨basis u₁, Metric.mem_ball_self hr⟩ 0
  rw [Metric.mem_ball, dist_eq_norm] at hfV
  have hd₁ : ‖eval ((B ^ n) f) u₁ - 1‖ < 1 / 3 := by
    simpa only [hsub, hself] using (hdiv ((B ^ n) f - basis u₁) u₁).trans_lt
      ((div_lt_iff₀ (norm_pos_iff.mpr (hμ u₁))).mpr
        (hfV.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))))
  have hd₂ : ‖eval ((B ^ n) f) u₂‖ < 1 / 3 := by
    simpa only [hsub, hne_b hne.symm, sub_zero] using (hdiv ((B ^ n) f - basis u₁) u₂).trans_lt
      ((div_lt_iff₀ (norm_pos_iff.mpr (hμ u₂))).mpr
        (hfV.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))))
  rw [← heq_pos n hn f] at hd₂
  have htri := norm_sub_norm_le (1 : ℂ) (eval ((B ^ n) f) u₁)
  rw [norm_one, norm_sub_rev] at htri; linarith

private lemma backwardShiftFun_eq_of_chi_eq_singleton {V : Type*} {G : Digraph V}
    {hfin : ∀ w, (chi G w).Finite} {v u : V} (hpar : u ∈ par G v)
    (hchi : chiSet G (par G v) ⊆ {v}) (f : V → ℂ) :
    backwardShiftFun G hfin f u = f v := by
  classical
  have hs : ∀ w : V, w ∈ ({v} : Finset V) ↔ G.Adj u w := fun w ↦ by
    rw [Finset.mem_singleton]
    exact ⟨fun hw ↦ hw ▸ mem_par_iff.mp hpar,
      fun hadj ↦ Set.mem_singleton_iff.mp (hchi (mem_chiSet_iff.mpr ⟨u, hpar, hadj⟩))⟩
  rw [backwardShiftFun_eq_sum_finset G hfin f hs, Finset.sum_singleton]

private lemma pow_apply_eq_pred_of_par_chiSet_singleton {V X : Type*}
    [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    {G : Digraph V} {hfin : ∀ w, (chi G w).Finite} (eval : X → V → ℂ) {B : X →L[ℂ] X}
    (hB : ∀ f w, eval (B f) w = backwardShiftFun G hfin (eval f) w)
    {v u : V} (hpar : u ∈ par G v) (hchi : chiSet G (par G v) ⊆ {v})
    {n : ℕ} (hn : 0 < n) (f : X) :
    eval ((B ^ n) f) u = eval ((B ^ (n - 1)) f) v := by
  rcases n with _ | m
  · omega
  · rw [Nat.add_sub_cancel, Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply',
      ← Dynamics.clm_pow_apply_eq_iterate, hB ((B ^ m) f) u]
    exact backwardShiftFun_eq_of_chi_eq_singleton hpar hchi (eval ((B ^ m) f))

/-- **General parent-bottleneck obstruction on $\ell^p(V, \mu)$**: if a vertex `v` in `G` has
`(par G v).Nontrivial` (`|Par(v)| > 1`) and `chiSet G (par G v) = {v}` (`Chi(Par(v)) = {v}`), then
no bounded backward shift on `WeightedLp μ hμ p` (`1 ≤ p`) is hypercyclic. -/
theorem not_isHypercyclic_of_nontrivial_par_chiSet_singleton_lp {V : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {G : Digraph V} {hfin : ∀ w, (chi G w).Finite}
    {μ : V → ℂ} {hμ : ∀ w, μ w ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f w, B f w = backwardShiftFun G hfin f w)
    {v : V} (hpar : (par G v).Nontrivial) (hchi : chiSet G (par G v) = {v}) :
    ¬ Dynamics.IsHypercyclic B := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hpar
  refine not_isHypercyclic_of_equal_coords hμ (fun f w ↦ f w) (weightedLpBasisVec μ hμ p)
    (fun _ _ _ ↦ rfl) weightedLpBasisVec_self (fun h ↦ weightedLpBasisVec_ne h)
    weightedLp_norm_apply_le_div_norm hne fun n hn f ↦ ?_
  rw [pow_apply_eq_pred_of_par_chiSet_singleton (fun g w ↦ g w) hB hu₁ hchi.le hn f,
    pow_apply_eq_pred_of_par_chiSet_singleton (fun g w ↦ g w) hB hu₂ hchi.le hn f]

/-- **General parent-bottleneck obstruction on $c_0(V, \mu)$**: if a vertex `v` in `G` has
`(par G v).Nontrivial` (`|Par(v)| > 1`) and `chiSet G (par G v) = {v}` (`Chi(Par(v)) = {v}`), then
no bounded backward shift on `WeightedC0 μ hμ` is hypercyclic. -/
theorem not_isHypercyclic_of_nontrivial_par_chiSet_singleton_c0 {V : Type*}
    {G : Digraph V} {hfin : ∀ w, (chi G w).Finite}
    {μ : V → ℂ} {hμ : ∀ w, μ w ≠ 0} {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f w, B f w = backwardShiftFun G hfin f w)
    {v : V} (hpar : (par G v).Nontrivial) (hchi : chiSet G (par G v) = {v}) :
    ¬ Dynamics.IsHypercyclic B := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hpar
  refine not_isHypercyclic_of_equal_coords hμ (fun f w ↦ f w) (WeightedC0.basisVec μ hμ)
    (fun _ _ _ ↦ rfl) WeightedC0.basisVec_self (fun h ↦ WeightedC0.basisVec_ne h)
    WeightedC0.norm_apply_le_div_norm hne fun n hn f ↦ ?_
  rw [pow_apply_eq_pred_of_par_chiSet_singleton (fun g w ↦ g w) hB hu₁ hchi.le hn f,
    pow_apply_eq_pred_of_par_chiSet_singleton (fun g w ↦ g w) hB hu₂ hchi.le hn f]

/-- Concrete three-diagonal vertex set
`{(0, 0), (0, 1)} ∪ {(i, i - 1), (i, i), (i, i + 1) | i ≥ 1}` (0-indexed form of
`{v_{1,1}, v_{1,2}} ∪ {v_{i,i-1}, v_{i,i}, v_{i,i+1} : i ≥ 2}`) from Section 6, Example 1. -/
def bottleneckVertexSet : Set (ℕ × ℕ) :=
  {p | p.1 + 1 = p.2 ∨ p.1 = p.2 ∨ (1 ≤ p.1 ∧ p.2 + 1 = p.1)}

lemma bottleneckVertexSet_def : bottleneckVertexSet =
    {p : ℕ × ℕ | p.1 + 1 = p.2 ∨ p.1 = p.2 ∨ (1 ≤ p.1 ∧ p.2 + 1 = p.1)} := by rfl

@[simp, grind =] lemma mem_bottleneckVertexSet_iff {p : ℕ × ℕ} :
    p ∈ bottleneckVertexSet ↔ p.1 + 1 = p.2 ∨ p.1 = p.2 ∨ (1 ≤ p.1 ∧ p.2 + 1 = p.1) := by rfl

/-- Concrete directed graph on `bottleneckVertexSet` with edges `(i, i - 1) → (i, i)`,
`(i - 1, i) → (i, i)` for `i ≥ 1`, and `(i, i) → (i + 1, i)`, `(i, i) → (i, i + 1)` (`i ≥ 0`).
-/
def bottleneckDigraph : Digraph bottleneckVertexSet where
  Adj u w :=
    (1 ≤ w.1.1 ∧ w.1.1 = w.1.2 ∧
      ((u.1.1 = w.1.1 ∧ u.1.2 + 1 = w.1.1) ∨ (u.1.1 + 1 = w.1.1 ∧ u.1.2 = w.1.1))) ∨
    (u.1.1 = u.1.2 ∧
      ((w.1.1 = u.1.1 + 1 ∧ w.1.2 = u.1.1) ∨ (w.1.1 = u.1.1 ∧ w.1.2 = u.1.1 + 1)))

@[simp] lemma bottleneckDigraph_adj (u w : bottleneckVertexSet) :
    bottleneckDigraph.Adj u w ↔
      (1 ≤ w.1.1 ∧ w.1.1 = w.1.2 ∧
        ((u.1.1 = w.1.1 ∧ u.1.2 + 1 = w.1.1) ∨ (u.1.1 + 1 = w.1.1 ∧ u.1.2 = w.1.1))) ∨
      (u.1.1 = u.1.2 ∧
        ((w.1.1 = u.1.1 + 1 ∧ w.1.2 = u.1.1) ∨ (w.1.1 = u.1.1 ∧ w.1.2 = u.1.1 + 1))) := by rfl

/-- Every vertex in `bottleneckDigraph` has finite out-degree (at most 2). -/
theorem chi_finite_bottleneckDigraph (v : bottleneckVertexSet) :
    (chi bottleneckDigraph v).Finite := by
  refine (((Finset.range (v.1.1 + 2)) ×ˢ (Finset.range (v.1.2 + 2))).finite_toSet.subset
    fun u hu ↦ ?_).of_finite_image Subtype.val_injective.injOn
  obtain ⟨⟨⟨a, b⟩, hwb⟩, hw, rfl⟩ := hu
  have hadj := (bottleneckDigraph_adj v ⟨(a, b), hwb⟩).mp (mem_chi_iff.mp hw)
  dsimp only at hadj ⊢
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  rcases hadj with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega

private lemma bottleneck_par_chiSet_one_one :
    let v : bottleneckVertexSet :=
      ⟨(1, 1), mem_bottleneckVertexSet_iff.mpr (Or.inr (Or.inl rfl))⟩
    (par bottleneckDigraph v).Nontrivial ∧
      chiSet bottleneckDigraph (par bottleneckDigraph v) = {v} := by
  let v : bottleneckVertexSet := ⟨(1, 1), mem_bottleneckVertexSet_iff.mpr (Or.inr (Or.inl rfl))⟩
  let u₁ : bottleneckVertexSet :=
    ⟨(1, 0), mem_bottleneckVertexSet_iff.mpr (Or.inr (Or.inr ⟨le_rfl, rfl⟩))⟩
  let u₂ : bottleneckVertexSet := ⟨(0, 1), mem_bottleneckVertexSet_iff.mpr (Or.inl rfl)⟩
  have hu₁ : u₁ ∈ par bottleneckDigraph v :=
    (mem_par_iff.mpr ((bottleneckDigraph_adj u₁ v).mpr (Or.inl ⟨le_rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)))
  have hu₂ : u₂ ∈ par bottleneckDigraph v :=
    (mem_par_iff.mpr ((bottleneckDigraph_adj u₂ v).mpr (Or.inl ⟨le_rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)))
  refine ⟨⟨u₁, hu₁, u₂, hu₂, fun h ↦ by
    have := congrArg (fun x : bottleneckVertexSet ↦ x.1.1) h; dsimp only [u₁, u₂] at this; omega⟩,
    Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)⟩
  · obtain ⟨u, hu, hadj⟩ := mem_chiSet_iff.mp hw
    have huv := (bottleneckDigraph_adj u v).mp (mem_par_iff.mp hu)
    have huw := (bottleneckDigraph_adj u w).mp hadj
    dsimp only [v] at huv
    have hw_eq : w.1.1 = 1 ∧ w.1.2 = 1 := by
      rcases huv with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
        rcases huw with ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _⟩ <;> omega
    exact Set.mem_singleton_iff.mpr (Subtype.ext (Prod.ext hw_eq.1 hw_eq.2))
  · rw [Set.mem_singleton_iff.mp hw]
    exact mem_chiSet_iff.mpr ⟨u₁, hu₁, mem_par_iff.mp hu₁⟩

/-- No bounded backward shift on `WeightedLp` over `bottleneckDigraph` is hypercyclic. -/
theorem bottleneck_not_isHypercyclic_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ w, (chi bottleneckDigraph w).Finite}
    {μ : bottleneckVertexSet → ℂ} {hμ : ∀ w, μ w ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f w, B f w = backwardShiftFun bottleneckDigraph hfin f w) :
    ¬ Dynamics.IsHypercyclic B :=
  not_isHypercyclic_of_nontrivial_par_chiSet_singleton_lp hB
    bottleneck_par_chiSet_one_one.1 bottleneck_par_chiSet_one_one.2

/-- No bounded backward shift on `WeightedC0` over `bottleneckDigraph` is hypercyclic. -/
theorem bottleneck_not_isHypercyclic_c0
    {hfin : ∀ w, (chi bottleneckDigraph w).Finite}
    {μ : bottleneckVertexSet → ℂ} {hμ : ∀ w, μ w ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f w, B f w = backwardShiftFun bottleneckDigraph hfin f w) :
    ¬ Dynamics.IsHypercyclic B :=
  not_isHypercyclic_of_nontrivial_par_chiSet_singleton_c0 hB
    bottleneck_par_chiSet_one_one.1 bottleneck_par_chiSet_one_one.2

private noncomputable def bnOpt (d : ℕ × ℕ) (v : bottleneckVertexSet) :
    Option bottleneckVertexSet := by
  classical
  exact if h : (v.1.1 + d.1, v.1.2 + d.2) ∈ bottleneckVertexSet then
    if bottleneckDigraph.Adj v ⟨(v.1.1 + d.1, v.1.2 + d.2), h⟩ then
      some ⟨(v.1.1 + d.1, v.1.2 + d.2), h⟩ else none
  else none

private def optEval (φ : bottleneckVertexSet → Option bottleneckVertexSet)
    (f : bottleneckVertexSet → ℂ) (v : bottleneckVertexSet) : ℂ :=
  match φ v with | some w => f w | none => 0

private lemma bnOpt_eq_some_iff (d : ℕ × ℕ) (v w : bottleneckVertexSet) :
    bnOpt d v = some w ↔ w.1 = (v.1.1 + d.1, v.1.2 + d.2) ∧ bottleneckDigraph.Adj v w := by
  classical
  dsimp only [bnOpt]; split_ifs with hmem hadj
  · exact ⟨fun h ↦ by obtain rfl := Option.some.inj h; exact ⟨rfl, hadj⟩,
      fun ⟨hw, _⟩ ↦ congrArg some (Subtype.ext hw.symm)⟩
  · refine ⟨by rintro ⟨⟩, fun ⟨hw, ha⟩ ↦ absurd ?_ hadj⟩
    exact (Subtype.ext hw.symm :
      (⟨(v.1.1 + d.1, v.1.2 + d.2), hmem⟩ : bottleneckVertexSet) = w) ▸ ha
  · exact ⟨by rintro ⟨⟩, fun ⟨hw, _⟩ ↦ absurd (hw ▸ w.2) hmem⟩

private lemma bnOpt_inj (d : ℕ × ℕ) ⦃v₁ v₂ w : bottleneckVertexSet⦄
    (h₁ : bnOpt d v₁ = some w) (h₂ : bnOpt d v₂ = some w) : v₁ = v₂ := by
  rw [bnOpt_eq_some_iff] at h₁ h₂
  have p1 := congrArg Prod.fst (h₁.1.symm.trans h₂.1)
  have p2 := congrArg Prod.snd (h₁.1.symm.trans h₂.1)
  dsimp only at p1 p2; exact Subtype.ext (Prod.ext (by omega) (by omega))

private lemma backwardShiftFun_bottleneckDigraph_eq (f : bottleneckVertexSet → ℂ)
    (v : bottleneckVertexSet) :
    backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f v =
      optEval (bnOpt (0, 1)) f v + optEval (bnOpt (1, 0)) f v := by
  classical
  have hdisj : Disjoint (bnOpt (0, 1) v).toFinset (bnOpt (1, 0) v).toFinset := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    rw [Option.mem_toFinset, Option.mem_def, bnOpt_eq_some_iff] at hw1 hw2
    have h2 := congrArg Prod.snd (hw1.1.symm.trans hw2.1); dsimp only at h2; omega
  have hs : ∀ w : bottleneckVertexSet,
      w ∈ (bnOpt (0, 1) v).toFinset ∪ (bnOpt (1, 0) v).toFinset ↔ bottleneckDigraph.Adj v w :=
    fun w ↦ by
      simp only [Finset.mem_union, Option.mem_toFinset, Option.mem_def, bnOpt_eq_some_iff]
      refine ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h, fun hadj ↦ ?_⟩
      rcases (bottleneckDigraph_adj v w).mp hadj with
        ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩
      · exact Or.inl ⟨Prod.ext (by omega) (by omega), hadj⟩
      · exact Or.inr ⟨Prod.ext (by omega) (by omega), hadj⟩
      · exact Or.inr ⟨Prod.ext (by omega) (by omega), hadj⟩
      · exact Or.inl ⟨Prod.ext (by omega) (by omega), hadj⟩
  rw [backwardShiftFun_eq_sum_finset _ chi_finite_bottleneckDigraph f hs, Finset.sum_union hdisj]
  cases h1 : bnOpt (0, 1) v <;> cases h2 : bnOpt (1, 0) v <;> simp [optEval, h1, h2]

private lemma sum_optEval_sq_le {φ : bottleneckVertexSet → Option bottleneckVertexSet}
    (hinj : ∀ ⦃v₁ v₂ w⦄, φ v₁ = some w → φ v₂ = some w → v₁ = v₂)
    (f : WeightedLp (fun _ : bottleneckVertexSet ↦ (1 : ℂ)) (fun _ ↦ one_ne_zero) 2)
    (s : Finset bottleneckVertexSet) :
    ∑ v ∈ s, ‖optEval φ f v‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
  classical
  let s' := s.filter fun v ↦ (φ v).isSome
  let uOf : bottleneckVertexSet → bottleneckVertexSet := fun v ↦ (φ v).getD v
  have hs' : ∀ v ∈ s', φ v = some (uOf v) := fun v hv ↦ by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2; simp [uOf, hw]
  have hsub : ∑ v ∈ s, ‖optEval φ f v‖ ^ (2 : ℝ) = ∑ v ∈ s', ‖f (uOf v)‖ ^ (2 : ℝ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun v ↦ (φ v).isSome) s)]
    · exact Finset.sum_congr rfl fun v hv ↦ by simp [optEval, hs' v hv]
    · intro v hvs hvnot; cases hEq : φ v with
      | none => simp [optEval, hEq]
      | some w => exact absurd (Finset.mem_filter.mpr ⟨hvs, by simp [hEq]⟩) hvnot
  have hinjOn : Set.InjOn uOf (s' : Set bottleneckVertexSet) := fun v₁ hv₁ v₂ hv₂ heq ↦
    hinj (hs' v₁ hv₁) (heq ▸ hs' v₂ hv₂)
  rw [hsub, ← Finset.sum_image (f := fun w ↦ ‖f w‖ ^ (2 : ℝ)) hinjOn, ← norm_toUnweightedLp f]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  simpa only [toUnweightedLp_apply, one_mul, h2] using
    lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (toUnweightedLp f) (s'.image uOf)

private lemma tendsto_optEval_cofinite {φ : bottleneckVertexSet → Option bottleneckVertexSet}
    (hinj : ∀ ⦃v₁ v₂ w⦄, φ v₁ = some w → φ v₂ = some w → v₁ = v₂)
    (f : WeightedC0 (fun _ : bottleneckVertexSet ↦ (1 : ℂ)) (fun _ ↦ one_ne_zero)) :
    Filter.Tendsto (fun v ↦ optEval φ f v) Filter.cofinite (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_cofinite.mpr ?_
  have hF : {w : bottleneckVertexSet | ¬ dist ((1 : ℂ) * f w) 0 < ε}.Finite :=
    Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp f.tendsto_mul ε hε)
  let uOf : bottleneckVertexSet → bottleneckVertexSet := fun v ↦ (φ v).getD v
  have hS : ∀ v ∈ {v | ¬ dist (optEval φ f v) 0 < ε}, φ v = some (uOf v) := fun v hv ↦ by
    cases hEq : φ v with
    | none => simp only [Set.mem_ofPred_eq, optEval, hEq, dist_self] at hv; exact (hv hε).elim
    | some w => simp [uOf, hEq]
  refine hF.of_injOn (f := uOf) (fun v hv ↦ ?_) fun v₁ hv₁ v₂ hv₂ heq ↦
    hinj (hS v₁ hv₁) (heq ▸ hS v₂ hv₂)
  have hw := hS v hv; simp only [Set.mem_ofPred_eq, one_mul] at hv ⊢; rwa [optEval, hw] at hv

/-- Non-vacuity witness for `bottleneck_not_isHypercyclic_lp` at `μ = 1`, `p = 2`. -/
theorem bottleneck_exists_backwardShift_not_isHypercyclic_lp :
    ∃ (μ : bottleneckVertexSet → ℂ) (hμ : ∀ w, μ w ≠ 0)
      (B : WeightedLp μ hμ 2 →L[ℂ] WeightedLp μ hμ 2),
      (∀ f w, B f w = backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f w) ∧
        ¬ Dynamics.IsHypercyclic B := by
  let μ : bottleneckVertexSet → ℂ := fun _ ↦ 1
  let hμ : ∀ w, μ w ≠ 0 := fun _ ↦ one_ne_zero
  have hsum : ∀ (f : WeightedLp μ hμ 2) (s : Finset bottleneckVertexSet),
      ∑ v ∈ s, ‖μ v * backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f v‖ ^
        (2 : ℝ≥0∞).toReal ≤ (2 * ‖f‖) ^ (2 : ℝ≥0∞).toReal := fun f s ↦ by
    rw [show (2 : ℝ≥0∞).toReal = 2 by simp]
    calc ∑ v ∈ s, ‖μ v * backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f v‖ ^
          (2 : ℝ)
        ≤ ∑ v ∈ s, 2 * (‖optEval (bnOpt (0, 1)) f v‖ ^ (2 : ℝ) +
            ‖optEval (bnOpt (1, 0)) f v‖ ^ (2 : ℝ)) := Finset.sum_le_sum fun v _ ↦ by
          dsimp only [μ]; rw [backwardShiftFun_bottleneckDigraph_eq, one_mul]
          simp only [Real.rpow_two]
          have htri := norm_add_le (optEval (bnOpt (0, 1)) f v) (optEval (bnOpt (1, 0)) f v)
          nlinarith [sq_nonneg (‖optEval (bnOpt (0, 1)) f v‖ - ‖optEval (bnOpt (1, 0)) f v‖),
            norm_nonneg (optEval (bnOpt (0, 1)) f v + optEval (bnOpt (1, 0)) f v)]
      _ = 2 * (∑ v ∈ s, ‖optEval (bnOpt (0, 1)) f v‖ ^ (2 : ℝ) +
            ∑ v ∈ s, ‖optEval (bnOpt (1, 0)) f v‖ ^ (2 : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (‖f‖ ^ (2 : ℝ) + ‖f‖ ^ (2 : ℝ)) := by
          gcongr <;> exact sum_optEval_sq_le (bnOpt_inj _) f s
      _ = (2 * ‖f‖) ^ (2 : ℝ) := by simp only [Real.rpow_two]; ring
  let B := mkBackwardShiftCLMLpOfSum (by norm_num) bottleneckDigraph
    chi_finite_bottleneckDigraph μ hμ 2 (by norm_num) hsum
  exact ⟨μ, hμ, B, mkBackwardShiftCLMLpOfSum_apply (by norm_num) _ _ _ _ _ _ _,
    bottleneck_not_isHypercyclic_lp (mkBackwardShiftCLMLpOfSum_apply (by norm_num) _ _ _ _ _ _ _)⟩

/-- Non-vacuity witness for `bottleneck_not_isHypercyclic_c0` at `μ = 1`. -/
theorem bottleneck_exists_backwardShift_not_isHypercyclic_c0 :
    ∃ (μ : bottleneckVertexSet → ℂ) (hμ : ∀ w, μ w ≠ 0)
      (B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ),
      (∀ f w, B f w = backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f w) ∧
        ¬ Dynamics.IsHypercyclic B := by
  let μ : bottleneckVertexSet → ℂ := fun _ ↦ 1
  let hμ : ∀ w, μ w ≠ 0 := fun _ ↦ one_ne_zero
  have htend : ∀ f : WeightedC0 μ hμ, Filter.Tendsto (fun v ↦
      μ v * backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f v)
      Filter.cofinite (nhds 0) := fun f ↦ by
    have ht : Filter.Tendsto (fun v ↦ optEval (bnOpt (0, 1)) f v + optEval (bnOpt (1, 0)) f v)
        Filter.cofinite (nhds 0) := by
      simpa only [add_zero] using (tendsto_optEval_cofinite (bnOpt_inj (0, 1)) f).add
        (tendsto_optEval_cofinite (bnOpt_inj (1, 0)) f)
    refine ht.congr' (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [μ]; rw [backwardShiftFun_bottleneckDigraph_eq, one_mul]
  have hbd : ∀ (f : WeightedC0 μ hμ) (v : bottleneckVertexSet),
      ‖μ v * backwardShiftFun bottleneckDigraph chi_finite_bottleneckDigraph f v‖ ≤ 2 * ‖f‖ :=
    fun f v ↦ by
      dsimp only [μ]; rw [backwardShiftFun_bottleneckDigraph_eq, one_mul]
      have hle : ∀ d, ‖optEval (bnOpt d) f v‖ ≤ ‖f‖ := fun d ↦ by
        cases hEq : bnOpt d v with
        | none => simp [optEval, hEq, norm_nonneg]
        | some w => simpa [optEval, hEq, μ] using WeightedC0.norm_mul_apply_le_norm f w
      exact (norm_add_le _ _).trans (by linarith [hle (0, 1), hle (1, 0)])
  let B := mkBackwardShiftCLMC0 bottleneckDigraph chi_finite_bottleneckDigraph μ hμ htend 2 hbd
  exact ⟨μ, hμ, B, mkBackwardShiftCLMC0_apply _ _ _ _ _ _ _,
    bottleneck_not_isHypercyclic_c0 (mkBackwardShiftCLMC0_apply _ _ _ _ _ _ _)⟩

end BottleneckExample

/-! ### 2. Example 2: Rolewicz operator $\alpha B$ on $\mathbb{N}$ with cycle edge $1 \to 0$ -/

section CycleNatRolewicz

/-- Directed graph on `ℕ` (0-indexed form of `{v_j}_{j ≥ 1}`) with forward edges `i → i + 1` for
all `i : ℕ` and one cycle-creating edge `1 → 0` (`v_2 → v_1`). -/
def cycleNatDigraph : Digraph ℕ where
  Adj i j := j = i + 1 ∨ (i = 1 ∧ j = 0)

lemma cycleNatDigraph_def : cycleNatDigraph = ⟨fun i j ↦ j = i + 1 ∨ (i = 1 ∧ j = 0)⟩ := by rfl

@[simp, grind =] lemma cycleNatDigraph_adj (i j : ℕ) :
    cycleNatDigraph.Adj i j ↔ j = i + 1 ∨ (i = 1 ∧ j = 0) := by rfl

/-- Every vertex in `cycleNatDigraph` has finite out-degree (`{1}` at `0`, `{0, 2}` at `1`, and
`{i + 1}` for `i ≥ 2`). -/
theorem chi_finite_cycleNatDigraph (i : ℕ) : (chi cycleNatDigraph i).Finite := by
  refine ({0, i + 1} : Finset ℕ).finite_toSet.subset fun j hj ↦ ?_
  have hadj := (cycleNatDigraph_adj i j).mp (mem_chi_iff.mp hj)
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  rcases hadj with rfl | ⟨_, rfl⟩ <;> simp

/-- Pointwise formula for `backwardShiftFun` on `cycleNatDigraph`:
`(B f)(1) = f 0 + f 2`, and `(B f)(i) = f (i + 1)` for `i ≠ 1`. -/
theorem backwardShiftFun_cycleNatDigraph (hfin : ∀ i, (chi cycleNatDigraph i).Finite)
    (f : ℕ → ℂ) (i : ℕ) :
    backwardShiftFun cycleNatDigraph hfin f i = if i = 1 then f 0 + f 2 else f (i + 1) := by
  by_cases hi : i = 1
  · subst hi
    rw [backwardShiftFun_eq_sum_finset _ hfin f (s := {0, 2}) (fun j ↦ by
      simp [cycleNatDigraph_adj]; omega), Finset.sum_pair (by omega)]; simp
  · rw [backwardShiftFun_eq_sum_finset _ hfin f (s := {i + 1}) (fun j ↦ by
      simp [cycleNatDigraph_adj, hi]), Finset.sum_singleton]; simp [hi]

private lemma memℓp_leftShiftNat {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun i : ℕ ↦ f (i + 1)) p := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain ⟨C, hC⟩ := (lp.memℓp f).bddAbove
    exact memℓp_infty_iff.mpr ⟨C, fun _ ⟨i, hi⟩ ↦ hi ▸ hC ⟨i + 1, rfl⟩⟩
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    exact (memℓp_gen_iff hp_pos).mpr
      (((lp.memℓp f).summable hp_pos).comp_injective (add_left_injective 1))

/-- Membership in `Memℓp` of the pointwise backward shift on `cycleNatDigraph`. -/
lemma memℓp_cycleNatShift {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun i : ℕ ↦ if i = 1 then f 0 + f 2 else f (i + 1)) p := by
  have heq : (fun i ↦ if i = 1 then f 0 + f 2 else f (i + 1)) =
      Pi.single 1 (f 0) + (fun i ↦ f (i + 1)) :=
    funext fun i ↦ by by_cases hi : i = 1 <;> simp [hi]
  rw [heq]
  exact (lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℂ) p 1 (f 0))).add (memℓp_leftShiftNat f)

/-- Bounded unweighted backward shift `B` on `lp (fun _ : ℕ ↦ ℂ) p` (`1 ≤ p`) associated with
`cycleNatDigraph`. -/
noncomputable def cycleNatShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ if i = 1 then f 0 + f 2 else f (i + 1), memℓp_cycleNatShift f⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> ring)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring) }
    2 fun f ↦ by
      let S : lp (fun _ : ℕ ↦ ℂ) p := ⟨fun i ↦ f (i + 1), memℓp_leftShiftNat f⟩
      let e1 : lp (fun _ : ℕ ↦ ℂ) p := lp.single (E := fun _ : ℕ ↦ ℂ) p 1 (f 0)
      have hS_norm : ‖S‖ ≤ ‖f‖ := by
        rcases eq_or_ne p ⊤ with rfl | hp_top
        · exact lp.norm_le_of_forall_le (norm_nonneg f) fun i ↦
            lp.norm_apply_le_norm ENNReal.top_ne_zero f (i + 1)
        · have hp_pos : 0 < p.toReal :=
            ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
          refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg f) fun s ↦ ?_
          rw [(Finset.sum_image (f := fun j ↦ ‖f j‖ ^ p.toReal)
            fun _ _ _ _ h ↦ add_right_cancel h).symm]
          exact lp.sum_rpow_le_norm_rpow hp_pos f _
      have heq : (⟨fun i ↦ if i = 1 then f 0 + f 2 else f (i + 1), memℓp_cycleNatShift f⟩ :
          lp (fun _ : ℕ ↦ ℂ) p) = e1 + S := lp.ext (funext fun i ↦ by
        rw [lp.coeFn_add, Pi.add_apply]
        by_cases hi : i = 1 <;> simp [e1, S, lp.single_apply, hi])
      have hf0 : ‖e1‖ ≤ ‖f‖ := by
        dsimp only [e1]; rw [lp.norm_single (zero_lt_one.trans_le Fact.out)]
        exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' f 0
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [heq]; linarith [norm_add_le e1 S]

@[simp, grind =] lemma cycleNatShiftLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ) :
    cycleNatShiftLp p f i = if i = 1 then f 0 + f 2 else f (i + 1) := by
  simp [cycleNatShiftLp]

/-- `cycleNatShiftLp p` realizes `backwardShiftFun cycleNatDigraph`. -/
theorem cycleNatShiftLp_eq_backwardShiftFun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hfin : ∀ i, (chi cycleNatDigraph i).Finite) (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ) :
    cycleNatShiftLp p f i = backwardShiftFun cycleNatDigraph hfin f i := by
  rw [cycleNatShiftLp_apply, backwardShiftFun_cycleNatDigraph]

private lemma clm_pow_succ_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (n : ℕ) (x : X) : (T ^ (n + 1)) x = T ((T ^ n) x) := by
  rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply',
    ← Dynamics.clm_pow_apply_eq_iterate]

private lemma cycleNatShiftLp_pow_pair {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    (∀ (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ),
      ((cycleNatShiftLp p ^ (2 * n + 1)) f) i =
        if i = 0 then ∑ j ∈ Finset.range (n + 1), f (2 * j + 1)
        else if i = 1 then ∑ j ∈ Finset.range (n + 2), f (2 * j) else f (i + 2 * n + 1)) ∧
    (∀ (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ),
      ((cycleNatShiftLp p ^ (2 * n + 2)) f) i =
        if i = 0 then ∑ j ∈ Finset.range (n + 2), f (2 * j)
        else if i = 1 then ∑ j ∈ Finset.range (n + 2), f (2 * j + 1)
        else f (i + 2 * n + 2)) := by
  induction n with
  | zero =>
    refine ⟨fun f i ↦ ?_, fun f i ↦ ?_⟩
    · rw [pow_one, cycleNatShiftLp_apply]
      rcases i with _ | _ | i <;> simp [Finset.sum_range_succ]
    · rw [show (2 * 0 + 2 : ℕ) = 1 + 1 by omega, clm_pow_succ_apply, pow_one,
        cycleNatShiftLp_apply]
      rcases i with _ | _ | i <;> simp [Finset.sum_range_succ, add_assoc]
  | succ n ih =>
    have hodd : ∀ (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ),
        ((cycleNatShiftLp p ^ (2 * (n + 1) + 1)) f) i =
          if i = 0 then ∑ j ∈ Finset.range (n + 2), f (2 * j + 1)
          else if i = 1 then ∑ j ∈ Finset.range (n + 3), f (2 * j)
          else f (i + 2 * (n + 1) + 1) := fun f i ↦ by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, clm_pow_succ_apply,
        cycleNatShiftLp_apply]
      rcases i with _ | _ | i
      · simp [ih.2]
      · simp only [Nat.reduceAdd, zero_add, ↓reduceIte, ih.2, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, one_ne_zero]
        rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ _ (n + 2),
          show 2 * (n + 2) = 2 + 2 * n + 2 by omega]
      · simp only [Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          ih.2, and_self]
        rw [show i + 1 + 1 + 1 + 2 * n + 2 = i + 1 + 1 + 2 * (n + 1) + 1 by omega]
    refine ⟨hodd, fun f i ↦ ?_⟩
    rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, clm_pow_succ_apply,
      cycleNatShiftLp_apply]
    rcases i with _ | _ | i
    · simp [hodd]
    · simp only [Nat.reduceAdd, zero_add, ↓reduceIte, hodd, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, one_ne_zero]
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ _ (n + 2),
        show 2 * (n + 2) + 1 = 2 + 2 * (n + 1) + 1 by omega]
    · simp only [Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        hodd, and_self]
      rw [show i + 1 + 1 + 1 + 2 * (n + 1) + 1 = i + 1 + 1 + 2 * (n + 1) + 2 by omega]

/-- Odd-iterate parity formula (`B^{2n+1} f`) on `cycleNatDigraph` (0-indexed form of
`B^{2n-1} f` in Section 6, Example 2). -/
theorem cycleNatShiftLp_pow_odd_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ) :
    ((cycleNatShiftLp p ^ (2 * n + 1)) f) i =
      if i = 0 then ∑ j ∈ Finset.range (n + 1), f (2 * j + 1)
      else if i = 1 then ∑ j ∈ Finset.range (n + 2), f (2 * j)
      else f (i + 2 * n + 1) :=
  (cycleNatShiftLp_pow_pair n).1 f i

/-- Even-iterate parity formula (`B^{2n+2} f`) on `cycleNatDigraph` (0-indexed form of
`B^{2n} f` in Section 6, Example 2). -/
theorem cycleNatShiftLp_pow_even_succ_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (f : lp (fun _ : ℕ ↦ ℂ) p) (i : ℕ) :
    ((cycleNatShiftLp p ^ (2 * n + 2)) f) i =
      if i = 0 then ∑ j ∈ Finset.range (n + 2), f (2 * j)
      else if i = 1 then ∑ j ∈ Finset.range (n + 2), f (2 * j + 1)
      else f (i + 2 * n + 2) :=
  (cycleNatShiftLp_pow_pair n).2 f i

/-- The subspace `Y` of finitely supported sequences in `lp (fun _ : ℕ ↦ ℂ) p` whose even-indexed
and odd-indexed coordinate sums both vanish. -/
def evenOddZeroSumSubmodule (p : ℝ≥0∞) :
    Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) p) where
  carrier := {x | ∃ M : ℕ, (∀ k ≥ 2 * M, x k = 0) ∧
    (∑ j ∈ Finset.range M, x (2 * j) = 0) ∧ (∑ j ∈ Finset.range M, x (2 * j + 1) = 0)}
  zero_mem' := ⟨0, fun _ _ ↦ rfl, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨Mx, hx0, hxe, hxo⟩ ⟨My, hy0, hye, hyo⟩
    have ext0 (z : lp (fun _ : ℕ ↦ ℂ) p) {Mz N : ℕ} (hM : Mz ≤ N)
        (hz : ∀ k ≥ 2 * Mz, z k = 0) (b : ℕ) (hs : ∑ j ∈ Finset.range Mz, z (2 * j + b) = 0) :
        ∑ j ∈ Finset.range N, z (2 * j + b) = 0 := by
      rw [← Finset.sum_subset (Finset.range_mono hM)
        fun j _ hj ↦ hz (2 * j + b) (by rw [Finset.mem_range] at hj; omega), hs]
    refine ⟨max Mx My, fun k hk ↦ by simp [hx0 k (by omega), hy0 k (by omega)], ?_, ?_⟩
    · simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
      have hx' := ext0 x (le_max_left Mx My) hx0 0 (by simpa using hxe)
      have hy' := ext0 y (le_max_right Mx My) hy0 0 (by simpa using hye)
      simp only [add_zero] at hx' hy'; rw [hx', hy', add_zero]
    · simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
      rw [ext0 x (le_max_left Mx My) hx0 1 hxo, ext0 y (le_max_right Mx My) hy0 1 hyo, add_zero]
  smul_mem' := by
    rintro c x ⟨Mx, hx0, hxe, hxo⟩
    refine ⟨Mx, fun k hk ↦ by simp [hx0 k hk], ?_, ?_⟩
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxe, mul_zero]
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxo, mul_zero]

private lemma lp_coeFn_sum {ι : Type*} {p : ℝ≥0∞} (s : Finset ι)
    (g : ι → lp (fun _ : ℕ ↦ ℂ) p) (k : ℕ) : (∑ m ∈ s, g m) k = ∑ m ∈ s, g m k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma single_mem_closure_evenOddZeroSumSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (r : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) p r 1 ∈
      closure (evenOddZeroSumSubmodule p : Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
  have hp_gt1 : 1 < p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) p := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℂ) p k 1
  let approx : ℕ → lp (fun _ : ℕ ↦ ℂ) p := fun N ↦
    e r - ∑ m ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℂ)⁻¹) • e (r + 2 * (m + 1))
  have hmem : ∀ N : ℕ, approx N ∈ evenOddZeroSumSubmodule p := fun N ↦ by
    let M : ℕ := r + N + 3
    have hsup : ∀ k ≥ 2 * M, approx N k = 0 := fun k hk ↦ by
      simp only [approx, e, lp.coeFn_sub, Pi.sub_apply, lp_coeFn_sum, lp.coeFn_smul,
        Pi.smul_apply, lp.single_apply]
      rw [Pi.single_eq_of_ne (by dsimp only [M] at hk; omega), Finset.sum_eq_zero fun m hm ↦ by
        have := Finset.mem_range.mp hm
        rw [Pi.single_eq_of_ne (by dsimp only [M] at hk; omega), smul_zero], sub_zero]
    have hpar_sum : ∀ b : Fin 2, ∑ j ∈ Finset.range M, approx N (2 * j + b.1) = 0 := fun b ↦ by
      simp only [approx, lp.coeFn_sub, Pi.sub_apply, Finset.sum_sub_distrib]
      by_cases hpar : r % 2 = b.1
      · have h1 : ∑ j ∈ Finset.range M, e r (2 * j + b.1) = 1 := by
          rw [Finset.sum_eq_single (r / 2)]
          · simp [e, lp.single_apply, show 2 * (r / 2) + b.1 = r by omega]
          · intro j _ hj; simp [e, lp.single_apply, show 2 * j + b.1 ≠ r by omega]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by dsimp only [M]; omega)) hnot
        have h2 : ∑ j ∈ Finset.range M,
            (∑ m ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℂ)⁻¹) • e (r + 2 * (m + 1)))
              (2 * j + b.1) = 1 := by
          simp_rw [lp_coeFn_sum]; rw [Finset.sum_comm]
          have hinner : ∀ m ∈ Finset.range (N + 1),
              ∑ j ∈ Finset.range M, ((((N + 1 : ℕ) : ℂ)⁻¹) • e (r + 2 * (m + 1)))
                (2 * j + b.1) = ((N + 1 : ℕ) : ℂ)⁻¹ := fun m hm ↦ by
            have := Finset.mem_range.mp hm
            rw [Finset.sum_eq_single (r / 2 + m + 1)]
            · simp [e, lp.single_apply, show 2 * (r / 2 + m + 1) + b.1 = r + 2 * (m + 1) by omega]
            · intro j _ hj; simp [e, lp.single_apply, show 2 * j + b.1 ≠ r + 2 * (m + 1) by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by dsimp only [M]; omega)) hnot
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))]
        rw [h1, h2, sub_self]
      · have hb := b.2
        have hz1 : ∑ j ∈ Finset.range M, e r (2 * j + b.1) = 0 := Finset.sum_eq_zero fun j _ ↦ by
          simp [e, lp.single_apply, show 2 * j + b.1 ≠ r by omega]
        have hz2 : ∑ j ∈ Finset.range M, (∑ m ∈ Finset.range (N + 1),
            (((N + 1 : ℕ) : ℂ)⁻¹) • e (r + 2 * (m + 1))) (2 * j + b.1) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [lp_coeFn_sum]; exact Finset.sum_eq_zero fun m _ ↦ by
              simp [e, lp.single_apply, show 2 * j + b.1 ≠ r + 2 * (m + 1) by omega]
        rw [hz1, hz2, sub_self]
    exact ⟨M, hsup, by simpa using hpar_sum ⟨0, by omega⟩, by simpa using hpar_sum ⟨1, by omega⟩⟩
  have htend : Filter.Tendsto approx Filter.atTop (nhds (e r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖approx N - e r‖ = ((N + 1 : ℕ) : ℝ) ^ (1 / p.toReal - 1) := fun N ↦ by
      let c : ℂ := ((N + 1 : ℕ) : ℂ)⁻¹
      have hsub : approx N - e r = -∑ m ∈ Finset.range (N + 1),
          lp.single (E := fun _ : ℕ ↦ ℂ) p (r + 2 * (m + 1)) c := by
        dsimp only [approx, e]; rw [sub_sub_cancel_left, neg_inj]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
      let s : Finset ℕ := (Finset.range (N + 1)).image fun m ↦ r + 2 * (m + 1)
      have hinj : Set.InjOn (fun m : ℕ ↦ r + 2 * (m + 1)) (Finset.range (N + 1)) :=
        fun _ _ _ _ h ↦ by dsimp only at h; omega
      have hrp := lp.norm_sum_single hp_pos (E := fun _ : ℕ ↦ ℂ) (fun _ ↦ c) s
      have hrhs : ∑ _k ∈ s, ‖c‖ ^ p.toReal = ((N + 1 : ℕ) : ℝ) ^ (1 - p.toReal) := by
        rw [Finset.sum_const, Finset.card_image_of_injOn hinj, Finset.card_range, nsmul_eq_mul,
          show ‖c‖ = ((N + 1 : ℕ) : ℝ)⁻¹ from by
            dsimp only [c]; rw [norm_inv, Complex.norm_natCast],
          Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _),
          ← Real.rpow_one_add' (by positivity) (by linarith), ← sub_eq_add_neg]
      rw [hsub, norm_neg, ← Finset.sum_image
        (f := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℂ) p k c) hinj]
      have hnorm_eq :
          (‖∑ k ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) p k c‖ ^ p.toReal) ^ (1 / p.toReal) =
          (((N + 1 : ℕ) : ℝ) ^ (1 - p.toReal)) ^ (1 / p.toReal) := by rw [hrp, hrhs]
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (Nat.cast_nonneg _)] at hnorm_eq
      exact hnorm_eq.trans (by congr 1; field_simp [hp_pos.ne'])
    simp_rw [hnorm]
    have hlt : 1 / p.toReal < 1 := (div_lt_one hp_pos).mpr hp_gt1
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / p.toReal - 1))).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).congr
        fun N ↦ by simp [neg_sub]
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- `evenOddZeroSumSubmodule p` is dense in unweighted $\ell^p(\mathbb{N})$ for $1 < p < \infty$.
-/
theorem dense_evenOddZeroSumSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Dense (evenOddZeroSumSubmodule p : Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
  intro f
  let C := (evenOddZeroSumSubmodule p).topologicalClosure
  change f ∈ (C : Set (lp (fun _ : ℕ ↦ ℂ) p))
  rw [← (evenOddZeroSumSubmodule p).isClosed_topologicalClosure.closure_eq]
  refine mem_closure_of_tendsto (lp.hasSum_single hp_top f) (Filter.Eventually.of_forall fun s ↦
    C.sum_mem fun r _ ↦ ?_)
  rw [show lp.single (E := fun _ : ℕ ↦ ℂ) p r (f r) = f r • lp.single (E := fun _ : ℕ ↦ ℂ) p r 1
    from by rw [← lp.single_smul, smul_eq_mul, mul_one]]
  exact C.smul_mem (f r) (by
    change lp.single (E := fun _ : ℕ ↦ ℂ) p r 1 ∈ (C : Set (lp (fun _ : ℕ ↦ ℂ) p))
    rw [Submodule.topologicalClosure_coe]
    exact single_mem_closure_evenOddZeroSumSubmodule hp1 hp_top r)

private lemma cycleNatShiftLp_eventually_zero_on_evenOdd {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : lp (fun _ : ℕ ↦ ℂ) p} (hx : x ∈ evenOddZeroSumSubmodule p) :
    ∀ᶠ n : ℕ in Filter.atTop, ((cycleNatShiftLp p ^ n) x) = 0 := by
  obtain ⟨M, hsup, hxe, hxo⟩ := hx
  refine Filter.eventually_atTop.mpr ⟨2 * M + 1, fun n hn ↦ lp.ext (funext fun i ↦ ?_)⟩
  let k : ℕ := (n - 1) / 2
  have hzero (b m : ℕ) (hm : M ≤ m) (hs : ∑ j ∈ Finset.range M, x (2 * j + b) = 0) :
      ∑ j ∈ Finset.range m, x (2 * j + b) = 0 := by
    rw [← Finset.sum_subset (Finset.range_mono hm)
      fun j _ hj ↦ hsup (2 * j + b) (by rw [Finset.mem_range] at hj; omega), hs]
  rcases show n - 1 = 2 * k ∨ n - 1 = 2 * k + 1 by dsimp only [k]; omega with hk | hk
  · rw [show n = 2 * k + 1 by omega, cycleNatShiftLp_pow_odd_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs
    · exact hzero 1 (k + 1) (by omega) hxo
    · exact hzero 0 (k + 2) (by omega) (by simpa using hxe)
    · exact hsup (i + 2 * k + 1) (by omega)
  · rw [show n = 2 * k + 2 by omega, cycleNatShiftLp_pow_even_succ_apply, lp.coeFn_zero,
      Pi.zero_apply]
    split_ifs
    · exact hzero 0 (k + 2) (by omega) (by simpa using hxe)
    · exact hzero 1 (k + 2) (by omega) hxo
    · exact hsup (i + 2 * k + 2) (by omega)

private def rightShiftByNatFun (n : ℕ) (x : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j < n then 0 else x (j - n)

private lemma sum_rightShiftByNatFun_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) p) (s : Finset ℕ) :
    ∑ j ∈ s, ‖rightShiftByNatFun n x j‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  let s' := s.filter (fun j ↦ n ≤ j)
  have hsub : ∑ j ∈ s, ‖rightShiftByNatFun n x j‖ ^ p.toReal =
      ∑ j ∈ s', ‖x (j - n)‖ ^ p.toReal := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ n ≤ j) s)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnj : ¬ j < n := by rw [Finset.mem_filter] at hj; omega
      simp [rightShiftByNatFun, hnj]
    · intro j hj hnot
      have hlt : j < n := by by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hj, by omega⟩)
      simp [rightShiftByNatFun, hlt, Real.zero_rpow hp_pos.ne']
  have hinj : Set.InjOn (fun j : ℕ ↦ j - n) s' := fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, s'] at ha hb; dsimp only at hab; omega
  rw [hsub, ← Finset.sum_image (f := fun k ↦ ‖x k‖ ^ p.toReal) hinj]
  exact lp.sum_rpow_le_norm_rpow hp_pos x _

private lemma memℓp_rightShiftByNat {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (rightShiftByNatFun n x) p := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain ⟨C, hC⟩ := (lp.memℓp x).bddAbove
    refine memℓp_infty_iff.mpr ⟨max C 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    change ‖rightShiftByNatFun n x j‖ ≤ max C 0
    dsimp only [rightShiftByNatFun]; split_ifs
    · simp
    · exact (hC ⟨j - n, rfl⟩).trans (le_max_left _ _)
  · exact memℓp_gen' (sum_rightShiftByNatFun_rpow_le hp_top n x)

private noncomputable def rightShiftByNatLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) : lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨rightShiftByNatFun n x, memℓp_rightShiftByNat n x⟩

private lemma norm_rightShiftByNatLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖rightShiftByNatLp n x‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (norm_nonneg x) fun j ↦ ?_
    change ‖rightShiftByNatFun n x j‖ ≤ ‖x‖; dsimp only [rightShiftByNatFun]; split_ifs
    · rw [norm_zero]; exact norm_nonneg x
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (j - n)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg x) fun s ↦
      sum_rightShiftByNatFun_rpow_le hp_top n x s

private lemma cycleNatShiftLp_pow_rightShiftByNatLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    (cycleNatShiftLp p ^ n) (rightShiftByNatLp n x) = x := by
  refine lp.ext (funext fun i ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [rightShiftByNatLp, rightShiftByNatFun]
  · let k : ℕ := (n - 1) / 2
    rcases show n - 1 = 2 * k ∨ n - 1 = 2 * k + 1 by dsimp only [k]; omega with hk | hk
    · rw [show n = 2 * k + 1 by omega, cycleNatShiftLp_pow_odd_apply]
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, rightShiftByNatLp, rightShiftByNatFun]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
          simp [show 2 * j + 1 < 2 * k + 1 by rw [Finset.mem_range] at hj; omega]]; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp only [one_ne_zero, ↓reduceIte, rightShiftByNatLp, rightShiftByNatFun]
          rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
            simp [show 2 * j < 2 * k + 1 by rw [Finset.mem_range] at hj; omega]]
          simp [show ¬ 2 * (k + 1) < 2 * k + 1 by omega,
            show 2 * (k + 1) - (2 * k + 1) = 1 by omega]
        · simp [hi0, hi1, rightShiftByNatLp, rightShiftByNatFun,
            show ¬ i + 2 * k + 1 < 2 * k + 1 by omega,
            show i + 2 * k + 1 - (2 * k + 1) = i by omega]
    · rw [show n = 2 * k + 2 by omega, cycleNatShiftLp_pow_even_succ_apply]
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, rightShiftByNatLp, rightShiftByNatFun]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
          simp [show 2 * j < 2 * k + 2 by rw [Finset.mem_range] at hj; omega]]
        simp [show ¬ 2 * (k + 1) < 2 * k + 2 by omega,
          show 2 * (k + 1) - (2 * k + 2) = 0 by omega]
      · by_cases hi1 : i = 1
        · subst hi1; simp only [one_ne_zero, ↓reduceIte, rightShiftByNatLp, rightShiftByNatFun]
          rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
            simp [show 2 * j + 1 < 2 * k + 2 by rw [Finset.mem_range] at hj; omega]]
          simp [show ¬ 2 * (k + 1) + 1 < 2 * k + 2 by omega,
            show 2 * (k + 1) + 1 - (2 * k + 2) = 1 by omega]
        · simp [hi0, hi1, rightShiftByNatLp, rightShiftByNatFun,
            show ¬ i + 2 * k + 2 < 2 * k + 2 by omega,
            show i + 2 * k + 2 - (2 * k + 2) = i by omega]

private lemma smul_clm_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (α : ℂ) (T : X →L[ℂ] X) (n : ℕ) (x : X) : ((α • T) ^ n) x = α ^ n • ((T ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [clm_pow_succ_apply, smul_apply, ih, map_smul, smul_smul,
      ← pow_succ', ← clm_pow_succ_apply]

/-- **Rolewicz operator on $\mathbb{N}$ with cycle edge $1 \to 0$ (Section 6, Example 2)**:
for $1 < p < \infty$ and $\alpha \in \mathbb{C}$ with $|\alpha| > 1$, the scaled backward shift
$\alpha \cdot B$ (`α • cycleNatShiftLp p`) is topologically mixing on unweighted
$\ell^p(\mathbb{N})$. -/
theorem cycleNatRolewicz_isTopologicallyMixing {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {α : ℂ} (hα : 1 < ‖α‖) :
    Dynamics.IsTopologicallyMixing ⇑(α • cycleNatShiftLp p) := by
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hα)
  have hinv_lt : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hα
  refine Dynamics.isTopologicallyMixing_clm_of_dense_tendsto_zero (T := α • cycleNatShiftLp p)
    (D₁ := (evenOddZeroSumSubmodule p : Set (lp (fun _ : ℕ ↦ ℂ) p)))
    (D₂ := Set.univ) (dense_evenOddZeroSumSubmodule hp1 hp_top) dense_univ
    (S := fun n y ↦ (α⁻¹ ^ n) • rightShiftByNatLp n y) ?_ ?_ ?_
  · exact fun x hx ↦ tendsto_const_nhds.congr'
      ((cycleNatShiftLp_eventually_zero_on_evenOdd hx).mono fun n hn ↦ by
        dsimp only; rw [smul_clm_pow, hn, smul_zero])
  · intro y _
    have hbd_lim : Filter.Tendsto (fun n : ℕ ↦ ‖α⁻¹ ^ n‖ * ‖y‖) Filter.atTop (nhds 0) := by
      simpa only [norm_zero, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv_lt).norm).mul_const ‖y‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd_lim
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    dsimp only; rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_rightShiftByNatLp_le n y) (norm_nonneg _)
  · intro y _
    refine tendsto_const_nhds.congr fun n ↦ Eq.symm (by
      rw [smul_clm_pow, map_smul, cycleNatShiftLp_pow_rightShiftByNatLp, smul_smul, ← mul_pow,
        mul_inv_cancel₀ hα_ne, one_pow, one_smul])

/-- Corollary of `cycleNatRolewicz_isTopologicallyMixing`: $\alpha \cdot B$ is hypercyclic on
unweighted $\ell^p(\mathbb{N})$ for $1 < p < \infty$ and $|\alpha| > 1$. -/
theorem cycleNatRolewicz_isHypercyclic {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) {α : ℂ} (hα : 1 < ‖α‖) :
    Dynamics.IsHypercyclic (α • cycleNatShiftLp p) :=
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) p) := lp.separableSpace hp_top
  (cycleNatRolewicz_isTopologicallyMixing hp1 hp_top hα).isTopologicallyTransitive.isHypercyclic

/-- Non-vacuity witness for `cycleNatRolewicz_isTopologicallyMixing` at `p = 2` and `α = 2`. -/
theorem cycleNatRolewicz_two_isTopologicallyMixing :
    Dynamics.IsTopologicallyMixing ⇑((2 : ℂ) • cycleNatShiftLp 2) :=
  cycleNatRolewicz_isTopologicallyMixing (p := 2) (by norm_num) (by norm_num) (by norm_num)

end CycleNatRolewicz

/-! ### 3. Remark: Operators on a Banach space with a Schauder basis as weighted shifts -/

section SchauderBasisRemark

open PaperLib.SchauderBasis

/-- Matrix support digraph on `ℕ` associated with `T : X →L[ℂ] X` and a `SchauderBasis ℂ X`:
there is a directed edge `i → n` iff the `(i, n)` matrix entry `b.coord i (T (b n))` is
nonzero. -/
def schauderMatrixDigraph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) : Digraph ℕ where
  Adj i n := b.coord i (T (b n)) ≠ 0

@[simp, grind =] lemma schauderMatrixDigraph_adj {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (i n : ℕ) :
    (schauderMatrixDigraph b T).Adj i n ↔ b.coord i (T (b n)) ≠ 0 := by rfl

/-- Edge weight `a_i^n = b.coord i (T (b n))` on `(i, n)` for `T` with respect to `b`. -/
def schauderEdgeWeight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (i n : ℕ) : ℂ :=
  b.coord i (T (b n))

@[simp, grind =] lemma schauderEdgeWeight_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (i n : ℕ) :
    schauderEdgeWeight b T i n = b.coord i (T (b n)) := by rfl

/-- Conditional expansion of the `i`-th coordinate of `T x`:
`b.coord i (T x) = ∑_{n=0}^∞ a_i^n * b.coord n x` along `SummationFilter.conditional ℕ`. -/
theorem schauderCoord_map_hasSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (x : X) (i : ℕ) :
    HasSum (fun n : ℕ ↦ schauderEdgeWeight b T i n * b.coord n x)
      (b.coord i (T x)) (SummationFilter.conditional ℕ) :=
  (((b.expansion x).mapL T).mapL (b.coord i)).congr_fun fun n ↦ by
    simp only [map_smul, smul_eq_mul, schauderEdgeWeight_apply, mul_comm]

/-- Weighted backward shift operator on the canonical coordinate space `b.CoordSeqSpace` induced by
`T : X →L[ℂ] X` via `b.coordSeqLinearIsometryEquiv`. -/
noncomputable def schauderWeightedShiftCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) :
    CoordSeqSpace b →L[ℂ] CoordSeqSpace b :=
  (coordSeqLinearIsometryEquiv b).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp
      (coordSeqLinearIsometryEquiv b).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp, grind =] lemma schauderWeightedShiftCLM_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (c : CoordSeqSpace b) (i : ℕ) :
    schauderWeightedShiftCLM b T c i = b.coord i (T c.toVec) := by
  change ((coordSeqLinearIsometryEquiv b (T ((coordSeqLinearIsometryEquiv b).symm c)) :
    CoordSeqSpace b) : ℕ → ℂ) i = b.coord i (T c.toVec)
  rw [coe_coordSeqLinearIsometryEquiv_apply,
    coordSeqLinearIsometryEquiv_symm_apply, coordToSeqLM_apply]

/-- Every coordinate `(schauderWeightedShiftCLM b T c) i` is the conditionally convergent weighted
backward shift sum `∑_{n : i → n} a_i^n c_n` over outgoing edges of
`schauderMatrixDigraph b T`. -/
theorem schauderWeightedShiftCLM_apply_hasSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (c : CoordSeqSpace b) (i : ℕ) :
    HasSum
      (fun n : ℕ ↦ by
        classical
        exact if (schauderMatrixDigraph b T).Adj i n then schauderEdgeWeight b T i n * c n else 0)
      (schauderWeightedShiftCLM b T c i) (SummationFilter.conditional ℕ) := by
  rw [schauderWeightedShiftCLM_apply]
  refine (schauderCoord_map_hasSum b T c.toVec i).congr_fun fun n ↦ ?_
  classical
  rw [CoordSeqSpace.coord_toVec, schauderMatrixDigraph_adj]
  by_cases hadj : b.coord i (T (b n)) = 0 <;> simp [hadj]

/-- Exact isometric conjugacy `b.coordSeqLinearIsometryEquiv ∘ T = (schauderWeightedShiftCLM b T)
∘ b.coordSeqLinearIsometryEquiv` realizing `T` as a weighted backward shift on
`b.CoordSeqSpace`. -/
theorem schauderCoordSeq_conj_weightedShift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : SchauderBasis ℂ X) (T : X →L[ℂ] X) (x : X) :
    coordSeqLinearIsometryEquiv b (T x) =
      schauderWeightedShiftCLM b T (coordSeqLinearIsometryEquiv b x) := by
  ext i
  rw [schauderWeightedShiftCLM_apply, ← coordSeqLinearIsometryEquiv_symm_apply,
    LinearIsometryEquiv.symm_apply_apply, coe_coordSeqLinearIsometryEquiv_apply,
    coordToSeqLM_apply]

end SchauderBasisRemark

end Papers.arxiv_2312_13934
