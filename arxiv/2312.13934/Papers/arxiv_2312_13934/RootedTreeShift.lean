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

public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2312_13934.SubdigraphInheritance

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Monotone.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Rooted Directed Tree Backward Shift Hypercyclicity Characterization

This module formalizes the recalled Grosse-Erdmann–Papathanasiou characterization of hypercyclic
and weakly mixing backward shifts on rooted directed trees over $\ell^p(V, \mu)$
($1 < p < \infty$, $1/p + 1/q = 1$) from Section 1 (`\cite[Theorem 4.3]{grpap}`) of
`arXiv:2312.13934v2`, proved under standard Lean axioms:

1. **Rooted directed trees and iterate structure**: `IsRootedDirectedTree G root` (empty parent
   set at `root`, unique parent off `root`, reachability from `root`) automatically yields
   `Countable V` when out-neighborhoods are finite, disjoint `n`-th child generations `Chi^n(v)`,
   and explicit finite-sum iterate formula `(B^n f)(v) = \sum_{u \in \mathrm{Chi}^n(v)} f(u)`.
2. **Characterization (`\cite[Theorem 4.3]{grpap}`)**: for a bounded backward shift `B` on
   `WeightedLp μ hμ p` (`1 < p < ∞`, conjugate `q`), hypercyclicity of `B`, topological weak
   mixing of `B`, and existence of a strictly increasing positive sequence `(n_k)` with
   `\sum_{u \in \mathrm{Chi}^{n_k}(v)} |\mu_u|^{-q} \to \infty` for every `v : V` are all
   equivalent.
3. **Non-vacuity concrete witness**: the infinite binary tree `binaryTreeDigraph` on `ℕ` with
   unweighted `μ = 1` on $\ell^2(\mathbb{N})$ yields a bounded hypercyclic and weakly mixing
   backward shift.

## Main declarations

- **Tree structure and iterates**: `IsRootedDirectedTree`, `isRootedDirectedTree_iff`,
  `chiPow_finite`, `countable_of_isRootedDirectedTree`, `chiPow_succ_left`, `chiPow_inj_right`,
  `disjoint_chiPow_of_ne`, `rootedTree_iterate_apply`, `rootedTree_pow_apply_lp`,
  `rootedTree_pow_basisVec_of_mem_chiPow`, `rootedTree_pow_basisVec_eq_zero`.
- **Main characterization (`\cite[Theorem 4.3]{grpap}`)**:
  `rootedTree_isHypercyclic_iff_isTopologicallyWeaklyMixing_and_tendsto`.
- **Concrete binary-tree witness**: `binaryTreeDigraph`, `chi_finite_binaryTreeDigraph`,
  `isRootedDirectedTree_binaryTreeDigraph`, `binaryTree_exists_hypercyclic_weaklyMixing_shift_lp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Section 1,
Theorem `\cite[Theorem 4.3]{grpap}`):
`rootedTree_isHypercyclic_iff_isTopologicallyWeaklyMixing_and_tendsto`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Rooted directed trees and explicit backward-shift iterates -/

section TreeMechanics

/-- A directed graph `G` on `V` is a rooted directed tree with root `root : V` if `root` has no
incoming edges, every vertex `v ≠ root` has a unique parent, and every vertex is reachable from
`root` in finitely many forward steps. -/
structure IsRootedDirectedTree {V : Type*} (G : Digraph V) (root : V) : Prop where
  /-- The root has empty parent neighborhood (`in-degree 0`). -/
  par_root_empty : ∀ u : V, ¬ G.Adj u root
  /-- Every non-root vertex has a unique parent. -/
  existsUnique_parent : ∀ v : V, v ≠ root → ∃! u : V, G.Adj u v
  /-- Every vertex is reachable from `root` along a finite directed path. -/
  reachable_from_root : ∀ v : V, ∃ n : ℕ, v ∈ chiPow G n root

lemma isRootedDirectedTree_iff {V : Type*} (G : Digraph V) (root : V) :
    IsRootedDirectedTree G root ↔
      (∀ u : V, ¬ G.Adj u root) ∧ (∀ v : V, v ≠ root → ∃! u : V, G.Adj u v) ∧
        (∀ v : V, ∃ n : ℕ, v ∈ chiPow G n root) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every generation `chiPow G n v` is finite when every vertex has finite out-neighborhood. -/
theorem chiPow_finite {V : Type*} (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (n : ℕ)
    (v : V) : (chiPow G n v).Finite := by
  induction n with
  | zero => simp [Set.finite_singleton]
  | succ n ih => rw [chiPow_succ, chiSet_def]; exact ih.biUnion fun w _ ↦ hfin w

/-- A locally out-finite rooted directed tree has a countable vertex set. -/
theorem countable_of_isRootedDirectedTree {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) (hfin : ∀ v, (chi G v).Finite) : Countable V := by
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, chiPow G n root := by
    ext v; simp [htree.reachable_from_root v]
  exact Set.countable_univ_iff.mp
    (huniv ▸ Set.countable_iUnion fun n ↦ (chiPow_finite G hfin n root).countable)

/-- First-step decomposition of `chiPow`: `Chi^{n+1}(v) = ⋃_{w ∈ Chi(v)} Chi^n(w)`. -/
lemma chiPow_succ_left {V : Type*} (G : Digraph V) (n : ℕ) (v : V) :
    chiPow G (n + 1) v = ⋃ w ∈ chi G v, chiPow G n w := by
  induction n with
  | zero => ext u; simp [chiPow_succ, mem_chiSet_iff]
  | succ n ih =>
    ext u
    rw [chiPow_succ, mem_chiSet_iff, ih]
    simp only [Set.mem_iUnion, exists_prop, chiPow_succ, mem_chiSet_iff]
    exact ⟨fun ⟨z, ⟨w, hw, hzw⟩, hadj⟩ ↦ ⟨w, hw, z, hzw, hadj⟩,
      fun ⟨w, hw, z, hzw, hadj⟩ ↦ ⟨z, ⟨w, hw, hzw⟩, hadj⟩⟩

/-- In a rooted directed tree, each `u ∈ chiPow G n v` uniquely determines its `n`-step ancestor
`v`. -/
theorem chiPow_inj_right {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) :
    ∀ {n : ℕ} {u v₁ v₂ : V}, u ∈ chiPow G n v₁ → u ∈ chiPow G n v₂ → v₁ = v₂
  | 0, _, _, _, h₁, h₂ => by
    simp only [chiPow_zero, Set.mem_singleton_iff] at h₁ h₂; exact h₁.symm.trans h₂
  | n + 1, u, _, _, h₁, h₂ => by
    obtain ⟨w₁, hw₁, hadj₁⟩ := mem_chiPow_succ_iff.mp h₁
    obtain ⟨w₂, hw₂, hadj₂⟩ := mem_chiPow_succ_iff.mp h₂
    have hu_ne : u ≠ root := fun h ↦ htree.par_root_empty w₁ (h ▸ hadj₁)
    obtain ⟨_, _, huniq⟩ := htree.existsUnique_parent u hu_ne
    have hw : w₁ = w₂ := (huniq w₁ hadj₁).trans (huniq w₂ hadj₂).symm
    exact chiPow_inj_right htree hw₁ (hw ▸ hw₂)

/-- Distinct vertices at the same generation have disjoint `n`-th child sets. -/
theorem disjoint_chiPow_of_ne {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) (n : ℕ) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (chiPow G n v₁) (chiPow G n v₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (chiPow_inj_right htree h₁ h₂)

private lemma mem_chiPow_add_of_mem {V : Type*} (G : Digraph V) {m n : ℕ} {v w u : V}
    (hw : w ∈ chiPow G m v) (hu : u ∈ chiPow G n w) : u ∈ chiPow G (m + n) v := by
  induction n generalizing u with
  | zero => simp only [chiPow_zero, Set.mem_singleton_iff] at hu; simpa [hu] using hw
  | succ n ih =>
    obtain ⟨z, hz, hadj⟩ := mem_chiPow_succ_iff.mp hu
    exact mem_chiPow_succ_iff.mpr ⟨z, ih hz, hadj⟩

private lemma chiPow_root_unique {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) :
    ∀ {m n : ℕ} {u : V}, u ∈ chiPow G m root → u ∈ chiPow G n root → m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, hm, hn => by
    simp only [chiPow_zero, Set.mem_singleton_iff] at hm; subst hm
    obtain ⟨w, _, hadj⟩ := mem_chiPow_succ_iff.mp hn
    exact (htree.par_root_empty w hadj).elim
  | _ + 1, 0, _, hm, hn => by
    simp only [chiPow_zero, Set.mem_singleton_iff] at hn; subst hn
    obtain ⟨w, _, hadj⟩ := mem_chiPow_succ_iff.mp hm
    exact (htree.par_root_empty w hadj).elim
  | m + 1, n + 1, u, hm, hn => by
    obtain ⟨w₁, hw₁, hadj₁⟩ := mem_chiPow_succ_iff.mp hm
    obtain ⟨w₂, hw₂, hadj₂⟩ := mem_chiPow_succ_iff.mp hn
    have hu_ne : u ≠ root := fun h ↦ htree.par_root_empty w₁ (h ▸ hadj₁)
    obtain ⟨_, _, huniq⟩ := htree.existsUnique_parent u hu_ne
    have hw : w₁ = w₂ := (huniq w₁ hadj₁).trans (huniq w₂ hadj₂).symm
    exact congrArg Nat.succ (chiPow_root_unique htree hw₁ (hw ▸ hw₂))

private lemma not_mem_chiPow_of_gt_root_depth {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) {w v : V} {d n : ℕ}
    (hw : w ∈ chiPow G d root) (hdn : d < n) : w ∉ chiPow G n v := by
  intro hw'
  obtain ⟨k, hk⟩ := htree.reachable_from_root v
  have hdn_eq := chiPow_root_unique htree hw (mem_chiPow_add_of_mem G hk hw')
  omega

/-- Pointwise iterate formula for `backwardShiftFun` on a rooted directed tree:
`(B^n f)(v) = \sum_{u \in \mathrm{Chi}^n(v)} f(u)`. -/
theorem rootedTree_iterate_apply {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) (hfin : ∀ v, (chi G v).Finite)
    (n : ℕ) (f : V → ℂ) (v : V) :
    ((fun g ↦ backwardShiftFun G hfin g)^[n] f) v =
      ∑ u ∈ (chiPow_finite G hfin n v).toFinset, f u := by
  classical
  induction n generalizing v with
  | zero =>
    have h0 : (chiPow_finite G hfin 0 v).toFinset = {v} := by ext u; simp
    rw [Function.iterate_zero_apply, h0, Finset.sum_singleton]
  | succ n ih =>
    rw [Function.iterate_succ_apply', backwardShiftFun_def]
    have hsum_eq :
        ∑ w ∈ (hfin v).toFinset, ((fun g ↦ backwardShiftFun G hfin g)^[n] f) w =
          ∑ w ∈ (hfin v).toFinset, ∑ u ∈ (chiPow_finite G hfin n w).toFinset, f u :=
      Finset.sum_congr rfl fun w _ ↦ ih w
    rw [hsum_eq, ← Finset.sum_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, mem_chi_iff]
      rw [chiPow_succ_left]
      simp only [Set.mem_iUnion, mem_chi_iff, exists_prop]
    · intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hne (chiPow_inj_right htree ((chiPow_finite G hfin n w₁).mem_toFinset.mp hu₁)
          ((chiPow_finite G hfin n w₂).mem_toFinset.mp hu₂))

/-- Explicit iterate formula on `WeightedLp` for a bounded backward shift `B` on a rooted
directed tree. -/
theorem rootedTree_pow_apply_lp {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) {hfin : ∀ v, (chi G v).Finite}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (v : V) :
    (B ^ n) f v = ∑ u ∈ (chiPow_finite G hfin n v).toFinset, f u := by
  have hsem : Function.Semiconj (fun g : WeightedLp μ hμ p ↦ (g : V → ℂ)) (⇑B)
      (fun g ↦ backwardShiftFun G hfin g) := fun g ↦ funext fun w ↦ hB g w
  rw [Dynamics.clm_pow_apply_eq_iterate]
  exact (congrFun ((hsem.iterate_right n).eq f) v).trans
    (rootedTree_iterate_apply htree hfin n f v)

/-- Action of `B^n` on a basis vector `e_u` at an `n`-th generation descendant `u ∈ Chi^n(v)`:
`(B^n) e_u = e_v`. -/
theorem rootedTree_pow_basisVec_of_mem_chiPow {V : Type*} [DecidableEq V] {G : Digraph V}
    {root : V} (htree : IsRootedDirectedTree G root) {hfin : ∀ v, (chi G v).Finite}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    {n : ℕ} {v u : V} (hu : u ∈ chiPow G n v) :
    (B ^ n) (weightedLpBasisVec μ hμ p u) = weightedLpBasisVec μ hμ p v := by
  classical
  refine SequenceSpace.WeightedLp.ext fun v' ↦ ?_
  rw [rootedTree_pow_apply_lp htree hB n (weightedLpBasisVec μ hμ p u) v']
  by_cases hv' : v' = v
  · subst hv'
    rw [weightedLpBasisVec_self, Finset.sum_eq_single u]
    · exact weightedLpBasisVec_self u
    · intro w _ hwu; exact weightedLpBasisVec_ne hwu
    · intro hnot; exact absurd ((chiPow_finite G hfin n v').mem_toFinset.mpr hu) hnot
  · rw [weightedLpBasisVec_ne hv']
    exact Finset.sum_eq_zero fun w hw ↦ by
      by_cases hwu : w = u
      · subst hwu
        exact absurd (chiPow_inj_right htree ((chiPow_finite G hfin n v').mem_toFinset.mp hw) hu)
          hv'
      · exact weightedLpBasisVec_ne hwu

/-- Every basis vector `e_w` at depth `d` from the root is annihilated by `B^n` for `n > d`. -/
theorem rootedTree_pow_basisVec_eq_zero {V : Type*} [DecidableEq V] {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) {hfin : ∀ v, (chi G v).Finite}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    {w : V} {d n : ℕ} (hw : w ∈ chiPow G d root) (hdn : d < n) :
    (B ^ n) (weightedLpBasisVec μ hμ p w) = 0 := by
  classical
  refine SequenceSpace.WeightedLp.ext fun v ↦ ?_
  rw [rootedTree_pow_apply_lp htree hB n (weightedLpBasisVec μ hμ p w) v,
    SequenceSpace.WeightedLp.coe_zero, Pi.zero_apply]
  exact Finset.sum_eq_zero fun u hu ↦ by
    refine weightedLpBasisVec_ne fun hwu ↦ ?_
    subst hwu
    exact not_mem_chiPow_of_gt_root_depth htree hw hdn
      ((chiPow_finite G hfin n v).mem_toFinset.mp hu)

end TreeMechanics

/-! ### 2. Grosse-Erdmann–Papathanasiou characterization (`\cite[Theorem 4.3]{grpap}`) -/

section RootedTreeCharacterization

private lemma tendsto_finset_sum' {ι X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [ContinuousAdd X] (s : Finset ι) {f : ι → ℕ → X} {a : ι → X}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rootedTree_pow_apply_le_norm_mul_rpow {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) {hfin : ∀ v, (chi G v).Finite}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hpq : Real.HolderConjugate p.toReal q)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    (n : ℕ) (f : WeightedLp μ hμ p) (v : V) :
    ‖(B ^ n) f v‖ ≤
      ‖f‖ * (∑ u ∈ (chiPow_finite G hfin n v).toFinset, ‖μ u‖ ^ (-q)) ^ (1 / q) := by
  classical
  have hp_pos : 0 < p.toReal := hpq.pos
  let S : Finset V := (chiPow_finite G hfin n v).toFinset
  let a : V → ℝ := fun u ↦ ‖μ u * f u‖
  let b : V → ℝ := fun u ↦ ‖μ u‖⁻¹
  have hterm_eq : ∑ u ∈ S, ‖f u‖ = ∑ u ∈ S, a u * b u := Finset.sum_congr rfl fun u _ ↦ by
    have hmu0 : ‖μ u‖ ≠ 0 := norm_ne_zero_iff.mpr (hμ u)
    dsimp only [a, b]
    rw [norm_mul, mul_comm ‖μ u‖ ‖f u‖, mul_assoc, mul_inv_cancel₀ hmu0, mul_one]
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) (f := a) (g := b) hpq
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
  have ha_le : (∑ u ∈ S, a u ^ p.toReal) ^ (1 / p.toReal) ≤ ‖f‖ := by
    have hsum_le : ∑ u ∈ S, a u ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
      rw [← norm_toUnweightedLp f]
      simpa only [a, toUnweightedLp_apply] using
        lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp f) S
    calc (∑ u ∈ S, a u ^ p.toReal) ^ (1 / p.toReal)
        ≤ (‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
      _ = ‖f‖ := by
          rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hb_eq : ∑ u ∈ S, b u ^ q = ∑ u ∈ S, ‖μ u‖ ^ (-q) :=
    Finset.sum_congr rfl fun u _ ↦ (Real.rpow_neg_eq_inv_rpow ‖μ u‖ q).symm
  rw [rootedTree_pow_apply_lp htree hB n f v]
  calc ‖∑ u ∈ S, f u‖
      ≤ ∑ u ∈ S, ‖f u‖ := norm_sum_le _ _
    _ = ∑ u ∈ S, a u * b u := hterm_eq
    _ ≤ (∑ u ∈ S, a u ^ p.toReal) ^ (1 / p.toReal) * (∑ u ∈ S, b u ^ q) ^ (1 / q) := hhold
    _ ≤ ‖f‖ * (∑ u ∈ S, ‖μ u‖ ^ (-q)) ^ (1 / q) := by
        rw [hb_eq]
        exact mul_le_mul_of_nonneg_right ha_le
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)

private lemma rootedTree_isHypercyclic_imp_tendsto {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) (hfin : ∀ v, (chi G v).Finite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hpq : Real.HolderConjugate p.toReal q)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v) (hB_hyp : Dynamics.IsHypercyclic B) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ v : V,
      Filter.Tendsto (fun k : ℕ ↦ ∑ u ∈ (chiPow_finite G hfin (n k) v).toFinset, ‖μ u‖ ^ (-q))
        Filter.atTop Filter.atTop := by
  classical
  have hq_pos : 0 < q := hpq.symm.pos
  have : Nontrivial (WeightedLp μ hμ p) := ⟨⟨weightedLpBasisVec μ hμ p root, 0, fun heq ↦ by
    have h := congrArg (fun g : WeightedLp μ hμ p ↦ g root) heq
    rw [weightedLpBasisVec_self, SequenceSpace.WeightedLp.coe_zero, Pi.zero_apply] at h
    exact one_ne_zero h⟩⟩
  let F : ℕ → Finset V := fun K ↦
    (Finset.range (K + 1)).biUnion fun j ↦ (chiPow_finite G hfin j root).toFinset
  have hroot_mem : ∀ K : ℕ, root ∈ F K := fun K ↦ Finset.mem_biUnion.mpr
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K),
      (chiPow_finite G hfin 0 root).mem_toFinset.mpr (by simp)⟩
  have hclaim : ∀ K N : ℕ, ∃ n > N, ∀ v ∈ F K,
      ((K + 1 : ℕ) : ℝ) < ∑ u ∈ (chiPow_finite G hfin n v).toFinset, ‖μ u‖ ^ (-q) := by
    intro K N
    have hF_ne : (F K).Nonempty := ⟨root, hroot_mem K⟩
    let mMin : ℝ := (F K).inf' hF_ne fun v ↦ ‖μ v‖
    have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff hF_ne).mpr fun v _ ↦ norm_pos_iff.mpr (hμ v)
    let ε : ℝ := min (1 / (4 * (((K + 1 : ℕ) : ℝ) ^ (1 / q)))) (1 / 4)
    have hε_pos : 0 < ε := by positivity
    let tgt : WeightedLp μ hμ p := ∑ v ∈ F K, weightedLpBasisVec μ hμ p v
    obtain ⟨n, hn_gt, f, hfU, hfV⟩ := exists_large_iterate_mem_of_isHypercyclic hB_hyp
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε_pos⟩
      Metric.isOpen_ball ⟨tgt, Metric.mem_ball_self (mul_pos hε_pos hmMin_pos)⟩ N
    rw [Metric.mem_ball, dist_zero_right] at hfU
    rw [Metric.mem_ball, dist_eq_norm] at hfV
    refine ⟨n, hn_gt, fun v hvF ↦ ?_⟩
    have htgt_v : tgt v = 1 := by
      rw [SequenceSpace.WeightedLp.coe_sum, Finset.sum_apply, Finset.sum_eq_single v]
      · exact weightedLpBasisVec_self v
      · intro w _ hwv; exact weightedLpBasisVec_ne hwv.symm
      · intro hnot; exact absurd hvF hnot
    have hmMin_le : mMin ≤ ‖μ v‖ := Finset.inf'_le _ hvF
    have hbn_diff : ‖(B ^ n) f v - 1‖ < ε := by
      have h1 := weightedLp_norm_apply_le_div_norm ((B ^ n) f - tgt) v
      have hlt : ‖(B ^ n) f - tgt‖ / ‖μ v‖ < ε :=
        (div_lt_iff₀ (norm_pos_iff.mpr (hμ v))).mpr
          (hfV.trans_le (mul_le_mul_of_nonneg_left hmMin_le hε_pos.le))
      simpa only [SequenceSpace.WeightedLp.coe_sub, Pi.sub_apply, htgt_v] using h1.trans_lt hlt
    have hε_half : ε ≤ 1 / 4 := min_le_right _ _
    have htri := norm_sub_norm_le (1 : ℂ) ((B ^ n) f v)
    rw [norm_one, norm_sub_rev] at htri
    have hbn_ge : (1 / 2 : ℝ) < ‖(B ^ n) f v‖ := by linarith
    have hhold := rootedTree_pow_apply_le_norm_mul_rpow htree hpq hB n f v
    let S : ℝ := ∑ u ∈ (chiPow_finite G hfin n v).toFinset, ‖μ u‖ ^ (-q)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS_rpow_gt : ((K + 1 : ℕ) : ℝ) ^ (1 / q) < S ^ (1 / q) := by
      have hf_lt : ‖f‖ < 1 / (4 * (((K + 1 : ℕ) : ℝ) ^ (1 / q))) := hfU.trans_le (min_le_left _ _)
      have h1 : (1 / 2 : ℝ) < ‖f‖ * S ^ (1 / q) := lt_of_lt_of_le hbn_ge hhold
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
  have hseq_bd : ∀ k : ℕ, ∀ v ∈ F (k + 1),
      ((k + 2 : ℕ) : ℝ) < ∑ u ∈ (chiPow_finite G hfin (seq (k + 1)) v).toFinset, ‖μ u‖ ^ (-q) :=
    fun k ↦ (Classical.choose_spec (hclaim (k + 1) (seq k))).2
  refine ⟨seq, hseq_mono, hseq_pos, fun v ↦ Filter.tendsto_atTop_atTop.mpr fun B₀ ↦ ?_⟩
  obtain ⟨d, hd⟩ := htree.reachable_from_root v
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt B₀
  refine ⟨max K₀ d + 1, fun k hk ↦ ?_⟩
  rcases k with _ | k
  · omega
  · have hvF : v ∈ F (k + 1) := Finset.mem_biUnion.mpr
      ⟨d, Finset.mem_range.mpr (by omega), (chiPow_finite G hfin d root).mem_toFinset.mpr hd⟩
    have hlt := hseq_bd k v hvF
    have hK_le : B₀ ≤ ((k + 2 : ℕ) : ℝ) :=
      hK₀.le.trans (by exact_mod_cast (by omega : K₀ ≤ k + 2))
    exact hK_le.trans hlt.le

private lemma rootedTree_tendsto_imp_weaklyMixing {V : Type*} {G : Digraph V} {root : V}
    (htree : IsRootedDirectedTree G root) (hfin : ∀ v, (chi G v).Finite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hpq : Real.HolderConjugate p.toReal q)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v)
    (hn : ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ v : V,
      Filter.Tendsto (fun k : ℕ ↦ ∑ u ∈ (chiPow_finite G hfin (n k) v).toFinset, ‖μ u‖ ^ (-q))
        Filter.atTop Filter.atTop) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  classical
  have hp_pos : 0 < p.toReal := hpq.pos
  have hp_gt1 : 1 < p.toReal := hpq.lt
  have hp_top : p ≠ ⊤ := by rintro rfl; norm_num at hp_gt1
  have : Countable V := countable_of_isRootedDirectedTree htree hfin
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp_top
  obtain ⟨n, hn_mono, _, hW⟩ := hn
  let S : ℕ → V → Finset V := fun k v ↦ (chiPow_finite G hfin (n k) v).toFinset
  let W : ℕ → V → ℝ := fun k v ↦ ∑ u ∈ S k v, ‖μ u‖ ^ (-q)
  let rVec : ℕ → V → WeightedLp μ hμ p := fun k v ↦
    if W k v = 0 then 0
    else (W k v : ℂ)⁻¹ • ∑ u ∈ S k v, ((‖μ u‖ ^ (-q) : ℝ) : ℂ) • weightedLpBasisVec μ hμ p u
  let D : Set (WeightedLp μ hμ p) := Submodule.span ℂ (Set.range (weightedLpBasisVec μ hμ p))
  have hr_norm : ∀ v : V, Filter.Tendsto (fun k ↦ rVec k v) Filter.atTop (nhds 0) := fun v ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let c : ℝ := (p.toReal - 1) / p.toReal
    have hc_pos : 0 < c := div_pos (sub_pos.mpr hp_gt1) hp_pos
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (W k v) ^ (-c)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hc_pos).comp (hW v)
    refine hlim.congr' (((hW v).eventually (Filter.eventually_ge_atTop 1)).mono fun k hk1 ↦ ?_)
    have hW_pos : 0 < W k v := lt_of_lt_of_le zero_lt_one hk1
    have hW_ne : W k v ≠ 0 := hW_pos.ne'
    have hrp : ‖rVec k v‖ ^ p.toReal = (W k v) ^ (1 - p.toReal) := by
      dsimp only [rVec]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hW_ne, norm_smul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hW_pos.le, ← Real.rpow_neg_eq_inv_rpow (W k v) p.toReal,
        norm_sum_weightedLpBasisVec_rpow hp_top]
      have hsum_W : ∑ u ∈ S k v, ‖μ u * ((‖μ u‖ ^ (-q) : ℝ) : ℂ)‖ ^ p.toReal = W k v := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmu_pos : 0 < ‖μ u‖ := norm_pos_iff.mpr (hμ u)
        have hexp : (1 - q) * p.toReal = -q := by
          calc (1 - q) * p.toReal = p.toReal - p.toReal * q := by ring
            _ = -q := by rw [hpq.mul_eq_add]; ring
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hmu_pos.le _)]
        calc (‖μ u‖ * ‖μ u‖ ^ (-q)) ^ p.toReal
            = (‖μ u‖ ^ (1 : ℝ) * ‖μ u‖ ^ (-q)) ^ p.toReal := by rw [Real.rpow_one]
          _ = (‖μ u‖ ^ (1 - q)) ^ p.toReal := by
              rw [← Real.rpow_add hmu_pos, ← sub_eq_add_neg]
          _ = ‖μ u‖ ^ ((1 - q) * p.toReal) := by rw [← Real.rpow_mul hmu_pos.le]
          _ = ‖μ u‖ ^ (-q) := by rw [hexp]
      rw [hsum_W]
      conv_lhs => rhs; rw [← Real.rpow_one (W k v)]
      rw [← Real.rpow_add hW_pos, neg_add_eq_sub]
    calc (W k v) ^ (-c)
        = ((W k v) ^ (1 - p.toReal)) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul hW_pos.le]; congr 1; dsimp only [c]; ring
      _ = (‖rVec k v‖ ^ p.toReal) ^ (1 / p.toReal) := by rw [hrp]
      _ = ‖rVec k v‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hr_inv : ∀ v : V,
      Filter.Tendsto (fun k ↦ (B ^ (n k)) (rVec k v)) Filter.atTop
        (nhds (weightedLpBasisVec μ hμ p v)) := fun v ↦
    tendsto_const_nhds.congr'
      (((hW v).eventually (Filter.eventually_ge_atTop 1)).mono fun k hk1 ↦ Eq.symm (by
        have hW_ne : W k v ≠ 0 := (lt_of_lt_of_le zero_lt_one hk1).ne'
        dsimp only [rVec]
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hW_ne, map_smul, map_sum]
        have hterm : ∑ u ∈ S k v, (B ^ (n k))
              (((‖μ u‖ ^ (-q) : ℝ) : ℂ) • weightedLpBasisVec μ hμ p u) =
            (W k v : ℂ) • weightedLpBasisVec μ hμ p v := by
          have hcongr : ∑ u ∈ S k v, (B ^ (n k))
                (((‖μ u‖ ^ (-q) : ℝ) : ℂ) • weightedLpBasisVec μ hμ p u) =
              ∑ u ∈ S k v, ((‖μ u‖ ^ (-q) : ℝ) : ℂ) • weightedLpBasisVec μ hμ p v :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [map_smul, rootedTree_pow_basisVec_of_mem_chiPow htree hB
                ((chiPow_finite G hfin (n k) v).mem_toFinset.mp hu)]
          rw [hcongr, ← Finset.sum_smul, ← Complex.ofReal_sum]
        rw [hterm, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hW_ne), one_smul]))
  have hD_fin : ∀ y ∈ D, {v : V | y v ≠ 0}.Finite := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact (Set.finite_singleton w).subset fun v hv ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hv ⊢
        by_contra hne; exact hv (weightedLpBasisVec_ne hne)
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      exact (hx₁.union hx₂).subset fun v hv ↦ by
        simp only [Set.mem_ofPred_eq, SequenceSpace.WeightedLp.coe_add, Pi.add_apply,
          Set.mem_union] at hv ⊢
        by_contra hnot; push Not at hnot; exact hv (by simp [hnot.1, hnot.2])
    | smul c x _ hx =>
      exact hx.subset fun v hv ↦ by
        simp only [Set.mem_ofPred_eq, SequenceSpace.WeightedLp.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_ne_zero_iff] at hv ⊢
        exact hv.2
  have hy_eq : ∀ (y : WeightedLp μ hμ p) (hy : {v : V | y v ≠ 0}.Finite),
      y = ∑ v ∈ hy.toFinset, y v • weightedLpBasisVec μ hμ p v := fun y hy ↦
    SequenceSpace.WeightedLp.ext fun w ↦ by
      rw [SequenceSpace.WeightedLp.coe_sum, Finset.sum_apply]
      by_cases hw : y w = 0
      · rw [hw]; symm; refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvw : v ≠ w := fun heq ↦ by
          have : w ∈ {v : V | y v ≠ 0} := hy.mem_toFinset.mp (heq ▸ hv)
          exact this hw
        rw [SequenceSpace.WeightedLp.coe_smul, Pi.smul_apply, weightedLpBasisVec_ne hvw.symm,
          smul_zero]
      · have hw_mem : w ∈ hy.toFinset := hy.mem_toFinset.mpr hw
        symm; rw [Finset.sum_eq_single w]
        · rw [SequenceSpace.WeightedLp.coe_smul, Pi.smul_apply, weightedLpBasisVec_self,
            smul_eq_mul, mul_one]
        · intro v _ hvw
          rw [SequenceSpace.WeightedLp.coe_smul, Pi.smul_apply, weightedLpBasisVec_ne hvw.symm,
            smul_zero]
        · intro hnot; exact absurd hw_mem hnot
  have hD_nilp : ∀ x ∈ D, ∃ N : ℕ, ∀ m ≥ N, (B ^ m) x = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz; obtain ⟨d, hd⟩ := htree.reachable_from_root w
      exact ⟨d + 1, fun m hm ↦ rootedTree_pow_basisVec_eq_zero htree hB hd (by omega)⟩
    | zero => exact ⟨0, fun _ _ ↦ by simp⟩
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      obtain ⟨N₁, hN₁⟩ := hx₁; obtain ⟨N₂, hN₂⟩ := hx₂
      exact ⟨max N₁ N₂, fun m hm ↦ by
        rw [map_add, hN₁ m ((le_max_left _ _).trans hm), hN₂ m ((le_max_right _ _).trans hm),
          add_zero]⟩
    | smul c x _ hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun m hm ↦ by rw [map_smul, hN m hm, smul_zero]⟩
  let R : ℕ → WeightedLp μ hμ p → WeightedLp μ hμ p := fun k y ↦
    if h : {v : V | y v ≠ 0}.Finite then ∑ v ∈ h.toFinset, y v • rVec k v else 0
  refine (isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mp
    (isHypercyclic_prodMap_of_dense_tendsto_zero (dense_span_weightedLpBasisVec hp_top)
      (dense_span_weightedLpBasisVec hp_top) (n := n) (S := R) ?_ ?_ ?_)
  · intro x hx
    obtain ⟨N, hN⟩ := hD_nilp x hx
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨N, fun k hk ↦ (hN (n k) (hk.trans (hn_mono.id_le k))).symm⟩)
  · intro y hy
    have hfin_y := hD_fin y hy
    have hR : ∀ k, R k y = ∑ v ∈ hfin_y.toFinset, y v • rVec k v := fun k ↦ dite_eq_left hfin_y
    simp_rw [hR]
    have hlim : Filter.Tendsto (fun k ↦ ∑ v ∈ hfin_y.toFinset, y v • rVec k v) Filter.atTop
        (nhds (∑ _v ∈ hfin_y.toFinset, (0 : WeightedLp μ hμ p))) :=
      tendsto_finset_sum' hfin_y.toFinset fun v _ ↦ by
        simpa only [smul_zero] using (hr_norm v).const_smul (y v)
    rw [Finset.sum_const, nsmul_zero] at hlim; exact hlim
  · intro y hy
    have hfin_y := hD_fin y hy
    have hR : ∀ k, (B ^ (n k)) (R k y) = ∑ v ∈ hfin_y.toFinset, y v • (B ^ (n k)) (rVec k v) :=
      fun k ↦ by dsimp only [R]; rw [dite_eq_left hfin_y, map_sum]; simp_rw [map_smul]
    simp_rw [hR]
    conv_rhs => rw [hy_eq y hfin_y]
    exact tendsto_finset_sum' hfin_y.toFinset fun v _ ↦ (hr_inv v).const_smul (y v)

/-- **Grosse-Erdmann–Papathanasiou rooted-tree characterization (`\cite[Theorem 4.3]{grpap}`)**:
for a rooted directed tree `G` with finite out-neighborhoods, conjugate exponents `1 < p < ∞` and
`1/p + 1/q = 1`, and a bounded backward shift `B` on `WeightedLp μ hμ p`, hypercyclicity of `B`,
topological weak mixing of `B`, and existence of a strictly increasing positive sequence `(n_k)`
such that `\sum_{u \in Chi^{n_k}(v)} |\mu_u|^{-q} \to \infty` for every `v : V` are equivalent. -/
theorem rootedTree_isHypercyclic_iff_isTopologicallyWeaklyMixing_and_tendsto
    {V : Type*} {G : Digraph V} {root : V} (htree : IsRootedDirectedTree G root)
    (hfin : ∀ v, (chi G v).Finite) {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ}
    (hpq : Real.HolderConjugate p.toReal q) {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v) :
    (Dynamics.IsHypercyclic B ↔ Dynamics.IsTopologicallyWeaklyMixing ⇑B) ∧
      (Dynamics.IsHypercyclic B ↔
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ v : V,
          Filter.Tendsto (fun k : ℕ ↦
              ∑ u ∈ (chiPow_finite G hfin (n k) v).toFinset, ‖μ u‖ ^ (-q))
            Filter.atTop Filter.atTop) := by
  have hp_gt1 : 1 < p.toReal := hpq.lt
  have hp_top : p ≠ ⊤ := by rintro rfl; norm_num at hp_gt1
  have : Countable V := countable_of_isRootedDirectedTree htree hfin
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp_top
  have h13 : Dynamics.IsHypercyclic B → ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ v : V,
      Filter.Tendsto (fun k : ℕ ↦ ∑ u ∈ (chiPow_finite G hfin (n k) v).toFinset, ‖μ u‖ ^ (-q))
        Filter.atTop Filter.atTop :=
    rootedTree_isHypercyclic_imp_tendsto htree hfin hpq hB
  have h32 : (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ v : V,
      Filter.Tendsto (fun k : ℕ ↦ ∑ u ∈ (chiPow_finite G hfin (n k) v).toFinset, ‖μ u‖ ^ (-q))
        Filter.atTop Filter.atTop) → Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
    rootedTree_tendsto_imp_weaklyMixing htree hfin hpq hB
  have h21 : Dynamics.IsTopologicallyWeaklyMixing ⇑B → Dynamics.IsHypercyclic B := fun hwm ↦
    isHypercyclic_of_prodMap ((isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mpr hwm)
  exact ⟨⟨fun h ↦ h32 (h13 h), h21⟩, ⟨h13, fun h ↦ h21 (h32 h)⟩⟩

end RootedTreeCharacterization

/-! ### 3. Concrete binary-tree non-vacuity witness -/

section BinaryTreeWitness

/-- Infinite binary tree on `ℕ` with root `0` and edges `v → 2 * v + 1`, `v → 2 * v + 2`. -/
def binaryTreeDigraph : Digraph ℕ where
  Adj v u := u = 2 * v + 1 ∨ u = 2 * v + 2

lemma binaryTreeDigraph_def :
    binaryTreeDigraph = ⟨fun v u ↦ u = 2 * v + 1 ∨ u = 2 * v + 2⟩ := by rfl

@[simp, grind =] lemma binaryTreeDigraph_adj (v u : ℕ) :
    binaryTreeDigraph.Adj v u ↔ u = 2 * v + 1 ∨ u = 2 * v + 2 := by rfl

/-- Every vertex in `binaryTreeDigraph` has finite out-degree (`{2 * v + 1, 2 * v + 2}`). -/
theorem chi_finite_binaryTreeDigraph (v : ℕ) : (chi binaryTreeDigraph v).Finite := by
  refine ({2 * v + 1, 2 * v + 2} : Finset ℕ).finite_toSet.subset fun u hu ↦ ?_
  have hadj := (binaryTreeDigraph_adj v u).mp (mem_chi_iff.mp hu)
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; exact hadj

/-- `binaryTreeDigraph` is a rooted directed tree with root `0`. -/
theorem isRootedDirectedTree_binaryTreeDigraph : IsRootedDirectedTree binaryTreeDigraph 0 where
  par_root_empty u h := by rw [binaryTreeDigraph_adj] at h; omega
  existsUnique_parent v hv := by
    refine ⟨(v - 1) / 2, ?_, fun u hu ↦ ?_⟩
    · dsimp only; rw [binaryTreeDigraph_adj]; omega
    · dsimp only at hu; rw [binaryTreeDigraph_adj] at hu; omega
  reachable_from_root v := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      rcases eq_or_ne v 0 with rfl | hv0
      · exact ⟨0, by simp⟩
      · obtain ⟨n, hn⟩ := ih ((v - 1) / 2) (by omega)
        exact ⟨n + 1, mem_chiPow_succ_iff.mpr
          ⟨(v - 1) / 2, hn, (binaryTreeDigraph_adj _ _).mpr (by omega)⟩⟩

private lemma backwardShiftFun_binaryTreeDigraph (f : ℕ → ℂ) (v : ℕ) :
    backwardShiftFun binaryTreeDigraph chi_finite_binaryTreeDigraph f v =
      f (2 * v + 1) + f (2 * v + 2) := by
  rw [backwardShiftFun_eq_sum_finset _ chi_finite_binaryTreeDigraph f
    (s := {2 * v + 1, 2 * v + 2}) (fun u ↦ by simp [binaryTreeDigraph_adj]),
    Finset.sum_pair (by omega)]

private lemma card_chiPow_binaryTreeDigraph (n v : ℕ) :
    (chiPow_finite binaryTreeDigraph chi_finite_binaryTreeDigraph n v).toFinset.card = 2 ^ n := by
  classical
  induction n generalizing v with
  | zero =>
    have h0 : (chiPow_finite binaryTreeDigraph chi_finite_binaryTreeDigraph 0 v).toFinset =
        {v} := by ext u; simp
    rw [h0, Finset.card_singleton, pow_zero]
  | succ n ih =>
    have hchi : (chi_finite_binaryTreeDigraph v).toFinset = {2 * v + 1, 2 * v + 2} := by
      ext u; simp [binaryTreeDigraph_adj]
    have hbi : (chiPow_finite binaryTreeDigraph chi_finite_binaryTreeDigraph (n + 1) v).toFinset =
        (chi_finite_binaryTreeDigraph v).toFinset.biUnion fun w ↦
          (chiPow_finite binaryTreeDigraph chi_finite_binaryTreeDigraph n w).toFinset := by
      ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, mem_chi_iff]
      rw [chiPow_succ_left]
      simp only [Set.mem_iUnion, mem_chi_iff, exists_prop]
    rw [hbi, Finset.card_biUnion]
    · rw [hchi, Finset.sum_pair (by omega), ih, ih]; ring
    · intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hne (chiPow_inj_right isRootedDirectedTree_binaryTreeDigraph
          ((chiPow_finite binaryTreeDigraph chi_finite_binaryTreeDigraph n w₁).mem_toFinset.mp
            hu₁)
          ((chiPow_finite binaryTreeDigraph chi_finite_binaryTreeDigraph n w₂).mem_toFinset.mp
            hu₂))

/-- Concrete non-vacuity witness for
`rootedTree_isHypercyclic_iff_isTopologicallyWeaklyMixing_and_tendsto`: the unweighted backward
shift on `binaryTreeDigraph` over $\ell^2(\mathbb{N})$ is bounded, weakly mixing, and hypercyclic.
-/
theorem binaryTree_exists_hypercyclic_weaklyMixing_shift_lp :
    ∃ (μ : ℕ → ℂ) (hμ : ∀ v, μ v ≠ 0)
      (B : WeightedLp μ hμ 2 →L[ℂ] WeightedLp μ hμ 2),
      (∀ f v, B f v = backwardShiftFun binaryTreeDigraph chi_finite_binaryTreeDigraph f v) ∧
        Dynamics.IsHypercyclic B ∧ Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  let μ : ℕ → ℂ := fun _ ↦ 1
  let hμ : ∀ v, μ v ≠ 0 := fun _ ↦ one_ne_zero
  have hsum : ∀ (f : WeightedLp μ hμ 2) (s : Finset ℕ),
      ∑ v ∈ s, ‖μ v * backwardShiftFun binaryTreeDigraph chi_finite_binaryTreeDigraph f v‖ ^
        (2 : ℝ≥0∞).toReal ≤ (2 * ‖f‖) ^ (2 : ℝ≥0∞).toReal := fun f s ↦ by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hinj1 : Function.Injective (fun v : ℕ ↦ 2 * v + 1) := fun a b h ↦ by
      dsimp only at h; omega
    have hinj2 : Function.Injective (fun v : ℕ ↦ 2 * v + 2) := fun a b h ↦ by
      dsimp only at h; omega
    have hsub1 : ∑ v ∈ s, ‖f (2 * v + 1)‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
      rw [← Finset.sum_image (f := fun w ↦ ‖f w‖ ^ (2 : ℝ)) hinj1.injOn,
        ← norm_toUnweightedLp f]
      simpa only [toUnweightedLp_apply, μ, one_mul, h2] using
        lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (toUnweightedLp f) _
    have hsub2 : ∑ v ∈ s, ‖f (2 * v + 2)‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
      rw [← Finset.sum_image (f := fun w ↦ ‖f w‖ ^ (2 : ℝ)) hinj2.injOn,
        ← norm_toUnweightedLp f]
      simpa only [toUnweightedLp_apply, μ, one_mul, h2] using
        lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (toUnweightedLp f) _
    rw [h2]
    calc ∑ v ∈ s, ‖μ v * backwardShiftFun binaryTreeDigraph chi_finite_binaryTreeDigraph f v‖ ^
          (2 : ℝ)
        ≤ ∑ v ∈ s, 2 * (‖f (2 * v + 1)‖ ^ (2 : ℝ) + ‖f (2 * v + 2)‖ ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun v _ ↦ by
            dsimp only [μ]; rw [backwardShiftFun_binaryTreeDigraph, one_mul]
            simp only [Real.rpow_two]
            have htri := norm_add_le (f (2 * v + 1)) (f (2 * v + 2))
            nlinarith [sq_nonneg (‖f (2 * v + 1)‖ - ‖f (2 * v + 2)‖),
              norm_nonneg (f (2 * v + 1) + f (2 * v + 2))]
      _ = 2 * (∑ v ∈ s, ‖f (2 * v + 1)‖ ^ (2 : ℝ) + ∑ v ∈ s, ‖f (2 * v + 2)‖ ^ (2 : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (‖f‖ ^ (2 : ℝ) + ‖f‖ ^ (2 : ℝ)) := by gcongr
      _ = (2 * ‖f‖) ^ (2 : ℝ) := by simp only [Real.rpow_two]; ring
  let B := mkBackwardShiftCLMLpOfSum (by norm_num) binaryTreeDigraph
    chi_finite_binaryTreeDigraph μ hμ 2 (by norm_num) hsum
  have hB : ∀ f v, B f v = backwardShiftFun binaryTreeDigraph chi_finite_binaryTreeDigraph f v :=
    mkBackwardShiftCLMLpOfSum_apply (by norm_num) _ _ _ _ _ _ _
  have hpq : Real.HolderConjugate ((2 : ℝ≥0∞).toReal) 2 := by
    simpa using Real.HolderConjugate.two_two
  have hchar := rootedTree_isHypercyclic_iff_isTopologicallyWeaklyMixing_and_tendsto
    isRootedDirectedTree_binaryTreeDigraph chi_finite_binaryTreeDigraph hpq hB
  have hhyp : Dynamics.IsHypercyclic B := hchar.2.mpr
    ⟨fun k ↦ k + 1, fun _ _ h ↦ by dsimp only at h ⊢; omega,
      fun _ ↦ Nat.succ_pos _, fun v ↦ by
        have hcard : ∀ k : ℕ, ∑ u ∈ (chiPow_finite binaryTreeDigraph
            chi_finite_binaryTreeDigraph (k + 1) v).toFinset, ‖μ u‖ ^ (-2 : ℝ) =
            (2 : ℝ) ^ (k + 1) := fun k ↦ by
          simp only [μ, norm_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_chiPow_binaryTreeDigraph (k + 1) v
        simp_rw [hcard]
        exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (Filter.tendsto_add_atTop_nat 1)⟩
  exact ⟨μ, hμ, B, hB, hhyp, hchar.1.mp hhyp⟩

end BinaryTreeWitness

end Papers.arxiv_2312_13934
