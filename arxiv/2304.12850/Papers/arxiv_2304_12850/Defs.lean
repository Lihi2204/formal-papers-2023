module

/- Copyright 2026 Google LLC (Apache-2.0).
   Licensed under the Apache License, Version 2.0 (see LICENSE).

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Liu, Jun Wang, Kun Wang, Wen Yang,
   "Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on
   lattice graph", arXiv:2304.12850, https://arxiv.org/abs/2304.12850, DOI:
   https://doi.org/10.1016/j.jde.2025.113360. The source paper is dedicated to the public
   domain under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). This Lean 4
   formalization is licensed under Apache-2.0; no endorsement by the original authors is
   implied. See Papers/arxiv-2304.12850/README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discrete Differential Operators and $H^1(\mathbb{Z}^3)$–$\ell^2(\mathbb{Z}^3)$ Equivalence

Core discrete differential operators (Laplacian $\Delta$, carré du champ $\Gamma$, squared
gradient $|\nabla u|^2$, Dirichlet energy $\mathcal{E}(u)$) and discrete $\ell^2(\mathbb{Z}^3)$
and $H^1(\mathbb{Z}^3)$ spaces on `SimpleGraph.intLatticeGraph 3` ($\mathbb{Z}^3$, represented
as `Fin 3 → ℤ`), together with the norm equivalence
$\|u\|_{\ell^2}^2 \le \|u\|_{H^1}^2 \le 13 \|u\|_{\ell^2}^2$.

## Main declarations

- `Papers.«arxiv-2304.12850».latticeLaplacian`,
  `Papers.«arxiv-2304.12850».latticeGamma`,
  `Papers.«arxiv-2304.12850».latticeGradSq`,
  `Papers.«arxiv-2304.12850».latticeDirichletEnergy`,
  `Papers.«arxiv-2304.12850».latticeL2Sq`,
  `Papers.«arxiv-2304.12850».MemLatticeL2`,
  `Papers.«arxiv-2304.12850».latticeH1Sq`,
  `Papers.«arxiv-2304.12850».MemLatticeH1`:
  discrete Laplacian, carré du champ $\Gamma$, squared gradient $|\nabla u|^2$, Dirichlet energy,
  $\ell^2$ squared norm and membership, and $H^1$ squared norm and membership on $\mathbb{Z}^3$.
- `Papers.«arxiv-2304.12850».memLatticeH1_iff_memLatticeL2`,
  `Papers.«arxiv-2304.12850».latticeDirichletEnergy_eq_sum_axis`,
  `Papers.«arxiv-2304.12850».latticeDirichletEnergy_le_twelve_mul_latticeL2Sq`,
  `Papers.«arxiv-2304.12850».latticeH1Sq_equiv_latticeL2Sq`:
  axis decomposition of the Dirichlet energy and equivalence of the discrete $H^1(\mathbb{Z}^3)$
  and $\ell^2(\mathbb{Z}^3)$ spaces and norms.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - Section 1 (lines 326–390) and `\label{H-2}`:
    `Papers.«arxiv-2304.12850».latticeLaplacian`,
    `Papers.«arxiv-2304.12850».latticeGamma`,
    `Papers.«arxiv-2304.12850».latticeGradSq`,
    `Papers.«arxiv-2304.12850».latticeDirichletEnergy`,
    `Papers.«arxiv-2304.12850».latticeL2Sq`,
    `Papers.«arxiv-2304.12850».MemLatticeL2`,
    `Papers.«arxiv-2304.12850».latticeH1Sq`,
    `Papers.«arxiv-2304.12850».MemLatticeH1`,
    `Papers.«arxiv-2304.12850».memLatticeH1_iff_memLatticeL2`,
    `Papers.«arxiv-2304.12850».latticeH1Sq_equiv_latticeL2Sq`

## Formalization notes

- In Section 1 (line 338), the displayed formula for $|\nabla u|(x) = \sqrt{\Gamma(u)(x)}$ writes
  a factor $\frac{1}{2}$ outside the square root instead of $\frac{1}{\sqrt{2}}$; everywhere else
  in the source (lines 333, 349, 353, 857, 1023, 1030) the squared gradient is consistently
  $|\nabla u(x)|^2 = \Gamma(u, u)(x) = \frac{1}{2}\sum_{y \sim x}(u(y) - u(x))^2$, which is the
  definition formalized in `Papers.«arxiv-2304.12850».latticeGradSq`.
- In `\label{H-2}`, the source denotes $\sum |u(y)|^p$ by $\|u\|_p$ while writing
  $\|u\|_{H^1(\mathbb{Z}^3)}^2$ for the $H^1$ squared norm; we formalize the exact squared-norm
  equivalence $\|u\|_{\ell^2}^2 \le \|u\|_{H^1}^2 \le 13 \|u\|_{\ell^2}^2$ in
  `Papers.«arxiv-2304.12850».latticeH1Sq_equiv_latticeL2Sq` together with
  `Papers.«arxiv-2304.12850».memLatticeH1_iff_memLatticeL2`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid SimpleGraph

section LatticeNeighborsHelpers

/-- Translation shifts `SimpleGraph.intLatticeNeighbors` in $\mathbb{Z}^3$. -/
lemma sum_intLatticeNeighbors_add {α : Type*} [AddCommMonoid α] (x t : Fin 3 → ℤ)
    (f : (Fin 3 → ℤ) → α) :
    ∑ y ∈ intLatticeNeighbors (x + t), f y = ∑ y ∈ intLatticeNeighbors x, f (y + t) := by
  refine Finset.sum_nbij' (fun y ↦ y - t) (fun y ↦ y + t) ?_ ?_
    (fun y _ ↦ sub_add_cancel y t) (fun y _ ↦ add_sub_cancel_right y t)
    (fun y _ ↦ by rw [sub_add_cancel])
  · intro y hy
    rw [mem_intLatticeNeighbors, intLatticeGraph_adj_iff_intL1Dist_eq_one] at hy ⊢
    simpa [intL1Dist_def, sub_sub_eq_add_sub, add_sub_right_comm] using hy
  · intro y hy
    rw [mem_intLatticeNeighbors, intLatticeGraph_adj_iff_intL1Dist_eq_one] at hy ⊢
    rwa [intL1Dist_add_right]

/-- Splitting a sum over `SimpleGraph.intLatticeNeighbors` $x$ in $\mathbb{Z}^3$ into positive
and negative coordinate-axis steps $x + e_i$ and $x - e_i$. -/
lemma sum_intLatticeNeighbors_eq_sum_axis {α : Type*} [AddCommMonoid α] (x : Fin 3 → ℤ)
    (f : (Fin 3 → ℤ) → α) :
    ∑ y ∈ intLatticeNeighbors x, f y =
      (∑ i : Fin 3, f (x + intAxisPoint 3 i 1)) +
        ∑ i : Fin 3, f (x - intAxisPoint 3 i 1) := by
  have hinj₁ : Function.Injective (fun i : Fin 3 ↦ x + intAxisPoint 3 i 1) := fun i j h ↦ by
    have h' := congr_fun h i
    simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte, add_right_inj] at h'
    by_contra hij; simp [hij] at h'
  have hinj₂ : Function.Injective (fun i : Fin 3 ↦ x - intAxisPoint 3 i 1) := fun i j h ↦ by
    have h' := congr_fun h i
    simp only [Pi.sub_apply, intAxisPoint_apply, ↓reduceIte, sub_right_inj] at h'
    by_contra hij; simp [hij] at h'
  have hdisj : Disjoint
      (Finset.univ.image fun i : Fin 3 ↦ x + intAxisPoint 3 i 1)
      (Finset.univ.image fun i : Fin 3 ↦ x - intAxisPoint 3 i 1) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hy₂
    have hi := congr_fun hEq i
    by_cases hij : i = j
    · subst hij; simp at hi; omega
    · simp [hij] at hi
  rw [intLatticeNeighbors_def, Finset.sum_union hdisj,
    Finset.sum_image (fun i _ j _ h ↦ hinj₁ h),
    Finset.sum_image (fun i _ j _ h ↦ hinj₂ h)]

end LatticeNeighborsHelpers

section DiscreteOperatorsAndSobolev

/-- The discrete Laplacian $\Delta u(x) = \sum_{y \sim x} (u(x) - u(y))$ on $\mathbb{Z}^3$. -/
def latticeLaplacian (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  ∑ y ∈ intLatticeNeighbors x, (u x - u y)

lemma latticeLaplacian_def (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeLaplacian u x = ∑ y ∈ intLatticeNeighbors x, (u x - u y) := rfl

@[simp, grind =]
lemma latticeLaplacian_zero (x : Fin 3 → ℤ) : latticeLaplacian 0 x = 0 := by
  simp [latticeLaplacian_def]

lemma latticeLaplacian_smul (c : ℝ) (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeLaplacian (fun y ↦ c * u y) x = c * latticeLaplacian u x := by
  simp only [latticeLaplacian_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
lemma latticeLaplacian_translate (u : (Fin 3 → ℤ) → ℝ) (t x : Fin 3 → ℤ) :
    latticeLaplacian (fun y ↦ u (y + t)) x = latticeLaplacian u (x + t) := by
  rw [latticeLaplacian_def, latticeLaplacian_def, sum_intLatticeNeighbors_add]

/-- The discrete carré du champ operator
$\Gamma(u, v)(x) = \sum_{y \sim x} \frac{1}{2}(u(y) - u(x))(v(y) - v(x))$ on $\mathbb{Z}^3$. -/
noncomputable def latticeGamma (u v : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  ∑ y ∈ intLatticeNeighbors x, (1 / 2 : ℝ) * (u y - u x) * (v y - v x)

lemma latticeGamma_def (u v : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGamma u v x =
      ∑ y ∈ intLatticeNeighbors x, (1 / 2 : ℝ) * (u y - u x) * (v y - v x) := rfl

lemma latticeGamma_comm (u v : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGamma u v x = latticeGamma v u x :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
lemma latticeGamma_zero_left (v : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGamma 0 v x = 0 := by simp [latticeGamma_def]

@[simp, grind =]
lemma latticeGamma_zero_right (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGamma u 0 x = 0 := by simp [latticeGamma_def]

lemma latticeGamma_smul_left (c : ℝ) (u v : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGamma (fun y ↦ c * u y) v x = c * latticeGamma u v x := by
  simp only [latticeGamma_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma latticeGamma_smul_right (c : ℝ) (u v : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGamma u (fun y ↦ c * v y) x = c * latticeGamma u v x := by
  rw [latticeGamma_comm, latticeGamma_smul_left, latticeGamma_comm]

@[simp]
lemma latticeGamma_translate (u v : (Fin 3 → ℤ) → ℝ) (t x : Fin 3 → ℤ) :
    latticeGamma (fun y ↦ u (y + t)) (fun y ↦ v (y + t)) x = latticeGamma u v (x + t) := by
  rw [latticeGamma_def, latticeGamma_def, sum_intLatticeNeighbors_add]

/-- The discrete squared gradient
$|\nabla u(x)|^2 = \Gamma(u, u)(x) = \frac{1}{2} \sum_{y \sim x} (u(y) - u(x))^2$ on
$\mathbb{Z}^3$. -/
noncomputable def latticeGradSq (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  latticeGamma u u x

lemma latticeGradSq_def (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq u x = latticeGamma u u x := rfl

lemma latticeGradSq_eq_sum (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq u x = ∑ y ∈ intLatticeNeighbors x, (1 / 2 : ℝ) * (u y - u x) ^ 2 := by
  rw [latticeGradSq_def, latticeGamma_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
lemma latticeGradSq_zero (x : Fin 3 → ℤ) : latticeGradSq 0 x = 0 := by
  simp [latticeGradSq_def]

lemma latticeGradSq_nonneg (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    0 ≤ latticeGradSq u x := by
  rw [latticeGradSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

@[simp]
lemma latticeGradSq_neg (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq (fun y ↦ -u y) x = latticeGradSq u x := by
  simp only [latticeGradSq_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma latticeGradSq_smul (c : ℝ) (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq (fun y ↦ c * u y) x = c ^ 2 * latticeGradSq u x := by
  rw [latticeGradSq_def, latticeGamma_smul_left, latticeGamma_smul_right, ← mul_assoc, sq]
  rfl

@[simp]
lemma latticeGradSq_translate (u : (Fin 3 → ℤ) → ℝ) (t x : Fin 3 → ℤ) :
    latticeGradSq (fun y ↦ u (y + t)) x = latticeGradSq u (x + t) :=
  latticeGamma_translate u u t x

/-- Pointwise diamagnetic contraction: $|\nabla |u|(x)|^2 \le |\nabla u(x)|^2$. -/
lemma latticeGradSq_abs_le (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq (fun y ↦ |u y|) x ≤ latticeGradSq u x := by
  rw [latticeGradSq_eq_sum, latticeGradSq_eq_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hsq : (|u y| - |u x|) ^ 2 ≤ (u y - u x) ^ 2 :=
    sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (u y) (u x))
  linarith

/-- Pointwise truncation contraction: $|\nabla (\min(u, c))(x)|^2 \le |\nabla u(x)|^2$. -/
lemma latticeGradSq_min_const_le (u : (Fin 3 → ℤ) → ℝ) (c : ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq (fun y ↦ min (u y) c) x ≤ latticeGradSq u x := by
  rw [latticeGradSq_eq_sum, latticeGradSq_eq_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hsq : (min (u y) c - min (u x) c) ^ 2 ≤ (u y - u x) ^ 2 := by
    by_cases hy : u y ≤ c <;> by_cases hx : u x ≤ c
    · rw [min_eq_left hy, min_eq_left hx]
    · rw [min_eq_left hy, min_eq_right (le_of_not_ge hx)]; nlinarith
    · rw [min_eq_right (le_of_not_ge hy), min_eq_left hx]; nlinarith
    · rw [min_eq_right (le_of_not_ge hy), min_eq_right (le_of_not_ge hx), sub_self,
        zero_pow two_ne_zero]
      exact sq_nonneg _
  linarith

/-- Pointwise quadratic bound on `latticeGradSq`. -/
lemma latticeGradSq_le_sum_sq (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) :
    latticeGradSq u x ≤ 6 * (u x) ^ 2 + ∑ y ∈ intLatticeNeighbors x, (u y) ^ 2 := by
  rw [latticeGradSq_eq_sum]
  have hle : ∑ y ∈ intLatticeNeighbors x, (1 / 2 : ℝ) * (u y - u x) ^ 2 ≤
      ∑ y ∈ intLatticeNeighbors x, ((u x) ^ 2 + (u y) ^ 2) :=
    Finset.sum_le_sum fun y _ ↦ by nlinarith [sq_nonneg (u y + u x)]
  refine hle.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, card_intLatticeNeighbors]
  norm_num

/-- The discrete Dirichlet energy $\mathcal{E}(u) = \sum_{x \in \mathbb{Z}^3} |\nabla u(x)|^2$. -/
noncomputable def latticeDirichletEnergy (u : (Fin 3 → ℤ) → ℝ) : ℝ :=
  ∑' x : Fin 3 → ℤ, latticeGradSq u x

lemma latticeDirichletEnergy_def (u : (Fin 3 → ℤ) → ℝ) :
    latticeDirichletEnergy u = ∑' x : Fin 3 → ℤ, latticeGradSq u x := rfl

/-- The squared $\ell^2(\mathbb{Z}^3)$ norm $\sum_{x \in \mathbb{Z}^3} u(x)^2$. -/
noncomputable def latticeL2Sq (u : (Fin 3 → ℤ) → ℝ) : ℝ :=
  ∑' x : Fin 3 → ℤ, (u x) ^ 2

lemma latticeL2Sq_def (u : (Fin 3 → ℤ) → ℝ) :
    latticeL2Sq u = ∑' x : Fin 3 → ℤ, (u x) ^ 2 := rfl

/-- Membership in $\ell^2(\mathbb{Z}^3)$: summability of $x \mapsto u(x)^2$. -/
def MemLatticeL2 (u : (Fin 3 → ℤ) → ℝ) : Prop :=
  Summable (fun x : Fin 3 → ℤ ↦ (u x) ^ 2)

lemma memLatticeL2_iff {u : (Fin 3 → ℤ) → ℝ} :
    MemLatticeL2 u ↔ Summable (fun x : Fin 3 → ℤ ↦ (u x) ^ 2) := Iff.rfl

/-- The squared $H^1(\mathbb{Z}^3)$ norm $\mathcal{E}(u) + \|u\|_{\ell^2(\mathbb{Z}^3)}^2$. -/
noncomputable def latticeH1Sq (u : (Fin 3 → ℤ) → ℝ) : ℝ :=
  latticeDirichletEnergy u + latticeL2Sq u

lemma latticeH1Sq_def (u : (Fin 3 → ℤ) → ℝ) :
    latticeH1Sq u = latticeDirichletEnergy u + latticeL2Sq u := rfl

/-- Membership in $H^1(\mathbb{Z}^3)$: summability of $x \mapsto |\nabla u(x)|^2 + u(x)^2$. -/
def MemLatticeH1 (u : (Fin 3 → ℤ) → ℝ) : Prop :=
  Summable (fun x : Fin 3 → ℤ ↦ latticeGradSq u x + (u x) ^ 2)

lemma memLatticeH1_iff {u : (Fin 3 → ℤ) → ℝ} :
    MemLatticeH1 u ↔ Summable (fun x : Fin 3 → ℤ ↦ latticeGradSq u x + (u x) ^ 2) := Iff.rfl

@[simp]
lemma memLatticeL2_zero : MemLatticeL2 0 := by simp [memLatticeL2_iff]

@[simp]
lemma memLatticeL2_neg {u : (Fin 3 → ℤ) → ℝ} :
    MemLatticeL2 (fun x ↦ -u x) ↔ MemLatticeL2 u := by simp [memLatticeL2_iff]

@[simp]
lemma memLatticeL2_abs {u : (Fin 3 → ℤ) → ℝ} :
    MemLatticeL2 (fun x ↦ |u x|) ↔ MemLatticeL2 u := by simp [memLatticeL2_iff]

@[simp]
lemma memLatticeL2_translate {u : (Fin 3 → ℤ) → ℝ} (t : Fin 3 → ℤ) :
    MemLatticeL2 (fun x ↦ u (x + t)) ↔ MemLatticeL2 u := by
  rw [memLatticeL2_iff, memLatticeL2_iff]
  exact (Equiv.addRight t).summable_iff (f := fun x ↦ (u x) ^ 2)

lemma memLatticeL2_of_abs_le {u v : (Fin 3 → ℤ) → ℝ}
    (hv : MemLatticeL2 v) (h : ∀ x : Fin 3 → ℤ, |u x| ≤ |v x|) :
    MemLatticeL2 u :=
  Summable.of_nonneg_of_le (fun x ↦ sq_nonneg (u x)) (fun x ↦ sq_le_sq.mpr (h x)) hv

lemma memLatticeL2_add {u v : (Fin 3 → ℤ) → ℝ}
    (hu : MemLatticeL2 u) (hv : MemLatticeL2 v) :
    MemLatticeL2 (fun x ↦ u x + v x) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun x ↦ by nlinarith [sq_nonneg (u x - v x)]) ((hu.mul_left 2).add (hv.mul_left 2))

lemma memLatticeL2_sub {u v : (Fin 3 → ℤ) → ℝ}
    (hu : MemLatticeL2 u) (hv : MemLatticeL2 v) :
    MemLatticeL2 (fun x ↦ u x - v x) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun x ↦ by nlinarith [sq_nonneg (u x + v x)]) ((hu.mul_left 2).add (hv.mul_left 2))

lemma memLatticeL2_smul (c : ℝ) {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    MemLatticeL2 (fun x ↦ c * u x) := by
  simpa only [memLatticeL2_iff, mul_pow] using hu.mul_left (c ^ 2)

lemma memLatticeL2_min_const {u : (Fin 3 → ℤ) → ℝ} {c : ℝ}
    (hu : MemLatticeL2 u) (hc : 0 ≤ c) :
    MemLatticeL2 (fun x ↦ min (u x) c) :=
  memLatticeL2_of_abs_le hu fun x ↦ by
    by_cases hux : u x ≤ c
    · simp [min_eq_left hux]
    · have hlt : c < u x := lt_of_not_ge hux
      rw [min_eq_right hlt.le, abs_of_nonneg hc, abs_of_nonneg (hc.trans hlt.le)]
      exact hlt.le

lemma memLatticeL2_of_finite_support {u : (Fin 3 → ℤ) → ℝ} (h : (Function.support u).Finite) :
    MemLatticeL2 u :=
  summable_of_hasFiniteSupport <| h.subset fun x hx ↦ by
    simpa only [Function.mem_support, ne_eq, sq_eq_zero_iff] using hx

lemma memLatticeL2_single (x₀ : Fin 3 → ℤ) (a : ℝ) :
    MemLatticeL2 (fun x ↦ if x = x₀ then a else 0) :=
  memLatticeL2_of_finite_support <| (Set.finite_singleton x₀).subset fun x hx ↦ by
    by_contra hne
    simp only [Set.mem_singleton_iff] at hne
    simp [Function.mem_support, hne] at hx

@[simp, grind =]
lemma latticeL2Sq_zero : latticeL2Sq 0 = 0 := by simp [latticeL2Sq_def]

lemma latticeL2Sq_nonneg (u : (Fin 3 → ℤ) → ℝ) : 0 ≤ latticeL2Sq u :=
  tsum_nonneg fun x ↦ sq_nonneg (u x)

@[simp]
lemma latticeL2Sq_neg (u : (Fin 3 → ℤ) → ℝ) : latticeL2Sq (fun x ↦ -u x) = latticeL2Sq u := by
  simp [latticeL2Sq_def]

@[simp]
lemma latticeL2Sq_abs (u : (Fin 3 → ℤ) → ℝ) : latticeL2Sq (fun x ↦ |u x|) = latticeL2Sq u := by
  simp [latticeL2Sq_def]

@[simp]
lemma latticeL2Sq_translate (u : (Fin 3 → ℤ) → ℝ) (t : Fin 3 → ℤ) :
    latticeL2Sq (fun x ↦ u (x + t)) = latticeL2Sq u :=
  (Equiv.addRight t).tsum_eq (fun x ↦ (u x) ^ 2)

lemma latticeL2Sq_smul (c : ℝ) (u : (Fin 3 → ℤ) → ℝ) :
    latticeL2Sq (fun x ↦ c * u x) = c ^ 2 * latticeL2Sq u := by
  simp only [latticeL2Sq_def, mul_pow, tsum_mul_left]

lemma latticeL2Sq_single (x₀ : Fin 3 → ℤ) (a : ℝ) :
    latticeL2Sq (fun x ↦ if x = x₀ then a else 0) = a ^ 2 := by
  rw [latticeL2Sq_def, show (fun x : Fin 3 → ℤ ↦ (if x = x₀ then a else 0) ^ 2) =
    fun x ↦ if x = x₀ then a ^ 2 else 0 by ext x; split_ifs <;> simp, tsum_ite_eq]

lemma sq_le_latticeL2Sq {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) (x : Fin 3 → ℤ) :
    (u x) ^ 2 ≤ latticeL2Sq u :=
  hu.le_tsum x fun _ _ ↦ sq_nonneg _

lemma latticeL2Sq_eq_zero_iff {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    latticeL2Sq u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : (u x) ^ 2 ≤ 0 := h ▸ sq_le_latticeL2Sq hu x
  simp only [Pi.zero_apply]
  nlinarith [sq_nonneg (u x)]

@[simp, grind =]
lemma latticeDirichletEnergy_zero : latticeDirichletEnergy 0 = 0 := by
  simp [latticeDirichletEnergy_def]

lemma latticeDirichletEnergy_nonneg (u : (Fin 3 → ℤ) → ℝ) : 0 ≤ latticeDirichletEnergy u :=
  tsum_nonneg fun x ↦ latticeGradSq_nonneg u x

@[simp]
lemma latticeDirichletEnergy_neg (u : (Fin 3 → ℤ) → ℝ) :
    latticeDirichletEnergy (fun x ↦ -u x) = latticeDirichletEnergy u := by
  simp [latticeDirichletEnergy_def]

@[simp]
lemma latticeDirichletEnergy_translate (u : (Fin 3 → ℤ) → ℝ) (t : Fin 3 → ℤ) :
    latticeDirichletEnergy (fun x ↦ u (x + t)) = latticeDirichletEnergy u := by
  simp only [latticeDirichletEnergy_def, latticeGradSq_translate]
  exact (Equiv.addRight t).tsum_eq (fun x ↦ latticeGradSq u x)

lemma latticeDirichletEnergy_smul (c : ℝ) (u : (Fin 3 → ℤ) → ℝ) :
    latticeDirichletEnergy (fun x ↦ c * u x) = c ^ 2 * latticeDirichletEnergy u := by
  simp only [latticeDirichletEnergy_def, latticeGradSq_smul, tsum_mul_left]

/-- Every $\ell^2(\mathbb{Z}^3)$ function has summable discrete squared gradient. -/
theorem summable_latticeGradSq_of_memLatticeL2 {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    Summable (fun x : Fin 3 → ℤ ↦ latticeGradSq u x) := by
  have hmaj : Summable (fun x : Fin 3 → ℤ ↦
      6 * (u x) ^ 2 + ∑ y ∈ intLatticeNeighbors x, (u y) ^ 2) := by
    simp_rw [sum_intLatticeNeighbors_eq_sum_axis]
    refine (hu.mul_left 6).add ((summable_sum fun i _ ↦ ?_).add (summable_sum fun i _ ↦ ?_))
    · exact memLatticeL2_iff.mp ((memLatticeL2_translate (intAxisPoint 3 i 1)).mpr hu)
    · simpa only [sub_eq_add_neg] using
        memLatticeL2_iff.mp ((memLatticeL2_translate (-intAxisPoint 3 i 1)).mpr hu)
  exact Summable.of_nonneg_of_le (fun x ↦ latticeGradSq_nonneg u x)
    (fun x ↦ latticeGradSq_le_sum_sq u x) hmaj

/-- Equivalence of discrete Sobolev membership $H^1(\mathbb{Z}^3)$ and $\ell^2(\mathbb{Z}^3)$. -/
theorem memLatticeH1_iff_memLatticeL2 {u : (Fin 3 → ℤ) → ℝ} :
    MemLatticeH1 u ↔ MemLatticeL2 u := by
  refine ⟨fun hu ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun x ↦ le_add_of_nonneg_left (latticeGradSq_nonneg u x)) hu,
    fun hu ↦ (summable_latticeGradSq_of_memLatticeL2 hu).add hu⟩

/-- Diamagnetic contraction of `latticeDirichletEnergy` on $\ell^2(\mathbb{Z}^3)$. -/
theorem latticeDirichletEnergy_abs_le {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    latticeDirichletEnergy (fun x ↦ |u x|) ≤ latticeDirichletEnergy u :=
  Summable.tsum_le_tsum (fun x ↦ latticeGradSq_abs_le u x)
    (summable_latticeGradSq_of_memLatticeL2 (memLatticeL2_abs.mpr hu))
    (summable_latticeGradSq_of_memLatticeL2 hu)

/-- Truncation contraction of `latticeDirichletEnergy` on $\ell^2(\mathbb{Z}^3)$. -/
theorem latticeDirichletEnergy_min_const_le {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u)
    (c : ℝ) :
    latticeDirichletEnergy (fun x ↦ min (u x) c) ≤ latticeDirichletEnergy u := by
  have hsum_u := summable_latticeGradSq_of_memLatticeL2 hu
  exact Summable.tsum_le_tsum (fun x ↦ latticeGradSq_min_const_le u c x)
    (Summable.of_nonneg_of_le (fun x ↦ latticeGradSq_nonneg _ x)
      (fun x ↦ latticeGradSq_min_const_le u c x) hsum_u) hsum_u

/-- Axis-difference decomposition of `latticeDirichletEnergy`:
$\mathcal{E}(u) = \sum_{i=0}^{2} \sum_{x \in \mathbb{Z}^3} (u(x + e_i) - u(x))^2$. -/
theorem latticeDirichletEnergy_eq_sum_axis {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    latticeDirichletEnergy u =
      ∑ i : Fin 3, ∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1) - u x) ^ 2 := by
  have hsum_pos : ∀ i : Fin 3,
      Summable (fun x : Fin 3 → ℤ ↦ (1 / 2 : ℝ) * (u (x + intAxisPoint 3 i 1) - u x) ^ 2) :=
    fun i ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun x ↦ by nlinarith [sq_nonneg (u (x + intAxisPoint 3 i 1) + u x)])
      ((memLatticeL2_iff.mp ((memLatticeL2_translate (intAxisPoint 3 i 1)).mpr hu)).add hu)
  have hsum_neg : ∀ i : Fin 3,
      Summable (fun x : Fin 3 → ℤ ↦ (1 / 2 : ℝ) * (u (x - intAxisPoint 3 i 1) - u x) ^ 2) := by
    intro i
    have htr : Summable (fun x : Fin 3 → ℤ ↦ (u (x - intAxisPoint 3 i 1)) ^ 2) := by
      simpa only [sub_eq_add_neg] using
        memLatticeL2_iff.mp ((memLatticeL2_translate (-intAxisPoint 3 i 1)).mpr hu)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun x ↦ by nlinarith [sq_nonneg (u (x - intAxisPoint 3 i 1) + u x)]) (htr.add hu)
  have hshift : ∀ i : Fin 3,
      (∑' x : Fin 3 → ℤ, (1 / 2 : ℝ) * (u (x - intAxisPoint 3 i 1) - u x) ^ 2) =
        ∑' x : Fin 3 → ℤ, (1 / 2 : ℝ) * (u (x + intAxisPoint 3 i 1) - u x) ^ 2 := by
    intro i
    rw [← (Equiv.addRight (intAxisPoint 3 i 1)).tsum_eq]
    exact tsum_congr fun x ↦ by simp only [Equiv.coe_addRight, add_sub_cancel_right]; ring
  rw [latticeDirichletEnergy_def, show (fun x : Fin 3 → ℤ ↦ latticeGradSq u x) = fun x ↦
      (∑ i : Fin 3, (1 / 2 : ℝ) * (u (x + intAxisPoint 3 i 1) - u x) ^ 2) +
        ∑ i : Fin 3, (1 / 2 : ℝ) * (u (x - intAxisPoint 3 i 1) - u x) ^ 2 from
      funext fun x ↦ by rw [latticeGradSq_eq_sum, sum_intLatticeNeighbors_eq_sum_axis],
    Summable.tsum_add (summable_sum fun i _ ↦ hsum_pos i) (summable_sum fun i _ ↦ hsum_neg i),
    Summable.tsum_finsetSum (fun i _ ↦ hsum_pos i),
    Summable.tsum_finsetSum (fun i _ ↦ hsum_neg i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hshift i, ← Summable.tsum_add (hsum_pos i) (hsum_pos i)]
  exact tsum_congr fun _ ↦ by ring

/-- Upper bound on the discrete Dirichlet energy:
$\mathcal{E}(u) \le 12 \|u\|_{\ell^2(\mathbb{Z}^3)}^2$ for all $u \in \ell^2(\mathbb{Z}^3)$. -/
theorem latticeDirichletEnergy_le_twelve_mul_latticeL2Sq {u : (Fin 3 → ℤ) → ℝ}
    (hu : MemLatticeL2 u) :
    latticeDirichletEnergy u ≤ 12 * latticeL2Sq u := by
  rw [latticeDirichletEnergy_eq_sum_axis hu]
  have haxis : ∀ i : Fin 3,
      (∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1) - u x) ^ 2) ≤ 4 * latticeL2Sq u := by
    intro i
    have htr : Summable (fun x : Fin 3 → ℤ ↦ (u (x + intAxisPoint 3 i 1)) ^ 2) :=
      memLatticeL2_iff.mp ((memLatticeL2_translate (intAxisPoint 3 i 1)).mpr hu)
    have hmaj := (htr.mul_left (2 : ℝ)).add (hu.mul_left (2 : ℝ))
    have hsub : Summable (fun x : Fin 3 → ℤ ↦ (u (x + intAxisPoint 3 i 1) - u x) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun x ↦ by nlinarith [sq_nonneg (u (x + intAxisPoint 3 i 1) + u x)]) hmaj
    have hle := Summable.tsum_le_tsum
      (fun x ↦ by nlinarith [sq_nonneg (u (x + intAxisPoint 3 i 1) + u x)]) hsub hmaj
    rw [Summable.tsum_add (htr.mul_left 2) (hu.mul_left 2), tsum_mul_left, tsum_mul_left,
      show (∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1)) ^ 2) = latticeL2Sq u from
        latticeL2Sq_translate u (intAxisPoint 3 i 1),
      show (∑' x : Fin 3 → ℤ, (u x) ^ 2) = latticeL2Sq u from rfl] at hle
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ haxis i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  linarith

@[simp, grind =]
lemma latticeH1Sq_zero : latticeH1Sq 0 = 0 := by simp [latticeH1Sq_def]

lemma latticeH1Sq_nonneg (u : (Fin 3 → ℤ) → ℝ) : 0 ≤ latticeH1Sq u :=
  add_nonneg (latticeDirichletEnergy_nonneg u) (latticeL2Sq_nonneg u)

@[simp]
lemma latticeH1Sq_neg (u : (Fin 3 → ℤ) → ℝ) : latticeH1Sq (fun x ↦ -u x) = latticeH1Sq u := by
  simp [latticeH1Sq_def]

@[simp]
lemma latticeH1Sq_translate (u : (Fin 3 → ℤ) → ℝ) (t : Fin 3 → ℤ) :
    latticeH1Sq (fun x ↦ u (x + t)) = latticeH1Sq u := by simp [latticeH1Sq_def]

lemma latticeH1Sq_smul (c : ℝ) (u : (Fin 3 → ℤ) → ℝ) :
    latticeH1Sq (fun x ↦ c * u x) = c ^ 2 * latticeH1Sq u := by
  simp only [latticeH1Sq_def, latticeDirichletEnergy_smul, latticeL2Sq_smul]; ring

/-- Equivalence of the discrete $H^1(\mathbb{Z}^3)$ and $\ell^2(\mathbb{Z}^3)$ squared norms:
$\|u\|_{\ell^2}^2 \le \|u\|_{H^1}^2 \le 13 \|u\|_{\ell^2}^2$. -/
theorem latticeH1Sq_equiv_latticeL2Sq {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u) :
    latticeL2Sq u ≤ latticeH1Sq u ∧ latticeH1Sq u ≤ 13 * latticeL2Sq u := by
  rw [latticeH1Sq_def]
  exact ⟨le_add_of_nonneg_left (latticeDirichletEnergy_nonneg u), by
    linarith [latticeDirichletEnergy_le_twelve_mul_latticeL2Sq hu]⟩

end DiscreteOperatorsAndSobolev

end Papers.arxiv_2304_12850
