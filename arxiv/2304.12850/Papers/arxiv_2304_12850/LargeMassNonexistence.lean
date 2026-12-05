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

public import Papers.arxiv_2304_12850.TentProfile

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform $L^\infty$ Bound, Shell Coupling, and Large-Mass Nonexistence for Discrete TFDW

Section 4 of Liu–Wang–Wang–Yang (`arXiv:2304.12850`): uniform pointwise bound
$|\varphi(x)| \le (4/5)^{3/2}$ for discrete TFDW minimizers, annular shell-coupling lower bound
via two-profile splitting, mass-concentration inequality with explicit universal threshold
$C_0 = 128$, and nonexistence of minimizers for all masses $m > 186624$.

## Main declarations

- `Papers.«arxiv-2304.12850».abs_le_of_isTfdwMinimizer`,
  `Papers.«arxiv-2304.12850».mem_Icc_of_isTfdwMinimizer_of_nonneg`:
  pointwise bound $|\varphi(x)| \le (4/5)^{3/2}$ and local potential bounds
  $-\frac{1}{4}\varphi(x)^2 \le F(\varphi(x)^2) \le 0$ for every TFDW minimizer, together with the
  nonnegative range bound $\varphi(x) \in [0, (4/5)^{3/2}]$.
- `Papers.«arxiv-2304.12850».sum_sdiff_ball_sq_ge_of_isTfdwMinimizer`,
  `Papers.«arxiv-2304.12850».sum_union_ball_sq_ge_of_isTfdwMinimizer`:
  annular shell-coupling lower bounds relating the mass on $B^1_{r+1}(x) \setminus B^1_{r-1}(x)$
  (and $B^1_{r+1}(x) \cup B^1_r(x)$) to the product of interior and exterior shell masses.
- `Papers.«arxiv-2304.12850».latticeL2Sq_le_two_mul_ball_of_isTfdwMinimizer`:
  concentration inequality showing $m \le 2 \sum_{y \in B^1_{2 R_0}(x)} \varphi(y)^2$ whenever
  $R_0 \ge 4$ and $\sum_{y \in B^1_{R_0}(x)} \varphi(y)^2 \ge 128$.
- `Papers.«arxiv-2304.12850».not_isTfdwMinimizer_of_gt`,
  `Papers.«arxiv-2304.12850».exists_no_tfdwMinimizer_of_large_mass`:
  nonexistence of discrete TFDW minimizers for all $m > 186624$.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - `\label{lemma4.1}`: `Papers.«arxiv-2304.12850».abs_le_of_isTfdwMinimizer`,
    `Papers.«arxiv-2304.12850».mem_Icc_of_isTfdwMinimizer_of_nonneg`
  - `\label{lemma4.3}`: `Papers.«arxiv-2304.12850».sum_sdiff_ball_sq_ge_of_isTfdwMinimizer`,
    `Papers.«arxiv-2304.12850».sum_union_ball_sq_ge_of_isTfdwMinimizer`
  - `\label{lemma4.4}`: `Papers.«arxiv-2304.12850».latticeL2Sq_le_two_mul_ball_of_isTfdwMinimizer`
  - `\label{theorem1-2}` and `\label{a-6}`:
    `Papers.«arxiv-2304.12850».not_isTfdwMinimizer_of_gt`,
    `Papers.«arxiv-2304.12850».exists_no_tfdwMinimizer_of_large_mass`

## Formalization notes

- In `\label{lemma4.1}`, the source states $\varphi(x) \in [0, (4/5)^{3/2}]$ for a minimizer
  $\varphi$ after passing to $|\varphi|$ via $E(|\varphi|) \le E(\varphi)$; since $-|\varphi|$ is
  also a minimizer, nonnegativity $0 \le \varphi$ is required for the lower endpoint $0$, while
  $|\varphi(x)| \le (4/5)^{3/2}$ holds for every minimizer. We formalize the general bound in
  `Papers.«arxiv-2304.12850».abs_le_of_isTfdwMinimizer` and the $[0, (4/5)^{3/2}]$ inclusion under
  `∀ x, 0 ≤ φ x` in `Papers.«arxiv-2304.12850».mem_Icc_of_isTfdwMinimizer_of_nonneg`.
- In `\label{lemma4.4}` and `\label{theorem1-2}`, the source leaves the universal constants $C_0$,
  $C_1$, the covering cardinality $n$ (also denoted $l$), and $m_0$ implicit, and writes
  $R_0 \in (2, \infty)$ before applying `\label{lemma4.4}` (which assumes $R_0 \ge 4$). We fix
  explicit universal constants $C_1 = 64$ and $C_0 = 128$, from which $|B^1_5| \cdot (4/5)^3 =
  231 \cdot 64 / 125 < 128$ yields $R_0 \ge 6 \ge 4$, and a covering by $n = 729$ lattice
  sub-balls yields the explicit nonexistence threshold $m_0 = 186624$.
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid SimpleGraph

section UniformLInfBound

private lemma rpow_three_halves_sq : ((4 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (4 / 5 : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast ((4 / 5 : ℝ) ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5),
    show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Pointwise $L^\infty$ bound and local potential bounds for any discrete TFDW minimizer
$\varphi$ of mass $m$: $|\varphi(x)| \le (4/5)^{3/2}$ and
$-\frac{1}{4}\varphi(x)^2 \le F(\varphi(x)^2) \le 0$ for every $x \in \mathbb{Z}^3$. -/
theorem abs_le_of_isTfdwMinimizer {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) :
    |φ x| ≤ (4 / 5 : ℝ) ^ (3 / 2 : ℝ) ∧
      -(1 / 4 : ℝ) * (φ x) ^ 2 ≤ tfdwPot ((φ x) ^ 2) ∧
      tfdwPot ((φ x) ^ 2) ≤ 0 := by
  obtain ⟨hφ_L2, hφ_m, hφ_E⟩ := isTfdwMinimizer_iff.mp hφ
  let ψ : (Fin 3 → ℤ) → ℝ := fun y ↦ |φ y|
  have hψ_L2 : MemLatticeL2 ψ := memLatticeL2_abs.mpr hφ_L2
  have hψ_m : latticeL2Sq ψ = m := (latticeL2Sq_abs φ).trans hφ_m
  have hψ_E : tfdwEnergy ψ = tfdwInf m :=
    le_antisymm ((tfdwEnergy_abs_le hφ_L2).trans_eq hφ_E) (tfdwInf_le_of_mem hψ_L2 hψ_m)
  have hψ : IsTfdwMinimizer m ψ := isTfdwMinimizer_iff.mpr ⟨hψ_L2, hψ_m, hψ_E⟩
  set c : ℝ := (4 / 5 : ℝ) ^ (3 / 2 : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  let ψ₁ : (Fin 3 → ℤ) → ℝ := fun y ↦ min (ψ y) c
  have hψ₁_L2 : MemLatticeL2 ψ₁ := memLatticeL2_min_const hψ_L2 hc_nn
  have hψ₁_abs : ∀ y : Fin 3 → ℤ, |ψ₁ y| ≤ |ψ y| := fun y ↦ by
    rw [abs_of_nonneg (le_min (abs_nonneg _) hc_nn), abs_of_nonneg (abs_nonneg _)]
    exact min_le_left _ _
  have hψ₁_m : latticeL2Sq ψ₁ ≤ m := by
    rw [← hψ_m, latticeL2Sq_def, latticeL2Sq_def]
    exact (memLatticeL2_iff.mp hψ₁_L2).tsum_le_tsum (fun y ↦ sq_le_sq.mpr (hψ₁_abs y))
      (memLatticeL2_iff.mp hψ_L2)
  have hsplit := tfdwEnergy_split_le_of_isTfdwMinimizer hψ hψ₁_L2 hψ₁_m
  have hinf_nonpos : tfdwInf (m - latticeL2Sq ψ₁) ≤ 0 := tfdwInf_nonpos (sub_nonneg.mpr hψ₁_m)
  have hE_le : tfdwEnergy ψ ≤ tfdwEnergy ψ₁ := by linarith
  have habs_le : |φ x| ≤ c := by
    by_contra hnot
    have hlt : c < ψ x := lt_of_not_ge hnot
    have hpot_le : ∀ y : Fin 3 → ℤ, tfdwPot ((ψ₁ y) ^ 2) ≤ tfdwPot ((ψ y) ^ 2) := fun y ↦ by
      by_cases hy : ψ y ≤ c
      · simp only [ψ₁, min_eq_left hy, le_rfl]
      · rw [show ψ₁ y = c from min_eq_right (le_of_not_ge hy), rpow_three_halves_sq]
        exact tfdwPot_min_le (sq_nonneg _)
    have hpot_lt : tfdwPot ((ψ₁ x) ^ 2) < tfdwPot ((ψ x) ^ 2) := by
      have hne : (ψ x) ^ 2 ≠ (4 / 5 : ℝ) ^ 3 := by
        have hc2 : c ^ 2 < (ψ x) ^ 2 := sq_lt_sq' (by linarith) hlt
        rw [rpow_three_halves_sq] at hc2
        exact hc2.ne'
      rw [show ψ₁ x = c from min_eq_right hlt.le, rpow_three_halves_sq]
      exact tfdwPot_min_lt (sq_nonneg _) hne
    have hpot_sum :
        (∑' y : Fin 3 → ℤ, tfdwPot ((ψ₁ y) ^ 2)) < ∑' y : Fin 3 → ℤ, tfdwPot ((ψ y) ^ 2) :=
      (summable_tfdwPot_sq_of_memLatticeL2 hψ₁_L2).tsum_lt_tsum hpot_le hpot_lt
        (summable_tfdwPot_sq_of_memLatticeL2 hψ_L2)
    have hdir := latticeDirichletEnergy_min_const_le hψ_L2 c
    have hcoul := tfdwCoulomb_mono_of_abs_le hψ_L2 hψ_L2 hψ₁_abs hψ₁_abs
    rw [tfdwEnergy_def, tfdwEnergy_def] at hE_le
    linarith
  have hsq_le : (φ x) ^ 2 ≤ 1 := by
    have h1 : (φ x) ^ 2 ≤ c ^ 2 :=
      (sq_abs (φ x)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [rpow_three_halves_sq] at h1
    linarith [show (4 / 5 : ℝ) ^ 3 ≤ 1 by norm_num]
  exact ⟨habs_le, neg_quarter_mul_le_tfdwPot (sq_nonneg _),
    tfdwPot_nonpos_of_le_one (sq_nonneg _) hsq_le⟩

/-- Nonnegative discrete TFDW minimizers take values in $[0, (4/5)^{3/2}]$ everywhere on
$\mathbb{Z}^3$. -/
theorem mem_Icc_of_isTfdwMinimizer_of_nonneg {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (hnn : ∀ x : Fin 3 → ℤ, 0 ≤ φ x) (x : Fin 3 → ℤ) :
    φ x ∈ Set.Icc 0 ((4 / 5 : ℝ) ^ (3 / 2 : ℝ)) :=
  ⟨hnn x, (abs_of_nonneg (hnn x)) ▸ (abs_le_of_isTfdwMinimizer hφ x).1⟩

private lemma sq_le_sixty_four_div_of_isTfdwMinimizer {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) : (φ x) ^ 2 ≤ 64 / 125 := by
  have h1 : (φ x) ^ 2 ≤ ((4 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
    (sq_abs (φ x)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_isTfdwMinimizer hφ x).1 2
  rw [rpow_three_halves_sq] at h1
  linarith [show (4 / 5 : ℝ) ^ 3 = 64 / 125 by norm_num]

end UniformLInfBound

section AnnularShellCoupling

private lemma sum_neighbors_ite_sq_le (A B : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → ℝ) :
    ∑ y ∈ A, ∑ z ∈ intLatticeNeighbors y, (if z ∈ B then (1 / 2 : ℝ) * (φ y) ^ 2 else 0) ≤
      3 * ∑ y ∈ A, (φ y) ^ 2 := by
  calc
    ∑ y ∈ A, ∑ z ∈ intLatticeNeighbors y, (if z ∈ B then (1 / 2 : ℝ) * (φ y) ^ 2 else 0)
      ≤ ∑ y ∈ A, ∑ _z ∈ intLatticeNeighbors y, ((1 / 2 : ℝ) * (φ y) ^ 2) :=
        Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ by
          split_ifs <;> first | exact le_rfl | positivity
    _ = ∑ y ∈ A, 3 * (φ y) ^ 2 := Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_const, card_intLatticeNeighbors, nsmul_eq_mul]; ring
    _ = 3 * ∑ y ∈ A, (φ y) ^ 2 := by rw [Finset.mul_sum]

private lemma sum_sphere_adj_bound (S₁ S₂ : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℤ) → ℝ) :
    ∑ y ∈ S₁, ∑ z ∈ intLatticeNeighbors y,
      (if z ∈ S₂ then (1 / 2 : ℝ) * ((φ y) ^ 2 + (φ z) ^ 2) else 0) ≤
      3 * (∑ y ∈ S₁, (φ y) ^ 2) + 3 * (∑ z ∈ S₂, (φ z) ^ 2) := by
  have hsplit :
      ∑ y ∈ S₁, ∑ z ∈ intLatticeNeighbors y,
        (if z ∈ S₂ then (1 / 2 : ℝ) * ((φ y) ^ 2 + (φ z) ^ 2) else 0) =
        (∑ y ∈ S₁, ∑ z ∈ intLatticeNeighbors y,
          (if z ∈ S₂ then (1 / 2 : ℝ) * (φ y) ^ 2 else 0)) +
        ∑ y ∈ S₁, ∑ z ∈ intLatticeNeighbors y,
          (if z ∈ S₂ then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
  have hswap :
      ∑ y ∈ S₁, ∑ z ∈ intLatticeNeighbors y, (if z ∈ S₂ then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) =
        ∑ z ∈ S₂, ∑ y ∈ intLatticeNeighbors z,
          (if y ∈ S₁ then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) := by
    have h1 : ∀ y : Fin 3 → ℤ,
        ∑ z ∈ intLatticeNeighbors y, (if z ∈ S₂ then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) =
          ∑ z ∈ S₂, (if (intLatticeGraph 3).Adj y z then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) := by
      intro y
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext z; simp only [Finset.mem_filter, mem_intLatticeNeighbors]; exact and_comm
    have h2 : ∀ z : Fin 3 → ℤ,
        ∑ y ∈ intLatticeNeighbors z, (if y ∈ S₁ then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) =
          ∑ y ∈ S₁, (if (intLatticeGraph 3).Adj y z then (1 / 2 : ℝ) * (φ z) ^ 2 else 0) := by
      intro z
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y
      rw [Finset.mem_filter, Finset.mem_filter, mem_intLatticeNeighbors, SimpleGraph.adj_comm,
        and_comm]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  linarith [sum_neighbors_ite_sq_le S₁ S₂ φ, sum_neighbors_ite_sq_le S₂ S₁ φ]

private lemma latticeDirichletEnergy_ball_split_diff_le {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : MemLatticeL2 φ) (x : Fin 3 → ℤ) (r : ℕ) :
    let φ₁ : (Fin 3 → ℤ) → ℝ := fun y ↦ if y ∈ intL1Ball x r then φ y else 0
    let φ₂ : (Fin 3 → ℤ) → ℝ := fun y ↦ if y ∉ intL1Ball x r then φ y else 0
    latticeDirichletEnergy φ₁ + latticeDirichletEnergy φ₂ - latticeDirichletEnergy φ ≤
      6 * ∑ y ∈ intL1Sphere x r ∪ intL1Sphere x (r + 1), (φ y) ^ 2 := by
  intro φ₁ φ₂
  have hφ₁_L2 : MemLatticeL2 φ₁ :=
    memLatticeL2_of_abs_le hφ fun y ↦ by dsimp [φ₁]; split_ifs <;> simp
  have hφ₂_L2 : MemLatticeL2 φ₂ :=
    memLatticeL2_of_abs_le hφ fun y ↦ by dsimp [φ₂]; split_ifs <;> simp
  have hgrad_pt : ∀ y z : Fin 3 → ℤ, (intLatticeGraph 3).Adj y z →
      (1 / 2 : ℝ) * ((φ₁ z - φ₁ y) ^ 2 + (φ₂ z - φ₂ y) ^ 2 - (φ z - φ y) ^ 2) =
        if (y ∈ intL1Sphere x r ∧ z ∈ intL1Sphere x (r + 1)) ∨
           (y ∈ intL1Sphere x (r + 1) ∧ z ∈ intL1Sphere x r) then φ y * φ z else 0 := by
    intro y z hadj
    have h1 := abs_intL1Dist_sub_eq_one_of_adj x hadj
    simp only [← Int.natCast_natAbs] at h1
    by_cases hy : y ∈ intL1Ball x r <;> by_cases hz : z ∈ intL1Ball x r <;>
      dsimp [φ₁, φ₂] <;>
      simp only [hy, hz, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      rw [mem_intL1Ball] at hy hz
    · rw [ite_eq_right (by simp only [mem_intL1Sphere]; omega)]; ring
    · rw [ite_eq_left (Or.inl ⟨mem_intL1Sphere.mpr (by omega), mem_intL1Sphere.mpr (by omega)⟩)]
      ring
    · rw [ite_eq_left (Or.inr ⟨mem_intL1Sphere.mpr (by omega), mem_intL1Sphere.mpr (by omega)⟩)]
      ring
    · rw [ite_eq_right (by simp only [mem_intL1Sphere]; omega)]; ring
  have hgrad_diff : ∀ y : Fin 3 → ℤ,
      latticeGradSq φ₁ y + latticeGradSq φ₂ y - latticeGradSq φ y =
        ∑ z ∈ intLatticeNeighbors y,
          if (y ∈ intL1Sphere x r ∧ z ∈ intL1Sphere x (r + 1)) ∨
             (y ∈ intL1Sphere x (r + 1) ∧ z ∈ intL1Sphere x r) then φ y * φ z else 0 := fun y ↦ by
    rw [latticeGradSq_eq_sum, latticeGradSq_eq_sum, latticeGradSq_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z hz ↦ by
      rw [← hgrad_pt y z (mem_intLatticeNeighbors.mp hz)]; ring
  have hgrad_zero : ∀ y : Fin 3 → ℤ, y ∉ intL1Sphere x r ∪ intL1Sphere x (r + 1) →
      latticeGradSq φ₁ y + latticeGradSq φ₂ y - latticeGradSq φ y = 0 := fun y hy ↦ by
    rw [hgrad_diff]
    refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right ?_
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hy (Finset.mem_union.mpr (by tauto))
  have hdisj_sph : Disjoint (intL1Sphere x r) (intL1Sphere x (r + 1)) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; rw [mem_intL1Sphere] at hy1 hy2; omega
  have hpart : ∀ S₁ S₂ : Finset (Fin 3 → ℤ),
      (∀ y ∈ S₁, ∀ z ∈ intLatticeNeighbors y,
        (if (y ∈ intL1Sphere x r ∧ z ∈ intL1Sphere x (r + 1)) ∨
            (y ∈ intL1Sphere x (r + 1) ∧ z ∈ intL1Sphere x r) then φ y * φ z else 0) ≤
          if z ∈ S₂ then (1 / 2 : ℝ) * ((φ y) ^ 2 + (φ z) ^ 2) else 0) →
      ∑ y ∈ S₁, (latticeGradSq φ₁ y + latticeGradSq φ₂ y - latticeGradSq φ y) ≤
        3 * ∑ y ∈ S₁, (φ y) ^ 2 + 3 * ∑ z ∈ S₂, (φ z) ^ 2 := fun S₁ S₂ hle ↦
    (Finset.sum_le_sum fun y hy ↦ by
      rw [hgrad_diff]; exact Finset.sum_le_sum (hle y hy)).trans (sum_sphere_adj_bound S₁ S₂ φ)
  have hpart1 := hpart (intL1Sphere x r) (intL1Sphere x (r + 1)) fun y hy z _ ↦ by
    have hy_not : y ∉ intL1Sphere x (r + 1) := Finset.disjoint_left.mp hdisj_sph hy
    by_cases hz : z ∈ intL1Sphere x (r + 1)
    · rw [ite_eq_left (Or.inl ⟨hy, hz⟩), ite_eq_left hz]; nlinarith [sq_nonneg (φ y - φ z)]
    · rw [ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact hz h; exact hy_not h]),
        ite_eq_right hz]
  have hpart2 := hpart (intL1Sphere x (r + 1)) (intL1Sphere x r) fun y hy z _ ↦ by
    have hy_not : y ∉ intL1Sphere x r := Finset.disjoint_right.mp hdisj_sph hy
    by_cases hz : z ∈ intL1Sphere x r
    · rw [ite_eq_left (Or.inr ⟨hy, hz⟩), ite_eq_left hz]; nlinarith [sq_nonneg (φ y - φ z)]
    · rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hy_not h; exact hz h]),
        ite_eq_right hz]
  have hs1 := summable_latticeGradSq_of_memLatticeL2 hφ₁_L2
  have hs2 := summable_latticeGradSq_of_memLatticeL2 hφ₂_L2
  have hs := summable_latticeGradSq_of_memLatticeL2 hφ
  rw [latticeDirichletEnergy_def, latticeDirichletEnergy_def, latticeDirichletEnergy_def,
    ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs,
    tsum_eq_sum (s := intL1Sphere x r ∪ intL1Sphere x (r + 1)) hgrad_zero]
  simp_rw [Finset.sum_union hdisj_sph]
  linarith

private lemma tfdwCoulomb_ball_split_diff_lb {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ)
    (x : Fin 3 → ℤ) (r R : ℕ) :
    let φ₁ : (Fin 3 → ℤ) → ℝ := fun y ↦ if y ∈ intL1Ball x r then φ y else 0
    let φ₂ : (Fin 3 → ℤ) → ℝ := fun y ↦ if y ∉ intL1Ball x r then φ y else 0
    (2 / ((R : ℝ) + (r : ℝ))) * (∑ y ∈ intL1Ball x r, (φ y) ^ 2) *
        (∑ y ∈ intL1Ball x R \ intL1Ball x (r + 1), (φ y) ^ 2) ≤
      tfdwCoulomb φ φ - tfdwCoulomb φ₁ φ₁ - tfdwCoulomb φ₂ φ₂ := by
  intro φ₁ φ₂
  have hφ₁_L2 : MemLatticeL2 φ₁ :=
    memLatticeL2_of_abs_le hφ fun y ↦ by dsimp [φ₁]; split_ifs <;> simp
  have hφ₂_L2 : MemLatticeL2 φ₂ :=
    memLatticeL2_of_abs_le hφ fun y ↦ by dsimp [φ₂]; split_ifs <;> simp
  have hcoul_eq :
      tfdwCoulomb φ φ - tfdwCoulomb φ₁ φ₁ - tfdwCoulomb φ₂ φ₂ = 2 * tfdwCoulomb φ₁ φ₂ := by
    have hs := summable_tfdwCoulomb_of_memLatticeL2 hφ hφ
    have hs1 := summable_tfdwCoulomb_of_memLatticeL2 hφ₁_L2 hφ₁_L2
    have hs2 := summable_tfdwCoulomb_of_memLatticeL2 hφ₂_L2 hφ₂_L2
    have hs12 := summable_tfdwCoulomb_of_memLatticeL2 hφ₁_L2 hφ₂_L2
    have hs21 := summable_tfdwCoulomb_of_memLatticeL2 hφ₂_L2 hφ₁_L2
    have hpt : ∀ p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        (if p.1 = p.2 then 0 else (φ p.1) ^ 2 * (φ p.2) ^ 2 / (intL1Dist p.1 p.2 : ℝ)) -
          (if p.1 = p.2 then 0 else (φ₁ p.1) ^ 2 * (φ₁ p.2) ^ 2 / (intL1Dist p.1 p.2 : ℝ)) -
          (if p.1 = p.2 then 0 else (φ₂ p.1) ^ 2 * (φ₂ p.2) ^ 2 / (intL1Dist p.1 p.2 : ℝ)) =
          (if p.1 = p.2 then 0 else (φ₁ p.1) ^ 2 * (φ₂ p.2) ^ 2 / (intL1Dist p.1 p.2 : ℝ)) +
            (if p.1 = p.2 then 0 else (φ₂ p.1) ^ 2 * (φ₁ p.2) ^ 2 / (intL1Dist p.1 p.2 : ℝ)) := by
      intro p
      by_cases h12 : p.1 = p.2
      · simp [h12]
      · simp only [h12, ↓reduceIte]
        have h1 : (φ p.1) ^ 2 = (φ₁ p.1) ^ 2 + (φ₂ p.1) ^ 2 := by
          dsimp [φ₁, φ₂]; split_ifs <;> ring
        have h2 : (φ p.2) ^ 2 = (φ₁ p.2) ^ 2 + (φ₂ p.2) ^ 2 := by
          dsimp [φ₁, φ₂]; split_ifs <;> ring
        rw [h1, h2]; ring
    rw [tfdwCoulomb_def, tfdwCoulomb_def, tfdwCoulomb_def, ← hs.tsum_sub hs1,
      ← (hs.sub hs1).tsum_sub hs2, tsum_congr hpt, hs12.tsum_add hs21,
      ← tfdwCoulomb_def, ← tfdwCoulomb_def, tfdwCoulomb_comm φ₂ φ₁]
    ring
  let B₁ : Finset (Fin 3 → ℤ) := intL1Ball x r
  let B₂ : Finset (Fin 3 → ℤ) := intL1Ball x R \ intL1Ball x (r + 1)
  have hsum_prod :
      ∑ p ∈ B₁ ×ˢ B₂, ((φ p.1) ^ 2 * (φ p.2) ^ 2) / ((R : ℝ) + (r : ℝ)) =
        (1 / ((R : ℝ) + (r : ℝ))) * (∑ y ∈ B₁, (φ y) ^ 2) * (∑ y ∈ B₂, (φ y) ^ 2) := by
    rw [Finset.sum_product]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hterm_le : ∀ p ∈ B₁ ×ˢ B₂,
      ((φ p.1) ^ 2 * (φ p.2) ^ 2) / ((R : ℝ) + (r : ℝ)) ≤
        if p.1 = p.2 then 0 else (φ₁ p.1) ^ 2 * (φ₂ p.2) ^ 2 / (intL1Dist p.1 p.2 : ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp2_R, hp2_r1⟩ := Finset.mem_sdiff.mp hp2
    have hd1 : intL1Dist x p.1 ≤ r := mem_intL1Ball.mp hp1
    have hd2_le : intL1Dist x p.2 ≤ R := mem_intL1Ball.mp hp2_R
    have hd2_gt : r + 1 < intL1Dist x p.2 := lt_of_not_ge (mem_intL1Ball.not.mp hp2_r1)
    have hp2_not : p.2 ∉ intL1Ball x r := fun h ↦ by have := mem_intL1Ball.mp h; omega
    have hne : p.1 ≠ p.2 := fun h ↦ by rw [h] at hd1; omega
    have hdist_pos : (0 : ℝ) < (intL1Dist p.1 p.2 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt intL1Dist_eq_zero_iff.mp hne)
    have hdist_le : (intL1Dist p.1 p.2 : ℝ) ≤ (R : ℝ) + (r : ℝ) := by
      have htri := (intL1Dist_triangle p.1 x p.2).trans (by rw [intL1Dist_comm p.1 x])
      exact_mod_cast (by omega : intL1Dist p.1 p.2 ≤ R + r)
    rw [ite_eq_right hne]
    dsimp [φ₁, φ₂]
    rw [ite_eq_left hp1, ite_eq_left hp2_not]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hdist_pos hdist_le
  have htsum_ge :
      (1 / ((R : ℝ) + (r : ℝ))) * (∑ y ∈ B₁, (φ y) ^ 2) * (∑ y ∈ B₂, (φ y) ^ 2) ≤
        tfdwCoulomb φ₁ φ₂ := by
    rw [← hsum_prod, tfdwCoulomb_def]
    exact (Finset.sum_le_sum hterm_le).trans
      ((summable_tfdwCoulomb_of_memLatticeL2 hφ₁_L2 hφ₂_L2).sum_le_tsum (B₁ ×ˢ B₂)
        fun _ _ ↦ by split_ifs <;> positivity)
  calc
    (2 / ((R : ℝ) + (r : ℝ))) * (∑ y ∈ B₁, (φ y) ^ 2) * (∑ y ∈ B₂, (φ y) ^ 2)
      = 2 * ((1 / ((R : ℝ) + (r : ℝ))) * (∑ y ∈ B₁, (φ y) ^ 2) * (∑ y ∈ B₂, (φ y) ^ 2)) := by ring
    _ ≤ 2 * tfdwCoulomb φ₁ φ₂ := by linarith
    _ = tfdwCoulomb φ φ - tfdwCoulomb φ₁ φ₁ - tfdwCoulomb φ₂ φ₂ := hcoul_eq.symm

private lemma sum_cut_ball_sq_ge_of_isTfdwMinimizer {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) {r R : ℕ} (hrR : r + 1 < R) :
    ∑ y ∈ intL1Sphere x r ∪ intL1Sphere x (r + 1), (φ y) ^ 2 ≥
      (1 / (3 * ((R : ℝ) + (r : ℝ)))) * (∑ y ∈ intL1Ball x r, (φ y) ^ 2) *
        (∑ y ∈ intL1Ball x R \ intL1Ball x (r + 1), (φ y) ^ 2) := by
  obtain ⟨hφ_L2, hφ_m, _⟩ := isTfdwMinimizer_iff.mp hφ
  let φ₁ : (Fin 3 → ℤ) → ℝ := fun y ↦ if y ∈ intL1Ball x r then φ y else 0
  let φ₂ : (Fin 3 → ℤ) → ℝ := fun y ↦ if y ∉ intL1Ball x r then φ y else 0
  have hφ₁_L2 : MemLatticeL2 φ₁ :=
    memLatticeL2_of_abs_le hφ_L2 fun y ↦ by dsimp [φ₁]; split_ifs <;> simp
  have hφ₂_L2 : MemLatticeL2 φ₂ :=
    memLatticeL2_of_abs_le hφ_L2 fun y ↦ by dsimp [φ₂]; split_ifs <;> simp
  have hL2_split : latticeL2Sq φ₁ + latticeL2Sq φ₂ = m := by
    rw [← hφ_m, latticeL2Sq_def, latticeL2Sq_def, latticeL2Sq_def,
      ← (memLatticeL2_iff.mp hφ₁_L2).tsum_add (memLatticeL2_iff.mp hφ₂_L2)]
    exact tsum_congr fun y ↦ by dsimp [φ₁, φ₂]; split_ifs <;> ring
  have hE_split : tfdwEnergy φ ≤ tfdwEnergy φ₁ + tfdwEnergy φ₂ := by
    have h1 :=
      tfdwEnergy_split_le_of_isTfdwMinimizer hφ hφ₁_L2 (by linarith [latticeL2Sq_nonneg φ₂])
    have h2 : tfdwInf (m - latticeL2Sq φ₁) ≤ tfdwEnergy φ₂ :=
      tfdwInf_le_of_mem hφ₂_L2 (by linarith)
    linarith
  have hpot_eq :
      (∑' y : Fin 3 → ℤ, tfdwPot ((φ₁ y) ^ 2)) + (∑' y : Fin 3 → ℤ, tfdwPot ((φ₂ y) ^ 2)) =
        ∑' y : Fin 3 → ℤ, tfdwPot ((φ y) ^ 2) := by
    rw [← (summable_tfdwPot_sq_of_memLatticeL2 hφ₁_L2).tsum_add
      (summable_tfdwPot_sq_of_memLatticeL2 hφ₂_L2)]
    exact tsum_congr fun y ↦ by dsimp [φ₁, φ₂]; split_ifs <;> simp
  have hdiff_le :
      tfdwCoulomb φ φ - tfdwCoulomb φ₁ φ₁ - tfdwCoulomb φ₂ φ₂ ≤
        latticeDirichletEnergy φ₁ + latticeDirichletEnergy φ₂ - latticeDirichletEnergy φ := by
    rw [tfdwEnergy_def, tfdwEnergy_def, tfdwEnergy_def] at hE_split
    linarith
  have hdir := latticeDirichletEnergy_ball_split_diff_le hφ_L2 x r
  have hcoul := tfdwCoulomb_ball_split_diff_lb hφ_L2 x r R
  have hRr_pos : (0 : ℝ) < (R : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : 0 < R + r)
  have hdiv6 :
      (1 / (3 * ((R : ℝ) + (r : ℝ)))) * (∑ y ∈ intL1Ball x r, (φ y) ^ 2) *
          (∑ y ∈ intL1Ball x R \ intL1Ball x (r + 1), (φ y) ^ 2) =
        (1 / 6 : ℝ) * ((2 / ((R : ℝ) + (r : ℝ))) * (∑ y ∈ intL1Ball x r, (φ y) ^ 2) *
          (∑ y ∈ intL1Ball x R \ intL1Ball x (r + 1), (φ y) ^ 2)) := by
    field_simp; ring
  linarith

/-- Annular shell-coupling lower bound on $B^1_{r+1}(x) \setminus B^1_{r-1}(x)$ for any discrete
TFDW minimizer $\varphi$, $x \in \mathbb{Z}^3$, and radii $1 \le r$, $r + 1 < R$. -/
theorem sum_sdiff_ball_sq_ge_of_isTfdwMinimizer {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) {r R : ℕ} (hr : 1 ≤ r) (hrR : r + 1 < R) :
    ∑ y ∈ intL1Ball x (r + 1) \ intL1Ball x (r - 1), (φ y) ^ 2 ≥
      (1 / (3 * ((R : ℝ) + (r : ℝ)))) * (∑ y ∈ intL1Ball x r, (φ y) ^ 2) *
        (∑ y ∈ intL1Ball x R \ intL1Ball x (r + 1), (φ y) ^ 2) := by
  have hset : intL1Sphere x r ∪ intL1Sphere x (r + 1) =
      intL1Ball x (r + 1) \ intL1Ball x (r - 1) := by
    ext y; simp only [Finset.mem_union, Finset.mem_sdiff, mem_intL1Sphere, mem_intL1Ball]; omega
  rw [← hset]
  exact sum_cut_ball_sq_ge_of_isTfdwMinimizer hφ x hrR

/-- Annular shell-coupling lower bound on $B^1_{r+1}(x) \cup B^1_r(x)$ for any discrete TFDW
minimizer $\varphi$, $x \in \mathbb{Z}^3$, and radii $r, R \in \mathbb{N}$ with $r + 1 < R$. -/
theorem sum_union_ball_sq_ge_of_isTfdwMinimizer {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) {r R : ℕ} (hrR : r + 1 < R) :
    ∑ y ∈ intL1Ball x (r + 1) ∪ intL1Ball x r, (φ y) ^ 2 ≥
      (1 / (3 * ((R : ℝ) + (r : ℝ)))) * (∑ y ∈ intL1Ball x r, (φ y) ^ 2) *
        (∑ y ∈ intL1Ball x R \ intL1Ball x (r + 1), (φ y) ^ 2) := by
  have hsub : intL1Sphere x r ∪ intL1Sphere x (r + 1) ⊆ intL1Ball x (r + 1) ∪ intL1Ball x r := by
    intro y hy; simp only [Finset.mem_union, mem_intL1Sphere, mem_intL1Ball] at hy ⊢; omega
  exact (sum_cut_ball_sq_ge_of_isTfdwMinimizer hφ x hrR).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)

end AnnularShellCoupling

section MassConcentrationBound

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ r ∈ Finset.Icc a b, (f (r + 1) - f r) = f (b + 1) - f a := by
  induction b with
  | zero =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl <;> simp
  | succ b ih =>
    by_cases htop : a = b + 2
    · subst htop; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), ih (by omega)]; ring

private lemma sum_half_pow_range (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma ball_sum_doubling_step {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) {q : ℕ} (hq : 4 ≤ q) :
    let S : ℕ → ℝ := fun r ↦ ∑ y ∈ intL1Ball x r, (φ y) ^ 2
    S (2 * q) - S q ≥ (S q / 64) * (S (4 * q) - S (2 * q)) := by
  intro S
  have hS_nn : ∀ r : ℕ, 0 ≤ S r := fun r ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ≤ S b := fun hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (intL1Ball_mono x hab) fun _ _ _ ↦ sq_nonneg _
  have hS_sdiff : ∀ {a b : ℕ}, a ≤ b →
      ∑ y ∈ intL1Ball x b \ intL1Ball x a, (φ y) ^ 2 = S b - S a := by
    intro a b hab
    have h := Finset.sum_sdiff (intL1Ball_mono x hab) (f := fun y ↦ (φ y) ^ 2)
    change (∑ y ∈ intL1Ball x b \ intL1Ball x a, (φ y) ^ 2) + S a = S b at h
    linarith
  have hterm : ∀ r ∈ Finset.Icc (q + 1) (2 * q - 1),
      (1 / (24 * (q : ℝ))) * S q * (S (4 * q) - S (2 * q)) ≤ S (r + 1) - S (r - 1) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hbd := sum_sdiff_ball_sq_ge_of_isTfdwMinimizer hφ x (r := r) (R := 4 * q)
      (by omega) (by omega)
    rw [hS_sdiff (by omega : r - 1 ≤ r + 1), hS_sdiff (by omega : r + 1 ≤ 4 * q)] at hbd
    have hSr_ge : S q ≤ S r := hS_mono (by omega)
    have hS_diff_ge : S (4 * q) - S (2 * q) ≤ S (4 * q) - S (r + 1) := by
      linarith [hS_mono (by omega : r + 1 ≤ 2 * q)]
    have hdiff_nn : 0 ≤ S (4 * q) - S (2 * q) :=
      sub_nonneg.mpr (hS_mono (by omega : 2 * q ≤ 4 * q))
    have hdenom_pos : (0 : ℝ) < 3 * (((4 * q : ℕ) : ℝ) + (r : ℝ)) := by
      exact_mod_cast (by omega : 0 < 3 * (4 * q + r))
    have hdenom_le : 3 * (((4 * q : ℕ) : ℝ) + (r : ℝ)) ≤ 24 * (q : ℝ) := by
      exact_mod_cast (by omega : 3 * (4 * q + r) ≤ 24 * q)
    have hinv : 1 / (24 * (q : ℝ)) ≤ 1 / (3 * (((4 * q : ℕ) : ℝ) + (r : ℝ))) :=
      one_div_le_one_div_of_le hdenom_pos hdenom_le
    exact (mul_le_mul (mul_le_mul hinv hSr_ge (hS_nn q) (by positivity)) hS_diff_ge
      hdiff_nn (by positivity)).trans hbd
  have hsum_lb :
      (q - 1 : ℝ) / (24 * (q : ℝ)) * S q * (S (4 * q) - S (2 * q)) ≤
        ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S (r + 1) - S (r - 1)) := by
    have hcard : ((Finset.Icc (q + 1) (2 * q - 1)).card : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.card_Icc]
      have hcast : ((2 * q - 1 + 1 - (q + 1) : ℕ) : ℝ) + 1 = (q : ℝ) := by
        exact_mod_cast (by omega : 2 * q - 1 + 1 - (q + 1) + 1 = q)
      linarith
    calc
      (q - 1 : ℝ) / (24 * (q : ℝ)) * S q * (S (4 * q) - S (2 * q))
        = ((Finset.Icc (q + 1) (2 * q - 1)).card : ℝ) *
            ((1 / (24 * (q : ℝ))) * S q * (S (4 * q) - S (2 * q))) := by rw [hcard]; ring
      _ = ∑ _r ∈ Finset.Icc (q + 1) (2 * q - 1),
            ((1 / (24 * (q : ℝ))) * S q * (S (4 * q) - S (2 * q))) := by simp [nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S (r + 1) - S (r - 1)) :=
          Finset.sum_le_sum hterm
  have hsum_ub :
      ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S (r + 1) - S (r - 1)) ≤ 2 * (S (2 * q) - S q) := by
    have hsplit :
        ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S (r + 1) - S (r - 1)) =
          (∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S (r + 1) - S r)) +
            ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S r - S (r - 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 :
        ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S (r + 1) - S r) = S (2 * q) - S (q + 1) := by
      rw [sum_Icc_sub_succ S (q + 1) (2 * q - 1) (by omega), show 2 * q - 1 + 1 = 2 * q by omega]
    have h2 : ∑ r ∈ Finset.Icc (q + 1) (2 * q - 1), (S r - S (r - 1)) = S (2 * q - 1) - S q := by
      have hshift := Finset.sum_nbij' (fun r ↦ r - 1) (fun k ↦ k + 1)
        (s := Finset.Icc (q + 1) (2 * q - 1)) (t := Finset.Icc q (2 * q - 2))
        (f := fun r ↦ S r - S (r - 1)) (g := fun k ↦ S (k + 1) - S k)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun _ _ ↦ by simp)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by omega])
      rw [hshift, sum_Icc_sub_succ S q (2 * q - 2) (by omega),
        show 2 * q - 2 + 1 = 2 * q - 1 by omega]
    linarith [hS_mono (by omega : q ≤ q + 1), hS_mono (by omega : 2 * q - 1 ≤ 2 * q)]
  have hcoeff : (1 / 32 : ℝ) ≤ ((q : ℝ) - 1) / (24 * (q : ℝ)) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [le_div_iff₀ (by positivity)]; linarith
  have hprod_nn : 0 ≤ S q * (S (4 * q) - S (2 * q)) :=
    mul_nonneg (hS_nn q) (sub_nonneg.mpr (hS_mono (by omega : 2 * q ≤ 4 * q)))
  have h32 :
      (1 / 32 : ℝ) * (S q * (S (4 * q) - S (2 * q))) ≤
        ((q : ℝ) - 1) / (24 * (q : ℝ)) * S q * (S (4 * q) - S (2 * q)) := by
    rw [mul_assoc (((q : ℝ) - 1) / (24 * (q : ℝ)))]
    exact mul_le_mul_of_nonneg_right hcoeff hprod_nn
  linarith

/-- Mass-concentration inequality for any discrete TFDW minimizer $\varphi$ of mass $m$:
if $R_0 \ge 4$ and $\sum_{y \in B^1_{R_0}(x)} \varphi(y)^2 \ge 128$, then
$m \le 2 \sum_{y \in B^1_{2 R_0}(x)} \varphi(y)^2$. -/
theorem latticeL2Sq_le_two_mul_ball_of_isTfdwMinimizer {m : ℝ} {φ : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (x : Fin 3 → ℤ) {R₀ : ℕ} (hR₀ : 4 ≤ R₀)
    (hball : 128 ≤ ∑ y ∈ intL1Ball x R₀, (φ y) ^ 2) :
    m ≤ 2 * ∑ y ∈ intL1Ball x (2 * R₀), (φ y) ^ 2 := by
  obtain ⟨_, hφ_m, _⟩ := isTfdwMinimizer_iff.mp hφ
  let S : ℕ → ℝ := fun r ↦ ∑ y ∈ intL1Ball x r, (φ y) ^ 2
  have hS_nn : ∀ r : ℕ, 0 ≤ S r := fun r ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ≤ S b := fun hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (intL1Ball_mono x hab) fun _ _ _ ↦ sq_nonneg _
  have hdecay : ∀ k : ℕ,
      S (2 ^ (k + 1) * R₀) - S (2 ^ k * R₀) ≤ (1 / 2 : ℝ) ^ k * (S (2 * R₀) - S R₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hqk4 : 4 ≤ 2 ^ k * R₀ := by nlinarith
      have hSqk : 128 ≤ S (2 ^ k * R₀) := hball.trans (hS_mono (by nlinarith))
      have hstep := ball_sum_doubling_step hφ x hqk4
      have hdiff_nn : 0 ≤ S (4 * (2 ^ k * R₀)) - S (2 * (2 ^ k * R₀)) :=
        sub_nonneg.mpr (hS_mono (by omega : 2 * (2 ^ k * R₀) ≤ 4 * (2 ^ k * R₀)))
      have htwo : 2 * (S (4 * (2 ^ k * R₀)) - S (2 * (2 ^ k * R₀))) ≤
          (S (2 ^ k * R₀) / 64) * (S (4 * (2 ^ k * R₀)) - S (2 * (2 ^ k * R₀))) :=
        mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
      calc
        S (2 ^ (k + 1 + 1) * R₀) - S (2 ^ (k + 1) * R₀)
          = S (4 * (2 ^ k * R₀)) - S (2 * (2 ^ k * R₀)) := by
            rw [show 2 ^ (k + 1 + 1) * R₀ = 4 * (2 ^ k * R₀) by ring,
              show 2 ^ (k + 1) * R₀ = 2 * (2 ^ k * R₀) by ring]
        _ ≤ (1 / 2 : ℝ) * (S (2 ^ (k + 1) * R₀) - S (2 ^ k * R₀)) := by
            rw [show 2 ^ (k + 1) * R₀ = 2 * (2 ^ k * R₀) by ring]; linarith
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (S (2 * R₀) - S R₀)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * (S (2 * R₀) - S R₀) := by rw [pow_succ']; ring
  have hpow_bd : ∀ n : ℕ, S (2 ^ n * R₀) ≤ 2 * S (2 * R₀) := fun n ↦ by
    have htele := Finset.sum_range_sub (fun k ↦ S (2 ^ k * R₀)) n
    simp only [pow_zero, one_mul] at htele
    have hsum_le :
        S (2 ^ n * R₀) - S R₀ ≤
          (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) * (S (2 * R₀) - S R₀) := by
      rw [← htele, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hdecay k
    have hgeom : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [sum_half_pow_range]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have h2R₀ : 0 ≤ S (2 * R₀) - S R₀ := sub_nonneg.mpr (hS_mono (by omega))
    nlinarith [hS_nn R₀]
  have hfin : ∀ F : Finset (Fin 3 → ℤ), ∑ y ∈ F, (φ y) ^ 2 ≤ 2 * S (2 * R₀) := by
    intro F
    set M : ℕ := F.sup (intL1Dist x)
    have hM : M ≤ 2 ^ M * R₀ := by have h2 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le; nlinarith
    have hsub : F ⊆ intL1Ball x (2 ^ M * R₀) := fun y hy ↦
      mem_intL1Ball.mpr ((Finset.le_sup (f := intL1Dist x) hy).trans hM)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hpow_bd M)
  rw [← hφ_m, latticeL2Sq_def]
  exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin

end MassConcentrationBound

section LargeMassNonexistence

private lemma coord_cover_intLInfBall_four {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (ha : -(9 * (q : ℤ) + 4) ≤ a ∧ a ≤ 9 * (q : ℤ) + 4) :
    let k : ℤ := (a + (q : ℤ)) / (2 * (q : ℤ) + 1)
    (-4 ≤ k ∧ k ≤ 4) ∧ (a - (2 * (q : ℤ) + 1) * k).natAbs ≤ q := by
  intro k
  let m : ℤ := 2 * (q : ℤ) + 1
  have hm_pos : 0 < m := by omega
  have hmod_nn : 0 ≤ (a + (q : ℤ)) % m := Int.emod_nonneg _ hm_pos.ne'
  have hmod_lt : (a + (q : ℤ)) % m < m := Int.emod_lt_of_pos _ hm_pos
  have hdiv : m * k + (a + (q : ℤ)) % m = a + (q : ℤ) := Int.mul_ediv_add_emod _ _
  have hk_ub : k ≤ 4 := by
    by_contra hnot
    have hk5 : 5 ≤ k := by omega
    nlinarith
  have hk_lb : -4 ≤ k := by
    by_contra hnot
    have hk5 : k ≤ -5 := by omega
    nlinarith
  have herr : (a - m * k).natAbs ≤ q := by
    have h1 : -(q : ℤ) ≤ a - m * k := by linarith
    have h2 : a - m * k ≤ (q : ℤ) := by linarith
    omega
  exact ⟨⟨hk_lb, hk_ub⟩, herr⟩

private lemma intL1Ball_two_mul_subset_biUnion (x : Fin 3 → ℤ) {R₀ : ℕ} (hR₀ : 6 ≤ R₀) :
    let q : ℕ := (R₀ - 1) / 3
    intL1Ball x (2 * R₀) ⊆
      (intLInfBall (0 : Fin 3 → ℤ) 4).biUnion
        (fun k ↦ intL1Ball (x + fun i ↦ (2 * (q : ℤ) + 1) * k i) (R₀ - 1)) := by
  intro q y hy
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hq_reach : 2 * R₀ ≤ 9 * q + 4 := by dsimp [q]; omega
  have hq_sum : 3 * q ≤ R₀ - 1 := by dsimp [q]; omega
  rw [mem_intL1Ball] at hy
  let k : Fin 3 → ℤ := fun i ↦ ((y i - x i) + (q : ℤ)) / (2 * (q : ℤ) + 1)
  have hcoord : ∀ i : Fin 3,
      (-4 ≤ k i ∧ k i ≤ 4) ∧ ((y i - x i) - (2 * (q : ℤ) + 1) * k i).natAbs ≤ q := by
    intro i
    have hi_le : (y i - x i).natAbs ≤ 2 * R₀ := by
      have h1 := Finset.single_le_sum (f := fun j : Fin 3 ↦ (y j - x j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      change (y i - x i).natAbs ≤ intL1Dist y x at h1
      rw [intL1Dist_comm] at h1
      exact h1.trans hy
    exact coord_cover_intLInfBall_four hq (by omega)
  refine Finset.mem_biUnion.mpr ⟨k, mem_intLInfBall.mpr (intLInfDist_le_iff.mpr fun i ↦ ?_), ?_⟩
  · have hi := (hcoord i).1; simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]; omega
  · rw [mem_intL1Ball, intL1Dist_def, intL1Norm_def]
    calc
      ∑ i : Fin 3, ((x i + (2 * (q : ℤ) + 1) * k i) - y i).natAbs
        = ∑ i : Fin 3, ((y i - x i) - (2 * (q : ℤ) + 1) * k i).natAbs :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [show (x i + (2 * (q : ℤ) + 1) * k i) - y i =
              -((y i - x i) - (2 * (q : ℤ) + 1) * k i) by ring, Int.natAbs_neg]
      _ ≤ ∑ _i : Fin 3, q := Finset.sum_le_sum fun i _ ↦ (hcoord i).2
      _ = 3 * q := by simp
      _ ≤ R₀ - 1 := hq_sum

/-- Explicit large-mass nonexistence of discrete TFDW minimizers: no $\varphi : \mathbb{Z}^3 \to
\mathbb{R}$ can minimize `tfdwEnergy` at any mass $m > 186624$. -/
theorem not_isTfdwMinimizer_of_gt {m : ℝ} (hm : 186624 < m) (φ : (Fin 3 → ℤ) → ℝ) :
    ¬ IsTfdwMinimizer m φ := by
  classical
  intro hφ
  obtain ⟨hφ_L2, hφ_m, _⟩ := isTfdwMinimizer_iff.mp hφ
  have hex : ∃ R : ℕ, ∃ z : Fin 3 → ℤ, 128 ≤ ∑ y ∈ intL1Ball z R, (φ y) ^ 2 := by
    have hhas := (memLatticeL2_iff.mp hφ_L2).hasSum
    rw [HasSum, Metric.tendsto_nhds] at hhas
    obtain ⟨S, hS⟩ := (hhas (m - 128) (by linarith)).exists
    refine ⟨S.sup intL1Norm, 0, ?_⟩
    have hS_sub : S ⊆ intL1Ball 0 (S.sup intL1Norm) := fun y hy ↦ by
      rw [mem_intL1Ball, intL1Dist_zero_left]; exact Finset.le_sup (f := intL1Norm) hy
    have hS_le : ∑ y ∈ S, (φ y) ^ 2 ≤ m := by
      rw [← hφ_m, latticeL2Sq_def]
      exact (memLatticeL2_iff.mp hφ_L2).sum_le_tsum S fun _ _ ↦ sq_nonneg _
    rw [Real.dist_eq, abs_sub_comm, ← latticeL2Sq_def, hφ_m,
      abs_of_nonneg (sub_nonneg.mpr hS_le)] at hS
    exact (by linarith : (128 : ℝ) ≤ ∑ y ∈ S, (φ y) ^ 2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _)
  let R₀ : ℕ := Nat.find hex
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ R < R₀, ∀ z : Fin 3 → ℤ, ∑ y ∈ intL1Ball z R, (φ y) ^ 2 < 128 := fun R hR z ↦ by
    by_contra hnot; exact Nat.find_min hex hR ⟨z, not_lt.mp hnot⟩
  have hball5_lt : ∀ z : Fin 3 → ℤ, ∑ y ∈ intL1Ball z 5, (φ y) ^ 2 < 128 := fun z ↦ by
    have hcard5 : (intL1Ball z 5).card = 231 := by
      have h := three_mul_card_intL1Ball_three z 5; omega
    calc
      ∑ y ∈ intL1Ball z 5, (φ y) ^ 2 ≤ ∑ _y ∈ intL1Ball z 5, (64 / 125 : ℝ) :=
        Finset.sum_le_sum fun y _ ↦ sq_le_sixty_four_div_of_isTfdwMinimizer hφ y
      _ = ((intL1Ball z 5).card : ℝ) * (64 / 125 : ℝ) := by simp [nsmul_eq_mul]
      _ = 231 * (64 / 125 : ℝ) := by rw [hcard5]; norm_num
      _ < 128 := by norm_num
  have hR₀6 : 6 ≤ R₀ := by
    by_contra hlt
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg (intL1Ball_mono x (by omega : R₀ ≤ 5))
      fun _ _ _ ↦ sq_nonneg _).trans_lt (hball5_lt x)
    linarith
  have hm_bd := latticeL2Sq_le_two_mul_ball_of_isTfdwMinimizer hφ x (by omega : 4 ≤ R₀) hx
  let q : ℕ := (R₀ - 1) / 3
  let K : Finset (Fin 3 → ℤ) := intLInfBall 0 4
  let B : (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) :=
    fun k ↦ intL1Ball (x + fun i ↦ (2 * (q : ℤ) + 1) * k i) (R₀ - 1)
  have hcov : intL1Ball x (2 * R₀) ⊆ K.biUnion B := intL1Ball_two_mul_subset_biUnion x hR₀6
  have hsum_cov :
      ∑ y ∈ intL1Ball x (2 * R₀), (φ y) ^ 2 ≤ ∑ k ∈ K, ∑ y ∈ B k, (φ y) ^ 2 := by
    calc
      ∑ y ∈ intL1Ball x (2 * R₀), (φ y) ^ 2
        ≤ ∑ y ∈ intL1Ball x (2 * R₀), ∑ k ∈ K, if y ∈ B k then (φ y) ^ 2 else 0 :=
          Finset.sum_le_sum fun y hy ↦ by
            obtain ⟨k, hkK, hyB⟩ := Finset.mem_biUnion.mp (hcov hy)
            have h1 := Finset.single_le_sum (f := fun j ↦ if y ∈ B j then (φ y) ^ 2 else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) hkK
            rwa [ite_eq_left hyB] at h1
      _ = ∑ k ∈ K, ∑ y ∈ intL1Ball x (2 * R₀), if y ∈ B k then (φ y) ^ 2 else 0 := Finset.sum_comm
      _ ≤ ∑ k ∈ K, ∑ y ∈ B k, (φ y) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun y hy ↦ (Finset.mem_filter.mp hy).2) fun _ _ _ ↦ sq_nonneg _
  have hIcc9 : (Finset.Icc (-4 : ℤ) 4).card = 9 := by decide
  have hK_card : K.card = 729 := by
    dsimp [K]
    rw [intLInfBall_def, Fintype.card_piFinset]
    simp only [Pi.zero_apply, zero_sub, zero_add, Nat.cast_ofNat, hIcc9, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hball_small : ∀ k ∈ K, ∑ y ∈ B k, (φ y) ^ 2 ≤ 128 := fun k _ ↦
    (hmin (R₀ - 1) (by omega) (x + fun i ↦ (2 * (q : ℤ) + 1) * k i)).le
  have h2R₀_bd : ∑ y ∈ intL1Ball x (2 * R₀), (φ y) ^ 2 ≤ 729 * 128 := by
    refine hsum_cov.trans ((Finset.sum_le_sum hball_small).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hK_card]; norm_num
  linarith

/-- Nonexistence of minimizers for the discrete TFDW functional at large mass: there exists
$m_0 > 0$ such that for all $m > m_0$, no $\varphi : \mathbb{Z}^3 \to \mathbb{R}$ is a mass-$m$
minimizer. -/
theorem exists_no_tfdwMinimizer_of_large_mass :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ < m → ¬ ∃ φ : (Fin 3 → ℤ) → ℝ, IsTfdwMinimizer m φ :=
  ⟨186624, by norm_num, fun _ hm ⟨φ, hφ⟩ ↦ not_isTfdwMinimizer_of_gt hm φ hφ⟩

end LargeMassNonexistence

end Papers.arxiv_2304_12850
