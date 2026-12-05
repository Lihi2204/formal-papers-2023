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

public import Papers.arxiv_2304_12850.BallCounting
public import Papers.arxiv_2304_12850.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Radial Tent Profile and Small-Mass Upper Bounds for $I_m$

Construction and quantitative estimates for the discrete radial tent test profile $\psi_n$ on
$B^1_n(0) \subset \mathbb{Z}^3$, proving nonpositivity $I_m \le 0$ for all $m \ge 0$ and the
small-mass negative power upper bound $I_m \le -c_0 m^{5/3}$.

## Main declarations

- `Papers.«arxiv-2304.12850».tfdwTentDenom`, `Papers.«arxiv-2304.12850».tfdwTentProfile`,
  `Papers.«arxiv-2304.12850».latticeL2Sq_tfdwTentProfile`,
  `Papers.«arxiv-2304.12850».latticeDirichletEnergy_tfdwTentProfile_le`,
  `Papers.«arxiv-2304.12850».tsum_tfdwTentProfile_rpow_ten_thirds_le`,
  `Papers.«arxiv-2304.12850».tfdwCoulomb_tfdwTentProfile_le`,
  `Papers.«arxiv-2304.12850».tsum_tfdwTentProfile_rpow_eight_thirds_ge`,
  `Papers.«arxiv-2304.12850».tfdwInf_nonpos`,
  `Papers.«arxiv-2304.12850».exists_tfdwInf_le_neg_mul_rpow`:
  radial tent profile on $B^1_n(0) \subset \mathbb{Z}^3$, quantitative energy bounds,
  nonpositivity $I_m \le 0$ for all $m \ge 0$, and negative small-mass bound $I_m \le -c_0 m^{5/3}$.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - `\label{d-2}`, `\label{4-2}`: `Papers.«arxiv-2304.12850».tfdwTentDenom`,
    `Papers.«arxiv-2304.12850».tfdwTentProfile`, `Papers.«arxiv-2304.12850».tfdwInf_nonpos`
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid Filter MeasureTheory SimpleGraph Topology

section TfdwTentProfileAndUpperBounds

/-- Normalization denominator $\sum_{\ell=1}^{n} (n - \ell + 1)^2 (4\ell^2 + 2) + (n + 1)^2$
of the radial tent test profile on $B^1_n(0) \subset \mathbb{Z}^3$. -/
noncomputable def tfdwTentDenom (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) ^ 2 +
    ∑ l ∈ Finset.Icc 1 n, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2)

lemma tfdwTentDenom_def (n : ℕ) :
    tfdwTentDenom n =
      ((n + 1 : ℕ) : ℝ) ^ 2 +
        ∑ l ∈ Finset.Icc 1 n, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) := rfl

@[simp, grind =]
lemma tfdwTentDenom_zero : tfdwTentDenom 0 = 1 := by
  simp [tfdwTentDenom_def]

lemma one_le_tfdwTentDenom (n : ℕ) : 1 ≤ tfdwTentDenom n := by
  rw [tfdwTentDenom_def]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hsum : 0 ≤ ∑ l ∈ Finset.Icc 1 n,
      ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

lemma tfdwTentDenom_pos (n : ℕ) : 0 < tfdwTentDenom n := by
  linarith [one_le_tfdwTentDenom n]

private lemma tent_middle_shell_bounds {n : ℕ} (hn : 4 ≤ n) :
    let S := Finset.Icc (n / 2) (3 * n / 4)
    S ⊆ Finset.Icc 1 n ∧ S ⊆ Finset.range (n + 1) ∧ (n : ℝ) / 4 ≤ (S.card : ℝ) ∧
      ∀ l ∈ S, 1 ≤ l ∧ l ≤ n ∧ (3 : ℝ) * (n : ℝ) / 8 ≤ (l : ℝ) ∧
        (n : ℝ) / 4 ≤ ((n - l + 1 : ℕ) : ℝ) ∧
        (9 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ 4 * (l : ℝ) ^ 2 + 2 := by
  intro S
  have hsub1 : S ⊆ Finset.Icc 1 n := fun l hl ↦ by
    rw [Finset.mem_Icc] at hl ⊢
    omega
  have hsub2 : S ⊆ Finset.range (n + 1) := fun l hl ↦ by
    rw [Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    omega
  have hcard : (n : ℝ) / 4 ≤ (S.card : ℝ) := by
    have hnat : n ≤ 4 * (3 * n / 4 + 1 - n / 2) := by omega
    rw [show S.card = 3 * n / 4 + 1 - n / 2 by simp [S, Nat.card_Icc]]
    have hcast : (n : ℝ) ≤ 4 * ((3 * n / 4 + 1 - n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  refine ⟨hsub1, hsub2, hcard, fun l hl ↦ ?_⟩
  rw [Finset.mem_Icc] at hl
  have h1 : 1 ≤ l := by omega
  have h2 : l ≤ n := by omega
  have h3 : (3 : ℝ) * (n : ℝ) / 8 ≤ (l : ℝ) := by
    have : (3 : ℝ) * (n : ℝ) ≤ 8 * (l : ℝ) := by exact_mod_cast (by omega : 3 * n ≤ 8 * l)
    linarith
  have h4 : (n : ℝ) / 4 ≤ ((n - l + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 4 * ((n - l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n - l + 1))
    linarith
  have h5 : (9 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ 4 * (l : ℝ) ^ 2 + 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg ((l : ℝ) - 3 * (n : ℝ) / 8)]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Lower bound $(n^5 / 128) \le \mathrm{tfdwTentDenom}(n)$ for all $n \ge 4$. -/
theorem tfdwTentDenom_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ 5 / 128 ≤ tfdwTentDenom n := by
  obtain ⟨hsub1, _, hcard, hmem⟩ := tent_middle_shell_bounds hn
  set S := Finset.Icc (n / 2) (3 * n / 4)
  have hterm : ∀ l ∈ S, (9 / 256 : ℝ) * (n : ℝ) ^ 4 ≤
      ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) := fun l hl ↦ by
    obtain ⟨_, _, _, hnl, hl2⟩ := hmem l hl
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (n : ℝ) ^ 2 / 16 ≤ ((n - l + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc
      (9 / 256 : ℝ) * (n : ℝ) ^ 4 = ((n : ℝ) ^ 2 / 16) * ((9 / 16 : ℝ) * (n : ℝ) ^ 2) := by ring
      _ ≤ ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) :=
          mul_le_mul hsq hl2 (by positivity) (sq_nonneg _)
  have hsum : (n : ℝ) ^ 5 / 128 ≤
      ∑ l ∈ Finset.Icc 1 n, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) := by
    calc
      (n : ℝ) ^ 5 / 128 ≤ ((n : ℝ) / 4) * ((9 / 256 : ℝ) * (n : ℝ) ^ 4) := by
          have : 0 ≤ (n : ℝ) ^ 5 := by positivity
          linarith
      _ ≤ (S.card : ℝ) * ((9 / 256 : ℝ) * (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _l ∈ S, ((9 / 256 : ℝ) * (n : ℝ) ^ 4) := by simp [nsmul_eq_mul]
      _ ≤ ∑ l ∈ S, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ l ∈ Finset.Icc 1 n, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity
  rw [tfdwTentDenom_def]
  linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]

/-- Upper bound $\mathrm{tfdwTentDenom}(n) \le 10 n^5$ for all $n \ge 1$. -/
theorem tfdwTentDenom_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    tfdwTentDenom n ≤ 10 * (n : ℝ) ^ 5 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlead : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 5 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := by
      calc
        (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hn3 (sq_nonneg _)
        _ = (n : ℝ) ^ 5 := by ring
    linarith
  have hsum : ∑ l ∈ Finset.Icc 1 n, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) ≤
      6 * (n : ℝ) ^ 5 := by
    have hpt : ∀ l ∈ Finset.Icc 1 n,
        ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) ≤ 6 * (n : ℝ) ^ 4 := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      have hnl : ((n - l + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - l + 1 ≤ n)
      have hl_le : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl.2
      have hnl0 : (0 : ℝ) ≤ ((n - l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      have hsq1 : ((n - l + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hsq2 : 4 * (l : ℝ) ^ 2 + 2 ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
      calc
        ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) ≤ (n : ℝ) ^ 2 * (6 * (n : ℝ) ^ 2) :=
          mul_le_mul hsq1 hsq2 (by positivity) (sq_nonneg _)
        _ = 6 * (n : ℝ) ^ 4 := by ring
    calc
      ∑ l ∈ Finset.Icc 1 n, ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2)
        ≤ ∑ _l ∈ Finset.Icc 1 n, (6 * (n : ℝ) ^ 4) := Finset.sum_le_sum hpt
      _ = ((Finset.Icc 1 n).card : ℝ) * (6 * (n : ℝ) ^ 4) := by simp [nsmul_eq_mul]
      _ = (n : ℝ) * (6 * (n : ℝ) ^ 4) := by simp [Nat.card_Icc]
      _ = 6 * (n : ℝ) ^ 5 := by ring
  rw [tfdwTentDenom_def]
  linarith

/-- Radial tent test profile $\psi_n$ of total $\ell^2$-mass $M$ supported on $B^1_n(0) \subset
\mathbb{Z}^3$: $\psi_n(x) = (n - \|x\|_1 + 1)\sqrt{M / \mathrm{tfdwTentDenom}(n)}$ for
$\|x\|_1 \le n$ and $0$ otherwise. -/
noncomputable def tfdwTentProfile (M : ℝ) (n : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  if intL1Norm x ≤ n then
    ((n - intL1Norm x + 1 : ℕ) : ℝ) * Real.sqrt (M / tfdwTentDenom n)
  else 0

lemma tfdwTentProfile_def (M : ℝ) (n : ℕ) (x : Fin 3 → ℤ) :
    tfdwTentProfile M n x =
      if intL1Norm x ≤ n then
        ((n - intL1Norm x + 1 : ℕ) : ℝ) * Real.sqrt (M / tfdwTentDenom n)
      else 0 := rfl

lemma tfdwTentProfile_nonneg (M : ℝ) (n : ℕ) (x : Fin 3 → ℤ) :
    0 ≤ tfdwTentProfile M n x := by
  rw [tfdwTentProfile_def]
  split_ifs <;> positivity

@[simp, grind =]
lemma tfdwTentProfile_zero_mass (n : ℕ) (x : Fin 3 → ℤ) :
    tfdwTentProfile 0 n x = 0 := by
  simp [tfdwTentProfile_def]

lemma tfdwTentProfile_eq_zero_of_not_mem {M : ℝ} {n : ℕ} {x : Fin 3 → ℤ}
    (hx : x ∉ intL1Ball 0 n) :
    tfdwTentProfile M n x = 0 := by
  rw [mem_intL1Ball, intL1Dist_zero_left] at hx
  rw [tfdwTentProfile_def, ite_eq_right hx]

lemma memLatticeL2_tfdwTentProfile (M : ℝ) (n : ℕ) : MemLatticeL2 (tfdwTentProfile M n) :=
  memLatticeL2_of_finite_support ((intL1Ball 0 n).finite_toSet.subset fun x hx ↦ by
    by_contra hnot
    exact hx (tfdwTentProfile_eq_zero_of_not_mem hnot))

private lemma tfdwTentProfile_le_of_nonneg (M : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Fin 3 → ℤ) :
    tfdwTentProfile M n x ≤ 2 * (n : ℝ) * Real.sqrt (M / tfdwTentDenom n) := by
  rw [tfdwTentProfile_def]
  split_ifs with h
  · have h1 : ((n - intL1Norm x + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : n - intL1Norm x + 1 ≤ 2 * n)
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  · positivity

/-- Exact $\ell^2(\mathbb{Z}^3)$ mass of the tent profile: $\|\psi_n\|_{\ell^2}^2 = M$ for
all $M \ge 0$ and $n \in \mathbb{N}$. -/
theorem latticeL2Sq_tfdwTentProfile {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    latticeL2Sq (tfdwTentProfile M n) = M := by
  rw [latticeL2Sq_def, tsum_eq_sum (s := intL1Ball 0 n) fun x hx ↦ by
    rw [tfdwTentProfile_eq_zero_of_not_mem hx, zero_pow two_ne_zero]]
  rw [sum_intL1Ball_eq_sum_range_intL1Sphere 0 n]
  have hsphere : ∀ l ∈ Finset.range (n + 1),
      ∑ x ∈ intL1Sphere (0 : Fin 3 → ℤ) l, (tfdwTentProfile M n x) ^ 2 =
        ((intL1Sphere (0 : Fin 3 → ℤ) l).card : ℝ) * ((n - l + 1 : ℕ) : ℝ) ^ 2 *
          (M / tfdwTentDenom n) := by
    intro l hl
    rw [Finset.mem_range, Nat.lt_succ_iff] at hl
    have hterm : ∀ x ∈ intL1Sphere (0 : Fin 3 → ℤ) l,
        (tfdwTentProfile M n x) ^ 2 = ((n - l + 1 : ℕ) : ℝ) ^ 2 * (M / tfdwTentDenom n) := by
      intro x hx
      rw [mem_intL1Sphere, intL1Dist_zero_left] at hx
      rw [tfdwTentProfile_def, ite_eq_left (hx.symm ▸ hl), hx, mul_pow,
        Real.sq_sqrt (div_nonneg hM (tfdwTentDenom_pos n).le)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hsphere, Finset.sum_range_succ']
  have hIcc : ∑ k ∈ Finset.range n, ((intL1Sphere (0 : Fin 3 → ℤ) (k + 1)).card : ℝ) *
        ((n - (k + 1) + 1 : ℕ) : ℝ) ^ 2 * (M / tfdwTentDenom n) =
      ∑ l ∈ Finset.Icc 1 n,
        ((n - l + 1 : ℕ) : ℝ) ^ 2 * (4 * (l : ℝ) ^ 2 + 2) * (M / tfdwTentDenom n) := by
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun l ↦ l - 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
      (fun k hk ↦ by simp)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; omega)
      (fun k hk ↦ ?_)
    rw [card_intL1Sphere_three 0 (Nat.succ_pos k)]
    push_cast
    ring
  have h0 : ((intL1Sphere (0 : Fin 3 → ℤ) 0).card : ℝ) * ((n - 0 + 1 : ℕ) : ℝ) ^ 2 *
      (M / tfdwTentDenom n) = ((n + 1 : ℕ) : ℝ) ^ 2 * (M / tfdwTentDenom n) := by
    rw [intL1Sphere_zero, Finset.card_singleton]
    simp
  rw [hIcc, h0, ← Finset.sum_mul, add_comm, ← add_mul, ← tfdwTentDenom_def]
  exact mul_div_cancel₀ M (tfdwTentDenom_pos n).ne'

/-- Upper bound $\mathcal{E}(\psi_n) \le C_1 M / n^2$ on the discrete Dirichlet energy of the
tent profile for $M \ge 0$ and $n \ge 4$. -/
theorem latticeDirichletEnergy_tfdwTentProfile_le :
    ∃ C₁ > 0, ∀ M ≥ 0, ∀ n : ℕ, 4 ≤ n →
      latticeDirichletEnergy (tfdwTentProfile M n) ≤ C₁ * M / (n : ℝ) ^ 2 := by
  refine ⟨9600, by norm_num, fun M hM n hn ↦ ?_⟩
  have hadj_step : ∀ {x y : Fin 3 → ℤ}, (intLatticeGraph 3).Adj x y →
      (tfdwTentProfile M n y - tfdwTentProfile M n x) ^ 2 ≤ M / tfdwTentDenom n := by
    intro x y hadj
    have hstep : ∀ r : ℕ,
        ((if r + 1 ≤ n then ((n - (r + 1) + 1 : ℕ) : ℝ) * Real.sqrt (M / tfdwTentDenom n) else 0) -
         (if r ≤ n then ((n - r + 1 : ℕ) : ℝ) * Real.sqrt (M / tfdwTentDenom n) else 0)) ^ 2 ≤
          M / tfdwTentDenom n := fun r ↦ by
      have hsq : (Real.sqrt (M / tfdwTentDenom n)) ^ 2 = M / tfdwTentDenom n :=
        Real.sq_sqrt (div_nonneg hM (tfdwTentDenom_pos n).le)
      by_cases h1 : r + 1 ≤ n
      · have h0 : r ≤ n := by omega
        rw [ite_eq_left h1, ite_eq_left h0]
        have hdiff : ((n - (r + 1) + 1 : ℕ) : ℝ) - ((n - r + 1 : ℕ) : ℝ) = -1 := by
          have : ((n - (r + 1) + 1 : ℕ) : ℝ) + 1 = ((n - r + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n - (r + 1) + 1 + 1 = n - r + 1)
          linarith
        rw [← sub_mul, hdiff, neg_one_mul, neg_sq, hsq]
      · by_cases h0 : r ≤ n
        · have hr : r = n := by omega
          subst hr
          rw [ite_eq_right h1, ite_eq_left h0]
          simp [hsq]
        · rw [ite_eq_right h1, ite_eq_right h0, sub_zero, zero_pow two_ne_zero]
          exact div_nonneg hM (tfdwTentDenom_pos n).le
    have h1 := abs_intL1Dist_sub_eq_one_of_adj 0 hadj
    rw [intL1Dist_zero_left, intL1Dist_zero_left, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h1
    rcases h1 with h1 | h1
    · rw [tfdwTentProfile_def, tfdwTentProfile_def, show intL1Norm x = intL1Norm y + 1 by omega,
        ← neg_sub, neg_sq]
      exact hstep (intL1Norm y)
    · rw [tfdwTentProfile_def, tfdwTentProfile_def, show intL1Norm y = intL1Norm x + 1 by omega]
      exact hstep (intL1Norm x)
  have hgrad_zero : ∀ x : Fin 3 → ℤ, x ∉ intL1Ball 0 (n + 1) →
      latticeGradSq (tfdwTentProfile M n) x = 0 := by
    intro x hx
    rw [mem_intL1Ball, intL1Dist_zero_left, not_le] at hx
    rw [latticeGradSq_eq_sum]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have h1 := abs_intL1Dist_sub_eq_one_of_adj 0 (mem_intLatticeNeighbors.mp hy)
    rw [intL1Dist_zero_left, intL1Dist_zero_left, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h1
    have hx' : x ∉ intL1Ball 0 n := by rw [mem_intL1Ball, intL1Dist_zero_left]; omega
    have hy' : y ∉ intL1Ball 0 n := by
      rw [mem_intL1Ball, intL1Dist_zero_left]
      rcases h1 with h1 | h1 <;> omega
    rw [tfdwTentProfile_eq_zero_of_not_mem hx', tfdwTentProfile_eq_zero_of_not_mem hy']
    norm_num
  have hgrad_le : ∀ x : Fin 3 → ℤ,
      latticeGradSq (tfdwTentProfile M n) x ≤ 3 * (M / tfdwTentDenom n) := fun x ↦ by
    rw [latticeGradSq_eq_sum]
    calc
      ∑ y ∈ intLatticeNeighbors x, (1 / 2 : ℝ) * (tfdwTentProfile M n y - tfdwTentProfile M n x) ^ 2
        ≤ ∑ _y ∈ intLatticeNeighbors x, (1 / 2 : ℝ) * (M / tfdwTentDenom n) :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
            (hadj_step (mem_intLatticeNeighbors.mp hy)) (by norm_num)
      _ = 3 * (M / tfdwTentDenom n) := by
          rw [Finset.sum_const, card_intLatticeNeighbors, nsmul_eq_mul]
          ring
  have hcard : 3 * ((intL1Ball (0 : Fin 3 → ℤ) (n + 1)).card : ℝ) ≤ 75 * (n : ℝ) ^ 3 := by
    have hvol : 3 * ((intL1Ball (0 : Fin 3 → ℤ) (n + 1)).card : ℝ) =
        4 * ((n + 1 : ℕ) : ℝ) ^ 3 + 6 * ((n + 1 : ℕ) : ℝ) ^ 2 +
          8 * ((n + 1 : ℕ) : ℝ) + 3 := by
      exact_mod_cast three_mul_card_intL1Ball_three 0 (n + 1)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnp0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have h3 : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ hnp0 h2n 3
        _ = 8 * (n : ℝ) ^ 3 := by ring
    have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 3 := by
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have h2n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have h13 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by linarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    latticeDirichletEnergy (tfdwTentProfile M n)
      = ∑ x ∈ intL1Ball 0 (n + 1), latticeGradSq (tfdwTentProfile M n) x := by
        rw [latticeDirichletEnergy_def, tsum_eq_sum hgrad_zero]
    _ ≤ ∑ _x ∈ intL1Ball 0 (n + 1), 3 * (M / tfdwTentDenom n) :=
        Finset.sum_le_sum fun x _ ↦ hgrad_le x
    _ = (3 * ((intL1Ball (0 : Fin 3 → ℤ) (n + 1)).card : ℝ)) * (M / tfdwTentDenom n) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (75 * (n : ℝ) ^ 3) * (M / ((n : ℝ) ^ 5 / 128)) :=
        mul_le_mul hcard
          (div_le_div_of_nonneg_left hM (by positivity) (tfdwTentDenom_lower_bound hn))
          (div_nonneg hM (tfdwTentDenom_pos n).le) (by positivity)
    _ = 9600 * M / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring

private lemma tsum_tfdwTentProfile_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ M ≥ 0, ∀ n : ℕ, 4 ≤ n →
      ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ p ≤
        C * M ^ (p / 2) * (n : ℝ) ^ (3 + p - 5 * p / 2) := by
  refine ⟨7 * (2 : ℝ) ^ p * (128 : ℝ) ^ (p / 2), by positivity, fun M hM n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : 1 ≤ n := by omega
  have hcard : ((intL1Ball (0 : Fin 3 → ℤ) n).card : ℝ) ≤ 7 * (n : ℝ) ^ 3 := by
    have hvol : 3 * ((intL1Ball (0 : Fin 3 → ℤ) n).card : ℝ) =
        4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 3 := by
      exact_mod_cast three_mul_card_intL1Ball_three 0 n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
    nlinarith
  have hd2 : (Real.sqrt (M / tfdwTentDenom n)) ^ 2 ≤ 128 * M / (n : ℝ) ^ 5 := by
    rw [Real.sq_sqrt (div_nonneg hM (tfdwTentDenom_pos n).le)]
    calc
      M / tfdwTentDenom n ≤ M / ((n : ℝ) ^ 5 / 128) :=
        div_le_div_of_nonneg_left hM (by positivity) (tfdwTentDenom_lower_bound hn)
      _ = 128 * M / (n : ℝ) ^ 5 := by ring
  have hdp : (Real.sqrt (M / tfdwTentDenom n)) ^ p ≤
      (128 : ℝ) ^ (p / 2) * M ^ (p / 2) * (n : ℝ) ^ (-(5 * p / 2)) := by
    have h0 : (Real.sqrt (M / tfdwTentDenom n)) ^ p =
        ((Real.sqrt (M / tfdwTentDenom n)) ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast (Real.sqrt _) 2, ← Real.rpow_mul (Real.sqrt_nonneg _)]
      congr 1; ring
    rw [h0]
    calc
      ((Real.sqrt (M / tfdwTentDenom n)) ^ 2) ^ (p / 2)
        ≤ (128 * M / (n : ℝ) ^ 5) ^ (p / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) hd2 (by positivity)
      _ = ((128 * M) * ((n : ℝ) ^ 5)⁻¹) ^ (p / 2) := by rw [div_eq_mul_inv]
      _ = (128 * M) ^ (p / 2) * (((n : ℝ) ^ 5)⁻¹) ^ (p / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (128 : ℝ) ^ (p / 2) * M ^ (p / 2) * (n : ℝ) ^ (-(5 * p / 2)) := by
          rw [Real.mul_rpow (by norm_num) hM, ← Real.rpow_natCast (n : ℝ) 5,
            ← Real.rpow_neg hn_pos.le, ← Real.rpow_mul hn_pos.le]
          ring_nf
  have htsum_eq : ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ p =
      ∑ x ∈ intL1Ball 0 n, (tfdwTentProfile M n x) ^ p := by
    rw [tsum_eq_sum (s := intL1Ball 0 n)]
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_nonneg (tfdwTentProfile_nonneg M n x)]
    · intro x hx
      rw [tfdwTentProfile_eq_zero_of_not_mem hx, abs_zero, Real.zero_rpow hp.ne']
  have hpt : ∀ x ∈ intL1Ball 0 n, (tfdwTentProfile M n x) ^ p ≤
      (2 : ℝ) ^ p * (n : ℝ) ^ p * (Real.sqrt (M / tfdwTentDenom n)) ^ p := fun x _ ↦ by
    calc
      (tfdwTentProfile M n x) ^ p
        ≤ (2 * (n : ℝ) * Real.sqrt (M / tfdwTentDenom n)) ^ p :=
          Real.rpow_le_rpow (tfdwTentProfile_nonneg M n x)
            (tfdwTentProfile_le_of_nonneg M h1n x) hp.le
      _ = (2 * (n : ℝ)) ^ p * (Real.sqrt (M / tfdwTentDenom n)) ^ p :=
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)
      _ = (2 : ℝ) ^ p * (n : ℝ) ^ p * (Real.sqrt (M / tfdwTentDenom n)) ^ p := by
          rw [Real.mul_rpow (by norm_num) hn_pos.le]
  calc
    ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ p
      = ∑ x ∈ intL1Ball 0 n, (tfdwTentProfile M n x) ^ p := htsum_eq
    _ ≤ ∑ _x ∈ intL1Ball 0 n,
          ((2 : ℝ) ^ p * (n : ℝ) ^ p * (Real.sqrt (M / tfdwTentDenom n)) ^ p) :=
        Finset.sum_le_sum hpt
    _ = ((intL1Ball (0 : Fin 3 → ℤ) n).card : ℝ) *
          ((2 : ℝ) ^ p * (n : ℝ) ^ p * (Real.sqrt (M / tfdwTentDenom n)) ^ p) := by
        simp [nsmul_eq_mul]
    _ ≤ (7 * (n : ℝ) ^ 3) *
          ((2 : ℝ) ^ p * (n : ℝ) ^ p *
            ((128 : ℝ) ^ (p / 2) * M ^ (p / 2) * (n : ℝ) ^ (-(5 * p / 2)))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hdp (by positivity))
          (by positivity) (by positivity)
    _ = 7 * (2 : ℝ) ^ p * (128 : ℝ) ^ (p / 2) * M ^ (p / 2) *
          ((n : ℝ) ^ 3 * (n : ℝ) ^ p * (n : ℝ) ^ (-(5 * p / 2))) := by ring
    _ = 7 * (2 : ℝ) ^ p * (128 : ℝ) ^ (p / 2) * M ^ (p / 2) *
          (n : ℝ) ^ (3 + p - 5 * p / 2) := by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        ring_nf

/-- Upper bound $\sum_{x} |\psi_n(x)|^{10/3} \le C_2 M^{5/3} / n^2$ for $M \ge 0$ and $n \ge 4$. -/
theorem tsum_tfdwTentProfile_rpow_ten_thirds_le :
    ∃ C₂ > 0, ∀ M ≥ 0, ∀ n : ℕ, 4 ≤ n →
      ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (10 / 3 : ℝ) ≤
        C₂ * M ^ (5 / 3 : ℝ) / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := tsum_tfdwTentProfile_rpow_le (p := 10 / 3) (by norm_num)
  refine ⟨C, hC, fun M hM n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := hbd M hM n hn
  have hexp : (n : ℝ) ^ (3 + (10 / 3 : ℝ) - 5 * (10 / 3 : ℝ) / 2) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [show 3 + (10 / 3 : ℝ) - 5 * (10 / 3 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  rw [hexp, show (10 / 3 : ℝ) / 2 = 5 / 3 by norm_num, ← div_eq_mul_inv] at h
  exact h

/-- Upper bound $D(\psi_n, \psi_n) \le C_3 M^2 / n$ on the discrete Coulomb interaction of the
tent profile for $M \ge 0$ and $n \ge 4$. -/
theorem tfdwCoulomb_tfdwTentProfile_le :
    ∃ C₃ > 0, ∀ M ≥ 0, ∀ n : ℕ, 4 ≤ n →
      tfdwCoulomb (tfdwTentProfile M n) (tfdwTentProfile M n) ≤ C₃ * M ^ 2 / (n : ℝ) := by
  obtain ⟨Ch, hCh, hHLS⟩ := discrete_hardy_littlewood_sobolev (N := 3) (α := 2)
    (r := 6 / 5) (s := 6 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C, hC, hbd⟩ := tsum_tfdwTentProfile_rpow_le (p := 12 / 5) (by norm_num)
  refine ⟨Ch * C ^ (5 / 3 : ℝ), mul_pos hCh (Real.rpow_pos_of_pos hC _), fun M hM n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h12 : Summable (fun x : Fin 3 → ℤ ↦ |tfdwTentProfile M n x| ^ (12 / 5 : ℝ)) :=
    summable_abs_rpow_of_memLatticeL2 (memLatticeL2_tfdwTentProfile M n) (by norm_num)
  have heq_pt : ∀ x : Fin 3 → ℤ,
      |(tfdwTentProfile M n x) ^ 2| ^ (6 / 5 : ℝ) = |tfdwTentProfile M n x| ^ (12 / 5 : ℝ) :=
    fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg (tfdwTentProfile M n x)), ← sq_abs,
        ← Real.rpow_natCast |tfdwTentProfile M n x| 2, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
  have hf : Summable (fun x : Fin 3 → ℤ ↦ |(tfdwTentProfile M n x) ^ 2| ^ (6 / 5 : ℝ)) :=
    h12.congr fun x ↦ (heq_pt x).symm
  have hres := hHLS (fun x ↦ (tfdwTentProfile M n x) ^ 2) (fun x ↦ (tfdwTentProfile M n x) ^ 2)
    hf hf
  have hle_hls : tfdwCoulomb (tfdwTentProfile M n) (tfdwTentProfile M n) ≤
      Ch * (∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
    have hbd_coul := hres.2.2.2
    rw [← tfdwCoulomb_eq_discreteL1RieszSum, abs_of_nonneg (tfdwCoulomb_nonneg _ _),
      tsum_congr heq_pt] at hbd_coul
    set S : ℝ := ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (12 / 5 : ℝ)
    have hS : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hexp_mul : S ^ (1 / (6 / 5 : ℝ)) * S ^ (1 / (6 / 5 : ℝ)) = S ^ (5 / 3 : ℝ) := by
      rcases hS.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
      · rw [← Real.rpow_add hpos]
        congr 1; norm_num
    calc
      tfdwCoulomb (tfdwTentProfile M n) (tfdwTentProfile M n)
        ≤ Ch * S ^ (1 / (6 / 5 : ℝ)) * S ^ (1 / (6 / 5 : ℝ)) := hbd_coul
      _ = Ch * (S ^ (1 / (6 / 5 : ℝ)) * S ^ (1 / (6 / 5 : ℝ))) := by ring
      _ = Ch * S ^ (5 / 3 : ℝ) := by rw [hexp_mul]
  have h12_bd := hbd M hM n hn
  norm_num at h12_bd
  have hpow := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    h12_bd (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, ← Real.rpow_mul hn_pos.le] at hpow
  norm_num at hpow
  rw [Real.rpow_neg hn_pos.le, Real.rpow_one] at hpow
  calc
    tfdwCoulomb (tfdwTentProfile M n) (tfdwTentProfile M n)
      ≤ Ch * (∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) := hle_hls
    _ ≤ Ch * (C ^ (5 / 3 : ℝ) * M ^ 2 * (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hpow hCh.le
    _ = Ch * C ^ (5 / 3 : ℝ) * M ^ 2 / (n : ℝ) := by ring

/-- Lower bound $c_4 M^{4/3} / n \le \sum_{x} |\psi_n(x)|^{8/3}$ for $M \ge 0$ and $n \ge 4$. -/
theorem tsum_tfdwTentProfile_rpow_eight_thirds_ge :
    ∃ c₄ > 0, ∀ M ≥ 0, ∀ n : ℕ, 4 ≤ n →
      c₄ * M ^ (4 / 3 : ℝ) / (n : ℝ) ≤
        ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (8 / 3 : ℝ) := by
  refine ⟨(9 / 64 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (10 : ℝ) ^ (-(4 / 3 : ℝ)), by positivity,
    fun M hM n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : 1 ≤ n := by omega
  obtain ⟨_, hsub2, hcard, hmem⟩ := tent_middle_shell_bounds hn
  set S := Finset.Icc (n / 2) (3 * n / 4)
  have hd2 : M / (10 * (n : ℝ) ^ 5) ≤ (Real.sqrt (M / tfdwTentDenom n)) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hM (tfdwTentDenom_pos n).le)]
    exact div_le_div_of_nonneg_left hM (tfdwTentDenom_pos n) (tfdwTentDenom_upper_bound h1n)
  have hd_rpow : (10 : ℝ) ^ (-(4 / 3 : ℝ)) * M ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ)) ≤
      (Real.sqrt (M / tfdwTentDenom n)) ^ (8 / 3 : ℝ) := by
    have h0 : (Real.sqrt (M / tfdwTentDenom n)) ^ (8 / 3 : ℝ) =
        ((Real.sqrt (M / tfdwTentDenom n)) ^ 2) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (Real.sqrt _) 2, ← Real.rpow_mul (Real.sqrt_nonneg _)]
      norm_num
    have hlhs : (10 : ℝ) ^ (-(4 / 3 : ℝ)) * M ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ)) =
        (M / (10 * (n : ℝ) ^ 5)) ^ (4 / 3 : ℝ) := by
      symm
      calc
        (M / (10 * (n : ℝ) ^ 5)) ^ (4 / 3 : ℝ)
          = (M * (10 * (n : ℝ) ^ 5)⁻¹) ^ (4 / 3 : ℝ) := by rw [div_eq_mul_inv]
        _ = M ^ (4 / 3 : ℝ) * ((10 * (n : ℝ) ^ 5)⁻¹) ^ (4 / 3 : ℝ) :=
            Real.mul_rpow hM (by positivity)
        _ = M ^ (4 / 3 : ℝ) * ((10 : ℝ) ^ (4 / 3 : ℝ) * ((n : ℝ) ^ 5) ^ (4 / 3 : ℝ))⁻¹ := by
            rw [Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
        _ = (10 : ℝ) ^ (-(4 / 3 : ℝ)) * M ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ)) := by
            rw [mul_inv, ← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hn_pos.le]
            norm_num; ring
    rw [h0, hlhs]
    exact Real.rpow_le_rpow (by positivity) hd2 (by norm_num)
  have htsum_ge : ∑ l ∈ S, ∑ x ∈ intL1Sphere (0 : Fin 3 → ℤ) l,
        (tfdwTentProfile M n x) ^ (8 / 3 : ℝ) ≤
      ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (8 / 3 : ℝ) := by
    have htsum_eq : ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (8 / 3 : ℝ) =
        ∑ x ∈ intL1Ball 0 n, (tfdwTentProfile M n x) ^ (8 / 3 : ℝ) := by
      rw [tsum_eq_sum (s := intL1Ball 0 n)]
      · exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_nonneg (tfdwTentProfile_nonneg M n x)]
      · intro x hx
        rw [tfdwTentProfile_eq_zero_of_not_mem hx, abs_zero, Real.zero_rpow (by norm_num)]
    rw [htsum_eq, sum_intL1Ball_eq_sum_range_intL1Sphere 0 n]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (tfdwTentProfile_nonneg M n _) _
  have hshell : ∀ l ∈ S,
      ((9 / 16 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (14 / 3 : ℝ)) *
          (Real.sqrt (M / tfdwTentDenom n)) ^ (8 / 3 : ℝ) ≤
        ∑ x ∈ intL1Sphere (0 : Fin 3 → ℤ) l, (tfdwTentProfile M n x) ^ (8 / 3 : ℝ) := fun l hl ↦ by
    obtain ⟨hl1, hln, _, hnl, hl2⟩ := hmem l hl
    have hterm : ∀ x ∈ intL1Sphere (0 : Fin 3 → ℤ) l,
        (tfdwTentProfile M n x) ^ (8 / 3 : ℝ) =
          ((n - l + 1 : ℕ) : ℝ) ^ (8 / 3 : ℝ) *
            (Real.sqrt (M / tfdwTentDenom n)) ^ (8 / 3 : ℝ) := fun x hx ↦ by
      rw [mem_intL1Sphere, intL1Dist_zero_left] at hx
      rw [tfdwTentProfile_def, ite_eq_left (hx.symm ▸ hln), hx,
        Real.mul_rpow (Nat.cast_nonneg _) (Real.sqrt_nonneg _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_intL1Sphere_three 0 hl1, nsmul_eq_mul,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hnl_rpow : (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ) ≤
        ((n - l + 1 : ℕ) : ℝ) ^ (8 / 3 : ℝ) := by
      have hdiv : ((n : ℝ) / 4) ^ (8 / 3 : ℝ) =
          (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ) := by
        rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), mul_comm]
      rw [← hdiv]
      exact Real.rpow_le_rpow (by positivity) hnl (by norm_num)
    have hcard_r : (9 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ ((4 * l ^ 2 + 2 : ℕ) : ℝ) := by
      push_cast; exact hl2
    calc
      (9 / 16 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (14 / 3 : ℝ)
        = (9 / 16 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) *
            ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (8 / 3 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, show (2 : ℝ) + 8 / 3 = 14 / 3 by norm_num]
      _ = ((9 / 16 : ℝ) * (n : ℝ) ^ 2) * ((4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (8 / 3 : ℝ)) := by
          rw [Real.rpow_two (n : ℝ)]; ring
      _ ≤ ((4 * l ^ 2 + 2 : ℕ) : ℝ) * ((n - l + 1 : ℕ) : ℝ) ^ (8 / 3 : ℝ) :=
          mul_le_mul hcard_r hnl_rpow (by positivity) (by positivity)
  have hexp : (n : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ)) = (n : ℝ)⁻¹ := by
    calc
      (n : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ)) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
  calc
    (9 / 64 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (10 : ℝ) ^ (-(4 / 3 : ℝ)) * M ^ (4 / 3 : ℝ) /
        (n : ℝ)
      = ((n : ℝ) / 4) * ((9 / 16 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (14 / 3 : ℝ)) *
          ((10 : ℝ) ^ (-(4 / 3 : ℝ)) * M ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(20 / 3 : ℝ))) := by
        rw [div_eq_mul_inv, ← hexp]; ring
    _ ≤ (S.card : ℝ) * ((9 / 16 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (14 / 3 : ℝ)) *
          (Real.sqrt (M / tfdwTentDenom n)) ^ (8 / 3 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcard (by positivity)) hd_rpow (by positivity)
          (by positivity)
    _ = ∑ _l ∈ S, ((9 / 16 : ℝ) * (4 : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ (14 / 3 : ℝ)) *
          (Real.sqrt (M / tfdwTentDenom n)) ^ (8 / 3 : ℝ) := by
        simp [nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ l ∈ S, ∑ x ∈ intL1Sphere (0 : Fin 3 → ℤ) l,
          (tfdwTentProfile M n x) ^ (8 / 3 : ℝ) :=
        Finset.sum_le_sum hshell
    _ ≤ ∑' x : Fin 3 → ℤ, |tfdwTentProfile M n x| ^ (8 / 3 : ℝ) := htsum_ge

/-- Nonpositivity of the mass-constrained TFDW infimum: $I_m \le 0$ for all $m \ge 0$. -/
theorem tfdwInf_nonpos {m : ℝ} (hm : 0 ≤ m) : tfdwInf m ≤ 0 := by
  obtain ⟨C₁, _, h₁⟩ := latticeDirichletEnergy_tfdwTentProfile_le
  obtain ⟨C₂, _, h₂⟩ := tsum_tfdwTentProfile_rpow_ten_thirds_le
  obtain ⟨C₃, _, h₃⟩ := tfdwCoulomb_tfdwTentProfile_le
  have hbound : ∀ n : ℕ, 4 ≤ n → tfdwInf m ≤
      C₁ * m / (n : ℝ) ^ 2 + C₂ * m ^ (5 / 3 : ℝ) / (n : ℝ) ^ 2 + C₃ * m ^ 2 / (n : ℝ) := by
    intro n hn
    have hinf := tfdwInf_le_of_mem (memLatticeL2_tfdwTentProfile m n)
      (latticeL2Sq_tfdwTentProfile hm n)
    have hE : tfdwEnergy (tfdwTentProfile m n) ≤
        C₁ * m / (n : ℝ) ^ 2 + C₂ * m ^ (5 / 3 : ℝ) / (n : ℝ) ^ 2 + C₃ * m ^ 2 / (n : ℝ) := by
      rw [tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub (memLatticeL2_tfdwTentProfile m n)]
      have h8 : 0 ≤ ∑' x : Fin 3 → ℤ, |tfdwTentProfile m n x| ^ (8 / 3 : ℝ) :=
        tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      linarith [h₁ m hm n hn, h₂ m hm n hn, h₃ m hm n hn]
    exact hinf.trans hE
  have hlim : Tendsto (fun n : ℕ ↦
      C₁ * m / (n : ℝ) ^ 2 + C₂ * m ^ (5 / 3 : ℝ) / (n : ℝ) ^ 2 + C₃ * m ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
    have hn_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hn2_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn_top
    simpa using ((tendsto_const_nhds.div_atTop hn2_top).add
      (tendsto_const_nhds.div_atTop hn2_top)).add (tendsto_const_nhds.div_atTop hn_top)
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨4, hbound⟩)

/-- Small-mass negative power bound for `tfdwInf`: there exist $m_a > 0$ and
$c_0 > 0$ such that $I_m \le -c_0 m^{5/3}$ for all $0 < m \le m_a$. -/
theorem exists_tfdwInf_le_neg_mul_rpow :
    ∃ m_a c₀ : ℝ, 0 < m_a ∧ 0 < c₀ ∧ ∀ m : ℝ, 0 < m → m ≤ m_a →
      tfdwInf m ≤ -c₀ * m ^ (5 / 3 : ℝ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := latticeDirichletEnergy_tfdwTentProfile_le
  obtain ⟨C₂, hC₂, h₂⟩ := tsum_tfdwTentProfile_rpow_ten_thirds_le
  obtain ⟨C₃, hC₃, h₃⟩ := tfdwCoulomb_tfdwTentProfile_le
  obtain ⟨c₄, hc₄, h₄⟩ := tsum_tfdwTentProfile_rpow_eight_thirds_ge
  set K : ℝ := 4 * C₁ / c₄
  have hK : 0 < K := by positivity
  set t₀ : ℝ := min (K / 4) (min (Real.sqrt (c₄ * K / (16 * C₂))) (Real.sqrt (c₄ / (16 * C₃))))
  have ht₀ : 0 < t₀ := lt_min (by positivity)
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  set m_a : ℝ := t₀ ^ 3
  set c₀ : ℝ := c₄ / (8 * K)
  refine ⟨m_a, c₀, by positivity, by positivity, fun m hm hmm ↦ ?_⟩
  set s : ℝ := m ^ (1 / 3 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hm _
  have hpow : ∀ k : ℕ, m ^ ((k : ℝ) / 3) = s ^ k := fun k ↦ by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; congr 1; ring
  have hm_s : m = s ^ 3 := by have h3 := hpow 3; norm_num at h3; exact h3
  have hm43 : m ^ (4 / 3 : ℝ) = s ^ 4 := by simpa using hpow 4
  have hm53 : m ^ (5 / 3 : ℝ) = s ^ 5 := by simpa using hpow 5
  have hs_le : s ≤ t₀ := by
    have hma3 : m_a ^ (1 / 3 : ℝ) = t₀ := by
      dsimp [m_a]; rw [← Real.rpow_natCast t₀ 3, ← Real.rpow_mul ht₀.le]; norm_num
    exact (Real.rpow_le_rpow hm.le hmm (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq hma3
  set n : ℕ := Nat.ceil (K / s)
  have hKs_ge4 : 4 ≤ K / s := (le_div_iff₀ hs).mpr (by linarith [hs_le.trans (min_le_left _ _)])
  have hn_ge : K / s ≤ (n : ℝ) := Nat.le_ceil _
  have hn4 : 4 ≤ n := by exact_mod_cast (hKs_ge4.trans hn_ge)
  have hn_le : (n : ℝ) ≤ 2 * K / s := by
    have hceil : (n : ℝ) < K / s + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [show 2 * K / s = K / s + K / s by ring]
  have hs2_2 : s ^ 2 ≤ c₄ * K / (16 * C₂) := by
    have h1 : t₀ ≤ Real.sqrt (c₄ * K / (16 * C₂)) := (min_le_right _ _).trans (min_le_left _ _)
    exact (pow_le_pow_left₀ hs.le (hs_le.trans h1) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hs2_3 : s ^ 2 ≤ c₄ / (16 * C₃) := by
    have h1 : t₀ ≤ Real.sqrt (c₄ / (16 * C₃)) := (min_le_right _ _).trans (min_le_right _ _)
    exact (pow_le_pow_left₀ hs.le (hs_le.trans h1) 2).trans_eq (Real.sq_sqrt (by positivity))
  have ht1 : C₁ * m / (n : ℝ) ^ 2 ≤ c₄ / (4 * K) * s ^ 5 := by
    calc
      C₁ * m / (n : ℝ) ^ 2 ≤ C₁ * s ^ 3 / (K / s) ^ 2 := by
        rw [← hm_s]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hn_ge 2)
      _ = c₄ / (4 * K) * s ^ 5 := by dsimp [K]; field_simp [hC₁.ne', hc₄.ne', hs.ne']
  have ht2 : C₂ * m ^ (5 / 3 : ℝ) / (n : ℝ) ^ 2 ≤ c₄ / (16 * K) * s ^ 5 := by
    calc
      C₂ * m ^ (5 / 3 : ℝ) / (n : ℝ) ^ 2 ≤ C₂ * s ^ 5 / (K / s) ^ 2 := by
        rw [← hm53]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hn_ge 2)
      _ = (C₂ / K ^ 2 * s ^ 2) * s ^ 5 := by field_simp [hK.ne', hs.ne']
      _ ≤ (C₂ / K ^ 2 * (c₄ * K / (16 * C₂))) * s ^ 5 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs2_2 (by positivity)) (by positivity)
      _ = c₄ / (16 * K) * s ^ 5 := by field_simp [hK.ne', hC₂.ne']
  have ht3 : C₃ * m ^ 2 / (n : ℝ) ≤ c₄ / (16 * K) * s ^ 5 := by
    calc
      C₃ * m ^ 2 / (n : ℝ) ≤ C₃ * (s ^ 3) ^ 2 / (K / s) := by
        rw [← hm_s]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn_ge
      _ = (C₃ / K * s ^ 2) * s ^ 5 := by field_simp [hK.ne', hs.ne']
      _ ≤ (C₃ / K * (c₄ / (16 * C₃))) * s ^ 5 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs2_3 (by positivity)) (by positivity)
      _ = c₄ / (16 * K) * s ^ 5 := by field_simp [hK.ne', hC₃.ne']
  have ht4 : c₄ / (2 * K) * s ^ 5 ≤ c₄ * m ^ (4 / 3 : ℝ) / (n : ℝ) := by
    calc
      c₄ / (2 * K) * s ^ 5 = c₄ * s ^ 4 / (2 * K / s) := by field_simp [hK.ne', hs.ne']
      _ ≤ c₄ * m ^ (4 / 3 : ℝ) / (n : ℝ) := by
          rw [← hm43]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn_le
  have hinf := tfdwInf_le_of_mem (memLatticeL2_tfdwTentProfile m n)
    (latticeL2Sq_tfdwTentProfile hm.le n)
  have hE : tfdwEnergy (tfdwTentProfile m n) ≤ -c₀ * m ^ (5 / 3 : ℝ) := by
    rw [tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub (memLatticeL2_tfdwTentProfile m n)]
    have hb1 := h₁ m hm.le n hn4
    have hb2 := h₂ m hm.le n hn4
    have hb3 := h₃ m hm.le n hn4
    have hb4 := h₄ m hm.le n hn4
    have hcomb : c₄ / (4 * K) * s ^ 5 + c₄ / (16 * K) * s ^ 5 + c₄ / (16 * K) * s ^ 5 -
        c₄ / (2 * K) * s ^ 5 = -c₀ * m ^ (5 / 3 : ℝ) := by rw [hm53]; dsimp [c₀]; ring
    linarith
  exact hinf.trans hE

end TfdwTentProfileAndUpperBounds

end Papers.arxiv_2304_12850
