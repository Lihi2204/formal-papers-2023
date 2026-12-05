/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Basit, Alexander Clifton, Paul Horn,
   "Covering triangular grids with multiplicity", arXiv:2307.13257v1,
   https://arxiv.org/abs/2307.13257v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13257.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Counterexamples to the Face-Intersection Claim in `arXiv:2307.13257v1`

In `main.tex`, the proofs of Theorem `prop:1ce2ce`(b) (line 622),
Theorem `prop:1ce2ce`(c) (line 654), Theorem `3below`(a) (lines 785 and 793), and
Theorem `3below`(b) (line 821) all invoke the claim that a non-bounding affine hyperplane of
$T_d(n)$ cannot intersect all $d + 1$ faces of $T_d(n)$, and therefore contributes at most $d$
hyperplane sections across the $d + 1$ face interiors.

This module formalizes counterexamples refuting both that geometric claim and the resulting
intermediate face-interior $1$-cover lower bound at line 622:

- For every $d \ge 3$ and $n \ge d + 3$, the non-bounding hyperplane $x_0 + x_1 = 2$ intersects
  the strict face interior of every one of the $d + 1$ bounding hyperplanes of $T_d(n)$
  (`nonBounding_intersects_all_face_interiors`).
- For every $d \ge 3$ and $n$ with $d^2 < n + d$ (in particular $d = 3, n = 9$, and all
  $n > d^2 + 2d$), the $n - 2$ non-bounding hyperplanes $x_0 + x_1 = c$ ($1 \le c \le n - 2$)
  $1$-cover every strict face-interior point of all $d + 1$ faces of $T_d(n)$, refuting the
  intermediate bound $|C| \ge \lceil (d + 1)(n - d) / d \rceil$ claimed at line 622
  (`face_interior_one_cover_counterexample_3_9`, `face_interior_one_cover_counterexample_general`).

## Main declarations

- `IsFaceInteriorPoint`: strict face-interior points of a bounding hyperplane of $T_d(n)$.
- `sumFirstTwoHyperplane`, `sumFirstTwoHyperplane_not_bounding`: the hyperplane $x_0 + x_1 = c$.
- `nonBounding_intersects_all_face_interiors`: for $d \ge 3$ and $n \ge d + 3$, $x_0 + x_1 = 2$
  is non-bounding and meets every strict face interior of $T_d(n)$.
- `sumFirstTwoCover`: the multiset $\{x_0 + x_1 = c \mid 1 \le c \le n - 2\}$ of size $n - 2$.
- `face_interior_one_cover_counterexample_3_9`: $7$-plane face-interior $1$-cover of $T_3(9)$
  beating $4(9 - 3) / 3 = 8$.
- `face_interior_one_cover_counterexample_general`: $(n - 2)$-plane face-interior $1$-cover of
  $T_d(n)$ beating $(d + 1)(n - d) / d$ whenever $d \ge 3$ and $d^2 < n + d$.

## Source correspondence

- `arXiv:2307.13257v1` Section 3, `main.tex` lines 622, 654, 785,
  793, and 821.

## Formalization Notes

This entire module documents and verifies the erratum in the face-intersection double-counting
step of `arXiv:2307.13257v1` (lines 622, 654, 785, 793, 821).
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Strict Face-Interior Points of $T_d(n)$ -/

/-- A point `p` is a strict face-interior point of a bounding hyperplane `B` of $T_d(n)$ if
`p ∈ T_d(n)`, `B` is a bounding hyperplane of $T_d(n)$ containing `p`, and no other bounding
hyperplane of $T_d(n)$ contains `p`. -/
def IsFaceInteriorPoint (d n : ℕ) (B : AffineHyperplane ℝ (Fin d → ℝ)) (p : Fin d → ℝ) : Prop :=
  p ∈ triangularGrid d n ∧ IsBoundingHyperplane d n B ∧ p ∈ B ∧
    ∀ B', IsBoundingHyperplane d n B' → p ∈ B' → B' = B

lemma isFaceInteriorPoint_def (d n : ℕ) (B : AffineHyperplane ℝ (Fin d → ℝ)) (p : Fin d → ℝ) :
    IsFaceInteriorPoint d n B p ↔
      p ∈ triangularGrid d n ∧ IsBoundingHyperplane d n B ∧ p ∈ B ∧
        ∀ B', IsBoundingHyperplane d n B' → p ∈ B' → B' = B := by
  rfl

@[simp]
lemma isFaceInteriorPoint_iff {d n : ℕ} {B : AffineHyperplane ℝ (Fin d → ℝ)} {p : Fin d → ℝ} :
    IsFaceInteriorPoint d n B p ↔
      p ∈ triangularGrid d n ∧ IsBoundingHyperplane d n B ∧ p ∈ B ∧
        ∀ B', IsBoundingHyperplane d n B' → p ∈ B' → B' = B := by
  rfl

/-- An integer lattice point with $x_i = 0$, $x_j > 0$ for all $j \ne i$, and
$\sum_j x_j + 1 < n$ is a strict face-interior point of the coordinate face $x_i = 0$. -/
lemma isFaceInteriorPoint_coordHyperplane {d n : ℕ} (hn : 0 < n) {i : Fin d} {x : Fin d → ℕ}
    (hxi : x i = 0) (hxpos : ∀ j : Fin d, j ≠ i → 0 < x j) (hsum : ∑ j : Fin d, x j + 1 < n) :
    IsFaceInteriorPoint d n (coordHyperplane i 0) (natVecToReal d x) := by
  refine ⟨natVecToReal_mem_triangularGrid_iff.mpr (by omega),
    isBoundingHyperplane_iff.mpr ⟨hn, Or.inl ⟨i, rfl⟩⟩, ?_, ?_⟩
  · simp [hxi]
  · intro B' hB' hpB'
    rcases isBoundingHyperplane_iff.mp hB' with ⟨_, ⟨j, rfl⟩ | ⟨hd, rfl⟩⟩
    · simp only [mem_coordHyperplane_iff, natVecToReal_apply, Nat.cast_eq_zero] at hpB'
      by_cases hji : j = i
      · subst hji; rfl
      · exact absurd hpB' (Nat.ne_of_gt (hxpos j hji))
    · simp only [mem_diagHyperplane_iff, natVecToReal_apply] at hpB'
      have hcast : ((∑ j : Fin d, x j : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_sum] using hpB'
      have heq : ∑ j : Fin d, x j = n - 1 := Nat.cast_injective hcast
      omega

/-- An integer lattice point with $x_j > 0$ for all $j$ and $\sum_j x_j = n - 1$ is a strict
face-interior point of the diagonal face $\sum_j x_j = n - 1$. -/
lemma isFaceInteriorPoint_diagHyperplane {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {x : Fin d → ℕ}
    (hxpos : ∀ j : Fin d, 0 < x j) (hsum : ∑ j : Fin d, x j = n - 1) :
    IsFaceInteriorPoint d n (diagHyperplane hd ((n - 1 : ℕ) : ℝ)) (natVecToReal d x) := by
  refine ⟨natVecToReal_mem_triangularGrid_iff.mpr (by omega),
    isBoundingHyperplane_iff.mpr ⟨hn, Or.inr ⟨hd, rfl⟩⟩, ?_, ?_⟩
  · simp only [mem_diagHyperplane_iff, natVecToReal_apply, ← Nat.cast_sum, hsum]
  · intro B' hB' hpB'
    rcases isBoundingHyperplane_iff.mp hB' with ⟨_, ⟨j, rfl⟩ | ⟨hd', rfl⟩⟩
    · simp only [mem_coordHyperplane_iff, natVecToReal_apply, Nat.cast_eq_zero] at hpB'
      exact absurd hpB' (Nat.ne_of_gt (hxpos j))
    · rfl

/-! ### 2. The Non-Bounding Hyperplane $x_0 + x_1 = c$ -/

/-- The linear functional $x \mapsto x_0 + x_1$ on $\mathbb{R}^d$ is nonzero for $d \ge 2$. -/
lemma sumFirstTwoProj_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨0, by omega⟩ +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨1, by omega⟩) ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h (Pi.single ⟨0, by omega⟩ (1 : ℝ))
  have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  simp [hne] at h0

/-- The affine hyperplane $\{x \in \mathbb{R}^d \mid x_0 + x_1 = c\}$ for $d \ge 2$. -/
noncomputable def sumFirstTwoHyperplane {d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    AffineHyperplane ℝ (Fin d → ℝ) :=
  AffineHyperplane.mkOfDual (sumFirstTwoProj_ne_zero hd) c

lemma sumFirstTwoHyperplane_def {d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    sumFirstTwoHyperplane hd c = AffineHyperplane.mkOfDual (sumFirstTwoProj_ne_zero hd) c := by
  rfl

@[simp]
lemma mem_sumFirstTwoHyperplane_iff {d : ℕ} (hd : 2 ≤ d) {c : ℝ} {x : Fin d → ℝ} :
    x ∈ sumFirstTwoHyperplane hd c ↔ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ = c := by
  simp [sumFirstTwoHyperplane_def]

/-- For $d \ge 3$, the hyperplane $x_0 + x_1 = c$ is never a bounding hyperplane of $T_d(n)$. -/
lemma sumFirstTwoHyperplane_not_bounding {d n : ℕ} (hd : 3 ≤ d) (c : ℝ) :
    ¬ IsBoundingHyperplane d n (sumFirstTwoHyperplane (by omega) c) := by
  intro hB
  rcases isBoundingHyperplane_iff.mp hB with ⟨_, ⟨i, hi⟩ | ⟨hd0, hdiag⟩⟩
  · rw [sumFirstTwoHyperplane_def, coordHyperplane_def,
      AffineHyperplane.mkOfDual_eq_mkOfDual_iff] at hi
    rcases hi with ⟨u, hu, _⟩
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    by_cases hi0 : i = ⟨0, by omega⟩
    · have h1 := LinearMap.congr_fun hu (Pi.single ⟨1, by omega⟩ (1 : ℝ))
      simp [hi0, h01] at h1
    · have h1 := LinearMap.congr_fun hu (Pi.single ⟨0, by omega⟩ (1 : ℝ))
      have hne : (⟨0, by omega⟩ : Fin d) ≠ i := Ne.symm hi0
      simp [hne.symm, h01.symm] at h1
  · rw [sumFirstTwoHyperplane_def, diagHyperplane_def,
      AffineHyperplane.mkOfDual_eq_mkOfDual_iff] at hdiag
    rcases hdiag with ⟨u, hu, _⟩
    have h2 := LinearMap.congr_fun hu (Pi.single ⟨2, by omega⟩ (1 : ℝ))
    have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp only [LinearMap.add_apply, LinearMap.proj_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h12,
      add_zero, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one] at h2
    exact u.ne_zero h2.symm

/-! ### 3. Counterexample to the Single-Hyperplane Face-Intersection Claim -/

private lemma sum_zeroTwoVec {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    ∑ k : Fin d, (if k = a then (0 : ℕ) else if k = b then 2 else 1) = d := by
  have hstep : ∑ k : Fin d, ((if k = a then (0 : ℕ) else if k = b then 2 else 1) +
      if k = a then 1 else 0) = ∑ k : Fin d, (1 + if k = b then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp_all
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hstep
  omega

/-- Counterexample to the claim at lines 622, 654, 785, 793, and 821 of
`main.tex`: for every $d \ge 3$ and $n \ge d + 3$, the
non-bounding hyperplane $x_0 + x_1 = 2$ intersects the strict face interior of every bounding
hyperplane of $T_d(n)$. -/
theorem nonBounding_intersects_all_face_interiors {d n : ℕ} (hd : 3 ≤ d) (hn : d + 3 ≤ n) :
    ∃ H : AffineHyperplane ℝ (Fin d → ℝ),
      ¬ IsBoundingHyperplane d n H ∧
        ∀ B, IsBoundingHyperplane d n B → ∃ p, IsFaceInteriorPoint d n B p ∧ p ∈ H := by
  refine ⟨sumFirstTwoHyperplane (by omega) 2, sumFirstTwoHyperplane_not_bounding hd 2, ?_⟩
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  intro B hB
  rcases isBoundingHyperplane_iff.mp hB with ⟨hnpos, ⟨i, rfl⟩ | ⟨hd0, rfl⟩⟩
  · by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      let x : Fin d → ℕ := fun k ↦
        if k = ⟨0, by omega⟩ then 0 else if k = ⟨1, by omega⟩ then 2 else 1
      have hsum : ∑ k : Fin d, x k = d := sum_zeroTwoVec h01
      refine ⟨natVecToReal d x, isFaceInteriorPoint_coordHyperplane hnpos (by simp [x])
        (fun j hj ↦ by dsimp [x]; split_ifs <;> omega) (by omega), by simp [x, h01.symm]⟩
    · by_cases hi1 : i = ⟨1, by omega⟩
      · subst hi1
        let x : Fin d → ℕ := fun k ↦
          if k = ⟨1, by omega⟩ then 0 else if k = ⟨0, by omega⟩ then 2 else 1
        have hsum : ∑ k : Fin d, x k = d := sum_zeroTwoVec h01.symm
        refine ⟨natVecToReal d x, isFaceInteriorPoint_coordHyperplane hnpos (by simp [x])
          (fun j hj ↦ by dsimp [x]; split_ifs <;> omega) (by omega), by simp [x, h01]⟩
      · let x : Fin d → ℕ := fun k ↦ if k = i then 0 else 1
        have hsum : ∑ k : Fin d, x k + 1 = d := by
          have hstep : ∑ k : Fin d, (x k + if k = i then 1 else 0) = ∑ _k : Fin d, 1 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [x]; split_ifs <;> omega
          simpa [Finset.sum_add_distrib] using hstep
        refine ⟨natVecToReal d x, isFaceInteriorPoint_coordHyperplane hnpos (by simp [x])
          (fun j hj ↦ by simp [x, hj]) (by omega), ?_⟩
        have h0i : (⟨0, by omega⟩ : Fin d) ≠ i := Ne.symm hi0
        have h1i : (⟨1, by omega⟩ : Fin d) ≠ i := Ne.symm hi1
        simp [x, h0i, h1i]
        norm_num
  · let x : Fin d → ℕ := fun k ↦ if k = ⟨2, by omega⟩ then n - d else 1
    have hsum : ∑ k : Fin d, x k = n - 1 := by
      have hstep : ∑ k : Fin d, x k =
          ∑ k : Fin d, (1 + if k = ⟨2, by omega⟩ then n - d - 1 else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [x]
        split_ifs <;> omega
      rw [hstep, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    refine ⟨natVecToReal d x, isFaceInteriorPoint_diagHyperplane hd0 hnpos ?_ hsum, ?_⟩
    · intro j
      dsimp [x]
      split_ifs <;> omega
    · simp [x, h02, h12]
      norm_num

/-! ### 4. Counterexamples to the Line-622 Face-Interior $1$-Cover Bound -/

/-- For $d \ge 3$, every strict face-interior point $p = (x_0, \dots, x_{d-1})$ of $T_d(n)$
satisfies $1 \le x_0 + x_1 \le n - 2$. -/
lemma faceInteriorPoint_sumFirstTwo_bounds {d n : ℕ} (hd : 3 ≤ d)
    {B : AffineHyperplane ℝ (Fin d → ℝ)} {p : Fin d → ℝ} (hp : IsFaceInteriorPoint d n B p) :
    ∃ x : Fin d → ℕ, (fun i ↦ (x i : ℝ)) = p ∧
      1 ≤ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ∧
      x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ≤ n - 2 := by
  rcases hp with ⟨hp_grid, hB, hpB, huniq⟩
  have hnpos : 0 < n := (isBoundingHyperplane_iff.mp hB).1
  rw [mem_triangularGrid_iff] at hp_grid
  rcases hp_grid with ⟨x, hxsum, rfl⟩
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hlo : 1 ≤ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
    by_contra hlt
    have hx0 : x ⟨0, by omega⟩ = 0 := by omega
    have hx1 : x ⟨1, by omega⟩ = 0 := by omega
    have hB0 : coordHyperplane (⟨0, by omega⟩ : Fin d) 0 = B :=
      huniq _ (isBoundingHyperplane_iff.mpr ⟨hnpos, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩) (by simp [hx0])
    have hB1 : coordHyperplane (⟨1, by omega⟩ : Fin d) 0 = B :=
      huniq _ (isBoundingHyperplane_iff.mpr ⟨hnpos, Or.inl ⟨⟨1, by omega⟩, rfl⟩⟩) (by simp [hx1])
    have heq : coordHyperplane (⟨0, by omega⟩ : Fin d) 0 =
        coordHyperplane (⟨1, by omega⟩ : Fin d) 0 := hB0.trans hB1.symm
    exact h01 (coordHyperplane_eq_iff.mp heq).1
  have hhi : x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ≤ n - 2 := by
    by_contra hgt
    have hsub : x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + x ⟨2, by omega⟩ ≤ ∑ i : Fin d, x i := by
      let s : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      have hs : ∑ i ∈ s, x i = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + x ⟨2, by omega⟩ := by
        simp [s, h01, h02, h12, add_assoc]
      rw [← hs]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    have hx2 : x ⟨2, by omega⟩ = 0 := by omega
    have hsum_eq : ∑ i : Fin d, x i = n - 1 := by omega
    have hB2 : coordHyperplane (⟨2, by omega⟩ : Fin d) 0 = B :=
      huniq _ (isBoundingHyperplane_iff.mpr ⟨hnpos, Or.inl ⟨⟨2, by omega⟩, rfl⟩⟩) (by simp [hx2])
    have hBdiag : diagHyperplane (d := d) (by omega) ((n - 1 : ℕ) : ℝ) = B :=
      huniq _ (isBoundingHyperplane_iff.mpr ⟨hnpos, Or.inr ⟨by omega, rfl⟩⟩)
        (by simp [← Nat.cast_sum, hsum_eq])
    have hpar : (coordHyperplane (⟨2, by omega⟩ : Fin d) 0).Parallel
        (diagHyperplane (d := d) (by omega) ((n - 1 : ℕ) : ℝ)) := by
      rw [hB2, hBdiag]
    exact not_parallel_coordHyperplane_diagHyperplane (by omega) ⟨2, by omega⟩ 0
      ((n - 1 : ℕ) : ℝ) hpar
  exact ⟨x, rfl, hlo, hhi⟩

/-- The multiset of $n - 2$ hyperplanes $x_0 + x_1 = c$ for $1 \le c \le n - 2$. -/
noncomputable def sumFirstTwoCover {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
  (Finset.Icc 1 (n - 2)).val.map fun c : ℕ ↦ sumFirstTwoHyperplane hd (c : ℝ)

lemma card_sumFirstTwoCover {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (sumFirstTwoCover hd n).card = n - 2 := by
  simp [sumFirstTwoCover]

lemma sumFirstTwoCover_not_bounding {d n : ℕ} (hd : 3 ≤ d)
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : H ∈ sumFirstTwoCover (by omega) n) :
    ¬ IsBoundingHyperplane d n H := by
  rw [sumFirstTwoCover, Multiset.mem_map] at hH
  rcases hH with ⟨c, _, rfl⟩
  exact sumFirstTwoHyperplane_not_bounding hd (c : ℝ)

private lemma one_le_coverMultiplicity_of_mem {d : ℕ}
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))}
    {H : AffineHyperplane ℝ (Fin d → ℝ)} {p : Fin d → ℝ}
    (hH : H ∈ C) (hp : p ∈ H) : 1 ≤ coverMultiplicity C p := by
  obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem hH
  rw [coverMultiplicity_cons]
  simp [hp]

lemma one_le_coverMultiplicity_sumFirstTwoCover {d n : ℕ} (hd : 3 ≤ d)
    {B : AffineHyperplane ℝ (Fin d → ℝ)} {p : Fin d → ℝ} (hp : IsFaceInteriorPoint d n B p) :
    1 ≤ coverMultiplicity (sumFirstTwoCover (by omega) n) p := by
  obtain ⟨x, rfl, hlo, hhi⟩ := faceInteriorPoint_sumFirstTwo_bounds hd hp
  set c : ℕ := x ⟨0, by omega⟩ + x ⟨1, by omega⟩
  have hc_mem : c ∈ (Finset.Icc 1 (n - 2)).val := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have hH_mem : sumFirstTwoHyperplane (d := d) (by omega) (c : ℝ) ∈
      sumFirstTwoCover (d := d) (by omega) n :=
    Multiset.mem_map_of_mem _ hc_mem
  refine one_le_coverMultiplicity_of_mem hH_mem ?_
  simp [c]

/-- Concrete $d = 3, n = 9$ counterexample to the intermediate face-interior $1$-cover lower bound
at line 622 of `main.tex`: $7$ non-bounding planes cover every
strict face-interior point of all $4$ faces of $T_3(9)$, whereas $4(9 - 3) / 3 = 8$. -/
theorem face_interior_one_cover_counterexample_3_9 :
    ∃ C : Multiset (AffineHyperplane ℝ (Fin 3 → ℝ)),
      (∀ H ∈ C, ¬ IsBoundingHyperplane 3 9 H) ∧
      (∀ B p, IsFaceInteriorPoint 3 9 B p → 1 ≤ coverMultiplicity C p) ∧
      C.card = 7 ∧ (7 : ℚ) < (4 : ℚ) * (9 - 3) / 3 := by
  refine ⟨sumFirstTwoCover (d := 3) (by omega) 9, ?_, ?_, ?_, by norm_num⟩
  · intro H hH
    exact sumFirstTwoCover_not_bounding (d := 3) (n := 9) (by omega) hH
  · intro B p hp
    exact one_le_coverMultiplicity_sumFirstTwoCover (d := 3) (n := 9) (by omega) hp
  · simpa using card_sumFirstTwoCover (d := 3) (by omega) 9

/-- General counterexample to the intermediate face-interior $1$-cover lower bound at line 622 of
`main.tex`: for every $d \ge 3$ and $n$ with $d^2 < n + d$
(sharp threshold, covering all $n > d^2 + 2d$ as well as $d = 3, n \ge 7$), the $n - 2$
non-bounding hyperplanes $x_0 + x_1 = 1, \dots, n - 2$ $1$-cover every strict face-interior point
of all $d + 1$ faces of $T_d(n)$ while satisfying $n - 2 < (d + 1)(n - d) / d$. -/
theorem face_interior_one_cover_counterexample_general {d n : ℕ} (hd : 3 ≤ d) (hn : d * d < n + d) :
    ∃ C : Multiset (AffineHyperplane ℝ (Fin d → ℝ)),
      (∀ H ∈ C, ¬ IsBoundingHyperplane d n H) ∧
      (∀ B p, IsFaceInteriorPoint d n B p → 1 ≤ coverMultiplicity C p) ∧
      (C.card : ℝ) < ((d + 1 : ℕ) : ℝ) * ((n - d : ℕ) : ℝ) / (d : ℝ) := by
  refine ⟨sumFirstTwoCover (by omega) n, ?_, ?_, ?_⟩
  · intro H hH
    exact sumFirstTwoCover_not_bounding hd hH
  · intro B p hp
    exact one_le_coverMultiplicity_sumFirstTwoCover hd hp
  · rw [card_sumFirstTwoCover]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [lt_div_iff₀ hd_pos]
    have hdn : d ≤ n := by nlinarith
    have h2n : 2 ≤ n := by omega
    have hnat : (n - 2) * d < (d + 1) * (n - d) := by
      zify [h2n, hdn]
      nlinarith
    exact_mod_cast hnat

end

end Papers.arxiv_2307_13257
