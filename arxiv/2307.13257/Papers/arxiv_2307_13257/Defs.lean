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

public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Multiset.Count

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Covering Triangular Grids with Multiplicity

Core definitions and basic API for hyperplane coverings (integral, standard, and fractional) of
the $d$-dimensional triangular grid
$T_d(n) = \{(x_1, \dots, x_d) \in \mathbb{Z}_{\ge 0}^d \mid x_1 + \dots + x_d \le n - 1\}$,
built on `HyperplaneArrangement.AffineHyperplane ℝ (Fin d → ℝ)`.

## Main declarations

- `triangularGridInt`, `triangularGrid`: integer and real embeddings of $T_d(n)$.
- `coordHyperplane`, `diagHyperplane`, `IsStandardHyperplane`, `IsBoundingHyperplane`:
  standard and bounding affine hyperplanes of $T_d(n)$.
- `coverMultiplicity`, `IsKCover`, `coverNum`, `coverNum1`: $k$-covers and $f(n, d, k)$.
- `IsStdKCover`, `stdCoverNum`: standard-hyperplane $k$-covers and $f_{\mathrm{std}}(n, d, k)$.
- `IsFractionalCover`, `fractionalCoverWeight`, `fractionalCoverNum`: fractional covers and
  $f^*(n, d)$.
- `le_fractionalCoverNum_of_mass`: weak LP duality mass-function lower bound.
- `mul_fractionalCoverNum_le_coverNum`: the lower bound $k f^*(n, d) \le f(n, d, k)$.

## Source correspondence

- `arXiv:2307.13257v1` Section 1 (`sec:intro`, lines 83–103) and Section 2.2
  (`eq:fractionaltointegerbound`, line 366).

## Formalization Notes

None in the definitions and basic bounds of this module.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. The Triangular Grid $T_d(n)$ -/

/-- The integer triangular grid $T_d(n) = \{x \in \mathbb{N}^d \mid \sum_i x_i < n\}$. -/
def triangularGridInt (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range n).filter fun x ↦ ∑ i : Fin d, x i < n

lemma triangularGridInt_def (d n : ℕ) :
    triangularGridInt d n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range n).filter fun x ↦ ∑ i : Fin d, x i < n := by
  rfl

@[simp]
lemma mem_triangularGridInt_iff {d n : ℕ} {x : Fin d → ℕ} :
    x ∈ triangularGridInt d n ↔ ∑ i : Fin d, x i < n := by
  simp only [triangularGridInt_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) h

/-- The embedding of integer lattice points `Fin d → ℕ` into `Fin d → ℝ`. -/
def natVecToReal (d : ℕ) : (Fin d → ℕ) ↪ (Fin d → ℝ) where
  toFun x i := (x i : ℝ)
  inj' x y h := by
    ext i
    have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
    exact Nat.cast_injective hi

lemma natVecToReal_def (d : ℕ) (x : Fin d → ℕ) :
    natVecToReal d x = fun i ↦ (x i : ℝ) := by rfl

@[simp]
lemma natVecToReal_apply (d : ℕ) (x : Fin d → ℕ) (i : Fin d) :
    natVecToReal d x i = (x i : ℝ) := by rfl

/-- The triangular grid $T_d(n)$ embedded as a finite subset of $\mathbb{R}^d$. -/
def triangularGrid (d n : ℕ) : Finset (Fin d → ℝ) :=
  (triangularGridInt d n).map (natVecToReal d)

lemma triangularGrid_def (d n : ℕ) :
    triangularGrid d n = (triangularGridInt d n).map (natVecToReal d) := by rfl

@[simp]
lemma mem_triangularGrid_iff {d n : ℕ} {p : Fin d → ℝ} :
    p ∈ triangularGrid d n ↔
      ∃ x : Fin d → ℕ, (∑ i : Fin d, x i < n) ∧ (fun i ↦ (x i : ℝ)) = p := by
  simp [triangularGrid_def, natVecToReal_def]

lemma natVecToReal_mem_triangularGrid_iff {d n : ℕ} {x : Fin d → ℕ} :
    natVecToReal d x ∈ triangularGrid d n ↔ ∑ i : Fin d, x i < n := by
  simp [triangularGrid_def]

@[simp]
lemma triangularGrid_zero (d : ℕ) : triangularGrid d 0 = ∅ := by
  ext p
  simp

lemma triangularGrid_one (d : ℕ) : triangularGrid d 1 = {0} := by
  ext p
  simp only [mem_triangularGrid_iff, Finset.mem_singleton, Nat.lt_one_iff, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨x, hx, rfl⟩
    ext i
    simp [hx i]
  · rintro rfl
    exact ⟨0, fun _ ↦ rfl, by ext i; simp⟩

lemma triangularGrid_mono {d m n : ℕ} (h : m ≤ n) :
    triangularGrid d m ⊆ triangularGrid d n := by
  intro p hp
  rw [mem_triangularGrid_iff] at hp ⊢
  rcases hp with ⟨x, hx, rfl⟩
  exact ⟨x, lt_of_lt_of_le hx h, rfl⟩

lemma sum_triangularGrid {α : Type*} [AddCommMonoid α] (d n : ℕ) (f : (Fin d → ℝ) → α) :
    ∑ p ∈ triangularGrid d n, f p = ∑ x ∈ triangularGridInt d n, f (natVecToReal d x) := by
  rw [triangularGrid_def, Finset.sum_map]

/-! ### 2. Standard and Bounding Hyperplanes -/

/-- The coordinate projection functional `LinearMap.proj i` is nonzero. -/
lemma proj_ne_zero {d : ℕ} (i : Fin d) :
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
  simp at this

/-- The coordinate-sum functional $\sum_i x_i$ is nonzero when $d > 0$. -/
lemma sumProj_ne_zero {d : ℕ} (hd : 0 < d) :
    (∑ i : Fin d, LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (Pi.single ⟨0, hd⟩ (1 : ℝ))
  simp [LinearMap.sum_apply] at this

/-- The coordinate affine hyperplane $\{x \in \mathbb{R}^d \mid x_i = c\}$. -/
noncomputable def coordHyperplane {d : ℕ} (i : Fin d) (c : ℝ) :
    AffineHyperplane ℝ (Fin d → ℝ) :=
  AffineHyperplane.mkOfDual (proj_ne_zero i) c

lemma coordHyperplane_def {d : ℕ} (i : Fin d) (c : ℝ) :
    coordHyperplane i c = AffineHyperplane.mkOfDual (proj_ne_zero i) c := by rfl

@[simp]
lemma mem_coordHyperplane_iff {d : ℕ} {i : Fin d} {c : ℝ} {x : Fin d → ℝ} :
    x ∈ coordHyperplane i c ↔ x i = c := by
  simp [coordHyperplane_def]

/-- The diagonal affine hyperplane $\{x \in \mathbb{R}^d \mid \sum_i x_i = c\}$. -/
noncomputable def diagHyperplane {d : ℕ} (hd : 0 < d) (c : ℝ) :
    AffineHyperplane ℝ (Fin d → ℝ) :=
  AffineHyperplane.mkOfDual (sumProj_ne_zero hd) c

lemma diagHyperplane_def {d : ℕ} (hd : 0 < d) (c : ℝ) :
    diagHyperplane hd c = AffineHyperplane.mkOfDual (sumProj_ne_zero hd) c := by rfl

@[simp]
lemma mem_diagHyperplane_iff {d : ℕ} (hd : 0 < d) {c : ℝ} {x : Fin d → ℝ} :
    x ∈ diagHyperplane hd c ↔ ∑ i : Fin d, x i = c := by
  simp [diagHyperplane_def, LinearMap.sum_apply]

lemma coordHyperplane_eq_iff {d : ℕ} {i j : Fin d} {c₁ c₂ : ℝ} :
    coordHyperplane i c₁ = coordHyperplane j c₂ ↔ i = j ∧ c₁ = c₂ := by
  rw [coordHyperplane_def, coordHyperplane_def, AffineHyperplane.mkOfDual_eq_mkOfDual_iff]
  constructor
  · rintro ⟨u, hu, hc⟩
    have h1 := LinearMap.congr_fun hu (Pi.single j (1 : ℝ))
    simp only [LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] at h1
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same] at h1
      exact ⟨rfl, by rw [hc, ← h1, one_mul]⟩
    · rw [Pi.single_eq_of_ne hij] at h1
      exact absurd h1.symm u.ne_zero
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by simp, by simp⟩

lemma parallel_coordHyperplane_iff {d : ℕ} {i j : Fin d} {c₁ c₂ : ℝ} :
    (coordHyperplane i c₁).Parallel (coordHyperplane j c₂) ↔ i = j := by
  rw [coordHyperplane_def, coordHyperplane_def, AffineHyperplane.parallel_mkOfDual_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h1 := LinearMap.congr_fun hu (Pi.single j (1 : ℝ))
    simp only [LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] at h1
    by_contra hij
    rw [Pi.single_eq_of_ne hij] at h1
    exact u.ne_zero h1.symm
  · rintro rfl
    exact ⟨1, by simp⟩

lemma diagHyperplane_eq_iff {d : ℕ} (hd : 0 < d) {c₁ c₂ : ℝ} :
    diagHyperplane hd c₁ = diagHyperplane hd c₂ ↔ c₁ = c₂ := by
  rw [diagHyperplane_def, diagHyperplane_def, AffineHyperplane.mkOfDual_eq_mkOfDual_iff]
  constructor
  · rintro ⟨u, hu, hc⟩
    have h1 := LinearMap.congr_fun hu (Pi.single ⟨0, hd⟩ (1 : ℝ))
    simp only [LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one] at h1
    rw [hc, ← h1, one_mul]
  · rintro rfl
    exact ⟨1, by simp, by simp⟩

lemma parallel_diagHyperplane {d : ℕ} (hd : 0 < d) (c₁ c₂ : ℝ) :
    (diagHyperplane hd c₁).Parallel (diagHyperplane hd c₂) := by
  rw [diagHyperplane_def, diagHyperplane_def, AffineHyperplane.parallel_mkOfDual_iff]
  exact ⟨1, by simp⟩

lemma not_parallel_coordHyperplane_diagHyperplane {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (c₁ c₂ : ℝ) :
    ¬ (coordHyperplane i c₁).Parallel (diagHyperplane (by omega) c₂) := by
  rw [coordHyperplane_def, diagHyperplane_def, AffineHyperplane.parallel_mkOfDual_iff]
  rintro ⟨u, hu⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  have h1 := LinearMap.congr_fun hu (Pi.single j (1 : ℝ))
  simp only [LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    Pi.single_eq_of_ne (Ne.symm hij), Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
    mul_one] at h1
  exact u.ne_zero h1.symm

/-- A hyperplane is standard for $T_d(n)$ if it has the form $x_i = c$ or
$\sum_i x_i = n - 1 - c$ for some $c \in \{0, \dots, n - 1\}$. -/
def IsStandardHyperplane (d n : ℕ) (H : AffineHyperplane ℝ (Fin d → ℝ)) : Prop :=
  (∃ (i : Fin d) (c : ℕ), c < n ∧ H = coordHyperplane i (c : ℝ)) ∨
    (∃ (hd : 0 < d) (c : ℕ), c < n ∧ H = diagHyperplane hd ((n - 1 - c : ℕ) : ℝ))

lemma isStandardHyperplane_def (d n : ℕ) (H : AffineHyperplane ℝ (Fin d → ℝ)) :
    IsStandardHyperplane d n H ↔
      (∃ (i : Fin d) (c : ℕ), c < n ∧ H = coordHyperplane i (c : ℝ)) ∨
        (∃ (hd : 0 < d) (c : ℕ), c < n ∧ H = diagHyperplane hd ((n - 1 - c : ℕ) : ℝ)) := by
  rfl

@[simp]
lemma isStandardHyperplane_iff {d n : ℕ} {H : AffineHyperplane ℝ (Fin d → ℝ)} :
    IsStandardHyperplane d n H ↔
      (∃ (i : Fin d) (c : ℕ), c < n ∧ H = coordHyperplane i (c : ℝ)) ∨
        (∃ (hd : 0 < d) (c : ℕ), c < n ∧ H = diagHyperplane hd ((n - 1 - c : ℕ) : ℝ)) := by
  rfl

/-- A hyperplane is a bounding hyperplane of $T_d(n)$ if $n > 0$ and it has the form $x_i = 0$
or $\sum_i x_i = n - 1$. -/
def IsBoundingHyperplane (d n : ℕ) (H : AffineHyperplane ℝ (Fin d → ℝ)) : Prop :=
  0 < n ∧
    ((∃ i : Fin d, H = coordHyperplane i 0) ∨
      (∃ hd : 0 < d, H = diagHyperplane hd ((n - 1 : ℕ) : ℝ)))

lemma isBoundingHyperplane_def (d n : ℕ) (H : AffineHyperplane ℝ (Fin d → ℝ)) :
    IsBoundingHyperplane d n H ↔
      0 < n ∧
        ((∃ i : Fin d, H = coordHyperplane i 0) ∨
          (∃ hd : 0 < d, H = diagHyperplane hd ((n - 1 : ℕ) : ℝ))) := by
  rfl

@[simp]
lemma isBoundingHyperplane_iff {d n : ℕ} {H : AffineHyperplane ℝ (Fin d → ℝ)} :
    IsBoundingHyperplane d n H ↔
      0 < n ∧
        ((∃ i : Fin d, H = coordHyperplane i 0) ∨
          (∃ hd : 0 < d, H = diagHyperplane hd ((n - 1 : ℕ) : ℝ))) := by
  rfl

lemma IsBoundingHyperplane.isStandardHyperplane {d n : ℕ}
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : IsBoundingHyperplane d n H) :
    IsStandardHyperplane d n H := by
  rcases hH with ⟨hn, ⟨i, rfl⟩ | ⟨hd, rfl⟩⟩
  · exact Or.inl ⟨i, 0, hn, by simp⟩
  · exact Or.inr ⟨hd, 0, hn, by simp⟩

/-! ### 3. Integral and Standard $k$-Covers -/

/-- The multiplicity with which a multiset of hyperplanes `C` covers a point `p`. -/
noncomputable def coverMultiplicity {d : ℕ} (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ)))
    (p : Fin d → ℝ) : ℕ := by
  classical
  exact Multiset.countP (fun H ↦ p ∈ H) C

lemma coverMultiplicity_def {d : ℕ} (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ)))
    (p : Fin d → ℝ) :
    coverMultiplicity C p = by classical exact Multiset.countP (fun H ↦ p ∈ H) C := by rfl

@[simp]
lemma coverMultiplicity_zero {d : ℕ} (p : Fin d → ℝ) :
    coverMultiplicity (0 : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) p = 0 := by
  classical
  simp [coverMultiplicity_def]

@[simp]
lemma coverMultiplicity_cons {d : ℕ} (H : AffineHyperplane ℝ (Fin d → ℝ))
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (p : Fin d → ℝ) :
    coverMultiplicity (H ::ₘ C) p =
      coverMultiplicity C p + (by classical exact if p ∈ H then 1 else 0) := by
  classical
  simp [coverMultiplicity_def, Multiset.countP_cons]

@[simp]
lemma coverMultiplicity_add {d : ℕ}
    (C₁ C₂ : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (p : Fin d → ℝ) :
    coverMultiplicity (C₁ + C₂) p = coverMultiplicity C₁ p + coverMultiplicity C₂ p := by
  classical
  simp [coverMultiplicity_def, Multiset.countP_add]

@[simp]
lemma coverMultiplicity_replicate {d : ℕ} (m : ℕ) (H : AffineHyperplane ℝ (Fin d → ℝ))
    (p : Fin d → ℝ) :
    coverMultiplicity (Multiset.replicate m H) p =
      by classical exact if p ∈ H then m else 0 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Multiset.replicate_succ, coverMultiplicity_cons, ih]
    split_ifs <;> omega

lemma coverMultiplicity_le_card {d : ℕ}
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (p : Fin d → ℝ) :
    coverMultiplicity C p ≤ C.card := by
  classical
  exact Multiset.countP_le_card _ _

lemma coverMultiplicity_le_of_le {d : ℕ}
    {C₁ C₂ : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (h : C₁ ≤ C₂) (p : Fin d → ℝ) :
    coverMultiplicity C₁ p ≤ coverMultiplicity C₂ p := by
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [coverMultiplicity_add]
  exact Nat.le_add_right _ _

lemma coverMultiplicity_filter_add_not {d : ℕ}
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (q : AffineHyperplane ℝ (Fin d → ℝ) → Prop)
    [DecidablePred q] (p : Fin d → ℝ) :
    coverMultiplicity (C.filter q) p + coverMultiplicity (C.filter (fun H ↦ ¬ q H)) p =
      coverMultiplicity C p := by
  rw [← coverMultiplicity_add, Multiset.filter_add_not]

lemma coverMultiplicity_map_affineEquiv {d : ℕ}
    (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (p : Fin d → ℝ) :
    coverMultiplicity (C.map (AffineHyperplane.map e)) (e p) = coverMultiplicity C p := by
  classical
  rw [coverMultiplicity_def, coverMultiplicity_def, Multiset.countP_map,
    ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun H _ ↦ by simp

/-- Predicate that a multiset `C` of affine hyperplanes is a $k$-cover of $T_d(n)$. -/
def IsKCover (n d k : ℕ) (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) : Prop :=
  ∀ p ∈ triangularGrid d n, k ≤ coverMultiplicity C p

lemma isKCover_def (n d k : ℕ) (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    IsKCover n d k C ↔ ∀ p ∈ triangularGrid d n, k ≤ coverMultiplicity C p := by rfl

@[simp]
lemma isKCover_iff {n d k : ℕ} {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} :
    IsKCover n d k C ↔ ∀ p ∈ triangularGrid d n, k ≤ coverMultiplicity C p := by rfl

/-- Predicate that `C` is a $k$-cover of $T_d(n)$ consisting solely of standard hyperplanes. -/
def IsStdKCover (n d k : ℕ) (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) : Prop :=
  IsKCover n d k C ∧ ∀ H ∈ C, IsStandardHyperplane d n H

lemma isStdKCover_def (n d k : ℕ) (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    IsStdKCover n d k C ↔ IsKCover n d k C ∧ ∀ H ∈ C, IsStandardHyperplane d n H := by rfl

@[simp]
lemma isStdKCover_iff {n d k : ℕ} {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} :
    IsStdKCover n d k C ↔ IsKCover n d k C ∧ ∀ H ∈ C, IsStandardHyperplane d n H := by rfl

/-- The minimum cardinality $f(n, d, k)$ of a $k$-cover of $T_d(n)$ by affine hyperplanes. -/
noncomputable def coverNum (n d k : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ C, IsKCover n d k C ∧ C.card = m }

lemma coverNum_def (n d k : ℕ) :
    coverNum n d k = sInf { m : ℕ | ∃ C, IsKCover n d k C ∧ C.card = m } := by rfl

/-- The minimum cardinality $f(n, d) = f(n, d, 1)$ of a $1$-cover of $T_d(n)$. -/
noncomputable def coverNum1 (n d : ℕ) : ℕ := coverNum n d 1

lemma coverNum1_def (n d : ℕ) : coverNum1 n d = coverNum n d 1 := by rfl

/-- The minimum cardinality $f_{\mathrm{std}}(n, d, k)$ of a standard-hyperplane $k$-cover of
$T_d(n)$. -/
noncomputable def stdCoverNum (n d k : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ C, IsStdKCover n d k C ∧ C.card = m }

lemma stdCoverNum_def (n d k : ℕ) :
    stdCoverNum n d k = sInf { m : ℕ | ∃ C, IsStdKCover n d k C ∧ C.card = m } := by rfl

/-- Standard coordinate $k$-cover of $T_d(n)$ using $k$ copies of $x_0 = c$ for $c < n$. -/
noncomputable def trivialStdKCover (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
  (Finset.range n).val.bind fun c ↦ Multiset.replicate k (coordHyperplane ⟨0, hd⟩ (c : ℝ))

lemma isStdKCover_trivialStdKCover (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    IsStdKCover n d k (trivialStdKCover n hd k) := by
  classical
  refine ⟨fun p hp ↦ ?_, fun H hH ↦ ?_⟩
  · rw [mem_triangularGrid_iff] at hp
    rcases hp with ⟨x, hx, rfl⟩
    have hx0 : x ⟨0, hd⟩ < n :=
      lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)) hx
    have hle : Multiset.replicate k (coordHyperplane ⟨0, hd⟩ (x ⟨0, hd⟩ : ℝ)) ≤
        trivialStdKCover n hd k := by
      unfold trivialStdKCover
      have hmem : x ⟨0, hd⟩ ∈ (Finset.range n).val := Finset.mem_range.mpr hx0
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
      rw [hs, Multiset.cons_bind]
      exact Multiset.le_add_right _ _
    have hmul := coverMultiplicity_le_of_le hle (fun i ↦ (x i : ℝ))
    simpa [coverMultiplicity_replicate] using hmul
  · unfold trivialStdKCover at hH
    rw [Multiset.mem_bind] at hH
    rcases hH with ⟨c, hc, hHc⟩
    rw [Multiset.mem_replicate] at hHc
    exact Or.inl ⟨⟨0, hd⟩, c, Finset.mem_range.mp hc, hHc.2⟩

lemma card_trivialStdKCover (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (trivialStdKCover n hd k).card = k * n := by
  unfold trivialStdKCover
  simp [Multiset.card_bind, mul_comm]

lemma coverNum_le_card {n d k : ℕ} {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))}
    (hC : IsKCover n d k C) : coverNum n d k ≤ C.card := by
  rw [coverNum_def]
  exact Nat.sInf_le ⟨C, hC, rfl⟩

lemma stdCoverNum_le_card {n d k : ℕ} {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))}
    (hC : IsStdKCover n d k C) : stdCoverNum n d k ≤ C.card := by
  rw [stdCoverNum_def]
  exact Nat.sInf_le ⟨C, hC, rfl⟩

lemma exists_isKCover_card_eq (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∃ C, IsKCover n d k C ∧ C.card = coverNum n d k := by
  rw [coverNum_def]
  exact Nat.sInf_mem (s := { m : ℕ | ∃ C, IsKCover n d k C ∧ C.card = m })
    ⟨k * n, trivialStdKCover n hd k, (isStdKCover_trivialStdKCover n hd k).1,
      card_trivialStdKCover n hd k⟩

lemma exists_isStdKCover_card_eq (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∃ C, IsStdKCover n d k C ∧ C.card = stdCoverNum n d k := by
  rw [stdCoverNum_def]
  exact Nat.sInf_mem (s := { m : ℕ | ∃ C, IsStdKCover n d k C ∧ C.card = m })
    ⟨k * n, trivialStdKCover n hd k, isStdKCover_trivialStdKCover n hd k,
      card_trivialStdKCover n hd k⟩

lemma le_coverNum {n d k m : ℕ} (hd : 0 < d)
    (h : ∀ C, IsKCover n d k C → m ≤ C.card) : m ≤ coverNum n d k := by
  obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq n hd k
  exact hcard ▸ h C hC

lemma le_stdCoverNum {n d k m : ℕ} (hd : 0 < d)
    (h : ∀ C, IsStdKCover n d k C → m ≤ C.card) : m ≤ stdCoverNum n d k := by
  obtain ⟨C, hC, hcard⟩ := exists_isStdKCover_card_eq n hd k
  exact hcard ▸ h C hC

lemma coverNum_le_stdCoverNum (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    coverNum n d k ≤ stdCoverNum n d k := by
  obtain ⟨C, hC, hcard⟩ := exists_isStdKCover_card_eq n hd k
  exact hcard ▸ coverNum_le_card hC.1

lemma coverNum_le_mul (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    coverNum n d k ≤ k * n :=
  (coverNum_le_stdCoverNum n hd k).trans <|
    (stdCoverNum_le_card (isStdKCover_trivialStdKCover n hd k)).trans
      (le_of_eq (card_trivialStdKCover n hd k))

lemma coverNum_zero_left (d k : ℕ) : coverNum 0 d k = 0 :=
  Nat.eq_zero_of_le_zero (coverNum_le_card (C := 0) (by simp))

lemma stdCoverNum_zero_left (d k : ℕ) : stdCoverNum 0 d k = 0 :=
  Nat.eq_zero_of_le_zero (stdCoverNum_le_card (C := 0) ⟨by simp, by simp⟩)

lemma coverNum_zero_right (n d : ℕ) : coverNum n d 0 = 0 :=
  Nat.eq_zero_of_le_zero (coverNum_le_card (C := 0) (by simp))

lemma stdCoverNum_zero_right (n d : ℕ) : stdCoverNum n d 0 = 0 :=
  Nat.eq_zero_of_le_zero (stdCoverNum_le_card (C := 0) ⟨by simp, by simp⟩)

lemma coverNum_one_left {d : ℕ} (hd : 0 < d) (k : ℕ) : coverNum 1 d k = k := by
  apply le_antisymm
  · simpa using coverNum_le_mul 1 hd k
  · refine le_coverNum hd fun C hC ↦ ?_
    have h0 : (0 : Fin d → ℝ) ∈ triangularGrid d 1 := by simp [triangularGrid_one]
    exact (hC 0 h0).trans (coverMultiplicity_le_card C 0)

lemma stdCoverNum_one_left {d : ℕ} (hd : 0 < d) (k : ℕ) : stdCoverNum 1 d k = k := by
  apply le_antisymm
  · exact (stdCoverNum_le_card (isStdKCover_trivialStdKCover 1 hd k)).trans
      (by simp [card_trivialStdKCover])
  · exact (coverNum_one_left hd k).symm.le.trans (coverNum_le_stdCoverNum 1 hd k)

lemma coverNum_mono_left {m n d k : ℕ} (hd : 0 < d) (hmn : m ≤ n) :
    coverNum m d k ≤ coverNum n d k := by
  obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq n hd k
  exact hcard ▸ coverNum_le_card fun p hp ↦ hC p (triangularGrid_mono hmn hp)

lemma coverNum_mono_right {n d k₁ k₂ : ℕ} (hd : 0 < d) (hk : k₁ ≤ k₂) :
    coverNum n d k₁ ≤ coverNum n d k₂ := by
  obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq n hd k₂
  exact hcard ▸ coverNum_le_card fun p hp ↦ hk.trans (hC p hp)

lemma stdCoverNum_mono_right {n d k₁ k₂ : ℕ} (hd : 0 < d) (hk : k₁ ≤ k₂) :
    stdCoverNum n d k₁ ≤ stdCoverNum n d k₂ := by
  obtain ⟨C, hC, hcard⟩ := exists_isStdKCover_card_eq n hd k₂
  exact hcard ▸ stdCoverNum_le_card ⟨fun p hp ↦ hk.trans (hC.1 p hp), hC.2⟩

/-- In dimension $d = 1$, every affine hyperplane is a singleton, so $f(n, 1, k) = k n$. -/
theorem coverNum_dim_one (n k : ℕ) : coverNum n 1 k = k * n := by
  classical
  apply le_antisymm (coverNum_le_mul n Nat.one_pos k)
  refine le_coverNum Nat.one_pos fun C hC ↦ ?_
  have hsingle : ∀ H : AffineHyperplane ℝ (Fin 1 → ℝ),
      ((triangularGrid 1 n).filter (fun p ↦ p ∈ H)).card ≤ 1 := by
    intro H
    rw [Finset.card_le_one]
    intro p hp q hq
    have hpH : p ∈ H := (Finset.mem_filter.mp hp).2
    have hqH : q ∈ H := (Finset.mem_filter.mp hq).2
    have hdir : H.direction = ⊥ := by
      have hfin := H.finrank_direction_add_one
      have htop : Module.finrank ℝ (Fin 1 → ℝ) = 1 := by simp
      have h0 : Module.finrank ℝ H.direction = 0 := by omega
      exact Submodule.finrank_eq_zero.mp h0
    have hsub : p -ᵥ q ∈ H.direction := AffineSubspace.vsub_mem_direction hpH hqH
    rw [hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hsub
    exact hsub
  have hsum : ∑ p ∈ triangularGrid 1 n, coverMultiplicity C p ≤ C.card := by
    have hgen : ∀ D : Multiset (AffineHyperplane ℝ (Fin 1 → ℝ)),
        ∑ p ∈ triangularGrid 1 n, coverMultiplicity D p ≤ D.card := by
      intro D
      induction D using Multiset.induction with
      | empty => simp
      | cons H D ih =>
        simp only [coverMultiplicity_cons, Finset.sum_add_distrib, Multiset.card_cons]
        have hle : (∑ p ∈ triangularGrid 1 n, if p ∈ H then 1 else 0) ≤ 1 := by
          simpa [Finset.sum_boole] using hsingle H
        omega
    exact hgen C
  have hcard_grid : (triangularGrid 1 n).card = n := by
    rw [triangularGrid_def, Finset.card_map]
    have hbij : (triangularGridInt 1 n).card = (Finset.range n).card := by
      refine Finset.card_bij (fun x _ ↦ x 0) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
        (fun m hm ↦ ?_)
      · simp only [mem_triangularGridInt_iff, Fin.sum_univ_one] at hx
        exact Finset.mem_range.mpr hx
      · ext i; fin_cases i; exact h
      · exact ⟨fun _ ↦ m, by simp [Finset.mem_range.mp hm], rfl⟩
    simpa using hbij
  have hcov : k * n ≤ ∑ p ∈ triangularGrid 1 n, coverMultiplicity C p := by
    calc
      k * n = ∑ _p ∈ triangularGrid 1 n, k := by
            rw [Finset.sum_const, smul_eq_mul, hcard_grid, mul_comm]
      _ ≤ ∑ p ∈ triangularGrid 1 n, coverMultiplicity C p := Finset.sum_le_sum hC
  exact hcov.trans hsum

/-- In dimension $d = 1$, $f_{\mathrm{std}}(n, 1, k) = k n$. -/
theorem stdCoverNum_dim_one (n k : ℕ) : stdCoverNum n 1 k = k * n := by
  apply le_antisymm
  · exact (stdCoverNum_le_card (isStdKCover_trivialStdKCover n Nat.one_pos k)).trans
      (le_of_eq (card_trivialStdKCover n Nat.one_pos k))
  · rw [← coverNum_dim_one n k]
    exact coverNum_le_stdCoverNum n Nat.one_pos k

/-! ### 4. Fractional Covers and Weak LP Duality -/

/-- Total weight $\sum_H w(H)$ of a finitely supported hyperplane weight assignment. -/
def fractionalCoverWeight {d : ℕ} (w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ) : ℝ :=
  w.sum fun _ r ↦ r

lemma fractionalCoverWeight_def {d : ℕ} (w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ) :
    fractionalCoverWeight w = w.sum fun _ r ↦ r := by rfl

/-- Predicate that a finitely supported nonnegative weight function `w` on affine hyperplanes is a
fractional cover of $T_d(n)$. -/
def IsFractionalCover (n d : ℕ) (w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ) : Prop :=
  (∀ H, 0 ≤ w H) ∧
    ∀ p ∈ triangularGrid d n,
      (1 : ℝ) ≤ w.sum fun H r ↦ by classical exact if p ∈ H then r else 0

lemma isFractionalCover_def (n d : ℕ) (w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ) :
    IsFractionalCover n d w ↔
      (∀ H, 0 ≤ w H) ∧
        ∀ p ∈ triangularGrid d n,
          (1 : ℝ) ≤ w.sum fun H r ↦ by classical exact if p ∈ H then r else 0 := by
  rfl

@[simp]
lemma isFractionalCover_iff {n d : ℕ} {w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ} :
    IsFractionalCover n d w ↔
      (∀ H, 0 ≤ w H) ∧
        ∀ p ∈ triangularGrid d n,
          (1 : ℝ) ≤ w.sum fun H r ↦ by classical exact if p ∈ H then r else 0 := by
  rfl

/-- The minimum total weight $f^*(n, d)$ of a fractional cover of $T_d(n)$. -/
noncomputable def fractionalCoverNum (n d : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ w, IsFractionalCover n d w ∧ fractionalCoverWeight w = t }

lemma fractionalCoverNum_def (n d : ℕ) :
    fractionalCoverNum n d =
      sInf { t : ℝ | ∃ w, IsFractionalCover n d w ∧ fractionalCoverWeight w = t } := by rfl

lemma fractionalCoverWeight_nonneg {d : ℕ} {w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ}
    (hw : ∀ H, 0 ≤ w H) : 0 ≤ fractionalCoverWeight w :=
  Finset.sum_nonneg fun H _ ↦ hw H

private lemma bddBelow_fractionalCoverWeights (n d : ℕ) :
    BddBelow { t : ℝ | ∃ w, IsFractionalCover n d w ∧ fractionalCoverWeight w = t } :=
  ⟨0, by rintro t ⟨w, hw, rfl⟩; exact fractionalCoverWeight_nonneg hw.1⟩

private lemma sum_toFinset_count_eq_card {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∑ x ∈ s.toFinset, s.count x = s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact or_iff_right_of_imp (· ▸ ha)
      rw [hfin, Multiset.card_cons, ← ih]
      have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun x ↦ s.count x) hmem]
      have hrest : ∑ x ∈ s.toFinset.erase a, Multiset.count x (a ::ₘ s) =
          ∑ x ∈ s.toFinset.erase a, s.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]
      omega
    · have hnotmem : a ∉ s.toFinset := by simpa using ha
      rw [Multiset.toFinset_cons, Finset.sum_insert hnotmem, Multiset.card_cons, ← ih]
      have hrest : ∑ x ∈ s.toFinset, Multiset.count x (a ::ₘ s) =
          ∑ x ∈ s.toFinset, s.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ hnotmem (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
      omega

/-- Convert a multiset $k$-cover (`k > 0`) into a fractional cover by scaling by `1 / k`. -/
noncomputable def multisetToFractional {d : ℕ}
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (k : ℕ) :
    AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ := by
  classical
  exact Finsupp.onFinset C.toFinset (fun H ↦ (C.count H : ℝ) / (k : ℝ)) fun H hH ↦ by
    by_contra hnot
    have h0 : C.count H = 0 := Multiset.count_eq_zero.mpr (by simpa using hnot)
    simp [h0] at hH

private lemma isFractionalCover_multisetToFractional {n d k : ℕ} (hk : 0 < k)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsKCover n d k C) :
    IsFractionalCover n d (multisetToFractional C k) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨fun H ↦ ?_, fun p hp ↦ ?_⟩
  · unfold multisetToFractional
    rw [Finsupp.onFinset_apply]
    positivity
  have hsum : (multisetToFractional C k).sum (fun H r ↦ if p ∈ H then r else (0 : ℝ)) =
      (coverMultiplicity C p : ℝ) / (k : ℝ) := by
    have hsub : (multisetToFractional C k).support ⊆ C.toFinset := by
      unfold multisetToFractional
      exact Finsupp.support_onFinset_subset
    rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)]
    simp only [multisetToFractional, Finsupp.onFinset_apply]
    have hmul : (coverMultiplicity C p : ℝ) =
        ∑ H ∈ C.toFinset, if p ∈ H then (C.count H : ℝ) else 0 := by
      have hnat : coverMultiplicity C p = ∑ H ∈ C.toFinset, if p ∈ H then C.count H else 0 := by
        rw [coverMultiplicity_def, Multiset.countP_eq_card_filter]
        rw [← sum_toFinset_count_eq_card (C.filter fun H ↦ p ∈ H)]
        rw [Finset.sum_ite]
        have hflt : (C.filter fun H ↦ p ∈ H).toFinset = C.toFinset.filter (fun H ↦ p ∈ H) := by
          ext H; simp
        rw [hflt, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun H hH ↦ ?_
        have hpH : p ∈ H := (Finset.mem_filter.mp hH).2
        exact Multiset.count_filter_of_pos (p := fun H ↦ p ∈ H) hpH
      exact_mod_cast hnat
    rw [hmul, Finset.sum_div]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    split_ifs <;> simp [zero_div]
  rw [hsum, one_le_div hkpos]
  exact_mod_cast hC p hp

private lemma weight_multisetToFractional {d : ℕ}
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (k : ℕ) :
    fractionalCoverWeight (multisetToFractional C k) = (C.card : ℝ) / (k : ℝ) := by
  classical
  have hsub : (multisetToFractional C k).support ⊆ C.toFinset := by
    unfold multisetToFractional
    exact Finsupp.support_onFinset_subset
  rw [fractionalCoverWeight_def, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
  simp only [multisetToFractional, Finsupp.onFinset_apply, ← Finset.sum_div]
  have hcard : (C.card : ℝ) = ∑ H ∈ C.toFinset, (C.count H : ℝ) := by
    exact_mod_cast (sum_toFinset_count_eq_card C).symm
  rw [hcard]

private lemma nonempty_fractionalCoverWeights (n : ℕ) {d : ℕ} (hd : 0 < d) :
    { t : ℝ | ∃ w, IsFractionalCover n d w ∧ fractionalCoverWeight w = t }.Nonempty :=
  ⟨(n : ℝ), multisetToFractional (trivialStdKCover n hd 1) 1,
    isFractionalCover_multisetToFractional Nat.one_pos (isStdKCover_trivialStdKCover n hd 1).1,
    by rw [weight_multisetToFractional, card_trivialStdKCover]; simp⟩

lemma fractionalCoverNum_le {n d : ℕ} {w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ}
    (hw : IsFractionalCover n d w) :
    fractionalCoverNum n d ≤ fractionalCoverWeight w := by
  rw [fractionalCoverNum_def]
  exact csInf_le (bddBelow_fractionalCoverWeights n d) ⟨w, hw, rfl⟩

lemma le_fractionalCoverNum {n d : ℕ} (hd : 0 < d) {t : ℝ}
    (h : ∀ w, IsFractionalCover n d w → t ≤ fractionalCoverWeight w) :
    t ≤ fractionalCoverNum n d := by
  rw [fractionalCoverNum_def]
  exact le_csInf (nonempty_fractionalCoverWeights n hd) fun _ ⟨w, hw, hr⟩ ↦ hr ▸ h w hw

/-- Weak LP duality: any nonnegative mass assignment on $T_d(n)$ giving every affine hyperplane
total mass at most $1$ yields a lower bound on $f^*(n, d)$. -/
theorem le_fractionalCoverNum_of_mass {n d : ℕ} (hd : 0 < d) (m : (Fin d → ℝ) → ℝ)
    (hm_nonneg : ∀ p ∈ triangularGrid d n, 0 ≤ m p)
    (hm_line : ∀ H : AffineHyperplane ℝ (Fin d → ℝ),
      ∑ p ∈ triangularGrid d n, (by classical exact if p ∈ H then m p else 0) ≤ (1 : ℝ)) :
    ∑ p ∈ triangularGrid d n, m p ≤ fractionalCoverNum n d := by
  classical
  refine le_fractionalCoverNum hd fun w hw ↦ ?_
  calc
    ∑ p ∈ triangularGrid d n, m p
        = ∑ p ∈ triangularGrid d n, m p * 1 := by simp
    _ ≤ ∑ p ∈ triangularGrid d n,
          m p * (w.sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact mul_le_mul_of_nonneg_left (hw.2 p hp) (hm_nonneg p hp)
    _ = ∑ p ∈ triangularGrid d n,
          ∑ H ∈ w.support, if p ∈ H then w H * m p else (0 : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ H ∈ w.support, ∑ p ∈ triangularGrid d n, if p ∈ H then w H * m p else (0 : ℝ) :=
          Finset.sum_comm
    _ = ∑ H ∈ w.support, w H * ∑ p ∈ triangularGrid d n, if p ∈ H then m p else (0 : ℝ) := by
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> ring
    _ ≤ ∑ H ∈ w.support, w H * 1 := by
          refine Finset.sum_le_sum fun H _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hm_line H) (hw.1 H)
    _ = fractionalCoverWeight w := by
          simp [fractionalCoverWeight_def, Finsupp.sum]

/-- Inequality `eq:fractionaltointegerbound`: $k f^*(n, d) \le f(n, d, k)$ for all $d > 0$. -/
theorem mul_fractionalCoverNum_le_coverNum (n : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (k : ℝ) * fractionalCoverNum n d ≤ (coverNum n d k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq n hd k
    have hle := fractionalCoverNum_le (isFractionalCover_multisetToFractional hk hC)
    rw [weight_multisetToFractional, hcard] at hle
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (le_div_iff₀' hkpos).mp hle

end

end Papers.arxiv_2307_13257
