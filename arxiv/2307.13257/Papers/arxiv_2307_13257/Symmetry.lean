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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Symmetries, Boundary Peeling, and Dimension Monotonicity on $T_d(n)$

Core symmetry and peeling infrastructure for `arXiv:2307.13257v1`:

- Coordinate-swap (`swapCoordEquiv`) and barycentric-reflection (`baryFlipEquiv`) affine
  symmetries of $T_d(n)$ preserving standard and bounding hyperplanes.
- Observation `boundary`: deleting a bounding hyperplane leaves an affine copy of $T_d(n - 1)$.
- Dimension antitonicity (Remark, line 841): $f(n, d + 1, k) \le f(n, d, k)$.

## Main declarations

- `swapCoordEquiv`, `baryFlipEquiv`: affine symmetries of $T_d(n)$.
- `obs_boundary_cover`, `obs_boundary_std`, `obs_boundary`, `obs_boundary_std_bound`:
  Observation `boundary`.
- `coverNum_antitone_dim`: dimension antitonicity (Remark, line 841).

## Source correspondence

- `arXiv:2307.13257v1` Observation `boundary` (line 386) and Section 3 Remark (line 841).
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Affine Symmetries of $T_d(n)$ -/

/-- Affine equivalence of $\mathbb{R}^d$ swapping coordinates `i` and `j`. -/
noncomputable def swapCoordEquiv {d : ℕ} (i j : Fin d) : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap i j)).toAffineEquiv

@[simp]
lemma swapCoordEquiv_apply {d : ℕ} (i j : Fin d) (x : Fin d → ℝ) (k : Fin d) :
    swapCoordEquiv i j x k = x (Equiv.swap i j k) := by
  rfl

@[simp]
lemma swapCoordEquiv_symm {d : ℕ} (i j : Fin d) :
    (swapCoordEquiv i j).symm = swapCoordEquiv i j := by
  ext x k
  change x ((Equiv.swap i j).symm k) = x (Equiv.swap i j k)
  simp

lemma swapCoordEquiv_mem_triangularGrid_iff {d n : ℕ} (i j : Fin d) (p : Fin d → ℝ) :
    swapCoordEquiv i j p ∈ triangularGrid d n ↔ p ∈ triangularGrid d n := by
  simp only [mem_triangularGrid_iff]
  constructor
  · rintro ⟨x, hx, hxp⟩
    refine ⟨x ∘ Equiv.swap i j, ?_, ?_⟩
    · simpa [Equiv.sum_comp] using hx
    · ext k
      have hk := congrFun hxp (Equiv.swap i j k)
      simpa using hk
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Equiv.swap i j, ?_, ?_⟩
    · simpa [Equiv.sum_comp] using hx
    · ext k; simp

private noncomputable def baryFlipLinear {d : ℕ} (i : Fin d) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofInvolutive
    { toFun := fun x k ↦ by classical exact if k = i then -∑ j : Fin d, x j else x k
      map_add' := fun x y ↦ by
        classical
        ext k
        simp only [Pi.add_apply]
        split_ifs
        · simp [Finset.sum_add_distrib, neg_add_rev, add_comm]
        · rfl
      map_smul' := fun r x ↦ by
        classical
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp [Finset.mul_sum]
        · rfl }
    fun x ↦ by
      classical
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
        have hsum : ∑ j : Fin d, (if j = k then -∑ m : Fin d, x m else x j) = -x k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have herase : ∑ j ∈ Finset.univ.erase k,
              (if j = k then -∑ m : Fin d, x m else x j) =
              ∑ j ∈ Finset.univ.erase k, x j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          rw [herase, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ← Finset.add_sum_erase _ x (Finset.mem_univ k)]
          ring
        rw [hsum, neg_neg]
      · simp [hki]

/-- Affine involution of $\mathbb{R}^d$ exchanging $x_i$ with $(n - 1) - \sum_j x_j$ and fixing
all other coordinates. -/
noncomputable def baryFlipEquiv {d : ℕ} (n : ℕ) (i : Fin d) : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  (baryFlipLinear i).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ (Pi.single i ((n - 1 : ℕ) : ℝ)))

lemma baryFlipEquiv_apply {d : ℕ} (n : ℕ) (i : Fin d) (x : Fin d → ℝ) (k : Fin d) :
    baryFlipEquiv n i x k =
      by classical exact if k = i then ((n - 1 : ℕ) : ℝ) - ∑ j : Fin d, x j else x k := by
  classical
  simp only [baryFlipEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    AffineEquiv.vaddConst_apply, vadd_eq_add, Pi.add_apply]
  change (if k = i then -∑ j : Fin d, x j else x k) +
    Pi.single (M := fun _ : Fin d ↦ ℝ) i ((n - 1 : ℕ) : ℝ) k = _
  split_ifs with hki
  · subst hki
    simp [sub_eq_add_neg, add_comm]
  · simp [Pi.single_eq_of_ne hki]

private lemma sum_baryFlipEquiv {d : ℕ} (n : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    ∑ j : Fin d, baryFlipEquiv n i x j = ((n - 1 : ℕ) : ℝ) - x i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have herase : ∑ j ∈ Finset.univ.erase i, baryFlipEquiv n i x j =
      ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [baryFlipEquiv_apply]
      simp [Finset.ne_of_mem_erase hj]
  rw [herase, baryFlipEquiv_apply]
  simp only [↓reduceIte]
  rw [← Finset.add_sum_erase _ x (Finset.mem_univ i)]
  ring

lemma baryFlipEquiv_involutive {d : ℕ} (n : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    baryFlipEquiv n i (baryFlipEquiv n i x) = x := by
  classical
  ext k
  rw [baryFlipEquiv_apply]
  split_ifs with hki
  · subst hki
    rw [sum_baryFlipEquiv]
    ring
  · rw [baryFlipEquiv_apply]
    simp [hki]

@[simp]
lemma baryFlipEquiv_symm {d : ℕ} (n : ℕ) (i : Fin d) :
    (baryFlipEquiv n i).symm = baryFlipEquiv n i := by
  refine AffineEquiv.ext fun x ↦ ?_
  apply (baryFlipEquiv n i).injective
  rw [AffineEquiv.apply_symm_apply, baryFlipEquiv_involutive]

lemma baryFlipEquiv_mem_triangularGrid_iff {d n : ℕ} (hn : 0 < n) (i : Fin d) (p : Fin d → ℝ) :
    baryFlipEquiv n i p ∈ triangularGrid d n ↔ p ∈ triangularGrid d n := by
  classical
  have hfwd : ∀ q ∈ triangularGrid d n, baryFlipEquiv n i q ∈ triangularGrid d n := by
    intro q hq
    rw [mem_triangularGrid_iff] at hq ⊢
    rcases hq with ⟨x, hx, rfl⟩
    let y : Fin d → ℕ := fun k ↦ if k = i then (n - 1) - ∑ j : Fin d, x j else x k
    refine ⟨y, ?_, ?_⟩
    · have hsum_y : ∑ k : Fin d, y k = (n - 1) - x i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have herase : ∑ k ∈ Finset.univ.erase i, y k = ∑ k ∈ Finset.univ.erase i, x k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [y, Finset.ne_of_mem_erase hk]
        have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        rw [herase]
        simp only [y, ↓reduceIte]
        omega
      omega
    · ext k
      rw [baryFlipEquiv_apply]
      split_ifs with hki
      · simp only [y, hki, ↓reduceIte]
        have hle : ∑ j : Fin d, x j ≤ n - 1 := by omega
        rw [Nat.cast_sub hle, Nat.cast_sum]
      · simp [y, hki]
  refine ⟨fun h ↦ ?_, hfwd p⟩
  have h2 := hfwd _ h
  rwa [baryFlipEquiv_involutive] at h2

lemma baryFlipEquiv_map_coordHyperplane_self {d n : ℕ} (hd : 0 < d) (i : Fin d) (c : ℝ) :
    (coordHyperplane i c).map (baryFlipEquiv n i) =
      diagHyperplane hd (((n - 1 : ℕ) : ℝ) - c) := by
  ext x
  simp only [AffineHyperplane.mem_map_iff, baryFlipEquiv_symm, mem_coordHyperplane_iff,
    mem_diagHyperplane_iff, baryFlipEquiv_apply, ↓reduceIte]
  constructor <;> intro h <;> linarith

lemma baryFlipEquiv_map_coordHyperplane_ne {d n : ℕ} {i j : Fin d} (hij : j ≠ i) (c : ℝ) :
    (coordHyperplane j c).map (baryFlipEquiv n i) = coordHyperplane j c := by
  ext x
  simp [AffineHyperplane.mem_map_iff, baryFlipEquiv_apply, hij]

lemma baryFlipEquiv_map_diagHyperplane {d n : ℕ} (hd : 0 < d) (i : Fin d) (c : ℝ) :
    (diagHyperplane hd c).map (baryFlipEquiv n i) =
      coordHyperplane i (((n - 1 : ℕ) : ℝ) - c) := by
  ext x
  rw [AffineHyperplane.mem_map_iff, baryFlipEquiv_symm, mem_diagHyperplane_iff,
    mem_coordHyperplane_iff, sum_baryFlipEquiv]
  constructor <;> intro h <;> linarith

lemma baryFlipEquiv_map_isStandardHyperplane {d n : ℕ} (i : Fin d)
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : IsStandardHyperplane d n H) :
    IsStandardHyperplane d n (H.map (baryFlipEquiv n i)) := by
  have hd : 0 < d := Fin.pos i
  rw [isStandardHyperplane_iff] at hH ⊢
  rcases hH with ⟨j, c, hc, rfl⟩ | ⟨hd', c, hc, rfl⟩
  · by_cases hji : j = i
    · subst hji
      rw [baryFlipEquiv_map_coordHyperplane_self hd j (c : ℝ)]
      refine Or.inr ⟨hd, c, hc, ?_⟩
      congr 1
      rw [Nat.cast_sub (by omega : c ≤ n - 1)]
    · rw [baryFlipEquiv_map_coordHyperplane_ne hji (c : ℝ)]
      exact Or.inl ⟨j, c, hc, rfl⟩
  · rw [baryFlipEquiv_map_diagHyperplane hd' i]
    refine Or.inl ⟨i, c, hc, ?_⟩
    congr 1
    rw [Nat.cast_sub (by omega : c ≤ n - 1)]
    ring

lemma baryFlipEquiv_isKCover {d n k : ℕ} (hn : 0 < n) (i : Fin d)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsKCover n d k C) :
    IsKCover n d k (C.map (AffineHyperplane.map (baryFlipEquiv n i))) := by
  rw [isKCover_iff] at hC ⊢
  intro p hp
  have hmem : baryFlipEquiv n i p ∈ triangularGrid d n :=
    (baryFlipEquiv_mem_triangularGrid_iff hn i p).mpr hp
  have hmul := coverMultiplicity_map_affineEquiv (baryFlipEquiv n i) C (baryFlipEquiv n i p)
  rw [baryFlipEquiv_involutive] at hmul
  rw [hmul]
  exact hC _ hmem

lemma baryFlipEquiv_isStdKCover {d n k : ℕ} (hn : 0 < n) (i : Fin d)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsStdKCover n d k C) :
    IsStdKCover n d k (C.map (AffineHyperplane.map (baryFlipEquiv n i))) := by
  rw [isStdKCover_iff] at hC ⊢
  refine ⟨baryFlipEquiv_isKCover hn i hC.1, fun H hH ↦ ?_⟩
  rcases Multiset.mem_map.mp hH with ⟨H₀, hH₀, rfl⟩
  exact baryFlipEquiv_map_isStandardHyperplane i (hC.2 H₀ hH₀)

/-! ### 2. Observation `boundary`: Deleting a Bounding Hyperplane -/

private noncomputable def shiftCoordEquiv {d : ℕ} (i : Fin d) (t : ℝ) :
    (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  AffineEquiv.vaddConst ℝ (Pi.single i t)

private lemma shiftCoordEquiv_apply {d : ℕ} (i : Fin d) (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    shiftCoordEquiv i t x k = by classical exact if k = i then x k + t else x k := by
  classical
  simp only [shiftCoordEquiv, AffineEquiv.vaddConst_apply, vadd_eq_add, Pi.add_apply]
  split_ifs with hki
  · subst hki; simp [add_comm]
  · simp [Pi.single_eq_of_ne hki]

private lemma sum_shiftCoordEquiv {d : ℕ} (i : Fin d) (t : ℝ) (x : Fin d → ℝ) :
    ∑ m : Fin d, shiftCoordEquiv i t x m = (∑ m : Fin d, x m) + t := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ x (Finset.mem_univ i)]
  have herase : ∑ m ∈ Finset.univ.erase i, shiftCoordEquiv i t x m =
      ∑ m ∈ Finset.univ.erase i, x m :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [shiftCoordEquiv_apply]
      simp [Finset.ne_of_mem_erase hm]
  rw [herase, shiftCoordEquiv_apply]
  simp only [↓reduceIte]
  ring

private lemma shiftCoordEquiv_mem_triangularGrid {d n : ℕ} (i : Fin d) {p : Fin d → ℝ}
    (hp : p ∈ triangularGrid d (n - 1)) :
    shiftCoordEquiv i 1 p ∈ triangularGrid d n ∧
      shiftCoordEquiv i 1 p ∉ coordHyperplane i 0 := by
  classical
  rw [mem_triangularGrid_iff] at hp
  rcases hp with ⟨x, hx, rfl⟩
  constructor
  · rw [mem_triangularGrid_iff]
    let y : Fin d → ℕ := fun k ↦ if k = i then x k + 1 else x k
    refine ⟨y, ?_, ?_⟩
    · have hsum : ∑ k : Fin d, y k = (∑ k : Fin d, x k) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ x (Finset.mem_univ i)]
        have herase : ∑ k ∈ Finset.univ.erase i, y k = ∑ k ∈ Finset.univ.erase i, x k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [y, Finset.ne_of_mem_erase hk]
        rw [herase]
        simp only [y, ↓reduceIte]
        omega
      omega
    · ext k
      rw [shiftCoordEquiv_apply]
      split_ifs with hki <;> simp [y, hki]
  · rw [mem_coordHyperplane_iff, shiftCoordEquiv_apply]
    simp only [↓reduceIte]
    positivity

private lemma obs_boundary_coord {n d k : ℕ} (hn : 1 ≤ n) (i : Fin d)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsKCover n d k C) :
    ∃ C' : Multiset (AffineHyperplane ℝ (Fin d → ℝ)),
      IsKCover (n - 1) d k C' ∧
        C'.card + (by classical exact C.count (coordHyperplane i 0)) ≤ C.card ∧
        ((∀ H ∈ C, IsStandardHyperplane d n H) →
          ∀ H ∈ C', IsStandardHyperplane d (n - 1) H) := by
  classical
  let H₀ := coordHyperplane i 0
  let C₁ := C.filter fun H ↦ H ≠ H₀
  let e := (shiftCoordEquiv i 1).symm
  let C₂ := C₁.map (AffineHyperplane.map e)
  have hC₂_cov_all : IsKCover (n - 1) d k C₂ := by
    rw [isKCover_iff]
    intro p hp
    have hmem := (shiftCoordEquiv_mem_triangularGrid i hp).1
    have hnot := (shiftCoordEquiv_mem_triangularGrid i hp).2
    have hcov := (isKCover_iff.mp hC) _ hmem
    have hC₁_cov : coverMultiplicity C₁ (shiftCoordEquiv i 1 p) =
        coverMultiplicity C (shiftCoordEquiv i 1 p) := by
      have hsplit := coverMultiplicity_filter_add_not C (fun H ↦ H ≠ H₀) (shiftCoordEquiv i 1 p)
      have hzero : coverMultiplicity (C.filter fun H ↦ ¬ H ≠ H₀) (shiftCoordEquiv i 1 p) = 0 := by
        rw [coverMultiplicity_def, Multiset.countP_eq_zero]
        intro H hH
        have heq : H = H₀ := by simpa using (Multiset.mem_filter.mp hH).2
        exact heq ▸ hnot
      change coverMultiplicity (C.filter fun H ↦ H ≠ H₀) _ = _
      omega
    have hC₂_cov : coverMultiplicity C₂ p = coverMultiplicity C₁ (shiftCoordEquiv i 1 p) := by
      have h := coverMultiplicity_map_affineEquiv e C₁ (shiftCoordEquiv i 1 p)
      simpa [e, C₂] using h
    omega
  have hcard_base : C₂.card + C.count H₀ = C.card := by
    have hcard₂ : C₂.card = C₁.card := Multiset.card_map _ _
    have h := congrArg Multiset.card (Multiset.filter_add_not (fun H ↦ H ≠ H₀) C)
    rw [Multiset.card_add] at h
    have hcnt : (C.filter fun H ↦ ¬ H ≠ H₀).card = C.count H₀ := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
      exact Multiset.filter_congr fun H _ ↦ by simp [eq_comm]
    dsimp only [C₁] at hcard₂
    omega
  by_cases hstd : ∀ H ∈ C, IsStandardHyperplane d n H
  · let C' := C₂.filter fun H ↦ IsStandardHyperplane d (n - 1) H
    refine ⟨C', ?_, ?_, fun _ H hH ↦ (Multiset.mem_filter.mp hH).2⟩
    · rw [isKCover_iff]
      intro p hp
      have hcov₂ := isKCover_iff.mp hC₂_cov_all p hp
      have hsp := coverMultiplicity_filter_add_not C₂ (fun H ↦ IsStandardHyperplane d (n - 1) H) p
      have hzero : coverMultiplicity (C₂.filter fun H ↦ ¬ IsStandardHyperplane d (n - 1) H) p =
          0 := by
        rw [coverMultiplicity_def, Multiset.countP_eq_zero]
        intro H hH hpH
        have hmem₂ := (Multiset.mem_filter.mp hH).1
        have hnotstd := (Multiset.mem_filter.mp hH).2
        rcases Multiset.mem_map.mp hmem₂ with ⟨H₁, hH₁, rfl⟩
        have hH₁_mem := (Multiset.mem_filter.mp hH₁).1
        have hH₁_ne : H₁ ≠ H₀ := (Multiset.mem_filter.mp hH₁).2
        have hp_in_H₁ : shiftCoordEquiv i 1 p ∈ H₁ := by
          have h1 := (AffineHyperplane.mem_map_iff e).mp hpH
          exact h1
        rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
        rcases isStandardHyperplane_iff.mp (hstd H₁ hH₁_mem) with
          ⟨j, c, hc, rfl⟩ | ⟨hd', c, hc, rfl⟩
        · by_cases hji : j = i
          · subst hji
            have hcpos : 0 < c := by
              rcases Nat.eq_zero_or_pos c with rfl | hpos
              · exact absurd (by simp [H₀]) hH₁_ne
              · exact hpos
            apply hnotstd
            rw [isStandardHyperplane_iff]
            refine Or.inl ⟨j, c - 1, by omega, ?_⟩
            ext q
            rw [AffineHyperplane.mem_map_iff, mem_coordHyperplane_iff, mem_coordHyperplane_iff]
            change shiftCoordEquiv j 1 q j = (c : ℝ) ↔ q j = ((c - 1 : ℕ) : ℝ)
            rw [shiftCoordEquiv_apply]
            simp only [↓reduceIte]
            rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
            constructor <;> intro h <;> linarith
          · have hcx : x j = c := by
              rw [mem_coordHyperplane_iff, shiftCoordEquiv_apply] at hp_in_H₁
              simp only [hji, ↓reduceIte] at hp_in_H₁
              exact Nat.cast_injective hp_in_H₁
            have hle : x j ≤ ∑ m : Fin d, x m :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            apply hnotstd
            rw [isStandardHyperplane_iff]
            refine Or.inl ⟨j, c, by omega, ?_⟩
            ext q
            rw [AffineHyperplane.mem_map_iff, mem_coordHyperplane_iff, mem_coordHyperplane_iff]
            change shiftCoordEquiv i 1 q j = (c : ℝ) ↔ q j = (c : ℝ)
            rw [shiftCoordEquiv_apply]
            simp [hji]
        · rw [mem_diagHyperplane_iff, sum_shiftCoordEquiv] at hp_in_H₁
          have hsum_cast : (∑ m : Fin d, (x m : ℝ)) + 1 = ((∑ m : Fin d, x m) + 1 : ℕ) := by
            push_cast; rfl
          rw [hsum_cast] at hp_in_H₁
          have hceq : (∑ m : Fin d, x m) + 1 = n - 1 - c := Nat.cast_injective hp_in_H₁
          apply hnotstd
          rw [isStandardHyperplane_iff]
          refine Or.inr ⟨hd', c, by omega, ?_⟩
          ext q
          rw [AffineHyperplane.mem_map_iff, mem_diagHyperplane_iff, mem_diagHyperplane_iff]
          change ∑ m : Fin d, shiftCoordEquiv i 1 q m = ((n - 1 - c : ℕ) : ℝ) ↔ _
          rw [sum_shiftCoordEquiv]
          have hsub : n - 1 - c = (n - 1 - 1 - c) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
          constructor <;> intro h <;> linarith
      change k ≤ coverMultiplicity (C₂.filter fun H ↦ IsStandardHyperplane d (n - 1) H) p
      omega
    · have hle : C'.card ≤ C₂.card := Multiset.card_le_card (Multiset.filter_le _ _)
      dsimp only [H₀] at hcard_base
      omega
  · exact ⟨C₂, hC₂_cov_all, hcard_base.le, fun h ↦ absurd h hstd⟩

/-- Observation `boundary` (structural form): removing all copies of a bounding hyperplane `H`
from a $k$-cover `C` of $T_d(n)$ produces a $k$-cover of $T_d(n - 1)$ with cardinality reduced
by at least the multiplicity of `H` in `C`. -/
theorem obs_boundary_cover {n d k : ℕ} (hn : 1 ≤ n)
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : IsBoundingHyperplane d n H)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsKCover n d k C) :
    coverNum (n - 1) d k + (by classical exact C.count H) ≤ C.card := by
  classical
  rcases isBoundingHyperplane_iff.mp hH with ⟨_, ⟨i, rfl⟩ | ⟨hd, rfl⟩⟩
  · obtain ⟨C', hC', hcard, _⟩ := obs_boundary_coord hn i hC
    exact (Nat.add_le_add_right (coverNum_le_card hC') _).trans hcard
  · let i : Fin d := ⟨0, hd⟩
    let e := baryFlipEquiv n i
    let C₁ := C.map (AffineHyperplane.map e)
    have hC₁ : IsKCover n d k C₁ := baryFlipEquiv_isKCover (by omega) i hC
    have hmap : (diagHyperplane hd ((n - 1 : ℕ) : ℝ)).map e = coordHyperplane i 0 := by
      rw [baryFlipEquiv_map_diagHyperplane hd i]; simp
    have hcnt : C₁.count (coordHyperplane i 0) = C.count (diagHyperplane hd ((n - 1 : ℕ) : ℝ)) := by
      rw [← hmap]
      exact Multiset.count_map_eq_count' (AffineHyperplane.map e) _
        (AffineHyperplane.map e).injective _
    obtain ⟨C', hC', hcard, _⟩ := obs_boundary_coord hn i hC₁
    have hcard₁ : C₁.card = C.card := Multiset.card_map _ _
    have hle := coverNum_le_card hC'
    omega

/-- Observation `boundary` for standard $k$-covers (`stdCoverNum`). -/
theorem obs_boundary_std {n d k : ℕ} (hn : 1 ≤ n)
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : IsBoundingHyperplane d n H)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsStdKCover n d k C) :
    stdCoverNum (n - 1) d k + (by classical exact C.count H) ≤ C.card := by
  classical
  rcases isBoundingHyperplane_iff.mp hH with ⟨_, ⟨i, rfl⟩ | ⟨hd, rfl⟩⟩
  · obtain ⟨C', hC', hcard, hstd'⟩ := obs_boundary_coord hn i (isStdKCover_iff.mp hC).1
    exact (Nat.add_le_add_right
      (stdCoverNum_le_card (isStdKCover_iff.mpr ⟨hC', hstd' (isStdKCover_iff.mp hC).2⟩)) _).trans
      hcard
  · let i : Fin d := ⟨0, hd⟩
    let e := baryFlipEquiv n i
    let C₁ := C.map (AffineHyperplane.map e)
    have hC₁ : IsStdKCover n d k C₁ := baryFlipEquiv_isStdKCover (by omega) i hC
    have hmap : (diagHyperplane hd ((n - 1 : ℕ) : ℝ)).map e = coordHyperplane i 0 := by
      rw [baryFlipEquiv_map_diagHyperplane hd i]; simp
    have hcnt : C₁.count (coordHyperplane i 0) = C.count (diagHyperplane hd ((n - 1 : ℕ) : ℝ)) := by
      rw [← hmap]
      exact Multiset.count_map_eq_count' (AffineHyperplane.map e) _
        (AffineHyperplane.map e).injective _
    obtain ⟨C', hC', hcard, hstd'⟩ := obs_boundary_coord hn i (isStdKCover_iff.mp hC₁).1
    have hcard₁ : C₁.card = C.card := Multiset.card_map _ _
    have hle := stdCoverNum_le_card (isStdKCover_iff.mpr ⟨hC', hstd' (isStdKCover_iff.mp hC₁).2⟩)
    omega

/-- Observation `boundary` (inductive linear-bound form, `arXiv:2307.13257v1` line 386):
if $f(n - 1, d, k) \ge \alpha (n - 1) + \beta$ and a $k$-cover `C` of $T_d(n)$ uses some bounding
hyperplane with multiplicity at least $\alpha$, then $|C| \ge \alpha n + \beta$. -/
theorem obs_boundary {n d k : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hind : α * ((n - 1 : ℕ) : ℝ) + β ≤ (coverNum (n - 1) d k : ℝ))
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : IsBoundingHyperplane d n H)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsKCover n d k C)
    (hmul : α ≤ ((by classical exact C.count H : ℕ) : ℝ)) :
    α * (n : ℝ) + β ≤ (C.card : ℝ) := by
  have hle : (coverNum (n - 1) d k : ℝ) + ((by classical exact C.count H : ℕ) : ℝ) ≤
      (C.card : ℝ) := by
    exact_mod_cast obs_boundary_cover hn hH hC
  have hn' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  nlinarith

/-- Observation `boundary` (inductive linear-bound form) for standard $k$-covers. -/
theorem obs_boundary_std_bound {n d k : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hind : α * ((n - 1 : ℕ) : ℝ) + β ≤ (stdCoverNum (n - 1) d k : ℝ))
    {H : AffineHyperplane ℝ (Fin d → ℝ)} (hH : IsBoundingHyperplane d n H)
    {C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))} (hC : IsStdKCover n d k C)
    (hmul : α ≤ ((by classical exact C.count H : ℕ) : ℝ)) :
    α * (n : ℝ) + β ≤ (C.card : ℝ) := by
  have hle : (stdCoverNum (n - 1) d k : ℝ) + ((by classical exact C.count H : ℕ) : ℝ) ≤
      (C.card : ℝ) := by
    exact_mod_cast obs_boundary_std hn hH hC
  have hn' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  nlinarith

/-! ### 3. Monotonicity in Dimension (Remark, line 841) -/

private noncomputable def liftHyperplaneDim {d : ℕ} (H : AffineHyperplane ℝ (Fin d → ℝ)) :
    AffineHyperplane ℝ (Fin (d + 1) → ℝ) := by
  classical
  let f := (exists_dual_eq_of_affineHyperplane H).choose
  let hf := (exists_dual_eq_of_affineHyperplane H).choose_spec.choose
  let c := (exists_dual_eq_of_affineHyperplane H).choose_spec.choose_spec.choose
  let initLin : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := Fin.init
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf' : f.comp initLin ≠ 0 := by
    intro h0
    apply hf
    apply LinearMap.ext
    intro v
    have hval := LinearMap.congr_fun h0 (Fin.snoc (α := fun _ ↦ ℝ) v (0 : ℝ))
    have hinit : initLin (Fin.snoc (α := fun _ ↦ ℝ) v (0 : ℝ)) = v := by
      ext i
      change Fin.init (Fin.snoc (α := fun _ ↦ ℝ) v (0 : ℝ)) i = v i
      simp [Fin.init]
    simpa [LinearMap.comp_apply, hinit] using hval
  exact AffineHyperplane.mkOfDual hf' c

private lemma mem_liftHyperplaneDim_iff {d : ℕ} (H : AffineHyperplane ℝ (Fin d → ℝ))
    (x : Fin (d + 1) → ℝ) :
    x ∈ liftHyperplaneDim H ↔ Fin.init x ∈ H := by
  classical
  unfold liftHyperplaneDim
  rw [AffineHyperplane.mem_mkOfDual_iff]
  have hEq := (exists_dual_eq_of_affineHyperplane H).choose_spec.choose_spec.choose_spec
  conv_rhs => rw [hEq]
  rw [AffineHyperplane.mem_mkOfDual_iff]
  rfl

/-- Remark (`arXiv:2307.13257v1` line 841): for fixed $n$ and $k$, $f(n, d, k)$ is non-increasing
in $d \ge 1$. -/
theorem coverNum_antitone_dim {n d k : ℕ} (hd : 1 ≤ d) :
    coverNum n (d + 1) k ≤ coverNum n d k := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq n hd k
  let C' := C.map liftHyperplaneDim
  have hC' : IsKCover n (d + 1) k C' := by
    rw [isKCover_iff]
    intro p hp
    rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
    have hinit : Fin.init (fun i : Fin (d + 1) ↦ (x i : ℝ)) ∈ triangularGrid d n := by
      rw [mem_triangularGrid_iff]
      refine ⟨Fin.init x, ?_, ?_⟩
      · have hsum := Fin.sum_univ_castSucc x
        have hinit_sum : ∑ i : Fin d, Fin.init x i = ∑ i : Fin d, x i.castSucc := rfl
        omega
      · ext i; rfl
    have hmul : coverMultiplicity C' (fun i : Fin (d + 1) ↦ (x i : ℝ)) =
        coverMultiplicity C (Fin.init (fun i : Fin (d + 1) ↦ (x i : ℝ))) := by
      simp only [C', coverMultiplicity_def, Multiset.countP_eq_card_filter, Multiset.filter_map,
        Multiset.card_map]
      congr 1
      exact Multiset.filter_congr fun H _ ↦ mem_liftHyperplaneDim_iff H _
    rw [hmul]
    exact isKCover_iff.mp hC _ hinit
  have hle := coverNum_le_card hC'
  have hcard' : C'.card = C.card := Multiset.card_map _ _
  omega

end

end Papers.arxiv_2307_13257
