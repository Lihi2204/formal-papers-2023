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

public import Papers.arxiv_2307_13257.Symmetry

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate Slicing, Observation `d-2`, and Standard Face-Interior Double Counting

Hyperplane-restriction geometry on $T_d(n)$ for `arXiv:2307.13257v1`:

- General coordinate slicing (`obs_slice_coord`, `obs_slice_coord_std`): restricting hyperplanes
  not parallel to $\{x_i = 0\}$ to the slice $\{x_i = s\}$ induces a cover of $T_{d-1}(n - s)$.
- Observation `d-2` (`obs_d_sub_two`, `obs_d_sub_two_std`): omitting any bounding hyperplane
  from a $k$-cover of $T_{d+1}(n)$ forces cardinality at least $f(n, d, k)$.
- Face-interior double counting (`std_face_interior_double_count`): for standard $k$-covers of
  $T_{d+1}(n)$, every non-bounding hyperplane avoids its parallel face, yielding
  $(d + 2) f_{\mathrm{std}}(n - (d + 1), d, k - m) \le (d + 1) |C_{\mathrm{nb}}|$.

## Source correspondence

- `arXiv:2307.13257v1` Observation `d-2` (line 603).

## Formalization Notes

The face-interior double-counting inequality `std_face_interior_double_count` is proved here for
standard hyperplanes (`IsStdKCover`), where every non-bounding hyperplane misses its parallel
face; see `Papers/arxiv_2307_13257/Errata.lean` for counterexamples showing that non-standard
hyperplanes can intersect all $d + 1$ face interiors when $d \ge 3$.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

private lemma sum_univ_insertNth {α : Type*} [AddCommMonoid α] {d : ℕ}
    (i : Fin (d + 1)) (a : α) (f : Fin d → α) :
    ∑ k : Fin (d + 1), Fin.insertNth i a f k = a + ∑ j : Fin d, f j := by
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-! ### 1. Observation `d-2` and Coordinate Slicing -/

private noncomputable def insertCoordEquiv {d : ℕ} (i : Fin (d + 1)) (s : ℝ) :
    (Fin d → ℝ) ≃ᵃ[ℝ] ↥(coordHyperplane i s) where
  toFun x := ⟨Fin.insertNth (α := fun _ ↦ ℝ) i s x, by simp⟩
  invFun y := Fin.removeNth i y.1
  left_inv x := by ext j; simp
  right_inv y := by
    ext k
    change Fin.insertNth (α := fun _ ↦ ℝ) i s (Fin.removeNth i y.1) k = y.1 k
    have hy : y.1 i = s := mem_coordHyperplane_iff.mp y.2
    have h1 := congrFun (Fin.insertNth_self_removeNth i y.1) k
    have h2 : Fin.insertNth (α := fun _ ↦ ℝ) i s (Fin.removeNth i y.1) =
        Fin.insertNth (α := fun _ ↦ ℝ) i (y.1 i) (Fin.removeNth i y.1) := by
      congr 1; exact hy.symm
    exact (congrFun h2 k).trans h1
  linear :=
    { toFun := fun v ↦ ⟨Fin.insertNth (α := fun _ ↦ ℝ) i 0 v, by
        rw [coordHyperplane_def, AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker]
        simp⟩
      map_add' := fun u v ↦ by
        ext k
        change Fin.insertNth (α := fun _ ↦ ℝ) i 0 (u + v) k =
          Fin.insertNth (α := fun _ ↦ ℝ) i 0 u k + Fin.insertNth (α := fun _ ↦ ℝ) i 0 v k
        by_cases hki : k = i
        · subst hki; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp
      map_smul' := fun r v ↦ by
        ext k
        change Fin.insertNth (α := fun _ ↦ ℝ) i 0 (r • v) k =
          r * Fin.insertNth (α := fun _ ↦ ℝ) i 0 v k
        by_cases hki : k = i
        · subst hki; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp
      invFun := fun w ↦ Fin.removeNth i w.1
      left_inv := fun v ↦ by ext j; simp
      right_inv := fun w ↦ by
        ext k
        have hw : w.1 i = 0 := by
          let v : Fin (d + 1) → ℝ := w.1
          have hmem : v ∈ (coordHyperplane i s).direction := w.2
          rw [coordHyperplane_def, AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker] at hmem
          simpa [v] using hmem
        change Fin.insertNth (α := fun _ ↦ ℝ) i 0 (Fin.removeNth i w.1) k = w.1 k
        have h1 := congrFun (Fin.insertNth_self_removeNth i w.1) k
        have h2 : Fin.insertNth (α := fun _ ↦ ℝ) i 0 (Fin.removeNth i w.1) =
            Fin.insertNth (α := fun _ ↦ ℝ) i (w.1 i) (Fin.removeNth i w.1) := by
          congr 1; exact hw.symm
        exact (congrFun h2 k).trans h1 }
  map_vadd' p v := by
    ext k
    change Fin.insertNth (α := fun _ ↦ ℝ) i s (v + p) k =
      Fin.insertNth (α := fun _ ↦ ℝ) i 0 v k + Fin.insertNth (α := fun _ ↦ ℝ) i s p k
    by_cases hki : k = i
    · subst hki; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      simp

private noncomputable def sliceHyperplane {d : ℕ} (i : Fin (d + 1)) (s : ℝ)
    {H : AffineHyperplane ℝ (Fin (d + 1) → ℝ)}
    (hnp : ¬ H.Parallel (coordHyperplane i 0)) : AffineHyperplane ℝ (Fin d → ℝ) :=
  have hnp' : ¬ H.Parallel (coordHyperplane i s) := fun hpar ↦
    hnp (hpar.trans ((parallel_coordHyperplane_iff).mpr rfl))
  have hne : H ≠ coordHyperplane i s :=
    fun heq ↦ hnp' (heq ▸ AffineHyperplane.Parallel.refl _)
  have hinter : ((coordHyperplane i s : Set (Fin (d + 1) → ℝ)) ∩ (H : Set _)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (coordHyperplane i s : Set (Fin (d + 1) → ℝ)) (H : Set _) :=
      Set.disjoint_iff_inter_eq_empty.mpr hempty
    exact hnp' (AffineHyperplane.parallel_of_disjoint hdisj).symm
  (restrictHyperplane hne hinter).map (insertCoordEquiv i s).symm

private lemma mem_sliceHyperplane_iff {d : ℕ} (i : Fin (d + 1)) (s : ℝ)
    {H : AffineHyperplane ℝ (Fin (d + 1) → ℝ)}
    (hnp : ¬ H.Parallel (coordHyperplane i 0)) (x : Fin d → ℝ) :
    x ∈ sliceHyperplane i s hnp ↔ Fin.insertNth (α := fun _ ↦ ℝ) i s x ∈ H := by
  unfold sliceHyperplane
  rw [AffineHyperplane.mem_map_iff]
  change (insertCoordEquiv i s x) ∈ restrictHyperplane _ _ ↔ _
  rw [mem_restrictHyperplane_iff]
  rfl

private lemma insertNth_mem_triangularGrid {d n s : ℕ} (i : Fin (d + 1)) {p : Fin d → ℝ}
    (hp : p ∈ triangularGrid d (n - s)) :
    Fin.insertNth (α := fun _ ↦ ℝ) i (s : ℝ) p ∈ triangularGrid (d + 1) n := by
  rw [mem_triangularGrid_iff] at hp ⊢
  rcases hp with ⟨x, hx, rfl⟩
  refine ⟨Fin.insertNth i s x, ?_, ?_⟩
  · rw [sum_univ_insertNth]
    omega
  · ext k
    by_cases hki : k = i
    · subst hki; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      simp

private lemma sliceHyperplane_std {d n s : ℕ} (hd : 1 ≤ d) (hs : s < n) (i : Fin (d + 1))
    {H : AffineHyperplane ℝ (Fin (d + 1) → ℝ)}
    (hnp : ¬ H.Parallel (coordHyperplane i 0))
    (hstd : IsStandardHyperplane (d + 1) n H) :
    (∀ p ∈ triangularGrid d (n - s), p ∉ sliceHyperplane i (s : ℝ) hnp) ∨
      IsStandardHyperplane d (n - s) (sliceHyperplane i (s : ℝ) hnp) := by
  rcases isStandardHyperplane_iff.mp hstd with ⟨j, c, hc, rfl⟩ | ⟨_, c, hc, rfl⟩
  · have hji : j ≠ i := fun heq ↦ hnp (heq ▸ (parallel_coordHyperplane_iff).mpr rfl)
    obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hji
    by_cases hclt : c < n - s
    · right
      rw [isStandardHyperplane_iff]
      refine Or.inl ⟨j₀, c, hclt, ?_⟩
      ext x
      rw [mem_sliceHyperplane_iff, mem_coordHyperplane_iff, mem_coordHyperplane_iff]
      simp
    · left
      intro p hp hmem
      rw [mem_sliceHyperplane_iff, mem_coordHyperplane_iff] at hmem
      rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
      simp only [Fin.insertNth_apply_succAbove] at hmem
      have hcx : x j₀ = c := Nat.cast_injective hmem
      have hle : x j₀ ≤ ∑ m : Fin d, x m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      omega
  · by_cases hclt : c < n - s
    · right
      rw [isStandardHyperplane_iff]
      refine Or.inr ⟨hd, c, hclt, ?_⟩
      ext x
      rw [mem_sliceHyperplane_iff, mem_diagHyperplane_iff, mem_diagHyperplane_iff,
        sum_univ_insertNth]
      have hsub : (n - 1 - c : ℕ) = s + (n - s - 1 - c) := by omega
      rw [hsub, Nat.cast_add]
      constructor <;> intro h <;> linarith
    · left
      intro p hp hmem
      rw [mem_sliceHyperplane_iff, mem_diagHyperplane_iff, sum_univ_insertNth] at hmem
      rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
      have hsum : (s : ℝ) + ∑ m : Fin d, (x m : ℝ) = ((s + ∑ m : Fin d, x m : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hsum] at hmem
      have heq : s + ∑ m : Fin d, x m = n - 1 - c := Nat.cast_injective hmem
      omega

private lemma par_filter_coverMultiplicity_le_count {d : ℕ} (i : Fin (d + 1)) (s : ℝ)
    (C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))) (q : Fin (d + 1) → ℝ)
    (hq : q i = s) :
    coverMultiplicity (by classical exact C.filter fun H ↦ H.Parallel (coordHyperplane i 0)) q ≤
      (by classical exact C.count (coordHyperplane i s)) := by
  classical
  have hsub : (C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).filter (fun H ↦ q ∈ H) ≤
      C.filter (fun H ↦ coordHyperplane i s = H) := by
    rw [Multiset.filter_filter]
    refine Multiset.le_iff_count.mpr fun H ↦ ?_
    by_cases hHeq : H = coordHyperplane i s
    · subst hHeq
      rw [Multiset.count_filter_of_pos rfl]
      exact Multiset.count_le_of_le _ (Multiset.filter_le _ _)
    · have hnot : ¬ (q ∈ H ∧ H.Parallel (coordHyperplane i 0)) := by
        rintro ⟨hqH, hpar⟩
        have hpar' : H.Parallel (coordHyperplane i s) :=
          hpar.trans ((parallel_coordHyperplane_iff).mpr rfl)
        rcases AffineHyperplane.eq_or_disjoint_of_parallel hpar' with heq | hdisj
        · exact hHeq heq
        · exact Set.disjoint_left.mp hdisj hqH (mem_coordHyperplane_iff.mpr hq)
      rw [Multiset.count_filter_of_neg
        (p := fun a : AffineHyperplane ℝ (Fin (d + 1) → ℝ) ↦
          q ∈ a ∧ a.Parallel (coordHyperplane i 0))
        hnot]
      exact Nat.zero_le _
  have hcard := Multiset.card_le_card hsub
  rw [← Multiset.countP_eq_card_filter, ← coverMultiplicity_def,
    ← Multiset.count_eq_card_filter_eq] at hcard
  exact hcard

/-- Coordinate-slice restriction bound: for any $k$-cover `C` of $T_{d+1}(n)$ and any $s$,
letting $m$ be the multiplicity of $\{x_i = s\}$ in `C`, the hyperplanes in `C` not parallel to
$\{x_i = 0\}$ induce a $(k - m)$-cover of $T_d(n - s)$. -/
theorem obs_slice_coord {n d k s : ℕ} (i : Fin (d + 1))
    {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))} (hC : IsKCover n (d + 1) k C) :
    coverNum (n - s) d (k - (by classical exact C.count (coordHyperplane i (s : ℝ)))) ≤
      (by classical exact (C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) := by
  classical
  let qnp : AffineHyperplane ℝ (Fin (d + 1) → ℝ) → Prop :=
    fun H ↦ ¬ H.Parallel (coordHyperplane i 0)
  let Cnp := C.filter qnp
  let C' : Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
    Cnp.attach.map fun x ↦ sliceHyperplane i (s : ℝ) ((Multiset.mem_filter (p := qnp)).mp x.2).2
  have hcov : IsKCover (n - s) d (k - C.count (coordHyperplane i (s : ℝ))) C' := by
    rw [isKCover_iff]
    intro p hp
    let q := Fin.insertNth (α := fun _ ↦ ℝ) i (s : ℝ) p
    have hq_cov := isKCover_iff.mp hC q (insertNth_mem_triangularGrid i hp)
    have hsplit := coverMultiplicity_filter_add_not C (fun H ↦ H.Parallel (coordHyperplane i 0)) q
    have hpar_le := par_filter_coverMultiplicity_le_count i (s : ℝ) C q (by simp [q])
    have hC'_eq : coverMultiplicity C' p = coverMultiplicity Cnp q := by
      simp only [C', coverMultiplicity_def, Multiset.countP_eq_card_filter, Multiset.filter_map,
        Multiset.card_map]
      have hattach : (Cnp.filter fun H ↦ q ∈ H).card =
          (Cnp.attach.filter fun x : {H // H ∈ Cnp} ↦ q ∈ x.1).card := by
        conv_lhs => rw [← Multiset.attach_map_val Cnp]
        rw [Multiset.filter_map, Multiset.card_map]
        rfl
      rw [hattach]
      congr 1
      exact Multiset.filter_congr fun x _ ↦ mem_sliceHyperplane_iff i (s : ℝ) _ p
    dsimp only [Cnp, qnp] at hC'_eq
    omega
  have hcard : C'.card = Cnp.card := by simp [C']
  exact hcard ▸ coverNum_le_card hcov

/-- Standard-hyperplane coordinate-slice restriction bound (`stdCoverNum`). -/
theorem obs_slice_coord_std {n d k s : ℕ} (hd : 1 ≤ d) (hs : s < n) (i : Fin (d + 1))
    {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))} (hC : IsStdKCover n (d + 1) k C) :
    stdCoverNum (n - s) d (k - (by classical exact C.count (coordHyperplane i (s : ℝ)))) ≤
      (by classical exact (C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) := by
  classical
  let qnp : AffineHyperplane ℝ (Fin (d + 1) → ℝ) → Prop :=
    fun H ↦ ¬ H.Parallel (coordHyperplane i 0)
  let Cnp := C.filter qnp
  let Craw : Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
    Cnp.attach.map fun x ↦ sliceHyperplane i (s : ℝ) ((Multiset.mem_filter (p := qnp)).mp x.2).2
  let C' := Craw.filter fun H ↦ IsStandardHyperplane d (n - s) H
  have hcov : IsStdKCover (n - s) d (k - C.count (coordHyperplane i (s : ℝ))) C' := by
    rw [isStdKCover_iff]
    refine ⟨?_, fun H hH ↦ (Multiset.mem_filter.mp hH).2⟩
    rw [isKCover_iff]
    intro p hp
    let q := Fin.insertNth (α := fun _ ↦ ℝ) i (s : ℝ) p
    have hq_cov := isKCover_iff.mp (isStdKCover_iff.mp hC).1 q (insertNth_mem_triangularGrid i hp)
    have hsplit := coverMultiplicity_filter_add_not C (fun H ↦ H.Parallel (coordHyperplane i 0)) q
    have hpar_le := par_filter_coverMultiplicity_le_count i (s : ℝ) C q (by simp [q])
    have hCraw_eq : coverMultiplicity Craw p = coverMultiplicity Cnp q := by
      simp only [Craw, coverMultiplicity_def, Multiset.countP_eq_card_filter, Multiset.filter_map,
        Multiset.card_map]
      have hattach : (Cnp.filter fun H ↦ q ∈ H).card =
          (Cnp.attach.filter fun x : {H // H ∈ Cnp} ↦ q ∈ x.1).card := by
        conv_lhs => rw [← Multiset.attach_map_val Cnp]
        rw [Multiset.filter_map, Multiset.card_map]
        rfl
      rw [hattach]
      congr 1
      exact Multiset.filter_congr fun x _ ↦ mem_sliceHyperplane_iff i (s : ℝ) _ p
    have hC'_eq : coverMultiplicity C' p = coverMultiplicity Craw p := by
      have hsp := coverMultiplicity_filter_add_not Craw (fun H ↦ IsStandardHyperplane d (n - s) H) p
      have hzero : coverMultiplicity (Craw.filter fun H ↦ ¬ IsStandardHyperplane d (n - s) H) p =
          0 := by
        rw [coverMultiplicity_def, Multiset.countP_eq_zero]
        intro H hH hpH
        rcases Multiset.mem_filter.mp hH with ⟨hmem, hnotstd⟩
        rcases Multiset.mem_map.mp hmem with ⟨⟨H₁, hH₁⟩, _, rfl⟩
        have hH₁_mem := ((Multiset.mem_filter (p := qnp)).mp hH₁).1
        have hH₁_np := ((Multiset.mem_filter (p := qnp)).mp hH₁).2
        have hH₁_std := (isStdKCover_iff.mp hC).2 H₁ hH₁_mem
        rcases sliceHyperplane_std hd hs i hH₁_np hH₁_std with hmiss | hgood
        · exact hmiss p hp hpH
        · exact hnotstd hgood
      change coverMultiplicity (Craw.filter fun H ↦ IsStandardHyperplane d (n - s) H) p = _
      omega
    dsimp only [Cnp, qnp] at hCraw_eq
    omega
  have hle : C'.card ≤ Cnp.card :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [Craw])
  exact (stdCoverNum_le_card hcov).trans hle

/-- Observation `d-2` (`arXiv:2307.13257v1` line 603): covering $T_{d+1}(n)$ ($d \ge 1$) $k$ times
without using a bounding hyperplane $H_0$ requires at least $f(n, d, k)$ hyperplanes. -/
theorem obs_d_sub_two {n d k : ℕ}
    {H₀ : AffineHyperplane ℝ (Fin (d + 1) → ℝ)} (hH₀ : IsBoundingHyperplane (d + 1) n H₀)
    {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))} (hC : IsKCover n (d + 1) k C)
    (hnot : H₀ ∉ C) :
    coverNum n d k ≤ C.card := by
  classical
  rcases isBoundingHyperplane_iff.mp hH₀ with ⟨hn, ⟨i, rfl⟩ | ⟨hd', rfl⟩⟩
  · have hcnt : C.count (coordHyperplane i (0 : ℝ)) = 0 := Multiset.count_eq_zero.mpr hnot
    have h := obs_slice_coord (s := 0) i hC
    simp only [Nat.sub_zero, Nat.cast_zero, hcnt] at h
    exact h.trans (Multiset.card_le_card (Multiset.filter_le _ _))
  · let i : Fin (d + 1) := ⟨0, hd'⟩
    let e := baryFlipEquiv n i
    let C₁ := C.map (AffineHyperplane.map e)
    have hC₁ : IsKCover n (d + 1) k C₁ := baryFlipEquiv_isKCover hn i hC
    have hmap : (diagHyperplane hd' ((n - 1 : ℕ) : ℝ)).map e = coordHyperplane i 0 := by
      rw [baryFlipEquiv_map_diagHyperplane hd' i]; simp
    have hnot₁ : coordHyperplane i 0 ∉ C₁ := by
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨H, hH, heq⟩
      exact hnot (((AffineHyperplane.map e).injective (heq.trans hmap.symm)) ▸ hH)
    have hcnt : C₁.count (coordHyperplane i (0 : ℝ)) = 0 := Multiset.count_eq_zero.mpr hnot₁
    have h := obs_slice_coord (s := 0) i hC₁
    simp only [Nat.sub_zero, Nat.cast_zero, hcnt] at h
    have hcard₁ : C₁.card = C.card := Multiset.card_map _ _
    exact (h.trans (Multiset.card_le_card (Multiset.filter_le _ _))).trans hcard₁.le

/-- Observation `d-2` for standard $k$-covers (`stdCoverNum`). -/
theorem obs_d_sub_two_std {n d k : ℕ} (hd : 1 ≤ d)
    {H₀ : AffineHyperplane ℝ (Fin (d + 1) → ℝ)} (hH₀ : IsBoundingHyperplane (d + 1) n H₀)
    {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))} (hC : IsStdKCover n (d + 1) k C)
    (hnot : H₀ ∉ C) :
    stdCoverNum n d k ≤ C.card := by
  classical
  rcases isBoundingHyperplane_iff.mp hH₀ with ⟨hn, ⟨i, rfl⟩ | ⟨hd', rfl⟩⟩
  · have hcnt : C.count (coordHyperplane i (0 : ℝ)) = 0 := Multiset.count_eq_zero.mpr hnot
    have h := obs_slice_coord_std hd hn i hC
    simp only [Nat.sub_zero, Nat.cast_zero, hcnt] at h
    exact h.trans (Multiset.card_le_card (Multiset.filter_le _ _))
  · let i : Fin (d + 1) := ⟨0, hd'⟩
    let e := baryFlipEquiv n i
    let C₁ := C.map (AffineHyperplane.map e)
    have hC₁ : IsStdKCover n (d + 1) k C₁ := baryFlipEquiv_isStdKCover hn i hC
    have hmap : (diagHyperplane hd' ((n - 1 : ℕ) : ℝ)).map e = coordHyperplane i 0 := by
      rw [baryFlipEquiv_map_diagHyperplane hd' i]; simp
    have hnot₁ : coordHyperplane i 0 ∉ C₁ := by
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨H, hH, heq⟩
      exact hnot (((AffineHyperplane.map e).injective (heq.trans hmap.symm)) ▸ hH)
    have hcnt : C₁.count (coordHyperplane i (0 : ℝ)) = 0 := Multiset.count_eq_zero.mpr hnot₁
    have h := obs_slice_coord_std hd hn i hC₁
    simp only [Nat.sub_zero, Nat.cast_zero, hcnt] at h
    have hcard₁ : C₁.card = C.card := Multiset.card_map _ _
    exact (h.trans (Multiset.card_le_card (Multiset.filter_le _ _))).trans hcard₁.le

/-! ### 2. Face-Interior Double Counting for Standard Covers -/

private noncomputable def shiftAllOneEquiv (d : ℕ) : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  AffineEquiv.vaddConst ℝ (fun _ : Fin d ↦ (1 : ℝ))

private lemma shiftAllOneEquiv_apply (d : ℕ) (x : Fin d → ℝ) (k : Fin d) :
    shiftAllOneEquiv d x k = x k + 1 := by
  simp [shiftAllOneEquiv, AffineEquiv.vaddConst_apply]

private lemma std_face_interior_coord {n d k m : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    (i : Fin (d + 1)) {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))}
    (hC : IsStdKCover n (d + 1) k C)
    (hbound : (by classical exact C.count (coordHyperplane i 0)) ≤ m) :
    stdCoverNum (n - (d + 1)) d (k - m) ≤
      (by classical exact
        ((C.filter fun H ↦ ¬ IsBoundingHyperplane (d + 1) n H).filter
          fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) := by
  classical
  let qnb : AffineHyperplane ℝ (Fin (d + 1) → ℝ) → Prop :=
    fun H ↦ ¬ IsBoundingHyperplane (d + 1) n H
  let qnp : AffineHyperplane ℝ (Fin (d + 1) → ℝ) → Prop :=
    fun H ↦ ¬ H.Parallel (coordHyperplane i 0)
  let Cnb := C.filter qnb
  let Cface := Cnb.filter qnp
  let eShift := (shiftAllOneEquiv d).symm
  let Craw : Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
    Cface.attach.map fun x ↦
      (sliceHyperplane i 0 ((Multiset.mem_filter (p := qnp)).mp x.2).2).map eShift
  let C' := Craw.filter fun H ↦ IsStandardHyperplane d (n - (d + 1)) H
  have hcov : IsStdKCover (n - (d + 1)) d (k - m) C' := by
    rw [isStdKCover_iff]
    refine ⟨?_, fun H hH ↦ (Multiset.mem_filter.mp hH).2⟩
    rw [isKCover_iff]
    intro p hp
    rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
    let p₁ : Fin d → ℝ := shiftAllOneEquiv d (fun j ↦ (x j : ℝ))
    let q : Fin (d + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) i 0 p₁
    have hq_grid : q ∈ triangularGrid (d + 1) n := by
      rw [mem_triangularGrid_iff]
      refine ⟨Fin.insertNth i 0 (fun j ↦ x j + 1), ?_, ?_⟩
      · rw [sum_univ_insertNth, zero_add, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      · ext r
        by_cases hri : r = i
        · subst hri; simp [q]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
          simp [q, p₁, shiftAllOneEquiv_apply]
    have hq_not_other_bound : ∀ H : AffineHyperplane ℝ (Fin (d + 1) → ℝ),
        IsBoundingHyperplane (d + 1) n H → q ∈ H → H = coordHyperplane i 0 := by
      intro H hHb hqH
      rcases (isBoundingHyperplane_iff.mp hHb).2 with ⟨j, rfl⟩ | ⟨hd', rfl⟩
      · by_cases hji : j = i
        · subst hji; rfl
        · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hji
          rw [mem_coordHyperplane_iff] at hqH
          simp only [q, p₁, Fin.insertNth_apply_succAbove, shiftAllOneEquiv_apply] at hqH
          linarith [Nat.cast_nonneg (α := ℝ) (x j₀)]
      · rw [mem_diagHyperplane_iff] at hqH
        have hqsum : ∑ r : Fin (d + 1), q r = ((∑ j : Fin d, x j) + d : ℕ) := by
          rw [sum_univ_insertNth, zero_add]
          simp only [p₁, shiftAllOneEquiv_apply, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_sum]
        rw [hqsum] at hqH
        have heq : (∑ j : Fin d, x j) + d = n - 1 := Nat.cast_injective hqH
        omega
    have hq_not_par : ∀ H ∈ Cnb, H.Parallel (coordHyperplane i 0) → q ∉ H := by
      intro H hH hpar hqH
      rcases AffineHyperplane.eq_or_disjoint_of_parallel hpar with rfl | hdisj
      · exact ((Multiset.mem_filter (p := qnb)).mp hH).2
          (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨i, rfl⟩⟩)
      · exact Set.disjoint_left.mp hdisj hqH (by simp [q])
    have hq_cov := isKCover_iff.mp (isStdKCover_iff.mp hC).1 q hq_grid
    have hbound_le :
        coverMultiplicity (C.filter fun H ↦ IsBoundingHyperplane (d + 1) n H) q ≤ m := by
      have hsub : (C.filter fun H ↦ IsBoundingHyperplane (d + 1) n H).filter (fun H ↦ q ∈ H) ≤
          C.filter (fun H ↦ coordHyperplane i 0 = H) := by
        rw [Multiset.filter_filter]
        refine Multiset.le_iff_count.mpr fun H ↦ ?_
        by_cases hHeq : H = coordHyperplane i 0
        · subst hHeq
          rw [Multiset.count_filter_of_pos rfl]
          exact Multiset.count_le_of_le _ (Multiset.filter_le _ _)
        · rw [Multiset.count_filter_of_neg (fun h ↦ hHeq (hq_not_other_bound H h.2 h.1))]
          exact Nat.zero_le _
      have hcard := Multiset.card_le_card hsub
      rw [← Multiset.countP_eq_card_filter, ← coverMultiplicity_def,
        ← Multiset.count_eq_card_filter_eq] at hcard
      exact hcard.trans hbound
    have hCnb_eq : coverMultiplicity Cface q = coverMultiplicity Cnb q := by
      have hsp := coverMultiplicity_filter_add_not Cnb qnp q
      have hzero : coverMultiplicity (Cnb.filter fun H ↦ ¬ qnp H) q = 0 := by
        rw [coverMultiplicity_def, Multiset.countP_eq_zero]
        intro H hH
        exact hq_not_par H (Multiset.mem_filter.mp hH).1
          (by simpa [qnp] using (Multiset.mem_filter.mp hH).2)
      change coverMultiplicity (Cnb.filter qnp) q = _
      omega
    have hsplit_nb :=
      coverMultiplicity_filter_add_not C (fun H ↦ IsBoundingHyperplane (d + 1) n H) q
    have hCraw_eq : coverMultiplicity Craw (fun j ↦ (x j : ℝ)) = coverMultiplicity Cface q := by
      simp only [Craw, coverMultiplicity_def, Multiset.countP_eq_card_filter, Multiset.filter_map,
        Multiset.card_map]
      have hattach : (Cface.filter fun H ↦ q ∈ H).card =
          (Cface.attach.filter fun y : {H // H ∈ Cface} ↦ q ∈ y.1).card := by
        conv_lhs => rw [← Multiset.attach_map_val Cface]
        rw [Multiset.filter_map, Multiset.card_map]
        rfl
      rw [hattach]
      congr 1
      refine Multiset.filter_congr fun y _ ↦ ?_
      simp only [Function.comp_apply]
      rw [AffineHyperplane.mem_map_iff]
      change p₁ ∈ sliceHyperplane i 0 _ ↔ q ∈ y.1
      rw [mem_sliceHyperplane_iff]
    have hC'_eq : coverMultiplicity C' (fun j ↦ (x j : ℝ)) =
        coverMultiplicity Craw (fun j ↦ (x j : ℝ)) := by
      have hsp := coverMultiplicity_filter_add_not Craw
        (fun H ↦ IsStandardHyperplane d (n - (d + 1)) H) (fun j ↦ (x j : ℝ))
      have hzero : coverMultiplicity
          (Craw.filter fun H ↦ ¬ IsStandardHyperplane d (n - (d + 1)) H) (fun j ↦ (x j : ℝ)) =
          0 := by
        rw [coverMultiplicity_def, Multiset.countP_eq_zero]
        intro H hH hpH
        rcases Multiset.mem_filter.mp hH with ⟨hmem, hnotstd⟩
        rcases Multiset.mem_map.mp hmem with ⟨⟨H₁, hH₁⟩, _, rfl⟩
        have hH₁_nb := ((Multiset.mem_filter (p := qnp)).mp hH₁).1
        have hH₁_np := ((Multiset.mem_filter (p := qnp)).mp hH₁).2
        have hH₁_mem := ((Multiset.mem_filter (p := qnb)).mp hH₁_nb).1
        have hH₁_std := (isStdKCover_iff.mp hC).2 H₁ hH₁_mem
        have hq_in_H₁ : q ∈ H₁ := by
          rw [AffineHyperplane.mem_map_iff] at hpH
          have hpH' : p₁ ∈ sliceHyperplane i 0 hH₁_np := hpH
          rwa [mem_sliceHyperplane_iff] at hpH'
        rcases isStandardHyperplane_iff.mp hH₁_std with ⟨j, c, hc, rfl⟩ | ⟨_, c, hc, rfl⟩
        · have hji : j ≠ i := fun heq ↦ hH₁_np (heq ▸ (parallel_coordHyperplane_iff).mpr rfl)
          obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hji
          rw [mem_coordHyperplane_iff] at hq_in_H₁
          simp only [q, p₁, Fin.insertNth_apply_succAbove, shiftAllOneEquiv_apply] at hq_in_H₁
          have hcx : x j₀ + 1 = c := by exact_mod_cast hq_in_H₁
          have hle : x j₀ ≤ ∑ r : Fin d, x r :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
          apply hnotstd
          rw [isStandardHyperplane_iff]
          refine Or.inl ⟨j₀, c - 1, by omega, ?_⟩
          ext y
          rw [AffineHyperplane.mem_map_iff]
          change shiftAllOneEquiv d y ∈ sliceHyperplane i 0 _ ↔ y ∈ coordHyperplane j₀ _
          rw [mem_sliceHyperplane_iff, mem_coordHyperplane_iff, mem_coordHyperplane_iff,
            Fin.insertNth_apply_succAbove, shiftAllOneEquiv_apply]
          rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
          constructor <;> intro h <;> linarith
        · rw [mem_diagHyperplane_iff] at hq_in_H₁
          have hqsum : ∑ r : Fin (d + 1), q r = ((∑ j : Fin d, x j) + d : ℕ) := by
            rw [sum_univ_insertNth, zero_add]
            simp only [p₁, shiftAllOneEquiv_apply, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_sum]
          rw [hqsum] at hq_in_H₁
          have hceq : (∑ j : Fin d, x j) + d = n - 1 - c := Nat.cast_injective hq_in_H₁
          have hcpos : 1 ≤ c := by
            by_contra hc0
            have hc' : c = 0 := by omega
            subst hc'
            exact ((Multiset.mem_filter (p := qnb)).mp hH₁_nb).2
              (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inr ⟨by omega, by simp⟩⟩)
          apply hnotstd
          rw [isStandardHyperplane_iff]
          refine Or.inr ⟨hd, c - 1, by omega, ?_⟩
          ext y
          rw [AffineHyperplane.mem_map_iff]
          change shiftAllOneEquiv d y ∈ sliceHyperplane i 0 _ ↔ y ∈ diagHyperplane hd _
          rw [mem_sliceHyperplane_iff, mem_diagHyperplane_iff, mem_diagHyperplane_iff,
            sum_univ_insertNth, zero_add]
          simp only [shiftAllOneEquiv_apply, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hsub : (n - 1 - c : ℕ) = (n - (d + 1) - 1 - (c - 1) : ℕ) + d := by omega
          rw [hsub, Nat.cast_add]
          constructor <;> intro h <;> linarith
      change coverMultiplicity (Craw.filter fun H ↦ IsStandardHyperplane d (n - (d + 1)) H) _ = _
      omega
    dsimp only [Cnb, qnb] at hCnb_eq
    omega
  have hcard : C'.card ≤ Cface.card :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [Craw])
  exact (stdCoverNum_le_card hcov).trans hcard

/-- Face-interior double-counting lower bound for standard $k$-covers:
if `C` is a standard $k$-cover of $T_{d+1}(n)$ ($d \ge 1$, $n \ge d + 2$) in which every bounding
hyperplane has multiplicity at most $m$, then
$(d + 2) f_{\mathrm{std}}(n - (d + 1), d, k - m) \le (d + 1) |C_{\mathrm{nb}}|$,
where $C_{\mathrm{nb}}$ is the multiset of non-bounding hyperplanes in `C`. -/
theorem std_face_interior_double_count {n d k m : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))} (hC : IsStdKCover n (d + 1) k C)
    (hbound : ∀ H, IsBoundingHyperplane (d + 1) n H → (by classical exact C.count H) ≤ m) :
    (d + 2) * stdCoverNum (n - (d + 1)) d (k - m) ≤
      (d + 1) * (by classical exact
        (C.filter fun H ↦ ¬ IsBoundingHyperplane (d + 1) n H).card) := by
  classical
  let Cnb := C.filter fun H ↦ ¬ IsBoundingHyperplane (d + 1) n H
  have hcoord : ∀ i : Fin (d + 1),
      stdCoverNum (n - (d + 1)) d (k - m) ≤
        (Cnb.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card := fun i ↦
    std_face_interior_coord hd hn i hC
      (hbound _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨i, rfl⟩⟩))
  have hdiag : stdCoverNum (n - (d + 1)) d (k - m) ≤
      (Cnb.filter fun H ↦ ¬ H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0)).card := by
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let e := baryFlipEquiv n i0
    let C₁ := C.map (AffineHyperplane.map e)
    have hC₁ : IsStdKCover n (d + 1) k C₁ := baryFlipEquiv_isStdKCover (by omega) i0 hC
    have hmap_bd : (diagHyperplane (by omega : 0 < d + 1) ((n - 1 : ℕ) : ℝ)).map e =
        coordHyperplane i0 0 := by
      rw [baryFlipEquiv_map_diagHyperplane _ i0]; simp
    have hcnt : C₁.count (coordHyperplane i0 0) ≤ m := by
      rw [← hmap_bd, Multiset.count_map_eq_count' (AffineHyperplane.map e) _
        (AffineHyperplane.map e).injective _]
      exact hbound _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inr ⟨by omega, rfl⟩⟩)
    have hstep := std_face_interior_coord hd hn i0 hC₁ hcnt
    have hmap_par : ∀ H : AffineHyperplane ℝ (Fin (d + 1) → ℝ),
        (H.map e).Parallel (coordHyperplane i0 0) ↔
          H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0) := by
      intro H
      have h1 : coordHyperplane i0 0 =
          (diagHyperplane (by omega : 0 < d + 1) ((n - 1 : ℕ) : ℝ)).map e := hmap_bd.symm
      rw [h1, AffineHyperplane.parallel_map_iff]
      exact ⟨fun h ↦ h.trans (parallel_diagHyperplane _ _ _),
        fun h ↦ h.trans (parallel_diagHyperplane _ _ _)⟩
    have hmap_isBd : ∀ H : AffineHyperplane ℝ (Fin (d + 1) → ℝ),
        IsBoundingHyperplane (d + 1) n (H.map e) ↔ IsBoundingHyperplane (d + 1) n H := by
      intro H
      have hfwd : ∀ K, IsBoundingHyperplane (d + 1) n K →
          IsBoundingHyperplane (d + 1) n (K.map e) := by
        intro K hK
        rcases isBoundingHyperplane_iff.mp hK with ⟨hn', ⟨j, rfl⟩ | ⟨hd', rfl⟩⟩
        · by_cases hji : j = i0
          · subst hji
            rw [baryFlipEquiv_map_coordHyperplane_self (by omega) i0 0, sub_zero]
            exact isBoundingHyperplane_iff.mpr ⟨hn', Or.inr ⟨by omega, rfl⟩⟩
          · rw [baryFlipEquiv_map_coordHyperplane_ne hji 0]
            exact isBoundingHyperplane_iff.mpr ⟨hn', Or.inl ⟨j, rfl⟩⟩
        · rw [baryFlipEquiv_map_diagHyperplane hd' i0, sub_self]
          exact isBoundingHyperplane_iff.mpr ⟨hn', Or.inl ⟨i0, rfl⟩⟩
      exact ⟨fun h ↦ by
        have h' := hfwd _ h
        have hid : (H.map e).map e = H := by
          ext x; simp [e, baryFlipEquiv_involutive]
        rwa [hid] at h', hfwd H⟩
    have hcard_eq : ((C₁.filter fun H ↦ ¬ IsBoundingHyperplane (d + 1) n H).filter
        fun H ↦ ¬ H.Parallel (coordHyperplane i0 0)).card =
        (Cnb.filter fun H ↦ ¬ H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0)).card := by
      simp only [C₁, Cnb, Multiset.filter_map, Multiset.card_map]
      congr 1
      rw [Multiset.filter_filter, Multiset.filter_filter]
      refine Multiset.filter_congr fun H _ ↦ ?_
      simp only [Function.comp_apply, hmap_isBd, hmap_par]
    rwa [hcard_eq] at hstep
  have hsum_dir : (∑ i : Fin (d + 1),
      (Cnb.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) +
      (Cnb.filter fun H ↦ ¬ H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0)).card ≤
      (d + 1) * Cnb.card := by
    have hgen : ∀ D : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ)),
        (∀ H ∈ D, IsStandardHyperplane (d + 1) n H) →
        (∑ i : Fin (d + 1),
          (D.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) +
          (D.filter fun H ↦ ¬ H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0)).card ≤
          (d + 1) * D.card := by
      intro D hD
      induction D using Multiset.induction with
      | empty => simp
      | cons H D ih =>
        have hih := ih fun K hK ↦ hD K (Multiset.mem_cons_of_mem hK)
        have hH := hD H (Multiset.mem_cons_self _ _)
        have hsingle : (∑ i : Fin (d + 1), if ¬ H.Parallel (coordHyperplane i 0) then 1 else 0) +
            (if ¬ H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0) then 1 else 0) ≤ d + 1 := by
          rcases isStandardHyperplane_iff.mp hH with ⟨j, c, _, rfl⟩ | ⟨_, c, _, rfl⟩
          · have hsum_c : (∑ i : Fin (d + 1),
                if ¬ (coordHyperplane j (c : ℝ)).Parallel (coordHyperplane i 0) then 1 else 0) =
                d := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              have h0 : (if ¬ (coordHyperplane j (c : ℝ)).Parallel (coordHyperplane j 0)
                  then 1 else 0) = 0 := by simp [parallel_coordHyperplane_iff]
              have hrest : ∑ i ∈ Finset.univ.erase j,
                  (if ¬ (coordHyperplane j (c : ℝ)).Parallel (coordHyperplane i 0) then 1 else 0) =
                  ∑ _i ∈ Finset.univ.erase j, 1 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hne : j ≠ i := (Finset.ne_of_mem_erase hi).symm
                simp [parallel_coordHyperplane_iff, hne]
              rw [h0, zero_add, hrest, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
              simp
            rw [hsum_c]
            split_ifs <;> omega
          · have h0 : (if ¬ (diagHyperplane (by omega : 0 < d + 1)
                ((n - 1 - c : ℕ) : ℝ)).Parallel
                (diagHyperplane (by omega : 0 < d + 1) 0) then 1 else 0) = 0 := by
              simp [parallel_diagHyperplane]
            rw [h0, add_zero]
            calc
              (∑ i : Fin (d + 1), if ¬ (diagHyperplane _ _).Parallel (coordHyperplane i 0)
                  then 1 else 0) ≤ ∑ _i : Fin (d + 1), 1 :=
                Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
              _ = d + 1 := by simp
        have hstep_f : ∀ (P : AffineHyperplane ℝ (Fin (d + 1) → ℝ) → Prop) [DecidablePred P],
            ((H ::ₘ D).filter P).card = (D.filter P).card + if P H then 1 else 0 := by
          intro P _
          by_cases hPH : P H
          · rw [Multiset.filter_cons_of_pos _ hPH, Multiset.card_cons]
            simp [hPH]
          · rw [Multiset.filter_cons_of_neg _ hPH]
            simp [hPH]
        have hsum_cons : (∑ i : Fin (d + 1),
            ((H ::ₘ D).filter fun K ↦ ¬ K.Parallel (coordHyperplane i 0)).card) =
            (∑ i : Fin (d + 1), (D.filter fun K ↦ ¬ K.Parallel (coordHyperplane i 0)).card) +
              ∑ i : Fin (d + 1), if ¬ H.Parallel (coordHyperplane i 0) then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ hstep_f _
        have hdiag_cons := hstep_f (fun K ↦ ¬ K.Parallel (diagHyperplane (by omega : 0 < d + 1) 0))
        rw [hsum_cons, hdiag_cons, Multiset.card_cons]
        linarith
    exact hgen Cnb fun H hH ↦ (isStdKCover_iff.mp hC).2 H (Multiset.mem_filter.mp hH).1
  have hsum_lhs : (d + 1) * stdCoverNum (n - (d + 1)) d (k - m) ≤
      ∑ i : Fin (d + 1), (Cnb.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card := by
    calc
      (d + 1) * stdCoverNum (n - (d + 1)) d (k - m)
          = ∑ _i : Fin (d + 1), stdCoverNum (n - (d + 1)) d (k - m) := by simp
      _ ≤ ∑ i : Fin (d + 1), (Cnb.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
  calc
    (d + 2) * stdCoverNum (n - (d + 1)) d (k - m)
        = (d + 1) * stdCoverNum (n - (d + 1)) d (k - m) +
            stdCoverNum (n - (d + 1)) d (k - m) := by ring
    _ ≤ (∑ i : Fin (d + 1), (Cnb.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) +
          (Cnb.filter fun H ↦ ¬ H.Parallel (diagHyperplane (by omega : 0 < d + 1) 0)).card :=
          Nat.add_le_add hsum_lhs hdiag
    _ ≤ (d + 1) * Cnb.card := hsum_dir

end

end Papers.arxiv_2307_13257
