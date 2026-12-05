module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minho Kim, "Algebraic Characterization of
   the Voronoi Cell Structure of the $A_n$ Lattice", arXiv:2304.10186 (v1),
   https://arxiv.org/abs/2304.10186v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10186.SimplexDecomp
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import PaperLib.Probability.StochasticGeometry.VoronoiTessellation

/-!
# The $A_n$ Voronoi Cell as a Section of the $D_{n+1}$ Voronoi Cell

This module formalizes Section 7 (`p.tex:1612-1805`) of `arXiv:2304.10186v1`, characterizing when
the Voronoi cell `voronoiCellAn n p` of the $A_n$ lattice equals the hyperplane section
`voronoiCellDn (n + 1) p ∩ EuclideanSpace.zeroSumHyperplane (n + 1)` of the checkerboard lattice
$D_{n+1}$ Voronoi cell, and deriving the explicit low-dimensional sections for $n = 2, 3$ and the
projected rhombic dodecahedron under `projMatrix 3`.

## Main declarations

- **Lattice intersection and $D_m$ pyramidal cube (`p.tex:1634-1697`)**:
  `anLattice_eq_dnLattice_inter_zeroSumHyperplane`, `voronoiCellDn_eq_vadd_zero`,
  `voronoiCellAn_eq_vadd_zero`, `mem_voronoiCellDn_zero_iff`,
  `voronoiCellDn_eq_vadd_convexHull_pyramidalCube`.
- **Dimension threshold $n \in \{1, 2, 3\}$ (`p.tex:1633-1757`)**:
  `voronoiCellAn_eq_voronoiCellDn_inter_of_le_three`,
  `voronoiCellDn_inter_zeroSumHyperplane_eq_empty_one_two`,
  `voronoiCellDn_four_e0_add_e1_inter_eq_singleton`,
  `affineDim_voronoiCellDn_four_e0_add_e1_inter`,
  `fundVertex_two_notMem_voronoiCellDn_of_four_le`,
  `affineDim_voronoiCellDn_e0_add_e1_inter_eq`,
  `voronoiCellAn_eq_voronoiCellDn_inter_iff`.
- **Explicit sections for $n = 2, 3$ and `projMatrix 3` image (`p.tex:1758-1804`)**:
  `voronoiCellDn_three_section`, `voronoiCellDn_four_section`,
  `projMatrix_three_image_voronoiCellDn_four_section`.

## Source correspondence

`p.tex` (`arXiv:2304.10186v1`), Section 7 (`p.tex:1612-1805`):
- `p.tex:1633-1665`: `anLattice_eq_dnLattice_inter_zeroSumHyperplane`,
  `voronoiCellAn_eq_voronoiCellDn_inter_of_le_three`, `voronoiCellAn_eq_voronoiCellDn_inter_iff`.
- `p.tex:1668-1757`: `mem_voronoiCellDn_zero_iff`,
  `voronoiCellDn_eq_vadd_convexHull_pyramidalCube`,
  `voronoiCellDn_inter_zeroSumHyperplane_eq_empty_one_two`,
  `voronoiCellDn_four_e0_add_e1_inter_eq_singleton`,
  `fundVertex_two_notMem_voronoiCellDn_of_four_le`,
  `affineDim_voronoiCellDn_e0_add_e1_inter_eq`.
- `p.tex:1758-1804`: `voronoiCellDn_three_section`, `voronoiCellDn_four_section`,
  `projMatrix_three_image_voronoiCellDn_four_section`.

## Formalization Notes

In `p.tex:1766`, the hexagon vertices of the $D_3$ section are printed with prefactor
`\pm \frac{2}{3}` instead of `\pm \frac{1}{3}`. Here `voronoiCellDn_three_section` states the
exact repaired `1 / 3` formula matching `voronoiCellAn 2 0`; see
`README.md#formalization-notes` and `Papers/arxiv_2304_10186/Errata.lean` for the
counterexample to the printed `2 / 3` formula.
-/

public section

open Finset Function Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_10186

/-! ### 1. Lattice intersection, translation invariance, and the $D_m$ pyramidal cube -/

section DnPyramidalCube

/-- The $A_n$ root lattice is the intersection of the checkerboard lattice $D_{n+1}$ with the
zero-sum hyperplane `ℍ₁` (`p.tex:1654-1660`). -/
theorem anLattice_eq_dnLattice_inter_zeroSumHyperplane (n : ℕ) :
    (anLattice n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (dnLattice (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_anLattice_iff, mem_dnLattice_iff,
    EuclideanSpace.mem_zeroSumHyperplane_iff]
  exact ⟨fun ⟨hInt, hSum⟩ ↦ ⟨⟨hInt, 0, by simp [hSum]⟩, hSum⟩,
    fun ⟨⟨hInt, _⟩, hSum⟩ ↦ ⟨hInt, hSum⟩⟩

/-- Translation invariance of the $D_m$ Voronoi cell for `p ∈ dnLattice m`. -/
theorem voronoiCellDn_eq_vadd_zero {m : ℕ} {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ dnLattice m) :
    voronoiCellDn m p = p +ᵥ voronoiCellDn m 0 := by
  have hlat : p +ᵥ (dnLattice m : Set (EuclideanSpace ℝ (Fin m))) =
      (dnLattice m : Set (EuclideanSpace ℝ (Fin m))) := by
    ext x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (dnLattice m).add_mem hp hy,
      fun hx ↦ ⟨x - p, (dnLattice m).sub_mem hx hp, by abel⟩⟩
  rw [voronoiCellDn_def, voronoiCellDn_def]
  have h0 := Metric.voronoiCell_vadd p (dnLattice m : Set (EuclideanSpace ℝ (Fin m))) 0
  rw [hlat, vadd_eq_add, add_zero] at h0
  exact h0

/-- Translation invariance of the $A_n$ Voronoi cell for `p ∈ anLattice n`. -/
theorem voronoiCellAn_eq_vadd_zero {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ anLattice n) :
    voronoiCellAn n p = p +ᵥ voronoiCellAn n 0 := by
  have hlat : p +ᵥ (anLattice n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (anLattice n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (anLattice n).add_mem hp hy,
      fun hx ↦ ⟨x - p, (anLattice n).sub_mem hx hp, by abel⟩⟩
  have hpH : p ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    exact (mem_anLattice_iff.mp hp).2
  have hH : p +ᵥ (EuclideanSpace.zeroSumHyperplane (n + 1) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (EuclideanSpace.zeroSumHyperplane (n + 1)).add_mem hpH hy,
      fun hx ↦ ⟨x - p, (EuclideanSpace.zeroSumHyperplane (n + 1)).sub_mem hx hpH, by abel⟩⟩
  have hv := Metric.voronoiCell_vadd p (anLattice n : Set (EuclideanSpace ℝ (Fin (n + 1)))) 0
  rw [hlat, vadd_eq_add, add_zero] at hv
  rw [voronoiCellAn_def, voronoiCellAn_def, Set.vadd_set_inter, hv, hH]

private lemma abs_le_sq_int (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    calc |(z : ℝ)| = 1 * |(z : ℝ)| := (one_mul _).symm
      _ ≤ |(z : ℝ)| * |(z : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (z : ℝ) ^ 2 := by rw [← sq, sq_abs]

private lemma two_mul_abs_le_sq_of_two_le_abs {z : ℤ} (hz : 2 ≤ |z|) :
    2 * |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz
  calc 2 * |(z : ℝ)| ≤ |(z : ℝ)| * |(z : ℝ)| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = (z : ℝ) ^ 2 := by rw [← sq, sq_abs]

/-- **Coordinate characterization of $V_{D_m}(0)$**: for `2 ≤ m`, a vector `x ∈ ℝ^m` lies in
`voronoiCellDn m 0` if and only if `|x i| + |x j| ≤ 1` for every pair of distinct coordinates
`i ≠ j`. -/
theorem mem_voronoiCellDn_zero_iff {m : ℕ} (hm : 2 ≤ m) {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ voronoiCellDn m 0 ↔ ∀ i j : Fin m, i ≠ j → |x i| + |x j| ≤ 1 := by
  rw [mem_voronoiCellDn_iff]
  constructor
  · intro hx i j hij
    let s₁ : ℝ := if 0 ≤ x i then 1 else -1
    let s₂ : ℝ := if 0 ≤ x j then 1 else -1
    let q : EuclideanSpace ℝ (Fin m) :=
      EuclideanSpace.single i s₁ + EuclideanSpace.single j s₂
    have hs₁_sq : s₁ ^ 2 = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂_sq : s₂ ^ 2 = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    have hs₁_mul : s₁ * x i = |x i| := by
      dsimp [s₁]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hs₂_mul : s₂ * x j = |x j| := by
      dsimp [s₂]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hq_mem : q ∈ dnLattice m := by
      rw [mem_dnLattice_iff]
      refine ⟨fun k ↦ ?_, ?_⟩
      · refine ⟨(if k = i then (if 0 ≤ x i then (1 : ℤ) else -1) else 0) +
          (if k = j then (if 0 ≤ x j then (1 : ℤ) else -1) else 0), ?_⟩
        simp only [q, PiLp.add_apply, PiLp.single_apply, s₁, s₂]
        split_ifs <;> norm_num
      · have hsum : ∑ k : Fin m, q k = s₁ + s₂ := by
          simp only [q, PiLp.add_apply, Finset.sum_add_distrib, PiLp.single_apply]
          simp
        rw [hsum]
        dsimp [s₁, s₂]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
        · exact ⟨0, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
    have hdist := hx q hq_mem
    rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real] at hdist
    have hnormq : ‖q‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [q, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.single_apply]
      have hterm (k : Fin m) :
          ((if k = i then s₁ else 0) + (if k = j then s₂ else 0)) *
            ((if k = i then s₁ else 0) + (if k = j then s₂ else 0)) =
          (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := by
        by_cases hki : k = i
        · subst hki; simp [hij, ← sq, hs₁_sq]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, ← sq, hs₂_sq]
          · simp [hki, hkj]
      simp_rw [hterm, Finset.sum_add_distrib]
      norm_num
    have hinner : ⟪x, q⟫ = |x i| + |x j| := by
      dsimp only [q]
      rw [inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp [hs₁_mul, hs₂_mul]
    rw [hnormq, hinner] at hdist
    linarith
  · intro hx q hq
    rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real]
    suffices h : 2 * ⟪x, q⟫ ≤ ‖q‖ ^ 2 by linarith
    rw [mem_dnLattice_iff] at hq
    choose z hz using hq.1
    obtain ⟨k, hk⟩ := hq.2
    have hsum_z : ∑ i : Fin m, z i = 2 * k := by
      have hcast : ((∑ i : Fin m, z i : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
        push_cast; simp_rw [← hz]; exact hk
      exact_mod_cast hcast
    have hdot_le : 2 * ⟪x, q⟫ ≤ ∑ i : Fin m, 2 * |x i| * |q i| := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      have hab : q i * x i ≤ |x i| * |q i| := by
        rw [mul_comm, ← abs_mul]; exact le_abs_self _
      linarith
    have hnormq : ‖q‖ ^ 2 = ∑ i : Fin m, q i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, sq]
    refine hdot_le.trans (hnormq ▸ ?_)
    have hterm_half (i : Fin m) (hi : |x i| ≤ 1 / 2) : 2 * |x i| * |q i| ≤ q i ^ 2 := by
      have h1 : 2 * |x i| * |q i| ≤ |q i| := by nlinarith [abs_nonneg (q i)]
      have h2 : |q i| ≤ q i ^ 2 := by rw [hz i]; exact abs_le_sq_int (z i)
      linarith
    by_cases hall : ∀ i : Fin m, |x i| ≤ 1 / 2
    · exact Finset.sum_le_sum fun i _ ↦ hterm_half i (hall i)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hother (j : Fin m) (hj : j ≠ i₀) : |x j| ≤ 1 / 2 := by
        linarith [hx i₀ j hj.symm]
      have hi₀_le : |x i₀| ≤ 1 := by
        have hex : ∃ j : Fin m, j ≠ i₀ := by
          by_cases h0 : i₀ = ⟨0, by omega⟩
          · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
            have hv := congrArg Fin.val (heq.trans h0)
            simp at hv
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        obtain ⟨j, hj⟩ := hex
        linarith [hx i₀ j hj.symm, abs_nonneg (x j)]
      by_cases hz0 : z i₀ = 0
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [hz i, hz0]
        · exact hterm_half i (hother i hi)
      · by_cases hz2 : 2 ≤ |z i₀|
        · refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi
            have h1 : 2 * |x i| * |q i| ≤ 2 * |q i| := by nlinarith [abs_nonneg (q i)]
            have h2 : 2 * |q i| ≤ q i ^ 2 := by
              rw [hz i]; exact two_mul_abs_le_sq_of_two_le_abs hz2
            linarith
          · exact hterm_half i (hother i hi)
        · have hz1 : |z i₀| = 1 := by
            have h1 : 1 ≤ |z i₀| := Int.one_le_abs hz0
            omega
          have hex_k : ∃ k₀ : Fin m, k₀ ≠ i₀ ∧ z k₀ ≠ 0 := by
            by_contra hnone
            push Not at hnone
            have hsum_single : ∑ i : Fin m, z i = z i₀ := by
              rw [Finset.sum_eq_single i₀]
              · intro j _ hj; exact hnone j hj
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            rw [hsum_single] at hsum_z
            rcases abs_cases (z i₀) with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h] at hz1; omega)
          obtain ⟨k₀, hk₀_ne, hk₀_nz⟩ := hex_k
          have hpair : 2 * |x i₀| * |q i₀| + 2 * |x k₀| * |q k₀| ≤ q i₀ ^ 2 + q k₀ ^ 2 := by
            have hqi0 : |q i₀| = 1 := by rw [hz i₀]; exact_mod_cast hz1
            have hqi0_sq : q i₀ ^ 2 = 1 := by rw [← sq_abs, hqi0]; norm_num
            have hqk0_ge : (1 : ℝ) ≤ |q k₀| := by rw [hz k₀]; exact_mod_cast Int.one_le_abs hk₀_nz
            have hqk0_sq : |q k₀| ≤ q k₀ ^ 2 := by rw [hz k₀]; exact abs_le_sq_int (z k₀)
            have hsum_x : |x i₀| + |x k₀| ≤ 1 := hx i₀ k₀ hk₀_ne.symm
            have hxk0 : |x k₀| ≤ 1 / 2 := hother k₀ hk₀_ne
            rw [hqi0, mul_one, hqi0_sq]
            nlinarith
          let S : Finset (Fin m) := {i₀, k₀}
          rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S]
          refine add_le_add ?_ (Finset.sum_le_sum fun r hr ↦ ?_)
          · simp only [S, Finset.sum_pair hk₀_ne.symm]
            exact hpair
          · have hne : r ≠ i₀ := fun heq ↦
              (Finset.mem_compl.mp hr) (heq ▸ Finset.mem_insert_self i₀ {k₀})
            exact hterm_half r (hother r hne)

private lemma mem_convexHull_halfCube_of_abs_le {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∀ i : Fin m, |x i| ≤ 1 / 2) :
    x ∈ convexHull ℝ {v : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |v i| = 1 / 2} := by
  let f : Fin m → Bool → ℝ := fun i b ↦ if b then 1 / 2 + x i else 1 / 2 - x i
  let w : (Fin m → Bool) → ℝ := fun s ↦ ∏ i : Fin m, f i (s i)
  let v : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ WithLp.toLp 2 fun i : Fin m ↦ if s i then (1 / 2 : ℝ) else -(1 / 2)
  have hf_nonneg (i : Fin m) (b : Bool) : 0 ≤ f i b := by
    have hi := abs_le.mp (hx i)
    cases b <;> dsimp [f] <;> linarith
  have hw_nonneg (s : Fin m → Bool) : 0 ≤ w s :=
    Finset.prod_nonneg fun i _ ↦ hf_nonneg i (s i)
  have hw_sum : ∑ s : Fin m → Bool, w s = 1 := by
    have hprod := Fintype.prod_sum f
    rw [← hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [f]; norm_num
  have hx_eq : ∑ s : Fin m → Bool, w s • v s = x := by
    ext k
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    let g : Fin m → Bool → ℝ := fun i b ↦
      if i = k then f i b * (if b then (1 / 2 : ℝ) else -(1 / 2)) else f i b
    have hterm (s : Fin m → Bool) : w s * v s k = ∏ i : Fin m, g i (s i) := by
      dsimp only [w, v]
      have hsplit := Finset.mul_prod_erase Finset.univ (fun i ↦ f i (s i)) (Finset.mem_univ k)
      have hsplitg := Finset.mul_prod_erase Finset.univ (fun i ↦ g i (s i)) (Finset.mem_univ k)
      rw [← hsplitg, ← hsplit]
      have hrest : ∏ i ∈ Finset.univ.erase k, g i (s i) =
          ∏ i ∈ Finset.univ.erase k, f i (s i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        simp [g, hne]
      rw [hrest]
      change f k (s k) * (∏ i ∈ Finset.univ.erase k, f i (s i)) *
          (if s k then (1 / 2 : ℝ) else -(1 / 2)) =
        g k (s k) * ∏ i ∈ Finset.univ.erase k, f i (s i)
      simp only [g, ↓reduceIte]
      ring
    simp_rw [hterm, ← Fintype.prod_sum g]
    rw [Finset.prod_eq_single k]
    · simp only [g, ↓reduceIte, Fintype.sum_bool, f, Bool.false_eq_true]
      ring
    · intro i _ hi
      simp [g, hi, f]; norm_num
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  rw [← hx_eq]
  refine (convex_convexHull ℝ _).sum_mem (fun s _ ↦ hw_nonneg s) hw_sum fun s _ ↦
    subset_convexHull ℝ _ fun i ↦ ?_
  change |if s i then (1 / 2 : ℝ) else -(1 / 2)| = 1 / 2
  cases s i <;> norm_num

/-- **Pyramidal cube characterization of $V_{D_m}(p)$ (`p.tex:1680-1697`)**: for `2 ≤ m` and
`p ∈ dnLattice m`, `voronoiCellDn m p` is the translate by `p` of the convex hull of the
`2^m` vertices `(±1/2, …, ±1/2)` together with the `2m` signed coordinate unit vectors `±e_j`. -/
theorem voronoiCellDn_eq_vadd_convexHull_pyramidalCube {m : ℕ} (hm : 2 ≤ m)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ dnLattice m) :
    voronoiCellDn m p =
      p +ᵥ convexHull ℝ
        ({x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i| = 1 / 2} ∪
          {x : EuclideanSpace ℝ (Fin m) |
            ∃ j : Fin m,
              x = EuclideanSpace.single j (1 : ℝ) ∨ x = -EuclideanSpace.single j (1 : ℝ)}) := by
  rw [voronoiCellDn_eq_vadd_zero hp]
  congr 1
  let V : Set (EuclideanSpace ℝ (Fin m)) :=
    {x | ∀ i : Fin m, |x i| = 1 / 2} ∪
      {x | ∃ j : Fin m,
        x = EuclideanSpace.single j (1 : ℝ) ∨ x = -EuclideanSpace.single j (1 : ℝ)}
  refine Subset.antisymm ?_ (convexHull_min ?_ (by
    rw [voronoiCellDn_def]; exact Metric.convex_voronoiCell _ _))
  · intro x hx
    rw [mem_voronoiCellDn_zero_iff hm] at hx
    by_cases hall : ∀ i : Fin m, |x i| ≤ 1 / 2
    · exact convexHull_mono Set.subset_union_left (mem_convexHull_halfCube_of_abs_le hall)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hex : ∃ j : Fin m, j ≠ i₀ := by
        by_cases h0 : i₀ = ⟨0, by omega⟩
        · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
          have hv := congrArg Fin.val (heq.trans h0)
          simp at hv
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      obtain ⟨j₁, hj₁⟩ := hex
      have hi₀_le : |x i₀| ≤ 1 := by linarith [hx i₀ j₁ hj₁.symm, abs_nonneg (x j₁)]
      let s₀ : ℝ := if 0 ≤ x i₀ then 1 else -1
      have hs₀_mul : s₀ * |x i₀| = x i₀ := by
        dsimp [s₀]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
      let u : EuclideanSpace ℝ (Fin m) := s₀ • EuclideanSpace.single i₀ (1 : ℝ)
      have hu_mem : u ∈ convexHull ℝ V := by
        refine subset_convexHull ℝ V (Or.inr ⟨i₀, ?_⟩)
        dsimp only [u, s₀]
        split_ifs
        · left; simp
        · right; simp
      by_cases htop : |x i₀| = 1
      · have hxu : x = u := by
          ext i
          by_cases hi : i = i₀
          · subst hi
            simp only [u, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
            rw [← hs₀_mul, htop, mul_one]
          · have hxi : |x i| = 0 := by linarith [hx i₀ i (Ne.symm hi), abs_nonneg (x i)]
            simp [u, PiLp.smul_apply, hi, abs_eq_zero.mp hxi]
        exact hxu ▸ hu_mem
      · have hi₀_lt : |x i₀| < 1 := lt_of_le_of_ne hi₀_le htop
        let t : ℝ := 2 * |x i₀| - 1
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have ht1 : 0 < 1 - t := by dsimp [t]; linarith
        let y : EuclideanSpace ℝ (Fin m) :=
          WithLp.toLp 2 fun i : Fin m ↦ if i = i₀ then s₀ * (1 / 2) else x i / (1 - t)
        have hy_le : ∀ i : Fin m, |y i| ≤ 1 / 2 := by
          intro i
          change |if i = i₀ then s₀ * (1 / 2) else x i / (1 - t)| ≤ 1 / 2
          by_cases hi : i = i₀
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
            dsimp [s₀]; split_ifs <;> norm_num
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, abs_div, abs_of_pos ht1]
            rw [div_le_iff₀ ht1]
            have hbd : |x i| ≤ 1 - |x i₀| := by linarith [hx i₀ i (Ne.symm hi)]
            dsimp [t]; linarith
        have hy_mem : y ∈ convexHull ℝ V :=
          convexHull_mono Set.subset_union_left (mem_convexHull_halfCube_of_abs_le hy_le)
        have hcomb : t • u + (1 - t) • y = x := by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, y, PiLp.single_apply]
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte, mul_one]
            calc t * s₀ + (1 - t) * (s₀ * (1 / 2)) = s₀ * ((1 + t) / 2) := by ring
              _ = s₀ * |x i| := by dsimp [t]; ring
              _ = x i := hs₀_mul
          · simp only [hi, ↓reduceIte, mul_zero, zero_add]
            exact mul_div_cancel₀ (x i) ht1.ne'
        rw [← hcomb]
        exact (convex_convexHull ℝ V) hu_mem hy_mem ht0 ht1.le (by ring)
  · rintro v (hv | ⟨j, rfl | rfl⟩)
    · rw [mem_voronoiCellDn_zero_iff hm]
      intro a b _
      rw [hv a, hv b]; norm_num
    · rw [mem_voronoiCellDn_zero_iff hm]
      intro a b hab
      simp only [PiLp.single_apply]
      by_cases ha : a = j
      · subst ha; simp [hab.symm]
      · by_cases hb : b = j
        · subst hb; simp [ha]
        · simp [ha, hb]
    · rw [mem_voronoiCellDn_zero_iff hm]
      intro a b hab
      simp only [PiLp.neg_apply, abs_neg, PiLp.single_apply]
      by_cases ha : a = j
      · subst ha; simp [hab.symm]
      · by_cases hb : b = j
        · subst hb; simp [ha]
        · simp [ha, hb]

end DnPyramidalCube

/-! ### 2. Dimension threshold $n \in \{1, 2, 3\}$ (`p.tex:1633-1757`) -/

section LowDimThreshold

private lemma voronoiCellDn_inter_subset_voronoiCellAn {n : ℕ}
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    voronoiCellDn (n + 1) p ∩
        (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      voronoiCellAn n p := by
  intro x hx
  rw [Set.mem_inter_iff, mem_voronoiCellDn_iff, SetLike.mem_coe,
    EuclideanSpace.mem_zeroSumHyperplane_iff] at hx
  rw [mem_voronoiCellAn_iff]
  exact ⟨fun q hq ↦ hx.1 q (anLattice_le_dnLattice n hq), hx.2⟩

/-- In dimensions `1 ≤ n ≤ 3`, the $A_n$ Voronoi cell at every lattice point `p ∈ anLattice n`
equals the section of the $D_{n+1}$ Voronoi cell at `p` by `zeroSumHyperplane (n + 1)`
(`p.tex:1633-1652`). -/
theorem voronoiCellAn_eq_voronoiCellDn_inter_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ anLattice n) :
    voronoiCellAn n p =
      voronoiCellDn (n + 1) p ∩
        (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hpH : p ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    exact (mem_anLattice_iff.mp hp).2
  have hH : p +ᵥ (EuclideanSpace.zeroSumHyperplane (n + 1) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x
    simp only [Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (EuclideanSpace.zeroSumHyperplane (n + 1)).add_mem hpH hy,
      fun hx ↦ ⟨x - p, (EuclideanSpace.zeroSumHyperplane (n + 1)).sub_mem hx hpH, by abel⟩⟩
  rw [voronoiCellAn_eq_vadd_zero hp, voronoiCellDn_eq_vadd_zero (anLattice_le_dnLattice n hp),
    ← hH, ← Set.vadd_set_inter]
  congr 1
  refine Subset.antisymm ?_ (voronoiCellDn_inter_subset_voronoiCellAn 0)
  intro x hx
  rw [voronoiCellAn_zero_iff_sub_le_one] at hx
  refine ⟨?_, hx.1⟩
  rw [mem_voronoiCellDn_zero_iff (by omega)]
  have hsum := (EuclideanSpace.mem_zeroSumHyperplane_iff x).mp hx.1
  have hdiff := hx.2
  have habs_le (a b : ℝ) (h1 : a + b ≤ 1) (h2 : a - b ≤ 1) (h3 : -a + b ≤ 1) (h4 : -a - b ≤ 1) :
      |a| + |b| ≤ 1 := by
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> linarith
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · intro i j hij
    rw [Fin.sum_univ_two] at hsum
    have h01 := hdiff 0 1; have h10 := hdiff 1 0
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
    · exact absurd rfl hij
    · exact habs_le _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    · exact habs_le _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    · exact absurd rfl hij
  · intro i j hij
    rw [Fin.sum_univ_three] at hsum
    have h01 := hdiff 0 1; have h10 := hdiff 1 0
    have h02 := hdiff 0 2; have h20 := hdiff 2 0
    have h12 := hdiff 1 2; have h21 := hdiff 2 1
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
      first
      | exact absurd rfl hij
      | exact habs_le _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  · intro i j hij
    rw [Fin.sum_univ_four] at hsum
    have h01 := hdiff 0 1; have h10 := hdiff 1 0
    have h02 := hdiff 0 2; have h20 := hdiff 2 0
    have h03 := hdiff 0 3; have h30 := hdiff 3 0
    have h12 := hdiff 1 2; have h21 := hdiff 2 1
    have h13 := hdiff 1 3; have h31 := hdiff 3 1
    have h23 := hdiff 2 3; have h32 := hdiff 3 2
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
      first
      | exact absurd rfl hij
      | exact habs_le _ _ (by linarith) (by linarith) (by linarith) (by linarith)

private lemma e0_add_e1_mem_dnLattice {n : ℕ} :
    (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin (n + 1)) (1 : ℝ)) ∈ dnLattice (n + 1) := by
  rw [mem_dnLattice_iff]
  refine ⟨fun i ↦ ?_, 1, ?_⟩
  · refine ⟨(if i = 0 then (1 : ℤ) else 0) + (if i = 1 then (1 : ℤ) else 0), ?_⟩
    simp only [PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> norm_num
  · simp only [PiLp.add_apply, Finset.sum_add_distrib, PiLp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num

/-- For `n = 1` and `n = 2`, the off-hyperplane $D_{n+1}$ Voronoi cell at `e_0 + e_1` is disjoint
from `zeroSumHyperplane (n + 1)` (`p.tex:1727-1729`). -/
theorem voronoiCellDn_inter_zeroSumHyperplane_eq_empty_one_two {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2) :
    voronoiCellDn (n + 1)
        (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) ∩
      (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ := by
  let p : EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hp : p ∈ dnLattice (n + 1) := e0_add_e1_mem_dnLattice
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxV, hxH⟩
  rw [voronoiCellDn_eq_vadd_zero hp, Set.mem_vadd_set] at hxV
  obtain ⟨y, hyV, rfl⟩ := hxV
  rw [mem_voronoiCellDn_zero_iff (by omega)] at hyV
  rw [SetLike.mem_coe, EuclideanSpace.mem_zeroSumHyperplane_iff] at hxH
  have hsum_p : ∑ i : Fin (n + 1), p i = 2 := by
    simp only [p, PiLp.add_apply, Finset.sum_add_distrib, PiLp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num
  have hsum_y : ∑ i : Fin (n + 1), y i = -2 := by
    simp only [vadd_eq_add, PiLp.add_apply, Finset.sum_add_distrib, hsum_p] at hxH
    linarith
  have hcases : n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl
  · rw [Fin.sum_univ_two] at hsum_y
    have h01 : |y 0| + |y 1| ≤ 1 := hyV 0 1 (by decide)
    linarith [neg_le_abs (y 0), neg_le_abs (y 1)]
  · rw [Fin.sum_univ_three] at hsum_y
    have h01 : |y 0| + |y 1| ≤ 1 := hyV 0 1 (by decide)
    have h12 : |y 1| + |y 2| ≤ 1 := hyV 1 2 (by decide)
    have h20 : |y 2| + |y 0| ≤ 1 := hyV 2 0 (by decide)
    linarith [neg_le_abs (y 0), neg_le_abs (y 1), neg_le_abs (y 2)]

/-- For `n = 3`, the off-hyperplane $D_4$ Voronoi cell at `e_0 + e_1` meets `zeroSumHyperplane 4`
at the single vertex `(1/2, 1/2, -1/2, -1/2)` (`p.tex:1730-1742`). -/
theorem voronoiCellDn_four_e0_add_e1_inter_eq_singleton :
    voronoiCellDn 4 (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) ∩
      (EuclideanSpace.zeroSumHyperplane 4 : Set (EuclideanSpace ℝ (Fin 4))) =
    {WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2, -1 / 2]} := by
  let p : EuclideanSpace ℝ (Fin 4) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hp : p ∈ dnLattice 4 := e0_add_e1_mem_dnLattice (n := 3)
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, EuclideanSpace.mem_zeroSumHyperplane_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxV, hxH⟩
    rw [voronoiCellDn_eq_vadd_zero hp, Set.mem_vadd_set] at hxV
    obtain ⟨y, hyV, rfl⟩ := hxV
    rw [mem_voronoiCellDn_zero_iff (by decide)] at hyV
    have hsum_p : ∑ i : Fin 4, p i = 2 := by
      simp [p, Fin.sum_univ_four, PiLp.single_apply]; norm_num
    have hsum_y : y 0 + y 1 + y 2 + y 3 = -2 := by
      simp only [vadd_eq_add, PiLp.add_apply, Finset.sum_add_distrib, hsum_p] at hxH
      rw [Fin.sum_univ_four] at hxH
      linarith
    have h01 := hyV 0 1 (by decide)
    have h02 := hyV 0 2 (by decide)
    have h03 := hyV 0 3 (by decide)
    have h12 := hyV 1 2 (by decide)
    have h13 := hyV 1 3 (by decide)
    have h23 := hyV 2 3 (by decide)
    have hy0 : y 0 = -1 / 2 := by
      linarith [neg_le_abs (y 0), neg_le_abs (y 1), neg_le_abs (y 2), neg_le_abs (y 3)]
    have hy1 : y 1 = -1 / 2 := by
      linarith [neg_le_abs (y 0), neg_le_abs (y 1), neg_le_abs (y 2), neg_le_abs (y 3)]
    have hy2 : y 2 = -1 / 2 := by
      linarith [neg_le_abs (y 0), neg_le_abs (y 1), neg_le_abs (y 2), neg_le_abs (y 3)]
    have hy3 : y 3 = -1 / 2 := by
      linarith [neg_le_abs (y 0), neg_le_abs (y 1), neg_le_abs (y 2), neg_le_abs (y 3)]
    ext i
    fin_cases i <;> simp [vadd_eq_add, p, hy0, hy1, hy2, hy3] <;> norm_num
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [voronoiCellDn_eq_vadd_zero hp, Set.mem_vadd_set]
      refine ⟨WithLp.toLp 2 ![(-1 : ℝ) / 2, -1 / 2, -1 / 2, -1 / 2], ?_, ?_⟩
      · rw [mem_voronoiCellDn_zero_iff (by decide)]
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
      · ext i
        fin_cases i <;> simp [vadd_eq_add, p] <;> norm_num
    · simp [Fin.sum_univ_four]; norm_num

/-- The singleton intersection `voronoiCellDn 4 (e_0 + e_1) ∩ zeroSumHyperplane 4` has affine
dimension `0` (`p.tex:1730-1742`). -/
theorem affineDim_voronoiCellDn_four_e0_add_e1_inter :
    Convex.affineDim
      (voronoiCellDn 4 (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) ∩
        (EuclideanSpace.zeroSumHyperplane 4 : Set (EuclideanSpace ℝ (Fin 4)))) = 0 := by
  rw [voronoiCellDn_four_e0_add_e1_inter_eq_singleton, Convex.affineDim_singleton]

/-- For `4 ≤ n`, the vertex `fundVertex n 2` lies in `voronoiCellAn n 0` but outside
`voronoiCellDn (n + 1) 0` (showing the section identity fails for all `n ≥ 4`). -/
theorem fundVertex_two_notMem_voronoiCellDn_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    fundVertex n 2 ∈ voronoiCellAn n 0 ∧ fundVertex n 2 ∉ voronoiCellDn (n + 1) 0 := by
  have hmemA : fundVertex n 2 ∈ voronoiCellAn n 0 := by
    rw [voronoiCellAn_zero_eq_iUnion_fundSimplex n]
    refine Set.mem_iUnion.mpr ⟨1, fundVertex n 2, ?_, ?_⟩
    · rw [fundSimplex_def]
      exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · ext i
      rw [permToLinearIsometry_apply]
      rfl
  refine ⟨hmemA, fun hmemD ↦ ?_⟩
  rw [mem_voronoiCellDn_zero_iff (by omega)] at hmemD
  have hv1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
    rw [Fin.val_one' (n + 1), Nat.mod_eq_of_lt (by omega)]
  have hv2 : ((2 : Fin (n + 1)) : ℕ) = 2 := by
    change 2 % (n + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h01 : (0 : Fin (n + 1)) ≠ (1 : Fin (n + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, hv1] at hv
    omega
  have hbd := hmemD 0 1 h01
  have hx0 : fundVertex n 2 0 = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := by
    rw [fundVertex_apply, Fin.val_zero, hv2]
    have hsub : n + 1 - 2 = n - 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : ℕ) < 2) h, hsub]
  have hx1 : fundVertex n 2 1 = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := by
    rw [fundVertex_apply, hv1, hv2]
    have hsub : n + 1 - 2 = n - 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : ℕ) < 2) h, hsub]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
  rw [hx0, hx1, abs_of_nonneg hnonneg] at hbd
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hbd
  have h1 : 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ 1 := by
    rw [← add_div, ← two_mul] at hbd
    exact hbd
  rw [div_le_one hpos] at h1
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- For `4 ≤ n`, the off-hyperplane $D_{n+1}$ Voronoi cell at `e_0 + e_1` intersects
`zeroSumHyperplane (n + 1)` in a full `n`-dimensional set (`p.tex:1743-1756`). -/
theorem affineDim_voronoiCellDn_e0_add_e1_inter_eq {n : ℕ} (hn : 4 ≤ n) :
    Convex.affineDim
      (voronoiCellDn (n + 1)
          (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) ∩
        (EuclideanSpace.zeroSumHyperplane (n + 1) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) = n := by
  let p : EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    voronoiCellDn (n + 1) p ∩
      (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hp : p ∈ dnLattice (n + 1) := e0_add_e1_mem_dnLattice
  have hH_finrank : Module.finrank ℝ (EuclideanSpace.zeroSumHyperplane (n + 1)) = n := by
    have heq := (projLinearIsometry n (by omega)).toLinearEquiv.finrank_eq
    simpa [finrank_euclideanSpace_fin] using heq
  have hspan : vectorSpan ℝ S = EuclideanSpace.zeroSumHyperplane (n + 1) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact (EuclideanSpace.zeroSumHyperplane (n + 1)).sub_mem hx.2 hy.2
    · intro v hv
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn5 : (5 : ℝ) ≤ (n : ℝ) + 1 := by
        have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      let c : ℝ := 2 / ((n : ℝ) + 1)
      let p₀ : EuclideanSpace ℝ (Fin (n + 1)) := p - c • allOnesVec (n + 1)
      have hp₀H : p₀ ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
        rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
        have hsum_p : ∑ i : Fin (n + 1), p i = 2 := by
          simp only [p, PiLp.add_apply, Finset.sum_add_distrib, PiLp.single_apply,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          norm_num
        simp only [p₀, PiLp.sub_apply, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
          Finset.sum_sub_distrib, hsum_p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, c]
        push_cast
        field_simp [hnpos.ne']
        ring
      have hc_le : c ≤ 2 / 5 := by
        dsimp [c]
        rw [div_le_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 5)]
        linarith
      have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
      have hp₀S : p₀ ∈ S := by
        refine ⟨?_, hp₀H⟩
        rw [voronoiCellDn_eq_vadd_zero hp, Set.mem_vadd_set]
        refine ⟨-(c • allOnesVec (n + 1)), ?_, by simp [p₀, vadd_eq_add, sub_eq_add_neg]⟩
        rw [mem_voronoiCellDn_zero_iff (by omega)]
        intro i j _
        simp only [PiLp.neg_apply, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
          abs_neg, abs_of_nonneg hc_nonneg]
        linarith
      let t : ℝ := 1 / (10 * (‖v‖ + 1))
      have ht_pos : 0 < t := by positivity
      have hpvS : p₀ + t • v ∈ S := by
        refine ⟨?_, (EuclideanSpace.zeroSumHyperplane (n + 1)).add_mem hp₀H
          ((EuclideanSpace.zeroSumHyperplane (n + 1)).smul_mem t hv)⟩
        rw [voronoiCellDn_eq_vadd_zero hp, Set.mem_vadd_set]
        refine ⟨-(c • allOnesVec (n + 1)) + t • v, ?_, by
          simp only [p₀, vadd_eq_add, sub_eq_add_neg]; abel⟩
        rw [mem_voronoiCellDn_zero_iff (by omega)]
        intro i j _
        have hcoord (k : Fin (n + 1)) :
            |(-(c • allOnesVec (n + 1)) + t • v) k| ≤ 1 / 2 := by
          simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, allOnesVec_apply,
            smul_eq_mul, mul_one]
          have hvk : |v k| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
          have htv : t * |v k| ≤ 1 / 10 := by
            calc t * |v k| ≤ t * ‖v‖ := mul_le_mul_of_nonneg_left hvk ht_pos.le
              _ = ‖v‖ / (10 * (‖v‖ + 1)) := by dsimp [t]; ring
              _ ≤ 1 / 10 := by
                rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 10 * (‖v‖ + 1)) (by norm_num)]
                linarith [norm_nonneg v]
          calc |-c + t * v k| ≤ |-c| + |t * v k| := abs_add_le _ _
            _ = c + t * |v k| := by
                rw [abs_neg, abs_of_nonneg hc_nonneg, abs_mul, abs_of_pos ht_pos]
            _ ≤ 2 / 5 + 1 / 10 := by linarith
            _ = 1 / 2 := by norm_num
        linarith [hcoord i, hcoord j]
      have htv_mem : t • v ∈ vectorSpan ℝ S := by
        simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hpvS hp₀S
      simpa [inv_smul_smul₀ ht_pos.ne'] using (vectorSpan ℝ S).smul_mem t⁻¹ htv_mem
  rw [Convex.affineDim_def, hspan, hH_finrank]

/-- **Section threshold lemma (`p.tex:1633-1652`)**: for `1 ≤ n`, the Voronoi cells of $A_n$ are
the sections of the Voronoi cells of $D_{n+1}$ by `zeroSumHyperplane (n + 1)` if and only if
`n ∈ {1, 2, 3}`. -/
theorem voronoiCellAn_eq_voronoiCellDn_inter_iff {n : ℕ} (hn : 1 ≤ n) :
    (∀ p ∈ anLattice n,
      voronoiCellAn n p =
        voronoiCellDn (n + 1) p ∩
          (EuclideanSpace.zeroSumHyperplane (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1))))) ↔
      (n = 1 ∨ n = 2 ∨ n = 3) := by
  constructor
  · intro h
    by_contra hnot
    have hn4 : 4 ≤ n := by omega
    have h0 := h 0 (anLattice n).zero_mem
    obtain ⟨hA, hnotD⟩ := fundVertex_two_notMem_voronoiCellDn_of_four_le hn4
    rw [h0] at hA
    exact hnotD hA.1
  · intro h p hp
    exact voronoiCellAn_eq_voronoiCellDn_inter_of_le_three hn (by omega) hp

end LowDimThreshold

/-! ### 3. Explicit sections for $n = 2, 3$ and `projMatrix 3` image (`p.tex:1758-1804`) -/

section ExplicitSections

private lemma xiVec_two_zero_eq :
    xiVec 2 0 = (1 / 3 : ℝ) • WithLp.toLp 2 ![(2 : ℝ), -1, -1] := by
  ext i
  fin_cases i <;> simp [xiVec_apply] <;> norm_num

private lemma xiVec_three_zero_eq :
    xiVec 3 0 = (1 / 4 : ℝ) • WithLp.toLp 2 ![(3 : ℝ), -1, -1, -1] := by
  ext i
  fin_cases i <;> simp [xiVec_apply] <;> norm_num

private lemma xiVec_three_zero_add_one_eq :
    xiVec 3 0 + xiVec 3 1 = (1 / 2 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 1, -1, -1] := by
  ext i
  fin_cases i <;> simp [xiVec_apply] <;> norm_num

/-- **Regular hexagon section for $n = 2$ (`p.tex:1758-1772`, repaired prefactor `1/3`)**: the
section of `voronoiCellDn 3 0` by `zeroSumHyperplane 3` equals the convex hull of the `6` vertices
`±(1/3) • π(2, -1, -1)` (and coincides with `voronoiCellAn 2 0`). -/
theorem voronoiCellDn_three_section :
    voronoiCellDn 3 0 ∩
        (EuclideanSpace.zeroSumHyperplane 3 : Set (EuclideanSpace ℝ (Fin 3))) =
      convexHull ℝ {x : EuclideanSpace ℝ (Fin 3) |
        ∃ σ : Equiv.Perm (Fin 3),
          x = permToLinearIsometry σ ((1 / 3 : ℝ) • WithLp.toLp 2 ![2, -1, -1]) ∨
            x = -permToLinearIsometry σ ((1 / 3 : ℝ) • WithLp.toLp 2 ![2, -1, -1])} := by
  rw [← voronoiCellAn_eq_voronoiCellDn_inter_of_le_three (n := 2) (by decide) (by decide)
    (anLattice 2).zero_mem]
  rw [voronoiCellAn_zero_eq_convexHull (by decide),
    ← extremePoints_voronoiCellAn_zero (by decide), extremePoints_voronoiCellAn_two]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, ← xiVec_two_zero_eq, permToLinearIsometry_xiVec]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨Equiv.swap 0 i, ?_⟩
    simpa using hi
  · rintro ⟨σ, hσ⟩
    exact ⟨σ 0, hσ⟩

private lemma vertexSet_voronoiCellAn_three_eq :
    ({x : EuclideanSpace ℝ (Fin 4) | ∃ i : Fin 4, x = xiVec 3 i ∨ x = -xiVec 3 i} ∪
      {x : EuclideanSpace ℝ (Fin 4) | ∃ i : Fin 4, i ≠ 0 ∧
        (x = xiVec 3 0 + xiVec 3 i ∨ x = -(xiVec 3 0 + xiVec 3 i))}) =
    ({x : EuclideanSpace ℝ (Fin 4) |
      ∃ σ : Equiv.Perm (Fin 4),
        x = permToLinearIsometry σ ((1 / 2 : ℝ) • WithLp.toLp 2 ![1, 1, -1, -1])} ∪
    {x : EuclideanSpace ℝ (Fin 4) |
      ∃ σ : Equiv.Perm (Fin 4),
        x = permToLinearIsometry σ ((1 / 4 : ℝ) • WithLp.toLp 2 ![3, -1, -1, -1]) ∨
          x = -permToLinearIsometry σ ((1 / 4 : ℝ) • WithLp.toLp 2 ![3, -1, -1, -1])}) := by
  have hsum4 : xiVec 3 0 + xiVec 3 1 + xiVec 3 2 + xiVec 3 3 = 0 := by
    have h := sum_xiVec_eq_zero 3
    rw [Fin.sum_univ_four] at h
    exact h
  have hpart1 :
      {x : EuclideanSpace ℝ (Fin 4) | ∃ i : Fin 4, x = xiVec 3 i ∨ x = -xiVec 3 i} =
      {x : EuclideanSpace ℝ (Fin 4) |
        ∃ σ : Equiv.Perm (Fin 4),
          x = permToLinearIsometry σ ((1 / 4 : ℝ) • WithLp.toLp 2 ![3, -1, -1, -1]) ∨
            x = -permToLinearIsometry σ ((1 / 4 : ℝ) • WithLp.toLp 2 ![3, -1, -1, -1])} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← xiVec_three_zero_eq, permToLinearIsometry_xiVec]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Equiv.swap 0 i, by simpa using hi⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ 0, hσ⟩⟩
  have hpart2 :
      {x : EuclideanSpace ℝ (Fin 4) | ∃ i : Fin 4, i ≠ 0 ∧
        (x = xiVec 3 0 + xiVec 3 i ∨ x = -(xiVec 3 0 + xiVec 3 i))} =
      {x : EuclideanSpace ℝ (Fin 4) |
        ∃ σ : Equiv.Perm (Fin 4),
          x = permToLinearIsometry σ ((1 / 2 : ℝ) • WithLp.toLp 2 ![1, 1, -1, -1])} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← xiVec_three_zero_add_one_eq, map_add,
      permToLinearIsometry_xiVec]
    constructor
    · rintro ⟨i, hi0, rfl | rfl⟩
      · refine ⟨Equiv.swap 1 i, ?_⟩
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hi0.symm, Equiv.swap_apply_left]
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi0 ⊢
        · exact absurd rfl hi0
        · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
          refine ⟨τ, ?_⟩
          have h0 : τ 0 = 2 := by decide
          have h1 : τ 1 = 3 := by decide
          rw [h0, h1, neg_eq_iff_add_eq_zero, ← hsum4]
          abel
        · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
          refine ⟨τ, ?_⟩
          have h0 : τ 0 = 1 := by decide
          have h1 : τ 1 = 3 := by decide
          rw [h0, h1, neg_eq_iff_add_eq_zero, ← hsum4]
          abel
        · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
          refine ⟨τ, ?_⟩
          have h0 : τ 0 = 1 := by decide
          have h1 : τ 1 = 2 := by decide
          rw [h0, h1, neg_eq_iff_add_eq_zero, ← hsum4]
          abel
    · rintro ⟨σ, rfl⟩
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      generalize ha : σ 0 = a
      generalize hb : σ 1 = b
      rw [ha, hb] at hne
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne ⊢
      · exact absurd rfl hne
      · exact ⟨1, by decide, Or.inl rfl⟩
      · exact ⟨2, by decide, Or.inl rfl⟩
      · exact ⟨3, by decide, Or.inl rfl⟩
      · exact ⟨1, by decide, Or.inl (add_comm _ _)⟩
      · exact absurd rfl hne
      · exact ⟨3, by decide, Or.inr (eq_neg_of_add_eq_zero_left (by rw [← hsum4]; abel))⟩
      · exact ⟨2, by decide, Or.inr (eq_neg_of_add_eq_zero_left (by rw [← hsum4]; abel))⟩
      · exact ⟨2, by decide, Or.inl (add_comm _ _)⟩
      · exact ⟨3, by decide, Or.inr (eq_neg_of_add_eq_zero_left (by rw [← hsum4]; abel))⟩
      · exact absurd rfl hne
      · exact ⟨1, by decide, Or.inr (eq_neg_of_add_eq_zero_left (by rw [← hsum4]; abel))⟩
      · exact ⟨3, by decide, Or.inl (add_comm _ _)⟩
      · exact ⟨2, by decide, Or.inr (eq_neg_of_add_eq_zero_left (by rw [← hsum4]; abel))⟩
      · exact ⟨1, by decide, Or.inr (eq_neg_of_add_eq_zero_left (by rw [← hsum4]; abel))⟩
      · exact absurd rfl hne
  rw [Set.union_comm, hpart1, hpart2]

/-- **Rhombic dodecahedron section for $n = 3$ (`p.tex:1773-1790`)**: the section of the $24$-cell
`voronoiCellDn 4 0` by `zeroSumHyperplane 4` equals the convex hull of the `6` permutations of
`(1/2) • (1, 1, -1, -1)` together with the `8` signed permutations `±(1/4) • (3, -1, -1, -1)` (and
coincides with `voronoiCellAn 3 0`). -/
theorem voronoiCellDn_four_section :
    voronoiCellDn 4 0 ∩
        (EuclideanSpace.zeroSumHyperplane 4 : Set (EuclideanSpace ℝ (Fin 4))) =
      convexHull ℝ
        ({x : EuclideanSpace ℝ (Fin 4) |
          ∃ σ : Equiv.Perm (Fin 4),
            x = permToLinearIsometry σ ((1 / 2 : ℝ) • WithLp.toLp 2 ![1, 1, -1, -1])} ∪
        {x : EuclideanSpace ℝ (Fin 4) |
          ∃ σ : Equiv.Perm (Fin 4),
            x = permToLinearIsometry σ ((1 / 4 : ℝ) • WithLp.toLp 2 ![3, -1, -1, -1]) ∨
              x = -permToLinearIsometry σ ((1 / 4 : ℝ) • WithLp.toLp 2 ![3, -1, -1, -1])}) := by
  rw [← voronoiCellAn_eq_voronoiCellDn_inter_of_le_three (n := 3) (by decide) (by decide)
    (anLattice 3).zero_mem]
  rw [voronoiCellAn_zero_eq_convexHull (by decide),
    ← extremePoints_voronoiCellAn_zero (by decide),
    extremePoints_voronoiCellAn_three, vertexSet_voronoiCellAn_three_eq]

private lemma projMatrix_three_xiVec_zero :
    matrixLinearMap (projMatrix 3) (xiVec 3 0) = WithLp.toLp 2 ![(-1 : ℝ) / 2, 1 / 2, 1 / 2] := by
  ext i
  rw [matrixLinearMap_apply, projMatrix_three, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  fin_cases i <;> simp [Fin.sum_univ_four, xiVec_apply]
  norm_num

private lemma projMatrix_three_xiVec_one :
    matrixLinearMap (projMatrix 3) (xiVec 3 1) = WithLp.toLp 2 ![(1 : ℝ) / 2, -1 / 2, 1 / 2] := by
  ext i
  rw [matrixLinearMap_apply, projMatrix_three, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  fin_cases i <;> simp [Fin.sum_univ_four, xiVec_apply]
  norm_num

private lemma projMatrix_three_xiVec_two :
    matrixLinearMap (projMatrix 3) (xiVec 3 2) = WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, -1 / 2] := by
  ext i
  rw [matrixLinearMap_apply, projMatrix_three, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  fin_cases i <;> simp [Fin.sum_univ_four, xiVec_apply]
  norm_num

private lemma projMatrix_three_xiVec_three :
    matrixLinearMap (projMatrix 3) (xiVec 3 3) =
      WithLp.toLp 2 ![(-1 : ℝ) / 2, -1 / 2, -1 / 2] := by
  ext i
  rw [matrixLinearMap_apply, projMatrix_three, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  fin_cases i <;> simp [Fin.sum_univ_four, xiVec_apply] <;> norm_num

/-- **Projected 3D rhombic dodecahedron (`p.tex:1792-1804`)**: the orthogonal projection
`matrixLinearMap (projMatrix 3)` maps the $D_4$ section `voronoiCellDn 4 0 ∩ zeroSumHyperplane 4`
onto the standard 3D rhombic dodecahedron with vertices `±e_0, ±e_1, ±e_2` and
`(±1/2, ±1/2, ±1/2)`. -/
theorem projMatrix_three_image_voronoiCellDn_four_section :
    matrixLinearMap (projMatrix 3) ''
      (voronoiCellDn 4 0 ∩
        (EuclideanSpace.zeroSumHyperplane 4 : Set (EuclideanSpace ℝ (Fin 4)))) =
    convexHull ℝ
      ({x : EuclideanSpace ℝ (Fin 3) |
        ∃ i : Fin 3,
          x = EuclideanSpace.single i (1 : ℝ) ∨ x = -EuclideanSpace.single i (1 : ℝ)} ∪
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i = 1 / 2 ∨ x i = -1 / 2}) := by
  rw [voronoiCellDn_four_section, ← vertexSet_voronoiCellAn_three_eq, LinearMap.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, (⟨i, rfl | rfl⟩ | ⟨i, hi0, rfl | rfl⟩), rfl⟩
    · refine Or.inr fun k ↦ ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [projMatrix_three_xiVec_zero]; fin_cases k <;> simp
      · rw [projMatrix_three_xiVec_one]; fin_cases k <;> simp
      · rw [projMatrix_three_xiVec_two]; fin_cases k <;> simp
      · rw [projMatrix_three_xiVec_three]; fin_cases k <;> simp
    · refine Or.inr fun k ↦ ?_
      rw [map_neg]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [projMatrix_three_xiVec_zero]; fin_cases k <;> simp <;> norm_num
      · rw [projMatrix_three_xiVec_one]; fin_cases k <;> simp <;> norm_num
      · rw [projMatrix_three_xiVec_two]; fin_cases k <;> simp <;> norm_num
      · rw [projMatrix_three_xiVec_three]; fin_cases k <;> simp <;> norm_num
    · rw [map_add, projMatrix_three_xiVec_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi0 ⊢
      · exact absurd rfl hi0
      · refine Or.inl ⟨2, Or.inl ?_⟩
        rw [projMatrix_three_xiVec_one]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine Or.inl ⟨1, Or.inl ?_⟩
        rw [projMatrix_three_xiVec_two]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine Or.inl ⟨0, Or.inr ?_⟩
        rw [projMatrix_three_xiVec_three]
        ext k; fin_cases k <;> simp <;> norm_num
    · rw [map_neg, map_add, projMatrix_three_xiVec_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi0 ⊢
      · exact absurd rfl hi0
      · refine Or.inl ⟨2, Or.inr ?_⟩
        rw [projMatrix_three_xiVec_one]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine Or.inl ⟨1, Or.inr ?_⟩
        rw [projMatrix_three_xiVec_two]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine Or.inl ⟨0, Or.inl ?_⟩
        rw [projMatrix_three_xiVec_three]
        ext k; fin_cases k <;> simp <;> norm_num
  · rintro (⟨i, rfl | rfl⟩ | hy)
    · fin_cases i
      · refine ⟨-(xiVec 3 0 + xiVec 3 3), Or.inr ⟨3, by decide, Or.inr rfl⟩, ?_⟩
        rw [map_neg, map_add, projMatrix_three_xiVec_zero, projMatrix_three_xiVec_three]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine ⟨xiVec 3 0 + xiVec 3 2, Or.inr ⟨2, by decide, Or.inl rfl⟩, ?_⟩
        rw [map_add, projMatrix_three_xiVec_zero, projMatrix_three_xiVec_two]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine ⟨xiVec 3 0 + xiVec 3 1, Or.inr ⟨1, by decide, Or.inl rfl⟩, ?_⟩
        rw [map_add, projMatrix_three_xiVec_zero, projMatrix_three_xiVec_one]
        ext k; fin_cases k <;> simp <;> norm_num
    · fin_cases i
      · refine ⟨xiVec 3 0 + xiVec 3 3, Or.inr ⟨3, by decide, Or.inl rfl⟩, ?_⟩
        rw [map_add, projMatrix_three_xiVec_zero, projMatrix_three_xiVec_three]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine ⟨-(xiVec 3 0 + xiVec 3 2), Or.inr ⟨2, by decide, Or.inr rfl⟩, ?_⟩
        rw [map_neg, map_add, projMatrix_three_xiVec_zero, projMatrix_three_xiVec_two]
        ext k; fin_cases k <;> simp <;> norm_num
      · refine ⟨-(xiVec 3 0 + xiVec 3 1), Or.inr ⟨1, by decide, Or.inr rfl⟩, ?_⟩
        rw [map_neg, map_add, projMatrix_three_xiVec_zero, projMatrix_three_xiVec_one]
        ext k; fin_cases k <;> simp <;> norm_num
    · rcases hy 0 with h0 | h0 <;> rcases hy 1 with h1 | h1 <;> rcases hy 2 with h2 | h2
      · refine ⟨-xiVec 3 3, Or.inl ⟨3, Or.inr rfl⟩, ?_⟩
        rw [map_neg, projMatrix_three_xiVec_three]
        ext k; fin_cases k <;> simp [h0, h1, h2] <;> norm_num
      · refine ⟨xiVec 3 2, Or.inl ⟨2, Or.inl rfl⟩, ?_⟩
        rw [projMatrix_three_xiVec_two]
        ext k; fin_cases k <;> simp [h0, h1, h2]
      · refine ⟨xiVec 3 1, Or.inl ⟨1, Or.inl rfl⟩, ?_⟩
        rw [projMatrix_three_xiVec_one]
        ext k; fin_cases k <;> simp [h0, h1, h2]
      · refine ⟨-xiVec 3 0, Or.inl ⟨0, Or.inr rfl⟩, ?_⟩
        rw [map_neg, projMatrix_three_xiVec_zero]
        ext k; fin_cases k <;> simp [h0, h1, h2] <;> norm_num
      · refine ⟨xiVec 3 0, Or.inl ⟨0, Or.inl rfl⟩, ?_⟩
        rw [projMatrix_three_xiVec_zero]
        ext k; fin_cases k <;> simp [h0, h1, h2]
      · refine ⟨-xiVec 3 1, Or.inl ⟨1, Or.inr rfl⟩, ?_⟩
        rw [map_neg, projMatrix_three_xiVec_one]
        ext k; fin_cases k <;> simp [h0, h1, h2] <;> norm_num
      · refine ⟨-xiVec 3 2, Or.inl ⟨2, Or.inr rfl⟩, ?_⟩
        rw [map_neg, projMatrix_three_xiVec_two]
        ext k; fin_cases k <;> simp [h0, h1, h2] <;> norm_num
      · refine ⟨xiVec 3 3, Or.inl ⟨3, Or.inl rfl⟩, ?_⟩
        rw [projMatrix_three_xiVec_three]
        ext k; fin_cases k <;> simp [h0, h1, h2]

end ExplicitSections

end Papers.arxiv_2304_10186
