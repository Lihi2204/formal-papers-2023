module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.HexPacking

/-!
# Regular `2 * k`-gon Half-Vertices and Section 2 Triple Coloring Reduction

Geometric and convex-analytic setup specializing the Section 2 hexagon lattice tiling criterion
(`HexPacking`) to regular `2 * k`-gon unit balls `C = (Polygon.regular (2 * k) 0 2 0).hull ℝ` and
inscribed centrally symmetric hexagons defined by vertex triples `(A₁, A₂, A₃)`:

* **Half-radius regular polygon vertices**: `regHalfVertex` with API lemmas `regHalfVertex_def`,
  `regHalfVertex_apply`, `two_smul_regHalfVertex_eq`, and `regHalfVertex_mem_half_hull`.
* **Edge-normal inner product bounds**: exact cosine formula `inner_regUnitNormal_regHalfVertex_eq`,
  global upper bound `inner_regUnitNormal_regHalfVertex_le`, and strict interior bound
  `inner_regUnitNormal_regHalfVertex_lt` away from the two endpoints of edge `j`.
* **Half-hull and hyperplane separation wrappers**: `inner_le_of_mem_half_hull_vertices`,
  `inner_le_of_mem_half_hull_norm`, `disjoint_sum_of_strict_sep_of_half_hull`,
  `disjoint_sum_of_lt_le_sep_A1A2`, and `disjoint_sum_of_le_lt_sep_A3A4`.
* **Master Section 2 reduction**: `exists_regularColoring_six_of_triple`, discharging vertex
  containment, opposite-half-plane interior exclusion, and `2 • e₂` translate disjointness
  internally to reduce existence of a regular proper `6`-coloring to the sublattice determinant
  bounds and the three remaining translate disjointness checks.

## Main declarations

* `regHalfVertex`, `regHalfVertex_def`, `regHalfVertex_apply`, `two_smul_regHalfVertex_eq`,
  `regHalfVertex_mem_half_hull`.
* `inner_regUnitNormal_regHalfVertex_eq`, `inner_regUnitNormal_regHalfVertex_le`,
  `inner_regUnitNormal_regHalfVertex_lt`.
* `inner_le_of_mem_half_hull_vertices`, `inner_le_of_mem_half_hull_norm`,
  `disjoint_sum_of_strict_sep_of_half_hull`, `disjoint_sum_of_lt_le_sep_A1A2`,
  `disjoint_sum_of_le_lt_sep_A3A4`.
* `exists_regularColoring_six_of_triple`.

## Source correspondence

* `szines.tex` (`arXiv:2301.13695v1`): Section 2
  (`\label{coloring}`, centrally symmetric hexagon inscribed in `C / 2`, opposite-side normal
  separation, and reduction of the packing verification) and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Half-Radius Regular Polygon Vertices -/

section HalfVertices

/-- Half-radius vertex of the canonical regular `2 * k`-gon `Polygon.regular (2 * k) 0 2 0`,
located at angle `m * π / k` on the unit Euclidean circle. -/
noncomputable def regHalfVertex (k m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (m * Real.pi / k), Real.sin (m * Real.pi / k)]

/-- Definitional unfolding of `regHalfVertex`. -/
theorem regHalfVertex_def (k m : ℕ) :
    regHalfVertex k m = !₂[Real.cos (m * Real.pi / k), Real.sin (m * Real.pi / k)] := by rfl

/-- Coordinate evaluation of `Polygon.regHalfVertex`. -/
@[simp, grind =]
theorem regHalfVertex_apply (k m : ℕ) (i : Fin 2) :
    regHalfVertex k m i =
      if i = 0 then Real.cos (m * Real.pi / k) else Real.sin (m * Real.pi / k) := by
  fin_cases i <;> rfl

private lemma norm_regHalfVertex (k m : ℕ) : ‖regHalfVertex k m‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, regHalfVertex_apply, regHalfVertex_apply]
  simp [Real.cos_sq_add_sin_sq]

/-- For `1 ≤ k`, `2 • Polygon.regHalfVertex k m` equals vertex `m % (2 * k)` of
`Polygon.regular (2 * k) 0 2 0`. -/
theorem two_smul_regHalfVertex_eq {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    2 • regHalfVertex k m =
      regular (2 * k) 0 2 0 ⟨m % (2 * k), Nat.mod_lt _ (by positivity)⟩ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℕ := m % (2 * k)
  let q : ℕ := m / (2 * k)
  have hm_eq : r + 2 * k * q = m := Nat.mod_add_div m (2 * k)
  have harg : (m : ℝ) * Real.pi / k = (r : ℝ) * Real.pi / k + (q : ℝ) * (2 * Real.pi) := by
    have hm_real : (m : ℝ) = (r : ℝ) + 2 * (k : ℝ) * (q : ℝ) := by
      exact_mod_cast hm_eq.symm
    rw [hm_real]
    field_simp [hk0]
  have harg' : 2 * Real.pi * ((r : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = (r : ℝ) * Real.pi / k := by
    push_cast
    field_simp [hk0]
  ext i
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · simp only [two_smul, PiLp.add_apply, regHalfVertex_apply, ↓reduceIte, regular_apply,
      PiLp.zero_apply, zero_add]
    rw [harg, Real.cos_periodic.nat_mul q]
    change Real.cos (↑r * Real.pi / ↑k) + Real.cos (↑r * Real.pi / ↑k) =
      2 * Real.cos (2 * Real.pi * ((r : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ))
    rw [harg']
    ring
  · simp only [two_smul, PiLp.add_apply, regHalfVertex_apply, Fin.reduceEq, ↓reduceIte,
      regular_apply, PiLp.zero_apply, zero_add]
    rw [harg, Real.sin_periodic.nat_mul q]
    change Real.sin (↑r * Real.pi / ↑k) + Real.sin (↑r * Real.pi / ↑k) =
      2 * Real.sin (2 * Real.pi * ((r : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ))
    rw [harg']
    ring

private lemma regHalfVertex_mod {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    regHalfVertex k (m % (2 * k)) = regHalfVertex k m := by
  have h2 : (2 : ℕ) • regHalfVertex k (m % (2 * k)) = 2 • regHalfVertex k m := by
    rw [two_smul_regHalfVertex_eq hk (m % (2 * k)), two_smul_regHalfVertex_eq hk m]
    simp
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h2
  simp only [two_smul, PiLp.add_apply] at hi
  linarith

private lemma regHalfVertex_add_k {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    regHalfVertex k (m + k) = -regHalfVertex k m := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : ((m + k : ℕ) : ℝ) * Real.pi / k = (m : ℝ) * Real.pi / k + Real.pi := by
    push_cast
    field_simp [hk0]
  ext i
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · simp only [regHalfVertex_apply, ↓reduceIte, PiLp.neg_apply, harg, Real.cos_add_pi]
  · simp only [regHalfVertex_apply, Fin.reduceEq, ↓reduceIte, PiLp.neg_apply, harg, Real.sin_add_pi]

/-- For `1 ≤ k`, `Polygon.regHalfVertex k m` lies in `(1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ`.
-/
theorem regHalfVertex_mem_half_hull {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    regHalfVertex k m ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div, inv_inv,
    show (2 : ℝ) • regHalfVertex k m = 2 • regHalfVertex k m by module,
    two_smul_regHalfVertex_eq hk m]
  exact (regular (2 * k) 0 2 0).apply_mem_hull ℝ _

end HalfVertices

/-! ### Edge-Normal Inner Product Formulas and Strict Interior Bounds -/

section NormalInnerProducts

/-- Exact inner product between outer unit edge normal `Polygon.regUnitNormal k j` and half-vertex
`Polygon.regHalfVertex k m` for `1 ≤ k`. -/
theorem inner_regUnitNormal_regHalfVertex_eq {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) (m : ℕ) :
    ⟪regUnitNormal k j, regHalfVertex k m⟫ =
      Real.cos ((2 * (j : ℝ) + 1 - 2 * m) * Real.pi / (2 * k)) := by
  rw [inner_regUnitNormal_eq, regHalfVertex_apply, regHalfVertex_apply]
  simp only [↓reduceIte, Fin.reduceEq]
  rw [← Real.cos_sub]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

/-- Global upper bound `⟪regUnitNormal k j, regHalfVertex k m⟫ ≤ cos (π / (2 * k))` for `2 ≤ k`. -/
theorem inner_regUnitNormal_regHalfVertex_le {k : ℕ} (hk : 2 ≤ k) (j : Fin (2 * k)) (m : ℕ) :
    ⟪regUnitNormal k j, regHalfVertex k m⟫ ≤ Real.cos (Real.pi / (2 * k)) := by
  have hmem : (2 : ℝ) • regHalfVertex k m ∈ (regular (2 * k) 0 2 0).hull ℝ := by
    rw [show (2 : ℝ) • regHalfVertex k m = 2 • regHalfVertex k m by module,
      two_smul_regHalfVertex_eq (by omega) m]
    exact (regular (2 * k) 0 2 0).apply_mem_hull ℝ _
  have hle := (mem_hull_regular_iff hk two_pos _).mp hmem j
  rw [real_inner_smul_right] at hle
  linarith

private lemma cos_mul_pi_div_lt_cos_pi_div {k n : ℕ} (hk : 2 ≤ k) (hn3 : 3 ≤ n)
    (hn_hi : n ≤ 4 * k - 3) :
    Real.cos ((n : ℝ) * Real.pi / (2 * k)) < Real.cos (Real.pi / (2 * k)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < 2 * k := by positivity
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_hiR : (n : ℝ) ≤ 4 * (k : ℝ) - 3 := by
    have hle : (n : ℤ) ≤ 4 * (k : ℤ) - 3 := by omega
    exact_mod_cast hle
  set θ₀ : ℝ := Real.pi / (2 * k)
  set θ : ℝ := (n : ℝ) * Real.pi / (2 * k)
  have hθ₀_nn : 0 ≤ θ₀ := by positivity
  have hθ₀_le_pi : θ₀ ≤ Real.pi := by
    dsimp [θ₀]
    rw [div_le_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  have hθ₀_lt_θ : θ₀ < θ := by
    dsimp [θ₀, θ]
    rw [div_lt_div_iff_of_pos_right hk_pos]
    nlinarith [Real.pi_pos]
  by_cases hθ_le : θ ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨hθ₀_nn, hθ₀_le_pi⟩ ⟨hθ₀_nn.trans hθ₀_lt_θ.le, hθ_le⟩ hθ₀_lt_θ
  · have hθ_gt : Real.pi < θ := lt_of_not_ge hθ_le
    have hθ_ub : θ ≤ 2 * Real.pi - 3 * θ₀ := by
      dsimp [θ, θ₀]
      have h1 : (n : ℝ) * Real.pi / (2 * k) ≤ (4 * (k : ℝ) - 3) * Real.pi / (2 * k) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn_hiR Real.pi_pos.le) hk_pos.le
      have h2 : (4 * (k : ℝ) - 3) * Real.pi / (2 * k) = 2 * Real.pi - 3 * (Real.pi / (2 * k)) := by
        field_simp [hk_pos.ne']
        ring
      linarith
    have h2pi_sub_lt : 2 * Real.pi - θ < Real.pi := by linarith
    have hθ₀_lt_sub : θ₀ < 2 * Real.pi - θ := by
      have hθ₀_pos : 0 < θ₀ := by positivity
      linarith
    rw [← Real.cos_two_pi_sub θ]
    exact Real.strictAntiOn_cos ⟨hθ₀_nn, hθ₀_le_pi⟩
      ⟨hθ₀_nn.trans hθ₀_lt_sub.le, h2pi_sub_lt.le⟩ hθ₀_lt_sub

/-- Strict interior bound `⟪regUnitNormal k j, regHalfVertex k m⟫ < cos (π / (2 * k))` for
`2 ≤ k` whenever `m % (2 * k)` is neither endpoint `j` nor `(j + 1) % (2 * k)` of edge `j`. -/
theorem inner_regUnitNormal_regHalfVertex_lt {k : ℕ} (hk : 2 ≤ k) (j : Fin (2 * k)) (m : ℕ)
    (hmj : m % (2 * k) ≠ (j : ℕ)) (hmj1 : m % (2 * k) ≠ ((j : ℕ) + 1) % (2 * k)) :
    ⟪regUnitNormal k j, regHalfVertex k m⟫ < Real.cos (Real.pi / (2 * k)) := by
  let m' : ℕ := m % (2 * k)
  have hm'_lt : m' < 2 * k := Nat.mod_lt _ (by omega)
  have hj_lt : (j : ℕ) < 2 * k := j.isLt
  have hj_mod : ((j : ℕ) + 1) % (2 * k) = if (j : ℕ) + 1 = 2 * k then 0 else (j : ℕ) + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [← regHalfVertex_mod (by omega) m, inner_regUnitNormal_regHalfVertex_eq (by omega) j m']
  let t : ℤ := 2 * (j : ℤ) + 1 - 2 * (m' : ℤ)
  have ht_eq : (2 * (j : ℝ) + 1 - 2 * (m' : ℝ)) * Real.pi / (2 * k) =
      (t : ℝ) * Real.pi / (2 * k) := by
    dsimp [t]
    push_cast
    ring
  rw [ht_eq]
  have ht_cases : (3 ≤ t ∧ t ≤ 4 * (k : ℤ) - 3) ∨ (3 ≤ -t ∧ -t ≤ 4 * (k : ℤ) - 3) := by
    have hm'_ne_j : m' ≠ (j : ℕ) := hmj
    have hm'_ne_j1 : m' ≠ ((j : ℕ) + 1) % (2 * k) := hmj1
    rw [hj_mod] at hm'_ne_j1
    split_ifs at hm'_ne_j1 <;> omega
  rcases ht_cases with ⟨ht3, ht_hi⟩ | ⟨ht3, ht_hi⟩
  · have ht_nat : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    have h := cos_mul_pi_div_lt_cos_pi_div hk (n := t.toNat) (by omega) (by omega)
    rwa [show ((t.toNat : ℕ) : ℝ) = (t : ℝ) by exact_mod_cast ht_nat] at h
  · have ht_nat : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have h := cos_mul_pi_div_lt_cos_pi_div hk (n := (-t).toNat) (by omega) (by omega)
    rw [← Real.cos_neg ((t : ℝ) * Real.pi / (2 * k)),
      show -((t : ℝ) * Real.pi / (2 * k)) = (((-t).toNat : ℕ) : ℝ) * Real.pi / (2 * k) by
        rw [show (((-t).toNat : ℕ) : ℝ) = (-t : ℝ) by exact_mod_cast ht_nat]; ring]
    exact h

end NormalInnerProducts

/-! ### Convex-Hull Inner Product Bounds and Hyperplane Separation Wrappers -/

section SeparationWrappers

/-- If every half-radius vertex `Polygon.regHalfVertex k j` satisfies `⟪u, ·⟫ ≤ N`, then the same
linear bound holds on `(1 / 2 : ℝ) • (Polygon.regular (2 * k) 0 2 0).hull ℝ`. -/
theorem inner_le_of_mem_half_hull_vertices {k : ℕ} (hk : 2 ≤ k)
    {u : EuclideanSpace ℝ (Fin 2)} {N : ℝ}
    (hvert : ∀ j : Fin (2 * k), ⟪u, regHalfVertex k j⟫ ≤ N) :
    ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ, ⟪u, c⟫ ≤ N := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫ ≤ 2 * N} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hax : a * ⟪u, x⟫ ≤ a * (2 * N) := mul_le_mul_of_nonneg_left hx ha
    have hby : b * ⟪u, y⟫ ≤ b * (2 * N) := mul_le_mul_of_nonneg_left hy hb
    calc a * ⟪u, x⟫ + b * ⟪u, y⟫
        ≤ a * (2 * N) + b * (2 * N) := add_le_add hax hby
      _ = (a + b) * (2 * N) := by ring
      _ = 2 * N := by rw [hab, one_mul]
  have hsub : (regular (2 * k) 0 2 0).hull ℝ ⊆ {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫ ≤ 2 * N} := by
    rw [hull_def, vertexSet_def]
    refine convexHull_min ?_ hconv
    rintro _ ⟨j, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hmod : (j : ℕ) % (2 * k) = (j : ℕ) := Nat.mod_eq_of_lt j.isLt
    have hj_eq : regular (2 * k) 0 2 0 j = (2 : ℝ) • regHalfVertex k j := by
      have h := two_smul_regHalfVertex_eq (k := k) (by omega) (j : ℕ)
      have hj_fin : (⟨(j : ℕ) % (2 * k), Nat.mod_lt _ (by positivity)⟩ : Fin (2 * k)) = j :=
        Fin.ext hmod
      rw [hj_fin] at h
      rw [← h]
      module
    rw [hj_eq, real_inner_smul_right]
    linarith [hvert j]
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ⟪u, x⟫ ≤ 2 * N := hsub hx
  rw [real_inner_smul_right]
  linarith

/-- If `‖u‖ ≤ N`, then `⟪u, c⟫ ≤ N` for all `c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ`.
-/
theorem inner_le_of_mem_half_hull_norm {k : ℕ} (hk : 2 ≤ k)
    {u : EuclideanSpace ℝ (Fin 2)} {N : ℝ} (hu : ‖u‖ ≤ N) :
    ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ, ⟪u, c⟫ ≤ N := by
  refine inner_le_of_mem_half_hull_vertices hk fun j ↦ ?_
  calc ⟪u, regHalfVertex k j⟫
      ≤ ‖u‖ * ‖regHalfVertex k j‖ := real_inner_le_norm u _
    _ = ‖u‖ := by rw [norm_regHalfVertex, mul_one]
    _ ≤ N := hu

private lemma hexTile_inner_le_of_le_all {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {u : EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (h_le : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ ≤ M)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ hexTile e₁ e₂ α β) :
    ⟪u, h⟫ ≤ M := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫ ≤ M} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hax : a * ⟪u, x⟫ ≤ a * M := mul_le_mul_of_nonneg_left hx ha
    have hby : b * ⟪u, y⟫ ≤ b * M := mul_le_mul_of_nonneg_left hy hb
    calc a * ⟪u, x⟫ + b * ⟪u, y⟫
        ≤ a * M + b * M := add_le_add hax hby
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hsub : convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) ⊆ {x | ⟪u, x⟫ ≤ M} :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact h_le i) hconv
  exact hsub (hexTile_subset_convexHull hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hh)

/-- Strict vertex-level hyperplane separation wrapper for
`hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ` and its translate by `v`. -/
theorem disjoint_sum_of_strict_sep_of_half_hull {k : ℕ} (hk : 2 ≤ k)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ < M)
    (hC : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ, ⟪u, c⟫ ≤ N)
    (hHv : ∀ i : Fin 6, M' < ⟪u, v + hexVertex e₁ e₂ α β i⟫)
    (hsep : M + 2 * N ≤ M') :
    Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + v) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)) := by
  have hK_sym : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ,
      -c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := fun _ hc ↦
    (body_half_smul (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0)).neg_mem hc
  refine disjoint_sum_of_strict_linear_sep hK_sym ?_ hC ?_ hsep
  · intro h hh
    exact hexTile_linear_lt_of_lt_all hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (f := (innerSL ℝ u).toLinearMap) hH hh
  · intro h hh
    have h_lt : ∀ i : Fin 6,
        (innerSL ℝ (-u)).toLinearMap (hexVertex e₁ e₂ α β i) < -M' + ⟪u, v⟫ := fun i ↦ by
      change ⟪-u, hexVertex e₁ e₂ α β i⟫ < -M' + ⟪u, v⟫
      rw [inner_neg_left]
      have hi := hHv i
      rw [inner_add_right] at hi
      linarith
    have hres := hexTile_linear_lt_of_lt_all hdet hα₁ hα₂ hβ₁ hβ₂ hαβ h_lt hh
    change ⟪-u, h⟫ < -M' + ⟪u, v⟫ at hres
    rw [inner_neg_left] at hres
    rw [inner_add_right]
    linarith

/-- Hyperplane separation wrapper using open-edge `A₁ -- A₂` exclusion on `H` and non-strict
vertex bounds on `v + H`. -/
theorem disjoint_sum_of_lt_le_sep_A1A2 {k : ℕ} (hk : 2 ≤ k)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH_le : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ ≤ M)
    (hH_eq : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ = M → i = 0 ∨ i = 1)
    (hC : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ, ⟪u, c⟫ ≤ N)
    (hHv : ∀ i : Fin 6, M' ≤ ⟪u, v + hexVertex e₁ e₂ α β i⟫)
    (hsep : M + 2 * N ≤ M') :
    Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + v) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)) := by
  have hK_sym : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ,
      -c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := fun _ hc ↦
    (body_half_smul (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0)).neg_mem hc
  refine disjoint_sum_of_lt_le_linear_sep hK_sym ?_ hC ?_ hsep
  · intro h hh
    exact hexTile_linear_lt_of_only_A1A2 hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (f := (innerSL ℝ u).toLinearMap) hH_le hH_eq hh
  · intro h hh
    have h_neg : ∀ i : Fin 6, ⟪-u, hexVertex e₁ e₂ α β i⟫ ≤ -M' + ⟪u, v⟫ := fun i ↦ by
      rw [inner_neg_left]
      have hi := hHv i
      rw [inner_add_right] at hi
      linarith
    have hres := hexTile_inner_le_of_le_all hdet hα₁ hα₂ hβ₁ hβ₂ hαβ h_neg hh
    rw [inner_neg_left] at hres
    rw [inner_add_right]
    linarith

/-- Hyperplane separation wrapper using non-strict vertex bounds on `H` and open-edge `A₃ -- A₄`
exclusion on `v + H`. -/
theorem disjoint_sum_of_le_lt_sep_A3A4 {k : ℕ} (hk : 2 ≤ k)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH : ∀ i : Fin 6, ⟪u, hexVertex e₁ e₂ α β i⟫ ≤ M)
    (hC : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ, ⟪u, c⟫ ≤ N)
    (hHv_ge : ∀ i : Fin 6, M' ≤ ⟪u, v + hexVertex e₁ e₂ α β i⟫)
    (hHv_eq : ∀ i : Fin 6, ⟪u, v + hexVertex e₁ e₂ α β i⟫ = M' → i = 2 ∨ i = 3)
    (hsep : M + 2 * N ≤ M') :
    Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + v) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)) := by
  have hK_sym : ∀ c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ,
      -c ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := fun _ hc ↦
    (body_half_smul (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0)).neg_mem hc
  refine disjoint_sum_of_le_lt_linear_sep hK_sym ?_ hC ?_ hsep
  · intro h hh
    exact hexTile_inner_le_of_le_all hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hH hh
  · intro h hh
    have h_le : ∀ i : Fin 6,
        (innerSL ℝ (-u)).toLinearMap (hexVertex e₁ e₂ α β i) ≤ -M' + ⟪u, v⟫ := fun i ↦ by
      change ⟪-u, hexVertex e₁ e₂ α β i⟫ ≤ -M' + ⟪u, v⟫
      rw [inner_neg_left]
      have hi := hHv_ge i
      rw [inner_add_right] at hi
      linarith
    have h_eq : ∀ i : Fin 6,
        (innerSL ℝ (-u)).toLinearMap (hexVertex e₁ e₂ α β i) = -M' + ⟪u, v⟫ →
          i = 2 ∨ i = 3 := fun i heq ↦ by
      change ⟪-u, hexVertex e₁ e₂ α β i⟫ = -M' + ⟪u, v⟫ at heq
      rw [inner_neg_left] at heq
      apply hHv_eq i
      rw [inner_add_right]
      linarith
    have hres := hexTile_linear_lt_of_only_A3A4 hdet hα₁ hα₂ hβ₁ hβ₂ hαβ h_le h_eq hh
    change ⟪-u, h⟫ < -M' + ⟪u, v⟫ at hres
    rw [inner_neg_left] at hres
    rw [inner_add_right]
    linarith

end SeparationWrappers

/-! ### Master Section 2 Triple Coloring Reduction -/

section TripleReduction

private lemma regHalfVertex_zero_add_last {k : ℕ} (hk : 2 ≤ k) :
    regHalfVertex k 0 + regHalfVertex k (2 * k - 1) =
      (2 * Real.cos (Real.pi / (2 * k))) • regUnitNormal k ⟨2 * k - 1, by omega⟩ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := Real.pi / (2 * k)
  have harg_v : ((2 * k - 1 : ℕ) : ℝ) * Real.pi / k = 2 * Real.pi - 2 * θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    dsimp [θ]
    field_simp [hk0]
  have harg_n : (2 * (((2 * k - 1 : ℕ) : ℝ)) + 1) * Real.pi / (2 * k) = 2 * Real.pi - θ := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    dsimp [θ]
    field_simp [hk0]
    ring
  ext i
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, regHalfVertex_apply,
      regUnitNormal_apply, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]
    rw [harg_v, harg_n, Real.cos_two_pi_sub, Real.cos_two_pi_sub, Real.cos_two_mul]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, regHalfVertex_apply,
      regUnitNormal_apply, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div,
      Real.sin_zero]
    rw [harg_v, harg_n, Real.sin_two_pi_sub, Real.sin_two_pi_sub, Real.sin_two_mul]
    ring

private lemma inner_convex_combo_lt {u x y : EuclideanSpace ℝ (Fin 2)} {t M : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : ⟪u, x⟫ < M) (hy : ⟪u, y⟫ < M) :
    ⟪u, (1 - t) • x + t • y⟫ < M := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases ht : t = 0
  · subst ht
    simpa using hx
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1 : (1 - t) * ⟪u, x⟫ ≤ (1 - t) * M :=
      mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht1)
    have h2 : t * ⟪u, y⟫ < t * M := mul_lt_mul_of_pos_left hy ht_pos
    linarith

private lemma neg_convex_combo_halfVertex {k a b : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    -((1 - t) • regHalfVertex k a + t • regHalfVertex k b) =
      (1 - t) • regHalfVertex k (a + k) + t • regHalfVertex k (b + k) := by
  rw [regHalfVertex_add_k hk a, regHalfVertex_add_k hk b]
  module

private lemma hexTile_inner_regUnitNormal_lt_of_cases {k : ℕ} (hk : 3 ≤ k)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k - 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let A₁ := (1 - t) • regHalfVertex k a + t • regHalfVertex k b
    let A₂ := regHalfVertex k 0
    let A₃ := regHalfVertex k (2 * k - 1)
    let e₁ := A₁ - A₃
    let e₂ := A₂ + A₃
    let α := hexCoordS e₁ e₂ A₃
    let β := hexCoordT e₁ e₂ A₃
    hexDet e₁ e₂ ≠ 0 → -1 / 2 < α → α < 0 → 0 < β → β < 1 / 2 → 1 / 2 < β - α →
    ∀ m : Fin (2 * k), ((m : ℕ) ≤ k - 3 ∨ (m : ℕ) = 2 * k - 2 ∨ (m : ℕ) = 2 * k - 1) →
      ∀ h ∈ hexTile e₁ e₂ α β, ⟪regUnitNormal k m, h⟫ < Real.cos (Real.pi / (2 * k)) := by
  intro A₁ A₂ A₃ e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ m hm h hh
  have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple rfl rfl ha₃
  have hK_body :=
    body_half_smul (isCenteredSymmetricConvexBody_hull_regular (k := k) (by omega) two_pos 0)
  have hA₁_mem : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
    hK_body.convex (regHalfVertex_mem_half_hull (by omega) a)
      (regHalfVertex_mem_half_hull (by omega) b) (sub_nonneg.mpr ht1) ht0 (by ring)
  have hA₂_mem : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
    regHalfVertex_mem_half_hull (by omega) 0
  have hA₃_mem : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
    regHalfVertex_mem_half_hull (by omega) (2 * k - 1)
  have hVert : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := fun i ↦ by
    rw [hv_eq]
    fin_cases i
    exacts [hA₁_mem, hA₂_mem, hA₃_mem, hK_body.neg_mem hA₁_mem, hK_body.neg_mem hA₂_mem,
      hK_body.neg_mem hA₃_mem]
  have h_le : ∀ i : Fin 6,
      ⟪regUnitNormal k m, hexVertex e₁ e₂ α β i⟫ ≤ Real.cos (Real.pi / (2 * k)) := fun i ↦
    inner_le_of_mem_half_hull_vertices (by omega)
      (fun j ↦ inner_regUnitNormal_regHalfVertex_le (by omega) m (j : ℕ)) _ (hVert i)
  have hlt_v : ∀ p : ℕ, p % (2 * k) ≠ (m : ℕ) → p % (2 * k) ≠ ((m : ℕ) + 1) % (2 * k) →
      ⟪regUnitNormal k m, regHalfVertex k p⟫ < Real.cos (Real.pi / (2 * k)) := fun p hp1 hp2 ↦
    inner_regUnitNormal_regHalfVertex_lt (by omega) m p hp1 hp2
  have hneg_A₂ : -A₂ = regHalfVertex k k := (regHalfVertex_add_k (by omega) 0).symm.trans (by
    simp)
  have hneg_A₃ : -A₃ = regHalfVertex k (k - 1) := by
    have h1 := regHalfVertex_add_k (by omega : 1 ≤ k) (k - 1)
    rw [show k - 1 + k = 2 * k - 1 by omega] at h1
    change -regHalfVertex k (2 * k - 1) = regHalfVertex k (k - 1)
    rw [h1, neg_neg]
  rcases hm with hm_lo | hm_pen | hm_last
  · have hm1 : ((m : ℕ) + 1) % (2 * k) = (m : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
    refine hexTile_linear_lt_of_only_A1A2 hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (f := (innerSL ℝ (regUnitNormal k m)).toLinearMap) h_le (fun i heq ↦ ?_) hh
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have hlt := hlt_v (2 * k - 1)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := inner_convex_combo_lt ht0 ht1
        (hlt_v (a + k) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
        (hlt_v (b + k) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
      rw [← neg_convex_combo_halfVertex (by omega) t] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := hlt_v k
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [← hneg_A₂] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := hlt_v (k - 1)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [← hneg_A₃] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
  · have hm1 : ((m : ℕ) + 1) % (2 * k) = 2 * k - 1 := by
      rw [hm_pen, show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    refine hexTile_linear_lt_of_only_A3A4 hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (f := (innerSL ℝ (regUnitNormal k m)).toLinearMap) h_le (fun i heq ↦ ?_) hh
    fin_cases i
    · exfalso
      have hlt := inner_convex_combo_lt ht0 ht1
        (hlt_v a (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
        (hlt_v b (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := hlt_v 0 (by simp; omega) (by simp [hm1]; omega)
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have hlt := hlt_v k
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [← hneg_A₂] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := hlt_v (k - 1)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [← hneg_A₃] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
  · have hm1 : ((m : ℕ) + 1) % (2 * k) = 0 := by
      rw [hm_last, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
    refine hexTile_linear_lt_of_only_A2A3 hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
      (f := (innerSL ℝ (regUnitNormal k m)).toLinearMap) h_le (fun i heq ↦ ?_) hh
    fin_cases i
    · exfalso
      have hlt := inner_convex_combo_lt ht0 ht1
        (hlt_v a (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
        (hlt_v b (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have hlt := inner_convex_combo_lt ht0 ht1
        (hlt_v (a + k) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
        (hlt_v (b + k) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega))
      rw [← neg_convex_combo_halfVertex (by omega) t] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := hlt_v k
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [← hneg_A₂] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq
    · exfalso
      have hlt := hlt_v (k - 1)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega), hm1]; omega)
      rw [← hneg_A₃] at hlt
      rw [hv_eq] at heq
      exact hlt.ne heq

/-- **Master Section 2 coloring reduction**: for a regular `2 * k`-gon (`3 ≤ k`) and any inscribed
centrally symmetric hexagon `H` generated by
`A₁ = (1 - t) • regHalfVertex k a + t • regHalfVertex k b` (`1 ≤ a ≤ b ≤ k - 2`, `0 ≤ t ≤ 1`),
`A₂ = regHalfVertex k 0`, and `A₃ = regHalfVertex k (2 * k - 1)`, inscribedness in
`(1 / 2 : ℝ) • C`, opposite-half-plane interior exclusion, and `2 • e₂` translate disjointness hold
automatically, reducing existence of a regular proper `6`-coloring to the hexagon parameter bounds,
sublattice determinant bounds, and disjointness of `H + (1 / 2 : ℝ) • C` from its translates by
`3 • e₁`, `3 • e₁ + 2 • e₂`, and `3 • e₁ - 2 • e₂`. -/
theorem exists_regularColoring_six_of_triple {k : ℕ} (hk : 3 ≤ k)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ k - 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let A₁ := (1 - t) • regHalfVertex k a + t • regHalfVertex k b
    let A₂ := regHalfVertex k 0
    let A₃ := regHalfVertex k (2 * k - 1)
    let e₁ := A₁ - A₃
    let e₂ := A₂ + A₃
    let α := hexCoordS e₁ e₂ A₃
    let β := hexCoordT e₁ e₂ A₃
    (hdet : hexDet e₁ e₂ ≠ 0) →
    (hα₁ : -1 / 2 < α) → (hα₂ : α < 0) → (hβ₁ : 0 < β) → (hβ₂ : β < 1 / 2) →
    (hαβ : 1 / 2 < β - α) →
    (hLat₁ : 16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2) →
    (hLat₂ : 16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2) →
    (h10 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + (3 : ℝ) • e₁) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ))) →
    (h11 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + ((3 : ℝ) • e₁ + (2 : ℝ) • e₂)) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ))) →
    (h1m1 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + ((3 : ℝ) • e₁ - (2 : ℝ) • e₂)) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ))) →
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (by omega) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular (by omega) two_pos 0) → Fin 6) := by
  intro A₁ A₂ A₃ e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hLat₁ hLat₂ h10 h11 h1m1
  have ha₃ : A₃ = α • e₁ + β • e₂ := (hexCoordS_smul_add_hexCoordT_smul hdet A₃).symm
  have hv_eq : hexVertex e₁ e₂ α β = ![A₁, A₂, A₃, -A₁, -A₂, -A₃] :=
    hexVertex_of_triple rfl rfl ha₃
  have hK_body :=
    body_half_smul (isCenteredSymmetricConvexBody_hull_regular (k := k) (by omega) two_pos 0)
  have hA₁_mem : A₁ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
    hK_body.convex (regHalfVertex_mem_half_hull (by omega) a)
      (regHalfVertex_mem_half_hull (by omega) b) (sub_nonneg.mpr ht1) ht0 (by ring)
  have hA₂_mem : A₂ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
    regHalfVertex_mem_half_hull (by omega) 0
  have hA₃_mem : A₃ ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
    regHalfVertex_mem_half_hull (by omega) (2 * k - 1)
  have hVert : ∀ i : Fin 6,
      hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := fun i ↦ by
    rw [hv_eq]
    fin_cases i
    exacts [hA₁_mem, hA₂_mem, hA₃_mem, hK_body.neg_mem hA₁_mem, hK_body.neg_mem hA₂_mem,
      hK_body.neg_mem hA₃_mem]
  have hm_lt : ∀ m : Fin (2 * k),
      ((m : ℕ) ≤ k - 3 ∨ (m : ℕ) = 2 * k - 2 ∨ (m : ℕ) = 2 * k - 1) →
        ∀ h ∈ hexTile e₁ e₂ α β,
          ⟪regUnitNormal k m, h⟫ < Real.cos (Real.pi / (2 * k)) :=
    hexTile_inner_regUnitNormal_lt_of_cases hk ha hab hb ht0 ht1 hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
  have hOpp : ∀ j : Fin (2 * k),
      (∀ h ∈ hexTile e₁ e₂ α β, ⟪regUnitNormal k j, h⟫ < Real.cos (Real.pi / (2 * k))) ∨
        (∀ h ∈ hexTile e₁ e₂ α β,
          ⟪regUnitNormal k ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩, h⟫ <
            Real.cos (Real.pi / (2 * k))) := fun j ↦ by
    let j' : Fin (2 * k) := ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hj_lt : (j : ℕ) < 2 * k := j.isLt
    have hj'_val : (j' : ℕ) = if (j : ℕ) < k then (j : ℕ) + k else (j : ℕ) - k := by
      dsimp [j']
      split_ifs with hj
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rcases (show (j : ℕ) ≤ k - 3 ∨ (j : ℕ) = k - 2 ∨ (j : ℕ) = k - 1 ∨
        (k ≤ (j : ℕ) ∧ (j : ℕ) ≤ 2 * k - 3) ∨ (j : ℕ) = 2 * k - 2 ∨ (j : ℕ) = 2 * k - 1
        from by omega) with hj | hj | hj | hj | hj | hj
    · exact Or.inl (hm_lt j (Or.inl hj))
    · exact Or.inr (hm_lt j' (Or.inr (Or.inl (by rw [hj'_val]; split_ifs <;> omega))))
    · exact Or.inr (hm_lt j' (Or.inr (Or.inr (by rw [hj'_val]; split_ifs <;> omega))))
    · exact Or.inr (hm_lt j' (Or.inl (by rw [hj'_val]; split_ifs <;> omega)))
    · exact Or.inl (hm_lt j (Or.inr (Or.inl hj)))
    · exact Or.inl (hm_lt j (Or.inr (Or.inr hj)))
  have h01 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + (2 : ℝ) • e₂) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)) := by
    let j₀ : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
    let u : EuclideanSpace ℝ (Fin 2) := regUnitNormal k j₀
    let c : ℝ := Real.cos (Real.pi / (2 * k))
    have hH_lt : ∀ h ∈ hexTile e₁ e₂ α β, ⟪u, h⟫ < c := hm_lt j₀ (Or.inr (Or.inr rfl))
    have hC_le : ∀ x ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ, ⟪u, x⟫ ≤ c :=
      inner_le_of_mem_half_hull_vertices (by omega)
        (fun j ↦ inner_regUnitNormal_regHalfVertex_le (by omega) j₀ (j : ℕ))
    have he₂_eq : e₂ = (2 * c) • u := regHalfVertex_zero_add_last (by omega)
    have h2e₂_eq : (2 : ℝ) • e₂ = (4 * c) • u := by
      rw [he₂_eq, smul_smul]
      ring_nf
    have hu_self : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_regUnitNormal, one_pow]
    have hH_sub_K : hexTile e₁ e₂ α β ⊆ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
      (hexTile_subset_convexHull hdet hα₁ hα₂ hβ₁ hβ₂ hαβ).trans
        (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hVert i) hK_body.convex)
    have hHv : ∀ h ∈ hexTile e₁ e₂ α β, 3 * c ≤ ⟪u, (2 : ℝ) • e₂ + h⟫ := fun h hh ↦ by
      have hneg : -h ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ :=
        hK_body.neg_mem (hH_sub_K hh)
      have hle_neg := hC_le (-h) hneg
      rw [inner_neg_right] at hle_neg
      rw [inner_add_right, h2e₂_eq, real_inner_smul_right, hu_self, mul_one]
      linarith
    exact disjoint_sum_of_lt_le_linear_sep (fun _ hc ↦ hK_body.neg_mem hc) hH_lt hC_le hHv
      (by linarith)
  exact exists_regularColoring_six_of_small_lattice (by omega) e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂
    hαβ hVert hOpp hLat₁ hLat₂ h01 h10 h11 h1m1

end TripleReduction

end Papers.arxiv_2301_13695
