module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ConjSkewGain.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Distance Compatibility and Distance Matrices for Conjugate Skew Gain Graphs

This module formalizes Section 2 and Theorems 3.1--3.2 of Shahul Hameed K, Ramakrishnan K O, and
Biju K, *Distance Matrices for Conjugate Skew Gain Graphs* (`arXiv:2307.05718v1`), on canonical
Mathlib simple graphs, shortest-path walks, and lexicographically ordered complex numbers:

1. **Argument-wise, modulus-wise, and full distance compatibility** (`Section 2`):
   - `Papers.arxiv_2307_05718.IsShortestPath`: predicate `p.IsPath ∧ p.length = G.dist u v`
     (guarded by `G.Reachable u v` in connected settings).
   - `Papers.arxiv_2307_05718.AreArgDistCompat`,
     `Papers.arxiv_2307_05718.IsArgDistCompat`: two vertices `u, v` are argument-wise distance
     compatible when every two shortest paths `p, q : G.Walk u v` satisfy
     `∃ k : ℤ, (walkGain φ p).arg - (walkGain φ q).arg = 2 * Real.pi * k` (equivalently
     `(walkGain φ p / walkGain φ q).arg = 0`, or
     `walkGain (conjSkewUnit φ) p = walkGain (conjSkewUnit φ) q` under `G.IsConjSkewGain φ`).
   - `Papers.arxiv_2307_05718.AreModDistCompat`,
     `Papers.arxiv_2307_05718.IsModDistCompat`: equality of moduli
     `‖walkGain φ p‖ = ‖walkGain φ q‖` (equivalently `‖walkGain φ p / walkGain φ q‖ = 1`)
     across all shortest paths `p, q : G.Walk u v`.
   - `Papers.arxiv_2307_05718.AreDistCompat`, `Papers.arxiv_2307_05718.IsDistCompat`:
     simultaneous argument-wise and modulus-wise distance compatibility, equivalent to equality of
     walk gains `walkGain φ p = walkGain φ q` across all shortest `u`-`v` paths.
2. **Lexicographic extrema and complex distance matrices** (`Section 2`):
   - `Papers.arxiv_2307_05718.complexToLex`,
     `Papers.arxiv_2307_05718.complexToLexEquiv`,
     `Papers.arxiv_2307_05718.complexLexLe`: canonical identification of `ℂ` with `ℝ ×ₗ ℝ`
     (`a + b i` with `toLex (a, b)`) and lexicographic comparison on `ℂ`.
   - `Papers.arxiv_2307_05718.maxShortestWalkGain`,
     `Papers.arxiv_2307_05718.minShortestWalkGain`: the finite lexicographic maximum
     `φ^{max}_{(u,v)}` and minimum `φ^{min}_{(u,v)}` of `{walkGain φ p | p shortest}` when
     `G.Reachable u v` (equal to `1` when `u = v`, and agreeing with common `walkGain φ p` under
     `AreDistCompat G φ u v`).
   - `Papers.arxiv_2307_05718.csgMaxDistMatrix` (`D^{max}(G^φ)`),
     `Papers.arxiv_2307_05718.csgMinDistMatrix` (`D^{min}(G^φ)`), and
     `Papers.arxiv_2307_05718.csgDistMatrix` (`D(G^φ)`), proving `D^{max} = D^{min}` iff
     `IsDistCompat G φ` when `G.Connected`.
3. **Balanced csgs and bipartite characterization** (`Theorems 3.1 and 3.2`, Figures 1--2):
   - **Theorem 3.1 (`IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced`)**: every balanced csg
     is argument-wise distance compatible (proved without connectedness or finiteness via
     `isConjSkewBalanced_iff_forall_closed_walk` applied to `p.append q.reverse`).
   - **Figure 1 (`diamondGraph`, `witnessArgCompatNotBalanced`)**: explicit 4-vertex csg (a `K₄`
     minus one edge, i.e., `C₄` plus diagonal `v₁v₃`) that is argument-wise distance compatible
     yet unbalanced.
   - **Figure 2 (`witnessBalancedArgNotModCompat`)**: explicit 4-cycle csg with gains
     `e^{iθ}, 2e^{-iθ}, 3e^{-iθ}, 4e^{iθ}` that is balanced and argument-wise distance compatible
     yet not modulus-wise distance compatible.
   - **Theorem 3.2 (`IsConjSkewGain.isConjSkewBalanced_iff_isArgDistCompat_of_isBipartite`)**:
     a bipartite csg is balanced if and only if it is argument-wise distance compatible
     (generalizing the paper's connected case via a shortest-length counterexample cycle of even
     length `2k`).

## Main declarations

* `Papers.arxiv_2307_05718.IsShortestPath`, `Papers.arxiv_2307_05718.isShortestPath_def`,
  `Papers.arxiv_2307_05718.isShortestPath_iff`
* `Papers.arxiv_2307_05718.AreArgDistCompat`, `Papers.arxiv_2307_05718.IsArgDistCompat`,
  `Papers.arxiv_2307_05718.AreModDistCompat`, `Papers.arxiv_2307_05718.IsModDistCompat`,
  `Papers.arxiv_2307_05718.AreDistCompat`, `Papers.arxiv_2307_05718.IsDistCompat`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.areArgDistCompat_iff_arg_div_eq_zero`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.areModDistCompat_iff_norm_div_eq_one`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.areDistCompat_iff_walkGain_eq`
* `Papers.arxiv_2307_05718.complexToLex`, `Papers.arxiv_2307_05718.complexLexLe`,
  `Papers.arxiv_2307_05718.maxShortestWalkGain`,
  `Papers.arxiv_2307_05718.minShortestWalkGain`,
  `Papers.arxiv_2307_05718.csgMaxDistMatrix`,
  `Papers.arxiv_2307_05718.csgMinDistMatrix`,
  `Papers.arxiv_2307_05718.csgDistMatrix`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_iff`
* `Papers.arxiv_2307_05718.IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced` (Theorem 3.1)
* `Papers.arxiv_2307_05718.IsConjSkewGain.isConjSkewBalanced_iff_isArgDistCompat_of_isBipartite`
  (Theorem 3.2)
* `Papers.arxiv_2307_05718.diamondGraph`,
  `Papers.arxiv_2307_05718.witnessArgCompatNotBalanced` (Figure 1),
  `Papers.arxiv_2307_05718.witnessBalancedArgNotModCompat` (Figure 2)

## Source correspondence

* `arXiv:2307.05718v1`, Section 2, Definition 2.1 & equations `(Q1), (Q2), (D1), (D2), (M1), (M2)`:
  `AreArgDistCompat`, `AreModDistCompat`, `AreDistCompat`, `IsArgDistCompat`, `IsModDistCompat`,
  `IsDistCompat`, `maxShortestWalkGain`, `minShortestWalkGain`, `csgMaxDistMatrix`,
  `csgMinDistMatrix`, `csgDistMatrix`,
  `IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix`.
* `arXiv:2307.05718v1`, Section 3, Theorem 3.1 (`main.tex:164`):
  `IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced`.
* `arXiv:2307.05718v1`, Section 3, Figure 1 (4-vertex diamond, `main.tex:173–191`):
  `witnessArgCompatNotBalanced`.
* `arXiv:2307.05718v1`, Section 3, Figure 2 (weighted 4-cycle, `main.tex:192–211`):
  `witnessBalancedArgNotModCompat`.
* `arXiv:2307.05718v1`, Section 3, Theorem 3.2 (bipartite characterization):
  `IsConjSkewGain.isConjSkewBalanced_iff_isArgDistCompat_of_isBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05718

open SimpleGraph

/-! ### Shortest Paths and Distance Compatibility -/

section Compatibility

variable {V : Type*}

/-- A walk `p : G.Walk u v` is a *shortest path* if it is a path and its length equals
`G.dist u v`. -/
@[expose] def IsShortestPath (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.length = G.dist u v

/-- Definitional unfolding of `IsShortestPath`. -/
theorem isShortestPath_def (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    IsShortestPath G p = (p.IsPath ∧ p.length = G.dist u v) :=
  rfl

/-- Characterization of `IsShortestPath`. -/
@[simp, grind =]
theorem isShortestPath_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v} :
    IsShortestPath G p ↔ p.IsPath ∧ p.length = G.dist u v :=
  Iff.rfl

/-- Two vertices `u, v` are *argument-wise distance compatible* for `(G, φ)` if for any two
shortest paths `p, q : G.Walk u v`, `(walkGain φ p).arg - (walkGain φ q).arg` is an integer
multiple of `2 * Real.pi`. -/
@[expose] def AreArgDistCompat (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : Prop :=
  ∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
    ∃ k : ℤ, (walkGain φ p).arg - (walkGain φ q).arg = 2 * Real.pi * k

/-- Definitional unfolding of `AreArgDistCompat`. -/
theorem areArgDistCompat_def (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    AreArgDistCompat G φ u v =
      (∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
        ∃ k : ℤ, (walkGain φ p).arg - (walkGain φ q).arg = 2 * Real.pi * k) :=
  rfl

/-- A conjugate skew gain graph `(G, φ)` is *argument-wise distance compatible* if every pair of
distinct vertices is argument-wise distance compatible (equivalently every pair of vertices, as
`u = v` has unique shortest path `Walk.nil`). -/
@[expose] def IsArgDistCompat (G : SimpleGraph V) (φ : G.Dart → ℂ) : Prop :=
  ∀ u v : V, u ≠ v → AreArgDistCompat G φ u v

/-- Definitional unfolding of `IsArgDistCompat`. -/
theorem isArgDistCompat_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    IsArgDistCompat G φ = (∀ u v : V, u ≠ v → AreArgDistCompat G φ u v) :=
  rfl

/-- Two vertices `u, v` are *modulus-wise distance compatible* for `(G, φ)` if for any two
shortest paths `p, q : G.Walk u v`, `‖walkGain φ p‖ = ‖walkGain φ q‖`. -/
@[expose] def AreModDistCompat (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : Prop :=
  ∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
    ‖walkGain φ p‖ = ‖walkGain φ q‖

/-- Definitional unfolding of `AreModDistCompat`. -/
theorem areModDistCompat_def (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    AreModDistCompat G φ u v =
      (∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
        ‖walkGain φ p‖ = ‖walkGain φ q‖) :=
  rfl

/-- A conjugate skew gain graph `(G, φ)` is *modulus-wise distance compatible* if every pair of
distinct vertices is modulus-wise distance compatible. -/
@[expose] def IsModDistCompat (G : SimpleGraph V) (φ : G.Dart → ℂ) : Prop :=
  ∀ u v : V, u ≠ v → AreModDistCompat G φ u v

/-- Definitional unfolding of `IsModDistCompat`. -/
theorem isModDistCompat_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    IsModDistCompat G φ = (∀ u v : V, u ≠ v → AreModDistCompat G φ u v) :=
  rfl

/-- Two vertices `u, v` are *distance compatible* for `(G, φ)` if they are both argument-wise and
modulus-wise distance compatible. -/
@[expose] def AreDistCompat (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : Prop :=
  AreArgDistCompat G φ u v ∧ AreModDistCompat G φ u v

/-- Definitional unfolding of `AreDistCompat`. -/
theorem areDistCompat_def (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    AreDistCompat G φ u v = (AreArgDistCompat G φ u v ∧ AreModDistCompat G φ u v) :=
  rfl

/-- A conjugate skew gain graph `(G, φ)` is *distance compatible* if every pair of distinct
vertices is distance compatible. -/
@[expose] def IsDistCompat (G : SimpleGraph V) (φ : G.Dart → ℂ) : Prop :=
  ∀ u v : V, u ≠ v → AreDistCompat G φ u v

/-- Definitional unfolding of `IsDistCompat`. -/
theorem isDistCompat_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    IsDistCompat G φ = (∀ u v : V, u ≠ v → AreDistCompat G φ u v) :=
  rfl

/-- `IsDistCompat G φ` holds if and only if `G` is both argument-wise and modulus-wise distance
compatible. -/
theorem isDistCompat_iff (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    IsDistCompat G φ ↔ IsArgDistCompat G φ ∧ IsModDistCompat G φ :=
  ⟨fun h ↦ ⟨fun u v hne ↦ (h u v hne).1, fun u v hne ↦ (h u v hne).2⟩,
   fun ⟨h1, h2⟩ u v hne ↦ ⟨h1 u v hne, h2 u v hne⟩⟩

/-- Reflexive pairs `u, u` are always argument-wise, modulus-wise, and fully distance compatible
since every shortest walk from `u` to `u` is `Walk.nil`. -/
@[simp]
theorem areArgDistCompat_self (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    AreArgDistCompat G φ u u := by
  intro p q hp hq
  have hp0 : p.length = 0 := by simpa using hp.2
  have hq0 : q.length = 0 := by simpa using hq.2
  obtain rfl : p = q := Walk.eq_of_length_le_one (by omega) (by omega)
  exact ⟨0, by simp⟩

@[simp]
theorem areModDistCompat_self (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    AreModDistCompat G φ u u := by
  intro p q hp hq
  have hp0 : p.length = 0 := by simpa using hp.2
  have hq0 : q.length = 0 := by simpa using hq.2
  obtain rfl : p = q := Walk.eq_of_length_le_one (by omega) (by omega)
  rfl

@[simp]
theorem areDistCompat_self (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    AreDistCompat G φ u u :=
  ⟨areArgDistCompat_self G φ u, areModDistCompat_self G φ u⟩

/-- `IsArgDistCompat` lifts unconditionally to all pairs `u, v`. -/
theorem IsArgDistCompat.areArgDistCompat {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (h : IsArgDistCompat G φ) (u v : V) : AreArgDistCompat G φ u v := by
  by_cases huv : u = v
  · subst huv; exact areArgDistCompat_self G φ u
  · exact h u v huv

/-- `IsModDistCompat` lifts unconditionally to all pairs `u, v`. -/
theorem IsModDistCompat.areModDistCompat {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (h : IsModDistCompat G φ) (u v : V) : AreModDistCompat G φ u v := by
  by_cases huv : u = v
  · subst huv; exact areModDistCompat_self G φ u
  · exact h u v huv

/-- `IsDistCompat` lifts unconditionally to all pairs `u, v`. -/
theorem IsDistCompat.areDistCompat {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (h : IsDistCompat G φ) (u v : V) : AreDistCompat G φ u v :=
  ⟨(isDistCompat_iff G φ).mp h |>.1.areArgDistCompat u v,
   (isDistCompat_iff G φ).mp h |>.2.areModDistCompat u v⟩

/-- Argument-wise distance compatibility is symmetric in `(u, v)` under a conjugate skew gain. -/
theorem IsConjSkewGain.areArgDistCompat_symm {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} (h : AreArgDistCompat G φ u v) :
    AreArgDistCompat G φ v u := by
  intro p q hp hq
  have hpr : IsShortestPath G p.reverse :=
    ⟨hp.1.reverse, by rw [Walk.length_reverse, hp.2, G.dist_comm]⟩
  have hqr : IsShortestPath G q.reverse :=
    ⟨hq.1.reverse, by rw [Walk.length_reverse, hq.2, G.dist_comm]⟩
  obtain ⟨k, hk⟩ := h p.reverse q.reverse hpr hqr
  have hangle : ((walkGain φ p).arg : Real.Angle) = ((walkGain φ q).arg : Real.Angle) := by
    have hrev_angle :
        ((walkGain φ p.reverse).arg : Real.Angle) =
          ((walkGain φ q.reverse).arg : Real.Angle) := by
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨k, hk⟩
    have hpc : ((walkGain φ p.reverse).arg : Real.Angle) = -((walkGain φ p).arg : Real.Angle) := by
      rw [hφ.walkGain_reverse p, Complex.star_def, Complex.arg_conj_coe_angle]
    have hqc : ((walkGain φ q.reverse).arg : Real.Angle) = -((walkGain φ q).arg : Real.Angle) := by
      rw [hφ.walkGain_reverse q, Complex.star_def, Complex.arg_conj_coe_angle]
    rw [hpc, hqc, neg_inj] at hrev_angle
    exact hrev_angle
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle

/-- Modulus-wise distance compatibility is symmetric in `(u, v)` under a conjugate skew gain. -/
theorem IsConjSkewGain.areModDistCompat_symm {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} (h : AreModDistCompat G φ u v) :
    AreModDistCompat G φ v u := by
  intro p q hp hq
  have hpr : IsShortestPath G p.reverse :=
    ⟨hp.1.reverse, by rw [Walk.length_reverse, hp.2, G.dist_comm]⟩
  have hqr : IsShortestPath G q.reverse :=
    ⟨hq.1.reverse, by rw [Walk.length_reverse, hq.2, G.dist_comm]⟩
  have hmod := h p.reverse q.reverse hpr hqr
  rwa [hφ.walkGain_reverse p, hφ.walkGain_reverse q, norm_star, norm_star] at hmod

/-- Distance compatibility is symmetric in `(u, v)` under a conjugate skew gain. -/
theorem IsConjSkewGain.areDistCompat_symm {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} (h : AreDistCompat G φ u v) :
    AreDistCompat G φ v u :=
  ⟨IsConjSkewGain.areArgDistCompat_symm hφ h.1, IsConjSkewGain.areModDistCompat_symm hφ h.2⟩

/-- For a conjugate skew gain, two vertices `u, v` are argument-wise distance compatible iff
`walkGain (conjSkewUnit φ) p = walkGain (conjSkewUnit φ) q` for all shortest paths `p, q`. -/
theorem IsConjSkewGain.areArgDistCompat_iff_unit_eq {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} :
    AreArgDistCompat G φ u v ↔
      ∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
        walkGain (conjSkewUnit φ) p = walkGain (conjSkewUnit φ) q := by
  refine ⟨fun h p q hp hq ↦ ?_, fun h p q hp hq ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h p q hp hq
    have hexp :
        Complex.exp (((walkGain φ p).arg : ℂ) * Complex.I) =
          Complex.exp (((walkGain φ q).arg : ℂ) * Complex.I) := by
      have hk' : ((walkGain φ p).arg : ℂ) * Complex.I =
          ((walkGain φ q).arg : ℂ) * Complex.I +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hkC : ((walkGain φ p).arg : ℂ) - ((walkGain φ q).arg : ℂ) =
            2 * (Real.pi : ℂ) * (k : ℂ) := by
          exact_mod_cast hk
        linear_combination Complex.I * hkC
      rw [hk', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hφ.walkGain_conjSkewUnit p, hφ.walkGain_conjSkewUnit q]
    have hnp : (‖walkGain φ p‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos p).ne'
    have hnq : (‖walkGain φ q‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos q).ne'
    calc
      walkGain φ p / (‖walkGain φ p‖ : ℂ)
          = Complex.exp (((walkGain φ p).arg : ℂ) * Complex.I) :=
            (div_eq_iff hnp).mpr (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])
      _ = Complex.exp (((walkGain φ q).arg : ℂ) * Complex.I) := hexp
      _ = walkGain φ q / (‖walkGain φ q‖ : ℂ) :=
            ((div_eq_iff hnq).mpr (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])).symm
  · have hu := h p q hp hq
    rw [hφ.walkGain_conjSkewUnit p, hφ.walkGain_conjSkewUnit q] at hu
    have harg_p : (walkGain φ p / (‖walkGain φ p‖ : ℂ)).arg = (walkGain φ p).arg := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv,
        Complex.arg_mul_real (inv_pos.mpr (hφ.norm_walkGain_pos p)) (walkGain φ p)]
    have harg_q : (walkGain φ q / (‖walkGain φ q‖ : ℂ)).arg = (walkGain φ q).arg := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv,
        Complex.arg_mul_real (inv_pos.mpr (hφ.norm_walkGain_pos q)) (walkGain φ q)]
    rw [← harg_p, ← harg_q, hu, sub_self]
    exact ⟨0, by simp⟩

/-- Under a conjugate skew gain, two vertices `u, v` are argument-wise distance compatible iff
`(walkGain φ p / walkGain φ q).arg = 0` for all shortest paths `p, q : G.Walk u v`. -/
theorem IsConjSkewGain.areArgDistCompat_iff_arg_div_eq_zero {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} :
    AreArgDistCompat G φ u v ↔
      ∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
        (walkGain φ p / walkGain φ q).arg = 0 := by
  rw [IsConjSkewGain.areArgDistCompat_iff_unit_eq hφ]
  refine forall₄_congr fun p q _ _ ↦ ?_
  have hq0 : walkGain φ q ≠ 0 := hφ.walkGain_ne_zero q
  have hnp : (‖walkGain φ p‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos p).ne'
  have hnorm :
      (‖walkGain φ p / walkGain φ q‖ : ℂ) = (‖walkGain φ p‖ : ℂ) / (‖walkGain φ q‖ : ℂ) := by
    rw [norm_div, Complex.ofReal_div]
  rw [hφ.walkGain_conjSkewUnit p, hφ.walkGain_conjSkewUnit q]
  constructor
  · intro heq
    have hdiv : walkGain φ p / walkGain φ q = (‖walkGain φ p / walkGain φ q‖ : ℂ) := by
      rw [hnorm]
      calc
        walkGain φ p / walkGain φ q
          = (walkGain φ p / (‖walkGain φ p‖ : ℂ)) * ((‖walkGain φ p‖ : ℂ) / walkGain φ q) := by
              field_simp [hnp]
        _ = (walkGain φ q / (‖walkGain φ q‖ : ℂ)) * ((‖walkGain φ p‖ : ℂ) / walkGain φ q) := by
              rw [heq]
        _ = (‖walkGain φ p‖ : ℂ) / (‖walkGain φ q‖ : ℂ) := by field_simp [hq0]
    rw [hdiv, Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
  · intro harg
    have heq_norm : walkGain φ p / walkGain φ q = (‖walkGain φ p / walkGain φ q‖ : ℂ) := by
      calc
        walkGain φ p / walkGain φ q
          = (‖walkGain φ p / walkGain φ q‖ : ℂ) *
              Complex.exp (((walkGain φ p / walkGain φ q).arg : ℂ) * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I _).symm
        _ = (‖walkGain φ p / walkGain φ q‖ : ℂ) := by simp [harg]
    rw [hnorm] at heq_norm
    calc
      walkGain φ p / (‖walkGain φ p‖ : ℂ)
        = (walkGain φ p / walkGain φ q) * (walkGain φ q / (‖walkGain φ p‖ : ℂ)) := by
            field_simp [hq0]
      _ = ((‖walkGain φ p‖ : ℂ) / (‖walkGain φ q‖ : ℂ)) *
            (walkGain φ q / (‖walkGain φ p‖ : ℂ)) := by
            rw [heq_norm]
      _ = walkGain φ q / (‖walkGain φ q‖ : ℂ) := by field_simp [hnp]

/-- Under a conjugate skew gain, two vertices `u, v` are modulus-wise distance compatible iff
`‖walkGain φ p / walkGain φ q‖ = 1` for all shortest paths `p, q : G.Walk u v`. -/
theorem IsConjSkewGain.areModDistCompat_iff_norm_div_eq_one {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} :
    AreModDistCompat G φ u v ↔
      ∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
        ‖walkGain φ p / walkGain φ q‖ = 1 := by
  refine forall₄_congr fun p q _ _ ↦ ?_
  rw [norm_div, div_eq_one_iff_eq (hφ.norm_walkGain_pos q).ne']

/-- Under a conjugate skew gain, `AreDistCompat G φ u v` holds if and only if all shortest paths
from `u` to `v` have the same walk gain `walkGain φ p = walkGain φ q`. -/
theorem IsConjSkewGain.areDistCompat_iff_walkGain_eq {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} :
    AreDistCompat G φ u v ↔
      ∀ p q : G.Walk u v, IsShortestPath G p → IsShortestPath G q →
        walkGain φ p = walkGain φ q := by
  refine ⟨fun ⟨harg, hmod⟩ p q hp hq ↦ ?_, fun heq ↦ ?_⟩
  · have hunit := IsConjSkewGain.areArgDistCompat_iff_unit_eq hφ |>.mp harg p q hp hq
    rw [hφ.walkGain_conjSkewUnit p, hφ.walkGain_conjSkewUnit q, hmod p q hp hq] at hunit
    exact div_left_inj₀ (Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos q).ne') |>.mp hunit
  · refine ⟨(IsConjSkewGain.areArgDistCompat_iff_unit_eq hφ).mpr fun p q hp hq ↦ ?_,
      fun p q hp hq ↦ ?_⟩
    · rw [hφ.walkGain_conjSkewUnit p, hφ.walkGain_conjSkewUnit q, heq p q hp hq]
    · rw [heq p q hp hq]

/-- Under a conjugate skew gain, `IsDistCompat G φ` holds if and only if for every `u, v : V`, all
shortest paths from `u` to `v` have equal walk gain. -/
theorem IsConjSkewGain.isDistCompat_iff_walkGain_eq {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) :
    IsDistCompat G φ ↔
      ∀ (u v : V) (p q : G.Walk u v), IsShortestPath G p → IsShortestPath G q →
        walkGain φ p = walkGain φ q := by
  refine ⟨fun h u v p q hp hq ↦
      (IsConjSkewGain.areDistCompat_iff_walkGain_eq hφ).mp (h.areDistCompat u v) p q hp hq,
    fun h u v _ ↦ (IsConjSkewGain.areDistCompat_iff_walkGain_eq hφ).mpr (h u v)⟩

end Compatibility

/-! ### Lexicographic Order on `ℂ` and Distance Matrices -/

section DistanceMatrices

/-- Order-embedding of `ℂ` into `ℝ ×ₗ ℝ` identifying `a + b i` with `toLex (a, b)`. -/
@[expose] def complexToLex (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

/-- Definitional unfolding of `SimpleGraph.complexToLex`. -/
theorem complexToLex_def (z : ℂ) : complexToLex z = toLex (z.re, z.im) :=
  rfl

/-- `SimpleGraph.complexToLex` is bijective, forming an equivalence `ℂ ≃ ℝ ×ₗ ℝ`. -/
@[expose] def complexToLexEquiv : ℂ ≃ ℝ ×ₗ ℝ where
  toFun z := toLex (z.re, z.im)
  invFun p := ⟨(ofLex p).1, (ofLex p).2⟩
  left_inv z := Complex.ext rfl rfl
  right_inv p := by rfl

/-- Evaluation of `complexToLexEquiv`. -/
@[simp]
theorem complexToLexEquiv_apply (z : ℂ) : complexToLexEquiv z = toLex (z.re, z.im) :=
  rfl

/-- Inverse evaluation of `complexToLexEquiv`. -/
@[simp]
theorem complexToLexEquiv_symm_apply (p : ℝ ×ₗ ℝ) :
    complexToLexEquiv.symm p = ⟨(ofLex p).1, (ofLex p).2⟩ :=
  rfl

/-- Lexicographic comparison `z ≤ₗ w` on `ℂ`: `z.re < w.re ∨ z.re = w.re ∧ z.im ≤ w.im`. -/
@[expose] def complexLexLe (z w : ℂ) : Prop :=
  z.re < w.re ∨ z.re = w.re ∧ z.im ≤ w.im

/-- `complexLexLe z w` agrees with the canonical lexicographic order on `ℝ ×ₗ ℝ` under
`complexToLexEquiv`. -/
theorem complexLexLe_iff_toLex (z w : ℂ) :
    complexLexLe z w ↔ complexToLexEquiv z ≤ complexToLexEquiv w := by
  simp [complexToLexEquiv, Prod.Lex.toLex_le_toLex, complexLexLe]

/-- Antisymmetry of `complexLexLe`. -/
theorem complexLexLe_antisymm {z w : ℂ} (hzw : complexLexLe z w) (hwz : complexLexLe w z) :
    z = w := by
  rw [complexLexLe_iff_toLex] at hzw hwz
  exact complexToLexEquiv.injective (le_antisymm hzw hwz)

/-- Transitivity of `complexLexLe`. -/
theorem complexLexLe_trans {a b c : ℂ} (hab : complexLexLe a b) (hbc : complexLexLe b c) :
    complexLexLe a c := by
  rw [complexLexLe_iff_toLex] at hab hbc ⊢
  exact hab.trans hbc

/-- Finite nonempty image of `walkGain φ` over all shortest walks from `u` to `v` (in a finite
graph with `G.Reachable u v`). -/
@[expose] noncomputable def shortestWalkGains {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : Finset ℂ := by
  classical
  exact (G.finsetWalkLength (G.dist u v) u v).image (walkGain φ)

/-- Membership in `shortestWalkGains G φ u v` holds iff `z` is the walk gain of a shortest path
from `u` to `v`. -/
theorem mem_shortestWalkGains_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} {u v : V} {z : ℂ} :
    z ∈ shortestWalkGains G φ u v ↔
      ∃ p : G.Walk u v, IsShortestPath G p ∧ walkGain φ p = z := by
  classical
  simp only [shortestWalkGains, Finset.mem_image, mem_finsetWalkLength_iff]
  refine ⟨fun ⟨p, hp, hz⟩ ↦ ⟨p, ⟨p.isPath_of_length_eq_dist hp, hp⟩, hz⟩,
    fun ⟨p, hp, hz⟩ ↦ ⟨p, hp.2, hz⟩⟩

/-- When `G.Reachable u v` in a finite graph, `shortestWalkGains G φ u v` is nonempty. -/
theorem shortestWalkGains_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V} (huv : G.Reachable u v) :
    (shortestWalkGains G φ u v).Nonempty := by
  obtain ⟨p, hp⟩ := huv.exists_path_of_dist
  exact ⟨walkGain φ p, mem_shortestWalkGains_iff.mpr ⟨p, hp, rfl⟩⟩

/-- The lexicographic maximum `φ^{max}_{(u, v)}` of walk gains over shortest `u`-`v` paths
(returning `0` if `u` and `v` are unreachable). -/
@[expose] noncomputable def maxShortestWalkGain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : ℂ :=
  if h : (shortestWalkGains G φ u v).Nonempty then
    complexToLexEquiv.symm
      (((shortestWalkGains G φ u v).image complexToLexEquiv).max' (h.image _))
  else 0

/-- The lexicographic minimum `φ^{min}_{(u, v)}` of walk gains over shortest `u`-`v` paths
(returning `0` if `u` and `v` are unreachable). -/
@[expose] noncomputable def minShortestWalkGain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : ℂ :=
  if h : (shortestWalkGains G φ u v).Nonempty then
    complexToLexEquiv.symm
      (((shortestWalkGains G φ u v).image complexToLexEquiv).min' (h.image _))
  else 0

/-- Every element of `shortestWalkGains` is lexicographically at most `maxShortestWalkGain`. -/
theorem complexLexLe_maxShortestWalkGain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} {u v : V} {z : ℂ}
    (hz : z ∈ shortestWalkGains G φ u v) :
    complexLexLe z (maxShortestWalkGain G φ u v) := by
  have hne : (shortestWalkGains G φ u v).Nonempty := ⟨z, hz⟩
  rw [maxShortestWalkGain, dite_eq_left_of_eq_true (eq_true hne), complexLexLe_iff_toLex,
    Equiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)

/-- `minShortestWalkGain` is lexicographically at most every element of `shortestWalkGains`. -/
theorem minShortestWalkGain_complexLexLe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} {u v : V} {z : ℂ}
    (hz : z ∈ shortestWalkGains G φ u v) :
    complexLexLe (minShortestWalkGain G φ u v) z := by
  have hne : (shortestWalkGains G φ u v).Nonempty := ⟨z, hz⟩
  rw [minShortestWalkGain, dite_eq_left_of_eq_true (eq_true hne), complexLexLe_iff_toLex,
    Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)

/-- When `G.Reachable u v`, `maxShortestWalkGain G φ u v ∈ shortestWalkGains G φ u v`. -/
theorem maxShortestWalkGain_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V} (huv : G.Reachable u v) :
    maxShortestWalkGain G φ u v ∈ shortestWalkGains G φ u v := by
  have hne : (shortestWalkGains G φ u v).Nonempty := shortestWalkGains_nonempty φ huv
  rw [maxShortestWalkGain, dite_eq_left_of_eq_true (eq_true hne)]
  obtain ⟨z, hz, hzeq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (hne.image complexToLexEquiv))
  rw [← hzeq, Equiv.symm_apply_apply]
  exact hz

/-- When `G.Reachable u v`, `minShortestWalkGain G φ u v ∈ shortestWalkGains G φ u v`. -/
theorem minShortestWalkGain_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V} (huv : G.Reachable u v) :
    minShortestWalkGain G φ u v ∈ shortestWalkGains G φ u v := by
  have hne : (shortestWalkGains G φ u v).Nonempty := shortestWalkGains_nonempty φ huv
  rw [minShortestWalkGain, dite_eq_left_of_eq_true (eq_true hne)]
  obtain ⟨z, hz, hzeq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (hne.image complexToLexEquiv))
  rw [← hzeq, Equiv.symm_apply_apply]
  exact hz

/-- When `u = v`, `maxShortestWalkGain` and `minShortestWalkGain` equal `1`. -/
@[simp]
theorem maxShortestWalkGain_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    maxShortestWalkGain G φ u u = 1 := by
  have hmem := maxShortestWalkGain_mem φ (Reachable.refl u)
  obtain ⟨p, hp, hz⟩ := mem_shortestWalkGains_iff.mp hmem
  have hp0 : p.length = 0 := by simpa using hp.2
  obtain rfl : p = Walk.nil := Walk.eq_of_length_le_one (by omega) (by simp)
  simpa using hz.symm

@[simp]
theorem minShortestWalkGain_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    minShortestWalkGain G φ u u = 1 := by
  have hmem := minShortestWalkGain_mem φ (Reachable.refl u)
  obtain ⟨p, hp, hz⟩ := mem_shortestWalkGains_iff.mp hmem
  have hp0 : p.length = 0 := by simpa using hp.2
  obtain rfl : p = Walk.nil := Walk.eq_of_length_le_one (by omega) (by simp)
  simpa using hz.symm

/-- When `u` and `v` are distance compatible, `maxShortestWalkGain` equals `walkGain φ p` for any
shortest path `p : G.Walk u v`. -/
theorem IsConjSkewGain.maxShortestWalkGain_eq_walkGain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    {u v : V} (hcomp : AreDistCompat G φ u v) {p : G.Walk u v} (hp : IsShortestPath G p) :
    maxShortestWalkGain G φ u v = walkGain φ p := by
  obtain ⟨q, hq, hqeq⟩ := mem_shortestWalkGains_iff.mp (maxShortestWalkGain_mem φ p.reachable)
  rw [← hqeq]
  exact (IsConjSkewGain.areDistCompat_iff_walkGain_eq hφ).mp hcomp q p hq hp

/-- When `u` and `v` are distance compatible and reachable, `maxShortestWalkGain` and
`minShortestWalkGain` coincide. -/
theorem IsConjSkewGain.maxShortestWalkGain_eq_minShortestWalkGain {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    {u v : V} (hcomp : AreDistCompat G φ u v) (huv : G.Reachable u v) :
    maxShortestWalkGain G φ u v = minShortestWalkGain G φ u v := by
  obtain ⟨p, hp, hpeq⟩ := mem_shortestWalkGains_iff.mp (maxShortestWalkGain_mem φ huv)
  obtain ⟨q, hq, hqeq⟩ := mem_shortestWalkGains_iff.mp (minShortestWalkGain_mem φ huv)
  rw [← hpeq, ← hqeq]
  exact (IsConjSkewGain.areDistCompat_iff_walkGain_eq hφ).mp hcomp p q hp hq

/-- When `u` and `v` are distance compatible, `minShortestWalkGain` equals `walkGain φ p` for any
shortest path `p : G.Walk u v`. -/
theorem IsConjSkewGain.minShortestWalkGain_eq_walkGain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    {u v : V} (hcomp : AreDistCompat G φ u v) {p : G.Walk u v} (hp : IsShortestPath G p) :
    minShortestWalkGain G φ u v = walkGain φ p := by
  rw [← IsConjSkewGain.maxShortestWalkGain_eq_minShortestWalkGain hφ hcomp p.reachable]
  exact IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ hcomp hp

/-- Under distance compatibility and reachability, reversing `(u, v)` conjugates
`maxShortestWalkGain`. -/
theorem IsConjSkewGain.maxShortestWalkGain_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    {u v : V} (hcomp : AreDistCompat G φ u v) (huv : G.Reachable u v) :
    maxShortestWalkGain G φ v u = star (maxShortestWalkGain G φ u v) := by
  obtain ⟨p, hp⟩ := huv.exists_path_of_dist
  have hprev : IsShortestPath G p.reverse :=
    ⟨hp.1.reverse, by rw [Walk.length_reverse, hp.2, G.dist_comm]⟩
  rw [IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ
      (IsConjSkewGain.areDistCompat_symm hφ hcomp) hprev,
    IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ hcomp hp, hφ.walkGain_reverse p]

/-- The maximum complex distance `d^{max}(u, v) = φ^{max}_{(u, v)} * d(u, v)` (returning `0` on
`u = v` or unreachable pairs). -/
@[expose] noncomputable def csgMaxDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : ℂ :=
  maxShortestWalkGain G φ u v * (G.dist u v : ℂ)

/-- The minimum complex distance `d^{min}(u, v) = φ^{min}_{(u, v)} * d(u, v)`. -/
@[expose] noncomputable def csgMinDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) : ℂ :=
  minShortestWalkGain G φ u v * (G.dist u v : ℂ)

/-- The maximum complex distance matrix `D^{max}(G^φ)` of a finite conjugate skew gain graph. -/
@[expose] noncomputable def csgMaxDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) : Matrix V V ℂ :=
  Matrix.of fun u v ↦ csgMaxDist G φ u v

/-- The minimum complex distance matrix `D^{min}(G^φ)` of a finite conjugate skew gain graph. -/
@[expose] noncomputable def csgMinDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) : Matrix V V ℂ :=
  Matrix.of fun u v ↦ csgMinDist G φ u v

/-- Definitional entry of `csgMaxDistMatrix`. -/
@[simp, grind =]
theorem csgMaxDistMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    csgMaxDistMatrix G φ u v = maxShortestWalkGain G φ u v * (G.dist u v : ℂ) :=
  rfl

/-- Definitional entry of `csgMinDistMatrix`. -/
@[simp, grind =]
theorem csgMinDistMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    csgMinDistMatrix G φ u v = minShortestWalkGain G φ u v * (G.dist u v : ℂ) :=
  rfl

/-- Diagonal entries of `csgMaxDistMatrix` vanish. -/
theorem diag_csgMaxDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    csgMaxDistMatrix G φ u u = 0 := by
  simp

/-- Diagonal entries of `csgMinDistMatrix` vanish. -/
theorem diag_csgMinDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u : V) :
    csgMinDistMatrix G φ u u = 0 := by
  simp

/-- In a connected distance-compatible csg, `D^{max}(G^φ) = D^{min}(G^φ)`. -/
theorem IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hconn : G.Connected) (hcomp : IsDistCompat G φ) :
    csgMaxDistMatrix G φ = csgMinDistMatrix G φ := by
  ext u v
  simp only [csgMaxDistMatrix_apply, csgMinDistMatrix_apply]
  rw [IsConjSkewGain.maxShortestWalkGain_eq_minShortestWalkGain hφ
    (hcomp.areDistCompat u v) (hconn u v)]

/-- In a connected finite csg, `D^{max}(G^φ) = D^{min}(G^φ)` if and only if `(G, φ)` is
distance compatible. -/
theorem IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hconn : G.Connected) :
    csgMaxDistMatrix G φ = csgMinDistMatrix G φ ↔ IsDistCompat G φ := by
  refine ⟨fun heq u v huv ↦ (IsConjSkewGain.areDistCompat_iff_walkGain_eq hφ).mpr
      fun p q hp hq ↦ ?_,
    fun hcomp ↦ IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix hφ hconn hcomp⟩
  have hent := congrArg (fun M : Matrix V V ℂ ↦ M u v) heq
  simp only [csgMaxDistMatrix_apply, csgMinDistMatrix_apply] at hent
  have hdist_pos : 0 < G.dist u v := (hconn u v).pos_dist_of_ne huv
  have hdist_ne : (G.dist u v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdist_pos.ne'
  have hmax_min : maxShortestWalkGain G φ u v = minShortestWalkGain G φ u v :=
    mul_right_cancel₀ hdist_ne hent
  have hp_mem : walkGain φ p ∈ shortestWalkGains G φ u v :=
    mem_shortestWalkGains_iff.mpr ⟨p, hp, rfl⟩
  have hq_mem : walkGain φ q ∈ shortestWalkGains G φ u v :=
    mem_shortestWalkGains_iff.mpr ⟨q, hq, rfl⟩
  have hp_le : complexLexLe (walkGain φ p) (minShortestWalkGain G φ u v) := by
    rw [← hmax_min]
    exact complexLexLe_maxShortestWalkGain hp_mem
  have hq_le : complexLexLe (walkGain φ q) (minShortestWalkGain G φ u v) := by
    rw [← hmax_min]
    exact complexLexLe_maxShortestWalkGain hq_mem
  have hp_eq : walkGain φ p = minShortestWalkGain G φ u v :=
    complexLexLe_antisymm hp_le (minShortestWalkGain_complexLexLe hp_mem)
  have hq_eq : walkGain φ q = minShortestWalkGain G φ u v :=
    complexLexLe_antisymm hq_le (minShortestWalkGain_complexLexLe hq_mem)
  exact hp_eq.trans hq_eq.symm

/-- The common complex distance matrix `D(G^φ)` defined on a connected distance-compatible csg
(coinciding with both `D^{max}(G^φ)` and `D^{min}(G^φ)`). -/
@[expose] noncomputable def csgDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) : Matrix V V ℂ :=
  csgMaxDistMatrix G φ

/-- Definitional unfolding of `csgDistMatrix`. -/
theorem csgDistMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    csgDistMatrix G φ = csgMaxDistMatrix G φ :=
  rfl

/-- Evaluation of `csgDistMatrix`. -/
@[simp, grind =]
theorem csgDistMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    csgDistMatrix G φ u v = maxShortestWalkGain G φ u v * (G.dist u v : ℂ) :=
  rfl

/-- Entry formula for `csgDistMatrix` along any shortest path `p : G.Walk u v` under distance
compatibility. -/
theorem IsConjSkewGain.csgDistMatrix_apply_of_isShortestPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hcomp : IsDistCompat G φ) {u v : V} {p : G.Walk u v} (hp : IsShortestPath G p) :
    csgDistMatrix G φ u v = walkGain φ p * (G.dist u v : ℂ) := by
  rw [csgDistMatrix_apply,
    IsConjSkewGain.maxShortestWalkGain_eq_walkGain hφ (hcomp.areDistCompat u v) hp]

end DistanceMatrices

/-! ### Theorems 3.1 & 3.2 and Counterexample Witnesses -/

section Theorems

variable {V : Type*}

/-- **Theorem 3.1**: every balanced conjugate skew gain graph is argument-wise
distance compatible. -/
theorem IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hbal : G.IsConjSkewBalanced φ) :
    IsArgDistCompat G φ := by
  intro u v _
  refine (IsConjSkewGain.areArgDistCompat_iff_unit_eq hφ).mpr fun p q _ _ ↦ ?_
  have hw := hφ.isConjSkewBalanced_iff_forall_closed_walk.mp hbal u (p.append q.reverse)
  have hclosed : walkGain (conjSkewUnit φ) (p.append q.reverse) = 1 := by
    rw [hφ.walkGain_conjSkewUnit]
    nth_rw 1 [hw]
    exact div_self (Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos _).ne')
  rw [walkGain_append, hφ.conjSkewUnit.walkGain_reverse q] at hclosed
  have hstar :
      star (walkGain (conjSkewUnit φ) q) *
          walkGain (conjSkewUnit φ) q = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hφ.norm_walkGain_conjSkewUnit q, Complex.ofReal_one,
      one_pow]
  calc
    walkGain (conjSkewUnit φ) p
        = walkGain (conjSkewUnit φ) p *
            (star (walkGain (conjSkewUnit φ) q) *
              walkGain (conjSkewUnit φ) q) := by
          rw [hstar, mul_one]
    _ = (walkGain (conjSkewUnit φ) p *
            star (walkGain (conjSkewUnit φ) q)) *
          walkGain (conjSkewUnit φ) q := by ring
    _ = walkGain (conjSkewUnit φ) q := by rw [hclosed, one_mul]

private lemma walkGain_conjSkewUnit_eq_one_of_lt {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {n₀ : ℕ}
    (hcyc : ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle → c.length < n₀ →
      walkGain (conjSkewUnit φ) c = 1) :
    ∀ (n : ℕ), n < n₀ → ∀ (u : V) (w : G.Walk u u), w.length ≤ n →
      walkGain (conjSkewUnit φ) w = 1 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hlen
    cases w with
    | nil => simp
    | @cons _ v _ hadj p =>
      cases p with
      | nil => exact (hadj.ne rfl).elim
      | @cons _ x _ hadj2 q =>
        cases q with
        | nil =>
          have hback : conjSkewUnit φ ⟨(u, v), hadj⟩ *
              conjSkewUnit φ (⟨(u, v), hadj⟩ : G.Dart).symm = 1 := by
            rw [hφ.conjSkewUnit.mul_symm_eq_norm_sq, hφ.norm_conjSkewUnit]
            simp
          simpa [walkGain_cons] using hback
        | @cons _ y _ hadj3 q' =>
          by_cases hc : (Walk.cons hadj (Walk.cons hadj2 (Walk.cons hadj3 q'))).IsCycle
          · exact hcyc _ hc (hlen.trans_lt hn)
          · rw [Walk.cons_isCycle_iff] at hc
            let p' := Walk.cons hadj2 (Walk.cons hadj3 q')
            by_cases hp' : p'.IsPath
            · have hedge : s(v, u) ∈ p'.edges := by
                rw [Sym2.eq_swap]
                exact Classical.not_not.mp (not_and.mp hc hp')
              have hux : u = x := hp'.eq_snd_of_mem_edges hedge
              have hqnil : (Walk.cons hadj3 q').Nil := by
                subst hux
                exact Walk.isPath_iff_nil.mp hp'.of_cons
              exact absurd hqnil Walk.not_nil_cons
            · rw [Walk.isPath_iff_isSubwalk_imp_nil] at hp'
              push Not at hp'
              obtain ⟨z, c, hcsub, hcnil⟩ := hp'
              obtain ⟨ru, rv, hpeq⟩ := hcsub
              let w' : G.Walk u u := Walk.cons hadj (ru.append rv)
              have hclen : 0 < c.length := Walk.not_nil_iff_lt_length.mp hcnil
              have hwl : ru.length + c.length + rv.length + 1 ≤ n := by
                have hlen' : (Walk.cons hadj p').length ≤ n := hlen
                rwa [Walk.length_cons, hpeq, Walk.length_append, Walk.length_append] at hlen'
              have hw'l : w'.length = ru.length + rv.length + 1 := by
                dsimp [w']
                rw [Walk.length_append]
              have hc1 : walkGain (conjSkewUnit φ) c = 1 :=
                ih c.length (by omega) (by omega) z c le_rfl
              have hw'1 : walkGain (conjSkewUnit φ) w' = 1 :=
                ih w'.length (by omega) (by omega) u w' le_rfl
              calc
                walkGain (conjSkewUnit φ)
                    (Walk.cons hadj (Walk.cons hadj2 (Walk.cons hadj3 q')))
                  = walkGain (conjSkewUnit φ) (Walk.cons hadj p') := rfl
                _ = conjSkewUnit φ ⟨(u, v), hadj⟩ *
                      walkGain (conjSkewUnit φ) ((ru.append c).append rv) := by
                      rw [walkGain_cons, hpeq]
                _ = (conjSkewUnit φ ⟨(u, v), hadj⟩ *
                      (walkGain (conjSkewUnit φ) ru *
                        walkGain (conjSkewUnit φ) rv)) *
                      walkGain (conjSkewUnit φ) c := by
                      simp only [walkGain_append]
                      ring
                _ = walkGain (conjSkewUnit φ) w' *
                      walkGain (conjSkewUnit φ) c := by
                      simp [w', walkGain_cons, walkGain_append]
                _ = 1 := by rw [hw'1, hc1, mul_one]

/-- **Theorem 3.2**: a bipartite conjugate skew gain graph `(G, φ)` is balanced if and only if
it is argument-wise distance compatible (generalizing the paper's connected case without requiring
connectedness). -/
theorem IsConjSkewGain.isConjSkewBalanced_iff_isArgDistCompat_of_isBipartite
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ)
    (hbip : G.IsBipartite) :
    G.IsConjSkewBalanced φ ↔ IsArgDistCompat G φ := by
  classical
  refine ⟨fun hbal ↦ IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced hφ hbal, fun harg ↦ ?_⟩
  by_contra hnot
  have hex : ∃ n : ℕ, ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ c.length = n ∧ walkGain φ c ≠ (‖walkGain φ c‖ : ℂ) := by
    rw [isConjSkewBalanced_iff] at hnot
    push Not at hnot
    obtain ⟨u, c, hc, hne⟩ := hnot
    exact ⟨c.length, u, c, hc, rfl, hne⟩
  let n₀ : ℕ := Nat.find hex
  obtain ⟨u, c, hc, hclen, hc_unbal⟩ := Nat.find_spec hex
  have hclen' : c.length = n₀ := hclen
  have hc_min : ∀ ⦃w : V⦄ (c' : G.Walk w w), c'.IsCycle →
      walkGain φ c' ≠ (‖walkGain φ c'‖ : ℂ) → n₀ ≤ c'.length :=
    fun w c' hc' hne' ↦ Nat.find_min' hex ⟨w, c', hc', rfl, hne'⟩
  have hc_even : Even n₀ := by
    rw [← hclen']
    obtain ⟨col⟩ := hbip
    let colB : G.Coloring Bool :=
      Coloring.mk (fun v ↦ decide (col v = 0)) fun {a b} hab ↦ by
        have hne : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
        have hca : (col a).val < 2 := (col a).isLt
        have hcb : (col b).val < 2 := (col b).isLt
        rw [ne_eq, decide_eq_decide, Fin.ext_iff, Fin.ext_iff]
        simp only [Fin.val_zero]
        omega
    exact (colB.even_length_iff_congr c).mpr Iff.rfl
  obtain ⟨k, hk2⟩ := hc_even
  have hn₀_ge : 4 ≤ n₀ := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    omega
  have hk_ge : 2 ≤ k := by omega
  let v : V := c.getVert k
  let P : G.Walk u v := c.take k
  let Q : G.Walk u v := (c.drop k).reverse
  have hP_path : P.IsPath := hc.isPath_take (by omega)
  have hQ_path : Q.IsPath := (hc.isPath_drop (by omega)).reverse
  have hP_len : P.length = k := by
    dsimp [P]
    rw [Walk.take_length]
    omega
  have hQ_len : Q.length = k := by
    dsimp [Q]
    rw [Walk.length_reverse, Walk.drop_length, hclen']
    omega
  have huv : u ≠ v := by
    intro huv_eq
    have h0 : c.getVert 0 = c.getVert k := by simpa [v] using huv_eq
    have h0k := hc.getVert_injOn' (by simp : (0 : ℕ) ∈ {i | i ≤ c.length - 1})
      (by simp [hclen']; omega : k ∈ {i | i ≤ c.length - 1}) h0
    omega
  let ψ := conjSkewUnit φ
  have hcyc_unit : ∀ ⦃w : V⦄ (c' : G.Walk w w), c'.IsCycle → c'.length < n₀ →
      walkGain ψ c' = 1 := by
    intro w c' hc' hlt
    have hbal' : walkGain φ c' = (‖walkGain φ c'‖ : ℂ) := by
      by_contra hne'
      exact absurd (hc_min c' hc' hne') (not_le_of_gt hlt)
    rw [show ψ = conjSkewUnit φ from rfl, hφ.walkGain_conjSkewUnit c']
    nth_rw 1 [hbal']
    exact div_self (Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos c').ne')
  have hc_unit_ne : walkGain ψ c ≠ 1 := by
    intro h1
    apply hc_unbal
    rw [show ψ = conjSkewUnit φ from rfl, hφ.walkGain_conjSkewUnit c] at h1
    exact (div_eq_one_iff_eq
      (Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos c).ne')).mp h1
  have hc_split : P.append Q.reverse = c := by
    dsimp [P, Q]
    rw [Walk.reverse_reverse, Walk.append_take_drop_eq]
  have hdist : G.dist u v = k := by
    refine le_antisymm (hP_len ▸ G.dist_le P) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨R, _, hR_len⟩ := P.reachable.exists_path_of_dist
    let W₁ : G.Walk u u := P.append R.reverse
    let W₂ : G.Walk u u := R.append Q.reverse
    have hW₁_len : W₁.length < n₀ := by
      dsimp [W₁]
      rw [Walk.length_append, Walk.length_reverse]
      omega
    have hW₂_len : W₂.length < n₀ := by
      dsimp [W₂]
      rw [Walk.length_append, Walk.length_reverse]
      omega
    have hW₁ : walkGain ψ W₁ = 1 :=
      walkGain_conjSkewUnit_eq_one_of_lt hφ hcyc_unit W₁.length hW₁_len u W₁ le_rfl
    have hW₂ : walkGain ψ W₂ = 1 :=
      walkGain_conjSkewUnit_eq_one_of_lt hφ hcyc_unit W₂.length hW₂_len u W₂ le_rfl
    have hstarR : star (walkGain ψ R) * walkGain ψ R = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hφ.norm_walkGain_conjSkewUnit R, Complex.ofReal_one,
        one_pow]
    have hW₁_val : walkGain ψ W₁ = walkGain ψ P * star (walkGain ψ R) := by
      dsimp [W₁]
      rw [walkGain_append, hφ.conjSkewUnit.walkGain_reverse]
      rfl
    have hW₂_val : walkGain ψ W₂ = walkGain ψ R * walkGain ψ Q.reverse := by
      dsimp [W₂]
      exact walkGain_append ψ R Q.reverse
    have hc1 : walkGain ψ c = 1 := by
      calc
        walkGain ψ c = walkGain ψ (P.append Q.reverse) := by rw [hc_split]
        _ = walkGain ψ P * walkGain ψ Q.reverse := walkGain_append ψ P Q.reverse
        _ = walkGain ψ P * 1 * walkGain ψ Q.reverse := by rw [mul_one]
        _ = walkGain ψ P * (star (walkGain ψ R) * walkGain ψ R) * walkGain ψ Q.reverse := by
              rw [hstarR]
        _ = (walkGain ψ P * star (walkGain ψ R)) * (walkGain ψ R * walkGain ψ Q.reverse) := by
              ring
        _ = walkGain ψ W₁ * walkGain ψ W₂ := by rw [hW₁_val, hW₂_val]
        _ = 1 := by rw [hW₁, hW₂, mul_one]
    exact hc_unit_ne hc1
  have hP_short : IsShortestPath G P := ⟨hP_path, hP_len.trans hdist.symm⟩
  have hQ_short : IsShortestPath G Q := ⟨hQ_path, hQ_len.trans hdist.symm⟩
  have heq : walkGain ψ P = walkGain ψ Q :=
    (IsConjSkewGain.areArgDistCompat_iff_unit_eq hφ).mp (harg u v huv) P Q hP_short hQ_short
  have hstarQ : walkGain ψ Q * star (walkGain ψ Q) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hφ.norm_walkGain_conjSkewUnit Q, Complex.ofReal_one,
      one_pow]
  apply hc_unit_ne
  calc
    walkGain ψ c = walkGain ψ (P.append Q.reverse) := by rw [hc_split]
    _ = walkGain ψ P * star (walkGain ψ Q) := by
          rw [walkGain_append, hφ.conjSkewUnit.walkGain_reverse]
    _ = walkGain ψ Q * star (walkGain ψ Q) := by rw [heq]
    _ = 1 := hstarQ

end Theorems

section Witnesses

/-- Underlying 4-vertex diamond graph (`C₄` with diagonal `0`--`2`) from Figure 1.
Vertex indices `0, 1, 2, 3` correspond to `v₁, v₂, v₃, v₄`. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance on `diamondGraph`. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `diamondGraph` is connected. -/
theorem connected_diamondGraph : diamondGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ x : Fin 4, diamondGraph.Reachable x 0 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · rfl
    · exact Adj.reachable ⟨hx, by fin_cases x <;> decide⟩
  exact (h0 u).trans (h0 v).symm

/-- Conjugate skew gain on `diamondGraph` from Figure 1:
`0 → 1 : 1`, `1 → 2 : 1 + i`, `2 → 3 : 1`, `3 → 0 : 1 - i`, `0 → 2 : 1` (and conjugates on
reverse darts). -/
@[expose] def witnessArgCompatNotBalanced : diamondGraph.Dart → ℂ := fun d ↦
  match d.fst, d.snd with
  | 1, 2 => 1 + Complex.I
  | 2, 1 => 1 - Complex.I
  | 3, 0 => 1 - Complex.I
  | 0, 3 => 1 + Complex.I
  | _, _ => 1

/-- `witnessArgCompatNotBalanced` is a valid conjugate skew gain on `diamondGraph`. -/
theorem isConjSkewGain_witnessArgCompatNotBalanced :
    diamondGraph.IsConjSkewGain witnessArgCompatNotBalanced := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessArgCompatNotBalanced, Complex.ext_iff]
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;>
      simp [witnessArgCompatNotBalanced, Complex.ext_iff]

/-- Figure 1 counterexample: `witnessArgCompatNotBalanced` is distance compatible (and in
particular argument-wise distance compatible). -/
theorem isDistCompat_witnessArgCompatNotBalanced :
    IsDistCompat diamondGraph witnessArgCompatNotBalanced := by
  refine IsConjSkewGain.isDistCompat_iff_walkGain_eq
      isConjSkewGain_witnessArgCompatNotBalanced |>.mpr ?_
  intro u v p q hp hq
  by_cases huv : u = v
  · subst huv
    have hp0 : p.length = 0 := by simpa using hp.2
    have hq0 : q.length = 0 := by simpa using hq.2
    rw [Walk.eq_of_length_le_one (p := p) (q := q) (by omega) (by omega)]
  · by_cases hadj : diamondGraph.Adj u v
    · have hd1 : diamondGraph.dist u v = 1 :=
        le_antisymm ((dist_le hadj.toWalk).trans_eq hadj.length_toWalk)
          ((Walk.reachable hadj.toWalk).pos_dist_of_ne huv)
      have hp1 : p.length = 1 := hp.2.trans hd1
      have hq1 : q.length = 1 := hq.2.trans hd1
      rw [Walk.eq_of_length_le_one hp1.le hq1.le]
    · have hpair : (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
        fin_cases u <;> fin_cases v <;> simp_all [diamondGraph]
      have hd_one_three : diamondGraph.dist 1 3 = 2 := by
        have hle : diamondGraph.dist 1 3 ≤ 2 :=
          (dist_le (Walk.cons (by decide : diamondGraph.Adj 1 0)
            (Walk.cons (by decide : diamondGraph.Adj 0 3) Walk.nil))).trans_eq rfl
        have hne0 : diamondGraph.dist 1 3 ≠ 0 :=
          ((connected_diamondGraph 1 3).pos_dist_of_ne (by decide)).ne'
        have hne1 : diamondGraph.dist 1 3 ≠ 1 := by
          intro h1
          have hadj13 : diamondGraph.Adj 1 3 := by
            rw [← edist_eq_one_iff_adj, ← (connected_diamondGraph 1 3).coe_dist_eq_edist, h1]
            rfl
          revert hadj13; decide
        omega
      have walk_len_two_gain : ∀ {a b : Fin 4} (ha : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))
          (r : diamondGraph.Walk a b), r.length = 2 →
          walkGain witnessArgCompatNotBalanced r =
            if a = 1 then 1 + Complex.I else 1 - Complex.I := by
        intro a b ha r hr
        match r with
        | .nil => simp at hr
        | .cons h1 .nil => simp at hr
        | .cons h1 (.cons h2 .nil) =>
          rename_i mid
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · fin_cases mid
            · simp [walkGain_cons, witnessArgCompatNotBalanced]
            · exact False.elim (diamondGraph.ne_of_adj h1 rfl)
            · simp [walkGain_cons, witnessArgCompatNotBalanced]
            · exact False.elim (diamondGraph.ne_of_adj h2 rfl)
          · fin_cases mid
            · simp [walkGain_cons, witnessArgCompatNotBalanced]
            · exact False.elim (diamondGraph.ne_of_adj h2 rfl)
            · simp [walkGain_cons, witnessArgCompatNotBalanced]
            · exact False.elim (diamondGraph.ne_of_adj h1 rfl)
        | .cons _ (.cons _ (.cons _ _)) => simp at hr
      have hd_ab : diamondGraph.dist u v = 2 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hd_one_three
        · rw [SimpleGraph.dist_comm, hd_one_three]
      rw [walk_len_two_gain hpair p (hp.2.trans hd_ab),
        walk_len_two_gain hpair q (hq.2.trans hd_ab)]

/-- Figure 1 counterexample: `witnessArgCompatNotBalanced` is argument-wise distance
compatible. -/
theorem isArgDistCompat_witnessArgCompatNotBalanced :
    IsArgDistCompat diamondGraph witnessArgCompatNotBalanced :=
  (isDistCompat_iff diamondGraph _).mp isDistCompat_witnessArgCompatNotBalanced |>.1

/-- Figure 1 counterexample: `witnessArgCompatNotBalanced` is unbalanced (the 3-cycle
`0 → 1 → 2 → 0` has gain `1 + i ≠ ‖1 + i‖`). -/
theorem not_isConjSkewBalanced_witnessArgCompatNotBalanced :
    ¬ diamondGraph.IsConjSkewBalanced witnessArgCompatNotBalanced := by
  intro hbal
  let c : diamondGraph.Walk 0 0 :=
    Walk.cons (by decide : diamondGraph.Adj 0 1)
      (Walk.cons (by decide : diamondGraph.Adj 1 2)
        (Walk.cons (by decide : diamondGraph.Adj 2 0) Walk.nil))
  have hc : c.IsCycle := by
    simp [c, Walk.isCycle_def, Walk.isTrail_def]
  have hgain : walkGain witnessArgCompatNotBalanced c = 1 + Complex.I := by
    simp [c, walkGain_cons, witnessArgCompatNotBalanced]
  have h := hbal 0 c hc
  rw [hgain] at h
  have him := congrArg Complex.im h
  simp at him

/-- Weighted 4-cycle conjugate skew gain on `cycleGraph 4` from Figure 2:
`0 → 1 : e^{iθ}`, `1 → 2 : 2 e^{-iθ}`, `2 → 3 : 3 e^{-iθ}`, `3 → 0 : 4 e^{iθ}`. -/
noncomputable def witnessBalancedArgNotModCompat (θ : ℝ) : (cycleGraph 4).Dart → ℂ := fun d ↦
  match d.fst, d.snd with
  | 0, 1 => Complex.exp ((θ : ℂ) * Complex.I)
  | 1, 0 => Complex.exp (-(θ : ℂ) * Complex.I)
  | 1, 2 => 2 * Complex.exp (-(θ : ℂ) * Complex.I)
  | 2, 1 => 2 * Complex.exp ((θ : ℂ) * Complex.I)
  | 2, 3 => 3 * Complex.exp (-(θ : ℂ) * Complex.I)
  | 3, 2 => 3 * Complex.exp ((θ : ℂ) * Complex.I)
  | 3, 0 => 4 * Complex.exp ((θ : ℂ) * Complex.I)
  | 0, 3 => 4 * Complex.exp (-(θ : ℂ) * Complex.I)
  | _, _ => 1

/-- `witnessBalancedArgNotModCompat θ` is a conjugate skew gain on `cycleGraph 4`. -/
theorem isConjSkewGain_witnessBalancedArgNotModCompat (θ : ℝ) :
    (cycleGraph 4).IsConjSkewGain (witnessBalancedArgNotModCompat θ) := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;>
      simp [witnessBalancedArgNotModCompat, Complex.exp_ne_zero]
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;>
      simp [witnessBalancedArgNotModCompat, ← Complex.exp_conj, neg_mul]

private noncomputable def circleExp (θ : ℝ) : Circle :=
  show Submonoid.unitSphere ℂ from
    ⟨Complex.exp ((θ : ℂ) * Complex.I),
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩

private noncomputable def witnessPotFig2 (θ : ℝ) : Fin 4 → Circle
  | 0 => 1
  | 1 => circleExp (-θ)
  | 2 => 1
  | 3 => circleExp θ

/-- Figure 2 counterexample: `witnessBalancedArgNotModCompat θ` is balanced (via explicit unitary
switching to its modulus gain) and hence argument-wise distance compatible. -/
theorem isConjSkewBalanced_witnessBalancedArgNotModCompat (θ : ℝ) :
    (cycleGraph 4).IsConjSkewBalanced (witnessBalancedArgNotModCompat θ) := by
  have hφ := isConjSkewGain_witnessBalancedArgNotModCompat θ
  rw [hφ.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs]
  refine ⟨witnessPotFig2 θ, ?_⟩
  ext d
  rcases d with ⟨⟨u, v⟩, hadj⟩
  have hnorm_pos : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I θ
  have hnorm_neg : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd hadj (by decide)
    | simp [witnessBalancedArgNotModCompat, witnessPotFig2, circleExp,
        ← Complex.exp_conj, hnorm_pos, hnorm_neg, ← Complex.exp_add]
  all_goals
    ring_nf
    simp [← Complex.exp_add]

/-- Figure 2 counterexample: `witnessBalancedArgNotModCompat θ` is argument-wise distance
compatible. -/
theorem isArgDistCompat_witnessBalancedArgNotModCompat (θ : ℝ) :
    IsArgDistCompat (cycleGraph 4) (witnessBalancedArgNotModCompat θ) :=
  IsConjSkewGain.isArgDistCompat_of_isConjSkewBalanced
    (isConjSkewGain_witnessBalancedArgNotModCompat θ)
    (isConjSkewBalanced_witnessBalancedArgNotModCompat θ)

/-- Figure 2 counterexample: `witnessBalancedArgNotModCompat θ` is NOT modulus-wise distance
compatible (`0 → 1 → 2` has gain norm `2`, while `0 → 3 → 2` has gain norm `12`). -/
theorem not_isModDistCompat_witnessBalancedArgNotModCompat (θ : ℝ) :
    ¬ IsModDistCompat (cycleGraph 4) (witnessBalancedArgNotModCompat θ) := by
  intro hmod
  have hdist02 : (cycleGraph 4).dist 0 2 = 2 := by
    have hle : (cycleGraph 4).dist 0 2 ≤ 2 :=
      (dist_le (Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil))).trans_eq rfl
    have hne0 : (cycleGraph 4).dist 0 2 ≠ 0 :=
      (((connected_cycleGraph_add_one (n := 3)) 0 2).pos_dist_of_ne (by decide)).ne'
    have hne1 : (cycleGraph 4).dist 0 2 ≠ 1 := by
      intro h1
      have hadj02 : (cycleGraph 4).Adj 0 2 := by
        have hconn02 := (connected_cycleGraph_add_one (n := 3)) 0 2
        rw [← edist_eq_one_iff_adj, ← hconn02.coe_dist_eq_edist, h1]
        rfl
      revert hadj02; decide
    omega
  let p : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)
  let q : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 2) Walk.nil)
  have hp : IsShortestPath (cycleGraph 4) p :=
    ⟨by simp [p, Walk.isPath_def], by simp [p, hdist02]⟩
  have hq : IsShortestPath (cycleGraph 4) q :=
    ⟨by simp [q, Walk.isPath_def], by simp [q, hdist02]⟩
  have hnorm_pos : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I θ
  have hnorm_neg : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have heq := hmod 0 2 (by decide) p q hp hq
  simp [p, q, walkGain_cons, witnessBalancedArgNotModCompat, hnorm_pos, hnorm_neg] at heq
  norm_num at heq

end Witnesses

end Papers.arxiv_2307_05718
