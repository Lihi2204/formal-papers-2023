module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v1), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.NormalFormCounterexample

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Appendix B Example 1 and LaTeX Discrepancy Witnesses

Formalizes the 3-dimensional reflexive lattice polytope example from Appendix B of Berglund–He–
Heyes–Hirst–Jejjala–Lukas (`arXiv:2306.06159v1`), verifying reflexivity, canonical inward facet
normals, unique lexicographic maximization, Step 3 column sorting, Step 5 Hermite normal form,
`canonicalNormalForm ex1V = ex1NF_tex`, and the three LaTeX discrepancy witnesses in the printed
matrices `PM`, `M`, and `V^{max}` under standard Lean axioms.

## Main declarations

* `ex1V`, `ex1Facets`, `ex1PM_true`, `ex1PM_tex`, `ex1PMmax_tex`, `ex1M_true`, `ex1M_tex`,
  `ex1Vmax_tex`, `ex1NF_tex`, `ex1RowMaxPerm`, `ex1ColMaxPerm`, `ex1Step3Perm`.
* `isReflexivePolytope_ex1`, `canonicalFacetNormals_ex1V`, `ex1PMmax_is_unique_lexMax`,
  `ex1_step3_true`, `ex1_faithful_hnf`, `canonicalNormalForm_ex1V`.
* `ex1PM_tex_col_perm_erratum`, `ex1M_tex_step3_failure`, `ex1Vmax_tex_hnf_ne`.

## Source correspondence

Formalizes `appendices.tex`, Section `\label{sec:NF}` (Appendix B,
Example 1, `appendices.tex:83-154`) of `arXiv:2306.06159v1`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2306.06159/README.md` for the three Appendix B
Example 1 discrepancies (`appendices.tex:94-144`, verified by `ex1PM_tex_col_perm_erratum`,
`ex1M_tex_step3_failure`, and `ex1Vmax_tex_hnf_ne`).
-/

public section

open Set Toric.Examples
open TauCeti.Toric hiding isIntegralLattice_stdIncl stdIncl stdIncl_apply

namespace Papers.arxiv_2306_06159

open scoped Papers.arxiv_2306_06159

/-! ### Appendix B Example 1 and Discrepancy Witnesses -/

section Example1

/-- Vertex matrix `V` from Appendix B Example 1 (`appendices.tex:86-91`). -/
def ex1V : Matrix (Fin 3) (Fin 8) ℤ :=
  Matrix.of ![![0, -2, -1, -1, 1, -3, 2, -2], ![1, -3, -1, 0, 0, -3, 1, -1],
    ![1, -3, -2, -1, 0, -4, 3, -2]]

/-- The 8 primitive inward facet normals `(w_i, 1)` of `ex1V` in `appendices.tex` row order. -/
def ex1Facets : Fin 8 → (Fin 3 → ℤ) × ℤ := fun i ↦
  (![![-1, 0, 1], ![-1, 1, 0], ![-1, -2, 1], ![1, -1, 0],
     ![0, -1, 1], ![-1, -3, 2], ![-1, -2, 2], ![2, 1, -2]] i, 1)

/-- Faithful vertex-facet pairing matrix `pairingMatrix ex1Facets ex1V`. -/
def ex1PM_true : Matrix (Fin 8) (Fin 8) ℤ := pairingMatrix ex1Facets ex1V

/-- Pairing matrix `PM` as printed in `appendices.tex:95-105`. -/
def ex1PM_tex : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![2, 0, 0, 0, 2, 1, 1, 0], ![0, 1, 0, 0, 2, 2, 2, 1], ![0, 6, 6, 0, 0, 1, 3, 2],
    ![2, 1, 2, 2, 0, 0, 0, 1], ![3, 0, 1, 1, 1, 0, 0, 0], ![2, 5, 6, 0, 0, 0, 2, 1],
    ![3, 2, 3, 0, 1, 0, 1, 0], ![0, 0, 0, 3, 0, 1, 0, 2]]

/-- Lexicographically maximal pairing matrix `PM^{max}` (`appendices.tex:109-119`). -/
def ex1PMmax_tex : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![6, 6, 3, 2, 1, 0, 0, 0], ![6, 5, 2, 1, 0, 2, 0, 0], ![3, 2, 1, 0, 0, 3, 1, 0],
    ![2, 1, 0, 1, 0, 2, 0, 2], ![1, 0, 0, 0, 0, 3, 1, 1], ![0, 1, 2, 1, 2, 0, 2, 0],
    ![0, 0, 1, 0, 1, 2, 2, 0], ![0, 0, 0, 2, 1, 0, 0, 3]]

/-- Faithful Step-3 sorted pairing matrix `step3SortMat ex1PMmax_tex`. -/
def ex1M_true : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![1, 0, 2, 0, 3, 0, 6, 6], ![0, 0, 1, 0, 2, 2, 5, 6], ![0, 1, 0, 0, 1, 3, 2, 3],
    ![0, 0, 1, 2, 0, 2, 1, 2], ![0, 1, 0, 1, 0, 3, 0, 1], ![2, 2, 1, 0, 2, 0, 1, 0],
    ![1, 2, 0, 0, 1, 2, 0, 0], ![1, 0, 2, 3, 0, 0, 0, 0]]

/-- Sorted matrix `M` as printed in `appendices.tex:124-134`. -/
def ex1M_tex : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![0, 1, 0, 2, 0, 6, 6, 3], ![2, 0, 0, 1, 0, 6, 5, 2], ![3, 0, 0, 0, 1, 3, 2, 1],
    ![2, 0, 2, 1, 0, 2, 1, 0], ![3, 0, 1, 0, 1, 1, 0, 0], ![0, 2, 0, 1, 2, 0, 1, 2],
    ![2, 1, 0, 0, 2, 0, 0, 1], ![0, 1, 3, 2, 0, 0, 0, 0]]

/-- Vertex matrix `V^{max}` as printed in `appendices.tex:138-143`. -/
def ex1Vmax_tex : Matrix (Fin 3) (Fin 8) ℤ :=
  Matrix.of ![![-3, 1, -2, -1, 2, 0, -2, -1], ![-3, 0, -1, 0, 1, 1, -3, -1],
    ![-4, 0, -2, -1, 3, 1, -3, -2]]

/-- Final Hermite normal form `NF` from `appendices.tex:147-152`. -/
def ex1NF_tex : Matrix (Fin 3) (Fin 8) ℤ :=
  Matrix.of ![![1, 0, 1, 0, 1, -2, 1, 0], ![0, 1, -1, 0, -1, 1, -3, -3],
    ![0, 0, 0, 1, -1, 0, -2, -2]]

private def ex1Col (j : Fin 8) : Fin 3 → ℤ := fun i ↦ ex1V i j
private def ex1DualVec (i : Fin 8) : Fin 3 → ℤ := (ex1Facets i).1
private def ex1DualFinset : Finset (Fin 3 → ℤ) := Finset.univ.image ex1DualVec

/-- Row permutation maximizing `ex1PM_true` lexicographically. -/
def ex1RowMaxPerm : Equiv.Perm (Fin 8) :=
  ⟨![2, 5, 6, 3, 4, 1, 0, 7], ![6, 5, 0, 3, 4, 1, 2, 7], by decide, by decide⟩

/-- Column permutation maximizing `ex1PM_true` lexicographically. -/
def ex1ColMaxPerm : Equiv.Perm (Fin 8) :=
  ⟨![1, 5, 7, 2, 3, 6, 0, 4], ![6, 0, 3, 4, 7, 1, 5, 2], by decide, by decide⟩

private def ex1PMTexColErrPerm : Equiv.Perm (Fin 8) :=
  ⟨![6, 5, 1, 4, 0, 3, 7, 2], ![4, 2, 7, 5, 3, 1, 0, 6], by decide, by decide⟩

/-- Step 3 selection-sort column permutation `(5,7,4,8,3,6,2,1)` (0-indexed) on
`ex1PMmax_tex`. -/
def ex1Step3Perm : Equiv.Perm (Fin 8) :=
  ⟨![4, 6, 3, 7, 2, 5, 1, 0], ![7, 6, 4, 2, 0, 5, 1, 3], by decide, by decide⟩

private lemma fin8_all {p : Fin 8 → Bool} (h : (List.finRange 8).all p = true) (i : Fin 8) :
    p i = true := List.all_eq_true.mp h i (List.mem_finRange i)
private lemma fin8_all2 {p : Fin 8 → Fin 8 → Bool}
    (h : ((List.finRange 8).all fun i ↦ (List.finRange 8).all fun j ↦ p i j) = true)
    (i j : Fin 8) : p i j = true := fin8_all (fin8_all h i) j
private lemma mem_drop_finRange_iff {N : ℕ} {i j : Fin N} :
    j ∈ (List.finRange N).drop (i.1 + 1) ↔ i < j := by
  rw [List.mem_iff_getElem]; refine ⟨fun ⟨m, hm, hget⟩ ↦ ?_, fun hij ↦ ?_⟩
  · simp only [List.getElem_drop, List.getElem_finRange] at hget
    rw [← hget, Fin.lt_def]; simp; omega
  · refine ⟨j.1 - (i.1 + 1), by rw [List.length_drop, List.length_finRange]; omega, Fin.ext ?_⟩
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
private def orderedTriples8 : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun j₀ ↦ ((List.finRange 8).drop (j₀.1 + 1)).flatMap fun j₁ ↦
    ((List.finRange 8).drop (j₁.1 + 1)).map fun j₂ ↦ (j₀, j₁, j₂)
private lemma mem_orderedTriples8 {j₀ j₁ j₂ : Fin 8} (h01 : j₀ < j₁) (h12 : j₁ < j₂) :
    (j₀, j₁, j₂) ∈ orderedTriples8 := by
  simp only [orderedTriples8, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨j₀, j₁, mem_drop_finRange_iff.mpr h01, j₂, mem_drop_finRange_iff.mpr h12, rfl⟩
private lemma ex1_triples_check :
    orderedTriples8.all (fun t ↦
      let a := ex1Col t.1; let b := ex1Col t.2.1; let c := ex1Col t.2.2; let D := det3 a b c
      let u := -(cross3 b c + cross3 c a + cross3 a b)
      D == 0 || (List.finRange 8).any (fun j ↦ D * (dot3 (ex1Col j) u + D) < 0) ||
        (List.finRange 8).any (fun i ↦ u == D • ex1DualVec i)) = true := by decide
private lemma ex1_pair_ok :
    ((List.finRange 8).all fun i ↦ (List.finRange 8).all fun j ↦
      decide ((-1 : ℤ) ≤ ∑ k : Fin 3, ex1DualVec i k * ex1V k j) &&
      decide (i ≠ j → ex1DualVec i ≠ ex1DualVec j)) = true := by decide
private lemma ex1_dotPolar_iff
    (h0P : (0 : Fin 3 → ℝ) ∈ interior (primalPolytopeOfMatrix ex1V)) :
    ∀ y : Fin 3 → ℝ, (∀ z ∈ columnFinset ex1V, -1 ≤ ∑ k : Fin 3, (z k : ℝ) * y k) ↔
        y ∈ latticePolytope (stdIncl 3) ex1DualFinset := by
  let K : Set (Fin 3 → ℝ) := {y | ∀ z ∈ columnFinset ex1V, -1 ≤ ∑ k : Fin 3, (z k : ℝ) * y k}
  have hK_conv : Convex ℝ K := fun _ hx₁ _ hx₂ _ _ ha hb hab z hz ↦
    convex_dot_ge (fun k ↦ (z k : ℝ)) (-1) (hx₁ z hz) (hx₂ z hz) ha hb hab
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ z ∈ columnFinset ex1V, {y : Fin 3 → ℝ | -1 ≤ ∑ k : Fin 3, (z k : ℝ) * y k}
      from by ext y; simp [K]]
    exact isClosed_biInter fun z _ ↦ isClosed_le continuous_const (by fun_prop)
  have hK_bd : Bornology.IsBounded K := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0P)
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 / r, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]; intro k
    have hgeP : ∀ x ∈ primalPolytopeOfMatrix ex1V, -1 ≤ ∑ j : Fin 3, x j * y j := fun x hx ↦ by
      have hconv : Convex ℝ {x : Fin 3 → ℝ | -1 ≤ ∑ j : Fin 3, x j * y j} := by
        convert convex_dot_ge y (-1) using 3 with x; simp [mul_comm]
      rw [primalPolytopeOfMatrix_def, latticePolytope_def] at hx
      refine convexHull_min ?_ hconv hx
      rintro _ ⟨z, hz, rfl⟩; simpa [stdIncl_apply] using hy z (Finset.mem_coe.mp hz)
    let ek : Fin 3 → ℝ := fun j ↦ if j = k then r / 2 else 0
    have hek : ek ∈ Metric.ball (0 : Fin 3 → ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]; intro j; dsimp [ek]
      split_ifs <;> simp [abs_of_pos (half_pos hr), half_lt_self hr, hr]
    have hp1 : ∑ j : Fin 3, ek j * y j = (r / 2) * y k := by fin_cases k <;> simp [ek]
    have hpos := hp1 ▸ hgeP ek (hball hek)
    have hneg := hgeP (-ek) (hball (by simpa [mem_ball_zero_iff] using hek))
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hp1] at hneg
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [div_mul_cancel₀ (2 : ℝ) hr.ne']
  have hK_ext : K.extremePoints ℝ ⊆ stdIncl 3 '' (ex1DualFinset : Set (Fin 3 → ℤ)) := by
    have hKf : K = TauCeti.polyhedron (colDualFn ex1V) (fun _ ↦ (-1 : ℝ)) := by
      ext y; rw [TauCeti.mem_polyhedron]; dsimp only [K]
      exact ⟨fun h j ↦ by simpa using h _ (mem_columnFinset.mpr ⟨j, rfl⟩),
        fun h z hz ↦ by obtain ⟨j, rfl⟩ := mem_columnFinset.mp hz; simpa using h j⟩
    intro y hy; rw [hKf, TauCeti.mem_extremePoints_polyhedron_iff] at hy
    obtain ⟨hyK, hker⟩ := hy
    let colR : Fin 8 → Fin 3 → ℝ := fun j ↦ stdIncl 3 (ex1Col j)
    let act (j : Fin 8) : Prop := j ∈ TauCeti.activeSet (colDualFn ex1V) (fun _ ↦ (-1 : ℝ)) y
    have hact_ker : ∀ u : Fin 3 → ℝ, (∀ j, act j → dot3 (colR j) u = 0) → u = 0 := fun u hu ↦
      hker u fun j hj ↦ by
        simpa [colR, ex1Col, stdIncl_apply, dot3_def, Fin.sum_univ_three] using hu j hj
    obtain ⟨j₀, hj₀_act, hj₀_ne⟩ : ∃ j₀ : Fin 8, act j₀ ∧ colR j₀ ≠ 0 := by
      by_contra hn; push Not at hn
      exact absurd (congrFun (hact_ker (fun k ↦ if k = 0 then (1 : ℝ) else 0)
        fun j hj ↦ by simp [hn j hj, dot3_def]) 0) one_ne_zero
    obtain ⟨j₁, hj₁_act, hj₁_ne⟩ :
        ∃ j₁ : Fin 8, act j₁ ∧ cross3 (colR j₀) (colR j₁) ≠ 0 := by
      by_contra hn; push Not at hn
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, colR j₀ k ≠ 0 := by
        by_contra h0; push Not at h0; exact hj₀_ne (funext h0)
      let ek' : Fin 3 → ℝ := fun i ↦ if i = (if k = 0 then (1 : Fin 3) else 0) then 1 else 0
      have hu₀_ne : cross3 (colR j₀) ek' ≠ 0 := fun hu0 ↦ hk (by
        fin_cases k <;> [have h1 := congrFun hu0 2; have h1 := congrFun hu0 2;
          have h1 := congrFun hu0 1] <;> simpa [cross3_def, ek'] using h1)
      exact hu₀_ne (hact_ker _ fun j hj ↦ by
        rw [show dot3 (colR j) (cross3 (colR j₀) ek') = -dot3 (cross3 (colR j₀) (colR j)) ek'
          from by simp [dot3_def, cross3_def]; ring, hn j hj]; simp [dot3_def])
    obtain ⟨j₂, hj₂_act, hdet_ne⟩ :
        ∃ j₂ : Fin 8, act j₂ ∧ det3 (colR j₀) (colR j₁) (colR j₂) ≠ 0 := by
      by_contra hn; push Not at hn
      exact hj₁_ne (hact_ker _ fun j₂ hj₂ ↦ by
        rw [show dot3 (colR j₂) (cross3 (colR j₀) (colR j₁)) =
          det3 (colR j₀) (colR j₁) (colR j₂) from by
            simp [det3_def, dot3_def, cross3_def]; ring]
        exact hn j₂ hj₂)
    have sw12 : ∀ x y z : Fin 3 → ℝ, det3 x y z = -det3 y x z :=
      fun _ _ _ ↦ by simp [det3_def, dot3_def, cross3_def]; ring
    have sw23 : ∀ x y z : Fin 3 → ℝ, det3 x y z = -det3 x z y :=
      fun _ _ _ ↦ by simp [det3_def, dot3_def, cross3_def]; ring
    have ins : ∀ a b c : Fin 8, a < b → act a → act b → act c →
        det3 (colR a) (colR b) (colR c) ≠ 0 → ∃ t₀ t₁ t₂ : Fin 8, t₀ < t₁ ∧ t₁ < t₂ ∧
          act t₀ ∧ act t₁ ∧ act t₂ ∧ det3 (colR t₀) (colR t₁) (colR t₂) ≠ 0 :=
      fun a b c hab ha hb hc hd ↦ by
        rcases lt_trichotomy c a with h | rfl | h
        · exact ⟨c, a, b, h, hab, hc, ha, hb, fun h0 ↦ hd (by rw [sw23, sw12, h0]; ring)⟩
        · exact absurd (by simp [det3_def, dot3_def, cross3_def]; ring) hd
        · rcases lt_trichotomy c b with h' | rfl | h'
          · exact ⟨a, c, b, h, h', ha, hc, hb, fun h0 ↦ hd (by rw [sw23, h0, neg_zero])⟩
          · exact absurd (by simp [det3_def, dot3_def, cross3_def]; ring) hd
          · exact ⟨a, b, c, hab, h', ha, hb, hc, hd⟩
    obtain ⟨t₀, t₁, t₂, h01, h12, ht₀, ht₁, ht₂, hdet_t⟩ :
        ∃ t₀ t₁ t₂ : Fin 8, t₀ < t₁ ∧ t₁ < t₂ ∧ act t₀ ∧ act t₁ ∧ act t₂ ∧
          det3 (colR t₀) (colR t₁) (colR t₂) ≠ 0 := by
      rcases lt_trichotomy j₀ j₁ with hab | rfl | hba
      · exact ins j₀ j₁ j₂ hab hj₀_act hj₁_act hj₂_act hdet_ne
      · exact absurd (by simp [det3_def, dot3_def, cross3_def]; ring) hdet_ne
      · exact ins j₁ j₀ j₂ hba hj₁_act hj₀_act hj₂_act
          fun h0 ↦ hdet_ne (by rw [sw12, h0]; ring)
    have hD_int : det3 (ex1Col t₀) (ex1Col t₁) (ex1Col t₂) ≠ 0 := fun h0 ↦ hdet_t (by
      rw [show det3 (colR t₀) (colR t₁) (colR t₂) =
        ((det3 (ex1Col t₀) (ex1Col t₁) (ex1Col t₂) : ℤ) : ℝ) from by
          simp only [det3_def, dot3_def, cross3_def]
          dsimp [colR, stdIncl_apply]; push_cast; rfl, h0, Int.cast_zero])
    let D := det3 (ex1Col t₀) (ex1Col t₁) (ex1Col t₂)
    let u := -(cross3 (ex1Col t₁) (ex1Col t₂) + cross3 (ex1Col t₂) (ex1Col t₀) +
      cross3 (ex1Col t₀) (ex1Col t₁))
    have hD_y : (D : ℝ) • y = stdIncl 3 u := by
      have hcr := det3_cramer (colR t₀) (colR t₁) (colR t₂) y
      have hact_eq : ∀ t, act t → dot3 (colR t) y = -1 := fun t ht ↦ by
        simpa [act, TauCeti.mem_activeSet, colR, ex1Col, stdIncl_apply, dot3_def,
          Fin.sum_univ_three] using ht
      rw [hact_eq t₀ ht₀, hact_eq t₁ ht₁, hact_eq t₂ ht₂] at hcr
      ext k; have hk := congrFun hcr k
      dsimp [D, u, colR, stdIncl_apply] at hk ⊢
      simp only [det3_def, dot3_def, cross3_def] at hk ⊢
      fin_cases k <;> simp at hk ⊢ <;> linarith
    have hfeas : ∀ j : Fin 8, 0 ≤ D * (dot3 (ex1Col j) u + D) := fun j ↦ by
      have hj := TauCeti.mem_polyhedron.mp hyK j
      simp only [colDualFn_apply] at hj
      have hj' : 0 ≤ ∑ k : Fin 3, (ex1Col j k : ℝ) * y k + 1 := by simp only [ex1Col]; linarith
      have hjR : (0 : ℝ) ≤ (D : ℝ) * (∑ k : Fin 3, (ex1Col j k : ℝ) * y k + 1) * (D : ℝ) := by
        rw [show (D : ℝ) * (∑ k : Fin 3, (ex1Col j k : ℝ) * y k + 1) * (D : ℝ) =
          ((D : ℝ) * (D : ℝ)) * (∑ k : Fin 3, (ex1Col j k : ℝ) * y k + 1) by ring]
        exact mul_nonneg (mul_self_nonneg _) hj'
      have hid : ((D * (dot3 (ex1Col j) u + D) : ℤ) : ℝ) =
          (D : ℝ) * (∑ k : Fin 3, (ex1Col j k : ℝ) * y k + 1) * (D : ℝ) := by
        have hk : ∀ k : Fin 3, (u k : ℝ) = (D : ℝ) * y k := fun k ↦ by
          simpa [stdIncl_apply] using (congrFun hD_y k).symm
        simp [dot3_def, hk, ex1Col, Fin.sum_univ_three]; ring
      exact_mod_cast (hid ▸ hjR)
    have hcheck := List.all_eq_true.mp ex1_triples_check _ (mem_orderedTriples8 h01 h12)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and] at hcheck
    rcases hcheck with ((hD0 | ⟨j, hj_lt⟩) | ⟨i, hi_eq⟩)
    · exact absurd hD0 hD_int
    · exact absurd (hfeas j) (not_le_of_gt hj_lt)
    · refine ⟨ex1DualVec i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      ext k; have hk := congrFun hD_y k; have hik := congrFun hi_eq k
      simp only [Pi.smul_apply, smul_eq_mul, stdIncl_apply] at hk
      have hikR : (u k : ℝ) = (D : ℝ) * (ex1DualVec i k : ℝ) := by
        simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id] at hik; exact_mod_cast hik
      exact mul_left_cancel₀ (by exact_mod_cast hD_int : (D : ℝ) ≠ 0) (hk.trans hikR).symm
  intro y; refine ⟨fun hy ↦ ?_, fun hy z hz ↦ ?_⟩
  · have hy_cl : y ∈ closure (convexHull ℝ (K.extremePoints ℝ)) := by
      rw [closure_convexHull_extremePoints
        (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bd⟩) hK_conv]; exact hy
    exact (isCompact_latticePolytope (stdIncl 3) ex1DualFinset).isClosed.closure_subset_iff.mpr
      (convexHull_min (fun _ hx ↦ subset_convexHull ℝ _ (hK_ext hx))
        (convex_latticePolytope _ _)) hy_cl
  · rw [latticePolytope_def] at hy
    refine convexHull_min ?_ (convex_dot_ge (fun k ↦ (z k : ℝ)) (-1)) hy
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    obtain ⟨j, rfl⟩ := mem_columnFinset.mp hz
    have hle := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (fin8_all2 ex1_pair_ok i j)).1
    change (-1 : ℝ) ≤ ∑ k, (columnVec ex1V j k : ℝ) * stdIncl 3 (ex1DualVec i) k
    simp only [columnVec_apply, stdIncl_apply, mul_comm (ex1V _ j : ℝ)]; exact_mod_cast hle
private lemma isReflexiveAndFacets_ex1 :
    IsReflexivePolytope (isIntegralLattice_stdIncl 3) (polytopeOfMatrix ex1V) ∧
      canonicalFacetNormals ex1V = Finset.univ.image ex1Facets := by
  have h0P : (0 : Fin 3 → ℝ) ∈ interior (primalPolytopeOfMatrix ex1V) := by
    rw [primalPolytopeOfMatrix_def]
    exact zero_mem_interior_of_pos_combo3 (columnFinset ex1V) (fun k ↦ ex1Col (![0, 4, 5, 6] k))
      (fun k ↦ mem_columnFinset.mpr ⟨_, by ext i; rw [columnVec_apply]; rfl⟩)
      (![5, 4, 2, 1]) (fun k ↦ by fin_cases k <;> decide) (by decide) (by decide)
  have h0Q : (0 : Fin 3 → ℝ) ∈ interior (latticePolytope (stdIncl 3) ex1DualFinset) :=
    zero_mem_interior_of_pos_combo3 ex1DualFinset (fun k ↦ ex1DualVec (![0, 1, 5, 7] k))
      (fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (![2, 1, 1, 2]) (fun k ↦ by fin_cases k <;> decide) (by decide) (by decide)
  have hpol := ex1_dotPolar_iff h0P
  have hT_canon : ∀ w ∈ ex1DualFinset, IsCanonicalFacetNormal ex1V (w, 1) := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine isCanonicalFacetNormal_of_witnesses3 ex1V (ex1DualVec i) (![0, 0, 0, 0, 1, 0, 0, 1] i)
      (by fin_cases i <;> decide) (fun j ↦ by
        have :=
          decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (fin8_all2 ex1_pair_ok i j)).1
        omega) (interior_subset h0P) (![1, 1, 0, 0, 2, 0, 2, 0] i) (![2, 4, 4, 3, 3, 3, 3, 1] i)
      (![4, 6, 6, 7, 5, 4, 4, 5] i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) ?_
    simp only [det3_def, dot3_def, cross3_def, Pi.sub_apply, columnVec_apply]
    fin_cases i <;> decide
  refine ⟨(isReflexivePolytope_pair_of_dotPolar ex1V ex1DualFinset h0P h0Q hpol).1, ?_⟩
  rw [canonicalFacetNormals_eq_of_dotPolar_extreme ex1V ex1DualFinset h0P hpol hT_canon,
    ex1DualFinset, Finset.image_image]; rfl

/-- `ex1V` defines a 3-dimensional reflexive polytope. -/
theorem isReflexivePolytope_ex1 :
    IsReflexivePolytope (isIntegralLattice_stdIncl 3) (polytopeOfMatrix ex1V) :=
  isReflexiveAndFacets_ex1.1
/-- `canonicalFacetNormals ex1V` consists precisely of the 8 facets `ex1Facets`. -/
theorem canonicalFacetNormals_ex1V :
    canonicalFacetNormals ex1V = Finset.univ.image ex1Facets := isReflexiveAndFacets_ex1.2

private lemma ex1PMmax_unique_id {τ σ : Equiv.Perm (Fin 8)}
    (hle : MatLexLE ex1PMmax_tex (ex1PMmax_tex.submatrix τ σ)) : τ = 1 ∧ σ = 1 := by
  rw [matLexLE_iff_not_lt, matLexLT_def] at hle; let B := ex1PMmax_tex.submatrix τ σ
  have hprop : ∀ r c : Fin 8, ex1PMmax_tex r c ≤ 6 ∧
      (ex1PMmax_tex r c = 6 → (r = 0 ∧ (c = 0 ∨ c = 1)) ∨ (r = 1 ∧ c = 0)) ∧
      (5 ≤ r.1 → ex1PMmax_tex 0 r = 0) ∧ (6 ≤ r.1 → ex1PMmax_tex 1 r = 0) := fun r c ↦
    decide_eq_true_eq.mp (fin8_all2 (by decide : ((List.finRange 8).all fun r ↦
      (List.finRange 8).all fun c ↦ decide (ex1PMmax_tex r c ≤ 6 ∧
        (ex1PMmax_tex r c = 6 → (r = 0 ∧ (c = 0 ∨ c = 1)) ∨ (r = 1 ∧ c = 0)) ∧
        (5 ≤ r.1 → ex1PMmax_tex 0 r = 0) ∧ (6 ≤ r.1 → ex1PMmax_tex 1 r = 0))) = true) r c)
  have hge : ∀ i j : Fin 8, (∀ i' < i, ∀ j', B i' j' = ex1PMmax_tex i' j') →
      (∀ j' < j, B i j' = ex1PMmax_tex i j') → ex1PMmax_tex i j ≤ B i j :=
    fun i j hi hj ↦ by by_contra hlt; exact hle ⟨i, j, hi, hj, Int.lt_of_not_ge hlt⟩
  have z0 : ∀ i' : Fin 8, i' < 0 → ∀ j', B i' j' = ex1PMmax_tex i' j' :=
    fun _ h ↦ absurd h (Fin.not_lt_zero _)
  have hB00 : B 0 0 = 6 := le_antisymm (hprop _ _).1
    (hge 0 0 z0 fun _ h ↦ absurd h (Fin.not_lt_zero _))
  have hB01 : B 0 1 = 6 := le_antisymm (hprop _ _).1
    (hge 0 1 z0 fun j' hj' ↦ by obtain rfl : j' = 0 := Fin.ext (by omega); exact hB00)
  have ⟨hτ0, hσ01⟩ : τ 0 = 0 ∧ ((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) := by
    rcases (hprop (τ 0) (σ 0)).2.1 hB00 with ⟨h0t, h0⟩ | ⟨h0t, hs0⟩ <;>
      rcases (hprop (τ 0) (σ 1)).2.1 hB01 with ⟨h1t, h1⟩ | ⟨h1t, hs1⟩
    · refine ⟨h0t, ?_⟩; rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · exact absurd (h0t.symm.trans h1t) (by decide)
    · exact absurd (h0t.symm.trans h1t) (by decide)
    · exact absurd (σ.injective (hs0.trans hs1.symm)) (by decide)
  have bump : ∀ (p : Equiv.Perm (Fin 8)) (k : Fin 8), (∀ x : Fin 8, k.1 ≤ x.1 → k.1 ≤ (p x).1) →
      p k = k → ∀ x : Fin 8, k.1 + 1 ≤ x.1 → k.1 + 1 ≤ (p x).1 := fun p k hge' hk x hx ↦
    Nat.le_of_not_lt fun hlt ↦ absurd (p.injective ((Fin.ext (by
      have := hge' x (by omega); omega) : p x = k).trans hk.symm)) (by omega)
  have hge2σ : ∀ c : Fin 8, 2 ≤ c.1 → 2 ≤ (σ c).1 := fun c hc ↦ Nat.le_of_not_lt fun hlt ↦ by
    have h01 : c = 0 ∨ c = 1 := by
      rcases hσ01 with ⟨p0, p1⟩ | ⟨p0, p1⟩ <;> rcases (by omega : σ c = 0 ∨ σ c = 1) with h | h
      · exact Or.inl (σ.injective (h.trans p0.symm))
      · exact Or.inr (σ.injective (h.trans p1.symm))
      · exact Or.inr (σ.injective (h.trans p1.symm))
      · exact Or.inl (σ.injective (h.trans p0.symm))
    omega
  have stepCol : ∀ (r k : Fin 8), τ r = r → (∀ i' < r, ∀ j', B i' j' = ex1PMmax_tex i' j') →
      (∀ j' : Fin 8, j'.1 < k.1 → B r j' = ex1PMmax_tex r j') →
      ((List.finRange 8).all fun c ↦
        decide (k.1 ≤ c.1 → ex1PMmax_tex r k ≤ ex1PMmax_tex r c → c = k)) = true →
      (∀ c : Fin 8, k.1 ≤ c.1 → k.1 ≤ (σ c).1) → σ k = k ∧
        (∀ c : Fin 8, k.1 + 1 ≤ c.1 → k.1 + 1 ≤ (σ c).1) ∧
        (∀ j' : Fin 8, j'.1 < k.1 + 1 → B r j' = ex1PMmax_tex r j') :=
    fun r k hτr hi hj hok hgeσ ↦ by
      have hle_k := hge r k hi fun j' h ↦ hj j' h
      change ex1PMmax_tex r k ≤ ex1PMmax_tex (τ r) (σ k) at hle_k; rw [hτr] at hle_k
      have hσk : σ k = k := decide_eq_true_eq.mp (fin8_all hok (σ k)) (hgeσ k le_rfl) hle_k
      refine ⟨hσk, bump σ k hgeσ hσk, fun j' hlt ↦ if hjk : j'.1 < k.1 then hj j' hjk else by
        obtain rfl : j' = k := Fin.ext (by omega); simp [B, hτr, hσk]⟩
  have hB0_lt2 : ∀ j' : Fin 8, j'.1 < 2 → B 0 j' = ex1PMmax_tex 0 j' := fun j' hj' ↦ by
    rcases (by omega : j' = 0 ∨ j' = 1) with rfl | rfl <;> [exact hB00; exact hB01]
  obtain ⟨hσ2, hge3σ, hB0_lt3⟩ := stepCol 0 2 hτ0 z0 hB0_lt2 (by decide) hge2σ
  obtain ⟨hσ3, hge4σ, hB0_lt4⟩ := stepCol 0 3 hτ0 z0 hB0_lt3 (by decide) hge3σ
  obtain ⟨hσ4, hge5σ, hB0_lt5⟩ := stepCol 0 4 hτ0 z0 hB0_lt4 (by decide) hge4σ
  have hB0_eq : ∀ j' : Fin 8, B 0 j' = ex1PMmax_tex 0 j' := fun j' ↦
    if hj5 : j'.1 < 5 then hB0_lt5 j' hj5 else by
      change ex1PMmax_tex (τ 0) (σ j') = ex1PMmax_tex 0 j'
      rw [hτ0, (hprop (σ j') 0).2.2.1 (hge5σ j' (by omega)), (hprop j' 0).2.2.1 (by omega)]
  have hB10 : ex1PMmax_tex (τ 1) (σ 0) = 6 := le_antisymm (hprop _ _).1 (hge 1 0
    (fun i' hi' j' ↦ by obtain rfl : i' = 0 := Fin.ext (by omega); exact hB0_eq j')
    (fun _ h ↦ absurd h (Fin.not_lt_zero _)))
  have ⟨hτ1, hσ0⟩ : τ 1 = 1 ∧ σ 0 = 0 := by
    rcases (hprop (τ 1) (σ 0)).2.1 hB10 with ⟨h, _⟩ | h
    · exact absurd (τ.injective (h.trans hτ0.symm)) (by decide)
    · exact h
  have hσ1 : σ 1 = 1 :=
    hσ01.elim (fun h ↦ h.2) (fun h ↦ absurd (hσ0.symm.trans h.1) (by decide))
  have hσ_lt5 : ∀ j' : Fin 8, j'.1 < 5 → σ j' = j' := fun j' hj' ↦ by
    rcases (by omega : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 ∨ j' = 4) with
      rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hσ5, hge6σ, hB1_lt6⟩ := stepCol 1 5 hτ1
    (fun i' hi' j' ↦ by obtain rfl : i' = 0 := Fin.ext (by omega); exact hB0_eq j')
    (fun j' hj' ↦ by simp [B, hτ1, hσ_lt5 j' hj']) (by decide) hge5σ
  have hB1_eq : ∀ j' : Fin 8, B 1 j' = ex1PMmax_tex 1 j' := fun j' ↦
    if hj6 : j'.1 < 6 then hB1_lt6 j' hj6 else by
      change ex1PMmax_tex (τ 1) (σ j') = ex1PMmax_tex 1 j'
      rw [hτ1, (hprop (σ j') 0).2.2.2 (hge6σ j' (by omega)), (hprop j' 0).2.2.2 (by omega)]
  have hτ2 : τ 2 = 2 := by
    have hge2τ := bump τ 1 (bump τ 0 (fun _ _ ↦ Nat.zero_le _) hτ0) hτ1
    have hle3 := hge 2 0 (fun i' hi' j' ↦ by
      rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> [exact hB0_eq j'; exact hB1_eq j'])
      (fun _ h ↦ absurd h (Fin.not_lt_zero _))
    change ex1PMmax_tex 2 0 ≤ ex1PMmax_tex (τ 2) (σ 0) at hle3; rw [hσ0] at hle3
    exact decide_eq_true_eq.mp (fin8_all (by decide : ((List.finRange 8).all fun r ↦
      decide (2 ≤ r.1 → ex1PMmax_tex 2 0 ≤ ex1PMmax_tex r 0 → r = 2)) = true) (τ 2))
      (hge2τ 2 (by decide)) hle3
  obtain ⟨hσ6, hge7σ, -⟩ := stepCol 2 6 hτ2 (fun i' hi' j' ↦ by
      rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> [exact hB0_eq j'; exact hB1_eq j'])
    (fun j' hj' ↦ by
      simp only [B, Matrix.submatrix_apply, hτ2]
      by_cases h5 : j' = 5; · rw [h5, hσ5]
      · rw [hσ_lt5 j' (by omega)]) (by decide) hge6σ
  have hσ7 : σ 7 = 7 := Fin.ext (by have := hge7σ 7 (by decide); have := (σ 7).isLt; omega)
  have hσ_id : σ = 1 := Equiv.ext fun j ↦ if hj5 : j.1 < 5 then hσ_lt5 j hj5 else by
    rcases (by omega : j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl <;> assumption
  subst hσ_id
  have hrowLT : ∀ i r : Fin 8, i < r → ∃ k : Fin 8,
      (∀ j < k, ex1PMmax_tex r j = ex1PMmax_tex i j) ∧
        ex1PMmax_tex r k < ex1PMmax_tex i k := by
    intro i r hir
    have h := fin8_all2 (by decide : ((List.finRange 8).all fun i ↦
      (List.finRange 8).all fun r ↦ !decide (i < r) || (List.finRange 8).any fun k ↦
        ((List.finRange 8).all fun j ↦ decide (j < k → ex1PMmax_tex r j = ex1PMmax_tex i j)) &&
        decide (ex1PMmax_tex r k < ex1PMmax_tex i k)) = true) i r
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
      List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and] at h
    rcases h.resolve_left (not_not.mpr hir) with ⟨k, hpref, hlt⟩
    exact ⟨k, fun j hj ↦ decide_eq_true_eq.mp (fin8_all hpref j) hj, hlt⟩
  have hτ_all : ∀ m : ℕ, ∀ x : Fin 8, x.1 < m → τ x = x := fun m ↦ by
    induction m with
    | zero => intro _ hx; exact absurd hx (Nat.not_lt_zero _)
    | succ m ih =>
      intro x hx; by_cases hxm : x.1 < m; · exact ih x hxm
      have hlt_m : ∀ y : Fin 8, y < x → τ y = y := fun y hy ↦ ih y (by omega)
      have hge_x : x ≤ τ x := not_lt.mp fun hlt ↦
        absurd (τ.injective (hlt_m (τ x) hlt)) (ne_of_lt hlt)
      rcases eq_or_lt_of_le hge_x with heq | hlt
      · exact heq.symm
      · obtain ⟨k, hpref, hlt_k⟩ := hrowLT x (τ x) hlt
        have hle_k := hge x k (fun i' hi' j' ↦ by simp [B, hlt_m i' hi'])
          (fun j' hj' ↦ by simpa [B] using hpref j' hj')
        change ex1PMmax_tex x k ≤ ex1PMmax_tex (τ x) k at hle_k
        exact absurd hle_k (not_le_of_gt hlt_k)
  exact ⟨Equiv.ext fun i ↦ hτ_all 8 i i.isLt, rfl⟩

/-- **Unique Lexicographic Maximum of Example 1**: `(ex1RowMaxPerm, ex1ColMaxPerm)` is the
unique pair `(τ, σ)` maximizing `ex1PM_true` lexicographically, producing `ex1PMmax_tex`. -/
theorem ex1PMmax_is_unique_lexMax (τ σ : Equiv.Perm (Fin 8)) :
    (IsLexMaxPairing ex1PM_true τ σ ↔ τ = ex1RowMaxPerm ∧ σ = ex1ColMaxPerm) ∧
      ex1PM_true.submatrix ex1RowMaxPerm ex1ColMaxPerm = ex1PMmax_tex := by
  have hmax : ex1PM_true.submatrix ex1RowMaxPerm ex1ColMaxPerm = ex1PMmax_tex := by decide
  refine ⟨⟨fun h ↦ ?_, ?_⟩, hmax⟩
  · rw [isLexMaxPairing_def] at h; have hle := h ex1RowMaxPerm ex1ColMaxPerm; rw [hmax] at hle
    have hsub : ex1PM_true.submatrix τ σ =
        ex1PMmax_tex.submatrix (ex1RowMaxPerm⁻¹ * τ) (ex1ColMaxPerm⁻¹ * σ) := by
      rw [← hmax]; ext i j; simp
    rw [hsub] at hle; obtain ⟨ht, hs⟩ := ex1PMmax_unique_id hle
    exact ⟨(inv_mul_eq_one.mp ht).symm, (inv_mul_eq_one.mp hs).symm⟩
  · rintro ⟨ht, hs⟩; rw [isLexMaxPairing_def]; intro τ' σ'; subst ht hs
    obtain ⟨_, _, h0⟩ := exists_isLexMaxPairing ex1PMmax_tex; rw [isLexMaxPairing_def] at h0
    have hsub : ex1PM_true.submatrix τ' σ' =
        ex1PMmax_tex.submatrix (ex1RowMaxPerm⁻¹ * τ') (ex1ColMaxPerm⁻¹ * σ') := by
      rw [← hmax]; ext i j; simp
    obtain ⟨ht, hs⟩ := ex1PMmax_unique_id (h0 1 1)
    rw [hsub, hmax]; simpa [ht, hs] using h0 (ex1RowMaxPerm⁻¹ * τ') (ex1ColMaxPerm⁻¹ * σ')

private def ex1Keys : Fin 8 → ℤ × ℤ :=
  ![(6, 18), (6, 15), (3, 9), (2, 7), (2, 5), (3, 12), (2, 6), (3, 6)]
private lemma ex1_step3_fold {p q : Equiv.Perm (Fin 8)} {i k : Fin 8}
    (hk : step3MinIdx ex1Keys p i = k)
    (hq : ((List.finRange 8).all fun j ↦ decide ((p * Equiv.swap i k) j = q j)) = true) :
    p * Equiv.swap i (step3MinIdx ex1Keys p i) = q :=
  hk ▸ Equiv.ext fun j ↦ decide_eq_true_eq.mp (fin8_all hq j)

/-- **Step 3 Correctness for Example 1**: `step3SortMat ex1PMmax_tex = ex1M_true`. -/
theorem ex1_step3_true :
    step3SortMat ex1PMmax_tex = ex1M_true ∧ step3SortPerm ex1PMmax_tex = ex1Step3Perm := by
  have hkex : colKey ex1PMmax_tex = ex1Keys := funext fun j ↦ decide_eq_true_eq.mp (fin8_all (by
    decide : ((List.finRange 8).all fun j ↦
      decide (colKey ex1PMmax_tex j = ex1Keys j)) = true) j)
  let p₁ : Equiv.Perm (Fin 8) := ⟨![4,1,2,3,0,5,6,7], ![4,1,2,3,0,5,6,7], by decide, by decide⟩
  let p₂ : Equiv.Perm (Fin 8) := ⟨![4,6,2,3,0,5,1,7], ![4,6,2,3,0,5,1,7], by decide, by decide⟩
  let p₃ : Equiv.Perm (Fin 8) := ⟨![4,6,3,2,0,5,1,7], ![4,6,3,2,0,5,1,7], by decide, by decide⟩
  let p₄ : Equiv.Perm (Fin 8) := ⟨![4,6,3,7,0,5,1,2], ![4,6,7,2,0,5,1,3], by decide, by decide⟩
  let P := ex1Step3Perm
  have hperm : step3SortPerm ex1PMmax_tex = P := by
    rw [step3SortPerm_def, hkex,
      show (List.finRange 8 : List (Fin 8)) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ex1_step3_fold (p := 1) (q := p₁) (i := 0) (k := 4) (by decide) (by decide),
      ex1_step3_fold (p := p₁) (q := p₂) (i := 1) (k := 6) (by decide) (by decide),
      ex1_step3_fold (p := p₂) (q := p₃) (i := 2) (k := 3) (by decide) (by decide),
      ex1_step3_fold (p := p₃) (q := p₄) (i := 3) (k := 7) (by decide) (by decide),
      ex1_step3_fold (p := p₄) (q := P) (i := 4) (k := 7) (by decide) (by decide),
      ex1_step3_fold (p := P) (q := P) (i := 5) (k := 5) (by decide) (by decide),
      ex1_step3_fold (p := P) (q := P) (i := 6) (k := 6) (by decide) (by decide),
      ex1_step3_fold (p := P) (q := P) (i := 7) (k := 7) (by decide) (by decide)]
  exact ⟨by rw [step3SortMat_def, hperm]; decide, hperm⟩

/-- **Step 5 Faithful HNF for Example 1**: `ex1NF_tex` is the row Hermite normal form of
`ex1V.submatrix id ⇑(ex1ColMaxPerm * ex1Step3Perm)`. -/
theorem ex1_faithful_hnf :
    (ex1V.submatrix id ⇑(ex1ColMaxPerm * ex1Step3Perm)).rowHermiteNormalForm = ex1NF_tex := by
  let U : GL (Fin 3) ℤ :=
    { val := Matrix.of ![![0, 1, -1], ![0, 1, 0], ![1, 1, -1]],
      inv := Matrix.of ![![-1, 0, 1], ![0, 1, 0], ![-1, 1, 0]],
      val_inv := by decide, inv_val := by decide }
  exact rowHNF_eq_of_gl_mul U (by decide) (by decide)

private lemma normalFormCandidatesOf_eq_of_rowEquiv {Nf₁ Nf₂ Nv n : ℕ}
    {W₁ : Fin Nf₁ → (Fin n → ℤ) × ℤ} {W₂ : Fin Nf₂ → (Fin n → ℤ) × ℤ}
    (V : Matrix (Fin n) (Fin Nv) ℤ) (e : Fin Nf₂ ≃ Fin Nf₁) (hW : ∀ i, W₂ i = W₁ (e i)) :
    normalFormCandidatesOf W₂ V = normalFormCandidatesOf W₁ V := by
  classical
  have hcard : Nf₂ = Nf₁ := by simpa using Fintype.card_congr e
  subst hcard; let τG : Equiv.Perm (Fin Nf₂) := e
  have hsub : ∀ (τ : Equiv.Perm (Fin Nf₂)) (σ : Equiv.Perm (Fin Nv)),
      (pairingMatrix W₂ V).submatrix τ σ = (pairingMatrix W₁ V).submatrix (τG * τ) σ :=
    fun τ σ ↦ by ext i j; simp [pairingMatrix_apply, hW]; rfl
  have hmax : ∀ (τ : Equiv.Perm (Fin Nf₂)) (σ : Equiv.Perm (Fin Nv)),
      IsLexMaxPairing (pairingMatrix W₂ V) τ σ ↔
        IsLexMaxPairing (pairingMatrix W₁ V) (τG * τ) σ := fun τ σ ↦ by
    rw [isLexMaxPairing_def, isLexMaxPairing_def]
    exact ⟨fun h τ' σ' ↦ by
        have h' := h (τG⁻¹ * τ') σ'; rw [hsub, hsub] at h'; simpa [mul_assoc] using h',
      fun h τ' σ' ↦ by rw [hsub, hsub]; exact h (τG * τ') σ'⟩
  ext H; simp only [mem_normalFormCandidatesOf]; constructor
  · rintro ⟨τ, σ, hm, rfl⟩; exact ⟨τG * τ, σ, (hmax τ σ).mp hm, by rw [← hsub]⟩
  · rintro ⟨τ, σ, hm, rfl⟩
    exact ⟨τG⁻¹ * τ, σ, (hmax _ _).mpr (by simpa [mul_assoc] using hm), by rw [hsub]; simp⟩

/-- **Canonical Normal Form of Example 1**: `canonicalNormalForm ex1V = ex1NF_tex`. -/
theorem canonicalNormalForm_ex1V : canonicalNormalForm ex1V = ex1NF_tex := by
  classical
  have hinj : Function.Injective ex1Facets := fun a b h ↦ by_contra fun hne ↦
    (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (fin8_all2 ex1_pair_ok a b)).2 hne)
      (congrArg Prod.fst h)
  obtain ⟨e, hW⟩ := facetFinEquiv ex1V ex1Facets hinj canonicalFacetNormals_ex1V
  have hcand : normalFormCandidates ex1V = normalFormCandidatesOf ex1Facets ex1V := by
    rw [normalFormCandidates_def]
    exact normalFormCandidatesOf_eq_of_rowEquiv ex1V e.symm (fun k ↦ by simpa using hW (e.symm k))
  have hsing : normalFormCandidatesOf ex1Facets ex1V = {ex1NF_tex} := by
    ext H; rw [mem_normalFormCandidatesOf, Finset.mem_singleton]
    refine ⟨fun ⟨τ, σ, hmax, hH⟩ ↦ ?_, fun hH ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := ((ex1PMmax_is_unique_lexMax τ σ).1).mp hmax
      rw [← hH, show pairingMatrix ex1Facets ex1V = ex1PM_true from rfl,
        (ex1PMmax_is_unique_lexMax 1 1).2, ex1_step3_true.2, ex1_faithful_hnf]
    · refine ⟨ex1RowMaxPerm, ex1ColMaxPerm, ((ex1PMmax_is_unique_lexMax _ _).1).mpr ⟨rfl, rfl⟩,
        by rw [hH, show pairingMatrix ex1Facets ex1V = ex1PM_true from rfl,
          (ex1PMmax_is_unique_lexMax 1 1).2, ex1_step3_true.2, ex1_faithful_hnf]⟩
  rw [canonicalNormalForm_def, hcand, hsing]
  exact matLexMin_eq_of_mem_of_le (Finset.mem_singleton_self _)
    (fun N hN ↦ (Finset.mem_singleton.mp hN) ▸ matLexLE_refl _)

/-- **Example 1 Erratum 1 (`PM` column permutation)**: `ex1PM_tex` equals `ex1PM_true` only up
to the nontrivial column permutation `(7, 6, 2, 5, 1, 4, 8, 3)`, and is not a row permutation
of `ex1PM_true`. -/
theorem ex1PM_tex_col_perm_erratum :
    ∃ σ : Equiv.Perm (Fin 8), σ ≠ 1 ∧ ex1PM_tex = ex1PM_true.submatrix id σ ∧
      ∀ τ : Equiv.Perm (Fin 8), ex1PM_tex ≠ ex1PM_true.submatrix τ id := by
  refine ⟨ex1PMTexColErrPerm, ?_, by decide, fun τ h ↦ ?_⟩
  · intro h1; have := DFunLike.congr_fun h1 0; revert this; decide
  · have hc0 := congrArg (fun M ↦ colSum M 0) h
    have hsum : colSum (ex1PM_true.submatrix τ id) 0 = colSum ex1PM_true 0 :=
      Fintype.sum_equiv τ _ _ fun _ ↦ rfl
    rw [hsum] at hc0; exact (by decide : colSum ex1PM_tex 0 ≠ colSum ex1PM_true 0) hc0

/-- **Example 1 Erratum 2 (`M` Step-3 ordering failure)**: `ex1M_tex` violates Step 3 ordering
because `c_M(0) = 3 > 2 = c_M(1)`. -/
theorem ex1M_tex_step3_failure :
    ¬ colKeyLE (colKey ex1M_tex 0) (colKey ex1M_tex 1) ∧ ex1M_tex ≠ step3SortMat ex1PMmax_tex :=
  ⟨by decide, by rw [ex1_step3_true.1]; decide⟩

/-- **Example 1 Erratum 3 (`V^{max}` Hermite normal form mismatch)**: the printed `ex1Vmax_tex`
reduces to a distinct row Hermite normal form from `ex1NF_tex`. -/
theorem ex1Vmax_tex_hnf_ne :
    ex1Vmax_tex.rowHermiteNormalForm =
      Matrix.of ![![1, 0, 1, 1, -2, 0, 0, 1], ![0, 1, 1, 2, -4, 0, -2, 2],
        ![0, 0, 2, 3, -5, 1, -3, 2]] ∧
      ex1Vmax_tex.rowHermiteNormalForm ≠ ex1NF_tex := by
  let U : GL (Fin 3) ℤ :=
    { val := Matrix.of ![![0, 1, -1], ![1, 3, -3], ![0, 4, -3]],
      inv := Matrix.of ![![-3, 1, 0], ![-3, 0, 1], ![-4, 0, 1]],
      val_inv := by decide, inv_val := by decide }
  let H : Matrix (Fin 3) (Fin 8) ℤ :=
    Matrix.of ![![1, 0, 1, 1, -2, 0, 0, 1], ![0, 1, 1, 2, -4, 0, -2, 2],
      ![0, 0, 2, 3, -5, 1, -3, 2]]
  have hH := rowHNF_eq_of_gl_mul U (by decide : U.val * ex1Vmax_tex = H) (by decide)
  exact ⟨hH, hH ▸ (by decide : H ≠ ex1NF_tex)⟩

end Example1

end Papers.arxiv_2306_06159

end
