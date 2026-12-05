module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.HyperbolicLambda
public import Papers.arxiv_2305_11945.TriangulationFlip

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal Hyperbolic Polygon Realization and Geometric Proof of Lemma `lm1`

Formalization of gluing ideal triangles along edges of equal $\lambda$-length, realization of
arbitrary triangulated convex $m$-gons and Ptolemy quadrilaterals by ideal hyperbolic polygons
with horocycles, explicit ideal pentagon realization, and the geometric realization proof of
the five-flip pentagon periodicity in Section 2 of Manturov and Wan
(`arXiv:2305.11945`).

## Main declarations

* `Papers.arxiv_2305_11945.exists_idealPolygon_of_triangulation`: gluing realization of an
  arbitrary triangulated convex $m$-gon ($m \ge 3$) with prescribed positive $\lambda$-lengths
  on all edges and triangulation diagonals.
* `Papers.arxiv_2305_11945.idealQuadOfPtolemy`: explicit realization of arbitrary positive
  numbers satisfying the Ptolemy relation as an ideal hyperbolic quadrilateral.
* `Papers.arxiv_2305_11945.idealPentagonOfLengths`: explicit ideal hyperbolic pentagon
  realization with prescribed positive boundary and diagonal $\lambda$-lengths.
* `Papers.arxiv_2305_11945.pentagonFiveFlips_hyperbolic_realization`,
  `Papers.arxiv_2305_11945.pentagonFiveFlips_eq_self_of_pos_via_hyperbolic`: geometric
  realization proof of Lemma `\ref{lm1}` via five applications of `hyperbolic_ptolemy`.
-/

namespace Papers.arxiv_2305_11945

open Complex UpperHalfPlane OnePoint
open scoped MatrixGroups

public section

/-! ### Gluing and arbitrary triangulated $m$-gon realization -/

section TriangulatedPolygonsAndQuadrilaterals

private lemma exists_cyclicOrder3_of_ne {A B : IdealBoundary} (hne : A ≠ B) :
    ∃ C : IdealBoundary, CyclicOrder3 A B C := by
  induction A using OnePoint.rec <;> induction B using OnePoint.rec
  · exact absurd rfl hne
  · rename_i r
    exact ⟨((r + 1 : ℝ) : IdealBoundary), by simp⟩
  · rename_i r
    exact ⟨((r - 1 : ℝ) : IdealBoundary), by simp⟩
  · rename_i r₁ r₂
    have hr : r₁ ≠ r₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact ⟨∞, by simp [hlt]⟩
    · refine ⟨(((r₁ + r₂) / 2 : ℝ) : IdealBoundary), ?_⟩
      simp only [cyclicOrder3_coe_coe_coe]
      right
      left
      constructor <;> linarith

private lemma exists_sl2R_standardize_pair {h₀ h₁ : Horocycle} (hne : h₀.center ≠ h₁.center) :
    ∃ g : SL(2, ℝ),
      g • h₀ = ⟨∞, 1, zero_lt_one⟩ ∧
      g • h₁ = ⟨((0 : ℝ) : IdealBoundary), 1 / lambdaLength h₀ h₁ ^ 2,
        div_pos zero_lt_one (sq_pos_of_pos (lambdaLength_pos h₀ h₁))⟩ := by
  obtain ⟨C, hC⟩ := exists_cyclicOrder3_of_ne hne
  obtain ⟨g₁, hg1, _, hg0⟩ := exists_sl2R_standardize_triple hC.rotate
  rcases h₀' : g₁ • h₀ with ⟨c₀, y₀, hy₀⟩
  have hc₀ : c₀ = ∞ := by
    have h := congrArg Horocycle.center h₀'
    rw [Horocycle.center_smul, hg0] at h
    exact h.symm
  subst hc₀
  let s : ℝ := 1 / Real.sqrt y₀
  have hs : s ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr hy₀).ne'
  let D : SL(2, ℝ) :=
    ⟨!![s, 0; 0, s⁻¹], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
      field_simp [hs]
      ring⟩
  have hD_infty : (D : PSL(2, ℝ)) • (∞ : IdealBoundary) = ∞ := by
    rw [sl2R_smul_infty]
    simp [D]
  have hD_zero : (D : PSL(2, ℝ)) • ((0 : ℝ) : IdealBoundary) = ((0 : ℝ) : IdealBoundary) := by
    rw [sl2R_smul_coe]
    simp [D, inv_ne_zero hs]
  let z₀ : UpperHalfPlane := ⟨⟨0, y₀⟩, hy₀⟩
  have hz₀_mem : memHorocycle ⟨∞, y₀, hy₀⟩ z₀ := rfl
  have hz₀_smul : memHorocycle (D • (⟨∞, y₀, hy₀⟩ : Horocycle)) (D • z₀) :=
    (memHorocycle_smul D ⟨∞, y₀, hy₀⟩ z₀).mpr hz₀_mem
  have hDh0_center : (D • (⟨∞, y₀, hy₀⟩ : Horocycle)).center = ∞ := by
    rw [Horocycle.center_smul, hD_infty]
  have hz₀_im : (D • z₀).im = 1 := by
    rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq]
    have hdet1 : |(((Matrix.SpecialLinearGroup.mapGL ℝ D) : GL (Fin 2) ℝ).det : ℝ)| = 1 := by
      rw [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one]
    have hden_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ D) z₀ =
        ((s⁻¹ : ℝ) : ℂ) := by
      have hcoe := Matrix.SpecialLinearGroup.mapGL_coe_matrix (S := ℝ) D
      have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ D : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
        rw [hcoe]
        simp [D]
        rfl
      have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ D : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s⁻¹ := by
        rw [hcoe]
        simp [D]
        rfl
      change ((↑((Matrix.SpecialLinearGroup.mapGL ℝ D : GL (Fin 2) ℝ) 1 0) : ℂ) * (z₀ : ℂ) +
        (↑((Matrix.SpecialLinearGroup.mapGL ℝ D : GL (Fin 2) ℝ) 1 1) : ℂ)) = ((s⁻¹ : ℝ) : ℂ)
      rw [h10, h11]
      simp
    rw [hdet1, one_mul, hden_eq, Complex.normSq_ofReal]
    change y₀ / (s⁻¹ * s⁻¹) = 1
    dsimp [s]
    rw [one_div, inv_inv, Real.mul_self_sqrt hy₀.le, div_self hy₀.ne']
  have hDh0_eq : D • (⟨∞, y₀, hy₀⟩ : Horocycle) = ⟨∞, 1, zero_lt_one⟩ := by
    rcases hres : D • (⟨∞, y₀, hy₀⟩ : Horocycle) with ⟨cr, pr, hpr⟩
    have hcr : cr = ∞ := by
      have h := congrArg Horocycle.center hres
      rw [hDh0_center] at h
      exact h.symm
    subst hcr
    have hpr_eq : pr = 1 := by
      rw [hres, memHorocycle_infty] at hz₀_smul
      exact hz₀_smul.symm.trans hz₀_im
    subst hpr_eq
    rfl
  refine ⟨D * g₁, ?_, ?_⟩
  · rw [mul_smul, h₀', hDh0_eq]
  · rcases hres1 : (D * g₁) • h₁ with ⟨c₁, d₁, hd₁⟩
    have hc₁ : c₁ = ((0 : ℝ) : IdealBoundary) := by
      have h := congrArg Horocycle.center hres1
      rw [mul_smul, Horocycle.center_smul, Horocycle.center_smul, hg1, hD_zero] at h
      exact h.symm
    subst hc₁
    have hlen : lambdaLength h₀ h₁ = Real.sqrt (1 / d₁) := by
      calc lambdaLength h₀ h₁
          = lambdaLength ((D * g₁) • h₀) ((D * g₁) • h₁) :=
              (lambdaLength_smul (D * g₁) h₀ h₁).symm
        _ = lambdaLength ⟨∞, 1, zero_lt_one⟩ ⟨((0 : ℝ) : IdealBoundary), d₁, hd₁⟩ := by
              rw [mul_smul, h₀', hDh0_eq, hres1]
        _ = Real.sqrt (1 / d₁) := lambdaLength_infty_coe 1 zero_lt_one 0 hd₁
    have hd₁_eq : d₁ = 1 / lambdaLength h₀ h₁ ^ 2 := by
      have hsq : lambdaLength h₀ h₁ ^ 2 = 1 / d₁ := by
        rw [hlen, Real.sq_sqrt (div_pos zero_lt_one hd₁).le]
      rw [hsq, one_div_one_div]
    subst hd₁_eq
    rfl

private def innerVertex {m : ℕ} (d : PolygonDiagonal m) :
    Fin (d.hi.val - d.lo.val + 1) ↪ Fin m where
  toFun k := ⟨k.val + d.lo.val, by have := k.isLt; have := d.hi.isLt; omega⟩
  inj' k₁ k₂ h := by
    have h' := congrArg Fin.val h
    dsimp only at h'
    exact Fin.ext (by omega)

@[simp]
private lemma innerVertex_val {m : ℕ} (d : PolygonDiagonal m)
    (k : Fin (d.hi.val - d.lo.val + 1)) :
    (innerVertex d k).val = k.val + d.lo.val :=
  rfl

private def outerVertex {m : ℕ} (d : PolygonDiagonal m) :
    Fin (m - (d.hi.val - d.lo.val) + 1) ↪ Fin m where
  toFun k :=
    ⟨if k.val ≤ d.lo.val then k.val else k.val + (d.hi.val - d.lo.val - 1), by
      have := d.lo_add_one_lt_hi
      have := k.isLt
      have := d.hi.isLt
      split_ifs <;> omega⟩
  inj' k₁ k₂ h := by
    have := d.lo_add_one_lt_hi
    have h' := congrArg Fin.val h
    dsimp only at h'
    split_ifs at h' <;> exact Fin.ext (by omega)

@[simp]
private lemma outerVertex_val {m : ℕ} (d : PolygonDiagonal m)
    (k : Fin (m - (d.hi.val - d.lo.val) + 1)) :
    (outerVertex d k).val =
      if k.val ≤ d.lo.val then k.val else k.val + (d.hi.val - d.lo.val - 1) :=
  rfl

private def mapChord {m' m : ℕ} (f : Fin m' ↪ Fin m) (c : PolygonChord m') : PolygonChord m :=
  ⟨c.1.map f, by rw [Sym2.isDiag_map f.injective]; exact c.2⟩

@[simp]
private lemma mapChord_ofNe {m' m : ℕ} (f : Fin m' ↪ Fin m) (u v : Fin m') (h : u ≠ v) :
    mapChord f (polygonChordOfNe u v h) =
      polygonChordOfNe (f u) (f v) (f.injective.ne h) :=
  rfl

private lemma isBoundaryEdge_of_lt {m : ℕ} {u v : Fin m} (h : u < v) :
    IsBoundaryEdge (polygonChordOfNe u v (Fin.ne_of_lt h)) ↔
      u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val + 1 = m) := by
  rw [isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe]
  have huv : u.val < v.val := h
  rw [Nat.min_eq_left huv.le, Nat.max_eq_right huv.le]

private def liftInner {m : ℕ} (d : PolygonDiagonal m)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) : PolygonDiagonal m where
  lo := ⟨e.lo.val + d.lo.val, by
    have := e.lo_add_one_lt_hi; have := e.hi.isLt; have := d.hi.isLt; omega⟩
  hi := ⟨e.hi.val + d.lo.val, by have := e.hi.isLt; have := d.hi.isLt; omega⟩
  lo_add_one_lt_hi := by simp; have := e.lo_add_one_lt_hi; omega
  not_wrap := by
    simp only; rintro ⟨h1, h2⟩; have := d.not_wrap; have := e.hi.isLt; have := d.hi.isLt; omega

private def liftOuter {m : ℕ} (d : PolygonDiagonal m)
    (e : PolygonDiagonal (m - (d.hi.val - d.lo.val) + 1)) : PolygonDiagonal m where
  lo := ⟨if e.lo.val ≤ d.lo.val then e.lo.val else e.lo.val + (d.hi.val - d.lo.val - 1), by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; have := e.hi.isLt
    have := d.hi.isLt; split_ifs <;> omega⟩
  hi := ⟨if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val + (d.hi.val - d.lo.val - 1), by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; have := e.hi.isLt
    have := d.hi.isLt; split_ifs <;> omega⟩
  lo_add_one_lt_hi := by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi; simp only; split_ifs <;> omega
  not_wrap := by
    have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi
    have := e.not_wrap; have := d.not_wrap; have := d.hi.isLt; simp only; split_ifs <;> omega

private lemma liftInner_lo {m : ℕ} (d : PolygonDiagonal m)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) :
    (liftInner d e).lo.val = e.lo.val + d.lo.val := rfl

private lemma liftInner_hi {m : ℕ} (d : PolygonDiagonal m)
    (e : PolygonDiagonal (d.hi.val - d.lo.val + 1)) :
    (liftInner d e).hi.val = e.hi.val + d.lo.val := rfl

private lemma liftOuter_lo {m : ℕ} (d : PolygonDiagonal m)
    (e : PolygonDiagonal (m - (d.hi.val - d.lo.val) + 1)) :
    (liftOuter d e).lo.val =
      if e.lo.val ≤ d.lo.val then e.lo.val else e.lo.val + (d.hi.val - d.lo.val - 1) := rfl

private lemma liftOuter_hi {m : ℕ} (d : PolygonDiagonal m)
    (e : PolygonDiagonal (m - (d.hi.val - d.lo.val) + 1)) :
    (liftOuter d e).hi.val =
      if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val + (d.hi.val - d.lo.val - 1) := rfl

private lemma liftInner_props {m : ℕ} (d : PolygonDiagonal m) :
    Function.Injective (liftInner d) ∧
    (∀ e₁ e₂, (liftInner d e₁).Crosses (liftInner d e₂) ↔ e₁.Crosses e₂) ∧
    (∀ e, liftInner d e ≠ d ∧ ¬ d.Crosses (liftInner d e)) := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e₁ e₂ ↦ ?_, fun e ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [liftInner] at h1 h2; ext <;> omega
  · simp only [PolygonDiagonal.crosses_iff, liftInner]; omega
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    have := e.not_wrap; have := d.lo_add_one_lt_hi; simp only [liftInner] at h1 h2; omega
  · have := e.hi.isLt; simp only [PolygonDiagonal.crosses_iff, liftInner]; omega

private lemma liftOuter_props {m : ℕ} (d : PolygonDiagonal m) :
    Function.Injective (liftOuter d) ∧
    (∀ e₁ e₂, (liftOuter d e₁).Crosses (liftOuter d e₂) ↔ e₁.Crosses e₂) ∧
    (∀ e, liftOuter d e ≠ d ∧ ¬ d.Crosses (liftOuter d e)) := by
  have := d.lo_add_one_lt_hi
  refine ⟨fun e₁ e₂ h ↦ ?_, fun e₁ e₂ ↦ ?_, fun e ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    simp only [liftOuter] at h1 h2; ext <;> split_ifs at h1 h2 <;> omega
  · have := e₁.lo_add_one_lt_hi; have := e₂.lo_add_one_lt_hi
    simp only [PolygonDiagonal.crosses_iff, liftOuter]; split_ifs <;> omega
  · have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    have := e.lo_add_one_lt_hi; simp only [liftOuter] at h1 h2; split_ifs at h1 h2 <;> omega
  · have := e.lo_add_one_lt_hi
    simp only [PolygonDiagonal.crosses_iff, liftOuter]; split_ifs <;> omega

private lemma exists_liftInner_of_bounds {m : ℕ} {d e : PolygonDiagonal m}
    (hne : e ≠ d) (hlo : d.lo.val ≤ e.lo.val) (hhi : e.hi.val ≤ d.hi.val) :
    ∃ e₁, liftInner d e₁ = e := by
  have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
  have he1 := e.lo_add_one_lt_hi; have he2 := e.hi.isLt; have he3 := e.not_wrap
  have hneq : ¬ (e.lo.val = d.lo.val ∧ e.hi.val = d.hi.val) :=
    fun ⟨h1, h2⟩ ↦ hne (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
  exact ⟨⟨⟨e.lo.val - d.lo.val, by omega⟩, ⟨e.hi.val - d.lo.val, by omega⟩,
    by simp; omega, by simp; omega⟩, by ext <;> simp [liftInner] <;> omega⟩

private lemma exists_liftOuter_of_bounds {m : ℕ} {d e : PolygonDiagonal m}
    (hne : e ≠ d) (hlo : e.lo.val ≤ d.lo.val ∨ d.hi.val ≤ e.lo.val)
    (hhi : e.hi.val ≤ d.lo.val ∨ d.hi.val ≤ e.hi.val) :
    ∃ e₂, liftOuter d e₂ = e := by
  have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
  have he1 := e.lo_add_one_lt_hi; have he2 := e.hi.isLt; have he3 := e.not_wrap
  have hneq : ¬ (e.lo.val = d.lo.val ∧ e.hi.val = d.hi.val) :=
    fun ⟨h1, h2⟩ ↦ hne (PolygonDiagonal.ext (Fin.ext h1) (Fin.ext h2))
  exact ⟨⟨⟨if e.lo.val ≤ d.lo.val then e.lo.val else e.lo.val - (d.hi.val - d.lo.val - 1),
      by split_ifs <;> omega⟩,
    ⟨if e.hi.val ≤ d.lo.val then e.hi.val else e.hi.val - (d.hi.val - d.lo.val - 1),
      by split_ifs <;> omega⟩,
    by simp only; split_ifs <;> omega, by simp only; split_ifs <;> omega⟩,
    by ext <;> simp only [liftOuter] <;> split_ifs <;> omega⟩

private lemma isClique_pullback_lift {n m : ℕ} {S : Finset (PolygonDiagonal n)}
    (f : PolygonDiagonal m → PolygonDiagonal n)
    (hinj : Function.Injective f) (hcr : ∀ a b, (f a).Crosses (f b) ↔ a.Crosses b)
    (hcl : (polygonDiagonalGraph n).IsClique (S : Set _)) :
    (polygonDiagonalGraph m).IsClique ((Finset.univ.filter (f · ∈ S) : Finset _) : Set _) :=
  fun e₁ he₁ e₂ he₂ hne ↦
    ⟨hne, fun hc ↦ (hcl (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
      (hinj.ne hne)).2 ((hcr e₁ e₂).mpr hc)⟩

private def splitDiagonalPair {m : ℕ} (d : PolygonDiagonal m) (T : PolygonTriangulation m)
    (hd : d ∈ T.diagonals) :
    PolygonTriangulation (d.hi.val - d.lo.val + 1) ×
      PolygonTriangulation (m - (d.hi.val - d.lo.val) + 1) := by
  let m₁ := d.hi.val - d.lo.val + 1
  let m₂ := m - (d.hi.val - d.lo.val) + 1
  let P₁ : Finset (PolygonDiagonal m₁) := Finset.univ.filter (liftInner d · ∈ T.diagonals.erase d)
  let P₂ : Finset (PolygonDiagonal m₂) := Finset.univ.filter (liftOuter d · ∈ T.diagonals.erase d)
  have hTe := T.isNClique.1.subset (Finset.coe_subset.mpr (Finset.erase_subset d T.diagonals))
  have hcl₁ : (polygonDiagonalGraph m₁).IsClique (P₁ : Set _) :=
    isClique_pullback_lift _ (liftInner_props d).1 (liftInner_props d).2.1 hTe
  have hcl₂ : (polygonDiagonalGraph m₂).IsClique (P₂ : Set _) :=
    isClique_pullback_lift _ (liftOuter_props d).1 (liftOuter_props d).2.1 hTe
  have hsub : T.diagonals.erase d ⊆ P₁.image (liftInner d) ∪ P₂.image (liftOuter d) := by
    intro e he
    have ⟨hed, heT⟩ := Finset.mem_erase.mp he
    have hnc := T.not_crosses_of_mem hd heT
    rw [PolygonDiagonal.crosses_iff] at hnc
    by_cases hin : d.lo.val ≤ e.lo.val ∧ e.hi.val ≤ d.hi.val
    · obtain ⟨e₁, rfl⟩ := exists_liftInner_of_bounds hed hin.1 hin.2
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    · have := d.lo_add_one_lt_hi; have := e.lo_add_one_lt_hi
      obtain ⟨e₂, rfl⟩ := exists_liftOuter_of_bounds hed (by omega) (by omega)
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  have hcard_er : (T.diagonals.erase d).card ≤ P₁.card + P₂.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
  have h1 : P₁.card ≤ m₁ - 3 := card_le_sub_three_of_isClique hcl₁
  have h2 : P₂.card ≤ m₂ - 3 := card_le_sub_three_of_isClique hcl₂
  have hcardT : T.diagonals.card = (T.diagonals.erase d).card + 1 :=
    (Finset.card_erase_add_one hd).symm
  have hTcard : T.diagonals.card = m - 3 := T.card_diagonals
  have hd1 := d.lo_add_one_lt_hi; have hd2 := d.hi.isLt; have hd3 := d.not_wrap
  exact (⟨P₁, ⟨hcl₁, by omega⟩⟩, ⟨P₂, ⟨hcl₂, by omega⟩⟩)

private lemma mem_splitDiagonalPair_fst_iff {m : ℕ} {d : PolygonDiagonal m}
    {T : PolygonTriangulation m} (hd : d ∈ T.diagonals)
    {e₁ : PolygonDiagonal (d.hi.val - d.lo.val + 1)} :
    e₁ ∈ (splitDiagonalPair d T hd).1.diagonals ↔ liftInner d e₁ ∈ T.diagonals := by
  simp [splitDiagonalPair, (liftInner_props d).2.2 e₁ |>.1]

private lemma mem_splitDiagonalPair_snd_iff {m : ℕ} {d : PolygonDiagonal m}
    {T : PolygonTriangulation m} (hd : d ∈ T.diagonals)
    {e₂ : PolygonDiagonal (m - (d.hi.val - d.lo.val) + 1)} :
    e₂ ∈ (splitDiagonalPair d T hd).2.diagonals ↔ liftOuter d e₂ ∈ T.diagonals := by
  simp [splitDiagonalPair, (liftOuter_props d).2.2 e₂ |>.1]

private lemma hasChord_mapChord_inner {m : ℕ} {T : PolygonTriangulation m}
    (d : PolygonDiagonal m) (hd : d ∈ T.diagonals)
    {c₁ : PolygonChord (d.hi.val - d.lo.val + 1)}
    (hc₁ : HasChord (splitDiagonalPair d T hd).1 c₁) :
    HasChord T (mapChord (innerVertex d) c₁) := by
  rcases c₁ with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at hnd
    have hc_eq : (⟨s(u, v), hnd⟩ : PolygonChord _) = polygonChordOfNe u v hnd := rfl
    rw [hc_eq] at hc₁ ⊢
    rcases hc₁ with hb | ⟨e₁, he₁, heq⟩
    · rw [isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe] at hb
      rcases hb with hsucc | ⟨h0, hlast⟩
      · left
        rw [mapChord_ofNe, isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe]
        left
        simp only [innerVertex_val]
        omega
      · right
        refine ⟨d, hd, ?_⟩
        rw [mapChord_ofNe, polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
          polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe]
        simp only [innerVertex_val]
        omega
    · right
      refine ⟨liftInner d e₁, (mem_splitDiagonalPair_fst_iff hd).mp he₁, ?_⟩
      have h1 := congrArg polygonChordLo heq
      have h2 := congrArg polygonChordHi heq
      have he1_lt := e₁.lo_add_one_lt_hi
      simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
        polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
      rw [mapChord_ofNe, polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
        polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe,
        liftInner_lo, liftInner_hi]
      simp only [innerVertex_val]
      omega

private lemma hasChord_mapChord_outer {m : ℕ} {T : PolygonTriangulation m}
    (d : PolygonDiagonal m) (hd : d ∈ T.diagonals)
    {c₂ : PolygonChord (m - (d.hi.val - d.lo.val) + 1)}
    (hc₂ : HasChord (splitDiagonalPair d T hd).2 c₂) :
    HasChord T (mapChord (outerVertex d) c₂) := by
  have hd1 := d.lo_add_one_lt_hi
  have hd2 := d.hi.isLt
  rcases c₂ with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at hnd
    have hc_eq : (⟨s(u, v), hnd⟩ : PolygonChord _) = polygonChordOfNe u v hnd := rfl
    rw [hc_eq] at hc₂ ⊢
    rcases hc₂ with hb | ⟨e₂, he₂, heq⟩
    · rw [isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe] at hb
      rcases hb with hsucc | ⟨h0, hlast⟩
      · by_cases hmid : min u.val v.val = d.lo.val ∧ max u.val v.val = d.lo.val + 1
        · right
          refine ⟨d, hd, ?_⟩
          rw [mapChord_ofNe, polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
            polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe]
          simp only [outerVertex_val]
          split_ifs <;> omega
        · left
          rw [mapChord_ofNe, isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe]
          left
          simp only [outerVertex_val]
          split_ifs <;> omega
      · left
        rw [mapChord_ofNe, isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe]
        right
        simp only [outerVertex_val]
        split_ifs <;> omega
    · right
      refine ⟨liftOuter d e₂, (mem_splitDiagonalPair_snd_iff hd).mp he₂, ?_⟩
      have h1 := congrArg polygonChordLo heq
      have h2 := congrArg polygonChordHi heq
      have he2_lt := e₂.lo_add_one_lt_hi
      simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
        polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
      rw [mapChord_ofNe, polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
        polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe,
        liftOuter_lo, liftOuter_hi]
      simp only [outerVertex_val]
      split_ifs <;> omega

private lemma chord_mem_inner_or_outer {m : ℕ} {T : PolygonTriangulation m}
    (d : PolygonDiagonal m) (hd : d ∈ T.diagonals)
    {i j : Fin m} (hij : i < j)
    (hc : HasChord T (polygonChordOfNe i j (Fin.ne_of_lt hij))) :
    (i = d.lo ∧ j = d.hi) ∨
      (∃ (i₁ j₁ : Fin (d.hi.val - d.lo.val + 1)) (hij₁ : i₁ < j₁),
        innerVertex d i₁ = i ∧ innerVertex d j₁ = j ∧
        HasChord (splitDiagonalPair d T hd).1
          (polygonChordOfNe i₁ j₁ (Fin.ne_of_lt hij₁))) ∨
      (∃ (i₂ j₂ : Fin (m - (d.hi.val - d.lo.val) + 1)) (hij₂ : i₂ < j₂),
        outerVertex d i₂ = i ∧ outerVertex d j₂ = j ∧
        HasChord (splitDiagonalPair d T hd).2
          (polygonChordOfNe i₂ j₂ (Fin.ne_of_lt hij₂))) := by
  have hd1 := d.lo_add_one_lt_hi
  have hd2 := d.hi.isLt
  have hd3 := d.not_wrap
  have hij_val : i.val < j.val := hij
  by_cases h_eq : i.val = d.lo.val ∧ j.val = d.hi.val
  · exact Or.inl ⟨Fin.ext h_eq.1, Fin.ext h_eq.2⟩
  · by_cases hin : d.lo.val ≤ i.val ∧ j.val ≤ d.hi.val
    · right
      left
      let i₁ : Fin (d.hi.val - d.lo.val + 1) := ⟨i.val - d.lo.val, by omega⟩
      let j₁ : Fin (d.hi.val - d.lo.val + 1) := ⟨j.val - d.lo.val, by omega⟩
      have hij₁ : i₁ < j₁ := Fin.lt_def.mpr (by dsimp [i₁, j₁]; omega)
      refine ⟨i₁, j₁, hij₁, Fin.ext (by simp only [innerVertex_val, i₁]; omega),
        Fin.ext (by simp only [innerVertex_val, j₁]; omega), ?_⟩
      rcases hc with hb | ⟨e, he, heq⟩
      · rw [isBoundaryEdge_of_lt hij] at hb
        left
        rw [isBoundaryEdge_of_lt hij₁]
        left
        dsimp [i₁, j₁]
        omega
      · right
        have hed : e ≠ d := by
          intro h
          subst h
          have h1 := congrArg polygonChordLo heq
          have h2 := congrArg polygonChordHi heq
          simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
            polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
          omega
        have h1 := congrArg polygonChordLo heq
        have h2 := congrArg polygonChordHi heq
        have he1 := e.lo_add_one_lt_hi
        simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
          polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
        obtain ⟨e₁, rfl⟩ := exists_liftInner_of_bounds hed (by omega) (by omega)
        refine ⟨e₁, (mem_splitDiagonalPair_fst_iff hd).mpr he, ?_⟩
        rw [polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
          polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe]
        simp only [liftInner_lo, liftInner_hi] at h1 h2
        dsimp [i₁, j₁]
        omega
    · have hout : (i.val ≤ d.lo.val ∨ d.hi.val ≤ i.val) ∧
          (j.val ≤ d.lo.val ∨ d.hi.val ≤ j.val) := by
        rcases hc with hb | ⟨e, he, heq⟩
        · rw [isBoundaryEdge_of_lt hij] at hb
          omega
        · have hnc := T.not_crosses_of_mem he hd
          have h1 := congrArg polygonChordLo heq
          have h2 := congrArg polygonChordHi heq
          have he1 := e.lo_add_one_lt_hi
          simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
            polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
          rw [PolygonDiagonal.crosses_iff] at hnc
          omega
      right
      right
      let i₂ : Fin (m - (d.hi.val - d.lo.val) + 1) :=
        ⟨if i.val ≤ d.lo.val then i.val else i.val - (d.hi.val - d.lo.val - 1),
          by split_ifs <;> omega⟩
      let j₂ : Fin (m - (d.hi.val - d.lo.val) + 1) :=
        ⟨if j.val ≤ d.lo.val then j.val else j.val - (d.hi.val - d.lo.val - 1),
          by split_ifs <;> omega⟩
      have hij₂ : i₂ < j₂ := by
        rw [Fin.lt_def]
        dsimp [i₂, j₂]
        split_ifs <;> omega
      have hi₂ : outerVertex d i₂ = i := by
        ext
        simp only [outerVertex_val, i₂]
        split_ifs <;> omega
      have hj₂ : outerVertex d j₂ = j := by
        ext
        simp only [outerVertex_val, j₂]
        split_ifs <;> omega
      refine ⟨i₂, j₂, hij₂, hi₂, hj₂, ?_⟩
      rcases hc with hb | ⟨e, he, heq⟩
      · rw [isBoundaryEdge_of_lt hij] at hb
        left
        rw [isBoundaryEdge_of_lt hij₂]
        dsimp [i₂, j₂]
        split_ifs <;> omega
      · right
        have hed : e ≠ d := by
          intro h
          subst h
          have h1 := congrArg polygonChordLo heq
          have h2 := congrArg polygonChordHi heq
          simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
            polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
          omega
        have h1 := congrArg polygonChordLo heq
        have h2 := congrArg polygonChordHi heq
        have he1 := e.lo_add_one_lt_hi
        simp only [polygonChordLo_diagonalToChord, polygonChordHi_diagonalToChord,
          polygonChordLo_ofNe, polygonChordHi_ofNe] at h1 h2
        obtain ⟨e₂, rfl⟩ := exists_liftOuter_of_bounds hed (by omega) (by omega)
        refine ⟨e₂, (mem_splitDiagonalPair_snd_iff hd).mpr he, ?_⟩
        rw [polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
          polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe]
        simp only [liftOuter_lo, liftOuter_hi] at h1 h2
        have hij₂_val : i₂.val < j₂.val := hij₂
        rw [Nat.min_eq_left hij_val.le] at h1
        rw [Nat.max_eq_right hij_val.le] at h2
        rw [Nat.min_eq_left hij₂_val.le, Nat.max_eq_right hij₂_val.le]
        dsimp [i₂, j₂]
        split_ifs at h1 h2 ⊢ <;> omega

private def centerReal (h : Horocycle) : ℝ :=
  match h.center with
  | ∞ => 0
  | (r : ℝ) => r

private lemma center_eq_coe_of_ne_infty {h : Horocycle} (hne : h.center ≠ ∞) :
    h.center = ((centerReal h : ℝ) : IdealBoundary) := by
  rcases h with ⟨c, p, hp⟩
  induction c using OnePoint.rec
  · exact absurd rfl hne
  · rfl

private lemma cyclicOrder3_zero_horo_infty {h : Horocycle}
    (hc : CyclicOrder3 ((0 : ℝ) : IdealBoundary) h.center ∞) :
    h.center ≠ ∞ ∧ 0 < centerReal h := by
  rcases h with ⟨c, p, hp⟩
  induction c using OnePoint.rec
  · rw [cyclicOrder3_def] at hc
    exact hc.elim
  · simp only [cyclicOrder3_coe_coe_infty] at hc
    exact ⟨OnePoint.coe_ne_infty _, hc⟩

private lemma cyclicOrder3_horo_zero_infty {h : Horocycle}
    (hc : CyclicOrder3 h.center ((0 : ℝ) : IdealBoundary) ∞) :
    h.center ≠ ∞ ∧ centerReal h < 0 := by
  rcases h with ⟨c, p, hp⟩
  induction c using OnePoint.rec
  · rw [cyclicOrder3_def] at hc
    exact hc.elim
  · simp only [cyclicOrder3_coe_coe_infty] at hc
    exact ⟨OnePoint.coe_ne_infty _, hc⟩

private lemma cyclicOrder3_zero_infty_horo {h : Horocycle}
    (hc : CyclicOrder3 ((0 : ℝ) : IdealBoundary) ∞ h.center) :
    h.center ≠ ∞ ∧ centerReal h < 0 := by
  rcases h with ⟨c, p, hp⟩
  induction c using OnePoint.rec
  · rw [cyclicOrder3_def] at hc
    exact hc.elim
  · simp only [cyclicOrder3_coe_infty_coe] at hc
    exact ⟨OnePoint.coe_ne_infty _, hc⟩

private lemma cyclicOrder3_horo_horo_infty {h₁ h₂ : Horocycle}
    (hc : CyclicOrder3 h₁.center h₂.center ∞) :
    h₁.center ≠ ∞ ∧ h₂.center ≠ ∞ ∧ centerReal h₁ < centerReal h₂ := by
  rcases h₁ with ⟨c₁, p₁, hp₁⟩
  rcases h₂ with ⟨c₂, p₂, hp₂⟩
  induction c₁ using OnePoint.rec <;> induction c₂ using OnePoint.rec
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · simp only [cyclicOrder3_coe_coe_infty] at hc
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _, hc⟩

private lemma cyclicOrder3_infty_horo_horo {h₁ h₂ : Horocycle}
    (hc : CyclicOrder3 ∞ h₁.center h₂.center) :
    h₁.center ≠ ∞ ∧ h₂.center ≠ ∞ ∧ centerReal h₁ < centerReal h₂ := by
  rcases h₁ with ⟨c₁, p₁, hp₁⟩
  rcases h₂ with ⟨c₂, p₂, hp₂⟩
  induction c₁ using OnePoint.rec <;> induction c₂ using OnePoint.rec
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · simp only [cyclicOrder3_infty_coe_coe] at hc
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _, hc⟩

private lemma cyclicOrder3_horo_infty_horo {h₁ h₂ : Horocycle}
    (hc : CyclicOrder3 h₁.center ∞ h₂.center) :
    h₁.center ≠ ∞ ∧ h₂.center ≠ ∞ ∧ centerReal h₂ < centerReal h₁ := by
  rcases h₁ with ⟨c₁, p₁, hp₁⟩
  rcases h₂ with ⟨c₂, p₂, hp₂⟩
  induction c₁ using OnePoint.rec <;> induction c₂ using OnePoint.rec
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · rw [cyclicOrder3_def] at hc; exact hc.elim
  · simp only [cyclicOrder3_coe_infty_coe] at hc
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _, hc⟩

/-- **Realization of arbitrary triangulated $m$-gons**: for every $m \ge 3$, every canonical
triangulation `T : PolygonTriangulation m`, and every positive weight assignment `w` on the
boundary edges and internal diagonals of `T`, there exists `P : IdealPolygon m` realizing all
prescribed $\lambda$-lengths. -/
theorem exists_idealPolygon_of_triangulation {m : ℕ} (hm : 3 ≤ m)
    (T : PolygonTriangulation m) (w : PolygonChord m → ℝ)
    (hw : ∀ c, (IsBoundaryEdge c ∨ ∃ d ∈ T.diagonals, diagonalToChord d = c) → 0 < w c) :
    ∃ P : IdealPolygon m,
      ∀ (i j : Fin m) (hne : i ≠ j),
        (IsBoundaryEdge (polygonChordOfNe i j hne) ∨
          ∃ d ∈ T.diagonals, diagonalToChord d = polygonChordOfNe i j hne) →
          lambdaLength (P.horocycles i) (P.horocycles j) = w (polygonChordOfNe i j hne) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm4
    · have ha : 0 < w (polygonChordOfNe 1 2 (by decide)) :=
        hw _ (Or.inl (isBoundaryEdge_of_succ 1 2 rfl))
      have hb : 0 < w (polygonChordOfNe 0 2 (by decide)) := by
        rw [polygonChordOfNe_comm]
        exact hw _ (Or.inl (isBoundaryEdge_zero_last (by decide)))
      have hc : 0 < w (polygonChordOfNe 0 1 (by decide)) :=
        hw _ (Or.inl (isBoundaryEdge_of_succ 0 1 rfl))
      refine ⟨idealTriangleOfLengths ha hb hc, fun i j hne _ => ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact idealTriangleOfLengths_lambda_01 ha hb hc
      · exact idealTriangleOfLengths_lambda_02 ha hb hc
      · rw [lambdaLength_symm]
        exact (idealTriangleOfLengths_lambda_01 ha hb hc).trans
          (congrArg w (polygonChordOfNe_comm _ _ _))
      · exact absurd rfl hne
      · exact idealTriangleOfLengths_lambda_12 ha hb hc
      · rw [lambdaLength_symm]
        exact (idealTriangleOfLengths_lambda_02 ha hb hc).trans
          (congrArg w (polygonChordOfNe_comm _ _ _))
      · rw [lambdaLength_symm]
        exact (idealTriangleOfLengths_lambda_12 ha hb hc).trans
          (congrArg w (polygonChordOfNe_comm _ _ _))
      · exact absurd rfl hne
    · have hcard : 0 < T.diagonals.card := by
        rw [T.card_diagonals]
        omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hcard
      have hd1 := d.lo_add_one_lt_hi
      have hd2 := d.hi.isLt
      have hd3 := d.not_wrap
      let m₁ := d.hi.val - d.lo.val + 1
      let m₂ := m - (d.hi.val - d.lo.val) + 1
      have hm₁_ge : 3 ≤ m₁ := by omega
      have hm₁_lt : m₁ < m := by omega
      have hm₂_ge : 3 ≤ m₂ := by omega
      have hm₂_lt : m₂ < m := by omega
      let T₁ := (splitDiagonalPair d T hd).1
      let T₂ := (splitDiagonalPair d T hd).2
      obtain ⟨P₁, hP₁⟩ := ih m₁ hm₁_lt hm₁_ge T₁ (fun c => w (mapChord (innerVertex d) c))
        (fun c hc => hw _ (hasChord_mapChord_inner d hd hc))
      obtain ⟨P₂, hP₂⟩ := ih m₂ hm₂_lt hm₂_ge T₂ (fun c => w (mapChord (outerVertex d) c))
        (fun c hc => hw _ (hasChord_mapChord_outer d hd hc))
      let L : ℝ := w (diagonalToChord d)
      have hL_pos : 0 < L := hw _ (Or.inr ⟨d, hd, rfl⟩)
      let i₀ : Fin m₁ := ⟨0, by omega⟩
      let i₁ : Fin m₁ := ⟨m₁ - 1, by omega⟩
      have hi01 : i₁ ≠ i₀ := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [i₀, i₁, m₁]; omega))
      have hlen₁ : lambdaLength (P₁.horocycles i₁) (P₁.horocycles i₀) = L := by
        have hch : HasChord T₁ (polygonChordOfNe i₁ i₀ hi01) := by
          left
          rw [isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe]
          right
          dsimp [i₀, i₁, m₁]
          omega
        rw [hP₁ i₁ i₀ hi01 hch, mapChord_ofNe]
        congr 1
        rw [polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
          polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe]
        simp only [innerVertex_val, i₀, i₁, m₁]
        omega
      obtain ⟨g₁, hg₁_inf, hg₁_zero⟩ :=
        exists_sl2R_standardize_pair (P₁.injective_centers.ne hi01)
      let Q₁ : IdealPolygon m₁ := g₁ • P₁
      let j₀ : Fin m₂ := ⟨d.lo.val, by omega⟩
      let j₁ : Fin m₂ := ⟨d.lo.val + 1, by omega⟩
      have hj01 : j₁ ≠ j₀ := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [j₀, j₁]; omega))
      have hlen₂ : lambdaLength (P₂.horocycles j₁) (P₂.horocycles j₀) = L := by
        have hch : HasChord T₂ (polygonChordOfNe j₁ j₀ hj01) := by
          left
          rw [isBoundaryEdge_iff, polygonChordLo_ofNe, polygonChordHi_ofNe]
          left
          dsimp [j₀, j₁]
          omega
        rw [hP₂ j₁ j₀ hj01 hch, mapChord_ofNe]
        congr 1
        rw [polygonChord_eq_iff_lo_hi, polygonChordLo_diagonalToChord,
          polygonChordHi_diagonalToChord, polygonChordLo_ofNe, polygonChordHi_ofNe]
        simp only [outerVertex_val, j₀, j₁]
        split_ifs <;> omega
      obtain ⟨g₂, hg₂_inf, hg₂_zero⟩ :=
        exists_sl2R_standardize_pair (P₂.injective_centers.ne hj01)
      let Q₂ : IdealPolygon m₂ := g₂ • P₂
      let horo : Fin m → Horocycle := fun i =>
        if h : d.lo.val ≤ i.val ∧ i.val ≤ d.hi.val then
          Q₁.horocycles ⟨i.val - d.lo.val, by omega⟩
        else
          Q₂.horocycles ⟨if i.val ≤ d.lo.val then i.val else i.val - (d.hi.val - d.lo.val - 1),
            by split_ifs <;> omega⟩
      have hQ1_i1 : Q₁.horocycles i₁ = ⟨∞, 1, zero_lt_one⟩ := by
        simpa only [Q₁, IdealPolygon.horocycles_smul] using hg₁_inf
      have hQ1_i0 : Q₁.horocycles i₀ =
          ⟨((0 : ℝ) : IdealBoundary), 1 / L ^ 2, by positivity⟩ := by
        rw [show Q₁.horocycles i₀ = g₁ • P₁.horocycles i₀ from IdealPolygon.horocycles_smul _ _ _,
          hg₁_zero]
        exact Horocycle.ext rfl (by dsimp only; rw [hlen₁])
      have hQ2_j1 : Q₂.horocycles j₁ = ⟨∞, 1, zero_lt_one⟩ := by
        simpa only [Q₂, IdealPolygon.horocycles_smul] using hg₂_inf
      have hQ2_j0 : Q₂.horocycles j₀ =
          ⟨((0 : ℝ) : IdealBoundary), 1 / L ^ 2, by positivity⟩ := by
        rw [show Q₂.horocycles j₀ = g₂ • P₂.horocycles j₀ from IdealPolygon.horocycles_smul _ _ _,
          hg₂_zero]
        exact Horocycle.ext rfl (by dsimp only; rw [hlen₂])
      have h_inner : ∀ k : Fin m₁, horo (innerVertex d k) = Q₁.horocycles k := by
        intro k
        have hk := k.isLt
        have hcond : d.lo.val ≤ (innerVertex d k).val ∧ (innerVertex d k).val ≤ d.hi.val := by
          simp only [innerVertex_val]
          omega
        dsimp only [horo]
        split_ifs
        congr 1
        ext
        simp only [innerVertex_val]
        omega
      have h_outer : ∀ k : Fin m₂, horo (outerVertex d k) = Q₂.horocycles k := by
        intro k
        have hk := k.isLt
        rcases lt_trichotomy k.val d.lo.val with hlt | heq | hgt
        · have hcond : ¬(d.lo.val ≤ (outerVertex d k).val ∧
              (outerVertex d k).val ≤ d.hi.val) := by
            simp only [outerVertex_val, hlt.le, ↓reduceIte]
            omega
          simp only [horo, hcond, ↓reduceDIte]
          congr 1
          ext
          simp only [outerVertex_val, hlt.le, ↓reduceIte]
        · have hk0 : k = j₀ := Fin.ext heq
          subst hk0
          have hlo : outerVertex d j₀ = d.lo := by
            ext
            simp [outerVertex_val, j₀]
          have hlo_inner : d.lo = innerVertex d i₀ := by
            ext
            simp [innerVertex_val, i₀]
          rw [hlo, hlo_inner, h_inner i₀, hQ1_i0, hQ2_j0]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
          · have hk1 : k = j₁ := Fin.ext heq1.symm
            subst hk1
            have hhi : outerVertex d j₁ = d.hi := by
              ext
              simp only [outerVertex_val, j₁]
              split_ifs <;> omega
            have hhi_inner : d.hi = innerVertex d i₁ := by
              ext
              simp only [innerVertex_val, i₁, m₁]
              omega
            rw [hhi, hhi_inner, h_inner i₁, hQ1_i1, hQ2_j1]
          · have hnotle : ¬(k.val ≤ d.lo.val) := by omega
            have hcond : ¬(d.lo.val ≤ (outerVertex d k).val ∧
                (outerVertex d k).val ≤ d.hi.val) := by
              simp only [outerVertex_val, hnotle, ↓reduceIte]
              omega
            simp only [horo, hcond, ↓reduceDIte]
            congr 1
            ext
            simp only [outerVertex_val, hnotle, ↓reduceIte]
            split_ifs <;> omega
      have h_hi_inf : (horo d.hi).center = ∞ := by
        have hhi_inner : d.hi = innerVertex d i₁ := by
          ext; simp [innerVertex_val, i₁, m₁]; omega
        rw [hhi_inner, h_inner i₁, hQ1_i1]
      have h_lo_zero : (horo d.lo).center = ((0 : ℝ) : IdealBoundary) := by
        have hlo_inner : d.lo = innerVertex d i₀ := by
          ext; simp [innerVertex_val, i₀]
        rw [hlo_inner, h_inner i₀, hQ1_i0]
      have h_mid_pos : ∀ v : Fin m, d.lo < v → v < d.hi →
          (horo v).center ≠ ∞ ∧ 0 < centerReal (horo v) := by
        intro v hlv hvh
        have hv_lt := v.isLt
        let k : Fin m₁ := ⟨v.val - d.lo.val, by omega⟩
        have hv_eq : innerVertex d k = v := by ext; simp only [innerVertex_val, k]; omega
        have hk0 : i₀ < k := Fin.lt_def.mpr (by dsimp [i₀, k]; omega)
        have hk1 : k < i₁ := Fin.lt_def.mpr (by dsimp [i₁, k, m₁]; omega)
        have hcyc := Q₁.cyclic_centers i₀ k i₁ hk0 hk1
        have hc0 : (Q₁.horocycles i₀).center = ((0 : ℝ) : IdealBoundary) := by
          rw [hQ1_i0]
        have hc1 : (Q₁.horocycles i₁).center = ∞ := by
          rw [hQ1_i1]
        rw [hc0, hc1] at hcyc
        rw [← hv_eq, h_inner k]
        exact cyclicOrder3_zero_horo_infty hcyc
      have h_left_neg : ∀ v : Fin m, v < d.lo →
          (horo v).center ≠ ∞ ∧ centerReal (horo v) < 0 := by
        intro v hvl
        have hv_lt := v.isLt
        let k : Fin m₂ := ⟨v.val, by omega⟩
        have hv_eq : outerVertex d k = v := by
          ext; simp only [outerVertex_val, k]; split_ifs <;> omega
        have hkj0 : k < j₀ := Fin.lt_def.mpr (by dsimp [j₀, k]; omega)
        have hj01' : j₀ < j₁ := Fin.lt_def.mpr (by dsimp [j₀, j₁]; omega)
        have hcyc := Q₂.cyclic_centers k j₀ j₁ hkj0 hj01'
        have hc0 : (Q₂.horocycles j₀).center = ((0 : ℝ) : IdealBoundary) := by
          rw [hQ2_j0]
        have hc1 : (Q₂.horocycles j₁).center = ∞ := by
          rw [hQ2_j1]
        rw [hc0, hc1] at hcyc
        rw [← hv_eq, h_outer k]
        exact cyclicOrder3_horo_zero_infty hcyc
      have h_right_neg : ∀ v : Fin m, d.hi < v →
          (horo v).center ≠ ∞ ∧ centerReal (horo v) < 0 := by
        intro v hhv
        have hv_lt := v.isLt
        let k : Fin m₂ := ⟨v.val - (d.hi.val - d.lo.val - 1), by omega⟩
        have hv_eq : outerVertex d k = v := by
          ext; simp only [outerVertex_val, k]; split_ifs <;> omega
        have hj01' : j₀ < j₁ := Fin.lt_def.mpr (by dsimp [j₀, j₁]; omega)
        have hj1k : j₁ < k := Fin.lt_def.mpr (by dsimp [j₁, k]; omega)
        have hcyc := Q₂.cyclic_centers j₀ j₁ k hj01' hj1k
        have hc0 : (Q₂.horocycles j₀).center = ((0 : ℝ) : IdealBoundary) := by
          rw [hQ2_j0]
        have hc1 : (Q₂.horocycles j₁).center = ∞ := by
          rw [hQ2_j1]
        rw [hc0, hc1] at hcyc
        rw [← hv_eq, h_outer k]
        exact cyclicOrder3_zero_infty_horo hcyc
      have h_ne_hi : ∀ v : Fin m, v ≠ d.hi → (horo v).center ≠ ∞ := by
        intro v hvh
        rcases lt_or_gt_of_ne hvh with hlt | hgt
        · rcases lt_trichotomy v d.lo with hvl | rfl | hlv
          · exact (h_left_neg v hvl).1
          · rw [h_lo_zero]; exact OnePoint.coe_ne_infty _
          · exact (h_mid_pos v hlv hlt).1
        · exact (h_right_neg v hgt).1
      have h_same_side : ∀ u v : Fin m, u < v → (v < d.hi ∨ d.hi < u) →
          centerReal (horo u) < centerReal (horo v) := by
        intro u v huv hside
        have hu_lt := u.isLt
        have hv_lt := v.isLt
        rcases hside with hvh | hu
        · by_cases hv_le : v ≤ d.lo
          · let ku : Fin m₂ := ⟨u.val, by omega⟩
            let kv : Fin m₂ := ⟨v.val, by omega⟩
            have hu_eq : outerVertex d ku = u := by
              ext; simp only [outerVertex_val, ku]; split_ifs <;> omega
            have hv_eq : outerVertex d kv = v := by
              ext; simp only [outerVertex_val, kv]; split_ifs <;> omega
            have hkuv : ku < kv := Fin.lt_def.mpr (by dsimp [ku, kv]; omega)
            have hkv1 : kv < j₁ := Fin.lt_def.mpr (by dsimp [kv, j₁]; omega)
            have hcyc := Q₂.cyclic_centers ku kv j₁ hkuv hkv1
            have hc1 : (Q₂.horocycles j₁).center = ∞ := by rw [hQ2_j1]
            rw [hc1, ← h_outer ku, ← h_outer kv, hu_eq, hv_eq] at hcyc
            exact (cyclicOrder3_horo_horo_infty hcyc).2.2
          · push Not at hv_le
            rcases lt_trichotomy u d.lo with hul | rfl | hlu
            · exact (h_left_neg u hul).2.trans (h_mid_pos v hv_le hvh).2
            · have h0 : centerReal (horo d.lo) = 0 := by
                have hlo_inner : d.lo = innerVertex d i₀ := by ext; simp [innerVertex_val, i₀]
                rw [hlo_inner, h_inner i₀, hQ1_i0]; rfl
              rw [h0]
              exact (h_mid_pos v hv_le hvh).2
            · let ku : Fin m₁ := ⟨u.val - d.lo.val, by omega⟩
              let kv : Fin m₁ := ⟨v.val - d.lo.val, by omega⟩
              have hu_eq : innerVertex d ku = u := by ext; simp only [innerVertex_val, ku]; omega
              have hv_eq : innerVertex d kv = v := by ext; simp only [innerVertex_val, kv]; omega
              have hkuv : ku < kv := Fin.lt_def.mpr (by dsimp [ku, kv]; omega)
              have hkv1 : kv < i₁ := Fin.lt_def.mpr (by dsimp [kv, i₁, m₁]; omega)
              have hcyc := Q₁.cyclic_centers ku kv i₁ hkuv hkv1
              have hc1 : (Q₁.horocycles i₁).center = ∞ := by rw [hQ1_i1]
              rw [hc1, ← h_inner ku, ← h_inner kv, hu_eq, hv_eq] at hcyc
              exact (cyclicOrder3_horo_horo_infty hcyc).2.2
        · let ku : Fin m₂ := ⟨u.val - (d.hi.val - d.lo.val - 1), by omega⟩
          let kv : Fin m₂ := ⟨v.val - (d.hi.val - d.lo.val - 1), by omega⟩
          have hu_eq : outerVertex d ku = u := by
            ext; simp only [outerVertex_val, ku]; split_ifs <;> omega
          have hv_eq : outerVertex d kv = v := by
            ext; simp only [outerVertex_val, kv]; split_ifs <;> omega
          have hj1u : j₁ < ku := Fin.lt_def.mpr (by dsimp [j₁, ku]; omega)
          have hkuv : ku < kv := Fin.lt_def.mpr (by dsimp [ku, kv]; omega)
          have hcyc := Q₂.cyclic_centers j₁ ku kv hj1u hkuv
          have hc1 : (Q₂.horocycles j₁).center = ∞ := by rw [hQ2_j1]
          rw [hc1, ← h_outer ku, ← h_outer kv, hu_eq, hv_eq] at hcyc
          exact (cyclicOrder3_infty_horo_horo hcyc).2.2
      have h_opp_side : ∀ u v : Fin m, u < d.hi → d.hi < v →
          centerReal (horo v) < centerReal (horo u) := by
        intro u v huh hhv
        have hu_lt := u.isLt
        have hv_lt := v.isLt
        by_cases hu_le : u ≤ d.lo
        · let ku : Fin m₂ := ⟨u.val, by omega⟩
          let kv : Fin m₂ := ⟨v.val - (d.hi.val - d.lo.val - 1), by omega⟩
          have hu_eq : outerVertex d ku = u := by
            ext; simp only [outerVertex_val, ku]; split_ifs <;> omega
          have hv_eq : outerVertex d kv = v := by
            ext; simp only [outerVertex_val, kv]; split_ifs <;> omega
          have hkuj1 : ku < j₁ := Fin.lt_def.mpr (by dsimp [ku, j₁]; omega)
          have hj1kv : j₁ < kv := Fin.lt_def.mpr (by dsimp [j₁, kv]; omega)
          have hcyc := Q₂.cyclic_centers ku j₁ kv hkuj1 hj1kv
          have hc1 : (Q₂.horocycles j₁).center = ∞ := by rw [hQ2_j1]
          rw [hc1, ← h_outer ku, ← h_outer kv, hu_eq, hv_eq] at hcyc
          exact (cyclicOrder3_horo_infty_horo hcyc).2.2
        · push Not at hu_le
          exact (h_right_neg v hhv).2.trans (h_mid_pos u hu_le huh).2
      let P : IdealPolygon m :=
        { horocycles := horo
          injective_centers := by
            intro u v huv
            dsimp only at huv
            by_contra hne
            rcases eq_or_ne u d.hi with rfl | hu_ne
            · rw [h_hi_inf] at huv
              exact h_ne_hi v (Ne.symm hne) huv.symm
            · rcases eq_or_ne v d.hi with rfl | hv_ne
              · rw [h_hi_inf] at huv
                exact h_ne_hi u hu_ne huv
              · rw [center_eq_coe_of_ne_infty (h_ne_hi u hu_ne),
                  center_eq_coe_of_ne_infty (h_ne_hi v hv_ne), OnePoint.coe_eq_coe] at huv
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · rcases lt_trichotomy v d.hi with hvh | hv_eq | hhv
                  · exact (h_same_side u v hlt (Or.inl hvh)).ne huv
                  · exact hv_ne hv_eq
                  · rcases lt_trichotomy u d.hi with huh | hu_eq | hhu
                    · exact (h_opp_side u v huh hhv).ne huv.symm
                    · exact hu_ne hu_eq
                    · exact (h_same_side u v hlt (Or.inr hhu)).ne huv
                · rcases lt_trichotomy u d.hi with huh | hu_eq | hhu
                  · exact (h_same_side v u hgt (Or.inl huh)).ne huv.symm
                  · exact hu_ne hu_eq
                  · rcases lt_trichotomy v d.hi with hvh | hv_eq | hhv
                    · exact (h_opp_side v u hvh hhu).ne huv
                    · exact hv_ne hv_eq
                    · exact (h_same_side v u hgt (Or.inr hhv)).ne huv.symm
          cyclic_centers := by
            intro a b c hab hbc
            rcases lt_trichotomy a d.hi with ha | rfl | ha
            · rcases lt_trichotomy b d.hi with hb | rfl | hb
              · rcases lt_trichotomy c d.hi with hc | rfl | hc
                · rw [center_eq_coe_of_ne_infty (h_ne_hi a ha.ne),
                    center_eq_coe_of_ne_infty (h_ne_hi b hb.ne),
                    center_eq_coe_of_ne_infty (h_ne_hi c hc.ne),
                    cyclicOrder3_coe_coe_coe]
                  exact Or.inl ⟨h_same_side a b hab (Or.inl hb),
                    h_same_side b c hbc (Or.inl hc)⟩
                · rw [center_eq_coe_of_ne_infty (h_ne_hi a ha.ne),
                    center_eq_coe_of_ne_infty (h_ne_hi b hb.ne),
                    h_hi_inf, cyclicOrder3_coe_coe_infty]
                  exact h_same_side a b hab (Or.inl hb)
                · rw [center_eq_coe_of_ne_infty (h_ne_hi a ha.ne),
                    center_eq_coe_of_ne_infty (h_ne_hi b hb.ne),
                    center_eq_coe_of_ne_infty (h_ne_hi c hc.ne'),
                    cyclicOrder3_coe_coe_coe]
                  exact Or.inr (Or.inr ⟨h_opp_side a c ha hc,
                    h_same_side a b hab (Or.inl hb)⟩)
              · have hc : d.hi < c := hbc
                rw [center_eq_coe_of_ne_infty (h_ne_hi a ha.ne), h_hi_inf,
                  center_eq_coe_of_ne_infty (h_ne_hi c hc.ne'),
                  cyclicOrder3_coe_infty_coe]
                exact h_opp_side a c ha hc
              · have hc : d.hi < c := hb.trans hbc
                rw [center_eq_coe_of_ne_infty (h_ne_hi a ha.ne),
                  center_eq_coe_of_ne_infty (h_ne_hi b hb.ne'),
                  center_eq_coe_of_ne_infty (h_ne_hi c hc.ne'),
                  cyclicOrder3_coe_coe_coe]
                exact Or.inr (Or.inl ⟨h_same_side b c hbc (Or.inr hb),
                  h_opp_side a c ha hc⟩)
            · have hb : d.hi < b := hab
              have hc : d.hi < c := hab.trans hbc
              rw [h_hi_inf, center_eq_coe_of_ne_infty (h_ne_hi b hb.ne'),
                center_eq_coe_of_ne_infty (h_ne_hi c hc.ne'),
                cyclicOrder3_infty_coe_coe]
              exact h_same_side b c hbc (Or.inr hb)
            · have hb : d.hi < b := ha.trans hab
              have hc : d.hi < c := hb.trans hbc
              rw [center_eq_coe_of_ne_infty (h_ne_hi a ha.ne'),
                center_eq_coe_of_ne_infty (h_ne_hi b hb.ne'),
                center_eq_coe_of_ne_infty (h_ne_hi c hc.ne'),
                cyclicOrder3_coe_coe_coe]
              exact Or.inl ⟨h_same_side a b hab (Or.inr ha),
                h_same_side b c hbc (Or.inr hb)⟩ }
      refine ⟨P, fun i j hne hc => ?_⟩
      have h_of_lt : ∀ (u v : Fin m) (huv : u < v),
          HasChord T (polygonChordOfNe u v (Fin.ne_of_lt huv)) →
          lambdaLength (P.horocycles u) (P.horocycles v) =
            w (polygonChordOfNe u v (Fin.ne_of_lt huv)) := by
        intro u v huv hcu
        rcases chord_mem_inner_or_outer d hd huv hcu with
          ⟨rfl, rfl⟩ | ⟨i₁, j₁, hij₁, rfl, rfl, hci₁⟩ | ⟨i₂, j₂, hij₂, rfl, rfl, hci₂⟩
        · have hlo_inner : d.lo = innerVertex d i₀ := by ext; simp [innerVertex_val, i₀]
          have hhi_inner : d.hi = innerVertex d i₁ := by
            ext; simp [innerVertex_val, i₁, m₁]; omega
          calc lambdaLength (P.horocycles d.lo) (P.horocycles d.hi)
              = lambdaLength (horo (innerVertex d i₀)) (horo (innerVertex d i₁)) :=
                  congrArg₂ (fun a b => lambdaLength (horo a) (horo b)) hlo_inner hhi_inner
            _ = lambdaLength (Q₁.horocycles i₀) (Q₁.horocycles i₁) := by
                  rw [h_inner i₀, h_inner i₁]
            _ = lambdaLength (P₁.horocycles i₁) (P₁.horocycles i₀) := by
                  dsimp only [Q₁]
                  rw [lambdaLength_symm, P₁.lambdaLength_smul]
            _ = L := hlen₁
            _ = w (polygonChordOfNe d.lo d.hi (Fin.ne_of_lt huv)) := rfl
        · change lambdaLength (horo (innerVertex d i₁)) (horo (innerVertex d j₁)) = _
          rw [h_inner i₁, h_inner j₁]
          dsimp only [Q₁]
          rw [P₁.lambdaLength_smul, hP₁ i₁ j₁ (Fin.ne_of_lt hij₁) hci₁, mapChord_ofNe]
        · change lambdaLength (horo (outerVertex d i₂)) (horo (outerVertex d j₂)) = _
          rw [h_outer i₂, h_outer j₂]
          dsimp only [Q₂]
          rw [P₂.lambdaLength_smul, hP₂ i₂ j₂ (Fin.ne_of_lt hij₂) hci₂, mapChord_ofNe]
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact h_of_lt i j hij hc
      · rw [lambdaLength_symm, polygonChordOfNe_comm]
        rw [polygonChordOfNe_comm] at hc
        exact h_of_lt j i hji hc

/-- Explicit realization of an ideal hyperbolic quadrilateral `ABCD` with prescribed positive
boundary $\lambda$-lengths `(a, b, c, d)` and diagonal $\lambda$-lengths `(x, y)` satisfying
$ac + bd = xy$. -/
noncomputable def idealQuadOfPtolemy {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (_hy : 0 < y)
    (hpt : a * c + b * d = x * y) : IdealPolygon 4 where
  horocycles
    | ⟨0, _⟩ => ⟨∞, 1, zero_lt_one⟩
    | ⟨1, _⟩ => ⟨((0 : ℝ) : IdealBoundary), 1 / a ^ 2, by positivity⟩
    | ⟨2, _⟩ => ⟨((b / (a * x) : ℝ) : IdealBoundary), 1 / x ^ 2, by positivity⟩
    | ⟨3, _⟩ => ⟨((y / (a * d) : ℝ) : IdealBoundary), 1 / d ^ 2, by positivity⟩
  injective_centers := by
    have h12 : (0 : ℝ) < b / (a * x) := by positivity
    have h23 : b / (a * x) < y / (a * d) := by
      have hdiff : y / (a * d) - b / (a * x) = c / (x * d) := by
        field_simp [ha.ne', hx.ne', hd.ne']
        linear_combination -hpt
      linarith [show 0 < c / (x * d) by positivity]
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty,
        OnePoint.coe_eq_coe] at h ⊢ <;>
      linarith
  cyclic_centers := by
    have h12 : (0 : ℝ) < b / (a * x) := by positivity
    have h23 : b / (a * x) < y / (a * d) := by
      have hdiff : y / (a * d) - b / (a * x) = c / (x * d) := by
        field_simp [ha.ne', hx.ne', hd.ne']
        linear_combination -hpt
      linarith [show 0 < c / (x * d) by positivity]
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.reduceFinMk, cyclicOrder3_infty_coe_coe,
        cyclicOrder3_coe_coe_coe] at hij hjk ⊢ <;>
      first | linarith | exact Or.inl ⟨by linarith, by linarith⟩ | omega

@[simp]
private lemma idealQuadOfPtolemy_horocycle_0 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    (idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 0 = ⟨∞, 1, zero_lt_one⟩ :=
  rfl

@[simp]
private lemma idealQuadOfPtolemy_horocycle_1 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    (idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 1 =
      ⟨((0 : ℝ) : IdealBoundary), 1 / a ^ 2, by positivity⟩ :=
  rfl

@[simp]
private lemma idealQuadOfPtolemy_horocycle_2 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    (idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 2 =
      ⟨((b / (a * x) : ℝ) : IdealBoundary), 1 / x ^ 2, by positivity⟩ :=
  rfl

@[simp]
private lemma idealQuadOfPtolemy_horocycle_3 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    (idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 3 =
      ⟨((y / (a * d) : ℝ) : IdealBoundary), 1 / d ^ 2, by positivity⟩ :=
  rfl

/-- Boundary edge `(0, 1)` of `idealQuadOfPtolemy` has $\lambda$-length $a$. -/
theorem idealQuadOfPtolemy_lambda_01 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    lambdaLength ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 0)
      ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 1) = a := by
  rw [idealQuadOfPtolemy_horocycle_0, idealQuadOfPtolemy_horocycle_1,
    lambdaLength_infty_coe, one_div_one_div, Real.sqrt_sq ha.le]

/-- Boundary edge `(1, 2)` of `idealQuadOfPtolemy` has $\lambda$-length $b$. -/
theorem idealQuadOfPtolemy_lambda_12 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    lambdaLength ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 1)
      ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 2) = b := by
  rw [idealQuadOfPtolemy_horocycle_1, idealQuadOfPtolemy_horocycle_2]
  have hr : (0 : ℝ) ≠ b / (a * x) := (by positivity : (0 : ℝ) < b / (a * x)).ne
  rw [lambdaLength_coe_coe _ _ hr, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hprod : (1 / a ^ 2) * (1 / x ^ 2) = (1 / (a * x)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp [ha.ne', hx.ne']

/-- Boundary edge `(2, 3)` of `idealQuadOfPtolemy` has $\lambda$-length $c$. -/
theorem idealQuadOfPtolemy_lambda_23 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    lambdaLength ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 2)
      ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 3) = c := by
  rw [idealQuadOfPtolemy_horocycle_2, idealQuadOfPtolemy_horocycle_3]
  have hdiff : b / (a * x) - y / (a * d) = -(c / (x * d)) := by
    field_simp [ha.ne', hx.ne', hd.ne']
    linear_combination hpt
  have hr : b / (a * x) ≠ y / (a * d) := by
    intro hEq
    have h0 : -(c / (x * d)) = 0 := by rw [← hdiff, hEq, sub_self]
    linarith [show 0 < c / (x * d) by positivity]
  rw [lambdaLength_coe_coe _ _ hr, hdiff, abs_neg, abs_of_pos (by positivity)]
  have hprod : (1 / x ^ 2) * (1 / d ^ 2) = (1 / (x * d)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp [hx.ne', hd.ne']

/-- Boundary edge `(3, 0)` of `idealQuadOfPtolemy` has $\lambda$-length $d$. -/
theorem idealQuadOfPtolemy_lambda_30 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    lambdaLength ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 3)
      ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 0) = d := by
  rw [idealQuadOfPtolemy_horocycle_3, idealQuadOfPtolemy_horocycle_0,
    lambdaLength_coe_infty, one_div_one_div, Real.sqrt_sq hd.le]

/-- Diagonal `(0, 2)` of `idealQuadOfPtolemy` has $\lambda$-length $x$. -/
theorem idealQuadOfPtolemy_lambda_02 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    lambdaLength ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 0)
      ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 2) = x := by
  rw [idealQuadOfPtolemy_horocycle_0, idealQuadOfPtolemy_horocycle_2,
    lambdaLength_infty_coe, one_div_one_div, Real.sqrt_sq hx.le]

/-- Opposite diagonal `(1, 3)` of `idealQuadOfPtolemy` has $\lambda$-length $y$ via
`hyperbolic_ptolemy`. -/
theorem idealQuadOfPtolemy_lambda_13 {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hpt : a * c + b * d = x * y) :
    lambdaLength ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 1)
      ((idealQuadOfPtolemy ha hb hc hd hx hy hpt).horocycles 3) = y := by
  let P := idealQuadOfPtolemy ha hb hc hd hx hy hpt
  have h := hyperbolic_ptolemy
    (P.cyclicOrder4 (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3))
  rw [idealQuadOfPtolemy_lambda_01, idealQuadOfPtolemy_lambda_23,
    idealQuadOfPtolemy_lambda_12, idealQuadOfPtolemy_lambda_30,
    idealQuadOfPtolemy_lambda_02, hpt] at h
  exact mul_left_cancel₀ hx.ne' h.symm

end TriangulatedPolygonsAndQuadrilaterals

/-! ### Ideal pentagon and geometric proof of Lemma `\ref{lm1}` -/

section IdealPentagonAndLemma1

/-- Explicit realization of an ideal hyperbolic pentagon with boundary $\lambda$-lengths
$\lambda_{01} = a$, $\lambda_{12} = b$, $\lambda_{23} = c$, $\lambda_{34} = d$,
$\lambda_{40} = e$, and diagonal $\lambda$-lengths $\lambda_{02} = x$, $\lambda_{03} = y$,
obtained by gluing three ideal triangles along the diagonals $(0, 2)$ and $(0, 3)$ with
vertex $0$ at $\infty$. -/
noncomputable def idealPentagonOfLengths {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    IdealPolygon 5 where
  horocycles
    | ⟨0, _⟩ => ⟨∞, 1, zero_lt_one⟩
    | ⟨1, _⟩ => ⟨((0 : ℝ) : IdealBoundary), 1 / a ^ 2, by positivity⟩
    | ⟨2, _⟩ => ⟨((b / (a * x) : ℝ) : IdealBoundary), 1 / x ^ 2, by positivity⟩
    | ⟨3, _⟩ => ⟨((b / (a * x) + c / (x * y) : ℝ) : IdealBoundary), 1 / y ^ 2, by positivity⟩
    | ⟨4, _⟩ => ⟨((b / (a * x) + c / (x * y) + d / (y * e) : ℝ) : IdealBoundary),
        1 / e ^ 2, by positivity⟩
  injective_centers := by
    have h12 : (0 : ℝ) < b / (a * x) := by positivity
    have h23 : b / (a * x) < b / (a * x) + c / (x * y) := by
      linarith [show 0 < c / (x * y) by positivity]
    have h34 : b / (a * x) + c / (x * y) < b / (a * x) + c / (x * y) + d / (y * e) := by
      linarith [show 0 < d / (y * e) by positivity]
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty,
        OnePoint.coe_eq_coe] at h ⊢ <;>
      linarith
  cyclic_centers := by
    have h12 : (0 : ℝ) < b / (a * x) := by positivity
    have h23 : b / (a * x) < b / (a * x) + c / (x * y) := by
      linarith [show 0 < c / (x * y) by positivity]
    have h34 : b / (a * x) + c / (x * y) < b / (a * x) + c / (x * y) + d / (y * e) := by
      linarith [show 0 < d / (y * e) by positivity]
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.reduceFinMk, cyclicOrder3_infty_coe_coe,
        cyclicOrder3_coe_coe_coe] at hij hjk ⊢ <;>
      first | linarith | exact Or.inl ⟨by linarith, by linarith⟩ | omega

@[simp]
private lemma idealPentagonOfLengths_horocycle_0 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    (idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 0 = ⟨∞, 1, zero_lt_one⟩ :=
  rfl

@[simp]
private lemma idealPentagonOfLengths_horocycle_1 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    (idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 1 =
      ⟨((0 : ℝ) : IdealBoundary), 1 / a ^ 2, by positivity⟩ :=
  rfl

@[simp]
private lemma idealPentagonOfLengths_horocycle_2 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    (idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 2 =
      ⟨((b / (a * x) : ℝ) : IdealBoundary), 1 / x ^ 2, by positivity⟩ :=
  rfl

@[simp]
private lemma idealPentagonOfLengths_horocycle_3 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    (idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 3 =
      ⟨((b / (a * x) + c / (x * y) : ℝ) : IdealBoundary), 1 / y ^ 2, by positivity⟩ :=
  rfl

@[simp]
private lemma idealPentagonOfLengths_horocycle_4 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    (idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 4 =
      ⟨((b / (a * x) + c / (x * y) + d / (y * e) : ℝ) : IdealBoundary),
        1 / e ^ 2, by positivity⟩ :=
  rfl

/-- Boundary edge `(0, 1)` of `idealPentagonOfLengths` has $\lambda$-length $a$. -/
theorem idealPentagonOfLengths_lambda_01 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 0)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 1) = a := by
  rw [idealPentagonOfLengths_horocycle_0, idealPentagonOfLengths_horocycle_1,
    lambdaLength_infty_coe, one_div_one_div, Real.sqrt_sq ha.le]

/-- Boundary edge `(1, 2)` of `idealPentagonOfLengths` has $\lambda$-length $b$. -/
theorem idealPentagonOfLengths_lambda_12 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 1)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 2) = b := by
  rw [idealPentagonOfLengths_horocycle_1, idealPentagonOfLengths_horocycle_2]
  have hr : (0 : ℝ) ≠ b / (a * x) := (by positivity : (0 : ℝ) < b / (a * x)).ne
  rw [lambdaLength_coe_coe _ _ hr, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hprod : (1 / a ^ 2) * (1 / x ^ 2) = (1 / (a * x)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp [ha.ne', hx.ne']

/-- Boundary edge `(2, 3)` of `idealPentagonOfLengths` has $\lambda$-length $c$. -/
theorem idealPentagonOfLengths_lambda_23 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 2)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 3) = c := by
  rw [idealPentagonOfLengths_horocycle_2, idealPentagonOfLengths_horocycle_3]
  have hdiff : b / (a * x) - (b / (a * x) + c / (x * y)) = -(c / (x * y)) := by ring
  have hr : b / (a * x) ≠ b / (a * x) + c / (x * y) := by
    intro hEq
    linarith [show 0 < c / (x * y) by positivity]
  rw [lambdaLength_coe_coe _ _ hr, hdiff, abs_neg, abs_of_pos (by positivity)]
  have hprod : (1 / x ^ 2) * (1 / y ^ 2) = (1 / (x * y)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp [hx.ne', hy.ne']

/-- Boundary edge `(3, 4)` of `idealPentagonOfLengths` has $\lambda$-length $d$. -/
theorem idealPentagonOfLengths_lambda_34 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 3)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 4) = d := by
  rw [idealPentagonOfLengths_horocycle_3, idealPentagonOfLengths_horocycle_4]
  have hdiff : (b / (a * x) + c / (x * y)) -
      (b / (a * x) + c / (x * y) + d / (y * e)) = -(d / (y * e)) := by ring
  have hr : b / (a * x) + c / (x * y) ≠ b / (a * x) + c / (x * y) + d / (y * e) := by
    intro hEq
    linarith [show 0 < d / (y * e) by positivity]
  rw [lambdaLength_coe_coe _ _ hr, hdiff, abs_neg, abs_of_pos (by positivity)]
  have hprod : (1 / y ^ 2) * (1 / e ^ 2) = (1 / (y * e)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp [hy.ne', he.ne']

/-- Boundary edge `(4, 0)` of `idealPentagonOfLengths` has $\lambda$-length $e$. -/
theorem idealPentagonOfLengths_lambda_40 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 4)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 0) = e := by
  rw [idealPentagonOfLengths_horocycle_4, idealPentagonOfLengths_horocycle_0,
    lambdaLength_coe_infty, one_div_one_div, Real.sqrt_sq he.le]

/-- Diagonal `(0, 2)` of `idealPentagonOfLengths` has $\lambda$-length $x$. -/
theorem idealPentagonOfLengths_lambda_02 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 0)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 2) = x := by
  rw [idealPentagonOfLengths_horocycle_0, idealPentagonOfLengths_horocycle_2,
    lambdaLength_infty_coe, one_div_one_div, Real.sqrt_sq hx.le]

/-- Diagonal `(0, 3)` of `idealPentagonOfLengths` has $\lambda$-length $y$. -/
theorem idealPentagonOfLengths_lambda_03 {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    lambdaLength ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 0)
      ((idealPentagonOfLengths ha hb hc hd he hx hy).horocycles 3) = y := by
  rw [idealPentagonOfLengths_horocycle_0, idealPentagonOfLengths_horocycle_3,
    lambdaLength_infty_coe, one_div_one_div, Real.sqrt_sq hy.le]

/-- **Geometric proof of the pentagon five-flip periodicity**:
given positive boundary lengths $a, b, c, d, e > 0$ and initial diagonal lengths
$x = \lambda_{02}, y = \lambda_{03} > 0$, realizing the pentagon as an ideal hyperbolic pentagon
`P := idealPentagonOfLengths ha hb hc hd he hx hy` and applying the hyperbolic Ptolemy identity
`hyperbolic_ptolemy` across the five successive quadrilateral flips via `ptolemyTransform`
identifies every intermediate diagonal label with a $\lambda$-length of `P` and restores
$(z_5, z_4) = (x, y)$. -/
theorem pentagonFiveFlips_hyperbolic_realization {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    let P := idealPentagonOfLengths ha hb hc hd he hx hy
    let z₁ := ptolemyTransform x c d e y
    let z₂ := ptolemyTransform a b z₁ e x
    let z₃ := ptolemyTransform b c d z₂ z₁
    let z₄ := ptolemyTransform a z₃ d e z₂
    let z₅ := ptolemyTransform a b c z₄ z₃
    z₁ = lambdaLength (P.horocycles 2) (P.horocycles 4) ∧
    z₂ = lambdaLength (P.horocycles 1) (P.horocycles 4) ∧
    z₃ = lambdaLength (P.horocycles 1) (P.horocycles 3) ∧
    z₄ = y ∧
    z₅ = x := by
  intro P z₁ z₂ z₃ z₄ z₅
  have hl01 : lambdaLength (P.horocycles 0) (P.horocycles 1) = a :=
    idealPentagonOfLengths_lambda_01 ha hb hc hd he hx hy
  have hl12 : lambdaLength (P.horocycles 1) (P.horocycles 2) = b :=
    idealPentagonOfLengths_lambda_12 ha hb hc hd he hx hy
  have hl23 : lambdaLength (P.horocycles 2) (P.horocycles 3) = c :=
    idealPentagonOfLengths_lambda_23 ha hb hc hd he hx hy
  have hl34 : lambdaLength (P.horocycles 3) (P.horocycles 4) = d :=
    idealPentagonOfLengths_lambda_34 ha hb hc hd he hx hy
  have hl40 : lambdaLength (P.horocycles 4) (P.horocycles 0) = e :=
    idealPentagonOfLengths_lambda_40 ha hb hc hd he hx hy
  have hl02 : lambdaLength (P.horocycles 0) (P.horocycles 2) = x :=
    idealPentagonOfLengths_lambda_02 ha hb hc hd he hx hy
  have hl03 : lambdaLength (P.horocycles 0) (P.horocycles 3) = y :=
    idealPentagonOfLengths_lambda_03 ha hb hc hd he hx hy
  have hz₁ : z₁ = lambdaLength (P.horocycles 2) (P.horocycles 4) := by
    have hpt := lambdaLength_flip_eq (P.cyclicOrder4 (by decide : (0 : Fin 5) < 2)
      (by decide : (2 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4))
    rw [hl02, hl34, hl23, hl40, hl03] at hpt
    exact hpt.symm
  have hz₁_pos : 0 < z₁ := hz₁ ▸ lambdaLength_pos _ _
  have hz₂ : z₂ = lambdaLength (P.horocycles 1) (P.horocycles 4) := by
    have hpt := lambdaLength_flip_eq (P.cyclicOrder4 (by decide : (0 : Fin 5) < 1)
      (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 4))
    rw [hl01, ← hz₁, hl12, hl40, hl02] at hpt
    exact hpt.symm
  have hz₂_pos : 0 < z₂ := hz₂ ▸ lambdaLength_pos _ _
  have hz₃ : z₃ = lambdaLength (P.horocycles 1) (P.horocycles 3) := by
    have hpt := hyperbolic_ptolemy (P.cyclicOrder4 (by decide : (1 : Fin 5) < 2)
      (by decide : (2 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4))
    rw [hl12, hl34, hl23, lambdaLength_symm (P.horocycles 4) (P.horocycles 1),
      ← hz₂, ← hz₁] at hpt
    dsimp [z₃]
    rw [hpt, mul_div_cancel_right₀ _ hz₁_pos.ne']
  have hz₃_pos : 0 < z₃ := hz₃ ▸ lambdaLength_pos _ _
  have hz₄ : z₄ = y := by
    have hpt := hyperbolic_ptolemy (P.cyclicOrder4 (by decide : (0 : Fin 5) < 1)
      (by decide : (1 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4))
    rw [hl01, hl34, ← hz₃, hl40, ← hz₂, hl03] at hpt
    dsimp [z₄]
    rw [hpt, mul_div_cancel_right₀ _ hz₂_pos.ne']
  have hz₅ : z₅ = x := by
    have hpt := hyperbolic_ptolemy (P.cyclicOrder4 (by decide : (0 : Fin 5) < 1)
      (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3))
    rw [hl01, hl23, hl12, lambdaLength_symm (P.horocycles 3) (P.horocycles 0),
      hl03, ← hz₃, hl02, ← hz₄] at hpt
    dsimp [z₅]
    rw [hpt, mul_div_cancel_right₀ _ hz₃_pos.ne']
  exact ⟨hz₁, hz₂, hz₃, hz₄, hz₅⟩

/-- Direct proof of the five-flip pentagon periodicity `pentagonFiveFlips a b c d e x y = (x, y)`
for positive real parameters as an immediate corollary of the hyperbolic
realization `pentagonFiveFlips_hyperbolic_realization`. -/
theorem pentagonFiveFlips_eq_self_of_pos_via_hyperbolic {a b c d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    pentagonFiveFlips a b c d e x y = (x, y) := by
  obtain ⟨_, _, _, hz₄, hz₅⟩ := pentagonFiveFlips_hyperbolic_realization ha hb hc hd he hx hy
  exact Prod.ext hz₅ hz₄

end IdealPentagonAndLemma1

end

end Papers.arxiv_2305_11945
