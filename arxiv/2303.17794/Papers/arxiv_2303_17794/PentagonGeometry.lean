module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.PolarSection
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Convex.Topology

/-!
# Geometry, Six-Triangle Decomposition, and Self-Polarity of $P_{q, b}$

This module formalizes the two-parameter family of axially symmetric pentagons
$P_{q, b} \subset \mathbb{R}^2$ ($b > 0$, $q \in [-b^{-1}, b]$) from Section 4 (`\label{sec:pent}`)
of Balacheff–Solanes–Tzanev (`arXiv:2303.17794`), its six-triangle decomposition, its halfspace
characterization, and Lemma `\label{lemma:dualP}` ($P_{q, b}^\circ = -P_{q, b}$).

## Main declarations

- `Papers.«arxiv-2303.17794».pentagonR`, `Papers.«arxiv-2303.17794».pentagonC`,
  `Papers.«arxiv-2303.17794».planePt`, `Papers.«arxiv-2303.17794».pentagonVerts`,
  `Papers.«arxiv-2303.17794».criticalPentagonSet`, `Papers.«arxiv-2303.17794».originTriangle`,
  `Papers.«arxiv-2303.17794».mem_originTriangle_iff`, `Papers.«arxiv-2303.17794».pentagonTri`,
  `Papers.«arxiv-2303.17794».pentagonTri_zero`, `Papers.«arxiv-2303.17794».pentagonTri_one`,
  `Papers.«arxiv-2303.17794».pentagonTri_two`, `Papers.«arxiv-2303.17794».pentagonTri_three`,
  `Papers.«arxiv-2303.17794».pentagonTri_four`, `Papers.«arxiv-2303.17794».pentagonTri_five`.
- `Papers.«arxiv-2303.17794».criticalPentagonSet_eq_oneSidedPolar_neg_range`,
  `Papers.«arxiv-2303.17794».criticalPentagonSet_eq_iUnion_pentagonTri`,
  `Papers.«arxiv-2303.17794».criticalPentagonBody`,
  `Papers.«arxiv-2303.17794».oneSidedPolar_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».polarBody_criticalPentagonBody`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 4 (`\label{sec:pent}`).

- Definition of $P_{q, b}$: `pentagonR`, `pentagonC`, `pentagonVerts`, `criticalPentagonSet`,
  `criticalPentagonBody`.
- `\label{lemma:dualP}`: `oneSidedPolar_criticalPentagonSet`, `polarBody_criticalPentagonBody`.
-/

@[expose] public section

open Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 1. Basic helpers and the two-parameter pentagon family $P_{q, b}$ -/

/-- The vertical coordinate $r(q) = \sqrt{1 + q^2}$ of the vertices $(q, \pm r)$ of $P_{q, b}$. -/
noncomputable def pentagonR (q : ℝ) : ℝ := Real.sqrt (1 + q ^ 2)
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonR`. -/
theorem pentagonR_def (q : ℝ) : pentagonR q = Real.sqrt (1 + q ^ 2) := rfl
/-- `pentagonR q` is strictly positive for every $q \in \mathbb{R}$. -/
theorem pentagonR_pos (q : ℝ) : 0 < pentagonR q := Real.sqrt_pos.mpr (by positivity)
/-- `pentagonR q ^ 2 = 1 + q ^ 2` for every $q \in \mathbb{R}$. -/
@[simp, grind =] theorem pentagonR_sq (q : ℝ) : pentagonR q ^ 2 = 1 + q ^ 2 :=
  Real.sq_sqrt (by positivity)
/-- The vertical coordinate $c(q, b) = (1 + b q) / \sqrt{1 + q^2}$ of the vertices $(b, \pm c)$
of $P_{q, b}$. -/
noncomputable def pentagonC (q b : ℝ) : ℝ := (1 + b * q) / pentagonR q
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonC`. -/
theorem pentagonC_def (q b : ℝ) : pentagonC q b = (1 + b * q) / pentagonR q := rfl
/-- Fundamental product identity $r(q) c(q, b) = 1 + b q$. -/
@[simp, grind =] theorem pentagonR_mul_pentagonC (q b : ℝ) :
    pentagonR q * pentagonC q b = 1 + b * q := by
  rw [pentagonC, mul_div_cancel₀ _ (pentagonR_pos q).ne']
/-- Nonnegativity of $c(q, b)$ for $b > 0$ and $q \in [-b^{-1}, b]$. -/
theorem pentagonC_nonneg {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) : 0 ≤ pentagonC q b := by
  rw [pentagonC]; refine div_nonneg ?_ (pentagonR_pos q).le
  have h1 := mul_le_mul_of_nonneg_left hq.1 hb.le
  rw [mul_neg, mul_inv_cancel₀ hb.ne'] at h1; linarith
/-- Construct a point $(x, y) \in \mathbb{R}^2$ as an element of `EuclideanSpace ℝ (Fin 2)`. -/
def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».planePt`. -/
theorem planePt_def (x y : ℝ) : planePt x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem planePt_zero (x y : ℝ) : planePt x y 0 = x := rfl
@[simp, grind =] theorem planePt_one (x y : ℝ) : planePt x y 1 = y := rfl
@[simp, grind =] theorem inner_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planePt x₁ y₁, planePt x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
@[simp, grind =] theorem neg_planePt (x y : ℝ) : -planePt x y = planePt (-x) (-y) := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem add_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    planePt x₁ y₁ + planePt x₂ y₂ = planePt (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem smul_planePt (t x y : ℝ) : t • planePt x y = planePt (t * x) (t * y) := by
  ext i; fin_cases i <;> simp
/-- Decompose a point in `EuclideanSpace ℝ (Fin 2)` into `planePt (p 0) (p 1)`. -/
theorem planePt_eq (p : EuclideanSpace ℝ (Fin 2)) : p = planePt (p 0) (p 1) := by
  ext i; fin_cases i <;> simp
/-- Extensionality for `planePt` from coordinate equalities. -/
theorem planePt_ext {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    planePt x₁ y₁ = planePt x₂ y₂ := by rw [hx, hy]

/-- The five vertices of the axially symmetric pentagon $P_{q, b}$:
$(-b^{-1}, 0)$, $(q, -r)$, $(b, -c)$, $(b, c)$, $(q, r)$. -/
noncomputable def pentagonVerts (q b : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![planePt (-b⁻¹) 0, planePt q (-pentagonR q), planePt b (-pentagonC q b),
    planePt b (pentagonC q b), planePt q (pentagonR q)]
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonVerts`. -/
theorem pentagonVerts_def (q b : ℝ) :
    pentagonVerts q b = ![planePt (-b⁻¹) 0, planePt q (-pentagonR q), planePt b (-pentagonC q b),
      planePt b (pentagonC q b), planePt q (pentagonR q)] := rfl
/-- The closed convex pentagon $P_{q, b} \subset \mathbb{R}^2$ defined as the convex hull of the
five vertices `pentagonVerts q b`. -/
noncomputable def criticalPentagonSet (q b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range (pentagonVerts q b))
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».criticalPentagonSet`. -/
theorem criticalPentagonSet_def (q b : ℝ) :
    criticalPentagonSet q b = convexHull ℝ (Set.range (pentagonVerts q b)) := rfl
/-- The closed triangle $\mathrm{conv}\{0, v_1, v_2\} \subset \mathbb{R}^2$ with one vertex at the
origin. -/
def originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».originTriangle`. -/
theorem originTriangle_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    originTriangle v₁ v₂ = convexHull ℝ ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) := rfl
/-- Characterization of membership in `originTriangle v₁ v₂` via barycentric coordinates. -/
theorem mem_originTriangle_iff {v₁ v₂ p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ originTriangle v₁ v₂ ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p = s • v₁ + t • v₂ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = s • v₁ + t • v₂}
  have hS_conv : Convex ℝ S := by
    rintro x ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ y ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, a * t₁ + b * t₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    simp only [smul_add, add_smul, smul_smul]; abel
  have hsub : ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  refine ⟨fun hp ↦ convexHull_min hsub hS_conv hp, fun ⟨s, t, hs, ht, hst, hp⟩ ↦ ?_⟩
  subst hp
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ originTriangle v₁ v₂ :=
    subset_convexHull ℝ _ (by simp)
  have h1 : v₁ ∈ originTriangle v₁ v₂ := subset_convexHull ℝ _ (by simp)
  have h2 : v₂ ∈ originTriangle v₁ v₂ := subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))
  by_cases hst0 : s + t = 0
  · simpa [show s = 0 by linarith, show t = 0 by linarith] using h0
  · have hpos : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hst0)
    have h12 := hconv h1 h2 (div_nonneg hs hpos.le) (div_nonneg ht hpos.le)
      (by field_simp [hpos.ne'])
    have hfull := hconv h0 h12 (by linarith : 0 ≤ 1 - (s + t)) hpos.le (by ring)
    have hfin : (1 - (s + t)) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (s + t) • ((s / (s + t)) • v₁ + (t / (s + t)) • v₂) = s • v₁ + t • v₂ := by
      simp [smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']
    rwa [hfin] at hfull

/-! ### 3. Six-triangle decomposition, halfspace description, and Lemma `lemma:dualP` -/

/-- The six origin-based triangles partitioning the pentagon $P_{q, b}$: three in the upper
half-plane and three symmetric triangles in the lower half-plane. -/
noncomputable def pentagonTri (q b : ℝ) : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![originTriangle (planePt b 0) (planePt b (pentagonC q b)),
    originTriangle (planePt b (pentagonC q b)) (planePt q (pentagonR q)),
    originTriangle (planePt q (pentagonR q)) (planePt (-b⁻¹) 0),
    originTriangle (planePt b 0) (planePt b (-pentagonC q b)),
    originTriangle (planePt b (-pentagonC q b)) (planePt q (-pentagonR q)),
    originTriangle (planePt q (-pentagonR q)) (planePt (-b⁻¹) 0)]

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonTri`. -/
theorem pentagonTri_def (q b : ℝ) :
    pentagonTri q b =
      ![originTriangle (planePt b 0) (planePt b (pentagonC q b)),
        originTriangle (planePt b (pentagonC q b)) (planePt q (pentagonR q)),
        originTriangle (planePt q (pentagonR q)) (planePt (-b⁻¹) 0),
        originTriangle (planePt b 0) (planePt b (-pentagonC q b)),
        originTriangle (planePt b (-pentagonC q b)) (planePt q (-pentagonR q)),
        originTriangle (planePt q (-pentagonR q)) (planePt (-b⁻¹) 0)] := rfl

/-- Evaluation of `pentagonTri` at index `0`. -/
@[simp, grind =]
theorem pentagonTri_zero (q b : ℝ) :
    pentagonTri q b 0 = originTriangle (planePt b 0) (planePt b (pentagonC q b)) := rfl

/-- Evaluation of `pentagonTri` at index `1`. -/
@[simp, grind =]
theorem pentagonTri_one (q b : ℝ) :
    pentagonTri q b 1 =
      originTriangle (planePt b (pentagonC q b)) (planePt q (pentagonR q)) := rfl

/-- Evaluation of `pentagonTri` at index `2`. -/
@[simp, grind =]
theorem pentagonTri_two (q b : ℝ) :
    pentagonTri q b 2 = originTriangle (planePt q (pentagonR q)) (planePt (-b⁻¹) 0) := rfl

/-- Evaluation of `pentagonTri` at index `3`. -/
@[simp, grind =]
theorem pentagonTri_three (q b : ℝ) :
    pentagonTri q b 3 = originTriangle (planePt b 0) (planePt b (-pentagonC q b)) := rfl

/-- Evaluation of `pentagonTri` at index `4`. -/
@[simp, grind =]
theorem pentagonTri_four (q b : ℝ) :
    pentagonTri q b 4 =
      originTriangle (planePt b (-pentagonC q b)) (planePt q (-pentagonR q)) := rfl

/-- Evaluation of `pentagonTri` at index `5`. -/
@[simp, grind =]
theorem pentagonTri_five (q b : ℝ) :
    pentagonTri q b 5 = originTriangle (planePt q (-pentagonR q)) (planePt (-b⁻¹) 0) := rfl

/-- Each of the five vertices `pentagonVerts q b i` belongs to `criticalPentagonSet q b`. -/
theorem pentagonVert_mem_criticalPentagonSet (q b : ℝ) (i : Fin 5) :
    pentagonVerts q b i ∈ criticalPentagonSet q b := subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma planePt_b_zero_mem_criticalPentagonSet (q b : ℝ) :
    planePt b 0 ∈ criticalPentagonSet q b := by
  have hmid := (convex_convexHull ℝ (Set.range (pentagonVerts q b)))
    (pentagonVert_mem_criticalPentagonSet q b 2) (pentagonVert_mem_criticalPentagonSet q b 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • pentagonVerts q b 2 + (1 / 2 : ℝ) • pentagonVerts q b 3 =
      planePt b 0 := by
    dsimp [pentagonVerts]; rw [smul_planePt, smul_planePt, add_planePt]
    exact planePt_ext (by ring) (by ring)
  rwa [heq] at hmid

/-- The origin belongs to $P_{q, b}$ for every $b > 0$. -/
theorem zero_mem_criticalPentagonSet {q b : ℝ} (hb : 0 < b) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ criticalPentagonSet q b := by
  have hden : 0 < b + b⁻¹ := by positivity
  have hcomb := (convex_convexHull ℝ (Set.range (pentagonVerts q b)))
    (pentagonVert_mem_criticalPentagonSet q b 0) (planePt_b_zero_mem_criticalPentagonSet q b)
    (div_nonneg hb.le hden.le) (div_nonneg (inv_nonneg.mpr hb.le) hden.le)
    (by field_simp [hden.ne'])
  have heq : (b / (b + b⁻¹)) • pentagonVerts q b 0 + (b⁻¹ / (b + b⁻¹)) • planePt b 0 = 0 := by
    dsimp [pentagonVerts]; rw [smul_planePt, smul_planePt, add_planePt]
    ext i; fin_cases i
    · simp; field_simp [hb.ne', hden.ne']; ring
    · simp
  rwa [heq] at hcomb

private lemma pentagonTri_subset_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (k : Fin 6) :
    pentagonTri q b k ⊆ criticalPentagonSet q b := by
  have hconv := convex_convexHull ℝ (Set.range (pentagonVerts q b))
  have h0 := zero_mem_criticalPentagonSet (q := q) hb
  have hb0 := planePt_b_zero_mem_criticalPentagonSet q b
  have hv (i : Fin 5) := pentagonVert_mem_criticalPentagonSet q b i
  have hsub {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ criticalPentagonSet q b)
      (hv' : v ∈ criticalPentagonSet q b) : originTriangle u v ⊆ criticalPentagonSet q b :=
    convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hconv
  fin_cases k
  · exact hsub hb0 (hv 3)
  · exact hsub (hv 3) (hv 4)
  · exact hsub (hv 4) (hv 0)
  · exact hsub hb0 (hv 2)
  · exact hsub (hv 2) (hv 1)
  · exact hsub (hv 1) (hv 0)

private lemma b_mul_pentagonR_sub_q_mul_pentagonC_eq (q b : ℝ) :
    b * pentagonR q - q * pentagonC q b = (b - q) / pentagonR q := by
  have hr := pentagonR_pos q; have hsq := pentagonR_sq q
  rw [pentagonC]; field_simp [hr.ne']; rw [hsq]; ring

/-- Nonnegativity of the determinant $b r(q) - q c(q, b) = (b - q) / r(q)$ for $q \le b$. -/
theorem b_mul_pentagonR_sub_q_mul_pentagonC_nonneg {q b : ℝ} (hq : q ∈ Icc (-b⁻¹) b) :
    0 ≤ b * pentagonR q - q * pentagonC q b := by
  rw [b_mul_pentagonR_sub_q_mul_pentagonC_eq]
  exact div_nonneg (sub_nonneg.mpr hq.2) (pentagonR_pos q).le

private lemma pentagonVerts_inner_neg_le_one {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b)
    (i j : Fin 5) : ⟪pentagonVerts q b i, -(pentagonVerts q b j)⟫ ≤ 1 := by
  have hr_pos := pentagonR_pos q; have hrc := pentagonR_mul_pentagonC q b
  have hr2 := pentagonR_sq q; have hc_nn := pentagonC_nonneg hb hq
  have hc2 : pentagonC q b ^ 2 ≤ 1 + b ^ 2 := by
    rw [pentagonC, div_pow, pentagonR_sq, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + q ^ 2)]
    nlinarith [sq_nonneg (b - q)]
  have hqb_inv : q * b⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hq.2 (inv_nonneg.mpr hb.le)
    rwa [mul_inv_cancel₀ hb.ne'] at this
  have hbb_inv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  fin_cases i <;> fin_cases j <;>
    dsimp [pentagonVerts] <;> simp only [neg_planePt, inner_planePt] <;>
    nlinarith [sq_nonneg b⁻¹, sq_nonneg q, sq_nonneg b, sq_nonneg (pentagonC q b),
      mul_nonneg hr_pos.le hc_nn, hr2, hrc, hc2, hqb_inv, hbb_inv]

private lemma upper_sector_decomp {q b x y : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b)
    (hy : 0 ≤ y) (hx : b⁻¹ * x ≤ 1) (h1 : -q * x + pentagonR q * y ≤ 1)
    (h2 : -b * x + pentagonC q b * y ≤ 1) :
    planePt x y ∈ originTriangle (planePt b 0) (planePt b (pentagonC q b)) ∨
      planePt x y ∈ originTriangle (planePt b (pentagonC q b)) (planePt q (pentagonR q)) ∨
      planePt x y ∈ originTriangle (planePt q (pentagonR q)) (planePt (-b⁻¹) 0) := by
  have hr := pentagonR_pos q; have hc := pentagonC_nonneg hb hq
  have hdet2 := b_mul_pentagonR_sub_q_mul_pentagonC_nonneg hq
  have hx_le : x ≤ b := by
    have := mul_le_mul_of_nonneg_left hx hb.le
    rwa [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, mul_one] at this
  by_cases hA : pentagonR q * x ≤ q * y
  · right; right; rw [mem_originTriangle_iff]
    refine ⟨y / pentagonR q, b * (q * y / pentagonR q - x), div_nonneg hy hr.le, ?_, ?_, ?_⟩
    · exact mul_nonneg hb.le (sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by linarith)))
    · have hkey : y / pentagonR q + b * (q * y / pentagonR q - x) =
          -b * x + pentagonC q b * y := by rw [pentagonC]; field_simp [hr.ne']; ring
      linarith
    · rw [smul_planePt, smul_planePt, add_planePt]
      exact planePt_ext (by field_simp [hb.ne', hr.ne']; ring)
        (by field_simp [hr.ne']; ring)
  · push Not at hA
    by_cases hB : pentagonC q b * x < b * y
    · right; left; rw [mem_originTriangle_iff]
      have hdet_pos : 0 < b * pentagonR q - q * pentagonC q b := by
        rcases eq_or_lt_of_le hdet2 with h0 | hpos
        · exfalso
          have h1' := b_mul_pentagonR_sub_q_mul_pentagonC_eq q b
          rw [← h0] at h1'
          have hbq : b = q := by linarith [(div_eq_zero_iff.mp h1'.symm).resolve_right hr.ne']
          have hcr : pentagonC q b = pentagonR q := by
            rw [pentagonC, hbq, ← sq, ← pentagonR_sq, sq, mul_div_cancel_right₀ _ hr.ne']
          rw [hcr, hbq] at hB; linarith
        · exact hpos
      set D := b * pentagonR q - q * pentagonC q b
      refine ⟨(pentagonR q * x - q * y) / D, (b * y - pentagonC q b * x) / D,
        div_nonneg (by linarith) hdet_pos.le, div_nonneg (by linarith) hdet_pos.le, ?_, ?_⟩
      · rw [← add_div, div_le_one hdet_pos]
        have hlin : (pentagonR q * x - q * y) + (b * y - pentagonC q b * x) =
            D * (-q * x + pentagonR q * y) := by
          rw [show D = (b - q) / pentagonR q from b_mul_pentagonR_sub_q_mul_pentagonC_eq q b,
            pentagonC]
          have hsq := pentagonR_sq q; field_simp [hr.ne']; nlinarith
        rw [hlin]; nlinarith
      · rw [smul_planePt, smul_planePt, add_planePt]
        exact planePt_ext (by field_simp [hdet_pos.ne']; dsimp [D]; ring)
          (by field_simp [hdet_pos.ne']; dsimp [D]; ring)
    · push Not at hB
      by_cases hc0 : pentagonC q b = 0
      · have hy0 : y = 0 := by nlinarith
        have hrx : 0 < pentagonR q * x := by rwa [hy0, mul_zero] at hA
        have hx0 : 0 ≤ x := by nlinarith
        left; rw [mem_originTriangle_iff]
        refine ⟨x / b, 0, div_nonneg hx0 hb.le, le_rfl,
          by rw [add_zero, div_le_one hb]; exact hx_le, ?_⟩
        rw [smul_planePt, smul_planePt, add_planePt]
        exact planePt_ext (by field_simp [hb.ne']; ring) (by simp [hy0])
      · have hc_pos : 0 < pentagonC q b := lt_of_le_of_ne hc (Ne.symm hc0)
        left; rw [mem_originTriangle_iff]
        refine ⟨x / b - y / pentagonC q b, y / pentagonC q b, ?_, div_nonneg hy hc_pos.le, ?_, ?_⟩
        · rw [sub_nonneg, div_le_div_iff₀ hc_pos hb]; linarith
        · rw [sub_add_cancel, div_le_one hb]; exact hx_le
        · rw [smul_planePt, smul_planePt, add_planePt]
          exact planePt_ext (by field_simp [hb.ne', hc_pos.ne']; ring)
            (by field_simp [hc_pos.ne']; ring)

private lemma reflect_mem_originTriangle {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} {x y : ℝ}
    (h : planePt x (-y) ∈ originTriangle v₁ v₂) :
    planePt x y ∈ originTriangle (planePt (v₁ 0) (-v₁ 1)) (planePt (v₂ 0) (-v₂ 1)) := by
  rw [mem_originTriangle_iff] at h ⊢
  rcases h with ⟨s, t, hs, ht, hst, heq⟩
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [smul_planePt, smul_planePt, add_planePt]
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
  have h1' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) heq
  simp only [planePt_zero, planePt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1'
  exact planePt_ext h0 (by linarith)

private lemma mem_iUnion_pentagonTri_of_mem_oneSidedPolar {q b : ℝ} (hb : 0 < b)
    (hq : q ∈ Icc (-b⁻¹) b) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ InnerProductSpace.oneSidedPolar (-Set.range (pentagonVerts q b))) :
    p ∈ ⋃ k : Fin 6, pentagonTri q b k := by
  have hineq (j : Fin 5) : ⟪-(pentagonVerts q b j), p⟫ ≤ 1 :=
    InnerProductSpace.mem_oneSidedPolar.mp hp (-(pentagonVerts q b j))
      (Set.neg_mem_neg.mpr ⟨j, rfl⟩)
  have hx := hineq 0; have h1 := hineq 1; have h2 := hineq 2
  have h3 := hineq 3; have h4 := hineq 4
  set px := p 0; set py := p 1
  have hp_eq : p = planePt px py := planePt_eq p
  rw [hp_eq] at hx h1 h2 h3 h4 ⊢
  dsimp [pentagonVerts] at hx h1 h2 h3 h4
  simp only [neg_planePt, inner_planePt] at hx h1 h2 h3 h4
  rcases le_total 0 py with hy | hy
  · rcases upper_sector_decomp (x := px) (y := py) hb hq hy
        (by linarith) (by linarith) (by linarith) with h | h | h
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨1, h⟩
    · exact mem_iUnion.mpr ⟨2, h⟩
  · rcases upper_sector_decomp (x := px) (y := -py) hb hq (neg_nonneg.mpr hy)
        (by linarith) (by linarith) (by linarith) with h | h | h
    · exact mem_iUnion.mpr ⟨3, by simpa [pentagonTri] using reflect_mem_originTriangle h⟩
    · exact mem_iUnion.mpr ⟨4, by simpa [pentagonTri] using reflect_mem_originTriangle h⟩
    · exact mem_iUnion.mpr ⟨5, by simpa [pentagonTri] using reflect_mem_originTriangle h⟩

/-- Halfspace characterization of $P_{q, b}$: for $b > 0$ and $q \in [-b^{-1}, b]$,
$P_{q, b} = (-V_{q, b})^\circ$ where $V_{q, b} = \mathrm{range}(\mathrm{pentagonVerts}\; q\; b)$. -/
theorem criticalPentagonSet_eq_oneSidedPolar_neg_range {q b : ℝ} (hb : 0 < b)
    (hq : q ∈ Icc (-b⁻¹) b) :
    criticalPentagonSet q b = InnerProductSpace.oneSidedPolar (-Set.range (pentagonVerts q b)) := by
  apply Subset.antisymm
  · rw [criticalPentagonSet]
    refine convexHull_min ?_ (InnerProductSpace.convex_oneSidedPolar _)
    rintro _ ⟨i, rfl⟩; rw [InnerProductSpace.mem_oneSidedPolar]
    intro x hx
    rcases Set.mem_neg.mp hx with ⟨j, hj⟩
    have hx_eq : x = -(pentagonVerts q b j) := by rw [hj, neg_neg]
    rw [hx_eq, real_inner_comm]
    exact pentagonVerts_inner_neg_le_one hb hq i j
  · intro p hp
    rcases mem_iUnion.mp (mem_iUnion_pentagonTri_of_mem_oneSidedPolar hb hq hp) with ⟨k, hk⟩
    exact pentagonTri_subset_criticalPentagonSet hb k hk

/-- Six-triangle decomposition of $P_{q, b}$ for $b > 0$ and $q \in [-b^{-1}, b]$. -/
theorem criticalPentagonSet_eq_iUnion_pentagonTri {q b : ℝ} (hb : 0 < b)
    (hq : q ∈ Icc (-b⁻¹) b) :
    criticalPentagonSet q b = ⋃ k : Fin 6, pentagonTri q b k := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (iUnion_subset fun k ↦ pentagonTri_subset_criticalPentagonSet hb k)
  rw [criticalPentagonSet_eq_oneSidedPolar_neg_range hb hq] at hp
  exact mem_iUnion_pentagonTri_of_mem_oneSidedPolar hb hq hp

/-- Compactness of $P_{q, b}$. -/
theorem isCompact_criticalPentagonSet (q b : ℝ) : IsCompact (criticalPentagonSet q b) :=
  (Set.finite_range (pentagonVerts q b)).isCompact_convexHull ℝ

/-- Convexity of $P_{q, b}$. -/
theorem convex_criticalPentagonSet (q b : ℝ) : Convex ℝ (criticalPentagonSet q b) :=
  convex_convexHull ℝ _

/-- Axial symmetry of $P_{q, b}$ with respect to the $x$-axis. -/
theorem mem_criticalPentagonSet_reflect {q b x y : ℝ} :
    planePt x (-y) ∈ criticalPentagonSet q b ↔ planePt x y ∈ criticalPentagonSet q b := by
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ planePt (p 0) (-p 1)
      map_add' := fun u v ↦ by simp [add_planePt, add_comm]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
      invFun := fun p ↦ planePt (p 0) (-p 1)
      left_inv := fun p ↦ by ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by ext i; fin_cases i <;> simp }
  have hrange : (R.toLinearMap : EuclideanSpace ℝ (Fin 2) → _) '' Set.range (pentagonVerts q b) =
      Set.range (pentagonVerts q b) := by
    have hmap (i : Fin 5) :
        R.toLinearMap (pentagonVerts q b i) ∈ Set.range (pentagonVerts q b) := by
      fin_cases i
      · exact ⟨0, by ext k; fin_cases k <;> simp [R, pentagonVerts]⟩
      · exact ⟨4, by ext k; fin_cases k <;> simp [R, pentagonVerts]⟩
      · exact ⟨3, by ext k; fin_cases k <;> simp [R, pentagonVerts]⟩
      · exact ⟨2, by ext k; fin_cases k <;> simp [R, pentagonVerts]⟩
      · exact ⟨1, by ext k; fin_cases k <;> simp [R, pentagonVerts]⟩
    ext z; simp only [mem_image]
    refine ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact hmap i, fun ⟨i, hi⟩ ↦ ?_⟩
    subst hi; obtain ⟨j, hj⟩ := hmap i
    exact ⟨pentagonVerts q b j, ⟨j, rfl⟩, by rw [hj]; exact R.left_inv _⟩
  have hR_set : (R.toLinearMap : EuclideanSpace ℝ (Fin 2) → _) '' criticalPentagonSet q b =
      criticalPentagonSet q b := by
    rw [criticalPentagonSet,
      show (R.toLinearMap : EuclideanSpace ℝ (Fin 2) → _) = R.toLinearMap.toAffineMap from rfl,
      AffineMap.image_convexHull]
    exact congrArg (convexHull ℝ) hrange
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : R.toLinearMap (planePt x (-y)) ∈ criticalPentagonSet q b := hR_set ▸ ⟨_, h, rfl⟩
    simpa [R] using hm
  · have hm : R.toLinearMap (planePt x y) ∈ criticalPentagonSet q b := hR_set ▸ ⟨_, h, rfl⟩
    simpa [R] using hm
/-- The origin lies in the interior of $P_{q, b}$ for every $b > 0$ and $q \in [-b^{-1}, b]$. -/
theorem zero_mem_interior_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (criticalPentagonSet q b) := by
  rw [criticalPentagonSet_eq_oneSidedPolar_neg_range hb hq, mem_interior_iff_mem_nhds,
    Metric.mem_nhds_iff]
  let M : ℝ := 1 + ∑ i : Fin 5, ‖pentagonVerts q b i‖
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin 5, ‖pentagonVerts q b i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨M⁻¹, inv_pos.mpr hM, fun p hp ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hp; rw [InnerProductSpace.mem_oneSidedPolar]
  intro x hx; rcases Set.mem_neg.mp hx with ⟨j, hj⟩
  have hx_eq : x = -(pentagonVerts q b j) := by rw [hj, neg_neg]
  rw [hx_eq]
  have hnorm_le : ‖pentagonVerts q b j‖ ≤ M := by
    have hle := Finset.single_le_sum (fun i _ ↦ norm_nonneg (pentagonVerts q b i))
      (Finset.mem_univ j)
    linarith
  calc ⟪-(pentagonVerts q b j), p⟫ ≤ ‖-(pentagonVerts q b j)‖ * ‖p‖ := real_inner_le_norm _ _
    _ = ‖pentagonVerts q b j‖ * ‖p‖ := by rw [norm_neg]
    _ ≤ M * M⁻¹ := mul_le_mul hnorm_le hp.le (norm_nonneg p) hM.le
    _ = 1 := mul_inv_cancel₀ hM.ne'
/-- The pentagon $P_{q, b}$ bundled as a `ConvexBody (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def criticalPentagonBody (q b : ℝ) (hb : 0 < b) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := criticalPentagonSet q b
  convex' := convex_criticalPentagonSet q b
  isCompact' := isCompact_criticalPentagonSet q b
  nonempty' := ⟨0, zero_mem_criticalPentagonSet hb⟩
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».criticalPentagonBody`. -/
theorem criticalPentagonBody_def (q b : ℝ) (hb : 0 < b) :
    criticalPentagonBody q b hb =
      ⟨criticalPentagonSet q b, convex_criticalPentagonSet q b,
        isCompact_criticalPentagonSet q b, ⟨0, zero_mem_criticalPentagonSet hb⟩⟩ := rfl
@[simp, grind =]
theorem coe_criticalPentagonBody (q b : ℝ) (hb : 0 < b) :
    (criticalPentagonBody q b hb : Set (EuclideanSpace ℝ (Fin 2))) =
      criticalPentagonSet q b := rfl
/-- **Self-duality of $P_{q, b}$ (set form)**: for every $b > 0$ and $q \in [-b^{-1}, b]$, the
one-sided polar of $P_{q, b}$ equals $-P_{q, b}$. -/
theorem oneSidedPolar_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    InnerProductSpace.oneSidedPolar (criticalPentagonSet q b) = -criticalPentagonSet q b := by
  have h1 : InnerProductSpace.oneSidedPolar (criticalPentagonSet q b) =
      InnerProductSpace.oneSidedPolar (Set.range (pentagonVerts q b)) := by
    rw [criticalPentagonSet, InnerProductSpace.oneSidedPolar_convexHull]
  rw [h1, criticalPentagonSet_eq_oneSidedPolar_neg_range hb hq,
    InnerProductSpace.oneSidedPolar_neg, neg_neg]
/-- **Self-duality of $P_{q, b}$ (convex body form)**: for every $b > 0$ and $q \in [-b^{-1}, b]$,
the polar convex body of $P_{q, b}$ is $-P_{q, b}$. -/
theorem polarBody_criticalPentagonBody {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    (criticalPentagonBody q b hb).polarBody
      (by rw [coe_criticalPentagonBody]; exact zero_mem_interior_criticalPentagonSet hb hq) =
      -(criticalPentagonBody q b hb) := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_polarBody, ConvexBody.coe_neg, coe_criticalPentagonBody]
  exact oneSidedPolar_criticalPentagonSet hb hq


end Papers.arxiv_2303_17794
