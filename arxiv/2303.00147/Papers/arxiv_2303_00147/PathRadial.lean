module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented Line Geometry, Radial Cuts, and Convex-Separated Path Concatenation

Establishes the geometric infrastructure for Section 3.3 (`lem:1side`) and Section 3.4:
* Oriented line projection `lineProj`, radial slope `raySlope`, and halfplane cut `cutFunc`.
* Convexity of tie-breaking radial halfplanes (`convex_cutFunc_le`, `convex_cutFunc_ge`) and
  boundary-line extreme-point characterization.
* Convex-separated bridge and shared-endpoint path concatenation
  (`isNoncrossingPathSeq_append_bridge`, `isNoncrossingPathSeq_append_join`).
* `IsZeroOneZeroAvoiding` and lexicographic radial partition `exists_radial_split`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Oriented Line Projection, Radial Slope, and Halfplane Separation -/

/-- Projection coordinate along the directed line `a → b`. -/
def lineProj (a b p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1)

/-- Defining formula for `lineProj`. -/
theorem lineProj_eq (a b p : EuclideanSpace ℝ (Fin 2)) :
    lineProj a b p = (p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1) := by
  unfold lineProj; rfl

/-- `lineProj` is affine in its third argument. -/
theorem lineProj_combo (a b x y : EuclideanSpace ℝ (Fin 2)) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    lineProj a b (t₁ • x + t₂ • y) = t₁ * lineProj a b x + t₂ * lineProj a b y := by
  rw [lineProj_eq, lineProj_eq, lineProj_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ht' : t₂ = 1 - t₁ := by linarith
  subst ht'; ring

/-- `orient2D` is affine in its third argument under unit-sum combinations. -/
theorem orient2D_combo (a b x y : EuclideanSpace ℝ (Fin 2)) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    orient2D a b (t₁ • x + t₂ • y) = t₁ * orient2D a b x + t₂ * orient2D a b y := by
  rw [orient2D_eq, orient2D_eq, orient2D_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ht' : t₂ = 1 - t₁ := by linarith
  subst ht'; ring

/-- Two points on the line `a → b` (`a ≠ b`) with equal `lineProj` coincide. -/
theorem eq_of_orient2D_zero_of_lineProj_eq {a b p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hp : orient2D a b p = 0) (hq : orient2D a b q = 0)
    (hproj : lineProj a b p = lineProj a b q) : p = q := by
  rw [orient2D_eq] at hp hq
  rw [lineProj_eq, lineProj_eq] at hproj
  have hD : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    exact hab (eq_of_coord_eq (by linarith) (by linarith)).symm
  have hsum : ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) *
      ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) = 0 := by
    have e1 : (b 0 - a 0) * (p 0 - q 0) + (b 1 - a 1) * (p 1 - q 1) = 0 := by linarith
    have e2 : (b 0 - a 0) * (p 1 - q 1) - (b 1 - a 1) * (p 0 - q 0) = 0 := by linarith
    linear_combination ((b 0 - a 0) * (p 0 - q 0) + (b 1 - a 1) * (p 1 - q 1)) * e1 +
      ((b 0 - a 0) * (p 1 - q 1) - (b 1 - a 1) * (p 0 - q 0)) * e2
  have hzero : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hD.ne'
  exact eq_of_coord_eq (by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)])
    (by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)])

/-- Radial cotangent/slope coordinate of `u` around pivot `p` on line `a → b`. -/
noncomputable def raySlope (a b p u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lineProj a b u - lineProj a b p) / orient2D a b u

/-- Defining formula for `raySlope`. -/
theorem raySlope_eq (a b p u : EuclideanSpace ℝ (Fin 2)) :
    raySlope a b p u = (lineProj a b u - lineProj a b p) / orient2D a b u := by
  unfold raySlope; rfl

/-- Exact algebraic relation between `orient2D p u v` and `raySlope a b p u - raySlope a b p v`. -/
theorem orient2D_eq_raySlope_sub {a b p u v : EuclideanSpace ℝ (Fin 2)}
    (hp : orient2D a b p = 0) (hu : orient2D a b u ≠ 0) (hv : orient2D a b v ≠ 0) :
    ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * orient2D p u v =
      orient2D a b u * orient2D a b v * (raySlope a b p u - raySlope a b p v) := by
  rw [raySlope_eq, raySlope_eq, lineProj_eq, lineProj_eq, lineProj_eq]
  rw [orient2D_eq] at hp hu hv ⊢
  rw [orient2D_eq, orient2D_eq]
  field_simp [hu, hv]
  linear_combination ((u 0 - p 0) * (b 0 - a 0) + (u 1 - p 1) * (b 1 - a 1)) * (-hp) -
    ((v 0 - p 0) * (b 0 - a 0) + (v 1 - p 1) * (b 1 - a 1)) * (-hp)

/-- Signed affine halfplane functional cutting through pivot `p` at radial slope `s`. -/
def cutFunc (a b p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lineProj a b z - lineProj a b p) - s * orient2D a b z

/-- Defining formula for `cutFunc`. -/
theorem cutFunc_eq (a b p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    cutFunc a b p s z = (lineProj a b z - lineProj a b p) - s * orient2D a b z := by
  unfold cutFunc; rfl

/-- `cutFunc` is affine in `z`. -/
theorem cutFunc_combo (a b p : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    cutFunc a b p s (t₁ • x + t₂ • y) =
      t₁ * cutFunc a b p s x + t₂ * cutFunc a b p s y := by
  rw [cutFunc_eq, cutFunc_eq, cutFunc_eq, lineProj_combo a b x y ht, orient2D_combo a b x y ht]
  have ht' : t₂ = 1 - t₁ := by linarith
  subst ht'; ring

/-- Left radial-cut halfplane (with tie-breaking upper height `y₀` on the cut line) is convex. -/
theorem convex_cutFunc_le (a b p : EuclideanSpace ℝ (Fin 2)) (s y₀ : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) |
      cutFunc a b p s z < 0 ∨ (cutFunc a b p s z = 0 ∧ orient2D a b z ≤ y₀)} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  have hf := cutFunc_combo a b p s x y hsum
  have hyc := orient2D_combo a b x y hsum
  have hx_le : cutFunc a b p s x ≤ 0 := by rcases hx with h | ⟨h, _⟩ <;> linarith
  have hy_le : cutFunc a b p s y ≤ 0 := by rcases hy with h | ⟨h, _⟩ <;> linarith
  have hle : cutFunc a b p s (t₁ • x + t₂ • y) ≤ 0 := by nlinarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have h1 : t₁ * cutFunc a b p s x = 0 := by nlinarith
    have h2 : t₂ * cutFunc a b p s y = 0 := by nlinarith
    have hterm1 : t₁ * orient2D a b x ≤ t₁ * y₀ := by
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · simp
      · have hfx : cutFunc a b p s x = 0 := (mul_eq_zero.mp h1).resolve_left ht₁_pos.ne'
        rcases hx with hlt' | ⟨_, hle'⟩
        · linarith
        · nlinarith
    have hterm2 : t₂ * orient2D a b y ≤ t₂ * y₀ := by
      rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
      · simp
      · have hfy : cutFunc a b p s y = 0 := (mul_eq_zero.mp h2).resolve_left ht₂_pos.ne'
        rcases hy with hlt' | ⟨_, hle'⟩
        · linarith
        · nlinarith
    have hty : t₁ * y₀ + t₂ * y₀ = y₀ := by linear_combination y₀ * hsum
    linarith

/-- Right radial-cut halfplane (with strict lower height `y₀` on the cut line) is convex. -/
theorem convex_cutFunc_ge (a b p : EuclideanSpace ℝ (Fin 2)) (s y₀ : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) |
      0 < cutFunc a b p s z ∨ (cutFunc a b p s z = 0 ∧ y₀ < orient2D a b z)} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  have hf := cutFunc_combo a b p s x y hsum
  have hyc := orient2D_combo a b x y hsum
  have hx_ge : 0 ≤ cutFunc a b p s x := by rcases hx with h | ⟨h, _⟩ <;> linarith
  have hy_ge : 0 ≤ cutFunc a b p s y := by rcases hy with h | ⟨h, _⟩ <;> linarith
  have hge : 0 ≤ cutFunc a b p s (t₁ • x + t₂ • y) := by nlinarith
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq.symm, ?_⟩
    have h1 : t₁ * cutFunc a b p s x = 0 := by nlinarith
    have h2 : t₂ * cutFunc a b p s y = 0 := by nlinarith
    have hcases : (t₁ > 0 ∧ y₀ < orient2D a b x) ∨ (t₂ > 0 ∧ y₀ < orient2D a b y) := by
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · right
        have ht₂_pos : 0 < t₂ := by linarith
        have hfy : cutFunc a b p s y = 0 := (mul_eq_zero.mp h2).resolve_left ht₂_pos.ne'
        rcases hy with hlt' | ⟨_, hgt'⟩
        · linarith
        · exact ⟨ht₂_pos, hgt'⟩
      · left
        have hfx : cutFunc a b p s x = 0 := (mul_eq_zero.mp h1).resolve_left ht₁_pos.ne'
        rcases hx with hlt' | ⟨_, hgt'⟩
        · linarith
        · exact ⟨ht₁_pos, hgt'⟩
    have hle1 : t₁ * y₀ ≤ t₁ * orient2D a b x := by
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · simp
      · have hfx : cutFunc a b p s x = 0 := (mul_eq_zero.mp h1).resolve_left ht₁_pos.ne'
        rcases hx with hlt' | ⟨_, hgt'⟩
        · linarith
        · nlinarith
    have hle2 : t₂ * y₀ ≤ t₂ * orient2D a b y := by
      rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
      · simp
      · have hfy : cutFunc a b p s y = 0 := (mul_eq_zero.mp h2).resolve_left ht₂_pos.ne'
        rcases hy with hlt' | ⟨_, hgt'⟩
        · linarith
        · nlinarith
    have hty : t₁ * y₀ + t₂ * y₀ = y₀ := by linear_combination y₀ * hsum
    rcases hcases with ⟨ht1, hgt1⟩ | ⟨ht2, hgt2⟩ <;> nlinarith

/-- Upper closed halfplane restricted on the boundary line to `lineProj ≤ c` is convex. -/
theorem convex_orient2D_nonneg_lineProj_le (a b : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) |
      0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ c)} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  have hyc := orient2D_combo a b x y hsum
  have hpc := lineProj_combo a b x y hsum
  have hx_ge : 0 ≤ orient2D a b x := by rcases hx with h | ⟨h, _⟩ <;> linarith
  have hy_ge : 0 ≤ orient2D a b y := by rcases hy with h | ⟨h, _⟩ <;> linarith
  have hge : 0 ≤ orient2D a b (t₁ • x + t₂ • y) := by nlinarith
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq.symm, ?_⟩
    have h1 : t₁ * orient2D a b x = 0 := by nlinarith
    have h2 : t₂ * orient2D a b y = 0 := by nlinarith
    have ht1' : t₁ * lineProj a b x ≤ t₁ * c := by
      rcases eq_or_lt_of_le ht₁ with rfl | hpos
      · simp
      · have h0 : orient2D a b x = 0 := (mul_eq_zero.mp h1).resolve_left hpos.ne'
        rcases hx with hlt' | ⟨_, hle'⟩
        · linarith
        · nlinarith
    have ht2' : t₂ * lineProj a b y ≤ t₂ * c := by
      rcases eq_or_lt_of_le ht₂ with rfl | hpos
      · simp
      · have h0 : orient2D a b y = 0 := (mul_eq_zero.mp h2).resolve_left hpos.ne'
        rcases hy with hlt' | ⟨_, hle'⟩
        · linarith
        · nlinarith
    have htc : t₁ * c + t₂ * c = c := by linear_combination c * hsum
    linarith

/-- Upper closed halfplane restricted on the boundary line to `c ≤ lineProj` is convex. -/
theorem convex_orient2D_nonneg_lineProj_ge (a b : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) |
      0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ c ≤ lineProj a b z)} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  have hyc := orient2D_combo a b x y hsum
  have hpc := lineProj_combo a b x y hsum
  have hx_ge : 0 ≤ orient2D a b x := by rcases hx with h | ⟨h, _⟩ <;> linarith
  have hy_ge : 0 ≤ orient2D a b y := by rcases hy with h | ⟨h, _⟩ <;> linarith
  have hge : 0 ≤ orient2D a b (t₁ • x + t₂ • y) := by nlinarith
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq.symm, ?_⟩
    have h1 : t₁ * orient2D a b x = 0 := by nlinarith
    have h2 : t₂ * orient2D a b y = 0 := by nlinarith
    have ht1' : t₁ * c ≤ t₁ * lineProj a b x := by
      rcases eq_or_lt_of_le ht₁ with rfl | hpos
      · simp
      · have h0 : orient2D a b x = 0 := (mul_eq_zero.mp h1).resolve_left hpos.ne'
        rcases hx with hlt' | ⟨_, hge'⟩
        · linarith
        · nlinarith
    have ht2' : t₂ * c ≤ t₂ * lineProj a b y := by
      rcases eq_or_lt_of_le ht₂ with rfl | hpos
      · simp
      · have h0 : orient2D a b y = 0 := (mul_eq_zero.mp h2).resolve_left hpos.ne'
        rcases hy with hlt' | ⟨_, hge'⟩
        · linarith
        · nlinarith
    have htc : t₁ * c + t₂ * c = c := by linear_combination c * hsum
    linarith

/-- Closed upper halfplane `{z | 0 ≤ orient2D a b z}` is convex. -/
theorem convex_orient2D_nonneg (a b : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ orient2D a b z} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  change 0 ≤ orient2D a b (t₁ • x + t₂ • y)
  have hx' : 0 ≤ orient2D a b x := hx
  have hy' : 0 ≤ orient2D a b y := hy
  rw [orient2D_combo a b x y hsum]
  nlinarith

/-- Closed lower halfplane `{z | orient2D a b z ≤ 0}` is convex. -/
theorem convex_orient2D_nonpos (a b : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | orient2D a b z ≤ 0} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  change orient2D a b (t₁ • x + t₂ • y) ≤ 0
  have hx' : orient2D a b x ≤ 0 := hx
  have hy' : orient2D a b y ≤ 0 := hy
  rw [orient2D_combo a b x y hsum]
  nlinarith

/-- A boundary point `p ∈ T` minimizing `orient2D a b` to `0` and minimizing (or maximizing)
`lineProj a b` among all `orient2D a b = 0` points in `T` is a convex hull vertex of `T`. -/
theorem mem_hullVertices_of_orient2D_min_lineProj_extreme {a b p : EuclideanSpace ℝ (Fin 2)}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hab : a ≠ b) (hpT : p ∈ T) (hp0 : orient2D a b p = 0)
    (hT_ge : ∀ x ∈ T, 0 ≤ orient2D a b x)
    (hextr : (∀ x ∈ T, orient2D a b x = 0 → lineProj a b p ≤ lineProj a b x) ∨
      (∀ x ∈ T, orient2D a b x = 0 → lineProj a b x ≤ lineProj a b p)) :
    p ∈ hullVertices T := by
  rw [mem_hullVertices_iff]
  refine ⟨hpT, subset_convexHull ℝ _ (Finset.mem_coe.mpr hpT), fun x hx y hy hp_open ↦ ?_⟩
  have hge_ch : ∀ z ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ orient2D a b z :=
    convexHull_min (fun z hz ↦ hT_ge z (Finset.mem_coe.mp hz)) (convex_orient2D_nonneg a b)
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ := hp_open
  have h0_comb : t₁ * orient2D a b x + t₂ * orient2D a b y = 0 := by
    rw [← orient2D_combo a b x y hsum, hcomb, hp0]
  have hx0 : orient2D a b x = 0 := by nlinarith [hge_ch x hx, hge_ch y hy]
  have hy0 : orient2D a b y = 0 := by nlinarith [hge_ch x hx, hge_ch y hy]
  have hp_comb : t₁ * lineProj a b x + t₂ * lineProj a b y = lineProj a b p := by
    rw [← lineProj_combo a b x y hsum, hcomb]
  rcases hextr with hmin | hmax
  · have hbound : ∀ z ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))),
        0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b p ≤ lineProj a b z) :=
      convexHull_min (fun z hz ↦ by
        have hzg := hT_ge z (Finset.mem_coe.mp hz)
        rcases lt_or_eq_of_le hzg with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq.symm, hmin z (Finset.mem_coe.mp hz) heq.symm⟩)
        (convex_orient2D_nonneg_lineProj_ge a b (lineProj a b p))
    have hpx : lineProj a b p ≤ lineProj a b x := by
      rcases hbound x hx with h | ⟨_, h⟩
      · linarith
      · exact h
    have hpy : lineProj a b p ≤ lineProj a b y := by
      rcases hbound y hy with h | ⟨_, h⟩
      · linarith
      · exact h
    have htp : t₁ * lineProj a b p + t₂ * lineProj a b p = lineProj a b p := by
      linear_combination lineProj a b p * hsum
    have hx_eq : lineProj a b x = lineProj a b p := by nlinarith
    exact eq_of_orient2D_zero_of_lineProj_eq hab hx0 hp0 hx_eq
  · have hbound : ∀ z ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))),
        0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b p) :=
      convexHull_min (fun z hz ↦ by
        have hzg := hT_ge z (Finset.mem_coe.mp hz)
        rcases lt_or_eq_of_le hzg with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq.symm, hmax z (Finset.mem_coe.mp hz) heq.symm⟩)
        (convex_orient2D_nonneg_lineProj_le a b (lineProj a b p))
    have hpx : lineProj a b x ≤ lineProj a b p := by
      rcases hbound x hx with h | ⟨_, h⟩
      · linarith
      · exact h
    have hpy : lineProj a b y ≤ lineProj a b p := by
      rcases hbound y hy with h | ⟨_, h⟩
      · linarith
      · exact h
    have htp : t₁ * lineProj a b p + t₂ * lineProj a b p = lineProj a b p := by
      linear_combination lineProj a b p * hsum
    have hx_eq : lineProj a b x = lineProj a b p := by nlinarith
    exact eq_of_orient2D_zero_of_lineProj_eq hab hx0 hp0 hx_eq

/-- Strictly sorting a finite point set lying on the line `a → b` by `lineProj a b`. -/
theorem exists_strictly_sorted_line_order {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {L_pts : Finset (EuclideanSpace ℝ (Fin 2))} (hL : ∀ p ∈ L_pts, orient2D a b p = 0) :
    ∃ ord : List (EuclideanSpace ℝ (Fin 2)),
      ord.Nodup ∧ (∀ p, p ∈ ord ↔ p ∈ L_pts) ∧
      ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
        i < j → lineProj a b ord[i] < lineProj a b ord[j] := by
  classical
  let ord := L_pts.toList.mergeSort (fun x y ↦ decide (lineProj a b x ≤ lineProj a b y))
  have hperm : ord.Perm L_pts.toList := List.mergeSort_perm _ _
  have hnd : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList L_pts)
  have hmem : ∀ p, p ∈ ord ↔ p ∈ L_pts := fun p ↦ by rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : ord.Pairwise (fun x y ↦ lineProj a b x ≤ lineProj a b y) := by
    have hp := List.pairwise_mergeSort (le := fun x y ↦ decide (lineProj a b x ≤ lineProj a b y))
      (fun x y z h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun x y ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (lineProj a b x) (lineProj a b y) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      L_pts.toList
    exact hp.imp fun h ↦ of_decide_eq_true h
  refine ⟨ord, hnd, hmem, fun i j hi hj hij ↦ ?_⟩
  have hle : lineProj a b ord[i] ≤ lineProj a b ord[j] :=
    List.pairwise_iff_getElem.mp hsorted i j hi hj hij
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hpeq := eq_of_orient2D_zero_of_lineProj_eq hab
    (hL _ ((hmem _).mp (List.getElem_mem hi)))
    (hL _ ((hmem _).mp (List.getElem_mem hj))) heq
  have := (List.Nodup.getElem_inj_iff hnd).mp hpeq
  omega

/-- A strictly `lineProj`-sorted list on `a → b` is a non-crossing path sequence of its elements. -/
theorem isNoncrossingPathSeq_of_line_order {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hL : ∀ p ∈ ord, orient2D a b p = 0)
    (hsort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j]) :
    IsNoncrossingPathSeq ord.toFinset ord := by
  have hnd : ord.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    ext; dsimp only
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsort i j hi hj hlt; rw [heq] at this; exact lt_irrefl _ this
    · have := hsort j i hj hi hgt; rw [heq] at this; exact lt_irrefl _ this
  rw [isNoncrossingPathSeq_iff]
  refine ⟨hnd, fun p hp ↦ List.mem_toFinset.mpr hp, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro z hz_open hz_mem
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩ := hz_open
    obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hz_mem))
    have hlt := hsort i (i + 1) (by omega) hi (by omega)
    have ht1c : t₁ * lineProj a b ord[i] + t₂ * lineProj a b ord[i] = lineProj a b ord[i] := by
      linear_combination lineProj a b ord[i] * hsum
    have ht2c : t₁ * lineProj a b ord[i + 1] + t₂ * lineProj a b ord[i + 1] =
        lineProj a b ord[i + 1] := by
      linear_combination lineProj a b ord[i + 1] * hsum
    have hproj_z : lineProj a b ord[i] < lineProj a b ord[m] ∧
        lineProj a b ord[m] < lineProj a b ord[i + 1] := by
      rw [hm_eq, lineProj_combo a b _ _ hsum]; constructor <;> nlinarith
    rcases lt_trichotomy m i with hlt1 | rfl | hgt1
    · have := hsort m i hm (by omega) hlt1; linarith
    · linarith
    · rcases lt_trichotomy m (i + 1) with hlt2 | rfl | hgt2
      · omega
      · linarith
      · have := hsort (i + 1) m hi hm hgt2; linarith
  · rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, hsum1, rfl⟩ := hz1
    obtain ⟨s₁, s₂, hs₁, hs₂, hsum2, heq⟩ := hz2
    have h1 := hsort i (i + 1) (by omega) hi (by omega)
    have h2 := hsort j (j + 1) (by omega) hj (by omega)
    have hp1 : lineProj a b ord[i] ≤ lineProj a b (t₁ • ord[i] + t₂ • ord[i + 1]) ∧
        lineProj a b (t₁ • ord[i] + t₂ • ord[i + 1]) ≤ lineProj a b ord[i + 1] := by
      have c1 : t₁ * lineProj a b ord[i] + t₂ * lineProj a b ord[i] = lineProj a b ord[i] := by
        linear_combination lineProj a b ord[i] * hsum1
      have c2 : t₁ * lineProj a b ord[i + 1] + t₂ * lineProj a b ord[i + 1] =
          lineProj a b ord[i + 1] := by
        linear_combination lineProj a b ord[i + 1] * hsum1
      rw [lineProj_combo a b _ _ hsum1]; constructor <;> nlinarith
    have hp2 : lineProj a b ord[j] ≤ lineProj a b (t₁ • ord[i] + t₂ • ord[i + 1]) ∧
        lineProj a b (t₁ • ord[i] + t₂ • ord[i + 1]) ≤ lineProj a b ord[j + 1] := by
      have c1 : s₁ * lineProj a b ord[j] + s₂ * lineProj a b ord[j] = lineProj a b ord[j] := by
        linear_combination lineProj a b ord[j] * hsum2
      have c2 : s₁ * lineProj a b ord[j + 1] + s₂ * lineProj a b ord[j + 1] =
          lineProj a b ord[j + 1] := by
        linear_combination lineProj a b ord[j + 1] * hsum2
      rw [← heq, lineProj_combo a b _ _ hsum2]; constructor <;> nlinarith
    have hor_z : orient2D a b (t₁ • ord[i] + t₂ • ord[i + 1]) = 0 := by
      rw [orient2D_combo a b _ _ hsum1, hL _ (List.getElem_mem (by omega)),
        hL _ (List.getElem_mem hi)]; ring
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · by_cases hadj : i + 1 = j
      · have heq_p : lineProj a b (t₁ • ord[i] + t₂ • ord[i + 1]) = lineProj a b ord[i + 1] := by
          have : ord[i + 1] = ord[j] := by congr 1
          rw [← this] at hp2; linarith
        have hz_eq := eq_of_orient2D_zero_of_lineProj_eq hab hor_z
          (hL _ (List.getElem_mem hi)) heq_p
        have hord_eq : ord[i + 1] = ord[j] := by congr 1
        exact ⟨Or.inr hz_eq, Or.inl (hz_eq.trans hord_eq)⟩
      · have hmid := hsort (i + 1) j hi (by omega) (by omega); linarith
    · by_cases hadj : j + 1 = i
      · have heq_p : lineProj a b (t₁ • ord[i] + t₂ • ord[i + 1]) = lineProj a b ord[i] := by
          have : ord[j + 1] = ord[i] := by congr 1
          rw [this] at hp2; linarith
        have hz_eq := eq_of_orient2D_zero_of_lineProj_eq hab hor_z
          (hL _ (List.getElem_mem (by omega))) heq_p
        have hord_eq : ord[j + 1] = ord[i] := by congr 1
        exact ⟨Or.inl hz_eq, Or.inr (hz_eq.trans hord_eq.symm)⟩
      · have hmid := hsort (j + 1) i hj (by omega) (by omega); linarith

/-! ### 2. Convex-Separated Path Concatenation (Bridge and Shared-Endpoint Join) -/

/-- Endpoint membership from segment minus open segment. -/
private theorem mem_pair_of_mem_segment_not_openSegment
    {u v z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segment ℝ u v) (hno : z ∉ openSegment ℝ u v) :
    z = u ∨ z = v := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩ := hz
  by_cases h1 : t₁ = 0
  · right; have h2 : t₂ = 1 := by linarith
    simp [h1, h2]
  · by_cases h2 : t₂ = 0
    · left; have h1' : t₁ = 1 := by linarith
      simp [h1', h2]
    · exfalso
      exact hno ⟨t₁, t₂, lt_of_le_of_ne ht₁ (Ne.symm h1), lt_of_le_of_ne ht₂ (Ne.symm h2),
        hsum, rfl⟩

/-- **Bridge Concatenation**: Joining two non-crossing paths `l₁` in `S₁` (ending at `w₁`) and
`l₂` in `S₂` (starting at `w₂`) by a bridge edge `w₁ → w₂` produces a non-crossing path in
`S₁ ∪ S₂` whenever `convexHull S₁` and `convexHull S₂` are disjoint and the bridge segment meets
each hull only at its endpoint. -/
theorem isNoncrossingPathSeq_append_bridge
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))} {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hl₁ : IsNoncrossingPathSeq S₁ l₁) (hl₂ : IsNoncrossingPathSeq S₂ l₂)
    (hlast₁ : l₁.getLast? = some w₁) (hhead₂ : l₂.head? = some w₂)
    (hdisj : Disjoint (convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (hseg₁ : segment ℝ w₁ w₂ ∩ convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {w₁})
    (hseg₂ : segment ℝ w₁ w₂ ∩ convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {w₂}) :
    IsNoncrossingPathSeq (S₁ ∪ S₂) (l₁ ++ l₂) := by
  rcases isNoncrossingPathSeq_iff.mp hl₁ with ⟨hnd₁, hmem₁, hopen₁, hnc₁⟩
  rcases isNoncrossingPathSeq_iff.mp hl₂ with ⟨hnd₂, hmem₂, hopen₂, hnc₂⟩
  have hne₁ : l₁ ≠ [] := fun h ↦ by simp [h] at hlast₁
  have hne₂ : l₂ ≠ [] := fun h ↦ by simp [h] at hhead₂
  have hlen₁_pos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
  have hlen₂_pos : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
  have hw₁_eq : l₁[l₁.length - 1]'(by omega) = w₁ := by
    have := List.getLast?_eq_some_getLast hne₁
    rw [hlast₁, Option.some.injEq] at this
    rw [← List.getLast_eq_getElem]; exact this.symm
  have hw₂_eq : l₂[0]'hlen₂_pos = w₂ := by
    have := List.head?_eq_some_head hne₂
    rw [hhead₂, Option.some.injEq] at this
    rw [← List.head_eq_getElem]; exact this.symm
  have hw₁S₁ : w₁ ∈ S₁ := hmem₁ w₁ (List.mem_of_getLast? hlast₁)
  have hw₂S₂ : w₂ ∈ S₂ := hmem₂ w₂ (List.mem_of_head? hhead₂)
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ Set.disjoint_left.mp hdisj
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₁S₁))
    (h ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₂S₂))
  have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp hdisj
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₁))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₂))
  have hnd : (l₁ ++ l₂).Nodup := List.nodup_append.mpr ⟨hnd₁, hnd₂, fun x hx₁ y hx₂ hxy ↦
    Finset.disjoint_left.mp hdisj_S (hmem₁ x hx₁) (hxy ▸ hmem₂ y hx₂)⟩
  have hmem : ∀ p ∈ l₁ ++ l₂, p ∈ S₁ ∪ S₂ := by
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact Finset.mem_union_left _ (hmem₁ p h)
    · exact Finset.mem_union_right _ (hmem₂ p h)
  -- Helper: classify each edge index `i` of `l₁ ++ l₂` into left (`i + 1 < l₁.length`),
  -- bridge (`i + 1 = l₁.length`), or right (`l₁.length ≤ i`).
  have hedge_left : ∀ (i : ℕ) (hi : i + 1 < l₁.length),
      (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = l₁[i]'(by omega) ∧
      (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = l₁[i + 1]'hi := fun i hi ↦
    ⟨List.getElem_append_left (by omega), List.getElem_append_left hi⟩
  have hedge_bridge : ∀ (i : ℕ) (hi : i + 1 = l₁.length),
      (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = w₁ ∧
      (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = w₂ := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rw [List.getElem_append_left (by omega), ← hw₁_eq]; congr 1; omega
    · rw [List.getElem_append_right (by omega), ← hw₂_eq]; congr 1; omega
  have hedge_right : ∀ (i : ℕ) (hi : i + 1 < (l₁ ++ l₂).length) (hge : l₁.length ≤ i),
      (l₁ ++ l₂)[i]'(by omega) = l₂[i - l₁.length]'(by rw [List.length_append] at hi; omega) ∧
      (l₁ ++ l₂)[i + 1]'hi = l₂[i - l₁.length + 1]'(by rw [List.length_append] at hi; omega) := by
    intro i hi hge
    refine ⟨List.getElem_append_right hge, ?_⟩
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  have hseg_in_ch₁ : ∀ (i : ℕ) (hi : i + 1 < l₁.length),
      segment ℝ (l₁[i]'(by omega)) (l₁[i + 1]'hi) ⊆
        convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin 2))) := fun i hi ↦
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₁ _ (List.getElem_mem (by omega)))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₁ _ (List.getElem_mem hi))))
  have hseg_in_ch₂ : ∀ (i : ℕ) (hi : i + 1 < l₂.length),
      segment ℝ (l₂[i]'(by omega)) (l₂[i + 1]'hi) ⊆
        convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) := fun i hi ↦
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₂ _ (List.getElem_mem (by omega)))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₂ _ (List.getElem_mem hi))))
  have hnc_left_bridge : ∀ (i : ℕ) (hi : i + 1 < l₁.length),
      SegmentsNoncrossing (l₁[i]'(by omega)) (l₁[i + 1]'hi) w₁ w₂ := by
    intro i hi
    rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    have hzw₁ : z = w₁ := Set.mem_singleton_iff.mp (hseg₁ ⟨hz2, hseg_in_ch₁ i hi hz1⟩)
    subst z
    have hno : w₁ ∉ openSegment ℝ (l₁[i]'(by omega)) (l₁[i + 1]'hi) :=
      fun h ↦ Set.disjoint_left.mp (hopen₁ i hi) h (Finset.mem_coe.mpr hw₁S₁)
    rcases mem_pair_of_mem_segment_not_openSegment hz1 hno with h | h <;> simp [h]
  have hnc_right_bridge : ∀ (i : ℕ) (hi : i + 1 < l₂.length),
      SegmentsNoncrossing (l₂[i]'(by omega)) (l₂[i + 1]'hi) w₁ w₂ := by
    intro i hi
    rw [segmentsNoncrossing_iff]
    intro z ⟨hz1, hz2⟩
    have hzw₂ : z = w₂ := Set.mem_singleton_iff.mp (hseg₂ ⟨hz2, hseg_in_ch₂ i hi hz1⟩)
    subst z
    have hno : w₂ ∉ openSegment ℝ (l₂[i]'(by omega)) (l₂[i + 1]'hi) :=
      fun h ↦ Set.disjoint_left.mp (hopen₂ i hi) h (Finset.mem_coe.mpr hw₂S₂)
    rcases mem_pair_of_mem_segment_not_openSegment hz1 hno with h | h <;> simp [h]
  rw [isNoncrossingPathSeq_iff]
  refine ⟨hnd, hmem, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro z hz_open hz_S
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz_S) with hz₁ | hz₂
    · rcases lt_trichotomy (i + 1) l₁.length with hlt | heq | hgt
      · obtain ⟨ha, hb⟩ := hedge_left i hlt
        rw [ha, hb] at hz_open
        exact Set.disjoint_left.mp (hopen₁ i hlt) hz_open (Finset.mem_coe.mpr hz₁)
      · obtain ⟨ha, hb⟩ := hedge_bridge i heq
        rw [ha, hb] at hz_open
        have hzw : z = w₁ := Set.mem_singleton_iff.mp
          (hseg₁ ⟨openSegment_subset_segment ℝ _ _ hz_open,
            subset_convexHull ℝ _ (Finset.mem_coe.mpr hz₁)⟩)
        exact left_notMem_openSegment_of_ne hw₁₂ (hzw ▸ hz_open)
      · obtain ⟨ha, hb⟩ := hedge_right i hi (by omega)
        rw [ha, hb] at hz_open
        exact Set.disjoint_left.mp hdisj (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz₁))
          (hseg_in_ch₂ (i - l₁.length) (by rw [List.length_append] at hi; omega)
            (openSegment_subset_segment ℝ _ _ hz_open))
    · rcases lt_trichotomy (i + 1) l₁.length with hlt | heq | hgt
      · obtain ⟨ha, hb⟩ := hedge_left i hlt
        rw [ha, hb] at hz_open
        exact Set.disjoint_left.mp hdisj
          (hseg_in_ch₁ i hlt (openSegment_subset_segment ℝ _ _ hz_open))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz₂))
      · obtain ⟨ha, hb⟩ := hedge_bridge i heq
        rw [ha, hb] at hz_open
        have hzw : z = w₂ := Set.mem_singleton_iff.mp
          (hseg₂ ⟨openSegment_subset_segment ℝ _ _ hz_open,
            subset_convexHull ℝ _ (Finset.mem_coe.mpr hz₂)⟩)
        exact right_notMem_openSegment_of_ne hw₁₂ (hzw ▸ hz_open)
      · obtain ⟨ha, hb⟩ := hedge_right i hi (by omega)
        rw [ha, hb] at hz_open
        exact Set.disjoint_left.mp (hopen₂ (i - l₁.length)
          (by rw [List.length_append] at hi; omega)) hz_open (Finset.mem_coe.mpr hz₂)
  · rcases lt_trichotomy (i + 1) l₁.length with hiL | hiB | hiR <;>
    rcases lt_trichotomy (j + 1) l₁.length with hjL | hjB | hjR
    · obtain ⟨ha1, hb1⟩ := hedge_left i hiL; obtain ⟨ha2, hb2⟩ := hedge_left j hjL
      rw [ha1, hb1, ha2, hb2]; exact hnc₁ i j hiL hjL hij
    · obtain ⟨ha1, hb1⟩ := hedge_left i hiL; obtain ⟨ha2, hb2⟩ := hedge_bridge j hjB
      rw [ha1, hb1, ha2, hb2]; exact hnc_left_bridge i hiL
    · obtain ⟨ha1, hb1⟩ := hedge_left i hiL
      obtain ⟨ha2, hb2⟩ := hedge_right j hj (by omega)
      rw [ha1, hb1, ha2, hb2, segmentsNoncrossing_iff]
      intro z ⟨hz1, hz2⟩
      exact False.elim (Set.disjoint_left.mp hdisj (hseg_in_ch₁ i hiL hz1)
        (hseg_in_ch₂ (j - l₁.length) (by rw [List.length_append] at hj; omega) hz2))
    · obtain ⟨ha1, hb1⟩ := hedge_bridge i hiB; obtain ⟨ha2, hb2⟩ := hedge_left j hjL
      rw [ha1, hb1, ha2, hb2]; exact (hnc_left_bridge j hjL).symm
    · omega
    · obtain ⟨ha1, hb1⟩ := hedge_bridge i hiB
      obtain ⟨ha2, hb2⟩ := hedge_right j hj (by omega)
      rw [ha1, hb1, ha2, hb2]
      exact (hnc_right_bridge (j - l₁.length) (by rw [List.length_append] at hj; omega)).symm
    · obtain ⟨ha1, hb1⟩ := hedge_right i hi (by omega)
      obtain ⟨ha2, hb2⟩ := hedge_left j hjL
      rw [ha1, hb1, ha2, hb2, segmentsNoncrossing_iff]
      intro z ⟨hz1, hz2⟩
      exact False.elim (Set.disjoint_left.mp hdisj (hseg_in_ch₁ j hjL hz2)
        (hseg_in_ch₂ (i - l₁.length) (by rw [List.length_append] at hi; omega) hz1))
    · obtain ⟨ha1, hb1⟩ := hedge_right i hi (by omega)
      obtain ⟨ha2, hb2⟩ := hedge_bridge j hjB
      rw [ha1, hb1, ha2, hb2]
      exact hnc_right_bridge (i - l₁.length) (by rw [List.length_append] at hi; omega)
    · obtain ⟨ha1, hb1⟩ := hedge_right i hi (by omega)
      obtain ⟨ha2, hb2⟩ := hedge_right j hj (by omega)
      rw [ha1, hb1, ha2, hb2]
      exact hnc₂ (i - l₁.length) (j - l₁.length) (by rw [List.length_append] at hi; omega)
        (by rw [List.length_append] at hj; omega) (by omega)

/-- **Shared-Endpoint Join**: Joining two non-crossing paths `l₁` in `S₁` (ending at `w`) and
`l₂` in `S₂` (starting at `w`) into `l₁ ++ l₂.tail` produces a non-crossing path in `S₁ ∪ S₂`
whenever `convexHull S₁ ∩ convexHull S₂ ⊆ {w}`. -/
theorem isNoncrossingPathSeq_append_join
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2)}
    (hl₁ : IsNoncrossingPathSeq S₁ l₁) (hl₂ : IsNoncrossingPathSeq S₂ l₂)
    (hlast₁ : l₁.getLast? = some w) (hhead₂ : l₂.head? = some w)
    (hinter : convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {w}) :
    IsNoncrossingPathSeq (S₁ ∪ S₂) (l₁ ++ l₂.tail) := by
  rcases isNoncrossingPathSeq_iff.mp hl₁ with ⟨hnd₁, hmem₁, hopen₁, hnc₁⟩
  rcases isNoncrossingPathSeq_iff.mp hl₂ with ⟨hnd₂, hmem₂, hopen₂, hnc₂⟩
  cases l₂ with
  | nil => simp at hhead₂
  | cons w' tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead₂
      subst w'
      simp only [List.tail_cons]
      have hne₁ : l₁ ≠ [] := fun h ↦ by simp [h] at hlast₁
      have hlen₁_pos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
      have hw_last : l₁[l₁.length - 1]'(by omega) = w := by
        have := List.getLast?_eq_some_getLast hne₁
        rw [hlast₁, Option.some.injEq] at this
        rw [← List.getLast_eq_getElem]; exact this.symm
      have hwS₁ : w ∈ S₁ := hmem₁ w (List.mem_of_getLast? hlast₁)
      have hwS₂ : w ∈ S₂ := hmem₂ w (by simp)
      rcases List.nodup_cons.mp hnd₂ with ⟨hw_not_tail, hnd_tail⟩
      have hnd : (l₁ ++ tail).Nodup := by
        refine List.nodup_append.mpr ⟨hnd₁, hnd_tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
        subst hxy
        have hx_eq : x = w := Set.mem_singleton_iff.mp (hinter
          ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₁ x hx₁)),
           subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₂ x (by simp [hy₂])))⟩)
        exact hw_not_tail (hx_eq ▸ hy₂)
      have hmem : ∀ p ∈ l₁ ++ tail, p ∈ S₁ ∪ S₂ := by
        intro p hp; rcases List.mem_append.mp hp with h | h
        · exact Finset.mem_union_left _ (hmem₁ p h)
        · exact Finset.mem_union_right _ (hmem₂ p (by simp [h]))
      have hseg_in_ch₁ : ∀ (i : ℕ) (hi : i + 1 < l₁.length),
          segment ℝ (l₁[i]'(by omega)) (l₁[i + 1]'hi) ⊆
            convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin 2))) := fun i hi ↦
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₁ _ (List.getElem_mem (by omega)))))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₁ _ (List.getElem_mem hi))))
      have hseg_in_ch₂ : ∀ (j : ℕ) (hj : j + 1 < (w :: tail).length),
          segment ℝ ((w :: tail)[j]'(by omega)) ((w :: tail)[j + 1]'hj) ⊆
            convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) := fun j hj ↦
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₂ _ (List.getElem_mem (by omega)))))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem₂ _ (List.getElem_mem hj))))
      have hedge_right : ∀ (i : ℕ) (hi : i + 1 < (l₁ ++ tail).length) (hge : l₁.length - 1 ≤ i),
          (l₁ ++ tail)[i]'(by omega) =
            (w :: tail)[i - (l₁.length - 1)]'(by simp at hi ⊢; omega) ∧
          (l₁ ++ tail)[i + 1]'hi =
            (w :: tail)[i - (l₁.length - 1) + 1]'(by simp at hi ⊢; omega) := by
        intro i hi hge
        by_cases heq : i = l₁.length - 1
        · subst heq
          refine ⟨?_, ?_⟩
          · rw [List.getElem_append_left (by omega), hw_last]; simp
          · rw [List.getElem_append_right (by omega)]
            simp [show l₁.length - 1 + 1 - l₁.length = 0 by omega]
        · refine ⟨?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]
            symm
            rw [List.getElem_cons]
            have hne0 : i - (l₁.length - 1) ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte]
            congr 1; omega
          · rw [List.getElem_append_right (by omega)]
            symm
            rw [List.getElem_cons]
            have hne0 : i - (l₁.length - 1) + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte]
            congr 1; omega
      rw [isNoncrossingPathSeq_iff]
      refine ⟨hnd, hmem, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
      · rw [Set.disjoint_left]
        intro z hz_open hz_S
        by_cases hlt : i + 1 < l₁.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt] at hz_open
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz_S) with hz₁ | hz₂
          · exact Set.disjoint_left.mp (hopen₁ i hlt) hz_open (Finset.mem_coe.mpr hz₁)
          · have hzw : z = w := Set.mem_singleton_iff.mp (hinter
              ⟨hseg_in_ch₁ i hlt (openSegment_subset_segment ℝ _ _ hz_open),
               subset_convexHull ℝ _ (Finset.mem_coe.mpr hz₂)⟩)
            exact Set.disjoint_left.mp (hopen₁ i hlt) (hzw ▸ hz_open) (Finset.mem_coe.mpr hwS₁)
        · obtain ⟨ha, hb⟩ := hedge_right i hi (by omega)
          rw [ha, hb] at hz_open
          have hj' : i - (l₁.length - 1) + 1 < (w :: tail).length := by simp at hi ⊢; omega
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz_S) with hz₁ | hz₂
          · have hzw : z = w := Set.mem_singleton_iff.mp (hinter
              ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hz₁),
               hseg_in_ch₂ (i - (l₁.length - 1)) hj' (openSegment_subset_segment ℝ _ _ hz_open)⟩)
            exact Set.disjoint_left.mp (hopen₂ (i - (l₁.length - 1)) hj') (hzw ▸ hz_open)
              (Finset.mem_coe.mpr hwS₂)
          · exact Set.disjoint_left.mp (hopen₂ (i - (l₁.length - 1)) hj') hz_open
              (Finset.mem_coe.mpr hz₂)
      · by_cases hiL : i + 1 < l₁.length <;> by_cases hjL : j + 1 < l₁.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hiL,
            List.getElem_append_left (by omega), List.getElem_append_left hjL]
          exact hnc₁ i j hiL hjL hij
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hiL]
          obtain ⟨ha2, hb2⟩ := hedge_right j hj (by omega)
          rw [ha2, hb2, segmentsNoncrossing_iff]
          intro z ⟨hz1, hz2⟩
          have hj' : j - (l₁.length - 1) + 1 < (w :: tail).length := by simp at hj ⊢; omega
          have hzw : z = w := Set.mem_singleton_iff.mp
            (hinter ⟨hseg_in_ch₁ i hiL hz1, hseg_in_ch₂ (j - (l₁.length - 1)) hj' hz2⟩)
          subst z
          have hno1 : w ∉ openSegment ℝ (l₁[i]'(by omega)) (l₁[i + 1]'hiL) :=
            fun h ↦ Set.disjoint_left.mp (hopen₁ i hiL) h (Finset.mem_coe.mpr hwS₁)
          have hno2 : w ∉ openSegment ℝ ((w :: tail)[j - (l₁.length - 1)]'(by omega))
              ((w :: tail)[j - (l₁.length - 1) + 1]'hj') :=
            fun h ↦ Set.disjoint_left.mp (hopen₂ (j - (l₁.length - 1)) hj') h
              (Finset.mem_coe.mpr hwS₂)
          refine ⟨?_, ?_⟩
          · rcases mem_pair_of_mem_segment_not_openSegment hz1 hno1 with h | h
            · exact Or.inl h
            · exact Or.inr h
          · rcases mem_pair_of_mem_segment_not_openSegment hz2 hno2 with h | h
            · exact Or.inl h
            · exact Or.inr h
        · obtain ⟨ha1, hb1⟩ := hedge_right i hi (by omega)
          rw [ha1, hb1, List.getElem_append_left (by omega), List.getElem_append_left hjL,
            segmentsNoncrossing_iff]
          intro z ⟨hz1, hz2⟩
          have hi' : i - (l₁.length - 1) + 1 < (w :: tail).length := by simp at hi ⊢; omega
          have hzw : z = w := Set.mem_singleton_iff.mp
            (hinter ⟨hseg_in_ch₁ j hjL hz2, hseg_in_ch₂ (i - (l₁.length - 1)) hi' hz1⟩)
          subst z
          have hno1 : w ∉ openSegment ℝ ((w :: tail)[i - (l₁.length - 1)]'(by omega))
              ((w :: tail)[i - (l₁.length - 1) + 1]'hi') :=
            fun h ↦ Set.disjoint_left.mp (hopen₂ (i - (l₁.length - 1)) hi') h
              (Finset.mem_coe.mpr hwS₂)
          have hno2 : w ∉ openSegment ℝ (l₁[j]'(by omega)) (l₁[j + 1]'hjL) :=
            fun h ↦ Set.disjoint_left.mp (hopen₁ j hjL) h (Finset.mem_coe.mpr hwS₁)
          refine ⟨?_, ?_⟩
          · rcases mem_pair_of_mem_segment_not_openSegment hz1 hno1 with h | h
            · exact Or.inl h
            · exact Or.inr h
          · rcases mem_pair_of_mem_segment_not_openSegment hz2 hno2 with h | h
            · exact Or.inl h
            · exact Or.inr h
        · obtain ⟨ha1, hb1⟩ := hedge_right i hi (by omega)
          obtain ⟨ha2, hb2⟩ := hedge_right j hj (by omega)
          rw [ha1, hb1, ha2, hb2]
          exact hnc₂ (i - (l₁.length - 1)) (j - (l₁.length - 1))
            (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)

/-! ### 3. `010`-Avoiding Sequences and Radial-Sweep Realization (`lem:1side`) -/

/-- A binary sequence `σ : List Bool` is *`010`-avoiding* if no three consecutive entries equal
`[false, true, false]`. -/
def IsZeroOneZeroAvoiding (σ : List Bool) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < σ.length), ¬ (σ[i] = false ∧ σ[i + 1] = true ∧ σ[i + 2] = false)

/-- Characterization of `IsZeroOneZeroAvoiding`. -/
theorem isZeroOneZeroAvoiding_iff {σ : List Bool} :
    IsZeroOneZeroAvoiding σ ↔
      ∀ (i : ℕ) (hi : i + 2 < σ.length),
        ¬ (σ[i] = false ∧ σ[i + 1] = true ∧ σ[i + 2] = false) := by
  unfold IsZeroOneZeroAvoiding; rfl

/-- Radial partition of a finite upper-halfplane set `U` around pivot `p` on line `a → b`: splits
`U` into `U₁` (`U₁.card = m`) and `U₂ = U \ U₁` separated by a cut slope `s` and height `y₀`. -/
theorem exists_radial_split {a b p : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {U : Finset (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ u ∈ U, 0 < orient2D a b u) {m : ℕ} (hm1 : 1 ≤ m) (hmU : m ≤ U.card) :
    ∃ (U₁ U₂ : Finset (EuclideanSpace ℝ (Fin 2))) (s y₀ : ℝ),
      U₁ ∪ U₂ = U ∧ Disjoint U₁ U₂ ∧ U₁.card = m ∧ 0 < y₀ ∧
      (∀ u ∈ U₁, cutFunc a b p s u < 0 ∨ (cutFunc a b p s u = 0 ∧ orient2D a b u ≤ y₀)) ∧
      (∀ u ∈ U₂, 0 < cutFunc a b p s u ∨ (cutFunc a b p s u = 0 ∧ y₀ < orient2D a b u)) ∧
      (∀ u ∈ U, cutFunc a b p s u < 0 ∨ (cutFunc a b p s u = 0 ∧ orient2D a b u ≤ y₀) →
        u ∈ U₁) := by
  classical
  let leRad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool := fun u v ↦
    decide (raySlope a b p u < raySlope a b p v ∨
      (raySlope a b p u = raySlope a b p v ∧ orient2D a b u ≤ orient2D a b v))
  let L := U.toList.mergeSort leRad
  have hperm : L.Perm U.toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList U)
  have hlen : L.length = U.card := hperm.length_eq.trans (Finset.length_toList U)
  have hmem : ∀ x, x ∈ L ↔ x ∈ U := fun x ↦ by rw [hperm.mem_iff, Finset.mem_toList]
  have hpw : L.Pairwise (fun u v ↦ raySlope a b p u < raySlope a b p v ∨
      (raySlope a b p u = raySlope a b p v ∧ orient2D a b u ≤ orient2D a b v)) := by
    have hsort := List.pairwise_mergeSort (le := leRad)
      (fun x y z h1 h2 ↦ by
        rcases of_decide_eq_true h1 with h1l | ⟨h1e, h1y⟩ <;>
        rcases of_decide_eq_true h2 with h2l | ⟨h2e, h2y⟩
        · exact decide_eq_true (Or.inl (h1l.trans h2l))
        · exact decide_eq_true (Or.inl (h2e ▸ h1l))
        · exact decide_eq_true (Or.inl (h1e.symm ▸ h2l))
        · exact decide_eq_true (Or.inr ⟨h1e.trans h2e, h1y.trans h2y⟩))
      (fun x y ↦ by
        rw [Bool.or_eq_true]
        rcases lt_trichotomy (raySlope a b p x) (raySlope a b p y) with hlt | heq | hgt
        · exact Or.inl (decide_eq_true (Or.inl hlt))
        · rcases le_total (orient2D a b x) (orient2D a b y) with hle | hge
          · exact Or.inl (decide_eq_true (Or.inr ⟨heq, hle⟩))
          · exact Or.inr (decide_eq_true (Or.inr ⟨heq.symm, hge⟩))
        · exact Or.inr (decide_eq_true (Or.inl hgt)))
      U.toList
    exact hsort.imp fun h ↦ of_decide_eq_true h
  have hstrict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      raySlope a b p L[i] < raySlope a b p L[j] ∨
        (raySlope a b p L[i] = raySlope a b p L[j] ∧ orient2D a b L[i] < orient2D a b L[j]) := by
    intro i j hi hj hij
    rcases List.pairwise_iff_getElem.mp hpw i j hi hj hij with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, lt_of_le_of_ne hle fun hy_eq ↦ ?_⟩
      have hui : 0 < orient2D a b L[i] := hU _ ((hmem _).mp (List.getElem_mem hi))
      have huj : 0 < orient2D a b L[j] := hU _ ((hmem _).mp (List.getElem_mem hj))
      have hproj_eq : lineProj a b L[i] = lineProj a b L[j] := by
        rw [raySlope_eq, raySlope_eq, hy_eq] at heq
        have h1 := (div_left_inj₀ huj.ne').mp heq
        linarith
      have hor_diff : orient2D a b (L[i] - L[j] + a) = 0 := by
        rw [orient2D_eq]; simp only [PiLp.add_apply, PiLp.sub_apply]
        rw [orient2D_eq, orient2D_eq] at hy_eq; linarith
      have hproj_diff : lineProj a b (L[i] - L[j] + a) = lineProj a b a := by
        rw [lineProj_eq, lineProj_eq]; simp only [PiLp.add_apply, PiLp.sub_apply]
        rw [lineProj_eq, lineProj_eq] at hproj_eq; linarith
      have hdiff0 := eq_of_orient2D_zero_of_lineProj_eq hab hor_diff (orient2D_self_outer a b)
        hproj_diff
      have hLiLj : L[i] = L[j] := eq_of_coord_eq
        (by have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hdiff0
            simp only [PiLp.add_apply, PiLp.sub_apply] at this; linarith)
        (by have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hdiff0
            simp only [PiLp.add_apply, PiLp.sub_apply] at this; linarith)
      have := (List.Nodup.getElem_inj_iff hnd).mp hLiLj
      omega
  let U₁ := (L.take m).toFinset
  let U₂ := (L.drop m).toFinset
  let q := L[m - 1]'(by omega)
  let s := raySlope a b p q
  let y₀ := orient2D a b q
  have hy₀_pos : 0 < y₀ := hU q ((hmem q).mp (List.getElem_mem (by omega)))
  have hcut_iff : ∀ u ∈ U,
      (cutFunc a b p s u < 0 ↔ raySlope a b p u < s) ∧
      (cutFunc a b p s u = 0 ↔ raySlope a b p u = s) ∧
      (0 < cutFunc a b p s u ↔ s < raySlope a b p u) := by
    intro u hu
    have hyu : 0 < orient2D a b u := hU u hu
    have hmul : cutFunc a b p s u = orient2D a b u * (raySlope a b p u - s) := by
      rw [cutFunc_eq, raySlope_eq]; field_simp [hyu.ne']
    rw [hmul]
    exact ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩
  have hU12_union : U₁ ∪ U₂ = U := by
    ext x
    simp only [U₁, U₂, Finset.mem_union, List.mem_toFinset, ← List.mem_append,
      List.take_append_drop, hmem]
  have hU12_disj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hnd' : (L.take m ++ L.drop m).Nodup := by rw [List.take_append_drop]; exact hnd
    exact (List.nodup_append.mp hnd').2.2 x (List.mem_toFinset.mp hx₁)
      x (List.mem_toFinset.mp hx₂) rfl
  have hU1_card : U₁.card = m := by
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist m L)), List.length_take]
    omega
  refine ⟨U₁, U₂, s, y₀, hU12_union, hU12_disj, hU1_card, hy₀_pos, ?_, ?_, ?_⟩
  · intro u hu₁
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu₁)
    rw [List.length_take] at hi
    rw [List.getElem_take] at hi_eq
    have huU : u ∈ U := (hmem u).mp (hi_eq ▸ List.getElem_mem (by omega))
    rcases lt_or_eq_of_le (show i ≤ m - 1 by omega) with hlt | heq
    · rcases hstrict i (m - 1) (by omega) (by omega) hlt with hsl | ⟨hse, hy⟩
      · exact Or.inl ((hcut_iff u huU).1.mpr (hi_eq ▸ hsl))
      · exact Or.inr ⟨(hcut_iff u huU).2.1.mpr (hi_eq ▸ hse), (hi_eq ▸ hy).le⟩
    · have huq : u = q := by rw [← hi_eq]; congr 1
      exact Or.inr ⟨(hcut_iff u huU).2.1.mpr (huq ▸ rfl), huq ▸ le_rfl⟩
  · intro u hu₂
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu₂)
    rw [List.length_drop] at hi
    rw [List.getElem_drop] at hi_eq
    have huU : u ∈ U := (hmem u).mp (hi_eq ▸ List.getElem_mem (by omega))
    rcases hstrict (m - 1) (m + i) (by omega) (by omega) (by omega) with hsl | ⟨hse, hy⟩
    · exact Or.inl ((hcut_iff u huU).2.2.mpr (hi_eq ▸ hsl))
    · exact Or.inr ⟨(hcut_iff u huU).2.1.mpr (hi_eq ▸ hse.symm), hi_eq ▸ hy⟩
  · intro u huU hcond
    by_contra hnot
    have hu₂ : u ∈ U₂ := by
      rcases Finset.mem_union.mp (hU12_union.symm ▸ huU) with h | h
      · exact False.elim (hnot h)
      · exact h
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu₂)
    rw [List.length_drop] at hi; rw [List.getElem_drop] at hi_eq
    rcases hstrict (m - 1) (m + i) (by omega) (by omega) (by omega) with hsl | ⟨hse, hy⟩
    · have hgt := (hcut_iff u huU).2.2.mpr (hi_eq ▸ hsl)
      rcases hcond with h | ⟨h, _⟩ <;> linarith
    · have heq := (hcut_iff u huU).2.1.mpr (hi_eq ▸ hse.symm)
      have hgt : y₀ < orient2D a b u := hi_eq ▸ hy
      rcases hcond with h | ⟨_, hle⟩ <;> linarith


end Papers.arxiv_2303_00147
