module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Combination

/-!
# Four-Point Planar Geometry and Dziobek Sign Eliminations

Planar orientation calculus, strict and weak four-point convexity predicates, planar similarity
normalization (`normUpper`), and four-body Dziobek sign-elimination and distance-bound lemmas on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Dynamics.orient2D`, `Dynamics.orient2D_def`, `Dynamics.orient2D_cyclic`,
  `Dynamics.orient2D_swap_bc`, `Dynamics.orient2D_swap_ab`, `Dynamics.orient2D_sum_triangle`,
  `Dynamics.orient2D_plucker`, `Dynamics.orient2D_comb2`, `Dynamics.orient2D_comb3`,
  `Dynamics.orient2D_eq_zero_iff_collinear`, `Dynamics.orient2D_segment_eq_zero`,
  `Dynamics.mem_convexHull_triple_iff_orient2D_nonneg`: 2D signed-area determinant and convex-hull
  characterization.
- `Dynamics.IsStrictConvexQuad`, `Dynamics.isStrictConvexQuad_iff`,
  `Dynamics.IsStrictConvexQuad.rotate`, `Dynamics.IsStrictConvexQuad.reverse`,
  `Dynamics.IsStrictConvexQuad.pairwise_ne`, `Dynamics.IsConvexQuad`,
  `Dynamics.isConvexQuad_iff`, `Dynamics.IsStrictConvexQuad.isConvexQuad`,
  `Dynamics.IsConvexQuad.rotate`, `Dynamics.IsConvexQuad.reverse`,
  `Dynamics.exists_isStrictConvexQuad`, `Dynamics.exists_not_isStrictConvexQuad`,
  `Dynamics.exists_isConvexQuad_not_strict`, `Dynamics.exists_not_isConvexQuad`,
  `Dynamics.exists_collinear_not_isConvexQuad`: strict and weak planar quadrilateral convexity
  and non-vacuity / non-tautology witnesses.
- `Dynamics.reflectX`, `Dynamics.normUpper`, `Dynamics.normUpper_third_nonneg`,
  `Dynamics.normUpper_third_pos_of_not_collinear`, `Dynamics.normUpper_dist_sq`,
  `Dynamics.normUpper_norm`, `Dynamics.normUpper_inner`, `Dynamics.normUpper_sc_iff`,
  `Dynamics.normUpper_mem_convexHull`: axis reflection and similarity normalization.
- `Dynamics.dziobek_norm_le`, `Dynamics.dziobek_norm_lt`, `Dynamics.ogive_diameter_lt`,
  `Dynamics.impossible_convex_four_signs_ppmm`, `Dynamics.sum_dist_lt_of_mem_convexHull_triple`,
  `Dynamics.impossible_concave_four_signs_mppp`, `Dynamics.ordered_convex_four_bounds`:
  Dziobek distance-ordering lemmas and four-body planar sign eliminations.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex` (Section 5):
- Convexity of four-point planar configurations (Section 5): `Dynamics.IsStrictConvexQuad`,
  `Dynamics.IsConvexQuad`.
- Ogive diameter bound in proof of Proposition 5.1: `Dynamics.ogive_diameter_lt`.
- Proposition 5.1 (signs `++--` on convex planar 4-tuple):
  `Dynamics.impossible_convex_four_signs_ppmm`.
- Triangle-interior distance sum inequality (proof of Proposition 5.2):
  `Dynamics.sum_dist_lt_of_mem_convexHull_triple`.
- Proposition 5.2 (signs `-+++` on concave planar 4-tuple):
  `Dynamics.impossible_concave_four_signs_mppp`.
- Proposition 5.3 (cyclic orders and distance bounds for `0 < δ 3 ≤ δ 2 ≤ δ 1 ≤ δ 0`):
  `Dynamics.ordered_convex_four_bounds`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.«arxiv_2308_12901»

namespace Dynamics

private def mkE2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkE2_zero (x y : ℝ) : (mkE2 x y) 0 = x := rfl
@[simp] private lemma mkE2_one (x y : ℝ) : (mkE2 x y) 1 = y := rfl

private lemma e2_ext {a b : EuclideanSpace ℝ (Fin 2)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by ext i; fin_cases i <;> assumption

private lemma e2_dist_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma e2_inner (a b : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Signed area (twice the oriented area) of triangle `(a, b, c)` in `ℝ^2`. -/
def orient2D (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Coordinate expansion of `orient2D`. -/
theorem orient2D_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rfl

@[simp, grind =]
theorem orient2D_self_left (a b : EuclideanSpace ℝ (Fin 2)) : orient2D a a b = 0 := by
  simp [orient2D]

@[simp, grind =]
theorem orient2D_self_mid (a b : EuclideanSpace ℝ (Fin 2)) : orient2D a b a = 0 := by
  simp [orient2D]

@[simp, grind =]
theorem orient2D_self_right (a b : EuclideanSpace ℝ (Fin 2)) : orient2D a b b = 0 := by
  simp [orient2D]; ring

/-- `orient2D` is invariant under cyclic permutation of its three vertices. -/
theorem orient2D_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D a b c = orient2D b c a := by simp only [orient2D]; ring

/-- Swapping the second and third vertices negates `orient2D`. -/
theorem orient2D_swap_bc (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D a c b = -orient2D a b c := by simp only [orient2D]; ring

/-- Swapping the first and second vertices negates `orient2D`. -/
theorem orient2D_swap_ab (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D b a c = -orient2D a b c := by simp only [orient2D]; ring

/-- Signed-area partition identity for triangle `(a, b, c)` with respect to point `p`. -/
theorem orient2D_sum_triangle (a b c p : EuclideanSpace ℝ (Fin 2)) :
    orient2D b c p + orient2D c a p + orient2D a b p = orient2D a b c := by
  simp only [orient2D]; ring

/-- Four-point Plücker–Grassmann identity for `orient2D`. -/
theorem orient2D_plucker (a b c p q : EuclideanSpace ℝ (Fin 2)) :
    orient2D a b c * orient2D p q b =
      orient2D a b p * orient2D b c q - orient2D a b q * orient2D b c p := by
  simp only [orient2D]; ring

private lemma e2_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

/-- Affine linearity of `orient2D a b` in its third argument on two-point combinations. -/
theorem orient2D_comb2 {a b p0 p1 : EuclideanSpace ℝ (Fin 2)} {w0 w1 : ℝ}
    (hw : w0 + w1 = 1) :
    orient2D a b (w0 • p0 + w1 • p1) = w0 * orient2D a b p0 + w1 * orient2D a b p1 := by
  have h : orient2D a b (w0 • p0 + w1 • p1) - (w0 * orient2D a b p0 + w1 * orient2D a b p1) =
      ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * (w0 + w1 - 1) := by
    simp only [orient2D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hw, sub_self, mul_zero, sub_eq_zero] at h; exact h

/-- Affine linearity of `orient2D a b` in its third argument on three-point combinations. -/
theorem orient2D_comb3 {a b p0 p1 p2 : EuclideanSpace ℝ (Fin 2)} {w0 w1 w2 : ℝ}
    (hw : w0 + w1 + w2 = 1) :
    orient2D a b (w0 • p0 + w1 • p1 + w2 • p2) =
      w0 * orient2D a b p0 + w1 * orient2D a b p1 + w2 * orient2D a b p2 := by
  have h : orient2D a b (w0 • p0 + w1 • p1 + w2 • p2) -
        (w0 * orient2D a b p0 + w1 * orient2D a b p1 + w2 * orient2D a b p2) =
      ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * (w0 + w1 + w2 - 1) := by
    simp only [orient2D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hw, sub_self, mul_zero, sub_eq_zero] at h; exact h

/-- Three planar points have vanishing `orient2D` if and only if they are collinear. -/
theorem orient2D_eq_zero_iff_collinear (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2D a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  constructor
  · intro h
    by_cases hab : b = a
    · refine ⟨c - a, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | hp
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨1, by simp⟩
    · refine ⟨b - a, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | hp
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff] at hp; rw [hp]
        have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
          by_contra hc; push Not at hc
          exact hab (e2_ext (sub_eq_zero.mp hc.1) (sub_eq_zero.mp hc.2))
        rcases hne with h0 | h1
        · refine ⟨(c 0 - a 0) / (b 0 - a 0), e2_ext (by simp [div_mul_cancel₀ _ h0]) ?_⟩
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [orient2D] at h; field_simp [h0]; linarith
        · refine ⟨(c 1 - a 1) / (b 1 - a 1), e2_ext ?_ (by simp [div_mul_cancel₀ _ h1])⟩
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [orient2D] at h; field_simp [h1]; linarith
  · rintro ⟨v, hv⟩
    obtain ⟨rb, hrb⟩ := hv b (by simp)
    obtain ⟨rc, hrc⟩ := hv c (by simp)
    have hc : ∀ {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}, p = r • v +ᵥ a →
        p 0 - a 0 = r * v 0 ∧ p 1 - a 1 = r * v 1 := fun {p r} hp ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hp
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hb0, hb1⟩ := hc hrb; obtain ⟨hc0, hc1⟩ := hc hrc
    rw [orient2D, hb0, hb1, hc0, hc1]; ring

/-- Any point on `segment ℝ a b` has vanishing `orient2D a b`. -/
theorem orient2D_segment_eq_zero {a b p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ segment ℝ a b) :
    orient2D a b p = 0 := by
  rcases hp with ⟨s, t, _, _, hst, rfl⟩
  rw [orient2D_comb2 hst, orient2D_self_mid, orient2D_self_right]; ring

private lemma mem_convexHull_triple_iff {a b c p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ t0 t1 t2 : ℝ, 0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧ t0 + t1 + t2 = 1 ∧
        p = t0 • a + t1 • b + t2 • c := by
  classical
  constructor
  · rw [mem_convexHull_iff_exists_fintype]
    rintro ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
    let f : ι → Fin 3 := fun i ↦ if z i = a then 0 else if z i = b then 1 else 2
    have hzf : ∀ i, z i = ![a, b, c] (f i) := fun i ↦ by
      dsimp only [f]
      split_ifs with ha hb
      · exact ha
      · exact hb
      · rcases hz i with h | h | h
        · exact absurd h ha
        · exact absurd h hb
        · exact h
    let t : Fin 3 → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = k), w i
    refine ⟨t 0, t 1, t 2, Finset.sum_nonneg fun i _ ↦ hw0 i,
      Finset.sum_nonneg fun i _ ↦ hw0 i, Finset.sum_nonneg fun i _ ↦ hw0 i, ?_, ?_⟩
    · have hsum : ∑ k : Fin 3, t k = ∑ i : ι, w i := by
        simpa [t] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := (Finset.univ : Finset (Fin 3))) (fun _ _ ↦ Finset.mem_univ _) w
      rw [Fin.sum_univ_three] at hsum; linarith
    · have hvec : ∑ k : Fin 3, t k • ![a, b, c] k = ∑ i : ι, w i • z i := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := (Finset.univ : Finset (Fin 3))) (fun _ _ ↦ Finset.mem_univ _)
          (fun i ↦ w i • z i)]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hzf i, (Finset.mem_filter.mp hi).2]
      rw [← hvec, Fin.sum_univ_three]; simp [add_assoc]
  · rintro ⟨t0, t1, t2, h0, h1, h2, hsum, rfl⟩
    exact mem_convexHull_of_exists_fintype (ι := Fin 3) ![t0, t1, t2] ![a, b, c]
      (fun i ↦ by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hsum])
      (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.sum_univ_three, add_assoc])

/-- For a positively oriented triangle `(a, b, c)`, `p` lies in `convexHull ℝ {a, b, c}` if and
only if all three oriented edge tests `orient2D b c p`, `orient2D c a p`, `orient2D a b p` are
nonnegative. -/
theorem mem_convexHull_triple_iff_orient2D_nonneg {a b c p : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < orient2D a b c) :
    p ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ orient2D b c p ∧ 0 ≤ orient2D c a p ∧ 0 ≤ orient2D a b p := by
  rw [mem_convexHull_triple_iff]
  constructor
  · rintro ⟨t0, t1, t2, h0, h1, h2, hsum, rfl⟩
    have hbc : orient2D b c (t0 • a + t1 • b + t2 • c) = t0 * orient2D a b c := by
      rw [orient2D_comb3 hsum, orient2D_self_mid, orient2D_self_right, orient2D_cyclic a b c]; ring
    have hca : orient2D c a (t0 • a + t1 • b + t2 • c) = t1 * orient2D a b c := by
      rw [orient2D_comb3 hsum, orient2D_self_right, orient2D_self_mid,
        orient2D_cyclic c a b, orient2D_cyclic a b c]; ring
    have hab : orient2D a b (t0 • a + t1 • b + t2 • c) = t2 * orient2D a b c := by
      rw [orient2D_comb3 hsum, orient2D_self_mid, orient2D_self_right]; ring
    exact ⟨hbc ▸ mul_nonneg h0 hpos.le,
      hca ▸ mul_nonneg h1 hpos.le, hab ▸ mul_nonneg h2 hpos.le⟩
  · rintro ⟨hbc, hca, hab⟩
    have hD : orient2D a b c ≠ 0 := hpos.ne'
    refine ⟨orient2D b c p / orient2D a b c, orient2D c a p / orient2D a b c,
      orient2D a b p / orient2D a b c, div_nonneg hbc hpos.le, div_nonneg hca hpos.le,
      div_nonneg hab hpos.le, by field_simp [hD]; exact orient2D_sum_triangle a b c p, ?_⟩
    refine e2_ext ?_ ?_ <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hD]; simp only [orient2D]; ring


/-- Strict planar convexity predicate for four points in cyclic order `(a, b, c, d)`: all four
consecutive `orient2D` determinants are strictly positive or all four are strictly negative. -/
def IsStrictConvexQuad (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 < orient2D a b c ∧ 0 < orient2D b c d ∧ 0 < orient2D c d a ∧ 0 < orient2D d a b) ∨
  (orient2D a b c < 0 ∧ orient2D b c d < 0 ∧ orient2D c d a < 0 ∧ orient2D d a b < 0)

@[simp, grind =]
theorem isStrictConvexQuad_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    IsStrictConvexQuad a b c d ↔
      (0 < orient2D a b c ∧ 0 < orient2D b c d ∧ 0 < orient2D c d a ∧ 0 < orient2D d a b) ∨
      (orient2D a b c < 0 ∧ orient2D b c d < 0 ∧
        orient2D c d a < 0 ∧ orient2D d a b < 0) := by rfl

/-- Cyclic rotation preserves `IsStrictConvexQuad`. -/
theorem IsStrictConvexQuad.rotate {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictConvexQuad a b c d) : IsStrictConvexQuad b c d a := by
  rw [isStrictConvexQuad_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h2, h3, h4, h1⟩
  · exact Or.inr ⟨h2, h3, h4, h1⟩

/-- Reversing the cyclic order preserves `IsStrictConvexQuad`. -/
theorem IsStrictConvexQuad.reverse {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictConvexQuad a b c d) : IsStrictConvexQuad a d c b := by
  rw [isStrictConvexQuad_iff] at h ⊢
  have h1 : orient2D a d c = -orient2D c d a := by simp only [orient2D]; ring
  have h2 : orient2D d c b = -orient2D b c d := by simp only [orient2D]; ring
  have h3 : orient2D c b a = -orient2D a b c := by simp only [orient2D]; ring
  have h4 : orient2D b a d = -orient2D d a b := by simp only [orient2D]; ring
  rw [h1, h2, h3, h4]
  rcases h with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A strictly convex planar quadrilateral has pairwise distinct vertices. -/
theorem IsStrictConvexQuad.pairwise_ne {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictConvexQuad a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rw [isStrictConvexQuad_iff] at h
  have hne : orient2D a b c ≠ 0 ∧ orient2D b c d ≠ 0 ∧
      orient2D c d a ≠ 0 ∧ orient2D d a b ≠ 0 := by
    rcases h with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
    · exact ⟨o1.ne', o2.ne', o3.ne', o4.ne'⟩
    · exact ⟨o1.ne, o2.ne, o3.ne, o4.ne⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at hne

/-- Weak planar convexity predicate for four points in cyclic order `(a, b, c, d)`: all four
points are pairwise distinct, not all four are collinear, and all four consecutive `orient2D`
determinants share a consistent weak sign. -/
def IsConvexQuad (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
  (orient2D a b c ≠ 0 ∨ orient2D b c d ≠ 0 ∨ orient2D c d a ≠ 0 ∨ orient2D d a b ≠ 0) ∧
  ((0 ≤ orient2D a b c ∧ 0 ≤ orient2D b c d ∧
      0 ≤ orient2D c d a ∧ 0 ≤ orient2D d a b) ∨
   (orient2D a b c ≤ 0 ∧ orient2D b c d ≤ 0 ∧
      orient2D c d a ≤ 0 ∧ orient2D d a b ≤ 0))

@[simp, grind =]
theorem isConvexQuad_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    IsConvexQuad a b c d ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      (orient2D a b c ≠ 0 ∨ orient2D b c d ≠ 0 ∨ orient2D c d a ≠ 0 ∨ orient2D d a b ≠ 0) ∧
      ((0 ≤ orient2D a b c ∧ 0 ≤ orient2D b c d ∧
          0 ≤ orient2D c d a ∧ 0 ≤ orient2D d a b) ∨
       (orient2D a b c ≤ 0 ∧ orient2D b c d ≤ 0 ∧
          orient2D c d a ≤ 0 ∧ orient2D d a b ≤ 0)) := by rfl

/-- Every strictly convex planar quadrilateral is weakly convex. -/
theorem IsStrictConvexQuad.isConvexQuad {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictConvexQuad a b c d) : IsConvexQuad a b c d := by
  refine ⟨h.pairwise_ne, ?_⟩
  rw [isStrictConvexQuad_iff] at h
  rcases h with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
  · exact ⟨Or.inl o1.ne', Or.inl ⟨o1.le, o2.le, o3.le, o4.le⟩⟩
  · exact ⟨Or.inl o1.ne, Or.inr ⟨o1.le, o2.le, o3.le, o4.le⟩⟩

/-- Cyclic rotation preserves `IsConvexQuad`. -/
theorem IsConvexQuad.rotate {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexQuad a b c d) : IsConvexQuad b c d a := by
  rw [isConvexQuad_iff] at h ⊢
  rcases h with ⟨⟨hab, hac, had, hbc, hbd, hcd⟩, hnc, ho⟩
  refine ⟨⟨hbc, hbd, hab.symm, hcd, hac.symm, had.symm⟩, ?_, ?_⟩
  · rcases hnc with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))
  · rcases ho with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h2, h3, h4, h1⟩
    · exact Or.inr ⟨h2, h3, h4, h1⟩

/-- Reversing the cyclic order preserves `IsConvexQuad`. -/
theorem IsConvexQuad.reverse {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexQuad a b c d) : IsConvexQuad a d c b := by
  rw [isConvexQuad_iff] at h ⊢
  rcases h with ⟨⟨hab, hac, had, hbc, hbd, hcd⟩, hnc, ho⟩
  have h1 : orient2D a d c = -orient2D c d a := by simp only [orient2D]; ring
  have h2 : orient2D d c b = -orient2D b c d := by simp only [orient2D]; ring
  have h3 : orient2D c b a = -orient2D a b c := by simp only [orient2D]; ring
  have h4 : orient2D b a d = -orient2D d a b := by simp only [orient2D]; ring
  refine ⟨⟨had, hac, hab, hcd.symm, hbd.symm, hbc.symm⟩, ?_, ?_⟩
  · rw [h1, h2, h3, h4]
    rcases hnc with o1 | o2 | o3 | o4
    · exact Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr o1)))
    · exact Or.inr (Or.inl (neg_ne_zero.mpr o2))
    · exact Or.inl (neg_ne_zero.mpr o3)
    · exact Or.inr (Or.inr (Or.inr (neg_ne_zero.mpr o4)))
  · rw [h1, h2, h3, h4]
    rcases ho with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma mkE2_ne_zero {x1 y1 x2 y2 : ℝ} (h : x1 ≠ x2) : mkE2 x1 y1 ≠ mkE2 x2 y2 :=
  fun heq ↦ h (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq)

private lemma mkE2_ne_one {x1 y1 x2 y2 : ℝ} (h : y1 ≠ y2) : mkE2 x1 y1 ≠ mkE2 x2 y2 :=
  fun heq ↦ h (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq)

/-- Non-vacuity witness for `IsStrictConvexQuad` (unit square). -/
theorem exists_isStrictConvexQuad :
    ∃ a b c d : EuclideanSpace ℝ (Fin 2), IsStrictConvexQuad a b c d :=
  ⟨mkE2 0 0, mkE2 1 0, mkE2 1 1, mkE2 0 1, Or.inl (by simp [orient2D])⟩

/-- Non-tautology witness for `IsStrictConvexQuad` (bow-tie order). -/
theorem exists_not_isStrictConvexQuad :
    ∃ a b c d : EuclideanSpace ℝ (Fin 2), ¬ IsStrictConvexQuad a b c d := by
  refine ⟨mkE2 0 0, mkE2 1 0, mkE2 0 1, mkE2 1 1, ?_⟩
  simp only [isStrictConvexQuad_iff, orient2D, mkE2_zero, mkE2_one]; norm_num

/-- Non-vacuity witness for a weakly convex quadrilateral that is not strictly convex. -/
theorem exists_isConvexQuad_not_strict :
    ∃ a b c d : EuclideanSpace ℝ (Fin 2),
      IsConvexQuad a b c d ∧ ¬ IsStrictConvexQuad a b c d := by
  refine ⟨mkE2 0 0, mkE2 1 0, mkE2 2 0, mkE2 1 1, ?_, ?_⟩
  · refine ⟨⟨mkE2_ne_zero (by norm_num), mkE2_ne_zero (by norm_num),
      mkE2_ne_zero (by norm_num), mkE2_ne_zero (by norm_num),
      mkE2_ne_one (by norm_num), mkE2_ne_zero (by norm_num)⟩, ?_, Or.inl ?_⟩ <;>
      simp only [orient2D, mkE2_zero, mkE2_one] <;> norm_num
  · simp only [isStrictConvexQuad_iff, orient2D, mkE2_zero, mkE2_one]; norm_num

/-- Non-tautology witness for `IsConvexQuad` (bow-tie order). -/
theorem exists_not_isConvexQuad :
    ∃ a b c d : EuclideanSpace ℝ (Fin 2), ¬ IsConvexQuad a b c d := by
  refine ⟨mkE2 0 0, mkE2 1 0, mkE2 0 1, mkE2 1 1, ?_⟩
  simp only [isConvexQuad_iff, orient2D, mkE2_zero, mkE2_one]; norm_num

/-- Negative witness showing four pairwise distinct collinear points in self-crossing order do
not satisfy `IsConvexQuad`. -/
theorem exists_collinear_not_isConvexQuad :
    ∃ a b c d : EuclideanSpace ℝ (Fin 2),
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      Collinear ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsConvexQuad a b c d := by
  refine ⟨mkE2 0 0, mkE2 2 0, mkE2 1 0, mkE2 3 0, ?_, ?_, ?_⟩
  · exact ⟨mkE2_ne_zero (by norm_num), mkE2_ne_zero (by norm_num), mkE2_ne_zero (by norm_num),
      mkE2_ne_zero (by norm_num), mkE2_ne_zero (by norm_num), mkE2_ne_zero (by norm_num)⟩
  · rw [collinear_iff_of_mem (Set.mem_insert (mkE2 0 0) _)]
    refine ⟨mkE2 1 0, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl | hp
    · exact ⟨0, by simp⟩
    · exact ⟨2, e2_ext (by simp) (by simp)⟩
    · exact ⟨1, e2_ext (by simp) (by simp)⟩
    · rw [Set.mem_singleton_iff] at hp; rw [hp]; exact ⟨3, e2_ext (by simp) (by simp)⟩
  · simp only [isConvexQuad_iff, orient2D, mkE2_zero, mkE2_one]; norm_num



private noncomputable def normalizePair (a b p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let d := ‖a - b‖; let L := d / 2
  let ux := (a 0 - b 0) / d; let uy := (a 1 - b 1) / d
  let mx := (a 0 + b 0) / 2; let my := (a 1 + b 1) / 2
  mkE2 (((p 0 - mx) * ux + (p 1 - my) * uy) / L)
       ((-(p 0 - mx) * uy + (p 1 - my) * ux) / L)

private lemma normalizePair_left {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    normalizePair a b a = mkE2 1 0 := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hsq : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = ‖a - b‖ ^ 2 := (e2_dist_sq a b).symm
  refine e2_ext ?_ ?_ <;>
    (simp only [normalizePair, mkE2_zero, mkE2_one]; field_simp [hd.ne']; linarith)

private lemma normalizePair_right {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    normalizePair a b b = mkE2 (-1) 0 := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hsq : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = ‖a - b‖ ^ 2 := (e2_dist_sq a b).symm
  refine e2_ext ?_ ?_ <;>
    (simp only [normalizePair, mkE2_zero, mkE2_one]; field_simp [hd.ne']; linarith)

private lemma normalizePair_dist_sq {a b p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    ‖normalizePair a b p - normalizePair a b q‖ ^ 2 =
      ‖p - q‖ ^ 2 / (‖a - b‖ / 2) ^ 2 := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hsq : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = ‖a - b‖ ^ 2 := (e2_dist_sq a b).symm
  rw [e2_dist_sq, e2_dist_sq]; simp only [normalizePair, mkE2_zero, mkE2_one]
  field_simp [hd.ne']; rw [← hsq]; ring

private lemma normalizePair_inner {a b p1 q1 p2 q2 : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    inner ℝ (normalizePair a b p1 - normalizePair a b q1)
      (normalizePair a b p2 - normalizePair a b q2) =
      inner ℝ (p1 - q1) (p2 - q2) / (‖a - b‖ / 2) ^ 2 := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hsq : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = ‖a - b‖ ^ 2 := (e2_dist_sq a b).symm
  rw [e2_inner, e2_inner]; simp only [PiLp.sub_apply, normalizePair, mkE2_zero, mkE2_one]
  field_simp [hd.ne']; rw [← hsq]; ring

private lemma normalizePair_orient2D {a b p q r : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    orient2D (normalizePair a b p) (normalizePair a b q) (normalizePair a b r) =
      orient2D p q r / (‖a - b‖ / 2) ^ 2 := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hsq : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = ‖a - b‖ ^ 2 := (e2_dist_sq a b).symm
  simp only [orient2D, normalizePair, mkE2_zero, mkE2_one]
  field_simp [hd.ne']; rw [← hsq]; ring

private lemma normalizePair_mem_convexHull {a b p : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ convexHull ℝ s) :
    normalizePair a b p ∈ convexHull ℝ (normalizePair a b '' s) := by
  have haff : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (z : ι → EuclideanSpace ℝ (Fin 2))
      (hw1 : ∑ i, w i = 1) (c0 c1 k : ℝ),
      ∑ i : ι, w i * (c0 * (z i) 0 + c1 * (z i) 1 + k) =
        c0 * (∑ i : ι, w i • z i) 0 + c1 * (∑ i : ι, w i • z i) 1 + k := by
    intro ι _ w z hw1 c0 c1 k
    rw [e2_sum_apply, e2_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc ∑ i : ι, w i * (c0 * (z i) 0 + c1 * (z i) 1 + k)
        = ∑ i : ι, (c0 * (w i * (z i) 0) + c1 * (w i * (z i) 1) + w i * k) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : ι, (c0 * (w i * (z i) 0) + c1 * (w i * (z i) 1))) + ∑ i : ι, w i * k :=
            Finset.sum_add_distrib
      _ = (∑ i : ι, c0 * (w i * (z i) 0) + ∑ i : ι, c1 * (w i * (z i) 1)) + k := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [mem_convexHull_iff_exists_fintype] at hp ⊢
  rcases hp with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  refine ⟨ι, inferInstance, w, fun i ↦ normalizePair a b (z i), hw0, hw1,
    fun i ↦ ⟨z i, hz i, rfl⟩, e2_ext ?_ ?_⟩
  · let d := ‖a - b‖; let L := d / 2
    let ux := (a 0 - b 0) / d; let uy := (a 1 - b 1) / d
    let mx := (a 0 + b 0) / 2; let my := (a 1 + b 1) / 2
    have hid : ∀ v : EuclideanSpace ℝ (Fin 2), (normalizePair a b v) 0 =
        (ux / L) * v 0 + (uy / L) * v 1 + ((-mx * ux - my * uy) / L) := fun v ↦ by
      simp only [normalizePair, mkE2_zero]; dsimp only [d, L, ux, uy, mx, my]; ring
    rw [e2_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul, hid]
    exact haff w z hw1 _ _ _
  · let d := ‖a - b‖; let L := d / 2
    let ux := (a 0 - b 0) / d; let uy := (a 1 - b 1) / d
    let mx := (a 0 + b 0) / 2; let my := (a 1 + b 1) / 2
    have hid : ∀ v : EuclideanSpace ℝ (Fin 2), (normalizePair a b v) 1 =
        (-uy / L) * v 0 + (ux / L) * v 1 + ((mx * uy - my * ux) / L) := fun v ↦ by
      simp only [normalizePair, mkE2_one]; dsimp only [d, L, ux, uy, mx, my]; ring
    rw [e2_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul, hid]
    exact haff w z hw1 _ _ _


/-- Reflection across the first coordinate axis in `ℝ^2`. -/
def reflectX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkE2 (p 0) (-p 1)

/-- Definitional formula for `reflectX`. -/
theorem reflectX_def (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p = WithLp.toLp 2 ![p 0, -p 1] := by rfl

@[simp, grind =]
theorem reflectX_zero (p : EuclideanSpace ℝ (Fin 2)) : (reflectX p) 0 = p 0 := by
  rw [reflectX_def]; rfl

@[simp, grind =]
theorem reflectX_one (p : EuclideanSpace ℝ (Fin 2)) : (reflectX p) 1 = -p 1 := by
  rw [reflectX_def]; rfl

/-- `reflectX` preserves squared Euclidean distance. -/
theorem reflectX_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectX p - reflectX q‖ ^ 2 = ‖p - q‖ ^ 2 := by
  rw [e2_dist_sq, e2_dist_sq]; simp only [reflectX_zero, reflectX_one]; ring

/-- `reflectX` is an isometry for Euclidean distance. -/
theorem reflectX_norm (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectX p - reflectX q‖ = ‖p - q‖ := by
  nlinarith [reflectX_dist_sq p q, norm_nonneg (reflectX p - reflectX q), norm_nonneg (p - q),
    sq_nonneg (‖reflectX p - reflectX q‖ - ‖p - q‖)]

/-- `reflectX` preserves inner products of differences. -/
theorem reflectX_inner (p1 q1 p2 q2 : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (reflectX p1 - reflectX q1) (reflectX p2 - reflectX q2) =
      inner ℝ (p1 - q1) (p2 - q2) := by
  rw [e2_inner, e2_inner]; simp only [PiLp.sub_apply, reflectX_zero, reflectX_one]; ring

/-- `reflectX` reverses the sign of `orient2D`. -/
theorem reflectX_orient2D (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2D (reflectX p) (reflectX q) (reflectX r) = -orient2D p q r := by
  simp only [orient2D, reflectX_zero, reflectX_one]; ring

/-- `reflectX` preserves membership in convex hulls. -/
theorem reflectX_mem_convexHull {p : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ convexHull ℝ s) :
    reflectX p ∈ convexHull ℝ (reflectX '' s) := by
  rw [mem_convexHull_iff_exists_fintype] at hp ⊢
  rcases hp with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  refine ⟨ι, inferInstance, w, fun i ↦ reflectX (z i), hw0, hw1,
    fun i ↦ ⟨z i, hz i, rfl⟩, e2_ext ?_ ?_⟩ <;>
    · rw [e2_sum_apply]
      simp [e2_sum_apply, PiLp.smul_apply, Finset.sum_neg_distrib]

/-- Orientation-reversing/preserving planar similarity mapping `a` to `(1, 0)`, `b` to `(-1, 0)`,
and `c` into the closed upper half-plane (when `a ≠ b`). -/
noncomputable def normUpper (a b c p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ (normalizePair a b c) 1 then normalizePair a b p else reflectX (normalizePair a b p)

/-- Explicit coordinate formula for `normUpper`. -/
theorem normUpper_def (a b c p : EuclideanSpace ℝ (Fin 2)) :
    normUpper a b c p =
      let d := ‖a - b‖; let L := d / 2
      let ux := (a 0 - b 0) / d; let uy := (a 1 - b 1) / d
      let mx := (a 0 + b 0) / 2; let my := (a 1 + b 1) / 2
      let x := ((p 0 - mx) * ux + (p 1 - my) * uy) / L
      let y := (-(p 0 - mx) * uy + (p 1 - my) * ux) / L
      let yc := (-(c 0 - mx) * uy + (c 1 - my) * ux) / L
      WithLp.toLp 2 ![x, if 0 ≤ yc then y else -y] := by
  by_cases h : 0 ≤ (normalizePair a b c) 1
  · have h' : 0 ≤ (-(c 0 - (a 0 + b 0) / 2) * ((a 1 - b 1) / ‖a - b‖) +
        (c 1 - (a 1 + b 1) / 2) * ((a 0 - b 0) / ‖a - b‖)) / (‖a - b‖ / 2) := h
    dsimp only []
    rw [normUpper, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn)]; rfl
  · have h' : ¬ 0 ≤ (-(c 0 - (a 0 + b 0) / 2) * ((a 1 - b 1) / ‖a - b‖) +
        (c 1 - (a 1 + b 1) / 2) * ((a 0 - b 0) / ‖a - b‖)) / (‖a - b‖ / 2) := h
    dsimp only []
    rw [normUpper, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h')]; rfl

private lemma normUpper_left {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    normUpper a b c a = mkE2 1 0 := by
  dsimp only [normUpper]; split_ifs
  · exact normalizePair_left hab
  · rw [normalizePair_left hab]; exact e2_ext rfl (by simp)

private lemma normUpper_right {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    normUpper a b c b = mkE2 (-1) 0 := by
  dsimp only [normUpper]; split_ifs
  · exact normalizePair_right hab
  · rw [normalizePair_right hab]; exact e2_ext rfl (by simp)

@[simp, grind =]
theorem normUpper_left_zero {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (normUpper a b c a) 0 = 1 := by rw [normUpper_left hab, mkE2_zero]

@[simp, grind =]
theorem normUpper_left_one {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (normUpper a b c a) 1 = 0 := by rw [normUpper_left hab, mkE2_one]

@[simp, grind =]
theorem normUpper_right_zero {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (normUpper a b c b) 0 = -1 := by rw [normUpper_right hab, mkE2_zero]

@[simp, grind =]
theorem normUpper_right_one {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (normUpper a b c b) 1 = 0 := by rw [normUpper_right hab, mkE2_one]

/-- The third point `c` is mapped by `normUpper a b c` to the closed upper half-plane. -/
theorem normUpper_third_nonneg (a b c : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (normUpper a b c c) 1 := by
  dsimp only [normUpper]; split_ifs with h
  · exact h
  · simp only [reflectX_one]; linarith

/-- When `a ≠ b` and `orient2D a b c ≠ 0`, `normUpper a b c c` has strictly positive second
coordinate. -/
theorem normUpper_third_pos_of_not_collinear {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hor : orient2D a b c ≠ 0) : 0 < (normUpper a b c c) 1 := by
  have hL2 : 0 < (‖a - b‖ / 2) ^ 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hab)]
  have ho : orient2D (normalizePair a b a) (normalizePair a b b) (normalizePair a b c) ≠ 0 := by
    rw [normalizePair_orient2D hab]; exact div_ne_zero hor hL2.ne'
  rw [normalizePair_left hab, normalizePair_right hab] at ho
  have hy : (normalizePair a b c) 1 ≠ 0 := by intro h0; apply ho; simp [orient2D, h0]
  dsimp only [normUpper]; split_ifs with h
  · exact lt_of_le_of_ne h hy.symm
  · simp only [reflectX_one]; exact lt_of_le_of_ne (by linarith) (neg_ne_zero.mpr hy).symm

/-- Squared distances scale by `(‖a - b‖ / 2)⁻²` under `normUpper a b c` when `a ≠ b`. -/
theorem normUpper_dist_sq {a b c p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    ‖normUpper a b c p - normUpper a b c q‖ ^ 2 = ‖p - q‖ ^ 2 / (‖a - b‖ / 2) ^ 2 := by
  dsimp only [normUpper]; split_ifs
  · exact normalizePair_dist_sq hab
  · rw [reflectX_dist_sq, normalizePair_dist_sq hab]

/-- Distances scale by `(‖a - b‖ / 2)⁻¹` under `normUpper a b c` when `a ≠ b`. -/
theorem normUpper_norm {a b c p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    ‖normUpper a b c p - normUpper a b c q‖ = ‖p - q‖ / (‖a - b‖ / 2) := by
  have hd : 0 < ‖a - b‖ / 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hab)]
  have hsq := normUpper_dist_sq (c := c) (p := p) (q := q) hab
  rw [← div_pow] at hsq
  nlinarith [norm_nonneg (normUpper a b c p - normUpper a b c q),
    div_nonneg (norm_nonneg (p - q)) hd.le,
    sq_nonneg (‖normUpper a b c p - normUpper a b c q‖ - ‖p - q‖ / (‖a - b‖ / 2))]

/-- Inner products of differences scale by `(‖a - b‖ / 2)⁻²` under `normUpper a b c` when
`a ≠ b`. -/
theorem normUpper_inner {a b c p1 q1 p2 q2 : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    inner ℝ (normUpper a b c p1 - normUpper a b c q1)
      (normUpper a b c p2 - normUpper a b c q2) =
      inner ℝ (p1 - q1) (p2 - q2) / (‖a - b‖ / 2) ^ 2 := by
  dsimp only [normUpper]; split_ifs
  · exact normalizePair_inner hab
  · rw [reflectX_inner, normalizePair_inner hab]

/-- `normUpper a b c` preserves `IsStrictConvexQuad` when `a ≠ b`. -/
theorem normUpper_sc_iff {a b c p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    IsStrictConvexQuad (normUpper a b c p0) (normUpper a b c p1)
      (normUpper a b c p2) (normUpper a b c p3) ↔ IsStrictConvexQuad p0 p1 p2 p3 := by
  have hL2 : 0 < (‖a - b‖ / 2) ^ 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hab)]
  have hdp : ∀ x : ℝ, 0 < x / (‖a - b‖ / 2) ^ 2 ↔ 0 < x :=
    fun x ↦ div_pos_iff_of_pos_right hL2
  have hdn : ∀ x : ℝ, x / (‖a - b‖ / 2) ^ 2 < 0 ↔ x < 0 := fun x ↦ by
    rw [div_neg_iff]; simp [hL2, hL2.not_gt]
  dsimp only [normUpper]; split_ifs
  · simp only [isStrictConvexQuad_iff, normalizePair_orient2D hab, hdp, hdn]
  · simp only [isStrictConvexQuad_iff, reflectX_orient2D, normalizePair_orient2D hab,
      neg_pos, neg_lt_zero, hdp, hdn]; tauto

/-- `normUpper a b c` preserves membership in convex hulls. -/
theorem normUpper_mem_convexHull {a b c p : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ convexHull ℝ s) :
    normUpper a b c p ∈ convexHull ℝ (normUpper a b c '' s) := by
  dsimp only [normUpper]; split_ifs with h
  · have himg : normUpper a b c '' s = normalizePair a b '' s := by ext x; simp [normUpper, h]
    rw [himg]; exact normalizePair_mem_convexHull (a := a) (b := b) hp
  · have himg : normUpper a b c '' s = reflectX '' (normalizePair a b '' s) := by
      ext x; simp [normUpper, h]
    rw [himg]; exact reflectX_mem_convexHull (normalizePair_mem_convexHull (a := a) (b := b) hp)

private lemma inv_cube_le_iff {r1 r2 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) :
    1 / r1 ^ 3 ≤ 1 / r2 ^ 3 ↔ r2 ≤ r1 := by
  rw [one_div_le_one_div (pow_pos h1 3) (pow_pos h2 3)]
  refine ⟨fun h ↦ ?_, fun h ↦ pow_le_pow_left₀ h2.le h 3⟩
  by_contra hlt; push Not at hlt; linarith [pow_lt_pow_left₀ hlt h1.le (by norm_num : 3 ≠ 0)]

private lemma inv_cube_lt_iff {r1 r2 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) :
    1 / r1 ^ 3 < 1 / r2 ^ 3 ↔ r2 < r1 := by
  rw [one_div_lt_one_div (pow_pos h1 3) (pow_pos h2 3)]
  exact ⟨fun h ↦ by by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ h1.le hle 3],
    fun h ↦ pow_lt_pow_left₀ h h2.le (by norm_num)⟩

/-- Non-strict distance monotonicity from Dziobek's inverse-cube law:
`δ i * δ j ≤ δ k * δ l` implies `‖q i - q j‖ ≤ ‖q k - q l‖` for distinct pairs. -/
theorem dziobek_norm_le {ι : Type*} {q : ι → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    {δ : ι → ℝ} (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hqij : q i ≠ q j) (hqkl : q k ≠ q l)
    (h : δ i * δ j ≤ δ k * δ l) : ‖q i - q j‖ ≤ ‖q k - q l‖ := by
  rw [← inv_cube_le_iff (norm_pos_iff.mpr (sub_ne_zero.mpr hqkl))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hqij)), hD k l hkl, hD i j hij]; linarith

/-- Strict distance monotonicity from Dziobek's inverse-cube law:
`δ i * δ j < δ k * δ l` implies `‖q i - q j‖ < ‖q k - q l‖` for distinct pairs. -/
theorem dziobek_norm_lt {ι : Type*} {q : ι → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    {δ : ι → ℝ} (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hqij : q i ≠ q j) (hqkl : q k ≠ q l)
    (h : δ i * δ j < δ k * δ l) : ‖q i - q j‖ < ‖q k - q l‖ := by
  rw [← inv_cube_lt_iff (norm_pos_iff.mpr (sub_ne_zero.mpr hqkl))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hqij)), hD k l hkl, hD i j hij]; linarith



private lemma ogive_coord_lt {u1 v1 u2 v2 : ℝ} (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (h1m : (u1 - 1) ^ 2 + v1 ^ 2 < 4) (h1p : (u1 + 1) ^ 2 + v1 ^ 2 < 4)
    (h2m : (u2 - 1) ^ 2 + v2 ^ 2 < 4) (h2p : (u2 + 1) ^ 2 + v2 ^ 2 < 4) :
    (u1 - u2) ^ 2 + (v1 - v2) ^ 2 < 4 := by
  have hu1 : -1 < u1 ∧ u1 < 1 := ⟨by nlinarith, by nlinarith⟩
  have hu2 : -1 < u2 ∧ u2 < 1 := ⟨by nlinarith, by nlinarith⟩
  rcases le_total v2 v1 with hv | hv
  · have hdv : (v1 - v2) ^ 2 ≤ v1 ^ 2 := by nlinarith
    rcases le_total u1 u2 with hu | hu
    · linarith [show (u1 - u2) ^ 2 < (u1 - 1) ^ 2 by nlinarith]
    · linarith [show (u1 - u2) ^ 2 < (u1 + 1) ^ 2 by nlinarith]
  · have hdv : (v1 - v2) ^ 2 ≤ v2 ^ 2 := by nlinarith
    rcases le_total u1 u2 with hu | hu
    · linarith [show (u1 - u2) ^ 2 < (u2 + 1) ^ 2 by nlinarith]
    · linarith [show (u1 - u2) ^ 2 < (u2 - 1) ^ 2 by nlinarith]

/-- If `c` and `d` lie on the same closed side of the line through distinct points `a ≠ b` and
within open disks of radius `‖a - b‖` centered at `a` and `b`, then `‖c - d‖ < ‖a - b‖`. -/
theorem ogive_diameter_lt {a b c d : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hside : 0 ≤ orient2D a b c * orient2D a b d)
    (hca : ‖c - a‖ < ‖a - b‖) (hcb : ‖c - b‖ < ‖a - b‖)
    (hda : ‖d - a‖ < ‖a - b‖) (hdb : ‖d - b‖ < ‖a - b‖) :
    ‖c - d‖ < ‖a - b‖ := by
  have hL : 0 < ‖a - b‖ / 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hab)]
  have hTa := normalizePair_left hab; have hTb := normalizePair_right hab
  have hlt4 : ∀ p q, ‖p - q‖ < ‖a - b‖ →
      ‖normalizePair a b p - normalizePair a b q‖ ^ 2 < 4 := fun p q h ↦ by
    rw [normalizePair_dist_sq hab, div_lt_iff₀ (sq_pos_of_pos hL)]
    nlinarith [pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : 2 ≠ 0)]
  let xc := (normalizePair a b c) 0; let yc := (normalizePair a b c) 1
  let xd := (normalizePair a b d) 0; let yd := (normalizePair a b d) 1
  have hca' : (xc - 1) ^ 2 + |yc| ^ 2 < 4 := by
    have := hlt4 c a hca; simp only [hTa, e2_dist_sq, mkE2_zero, mkE2_one, sub_zero] at this
    rwa [sq_abs]
  have hcb' : (xc + 1) ^ 2 + |yc| ^ 2 < 4 := by
    have := hlt4 c b hcb
    simp only [hTb, e2_dist_sq, mkE2_zero, mkE2_one, sub_neg_eq_add, sub_zero] at this
    rwa [sq_abs]
  have hda' : (xd - 1) ^ 2 + |yd| ^ 2 < 4 := by
    have := hlt4 d a hda; simp only [hTa, e2_dist_sq, mkE2_zero, mkE2_one, sub_zero] at this
    rwa [sq_abs]
  have hdb' : (xd + 1) ^ 2 + |yd| ^ 2 < 4 := by
    have := hlt4 d b hdb
    simp only [hTb, e2_dist_sq, mkE2_zero, mkE2_one, sub_neg_eq_add, sub_zero] at this
    rwa [sq_abs]
  have hyprod : 0 ≤ yc * yd := by
    have hoc := normalizePair_orient2D (a := a) (b := b) (p := a) (q := b) (r := c) hab
    have hod := normalizePair_orient2D (a := a) (b := b) (p := a) (q := b) (r := d) hab
    rw [hTa, hTb] at hoc hod
    have hpc : (-2 : ℝ) * yc = orient2D a b c / (‖a - b‖ / 2) ^ 2 := by
      change (-1 - 1) * (yc - 0) - (0 - 0) * (xc - 1) = _ at hoc; linarith
    have hpd : (-2 : ℝ) * yd = orient2D a b d / (‖a - b‖ / 2) ^ 2 := by
      change (-1 - 1) * (yd - 0) - (0 - 0) * (xd - 1) = _ at hod; linarith
    have h4 : 4 * (yc * yd) = orient2D a b c * orient2D a b d / (‖a - b‖ / 2) ^ 4 := by
      calc 4 * (yc * yd) = ((-2) * yc) * ((-2) * yd) := by ring
        _ = orient2D a b c * orient2D a b d / (‖a - b‖ / 2) ^ 4 := by rw [hpc, hpd]; ring
    linarith [div_nonneg hside (pow_pos hL 4).le]
  have habs_sq : (yc - yd) ^ 2 = (|yc| - |yd|) ^ 2 := by
    have : |yc| * |yd| = yc * yd := by rw [← abs_mul, abs_of_nonneg hyprod]
    nlinarith [sq_abs yc, sq_abs yd]
  have hcd_sq : (xc - xd) ^ 2 + (yc - yd) ^ 2 < 4 := by
    rw [habs_sq]; exact ogive_coord_lt (abs_nonneg yc) (abs_nonneg yd) hca' hcb' hda' hdb'
  have hdist := normalizePair_dist_sq (p := c) (q := d) hab
  rw [e2_dist_sq] at hdist
  have hsq_lt : ‖c - d‖ ^ 2 < ‖a - b‖ ^ 2 := by
    have : ‖c - d‖ ^ 2 / (‖a - b‖ / 2) ^ 2 < 4 := by linarith
    rw [div_lt_iff₀ (sq_pos_of_pos hL)] at this; nlinarith
  nlinarith [norm_nonneg (c - d), norm_nonneg (a - b)]

/-- A weakly convex planar four-point Dziobek configuration in cyclic order `(q 0, q 1, q 2, q 3)`
cannot satisfy `0 < δ 0, δ 1` and `δ 2, δ 3 < 0`. -/
theorem impossible_convex_four_signs_ppmm
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ : Fin 4 → ℝ}
    (hconv : IsConvexQuad (q 0) (q 1) (q 2) (q 3))
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : δ 2 < 0) (hδ3 : δ 3 < 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) : False := by
  rw [isConvexQuad_iff] at hconv
  rcases hconv with ⟨⟨h01, h02, h03, h12, h13, h23⟩, _, ho⟩
  have hside01 : 0 ≤ orient2D (q 0) (q 1) (q 2) * orient2D (q 0) (q 1) (q 3) := by
    rw [orient2D_cyclic (q 3) (q 0) (q 1)] at ho
    rcases ho with ⟨o1, _, _, o4⟩ | ⟨o1, _, _, o4⟩
    · exact mul_nonneg o1 o4
    · exact mul_nonneg_of_nonpos_of_nonpos o1 o4
  have hside23 : 0 ≤ orient2D (q 2) (q 3) (q 0) * orient2D (q 2) (q 3) (q 1) := by
    rw [orient2D_cyclic (q 1) (q 2) (q 3)] at ho
    rcases ho with ⟨_, o2, o3, _⟩ | ⟨_, o2, o3, _⟩
    · exact mul_nonneg o3 o2
    · exact mul_nonneg_of_nonpos_of_nonpos o3 o2
  rcases le_total ‖q 0 - q 1‖ ‖q 2 - q 3‖ with hle | hle
  · exact (ogive_diameter_lt h01 hside01
      (dziobek_norm_lt hD (by decide) (by decide) h02.symm h01 (by nlinarith))
      (dziobek_norm_lt hD (by decide) (by decide) h12.symm h01 (by nlinarith))
      (dziobek_norm_lt hD (by decide) (by decide) h03.symm h01 (by nlinarith))
      (dziobek_norm_lt hD (by decide) (by decide) h13.symm h01 (by nlinarith))).not_ge hle
  · exact (ogive_diameter_lt h23 hside23
      (dziobek_norm_lt hD (by decide) (by decide) h02 h23 (by nlinarith))
      (dziobek_norm_lt hD (by decide) (by decide) h03 h23 (by nlinarith))
      (dziobek_norm_lt hD (by decide) (by decide) h12 h23 (by nlinarith))
      (dziobek_norm_lt hD (by decide) (by decide) h13 h23 (by nlinarith))).not_ge hle

/-- If `d` lies in the convex hull of `{a, b, c}` with `d ≠ a` and `a ∉ segment ℝ b c`, then
`‖d - b‖ + ‖d - c‖ < ‖a - b‖ + ‖a - c‖`. -/
theorem sum_dist_lt_of_mem_convexHull_triple {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hmem : d ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (hda : d ≠ a) (hseg : a ∉ segment ℝ b c) :
    ‖d - b‖ + ‖d - c‖ < ‖a - b‖ + ‖a - c‖ := by
  have hstrict : ‖b - c‖ < ‖a - b‖ + ‖a - c‖ := by
    by_contra hle; push Not at hle
    have hab : a ≠ b := fun h ↦ hseg (h ▸ left_mem_segment ℝ a c)
    have hac : a ≠ c := fun h ↦ hseg (h ▸ right_mem_segment ℝ b a)
    let u := b - a; let v := a - c
    have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hac)
    have huv : u + v = b - c := by dsimp only [u, v]; abel
    have heq : ‖u + v‖ = ‖u‖ + ‖v‖ := by
      have : ‖a - b‖ = ‖u‖ := norm_sub_rev a b
      linarith [norm_add_le u v, huv ▸ hle]
    have hinner : inner ℝ u v = ‖u‖ * ‖v‖ := by
      have h1 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 :=
        norm_add_sq_real u v
      rw [heq] at h1; linarith
    have hcol : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hv.le,
        Real.norm_of_nonneg hu.le, inner_smul_left, inner_smul_right, hinner]
      simp only [conj_trivial]; ring
    have hlin : ‖v‖ • (b - a) = ‖u‖ • (a - c) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol))
    have hs : 0 < ‖u‖ + ‖v‖ := by linarith
    apply hseg
    refine ⟨‖v‖ / (‖u‖ + ‖v‖), ‖u‖ / (‖u‖ + ‖v‖),
      div_nonneg hv.le hs.le, div_nonneg hu.le hs.le, by field_simp [hs.ne']; ring, ?_⟩
    have hcomb : (‖u‖ + ‖v‖) • a = ‖v‖ • b + ‖u‖ • c := by
      have h1 : ‖v‖ • b - ‖v‖ • a = ‖u‖ • a - ‖u‖ • c := by
        simpa [smul_sub] using hlin
      rw [add_smul]; apply eq_add_of_sub_eq'
      calc ‖u‖ • a + ‖v‖ • a - ‖v‖ • b
          = ‖u‖ • a - (‖v‖ • b - ‖v‖ • a) := by abel
        _ = ‖u‖ • c := by rw [h1]; abel
    calc (‖v‖ / (‖u‖ + ‖v‖)) • b + (‖u‖ / (‖u‖ + ‖v‖)) • c
        = (‖u‖ + ‖v‖)⁻¹ • (‖v‖ • b + ‖u‖ • c) := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      _ = a := by rw [← hcomb, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [mem_convexHull_triple_iff] at hmem
  rcases hmem with ⟨t0, t1, t2, h0, h1, h2, hsum, rfl⟩
  have ht0 : t0 < 1 := by
    by_contra hge; push Not at hge
    exact hda (by simp [show t0 = 1 by linarith, show t1 = 0 by linarith, show t2 = 0 by linarith])
  have hdb : ‖t0 • a + t1 • b + t2 • c - b‖ ≤ t0 * ‖a - b‖ + t2 * ‖b - c‖ := by
    have heq : t0 • a + t1 • b + t2 • c - b = t0 • (a - b) + t2 • (c - b) := by
      conv_lhs => rhs; rw [show b = (t0 + t1 + t2) • b by rw [hsum, one_smul]]
      simp only [add_smul, smul_sub]; abel
    rw [heq]
    calc ‖t0 • (a - b) + t2 • (c - b)‖
        ≤ ‖t0 • (a - b)‖ + ‖t2 • (c - b)‖ := norm_add_le _ _
      _ = t0 * ‖a - b‖ + t2 * ‖b - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h2,
            norm_sub_rev c b]
  have hdc : ‖t0 • a + t1 • b + t2 • c - c‖ ≤ t0 * ‖a - c‖ + t1 * ‖b - c‖ := by
    have heq : t0 • a + t1 • b + t2 • c - c = t0 • (a - c) + t1 • (b - c) := by
      conv_lhs => rhs; rw [show c = (t0 + t1 + t2) • c by rw [hsum, one_smul]]
      simp only [add_smul, smul_sub]; abel
    rw [heq]
    calc ‖t0 • (a - c) + t1 • (b - c)‖
        ≤ ‖t0 • (a - c)‖ + ‖t1 • (b - c)‖ := norm_add_le _ _
      _ = t0 * ‖a - c‖ + t1 * ‖b - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
  have hsum12 : t1 + t2 = 1 - t0 := by linarith
  calc ‖t0 • a + t1 • b + t2 • c - b‖ + ‖t0 • a + t1 • b + t2 • c - c‖
      ≤ t0 * ‖a - b‖ + t2 * ‖b - c‖ + (t0 * ‖a - c‖ + t1 * ‖b - c‖) := add_le_add hdb hdc
    _ = t0 * (‖a - b‖ + ‖a - c‖) + (t1 + t2) * ‖b - c‖ := by ring
    _ = t0 * (‖a - b‖ + ‖a - c‖) + (1 - t0) * ‖b - c‖ := by rw [hsum12]
    _ < t0 * (‖a - b‖ + ‖a - c‖) + (1 - t0) * (‖a - b‖ + ‖a - c‖) := by
        linarith [mul_lt_mul_of_pos_left hstrict (by linarith : 0 < 1 - t0)]
    _ = ‖a - b‖ + ‖a - c‖ := by ring

/-- A concave four-point planar Dziobek configuration with `q 3` in the convex hull of
`{q 0, q 1, q 2}` cannot satisfy `δ 0 < 0` and `0 < δ 1, δ 2, δ 3`. -/
theorem impossible_concave_four_signs_mppp
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ : Fin 4 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hmem : q 3 ∈ convexHull ℝ ({q 0, q 1, q 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (hδ0 : δ 0 < 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : 0 < δ 3)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) : False := by
  have h1 := dziobek_norm_lt hD (i := 0) (j := 1) (k := 3) (l := 1)
    (by decide) (by decide) (hq (by decide)) (hq (by decide)) (by nlinarith)
  have h2 := dziobek_norm_lt hD (i := 0) (j := 2) (k := 3) (l := 2)
    (by decide) (by decide) (hq (by decide)) (hq (by decide)) (by nlinarith)
  by_cases hseg : q 0 ∈ segment ℝ (q 1) (q 2)
  · have hseg_sum : ∀ {x a b : EuclideanSpace ℝ (Fin 2)},
        x ∈ segment ℝ a b → ‖x - a‖ + ‖x - b‖ = ‖a - b‖ := by
      rintro x a b ⟨s, t, hs, ht, hst, rfl⟩
      have ha : s • a + t • b - a = t • (b - a) := by
        calc s • a + t • b - a = s • a + t • b - (s + t) • a := by rw [hst, one_smul]
          _ = t • (b - a) := by rw [add_smul, smul_sub]; abel
      have hb : s • a + t • b - b = s • (a - b) := by
        calc s • a + t • b - b = s • a + t • b - (s + t) • b := by rw [hst, one_smul]
          _ = s • (a - b) := by rw [add_smul, smul_sub]; abel
      rw [ha, hb, norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs,
        norm_sub_rev b a]
      calc t * ‖a - b‖ + s * ‖a - b‖ = (s + t) * ‖a - b‖ := by ring
        _ = ‖a - b‖ := by rw [hst, one_mul]
    have hmem3 : q 3 ∈ segment ℝ (q 1) (q 2) := by
      rw [← convexHull_pair] at hseg ⊢
      have hsub : ({q 0, q 1, q 2} : Set _) ⊆ convexHull ℝ ({q 1, q 2} : Set _) := by
        intro x hx; rcases hx with rfl | rfl | hx
        · exact hseg
        · exact subset_convexHull ℝ _ (by simp)
        · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact subset_convexHull ℝ _ (by simp)
      exact convexHull_min hsub (convex_convexHull ℝ _) hmem
    linarith [hseg_sum hseg, hseg_sum hmem3]
  · have hlt := sum_dist_lt_of_mem_convexHull_triple hmem (hq (by decide)) hseg
    linarith



private lemma strictConvexQuad_three_cases {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hconv : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
      IsStrictConvexQuad (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3))) :
    IsStrictConvexQuad (q 0) (q 3) (q 2) (q 1) ∨
    IsStrictConvexQuad (q 0) (q 2) (q 1) (q 3) ∨
    IsStrictConvexQuad (q 0) (q 1) (q 3) (q 2) := by
  rcases hconv with ⟨σ, h0, hq⟩; rw [h0] at hq
  have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h2 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h3 : σ 3 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have h13 : σ 1 ≠ σ 3 := fun h ↦ absurd (σ.injective h) (by decide)
  have h23 : σ 2 ≠ σ 3 := fun h ↦ absurd (σ.injective h) (by decide)
  generalize σ 1 = a at hq h1 h12 h13; generalize σ 2 = b at hq h2 h12 h23
  generalize σ 3 = c at hq h3 h13 h23
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
    | exact Or.inl hq
    | exact Or.inl hq.reverse
    | exact Or.inr (Or.inl hq)
    | exact Or.inr (Or.inl hq.reverse)
    | exact Or.inr (Or.inr hq)
    | exact Or.inr (Or.inr hq.reverse)

private lemma inv_cube_sub_inv_cube {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / a ^ 3 - 1 / b ^ 3 =
      (b ^ 2 - a ^ 2) *
        ((1 / (a ^ 3 * b) + 1 / (a ^ 2 * b ^ 2) + 1 / (a * b ^ 3)) / (a + b)) := by
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']; ring

private lemma level_curve_x_lt {r24 r14 r23 r13 x3 x4 : ℝ}
    (hr24 : 0 < r24) (hr14 : 0 < r14) (hr23 : 0 < r23) (hr13 : 0 < r13)
    (h2 : r24 ≤ r23) (h1 : r14 ≤ r13) (hlt : r24 < r23 ∨ r14 < r13)
    (hx3 : r13 ^ 2 - r23 ^ 2 = -4 * x3) (hx4 : r14 ^ 2 - r24 ^ 2 = -4 * x4)
    (hx3_neg : x3 < 0) (hlev : 1 / r24 ^ 3 - 1 / r14 ^ 3 ≤ 1 / r23 ^ 3 - 1 / r13 ^ 3) :
    x3 < x4 := by
  rw [inv_cube_sub_inv_cube hr24 hr14, inv_cube_sub_inv_cube hr23 hr13, hx3, hx4] at hlev
  let N4 := 1 / (r24 ^ 3 * r14) + 1 / (r24 ^ 2 * r14 ^ 2) + 1 / (r24 * r14 ^ 3)
  let N3 := 1 / (r23 ^ 3 * r13) + 1 / (r23 ^ 2 * r13 ^ 2) + 1 / (r23 * r13 ^ 3)
  have hN4 : 0 < N4 := by positivity
  have hN_le : N3 ≤ N4 := by
    have a1 : r24 ^ 3 * r14 ≤ r23 ^ 3 * r13 :=
      mul_le_mul (pow_le_pow_left₀ hr24.le h2 3) h1 hr14.le (pow_nonneg hr23.le 3)
    have a2 : r24 ^ 2 * r14 ^ 2 ≤ r23 ^ 2 * r13 ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hr24.le h2 2) (pow_le_pow_left₀ hr14.le h1 2)
        (sq_nonneg _) (sq_nonneg _)
    have a3 : r24 * r14 ^ 3 ≤ r23 * r13 ^ 3 :=
      mul_le_mul h2 (pow_le_pow_left₀ hr14.le h1 3) (pow_nonneg hr14.le 3) hr23.le
    linarith [one_div_le_one_div_of_le (by positivity) a1,
      one_div_le_one_div_of_le (by positivity) a2, one_div_le_one_div_of_le (by positivity) a3]
  have hK_lt : N3 / (r23 + r13) < N4 / (r24 + r14) := calc
    N3 / (r23 + r13) ≤ N4 / (r23 + r13) := div_le_div_of_nonneg_right hN_le (by linarith)
    _ < N4 / (r24 + r14) :=
        div_lt_div_of_pos_left hN4 (by linarith) (by rcases hlt with h | h <;> linarith)
  have hK4 : 0 < N4 / (r24 + r14) := div_pos hN4 (by linarith)
  nlinarith

private lemma ordered_case2_coords {x3 y3 x4 y4 : ℝ}
    (hx3_gt : -1 < x3) (hx3_le : x3 ≤ 0) (hx4_gt : -1 < x4) (hx4_le : x4 ≤ 0)
    (hy3 : 0 < y3) (hy4 : y4 < 0)
    (hr24 : (x4 + 1) ^ 2 + y4 ^ 2 ≤ (x3 + 1) ^ 2 + y3 ^ 2)
    (hr34 : (x4 - x3) ^ 2 + (y4 - y3) ^ 2 ≤ (x4 + 1) ^ 2 + y4 ^ 2) :
    x3 ^ 2 + y3 ^ 2 - 1 < 0 ∧ 3 * ((x4 - x3) ^ 2 + (y4 - y3) ^ 2) ≤ 4 := by
  have hbis : x3 ^ 2 + y3 ^ 2 - 1 ≤ 2 * (x3 + 1) * x4 + 2 * y3 * y4 := by linarith
  have hobt : x3 ^ 2 + y3 ^ 2 - 1 < 0 := by nlinarith
  refine ⟨hobt, ?_⟩
  rcases le_total (3 * y3 ^ 2) 1 with hy3_sm | hy3_lg
  · have : (x3 + 1) ^ 2 ≤ 1 := by nlinarith
    linarith
  · have h1m : 2 * y3 * (-y4) ≤ 1 - y3 ^ 2 := by nlinarith
    have hsq4 : 4 * y3 ^ 2 * y4 ^ 2 ≤ (1 - y3 ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by nlinarith) h1m 2; linarith
    have hpoly : 3 * (1 - y3 ^ 2) ^ 2 ≤ 4 * y3 ^ 2 := by
      have : 4 * y3 ^ 2 - 3 * (1 - y3 ^ 2) ^ 2 = (3 * y3 ^ 2 - 1) * (3 - y3 ^ 2) := by ring
      nlinarith
    have hy4_sq : 3 * y4 ^ 2 ≤ 1 := by
      have hmul : 4 * y3 ^ 2 * (3 * y4 ^ 2) ≤ 4 * y3 ^ 2 * 1 := by linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    have h4x : (x4 + 1) ^ 2 ≤ 1 := by nlinarith
    linarith

private lemma ordered_case1_coords {x3 y3 x4 y4 : ℝ}
    (hx3_gt : -1 < x3) (hx3_lt : x3 < x4) (hx4_le : x4 ≤ 0)
    (hy3 : 0 < y3) (hy4 : 0 < y4) (hy4_lt : y4 < y3)
    (hr13 : (x3 - 1) ^ 2 + y3 ^ 2 ≤ 4)
    (hr24 : (x4 + 1) ^ 2 + y4 ^ 2 ≤ (x3 + 1) ^ 2 + y3 ^ 2)
    (hline : y3 * (1 - x4) < y4 * (1 - x3)) :
    0 < x3 ^ 2 + y3 ^ 2 - 1 ∧ (x4 - x3) ^ 2 + (y4 - y3) ^ 2 < 1 := by
  have hacute : 0 < x3 ^ 2 + y3 ^ 2 - 1 := by
    have hsq : y3 ^ 2 * (1 - x4) ^ 2 < y4 ^ 2 * (1 - x3) ^ 2 := by
      have := pow_lt_pow_left₀ hline (by nlinarith) (by norm_num : 2 ≠ 0); linarith
    have hmul : ((x4 + 1) ^ 2 + y4 ^ 2) * (1 - x3) ^ 2 ≤ ((x3 + 1) ^ 2 + y3 ^ 2) * (1 - x3) ^ 2 :=
      mul_le_mul_of_nonneg_right hr24 (sq_nonneg _)
    have hfac : (x4 - x3) * ((x4 + x3 + 2) * (1 - x3) ^ 2) <
        (x4 - x3) * (y3 ^ 2 * (2 - x3 - x4)) := by linarith
    have hstep : (x4 + x3 + 2) * (1 - x3) ^ 2 < y3 ^ 2 * (2 - x3 - x4) :=
      lt_of_mul_lt_mul_left hfac (by linarith)
    have hid : (x4 + x3 + 2) * (1 - x3) ^ 2 - (1 - x3 ^ 2) * (2 - x3 - x4) =
        2 * (1 - x3) * (x4 - x3) := by ring
    have hcomp : (1 - x3 ^ 2) * (2 - x3 - x4) < y3 ^ 2 * (2 - x3 - x4) := by nlinarith
    nlinarith
  have hr34 : (x4 - x3) ^ 2 + (y4 - y3) ^ 2 < 1 := by
    have hdy : (y3 - y4) * (1 - x3) < y3 * (x4 - x3) := by linarith
    have hdy_sq : (y4 - y3) ^ 2 * (1 - x3) ^ 2 < y3 ^ 2 * (x4 - x3) ^ 2 := by
      have := pow_lt_pow_left₀ hdy (by nlinarith) (by norm_num : 2 ≠ 0); linarith
    have hsum : ((x4 - x3) ^ 2 + (y4 - y3) ^ 2) * (1 - x3) ^ 2 <
        ((x3 - 1) ^ 2 + y3 ^ 2) * (x4 - x3) ^ 2 := by linarith
    have h4x : 4 * (x4 - x3) ^ 2 < (1 - x3) ^ 2 := by
      have hdx : (x4 - x3) ^ 2 ≤ x3 ^ 2 := by nlinarith
      have : (1 - x3) ^ 2 - 4 * x3 ^ 2 = (1 + x3) * (1 - 3 * x3) := by ring
      nlinarith
    have hmul : ((x4 - x3) ^ 2 + (y4 - y3) ^ 2) * (1 - x3) ^ 2 < (1 - x3) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos (show 0 < 1 - x3 by linarith)]
  exact ⟨hacute, hr34⟩

private lemma ordered_case2_of_coords {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    {δ : Fin 4 → ℝ} {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : q 0 ≠ q 1)
    (hp_def : ∀ i, p i = normUpper (q 0) (q 1) (q 2) (q i))
    (hp0 : p 0 = mkE2 1 0) (hp1 : p 1 = mkE2 (-1) 0)
    (hcases : IsStrictConvexQuad (p 0) (p 3) (p 2) (p 1) ∨
      IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) ∨ IsStrictConvexQuad (p 0) (p 1) (p 3) (p 2))
    (hpair : Pairwise (fun i j ↦ q i ≠ q j))
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hδ3 : 0 < δ 3) (h32 : δ 3 ≤ δ 2) (h21 : δ 2 ≤ δ 1)
    (hy3 : 0 < (p 2) 1) (hy4_neg : (p 3) 1 < 0)
    (hx3_gt : -1 < (p 2) 0) (hx3_le : (p 2) 0 ≤ 0)
    (hx4_gt : -1 < (p 3) 0) (hx4_le : (p 3) 0 ≤ 0) :
    IsStrictConvexQuad (q 0) (q 2) (q 1) (q 3) ∧
      inner ℝ (q 0 - q 2) (q 1 - q 2) < 0 ∧
      Real.sqrt 3 * ‖q 2 - q 3‖ ≤ ‖q 0 - q 1‖ := by
  have hL : 0 < ‖q 0 - q 1‖ / 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr h01)]
  have ho012 : orient2D (p 0) (p 1) (p 2) = -2 * (p 2) 1 := by
    simp only [hp0, hp1, orient2D, mkE2_zero, mkE2_one]; ring
  have ho013 : orient2D (p 0) (p 1) (p 3) = -2 * (p 3) 1 := by
    simp only [hp0, hp1, orient2D, mkE2_zero, mkE2_one]; ring
  have hle_sq : ∀ {i j k l : Fin 4}, i ≠ j → k ≠ l → δ i * δ j ≤ δ k * δ l →
      ‖p i - p j‖ ^ 2 ≤ ‖p k - p l‖ ^ 2 := fun {i j k l} hij hkl h ↦ by
    rw [hp_def i, hp_def j, hp_def k, hp_def l, normUpper_dist_sq h01, normUpper_dist_sq h01]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (dziobek_norm_le hD hij hkl (hpair hij) (hpair hkl) h) 2) (sq_nonneg _)
  have hr24_le_r23 : ((p 3) 0 + 1) ^ 2 + (p 3) 1 ^ 2 ≤ ((p 2) 0 + 1) ^ 2 + (p 2) 1 ^ 2 := by
    have h := hle_sq (i := 1) (j := 3) (k := 1) (l := 2) (by decide) (by decide) (by nlinarith)
    simp only [hp1, e2_dist_sq, mkE2_zero, mkE2_one] at h; linarith
  have hr34_le_r24 : ((p 3) 0 - (p 2) 0) ^ 2 + ((p 3) 1 - (p 2) 1) ^ 2 ≤
      ((p 3) 0 + 1) ^ 2 + (p 3) 1 ^ 2 := by
    have h := hle_sq (i := 2) (j := 3) (k := 1) (l := 3) (by decide) (by decide) (by nlinarith)
    simp only [hp1, e2_dist_sq, mkE2_zero, mkE2_one] at h; linarith
  have hord : IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) := by
    rcases hcases with h | h | h
    · rw [isStrictConvexQuad_iff] at h
      have h1 : orient2D (p 2) (p 1) (p 0) = 2 * (p 2) 1 := by
        rw [orient2D_swap_ab, orient2D_cyclic, orient2D_cyclic, ho012]; ring
      have h2 : orient2D (p 1) (p 0) (p 3) = 2 * (p 3) 1 := by rw [orient2D_swap_ab, ho013]; ring
      rcases h with ⟨_, o2, _, o4⟩ | ⟨_, o2, _, o4⟩ <;> linarith
    · exact h
    · rw [isStrictConvexQuad_iff] at h
      have h1 : orient2D (p 2) (p 0) (p 1) = -2 * (p 2) 1 := by rw [orient2D_cyclic, ho012]
      rcases h with ⟨o1, _, _, o4⟩ | ⟨o1, _, _, o4⟩ <;> linarith
  obtain ⟨hobt_p, hr34_sq⟩ := ordered_case2_coords hx3_gt hx3_le hx4_gt hx4_le hy3 hy4_neg
    hr24_le_r23 hr34_le_r24
  have hinner_eq : inner ℝ (p 0 - p 2) (p 1 - p 2) = (p 2) 0 ^ 2 + (p 2) 1 ^ 2 - 1 := by
    rw [e2_inner]; simp only [PiLp.sub_apply, hp0, hp1, mkE2_zero, mkE2_one]; ring
  have hobt : inner ℝ (q 0 - q 2) (q 1 - q 2) < 0 := by
    have hdiv : inner ℝ (q 0 - q 2) (q 1 - q 2) / (‖q 0 - q 1‖ / 2) ^ 2 < 0 := by
      rw [← normUpper_inner (c := q 2) h01, ← hp_def 0, ← hp_def 1, ← hp_def 2, hinner_eq]
      exact hobt_p
    exact (div_neg_iff.mp hdiv).elim (fun h ↦ absurd h.2 (sq_pos_of_pos hL).not_gt) (fun h ↦ h.1)
  have hdist : Real.sqrt 3 * ‖q 2 - q 3‖ ≤ ‖q 0 - q 1‖ := by
    have hp34 := normUpper_dist_sq (a := q 0) (b := q 1) (c := q 2) (p := q 2) (q := q 3) h01
    rw [← hp_def 2, ← hp_def 3, e2_dist_sq] at hp34
    have hsq3 : 3 * (‖q 2 - q 3‖ ^ 2 / (‖q 0 - q 1‖ / 2) ^ 2) ≤ 4 := by
      have : ((p 2) 0 - (p 3) 0) ^ 2 + ((p 2) 1 - (p 3) 1) ^ 2 =
          ((p 3) 0 - (p 2) 0) ^ 2 + ((p 3) 1 - (p 2) 1) ^ 2 := by ring
      linarith
    have hmul3 : 3 * ‖q 2 - q 3‖ ^ 2 ≤ 4 * (‖q 0 - q 1‖ / 2) ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hL)] at hsq3; exact hsq3
    have hsq : 3 * ‖q 2 - q 3‖ ^ 2 ≤ ‖q 0 - q 1‖ ^ 2 := by linarith
    have hsr : (Real.sqrt 3 * ‖q 2 - q 3‖) ^ 2 ≤ ‖q 0 - q 1‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; exact hsq
    nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg (q 2 - q 3)), norm_nonneg (q 0 - q 1)]
  rw [hp_def 0, hp_def 2, hp_def 1, hp_def 3, normUpper_sc_iff h01] at hord
  exact ⟨hord, hobt, hdist⟩

private lemma ordered_case1_x3_neg {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    {δ : Fin 4 → ℝ} {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : q 0 ≠ q 1)
    (hp_def : ∀ i, p i = normUpper (q 0) (q 1) (q 2) (q i))
    (hp0 : p 0 = mkE2 1 0) (hp1 : p 1 = mkE2 (-1) 0)
    (hcases : IsStrictConvexQuad (p 0) (p 3) (p 2) (p 1) ∨
      IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) ∨ IsStrictConvexQuad (p 0) (p 1) (p 3) (p 2))
    (hnot1324 : ¬ IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3))
    (hpair : Pairwise (fun i j ↦ q i ≠ q j))
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hδ2 : 0 < δ 2) (h10 : δ 1 ≤ δ 0)
    (hy3 : 0 < (p 2) 1) (hy4_pos : 0 < (p 3) 1) (hx4_le : (p 3) 0 ≤ 0)
    (hlev : 1 / ‖p 1 - p 3‖ ^ 3 - 1 / ‖p 0 - p 3‖ ^ 3 ≤
      1 / ‖p 1 - p 2‖ ^ 3 - 1 / ‖p 0 - p 2‖ ^ 3)
    (hne_pair : ‖p 1 - p 3‖ < ‖p 1 - p 2‖ ∨ ‖p 0 - p 3‖ < ‖p 0 - p 2‖)
    (hpos_p : ∀ {i j : Fin 4}, i ≠ j → 0 < ‖p i - p j‖) :
    (p 2) 0 < 0 := by
  by_contra hge; push Not at hge
  have hx30 : (p 2) 0 = 0 := by
    have hsq : ‖p 1 - p 2‖ ^ 2 ≤ ‖p 0 - p 2‖ ^ 2 := by
      rw [hp_def 1, hp_def 2, hp_def 0, normUpper_dist_sq h01, normUpper_dist_sq h01]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (dziobek_norm_le hD (i := 1) (j := 2) (k := 0) (l := 2) (by decide) (by decide)
          (hpair (by decide)) (hpair (by decide)) (mul_le_mul_of_nonneg_right h10 hδ2.le)) 2)
        (sq_nonneg _)
    simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one] at hsq; linarith
  have hr23_eq : ‖p 1 - p 2‖ = ‖p 0 - p 2‖ := by
    have hsq : ‖p 1 - p 2‖ ^ 2 = ‖p 0 - p 2‖ ^ 2 := by
      simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one]; rw [hx30]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hr23_eq, sub_self] at hlev
  have hr24_ge : ‖p 0 - p 3‖ ≤ ‖p 1 - p 3‖ := by
    rw [← inv_cube_le_iff (hpos_p (by decide)) (hpos_p (by decide))]; linarith
  have hx40 : (p 3) 0 = 0 := by
    have hsq : ‖p 0 - p 3‖ ^ 2 ≤ ‖p 1 - p 3‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr24_ge 2
    simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one] at hsq; linarith
  have hy4_lt : (p 3) 1 < (p 2) 1 := by
    have hsq_lt : (p 3) 1 ^ 2 < (p 2) 1 ^ 2 := by
      rcases hne_pair with hl | hl
      · have hsq : ‖p 1 - p 3‖ ^ 2 < ‖p 1 - p 2‖ ^ 2 := by
          rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hl
        simp only [hp1, e2_dist_sq, mkE2_zero, mkE2_one, hx30, hx40] at hsq; linarith
      · have hsq : ‖p 0 - p 3‖ ^ 2 < ‖p 0 - p 2‖ ^ 2 := by
          rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hl
        simp only [hp0, e2_dist_sq, mkE2_zero, mkE2_one, hx30, hx40] at hsq; linarith
    rwa [← abs_of_pos hy4_pos, ← abs_of_pos hy3, ← sq_lt_sq]
  have ho_321 : orient2D (p 3) (p 2) (p 1) = (p 2) 1 - (p 3) 1 := by
    simp only [hp1, orient2D, mkE2_zero, mkE2_one, hx30, hx40]; ring
  have ho_032 : orient2D (p 0) (p 3) (p 2) = (p 3) 1 - (p 2) 1 := by
    simp only [hp0, orient2D, mkE2_zero, mkE2_one, hx30, hx40]; ring
  have ho_132 : orient2D (p 1) (p 3) (p 2) = (p 2) 1 - (p 3) 1 := by
    simp only [hp1, orient2D, mkE2_zero, mkE2_one, hx30, hx40]; ring
  have ho_320 : orient2D (p 3) (p 2) (p 0) = (p 3) 1 - (p 2) 1 := by
    simp only [hp0, orient2D, mkE2_zero, mkE2_one, hx30, hx40]; ring
  rcases hcases with h | h | h
  · rw [isStrictConvexQuad_iff] at h
    rcases h with ⟨o1, o2, _, _⟩ | ⟨o1, o2, _, _⟩ <;> linarith
  · exact hnot1324 h
  · rw [isStrictConvexQuad_iff] at h
    rcases h with ⟨_, o2, o3, _⟩ | ⟨_, o2, o3, _⟩ <;> linarith

private lemma ordered_case1_x_lt_and_y_lt {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    {δ : Fin 4 → ℝ} {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : q 0 ≠ q 1)
    (hp_def : ∀ i, p i = normUpper (q 0) (q 1) (q 2) (q i))
    (hp0 : p 0 = mkE2 1 0) (hp1 : p 1 = mkE2 (-1) 0)
    (hcases : IsStrictConvexQuad (p 0) (p 3) (p 2) (p 1) ∨
      IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) ∨ IsStrictConvexQuad (p 0) (p 1) (p 3) (p 2))
    (hnot1324 : ¬ IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3))
    (hpair : Pairwise (fun i j ↦ q i ≠ q j))
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hδ3 : 0 < δ 3) (h32 : δ 3 ≤ δ 2) (h21 : δ 2 ≤ δ 1) (h10 : δ 1 ≤ δ 0)
    (hy3 : 0 < (p 2) 1) (hy4_pos : 0 < (p 3) 1)
    (hx3_gt : -1 < (p 2) 0) (hx4_le : (p 3) 0 ≤ 0)
    (hr24_le_r23 : ((p 3) 0 + 1) ^ 2 + (p 3) 1 ^ 2 ≤ ((p 2) 0 + 1) ^ 2 + (p 2) 1 ^ 2) :
    (p 2) 0 < (p 3) 0 ∧ (p 3) 1 < (p 2) 1 := by
  have hL : 0 < ‖q 0 - q 1‖ / 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr h01)]
  have hδ2 : 0 < δ 2 := lt_of_lt_of_le hδ3 h32
  have hδ1 : 0 < δ 1 := lt_of_lt_of_le hδ2 h21
  have hδ0 : 0 < δ 0 := lt_of_lt_of_le hδ1 h10
  have hp_norm : ∀ i j, ‖p i - p j‖ = ‖q i - q j‖ / (‖q 0 - q 1‖ / 2) := fun i j ↦ by
    rw [hp_def i, hp_def j, normUpper_norm h01]
  have hlev : 1 / ‖p 1 - p 3‖ ^ 3 - 1 / ‖p 0 - p 3‖ ^ 3 ≤
      1 / ‖p 1 - p 2‖ ^ 3 - 1 / ‖p 0 - p 2‖ ^ 3 := by
    have hqlev : 1 / ‖q 1 - q 3‖ ^ 3 - 1 / ‖q 0 - q 3‖ ^ 3 ≤
        1 / ‖q 1 - q 2‖ ^ 3 - 1 / ‖q 0 - q 2‖ ^ 3 := by
      rw [hD 1 3 (by decide), hD 0 3 (by decide), hD 1 2 (by decide), hD 0 2 (by decide)]
      have hprod : 0 ≤ (δ 0 - δ 1) * (δ 2 - δ 3) :=
        mul_nonneg (sub_nonneg.mpr h10) (sub_nonneg.mpr h32)
      have hid : (z - δ 1 * δ 2) - (z - δ 0 * δ 2) - ((z - δ 1 * δ 3) - (z - δ 0 * δ 3)) =
          (δ 0 - δ 1) * (δ 2 - δ 3) := by ring
      linarith
    have hfac : ∀ r1 r2 : ℝ, 1 / (r1 / (‖q 0 - q 1‖ / 2)) ^ 3 - 1 / (r2 / (‖q 0 - q 1‖ / 2)) ^ 3 =
        (‖q 0 - q 1‖ / 2) ^ 3 * (1 / r1 ^ 3 - 1 / r2 ^ 3) := fun r1 r2 ↦ by
      field_simp [hL.ne']
    simp only [hp_norm, hfac]
    exact mul_le_mul_of_nonneg_left hqlev (pow_nonneg hL.le 3)
  have hpos_p : ∀ {i j : Fin 4}, i ≠ j → 0 < ‖p i - p j‖ := fun {i j} hij ↦ by
    rw [hp_norm]; exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hpair hij))) hL
  have h2le : ‖p 1 - p 3‖ ≤ ‖p 1 - p 2‖ := by
    rw [hp_norm, hp_norm]
    exact div_le_div_of_nonneg_right (dziobek_norm_le hD (by decide) (by decide)
      (hpair (by decide)) (hpair (by decide)) (mul_le_mul_of_nonneg_left h32 hδ1.le)) hL.le
  have h1le : ‖p 0 - p 3‖ ≤ ‖p 0 - p 2‖ := by
    rw [hp_norm, hp_norm]
    exact div_le_div_of_nonneg_right (dziobek_norm_le hD (by decide) (by decide)
      (hpair (by decide)) (hpair (by decide)) (mul_le_mul_of_nonneg_left h32 hδ0.le)) hL.le
  have hne_pair : ‖p 1 - p 3‖ < ‖p 1 - p 2‖ ∨ ‖p 0 - p 3‖ < ‖p 0 - p 2‖ := by
    rcases eq_or_lt_of_le h2le with he2 | hl2
    · rcases eq_or_lt_of_le h1le with he1 | hl1
      · exfalso
        have hsq2 : ‖p 1 - p 3‖ ^ 2 = ‖p 1 - p 2‖ ^ 2 := by rw [he2]
        have hsq1 : ‖p 0 - p 3‖ ^ 2 = ‖p 0 - p 2‖ ^ 2 := by rw [he1]
        simp only [hp1, e2_dist_sq, mkE2_zero, mkE2_one] at hsq2
        simp only [hp0, e2_dist_sq, mkE2_zero, mkE2_one] at hsq1
        have hx : (p 3) 0 = (p 2) 0 := by linarith
        have hy_sq : (p 3) 1 ^ 2 = (p 2) 1 ^ 2 := by rw [hx] at hsq1; linarith
        have hy : (p 3) 1 = (p 2) 1 := by
          rw [← abs_of_pos hy4_pos, ← abs_of_pos hy3, ← sq_eq_sq_iff_abs_eq_abs]; exact hy_sq
        have hp23 : p 3 = p 2 := e2_ext hx hy
        have := hpos_p (i := 3) (j := 2) (by decide); rw [hp23, sub_self, norm_zero] at this
        exact lt_irrefl 0 this
      · exact Or.inr hl1
    · exact Or.inl hl2
  have hx3_neg : (p 2) 0 < 0 := ordered_case1_x3_neg h01 hp_def hp0 hp1 hcases hnot1324
    hpair hD hδ2 h10 hy3 hy4_pos hx4_le hlev hne_pair hpos_p
  have hx3_lt_x4 : (p 2) 0 < (p 3) 0 := level_curve_x_lt (hpos_p (by decide)) (hpos_p (by decide))
    (hpos_p (by decide)) (hpos_p (by decide)) h2le h1le hne_pair
    (by simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one]; ring)
    (by simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one]; ring) hx3_neg hlev
  have hy4_lt_y3 : (p 3) 1 < (p 2) 1 := by
    have hmul_x : 0 < ((p 3) 0 - (p 2) 0) * ((p 3) 0 + (p 2) 0 + 2) :=
      mul_pos (by linarith) (by linarith)
    have hsq : (p 3) 1 ^ 2 < (p 2) 1 ^ 2 := by
      have hid : ((p 3) 0 + 1) ^ 2 - ((p 2) 0 + 1) ^ 2 =
          ((p 3) 0 - (p 2) 0) * ((p 3) 0 + (p 2) 0 + 2) := by ring
      linarith
    rwa [← abs_of_pos hy4_pos, ← abs_of_pos hy3, ← sq_lt_sq]
  exact ⟨hx3_lt_x4, hy4_lt_y3⟩

private lemma ordered_case1_of_coords {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    {δ : Fin 4 → ℝ} {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (h01 : q 0 ≠ q 1)
    (hp_def : ∀ i, p i = normUpper (q 0) (q 1) (q 2) (q i))
    (hp0 : p 0 = mkE2 1 0) (hp1 : p 1 = mkE2 (-1) 0)
    (hcases : IsStrictConvexQuad (p 0) (p 3) (p 2) (p 1) ∨
      IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) ∨ IsStrictConvexQuad (p 0) (p 1) (p 3) (p 2))
    (hpair : Pairwise (fun i j ↦ q i ≠ q j))
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hδ3 : 0 < δ 3) (h32 : δ 3 ≤ δ 2) (h21 : δ 2 ≤ δ 1) (h10 : δ 1 ≤ δ 0)
    (hy3 : 0 < (p 2) 1) (hy4_pos : 0 < (p 3) 1)
    (hx3_gt : -1 < (p 2) 0) (hx4_le : (p 3) 0 ≤ 0)
    (hr13_le_2 : ((p 2) 0 - 1) ^ 2 + (p 2) 1 ^ 2 ≤ 4)
    (hr24_le_r23 : ((p 3) 0 + 1) ^ 2 + (p 3) 1 ^ 2 ≤ ((p 2) 0 + 1) ^ 2 + (p 2) 1 ^ 2) :
    IsStrictConvexQuad (q 0) (q 3) (q 2) (q 1) ∧
      inner ℝ (q 0 - q 2) (q 1 - q 2) > 0 ∧ 2 * ‖q 2 - q 3‖ < ‖q 0 - q 1‖ := by
  have hL : 0 < ‖q 0 - q 1‖ / 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr h01)]
  have ho012 : orient2D (p 0) (p 1) (p 2) = -2 * (p 2) 1 := by
    simp only [hp0, hp1, orient2D, mkE2_zero, mkE2_one]; ring
  have ho013 : orient2D (p 0) (p 1) (p 3) = -2 * (p 3) 1 := by
    simp only [hp0, hp1, orient2D, mkE2_zero, mkE2_one]; ring
  have hnot1324 : ¬ IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) := by
    intro h; rw [isStrictConvexQuad_iff] at h
    have h1 : orient2D (p 0) (p 2) (p 1) = 2 * (p 2) 1 := by rw [orient2D_swap_bc, ho012]; ring
    have h2 : orient2D (p 1) (p 3) (p 0) = -2 * (p 3) 1 := by
      rw [orient2D_cyclic, orient2D_cyclic, ho013]
    rcases h with ⟨o1, _, o3, _⟩ | ⟨o1, _, o3, _⟩ <;> linarith
  obtain ⟨hx3_lt_x4, hy4_lt_y3⟩ := ordered_case1_x_lt_and_y_lt h01 hp_def hp0 hp1 hcases hnot1324
    hpair hD hδ3 h32 h21 h10 hy3 hy4_pos hx3_gt hx4_le hr24_le_r23
  have hord : IsStrictConvexQuad (p 0) (p 3) (p 2) (p 1) := by
    rcases hcases with h | h | h
    · exact h
    · exact absurd h hnot1324
    · exfalso; rw [isStrictConvexQuad_iff] at h
      have ho2 : orient2D (p 1) (p 3) (p 2) =
          ((p 3) 0 + 1) * (p 2) 1 - (p 3) 1 * ((p 2) 0 + 1) := by
        simp only [hp1, orient2D, mkE2_zero, mkE2_one]; ring
      have hmul : (p 3) 1 * ((p 2) 0 + 1) < (p 2) 1 * ((p 3) 0 + 1) :=
        mul_lt_mul hy4_lt_y3 (by linarith) (by linarith) (by linarith)
      have : 0 < orient2D (p 1) (p 3) (p 2) := by rw [ho2]; linarith
      rcases h with ⟨o1, _, _, _⟩ | ⟨_, o2, _, _⟩ <;> linarith
  have hline : (p 2) 1 * (1 - (p 3) 0) < (p 3) 1 * (1 - (p 2) 0) := by
    have ho1 : orient2D (p 0) (p 3) (p 2) =
        ((p 3) 0 - 1) * (p 2) 1 - (p 3) 1 * ((p 2) 0 - 1) := by
      simp only [hp0, orient2D, mkE2_zero, mkE2_one]; ring
    have ho4 : orient2D (p 1) (p 0) (p 3) = 2 * (p 3) 1 := by rw [orient2D_swap_ab, ho013]; ring
    rw [isStrictConvexQuad_iff] at hord
    rcases hord with ⟨o1, _, _, o4⟩ | ⟨o1, _, _, o4⟩ <;> linarith
  obtain ⟨hacute_p, hr34_lt⟩ := ordered_case1_coords hx3_gt hx3_lt_x4 hx4_le hy3 hy4_pos
    hy4_lt_y3 hr13_le_2 hr24_le_r23 hline
  have hinner_eq : inner ℝ (p 0 - p 2) (p 1 - p 2) = (p 2) 0 ^ 2 + (p 2) 1 ^ 2 - 1 := by
    rw [e2_inner]; simp only [PiLp.sub_apply, hp0, hp1, mkE2_zero, mkE2_one]; ring
  have hacute : 0 < inner ℝ (q 0 - q 2) (q 1 - q 2) := by
    have : 0 < inner ℝ (q 0 - q 2) (q 1 - q 2) / (‖q 0 - q 1‖ / 2) ^ 2 := by
      rw [← normUpper_inner (c := q 2) h01, ← hp_def 0, ← hp_def 1, ← hp_def 2, hinner_eq]
      exact hacute_p
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hL)).mp this
  have hdist : 2 * ‖q 2 - q 3‖ < ‖q 0 - q 1‖ := by
    have hp34 := normUpper_dist_sq (a := q 0) (b := q 1) (c := q 2) (p := q 2) (q := q 3) h01
    rw [← hp_def 2, ← hp_def 3, e2_dist_sq] at hp34
    have hdiv1 : ‖q 2 - q 3‖ ^ 2 / (‖q 0 - q 1‖ / 2) ^ 2 < 1 := by
      have : ((p 2) 0 - (p 3) 0) ^ 2 + ((p 2) 1 - (p 3) 1) ^ 2 =
          ((p 3) 0 - (p 2) 0) ^ 2 + ((p 3) 1 - (p 2) 1) ^ 2 := by ring
      linarith
    rw [div_lt_one (sq_pos_of_pos hL)] at hdiv1
    have hsq : (2 * ‖q 2 - q 3‖) ^ 2 < ‖q 0 - q 1‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  rw [hp_def 0, hp_def 3, hp_def 2, hp_def 1, normUpper_sc_iff h01] at hord
  exact ⟨hord, hacute, hdist⟩

private lemma strictConvexQuad_exists_fix0 {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hconv : ∃ σ : Equiv.Perm (Fin 4),
      IsStrictConvexQuad (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3))) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
      IsStrictConvexQuad (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)) := by
  rcases hconv with ⟨σ, hq⟩
  let rot : Equiv.Perm (Fin 4) := ⟨fun i ↦ i + 1, fun i ↦ i - 1, fun i ↦ by simp, fun i ↦ by simp⟩
  have hrot : ∀ τ : Equiv.Perm (Fin 4),
      IsStrictConvexQuad (q (τ 0)) (q (τ 1)) (q (τ 2)) (q (τ 3)) →
      IsStrictConvexQuad (q ((rot.trans τ) 0)) (q ((rot.trans τ) 1))
        (q ((rot.trans τ) 2)) (q ((rot.trans τ) 3)) := fun τ h ↦ by
    simpa [Equiv.trans_apply, rot] using h.rotate
  have hk : σ (σ.symm 0) = 0 := σ.apply_symm_apply 0
  generalize σ.symm 0 = k at hk
  fin_cases k
  · exact ⟨σ, hk, hq⟩
  · exact ⟨rot.trans σ, by simpa [Equiv.trans_apply, rot] using hk, hrot σ hq⟩
  · exact ⟨rot.trans (rot.trans σ), by simpa [Equiv.trans_apply, rot] using hk, hrot _ (hrot σ hq)⟩
  · exact ⟨rot.trans (rot.trans (rot.trans σ)), by simpa [Equiv.trans_apply, rot] using hk,
      hrot _ (hrot _ (hrot σ hq))⟩

/-- For four strictly convex planar points satisfying Dziobek's inverse-cube law with
`0 < δ 3 ≤ δ 2 ≤ δ 1 ≤ δ 0`, the cyclic order is either `(q 0, q 3, q 2, q 1)` with an acute
angle at `q 2` and `2 * ‖q 2 - q 3‖ < ‖q 0 - q 1‖`, or `(q 0, q 2, q 1, q 3)` with an obtuse angle
at `q 2` and `√3 * ‖q 2 - q 3‖ ≤ ‖q 0 - q 1‖`. -/
theorem ordered_convex_four_bounds
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ : Fin 4 → ℝ}
    (hconv : ∃ σ : Equiv.Perm (Fin 4),
      IsStrictConvexQuad (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)))
    (hδ3 : 0 < δ 3) (h32 : δ 3 ≤ δ 2) (h21 : δ 2 ≤ δ 1) (h10 : δ 1 ≤ δ 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) :
    (IsStrictConvexQuad (q 0) (q 3) (q 2) (q 1) ∧
      0 < inner ℝ (q 0 - q 2) (q 1 - q 2) ∧ 2 * ‖q 2 - q 3‖ < ‖q 0 - q 1‖) ∨
    (IsStrictConvexQuad (q 0) (q 2) (q 1) (q 3) ∧
      inner ℝ (q 0 - q 2) (q 1 - q 2) < 0 ∧ Real.sqrt 3 * ‖q 2 - q 3‖ ≤ ‖q 0 - q 1‖) := by
  have hconv0 := strictConvexQuad_exists_fix0 hconv
  have hpair : Pairwise (fun i j ↦ q i ≠ q j) := by
    rcases hconv0 with ⟨σ, _, hsc⟩; have hne := hsc.pairwise_ne
    intro i j hij
    have hσ : σ.symm i ≠ σ.symm j := fun h ↦ hij (σ.symm.injective h)
    rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j]
    generalize σ.symm i = a at hσ; generalize σ.symm j = b at hσ
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
  have h01 : q 0 ≠ q 1 := hpair (by decide)
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ normUpper (q 0) (q 1) (q 2) (q i)
  have hp0 : p 0 = mkE2 1 0 := normUpper_left h01
  have hp1 : p 1 = mkE2 (-1) 0 := normUpper_right h01
  have hcases : IsStrictConvexQuad (p 0) (p 3) (p 2) (p 1) ∨
      IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) ∨ IsStrictConvexQuad (p 0) (p 1) (p 3) (p 2) := by
    rcases strictConvexQuad_three_cases hconv0 with h | h | h
    · exact Or.inl ((normUpper_sc_iff h01).mpr h)
    · exact Or.inr (Or.inl ((normUpper_sc_iff h01).mpr h))
    · exact Or.inr (Or.inr ((normUpper_sc_iff h01).mpr h))
  let x3 := (p 2) 0; let y3 := (p 2) 1; let x4 := (p 3) 0; let y4 := (p 3) 1
  have ho012 : orient2D (p 0) (p 1) (p 2) = -2 * y3 := by
    simp only [hp0, hp1, orient2D, mkE2_zero, mkE2_one]; ring
  have ho013 : orient2D (p 0) (p 1) (p 3) = -2 * y4 := by
    simp only [hp0, hp1, orient2D, mkE2_zero, mkE2_one]; ring
  have hy3_ne : y3 ≠ 0 := by
    intro h0; have hz : orient2D (p 0) (p 1) (p 2) = 0 := by rw [ho012, h0]; ring
    have h1 : orient2D (p 0) (p 2) (p 1) = 0 := by rw [orient2D_swap_bc, hz, neg_zero]
    have h2 : orient2D (p 2) (p 0) (p 1) = 0 := by rw [orient2D_cyclic, hz]
    have h3 : orient2D (p 2) (p 1) (p 0) = 0 := by rw [orient2D_swap_bc, h2, neg_zero]
    rcases hcases with h | h | h <;>
      (rw [isStrictConvexQuad_iff] at h; rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;> linarith)
  have hy3 : 0 < y3 := lt_of_le_of_ne (normUpper_third_nonneg (q 0) (q 1) (q 2)) hy3_ne.symm
  have hy4_ne : y4 ≠ 0 := by
    intro h0; have hz : orient2D (p 0) (p 1) (p 3) = 0 := by rw [ho013, h0]; ring
    have h1 : orient2D (p 1) (p 0) (p 3) = 0 := by rw [orient2D_swap_ab, hz, neg_zero]
    have h2 : orient2D (p 1) (p 3) (p 0) = 0 := by rw [orient2D_cyclic, orient2D_cyclic, hz]
    rcases hcases with h | h | h <;>
      (rw [isStrictConvexQuad_iff] at h; rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;> linarith)
  have hle_sq : ∀ {i j k l : Fin 4}, i ≠ j → k ≠ l → δ i * δ j ≤ δ k * δ l →
      ‖p i - p j‖ ^ 2 ≤ ‖p k - p l‖ ^ 2 := fun {i j k l} hij hkl h ↦ by
    rw [normUpper_dist_sq h01, normUpper_dist_sq h01]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (dziobek_norm_le hD hij hkl (hpair hij) (hpair hkl) h) 2) (sq_nonneg _)
  have hp01_sq : ‖p 0 - p 1‖ ^ 2 = 4 := by
    simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one]; norm_num
  have hr23_le_r13 : (x3 + 1) ^ 2 + y3 ^ 2 ≤ (x3 - 1) ^ 2 + y3 ^ 2 := by
    have h := hle_sq (i := 1) (j := 2) (k := 0) (l := 2) (by decide) (by decide) (by nlinarith)
    simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one] at h; linarith
  have hr24_le_r14 : (x4 + 1) ^ 2 + y4 ^ 2 ≤ (x4 - 1) ^ 2 + y4 ^ 2 := by
    have h := hle_sq (i := 1) (j := 3) (k := 0) (l := 3) (by decide) (by decide) (by nlinarith)
    simp only [hp0, hp1, e2_dist_sq, mkE2_zero, mkE2_one] at h; linarith
  have hr13_le_2 : (x3 - 1) ^ 2 + y3 ^ 2 ≤ 4 := by
    have h := hle_sq (i := 0) (j := 2) (k := 0) (l := 1) (by decide) (by decide) (by nlinarith)
    rw [hp01_sq, hp0, e2_dist_sq] at h
    simp only [mkE2_zero, mkE2_one] at h; linarith
  have hr14_le_2 : (x4 - 1) ^ 2 + y4 ^ 2 ≤ 4 := by
    have h := hle_sq (i := 0) (j := 3) (k := 0) (l := 1) (by decide) (by decide) (by nlinarith)
    rw [hp01_sq, hp0, e2_dist_sq] at h
    simp only [mkE2_zero, mkE2_one] at h; linarith
  have hr24_le_r23 : (x4 + 1) ^ 2 + y4 ^ 2 ≤ (x3 + 1) ^ 2 + y3 ^ 2 := by
    have h := hle_sq (i := 1) (j := 3) (k := 1) (l := 2) (by decide) (by decide) (by nlinarith)
    simp only [hp1, e2_dist_sq, mkE2_zero, mkE2_one] at h; linarith
  have hx3_le : x3 ≤ 0 := by linarith
  have hx4_le : x4 ≤ 0 := by linarith
  have hx3_gt : -1 < x3 := by nlinarith [sq_pos_of_pos hy3]
  have hx4_gt : -1 < x4 := by nlinarith [sq_pos_of_ne_zero hy4_ne]
  rcases lt_or_gt_of_ne hy4_ne with hy4_neg | hy4_pos
  · exact Or.inr (ordered_case2_of_coords h01 (fun _ ↦ rfl) hp0 hp1 hcases hpair hD hδ3 h32 h21
      hy3 hy4_neg hx3_gt hx3_le hx4_gt hx4_le)
  · exact Or.inl (ordered_case1_of_coords h01 (fun _ ↦ rfl) hp0 hp1 hcases hpair hD hδ3 h32 h21 h10
      hy3 hy4_pos hx3_gt hx4_le hr13_le_2 hr24_le_r23)

end Dynamics

end Papers.«arxiv_2308_12901»
