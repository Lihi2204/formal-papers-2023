module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import PaperLib.Geometry.Polygon.Chord.Basic
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Core Geometric Definitions for Non-Extensible Closed Curves and Convex Polygons

Formalization of the geometric configuration spaces, extremal polygons, and convexity classes in
Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of points on non-extensible closed curves in
$\mathbb{R}^3$ realizing maximum energies* (`arXiv:2306.10488`):

## Main declarations

* `Papers.«arxiv-2306.10488».IsUnitBoundedEdges`, `Papers.«arxiv-2306.10488».IsUnitEdges`,
  `Papers.«arxiv-2306.10488».NonExtensibleClosedCurve`,
  `Papers.«arxiv-2306.10488».NonExtensibleClosedCurve.toPolygon`,
  `Papers.«arxiv-2306.10488».NonExtensibleClosedCurve.isUnitBoundedEdges`,
  `Papers.«arxiv-2306.10488».NonExtensibleClosedCurve.eq_lineMap_of_edgeLength_eq_one`,
  `Papers.«arxiv-2306.10488».exists_nonExtensibleClosedCurve_toPolygon_eq`.
* `Papers.«arxiv-2306.10488».stdEmbed23`, `Papers.«arxiv-2306.10488».isometry_stdEmbed23`,
  `Papers.«arxiv-2306.10488».unitRegularSpace`, `Papers.«arxiv-2306.10488».doubleStraightArc`,
  `Papers.«arxiv-2306.10488».doubleStraightArcSpace`.
* `Papers.«arxiv-2306.10488».IsCollinearConvex`, `Papers.«arxiv-2306.10488».IsPlanarConvexPolygon`,
  `Papers.«arxiv-2306.10488».IsConvexSpacePolygon`,
  `Papers.«arxiv-2306.10488».IsCongruentToRegular`,
  `Papers.«arxiv-2306.10488».IsCongruentToDoubleArc`.

## Source correspondence

* Section 1.1 (`Cheng-Wang_4.tex`, lines 124–201): non-extensible closed curve class
  `\mathcal{G}_n` (`NonExtensibleClosedCurve`), regular `n`-gon `\Gamma_n^o` (`unitRegularSpace`),
  and double straight arc `\Gamma_{2m}^-` (`doubleStraightArc`, `doubleStraightArcSpace`).
* Section 3 (`Cheng-Wang_4.tex`, lines 366–426): planar and degenerate collinear convex `n`-gons
  (`IsCollinearConvex`, `IsPlanarConvexPolygon`, `IsConvexSpacePolygon`).

-/

public section

open Filter Module Set
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Non-Extensible Closed Curves and Unit-Edge Constraints -/

section CurveModel

/-- A polygon `poly : Polygon P n` has unit-bounded edges if `poly.edgeLength i ≤ 1` for every
`i : Fin n`. -/
def IsUnitBoundedEdges {P : Type*} [PseudoMetricSpace P] {n : ℕ} (poly : Polygon P n) : Prop :=
  ∀ i : Fin n, poly.edgeLength i ≤ 1

/-- Characterization of `IsUnitBoundedEdges`. -/
@[grind =] theorem isUnitBoundedEdges_iff {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} :
    IsUnitBoundedEdges poly ↔ ∀ i : Fin n, poly.edgeLength i ≤ 1 := Iff.rfl

/-- A polygon `poly : Polygon P n` has all edges of length `1`. -/
def IsUnitEdges {P : Type*} [PseudoMetricSpace P] {n : ℕ} (poly : Polygon P n) : Prop :=
  ∀ i : Fin n, poly.edgeLength i = 1

/-- Characterization of `IsUnitEdges`. -/
@[grind =] theorem isUnitEdges_iff {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} :
    IsUnitEdges poly ↔ ∀ i : Fin n, poly.edgeLength i = 1 := Iff.rfl

/-- Every polygon with all edges of length `1` has unit-bounded edges. -/
theorem IsUnitEdges.isUnitBoundedEdges {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} (h : IsUnitEdges poly) : IsUnitBoundedEdges poly :=
  fun i ↦ (h i).le

/-- A closed `1`-Lipschitz (non-extensible) curve of period `n` in `EuclideanSpace ℝ (Fin 3)` with
`n` evenly spaced particle locations at `0, 1, ..., n - 1`. -/
@[ext]
structure NonExtensibleClosedCurve (n : ℕ) where
  /-- Arc-length-parameterized closed curve in `ℝ³`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Periodicity `γ (t + n) = γ t`. -/
  periodic' : ∀ t : ℝ, toFun (t + n) = toFun t
  /-- Non-extensibility: `γ` is `1`-Lipschitz. -/
  lipschitz' : LipschitzWith 1 toFun

/-- Function coercion for `NonExtensibleClosedCurve`. -/
instance instCoeFunNonExtensibleClosedCurve {n : ℕ} :
    CoeFun (NonExtensibleClosedCurve n) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin 3)) :=
  ⟨NonExtensibleClosedCurve.toFun⟩

/-- Periodicity of `NonExtensibleClosedCurve`. -/
@[simp, grind =] theorem NonExtensibleClosedCurve.periodic {n : ℕ}
    (γ : NonExtensibleClosedCurve n) (t : ℝ) : γ (t + n) = γ t :=
  γ.periodic' t

/-- `1`-Lipschitz bound for `NonExtensibleClosedCurve`. -/
theorem NonExtensibleClosedCurve.dist_le {n : ℕ} (γ : NonExtensibleClosedCurve n) (s t : ℝ) :
    dist (γ s) (γ t) ≤ |s - t| := by
  have h := γ.lipschitz'.dist_le_mul s t
  simpa [Real.dist_eq] using h

/-- Continuity of `NonExtensibleClosedCurve`. -/
theorem NonExtensibleClosedCurve.continuous {n : ℕ} (γ : NonExtensibleClosedCurve n) :
    Continuous γ :=
  γ.lipschitz'.continuous

/-- The `n`-gon of particle positions `i ↦ γ (i : ℝ)` along a `NonExtensibleClosedCurve n`. -/
def NonExtensibleClosedCurve.toPolygon {n : ℕ} (γ : NonExtensibleClosedCurve n) :
    Polygon (EuclideanSpace ℝ (Fin 3)) n :=
  ⟨fun i ↦ γ (i : ℝ)⟩

/-- Definitional evaluation of `NonExtensibleClosedCurve.toPolygon`. -/
@[simp, grind =] theorem NonExtensibleClosedCurve.toPolygon_apply {n : ℕ}
    (γ : NonExtensibleClosedCurve n) (i : Fin n) : γ.toPolygon i = γ (i : ℝ) := by rfl

/-- Every `NonExtensibleClosedCurve n` induces a particle polygon with `IsUnitBoundedEdges`. -/
theorem NonExtensibleClosedCurve.isUnitBoundedEdges {n : ℕ} (γ : NonExtensibleClosedCurve n) :
    IsUnitBoundedEdges γ.toPolygon := fun i ↦ by
  rw [Polygon.edgeLength_def, NonExtensibleClosedCurve.toPolygon_apply,
    NonExtensibleClosedCurve.toPolygon_apply]
  rcases eq_or_lt_of_le (show i.val + 1 ≤ n from i.isLt) with hlast | hlt
  · have hrot : finRotate n i = ⟨0, by omega⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
    have hn_eq : ((i : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
    rw [hrot, Fin.val_mk, Nat.cast_zero, ← γ.periodic 0, zero_add]
    exact (γ.dist_le _ _).trans_eq (by rw [← hn_eq, abs_of_neg (by linarith)]; ring)
  · have hrot : (finRotate n i : ℕ) = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hlt
    rw [hrot, Nat.cast_add, Nat.cast_one]
    exact (γ.dist_le _ _).trans_eq (by rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg,
      abs_one])

/-- When a consecutive particle chord `dist (γ i) (γ (i + 1))` has length `1`, any `1`-Lipschitz
curve `γ` traces the straight line segment between `γ i` and `γ (i + 1)` on `[i, i + 1]`. -/
theorem NonExtensibleClosedCurve.eq_lineMap_of_edgeLength_eq_one {n : ℕ}
    (γ : NonExtensibleClosedCurve n) (i : Fin n) (hedge : γ.toPolygon.edgeLength i = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    γ ((i : ℝ) + t) = AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate n i)) t := by
  have hnext : γ ((i : ℝ) + 1) = γ.toPolygon (finRotate n i) := by
    rw [NonExtensibleClosedCurve.toPolygon_apply]
    rcases eq_or_lt_of_le (show i.val + 1 ≤ n from i.isLt) with hlast | hlt
    · have hrot : finRotate n i = ⟨0, by omega⟩ :=
        Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
      have hn_eq : ((i : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
      rw [hrot, Fin.val_mk, Nat.cast_zero, hn_eq, ← γ.periodic 0, zero_add]
    · rw [Fin.coe_finRotate_of_add_one_lt hlt, Nat.cast_add, Nat.cast_one]
  have hd1 : dist (γ (i : ℝ)) (γ ((i : ℝ) + t)) ≤ t := by
    refine (γ.dist_le (i : ℝ) ((i : ℝ) + t)).trans_eq ?_
    rw [show (i : ℝ) - ((i : ℝ) + t) = -t by ring, abs_neg, abs_of_nonneg ht0]
  have hd2 : dist (γ ((i : ℝ) + t)) (γ ((i : ℝ) + 1)) ≤ 1 - t := by
    refine (γ.dist_le ((i : ℝ) + t) ((i : ℝ) + 1)).trans_eq ?_
    rw [show (i : ℝ) + t - ((i : ℝ) + 1) = -(1 - t) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hsum : dist (γ (i : ℝ)) (γ ((i : ℝ) + 1)) = 1 := by
    rw [Polygon.edgeLength_def, NonExtensibleClosedCurve.toPolygon_apply,
      NonExtensibleClosedCurve.toPolygon_apply] at hedge
    exact hnext ▸ hedge
  have htri : 1 ≤ dist (γ (i : ℝ)) (γ ((i : ℝ) + t)) +
      dist (γ ((i : ℝ) + t)) (γ ((i : ℝ) + 1)) := by
    calc
      (1 : ℝ) = dist (γ (i : ℝ)) (γ ((i : ℝ) + 1)) := hsum.symm
      _ ≤ dist (γ (i : ℝ)) (γ ((i : ℝ) + t)) + dist (γ ((i : ℝ) + t)) (γ ((i : ℝ) + 1)) :=
        dist_triangle _ _ _
  have heq1 : dist (γ (i : ℝ)) (γ ((i : ℝ) + t)) = t := by linarith
  have heq2 : dist (γ ((i : ℝ) + t)) (γ ((i : ℝ) + 1)) = 1 - t := by linarith
  set u := γ ((i : ℝ) + t) - γ (i : ℝ)
  set v := γ ((i : ℝ) + 1) - γ ((i : ℝ) + t)
  have hu : ‖u‖ = t := by simpa [u, dist_eq_norm, norm_sub_rev] using heq1
  have hv : ‖v‖ = 1 - t := by simpa [v, dist_eq_norm, norm_sub_rev] using heq2
  have huv : ‖u + v‖ = 1 := by
    have : u + v = γ ((i : ℝ) + 1) - γ (i : ℝ) := by simp only [u, v]; abel
    rw [this, ← dist_eq_norm, dist_comm, hsum]
  have hdiff : ‖(1 - t) • u - t • v‖ ^ 2 = 0 := by
    have hin : ⟪u, v⟫ = t * (1 - t) := by
      have hsq : ‖u + v‖ ^ 2 = (t + (1 - t)) ^ 2 := by rw [huv]; norm_num
      rw [norm_add_sq_real, hu, hv] at hsq
      linarith
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg ht0, hu, hv, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hin]
    ring
  have hvec0 : (1 - t) • u - t • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have hline : γ ((i : ℝ) + t) = (1 - t) • γ (i : ℝ) + t • γ ((i : ℝ) + 1) := by
    have h1 : (1 - t) • (γ ((i : ℝ) + t) - γ (i : ℝ)) = t • (γ ((i : ℝ) + 1) - γ ((i : ℝ) + t)) :=
      sub_eq_zero.mp hvec0
    have h2 : ((1 - t) + t) • γ ((i : ℝ) + t) = (1 - t) • γ (i : ℝ) + t • γ ((i : ℝ) + 1) := by
      rw [add_smul]
      linear_combination (norm := module) h1
    simpa using h2
  rw [hline, ← hnext, AffineMap.lineMap_apply_module]
  rfl

private noncomputable def unitOrthVec3 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  if v 0 = 0 ∧ v 1 = 0 then b 0
  else (Real.sqrt (v 0 ^ 2 + v 1 ^ 2))⁻¹ • ((-(v 1)) • b 0 + v 0 • b 1)

private lemma unitOrthVec3_norm (v : EuclideanSpace ℝ (Fin 3)) : ‖unitOrthVec3 v‖ = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  dsimp only [unitOrthVec3]
  split_ifs with h
  · exact b.orthonormal.1 0
  · have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      exact h ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])⟩
    have hnorm : ‖(-(v 1)) • b 0 + v 0 • b 1‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt hpos.le, norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 0,
        b.orthonormal.1 1, inner_smul_left, inner_smul_right,
        b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs, neg_sq]
      ring
    rw [norm_smul, hnorm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

private lemma unitOrthVec3_inner (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, unitOrthVec3 v⟫ = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  dsimp only [unitOrthVec3]
  split_ifs with h
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [EuclideanSpace.basisFun_apply, h.1]
  · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hb0 : ⟪v, b 0⟫ = v 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [b, EuclideanSpace.basisFun_apply]
    have hb1 : ⟪v, b 1⟫ = v 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hb0, hb1]
    ring

private lemma dist_le_of_piecewise_halfInt {E : Type*} [PseudoMetricSpace E] (f : ℝ → E)
    (hloc : ∀ k : ℤ, ∀ s ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      ∀ t ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2), dist (f s) (f t) ≤ |s - t|) :
    LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, Real.dist_eq, abs_sub_comm]
    simpa [Real.dist_eq] using this t s (le_of_not_ge hst)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  change dist (f s) (f t) ≤ t - s
  have hstep : ∀ (m : ℕ) (s : ℝ), s ≤ t → Int.floor (2 * t) - Int.floor (2 * s) = m →
      dist (f s) (f t) ≤ t - s := by
    intro m
    induction m with
    | zero =>
      intro s hst hm
      have hba : (Int.floor (2 * t) : ℝ) = Int.floor (2 * s) := by
        exact_mod_cast (by omega : Int.floor (2 * t) = Int.floor (2 * s))
      have hs_mem :
          s ∈ Set.Icc ((Int.floor (2 * s) : ℝ) / 2) (((Int.floor (2 * s) : ℝ) + 1) / 2) :=
        ⟨by linarith [Int.floor_le (2 * s)], by linarith [Int.lt_floor_add_one (2 * s)]⟩
      have ht_mem :
          t ∈ Set.Icc ((Int.floor (2 * s) : ℝ) / 2) (((Int.floor (2 * s) : ℝ) + 1) / 2) :=
        ⟨by linarith [Int.floor_le (2 * t), hba],
          by linarith [Int.lt_floor_add_one (2 * t), hba]⟩
      have h1 := hloc (Int.floor (2 * s)) s hs_mem t ht_mem
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h1
    | succ m ih =>
      intro s hst hm
      set a := Int.floor (2 * s)
      set mid : ℝ := ((a : ℝ) + 1) / 2
      have hs_ge : (a : ℝ) / 2 ≤ s := by linarith [Int.floor_le (2 * s)]
      have hs_le : s ≤ mid := by dsimp [mid]; linarith [Int.lt_floor_add_one (2 * s)]
      have hmid_le_t : mid ≤ t := by
        have ha1 : ((a : ℝ) + 1) ≤ Int.floor (2 * t) := by
          exact_mod_cast (by omega : a + 1 ≤ Int.floor (2 * t))
        have hbt : (Int.floor (2 * t) : ℝ) ≤ 2 * t := Int.floor_le (2 * t)
        dsimp [mid]; linarith
      have hs_dist : dist (f s) (f mid) ≤ mid - s := by
        have h1 := hloc a s ⟨hs_ge, hs_le⟩ mid ⟨by linarith, le_rfl⟩
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)] at h1
      have hfloor_mid : Int.floor (2 * mid) = a + 1 := by
        have h2m : 2 * mid = ((a + 1 : ℤ) : ℝ) := by dsimp [mid]; push_cast; ring
        rw [h2m, Int.floor_intCast]
      have ht_dist := ih mid hmid_le_t (by rw [hfloor_mid]; omega)
      exact (dist_triangle (f s) (f mid) (f t)).trans (by linarith)
  have hab : Int.floor (2 * s) ≤ Int.floor (2 * t) := Int.floor_mono (by linarith)
  exact hstep (Int.floor (2 * t) - Int.floor (2 * s)).toNat s hst
    (Int.toNat_of_nonneg (sub_nonneg.mpr hab)).symm

/-- Every `poly : Polygon (EuclideanSpace ℝ (Fin 3)) n` (`1 ≤ n`) with `IsUnitBoundedEdges poly`
is realized by a closed `1`-Lipschitz curve `γ : NonExtensibleClosedCurve n` whose restriction to
each half-integer interval has speed `1` (exact total arc length `n`). -/
theorem exists_nonExtensibleClosedCurve_toPolygon_eq {n : ℕ} (hn : 1 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (h : IsUnitBoundedEdges poly) :
    ∃ γ : NonExtensibleClosedCurve n, γ.toPolygon = poly ∧
      ∀ k : ℤ, ∀ s ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
        ∀ t ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2), dist (γ s) (γ t) = |s - t| := by
  have h2n_pos : 0 < 2 * n := by omega
  let w : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) := fun idx ↦
    let i : Fin n := ⟨idx.val / 2, Nat.div_lt_of_lt_mul idx.isLt⟩
    if idx.val % 2 = 0 then poly i
    else midpoint ℝ (poly i) (poly (finRotate n i)) +
      ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2)) • unitOrthVec3 (poly.edgeVec i)
  have hw_even : ∀ i : Fin n, w ⟨2 * i.val, by omega⟩ = poly i := fun i ↦ by
    have hdiv : (2 * i.val) / 2 = i.val := Nat.mul_div_right i.val two_pos
    simp only [w, Nat.mul_mod_right, ↓reduceIte, hdiv, Fin.eta]
  have hw_odd : ∀ i : Fin n,
      w ⟨2 * i.val + 1, by omega⟩ = midpoint ℝ (poly i) (poly (finRotate n i)) +
        ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2)) • unitOrthVec3 (poly.edgeVec i) :=
    fun i ↦ by
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      simp [w, hmod, hdiv]
  have hw_step : ∀ k : ℤ,
      let k0 : Fin (2 * n) := ⟨(k % (2 * n : ℤ)).toNat, by
        have := Int.emod_nonneg k (by positivity : (2 * n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < 2 * n)
        omega⟩
      let k1 : Fin (2 * n) := ⟨((k + 1) % (2 * n : ℤ)).toNat, by
        have := Int.emod_nonneg (k + 1) (by positivity : (2 * n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (k + 1) (by positivity : (0 : ℤ) < 2 * n)
        omega⟩
      dist (w k0) (w k1) = 1 / 2 := fun k ↦ by
    intro k0 k1
    set r : ℕ := (k % (2 * n : ℤ)).toNat
    have hr_lt : r < 2 * n := k0.isLt
    have hr_eq : (r : ℤ) = k % (2 * n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
    have hk0_eq : k0 = ⟨r, hr_lt⟩ := rfl
    have hk_mod_succ : (k + 1) % (2 * n : ℤ) = (r + 1 : ℤ) % (2 * n : ℤ) := by
      have hr_mod : (r : ℤ) % (2 * n : ℤ) = r :=
        Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)
      calc
        (k + 1) % (2 * n : ℤ) = (k % (2 * n : ℤ) + 1 % (2 * n : ℤ)) % (2 * n : ℤ) :=
          Int.add_emod k 1 (2 * n : ℤ)
        _ = ((r : ℤ) % (2 * n : ℤ) + 1 % (2 * n : ℤ)) % (2 * n : ℤ) := by
          rw [← hr_eq, hr_mod]
        _ = (r + 1 : ℤ) % (2 * n : ℤ) := (Int.add_emod (r : ℤ) 1 (2 * n : ℤ)).symm
    let i : Fin n := ⟨r / 2, Nat.div_lt_of_lt_mul hr_lt⟩
    have hi_le : 0 ≤ 1 - poly.edgeLength i ^ 2 := by
      have h1 := h i; have hnn := poly.edgeLength_nonneg i; nlinarith
    have hnorm_half : ∀ sgn : ℝ, sgn ^ 2 = 1 →
        ‖(1 / 2 : ℝ) • poly.edgeVec i +
          (sgn * ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2))) •
            unitOrthVec3 (poly.edgeVec i)‖ = 1 / 2 := fun sgn hsgn ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        unitOrthVec3_norm, mul_one, ← poly.edgeLength_eq_norm_edgeVec i, inner_smul_left,
        inner_smul_right, unitOrthVec3_inner]
      simp only [starRingEnd_apply, star_trivial, mul_zero, add_zero, sq_abs, mul_pow,
        Real.sq_sqrt hi_le]
      linear_combination (1 / 4 * (1 - poly.edgeLength i ^ 2)) * hsgn
    rcases Nat.even_or_odd' r with ⟨q, hq | hq⟩
    · have hq_lt : q < n := by omega
      have hi_eq : i = ⟨q, hq_lt⟩ := Fin.ext (by dsimp [i]; omega)
      have hk1_eq : k1 = ⟨2 * q + 1, by omega⟩ := by
        ext; dsimp [k1]; rw [hk_mod_succ, hq]
        rw [show ((2 * q : ℕ) : ℤ) + 1 = ((2 * q + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (by omega : 2 * q + 1 < 2 * n)),
          Int.toNat_natCast]
      rw [hk0_eq, show (⟨r, hr_lt⟩ : Fin (2 * n)) = ⟨2 * q, by omega⟩ by ext; exact hq, hk1_eq,
        hw_even ⟨q, hq_lt⟩, hw_odd ⟨q, hq_lt⟩, ← hi_eq, dist_comm, dist_eq_norm]
      have hvec_eq : midpoint ℝ (poly i) (poly (finRotate n i)) - poly i =
          (1 / 2 : ℝ) • poly.edgeVec i := by
        rw [midpoint_eq_smul_add, invOf_eq_inv, one_div, Polygon.edgeVec_def, vsub_eq_sub,
          smul_add, smul_sub]
        module
      have hre : midpoint ℝ (poly i) (poly (finRotate n i)) +
          ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2)) • unitOrthVec3 (poly.edgeVec i) -
          poly i =
          (1 / 2 : ℝ) • poly.edgeVec i +
            (1 * ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2))) •
              unitOrthVec3 (poly.edgeVec i) := by
        rw [← hvec_eq, one_mul]; abel
      rw [hre]
      exact hnorm_half 1 (by norm_num)
    · have hq_lt : q < n := by omega
      have hi_eq : i = ⟨q, hq_lt⟩ := Fin.ext (by dsimp [i]; omega)
      have hk0' : k0 = ⟨2 * q + 1, by omega⟩ := by ext; exact hq
      have hk1_eq : k1 = ⟨2 * (finRotate n i).val, by omega⟩ := by
        ext; dsimp [k1]; rw [hk_mod_succ, hq]
        rcases eq_or_lt_of_le (show q + 1 ≤ n from hq_lt) with hq1 | hq1
        · have hrot : finRotate n i = ⟨0, hn⟩ :=
            Fin.ext (by rw [hi_eq, Fin.coe_finRotate_eq_ite]; simp [hq1])
          rw [hrot, Fin.val_mk, mul_zero,
            show ((2 * q + 1 : ℕ) : ℤ) + 1 = ((2 * n : ℕ) : ℤ) by omega]
          simp
        · have hrot : (finRotate n i : ℕ) = q + 1 := by
            rw [hi_eq]; exact Fin.coe_finRotate_of_add_one_lt hq1
          rw [hrot, show ((2 * q + 1 : ℕ) : ℤ) + 1 = ((2 * (q + 1) : ℕ) : ℤ) by omega,
            Int.emod_eq_of_lt (by positivity)
              (by exact_mod_cast (by omega : 2 * (q + 1) < 2 * n)),
            Int.toNat_natCast]
      rw [hk0', hk1_eq, hw_odd ⟨q, hq_lt⟩, hw_even (finRotate n i), ← hi_eq, dist_comm,
        dist_eq_norm]
      have hvec_eq : poly (finRotate n i) - midpoint ℝ (poly i) (poly (finRotate n i)) =
          (1 / 2 : ℝ) • poly.edgeVec i := by
        rw [midpoint_eq_smul_add, invOf_eq_inv, one_div, Polygon.edgeVec_def, vsub_eq_sub,
          smul_add, smul_sub]
        module
      have hre : poly (finRotate n i) - (midpoint ℝ (poly i) (poly (finRotate n i)) +
          ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2)) • unitOrthVec3 (poly.edgeVec i)) =
          (1 / 2 : ℝ) • poly.edgeVec i +
            ((-1) * ((1 / 2 : ℝ) * Real.sqrt (1 - poly.edgeLength i ^ 2))) •
              unitOrthVec3 (poly.edgeVec i) := by
        rw [← hvec_eq]; module
      rw [hre]
      exact hnorm_half (-1) (by norm_num)
  let segPt : ℤ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    w ⟨(k % (2 * n : ℤ)).toNat, by
      have := Int.emod_nonneg k (by positivity : (2 * n : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < 2 * n)
      omega⟩
  let toFun : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    let k := Int.floor (2 * t)
    AffineMap.lineMap (segPt k) (segPt (k + 1)) (Int.fract (2 * t))
  have hseg_eq : ∀ (k : ℤ) {t : ℝ}, t ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2) →
      toFun t = AffineMap.lineMap (segPt k) (segPt (k + 1)) (2 * t - k) := fun k t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · have h2t : 2 * t = ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hfl : Int.floor (2 * t) = k + 1 := by rw [h2t, Int.floor_intCast]
      have hfr : Int.fract (2 * t) = 0 := by rw [Int.fract, hfl, h2t, sub_self]
      have hsub1 : 2 * t - (k : ℝ) = 1 := by linarith
      dsimp [toFun]
      rw [hfl, hfr, hsub1, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    · have hfl : Int.floor (2 * t) = k := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith⟩
      have hfr : Int.fract (2 * t) = 2 * t - k := by rw [Int.fract, hfl]
      dsimp [toFun]
      rw [hfl, hfr]
  have hloc_eq : ∀ (k : ℤ), ∀ s ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      ∀ t ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2), dist (toFun s) (toFun t) = |s - t| :=
    fun k s hs t ht ↦ by
      rw [hseg_eq k hs, hseg_eq k ht, AffineMap.lineMap_apply_module,
        AffineMap.lineMap_apply_module]
      have hsub : ((1 - (2 * s - k)) • segPt k + (2 * s - k) • segPt (k + 1)) -
          ((1 - (2 * t - k)) • segPt k + (2 * t - k) • segPt (k + 1)) =
          (2 * (s - t)) • (segPt (k + 1) - segPt k) := by module
      rw [dist_eq_norm, hsub, norm_smul, ← dist_eq_norm, dist_comm, hw_step k, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos]
      ring
  have hloc_le : ∀ k : ℤ, ∀ s ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      ∀ t ∈ Set.Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2), dist (toFun s) (toFun t) ≤ |s - t| :=
    fun k s hs t ht ↦ (hloc_eq k s hs t ht).le
  have hper : ∀ t : ℝ, toFun (t + n) = toFun t := fun t ↦ by
    have hfl : Int.floor (2 * (t + n)) = Int.floor (2 * t) + 2 * (n : ℤ) := by
      have heq : 2 * (t + n) = 2 * t + ((2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [heq, Int.floor_add_intCast]
    have hseg_per : ∀ m : ℤ, segPt (m + 2 * (n : ℤ)) = segPt m := fun m ↦ by
      dsimp [segPt]
      congr 2
      rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
    have hfrac : Int.fract (2 * (t + n)) = Int.fract (2 * t) := by
      rw [show 2 * (t + n) = 2 * t + ((2 * (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast]
    dsimp [toFun]
    rw [hfl, add_right_comm, hseg_per, hseg_per, hfrac]
  refine ⟨⟨toFun, hper, dist_le_of_piecewise_halfInt toFun hloc_le⟩, Polygon.ext fun i ↦ ?_,
    hloc_eq⟩
  have h2i : Int.floor (2 * (i : ℝ)) = 2 * (i.val : ℤ) := by
    have : 2 * (i : ℝ) = ((2 * (i.val : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [this, Int.floor_intCast]
  have hmod : (2 * (i.val : ℤ)) % (2 * (n : ℤ)) = 2 * (i.val : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by omega)
  have hfr : Int.fract (2 * (i : ℝ)) = 0 := by
    have : 2 * (i : ℝ) = ((2 * (i.val : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [this, Int.fract_intCast]
  dsimp [NonExtensibleClosedCurve.toPolygon, toFun]
  rw [hfr, AffineMap.lineMap_apply_zero, h2i]
  dsimp [segPt]
  have hidx_eq :
      (⟨((2 * (i.val : ℤ)) % (2 * n : ℤ)).toNat, by
          have := Int.emod_nonneg (2 * (i.val : ℤ)) (by positivity : (2 * n : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos (2 * (i.val : ℤ)) (by positivity : (0 : ℤ) < 2 * n)
          omega⟩ : Fin (2 * n)) = ⟨2 * i.val, by omega⟩ :=
    Fin.ext (by simp only; rw [hmod]; omega)
  rw [hidx_eq]
  exact hw_even i

end CurveModel

/-! ### Section 2: Regular `n`-Gon, Double Straight Arc, and Convexity Classes -/

section Shapes

/-- Standard isometric affine embedding `(x, y) ↦ (x, y, 0)` from `ℝ²` to `ℝ³`. -/
noncomputable def stdEmbed23 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ v 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        v 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1
      map_add' := fun v w ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  L.toAffineMap

/-- Explicit evaluation of `stdEmbed23`. -/
@[simp, grind =] theorem stdEmbed23_apply (v : EuclideanSpace ℝ (Fin 2)) :
    stdEmbed23 v = v 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by rfl

/-- `stdEmbed23` is an affine isometry. -/
theorem isometry_stdEmbed23 : Isometry stdEmbed23 := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsub : stdEmbed23 x - stdEmbed23 y =
      (x 0 - y 0) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (x 1 - y 1) • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    simp only [stdEmbed23_apply, sub_smul]
    abel
  rw [hsub, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]

/-- Canonical unit-edge regular `n`-gon embedded in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitRegularSpace (n : ℕ) : Polygon (EuclideanSpace ℝ (Fin 3)) n :=
  (Polygon.unitRegular n 0 0).map stdEmbed23

/-- Definitional unfolding of `unitRegularSpace`. -/
theorem unitRegularSpace_def (n : ℕ) :
    unitRegularSpace n = (Polygon.unitRegular n 0 0).map stdEmbed23 := by rfl

/-- Evaluation of `unitRegularSpace` at vertex `i : Fin n`. -/
@[simp] theorem unitRegularSpace_apply (n : ℕ) (i : Fin n) :
    unitRegularSpace n i = stdEmbed23 (Polygon.unitRegular n 0 0 i) := by
  rw [unitRegularSpace_def, Polygon.map_apply]

/-- Every edge of `unitRegularSpace n` (`2 ≤ n`) has length `1`. -/
theorem edgeLength_unitRegularSpace {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (unitRegularSpace n).edgeLength i = 1 := by
  rw [unitRegularSpace_def, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply,
    isometry_stdEmbed23.dist_eq]
  exact Polygon.edgeLength_unitRegular hn 0 0 i

private lemma finRotate_iterate_val_eq {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  have h1 : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h1, Fin.coe_finRotate_pow]

/-- Every pair of distinct vertices of `unitRegularSpace n` (`2 ≤ n`) has distance at least `1`. -/
theorem one_le_dist_unitRegularSpace {n : ℕ} (hn : 2 ≤ n) {p q : Fin n} (hpq : p ≠ q) :
    1 ≤ dist (unitRegularSpace n p) (unitRegularSpace n q) := by
  rw [unitRegularSpace_apply, unitRegularSpace_apply, isometry_stdEmbed23.dist_eq]
  wlog hlt : p < q generalizing p q
  · rw [dist_comm]
    exact this hpq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hpq.symm)
  set k : ℕ := q.val - p.val
  have hk1 : 1 ≤ k := by have := Fin.lt_def.mp hlt; omega
  have hkn : k < n := by have := q.isLt; omega
  have hrot : (finRotate n)^[k] p = q := by
    ext; rw [finRotate_iterate_val_eq]
    have hsum : p.val + k = q.val := by have := Fin.lt_def.mp hlt; omega
    rw [hsum, Nat.mod_eq_of_lt q.isLt]
  rw [← hrot, Polygon.dist_unitRegular_step hn 0 0 k p]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_pi : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]))
  rw [le_div_iff₀ hsin_pi, one_mul]
  have hsin_k_pos : 0 < Real.sin (k * Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (by exact_mod_cast hk1) Real.pi_pos) hn_pos)
      ((div_lt_iff₀ hn_pos).mpr
        (by nlinarith [Real.pi_pos, show (k : ℝ) < n by exact_mod_cast hkn]))
  rw [abs_of_pos hsin_k_pos]
  rcases le_or_gt (2 * k) n with hhalf | hhalf
  · refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos]
    · rw [div_le_div_iff₀ hn_pos two_pos]
      have h2k : (2 * k : ℝ) ≤ n := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast hk1)) hn_pos.le
  · have hsym : Real.sin (k * Real.pi / n) = Real.sin ((n - k : ℕ) * Real.pi / n) := by
      rw [Nat.cast_sub hkn.le, sub_mul, sub_div, mul_div_cancel_left₀ _ hn_pos.ne', Real.sin_pi_sub]
    rw [hsym]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos]
    · rw [div_le_div_iff₀ hn_pos two_pos]
      have h2nk : (2 * (n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n - k) ≤ n)
      nlinarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n - k)))
        hn_pos.le

/-- The double straight arc in `EuclideanSpace ℝ (Fin 2)` with `m` unit steps forward along the
horizontal axis from `0` to `m` and `m` unit steps back to `0`. -/
noncomputable def doubleStraightArc (m : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * m) :=
  ⟨fun i ↦ (if i.val ≤ m then (i.val : ℝ) else ((2 * m - i.val : ℕ) : ℝ)) •
    EuclideanSpace.basisFun (Fin 2) ℝ 0⟩

/-- Definitional unfolding of `doubleStraightArc`. -/
theorem doubleStraightArc_def (m : ℕ) :
    doubleStraightArc m = ⟨fun i ↦ (if i.val ≤ m then (i.val : ℝ)
      else ((2 * m - i.val : ℕ) : ℝ)) • EuclideanSpace.basisFun (Fin 2) ℝ 0⟩ := by rfl

/-- Evaluation of `doubleStraightArc` at vertex `i : Fin (2 * m)`. -/
@[simp, grind =] theorem doubleStraightArc_apply (m : ℕ) (i : Fin (2 * m)) :
    doubleStraightArc m i = (if i.val ≤ m then (i.val : ℝ) else ((2 * m - i.val : ℕ) : ℝ)) •
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by rfl

/-- Every edge of `doubleStraightArc m` (`1 ≤ m`) has length `1`. -/
theorem edgeLength_doubleStraightArc {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (doubleStraightArc m).edgeLength i = 1 := by
  rw [Polygon.edgeLength_def, doubleStraightArc_apply, doubleStraightArc_apply]
  have hn0 : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  rw [dist_eq_norm, ← sub_smul, norm_smul, hn0, mul_one, Real.norm_eq_abs]
  rcases eq_or_lt_of_le (show i.val + 1 ≤ 2 * m from i.isLt) with hlast | hlt
  · have hrot : finRotate (2 * m) i = ⟨0, by omega⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
    rw [hrot]
    have h0 : (if (⟨0, by omega⟩ : Fin (2 * m)).val ≤ m then ((⟨0, by omega⟩ : Fin (2 * m)).val : ℝ)
        else ((2 * m - (⟨0, by omega⟩ : Fin (2 * m)).val : ℕ) : ℝ)) = 0 := by
      simp
    rw [h0]
    by_cases hle : i.val ≤ m
    · have hm1 : m = 1 := by omega
      have hi1 : i.val = 1 := by omega
      simp [hm1, hi1]
    · have hsub : 2 * m - i.val = 1 := by omega
      simp [hle, hsub]
  · have hrot : (finRotate (2 * m) i : ℕ) = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hlt
    rw [hrot]
    rcases lt_or_ge i.val m with hltm | hgem
    · have h1 : i.val ≤ m := hltm.le
      have h2 : i.val + 1 ≤ m := by omega
      simp [h1, h2]
    · have h2 : ¬ i.val + 1 ≤ m := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      split_ifs with hle
      · have hieq : i.val = m := by omega
        have hsub : 2 * m - (m + 1) = m - 1 := by omega
        rw [hieq, hsub, Nat.cast_sub hm]
        push_cast
        rw [show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring, abs_one]
      · have hle1 : i.val ≤ 2 * m := by omega
        have hle2 : i.val + 1 ≤ 2 * m := by omega
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
        push_cast
        rw [show (2 * (m : ℝ) - i.val) - (2 * m - (i.val + 1)) = 1 by ring, abs_one]

/-- The double straight arc embedded in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def doubleStraightArcSpace (m : ℕ) : Polygon (EuclideanSpace ℝ (Fin 3)) (2 * m) :=
  (doubleStraightArc m).map stdEmbed23

/-- Definitional unfolding of `doubleStraightArcSpace`. -/
theorem doubleStraightArcSpace_def (m : ℕ) :
    doubleStraightArcSpace m = (doubleStraightArc m).map stdEmbed23 := by rfl

/-- Evaluation of `doubleStraightArcSpace` at vertex `i : Fin (2 * m)`. -/
@[simp, grind =] theorem doubleStraightArcSpace_apply (m : ℕ) (i : Fin (2 * m)) :
    doubleStraightArcSpace m i = stdEmbed23 (doubleStraightArc m i) := by
  rw [doubleStraightArcSpace_def, Polygon.map_apply]

/-- Every edge of `doubleStraightArcSpace m` (`1 ≤ m`) has length `1`. -/
theorem edgeLength_doubleStraightArcSpace {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (doubleStraightArcSpace m).edgeLength i = 1 := by
  rw [doubleStraightArcSpace_def, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply,
    isometry_stdEmbed23.dist_eq]
  exact edgeLength_doubleStraightArc hm i

/-- Collinear degenerate convex `n`-gon in `EuclideanSpace ℝ (Fin 2)`: all vertices lie on a line
with unit direction `u`, and for some base vertex `a` and split index `L < n`, the cyclic arc from
`a` to `a + L` is nondecreasing along `u` while the remaining arc from `a + L` back to `a` is
nonincreasing along `u`. -/
def IsCollinearConvex {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  ∃ (c u : EuclideanSpace ℝ (Fin 2)) (a : Fin n) (L : ℕ),
    ‖u‖ = 1 ∧ L < n ∧
    (∀ k : Fin n, ∃ t : ℝ, poly k = c + t • u) ∧
    (∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → s₂ ≤ L →
      ⟪poly ((finRotate n)^[s₁] a) - c, u⟫ ≤ ⟪poly ((finRotate n)^[s₂] a) - c, u⟫) ∧
    (∀ s₁ s₂ : ℕ, L ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ n →
      ⟪poly ((finRotate n)^[s₂] a) - c, u⟫ ≤ ⟪poly ((finRotate n)^[s₁] a) - c, u⟫)

/-- Definitional characterization of `IsCollinearConvex`. -/
theorem isCollinearConvex_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsCollinearConvex poly ↔
      ∃ (c u : EuclideanSpace ℝ (Fin 2)) (a : Fin n) (L : ℕ),
        ‖u‖ = 1 ∧ L < n ∧
        (∀ k : Fin n, ∃ t : ℝ, poly k = c + t • u) ∧
        (∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → s₂ ≤ L →
          ⟪poly ((finRotate n)^[s₁] a) - c, u⟫ ≤ ⟪poly ((finRotate n)^[s₂] a) - c, u⟫) ∧
        (∀ s₁ s₂ : ℕ, L ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ n →
          ⟪poly ((finRotate n)^[s₂] a) - c, u⟫ ≤ ⟪poly ((finRotate n)^[s₁] a) - c, u⟫) :=
  Iff.rfl

/-- Planar convex `n`-gon (possibly degenerate collinear) in `EuclideanSpace ℝ (Fin 2)`. -/
def IsPlanarConvexPolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  ((poly.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
      poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation)) ∧
    Function.Injective poly ∧ (interior (poly.hull ℝ)).Nonempty) ∨ IsCollinearConvex poly

/-- Definitional characterization of `IsPlanarConvexPolygon`. -/
theorem isPlanarConvexPolygon_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsPlanarConvexPolygon poly ↔
      ((poly.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
          poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation)) ∧
        Function.Injective poly ∧ (interior (poly.hull ℝ)).Nonempty) ∨ IsCollinearConvex poly :=
  Iff.rfl

/-- Convex `n`-gon (possibly degenerate) in `EuclideanSpace ℝ (Fin 3)`: isometric image of a planar
convex `n`-gon. -/
def IsConvexSpacePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
    Isometry ι ∧ IsPlanarConvexPolygon q ∧ poly = q.map ι

/-- Definitional characterization of `IsConvexSpacePolygon`. -/
theorem isConvexSpacePolygon_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} :
    IsConvexSpacePolygon poly ↔
      ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
        (q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
        Isometry ι ∧ IsPlanarConvexPolygon q ∧ poly = q.map ι :=
  Iff.rfl

/-- Every `Polygon.unitRegular n 0 0` (`3 ≤ n`) satisfies `IsPlanarConvexPolygon`. -/
theorem isPlanarConvexPolygon_unitRegular {n : ℕ} (hn : 3 ≤ n) :
    IsPlanarConvexPolygon (Polygon.unitRegular n 0 0) := by
  have hsc := Polygon.isStrictlyPosConvex_unitRegular hn 0 0
  left
  exact ⟨Or.inl hsc.isWeaklyPosConvex, hsc.injective, ⟨_, hsc.centroid_mem_interior_hull⟩⟩

/-- Every `unitRegularSpace n` (`3 ≤ n`) satisfies `IsConvexSpacePolygon` with all edges of
length `1`. -/
theorem isConvexSpacePolygon_unitRegularSpace {n : ℕ} (hn : 3 ≤ n) :
    IsConvexSpacePolygon (unitRegularSpace n) ∧ IsUnitEdges (unitRegularSpace n) :=
  ⟨⟨stdEmbed23, Polygon.unitRegular n 0 0, isometry_stdEmbed23,
      isPlanarConvexPolygon_unitRegular hn, rfl⟩,
    edgeLength_unitRegularSpace (by omega)⟩

/-- Every `doubleStraightArc m` (`1 ≤ m`) satisfies `IsPlanarConvexPolygon`. -/
theorem isPlanarConvexPolygon_doubleStraightArc {m : ℕ} (hm : 1 ≤ m) :
    IsPlanarConvexPolygon (doubleStraightArc m) := by
  right
  let b0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hb0 : ‖b0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hb0_sq : ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, b0⟫ = 1 := by
    change ⟪b0, b0⟫ = 1
    rw [real_inner_self_eq_norm_sq, hb0, one_pow]
  refine ⟨0, b0, ⟨0, by omega⟩, m, hb0, by omega,
    fun k ↦ ⟨_, by simp only [doubleStraightArc_apply, zero_add]; rfl⟩, ?_, ?_⟩
  · intro s₁ s₂ hs₁₂ hs₂m
    have hval : ∀ s : ℕ, s ≤ m →
        ⟪doubleStraightArc m ((finRotate (2 * m))^[s] ⟨0, by omega⟩) - 0, b0⟫ = (s : ℝ) := by
      intro s hs
      have hidx : ((finRotate (2 * m))^[s] ⟨0, by omega⟩ : ℕ) = s := by
        rw [finRotate_iterate_val_eq]; simp [Nat.mod_eq_of_lt (by omega : s < 2 * m)]
      simp only [sub_zero, doubleStraightArc_apply, hidx, hs, ↓reduceIte, inner_smul_left,
        starRingEnd_apply, star_trivial, hb0_sq, mul_one]
    rw [hval s₁ (hs₁₂.trans hs₂m), hval s₂ hs₂m]
    exact_mod_cast hs₁₂
  · intro s₁ s₂ hm₁ hs₁₂ hs₂n
    have hval : ∀ s : ℕ, m ≤ s → s ≤ 2 * m →
        ⟪doubleStraightArc m ((finRotate (2 * m))^[s] ⟨0, by omega⟩) - 0, b0⟫ =
          (2 * m - s : ℝ) := fun s hs1 hs2 ↦ by
      rcases eq_or_lt_of_le hs2 with rfl | hlt
      · have hidx : ((finRotate (2 * m))^[2 * m] ⟨0, by omega⟩ : ℕ) = 0 := by
          rw [finRotate_iterate_val_eq]; simp
        simp only [sub_zero, doubleStraightArc_apply, hidx, Nat.zero_le, ↓reduceIte, Nat.cast_zero,
          zero_smul, inner_zero_left]
        push_cast; ring
      · have hidx : ((finRotate (2 * m))^[s] ⟨0, by omega⟩ : ℕ) = s := by
          rw [finRotate_iterate_val_eq]; simp [Nat.mod_eq_of_lt hlt]
        rcases eq_or_lt_of_le hs1 with rfl | hgt
        · simp only [sub_zero, doubleStraightArc_apply, hidx, le_rfl, ↓reduceIte, inner_smul_left,
            starRingEnd_apply, star_trivial, hb0_sq, mul_one]
          ring
        · simp only [sub_zero, doubleStraightArc_apply, hidx, not_le.mpr hgt, ↓reduceIte,
            inner_smul_left, starRingEnd_apply, star_trivial, hb0_sq, mul_one, Nat.cast_sub hlt.le]
          push_cast; ring
    rw [hval s₂ (hm₁.trans hs₁₂) hs₂n, hval s₁ hm₁ (hs₁₂.trans hs₂n)]
    linarith [show (s₁ : ℝ) ≤ s₂ from by exact_mod_cast hs₁₂]

/-- Every `doubleStraightArcSpace m` (`1 ≤ m`) satisfies `IsConvexSpacePolygon` with all edges of
length `1`. -/
theorem isConvexSpacePolygon_doubleStraightArcSpace {m : ℕ} (hm : 1 ≤ m) :
    IsConvexSpacePolygon (doubleStraightArcSpace m) ∧ IsUnitEdges (doubleStraightArcSpace m) :=
  ⟨⟨stdEmbed23, doubleStraightArc m, isometry_stdEmbed23,
      isPlanarConvexPolygon_doubleStraightArc hm, rfl⟩,
    edgeLength_doubleStraightArcSpace hm⟩

/-- A polygon `poly : Polygon (EuclideanSpace ℝ (Fin d)) n` is congruent to the regular
unit-edge `n`-gon. -/
def IsCongruentToRegular {d n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin d)) n) : Prop :=
  ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
    Isometry τ ∧ poly = (Polygon.unitRegular n 0 0).map τ

/-- Definitional characterization of `IsCongruentToRegular`. -/
@[grind =] theorem isCongruentToRegular_iff {d n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) n} :
    IsCongruentToRegular poly ↔
      ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        Isometry τ ∧ poly = (Polygon.unitRegular n 0 0).map τ := Iff.rfl

/-- `unitRegularSpace n` is congruent to the regular `n`-gon. -/
theorem isCongruentToRegular_unitRegularSpace (n : ℕ) :
    IsCongruentToRegular (unitRegularSpace n) :=
  ⟨stdEmbed23, isometry_stdEmbed23, rfl⟩

/-- A polygon `poly : Polygon (EuclideanSpace ℝ (Fin d)) (2 * m)` is congruent to the double
straight arc (up to Euclidean isometry and cyclic shift of vertex indices). -/
def IsCongruentToDoubleArc {d m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin d)) (2 * m)) : Prop :=
  ∃ (τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (s : ℕ),
    Isometry τ ∧ (Polygon.rotate^[s] poly) = (doubleStraightArc m).map τ

/-- Definitional characterization of `IsCongruentToDoubleArc`. -/
@[grind =] theorem isCongruentToDoubleArc_iff {d m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin d)) (2 * m)} :
    IsCongruentToDoubleArc poly ↔
      ∃ (τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (s : ℕ),
        Isometry τ ∧ (Polygon.rotate^[s] poly) = (doubleStraightArc m).map τ :=
  Iff.rfl

/-- `doubleStraightArcSpace m` is congruent to `doubleStraightArc m`. -/
theorem isCongruentToDoubleArc_doubleStraightArcSpace (m : ℕ) :
    IsCongruentToDoubleArc (doubleStraightArcSpace m) :=
  ⟨stdEmbed23, 0, isometry_stdEmbed23, rfl⟩

/-- `doubleStraightArc m` is congruent to itself. -/
theorem isCongruentToDoubleArc_doubleStraightArc (m : ℕ) :
    IsCongruentToDoubleArc (doubleStraightArc m) :=
  ⟨AffineMap.id ℝ _, 0, isometry_id, Polygon.ext fun i ↦ by simp⟩

end Shapes

end Papers.arxiv_2306_10488
