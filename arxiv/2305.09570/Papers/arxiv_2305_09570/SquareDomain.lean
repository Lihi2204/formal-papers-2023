module

/- Source paper attribution (adapted work):
   Adapted from: Talat Nazir and Sergei Silvestrov, "Common end points of multivalued mappings
   in ordered metric spaces", arXiv:2305.09570 (v1), https://arxiv.org/abs/2305.09570v1.
   Copyright (c) 2023 Talat Nazir and Sergei Silvestrov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_09570.WeakContraction

/-!
# Planar Square Domain and Multivalued Correspondences for the Section 2 Example

This module formalizes the planar domain $X = [0, 1/4] \times [0, 1/4] \subset \mathbb{R}^2$ and
the multivalued correspondences $S, T : X \to \mathcal{P}(X)$ from `\label{ExampleNazSe:2.}` of
`main.tex` (`arXiv:2305.09570v1`, Section 2, lines 619–681) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Planar square carrier** (`unitQuarterSquareSet`, `isClosed_unitQuarterSquareSet`,
   `UnitQuarterSquare`, `squareOrigin`, `squareTopRight`): the closed square $[0, 1/4]^2 \subset
   \mathbb{R}^2$ equipped with the Euclidean metric, completeness, coordinatewise partial order,
   `Metric.IsOrderedLDownMetricSpace`, `Metric.IsOrderedLUpMetricSpace`, `Nontrivial`, and diameter
   bound $\sqrt{2}/4 < 1/2$ (`UnitQuarterSquare.dist_le_sqrt_two_div_four`,
   `UnitQuarterSquare.nndist_lt_half`).
2. **Line-segment and rectangle correspondences** (`squareExampleS`, `squareExampleT`):
   $S(x_1, x_2) = [(0, 0), (x_1/4, x_2/4)]$ and $T(x_1, x_2) = [0, x_1/4] \times [0, x_2/4]$,
   non-degeneracy (`squareExampleS_ne_squareExampleT`), bounded-nonempty values
   (`isBoundedNonemptyValued_squareExampleS`, `isBoundedNonemptyValued_squareExampleT`), partial
   domination (`isPartiallyDominated_squareExampleS`, `isPartiallyDominated_squareExampleT`),
   point-to-image supremum distances (`subsetSupDist_singleton_squareExampleS`,
   `subsetSupDist_singleton_squareExampleT`), and contractive gauge bounds
   (`coe_genContractionMax_squareExample_le`, `genContractionMax_squareExample_lt_half`,
   `subsetSupDist_squareExample_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09570

open scoped NNReal Papers.arxiv_2305_09570

/-! ### Planar Square Carrier $X = [0, 1/4] \times [0, 1/4]$ -/

private lemma euclideanFin2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma sqrt_two_div_four_lt_half : Real.sqrt 2 / 4 < (1 / 2 : ℝ) := by
  have hsq : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

/-- The closed square subset $[0, 1/4] \times [0, 1/4]$ in the Euclidean plane $\mathbb{R}^2$. -/
def unitQuarterSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ p 1 ∈ Set.Icc (0 : ℝ) (1 / 4)}

/-- Definitional unfolding of `unitQuarterSquareSet`. -/
lemma unitQuarterSquareSet_def :
    unitQuarterSquareSet =
      {p | p 0 ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ p 1 ∈ Set.Icc (0 : ℝ) (1 / 4)} := by rfl

@[simp, grind =]
lemma mem_unitQuarterSquareSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitQuarterSquareSet ↔
      p 0 ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ p 1 ∈ Set.Icc (0 : ℝ) (1 / 4) := Iff.rfl

/-- The subset `unitQuarterSquareSet` is closed in $\mathbb{R}^2$. -/
theorem isClosed_unitQuarterSquareSet : IsClosed unitQuarterSquareSet := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

/-- The closed square $X = [0, 1/4] \times [0, 1/4] \subset \mathbb{R}^2$ as a subtype of the
Euclidean plane. -/
@[expose]
def UnitQuarterSquare : Type :=
  {p : EuclideanSpace ℝ (Fin 2) //
    p 0 ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ p 1 ∈ Set.Icc (0 : ℝ) (1 / 4)}

namespace UnitQuarterSquare

/-- Coercion of a point of `UnitQuarterSquare` to `EuclideanSpace ℝ (Fin 2)`. -/
instance instCoeOutEuclideanSpace : CoeOut UnitQuarterSquare (EuclideanSpace ℝ (Fin 2)) where
  coe := Subtype.val

@[simp, norm_cast]
lemma coe_mk (p : EuclideanSpace ℝ (Fin 2))
    (hp : p 0 ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ p 1 ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    ((⟨p, hp⟩ : UnitQuarterSquare) : EuclideanSpace ℝ (Fin 2)) = p := rfl

/-- Extensionality for `UnitQuarterSquare` via the ambient Euclidean vector. -/
@[ext]
theorem ext {x y : UnitQuarterSquare}
    (h : (x : EuclideanSpace ℝ (Fin 2)) = (y : EuclideanSpace ℝ (Fin 2))) : x = y :=
  Subtype.ext h

/-- Coordinatewise extensionality for `UnitQuarterSquare`. -/
theorem ext_coord {x y : UnitQuarterSquare}
    (h0 : (x : EuclideanSpace ℝ (Fin 2)) 0 = (y : EuclideanSpace ℝ (Fin 2)) 0)
    (h1 : (x : EuclideanSpace ℝ (Fin 2)) 1 = (y : EuclideanSpace ℝ (Fin 2)) 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- First-coordinate interval membership $x_0 \in [0, 1/4]$ for
$x \in \mathrm{UnitQuarterSquare}$. -/
theorem coord_zero_mem (x : UnitQuarterSquare) :
    (x : EuclideanSpace ℝ (Fin 2)) 0 ∈ Set.Icc (0 : ℝ) (1 / 4) := x.2.1

/-- Second-coordinate interval membership $x_1 \in [0, 1/4]$ for
$x \in \mathrm{UnitQuarterSquare}$. -/
theorem coord_one_mem (x : UnitQuarterSquare) :
    (x : EuclideanSpace ℝ (Fin 2)) 1 ∈ Set.Icc (0 : ℝ) (1 / 4) := x.2.2

/-- Every coordinate of $x \in \mathrm{UnitQuarterSquare}$ is nonnegative. -/
theorem coord_nonneg (x : UnitQuarterSquare) (i : Fin 2) :
    0 ≤ (x : EuclideanSpace ℝ (Fin 2)) i := by
  fin_cases i
  · exact x.2.1.1
  · exact x.2.2.1

/-- Every coordinate of $x \in \mathrm{UnitQuarterSquare}$ is at most $1/4$. -/
theorem coord_le_quarter (x : UnitQuarterSquare) (i : Fin 2) :
    (x : EuclideanSpace ℝ (Fin 2)) i ≤ 1 / 4 := by
  fin_cases i
  · exact x.2.1.2
  · exact x.2.2.2

/-- Euclidean subspace metric on `UnitQuarterSquare`. -/
noncomputable instance instMetricSpace : MetricSpace UnitQuarterSquare := Subtype.metricSpace

@[simp]
lemma dist_coe (x y : UnitQuarterSquare) :
    dist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) = dist x y := rfl

@[simp]
lemma nndist_coe (x y : UnitQuarterSquare) :
    nndist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) = nndist x y := rfl

/-- `UnitQuarterSquare` is a complete metric space as a closed subset of $\mathbb{R}^2$. -/
instance instCompleteSpace : CompleteSpace UnitQuarterSquare :=
  isClosed_unitQuarterSquareSet.completeSpace_coe

/-- The order dual `UnitQuarterSquareᵒᵈ` inherits metric completeness. -/
instance instCompleteSpaceOrderDual : CompleteSpace UnitQuarterSquareᵒᵈ :=
  instCompleteSpace

/-- Coordinatewise partial order on `UnitQuarterSquare` inherited from $\mathbb{R}^2$. -/
instance instPartialOrder : PartialOrder UnitQuarterSquare := Subtype.partialOrder _

@[simp, grind =]
lemma coe_le_coe {x y : UnitQuarterSquare} :
    (x : EuclideanSpace ℝ (Fin 2)) ≤ (y : EuclideanSpace ℝ (Fin 2)) ↔ x ≤ y := Iff.rfl

/-- Coordinatewise characterization of $x \le y$ on `UnitQuarterSquare`. -/
theorem le_iff_coord {x y : UnitQuarterSquare} :
    x ≤ y ↔
      (x : EuclideanSpace ℝ (Fin 2)) 0 ≤ (y : EuclideanSpace ℝ (Fin 2)) 0 ∧
        (x : EuclideanSpace ℝ (Fin 2)) 1 ≤ (y : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [← coe_le_coe]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i; exacts [h.1, h.2]⟩

end UnitQuarterSquare

/-- The origin $(0, 0)$ in `UnitQuarterSquare`. -/
noncomputable def squareOrigin : UnitQuarterSquare :=
  ⟨0, ⟨by simp [PiLp.zero_apply], by simp [PiLp.zero_apply]⟩⟩

/-- Definitional unfolding of `squareOrigin`. -/
lemma squareOrigin_def :
    squareOrigin = ⟨0, ⟨by simp [PiLp.zero_apply], by simp [PiLp.zero_apply]⟩⟩ := by rfl

@[simp, grind =]
lemma coe_squareOrigin : (squareOrigin : EuclideanSpace ℝ (Fin 2)) = 0 := by rfl

/-- The origin $(0, 0)$ is the least element of `UnitQuarterSquare`. -/
theorem squareOrigin_le (x : UnitQuarterSquare) : squareOrigin ≤ x := by
  rw [UnitQuarterSquare.le_iff_coord]
  simp only [coe_squareOrigin, PiLp.zero_apply]
  exact ⟨x.coord_nonneg 0, x.coord_nonneg 1⟩

/-- The upper-right corner $(1/4, 1/4)$ in `UnitQuarterSquare`. -/
noncomputable def squareTopRight : UnitQuarterSquare :=
  ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], ⟨by simp, by simp⟩⟩

/-- Definitional unfolding of `squareTopRight`. -/
lemma squareTopRight_def :
    squareTopRight = ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], ⟨by simp, by simp⟩⟩ := by rfl

@[simp, grind =]
lemma coe_squareTopRight :
    (squareTopRight : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1 / 4, 1 / 4] := by rfl

namespace UnitQuarterSquare

/-- `UnitQuarterSquare` contains at least two distinct points (`squareOrigin` and
`squareTopRight`). -/
instance instNontrivial : Nontrivial UnitQuarterSquare where
  exists_pair_ne := by
    refine ⟨squareOrigin, squareTopRight, fun h ↦ ?_⟩
    have h0 : (squareOrigin : EuclideanSpace ℝ (Fin 2)) 0 =
        (squareTopRight : EuclideanSpace ℝ (Fin 2)) 0 := by rw [h]
    simp only [coe_squareOrigin, coe_squareTopRight, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- `UnitQuarterSquare` is an ordered $L_\downarrow$ metric space under the coordinatewise order. -/
instance instIsOrderedLDownMetricSpace : Metric.IsOrderedLDownMetricSpace UnitQuarterSquare where
  nonempty := ⟨squareOrigin⟩
  le_of_tendsto_antitone {u} {x} hanti hu n := by
    have hu' : Filter.Tendsto (fun k ↦ (u k : EuclideanSpace ℝ (Fin 2)))
        Filter.atTop (nhds (x : EuclideanSpace ℝ (Fin 2))) := by
      rw [Metric.tendsto_nhds] at hu ⊢
      exact hu
    have hanti' : Antitone fun k ↦ (u k : EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ h ↦ UnitQuarterSquare.coe_le_coe.mpr (hanti h)
    exact UnitQuarterSquare.coe_le_coe.mp
      (Metric.IsOrderedLDownMetricSpace.le_of_tendsto_antitone hanti' hu' n)

/-- `UnitQuarterSquare` is an ordered $L_\uparrow$ metric space under the coordinatewise order. -/
instance instIsOrderedLUpMetricSpace : Metric.IsOrderedLUpMetricSpace UnitQuarterSquare where
  nonempty := ⟨squareOrigin⟩
  le_of_tendsto_monotone {u} {x} hmono hu n := by
    have hu' : Filter.Tendsto (fun k ↦ (u k : EuclideanSpace ℝ (Fin 2)))
        Filter.atTop (nhds (x : EuclideanSpace ℝ (Fin 2))) := by
      rw [Metric.tendsto_nhds] at hu ⊢
      exact hu
    have hmono' : Monotone fun k ↦ (u k : EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ h ↦ UnitQuarterSquare.coe_le_coe.mpr (hmono h)
    exact UnitQuarterSquare.coe_le_coe.mp
      (Metric.IsOrderedLUpMetricSpace.le_of_tendsto_monotone hmono' hu' n)

/-- Diameter bound on `UnitQuarterSquare`: every pair of points satisfies
$d(x, y) \le \sqrt{2}/4$. -/
theorem dist_le_sqrt_two_div_four (x y : UnitQuarterSquare) :
    dist x y ≤ Real.sqrt 2 / 4 := by
  have hpos : 0 ≤ Real.sqrt 2 / 4 := by positivity
  rw [← sq_le_sq₀ dist_nonneg hpos, ← dist_coe, euclideanFin2_dist_sq]
  have hx0 := x.coord_zero_mem
  have hx1 := x.coord_one_mem
  have hy0 := y.coord_zero_mem
  have hy1 := y.coord_one_mem
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : ((x : EuclideanSpace ℝ (Fin 2)) 0 - (y : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≤ 1 / 16 := by
    nlinarith [hx0.1, hx0.2, hy0.1, hy0.2]
  have h1 : ((x : EuclideanSpace ℝ (Fin 2)) 1 - (y : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤ 1 / 16 := by
    nlinarith [hx1.1, hx1.2, hy1.1, hy1.2]
  have hrhs : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by
    ring_nf
    linarith
  linarith

/-- Strict real distance bound $(d(x, y) : \mathbb{R}) < 1/2$ for all
$x, y \in \mathrm{UnitQuarterSquare}$. -/
theorem coe_nndist_lt_half (x y : UnitQuarterSquare) :
    (nndist x y : ℝ) < 1 / 2 :=
  (coe_nndist x y).trans_le (dist_le_sqrt_two_div_four x y) |>.trans_lt sqrt_two_div_four_lt_half

/-- Strict $\mathbb{R}_{\ge 0}$ distance bound $d(x, y) < 1/2$ for all
$x, y \in \mathrm{UnitQuarterSquare}$. -/
theorem nndist_lt_half (x y : UnitQuarterSquare) :
    nndist x y < (1 / 2 : ℝ≥0) := by
  rw [← NNReal.coe_lt_coe]
  exact (coe_nndist_lt_half x y).trans_eq (by norm_num)

/-- Every subset of `UnitQuarterSquare` is metrically bounded. -/
theorem isBounded_subset (s : Set UnitQuarterSquare) : Bornology.IsBounded s :=
  Metric.isBounded_iff.mpr ⟨Real.sqrt 2 / 4, fun x _ y _ ↦ dist_le_sqrt_two_div_four x y⟩

end UnitQuarterSquare

/-! ### Multivalued Mappings $S$ and $T$ on `UnitQuarterSquare` -/

/-- The line-segment multivalued mapping
$S(x_1, x_2) = [(0, 0), (x_1 / 4, x_2 / 4)]$ on `UnitQuarterSquare`. -/
noncomputable def squareExampleS (x : UnitQuarterSquare) : Set UnitQuarterSquare :=
  {y : UnitQuarterSquare | (y : EuclideanSpace ℝ (Fin 2)) ∈
    segment ℝ 0 ((1 / 4 : ℝ) • (x : EuclideanSpace ℝ (Fin 2)))}

/-- Definitional unfolding of `squareExampleS`. -/
lemma squareExampleS_def (x : UnitQuarterSquare) :
    squareExampleS x =
      {y : UnitQuarterSquare | (y : EuclideanSpace ℝ (Fin 2)) ∈
        segment ℝ 0 ((1 / 4 : ℝ) • (x : EuclideanSpace ℝ (Fin 2)))} := by rfl

@[simp, grind =]
lemma mem_squareExampleS_iff {x y : UnitQuarterSquare} :
    y ∈ squareExampleS x ↔
      (y : EuclideanSpace ℝ (Fin 2)) ∈
        segment ℝ 0 ((1 / 4 : ℝ) • (x : EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- The axis-aligned rectangle multivalued mapping
$T(x_1, x_2) = [0, x_1 / 4] \times [0, x_2 / 4]$ on `UnitQuarterSquare`. -/
def squareExampleT (x : UnitQuarterSquare) : Set UnitQuarterSquare :=
  {y : UnitQuarterSquare | (y : EuclideanSpace ℝ (Fin 2)) 0 ∈
      Set.Icc 0 ((x : EuclideanSpace ℝ (Fin 2)) 0 / 4) ∧
    (y : EuclideanSpace ℝ (Fin 2)) 1 ∈
      Set.Icc 0 ((x : EuclideanSpace ℝ (Fin 2)) 1 / 4)}

/-- Definitional unfolding of `squareExampleT`. -/
lemma squareExampleT_def (x : UnitQuarterSquare) :
    squareExampleT x =
      {y : UnitQuarterSquare | (y : EuclideanSpace ℝ (Fin 2)) 0 ∈
          Set.Icc 0 ((x : EuclideanSpace ℝ (Fin 2)) 0 / 4) ∧
        (y : EuclideanSpace ℝ (Fin 2)) 1 ∈
          Set.Icc 0 ((x : EuclideanSpace ℝ (Fin 2)) 1 / 4)} := by rfl

@[simp, grind =]
lemma mem_squareExampleT_iff {x y : UnitQuarterSquare} :
    y ∈ squareExampleT x ↔
      (y : EuclideanSpace ℝ (Fin 2)) 0 ∈
          Set.Icc 0 ((x : EuclideanSpace ℝ (Fin 2)) 0 / 4) ∧
        (y : EuclideanSpace ℝ (Fin 2)) 1 ∈
          Set.Icc 0 ((x : EuclideanSpace ℝ (Fin 2)) 1 / 4) := Iff.rfl

/-- The origin $(0, 0)$ belongs to $S(x)$ for every $x \in \mathrm{UnitQuarterSquare}$. -/
theorem squareOrigin_mem_squareExampleS (x : UnitQuarterSquare) :
    squareOrigin ∈ squareExampleS x :=
  left_mem_segment ℝ 0 _

/-- The origin $(0, 0)$ belongs to $T(x)$ for every $x \in \mathrm{UnitQuarterSquare}$. -/
theorem squareOrigin_mem_squareExampleT (x : UnitQuarterSquare) :
    squareOrigin ∈ squareExampleT x := by
  rw [mem_squareExampleT_iff]
  simp only [coe_squareOrigin, PiLp.zero_apply, Set.mem_Icc, le_refl, true_and]
  exact ⟨by linarith [x.coord_nonneg 0], by linarith [x.coord_nonneg 1]⟩

/-- Every segment value $S(x)$ is contained in the rectangle value $T(x)$. -/
theorem squareExampleS_subset_squareExampleT (x : UnitQuarterSquare) :
    squareExampleS x ⊆ squareExampleT x := by
  rintro y ⟨a, b, ha, hb, hab, hy⟩
  have hb1 : b ≤ 1 := by linarith
  have hcoord : ∀ i : Fin 2,
      (y : EuclideanSpace ℝ (Fin 2)) i = b * ((x : EuclideanSpace ℝ (Fin 2)) i / 4) := by
    intro i
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hy.symm
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi
    linarith
  rw [mem_squareExampleT_iff, hcoord 0, hcoord 1]
  have hx0 := x.coord_nonneg 0
  have hx1 := x.coord_nonneg 1
  exact ⟨⟨by positivity, mul_le_of_le_one_left (by positivity) hb1⟩,
    ⟨by positivity, mul_le_of_le_one_left (by positivity) hb1⟩⟩

/-- Monotonicity of $T$: if $x \le y$ in `UnitQuarterSquare`, then $T(x) \subseteq T(y)$. -/
theorem squareExampleT_mono {x y : UnitQuarterSquare} (hxy : x ≤ y) :
    squareExampleT x ⊆ squareExampleT y := by
  obtain ⟨h0, h1⟩ := UnitQuarterSquare.le_iff_coord.mp hxy
  rintro z ⟨hz0, hz1⟩
  exact ⟨⟨hz0.1, hz0.2.trans (by linarith)⟩, ⟨hz1.1, hz1.2.trans (by linarith)⟩⟩

/-- Non-degeneracy of the pair $(S, T)$: the segment correspondence `squareExampleS` and the
rectangle correspondence `squareExampleT` are distinct mappings on `UnitQuarterSquare`. -/
theorem squareExampleS_ne_squareExampleT : squareExampleS ≠ squareExampleT := by
  intro hST
  let q : UnitQuarterSquare := ⟨WithLp.toLp 2 ![1 / 16, 0], ⟨by simp; norm_num, by simp⟩⟩
  have hqT : q ∈ squareExampleT squareTopRight := by
    rw [mem_squareExampleT_iff]
    simp only [q, coe_squareTopRight]
    norm_num
  have hqS : q ∈ squareExampleS squareTopRight := hST ▸ hqT
  obtain ⟨a, b, _, _, _, hseg⟩ := hqS
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hseg
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hseg
  simp only [q, coe_squareTopRight, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
  linarith

/-- `squareExampleS` takes nonempty bounded values on `UnitQuarterSquare`. -/
theorem isBoundedNonemptyValued_squareExampleS :
    Metric.IsBoundedNonemptyValued squareExampleS :=
  Metric.isBoundedNonemptyValued_iff.mpr fun x ↦
    Metric.isBoundedNonempty_iff.mpr
      ⟨⟨squareOrigin, squareOrigin_mem_squareExampleS x⟩,
        UnitQuarterSquare.isBounded_subset _⟩

/-- `squareExampleT` takes nonempty bounded values on `UnitQuarterSquare`. -/
theorem isBoundedNonemptyValued_squareExampleT :
    Metric.IsBoundedNonemptyValued squareExampleT :=
  Metric.isBoundedNonemptyValued_iff.mpr fun x ↦
    Metric.isBoundedNonempty_iff.mpr
      ⟨⟨squareOrigin, squareOrigin_mem_squareExampleT x⟩,
        UnitQuarterSquare.isBounded_subset _⟩

/-- `squareExampleS` is partially dominated on `UnitQuarterSquare`. -/
theorem isPartiallyDominated_squareExampleS :
    IsPartiallyDominated squareExampleS :=
  isPartiallyDominated_iff.mpr fun x ↦
    ⟨squareOrigin, squareOrigin_mem_squareExampleS x, squareOrigin_le x⟩

/-- `squareExampleT` is partially dominated on `UnitQuarterSquare`. -/
theorem isPartiallyDominated_squareExampleT :
    IsPartiallyDominated squareExampleT :=
  isPartiallyDominated_iff.mpr fun x ↦
    ⟨squareOrigin, squareOrigin_mem_squareExampleT x, squareOrigin_le x⟩

private lemma le_of_mem_squareExampleT {x y : UnitQuarterSquare} (hy : y ∈ squareExampleT x) :
    y ≤ x := by
  obtain ⟨hy0, hy1⟩ := mem_squareExampleT_iff.mp hy
  rw [UnitQuarterSquare.le_iff_coord]
  exact ⟨by linarith [x.coord_nonneg 0, hy0.2], by linarith [x.coord_nonneg 1, hy1.2]⟩

private lemma dist_le_dist_squareOrigin_of_le {x y : UnitQuarterSquare} (hyx : y ≤ x) :
    dist x y ≤ dist x squareOrigin := by
  obtain ⟨h0, h1⟩ := UnitQuarterSquare.le_iff_coord.mp hyx
  have hy0 := y.coord_nonneg 0
  have hy1 := y.coord_nonneg 1
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ← UnitQuarterSquare.dist_coe,
    ← UnitQuarterSquare.dist_coe, euclideanFin2_dist_sq, euclideanFin2_dist_sq]
  simp only [coe_squareOrigin, PiLp.zero_apply, sub_zero]
  nlinarith

private lemma dist_le_quarter_dist_squareOrigin_of_mem_squareExampleT
    {z u v : UnitQuarterSquare} (hu : u ∈ squareExampleT z) (hv : v ∈ squareExampleT z) :
    dist u v ≤ (1 / 4 : ℝ) * dist z squareOrigin := by
  obtain ⟨hu0, hu1⟩ := mem_squareExampleT_iff.mp hu
  obtain ⟨hv0, hv1⟩ := mem_squareExampleT_iff.mp hv
  have hrhs : 0 ≤ (1 / 4 : ℝ) * dist z squareOrigin := by positivity
  rw [← sq_le_sq₀ dist_nonneg hrhs, mul_pow, ← UnitQuarterSquare.dist_coe,
    ← UnitQuarterSquare.dist_coe, euclideanFin2_dist_sq, euclideanFin2_dist_sq]
  simp only [coe_squareOrigin, PiLp.zero_apply, sub_zero]
  have h0 : ((u : EuclideanSpace ℝ (Fin 2)) 0 - (v : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≤
      ((z : EuclideanSpace ℝ (Fin 2)) 0 / 4) ^ 2 := by
    nlinarith [hu0.1, hu0.2, hv0.1, hv0.2]
  have h1 : ((u : EuclideanSpace ℝ (Fin 2)) 1 - (v : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤
      ((z : EuclideanSpace ℝ (Fin 2)) 1 / 4) ^ 2 := by
    nlinarith [hu1.1, hu1.2, hv1.1, hv1.2]
  linarith

/-- Exact singleton-to-image supremum distance $\delta(\{x\}, Sx) = d(x, (0, 0))$ on
`UnitQuarterSquare`. -/
@[simp]
theorem subsetSupDist_singleton_squareExampleS (x : UnitQuarterSquare) :
    Metric.subsetSupDist {x} (squareExampleS x) = dist x squareOrigin := by
  have hS := (isBoundedNonemptyValued_squareExampleS.isBoundedNonempty x).isBounded
  refine le_antisymm ?_
    (Metric.dist_le_subsetSupDist_of_mem Bornology.isBounded_singleton hS
      (Set.mem_singleton x) (squareOrigin_mem_squareExampleS x))
  refine (Metric.subsetSupDist_le_iff Bornology.isBounded_singleton hS dist_nonneg).mpr ?_
  intro a ha y hy
  rw [Set.mem_singleton_iff.mp ha]
  exact dist_le_dist_squareOrigin_of_le
    (le_of_mem_squareExampleT (squareExampleS_subset_squareExampleT x hy))

/-- Exact singleton-to-image supremum distance $\delta(\{y\}, Ty) = d(y, (0, 0))$ on
`UnitQuarterSquare`. -/
@[simp]
theorem subsetSupDist_singleton_squareExampleT (y : UnitQuarterSquare) :
    Metric.subsetSupDist {y} (squareExampleT y) = dist y squareOrigin := by
  have hT := (isBoundedNonemptyValued_squareExampleT.isBoundedNonempty y).isBounded
  refine le_antisymm ?_
    (Metric.dist_le_subsetSupDist_of_mem Bornology.isBounded_singleton hT
      (Set.mem_singleton y) (squareOrigin_mem_squareExampleT y))
  refine (Metric.subsetSupDist_le_iff Bornology.isBounded_singleton hT dist_nonneg).mpr ?_
  intro a ha z hz
  rw [Set.mem_singleton_iff.mp ha]
  exact dist_le_dist_squareOrigin_of_le (le_of_mem_squareExampleT hz)

/-- Upper bound $M(x, y) \le \sqrt{2}/4$ for the four-term contractive gauge of
$(S, T)$ on `UnitQuarterSquare`. -/
theorem coe_genContractionMax_squareExample_le (x y : UnitQuarterSquare) :
    (genContractionMax squareExampleS squareExampleT x y : ℝ) ≤ Real.sqrt 2 / 4 := by
  rw [coe_genContractionMax]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact UnitQuarterSquare.dist_le_sqrt_two_div_four x y
  · rw [subsetSupDist_singleton_squareExampleS]
    exact UnitQuarterSquare.dist_le_sqrt_two_div_four x squareOrigin
  · rw [subsetSupDist_singleton_squareExampleT]
    exact UnitQuarterSquare.dist_le_sqrt_two_div_four y squareOrigin
  · have h1 : Metric.subsetInfDist {x} (squareExampleT y) ≤ Real.sqrt 2 / 4 :=
      (Metric.subsetInfDist_le_dist_of_mem (Set.mem_singleton x)
        (squareOrigin_mem_squareExampleT y)).trans
        (UnitQuarterSquare.dist_le_sqrt_two_div_four x squareOrigin)
    have h2 : Metric.subsetInfDist {y} (squareExampleS x) ≤ Real.sqrt 2 / 4 :=
      (Metric.subsetInfDist_le_dist_of_mem (Set.mem_singleton y)
        (squareOrigin_mem_squareExampleS x)).trans
        (UnitQuarterSquare.dist_le_sqrt_two_div_four y squareOrigin)
    linarith

/-- Strict upper bound $M(x, y) < 1/2$ in $\mathbb{R}_{\ge 0}$ for all
$x, y \in \mathrm{UnitQuarterSquare}$. -/
theorem genContractionMax_squareExample_lt_half (x y : UnitQuarterSquare) :
    genContractionMax squareExampleS squareExampleT x y < (1 / 2 : ℝ≥0) := by
  rw [← NNReal.coe_lt_coe]
  exact (coe_genContractionMax_squareExample_le x y).trans_lt
    (sqrt_two_div_four_lt_half.trans_eq (by norm_num))

/-- Comparable-pair supremum set-distance bound
$\delta(Sx, Ty) \le \frac{1}{4} M(x, y)$ on `UnitQuarterSquare`. -/
theorem subsetSupDist_squareExample_le {x y : UnitQuarterSquare}
    (hxy : IsComparablePair x y) :
    Metric.subsetSupDist (squareExampleS x) (squareExampleT y) ≤
      (1 / 4 : ℝ) * (genContractionMax squareExampleS squareExampleT x y : ℝ) := by
  have hr : 0 ≤ (1 / 4 : ℝ) * (genContractionMax squareExampleS squareExampleT x y : ℝ) := by
    positivity
  refine (Metric.subsetSupDist_le_iff
    (isBoundedNonemptyValued_squareExampleS.isBoundedNonempty x).isBounded
    (isBoundedNonemptyValued_squareExampleT.isBoundedNonempty y).isBounded hr).mpr ?_
  intro u hu v hv
  rcases isComparablePair_iff.mp hxy with hle | hge
  · have huT : u ∈ squareExampleT y :=
      squareExampleT_mono hle (squareExampleS_subset_squareExampleT x hu)
    have hd := dist_le_quarter_dist_squareOrigin_of_mem_squareExampleT huT hv
    have hM : dist y squareOrigin ≤
        (genContractionMax squareExampleS squareExampleT x y : ℝ) := by
      have hle' := NNReal.coe_le_coe.mpr
        (subsetSupDist_right_le_genContractionMax squareExampleS squareExampleT x y)
      simpa only [NNReal.coe_mk, subsetSupDist_singleton_squareExampleT] using hle'
    linarith
  · have huT : u ∈ squareExampleT x := squareExampleS_subset_squareExampleT x hu
    have hvT : v ∈ squareExampleT x := squareExampleT_mono hge hv
    have hd := dist_le_quarter_dist_squareOrigin_of_mem_squareExampleT huT hvT
    have hM : dist x squareOrigin ≤
        (genContractionMax squareExampleS squareExampleT x y : ℝ) := by
      have hle' := NNReal.coe_le_coe.mpr
        (subsetSupDist_left_le_genContractionMax squareExampleS squareExampleT x y)
      simpa only [NNReal.coe_mk, subsetSupDist_singleton_squareExampleS] using hle'
    linarith

end Papers.arxiv_2305_09570
