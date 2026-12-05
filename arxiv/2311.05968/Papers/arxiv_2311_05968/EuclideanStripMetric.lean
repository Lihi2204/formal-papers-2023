module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Orientation
public import Papers.arxiv_2311_05968.CircleOrder

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Polygon.Basic

/-!
# Parallel-Strip Metric on Convex Polygons in $\mathbb{R}^2$

Formalizes the minimal parallel-strip construction, directional cross-ratio pseudometric $d_\theta$,
and weighted parallel-strip metric $d$ on a strictly positively convex planar polygon from
Section 4.2 of Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas,
*Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

For a strictly positively convex planar polygon $P = \mathrm{int}(\mathrm{conv}(V))
\subset \mathbb{C} \cong \mathbb{R}^2$:
- Each unit direction $\theta \in \mathbb{S}^1$ defines the unique minimal parallel strip
  containing $P$, bounded by lines perpendicular to $i\theta$ at coordinates
  `stripMin poly hpoly θ` ($\eta_\theta$) and `stripMax poly hpoly θ` ($\xi_\theta$).
- The directional cross-ratio pseudometric `stripPseudoDist` ($d_\theta$) matches the Euclidean
  cross-ratio formula on the perpendicular line $\ell = \mathbb{R} \cdot i\theta$, satisfies the
  triangle inequality and additivity along segments, and is jointly continuous.
- Summing `W.weight k * stripPseudoDist (W.dir k)` over a dense sequence of directions containing
  all side directions of $P$ (`StripWeightedDirections`, proved nonempty) yields a metric space
  `StripPolyPoint` homeomorphic to $P$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Minimal Parallel Strips and Orthogonal Projections -/

section StripGeometry

variable {n : ℕ}

private lemma fin_univ_nonempty {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, by linarith [hpoly.three_le]⟩, Finset.mem_univ _⟩

/-- The unit normal vector $i \theta$ perpendicular to the direction $\theta \in \mathbb{S}^1$. -/
noncomputable def stripNormal (θ : CirclePt) : ℂ := Complex.I * θ.1

lemma stripNormal_def (θ : CirclePt) : stripNormal θ = Complex.I * θ.1 := by rfl

lemma stripNormal_norm (θ : CirclePt) : ‖stripNormal θ‖ = 1 := by
  rw [stripNormal_def, norm_mul, Complex.norm_I, circlePt_norm, one_mul]

/-- The signed coordinate of $z \in \mathbb{C}$ along the normal line $\ell = \mathbb{R}(i\theta)$
obtained by projecting $z$ parallel to the direction $\theta \in \mathbb{S}^1$. -/
noncomputable def stripCoord (θ : CirclePt) (z : ℂ) : ℝ :=
  inner ℝ (Complex.I * θ.1) z

lemma stripCoord_def (θ : CirclePt) (z : ℂ) :
    stripCoord θ z = inner ℝ (Complex.I * θ.1) z := by rfl

lemma stripCoord_eq_re_im (θ : CirclePt) (z : ℂ) :
    stripCoord θ z = θ.1.re * z.im - θ.1.im * z.re := by
  rw [stripCoord_def, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma stripCoord_eq_areaForm (θ : CirclePt) (z : ℂ) :
    stripCoord θ z = Complex.orientation.areaForm θ.1 z := by
  rw [stripCoord_eq_re_im, Complex.areaForm]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

@[simp]
lemma stripCoord_self (θ : CirclePt) : stripCoord θ θ.1 = 0 := by
  rw [stripCoord_eq_re_im]; ring

@[simp]
lemma stripCoord_normal (θ : CirclePt) : stripCoord θ (Complex.I * θ.1) = 1 := by
  rw [stripCoord_def, real_inner_self_eq_norm_sq, ← stripNormal_def, stripNormal_norm, one_pow]

lemma stripCoord_add (θ : CirclePt) (z w : ℂ) :
    stripCoord θ (z + w) = stripCoord θ z + stripCoord θ w := by
  simp only [stripCoord_def, inner_add_right]

lemma stripCoord_sub (θ : CirclePt) (z w : ℂ) :
    stripCoord θ (z - w) = stripCoord θ z - stripCoord θ w := by
  simp only [stripCoord_def, inner_sub_right]

lemma stripCoord_smul (θ : CirclePt) (c : ℝ) (z : ℂ) :
    stripCoord θ (c • z) = c * stripCoord θ z := by
  simp only [stripCoord_def, real_inner_smul_right]

lemma continuous_stripCoord : Continuous (fun p : CirclePt × ℂ ↦ stripCoord p.1 p.2) := by
  have h : (fun p : CirclePt × ℂ ↦ stripCoord p.1 p.2) =
      fun p ↦ p.1.1.re * p.2.im - p.1.1.im * p.2.re := by
    ext p; exact stripCoord_eq_re_im p.1 p.2
  rw [h]
  fun_prop

/-- The projection $x_\theta = \ell_x \cap \ell$ of $x \in \mathbb{C}$ onto the perpendicular line
$\ell = \mathbb{R}(i\theta)$ along direction $\theta$. -/
noncomputable def stripProjPt (θ : CirclePt) (x : ℂ) : ℂ :=
  stripCoord θ x • (Complex.I * θ.1)

lemma stripProjPt_def (θ : CirclePt) (x : ℂ) :
    stripProjPt θ x = stripCoord θ x • (Complex.I * θ.1) := by rfl

/-- The lower supporting coordinate of the minimal strip parallel to $\theta$ containing `poly`. -/
noncomputable def stripMin (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) : ℝ :=
  Finset.univ.inf' (fin_univ_nonempty hpoly) (fun i : Fin n ↦ stripCoord θ (poly i))

/-- The upper supporting coordinate of the minimal strip parallel to $\theta$ containing `poly`. -/
noncomputable def stripMax (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty hpoly) (fun i : Fin n ↦ stripCoord θ (poly i))

/-- The lower supporting intersection point $\eta_\theta = \ell_\eta \cap \ell$. -/
noncomputable def stripEtaPt (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) : ℂ :=
  stripMin poly hpoly θ • (Complex.I * θ.1)

/-- The upper supporting intersection point $\xi_\theta = \ell_\xi \cap \ell$. -/
noncomputable def stripXiPt (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) : ℂ :=
  stripMax poly hpoly θ • (Complex.I * θ.1)

lemma stripEtaPt_def (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) :
    stripEtaPt poly hpoly θ = stripMin poly hpoly θ • (Complex.I * θ.1) := by rfl

lemma stripXiPt_def (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) :
    stripXiPt poly hpoly θ = stripMax poly hpoly θ • (Complex.I * θ.1) := by rfl

/-- Every vertex has strip coordinate at least `stripMin`. -/
lemma stripMin_le_vertex (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) (i : Fin n) :
    stripMin poly hpoly θ ≤ stripCoord θ (poly i) :=
  Finset.inf'_le (fun j : Fin n ↦ stripCoord θ (poly j)) (Finset.mem_univ i)

/-- A lower bound on all vertex strip coordinates is at most `stripMin`. -/
lemma le_stripMin_of_forall_vertex (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) {a : ℝ}
    (ha : ∀ i : Fin n, a ≤ stripCoord θ (poly i)) :
    a ≤ stripMin poly hpoly θ :=
  Finset.le_inf' (fin_univ_nonempty hpoly) _ fun i _ ↦ ha i

/-- Every vertex has strip coordinate at most `stripMax`. -/
lemma vertex_le_stripMax (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) (i : Fin n) :
    stripCoord θ (poly i) ≤ stripMax poly hpoly θ :=
  Finset.le_sup' (fun j : Fin n ↦ stripCoord θ (poly j)) (Finset.mem_univ i)

/-- An upper bound on all vertex strip coordinates is at least `stripMax`. -/
lemma stripMax_le_of_forall_vertex (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) {b : ℝ}
    (hb : ∀ i : Fin n, stripCoord θ (poly i) ≤ b) :
    stripMax poly hpoly θ ≤ b :=
  Finset.sup'_le (fin_univ_nonempty hpoly) _ fun i _ ↦ hb i

private lemma continuous_finset_inf' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- The lower supporting coordinate `stripMin` depends continuously on the direction $\theta$. -/
theorem continuous_stripMin (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    Continuous (stripMin poly hpoly) := by
  refine continuous_finset_inf' (fin_univ_nonempty hpoly)
    (f := fun (i : Fin n) (θ : CirclePt) ↦ stripCoord θ (poly i)) fun i _ ↦ ?_
  exact continuous_stripCoord.comp (continuous_id.prodMk continuous_const)

/-- The upper supporting coordinate `stripMax` depends continuously on the direction $\theta$. -/
theorem continuous_stripMax (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    Continuous (stripMax poly hpoly) := by
  refine continuous_finset_sup' (fin_univ_nonempty hpoly)
    (f := fun (i : Fin n) (θ : CirclePt) ↦ stripCoord θ (poly i)) fun i _ ↦ ?_
  exact continuous_stripCoord.comp (continuous_id.prodMk continuous_const)

/-- Every point of the closed polygon hull lies above the lower supporting line $\ell_\eta$. -/
theorem stripMin_le_of_mem_hull {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {z : ℂ} (hz : z ∈ poly.hull ℝ)
    (θ : CirclePt) : stripMin poly hpoly θ ≤ stripCoord θ z := by
  have hconv : Convex ℝ {w : ℂ | stripMin poly hpoly θ ≤ stripCoord θ w} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [mem_ofPred_eq, stripCoord_add, stripCoord_smul] at hw₁ hw₂ ⊢
    calc stripMin poly hpoly θ = (a + b) * stripMin poly hpoly θ := by rw [hab, one_mul]
      _ = a * stripMin poly hpoly θ + b * stripMin poly hpoly θ := add_mul _ _ _
      _ ≤ a * stripCoord θ w₁ + b * stripCoord θ w₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
  have hsub : poly.vertexSet ⊆ {w : ℂ | stripMin poly hpoly θ ≤ stripCoord θ w} := by
    rintro _ ⟨i, rfl⟩
    exact stripMin_le_vertex poly hpoly θ i
  rw [Polygon.hull_def] at hz
  exact convexHull_min hsub hconv hz

/-- Every point of the closed polygon hull lies below the upper supporting line $\ell_\xi$. -/
theorem le_stripMax_of_mem_hull {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {z : ℂ} (hz : z ∈ poly.hull ℝ)
    (θ : CirclePt) : stripCoord θ z ≤ stripMax poly hpoly θ := by
  have hconv : Convex ℝ {w : ℂ | stripCoord θ w ≤ stripMax poly hpoly θ} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [mem_ofPred_eq, stripCoord_add, stripCoord_smul] at hw₁ hw₂ ⊢
    calc a * stripCoord θ w₁ + b * stripCoord θ w₂
        ≤ a * stripMax poly hpoly θ + b * stripMax poly hpoly θ :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
      _ = (a + b) * stripMax poly hpoly θ := (add_mul _ _ _).symm
      _ = stripMax poly hpoly θ := by rw [hab, one_mul]
  have hsub : poly.vertexSet ⊆ {w : ℂ | stripCoord θ w ≤ stripMax poly hpoly θ} := by
    rintro _ ⟨i, rfl⟩
    exact vertex_le_stripMax poly hpoly θ i
  rw [Polygon.hull_def] at hz
  exact convexHull_min hsub hconv hz

/-- Every interior point of the polygon lies strictly above $\ell_\eta$. -/
theorem stripMin_lt_of_mem_interior {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {z : ℂ}
    (hz : z ∈ interior (poly.hull ℝ)) (θ : CirclePt) :
    stripMin poly hpoly θ < stripCoord θ z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem : z - (r / 2) • (Complex.I * θ.1) ∈ poly.hull ℝ := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by linarith), ← stripNormal_def, stripNormal_norm, mul_one]
    linarith
  have hle := stripMin_le_of_mem_hull hpoly hmem θ
  rw [stripCoord_sub, stripCoord_smul, stripCoord_normal, mul_one] at hle
  linarith

/-- Every interior point of the polygon lies strictly below $\ell_\xi$. -/
theorem lt_stripMax_of_mem_interior {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {z : ℂ}
    (hz : z ∈ interior (poly.hull ℝ)) (θ : CirclePt) :
    stripCoord θ z < stripMax poly hpoly θ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem : z + (r / 2) • (Complex.I * θ.1) ∈ poly.hull ℝ := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), ← stripNormal_def, stripNormal_norm, mul_one]
    linarith
  have hle := le_stripMax_of_mem_hull hpoly hmem θ
  rw [stripCoord_add, stripCoord_smul, stripCoord_normal, mul_one] at hle
  linarith

/-- For every direction $\theta$, `stripMin poly hpoly θ < stripMax poly hpoly θ`. -/
theorem stripMin_lt_stripMax {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) :
    stripMin poly hpoly θ < stripMax poly hpoly θ :=
  lt_trans (stripMin_lt_of_mem_interior hpoly hpoly.centroid_mem_interior_hull θ)
    (lt_stripMax_of_mem_interior hpoly hpoly.centroid_mem_interior_hull θ)

/-- The closure of the open polygon interior equals the closed polygon hull. -/
theorem closure_interior_hull_eq_hull {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    closure (interior (poly.hull ℝ)) = poly.hull ℝ := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset poly.isCompact_hull.isClosed
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    set c := (Finset.univ : Finset (Fin n)).centroid ℝ poly
    have hc : c ∈ interior (poly.hull ℝ) := hpoly.centroid_mem_interior_hull
    by_cases hcz : c = z
    · exact ⟨c, hc, by rw [hcz, dist_self]; exact hε⟩
    · set δ := min (1 / 2) (ε / (2 * ‖z - c‖))
      have hzc_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hcz))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hmem : δ • c + (1 - δ) • z ∈ interior (poly.hull ℝ) :=
        (poly.convex_hull (R := ℝ)).combo_interior_self_mem_interior hc hz hδ_pos (by linarith)
          (by ring)
      refine ⟨δ • c + (1 - δ) • z, hmem, ?_⟩
      rw [dist_eq_norm]
      have hdiff : z - (δ • c + (1 - δ) • z) = δ • (z - c) := by module
      rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖z - c‖ ≤ (ε / (2 * ‖z - c‖)) * ‖z - c‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hzc_pos.le
        _ = ε / 2 := by field_simp [hzc_pos.ne']
        _ < ε := by linarith

/-- The closed strip `[stripMin poly hpoly θ, stripMax poly hpoly θ]` is the unique minimal closed
parallel strip in direction $\theta$ containing `interior (poly.hull ℝ)`, and both supporting lines
are attained at vertices of `poly`. -/
theorem isMinimalClosedStrip {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt) :
    (interior (poly.hull ℝ) ⊆
      {z : ℂ | stripMin poly hpoly θ ≤ stripCoord θ z ∧
        stripCoord θ z ≤ stripMax poly hpoly θ}) ∧
    (∀ a b : ℝ,
      interior (poly.hull ℝ) ⊆ {z : ℂ | a ≤ stripCoord θ z ∧ stripCoord θ z ≤ b} →
      a ≤ stripMin poly hpoly θ ∧ stripMax poly hpoly θ ≤ b) ∧
    (∃ i : Fin n, stripCoord θ (poly i) = stripMin poly hpoly θ) ∧
    (∃ j : Fin n, stripCoord θ (poly j) = stripMax poly hpoly θ) := by
  refine ⟨fun z hz ↦ ⟨(stripMin_lt_of_mem_interior hpoly hz θ).le,
      (lt_stripMax_of_mem_interior hpoly hz θ).le⟩, ?_, ?_, ?_⟩
  · intro a b hab
    have hcl : IsClosed {z : ℂ | a ≤ stripCoord θ z ∧ stripCoord θ z ≤ b} := by
      have hcont : Continuous (stripCoord θ) :=
        continuous_stripCoord.comp (continuous_const.prodMk continuous_id)
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hhull : poly.hull ℝ ⊆ {z : ℂ | a ≤ stripCoord θ z ∧ stripCoord θ z ≤ b} := by
      rw [← closure_interior_hull_eq_hull hpoly]
      exact closure_minimal hab hcl
    exact ⟨le_stripMin_of_forall_vertex poly hpoly θ fun i ↦
        (hhull (poly.apply_mem_hull ℝ i)).1,
      stripMax_le_of_forall_vertex poly hpoly θ fun i ↦
        (hhull (poly.apply_mem_hull ℝ i)).2⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hpoly)
      (fun j : Fin n ↦ stripCoord θ (poly j))
    exact ⟨i, hi.symm⟩
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hpoly)
      (fun i : Fin n ↦ stripCoord θ (poly i))
    exact ⟨j, hj.symm⟩

end StripGeometry

/-! ### Directional Cross-Ratio Pseudometric $d_\theta$ -/

section DirectionalPseudometric

variable {n : ℕ}

/-- The logarithmic strip coordinate $\log\frac{\sigma_\theta(x) - \eta_\theta}
{\xi_\theta - \sigma_\theta(x)}$ on `interior (poly.hull ℝ)`. -/
noncomputable def stripLogCoord (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x : ↥(interior (poly.hull ℝ))) : ℝ :=
  Real.log ((stripCoord θ x.1 - stripMin poly hpoly θ) /
    (stripMax poly hpoly θ - stripCoord θ x.1))

lemma stripLogCoord_def (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x : ↥(interior (poly.hull ℝ))) :
    stripLogCoord poly hpoly θ x =
      Real.log ((stripCoord θ x.1 - stripMin poly hpoly θ) /
        (stripMax poly hpoly θ - stripCoord θ x.1)) := by rfl

/-- Positivity of the ratio inside `stripLogCoord`. -/
lemma stripLogCoord_ratio_pos (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x : ↥(interior (poly.hull ℝ))) :
    0 < (stripCoord θ x.1 - stripMin poly hpoly θ) /
      (stripMax poly hpoly θ - stripCoord θ x.1) :=
  div_pos (sub_pos.mpr (stripMin_lt_of_mem_interior hpoly x.2 θ))
    (sub_pos.mpr (lt_stripMax_of_mem_interior hpoly x.2 θ))

private lemma stripCoord_bounds_pos {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt)
    (x : ↥(interior (poly.hull ℝ))) :
    0 < stripCoord θ x.1 - stripMin poly hpoly θ ∧
      0 < stripMax poly hpoly θ - stripCoord θ x.1 :=
  ⟨sub_pos.mpr (stripMin_lt_of_mem_interior hpoly x.2 θ),
    sub_pos.mpr (lt_stripMax_of_mem_interior hpoly x.2 θ)⟩

private lemma stripLogCoord_strictMono_iff {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation} {θ : CirclePt}
    {x y : ↥(interior (poly.hull ℝ))} :
    stripLogCoord poly hpoly θ x < stripLogCoord poly hpoly θ y ↔
      stripCoord θ x.1 < stripCoord θ y.1 := by
  obtain ⟨hx1, hx2⟩ := stripCoord_bounds_pos hpoly θ x
  obtain ⟨hy1, hy2⟩ := stripCoord_bounds_pos hpoly θ y
  have hlt : stripMin poly hpoly θ < stripMax poly hpoly θ := stripMin_lt_stripMax hpoly θ
  rw [stripLogCoord_def, stripLogCoord_def,
    Real.log_lt_log_iff (div_pos hx1 hx2) (div_pos hy1 hy2),
    div_lt_div_iff₀ hx2 hy2]
  constructor <;> intro h <;> nlinarith

private lemma stripLogCoord_le_iff {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation} {θ : CirclePt}
    {x y : ↥(interior (poly.hull ℝ))} :
    stripLogCoord poly hpoly θ x ≤ stripLogCoord poly hpoly θ y ↔
      stripCoord θ x.1 ≤ stripCoord θ y.1 := by
  rw [← not_lt, ← not_lt, stripLogCoord_strictMono_iff]

private lemma stripLogCoord_eq_iff {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation} {θ : CirclePt}
    {x y : ↥(interior (poly.hull ℝ))} :
    stripLogCoord poly hpoly θ x = stripLogCoord poly hpoly θ y ↔
      stripCoord θ x.1 = stripCoord θ y.1 := by
  rw [le_antisymm_iff, le_antisymm_iff, stripLogCoord_le_iff, stripLogCoord_le_iff]

private lemma continuous_stripLogCoord (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    Continuous (fun p : CirclePt × ↥(interior (poly.hull ℝ)) ↦
      stripLogCoord poly hpoly p.1 p.2) := by
  have heq : (fun p : CirclePt × ↥(interior (poly.hull ℝ)) ↦
      stripLogCoord poly hpoly p.1 p.2) =
      fun p ↦ Real.log ((stripCoord p.1 p.2.1 - stripMin poly hpoly p.1) /
        (stripMax poly hpoly p.1 - stripCoord p.1 p.2.1)) := by
    ext p; exact stripLogCoord_def poly hpoly p.1 p.2
  rw [heq]
  refine Continuous.log ?_ (fun p ↦ (stripLogCoord_ratio_pos poly hpoly p.1 p.2).ne')
  have hcoord : Continuous (fun p : CirclePt × ↥(interior (poly.hull ℝ)) ↦ stripCoord p.1 p.2.1) :=
    continuous_stripCoord.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hmin : Continuous (fun p : CirclePt × ↥(interior (poly.hull ℝ)) ↦
      stripMin poly hpoly p.1) := (continuous_stripMin poly hpoly).comp continuous_fst
  have hmax : Continuous (fun p : CirclePt × ↥(interior (poly.hull ℝ)) ↦
      stripMax poly hpoly p.1) := (continuous_stripMax poly hpoly).comp continuous_fst
  exact (hcoord.sub hmin).div (hmax.sub hcoord)
    (fun p ↦ (sub_pos.mpr (lt_stripMax_of_mem_interior hpoly p.2.2 p.1)).ne')

/-- The directional cross-ratio pseudometric $d_\theta(x, y)$ on `interior (poly.hull ℝ)`. -/
noncomputable def stripPseudoDist (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x y : ↥(interior (poly.hull ℝ))) : ℝ :=
  |Real.log (((stripCoord θ y.1 - stripMin poly hpoly θ) *
      (stripMax poly hpoly θ - stripCoord θ x.1)) /
    ((stripCoord θ x.1 - stripMin poly hpoly θ) *
      (stripMax poly hpoly θ - stripCoord θ y.1)))|

/-- Representation of `stripPseudoDist` as the absolute difference of logarithmic coordinates. -/
theorem stripPseudoDist_eq_abs_sub_logCoord (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x y : ↥(interior (poly.hull ℝ))) :
    stripPseudoDist poly hpoly θ x y =
      |stripLogCoord poly hpoly θ y - stripLogCoord poly hpoly θ x| := by
  obtain ⟨hx1, hx2⟩ := stripCoord_bounds_pos hpoly θ x
  obtain ⟨hy1, hy2⟩ := stripCoord_bounds_pos hpoly θ y
  rw [stripPseudoDist, stripLogCoord_def, stripLogCoord_def,
    ← Real.log_div (div_pos hy1 hy2).ne' (div_pos hx1 hx2).ne']
  congr 2
  field_simp [hx1.ne', hx2.ne', hy1.ne', hy2.ne']

/-- When `stripCoord θ x.1 ≤ stripCoord θ y.1`, `stripPseudoDist` equals the Euclidean
cross-ratio logarithm on the perpendicular line $\ell = \mathbb{R}(i\theta)$. -/
theorem stripPseudoDist_eq_norm_ratio {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {θ : CirclePt}
    {x y : ↥(interior (poly.hull ℝ))} (hxy : stripCoord θ x.1 ≤ stripCoord θ y.1) :
    stripPseudoDist poly hpoly θ x y =
      Real.log ((‖stripProjPt θ y.1 - stripEtaPt poly hpoly θ‖ *
          ‖stripXiPt poly hpoly θ - stripProjPt θ x.1‖) /
        (‖stripProjPt θ x.1 - stripEtaPt poly hpoly θ‖ *
          ‖stripXiPt poly hpoly θ - stripProjPt θ y.1‖)) := by
  obtain ⟨hx1, hx2⟩ := stripCoord_bounds_pos hpoly θ x
  obtain ⟨hy1, hy2⟩ := stripCoord_bounds_pos hpoly θ y
  have hnorm : ∀ (a b : ℝ), a < b →
      ‖b • (Complex.I * θ.1) - a • (Complex.I * θ.1)‖ = b - a := by
    intro a b hab
    rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hab).le,
      ← stripNormal_def, stripNormal_norm, mul_one]
  rw [stripProjPt_def, stripProjPt_def, stripEtaPt_def, stripXiPt_def,
    hnorm _ _ (stripMin_lt_of_mem_interior hpoly y.2 θ),
    hnorm _ _ (lt_stripMax_of_mem_interior hpoly x.2 θ),
    hnorm _ _ (stripMin_lt_of_mem_interior hpoly x.2 θ),
    hnorm _ _ (lt_stripMax_of_mem_interior hpoly y.2 θ)]
  rw [stripPseudoDist, abs_of_nonneg]
  apply Real.log_nonneg
  rw [one_le_div (mul_pos hx1 hy2)]
  nlinarith

/-- Nonnegativity of `stripPseudoDist`. -/
theorem stripPseudoDist_nonneg (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x y : ↥(interior (poly.hull ℝ))) :
    0 ≤ stripPseudoDist poly hpoly θ x y :=
  abs_nonneg _

/-- Vanishing on the diagonal of `stripPseudoDist`. -/
@[simp]
theorem stripPseudoDist_self (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x : ↥(interior (poly.hull ℝ))) :
    stripPseudoDist poly hpoly θ x x = 0 := by
  rw [stripPseudoDist_eq_abs_sub_logCoord, sub_self, abs_zero]

/-- Symmetry of `stripPseudoDist`. -/
theorem stripPseudoDist_symm (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x y : ↥(interior (poly.hull ℝ))) :
    stripPseudoDist poly hpoly θ x y = stripPseudoDist poly hpoly θ y x := by
  rw [stripPseudoDist_eq_abs_sub_logCoord, stripPseudoDist_eq_abs_sub_logCoord, abs_sub_comm]

/-- `stripPseudoDist poly hpoly θ x y = 0` iff `y - x` is parallel to $\theta$
(i.e. orthogonal to $i\theta$). -/
theorem stripPseudoDist_eq_zero_iff (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x y : ↥(interior (poly.hull ℝ))) :
    stripPseudoDist poly hpoly θ x y = 0 ↔ inner ℝ (Complex.I * θ.1) (y.1 - x.1) = 0 := by
  rw [stripPseudoDist_eq_abs_sub_logCoord, abs_eq_zero, sub_eq_zero, stripLogCoord_eq_iff,
    ← stripCoord_def, stripCoord_sub, sub_eq_zero]

/-- Additivity of `stripPseudoDist` when the projection of `z` lies between those of `x` and `y`.
-/
theorem stripPseudoDist_add_of_between {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (θ : CirclePt)
    {x y z : ↥(interior (poly.hull ℝ))}
    (h1 : stripCoord θ x.1 ≤ stripCoord θ z.1) (h2 : stripCoord θ z.1 ≤ stripCoord θ y.1) :
    stripPseudoDist poly hpoly θ x z + stripPseudoDist poly hpoly θ z y =
      stripPseudoDist poly hpoly θ x y := by
  rw [stripPseudoDist_eq_abs_sub_logCoord, stripPseudoDist_eq_abs_sub_logCoord,
    stripPseudoDist_eq_abs_sub_logCoord]
  have h1' : stripLogCoord poly hpoly θ x ≤ stripLogCoord poly hpoly θ z :=
    stripLogCoord_le_iff.mpr h1
  have h2' : stripLogCoord poly hpoly θ z ≤ stripLogCoord poly hpoly θ y :=
    stripLogCoord_le_iff.mpr h2
  rw [abs_of_nonneg (sub_nonneg.mpr h1'), abs_of_nonneg (sub_nonneg.mpr h2'),
    abs_of_nonneg (sub_nonneg.mpr (le_trans h1' h2'))]
  ring

/-- Triangle inequality for `stripPseudoDist`. -/
theorem stripPseudoDist_triangle (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (θ : CirclePt) (x y z : ↥(interior (poly.hull ℝ))) :
    stripPseudoDist poly hpoly θ x y ≤
      stripPseudoDist poly hpoly θ x z + stripPseudoDist poly hpoly θ z y := by
  rw [stripPseudoDist_eq_abs_sub_logCoord, stripPseudoDist_eq_abs_sub_logCoord,
    stripPseudoDist_eq_abs_sub_logCoord, add_comm]
  exact abs_sub_le _ _ _

/-- Joint continuity of `stripPseudoDist` in `(θ, x, y)`. -/
theorem continuous_stripPseudoDist (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    Continuous (fun p : CirclePt × ↥(interior (poly.hull ℝ)) × ↥(interior (poly.hull ℝ)) ↦
      stripPseudoDist poly hpoly p.1 p.2.1 p.2.2) := by
  have heq : (fun p : CirclePt × ↥(interior (poly.hull ℝ)) × ↥(interior (poly.hull ℝ)) ↦
      stripPseudoDist poly hpoly p.1 p.2.1 p.2.2) =
      fun p ↦ |stripLogCoord poly hpoly p.1 p.2.2 - stripLogCoord poly hpoly p.1 p.2.1| := by
    ext p; exact stripPseudoDist_eq_abs_sub_logCoord poly hpoly p.1 p.2.1 p.2.2
  rw [heq]
  exact ((continuous_stripLogCoord poly hpoly).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    |>.sub ((continuous_stripLogCoord poly hpoly).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).abs

end DirectionalPseudometric

/-! ### Weighted Direction Systems and the Parallel-Strip Metric -/

section StripMetric

variable {n : ℕ}

/-- A countable dense family of unit directions $\Theta \subset \mathbb{S}^1$ containing all side
directions of `poly`, together with summable positive weights $w_k > 0$. -/
structure StripWeightedDirections (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) where
  /-- The sequence of unit directions $\theta_k \in \mathbb{S}^1$. -/
  dir : ℕ → CirclePt
  /-- Density of the directions in $\mathbb{S}^1$. -/
  dense_range : DenseRange dir
  /-- Every side direction of `poly` is represented in the sequence. -/
  contains_edge_dirs :
    ∀ i : Fin n, ∃ k : ℕ, ∃ c : ℝ, c ≠ 0 ∧ poly.edgeVec i = c • (dir k).1
  /-- The positive summable weights $w_k$. -/
  weight : ℕ → ℝ
  /-- Strict positivity of every weight. -/
  weight_pos : ∀ k : ℕ, 0 < weight k
  /-- Summability of the weights $\sum_{k=0}^\infty w_k < \infty$. -/
  summable_weight : Summable weight

/-- Every strictly convex planar polygon admits a `StripWeightedDirections` structure. -/
theorem nonempty_stripWeightedDirections (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) :
    Nonempty (StripWeightedDirections poly hpoly) := by
  have : Nonempty CirclePt := ⟨⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩⟩
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq CirclePt
  have hedge_pos : ∀ i : Fin n, 0 < ‖poly.edgeVec i‖ := by
    intro i
    rw [← Polygon.edgeLength_eq_norm_edgeVec]
    exact (Polygon.hasNondegenerateEdges_iff_edgeLength_pos poly).mp
      hpoly.isWeaklyPosConvex.hasNondegenerateEdges i
  let edgeDir : Fin n → CirclePt := fun i ↦
    ⟨‖poly.edgeVec i‖⁻¹ • poly.edgeVec i, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hedge_pos i).le),
        inv_mul_cancel₀ (hedge_pos i).ne'])⟩
  let dir : ℕ → CirclePt := fun k ↦ if hk : k < n then edgeDir ⟨k, hk⟩ else d₀ (k - n)
  have hdense : DenseRange dir := by
    refine hd₀.mono ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨m + n, ?_⟩
    simp only [dir, show ¬ m + n < n by omega, ↓reduceDIte, Nat.add_sub_cancel]
  have hcont : ∀ i : Fin n, ∃ k : ℕ, ∃ c : ℝ, c ≠ 0 ∧ poly.edgeVec i = c • (dir k).1 := by
    intro i
    refine ⟨i.1, ‖poly.edgeVec i‖, (hedge_pos i).ne', ?_⟩
    simp only [dir, i.2, ↓reduceDIte, edgeDir, smul_smul, mul_inv_cancel₀ (hedge_pos i).ne',
      one_smul]
  exact ⟨{
    dir := dir
    dense_range := hdense
    contains_edge_dirs := hcont
    weight := fun k ↦ (1 / 2 : ℝ) ^ k
    weight_pos := fun k ↦ by positivity
    summable_weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  }⟩

/-- Points of the open convex polygon $P = \mathrm{int}(\mathrm{conv}(V))$, equipped
with the parallel-strip metric induced by `W : StripWeightedDirections poly hpoly`. -/
@[ext]
structure StripPolyPoint (poly : Polygon ℂ n)
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (W : StripWeightedDirections poly hpoly) where
  /-- The underlying point in $\mathbb{C}$. -/
  val : ℂ
  /-- Membership in the open interior of `poly.hull ℝ`. -/
  mem : val ∈ interior (poly.hull ℝ)

namespace StripPolyPoint

variable {poly : Polygon ℂ n} {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
  {W : StripWeightedDirections poly hpoly}

/-- View a `StripPolyPoint` as a point of the Euclidean subspace `↥(interior (poly.hull ℝ))`. -/
def toInterior (x : StripPolyPoint poly hpoly W) : ↥(interior (poly.hull ℝ)) := ⟨x.val, x.mem⟩

@[simp]
lemma toInterior_val (x : StripPolyPoint poly hpoly W) : x.toInterior.1 = x.val := by rfl

end StripPolyPoint

/-- The parallel-strip distance $d(x, y) = \sum_{k=0}^\infty w_k d_{\theta_k}(x, y)$. -/
noncomputable def stripDist {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) : ℝ :=
  ∑' k : ℕ, W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior

lemma stripDist_def {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) :
    stripDist x y =
      ∑' k : ℕ, W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior := by
  rfl

private lemma compactSpace_circlePt : CompactSpace CirclePt :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

/-- Summability of the weighted directional pseudometric terms defining `stripDist`. -/
theorem summable_stripTerm {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) :
    Summable (fun k : ℕ ↦
      W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior) := by
  have : CompactSpace CirclePt := compactSpace_circlePt
  have hcont : Continuous (fun θ : CirclePt ↦
      stripPseudoDist poly hpoly θ x.toInterior y.toInterior) :=
    (continuous_stripPseudoDist poly hpoly).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (W.weight_pos k).le (stripPseudoDist_nonneg poly hpoly _ _ _))
    (fun k ↦ ?_) (W.summable_weight.mul_right M)
  have hle : stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior ≤ M := by
    have h1 := hM (W.dir k) (mem_univ _)
    rwa [Real.norm_of_nonneg (stripPseudoDist_nonneg poly hpoly _ _ _)] at h1
  exact mul_le_mul_of_nonneg_left hle (W.weight_pos k).le

private lemma stripDist_self {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x : StripPolyPoint poly hpoly W) : stripDist x x = 0 := by
  simp [stripDist_def]

private lemma stripDist_symm {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) : stripDist x y = stripDist y x := by
  simp only [stripDist_def, stripPseudoDist_symm]

private lemma stripDist_triangle {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x z y : StripPolyPoint poly hpoly W) :
    stripDist x y ≤ stripDist x z + stripDist z y := by
  rw [stripDist_def, stripDist_def, stripDist_def,
    ← (summable_stripTerm x z).tsum_add (summable_stripTerm z y)]
  refine (summable_stripTerm x y).tsum_le_tsum (fun k ↦ ?_)
    ((summable_stripTerm x z).add (summable_stripTerm z y))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (stripPseudoDist_triangle poly hpoly _ _ _ _) (W.weight_pos k).le

private lemma eq_of_stripDist_eq_zero {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {x y : StripPolyPoint poly hpoly W} (h : stripDist x y = 0) : x = y := by
  have hzero : ∀ k : ℕ,
      W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior = 0 := by
    intro k
    have hnn : ∀ j : ℕ,
        0 ≤ W.weight j * stripPseudoDist poly hpoly (W.dir j) x.toInterior y.toInterior :=
      fun j ↦ mul_nonneg (W.weight_pos j).le (stripPseudoDist_nonneg poly hpoly _ _ _)
    have hle : W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior ≤
        stripDist x y := by
      rw [stripDist_def]
      exact (summable_stripTerm x y).le_tsum k fun j _ ↦ hnn j
    linarith [hnn k]
  have hinner_dir : ∀ k : ℕ, stripCoord (W.dir k) (y.val - x.val) = 0 := by
    intro k
    have hpd : stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior = 0 :=
      (mul_eq_zero.mp (hzero k)).resolve_left (W.weight_pos k).ne'
    exact (stripPseudoDist_eq_zero_iff poly hpoly _ _ _).mp hpd
  have hcont : Continuous (fun θ : CirclePt ↦ stripCoord θ (y.val - x.val)) :=
    continuous_stripCoord.comp (continuous_id.prodMk continuous_const)
  have hall : ∀ θ : CirclePt, stripCoord θ (y.val - x.val) = 0 :=
    congr_fun (W.dense_range.equalizer hcont continuous_const (funext hinner_dir))
  have h1 := hall ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  have hI := hall ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  rw [stripCoord_eq_re_im] at h1 hI
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h1 hI
  exact StripPolyPoint.ext (sub_eq_zero.mp (Complex.ext hI h1)).symm

/-- The parallel-strip metric space instance on `StripPolyPoint poly hpoly W`. -/
noncomputable instance instMetricSpaceStripPolyPoint {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} :
    MetricSpace (StripPolyPoint poly hpoly W) where
  dist := stripDist
  dist_self x := by exact stripDist_self x
  dist_comm x y := by exact stripDist_symm x y
  dist_triangle x z y := by exact stripDist_triangle x z y
  eq_of_dist_eq_zero h := by exact eq_of_stripDist_eq_zero h

/-- The metric distance on `StripPolyPoint` coincides definitionally with `stripDist`. -/
@[simp]
theorem dist_stripPolyPoint_eq {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) : dist x y = stripDist x y := by rfl

/-- Each weighted directional pseudometric term is bounded above by the full strip metric. -/
theorem weight_mul_stripPseudoDist_le_dist {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (k : ℕ) (x y : StripPolyPoint poly hpoly W) :
    W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior ≤ dist x y := by
  rw [dist_stripPolyPoint_eq, stripDist_def]
  exact (summable_stripTerm x y).le_tsum k fun j _ ↦
    mul_nonneg (W.weight_pos j).le (stripPseudoDist_nonneg poly hpoly _ _ _)

private lemma continuous_stripCoord_of_dir {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} (k : ℕ) :
    Continuous (fun x : StripPolyPoint poly hpoly W ↦ stripCoord (W.dir k) x.val) := by
  have hlog_cont : Continuous (fun x : StripPolyPoint poly hpoly W ↦
      stripLogCoord poly hpoly (W.dir k) x.toInterior) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨W.weight k * ε, mul_pos (W.weight_pos k) hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, ← stripPseudoDist_eq_abs_sub_logCoord]
    have hle := weight_mul_stripPseudoDist_le_dist k x y
    rw [dist_comm] at hy
    nlinarith [W.weight_pos k]
  set a := stripMin poly hpoly (W.dir k)
  set b := stripMax poly hpoly (W.dir k)
  have heq : (fun x : StripPolyPoint poly hpoly W ↦ stripCoord (W.dir k) x.val) =
      fun x ↦ (a + b * Real.exp (stripLogCoord poly hpoly (W.dir k) x.toInterior)) /
        (1 + Real.exp (stripLogCoord poly hpoly (W.dir k) x.toInterior)) := by
    ext x
    have hs1 : 0 < stripCoord (W.dir k) x.val - a :=
      sub_pos.mpr (stripMin_lt_of_mem_interior hpoly x.mem (W.dir k))
    have hs2 : 0 < b - stripCoord (W.dir k) x.val :=
      sub_pos.mpr (lt_stripMax_of_mem_interior hpoly x.mem (W.dir k))
    have hexp : Real.exp (stripLogCoord poly hpoly (W.dir k) x.toInterior) =
        (stripCoord (W.dir k) x.val - a) / (b - stripCoord (W.dir k) x.val) := by
      rw [stripLogCoord_def, StripPolyPoint.toInterior_val, Real.exp_log (div_pos hs1 hs2)]
    rw [hexp]
    have hden : 0 < 1 + (stripCoord (W.dir k) x.val - a) / (b - stripCoord (W.dir k) x.val) := by
      positivity
    field_simp [hs2.ne', hden.ne']
    ring
  rw [heq]
  exact (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp hlog_cont))).div
    (continuous_const.add (Real.continuous_exp.comp hlog_cont))
    (fun x ↦ by positivity)

private lemma continuous_stripPolyPoint_val {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} :
    Continuous (fun x : StripPolyPoint poly hpoly W ↦ x.val) := by
  have hopen₁ : IsOpen {θ : CirclePt | (3 / 4 : ℝ) < θ.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hne₁ : ({θ : CirclePt | (3 / 4 : ℝ) < θ.1.re}).Nonempty :=
    ⟨⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩, by norm_num⟩
  obtain ⟨k₁, hk₁⟩ := W.dense_range.exists_mem_open hopen₁ hne₁
  have hopen₂ : IsOpen {θ : CirclePt | (3 / 4 : ℝ) < θ.1.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  have hne₂ : ({θ : CirclePt | (3 / 4 : ℝ) < θ.1.im}).Nonempty :=
    ⟨⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩, by norm_num⟩
  obtain ⟨k₂, hk₂⟩ := W.dense_range.exists_mem_open hopen₂ hne₂
  set θ₁ := W.dir k₁
  set θ₂ := W.dir k₂
  have hk₁' : (3 / 4 : ℝ) < θ₁.1.re := hk₁
  have hk₂' : (3 / 4 : ℝ) < θ₂.1.im := hk₂
  have hnorm₁ : θ₁.1.re ^ 2 + θ₁.1.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) (circlePt_norm θ₁)
    rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have hnorm₂ : θ₂.1.re ^ 2 + θ₂.1.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) (circlePt_norm θ₂)
    rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
  have hdet_pos : 0 < θ₁.1.re * θ₂.1.im - θ₁.1.im * θ₂.1.re := by
    have h1 : θ₁.1.im ^ 2 < 7 / 16 := by nlinarith
    have h2 : θ₂.1.re ^ 2 < 7 / 16 := by nlinarith
    have hsq1 : 9 / 16 < θ₁.1.re ^ 2 := by nlinarith
    have hsq2 : 9 / 16 < θ₂.1.im ^ 2 := by nlinarith
    have hprod : (θ₁.1.im * θ₂.1.re) ^ 2 < (θ₁.1.re * θ₂.1.im) ^ 2 := by
      have hlhs : (θ₁.1.im * θ₂.1.re) ^ 2 = θ₁.1.im ^ 2 * θ₂.1.re ^ 2 := by ring
      have hrhs : (θ₁.1.re * θ₂.1.im) ^ 2 = θ₁.1.re ^ 2 * θ₂.1.im ^ 2 := by ring
      rw [hlhs, hrhs]
      have hA : θ₁.1.im ^ 2 * θ₂.1.re ^ 2 < (7 / 16) * (7 / 16) := by nlinarith [sq_nonneg θ₂.1.re]
      have hB : (9 / 16 : ℝ) * (9 / 16) < θ₁.1.re ^ 2 * θ₂.1.im ^ 2 := by
        nlinarith [sq_nonneg θ₁.1.re]
      linarith
    have hpos : 0 < θ₁.1.re * θ₂.1.im := mul_pos (by linarith) (by linarith)
    nlinarith [sq_abs (θ₁.1.im * θ₂.1.re),
      abs_lt.mp (sq_lt_sq.mp (by rwa [abs_of_pos hpos] :
        (θ₁.1.im * θ₂.1.re) ^ 2 < |θ₁.1.re * θ₂.1.im| ^ 2))]
  set det := θ₁.1.re * θ₂.1.im - θ₁.1.im * θ₂.1.re
  have hre : (fun x : StripPolyPoint poly hpoly W ↦ x.val.re) =
      fun x ↦ (θ₂.1.re * stripCoord θ₁ x.val - θ₁.1.re * stripCoord θ₂ x.val) / det := by
    ext x
    rw [stripCoord_eq_re_im, stripCoord_eq_re_im]
    field_simp [hdet_pos.ne']; ring
  have him : (fun x : StripPolyPoint poly hpoly W ↦ x.val.im) =
      fun x ↦ (θ₂.1.im * stripCoord θ₁ x.val - θ₁.1.im * stripCoord θ₂ x.val) / det := by
    ext x
    rw [stripCoord_eq_re_im, stripCoord_eq_re_im]
    field_simp [hdet_pos.ne']; ring
  have hcont_re : Continuous (fun x : StripPolyPoint poly hpoly W ↦ x.val.re) := by
    rw [hre]
    exact ((continuous_const.mul (continuous_stripCoord_of_dir k₁)).sub
      (continuous_const.mul (continuous_stripCoord_of_dir k₂))).div_const det
  have hcont_im : Continuous (fun x : StripPolyPoint poly hpoly W ↦ x.val.im) := by
    rw [him]
    exact ((continuous_const.mul (continuous_stripCoord_of_dir k₁)).sub
      (continuous_const.mul (continuous_stripCoord_of_dir k₂))).div_const det
  have hsum : Continuous (fun x : StripPolyPoint poly hpoly W ↦
      (x.val.re : ℂ) + (x.val.im : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hcont_re).add
      ((Complex.continuous_ofReal.comp hcont_im).mul continuous_const)
  exact hsum.congr fun x ↦ Complex.re_add_im x.val

private lemma continuous_mk_stripPolyPoint {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} :
    Continuous (fun z : ↥(interior (poly.hull ℝ)) ↦
      (⟨z.1, z.2⟩ : StripPolyPoint poly hpoly W)) := by
  have : CompactSpace CirclePt := compactSpace_circlePt
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set S := ∑' k : ℕ, W.weight k
  have hS_pos : 0 < S := lt_of_lt_of_le (W.weight_pos 0)
    (W.summable_weight.le_tsum 0 fun j _ ↦ (W.weight_pos j).le)
  set ε' := ε / (2 * S)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  let f : CirclePt × ↥(interior (poly.hull ℝ)) → ℝ :=
    fun p ↦ stripPseudoDist poly hpoly p.1 z₀ p.2
  have hf_cont : Continuous f :=
    (continuous_stripPseudoDist poly hpoly).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hopen : IsOpen (f ⁻¹' Iio ε') := isOpen_Iio.preimage hf_cont
  have hsub : (univ : Set CirclePt) ×ˢ ({z₀} : Set ↥(interior (poly.hull ℝ))) ⊆ f ⁻¹' Iio ε' := by
    rintro ⟨θ, z⟩ ⟨_, rfl⟩
    simp [f, hε'_pos]
  obtain ⟨U, V, _, hVopen, hUsub, hz₀V, htube⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen z₀ (hz₀V rfl)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hzV : z ∈ V := hball hz
  have hterm : ∀ k : ℕ,
      W.weight k * stripPseudoDist poly hpoly (W.dir k) z₀ z ≤ W.weight k * ε' := by
    intro k
    have hmem_uv : (W.dir k, z) ∈ U ×ˢ V := ⟨hUsub (mem_univ (W.dir k)), hzV⟩
    have hlt : stripPseudoDist poly hpoly (W.dir k) z₀ z < ε' := htube hmem_uv
    exact mul_le_mul_of_nonneg_left hlt.le (W.weight_pos k).le
  rw [dist_comm, dist_stripPolyPoint_eq, stripDist_def]
  calc ∑' k : ℕ, W.weight k * stripPseudoDist poly hpoly (W.dir k) z₀ z
      ≤ ∑' k : ℕ, W.weight k * ε' :=
        (summable_stripTerm (⟨z₀.1, z₀.2⟩ : StripPolyPoint poly hpoly W) ⟨z.1, z.2⟩).tsum_le_tsum
          hterm (W.summable_weight.mul_right ε')
    _ = S * ε' := tsum_mul_right
    _ = ε / 2 := by dsimp only [ε']; field_simp [hS_pos.ne']
    _ < ε := by linarith

/-- The parallel-strip metric topology on `StripPolyPoint` is homeomorphic to the Euclidean
subspace topology on `interior (poly.hull ℝ)`. -/
noncomputable def stripPolyPointHomeomorph {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (W : StripWeightedDirections poly hpoly) :
    StripPolyPoint poly hpoly W ≃ₜ ↥(interior (poly.hull ℝ)) where
  toFun x := x.toInterior
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_stripPolyPoint_val.subtype_mk _
  continuous_invFun := continuous_mk_stripPolyPoint

@[simp]
theorem stripPolyPointHomeomorph_apply {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (W : StripWeightedDirections poly hpoly) (x : StripPolyPoint poly hpoly W) :
    stripPolyPointHomeomorph hpoly W x = x.toInterior := by rfl

@[simp]
theorem stripPolyPointHomeomorph_symm_apply {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    (W : StripWeightedDirections poly hpoly) (z : ↥(interior (poly.hull ℝ))) :
    (stripPolyPointHomeomorph hpoly W).symm z = ⟨z.1, z.2⟩ := by rfl

end StripMetric

end Papers.arxiv_2311_05968
