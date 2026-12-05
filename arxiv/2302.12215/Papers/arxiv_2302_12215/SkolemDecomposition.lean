module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bursics, Péter Komjáth, "A coloring
   of the plane without monochromatic right triangles", arXiv:2302.12215 (v1),
   https://arxiv.org/abs/2302.12215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2302_12215.TriangleThales

/-!
# Continuous Skolem-Closed Decomposition Structure and Stage Bounds

Transfinite $\omega_1$-filtration structure `PlanarSkolemDecomposition` of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` and the family `planarCurves` of planar lines and circles into
increasing, continuous sequences of countable sets $(H_\alpha)_{\alpha < \omega_1}$ and
$(\mathcal{E}_\alpha)_{\alpha < \omega_1}$ closed under elementary geometric operations (1)--(5),
together with birth-stage ordinals, Claim 2 (at most one curve in $\mathcal{E}_\alpha$ passes
through a point of $H_{\alpha+1} \setminus H_\alpha$), and successor-layer intersection bounds.

## Main declarations

* `Papers.arxiv_2302_12215.add_one_lt_omega_one`: successor closure of countable ordinals
  below $\omega_1$.
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition`: bundled continuous $\omega_1$-filtration
  $(H_\alpha, \mathcal{E}_\alpha)_{\alpha < \omega_1}$ of `EuclideanSpace ℝ (Fin 2)` and
  `planarCurves` satisfying Skolem-closure properties (1)--(5).
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.points_succ_diff_countable`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.curves_succ_diff_countable`: countability
  of each successor layer $H_{\alpha+1} \setminus H_\alpha$ and
  $\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$ for $\alpha < \omega_1$.
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthPoint`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthPoint_def`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthPoint_lt_omega_one`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.mem_points_birthPoint_add_one`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.notMem_points_birthPoint`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthPoint_eq_of_mem_succ_diff`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthPoint_lt_of_mem_points`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.mem_points_iff_birthPoint_lt`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.mem_points_succ_diff_iff_birthPoint_eq`:
  unique countable ordinal stage $\alpha < \omega_1$ at which a planar point enters
  $H_{\alpha+1} \setminus H_\alpha$.
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthCurve`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthCurve_def`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthCurve_lt_omega_one`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.mem_curves_birthCurve_add_one`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.notMem_curves_birthCurve`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthCurve_eq_of_mem_succ_diff`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.birthCurve_lt_of_mem_curves`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.mem_curves_iff_birthCurve_lt`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.mem_curves_succ_diff_iff_birthCurve_eq`:
  unique countable ordinal stage $\alpha < \omega_1$ at which a planar curve enters
  $\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$.
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.at_most_one_curve_of_mem_succ_diff`:
  uniqueness of a curve $e \in \mathcal{E}_\alpha$ passing through a newly born point
  $x \in H_{\alpha+1} \setminus H_\alpha$.
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.antipodal_mem_points_of_areAntipodalOn`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.circle_mem_curves_of_areAntipodalOn`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.perpLine_mem_curves_of_arePerpLines`:
  transfer of stage membership across `AreAntipodalOn` and `ArePerpLines`.
* `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.curves_succ_diff_circle_inter_le_two`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.curves_succ_diff_circle_inter_finite`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.ncard_curves_succ_diff_circle_inter_le_two`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.curves_succ_diff_line_inter_subsingleton`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.perpLineThrough_mem_curves_succ_diff`,
  `Papers.arxiv_2302_12215.PlanarSkolemDecomposition.perpLineThrough_inter_points_subsingleton`:
  intersection size bounds $|C \cap H_\alpha| \le 2$ and $|L \cap H_\alpha| \le 1$ for newly born
  circles and lines, and stage placement of perpendicular lines at newly born points.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Increasing continuous $\omega_1$-decomposition $(H_\alpha)_{\alpha < \omega_1}$ and
    $(\mathcal{E}_\alpha)_{\alpha < \omega_1}$ with $H_0 = \mathcal{E}_0 = \emptyset$ and closure
    conditions (1)--(5): `PlanarSkolemDecomposition`.
  - Claim 2 (`main.tex:262-269`): `PlanarSkolemDecomposition.at_most_one_curve_of_mem_succ_diff`.
  - Stage bounds used in condition (12) and the recursive step
    ($L' \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$, $|L' \cap H_\alpha| \le 1$,
    $|C \cap H_\alpha| \le 2$, $|L \cap H_\alpha| \le 1$):
    `PlanarSkolemDecomposition.perpLineThrough_mem_curves_succ_diff`,
    `PlanarSkolemDecomposition.perpLineThrough_inter_points_subsingleton`,
    `PlanarSkolemDecomposition.curves_succ_diff_circle_inter_le_two`,
    `PlanarSkolemDecomposition.ncard_curves_succ_diff_circle_inter_le_two`,
    `PlanarSkolemDecomposition.curves_succ_diff_line_inter_subsingleton`.

## Formalization notes

* Condition (4) (`main.tex:229-230`) is formalized in
  `PlanarSkolemDecomposition.antipodal_mem_points` with the hypothesis `x ∈ points α` alongside
  `x ∈ C` so antipodal closure preserves countability of $H_\alpha$; see
  `Papers/arxiv_2302_12215/README.md`.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Set
open scoped Cardinal Ordinal

/-- If $\alpha < \omega_1$, then $\alpha + 1 < \omega_1$. -/
lemma add_one_lt_omega_one {α : Ordinal.{0}} (hα : α < ω₁) : α + 1 < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).add_one_lt hα

/-! ### Continuous Skolem-closed decomposition structure -/

/-- A continuous $\omega_1$-filtration $(H_\alpha, \mathcal{E}_\alpha)_{\alpha < \omega_1}$ of the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` and the family `planarCurves` of planar lines and
circles, starting at $H_0 = \mathcal{E}_0 = \emptyset$, consisting of countable stages, exhausting
all points and planar curves below $\omega_1$, and closed at each stage $\alpha < \omega_1$ under
connecting lines and Thales circles, circumcircles of non-collinear triples, intersections of
distinct curves, antipodal points on circles, and perpendicular lines through points on lines. -/
@[ext]
structure PlanarSkolemDecomposition where
  /-- The stage-$\alpha$ point set $H_\alpha \subseteq \mathbb{R}^2$. -/
  points : Ordinal.{0} → Set (EuclideanSpace ℝ (Fin 2))
  /-- The stage-$\alpha$ family $\mathcal{E}_\alpha$ of planar curves. -/
  curves : Ordinal.{0} → Set (Set (EuclideanSpace ℝ (Fin 2)))
  /-- Every curve in $\mathcal{E}_\alpha$ ($\alpha < \omega_1$) is a planar line or circle. -/
  curves_subset : ∀ {α : Ordinal.{0}}, α < ω₁ → curves α ⊆ planarCurves
  /-- Initial point set $H_0 = \emptyset$. -/
  points_zero : points 0 = ∅
  /-- Initial curve family $\mathcal{E}_0 = \emptyset$. -/
  curves_zero : curves 0 = ∅
  /-- Monotonicity of the point filtration: $H_\alpha \subseteq H_\beta$ for $\alpha \le \beta$. -/
  points_mono : ∀ {α β : Ordinal.{0}}, α ≤ β → points α ⊆ points β
  /-- Monotonicity of the curve filtration: $\mathcal{E}_\alpha \subseteq \mathcal{E}_\beta$ for
  $\alpha \le \beta$. -/
  curves_mono : ∀ {α β : Ordinal.{0}}, α ≤ β → curves α ⊆ curves β
  /-- Continuity of the point filtration at countable limit ordinals:
  $H_o = \bigcup_{\beta < o} H_\beta$. -/
  points_limit : ∀ {o : Ordinal.{0}}, o < ω₁ → Order.IsSuccLimit o →
    points o = ⋃ β : Set.Iio o, points β.1
  /-- Continuity of the curve filtration at countable limit ordinals:
  $\mathcal{E}_o = \bigcup_{\beta < o} \mathcal{E}_\beta$. -/
  curves_limit : ∀ {o : Ordinal.{0}}, o < ω₁ → Order.IsSuccLimit o →
    curves o = ⋃ β : Set.Iio o, curves β.1
  /-- Countability of each stage $H_\alpha$ for $\alpha < \omega_1$. -/
  points_countable : ∀ {α : Ordinal.{0}}, α < ω₁ → (points α).Countable
  /-- Countability of each stage $\mathcal{E}_\alpha$ for $\alpha < \omega_1$. -/
  curves_countable : ∀ {α : Ordinal.{0}}, α < ω₁ → (curves α).Countable
  /-- Exhaustion of the plane: $\mathbb{R}^2 = \bigcup_{\alpha < \omega_1} H_\alpha$. -/
  points_exhaustive : ∀ x : EuclideanSpace ℝ (Fin 2), ∃ α < ω₁, x ∈ points α
  /-- Exhaustion of planar lines and circles:
  $\mathcal{E} = \bigcup_{\alpha < \omega_1} \mathcal{E}_\alpha$. -/
  curves_exhaustive : ∀ {e : Set (EuclideanSpace ℝ (Fin 2))}, e ∈ planarCurves →
    ∃ α < ω₁, e ∈ curves α
  /-- Closure under connecting lines of distinct points in $H_\alpha$. -/
  rulerLine_mem_curves : ∀ {α : Ordinal.{0}}, α < ω₁ →
    ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ points α → y ∈ points α → x ≠ y →
      rulerLine x y ∈ curves α
  /-- Closure under Thales circles of distinct points in $H_\alpha$. -/
  thalesCircle_mem_curves : ∀ {α : Ordinal.{0}}, α < ω₁ →
    ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ points α → y ∈ points α → x ≠ y →
      thalesCircle x y ∈ curves α
  /-- Closure under circumcircles of non-collinear triples in $H_\alpha$. -/
  circumcircle_mem_curves : ∀ {α : Ordinal.{0}}, α < ω₁ →
    ∀ {x y z : EuclideanSpace ℝ (Fin 2)},
      x ∈ points α → y ∈ points α → z ∈ points α →
      ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) →
      circumcircleOfTriple x y z ∈ curves α
  /-- Closure under intersections of distinct curves in $\mathcal{E}_\alpha$. -/
  inter_subset_points : ∀ {α : Ordinal.{0}}, α < ω₁ →
    ∀ {e₀ e₁ : Set (EuclideanSpace ℝ (Fin 2))},
      e₀ ∈ curves α → e₁ ∈ curves α → e₀ ≠ e₁ → e₀ ∩ e₁ ⊆ points α
  /-- Closure under antipodal points on circles in $\mathcal{E}_\alpha$. -/
  antipodal_mem_points : ∀ {α : Ordinal.{0}}, α < ω₁ →
    ∀ {C : Set (EuclideanSpace ℝ (Fin 2))}, IsPlanarCircle C → C ∈ curves α →
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ points α → x ∈ C →
        antipodalPoint C x ∈ points α
  /-- Closure under perpendicular lines at points of $H_\alpha \cap L$ for lines
  $L \in \mathcal{E}_\alpha$. -/
  perpLine_mem_curves : ∀ {α : Ordinal.{0}}, α < ω₁ →
    ∀ {L : Set (EuclideanSpace ℝ (Fin 2))}, IsPlanarLine L → L ∈ curves α →
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ points α → x ∈ L →
        perpLineThrough L x ∈ curves α

namespace PlanarSkolemDecomposition

/-! ### Successor-layer countability and birth stages -/

/-- Each successor point difference $H_{\alpha+1} \setminus H_\alpha$ ($\alpha < \omega_1$) is
countable. -/
theorem points_succ_diff_countable (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) : (D.points (α + 1) \ D.points α).Countable :=
  (D.points_countable (add_one_lt_omega_one hα)).mono Set.sdiff_subset

/-- Each successor curve difference $\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$) is countable. -/
theorem curves_succ_diff_countable (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) : (D.curves (α + 1) \ D.curves α).Countable :=
  (D.curves_countable (add_one_lt_omega_one hα)).mono Set.sdiff_subset

/-- The unique ordinal $\alpha < \omega_1$ at whose successor stage a point `x` enters the
filtration: $x \in H_{\alpha+1} \setminus H_\alpha$. -/
noncomputable def birthPoint (D : PlanarSkolemDecomposition)
    (x : EuclideanSpace ℝ (Fin 2)) : Ordinal.{0} :=
  Ordinal.pred (sInf {γ : Ordinal.{0} | x ∈ D.points γ})

/-- Definitional unfolding of `PlanarSkolemDecomposition.birthPoint`. -/
lemma birthPoint_def (D : PlanarSkolemDecomposition) (x : EuclideanSpace ℝ (Fin 2)) :
    D.birthPoint x = Ordinal.pred (sInf {γ : Ordinal.{0} | x ∈ D.points γ}) := by
  rfl

private lemma birthPoint_spec (D : PlanarSkolemDecomposition) (x : EuclideanSpace ℝ (Fin 2)) :
    D.birthPoint x < ω₁ ∧ x ∈ D.points (D.birthPoint x + 1) ∧
      x ∉ D.points (D.birthPoint x) := by
  let A : Set Ordinal.{0} := {γ : Ordinal.{0} | x ∈ D.points γ}
  obtain ⟨γ₁, hγ₁_lt, hx_γ₁⟩ := D.points_exhaustive x
  have hγ₁A : γ₁ ∈ A := hx_γ₁
  have hmem : sInf A ∈ A := csInf_mem ⟨γ₁, hγ₁A⟩
  have hsInf_lt : sInf A < ω₁ := (csInf_le' (s := A) hγ₁A).trans_lt hγ₁_lt
  have hne0 : sInf A ≠ 0 := by
    intro h0
    have hx0 : x ∈ D.points 0 := h0 ▸ hmem
    rw [D.points_zero] at hx0
    exact hx0
  have hnot_pre : ¬ Order.IsSuccPrelimit (sInf A) := by
    intro hpre
    have hlim : Order.IsSuccLimit (sInf A) := Ordinal.isSuccLimit_iff.mpr ⟨hne0, hpre⟩
    have hxu : x ∈ ⋃ β : Set.Iio (sInf A), D.points β.1 := by
      rw [← D.points_limit hsInf_lt hlim]
      exact hmem
    obtain ⟨⟨β, hβ⟩, hxβ⟩ := Set.mem_iUnion.mp hxu
    exact notMem_of_lt_csInf' (s := A) hβ hxβ
  have hpred_lt : D.birthPoint x < sInf A :=
    Ordinal.pred_lt_iff_not_isSuccPrelimit.mpr hnot_pre
  have hsucc : D.birthPoint x + 1 = sInf A := by
    rw [← Order.succ_eq_add_one]
    exact Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.mpr hnot_pre
  exact ⟨hpred_lt.trans hsInf_lt, hsucc.symm ▸ hmem, notMem_of_lt_csInf' (s := A) hpred_lt⟩

/-- The birth stage of every planar point is a countable ordinal below $\omega_1$. -/
@[simp]
theorem birthPoint_lt_omega_one (D : PlanarSkolemDecomposition)
    (x : EuclideanSpace ℝ (Fin 2)) : D.birthPoint x < ω₁ :=
  (D.birthPoint_spec x).1

/-- Every planar point `x` belongs to `D.points (D.birthPoint x + 1)`. -/
@[simp]
theorem mem_points_birthPoint_add_one (D : PlanarSkolemDecomposition)
    (x : EuclideanSpace ℝ (Fin 2)) : x ∈ D.points (D.birthPoint x + 1) :=
  (D.birthPoint_spec x).2.1

/-- No planar point `x` belongs to `D.points (D.birthPoint x)`. -/
@[simp]
theorem notMem_points_birthPoint (D : PlanarSkolemDecomposition)
    (x : EuclideanSpace ℝ (Fin 2)) : x ∉ D.points (D.birthPoint x) :=
  (D.birthPoint_spec x).2.2

/-- A point `x` belongs to `D.points α` if and only if `D.birthPoint x < α`. -/
theorem mem_points_iff_birthPoint_lt (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ D.points α ↔ D.birthPoint x < α := by
  constructor
  · intro hx
    by_contra hge
    have hle : α ≤ D.birthPoint x := le_of_not_gt hge
    exact D.notMem_points_birthPoint x (D.points_mono hle hx)
  · intro hlt
    exact D.points_mono (Order.add_one_le_iff.mpr hlt) (D.mem_points_birthPoint_add_one x)

/-- If `x ∈ D.points α`, then `D.birthPoint x < α`. -/
theorem birthPoint_lt_of_mem_points (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points α) :
    D.birthPoint x < α :=
  D.mem_points_iff_birthPoint_lt.mp hx

/-- If `x ∈ D.points (α + 1) \ D.points α`, then `D.birthPoint x = α`. -/
theorem birthPoint_eq_of_mem_succ_diff (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points (α + 1) \ D.points α) :
    D.birthPoint x = α := by
  have hle : D.birthPoint x ≤ α :=
    Order.le_of_lt_add_one (D.birthPoint_lt_of_mem_points hx.1)
  have hge : α ≤ D.birthPoint x := by
    by_contra hlt
    exact hx.2 (D.mem_points_iff_birthPoint_lt.mpr (lt_of_not_ge hlt))
  exact le_antisymm hle hge

/-- Characterization of membership in $H_{\alpha+1} \setminus H_\alpha$ by `birthPoint`. -/
theorem mem_points_succ_diff_iff_birthPoint_eq (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ D.points (α + 1) \ D.points α ↔ D.birthPoint x = α := by
  constructor
  · exact D.birthPoint_eq_of_mem_succ_diff
  · rintro rfl
    exact ⟨D.mem_points_birthPoint_add_one x, D.notMem_points_birthPoint x⟩

/-- The unique ordinal $\alpha < \omega_1$ at whose successor stage a planar curve `e` enters the
filtration: $e \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$ (returning `0` by
`sInf`/`Ordinal.pred` totalization when `e ∉ planarCurves`). -/
noncomputable def birthCurve (D : PlanarSkolemDecomposition)
    (e : Set (EuclideanSpace ℝ (Fin 2))) : Ordinal.{0} :=
  Ordinal.pred (sInf {γ : Ordinal.{0} | e ∈ D.curves γ})

/-- Definitional unfolding of `PlanarSkolemDecomposition.birthCurve`. -/
lemma birthCurve_def (D : PlanarSkolemDecomposition)
    (e : Set (EuclideanSpace ℝ (Fin 2))) :
    D.birthCurve e = Ordinal.pred (sInf {γ : Ordinal.{0} | e ∈ D.curves γ}) := by
  rfl

private lemma birthCurve_spec (D : PlanarSkolemDecomposition)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) :
    D.birthCurve e < ω₁ ∧ e ∈ D.curves (D.birthCurve e + 1) ∧
      e ∉ D.curves (D.birthCurve e) := by
  let A : Set Ordinal.{0} := {γ : Ordinal.{0} | e ∈ D.curves γ}
  obtain ⟨γ₁, hγ₁_lt, he_γ₁⟩ := D.curves_exhaustive he
  have hγ₁A : γ₁ ∈ A := he_γ₁
  have hmem : sInf A ∈ A := csInf_mem ⟨γ₁, hγ₁A⟩
  have hsInf_lt : sInf A < ω₁ := (csInf_le' (s := A) hγ₁A).trans_lt hγ₁_lt
  have hne0 : sInf A ≠ 0 := by
    intro h0
    have he0 : e ∈ D.curves 0 := h0 ▸ hmem
    rw [D.curves_zero] at he0
    exact he0
  have hnot_pre : ¬ Order.IsSuccPrelimit (sInf A) := by
    intro hpre
    have hlim : Order.IsSuccLimit (sInf A) := Ordinal.isSuccLimit_iff.mpr ⟨hne0, hpre⟩
    have heu : e ∈ ⋃ β : Set.Iio (sInf A), D.curves β.1 := by
      rw [← D.curves_limit hsInf_lt hlim]
      exact hmem
    obtain ⟨⟨β, hβ⟩, heβ⟩ := Set.mem_iUnion.mp heu
    exact notMem_of_lt_csInf' (s := A) hβ heβ
  have hpred_lt : D.birthCurve e < sInf A :=
    Ordinal.pred_lt_iff_not_isSuccPrelimit.mpr hnot_pre
  have hsucc : D.birthCurve e + 1 = sInf A := by
    rw [← Order.succ_eq_add_one]
    exact Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.mpr hnot_pre
  exact ⟨hpred_lt.trans hsInf_lt, hsucc.symm ▸ hmem, notMem_of_lt_csInf' (s := A) hpred_lt⟩

/-- The birth stage of every curve in `planarCurves` is a countable ordinal below $\omega_1$. -/
theorem birthCurve_lt_omega_one (D : PlanarSkolemDecomposition)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) :
    D.birthCurve e < ω₁ :=
  (D.birthCurve_spec he).1

/-- Every curve `e ∈ planarCurves` belongs to `D.curves (D.birthCurve e + 1)`. -/
theorem mem_curves_birthCurve_add_one (D : PlanarSkolemDecomposition)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) :
    e ∈ D.curves (D.birthCurve e + 1) :=
  (D.birthCurve_spec he).2.1

/-- No curve `e ∈ planarCurves` belongs to `D.curves (D.birthCurve e)`. -/
theorem notMem_curves_birthCurve (D : PlanarSkolemDecomposition)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) :
    e ∉ D.curves (D.birthCurve e) :=
  (D.birthCurve_spec he).2.2

/-- A curve `e ∈ planarCurves` belongs to `D.curves α` if and only if `D.birthCurve e < α`. -/
theorem mem_curves_iff_birthCurve_lt (D : PlanarSkolemDecomposition)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ planarCurves) {α : Ordinal.{0}} :
    e ∈ D.curves α ↔ D.birthCurve e < α := by
  constructor
  · intro heα
    by_contra hge
    have hle : α ≤ D.birthCurve e := le_of_not_gt hge
    exact D.notMem_curves_birthCurve he (D.curves_mono hle heα)
  · intro hlt
    exact D.curves_mono (Order.add_one_le_iff.mpr hlt) (D.mem_curves_birthCurve_add_one he)

/-- If `α < ω₁` and `e ∈ D.curves α`, then `D.birthCurve e < α`. -/
theorem birthCurve_lt_of_mem_curves (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {e : Set (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ D.curves α) :
    D.birthCurve e < α :=
  (D.mem_curves_iff_birthCurve_lt (D.curves_subset hα he)).mp he

/-- If `α < ω₁` and `e ∈ D.curves (α + 1) \ D.curves α`, then `D.birthCurve e = α`. -/
theorem birthCurve_eq_of_mem_succ_diff (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {e : Set (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ D.curves (α + 1) \ D.curves α) :
    D.birthCurve e = α := by
  have he_pl : e ∈ planarCurves := D.curves_subset (add_one_lt_omega_one hα) he.1
  have hle : D.birthCurve e ≤ α :=
    Order.le_of_lt_add_one ((D.mem_curves_iff_birthCurve_lt he_pl).mp he.1)
  have hge : α ≤ D.birthCurve e := by
    by_contra hlt
    exact he.2 ((D.mem_curves_iff_birthCurve_lt he_pl).mpr (lt_of_not_ge hlt))
  exact le_antisymm hle hge

/-- Characterization of membership in $\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$) for `e ∈ planarCurves` by `birthCurve`. -/
theorem mem_curves_succ_diff_iff_birthCurve_eq (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {e : Set (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ planarCurves) :
    e ∈ D.curves (α + 1) \ D.curves α ↔ D.birthCurve e = α := by
  constructor
  · exact D.birthCurve_eq_of_mem_succ_diff hα
  · rintro rfl
    exact ⟨D.mem_curves_birthCurve_add_one he, D.notMem_curves_birthCurve he⟩

/-! ### Geometric consequences of Skolem closure at countable stages -/

/-- If $x \in H_{\alpha+1} \setminus H_\alpha$ ($\alpha < \omega_1$), then at most one curve in
$\mathcal{E}_\alpha$ contains `x`. -/
theorem at_most_one_curve_of_mem_succ_diff (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points (α + 1) \ D.points α)
    {e₀ e₁ : Set (EuclideanSpace ℝ (Fin 2))}
    (he₀ : e₀ ∈ D.curves α) (he₁ : e₁ ∈ D.curves α)
    (hx₀ : x ∈ e₀) (hx₁ : x ∈ e₁) :
    e₀ = e₁ := by
  by_contra hne
  exact hx.2 (D.inter_subset_points hα he₀ he₁ hne ⟨hx₀, hx₁⟩)

/-- If `x` and `y` are antipodal on a circle $C \in \mathcal{E}_\alpha$ ($\alpha < \omega_1$) and
$x \in H_\alpha$, then $y \in H_\alpha$. -/
theorem antipodal_mem_points_of_areAntipodalOn (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ D.curves α)
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y)
    (hx : x ∈ D.points α) :
    y ∈ D.points α := by
  rw [h.eq_antipodalPoint]
  exact D.antipodal_mem_points hα h.isPlanarCircle hC hx h.left_mem

/-- If `x` and `y` are antipodal on `C` and both belong to $H_\alpha$ ($\alpha < \omega_1$), then
$C \in \mathcal{E}_\alpha$. -/
theorem circle_mem_curves_of_areAntipodalOn (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y)
    (hx : x ∈ D.points α) (hy : y ∈ D.points α) :
    C ∈ D.curves α := by
  rw [h.eq_thalesCircle]
  exact D.thalesCircle_mem_curves hα hx hy h.ne

/-- If `L` and `L'` are perpendicular planar lines meeting at a point $x \in H_\alpha$
($\alpha < \omega_1$) and $L \in \mathcal{E}_\alpha$, then $L' \in \mathcal{E}_\alpha$. -/
theorem perpLine_mem_curves_of_arePerpLines (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {L L' : Set (EuclideanSpace ℝ (Fin 2))} (h : ArePerpLines L L')
    (hL : L ∈ D.curves α) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points α) (hxL : x ∈ L) (hxL' : x ∈ L') :
    L' ∈ D.curves α := by
  rw [eq_perpLineThrough_of_arePerpLines h hxL']
  exact D.perpLine_mem_curves hα h.isPlanarLine_left hL hx hxL

/-- For any circle $C \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), any three points in $C \cap H_\alpha$ are not pairwise distinct. -/
theorem curves_succ_diff_circle_inter_le_two (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_mem : C ∈ D.curves (α + 1) \ D.curves α)
    (hC : IsPlanarCircle C) :
    ∀ x ∈ C ∩ D.points α, ∀ y ∈ C ∩ D.points α, ∀ z ∈ C ∩ D.points α,
      x = y ∨ x = z ∨ y = z := by
  intro x hx y hy z hz
  by_contra hne
  push Not at hne
  obtain ⟨hxy, hxz, hyz⟩ := hne
  have hnc := not_collinear_of_mem_circle hC hx.1 hy.1 hz.1 hxy hyz hxz
  have heq := eq_circumcircleOfTriple_of_mem hC hx.1 hy.1 hz.1 hxy hyz hxz
  exact hC_mem.2 (heq ▸ D.circumcircle_mem_curves hα hx.2 hy.2 hz.2 hnc)

private lemma circle_inter_finite_and_ncard_le_two (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_mem : C ∈ D.curves (α + 1) \ D.curves α)
    (hC : IsPlanarCircle C) :
    (C ∩ D.points α).Finite ∧ (C ∩ D.points α).ncard ≤ 2 := by
  by_cases hsub : (C ∩ D.points α).Subsingleton
  · refine ⟨hsub.finite, ?_⟩
    rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · rw [h0, Set.ncard_empty]
      decide
    · rw [hx, Set.ncard_singleton]
      decide
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
    have hsubset : C ∩ D.points α ⊆ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro z hz
      have htri := D.curves_succ_diff_circle_inter_le_two hα hC_mem hC a ha b hb z hz
      rcases htri with h | h | h
      · exact False.elim (hab h)
      · exact Set.mem_insert_iff.mpr (Or.inl h.symm)
      · exact Set.mem_insert_of_mem a (Set.mem_singleton_iff.mpr h.symm)
    have hfin : (C ∩ D.points α).Finite := (Set.toFinite ({a, b} : Set _)).subset hsubset
    refine ⟨hfin, ?_⟩
    exact (Set.ncard_le_ncard hsubset).trans (Set.ncard_pair hab).le

/-- For any circle $C \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), the intersection $C \cap H_\alpha$ is finite. -/
theorem curves_succ_diff_circle_inter_finite (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_mem : C ∈ D.curves (α + 1) \ D.curves α)
    (hC : IsPlanarCircle C) :
    (C ∩ D.points α).Finite :=
  (D.circle_inter_finite_and_ncard_le_two hα hC_mem hC).1

/-- For any circle $C \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), $|C \cap H_\alpha| \le 2$. -/
theorem ncard_curves_succ_diff_circle_inter_le_two (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC_mem : C ∈ D.curves (α + 1) \ D.curves α)
    (hC : IsPlanarCircle C) :
    (C ∩ D.points α).ncard ≤ 2 :=
  (D.circle_inter_finite_and_ncard_le_two hα hC_mem hC).2

/-- For any line $L \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), the intersection $L \cap H_\alpha$ contains at most one point. -/
theorem curves_succ_diff_line_inter_subsingleton (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL_mem : L ∈ D.curves (α + 1) \ D.curves α)
    (hL : IsPlanarLine L) :
    (L ∩ D.points α).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have heq := hL.eq_rulerLine_of_mem_of_mem_of_ne hxy hx.1 hy.1
  exact hL_mem.2 (heq ▸ D.rulerLine_mem_curves hα hx.2 hy.2 hxy)

/-- If $x \in H_{\alpha+1} \setminus H_\alpha$ ($\alpha < \omega_1$) lies on a planar line
$L \in \mathcal{E}_\alpha$, then the perpendicular line `perpLineThrough L x` belongs to
$\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$. -/
theorem perpLineThrough_mem_curves_succ_diff (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points (α + 1) \ D.points α)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L)
    (hL_mem : L ∈ D.curves α) (hxL : x ∈ L) :
    perpLineThrough L x ∈ D.curves (α + 1) \ D.curves α := by
  refine ⟨D.perpLine_mem_curves (add_one_lt_omega_one hα) hL
    (D.curves_mono le_self_add hL_mem) hx.1 hxL, ?_⟩
  intro hperp_mem
  have hne : L ≠ perpLineThrough L x := (arePerpLines_perpLineThrough hL x).ne
  exact hx.2 (D.inter_subset_points hα hL_mem hperp_mem hne ⟨hxL, mem_perpLineThrough_self L x⟩)

/-- If $x \in H_{\alpha+1} \setminus H_\alpha$ ($\alpha < \omega_1$) lies on a planar line
$L \in \mathcal{E}_\alpha$, then `(perpLineThrough L x) ∩ D.points α` has at most one point. -/
theorem perpLineThrough_inter_points_subsingleton (D : PlanarSkolemDecomposition)
    {α : Ordinal.{0}} (hα : α < ω₁) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.points (α + 1) \ D.points α)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L)
    (hL_mem : L ∈ D.curves α) (hxL : x ∈ L) :
    (perpLineThrough L x ∩ D.points α).Subsingleton :=
  D.curves_succ_diff_line_inter_subsingleton hα
    (D.perpLineThrough_mem_curves_succ_diff hα hx hL hL_mem hxL)
    (isPlanarLine_perpLineThrough hL x)

end PlanarSkolemDecomposition

end Papers.arxiv_2302_12215
