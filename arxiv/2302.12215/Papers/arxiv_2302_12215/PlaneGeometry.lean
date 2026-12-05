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

public import PaperLib.Geometry.Euclidean.RulerCompass.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Mathlib.Analysis.Real.Cardinality

/-!
# Planar Lines, Circles, Intersections, and Continuum Cardinalities

Planar lines, positive-radius circles, the family $\mathcal{E}$ of all planar lines and circles on
`EuclideanSpace ℝ (Fin 2)`, pairwise curve intersection finiteness and size bounds, and continuum
cardinality bounds for $\mathbb{R}^2$ and $\mathcal{E}$ supporting the Bursics--Komjáth coloring
construction (`arXiv:2302.12215v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2302_12215.IsPlanarLine`, `Papers.arxiv_2302_12215.isPlanarLine_def`,
  `Papers.arxiv_2302_12215.isPlanarLine_iff`,
  `Papers.arxiv_2302_12215.isPlanarLine_rulerLine`,
  `Papers.arxiv_2302_12215.IsPlanarLine.nonempty`,
  `Papers.arxiv_2302_12215.IsPlanarLine.exists_ne_mem`,
  `Papers.arxiv_2302_12215.IsPlanarLine.eq_rulerLine_of_mem_of_mem_of_ne`: non-degenerate lines
  in $\mathbb{R}^2$.
* `Papers.arxiv_2302_12215.IsPlanarCircle`, `Papers.arxiv_2302_12215.isPlanarCircle_def`,
  `Papers.arxiv_2302_12215.isPlanarCircle_iff`,
  `Papers.arxiv_2302_12215.isPlanarCircle_sphere`,
  `Papers.arxiv_2302_12215.isPlanarCircle_iff_compassCircle`,
  `Papers.arxiv_2302_12215.IsPlanarCircle.not_isPlanarLine`,
  `Papers.arxiv_2302_12215.eq_of_sphere_eq_of_radius_pos`,
  `Papers.arxiv_2302_12215.sphereOfCircle`, `Papers.arxiv_2302_12215.sphereOfCircle_spec`,
  `Papers.arxiv_2302_12215.sphereOfCircle_radius_pos`,
  `Papers.arxiv_2302_12215.coe_sphereOfCircle`,
  `Papers.arxiv_2302_12215.mem_sphereOfCircle_iff`,
  `Papers.arxiv_2302_12215.sphereOfCircle_eq`: positive-radius circles in $\mathbb{R}^2$ and
  canonical sphere extraction.
* `Papers.arxiv_2302_12215.planarCurves`, `Papers.arxiv_2302_12215.planarCurves_def`,
  `Papers.arxiv_2302_12215.mem_planarCurves_iff`,
  `Papers.arxiv_2302_12215.planarCurves_nonempty`: the family $\mathcal{E}$ of planar lines and
  circles.
* `Papers.arxiv_2302_12215.finite_inter_of_mem_planarCurves_ne`,
  `Papers.arxiv_2302_12215.ncard_inter_le_two_of_mem_planarCurves_ne`: intersection finiteness
  and size bound $|e_1 \cap e_2| \le 2$ for distinct curves $e_1 \neq e_2 \in \mathcal{E}$.
* `Papers.arxiv_2302_12215.mk_euclideanSpace_fin_two`,
  `Papers.arxiv_2302_12215.mk_planarCurves_le_continuum`: continuum cardinality of
  $\mathbb{R}^2$ and the upper bound $|\mathcal{E}| \le \mathfrak{c}$.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Family $\mathcal{E}$ of planar lines and circles and intersection properties used in condition
    (3): `IsPlanarLine`, `IsPlanarCircle`, `planarCurves`, `finite_inter_of_mem_planarCurves_ne`,
    `ncard_inter_le_two_of_mem_planarCurves_ne`.
  - Continuum cardinality estimates for $\mathbb{R}^2$ and $\mathcal{E}$ enabling the
    $\omega_1$-filtration under $\mathrm{CH}$: `mk_euclideanSpace_fin_two`,
    `mk_planarCurves_le_continuum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Metric Set
open scoped Real InnerProductSpace Cardinal

/-! ### Coordinate and sphere helpers -/

private lemma norm_planarPoint_sq (a b : ℝ) : ‖planarPoint a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hdist : ‖planarPoint a b‖ ^ 2 = dist (planarPoint a b) (planarPoint 0 0) ^ 2 := by
    have hz : planarPoint (0 : ℝ) 0 = 0 := by
      ext i
      fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]
    rw [hz, dist_zero_right]
  rw [hdist, dist_sq_eq]
  simp [planarPoint_apply_zero, planarPoint_apply_one]

private lemma dist_add_smul_planarPoint (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    dist (c + r • planarPoint a b) c = r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
  have hnorm : ‖planarPoint a b‖ = 1 := by
    have hsq : ‖planarPoint a b‖ ^ 2 = 1 := by rw [norm_planarPoint_sq, hab]
    nlinarith [norm_nonneg (planarPoint a b)]
  rw [hnorm, mul_one]

/-! ### Planar lines -/

section PlanarLines

/-- Predicate stating that `L` is a non-degenerate planar line in `EuclideanSpace ℝ (Fin 2)`. -/
def IsPlanarLine (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧ L = rulerLine p q

/-- Definitional unfolding of `IsPlanarLine`. -/
lemma isPlanarLine_def (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarLine L ↔ ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧ L = rulerLine p q := by
  rfl

/-- Characterization of `IsPlanarLine`. -/
@[simp, grind =]
lemma isPlanarLine_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarLine L ↔ ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧ L = rulerLine p q := by
  rfl

/-- The ruler line through two distinct points is a planar line. -/
lemma isPlanarLine_rulerLine {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    IsPlanarLine (rulerLine p q) :=
  ⟨p, q, hpq, rfl⟩

/-- Every planar line is nonempty. -/
lemma IsPlanarLine.nonempty {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L) :
    L.Nonempty := by
  obtain ⟨p, q, _, rfl⟩ := isPlanarLine_iff.mp hL
  exact ⟨p, left_mem_rulerLine p q⟩

/-- Every planar line contains two distinct points. -/
lemma IsPlanarLine.exists_ne_mem {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L) :
    ∃ p ∈ L, ∃ q ∈ L, p ≠ q := by
  obtain ⟨p, q, hpq, rfl⟩ := isPlanarLine_iff.mp hL
  exact ⟨p, left_mem_rulerLine p q, q, right_mem_rulerLine p q, hpq⟩

/-- Any two distinct points on a planar line determine the line via `rulerLine`. -/
theorem IsPlanarLine.eq_rulerLine_of_mem_of_mem_of_ne {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsPlanarLine L) {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (ha : a ∈ L)
    (hb : b ∈ L) : L = rulerLine a b := by
  obtain ⟨p, q, hpq, rfl⟩ := isPlanarLine_iff.mp hL
  exact (rulerLine_eq_of_mem_of_mem_of_ne hpq hab ha hb).symm

end PlanarLines

/-! ### Planar circles and sphere extraction -/

section PlanarCircles

/-- Predicate stating that `C` is a positive-radius circle in `EuclideanSpace ℝ (Fin 2)`. -/
def IsPlanarCircle (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)), 0 < s.radius ∧ C = (s : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsPlanarCircle`. -/
lemma isPlanarCircle_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarCircle C ↔
      ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
        0 < s.radius ∧ C = (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Characterization of `IsPlanarCircle`. -/
@[simp, grind =]
lemma isPlanarCircle_iff {C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCircle C ↔
      ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
        0 < s.radius ∧ C = (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- The underlying set of a sphere of positive radius is a planar circle. -/
lemma isPlanarCircle_sphere {s : Sphere (EuclideanSpace ℝ (Fin 2))} (hs : 0 < s.radius) :
    IsPlanarCircle (s : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨s, hs, rfl⟩

/-- A set in `EuclideanSpace ℝ (Fin 2)` is a planar circle if and only if it is a non-degenerate
compass circle. -/
theorem isPlanarCircle_iff_compassCircle {C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCircle C ↔
      ∃ c p : EuclideanSpace ℝ (Fin 2), c ≠ p ∧ C = compassCircle c p := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    let p : EuclideanSpace ℝ (Fin 2) := s.center + s.radius • planarPoint 1 0
    have hdist : dist p s.center = s.radius :=
      dist_add_smul_planarPoint s.center hs.le (by norm_num)
    have hne : s.center ≠ p := by
      intro h
      rw [← h, dist_self] at hdist
      exact hs.ne hdist
    refine ⟨s.center, p, hne, ?_⟩
    rw [compassCircle_def, dist_comm, hdist]
  · rintro ⟨c, p, hcp, rfl⟩
    exact ⟨⟨c, dist c p⟩, dist_pos.mpr hcp, compassCircle_def c p⟩

/-- No planar circle is a planar line. -/
theorem IsPlanarCircle.not_isPlanarLine {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPlanarCircle C) : ¬ IsPlanarLine C := by
  intro hL
  obtain ⟨c, p, _, hCp⟩ := isPlanarCircle_iff_compassCircle.mp hC
  obtain ⟨a, b, hab, hLab⟩ := isPlanarLine_iff.mp hL
  exact rulerLine_ne_compassCircle hab (hLab.symm.trans hCp)

/-- Two planar spheres with equal underlying sets and positive radius are equal as spheres. -/
theorem eq_of_sphere_eq_of_radius_pos {s₁ s₂ : Sphere (EuclideanSpace ℝ (Fin 2))}
    (h : (s₁ : Set (EuclideanSpace ℝ (Fin 2))) = (s₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hr : 0 < s₁.radius) : s₁ = s₂ := by
  by_contra hne
  let p₁ : EuclideanSpace ℝ (Fin 2) := s₁.center + s₁.radius • planarPoint 1 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := s₁.center + s₁.radius • planarPoint (-1) 0
  let p₃ : EuclideanSpace ℝ (Fin 2) := s₁.center + s₁.radius • planarPoint 0 1
  have hp₁s₁ : p₁ ∈ s₁ :=
    Sphere.mem_coe.mp
      (Metric.mem_sphere.mpr (dist_add_smul_planarPoint s₁.center hr.le (by norm_num)))
  have hp₂s₁ : p₂ ∈ s₁ :=
    Sphere.mem_coe.mp
      (Metric.mem_sphere.mpr (dist_add_smul_planarPoint s₁.center hr.le (by norm_num)))
  have hp₃s₁ : p₃ ∈ s₁ :=
    Sphere.mem_coe.mp
      (Metric.mem_sphere.mpr (dist_add_smul_planarPoint s₁.center hr.le (by norm_num)))
  have hp₁s₂ : p₁ ∈ s₂ := Sphere.mem_coe.mp (h ▸ Sphere.mem_coe.mpr hp₁s₁)
  have hp₂s₂ : p₂ ∈ s₂ := Sphere.mem_coe.mp (h ▸ Sphere.mem_coe.mpr hp₂s₁)
  have hp₃s₂ : p₃ ∈ s₂ := Sphere.mem_coe.mp (h ▸ Sphere.mem_coe.mpr hp₃s₁)
  have hp₁₂ : p₁ ≠ p₂ := by
    intro heq
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    simp only [p₁, p₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPoint_apply_zero] at h0
    linarith
  have hp₃₁ : p₃ ≠ p₁ := by
    intro heq
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    simp only [p₃, p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPoint_apply_zero] at h0
    linarith
  have hp₃₂ : p₃ ≠ p₂ := by
    intro heq
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    simp only [p₃, p₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPoint_apply_zero] at h0
    linarith
  have hdisj := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hne hp₁₂ hp₁s₁ hp₂s₁ hp₃s₁ hp₁s₂ hp₂s₂ hp₃s₂
  exact hdisj.elim hp₃₁ hp₃₂

/-- Canonical sphere representative of a planar circle (returning `⟨0, 0⟩` off `IsPlanarCircle`). -/
noncomputable def sphereOfCircle (C : Set (EuclideanSpace ℝ (Fin 2))) :
    Sphere (EuclideanSpace ℝ (Fin 2)) :=
  @dite _ (IsPlanarCircle C) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ ⟨0, 0⟩)

/-- Specification of `sphereOfCircle` on any planar circle. -/
theorem sphereOfCircle_spec {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C) :
    0 < (sphereOfCircle C).radius ∧
      C = ((sphereOfCircle C : Sphere (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  have hspec := hC.choose_spec
  rw [sphereOfCircle, dite_eq_left hC]
  exact hspec

/-- The canonical sphere of a planar circle has strictly positive radius. -/
lemma sphereOfCircle_radius_pos {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C) :
    0 < (sphereOfCircle C).radius :=
  (sphereOfCircle_spec hC).1

/-- The underlying point set of `sphereOfCircle C` equals `C` when `C` is a planar circle. -/
lemma coe_sphereOfCircle {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C) :
    ((sphereOfCircle C : Sphere (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = C :=
  (sphereOfCircle_spec hC).2.symm

/-- Membership in `sphereOfCircle C` agrees with membership in `C` when `C` is a planar circle. -/
lemma mem_sphereOfCircle_iff {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ sphereOfCircle C ↔ x ∈ C := by
  rw [← Sphere.mem_coe, coe_sphereOfCircle hC]

/-- If `C` equals the point set of a positive-radius sphere `s`, then `sphereOfCircle C = s`. -/
theorem sphereOfCircle_eq {C : Set (EuclideanSpace ℝ (Fin 2))}
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} (hs : 0 < s.radius)
    (hC : C = (s : Set (EuclideanSpace ℝ (Fin 2)))) :
    sphereOfCircle C = s := by
  have hcircle : IsPlanarCircle C := ⟨s, hs, hC⟩
  exact eq_of_sphere_eq_of_radius_pos ((coe_sphereOfCircle hcircle).trans hC)
    (sphereOfCircle_radius_pos hcircle)

end PlanarCircles

/-! ### Family of planar lines and circles -/

section PlanarCurves

/-- The family of all planar lines and planar circles in `EuclideanSpace ℝ (Fin 2)`. -/
def planarCurves : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {e | IsPlanarLine e ∨ IsPlanarCircle e}

/-- Definitional unfolding of `planarCurves`. -/
lemma planarCurves_def :
    planarCurves = {e | IsPlanarLine e ∨ IsPlanarCircle e} := by
  rfl

/-- Membership characterization for `planarCurves`. -/
@[simp, grind =]
lemma mem_planarCurves_iff {e : Set (EuclideanSpace ℝ (Fin 2))} :
    e ∈ planarCurves ↔ IsPlanarLine e ∨ IsPlanarCircle e := by
  rfl

/-- The family `planarCurves` is nonempty. -/
lemma planarCurves_nonempty : planarCurves.Nonempty := by
  refine ⟨rulerLine (planarPoint 0 0) (planarPoint 1 0), Or.inl ?_⟩
  refine isPlanarLine_rulerLine fun h ↦ ?_
  have h0 : (0 : ℝ) = 1 := (planarPoint_inj.mp h).1
  norm_num at h0

end PlanarCurves

/-! ### Intersection bounds for planar curves -/

section CurveIntersections

private lemma planarCurves_inter_bounds {e₁ e₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (he₁ : e₁ ∈ planarCurves) (he₂ : e₂ ∈ planarCurves) (hne : e₁ ≠ e₂) :
    (e₁ ∩ e₂).Finite ∧ (e₁ ∩ e₂).ncard ≤ 2 := by
  rcases mem_planarCurves_iff.mp he₁ with hL₁ | hC₁
  · obtain ⟨p₁, q₁, hpq₁, rfl⟩ := isPlanarLine_iff.mp hL₁
    rcases mem_planarCurves_iff.mp he₂ with hL₂ | hC₂
    · obtain ⟨p₂, q₂, hpq₂, rfl⟩ := isPlanarLine_iff.mp hL₂
      exact ⟨finite_rulerLine_inter_rulerLine hpq₁ hpq₂ hne,
        (ncard_rulerLine_inter_rulerLine_le_one hpq₁ hpq₂ hne).trans (by norm_num)⟩
    · obtain ⟨c₂, r₂, _, rfl⟩ := isPlanarCircle_iff_compassCircle.mp hC₂
      exact ⟨finite_rulerLine_inter_compassCircle hpq₁,
        ncard_rulerLine_inter_compassCircle_le_two hpq₁⟩
  · obtain ⟨c₁, r₁, hcr₁, rfl⟩ := isPlanarCircle_iff_compassCircle.mp hC₁
    rcases mem_planarCurves_iff.mp he₂ with hL₂ | hC₂
    · obtain ⟨p₂, q₂, hpq₂, rfl⟩ := isPlanarLine_iff.mp hL₂
      rw [Set.inter_comm]
      exact ⟨finite_rulerLine_inter_compassCircle hpq₂,
        ncard_rulerLine_inter_compassCircle_le_two hpq₂⟩
    · obtain ⟨c₂, r₂, hcr₂, rfl⟩ := isPlanarCircle_iff_compassCircle.mp hC₂
      exact ⟨finite_compassCircle_inter_compassCircle hcr₁ hcr₂ hne,
        ncard_compassCircle_inter_compassCircle_le_two hcr₁ hcr₂ hne⟩

/-- Two distinct curves in `planarCurves` intersect in a finite set. -/
theorem finite_inter_of_mem_planarCurves_ne {e₁ e₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (he₁ : e₁ ∈ planarCurves) (he₂ : e₂ ∈ planarCurves) (hne : e₁ ≠ e₂) :
    (e₁ ∩ e₂).Finite :=
  (planarCurves_inter_bounds he₁ he₂ hne).1

/-- Two distinct curves in `planarCurves` intersect in at most `2` points. -/
theorem ncard_inter_le_two_of_mem_planarCurves_ne {e₁ e₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (he₁ : e₁ ∈ planarCurves) (he₂ : e₂ ∈ planarCurves) (hne : e₁ ≠ e₂) :
    (e₁ ∩ e₂).ncard ≤ 2 :=
  (planarCurves_inter_bounds he₁ he₂ hne).2

end CurveIntersections

/-! ### Cardinality of the plane and of planar curves -/

section Cardinalities

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` has cardinality continuum. -/
theorem mk_euclideanSpace_fin_two :
    #(EuclideanSpace ℝ (Fin 2)) = Cardinal.continuum.{0} := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ ℝ × ℝ :=
    { toFun := fun p ↦ (p 0, p 1)
      invFun := fun q ↦ planarPoint q.1 q.2
      left_inv := fun p ↦ planarPoint_eta p
      right_inv := fun q ↦ by
        ext <;> simp [planarPoint_apply_zero, planarPoint_apply_one] }
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id,
    Cardinal.continuum_mul_self]

/-- The family `planarCurves` of planar lines and circles has cardinality at most the continuum. -/
theorem mk_planarCurves_le_continuum :
    #planarCurves ≤ Cardinal.continuum.{0} := by
  let P : Type := EuclideanSpace ℝ (Fin 2)
  let param : (P × P) ⊕ (P × P) → Set P
    | Sum.inl pq => rulerLine pq.1 pq.2
    | Sum.inr cp => compassCircle cp.1 cp.2
  have hsub : planarCurves ⊆ Set.range param := by
    intro e he
    rcases mem_planarCurves_iff.mp he with hL | hC
    · obtain ⟨p, q, _, rfl⟩ := isPlanarLine_iff.mp hL
      exact ⟨Sum.inl (p, q), rfl⟩
    · obtain ⟨c, p, _, rfl⟩ := isPlanarCircle_iff_compassCircle.mp hC
      exact ⟨Sum.inr (c, p), rfl⟩
  calc #planarCurves ≤ #(Set.range param) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #((P × P) ⊕ (P × P)) := Cardinal.mk_range_le
    _ = #P * #P + #P * #P := by
        rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    _ = Cardinal.continuum.{0} := by
        rw [mk_euclideanSpace_fin_two, Cardinal.continuum_mul_self, Cardinal.continuum_add_self]

end Cardinalities

end Papers.arxiv_2302_12215
