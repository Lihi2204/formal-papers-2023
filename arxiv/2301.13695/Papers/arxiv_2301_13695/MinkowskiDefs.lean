module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import PaperLib.Geometry.Convex.MinkowskiNorm

/-!
# Minkowski Gauge Minimum, Regular/Subregular Colorings, and Affine Invariance

Foundational definitions and invariance theorems for Minkowski normed spaces and unit-distance
graph colorings supporting the formalization of Panna Gehér, *Note on the chromatic number of
Minkowski planes: the regular polygon case* (`arXiv:2301.13695v1`):

* **Minkowski gauge minimum characterization**: minimum-homothety characterization of the
  Minkowski norm on `Convex.MinkowskiNormedSpace` (`minkowski_norm_pos_of_ne_zero`,
  `minkowski_mem_norm_smul`, `minkowski_norm_le_of_mem_smul`, `minkowski_isLeast_norm_pos_smul`,
  `minkowski_isGLB_norm_pos_smul`, `minkowski_norm_eq_sInf_pos_smul`) and half-scaling closure
  (`body_half_smul`, `body_mem_half_smul_iff`, `minkowski_mem_half_smul_iff`).
* **Regular and subregular colorings**: translate-congruent colorings (`IsRegularColoring`),
  translate-covered colorings (`IsSubregularColoring`), and witness-bundled subregular
  decompositions (`IsSubregularBy`) with API lemmas.
* **Linear and isometric invariance**: transfer of Minkowski norms across continuous linear
  equivalences (`isometryEquivOfLinearEquiv`), unit-distance graph isomorphisms
  (`unitDistGraphIsoOfIsometryEquiv`), and transfer of regular colorings and chromatic numbers
  (`IsRegularColoring.comp_isometryEquiv`, `exists_regularColoring_iff_of_linearEquiv`,
  `chromaticNumber_minkowskiNormedSpace_eq_of_linearEquiv`,
  `colorable_minkowskiNormedSpace_iff_of_linearEquiv`).

## Main declarations

* `body_smul_of_pos`, `body_mem_smul_iff_gauge_le`, `body_half_smul`, `body_mem_half_smul_iff`,
  `minkowski_norm_pos_of_ne_zero`, `minkowski_mem_norm_smul`, `minkowski_norm_le_of_mem_smul`,
  `minkowski_isLeast_norm_pos_smul`, `minkowski_isGLB_norm_pos_smul`,
  `minkowski_norm_eq_sInf_pos_smul`, `minkowski_mem_half_smul_iff`.
* `IsRegularColoring`, `isRegularColoring_iff`, `IsRegularColoring.exists_shift`,
  `IsRegularColoring.exists_shift_zero`, `IsRegularColoring.nonempty_colorClass`.
* `IsSubregularColoring`, `isSubregularColoring_iff`, `IsSubregularBy`, `isSubregularBy_iff`,
  `IsSubregularColoring.exists_isSubregularBy`, `IsSubregularColoring.exists_isSubregularBy_zero`.
* `gauge_image_linearEquiv`, `linearIsometryEquivOfLinearEquiv`, `isometryEquivOfLinearEquiv`,
  `unitDistGraphIsoOfIsometryEquiv`, `chromaticNumber_unitDistGraph_eq_of_isometryEquiv`,
  `IsRegularColoring.comp_isometryEquiv`, `exists_regularColoring_iff_of_linearEquiv`,
  `chromaticNumber_minkowskiNormedSpace_eq_of_linearEquiv`,
  `colorable_minkowskiNormedSpace_iff_of_linearEquiv`.

## Source correspondence

* `szines.tex`: Section 1 (Minkowski norm definition, affine
  invariance, regular coloring definition), Section 4 (subregular coloring definition).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph
open scoped Pointwise

/-! ### Minkowski Norm Minimum Characterization and Half-Scaling -/

section CenteredBodyScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Scaling a centered symmetric convex body `K` by a positive scalar `r > 0` yields a centered
symmetric convex body `r • K`. -/
theorem body_smul_of_pos (hK : IsCenteredSymmetricConvexBody K) {r : ℝ} (hr : 0 < r) :
    IsCenteredSymmetricConvexBody (r • K) := by
  let e : E ≃L[ℝ] E :=
    { toFun := fun x ↦ r • x
      map_add' := fun x y ↦ smul_add r x y
      map_smul' := fun a x ↦ smul_comm r a x
      invFun := fun x ↦ r⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hr.ne' x
      right_inv := fun x ↦ smul_inv_smul₀ hr.ne' x
      continuous_toFun := continuous_const_smul r
      continuous_invFun := continuous_const_smul r⁻¹ }
  have himg : r • K = e '' K := rfl
  rw [himg]
  exact hK.image_continuousLinearEquiv e

/-- Membership in `r • K` (`0 < r`) is equivalent to `gauge K x ≤ r`. -/
theorem body_mem_smul_iff_gauge_le (hK : IsCenteredSymmetricConvexBody K) {r : ℝ} (hr : 0 < r)
    {x : E} : x ∈ r • K ↔ gauge K x ≤ r := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', hK.mem_iff_gauge_le_one, hK.gauge_smul,
    abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]

/-- Half of a centered symmetric convex body `K` is again a centered symmetric convex body. -/
theorem body_half_smul (hK : IsCenteredSymmetricConvexBody K) :
    IsCenteredSymmetricConvexBody ((1 / 2 : ℝ) • K) :=
  body_smul_of_pos hK (by positivity)

/-- A point `x` belongs to `(1 / 2 : ℝ) • K` iff `gauge K x ≤ 1 / 2`. -/
theorem body_mem_half_smul_iff (hK : IsCenteredSymmetricConvexBody K) {x : E} :
    x ∈ (1 / 2 : ℝ) • K ↔ gauge K x ≤ 1 / 2 :=
  body_mem_smul_iff_gauge_le hK (by positivity)

variable {hK : IsCenteredSymmetricConvexBody K}

/-- Every nonzero element of `MinkowskiNormedSpace K hK` has strictly positive norm. -/
theorem minkowski_norm_pos_of_ne_zero {x : MinkowskiNormedSpace K hK} (hx : x ≠ 0) : 0 < ‖x‖ :=
  norm_pos_iff.mpr hx

/-- Every element `x : MinkowskiNormedSpace K hK` satisfies `x.ofMinkowski ∈ ‖x‖ • K`. -/
theorem minkowski_mem_norm_smul (x : MinkowskiNormedSpace K hK) : x.ofMinkowski ∈ ‖x‖ • K := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, MinkowskiNormedSpace.ofMinkowski_zero, Set.zero_smul_set hK.nonempty]
    exact Set.mem_singleton 0
  · have hpos : 0 < ‖x‖ := minkowski_norm_pos_of_ne_zero hx
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', hK.mem_iff_gauge_le_one, hK.gauge_smul,
      abs_of_pos (inv_pos.mpr hpos), ← MinkowskiNormedSpace.norm_eq_gauge x,
      inv_mul_cancel₀ hpos.ne']

/-- If `0 ≤ r` and `x.ofMinkowski ∈ r • K`, then `‖x‖ ≤ r`. -/
theorem minkowski_norm_le_of_mem_smul {x : MinkowskiNormedSpace K hK} {r : ℝ} (hr : 0 ≤ r)
    (hx : x.ofMinkowski ∈ r • K) : ‖x‖ ≤ r := by
  rw [MinkowskiNormedSpace.norm_eq_gauge]
  exact gauge_le_of_mem hr hx

/-- For `x ≠ 0`, `‖x‖` is the minimum of `{r : ℝ | 0 < r ∧ x.ofMinkowski ∈ r • K}`. -/
theorem minkowski_isLeast_norm_pos_smul {x : MinkowskiNormedSpace K hK} (hx : x ≠ 0) :
    IsLeast {r : ℝ | 0 < r ∧ x.ofMinkowski ∈ r • K} ‖x‖ :=
  ⟨⟨minkowski_norm_pos_of_ne_zero hx, minkowski_mem_norm_smul x⟩,
    fun _ ⟨hr, hmem⟩ ↦ minkowski_norm_le_of_mem_smul hr.le hmem⟩

/-- For `x ≠ 0`, `‖x‖` is the greatest lower bound of `{r : ℝ | 0 < r ∧ x.ofMinkowski ∈ r • K}`.
-/
theorem minkowski_isGLB_norm_pos_smul {x : MinkowskiNormedSpace K hK} (hx : x ≠ 0) :
    IsGLB {r : ℝ | 0 < r ∧ x.ofMinkowski ∈ r • K} ‖x‖ :=
  (minkowski_isLeast_norm_pos_smul hx).isGLB

/-- The Minkowski norm `‖x‖` equals `sInf {r : ℝ | 0 < r ∧ x.ofMinkowski ∈ r • K}`. -/
theorem minkowski_norm_eq_sInf_pos_smul (x : MinkowskiNormedSpace K hK) :
    ‖x‖ = sInf {r : ℝ | 0 < r ∧ x.ofMinkowski ∈ r • K} := by
  rw [MinkowskiNormedSpace.norm_eq_gauge, gauge_def]
  rfl

/-- Membership of `x.ofMinkowski` in `(1 / 2 : ℝ) • K` is equivalent to `‖x‖ ≤ 1 / 2`. -/
theorem minkowski_mem_half_smul_iff (x : MinkowskiNormedSpace K hK) :
    x.ofMinkowski ∈ (1 / 2 : ℝ) • K ↔ ‖x‖ ≤ 1 / 2 := by
  rw [body_mem_half_smul_iff hK, MinkowskiNormedSpace.norm_eq_gauge]

end CenteredBodyScaling

/-! ### Regular and Subregular Colorings -/

section RegularColoring

variable {E : Type*} [AddCommGroup E] {k : ℕ}

/-- A coloring `c : E → Fin k` is **regular** if every color class `{x | c x = i}` is a translate
of the `0`-th color class `{x | c x = 0}`. -/
def IsRegularColoring (c : E → Fin k) : Prop :=
  ∀ i : Fin k, ∃ v : E, {x : E | c x = i} = (fun x ↦ x + v) '' {x : E | c x = ⟨0, i.pos⟩}

/-- Definitional unfolding of `IsRegularColoring`. -/
theorem isRegularColoring_def (c : E → Fin k) :
    IsRegularColoring c ↔
      ∀ i : Fin k, ∃ v : E, {x : E | c x = i} = (fun x ↦ x + v) '' {x : E | c x = ⟨0, i.pos⟩} :=
  Iff.rfl

/-- Characterization of `IsRegularColoring`. -/
@[simp, grind =]
theorem isRegularColoring_iff (c : E → Fin k) :
    IsRegularColoring c ↔
      ∀ i : Fin k, ∃ v : E, {x : E | c x = i} = (fun x ↦ x + v) '' {x : E | c x = ⟨0, i.pos⟩} :=
  Iff.rfl

/-- Characterization of `IsRegularColoring` when `[NeZero k]`. -/
theorem isRegularColoring_iff_zero [NeZero k] (c : E → Fin k) :
    IsRegularColoring c ↔
      ∀ i : Fin k, ∃ v : E, {x : E | c x = i} = (fun x ↦ x + v) '' {x : E | c x = 0} :=
  Iff.rfl

/-- A regular coloring `c : E → Fin k` admits a family of shift vectors `v : Fin k → E` realizing
each color class as a translate of color class `0`. -/
theorem IsRegularColoring.exists_shift {c : E → Fin k} (hc : IsRegularColoring c) :
    ∃ v : Fin k → E,
      ∀ i : Fin k, {x : E | c x = i} = (fun x ↦ x + v i) '' {x : E | c x = ⟨0, i.pos⟩} :=
  ⟨fun i ↦ (hc i).choose, fun i ↦ (hc i).choose_spec⟩

/-- When `[NeZero k]`, a regular coloring `c : E → Fin k` admits shift vectors `v : Fin k → E`
with `v 0 = 0` realizing each color class as a translate of color class `0`. -/
theorem IsRegularColoring.exists_shift_zero [NeZero k] {c : E → Fin k} (hc : IsRegularColoring c) :
    ∃ v : Fin k → E, v 0 = 0 ∧
      ∀ i : Fin k, {x : E | c x = i} = (fun x ↦ x + v i) '' {x : E | c x = 0} := by
  classical
  refine ⟨fun i ↦ if i = 0 then 0 else (hc i).choose, by simp, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi
    simp
  · simp only [hi, ↓reduceIte]
    exact (hc i).choose_spec

/-- Every color class of a regular coloring on a nonempty group `E` is nonempty. -/
theorem IsRegularColoring.nonempty_colorClass [Nonempty E] {c : E → Fin k}
    (hc : IsRegularColoring c) (i : Fin k) : {x : E | c x = i}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨v₀, hv₀⟩ := hc (c x₀)
  have hx₀ : x₀ ∈ (fun x ↦ x + v₀) '' {x : E | c x = ⟨0, (c x₀).pos⟩} := by
    rw [← hv₀]
    rfl
  obtain ⟨y, hy, -⟩ := hx₀
  obtain ⟨v₁, hv₁⟩ := hc i
  refine ⟨y + v₁, ?_⟩
  rw [hv₁]
  exact ⟨y, hy, rfl⟩

/-- A coloring `c : E → Fin k` is **subregular** if every color class `{x | c x = i}` is contained
in a translate of the `0`-th color class `{x | c x = 0}`. -/
def IsSubregularColoring (c : E → Fin k) : Prop :=
  ∀ i : Fin k, ∃ v : E, {x : E | c x = i} ⊆ (fun x ↦ x + v) '' {x : E | c x = ⟨0, i.pos⟩}

/-- Definitional unfolding of `IsSubregularColoring`. -/
theorem isSubregularColoring_def (c : E → Fin k) :
    IsSubregularColoring c ↔
      ∀ i : Fin k, ∃ v : E, {x : E | c x = i} ⊆ (fun x ↦ x + v) '' {x : E | c x = ⟨0, i.pos⟩} :=
  Iff.rfl

/-- Characterization of `IsSubregularColoring`. -/
@[simp, grind =]
theorem isSubregularColoring_iff (c : E → Fin k) :
    IsSubregularColoring c ↔
      ∀ i : Fin k, ∃ v : E, {x : E | c x = i} ⊆ (fun x ↦ x + v) '' {x : E | c x = ⟨0, i.pos⟩} :=
  Iff.rfl

/-- Every regular coloring is subregular. -/
theorem IsRegularColoring.isSubregularColoring {c : E → Fin k} (hc : IsRegularColoring c) :
    IsSubregularColoring c := fun i ↦
  let ⟨v, hv⟩ := hc i
  ⟨v, hv.subset⟩

end RegularColoring

section SubregularBy

variable {E : Type*} [MetricSpace E] [AddCommGroup E] {k : ℕ}

/-- A coloring `c : E → Fin k` is **subregular by `(S, v)`** if `S` avoids unit distance in `E`
and each color class `{x | c x = i}` is contained in the translate `(· + v i) '' S`. -/
def IsSubregularBy (c : E → Fin k) (S : Set E) (v : Fin k → E) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, Dist.dist x y ≠ 1) ∧
    ∀ i : Fin k, {x : E | c x = i} ⊆ (fun x ↦ x + v i) '' S

/-- Definitional unfolding of `IsSubregularBy`. -/
theorem isSubregularBy_def (c : E → Fin k) (S : Set E) (v : Fin k → E) :
    IsSubregularBy c S v ↔
      (∀ x ∈ S, ∀ y ∈ S, Dist.dist x y ≠ 1) ∧
        ∀ i : Fin k, {x : E | c x = i} ⊆ (fun x ↦ x + v i) '' S :=
  Iff.rfl

/-- Characterization of `IsSubregularBy`. -/
@[simp, grind =]
theorem isSubregularBy_iff (c : E → Fin k) (S : Set E) (v : Fin k → E) :
    IsSubregularBy c S v ↔
      (∀ x ∈ S, ∀ y ∈ S, Dist.dist x y ≠ 1) ∧
        ∀ i : Fin k, {x : E | c x = i} ⊆ (fun x ↦ x + v i) '' S :=
  Iff.rfl

/-- Any subregular proper `k`-coloring of `unitDistGraph E` satisfies `IsSubregularBy` for a
unit-distance-avoiding set `S` and shift family `v : Fin k → E`. -/
theorem IsSubregularColoring.exists_isSubregularBy {c : (unitDistGraph E).Coloring (Fin k)}
    (hc : IsSubregularColoring (c : E → Fin k)) :
    ∃ (S : Set E) (v : Fin k → E), IsSubregularBy c S v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨∅, Fin.elim0, fun _ hx ↦ hx.elim, fun i ↦ i.elim0⟩
  · refine ⟨{x : E | c x = ⟨0, hk⟩}, fun i ↦ (hc i).choose, ?_, fun i ↦ (hc i).choose_spec⟩
    intro x hx y hy hd
    exact c.valid (unitDistGraph_adj.mpr hd) (hx.trans hy.symm)

/-- When `[NeZero k]`, any subregular proper `k`-coloring of `unitDistGraph E` satisfies
`IsSubregularBy` with `S = {x : E | c x = 0}` and `v 0 = 0`. -/
theorem IsSubregularColoring.exists_isSubregularBy_zero [NeZero k]
    {c : (unitDistGraph E).Coloring (Fin k)} (hc : IsSubregularColoring (c : E → Fin k)) :
    ∃ v : Fin k → E, v 0 = 0 ∧ IsSubregularBy c {x : E | c x = 0} v := by
  classical
  refine ⟨fun i ↦ if i = 0 then 0 else (hc i).choose, by simp, ?_, fun i ↦ ?_⟩
  · intro x hx y hy hd
    exact c.valid (unitDistGraph_adj.mpr hd) (hx.trans hy.symm)
  · by_cases hi : i = 0
    · subst hi
      simp
    · simpa [hi] using (hc i).choose_spec

end SubregularBy

/-! ### Linear Equivalence and Isometric Invariance -/

section LinearEquivIso

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Minkowski gauge of `e '' K` at `e x` equals the Minkowski gauge of `K` at `x` for any
linear equivalence `e : E ≃ₗ[ℝ] F`. -/
theorem gauge_image_linearEquiv (e : E ≃ₗ[ℝ] F) (K : Set E) (x : E) :
    gauge (e '' K) (e x) = gauge K x := by
  rw [gauge_def, gauge_def]
  congr 1
  ext r
  refine and_congr_right fun hr ↦ ?_
  have himg : r • (e '' K) = e '' (r • K) := by
    ext y
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨r • w, Set.smul_mem_smul_set hw, map_smul e r w⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨e w, ⟨w, hw, rfl⟩, (map_smul e r w).symm⟩
  rw [himg, e.injective.mem_set_image]

/-- A continuous linear equivalence `e : E ≃L[ℝ] F` mapping `K₁` onto `K₂` induces a linear
isometric equivalence `MinkowskiNormedSpace K₁ hK₁ ≃ₗᵢ[ℝ] MinkowskiNormedSpace K₂ hK₂`. -/
noncomputable def linearIsometryEquivOfLinearEquiv (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁) :
    MinkowskiNormedSpace K₁ hK₁ ≃ₗᵢ[ℝ] MinkowskiNormedSpace K₂ hK₂ where
  toFun x := MinkowskiNormedSpace.toMinkowski K₂ hK₂ (e x.ofMinkowski)
  invFun y := MinkowskiNormedSpace.toMinkowski K₁ hK₁ (e.symm y.ofMinkowski)
  map_add' x y := by simp
  map_smul' r x := by simp
  left_inv x := by simp
  right_inv y := by simp
  norm_map' x := by
    change gauge K₂ (e x.ofMinkowski) = gauge K₁ x.ofMinkowski
    rw [hK]
    exact gauge_image_linearEquiv e.toLinearEquiv K₁ x.ofMinkowski

/-- Evaluation of `linearIsometryEquivOfLinearEquiv`. -/
@[simp, grind =]
theorem linearIsometryEquivOfLinearEquiv_apply (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (x : MinkowskiNormedSpace K₁ hK₁) :
    linearIsometryEquivOfLinearEquiv e hK x =
      MinkowskiNormedSpace.toMinkowski K₂ hK₂ (e x.ofMinkowski) := by rfl

/-- Evaluation of `(linearIsometryEquivOfLinearEquiv e hK).symm`. -/
@[simp, grind =]
theorem linearIsometryEquivOfLinearEquiv_symm_apply (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (y : MinkowskiNormedSpace K₂ hK₂) :
    (linearIsometryEquivOfLinearEquiv e hK).symm y =
      MinkowskiNormedSpace.toMinkowski K₁ hK₁ (e.symm y.ofMinkowski) := by rfl

/-- A continuous linear equivalence `e : E ≃L[ℝ] F` mapping `K₁` onto `K₂` induces an isometric
equivalence `MinkowskiNormedSpace K₁ hK₁ ≃ᵢ MinkowskiNormedSpace K₂ hK₂` that is also linear. -/
noncomputable def isometryEquivOfLinearEquiv (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁) :
    MinkowskiNormedSpace K₁ hK₁ ≃ᵢ MinkowskiNormedSpace K₂ hK₂ :=
  (linearIsometryEquivOfLinearEquiv e hK).toIsometryEquiv

/-- Evaluation of `isometryEquivOfLinearEquiv`. -/
@[simp, grind =]
theorem isometryEquivOfLinearEquiv_apply (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (x : MinkowskiNormedSpace K₁ hK₁) :
    isometryEquivOfLinearEquiv e hK x =
      MinkowskiNormedSpace.toMinkowski K₂ hK₂ (e x.ofMinkowski) := by rfl

/-- Evaluation of the inverse `(isometryEquivOfLinearEquiv e hK).symm`. -/
@[simp, grind =]
theorem isometryEquivOfLinearEquiv_symm_apply (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (y : MinkowskiNormedSpace K₂ hK₂) :
    (isometryEquivOfLinearEquiv e hK).symm y =
      MinkowskiNormedSpace.toMinkowski K₁ hK₁ (e.symm y.ofMinkowski) := by rfl

/-- `isometryEquivOfLinearEquiv` preserves addition. -/
theorem isometryEquivOfLinearEquiv_map_add (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (x y : MinkowskiNormedSpace K₁ hK₁) :
    isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK (x + y) =
      isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK x +
        isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK y := by
  ext
  simp

/-- `isometryEquivOfLinearEquiv` preserves `0`. -/
theorem isometryEquivOfLinearEquiv_map_zero (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁) :
    isometryEquivOfLinearEquiv (hK₁ := hK₁) (hK₂ := hK₂) e hK 0 = 0 := by
  ext
  simp

/-- `isometryEquivOfLinearEquiv` preserves negation. -/
theorem isometryEquivOfLinearEquiv_map_neg (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (x : MinkowskiNormedSpace K₁ hK₁) :
    isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK (-x) =
      -isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK x := by
  ext
  simp

/-- `isometryEquivOfLinearEquiv` preserves scalar multiplication by `ℝ`. -/
theorem isometryEquivOfLinearEquiv_map_smul (e : E ≃L[ℝ] F)
    {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁)
    (r : ℝ) (x : MinkowskiNormedSpace K₁ hK₁) :
    isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK (r • x) =
      r • isometryEquivOfLinearEquiv (hK₂ := hK₂) e hK x := by
  ext
  simp

end LinearEquivIso

section UnitDistIsometry

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- An isometric equivalence `e : E ≃ᵢ F` induces a graph isomorphism
`unitDistGraph E ≃g unitDistGraph F`. -/
def unitDistGraphIsoOfIsometryEquiv (e : E ≃ᵢ F) : unitDistGraph E ≃g unitDistGraph F where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by simp [unitDistGraph_adj, e.dist_eq]

/-- Forward evaluation of `unitDistGraphIsoOfIsometryEquiv`. -/
@[simp, grind =]
theorem unitDistGraphIsoOfIsometryEquiv_apply (e : E ≃ᵢ F) (x : E) :
    unitDistGraphIsoOfIsometryEquiv e x = e x := by rfl

/-- Inverse evaluation of `unitDistGraphIsoOfIsometryEquiv`. -/
@[simp, grind =]
theorem unitDistGraphIsoOfIsometryEquiv_symm_apply (e : E ≃ᵢ F) (y : F) :
    (unitDistGraphIsoOfIsometryEquiv e).symm y = e.symm y := by rfl

/-- Isometric metric spaces have equal unit-distance graph chromatic numbers. -/
theorem chromaticNumber_unitDistGraph_eq_of_isometryEquiv (e : E ≃ᵢ F) :
    (unitDistGraph E).chromaticNumber = (unitDistGraph F).chromaticNumber :=
  chromaticNumber_congr (unitDistGraphIsoOfIsometryEquiv e)

end UnitDistIsometry

section RegularTransfer

/-- Precomposition with an additive isometric equivalence preserves `IsRegularColoring`. -/
theorem IsRegularColoring.comp_isometryEquiv {E F : Type*} [MetricSpace E] [AddCommGroup E]
    [MetricSpace F] [AddCommGroup F] {k : ℕ} {c : F → Fin k} (hc : IsRegularColoring c)
    (e : E ≃ᵢ F) (hadd : ∀ x y : E, e (x + y) = e x + e y) :
    IsRegularColoring (c ∘ e) := by
  intro i
  obtain ⟨v, hv⟩ := hc i
  refine ⟨e.symm v, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_image]
  constructor
  · intro hcx
    have hex : e x ∈ {y : F | c y = i} := hcx
    rw [hv] at hex
    obtain ⟨y, hy, hyx⟩ := hex
    refine ⟨e.symm y, ?_, ?_⟩
    · simpa using hy
    · apply e.injective
      dsimp only at hyx
      rw [hadd, e.apply_symm_apply, e.apply_symm_apply, hyx]
  · rintro ⟨z, hz, rfl⟩
    have hez : e z + v ∈ (fun y ↦ y + v) '' {y : F | c y = ⟨0, i.pos⟩} := ⟨e z, hz, rfl⟩
    rw [← hv] at hez
    change c (e (z + e.symm v)) = i
    rwa [hadd, e.apply_symm_apply]

/-- Transfer of proper regular `m`-colorings across a continuous linear equivalence
`e : E ≃L[ℝ] F` mapping `K₁` onto `K₂`. -/
theorem exists_regularColoring_iff_of_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁) (m : ℕ) :
    (∃ c : (unitDistGraph (MinkowskiNormedSpace K₁ hK₁)).Coloring (Fin m),
        IsRegularColoring (c : MinkowskiNormedSpace K₁ hK₁ → Fin m)) ↔
      (∃ c : (unitDistGraph (MinkowskiNormedSpace K₂ hK₂)).Coloring (Fin m),
        IsRegularColoring (c : MinkowskiNormedSpace K₂ hK₂ → Fin m)) := by
  have hK' : K₁ = e.symm '' K₂ := by
    rw [hK]
    ext x
    simp
  let iso := isometryEquivOfLinearEquiv (hK₁ := hK₁) (hK₂ := hK₂) e hK
  let iso' := isometryEquivOfLinearEquiv (hK₁ := hK₂) (hK₂ := hK₁) e.symm hK'
  let giso := unitDistGraphIsoOfIsometryEquiv iso
  let giso' := unitDistGraphIsoOfIsometryEquiv iso'
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨coloringCongr giso (Equiv.refl (Fin m)) c, ?_⟩
    change IsRegularColoring (c ∘ iso.symm)
    exact hc.comp_isometryEquiv iso.symm (fun x y ↦ MinkowskiNormedSpace.ext <| by simp [iso])
  · rintro ⟨c, hc⟩
    refine ⟨coloringCongr giso' (Equiv.refl (Fin m)) c, ?_⟩
    change IsRegularColoring (c ∘ iso'.symm)
    exact hc.comp_isometryEquiv iso'.symm (fun x y ↦ MinkowskiNormedSpace.ext <| by simp [iso'])

/-- Continuous linear equivalences preserve the chromatic number of `unitDistGraph` on
`MinkowskiNormedSpace`. -/
theorem chromaticNumber_minkowskiNormedSpace_eq_of_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁) :
    (unitDistGraph (MinkowskiNormedSpace K₁ hK₁)).chromaticNumber =
      (unitDistGraph (MinkowskiNormedSpace K₂ hK₂)).chromaticNumber :=
  chromaticNumber_unitDistGraph_eq_of_isometryEquiv
    (isometryEquivOfLinearEquiv (hK₁ := hK₁) (hK₂ := hK₂) e hK)

/-- Continuous linear equivalences preserve `m`-colorability of `unitDistGraph` on
`MinkowskiNormedSpace`. -/
theorem colorable_minkowskiNormedSpace_iff_of_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {K₁ : Set E} {hK₁ : IsCenteredSymmetricConvexBody K₁}
    {K₂ : Set F} {hK₂ : IsCenteredSymmetricConvexBody K₂} (hK : K₂ = e '' K₁) (m : ℕ) :
    (unitDistGraph (MinkowskiNormedSpace K₁ hK₁)).Colorable m ↔
      (unitDistGraph (MinkowskiNormedSpace K₂ hK₂)).Colorable m :=
  colorable_congr <| unitDistGraphIsoOfIsometryEquiv <|
    isometryEquivOfLinearEquiv (hK₁ := hK₁) (hK₂ := hK₂) e hK

end RegularTransfer

end Papers.arxiv_2301_13695
