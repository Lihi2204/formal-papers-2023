module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Papers.arxiv_2303_03210.InvertedTriangle

import Mathlib.Analysis.Convex.Topology

/-!
# Directional Boundary Distance and the Convex-Domain Minkowski Gauge Bridge

This module formalizes Section 1 (`\section{Introduction}`) of Stefan Gerdjikov
and Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$*
(`arXiv:2303.03210v1`), over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Directional boundary distance and seminorm unit balls**:
   `directionalDist 𝕜 D z v` defines
   $\sup \{r \ge 0 \mid \forall c,\, ‖c‖ < r \implies z + c • v \in D\}$, agreeing with the
   positive-radius supremum whenever `z ∈ interior D` and `{z + c • v | c : 𝕜}` leaves `D`, and
   equaling `(f v)⁻¹` (`f v ≠ 0`) on sets between open and closed `f`-unit balls.
2. **General convex-domain Minkowski gauge construction**:
   For `Convex ℝ D` and `z ∈ interior D`, `balancedCore 𝕜 D z` is balanced, convex, open, and
   `ℝ`-absorbent; its `gaugeSeminorm` defines `domainSeminorm 𝕜 hconv hz : Seminorm 𝕜 V` with
   `directionalDist 𝕜 D z v = (domainSeminorm 𝕜 hconv hz v)⁻¹` (`f v ≠ 0`) and
   `domainSeminorm 𝕜 hconv hz v = 0 ↔ ∀ c : 𝕜, z + c • v ∈ D` (hence definite iff `D` contains no
   `𝕜`-line through `z`, and in particular whenever `Bornology.IsBounded D`).
3. **Sharp $(2^n - 1)$ directional-distance estimates**:
   On any convex domain `D` (`Convex ℝ D`, `z ∈ interior D`) containing no `𝕜`-line through `z`
   (including every bounded convex domain), greedy $d_D$-maximal and $d_D$-minimal orthonormal
   bases correspond reciprocally to `domainSeminorm`-minimal and `domainSeminorm`-maximal bases,
   exist in finite dimension, and satisfy `\label{eq_basic}` with sharp upper constant `2 ^ n - 1`.

## Main declarations

* `directionalDist`, `directionalDist_eq_sSup_pos`, `directionalDist_eq_inv_of_subset`,
  `directionalDist_closedBall_eq_inv`, `directionalDist_openBall_eq_inv`.
* `balancedCore`, `balanced_balancedCore`, `convex_balancedCore`, `isOpen_balancedCore`,
  `absorbent_balancedCore`, `domainSeminorm`, `domainSeminorm_lt_one_iff`,
  `directionalDist_eq_inv_domainSeminorm`, `domainSeminorm_eq_zero_iff`,
  `domainSeminorm_eq_zero_imp_iff_no_line`, `eq_zero_of_domainSeminorm_eq_zero_of_isBounded`.
* `isMinimalBasis_domainSeminorm_iff_directionalDist_ge`,
  `isMaximalBasis_domainSeminorm_iff_directionalDist_le`, `exists_directionalDist_maximal_basis`,
  `exists_directionalDist_minimal_basis`,
  `directionalDist_bounds_of_directionalDist_ge_of_no_line`,
  `directionalDist_bounds_of_directionalDist_le_of_no_line`,
  `directionalDist_bounds_of_directionalDist_ge_of_isBounded`,
  `directionalDist_bounds_of_directionalDist_le_of_isBounded`, and unit-ball specializations.

## Source correspondence

* `main.tex` (`\section{Introduction}`, lines 108–187).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2303_03210

/-! ### 1. Directional boundary distance and seminorm unit-ball evaluation -/

section DirectionalDistBasic

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

variable (𝕜) in
/-- Directional distance from `z : V` to `V \ D` along `v : V` over `𝕜`, defined as the supremum of
all `r ≥ 0` such that `‖c‖ < r → z + c • v ∈ D`. -/
noncomputable def directionalDist (D : Set V) (z v : V) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D}

variable (𝕜) in
/-- Explicit unfolding equation for `directionalDist`. -/
theorem directionalDist_def (D : Set V) (z v : V) :
    directionalDist 𝕜 D z v = sSup {r : ℝ | 0 ≤ r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D} := by rfl

variable (𝕜) in
/-- `directionalDist` is nonnegative for all `D`, `z`, and `v`. -/
theorem directionalDist_nonneg (D : Set V) (z v : V) : 0 ≤ directionalDist 𝕜 D z v :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- Whenever `{z + c • v | c : 𝕜}` is not contained in `D`, the radius set in `directionalDist` is
bounded above. -/
theorem bddAbove_directionalDist_set_of_exists_notMem {D : Set V} {z v : V}
    (h : ∃ c : 𝕜, z + c • v ∉ D) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D} := by
  obtain ⟨c₀, hc₀⟩ := h
  exact ⟨‖c₀‖, fun r hr ↦ le_of_not_gt fun hlt ↦ hc₀ (hr.2 c₀ hlt)⟩

private lemma openBall_subset_closedBall (f : Seminorm 𝕜 V) (z : V) :
    {w : V | f (w - z) < 1} ⊆ {w : V | f (w - z) ≤ 1} := fun _ hw ↦ by
  rw [Set.mem_ofPred_eq] at hw ⊢; exact hw.le

private lemma directionalDist_eq_inv_of_open_and_le (f : Seminorm 𝕜 V) {D : Set V} {z v : V}
    (hopen : ∀ c : 𝕜, f (c • v) < 1 → z + c • v ∈ D)
    (hle : ∀ {t r : ℝ}, 0 < t → t < r → (∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D) → t * f v ≤ 1)
    (hv : f v ≠ 0) :
    directionalDist 𝕜 D z v = (f v)⁻¹ := by
  have hfv_pos : 0 < f v := (apply_nonneg f v).lt_of_ne' hv
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D}
  have hmem : (f v)⁻¹ ∈ S := ⟨inv_nonneg.mpr hfv_pos.le, fun c hc ↦ hopen c <| by
    rw [map_smul_eq_mul]
    exact (mul_lt_mul_of_pos_right hc hfv_pos).trans_eq (inv_mul_cancel₀ hv)⟩
  have hub : ∀ r ∈ S, r ≤ (f v)⁻¹ := fun r hr ↦ by
    by_contra! hlt
    let t : ℝ := ((f v)⁻¹ + r) / 2
    have ht_gt : (f v)⁻¹ < t := by dsimp [t]; linarith
    have hle1 : t * f v ≤ 1 := hle ((inv_pos.mpr hfv_pos).trans ht_gt) (by dsimp [t]; linarith) hr.2
    have hgt1 : 1 < t * f v :=
      (inv_mul_cancel₀ hv).symm.trans_lt (mul_lt_mul_of_pos_right ht_gt hfv_pos)
    linarith
  rw [directionalDist_def]
  exact le_antisymm (csSup_le ⟨(f v)⁻¹, hmem⟩ hub) (le_csSup ⟨(f v)⁻¹, hub⟩ hmem)

/-- For `f v ≠ 0` and `{w | f (w - z) < 1} ⊆ D ⊆ {w | f (w - z) ≤ 1}`,
`directionalDist 𝕜 D z v = (f v)⁻¹`. -/
theorem directionalDist_eq_inv_of_subset (f : Seminorm 𝕜 V) {D : Set V} {z v : V}
    (hD_open : {w : V | f (w - z) < 1} ⊆ D) (hD_closed : D ⊆ {w : V | f (w - z) ≤ 1})
    (hv : f v ≠ 0) :
    directionalDist 𝕜 D z v = (f v)⁻¹ := by
  refine directionalDist_eq_inv_of_open_and_le f (fun c hc ↦ hD_open ?_)
    (fun {t r} ht_pos ht_lt hdisk ↦ ?_) hv
  · simpa only [Set.mem_ofPred_eq, add_sub_cancel_left] using hc
  · have hc_norm : ‖(t : 𝕜)‖ = t := by rw [RCLike.norm_ofReal, abs_of_pos ht_pos]
    have h1 := hD_closed (hdisk (t : 𝕜) (hc_norm.trans_lt ht_lt))
    simpa only [Set.mem_ofPred_eq, add_sub_cancel_left, map_smul_eq_mul, hc_norm] using h1

/-- On `{w | f (w - z) ≤ 1}`, `directionalDist` in direction `v` (`f v ≠ 0`) equals `(f v)⁻¹`. -/
theorem directionalDist_closedBall_eq_inv (f : Seminorm 𝕜 V) (z : V) {v : V} (hv : f v ≠ 0) :
    directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v = (f v)⁻¹ :=
  directionalDist_eq_inv_of_subset f (openBall_subset_closedBall f z) Set.Subset.rfl hv

/-- On `{w | f w ≤ 1}` at `0`, `directionalDist` in direction `v` (`f v ≠ 0`) equals `(f v)⁻¹`. -/
@[simp]
theorem directionalDist_closedUnitBall_zero_eq_inv (f : Seminorm 𝕜 V) {v : V} (hv : f v ≠ 0) :
    directionalDist 𝕜 {w : V | f w ≤ 1} 0 v = (f v)⁻¹ := by
  simpa only [sub_zero] using directionalDist_closedBall_eq_inv f 0 hv

/-- On `{w | f (w - z) < 1}`, `directionalDist` in direction `v` (`f v ≠ 0`) equals `(f v)⁻¹`. -/
theorem directionalDist_openBall_eq_inv (f : Seminorm 𝕜 V) (z : V) {v : V} (hv : f v ≠ 0) :
    directionalDist 𝕜 {w : V | f (w - z) < 1} z v = (f v)⁻¹ :=
  directionalDist_eq_inv_of_subset f Set.Subset.rfl (openBall_subset_closedBall f z) hv

/-- On `{w | f w < 1}` at `0`, `directionalDist` in direction `v` (`f v ≠ 0`) equals `(f v)⁻¹`. -/
@[simp]
theorem directionalDist_openUnitBall_zero_eq_inv (f : Seminorm 𝕜 V) {v : V} (hv : f v ≠ 0) :
    directionalDist 𝕜 {w : V | f w < 1} 0 v = (f v)⁻¹ := by
  simpa only [sub_zero] using directionalDist_openBall_eq_inv f 0 hv

/-- For definite `f` and `v ≠ 0`, `directionalDist` on `{w | f (w - z) ≤ 1}` is positive. -/
theorem directionalDist_closedBall_pos {f : Seminorm 𝕜 V} (hf : ∀ w : V, f w = 0 → w = 0)
    (z : V) {v : V} (hv : v ≠ 0) :
    0 < directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v := by
  have hfv_ne : f v ≠ 0 := fun h0 ↦ hv (hf v h0)
  rw [directionalDist_closedBall_eq_inv f z hfv_ne]
  exact inv_pos.mpr ((apply_nonneg f v).lt_of_ne' hfv_ne)

/-- For definite `f` and `v ≠ 0`, `directionalDist` on `{w | f (w - z) < 1}` is positive. -/
theorem directionalDist_openBall_pos {f : Seminorm 𝕜 V} (hf : ∀ w : V, f w = 0 → w = 0)
    (z : V) {v : V} (hv : v ≠ 0) :
    0 < directionalDist 𝕜 {w : V | f (w - z) < 1} z v := by
  have hfv_ne : f v ≠ 0 := fun h0 ↦ hv (hf v h0)
  rw [directionalDist_openBall_eq_inv f z hfv_ne]
  exact inv_pos.mpr ((apply_nonneg f v).lt_of_ne' hfv_ne)

/-- For definite `f` and `v ≠ 0`, `directionalDist` is positive on open and closed `f`-balls. -/
theorem directionalDist_balls_pos {f : Seminorm 𝕜 V} (hf : ∀ w : V, f w = 0 → w = 0) (z : V)
    {v : V} (hv : v ≠ 0) :
    0 < directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v ∧
      0 < directionalDist 𝕜 {w : V | f (w - z) < 1} z v :=
  ⟨directionalDist_closedBall_pos hf z hv, directionalDist_openBall_pos hf z hv⟩

end DirectionalDistBasic

/-! ### 2. Balanced interior core and Minkowski gauge seminorm on convex domains -/

section ConvexDomainGauge

/-- The balanced interior core `{w | ∀ c : 𝕜, ‖c‖ ≤ 1 → z + c • w ∈ interior D}` of `D` at `z`. -/
def balancedCore (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (D : Set V) (z : V) : Set V :=
  {w : V | ∀ c : 𝕜, ‖c‖ ≤ 1 → z + c • w ∈ interior D}

/-- Explicit unfolding equation for `balancedCore`. -/
theorem balancedCore_def (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (D : Set V) (z : V) :
    balancedCore 𝕜 D z = {w : V | ∀ c : 𝕜, ‖c‖ ≤ 1 → z + c • w ∈ interior D} := by rfl

/-- Membership characterization for `balancedCore`. -/
@[simp, grind =]
theorem mem_balancedCore_iff {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] {D : Set V} {z w : V} :
    w ∈ balancedCore 𝕜 D z ↔ ∀ c : 𝕜, ‖c‖ ≤ 1 → z + c • w ∈ interior D := by rfl

/-- `balancedCore 𝕜 D z` is `𝕜`-balanced for every `D` and `z`. -/
theorem balanced_balancedCore (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (D : Set V) (z : V) :
    Balanced 𝕜 (balancedCore 𝕜 D z) := by
  rintro a ha _ ⟨w, hw, rfl⟩ c hc
  rw [smul_smul]
  exact hw (c * a) (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg c) ha).trans hc)

section NormedConvexDomain

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- When `z ∈ interior D` and `{z + c • v | c : 𝕜} ⊈ D`, `directionalDist 𝕜 D z v` coincides with
the supremum over strictly positive radii `r > 0` (`main.tex`, line 114). -/
theorem directionalDist_eq_sSup_pos {D : Set V} {z v : V} (hz : z ∈ interior D)
    (h : ∃ c : 𝕜, z + c • v ∉ D) :
    directionalDist 𝕜 D z v = sSup {r : ℝ | 0 < r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D} := by
  have hcont : Continuous fun c : 𝕜 ↦ z + c • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun c : 𝕜 ↦ z + c • v) ⁻¹' interior D ∈ 𝓝 (0 : 𝕜) :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hz)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp hnhds
  set S₀ : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D}
  set Spos : Set ℝ := {r : ℝ | 0 < r ∧ ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D}
  have hr₀_mem : r₀ ∈ Spos :=
    ⟨hr₀_pos, fun c hc ↦ interior_subset (hr₀ (by simpa [dist_zero_right] using hc))⟩
  have hsub : Spos ⊆ S₀ := fun _ hr ↦ ⟨hr.1.le, hr.2⟩
  have hbdd₀ : BddAbove S₀ := bddAbove_directionalDist_set_of_exists_notMem h
  rw [directionalDist_def]
  refine le_antisymm (csSup_le ⟨r₀, hsub hr₀_mem⟩ fun r hr ↦ ?_)
    (csSup_le_csSup hbdd₀ ⟨r₀, hr₀_mem⟩ hsub)
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · exact hr₀_pos.le.trans (le_csSup (hbdd₀.mono hsub) hr₀_mem)
  · exact le_csSup (hbdd₀.mono hsub) ⟨hr_pos, hr.2⟩

variable (𝕜) in
/-- `balancedCore 𝕜 D z` is open in `V`, by compactness of the closed unit disk in `𝕜`. -/
theorem isOpen_balancedCore (D : Set V) (z : V) : IsOpen (balancedCore 𝕜 D z) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  let K : Set 𝕜 := Metric.closedBall (0 : 𝕜) 1
  let N : Set (𝕜 × V) := (fun p : 𝕜 × V ↦ z + p.1 • p.2) ⁻¹' interior D
  have hN : IsOpen N :=
    isOpen_interior.preimage (continuous_const.add (continuous_fst.smul continuous_snd))
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hsub : K ×ˢ ({w} : Set V) ⊆ N := by
    rintro ⟨c, u⟩ ⟨hc, hu⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact hw c (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hc)
  obtain ⟨U₁, U₂, _, hU₂_open, hKU₁, hwU₂, hprod⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : 𝕜) 1) isCompact_singleton hN hsub
  refine Filter.mem_of_superset (hU₂_open.mem_nhds (Set.singleton_subset_iff.mp hwU₂))
    fun u hu c hc ↦ @hprod (c, u) ⟨hKU₁ ?_, hu⟩
  simpa [K, Metric.mem_closedBall, dist_zero_right] using hc

variable (𝕜) in
/-- Every bounded set `D : Set V` contains no `𝕜`-line through `z`. -/
theorem exists_notMem_of_isBounded {D : Set V} (hBdd : Bornology.IsBounded D) (z : V)
    {w : V} (hw : w ≠ 0) :
    ∃ c : 𝕜, z + c • w ∉ D := by
  obtain ⟨r, hr_pos, hsub⟩ := hBdd.subset_closedBall_lt 0 z
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let s : ℝ := (r + 1) / ‖w‖
  have hs_pos : 0 < s := div_pos (by linarith) hw_pos
  refine ⟨(s : 𝕜), fun hmem ↦ ?_⟩
  have hdist : dist (z + (s : 𝕜) • w) z ≤ r := Metric.mem_closedBall.mp (hsub hmem)
  have heq : dist (z + (s : 𝕜) • w) z = r + 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_pos hs_pos]
    exact div_mul_cancel₀ (r + 1) hw_pos.ne'
  linarith

variable [NormedSpace ℝ V]

variable (𝕜) in
/-- When `z ∈ interior D`, `balancedCore 𝕜 D z` is `ℝ`-absorbent as an open neighborhood of `0`. -/
theorem absorbent_balancedCore {D : Set V} {z : V} (hz : z ∈ interior D) :
    Absorbent ℝ (balancedCore 𝕜 D z) :=
  absorbent_nhds_zero ((isOpen_balancedCore 𝕜 D z).mem_nhds fun _ _ ↦ by simpa using hz)

variable [IsScalarTower ℝ 𝕜 V]

variable (𝕜) in
/-- If `D` is `ℝ`-convex, then `balancedCore 𝕜 D z` is `ℝ`-convex. -/
theorem convex_balancedCore {D : Set V} (hconv : Convex ℝ D) (z : V) :
    Convex ℝ (balancedCore 𝕜 D z) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab c hc
  have hcomm : ∀ (t : ℝ) (u : V), c • (t • u) = t • (c • u) := fun t u ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      smul_smul, smul_smul, mul_comm]
  have heq : z + c • (a • w₁ + b • w₂) = a • (z + c • w₁) + b • (z + c • w₂) := by
    calc
      z + c • (a • w₁ + b • w₂)
        = (a + b) • z + (c • (a • w₁) + c • (b • w₂)) := by rw [hab, one_smul, smul_add]
      _ = (a • z + b • z) + (a • (c • w₁) + b • (c • w₂)) := by rw [add_smul, hcomm, hcomm]
      _ = a • (z + c • w₁) + b • (z + c • w₂) := by simp [smul_add, add_add_add_comm]
  rw [heq]
  exact hconv.interior (hw₁ c hc) (hw₂ c hc) ha hb hab

variable (𝕜) in
/-- The Minkowski gauge `𝕜`-seminorm attached to `Convex ℝ D` at `z ∈ interior D`. -/
noncomputable def domainSeminorm {D : Set V} {z : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) : Seminorm 𝕜 V :=
  gaugeSeminorm (balanced_balancedCore 𝕜 D z) (convex_balancedCore 𝕜 hconv z)
    (absorbent_balancedCore 𝕜 hz)

variable (𝕜) in
/-- Explicit unfolding equation for `domainSeminorm`. -/
theorem domainSeminorm_def {D : Set V} {z : V} (hconv : Convex ℝ D) (hz : z ∈ interior D) :
    domainSeminorm 𝕜 hconv hz =
      gaugeSeminorm (balanced_balancedCore 𝕜 D z) (convex_balancedCore 𝕜 hconv z)
        (absorbent_balancedCore 𝕜 hz) := by rfl

variable (𝕜) in
/-- Evaluation of `domainSeminorm` as the Minkowski `gauge` of `balancedCore 𝕜 D z`. -/
theorem domainSeminorm_apply {D : Set V} {z : V} (hconv : Convex ℝ D) (hz : z ∈ interior D)
    (w : V) :
    domainSeminorm 𝕜 hconv hz w = gauge (balancedCore 𝕜 D z) w := by rfl

/-- `domainSeminorm 𝕜 hconv hz w < 1 ↔ w ∈ balancedCore 𝕜 D z`. -/
theorem domainSeminorm_lt_one_iff {D : Set V} {z : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) (w : V) :
    domainSeminorm 𝕜 hconv hz w < 1 ↔ w ∈ balancedCore 𝕜 D z := by
  have hball : (domainSeminorm 𝕜 hconv hz).ball 0 1 = balancedCore 𝕜 D z :=
    gaugeSeminorm_ball_one (isOpen_balancedCore 𝕜 D z)
  rw [← Seminorm.mem_ball_zero, hball]

private lemma mem_balancedCore_of_forall_norm_lt {D : Set V} {z v : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) {t r : ℝ} (ht_pos : 0 < t) (ht_lt : t < r)
    (hdisk : ∀ c : 𝕜, ‖c‖ < r → z + c • v ∈ D) :
    (t : 𝕜) • v ∈ balancedCore 𝕜 D z := by
  intro μ hμ
  let t' : ℝ := (t + r) / 2
  have ht'_gt : t < t' := by dsimp [t']; linarith
  have ht'_lt : t' < r := by dsimp [t']; linarith
  have ht'_pos : 0 < t' := ht_pos.trans ht'_gt
  have hnorm : ‖μ * (t' : 𝕜)‖ < r := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht'_pos]
    exact (mul_le_of_le_one_left ht'_pos.le hμ).trans_lt ht'_lt
  have hsmul : (t / t') • ((μ * (t' : 𝕜)) • v) = μ • ((t : 𝕜) • v) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, smul_smul]
    congr 1
    have hdiv : ((t / t' : ℝ) : 𝕜) * (t' : 𝕜) = (t : 𝕜) := by
      exact_mod_cast div_mul_cancel₀ t ht'_pos.ne'
    calc
      ((t / t' : ℝ) : 𝕜) * (μ * (t' : 𝕜)) = μ * (((t / t' : ℝ) : 𝕜) * (t' : 𝕜)) := by ring
      _ = μ * (t : 𝕜) := by rw [hdiv]
  have hcombo : (1 - t / t') • z + (t / t') • (z + (μ * (t' : 𝕜)) • v) =
      z + μ • ((t : 𝕜) • v) := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, hsmul]
  rw [← hcombo]
  exact hconv.combo_interior_self_mem_interior hz (hdisk _ hnorm)
    (sub_pos.mpr ((div_lt_one ht'_pos).mpr ht'_gt)) (div_nonneg ht_pos.le ht'_pos.le)
    (sub_add_cancel 1 (t / t'))

/-- **Minkowski gauge reciprocity (`main.tex`, lines 160–164)**: when
`domainSeminorm 𝕜 hconv hz v ≠ 0`, `directionalDist 𝕜 D z v = (domainSeminorm 𝕜 hconv hz v)⁻¹`. -/
theorem directionalDist_eq_inv_domainSeminorm {D : Set V} {z v : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) (hv : domainSeminorm 𝕜 hconv hz v ≠ 0) :
    directionalDist 𝕜 D z v = (domainSeminorm 𝕜 hconv hz v)⁻¹ := by
  refine directionalDist_eq_inv_of_open_and_le (domainSeminorm 𝕜 hconv hz) (fun c hc ↦ ?_)
    (fun {t r} ht_pos ht_lt hdisk ↦ ?_) hv
  · exact interior_subset (by simpa using
      ((domainSeminorm_lt_one_iff hconv hz (c • v)).mp hc) 1 (by simp))
  · have hlt1 := (domainSeminorm_lt_one_iff hconv hz ((t : 𝕜) • v)).mpr
      (mem_balancedCore_of_forall_norm_lt hconv hz ht_pos ht_lt hdisk)
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht_pos] at hlt1
    exact hlt1.le

/-- `domainSeminorm 𝕜 hconv hz v = 0` iff `D` contains the `𝕜`-line `{z + c • v | c : 𝕜}`. -/
theorem domainSeminorm_eq_zero_iff {D : Set V} {z v : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) :
    domainSeminorm 𝕜 hconv hz v = 0 ↔ ∀ c : 𝕜, z + c • v ∈ D := by
  let f := domainSeminorm 𝕜 hconv hz
  refine ⟨fun h0 c ↦ ?_, fun hline ↦ ?_⟩
  · have hlt1 : f (c • v) < 1 := by simp [f, map_smul_eq_mul, h0]
    exact interior_subset (by simpa using
      ((domainSeminorm_lt_one_iff hconv hz (c • v)).mp hlt1) 1 (by simp))
  · by_contra hne
    have hfv_pos : 0 < f v := (apply_nonneg f v).lt_of_ne' hne
    let t : ℝ := (f v)⁻¹ + 1
    have ht_gt : (f v)⁻¹ < t := by dsimp [t]; linarith
    have ht_pos : 0 < t := (inv_pos.mpr hfv_pos).trans ht_gt
    have hlt1 : f ((t : 𝕜) • v) < 1 := (domainSeminorm_lt_one_iff hconv hz ((t : 𝕜) • v)).mpr
      (mem_balancedCore_of_forall_norm_lt hconv hz ht_pos (lt_add_one t) fun c _ ↦ hline c)
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht_pos] at hlt1
    have hgt1 : 1 < t * f v :=
      (inv_mul_cancel₀ hne).symm.trans_lt (mul_lt_mul_of_pos_right ht_gt hfv_pos)
    linarith

/-- `domainSeminorm 𝕜 hconv hz` is positive definite iff `D` contains no `𝕜`-line through `z`
(`main.tex`, line 164). -/
theorem domainSeminorm_eq_zero_imp_iff_no_line {D : Set V} {z : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) :
    (∀ w : V, domainSeminorm 𝕜 hconv hz w = 0 → w = 0) ↔
      ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D := by
  refine ⟨fun hf w hw ↦ ?_, fun hline w hw0 ↦ ?_⟩
  · exact not_forall.mp (mt (domainSeminorm_eq_zero_iff hconv hz).mpr fun h0 ↦ hw (hf w h0))
  · by_contra hw
    obtain ⟨c, hc⟩ := hline w hw
    exact hc ((domainSeminorm_eq_zero_iff hconv hz).mp hw0 c)

/-- On any bounded convex domain `D` (`z ∈ interior D`), `domainSeminorm 𝕜 hconv hz` is definite. -/
theorem eq_zero_of_domainSeminorm_eq_zero_of_isBounded {D : Set V} {z : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hBdd : Bornology.IsBounded D) :
    ∀ w : V, domainSeminorm 𝕜 hconv hz w = 0 → w = 0 :=
  (domainSeminorm_eq_zero_imp_iff_no_line hconv hz).mpr
    fun _ hw ↦ exists_notMem_of_isBounded 𝕜 hBdd z hw

/-- On a convex domain `D` (`z ∈ interior D`) containing no `𝕜`-line through `z`,
`0 < directionalDist 𝕜 D z v` for every `v ≠ 0`. -/
theorem directionalDist_pos_of_no_line {D : Set V} {z v : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D) (hv : v ≠ 0) :
    0 < directionalDist 𝕜 D z v := by
  have hf := (domainSeminorm_eq_zero_imp_iff_no_line (𝕜 := 𝕜) hconv hz).mpr hline
  have hfv_ne : domainSeminorm 𝕜 hconv hz v ≠ 0 := fun h0 ↦ hv (hf v h0)
  rw [directionalDist_eq_inv_domainSeminorm hconv hz hfv_ne]
  exact inv_pos.mpr ((apply_nonneg (domainSeminorm 𝕜 hconv hz) v).lt_of_ne' hfv_ne)

/-- On a bounded convex domain `D` (`z ∈ interior D`), `0 < directionalDist 𝕜 D z v` for `v ≠ 0`. -/
theorem directionalDist_pos_of_isBounded {D : Set V} {z v : V} (hconv : Convex ℝ D)
    (hz : z ∈ interior D) (hBdd : Bornology.IsBounded D) (hv : v ≠ 0) :
    0 < directionalDist 𝕜 D z v :=
  directionalDist_pos_of_no_line hconv hz (fun _ hw ↦ exists_notMem_of_isBounded 𝕜 hBdd z hw) hv

end NormedConvexDomain

end ConvexDomainGauge

/-! ### 3. Extremal bases and sharp $(2^n - 1)$ directional-distance bounds -/

section ExtremalDirectionalBounds

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private lemma isMinimalBasis_iff_directionalDist_ge_of_inv_eq {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) {D : Set V} {z : V}
    (hinv : ∀ w : V, f w ≠ 0 → directionalDist 𝕜 D z w = (f w)⁻¹) :
    IsMinimalBasis b f ↔
      ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
        directionalDist 𝕜 D z u ≤ directionalDist 𝕜 D z (b i) := by
  rw [isMinimalBasis_iff]
  refine forall_congr' fun i ↦ forall_congr' fun u ↦ imp_congr_right fun hu ↦
    imp_congr_right fun _ ↦ ?_
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hfu_ne : f u ≠ 0 := fun h0 ↦ hu_ne (hf u h0)
  have hfbi_ne : f (b i) ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i (hf (b i) h0)
  rw [hinv u hfu_ne, hinv (b i) hfbi_ne,
    inv_le_inv₀ ((apply_nonneg f u).lt_of_ne' hfu_ne) ((apply_nonneg f (b i)).lt_of_ne' hfbi_ne)]

private lemma isMaximalBasis_iff_directionalDist_le_of_inv_eq {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) {D : Set V} {z : V}
    (hinv : ∀ w : V, f w ≠ 0 → directionalDist 𝕜 D z w = (f w)⁻¹) :
    IsMaximalBasis b f ↔
      ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
        directionalDist 𝕜 D z (b i) ≤ directionalDist 𝕜 D z u := by
  rw [isMaximalBasis_iff]
  refine forall_congr' fun i ↦ forall_congr' fun u ↦ imp_congr_right fun hu ↦
    imp_congr_right fun _ ↦ ?_
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hfu_ne : f u ≠ 0 := fun h0 ↦ hu_ne (hf u h0)
  have hfbi_ne : f (b i) ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i (hf (b i) h0)
  rw [hinv u hfu_ne, hinv (b i) hfbi_ne,
    inv_le_inv₀ ((apply_nonneg f (b i)).lt_of_ne' hfbi_ne) ((apply_nonneg f u).lt_of_ne' hfu_ne)]

private lemma sum_norm_inner_div_directionalDist_pos_of_inv_eq {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) {D : Set V} {z v : V}
    (hinv : ∀ w : V, f w ≠ 0 → directionalDist 𝕜 D z w = (f w)⁻¹) (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i) := by
  have hfv_ne : f v ≠ 0 := fun h0 ↦ hv (hf v h0)
  have hsum_eq : ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i) =
      ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) := Finset.sum_congr rfl fun i _ ↦ by
    rw [hinv (b i) (fun h0 ↦ b.orthonormal.ne_zero i (hf (b i) h0)), div_inv_eq_mul]
  rw [hsum_eq]
  exact ((apply_nonneg f v).lt_of_ne' hfv_ne).trans_le (seminorm_le_sum_norm_inner_left_mul b f v)

private lemma directionalDist_bounds_of_inv_eq {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) {D : Set V} {z v : V}
    (hinv : ∀ w : V, f w ≠ 0 → directionalDist 𝕜 D z w = (f w)⁻¹) (hv : v ≠ 0)
    (hupper : ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ ≤ directionalDist 𝕜 D z v ∧
      directionalDist 𝕜 D z v ≤
        (2 ^ n - 1) * (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ := by
  have hfv_ne : f v ≠ 0 := fun h0 ↦ hv (hf v h0)
  have hfv_pos : 0 < f v := (apply_nonneg f v).lt_of_ne' hfv_ne
  have hlower_f := seminorm_le_sum_norm_inner_left_mul b f v
  set S : ℝ := ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i)
  have hS_pos : 0 < S := hfv_pos.trans_le hlower_f
  have hsum_eq : ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i) = S :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hinv (b i) (fun h0 ↦ b.orthonormal.ne_zero i (hf (b i) h0)), div_inv_eq_mul]
  rw [hsum_eq, hinv v hfv_ne]
  refine ⟨(inv_le_inv₀ hS_pos hfv_pos).mpr hlower_f, ?_⟩
  calc
    (f v)⁻¹ = ((f v)⁻¹ * S) * S⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
    _ ≤ ((f v)⁻¹ * ((2 ^ n - 1) * f v)) * S⁻¹ := by gcongr
    _ = (2 ^ n - 1) * S⁻¹ := by field_simp [hfv_pos.ne']

section GeneralConvexDomains

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

/-- On a line-free convex domain `D` (`z ∈ interior D`), `b` is `domainSeminorm`-minimal iff each
`b i` stepwise maximizes `directionalDist 𝕜 D z` (`main.tex`, lines 124 and 181). -/
theorem isMinimalBasis_domainSeminorm_iff_directionalDist_ge {n : ℕ} {D : Set V} {z : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D)
    (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D) (b : OrthonormalBasis (Fin n) 𝕜 V) :
    IsMinimalBasis b (domainSeminorm 𝕜 hconv hz) ↔ ∀ (i : Fin n) (u : V), ‖u‖ = 1 →
      (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → directionalDist 𝕜 D z u ≤ directionalDist 𝕜 D z (b i) :=
  isMinimalBasis_iff_directionalDist_ge_of_inv_eq
    ((domainSeminorm_eq_zero_imp_iff_no_line hconv hz).mpr hline) b
    fun _ ↦ directionalDist_eq_inv_domainSeminorm hconv hz

/-- On a line-free convex domain `D` (`z ∈ interior D`), `b` is `domainSeminorm`-maximal iff each
`b i` stepwise minimizes `directionalDist 𝕜 D z` (`main.tex`, lines 125 and 181). -/
theorem isMaximalBasis_domainSeminorm_iff_directionalDist_le {n : ℕ} {D : Set V} {z : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D)
    (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D) (b : OrthonormalBasis (Fin n) 𝕜 V) :
    IsMaximalBasis b (domainSeminorm 𝕜 hconv hz) ↔ ∀ (i : Fin n) (u : V), ‖u‖ = 1 →
      (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → directionalDist 𝕜 D z (b i) ≤ directionalDist 𝕜 D z u :=
  isMaximalBasis_iff_directionalDist_le_of_inv_eq
    ((domainSeminorm_eq_zero_imp_iff_no_line hconv hz).mpr hline) b
    fun _ ↦ directionalDist_eq_inv_domainSeminorm hconv hz

/-- Existence of a $d_D$-maximal orthonormal basis in finite dimension (`main.tex`, line 124). -/
theorem exists_directionalDist_maximal_basis [FiniteDimensional 𝕜 V] {D : Set V} {z : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      ∀ (i : Fin (Module.finrank 𝕜 V)) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
        directionalDist 𝕜 D z u ≤ directionalDist 𝕜 D z (b i) :=
  let ⟨b, hb⟩ := exists_isMinimalBasis (domainSeminorm 𝕜 hconv hz)
  ⟨b, (isMinimalBasis_domainSeminorm_iff_directionalDist_ge hconv hz hline b).mp hb⟩

/-- Existence of a $d_D$-minimal orthonormal basis in finite dimension (`main.tex`, line 125). -/
theorem exists_directionalDist_minimal_basis [FiniteDimensional 𝕜 V] {D : Set V} {z : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      ∀ (i : Fin (Module.finrank 𝕜 V)) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
        directionalDist 𝕜 D z (b i) ≤ directionalDist 𝕜 D z u :=
  let ⟨b, hb⟩ := exists_isMaximalBasis (domainSeminorm 𝕜 hconv hz)
  ⟨b, (isMaximalBasis_domainSeminorm_iff_directionalDist_le hconv hz hline b).mp hb⟩

/-- Positivity of the `\label{eq_basic}` denominator on line-free convex domains (`v ≠ 0`). -/
theorem sum_norm_inner_div_directionalDist_pos_of_no_line {n : ℕ} {D : Set V} {z v : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D)
    (b : OrthonormalBasis (Fin n) 𝕜 V) (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i) :=
  sum_norm_inner_div_directionalDist_pos_of_inv_eq
    ((domainSeminorm_eq_zero_imp_iff_no_line hconv hz).mpr hline) b
    (fun _ ↦ directionalDist_eq_inv_domainSeminorm hconv hz) hv

/-- Strict positivity of the `\label{eq_basic}` denominator on bounded convex domains (`v ≠ 0`). -/
theorem sum_norm_inner_div_directionalDist_pos_of_isBounded {n : ℕ} {D : Set V} {z v : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hBdd : Bornology.IsBounded D)
    (b : OrthonormalBasis (Fin n) 𝕜 V) (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i) :=
  sum_norm_inner_div_directionalDist_pos_of_no_line hconv hz
    (fun _ hw ↦ exists_notMem_of_isBounded 𝕜 hBdd z hw) b hv

/-- **Sharp $(2^n - 1)$ estimate for $d_D$-maximal bases** on any line-free
convex domain `D` (`z ∈ interior D`). -/
theorem directionalDist_bounds_of_directionalDist_ge_of_no_line {n : ℕ} {D : Set V} {z v : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D)
    {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : ∀ (i : Fin n) (u : V), ‖u‖ = 1 →
      (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → directionalDist 𝕜 D z u ≤ directionalDist 𝕜 D z (b i))
    (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ ≤ directionalDist 𝕜 D z v ∧
      directionalDist 𝕜 D z v ≤
        (2 ^ n - 1) * (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ :=
  directionalDist_bounds_of_inv_eq ((domainSeminorm_eq_zero_imp_iff_no_line hconv hz).mpr hline) b
    (fun _ ↦ directionalDist_eq_inv_domainSeminorm hconv hz) hv
    (((isMinimalBasis_domainSeminorm_iff_directionalDist_ge hconv hz hline b).mpr
      hb).sum_norm_inner_left_mul_le v)

/-- **Sharp $(2^n - 1)$ estimate for $d_D$-minimal bases** on any line-free
convex domain `D` (`z ∈ interior D`). -/
theorem directionalDist_bounds_of_directionalDist_le_of_no_line {n : ℕ} {D : Set V} {z v : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hline : ∀ w : V, w ≠ 0 → ∃ c : 𝕜, z + c • w ∉ D)
    {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : ∀ (i : Fin n) (u : V), ‖u‖ = 1 →
      (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → directionalDist 𝕜 D z (b i) ≤ directionalDist 𝕜 D z u)
    (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ ≤ directionalDist 𝕜 D z v ∧
      directionalDist 𝕜 D z v ≤
        (2 ^ n - 1) * (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ :=
  directionalDist_bounds_of_inv_eq ((domainSeminorm_eq_zero_imp_iff_no_line hconv hz).mpr hline) b
    (fun _ ↦ directionalDist_eq_inv_domainSeminorm hconv hz) hv
    (((isMaximalBasis_domainSeminorm_iff_directionalDist_le hconv hz hline b).mpr
      hb).sum_norm_inner_left_mul_le v)

/-- Bounded convex domain corollary of `\label{eq_basic}` for $d_D$-maximal orthonormal bases. -/
theorem directionalDist_bounds_of_directionalDist_ge_of_isBounded {n : ℕ} {D : Set V} {z v : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hBdd : Bornology.IsBounded D)
    {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : ∀ (i : Fin n) (u : V), ‖u‖ = 1 →
      (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → directionalDist 𝕜 D z u ≤ directionalDist 𝕜 D z (b i))
    (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ ≤ directionalDist 𝕜 D z v ∧
      directionalDist 𝕜 D z v ≤
        (2 ^ n - 1) * (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ :=
  directionalDist_bounds_of_directionalDist_ge_of_no_line hconv hz
    (fun _ hw ↦ exists_notMem_of_isBounded 𝕜 hBdd z hw) hb hv

/-- Bounded convex domain corollary of `\label{eq_basic}` for $d_D$-minimal orthonormal bases. -/
theorem directionalDist_bounds_of_directionalDist_le_of_isBounded {n : ℕ} {D : Set V} {z v : V}
    (hconv : Convex ℝ D) (hz : z ∈ interior D) (hBdd : Bornology.IsBounded D)
    {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : ∀ (i : Fin n) (u : V), ‖u‖ = 1 →
      (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → directionalDist 𝕜 D z (b i) ≤ directionalDist 𝕜 D z u)
    (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ ≤ directionalDist 𝕜 D z v ∧
      directionalDist 𝕜 D z v ≤
        (2 ^ n - 1) * (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 D z (b i))⁻¹ :=
  directionalDist_bounds_of_directionalDist_le_of_no_line hconv hz
    (fun _ hw ↦ exists_notMem_of_isBounded 𝕜 hBdd z hw) hb hv

end GeneralConvexDomains

/-! ### 4. Open and closed seminorm unit-ball specializations -/

/-- For definite `f`, `IsMinimalBasis b f` iff `b` stepwise maximizes `directionalDist` on
`{w | f (w - z) ≤ 1}`. -/
theorem isMinimalBasis_iff_directionalDist_closedBall_ge {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) (z : V) :
    IsMinimalBasis b f ↔ ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
      directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z u ≤
        directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i) :=
  isMinimalBasis_iff_directionalDist_ge_of_inv_eq hf b fun _ ↦ directionalDist_closedBall_eq_inv f z

/-- For definite `f`, `IsMinimalBasis b f` iff `b` stepwise maximizes `directionalDist` on
`{w | f (w - z) < 1}`. -/
theorem isMinimalBasis_iff_directionalDist_openBall_ge {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) (z : V) :
    IsMinimalBasis b f ↔ ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
      directionalDist 𝕜 {w : V | f (w - z) < 1} z u ≤
        directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i) :=
  isMinimalBasis_iff_directionalDist_ge_of_inv_eq hf b fun _ ↦ directionalDist_openBall_eq_inv f z

/-- For definite `f`, `IsMaximalBasis b f` iff `b` stepwise minimizes `directionalDist` on
`{w | f (w - z) ≤ 1}`. -/
theorem isMaximalBasis_iff_directionalDist_closedBall_le {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) (z : V) :
    IsMaximalBasis b f ↔ ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
      directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i) ≤
        directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z u :=
  isMaximalBasis_iff_directionalDist_le_of_inv_eq hf b fun _ ↦ directionalDist_closedBall_eq_inv f z

/-- For definite `f`, `IsMaximalBasis b f` iff `b` stepwise minimizes `directionalDist` on
`{w | f (w - z) < 1}`. -/
theorem isMaximalBasis_iff_directionalDist_openBall_le {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) (z : V) :
    IsMaximalBasis b f ↔ ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
      directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i) ≤
        directionalDist 𝕜 {w : V | f (w - z) < 1} z u :=
  isMaximalBasis_iff_directionalDist_le_of_inv_eq hf b fun _ ↦ directionalDist_openBall_eq_inv f z

/-- Positivity of the coordinate directional-distance sum on `{w | f (w - z) ≤ 1}` (`v ≠ 0`). -/
theorem sum_norm_inner_div_directionalDist_closedBall_pos {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) (z : V) {v : V}
    (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i) :=
  sum_norm_inner_div_directionalDist_pos_of_inv_eq hf b
    (fun _ ↦ directionalDist_closedBall_eq_inv f z) hv

/-- Positivity of the coordinate directional-distance sum on `{w | f (w - z) < 1}` (`v ≠ 0`). -/
theorem sum_norm_inner_div_directionalDist_openBall_pos {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) (b : OrthonormalBasis (Fin n) 𝕜 V) (z : V) {v : V}
    (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i) :=
  sum_norm_inner_div_directionalDist_pos_of_inv_eq hf b
    (fun _ ↦ directionalDist_openBall_eq_inv f z) hv

/-- Sharp $(2^n - 1)$ directional-distance estimate on `{w | f (w - z) ≤ 1}` for $f$-minimal `b`. -/
theorem directionalDist_closedBall_bounds_of_isMinimalBasis {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : IsMinimalBasis b f)
    (z : V) {v : V} (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i))⁻¹ ≤
        directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v ∧
      directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v ≤ (2 ^ n - 1) *
        (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i))⁻¹ :=
  directionalDist_bounds_of_inv_eq hf b (fun _ ↦ directionalDist_closedBall_eq_inv f z) hv
    (hb.sum_norm_inner_left_mul_le v)

/-- Sharp $(2^n - 1)$ directional-distance estimate on `{w | f (w - z) ≤ 1}` for $f$-maximal `b`. -/
theorem directionalDist_closedBall_bounds_of_isMaximalBasis {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : IsMaximalBasis b f)
    (z : V) {v : V} (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i))⁻¹ ≤
        directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v ∧
      directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z v ≤ (2 ^ n - 1) *
        (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) ≤ 1} z (b i))⁻¹ :=
  directionalDist_bounds_of_inv_eq hf b (fun _ ↦ directionalDist_closedBall_eq_inv f z) hv
    (hb.sum_norm_inner_left_mul_le v)

/-- Sharp $(2^n - 1)$ directional-distance estimate on `{w | f (w - z) < 1}` for $f$-minimal `b`. -/
theorem directionalDist_openBall_bounds_of_isMinimalBasis {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : IsMinimalBasis b f)
    (z : V) {v : V} (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i))⁻¹ ≤
        directionalDist 𝕜 {w : V | f (w - z) < 1} z v ∧
      directionalDist 𝕜 {w : V | f (w - z) < 1} z v ≤ (2 ^ n - 1) *
        (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i))⁻¹ :=
  directionalDist_bounds_of_inv_eq hf b (fun _ ↦ directionalDist_openBall_eq_inv f z) hv
    (hb.sum_norm_inner_left_mul_le v)

/-- Sharp $(2^n - 1)$ directional-distance estimate on `{w | f (w - z) < 1}` for $f$-maximal `b`. -/
theorem directionalDist_openBall_bounds_of_isMaximalBasis {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : IsMaximalBasis b f)
    (z : V) {v : V} (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i))⁻¹ ≤
        directionalDist 𝕜 {w : V | f (w - z) < 1} z v ∧
      directionalDist 𝕜 {w : V | f (w - z) < 1} z v ≤ (2 ^ n - 1) *
        (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f (w - z) < 1} z (b i))⁻¹ :=
  directionalDist_bounds_of_inv_eq hf b (fun _ ↦ directionalDist_openBall_eq_inv f z) hv
    (hb.sum_norm_inner_left_mul_le v)

/-- Sharp $(2^n - 1)$ directional-distance estimate on `{w | f w ≤ 1}` at `0` for $f$-minimal `b`
(`main.tex`, line 187). -/
theorem directionalDist_closedUnitBall_zero_bounds_of_isMinimalBasis {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : IsMinimalBasis b f)
    {v : V} (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f w ≤ 1} 0 (b i))⁻¹ ≤
        directionalDist 𝕜 {w : V | f w ≤ 1} 0 v ∧
      directionalDist 𝕜 {w : V | f w ≤ 1} 0 v ≤ (2 ^ n - 1) *
        (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f w ≤ 1} 0 (b i))⁻¹ := by
  simpa only [sub_zero] using directionalDist_closedBall_bounds_of_isMinimalBasis hf hb 0 hv

/-- Sharp $(2^n - 1)$ directional-distance estimate on `{w | f w ≤ 1}` at `0` for $f$-maximal `b`
(`main.tex`, line 187). -/
theorem directionalDist_closedUnitBall_zero_bounds_of_isMaximalBasis {n : ℕ} {f : Seminorm 𝕜 V}
    (hf : ∀ w : V, f w = 0 → w = 0) {b : OrthonormalBasis (Fin n) 𝕜 V} (hb : IsMaximalBasis b f)
    {v : V} (hv : v ≠ 0) :
    (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f w ≤ 1} 0 (b i))⁻¹ ≤
        directionalDist 𝕜 {w : V | f w ≤ 1} 0 v ∧
      directionalDist 𝕜 {w : V | f w ≤ 1} 0 v ≤ (2 ^ n - 1) *
        (∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ / directionalDist 𝕜 {w : V | f w ≤ 1} 0 (b i))⁻¹ := by
  simpa only [sub_zero] using directionalDist_closedBall_bounds_of_isMaximalBasis hf hb 0 hv

end ExtremalDirectionalBounds

end Papers.arxiv_2303_03210
