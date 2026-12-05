module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.ModelGraphs

/-!
# Curvature-Growth Comparison Theorems for the $L^1$-Liouville Property

This module formalizes Section 4 (*Comparison theorems*, including Subsection 4.1) of Andrea
Adriani and Alberto G. Setti, *The $L^1$-Liouville property on graphs* (`arXiv:2305.01300v1`),
with Example 4.4 formalized in `Papers.arxiv_2305_01300.ComparisonExamples`. All results are
proved under standard Lean axioms.

## Main declarations

- **Green-function transplantation comparison (Theorem 4.2)**:
  - `Papers.arxiv_2305_01300.not_isL1Liouville_of_hasStrongerCurvatureFrom_of_sphereMeasure_le`
- **Ball mean exit time and global dichotomy (Subsection 4.1)**:
  - `Papers.arxiv_2305_01300.ballMeanExitTime`,
    `Papers.arxiv_2305_01300.laplacian_ballMeanExitTime`,
    `Papers.arxiv_2305_01300.ballMeanExitTime_eq_zero_of_mem_subgraphBoundary`,
    `Papers.arxiv_2305_01300.ballMeanExitTime_mono`,
    `Papers.arxiv_2305_01300.ofReal_ballMeanExitTime_eq_sum_dirichletGreenKernelFin`,
    `Papers.arxiv_2305_01300.tendsto_ballMeanExitTime_meanExitTime`,
    `Papers.arxiv_2305_01300.meanExitTime_eq_top_or_forall_lt_top_and_laplacian_eq_one`,
    `Papers.arxiv_2305_01300.subgraphInterior_graphBall_succ_of_hasStrongerCurvature`
- **Stochastic completeness comparison (Theorem 4.5 / Theorem 6 in [KLW])**:
  - `Papers.arxiv_2305_01300.not_isStochasticallyComplete_of_hasStrongerCurvatureFrom`,
    `Papers.arxiv_2305_01300.not_isStochasticallyComplete_of_hasStrongerCurvatureOutside`,
    `Papers.arxiv_2305_01300.not_isStochasticallyComplete_of_hasStrongerCurvature`
  - `Papers.arxiv_2305_01300.isStochasticallyComplete_of_hasWeakerCurvatureFrom`,
    `Papers.arxiv_2305_01300.isStochasticallyComplete_of_hasWeakerCurvatureOutside`,
    `Papers.arxiv_2305_01300.isStochasticallyComplete_of_hasWeakerCurvature`
- **$L^1$-Liouville comparison (Theorem 4.6 and Remark 4.7)**:
  - `Papers.arxiv_2305_01300.isL1Liouville_of_hasWeakerCurvatureFrom`,
    `Papers.arxiv_2305_01300.isL1Liouville_of_hasWeakerCurvatureOutside`,
    `Papers.arxiv_2305_01300.isL1Liouville_of_hasWeakerCurvature`
  - `Papers.arxiv_2305_01300.not_isL1Liouville_of_hasStrongerCurvature`,
    `Papers.arxiv_2305_01300.not_isL1Liouville_of_hasStrongerCurvatureFrom`,
    `Papers.arxiv_2305_01300.not_isL1Liouville_of_hasStrongerCurvatureOutside`

## Source correspondence

Corresponds to Section 4, Theorem 4.2,
Subsection 4.1, Theorem 4.5, Theorem 4.6, and Remark 4.7 of A. Adriani and A. G. Setti,
*The $L^1$-Liouville property on graphs*, arXiv:2305.01300v1.
-/

public section

open Filter WeightedGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2305_01300

/-! ### Private Structural Helpers -/

section Helpers

private lemma tsum_ofReal_ne_top_iff_summable {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x : X, ENNReal.ofReal (f x)) ≠ ⊤ ↔ Summable f := by
  constructor
  · intro hne
    exact (ENNReal.summable_toReal hne).congr fun x ↦ ENNReal.toReal_ofReal (hf x)
  · intro hsumm
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsumm]
    exact ENNReal.ofReal_ne_top

private lemma not_isNonParabolic_of_finite {X : Type*} [Finite X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) : ¬ IsNonParabolic b m := by
  intro hnp
  obtain ⟨x₀⟩ := hconn.nonempty
  have hlt := (isNonParabolic_iff b m).mp hnp x₀ x₀
  rw [greenKernel_eq_top_of_finite hb hfin hm hconn x₀ x₀] at hlt
  exact lt_irrefl ⊤ hlt

private lemma infinite_of_not_isL1Liouville {X : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hnot : ¬ IsL1Liouville b m) : Infinite X := by
  by_contra hF
  have : Finite X := not_infinite_iff_finite.mp hF
  exact hnot (isL1Liouville_of_not_isNonParabolic hb hfin hconn hm
    (not_isNonParabolic_of_finite hb hfin hconn hm))

private lemma infinite_of_not_isStochasticallyComplete {X : Type*} {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (hnot : ¬ IsStochasticallyComplete b m) : Infinite X := by
  by_contra hF
  have : Finite X := not_infinite_iff_finite.mp hF
  exact hnot (isStochasticallyComplete_of_not_isNonParabolic hb hfin hm hconn
    (not_isNonParabolic_of_finite hb hfin hconn hm))

private lemma modelOuterCurvature_pos {Y : Type*} [Infinite Y] {b' : Y → Y → ℝ}
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y)
    (o : Y) (r : ℕ) : 0 < modelOuterCurvature b' hb' m' o r := by
  rw [modelOuterCurvature_def]
  exact div_pos (sphereBoundaryFlux_pos hb' hfin' hconn' o r)
    (sphereMeasure_pos hb' hm' o r (finite_graphSphere hb' hfin' hconn' o r)
      (nonempty_graphSphere_of_infinite hb' hfin' hconn' o r))

private lemma exists_adj_succ_of_outerCurvature_pos {X : Type*} {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ x : X} {r : ℕ}
    (hx : x ∈ graphSphere b hb x₀ r) (hpos : 0 < outerCurvature b hb m x₀ x) :
    ∃ y ∈ graphSphere b hb x₀ (r + 1), 0 < b x y := by
  have hdx : (supportGraph b hb).dist x₀ x = r := (mem_graphSphere_iff b hb x₀ r x).mp hx
  rw [outerCurvature_def, hdx, div_pos_iff_of_pos_right (hm x)] at hpos
  by_contra hnot
  push Not at hnot
  have hzero : (∑' y : X, if (supportGraph b hb).dist x₀ y = r + 1 then b x y else 0) = 0 := by
    rw [tsum_congr (g := fun _ ↦ (0 : ℝ)) fun y ↦ ?_, tsum_zero]
    split_ifs with hy
    · exact le_antisymm (hnot y ((mem_graphSphere_iff b hb x₀ (r + 1) y).mpr hy)) (hb.nonneg x y)
    · rfl
  linarith

private lemma infinite_of_hasStrongerCurvatureFrom_zero {X Y : Type*} [Infinite Y]
    {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    {b' : Y → Y → ℝ} (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hcurv : HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o 0) : Infinite X := by
  rw [hasStrongerCurvatureFrom_iff] at hcurv
  have hne : ∀ r : ℕ, (graphSphere b hb x₀ r).Nonempty := by
    intro r
    induction r with
    | zero => exact ⟨x₀, mem_graphSphere_self hb x₀⟩
    | succ r ih =>
      obtain ⟨x, hx⟩ := ih
      have hpos : 0 < outerCurvature b hb m x₀ x :=
        lt_of_lt_of_le (modelOuterCurvature_pos hb' hfin' hconn' hm' o r)
          ((hcurv r (Nat.zero_le r) x hx).1)
      obtain ⟨y, hy, _⟩ := exists_adj_succ_of_outerCurvature_pos hb hm hx hpos
      exact ⟨y, hy⟩
  let g : ℕ → X := fun r ↦ (hne r).choose
  refine Infinite.of_injective g fun r₁ r₂ heq ↦ ?_
  have h1 : (supportGraph b hb).dist x₀ (g r₁) = r₁ :=
    (mem_graphSphere_iff b hb x₀ r₁ (g r₁)).mp (hne r₁).choose_spec
  have h2 : (supportGraph b hb).dist x₀ (g r₂) = r₂ :=
    (mem_graphSphere_iff b hb x₀ r₂ (g r₂)).mp (hne r₂).choose_spec
  rw [← h1, heq, h2]

private lemma infinite_of_hasWeakerCurvatureFrom {X Y : Type*} [Infinite X]
    {b : X → X → ℝ} (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    {b' : Y → Y → ℝ} (hb' : IsGraphWeight b') {m' : Y → ℝ} {o : Y} {R : ℕ}
    (hcurv : HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R) : Infinite Y := by
  rw [hasWeakerCurvatureFrom_iff] at hcurv
  by_contra hF
  have : Finite Y := not_infinite_iff_finite.mp hF
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let D : ℕ := Finset.univ.sup fun y : Y ↦ (supportGraph b' hb').dist o y
  let r : ℕ := max R (D + 1)
  have hempty : graphSphere b' hb' o r = ∅ := by
    ext y
    simp only [mem_graphSphere_iff, Set.mem_empty_iff_false, iff_false]
    have hle : (supportGraph b' hb').dist o y ≤ D :=
      Finset.le_sup (f := fun z : Y ↦ (supportGraph b' hb').dist o z) (Finset.mem_univ y)
    omega
  have hmoc0 : modelOuterCurvature b' hb' m' o r = 0 := by
    rw [modelOuterCurvature_def, sphereMeasure_def, hempty]; simp
  have hflux_pos : 0 < sphereBoundaryFlux b hb x₀ r :=
    sphereBoundaryFlux_pos hb hfin hconn x₀ r
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  have hflux_zero : sphereBoundaryFlux b hb x₀ r = 0 := by
    rw [sphereBoundaryFlux_eq_sum hb x₀ r hSr hSr1]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    have hxS : x ∈ graphSphere b hb x₀ r := hSr.mem_toFinset.mp hx
    have hyS : y ∈ graphSphere b hb x₀ (r + 1) := hSr1.mem_toFinset.mp hy
    have hout0 : outerCurvature b hb m x₀ x = 0 :=
      le_antisymm (by rw [← hmoc0]; exact (hcurv r (le_max_left _ _) x hxS).1)
        (outerCurvature_nonneg hb (fun z ↦ (hm z).le) x₀ x)
    by_contra hne
    have hpos : 0 < b x y := lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hne)
    have hsum_pos : 0 < outerCurvature b hb m x₀ x := by
      rw [outerCurvature_def, (mem_graphSphere_iff b hb x₀ r x).mp hxS]
      refine div_pos ?_ (hm x)
      have hsumm : Summable (fun z : X ↦
          if (supportGraph b hb).dist x₀ z = r + 1 then b x z else 0) :=
        summable_of_ne_finset_zero (s := (hfin x).toFinset) fun z hz ↦ by
          have h0 : b x z = 0 := by by_contra h; exact hz ((hfin x).mem_toFinset.mpr h)
          simp [h0]
      have hdy : (supportGraph b hb).dist x₀ y = r + 1 :=
        (mem_graphSphere_iff b hb x₀ (r + 1) y).mp hyS
      have hle : b x y ≤
          ∑' z : X, if (supportGraph b hb).dist x₀ z = r + 1 then b x z else 0 := by
        simpa [hdy] using hsumm.le_tsum y fun z _ ↦ by
          split_ifs
          · exact hb.nonneg x z
          · exact le_rfl
      exact lt_of_lt_of_le hpos hle
    linarith
  linarith

private lemma tsum_ofReal_radial_mul {X : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (x₀ : X) {φ : ℕ → ℝ} (hφ : ∀ r, 0 ≤ φ r) :
    (∑' x : X, ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ x) * m x)) =
      ∑' r : ℕ, ENNReal.ofReal (φ r * sphereMeasure b hb m x₀ r) := by
  classical
  let e : (Σ r : ℕ, {x : X // (supportGraph b hb).dist x₀ x = r}) ≃ X :=
    Equiv.sigmaFiberEquiv fun x : X ↦ (supportGraph b hb).dist x₀ x
  rw [← e.tsum_eq]
  have hsig :
      (∑' p : (Σ r : ℕ, {x : X // (supportGraph b hb).dist x₀ x = r}),
        ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ (e p)) * m (e p))) =
      ∑' r : ℕ, ∑' q : {x : X // (supportGraph b hb).dist x₀ x = r},
        ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ (e ⟨r, q⟩)) * m (e ⟨r, q⟩)) :=
    tsum_sigma (f := fun r q ↦
      ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ (e ⟨r, q⟩)) * m (e ⟨r, q⟩)))
  rw [hsig]
  refine tsum_congr fun r ↦ ?_
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have h1 : (∑' p : {x : X // (supportGraph b hb).dist x₀ x = r},
      ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ (e ⟨r, p⟩)) * m (e ⟨r, p⟩))) =
      ∑' x : X, if x ∈ graphSphere b hb x₀ r then ENNReal.ofReal (φ r * m x) else 0 := by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun p ↦ p.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun x hx ↦ ?_) (fun p ↦ ?_)
    · simp only [Function.mem_support, ne_eq] at hx
      have hxS : x ∈ graphSphere b hb x₀ r := by
        by_contra hnot; exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
      refine ⟨⟨⟨x, (mem_graphSphere_iff b hb x₀ r x).mp hxS⟩, ?_⟩, rfl⟩
      simp only [Function.mem_support, ne_eq]
      change ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ x) * m x) ≠ 0
      rw [(mem_graphSphere_iff b hb x₀ r x).mp hxS]
      simpa [hxS] using hx
    · have hmem : p.1.1 ∈ graphSphere b hb x₀ r :=
        (mem_graphSphere_iff b hb x₀ r p.1.1).mpr p.1.2
      change (if p.1.1 ∈ graphSphere b hb x₀ r then ENNReal.ofReal (φ r * m p.1.1) else 0) =
        ENNReal.ofReal (φ ((supportGraph b hb).dist x₀ p.1.1) * m p.1.1)
      simp [hmem, p.1.2]
  rw [h1, tsum_eq_sum (s := hSr.toFinset)]
  · rw [sphereMeasure_eq_sum hb m x₀ r hSr, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hφ r) (hm x).le]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hSr.mem_toFinset.mp hx]
  · intro x hx
    simp [show x ∉ graphSphere b hb x₀ r from fun h ↦ hx (hSr.mem_toFinset.mpr h)]

private lemma one_le_laplacian_of_radial_diff {X Y : Type*} [Infinite Y]
    {b : X → X → ℝ} (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} {x₀ : X}
    {b' : Y → Y → ℝ} (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    {φ : ℕ → ℝ} {x : X} {r : ℕ} (hx : x ∈ graphSphere b hb x₀ r)
    (hout : modelOuterCurvature b' hb' m' o r ≤ outerCurvature b hb m x₀ x)
    (hin : innerCurvature b hb m x₀ x ≤ modelInnerCurvature b' hb' m' o r)
    (hup : φ r - φ (r + 1) = ballMeasure b' hb' m' o r / sphereBoundaryFlux b' hb' o r)
    (hdn : 1 ≤ r →
      φ r - φ (r - 1) = -(ballMeasure b' hb' m' o (r - 1) / sphereBoundaryFlux b' hb' o (r - 1))) :
    1 ≤ weightedFormalLaplacian b m (fun y ↦ φ ((supportGraph b hb).dist x₀ y)) x := by
  cases r with
  | zero =>
    have hx0 : x = x₀ := by
      have h := hx
      rw [graphSphere_zero_of_connected hb hconn x₀, Set.mem_singleton_iff] at h
      exact h
    rw [hx0, laplacian_of_radial_root hb m x₀ (fun _ ↦ rfl), hup]
    rw [hx0] at hout
    have hball0 : ballMeasure b' hb' m' o 0 = sphereMeasure b' hb' m' o 0 := by
      rw [ballMeasure_eq_sum_sphereMeasure hb' hfin' hconn' m' o 0, Finset.range_one,
        Finset.sum_singleton]
    have hsm0 : 0 < sphereMeasure b' hb' m' o 0 :=
      sphereMeasure_pos hb' hm' o 0 (finite_graphSphere hb' hfin' hconn' o 0)
        (nonempty_graphSphere_of_infinite hb' hfin' hconn' o 0)
    have hflux0 : 0 < sphereBoundaryFlux b' hb' o 0 := sphereBoundaryFlux_pos hb' hfin' hconn' o 0
    have ha0 : 0 ≤ ballMeasure b' hb' m' o 0 / sphereBoundaryFlux b' hb' o 0 :=
      div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o 0).le hflux0.le
    calc
      (1 : ℝ) = modelOuterCurvature b' hb' m' o 0 *
          (ballMeasure b' hb' m' o 0 / sphereBoundaryFlux b' hb' o 0) := by
        rw [modelOuterCurvature_def, hball0]
        field_simp [hsm0.ne', hflux0.ne']
      _ ≤ outerCurvature b hb m x₀ x₀ *
          (ballMeasure b' hb' m' o 0 / sphereBoundaryFlux b' hb' o 0) :=
        mul_le_mul_of_nonneg_right hout ha0
  | succ k =>
    rw [laplacian_of_radial hb hfin hconn m x₀ x (Nat.succ_pos k) hx (fun _ ↦ rfl),
      hup, hdn (Nat.succ_pos k), Nat.succ_sub_one]
    have hflux1 : 0 < sphereBoundaryFlux b' hb' o (k + 1) :=
      sphereBoundaryFlux_pos hb' hfin' hconn' o (k + 1)
    have hflux0 : 0 < sphereBoundaryFlux b' hb' o k :=
      sphereBoundaryFlux_pos hb' hfin' hconn' o k
    have hsm1 : 0 < sphereMeasure b' hb' m' o (k + 1) :=
      sphereMeasure_pos hb' hm' o (k + 1) (finite_graphSphere hb' hfin' hconn' o (k + 1))
        (nonempty_graphSphere_of_infinite hb' hfin' hconn' o (k + 1))
    have ha1 : 0 ≤ ballMeasure b' hb' m' o (k + 1) / sphereBoundaryFlux b' hb' o (k + 1) :=
      div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o (k + 1)).le hflux1.le
    have ha0 : 0 ≤ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k :=
      div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o k).le hflux0.le
    have hterm1 : modelOuterCurvature b' hb' m' o (k + 1) *
        (ballMeasure b' hb' m' o (k + 1) / sphereBoundaryFlux b' hb' o (k + 1)) ≤
        outerCurvature b hb m x₀ x *
          (ballMeasure b' hb' m' o (k + 1) / sphereBoundaryFlux b' hb' o (k + 1)) :=
      mul_le_mul_of_nonneg_right hout ha1
    have hterm2 : innerCurvature b hb m x₀ x *
        (ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) ≤
        modelInnerCurvature b' hb' m' o (k + 1) *
          (ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) :=
      mul_le_mul_of_nonneg_right hin ha0
    have hident : modelOuterCurvature b' hb' m' o (k + 1) *
          (ballMeasure b' hb' m' o (k + 1) / sphereBoundaryFlux b' hb' o (k + 1)) +
        modelInnerCurvature b' hb' m' o (k + 1) *
          (-(ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k)) = 1 := by
      rw [modelOuterCurvature_def, modelInnerCurvature_succ,
        ballMeasure_succ hb' hfin' hconn' m' o k]
      field_simp [hflux1.ne', hflux0.ne', hsm1.ne']
      ring
    linarith

private lemma tail_tsum_sub_succ {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) (r : ℕ) :
    (∑' k : ℕ, if r ≤ k then a k else 0) - (∑' k : ℕ, if r + 1 ≤ k then a k else 0) = a r := by
  have htail : ∀ n : ℕ, Summable (fun k : ℕ ↦ if n ≤ k then a k else 0) := fun n ↦
    Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact ha k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact ha k]) hs
  have hsplit : (fun k : ℕ ↦ if r ≤ k then a k else 0) =
      fun k ↦ (if k = r then a r else 0) + (if r + 1 ≤ k then a k else 0) := by
    ext k
    by_cases hkr : k = r
    · subst hkr; simp
    · by_cases hle : r ≤ k
      · have hge : r + 1 ≤ k := by omega
        simp [hkr, hle, hge]
      · have hlt : ¬ (r + 1 ≤ k) := by omega
        simp [hkr, hle, hlt]
  have hs1 : Summable (fun k : ℕ ↦ if k = r then a r else 0) :=
    summable_of_ne_finset_zero (s := {r}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
  have heq : (∑' k : ℕ, if r ≤ k then a k else 0) =
      a r + ∑' k : ℕ, if r + 1 ≤ k then a k else 0 := by
    rw [hsplit, hs1.tsum_add (htail (r + 1)), tsum_ite_eq]
  linarith

end Helpers

/-! ### Theorem 4.2: Green-Function Transplantation Comparison -/

section Theorem42

variable {X Y : Type*} {b : X → X → ℝ} {b' : Y → Y → ℝ}

/-- **Theorem 4.2**: Suppose $G = (X, b, m)$ is an infinite connected
locally finite weighted graph with stronger curvature growth than a connected locally finite model
graph $\tilde{G} = (Y, b', m', o)$ outside a finite ball $B_R(x_0)$, and suppose
$m(S_r(x_0)) \le C \tilde{m}(S_r(o))$ for some $C > 0$ and all sufficiently large $r$. If
$\tilde{G}$ is not $L^1$-Liouville, then $G$ is not $L^1$-Liouville. -/
theorem not_isL1Liouville_of_hasStrongerCurvatureFrom_of_sphereMeasure_le [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o) {R : ℕ}
    (hcurv : HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R)
    (hvol : ∃ C > 0, ∃ R₁ : ℕ, ∀ r ≥ R₁,
      sphereMeasure b hb m x₀ r ≤ C * sphereMeasure b' hb' m' o r)
    (hnot : ¬ IsL1Liouville b' m') : ¬ IsL1Liouville b m := by
  have : Infinite Y := infinite_of_not_isL1Liouville hb' hfin' hconn' hm' hnot
  rw [hasStrongerCurvatureFrom_iff] at hcurv
  have hsumm_ratio :
      Summable (fun k : ℕ ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := by
    have hnot_sc : ¬ IsStochasticallyComplete b' m' := by
      rwa [← isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph hb' hfin' hconn' hm' hmod]
    rwa [isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux hb' hfin' hconn' hm' hmod,
      not_not] at hnot_sc
  have hinv_nn : ∀ k : ℕ, 0 ≤ (sphereBoundaryFlux b' hb' o k)⁻¹ := fun k ↦
    inv_nonneg.mpr (sphereBoundaryFlux_pos hb' hfin' hconn' o k).le
  have hsumm_inv : Summable (fun k : ℕ ↦ (sphereBoundaryFlux b' hb' o k)⁻¹) := by
    refine Summable.of_nonneg_of_le hinv_nn (fun k ↦ ?_) (hsumm_ratio.mul_left (m' o)⁻¹)
    have hB := finite_graphBall hb' hfin' hconn' o k
    have hmo_le : m' o ≤ ballMeasure b' hb' m' o k := by
      rw [ballMeasure_eq_sum hb' m' o k hB]
      exact Finset.single_le_sum (fun y _ ↦ (hm' y).le)
        (hB.mem_toFinset.mpr (mem_graphBall_self hb' o k))
    have hflux := sphereBoundaryFlux_pos hb' hfin' hconn' o k
    calc
      (sphereBoundaryFlux b' hb' o k)⁻¹
          = (m' o)⁻¹ * (m' o / sphereBoundaryFlux b' hb' o k) := by
            field_simp [(hm' o).ne', hflux.ne']
      _ ≤ (m' o)⁻¹ * (ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmo_le hflux.le)
              (inv_nonneg.mpr (hm' o).le)
  let gtilde : ℕ → ℝ := fun r ↦
    ∑' k : ℕ, if r ≤ k then (sphereBoundaryFlux b' hb' o k)⁻¹ else 0
  have hsumm_tail : ∀ r : ℕ,
      Summable (fun k : ℕ ↦ if r ≤ k then (sphereBoundaryFlux b' hb' o k)⁻¹ else 0) := fun r ↦
    Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact hinv_nn k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hinv_nn k]) hsumm_inv
  have hgtilde_nn : ∀ r, 0 ≤ gtilde r := fun r ↦
    tsum_nonneg fun k ↦ by split_ifs <;> [exact hinv_nn k; exact le_rfl]
  have hgtilde_sub : ∀ r : ℕ, gtilde r - gtilde (r + 1) = (sphereBoundaryFlux b' hb' o r)⁻¹ :=
    fun r ↦ tail_tsum_sub_succ hinv_nn hsumm_inv r
  have hgtilde_strictAnti : StrictAnti gtilde :=
    strictAnti_nat_of_succ_lt fun r ↦ by
      have hpos : 0 < (sphereBoundaryFlux b' hb' o r)⁻¹ :=
        inv_pos.mpr (sphereBoundaryFlux_pos hb' hfin' hconn' o r)
      linarith [hgtilde_sub r]
  let R' : ℕ := max R 1
  let φ : ℕ → ℝ := fun r ↦ min (gtilde r) (gtilde R')
  let u : X → ℝ := fun x ↦ φ ((supportGraph b hb).dist x₀ x)
  have hφ_nn : ∀ r, 0 ≤ φ r := fun r ↦ le_min (hgtilde_nn r) (hgtilde_nn R')
  have hφ_le : ∀ r ≤ R', φ r = gtilde R' := fun r hr ↦
    min_eq_right (hgtilde_strictAnti.antitone hr)
  have hφ_ge : ∀ r, R' ≤ r → φ r = gtilde r := fun r hr ↦
    min_eq_left (hgtilde_strictAnti.antitone hr)
  have hu_lap : ∀ x, 0 ≤ weightedFormalLaplacian b m u x := by
    intro x
    set r := (supportGraph b hb).dist x₀ x with hr_def
    by_cases hle : r ≤ R'
    · rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
      refine mul_nonneg (inv_nonneg.mpr (hm x).le) (Finset.sum_nonneg fun y _ ↦ ?_)
      have hux : u x = gtilde R' := hφ_le r hle
      have huy : u y ≤ gtilde R' := min_le_right _ _
      exact mul_nonneg (hb.nonneg x y) (by linarith)
    · have hr_ge : R' + 1 ≤ r := by omega
      have hxS : x ∈ graphSphere b hb x₀ r := (mem_graphSphere_iff b hb x₀ r x).mpr hr_def.symm
      rw [laplacian_of_radial hb hfin hconn m x₀ x (by omega : 1 ≤ r) hxS (fun _ ↦ rfl),
        hφ_ge r (by omega), hφ_ge (r + 1) (by omega), hφ_ge (r - 1) (by omega), hgtilde_sub r]
      have hdn : gtilde r - gtilde (r - 1) = -(sphereBoundaryFlux b' hb' o (r - 1))⁻¹ := by
        have h := hgtilde_sub (r - 1)
        rw [show r - 1 + 1 = r by omega] at h
        linarith
      rw [hdn]
      have hcurv_x := hcurv r (by omega) x hxS
      have hflux_r := sphereBoundaryFlux_pos hb' hfin' hconn' o r
      have hflux_p := sphereBoundaryFlux_pos hb' hfin' hconn' o (r - 1)
      have hsm_r := sphereMeasure_pos hb' hm' o r (finite_graphSphere hb' hfin' hconn' o r)
        (nonempty_graphSphere_of_infinite hb' hfin' hconn' o r)
      have ht1 := mul_le_mul_of_nonneg_right hcurv_x.1 (inv_nonneg.mpr hflux_r.le)
      have ht2 := mul_le_mul_of_nonneg_right hcurv_x.2 (inv_nonneg.mpr hflux_p.le)
      have hmin_eq : modelInnerCurvature b' hb' m' o r =
          sphereBoundaryFlux b' hb' o (r - 1) / sphereMeasure b' hb' m' o r := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        rw [hk, Nat.succ_sub_one, modelInnerCurvature_succ]
      have hzero : modelOuterCurvature b' hb' m' o r * (sphereBoundaryFlux b' hb' o r)⁻¹ +
          modelInnerCurvature b' hb' m' o r * (-(sphereBoundaryFlux b' hb' o (r - 1))⁻¹) = 0 := by
        rw [modelOuterCurvature_def, hmin_eq]
        field_simp [hflux_r.ne', hflux_p.ne', hsm_r.ne']
        ring
      linarith
  have hsumm_model : Summable (fun r : ℕ ↦ gtilde r * sphereMeasure b' hb' m' o r) := by
    rw [← tsum_ofReal_ne_top_iff_summable fun r ↦ mul_nonneg (hgtilde_nn r)
      (sphereMeasure_pos hb' hm' o r (finite_graphSphere hb' hfin' hconn' o r)
        (nonempty_graphSphere_of_infinite hb' hfin' hconn' o r)).le]
    have htsum_eq : (∑' r : ℕ, ENNReal.ofReal (gtilde r * sphereMeasure b' hb' m' o r)) =
        ∑' k : ℕ, ENNReal.ofReal (ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := by
      have h1 : (∑' r : ℕ, ENNReal.ofReal (gtilde r * sphereMeasure b' hb' m' o r)) =
          ∑' r : ℕ, ∑' k : ℕ,
            (if r ≤ k then ENNReal.ofReal (sphereBoundaryFlux b' hb' o k)⁻¹ else 0) *
              ENNReal.ofReal (sphereMeasure b' hb' m' o r) := by
        refine tsum_congr fun r ↦ ?_
        have hg_ofReal : ENNReal.ofReal (gtilde r) =
            ∑' k : ℕ, if r ≤ k then ENNReal.ofReal (sphereBoundaryFlux b' hb' o k)⁻¹ else 0 := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ by split_ifs <;> [exact hinv_nn k; exact le_rfl]) (hsumm_tail r)]
          exact tsum_congr fun k ↦ by split_ifs <;> simp
        rw [ENNReal.ofReal_mul (hgtilde_nn r), hg_ofReal, ENNReal.tsum_mul_right]
      rw [h1, tsum_comm]
      refine tsum_congr fun k ↦ ?_
      have hinner : (∑' r : ℕ,
            (if r ≤ k then ENNReal.ofReal (sphereBoundaryFlux b' hb' o k)⁻¹ else 0) *
              ENNReal.ofReal (sphereMeasure b' hb' m' o r)) =
          (∑' r : ℕ, if r ≤ k then ENNReal.ofReal (sphereMeasure b' hb' m' o r) else 0) *
            ENNReal.ofReal (sphereBoundaryFlux b' hb' o k)⁻¹ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun r ↦ by split_ifs <;> [exact mul_comm _ _; simp]
      rw [hinner, tsum_eq_sum (s := Finset.range (k + 1))]
      · have hsum : (∑ r ∈ Finset.range (k + 1),
            if r ≤ k then ENNReal.ofReal (sphereMeasure b' hb' m' o r) else 0) =
            ENNReal.ofReal (ballMeasure b' hb' m' o k) := by
          rw [ballMeasure_eq_sum_sphereMeasure hb' hfin' hconn' m' o k,
            ENNReal.ofReal_sum_of_nonneg fun r _ ↦
              (sphereMeasure_pos hb' hm' o r (finite_graphSphere hb' hfin' hconn' o r)
                (nonempty_graphSphere_of_infinite hb' hfin' hconn' o r)).le]
          exact Finset.sum_congr rfl fun r hr ↦ by
            simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
        rw [hsum, ← ENNReal.ofReal_mul (ballMeasure_pos hb' hfin' hconn' hm' o k).le,
          div_eq_mul_inv]
      · intro r hr
        have hnot : ¬ r ≤ k := by rw [Finset.mem_range] at hr; omega
        simp [hnot]
    rw [htsum_eq]
    exact (tsum_ofReal_ne_top_iff_summable fun k ↦
      div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o k).le
        (sphereBoundaryFlux_pos hb' hfin' hconn' o k).le).mpr hsumm_ratio
  obtain ⟨C, _, R₁, hR₁⟩ := hvol
  let R₂ : ℕ := max R' R₁
  have hsumm_rad : Summable (fun r : ℕ ↦ φ r * sphereMeasure b hb m x₀ r) := by
    rw [← summable_nat_add_iff R₂]
    refine Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (hφ_nn _)
        (sphereMeasure_pos hb hm x₀ _ (finite_graphSphere hb hfin hconn x₀ _)
          (nonempty_graphSphere_of_infinite hb hfin hconn x₀ _)).le)
      (fun r ↦ ?_)
      (((summable_nat_add_iff R₂).mpr hsumm_model).mul_left C)
    rw [hφ_ge (r + R₂) (by omega)]
    calc
      gtilde (r + R₂) * sphereMeasure b hb m x₀ (r + R₂)
          ≤ gtilde (r + R₂) * (C * sphereMeasure b' hb' m' o (r + R₂)) :=
            mul_le_mul_of_nonneg_left (hR₁ (r + R₂) (by omega)) (hgtilde_nn _)
      _ = C * (gtilde (r + R₂) * sphereMeasure b' hb' m' o (r + R₂)) := by ring
  have hu_summ : Summable (fun x ↦ u x * m x) := by
    rw [← tsum_ofReal_ne_top_iff_summable fun x ↦ mul_nonneg (hφ_nn _) (hm x).le,
      tsum_ofReal_radial_mul hb hfin hconn hm x₀ hφ_nn]
    exact (tsum_ofReal_ne_top_iff_summable fun r ↦ mul_nonneg (hφ_nn r)
      (sphereMeasure_pos hb hm x₀ r (finite_graphSphere hb hfin hconn x₀ r)
        (nonempty_graphSphere_of_infinite hb hfin hconn x₀ r)).le).mpr hsumm_rad
  intro hliouv
  obtain ⟨x₁, hx₁⟩ := nonempty_graphSphere_of_infinite hb hfin hconn x₀ R'
  obtain ⟨x₂, hx₂⟩ := nonempty_graphSphere_of_infinite hb hfin hconn x₀ (R' + 1)
  have heq : u x₁ = u x₂ :=
    (isL1Liouville_iff b m).mp hliouv u (fun _ ↦ hφ_nn _) hu_lap hu_summ x₁ x₂
  have h1 : u x₁ = gtilde R' := by
    change φ ((supportGraph b hb).dist x₀ x₁) = gtilde R'
    rw [(mem_graphSphere_iff b hb x₀ R' x₁).mp hx₁, hφ_le R' le_rfl]
  have h2 : u x₂ = gtilde (R' + 1) := by
    change φ ((supportGraph b hb).dist x₀ x₂) = gtilde (R' + 1)
    rw [(mem_graphSphere_iff b hb x₀ (R' + 1) x₂).mp hx₂, hφ_ge (R' + 1) (Nat.le_succ R')]
  linarith [hgtilde_strictAnti (Nat.lt_succ_self R')]

end Theorem42

/-! ### Subsection 4.1: Ball Mean Exit Time $E_r$ and Global Dichotomy -/

section BallMeanExitTime

variable {X Y : Type*} {b : X → X → ℝ}

/-- The finite-ball Dirichlet mean exit time $E_r$ solving $\Delta E_r = 1$ on
$\mathrm{int}\, B_r(x_0)$ with $E_r = 0$ on $\partial B_r(x_0)$ (and outside $B_r(x_0)$). -/
noncomputable def ballMeanExitTime (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    (m : X → ℝ) (x₀ : X) (r : ℕ) (x : X) : ℝ :=
  dirichletMeanExitTimeFinReal b m
    ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).toFinset x

lemma ballMeanExitTime_def (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    (m : X → ℝ) (x₀ : X) (r : ℕ) (x : X) :
    ballMeanExitTime b hb hfin hconn m x₀ r x =
      dirichletMeanExitTimeFinReal b m
        ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).toFinset x :=
  by rfl

lemma ballMeanExitTime_nonneg (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (m : X → ℝ) (x₀ : X) (r : ℕ) (x : X) :
    0 ≤ ballMeanExitTime b hb hfin hconn m x₀ r x :=
  dirichletMeanExitTimeFinReal_nonneg b m _ x

/-- $E_r$ vanishes outside $\mathrm{int}\, B_r(x_0)$. -/
theorem ballMeanExitTime_eq_zero_of_notMem_subgraphInterior (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (m : X → ℝ)
    (x₀ : X) (r : ℕ) {x : X} (hx : x ∉ subgraphInterior b (graphBall b hb x₀ r)) :
    ballMeanExitTime b hb hfin hconn m x₀ r x = 0 := by
  rw [ballMeanExitTime_def]
  exact dirichletMeanExitTimeFinReal_of_notMem b m _ fun hmem ↦
    hx (((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).mem_toFinset.mp
      hmem)

/-- $E_r = 0$ on $\partial B_r(x_0)$. -/
theorem ballMeanExitTime_eq_zero_of_mem_subgraphBoundary (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (m : X → ℝ)
    (x₀ : X) (r : ℕ) {x : X} (hx : x ∈ subgraphBoundary b (graphBall b hb x₀ r)) :
    ballMeanExitTime b hb hfin hconn m x₀ r x = 0 := by
  rw [subgraphBoundary_def, Set.mem_sdiff] at hx
  exact ballMeanExitTime_eq_zero_of_notMem_subgraphInterior hb hfin hconn m x₀ r hx.2

/-- Poisson equation $\Delta E_r = 1$ in $\mathrm{int}\, B_r(x_0)$ on an infinite connected locally
finite graph. -/
theorem laplacian_ballMeanExitTime [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (x₀ : X) (r : ℕ) {x : X}
    (hx : x ∈ subgraphInterior b (graphBall b hb x₀ r)) :
    weightedFormalLaplacian b m (ballMeanExitTime b hb hfin hconn m x₀ r) x = 1 := by
  let S := ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).toFinset
  have hexit : ExitsFinset b hb S := ExitsFinset.of_connected_of_infinite hconn S
  have hxS : x ∈ S :=
    ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).mem_toFinset.mpr hx
  exact weightedFormalLaplacian_dirichletMeanExitTimeFinReal hb hfin hm hexit hxS

/-- Monotonicity of $E_r(x)$ in the radius $r$. -/
theorem ballMeanExitTime_mono [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (x₀ : X) (x : X) :
    Monotone (fun r : ℕ ↦ ballMeanExitTime b hb hfin hconn m x₀ r x) := by
  intro r₁ r₂ hr
  let S₁ := ((finite_graphBall hb hfin hconn x₀ r₁).subset (subgraphInterior_subset b _)).toFinset
  let S₂ := ((finite_graphBall hb hfin hconn x₀ r₂).subset (subgraphInterior_subset b _)).toFinset
  have hsub : S₁ ⊆ S₂ := fun y hy ↦
    ((finite_graphBall hb hfin hconn x₀ r₂).subset (subgraphInterior_subset b _)).mem_toFinset.mpr
      (subgraphInterior_mono b (graphBall_mono hb x₀ hr)
        (((finite_graphBall hb hfin hconn x₀ r₁).subset
          (subgraphInterior_subset b _)).mem_toFinset.mp hy))
  have hlt₂ : dirichletMeanExitTimeFin b m S₂ x < ⊤ :=
    dirichletMeanExitTimeFin_lt_top hb hfin hm (ExitsFinset.of_connected_of_infinite hconn S₂) x
  dsimp only
  rw [ballMeanExitTime_def, ballMeanExitTime_def, dirichletMeanExitTimeFinReal_def,
    dirichletMeanExitTimeFinReal_def]
  exact ENNReal.toReal_mono hlt₂.ne (dirichletMeanExitTimeFin_mono hb hm hsub x)

/-- Explicit representation of $E_r(x)$ in terms of the Dirichlet Green kernel on
$\mathrm{int}\, B_r(x_0)$, summed over $B_r(x_0)$. -/
theorem ofReal_ballMeanExitTime_eq_sum_dirichletGreenKernelFin [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (x₀ : X) (r : ℕ) (x : X) :
    ENNReal.ofReal (ballMeanExitTime b hb hfin hconn m x₀ r x) =
      ∑ y ∈ (finite_graphBall hb hfin hconn x₀ r).toFinset,
        dirichletGreenKernelFin b m
          ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).toFinset x y
          * ENNReal.ofReal (m y) := by
  let S := ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).toFinset
  have hlt : dirichletMeanExitTimeFin b m S x < ⊤ :=
    dirichletMeanExitTimeFin_lt_top hb hfin hm (ExitsFinset.of_connected_of_infinite hconn S) x
  rw [ballMeanExitTime_def, dirichletMeanExitTimeFinReal_def, ENNReal.ofReal_toReal hlt.ne,
    dirichletMeanExitTimeFin_def]
  refine Finset.sum_subset (fun y hy ↦ ?_) (fun y _ hyS ↦ ?_)
  · exact (finite_graphBall hb hfin hconn x₀ r).mem_toFinset.mpr
      (subgraphInterior_subset b _
        (((finite_graphBall hb hfin hconn x₀ r).subset
          (subgraphInterior_subset b _)).mem_toFinset.mp hy))
  · rw [dirichletGreenKernelFin_of_notMem_right b m S x hyS, zero_mul]

/-- Monotone convergence $E_r(x) \nearrow E(x)$ as $r \to \infty$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_ballMeanExitTime_meanExitTime [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (x₀ : X) (x : X) :
    Tendsto (fun r : ℕ ↦ ENNReal.ofReal (ballMeanExitTime b hb hfin hconn m x₀ r x))
      atTop (𝓝 (meanExitTime b m x)) := by
  let S : ℕ → Finset X := fun r ↦
    ((finite_graphBall hb hfin hconn x₀ r).subset (subgraphInterior_subset b _)).toFinset
  have hmono : Monotone S := fun r₁ r₂ hr y hy ↦
    ((finite_graphBall hb hfin hconn x₀ r₂).subset (subgraphInterior_subset b _)).mem_toFinset.mpr
      (subgraphInterior_mono b (graphBall_mono hb x₀ hr)
        (((finite_graphBall hb hfin hconn x₀ r₁).subset
          (subgraphInterior_subset b _)).mem_toFinset.mp hy))
  have huniv : (⋃ r : ℕ, (S r : Set X)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨(supportGraph b hb).dist x₀ y + 1,
      ((finite_graphBall hb hfin hconn x₀ _).subset (subgraphInterior_subset b _)).mem_toFinset.mpr
        (graphBall_subset_subgraphInterior_graphBall_succ hb hconn x₀ _
          ((mem_graphBall_iff b hb x₀ _ y).mpr le_rfl))⟩
  have ht := tendsto_dirichletMeanExitTimeFin_of_exhaustion hb hm hmono huniv x
  rw [← meanExitTime_eq_dirichletMeanExitTime_univ] at ht
  refine ht.congr fun r ↦ ?_
  have hlt : dirichletMeanExitTimeFin b m (S r) x < ⊤ :=
    dirichletMeanExitTimeFin_lt_top hb hfin hm (ExitsFinset.of_connected_of_infinite hconn (S r)) x
  rw [ballMeanExitTime_def, dirichletMeanExitTimeFinReal_def, ENNReal.ofReal_toReal hlt.ne]

/-- **Mean exit time dichotomy** (Subsection 4.1): on any connected locally finite weighted graph,
either $E \equiv \infty$ everywhere, or $E(x) < \infty$ and $(\Delta E)(x) = 1$ for every $x$. -/
theorem meanExitTime_eq_top_or_forall_lt_top_and_laplacian_eq_one (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) :
    (∀ x : X, meanExitTime b m x = ⊤) ∨
      (∀ x : X, meanExitTime b m x < ⊤ ∧
        weightedFormalLaplacian b m (fun z ↦ (meanExitTime b m z).toReal) x = 1) := by
  by_cases hex : ∃ x : X, meanExitTime b m x < ⊤
  · right
    intro x
    have hlt := forall_meanExitTime_lt_top_of_exists hb hfin hm hconn hex x
    exact ⟨hlt, weightedFormalLaplacian_meanExitTime_toReal hb hfin hm hconn hlt⟩
  · left
    push Not at hex
    exact fun x ↦ top_le_iff.mp (hex x)

/-- Under stronger curvature growth than an infinite model graph from radius $R$, every ball
$B_{r+1}(x_0)$ with $r + 1 \ge R$ has $\mathrm{int}\, B_{r+1}(x_0) = B_r(x_0)$ and
$\partial B_{r+1}(x_0) = S_{r+1}(x_0)$. -/
theorem subgraphInterior_graphBall_succ_of_hasStrongerCurvature [Infinite Y]
    (hb : IsGraphWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {x₀ : X} {b' : Y → Y → ℝ} (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) {o : Y} {R : ℕ}
    (hcurv : HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R) {r : ℕ} (hr : R ≤ r + 1) :
    subgraphInterior b (graphBall b hb x₀ (r + 1)) = graphBall b hb x₀ r ∧
      subgraphBoundary b (graphBall b hb x₀ (r + 1)) = graphSphere b hb x₀ (r + 1) := by
  rw [hasStrongerCurvatureFrom_iff] at hcurv
  have hint : subgraphInterior b (graphBall b hb x₀ (r + 1)) = graphBall b hb x₀ r := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (graphBall_subset_subgraphInterior_graphBall_succ hb hconn x₀ r)
    rw [mem_subgraphInterior_iff] at hx
    have hle : (supportGraph b hb).dist x₀ x ≤ r + 1 :=
      (mem_graphBall_iff b hb x₀ (r + 1) x).mp hx.1
    by_contra hnot
    have heq : (supportGraph b hb).dist x₀ x = r + 1 := by
      rw [mem_graphBall_iff] at hnot; omega
    have hxS : x ∈ graphSphere b hb x₀ (r + 1) := (mem_graphSphere_iff b hb x₀ (r + 1) x).mpr heq
    have hpos : 0 < outerCurvature b hb m x₀ x :=
      lt_of_lt_of_le (modelOuterCurvature_pos hb' hfin' hconn' hm' o (r + 1))
        ((hcurv (r + 1) hr x hxS).1)
    obtain ⟨y, hy, hby⟩ := exists_adj_succ_of_outerCurvature_pos hb hm hxS hpos
    have hy_not : y ∉ graphBall b hb x₀ (r + 1) := by
      rw [mem_graphBall_iff, (mem_graphSphere_iff b hb x₀ (r + 2) y).mp hy]; omega
    have h0 : b y x = 0 := hx.2 y hy_not
    rw [hb.symm] at h0
    linarith
  refine ⟨hint, ?_⟩
  rw [subgraphBoundary_def, hint]
  ext x
  simp only [Set.mem_sdiff, mem_graphBall_iff, mem_graphSphere_iff]
  omega

end BallMeanExitTime

/-! ### Theorem 4.5 (Theorem 6 in [KLW]): Stochastic Completeness Comparison -/

section Theorem45

variable {X Y : Type*} {b : X → X → ℝ} {b' : Y → Y → ℝ}

/-- Joint recursive construction of the radial eigenfunction $v(r)$ of $(\tilde{\Delta} + 1) v = 0$
on a model graph together with $S(r) = \sum_{j = 0}^r \tilde{m}(S_j(o)) v(j)$. -/
private noncomputable def modelEigenPair (hb' : IsGraphWeight b') (m' : Y → ℝ) (o : Y) :
    ℕ → ℝ × ℝ
  | 0 => (1, sphereMeasure b' hb' m' o 0)
  | r + 1 =>
    let p := modelEigenPair hb' m' o r
    let vnext := p.1 + p.2 / sphereBoundaryFlux b' hb' o r
    (vnext, p.2 + sphereMeasure b' hb' m' o (r + 1) * vnext)

private lemma modelEigenPair_ge_one_and_sum_pos [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) (r : ℕ) :
    1 ≤ (modelEigenPair hb' m' o r).1 ∧ 0 < (modelEigenPair hb' m' o r).2 := by
  induction r with
  | zero =>
    exact ⟨le_rfl, sphereMeasure_pos hb' hm' o 0 (finite_graphSphere hb' hfin' hconn' o 0)
      (nonempty_graphSphere_of_infinite hb' hfin' hconn' o 0)⟩
  | succ r ih =>
    have hflux := sphereBoundaryFlux_pos hb' hfin' hconn' o r
    have hsm := sphereMeasure_pos hb' hm' o (r + 1) (finite_graphSphere hb' hfin' hconn' o (r + 1))
      (nonempty_graphSphere_of_infinite hb' hfin' hconn' o (r + 1))
    have hv : 1 ≤ (modelEigenPair hb' m' o (r + 1)).1 := by
      change 1 ≤ (modelEigenPair hb' m' o r).1 +
        (modelEigenPair hb' m' o r).2 / sphereBoundaryFlux b' hb' o r
      linarith [div_pos ih.2 hflux]
    refine ⟨hv, ?_⟩
    change 0 < (modelEigenPair hb' m' o r).2 +
      sphereMeasure b' hb' m' o (r + 1) * (modelEigenPair hb' m' o (r + 1)).1
    nlinarith [ih.2]

private lemma modelEigen_strictMono [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) :
    StrictMono (fun r ↦ (modelEigenPair hb' m' o r).1) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    change (modelEigenPair hb' m' o r).1 < (modelEigenPair hb' m' o r).1 +
      (modelEigenPair hb' m' o r).2 / sphereBoundaryFlux b' hb' o r
    linarith [div_pos (modelEigenPair_ge_one_and_sum_pos hb' hfin' hconn' hm' o r).2
      (sphereBoundaryFlux_pos hb' hfin' hconn' o r)]

private lemma modelEigen_radial_eq [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) (r : ℕ) :
    modelOuterCurvature b' hb' m' o (r + 1) *
        ((modelEigenPair hb' m' o (r + 1)).1 - (modelEigenPair hb' m' o (r + 2)).1) +
      modelInnerCurvature b' hb' m' o (r + 1) *
        ((modelEigenPair hb' m' o (r + 1)).1 - (modelEigenPair hb' m' o r).1) =
      -(modelEigenPair hb' m' o (r + 1)).1 := by
  have hflux1 := sphereBoundaryFlux_pos hb' hfin' hconn' o (r + 1)
  have hflux0 := sphereBoundaryFlux_pos hb' hfin' hconn' o r
  have hsm1 := sphereMeasure_pos hb' hm' o (r + 1) (finite_graphSphere hb' hfin' hconn' o (r + 1))
    (nonempty_graphSphere_of_infinite hb' hfin' hconn' o (r + 1))
  have hd1 : (modelEigenPair hb' m' o (r + 1)).1 - (modelEigenPair hb' m' o (r + 2)).1 =
      -((modelEigenPair hb' m' o (r + 1)).2 / sphereBoundaryFlux b' hb' o (r + 1)) := by
    change (modelEigenPair hb' m' o (r + 1)).1 - ((modelEigenPair hb' m' o (r + 1)).1 +
      (modelEigenPair hb' m' o (r + 1)).2 / sphereBoundaryFlux b' hb' o (r + 1)) = _
    ring
  have hd0 : (modelEigenPair hb' m' o (r + 1)).1 - (modelEigenPair hb' m' o r).1 =
      (modelEigenPair hb' m' o r).2 / sphereBoundaryFlux b' hb' o r := by
    change ((modelEigenPair hb' m' o r).1 +
      (modelEigenPair hb' m' o r).2 / sphereBoundaryFlux b' hb' o r) -
      (modelEigenPair hb' m' o r).1 = _
    ring
  have hS1 : (modelEigenPair hb' m' o (r + 1)).2 = (modelEigenPair hb' m' o r).2 +
      sphereMeasure b' hb' m' o (r + 1) * (modelEigenPair hb' m' o (r + 1)).1 := rfl
  rw [hd1, hd0, modelOuterCurvature_def, modelInnerCurvature_succ, hS1]
  field_simp [hflux1.ne', hflux0.ne', hsm1.ne']
  ring

private lemma modelEigen_sum_le_ballMeasure_mul [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) (r : ℕ) :
    (modelEigenPair hb' m' o r).2 ≤
      ballMeasure b' hb' m' o r * (modelEigenPair hb' m' o r).1 := by
  induction r with
  | zero =>
    have hb0 : ballMeasure b' hb' m' o 0 = sphereMeasure b' hb' m' o 0 := by
      rw [ballMeasure_eq_sum_sphereMeasure hb' hfin' hconn' m' o 0, Finset.range_one,
        Finset.sum_singleton]
    change sphereMeasure b' hb' m' o 0 ≤ ballMeasure b' hb' m' o 0 * 1
    rw [hb0, mul_one]
  | succ r ih =>
    have hstep := (modelEigen_strictMono hb' hfin' hconn' hm' o (Nat.lt_succ_self r)).le
    have hbm_nn := (ballMeasure_pos hb' hfin' hconn' hm' o r).le
    change (modelEigenPair hb' m' o r).2 +
      sphereMeasure b' hb' m' o (r + 1) * (modelEigenPair hb' m' o (r + 1)).1 ≤
      ballMeasure b' hb' m' o (r + 1) * (modelEigenPair hb' m' o (r + 1)).1
    rw [ballMeasure_succ hb' hfin' hconn' m' o r, add_mul]
    nlinarith

private lemma ballMeasure_le_modelEigen_sum [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) (r : ℕ) :
    ballMeasure b' hb' m' o r ≤ (modelEigenPair hb' m' o r).2 := by
  induction r with
  | zero =>
    have hb0 : ballMeasure b' hb' m' o 0 = sphereMeasure b' hb' m' o 0 := by
      rw [ballMeasure_eq_sum_sphereMeasure hb' hfin' hconn' m' o 0, Finset.range_one,
        Finset.sum_singleton]
    change ballMeasure b' hb' m' o 0 ≤ sphereMeasure b' hb' m' o 0
    rw [hb0]
  | succ r ih =>
    have hv1 := (modelEigenPair_ge_one_and_sum_pos hb' hfin' hconn' hm' o (r + 1)).1
    have hsm := (sphereMeasure_pos hb' hm' o (r + 1) (finite_graphSphere hb' hfin' hconn' o (r + 1))
      (nonempty_graphSphere_of_infinite hb' hfin' hconn' o (r + 1))).le
    change ballMeasure b' hb' m' o (r + 1) ≤ (modelEigenPair hb' m' o r).2 +
      sphereMeasure b' hb' m' o (r + 1) * (modelEigenPair hb' m' o (r + 1)).1
    rw [ballMeasure_succ hb' hfin' hconn' m' o r]
    nlinarith

private lemma modelEigen_le_exp_sum [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) (r : ℕ) :
    (modelEigenPair hb' m' o r).1 ≤
      Real.exp (∑ k ∈ Finset.range r,
        ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := by
  induction r with
  | zero => simp [modelEigenPair]
  | succ r ih =>
    let a := fun k ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k
    have hflux := sphereBoundaryFlux_pos hb' hfin' hconn' o r
    have hv_nn : 0 ≤ (modelEigenPair hb' m' o r).1 := by
      linarith [(modelEigenPair_ge_one_and_sum_pos hb' hfin' hconn' hm' o r).1]
    have hstep1 : (modelEigenPair hb' m' o (r + 1)).1 ≤
        (a r + 1) * (modelEigenPair hb' m' o r).1 := by
      change (modelEigenPair hb' m' o r).1 +
        (modelEigenPair hb' m' o r).2 / sphereBoundaryFlux b' hb' o r ≤ _
      have hle := div_le_div_of_nonneg_right
        (modelEigen_sum_le_ballMeasure_mul hb' hfin' hconn' hm' o r) hflux.le
      have hrew : (ballMeasure b' hb' m' o r * (modelEigenPair hb' m' o r).1) /
          sphereBoundaryFlux b' hb' o r = a r * (modelEigenPair hb' m' o r).1 := by
        simp only [a, div_mul_eq_mul_div]
      linarith
    rw [Finset.sum_range_succ, Real.exp_add]
    calc
      (modelEigenPair hb' m' o (r + 1)).1
          ≤ (a r + 1) * (modelEigenPair hb' m' o r).1 := hstep1
      _ ≤ Real.exp (a r) * (modelEigenPair hb' m' o r).1 :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a r)) hv_nn
      _ ≤ Real.exp (a r) * Real.exp (∑ k ∈ Finset.range r, a k) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (∑ k ∈ Finset.range r, a k) * Real.exp (a r) := mul_comm _ _

private lemma one_add_sum_le_modelEigen [Infinite Y] (hb' : IsGraphWeight b')
    (hfin' : IsLocallyFiniteWeight b') (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ}
    (hm' : ∀ y, 0 < m' y) (o : Y) (r : ℕ) :
    1 + ∑ k ∈ Finset.range r, ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k ≤
      (modelEigenPair hb' m' o r).1 := by
  induction r with
  | zero => simp [modelEigenPair]
  | succ r ih =>
    rw [Finset.sum_range_succ]
    change _ ≤ (modelEigenPair hb' m' o r).1 +
      (modelEigenPair hb' m' o r).2 / sphereBoundaryFlux b' hb' o r
    have hstep := div_le_div_of_nonneg_right
      (ballMeasure_le_modelEigen_sum hb' hfin' hconn' hm' o r)
      (sphereBoundaryFlux_pos hb' hfin' hconn' o r).le
    linarith

/-- **Theorem 4.5 (Theorem 6 in [KLW], stronger curvature outside a finite ball)**: if an infinite
connected locally finite graph $G$ has stronger curvature growth than a stochastically incomplete
model graph $\tilde{G}$ from radius $R$, then $G$ is stochastically incomplete. -/
theorem not_isStochasticallyComplete_of_hasStrongerCurvatureFrom [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o) {R : ℕ}
    (hcurv : HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R)
    (hnot : ¬ IsStochasticallyComplete b' m') : ¬ IsStochasticallyComplete b m := by
  have : Infinite Y := infinite_of_not_isStochasticallyComplete hb' hfin' hconn' hm' hnot
  rw [hasStrongerCurvatureFrom_iff] at hcurv
  have hsumm :
      Summable (fun k : ℕ ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := by
    rwa [isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux hb' hfin' hconn' hm' hmod,
      not_not] at hnot
  let v : ℕ → ℝ := fun r ↦ (modelEigenPair hb' m' o r).1
  have hv_strict : StrictMono v := modelEigen_strictMono hb' hfin' hconn' hm' o
  have hv_ge1 : ∀ r, 1 ≤ v r := fun r ↦
    (modelEigenPair_ge_one_and_sum_pos hb' hfin' hconn' hm' o r).1
  have hv_bdd : ∀ r, v r ≤
      Real.exp (∑' k : ℕ, ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := fun r ↦
    (modelEigen_le_exp_sum hb' hfin' hconn' hm' o r).trans (Real.exp_le_exp.mpr
      (hsumm.sum_le_tsum (Finset.range r) fun k _ ↦
        div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o k).le
          (sphereBoundaryFlux_pos hb' hfin' hconn' o k).le))
  let φ : ℕ → ℝ := fun r ↦ max (v r - v R) 0
  let w : X → ℝ := fun x ↦ φ ((supportGraph b hb).dist x₀ x)
  have hw_nn : ∀ x, 0 ≤ w x := fun _ ↦ le_max_right _ _
  have hw_bdd : BddAbove (Set.range w) := by
    refine ⟨Real.exp (∑' k : ℕ, ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k), ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only [w, φ]
    have h1 := hv_bdd ((supportGraph b hb).dist x₀ x)
    have h2 := hv_ge1 R
    exact max_le (by linarith) (Real.exp_pos _).le
  have hw_sub : ∀ x, weightedFormalLaplacian b m w x + 1 * w x ≤ 0 := by
    intro x
    set r := (supportGraph b hb).dist x₀ x with hr_def
    by_cases hle : r ≤ R
    · have hwx : w x = 0 := max_eq_right (sub_nonpos.mpr (hv_strict.monotone hle))
      have hlap : weightedFormalLaplacian b m w x ≤ 0 := by
        rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hm x).le)
          (Finset.sum_nonpos fun y _ ↦
            mul_nonpos_of_nonneg_of_nonpos (hb.nonneg x y) (by linarith [hw_nn y]))
      linarith
    · have hr_ge : R + 1 ≤ r := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hxS : x ∈ graphSphere b hb x₀ (k + 1) :=
        (mem_graphSphere_iff b hb x₀ (k + 1) x).mpr (hr_def.symm.trans hk)
      have hφ_eq : ∀ n, R ≤ n → φ n = v n - v R := fun n hn ↦
        max_eq_left (sub_nonneg.mpr (hv_strict.monotone hn))
      have hwx : w x = v (k + 1) - v R := by
        change φ r = v (k + 1) - v R
        rw [hk]
        exact hφ_eq (k + 1) (by omega)
      have hlap : weightedFormalLaplacian b m w x =
          outerCurvature b hb m x₀ x * (v (k + 1) - v (k + 2)) +
            innerCurvature b hb m x₀ x * (v (k + 1) - v k) := by
        rw [laplacian_of_radial hb hfin hconn m x₀ x (Nat.succ_pos k) hxS (fun _ ↦ rfl),
          hφ_eq (k + 1) (by omega), hφ_eq (k + 2) (by omega), Nat.succ_sub_one,
          hφ_eq k (by omega)]
        ring
      have hcurv_x := hcurv (k + 1) (by omega) x hxS
      have ht1 := mul_le_mul_of_nonpos_right hcurv_x.1
        (sub_nonpos.mpr (hv_strict (Nat.lt_succ_self (k + 1))).le)
      have ht2 := mul_le_mul_of_nonneg_right hcurv_x.2
        (sub_nonneg.mpr (hv_strict (Nat.lt_succ_self k)).le)
      have heig := modelEigen_radial_eq hb' hfin' hconn' hm' o k
      linarith [hv_ge1 R]
  intro hsc
  have hzero := (isStochasticallyComplete_iff_forall_subsolution_eq_zero hb hfin hm).mp hsc
    1 zero_lt_one w hw_nn hw_bdd hw_sub
  obtain ⟨x₁, hx₁⟩ := nonempty_graphSphere_of_infinite hb hfin hconn x₀ (R + 1)
  have hwx₁ : w x₁ = v (R + 1) - v R := by
    change φ ((supportGraph b hb).dist x₀ x₁) = v (R + 1) - v R
    rw [(mem_graphSphere_iff b hb x₀ (R + 1) x₁).mp hx₁]
    exact max_eq_left (sub_nonneg.mpr (hv_strict (Nat.lt_succ_self R)).le)
  linarith [hzero x₁, hv_strict (Nat.lt_succ_self R)]

/-- **Theorem 4.5 (outside a finite set, stronger curvature)**: if an infinite connected locally
finite graph has stronger curvature growth than a stochastically incomplete model graph outside a
finite set, then it is stochastically incomplete. -/
theorem not_isStochasticallyComplete_of_hasStrongerCurvatureOutside [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasStrongerCurvatureOutside b hb m b' hb' m' o)
    (hnot : ¬ IsStochasticallyComplete b' m') : ¬ IsStochasticallyComplete b m := by
  obtain ⟨_, _, hfrom⟩ := (hasStrongerCurvatureOutside_iff ..).mp hcurv
  exact not_isStochasticallyComplete_of_hasStrongerCurvatureFrom hb hfin hconn hm hb' hfin' hconn'
    hm' hmod hfrom hnot

/-- **Theorem 4.5 (`\label{comp_stoc}`, global stronger curvature)**: if $G$ has stronger curvature
growth than a stochastically incomplete model graph $\tilde{G}$, then $G$ is stochastically
incomplete. -/
theorem not_isStochasticallyComplete_of_hasStrongerCurvature
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasStrongerCurvature b hb m b' hb' m' o)
    (hnot : ¬ IsStochasticallyComplete b' m') : ¬ IsStochasticallyComplete b m := by
  have : Infinite Y := infinite_of_not_isStochasticallyComplete hb' hfin' hconn' hm' hnot
  obtain ⟨_, hfrom⟩ := (hasStrongerCurvature_iff ..).mp hcurv
  have : Infinite X := infinite_of_hasStrongerCurvatureFrom_zero hb hm hb' hfin' hconn' hm' hfrom
  exact not_isStochasticallyComplete_of_hasStrongerCurvatureFrom hb hfin hconn hm hb' hfin' hconn'
    hm' hmod hfrom hnot

/-- **Theorem 4.5 (Theorem 6 in [KLW], weaker curvature outside a finite ball)**: if a connected
locally finite graph $G$ has weaker curvature growth than a stochastically complete model graph
$\tilde{G}$ from radius $R$, then $G$ is stochastically complete. -/
theorem isStochasticallyComplete_of_hasWeakerCurvatureFrom
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o) {R : ℕ}
    (hcurv : HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R)
    (hsc : IsStochasticallyComplete b' m') : IsStochasticallyComplete b m := by
  classical
  rcases finite_or_infinite X with hF | hI
  · exact isStochasticallyComplete_of_not_isNonParabolic hb hfin hm hconn
      (not_isNonParabolic_of_finite hb hfin hconn hm)
  · have : Infinite Y := infinite_of_hasWeakerCurvatureFrom hb hfin hconn hm hb' hcurv
    rw [hasWeakerCurvatureFrom_iff] at hcurv
    have hnsumm :
        ¬ Summable (fun k : ℕ ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) :=
      (isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux hb' hfin' hconn' hm'
        hmod).mp hsc
    let v : ℕ → ℝ := fun r ↦ (modelEigenPair hb' m' o r).1
    have hv_strict : StrictMono v := modelEigen_strictMono hb' hfin' hconn' hm' o
    have hv_ge1 : ∀ r, 1 ≤ v r := fun r ↦
      (modelEigenPair_ge_one_and_sum_pos hb' hfin' hconn' hm' o r).1
    have hv_unbdd : ∀ M : ℝ, ∃ N : ℕ, max R 1 < N ∧ M ≤ v N := by
      intro M
      by_contra hnot
      push Not at hnot
      refine hnsumm (summable_of_sum_range_le
        (c := max M (v (max R 1 + 1)))
        (fun k ↦ div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o k).le
          (sphereBoundaryFlux_pos hb' hfin' hconn' o k).le) fun N ↦ ?_)
      have h1 := one_add_sum_le_modelEigen hb' hfin' hconn' hm' o N
      by_cases hN : max R 1 < N
      · linarith [hnot N hN, le_max_left M (v (max R 1 + 1))]
      · have h2 : v N ≤ v (max R 1 + 1) := hv_strict.monotone (by omega)
        linarith [le_max_right M (v (max R 1 + 1))]
    rw [isStochasticallyComplete_iff_forall_eigenfunction_eq_zero hb hfin hm]
    intro u hu_nn hu_bdd hu_eig
    let s : ℝ := sSup (Set.range u)
    have hu_le_s : ∀ x, u x ≤ s := fun x ↦ le_csSup hu_bdd ⟨x, rfl⟩
    by_contra hne_all
    push Not at hne_all
    obtain ⟨z₀, hz₀⟩ := hne_all
    have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_le_of_ne (hu_nn z₀) (Ne.symm hz₀)) (hu_le_s z₀)
    have hu_lt_s : ∀ x, u x < s := fun x ↦ lt_of_le_of_ne (hu_le_s x) fun heq ↦ by
      have hlap_nn : 0 ≤ weightedFormalLaplacian b m u x := by
        rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
        exact mul_nonneg (inv_nonneg.mpr (hm x).le) (Finset.sum_nonneg fun y _ ↦
          mul_nonneg (hb.nonneg x y) (by linarith [hu_le_s y]))
      linarith [hu_eig x]
    let R' : ℕ := max R 1
    let K : Finset X := (finite_graphBall hb hfin hconn x₀ R').toFinset
    have hK_ne : K.Nonempty := ⟨x₀, (finite_graphBall hb hfin hconn x₀ R').mem_toFinset.mpr
      (mem_graphBall_self hb x₀ R')⟩
    obtain ⟨x_max, _, hmax⟩ := K.exists_max_image u hK_ne
    let c : ℝ := (u x_max + s) / 2
    have hM0_lt_c : u x_max < c := by dsimp only [c]; linarith [hu_lt_s x_max]
    have hc_lt_s : c < s := by dsimp only [c]; linarith [hu_lt_s x_max]
    have hc_pos : 0 < c := by dsimp only [c]; linarith [hu_nn x_max]
    have hu_le_c : ∀ x : X, u x ≤ c := by
      intro x
      by_contra hgt
      push Not at hgt
      have hvx_pos : 0 < v ((supportGraph b hb).dist x₀ x) := by
        linarith [hv_ge1 ((supportGraph b hb).dist x₀ x)]
      let ε : ℝ := (u x - c) / (2 * v ((supportGraph b hb).dist x₀ x))
      have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
      obtain ⟨N, _, hvN⟩ := hv_unbdd (s / ε)
      let N' : ℕ := max N ((supportGraph b hb).dist x₀ x + 1)
      have hvN' : s ≤ ε * v N' :=
        (div_le_iff₀' hε_pos).mp (hvN.trans (hv_strict.monotone (le_max_left _ _)))
      let S : Finset X := (finite_graphBall hb hfin hconn x₀ (N' - 1)).toFinset \ K
      let vrad : X → ℝ := fun y ↦ v ((supportGraph b hb).dist x₀ y)
      let h : X → ℝ := fun y ↦ c + ε * vrad y - u y
      have hh_out : ∀ y, y ∉ S → 0 ≤ h y := by
        intro y hy
        simp only [S, Finset.mem_sdiff, (finite_graphBall hb hfin hconn x₀ _).mem_toFinset,
          mem_graphBall_iff, not_and, not_not] at hy
        by_cases hyB : (supportGraph b hb).dist x₀ y ≤ N' - 1
        · have huy : u y ≤ u x_max := hmax y (hy hyB)
          have hvy : 0 ≤ ε * vrad y :=
            mul_nonneg hε_pos.le
              (by dsimp only [vrad]; linarith [hv_ge1 ((supportGraph b hb).dist x₀ y)])
          dsimp only [h]; linarith
        · have hge : N' ≤ (supportGraph b hb).dist x₀ y := by omega
          have hvy : s ≤ ε * vrad y :=
            hvN'.trans (mul_le_mul_of_nonneg_left (hv_strict.monotone hge) hε_pos.le)
          dsimp only [h]; linarith [hu_le_s y]
      have hh_in : ∀ y ∈ S, 0 ≤ weightedFormalLaplacian b m h y + 1 * h y := by
        intro y hy
        have hyK : y ∉ K := (Finset.mem_sdiff.mp hy).2
        have hgtR' : R' < (supportGraph b hb).dist x₀ y := by
          by_contra hle
          exact hyK ((finite_graphBall hb hfin hconn x₀ R').mem_toFinset.mpr
            ((mem_graphBall_iff b hb x₀ R' y).mpr (by omega)))
        set r := (supportGraph b hb).dist x₀ y with hr_def
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have hyS : y ∈ graphSphere b hb x₀ (k + 1) :=
          (mem_graphSphere_iff b hb x₀ (k + 1) y).mpr (hr_def.symm.trans hk)
        have hcurv_y := hcurv (k + 1) (by omega) y hyS
        have hlap_vrad : -vrad y ≤ weightedFormalLaplacian b m vrad y := by
          have hvrad_y : vrad y = v (k + 1) := by simp only [vrad, hr_def.symm, hk]
          rw [hvrad_y, laplacian_of_radial hb hfin hconn m x₀ y (Nat.succ_pos k) hyS (fun _ ↦ rfl),
            Nat.succ_sub_one]
          have ht1 := mul_le_mul_of_nonpos_right hcurv_y.1
            (sub_nonpos.mpr (hv_strict (Nat.lt_succ_self (k + 1))).le)
          have ht2 := mul_le_mul_of_nonneg_right hcurv_y.2
            (sub_nonneg.mpr (hv_strict (Nat.lt_succ_self k)).le)
          have heig := modelEigen_radial_eq hb' hfin' hconn' hm' o k
          linarith
        have hfun : h = (fun _ ↦ c) + (ε • vrad) - u := by ext z; simp [h]
        have hlap_h : weightedFormalLaplacian b m h y =
            ε * weightedFormalLaplacian b m vrad y - weightedFormalLaplacian b m u y := by
          rw [hfun, weightedFormalLaplacian_sub hb m (hfin.inFormalDomain _)
              (hfin.inFormalDomain _),
            weightedFormalLaplacian_add hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
            weightedFormalLaplacian_const, zero_add, weightedFormalLaplacian_smul]
        have h1 : 0 ≤ ε * (weightedFormalLaplacian b m vrad y + vrad y) :=
          mul_nonneg hε_pos.le (by linarith)
        have h2 : weightedFormalLaplacian b m u y + u y = 0 := hu_eig y
        dsimp only [h]
        linarith
      have hhx : 0 ≤ h x := by
        by_cases hxS : x ∈ S
        · exact nonneg_of_weightedFormalLaplacian_add_smul_nonneg_on hb hfin hm zero_lt_one hh_in
            (fun _ _ z hz _ ↦ hh_out z hz) x hxS
        · exact hh_out x hxS
      have hε_mul : ε * vrad x = (u x - c) / 2 := by
        simp only [ε, vrad]; field_simp [hvx_pos.ne']
      dsimp only [h] at hhx
      linarith
    have hs_le_c : s ≤ c := csSup_le (Set.range_nonempty u) fun _ ⟨x, hx⟩ ↦ hx ▸ hu_le_c x
    linarith

/-- **Theorem 4.5 (outside a finite set, weaker curvature)**: if a connected locally finite graph
has weaker curvature growth than a stochastically complete model graph outside a finite set, then
it is stochastically complete. -/
theorem isStochasticallyComplete_of_hasWeakerCurvatureOutside
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasWeakerCurvatureOutside b hb m b' hb' m' o)
    (hsc : IsStochasticallyComplete b' m') : IsStochasticallyComplete b m := by
  obtain ⟨_, _, hfrom⟩ := (hasWeakerCurvatureOutside_iff ..).mp hcurv
  exact isStochasticallyComplete_of_hasWeakerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm'
    hmod hfrom hsc

/-- **Theorem 4.5 (`\label{comp_stoc}`, global weaker curvature)**: if $G$ has weaker curvature
growth than a stochastically complete model graph $\tilde{G}$, then $G$ is stochastically
complete. -/
theorem isStochasticallyComplete_of_hasWeakerCurvature
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasWeakerCurvature b hb m b' hb' m' o)
    (hsc : IsStochasticallyComplete b' m') : IsStochasticallyComplete b m := by
  obtain ⟨_, hfrom⟩ := (hasWeakerCurvature_iff ..).mp hcurv
  exact isStochasticallyComplete_of_hasWeakerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm'
    hmod hfrom hsc

end Theorem45

/-! ### Theorem 4.6 and Remark 4.7: $L^1$-Liouville Comparison via Mean Exit Time -/

section Theorem46

variable {X Y : Type*} {b : X → X → ℝ} {b' : Y → Y → ℝ}

/-- **Theorem 4.6(1) / Remark 4.7(1)** (from radius $R$): if $G$ has weaker curvature growth than an
$L^1$-Liouville model graph $\tilde{G}$ outside $B_R(x_0)$, then $G$ is $L^1$-Liouville. -/
theorem isL1Liouville_of_hasWeakerCurvatureFrom
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o) {R : ℕ}
    (hcurv : HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R)
    (hliouv : IsL1Liouville b' m') : IsL1Liouville b m :=
  isL1Liouville_of_isStochasticallyComplete hb hfin hconn hm
    (isStochasticallyComplete_of_hasWeakerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm' hmod
      hcurv
      ((isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph hb' hfin' hconn' hm' hmod).mp
        hliouv))

/-- **Remark 4.7(1)**: if $G$ has weaker curvature growth than an $L^1$-Liouville model graph
$\tilde{G}$ outside a finite set, then $G$ is $L^1$-Liouville. -/
theorem isL1Liouville_of_hasWeakerCurvatureOutside
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasWeakerCurvatureOutside b hb m b' hb' m' o)
    (hliouv : IsL1Liouville b' m') : IsL1Liouville b m := by
  obtain ⟨_, _, hfrom⟩ := (hasWeakerCurvatureOutside_iff ..).mp hcurv
  exact isL1Liouville_of_hasWeakerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm' hmod hfrom
    hliouv

/-- **Theorem 4.6(1)**: if $G$ has weaker curvature growth than an
$L^1$-Liouville model graph $\tilde{G}$, then $G$ is $L^1$-Liouville. -/
theorem isL1Liouville_of_hasWeakerCurvature
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasWeakerCurvature b hb m b' hb' m' o)
    (hliouv : IsL1Liouville b' m') : IsL1Liouville b m := by
  obtain ⟨_, hfrom⟩ := (hasWeakerCurvature_iff ..).mp hcurv
  exact isL1Liouville_of_hasWeakerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm' hmod hfrom
    hliouv

/-- **Theorem 4.6(2)**: if $G$ has stronger curvature growth than a model
graph $\tilde{G}$ which is not $L^1$-Liouville, then $G$ is not $L^1$-Liouville. Proved by
transplanting the finite-ball model mean exit time $F_R(r) = \sum_{k=r}^{R-1}
\tilde{m}(B_k) / \partial \tilde{B}(k)$ and passing to the limit $R \to \infty$. -/
theorem not_isL1Liouville_of_hasStrongerCurvature
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasStrongerCurvature b hb m b' hb' m' o)
    (hnot : ¬ IsL1Liouville b' m') : ¬ IsL1Liouville b m := by
  have : Infinite Y := infinite_of_not_isL1Liouville hb' hfin' hconn' hm' hnot
  obtain ⟨x₀, hfrom⟩ := (hasStrongerCurvature_iff ..).mp hcurv
  have : Infinite X := infinite_of_hasStrongerCurvatureFrom_zero hb hm hb' hfin' hconn' hm' hfrom
  have hsumm :
      Summable (fun k : ℕ ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := by
    have hnot_sc : ¬ IsStochasticallyComplete b' m' := by
      rwa [← isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph hb' hfin' hconn' hm' hmod]
    rwa [isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux hb' hfin' hconn' hm' hmod,
      not_not] at hnot_sc
  let a : ℕ → ℝ := fun k ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o k).le
      (sphereBoundaryFlux_pos hb' hfin' hconn' o k).le
  have hFR_le : ∀ R : ℕ, ballMeanExitTime b hb hfin hconn m x₀ R x₀ ≤ ∑' k : ℕ, a k := by
    intro R
    cases R with
    | zero =>
      have h0 : ballMeanExitTime b hb hfin hconn m x₀ 0 x₀ = 0 := by
        refine ballMeanExitTime_eq_zero_of_notMem_subgraphInterior hb hfin hconn m x₀ 0 fun hx₀ ↦ ?_
        rw [mem_subgraphInterior_iff] at hx₀
        have hpos : 0 < outerCurvature b hb m x₀ x₀ :=
          lt_of_lt_of_le (modelOuterCurvature_pos hb' hfin' hconn' hm' o 0)
            (((hasStrongerCurvatureFrom_iff ..).mp hfrom 0 le_rfl x₀
              (mem_graphSphere_self hb x₀)).1)
        obtain ⟨y, hy, hby⟩ :=
          exists_adj_succ_of_outerCurvature_pos hb hm (mem_graphSphere_self hb x₀) hpos
        have hynot : y ∉ graphBall b hb x₀ 0 := by
          rw [mem_graphBall_iff, (mem_graphSphere_iff b hb x₀ 1 y).mp hy]; omega
        have h0' := hx₀.2 y hynot
        rw [hb.symm] at h0'
        linarith
      rw [h0]
      exact tsum_nonneg ha_nn
    | succ R =>
      let FR : ℕ → ℝ := fun r ↦ ∑ k ∈ Finset.Ico r (R + 1), a k
      let S := ((finite_graphBall hb hfin hconn x₀ (R + 1)).subset
        (subgraphInterior_subset b _)).toFinset
      have hS_eq : (S : Set X) = graphBall b hb x₀ R := by
        simp only [S, Set.Finite.coe_toFinset]
        exact (subgraphInterior_graphBall_succ_of_hasStrongerCurvature hb hconn hm hb' hfin'
          hconn' hm' hfrom (Nat.zero_le (R + 1))).1
      have hlap_FR : ∀ x ∈ S,
          1 ≤ weightedFormalLaplacian b m (fun y ↦ FR ((supportGraph b hb).dist x₀ y)) x := by
        intro x hx
        have hleR : (supportGraph b hb).dist x₀ x ≤ R := by
          have hmem : x ∈ (S : Set X) := hx
          rw [hS_eq, mem_graphBall_iff] at hmem
          exact hmem
        set r := (supportGraph b hb).dist x₀ x with hr_def
        have hxS : x ∈ graphSphere b hb x₀ r := (mem_graphSphere_iff b hb x₀ r x).mpr hr_def.symm
        have hcurv_x := (hasStrongerCurvatureFrom_iff ..).mp hfrom r (Nat.zero_le r) x hxS
        refine one_le_laplacian_of_radial_diff hb hfin hconn hb' hfin' hconn' hm' hxS
          hcurv_x.1 hcurv_x.2 ?_ ?_
        · simp only [FR]
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : r < R + 1)]
          ring
        · intro hr1
          simp only [FR]
          have h := Finset.sum_eq_sum_Ico_succ_bot (f := a) (by omega : r - 1 < R + 1)
          rw [show r - 1 + 1 = r by omega] at h
          linarith
      have hcmp := dirichletMeanExitTimeFinReal_le_of_weightedFormalLaplacian_ge hb hfin hm
        (ExitsFinset.of_connected_of_infinite hconn S)
        (fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ ha_nn k) hlap_FR x₀
      refine hcmp.trans ?_
      rw [SimpleGraph.dist_self]
      exact hsumm.sum_le_tsum (Finset.Ico 0 (R + 1)) fun k _ ↦ ha_nn k
  have hmean_le : meanExitTime b m x₀ ≤ ENNReal.ofReal (∑' k : ℕ, a k) :=
    le_of_tendsto (tendsto_ballMeanExitTime_meanExitTime hb hfin hconn hm x₀ x₀)
      (Eventually.of_forall fun R ↦ ENNReal.ofReal_le_ofReal (hFR_le R))
  rw [isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀]
  exact (lt_of_le_of_lt hmean_le ENNReal.ofReal_lt_top).ne

/-- **Remark 4.7(2)** (from radius $R$): if an infinite connected locally finite graph $G$ has
stronger curvature growth than a model graph $\tilde{G}$ outside $B_R(x_0)$ and $\tilde{G}$ is not
$L^1$-Liouville, then $G$ is not $L^1$-Liouville. -/
theorem not_isL1Liouville_of_hasStrongerCurvatureFrom [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) {x₀ : X}
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o) {R : ℕ}
    (hcurv : HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R)
    (hnot : ¬ IsL1Liouville b' m') : ¬ IsL1Liouville b m := by
  classical
  have : Infinite Y := infinite_of_not_isL1Liouville hb' hfin' hconn' hm' hnot
  have hnot_sc' : ¬ IsStochasticallyComplete b' m' := by
    rwa [← isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph hb' hfin' hconn' hm' hmod]
  have hnot_sc : ¬ IsStochasticallyComplete b m :=
    not_isStochasticallyComplete_of_hasStrongerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm'
      hmod hcurv hnot_sc'
  have hnp : IsNonParabolic b m := by
    by_contra hpar
    exact hnot_sc (isStochasticallyComplete_of_not_isNonParabolic hb hfin hm hconn hpar)
  have hsumm :
      Summable (fun k : ℕ ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k) := by
    rwa [isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux hb' hfin' hconn' hm' hmod,
      not_not] at hnot_sc'
  let a : ℕ → ℝ := fun k ↦ ballMeasure b' hb' m' o k / sphereBoundaryFlux b' hb' o k
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (ballMeasure_pos hb' hfin' hconn' hm' o k).le
      (sphereBoundaryFlux_pos hb' hfin' hconn' o k).le
  let F : ℕ → ℝ := fun r ↦ ∑' k : ℕ, if r ≤ k then a k else 0
  have hF_nn : ∀ r, 0 ≤ F r := fun r ↦
    tsum_nonneg fun k ↦ by split_ifs <;> [exact ha_nn k; exact le_rfl]
  let R' : ℕ := max R 1
  let K : Finset X := (finite_graphBall hb hfin hconn x₀ (R' - 1)).toFinset
  let f : X → ℝ := fun x ↦ F ((supportGraph b hb).dist x₀ x)
  have hf_lap_out : ∀ x, x ∉ K → 1 ≤ weightedFormalLaplacian b m f x := by
    intro x hx
    have hr_ge : R' ≤ (supportGraph b hb).dist x₀ x := by
      have hnotle : ¬ (supportGraph b hb).dist x₀ x ≤ R' - 1 := fun h ↦
        hx ((finite_graphBall hb hfin hconn x₀ (R' - 1)).mem_toFinset.mpr
          ((mem_graphBall_iff b hb x₀ (R' - 1) x).mpr h))
      omega
    set r := (supportGraph b hb).dist x₀ x with hr_def
    have hxS : x ∈ graphSphere b hb x₀ r := (mem_graphSphere_iff b hb x₀ r x).mpr hr_def.symm
    have hcurv_x := (hasStrongerCurvatureFrom_iff ..).mp hcurv r (by omega) x hxS
    refine one_le_laplacian_of_radial_diff hb hfin hconn hb' hfin' hconn' hm' hxS
      hcurv_x.1 hcurv_x.2 (tail_tsum_sub_succ ha_nn hsumm r) fun hr1 ↦ ?_
    have h := tail_tsum_sub_succ ha_nn hsumm (r - 1)
    rw [show r - 1 + 1 = r by omega] at h
    linarith
  let M : ℝ := ∑ z ∈ K, max (1 - weightedFormalLaplacian b m f z) 0
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hM_ge : ∀ z ∈ K, 1 - weightedFormalLaplacian b m f z ≤ M := fun z hz ↦
    (le_max_left _ _).trans
      (Finset.single_le_sum (fun w _ ↦ le_max_right (1 - weightedFormalLaplacian b m f w) 0) hz)
  let h : X → ℝ := fun x ↦ ∑ z ∈ K, m z * (greenKernel b m z x).toReal
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (hm z).le ENNReal.toReal_nonneg
  have hh_lap : ∀ x, weightedFormalLaplacian b m h x = if x ∈ K then 1 else 0 := by
    intro x
    have h1 : weightedFormalLaplacian b m h x =
        ∑ z ∈ K, m z * weightedFormalLaplacian b m (fun y ↦ (greenKernel b m z y).toReal) x := by
      change weightedFormalLaplacian b m
        (fun y ↦ ∑ z ∈ K, (m z • fun w ↦ (greenKernel b m z w).toReal) y) x = _
      rw [weightedFormalLaplacian_sum hb hfin]
      exact Finset.sum_congr rfl fun z _ ↦ weightedFormalLaplacian_smul b m (m z) _ x
    rw [h1]
    have h2 :
        (∑ z ∈ K, m z * weightedFormalLaplacian b m (fun y ↦ (greenKernel b m z y).toReal) x) =
        ∑ z ∈ K, if z = x then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [weightedFormalLaplacian_greenKernel_toReal hb hfin hm hconn hnp z x]
      split_ifs
      · exact mul_inv_cancel₀ (hm z).ne'
      · ring
    rw [h2]
    simp
  let u : X → ℝ := fun x ↦ f x + M * h x
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ add_nonneg (hF_nn _) (mul_nonneg hM_nn (hh_nn x))
  have hu_lap : ∀ x, 1 ≤ weightedFormalLaplacian b m u x := by
    intro x
    have hfun : u = f + (M • h) := by ext y; simp [u]
    rw [hfun, weightedFormalLaplacian_add hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
      weightedFormalLaplacian_smul, hh_lap x]
    split_ifs with hxK
    · linarith [hM_ge x hxK]
    · linarith [hf_lap_out x hxK]
  have hmean_lt : meanExitTime b m x₀ < ⊤ :=
    lt_of_le_of_lt
      (meanExitTime_le_of_weightedFormalLaplacian_ge hb hfin hm hconn hu_nn hu_lap x₀)
      ENNReal.ofReal_lt_top
  rw [isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀]
  exact hmean_lt.ne

/-- **Remark 4.7(2)**: if an infinite connected locally finite graph $G$ has stronger curvature
growth than a model graph $\tilde{G}$ outside a finite set and $\tilde{G}$ is not $L^1$-Liouville,
then $G$ is not $L^1$-Liouville. -/
theorem not_isL1Liouville_of_hasStrongerCurvatureOutside [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hb' : IsGraphWeight b') (hfin' : IsLocallyFiniteWeight b')
    (hconn' : (supportGraph b' hb').Connected) {m' : Y → ℝ} (hm' : ∀ y, 0 < m' y) {o : Y}
    (hmod : IsModelGraph b' hb' m' o)
    (hcurv : HasStrongerCurvatureOutside b hb m b' hb' m' o)
    (hnot : ¬ IsL1Liouville b' m') : ¬ IsL1Liouville b m := by
  obtain ⟨_, _, hfrom⟩ := (hasStrongerCurvatureOutside_iff ..).mp hcurv
  exact not_isL1Liouville_of_hasStrongerCurvatureFrom hb hfin hconn hm hb' hfin' hconn' hm' hmod
    hfrom hnot

end Theorem46

end Papers.arxiv_2305_01300
