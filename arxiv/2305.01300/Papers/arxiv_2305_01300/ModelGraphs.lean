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

public import Papers.arxiv_2305_01300.Liouville

/-!
# Model Graphs, Stochastic Completeness, and the Glued Conformal Counterexample

This module formalizes Subsection 3.1 of Adriani–Setti (`arXiv:2305.01300v1`):
the explicit radial Green kernel formula on model graphs (Equation (1)), the mean exit time
series on model graphs, the Keller–Lenz–Wojciechowski characterization of stochastic completeness
on model graphs (Theorem 3.4), the equivalence of the
$L^1$-Liouville property and stochastic completeness on model graphs (Theorem 3.5), and the glued
graph conformal-measure counterexample showing that the $L^1$-Liouville property does not imply
stochastic completeness in general (Example 3.6). All results are proved under
standard Lean axioms.

## Main declarations

- **Radial Green kernel and mean exit time**:
  - `Papers.arxiv_2305_01300.dirichletGreenKernelFinReal_modelGraph`
  - `Papers.arxiv_2305_01300.greenKernel_modelGraph` (Equation (1))
  - `Papers.arxiv_2305_01300.greenKernel_modelGraph_add` (Equation (1), shifted form)
  - `Papers.arxiv_2305_01300.meanExitTime_modelGraph`
- **Stochastic completeness on model graphs (Theorem 3.4)**:
  - `Papers.arxiv_2305_01300.isStochasticallyComplete_iff_tsum_ballMeasure_div_flux_eq_top`
  - `Papers.arxiv_2305_01300.isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux`
- **Equivalence on model graphs (Theorem 3.5)**:
  - `Papers.arxiv_2305_01300.isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph`
- **Glued graph and conformal counterexample (Example 3.6)**:
  - `Papers.arxiv_2305_01300.gluedWeight`, `Papers.arxiv_2305_01300.gluedMeasure`
  - `Papers.arxiv_2305_01300.isGraphWeight_gluedWeight`,
    `Papers.arxiv_2305_01300.isLocallyFiniteWeight_gluedWeight`,
    `Papers.arxiv_2305_01300.connected_supportGraph_gluedWeight`
  - `Papers.arxiv_2305_01300.not_isStochasticallyComplete_gluedWeight`
  - `Papers.arxiv_2305_01300.example36Lambda`, `Papers.arxiv_2305_01300.example36Measure`
  - `Papers.arxiv_2305_01300.example36_not_isStochasticallyComplete_and_isL1Liouville`
  - `Papers.arxiv_2305_01300.exists_not_isStochasticallyComplete_and_isL1Liouville_glued`

## Source correspondence

Corresponds to Subsection 3.1: Equation (1),
Theorem 3.4, Theorem 3.5, and Example 3.6
of A. Adriani and A. G. Setti, *The $L^1$-Liouville property on graphs*, arXiv:2305.01300v1.
-/

public section

open Filter WeightedGraph
open scoped ENNReal

namespace Papers.arxiv_2305_01300

private lemma tsum_ofReal_ne_top_iff_summable {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x : X, ENNReal.ofReal (f x)) ≠ ⊤ ↔ Summable f := by
  constructor
  · intro hne
    have hsumm_toReal : Summable (fun x ↦ (ENNReal.ofReal (f x)).toReal) :=
      ENNReal.summable_toReal hne
    exact hsumm_toReal.congr fun x ↦ ENNReal.toReal_ofReal (hf x)
  · intro hsumm
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsumm]
    exact ENNReal.ofReal_ne_top

/-! ### Radial Green Kernel and Mean Exit Time on Model Graphs -/

section RadialGreenFormula

variable {X : Type*} {b : X → X → ℝ}

/-- Explicit finite-ball Dirichlet Green kernel formula on an infinite model graph: on the closed
ball $B_{R-1}(x_0)$ ($R > 0$), $G_{B_{R-1}}(x_0, x) = \sum_{k = d(x_0, x)}^{R - 1}
(\partial B(k))^{-1}$ when $d(x_0, x) < R$ and $0$ otherwise. -/
theorem dirichletGreenKernelFinReal_modelGraph [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) {R : ℕ} (hR : 0 < R) (x : X) :
    dirichletGreenKernelFinReal b m (finite_graphBall hb hfin hconn x₀ (R - 1)).toFinset x₀ x =
      if (supportGraph b hb).dist x₀ x < R then
        ∑ k ∈ Finset.Ico ((supportGraph b hb).dist x₀ x) R, (sphereBoundaryFlux b hb x₀ k)⁻¹
      else 0 := by
  classical
  let S : Finset X := (finite_graphBall hb hfin hconn x₀ (R - 1)).toFinset
  let φ : ℕ → ℝ := fun r ↦ ∑ k ∈ Finset.Ico r R, (sphereBoundaryFlux b hb x₀ k)⁻¹
  let u : X → ℝ := fun y ↦ φ ((supportGraph b hb).dist x₀ y)
  have hφ_eq : ∀ r : ℕ,
      φ r = if r < R then ∑ k ∈ Finset.Ico r R, (sphereBoundaryFlux b hb x₀ k)⁻¹ else 0 := by
    intro r
    split_ifs with hr
    · rfl
    · simp only [φ, Finset.Ico_eq_empty_of_le (not_lt.mp hr), Finset.sum_empty]
  have hφ_sub : ∀ r < R, φ r - φ (r + 1) = (sphereBoundaryFlux b hb x₀ r)⁻¹ := by
    intro r hr
    simp only [φ]
    rw [Finset.sum_eq_sum_Ico_succ_bot hr]
    ring
  have hexit : ExitsFinset b hb S := ExitsFinset.of_connected_of_infinite hconn S
  have hx₀S : x₀ ∈ S := (finite_graphBall hb hfin hconn x₀ (R - 1)).mem_toFinset.mpr
    (mem_graphBall_self hb x₀ (R - 1))
  have hout : ∀ y, y ∉ S → u y = 0 := by
    intro y hy
    have hnotle : ¬ (supportGraph b hb).dist x₀ y ≤ R - 1 := fun h ↦
      hy ((finite_graphBall hb hfin hconn x₀ (R - 1)).mem_toFinset.mpr
        ((mem_graphBall_iff b hb x₀ (R - 1) y).mpr h))
    have hnotlt : ¬ (supportGraph b hb).dist x₀ y < R := by omega
    simp only [u, hφ_eq, hnotlt, ↓reduceIte]
  have hlap : ∀ y ∈ S, formalLaplacian b u y = if x₀ = y then 1 else 0 := by
    intro y hy
    have hyle : (supportGraph b hb).dist x₀ y ≤ R - 1 :=
      (mem_graphBall_iff b hb x₀ (R - 1) y).mp
        ((finite_graphBall hb hfin hconn x₀ (R - 1)).mem_toFinset.mp hy)
    have hylt : (supportGraph b hb).dist x₀ y < R := by omega
    by_cases hxy : x₀ = y
    · subst hxy
      simp only [↓reduceIte]
      have hdiv := formalLaplacian_div_of_radial_root hb m x₀ (f := u) (φ := φ) (fun _ ↦ rfl)
      have hout0 : outerCurvature b hb m x₀ x₀ = modelOuterCurvature b hb m x₀ 0 :=
        outerCurvature_eq_modelOuterCurvature hb hfin hconn hm hmod (mem_graphSphere_self hb x₀)
      have hbal0 : modelOuterCurvature b hb m x₀ 0 * m x₀ = sphereBoundaryFlux b hb x₀ 0 := by
        rw [← sphereMeasure_zero hb hconn m x₀]
        exact modelOuterCurvature_mul_sphereMeasure hb hfin hconn hm x₀ 0
          ⟨x₀, mem_graphSphere_self hb x₀⟩
      have hflux0 : 0 < sphereBoundaryFlux b hb x₀ 0 :=
        sphereBoundaryFlux_pos hb hfin hconn x₀ 0
      have hfl : formalLaplacian b u x₀ =
          (modelOuterCurvature b hb m x₀ 0 * m x₀) * (φ 0 - φ 1) := by
        have h1 : formalLaplacian b u x₀ = (formalLaplacian b u x₀ / m x₀) * m x₀ :=
          (div_mul_cancel₀ _ (hm x₀).ne').symm
        rw [h1, hdiv, hout0]
        ring
      rw [hfl, hbal0, hφ_sub 0 hR, mul_inv_cancel₀ hflux0.ne']
    · simp only [hxy, ↓reduceIte]
      set r := (supportGraph b hb).dist x₀ y with hr_def
      have hr_pos : 1 ≤ r := by
        by_contra hlt
        have hr0 : r = 0 := by omega
        exact hxy (hconn.dist_eq_zero_iff.mp hr0)
      have hyS : y ∈ graphSphere b hb x₀ r := (mem_graphSphere_iff b hb x₀ r y).mpr hr_def.symm
      have hdiv := formalLaplacian_div_of_radial hb hfin hconn m x₀ y hr_pos hyS
        (f := u) (φ := φ) (fun _ ↦ rfl)
      have hout_r := outerCurvature_eq_modelOuterCurvature hb hfin hconn hm hmod hyS
      have hin_r := innerCurvature_eq_modelInnerCurvature hb hfin hconn hm hmod hyS
      have hflux_r : 0 < sphereBoundaryFlux b hb x₀ r :=
        sphereBoundaryFlux_pos hb hfin hconn x₀ r
      have hflux_p : 0 < sphereBoundaryFlux b hb x₀ (r - 1) :=
        sphereBoundaryFlux_pos hb hfin hconn x₀ (r - 1)
      have hsub_up : φ r - φ (r + 1) = (sphereBoundaryFlux b hb x₀ r)⁻¹ := hφ_sub r hylt
      have hsub_dn : φ r - φ (r - 1) = -(sphereBoundaryFlux b hb x₀ (r - 1))⁻¹ := by
        have hlt_p : r - 1 < R := by omega
        have h := hφ_sub (r - 1) hlt_p
        rw [show r - 1 + 1 = r by omega] at h
        linarith
      have hmin_eq : modelInnerCurvature b hb m x₀ r =
          sphereBoundaryFlux b hb x₀ (r - 1) / sphereMeasure b hb m x₀ r := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        rw [hk, Nat.succ_sub_one, modelInnerCurvature_succ]
      have hzero : formalLaplacian b u y / m y = 0 := by
        rw [hdiv, hout_r, hin_r, modelOuterCurvature_def, hmin_eq, hsub_up, hsub_dn]
        field_simp [hflux_r.ne', hflux_p.ne']
        ring
      exact (div_eq_zero_iff.mp hzero).resolve_right (hm y).ne'
  have hu_eq := eq_dirichletGreenKernelFinReal_of_formalLaplacian hb hfin hm hexit hx₀S hout hlap
  have hval := congrArg (fun f ↦ f x) hu_eq
  rw [← hval]
  exact hφ_eq ((supportGraph b hb).dist x₀ x)

/-- Radial Green kernel formula on an infinite connected locally finite model graph:
$g(x_0, x) = \sum_{k = d(x_0, x)}^{\infty} (\partial B(k))^{-1}$. -/
theorem greenKernel_modelGraph [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) (x : X) :
    greenKernel b m x₀ x =
      ∑' k : ℕ, if (supportGraph b hb).dist x₀ x ≤ k then
        ENNReal.ofReal (sphereBoundaryFlux b hb x₀ k)⁻¹ else 0 := by
  classical
  let S : ℕ → Finset X := fun n ↦ (finite_graphBall hb hfin hconn x₀ n).toFinset
  have hS_mono : Monotone S := by
    intro a c hac y hy
    exact (finite_graphBall hb hfin hconn x₀ c).mem_toFinset.mpr
      (graphBall_mono hb x₀ hac ((finite_graphBall hb hfin hconn x₀ a).mem_toFinset.mp hy))
  have hS_univ : (⋃ n, (S n : Set X)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨(supportGraph b hb).dist x₀ y,
      (finite_graphBall hb hfin hconn x₀ _).mem_toFinset.mpr
        ((mem_graphBall_iff b hb x₀ _ y).mpr le_rfl)⟩
  let f : ℕ → ℝ≥0∞ := fun k ↦
    if (supportGraph b hb).dist x₀ x ≤ k then
      ENNReal.ofReal (sphereBoundaryFlux b hb x₀ k)⁻¹ else 0
  rw [greenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hS_mono hS_univ]
  have hstep : ∀ n : ℕ,
      dirichletGreenKernelFin b m (S n) x₀ x = ∑ k ∈ Finset.range (n + 1), f k := by
    intro n
    have hexit : ExitsFinset b hb (S n) := ExitsFinset.of_connected_of_infinite hconn (S n)
    have hlt : dirichletGreenKernelFin b m (S n) x₀ x < ⊤ :=
      dirichletGreenKernelFin_lt_top hb hfin hm hexit x₀ x
    rw [← ENNReal.ofReal_toReal hlt.ne, ← dirichletGreenKernelFinReal_def]
    have hform := dirichletGreenKernelFinReal_modelGraph hb hfin hconn hm hmod
      (R := n + 1) (Nat.succ_pos n) x
    simp only [Nat.add_sub_cancel] at hform
    rw [hform]
    set r := (supportGraph b hb).dist x₀ x
    split_ifs with hr
    · rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        inv_nonneg.mpr (sphereBoundaryFlux_pos hb hfin hconn x₀ k).le]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Ico r (n + 1)) (s₂ := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ge : (supportGraph b hb).dist x₀ x ≤ k := (Finset.mem_Ico.mp hk).1
        simp [f, hk_ge]
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      · intro k hk hnot
        have hlt_r : ¬ (supportGraph b hb).dist x₀ x ≤ k := by
          intro hle
          exact hnot (Finset.mem_Ico.mpr ⟨hle, Finset.mem_range.mp hk⟩)
        simp [f, hlt_r]
    · rw [ENNReal.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt := Finset.mem_range.mp hk
      have hnotle : ¬ (supportGraph b hb).dist x₀ x ≤ k := by omega
      simp [f, hnotle]
  simp_rw [hstep]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n ↦ le_iSup_of_le (n + 1) le_rfl)
    (iSup_le fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ n => exact le_iSup_of_le n le_rfl

/-- Shifted radial Green kernel formula on an infinite connected locally finite model graph:
$g(x_0, x) = \sum_{k = 0}^{\infty} (\partial B(d(x_0, x) + k))^{-1}$. -/
theorem greenKernel_modelGraph_add [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) (x : X) :
    greenKernel b m x₀ x =
      ∑' k : ℕ, ENNReal.ofReal
        (sphereBoundaryFlux b hb x₀ ((supportGraph b hb).dist x₀ x + k))⁻¹ := by
  rw [greenKernel_modelGraph hb hfin hconn hm hmod x]
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ (supportGraph b hb).dist x₀ x + k.1) ?_ ?_ ?_
  · intro a b hab
    exact Subtype.ext (Nat.add_left_cancel hab)
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    have hrk : (supportGraph b hb).dist x₀ x ≤ k := by
      by_contra hnot
      exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    refine ⟨⟨k - (supportGraph b hb).dist x₀ x, ?_⟩, Nat.add_sub_of_le hrk⟩
    simp only [Function.mem_support, ne_eq]
    rw [Nat.add_sub_of_le hrk]
    exact fun h0 ↦ hk (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrk h)]; exact h0)
  · intro k
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right _ _) h

/-- Mean exit time series on an infinite connected locally finite model graph:
$\sum_{x \in X} g(x_0, x) m(x) = \sum_{k = 0}^{\infty} m(B_k(x_0)) / \partial B(k)$. -/
theorem meanExitTime_modelGraph [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) :
    meanExitTime b m x₀ =
      ∑' k : ℕ, ENNReal.ofReal (ballMeasure b hb m x₀ k / sphereBoundaryFlux b hb x₀ k) := by
  classical
  rw [meanExitTime_def]
  have h1 : (∑' x : X, greenKernel b m x₀ x * ENNReal.ofReal (m x)) =
      ∑' x : X, ∑' k : ℕ,
        (if (supportGraph b hb).dist x₀ x ≤ k then
          ENNReal.ofReal (sphereBoundaryFlux b hb x₀ k)⁻¹ else 0) * ENNReal.ofReal (m x) := by
    refine tsum_congr fun x ↦ ?_
    rw [greenKernel_modelGraph hb hfin hconn hm hmod x, ENNReal.tsum_mul_right]
  rw [h1, tsum_comm]
  refine tsum_congr fun k ↦ ?_
  have hBk := finite_graphBall hb hfin hconn x₀ k
  have h2 : (∑' x : X,
        (if (supportGraph b hb).dist x₀ x ≤ k then
          ENNReal.ofReal (sphereBoundaryFlux b hb x₀ k)⁻¹ else 0) * ENNReal.ofReal (m x)) =
      (∑' x : X, if x ∈ graphBall b hb x₀ k then ENNReal.ofReal (m x) else 0) *
        ENNReal.ofReal (sphereBoundaryFlux b hb x₀ k)⁻¹ := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    rw [mem_graphBall_iff]
    split_ifs
    · exact mul_comm _ _
    · simp
  rw [h2]
  have hball : (∑' x : X, if x ∈ graphBall b hb x₀ k then ENNReal.ofReal (m x) else 0) =
      ENNReal.ofReal (ballMeasure b hb m x₀ k) := by
    rw [tsum_eq_sum (s := hBk.toFinset)]
    · rw [ballMeasure_eq_sum hb m x₀ k hBk,
        ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hm x).le]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hBk.mem_toFinset.mp hx]
    · intro x hx
      simp [show x ∉ graphBall b hb x₀ k from fun h ↦ hx (hBk.mem_toFinset.mpr h)]
  rw [hball, ← ENNReal.ofReal_mul (ballMeasure_pos hb hfin hconn hm x₀ k).le, div_eq_mul_inv]

end RadialGreenFormula

/-! ### Stochastic Completeness on Model Graphs -/

section ModelGraphStochasticCompleteness

variable {X : Type*} {b : X → X → ℝ}

private noncomputable def sphericalAvg (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (m : X → ℝ) (x₀ : X) (v : X → ℝ) (r : ℕ) : ℝ :=
  (∑ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset, m x * v x) /
    sphereMeasure b hb m x₀ r

private lemma sphericalAvg_mul_sphereMeasure [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (x₀ : X) (v : X → ℝ) (r : ℕ) :
    sphericalAvg hb hfin hconn m x₀ v r * sphereMeasure b hb m x₀ r =
      ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset, m x * v x := by
  have hpos := sphereMeasure_pos hb hm x₀ r (finite_graphSphere hb hfin hconn x₀ r)
    (nonempty_graphSphere_of_infinite hb hfin hconn x₀ r)
  exact div_mul_cancel₀ _ hpos.ne'

private lemma sum_sphere_succ_weight (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z) {x₀ : X}
    (hmod : IsModelGraph b hb m x₀) {r : ℕ} {x : X} (hx : x ∈ graphSphere b hb x₀ r) :
    ∑ y ∈ (finite_graphSphere hb hfin hconn x₀ (r + 1)).toFinset, b x y =
      modelOuterCurvature b hb m x₀ r * m x := by
  classical
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  have hdx : (supportGraph b hb).dist x₀ x = r := (mem_graphSphere_iff b hb x₀ r x).mp hx
  rw [← outerCurvature_eq_modelOuterCurvature hb hfin hconn hm hmod hx, outerCurvature_def,
    div_mul_cancel₀ _ (hm x).ne', hdx, tsum_eq_sum (s := hSr1.toFinset)]
  · exact Finset.sum_congr rfl fun y hy ↦ by
      have hdy : (supportGraph b hb).dist x₀ y = r + 1 :=
        (mem_graphSphere_iff b hb x₀ (r + 1) y).mp (hSr1.mem_toFinset.mp hy)
      simp [hdy]
  · intro y hy
    have hnot : (supportGraph b hb).dist x₀ y ≠ r + 1 :=
      fun h ↦ hy (hSr1.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ (r + 1) y).mpr h))
    simp [hnot]

private lemma sum_sphere_pred_weight (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z) {x₀ : X}
    (hmod : IsModelGraph b hb m x₀) {r : ℕ} {y : X} (hy : y ∈ graphSphere b hb x₀ (r + 1)) :
    ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset, b y x =
      modelInnerCurvature b hb m x₀ (r + 1) * m y := by
  classical
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hdy : (supportGraph b hb).dist x₀ y = r + 1 :=
    (mem_graphSphere_iff b hb x₀ (r + 1) y).mp hy
  rw [← innerCurvature_eq_modelInnerCurvature hb hfin hconn hm hmod hy, innerCurvature_def,
    div_mul_cancel₀ _ (hm y).ne', hdy, tsum_eq_sum (s := hSr.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      have hdx : (supportGraph b hb).dist x₀ x = r :=
        (mem_graphSphere_iff b hb x₀ r x).mp (hSr.mem_toFinset.mp hx)
      simp [hdx]
  · intro x hx
    have hnot : (supportGraph b hb).dist x₀ x ≠ r :=
      fun h ↦ hx (hSr.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ r x).mpr h))
    simp [hnot]

private lemma sum_sphere_edge_diff_eq [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) (v : X → ℝ) (r : ℕ) :
    ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset,
      ∑ y ∈ (finite_graphSphere hb hfin hconn x₀ (r + 1)).toFinset, b x y * (v x - v y) =
      sphereBoundaryFlux b hb x₀ r *
        (sphericalAvg hb hfin hconn m x₀ v r - sphericalAvg hb hfin hconn m x₀ v (r + 1)) := by
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  have hsplit :
      ∑ x ∈ hSr.toFinset, ∑ y ∈ hSr1.toFinset, b x y * (v x - v y) =
        (∑ x ∈ hSr.toFinset, (∑ y ∈ hSr1.toFinset, b x y) * v x) -
          (∑ y ∈ hSr1.toFinset, (∑ x ∈ hSr.toFinset, b y x) * v y) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hb.symm]
  have hterm1 :
      ∑ x ∈ hSr.toFinset, (∑ y ∈ hSr1.toFinset, b x y) * v x =
        sphereBoundaryFlux b hb x₀ r * sphericalAvg hb hfin hconn m x₀ v r := by
    have hrew : ∑ x ∈ hSr.toFinset, (∑ y ∈ hSr1.toFinset, b x y) * v x =
        modelOuterCurvature b hb m x₀ r * ∑ x ∈ hSr.toFinset, m x * v x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [sum_sphere_succ_weight hb hfin hconn hm hmod (hSr.mem_toFinset.mp hx)]
      ring
    rw [hrew, ← sphericalAvg_mul_sphereMeasure hb hfin hconn hm x₀ v r,
      show modelOuterCurvature b hb m x₀ r *
          (sphericalAvg hb hfin hconn m x₀ v r * sphereMeasure b hb m x₀ r) =
          (modelOuterCurvature b hb m x₀ r * sphereMeasure b hb m x₀ r) *
            sphericalAvg hb hfin hconn m x₀ v r by ring,
      modelOuterCurvature_mul_sphereMeasure hb hfin hconn hm x₀ r
        (nonempty_graphSphere_of_infinite hb hfin hconn x₀ r)]
  have hterm2 :
      ∑ y ∈ hSr1.toFinset, (∑ x ∈ hSr.toFinset, b y x) * v y =
        sphereBoundaryFlux b hb x₀ r * sphericalAvg hb hfin hconn m x₀ v (r + 1) := by
    have hrew : ∑ y ∈ hSr1.toFinset, (∑ x ∈ hSr.toFinset, b y x) * v y =
        modelInnerCurvature b hb m x₀ (r + 1) * ∑ y ∈ hSr1.toFinset, m y * v y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [sum_sphere_pred_weight hb hfin hconn hm hmod (hSr1.mem_toFinset.mp hy)]
      ring
    rw [hrew, ← sphericalAvg_mul_sphereMeasure hb hfin hconn hm x₀ v (r + 1),
      show modelInnerCurvature b hb m x₀ (r + 1) *
          (sphericalAvg hb hfin hconn m x₀ v (r + 1) * sphereMeasure b hb m x₀ (r + 1)) =
          (modelInnerCurvature b hb m x₀ (r + 1) * sphereMeasure b hb m x₀ (r + 1)) *
            sphericalAvg hb hfin hconn m x₀ v (r + 1) by ring,
      modelInnerCurvature_succ_mul_sphereMeasure hb hfin hconn hm x₀ r
        (nonempty_graphSphere_of_infinite hb hfin hconn x₀ (r + 1))]
  rw [hsplit, hterm1, hterm2]
  ring

private lemma sum_same_sphere_edge_diff_eq_zero (hb : IsGraphWeight b) (S : Finset X) (v : X → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, b x y * (v x - v y) = 0 := by
  have hneg :
      (∑ x ∈ S, ∑ y ∈ S, b x y * (v x - v y)) = -(∑ x ∈ S, ∑ y ∈ S, b x y * (v x - v y)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hb.symm y x]
    ring
  linarith

private lemma sum_formalLaplacian_sphere_zero [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) (v : X → ℝ) :
    ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ 0).toFinset, formalLaplacian b v x =
      sphereBoundaryFlux b hb x₀ 0 *
        (sphericalAvg hb hfin hconn m x₀ v 0 - sphericalAvg hb hfin hconn m x₀ v 1) := by
  have hS0 := finite_graphSphere hb hfin hconn x₀ 0
  have hS1 := finite_graphSphere hb hfin hconn x₀ 1
  rw [← sum_sphere_edge_diff_eq hb hfin hconn hm hmod v 0]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : x = x₀ := by
    have hmem := hS0.mem_toFinset.mp hx
    rw [graphSphere_zero_of_connected hb hconn x₀, Set.mem_singleton_iff] at hmem
    exact hmem
  rw [hx0, formalLaplacian_def, tsum_eq_sum (s := hS1.toFinset)]
  intro y hy
  by_cases h0 : b x₀ y = 0
  · simp [h0]
  · exfalso
    have hadj : (supportGraph b hb).Adj x₀ y := lt_of_le_of_ne (hb.nonneg x₀ y) (Ne.symm h0)
    exact hy (hS1.mem_toFinset.mpr
      ((mem_graphSphere_iff b hb x₀ 1 y).mpr (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)))

private lemma sum_formalLaplacian_sphere_succ [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) (v : X → ℝ) (r : ℕ) :
    ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ (r + 1)).toFinset, formalLaplacian b v x =
      sphereBoundaryFlux b hb x₀ (r + 1) *
        (sphericalAvg hb hfin hconn m x₀ v (r + 1) - sphericalAvg hb hfin hconn m x₀ v (r + 2)) +
      sphereBoundaryFlux b hb x₀ r *
        (sphericalAvg hb hfin hconn m x₀ v (r + 1) - sphericalAvg hb hfin hconn m x₀ v r) := by
  classical
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  have hSr2 := finite_graphSphere hb hfin hconn x₀ (r + 2)
  have hdisj12 : Disjoint hSr1.toFinset hSr2.toFinset :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦ Set.disjoint_left.mp
      (pairwise_disjoint_graphSphere hb x₀ (by omega : r + 1 ≠ r + 2))
      (hSr1.mem_toFinset.mp h1) (hSr2.mem_toFinset.mp h2)
  have hdisj01 : Disjoint hSr.toFinset hSr1.toFinset :=
    Finset.disjoint_left.mpr fun y h0 h1 ↦ Set.disjoint_left.mp
      (pairwise_disjoint_graphSphere hb x₀ (by omega : r ≠ r + 1))
      (hSr.mem_toFinset.mp h0) (hSr1.mem_toFinset.mp h1)
  have hdisj02 : Disjoint hSr.toFinset hSr2.toFinset :=
    Finset.disjoint_left.mpr fun y h0 h2 ↦ Set.disjoint_left.mp
      (pairwise_disjoint_graphSphere hb x₀ (by omega : r ≠ r + 2))
      (hSr.mem_toFinset.mp h0) (hSr2.mem_toFinset.mp h2)
  have hpoint : ∀ x ∈ hSr1.toFinset, formalLaplacian b v x =
      (∑ y ∈ hSr2.toFinset, b x y * (v x - v y)) +
      (∑ y ∈ hSr1.toFinset, b x y * (v x - v y)) +
      (∑ y ∈ hSr.toFinset, b x y * (v x - v y)) := by
    intro x hx
    have hdx : (supportGraph b hb).dist x₀ x = r + 1 :=
      (mem_graphSphere_iff b hb x₀ (r + 1) x).mp (hSr1.mem_toFinset.mp hx)
    rw [formalLaplacian_def,
      tsum_eq_sum (s := hSr2.toFinset ∪ hSr1.toFinset ∪ hSr.toFinset)]
    · rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02.symm, hdisj01.symm⟩),
        Finset.sum_union hdisj12.symm]
    · intro y hy
      by_cases h0 : b x y = 0
      · simp [h0]
      · exfalso
        have hadj : (supportGraph b hb).Adj x y := lt_of_le_of_ne (hb.nonneg x y) (Ne.symm h0)
        have htri := dist_trichotomy_of_adj hb hconn x₀ hadj
        rw [hdx] at htri
        rcases htri with h | h | h
        · exact hy (Finset.mem_union_left _ (Finset.mem_union_right _
            (hSr1.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ (r + 1) y).mpr h))))
        · exact hy (Finset.mem_union_left _ (Finset.mem_union_left _
            (hSr2.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ (r + 2) y).mpr h))))
        · exact hy (Finset.mem_union_right _
            (hSr.mem_toFinset.mpr ((mem_graphSphere_iff b hb x₀ r y).mpr (by omega))))
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_same_sphere_edge_diff_eq_zero hb hSr1.toFinset v, add_zero,
    sum_sphere_edge_diff_eq hb hfin hconn hm hmod v (r + 1)]
  have hrev :
      ∑ x ∈ hSr1.toFinset, ∑ y ∈ hSr.toFinset, b x y * (v x - v y) =
        -(∑ y ∈ hSr.toFinset, ∑ x ∈ hSr1.toFinset, b y x * (v y - v x)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hb.symm]
    ring
  rw [hrev, sum_sphere_edge_diff_eq hb hfin hconn hm hmod v r]
  ring

private lemma eq_zero_of_eigenfunction_of_zero_at_root (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} {v : X → ℝ} (hv_nn : ∀ x, 0 ≤ v x)
    (hv_eig : ∀ x, weightedFormalLaplacian b m v x + v x = 0) (hx₀ : v x₀ = 0) :
    ∀ x, v x = 0 := by
  have hstep : ∀ {x y : X}, (supportGraph b hb).Adj x y → v x = 0 → v y = 0 := by
    intro x y hadj hvx
    have hfl : formalLaplacian b v x = 0 := by
      have h1 := hv_eig x
      rw [hvx, add_zero] at h1
      rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b v (hm x), h1, mul_zero]
    rw [formalLaplacian_eq_sum_toFinset hfin v x] at hfl
    have hsum0 : ∑ z ∈ (hfin x).toFinset, b x z * v z = 0 := by
      have hrew : ∑ z ∈ (hfin x).toFinset, b x z * (v x - v z) =
          -(∑ z ∈ (hfin x).toFinset, b x z * v z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hvx]
        ring
      linarith
    have hy_mem : y ∈ (hfin x).toFinset := (hfin x).mem_toFinset.mpr (ne_of_gt hadj)
    have hprod0 : b x y * v y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (hb.nonneg x z) (hv_nn z)).mp hsum0 y hy_mem
    exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hadj)
  intro x
  obtain ⟨p⟩ := hconn x₀ x
  induction p with
  | nil => exact hx₀
  | @cons u w z hadj _ ih => exact ih (hstep hadj hx₀)

/-- **Keller–Lenz–Wojciechowski characterization** of stochastic completeness on infinite connected
locally finite model graphs: $G$ is stochastically complete if and only if
$\sum_{k = 0}^{\infty} m(B_k(x_0)) / \partial B(k) = \infty$. -/
theorem isStochasticallyComplete_iff_tsum_ballMeasure_div_flux_eq_top [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z) {x₀ : X}
    (hmod : IsModelGraph b hb m x₀) :
    IsStochasticallyComplete b m ↔
      (∑' k : ℕ, ENNReal.ofReal (ballMeasure b hb m x₀ k / sphereBoundaryFlux b hb x₀ k)) = ⊤ := by
  constructor
  · intro hsc
    rw [← meanExitTime_modelGraph hb hfin hconn hm hmod]
    exact meanExitTime_eq_top_of_isStochasticallyComplete hb hfin hm hsc x₀
  · intro hdiv
    rw [isStochasticallyComplete_iff_forall_eigenfunction_eq_zero hb hfin hm]
    intro v hv_nn hv_bdd hv_eig
    let vbar : ℕ → ℝ := sphericalAvg hb hfin hconn m x₀ v
    have hvbar_nn : ∀ r, 0 ≤ vbar r := fun r ↦
      div_nonneg
        (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm x).le (hv_nn x))
        (sphereMeasure_pos hb hm x₀ r (finite_graphSphere hb hfin hconn x₀ r)
          (nonempty_graphSphere_of_infinite hb hfin hconn x₀ r)).le
    have hsum_fl : ∀ r,
        ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset, formalLaplacian b v x =
          -(sphereMeasure b hb m x₀ r * vbar r) := by
      intro r
      have h1 : ∀ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset,
          formalLaplacian b v x = -(m x * v x) := fun x _ ↦ by
        have h := hv_eig x
        rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b v (hm x),
          eq_neg_of_add_eq_zero_left h]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
        ← sphericalAvg_mul_sphereMeasure hb hfin hconn hm x₀ v r]
      ring
    have hrec : ∀ k : ℕ,
        sphereBoundaryFlux b hb x₀ k * (vbar (k + 1) - vbar k) =
          ∑ j ∈ Finset.range (k + 1), sphereMeasure b hb m x₀ j * vbar j := by
      intro k
      induction k with
      | zero =>
        have h0 := sum_formalLaplacian_sphere_zero hb hfin hconn hm hmod v
        rw [hsum_fl 0] at h0
        rw [zero_add, Finset.range_one, Finset.sum_singleton]
        linarith
      | succ k ih =>
        have h1 := sum_formalLaplacian_sphere_succ hb hfin hconn hm hmod v k
        rw [hsum_fl (k + 1)] at h1
        rw [Finset.sum_range_succ, ← ih]
        linarith
    have hvbar_mono : Monotone vbar := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      have hflux := sphereBoundaryFlux_pos hb hfin hconn x₀ k
      have hnn : 0 ≤ sphereBoundaryFlux b hb x₀ k * (vbar (k + 1) - vbar k) := by
        rw [hrec k]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg
            (sphereMeasure_pos hb hm x₀ j (finite_graphSphere hb hfin hconn x₀ j)
              (nonempty_graphSphere_of_infinite hb hfin hconn x₀ j)).le
            (hvbar_nn j)
      have hsub : 0 ≤ vbar (k + 1) - vbar k := nonneg_of_mul_nonneg_right hnn hflux
      linarith
    have hstep_ge : ∀ k : ℕ,
        (ballMeasure b hb m x₀ k / sphereBoundaryFlux b hb x₀ k) * vbar 0 ≤
          vbar (k + 1) - vbar k := by
      intro k
      have hflux := sphereBoundaryFlux_pos hb hfin hconn x₀ k
      rw [div_mul_eq_mul_div, div_le_iff₀ hflux, mul_comm (vbar (k + 1) - vbar k), hrec k,
        ballMeasure_eq_sum_sphereMeasure hb hfin hconn m x₀ k, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hvbar_mono (Nat.zero_le j))
        (sphereMeasure_pos hb hm x₀ j (finite_graphSphere hb hfin hconn x₀ j)
          (nonempty_graphSphere_of_infinite hb hfin hconn x₀ j)).le
    have htelesc : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ballMeasure b hb m x₀ k / sphereBoundaryFlux b hb x₀ k) * vbar 0 ≤
          vbar N - vbar 0 := by
      intro N
      rw [Finset.sum_mul, ← Finset.sum_range_sub vbar N]
      exact Finset.sum_le_sum fun k _ ↦ hstep_ge k
    obtain ⟨M, hM⟩ := hv_bdd
    have hvbar_le : ∀ N : ℕ, vbar N ≤ M := by
      intro N
      have hSN := finite_graphSphere hb hfin hconn x₀ N
      have hpos := sphereMeasure_pos hb hm x₀ N hSN
        (nonempty_graphSphere_of_infinite hb hfin hconn x₀ N)
      change (∑ x ∈ hSN.toFinset, m x * v x) / sphereMeasure b hb m x₀ N ≤ M
      rw [div_le_iff₀ hpos, sphereMeasure_eq_sum hb m x₀ N hSN, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [mul_comm M (m x)]
      exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) (hm x).le
    have hvbar0 : vbar 0 = 0 := by
      by_contra hne
      have hpos0 : 0 < vbar 0 := lt_of_le_of_ne (hvbar_nn 0) (Ne.symm hne)
      have hsumm : Summable (fun k ↦ ballMeasure b hb m x₀ k / sphereBoundaryFlux b hb x₀ k) := by
        refine summable_of_sum_range_le
          (c := M / vbar 0)
          (fun k ↦ div_nonneg (ballMeasure_pos hb hfin hconn hm x₀ k).le
            (sphereBoundaryFlux_pos hb hfin hconn x₀ k).le)
          fun N ↦ ?_
        rw [le_div_iff₀ hpos0]
        linarith [htelesc N, hvbar_le N, hvbar_nn 0]
      have hne_top := (tsum_ofReal_ne_top_iff_summable fun k ↦
        div_nonneg (ballMeasure_pos hb hfin hconn hm x₀ k).le
          (sphereBoundaryFlux_pos hb hfin hconn x₀ k).le).mpr hsumm
      exact hne_top hdiv
    have hvx₀ : v x₀ = 0 := by
      have hS0 := finite_graphSphere hb hfin hconn x₀ 0
      have hto : hS0.toFinset = {x₀} := by
        ext x
        rw [hS0.mem_toFinset, graphSphere_zero_of_connected hb hconn x₀,
          Set.mem_singleton_iff, Finset.mem_singleton]
      have h0 : vbar 0 = v x₀ := by
        change (∑ x ∈ hS0.toFinset, m x * v x) / sphereMeasure b hb m x₀ 0 = v x₀
        rw [hto, Finset.sum_singleton, sphereMeasure_zero hb hconn m x₀,
          mul_div_cancel_left₀ _ (hm x₀).ne']
      linarith
    exact eq_zero_of_eigenfunction_of_zero_at_root hb hfin hconn hm hv_nn hv_eig hvx₀

/-- Real-summability form of the stochastic completeness criterion on infinite connected locally
finite model graphs: $G$ is stochastically complete if and only if
$k \mapsto m(B_k(x_0)) / \partial B(k)$ is not summable. -/
theorem isStochasticallyComplete_iff_not_summable_ballMeasure_div_flux [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z) {x₀ : X}
    (hmod : IsModelGraph b hb m x₀) :
    IsStochasticallyComplete b m ↔
      ¬ Summable (fun k ↦ ballMeasure b hb m x₀ k / sphereBoundaryFlux b hb x₀ k) := by
  rw [isStochasticallyComplete_iff_tsum_ballMeasure_div_flux_eq_top hb hfin hconn hm hmod,
    ← tsum_ofReal_ne_top_iff_summable fun k ↦
      div_nonneg (ballMeasure_pos hb hfin hconn hm x₀ k).le
        (sphereBoundaryFlux_pos hb hfin hconn x₀ k).le,
    not_ne_iff]

end ModelGraphStochasticCompleteness

/-! ### Equivalence of $L^1$-Liouville and Stochastic Completeness on Model Graphs -/

section ModelGraphEquivalence

variable {X : Type*} {b : X → X → ℝ}

/-- On a connected locally finite model graph, the $L^1$-Liouville property is equivalent to
stochastic completeness. -/
theorem isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {x₀ : X} (hmod : IsModelGraph b hb m x₀) :
    IsL1Liouville b m ↔ IsStochasticallyComplete b m := by
  rcases finite_or_infinite X with hF | hI
  · have hpar : ¬ IsNonParabolic b m := fun hnp ↦ by
      have hlt := (isNonParabolic_iff b m).mp hnp x₀ x₀
      rw [greenKernel_eq_top_of_finite hb hfin hm hconn x₀ x₀] at hlt
      exact lt_irrefl ⊤ hlt
    exact ⟨fun _ ↦ isStochasticallyComplete_of_not_isNonParabolic hb hfin hm hconn hpar,
      fun _ ↦ isL1Liouville_of_not_isNonParabolic hb hfin hconn hm hpar⟩
  · rw [isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀,
      meanExitTime_modelGraph hb hfin hconn hm hmod,
      isStochasticallyComplete_iff_tsum_ballMeasure_div_flux_eq_top hb hfin hconn hm hmod]

end ModelGraphEquivalence

/-! ### Glued Graphs and the Conformal-Measure Counterexample -/

section GluedGraphExample

variable {V₁ V₂ : Type*}

/-- Edge weight obtained by gluing two weighted graphs $(V_1, b_1)$ and $(V_2, b_2)$ along a
single bridge edge of weight $c$ joining $x_1 \in V_1$ and $x_2 \in V_2$. -/
noncomputable def gluedWeight (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂)
    (c : ℝ) : (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → ℝ := by
  classical
  exact fun
    | Sum.inl u, Sum.inl v => b₁ u v
    | Sum.inr u, Sum.inr v => b₂ u v
    | Sum.inl u, Sum.inr v => if u = x₁ ∧ v = x₂ then c else 0
    | Sum.inr u, Sum.inl v => if u = x₂ ∧ v = x₁ then c else 0

lemma gluedWeight_def (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂) (c : ℝ) :
    gluedWeight b₁ b₂ x₁ x₂ c = by
      classical
      exact fun
        | Sum.inl u, Sum.inl v => b₁ u v
        | Sum.inr u, Sum.inr v => b₂ u v
        | Sum.inl u, Sum.inr v => if u = x₁ ∧ v = x₂ then c else 0
        | Sum.inr u, Sum.inl v => if u = x₂ ∧ v = x₁ then c else 0 := by
  rfl

@[simp, grind =]
lemma gluedWeight_inl_inl (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂) (c : ℝ)
    (u v : V₁) : gluedWeight b₁ b₂ x₁ x₂ c (Sum.inl u) (Sum.inl v) = b₁ u v := by
  rfl

@[simp, grind =]
lemma gluedWeight_inr_inr (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂) (c : ℝ)
    (u v : V₂) : gluedWeight b₁ b₂ x₁ x₂ c (Sum.inr u) (Sum.inr v) = b₂ u v := by
  rfl

@[simp, grind =]
lemma gluedWeight_inl_inr_self (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂)
    (c : ℝ) : gluedWeight b₁ b₂ x₁ x₂ c (Sum.inl x₁) (Sum.inr x₂) = c := by
  classical
  simp [gluedWeight_def]

@[simp, grind =]
lemma gluedWeight_inr_inl_self (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂)
    (c : ℝ) : gluedWeight b₁ b₂ x₁ x₂ c (Sum.inr x₂) (Sum.inl x₁) = c := by
  classical
  simp [gluedWeight_def]

lemma gluedWeight_inl_inr_of_ne (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂)
    (c : ℝ) {u : V₁} {v : V₂} (h : u ≠ x₁ ∨ v ≠ x₂) :
    gluedWeight b₁ b₂ x₁ x₂ c (Sum.inl u) (Sum.inr v) = 0 := by
  classical
  rw [gluedWeight_def]
  simp only
  split_ifs with heq
  · rcases h with h | h <;> [exact absurd heq.1 h; exact absurd heq.2 h]
  · rfl

lemma gluedWeight_inr_inl_of_ne (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (x₁ : V₁) (x₂ : V₂)
    (c : ℝ) {u : V₂} {v : V₁} (h : u ≠ x₂ ∨ v ≠ x₁) :
    gluedWeight b₁ b₂ x₁ x₂ c (Sum.inr u) (Sum.inl v) = 0 := by
  classical
  rw [gluedWeight_def]
  simp only
  split_ifs with heq
  · rcases h with h | h <;> [exact absurd heq.1 h; exact absurd heq.2 h]
  · rfl

/-- Vertex measure on the disjoint union $V_1 \oplus V_2$ given by $m_1$ on $V_1$ and $m_2$ on
$V_2$. -/
def gluedMeasure (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ) : (V₁ ⊕ V₂) → ℝ :=
  Sum.elim m₁ m₂

lemma gluedMeasure_def (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ) :
    gluedMeasure m₁ m₂ = Sum.elim m₁ m₂ := by
  rfl

@[simp, grind =]
lemma gluedMeasure_inl (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ) (u : V₁) :
    gluedMeasure m₁ m₂ (Sum.inl u) = m₁ u := by
  rfl

@[simp, grind =]
lemma gluedMeasure_inr (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ) (v : V₂) :
    gluedMeasure m₁ m₂ (Sum.inr v) = m₂ v := by
  rfl

/-- Positivity of `gluedMeasure` when both component measures are positive. -/
theorem gluedMeasure_pos {m₁ : V₁ → ℝ} {m₂ : V₂ → ℝ} (hm₁ : ∀ u, 0 < m₁ u)
    (hm₂ : ∀ v, 0 < m₂ v) (z : V₁ ⊕ V₂) : 0 < gluedMeasure m₁ m₂ z := by
  cases z with
  | inl u => exact hm₁ u
  | inr v => exact hm₂ v

/-- `gluedWeight` is a valid graph weight whenever $b_1, b_2$ are graph weights and $c \ge 0$. -/
theorem isGraphWeight_gluedWeight {b₁ : V₁ → V₁ → ℝ} {b₂ : V₂ → V₂ → ℝ}
    (hb₁ : IsGraphWeight b₁) (hb₂ : IsGraphWeight b₂) (x₁ : V₁) (x₂ : V₂) {c : ℝ}
    (hc : 0 ≤ c) : IsGraphWeight (gluedWeight b₁ b₂ x₁ x₂ c) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (u | u) (v | v)
    · exact hb₁.nonneg u v
    · rw [gluedWeight_def]; simp only; split_ifs <;> [exact hc; exact le_rfl]
    · rw [gluedWeight_def]; simp only; split_ifs <;> [exact hc; exact le_rfl]
    · exact hb₂.nonneg u v
  · rintro (u | u) (v | v)
    · exact hb₁.symm u v
    · rw [gluedWeight_def]; simp only [and_comm]
    · rw [gluedWeight_def]; simp only [and_comm]
    · exact hb₂.symm u v
  · rintro (u | u)
    · exact hb₁.diag u
    · exact hb₂.diag u
  · rintro (u | u)
    · have h1 : Summable (fun z : V₁ ⊕ V₂ ↦ Sum.elim (b₁ u) (fun _ : V₂ ↦ (0 : ℝ)) z) :=
        ((Function.Injective.summable_iff Sum.inl_injective)
          (by rintro (v | v) hv <;> [exact absurd (Set.mem_range_self v) hv; rfl])).mp
          (hb₁.summable u)
      have h2 : Summable (fun z : V₁ ⊕ V₂ ↦
          if z = Sum.inr x₂ then (if u = x₁ then c else 0) else 0) :=
        summable_of_ne_finset_zero (s := {Sum.inr x₂}) fun z hz ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hz
      refine (h1.add h2).congr ?_
      rintro (v | v)
      · simp
      · by_cases hv : v = x₂
        · subst hv
          simp [gluedWeight_def]
        · simp [hv, gluedWeight_inl_inr_of_ne b₁ b₂ x₁ x₂ c (Or.inr hv)]
    · have h1 : Summable (fun z : V₁ ⊕ V₂ ↦ Sum.elim (fun _ : V₁ ↦ (0 : ℝ)) (b₂ u) z) :=
        ((Function.Injective.summable_iff Sum.inr_injective)
          (by rintro (v | v) hv <;> [rfl; exact absurd (Set.mem_range_self v) hv])).mp
          (hb₂.summable u)
      have h2 : Summable (fun z : V₁ ⊕ V₂ ↦
          if z = Sum.inl x₁ then (if u = x₂ then c else 0) else 0) :=
        summable_of_ne_finset_zero (s := {Sum.inl x₁}) fun z hz ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hz
      refine (h1.add h2).congr ?_
      rintro (v | v)
      · by_cases hv : v = x₁
        · subst hv
          simp [gluedWeight_def]
        · simp [hv, gluedWeight_inr_inl_of_ne b₁ b₂ x₁ x₂ c (Or.inr hv)]
      · simp

/-- `gluedWeight` is locally finite whenever $b_1$ and $b_2$ are locally finite. -/
theorem isLocallyFiniteWeight_gluedWeight {b₁ : V₁ → V₁ → ℝ} {b₂ : V₂ → V₂ → ℝ}
    (hfin₁ : IsLocallyFiniteWeight b₁) (hfin₂ : IsLocallyFiniteWeight b₂)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) :
    IsLocallyFiniteWeight (gluedWeight b₁ b₂ x₁ x₂ c) := by
  rintro (u | u)
  · refine (((hfin₁ u).image Sum.inl).union (Set.finite_singleton (Sum.inr x₂))).subset ?_
    rintro (v | v) hv
    · exact Or.inl ⟨v, hv, rfl⟩
    · refine Or.inr ?_
      by_contra hne
      have hvx : v ≠ x₂ := fun h ↦ hne (congrArg Sum.inr h)
      exact hv (gluedWeight_inl_inr_of_ne b₁ b₂ x₁ x₂ c (Or.inr hvx))
  · refine (((hfin₂ u).image Sum.inr).union (Set.finite_singleton (Sum.inl x₁))).subset ?_
    rintro (v | v) hv
    · refine Or.inr ?_
      by_contra hne
      have hvx : v ≠ x₁ := fun h ↦ hne (congrArg Sum.inl h)
      exact hv (gluedWeight_inr_inl_of_ne b₁ b₂ x₁ x₂ c (Or.inr hvx))
    · exact Or.inl ⟨v, hv, rfl⟩

/-- Gluing two connected weighted graphs along a positive-weight bridge edge yields a connected
graph. -/
theorem connected_supportGraph_gluedWeight {b₁ : V₁ → V₁ → ℝ} {b₂ : V₂ → V₂ → ℝ}
    (hb₁ : IsGraphWeight b₁) (hb₂ : IsGraphWeight b₂)
    (hconn₁ : (supportGraph b₁ hb₁).Connected) (hconn₂ : (supportGraph b₂ hb₂).Connected)
    (x₁ : V₁) (x₂ : V₂) {c : ℝ} (hc : 0 < c) :
    (supportGraph (gluedWeight b₁ b₂ x₁ x₂ c)
      (isGraphWeight_gluedWeight hb₁ hb₂ x₁ x₂ hc.le)).Connected := by
  let hb := isGraphWeight_gluedWeight hb₁ hb₂ x₁ x₂ hc.le
  let G := supportGraph (gluedWeight b₁ b₂ x₁ x₂ c) hb
  let f₁ : supportGraph b₁ hb₁ →g G :=
    { toFun := Sum.inl, map_rel' := fun h ↦ h }
  let f₂ : supportGraph b₂ hb₂ →g G :=
    { toFun := Sum.inr, map_rel' := fun h ↦ h }
  have hbridge : G.Adj (Sum.inl x₁) (Sum.inr x₂) := by
    change 0 < gluedWeight b₁ b₂ x₁ x₂ c (Sum.inl x₁) (Sum.inr x₂)
    simpa using hc
  have hreach1 : ∀ u : V₁, G.Reachable (Sum.inl u) (Sum.inl x₁) := fun u ↦ by
    obtain ⟨p⟩ := hconn₁ u x₁
    exact ⟨p.map f₁⟩
  have hreach2 : ∀ v : V₂, G.Reachable (Sum.inr v) (Sum.inr x₂) := fun v ↦ by
    obtain ⟨p⟩ := hconn₂ v x₂
    exact ⟨p.map f₂⟩
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl x₁⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have hto1 : ∀ z : V₁ ⊕ V₂, G.Reachable z (Sum.inl x₁) := by
    rintro (u | v)
    · exact hreach1 u
    · exact (hreach2 v).trans hbridge.symm.reachable
  exact (hto1 a).trans (hto1 b).symm

/-- On $V_2 \setminus \{x_2\}$, the formal Laplacian of the glued graph agrees with that of
$(V_2, b_2)$. -/
theorem formalLaplacian_gluedWeight_inr_of_ne (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) (f : (V₁ ⊕ V₂) → ℝ) {y : V₂} (hy : y ≠ x₂) :
    formalLaplacian (gluedWeight b₁ b₂ x₁ x₂ c) f (Sum.inr y) =
      formalLaplacian b₂ (f ∘ Sum.inr) y := by
  rw [formalLaplacian_def, formalLaplacian_def]
  symm
  refine Function.Injective.tsum_eq (f := fun z : V₁ ⊕ V₂ ↦
      gluedWeight b₁ b₂ x₁ x₂ c (Sum.inr y) z * (f (Sum.inr y) - f z))
    Sum.inr_injective ?_
  rintro (u | v) hnot
  · rw [Function.mem_support,
      gluedWeight_inr_inl_of_ne b₁ b₂ x₁ x₂ c (Or.inl hy), zero_mul] at hnot
    exact absurd rfl hnot
  · exact Set.mem_range_self v

/-- On $V_2 \setminus \{x_2\}$, the Laplacian of the glued graph with any measure agreeing with
$m_2$ on $V_2$ coincides with the Laplacian on $(V_2, b_2, m_2)$. -/
theorem laplacian_gluedWeight_inr_of_ne (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ)
    (m₂ : V₂ → ℝ) (m' : (V₁ ⊕ V₂) → ℝ) (x₁ : V₁) (x₂ : V₂) (c : ℝ) (f : (V₁ ⊕ V₂) → ℝ)
    {y : V₂} (hy : y ≠ x₂) (hm : m' (Sum.inr y) = m₂ y) :
    weightedFormalLaplacian (gluedWeight b₁ b₂ x₁ x₂ c) m' f (Sum.inr y) =
      weightedFormalLaplacian b₂ m₂ (f ∘ Sum.inr) y := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply, hm,
    formalLaplacian_gluedWeight_inr_of_ne b₁ b₂ x₁ x₂ c f hy]

/-- Stochastic incompleteness is preserved under gluing along a single bridge edge and arbitrary
change of measure on $V_1$ (keeping $m' = m_2$ on $V_2$), via the weak Omori–Yau maximum
principle. -/
theorem not_isStochasticallyComplete_gluedWeight {b₁ : V₁ → V₁ → ℝ} {b₂ : V₂ → V₂ → ℝ}
    (hb₁ : IsGraphWeight b₁) (hb₂ : IsGraphWeight b₂)
    (hfin₁ : IsLocallyFiniteWeight b₁) (hfin₂ : IsLocallyFiniteWeight b₂)
    {m₂ : V₂ → ℝ} (hm₂ : ∀ v, 0 < m₂ v) (hinc₂ : ¬ IsStochasticallyComplete b₂ m₂)
    (x₁ : V₁) (x₂ : V₂) {c : ℝ} (hc : 0 ≤ c) {m' : (V₁ ⊕ V₂) → ℝ} (hm' : ∀ z, 0 < m' z)
    (hm'_inr : ∀ v, m' (Sum.inr v) = m₂ v) :
    ¬ IsStochasticallyComplete (gluedWeight b₁ b₂ x₁ x₂ c) m' := by
  have hb := isGraphWeight_gluedWeight hb₁ hb₂ x₁ x₂ hc
  have hfin := isLocallyFiniteWeight_gluedWeight hfin₁ hfin₂ x₁ x₂ c
  rw [isStochasticallyComplete_iff_hasWeakOmoriYau hb₂ hfin₂ hm₂,
    not_hasWeakOmoriYau_iff] at hinc₂
  rw [isStochasticallyComplete_iff_hasWeakOmoriYau hb hfin hm', not_hasWeakOmoriYau_iff]
  obtain ⟨f₂, hf₂_bdd, γ, ⟨y₀, hy₀⟩, ε, hε, hlap₂⟩ := hinc₂
  let γ' : ℝ := max γ (f₂ x₂)
  have hex : ∃ y : V₂, γ' < f₂ y := by
    by_cases hle : f₂ x₂ ≤ γ
    · exact ⟨y₀, by simpa [γ', max_eq_left hle] using hy₀⟩
    · have hlt : γ < f₂ x₂ := not_le.mp hle
      by_contra hall
      push Not at hall
      have hmax : ∀ z : V₂, f₂ z ≤ f₂ x₂ := fun z ↦ by
        have := hall z
        simpa [γ', max_eq_right hlt.le] using this
      have hlap_nn : 0 ≤ weightedFormalLaplacian b₂ m₂ f₂ x₂ := by
        rw [weightedFormalLaplacian_apply, formalLaplacian_def]
        exact mul_nonneg (inv_nonneg.mpr (hm₂ x₂).le)
          (tsum_nonneg fun z ↦ mul_nonneg (hb₂.nonneg x₂ z) (sub_nonneg.mpr (hmax z)))
      have hlap_neg := hlap₂ x₂ hlt
      linarith
  let f : (V₁ ⊕ V₂) → ℝ := Sum.elim (fun _ ↦ γ') f₂
  refine ⟨f, ?_, γ', ?_, ε, hε, ?_⟩
  · obtain ⟨M, hM⟩ := hf₂_bdd
    refine ⟨max M γ', ?_⟩
    rintro _ ⟨u | v, rfl⟩
    · exact le_max_right M γ'
    · exact le_trans (hM ⟨v, rfl⟩) (le_max_left M γ')
  · obtain ⟨y₁, hy₁⟩ := hex
    exact ⟨Sum.inr y₁, hy₁⟩
  · rintro (u | v) hgt
    · exact absurd hgt (lt_irrefl γ')
    · have hv_ne : v ≠ x₂ := fun h ↦ by
        subst h
        exact absurd (lt_of_le_of_lt (le_max_right γ (f₂ v)) hgt) (lt_irrefl _)
      have hv_gt : γ < f₂ v := lt_of_le_of_lt (le_max_left γ (f₂ x₂)) hgt
      rw [laplacian_gluedWeight_inr_of_ne b₁ b₂ m₂ m' x₁ x₂ c f hv_ne (hm'_inr v)]
      exact hlap₂ v hv_gt

/-- Conformal factor $\lambda$ for the glued-graph counterexample: $\lambda \equiv 1$ on $V_2$
and $\lambda(z) = \max(1, \sqrt{g(x_0, z)^{-1}})$ on $V_1$, ensuring $\lambda(z)^2 g(x_0, z)
\ge 1$ for every $z \in V_1$. -/
noncomputable def example36Lambda (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ)
    (m₂ : V₂ → ℝ) (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ : V₁ ⊕ V₂) : (V₁ ⊕ V₂) → ℝ
  | Sum.inl z =>
      max 1 (Real.sqrt ((greenKernel (gluedWeight b₁ b₂ x₁ x₂ c)
        (gluedMeasure m₁ m₂) x₀ (Sum.inl z)).toReal)⁻¹)
  | Sum.inr _ => 1

lemma example36Lambda_inl (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ : V₁ ⊕ V₂) (z : V₁) :
    example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z) =
      max 1 (Real.sqrt ((greenKernel (gluedWeight b₁ b₂ x₁ x₂ c)
        (gluedMeasure m₁ m₂) x₀ (Sum.inl z)).toReal)⁻¹) := by
  rfl

@[simp, grind =]
lemma example36Lambda_inr (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ : V₁ ⊕ V₂) (v : V₂) :
    example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inr v) = 1 := by
  rfl

lemma one_le_example36Lambda (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ y : V₁ ⊕ V₂) :
    1 ≤ example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y := by
  cases y with
  | inl z => exact le_max_left 1 _
  | inr v => simp

/-- Conformally rescaled measure $\tilde{m}(y) = \lambda(y)^2 m(y)$ on the glued graph. -/
noncomputable def example36Measure (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ)
    (m₂ : V₂ → ℝ) (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ y : V₁ ⊕ V₂) : ℝ :=
  (example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y) ^ 2 * gluedMeasure m₁ m₂ y

lemma example36Measure_def (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ y : V₁ ⊕ V₂) :
    example36Measure b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y =
      (example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y) ^ 2 * gluedMeasure m₁ m₂ y := by
  rfl

@[simp, grind =]
lemma example36Measure_inr (b₁ : V₁ → V₁ → ℝ) (b₂ : V₂ → V₂ → ℝ) (m₁ : V₁ → ℝ) (m₂ : V₂ → ℝ)
    (x₁ : V₁) (x₂ : V₂) (c : ℝ) (x₀ : V₁ ⊕ V₂) (v : V₂) :
    example36Measure b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inr v) = m₂ v := by
  simp [example36Measure_def]

/-- Positivity of the conformally rescaled measure `example36Measure`. -/
theorem example36Measure_pos {b₁ : V₁ → V₁ → ℝ} {b₂ : V₂ → V₂ → ℝ} {m₁ : V₁ → ℝ} {m₂ : V₂ → ℝ}
    (hm₁ : ∀ u, 0 < m₁ u) (hm₂ : ∀ v, 0 < m₂ v) (x₁ : V₁) (x₂ : V₂) (c : ℝ)
    (x₀ y : V₁ ⊕ V₂) : 0 < example36Measure b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y := by
  rw [example36Measure_def]
  have hlam : 0 < example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y :=
    lt_of_lt_of_le zero_lt_one (one_le_example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ y)
  exact mul_pos (sq_pos_of_pos hlam) (gluedMeasure_pos hm₁ hm₂ y)

/-- Gluing an infinite-volume connected locally finite graph $(V_1, b_1, m_1)$ and a stochastically
incomplete connected locally finite graph $(V_2, b_2, m_2)$ along a bridge edge and applying the
conformal measure change `example36Measure` produces a connected locally finite weighted graph that
is stochastically incomplete yet satisfies the $L^1$-Liouville property. -/
theorem example36_not_isStochasticallyComplete_and_isL1Liouville
    {b₁ : V₁ → V₁ → ℝ} {b₂ : V₂ → V₂ → ℝ}
    (hb₁ : IsGraphWeight b₁) (hb₂ : IsGraphWeight b₂)
    (hfin₁ : IsLocallyFiniteWeight b₁) (hfin₂ : IsLocallyFiniteWeight b₂)
    (hconn₁ : (supportGraph b₁ hb₁).Connected) (hconn₂ : (supportGraph b₂ hb₂).Connected)
    {m₁ : V₁ → ℝ} {m₂ : V₂ → ℝ} (hm₁ : ∀ u, 0 < m₁ u) (hm₂ : ∀ v, 0 < m₂ v)
    (hvol₁ : (∑' u : V₁, ENNReal.ofReal (m₁ u)) = ⊤)
    (hinc₂ : ¬ IsStochasticallyComplete b₂ m₂)
    (x₁ : V₁) (x₂ : V₂) {c : ℝ} (hc : 0 < c) (x₀ : V₁ ⊕ V₂) :
    ¬ IsStochasticallyComplete (gluedWeight b₁ b₂ x₁ x₂ c)
        (example36Measure b₁ b₂ m₁ m₂ x₁ x₂ c x₀) ∧
      IsL1Liouville (gluedWeight b₁ b₂ x₁ x₂ c)
        (example36Measure b₁ b₂ m₁ m₂ x₁ x₂ c x₀) := by
  let b := gluedWeight b₁ b₂ x₁ x₂ c
  let m := gluedMeasure m₁ m₂
  let m' := example36Measure b₁ b₂ m₁ m₂ x₁ x₂ c x₀
  have hb : IsGraphWeight b := isGraphWeight_gluedWeight hb₁ hb₂ x₁ x₂ hc.le
  have hfin : IsLocallyFiniteWeight b := isLocallyFiniteWeight_gluedWeight hfin₁ hfin₂ x₁ x₂ c
  have hconn : (supportGraph b hb).Connected :=
    connected_supportGraph_gluedWeight hb₁ hb₂ hconn₁ hconn₂ x₁ x₂ hc
  have hm : ∀ z, 0 < m z := gluedMeasure_pos hm₁ hm₂
  have hm' : ∀ z, 0 < m' z := example36Measure_pos hm₁ hm₂ x₁ x₂ c x₀
  refine ⟨not_isStochasticallyComplete_gluedWeight hb₁ hb₂ hfin₁ hfin₂ hm₂ hinc₂ x₁ x₂ hc.le
      hm' (example36Measure_inr b₁ b₂ m₁ m₂ x₁ x₂ c x₀), ?_⟩
  rw [isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm' x₀]
  have hterm : ∀ z : V₁,
      ENNReal.ofReal (m₁ z) ≤ greenKernel b m' x₀ (Sum.inl z) * ENNReal.ofReal (m' (Sum.inl z)) :=
    by
    intro z
    rw [greenKernel_conformal hb hfin hconn hm' hm x₀ (Sum.inl z)]
    have hg_pos : 0 < greenKernel b m x₀ (Sum.inl z) :=
      greenKernel_pos hb hfin hm hconn x₀ (Sum.inl z)
    by_cases htop : greenKernel b m x₀ (Sum.inl z) = ⊤
    · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hm' (Sum.inl z))).ne']
      exact le_top
    · have hg_real_pos : 0 < (greenKernel b m x₀ (Sum.inl z)).toReal :=
        ENNReal.toReal_pos hg_pos.ne' htop
      have hlam_ge : Real.sqrt ((greenKernel b m x₀ (Sum.inl z)).toReal)⁻¹ ≤
          example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z) :=
        le_max_right 1 _
      have hsq : ((greenKernel b m x₀ (Sum.inl z)).toReal)⁻¹ ≤
          (example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z)) ^ 2 := by
        calc
          ((greenKernel b m x₀ (Sum.inl z)).toReal)⁻¹ =
              (Real.sqrt ((greenKernel b m x₀ (Sum.inl z)).toReal)⁻¹) ^ 2 :=
            (Real.sq_sqrt (inv_nonneg.mpr hg_real_pos.le)).symm
          _ ≤ (example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam_ge 2
      have hprod : m₁ z ≤ (greenKernel b m x₀ (Sum.inl z)).toReal * m' (Sum.inl z) := by
        change m₁ z ≤ (greenKernel b m x₀ (Sum.inl z)).toReal *
          ((example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z)) ^ 2 * m₁ z)
        have h1 : 1 ≤ (greenKernel b m x₀ (Sum.inl z)).toReal *
            (example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z)) ^ 2 := by
          calc
            (1 : ℝ) = (greenKernel b m x₀ (Sum.inl z)).toReal *
                ((greenKernel b m x₀ (Sum.inl z)).toReal)⁻¹ :=
              (mul_inv_cancel₀ hg_real_pos.ne').symm
            _ ≤ (greenKernel b m x₀ (Sum.inl z)).toReal *
                (example36Lambda b₁ b₂ m₁ m₂ x₁ x₂ c x₀ (Sum.inl z)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hg_real_pos.le
        nlinarith [hm₁ z]
      calc
        ENNReal.ofReal (m₁ z)
          ≤ ENNReal.ofReal ((greenKernel b m x₀ (Sum.inl z)).toReal * m' (Sum.inl z)) :=
            ENNReal.ofReal_le_ofReal hprod
        _ = greenKernel b m x₀ (Sum.inl z) * ENNReal.ofReal (m' (Sum.inl z)) := by
            rw [ENNReal.ofReal_mul hg_real_pos.le, ENNReal.ofReal_toReal htop]
  have hle : (∑' z : V₁, ENNReal.ofReal (m₁ z)) ≤ meanExitTime b m' x₀ := by
    rw [meanExitTime_def]
    calc
      (∑' z : V₁, ENNReal.ofReal (m₁ z))
        ≤ ∑' z : V₁, greenKernel b m' x₀ (Sum.inl z) * ENNReal.ofReal (m' (Sum.inl z)) :=
          tsum_le_tsum hterm
      _ ≤ ∑' y : V₁ ⊕ V₂, greenKernel b m' x₀ y * ENNReal.ofReal (m' y) :=
          tsum_comp_le_tsum_of_injective Sum.inl_injective
            (fun y : V₁ ⊕ V₂ ↦ greenKernel b m' x₀ y * ENNReal.ofReal (m' y))
  rw [hvol₁] at hle
  exact top_le_iff.mp hle

/-- Concrete witness of a connected locally finite weighted graph that is stochastically incomplete
yet $L^1$-Liouville, obtained by gluing the half-line `pathWeight` and the explosive
half-line `natExplosiveWeight` with unit vertex measures and applying `example36Measure`. -/
theorem exists_not_isStochasticallyComplete_and_isL1Liouville_glued :
    ∃ (V : Type) (b : V → V → ℝ) (hb : IsGraphWeight b) (m : V → ℝ),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ x, 0 < m x) ∧
        ¬ IsStochasticallyComplete b m ∧ IsL1Liouville b m := by
  let b := gluedWeight pathWeight natExplosiveWeight 0 0 1
  let m := example36Measure pathWeight natExplosiveWeight
    (fun _ ↦ 1) (fun _ ↦ 1) 0 0 1 (Sum.inr 0)
  have hb : IsGraphWeight b :=
    isGraphWeight_gluedWeight isGraphWeight_pathWeight isGraphWeight_natExplosiveWeight
      0 0 zero_le_one
  have hvol₁ : (∑' _ : ℕ, ENNReal.ofReal (1 : ℝ)) = ⊤ := by
    simp
  have hmain := example36_not_isStochasticallyComplete_and_isL1Liouville
    isGraphWeight_pathWeight isGraphWeight_natExplosiveWeight
    isLocallyFiniteWeight_pathWeight isLocallyFiniteWeight_natExplosiveWeight
    connected_supportGraph_pathWeight connected_supportGraph_natExplosiveWeight
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hvol₁
    not_isStochasticallyComplete_natExplosiveWeight 0 0 zero_lt_one (Sum.inr 0)
  exact ⟨ℕ ⊕ ℕ, b, hb, m,
    isLocallyFiniteWeight_gluedWeight isLocallyFiniteWeight_pathWeight
      isLocallyFiniteWeight_natExplosiveWeight 0 0 1,
    connected_supportGraph_gluedWeight isGraphWeight_pathWeight
      isGraphWeight_natExplosiveWeight connected_supportGraph_pathWeight
      connected_supportGraph_natExplosiveWeight 0 0 zero_lt_one,
    example36Measure_pos (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) 0 0 1 (Sum.inr 0),
    hmain.1, hmain.2⟩

end GluedGraphExample

end Papers.arxiv_2305_01300
