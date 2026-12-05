module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexSmoothDescent
public import Papers.arxiv_2302_00045.GalerkinExample

/-!
# Appendix Lemma A.1, Bounded Selections (Lemma 3.2), and Neural Control Existence (Prop. 3.3)

Complete formalization of Appendix A (Lemma A.1) and Section 3.3.1 (Lemma 3.2 and Proposition 3.3)
of `arXiv:2302.00045`:

1. **Appendix Lemma A.1**: `O(1 / (k * h))` objective suboptimality bound
   for constant-step gradient descent on convex `L`-smooth functions on `EuclideanSpace ℝ (Fin d)`.
2. **Lemma 3.2**: finite-open-subcover construction of a bounded
   (finite-range) tangent control field `v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)`
   achieving `√(ψ_θ(v(θ))) ≤ ε` across `closure Θ` for every `ε > ε_bar`.
3. **Proposition 3.3**: finite-horizon unrolled gradient-descent control
   `unrolledGDControl` (`ContinuousOn` on `closure Θ`, `DifferentiableOn` and `ContDiffOn` under
   entrywise Gram/load smoothness) combined with single-hidden-layer `Real.tanh` universal
   approximation to construct a `C^∞` neural control network `Φ : NeuralNetwork.ANN` achieving
   `√(ψ_θ(V_ξ(θ))) ≤ ε` across `closure Θ`, both for fixed `(u, Θ, ε_bar)` and for families
   satisfying `SatisfiesROMRegularity` and `HasArbitraryTangentProjection`.

## Main declarations

- **Appendix Lemma A.1**: `gradDescent_sub_le_lemma_appendix`,
  `gradDescent_sub_le_lemma_appendix_lt`.
- **Bounded tangent control selection (Lemma 3.2)**:
  `exists_bounded_control_of_hasTangentProjectionBound`,
  `exists_bounded_control_of_satisfiesROMRegularity`.
- **Unrolled gradient descent and smooth neural control existence (Proposition 3.3)**:
  `unrolledGDControl`, `continuousOn_unrolledGDControl`, `differentiableOn_unrolledGDControl`,
  `contDiffOn_unrolledGDControl`, `exists_unrolledGDControl_approx`,
  `exists_neuralControl_approx_of_hasTangentProjectionBound`,
  `exists_neuralControl_of_satisfiesROMRegularity`,
  `exists_neuralControl_of_arbitraryTangentProjection`,
  `exists_neuralControl_of_arbitraryTangentProjection_regularity`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Appendix A, Lemma A.1 (`\label{lem:appendix}`, `\eqref{eq:psiK_bound}`):
  `gradDescent_sub_le_lemma_appendix`, `gradDescent_sub_le_lemma_appendix_lt`.
- Section 3.3.1, Lemma 3.2 (`\label{lem:bounded}`, `\eqref{eq:thm-delta-bound}`):
  `exists_bounded_control_of_hasTangentProjectionBound`,
  `exists_bounded_control_of_satisfiesROMRegularity`.
- Section 3.3.1, Proposition 3.3 (`\label{prop:F_exists}`, `\eqref{eq:V_bound}`,
  `\eqref{eq:psiK_bound}`, `\eqref{eq:psi_opt}`): `unrolledGDControl`,
  `continuousOn_unrolledGDControl`, `differentiableOn_unrolledGDControl`,
  `contDiffOn_unrolledGDControl`, `exists_unrolledGDControl_approx`,
  `exists_neuralControl_approx_of_hasTangentProjectionBound`,
  `exists_neuralControl_of_satisfiesROMRegularity`,
  `exists_neuralControl_of_arbitraryTangentProjection`,
  `exists_neuralControl_of_arbitraryTangentProjection_regularity`.

## Formalization Notes

See `README.md#formalization-notes`: in Proposition 3.3, the gradient
`\nabla \psi_\theta(w) = 2 (G(\theta) w - p(\theta))` has Lipschitz constant `2 ‖G(θ)‖ ≤ 2 λ_G`, so
applying Appendix Lemma A.1 requires step size `0 < h ≤ 1 / (2 λ_G)` rather than `0 < h < 1 / λ_G`;
`exists_unrolledGDControl_approx` chooses `h = 1 / (4 λ_G) < 1 / (2 λ_G)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace MeasureTheory Metric NeuralNetwork Optimization Set
  TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix Real RealInnerProductSpace Topology

/-! ### 1. Appendix Lemma A.1: Convex `L`-Smooth Gradient Descent Rate -/

section AppendixLemma

/-- **Appendix Lemma A.1 (closed step-size interval `0 < h ≤ 1 / L`)**: for a convex function
`f : EuclideanSpace ℝ (Fin d) → ℝ` with `L`-Lipschitz gradient `g` (`0 < L`), constant-step
gradient descent `gradDescentIter g h x₀ k` (`1 ≤ k`) satisfies
`f (x_k) - f (y) ≤ ‖x₀ - y‖ ^ 2 / (2 * k * h)`. -/
theorem gradDescent_sub_le_lemma_appendix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L h : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hg : ∀ x : EuclideanSpace ℝ (Fin d), HasGradientAt f (g x) x)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hh0 : 0 < h) (hh : h ≤ 1 / L) (x₀ y : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_of_le_one_div
    (hasLipschitzGrad_of_hasGradientAt hL.le hg hlip) hconv hL hh0 hh x₀ y hk

/-- Strict step-size specialization (`0 < h < 1 / L`) of `gradDescent_sub_le_lemma_appendix`. -/
theorem gradDescent_sub_le_lemma_appendix_lt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L h : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hg : ∀ x : EuclideanSpace ℝ (Fin d), HasGradientAt f (g x) x)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hh0 : 0 < h) (hh : h < 1 / L) (x₀ y : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  gradDescent_sub_le_lemma_appendix hconv hL hg hlip hh0 hh.le x₀ y hk

end AppendixLemma

/-! ### 2. Lemma 3.2: Bounded Tangent Control Selection via Finite Subcover -/

section BoundedSelection

private lemma continuousOn_gramMatrix_clm {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {μ : Measure X} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hG : ContinuousOn (gramMatrix u μ) S) :
    ContinuousOn (fun θ ↦ (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap) S :=
  continuousOn_toEuclideanLin_toContinuousLinearMap fun i j ↦
    (continuous_apply_apply i j).comp_continuousOn hG

private lemma tangentLoss_eq_affineQuadObj {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {θ : EuclideanSpace ℝ (Fin m)}
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w : EuclideanSpace ℝ (Fin m)) :
    tangentLoss u F μ θ w =
      affineQuadObj (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
        (loadVector u F μ θ) (rhsEnergy u F μ θ) w := by
  rw [tangentLoss_eq_quadratic hgrad hF w, affineQuadObj_apply]
  have h1 : ⟪w, (gramMatrix u μ θ).toEuclideanLin w⟫_ℝ =
      ⟪(gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap w, w⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪w, loadVector u F μ θ⟫_ℝ = ⟪loadVector u F μ θ, w⟫_ℝ := real_inner_comm _ _
  rw [h1, h2]

private lemma continuousOn_tangentLoss_const {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {ε_bar : ℝ}
    (hG : ContinuousOn (gramMatrix u μ) (closure Θ))
    (hp : ContinuousOn (loadVector u F μ) (closure Θ))
    (hq : ContinuousOn (rhsEnergy u F μ) (closure Θ))
    (hproj : HasTangentProjectionBound u F μ Θ ε_bar)
    (α : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun θ ↦ tangentLoss u F μ θ α) (closure Θ) := by
  have hquad_cont : ContinuousOn
      (fun θ ↦ affineQuadObj (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
        (loadVector u F μ θ) (rhsEnergy u F μ θ) α) (closure Θ) := by
    simp only [affineQuadObj_apply]
    have hAα : ContinuousOn
        (fun θ ↦ (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap α) (closure Θ) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) α).continuous.comp_continuousOn
        (continuousOn_gramMatrix_clm hG)
    exact ((hAα.inner continuousOn_const).sub
      (continuousOn_const.mul (hp.inner continuousOn_const))).add hq
  refine hquad_cont.congr fun θ hθ ↦ ?_
  obtain ⟨hgrad, hF, _⟩ := hproj θ hθ
  exact tangentLoss_eq_affineQuadObj hgrad hF α

/-- **Lemma 3.2 (Bounded tangent control selection on `closure Θ`)**: if `Θ` is bounded,
`gramMatrix`, `loadVector`, and `rhsEnergy` are continuous on `closure Θ`, and `(u, F)` satisfies
`HasTangentProjectionBound u F μ Θ ε_bar`, then for every `ε > ε_bar` there exist `M_v > 0` and a
finite-range selection `v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` on `closure Θ`
such that `‖v θ‖ < M_v` and `√(ψ_θ(v(θ))) ≤ ε` for all `θ ∈ closure Θ`. -/
theorem exists_bounded_control_of_hasTangentProjectionBound {m : ℕ} {X : Type*}
    [MeasurableSpace X] {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ}
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    (hG : ContinuousOn (gramMatrix u μ) (closure Θ))
    (hp : ContinuousOn (loadVector u F μ) (closure Θ))
    (hq : ContinuousOn (rhsEnergy u F μ) (closure Θ))
    {ε_bar : ℝ} (hproj : HasTangentProjectionBound u F μ Θ ε_bar)
    {ε : ℝ} (hε : ε_bar < ε) :
    ∃ (M_v : ℝ) (v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < M_v ∧ (v '' closure Θ).Finite ∧
      (∀ θ ∈ closure Θ, ‖v θ‖ < M_v) ∧
      (∀ θ ∈ closure Θ, Real.sqrt (tangentLoss u F μ θ (v θ)) ≤ ε) := by
  classical
  rcases (closure Θ).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, 0, zero_lt_one, ?_, ?_, ?_⟩ <;> simp [hempty]
  · obtain ⟨θ₀, hθ₀⟩ := hne
    obtain ⟨_, _, α₀, hα₀⟩ := hproj θ₀ hθ₀
    have hε_pos : 0 < ε := (Real.sqrt_nonneg _).trans_lt (hα₀.trans_lt hε)
    let α_sel : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun ζ ↦
      if hζ : ζ ∈ closure Θ then (hproj ζ hζ).2.2.choose else 0
    have hα_lt : ∀ ζ ∈ closure Θ, tangentLoss u F μ ζ (α_sel ζ) < ε ^ 2 := fun ζ hζ ↦ by
      have hspec : Real.sqrt (tangentLoss u F μ ζ (α_sel ζ)) ≤ ε_bar := by
        simpa only [α_sel, dite_eq_left hζ] using (hproj ζ hζ).2.2.choose_spec
      have hlt : Real.sqrt (tangentLoss u F μ ζ (α_sel ζ)) < ε := hspec.trans_lt hε
      calc tangentLoss u F μ ζ (α_sel ζ)
          = (Real.sqrt (tangentLoss u F μ ζ (α_sel ζ))) ^ 2 :=
            (Real.sq_sqrt (tangentLoss_nonneg u F μ ζ (α_sel ζ))).symm
        _ < ε ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    have hopen_rel : ∀ ζ ∈ closure Θ, ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧
        ∀ θ ∈ closure Θ, θ ∈ U ↔ tangentLoss u F μ θ (α_sel ζ) < ε ^ 2 := fun ζ _ ↦ by
      have hcont_sub : Continuous ((closure Θ).domRestrict fun θ ↦ tangentLoss u F μ θ (α_sel ζ)) :=
        continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_tangentLoss_const hG hp hq hproj (α_sel ζ))
      have hiso :
          IsOpen (((closure Θ).domRestrict fun θ ↦ tangentLoss u F μ θ (α_sel ζ)) ⁻¹'
            Iio (ε ^ 2)) :=
        isOpen_Iio.preimage hcont_sub
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hiso
      refine ⟨U, hU_open, fun θ hθ ↦ ?_⟩
      simpa using Set.ext_iff.mp hU_eq ⟨θ, hθ⟩
    let U_sel : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)) := fun ζ ↦
      if hζ : ζ ∈ closure Θ then (hopen_rel ζ hζ).choose else Set.univ
    have hU_open : ∀ ζ ∈ closure Θ, IsOpen (U_sel ζ) := fun ζ hζ ↦ by
      simpa only [U_sel, dite_eq_left hζ] using (hopen_rel ζ hζ).choose_spec.1
    have hU_iff : ∀ ζ ∈ closure Θ, ∀ θ ∈ closure Θ,
        θ ∈ U_sel ζ ↔ tangentLoss u F μ θ (α_sel ζ) < ε ^ 2 := fun ζ hζ θ hθ ↦ by
      simpa only [U_sel, dite_eq_left hζ] using (hopen_rel ζ hζ).choose_spec.2 θ hθ
    have hcover : closure Θ ⊆ ⋃ ζ ∈ closure Θ, U_sel ζ := fun θ hθ ↦
      mem_iUnion₂.mpr ⟨θ, hθ, (hU_iff θ hθ θ hθ).mpr (hα_lt θ hθ)⟩
    obtain ⟨s_set, hs_sub_set, hs_fin, hs_cov_set⟩ :=
      hΘ.isCompact_closure.elim_finite_subcover_image hU_open hcover
    let s : Finset (EuclideanSpace ℝ (Fin m)) := hs_fin.toFinset
    have hs_sub : ∀ ζ ∈ s, ζ ∈ closure Θ := fun ζ hζ ↦ hs_sub_set (hs_fin.mem_toFinset.mp hζ)
    have hs_cov : ∀ θ ∈ closure Θ, ∃ ζ ∈ s, θ ∈ U_sel ζ := fun θ hθ ↦ by
      obtain ⟨ζ, hζ_mem, hθ_U⟩ := mem_iUnion₂.mp (hs_cov_set hθ)
      exact ⟨ζ, hs_fin.mem_toFinset.mpr hζ_mem, hθ_U⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨ζ, hζs, _⟩ := hs_cov θ₀ hθ₀
      exact ⟨ζ, hζs⟩
    let v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun θ ↦
      if h : ∃ ζ ∈ s, θ ∈ U_sel ζ then α_sel h.choose else 0
    let M_v : ℝ := (s.sup' hs_ne fun ζ ↦ ‖α_sel ζ‖) + 1
    have hMv_pos : 0 < M_v := by
      obtain ⟨ζ₁, hζ₁⟩ := id hs_ne
      have h0 : 0 ≤ s.sup' hs_ne fun ζ ↦ ‖α_sel ζ‖ :=
        (norm_nonneg (α_sel ζ₁)).trans (Finset.le_sup' (fun ζ ↦ ‖α_sel ζ‖) hζ₁)
      linarith
    have hv_fin : (v '' closure Θ).Finite := by
      refine (s.image α_sel).finite_toSet.subset ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hex := hs_cov θ hθ
      have hv_eq : v θ = α_sel hex.choose := dite_eq_left hex
      rw [hv_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem α_sel hex.choose_spec.1)
    refine ⟨M_v, v, hMv_pos, hv_fin, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
    · have hex := hs_cov θ hθ
      have hv_eq : v θ = α_sel hex.choose := dite_eq_left hex
      rw [hv_eq]
      have hle := Finset.le_sup' (fun ζ ↦ ‖α_sel ζ‖) hex.choose_spec.1
      linarith
    · have hex := hs_cov θ hθ
      have hv_eq : v θ = α_sel hex.choose := dite_eq_left hex
      rw [hv_eq]
      have hlt : tangentLoss u F μ θ (α_sel hex.choose) < ε ^ 2 :=
        (hU_iff hex.choose (hs_sub _ hex.choose_spec.1) θ hθ).mp hex.choose_spec.2
      exact (Real.sqrt_le_sqrt hlt.le).trans_eq (Real.sqrt_sq hε_pos.le)

/-- `SatisfiesROMRegularity` specialization of Lemma 3.2
(`exists_bounded_control_of_hasTangentProjectionBound`). -/
theorem exists_bounded_control_of_satisfiesROMRegularity {m d : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {L ε_bar : ℝ}
    (hΘ : IsBounded Θ)
    (hreg : SatisfiesROMRegularity u F Ω μ Θ L)
    (hproj : HasTangentProjectionBound u F μ Θ ε_bar)
    {ε : ℝ} (hε : ε_bar < ε) :
    ∃ (M_v : ℝ) (v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < M_v ∧ (v '' closure Θ).Finite ∧
      (∀ θ ∈ closure Θ, ‖v θ‖ < M_v) ∧
      (∀ θ ∈ closure Θ, Real.sqrt (tangentLoss u F μ θ (v θ)) ≤ ε) :=
  exists_bounded_control_of_hasTangentProjectionBound hΘ hreg.continuousOn_gramMatrix
    hreg.continuousOn_loadVector hreg.continuousOn_rhsEnergy hproj hε

end BoundedSelection

/-! ### 3. Proposition 3.3: Unrolled Gradient Descent & Smooth Neural Control Existence -/

section NeuralControlExistence

/-- Finite-horizon unrolled gradient-descent control map `w_K(θ)` starting from `w_0(θ) = 0` with
step size `h` on the parametric quadratic tangent loss `ψ_θ(w)` (`main.tex`, Proposition 3.3). -/
def unrolledGDControl {m : ℕ} {X : Type*} [MeasurableSpace X]
    (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
    (h : ℝ) (K : ℕ) (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradDescentIter
    (affineQuadGrad (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
      (loadVector u F μ θ))
    h 0 K

theorem unrolledGDControl_def {m : ℕ} {X : Type*} [MeasurableSpace X]
    (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
    (h : ℝ) (K : ℕ) :
    unrolledGDControl u F μ h K = fun θ ↦ gradDescentIter
      (affineQuadGrad (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
        (loadVector u F μ θ))
      h 0 K := rfl

@[simp, grind =]
theorem unrolledGDControl_zero {m : ℕ} {X : Type*} [MeasurableSpace X]
    (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
    (h : ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    unrolledGDControl u F μ h 0 θ = 0 := rfl

@[simp, grind =]
theorem unrolledGDControl_succ {m : ℕ} {X : Type*} [MeasurableSpace X]
    (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
    (h : ℝ) (K : ℕ) (θ : EuclideanSpace ℝ (Fin m)) :
    unrolledGDControl u F μ h (K + 1) θ =
      unrolledGDControl u F μ h K θ -
        h • ((2 : ℝ) • ((gramMatrix u μ θ).toEuclideanLin (unrolledGDControl u F μ h K θ) -
          loadVector u F μ θ)) := rfl

/-- `ContinuousOn` regularity of `unrolledGDControl u F μ h K` from continuity of `gramMatrix` and
`loadVector`. -/
theorem continuousOn_unrolledGDControl {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hG : ContinuousOn (gramMatrix u μ) S) (hp : ContinuousOn (loadVector u F μ) S)
    (h : ℝ) (K : ℕ) :
    ContinuousOn (unrolledGDControl u F μ h K) S :=
  continuousOn_gradDescentIter_affineQuadGrad
    (continuousOn_gramMatrix_clm hG) hp continuousOn_const h K

/-- `DifferentiableOn` regularity of `unrolledGDControl u F μ h K` from entrywise Fréchet
differentiability of `gramMatrix` and differentiability of `loadVector`. -/
theorem differentiableOn_unrolledGDControl {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hG : ∀ i j : Fin m, DifferentiableOn ℝ (fun θ ↦ gramMatrix u μ θ i j) S)
    (hp : DifferentiableOn ℝ (loadVector u F μ) S)
    (h : ℝ) (K : ℕ) :
    DifferentiableOn ℝ (unrolledGDControl u F μ h K) S :=
  differentiableOn_gradDescentIter_affineQuadGrad
    (differentiableOn_toEuclideanLin_toContinuousLinearMap hG) hp (differentiableOn_const 0) h K

/-- `ContDiffOn` regularity of `unrolledGDControl u F μ h K` from entrywise `ContDiffOn` smoothness
of `gramMatrix` and `ContDiffOn` smoothness of `loadVector`. -/
theorem contDiffOn_unrolledGDControl {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {n : ℕ∞ω} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hG : ∀ i j : Fin m, ContDiffOn ℝ n (fun θ ↦ gramMatrix u μ θ i j) S)
    (hp : ContDiffOn ℝ n (loadVector u F μ) S)
    (h : ℝ) (K : ℕ) :
    ContDiffOn ℝ n (unrolledGDControl u F μ h K) S :=
  contDiffOn_gradDescentIter_affineQuadGrad
    (contDiffOn_toEuclideanLin_toContinuousLinearMap hG) hp contDiffOn_const h K

/-- **Unrolled gradient-descent approximation step of Proposition 3.3**: under boundedness of `Θ`,
continuity of `gramMatrix`, `loadVector`, and `rhsEnergy` on `closure Θ`, and
`HasTangentProjectionBound u F μ Θ ε_bar`, for every `ε > ε_bar` there exist step size `h > 0` and
iteration count `K ≥ 1` such that `unrolledGDControl u F μ h K` is continuous on `closure Θ` and
satisfies `√(ψ_θ(w_K(θ))) ≤ ε` across `closure Θ`. -/
theorem exists_unrolledGDControl_approx {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    (hG : ContinuousOn (gramMatrix u μ) (closure Θ))
    (hp : ContinuousOn (loadVector u F μ) (closure Θ))
    (hq : ContinuousOn (rhsEnergy u F μ) (closure Θ))
    {ε_bar : ℝ} (hproj : HasTangentProjectionBound u F μ Θ ε_bar)
    {ε : ℝ} (hε : ε_bar < ε) :
    ∃ (h : ℝ) (K : ℕ), 0 < h ∧ 1 ≤ K ∧
      ContinuousOn (unrolledGDControl u F μ h K) (closure Θ) ∧
      ∀ θ ∈ closure Θ, Real.sqrt (tangentLoss u F μ θ (unrolledGDControl u F μ h K θ)) ≤ ε := by
  rcases (closure Θ).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, 1, zero_lt_one, le_rfl, continuousOn_unrolledGDControl hG hp 1 1, ?_⟩
    simp [hempty]
  · obtain ⟨θ₀, hθ₀⟩ := hne
    obtain ⟨_, _, _, hα₀⟩ := hproj θ₀ hθ₀
    have hεbar_nn : 0 ≤ ε_bar := (Real.sqrt_nonneg _).trans hα₀
    have hε_pos : 0 < ε := hεbar_nn.trans_lt hε
    let ε₁ : ℝ := (ε_bar + ε) / 2
    have hε₁_gt : ε_bar < ε₁ := by dsimp [ε₁]; linarith
    have hε₁_lt : ε₁ < ε := by dsimp [ε₁]; linarith
    have hε₁_nn : 0 ≤ ε₁ := by linarith
    have hgap_pos : 0 < ε ^ 2 - ε₁ ^ 2 :=
      sub_pos.mpr (pow_lt_pow_left₀ hε₁_lt hε₁_nn two_ne_zero)
    obtain ⟨M_v, v, hMv_pos, _, hv_bdd, hv_err⟩ :=
      exists_bounded_control_of_hasTangentProjectionBound hΘ hG hp hq hproj hε₁_gt
    have hnormG_cont : ContinuousOn
        (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap‖) (closure Θ) :=
      continuous_norm.comp_continuousOn (continuousOn_gramMatrix_clm hG)
    obtain ⟨M_G, hMG⟩ := hΘ.isCompact_closure.exists_bound_of_continuousOn hnormG_cont
    let lam_G : ℝ := max M_G 1
    have hlamG_pos : 0 < lam_G := lt_of_lt_of_le zero_lt_one (le_max_right M_G 1)
    have hG_le : ∀ θ ∈ closure Θ,
        ‖(gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap‖ ≤ lam_G := fun θ hθ ↦ by
      have h1 := hMG θ hθ
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M_G 1)
    let h : ℝ := 1 / (4 * lam_G)
    have hh_pos : 0 < h := by positivity
    have hh_lt : h < 1 / (2 * lam_G) := by
      dsimp only [h]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (M_v ^ 2 / (2 * h * (ε ^ 2 - ε₁ ^ 2)))
    let K : ℕ := max K₀ 1
    have hK_ge : 1 ≤ K := le_max_right K₀ 1
    have hK_pos : 0 < (K : ℝ) := by positivity
    refine ⟨h, K, hh_pos, hK_ge, continuousOn_unrolledGDControl hG hp h K, fun θ hθ ↦ ?_⟩
    obtain ⟨hgrad, hF, _⟩ := hproj θ hθ
    let A := (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
    have hA_sa : IsSelfAdjoint A :=
      isSelfAdjoint_toEuclideanLin_toContinuousLinearMap_iff.mpr (isSymm_gramMatrix u μ θ)
    have hA_psd : ∀ w : EuclideanSpace ℝ (Fin m), 0 ≤ ⟪A w, w⟫_ℝ :=
      inner_toEuclideanLin_toContinuousLinearMap_nonneg (posSemidef_gramMatrix hgrad)
    have hrate := affineQuadObj_gradDescentIter_sub_le_of_lt_one_div
      hA_sa hA_psd hlamG_pos (hG_le θ hθ) hh_pos hh_lt
      (loadVector u F μ θ) (rhsEnergy u F μ θ) 0 (v θ) hK_ge
    change affineQuadObj (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
        (loadVector u F μ θ) (rhsEnergy u F μ θ) (unrolledGDControl u F μ h K θ) -
      affineQuadObj (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
        (loadVector u F μ θ) (rhsEnergy u F μ θ) (v θ) ≤
      ‖(0 : EuclideanSpace ℝ (Fin m)) - v θ‖ ^ 2 / (2 * (K : ℝ) * h) at hrate
    rw [← tangentLoss_eq_affineQuadObj hgrad hF (unrolledGDControl u F μ h K θ),
      ← tangentLoss_eq_affineQuadObj hgrad hF (v θ)] at hrate
    have hv_sq : tangentLoss u F μ θ (v θ) ≤ ε₁ ^ 2 := by
      calc tangentLoss u F μ θ (v θ)
          = (Real.sqrt (tangentLoss u F μ θ (v θ))) ^ 2 :=
            (Real.sq_sqrt (tangentLoss_nonneg u F μ θ (v θ))).symm
        _ ≤ ε₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hv_err θ hθ) 2
    have hrem_le : ‖(0 : EuclideanSpace ℝ (Fin m)) - v θ‖ ^ 2 / (2 * (K : ℝ) * h) ≤
        ε ^ 2 - ε₁ ^ 2 := by
      rw [zero_sub, norm_neg]
      have hnv_sq : ‖v θ‖ ^ 2 ≤ M_v ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv_bdd θ hθ).le 2
      have hK_gt : M_v ^ 2 / (2 * h * (ε ^ 2 - ε₁ ^ 2)) < (K : ℝ) :=
        hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1))
      have hprod_lt : M_v ^ 2 < (K : ℝ) * (2 * h * (ε ^ 2 - ε₁ ^ 2)) :=
        (div_lt_iff₀ (by positivity)).mp hK_gt
      rw [div_le_iff₀ (by positivity)]
      linarith
    have htot_sq : tangentLoss u F μ θ (unrolledGDControl u F μ h K θ) ≤ ε ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt htot_sq).trans_eq (Real.sqrt_sq hε_pos.le)

/-- **Proposition 3.3 (Existence of a smooth `Real.tanh` neural control field on `closure Θ`)**:
if `Θ` is bounded, `gramMatrix`, `loadVector`, and `rhsEnergy` are continuous on `closure Θ`, and
`HasTangentProjectionBound u F μ Θ ε_bar` holds, then for every `ε > ε_bar` there exists a
single-hidden-layer (`Φ.length = 2`) `Real.tanh` neural network `Φ : NeuralNetwork.ANN` with
input/output dimension `m` whose `C^∞` realization `V_ξ = Φ.realizeEuclid Real.tanh hin hout`
satisfies `√(ψ_θ(V_ξ(θ))) ≤ ε` for all `θ ∈ closure Θ`. -/
theorem exists_neuralControl_approx_of_hasTangentProjectionBound {m : ℕ} {X : Type*}
    [MeasurableSpace X] {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ}
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    (hG : ContinuousOn (gramMatrix u μ) (closure Θ))
    (hp : ContinuousOn (loadVector u F μ) (closure Θ))
    (hq : ContinuousOn (rhsEnergy u F μ) (closure Θ))
    {ε_bar : ℝ} (hproj : HasTangentProjectionBound u F μ Θ ε_bar)
    {ε : ℝ} (hε : ε_bar < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = m),
      Φ.length = 2 ∧
      ContDiff ℝ ∞ (Φ.realizeEuclid Real.tanh hin hout) ∧
      ∀ θ ∈ closure Θ,
        Real.sqrt (tangentLoss u F μ θ (Φ.realizeEuclid Real.tanh hin hout θ)) ≤ ε := by
  rcases (closure Θ).eq_empty_or_nonempty with hempty | hne
  · let Φ₀ := singleHiddenVecANN m m 1 0 0 0 0
    refine ⟨Φ₀, rfl, rfl, rfl, Φ₀.contDiff_realizeEuclid_tanh rfl rfl, ?_⟩
    simp [hempty]
  · let ε₂ : ℝ := (ε_bar + ε) / 2
    have hε₂_gt : ε_bar < ε₂ := by dsimp [ε₂]; linarith
    have hε₂_lt : ε₂ < ε := by dsimp [ε₂]; linarith
    obtain ⟨h, K, _, _, hV_cont, hV_err⟩ :=
      exists_unrolledGDControl_approx hΘ hG hp hq hproj hε₂_gt
    have hnormG_cont : ContinuousOn
        (fun θ ↦ ‖(gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap‖) (closure Θ) :=
      continuous_norm.comp_continuousOn (continuousOn_gramMatrix_clm hG)
    obtain ⟨M_G, hMG⟩ := hΘ.isCompact_closure.exists_bound_of_continuousOn hnormG_cont
    let lam_G : ℝ := max M_G 1
    have hlamG_pos : 0 < lam_G := lt_of_lt_of_le zero_lt_one (le_max_right M_G 1)
    have hG_le : ∀ θ ∈ closure Θ,
        ‖(gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap‖ ≤ lam_G := fun θ hθ ↦ by
      have h1 := hMG θ hθ
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M_G 1)
    let δ : ℝ := (ε - ε₂) / Real.sqrt lam_G
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hε₂_lt) (Real.sqrt_pos.mpr hlamG_pos)
    obtain ⟨Φ, hin, hout, hlen, hΦ_approx⟩ :=
      exists_singleHiddenVecANN_tanh_approx m m hΘ.isCompact_closure hV_cont hδ_pos
    refine ⟨Φ, hin, hout, hlen, Φ.contDiff_realizeEuclid_tanh hin hout, fun θ hθ ↦ ?_⟩
    obtain ⟨hgrad, hF, _⟩ := hproj θ hθ
    let V_ξ := Φ.realizeEuclid Real.tanh hin hout θ
    let V_gd := unrolledGDControl u F μ h K θ
    let f_lp := hF.toLp (F (u θ))
    let S : EuclideanSpace ℝ (Fin m) → Lp ℝ 2 μ := fun α ↦
      ∑ i : Fin m, α i • (hgrad i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ)
    have hS_sub : S V_ξ - S V_gd = S (V_ξ - V_gd) := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, sub_smul]
    have hS_norm_le : ‖S (V_ξ - V_gd)‖ ≤ Real.sqrt lam_G * ‖V_ξ - V_gd‖ := by
      have hS_eq := toLp_paramDirectionalDeriv_eq_sum hgrad (V_ξ - V_gd)
      simp only [paramTangentBasisLp_def] at hS_eq
      have hsq_eq : ‖S (V_ξ - V_gd)‖ ^ 2 =
          ⟪V_ξ - V_gd, (gramMatrix u μ θ).toEuclideanLin (V_ξ - V_gd)⟫_ℝ := by
        change ‖∑ i : Fin m, (V_ξ - V_gd) i • _‖ ^ 2 = _
        rw [← hS_eq, norm_lp_two_sq_eq_integral
          (memLp_paramDirectionalDeriv hgrad (V_ξ - V_gd)).coeFn_toLp,
          inner_gramMatrix_toEuclideanLin_self hgrad]
      let A := (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
      have hsq_le : ‖S (V_ξ - V_gd)‖ ^ 2 ≤ (Real.sqrt lam_G * ‖V_ξ - V_gd‖) ^ 2 := by
        rw [hsq_eq, mul_pow, Real.sq_sqrt hlamG_pos.le]
        calc ⟪V_ξ - V_gd, A (V_ξ - V_gd)⟫_ℝ
            ≤ ‖V_ξ - V_gd‖ * ‖A (V_ξ - V_gd)‖ := real_inner_le_norm _ _
          _ ≤ ‖V_ξ - V_gd‖ * (‖A‖ * ‖V_ξ - V_gd‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ * ‖V_ξ - V_gd‖ ^ 2 := by ring
          _ ≤ lam_G * ‖V_ξ - V_gd‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hG_le θ hθ) (sq_nonneg _)
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq_le).trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))))
    have hsqrt_ξ : Real.sqrt (tangentLoss u F μ θ V_ξ) = ‖S V_ξ - f_lp‖ := by
      rw [tangentLoss_eq_norm_lp_sq hgrad hF V_ξ, Real.sqrt_sq (norm_nonneg _)]
    have hsqrt_gd : Real.sqrt (tangentLoss u F μ θ V_gd) = ‖S V_gd - f_lp‖ := by
      rw [tangentLoss_eq_norm_lp_sq hgrad hF V_gd, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt_ξ]
    have hsplit : S V_ξ - f_lp = (S V_gd - f_lp) + (S V_ξ - S V_gd) := by abel
    rw [hsplit]
    calc ‖(S V_gd - f_lp) + (S V_ξ - S V_gd)‖
        ≤ ‖S V_gd - f_lp‖ + ‖S V_ξ - S V_gd‖ := norm_add_le _ _
      _ = Real.sqrt (tangentLoss u F μ θ V_gd) + ‖S (V_ξ - V_gd)‖ := by rw [hsqrt_gd, hS_sub]
      _ ≤ ε₂ + Real.sqrt lam_G * ‖V_ξ - V_gd‖ := add_le_add (hV_err θ hθ) hS_norm_le
      _ ≤ ε₂ + Real.sqrt lam_G * δ := by
          linarith [mul_le_mul_of_nonneg_left (hΦ_approx θ hθ).le (Real.sqrt_nonneg lam_G)]
      _ = ε := by
          dsimp only [δ]
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hlamG_pos).ne']
          ring

/-- **Proposition 3.3 under `SatisfiesROMRegularity` + `HasTangentProjectionBound`**: constructs a
smooth single-hidden-layer `Real.tanh` neural control network `Φ : NeuralNetwork.ANN` achieving
`√(ψ_θ(V_ξ(θ))) ≤ ε` across `closure Θ` for every `ε > ε_bar`. -/
theorem exists_neuralControl_of_satisfiesROMRegularity {m d : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {L ε_bar : ℝ}
    (hΘ : IsBounded Θ)
    (hreg : SatisfiesROMRegularity u F Ω μ Θ L)
    (hproj : HasTangentProjectionBound u F μ Θ ε_bar)
    {ε : ℝ} (hε : ε_bar < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = m),
      Φ.length = 2 ∧
      ContDiff ℝ ∞ (Φ.realizeEuclid Real.tanh hin hout) ∧
      ∀ θ ∈ closure Θ,
        Real.sqrt (tangentLoss u F μ θ (Φ.realizeEuclid Real.tanh hin hout θ)) ≤ ε :=
  exists_neuralControl_approx_of_hasTangentProjectionBound hΘ hreg.continuousOn_gramMatrix
    hreg.continuousOn_loadVector hreg.continuousOn_rhsEnergy hproj hε

/-- **Arbitrary-accuracy neural control existence (`ε_bar → 0` corollary of Proposition 3.3)**:
for a family `u_fam` satisfying `HasArbitraryTangentProjection` with continuous Gram, load, and
RHS energy functionals on each parameter closure, for every `ε > 0` there exist a member `k`, a
nonempty bounded open domain `Θ`, and a smooth `Real.tanh` neural control network `Φ` achieving
`√(ψ_θ(V_ξ(θ))) ≤ ε` across `closure Θ`. -/
theorem exists_neuralControl_of_arbitraryTangentProjection {ι X : Type*} [MeasurableSpace X]
    {m_fam : ι → ℕ} {u_fam : ∀ k : ι, EuclideanSpace ℝ (Fin (m_fam k)) → X → ℝ}
    {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    (harb : HasArbitraryTangentProjection u_fam F μ)
    (hcont : ∀ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k)))),
      IsOpen Θ → IsBounded Θ →
        ContinuousOn (gramMatrix (u_fam k) μ) (closure Θ) ∧
        ContinuousOn (loadVector (u_fam k) F μ) (closure Θ) ∧
        ContinuousOn (rhsEnergy (u_fam k) F μ) (closure Θ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k))))
      (Φ : ANN) (hin : Φ.inDim = m_fam k) (hout : Φ.outDim = m_fam k),
      IsOpen Θ ∧ IsBounded Θ ∧ Θ.Nonempty ∧ Φ.length = 2 ∧
      ContDiff ℝ ∞ (Φ.realizeEuclid Real.tanh hin hout) ∧
      ∀ θ ∈ closure Θ,
        Real.sqrt (tangentLoss (u_fam k) F μ θ (Φ.realizeEuclid Real.tanh hin hout θ)) ≤ ε := by
  obtain ⟨k, Θ, hopen, hbdd, hne, hproj⟩ := harb (ε / 2) (half_pos hε)
  obtain ⟨hG, hp, hq⟩ := hcont k Θ hopen hbdd
  obtain ⟨Φ, hin, hout, hlen, hcd, herr⟩ :=
    exists_neuralControl_approx_of_hasTangentProjectionBound hbdd hG hp hq hproj (half_lt_self hε)
  exact ⟨k, Θ, Φ, hin, hout, hopen, hbdd, hne, hlen, hcd, herr⟩

/-- **Family-level Proposition 3.3 under `SatisfiesROMRegularity` +
`HasArbitraryTangentProjection`**: for a family `u_fam` on `Ω ⊆ ℝ^d` satisfying
`HasArbitraryTangentProjection u_fam F μ` and `SatisfiesROMRegularity` on bounded open parameter
domains, for every `ε > 0` there exist a member `k`, a nonempty bounded open domain `Θ`, and a
smooth single-hidden-layer `Real.tanh` neural control network `Φ` achieving
`√(ψ_θ(V_ξ(θ))) ≤ ε` across `closure Θ`. -/
theorem exists_neuralControl_of_arbitraryTangentProjection_regularity {ι : Type*} {d : ℕ}
    {m_fam : ι → ℕ}
    {u_fam : ∀ k : ι, EuclideanSpace ℝ (Fin (m_fam k)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (harb : HasArbitraryTangentProjection u_fam F μ)
    (hreg : ∀ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k)))),
      IsOpen Θ → IsBounded Θ → ∃ L : ℝ, SatisfiesROMRegularity (u_fam k) F Ω μ Θ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ι) (Θ : Set (EuclideanSpace ℝ (Fin (m_fam k))))
      (Φ : ANN) (hin : Φ.inDim = m_fam k) (hout : Φ.outDim = m_fam k),
      IsOpen Θ ∧ IsBounded Θ ∧ Θ.Nonempty ∧ Φ.length = 2 ∧
      ContDiff ℝ ∞ (Φ.realizeEuclid Real.tanh hin hout) ∧
      ∀ θ ∈ closure Θ,
        Real.sqrt (tangentLoss (u_fam k) F μ θ (Φ.realizeEuclid Real.tanh hin hout θ)) ≤ ε :=
  exists_neuralControl_of_arbitraryTangentProjection harb
    (fun k Θ hopen hbdd ↦
      let ⟨_, hr⟩ := hreg k Θ hopen hbdd
      ⟨hr.continuousOn_gramMatrix, hr.continuousOn_loadVector, hr.continuousOn_rhsEnergy⟩) hε

end NeuralControlExistence

end Papers.arxiv_2302_00045

end

