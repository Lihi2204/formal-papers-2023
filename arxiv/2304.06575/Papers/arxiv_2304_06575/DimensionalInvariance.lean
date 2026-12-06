module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Badger, "Adversarial Examples
   from Dimensional Invariance", arXiv:2304.06575 (v1), https://arxiv.org/abs/2304.06575v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.JordanCurve.ArcCrossing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.Bases

/-!
# Dimensional Invariance and Discontinuous Bijections

This module formalizes Section 3 and Figure 1 (`Figures/discontinuous_proof.png`) of
Benjamin L. Badger, *Adversarial Examples from Dimensional Invariance* (`arXiv:2304.06575v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_06575.IsNowhereContinuous`,
  `Papers.arxiv_2304_06575.isNowhereContinuous_def`,
  `Papers.arxiv_2304_06575.isNowhereContinuous_iff`,
  `Papers.arxiv_2304_06575.metricContinuous_iff`,
  `Papers.arxiv_2304_06575.not_continuous_iff`,
  `Papers.arxiv_2304_06575.nowhereContinuous_iff`,
  `Papers.arxiv_2304_06575.isNowhereContinuous_not_continuous`:
  metric $\varepsilon$–$\delta$ continuity, discontinuity, and nowhere continuity.
* `Papers.arxiv_2304_06575.finrank_eq_of_continuous_bijective`,
  `Papers.arxiv_2304_06575.manifold_dim_eq_of_continuous_bijective`,
  `Papers.arxiv_2304_06575.bijective_not_continuous_of_ne`,
  `Papers.arxiv_2304_06575.bijective_not_continuous_euclidean_of_ne`,
  `Papers.arxiv_2304_06575.bijective_not_continuous_l1_of_ne`:
  invariance of dimension for continuous bijections between finite-dimensional real normed
  spaces and topological manifolds via the Baire category theorem and Brouwer's invariance of
  dimension, specialized to `Fin n → ℝ`, `EuclideanSpace ℝ (Fin n)`, and `PiLp 1`.
* `Papers.arxiv_2304_06575.not_continuous_bijective_of_one_lt`:
  elementary connectedness proof that no bijection `(Fin n → ℝ) → (Fin 1 → ℝ)` is continuous
  when `1 < n`.
* `Papers.arxiv_2304_06575.pierce_crossing_gap`,
  `Papers.arxiv_2304_06575.pierce_crossing_not_continuous_of_continuous_arc`,
  `Papers.arxiv_2304_06575.pierce_rectangle_crossing_not_continuous`,
  `Papers.arxiv_2304_06575.not_continuous_injective_prod_real`:
  formalization of the crossing-curve separation argument illustrated in Figure 1
  (`Figures/discontinuous_proof.png`) and its rectangle-crossing link to
  `TauCeti.exists_eq_of_mem_Icc_prod_Icc`.
* `Papers.arxiv_2304_06575.exists_bijective_norm_le_two_mul`,
  `Papers.arxiv_2304_06575.exists_bijective_continuousAt_zero`,
  `Papers.arxiv_2304_06575.exists_bijective_continuousAt_zero_euclidean`,
  `Papers.arxiv_2304_06575.exists_bijective_continuousAt_zero_two_one`:
  dyadic-shell construction of bijections between positive-dimensional normed spaces (in
  particular `ℝ² → ℝ¹`) that are continuous at `0`, refuting the "nowhere continuous" claim in
  the Section 3 proof.
* `Papers.arxiv_2304_06575.finrank_le_of_continuousOn_of_injOn`,
  `Papers.arxiv_2304_06575.not_continuousOn_of_injOn_of_gt`,
  `Papers.arxiv_2304_06575.exists_bijective_continuousOn_ball_of_lt`:
  the sharp local dichotomy: for `n > m` no injection `ℝⁿ → ℝᵐ` is continuous on any nonempty
  open set, whereas for `0 < n < m` there exists a global bijection continuous on the unit ball.

## Source correspondence

* Section 3, lines 117–123 and Equation (2) (`template.tex:119–121`, `arXiv:2304.06575v1`):
  `metricContinuous_iff`, `not_continuous_iff`, `IsNowhereContinuous`, `nowhereContinuous_iff`.
* Section 3, Theorem 1 (lines 128–130, 148): `finrank_eq_of_continuous_bijective`,
  `manifold_dim_eq_of_continuous_bijective`, `bijective_not_continuous_of_ne`,
  `bijective_not_continuous_euclidean_of_ne`, `bijective_not_continuous_l1_of_ne`.
* Section 3, lines 133–148 and Figure 1 (`Figures/discontinuous_proof.png`):
  `not_continuous_bijective_of_one_lt`, `pierce_crossing_gap`,
  `pierce_crossing_not_continuous_of_continuous_arc`,
  `pierce_rectangle_crossing_not_continuous`, `not_continuous_injective_prod_real`.
* Section 3, line 142 (proof claim) and sharp local form:
  `exists_bijective_norm_le_two_mul`, `exists_bijective_continuousAt_zero`,
  `exists_bijective_continuousAt_zero_euclidean`, `exists_bijective_continuousAt_zero_two_one`,
  `not_forall_bijective_isNowhereContinuous`, `not_forall_bijective_isNowhereContinuous_two_one`,
  `finrank_le_of_continuousOn_of_injOn`, `not_continuousOn_of_injOn_of_gt`,
  `exists_bijective_continuousOn_ball_of_lt`.

## Formalization Notes

In `template.tex` (`arXiv:2304.06575v1`, Section 3, line 142),
the proof of Theorem 1 asserts that any bijection `f : ℝ² → ℝ¹` is "nowhere continuous"
("everywhere discontinuous"). The crossing-curve argument assumes `f` maps the first curve
`ab` continuously across the interval `[a', b']`, which holds under global continuity of `f`
(giving a contradiction), but fails for general discontinuous bijections. In fact, for every
`n, m ≥ 1` (including `n = 2, m = 1`) there exist bijections `ℝⁿ → ℝᵐ` satisfying
`‖f x - f 0‖ ≤ 2 * ‖x‖` and hence continuous at `0` (`exists_bijective_continuousAt_zero_two_one`).
The sharp local obstruction for `n > m` is that no bijection (or injection) is continuous on any
nonempty open set (`not_continuousOn_of_injOn_of_gt`), whereas for `0 < n < m` there even exists
a global bijection continuous on `Metric.ball 0 1` (`exists_bijective_continuousOn_ball_of_lt`).
-/

public section

open Cardinal Function Metric Module Set Topology

namespace Papers.arxiv_2304_06575

/-! ### 1. Metric continuity, discontinuity, and nowhere continuity -/

section MetricContinuity

/-- A map between topological spaces is **nowhere continuous** if it fails to be continuous at
every point of its domain. -/
@[expose] def IsNowhereContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ a : X, ¬ ContinuousAt f a

/-- Definitional unfolding of `IsNowhereContinuous`. -/
theorem isNowhereContinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : IsNowhereContinuous f = ∀ a : X, ¬ ContinuousAt f a :=
  rfl

/-- Logical characterization of `IsNowhereContinuous`. -/
@[simp, grind =]
theorem isNowhereContinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : IsNowhereContinuous f ↔ ∀ a : X, ¬ ContinuousAt f a :=
  Iff.rfl

/-- Metric $\varepsilon$–$\delta$ characterization of continuity on metric spaces. -/
theorem metricContinuous_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    Continuous f ↔
      ∀ a : X, ∀ ε > 0, ∃ δ > 0, ∀ b : X, dist b a < δ → dist (f b) (f a) < ε :=
  Metric.continuous_iff

/-- Metric characterization of discontinuity: failure of the $\varepsilon$–$\delta$ continuity
condition at some point `a`. -/
theorem not_continuous_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    ¬ Continuous f ↔
      ∃ a : X, ∃ ε > 0, ∀ δ > 0, ∃ b : X, dist b a < δ ∧ ε ≤ dist (f b) (f a) := by
  rw [metricContinuous_iff]
  push Not
  rfl

/-- Metric characterization of nowhere continuity: failure of continuity at every point `a`. -/
theorem nowhereContinuous_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsNowhereContinuous f ↔
      ∀ a : X, ∃ ε > 0, ∀ δ > 0, ∃ b : X, dist b a < δ ∧ ε ≤ dist (f b) (f a) := by
  simp only [isNowhereContinuous_iff, Metric.continuousAt_iff]
  push Not
  rfl

/-- A nowhere continuous map on a nonempty topological space is discontinuous. -/
theorem isNowhereContinuous_not_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {f : X → Y} (hf : IsNowhereContinuous f) : ¬ Continuous f := by
  intro hcont
  obtain ⟨a⟩ := ‹Nonempty X›
  exact hf a hcont.continuousAt

end MetricContinuity

/-! ### 2. Invariance of dimension for continuous bijections -/

section DimensionalInvariance

/-- Baire-category homeomorphism extraction: a continuous bijection from a $\sigma$-compact space
to a nonempty Hausdorff Baire space restricts to a homeomorphism between nonempty open sets. -/
private theorem exists_open_homeomorph_of_continuous_bijective {X Y : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [BaireSpace Y] [Nonempty Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_bij : Bijective f) :
    ∃ (V : Set X) (W : Set Y), IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧
      ∃ e : ↥V ≃ₜ ↥W, ∀ x : ↥V, (e x : Y) = f x := by
  let C : ℕ → Set X := compactCovering X
  let K : ℕ → Set Y := fun k ↦ f '' C k
  have hK_compact : ∀ k, IsCompact (K k) := fun k ↦
    (isCompact_compactCovering X k).image hf_cont
  have hK_closed : ∀ k, IsClosed (K k) := fun k ↦ (hK_compact k).isClosed
  have hK_cover : ⋃ k : ℕ, K k = Set.univ := by
    rw [eq_univ_iff_forall]
    intro y
    obtain ⟨x, rfl⟩ := hf_bij.surjective y
    obtain ⟨k, hx⟩ := exists_mem_compactCovering x
    exact mem_iUnion.mpr ⟨k, mem_image_of_mem f hx⟩
  obtain ⟨k, ⟨y₀, hy₀⟩⟩ := nonempty_interior_of_iUnion_of_closed hK_closed hK_cover
  let W : Set Y := interior (K k)
  let V : Set X := f ⁻¹' W
  have hW_open : IsOpen W := isOpen_interior
  have hV_open : IsOpen V := hW_open.preimage hf_cont
  obtain ⟨x₀, hx₀⟩ := hf_bij.surjective y₀
  have hV_ne : V.Nonempty := ⟨x₀, by simpa [V, hx₀] using hy₀⟩
  have hCK_compact : CompactSpace ↥(C k) :=
    isCompact_iff_compactSpace.mp (isCompact_compactCovering X k)
  let equiv₀ : ↥(C k) ≃ ↥(K k) := Equiv.Set.imageOfInjOn f (C k) hf_bij.injective.injOn
  have hequiv₀_cont : Continuous equiv₀ := by
    refine Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) _
  let e₀ : ↥(C k) ≃ₜ ↥(K k) := Continuous.homeoOfEquivCompactToT2 hequiv₀_cont
  let eVW : ↥V ≃ₜ ↥W :=
    { toFun := fun x ↦ ⟨f x, x.2⟩
      invFun := fun y ↦ ⟨(e₀.symm ⟨y.1, interior_subset y.2⟩).1, by
        have hy_eq : e₀ (e₀.symm ⟨y.1, interior_subset y.2⟩) = ⟨y.1, interior_subset y.2⟩ :=
          e₀.apply_symm_apply _
        have hfy : f (e₀.symm ⟨y.1, interior_subset y.2⟩).1 = y.1 := congrArg Subtype.val hy_eq
        change f _ ∈ W
        rw [hfy]
        exact y.2⟩
      left_inv := fun x ↦ by
        ext
        apply hf_bij.injective
        have hy_eq : e₀ (e₀.symm ⟨f x, interior_subset x.2⟩) = ⟨f x, interior_subset x.2⟩ :=
          e₀.apply_symm_apply _
        exact congrArg Subtype.val hy_eq
      right_inv := fun y ↦ by
        ext
        change (e₀ (e₀.symm ⟨y.1, interior_subset y.2⟩)).1 = y.1
        exact congrArg Subtype.val (e₀.apply_symm_apply _)
      continuous_toFun := Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (e₀.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) }
  exact ⟨V, W, hV_open, hW_open, hV_ne, eVW, fun _ ↦ rfl⟩

/-- **Invariance of dimension for continuous bijections between finite-dimensional real normed
spaces**: any continuous bijection between finite-dimensional real normed spaces forces them to
have equal real dimension. -/
theorem finrank_eq_of_continuous_bijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf_cont : Continuous f) (hf_bij : Bijective f) :
    finrank ℝ E = finrank ℝ F := by
  obtain ⟨V, W, hV_open, hW_open, hV_ne, eVW, _⟩ :=
    exists_open_homeomorph_of_continuous_bijective hf_cont hf_bij
  have hV_nonempty : Nonempty ↥V := hV_ne.to_subtype
  have hgE : IsOpenEmbedding (Subtype.val : ↥V → E) := hV_open.isOpenEmbedding_subtypeVal
  have hgF : IsOpenEmbedding ((Subtype.val : ↥W → F) ∘ eVW) :=
    hW_open.isOpenEmbedding_subtypeVal.comp eVW.isOpenEmbedding
  exact Topology.IsOpenEmbedding.finrank_eq hgE hgF

/-- **Invariance of dimension for continuous bijections between topological manifolds**: any
continuous bijection from a nonempty $\sigma$-compact manifold charted on `ℝⁿ` to a Hausdorff
locally compact manifold charted on `ℝᵐ` forces `n = m`. -/
theorem manifold_dim_eq_of_continuous_bijective {n m : ℕ} {M N : Type*}
    [TopologicalSpace M] [SigmaCompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [Nonempty M]
    [TopologicalSpace N] [T2Space N] [LocallyCompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    {f : M → N} (hf_cont : Continuous f) (hf_bij : Bijective f) :
    n = m := by
  have hN_ne : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  obtain ⟨V, W, hV_open, hW_open, hV_ne, eVW, heVW⟩ :=
    exists_open_homeomorph_of_continuous_bijective hf_cont hf_bij
  obtain ⟨x₀, hx₀⟩ := hV_ne
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  let ψ := chartAt (EuclideanSpace ℝ (Fin m)) (f x₀)
  let U : Set M := V ∩ φ.source ∩ f ⁻¹' ψ.source
  have hU_open : IsOpen U :=
    (hV_open.inter φ.open_source).inter (ψ.open_source.preimage hf_cont)
  have hx₀U : x₀ ∈ U :=
    ⟨⟨hx₀, mem_chart_source (EuclideanSpace ℝ (Fin n)) x₀⟩,
      mem_chart_source (EuclideanSpace ℝ (Fin m)) (f x₀)⟩
  have hU_ne : Nonempty ↥U := ⟨⟨x₀, hx₀U⟩⟩
  have hUV : U ⊆ V := fun _ hx ↦ hx.1.1
  have hUφ : U ⊆ φ.source := fun _ hx ↦ hx.1.2
  have hUψ : U ⊆ f ⁻¹' ψ.source := fun _ hx ↦ hx.2
  let gE : ↥U → EuclideanSpace ℝ (Fin n) := fun x ↦ φ x
  let gF : ↥U → EuclideanSpace ℝ (Fin m) := fun x ↦ ψ (f x)
  have hgE_open : IsOpenEmbedding gE := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (φ.continuousOn.comp_continuous continuous_subtype_val fun x ↦ hUφ x.2)
      (fun x y hxy ↦ Subtype.ext (φ.injOn (hUφ x.2) (hUφ y.2) hxy)) ?_
    intro s hs
    have hsM : IsOpen ((Subtype.val : ↥U → M) '' s) :=
      hU_open.isOpenEmbedding_subtypeVal.isOpenMap s hs
    have hs_sub : (Subtype.val : ↥U → M) '' s ⊆ φ.source := by
      rintro _ ⟨x, _, rfl⟩
      exact hUφ x.2
    simpa [gE, image_image] using φ.isOpen_image_of_subset_source hsM hs_sub
  have hgF_open : IsOpenEmbedding gF := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (ψ.continuousOn.comp_continuous (hf_cont.comp continuous_subtype_val) fun x ↦ hUψ x.2)
      (fun x y hxy ↦ Subtype.ext (hf_bij.injective (ψ.injOn (hUψ x.2) (hUψ y.2) hxy))) ?_
    intro s hs
    let ι : ↥U → ↥V := Set.inclusion hUV
    have hι_open : IsOpen ((Subtype.val : ↥V → M) ⁻¹' ((Subtype.val : ↥U → M) '' s)) :=
      ((hU_open.isOpenEmbedding_subtypeVal.isOpenMap s hs)).preimage continuous_subtype_val
    have hι_eq : ι '' s = (Subtype.val : ↥V → M) ⁻¹' ((Subtype.val : ↥U → M) '' s) := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, huv⟩
        exact ⟨u, hu, Subtype.ext huv⟩
    have hsV : IsOpen (ι '' s) := hι_eq ▸ hι_open
    have hsW : IsOpen ((Subtype.val : ↥W → N) '' (eVW '' (ι '' s))) :=
      hW_open.isOpenEmbedding_subtypeVal.isOpenMap _ (eVW.isOpenMap _ hsV)
    have himg_eq :
        (Subtype.val : ↥W → N) '' (eVW '' (ι '' s)) = f '' ((Subtype.val : ↥U → M) '' s) := by
      ext y
      constructor
      · rintro ⟨w, ⟨v, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u.1, ⟨u, hu, rfl⟩, (heVW (ι u)).symm⟩
      · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨eVW (ι u), ⟨ι u, ⟨u, hu, rfl⟩, rfl⟩, heVW (ι u)⟩
    have hT_open : IsOpen (f '' ((Subtype.val : ↥U → M) '' s)) := himg_eq ▸ hsW
    have hT_sub : f '' ((Subtype.val : ↥U → M) '' s) ⊆ ψ.source := by
      rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
      exact hUψ u.2
    simpa [gF, image_image] using ψ.isOpen_image_of_subset_source hT_open hT_sub
  have hfin := Topology.IsOpenEmbedding.finrank_eq hgE_open hgF_open
  simpa [finrank_euclideanSpace_fin] using hfin

/-- No bijection `(Fin n → ℝ) → (Fin m → ℝ)` with `n ≠ m` is continuous. -/
theorem bijective_not_continuous_of_ne {n m : ℕ} (hnm : n ≠ m)
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (hf : Bijective f) : ¬ Continuous f := by
  intro hcont
  have h := finrank_eq_of_continuous_bijective hcont hf
  simp only [finrank_fin_fun] at h
  exact hnm h

/-- No bijection `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` with `n ≠ m` is
continuous. -/
theorem bijective_not_continuous_euclidean_of_ne {n m : ℕ} (hnm : n ≠ m)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hf : Bijective f) :
    ¬ Continuous f := by
  intro hcont
  have h := finrank_eq_of_continuous_bijective hcont hf
  simp only [finrank_euclideanSpace_fin] at h
  exact hnm h

/-- No bijection between `ℓ¹` spaces `PiLp 1 (fun _ : Fin n ↦ ℝ) → PiLp 1 (fun _ : Fin m ↦ ℝ)`
with `n ≠ m` is continuous. -/
theorem bijective_not_continuous_l1_of_ne {n m : ℕ} (hnm : n ≠ m)
    (f : PiLp 1 (fun _ : Fin n ↦ ℝ) → PiLp 1 (fun _ : Fin m ↦ ℝ)) (hf : Bijective f) :
    ¬ Continuous f := by
  intro hcont
  have h := finrank_eq_of_continuous_bijective hcont hf
  have hn : finrank ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) = n := by
    convert (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).finrank_eq
    simp
  have hm : finrank ℝ (PiLp 1 (fun _ : Fin m ↦ ℝ)) = m := by
    convert (WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).finrank_eq
    simp
  rw [hn, hm] at h
  exact hnm h

end DimensionalInvariance

/-! ### 3. Elementary connectedness and crossing-curve arguments -/

section CrossingCurves

/-- Elementary connectedness proof for `1 < n`: `(Fin n → ℝ) \ {0}` is path-connected, whereas
`(Fin 1 → ℝ) \ {f 0}` is disconnected, so no bijection `(Fin n → ℝ) → (Fin 1 → ℝ)` can be
continuous. -/
theorem not_continuous_bijective_of_one_lt {n : ℕ} (hn : 1 < n)
    (f : (Fin n → ℝ) → (Fin 1 → ℝ)) (hf_bij : Bijective f) : ¬ Continuous f := by
  intro hf_cont
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast hn
  have hconn : IsConnected (f '' {(0 : Fin n → ℝ)}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).image f hf_cont.continuousOn
  have himg : f '' {(0 : Fin n → ℝ)}ᶜ = {f 0}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hfx
      exact hx (hf_bij.injective hfx)
    · intro hy
      obtain ⟨x, rfl⟩ := hf_bij.surjective y
      exact ⟨x, fun hx ↦ hy (congrArg f hx), rfl⟩
  rw [himg] at hconn
  let U₁ : Set (Fin 1 → ℝ) := {y | y 0 < f 0 0}
  let U₂ : Set (Fin 1 → ℝ) := {y | f 0 0 < y 0}
  have hU₁_open : IsOpen U₁ := isOpen_lt (continuous_apply 0) continuous_const
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (continuous_apply 0)
  have hcov : ({f 0}ᶜ : Set (Fin 1 → ℝ)) ⊆ U₁ ∪ U₂ := by
    intro y hy
    have hy0 : y 0 ≠ f 0 0 := fun h ↦ hy (funext fun i ↦ by fin_cases i; exact h)
    exact lt_or_gt_of_ne hy0
  have hne₁ : ({f 0}ᶜ ∩ U₁).Nonempty := by
    refine ⟨fun _ ↦ f 0 0 - 1, ?_, ?_⟩
    · intro h
      have h0 : f 0 0 - 1 = f 0 0 := congrFun h 0
      linarith
    · simp [U₁]
  have hne₂ : ({f 0}ᶜ ∩ U₂).Nonempty := by
    refine ⟨fun _ ↦ f 0 0 + 1, ?_, ?_⟩
    · intro h
      have h0 : f 0 0 + 1 = f 0 0 := congrFun h 0
      linarith
    · simp [U₂]
  obtain ⟨y, _, hy₁, hy₂⟩ := hconn.isPreconnected U₁ U₂ hU₁_open hU₂_open hcov hne₁ hne₂
  change y 0 < f 0 0 at hy₁
  change f 0 0 < y 0 at hy₂
  exact lt_asymm hy₁ hy₂

/-- **Pierce's crossing-curve separation gap**: if `f : ℝ × ℝ → ℝ` is injective, the image of the
first arc `γ₁` covers `[f (γ₁ 0), f (γ₁ 1)]`, and the crossing arc `γ₂` meets `range γ₁` only at
`s₀` with `f (γ₂ s₀) ∈ (f (γ₁ 0), f (γ₁ 1))`, then every `s ≠ s₀` maps outside
`[f (γ₁ 0), f (γ₁ 1)]` and is separated from `f (γ₂ s₀)` by a uniform positive gap `δ > 0`. -/
theorem pierce_crossing_gap {γ₁ γ₂ : unitInterval → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hf_inj : Injective f) {s₀ : unitInterval}
    (h_cov : Icc (f (γ₁ 0)) (f (γ₁ 1)) ⊆ f '' range γ₁)
    (h_mem : f (γ₂ s₀) ∈ Ioo (f (γ₁ 0)) (f (γ₁ 1)))
    (h_uniq : ∀ s : unitInterval, γ₂ s ∈ range γ₁ → s = s₀) :
    ∃ δ > 0, ∀ s : unitInterval, s ≠ s₀ →
      f (γ₂ s) ∉ Icc (f (γ₁ 0)) (f (γ₁ 1)) ∧ δ ≤ dist (f (γ₂ s)) (f (γ₂ s₀)) := by
  refine ⟨min (f (γ₂ s₀) - f (γ₁ 0)) (f (γ₁ 1) - f (γ₂ s₀)), ?_, fun s hs ↦ ?_⟩
  · exact lt_min (sub_pos.mpr h_mem.1) (sub_pos.mpr h_mem.2)
  · have h_not_range : γ₂ s ∉ range γ₁ := fun hmem ↦ hs (h_uniq s hmem)
    have h_not_img : f (γ₂ s) ∉ f '' range γ₁ := by
      rintro ⟨p, hp, hfp⟩
      exact h_not_range (hf_inj hfp ▸ hp)
    have h_not_Icc : f (γ₂ s) ∉ Icc (f (γ₁ 0)) (f (γ₁ 1)) :=
      fun hIcc ↦ h_not_img (h_cov hIcc)
    refine ⟨h_not_Icc, ?_⟩
    rw [Real.dist_eq]
    rcases not_and_or.mp h_not_Icc with hlt | hgt
    · have hlt' : f (γ₂ s) < f (γ₁ 0) := lt_of_not_ge hlt
      calc
        min (f (γ₂ s₀) - f (γ₁ 0)) (f (γ₁ 1) - f (γ₂ s₀)) ≤ f (γ₂ s₀) - f (γ₁ 0) :=
          min_le_left _ _
        _ ≤ |f (γ₂ s) - f (γ₂ s₀)| := by
          rw [abs_of_neg (by linarith [h_mem.1])]
          linarith
    · have hgt' : f (γ₁ 1) < f (γ₂ s) := lt_of_not_ge hgt
      calc
        min (f (γ₂ s₀) - f (γ₁ 0)) (f (γ₁ 1) - f (γ₂ s₀)) ≤ f (γ₁ 1) - f (γ₂ s₀) :=
          min_le_right _ _
        _ ≤ |f (γ₂ s) - f (γ₂ s₀)| := by
          rw [abs_of_pos (by linarith [h_mem.2])]
          linarith

/-- Oriented helper for `pierce_crossing_not_continuous_of_continuous_arc` in the case
`f (γ₁ 0) < f (γ₁ 1)`. -/
private theorem pierce_crossing_gap_of_lt {γ₁ γ₂ : unitInterval → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hf_inj : Injective f) (hγ₁_inj : Injective γ₁) (hγ₁_cont : Continuous (f ∘ γ₁))
    {s₀ t₀ : unitInterval} (h_cross : γ₁ t₀ = γ₂ s₀) (ht₀_zero : t₀ ≠ 0) (ht₀_one : t₀ ≠ 1)
    (h_uniq : ∀ s : unitInterval, γ₂ s ∈ range γ₁ → s = s₀) (h01 : f (γ₁ 0) < f (γ₁ 1)) :
    ∃ δ > 0, ∀ s : unitInterval, s ≠ s₀ → δ ≤ dist (f (γ₂ s)) (f (γ₂ s₀)) := by
  have hg_inj : Injective (f ∘ γ₁) := hf_inj.comp hγ₁_inj
  have h_cov : Icc (f (γ₁ 0)) (f (γ₁ 1)) ⊆ f '' range γ₁ := by
    have hivt := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1) hγ₁_cont.continuousOn
    rw [unitInterval.univ_eq_Icc.symm, image_univ] at hivt
    intro y hy
    obtain ⟨t, ht⟩ := hivt hy
    exact ⟨γ₁ t, mem_range_self t, ht⟩
  have ht₀_pos : (0 : unitInterval) < t₀ := lt_of_le_of_ne t₀.2.1 ht₀_zero.symm
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne (unitInterval.le_one t₀) ht₀_one
  have h_gt0 : f (γ₁ 0) < f (γ₁ t₀) := by
    by_contra! hle
    have hlt : f (γ₁ t₀) < f (γ₁ 0) := lt_of_le_of_ne hle (hg_inj.ne ht₀_zero)
    have hivt := intermediate_value_Icc ht₀_lt.le hγ₁_cont.continuousOn
    obtain ⟨t, ht, hft⟩ := hivt ⟨hlt.le, h01.le⟩
    have hteq : t = 0 := hg_inj hft
    exact ht₀_pos.not_ge (hteq ▸ ht.1)
  have h_lt1 : f (γ₁ t₀) < f (γ₁ 1) := by
    by_contra! hle
    have hlt : f (γ₁ 1) < f (γ₁ t₀) := lt_of_le_of_ne hle (hg_inj.ne ht₀_one).symm
    have hivt := intermediate_value_Icc ht₀_pos.le hγ₁_cont.continuousOn
    obtain ⟨t, ht, hft⟩ := hivt ⟨h01.le, hlt.le⟩
    have hteq : t = 1 := hg_inj hft
    exact ht₀_lt.not_ge (hteq ▸ ht.2)
  have h_mem : f (γ₂ s₀) ∈ Ioo (f (γ₁ 0)) (f (γ₁ 1)) := by
    rw [← h_cross]
    exact ⟨h_gt0, h_lt1⟩
  obtain ⟨δ, hδ, hgap⟩ := pierce_crossing_gap hf_inj h_cov h_mem h_uniq
  exact ⟨δ, hδ, fun s hs ↦ (hgap s hs).2⟩

/-- **Crossing-curve discontinuity obstruction**: if `f : ℝ × ℝ → ℝ` is injective, `γ₁` is an
injective arc along which `f ∘ γ₁` is continuous, and a continuous arc `γ₂` meets `range γ₁`
uniquely at `γ₁ t₀ = γ₂ s₀` (`t₀ ≠ 0, 1`), then `f ∘ γ₂` has a uniform jump `δ > 0` at `s₀` and
`f` cannot be continuous. -/
theorem pierce_crossing_not_continuous_of_continuous_arc
    {γ₁ γ₂ : unitInterval → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hf_inj : Injective f) (hγ₁_inj : Injective γ₁) (hγ₁_cont : Continuous (f ∘ γ₁))
    (hγ₂_cont : Continuous γ₂) {s₀ t₀ : unitInterval} (h_cross : γ₁ t₀ = γ₂ s₀)
    (ht₀_zero : t₀ ≠ 0) (ht₀_one : t₀ ≠ 1)
    (h_uniq : ∀ s : unitInterval, γ₂ s ∈ range γ₁ → s = s₀) :
    (∃ δ > 0, ∀ s : unitInterval, s ≠ s₀ → δ ≤ dist (f (γ₂ s)) (f (γ₂ s₀))) ∧
      ¬ Continuous f := by
  have hgap : ∃ δ > 0, ∀ s : unitInterval, s ≠ s₀ → δ ≤ dist (f (γ₂ s)) (f (γ₂ s₀)) := by
    have hne : f (γ₁ 0) ≠ f (γ₁ 1) := (hf_inj.comp hγ₁_inj).ne zero_ne_one
    rcases lt_or_gt_of_ne hne with h01 | h10
    · exact pierce_crossing_gap_of_lt hf_inj hγ₁_inj hγ₁_cont h_cross ht₀_zero ht₀_one h_uniq h01
    · let γ₁' : unitInterval → ℝ × ℝ := γ₁ ∘ unitInterval.symm
      have hγ₁'_inj : Injective γ₁' := hγ₁_inj.comp unitInterval.symm_bijective.injective
      have hγ₁'_cont : Continuous (f ∘ γ₁') := hγ₁_cont.comp unitInterval.continuous_symm
      have hcross' : γ₁' (unitInterval.symm t₀) = γ₂ s₀ := by
        simpa [γ₁'] using h_cross
      have ht₀'_zero : unitInterval.symm t₀ ≠ 0 := fun h ↦ ht₀_one <| by
        simpa using congrArg unitInterval.symm h
      have ht₀'_one : unitInterval.symm t₀ ≠ 1 := fun h ↦ ht₀_zero <| by
        simpa using congrArg unitInterval.symm h
      have h_uniq' : ∀ s : unitInterval, γ₂ s ∈ range γ₁' → s = s₀ := by
        intro s hs
        rw [unitInterval.symm_bijective.surjective.range_comp γ₁] at hs
        exact h_uniq s hs
      have h01' : f (γ₁' 0) < f (γ₁' 1) := by
        simpa [γ₁'] using h10
      exact pierce_crossing_gap_of_lt hf_inj hγ₁'_inj hγ₁'_cont hcross' ht₀'_zero ht₀'_one
        h_uniq' h01'
  refine ⟨hgap, fun hf_cont ↦ ?_⟩
  obtain ⟨δ, hδ, hsep⟩ := hgap
  have hcont_at : ContinuousAt (f ∘ γ₂) s₀ := hf_cont.continuousAt.comp hγ₂_cont.continuousAt
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont_at δ hδ
  let r : ℝ := min η 1 / 2
  have hr_pos : 0 < r := half_pos (lt_min hη zero_lt_one)
  have hr_lt_η : r < η := (half_lt_self (lt_min hη zero_lt_one)).trans_le (min_le_left _ _)
  have hr_le_half : r ≤ 1 / 2 := by
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  by_cases hs₀ : (s₀ : ℝ) ≤ 1 / 2
  · let s : unitInterval := ⟨(s₀ : ℝ) + r, by linarith [s₀.2.1], by linarith⟩
    have hs_ne : s ≠ s₀ := fun h ↦ hr_pos.ne' (by linarith [congrArg Subtype.val h])
    have hs_dist : dist s s₀ < η := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [s, abs_of_pos hr_pos] using hr_lt_η
    exact (hsep s hs_ne).not_gt (hη_ball hs_dist)
  · have hs₀_gt : 1 / 2 < (s₀ : ℝ) := lt_of_not_ge hs₀
    let s : unitInterval := ⟨(s₀ : ℝ) - r, by linarith, by linarith [s₀.2.2]⟩
    have hs_ne : s ≠ s₀ := fun h ↦ hr_pos.ne' (by linarith [congrArg Subtype.val h])
    have hs_dist : dist s s₀ < η := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [s, abs_of_neg (neg_lt_zero.mpr hr_pos)] using hr_lt_η
    exact (hsep s hs_ne).not_gt (hη_ball hs_dist)

/-- **Rectangle-crossing form of the Pierce obstruction**: for any two continuous curves
`γ₁, γ₂ : unitInterval → ℝ × ℝ` joining opposite sides of a rectangle `[a, b] × [c, d]` with
`γ₁` injective, `γ₂` remaining in `(a, b)` horizontally, and `γ₂` intersecting `range γ₁` at a
unique parameter `s₀`, Maehara's rectangle crossing theorem
(`TauCeti.exists_eq_of_mem_Icc_prod_Icc`) supplies an interior crossing point, so no injective
map `f : ℝ × ℝ → ℝ` can be continuous. -/
theorem pierce_rectangle_crossing_not_continuous {a b c d : ℝ} {γ₁ γ₂ : unitInterval → ℝ × ℝ}
    {f : ℝ × ℝ → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hγ₁_inj : Injective γ₁)
    (hγ₁s : ∀ s, γ₁ s ∈ Icc a b ×ˢ Icc c d) (hγ₂t : ∀ t, γ₂ t ∈ Icc a b ×ˢ Icc c d)
    (hγ₁₀ : (γ₁ 0).1 = a) (hγ₁₁ : (γ₁ 1).1 = b) (hγ₂₀ : (γ₂ 0).2 = c) (hγ₂₁ : (γ₂ 1).2 = d)
    (hγ₂_int : ∀ t, a < (γ₂ t).1 ∧ (γ₂ t).1 < b)
    (h_uniq : ∀ s₁ s₂ : unitInterval, γ₂ s₁ ∈ range γ₁ → γ₂ s₂ ∈ range γ₁ → s₁ = s₂)
    (hf_inj : Injective f) :
    (∃ s₀ t₀ : unitInterval, γ₁ t₀ = γ₂ s₀ ∧ t₀ ≠ 0 ∧ t₀ ≠ 1) ∧ ¬ Continuous f := by
  obtain ⟨t₀, s₀, hcross⟩ :=
    TauCeti.exists_eq_of_mem_Icc_prod_Icc hγ₁ hγ₂ hγ₁s hγ₂t hγ₁₀ hγ₁₁ hγ₂₀ hγ₂₁
  have hγ₂_s₀ : γ₂ s₀ ∈ range γ₁ := ⟨t₀, hcross⟩
  have ht₀_zero : t₀ ≠ 0 := by
    intro h0
    have h1 := (hγ₂_int s₀).1
    rw [← hcross, h0, hγ₁₀] at h1
    exact lt_irrefl _ h1
  have ht₀_one : t₀ ≠ 1 := by
    intro h1
    have h2 := (hγ₂_int s₀).2
    rw [← hcross, h1, hγ₁₁] at h2
    exact lt_irrefl _ h2
  refine ⟨⟨s₀, t₀, hcross, ht₀_zero, ht₀_one⟩, fun hf_cont ↦ ?_⟩
  exact (pierce_crossing_not_continuous_of_continuous_arc hf_inj hγ₁_inj (hf_cont.comp hγ₁) hγ₂
    hcross ht₀_zero ht₀_one (fun s hs ↦ h_uniq s s₀ hs hγ₂_s₀)).2 hf_cont

/-- Elementary crossing-curve proof that no injective map `ℝ × ℝ → ℝ` is continuous. -/
theorem not_continuous_injective_prod_real {f : ℝ × ℝ → ℝ} (hf_inj : Injective f) :
    ¬ Continuous f := by
  let γ₁ : unitInterval → ℝ × ℝ := fun t ↦ ((t : ℝ), 1 / 2)
  let γ₂ : unitInterval → ℝ × ℝ := fun s ↦ (1 / 2, (s : ℝ))
  have hγ₁_cont : Continuous γ₁ := continuous_subtype_val.prodMk continuous_const
  have hγ₂_cont : Continuous γ₂ := continuous_const.prodMk continuous_subtype_val
  have hγ₁_inj : Injective γ₁ := fun t₁ t₂ h ↦ Subtype.ext (congrArg Prod.fst h)
  have hγ₁s : ∀ t, γ₁ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun t ↦
    ⟨t.2, by norm_num, by norm_num⟩
  have hγ₂t : ∀ s, γ₂ s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun s ↦
    ⟨⟨by norm_num, by norm_num⟩, s.2⟩
  have hγ₂_int : ∀ s, (0 : ℝ) < (γ₂ s).1 ∧ (γ₂ s).1 < 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h_uniq : ∀ s₁ s₂ : unitInterval, γ₂ s₁ ∈ range γ₁ → γ₂ s₂ ∈ range γ₁ → s₁ = s₂ := by
    rintro s₁ s₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have hs₁ : (s₁ : ℝ) = 1 / 2 := (congrArg Prod.snd ht₁).symm
    have hs₂ : (s₂ : ℝ) = 1 / 2 := (congrArg Prod.snd ht₂).symm
    exact Subtype.ext (hs₁.trans hs₂.symm)
  exact (pierce_rectangle_crossing_not_continuous hγ₁_cont hγ₂_cont hγ₁_inj hγ₁s hγ₂t rfl rfl
    rfl rfl hγ₂_int h_uniq hf_inj).2

end CrossingCurves

/-! ### 4. Counterexample to nowhere continuity and sharp local dichotomy -/

section CounterexampleAndSharpness

/-- Dyadic shell of radius `(2 ^ (-(k + 1)), 2 ^ (-k)]` in a normed space `E`. -/
private def dyadicShell (E : Type*) [NormedAddCommGroup E] (k : ℤ) : Set E :=
  {x : E | (2 : ℝ) ^ (-(k + 1)) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (-k)}

/-- Every nonzero vector `x` lies in the dyadic shell indexed by `-⌈Real.logb 2 ‖x‖⌉`, and no
other dyadic shell. -/
private lemma dyadicShell_index_unique {E : Type*} [NormedAddCommGroup E] {x : E} (hx : x ≠ 0) :
    let k := -⌈Real.logb 2 ‖x‖⌉
    x ∈ dyadicShell E k ∧ ∀ j : ℤ, x ∈ dyadicShell E j → j = k := by
  intro k
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlog_gt : (((-(k + 1) : ℤ) : ℝ)) < Real.logb 2 ‖x‖ := by
    have h1 : (⌈Real.logb 2 ‖x‖⌉ : ℝ) - 1 < Real.logb 2 ‖x‖ :=
      sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
    have h2 : ((-(k + 1) : ℤ) : ℝ) = (⌈Real.logb 2 ‖x‖⌉ : ℝ) - 1 := by
      simp [k]
      ring
    linarith
  have hlog_le : Real.logb 2 ‖x‖ ≤ (((-k : ℤ) : ℝ)) := by
    simpa [k] using Int.le_ceil (Real.logb 2 ‖x‖)
  have htwo_gt : (1 : ℝ) < 2 := by norm_num
  have htwo_ne : (2 : ℝ) ≠ 1 := by norm_num
  have htwo_pos : (0 : ℝ) < 2 := by norm_num
  have hx_mem : x ∈ dyadicShell E k := by
    constructor
    · have := (Real.rpow_lt_rpow_left_iff htwo_gt).mpr hlog_gt
      rwa [Real.rpow_intCast, Real.rpow_logb htwo_pos htwo_ne hnx] at this
    · have := (Real.rpow_le_rpow_left_iff htwo_gt).mpr hlog_le
      rwa [Real.rpow_intCast, Real.rpow_logb htwo_pos htwo_ne hnx] at this
  refine ⟨hx_mem, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have hle : -k ≤ -(j + 1) := by omega
    have hpow : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(j + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    linarith [hx_mem.2, hj.1]
  · have hle : -j ≤ -(k + 1) := by omega
    have hpow : (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-(k + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    linarith [hj.2, hx_mem.1]

/-- Each dyadic shell in a nontrivial second-countable real normed space has cardinality `𝔠`. -/
private lemma mk_dyadicShell_eq_continuum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [Nontrivial E] (k : ℤ) :
    #(dyadicShell E k) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · exact (mk_set_le (dyadicShell E k)).trans
      (TauCeti.mk_le_continuum_of_secondCountableTopology E)
  · obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let e : E := ‖u‖⁻¹ • u
    have he_norm : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by simp [he_norm])
    let φ : Ioo (0 : ℝ) 1 → dyadicShell E k := fun t ↦
      ⟨((2 : ℝ) ^ (-(k + 1)) * (1 + t.1)) • e, by
        have hp : 0 < (2 : ℝ) ^ (-(k + 1)) := by positivity
        have ht1 : 1 < 1 + t.1 := by linarith [t.2.1]
        have ht2 : 1 + t.1 < 2 := by linarith [t.2.2]
        have hpos_c : 0 < (2 : ℝ) ^ (-(k + 1)) * (1 + t.1) := by positivity
        have hnorm : ‖((2 : ℝ) ^ (-(k + 1)) * (1 + t.1)) • e‖ =
            (2 : ℝ) ^ (-(k + 1)) * (1 + t.1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos_c, he_norm, mul_one]
        rw [dyadicShell, mem_ofPred_eq, hnorm]
        refine ⟨?_, ?_⟩
        · nlinarith
        · have h2k : (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (-(k + 1)) * 2 := by
            have hidx : -k = -(k + 1) + 1 := by ring
            rw [hidx, zpow_add₀ (by norm_num), zpow_one]
          rw [h2k]
          exact mul_le_mul_of_nonneg_left ht2.le hp.le⟩
    have hφ_inj : Injective φ := by
      intro t₁ t₂ h
      have hvec : ((2 : ℝ) ^ (-(k + 1)) * (1 + t₁.1)) • e =
          ((2 : ℝ) ^ (-(k + 1)) * (1 + t₂.1)) • e := congrArg Subtype.val h
      have hscal := smul_left_injective ℝ he_ne hvec
      have hp : (2 : ℝ) ^ (-(k + 1)) ≠ 0 := by positivity
      have hsum : 1 + t₁.1 = 1 + t₂.1 := mul_left_cancel₀ hp hscal
      exact Subtype.ext (add_left_cancel hsum)
    have hle := Cardinal.lift_mk_le'.mpr ⟨⟨φ, hφ_inj⟩⟩
    rw [Cardinal.mk_Ioo_real zero_lt_one, Cardinal.lift_continuum, Cardinal.lift_uzero] at hle
    exact hle

/-- **Dyadic-shell counterexample to nowhere continuity**: between any two nontrivial
second-countable real normed spaces `E` and `F`, there exists a bijection `f : E → F` satisfying
`‖f x - f 0‖ ≤ 2 * ‖x‖` for all `x` (and hence continuous at `0`). -/
theorem exists_bijective_norm_le_two_mul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [Nontrivial F] :
    ∃ f : E → F, Bijective f ∧ (∀ x : E, ‖f x - f 0‖ ≤ 2 * ‖x‖) ∧ ContinuousAt f 0 := by
  classical
  let g : ∀ k : ℤ, dyadicShell E k ≃ dyadicShell F k := fun k ↦
    (Cardinal.lift_mk_eq'.mp (by
      rw [mk_dyadicShell_eq_continuum k, mk_dyadicShell_eq_continuum k,
        Cardinal.lift_continuum, Cardinal.lift_continuum])).some
  let idxE : E → ℤ := fun x ↦ -⌈Real.logb 2 ‖x‖⌉
  let idxF : F → ℤ := fun y ↦ -⌈Real.logb 2 ‖y‖⌉
  let f : E → F := fun x ↦
    if hx : x = 0 then 0 else (g (idxE x) ⟨x, (dyadicShell_index_unique hx).1⟩).1
  let fInv : F → E := fun y ↦
    if hy : y = 0 then 0 else ((g (idxF y)).symm ⟨y, (dyadicShell_index_unique hy).1⟩).1
  have hf_zero : f 0 = 0 := dite_eq_left rfl
  have hf_at : ∀ {x : E} (hx : x ≠ 0),
      f x = (g (idxE x) ⟨x, (dyadicShell_index_unique hx).1⟩).1 := fun hx ↦
    dite_eq_right hx
  have hfInv_at : ∀ {y : F} (hy : y ≠ 0),
      fInv y = ((g (idxF y)).symm ⟨y, (dyadicShell_index_unique hy).1⟩).1 := fun hy ↦
    dite_eq_right hy
  have hf_ne_zero : ∀ {x : E}, x ≠ 0 → f x ≠ 0 := by
    intro x hx
    rw [hf_at hx]
    have hmem : (g (idxE x) ⟨x, (dyadicShell_index_unique hx).1⟩).1 ∈ dyadicShell F (idxE x) :=
      (g (idxE x) ⟨x, (dyadicShell_index_unique hx).1⟩).2
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(idxE x + 1)) := by positivity
    exact norm_ne_zero_iff.mp (hp.trans hmem.1).ne'
  have hf_left : LeftInverse fInv f := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [f, fInv]
    · have hfx_ne : f x ≠ 0 := hf_ne_zero hx
      have hfx_mem : f x ∈ dyadicShell F (idxE x) := by
        rw [hf_at hx]
        exact (g (idxE x) ⟨x, (dyadicShell_index_unique hx).1⟩).2
      have hidx : idxF (f x) = idxE x :=
        ((dyadicShell_index_unique hfx_ne).2 (idxE x) hfx_mem).symm
      have hback : ∀ (j : ℤ) (_ : j = idxE x) (hmem : f x ∈ dyadicShell F j),
          ((g j).symm ⟨f x, hmem⟩).1 = x := by
        rintro _ rfl hmem
        have hpair : (⟨f x, hmem⟩ : dyadicShell F (idxE x)) =
            g (idxE x) ⟨x, (dyadicShell_index_unique hx).1⟩ := Subtype.ext (hf_at hx)
        rw [hpair, Equiv.symm_apply_apply]
      rw [hfInv_at hfx_ne]
      exact hback (idxF (f x)) hidx (dyadicShell_index_unique hfx_ne).1
  have hf_right : RightInverse fInv f := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp [f, fInv]
    · have hfInvy_mem : fInv y ∈ dyadicShell E (idxF y) := by
        rw [hfInv_at hy]
        exact ((g (idxF y)).symm ⟨y, (dyadicShell_index_unique hy).1⟩).2
      have hfInvy_ne : fInv y ≠ 0 := by
        have hp : (0 : ℝ) < (2 : ℝ) ^ (-(idxF y + 1)) := by positivity
        exact norm_ne_zero_iff.mp (hp.trans hfInvy_mem.1).ne'
      have hidx : idxE (fInv y) = idxF y :=
        ((dyadicShell_index_unique hfInvy_ne).2 (idxF y) hfInvy_mem).symm
      have hfwd : ∀ (j : ℤ) (_ : j = idxF y) (hmem : fInv y ∈ dyadicShell E j),
          (g j ⟨fInv y, hmem⟩).1 = y := by
        rintro _ rfl hmem
        have hpair : (⟨fInv y, hmem⟩ : dyadicShell E (idxF y)) =
            (g (idxF y)).symm ⟨y, (dyadicShell_index_unique hy).1⟩ := Subtype.ext (hfInv_at hy)
        rw [hpair, Equiv.apply_symm_apply]
      rw [hf_at hfInvy_ne]
      exact hfwd (idxE (fInv y)) hidx (dyadicShell_index_unique hfInvy_ne).1
  have hbound : ∀ x : E, ‖f x - f 0‖ ≤ 2 * ‖x‖ := by
    intro x
    rw [hf_zero, sub_zero]
    by_cases hx : x = 0
    · subst hx
      simp [hf_zero]
    · have hx_mem : x ∈ dyadicShell E (idxE x) := (dyadicShell_index_unique hx).1
      have hfx_mem : f x ∈ dyadicShell F (idxE x) := by
        rw [hf_at hx]
        exact (g (idxE x) ⟨x, hx_mem⟩).2
      have h2k : (2 : ℝ) ^ (-idxE x) = 2 * (2 : ℝ) ^ (-(idxE x + 1)) := by
        have hidx : -idxE x = -(idxE x + 1) + 1 := by ring
        rw [hidx, zpow_add₀ (by norm_num), zpow_one, mul_comm]
      calc
        ‖f x‖ ≤ (2 : ℝ) ^ (-idxE x) := hfx_mem.2
        _ = 2 * (2 : ℝ) ^ (-(idxE x + 1)) := h2k
        _ ≤ 2 * ‖x‖ := by linarith [hx_mem.1]
  have hcont : ContinuousAt f 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {x} hx ↦ ?_⟩
    rw [dist_eq_norm] at hx ⊢
    rw [sub_zero] at hx
    calc
      ‖f x - f 0‖ ≤ 2 * ‖x‖ := hbound x
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  exact ⟨f, ⟨hf_left.injective, hf_right.surjective⟩, hbound, hcont⟩

/-- For all `n, m ≥ 1`, there exists a bijection `(Fin n → ℝ) → (Fin m → ℝ)` satisfying
`‖f x - f 0‖ ≤ 2 * ‖x‖` and hence continuous at `0`. -/
theorem exists_bijective_continuousAt_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ f : (Fin n → ℝ) → (Fin m → ℝ),
      Bijective f ∧ (∀ x, ‖f x - f 0‖ ≤ 2 * ‖x‖) ∧ ContinuousAt f 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_bijective_norm_le_two_mul

/-- Euclidean `L²` specialization of `exists_bijective_continuousAt_zero`: for all `n, m ≥ 1`,
there exists a bijection `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` continuous at
`0`. -/
theorem exists_bijective_continuousAt_zero_euclidean {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      Bijective f ∧ (∀ x, ‖f x - f 0‖ ≤ 2 * ‖x‖) ∧ ContinuousAt f 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_bijective_norm_le_two_mul

/-- Direct counterexample to the Section 3 "nowhere continuous" claim for `ℝ² → ℝ¹`: there
exists a bijection `(Fin 2 → ℝ) → (Fin 1 → ℝ)` continuous at `0`. -/
theorem exists_bijective_continuousAt_zero_two_one :
    ∃ f : (Fin 2 → ℝ) → (Fin 1 → ℝ),
      Bijective f ∧ (∀ x, ‖f x - f 0‖ ≤ 2 * ‖x‖) ∧ ContinuousAt f 0 :=
  exists_bijective_continuousAt_zero (by decide) (by decide)

/-- For all `n, m ≥ 1`, not every bijection `(Fin n → ℝ) → (Fin m → ℝ)` is nowhere
continuous. -/
theorem not_forall_bijective_isNowhereContinuous {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ¬ ∀ f : (Fin n → ℝ) → (Fin m → ℝ), Bijective f → IsNowhereContinuous f := by
  intro h
  rcases exists_bijective_continuousAt_zero hn hm with ⟨f, hf_bij, _, hf_cont⟩
  exact h f hf_bij 0 hf_cont

/-- Explicit refutation of the Section 3 (`template.tex:142`) claim that every bijection
`ℝ² → ℝ¹` is nowhere continuous. -/
theorem not_forall_bijective_isNowhereContinuous_two_one :
    ¬ ∀ f : (Fin 2 → ℝ) → (Fin 1 → ℝ), Bijective f → IsNowhereContinuous f :=
  not_forall_bijective_isNowhereContinuous (by decide) (by decide)

/-- **Local invariance-of-dimension inequality**: if a map `f : E → F` between finite-dimensional
real normed spaces is continuous and injective on a nonempty open set `U ⊆ E`, then
`finrank ℝ E ≤ finrank ℝ F`. -/
theorem finrank_le_of_continuousOn_of_injOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : E → F} (hf_cont : ContinuousOn f U) (hf_inj : InjOn f U) :
    finrank ℝ E ≤ finrank ℝ F := by
  obtain ⟨x, hx⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  let D : Set E := closedBall x r'
  let B : Set E := ball x r'
  have hDU : D ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hBD : B ⊆ D := ball_subset_closedBall
  have hD_compact : CompactSpace ↥D := isCompact_iff_compactSpace.mp (isCompact_closedBall x r')
  let equivD : ↥D ≃ ↥(f '' D) := Equiv.Set.imageOfInjOn f D (hf_inj.mono hDU)
  have hequivD_cont : Continuous equivD :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (hf_cont.mono hDU)) _
  let eD : ↥D ≃ₜ ↥(f '' D) := Continuous.homeoOfEquivCompactToT2 hequivD_cont
  have hB_ne : Nonempty ↥B := ⟨⟨x, mem_ball_self hr'⟩⟩
  have hgE : IsOpenEmbedding (Subtype.val : ↥B → E) := isOpen_ball.isOpenEmbedding_subtypeVal
  have hgF : IsEmbedding (fun y : ↥B ↦ f y) := by
    have hcomp :
        (fun y : ↥B ↦ f y) = (Subtype.val : ↥(f '' D) → F) ∘ eD ∘ Set.inclusion hBD := rfl
    rw [hcomp]
    exact IsEmbedding.subtypeVal.comp (eD.isEmbedding.comp (Topology.IsEmbedding.inclusion hBD))
  exact hgE.finrank_le_of_isEmbedding hgF

/-- **Sharp obstruction for `n > m`**: if `m < n`, then no map `(Fin n → ℝ) → (Fin m → ℝ)`
injective on a nonempty open set `U` can be continuous on `U`. -/
theorem not_continuousOn_of_injOn_of_gt {n m : ℕ} (hmn : m < n) {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : (Fin n → ℝ) → (Fin m → ℝ)} (hf_inj : InjOn f U) :
    ¬ ContinuousOn f U := by
  intro hcont
  have h := finrank_le_of_continuousOn_of_injOn hU_open hU_ne hcont hf_inj
  simp only [finrank_fin_fun] at h
  exact (not_le_of_gt hmn) h

/-- **Sharp local contrast for `0 < n < m`**: when `0 < n < m`, there exists a global bijection
`(Fin n → ℝ) → (Fin m → ℝ)` that is continuous on the open unit ball `Metric.ball 0 1`. -/
theorem exists_bijective_continuousOn_ball_of_lt {n m : ℕ} (hn : 0 < n) (hnm : n < m) :
    ∃ f : (Fin n → ℝ) → (Fin m → ℝ),
      Bijective f ∧ ContinuousOn f (ball 0 1) := by
  classical
  let pad : (Fin n → ℝ) → (Fin m → ℝ) := fun x j ↦
    if h : j.1 < n then x ⟨j.1, h⟩ else 0
  have hpad_cont : Continuous pad := by
    refine continuous_pi fun j ↦ ?_
    by_cases h : j.1 < n
    · have hc : Continuous (fun x : Fin n → ℝ ↦ x ⟨j.1, h⟩) := continuous_apply _
      simpa [pad, h] using hc
    · simp [pad, h, continuous_const]
  have hpad_inj : Injective pad := by
    intro x y hxy
    ext i
    have hi := congrFun hxy ⟨i.1, i.2.trans hnm⟩
    simpa [pad, i.2] using hi
  let B : Set (Fin n → ℝ) := ball 0 1
  let C₁ : Set (Fin n → ℝ) := Bᶜ
  let C₂ : Set (Fin m → ℝ) := (pad '' B)ᶜ
  have hC₁_mk : #C₁ = 𝔠 := by
    refine le_antisymm
      ((mk_set_le C₁).trans (TauCeti.mk_le_continuum_of_secondCountableTopology (Fin n → ℝ))) ?_
    let ψ : Ioi (1 : ℝ) → C₁ := fun t ↦
      ⟨fun _ ↦ t.1, by
        simp only [C₁, B, mem_compl_iff, mem_ball, dist_zero_right, not_lt]
        have h0 : ‖t.1‖ ≤ ‖fun _ : Fin n ↦ t.1‖ :=
          norm_le_pi_norm (fun _ : Fin n ↦ t.1) ⟨0, hn⟩
        have h1 : (1 : ℝ) ≤ ‖t.1‖ := by
          rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans t.2)]
          exact t.2.le
        exact h1.trans h0⟩
    have hψ_inj : Injective ψ := fun t₁ t₂ h ↦
      Subtype.ext (congrFun (congrArg Subtype.val h) ⟨0, hn⟩)
    simpa [Cardinal.mk_Ioi_real 1] using mk_le_of_injective hψ_inj
  have hC₂_mk : #C₂ = 𝔠 := by
    refine le_antisymm
      ((mk_set_le C₂).trans (TauCeti.mk_le_continuum_of_secondCountableTopology (Fin m → ℝ))) ?_
    let ψ : Ioo (0 : ℝ) 1 → C₂ := fun t ↦
      ⟨fun j ↦ if j.1 = n then t.1 else 0, by
        simp only [C₂, mem_compl_iff, mem_image]
        rintro ⟨x, _, hx⟩
        have hcoord : (pad x) ⟨n, hnm⟩ = t.1 := by
          simpa using congrFun hx ⟨n, hnm⟩
        have hzero : (pad x) ⟨n, hnm⟩ = 0 := by simp [pad]
        linarith [t.2.1]⟩
    have hψ_inj : Injective ψ := by
      intro t₁ t₂ h
      have hcoord := congrFun (congrArg Subtype.val h) ⟨n, hnm⟩
      simp only [ψ] at hcoord
      exact Subtype.ext hcoord
    simpa [Cardinal.mk_Ioo_real zero_lt_one] using mk_le_of_injective hψ_inj
  obtain ⟨g⟩ := Cardinal.eq.mp (hC₁_mk.trans hC₂_mk.symm)
  let f : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦
    if hx : x ∈ B then pad x else (g ⟨x, hx⟩).1
  have hf_pos : ∀ {x : Fin n → ℝ} (hx : x ∈ B), f x = pad x := fun hx ↦
    dite_eq_left hx
  have hf_neg : ∀ {x : Fin n → ℝ} (hx : x ∉ B), f x = (g ⟨x, hx⟩).1 := fun hx ↦
    dite_eq_right hx
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x₁ x₂ hfx
    by_cases hx₁ : x₁ ∈ B <;> by_cases hx₂ : x₂ ∈ B
    · rw [hf_pos hx₁, hf_pos hx₂] at hfx
      exact hpad_inj hfx
    · rw [hf_pos hx₁, hf_neg hx₂] at hfx
      have hmem : (g ⟨x₂, hx₂⟩).1 ∈ C₂ := (g ⟨x₂, hx₂⟩).2
      rw [← hfx] at hmem
      exact (hmem (mem_image_of_mem pad hx₁)).elim
    · rw [hf_neg hx₁, hf_pos hx₂] at hfx
      have hmem : (g ⟨x₁, hx₁⟩).1 ∈ C₂ := (g ⟨x₁, hx₁⟩).2
      rw [hfx] at hmem
      exact (hmem (mem_image_of_mem pad hx₂)).elim
    · rw [hf_neg hx₁, hf_neg hx₂] at hfx
      exact congrArg Subtype.val (g.injective (Subtype.ext hfx))
  · intro y
    by_cases hy : y ∈ pad '' B
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hf_pos hx⟩
    · refine ⟨(g.symm ⟨y, hy⟩).1, ?_⟩
      have hx : (g.symm ⟨y, hy⟩).1 ∉ B := (g.symm ⟨y, hy⟩).2
      rw [hf_neg hx]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨y, hy⟩)
  · exact hpad_cont.continuousOn.congr fun x hx ↦ hf_pos hx

end CounterexampleAndSharpness

end Papers.arxiv_2304_06575
