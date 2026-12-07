module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Dinh, Miguel A. Goberna, M. Volle, "Around a Farkas type Lemma", arXiv:2305.18749 (v1,
2023-05-30), https://arxiv.org/abs/2305.18749v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_18749.Defs

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Cone, Polar, and Indicator Calculus (arXiv:2305.18749v1)

Calculus lemmas for lower semicontinuous convex proper functionals `\Gamma(X)`, solution sets of
convex inequality systems, barrier cones, negative polars, pointed cone hulls, indicator
conjugates, and weak-$*$ closed convex hull representation for N. Dinh, M. A. Goberna, and
M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`).

## Main declarations

* `Papers.arxiv_2305_18749.IsLscConvexProper.isProper`,
  `Papers.arxiv_2305_18749.IsLscConvexProper.convex_epigraph`,
  `Papers.arxiv_2305_18749.IsLscConvexProper.lowerSemicontinuous`,
  `Papers.arxiv_2305_18749.isLscConvexProper_erealIndicator_iff`,
  `Papers.arxiv_2305_18749.isLscConvexProper_coe_smul`,
  `Papers.arxiv_2305_18749.isLscConvexProper_zero`: structural accessors and closure properties
  for `\Gamma(X)`.
* `Papers.arxiv_2305_18749.inequalitySolutionSet_eq_iInter`,
  `Papers.arxiv_2305_18749.convex_inequalitySolutionSet`,
  `Papers.arxiv_2305_18749.isClosed_inequalitySolutionSet`,
  `Papers.arxiv_2305_18749.solutionSet_eq_inter`,
  `Papers.arxiv_2305_18749.convex_solutionSet`,
  `Papers.arxiv_2305_18749.isClosed_solutionSet`: convexity and closedness of inequality system
  solution sets.
* `Papers.arxiv_2305_18749.mem_barrierCone_iff_lt_top`,
  `Papers.arxiv_2305_18749.zero_mem_barrierCone`,
  `Papers.arxiv_2305_18749.convex_barrierCone`,
  `Papers.arxiv_2305_18749.smul_mem_barrierCone`,
  `Papers.arxiv_2305_18749.add_mem_barrierCone`: cone properties of `\mathrm{barr}\, D`.
* `Papers.arxiv_2305_18749.negPolar_iUnion`,
  `Papers.arxiv_2305_18749.negPolar_pointedCone_hull`,
  `Papers.arxiv_2305_18749.sublevel_zero_fenchelConjugate_erealIndicator_eq_negPolar`,
  `Papers.arxiv_2305_18749.fenchelConjugate_erealIndicator_pointedCone_hull`,
  `Papers.arxiv_2305_18749.pointedCone_hull_eq_convexHull_smul`,
  `Papers.arxiv_2305_18749.pointedCone_hull_eq_smul_convexHull`,
  `Papers.arxiv_2305_18749.fenchelConjugate_erealIndicator_add`,
  `Papers.arxiv_2305_18749.lem1nw`: polar, pointed cone hull, Minkowski-sum indicator
  conjugate, and closed convex hull identities.

## Source correspondence

`main.tex` (Sections 1–2, 4–5):
* Section 1 (Eq. (1.1), lines 1204–1210): `IsLscConvexProper` accessors and
  `isLscConvexProper_erealIndicator_iff`, `isLscConvexProper_coe_smul`,
  `inequalitySolutionSet_eq_iInter` through `isClosed_solutionSet`.
* Section 2 (`Lemma 2.1`, lines 1254–1335):
  `pointedCone_hull_eq_convexHull_smul`, `pointedCone_hull_eq_smul_convexHull`, `lem1nw`,
  `mem_barrierCone_iff_lt_top` through `add_mem_barrierCone`, `negPolar_iUnion`,
  `negPolar_pointedCone_hull`, `sublevel_zero_fenchelConjugate_erealIndicator_eq_negPolar`,
  `fenchelConjugate_erealIndicator_add`.
* Section 4 (Eq. (4.5), lines 1870–1885): `fenchelConjugate_erealIndicator_pointedCone_hull`.
* Section 5 (lines 2110–2115): `isLscConvexProper_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Accessors and closure properties for `\Gamma(X)` -/

section IsLscConvexProperCalculus

variable {X : Type*} [AddCommMonoid X] [SMul ℝ X] [TopologicalSpace X]

/-- A functional in `\Gamma(X)` is proper. -/
theorem IsLscConvexProper.isProper {f : X → EReal} (hf : IsLscConvexProper f) : IsProper f :=
  (isLscConvexProper_iff.1 hf).1

/-- A functional in `\Gamma(X)` has convex real epigraph. -/
theorem IsLscConvexProper.convex_epigraph {f : X → EReal} (hf : IsLscConvexProper f) :
    Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  (isLscConvexProper_iff.1 hf).2.1

/-- A functional in `\Gamma(X)` is lower semicontinuous. -/
theorem IsLscConvexProper.lowerSemicontinuous {f : X → EReal} (hf : IsLscConvexProper f) :
    LowerSemicontinuous f :=
  (isLscConvexProper_iff.1 hf).2.2

/-- The extended-real indicator `erealIndicator D` lies in `\Gamma(X)` if and only if `D` is
nonempty, convex, and closed. -/
theorem isLscConvexProper_erealIndicator_iff {D : Set X} :
    IsLscConvexProper (erealIndicator D) ↔ D.Nonempty ∧ Convex ℝ D ∧ IsClosed D := by
  rw [isLscConvexProper_iff, isProper_erealIndicator_iff, convex_epigraph_erealIndicator_iff,
    lowerSemicontinuous_erealIndicator_iff]

/-- Positive scalar multiplication preserves membership in `\Gamma(X)`. -/
theorem isLscConvexProper_coe_smul {c : ℝ} (hc : 0 < c) {f : X → EReal}
    (hf : IsLscConvexProper f) : IsLscConvexProper (fun x ↦ (c : EReal) * f x) := by
  have hmul_inv (y : EReal) : (c : EReal) * (((c⁻¹ : ℝ) : EReal) * y) = y := by
    induction y with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.2 hc), EReal.coe_mul_bot_of_pos hc]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.2 hc), EReal.coe_mul_top_of_pos hc]
  rw [isLscConvexProper_iff]
  refine ⟨?_, (convex_epigraph_coe_mul_iff hc f).2 hf.convex_epigraph, ?_⟩
  · rw [isProper_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot c), .inr (hf.isProper.ne_bot x),
        .inl (EReal.coe_ne_top c), .inl (EReal.coe_nonneg.2 hc.le)⟩
    · obtain ⟨x₀, hx₀⟩ := hf.isProper.exists_ne_top
      refine ⟨x₀, ?_⟩
      induction hfx₀ : f x₀ with
      | bot => exact absurd hfx₀ (hf.isProper.ne_bot x₀)
      | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
      | top => exact absurd hfx₀ hx₀
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    have hpre : (fun x ↦ (c : EReal) * f x) ⁻¹' Iic y =
        f ⁻¹' Iic (((c⁻¹ : ℝ) : EReal) * y) := by
      ext x
      simp only [mem_preimage, mem_Iic]
      conv_lhs => rw [← hmul_inv y]
      exact EReal.coe_mul_le_coe_mul_iff hc (f x) (((c⁻¹ : ℝ) : EReal) * y)
    rw [hpre]
    exact hf.lowerSemicontinuous.isClosed_preimage _

/-- The zero functional belongs to `\Gamma(X)`. -/
theorem isLscConvexProper_zero : IsLscConvexProper (0 : X → EReal) := by
  rw [isLscConvexProper_iff]
  refine ⟨isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩, ?_,
    lowerSemicontinuous_const⟩
  have hepi : {p : X × ℝ | (0 : X → EReal) p.1 ≤ (p.2 : EReal)} = univ ×ˢ Ici (0 : ℝ) := by
    ext p
    simp [EReal.coe_nonneg]
  rw [hepi]
  exact convex_univ.prod (convex_Ici 0)

end IsLscConvexProperCalculus

/-! ### Convexity and closedness of inequality solution sets -/

section SolutionSetCalculus

variable {I X : Type*}

/-- `inequalitySolutionSet f_` is the intersection of the zero sublevel sets `[f_i ≤ 0]`. -/
theorem inequalitySolutionSet_eq_iInter (f_ : I → X → EReal) :
    inequalitySolutionSet f_ = ⋂ i : I, {x : X | f_ i x ≤ 0} := by
  ext x
  simp [mem_inequalitySolutionSet_iff]

/-- If each `f_i` has convex real epigraph, `inequalitySolutionSet f_` is convex. -/
theorem convex_inequalitySolutionSet [AddCommMonoid X] [SMul ℝ X] {f_ : I → X → EReal}
    (hf : ∀ i : I, Convex ℝ {p : X × ℝ | f_ i p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (inequalitySolutionSet f_) := by
  rw [inequalitySolutionSet_eq_iInter]
  refine convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq] at hx hy ⊢
  have hcomb := hf i (x := (x, (0 : ℝ))) (y := (y, (0 : ℝ))) hx hy ha hb hab
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, mul_zero, add_zero, EReal.coe_zero] using hcomb

/-- If each `f_i` is lower semicontinuous, `inequalitySolutionSet f_` is closed. -/
theorem isClosed_inequalitySolutionSet [TopologicalSpace X] {f_ : I → X → EReal}
    (hf : ∀ i : I, LowerSemicontinuous (f_ i)) :
    IsClosed (inequalitySolutionSet f_) := by
  rw [inequalitySolutionSet_eq_iInter]
  refine isClosed_iInter fun i ↦ ?_
  change IsClosed (f_ i ⁻¹' Iic 0)
  exact (hf i).isClosed_preimage 0

/-- `solutionSet C f_ = inequalitySolutionSet f_ ∩ C`. -/
theorem solutionSet_eq_inter (C : Set X) (f_ : I → X → EReal) :
    solutionSet C f_ = inequalitySolutionSet f_ ∩ C := by
  ext x
  simp [mem_solutionSet_iff, mem_inequalitySolutionSet_iff, and_comm]

/-- If `C` is convex and each `f_i` has convex real epigraph, `solutionSet C f_` is convex. -/
theorem convex_solutionSet [AddCommMonoid X] [SMul ℝ X] {C : Set X} (hC : Convex ℝ C)
    {f_ : I → X → EReal} (hf : ∀ i : I, Convex ℝ {p : X × ℝ | f_ i p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (solutionSet C f_) := by
  rw [solutionSet_eq_inter]
  exact (convex_inequalitySolutionSet hf).inter hC

/-- If `C` is closed and each `f_i` is lower semicontinuous, `solutionSet C f_` is closed. -/
theorem isClosed_solutionSet [TopologicalSpace X] {C : Set X} (hC : IsClosed C)
    {f_ : I → X → EReal} (hf : ∀ i : I, LowerSemicontinuous (f_ i)) :
    IsClosed (solutionSet C f_) := by
  rw [solutionSet_eq_inter]
  exact (isClosed_inequalitySolutionSet hf).inter hC

end SolutionSetCalculus

/-! ### Barrier cones, negative polars, and cone-hull identities -/

section BarrierPolarAndConeCalculus

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Strict-top characterization of membership in `barrierCone`. -/
theorem mem_barrierCone_iff_lt_top {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {y : F} :
    y ∈ barrierCone B D ↔ fenchelConjugate B (erealIndicator D) y < ⊤ :=
  mem_barrierCone_iff.trans lt_top_iff_ne_top.symm

/-- `0` belongs to `barrierCone B D`. -/
theorem zero_mem_barrierCone (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    (0 : F) ∈ barrierCone B D := by
  rw [mem_barrierCone_iff]
  refine ne_top_of_le_ne_top EReal.zero_ne_top (fenchelConjugate_le B fun x ↦ ?_)
  rw [map_zero, EReal.coe_zero]
  by_cases hx : x ∈ D
  · simp [erealIndicator_of_mem hx]
  · simp [erealIndicator_of_notMem hx]

/-- The barrier cone `barrierCone B D` is convex. -/
theorem convex_barrierCone (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    Convex ℝ (barrierCone B D) := by
  rw [barrierCone_def]
  exact convex_setOf_ne_top (convex_epigraph_fenchelConjugate B (erealIndicator D))

/-- `barrierCone B D` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_barrierCone {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {r : ℝ} (hr : 0 ≤ r)
    {y : F} (hy : y ∈ barrierCone B D) : r • y ∈ barrierCone B D := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · rw [mem_barrierCone_iff, erealIndicator_empty, fenchelConjugate_top]
    exact bot_ne_top
  rw [mem_barrierCone_iff] at hy ⊢
  have hy_bot := (isProper_erealIndicator_iff.2 hD).fenchelConjugate_ne_bot B y
  set M : ℝ := (fenchelConjugate B (erealIndicator D) y).toReal
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (r * M)) (fenchelConjugate_le B fun x ↦ ?_)
  by_cases hx : x ∈ D
  · rw [erealIndicator_of_mem hx, sub_zero, map_smul, smul_eq_mul, EReal.coe_le_coe_iff]
    have hx_le := sub_le_fenchelConjugate B (erealIndicator D) x y
    rw [erealIndicator_of_mem hx, sub_zero, ← EReal.coe_toReal hy hy_bot,
      EReal.coe_le_coe_iff] at hx_le
    exact mul_le_mul_of_nonneg_left hx_le hr
  · rw [erealIndicator_of_notMem hx, EReal.sub_top]
    exact bot_le

/-- `barrierCone B D` is closed under addition. -/
theorem add_mem_barrierCone {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {y₁ y₂ : F}
    (hy₁ : y₁ ∈ barrierCone B D) (hy₂ : y₂ ∈ barrierCone B D) :
    y₁ + y₂ ∈ barrierCone B D := by
  have hmid : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ barrierCone B D :=
    convex_barrierCone B D hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num)
  have h2 := smul_mem_barrierCone (r := (2 : ℝ)) (by norm_num) hmid
  simpa only [smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h2

/-- The negative polar of an indexed union equals the intersection of the negative polars. -/
theorem negPolar_iUnion {ι : Sort*} (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : ι → Set E) :
    negPolar B (⋃ i, D i) = ⋂ i, negPolar B (D i) := by
  ext y
  simp [mem_negPolar_iff, forall_comm (α := E)]

/-- Taking the pointed cone hull preserves the negative polar: `(cone D)^- = D^-`. -/
theorem negPolar_pointedCone_hull (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    negPolar B (PointedCone.hull ℝ D : Set E) = negPolar B D := by
  ext y
  simp only [mem_negPolar_iff, SetLike.mem_coe]
  refine ⟨fun h x hx ↦ h x (PointedCone.subset_hull hx), fun h x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem _ hxD => exact h _ hxD
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add, LinearMap.add_apply]; exact add_nonpos hx₁ hx₂
  | smul c x _ hx =>
    rw [← Nonneg.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos c.2 hx

/-- The zero sublevel set `{y : F | δ_D⋆ y ≤ 0}` coincides with the negative polar
`negPolar B D`. -/
theorem sublevel_zero_fenchelConjugate_erealIndicator_eq_negPolar
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    {y : F | fenchelConjugate B (erealIndicator D) y ≤ 0} = negPolar B D := by
  ext y
  rw [mem_ofPred_eq, mem_negPolar_iff, fenchelConjugate_le_iff]
  constructor
  · intro hy x hx
    have h := hy x
    rwa [erealIndicator_of_mem hx, sub_zero, EReal.coe_nonpos] at h
  · intro hy x
    by_cases hx : x ∈ D
    · rw [erealIndicator_of_mem hx, sub_zero, EReal.coe_nonpos]
      exact hy x hx
    · rw [erealIndicator_of_notMem hx, EReal.sub_top]
      exact bot_le

/-- The conjugate of the indicator of `PointedCone.hull ℝ D` equals the indicator of the negative
polar `negPolar B D`, i.e., `\delta_{\mathrm{cone}\, D}^\star = \delta_{D^-}`. -/
theorem fenchelConjugate_erealIndicator_pointedCone_hull (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E)
    (y : F) :
    fenchelConjugate B (erealIndicator (PointedCone.hull ℝ D : Set E)) y =
      erealIndicator (negPolar B D) y := by
  by_cases hy : y ∈ negPolar B D
  · rw [erealIndicator_of_mem hy]
    refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_) ?_
    · by_cases hx : x ∈ (PointedCone.hull ℝ D : Set E)
      · rw [erealIndicator_of_mem hx, sub_zero, EReal.coe_nonpos]
        rw [← negPolar_pointedCone_hull B D, mem_negPolar_iff] at hy
        exact hy x hx
      · rw [erealIndicator_of_notMem hx, EReal.sub_top]
        exact bot_le
    · have h0 := sub_le_fenchelConjugate B (erealIndicator (PointedCone.hull ℝ D : Set E)) 0 y
      have h0mem : (0 : E) ∈ (PointedCone.hull ℝ D : Set E) := (PointedCone.hull ℝ D).zero_mem
      simpa [erealIndicator_of_mem h0mem] using h0
  · rw [erealIndicator_of_notMem hy]
    rw [mem_negPolar_iff] at hy
    push Not at hy
    obtain ⟨x, hxD, hxpos⟩ := hy
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    set t : ℝ := max 0 ((z + 1) / B x y)
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have htx_mem : t • x ∈ (PointedCone.hull ℝ D : Set E) :=
      (PointedCone.hull ℝ D).smul_mem ht_nonneg (PointedCone.subset_hull hxD)
    have hsub := sub_le_fenchelConjugate B
      (erealIndicator (PointedCone.hull ℝ D : Set E)) (t • x) y
    rw [erealIndicator_of_mem htx_mem, sub_zero, map_smul, LinearMap.smul_apply, smul_eq_mul]
      at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hmul := (div_le_iff₀ hxpos).1 (le_max_right (0 : ℝ) ((z + 1) / B x y))
    linarith

/-- For a nonempty set `D`, `PointedCone.hull ℝ D = convexHull ℝ (ℝ_+ D)`. -/
theorem pointedCone_hull_eq_convexHull_smul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {D : Set V} (hD : D.Nonempty) :
    (PointedCone.hull ℝ D : Set V) =
      convexHull ℝ {x : V | ∃ r : ℝ, 0 ≤ r ∧ ∃ d ∈ D, x = r • d} := by
  let S : Set V := {x : V | ∃ r : ℝ, 0 ≤ r ∧ ∃ d ∈ D, x = r • d}
  have hS_smul : ∀ {c : ℝ}, 0 ≤ c → c • S ⊆ S := by
    rintro c hc _ ⟨_, ⟨r, hr, d, hd, rfl⟩, rfl⟩
    exact ⟨c * r, mul_nonneg hc hr, d, hd, smul_smul c r d⟩
  have hconv_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ x ∈ convexHull ℝ S, c • x ∈ convexHull ℝ S := by
    intro c hc x hx
    have hmem : c • x ∈ c • convexHull ℝ S := Set.smul_mem_smul_set hx
    rw [← convexHull_smul] at hmem
    exact convexHull_mono (hS_smul hc) hmem
  let K : PointedCone ℝ V :=
    { carrier := convexHull ℝ S
      zero_mem' := by
        obtain ⟨d₀, hd₀⟩ := hD
        exact subset_convexHull ℝ S ⟨0, le_rfl, d₀, hd₀, (zero_smul ℝ d₀).symm⟩
      add_mem' := fun {x y} hx hy ↦ by
        have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) hx hy (by norm_num) (by norm_num) (by norm_num)
        have h2 := hconv_smul (c := (2 : ℝ)) (by norm_num) _ hmid
        simpa only [smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
          using h2
      smul_mem' := fun ⟨c, hc⟩ x hx ↦ hconv_smul hc x hx }
  refine Subset.antisymm ?_ ?_
  · have hD_sub : D ⊆ (K : Set V) := fun d hd ↦
      subset_convexHull ℝ S ⟨1, zero_le_one, d, hd, (one_smul ℝ d).symm⟩
    exact Submodule.span_le.mpr hD_sub
  · exact convexHull_min
      (by
        rintro _ ⟨r, hr, d, hd, rfl⟩
        exact (PointedCone.hull ℝ D).smul_mem hr (PointedCone.subset_hull hd))
      (PointedCone.convex _)

/-- For a nonempty set `D`, `PointedCone.hull ℝ D = ℝ_+ convexHull ℝ D`. -/
theorem pointedCone_hull_eq_smul_convexHull {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {D : Set V} (hD : D.Nonempty) :
    (PointedCone.hull ℝ D : Set V) =
      {x : V | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ convexHull ℝ D, x = r • y} := by
  let T : Set V := {x : V | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ convexHull ℝ D, x = r • y}
  let K : PointedCone ℝ V :=
    { carrier := T
      zero_mem' := by
        obtain ⟨d₀, hd₀⟩ := hD
        exact ⟨0, le_rfl, d₀, subset_convexHull ℝ D hd₀, (zero_smul ℝ d₀).symm⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, y₁, hy₁, rfl⟩ ⟨r₂, hr₂, y₂, hy₂, rfl⟩
        rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with hzero | hpos
        · have hr₁0 : r₁ = 0 := by linarith
          have hr₂0 : r₂ = 0 := by linarith
          obtain ⟨d₀, hd₀⟩ := hD
          refine ⟨0, le_rfl, d₀, subset_convexHull ℝ D hd₀, ?_⟩
          simp [hr₁0, hr₂0]
        · refine ⟨r₁ + r₂, hpos.le, (r₁ / (r₁ + r₂)) • y₁ + (r₂ / (r₁ + r₂)) • y₂, ?_, ?_⟩
          · exact (convex_convexHull ℝ D) hy₁ hy₂ (div_nonneg hr₁ hpos.le)
              (div_nonneg hr₂ hpos.le) (by rw [← add_div, div_self hpos.ne'])
          · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
              mul_div_cancel₀ _ hpos.ne']
      smul_mem' := by
        rintro ⟨c, hc⟩ _ ⟨r, hr, y, hy, rfl⟩
        exact ⟨c * r, mul_nonneg hc hr, y, hy, smul_smul c r y⟩ }
  refine Subset.antisymm ?_ ?_
  · have hD_sub : D ⊆ (K : Set V) := fun d hd ↦
      ⟨1, zero_le_one, d, subset_convexHull ℝ D hd, (one_smul ℝ d).symm⟩
    exact Submodule.span_le.mpr hD_sub
  · rintro _ ⟨r, hr, y, hy, rfl⟩
    have hy_hull : y ∈ (PointedCone.hull ℝ D : Set V) :=
      convexHull_min PointedCone.subset_hull (PointedCone.convex _) hy
    exact (PointedCone.hull ℝ D).smul_mem hr hy_hull

/-- The conjugate of the indicator of a Minkowski sum is the sum of the conjugates,
`\delta_{D + E}^\star = \delta_D^\star + \delta_E^\star`. -/
theorem fenchelConjugate_erealIndicator_add {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (B : V →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D E' : Set V) (y : F) :
    fenchelConjugate B (erealIndicator (D + E')) y =
      fenchelConjugate B (erealIndicator D) y + fenchelConjugate B (erealIndicator E') y := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [erealIndicator_empty]
  rcases E'.eq_empty_or_nonempty with rfl | hE
  · simp [erealIndicator_empty]
  refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_) ?_
  · by_cases hx : x ∈ D + E'
    · rcases Set.mem_add.1 hx with ⟨d, hd, e, he, rfl⟩
      rw [erealIndicator_of_mem hx, sub_zero, map_add, LinearMap.add_apply, EReal.coe_add]
      have hd' := sub_le_fenchelConjugate B (erealIndicator D) d y
      have he' := sub_le_fenchelConjugate B (erealIndicator E') e y
      rw [erealIndicator_of_mem hd, sub_zero] at hd'
      rw [erealIndicator_of_mem he, sub_zero] at he'
      exact add_le_add hd' he'
    · rw [erealIndicator_of_notMem hx, EReal.sub_top]
      exact bot_le
  · refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
    rw [fenchelConjugate_apply, lt_iSup_iff] at ha hb
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    have hd_mem : d ∈ D := by
      by_contra hnot
      rw [erealIndicator_of_notMem hnot, EReal.sub_top] at hd
      exact not_lt_bot hd
    have he_mem : e ∈ E' := by
      by_contra hnot
      rw [erealIndicator_of_notMem hnot, EReal.sub_top] at he
      exact not_lt_bot he
    rw [erealIndicator_of_mem hd_mem, sub_zero] at hd
    rw [erealIndicator_of_mem he_mem, sub_zero] at he
    have hsum := sub_le_fenchelConjugate B (erealIndicator (D + E')) (d + e) y
    rw [erealIndicator_of_mem (Set.add_mem_add hd_mem he_mem), sub_zero, map_add,
      LinearMap.add_apply, EReal.coe_add] at hsum
    exact (add_le_add hd.le he.le).trans hsum

end BarrierPolarAndConeCalculus

/-! ### Closed convex hull representation -/

section ClosedConvexHull

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- Closed convex hull representation in a locally convex space `X` via `WeakDual ℝ X`. -/
theorem lem1nw (D : Set X) :
    closure (convexHull ℝ D) =
      {x : X | ∀ φ : WeakDual ℝ X,
        (φ x : EReal) ≤ fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator D) φ} :=
  closure_convexHull_eq_setOf_le_weakDual D

end ClosedConvexHull

end Papers.arxiv_2305_18749

end
end
