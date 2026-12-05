module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import Mathlib.Logic.Small.Defs
public import Papers.arxiv_2311_11624.Approaching

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Fine Shape of Metrizable Spaces

This module formalizes §2.5 (*Fine shape*) and Definition 1.2 of Vladislav Zemlyanoy, *Fine shape
of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
zero-set scales, approaching map and homotopy extensions, ambient AR embeddings, `FineShapeRep`
and `SameFineShapeClass`, `FineShapeHom` (arbitrary-AR representation, `u`-smallness, composition,
induced homotopy-invariant classes), `FineShapeCat` ($\mathrm{fSh(M)}$), `toFineShape`,
`homotopyToFineShape`, and `IsFineShapeEquiv` (homotopy equivalences, 2-out-of-3, retracts).

## Source correspondence

- `fSh_frac.tex:138-157` (Def. 1.2): `FineShapeHom`, `fineShapeHomEquivApproachingHomotopyHom`,
  `FineShapeCat`, `IsFineShapeEquiv`
- `fSh_frac.tex:611-646` (Lem. 2.19): `exists_continuous_eq_zero_iff_of_isClosed`,
  `extend_map_to_approaching_sub`, `extend_map_to_approaching_emb`,
  `extend_homotopy_to_approaching_sub`, `extend_homotopy_to_approaching_emb`
- `fSh_frac.tex:651-737` (Defs. 2.20-2.21, Lem. 2.22, Cor. 2.23, Prop. 2.24):
  `AmbientArEmbedding`, `FineShapeRep`, `SameFineShapeClass`, `exists_rep_with_ambient`,
  `fSh_composable`, `FineShapeHom.comp`, `inducedFineShape`, `inducedFineShape_eq_of_homotopic`
- `fSh_frac.tex:741-795` (Defs. 2.25, 2.27, Cor. 2.26, Prop. 2.28): `FineShapeCat`, `toFineShape`,
  `homotopyToFineShape`, `IsFineShapeEquiv`, `fSh_eq_two_of_three`, `IsFineShapeEquiv.of_retract`

## Formalization notes

None (in `fSh_frac.tex:624`, $\bar{F}^{-1}(Y) = X$ abbreviates $\bar{F}^{-1}(Y) = X \times [0, 1]$).
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u v

/-! ### 1. Continuous Zero-Set Scales and Extension to Approaching Maps and Homotopies -/

/-- Every closed subset `C` of a metrizable space `M` is the exact zero locus of a map to `I`. -/
theorem exists_continuous_eq_zero_iff_of_isClosed {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] {C : Set M} (hC : IsClosed C) :
    ∃ h : C(M, unitInterval), ∀ m : M, h m = 0 ↔ m ∈ C := by
  let : MetricSpace M := metrizableSpaceMetric M
  by_cases hne : C.Nonempty
  · refine ⟨⟨fun m ↦ ⟨min (Metric.infDist m C) 1,
        le_min Metric.infDist_nonneg zero_le_one, min_le_right _ _⟩,
      ((Metric.continuous_infDist_pt (s := C)).min continuous_const).subtype_mk _⟩, fun m ↦ ?_⟩
    rw [Subtype.ext_iff, Icc.coe_zero, hC.mem_iff_infDist_zero hne]
    exact ⟨fun hmin ↦ (min_eq_iff.mp hmin).elim And.left (fun h1 ↦ False.elim (one_ne_zero h1.1)),
      fun hd ↦ by simp [hd]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨ContinuousMap.const M (1 : unitInterval), fun _ ↦ by simp [one_ne_zero]⟩

private lemma continuous_of_closed_cover {Z N : Type*} [TopologicalSpace Z] [TopologicalSpace N]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = Set.univ) {g : Z → N}
    (hgA : ContinuousOn g A) (hgB : ContinuousOn g B) : Continuous g := by
  rw [continuous_iff_isClosed]; intro K hK
  have heq : g ⁻¹' K = (A ∩ g ⁻¹' K) ∪ (B ∩ g ⁻¹' K) := by
    rw [← union_inter_distrib_right, hcov, univ_inter]
  exact heq ▸ (hgA.preimage_isClosed_of_isClosed hA hK).union
    (hgB.preimage_isClosed_of_isClosed hB hK)

/-- Subset extension to an approaching map: for closed `X ⊆ M` in metrizable `M` and closed
deformation-negligible `Y ⊆ N` in an AR `N`, any `f : C(X, Y)` extends with `fBar ⁻¹' Y = X`. -/
theorem extend_map_to_approaching_sub {M N : Type*} [TopologicalSpace M] [MetrizableSpace M]
    [TopologicalSpace N] {X : Set M} (hX : IsClosed X) (hN : IsAbsoluteRetractForMetrizable N)
    {Y : Set N} (hY : IsDeformationNegligible Y) (f : C(X, Y)) :
    ∃ fBar : C(M, N), (∀ x : X, fBar x.1 = (f x).1) ∧ fBar ⁻¹' Y = X := by
  let fSub : C(X, N) := (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, N)).comp f
  obtain ⟨f', hf'⟩ := hN.exists_extension hX fSub
  obtain ⟨H, hH0, hHpos⟩ := hY.exists_homotopy
  obtain ⟨h, hh⟩ := exists_continuous_eq_zero_iff_of_isClosed hX
  let fBar : C(M, N) := H.comp (f'.prodMk h)
  have hfBar_X : ∀ x : X, fBar x.1 = (f x).1 := fun x ↦ by
    change H (f' x.1, h x.1) = (f x).1
    rw [(hh x.1).mpr x.2, hH0]; simpa [fSub] using congrFun (congrArg DFunLike.coe hf') x
  refine ⟨fBar, hfBar_X, Set.ext fun m ↦ ⟨fun hmY ↦ ?_, fun hmX ↦ ?_⟩⟩
  · by_contra hmX
    have hne : h m ≠ 0 := fun h0 ↦ hmX ((hh m).mp h0)
    exact hHpos (f' m) (h m) (lt_of_le_of_ne (h m).2.1 fun h0 ↦ hne (Subtype.ext h0.symm)) hmY
  · simp only [mem_preimage]; rw [hfBar_X ⟨m, hmX⟩]; exact (f ⟨m, hmX⟩).2

/-- Closed-embedding extension to an approaching map with `fBar ⁻¹' (range iY) = range iX`. -/
theorem extend_map_to_approaching_emb {X Y M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [MetrizableSpace M] [TopologicalSpace N] {iX : X → M}
    (hiX : Topology.IsClosedEmbedding iX) {iY : Y → N} (hiY : Topology.IsClosedEmbedding iY)
    (hN : IsAbsoluteRetractForMetrizable N) (hY : IsDeformationNegligible (Set.range iY))
    (f : C(X, Y)) : ∃ fBar : C(M, N),
      (∀ x : X, fBar (iX x) = iY (f x)) ∧ fBar ⁻¹' (Set.range iY) = Set.range iX := by
  let eX : X ≃ₜ ↥(Set.range iX) := hiX.isEmbedding.toHomeomorph
  let fSub : C(↥(Set.range iX), ↥(Set.range iY)) :=
    ⟨fun z ↦ ⟨iY (f (eX.symm z)), mem_range_self _⟩,
      (hiY.continuous.comp (f.continuous.comp eX.symm.continuous)).subtype_mk _⟩
  obtain ⟨fBar, hfBar, hpre⟩ := extend_map_to_approaching_sub hiX.isClosed_range hN hY fSub
  refine ⟨fBar, fun x ↦ ?_, hpre⟩
  have hx := hfBar (eX x); have heX : (eX x : M) = iX x := rfl
  rw [heX] at hx; simpa [fSub, eX.symm_apply_apply] using hx

/-- Subset homotopy extension to an approaching homotopy with preimage `X ×ˢ Set.univ`. -/
theorem extend_homotopy_to_approaching_sub {M N : Type*} [TopologicalSpace M] [MetrizableSpace M]
    [TopologicalSpace N] {X : Set M} (hX : IsClosed X) (hN : IsAbsoluteRetractForMetrizable N)
    {Y : Set N} (hY : IsDeformationNegligible Y) (F : C(↥X × unitInterval, ↥Y))
    {F₀Bar F₁Bar : C(M, N)} (hF₀ : ∀ x : X, F₀Bar x.1 = (F (x, 0)).1)
    (hF₁ : ∀ x : X, F₁Bar x.1 = (F (x, 1)).1) (hpre₀ : F₀Bar ⁻¹' Y = X)
    (hpre₁ : F₁Bar ⁻¹' Y = X) : ∃ FBar : C(M × unitInterval, N),
      (∀ m : M, FBar (m, 0) = F₀Bar m) ∧ (∀ m : M, FBar (m, 1) = F₁Bar m) ∧
      (∀ (x : X) (t : unitInterval), FBar (x.1, t) = (F (x, t)).1) ∧
      FBar ⁻¹' Y = X ×ˢ (Set.univ : Set unitInterval) := by
  classical
  let B : Set (M × unitInterval) :=
    (Set.univ : Set M) ×ˢ ({(0 : unitInterval), 1} : Set unitInterval) ∪
      X ×ˢ (Set.univ : Set unitInterval)
  have h01 : IsClosed ({(0 : unitInterval), 1} : Set unitInterval) :=
    Set.insert_eq (0 : unitInterval) {1} ▸ isClosed_singleton.union isClosed_singleton
  have hB : IsClosed B := (isClosed_univ.prod h01).union (hX.prod isClosed_univ)
  have hmemX : ∀ p : ↥B, p.1.2 ≠ 0 → p.1.2 ≠ 1 → p.1.1 ∈ X := fun p hp0 hp1 ↦ by
    rcases p.2 with ⟨_, h0 | h1⟩ | ⟨hx, _⟩
    · exact False.elim (hp0 h0)
    · exact False.elim (hp1 (mem_singleton_iff.mp h1))
    · exact hx
  let gFun : ↥B → N := fun p ↦
    if hp0 : p.1.2 = 0 then F₀Bar p.1.1
    else if hp1 : p.1.2 = 1 then F₁Bar p.1.1 else (F (⟨p.1.1, hmemX p hp0 hp1⟩, p.1.2)).1
  have hg_zero : ∀ p : ↥B, p.1.2 = 0 → gFun p = F₀Bar p.1.1 := fun p _ ↦ by
    dsimp [gFun]; split_ifs; rfl
  have hg_one : ∀ p : ↥B, p.1.2 = 1 → gFun p = F₁Bar p.1.1 := fun p hp1 ↦ by
    dsimp [gFun]; split_ifs with h0
    · exact False.elim (one_ne_zero (hp1.symm.trans h0))
    · rfl
  have hg_X : ∀ (p : ↥B) (hx : p.1.1 ∈ X), gFun p = (F (⟨p.1.1, hx⟩, p.1.2)).1 := fun p hx ↦ by
    dsimp [gFun]; split_ifs with hp0 hp1
    · rw [hF₀ ⟨p.1.1, hx⟩, hp0]
    · rw [hF₁ ⟨p.1.1, hx⟩, hp1]
    · rfl
  let B₀ : Set ↥B := {p | p.1.2 = 0}; let B₁ : Set ↥B := {p | p.1.2 = 1}
  let BX : Set ↥B := {p | p.1.1 ∈ X}
  have hBsnd : Continuous fun p : ↥B ↦ p.1.2 := continuous_snd.comp continuous_subtype_val
  have hB₀ : IsClosed B₀ := isClosed_eq hBsnd continuous_const
  have hB₁ : IsClosed B₁ := isClosed_eq hBsnd continuous_const
  have hBX : IsClosed BX := hX.preimage (continuous_fst.comp continuous_subtype_val)
  have hcov : (B₀ ∪ B₁) ∪ BX = Set.univ := Set.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    rcases p.2 with ⟨_, h0 | h1⟩ | ⟨hx, _⟩
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (mem_singleton_iff.mp h1))
    · exact Or.inr hx⟩
  have hgB₀ : ContinuousOn gFun B₀ :=
    (F₀Bar.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hg_zero
  have hgB₁ : ContinuousOn gFun B₁ :=
    (F₁Bar.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hg_one
  have hgBX : ContinuousOn gFun BX := continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtype_val.comp (F.continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        fun q : ↥BX ↦ q.2).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))).congr
      fun q ↦ (hg_X q.1 q.2).symm
  have hgB₀₁ : ContinuousOn gFun (B₀ ∪ B₁) := continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_of_closed_cover (hB₀.preimage continuous_subtype_val)
      (hB₁.preimage continuous_subtype_val) (Set.ext fun q ↦ ⟨fun _ ↦ trivial, fun _ ↦ q.2⟩)
      (hgB₀.comp continuous_subtype_val.continuousOn fun _ hq ↦ hq)
      (hgB₁.comp continuous_subtype_val.continuousOn fun _ hq ↦ hq)
  obtain ⟨F', hF'⟩ := hN.exists_extension hB
    ⟨gFun, continuous_of_closed_cover (hB₀.union hB₁) hBX hcov hgB₀₁ hgBX⟩
  obtain ⟨H, hH0, hHpos⟩ := hY.exists_homotopy
  obtain ⟨h, hh⟩ := exists_continuous_eq_zero_iff_of_isClosed hB
  let FBar : C(M × unitInterval, N) := H.comp (F'.prodMk h)
  have hFBar_B : ∀ p : ↥B, FBar p.1 = gFun p := fun p ↦ by
    change H (F' p.1, h p.1) = gFun p
    rw [(hh p.1).mpr p.2, hH0]; exact congrFun (congrArg DFunLike.coe hF') p
  have hFBar_zero : ∀ m : M, FBar (m, 0) = F₀Bar m := fun m ↦
    (hFBar_B ⟨(m, 0), Or.inl ⟨mem_univ m, Or.inl rfl⟩⟩).trans (hg_zero _ rfl)
  have hFBar_one : ∀ m : M, FBar (m, 1) = F₁Bar m := fun m ↦
    (hFBar_B ⟨(m, 1), Or.inl ⟨mem_univ m, Or.inr (mem_singleton 1)⟩⟩).trans (hg_one _ rfl)
  have hFBar_X : ∀ (x : X) (t : unitInterval), FBar (x.1, t) = (F (x, t)).1 := fun x t ↦
    (hFBar_B ⟨(x.1, t), Or.inr ⟨x.2, mem_univ t⟩⟩).trans (hg_X _ x.2)
  refine ⟨FBar, hFBar_zero, hFBar_one, hFBar_X, Set.ext fun ⟨m, t⟩ ↦ ?_⟩
  simp only [mem_preimage, mem_prod, mem_univ, and_true]
  refine ⟨fun hmY ↦ ?_, fun hmX ↦ by rw [hFBar_X ⟨m, hmX⟩ t]; exact (F (⟨m, hmX⟩, t)).2⟩
  by_contra hmX; by_cases hpB : (m, t) ∈ B
  · rcases hpB with ⟨_, h0 | h1⟩ | ⟨hx, _⟩
    · dsimp at h0; subst h0; rw [hFBar_zero m] at hmY; exact hmX (hpre₀ ▸ hmY)
    · have ht1 : t = 1 := mem_singleton_iff.mp h1
      subst ht1; rw [hFBar_one m] at hmY; exact hmX (hpre₁ ▸ hmY)
    · exact hmX hx
  · have hne : h (m, t) ≠ 0 := fun h0 ↦ hpB ((hh (m, t)).mp h0)
    exact hHpos (F' (m, t)) (h (m, t))
      (lt_of_le_of_ne (h (m, t)).2.1 fun h0 ↦ hne (Subtype.ext h0.symm)) hmY

/-- Approaching-homotopy consequence of `extend_homotopy_to_approaching_sub`. -/
theorem approachingHomotopic_of_extends_homotopy_sub {M N : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [TopologicalSpace N] {X : Set M} (hX : IsClosed X)
    (hN : IsAbsoluteRetractForMetrizable N) {Y : Set N} (hY : IsDeformationNegligible Y)
    (F : C(↥X × unitInterval, ↥Y)) {F₀Bar F₁Bar : C(M, N)}
    (hF₀ : ∀ x : X, F₀Bar x.1 = (F (x, 0)).1) (hF₁ : ∀ x : X, F₁Bar x.1 = (F (x, 1)).1)
    (hpre₀ : F₀Bar ⁻¹' Y = X) (hpre₁ : F₁Bar ⁻¹' Y = X) :
    ApproachingHomotopic (restrictComplOfPreimage F₀Bar hpre₀)
      (restrictComplOfPreimage F₁Bar hpre₁) := by
  obtain ⟨FBar, h0, h1, _, hpre⟩ :=
    extend_homotopy_to_approaching_sub hX hN hY F hF₀ hF₁ hpre₀ hpre₁
  exact ApproachingHomotopic.of_extension FBar hpre
    (fun m ↦ (h0 m.1).trans (restrictComplOfPreimage_apply_coe F₀Bar hpre₀ m).symm)
    (fun m ↦ (h1 m.1).trans (restrictComplOfPreimage_apply_coe F₁Bar hpre₁ m).symm)

/-- Closed-embedding homotopy extension to an approaching homotopy. -/
theorem extend_homotopy_to_approaching_emb {X Y M N : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace M] [MetrizableSpace M] [TopologicalSpace N]
    {iX : X → M} (hiX : Topology.IsClosedEmbedding iX) {iY : Y → N}
    (hiY : Topology.IsClosedEmbedding iY) (hN : IsAbsoluteRetractForMetrizable N)
    (hY : IsDeformationNegligible (Set.range iY)) (F : C(X × unitInterval, Y))
    {F₀Bar F₁Bar : C(M, N)} (hF₀ : ∀ x : X, F₀Bar (iX x) = iY (F (x, 0)))
    (hF₁ : ∀ x : X, F₁Bar (iX x) = iY (F (x, 1)))
    (hpre₀ : F₀Bar ⁻¹' (Set.range iY) = Set.range iX)
    (hpre₁ : F₁Bar ⁻¹' (Set.range iY) = Set.range iX) : ∃ FBar : C(M × unitInterval, N),
      (∀ m : M, FBar (m, 0) = F₀Bar m) ∧ (∀ m : M, FBar (m, 1) = F₁Bar m) ∧
      (∀ (x : X) (t : unitInterval), FBar (iX x, t) = iY (F (x, t))) ∧
      FBar ⁻¹' (Set.range iY) = (Set.range iX) ×ˢ (Set.univ : Set unitInterval) := by
  let eX : X ≃ₜ ↥(Set.range iX) := hiX.isEmbedding.toHomeomorph
  let FSub : C(↥(Set.range iX) × unitInterval, ↥(Set.range iY)) :=
    ⟨fun p ↦ ⟨iY (F (eX.symm p.1, p.2)), mem_range_self _⟩,
      (hiY.continuous.comp (F.continuous.comp
        ((eX.symm.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩
  have hF₀' : ∀ z : ↥(Set.range iX), F₀Bar z.1 = (FSub (z, 0)).1 := fun z ↦ by
    obtain ⟨x, rfl⟩ := eX.surjective z; have heX : (eX x : M) = iX x := rfl
    rw [heX]; simpa [FSub, eX.symm_apply_apply] using hF₀ x
  have hF₁' : ∀ z : ↥(Set.range iX), F₁Bar z.1 = (FSub (z, 1)).1 := fun z ↦ by
    obtain ⟨x, rfl⟩ := eX.surjective z; have heX : (eX x : M) = iX x := rfl
    rw [heX]; simpa [FSub, eX.symm_apply_apply] using hF₁ x
  obtain ⟨FBar, h0, h1, hX_eq, hpre⟩ :=
    extend_homotopy_to_approaching_sub hiX.isClosed_range hN hY FSub hF₀' hF₁' hpre₀ hpre₁
  refine ⟨FBar, h0, h1, fun x t ↦ ?_, hpre⟩
  have hx := hX_eq (eX x) t; have heX : (eX x : M) = iX x := rfl
  rw [heX] at hx; simpa [FSub, eX.symm_apply_apply] using hx

/-- Approaching-homotopy consequence of `extend_homotopy_to_approaching_emb`. -/
theorem approachingHomotopic_of_extends_homotopy_emb {X Y M N : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace M] [MetrizableSpace M] [TopologicalSpace N]
    {iX : X → M} (hiX : Topology.IsClosedEmbedding iX) {iY : Y → N}
    (hiY : Topology.IsClosedEmbedding iY) (hN : IsAbsoluteRetractForMetrizable N)
    (hY : IsDeformationNegligible (Set.range iY)) (F : C(X × unitInterval, Y))
    {F₀Bar F₁Bar : C(M, N)} (hF₀ : ∀ x : X, F₀Bar (iX x) = iY (F (x, 0)))
    (hF₁ : ∀ x : X, F₁Bar (iX x) = iY (F (x, 1)))
    (hpre₀ : F₀Bar ⁻¹' (Set.range iY) = Set.range iX)
    (hpre₁ : F₁Bar ⁻¹' (Set.range iY) = Set.range iX) :
    ApproachingHomotopic (restrictComplOfPreimage F₀Bar hpre₀)
      (restrictComplOfPreimage F₁Bar hpre₁) := by
  obtain ⟨FBar, h0, h1, _, hpre⟩ :=
    extend_homotopy_to_approaching_emb hiX hiY hN hY F hF₀ hF₁ hpre₀ hpre₁
  exact ApproachingHomotopic.of_extension FBar hpre
    (fun m ↦ (h0 m.1).trans (restrictComplOfPreimage_apply_coe F₀Bar hpre₀ m).symm)
    (fun m ↦ (h1 m.1).trans (restrictComplOfPreimage_apply_coe F₁Bar hpre₁ m).symm)

/-! ### 2. Ambient AR Embeddings, Fine Shape Representatives, and Equivalence -/

private lemma preimage_comp_eq {M N L : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace L] (gBar : C(N, L)) (fBar : C(M, N)) {X : Set M} {Y : Set N} {Z : Set L}
    (hg : gBar ⁻¹' Z = Y) (hf : fBar ⁻¹' Y = X) : (gBar.comp fBar) ⁻¹' Z = X := by
  simp [Set.preimage_comp, hg, hf]
private lemma restrictComplOfPreimage_id {M : Type*} [TopologicalSpace M] (X : Set M)
    (hpre : (ContinuousMap.id M) ⁻¹' X = X) :
    restrictComplOfPreimage (ContinuousMap.id M) hpre = ContinuousMap.id ↥(Xᶜ) := by ext m; simp
private lemma restrictComplOfPreimage_comp {M N L : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace L] {X : Set M} {Y : Set N} {Z : Set L}
    (gBar : C(N, L)) (fBar : C(M, N)) (hg : gBar ⁻¹' Z = Y) (hf : fBar ⁻¹' Y = X)
    (hgf : (gBar.comp fBar) ⁻¹' Z = X) : restrictComplOfPreimage (gBar.comp fBar) hgf =
      (restrictComplOfPreimage gBar hg).comp (restrictComplOfPreimage fBar hf) := by ext m; simp

/-- A bundled realization of a topological space `X` as a closed deformation-negligible subset of
an ambient metrizable absolute retract `M` in the same universe. -/
structure AmbientArEmbedding (X : Type u) [TopologicalSpace X] : Type (u + 1) where
  /-- The ambient metrizable absolute retract $M$. -/
  ambient : Type u
  /-- Topological structure on `ambient`. -/
  [instTop : TopologicalSpace ambient]
  /-- Metrizability of `ambient`. -/
  [instMetrizable : MetrizableSpace ambient]
  /-- Proof that `ambient` is an absolute retract for metrizable spaces. -/
  isAr : IsAbsoluteRetractForMetrizable ambient
  /-- Bundled continuous closed embedding $X \hookrightarrow M$. -/
  incl : C(X, ambient)
  /-- Proof that `incl` is a closed embedding. -/
  isClosedEmbedding_incl : Topology.IsClosedEmbedding incl
  /-- Proof that `Set.range incl` is closed and deformation-negligible in `ambient`. -/
  negligible : IsDeformationNegligible (Set.range incl)

/-- Ambient topological space instance for an `AmbientArEmbedding`. -/
scoped instance instTopologicalSpaceAmbientArEmbedding {X : Type u} [TopologicalSpace X]
    (E : AmbientArEmbedding X) : TopologicalSpace E.ambient := E.instTop

/-- Ambient metrizable space instance for an `AmbientArEmbedding`. -/
scoped instance instMetrizableSpaceAmbientArEmbedding {X : Type u} [TopologicalSpace X]
    (E : AmbientArEmbedding X) : MetrizableSpace E.ambient := E.instMetrizable

/-- Associated `ApproachingObj` `(M, Set.range incl)` of an `AmbientArEmbedding`. -/
@[expose] def AmbientArEmbedding.toApproachingObj {X : Type u} [TopologicalSpace X]
    (E : AmbientArEmbedding X) : ApproachingObj.{u} := ⟨E.ambient, Set.range E.incl, E.negligible⟩

/-- Definitional equation for `AmbientArEmbedding.toApproachingObj`. -/
theorem AmbientArEmbedding.toApproachingObj_def {X : Type u} [TopologicalSpace X]
    (E : AmbientArEmbedding X) :
    E.toApproachingObj = ⟨E.ambient, Set.range E.incl, E.negligible⟩ := by rfl

/-- The open complement $M \setminus \mathrm{range}(\mathrm{incl})$ of an `AmbientArEmbedding`. -/
abbrev AmbientArEmbedding.compl {X : Type u} [TopologicalSpace X] (E : AmbientArEmbedding X) :
    Type u := ↥((Set.range E.incl)ᶜ)

/-- The complement `E.compl` of an `AmbientArEmbedding` is an absolute retract. -/
theorem AmbientArEmbedding.isAr_compl {X : Type u} [TopologicalSpace X]
    (E : AmbientArEmbedding X) : IsAbsoluteRetractForMetrizable E.compl :=
  E.isAr.compl_of_isDeformationNegligible E.negligible

/-- Construct an `AmbientArEmbedding ↥X` from a closed deformation-negligible `X ⊆ M`. -/
@[expose] def AmbientArEmbedding.ofSubset {M : Type u} [TopologicalSpace M] [MetrizableSpace M]
    (hM : IsAbsoluteRetractForMetrizable M) {X : Set M} (hX : IsDeformationNegligible X) :
    AmbientArEmbedding ↥X where
  ambient := M; isAr := hM; incl := ⟨Subtype.val, continuous_subtype_val⟩
  isClosedEmbedding_incl := hX.isClosed.isClosedEmbedding_subtypeVal
  negligible := by simpa [Subtype.range_coe] using hX

/-- Range of the inclusion of `AmbientArEmbedding.ofSubset`. -/
@[simp] theorem AmbientArEmbedding.range_ofSubset_incl {M : Type u} [TopologicalSpace M]
    [MetrizableSpace M] (hM : IsAbsoluteRetractForMetrizable M) {X : Set M}
    (hX : IsDeformationNegligible X) :
    Set.range (AmbientArEmbedding.ofSubset hM hX).incl = X := Subtype.range_coe

/-- Every metrizable space `X : Type u` admits an additive `AmbientArEmbedding`. -/
theorem AmbientArEmbedding.exists_additive (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ E : AmbientArEmbedding X, IsAdditiveDeformationNegligible (Set.range E.incl) := by
  obtain ⟨M, tM, e, hM, he, hadd⟩ := exists_closed_embedding_additive_deformation_negligible_ar X
  let : TopologicalSpace M := tM; let : MetrizableSpace M := hM.metrizableSpace
  exact ⟨⟨M, hM, ⟨e, he.continuous⟩, he, hadd.isDeformationNegligible⟩, hadd⟩

/-- Every metrizable space `X : Type u` admits an `AmbientArEmbedding`. -/
theorem AmbientArEmbedding.exists (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    Nonempty (AmbientArEmbedding X) := let ⟨E, _⟩ := AmbientArEmbedding.exists_additive X; ⟨E⟩
private noncomputable def defaultArEmb (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    AmbientArEmbedding X := Classical.choice (AmbientArEmbedding.exists X)

/-- Every `f : C(X, Y)` extends to `fBar : C(E₁.ambient, E₂.ambient)` with exact preimage. -/
theorem AmbientArEmbedding.exists_extension_map {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (E₁ : AmbientArEmbedding X) (E₂ : AmbientArEmbedding Y) (f : C(X, Y)) :
    ∃ (fBar : C(E₁.ambient, E₂.ambient)) (_ : fBar ⁻¹' (Set.range E₂.incl) = Set.range E₁.incl),
      ∀ x : X, fBar (E₁.incl x) = E₂.incl (f x) := by
  obtain ⟨fBar, hf, hpre⟩ := extend_map_to_approaching_emb E₁.isClosedEmbedding_incl
    E₂.isClosedEmbedding_incl E₂.isAr E₂.negligible f
  exact ⟨fBar, hpre, hf⟩

/-- Between any two `AmbientArEmbedding`s of `X`, an identity-extending ambient map exists. -/
theorem AmbientArEmbedding.exists_idBar {X : Type u} [TopologicalSpace X]
    (E₁ E₂ : AmbientArEmbedding X) :
    ∃ (idBar : C(E₁.ambient, E₂.ambient)) (_ : idBar ⁻¹' (Set.range E₂.incl) = Set.range E₁.incl),
      ∀ x : X, idBar (E₁.incl x) = E₂.incl x := E₁.exists_extension_map E₂ (ContinuousMap.id X)

/-- Any two identity-extending ambient maps between `E₁ E₂ : AmbientArEmbedding X` have
approaching-homotopic restrictions to the complements. -/
theorem approachingHomotopic_comp_idBar {X : Type u} [TopologicalSpace X]
    {E₁ E₂ : AmbientArEmbedding X} {idBar₁ idBar₂ : C(E₁.ambient, E₂.ambient)}
    (hid₁ : ∀ x, idBar₁ (E₁.incl x) = E₂.incl x) (hid₂ : ∀ x, idBar₂ (E₁.incl x) = E₂.incl x)
    (hpre₁ : idBar₁ ⁻¹' (Set.range E₂.incl) = Set.range E₁.incl)
    (hpre₂ : idBar₂ ⁻¹' (Set.range E₂.incl) = Set.range E₁.incl) :
    ApproachingHomotopic (restrictComplOfPreimage idBar₁ hpre₁)
      (restrictComplOfPreimage idBar₂ hpre₂) :=
  approachingHomotopic_of_extends_homotopy_emb E₁.isClosedEmbedding_incl
    E₂.isClosedEmbedding_incl E₂.isAr E₂.negligible
    (ContinuousMap.fst : C(X × unitInterval, X)) hid₁ hid₂ hpre₁ hpre₂

/-- On `E : AmbientArEmbedding X`, any identity-extending ambient map restricts to a complement
map approaching-homotopic to `ContinuousMap.id E.compl`. -/
theorem approachingHomotopic_idBar_id {X : Type u} [TopologicalSpace X]
    {E : AmbientArEmbedding X} {idBar : C(E.ambient, E.ambient)}
    (hid : ∀ x, idBar (E.incl x) = E.incl x)
    (hpre : idBar ⁻¹' (Set.range E.incl) = Set.range E.incl) :
    ApproachingHomotopic (restrictComplOfPreimage idBar hpre) (ContinuousMap.id E.compl) := by
  have hid_pre : (ContinuousMap.id E.ambient) ⁻¹' (Set.range E.incl) = Set.range E.incl := rfl
  rw [← restrictComplOfPreimage_id (Set.range E.incl) hid_pre]
  exact approachingHomotopic_comp_idBar hid (fun _ ↦ rfl) hpre hid_pre

/-- Composing opposite identity-extending ambient maps between `E₁` and `E₂` gives a complement
map approaching-homotopic to `ContinuousMap.id E₁.compl`. -/
theorem approachingHomotopic_idBar_comp_id {X : Type u} [TopologicalSpace X]
    {E₁ E₂ : AmbientArEmbedding X}
    {idBar₁₂ : C(E₁.ambient, E₂.ambient)} {idBar₂₁ : C(E₂.ambient, E₁.ambient)}
    (hid₁₂ : ∀ x, idBar₁₂ (E₁.incl x) = E₂.incl x) (hid₂₁ : ∀ x, idBar₂₁ (E₂.incl x) = E₁.incl x)
    (hpre₁₂ : idBar₁₂ ⁻¹' (Set.range E₂.incl) = Set.range E₁.incl)
    (hpre₂₁ : idBar₂₁ ⁻¹' (Set.range E₁.incl) = Set.range E₂.incl) :
    ApproachingHomotopic
      ((restrictComplOfPreimage idBar₂₁ hpre₂₁).comp (restrictComplOfPreimage idBar₁₂ hpre₁₂))
      (ContinuousMap.id E₁.compl) := by
  have hpre_comp := preimage_comp_eq idBar₂₁ idBar₁₂ hpre₂₁ hpre₁₂
  rw [← restrictComplOfPreimage_comp idBar₂₁ idBar₁₂ hpre₂₁ hpre₁₂ hpre_comp]
  exact approachingHomotopic_idBar_id (fun x ↦ by simp [hid₁₂ x, hid₂₁ x]) hpre_comp

/-- Representative of a fine shape morphism from `X` to `Y`: ambient AR embeddings `domEmb` and
`codEmb` with an approaching map `domEmb.compl → codEmb.compl`. -/
structure FineShapeRep (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Type (u + 1) where
  /-- Ambient AR embedding of the domain space `X`. -/
  domEmb : AmbientArEmbedding X
  /-- Ambient AR embedding of the codomain space `Y`. -/
  codEmb : AmbientArEmbedding Y
  /-- Underlying continuous map between complements `domEmb.compl → codEmb.compl`. -/
  map : C(domEmb.compl, codEmb.compl)
  /-- Proof that `map` is approaching from `Set.range domEmb.incl` to `Set.range codEmb.incl`. -/
  approaching : IsApproachingMap (Set.range domEmb.incl) (Set.range codEmb.incl) map

/-- Two representatives `r₁ r₂ : FineShapeRep X Y` belong to the *same fine shape class* if there
exist identity-extending ambient maps making the complement square commute up to homotopy. -/
def SameFineShapeClass {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (r₁ r₂ : FineShapeRep X Y) : Prop :=
  ∃ (idXBar : C(r₁.domEmb.ambient, r₂.domEmb.ambient))
    (idYBar : C(r₁.codEmb.ambient, r₂.codEmb.ambient))
    (hx_pre : idXBar ⁻¹' (Set.range r₂.domEmb.incl) = Set.range r₁.domEmb.incl)
    (hy_pre : idYBar ⁻¹' (Set.range r₂.codEmb.incl) = Set.range r₁.codEmb.incl),
    (∀ x, idXBar (r₁.domEmb.incl x) = r₂.domEmb.incl x) ∧
    (∀ y, idYBar (r₁.codEmb.incl y) = r₂.codEmb.incl y) ∧
    ApproachingHomotopic ((restrictComplOfPreimage idYBar hy_pre).comp r₁.map)
      (r₂.map.comp (restrictComplOfPreimage idXBar hx_pre))

/-- Definitional equation for `SameFineShapeClass`. -/
theorem sameFineShapeClass_def {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (r₁ r₂ : FineShapeRep X Y) : SameFineShapeClass r₁ r₂ =
      ∃ (idXBar : C(r₁.domEmb.ambient, r₂.domEmb.ambient))
        (idYBar : C(r₁.codEmb.ambient, r₂.codEmb.ambient))
        (hx_pre : idXBar ⁻¹' (Set.range r₂.domEmb.incl) = Set.range r₁.domEmb.incl)
        (hy_pre : idYBar ⁻¹' (Set.range r₂.codEmb.incl) = Set.range r₁.codEmb.incl),
        (∀ x, idXBar (r₁.domEmb.incl x) = r₂.domEmb.incl x) ∧
        (∀ y, idYBar (r₁.codEmb.incl y) = r₂.codEmb.incl y) ∧
        ApproachingHomotopic ((restrictComplOfPreimage idYBar hy_pre).comp r₁.map)
          (r₂.map.comp (restrictComplOfPreimage idXBar hx_pre)) := by rfl

/-- Characterization of `SameFineShapeClass`. -/
theorem sameFineShapeClass_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (r₁ r₂ : FineShapeRep X Y) : SameFineShapeClass r₁ r₂ ↔
      ∃ (idXBar : C(r₁.domEmb.ambient, r₂.domEmb.ambient))
        (idYBar : C(r₁.codEmb.ambient, r₂.codEmb.ambient))
        (hx_pre : idXBar ⁻¹' (Set.range r₂.domEmb.incl) = Set.range r₁.domEmb.incl)
        (hy_pre : idYBar ⁻¹' (Set.range r₂.codEmb.incl) = Set.range r₁.codEmb.incl),
        (∀ x, idXBar (r₁.domEmb.incl x) = r₂.domEmb.incl x) ∧
        (∀ y, idYBar (r₁.codEmb.incl y) = r₂.codEmb.incl y) ∧
        ApproachingHomotopic ((restrictComplOfPreimage idYBar hy_pre).comp r₁.map)
          (r₂.map.comp (restrictComplOfPreimage idXBar hx_pre)) := Iff.rfl

/-- Independence of `SameFineShapeClass` from the choice of identity-extending ambient maps. -/
theorem sameFineShapeClass_iff_forall {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (r₁ r₂ : FineShapeRep X Y) : SameFineShapeClass r₁ r₂ ↔
      ∀ (idXBar : C(r₁.domEmb.ambient, r₂.domEmb.ambient))
        (idYBar : C(r₁.codEmb.ambient, r₂.codEmb.ambient))
        (hx_pre : idXBar ⁻¹' (Set.range r₂.domEmb.incl) = Set.range r₁.domEmb.incl)
        (hy_pre : idYBar ⁻¹' (Set.range r₂.codEmb.incl) = Set.range r₁.codEmb.incl),
        (∀ x, idXBar (r₁.domEmb.incl x) = r₂.domEmb.incl x) →
        (∀ y, idYBar (r₁.codEmb.incl y) = r₂.codEmb.incl y) →
        ApproachingHomotopic ((restrictComplOfPreimage idYBar hy_pre).comp r₁.map)
          (r₂.map.comp (restrictComplOfPreimage idXBar hx_pre)) := by
  refine ⟨fun ⟨idX₀, idY₀, hx₀', hy₀', hx₀, hy₀, h_hom⟩ idX idY hx' hy' hx hy ↦
    (((approachingHomotopic_comp_idBar hy hy₀ hy' hy₀').compRight r₁.approaching).trans
      h_hom).trans ((approachingHomotopic_comp_idBar hx₀ hx hx₀' hx').compLeft r₂.approaching),
    fun h_all ↦ ?_⟩
  obtain ⟨idXBar, hx_pre, hx⟩ := r₁.domEmb.exists_idBar r₂.domEmb
  obtain ⟨idYBar, hy_pre, hy⟩ := r₁.codEmb.exists_idBar r₂.codEmb
  exact ⟨idXBar, idYBar, hx_pre, hy_pre, hx, hy, h_all idXBar idYBar hx_pre hy_pre hx hy⟩

/-- Reflexivity of `SameFineShapeClass`. -/
theorem SameFineShapeClass.refl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (r : FineShapeRep X Y) : SameFineShapeClass r r := by
  have hx : (ContinuousMap.id r.domEmb.ambient) ⁻¹' (Set.range r.domEmb.incl) =
      Set.range r.domEmb.incl := rfl
  have hy : (ContinuousMap.id r.codEmb.ambient) ⁻¹' (Set.range r.codEmb.incl) =
      Set.range r.codEmb.incl := rfl
  refine ⟨ContinuousMap.id _, ContinuousMap.id _, hx, hy, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  rw [restrictComplOfPreimage_id _ hy, restrictComplOfPreimage_id _ hx]
  exact ApproachingHomotopic.refl r.approaching

/-- Symmetry of `SameFineShapeClass`. -/
theorem SameFineShapeClass.symm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {r₁ r₂ : FineShapeRep X Y} (h : SameFineShapeClass r₁ r₂) : SameFineShapeClass r₂ r₁ := by
  obtain ⟨idXBar₁₂, idYBar₁₂, hx₁₂, hy₁₂, hidX₁₂, hidY₁₂, h_hom⟩ := h
  obtain ⟨idXBar₂₁, hx₂₁, hidX₂₁⟩ := r₂.domEmb.exists_idBar r₁.domEmb
  obtain ⟨idYBar₂₁, hy₂₁, hidY₂₁⟩ := r₂.codEmb.exists_idBar r₁.codEmb
  refine ⟨idXBar₂₁, idYBar₂₁, hx₂₁, hy₂₁, hidX₂₁, hidY₂₁, ?_⟩
  let uX₁₂ := restrictComplOfPreimage idXBar₁₂ hx₁₂
  let uX₂₁ := restrictComplOfPreimage idXBar₂₁ hx₂₁
  let uY₁₂ := restrictComplOfPreimage idYBar₁₂ hy₁₂
  let uY₂₁ := restrictComplOfPreimage idYBar₂₁ hy₂₁
  have huX₂₁ := isApproachingMap_restrictComplOfPreimage idXBar₂₁ hx₂₁
  have huY₂₁ := isApproachingMap_restrictComplOfPreimage idYBar₂₁ hy₂₁
  have h1 : ApproachingHomotopic (uY₂₁.comp r₂.map)
      ((uY₂₁.comp r₂.map).comp (uX₁₂.comp uX₂₁)) := by
    simpa [ContinuousMap.comp_assoc] using
      (approachingHomotopic_idBar_comp_id hidX₂₁ hidX₁₂ hx₂₁ hx₁₂).symm.compLeft
        (huY₂₁.comp r₂.approaching)
  have h2 : ApproachingHomotopic ((uY₂₁.comp r₂.map).comp (uX₁₂.comp uX₂₁))
      ((uY₂₁.comp uY₁₂).comp (r₁.map.comp uX₂₁)) := by
    simpa [ContinuousMap.comp_assoc] using (h_hom.symm.compLeft huY₂₁).compRight huX₂₁
  have h3 : ApproachingHomotopic ((uY₂₁.comp uY₁₂).comp (r₁.map.comp uX₂₁))
      (r₁.map.comp uX₂₁) := by
    simpa [ContinuousMap.comp_assoc] using
      (approachingHomotopic_idBar_comp_id hidY₁₂ hidY₂₁ hy₁₂ hy₂₁).compRight
        (r₁.approaching.comp huX₂₁)
  exact (h1.trans h2).trans h3

/-- Transitivity of `SameFineShapeClass`. -/
theorem SameFineShapeClass.trans {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {r₁ r₂ r₃ : FineShapeRep X Y} (h₁₂ : SameFineShapeClass r₁ r₂)
    (h₂₃ : SameFineShapeClass r₂ r₃) : SameFineShapeClass r₁ r₃ := by
  obtain ⟨idX₁₂, idY₁₂, hx₁₂, hy₁₂, hidX₁₂, hidY₁₂, hhom₁₂⟩ := h₁₂
  obtain ⟨idX₂₃, idY₂₃, hx₂₃, hy₂₃, hidX₂₃, hidY₂₃, hhom₂₃⟩ := h₂₃
  have hx₁₃ := preimage_comp_eq idX₂₃ idX₁₂ hx₂₃ hx₁₂
  have hy₁₃ := preimage_comp_eq idY₂₃ idY₁₂ hy₂₃ hy₁₂
  refine ⟨idX₂₃.comp idX₁₂, idY₂₃.comp idY₁₂, hx₁₃, hy₁₃,
    fun x ↦ by simp [hidX₁₂ x, hidX₂₃ x], fun y ↦ by simp [hidY₁₂ y, hidY₂₃ y], ?_⟩
  rw [restrictComplOfPreimage_comp idY₂₃ idY₁₂ hy₂₃ hy₁₂ hy₁₃,
    restrictComplOfPreimage_comp idX₂₃ idX₁₂ hx₂₃ hx₁₂ hx₁₃, ContinuousMap.comp_assoc]
  exact (hhom₁₂.compLeft (isApproachingMap_restrictComplOfPreimage _ _)).trans
    (by simpa [ContinuousMap.comp_assoc] using
      hhom₂₃.compRight (isApproachingMap_restrictComplOfPreimage _ _))

/-- `SameFineShapeClass` is an equivalence relation on `FineShapeRep X Y`. -/
theorem equivalence_sameFineShapeClass (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Equivalence (@SameFineShapeClass X Y _ _) :=
  ⟨SameFineShapeClass.refl, SameFineShapeClass.symm, SameFineShapeClass.trans⟩

/-- On fixed ambient AR embeddings, `SameFineShapeClass` coincides with `ApproachingHomotopic`. -/
@[simp] theorem sameFineShapeClass_same_ambient_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {E_X : AmbientArEmbedding X} {E_Y : AmbientArEmbedding Y}
    {φ₁ φ₂ : C(E_X.compl, E_Y.compl)}
    (hφ₁ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ₁)
    (hφ₂ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ₂) :
    SameFineShapeClass ⟨E_X, E_Y, φ₁, hφ₁⟩ ⟨E_X, E_Y, φ₂, hφ₂⟩ ↔ ApproachingHomotopic φ₁ φ₂ := by
  have hx : (ContinuousMap.id E_X.ambient) ⁻¹' (Set.range E_X.incl) = Set.range E_X.incl := rfl
  have hy : (ContinuousMap.id E_Y.ambient) ⁻¹' (Set.range E_Y.incl) = Set.range E_Y.incl := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨ContinuousMap.id _, ContinuousMap.id _, hx, hy,
    fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩⟩
  · have h_id := (sameFineShapeClass_iff_forall ⟨E_X, E_Y, φ₁, hφ₁⟩ ⟨E_X, E_Y, φ₂, hφ₂⟩).mp h
      (ContinuousMap.id _) (ContinuousMap.id _) hx hy (fun _ ↦ rfl) fun _ ↦ rfl
    dsimp at h_id; rwa [restrictComplOfPreimage_id _ hy, restrictComplOfPreimage_id _ hx,
      ContinuousMap.id_comp, ContinuousMap.comp_id] at h_id
  · dsimp; rwa [restrictComplOfPreimage_id _ hy, restrictComplOfPreimage_id _ hx,
      ContinuousMap.id_comp, ContinuousMap.comp_id]

/-! ### 3. Fine Shape Morphisms, Arbitrary-AR Representation, Composition, and Induced Classes -/

/-- The type $[X, Y]_{fSh}$ of fine shape classes from `X` to `Y`. -/
def FineShapeHom (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : Type (u + 1) :=
  Quot (@SameFineShapeClass X Y _ _)

/-- Definitional equation for `FineShapeHom`. -/
theorem fineShapeHom_def (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    FineShapeHom X Y = Quot (@SameFineShapeClass X Y _ _) := by rfl

/-- Project a representative `r : FineShapeRep X Y` to its fine shape class `[r]`. -/
def FineShapeHom.mk {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (r : FineShapeRep X Y) : FineShapeHom X Y := Quot.mk (@SameFineShapeClass X Y _ _) r

/-- Two representatives define equal elements of `FineShapeHom X Y` iff `SameFineShapeClass`. -/
@[simp] theorem FineShapeHom.mk_eq_mk_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {r₁ r₂ : FineShapeRep X Y} :
    FineShapeHom.mk r₁ = FineShapeHom.mk r₂ ↔ SameFineShapeClass r₁ r₂ := by
  refine ⟨fun heq ↦ ?_, Quot.sound⟩
  let P : FineShapeHom X Y → Prop := Quot.lift (fun r ↦ SameFineShapeClass r₁ r)
    (fun _ _ hab ↦ propext ⟨fun h ↦ h.trans hab, fun h ↦ h.trans hab.symm⟩)
  have h₁ : P (FineShapeHom.mk r₁) := SameFineShapeClass.refl r₁
  rwa [heq] at h₁

/-- Every `c : FineShapeHom X Y` is represented by some `r : FineShapeRep X Y`. -/
theorem FineShapeHom.exists_rep {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (c : FineShapeHom X Y) : ∃ r : FineShapeRep X Y, FineShapeHom.mk r = c := Quot.exists_rep c

/-- Arbitrary-AR representation for `FineShapeRep` on any `E_X` and `E_Y`. -/
theorem exists_sameFineShapeClass_with_ambient {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (r : FineShapeRep X Y) (E_X : AmbientArEmbedding X)
    (E_Y : AmbientArEmbedding Y) : ∃ (ψ : C(E_X.compl, E_Y.compl))
      (hψ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) ψ),
      SameFineShapeClass ⟨E_X, E_Y, ψ, hψ⟩ r := by
  obtain ⟨idXBar, hx_pre, hx_id⟩ := E_X.exists_idBar r.domEmb
  obtain ⟨idYBar, hy_pre, hy_id⟩ := r.codEmb.exists_idBar E_Y
  obtain ⟨idYBar', hy_pre', hy_id'⟩ := E_Y.exists_idBar r.codEmb
  let uX := restrictComplOfPreimage idXBar hx_pre; let uY := restrictComplOfPreimage idYBar hy_pre
  have huX := isApproachingMap_restrictComplOfPreimage idXBar hx_pre
  have huY := isApproachingMap_restrictComplOfPreimage idYBar hy_pre
  refine ⟨uY.comp (r.map.comp uX), huY.comp (r.approaching.comp huX),
    idXBar, idYBar', hx_pre, hy_pre', hx_id, hy_id', ?_⟩
  simpa [ContinuousMap.comp_assoc] using (approachingHomotopic_idBar_comp_id
    hy_id hy_id' hy_pre hy_pre').compRight (r.approaching.comp huX)

/-- Arbitrary-AR representation for `FineShapeHom` on any `E_X` and `E_Y`. -/
theorem exists_rep_with_ambient {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (c : FineShapeHom X Y) (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y) :
    ∃ (φ : C(E_X.compl, E_Y.compl))
      (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ),
      FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩ = c := by
  obtain ⟨r, rfl⟩ := c.exists_rep
  obtain ⟨φ, hφ, hsame⟩ := exists_sameFineShapeClass_with_ambient r E_X E_Y
  exact ⟨φ, hφ, FineShapeHom.mk_eq_mk_iff.mpr hsame⟩

/-- Uniqueness up to `ApproachingHomotopic` of representatives on fixed ambient AR embeddings. -/
theorem rep_with_ambient_unique {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {E_X : AmbientArEmbedding X} {E_Y : AmbientArEmbedding Y} {φ₁ φ₂ : C(E_X.compl, E_Y.compl)}
    (hφ₁ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ₁)
    (hφ₂ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ₂) {c : FineShapeHom X Y}
    (hc₁ : FineShapeHom.mk ⟨E_X, E_Y, φ₁, hφ₁⟩ = c)
    (hc₂ : FineShapeHom.mk ⟨E_X, E_Y, φ₂, hφ₂⟩ = c) : ApproachingHomotopic φ₁ φ₂ :=
  (sameFineShapeClass_same_ambient_iff hφ₁ hφ₂).mp
    (FineShapeHom.mk_eq_mk_iff.mp (hc₁.trans hc₂.symm))

/-- Canonical equivalence between approaching homotopy classes on `(E_X, E_Y)` and
`FineShapeHom X Y`. -/
noncomputable def fineShapeHomEquivApproachingHomotopyHom {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y) :
    (toApproachingHomotopyCat.obj E_X.toApproachingObj ⟶
      toApproachingHomotopyCat.obj E_Y.toApproachingObj) ≃ FineShapeHom X Y := by
  classical
  let f : (toApproachingHomotopyCat.obj E_X.toApproachingObj ⟶
      toApproachingHomotopyCat.obj E_Y.toApproachingObj) → FineShapeHom X Y := fun q ↦
    let φ := (toApproachingHomotopyCat.map_surjective q).choose
    FineShapeHom.mk ⟨E_X, E_Y, φ.toContinuousMap, φ.approaching⟩
  have hf_map : ∀ ψ : E_X.toApproachingObj ⟶ E_Y.toApproachingObj,
      f (toApproachingHomotopyCat.map ψ) =
        FineShapeHom.mk ⟨E_X, E_Y, ψ.toContinuousMap, ψ.approaching⟩ := fun ψ ↦
    FineShapeHom.mk_eq_mk_iff.mpr ((sameFineShapeClass_same_ambient_iff _ _).mpr
      ((toApproachingHomotopyCat_map_eq_iff _ ψ).mp
        (toApproachingHomotopyCat.map_surjective (toApproachingHomotopyCat.map ψ)).choose_spec))
  refine Equiv.ofBijective f ⟨fun q₁ q₂ heq ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨ψ₁, rfl⟩ := toApproachingHomotopyCat.map_surjective q₁
    obtain ⟨ψ₂, rfl⟩ := toApproachingHomotopyCat.map_surjective q₂
    rw [hf_map ψ₁, hf_map ψ₂, FineShapeHom.mk_eq_mk_iff] at heq
    exact (toApproachingHomotopyCat_map_eq_iff ψ₁ ψ₂).mpr
      ((sameFineShapeClass_same_ambient_iff ψ₁.approaching ψ₂.approaching).mp heq)
  · obtain ⟨φ, hφ, rfl⟩ := exists_rep_with_ambient c E_X E_Y
    exact ⟨toApproachingHomotopyCat.map ⟨φ, hφ⟩, hf_map ⟨φ, hφ⟩⟩

/-- Action of `fineShapeHomEquivApproachingHomotopyHom` on `toApproachingHomotopyCat.map`. -/
@[simp] theorem fineShapeHomEquivApproachingHomotopyHom_map {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (ψ : E_X.toApproachingObj ⟶ E_Y.toApproachingObj) :
    fineShapeHomEquivApproachingHomotopyHom E_X E_Y (toApproachingHomotopyCat.map ψ) =
      FineShapeHom.mk ⟨E_X, E_Y, ψ.toContinuousMap, ψ.approaching⟩ :=
  FineShapeHom.mk_eq_mk_iff.mpr ((sameFineShapeClass_same_ambient_iff _ _).mpr
    ((toApproachingHomotopyCat_map_eq_iff _ ψ).mp
      (toApproachingHomotopyCat.map_surjective (toApproachingHomotopyCat.map ψ)).choose_spec))

/-- For metrizable spaces `X, Y : Type u`, `FineShapeHom X Y : Type (u + 1)` is `u`-small. -/
instance instSmallFineShapeHom (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] : Small.{u} (FineShapeHom X Y) :=
  ⟨_, ⟨(fineShapeHomEquivApproachingHomotopyHom (defaultArEmb X) (defaultArEmb Y)).symm⟩⟩

/-- Compatibility of `SameFineShapeClass` with composition across shared intermediate ARs. -/
theorem sameFineShapeClass_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {E_X E_X' : AmbientArEmbedding X} {E_Y E_Y' : AmbientArEmbedding Y}
    {E_Z E_Z' : AmbientArEmbedding Z} {φ : C(E_X.compl, E_Y.compl)} {φ' : C(E_X'.compl, E_Y'.compl)}
    {ψ : C(E_Y.compl, E_Z.compl)} {ψ' : C(E_Y'.compl, E_Z'.compl)}
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (hφ' : IsApproachingMap (Set.range E_X'.incl) (Set.range E_Y'.incl) φ')
    (hψ : IsApproachingMap (Set.range E_Y.incl) (Set.range E_Z.incl) ψ)
    (hψ' : IsApproachingMap (Set.range E_Y'.incl) (Set.range E_Z'.incl) ψ')
    (h₁ : SameFineShapeClass ⟨E_X, E_Y, φ, hφ⟩ ⟨E_X', E_Y', φ', hφ'⟩)
    (h₂ : SameFineShapeClass ⟨E_Y, E_Z, ψ, hψ⟩ ⟨E_Y', E_Z', ψ', hψ'⟩) :
    SameFineShapeClass ⟨E_X, E_Z, ψ.comp φ, hψ.comp hφ⟩
      ⟨E_X', E_Z', ψ'.comp φ', hψ'.comp hφ'⟩ := by
  obtain ⟨idXBar, hx_pre, hx_id⟩ := E_X.exists_idBar E_X'
  obtain ⟨idYBar, hy_pre, hy_id⟩ := E_Y.exists_idBar E_Y'
  obtain ⟨idZBar, hz_pre, hz_id⟩ := E_Z.exists_idBar E_Z'
  have hhom₁ := (sameFineShapeClass_iff_forall _ _).mp h₁ idXBar idYBar hx_pre hy_pre hx_id hy_id
  have hhom₂ := (sameFineShapeClass_iff_forall _ _).mp h₂ idYBar idZBar hy_pre hz_pre hy_id hz_id
  refine ⟨idXBar, idZBar, hx_pre, hz_pre, hx_id, hz_id, ?_⟩
  exact (by rw [← ContinuousMap.comp_assoc]; exact hhom₂.compRight hφ :
    ApproachingHomotopic ((restrictComplOfPreimage idZBar hz_pre).comp (ψ.comp φ))
      ((ψ'.comp (restrictComplOfPreimage idYBar hy_pre)).comp φ)).trans
    (by rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]; exact hhom₁.compLeft hψ')

/-- Fine shape classes compose equivalently via transporting either representative to a shared
intermediate AR. -/
theorem fSh_composable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (r₁ : FineShapeRep X Y) (r₂ : FineShapeRep Y Z)
    {φ' : C(r₁.domEmb.compl, r₂.domEmb.compl)}
    (hφ' : IsApproachingMap (Set.range r₁.domEmb.incl) (Set.range r₂.domEmb.incl) φ')
    (hsame₁ : SameFineShapeClass ⟨r₁.domEmb, r₂.domEmb, φ', hφ'⟩ r₁)
    {ψ' : C(r₁.codEmb.compl, r₂.codEmb.compl)}
    (hψ' : IsApproachingMap (Set.range r₁.codEmb.incl) (Set.range r₂.codEmb.incl) ψ')
    (hsame₂ : SameFineShapeClass ⟨r₁.codEmb, r₂.codEmb, ψ', hψ'⟩ r₂) :
    SameFineShapeClass ⟨r₁.domEmb, r₂.codEmb, r₂.map.comp φ', r₂.approaching.comp hφ'⟩
      ⟨r₁.domEmb, r₂.codEmb, ψ'.comp r₁.map, hψ'.comp r₁.approaching⟩ :=
  sameFineShapeClass_comp hφ' r₁.approaching r₂.approaching hψ' hsame₁ hsame₂.symm

private noncomputable def compRepAux {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (r₂ : FineShapeRep Y Z) (r₁ : FineShapeRep X Y) : FineShapeHom X Z := by
  classical
  let hex := exists_sameFineShapeClass_with_ambient r₁ r₁.domEmb r₂.domEmb
  exact FineShapeHom.mk
    ⟨r₁.domEmb, r₂.codEmb, r₂.map.comp hex.choose, r₂.approaching.comp hex.choose_spec.choose⟩
private lemma compRepAux_eq_of_same_mid {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {r₂ : FineShapeRep Y Z} {r₁ : FineShapeRep X Y}
    {E_X : AmbientArEmbedding X} {E_Y : AmbientArEmbedding Y} {E_Z : AmbientArEmbedding Z}
    {φ : C(E_X.compl, E_Y.compl)} {ψ : C(E_Y.compl, E_Z.compl)}
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (hψ : IsApproachingMap (Set.range E_Y.incl) (Set.range E_Z.incl) ψ)
    (h₁ : SameFineShapeClass r₁ ⟨E_X, E_Y, φ, hφ⟩)
    (h₂ : SameFineShapeClass r₂ ⟨E_Y, E_Z, ψ, hψ⟩) :
    compRepAux r₂ r₁ = FineShapeHom.mk ⟨E_X, E_Z, ψ.comp φ, hψ.comp hφ⟩ := by
  let hex := exists_sameFineShapeClass_with_ambient r₁ r₁.domEmb r₂.domEmb
  exact FineShapeHom.mk_eq_mk_iff.mpr (sameFineShapeClass_comp hex.choose_spec.choose hφ
    r₂.approaching hψ (hex.choose_spec.choose_spec.trans h₁) h₂)

/-- Composition of fine shape classes `c₂ : FineShapeHom Y Z` and `c₁ : FineShapeHom X Y`. -/
noncomputable def FineShapeHom.comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (c₂ : FineShapeHom Y Z) (c₁ : FineShapeHom X Y) : FineShapeHom X Z :=
  Quot.lift (fun r₂ ↦ Quot.lift (fun r₁ ↦ compRepAux r₂ r₁) (fun _ r₁' h₁ ↦ by
    obtain ⟨φ', hφ', hs⟩ := exists_sameFineShapeClass_with_ambient r₁' r₁'.domEmb r₂.domEmb
    exact (compRepAux_eq_of_same_mid hφ' r₂.approaching (h₁.trans hs.symm)
      (SameFineShapeClass.refl r₂)).trans
      (compRepAux_eq_of_same_mid hφ' r₂.approaching hs.symm (SameFineShapeClass.refl r₂)).symm) c₁)
    (fun _ r₂' h₂ ↦ by
      obtain ⟨r₁, rfl⟩ := c₁.exists_rep
      obtain ⟨φ', hφ', hs⟩ := exists_sameFineShapeClass_with_ambient r₁ r₁.domEmb r₂'.domEmb
      exact (compRepAux_eq_of_same_mid hφ' r₂'.approaching hs.symm h₂).trans
        (compRepAux_eq_of_same_mid hφ' r₂'.approaching hs.symm
          (SameFineShapeClass.refl r₂')).symm) c₂

/-- Composing representatives sharing an intermediate `AmbientArEmbedding Y` composes maps. -/
@[simp] theorem FineShapeHom.comp_mk_same_mid {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {E_X : AmbientArEmbedding X}
    {E_Y : AmbientArEmbedding Y} {E_Z : AmbientArEmbedding Z} {φ : C(E_X.compl, E_Y.compl)}
    {ψ : C(E_Y.compl, E_Z.compl)}
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (hψ : IsApproachingMap (Set.range E_Y.incl) (Set.range E_Z.incl) ψ) :
    FineShapeHom.comp (FineShapeHom.mk ⟨E_Y, E_Z, ψ, hψ⟩) (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) =
      FineShapeHom.mk ⟨E_X, E_Z, ψ.comp φ, hψ.comp hφ⟩ :=
  compRepAux_eq_of_same_mid hφ hψ (SameFineShapeClass.refl _) (SameFineShapeClass.refl _)

/-- Associativity of `FineShapeHom.comp`. -/
theorem FineShapeHom.comp_assoc {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] (c₃ : FineShapeHom Z W) (c₂ : FineShapeHom Y Z)
    (c₁ : FineShapeHom X Y) : FineShapeHom.comp (FineShapeHom.comp c₃ c₂) c₁ =
      FineShapeHom.comp c₃ (FineShapeHom.comp c₂ c₁) := by
  obtain ⟨⟨E_X, E_Y, φ, hφ⟩, rfl⟩ := c₁.exists_rep
  obtain ⟨⟨_, E_Z, _, _⟩, _⟩ := c₂.exists_rep; obtain ⟨⟨_, E_W, _, _⟩, _⟩ := c₃.exists_rep
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep_with_ambient c₂ E_Y E_Z
  obtain ⟨χ, hχ, rfl⟩ := exists_rep_with_ambient c₃ E_Z E_W
  simp [FineShapeHom.comp_mk_same_mid, ContinuousMap.comp_assoc]

/-- Representatives extending homotopic maps `X → Y` belong to the same fine shape class. -/
theorem sameFineShapeClass_of_extends_homotopy {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (F : C(X × unitInterval, Y)) {r₁ r₂ : FineShapeRep X Y}
    {fBar₁ : C(r₁.domEmb.ambient, r₁.codEmb.ambient)}
    {fBar₂ : C(r₂.domEmb.ambient, r₂.codEmb.ambient)}
    (hf₁ : ∀ x, fBar₁ (r₁.domEmb.incl x) = r₁.codEmb.incl (F (x, 0)))
    (hf₂ : ∀ x, fBar₂ (r₂.domEmb.incl x) = r₂.codEmb.incl (F (x, 1)))
    (hφ₁ : ∀ m, fBar₁ m.1 = (r₁.map m).1) (hφ₂ : ∀ m, fBar₂ m.1 = (r₂.map m).1)
    (hpre₁ : fBar₁ ⁻¹' (Set.range r₁.codEmb.incl) = Set.range r₁.domEmb.incl)
    (hpre₂ : fBar₂ ⁻¹' (Set.range r₂.codEmb.incl) = Set.range r₂.domEmb.incl) :
    SameFineShapeClass r₁ r₂ := by
  obtain ⟨idXBar, hx_pre, hx_id⟩ := r₁.domEmb.exists_idBar r₂.domEmb
  obtain ⟨idYBar, hy_pre, hy_id⟩ := r₁.codEmb.exists_idBar r₂.codEmb
  refine ⟨idXBar, idYBar, hx_pre, hy_pre, hx_id, hy_id, ?_⟩
  have hG₀_pre := preimage_comp_eq idYBar fBar₁ hy_pre hpre₁
  have hG₁_pre := preimage_comp_eq fBar₂ idXBar hpre₂ hx_pre
  have hhom := approachingHomotopic_of_extends_homotopy_emb r₁.domEmb.isClosedEmbedding_incl
    r₂.codEmb.isClosedEmbedding_incl r₂.codEmb.isAr r₂.codEmb.negligible F
    (fun x ↦ by simp [hf₁ x, hy_id (F (x, 0))])
    (fun x ↦ by simp [hx_id x, hf₂ x]) hG₀_pre hG₁_pre
  have hL : restrictComplOfPreimage (idYBar.comp fBar₁) hG₀_pre =
      (restrictComplOfPreimage idYBar hy_pre).comp r₁.map := by ext m; simp [hφ₁ m]
  have hR : restrictComplOfPreimage (fBar₂.comp idXBar) hG₁_pre =
      r₂.map.comp (restrictComplOfPreimage idXBar hx_pre) := by
    ext m; simpa using hφ₂ (restrictComplOfPreimage idXBar hx_pre m)
  rwa [hL, hR] at hhom

/-- The fine shape class $[f]_{fSh} \in [X, Y]_{fSh}$ induced by `f : C(X, Y)`. -/
noncomputable def inducedFineShape {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) : FineShapeHom X Y :=
  let hex := (defaultArEmb X).exists_extension_map (defaultArEmb Y) f
  FineShapeHom.mk ⟨defaultArEmb X, defaultArEmb Y,
    restrictComplOfPreimage hex.choose hex.choose_spec.choose,
    isApproachingMap_restrictComplOfPreimage hex.choose hex.choose_spec.choose⟩

/-- Any representative `r` extending `f : C(X, Y)` represents `inducedFineShape f`. -/
theorem FineShapeHom.mk_eq_inducedFineShape {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y))
    (r : FineShapeRep X Y) {fBar : C(r.domEmb.ambient, r.codEmb.ambient)}
    (hf : ∀ x, fBar (r.domEmb.incl x) = r.codEmb.incl (f x)) (hφ : ∀ m, fBar m.1 = (r.map m).1)
    (hpre : fBar ⁻¹' (Set.range r.codEmb.incl) = Set.range r.domEmb.incl) :
    FineShapeHom.mk r = inducedFineShape f := by
  let hex := (defaultArEmb X).exists_extension_map (defaultArEmb Y) f
  exact FineShapeHom.mk_eq_mk_iff.mpr (sameFineShapeClass_of_extends_homotopy
    (f.comp ContinuousMap.fst) hf hex.choose_spec.choose_spec hφ
    (fun m ↦ (restrictComplOfPreimage_apply_coe _ _ m).symm) hpre hex.choose_spec.choose)

/-- Specialization of `FineShapeHom.mk_eq_inducedFineShape` to `restrictComplOfPreimage fBar`. -/
theorem inducedFineShape_eq_mk_of_extends {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) (E_X : AmbientArEmbedding X)
    (E_Y : AmbientArEmbedding Y) (fBar : C(E_X.ambient, E_Y.ambient))
    (hf : ∀ x, fBar (E_X.incl x) = E_Y.incl (f x))
    (hpre : fBar ⁻¹' (Set.range E_Y.incl) = Set.range E_X.incl) :
    inducedFineShape f = FineShapeHom.mk ⟨E_X, E_Y, restrictComplOfPreimage fBar hpre,
      isApproachingMap_restrictComplOfPreimage fBar hpre⟩ :=
  (FineShapeHom.mk_eq_inducedFineShape f _ hf
    (fun m ↦ (restrictComplOfPreimage_apply_coe fBar hpre m).symm) hpre).symm

/-- Homotopic continuous maps between metrizable spaces induce the same fine shape class. -/
theorem inducedFineShape_eq_of_homotopic {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {f₀ f₁ : C(X, Y)}
    (h : ContinuousMap.Homotopic f₀ f₁) : inducedFineShape f₀ = inducedFineShape f₁ := by
  obtain ⟨fBar₀, hpre₀, hf₀⟩ := (defaultArEmb X).exists_extension_map (defaultArEmb Y) f₀
  obtain ⟨fBar₁, hpre₁, hf₁⟩ := (defaultArEmb X).exists_extension_map (defaultArEmb Y) f₁
  rw [inducedFineShape_eq_mk_of_extends f₀ _ _ fBar₀ hf₀ hpre₀,
    inducedFineShape_eq_mk_of_extends f₁ _ _ fBar₁ hf₁ hpre₁, FineShapeHom.mk_eq_mk_iff]
  obtain ⟨H⟩ := h; let F : C(X × unitInterval, Y) :=
    H.toContinuousMap.comp (Homeomorph.prodComm X unitInterval : C(X × unitInterval, _))
  exact sameFineShapeClass_of_extends_homotopy F (fun x ↦ by simpa [F] using hf₀ x)
    (fun x ↦ by simpa [F] using hf₁ x) (fun m ↦ (restrictComplOfPreimage_apply_coe _ _ m).symm)
    (fun m ↦ (restrictComplOfPreimage_apply_coe _ _ m).symm) hpre₀ hpre₁

/-- The identity fine shape morphism $[id_X]_{fSh}$ on a metrizable space `X`. -/
noncomputable def FineShapeHom.id (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    FineShapeHom X X := inducedFineShape (ContinuousMap.id X)

/-- Definitional equation for `FineShapeHom.id`. -/
theorem FineShapeHom.id_def (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    FineShapeHom.id X = inducedFineShape (ContinuousMap.id X) := by rfl

/-- The fine shape class induced by `ContinuousMap.id X` is `FineShapeHom.id X`. -/
@[simp] theorem inducedFineShape_id (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    inducedFineShape (ContinuousMap.id X) = FineShapeHom.id X := by rfl

/-- On any `E_X : AmbientArEmbedding X`, `ContinuousMap.id E_X.compl` represents `id`. -/
@[simp] theorem FineShapeHom.mk_id_compl {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    (E_X : AmbientArEmbedding X) : FineShapeHom.mk ⟨E_X, E_X, ContinuousMap.id E_X.compl,
      isApproachingMap_id (Set.range E_X.incl)⟩ = FineShapeHom.id X :=
  FineShapeHom.mk_eq_inducedFineShape (ContinuousMap.id X) _
    (fBar := ContinuousMap.id E_X.ambient) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- Right identity law for `FineShapeHom.comp`. -/
@[simp] theorem FineShapeHom.comp_id {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] (c : FineShapeHom X Y) : FineShapeHom.comp c (FineShapeHom.id X) = c := by
  obtain ⟨⟨E_X, E_Y, φ, hφ⟩, rfl⟩ := c.exists_rep
  rw [← FineShapeHom.mk_id_compl E_X, FineShapeHom.comp_mk_same_mid]; rfl

/-- Left identity law for `FineShapeHom.comp`. -/
@[simp] theorem FineShapeHom.id_comp {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace Y] (c : FineShapeHom X Y) : FineShapeHom.comp (FineShapeHom.id Y) c = c := by
  obtain ⟨⟨E_X, E_Y, φ, hφ⟩, rfl⟩ := c.exists_rep
  rw [← FineShapeHom.mk_id_compl E_Y, FineShapeHom.comp_mk_same_mid]; rfl

/-- Composition of continuous maps induces composition of their fine shape classes. -/
@[simp] theorem inducedFineShape_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    inducedFineShape (g.comp f) = FineShapeHom.comp (inducedFineShape g) (inducedFineShape f) := by
  obtain ⟨fBar, hpre_f, hf⟩ := (defaultArEmb X).exists_extension_map (defaultArEmb Y) f
  obtain ⟨gBar, hpre_g, hg⟩ := (defaultArEmb Y).exists_extension_map (defaultArEmb Z) g
  have hpre_gf := preimage_comp_eq gBar fBar hpre_g hpre_f
  have hgf : ∀ x : X, (gBar.comp fBar) ((defaultArEmb X).incl x) =
      (defaultArEmb Z).incl ((g.comp f) x) := fun x ↦ by simp [hf x, hg (f x)]
  rw [inducedFineShape_eq_mk_of_extends f _ _ fBar hf hpre_f,
    inducedFineShape_eq_mk_of_extends g _ _ gBar hg hpre_g,
    inducedFineShape_eq_mk_of_extends (g.comp f) _ _ (gBar.comp fBar) hgf hpre_gf,
    FineShapeHom.comp_mk_same_mid, FineShapeHom.mk_eq_mk_iff, sameFineShapeClass_same_ambient_iff,
    restrictComplOfPreimage_comp gBar fBar hpre_g hpre_f hpre_gf]
  exact ApproachingHomotopic.refl ((isApproachingMap_restrictComplOfPreimage gBar hpre_g).comp
    (isApproachingMap_restrictComplOfPreimage fBar hpre_f))

/-! ### 4. The Fine Shape Category $\mathrm{fSh(M)}$ and Fine Shape Equivalences -/

/-- Reducible packaging of a metrizable space `X : Type u` as an object of `MetrizableCat`. -/
abbrev MetrizableCat.mkObj (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    MetrizableCat.{u} := ⟨TopCat.of X, (isMetrizableTopObj_iff (TopCat.of X)).mpr inferInstance⟩

/-- Bundle `f : C(X, Y)` between metrizable spaces as a morphism in `MetrizableCat`. -/
abbrev MetrizableCat.mkHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) :
    MetrizableCat.mkObj X ⟶ MetrizableCat.mkObj Y := MetrizableCat.ofHom f
private lemma MetrizableCat.mkHom_id (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    MetrizableCat.mkHom (ContinuousMap.id X) = 𝟙 (MetrizableCat.mkObj X) :=
  MetrizableCat.ofHom_id (MetrizableCat.mkObj X)
private lemma MetrizableCat.mkHom_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    MetrizableCat.mkHom (g.comp f) = MetrizableCat.mkHom f ≫ MetrizableCat.mkHom g :=
  MetrizableCat.ofHom_comp (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
    (Z := MetrizableCat.mkObj Z) f g

/-- The *fine shape category* $\mathrm{fSh(M)}$ of metrizable spaces and fine shape classes. -/
structure FineShapeCat : Type (u + 1) where
  /-- Underlying object in `MetrizableCat`. -/
  as : MetrizableCat.{u}

/-- Underlying `TopCat` object of `X : FineShapeCat`. -/
abbrev FineShapeCat.obj (X : FineShapeCat.{u}) : TopCat.{u} := X.as.obj

/-- Every object of `FineShapeCat` carries a `MetrizableSpace` instance on its underlying space. -/
instance instMetrizableSpaceFineShapeCatObj (X : FineShapeCat.{u}) :
    MetrizableSpace (X.obj : Type u) := inferInstance

/-- Bundle a metrizable space `X : Type u` as an object of `FineShapeCat`. -/
@[expose] def FineShapeCat.of (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    FineShapeCat.{u} := ⟨MetrizableCat.mkObj X⟩

/-- Category structure on `FineShapeCat` ($\mathrm{fSh(M)}$). -/
noncomputable instance instCategoryFineShapeCat : Category.{u + 1} FineShapeCat.{u} where
  Hom X Y := FineShapeHom X.obj Y.obj; id X := FineShapeHom.id X.obj
  comp f g := FineShapeHom.comp g f; id_comp f := FineShapeHom.comp_id f
  comp_id f := FineShapeHom.id_comp f; assoc f g h := (FineShapeHom.comp_assoc h g f).symm

/-- `FineShapeCat.{u}` is locally `u`-small. -/
instance instLocallySmallFineShapeCat : LocallySmall.{u} FineShapeCat.{u} where
  hom_small X Y := instSmallFineShapeHom X.obj Y.obj

/-- Identity morphism in `FineShapeCat` equals `FineShapeHom.id`. -/
theorem FineShapeCat.id_eq (X : FineShapeCat.{u}) : (𝟙 X : X ⟶ X) = FineShapeHom.id X.obj := by rfl

/-- Categorical composition in `FineShapeCat` equals `FineShapeHom.comp`. -/
theorem FineShapeCat.comp_eq {X Y Z : FineShapeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = FineShapeHom.comp g f := by rfl

/-- Canonical functor $\mathrm{M} \to \mathrm{fSh(M)}$ sending `f` to `[f]_{fSh}`. -/
@[expose] noncomputable def toFineShape : MetrizableCat.{u} ⥤ FineShapeCat.{u} where
  obj X := ⟨X⟩; map f := inducedFineShape f.hom.hom; map_id X := inducedFineShape_id X.obj
  map_comp f g := inducedFineShape_comp f.hom.hom g.hom.hom

/-- Morphism action of `toFineShape`. -/
theorem toFineShape_map {X Y : MetrizableCat.{u}} (f : X ⟶ Y) :
    toFineShape.map f = inducedFineShape f.hom.hom := by rfl
private lemma toFineShape_map_mkHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) :
    toFineShape.map (MetrizableCat.mkHom f) = inducedFineShape f := by
  rw [toFineShape_map, MetrizableCat.ofHom_hom_hom]

/-- Induced functor $\mathrm{hM} \to \mathrm{fSh(M)}$ sending `[f]` to `[f]_{fSh}`. -/
noncomputable def homotopyToFineShape : MetrizableHomotopyCat.{u} ⥤ FineShapeCat.{u} :=
  CategoryTheory.Quotient.lift metrizableHomotopyRel.{u} toFineShape
    (fun _ _ _ _ h ↦ inducedFineShape_eq_of_homotopic ((metrizableHomotopyRel_iff _ _).mp h))

/-- Definitional equation for `homotopyToFineShape`. -/
theorem homotopyToFineShape_def : homotopyToFineShape.{u} =
    CategoryTheory.Quotient.lift metrizableHomotopyRel.{u} toFineShape
      (fun _ _ _ _ h ↦ inducedFineShape_eq_of_homotopic ((metrizableHomotopyRel_iff _ _).mp h)) :=
  by rfl

/-- Factorization identity `toHomotopyCat ⋙ homotopyToFineShape = toFineShape`. -/
@[simp] theorem toHomotopyCat_comp_homotopyToFineShape :
    toHomotopyCat.{u} ⋙ homotopyToFineShape.{u} = toFineShape.{u} := by
  rw [toHomotopyCat_def, homotopyToFineShape_def]
  exact CategoryTheory.Quotient.lift_spec metrizableHomotopyRel.{u} toFineShape _

/-- The functor `homotopyToFineShape` is bijective on objects. -/
theorem bijective_homotopyToFineShape_obj : Function.Bijective (homotopyToFineShape.{u}.obj) :=
  ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg (fun Z : FineShapeCat.{u} ↦ (⟨Z.as⟩ : MetrizableHomotopyCat.{u})) h,
   fun ⟨X⟩ ↦ ⟨⟨X⟩, rfl⟩⟩

/-- A map `f : C(X, Y)` is a *fine shape equivalence* if `[f]_{fSh}` is an isomorphism. -/
def IsFineShapeEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) : Prop :=
  IsIso (toFineShape.map (MetrizableCat.mkHom f))

/-- Definitional equation for `IsFineShapeEquiv`. -/
theorem isFineShapeEquiv_def {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) :
    IsFineShapeEquiv f = IsIso (toFineShape.map (MetrizableCat.mkHom f)) := by rfl

/-- Categorical `IsIso` characterization of `IsFineShapeEquiv`. -/
theorem isFineShapeEquiv_iff_isIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) :
    IsFineShapeEquiv f ↔ IsIso (toFineShape.map (MetrizableCat.mkHom f)) := Iff.rfl

/-- Explicit inverse characterization of `IsFineShapeEquiv` in terms of `FineShapeHom`. -/
theorem isFineShapeEquiv_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) : IsFineShapeEquiv f ↔
      ∃ g : FineShapeHom Y X, FineShapeHom.comp g (inducedFineShape f) = FineShapeHom.id X ∧
        FineShapeHom.comp (inducedFineShape f) g = FineShapeHom.id Y := by
  rw [isFineShapeEquiv_iff_isIso]; refine ⟨fun h ↦ ?_, fun ⟨g, hg₁, hg₂⟩ ↦ ?_⟩
  · obtain ⟨g, hg₁, hg₂⟩ := h.out
    rw [FineShapeCat.comp_eq, FineShapeCat.id_eq, toFineShape_map_mkHom] at hg₁ hg₂
    exact ⟨g, hg₁, hg₂⟩
  · let g' : toFineShape.obj (MetrizableCat.mkObj Y) ⟶ toFineShape.obj (MetrizableCat.mkObj X) := g
    refine ⟨⟨g', ?_, ?_⟩⟩ <;>
      rw [FineShapeCat.comp_eq, FineShapeCat.id_eq, toFineShape_map_mkHom] <;> assumption

/-- `toFineShape.map f` is an isomorphism in `FineShapeCat` iff `IsFineShapeEquiv f.hom.hom`. -/
@[simp] theorem isIso_toFineShape_map_iff {X Y : MetrizableCat.{u}} (f : X ⟶ Y) :
    IsIso (toFineShape.map f) ↔ IsFineShapeEquiv f.hom.hom := by
  rw [isFineShapeEquiv_iff]; refine ⟨fun h ↦ ?_, fun ⟨g, hg₁, hg₂⟩ ↦ ?_⟩
  · obtain ⟨g, hg₁, hg₂⟩ := h.out
    rw [FineShapeCat.comp_eq, FineShapeCat.id_eq, toFineShape_map] at hg₁ hg₂; exact ⟨g, hg₁, hg₂⟩
  · let g' : toFineShape.obj Y ⟶ toFineShape.obj X := g
    refine ⟨⟨g', ?_, ?_⟩⟩ <;>
      rw [FineShapeCat.comp_eq, FineShapeCat.id_eq, toFineShape_map] <;> assumption

/-- `homotopyToFineShape.map (toHomotopyCat.map f)` is an isomorphism iff `IsFineShapeEquiv`. -/
@[simp] theorem isIso_homotopyToFineShape_map_toHomotopyCat_iff {X Y : MetrizableCat.{u}}
    (f : X ⟶ Y) : IsIso (homotopyToFineShape.map (toHomotopyCat.map f)) ↔
      IsFineShapeEquiv f.hom.hom :=
  (NatIso.isIso_map_iff (eqToIso toHomotopyCat_comp_homotopyToFineShape) f).trans
    (isIso_toFineShape_map_iff f)

/-- The identity map on any metrizable space is a fine shape equivalence. -/
theorem isFineShapeEquiv_id (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    IsFineShapeEquiv (ContinuousMap.id X) := by
  rw [isFineShapeEquiv_iff_isIso, MetrizableCat.mkHom_id, toFineShape.map_id]; infer_instance

/-- `IsFineShapeEquiv` is invariant under homotopy of continuous maps. -/
theorem IsFineShapeEquiv.of_homotopic {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {f f' : C(X, Y)} (hf : IsFineShapeEquiv f)
    (h : ContinuousMap.Homotopic f f') : IsFineShapeEquiv f' := by
  rw [isFineShapeEquiv_iff_isIso] at hf ⊢
  rwa [show toFineShape.map (MetrizableCat.mkHom f') = toFineShape.map (MetrizableCat.mkHom f) by
    simp only [toFineShape_map_mkHom]; exact (inducedFineShape_eq_of_homotopic h).symm]

/-- Every isomorphism in `MetrizableHomotopyCat` induces a fine shape equivalence. -/
theorem IsFineShapeEquiv.of_isIso_toHomotopyCat {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y] {f : C(X, Y)}
    (hIso : IsIso (toHomotopyCat.map (MetrizableCat.mkHom f))) : IsFineShapeEquiv f := by
  have h := homotopyToFineShape.map_isIso (toHomotopyCat.map (MetrizableCat.mkHom f))
  rwa [isIso_homotopyToFineShape_map_toHomotopyCat_iff, MetrizableCat.ofHom_hom_hom] at h

/-- Every homotopy equivalence between metrizable spaces is a fine shape equivalence. -/
theorem IsFineShapeEquiv.of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : IsFineShapeEquiv e.toFun := by
  apply IsFineShapeEquiv.of_isIso_toHomotopyCat
  rw [isIso_toHomotopyCat_map_iff, MetrizableCat.ofHom_hom_hom]
  exact ⟨e.invFun, e.left_inv, e.right_inv⟩

/-- Every homeomorphism between metrizable spaces is a fine shape equivalence. -/
theorem IsFineShapeEquiv.of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (e : X ≃ₜ Y) : IsFineShapeEquiv (e : C(X, Y)) :=
  IsFineShapeEquiv.of_homotopyEquiv e.toHomotopyEquiv

/-- Composition of two fine shape equivalences is a fine shape equivalence. -/
theorem IsFineShapeEquiv.comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hf : IsFineShapeEquiv f) (hg : IsFineShapeEquiv g) :
    IsFineShapeEquiv (g.comp f) := by
  rw [isFineShapeEquiv_iff_isIso] at hf hg ⊢
  rw [MetrizableCat.mkHom_comp, toFineShape.map_comp]; exact IsIso.comp_isIso

/-- Left cancellation (2-out-of-3): if `f` and `g.comp f` are fine shape equivalences, so is `g`. -/
theorem IsFineShapeEquiv.of_comp_left {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hf : IsFineShapeEquiv f) (hgf : IsFineShapeEquiv (g.comp f)) :
    IsFineShapeEquiv g := by
  rw [isFineShapeEquiv_iff_isIso] at hf hgf ⊢
  rw [MetrizableCat.mkHom_comp, toFineShape.map_comp] at hgf
  exact IsIso.of_isIso_comp_left (toFineShape.map (MetrizableCat.mkHom f))
    (toFineShape.map (MetrizableCat.mkHom g))

/-- Right cancellation (2-out-of-3) for fine shape equivalences. -/
theorem IsFineShapeEquiv.of_comp_right {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hg : IsFineShapeEquiv g) (hgf : IsFineShapeEquiv (g.comp f)) :
    IsFineShapeEquiv f := by
  rw [isFineShapeEquiv_iff_isIso] at hg hgf ⊢
  rw [MetrizableCat.mkHom_comp, toFineShape.map_comp] at hgf
  exact IsIso.of_isIso_comp_right (toFineShape.map (MetrizableCat.mkHom f))
    (toFineShape.map (MetrizableCat.mkHom g))

/-- Full 2-out-of-3 property for fine shape equivalences. -/
theorem fSh_eq_two_of_three {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    (IsFineShapeEquiv f → IsFineShapeEquiv g → IsFineShapeEquiv (g.comp f)) ∧
    (IsFineShapeEquiv f → IsFineShapeEquiv (g.comp f) → IsFineShapeEquiv g) ∧
    (IsFineShapeEquiv g → IsFineShapeEquiv (g.comp f) → IsFineShapeEquiv f) :=
  ⟨fun hf hg ↦ hf.comp hg, fun hf hgf ↦ hf.of_comp_left hgf, fun hg hgf ↦ hg.of_comp_right hgf⟩

/-- Fine shape equivalences are closed under retracts. -/
theorem IsFineShapeEquiv.of_retract {A B X Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace A] [MetrizableSpace B]
    [MetrizableSpace X] [MetrizableSpace Y] {g : C(A, B)} {f : C(X, Y)}
    {i : C(A, X)} {r : C(X, A)} {j : C(B, Y)} {s : C(Y, B)}
    (hri : r.comp i = ContinuousMap.id A) (hsj : s.comp j = ContinuousMap.id B)
    (hfi : f.comp i = j.comp g) (hgr : g.comp r = s.comp f)
    (hf : IsFineShapeEquiv f) : IsFineShapeEquiv g := by
  rw [isFineShapeEquiv_iff_isIso] at hf ⊢
  let m {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] [MetrizableSpace U]
      [MetrizableSpace V] (k : C(U, V)) := toFineShape.map (MetrizableCat.mkHom k)
  have hm {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
      [MetrizableSpace U] [MetrizableSpace V] [MetrizableSpace W] (a : C(U, V)) (b : C(V, W)) :
      m a ≫ m b = m (b.comp a) := by
    dsimp [m]; rw [← toFineShape.map_comp, ← MetrizableCat.mkHom_comp]
  have hid {U : Type u} [TopologicalSpace U] [MetrizableSpace U] :
      m (ContinuousMap.id U) = 𝟙 _ := by dsimp [m]; rw [MetrizableCat.mkHom_id, toFineShape.map_id]
  have : IsIso (m f) := hf
  refine ⟨⟨m j ≫ inv (m f) ≫ m r, ?_, ?_⟩⟩
  · rw [← Category.assoc (m g), hm g j, ← hfi, ← hm i f, Category.assoc, IsIso.hom_inv_id_assoc,
      hm i r, hri, hid]
  · rw [Category.assoc, Category.assoc, hm r g, hgr, ← hm f s, IsIso.inv_hom_id_assoc, hm j s,
      hsj, hid]

end Papers.arxiv_2311_11624
