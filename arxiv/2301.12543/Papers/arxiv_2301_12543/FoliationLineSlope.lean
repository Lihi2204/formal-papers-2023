module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.Foliation
public import Papers.arxiv_2301_12543.MetricCalculus

import Papers.arxiv_2301_12543.NormalizedField
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Intersection Line Bundle and Continuous Unit-Slope Function

This module establishes the 1-dimensional intersection of a trajectory-tangent rank-2 foliation
distribution with a complementary CLF span and constructs the continuous unit-slope function `β` of
Section 7 Proposition 7.2 of Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v3`
(`lyapunov.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.continuous_restrictVectorField_section`: continuity of restricted
  sections on open submanifolds.
* `Papers.arxiv_2301_12543.finrank_distribution_inf_span_eq_one`,
  `Papers.arxiv_2301_12543.unit_mem_inf_eq_or_neg`: 1-dimensional intersection line and
  sign-uniqueness of its unit vector `W(x)`.
* `Papers.arxiv_2301_12543.foliationLineUnitVector`,
  `Papers.arxiv_2301_12543.foliationLineBeta`,
  `Papers.arxiv_2301_12543.continuousOn_foliationLineBeta`: canonical unit generator `W(x)` and
  its continuous scalar PDE slope `β(x) = (1 / 2) (𝓛_F g)_x(W(x), W(x))` on `U`.

## Source correspondence

* Section 7, Proposition 7.2 (lines 1460–1530 of `arXiv:2301.12543v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle CovariantDerivative Filter Function MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Intersection line and continuous unit-slope function `β` -/

section IntersectionLineAndBeta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Restricting a continuous section on an open set `U` to `TangentBundle I U` yields a continuous
section on `U`. -/
theorem continuous_restrictVectorField_section [IsManifold I 1 X] {U : TopologicalSpace.Opens X}
    {v : (x : X) → TangentSpace I x}
    (hv : ContinuousOn (fun x : X ↦ (⟨x, v x⟩ : TangentBundle I X)) (U : Set X)) :
    Continuous (fun x : U ↦ (⟨x, restrictVectorField U v x⟩ : TangentBundle I U)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : X → Type _) (x : X)
  rw [← continuousWithinAt_univ,
    FiberBundle.continuousWithinAt_section (F := E) (E := (TangentSpace I : U → Type _))]
  have hv_triv : ContinuousAt (fun y : U ↦ (eM ⟨(y : X), v (y : X)⟩).2) x := by
    have hv_within := (FiberBundle.continuousWithinAt_section (F := E)
      (E := (TangentSpace I : X → Type _))).mp (hv x.1 x.2)
    have hcomp : ContinuousWithinAt
        ((fun z : X ↦ (eM ⟨z, v z⟩).2) ∘ (Subtype.val : U → X)) univ x :=
      hv_within.comp continuousAt_subtype_val.continuousWithinAt (fun y _ ↦ y.2)
    exact hcomp.continuousAt Filter.univ_mem
  have hev : (fun y : U ↦ (eU ⟨y, restrictVectorField U v y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ (eM ⟨(y : X), v (y : X)⟩).2 := by
    filter_upwards [eU.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x),
      continuousAt_subtype_val.eventually
        (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (x : X))),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
      with y hyU hyM hsymm
    let z : E := (eU ⟨y, restrictVectorField U v y⟩).2
    have hz_eq : eU.symmL ℝ y z = restrictVectorField U v y := by
      dsimp only [z]
      rw [← eU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU,
        eU.symmL_continuousLinearMapAt hyU]
    have hM_eq : eM.symmL ℝ (y : X) z = v (y : X) := by
      calc eM.symmL ℝ (y : X) z
          = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y z) := (hsymm z).symm
        _ = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (restrictVectorField U v y) := by
            rw [hz_eq]
        _ = v (y : X) := by
            rw [restrictVectorField_apply]
            exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).apply_symm_apply (v (y : X))
    have hz_M := congrArg (eM.continuousLinearMapAt ℝ (y : X)) hM_eq
    rw [eM.continuousLinearMapAt_symmL hyM,
      eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hyM] at hz_M
    exact hz_M
  exact (hv_triv.congr_of_eventuallyEq hev).continuousWithinAt

/-- Dimension of the intersection line `D_amb x ⊓ span (v · x)` for a rank-2 foliation `Φ`
containing `F` and a linearly independent complementary frame `(v₀, ..., v_{k-1})` in dimension
`k + 1`. -/
theorem finrank_distribution_inf_span_eq_one [FiniteDimensional ℝ E] {m : ℕ∞ω}
    [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : U) :
    Module.finrank ℝ
      ↥((Φ.distribution x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ⊓
        Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X)) :
        Submodule ℝ (TangentSpace I (x : X))) = 1 := by
  let D_amb : Submodule ℝ (TangentSpace I (x : X)) :=
    (Φ.distribution x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap
  let V_amb : Submodule ℝ (TangentSpace I (x : X)) :=
    Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X))
  have hD_dim : Module.finrank ℝ D_amb = 2 := by
    dsimp only [D_amb]
    rw [← (Submodule.equivMapOfInjective
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).injective
      (Φ.distribution x)).finrank_eq]
    exact Φ.finrank_distribution x
  have hV_li : LinearIndependent ℝ (fun i : Fin k ↦ v i (x : X)) :=
    (hli x.1 x.2).comp Fin.succ (Fin.succ_injective k)
  have hV_dim : Module.finrank ℝ V_amb = k := by
    rw [finrank_span_eq_card hV_li, Fintype.card_fin]
  have hspan_le : Submodule.span ℝ (Set.range (Fin.cons (F (x : X)) (fun i ↦ v i (x : X)))) ≤
      D_amb ⊔ V_amb := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Submodule.mem_sup_left ⟨restrictVectorField U F x, hmem x, ?_⟩
      rw [restrictVectorField_apply]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply _
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hsup_ge : k + 1 ≤ Module.finrank ℝ ↥(D_amb ⊔ V_amb) := by
    have hcard := finrank_span_eq_card (hli x.1 x.2)
    rw [Fintype.card_fin] at hcard
    exact hcard ▸ Submodule.finrank_mono hspan_le
  have hsup_le : Module.finrank ℝ ↥(D_amb ⊔ V_amb) ≤ k + 1 := by
    have hle := Submodule.finrank_le (D_amb ⊔ V_amb)
    have heq : Module.finrank ℝ (TangentSpace I (x : X)) = k + 1 := hk
    linarith
  have hsup_dim : Module.finrank ℝ ↥(D_amb ⊔ V_amb) = k + 1 := le_antisymm hsup_le hsup_ge
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq D_amb V_amb
  change Module.finrank ℝ ↥(D_amb ⊓ V_amb) = 1
  rw [hsup_dim, hD_dim, hV_dim] at hgrass
  omega

/-- Any two unit vectors in a 1-dimensional real normed subspace coincide up to sign. -/
theorem unit_mem_inf_eq_or_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Submodule ℝ V} (hL : Module.finrank ℝ L = 1) {w₁ w₂ : V} (hw₁L : w₁ ∈ L)
    (hw₂L : w₂ ∈ L) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) : w₁ = w₂ ∨ w₁ = -w₂ := by
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp hL
  obtain ⟨c₁, hc₁⟩ := hu ⟨w₁, hw₁L⟩
  obtain ⟨c₂, hc₂⟩ := hu ⟨w₂, hw₂L⟩
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0
    have hw₂_zero : w₂ = 0 := by
      have := congrArg Subtype.val hc₂
      simpa [h0] using this.symm
    rw [hw₂_zero, norm_zero] at hw₂
    exact zero_ne_one hw₂
  have hcw : w₁ = (c₁ / c₂) • w₂ := by
    have h1 : c₁ • (u : V) = w₁ := congrArg Subtype.val hc₁
    have h2 : c₂ • (u : V) = w₂ := congrArg Subtype.val hc₂
    rw [← h1, ← h2, smul_smul, div_mul_cancel₀ _ hc₂_ne]
  have habs : |c₁ / c₂| = 1 := by
    have hn := congrArg norm hcw
    rwa [norm_smul, Real.norm_eq_abs, hw₁, hw₂, mul_one, eq_comm] at hn
  rcases abs_eq zero_le_one |>.mp habs with heq | heq
  · left; simpa [heq] using hcw
  · right; simpa [heq] using hcw

section ContinuousBeta

variable [FiniteDimensional ℝ E] [RiemannianBundle (TangentSpace I : X → Type _)]

/-- Canonical unit vector `W(x)` in the 1-dimensional intersection `D_amb x ⊓ span (v · x)`. -/
noncomputable def foliationLineUnitVector {m : ℕ∞ω}
    [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2)
    {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : U) : TangentSpace I (x : X) :=
  let L : Submodule ℝ (TangentSpace I (x : X)) :=
    (Φ.distribution x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ⊓
      Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X))
  have _ : Nontrivial ↥L := Module.finrank_pos_iff.mp
    (by dsimp only [L]; rw [finrank_distribution_inf_span_eq_one Φ hk hmem hli x]; norm_num)
  let u : L := (exists_ne (0 : L)).choose
  ‖(u : TangentSpace I (x : X))‖⁻¹ • (u : TangentSpace I (x : X))

/-- Membership of `foliationLineUnitVector` in the intersection line `D_amb x ⊓ span (v · x)`. -/
theorem foliationLineUnitVector_mem {m : ℕ∞ω}
    [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2)
    {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : U) :
    foliationLineUnitVector Φ hk hmem hli x ∈
      (Φ.distribution x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ⊓
        Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X)) := by
  let L : Submodule ℝ (TangentSpace I (x : X)) :=
    (Φ.distribution x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ⊓
      Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X))
  have _ : Nontrivial ↥L := Module.finrank_pos_iff.mp
    (by dsimp only [L]; rw [finrank_distribution_inf_span_eq_one Φ hk hmem hli x]; norm_num)
  dsimp only [foliationLineUnitVector]
  exact L.smul_mem _ (exists_ne (0 : L)).choose.2

/-- Unit-norm normalization `‖foliationLineUnitVector ... x‖ = 1` on `U`. -/
theorem norm_foliationLineUnitVector {m : ℕ∞ω}
    [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2)
    {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : U) : ‖foliationLineUnitVector Φ hk hmem hli x‖ = 1 := by
  let L : Submodule ℝ (TangentSpace I (x : X)) :=
    (Φ.distribution x).map (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ⊓
      Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X))
  have _ : Nontrivial ↥L := Module.finrank_pos_iff.mp
    (by dsimp only [L]; rw [finrank_distribution_inf_span_eq_one Φ hk hmem hli x]; norm_num)
  have hu_ne : ((exists_ne (0 : L)).choose : TangentSpace I (x : X)) ≠ 0 := fun h0 ↦
    (exists_ne (0 : L)).choose_spec (Subtype.ext h0)
  dsimp only [foliationLineUnitVector]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]

variable [IsManifold I ∞ X] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]

/-- Continuous unit-slope coefficient `β(x) = (1 / 2) (𝓛_F g)_x(W(x), W(x))` on `U`. -/
noncomputable def foliationLineBeta {m : ℕ∞ω} [IsManifold I (m + 1) X]
    {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : X) : ℝ :=
  let _ := Classical.propDecidable (x ∈ (U : Set X))
  if hx : x ∈ (U : Set X) then
    (1 / 2 : ℝ) * metricLieDeriv I F x
      (foliationLineUnitVector Φ hk hmem hli ⟨x, hx⟩)
      (foliationLineUnitVector Φ hk hmem hli ⟨x, hx⟩)
  else 0

/-- Independence of `foliationLineBeta` from the sign choice of unit vector in the intersection
line. -/
theorem foliationLineBeta_eq_of_unit {m : ℕ∞ω} [IsManifold I (m + 1) X]
    {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : U) {w : TangentSpace I (x : X)}
    (hwL : w ∈ (Φ.distribution x).map
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearMap ⊓
      Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (x : X)))
    (hw : ‖w‖ = 1) :
    foliationLineBeta Φ hk hmem hli (x : X) = (1 / 2 : ℝ) * metricLieDeriv I F (x : X) w w := by
  dsimp only [foliationLineBeta]
  split_ifs with hx
  · rcases unit_mem_inf_eq_or_neg (finrank_distribution_inf_span_eq_one Φ hk hmem hli x)
      (foliationLineUnitVector_mem Φ hk hmem hli x) hwL
      (norm_foliationLineUnitVector Φ hk hmem hli x) hw with heq | hneg
    · rw [heq]
    · simp only [hneg, map_neg, neg_apply, neg_neg]
  · exact absurd x.2 hx

/-- Pointwise Hilbert–Schmidt bound `|β(x)| ≤ (1 / 2) ‖(𝓛_F g)_x‖_HS`. -/
theorem abs_foliationLineBeta_le {m : ℕ∞ω} [IsManifold I (m + 1) X]
    {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    {v : Fin k → (x : X) → TangentSpace I x}
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (x : X) :
    |foliationLineBeta Φ hk hmem hli x| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x) := by
  dsimp only [foliationLineBeta]
  split_ifs with hx
  · exact abs_half_metricLieDeriv_self_le F x (norm_foliationLineUnitVector Φ hk hmem hli ⟨x, hx⟩)
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (hilbertSchmidtNorm_nonneg _)

private lemma continuousAt_metricLieDeriv_self {F w : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) {x₀ : X}
    (hw : ContinuousAt (fun x : X ↦ (⟨x, w x⟩ : TangentBundle I X)) x₀) :
    ContinuousAt (fun x : X ↦ metricLieDeriv I F x (w x) (w x)) x₀ := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  have hF₂ : CMDiff (1 + 1) (T% F) := hF.of_le (by simp)
  have hconn : ContinuousAt
      (fun x : X ↦ TotalSpace.mk' (E →L[ℝ] E) x (leviCivitaConnection I X F x)) x₀ :=
    (contMDiffOn_leviCivitaConnection (I := I) (M := X) (n := (1 : ℕ∞ω)) (m := ∞) (k := ∞)
      isOpen_univ (by simp) (by simp) hF₂.contMDiffOn).continuousOn.continuousAt Filter.univ_mem
  have hinner : ContinuousAt (fun x : X ↦ inner ℝ (leviCivitaConnection I X F x (w x)) (w x)) x₀ :=
    (hconn.clm_bundle_apply hw).inner_bundle (F := E) hw
  refine ((continuousAt_const (y := (2 : ℝ))).mul hinner).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  linarith [half_metricLieDeriv_self_eq_inner_leviCivita I F x (w x)]

/-- Continuity of `foliationLineBeta` on the open domain `U`. -/
theorem continuousOn_foliationLineBeta {m : ℕ∞ω} [IsManifold I (m + 1) X]
    {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    {v : Fin k → (x : X) → TangentSpace I x}
    (hv_cont : ∀ i : Fin k, ContinuousOn (fun x ↦ (⟨x, v i x⟩ : TangentBundle I X)) (U : Set X))
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x))) :
    ContinuousOn (foliationLineBeta Φ hk hmem hli) (U : Set X) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  rw [U.isOpen.continuousOn_iff]
  intro x₀ hx₀U
  let x₀U : U := ⟨x₀, hx₀U⟩
  have hD1 : TauCeti.IsContMDiffDistribution I ((1 : ℕ∞) : ℕ∞ω) 2 Φ.distribution :=
    Φ.isContMDiffDistribution.of_le Φ.one_le
  obtain ⟨O_U, hO_U_open, hx₀_O, d, hd_frame⟩ :=
    TauCeti.isContMDiffDistribution_iff.mp hD1 x₀U
  let eM := trivializationAt E (TangentSpace I : X → Type _) x₀
  let eU := trivializationAt E (TangentSpace I : U → Type _) x₀U
  let fE : U → E := fun y ↦ (eM ⟨(y : X), F (y : X)⟩).2
  let vE : Fin k → U → E := fun i y ↦ (eM ⟨(y : X), v i (y : X)⟩).2
  let dE : Fin 2 → U → E := fun j y ↦
    (eM ⟨(y : X), TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d j y)⟩).2
  have hfE_cont : ContinuousAt fE x₀U := by
    have h1 := (FiberBundle.continuousAt_section (F := E)
      (E := (TangentSpace I : X → Type _)) x₀).mp (hF.continuous.continuousAt (x := x₀))
    exact ContinuousAt.comp (f := (Subtype.val : U → X)) h1 (continuousAt_subtype_val (x := x₀U))
  have hvE_cont (i : Fin k) : ContinuousAt (vE i) x₀U := by
    have hv_at : ContinuousAt (fun z : X ↦ (⟨z, v i z⟩ : TangentBundle I X)) x₀ :=
      (hv_cont i).continuousAt (U.isOpen.mem_nhds hx₀U)
    have h1 := (FiberBundle.continuousAt_section (F := E)
      (E := (TangentSpace I : X → Type _)) x₀).mp hv_at
    exact ContinuousAt.comp (f := (Subtype.val : U → X)) h1 (continuousAt_subtype_val (x := x₀U))
  have hdE_cont (j : Fin 2) : ContinuousAt (dE j) x₀U := by
    have hdj : ContinuousAt (fun y : U ↦ (⟨y, d j y⟩ : TangentBundle I U)) x₀U :=
      (hd_frame.contMDiffOn j).continuousOn.continuousAt (hO_U_open.mem_nhds hx₀_O)
    have h1 := (FiberBundle.continuousAt_section (F := E)
      (E := (TangentSpace I : U → Type _)) x₀U).mp hdj
    refine h1.congr ?_
    filter_upwards [eU.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀U),
      continuousAt_subtype_val.eventually
        (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀U]
      with y hyU hyM hsymm
    let z : E := (eU ⟨y, d j y⟩).2
    have hz_eq : eU.symmL ℝ y z = d j y := by
      dsimp only [z]
      rw [← eU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU, eU.symmL_continuousLinearMapAt hyU]
    have hM_eq : eM.symmL ℝ (y : X) z =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d j y) := by
      calc eM.symmL ℝ (y : X) z
          = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y z) := (hsymm z).symm
        _ = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d j y) := by rw [hz_eq]
    have hz_M := congrArg (eM.continuousLinearMapAt ℝ (y : X)) hM_eq
    rw [eM.continuousLinearMapAt_symmL hyM, eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hyM]
      at hz_M
    exact hz_M
  let B : U → (ℝ × (Fin k → ℝ)) →L[ℝ] E := fun y ↦
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight (fE y) +
      ∑ i : Fin k, ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).smulRight (vE i y)
  have hB_apply (y : U) (a : ℝ) (b : Fin k → ℝ) :
      B y (a, b) = a • fE y + ∑ i : Fin k, b i • vE i y := by
    simp [B]
  have hB_cont : ContinuousAt B x₀U := by
    have hterm₁ : ContinuousAt (fun y : U ↦
        (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight (fE y)) x₀U :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × (Fin k → ℝ)) E
        (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ))).continuous.continuousAt.comp hfE_cont
    have hterm₂ : ContinuousAt (fun y : U ↦
        ∑ i : Fin k, ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).smulRight (vE i y)) x₀U := by
      have hterm_each (i : Fin k) : ContinuousAt (fun y : U ↦
          ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).smulRight (vE i y)) x₀U :=
        (ContinuousLinearMap.smulRightL ℝ (ℝ × (Fin k → ℝ)) E
          ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)))).continuous.continuousAt.comp (hvE_cont i)
      suffices h : ∀ s : Finset (Fin k), ContinuousAt (fun y : U ↦ ∑ i ∈ s,
          ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).smulRight (vE i y)) x₀U from
        h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hterm_each i).add ih
    exact hterm₁.add hterm₂
  have hB_inj : Function.Injective (B x₀U) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [hB_apply] at hab
    have hx₀M : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hsym := congrArg (eM.symmL ℝ x₀) hab
    rw [map_zero, map_add, map_smul, map_sum] at hsym
    have hf_s : eM.symmL ℝ x₀ (fE x₀U) = F x₀ := by
      dsimp only [fE, x₀U]
      rw [← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₀M,
        eM.symmL_continuousLinearMapAt hx₀M]
    have hv_s (i : Fin k) : eM.symmL ℝ x₀ (vE i x₀U) = v i x₀ := by
      dsimp only [vE, x₀U]
      rw [← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₀M,
        eM.symmL_continuousLinearMapAt hx₀M]
    simp_rw [map_smul, hv_s] at hsym
    rw [hf_s] at hsym
    let basis0 : Fin (k + 1) → TangentSpace I x₀ := Fin.cons (F x₀) fun i : Fin k ↦ v i x₀
    let coeffs : Fin (k + 1) → ℝ := Fin.cons a b
    have hsum : ∑ j : Fin (k + 1), coeffs j • basis0 j = 0 := by
      dsimp only [coeffs]
      rw [Fin.sum_univ_succ]
      simp only [basis0, Fin.cons_zero, Fin.cons_succ]
      exact hsym
    have hcoeff := Fintype.linearIndependent_iff.mp (hli x₀ hx₀U) coeffs hsum
    exact Prod.ext (hcoeff 0) (funext fun i ↦ hcoeff i.succ)
  obtain ⟨L, hL_cont, hL_inv⟩ := hB_cont.exists_continuousAt_leftInverse
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hB_inj)
  let wE : U → E := fun y ↦ (L y (dE 1 y)).1 • dE 0 y - (L y (dE 0 y)).1 • dE 1 y
  have hwE_cont : ContinuousAt wE x₀U := by
    have hc0 : ContinuousAt (fun y : U ↦ (L y (dE 0 y)).1) x₀U :=
      continuous_fst.continuousAt.comp (hL_cont.clm_apply (hdE_cont 0))
    have hc1 : ContinuousAt (fun y : U ↦ (L y (dE 1 y)).1) x₀U :=
      continuous_fst.continuousAt.comp (hL_cont.clm_apply (hdE_cont 1))
    exact (hc1.smul (hdE_cont 0)).sub (hc0.smul (hdE_cont 1))
  let W_raw : (z : X) → TangentSpace I z := fun z ↦
    let _ := Classical.propDecidable (z ∈ eM.baseSet)
    let _ := Classical.propDecidable (z ∈ (U : Set X))
    if hzM : z ∈ eM.baseSet then
      if hzU : z ∈ (U : Set X) then eM.symmL ℝ z (wE ⟨z, hzU⟩) else 0
    else 0
  let W_unit : (z : X) → TangentSpace I z := fun z ↦ ‖W_raw z‖⁻¹ • W_raw z
  let W_rhs : X → E := fun z ↦
    let _ := Classical.propDecidable (z ∈ (U : Set X))
    if hzU : z ∈ (U : Set X) then wE ⟨z, hzU⟩ else 0
  have hW_raw_triv : (fun z : X ↦ (eM ⟨z, W_raw z⟩).2) =ᶠ[𝓝 x₀] W_rhs := by
    filter_upwards [eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀),
      U.isOpen.mem_nhds hx₀U] with z hzM hzU
    have h1 : W_raw z = eM.symmL ℝ z (wE ⟨z, hzU⟩) := by
      dsimp only [W_raw]; split_ifs; rfl
    have h2 : W_rhs z = wE ⟨z, hzU⟩ := by
      dsimp only [W_rhs]; split_ifs; rfl
    rw [h1, h2, ← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM,
      eM.continuousLinearMapAt_symmL hzM]
  have hW_raw_cont : ContinuousAt (fun z : X ↦ (⟨z, W_raw z⟩ : TangentBundle I X)) x₀ := by
    rw [FiberBundle.continuousAt_section (F := E) (E := (TangentSpace I : X → Type _))]
    change ContinuousAt (fun z ↦ (eM ⟨z, W_raw z⟩).2) x₀
    have hcont_rhs : ContinuousAt W_rhs x₀ :=
      ((IsOpen.isOpenEmbedding_subtypeVal U.isOpen).continuousAt_iff (x := x₀U)).mp
        (hwE_cont.congr (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_apply, W_rhs]
          split_ifs with hyU
          · rfl
          · exact absurd y.2 hyU))
    exact hcont_rhs.congr_of_eventuallyEq hW_raw_triv
  have hW_mem_D_V : ∀ᶠ z in 𝓝 x₀, ∃ hzU : z ∈ (U : Set X),
      W_raw z ≠ 0 ∧
      W_raw z ∈ (Φ.distribution ⟨z, hzU⟩).map
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, hzU⟩).toLinearMap ⊓
        Submodule.span ℝ (Set.range fun i : Fin k ↦ v i z) := by
    have hnhds_U : ∀ᶠ z : X in 𝓝 x₀,
        ∃ hzU : z ∈ (U : Set X),
          z ∈ eM.baseSet ∧
          (⟨z, hzU⟩ : U) ∈ O_U ∧
          Function.LeftInverse (L ⟨z, hzU⟩) (B ⟨z, hzU⟩) := by
      have hU_mem : (U : Set X) ∈ 𝓝 x₀ := U.isOpen.mem_nhds hx₀U
      have hM_mem : eM.baseSet ∈ 𝓝 x₀ :=
        eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
      have hO_X : (Subtype.val : U → X) '' O_U ∈ 𝓝 x₀ :=
        (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap O_U hO_U_open).mem_nhds ⟨x₀U, hx₀_O, rfl⟩
      have hL_X : (Subtype.val : U → X) '' {y : U | Function.LeftInverse (L y) (B y)} ∈ 𝓝 x₀ := by
        obtain ⟨V, hV_sub, hV_open, hx₀_V⟩ := mem_nhds_iff.mp hL_inv
        exact Filter.mem_of_superset
          ((U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV_open).mem_nhds ⟨x₀U, hx₀_V, rfl⟩)
          (Set.image_mono hV_sub)
      filter_upwards [hU_mem, hM_mem, hO_X, hL_X] with z hzU hzM hzO hzL
      obtain ⟨yO, hyO, rfl⟩ := hzO
      obtain ⟨yL, hyL, hy_eq⟩ := hzL
      have hy_eq' : yL = yO := Subtype.ext hy_eq
      exact ⟨yO.2, hzM, hyO, hy_eq' ▸ hyL⟩
    filter_upwards [hnhds_U] with z ⟨hzU, hzM, hzO, hzL⟩
    refine ⟨hzU, ?_, ?_⟩
    · let y : U := ⟨z, hzU⟩
      intro h0
      have hwE0 : wE y = 0 := by
        have h1 : eM.symmL ℝ z (wE y) = 0 := by
          have hW_z : W_raw z = eM.symmL ℝ z (wE y) := by
            dsimp only [W_raw]; split_ifs; rfl
          exact hW_z ▸ h0
        have h2 := congrArg (eM.continuousLinearMapAt ℝ z) h1
        rwa [eM.continuousLinearMapAt_symmL hzM, map_zero] at h2
      have hlin_d : (L y (dE 1 y)).1 • d 0 y - (L y (dE 0 y)).1 • d 1 y = 0 := by
        have hmap := congrArg
          (fun u ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm
            (eM.symmL ℝ z u)) hwE0
        have hd_symm (j : Fin 2) : eM.symmL ℝ z (dE j y) =
            TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d j y) := by
          dsimp only [dE]
          rw [← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM,
            eM.symmL_continuousLinearMapAt hzM]
        simp only [wE, map_sub, map_smul, map_zero, hd_symm,
          ContinuousLinearEquiv.symm_apply_apply] at hmap
        exact hmap
      have hd_li := hd_frame.linearIndependent hzO
      have hc1 : (L y (dE 1 y)).1 = 0 := by
        have hsum : ∑ j : Fin 2,
            ![(L y (dE 1 y)).1, -(L y (dE 0 y)).1] j • d j y = 0 := by
          rw [Fin.sum_univ_two]
          simpa [sub_eq_add_neg, neg_smul] using hlin_d
        exact Fintype.linearIndependent_iff.mp hd_li _ hsum 0
      have hc0 : (L y (dE 0 y)).1 = 0 := by
        have hsum : ∑ j : Fin 2,
            ![(L y (dE 1 y)).1, -(L y (dE 0 y)).1] j • d j y = 0 := by
          rw [Fin.sum_univ_two]
          simpa [sub_eq_add_neg, neg_smul] using hlin_d
        have h := Fintype.linearIndependent_iff.mp hd_li _ hsum 1
        simpa using h
      have hF_span : restrictVectorField U F y ∈ Submodule.span ℝ (Set.range (d · y)) := by
        rw [hd_frame.span_eq hzO]
        exact hmem y
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hF_span
      have hfE_comb : fE y = c 0 • dE 0 y + c 1 • dE 1 y := by
        have hc' := congrArg
          (fun u ↦ (eM ⟨z, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y u⟩).2) hc.symm
        have heq_f : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (restrictVectorField U F y) =
            F z := by
          rw [restrictVectorField_apply]
          exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).apply_symm_apply _
        rw [heq_f] at hc'
        have hsum_e : (eM ⟨z, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y
            (∑ j : Fin 2, c j • d j y)⟩).2 = c 0 • dE 0 y + c 1 • dE 1 y := by
          have hmap : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y
              (∑ j : Fin 2, c j • d j y) =
              c 0 • TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d 0 y) +
                c 1 • TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d 1 y) := by
            rw [map_sum, Fin.sum_univ_two, map_smul, map_smul]
          rw [hmap, ← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM, map_add, map_smul,
            map_smul, eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM,
            eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM]
        exact hc'.trans hsum_e
      have hL_zero : (L y (fE y)).1 = 0 := by
        rw [hfE_comb, map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
          hc0, hc1, smul_zero, smul_zero, add_zero]
      have hL_one : (L y (fE y)).1 = 1 := by
        have hBf : B y (1, 0) = fE y := by rw [hB_apply]; simp
        rw [← hBf, hzL (1, 0)]
      exact one_ne_zero (hL_one.symm.trans hL_zero)
    · let y : U := ⟨z, hzU⟩
      have hW_eq : W_raw z = eM.symmL ℝ z (wE y) := by
        dsimp only [W_raw]; split_ifs; rfl
      have hd_amb (j : Fin 2) :
          eM.symmL ℝ z (dE j y) ∈ (Φ.distribution y).map
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).toLinearMap := by
        have hdm : d j y ∈ Φ.distribution y := hd_frame.isSubbundleFrameOn.apply_mem j hzO
        refine ⟨d j y, hdm, ?_⟩
        change TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (d j y) =
          eM.symmL ℝ z (dE j y)
        dsimp only [dE]
        rw [← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM,
          eM.symmL_continuousLinearMapAt hzM]
      have hmem_D : W_raw z ∈ (Φ.distribution y).map
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).toLinearMap := by
        rw [hW_eq]
        dsimp only [wE]
        rw [map_sub, map_smul, map_smul]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hd_amb 0))
          (Submodule.smul_mem _ _ (hd_amb 1))
      have hmem_V : W_raw z ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ v i z) := by
        have htop : Submodule.span ℝ
            (Set.range (Fin.cons (F z) (fun i : Fin k ↦ v i z))) = ⊤ := by
          refine (hli z hzU).span_eq_top_of_card_eq_finrank ?_
          rw [Fintype.card_fin]
          exact hk.symm
        have hmem_top : W_raw z ∈
            Submodule.span ℝ (Set.range (Fin.cons (F z) (fun i : Fin k ↦ v i z))) := by
          rw [htop]; trivial
        obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem_top
        rw [Fin.sum_univ_succ] at hc
        have hclm : wE y = B y (c 0, fun i ↦ c i.succ) := by
          have h1 : eM.continuousLinearMapAt ℝ z (W_raw z) = wE y := by
            rw [hW_eq, eM.continuousLinearMapAt_symmL hzM]
          rw [← h1, ← hc, map_add, map_smul, map_sum, hB_apply]
          simp_rw [map_smul, eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM]
          rfl
        have hc0_eq : (L y (wE y)).1 = c 0 := by
          rw [hclm, hzL]
        have hLw0 : (L y (wE y)).1 = 0 := by
          dsimp only [wE]
          rw [map_sub, map_smul, map_smul, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst,
            smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
        have hc0 : c 0 = 0 := hc0_eq.symm.trans hLw0
        rw [← hc, hc0, zero_smul, zero_add]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨hmem_D, hmem_V⟩
  have hW_raw_ne₀ : W_raw x₀ ≠ 0 := hW_mem_D_V.self_of_nhds.2.1
  have hnorm_cont : ContinuousAt (fun z : X ↦ ‖W_raw z‖) x₀ :=
    (Real.continuous_sqrt.continuousAt.comp
      (hW_raw_cont.inner_bundle (F := E) hW_raw_cont)).congr
      (Eventually.of_forall fun z ↦ (norm_eq_sqrt_real_inner (W_raw z)).symm)
  have hW_unit_cont : ContinuousAt (fun z : X ↦ (⟨z, W_unit z⟩ : TangentBundle I X)) x₀ := by
    have hinv_cont : ContinuousAt (fun z : X ↦ ‖W_raw z‖⁻¹) x₀ :=
      hnorm_cont.inv₀ (norm_ne_zero_iff.mpr hW_raw_ne₀)
    let e0 := trivializationAt E (TangentSpace I : X → Type _) x₀
    rw [FiberBundle.continuousAt_section (F := E) (E := (TangentSpace I : X → Type _))]
    have htriv_raw := (FiberBundle.continuousAt_section (F := E)
      (E := (TangentSpace I : X → Type _)) x₀).mp hW_raw_cont
    change ContinuousAt (fun z ↦ (e0 ⟨z, W_raw z⟩).2) x₀ at htriv_raw
    change ContinuousAt (fun z ↦ (e0 ⟨z, W_unit z⟩).2) x₀
    refine (hinv_cont.fun_smul htriv_raw).congr_of_eventuallyEq ?_
    filter_upwards [e0.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)]
      with z hz
    dsimp only [W_unit]
    have hlin := e0.coe_linearMapAt_of_mem (R := ℝ) hz
    rw [← congrFun hlin (‖W_raw z‖⁻¹ • W_raw z), map_smul, congrFun hlin (W_raw z)]
  have hml_cont := continuousAt_metricLieDeriv_self hF hW_unit_cont
  have hbeta_eq : foliationLineBeta Φ hk hmem hli =ᶠ[𝓝 x₀]
      fun z : X ↦ (1 / 2 : ℝ) * metricLieDeriv I F z (W_unit z) (W_unit z) := by
    filter_upwards [hW_mem_D_V] with z ⟨hzU, hz_ne, hz_mem⟩
    have hz_norm : ‖W_unit z‖ = 1 := by
      dsimp only [W_unit]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
    have hz_unit_mem : W_unit z ∈ (Φ.distribution ⟨z, hzU⟩).map
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, hzU⟩).toLinearMap ⊓
        Submodule.span ℝ (Set.range fun i : Fin k ↦ v i z) :=
      Submodule.smul_mem _ _ hz_mem
    exact foliationLineBeta_eq_of_unit Φ hk hmem hli ⟨z, hzU⟩ hz_unit_mem hz_norm
  exact ((continuousAt_const (y := (1 / 2 : ℝ))).fun_mul hml_cont).congr_of_eventuallyEq
    hbeta_eq

end ContinuousBeta

end IntersectionLineAndBeta

end Papers.arxiv_2301_12543
