module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v2, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Papers.arxiv_2301_12543.Foliation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.LocalUniqueness
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Topology.LocallyConstant.Lindelof

/-!
# Leaf-Containment Tangency and Linearized-Flow Invariance

This module proves that any foliation on an invariant open domain `U` whose leaves contain whole
`F`-trajectories is everywhere tangent to `restrictVectorField U F`, and that any foliation
distribution containing `restrictVectorField U F` is invariant under the linearized flow of
`restrictVectorField U F`, for Section 7 Proposition 7.2 of Massimo Marino and Doriano Brogioli,
`arXiv:2301.12543v2` (`lyapunov.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.mem_distribution_of_mkQL_mfderiv_eq_zero`: flat-chart quotient
  criterion for membership in a tangent distribution.
* `Papers.arxiv_2301_12543.forall_restrictVectorField_mem_distribution_of_sameLeaf_flowOf`:
  tangency of `F` to any foliation whose leaves contain full trajectories of `F`.
* `Papers.arxiv_2301_12543.mfderiv_flowOf_mem_distribution_of_forall_mem`: invariance of the
  foliation distribution under the linearized flow of `F`.

## Source correspondence

* Section 7 (`\label{prop:geo:foliation:CLF}`, lines 1334–1356 of `arXiv:2301.12543v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

/-! ### 1. Leaf containment and linearized-flow invariance -/

section LeafAndFlowInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Flat-chart quotient characterization of membership in a tangent distribution `D y`. -/
theorem mem_distribution_of_mkQL_mfderiv_eq_zero {U : Type*} [TopologicalSpace U]
    [ChartedSpace H U] {D : (x : U) → Submodule ℝ (TangentSpace I x)}
    {Ψ : PartialEquiv U E} {W : Submodule ℝ E}
    (hflat : ∀ y ∈ Ψ.source, (D y).map (mfderiv I 𝓘(ℝ, E) Ψ y).toLinearMap = W)
    (hinj : ∀ y ∈ Ψ.source, Function.Injective (mfderiv I 𝓘(ℝ, E) Ψ y))
    {y : U} (hy : y ∈ Ψ.source) {u : TangentSpace I y} :
    W.mkQL ((mfderiv I 𝓘(ℝ, E) Ψ y u : E)) = 0 ↔ u ∈ D y := by
  let w : E := mfderiv I 𝓘(ℝ, E) Ψ y u
  have h1 : W.mkQL ((mfderiv I 𝓘(ℝ, E) Ψ y u : E)) = Submodule.Quotient.mk (p := W) w := rfl
  have hmem : w ∈ W ↔ u ∈ D y := by
    have hmap : (mfderiv I 𝓘(ℝ, E) Ψ y u : TangentSpace 𝓘(ℝ, E) (Ψ y)) ∈
        (D y).map (mfderiv I 𝓘(ℝ, E) Ψ y).toLinearMap ↔ u ∈ D y := by
      rw [Submodule.mem_map]
      exact ⟨fun ⟨v, hvD, hv_eq⟩ ↦ ((hinj y hy) hv_eq) ▸ hvD, fun huD ↦ ⟨u, huD, rfl⟩⟩
    exact (show w ∈ W ↔ (mfderiv I 𝓘(ℝ, E) Ψ y u : TangentSpace 𝓘(ℝ, E) (Ψ y)) ∈
        (D y).map (mfderiv I 𝓘(ℝ, E) Ψ y).toLinearMap from by
      rw [hflat y hy]; rfl).trans hmap
  exact ((congrArg (· = 0) h1).to_iff.trans (Submodule.Quotient.mk_eq_zero W)).trans hmem

/-- If every leaf of a foliation `Φ` on an invariant open subset `U` contains full trajectories of
a complete `C¹` vector field `F`, then `restrictVectorField U F` lies everywhere in
`Φ.distribution`. -/
theorem forall_restrictVectorField_mem_distribution_of_sameLeaf_flowOf
    {m : ℕ∞ω} [IsManifold I 1 X] [IsManifold I (m + 1) X] [SecondCountableTopology X]
    {U : TopologicalSpace.Opens X} {r : ℕ} (Φ : TauCeti.Foliation I m U r)
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (hU_inv : IsFlowInvariant F (U : Set X))
    (hleaf : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩) :
    ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h2le : (2 : ℕ∞ω) ≤ m + 1 := by
    have h1 := Φ.one_le
    simpa [one_add_one_eq_two] using add_le_add_left h1 1
  let _ : IsManifold I 2 X := IsManifold.of_le (n := m + 1) h2le
  let _ : IsManifold I 1 U := IsManifold.of_le (n := m + 1) (le_trans (by norm_num) h2le)
  let _ : IsManifold I 2 U := IsManifold.of_le (n := m + 1) h2le
  have hD1 : TauCeti.IsContMDiffDistribution I ((1 : ℕ∞) : ℕ∞ω) r Φ.distribution :=
    Φ.isContMDiffDistribution.of_le Φ.one_le
  have hfc (x : U) := Φ.isInvolutiveDistribution.exists_flatChart (m := (1 : ℕ∞)) le_rfl
    (n := (2 : ℕ∞ω)) (by norm_num) hD1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  let eAt (x : U) : OpenPartialHomeomorph U H := (hfc x).choose
  let WAt (x : U) : Submodule ℝ E := (hfc x).choose_spec.choose
  have heAt (x : U) : eAt x ∈ IsManifold.maximalAtlas I (1 : ℕ∞) U :=
    (hfc x).choose_spec.choose_spec.1
  have hxAt (x : U) : x ∈ (eAt x).source := (hfc x).choose_spec.choose_spec.2.1
  have hflatAt (x : U) : ∀ y ∈ (eAt x).source,
      (Φ.distribution y).map (mfderiv I 𝓘(ℝ, E) (I ∘ eAt x) y).toLinearMap = WAt x :=
    (hfc x).choose_spec.choose_spec.2.2.2
  obtain ⟨s₀, hs₀_count, hs₀_cov⟩ := LindelofSpace.elim_nhds_subcover (fun x : U ↦ (eAt x).source)
    (fun x ↦ (eAt x).open_source.mem_nhds (hxAt x))
  let ι := {x : U // x ∈ s₀}
  have _ : Countable ι := hs₀_count.to_subtype
  let W (i : ι) : Submodule ℝ E := WAt i.1
  have _ (i : ι) : IsClosed ((W i : Submodule ℝ E) : Set E) := (W i).isClosed_of_finiteDimensional
  let Ψ (i : ι) : PartialDiffeomorph I 𝓘(ℝ, E) U E (1 : ℕ∞) :=
    (eAt i.1).toPartialDiffeomorphOfMemMaximalAtlas (heAt i.1)
  have hΨ_src (i : ι) : (Ψ i).source = (eAt i.1).source :=
    OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source (eAt i.1) (heAt i.1)
  have hΨ_coe (i : ι) : ((Ψ i).toPartialEquiv : U → E) = I ∘ eAt i.1 :=
    OpenPartialHomeomorph.coe_toPartialDiffeomorphOfMemMaximalAtlas (eAt i.1) (heAt i.1)
  have hΨ_cov : ∀ x : U, ∃ i : ι, x ∈ (Ψ i).source := fun x ↦ by
    have hx : x ∈ (⋃ y ∈ s₀, (eAt y).source) := hs₀_cov.symm ▸ mem_univ x
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨⟨y, hy⟩, by rwa [hΨ_src]⟩
  have hΨ_flat (i : ι) : ∀ y ∈ (Ψ i).source,
      (Φ.distribution y).map (mfderiv I 𝓘(ℝ, E) (Ψ i) y).toLinearMap = W i := fun y hy ↦ by
    rw [hΨ_coe]
    exact hflatAt i.1 y (hΨ_src i ▸ hy)
  have hΨ_inj (i : ι) : ∀ y ∈ (Ψ i).source, Function.Injective (mfderiv I 𝓘(ℝ, E) (Ψ i) y) :=
    fun y hy ↦
      ((Ψ i).isLocalDiffeomorphAt I 𝓘(ℝ, E) (1 : ℕ∞) hy).isInvertible_mfderiv
        (by norm_num) |>.injective
  let P : Type _ := Σ i : ι, E ⧸ W i
  let PlaqueRel : P → P → Prop := fun p₁ p₂ ↦
    ∃ y : U, y ∈ (Ψ p₁.1).source ∧ (W p₁.1).mkQL (Ψ p₁.1 y) = p₁.2 ∧
      y ∈ (Ψ p₂.1).source ∧ (W p₂.1).mkQL (Ψ p₂.1 y) = p₂.2
  have hPlaque_symm : ∀ ⦃p₁ p₂⦄, PlaqueRel p₁ p₂ → PlaqueRel p₂ p₁ :=
    fun _ _ ⟨y, h1, h2, h3, h4⟩ ↦ ⟨y, h3, h4, h1, h2⟩
  have hPlaque_step (p₁ : P) : {p₂ : P | PlaqueRel p₁ p₂}.Countable := by
    let i := p₁.1
    let q := p₁.2
    let A (j : ι) := {y : U | y ∈ (Ψ i).source ∧ (W i).mkQL (Ψ i y) = q ∧ y ∈ (Ψ j).source}
    have hloc (j : ι) :
        IsLocallyConstant (fun z : A j ↦ (W j).mkQL (Ψ j z.1)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y0
      rcases y0 with ⟨y, hyi, hyq, hyj⟩
      obtain ⟨V, u, f, hfu, _, hf_emb, hf_slice, hf_int⟩ :=
        (Ψ i).exists_isIntegralManifold (I := I) le_rfl (W i) Φ.distribution (hΨ_flat i) y hyi
      have hsub : A j ⊆ Set.range f := by
        intro z hzA
        rcases hzA with ⟨hzi, hzq, _⟩
        rw [hf_slice.mem_iff hzi]
        have hdiff : Ψ i z - Ψ i y ∈ W i := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← Submodule.mkQL_apply,
            map_sub, hzq, hyq, sub_self]
        exact ⟨⟨Ψ i z - Ψ i y, hdiff⟩, by simp⟩
      have hev_f := hf_int.eventually_sub_mem_of_flatChart le_rfl (Ψ j).toPartialEquiv
        (Ψ j).open_source (Ψ j).contMDiffOn (W j) (hΨ_flat j) (hfu ▸ hyj)
      rw [hf_emb.isInducing.nhds_eq_comap, Filter.eventually_comap] at hev_f
      have hev_y : ∀ᶠ b in 𝓝 y, ∀ a : V, f a = b → Ψ j (f a) - Ψ j y ∈ W j := by
        simpa only [hfu] using hev_f
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hev_y] with z hz
      obtain ⟨v, hfv⟩ := hsub z.2
      have hmem := hfv ▸ hz v hfv
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← Submodule.mkQL_apply,
        map_sub, sub_eq_zero] at hmem
      exact hmem
    have hsub : {p₂ : P | PlaqueRel p₁ p₂} ⊆
        ⋃ j : ι, Sigma.mk j '' Set.range (fun z : A j ↦ (W j).mkQL (Ψ j z.1)) := by
      rintro ⟨j, q₂⟩ ⟨y, hyi, hyq, hyj, hyq2⟩
      exact Set.mem_iUnion.mpr
        ⟨j, ⟨(W j).mkQL (Ψ j y), ⟨⟨y, hyi, hyq, hyj⟩, rfl⟩, by rw [hyq2]⟩⟩
    refine (Set.countable_iUnion fun j ↦ (hloc j).range_countable.image _).mono hsub
  have hRefl_count (p₀ : P) : {p : P | Relation.ReflTransGen PlaqueRel p₀ p}.Countable := by
    let S : ℕ → Set P := fun n ↦
      Nat.rec {p₀} (fun _ s ↦ ⋃ p ∈ s, {q | PlaqueRel p q}) n
    have hS : ∀ n, (S n).Countable := by
      intro n
      induction n with
      | zero => exact Set.countable_singleton p₀
      | succ n ih => exact ih.biUnion fun p _ ↦ hPlaque_step p
    have hsub : {p : P | Relation.ReflTransGen PlaqueRel p₀ p} ⊆ ⋃ n : ℕ, S n := by
      intro p hp
      rw [Set.mem_ofPred_eq] at hp
      induction hp with
      | refl => exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩
      | tail _ hxy ih =>
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ih
        exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_biUnion hn hxy⟩
    exact (Set.countable_iUnion hS).mono hsub
  let PlaqueEq (x y : U) : Prop :=
    ∃ (i : ι), x ∈ (Ψ i).source ∧ ∃ (j : ι), y ∈ (Ψ j).source ∧
      Relation.ReflTransGen PlaqueRel ⟨i, (W i).mkQL (Ψ i x)⟩ ⟨j, (W j).mkQL (Ψ j y)⟩
  have hPlaqueEq_equiv : Equivalence PlaqueEq := by
    have _ : Std.Symm PlaqueRel := ⟨fun _ _ h ↦ hPlaque_symm h⟩
    refine ⟨fun x ↦ ?_, fun ⟨i, hi, j, hj, h⟩ ↦ ⟨j, hj, i, hi, symm h⟩, ?_⟩
    · obtain ⟨i, hi⟩ := hΨ_cov x
      exact ⟨i, hi, i, hi, Relation.ReflTransGen.refl⟩
    · rintro x y z ⟨i, hi, j₁, hj₁, hxy⟩ ⟨j₂, hj₂, k, hk, hyz⟩
      exact ⟨i, hi, k, hk, hxy.trans
        (Relation.ReflTransGen.single ⟨y, hj₁, rfl, hj₂, rfl⟩ |>.trans hyz)⟩
  have hJoined_le : Φ.JoinedByTangentCurve ≤ PlaqueEq := by
    intro x y hxy
    rw [TauCeti.Foliation.joinedByTangentCurve_iff] at hxy
    obtain ⟨γ, hγ_c1, hγ_tan, hγ0, hγ1⟩ := hxy
    let T : Set (Icc (0 : ℝ) 1) := {t : Icc (0 : ℝ) 1 | PlaqueEq (γ 0) (γ t.1)}
    have hT_open_compl : IsOpen T ∧ IsOpen Tᶜ := by
      have hloc_open (s : Set (Icc (0 : ℝ) 1))
          (hs : ∀ t ∈ s, ∃ V ∈ 𝓝 t, ∀ t' ∈ V, (t' ∈ s ↔ t ∈ s)) : IsOpen s := by
        rw [isOpen_iff_mem_nhds]
        intro t ht
        obtain ⟨V, hV, hVt⟩ := hs t ht
        exact Filter.mem_of_superset hV fun t' ht' ↦ (hVt t' ht').mpr ht
      have hkey : ∀ t : Icc (0 : ℝ) 1, ∃ V ∈ 𝓝 t,
          ∀ t' ∈ V, PlaqueEq (γ t.1) (γ t'.1) := by
        intro t
        obtain ⟨i, hi⟩ := hΨ_cov (γ t.1)
        have hcont_γ : ContinuousAt (fun r : Icc (0 : ℝ) 1 ↦ γ r.1) t :=
          ((hγ_c1.continuousOn).comp_continuous continuous_subtype_val (fun r ↦ r.2)).continuousAt
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
          (hcont_γ ((Ψ i).open_source.mem_nhds hi))
        refine ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ_pos, fun t' ht' ↦ ?_⟩
        by_cases hteq : t' = t
        · subst hteq; exact hPlaqueEq_equiv.refl _
        · have hne : t.1 ≠ t'.1 := fun h ↦ hteq (Subtype.ext h.symm)
          let a := min t.1 t'.1
          let b := max t.1 t'.1
          have hab : a < b := min_lt_max.mpr hne
          have hsub_01 : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc
            (le_min t.2.1 t'.2.1) (max_le t.2.2 t'.2.2)
          have hsub_ball : ∀ r ∈ Icc a b, γ r ∈ (Ψ i).source := by
            intro r hr
            have hr01 : r ∈ Icc (0 : ℝ) 1 := hsub_01 hr
            exact hδ_sub (show (⟨r, hr01⟩ : Icc (0 : ℝ) 1) ∈ Metric.ball t δ from by
              change dist (⟨r, hr01⟩ : Icc (0 : ℝ) 1) t < δ
              rw [Subtype.dist_eq, Real.dist_eq]
              have ht'_dist : |t'.1 - t.1| < δ := by
                simpa [Subtype.dist_eq, Real.dist_eq] using ht'
              have hr_abs : |r - t.1| ≤ |t'.1 - t.1| := by
                rcases le_total t.1 t'.1 with hle | hle
                · have h1 : t.1 ≤ r := by simpa [a, hle] using hr.1
                  have h2 : r ≤ t'.1 := by simpa [b, hle] using hr.2
                  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hle)]
                  linarith
                · have h1 : t'.1 ≤ r := by simpa [a, hle] using hr.1
                  have h2 : r ≤ t.1 := by simpa [b, hle] using hr.2
                  rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr hle)]
                  linarith
              exact hr_abs.trans_lt ht'_dist)
          let g : ℝ → E ⧸ W i := fun r ↦ (W i).mkQL (Ψ i (γ r))
          have hderiv : ∀ r ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) r := by
            intro r hr
            have hγ_at : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) r :=
              ((hγ_c1.mdifferentiableOn one_ne_zero) r (hsub_01 hr)).mono hsub_01
            have hud : UniqueDiffWithinAt ℝ (Icc a b) r := uniqueDiffOn_Icc hab r hr
            have hvel_eq : TauCeti.Manifold.curveVelocityWithin I γ (Icc a b) r ∈
                Φ.distribution (γ r) := by
              rw [TauCeti.Manifold.curveVelocityWithin_subset hsub_01 hud
                ((hγ_c1.mdifferentiableOn one_ne_zero) r (hsub_01 hr))]
              exact hγ_tan r (hsub_01 hr)
            have hΨ_diff : MDifferentiableAt I 𝓘(ℝ, E) (Ψ i) (γ r) :=
              ((Ψ i).contMDiffOn.contMDiffAt ((Ψ i).open_source.mem_nhds
                (hsub_ball r hr))).mdifferentiableAt one_ne_zero
            have hcur_d := TauCeti.Manifold.hasDerivWithinAt_comp_curve hΨ_diff
              (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ_at)
            have hcomp_d := (W i).mkQL.hasFDerivAt.comp_hasDerivWithinAt r hcur_d
            have hval : (W i).mkQL (mvfderiv I (Ψ i) (γ r)
                (TauCeti.Manifold.curveVelocityWithin I γ (Icc a b) r)) = 0 := by
              rw [mvfderiv_apply_eq_mfderiv_apply]
              exact (mem_distribution_of_mkQL_mfderiv_eq_zero (hΨ_flat i) (hΨ_inj i)
                (hsub_ball r hr)).mpr hvel_eq
            rwa [hval] at hcomp_d
          have hg_const : g t'.1 = g t.1 :=
            (convex_Icc a b).is_const_of_fderivWithin_eq_zero
              (fun r hr ↦ (hderiv r hr).differentiableWithinAt)
              (fun r hr ↦ by
                rw [(hderiv r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab r hr)]
                simp)
              (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
              (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
          refine ⟨i, hi, i, hsub_ball t'.1 ⟨min_le_right _ _, le_max_right _ _⟩, ?_⟩
          dsimp only [g] at hg_const
          rw [hg_const]
      refine ⟨hloc_open T fun t _ ↦ ?_, hloc_open Tᶜ fun t _ ↦ ?_⟩
      · obtain ⟨V, hV, hVt⟩ := hkey t
        exact ⟨V, hV, fun t' ht' ↦
          ⟨fun ht'_T ↦ hPlaqueEq_equiv.trans ht'_T (hPlaqueEq_equiv.symm (hVt t' ht')),
           fun ht_T ↦ hPlaqueEq_equiv.trans ht_T (hVt t' ht')⟩⟩
      · obtain ⟨V, hV, hVt⟩ := hkey t
        exact ⟨V, hV, fun t' ht' ↦ not_congr
          ⟨fun ht'_T ↦ hPlaqueEq_equiv.trans ht'_T (hPlaqueEq_equiv.symm (hVt t' ht')),
           fun ht_T ↦ hPlaqueEq_equiv.trans ht_T (hVt t' ht')⟩⟩
    have _ : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
    have hT_clopen : IsClopen T := ⟨isOpen_compl_iff.mp hT_open_compl.2, hT_open_compl.1⟩
    have hT_univ : T = univ := (isClopen_iff.mp hT_clopen).resolve_left fun h0 ↦ by
      have hmem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T :=
        hPlaqueEq_equiv.refl _
      rw [h0] at hmem
      exact hmem
    have h1_mem : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T :=
      hT_univ ▸ mem_univ _
    simpa only [T, Set.mem_ofPred_eq, hγ0, hγ1] using h1_mem
  have hSame_le : Φ.SameLeaf ≤ PlaqueEq :=
    TauCeti.Foliation.sameLeaf_le hPlaqueEq_equiv hJoined_le
  intro x₀
  obtain ⟨i₀, hi₀⟩ := hΨ_cov x₀
  let p₀ : P := ⟨i₀, (W i₀).mkQL (Ψ i₀ x₀)⟩
  let R₀ : Set (E ⧸ W i₀) := {q : E ⧸ W i₀ | Relation.ReflTransGen PlaqueRel p₀ ⟨i₀, q⟩}
  have hR₀_count : R₀.Countable :=
    (hRefl_count p₀).preimage fun a b h ↦ by cases h; rfl
  let FU := restrictVectorField U F
  have hFU : CMDiff 1 (T% FU) := contMDiff_restrictVectorField hF.contMDiffOn
  have hcompU := isCompleteVectorField_restrictVectorField hF hcomp hU_inv
  let γ : ℝ → U := fun t ↦ TauCeti.flowOf FU t x₀
  have hγ_cont : Continuous γ :=
    (TauCeti.contMDiffOn_flowOf le_rfl hFU).comp_contMDiff
      (contMDiff_id.prodMk contMDiff_const)
      (fun t ↦ hcompU.mem_flowDomain t x₀) |>.continuous
  have hγ0 : γ 0 = x₀ := TauCeti.flowOf_zero FU x₀
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (hγ_cont.continuousAt ((Ψ i₀).open_source.mem_nhds (hγ0 ▸ hi₀)))
  let J := Ioo (-ε) ε
  let f : J → E ⧸ W i₀ := fun t ↦ (W i₀).mkQL (Ψ i₀ (γ t.1))
  have hf_cont : Continuous f := by
    have hf_sub : MapsTo γ J (Ψ i₀).source := fun t ht ↦ by
      apply hε_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    exact ((W i₀).mkQL.continuous.comp_continuousOn
      ((Ψ i₀).contMDiffOn.continuousOn.comp hγ_cont.continuousOn hf_sub)).comp_continuous
      continuous_subtype_val (fun t ↦ t.2)
  have hf_range : Set.range f ⊆ R₀ := by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    have hγt_src : γ t ∈ (Ψ i₀).source := hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
    obtain ⟨htU, hsame⟩ := hleaf x₀ t
    have hcoe_eq : (γ t : X) = TauCeti.flowOf F t (x₀ : X) :=
      coe_flowOf_restrictVectorField hF hcomp hU_inv t x₀
    have hγt_eq : γ t = ⟨TauCeti.flowOf F t (x₀ : X), htU⟩ := Subtype.ext hcoe_eq
    have hpeq : PlaqueEq x₀ (γ t) := hSame_le x₀ (γ t) (hγt_eq ▸ hsame)
    obtain ⟨i₁, hi₁, j₁, hj₁, heqv⟩ := hpeq
    exact (Relation.ReflTransGen.single ⟨x₀, hi₀, rfl, hi₁, rfl⟩).trans
      (heqv.trans (Relation.ReflTransGen.single ⟨γ t, hj₁, rfl, hγt_src, rfl⟩))
  have _ : LocallyConnectedSpace J := isOpen_Ioo.locallyConnectedSpace
  have _ : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  have hf_loc : IsLocallyConstant f :=
    hf_cont.isLocallyConstant_of_countable_range (hR₀_count.mono hf_range)
  have hf_const : ∀ t : J, f t = f ⟨0, neg_lt_zero.mpr hε_pos, hε_pos⟩ :=
    fun t ↦ hf_loc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have hev_sub : ∀ᶠ t : ℝ in 𝓝 0, Ψ i₀ (γ t) - Ψ i₀ x₀ ∈ W i₀ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos] with t ht
    have hft := hf_const ⟨t, ht⟩
    dsimp only [f] at hft
    rw [hγ0] at hft
    have h0 : (W i₀).mkQL (Ψ i₀ (γ t) - Ψ i₀ x₀) = 0 := by
      rw [map_sub, hft, sub_self]
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hΨ_diff : MDifferentiableAt I 𝓘(ℝ, E) (Ψ i₀) x₀ :=
    ((Ψ i₀).contMDiffOn.contMDiffAt ((Ψ i₀).open_source.mem_nhds hi₀)).mdifferentiableAt
      one_ne_zero
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (0 : ℝ) :=
    TauCeti.mdifferentiableAt_flowOf hFU (TauCeti.mem_flowDomain_zero hFU x₀)
  have hfderiv_mem : fderiv ℝ (Ψ i₀ ∘ γ) 0 1 ∈ W i₀ :=
    TauCeti.fderiv_apply_mem_of_eventually_sub_mem (W i₀).isClosed_of_finiteDimensional
      (hev_sub.mono fun t ht ↦ by dsimp only [Function.comp_apply]; rwa [hγ0]) 1
  have htr : mfderiv 𝓘(ℝ, ℝ) I γ (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = FU x₀ :=
    (TauCeti.mfderiv_flowOf_trajectory_zero_apply hFU x₀ 1).trans (one_smul ℝ (FU x₀))
  have hcomp_deriv : fderiv ℝ (Ψ i₀ ∘ γ) 0 1 = mvfderiv I (Ψ i₀) x₀ (FU x₀) := by
    have h1 : fderiv ℝ (Ψ i₀ ∘ γ) 0 1 =
        mvfderiv 𝓘(ℝ, ℝ) (Ψ i₀ ∘ γ) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) :=
      (TauCeti.mvfderiv_eq_fderiv_apply (Ψ i₀ ∘ γ) (0 : ℝ)
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))).symm
    rw [h1, mvfderiv_comp_apply_of_eq (0 : ℝ) hΨ_diff hγ_diff hγ0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)), htr]
  have hflat_mvf : (Φ.distribution x₀).map (mvfderiv I (Ψ i₀) x₀).toLinearMap = W i₀ := by
    rw [Submodule.map_mvfderiv_eq_map_mfderiv]
    exact hΨ_flat i₀ x₀ hi₀
  rw [hcomp_deriv, ← hflat_mvf, Submodule.mem_map] at hfderiv_mem
  obtain ⟨w, hwD, hw_eq⟩ := hfderiv_mem
  have hinj_mvf : Function.Injective (mvfderiv I (Ψ i₀) x₀) :=
    TauCeti.injective_mvfderiv_iff.mpr (hΨ_inj i₀ x₀ hi₀)
  change FU x₀ ∈ Φ.distribution x₀
  rw [← hinj_mvf hw_eq]
  exact hwD

/-- If `restrictVectorField U F` lies everywhere in `Φ.distribution` on an invariant open subset
`U`, then `Φ.distribution` is invariant under the linearized flow `mfderiv` of
`restrictVectorField U F` for all times `t : ℝ`. -/
theorem mfderiv_flowOf_mem_distribution_of_forall_mem
    {m : ℕ∞ω} [IsManifold I 1 X] [IsManifold I (m + 1) X]
    {U : TopologicalSpace.Opens X} {r : ℕ} (Φ : TauCeti.Foliation I m U r)
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (hU_inv : IsFlowInvariant F (U : Set X))
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (t : ℝ) (x : U) {v : TangentSpace I x} (hv : v ∈ Φ.distribution x) :
    mfderiv I I (TauCeti.flowOf (restrictVectorField U F) t) x v ∈
      Φ.distribution (TauCeti.flowOf (restrictVectorField U F) t x) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h2le : (2 : ℕ∞ω) ≤ m + 1 := by
    have h1 := Φ.one_le
    simpa [one_add_one_eq_two] using add_le_add_left h1 1
  let _ : IsManifold I 2 X := IsManifold.of_le (n := m + 1) h2le
  let _ : IsManifold I 1 U := IsManifold.of_le (n := m + 1) (le_trans (by norm_num) h2le)
  let _ : IsManifold I 2 U := IsManifold.of_le (n := m + 1) h2le
  have hD1 : TauCeti.IsContMDiffDistribution I ((1 : ℕ∞) : ℕ∞ω) r Φ.distribution :=
    Φ.isContMDiffDistribution.of_le Φ.one_le
  let FU := restrictVectorField U F
  have hFU : CMDiff 1 (T% FU) := contMDiff_restrictVectorField hF.contMDiffOn
  have hcompU := isCompleteVectorField_restrictVectorField hF hcomp hU_inv
  let S : Set ℝ := {s : ℝ | mfderiv I I (TauCeti.flowOf FU s) x v ∈
    Φ.distribution (TauCeti.flowOf FU s x)}
  have hkey : ∀ t₀ : ℝ, ∃ δ > 0, ∀ s ∈ Metric.ball (0 : ℝ) δ, (t₀ + s ∈ S ↔ t₀ ∈ S) := by
    intro t₀
    let z₀ := TauCeti.flowOf FU t₀ x
    obtain ⟨Ψ, W, hΨ_open, hz₀, _, hΨ_c1, hΨ_flat, hΨ_inj⟩ :=
      Φ.isInvolutiveDistribution.exists_flatChart_extend (m := (1 : ℕ∞)) le_rfl
        (n := (2 : ℕ∞ω)) (by norm_num) hD1
        (BoundarylessManifold.isInteriorPoint (I := I) (x := z₀))
    have _ : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
    have hcont_flow : Continuous (Function.uncurry (TauCeti.flowOf FU)) := by
      have hcd : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry (TauCeti.flowOf FU)) := by
        rw [← contMDiffOn_univ, ← hcompU.flowDomain_eq_univ]
        exact TauCeti.contMDiffOn_flowOf le_rfl hFU
      exact hcd.continuous
    have h0z₀ : Function.uncurry (TauCeti.flowOf FU) (0, z₀) ∈ Ψ.source := by
      simpa only [Function.uncurry_apply_pair, TauCeti.flowOf_zero] using hz₀
    have hnhds : (Function.uncurry (TauCeti.flowOf FU)) ⁻¹' Ψ.source ∈ 𝓝 ((0 : ℝ), z₀) :=
      hcont_flow.continuousAt (hΨ_open.mem_nhds h0z₀)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A, hA, N₀, hN₀, hAN⟩ := hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨N, hN_sub, hN_open, hz₀_N⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem hN₀ (hΨ_open.mem_nhds hz₀))
    have hflow_mem : ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ z ∈ N, TauCeti.flowOf FU s z ∈ Ψ.source :=
      fun s hs z hz ↦ hAN (Set.mk_mem_prod (hδ_sub hs) (hN_sub hz).1)
    have hmk_eq : ∀ z ∈ N, ∀ s ∈ Metric.ball (0 : ℝ) δ,
        W.mkQL (Ψ (TauCeti.flowOf FU s z)) = W.mkQL (Ψ z) := by
      intro z hz s hs
      let g : ℝ → E ⧸ W := fun r ↦ W.mkQL (Ψ (TauCeti.flowOf FU r z))
      have hderiv : ∀ r ∈ Metric.ball (0 : ℝ) δ, HasDerivAt g 0 r := by
        intro r hr
        have hγ_src : TauCeti.flowOf FU r z ∈ Ψ.source := hflow_mem r hr z hz
        have hΨ_at : MDifferentiableAt I 𝓘(ℝ, E) Ψ (TauCeti.flowOf FU r z) :=
          (hΨ_c1.contMDiffAt (hΨ_open.mem_nhds hγ_src)).mdifferentiableAt one_ne_zero
        have hcur := (TauCeti.isMIntegralCurveOn_flowOf hFU z) r (hcompU.mem_flowDomain r z)
        have huniv : {u : ℝ | (u, z) ∈ TauCeti.flowDomain FU} = univ :=
          eq_univ_of_forall fun u ↦ hcompU.mem_flowDomain u z
        rw [huniv] at hcur
        have hcur_d := TauCeti.Manifold.hasDerivAt_comp_curve hΨ_at
          (hcur.hasMFDerivAt Filter.univ_mem)
        have hcomp_d := W.mkQL.hasFDerivAt.comp_hasDerivAt r hcur_d
        have hval : W.mkQL (mvfderiv I Ψ (TauCeti.flowOf FU r z)
            (FU (TauCeti.flowOf FU r z))) = 0 := by
          rw [mvfderiv_apply_eq_mfderiv_apply]
          exact (mem_distribution_of_mkQL_mfderiv_eq_zero hΨ_flat hΨ_inj hγ_src).mpr
            (hmem (TauCeti.flowOf FU r z))
        rwa [hval] at hcomp_d
      have hg_const : g s = g 0 :=
        (convex_ball (0 : ℝ) δ).is_const_of_fderivWithin_eq_zero
          (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [(hderiv r hr).differentiableAt.fderivWithin
              (Metric.isOpen_ball.uniqueDiffOn r hr),
              (hderiv r hr).hasFDerivAt.fderiv]
            simp)
          hs (Metric.mem_ball_self hδ_pos)
      dsimp only [g] at hg_const
      rwa [TauCeti.flowOf_zero] at hg_const
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hev : (fun z ↦ W.mkQL (Ψ (TauCeti.flowOf FU s z))) =ᶠ[𝓝 z₀] (fun z ↦ W.mkQL (Ψ z)) :=
      Filter.eventually_of_mem (hN_open.mem_nhds hz₀_N) fun z hz ↦ hmk_eq z hz s hs
    have hΨ0_diff : MDifferentiableAt I 𝓘(ℝ, E) Ψ z₀ :=
      (hΨ_c1.contMDiffAt (hΨ_open.mem_nhds hz₀)).mdifferentiableAt one_ne_zero
    have hflow_s_diff : MDifferentiableAt I I (TauCeti.flowOf FU s) z₀ :=
      (contMDiff_flowOf hFU hcompU s z₀).mdifferentiableAt one_ne_zero
    have hΨs_diff : MDifferentiableAt I 𝓘(ℝ, E) Ψ (TauCeti.flowOf FU s z₀) :=
      (hΨ_c1.contMDiffAt (hΨ_open.mem_nhds (hflow_mem s hs z₀ hz₀_N))).mdifferentiableAt one_ne_zero
    have hΨ_comp_diff : MDifferentiableAt I 𝓘(ℝ, E) (Ψ ∘ TauCeti.flowOf FU s) z₀ :=
      hΨs_diff.comp z₀ hflow_s_diff
    let diffFun : U → E := fun z ↦ Ψ (TauCeti.flowOf FU s z) - Ψ z
    have hdiff_mem : ∀ᶠ z in 𝓝 z₀, diffFun z ∈ W := by
      filter_upwards [hev] with z hz
      dsimp only [diffFun]
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← Submodule.mkQL_apply,
        map_sub, hz, sub_self]
    let g : E → E := diffFun ∘ (extChartAt I z₀).symm
    let L₁ : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (Ψ ∘ TauCeti.flowOf FU s) z₀
    let L₂ : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) Ψ z₀
    have hg_hasFDeriv : HasFDerivAt g (L₁ - L₂) (extChartAt I z₀ z₀) := by
      have h1 : HasFDerivAt ((Ψ ∘ TauCeti.flowOf FU s) ∘ (extChartAt I z₀).symm)
          L₁ (extChartAt I z₀ z₀) := by
        have hd := hΨ_comp_diff.hasMFDerivAt.2
        rw [ModelWithCorners.range_eq_univ I, hasFDerivWithinAt_univ] at hd
        exact hd.congr_fderiv (by ext; rfl)
      have h2 : HasFDerivAt (Ψ ∘ (extChartAt I z₀).symm) L₂ (extChartAt I z₀ z₀) := by
        have hd := hΨ0_diff.hasMFDerivAt.2
        rw [ModelWithCorners.range_eq_univ I, hasFDerivWithinAt_univ] at hd
        exact hd.congr_fderiv (by ext; rfl)
      exact h1.sub h2
    let u₀ : TangentSpace I z₀ := mfderiv I I (TauCeti.flowOf FU t₀) x v
    let u₀E : E := u₀
    have hval : W.mkQL (mfderiv I 𝓘(ℝ, E) Ψ (TauCeti.flowOf FU s z₀)
          (mfderiv I I (TauCeti.flowOf FU s) z₀ u₀)) =
        W.mkQL (mfderiv I 𝓘(ℝ, E) Ψ z₀ u₀) := by
      have hg_sub : ∀ᶠ y in 𝓝 (extChartAt I z₀ z₀),
          g y - g (extChartAt I z₀ z₀) ∈ W := by
        have htend : Tendsto (extChartAt I z₀).symm (𝓝 (extChartAt I z₀ z₀)) (𝓝 z₀) := by
          simpa only [(extChartAt I z₀).left_inv (mem_extChartAt_source z₀)] using
            (continuousAt_extChartAt_symm (I := I) z₀).tendsto
        have h0_mem : diffFun z₀ ∈ W := hdiff_mem.self_of_nhds
        filter_upwards [htend hdiff_mem] with y hy
        dsimp only [g, Function.comp_apply]
        rw [(extChartAt I z₀).left_inv (mem_extChartAt_source z₀)]
        exact W.sub_mem hy h0_mem
      have hu_mem : (L₁ - L₂) u₀E ∈ W :=
        hg_hasFDeriv.apply_mem_of_eventually_sub_mem W.isClosed_of_finiteDimensional hg_sub u₀E
      have hL₁_eq : L₁ u₀E =
          mfderiv I 𝓘(ℝ, E) Ψ (TauCeti.flowOf FU s z₀)
            (mfderiv I I (TauCeti.flowOf FU s) z₀ u₀) :=
        DFunLike.congr_fun (mfderiv_comp z₀ hΨs_diff hflow_s_diff) u₀
      rw [sub_apply, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
        ← Submodule.mkQL_apply, map_sub, sub_eq_zero] at hu_mem
      exact (congrArg W.mkQL hL₁_eq).symm.trans hu_mem
    have hcocycle : TauCeti.flowOf FU (t₀ + s) x = TauCeti.flowOf FU s z₀ :=
      flowOf_add_apply hFU hcompU t₀ s x
    have hmf_cocycle : mfderiv I I (TauCeti.flowOf FU s) z₀ u₀ =
        mfderiv I I (TauCeti.flowOf FU (t₀ + s)) x v :=
      (mfderiv_flowOf_add_apply hFU hcompU t₀ s x v).symm
    have hmk_lhs := mem_distribution_of_mkQL_mfderiv_eq_zero hΨ_flat hΨ_inj
      (hflow_mem s hs z₀ hz₀_N) (u := mfderiv I I (TauCeti.flowOf FU s) z₀ u₀)
    have hmk_rhs := mem_distribution_of_mkQL_mfderiv_eq_zero hΨ_flat hΨ_inj hz₀ (u := u₀)
    dsimp only [S]
    change mfderiv I I (TauCeti.flowOf FU (t₀ + s)) x v ∈
        Φ.distribution (TauCeti.flowOf FU (t₀ + s) x) ↔
      u₀ ∈ Φ.distribution z₀
    have hpt :
        (mfderiv I I (TauCeti.flowOf FU (t₀ + s)) x v ∈
          Φ.distribution (TauCeti.flowOf FU (t₀ + s) x)) ↔
        (mfderiv I I (TauCeti.flowOf FU s) z₀ u₀ ∈ Φ.distribution (TauCeti.flowOf FU s z₀)) := by
      revert hmf_cocycle; generalize hq : TauCeti.flowOf FU (t₀ + s) x = q
      rw [hq] at hcocycle; subst hcocycle; intro heq; rw [heq]
    rw [hpt, ← hmk_lhs, ← hmk_rhs, hval]
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := hkey t₀
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun r hr ↦ ?_
    rw [show r = t₀ + (r - t₀) by ring]
    refine (hδ_eq (r - t₀) ?_).mpr ht₀
    simpa [Metric.mem_ball, Real.dist_eq] using hr
  have hS_compl_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := hkey t₀
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun r hr ↦ ?_
    rw [Set.mem_compl_iff, show r = t₀ + (r - t₀) by ring]
    refine (not_congr (hδ_eq (r - t₀) ?_)).mpr ht₀
    simpa [Metric.mem_ball, Real.dist_eq] using hr
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨isOpen_compl_iff.mp hS_compl_open, hS_open⟩).resolve_left fun h0 ↦ by
      have hmem : (0 : ℝ) ∈ S := by
        change mfderiv I I (TauCeti.flowOf FU 0) x v ∈ Φ.distribution (TauCeti.flowOf FU 0 x)
        rw [show TauCeti.flowOf FU 0 = id from funext (TauCeti.flowOf_zero FU), mfderiv_id,
          ContinuousLinearMap.id_apply]
        exact hv
      rw [h0] at hmem
      exact hmem
  have htS : t ∈ S := by rw [hS_univ]; exact mem_univ t
  exact htS

end LeafAndFlowInvariance

/-! ### 2. Intersection line and continuous unit-slope function `β` -/

end Papers.arxiv_2301_12543
