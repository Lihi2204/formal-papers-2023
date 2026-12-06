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

public import Papers.arxiv_2301_12543.FoliationLineSlope
public import Papers.arxiv_2301_12543.FoliationTangency

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Foliation-to-CLF Converse Theorem (Proposition 7.2)

This module formalizes Proposition 7.2 of Section 7 of Massimo Marino and Doriano Brogioli,
`arXiv:2301.12543v2` (`lyapunov.tex`), under standard Lean axioms;
the logarithmic coefficient identity and compact-manifold
specialization (Proposition 7.3) appear in `Papers/arxiv_2301_12543/FoliationCompactConverse.lean`:

* **Proposition 7.2** (`\label{prop:geo:foliation:CLF}`, lines 1316–1417 of `arXiv:2301.12543v2`):
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_sliceChart`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_of_distinct_le`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_univ`,
  `Papers.arxiv_2301_12543.prop_foliation_is_clf_foliation_univ_of_distinct_le`.

## Source correspondence

* Section 7 (`\label{prop:geo:foliation:CLF}`, lines 1316–1417 of `arXiv:2301.12543v2`):
  `prop_foliation_is_clf_foliation`, `prop_foliation_is_clf_foliation_sliceChart`,
  `prop_foliation_is_clf_foliation_of_distinct_le`, `prop_foliation_is_clf_foliation_univ`,
  `prop_foliation_is_clf_foliation_univ_of_distinct_le`.

## Formalization notes

In `arXiv:2301.12543v2`, Propositions 7.2 and 7.3 omit the hypotheses that `μ` assigns positive
measure to nonempty open sets (`μ.IsOpenPosMeasure`) and that `(F, v₀, ..., v_{k-1})` are linearly
independent; see `Papers/arxiv_2301_12543/FoliationMeasureCounterexamples.lean` and
`Papers/arxiv_2301_12543/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle CovariantDerivative Filter Function MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Proposition 7.2: converse foliation-to-CLF identification -/

section Proposition72

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [SecondCountableTopology X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]
  [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma isCovariantLyapunovVector_foliationLineUnitVector {m : ℕ∞ω} [IsManifold I (m + 1) X]
    {U : TopologicalSpace.Opens X} (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) {v : Fin k → (x : X) → TangentSpace I x}
    {lam : Fin k → ℝ} (hU_inv : IsFlowInvariant F (U : Set X))
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hmem : ∀ x : U, restrictVectorField U F x ∈ Φ.distribution x)
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    {x₀ : X} (hx₀U : x₀ ∈ (U : Set X)) {lamW : ℝ}
    (hint : ∀ T : ℝ, IntervalIntegrable
      (fun s ↦ foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F s x₀)) volume 0 T)
    (htop : Tendsto (fun t : ℝ ↦
      (∫ s in (0 : ℝ)..t, foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F s x₀)) / t)
      atTop (𝓝 lamW))
    (hbot : Tendsto (fun t : ℝ ↦
      (∫ s in (0 : ℝ)..t, foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F s x₀)) / t)
      atBot (𝓝 lamW)) :
    IsCovariantLyapunovVector I F x₀ (foliationLineUnitVector Φ hk hmem hli ⟨x₀, hx₀U⟩) lamW := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by simp)
  let x₀U : U := ⟨x₀, hx₀U⟩
  let w₀ := foliationLineUnitVector Φ hk hmem hli x₀U
  have hw₀_mem := foliationLineUnitVector_mem Φ hk hmem hli x₀U
  have hw₀_norm : ‖w₀‖ = 1 := norm_foliationLineUnitVector Φ hk hmem hli x₀U
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hw₀_norm]; exact one_ne_zero)
  obtain ⟨w₀_U, hw₀_DU, hw₀_eq⟩ := hw₀_mem.1
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw₀_mem.2
  let N : ℝ → ℝ := fun t ↦ ‖mfderiv I I (TauCeti.flowOf F t) x₀ w₀‖
  have hN_pos (t : ℝ) : 0 < N t := norm_pos_iff.mpr
    ((mfderiv_flowOf_eq_zero_iff (hF.of_le (by simp)) hcomp t x₀ w₀).not.mpr hw₀_ne)
  have hut_mem (t : ℝ) :
      mfderiv I I (TauCeti.flowOf F t) x₀ w₀ ∈
        (Φ.distribution ⟨TauCeti.flowOf F t x₀, isFlowInvariant_iff.mp hU_inv x₀ hx₀U t⟩).map
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I)
            ⟨TauCeti.flowOf F t x₀, isFlowInvariant_iff.mp hU_inv x₀ hx₀U t⟩).toLinearMap ⊓
          Submodule.span ℝ (Set.range fun i : Fin k ↦ v i (TauCeti.flowOf F t x₀)) := by
    let xtU : U := ⟨TauCeti.flowOf F t x₀, isFlowInvariant_iff.mp hU_inv x₀ hx₀U t⟩
    refine ⟨?_, ?_⟩
    · have hfl_eq : TauCeti.flowOf (restrictVectorField U F) t x₀U = xtU :=
        Subtype.ext (coe_flowOf_restrictVectorField (hF.of_le (by simp)) hcomp hU_inv t x₀U)
      have hdist := mfderiv_flowOf_mem_distribution_of_forall_mem Φ (hF.of_le (by simp)) hcomp
        hU_inv hmem t x₀U hw₀_DU
      have hw₀_cast : tangentSpaceCastModel I x₀U w₀_U = tangentSpaceCastModel I x₀ w₀ := by
        calc tangentSpaceCastModel I x₀U w₀_U
            = tangentSpaceCastModel I x₀
                (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x₀U w₀_U) := by
              simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
          _ = tangentSpaceCastModel I x₀ w₀ := congrArg (tangentSpaceCastModel I x₀) hw₀_eq
      have hmf_cast :
          tangentSpaceCastModel I (TauCeti.flowOf F t x₀)
              (mfderiv I I (TauCeti.flowOf F t) x₀ w₀_U) =
            tangentSpaceCastModel I (TauCeti.flowOf F t x₀)
              (mfderiv I I (TauCeti.flowOf F t) x₀ w₀) :=
        congrArg (fun z : E ↦ tangentSpaceCastModel I (TauCeti.flowOf F t x₀)
          (mfderiv I I (TauCeti.flowOf F t) x₀ ((tangentSpaceCastModel I x₀).symm z))) hw₀_cast
      have h_in : ∀ (q : U) (hq : q = xtU)
          (u : TangentSpace I q) (hu : u ∈ Φ.distribution q)
          (hcast : tangentSpaceCastModel I _ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) q u) =
            tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F t) x₀ w₀)),
          mfderiv I I (TauCeti.flowOf F t) x₀ w₀ ∈
            (Φ.distribution xtU).map
              (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xtU).toLinearMap := by
        rintro q rfl u hu hcast
        exact ⟨u, hu, (tangentSpaceCastModel I _).injective hcast⟩
      refine h_in _ hfl_eq _ hdist ?_
      calc tangentSpaceCastModel I _
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I)
              (TauCeti.flowOf (restrictVectorField U F) t x₀U)
              (mfderiv I I (TauCeti.flowOf (restrictVectorField U F) t) x₀U w₀_U))
          = tangentSpaceCastModel I _
              (mfderiv I I (TauCeti.flowOf (restrictVectorField U F) t) x₀U w₀_U) := by
            simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
        _ = tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F t) x₀ w₀_U) :=
            mfderiv_flowOf_restrictVectorField (hF.of_le (by simp)) hcomp hU_inv t x₀U w₀_U
        _ = tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F t) x₀ w₀) := hmf_cast
    · dsimp only [w₀]
      rw [← hc_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, ← inv_smul_smul₀ (clfTrajectoryRatio_pos hF hcomp (hnondeg i).1 hx₀U t).ne'
        (mfderiv I I (TauCeti.flowOf F t) x₀ (v i x₀)),
        ← apply_flowOf_eq_clfTrajectoryRatio_smul hF hcomp (hnondeg i).1 (hnondeg i).2 hx₀U t,
        smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hlog_deriv (t : ℝ) : HasDerivAt (fun s ↦ Real.log (N s))
      (foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F t x₀)) t := by
    let ut := mfderiv I I (TauCeti.flowOf F t) x₀ w₀
    let wt := (N t)⁻¹ • ut
    have hwt_norm : ‖wt‖ = 1 := by
      dsimp only [wt, N]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hN_pos t).ne']
    have hwt_mem := Submodule.smul_mem _ (N t)⁻¹ (hut_mem t)
    have hbeta := foliationLineBeta_eq_of_unit Φ hk hmem hli
      ⟨TauCeti.flowOf F t x₀, isFlowInvariant_iff.mp hU_inv x₀ hx₀U t⟩ hwt_mem hwt_norm
    have hml : metricLieDeriv I F (TauCeti.flowOf F t x₀) ut ut =
        2 * foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F t x₀) * N t ^ 2 := by
      dsimp only [wt, ut] at hbeta ⊢
      simp only [map_smul, smul_apply, smul_eq_mul] at hbeta
      have hne : N t ≠ 0 := (hN_pos t).ne'
      rw [hbeta]
      field_simp [hne]
    have hd_sq := (hasDerivAt_norm_sq_mfderiv_flowOf_of_isComplete hF hcomp x₀ w₀ t).log
      (pow_ne_zero 2 (hN_pos t).ne')
    have hd_half := hd_sq.const_mul (1 / 2 : ℝ)
    rw [hml] at hd_half
    refine (hd_half.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.log_pow, Nat.cast_ofNat]; ring)).congr_deriv ?_
    have hne : N t ≠ 0 := (hN_pos t).ne'
    dsimp only [N] at hne ⊢
    field_simp [hne]
  have hlog_eq (t : ℝ) : Real.log (N t) =
      ∫ s in (0 : ℝ)..t, foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F s x₀) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hlog_deriv s) (hint t)
    have hN0 : Real.log (N 0) = 0 := by
      dsimp only [N]
      rw [show TauCeti.flowOf F 0 = id from funext (TauCeti.flowOf_zero F), mfderiv_id,
        ContinuousLinearMap.id_apply, hw₀_norm, Real.log_one]
    rw [hN0, sub_zero] at hftc
    exact hftc.symm
  exact isCovariantLyapunovVector_iff.mpr ⟨hw₀_ne,
    htop.congr fun t ↦ (hlog_eq t).symm ▸ rfl, hbot.congr fun t ↦ (hlog_eq t).symm ▸ rfl⟩

/-- Foliation-to-CLF converse on a nonempty open domain `U` with an ergodic finite invariant
measure `μ` positive on nonempty open sets (`μ.IsOpenPosMeasure`): if every leaf of a rank-2
foliation `Φ` of `U` contains whole `F`-trajectories and `(F, v₀, ..., v_{k-1})` is linearly
independent on `U` with `‖𝓛_F g‖_HS ∈ L¹(μ)`, then `Φ` is globally generated on `U` by
`(F, v i₀)` for some `i₀ : Fin k`. -/
theorem prop_foliation_is_clf_foliation {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {m : ℕ∞ω} [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X}
    (hU_ne : (U : Set X).Nonempty) (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (hleaf : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩) :
    ∃ i₀ : Fin k, ∀ x : U, Φ.distribution x =
      Submodule.span ℝ
        (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x]) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by simp)
  have ⟨x_pick, hx_pick⟩ := hU_ne
  have hk_ge : 2 ≤ k + 1 := by
    calc 2 = Module.finrank ℝ (Φ.distribution ⟨x_pick, hx_pick⟩) :=
          (Φ.finrank_distribution _).symm
      _ ≤ Module.finrank ℝ (TangentSpace I (⟨x_pick, hx_pick⟩ : U)) := Submodule.finrank_le _
      _ = k + 1 := hk
  have hk_pos : 0 < k := by omega
  have hU_inv : IsFlowInvariant F (U : Set X) := (hnondeg ⟨0, hk_pos⟩).1.isFlowInvariant
  have hmem := forall_restrictVectorField_mem_distribution_of_sameLeaf_flowOf Φ (hF.of_le (by simp))
    hcomp hU_inv hleaf
  let β : X → ℝ := (U : Set X).indicator (foliationLineBeta Φ hk hmem hli)
  have hβ_cont : ContinuousOn (foliationLineBeta Φ hk hmem hli) (U : Set X) :=
    continuousOn_foliationLineBeta Φ hk hF (fun i ↦ (hnondeg i).1.continuousOn) hmem hli
  have hβ_meas : AEStronglyMeasurable β μ :=
    (aestronglyMeasurable_indicator_iff U.isOpen.measurableSet).mpr
      (hβ_cont.aestronglyMeasurable U.isOpen.measurableSet)
  have hβ_int : Integrable β μ := (hHS.const_mul (1 / 2 : ℝ)).mono' hβ_meas
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [β]
      by_cases hx : x ∈ (U : Set X)
      · rw [Set.indicator_of_mem hx]; exact abs_foliationLineBeta_le ..
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact mul_nonneg (by positivity) (hilbertSchmidtNorm_nonneg _))
  obtain ⟨B, hB_null, -, hB_int, hB_top, hB_bot⟩ :=
    exists_isFlowInvariant_tendsto_timeAverage (hF.of_le (by simp)) hcomp hmp herg hβ_int
  let lamW := ⨍ y, β y ∂μ
  have hUB_ne : ((U : Set X) ∩ B).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : (U : Set X) ⊆ Bᶜ := fun x hx hB ↦ by
      have : x ∈ (∅ : Set X) := hemp ▸ ⟨hx, hB⟩; exact this
    have hpos : 0 < μ (U : Set X) := U.isOpen.measure_pos μ hU_ne
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hB_null.le) zero_le)
  have hβ_traj {x₀ : X} (hx₀U : x₀ ∈ (U : Set X)) (s : ℝ) :
      β (TauCeti.flowOf F s x₀) = foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F s x₀) :=
    Set.indicator_of_mem (isFlowInvariant_iff.mp hU_inv x₀ hx₀U s) _
  have hw_clv {x₀ : X} (hx₀U : x₀ ∈ (U : Set X)) (hx₀B : x₀ ∈ B) :
      IsCovariantLyapunovVector I F x₀ (foliationLineUnitVector Φ hk hmem hli ⟨x₀, hx₀U⟩) lamW := by
    have heq : (fun s ↦ foliationLineBeta Φ hk hmem hli (TauCeti.flowOf F s x₀)) =
        fun s ↦ β (TauCeti.flowOf F s x₀) := funext fun s ↦ (hβ_traj hx₀U s).symm
    exact isCovariantLyapunovVector_foliationLineUnitVector Φ hk hF hcomp hU_inv hnondeg hmem hli
      hx₀U (heq ▸ hB_int x₀ hx₀B) (heq ▸ hB_top x₀ hx₀B) (heq ▸ hB_bot x₀ hx₀B)
  have hlamW_range : lamW ∈ Set.range lam := by
    obtain ⟨x₀, hx₀U, hx₀B⟩ := hUB_ne
    by_contra hnot
    have hinj : Function.Injective (Fin.cons lamW lam) := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => exact False.elim (hnot ⟨j, (by simpa using hab : lamW = lam j).symm⟩)
      | succ i =>
        cases b using Fin.cases with
        | zero => exact False.elim (hnot ⟨i, by simpa using hab⟩)
        | succ j =>
          by_cases hij_eq : i = j
          · exact congrArg Fin.succ hij_eq
          · have hij : lam i = lam j := by simpa using hab
            obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp (hnondeg i).2).2 x₀ hx₀U
              (v i x₀) (v j x₀) ((hnondeg i).1.isCovariantLyapunovVector hx₀U)
              (hij ▸ (hnondeg j).1.isCovariantLyapunovVector hx₀U)
            have hli_v := (hli x₀ hx₀U).comp Fin.succ (Fin.succ_injective k)
            have hsum : (∑ t : Fin k,
                (if t = j then (1 : ℝ) else if t = i then -c else 0) • v t x₀) = 0 := by
              have h1 := Finset.add_sum_erase Finset.univ (fun t ↦
                  (if t = j then (1 : ℝ) else if t = i then -c else 0) • v t x₀)
                (Finset.mem_univ j)
              have hi_er : i ∈ Finset.univ.erase j :=
                Finset.mem_erase.mpr ⟨hij_eq, Finset.mem_univ _⟩
              have h2 := Finset.add_sum_erase (Finset.univ.erase j) (fun t ↦
                  (if t = j then (1 : ℝ) else if t = i then -c else 0) • v t x₀) hi_er
              have h3 : ∑ t ∈ (Finset.univ.erase j).erase i,
                  (if t = j then (1 : ℝ) else if t = i then -c else 0) • v t x₀ = 0 :=
                Finset.sum_eq_zero fun t ht ↦ by
                  have hti := (Finset.mem_erase.mp ht).1
                  have htj := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                  simp [htj, hti]
              simp only [ite_true, one_smul] at h1
              simp only [hij_eq, ite_false, ite_true, h3, add_zero] at h2
              rw [← h1, ← h2, hc, neg_smul, add_neg_cancel]
            have hcoef := Fintype.linearIndependent_iff.mp hli_v _ hsum j
            simp only [ite_true, one_ne_zero] at hcoef
    let w_x₀ : TangentSpace I x₀ := foliationLineUnitVector Φ hk hmem hli ⟨x₀, hx₀U⟩
    let ws : Fin (k + 1) → TangentSpace I x₀ := Fin.cons w_x₀ (fun i ↦ v i x₀)
    let lams : Fin (k + 1) → ℝ := Fin.cons lamW lam
    have hclvs : ∀ j : Fin (k + 1), IsCovariantLyapunovVector I F x₀ (ws j) (lams j) := fun j ↦ by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simpa only [ws, lams, w_x₀, Fin.cons_zero] using hw_clv hx₀U hx₀B
      · simpa only [ws, lams, Fin.cons_succ] using (hnondeg i).1.isCovariantLyapunovVector hx₀U
    have hli_ext := linearIndependent_of_isCovariantLyapunovVector (I := I) (F := F) hinj hclvs
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (foliationLineUnitVector_mem Φ hk hmem hli ⟨x₀, hx₀U⟩).2
    let coefs : Fin (k + 1) → ℝ := Fin.cons (1 : ℝ) (-c)
    have hsum : ∑ j : Fin (k + 1), coefs j • ws j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [coefs, ws, w_x₀, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, one_smul, neg_smul,
        Finset.sum_neg_distrib, hc, add_neg_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hli_ext coefs hsum 0
    simp [coefs] at h0
  obtain ⟨i₀, hi₀⟩ := hlamW_range
  have hv_on_B : ∀ y : U, (y : X) ∈ B → restrictVectorField U (v i₀) y ∈ Φ.distribution y := by
    intro y hyB
    have hwy_clv := hi₀ ▸ hw_clv y.2 hyB
    obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp (hnondeg i₀).2).2 y.1 y.2 _ _
      hwy_clv ((hnondeg i₀).1.isCovariantLyapunovVector y.2)
    obtain ⟨w_U, hw_DU, hw_eq⟩ := (foliationLineUnitVector_mem Φ hk hmem hli y).1
    have hw_U_eq : restrictVectorField U (v i₀) y = c • w_U := by
      rw [restrictVectorField_apply, hc, ← hw_eq, map_smul]
      exact congrArg (c • ·)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm_apply_apply w_U)
    exact hw_U_eq ▸ (Φ.distribution y).smul_mem c hw_DU
  have hv_all : ∀ x : U, restrictVectorField U (v i₀) x ∈ Φ.distribution x := by
    intro x
    have hD1 : TauCeti.IsContMDiffDistribution I ((1 : ℕ∞) : ℕ∞ω) 2 Φ.distribution :=
      Φ.isContMDiffDistribution.of_le Φ.one_le
    obtain ⟨Ψ, W, hΨ_open, hx_src, _, hΨ_c1, hΨ_flat, hΨ_inj⟩ :=
      Φ.isInvolutiveDistribution.exists_flatChart_extend (m := (1 : ℕ∞)) le_rfl (n := (2 : ℕ∞ω))
        (by norm_num) hD1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    have _ : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
    let vU := restrictVectorField U (v i₀)
    let f : U → E ⧸ W := fun y ↦ W.mkQL ((mfderiv I 𝓘(ℝ, E) Ψ y (vU y) : E))
    suffices hfx : f x = 0 from
      (mem_distribution_of_mkQL_mfderiv_eq_zero hΨ_flat hΨ_inj hx_src).mp hfx
    by_contra hfx_ne
    have hvU_cont : Continuous (fun y : U ↦ (⟨y, vU y⟩ : TangentBundle I U)) :=
      continuous_restrictVectorField_section (hnondeg i₀).1.continuousOn
    have hΨ_tan : ContinuousAt (tangentMap I 𝓘(ℝ, E) Ψ) ⟨x, vU x⟩ :=
      (hΨ_c1.contMDiffAt (hΨ_open.mem_nhds hx_src)).continuousAt_tangentMap le_rfl
    have hcomp_tan : ContinuousAt (fun y : U ↦ tangentMap I 𝓘(ℝ, E) Ψ ⟨y, vU y⟩) x :=
      hΨ_tan.comp_of_eq (hvU_cont.continuousAt (x := x)) rfl
    have hf_cont : ContinuousAt f x := W.mkQL.continuous.continuousAt.comp
      ((continuous_snd.comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous).continuousAt.comp hcomp_tan)
    obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hf_cont (isOpen_ne.mem_nhds hfx_ne)) (hΨ_open.mem_nhds hx_src))
    have hOX_open : IsOpen ((Subtype.val : U → X) '' O) :=
      U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap O hO_open
    have hOX_ne : ((Subtype.val : U → X) '' O).Nonempty := ⟨x.1, ⟨x, hxO, rfl⟩⟩
    have hOX_sub : (Subtype.val : U → X) '' O ⊆ Bᶜ := by
      rintro _ ⟨y, hyO, rfl⟩ hyB
      exact (hO_sub hyO).1 ((mem_distribution_of_mkQL_mfderiv_eq_zero hΨ_flat hΨ_inj
        (hO_sub hyO).2).mpr (hv_on_B y hyB))
    exact (hOX_open.measure_pos μ hOX_ne).ne'
      (le_antisymm ((measure_mono hOX_sub).trans hB_null.le) zero_le)
  refine ⟨i₀, fun x ↦ ?_⟩
  have hle : Submodule.span ℝ
      (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x]) ≤
      Φ.distribution x := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hmem x
    · exact hv_all x
  have hli2 : LinearIndependent ℝ ![restrictVectorField U F x, restrictVectorField U (v i₀) x] := by
    let idx : Fin 2 → Fin (k + 1) := ![0, i₀.succ]
    have hidx : Function.Injective idx := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · simp [idx] at hab; exact False.elim (Fin.succ_ne_zero i₀ hab.symm)
      · simp [idx] at hab
      · rfl
    have h2 : LinearIndependent ℝ ![F x.1, v i₀ x.1] := by
      convert (hli x.1 x.2).comp idx hidx using 1
      funext a; fin_cases a <;> rfl
    have heq : ![restrictVectorField U F x, restrictVectorField U (v i₀) x] =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toLinearMap ∘
          ![F x.1, v i₀ x.1] := by
      funext a; fin_cases a <;> simp [restrictVectorField_apply] <;> rfl
    rw [heq]; exact h2.map' _ (LinearEquiv.ker _)
  let S : Submodule ℝ (TangentSpace I x) :=
    Submodule.span ℝ (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x])
  have hdim_S : Module.finrank ℝ S = 2 := by
    dsimp only [S]; rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have hdim_eq : Module.finrank ℝ S = Module.finrank ℝ (Φ.distribution x) :=
    hdim_S.trans (Φ.finrank_distribution x).symm
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq).symm

/-- Integral-manifold and slice-chart refinement of the foliation-to-CLF converse for `m : ℕ∞`. -/
theorem prop_foliation_is_clf_foliation_sliceChart {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {m : ℕ∞} [IsManifold I ((m : ℕ∞ω) + 1) X] {U : TopologicalSpace.Opens X}
    (hU_ne : (U : Set X).Nonempty) (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hli : ∀ x ∈ (U : Set X), LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (hleaf : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩) :
    ∃ i₀ : Fin k,
      (∀ x : U, Φ.distribution x =
        Submodule.span ℝ (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x])) ∧
      (∀ x : U, ∃ (W : Submodule ℝ E) (Ψ : PartialDiffeomorph I 𝓘(ℝ, E) U E m)
        (V : TopologicalSpace.Opens W) (u : V) (f : V → U),
        Module.finrank ℝ W = 2 ∧ x ∈ Ψ.source ∧
          (∀ y ∈ Ψ.source, (Φ.distribution y).map (mfderiv I 𝓘(ℝ, E) Ψ y).toLinearMap = W) ∧
          f u = x ∧ Set.range f ⊆ Ψ.source ∧ Topology.IsEmbedding f ∧
          TauCeti.IsSliceChart Ψ.toOpenPartialHomeomorph (Set.range fun w : W ↦ Ψ x + (w : E))
            (Set.range f) ∧
          TauCeti.IsIntegralManifold 𝓘(ℝ, W) m Φ.distribution f) := by
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ∞ U := inferInstance
  obtain ⟨i₀, hi₀⟩ := prop_foliation_is_clf_foliation hU_ne Φ hk hF hcomp hmp herg hHS hnondeg hli
    hleaf
  have hm : 1 ≤ m := by exact_mod_cast Φ.one_le
  have hmr : (m : ℕ∞ω) + 1 ≤ ∞ := by norm_cast; exact le_top
  exact ⟨i₀, hi₀, fun x ↦
    Φ.isInvolutiveDistribution.exists_isIntegralManifold hm hmr Φ.isContMDiffDistribution x⟩

/-- Foliation-to-CLF converse assuming `F` is a `0`-CLF and the exponents `lam i` are pairwise
distinct and nonzero (automatic linear independence of `(F, v₀, ..., v_{k-1})`). -/
theorem prop_foliation_is_clf_foliation_of_distinct_le {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {m : ℕ∞ω} [IsManifold I (m + 1) X] {U : TopologicalSpace.Opens X}
    (hU_ne : (U : Set X).Nonempty) (Φ : TauCeti.Foliation I m U 2) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ)
    (hF_clf : IsCovariantLyapunovField I F (U : Set X) F 0)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ i : Fin k, lam i ≠ 0)
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F (U : Set X) (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F (U : Set X) (lam i))
    (hleaf : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩) :
    ∃ i₀ : Fin k, ∀ x : U, Φ.distribution x =
      Submodule.span ℝ
        (Set.range ![restrictVectorField U F x, restrictVectorField U (v i₀) x]) := by
  have hcons_inj : Function.Injective (Fin.cons (0 : ℝ) lam) := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (hlam_ne j (by simpa using hab.symm))
    | succ i =>
      cases b using Fin.cases with
      | zero => exact False.elim (hlam_ne i (by simpa using hab))
      | succ j => exact congrArg Fin.succ (hlam_inj (by simpa using hab))
  refine prop_foliation_is_clf_foliation hU_ne Φ hk hF hcomp hmp herg hHS hnondeg ?_ hleaf
  intro x hx
  refine linearIndependent_of_isCovariantLyapunovVector (I := I) (F := F) hcons_inj fun j ↦ ?_
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simpa only [Fin.cons_zero] using hF_clf.isCovariantLyapunovVector hx
  · simpa only [Fin.cons_succ] using (hnondeg i).1.isCovariantLyapunovVector hx

/-- Global manifold specialization (`U = ⊤`) of the foliation-to-CLF converse for a rank-2
foliation `Φ` on `X`. -/
theorem prop_foliation_is_clf_foliation_univ [Nonempty X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {m : ℕ∞ω} [IsManifold I (m + 1) X] (Φ : TauCeti.Foliation I m X 2)
    {k : ℕ} (hk : Module.finrank ℝ E = k + 1) {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F Set.univ (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F Set.univ (lam i))
    (hli : ∀ x : X, LinearIndependent ℝ (Fin.cons (F x) (fun i : Fin k ↦ v i x)))
    (hleaf : ∀ (x : X) (t : ℝ), Φ.SameLeaf x (TauCeti.flowOf F t x)) :
    ∃ i₀ : Fin k, ∀ x : X, Φ.distribution x = Submodule.span ℝ (Set.range ![F x, v i₀ x]) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by simp)
  let U : TopologicalSpace.Opens X := ⊤
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 U := IsManifold.of_le (n := ∞) (by simp)
  have hmin : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  let _ : IsManifold I (minSmoothness ℝ 2) X := hmin.symm ▸ inferInstance
  let _ : IsManifold I (minSmoothness ℝ 2) U := hmin.symm ▸ inferInstance
  have hinv_sm := ((TauCeti.SmoothEmbedding.id (I := I) (n := m + 1) (M := X)).isSmoothEmbedding
    ).codRestrict U fun _ ↦ trivial
  let e : U ≃ₘ^(m + 1)⟮I, I⟯ X :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := hinv_sm.contMDiff.congr fun x ↦
        Subtype.ext (TauCeti.SmoothEmbedding.id_apply x).symm }
  let D_top : (x : U) → Submodule ℝ (TangentSpace I x) := fun x ↦
    (Φ.distribution (e x)).comap (mfderiv I I e x).toLinearMap
  have h2le : (minSmoothness ℝ 2 : ℕ∞ω) ≤ m + 1 := by
    have h1 := Φ.one_le
    simpa [minSmoothness_of_isRCLikeNormedField, one_add_one_eq_two] using add_le_add_left h1 1
  let Φ_top : TauCeti.Foliation I m U 2 :=
    { one_le := Φ.one_le
      distribution := D_top
      isContMDiffDistribution := Φ.isContMDiffDistribution.comap_mfderiv e le_rfl
      isInvolutiveDistribution := (e.isInvolutiveDistribution_comap_mfderiv_iff h2le
        Φ.distribution).mpr Φ.isInvolutiveDistribution }
  have hleaf_top : ∀ (x : U) (t : ℝ),
      ∃ ht : TauCeti.flowOf F t (x : X) ∈ (U : Set X),
        Φ_top.SameLeaf x ⟨TauCeti.flowOf F t (x : X), ht⟩ := by
    intro x t
    refine ⟨trivial, ?_⟩
    change Φ_top.SameLeaf x (e.symm (TauCeti.flowOf F t x.1))
    refine (hleaf x.1 t).induction_on (motive := fun a b ↦ Φ_top.SameLeaf (e.symm a) (e.symm b))
      (fun a b hab ↦ ?_) (fun a ↦ TauCeti.Foliation.SameLeaf.refl Φ_top (e.symm a))
      (fun _ _ _ h ↦ h.symm) (fun _ _ _ _ _ h1 h2 ↦ h1.trans h2)
    rw [TauCeti.Foliation.joinedByTangentCurve_iff] at hab
    obtain ⟨γ, hγ_c1, hγ_tan, hγ0, hγ1⟩ := hab
    have h1le : (1 : ℕ∞ω) ≤ m + 1 := Φ.one_le.trans le_self_add
    have hcomp_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (e.symm ∘ γ) (Icc 0 1) :=
      (e.symm.contMDiff.of_le h1le).comp_contMDiffOn hγ_c1
    refine TauCeti.Foliation.JoinedByTangentCurve.sameLeaf
      (TauCeti.Foliation.joinedByTangentCurve_iff.mpr
        ⟨e.symm ∘ γ, hcomp_c1, fun s hs ↦ ?_, congrArg e.symm hγ0, congrArg e.symm hγ1⟩)
    have hmd_g : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (e.symm ∘ γ) (Icc 0 1) s :=
      hcomp_c1.mdifferentiableOn one_ne_zero s hs
    have hvel := TauCeti.Manifold.curveVelocityWithin_map (f := (Subtype.val : U → X))
      (contMDiff_subtype_val (I := I) (U := U) |>.contMDiffAt.mdifferentiableAt one_ne_zero)
      (uniqueDiffOn_Icc zero_lt_one s hs) hmd_g
    have hcomp_eq : (Subtype.val : U → X) ∘ (e.symm ∘ γ) = γ :=
      funext fun r ↦ e.apply_symm_apply (γ r)
    rw [hcomp_eq] at hvel
    change mfderiv I I (Subtype.val : U → X) ((e.symm ∘ γ) s)
        (TauCeti.Manifold.curveVelocityWithin I (e.symm ∘ γ) (Icc 0 1) s) ∈
      Φ.distribution (γ s)
    rw [← hvel]
    exact hγ_tan s hs
  obtain ⟨i₀, hi₀⟩ := prop_foliation_is_clf_foliation (U := U) Set.univ_nonempty Φ_top hk hF hcomp
    hmp herg hHS (fun i ↦ ⟨(hnondeg i).1, (hnondeg i).2⟩) (fun x _ ↦ hli x) hleaf_top
  refine ⟨i₀, fun x ↦ ?_⟩
  have hmap := congrArg (Submodule.map
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, trivial⟩).toLinearMap) (hi₀ ⟨x, trivial⟩)
  have hlhs : (Φ_top.distribution ⟨x, trivial⟩).map
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, trivial⟩).toLinearMap =
      Φ.distribution x := by
    ext w
    rw [Submodule.mem_map]
    refine ⟨?_, fun hw ↦ ⟨(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, trivial⟩).symm w,
      ?_, (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, trivial⟩).apply_symm_apply w⟩⟩
    · rintro ⟨u, hu, rfl⟩
      have hmfd : mfderiv I I e ⟨x, trivial⟩ u =
          TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, trivial⟩ u := by
        change mfderiv I I Subtype.val ⟨x, trivial⟩ u = _
        rw [TauCeti.Manifold.mfderiv_subtype_val ⟨x, trivial⟩]; rfl
      exact hmfd ▸ hu
    · change mfderiv I I Subtype.val ⟨x, trivial⟩ _ ∈ Φ.distribution x
      rw [TauCeti.Manifold.mfderiv_subtype_val ⟨x, trivial⟩]
      simpa using hw
  have hrhs : (Submodule.span ℝ (Set.range
        ![restrictVectorField U F ⟨x, trivial⟩, restrictVectorField U (v i₀) ⟨x, trivial⟩])).map
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, trivial⟩).toLinearMap =
      Submodule.span ℝ (Set.range ![F x, v i₀ x]) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1; ext w; simp only [Set.mem_range, Function.comp_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, by fin_cases j <;> simpa using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, by fin_cases j <;> simpa using hj⟩⟩
  exact hlhs.symm.trans (hmap.trans hrhs)

/-- Global manifold specialization (`U = ⊤`) of the foliation-to-CLF converse assuming `F` is a
`0`-CLF and the exponents `lam i` are pairwise distinct and nonzero. -/
theorem prop_foliation_is_clf_foliation_univ_of_distinct_le [Nonempty X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {m : ℕ∞ω} [IsManifold I (m + 1) X]
    (Φ : TauCeti.Foliation I m X 2) {k : ℕ} (hk : Module.finrank ℝ E = k + 1)
    {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ)
    (hF_clf : IsCovariantLyapunovField I F Set.univ F 0)
    {v : Fin k → (x : X) → TangentSpace I x} {lam : Fin k → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ i : Fin k, lam i ≠ 0)
    (hnondeg : ∀ i : Fin k, IsCovariantLyapunovField I F Set.univ (v i) (lam i) ∧
      IsNondegenerateLyapunovExponentOn I F Set.univ (lam i))
    (hleaf : ∀ (x : X) (t : ℝ), Φ.SameLeaf x (TauCeti.flowOf F t x)) :
    ∃ i₀ : Fin k, ∀ x : X, Φ.distribution x = Submodule.span ℝ (Set.range ![F x, v i₀ x]) := by
  have hcons_inj : Function.Injective (Fin.cons (0 : ℝ) lam) := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (hlam_ne j (by simpa using hab.symm))
    | succ i =>
      cases b using Fin.cases with
      | zero => exact False.elim (hlam_ne i (by simpa using hab))
      | succ j => exact congrArg Fin.succ (hlam_inj (by simpa using hab))
  refine prop_foliation_is_clf_foliation_univ Φ hk hF hcomp hmp herg hHS hnondeg ?_ hleaf
  intro x
  refine linearIndependent_of_isCovariantLyapunovVector (I := I) (F := F) hcons_inj fun j ↦ ?_
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simpa only [Fin.cons_zero] using hF_clf.isCovariantLyapunovVector (mem_univ x)
  · simpa only [Fin.cons_succ] using (hnondeg i).1.isCovariantLyapunovVector (mem_univ x)

end Proposition72

end Papers.arxiv_2301_12543
