module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.ExponentialGrowth

/-!
# Categorical Topological Entropy, Thermodynamic Limit, and Witness Dynamics

This module formalizes the diameter left Kan extensions, the $\varepsilon \to 0^+$ limit bridge,
Corollary 1 of `arXiv:2301.09205` (*The categorical basis of dynamical entropy* by Suddhasattwa
Das), compact diameter-$1$ sharpness counterexamples, and a positive-finite entropy witness
(`2023_09_24_ec.tex`, Corollary 1 `\label{cor:thermo}`,
Equations `(5)`, `(14)`, and `(24)`).
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Filter Dynamics
open scoped ENNReal Topology Papers.arxiv_2301_09205

/-! ### Diameter left Kan extension colimit, right-hand limit bridge, and Corollary 1 -/

section DiameterLeftKanAndThermodynamicLimit
section LeftKanUnitScale

variable {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]

/-- Pointwise left Kan extension of `coverEntropyFunctor hT ⋙ logLimSupFunctor` along
`diamFunctor Ω hdiam` into `UnitScaleCat ⥤ EReal`. -/
noncomputable def diamCoverEntropyUnitFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) : UnitScaleCat ⥤ EReal :=
  Monotone.functor (f := fun e ↦ ⨆ (α : OpenCover Ω) (_ : (diamFunctor Ω hdiam).obj α ≤ e),
    (coverEntropyFunctor hT ⋙ logLimSupFunctor).obj α)
    fun _ _ hue ↦ iSup₂_mono' fun α hα ↦ ⟨α, hα.trans hue, le_rfl⟩

/-- Definitional evaluation of `diamCoverEntropyUnitFunctor` on objects. -/
theorem diamCoverEntropyUnitFunctor_obj_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) (e : UnitScaleCat) :
    (diamCoverEntropyUnitFunctor hdiam hT).obj e =
      ⨆ (α : OpenCover Ω) (_ : (diamFunctor Ω hdiam).obj α ≤ e),
        (coverEntropyFunctor hT ⋙ logLimSupFunctor).obj α := rfl

@[simp, grind =] theorem diamCoverEntropyUnitFunctor_obj
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T)
    (e : UnitScaleCat) : (diamCoverEntropyUnitFunctor hdiam hT).obj e =
      ⨆ (α : OpenCover Ω) (_ : unitScaleVal e ≤ coverDiam α),
        logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α) := rfl

/-- Left extension of `coverEntropyFunctor hT ⋙ logLimSupFunctor` along `diamFunctor Ω hdiam`. -/
noncomputable def diamCoverEntropyLeftExtension (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) :
    Functor.LeftExtension (diamFunctor Ω hdiam) (coverEntropyFunctor hT ⋙ logLimSupFunctor) :=
  Functor.LeftExtension.mk (diamCoverEntropyUnitFunctor hdiam hT)
    { app := fun α ↦ homOfLE (le_iSup₂_of_le α
        (le_rfl : (diamFunctor Ω hdiam).obj α ≤ (diamFunctor Ω hdiam).obj α) le_rfl)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `diamCoverEntropyLeftExtension hdiam hT` is a pointwise left Kan extension. -/
noncomputable def isPointwiseLeftKanExtensionDiamCoverEntropy
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T) :
    (diamCoverEntropyLeftExtension hdiam hT).IsPointwiseLeftKanExtension := fun _ ↦
  { desc := fun s ↦ homOfLE <| iSup₂_le fun _ hα ↦
      leOfHom (s.ι.app (CostructuredArrow.mk (homOfLE hα)))
    fac := fun _ _ ↦ Subsingleton.elim _ _, uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `diamCoverEntropyUnitFunctor hdiam hT` is the left Kan extension along `diamFunctor Ω hdiam`. -/
instance instIsLeftKanExtensionDiamCoverEntropyUnitFunctor
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T) :
    (diamCoverEntropyUnitFunctor hdiam hT).IsLeftKanExtension
      (diamCoverEntropyLeftExtension hdiam hT).hom :=
  (isPointwiseLeftKanExtensionDiamCoverEntropy hdiam hT).isLeftKanExtension

/-- By `colimit_leftKan_eq_colimit`, the colimit of `diamCoverEntropyUnitFunctor hdiam hT` over
`UnitScaleCat` equals the colimit of `coverEntropyFunctor hT ⋙ logLimSupFunctor` over
`OpenCover Ω`. -/
theorem colimit_diamCoverEntropyUnitFunctor_eq (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) :
    Limits.colimit (diamCoverEntropyUnitFunctor hdiam hT) =
      Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) :=
  colimit_leftKan_eq_colimit (diamFunctor Ω hdiam)
    (coverEntropyFunctor hT ⋙ logLimSupFunctor) (diamCoverEntropyUnitFunctor hdiam hT)
    (diamCoverEntropyLeftExtension hdiam hT).hom

/-- Restriction of `diamCoverEntropyUnitFunctor hdiam hT` to positive scales `EpsCat` along
`epsToUnitScale`. -/
noncomputable def diamCoverEntropyFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) : EpsCat ⥤ EReal :=
  epsToUnitScale ⋙ diamCoverEntropyUnitFunctor hdiam hT

/-- Definitional unfolding of `diamCoverEntropyFunctor`. -/
theorem diamCoverEntropyFunctor_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) :
    diamCoverEntropyFunctor hdiam hT = epsToUnitScale ⋙ diamCoverEntropyUnitFunctor hdiam hT := rfl

@[simp, grind =] theorem diamCoverEntropyFunctor_obj (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) (e : EpsCat) :
    (diamCoverEntropyFunctor hdiam hT).obj e =
      ⨆ (α : OpenCover Ω) (_ : epsVal e ≤ coverDiam α),
        logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α) := rfl

end LeftKanUnitScale

section DiamColimitAndBridges

private lemma nonempty_of_diam_univ_eq_one {Ω : Type*} [PseudoMetricSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) = 1) : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), Metric.diam_empty] at hdiam; norm_num at hdiam

private lemma logLimSup_coverEntropy_le_zero_of_coverDiam_eq_zero {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] {T : Ω → Ω} (hT : Continuous T) {α : OpenCover Ω}
    (h0 : coverDiam α = 0) : logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α) ≤ 0 := by
  classical
  have hsub : ∀ S ∈ α.sets, S.Subsingleton := fun S hS x hx y hy ↦ dist_le_zero.mp <|
    (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ S)) hx hy).trans
      ((diam_le_coverDiam_of_mem hS).trans_eq h0)
  obtain ⟨G, hGC, hcov, _⟩ := (subcoverMincard_finite_iff _ _).mp
    (subcoverMincard_lt_top_of_isCompact isCompact_univ α.isOpenCover_univ)
  have hfin_univ : (Set.univ : Set Ω).Finite :=
    (G.finite_toSet.biUnion fun A hA ↦ (hsub A (hGC hA)).finite).subset hcov
  let F₀ : Finset Ω := hfin_univ.toFinset
  have hF₀_pos : 0 < F₀.card := Finset.card_pos.mpr
    (let ⟨x₀⟩ := ‹Nonempty Ω›; ⟨x₀, hfin_univ.mem_toFinset.mpr (Set.mem_univ x₀)⟩)
  have hbound (n : ℕ) : ((coverEntropyFunctor hT).obj α).obj n ≤ (F₀.card : ℝ≥0∞) := by
    rw [coverEntropyFunctor_obj_obj]
    have hcov_n := (α.isOpenCover_univ.dynSetCover_univ hT Set.univ n).isSetCover
    choose E hEmem hxE using fun x : Ω ↦
      Set.mem_sUnion.mp (isSetCover_iff.mp hcov_n (Set.mem_univ x))
    let H : Finset (Set Ω) := F₀.image E
    have hH_sub : (H : Set (Set Ω)) ⊆ dynSetCover T α.sets n := fun A hA ↦ by
      rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩; exact hEmem x
    have hH_cov : (Set.univ : Set Ω) ⊆ ⋃ A ∈ H, A := fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨E x, Finset.mem_image_of_mem E (hfin_univ.mem_toFinset.mpr hx), hxE x⟩
    exact ENat.toENNReal_mono
      ((subcoverMincard_le_card hH_sub hH_cov).trans (WithTop.coe_le_coe.mpr Finset.card_image_le))
  rw [logLimSupFunctor_obj]
  exact (ExpGrowth.expGrowthSup_monotone hbound).trans_eq
    (ExpGrowth.expGrowthSup_const (Nat.cast_ne_zero.mpr hF₀_pos.ne') (ENNReal.natCast_ne_top _))

private lemma zero_le_logLimSup_trivialOpenCover {Ω : Type*} [TopologicalSpace Ω] [Nonempty Ω]
    {T : Ω → Ω} (hT : Continuous T) :
    0 ≤ logLimSupFunctor.obj ((coverEntropyFunctor hT).obj (trivialOpenCover Ω)) := by
  rw [logLimSupFunctor_obj, ← ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top]
  refine ExpGrowth.expGrowthSup_monotone fun n ↦ ?_
  rw [coverEntropyFunctor_obj_obj]
  simpa using ENat.toENNReal_mono (one_le_subcoverMincard_iff.mpr (Set.univ_nonempty (α := Ω)))

/-- On a compact metric space `Ω` of diameter $1$ with continuous `T : Ω → Ω`, restricting the
diameter left Kan extension from `UnitScaleCat` to `EpsCat` preserves the colimit:
`Limits.colimit (diamCoverEntropyFunctor hdiam.le hT) =
Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor)`. -/
theorem colimit_diamCoverEntropyFunctor_eq {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) = 1) {T : Ω → Ω} (hT : Continuous T) :
    Limits.colimit (diamCoverEntropyFunctor hdiam.le hT) =
      Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) := by
  refine le_antisymm ?_ ?_
  · rw [← colimit_diamCoverEntropyUnitFunctor_eq hdiam.le hT, diamCoverEntropyFunctor_def]
    exact leOfHom (Limits.colimit.pre (diamCoverEntropyUnitFunctor hdiam.le hT) epsToUnitScale)
  · have hne : Nonempty Ω := nonempty_of_diam_univ_eq_one hdiam
    rw [Limits.CompleteLattice.colimit_eq_iSup, Limits.CompleteLattice.colimit_eq_iSup]
    refine iSup_le fun α ↦ ?_
    change logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α) ≤
      ⨆ e : EpsCat, (diamCoverEntropyFunctor hdiam.le hT).obj e
    rcases (coverDiam_nonneg α).eq_or_lt with h0 | hpos
    · have hle0 := @logLimSup_coverEntropy_le_zero_of_coverDiam_eq_zero Ω _ _ hne T hT α h0.symm
      have h0le := @zero_le_logLimSup_trivialOpenCover Ω _ hne T hT
      have htriv : coverDiam (trivialOpenCover Ω) = 1 := by
        rw [coverDiam_def, sets_trivialOpenCover, Set.image_singleton, csSup_singleton, hdiam]
      refine (hle0.trans h0le).trans (le_trans ?_ (le_iSup _ oneEps))
      rw [diamCoverEntropyFunctor_obj]
      exact le_iSup₂_of_le (trivialOpenCover Ω) (by rw [epsVal_oneEps, htriv]) le_rfl
    · let e : EpsCat := mkEps (coverDiam α) hpos (coverDiam_le_one hdiam.le α)
      exact le_iSup_of_le e (by
        rw [diamCoverEntropyFunctor_obj]; exact le_iSup₂_of_le α (by rw [epsVal_mkEps]) le_rfl)

/-- For any topological space `Ω` and continuous `T : Ω → Ω`, the categorical colimit of
`coverEntropyFunctor hT ⋙ logLimSupFunctor` equals `Dynamics.akmEntropy T Set.univ`. -/
theorem colimit_coverEntropyFunctor_eq_akmEntropy {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) :
    Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) = akmEntropy T Set.univ := by
  rw [Limits.CompleteLattice.colimit_eq_iSup, akmEntropy_def]
  exact le_antisymm
    (iSup_le fun α ↦ (logLimSupFunctor_coverEntropyFunctor_obj hT α).trans_le
      (le_iSup₂_of_le α.sets α.isOpenCover_univ le_rfl))
    (iSup₂_le fun U hU ↦ (logLimSupFunctor_coverEntropyFunctor_obj hT ⟨U, hU⟩).symm.trans_le
      (le_iSup (coverEntropyFunctor hT ⋙ logLimSupFunctor).obj ⟨U, hU⟩))

/-- For any topological space `Ω` and continuous `T : Ω → Ω`, the categorical colimit of
`coverEntropyFunctor hT ⋙ logLimInfFunctor` equals `Dynamics.akmEntropyInf T Set.univ`. -/
theorem colimit_coverEntropyFunctor_logLimInf_eq_akmEntropyInf {Ω : Type*} [TopologicalSpace Ω]
    {T : Ω → Ω} (hT : Continuous T) :
    Limits.colimit (coverEntropyFunctor hT ⋙ logLimInfFunctor) = akmEntropyInf T Set.univ := by
  rw [Limits.CompleteLattice.colimit_eq_iSup, akmEntropyInf_def]
  exact le_antisymm
    (iSup_le fun α ↦ (logLimInfFunctor_coverEntropyFunctor_obj hT α).trans_le
      (le_iSup₂_of_le α.sets α.isOpenCover_univ le_rfl))
    (iSup₂_le fun U hU ↦ (logLimInfFunctor_coverEntropyFunctor_obj hT ⟨U, hU⟩).symm.trans_le
      (le_iSup (coverEntropyFunctor hT ⋙ logLimInfFunctor).obj ⟨U, hU⟩))

/-- Real-parameterized wrapper extending any functor `G : EpsCat ⥤ EReal` to `ℝ → EReal` by `0`
outside `Set.Ioc (0 : ℝ) 1`, used to express right-hand limits as $\varepsilon \to 0^+$. -/
noncomputable def epsRightLimitFun (G : EpsCat ⥤ EReal) (ε : ℝ) : EReal :=
  if h : ε ∈ Set.Ioc (0 : ℝ) 1 then G.obj (mkEps ε h.1 h.2) else 0

/-- Definitional unfolding of `epsRightLimitFun`. -/
theorem epsRightLimitFun_def (G : EpsCat ⥤ EReal) (ε : ℝ) :
    epsRightLimitFun G ε =
      if h : ε ∈ Set.Ioc (0 : ℝ) 1 then G.obj (mkEps ε h.1 h.2) else 0 := rfl

@[simp, grind =] theorem epsRightLimitFun_of_mem_Ioc (G : EpsCat ⥤ EReal) {ε : ℝ}
    (h : ε ∈ Set.Ioc (0 : ℝ) 1) : epsRightLimitFun G ε = G.obj (mkEps ε h.1 h.2) := by
  simp [epsRightLimitFun, h]

/-- Outside `Set.Ioc (0 : ℝ) 1`, `epsRightLimitFun G ε` evaluates to `0`. -/
theorem epsRightLimitFun_of_notMem_Ioc (G : EpsCat ⥤ EReal) {ε : ℝ} (h : ε ∉ Set.Ioc (0 : ℝ) 1) :
    epsRightLimitFun G ε = 0 := by simp [epsRightLimitFun, h]

/-- For every functor `G : EpsCat ⥤ EReal`, `epsRightLimitFun G ε` converges as
$\varepsilon \to 0^+$ (`nhdsWithin 0 (Set.Ioi 0)`) to the categorical colimit `Limits.colimit G`. -/
theorem tendsto_epsRightLimitFun_nhdsWithin_zero (G : EpsCat ⥤ EReal) :
    Tendsto (epsRightLimitFun G) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Limits.colimit G)) := by
  rw [Limits.CompleteLattice.colimit_eq_iSup, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨e₀, he₀⟩ := lt_iSup_iff.mp ha
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (epsVal_pos e₀))) fun ε hε ↦ ?_
    have hIoc : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le.trans (epsVal_le_one e₀)⟩
    change a < epsRightLimitFun G ε; rw [epsRightLimitFun_of_mem_Ioc G hIoc]
    exact he₀.trans_le (G.monotone (eps_le_iff.mpr hε.2.le))
  · refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)) fun ε hε ↦ ?_
    have hIoc : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
    change epsRightLimitFun G ε < b; rw [epsRightLimitFun_of_mem_Ioc G hIoc]
    exact (le_iSup G.obj (mkEps ε hIoc.1 hIoc.2)).trans_lt hb

private lemma tendsto_of_eqOn_Ioc {G : EpsCat ⥤ EReal} {f : ℝ → EReal} {l : EReal}
    (hcol : Limits.colimit G = l)
    (heq : ∀ ε (hε : ε ∈ Set.Ioc (0 : ℝ) 1), G.obj (mkEps ε hε.1 hε.2) = f ε) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 l) := by
  rw [← hcol]; refine (tendsto_epsRightLimitFun_nhdsWithin_zero G).congr' ?_
  refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one))
    fun ε hε ↦ (epsRightLimitFun_of_mem_Ioc G ⟨hε.1, hε.2.le⟩).trans (heq ε ⟨hε.1, hε.2.le⟩)

/-- Categorical equivalence of topological entropy definitions: on any compact metric space `Ω` of
diameter $1$ with continuous self-map `T : Ω → Ω`, the categorical colimits of diameter-qualified
open-cover entropy, open-cover entropy, metric-spanning entropy, and metric-separation entropy (for
both `limsup` and `liminf` growth functors) all coincide, and equal `Dynamics.akmEntropy T Set.univ`
and `Dynamics.coverEntropy T Set.univ`. -/
theorem colimit_topologicalEntropy_eq {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) = 1) {T : Ω → Ω} (hT : Continuous T) :
    Limits.colimit (diamCoverEntropyFunctor hdiam.le hT) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (coverEntropyFunctor hT ⋙ logLimInfFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureTwoFunctor Ω T ⋙ logLimSupFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureTwoFunctor Ω T ⋙ logLimInfFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureThreeFunctor Ω T ⋙ logLimSupFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (pressureThreeFunctor Ω T ⋙ logLimInfFunctor) =
        Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) ∧
      Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) = akmEntropy T Set.univ ∧
      Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) = coverEntropy T Set.univ := by
  obtain ⟨hcov_inf, hp2_sup, hp2_inf, hp3_sup, hp3_inf⟩ := colimit_sixfold_entropy_eq hT
  have hakm := colimit_coverEntropyFunctor_eq_akmEntropy hT
  exact ⟨colimit_diamCoverEntropyFunctor_eq hdiam hT, hcov_inf, hp2_sup, hp2_inf, hp3_sup, hp3_inf,
    hakm, hakm.trans (akmEntropy_eq_coverEntropy isCompact_univ (Set.mapsTo_univ T _))⟩

/-- Analytic `Filter.Tendsto` equivalence of topological entropy definitions: on any compact metric
space `Ω` of diameter $1$ with continuous self-map `T : Ω → Ω`, the diameter-threshold open-cover
entropy and both the upper and lower exponential growth rates of metric spanning and metric
separation converge as $\varepsilon \to 0^+$ to the common open-cover supremum
$\sup_\alpha \overline{\mathrm{LogLim}}(H(\alpha)) = h_{\mathrm{top}}(T, \Omega)$. -/
theorem tendsto_topologicalEntropy_fourfold {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) = 1) {T : Ω → Ω} (hT : Continuous T) :
    let hTop : EReal := ⨆ α : OpenCover Ω, logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α)
    hTop = coverEntropy T Set.univ ∧
      Tendsto (fun ε : ℝ ↦ ⨆ (α : OpenCover Ω) (_ : ε ≤ coverDiam α),
          logLimSupFunctor.obj ((coverEntropyFunctor hT).obj α))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 hTop) ∧
      Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦ (metricSpanMincard T Set.univ n ε : ℝ≥0∞))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 hTop) ∧
      Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthInf fun n ↦ (metricSpanMincard T Set.univ n ε : ℝ≥0∞))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 hTop) ∧
      Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦ (metricSepMaxcard T Set.univ n ε : ℝ≥0∞))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 hTop) ∧
      Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthInf fun n ↦ (metricSepMaxcard T Set.univ n ε : ℝ≥0∞))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 hTop) := by
  intro hTop
  obtain ⟨hdiam_col, _, hp2_sup, hp2_inf, hp3_sup, hp3_inf, _, hcov_eq⟩ :=
    colimit_topologicalEntropy_eq hdiam hT
  have hhTop : Limits.colimit (coverEntropyFunctor hT ⋙ logLimSupFunctor) = hTop :=
    Limits.CompleteLattice.colimit_eq_iSup (coverEntropyFunctor hT ⋙ logLimSupFunctor)
  exact ⟨hhTop.symm.trans hcov_eq, tendsto_of_eqOn_Ioc (hdiam_col.trans hhTop) fun _ _ ↦ rfl,
    tendsto_of_eqOn_Ioc (hp2_sup.trans hhTop) fun _ _ ↦ rfl,
    tendsto_of_eqOn_Ioc (hp2_inf.trans hhTop) fun _ _ ↦ rfl,
    tendsto_of_eqOn_Ioc (hp3_sup.trans hhTop) fun _ _ ↦ rfl,
    tendsto_of_eqOn_Ioc (hp3_inf.trans hhTop) fun _ _ ↦ rfl⟩
end DiamColimitAndBridges
end DiameterLeftKanAndThermodynamicLimit

/-! ### Counterexamples for `pressureOneFunctor` and `LogLim` non-commutation -/

section PressureOneCounterexamples

/-- Open cover of `Set.Icc (0 : ℝ) 1` consisting of `Metric.ball 0 (3 / 5)` together with all open
balls of radius `1 / (5 * (k + 1))`. -/
noncomputable def fineTailUnitIntervalCover (k : ℕ) : OpenCover (Set.Icc (0 : ℝ) 1) where
  sets := insert (Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5))
    (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ Metric.ball x (1 / (5 * ((k : ℝ) + 1))))
  isOpenCover_univ := isOpenCover_iff.mpr
    ⟨by rintro _ (rfl | ⟨_, rfl⟩) <;> exact Metric.isOpen_ball,
      isSetCover_iff.mpr fun x _ ↦ Set.mem_sUnion.mpr
        ⟨Metric.ball x (1 / (5 * ((k : ℝ) + 1))), Or.inr ⟨x, rfl⟩,
          Metric.mem_ball_self (by positivity)⟩⟩

/-- Definitional unfolding of `fineTailUnitIntervalCover` on underlying set families. -/
theorem fineTailUnitIntervalCover_def (k : ℕ) :
    (fineTailUnitIntervalCover k).sets =
      insert (Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5))
        (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ Metric.ball x (1 / (5 * ((k : ℝ) + 1)))) := rfl

@[simp, grind =] theorem sets_fineTailUnitIntervalCover (k : ℕ) :
    (fineTailUnitIntervalCover k).sets =
      insert (Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5))
        (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ Metric.ball x (1 / (5 * ((k : ℝ) + 1)))) := rfl

/-- For every `k : ℕ`, `fineTailUnitIntervalCover k` has cover diameter at least $1 / 2$. -/
theorem half_le_coverDiam_fineTailUnitIntervalCover (k : ℕ) :
    1 / 2 ≤ coverDiam (fineTailUnitIntervalCover k) := by
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5) :=
    Metric.mem_ball_self (by norm_num)
  have hmid : mid ∈ Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5) :=
    Metric.mem_ball.mpr (by change |(1 / 2 : ℝ) - 0| < 3 / 5; norm_num)
  exact ((show (1 / 2 : ℝ) = dist (0 : Set.Icc (0 : ℝ) 1) mid by
      change (1 / 2 : ℝ) = |(0 : ℝ) - 1 / 2|; norm_num).trans_le <|
    Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) h0 hmid).trans
    (diam_le_coverDiam_of_mem (by rw [sets_fineTailUnitIntervalCover]; exact Set.mem_insert _ _))

/-- Under $T = \mathrm{id}$ on `Set.Icc (0 : ℝ) 1`, every positive iterate $m + 1$ of
`fineTailUnitIntervalCover k` has covering complexity at least $k + 1$. -/
theorem natCast_succ_le_coverEntropyFunctor_fineTailUnitIntervalCover (k m : ℕ) :
    ((k + 1 : ℕ) : ℝ≥0∞) ≤
      ((coverEntropyFunctor continuous_id).obj (fineTailUnitIntervalCover k)).obj (m + 1) := by
  classical
  let δ : ℝ := 1 / (5 * ((k : ℝ) + 1)); have hδ_pos : 0 < δ := by positivity
  let p : Fin (k + 1) → Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨3 / 5 + (j : ℝ) * (2 * δ), by positivity, by
    have hj : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast j.2.le
    have htop : ((k : ℝ) + 1) * (2 * δ) = 2 / 5 := by dsimp [δ]; field_simp
    nlinarith⟩
  have hp_not_b0 (j : Fin (k + 1)) (hj : p j ∈ Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5)) :
      False := by
    rw [Metric.mem_ball] at hj; change |3 / 5 + (j : ℝ) * (2 * δ) - 0| < 3 / 5 at hj
    rw [sub_zero, abs_of_nonneg (by positivity)] at hj
    linarith [show 0 ≤ (j : ℝ) * (2 * δ) by positivity]
  have hp_sep {i j : Fin (k + 1)} {x : Set.Icc (0 : ℝ) 1}
      (hi : p i ∈ Metric.ball x δ) (hj : p j ∈ Metric.ball x δ) : i = j := by
    by_contra hij
    have hlt : dist (p i) (p j) < 2 * δ := (dist_triangle_right (p i) (p j) x).trans_lt
      (by linarith [Metric.mem_ball.mp hi, Metric.mem_ball.mp hj])
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdist : dist (p i) (p j) = |(i : ℝ) - (j : ℝ)| * (2 * δ) := by
      change |3 / 5 + (i : ℝ) * (2 * δ) - (3 / 5 + (j : ℝ) * (2 * δ))| = _
      rw [show 3 / 5 + (i : ℝ) * (2 * δ) - (3 / 5 + (j : ℝ) * (2 * δ)) =
        ((i : ℝ) - (j : ℝ)) * (2 * δ) by ring, abs_mul, abs_of_pos (mul_pos zero_lt_two hδ_pos)]
    nlinarith
  obtain ⟨G, hGC, hcov, hcard⟩ := (subcoverMincard_finite_iff _ _).mp
    (subcoverMincard_lt_top_of_isCompact isCompact_univ
      (fineTailUnitIntervalCover k).isOpenCover_univ)
  choose f hfG hpf using fun j : Fin (k + 1) ↦ Set.mem_iUnion₂.mp (hcov (Set.mem_univ (p j)))
  have hfinj : Set.InjOn f (Finset.univ : Finset (Fin (k + 1))) := fun i _ j _ hij ↦ by
    have hmem := hGC (hfG i); rw [sets_fineTailUnitIntervalCover] at hmem
    rcases hmem with h0 | ⟨x, hx⟩
    · exact (hp_not_b0 i (h0 ▸ hpf i)).elim
    · exact hp_sep (by rw [show Metric.ball x δ = f i from hx]; exact hpf i)
        (by rw [show Metric.ball x δ = f j from hx.trans hij]; exact hpf j)
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (G.card : ℕ∞) := Nat.cast_le.mpr
    (by simpa [Finset.card_fin] using Finset.card_le_card_of_injOn f (fun j _ ↦ hfG j) hfinj)
  rw [coverEntropyFunctor_obj_obj, ← ENat.toENNReal_coe]
  refine ENat.toENNReal_mono ((hle.trans_eq hcard).trans ?_)
  simpa only [dynSetCover_one] using subcoverMincard_dynSetCover_monotone id Set.univ
    (fineTailUnitIntervalCover k).sets (Nat.succ_le_succ (Nat.zero_le m))

private lemma pressureOneFunctor_unitInterval_id_half_succ_eq_top (m : ℕ) :
    ((pressureOneFunctor diam_univ_unitInterval.le continuous_id).obj
      (mkEps (1 / 2) (by norm_num) (by norm_num))).obj (m + 1) = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun k ↦ ((show (k : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) by
    exact_mod_cast Nat.le_succ k).trans
    (natCast_succ_le_coverEntropyFunctor_fineTailUnitIntervalCover k m)).trans ?_
  rw [pressureOneFunctor_obj_obj]
  exact le_iSup₂_of_le (fineTailUnitIntervalCover k)
    (by rw [epsVal_mkEps]; exact half_le_coverDiam_fineTailUnitIntervalCover k) le_rfl

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$, post-composing `pressureOneFunctor` with
`logLimSupFunctor` has colimit `⊤`. -/
theorem colimit_pressureOneFunctor_logLimSup_unitInterval_id_eq_top :
    Limits.colimit
      (pressureOneFunctor diam_univ_unitInterval.le continuous_id ⋙ logLimSupFunctor) = ⊤ := by
  let eHalf : EpsCat := mkEps (1 / 2) (by norm_num) (by norm_num)
  have hev : ((pressureOneFunctor diam_univ_unitInterval.le continuous_id).obj eHalf).obj =ᶠ[atTop]
      ⊤ := eventually_atTop.mpr ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact pressureOneFunctor_unitInterval_id_half_succ_eq_top m⟩
  have htop : (pressureOneFunctor diam_univ_unitInterval.le continuous_id ⋙
      logLimSupFunctor).obj eHalf = ⊤ := by
    change ExpGrowth.expGrowthSup _ = ⊤
    rw [ExpGrowth.expGrowthSup_congr hev, ExpGrowth.expGrowthSup_top]
  rw [Limits.CompleteLattice.colimit_eq_iSup, eq_top_iff]
  exact le_iSup_of_le eHalf htop.ge

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$, the open-cover topological entropy colimit
`Limits.colimit (coverEntropyFunctor continuous_id ⋙ logLimSupFunctor)` equals `0`. -/
theorem colimit_coverEntropyFunctor_logLimSup_unitInterval_id_eq_zero :
    Limits.colimit
      (coverEntropyFunctor (Ω := Set.Icc (0 : ℝ) 1) continuous_id ⋙ logLimSupFunctor) = 0 := by
  rw [(colimit_topologicalEntropy_eq diam_univ_unitInterval continuous_id).2.2.2.2.2.2.2]
  exact coverEntropy_eq_zero_of_isometry Set.univ_nonempty isCompact_univ.totallyBounded isometry_id

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$, `Limits.colimit (pressureOneFunctor _
continuous_id ⋙ logLimSupFunctor)` (`= ⊤`) differs from `Limits.colimit (coverEntropyFunctor
continuous_id ⋙ logLimSupFunctor)` (`= 0`), refuting commutation of `LogLim` with $\mathcal{P}_1$.
-/
theorem colimit_pressureOneFunctor_logLimSup_ne_colimit_coverEntropy_unitInterval :
    Limits.colimit
      (pressureOneFunctor diam_univ_unitInterval.le continuous_id ⋙ logLimSupFunctor) ≠
    Limits.colimit
      (coverEntropyFunctor (Ω := Set.Icc (0 : ℝ) 1) continuous_id ⋙ logLimSupFunctor) := by
  rw [colimit_pressureOneFunctor_logLimSup_unitInterval_id_eq_top,
    colimit_coverEntropyFunctor_logLimSup_unitInterval_id_eq_zero]
  exact EReal.top_ne_zero

/-- On `Set.Icc (0 : ℝ) 1` with $T = \mathrm{id}$, `logLimSupFunctor` also fails to commute with
the `UnitScaleCat` left Kan extension `pressureOneUnitFunctor`. -/
theorem colimit_pressureOneUnitFunctor_logLimSup_ne_colimit_coverEntropy_unitInterval :
    Limits.colimit
      (pressureOneUnitFunctor diam_univ_unitInterval.le continuous_id ⋙ logLimSupFunctor) ≠
    Limits.colimit
      (coverEntropyFunctor (Ω := Set.Icc (0 : ℝ) 1) continuous_id ⋙ logLimSupFunctor) := by
  have htop : Limits.colimit
      (pressureOneUnitFunctor diam_univ_unitInterval.le continuous_id ⋙ logLimSupFunctor) = ⊤ := by
    rw [eq_top_iff, ← colimit_pressureOneFunctor_logLimSup_unitInterval_id_eq_top,
      pressureOneFunctor_def]
    exact leOfHom (Limits.colimit.pre
      (pressureOneUnitFunctor diam_univ_unitInterval.le continuous_id ⋙ logLimSupFunctor)
      epsToUnitScale)
  rw [htop, colimit_coverEntropyFunctor_logLimSup_unitInterval_id_eq_zero]
  exact EReal.top_ne_zero

private lemma colimit_ratesCat_obj_eq_iSup {J : Type*} [Category* J] (F : J ⥤ RatesCat) (n : ℕ) :
    (Limits.colimit F).obj n = ⨆ j : J, (F.obj j).obj n := by
  let iso := Limits.colimitObjIsoColimitCompEvaluation F n
  exact (le_antisymm (leOfHom iso.hom) (leOfHom iso.inv)).trans
    (Limits.CompleteLattice.colimit_eq_iSup (F ⋙ (CategoryTheory.evaluation ℕ ℝ≥0∞).obj n))

private lemma twoPointUnit_eq_zero_or_one (x : TwoPointUnit) :
    x = zeroTwoPoint ∨ x = oneTwoPoint := by
  rcases x with ⟨v, hv⟩; rcases Set.mem_insert_iff.mp hv with rfl | h1
  · exact Or.inl rfl
  · obtain rfl := Set.mem_singleton_iff.mp h1; exact Or.inr rfl

private lemma univ_mem_of_coverDiam_twoPointUnit_pos {α : OpenCover TwoPointUnit}
    (hpos : 0 < coverDiam α) : (Set.univ : Set TwoPointUnit) ∈ α.sets := by
  rw [coverDiam_def] at hpos
  obtain ⟨_, ⟨S, hSα, rfl⟩, hS_pos⟩ := exists_lt_of_lt_csSup (α.sets_nonempty.image _) hpos
  have hnot_sub : ¬ S.Subsingleton := fun hsub ↦ (hS_pos.ne' (Metric.diam_subsingleton hsub)).elim
  obtain ⟨x, hxS, y, hyS, hne⟩ := Set.not_subsingleton_iff.mp hnot_sub
  have hS_univ : S = Set.univ := by
    ext z; refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
    rcases twoPointUnit_eq_zero_or_one x with rfl | rfl <;>
      rcases twoPointUnit_eq_zero_or_one y with rfl | rfl
    · exact (hne rfl).elim
    · rcases twoPointUnit_eq_zero_or_one z with rfl | rfl <;> assumption
    · rcases twoPointUnit_eq_zero_or_one z with rfl | rfl <;> assumption
    · exact (hne rfl).elim
  exact hS_univ ▸ hSα

/-- On `TwoPointUnit` ($\{0, 1\}$ of diameter $1$) with $T = \mathrm{id}$, restricting
$\mathcal{P}_1$ from `UnitScaleCat` to positive scales `EpsCat` breaks colimit equality in
`RatesCat` (evaluating to $\le 1 < 2$ at time horizon $n = 1$). -/
theorem colimit_pressureOneFunctor_twoPointUnit_id_ne :
    Limits.colimit (pressureOneFunctor diam_univ_twoPointUnit.le
      (T := (id : TwoPointUnit → TwoPointUnit)) continuous_id) ≠
    Limits.colimit (coverEntropyFunctor (T := (id : TwoPointUnit → TwoPointUnit)) continuous_id) :=
  fun heq ↦ by
  have hle1 : (Limits.colimit (pressureOneFunctor diam_univ_twoPointUnit.le
      (T := (id : TwoPointUnit → TwoPointUnit)) continuous_id)).obj 1 ≤ 1 := by
    rw [colimit_ratesCat_obj_eq_iSup]; refine iSup_le fun e ↦ ?_
    rw [pressureOneFunctor_obj_obj]; refine iSup₂_le fun α hα ↦ ?_
    rw [coverEntropyFunctor_obj_obj, dynSetCover_one]
    have huniv := univ_mem_of_coverDiam_twoPointUnit_pos ((epsVal_pos e).trans_le hα)
    exact (ENat.toENNReal_mono <| subcoverMincard_le_card
      (G := ({Set.univ} : Finset (Set TwoPointUnit))) (by simpa using huniv) (by simp)).trans_eq
      (by simp)
  have h1lt : (1 : ℝ≥0∞) < ((pressureTwoFunctor TwoPointUnit id).obj oneEps).obj 1 :=
    lt_of_le_of_lt (by
      rw [closedSpanKanFunctor_obj]
      exact le_iInf₂ fun A _ ↦ by exact_mod_cast Finset.card_pos.mpr A.2)
      closedSpanKanFunctor_lt_pressureTwo_twoPointUnit
  have hgt1 : (1 : ℝ≥0∞) < (Limits.colimit (coverEntropyFunctor
      (T := (id : TwoPointUnit → TwoPointUnit)) continuous_id)).obj 1 := by
    rw [← (colimit_ratesCat_pressure_eq diam_univ_twoPointUnit.le continuous_id).2.1,
      colimit_ratesCat_obj_eq_iSup]
    exact h1lt.trans_le (le_iSup (fun e ↦ ((pressureTwoFunctor TwoPointUnit id).obj e).obj 1)
      oneEps)
  exact (hgt1.trans_le (congrArg (fun R : RatesCat ↦ R.obj 1) heq.symm ▸ hle1)).false

end PressureOneCounterexamples

/-! ### Non-degenerate positive-finite entropy witness on `Set.Icc (0 : ℝ) 1` -/

section TentMapPositiveEntropyWitness

/-- Joint verification that `Set.Icc (0 : ℝ) 1` and `tentUnitInterval` simultaneously satisfy
compactness, unit metric diameter, and continuity. -/
theorem compactSpace_and_diam_univ_and_continuous_tentUnitInterval :
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧
      Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 ∧
      Continuous tentUnitInterval :=
  ⟨inferInstance, diam_univ_unitInterval, continuous_tentUnitInterval⟩

/-- Inductive tree of $2^k$ dyadic preimages in `Set.Icc (0 : ℝ) 1` for `tentUnitInterval^[2]`:
`false` selects the left quarter-branch $y / 4 \in [0, 1/4]$ and `true` selects the right
quarter-branch $1 - y / 4 \in [3/4, 1]$. -/
noncomputable def tentDyadicPts : (k : ℕ) → (Fin k → Bool) → Set.Icc (0 : ℝ) 1
  | 0, _ => ⟨0, le_rfl, zero_le_one⟩
  | k + 1, b =>
    if b 0 then ⟨1 - (tentDyadicPts k (b ∘ Fin.succ) : ℝ) / 4,
      by linarith [(tentDyadicPts k (b ∘ Fin.succ)).2.2],
      by linarith [(tentDyadicPts k (b ∘ Fin.succ)).2.1]⟩
    else ⟨(tentDyadicPts k (b ∘ Fin.succ) : ℝ) / 4,
      by linarith [(tentDyadicPts k (b ∘ Fin.succ)).2.1],
      by linarith [(tentDyadicPts k (b ∘ Fin.succ)).2.2]⟩

@[simp, grind =]
theorem val_tentDyadicPts_zero (b : Fin 0 → Bool) : (tentDyadicPts 0 b : ℝ) = 0 := rfl

@[simp, grind =]
theorem val_tentDyadicPts_succ (k : ℕ) (b : Fin (k + 1) → Bool) :
    (tentDyadicPts (k + 1) b : ℝ) =
      if b 0 then 1 - (tentDyadicPts k (b ∘ Fin.succ) : ℝ) / 4
      else (tentDyadicPts k (b ∘ Fin.succ) : ℝ) / 4 := by
  dsimp [tentDyadicPts]; split_ifs <;> rfl

/-- Applying `tentUnitInterval` twice shifts `tentDyadicPts (k + 1) b` to
`tentDyadicPts k (b ∘ Fin.succ)`. -/
theorem tentUnitInterval_iterate_two_tentDyadicPts_succ (k : ℕ) (b : Fin (k + 1) → Bool) :
    tentUnitInterval^[2] (tentDyadicPts (k + 1) b) = tentDyadicPts k (b ∘ Fin.succ) := by
  apply Subtype.ext
  set y : ℝ := (tentDyadicPts k (b ∘ Fin.succ) : ℝ)
  have hy0 := (tentDyadicPts k (b ∘ Fin.succ)).2.1
  have hy1 := (tentDyadicPts k (b ∘ Fin.succ)).2.2
  change (tentUnitInterval (tentUnitInterval (tentDyadicPts (k + 1) b)) : ℝ) = y
  rw [val_tentUnitInterval, val_tentUnitInterval, val_tentDyadicPts_succ]
  have h2 : |2 * (1 - (1 - y / 2)) - 1| = 1 - y := by
    rw [show 2 * (1 - (1 - y / 2)) - 1 = y - 1 by ring, abs_of_nonpos (by linarith)]; ring
  cases b 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show |2 * (y / 4) - 1| = 1 - y / 2 by rw [abs_of_nonpos (by linarith)]; ring, h2]; ring
  · simp only [↓reduceIte]
    rw [show |2 * (1 - y / 4) - 1| = 1 - y / 2 by
      rw [show 2 * (1 - y / 4) - 1 = 1 - y / 2 by ring, abs_of_nonneg (by linarith)], h2]; ring

/-- Distinct boolean words `b₁ ≠ b₂` of length `k` yield points separated by at least $1 / 2$ in
the Bowen distance of order $2 k$ under `tentUnitInterval`. -/
theorem half_le_bowenDist_tentDyadicPts :
    ∀ {k : ℕ} {b₁ b₂ : Fin k → Bool}, b₁ ≠ b₂ →
      1 / 2 ≤ bowenDist tentUnitInterval (2 * k) (tentDyadicPts k b₁) (tentDyadicPts k b₂)
  | 0, _, _, hne => False.elim (hne (funext fun i ↦ Fin.elim0 i))
  | k + 1, b₁, b₂, hne => by
    have hsum : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    by_cases h0 : b₁ 0 = b₂ 0
    · have htail : b₁ ∘ Fin.succ ≠ b₂ ∘ Fin.succ := fun h ↦
        hne (funext fun j ↦ Fin.cases h0 (fun i ↦ congrFun h i) j)
      have hk_pos : 1 ≤ k := match k with
        | 0 => False.elim (htail (funext fun i ↦ Fin.elim0 i)) | _ + 1 => by omega
      have hih := half_le_bowenDist_tentDyadicPts htail
      obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
      rw [hm, bowenDist_succ] at hih
      obtain ⟨t, _, ht_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun j : Fin (m + 1) ↦ dist (tentUnitInterval^[(j : ℕ)] (tentDyadicPts k (b₁ ∘ Fin.succ)))
          (tentUnitInterval^[(j : ℕ)] (tentUnitInterval^[0] (tentDyadicPts k (b₂ ∘ Fin.succ))))
      have ht_lt : (t : ℕ) + 2 < 2 * k + 1 + 1 := by have := t.2; omega
      have hiter (b : Fin (k + 1) → Bool) :
          tentUnitInterval^[(t : ℕ) + 2] (tentDyadicPts (k + 1) b) =
            tentUnitInterval^[(t : ℕ)] (tentDyadicPts k (b ∘ Fin.succ)) := by
        rw [Function.iterate_add_apply, tentUnitInterval_iterate_two_tentDyadicPts_succ]
      rw [hsum, bowenDist_succ]; refine (hih.trans_eq ht_eq).trans ?_
      rw [Function.iterate_zero_apply, ← hiter b₁, ← hiter b₂]
      exact Finset.le_sup' (fun j : Fin ((2 * k + 1) + 1) ↦
        dist (tentUnitInterval^[(j : ℕ)] (tentDyadicPts (k + 1) b₁))
          (tentUnitInterval^[(j : ℕ)] (tentDyadicPts (k + 1) b₂)))
        (Finset.mem_univ ⟨(t : ℕ) + 2, ht_lt⟩)
    · rw [hsum, bowenDist_succ]
      refine le_trans ?_ (Finset.le_sup' (fun j : Fin ((2 * k + 1) + 1) ↦
        dist (tentUnitInterval^[(j : ℕ)] (tentDyadicPts (k + 1) b₁))
          (tentUnitInterval^[(j : ℕ)] (tentDyadicPts (k + 1) b₂))) (Finset.mem_univ 0))
      change (1 / 2 : ℝ) ≤ |(tentDyadicPts (k + 1) b₁ : ℝ) - (tentDyadicPts (k + 1) b₂ : ℝ)|
      rw [val_tentDyadicPts_succ, val_tentDyadicPts_succ]
      have hy₁_0 := (tentDyadicPts k (b₁ ∘ Fin.succ)).2.1
      have hy₁_1 := (tentDyadicPts k (b₁ ∘ Fin.succ)).2.2
      have hy₂_0 := (tentDyadicPts k (b₂ ∘ Fin.succ)).2.1
      have hy₂_1 := (tentDyadicPts k (b₂ ∘ Fin.succ)).2.2
      cases hb1 : b₁ 0 <;> cases hb2 : b₂ 0
      · exact False.elim (h0 (hb1.trans hb2.symm))
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_of_nonpos (by linarith)]; linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_of_nonneg (by linarith)]; linarith
      · exact False.elim (h0 (hb1.trans hb2.symm))

/-- Injectivity of `tentDyadicPts k` for every `k : ℕ`. -/
theorem injective_tentDyadicPts (k : ℕ) : Function.Injective (tentDyadicPts k) :=
  fun _ _ h ↦ by_contra fun hne ↦ by
    have hge := half_le_bowenDist_tentDyadicPts hne
    rw [h, bowenDist_self] at hge; norm_num at hge

/-- At time horizon $2 k$ and separation scale $1 / 2$, `tentUnitInterval` admits at least $2^k$
separated points in `Set.Icc (0 : ℝ) 1`. -/
theorem two_pow_le_metricSepMaxcard_tentUnitInterval (k : ℕ) :
    (2 ^ k : ℕ∞) ≤ metricSepMaxcard tentUnitInterval Set.univ (2 * k) (1 / 2) := by
  classical
  let s : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image (tentDyadicPts k)
  have hcard : s.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ (injective_tentDyadicPts k), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsep : IsMetricSeparated tentUnitInterval Set.univ (2 * k) (1 / 2) s := by
    cases k with
    | zero =>
      rw [isMetricSeparated_iff]; refine ⟨Set.subset_univ _, fun x hx y hy hne ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
      exact False.elim (hne (congrArg (tentDyadicPts 0) (funext fun i ↦ Fin.elim0 i)))
    | succ _ =>
      rw [isMetricSeparated_iff_bowenDist (by omega)]
      refine ⟨Set.subset_univ _, fun x hx y hy hne ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
      exact half_le_bowenDist_tentDyadicPts fun hb ↦ hne (hb ▸ rfl)
  rw [metricSepMaxcard_def]
  exact (show (2 ^ k : ℕ∞) = (s.card : ℕ∞) by rw [hcard, Nat.cast_pow, Nat.cast_ofNat]).trans_le
    (le_iSup₂_of_le s hsep le_rfl)

/-- The categorical open-cover topological entropy of `tentUnitInterval` on `Set.Icc (0 : ℝ) 1` is
strictly positive. -/
theorem colimit_coverEntropyFunctor_tentUnitInterval_pos :
    0 < Limits.colimit (coverEntropyFunctor continuous_tentUnitInterval ⋙ logLimSupFunctor) := by
  let eHalf : EpsCat := mkEps (1 / 2) (by norm_num) (by norm_num)
  let r : RatesCat := (pressureThreeFunctor (Set.Icc (0 : ℝ) 1) tentUnitInterval).obj eHalf
  have hpow (k : ℕ) : (2 : ℝ≥0∞) ^ k ≤ r.obj (2 * k) := by
    change (2 : ℝ≥0∞) ^ k ≤ (metricSepMaxcard tentUnitInterval Set.univ (2 * k) (1 / 2) : ℝ≥0∞)
    have h := ENat.toENNReal_mono (two_pow_le_metricSepMaxcard_tentUnitInterval k)
    rwa [ENat.toENNReal_pow, ENat.toENNReal_ofNat] at h
  have hlog2_le : ENNReal.log 2 ≤ ((2 : ℕ) : EReal) * logLimSupFunctor.obj r := by
    rw [logLimSupFunctor_obj, ← r.monotone.expGrowthSup_comp_mul (by norm_num : (2 : ℕ) ≠ 0),
      ← ExpGrowth.expGrowthSup_pow]
    exact ExpGrowth.expGrowthSup_monotone hpow
  have hlog2_pos : (0 : EReal) < ENNReal.log 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos zero_lt_two]
    exact EReal.coe_pos.mpr (Real.log_pos one_lt_two)
  have hr_pos : 0 < logLimSupFunctor.obj r := by
    by_contra! hle
    exact (hlog2_pos.trans_le
      (hlog2_le.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg' 2) hle))).false
  rw [← (colimit_topologicalEntropy_eq diam_univ_unitInterval
    continuous_tentUnitInterval).2.2.2.2.1, Limits.CompleteLattice.colimit_eq_iSup]
  exact hr_pos.trans_le
    (le_iSup (pressureThreeFunctor (Set.Icc (0 : ℝ) 1) tentUnitInterval ⋙ logLimSupFunctor).obj
      eHalf)

private lemma dist_tentUnitInterval_le_two_mul (x y : Set.Icc (0 : ℝ) 1) :
    dist (tentUnitInterval x) (tentUnitInterval y) ≤ 2 * dist x y := by
  change |(tentUnitInterval x : ℝ) - (tentUnitInterval y : ℝ)| ≤ 2 * |(x : ℝ) - (y : ℝ)|
  rw [val_tentUnitInterval, val_tentUnitInterval, show 1 - |2 * (x : ℝ) - 1| -
    (1 - |2 * (y : ℝ) - 1|) = |2 * (y : ℝ) - 1| - |2 * (x : ℝ) - 1| by ring]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
    rw [show 2 * (y : ℝ) - 1 - (2 * (x : ℝ) - 1) = 2 * ((y : ℝ) - (x : ℝ)) by ring,
      abs_mul, abs_of_pos zero_lt_two, abs_sub_comm])

private lemma dist_iterate_tentUnitInterval_le (k : ℕ) (x y : Set.Icc (0 : ℝ) 1) :
    dist (tentUnitInterval^[k] x) (tentUnitInterval^[k] y) ≤ (2 : ℝ) ^ k * dist x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply, pow_succ']
    exact (dist_tentUnitInterval_le_two_mul _ _).trans
      ((mul_le_mul_of_nonneg_left ih zero_le_two).trans_eq (by ring))

private lemma metricSpanMincard_tentUnitInterval_le (e : EpsCat) (n : ℕ) :
    ((pressureTwoFunctor (Set.Icc (0 : ℝ) 1) tentUnitInterval).obj e).obj n ≤
      ((Nat.ceil (1 / epsVal e) + 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n := by
  classical
  set ε : ℝ := epsVal e; have hε : 0 < ε := epsVal_pos e
  let C : ℕ := Nat.ceil (1 / ε); let M : ℕ := C * 2 ^ n + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let g : Fin (M + 1) → Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(j : ℝ) / (M : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hM_pos.le⟩
  let s : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image g
  have hspan : IsMetricSpanning tentUnitInterval Set.univ n ε s := by
    rw [isMetricSpanning_iff]; intro y _
    let j : ℕ := Nat.floor ((y : ℝ) * (M : ℝ))
    let jFin : Fin (M + 1) := ⟨j, Nat.lt_succ_of_le <|
      Nat.floor_le_of_le (by simpa using mul_le_of_le_one_left hM_pos.le y.2.2)⟩
    refine ⟨g jFin, Finset.mem_image_of_mem g (Finset.mem_univ jFin), mem_bowenBall_iff.mpr ?_⟩
    intro k hk
    have hdist_lt : dist y (g jFin) < 1 / (M : ℝ) := by
      change |(y : ℝ) - (j : ℝ) / (M : ℝ)| < 1 / (M : ℝ)
      have h1 := (div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg y.2.1 hM_pos.le))
      rw [abs_of_nonneg (sub_nonneg.mpr h1), lt_div_iff₀ hM_pos, sub_mul,
        div_mul_cancel₀ _ hM_pos.ne']
      linarith [Nat.lt_floor_add_one ((y : ℝ) * (M : ℝ))]
    have h2n_lt_Mε : (2 : ℝ) ^ n < (M : ℝ) * ε := by
      have h1 : 1 ≤ (C : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
      have hM_cast : (M : ℝ) = (C : ℝ) * (2 : ℝ) ^ n + 1 := by simp [M]
      rw [hM_cast]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    calc dist (tentUnitInterval^[k] y) (tentUnitInterval^[k] (g jFin))
        ≤ (2 : ℝ) ^ k * dist y (g jFin) := dist_iterate_tentUnitInterval_le k y (g jFin)
      _ ≤ (2 : ℝ) ^ n * dist y (g jFin) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk.le) dist_nonneg
      _ < (2 : ℝ) ^ n * (1 / (M : ℝ)) := mul_lt_mul_of_pos_left hdist_lt (by positivity)
      _ < ε := by rw [mul_one_div, div_lt_iff₀ hM_pos]; linarith
  have hcard_le : s.card ≤ (C + 2) * 2 ^ n :=
    calc s.card ≤ C * 2 ^ n + 2 := Finset.card_image_le.trans (by simp [M])
      _ ≤ C * 2 ^ n + 2 * 2 ^ n := Nat.add_le_add_left
          (Nat.mul_le_mul_left 2 (Nat.one_le_pow n 2 zero_lt_two)) _
      _ = (C + 2) * 2 ^ n := by ring
  rw [pressureTwoFunctor_obj_obj]
  have hmin : metricSpanMincard tentUnitInterval Set.univ n ε ≤ ((C + 2) * 2 ^ n : ℕ) := by
    rw [metricSpanMincard_def]; exact (iInf₂_le s hspan).trans (WithTop.coe_le_coe.mpr hcard_le)
  have henn := ENat.toENNReal_mono hmin
  rwa [ENat.toENNReal_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at henn

/-- The categorical open-cover topological entropy of `tentUnitInterval` on `Set.Icc (0 : ℝ) 1` is
strictly less than `⊤` (bounded above by $\log 2$). -/
theorem colimit_coverEntropyFunctor_tentUnitInterval_lt_top :
    Limits.colimit (coverEntropyFunctor continuous_tentUnitInterval ⋙ logLimSupFunctor) < ⊤ := by
  rw [← (colimit_topologicalEntropy_eq diam_univ_unitInterval continuous_tentUnitInterval).2.2.1,
    Limits.CompleteLattice.colimit_eq_iSup]
  refine (iSup_le fun e ↦ ?_).trans_lt (b := ENNReal.log 2) ?_
  · change logLimSupFunctor.obj
      ((pressureTwoFunctor (Set.Icc (0 : ℝ) 1) tentUnitInterval).obj e) ≤ ENNReal.log 2
    rw [logLimSupFunctor_obj, ← ExpGrowth.expGrowthSup_pow]
    exact ExpGrowth.expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top _)
      (Eventually.of_forall (metricSpanMincard_tentUnitInterval_le e))
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos zero_lt_two]
    exact EReal.coe_lt_top _

/-- Non-degenerate intended-domain witness: on `Set.Icc (0 : ℝ) 1`, the continuous tent map
`tentUnitInterval` has strictly positive and finite topological entropy ($0 < h_{\mathrm{top}} <
\top$). -/
theorem tentUnitInterval_topologicalEntropy_pos_and_lt_top :
    0 < Limits.colimit (coverEntropyFunctor continuous_tentUnitInterval ⋙ logLimSupFunctor) ∧
      Limits.colimit (coverEntropyFunctor continuous_tentUnitInterval ⋙ logLimSupFunctor) < ⊤ :=
  ⟨colimit_coverEntropyFunctor_tentUnitInterval_pos,
    colimit_coverEntropyFunctor_tentUnitInterval_lt_top⟩

end TentMapPositiveEntropyWitness

end Papers.arxiv_2301_09205
