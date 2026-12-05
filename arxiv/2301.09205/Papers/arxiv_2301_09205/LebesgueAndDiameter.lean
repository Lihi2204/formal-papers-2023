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

public import Papers.arxiv_2301_09205.ScaleAndCovers
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Lebesgue Number, Cover Diameter, Metric Kan Extensions, and Expansion (`arXiv:2301.09205`)

Capped Lebesgue number and cover diameter functors on `OpenCover Ω`, their pointwise right and
left Kan extension universal properties along uniform disk cover embeddings, the factor-of-$2$
sandwich between circumradius and cover diameter, strict metric refinement bridges, sharpness
counterexamples, small-grain $2.01$-expansion of uniform disk covers, and exhaustive sequences.

## Main declarations

- `lebesgueNumber`, `lebesgueFunctor`, `lebesgueRightExtension`,
  `isPointwiseRightKanExtensionLebesgueRightExtension`, `instIsRightKanExtensionLebesgueFunctor`:
  capped Lebesgue number and its pointwise right Kan extension realization along
  $\iota_{\mathrm{UDC}} \circ \mathrm{Free}$.
- `coverDiam`, `diamFunctor`, `circumRadFunctor`, `circumRadLeftExtension`,
  `isPointwiseLeftKanExtensionCircumRadLeftExtension`, `instIsLeftKanExtensionCircumRadFunctor`,
  `openCover_le_of_coverDiam_lt_lebesgueNumber`, `unitScaleVal_circumRadFunctor_le_coverDiam`,
  `coverDiam_le_two_mul_unitScaleVal_circumRadFunctor`: cover diameter, pointwise left Kan
  extension $\mathrm{circumRad}$, factor-of-$2$ sandwich, and strict refinement bridge.
- `TwoPointUnit`, `discreteTwoPointCover`, `twoBallUnitIntervalCover`,
  `circumRadFunctor_unitInterval_ne_diamFunctor`,
  `not_isLeftKanExtension_diamFunctor_unitInterval`,
  `not_exists_epsCat_leftKanExtension_grain_twoPointUnit`,
  `not_nonempty_natTrans_circumRad_to_lebesgue_unitInterval`,
  `not_nonempty_natTrans_diam_to_lebesgue_twoPointUnit`: sharpness counterexamples on $\{0, 1\}$
  and $[0, 1]$.
- `expandUDC`, `expandUDCNatTrans`, `epsVal_grain_le_lebesgueNumber_expandUDC`,
  `lebesgueFunctor_expandUDC_le_grainFunctor`, `clampedUnitIntervalUDC`,
  `not_nonempty_natTrans_expandUDC_lebesgue_to_grain_unitInterval`: small-grain $2.01$-expansion of
  uniform disk covers and necessity of the unclamped grain condition.
- `exhaustiveUDC`, `epsToNatExhaustive`, `two_div_epsToNatExhaustive_add_three_le`: exhaustive
  sequence of uniform disk covers and Archimedean index functor.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 2, Assumptions 1–3,
  and Lemma 2.1: `uniformDiskCover_assumptions`.
- Section 2, Lemma 2.2, and Subsection 7.1
  (`\label{sec:proof:Leb_diam}`, Equations `(25)`–`(26)`): `lebesgueNumber`, `lebesgueFunctor`,
  `lebesgueRightExtension`,
  `isPointwiseRightKanExtensionLebesgueRightExtension`, `instIsRightKanExtensionLebesgueFunctor`,
  `coverDiam`, `diamFunctor`, `circumRadFunctor`, `circumRadLeftExtension`,
  `isPointwiseLeftKanExtensionCircumRadLeftExtension`, `instIsLeftKanExtensionCircumRadFunctor`,
  `openCover_le_of_coverDiam_lt_lebesgueNumber`, `unitScaleVal_circumRadFunctor_le_coverDiam`,
  `coverDiam_le_two_mul_unitScaleVal_circumRadFunctor`, and metric counterexamples.
- Section 6, Equation `(21)`: `expandUDC`, `expandUDCNatTrans`,
  `epsVal_grain_le_lebesgueNumber_expandUDC`, `lebesgueFunctor_expandUDC_le_grainFunctor`,
  `clampedUnitIntervalUDC`, `not_nonempty_natTrans_expandUDC_lebesgue_to_grain_unitInterval`.
- Section 6, Equation `(22)`: `exhaustiveUDC`, `epsToNatExhaustive`,
  `two_div_epsToNatExhaustive_add_three_le`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Dynamics
open scoped Papers.arxiv_2301_09205

section LebesgueDiameterAndKanExtensions

/-- Characterization of coarseness relative to a free uniform disk cover. -/
@[grind =]
theorem le_iotaUDC_freeUDC_iff {Ω : Type*} [PseudoMetricSpace Ω] {c : OpenCover Ω} {e : EpsCat} :
    c ≤ (iotaUDC Ω).obj ((freeUDC Ω).obj e) ↔
      ∀ x : Ω, ∃ U ∈ c.sets, Metric.ball x (epsVal e) ⊆ U := by
  simp only [openCover_le_iff, iotaUDC_obj, sets_toOpenCover_freeUDC_obj, isCoverRefinement_iff,
    Set.mem_image, Set.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

section LebesgueKan

/-- Capped Lebesgue number of an open cover `c`, as the supremum of $r \in (0, 1]$ such that every
open $r$-ball lies in some piece of `c`. -/
noncomputable def lebesgueNumber {Ω : Type*} [MetricSpace Ω] (c : OpenCover Ω) : ℝ :=
  sSup {r : ℝ | ∃ hr : r ∈ Set.Ioc (0 : ℝ) 1,
    c ≤ (iotaUDC Ω).obj ((freeUDC Ω).obj (OrderDual.toDual ⟨r, hr⟩))}

/-- Definitional unfolding of `lebesgueNumber`. -/
theorem lebesgueNumber_def {Ω : Type*} [MetricSpace Ω] (c : OpenCover Ω) :
    lebesgueNumber c = sSup {r : ℝ | ∃ hr : r ∈ Set.Ioc (0 : ℝ) 1,
      c ≤ (iotaUDC Ω).obj ((freeUDC Ω).obj (OrderDual.toDual ⟨r, hr⟩))} := rfl

private theorem lebesgueSet_bddAbove {Ω : Type*} [MetricSpace Ω] (c : OpenCover Ω) :
    BddAbove {r : ℝ | ∃ hr : r ∈ Set.Ioc (0 : ℝ) 1,
      c ≤ (iotaUDC Ω).obj ((freeUDC Ω).obj (OrderDual.toDual ⟨r, hr⟩))} :=
  ⟨1, fun _ ⟨hr, _⟩ ↦ hr.2⟩

private theorem lebesgueSet_nonempty {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (c : OpenCover Ω) :
    {r : ℝ | ∃ hr : r ∈ Set.Ioc (0 : ℝ) 1,
      c ≤ (iotaUDC Ω).obj ((freeUDC Ω).obj (OrderDual.toDual ⟨r, hr⟩))}.Nonempty := by
  obtain ⟨hopen, hcov⟩ := isOpenCover_iff.mp c.isOpenCover_univ
  obtain ⟨δ, hδ, hsub⟩ :=
    lebesgue_number_lemma_of_metric_sUnion isCompact_univ hopen (isSetCover_iff.mp hcov)
  refine ⟨min δ 1, ⟨lt_min hδ zero_lt_one, min_le_right _ _⟩, le_iotaUDC_freeUDC_iff.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := hsub x (Set.mem_univ x)
  exact ⟨U, hU, (Metric.ball_subset_ball (min_le_left δ 1)).trans hxU⟩

/-- If every open $r$-ball ($r \in (0, 1]$) lies in some piece of `c`, then
$r \le \mathrm{lebesgueNumber}(c)$. -/
theorem le_lebesgueNumber_of_forall_ball_subset {Ω : Type*} [MetricSpace Ω] {c : OpenCover Ω}
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (h : ∀ x : Ω, ∃ U ∈ c.sets, Metric.ball x r ⊆ U) :
    r ≤ lebesgueNumber c :=
  le_csSup (lebesgueSet_bddAbove c)
    ⟨⟨hr0, hr1⟩, (le_iotaUDC_freeUDC_iff (e := mkEps r hr0 hr1)).mpr h⟩

section CompactBounds

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]

/-- On a compact metric space, `lebesgueNumber c` is strictly positive. -/
theorem lebesgueNumber_pos (c : OpenCover Ω) : 0 < lebesgueNumber c := by
  obtain ⟨_, hr, hcr⟩ := lebesgueSet_nonempty c
  exact lt_of_lt_of_le hr.1 (le_csSup (lebesgueSet_bddAbove c) ⟨hr, hcr⟩)

/-- `lebesgueNumber c` is bounded above by $1$. -/
theorem lebesgueNumber_le_one (c : OpenCover Ω) : lebesgueNumber c ≤ 1 :=
  csSup_le (lebesgueSet_nonempty c) fun _ ⟨hr, _⟩ ↦ hr.2

/-- Every $0 < r < \mathrm{lebesgueNumber}(c)$ induces a refinement morphism into the free $r$-ball
cover. -/
theorem le_iotaUDC_freeUDC_of_lt_lebesgueNumber {c : OpenCover Ω} {r : ℝ} (hr0 : 0 < r)
    (hr : r < lebesgueNumber c) :
    c ≤ (iotaUDC Ω).obj
      ((freeUDC Ω).obj (mkEps r hr0 (hr.le.trans (lebesgueNumber_le_one c)))) := by
  obtain ⟨s, ⟨hs, hcs⟩, hrs⟩ := exists_lt_of_lt_csSup (lebesgueSet_nonempty c) hr
  exact hcs.trans ((iotaUDC Ω).monotone ((freeUDC Ω).monotone (eps_le_iff.mpr hrs.le)))

/-- Every positive radius strictly below `lebesgueNumber c` is a valid Lebesgue radius for `c`. -/
theorem mem_lebesgueSet_of_lt {c : OpenCover Ω} {r : ℝ} (hr0 : 0 < r)
    (hr : r < lebesgueNumber c) : ∀ x : Ω, ∃ U ∈ c.sets, Metric.ball x r ⊆ U := by
  simpa only [le_iotaUDC_freeUDC_iff, epsVal_mkEps] using
    le_iotaUDC_freeUDC_of_lt_lebesgueNumber hr0 hr

/-- Coarser open covers have larger or equal real Lebesgue numbers. -/
theorem lebesgueNumber_anti {c₁ c₂ : OpenCover Ω} (h : c₁ ≤ c₂) :
    lebesgueNumber c₂ ≤ lebesgueNumber c₁ :=
  csSup_le_csSup (lebesgueSet_bddAbove c₁) (lebesgueSet_nonempty c₂)
    fun _ ⟨hr, hc₂⟩ ↦ ⟨hr, h.trans hc₂⟩

end CompactBounds

/-- Functor $\mathrm{Leb} : \mathrm{OpenCover}\,\Omega \to \mathrm{EpsCat}$. -/
noncomputable def lebesgueFunctor (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    OpenCover Ω ⥤ EpsCat :=
  Monotone.functor (f := fun c ↦
    mkEps (lebesgueNumber c) (lebesgueNumber_pos c) (lebesgueNumber_le_one c))
    fun _ _ h ↦ lebesgueNumber_anti h

/-- Definitional evaluation of `lebesgueFunctor` on objects. -/
theorem lebesgueFunctor_obj_def {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (c : OpenCover Ω) : (lebesgueFunctor Ω).obj c =
      mkEps (lebesgueNumber c) (lebesgueNumber_pos c) (lebesgueNumber_le_one c) := rfl

@[simp, grind =] theorem epsVal_lebesgueFunctor_obj {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (c : OpenCover Ω) : epsVal ((lebesgueFunctor Ω).obj c) = lebesgueNumber c := rfl

/-- Right extension of `𝟭 EpsCat` along `freeUDC Ω ⋙ iotaUDC Ω` with functor `lebesgueFunctor Ω`. -/
noncomputable def lebesgueRightExtension (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    Functor.RightExtension (freeUDC Ω ⋙ iotaUDC Ω) (𝟭 EpsCat) :=
  Functor.RightExtension.mk (lebesgueFunctor Ω)
    { app := fun e ↦ homOfLE <| by
        rw [Functor.id_obj, Functor.comp_obj, eps_le_iff, epsVal_lebesgueFunctor_obj]
        exact le_csSup (lebesgueSet_bddAbove _) ⟨epsVal_mem_Ioc e, le_rfl⟩ }

/-- `lebesgueRightExtension Ω` is a pointwise right Kan extension of `𝟭 EpsCat` along
`freeUDC Ω ⋙ iotaUDC Ω`. -/
noncomputable def isPointwiseRightKanExtensionLebesgueRightExtension (Ω : Type*) [MetricSpace Ω]
    [CompactSpace Ω] :
    (lebesgueRightExtension Ω).IsPointwiseRightKanExtension := fun c ↦
  { lift := fun s ↦ homOfLE <| by
      change s.pt ≤ (lebesgueFunctor Ω).obj c
      rw [eps_le_iff, epsVal_lebesgueFunctor_obj]
      exact csSup_le (lebesgueSet_nonempty c) fun r ⟨hr, hcr⟩ ↦
        eps_le_iff.mp (leOfHom (s.π.app (StructuredArrow.mk (homOfLE hcr))))
    fac := fun _ _ ↦ Subsingleton.elim _ _
    uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `lebesgueFunctor Ω` is the right Kan extension of `𝟭 EpsCat` along `freeUDC Ω ⋙ iotaUDC Ω`. -/
instance instIsRightKanExtensionLebesgueFunctor (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    (lebesgueFunctor Ω).IsRightKanExtension (lebesgueRightExtension Ω).hom :=
  (isPointwiseRightKanExtensionLebesgueRightExtension Ω).isRightKanExtension

/-- Verification of the uniform disk cover assumptions for `(UniformDiskCover Ω, OpenCover Ω,
EpsCat, grainFunctor Ω, freeUDC Ω)` on any compact metric space `Ω`: `iotaUDC Ω` is faithful,
`freeUDC Ω ⋙ grainFunctor Ω = 𝟭 EpsCat`, `grainFunctor Ω ⋙ freeUDC Ω ⟶ 𝟭 (UniformDiskCover Ω)`
exists, nonempty limits exist in `EpsCat`, and `lebesgueFunctor Ω` is a pointwise right Kan
extension of `𝟭 EpsCat` along `freeUDC Ω ⋙ iotaUDC Ω`. -/
theorem uniformDiskCover_assumptions (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    (iotaUDC Ω).Faithful ∧
      freeUDC Ω ⋙ grainFunctor Ω = 𝟭 EpsCat ∧
      Nonempty (grainFunctor Ω ⋙ freeUDC Ω ⟶ 𝟭 (UniformDiskCover Ω)) ∧
      (∀ {J : Type} [Category.{0} J] [Nonempty J] (F : J ⥤ EpsCat), Limits.HasLimit F) ∧
      (lebesgueFunctor Ω).IsRightKanExtension (lebesgueRightExtension Ω).hom :=
  ⟨instFaithfulIotaUDC Ω, freeUDC_comp_grainFunctor Ω, ⟨grainCompFreeNatTrans Ω⟩,
    fun F ↦ hasLimit_epsCat_of_nonempty F, instIsRightKanExtensionLebesgueFunctor Ω⟩

end LebesgueKan

section DiameterAndCircumRad

/-- Diameter of an open cover `c`, defined as $\sup_{S \in c} \mathrm{diam}(S)$. -/
noncomputable def coverDiam {Ω : Type*} [PseudoMetricSpace Ω] (c : OpenCover Ω) : ℝ :=
  sSup ((fun S ↦ Metric.diam S) '' c.sets)

/-- Definitional unfolding of `coverDiam`. -/
theorem coverDiam_def {Ω : Type*} [PseudoMetricSpace Ω] (c : OpenCover Ω) :
    coverDiam c = sSup ((fun S ↦ Metric.diam S) '' c.sets) := rfl

/-- Cover diameter is always nonnegative. -/
theorem coverDiam_nonneg {Ω : Type*} [PseudoMetricSpace Ω] (c : OpenCover Ω) : 0 ≤ coverDiam c :=
  Real.sSup_nonneg (by rintro _ ⟨S, _, rfl⟩; exact Metric.diam_nonneg)

/-- On a bounded pseudometric space, every member of `c.sets` has diameter at most `coverDiam c`. -/
theorem diam_le_coverDiam_of_mem {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    {c : OpenCover Ω} {S : Set Ω} (hS : S ∈ c.sets) : Metric.diam S ≤ coverDiam c :=
  le_csSup ⟨Metric.diam (Set.univ : Set Ω), by
    rintro _ ⟨A, _, rfl⟩; exact Metric.diam_mono (Set.subset_univ A) BoundedSpace.bounded_univ⟩
    ⟨S, hS, rfl⟩

/-- On a bounded pseudometric space, `coverDiam c ≤ Metric.diam Set.univ`. -/
theorem coverDiam_le_diam_univ {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (c : OpenCover Ω) : coverDiam c ≤ Metric.diam (Set.univ : Set Ω) := by
  rcases c.sets.eq_empty_or_nonempty with hemp | hne
  · simp [coverDiam, hemp, Metric.diam_nonneg]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨A, _, rfl⟩; exact Metric.diam_mono (Set.subset_univ A) BoundedSpace.bounded_univ

/-- On a bounded pseudometric space of diameter at most $1$, `coverDiam c ≤ 1`. -/
theorem coverDiam_le_one {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : OpenCover Ω) : coverDiam c ≤ 1 :=
  (coverDiam_le_diam_univ c).trans hdiam

/-- Finer open covers on a bounded pseudometric space have smaller or equal cover diameter. -/
theorem coverDiam_anti {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω] {c₁ c₂ : OpenCover Ω}
    (h : c₁ ≤ c₂) : coverDiam c₂ ≤ coverDiam c₁ := by
  rcases c₂.sets.eq_empty_or_nonempty with hemp | hne
  · rw [coverDiam_def, hemp, Set.image_empty, Real.sSup_empty]; exact coverDiam_nonneg c₁
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨S₂, hS₂, rfl⟩
    obtain ⟨S₁, hS₁, hsub⟩ := isCoverRefinement_iff.mp h S₂ hS₂
    exact (Metric.diam_mono hsub (BoundedSpace.bounded_univ.subset (Set.subset_univ S₁))).trans
      (diam_le_coverDiam_of_mem hS₁)

/-- Cover diameter functor `OpenCover Ω ⥤ UnitScaleCat` on bounded spaces of diameter $\le 1$. -/
noncomputable def diamFunctor (Ω : Type*) [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) : OpenCover Ω ⥤ UnitScaleCat :=
  Monotone.functor (f := fun c ↦
    mkUnitScale (coverDiam c) (coverDiam_nonneg c) (coverDiam_le_one hdiam c))
    fun _ _ h ↦ coverDiam_anti h

/-- Definitional evaluation of `diamFunctor` on objects. -/
theorem diamFunctor_obj_def (Ω : Type*) [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : OpenCover Ω) :
    (diamFunctor Ω hdiam).obj c =
      mkUnitScale (coverDiam c) (coverDiam_nonneg c) (coverDiam_le_one hdiam c) := rfl

@[simp, grind =] theorem unitScaleVal_diamFunctor_obj (Ω : Type*) [PseudoMetricSpace Ω]
    [BoundedSpace Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : OpenCover Ω) :
    unitScaleVal ((diamFunctor Ω hdiam).obj c) = coverDiam c := rfl

/-- Circumradius functor `OpenCover Ω ⥤ UnitScaleCat`, sending `c` to the infimum in $[0, 1]$ of
the radii of uniform disk covers coarser than `c`. -/
noncomputable def circumRadFunctor (Ω : Type*) [PseudoMetricSpace Ω] :
    OpenCover Ω ⥤ UnitScaleCat :=
  Monotone.functor (f := fun c ↦ OrderDual.toDual <|
    sInf {x : Set.Icc (0 : ℝ) 1 | ∃ u : UniformDiskCover Ω,
      (iotaUDC Ω).obj u ≤ c ∧ x = ⟨epsVal u.grain, (epsVal_pos u.grain).le, epsVal_le_one u.grain⟩})
    fun _ _ h ↦ OrderDual.toDual_le_toDual.mpr <|
      sInf_le_sInf fun _ ⟨u, hu, hx⟩ ↦ ⟨u, hu.trans h, hx⟩

/-- Definitional evaluation of `circumRadFunctor` on objects. -/
theorem circumRadFunctor_obj_def {Ω : Type*} [PseudoMetricSpace Ω] (c : OpenCover Ω) :
    (circumRadFunctor Ω).obj c = OrderDual.toDual (sInf {x : Set.Icc (0 : ℝ) 1 |
      ∃ u : UniformDiskCover Ω, (iotaUDC Ω).obj u ≤ c ∧
        x = ⟨epsVal u.grain, (epsVal_pos u.grain).le, epsVal_le_one u.grain⟩}) := rfl

/-- Left extension of `grainFunctor Ω ⋙ epsToUnitScale` along `iotaUDC Ω`. -/
noncomputable def circumRadLeftExtension (Ω : Type*) [PseudoMetricSpace Ω] :
    Functor.LeftExtension (iotaUDC Ω) (grainFunctor Ω ⋙ epsToUnitScale) :=
  Functor.LeftExtension.mk (circumRadFunctor Ω)
    { app := fun u ↦ homOfLE <| OrderDual.toDual_le_toDual.mpr <| sInf_le <|
        show ⟨epsVal u.grain, (epsVal_pos u.grain).le, epsVal_le_one u.grain⟩ ∈
          {x : Set.Icc (0 : ℝ) 1 | ∃ v : UniformDiskCover Ω,
            (iotaUDC Ω).obj v ≤ (iotaUDC Ω).obj u ∧
            x = ⟨epsVal v.grain, (epsVal_pos v.grain).le, epsVal_le_one v.grain⟩} from
          ⟨u, le_rfl, rfl⟩ }

/-- `circumRadLeftExtension Ω` is a pointwise left Kan extension along `iotaUDC Ω`. -/
noncomputable def isPointwiseLeftKanExtensionCircumRadLeftExtension (Ω : Type*)
    [PseudoMetricSpace Ω] :
    (circumRadLeftExtension Ω).IsPointwiseLeftKanExtension := fun c ↦
  { desc := fun s ↦ homOfLE <| OrderDual.toDual_le.mpr <| le_sInf fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := hx
      exact OrderDual.toDual_le.mp (leOfHom (s.ι.app (CostructuredArrow.mk (homOfLE hu))))
    fac := fun _ _ ↦ Subsingleton.elim _ _
    uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `circumRadFunctor Ω` is the left Kan extension of `grainFunctor Ω ⋙ epsToUnitScale` along
`iotaUDC Ω`. -/
instance instIsLeftKanExtensionCircumRadFunctor (Ω : Type*) [PseudoMetricSpace Ω] :
    (circumRadFunctor Ω).IsLeftKanExtension (circumRadLeftExtension Ω).hom :=
  (isPointwiseLeftKanExtensionCircumRadLeftExtension Ω).isLeftKanExtension

/-- Strict metric refinement bridge: if `coverDiam β < lebesgueNumber α`, then `α ≤ β`. -/
theorem openCover_le_of_coverDiam_lt_lebesgueNumber {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {α β : OpenCover Ω} (h : coverDiam β < lebesgueNumber α) : α ≤ β := by
  refine isCoverRefinement_iff.mpr fun S hS ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain ⟨U, hU⟩ := α.sets_nonempty; exact ⟨U, hU, Set.empty_subset U⟩
  · set r : ℝ := (coverDiam β + lebesgueNumber α) / 2 with hr_def
    have hr0 : 0 < r := by linarith [coverDiam_nonneg β, lebesgueNumber_pos α]
    have hlt1 : coverDiam β < r := by linarith
    have hlt2 : r < lebesgueNumber α := by linarith
    obtain ⟨U, hU, hball⟩ := mem_lebesgueSet_of_lt hr0 hlt2 x
    refine ⟨U, hU, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
    exact (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ S))
      hy hx).trans_lt ((diam_le_coverDiam_of_mem hS).trans_lt hlt1)

/-- On any pseudometric space, `coverDiam C.toOpenCover ≤ 2 * epsVal C.grain`. -/
theorem coverDiam_toOpenCover_le_two_mul_grain {Ω : Type*} [PseudoMetricSpace Ω]
    (C : UniformDiskCover Ω) : coverDiam C.toOpenCover ≤ 2 * epsVal C.grain := by
  rcases C.toOpenCover.sets.eq_empty_or_nonempty with hemp | hne
  · rw [coverDiam_def, hemp, Set.image_empty, Real.sSup_empty]; linarith [epsVal_pos C.grain]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩; exact Metric.diam_ball (epsVal_pos C.grain).le

/-- Any uniform disk cover coarser than `c` bounds `unitScaleVal ((circumRadFunctor Ω).obj c)`
above by its grain radius. -/
theorem unitScaleVal_circumRadFunctor_le_of_le {Ω : Type*} [PseudoMetricSpace Ω]
    {u : UniformDiskCover Ω} {c : OpenCover Ω} (hu : (iotaUDC Ω).obj u ≤ c) :
    unitScaleVal ((circumRadFunctor Ω).obj c) ≤ epsVal u.grain :=
  unitScale_le_iff.mp <|
    (leOfHom ((circumRadLeftExtension Ω).hom.app u)).trans ((circumRadFunctor Ω).monotone hu)

/-- On any nonempty bounded pseudometric space of ambient diameter at most $1$, the circumradius
Kan extension is bounded above by `coverDiam` in `ℝ`. -/
theorem unitScaleVal_circumRadFunctor_le_coverDiam {Ω : Type*} [PseudoMetricSpace Ω]
    [BoundedSpace Ω] [Nonempty Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (c : OpenCover Ω) : unitScaleVal ((circumRadFunctor Ω).obj c) ≤ coverDiam c := by
  rcases (coverDiam_le_one hdiam c).eq_or_lt with heq | hlt
  · exact (unitScaleVal_le_one _).trans_eq heq.symm
  · by_contra! hgt
    set r : ℝ := (coverDiam c + unitScaleVal ((circumRadFunctor Ω).obj c)) / 2 with hr_def
    have hr0 : 0 < r := by linarith [coverDiam_nonneg c]
    have hr1 : r ≤ 1 := by linarith [unitScaleVal_le_one ((circumRadFunctor Ω).obj c)]
    have hcr : coverDiam c < r := by linarith
    let u : UniformDiskCover Ω := (freeUDC Ω).obj (mkEps r hr0 hr1)
    have hu : (iotaUDC Ω).obj u ≤ c := isCoverRefinement_iff.mpr fun S hS ↦ by
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · obtain ⟨x₀⟩ := ‹Nonempty Ω›
        exact ⟨Metric.ball x₀ r, ⟨x₀, Set.mem_univ x₀, rfl⟩, Set.empty_subset _⟩
      · refine ⟨Metric.ball x r, ⟨x, Set.mem_univ x, rfl⟩, fun y hy ↦ Metric.mem_ball.mpr ?_⟩
        exact (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ S))
          hy hx).trans_lt ((diam_le_coverDiam_of_mem hS).trans_lt hcr)
    have hle : unitScaleVal ((circumRadFunctor Ω).obj c) ≤ r := by
      simpa [u] using unitScaleVal_circumRadFunctor_le_of_le hu
    linarith

/-- On any bounded pseudometric space of ambient diameter at most $1$, `coverDiam c` is at most
twice the real value of `(circumRadFunctor Ω).obj c`. -/
theorem coverDiam_le_two_mul_unitScaleVal_circumRadFunctor {Ω : Type*} [PseudoMetricSpace Ω]
    [BoundedSpace Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : OpenCover Ω) :
    coverDiam c ≤ 2 * unitScaleVal ((circumRadFunctor Ω).obj c) := by
  have hb0 : 0 ≤ coverDiam c / 2 := div_nonneg (coverDiam_nonneg c) zero_le_two
  have hb1 : coverDiam c / 2 ≤ 1 := by linarith [coverDiam_le_one hdiam c]
  have hle : (⟨coverDiam c / 2, hb0, hb1⟩ : Set.Icc (0 : ℝ) 1) ≤
      OrderDual.ofDual ((circumRadFunctor Ω).obj c) := by
    rw [circumRadFunctor_obj_def, OrderDual.ofDual_toDual]
    refine le_sInf fun _ ⟨u, hu, hx⟩ ↦ hx ▸ ?_
    change coverDiam c / 2 ≤ epsVal u.grain
    linarith [(coverDiam_anti hu).trans (coverDiam_toOpenCover_le_two_mul_grain u)]
  have hreal : coverDiam c / 2 ≤ unitScaleVal ((circumRadFunctor Ω).obj c) := hle
  linarith

end DiameterAndCircumRad

section MetricCounterexamples

/-- The two-point compact metric space $\{0, 1\} \subset \mathbb{R}$ of diameter $1$. -/
abbrev TwoPointUnit : Type := ({0, 1} : Set ℝ)

/-- Point $0$ in `TwoPointUnit`. -/
def zeroTwoPoint : TwoPointUnit := ⟨0, by simp⟩

/-- Point $1$ in `TwoPointUnit`. -/
def oneTwoPoint : TwoPointUnit := ⟨1, by simp⟩

/-- `TwoPointUnit` is compact. -/
scoped instance instCompactSpaceTwoPointUnit : CompactSpace TwoPointUnit :=
  isCompact_iff_compactSpace.mp (((Set.finite_singleton (1 : ℝ)).insert 0).isCompact)

/-- `TwoPointUnit` is nonempty. -/
scoped instance instNonemptyTwoPointUnit : Nonempty TwoPointUnit := ⟨zeroTwoPoint⟩

private theorem twoPointUnit_cases (x : TwoPointUnit) : x = zeroTwoPoint ∨ x = oneTwoPoint := by
  rcases x with ⟨v, hv⟩
  rcases Set.mem_insert_iff.mp hv with rfl | h1
  · exact Or.inl rfl
  · obtain rfl := Set.mem_singleton_iff.mp h1; exact Or.inr rfl

private theorem ball_one_eq_singleton_twoPointUnit (x : TwoPointUnit) : Metric.ball x 1 = {x} := by
  ext y; rw [Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases twoPointUnit_cases x with rfl | rfl <;> rcases twoPointUnit_cases y with rfl | rfl
  · rfl
  · exfalso; change |(1 : ℝ) - 0| < 1 at h; norm_num at h
  · exfalso; change |(0 : ℝ) - 1| < 1 at h; norm_num at h
  · rfl

/-- `TwoPointUnit` has ambient diameter $1$. -/
theorem diam_univ_twoPointUnit : Metric.diam (Set.univ : Set TwoPointUnit) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_) ?_
  · rcases twoPointUnit_cases x with rfl | rfl <;> rcases twoPointUnit_cases y with rfl | rfl <;>
      change |(_ : ℝ) - _| ≤ 1 <;> norm_num [zeroTwoPoint, oneTwoPoint]
  · have hdist : dist zeroTwoPoint oneTwoPoint = 1 := by change |(0 : ℝ) - 1| = 1; norm_num
    exact hdist.symm.trans_le <| Metric.dist_le_diam_of_mem
      (BoundedSpace.bounded_univ (α := TwoPointUnit)) (Set.mem_univ _) (Set.mem_univ _)

/-- Discrete singleton open cover $\alpha = \{\{0\}, \{1\}\}$ of `TwoPointUnit`. -/
def discreteTwoPointCover : OpenCover TwoPointUnit where
  sets := {{zeroTwoPoint}, {oneTwoPoint}}
  isOpenCover_univ := isOpenCover_iff.mpr ⟨fun U hU ↦ by
    rcases Set.mem_insert_iff.mp hU with rfl | h1
    · rw [← ball_one_eq_singleton_twoPointUnit]; exact Metric.isOpen_ball
    · rw [Set.mem_singleton_iff.mp h1, ← ball_one_eq_singleton_twoPointUnit]
      exact Metric.isOpen_ball,
    isSetCover_iff.mpr fun x _ ↦ by
      rcases twoPointUnit_cases x with rfl | rfl
      · exact Set.mem_sUnion.mpr ⟨{zeroTwoPoint}, by simp, rfl⟩
      · exact Set.mem_sUnion.mpr ⟨{oneTwoPoint}, by simp, rfl⟩⟩

/-- `discreteTwoPointCover` has diameter $0 \notin (0, 1]$. -/
theorem coverDiam_discreteTwoPointCover : coverDiam discreteTwoPointCover = 0 := by
  have himg : (fun S : Set TwoPointUnit ↦ Metric.diam S) '' discreteTwoPointCover.sets = {0} := by
    ext r; simp [discreteTwoPointCover]
  rw [coverDiam_def, himg, csSup_singleton]

/-- `discreteTwoPointCover` has capped Lebesgue number $1$. -/
theorem lebesgueNumber_discreteTwoPointCover : lebesgueNumber discreteTwoPointCover = 1 := by
  refine le_antisymm (lebesgueNumber_le_one _)
    (le_lebesgueNumber_of_forall_ball_subset zero_lt_one le_rfl fun x ↦ ?_)
  rw [ball_one_eq_singleton_twoPointUnit]
  rcases twoPointUnit_cases x with rfl | rfl
  · exact ⟨{zeroTwoPoint}, by simp [discreteTwoPointCover], Subset.rfl⟩
  · exact ⟨{oneTwoPoint}, by simp [discreteTwoPointCover], Subset.rfl⟩

/-- `trivialOpenCover TwoPointUnit` has diameter $1$. -/
theorem coverDiam_trivialOpenCover_twoPointUnit :
    coverDiam (trivialOpenCover TwoPointUnit) = 1 := by
  rw [coverDiam_def, sets_trivialOpenCover, Set.image_singleton, csSup_singleton,
    diam_univ_twoPointUnit]

/-- Equality `coverDiam (trivialOpenCover TwoPointUnit) = lebesgueNumber discreteTwoPointCover`. -/
theorem coverDiam_trivial_eq_lebesgueNumber_discrete_twoPointUnit :
    coverDiam (trivialOpenCover TwoPointUnit) = lebesgueNumber discreteTwoPointCover := by
  rw [coverDiam_trivialOpenCover_twoPointUnit, lebesgueNumber_discreteTwoPointCover]

/-- `trivialOpenCover TwoPointUnit` does not refine `discreteTwoPointCover`, showing strictness in
`openCover_le_of_coverDiam_lt_lebesgueNumber` is sharp. -/
theorem not_discreteTwoPointCover_le_trivialOpenCover :
    ¬ (discreteTwoPointCover ≤ trivialOpenCover TwoPointUnit) := fun h ↦ by
  obtain ⟨U, hU, hsub⟩ := isCoverRefinement_iff.mp h Set.univ (Set.mem_singleton Set.univ)
  rcases Set.mem_insert_iff.mp hU with rfl | h1
  · have hval := congrArg Subtype.val (Set.mem_singleton_iff.mp (hsub (Set.mem_univ oneTwoPoint)))
    norm_num [oneTwoPoint, zeroTwoPoint] at hval
  · rw [Set.mem_singleton_iff.mp h1] at hsub
    have hval := congrArg Subtype.val (Set.mem_singleton_iff.mp (hsub (Set.mem_univ zeroTwoPoint)))
    norm_num [oneTwoPoint, zeroTwoPoint] at hval

/-- Two-ball open cover $\{B(0, 3/5), B(1, 3/5)\}$ of `Set.Icc (0 : ℝ) 1`. -/
noncomputable def twoBallUnitIntervalCover : OpenCover (Set.Icc (0 : ℝ) 1) where
  sets := {Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5), Metric.ball (1 : Set.Icc (0 : ℝ) 1) (3 / 5)}
  isOpenCover_univ := isOpenCover_iff.mpr ⟨fun U hU ↦ by
    rcases Set.mem_insert_iff.mp hU with rfl | h1
    · exact Metric.isOpen_ball
    · rw [Set.mem_singleton_iff.mp h1]; exact Metric.isOpen_ball,
    isSetCover_iff.mpr fun x _ ↦ by
      by_cases hx : (x : ℝ) < 3 / 5
      · refine Set.mem_sUnion.mpr ⟨Metric.ball 0 (3 / 5), by simp, Metric.mem_ball.mpr ?_⟩
        change |(x : ℝ) - 0| < 3 / 5; exact abs_lt.mpr ⟨by linarith [x.2.1], by linarith⟩
      · refine Set.mem_sUnion.mpr ⟨Metric.ball 1 (3 / 5), by simp, Metric.mem_ball.mpr ?_⟩
        change |(x : ℝ) - 1| < 3 / 5; exact abs_lt.mpr ⟨by linarith, by linarith [x.2.2]⟩⟩

/-- `twoBallUnitIntervalCover` has Lebesgue number at most $1 / 5$. -/
theorem lebesgueNumber_twoBallUnitIntervalCover_le :
    lebesgueNumber twoBallUnitIntervalCover ≤ 1 / 5 := by
  refine csSup_le (lebesgueSet_nonempty _) fun r ⟨hr, hcr⟩ ↦ ?_
  by_contra! hgt
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let q₁ : Set.Icc (0 : ℝ) 1 := ⟨7 / 20, by norm_num, by norm_num⟩
  let q₂ : Set.Icc (0 : ℝ) 1 := ⟨13 / 20, by norm_num, by norm_num⟩
  obtain ⟨U, hU, hsub⟩ := (le_iotaUDC_freeUDC_iff (e := OrderDual.toDual ⟨r, hr⟩)).mp hcr mid
  have hq₁ : q₁ ∈ Metric.ball mid r := Metric.mem_ball.mpr <| by
    change |(7 / 20 : ℝ) - 1 / 2| < r; linarith [show |(7 / 20 : ℝ) - 1 / 2| = 3 / 20 by norm_num]
  have hq₂ : q₂ ∈ Metric.ball mid r := Metric.mem_ball.mpr <| by
    change |(13 / 20 : ℝ) - 1 / 2| < r; linarith [show |(13 / 20 : ℝ) - 1 / 2| = 3 / 20 by norm_num]
  rcases Set.mem_insert_iff.mp hU with rfl | h1
  · have h2 := Metric.mem_ball.mp (hsub hq₂); change |(13 / 20 : ℝ) - 0| < 3 / 5 at h2
    norm_num at h2
  · rw [Set.mem_singleton_iff.mp h1] at hsub
    have h1' := Metric.mem_ball.mp (hsub hq₁); change |(7 / 20 : ℝ) - 1| < 3 / 5 at h1'
    norm_num at h1'

/-- `twoBallUnitIntervalCover` has cover diameter at least $1 / 2$. -/
theorem half_le_coverDiam_twoBallUnitIntervalCover :
    1 / 2 ≤ coverDiam twoBallUnitIntervalCover := by
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5) :=
    Metric.mem_ball_self (by norm_num)
  have hmid : mid ∈ Metric.ball (0 : Set.Icc (0 : ℝ) 1) (3 / 5) := Metric.mem_ball.mpr <| by
    change |(1 / 2 : ℝ) - 0| < 3 / 5; norm_num
  have hdist : dist (0 : Set.Icc (0 : ℝ) 1) mid = 1 / 2 := by
    change |(0 : ℝ) - 1 / 2| = 1 / 2; norm_num
  exact (hdist.symm.trans_le <| Metric.dist_le_diam_of_mem
    (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) h0 hmid).trans
    (diam_le_coverDiam_of_mem (by simp [twoBallUnitIntervalCover]))

/-- On `Set.Icc (0 : ℝ) 1`, `lebesgueNumber twoBallUnitIntervalCover < coverDiam
twoBallUnitIntervalCover`. -/
theorem lebesgueNumber_lt_coverDiam_twoBallUnitIntervalCover :
    lebesgueNumber twoBallUnitIntervalCover < coverDiam twoBallUnitIntervalCover :=
  lt_of_le_of_lt lebesgueNumber_twoBallUnitIntervalCover_le <|
    lt_of_lt_of_le (by norm_num : (1 : ℝ) / 5 < 1 / 2) half_le_coverDiam_twoBallUnitIntervalCover

/-- On `Set.Icc (0 : ℝ) 1`, the circumradius Kan extension on `trivialOpenCover` is at most $3 / 5$,
witnessed by the single-center uniform disk cover at $1 / 2$ of radius $3 / 5$. -/
theorem unitScaleVal_circumRad_trivialOpenCover_unitInterval_le :
    unitScaleVal
      ((circumRadFunctor (Set.Icc (0 : ℝ) 1)).obj (trivialOpenCover (Set.Icc (0 : ℝ) 1))) ≤
      3 / 5 := by
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem : ∀ x : Set.Icc (0 : ℝ) 1, x ∈ Metric.ball mid (3 / 5) := fun x ↦ by
    rw [Metric.mem_ball]; change |(x : ℝ) - 1 / 2| < 3 / 5
    exact abs_lt.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  let u : UniformDiskCover (Set.Icc (0 : ℝ) 1) :=
    { centers := {mid}
      grain := mkEps (3 / 5) (by norm_num) (by norm_num)
      covers_univ := fun x ↦ ⟨mid, Set.mem_singleton mid, hmem x⟩ }
  have hu : (iotaUDC (Set.Icc (0 : ℝ) 1)).obj u ≤ trivialOpenCover (Set.Icc (0 : ℝ) 1) :=
    isCoverRefinement_iff.mpr fun S _ ↦
      ⟨Metric.ball mid (3 / 5), ⟨mid, Set.mem_singleton mid, rfl⟩, fun x _ ↦ hmem x⟩
  simpa [u] using unitScaleVal_circumRadFunctor_le_of_le hu

/-- On `Set.Icc (0 : ℝ) 1`, `trivialOpenCover` has cover diameter $1$. -/
theorem coverDiam_trivialOpenCover_unitInterval_eq_one :
    coverDiam (trivialOpenCover (Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [coverDiam_def, sets_trivialOpenCover, Set.image_singleton, csSup_singleton,
    diam_univ_unitInterval]

/-- On `Set.Icc (0 : ℝ) 1`, the pointwise left Kan extension `circumRadFunctor` of `grainFunctor`
along `iotaUDC` is distinct from `diamFunctor`. -/
theorem circumRadFunctor_unitInterval_ne_diamFunctor :
    circumRadFunctor (Set.Icc (0 : ℝ) 1) ≠
      diamFunctor (Set.Icc (0 : ℝ) 1) diam_univ_unitInterval.le := by
  intro h
  have hval := congrArg
    (fun F ↦ unitScaleVal (F.obj (trivialOpenCover (Set.Icc (0 : ℝ) 1)))) h
  rw [unitScaleVal_diamFunctor_obj, coverDiam_trivialOpenCover_unitInterval_eq_one] at hval
  linarith [unitScaleVal_circumRad_trivialOpenCover_unitInterval_le]

/-- On `Set.Icc (0 : ℝ) 1`, `diamFunctor` is not a left Kan extension of
`grainFunctor ⋙ epsToUnitScale` along `iotaUDC` for any unit natural transformation. -/
theorem not_isLeftKanExtension_diamFunctor_unitInterval
    (η : grainFunctor (Set.Icc (0 : ℝ) 1) ⋙ epsToUnitScale ⟶
      iotaUDC (Set.Icc (0 : ℝ) 1) ⋙
        diamFunctor (Set.Icc (0 : ℝ) 1) diam_univ_unitInterval.le) :
    ¬ (diamFunctor (Set.Icc (0 : ℝ) 1) diam_univ_unitInterval.le).IsLeftKanExtension η := by
  intro hKan
  let C := circumRadFunctor (Set.Icc (0 : ℝ) 1)
  let D := diamFunctor (Set.Icc (0 : ℝ) 1) diam_univ_unitInterval.le
  let desc₁ : C ⟶ D :=
    C.descOfIsLeftKanExtension (circumRadLeftExtension (Set.Icc (0 : ℝ) 1)).hom D η
  let desc₂ : D ⟶ C :=
    @Functor.descOfIsLeftKanExtension _ _ _ _ _ _ D _ _ η hKan C
      (circumRadLeftExtension (Set.Icc (0 : ℝ) 1)).hom
  have heq : C = D := CategoryTheory.Functor.ext
    (fun c ↦ le_antisymm (leOfHom (desc₁.app c)) (leOfHom (desc₂.app c)))
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact circumRadFunctor_unitInterval_ne_diamFunctor heq

/-- On `TwoPointUnit`, `grainFunctor` admits no `EpsCat`-valued left Kan extension along `iotaUDC`,
since `discreteTwoPointCover` refines the free disk cover at every positive scale. -/
theorem not_exists_epsCat_leftKanExtension_grain_twoPointUnit :
    ¬ ∃ (D : OpenCover TwoPointUnit ⥤ EpsCat)
        (η : grainFunctor TwoPointUnit ⟶ iotaUDC TwoPointUnit ⋙ D),
      D.IsLeftKanExtension η := by
  rintro ⟨D, η, _⟩
  let d : EpsCat := D.obj discreteTwoPointCover
  let e : EpsCat := mkEps (epsVal d / 2) (half_pos (epsVal_pos d))
    (by linarith [epsVal_le_one d])
  let u : UniformDiskCover TwoPointUnit := (freeUDC TwoPointUnit).obj e
  have hu : (iotaUDC TwoPointUnit).obj u ≤ discreteTwoPointCover :=
    isCoverRefinement_iff.mpr fun S hS ↦ by
      rcases Set.mem_insert_iff.mp hS with rfl | h1
      · exact ⟨Metric.ball zeroTwoPoint (epsVal e), ⟨zeroTwoPoint, Set.mem_univ _, rfl⟩,
          Set.singleton_subset_iff.mpr (Metric.mem_ball_self (epsVal_pos e))⟩
      · rw [Set.mem_singleton_iff.mp h1]
        exact ⟨Metric.ball oneTwoPoint (epsVal e), ⟨oneTwoPoint, Set.mem_univ _, rfl⟩,
          Set.singleton_subset_iff.mpr (Metric.mem_ball_self (epsVal_pos e))⟩
  have hle : e ≤ d := (leOfHom (η.app u)).trans (D.monotone hu)
  rw [eps_le_iff] at hle
  have hval : epsVal d ≤ epsVal d / 2 := hle
  linarith [epsVal_pos d]

/-- On `Set.Icc (0 : ℝ) 1`, there is no natural transformation from `circumRadFunctor` to
`lebesgueFunctor ⋙ epsToUnitScale`, refuting $D \Rightarrow L$ without fullness of
`freeUDC ⋙ iotaUDC`. -/
theorem not_nonempty_natTrans_circumRad_to_lebesgue_unitInterval :
    ¬ Nonempty
      (circumRadFunctor (Set.Icc (0 : ℝ) 1) ⟶
        lebesgueFunctor (Set.Icc (0 : ℝ) 1) ⋙ epsToUnitScale) := by
  rintro ⟨η⟩
  have hle := unitScale_le_iff.mp (leOfHom (η.app (trivialOpenCover (Set.Icc (0 : ℝ) 1))))
  simp only [Functor.comp_obj, unitScaleVal_epsToUnitScale_obj, epsVal_lebesgueFunctor_obj] at hle
  have hleb : 1 ≤ lebesgueNumber (trivialOpenCover (Set.Icc (0 : ℝ) 1)) :=
    le_lebesgueNumber_of_forall_ball_subset zero_lt_one le_rfl fun _ ↦
      ⟨Set.univ, Set.mem_singleton _, Set.subset_univ _⟩
  linarith [unitScaleVal_circumRad_trivialOpenCover_unitInterval_le]

/-- On `TwoPointUnit`, there is no natural transformation from `diamFunctor` to
`lebesgueFunctor ⋙ epsToUnitScale`, since `discreteTwoPointCover` has diameter $0$ and Lebesgue
number $1$. -/
theorem not_nonempty_natTrans_diam_to_lebesgue_twoPointUnit :
    ¬ Nonempty
      (diamFunctor TwoPointUnit diam_univ_twoPointUnit.le ⟶
        lebesgueFunctor TwoPointUnit ⋙ epsToUnitScale) := by
  rintro ⟨η⟩
  have hle := unitScale_le_iff.mp (leOfHom (η.app discreteTwoPointCover))
  simp only [Functor.comp_obj, unitScaleVal_epsToUnitScale_obj, epsVal_lebesgueFunctor_obj,
    unitScaleVal_diamFunctor_obj, lebesgueNumber_discreteTwoPointCover,
    coverDiam_discreteTwoPointCover] at hle
  linarith

end MetricCounterexamples

end LebesgueDiameterAndKanExtensions

section ExpansionAndExhaustiveSequence

/-- Uniform disk cover expansion functor retaining `C.centers` and scaling `C.grain` by
$\times_{201/100}$. -/
noncomputable def expandUDC (Ω : Type*) [PseudoMetricSpace Ω] :
    UniformDiskCover Ω ⥤ UniformDiskCover Ω :=
  Monotone.functor (f := fun C ↦
    { centers := C.centers
      grain := (timesEps (201 / 100) (by norm_num)).obj C.grain
      covers_univ := fun x ↦ by
        obtain ⟨y, hy, hx⟩ := C.covers_univ x
        refine ⟨y, hy, Metric.ball_subset_ball ?_ hx⟩
        rw [epsVal_timesEps_obj]
        exact le_min (by linarith [epsVal_pos C.grain]) (epsVal_le_one C.grain) })
    fun _ _ h ↦ ⟨h.1, (timesEps (201 / 100) (by norm_num)).monotone h.2⟩

/-- Definitional unfolding of `expandUDC` on objects. -/
theorem expandUDC_obj_def {Ω : Type*} [PseudoMetricSpace Ω] (C : UniformDiskCover Ω) :
    ((expandUDC Ω).obj C).centers = C.centers ∧
      ((expandUDC Ω).obj C).grain = (timesEps (201 / 100) (by norm_num)).obj C.grain := ⟨rfl, rfl⟩

@[simp, grind =] theorem centers_expandUDC_obj {Ω : Type*} [PseudoMetricSpace Ω]
    (C : UniformDiskCover Ω) : ((expandUDC Ω).obj C).centers = C.centers := rfl

@[simp, grind =] theorem grain_expandUDC_obj {Ω : Type*} [PseudoMetricSpace Ω]
    (C : UniformDiskCover Ω) :
    ((expandUDC Ω).obj C).grain = (timesEps (201 / 100) (by norm_num)).obj C.grain := rfl

/-- Exact commutation `expandUDC Ω ⋙ grainFunctor Ω = grainFunctor Ω ⋙ timesEps (201 / 100) _`. -/
theorem expandUDC_comp_grainFunctor (Ω : Type*) [PseudoMetricSpace Ω] :
    expandUDC Ω ⋙ grainFunctor Ω = grainFunctor Ω ⋙ timesEps (201 / 100) (by norm_num) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Expanding a uniform disk cover produces a coarser uniform disk cover. -/
theorem expandUDC_obj_le {Ω : Type*} [PseudoMetricSpace Ω] (C : UniformDiskCover Ω) :
    (expandUDC Ω).obj C ≤ C :=
  ⟨Subset.rfl, le_min (by linarith [epsVal_pos C.grain]) (epsVal_le_one C.grain)⟩

/-- Natural transformation $\mathrm{Expand} \Rightarrow \mathrm{Id}$. -/
noncomputable def expandUDCNatTrans (Ω : Type*) [PseudoMetricSpace Ω] :
    expandUDC Ω ⟶ 𝟭 (UniformDiskCover Ω) where
  app C := homOfLE (expandUDC_obj_le C)

/-- When $\frac{201}{100}\,\mathrm{epsVal}(C.\mathrm{grain}) \le 1$, the expanded cover has
Lebesgue number at least `epsVal C.grain`. -/
theorem epsVal_grain_le_lebesgueNumber_expandUDC {Ω : Type*} [MetricSpace Ω]
    {C : UniformDiskCover Ω} (hgrain : 201 / 100 * epsVal C.grain ≤ 1) :
    epsVal C.grain ≤ lebesgueNumber ((expandUDC Ω).obj C).toOpenCover := by
  refine le_lebesgueNumber_of_forall_ball_subset (epsVal_pos C.grain) (epsVal_le_one C.grain)
    fun x ↦ ?_
  obtain ⟨y, hy, hxy⟩ := C.covers_univ x
  refine ⟨Metric.ball y (epsVal ((expandUDC Ω).obj C).grain), ⟨y, hy, rfl⟩, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball] at hxy hz ⊢
  rw [grain_expandUDC_obj, epsVal_timesEps_obj, min_eq_left hgrain]
  exact (dist_triangle z x y).trans_lt <|
    (add_lt_add hz hxy).trans (by linarith [epsVal_pos C.grain])

/-- Categorical `EpsCat` form of `epsVal_grain_le_lebesgueNumber_expandUDC`. -/
theorem lebesgueFunctor_expandUDC_le_grainFunctor {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    {C : UniformDiskCover Ω} (hgrain : 201 / 100 * epsVal C.grain ≤ 1) :
    (lebesgueFunctor Ω).obj ((iotaUDC Ω).obj ((expandUDC Ω).obj C)) ≤ (grainFunctor Ω).obj C :=
  epsVal_grain_le_lebesgueNumber_expandUDC hgrain

/-- Uniform disk cover of `Set.Icc (0 : ℝ) 1` with centers $\{0, 1\}$ and grain $3 / 5$, whose
$2.01$-expansion is clamped to radius $1$. -/
noncomputable def clampedUnitIntervalUDC : UniformDiskCover (Set.Icc (0 : ℝ) 1) where
  centers := {(0 : Set.Icc (0 : ℝ) 1), (1 : Set.Icc (0 : ℝ) 1)}
  grain := mkEps (3 / 5) (by norm_num) (by norm_num)
  covers_univ x := by
    by_cases hx : (x : ℝ) < 3 / 5
    · refine ⟨0, by simp, Metric.mem_ball.mpr ?_⟩
      change |(x : ℝ) - 0| < 3 / 5
      exact abs_lt.mpr ⟨by linarith [x.2.1], by linarith⟩
    · refine ⟨1, by simp, Metric.mem_ball.mpr ?_⟩
      change |(x : ℝ) - 1| < 3 / 5
      exact abs_lt.mpr ⟨by linarith, by linarith [x.2.2]⟩

@[simp, grind =] theorem centers_clampedUnitIntervalUDC :
    clampedUnitIntervalUDC.centers = {(0 : Set.Icc (0 : ℝ) 1), (1 : Set.Icc (0 : ℝ) 1)} := rfl

@[simp, grind =] theorem grain_clampedUnitIntervalUDC :
    clampedUnitIntervalUDC.grain = mkEps (3 / 5) (by norm_num) (by norm_num) := rfl

/-- On `Set.Icc (0 : ℝ) 1`, expanding `clampedUnitIntervalUDC` clamps its ball radius at $1$,
yielding open cover $\{[0, 1), (0, 1]\}$ of Lebesgue number at most $1 / 2 < 3 / 5$. -/
theorem lebesgueNumber_expandUDC_clampedUnitIntervalUDC_le :
    lebesgueNumber
      ((expandUDC (Set.Icc (0 : ℝ) 1)).obj clampedUnitIntervalUDC).toOpenCover ≤ 1 / 2 := by
  refine csSup_le (lebesgueSet_nonempty _) fun r ⟨hr, hcr⟩ ↦ ?_
  by_contra! hgt
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨U, hU, hsub⟩ := (le_iotaUDC_freeUDC_iff (e := OrderDual.toDual ⟨r, hr⟩)).mp hcr mid
  have h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ Metric.ball mid r := Metric.mem_ball.mpr <| by
    change |(0 : ℝ) - 1 / 2| < r; linarith [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
  have h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ Metric.ball mid r := Metric.mem_ball.mpr <| by
    change |(1 : ℝ) - 1 / 2| < r; linarith [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
  obtain ⟨y, hy, rfl⟩ := hU
  have hrad := epsVal_le_one ((expandUDC (Set.Icc (0 : ℝ) 1)).obj clampedUnitIntervalUDC).grain
  rcases Set.mem_insert_iff.mp hy with rfl | hy1
  · have hmem : dist (1 : Set.Icc (0 : ℝ) 1) 0 <
        epsVal ((expandUDC (Set.Icc (0 : ℝ) 1)).obj clampedUnitIntervalUDC).grain :=
      Metric.mem_ball.mp (hsub h1)
    have hd : dist (1 : Set.Icc (0 : ℝ) 1) 0 = 1 := by change |(1 : ℝ) - 0| = 1; norm_num
    linarith
  · obtain rfl := Set.mem_singleton_iff.mp hy1
    have hmem : dist (0 : Set.Icc (0 : ℝ) 1) 1 <
        epsVal ((expandUDC (Set.Icc (0 : ℝ) 1)).obj clampedUnitIntervalUDC).grain :=
      Metric.mem_ball.mp (hsub h0)
    have hd : dist (0 : Set.Icc (0 : ℝ) 1) 1 = 1 := by change |(0 : ℝ) - 1| = 1; norm_num
    linarith

/-- On `Set.Icc (0 : ℝ) 1`, there is no unconditional natural transformation from
`expandUDC ⋙ iotaUDC ⋙ lebesgueFunctor` to `grainFunctor`, showing the unclamped hypothesis
$\frac{201}{100}\,\mathrm{grain} \le 1$ is necessary. -/
theorem not_nonempty_natTrans_expandUDC_lebesgue_to_grain_unitInterval :
    ¬ Nonempty
      (expandUDC (Set.Icc (0 : ℝ) 1) ⋙ iotaUDC (Set.Icc (0 : ℝ) 1) ⋙
        lebesgueFunctor (Set.Icc (0 : ℝ) 1) ⟶
        grainFunctor (Set.Icc (0 : ℝ) 1)) := by
  rintro ⟨η⟩
  have hle := eps_le_iff.mp (leOfHom (η.app clampedUnitIntervalUDC))
  simp only [Functor.comp_obj, grainFunctor_obj, grain_clampedUnitIntervalUDC, epsVal_mkEps,
    epsVal_lebesgueFunctor_obj, iotaUDC_obj] at hle
  linarith [lebesgueNumber_expandUDC_clampedUnitIntervalUDC_le]

/-- Exhaustive sequence functor $\Gamma : \mathbb{N} \to \mathrm{UniformDiskCover}\,\Omega$ sending
$n$ to the free uniform disk cover of radius $\frac{1}{n + 3}$. -/
noncomputable def exhaustiveUDC (Ω : Type*) [PseudoMetricSpace Ω] : ℕ ⥤ UniformDiskCover Ω :=
  Monotone.functor (f := fun n ↦ (freeUDC Ω).obj
    (mkEps (1 / ((n : ℝ) + 3)) (by positivity)
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))))
    fun _ _ hmn ↦ (freeUDC Ω).monotone <| eps_le_iff.mpr <|
      one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn])

/-- Definitional evaluation of `exhaustiveUDC` on `n : ℕ`. -/
theorem exhaustiveUDC_obj (Ω : Type*) [PseudoMetricSpace Ω] (n : ℕ) :
    (exhaustiveUDC Ω).obj n = (freeUDC Ω).obj
      (mkEps (1 / ((n : ℝ) + 3)) (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))) := rfl

@[simp, grind =] theorem epsVal_grain_exhaustiveUDC_obj (Ω : Type*) [PseudoMetricSpace Ω] (n : ℕ) :
    epsVal ((exhaustiveUDC Ω).obj n).grain = 1 / ((n : ℝ) + 3) := rfl

/-- Every term of `exhaustiveUDC Ω` satisfies $\frac{201}{100}\,\mathrm{grain} \le 1$. -/
theorem two_zero_one_mul_grain_exhaustiveUDC_le_one (Ω : Type*) [PseudoMetricSpace Ω] (n : ℕ) :
    201 / 100 * epsVal ((exhaustiveUDC Ω).obj n).grain ≤ 1 := by
  rw [epsVal_grain_exhaustiveUDC_obj, mul_one_div]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

/-- On any pseudometric space, `coverDiam ((exhaustiveUDC Ω).obj n).toOpenCover ≤ 2 / (n + 3)`. -/
theorem coverDiam_exhaustiveUDC_le (Ω : Type*) [PseudoMetricSpace Ω] (n : ℕ) :
    coverDiam ((exhaustiveUDC Ω).obj n).toOpenCover ≤ 2 / ((n : ℝ) + 3) :=
  (coverDiam_toOpenCover_le_two_mul_grain _).trans_eq
    (by rw [epsVal_grain_exhaustiveUDC_obj, mul_one_div])

/-- For every $n \in \mathbb{N}$ on a metric space, the expanded $n$-th exhaustive
cover has Lebesgue number at least $\frac{1}{n + 3}$. -/
theorem one_div_le_lebesgueNumber_expandUDC_exhaustiveUDC (Ω : Type*) [MetricSpace Ω] (n : ℕ) :
    1 / ((n : ℝ) + 3) ≤
      lebesgueNumber ((expandUDC Ω).obj ((exhaustiveUDC Ω).obj n)).toOpenCover :=
  epsVal_grain_exhaustiveUDC_obj Ω n ▸
    epsVal_grain_le_lebesgueNumber_expandUDC (two_zero_one_mul_grain_exhaustiveUDC_le_one Ω n)

/-- Monotone Archimedean index functor `EpsCat ⥤ ℕ` ($e \mapsto \lceil 2 / e \rceil_+$). -/
noncomputable def epsToNatExhaustive : EpsCat ⥤ ℕ :=
  Monotone.functor (f := fun e ↦ Nat.ceil (2 / epsVal e)) fun _ b hab ↦
    Nat.ceil_mono <| div_le_div_of_nonneg_left (by norm_num) (epsVal_pos b) (eps_le_iff.mp hab)

/-- Archimedean bound `2 / (epsToNatExhaustive.obj e + 3) ≤ epsVal e`. -/
theorem two_div_epsToNatExhaustive_add_three_le (e : EpsCat) :
    2 / ((epsToNatExhaustive.obj e : ℝ) + 3) ≤ epsVal e := by
  have hmul : 2 ≤ (epsToNatExhaustive.obj e : ℝ) * epsVal e :=
    (div_le_iff₀ (epsVal_pos e)).mp (Nat.le_ceil (2 / epsVal e))
  rw [div_le_iff₀ (by positivity)]
  nlinarith [epsVal_pos e]

end ExpansionAndExhaustiveSequence

end Papers.arxiv_2301_09205
