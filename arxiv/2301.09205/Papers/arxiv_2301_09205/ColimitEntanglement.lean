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

public import Papers.arxiv_2301_09205.LebesgueAndDiameter
public import Papers.arxiv_2301_09205.QualifyingPair
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Metric Qualifying Actions, Adjoints, and Colimit Retracts (`arXiv:2301.09205`)

This module formalizes the metric qualifying-action consequences (Corollary 4, Section 3),
pre-right and post-right adjoint functors and their composition closure (Section 4 & Lemma 6.1),
diagram precomposition colimit comparison (Lemma 4.1), and limit/colimit retracts, thin-category
isomorphisms, partial-order equalities, and non-thin `Type` counterexamples (Lemma 4.2) of
`arXiv:2301.09205` (*The categorical basis of dynamical entropy* by Suddhasattwa Das).

## Main declarations

- `natTransOfCoverDiamLtLebesgueNumber`, `nonempty_natTrans_of_coverDiam_lt_lebesgueNumber`,
  `scaledLebesgueCommaQualifier`, `isQualifyingPair_scaledLebesgue_diam`: strict metric refinement
  of cover functors and contractive Lebesgue–diameter qualifying pairs.
- `not_isQualifyingPair_lebesgue_diam_twoPointUnit`,
  `not_forall_coverDiam_le_lebesgueNumber_of_natTrans_unitInterval`,
  `not_nonempty_natTrans_of_lebesgueNumber_le_coverDiam_unitInterval`: compact diameter-$1$
  sharpness counterexamples on `OpenCover`.
- `PreRightAdjoint.id`, `PreRightAdjoint.comp`, `HasPreRightAdjoint.id`,
  `HasPreRightAdjoint.comp`, `PostRightAdjoint.id`, `PostRightAdjoint.comp`,
  `HasPostRightAdjoint.id`, `HasPostRightAdjoint.comp`: pre-right and post-right adjoint API and
  composition closure.
- `timesEpsPostRightAdjoint`, `exhaustiveGrainPostRightAdjoint`,
  `exhaustiveOpenCoverPostRightAdjoint`, `expandedExhaustiveOpenCoverPostRightAdjoint`:
  post-right adjoints for positive scale multiplication and exhaustive cover sequences.
- `colimit_pre_of_hasColimit`, `PreRightAdjoint.limitRetraction`, `PreRightAdjoint.limitIso`,
  `HasPreRightAdjoint.limit_eq`, `PostRightAdjoint.colimitSection`, `PostRightAdjoint.colimitIso`,
  `HasPostRightAdjoint.colimit_eq`, `isEmpty_limitIso_fin2LimitCounterexample`,
  `isEmpty_colimitIso_fin2ColimitCounterexample`: colimit precomposition morphism, limit/colimit
  retracts, thin-category isomorphisms, and non-thin `Type` counterexamples.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Corollary 4 (`\label{cor:sdol}`, lines 315–322): `natTransOfCoverDiamLtLebesgueNumber`,
  `nonempty_natTrans_of_coverDiam_lt_lebesgueNumber`, `scaledLebesgueCommaQualifier`,
  `isQualifyingPair_scaledLebesgue_diam`, `not_isQualifyingPair_lebesgue_diam_twoPointUnit`,
  `not_forall_coverDiam_le_lebesgueNumber_of_natTrans_unitInterval`,
  `not_nonempty_natTrans_of_lebesgueNumber_le_coverDiam_unitInterval`.
- Lemma 4.1 (`\label{lem:df30}`, lines 348–350): `colimit_pre_of_hasColimit`.
- Section 4 pre- and post-right adjoints and Lemma 6.1 (`\label{lem:ddp3}`, lines 354–367,
  565–580, 630–640, 674–675, 952–959):
  `PreRightAdjoint.id`, `PreRightAdjoint.comp`, `PostRightAdjoint.id`, `PostRightAdjoint.comp`,
  `HasPostRightAdjoint.comp`, `timesEpsPostRightAdjoint`, `exhaustiveGrainPostRightAdjoint`,
  `exhaustiveOpenCoverPostRightAdjoint`, `expandedExhaustiveOpenCoverPostRightAdjoint`.
- Lemma 4.2 (`\label{lem:sd40}`, lines 368–376, 816–867):
  `PreRightAdjoint.limitRetraction`, `PreRightAdjoint.limitIso`, `HasPreRightAdjoint.limit_eq`,
  `PostRightAdjoint.colimitSection`, `PostRightAdjoint.colimitIso`,
  `HasPostRightAdjoint.colimit_eq`, `isEmpty_limitIso_fin2LimitCounterexample`,
  `isEmpty_colimitIso_fin2ColimitCounterexample`.

## Formalization notes

Two statement discrepancies in `arXiv:2301.09205` are resolved with explicit counterexamples and
repaired theorems:

1. **Direction, strictness, and one-way implication in Corollary 4**:
   Line 318 writes $\mathrm{Leb}(F'(i)) \le \mathrm{diam}(G'(i)) \iff F'(i) < G'(i)$. In the
   reverse-ordered scale category $[0, 1]^{\mathrm{op}}$, categorical inequality corresponds to
   $\mathrm{diam}(G'(i)) \le \mathrm{Leb}(F'(i))$; even in that direction, unscaled equality fails
   on `TwoPointUnit` (`not_isQualifyingPair_lebesgue_diam_twoPointUnit`), the converse
   $F' \Rightarrow G' \implies \mathrm{diam}(G'(i)) \le \mathrm{Leb}(F'(i))$ fails on
   `Set.Icc (0 : ℝ) 1` (`not_forall_coverDiam_le_lebesgueNumber_of_natTrans_unitInterval`), and
   the literal real inequality $\mathrm{Leb}(F'(i)) \le \mathrm{diam}(G'(i))$ does not imply
   refinement (`not_nonempty_natTrans_of_lebesgueNumber_le_coverDiam_unitInterval`). Strict
   separation $\mathrm{diam}(G'(i)) < \mathrm{Leb}(F'(i))$ yields $F' \Rightarrow G'$
   (`nonempty_natTrans_of_coverDiam_lt_lebesgueNumber`), and contractive rescaling $0 < c < 1$
   yields a qualifying pair (`isQualifyingPair_scaledLebesgue_diam`).
2. **Thinness requirement for limit/colimit isomorphism in Lemma 4.2**:
   In an arbitrary category $C$, a pre-right (resp. post-right) adjoint exhibits $\lim R$ (resp.
   $\mathrm{colim}\,R$) as a split subobject/quotient of $\lim (R \circ T)$ (resp.
   $\mathrm{colim}(R \circ T)$), rather than an isomorphic object; in `Type`, diagrams on `Fin 2`
   refute isomorphism (`isEmpty_limitIso_fin2LimitCounterexample`,
   `isEmpty_colimitIso_fin2ColimitCounterexample`). When $C$ is thin (including all preorder
   categories used in the dynamical applications), both become canonical isomorphisms.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Category Limits
open scoped ENNReal Papers.arxiv_2301_09205

/-! ### Diameter–Lebesgue number qualifying action and sharpness counterexamples -/

section DiameterLebesgueQualifying

/-- Natural transformation $F' \Rightarrow G'$ between `OpenCover Ω`-valued functors induced by
pointwise strict separation `coverDiam (G'.obj i) < lebesgueNumber (F'.obj i)`. -/
def natTransOfCoverDiamLtLebesgueNumber {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    {I : Type*} [Category* I] {F' G' : I ⥤ OpenCover Ω}
    (h : ∀ i : I, coverDiam (G'.obj i) < lebesgueNumber (F'.obj i)) : F' ⟶ G' :=
  natTransOfForallLE fun i ↦ openCover_le_of_coverDiam_lt_lebesgueNumber (h i)

/-- Definitional unfolding of `natTransOfCoverDiamLtLebesgueNumber`. -/
theorem natTransOfCoverDiamLtLebesgueNumber_def {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {I : Type*} [Category* I] {F' G' : I ⥤ OpenCover Ω}
    (h : ∀ i : I, coverDiam (G'.obj i) < lebesgueNumber (F'.obj i)) :
    natTransOfCoverDiamLtLebesgueNumber h = natTransOfForallLE
      (fun i ↦ openCover_le_of_coverDiam_lt_lebesgueNumber (h i)) := rfl

@[simp, grind =]
lemma natTransOfCoverDiamLtLebesgueNumber_app {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {I : Type*} [Category* I] {F' G' : I ⥤ OpenCover Ω}
    (h : ∀ i : I, coverDiam (G'.obj i) < lebesgueNumber (F'.obj i)) (i : I) :
    (natTransOfCoverDiamLtLebesgueNumber h).app i =
      homOfLE (openCover_le_of_coverDiam_lt_lebesgueNumber (h i)) := rfl

/-- If `coverDiam (G'.obj i) < lebesgueNumber (F'.obj i)` holds for every object `i : I` on a
compact nonempty metric space `Ω`, then there exists a natural transformation `F' ⟶ G'`. -/
theorem nonempty_natTrans_of_coverDiam_lt_lebesgueNumber {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] {I : Type*} [Category* I]
    {F' G' : I ⥤ OpenCover Ω}
    (h : ∀ i : I, coverDiam (G'.obj i) < lebesgueNumber (F'.obj i)) :
    Nonempty (F' ⟶ G') :=
  ⟨natTransOfCoverDiamLtLebesgueNumber h⟩

/-- Strict separation `coverDiam β < lebesgueNumber α` induced by categorical inequality after
rescaling `lebesgueFunctor Ω` by $0 < c < 1$. -/
theorem coverDiam_lt_lebesgueNumber_of_scaled_le {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) {α β : OpenCover Ω}
    (hle : (lebesgueFunctor Ω ⋙ timesEps c hc0 ⋙ epsToUnitScale).obj α ≤
      (diamFunctor Ω hdiam).obj β) :
    coverDiam β < lebesgueNumber α := by
  rw [unitScale_le_iff, unitScaleVal_diamFunctor_obj, Functor.comp_obj, Functor.comp_obj,
    unitScaleVal_epsToUnitScale_obj, epsVal_timesEps_obj, epsVal_lebesgueFunctor_obj] at hle
  have hle_mul : coverDiam β ≤ c * lebesgueNumber α := hle.trans (min_le_left _ _)
  have hpos : 0 < lebesgueNumber α := lebesgueNumber_pos α
  linarith [mul_lt_mul_of_pos_right hc1 hpos]

/-- Categorical comma qualifier for the contractively rescaled Lebesgue functor
`lebesgueFunctor Ω ⋙ timesEps c hc0 ⋙ epsToUnitScale` and `diamFunctor Ω hdiam` ($0 < c < 1$). -/
noncomputable def scaledLebesgueCommaQualifier (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c < 1) :
    CommaQualifier
      (lebesgueFunctor Ω ⋙ timesEps c hc0 ⋙ epsToUnitScale)
      (diamFunctor Ω hdiam) :=
  CommaQualifier.ofPreorder fun _ _ hle ↦
    openCover_le_of_coverDiam_lt_lebesgueNumber
      (coverDiam_lt_lebesgueNumber_of_scaled_le hdiam hc0 hc1 hle)

/-- Definitional unfolding of `scaledLebesgueCommaQualifier`. -/
theorem scaledLebesgueCommaQualifier_def (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c < 1) :
    scaledLebesgueCommaQualifier Ω hdiam c hc0 hc1 =
      CommaQualifier.ofPreorder (fun _ _ hle ↦
        openCover_le_of_coverDiam_lt_lebesgueNumber
          (coverDiam_lt_lebesgueNumber_of_scaled_le hdiam hc0 hc1 hle)) := rfl

@[simp, grind =]
lemma scaledLebesgueCommaQualifier_qualify (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c < 1) {α β : OpenCover Ω}
    (φ : (lebesgueFunctor Ω ⋙ timesEps c hc0 ⋙ epsToUnitScale).obj α ⟶
      (diamFunctor Ω hdiam).obj β) :
    (scaledLebesgueCommaQualifier Ω hdiam c hc0 hc1).qualify φ =
      homOfLE (openCover_le_of_coverDiam_lt_lebesgueNumber
        (coverDiam_lt_lebesgueNumber_of_scaled_le hdiam hc0 hc1 φ.le)) := rfl

/-- For every compact nonempty metric space `Ω` of diameter at most $1$ and every $0 < c < 1$,
`(lebesgueFunctor Ω ⋙ timesEps c hc0 ⋙ epsToUnitScale, diamFunctor Ω hdiam)` is a qualifying
pair of functors. -/
theorem isQualifyingPair_scaledLebesgue_diam (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    IsQualifyingPair
      (lebesgueFunctor Ω ⋙ timesEps c hc0 ⋙ epsToUnitScale)
      (diamFunctor Ω hdiam) :=
  ⟨scaledLebesgueCommaQualifier Ω hdiam c hc0 hc1⟩

/-- On the compact diameter-$1$ space `TwoPointUnit`, the unscaled pair
`(lebesgueFunctor TwoPointUnit ⋙ epsToUnitScale, diamFunctor TwoPointUnit _)` is not a qualifying
pair because `lebesgueNumber = 1 = coverDiam` at `discreteTwoPointCover` and `trivialOpenCover`
without cover refinement. -/
theorem not_isQualifyingPair_lebesgue_diam_twoPointUnit :
    ¬ IsQualifyingPair
      (lebesgueFunctor TwoPointUnit ⋙ epsToUnitScale)
      (diamFunctor TwoPointUnit diam_univ_twoPointUnit.le) := by
  rw [isQualifyingPair_iff_forall_le]
  push Not
  refine ⟨discreteTwoPointCover, trivialOpenCover TwoPointUnit, ?_,
    not_discreteTwoPointCover_le_trivialOpenCover⟩
  rw [unitScale_le_iff, unitScaleVal_diamFunctor_obj, Functor.comp_obj,
    unitScaleVal_epsToUnitScale_obj, epsVal_lebesgueFunctor_obj]
  exact coverDiam_trivial_eq_lebesgueNumber_discrete_twoPointUnit.le

/-- On any compact metric space, `trivialOpenCover Ω` has capped Lebesgue number $1$. -/
theorem lebesgueNumber_trivialOpenCover (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    lebesgueNumber (trivialOpenCover Ω) = 1 :=
  le_antisymm (lebesgueNumber_le_one _)
    (le_lebesgueNumber_of_forall_ball_subset zero_lt_one le_rfl fun _ ↦
      ⟨Set.univ, by simp, Set.subset_univ _⟩)

/-- On `Set.Icc (0 : ℝ) 1`, `trivialOpenCover` has cover diameter $1$. -/
theorem coverDiam_trivialOpenCover_unitInterval :
    coverDiam (trivialOpenCover (Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [coverDiam_def, sets_trivialOpenCover, Set.image_singleton, csSup_singleton,
    diam_univ_unitInterval]

/-- Witness on `Set.Icc (0 : ℝ) 1` showing that `F' ⟶ G'` can exist while
`lebesgueNumber (F'.obj i) < coverDiam (G'.obj i)`. -/
theorem exists_natTrans_unitInterval_lebesgueNumber_lt_coverDiam :
    ∃ F' G' : Discrete Unit ⥤ OpenCover (Set.Icc (0 : ℝ) 1),
      Nonempty (F' ⟶ G') ∧
        ∃ i : Discrete Unit,
          lebesgueNumber (F'.obj i) < coverDiam (G'.obj i) := by
  let F' : Discrete Unit ⥤ OpenCover (Set.Icc (0 : ℝ) 1) :=
    (Functor.const _).obj twoBallUnitIntervalCover
  exact ⟨F', F', ⟨𝟙 F'⟩, ⟨()⟩, lebesgueNumber_lt_coverDiam_twoBallUnitIntervalCover⟩

/-- On `Set.Icc (0 : ℝ) 1`, the converse implication
`Nonempty (F' ⟶ G') → ∀ i, coverDiam (G'.obj i) ≤ lebesgueNumber (F'.obj i)` is false. -/
theorem not_forall_coverDiam_le_lebesgueNumber_of_natTrans_unitInterval :
    ¬ (∀ F' G' : Discrete Unit ⥤ OpenCover (Set.Icc (0 : ℝ) 1),
      Nonempty (F' ⟶ G') →
        ∀ i : Discrete Unit,
          coverDiam (G'.obj i) ≤ lebesgueNumber (F'.obj i)) := by
  push Not
  obtain ⟨F', G', hhom, i, hlt⟩ := exists_natTrans_unitInterval_lebesgueNumber_lt_coverDiam
  exact ⟨F', G', hhom, i, hlt⟩

/-- On `Set.Icc (0 : ℝ) 1`, `lebesgueNumber twoBallUnitIntervalCover` is at most
`coverDiam (trivialOpenCover _)`. -/
theorem lebesgueNumber_twoBall_le_coverDiam_trivial_unitInterval :
    lebesgueNumber twoBallUnitIntervalCover ≤
      coverDiam (trivialOpenCover (Set.Icc (0 : ℝ) 1)) := by
  rw [coverDiam_trivialOpenCover_unitInterval]
  exact lebesgueNumber_le_one _

/-- On `Set.Icc (0 : ℝ) 1`, `trivialOpenCover` does not refine `twoBallUnitIntervalCover`. -/
theorem not_twoBallUnitIntervalCover_le_trivialOpenCover :
    ¬ (twoBallUnitIntervalCover ≤ trivialOpenCover (Set.Icc (0 : ℝ) 1)) := by
  intro hle
  have hanti := lebesgueNumber_anti hle
  rw [lebesgueNumber_trivialOpenCover] at hanti
  linarith [lebesgueNumber_twoBallUnitIntervalCover_le]

/-- On `Set.Icc (0 : ℝ) 1`, the reversed real inequality
`∀ i, lebesgueNumber (F'.obj i) ≤ coverDiam (G'.obj i)` does not imply `Nonempty (F' ⟶ G')`. -/
theorem not_nonempty_natTrans_of_lebesgueNumber_le_coverDiam_unitInterval :
    ∃ F' G' : Discrete Unit ⥤ OpenCover (Set.Icc (0 : ℝ) 1),
      (∀ i : Discrete Unit,
        lebesgueNumber (F'.obj i) ≤ coverDiam (G'.obj i)) ∧
        ¬ Nonempty (F' ⟶ G') := by
  let F' : Discrete Unit ⥤ OpenCover (Set.Icc (0 : ℝ) 1) :=
    (Functor.const _).obj twoBallUnitIntervalCover
  let G' : Discrete Unit ⥤ OpenCover (Set.Icc (0 : ℝ) 1) :=
    (Functor.const _).obj (trivialOpenCover (Set.Icc (0 : ℝ) 1))
  refine ⟨F', G', fun _ ↦ lebesgueNumber_twoBall_le_coverDiam_trivial_unitInterval, ?_⟩
  rw [nonempty_natTrans_iff_forall_le]
  push Not
  exact ⟨⟨()⟩, not_twoBallUnitIntervalCover_le_trivialOpenCover⟩

end DiameterLebesgueQualifying

/-! ### Pre-right adjoints, post-right adjoints, and composition closure -/

section PreAndPostRightAdjoints

/-- Definitional unfolding of `HasPreRightAdjoint`. -/
theorem hasPreRightAdjoint_def {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) :
    HasPreRightAdjoint T = Nonempty (PreRightAdjoint T) := rfl

@[simp, grind =]
lemma hasPreRightAdjoint_iff {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) :
    HasPreRightAdjoint T ↔ Nonempty (PreRightAdjoint T) := Iff.rfl

namespace PreRightAdjoint

/-- Canonical pre-right adjoint of the identity functor `𝟭 A`. -/
@[simps]
def id (A : Type*) [Category* A] : PreRightAdjoint (𝟭 A) where
  right := 𝟭 A
  counit := 𝟙 (𝟭 A)

/-- Composition of pre-right adjoints for `F : A ⥤ B` and `G : B ⥤ C`. -/
@[simps]
def comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ B} {G : B ⥤ C}
    (pF : PreRightAdjoint F) (pG : PreRightAdjoint G) : PreRightAdjoint (F ⋙ G) where
  right := pG.right ⋙ pF.right
  counit :=
    { app c := G.map (pF.counit.app (pG.right.obj c)) ≫ pG.counit.app c
      naturality _ _ f := by
        have hc := pF.counit.naturality (pG.right.map f)
        have hg := pG.counit.naturality f
        dsimp at hc hg ⊢
        rw [← G.map_comp_assoc, hc, G.map_comp_assoc, hg, assoc] }

/-- Construct a `PreRightAdjoint` between preorders from `∀ b, T.obj (right.obj b) ≤ b`. -/
@[simps]
def ofPreorder {A B : Type*} [Preorder A] [Preorder B] {T : A ⥤ B} (right : B ⥤ A)
    (h : ∀ b : B, T.obj (right.obj b) ≤ b) : PreRightAdjoint T where
  right := right
  counit := natTransOfForallLE h

end PreRightAdjoint

/-- The identity functor `𝟭 A` has a pre-right adjoint. -/
theorem HasPreRightAdjoint.id (A : Type*) [Category* A] : HasPreRightAdjoint (𝟭 A) :=
  ⟨PreRightAdjoint.id A⟩

/-- Pre-right adjointness is closed under functor composition. -/
theorem HasPreRightAdjoint.comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} (hF : HasPreRightAdjoint F) (hG : HasPreRightAdjoint G) :
    HasPreRightAdjoint (F ⋙ G) :=
  let ⟨pF⟩ := hF; let ⟨pG⟩ := hG; ⟨pF.comp pG⟩

/-- Definitional unfolding of `HasPostRightAdjoint`. -/
theorem hasPostRightAdjoint_def {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) :
    HasPostRightAdjoint T = Nonempty (PostRightAdjoint T) := rfl

@[simp, grind =]
lemma hasPostRightAdjoint_iff {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) :
    HasPostRightAdjoint T ↔ Nonempty (PostRightAdjoint T) := Iff.rfl

namespace PostRightAdjoint

/-- Canonical post-right adjoint of the identity functor `𝟭 A`. -/
@[simps]
def id (A : Type*) [Category* A] : PostRightAdjoint (𝟭 A) where
  right := 𝟭 A
  unit := 𝟙 (𝟭 A)

/-- Composition of post-right adjoints: if `pF` is a post-right adjoint to `F : A ⥤ B` and `pG` is
a post-right adjoint to `G : B ⥤ C`, then `pG.right ⋙ pF.right` is a post-right adjoint to
`F ⋙ G`. -/
@[simps]
def comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ B} {G : B ⥤ C}
    (pF : PostRightAdjoint F) (pG : PostRightAdjoint G) : PostRightAdjoint (F ⋙ G) where
  right := pG.right ⋙ pF.right
  unit :=
    { app c := pG.unit.app c ≫ G.map (pF.unit.app (pG.right.obj c))
      naturality _ _ f := by
        have hg := pG.unit.naturality f
        have hu := pF.unit.naturality (pG.right.map f)
        dsimp at hg hu ⊢
        rw [reassoc_of% hg, ← G.map_comp, hu, G.map_comp, assoc] }

/-- Construct a `PostRightAdjoint` between preorders from `∀ b, b ≤ T.obj (right.obj b)`. -/
@[simps]
def ofPreorder {A B : Type*} [Preorder A] [Preorder B] {T : A ⥤ B} (right : B ⥤ A)
    (h : ∀ b : B, b ≤ T.obj (right.obj b)) : PostRightAdjoint T where
  right := right
  unit := natTransOfForallLE h

end PostRightAdjoint

/-- The identity functor `𝟭 A` has a post-right adjoint. -/
theorem HasPostRightAdjoint.id (A : Type*) [Category* A] : HasPostRightAdjoint (𝟭 A) :=
  ⟨PostRightAdjoint.id A⟩

/-- Composition of two functors admitting post-right adjoints also admits a post-right adjoint. -/
theorem HasPostRightAdjoint.comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} (hF : HasPostRightAdjoint F) (hG : HasPostRightAdjoint G) :
    HasPostRightAdjoint (F ⋙ G) :=
  let ⟨pF⟩ := hF; let ⟨pG⟩ := hG; ⟨pF.comp pG⟩

end PreAndPostRightAdjoints

/-! ### Metric post-right adjoints for scale multiplication and exhaustive sequences -/

section MetricPostRightAdjoints

/-- Capped division `divEps a ha` bundled as a post-right adjoint to `timesEps a ha` ($a > 0$). -/
noncomputable def timesEpsPostRightAdjoint (a : ℝ) (ha : 0 < a) :
    PostRightAdjoint (timesEps a ha) where
  right := divEps a ha
  unit := idToTimesCompDivEps a ha

/-- Definitional unfolding of `timesEpsPostRightAdjoint`. -/
theorem timesEpsPostRightAdjoint_def (a : ℝ) (ha : 0 < a) :
    timesEpsPostRightAdjoint a ha = ⟨divEps a ha, idToTimesCompDivEps a ha⟩ := rfl

@[simp, grind =]
lemma timesEpsPostRightAdjoint_right (a : ℝ) (ha : 0 < a) :
    (timesEpsPostRightAdjoint a ha).right = divEps a ha := rfl

@[simp, grind =]
lemma timesEpsPostRightAdjoint_unit (a : ℝ) (ha : 0 < a) :
    (timesEpsPostRightAdjoint a ha).unit = idToTimesCompDivEps a ha := rfl

/-- For every $a > 0$, `timesEps a ha` admits a post-right adjoint. -/
theorem hasPostRightAdjoint_timesEps (a : ℝ) (ha : 0 < a) :
    HasPostRightAdjoint (timesEps a ha) :=
  ⟨timesEpsPostRightAdjoint a ha⟩

/-- Post-right adjoint to `exhaustiveUDC Ω ⋙ grainFunctor Ω` given by `epsToNatExhaustive`. -/
noncomputable def exhaustiveGrainPostRightAdjoint (Ω : Type*) [PseudoMetricSpace Ω] :
    PostRightAdjoint (exhaustiveUDC Ω ⋙ grainFunctor Ω) :=
  PostRightAdjoint.ofPreorder epsToNatExhaustive fun e ↦ by
    rw [eps_le_iff, Functor.comp_obj, grainFunctor_obj, epsVal_grain_exhaustiveUDC_obj]
    have h12 : 1 / ((epsToNatExhaustive.obj e : ℝ) + 3) ≤
        2 / ((epsToNatExhaustive.obj e : ℝ) + 3) := by
      have hden : (0 : ℝ) < (epsToNatExhaustive.obj e : ℝ) + 3 := by positivity
      exact div_le_div_of_nonneg_right (by norm_num) hden.le
    exact h12.trans (two_div_epsToNatExhaustive_add_three_le e)

@[simp, grind =]
lemma exhaustiveGrainPostRightAdjoint_right (Ω : Type*) [PseudoMetricSpace Ω] :
    (exhaustiveGrainPostRightAdjoint Ω).right = epsToNatExhaustive := rfl

/-- On any pseudometric space `Ω`, `exhaustiveUDC Ω ⋙ grainFunctor Ω` has a post-right adjoint. -/
theorem hasPostRightAdjoint_exhaustiveGrain (Ω : Type*) [PseudoMetricSpace Ω] :
    HasPostRightAdjoint (exhaustiveUDC Ω ⋙ grainFunctor Ω) :=
  ⟨exhaustiveGrainPostRightAdjoint Ω⟩

/-- Post-right adjoint to `exhaustiveUDC Ω ⋙ iotaUDC Ω` on any compact metric space `Ω`. -/
noncomputable def exhaustiveOpenCoverPostRightAdjoint (Ω : Type*) [MetricSpace Ω]
    [CompactSpace Ω] :
    PostRightAdjoint (exhaustiveUDC Ω ⋙ iotaUDC Ω) :=
  PostRightAdjoint.ofPreorder
    (lebesgueFunctor Ω ⋙ timesEps (1 / 2) (by norm_num) ⋙ epsToNatExhaustive)
    fun c ↦ by
      by_cases hne : Nonempty Ω
      · refine @openCover_le_of_coverDiam_lt_lebesgueNumber Ω _ _ hne _ _ ?_
        let e : EpsCat := (lebesgueFunctor Ω ⋙ timesEps (1 / 2) (by norm_num)).obj c
        have hdiam : coverDiam ((exhaustiveUDC Ω ⋙ iotaUDC Ω).obj (epsToNatExhaustive.obj e)) ≤
            epsVal e := by
          rw [Functor.comp_obj, iotaUDC_obj]
          exact (coverDiam_exhaustiveUDC_le Ω _).trans (two_div_epsToNatExhaustive_add_three_le e)
        have he : epsVal e < lebesgueNumber c := by
          have hle : epsVal e ≤ 1 / 2 * lebesgueNumber c := by
            simp only [e, Functor.comp_obj, epsVal_timesEps_obj, epsVal_lebesgueFunctor_obj]
            exact min_le_left _ _
          linarith [lebesgueNumber_pos c]
        exact hdiam.trans_lt he
      · rw [openCover_le_iff]
        refine Dynamics.isCoverRefinement_iff.mpr fun S hS ↦ ?_
        rw [Functor.comp_obj, iotaUDC_obj, UniformDiskCover.sets_toOpenCover] at hS
        rcases hS with ⟨y, _, _⟩
        exact False.elim (hne ⟨y⟩)

@[simp, grind =]
lemma exhaustiveOpenCoverPostRightAdjoint_right (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    (exhaustiveOpenCoverPostRightAdjoint Ω).right =
      lebesgueFunctor Ω ⋙ timesEps (1 / 2) (by norm_num) ⋙ epsToNatExhaustive := rfl

/-- On any compact metric space `Ω`, `exhaustiveUDC Ω ⋙ iotaUDC Ω` admits a post-right adjoint. -/
theorem hasPostRightAdjoint_exhaustiveOpenCover (Ω : Type*) [MetricSpace Ω] [CompactSpace Ω] :
    HasPostRightAdjoint (exhaustiveUDC Ω ⋙ iotaUDC Ω) :=
  ⟨exhaustiveOpenCoverPostRightAdjoint Ω⟩

/-- Post-right adjoint to the expanded exhaustive cover sequence
`exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω` on any compact metric space `Ω`. -/
noncomputable def expandedExhaustiveOpenCoverPostRightAdjoint (Ω : Type*) [MetricSpace Ω]
    [CompactSpace Ω] :
    PostRightAdjoint (exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω) :=
  have ha : (0 : ℝ) < 1 / 5 := by norm_num
  PostRightAdjoint.ofPreorder
    (lebesgueFunctor Ω ⋙ timesEps (1 / 5) ha ⋙ epsToNatExhaustive)
    fun c ↦ by
      by_cases hne : Nonempty Ω
      · refine @openCover_le_of_coverDiam_lt_lebesgueNumber Ω _ _ hne _ _ ?_
        let e : EpsCat := (lebesgueFunctor Ω ⋙ timesEps (1 / 5) ha).obj c
        let N : ℕ := epsToNatExhaustive.obj e
        have hcov : coverDiam ((expandUDC Ω).obj ((exhaustiveUDC Ω).obj N)).toOpenCover ≤
            201 / 100 * (2 / ((N : ℝ) + 3)) := by
          have h1 := coverDiam_toOpenCover_le_two_mul_grain
            ((expandUDC Ω).obj ((exhaustiveUDC Ω).obj N))
          have h2 : epsVal ((expandUDC Ω).obj ((exhaustiveUDC Ω).obj N)).grain ≤
              201 / 100 * (1 / ((N : ℝ) + 3)) := by
            rw [grain_expandUDC_obj, epsVal_timesEps_obj, epsVal_grain_exhaustiveUDC_obj]
            exact min_le_left _ _
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by ring))
        have harch : 2 / ((N : ℝ) + 3) ≤ 1 / 5 * lebesgueNumber c := by
          refine (two_div_epsToNatExhaustive_add_three_le e).trans ?_
          simp only [e, Functor.comp_obj, epsVal_timesEps_obj, epsVal_lebesgueFunctor_obj]
          exact min_le_left _ _
        have hlt : 201 / 100 * (2 / ((N : ℝ) + 3)) < lebesgueNumber c := by
          linarith [lebesgueNumber_pos c]
        change coverDiam ((expandUDC Ω).obj ((exhaustiveUDC Ω).obj N)).toOpenCover <
          lebesgueNumber c
        exact hcov.trans_lt hlt
      · rw [openCover_le_iff]
        refine Dynamics.isCoverRefinement_iff.mpr fun S hS ↦ ?_
        rw [Functor.comp_obj, Functor.comp_obj, iotaUDC_obj,
          UniformDiskCover.sets_toOpenCover] at hS
        rcases hS with ⟨y, _, _⟩
        exact False.elim (hne ⟨y⟩)

@[simp, grind =]
lemma expandedExhaustiveOpenCoverPostRightAdjoint_right (Ω : Type*) [MetricSpace Ω]
    [CompactSpace Ω] :
    (expandedExhaustiveOpenCoverPostRightAdjoint Ω).right =
      lebesgueFunctor Ω ⋙ timesEps (1 / 5) (by norm_num) ⋙ epsToNatExhaustive := rfl

/-- On any compact metric space `Ω`, `exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω` admits a
post-right adjoint. -/
theorem hasPostRightAdjoint_expandedExhaustiveOpenCover (Ω : Type*) [MetricSpace Ω]
    [CompactSpace Ω] :
    HasPostRightAdjoint (exhaustiveUDC Ω ⋙ expandUDC Ω ⋙ iotaUDC Ω) :=
  ⟨expandedExhaustiveOpenCoverPostRightAdjoint Ω⟩

end MetricPostRightAdjoints

/-! ### Colimit precomposition, limit/colimit retracts, and thin isomorphisms -/

section LimitColimitPreservation

/-- Canonical colimit comparison morphism `colimit (P ⋙ m) ⟶ colimit m` induced by precomposing a
diagram `m : X ⥤ Z` with `P : N ⥤ X`. -/
noncomputable def colimit_pre_of_hasColimit {N X Z : Type*} [Category* N] [Category* X]
    [Category* Z]
    (P : N ⥤ X) (m : X ⥤ Z) [HasColimit m] [HasColimit (P ⋙ m)] :
    Limits.colimit (P ⋙ m) ⟶ Limits.colimit m :=
  Limits.colimit.pre m P

section GeneralCategory

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {T : A ⥤ B}

/-- Retraction `limit (T ⋙ R) ⟶ limit R` of `limit.pre R T` induced by a pre-right adjoint `p` to
`T : A ⥤ B`. -/
noncomputable def PreRightAdjoint.limitRetraction (p : PreRightAdjoint T) (R : B ⥤ C)
    [HasLimit R] [HasLimit (T ⋙ R)] : limit (T ⋙ R) ⟶ limit R :=
  limit.lift R
    { pt := limit (T ⋙ R)
      π :=
        { app b := limit.π (T ⋙ R) (p.right.obj b) ≫ R.map (p.counit.app b)
          naturality _ _ f := by
            have hc := p.counit.naturality f
            dsimp at hc ⊢
            rw [id_comp, ← limit.w_assoc (T ⋙ R) (p.right.map f), assoc]
            dsimp
            rw [← R.map_comp, hc, R.map_comp] } }

@[reassoc (attr := simp)]
lemma PreRightAdjoint.limitRetraction_π (p : PreRightAdjoint T) (R : B ⥤ C)
    [HasLimit R] [HasLimit (T ⋙ R)] (b : B) :
    p.limitRetraction R ≫ limit.π R b =
      limit.π (T ⋙ R) (p.right.obj b) ≫ R.map (p.counit.app b) :=
  limit.lift_π _ b

/-- A pre-right adjoint `p` to `T` makes `p.limitRetraction R` a left inverse (retraction) of
`limit.pre R T`. -/
@[reassoc (attr := simp)]
theorem PreRightAdjoint.limit_pre_comp_limitRetraction (p : PreRightAdjoint T) (R : B ⥤ C)
    [HasLimit R] [HasLimit (T ⋙ R)] :
    limit.pre R T ≫ p.limitRetraction R = 𝟙 (limit R) := by
  refine limit.hom_ext fun b ↦ ?_
  rw [assoc, limitRetraction_π, limit.pre_π_assoc, id_comp]
  exact limit.w R (p.counit.app b)

/-- Given `p : PreRightAdjoint T`, `limit.pre R T` is a split monomorphism in every category `C`
admitting both limits. -/
noncomputable def PreRightAdjoint.splitMonoLimitPre (p : PreRightAdjoint T) (R : B ⥤ C)
    [HasLimit R] [HasLimit (T ⋙ R)] : SplitMono (limit.pre R T) where
  retraction := p.limitRetraction R
  id := p.limit_pre_comp_limitRetraction R

/-- When `C` is thin, a pre-right adjoint `p` to `T` induces an isomorphism
`limit R ≅ limit (T ⋙ R)`. -/
@[simps]
noncomputable def PreRightAdjoint.limitIso [Quiver.IsThin C] (p : PreRightAdjoint T) (R : B ⥤ C)
    [HasLimit R] [HasLimit (T ⋙ R)] : limit R ≅ limit (T ⋙ R) where
  hom := limit.pre R T
  inv := p.limitRetraction R
  hom_inv_id := p.limit_pre_comp_limitRetraction R
  inv_hom_id := Subsingleton.elim _ _

/-- Section `colimit R ⟶ colimit (T ⋙ R)` of `colimit.pre R T` induced by a post-right adjoint `p`
to `T : A ⥤ B`. -/
noncomputable def PostRightAdjoint.colimitSection (p : PostRightAdjoint T) (R : B ⥤ C)
    [HasColimit R] [HasColimit (T ⋙ R)] : colimit R ⟶ colimit (T ⋙ R) :=
  colimit.desc R
    { pt := colimit (T ⋙ R)
      ι :=
        { app b := R.map (p.unit.app b) ≫ colimit.ι (T ⋙ R) (p.right.obj b)
          naturality b _ f := by
            have hu := p.unit.naturality f
            dsimp at hu ⊢
            rw [comp_id, ← R.map_comp_assoc, hu, R.map_comp_assoc]
            exact congrArg (R.map (p.unit.app b) ≫ ·) (colimit.w (T ⋙ R) (p.right.map f)) } }

@[reassoc (attr := simp)]
lemma PostRightAdjoint.ι_colimitSection (p : PostRightAdjoint T) (R : B ⥤ C)
    [HasColimit R] [HasColimit (T ⋙ R)] (b : B) :
    colimit.ι R b ≫ p.colimitSection R =
      R.map (p.unit.app b) ≫ colimit.ι (T ⋙ R) (p.right.obj b) :=
  colimit.ι_desc _ b

/-- A post-right adjoint `p` to `T` makes `p.colimitSection R` a right inverse (section) of
`colimit.pre R T`. -/
@[reassoc (attr := simp)]
theorem PostRightAdjoint.colimitSection_comp_colimit_pre (p : PostRightAdjoint T) (R : B ⥤ C)
    [HasColimit R] [HasColimit (T ⋙ R)] :
    p.colimitSection R ≫ colimit.pre R T = 𝟙 (colimit R) := by
  refine colimit.hom_ext fun b ↦ ?_
  rw [ι_colimitSection_assoc, colimit.ι_pre, comp_id]
  exact colimit.w R (p.unit.app b)

/-- Given `p : PostRightAdjoint T`, `colimit.pre R T` is a split epimorphism in every category `C`
admitting both colimits. -/
noncomputable def PostRightAdjoint.splitEpiColimitPre (p : PostRightAdjoint T) (R : B ⥤ C)
    [HasColimit R] [HasColimit (T ⋙ R)] : SplitEpi (colimit.pre R T) where
  section_ := p.colimitSection R
  id := p.colimitSection_comp_colimit_pre R

/-- When `C` is thin, a post-right adjoint `p` to `T` induces an isomorphism
`colimit R ≅ colimit (T ⋙ R)`. -/
@[simps]
noncomputable def PostRightAdjoint.colimitIso [Quiver.IsThin C] (p : PostRightAdjoint T)
    (R : B ⥤ C) [HasColimit R] [HasColimit (T ⋙ R)] : colimit R ≅ colimit (T ⋙ R) where
  hom := p.colimitSection R
  inv := colimit.pre R T
  hom_inv_id := p.colimitSection_comp_colimit_pre R
  inv_hom_id := Subsingleton.elim _ _

end GeneralCategory

section PartialOrderTarget

variable {A B C : Type*} [Category* A] [Category* B] [PartialOrder C] {T : A ⥤ B}

/-- In a partial order `C`, if `T : A ⥤ B` has a pre-right adjoint, then
`limit R = limit (T ⋙ R)`. -/
theorem HasPreRightAdjoint.limit_eq (hT : HasPreRightAdjoint T) (R : B ⥤ C)
    [HasLimit R] [HasLimit (T ⋙ R)] : limit R = limit (T ⋙ R) := by
  obtain ⟨p⟩ := hT
  exact le_antisymm (leOfHom (limit.pre R T)) (leOfHom (p.limitRetraction R))

/-- In a partial order `C`, if `T : A ⥤ B` has a post-right adjoint, then
`colimit R = colimit (T ⋙ R)`. -/
theorem HasPostRightAdjoint.colimit_eq (hT : HasPostRightAdjoint T) (R : B ⥤ C)
    [HasColimit R] [HasColimit (T ⋙ R)] : colimit R = colimit (T ⋙ R) := by
  obtain ⟨p⟩ := hT
  exact le_antisymm (leOfHom (p.colimitSection R)) (leOfHom (colimit.pre R T))

end PartialOrderTarget

end LimitColimitPreservation

/-! ### Non-thin `Type` counterexamples to limit and colimit isomorphisms -/

section NonThinTypeCounterexamples

/-- Bijective-on-objects functor `Discrete Bool ⥤ Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToFin2Functor : Discrete Bool ⥤ Fin 2 :=
  Discrete.functor fun b ↦ if b then 1 else 0

/-- Pre-right adjoint to `boolToFin2Functor` given by the constant functor at `false`. -/
def boolToFin2PreRightAdjoint : PreRightAdjoint boolToFin2Functor where
  right := (Functor.const (Fin 2)).obj ⟨false⟩
  counit := natTransOfForallLE fun b ↦ Fin.zero_le b

/-- `boolToFin2Functor` admits a pre-right adjoint. -/
theorem hasPreRightAdjoint_boolToFin2Functor : HasPreRightAdjoint boolToFin2Functor :=
  ⟨boolToFin2PreRightAdjoint⟩

/-- Post-right adjoint to `boolToFin2Functor` given by the constant functor at `true`. -/
def boolToFin2PostRightAdjoint : PostRightAdjoint boolToFin2Functor where
  right := (Functor.const (Fin 2)).obj ⟨true⟩
  unit := natTransOfForallLE fun b ↦ Fin.le_last b

/-- `boolToFin2Functor` admits a post-right adjoint. -/
theorem hasPostRightAdjoint_boolToFin2Functor : HasPostRightAdjoint boolToFin2Functor :=
  ⟨boolToFin2PostRightAdjoint⟩

/-- Object assignment `0 ↦ PUnit`, `1 ↦ Bool` on `Fin 2`. -/
def fin2LimitObj : Fin 2 → Type
  | ⟨0, _⟩ => PUnit
  | ⟨_ + 1, _⟩ => Bool

/-- Morphism assignment for `fin2LimitCounterexampleDiagram`. -/
def fin2LimitMap : ∀ {i j : Fin 2}, (i ⟶ j) → (fin2LimitObj i ⟶ fin2LimitObj j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 PUnit
  | ⟨0, _⟩, ⟨_ + 1, _⟩, _ => TypeCat.ofHom fun _ ↦ false
  | ⟨_ + 1, _⟩, ⟨0, _⟩, f => False.elim (Nat.not_succ_le_zero _ f.le)
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _ => 𝟙 Bool

/-- Diagram `Fin 2 ⥤ Type` sending `0 ↦ PUnit`, `1 ↦ Bool`, and `0 ⟶ 1` to `fun _ ↦ false`. -/
def fin2LimitCounterexampleDiagram : Fin 2 ⥤ Type where
  obj := fin2LimitObj
  map := fin2LimitMap
  map_id | ⟨0, _⟩ | ⟨_ + 1, _⟩ => rfl
  map_comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ | ⟨0, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _
    | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ => rfl
    | ⟨_ + 1, _⟩, ⟨0, _⟩, _, f, _ => False.elim (Nat.not_succ_le_zero _ f.le)
    | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩, _, g | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩, _, g =>
      False.elim (Nat.not_succ_le_zero _ g.le)

/-- In `Type`, `boolToFin2Functor` has a pre-right adjoint, yet `limit R` (`≅ PUnit`) and
`limit (boolToFin2Functor ⋙ R)` (`≅ PUnit × Bool`) are not isomorphic. -/
theorem isEmpty_limitIso_fin2LimitCounterexample :
    IsEmpty (limit fin2LimitCounterexampleDiagram ≅
      limit (boolToFin2Functor ⋙ fin2LimitCounterexampleDiagram)) := by
  refine ⟨fun e ↦ ?_⟩
  let F := boolToFin2Functor ⋙ fin2LimitCounterexampleDiagram
  let cTrue : Cone F :=
    { pt := PUnit
      π := Discrete.natTrans fun
        | ⟨false⟩ => TypeCat.ofHom fun _ ↦ PUnit.unit
        | ⟨true⟩ => TypeCat.ofHom fun _ ↦ true }
  let cFalse : Cone F :=
    { pt := PUnit
      π := Discrete.natTrans fun
        | ⟨false⟩ => TypeCat.ofHom fun _ ↦ PUnit.unit
        | ⟨true⟩ => TypeCat.ofHom fun _ ↦ false }
  let g₁ : PUnit ⟶ limit fin2LimitCounterexampleDiagram := limit.lift F cTrue ≫ e.inv
  let g₂ : PUnit ⟶ limit fin2LimitCounterexampleDiagram := limit.lift F cFalse ≫ e.inv
  have hg0 : g₁ ≫ limit.π fin2LimitCounterexampleDiagram 0 =
      g₂ ≫ limit.π fin2LimitCounterexampleDiagram 0 := by
    ext; exact Subsingleton.elim (α := PUnit) _ _
  have hg : g₁ = g₂ := limit.hom_ext fun
    | ⟨0, _⟩ => hg0
    | ⟨1, _⟩ => by
      change g₁ ≫ limit.π fin2LimitCounterexampleDiagram 1 =
        g₂ ≫ limit.π fin2LimitCounterexampleDiagram 1
      have hw := limit.w fin2LimitCounterexampleDiagram (homOfLE (Fin.zero_le (1 : Fin 2)))
      rw [← hw, ← assoc, ← assoc, hg0]
    | ⟨_ + 2, hj⟩ => by omega
  have hlift : limit.lift F cTrue = limit.lift F cFalse :=
    (Iso.cancel_iso_inv_right (limit.lift F cTrue) (limit.lift F cFalse) e).mp hg
  have hπ := ConcreteCategory.congr_hom (congrArg (· ≫ limit.π F ⟨true⟩) hlift) PUnit.unit
  rw [limit.lift_π, limit.lift_π] at hπ
  exact Bool.false_ne_true (by simpa [cTrue, cFalse] using hπ.symm)

/-- Object assignment `0 ↦ Bool`, `1 ↦ PUnit` on `Fin 2`. -/
def fin2ColimitObj : Fin 2 → Type
  | ⟨0, _⟩ => Bool
  | ⟨_ + 1, _⟩ => PUnit

/-- Morphism assignment for `fin2ColimitCounterexampleDiagram`. -/
def fin2ColimitMap : ∀ {i j : Fin 2}, (i ⟶ j) → (fin2ColimitObj i ⟶ fin2ColimitObj j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 Bool
  | ⟨0, _⟩, ⟨_ + 1, _⟩, _ => TypeCat.ofHom fun _ ↦ PUnit.unit
  | ⟨_ + 1, _⟩, ⟨0, _⟩, f => False.elim (Nat.not_succ_le_zero _ f.le)
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _ => 𝟙 PUnit

/-- Diagram `Fin 2 ⥤ Type` sending `0 ↦ Bool`, `1 ↦ PUnit`, and `0 ⟶ 1` to `fun _ ↦ PUnit.unit`. -/
def fin2ColimitCounterexampleDiagram : Fin 2 ⥤ Type where
  obj := fin2ColimitObj
  map := fin2ColimitMap
  map_id | ⟨0, _⟩ | ⟨_ + 1, _⟩ => rfl
  map_comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ | ⟨0, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _
    | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ => rfl
    | ⟨_ + 1, _⟩, ⟨0, _⟩, _, f, _ => False.elim (Nat.not_succ_le_zero _ f.le)
    | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩, _, g | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩, _, g =>
      False.elim (Nat.not_succ_le_zero _ g.le)

private def mkColimitCounterexampleCocone (fn : Bool → Bool) :
    Cocone (boolToFin2Functor ⋙ fin2ColimitCounterexampleDiagram) where
  pt := Bool
  ι := Discrete.natTrans fun
    | ⟨false⟩ => TypeCat.ofHom fn
    | ⟨true⟩ => TypeCat.ofHom fun _ ↦ false

private lemma ι_desc_mkColimitCounterexampleCocone (fn : Bool → Bool) :
    colimit.ι (boolToFin2Functor ⋙ fin2ColimitCounterexampleDiagram) ⟨false⟩ ≫
      (colimit.desc (boolToFin2Functor ⋙ fin2ColimitCounterexampleDiagram)
        (mkColimitCounterexampleCocone fn) :
        colimit (boolToFin2Functor ⋙ fin2ColimitCounterexampleDiagram) ⟶ Bool) =
      TypeCat.ofHom fn :=
  colimit.ι_desc (mkColimitCounterexampleCocone fn) ⟨false⟩

private lemma colimitCounterexample_hom_eq
    {k₁ k₂ : colimit fin2ColimitCounterexampleDiagram ⟶ Bool}
    (h : ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ k₁) PUnit.unit =
      ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ k₂) PUnit.unit) :
    k₁ = k₂ := by
  have h1 : colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ k₁ =
      colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ k₂ := by
    ext ⟨⟩; exact h
  refine colimit.hom_ext fun
    | ⟨0, _⟩ => by
      change colimit.ι fin2ColimitCounterexampleDiagram 0 ≫ k₁ =
        colimit.ι fin2ColimitCounterexampleDiagram 0 ≫ k₂
      rw [← colimit.w_assoc fin2ColimitCounterexampleDiagram (homOfLE (Fin.zero_le (1 : Fin 2))),
        ← colimit.w_assoc fin2ColimitCounterexampleDiagram (homOfLE (Fin.zero_le (1 : Fin 2))), h1]
    | ⟨1, _⟩ => h1
    | ⟨_ + 2, hj⟩ => by omega

/-- In `Type`, `boolToFin2Functor` has a post-right adjoint, yet `colimit R'` (`≅ PUnit`) and
`colimit (boolToFin2Functor ⋙ R')` (`≅ Bool ⊕ PUnit`) are not isomorphic. -/
theorem isEmpty_colimitIso_fin2ColimitCounterexample :
    IsEmpty (colimit fin2ColimitCounterexampleDiagram ≅
      colimit (boolToFin2Functor ⋙ fin2ColimitCounterexampleDiagram)) := by
  refine ⟨fun e ↦ ?_⟩
  let F := boolToFin2Functor ⋙ fin2ColimitCounterexampleDiagram
  let m₁ : colimit F ⟶ Bool := colimit.desc F (mkColimitCounterexampleCocone fun _ ↦ false)
  let m₂ : colimit F ⟶ Bool := colimit.desc F (mkColimitCounterexampleCocone fun x ↦ x)
  let m₃ : colimit F ⟶ Bool := colimit.desc F (mkColimitCounterexampleCocone fun _ ↦ true)
  have hm12 : m₁ ≠ m₂ := fun h ↦ Bool.false_ne_true <|
    ConcreteCategory.congr_hom ((ι_desc_mkColimitCounterexampleCocone _).symm.trans
      ((congrArg (colimit.ι F ⟨false⟩ ≫ ·) h).trans (ι_desc_mkColimitCounterexampleCocone _))) true
  have hm13 : m₁ ≠ m₃ := fun h ↦ Bool.false_ne_true <|
    ConcreteCategory.congr_hom ((ι_desc_mkColimitCounterexampleCocone _).symm.trans
      ((congrArg (colimit.ι F ⟨false⟩ ≫ ·) h).trans (ι_desc_mkColimitCounterexampleCocone _))) false
  have hm23 : m₂ ≠ m₃ := fun h ↦ Bool.false_ne_true <|
    ConcreteCategory.congr_hom ((ι_desc_mkColimitCounterexampleCocone _).symm.trans
      ((congrArg (colimit.ι F ⟨false⟩ ≫ ·) h).trans (ι_desc_mkColimitCounterexampleCocone _))) false
  let b₁ : Bool :=
    ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ e.hom ≫ m₁) PUnit.unit
  let b₂ : Bool :=
    ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ e.hom ≫ m₂) PUnit.unit
  let b₃ : Bool :=
    ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ e.hom ≫ m₃) PUnit.unit
  have cancel_e : ∀ {u v : colimit F ⟶ Bool},
      ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ e.hom ≫ u) PUnit.unit =
        ConcreteCategory.hom (colimit.ι fin2ColimitCounterexampleDiagram 1 ≫ e.hom ≫ v)
          PUnit.unit → u = v :=
    fun huv ↦ (Iso.cancel_iso_hom_left e _ _).mp (colimitCounterexample_hom_eq huv)
  rcases hb1 : b₁ <;> rcases hb2 : b₂ <;> rcases hb3 : b₃
  · exact hm12 (cancel_e (hb1.trans hb2.symm))
  · exact hm12 (cancel_e (hb1.trans hb2.symm))
  · exact hm13 (cancel_e (hb1.trans hb3.symm))
  · exact hm23 (cancel_e (hb2.trans hb3.symm))
  · exact hm23 (cancel_e (hb2.trans hb3.symm))
  · exact hm13 (cancel_e (hb1.trans hb3.symm))
  · exact hm12 (cancel_e (hb1.trans hb2.symm))
  · exact hm12 (cancel_e (hb1.trans hb2.symm))

end NonThinTypeCounterexamples

end Papers.arxiv_2301_09205
