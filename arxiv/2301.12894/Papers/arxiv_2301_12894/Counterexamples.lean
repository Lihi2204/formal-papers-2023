module

/- Source paper attribution (adapted work):
   Adapted from: Abha Tripathi, S. P. Tiwari, and Sutapa Mahato, "F-transforms determined by
   overlap and grouping maps over a complete lattice", arXiv:2301.12894,
   https://arxiv.org/abs/2301.12894. Copyright (c) 2022 Abha Tripathi, S. P. Tiwari, and
   Sutapa Mahato, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2301_12894.TransformationSystems

import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Unit-Interval Specializations, and Realizations for Transformation Systems

This companion module to `Papers.arxiv_2301_12894.TransformationSystems` completes Section 5 of
Tripathi, Tiwari, and Mahato, *F-transforms determined by overlap and grouping maps over a complete
lattice* (`arXiv:2301.12894`), covering:

- Hypothesis-sharpness counterexamples for Propositions 5.2, 5.6, and 5.7:
  - `fourElemNonNeutralEP` and `not_prop52_without_hasNeutralOne` (`Fin 4` `EP`-overlap map failing
    `HasNeutralOne`);
  - `avgProdMinOverlap` and `not_prop52_without_isEP` (`[0, 1]` overlap map with neutral `1`
    failing `IsEP`);
  - `sqProdUnitInterval` and `not_prop56_without_hasNeutralOne` (`[0, 1]` overlap map `(x * y)^2`
    refuting Proposition 5.6 without `HasNeutralOne`);
  - `finFourRevNegator` and `not_prop56_without_hasNeutralOne_of_isEP` (`Fin 4` De Morgan dual
    `EP`-connectives refuting Proposition 5.6 without `HasNeutralOne` even when both `θ.IsEP` and
    `η.IsEP` hold);
  - `not_prop57_without_inducedNegator_involutive` (`Fin 3` De Morgan dual `EP` connectives with
    neutral elements refuting Proposition 5.7 when `η.inducedNegator` is not involutive).
- Unit-interval specializations of upper and lower transformation systems to Gödel connectives,
  Gödel residual implicator, and continuous triangular norms, conorms, and t-norm residual
  implicators (Remark 5.1).
- Concrete partition realizations on `EightElemLattice`, `[0, 1]`, and `Bool`, together with joint
  intended-domain non-vacuity witnesses (`unitInterval_props_52_54_56_nonvacuity` and
  `bool_props_53_55_57_58_59_nonvacuity`).

## Main declarations

- `fourElemNonNeutralEP`, `not_prop52_without_hasNeutralOne`
- `avgProdMinOverlap`, `not_prop52_without_isEP`
- `sqProdUnitInterval`, `not_prop56_without_hasNeutralOne`
- `finFourRevNegator`, `not_prop56_without_hasNeutralOne_of_isEP`
- `finThreeMinOverlap`, `finThreeMaxGrouping`, `finThreeRevNegator`,
  `not_prop57_without_inducedNegator_involutive`
- `unitInterval_upperTransformSystem_godel`, `unitInterval_lowerTransformSystem_godel`,
  `unitInterval_lowerTransformSystem_godel_resid`, `unitInterval_upperTransformSystem_tnorm`,
  `unitInterval_lowerTransformSystem_snorm`, `unitInterval_lowerTransformSystem_tnorm_resid`
- `EightElemLattice.ex31UpperTransformSystem`, `EightElemLattice.ex31LowerTransformSystem`,
  `unitIntervalCubePartition`, `unitInterval_props_52_54_56_nonvacuity`,
  `boolOverlap`, `boolGrouping`, `boolCubePartition`, `bool_props_53_55_57_58_59_nonvacuity`

## Source correspondence

From `main.tex` (Section 5):

- Example 5.1: concrete realizations `EightElemLattice.ex31UpperTransformSystem`,
  `EightElemLattice.ex31LowerTransformSystem`, `unitIntervalCubePartition`, `boolCubePartition`.
- Remark 5.1: `unitInterval_upperTransformSystem_godel`,
  `unitInterval_lowerTransformSystem_godel`, `unitInterval_lowerTransformSystem_godel_resid`,
  `unitInterval_upperTransformSystem_tnorm`, `unitInterval_lowerTransformSystem_snorm`,
  `unitInterval_lowerTransformSystem_tnorm_resid`.
- Proposition 5.2: `not_prop52_without_hasNeutralOne`, `not_prop52_without_isEP`,
  `unitInterval_props_52_54_56_nonvacuity`.
- Proposition 5.6: `not_prop56_without_hasNeutralOne`,
  `not_prop56_without_hasNeutralOne_of_isEP`, `unitInterval_props_52_54_56_nonvacuity`.
- Proposition 5.7: `not_prop57_without_inducedNegator_involutive`,
  `bool_props_53_55_57_58_59_nonvacuity`.
- Propositions 5.3, 5.4, 5.5, 5.8, 5.9: joint non-vacuity witnesses
  `unitInterval_props_52_54_56_nonvacuity` and `bool_props_53_55_57_58_59_nonvacuity`.

## Formalization Notes

- Proposition 5.2 (`\label{p51}`, line 811): `not_prop52_without_hasNeutralOne` shows `(i) → (ii)`
  fails without `θ.HasNeutralOne`, and `not_prop52_without_isEP` shows `(ii) → (i)` fails without
  `θ.IsEP`.
- Proposition 5.6 (`\label{p55}`, line 903): `not_prop56_without_hasNeutralOne` shows the converse
  direction fails on `[0, 1]` without `θ.HasNeutralOne`, and
  `not_prop56_without_hasNeutralOne_of_isEP` shows it still fails on `Fin 4` even when both
  `θ.IsEP` and `η.IsEP` hold.
- Proposition 5.7 (`\label{p46}`, line 911): `not_prop57_without_inducedNegator_involutive` shows
  the converse direction fails on `Fin 3` when `η.inducedNegator` is not involutive, even when
  `IsDualOverlapGrouping`, `IsEP`, `HasNeutralOne`, and `HasNeutralZero` all hold.
-/

@[expose] public section

namespace Papers.arxiv_2301_12894

open FuzzySet

section FiniteLinearOrderHelpers

private lemma sSup_mem_of_finite_nonempty {α : Type*} [CompleteLinearOrder α] [Finite α]
    {S : Set α} (hS : S.Nonempty) : sSup S ∈ S := by
  classical
  refine Set.Finite.induction_on S (Set.toFinite S)
    (motive := fun T _ ↦ T.Nonempty → sSup T ∈ T)
    (fun h ↦ False.elim (Set.not_nonempty_empty h)) ?_ hS
  intro a T _ _ ih _
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · rw [sSup_insert]
    rcases max_choice a (sSup T) with hmax | hmax
    · rw [show a ⊔ sSup T = a from hmax]
      exact Set.mem_insert a T
    · rw [show a ⊔ sSup T = sSup T from hmax]
      exact Set.mem_insert_of_mem a (ih hT)

private lemma sInf_mem_of_finite_nonempty {α : Type*} [CompleteLinearOrder α] [Finite α]
    {S : Set α} (hS : S.Nonempty) : sInf S ∈ S := by
  classical
  refine Set.Finite.induction_on S (Set.toFinite S)
    (motive := fun T _ ↦ T.Nonempty → sInf T ∈ T)
    (fun h ↦ False.elim (Set.not_nonempty_empty h)) ?_ hS
  intro a T _ _ ih _
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · rw [sInf_insert]
    rcases min_choice a (sInf T) with hmin | hmin
    · rw [show a ⊓ sInf T = a from hmin]
      exact Set.mem_insert a T
    · rw [show a ⊓ sInf T = sInf T from hmin]
      exact Set.mem_insert_of_mem a (ih hT)

private lemma monotone_map_sSup_of_finite {α : Type*} [CompleteLinearOrder α] [Finite α]
    {g : α → α} (hg : Monotone g) (hbot : g ⊥ = ⊥) (S : Set α) :
    g (sSup S) = sSup (g '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hbot]
  · refine le_antisymm ?_ (sSup_le ?_)
    · exact le_sSup ⟨sSup S, sSup_mem_of_finite_nonempty hS, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hg (le_sSup hx)

private lemma monotone_map_sInf_of_finite_nonempty {α : Type*} [CompleteLinearOrder α] [Finite α]
    {g : α → α} (hg : Monotone g) {S : Set α} (hS : S.Nonempty) :
    g (sInf S) = sInf (g '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hg (sInf_le hx)
  · exact sInf_le ⟨sInf S, sInf_mem_of_finite_nonempty hS, rfl⟩

private lemma monotone_map_sInf_of_finite {α : Type*} [CompleteLinearOrder α] [Finite α]
    {g : α → α} (hg : Monotone g) (htop : g ⊤ = ⊤) (S : Set α) :
    g (sInf S) = sInf (g '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [htop]
  · exact monotone_map_sInf_of_finite_nonempty hg hS

end FiniteLinearOrderHelpers

section SharpnessCounterexamples

open unitInterval

/-- Underlying binary operation on `Fin 4` (`0 < 1 < 2 < 3`) for `fourElemNonNeutralEP`:
`3` at `(3, 3)`, `0` when either argument is `0`, and `1` otherwise. -/
def fourElemNonNeutralFn (u v : Fin 4) : Fin 4 :=
  if u = 0 ∨ v = 0 then 0 else if u = 3 ∧ v = 3 then 3 else 1

private lemma comm_fourElemNonNeutralFn (u v : Fin 4) :
    fourElemNonNeutralFn u v = fourElemNonNeutralFn v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma mono_right_fourElemNonNeutralFn (u : Fin 4) :
    Monotone (fourElemNonNeutralFn u) := by
  intro v w hvw
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    first | exact absurd hvw (by decide) | decide

/-- Four-element chain `EP`-overlap map on `Fin 4` failing `HasNeutralOne`
(`fourElemNonNeutralEP 3 2 = 1 ≠ 2`). -/
noncomputable def fourElemNonNeutralEP : OverlapMap (Fin 4) where
  toFun := fourElemNonNeutralFn
  comm' u v := by exact comm_fourElemNonNeutralFn u v
  eq_bot_iff' u v := by
    change fourElemNonNeutralFn u v = 0 ↔ u = 0 ∨ v = 0
    fin_cases u <;> fin_cases v <;> decide
  eq_top_iff' u v := by
    change fourElemNonNeutralFn u v = 3 ↔ u = 3 ∧ v = 3
    fin_cases u <;> fin_cases v <;> decide
  mono_right' u _ _ hvw := by exact mono_right_fourElemNonNeutralFn u hvw
  map_sSup_right' u S := by
    exact monotone_map_sSup_of_finite (mono_right_fourElemNonNeutralFn u)
      (by fin_cases u <;> rfl) S
  map_sInf_left' S hS v := by
    have himg : ((fun u ↦ fourElemNonNeutralFn u v) '' S) = (fourElemNonNeutralFn v '' S) := by
      ext y; simp only [Set.mem_image]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
        rw [comm_fourElemNonNeutralFn u v]
    rw [comm_fourElemNonNeutralFn (sInf S) v, himg]
    exact monotone_map_sInf_of_finite_nonempty (mono_right_fourElemNonNeutralFn v) hS

@[simp, grind =]
lemma fourElemNonNeutralEP_apply (u v : Fin 4) :
    fourElemNonNeutralEP u v = fourElemNonNeutralFn u v := rfl

/-- `fourElemNonNeutralEP` satisfies the exchange principle `IsEP`. -/
theorem isEP_fourElemNonNeutralEP : fourElemNonNeutralEP.IsEP := by
  intro u v w
  fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl

/-- `fourElemNonNeutralEP` does not have `⊤ = 3` as a neutral element. -/
theorem not_hasNeutralOne_fourElemNonNeutralEP : ¬ fourElemNonNeutralEP.HasNeutralOne := by
  intro h
  have h2 : fourElemNonNeutralEP 3 2 = 2 := h 2
  exact absurd h2 (by decide)

/-- Sharpness of `θ.HasNeutralOne` in `isUpperTransformSystem_overlap_iff_exists_partition`:
`fourElemNonNeutralEP` is an `EP`-overlap map on `Fin 4` (violating `HasNeutralOne`) for which the
identity upper transformation system on `Unit` cannot be represented as
`directUpperOverlapMap P fourElemNonNeutralEP` for any $L$-fuzzy partition `P`. -/
theorem not_prop52_without_hasNeutralOne :
    fourElemNonNeutralEP.IsEP ∧
    ¬ fourElemNonNeutralEP.HasNeutralOne ∧
    IsUpperTransformSystem fourElemNonNeutralEP _root_.id
      (UpperTransformSystem.id Unit fourElemNonNeutralEP) ∧
    ¬ ∃ P : LFuzzyPartition (Fin 4) Unit Unit,
        (∀ x y, _root_.id x = y ↔ x ∈ (P y).core) ∧
        ⇑(UpperTransformSystem.id Unit fourElemNonNeutralEP) =
          directUpperOverlapMap P fourElemNonNeutralEP := by
  refine ⟨isEP_fourElemNonNeutralEP, not_hasNeutralOne_fourElemNonNeutralEP,
    (UpperTransformSystem.id Unit fourElemNonNeutralEP).isUpperTransformSystem, ?_⟩
  rintro ⟨P, -, hU⟩
  obtain ⟨⟨⟩, hcore⟩ := P.normal ()
  have hp : P () () = 3 := LFuzzySet.mem_core_iff.mp hcore
  have heval := congrArg (fun g : LFuzzySet (Fin 4) Unit ↦ g ())
    (congrFun hU (LFuzzySet.const 2))
  simp only [UpperTransformSystem.id_apply, LFuzzySet.const_apply, directUpperOverlapMap_apply,
    directUpperOverlapComp_def, ciSup_unique, hp, fourElemNonNeutralEP_apply] at heval
  exact absurd heval (by decide)

/-- Underlying binary operation `(x * y + min x y) / 2` on `[0, 1]` for `avgProdMinOverlap`. -/
noncomputable def avgProdMinFn (x y : I) : I :=
  ⟨((x : ℝ) * (y : ℝ) + min (x : ℝ) (y : ℝ)) / 2,
    by
      have hmin : 0 ≤ min (x : ℝ) (y : ℝ) := le_min (nonneg x) (nonneg y)
      have hmul : 0 ≤ (x : ℝ) * (y : ℝ) := mul_nonneg (nonneg x) (nonneg y)
      linarith,
    by
      have hmin : min (x : ℝ) (y : ℝ) ≤ 1 := (min_le_left _ _).trans (le_one x)
      have hmul : (x : ℝ) * (y : ℝ) ≤ 1 := by nlinarith [nonneg x, le_one x, nonneg y, le_one y]
      linarith⟩

/-- Overlap map `avgProdMinOverlap x y = (x * y + min x y) / 2` on `[0, 1]`, which has `1` as
neutral element yet fails `IsEP`. -/
noncomputable def avgProdMinOverlap : OverlapMap I where
  toFun := avgProdMinFn
  comm' x y := Subtype.ext <| by
    change ((x : ℝ) * (y : ℝ) + min (x : ℝ) (y : ℝ)) / 2 =
      ((y : ℝ) * (x : ℝ) + min (y : ℝ) (x : ℝ)) / 2
    rw [mul_comm, min_comm]
  eq_bot_iff' x y := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hr : ((x : ℝ) * (y : ℝ) + min (x : ℝ) (y : ℝ)) / 2 = 0 := congrArg Subtype.val h
      have hmin : 0 ≤ min (x : ℝ) (y : ℝ) := le_min (nonneg x) (nonneg y)
      have hmul : 0 ≤ (x : ℝ) * (y : ℝ) := mul_nonneg (nonneg x) (nonneg y)
      have hxy0 : (x : ℝ) * (y : ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp hxy0 with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hy)
    · rcases h with rfl | rfl
      · apply Subtype.ext
        change ((0 : ℝ) * (y : ℝ) + min (0 : ℝ) (y : ℝ)) / 2 = 0
        rw [min_eq_left (nonneg y)]; ring
      · apply Subtype.ext
        change ((x : ℝ) * 0 + min (x : ℝ) 0) / 2 = 0
        rw [min_eq_right (nonneg x)]; ring
  eq_top_iff' x y := by
    refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
    · have hr : ((x : ℝ) * (y : ℝ) + min (x : ℝ) (y : ℝ)) / 2 = 1 := congrArg Subtype.val h
      have hmul : (x : ℝ) * (y : ℝ) ≤ 1 := by nlinarith [nonneg x, le_one x, nonneg y, le_one y]
      have hle_x : min (x : ℝ) (y : ℝ) ≤ (x : ℝ) := min_le_left _ _
      have hle_y : min (x : ℝ) (y : ℝ) ≤ (y : ℝ) := min_le_right _ _
      have hx1 : (x : ℝ) = 1 := le_antisymm (le_one x) (by linarith)
      have hy1 : (y : ℝ) = 1 := le_antisymm (le_one y) (by linarith)
      exact ⟨Subtype.ext hx1, Subtype.ext hy1⟩
    · subst hx; subst hy
      apply Subtype.ext
      change ((1 : ℝ) * 1 + min (1 : ℝ) 1) / 2 = 1
      norm_num
  mono_right' u v w hvw := by
    change ((u : ℝ) * (v : ℝ) + min (u : ℝ) (v : ℝ)) / 2 ≤
      ((u : ℝ) * (w : ℝ) + min (u : ℝ) (w : ℝ)) / 2
    have h1 : (u : ℝ) * (v : ℝ) ≤ (u : ℝ) * (w : ℝ) :=
      mul_le_mul_of_nonneg_left hvw (nonneg u)
    have h2 : min (u : ℝ) (v : ℝ) ≤ min (u : ℝ) (w : ℝ) := min_le_min_left (u : ℝ) hvw
    linarith
  map_sSup_right' u S := by
    have hmono : ∀ a : I, Monotone (avgProdMinFn a) := fun a b c hbc ↦ by
      change ((a : ℝ) * (b : ℝ) + min (a : ℝ) (b : ℝ)) / 2 ≤
        ((a : ℝ) * (c : ℝ) + min (a : ℝ) (c : ℝ)) / 2
      have h1 : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_left hbc (nonneg a)
      have h2 : min (a : ℝ) (b : ℝ) ≤ min (a : ℝ) (c : ℝ) := min_le_min_left (a : ℝ) hbc
      linarith
    have hcont : Continuous (fun p : I × I ↦ avgProdMinFn p.1 p.2) :=
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).min
            (continuous_subtype_val.comp continuous_snd)) |>.div_const 2) _
    by_cases hS : S.Nonempty
    · exact (isLeftContinuousSecond_of_continuous hcont).map_sSup hmono u hS
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, sSup_empty]
      apply Subtype.ext
      change ((u : ℝ) * 0 + min (u : ℝ) 0) / 2 = 0
      rw [min_eq_right (nonneg u)]; ring
  map_sInf_left' S hS v := by
    have hcomm : ∀ x y : I, avgProdMinFn x y = avgProdMinFn y x := fun x y ↦ Subtype.ext <| by
      change ((x : ℝ) * (y : ℝ) + min (x : ℝ) (y : ℝ)) / 2 =
        ((y : ℝ) * (x : ℝ) + min (y : ℝ) (x : ℝ)) / 2
      rw [mul_comm, min_comm]
    have hmono : ∀ a : I, Monotone (avgProdMinFn a) := fun a b c hbc ↦ by
      change ((a : ℝ) * (b : ℝ) + min (a : ℝ) (b : ℝ)) / 2 ≤
        ((a : ℝ) * (c : ℝ) + min (a : ℝ) (c : ℝ)) / 2
      have h1 : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_left hbc (nonneg a)
      have h2 : min (a : ℝ) (b : ℝ) ≤ min (a : ℝ) (c : ℝ) := min_le_min_left (a : ℝ) hbc
      linarith
    have hcont : Continuous (fun p : I × I ↦ avgProdMinFn p.1 p.2) :=
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).min
            (continuous_subtype_val.comp continuous_snd)) |>.div_const 2) _
    rw [hcomm (sInf S) v]
    have himg : ((fun u ↦ avgProdMinFn u v) '' S) = (avgProdMinFn v '' S) := by
      ext y; simp only [Set.mem_image]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [hcomm u v]
    rw [himg]
    exact (isRightContinuousSecond_of_continuous hcont).map_sInf hmono v hS

@[simp, grind =]
lemma coe_avgProdMinOverlap (x y : I) :
    (avgProdMinOverlap x y : ℝ) = ((x : ℝ) * (y : ℝ) + min (x : ℝ) (y : ℝ)) / 2 := rfl

/-- `avgProdMinOverlap` has `1` (`⊤`) as neutral element. -/
theorem hasNeutralOne_avgProdMinOverlap : avgProdMinOverlap.HasNeutralOne := fun y ↦ by
  apply Subtype.ext
  rw [coe_avgProdMinOverlap]
  have hy : min (1 : ℝ) (y : ℝ) = (y : ℝ) := min_eq_right (le_one y)
  change ((1 : ℝ) * (y : ℝ) + min (1 : ℝ) (y : ℝ)) / 2 = (y : ℝ)
  linarith

/-- `avgProdMinOverlap` fails the exchange principle `IsEP` at `(1/4, 1/2, 1/2)`. -/
theorem not_isEP_avgProdMinOverlap : ¬ avgProdMinOverlap.IsEP := by
  intro hep
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have h := congrArg Subtype.val (hep q halfUnitInterval halfUnitInterval)
  simp only [coe_avgProdMinOverlap, coe_halfUnitInterval] at h
  change ((1 / 4 : ℝ) * (((1 / 2 : ℝ) * (1 / 2) + min (1 / 2) (1 / 2)) / 2) +
      min (1 / 4) (((1 / 2 : ℝ) * (1 / 2) + min (1 / 2) (1 / 2)) / 2)) / 2 =
    ((1 / 2 : ℝ) * (((1 / 4 : ℝ) * (1 / 2) + min (1 / 4) (1 / 2)) / 2) +
      min (1 / 2) (((1 / 4 : ℝ) * (1 / 2) + min (1 / 4) (1 / 2)) / 2)) / 2 at h
  norm_num at h

private lemma coe_sup_unitInterval (x y : I) : ((x ⊔ y : I) : ℝ) = max (x : ℝ) (y : ℝ) := by
  rcases le_total x y with h | h
  · have hr : (x : ℝ) ≤ (y : ℝ) := h
    rw [sup_of_le_right h, max_eq_right hr]
  · have hr : (y : ℝ) ≤ (x : ℝ) := h
    rw [sup_of_le_left h, max_eq_left hr]

/-- Sharpness of `θ.IsEP` in `isUpperTransformSystem_overlap_iff_exists_partition`:
`avgProdMinOverlap` on `[0, 1]` satisfies `HasNeutralOne` (while failing `IsEP`), and the 2-part
non-crisp partition `P` of `Bool` with `P false = (1, 1/2)` and `P true = (0, 1)` satisfies core
indexing with `u = id`, yet `directUpperOverlapMap P avgProdMinOverlap` fails the constant-action
equivariance axiom of `IsUpperTransformSystem` at `a = 1/4` and `f = (0, 1/2)`. -/
theorem not_prop52_without_isEP :
    avgProdMinOverlap.HasNeutralOne ∧
    ¬ avgProdMinOverlap.IsEP ∧
    ∃ (P : LFuzzyPartition I Bool Bool),
      (∀ x y : Bool, _root_.id x = y ↔ x ∈ (P y).core) ∧
      ¬ IsUpperTransformSystem avgProdMinOverlap _root_.id
          (directUpperOverlapMap P avgProdMinOverlap) := by
  refine ⟨hasNeutralOne_avgProdMinOverlap, not_isEP_avgProdMinOverlap, ?_⟩
  let P : LFuzzyPartition I Bool Bool :=
    { part b := ⟨fun x ↦ match b, x with
        | false, false => 1
        | false, true => halfUnitInterval
        | true, false => 0
        | true, true => 1⟩
      normal' b := by cases b <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]
      pairwise_disjoint' b₁ b₂ hne := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        cases b₁ <;> cases b₂ <;> cases x
        · exact hne rfl
        · exact hne rfl
        · exact zero_ne_one (LFuzzySet.mem_core_iff.mp hx₂)
        · exact halfUnitInterval_ne_one (LFuzzySet.mem_core_iff.mp hx₁)
        · exact zero_ne_one (LFuzzySet.mem_core_iff.mp hx₁)
        · exact halfUnitInterval_ne_one (LFuzzySet.mem_core_iff.mp hx₂)
        · exact hne rfl
        · exact hne rfl
      iUnion_core' := Set.eq_univ_of_forall fun x ↦ by
        cases x
        · exact Set.mem_iUnion.mpr ⟨false, rfl⟩
        · exact Set.mem_iUnion.mpr ⟨true, rfl⟩ }
  refine ⟨P, fun x y ↦ ?_, fun hU ↦ ?_⟩
  · cases x <;> cases y
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨Bool.noConfusion, fun h ↦ False.elim (zero_ne_one (LFuzzySet.mem_core_iff.mp h))⟩
    · exact ⟨Bool.noConfusion,
        fun h ↦ False.elim (halfUnitInterval_ne_one (LFuzzySet.mem_core_iff.mp h))⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · let a : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let f : LFuzzySet I Bool := ⟨fun x ↦ if x then halfUnitInterval else 0⟩
    have heq := congrArg (fun g : LFuzzySet I Bool ↦ (g false : ℝ)) (hU.2.2.2.1 a f)
    have iSup_bool (g : Bool → I) : (⨆ x : Bool, g x) = g false ⊔ g true :=
      le_antisymm (iSup_le fun x ↦ by cases x <;> [exact le_sup_left; exact le_sup_right])
        (sup_le (le_iSup g false) (le_iSup g true))
    have hlhs : ((directUpperOverlapMap P avgProdMinOverlap
        ((LFuzzySet.const a).map₂ avgProdMinOverlap f)) false : ℝ) = 9 / 64 := by
      rw [directUpperOverlapMap_apply, directUpperOverlapComp_def, iSup_bool, coe_sup_unitInterval]
      simp only [coe_avgProdMinOverlap, LFuzzySet.map₂_apply, LFuzzySet.const_apply]
      change max (((1 : ℝ) * (((1 / 4 : ℝ) * 0 + min (1 / 4) 0) / 2) +
            min 1 (((1 / 4 : ℝ) * 0 + min (1 / 4) 0) / 2)) / 2)
          (((1 / 2 : ℝ) * (((1 / 4 : ℝ) * (1 / 2) + min (1 / 4) (1 / 2)) / 2) +
            min (1 / 2) (((1 / 4 : ℝ) * (1 / 2) + min (1 / 4) (1 / 2)) / 2)) / 2) = 9 / 64
      norm_num
    have hrhs : (((LFuzzySet.const a).map₂ avgProdMinOverlap
        (directUpperOverlapMap P avgProdMinOverlap f)) false : ℝ) = 11 / 64 := by
      rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, directUpperOverlapMap_apply,
        directUpperOverlapComp_def, iSup_bool, coe_avgProdMinOverlap, coe_sup_unitInterval]
      simp only [coe_avgProdMinOverlap]
      change ((1 / 4 : ℝ) *
          max (((1 : ℝ) * 0 + min 1 0) / 2) (((1 / 2 : ℝ) * (1 / 2) + min (1 / 2) (1 / 2)) / 2) +
        min (1 / 4)
          (max (((1 : ℝ) * 0 + min 1 0) / 2)
            (((1 / 2 : ℝ) * (1 / 2) + min (1 / 2) (1 / 2)) / 2))) / 2 = 11 / 64
      norm_num
    rw [hlhs, hrhs] at heq
    norm_num at heq

/-- Underlying binary operation `(x * y)^2` on `[0, 1]` for `sqProdUnitInterval`. -/
noncomputable def sqProdFn (x y : I) : I :=
  ⟨((x : ℝ) * (y : ℝ)) ^ 2, sq_nonneg _, by
    have hxy : (x : ℝ) * (y : ℝ) ≤ 1 := by nlinarith [nonneg x, le_one x, nonneg y, le_one y]
    have h0 : 0 ≤ (x : ℝ) * (y : ℝ) := mul_nonneg (nonneg x) (nonneg y)
    nlinarith⟩

/-- Squared-product overlap map `sqProdUnitInterval x y = (x * y)^2` on `[0, 1]`, which fails
`HasNeutralOne` (and `IsEP`). -/
noncomputable def sqProdUnitInterval : OverlapMap I where
  toFun := sqProdFn
  comm' x y := Subtype.ext <| by
    change ((x : ℝ) * (y : ℝ)) ^ 2 = ((y : ℝ) * (x : ℝ)) ^ 2
    ring
  eq_bot_iff' x y := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hr : ((x : ℝ) * (y : ℝ)) ^ 2 = 0 := congrArg Subtype.val h
      rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hr) with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hy)
    · rcases h with rfl | rfl
      · apply Subtype.ext; change ((0 : ℝ) * (y : ℝ)) ^ 2 = 0; ring
      · apply Subtype.ext; change ((x : ℝ) * 0) ^ 2 = 0; ring
  eq_top_iff' x y := by
    refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
    · have hr : ((x : ℝ) * (y : ℝ)) ^ 2 = 1 := congrArg Subtype.val h
      have h0 : 0 ≤ (x : ℝ) * (y : ℝ) := mul_nonneg (nonneg x) (nonneg y)
      have hfac : ((x : ℝ) * (y : ℝ) - 1) * ((x : ℝ) * (y : ℝ) + 1) = 0 := by linarith
      have hxy1 : (x : ℝ) * (y : ℝ) = 1 := by
        rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
      have hx1 : (x : ℝ) = ((⊤ : I) : ℝ) := by
        change (x : ℝ) = 1; nlinarith [nonneg x, le_one x, nonneg y, le_one y]
      have hy1 : (y : ℝ) = ((⊤ : I) : ℝ) := by
        change (y : ℝ) = 1; nlinarith [nonneg x, le_one x, nonneg y, le_one y]
      exact ⟨Subtype.ext hx1, Subtype.ext hy1⟩
    · subst hx; subst hy
      apply Subtype.ext; change ((1 : ℝ) * 1) ^ 2 = 1; norm_num
  mono_right' u v w hvw := by
    change ((u : ℝ) * (v : ℝ)) ^ 2 ≤ ((u : ℝ) * (w : ℝ)) ^ 2
    have huv : (u : ℝ) * (v : ℝ) ≤ (u : ℝ) * (w : ℝ) :=
      mul_le_mul_of_nonneg_left hvw (nonneg u)
    have h0 : 0 ≤ (u : ℝ) * (v : ℝ) := mul_nonneg (nonneg u) (nonneg v)
    nlinarith
  map_sSup_right' u S := by
    have hmono : ∀ a : I, Monotone (sqProdFn a) := fun a b c hbc ↦ by
      change ((a : ℝ) * (b : ℝ)) ^ 2 ≤ ((a : ℝ) * (c : ℝ)) ^ 2
      have hab : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_left hbc (nonneg a)
      nlinarith [mul_nonneg (nonneg a) (nonneg b)]
    have hcont : Continuous (fun p : I × I ↦ sqProdFn p.1 p.2) :=
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).pow 2) _
    by_cases hS : S.Nonempty
    · exact (isLeftContinuousSecond_of_continuous hcont).map_sSup hmono u hS
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, sSup_empty]
      apply Subtype.ext; change ((u : ℝ) * 0) ^ 2 = 0; ring
  map_sInf_left' S hS v := by
    have hcomm : ∀ x y : I, sqProdFn x y = sqProdFn y x := fun x y ↦ Subtype.ext <| by
      change ((x : ℝ) * (y : ℝ)) ^ 2 = ((y : ℝ) * (x : ℝ)) ^ 2; ring
    have hmono : ∀ a : I, Monotone (sqProdFn a) := fun a b c hbc ↦ by
      change ((a : ℝ) * (b : ℝ)) ^ 2 ≤ ((a : ℝ) * (c : ℝ)) ^ 2
      have hab : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) * (c : ℝ) :=
        mul_le_mul_of_nonneg_left hbc (nonneg a)
      nlinarith [mul_nonneg (nonneg a) (nonneg b)]
    have hcont : Continuous (fun p : I × I ↦ sqProdFn p.1 p.2) :=
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).pow 2) _
    rw [hcomm (sInf S) v]
    have himg : ((fun u ↦ sqProdFn u v) '' S) = (sqProdFn v '' S) := by
      ext y; simp only [Set.mem_image]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [hcomm u v]
    rw [himg]
    exact (isRightContinuousSecond_of_continuous hcont).map_sInf hmono v hS

@[simp, grind =]
lemma coe_sqProdUnitInterval (x y : I) :
    (sqProdUnitInterval x y : ℝ) = ((x : ℝ) * (y : ℝ)) ^ 2 := rfl

/-- `sqProdUnitInterval` fails `HasNeutralOne` since `sqProdUnitInterval 1 (1/2) = 1/4 ≠ 1/2`. -/
theorem not_hasNeutralOne_sqProdUnitInterval : ¬ sqProdUnitInterval.HasNeutralOne := by
  intro h
  have hr := congrArg Subtype.val (h halfUnitInterval)
  rw [coe_sqProdUnitInterval, coe_halfUnitInterval] at hr
  change ((1 : ℝ) * (1 / 2)) ^ 2 = 1 / 2 at hr
  norm_num at hr

/-- Sharpness of `θ.HasNeutralOne` in `exists_common_partition_overlap_grouping_iff`: on `[0, 1]`
with `θ = sqProdUnitInterval`, `N = FuzzyNegation.standard.toLatticeNegator`, and
`η = θ.dualGrouping N`, the identity upper and lower transformation systems on `Unit` satisfy the
De Morgan duality equations yet admit no common $L$-fuzzy partition `P` representing them. -/
theorem not_prop56_without_hasNeutralOne :
    let N := FuzzyNegation.standard.toLatticeNegator
    let hN := isInvolutive_standard_toLatticeNegator
    let θ := sqProdUnitInterval
    let η := θ.dualGrouping N hN
    let U := UpperTransformSystem.id Unit θ
    let H := LowerTransformSystem.id Unit η N
    IsDualOverlapGrouping θ η N ∧
    ¬ θ.HasNeutralOne ∧
    (∀ f : LFuzzySet I Unit,
      U f = LFuzzySet.compNeg N (H (LFuzzySet.compNeg N f)) ∧
      H f = LFuzzySet.compNeg N (U (LFuzzySet.compNeg N f))) ∧
    ¬ ∃ P : LFuzzyPartition I Unit Unit,
        ⇑U = directUpperOverlapMap P θ ∧ ⇑H = directLowerGroupingMap P η N := by
  intro N hN θ η U H
  refine ⟨θ.isDualOverlapGrouping_dualGrouping N hN, not_hasNeutralOne_sqProdUnitInterval,
    fun f ↦ ⟨(LFuzzySet.compNeg_compNeg hN f).symm, (LFuzzySet.compNeg_compNeg hN f).symm⟩, ?_⟩
  rintro ⟨P, hUP, -⟩
  obtain ⟨⟨⟩, hcore⟩ := P.normal ()
  have hp : P () () = 1 := LFuzzySet.mem_core_iff.mp hcore
  have heval := congrArg (fun g : LFuzzySet I Unit ↦ (g () : ℝ))
    (congrFun hUP (LFuzzySet.const halfUnitInterval))
  dsimp only [U, θ] at heval
  rw [UpperTransformSystem.id_apply, LFuzzySet.const_apply, directUpperOverlapMap_apply,
    directUpperOverlapComp_def, ciSup_unique, hp, LFuzzySet.const_apply, coe_sqProdUnitInterval,
    coe_halfUnitInterval] at heval
  change (1 / 2 : ℝ) = ((1 : ℝ) * (1 / 2)) ^ 2 at heval
  norm_num at heval

/-- Involutive order-reversing negator `0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0` on `Fin 4`. -/
def finFourRevNegator : LatticeNegator (Fin 4) where
  toFun x := match x with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  antitone' a b hab := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  map_bot' := rfl
  map_top' := rfl

@[simp, grind =]
lemma finFourRevNegator_apply (x : Fin 4) :
    finFourRevNegator x = match x with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 := rfl

/-- `finFourRevNegator` is involutive. -/
theorem isInvolutive_finFourRevNegator : finFourRevNegator.IsInvolutive := by
  intro x; fin_cases x <;> rfl

/-- Companion sharpness counterexample for `exists_common_partition_overlap_grouping_iff`
(Proposition 5.6): on `Fin 4` (`0 < 1 < 2 < 3`) with `θ = fourElemNonNeutralEP`,
`N = finFourRevNegator`, and `η = θ.dualGrouping N hN`, the converse of Proposition 5.6 still fails
without `θ.HasNeutralOne` even when both `θ.IsEP` and `η.IsEP` hold alongside `N.IsInvolutive`,
`IsDualOverlapGrouping θ η N`, and De Morgan duality of `UpperTransformSystem.id Unit θ` and
`LowerTransformSystem.id Unit η N`. -/
theorem not_prop56_without_hasNeutralOne_of_isEP :
    let N := finFourRevNegator
    let hN := isInvolutive_finFourRevNegator
    let θ := fourElemNonNeutralEP
    let η := θ.dualGrouping N hN
    let U := UpperTransformSystem.id Unit θ
    let H := LowerTransformSystem.id Unit η N
    N.IsInvolutive ∧
    IsDualOverlapGrouping θ η N ∧
    θ.IsEP ∧
    η.IsEP ∧
    ¬ θ.HasNeutralOne ∧
    (∀ f : LFuzzySet (Fin 4) Unit,
      U f = LFuzzySet.compNeg N (H (LFuzzySet.compNeg N f)) ∧
      H f = LFuzzySet.compNeg N (U (LFuzzySet.compNeg N f))) ∧
    ¬ ∃ P : LFuzzyPartition (Fin 4) Unit Unit,
        ⇑U = directUpperOverlapMap P θ ∧ ⇑H = directLowerGroupingMap P η N := by
  intro N hN θ η U H
  have hd : IsDualOverlapGrouping θ η N := θ.isDualOverlapGrouping_dualGrouping N hN
  have hepη : η.IsEP := (hd.isEP_iff hN).mp isEP_fourElemNonNeutralEP
  refine ⟨hN, hd, isEP_fourElemNonNeutralEP, hepη, not_hasNeutralOne_fourElemNonNeutralEP,
    fun f ↦ ⟨(LFuzzySet.compNeg_compNeg hN f).symm, (LFuzzySet.compNeg_compNeg hN f).symm⟩, ?_⟩
  rintro ⟨P, hUP, -⟩
  obtain ⟨⟨⟩, hcore⟩ := P.normal ()
  have hp : P () () = 3 := LFuzzySet.mem_core_iff.mp hcore
  have heval := congrArg (fun g : LFuzzySet (Fin 4) Unit ↦ g ())
    (congrFun hUP (LFuzzySet.const 2))
  dsimp only [U, θ] at heval
  simp only [UpperTransformSystem.id_apply, LFuzzySet.const_apply, directUpperOverlapMap_apply,
    directUpperOverlapComp_def, ciSup_unique, hp, fourElemNonNeutralEP_apply] at heval
  exact absurd heval (by decide)

private lemma prime_bot_finThree : ∀ u v : Fin 3, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥ := by
  intro u v h
  fin_cases u <;> fin_cases v <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

private lemma coprime_top_finThree : ∀ u v : Fin 3, u ⊔ v = ⊤ → u = ⊤ ∨ v = ⊤ := by
  intro u v h
  fin_cases u <;> fin_cases v <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

/-- Meet `min` as an `OverlapMap (Fin 3)` on the 3-element chain `0 < 1 < 2`. -/
noncomputable def finThreeMinOverlap : OverlapMap (Fin 3) :=
  OverlapMap.ofFramePrimeBot (Fin 3) (by exact prime_bot_finThree)

/-- Join `max` as a `GroupingMap (Fin 3)` on the 3-element chain `0 < 1 < 2`. -/
noncomputable def finThreeMaxGrouping : GroupingMap (Fin 3) :=
  GroupingMap.ofCoframeCoprimeTop (Fin 3) (by exact coprime_top_finThree)

/-- Involutive order-reversing negator `0 ↦ 2, 1 ↦ 1, 2 ↦ 0` on `Fin 3`. -/
def finThreeRevNegator : LatticeNegator (Fin 3) where
  toFun x := match x with | 0 => 2 | 1 => 1 | 2 => 0
  antitone' a b hab := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  map_bot' := rfl
  map_top' := rfl

@[simp, grind =]
lemma finThreeRevNegator_apply (x : Fin 3) :
    finThreeRevNegator x = match x with | 0 => 2 | 1 => 1 | 2 => 0 := rfl

/-- `finThreeRevNegator` is involutive. -/
theorem isInvolutive_finThreeRevNegator : finThreeRevNegator.IsInvolutive := by
  intro x; fin_cases x <;> rfl

/-- `finThreeMinOverlap` and `finThreeMaxGrouping` are De Morgan dual with respect to
`finThreeRevNegator`. -/
theorem isDual_finThree :
    IsDualOverlapGrouping finThreeMinOverlap finThreeMaxGrouping finThreeRevNegator :=
  isDualOverlapGrouping_of_involutive isInvolutive_finThreeRevNegator fun a b ↦ by
    simp only [finThreeMaxGrouping, finThreeMinOverlap, GroupingMap.ofCoframeCoprimeTop_apply,
      OverlapMap.ofFramePrimeBot_apply, finThreeRevNegator_apply]
    fin_cases a <;> fin_cases b <;> decide

private lemma finThreeMinOverlap_resid_eq (a b : Fin 3) :
    finThreeMinOverlap.resid a b = if a ≤ b then 2 else b :=
  OverlapMap.resid_ofFramePrimeBot_linear (by exact prime_bot_finThree) a b

private lemma finThreeMaxGrouping_coResid_eq (a b : Fin 3) :
    finThreeMaxGrouping.coResid a b = if b ≤ a then 0 else b :=
  GroupingMap.coResid_ofCoframeCoprimeTop_linear (by exact coprime_top_finThree) a b

/-- Sharpness of `η.inducedNegator.IsInvolutive` in `exists_common_partition_coResid_resid_iff`:
on `Fin 3` (`0 < 1 < 2`) with `θ = finThreeMinOverlap`, `η = finThreeMaxGrouping`, and
`N = finThreeRevNegator`, all of `IsDualOverlapGrouping θ η N`, `θ.IsEP`, `η.IsEP`,
`θ.HasNeutralOne`, and `η.HasNeutralZero` hold, while `U[f](()) = if f () = 2 then 2 else 0` and
`H[f](()) = if f () = 0 then 0 else 2` form genuine upper and lower transformation systems for
`η.coResid` and `θ.resid` satisfying De Morgan duality without arising from any $L$-fuzzy partition
`P`. -/
theorem not_prop57_without_inducedNegator_involutive :
    ∃ (θ : OverlapMap (Fin 3)) (η : GroupingMap (Fin 3)) (N : LatticeNegator (Fin 3))
      (U : UpperTransformSystem Unit Unit η.coResid)
      (H : LowerTransformSystem Unit Unit θ.resid N),
      N.IsInvolutive ∧
      IsDualOverlapGrouping θ η N ∧
      θ.IsEP ∧ η.IsEP ∧ θ.HasNeutralOne ∧ η.HasNeutralZero ∧
      ¬ η.inducedNegator.IsInvolutive ∧
      (∀ f : LFuzzySet (Fin 3) Unit,
        U f = LFuzzySet.compNeg N (H (LFuzzySet.compNeg N f)) ∧
        H f = LFuzzySet.compNeg N (U (LFuzzySet.compNeg N f))) ∧
      ¬ ∃ P : LFuzzyPartition (Fin 3) Unit Unit,
          ⇑U = directUpperCoResidMap P η N ∧ ⇑H = directLowerResidMap P θ := by
  let uOp : Fin 3 → Fin 3 := fun x ↦ if x = 2 then 2 else 0
  let hOp : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 0 else 2
  have huMono : Monotone uOp := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hhMono : Monotone hOp := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  let U : UpperTransformSystem Unit Unit finThreeMaxGrouping.coResid :=
    { indexMap := _root_.id
      toFun := fun f ↦ ⟨fun _ ↦ uOp (f ())⟩
      nonempty_codomain' := inferInstance
      surjective_indexMap' := Function.surjective_id
      map_sSup' := fun S ↦ LFuzzySet.ext <| funext fun ⟨⟩ ↦ by
        rw [LFuzzySet.mk_apply, LFuzzySet.sSup_apply, monotone_map_sSup_of_finite huMono rfl,
          LFuzzySet.sSup_apply]
        refine congrArg sSup (Set.ext fun z ↦ ⟨?_, ?_⟩)
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨⟨fun _ ↦ uOp (f ())⟩, ⟨f, hf, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f (), ⟨f, hf, rfl⟩, rfl⟩
      map_const_map₂' := fun a f ↦ LFuzzySet.ext <| funext fun ⟨⟩ ↦ by
        simp only [LFuzzySet.map₂_apply, LFuzzySet.const_apply, finThreeMaxGrouping_coResid_eq]
        generalize f () = b
        fin_cases a <;> fin_cases b <;> decide
      apply_characteristic_eq_top_iff' := fun ⟨⟩ ⟨⟩ ↦ by
        rw [LFuzzySet.mk_apply, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton ())]
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ }
  let H : LowerTransformSystem Unit Unit finThreeMinOverlap.resid finThreeRevNegator :=
    { indexMap := _root_.id
      toFun := fun f ↦ ⟨fun _ ↦ hOp (f ())⟩
      nonempty_codomain' := inferInstance
      surjective_indexMap' := Function.surjective_id
      map_sInf' := fun S ↦ LFuzzySet.ext <| funext fun ⟨⟩ ↦ by
        rw [LFuzzySet.mk_apply, LFuzzySet.sInf_apply, monotone_map_sInf_of_finite hhMono rfl,
          LFuzzySet.sInf_apply]
        refine congrArg sInf (Set.ext fun z ↦ ⟨?_, ?_⟩)
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨⟨fun _ ↦ hOp (f ())⟩, ⟨f, hf, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f (), ⟨f, hf, rfl⟩, rfl⟩
      map_const_map₂' := fun a f ↦ LFuzzySet.ext <| funext fun ⟨⟩ ↦ by
        simp only [LFuzzySet.map₂_apply, LFuzzySet.const_apply, finThreeMinOverlap_resid_eq]
        generalize f () = b
        fin_cases a <;> fin_cases b <;> decide
      apply_characteristic_eq_top_iff' := fun ⟨⟩ ⟨⟩ ↦ by
        rw [LFuzzySet.mk_apply, LFuzzySet.compNeg_apply,
          LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton ())]
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ }
  refine ⟨finThreeMinOverlap, finThreeMaxGrouping, finThreeRevNegator, U, H,
    isInvolutive_finThreeRevNegator, isDual_finThree,
    fun a b c ↦ inf_left_comm a b c,
    fun a b c ↦ sup_left_comm a b c,
    fun a ↦ top_inf_eq a,
    fun a ↦ bot_sup_eq a,
    fun h_ind ↦ ?_, fun f ↦ ⟨?_, ?_⟩, ?_⟩
  · have h1 := h_ind 1
    simp only [GroupingMap.inducedNegator_apply, finThreeMaxGrouping_coResid_eq] at h1
    exact absurd h1 (by decide)
  · refine LFuzzySet.ext (funext fun ⟨⟩ ↦ ?_)
    change uOp (f ()) = finThreeRevNegator (hOp (finThreeRevNegator (f ())))
    generalize f () = b
    fin_cases b <;> rfl
  · refine LFuzzySet.ext (funext fun ⟨⟩ ↦ ?_)
    change hOp (f ()) = finThreeRevNegator (uOp (finThreeRevNegator (f ())))
    generalize f () = b
    fin_cases b <;> rfl
  · rintro ⟨P, hUP, -⟩
    obtain ⟨⟨⟩, hcore⟩ := P.normal ()
    have hp : P () () = 2 := LFuzzySet.mem_core_iff.mp hcore
    have heval := congrArg (fun g : LFuzzySet (Fin 3) Unit ↦ g ())
      (congrFun hUP (LFuzzySet.const 1))
    dsimp only [U] at heval
    simp only [LFuzzySet.const_apply, directUpperCoResidMap_apply, directUpperCoResidComp_def,
      ciSup_unique, hp, finThreeMaxGrouping_coResid_eq, finThreeRevNegator_apply] at heval
    exact absurd heval (by decide)

end SharpnessCounterexamples

section Remark51AndRealizations

open unitInterval

/-- Specialization of `IsUpperTransformSystem` on `[0, 1]` to the Gödel overlap map
`OverlapMap.godelUnitInterval` (`min`). -/
theorem unitInterval_upperTransformSystem_godel {X Y : Type*} (u : X → Y)
    (U : LFuzzySet I X → LFuzzySet I Y) :
    IsUpperTransformSystem OverlapMap.godelUnitInterval u U ↔
      Nonempty Y ∧
      Function.Surjective u ∧
      (∀ S : Set (LFuzzySet I X), U (sSup S) = sSup (U '' S)) ∧
      (∀ (a : I) (f : LFuzzySet I X),
        U (LFuzzySet.const a ⊓ f) = LFuzzySet.const a ⊓ U f) ∧
      (∀ (x : X) (y : Y), U (LFuzzySet.characteristic {x}) y = 1 ↔ y = u x) := by
  have hX (a : I) (f : LFuzzySet I X) :
      (LFuzzySet.const a).map₂ OverlapMap.godelUnitInterval f = LFuzzySet.const a ⊓ f := by
    ext x; rfl
  have hY (a : I) (g : LFuzzySet I Y) :
      (LFuzzySet.const a).map₂ OverlapMap.godelUnitInterval g = LFuzzySet.const a ⊓ g := by
    ext y; rfl
  simp_rw [isUpperTransformSystem_iff, hX, hY]
  rfl

/-- Specialization of `IsLowerTransformSystem` on `[0, 1]` to the Gödel grouping map
`GroupingMap.godelUnitInterval` (`max`) and an arbitrary lattice negator `N` (covering both the
standard negator `FuzzyNegation.standard.toLatticeNegator` and general negators). -/
theorem unitInterval_lowerTransformSystem_godel {X Y : Type*} (N : LatticeNegator I) (v : X → Y)
    (H : LFuzzySet I X → LFuzzySet I Y) :
    IsLowerTransformSystem GroupingMap.godelUnitInterval N v H ↔
      Nonempty Y ∧
      Function.Surjective v ∧
      (∀ S : Set (LFuzzySet I X), H (sInf S) = sInf (H '' S)) ∧
      (∀ (a : I) (f : LFuzzySet I X),
        H (LFuzzySet.const a ⊔ f) = LFuzzySet.const a ⊔ H f) ∧
      (∀ (x : X) (y : Y),
        N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = 1 ↔ y = v x) := by
  have hX (a : I) (f : LFuzzySet I X) :
      (LFuzzySet.const a).map₂ GroupingMap.godelUnitInterval f = LFuzzySet.const a ⊔ f := by
    ext x; rfl
  have hY (a : I) (g : LFuzzySet I Y) :
      (LFuzzySet.const a).map₂ GroupingMap.godelUnitInterval g = LFuzzySet.const a ⊔ g := by
    ext y; rfl
  simp_rw [isLowerTransformSystem_iff, hX, hY]
  rfl

/-- Specialization of `IsLowerTransformSystem` on `[0, 1]` to the Gödel residual implicator
`OverlapMap.godelUnitInterval.resid` (`if a ≤ b then 1 else b`) and an arbitrary lattice negator
`N`. -/
theorem unitInterval_lowerTransformSystem_godel_resid {X Y : Type*} (N : LatticeNegator I)
    (v : X → Y) (H : LFuzzySet I X → LFuzzySet I Y) :
    IsLowerTransformSystem OverlapMap.godelUnitInterval.resid N v H ↔
      Nonempty Y ∧
      Function.Surjective v ∧
      (∀ S : Set (LFuzzySet I X), H (sInf S) = sInf (H '' S)) ∧
      (∀ (a : I) (f : LFuzzySet I X),
        H ⟨fun x ↦ if a ≤ f x then 1 else f x⟩ =
          ⟨fun y ↦ if a ≤ H f y then 1 else H f y⟩) ∧
      (∀ (x : X) (y : Y),
        N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = 1 ↔ y = v x) := by
  have hX (a : I) (f : LFuzzySet I X) :
      (LFuzzySet.const a).map₂ OverlapMap.godelUnitInterval.resid f =
        ⟨fun x ↦ if a ≤ f x then 1 else f x⟩ := by
    refine LFuzzySet.ext (funext fun x ↦ ?_)
    rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.mk_apply]
    change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid a (f x) = _
    exact OverlapMap.resid_ofFramePrimeBot_linear _ a (f x)
  have hY (a : I) (g : LFuzzySet I Y) :
      (LFuzzySet.const a).map₂ OverlapMap.godelUnitInterval.resid g =
        ⟨fun y ↦ if a ≤ g y then 1 else g y⟩ := by
    refine LFuzzySet.ext (funext fun y ↦ ?_)
    rw [LFuzzySet.map₂_apply, LFuzzySet.const_apply, LFuzzySet.mk_apply]
    change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid a (g y) = _
    exact OverlapMap.resid_ofFramePrimeBot_linear _ a (g y)
  simp_rw [isLowerTransformSystem_iff, hX, hY]
  rfl

/-- Specialization of `IsUpperTransformSystem` on `[0, 1]` to a continuous triangular norm `T`
without nontrivial zero divisors: every such `T` automatically satisfies `HasNeutralOne` and
`IsEP`, yielding an unconditional equivalence with partition-induced direct `T`-upper
$F$-transforms. -/
theorem unitInterval_upperTransformSystem_tnorm {X Y : Type*} [Nonempty Y] (T : TNorm)
    (hTcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hTzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0)
    (u : X → Y) (U : LFuzzySet I X → LFuzzySet I Y) :
    IsUpperTransformSystem T u U ↔
      ∃ P : LFuzzyPartition I X Y,
        (∀ x y, u x = y ↔ x ∈ (P y).core) ∧
        U = directUpperOverlapMap P (T.toOverlapMap hTcont hTzero) :=
  isUpperTransformSystem_overlap_iff_exists_partition
    (T.hasNeutralOne_toOverlapMap hTcont hTzero) (T.isEP_toOverlapMap hTcont hTzero) u U

/-- Specialization of `IsLowerTransformSystem` on `[0, 1]` to a continuous triangular conorm `S`
without nontrivial `1`-divisors and an involutive lattice negator `N`: every such `S`
automatically satisfies `HasNeutralZero` and `IsEP`, yielding an unconditional equivalence with
partition-induced direct `S`-lower $F$-transforms. -/
theorem unitInterval_lowerTransformSystem_snorm {X Y : Type*} [Nonempty Y] (S : SNorm)
    (hScont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hSone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1)
    {N : LatticeNegator I} (hN : N.IsInvolutive)
    (v : X → Y) (H : LFuzzySet I X → LFuzzySet I Y) :
    IsLowerTransformSystem S N v H ↔
      ∃ P : LFuzzyPartition I X Y,
        (∀ x y, v x = y ↔ x ∈ (P y).core) ∧
        H = directLowerGroupingMap P (S.toGroupingMap hScont hSone) N :=
  isLowerTransformSystem_grouping_iff_exists_partition
    (S.hasNeutralZero_toGroupingMap hScont hSone) (S.isEP_toGroupingMap hScont hSone) hN v H

/-- Specialization of `IsLowerTransformSystem` on `[0, 1]` to the residual implicator
`(T.toOverlapMap hTcont hTzero).resid` of a continuous triangular norm `T` without nontrivial
zero divisors and an arbitrary lattice negator `N`. -/
theorem unitInterval_lowerTransformSystem_tnorm_resid {X Y : Type*} (T : TNorm)
    (hTcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hTzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0)
    (N : LatticeNegator I) (v : X → Y) (H : LFuzzySet I X → LFuzzySet I Y) :
    IsLowerTransformSystem (T.toOverlapMap hTcont hTzero).resid N v H ↔
      Nonempty Y ∧
      Function.Surjective v ∧
      (∀ S : Set (LFuzzySet I X), H (sInf S) = sInf (H '' S)) ∧
      (∀ (a : I) (f : LFuzzySet I X),
        H ⟨fun x ↦ (T.toOverlapMap hTcont hTzero).resid a (f x)⟩ =
          ⟨fun y ↦ (T.toOverlapMap hTcont hTzero).resid a (H f y)⟩) ∧
      (∀ (x : X) (y : Y),
        N (H (LFuzzySet.compNeg N (LFuzzySet.characteristic {x})) y) = 1 ↔ y = v x) := by
  have hX (a : I) (f : LFuzzySet I X) :
      (LFuzzySet.const a).map₂ (T.toOverlapMap hTcont hTzero).resid f =
        ⟨fun x ↦ (T.toOverlapMap hTcont hTzero).resid a (f x)⟩ := by
    ext x; rfl
  have hY (a : I) (g : LFuzzySet I Y) :
      (LFuzzySet.const a).map₂ (T.toOverlapMap hTcont hTzero).resid g =
        ⟨fun y ↦ (T.toOverlapMap hTcont hTzero).resid a (g y)⟩ := by
    ext y; rfl
  simp_rw [isLowerTransformSystem_iff, hX, hY]
  rfl

/-- Concrete `thetaM`-upper transformation system on `EightElemLattice` realized by the non-crisp
partition `EightElemLattice.ex31Partition` of `Fin 3`. -/
noncomputable def EightElemLattice.ex31UpperTransformSystem :
    UpperTransformSystem (Fin 3) (Fin 3) EightElemLattice.thetaM :=
  UpperTransformSystem.ofDirectUpperOverlap (θ := EightElemLattice.thetaM)
    EightElemLattice.ex31Partition (fun a b c ↦ inf_left_comm a b c)

/-- Concrete `etaM`-lower transformation system on `EightElemLattice` realized by the non-crisp
partition `EightElemLattice.ex31Partition` of `Fin 3` and `EightElemLattice.ex31Negator`. -/
noncomputable def EightElemLattice.ex31LowerTransformSystem :
    LowerTransformSystem (Fin 3) (Fin 3) EightElemLattice.etaM EightElemLattice.ex31Negator :=
  LowerTransformSystem.ofDirectLowerGrouping (η := EightElemLattice.etaM)
    EightElemLattice.ex31Partition (fun a b c ↦ sup_left_comm a b c)
    EightElemLattice.isInvolutive_ex31Negator

/-- Common-partition De Morgan duality check for `ex31UpperTransformSystem` and
`ex31LowerTransformSystem` on `EightElemLattice`. -/
theorem EightElemLattice.ex31_systems_common_partition :
    ∃ P : LFuzzyPartition EightElemLattice (Fin 3) (Fin 3),
      ⇑EightElemLattice.ex31UpperTransformSystem = directUpperOverlapMap P EightElemLattice.thetaM ∧
      ⇑EightElemLattice.ex31LowerTransformSystem =
        directLowerGroupingMap P EightElemLattice.etaM EightElemLattice.ex31Negator :=
  ⟨EightElemLattice.ex31Partition, rfl, rfl⟩

/-- Non-crisp 2-part `[0, 1]`-fuzzy partition of the 8-element cube `Fin 3 → Bool` indexed by
`Bool`, assigning grade `1` when `x 0 = b`, grade `1/2` when `x 0 ≠ b ∧ x 1 = true`, and grade `0`
otherwise. -/
noncomputable def unitIntervalCubePartition : LFuzzyPartition I (Fin 3 → Bool) Bool where
  part b := ⟨fun x ↦ if x 0 = b then 1 else if x 1 = true then halfUnitInterval else 0⟩
  normal' b := ⟨fun _ ↦ b, by change (if b = b then (1 : I) else _) = 1; simp⟩
  pairwise_disjoint' b₁ b₂ hne := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    change (if x 0 = b₁ then (1 : I) else if x 1 = true then halfUnitInterval else 0) = 1 at hx₁
    change (if x 0 = b₂ then (1 : I) else if x 1 = true then halfUnitInterval else 0) = 1 at hx₂
    by_cases h1 : x 0 = b₁
    · by_cases h2 : x 0 = b₂
      · exact hne (h1.symm.trans h2)
      · simp only [h2, ↓reduceIte] at hx₂
        split_ifs at hx₂
        · exact halfUnitInterval_ne_one hx₂
        · exact zero_ne_one hx₂
    · simp only [h1, ↓reduceIte] at hx₁
      split_ifs at hx₁
      · exact halfUnitInterval_ne_one hx₁
      · exact zero_ne_one hx₁
  iUnion_core' := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨x 0, by change (if x 0 = x 0 then (1 : I) else _) = 1; simp⟩

/-- De Morgan duality between `OverlapMap.productUnitInterval` and `GroupingMap.productUnitInterval`
with respect to `FuzzyNegation.standard.toLatticeNegator` on `[0, 1]`. -/
theorem isDual_productUnitInterval :
    IsDualOverlapGrouping OverlapMap.productUnitInterval GroupingMap.productUnitInterval
      FuzzyNegation.standard.toLatticeNegator :=
  isDualOverlapGrouping_of_involutive isInvolutive_standard_toLatticeNegator fun u v ↦ by
    apply Subtype.ext
    change (1 - (u : ℝ)) + (1 - (v : ℝ)) - (1 - (u : ℝ)) * (1 - (v : ℝ)) = 1 - (u : ℝ) * (v : ℝ)
    ring

/-- Joint intended-domain non-vacuity witness on `[0, 1]` for Propositions 5.2, 5.4, and 5.6:
using `OverlapMap.productUnitInterval`, `GroupingMap.productUnitInterval`, the standard negator,
and the 2-part non-crisp partition `unitIntervalCubePartition` of `Fin 3 → Bool`, both upper and
lower transformation systems have distinct parts, genuine intermediate grades in `(0, 1)`, and
simultaneously satisfy all hypotheses and conclusions of Propositions 5.2, 5.4, and 5.6. -/
theorem unitInterval_props_52_54_56_nonvacuity :
    let θ := OverlapMap.productUnitInterval
    let η := GroupingMap.productUnitInterval
    let N := FuzzyNegation.standard.toLatticeNegator
    let hN := isInvolutive_standard_toLatticeNegator
    let hepθ := TNorm.product.isEP_toOverlapMap TNorm.continuous_product
      (fun _ _ h ↦ θ.eq_bot_iff.mp h)
    let hepη := SNorm.product.isEP_toGroupingMap SNorm.continuous_product
      (fun _ _ h ↦ η.eq_top_iff.mp h)
    let P := unitIntervalCubePartition
    let U := UpperTransformSystem.ofDirectUpperOverlap P hepθ
    let H := LowerTransformSystem.ofDirectLowerGrouping P hepη hN
    P false ≠ P true ∧
    (0 : I) < P false (fun _ ↦ true) ∧ P false (fun _ ↦ true) < 1 ∧
    θ.HasNeutralOne ∧ θ.IsEP ∧ η.HasNeutralZero ∧ η.IsEP ∧
    IsDualOverlapGrouping θ η N ∧
    IsUpperTransformSystem θ U.indexMap U ∧
    IsLowerTransformSystem η N H.indexMap H ∧
    (∃ Q : LFuzzyPartition I (Fin 3 → Bool) Bool, ⇑U = directUpperOverlapMap Q θ ∧
      ⇑H = directLowerGroupingMap Q η N) ∧
    (∀ f : LFuzzySet I (Fin 3 → Bool),
      U f = LFuzzySet.compNeg N (H (LFuzzySet.compNeg N f)) ∧
      H f = LFuzzySet.compNeg N (U (LFuzzySet.compNeg N f))) := by
  intro θ η N hN hepθ hepη P U H
  have h1 : θ.HasNeutralOne := TNorm.product.hasNeutralOne_toOverlapMap TNorm.continuous_product
    (fun _ _ h ↦ θ.eq_bot_iff.mp h)
  have h0 : η.HasNeutralZero := SNorm.product.hasNeutralZero_toGroupingMap SNorm.continuous_product
    (fun _ _ h ↦ η.eq_top_iff.mp h)
  have hPne : P false ≠ P true := fun h ↦ by
    have hev := congrArg (fun g : LFuzzySet I (Fin 3 → Bool) ↦ g (fun _ ↦ false)) h
    change (1 : I) = 0 at hev
    exact one_ne_zero hev
  have hlt0 : (0 : I) < P false (fun _ ↦ true) := by
    change (0 : I) < halfUnitInterval
    exact zero_lt_halfUnitInterval
  have hlt1 : P false (fun _ ↦ true) < 1 := by
    change halfUnitInterval < 1
    exact halfUnitInterval_lt_one
  have hcommon : ∃ Q : LFuzzyPartition I (Fin 3 → Bool) Bool,
      ⇑U = directUpperOverlapMap Q θ ∧ ⇑H = directLowerGroupingMap Q η N := ⟨P, rfl, rfl⟩
  refine ⟨hPne, hlt0, hlt1, h1, hepθ, h0, hepη, isDual_productUnitInterval,
    U.isUpperTransformSystem, H.isLowerTransformSystem, hcommon,
    (exists_common_partition_overlap_grouping_iff hN isDual_productUnitInterval h1 U H).mp hcommon⟩

private lemma prime_bot_bool : ∀ u v : Bool, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥ := by
  intro u v h; cases u <;> cases v <;> simp_all

private lemma coprime_top_bool : ∀ u v : Bool, u ⊔ v = ⊤ → u = ⊤ ∨ v = ⊤ := by
  intro u v h; cases u <;> cases v <;> simp_all

/-- Boolean conjunction as an `OverlapMap Bool`. -/
noncomputable def boolOverlap : OverlapMap Bool :=
  OverlapMap.ofFramePrimeBot Bool (by exact prime_bot_bool)

/-- Boolean disjunction as a `GroupingMap Bool`. -/
noncomputable def boolGrouping : GroupingMap Bool :=
  GroupingMap.ofCoframeCoprimeTop Bool (by exact coprime_top_bool)

private lemma boolOverlap_resid_eq (a b : Bool) :
    boolOverlap.resid a b = if a ≤ b then true else b :=
  OverlapMap.resid_ofFramePrimeBot_linear (by exact prime_bot_bool) a b

private lemma boolGrouping_coResid_eq (a b : Bool) :
    boolGrouping.coResid a b = if b ≤ a then false else b :=
  GroupingMap.coResid_ofCoframeCoprimeTop_linear (by exact coprime_top_bool) a b

/-- Non-degenerate 2-part Boolean partition of the 8-element cube `Fin 3 → Bool` indexed by `Bool`
by first-coordinate projection `x 0 == b`. -/
def boolCubePartition : LFuzzyPartition Bool (Fin 3 → Bool) Bool where
  part b := ⟨fun x ↦ x 0 == b⟩
  normal' b := ⟨fun _ ↦ b, by simp [LFuzzySet.mem_core_iff]⟩
  pairwise_disjoint' b₁ b₂ hne := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    change (x 0 == b₁) = true at hx₁
    change (x 0 == b₂) = true at hx₂
    rw [beq_iff_eq] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  iUnion_core' := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨x 0, by simp [LFuzzySet.mem_core_iff]⟩

/-- Joint intended-domain non-vacuity witness on `Bool` for Propositions 5.3, 5.5, 5.7, 5.8, and
5.9: using `boolOverlap`, `boolGrouping`, `LatticeNegator.boolNot`, and the nontrivial 2-part
partition `boolCubePartition` of `Fin 3 → Bool`, all four transformation systems are realized and
all hypotheses and conclusions of Propositions 5.3, 5.5, 5.7, 5.8, and 5.9 hold simultaneously. -/
theorem bool_props_53_55_57_58_59_nonvacuity :
    let θ := boolOverlap
    let η := boolGrouping
    let N := LatticeNegator.boolNot
    let hN := LatticeNegator.isInvolutive_boolNot
    have hepθ : θ.IsEP := fun a b c ↦ inf_left_comm a b c
    have hepη : η.IsEP := fun a b c ↦ sup_left_comm a b c
    have hNθ : θ.inducedNegator.IsInvolutive :=
      θ.isInvolutive_inducedNegator_iff.mpr fun b ↦ by cases b <;> simp
    have hNη : η.inducedNegator.IsInvolutive :=
      η.isInvolutive_inducedNegator_iff.mpr fun b ↦ by cases b <;> simp
    let P := boolCubePartition
    let Uθ := UpperTransformSystem.ofDirectUpperOverlap P hepθ
    let Uη := UpperTransformSystem.ofDirectUpperCoResid P hepη hNη
    let Hη := LowerTransformSystem.ofDirectLowerGrouping P hepη hN
    let Hθ := LowerTransformSystem.ofDirectLowerResid P hepθ hNθ
    P false ≠ P true ∧
    IsDualOverlapGrouping θ η N ∧
    θ.inducedNegator = N ∧ η.inducedNegator = N ∧
    IsUpperTransformSystem η.coResid Uη.indexMap Uη ∧
    IsLowerTransformSystem θ.resid θ.inducedNegator Hθ.indexMap Hθ ∧
    (∀ f : LFuzzySet Bool (Fin 3 → Bool),
      Uη f = LFuzzySet.compNeg N (Hθ (LFuzzySet.compNeg N f)) ∧
      Hθ f = LFuzzySet.compNeg N (Uη (LFuzzySet.compNeg N f))) ∧
    (∀ f : LFuzzySet Bool (Fin 3 → Bool),
      Uθ f = LFuzzySet.compNeg θ.inducedNegator (Hθ (LFuzzySet.compNeg θ.inducedNegator f)) ∧
      Hθ f = LFuzzySet.compNeg θ.inducedNegator (Uθ (LFuzzySet.compNeg θ.inducedNegator f))) ∧
    (∀ f : LFuzzySet Bool (Fin 3 → Bool),
      Uη f = LFuzzySet.compNeg η.inducedNegator (Hη (LFuzzySet.compNeg η.inducedNegator f)) ∧
      Hη f = LFuzzySet.compNeg η.inducedNegator (Uη (LFuzzySet.compNeg η.inducedNegator f))) := by
  intro θ η N hN hepθ hepη hNθ hNη P Uθ Uη Hη Hθ
  have hPne : P false ≠ P true := fun h ↦ by
    have hev := congrArg (fun g : LFuzzySet Bool (Fin 3 → Bool) ↦ g (fun _ ↦ false)) h
    exact Bool.noConfusion hev
  have hd : IsDualOverlapGrouping θ η N :=
    isDualOverlapGrouping_of_involutive hN fun a b ↦ by cases a <;> cases b <;> rfl
  have hNθ_eq : θ.inducedNegator = N := LatticeNegator.ext fun b ↦ by
    dsimp only [θ]
    rw [OverlapMap.inducedNegator_apply, boolOverlap_resid_eq]
    cases b <;> decide
  have hNη_eq : η.inducedNegator = N := LatticeNegator.ext fun b ↦ by
    dsimp only [η]
    rw [GroupingMap.inducedNegator_apply, boolGrouping_coResid_eq]
    cases b <;> decide
  have hHθN_is : IsLowerTransformSystem θ.resid N Hθ.indexMap Hθ := by
    rw [← hNθ_eq]
    exact Hθ.isLowerTransformSystem
  let HθN : LowerTransformSystem (Fin 3 → Bool) Bool θ.resid N :=
    LowerTransformSystem.ofIsLowerTransformSystem hHθN_is
  have hHη_ind_is : IsLowerTransformSystem η η.inducedNegator Hη.indexMap Hη := by
    rw [hNη_eq]
    exact Hη.isLowerTransformSystem
  let Hη_ind : LowerTransformSystem (Fin 3 → Bool) Bool η η.inducedNegator :=
    LowerTransformSystem.ofIsLowerTransformSystem hHη_ind_is
  have hUη_coe : (Uη : LFuzzySet Bool (Fin 3 → Bool) → LFuzzySet Bool Bool) =
      directUpperCoResidMap P η N := by
    change directUpperCoResidMap P η η.inducedNegator = directUpperCoResidMap P η N
    rw [hNη_eq]
  have h57_dual := (exists_common_partition_coResid_resid_iff hN hd hNη Uη HθN).mp
    ⟨P, hUη_coe, rfl⟩
  have h58_dual := (exists_common_partition_overlap_resid_iff hNθ Uθ Hθ).mp ⟨P, rfl, rfl⟩
  have hHη_coe : (Hη_ind : LFuzzySet Bool (Fin 3 → Bool) → LFuzzySet Bool Bool) =
      directLowerGroupingMap P η η.inducedNegator := by
    change directLowerGroupingMap P η N = directLowerGroupingMap P η η.inducedNegator
    rw [hNη_eq]
  have h59_dual := (exists_common_partition_coResid_grouping_iff hNη Uη Hη_ind).mp
    ⟨P, rfl, hHη_coe⟩
  exact ⟨hPne, hd, hNθ_eq, hNη_eq, Uη.isUpperTransformSystem, Hθ.isLowerTransformSystem,
    h57_dual, h58_dual, h59_dual⟩

end Remark51AndRealizations

end Papers.arxiv_2301_12894
