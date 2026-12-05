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

public import Papers.arxiv_2301_12894.DirectTransform

/-!
# Inverse $F$-Transforms Determined by Overlap and Grouping Maps

This module formalizes Section 4 of Tripathi, Tiwari, and Mahato, *F-transforms determined by
overlap and grouping maps over a complete lattice* (`arXiv:2301.12894`), covering:

- The four inverse $F$-transform operators over a complete lattice (`inverseUpperResid`,
  `inverseLowerOverlap`, `inverseUpperGrouping`, `inverseLowerCoResid`, Definition 4.1).
- Explicit evaluation of all four inverse $F$-transforms on the eight-element distributive lattice
  of Figure 1 (`EightElemLattice.example41_inverse_transforms`, Example 4.1).
- Specializations to the unit interval `[0, 1]` for Gödel connectives and continuous triangular
  norms/conorms (`unitInterval_inverse_transforms_godel_standard`,
  `unitInterval_inverse_transforms_godel`, `unitInterval_inverse_transforms_tnorm_snorm`,
  Remark 4.1).
- Approximation bounds relating any $L$-fuzzy set `f` to its upper and lower inverse
  $F$-transforms (`le_inverseUpperResid`, `inverseLowerOverlap_le`, `le_inverseUpperGrouping`,
  `inverseLowerCoResid_le`, `inverseLowerCoResid_le_coResid_bot_of_isInflation`, Propositions
  4.1–4.2), together with a unit-interval counterexample (`quadSquareOverlap`,
  `quadSquareGrouping`, `not_prop42_ii_literal`) showing that the literal bound
  `\hat{f}^{\downarrow,\mathcal{I}_\eta}(x) \le \mathcal{I}_\eta(0, f(x))` in Proposition 4.2(ii)
  requires an inflation condition on `η`.
- Invariance of direct $F$-transforms after applying the corresponding inverse $F$-transform and
  the resulting idempotence of all four inverse $F$-transforms
  (`directUpperOverlap_inverseUpperResid`, `directLowerResid_inverseLowerOverlap`,
  `inverseUpperResid_idem`, `inverseLowerOverlap_idem`,
  `directUpperCoResid_inverseUpperGrouping`, `directLowerGrouping_inverseLowerCoResid`,
  `inverseUpperGrouping_idem`, `inverseLowerCoResid_idem`, Propositions 4.3–4.4).

## Main declarations

- `inverseUpperResid`, `inverseLowerOverlap`, `inverseUpperGrouping`, `inverseLowerCoResid`
- `EightElemLattice.example41_inverse_transforms`
- `unitInterval_inverse_transforms_godel_standard`, `unitInterval_inverse_transforms_godel`,
  `unitInterval_inverse_transforms_tnorm_snorm`
- `le_inverseUpperResid`, `inverseLowerOverlap_le`, `le_inverseUpperGrouping`,
  `inverseLowerCoResid_le`, `inverseLowerCoResid_le_coResid_bot_of_isInflation`
- `quadSquareOverlap`, `quadSquareGrouping`, `quadSquareGrouping_coResid_bot_threeQuarters`,
  `inverseLowerCoResid_quadSquareGrouping_threeQuarters`, `not_prop42_ii_literal`
- `directUpperOverlap_inverseUpperResid`, `directLowerResid_inverseLowerOverlap`,
  `inverseUpperResid_idem`, `inverseLowerOverlap_idem`
- `directUpperCoResid_inverseUpperGrouping`, `directLowerGrouping_inverseLowerCoResid`,
  `inverseUpperGrouping_idem`, `inverseLowerCoResid_idem`

## Source correspondence

From `main.tex` (Section 4):

- Definition 4.1: `inverseUpperResid`, `inverseLowerOverlap`,
  `inverseUpperGrouping`, `inverseLowerCoResid`.
- Example 4.1: `EightElemLattice.example41_inverse_transforms`.
- Remark 4.1: `unitInterval_inverse_transforms_godel_standard`,
  `unitInterval_inverse_transforms_godel`, `unitInterval_inverse_transforms_tnorm_snorm`.
- Proposition 4.1: `le_inverseUpperResid`, `inverseLowerOverlap_le`.
- Proposition 4.2: `le_inverseUpperGrouping`, `inverseLowerCoResid_le`,
  `inverseLowerCoResid_le_coResid_bot_of_isInflation`, `quadSquareOverlap`,
  `quadSquareGrouping`, `quadSquareGrouping_coResid_bot_threeQuarters`,
  `inverseLowerCoResid_quadSquareGrouping_threeQuarters`, `not_prop42_ii_literal`.
- Proposition 4.3: `directUpperOverlap_inverseUpperResid`,
  `directLowerResid_inverseLowerOverlap`, `inverseUpperResid_idem`, `inverseLowerOverlap_idem`.
- Proposition 4.4: `directUpperCoResid_inverseUpperGrouping`,
  `directLowerGrouping_inverseLowerCoResid`, `inverseUpperGrouping_idem`,
  `inverseLowerCoResid_idem`.

## Formalization Notes

- Example 4.1: prints `\hat{f}^{\uparrow,\eta_M} = (r, r, r)` and
  `\hat{f}^{\downarrow,\mathcal{I}_{\eta_M}} = (0, u, t)` (propagating the Example 2.3(ii) and
  Example 3.1 discrepancies); the exact lattice values under Definition 4.1 are `(q, u, u)` and
  `(p, p, r)`, respectively (`EightElemLattice.example41_inverse_transforms`), consistent with
  `\hat{f}^{\uparrow,\eta_M} \ge f = (p, q, u) \ge \hat{f}^{\downarrow,\mathcal{I}_{\eta_M}}`.
- Proposition 4.2(ii): the statement prints
  `\hat{f}^{\downarrow,\mathcal{I}_\eta}(x) \le \mathcal{I}_\eta(0, f(x))`, whereas the proof on
  lines 670–673 establishes `\hat{f}^{\downarrow,\mathcal{I}_\eta}(x) \le f(x)` (used subsequently
  in Proposition 4.4(ii), line 713). Without an inflation hypothesis on `η`, the printed RHS can be
  strictly smaller than the LHS: for `quadSquareGrouping` on `[0, 1]` with `f ≡ 3/4`, the LHS is
  `3/4` while `\mathcal{I}_\eta(0, 3/4) = 1/2` (`not_prop42_ii_literal`). Both the unconditional
  bound `inverseLowerCoResid_le` (`\le f`) and the inflation-guarded bound
  `inverseLowerCoResid_le_coResid_bot_of_isInflation` are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2301_12894

open FuzzySet

section InverseTransformDefs

variable {L X J : Type*} [CompleteLattice L]

/-- The inverse (upper) $F^{\uparrow,\theta}$-transform of `f` computed with the residual
implicator `θ.resid` over `P`:
`\hat{f}^{\uparrow,\mathcal{I}_\theta}(x) = \bigwedge_{j \in J} \mathcal{I}_\theta(P_j(x),
F^{\uparrow,\theta}_j[f])`. -/
def inverseUpperResid (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) : LFuzzySet L X where
  memGrade x := ⨅ j : J, θ.resid (P j x) (directUpperOverlapComp P θ f j)

/-- Definitional unfolding of `inverseUpperResid`. -/
lemma inverseUpperResid_def (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) :
    inverseUpperResid P θ f =
      ⟨fun x ↦ ⨅ j : J, θ.resid (P j x) (directUpperOverlapComp P θ f j)⟩ := rfl

/-- Pointwise evaluation of `inverseUpperResid`. -/
@[simp, grind =]
lemma inverseUpperResid_apply (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (x : X) :
    inverseUpperResid P θ f x =
      ⨅ j : J, θ.resid (P j x) (directUpperOverlapComp P θ f j) := rfl

/-- The inverse (lower) $F^{\downarrow,\mathcal{I}_\theta}$-transform of `f` computed with the
overlap map `θ` over `P`:
`\hat{f}^{\downarrow,\theta}(x) = \bigvee_{j \in J} \theta(P_j(x),
F^{\downarrow,\mathcal{I}_\theta}_j[f])`. -/
def inverseLowerOverlap (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) : LFuzzySet L X where
  memGrade x := ⨆ j : J, θ (P j x) (directLowerResidComp P θ f j)

/-- Definitional unfolding of `inverseLowerOverlap`. -/
lemma inverseLowerOverlap_def (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) :
    inverseLowerOverlap P θ f =
      ⟨fun x ↦ ⨆ j : J, θ (P j x) (directLowerResidComp P θ f j)⟩ := rfl

/-- Pointwise evaluation of `inverseLowerOverlap`. -/
@[simp, grind =]
lemma inverseLowerOverlap_apply (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (x : X) :
    inverseLowerOverlap P θ f x =
      ⨆ j : J, θ (P j x) (directLowerResidComp P θ f j) := rfl

/-- The inverse (upper) $F^{\uparrow,\mathcal{I}_\eta}$-transform of `f` computed with the
grouping map `η` and negator `N` over `P`:
`\hat{f}^{\uparrow,\eta}(x) = \bigwedge_{j \in J} \eta(N(P_j(x)),
F^{\uparrow,\mathcal{I}_\eta}_j[f])`. -/
def inverseUpperGrouping (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) : LFuzzySet L X where
  memGrade x := ⨅ j : J, η (N (P j x)) (directUpperCoResidComp P η N f j)

/-- Definitional unfolding of `inverseUpperGrouping`. -/
lemma inverseUpperGrouping_def (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) :
    inverseUpperGrouping P η N f =
      ⟨fun x ↦ ⨅ j : J, η (N (P j x)) (directUpperCoResidComp P η N f j)⟩ := rfl

/-- Pointwise evaluation of `inverseUpperGrouping`. -/
@[simp, grind =]
lemma inverseUpperGrouping_apply (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (x : X) :
    inverseUpperGrouping P η N f x =
      ⨅ j : J, η (N (P j x)) (directUpperCoResidComp P η N f j) := rfl

/-- The inverse (lower) $F^{\downarrow,\eta}$-transform of `f` computed with the co-residual
implicator `η.coResid` and negator `N` over `P`:
`\hat{f}^{\downarrow,\mathcal{I}_\eta}(x) = \bigvee_{j \in J} \mathcal{I}_\eta(N(P_j(x)),
F^{\downarrow,\eta}_j[f])`. -/
def inverseLowerCoResid (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) : LFuzzySet L X where
  memGrade x := ⨆ j : J, η.coResid (N (P j x)) (directLowerGroupingComp P η N f j)

/-- Definitional unfolding of `inverseLowerCoResid`. -/
lemma inverseLowerCoResid_def (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) :
    inverseLowerCoResid P η N f =
      ⟨fun x ↦ ⨆ j : J, η.coResid (N (P j x)) (directLowerGroupingComp P η N f j)⟩ := rfl

/-- Pointwise evaluation of `inverseLowerCoResid`. -/
@[simp, grind =]
lemma inverseLowerCoResid_apply (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (x : X) :
    inverseLowerCoResid P η N f x =
      ⨆ j : J, η.coResid (N (P j x)) (directLowerGroupingComp P η N f j) := rfl

end InverseTransformDefs

section ExamplesAndRemarks

namespace EightElemLattice

/-- Explicit evaluation of all four inverse $F$-transforms of `ex31F` over `ex31Partition` on
`EightElemLattice` with `thetaM`, `etaM`, and `ex31Negator`, yielding `(q, u, u)`, `(p, p, p)`,
`(q, u, u)`, and `(p, p, r)`. -/
theorem example41_inverse_transforms :
    (inverseUpperResid ex31Partition thetaM ex31F 0 = .q ∧
     inverseUpperResid ex31Partition thetaM ex31F 1 = .u ∧
     inverseUpperResid ex31Partition thetaM ex31F 2 = .u) ∧
    (inverseLowerOverlap ex31Partition thetaM ex31F 0 = .p ∧
     inverseLowerOverlap ex31Partition thetaM ex31F 1 = .p ∧
     inverseLowerOverlap ex31Partition thetaM ex31F 2 = .p) ∧
    (inverseUpperGrouping ex31Partition etaM ex31Negator ex31F 0 = .q ∧
     inverseUpperGrouping ex31Partition etaM ex31Negator ex31F 1 = .u ∧
     inverseUpperGrouping ex31Partition etaM ex31Negator ex31F 2 = .u) ∧
    (inverseLowerCoResid ex31Partition etaM ex31Negator ex31F 0 = .p ∧
     inverseLowerCoResid ex31Partition etaM ex31Negator ex31F 1 = .p ∧
     inverseLowerCoResid ex31Partition etaM ex31Negator ex31F 2 = .r) := by
  rcases example31_transforms with ⟨⟨hu0, hu1, hu2⟩, ⟨hl0, hl1, hl2⟩, ⟨hcr0, hcr1, hcr2⟩,
    ⟨hr0, hr1, hr2⟩⟩
  simp only [inverseUpperResid_apply, inverseLowerOverlap_apply, inverseUpperGrouping_apply,
    inverseLowerCoResid_apply, iSup_fin3, iInf_fin3]
  simp only [hu0, hu1, hu2, hl0, hl1, hl2, hcr0, hcr1, hcr2, hr0, hr1, hr2]
  simp only [thetaM_resid_eq, etaM_coResid_eq, thetaM_apply, etaM_apply, ex31Negator_apply]
  decide

/-- Componentwise non-equalities on `EightElemLattice` showing that
`inverseUpperGrouping ex31Partition etaM ex31Negator ex31F` differs from `(r, r, r)` at every
coordinate and `inverseLowerCoResid ex31Partition etaM ex31Negator ex31F` differs from
`(e0, u, t)` at every coordinate. -/
theorem not_example41_literal :
    inverseUpperGrouping ex31Partition etaM ex31Negator ex31F 0 ≠ .r ∧
    inverseUpperGrouping ex31Partition etaM ex31Negator ex31F 1 ≠ .r ∧
    inverseUpperGrouping ex31Partition etaM ex31Negator ex31F 2 ≠ .r ∧
    inverseLowerCoResid ex31Partition etaM ex31Negator ex31F 0 ≠ .e0 ∧
    inverseLowerCoResid ex31Partition etaM ex31Negator ex31F 1 ≠ .u ∧
    inverseLowerCoResid ex31Partition etaM ex31Negator ex31F 2 ≠ .t := by
  rcases example41_inverse_transforms with ⟨_, _, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
  rw [h1, h2, h3, h4, h5, h6]
  decide

end EightElemLattice

section Remark41

open unitInterval

/-- Specialization of the four inverse $F$-transforms to `L = [0, 1]` with Gödel maps `θ_M, η_M`
and the standard negator `N_S(u) = 1 - u`. -/
theorem unitInterval_inverse_transforms_godel_standard {X J : Type*}
    (P : LFuzzyPartition I X J) (f : LFuzzySet I X) (x : X)
    [∀ j, Decidable (P j x ≤ directUpperOverlapComp P OverlapMap.godelUnitInterval f j)]
    [∀ j, Decidable (directLowerGroupingComp P GroupingMap.godelUnitInterval
      FuzzyNegation.standard f j ≤ FuzzyNegation.standard (P j x))] :
    inverseUpperResid P OverlapMap.godelUnitInterval f x =
        (⨅ j : J, if P j x ≤ directUpperOverlapComp P OverlapMap.godelUnitInterval f j then 1
          else directUpperOverlapComp P OverlapMap.godelUnitInterval f j) ∧
    inverseLowerOverlap P OverlapMap.godelUnitInterval f x =
        (⨆ j : J, P j x ⊓ directLowerResidComp P OverlapMap.godelUnitInterval f j) ∧
    inverseUpperGrouping P GroupingMap.godelUnitInterval FuzzyNegation.standard f x =
        (⨅ j : J, FuzzyNegation.standard (P j x) ⊔
          directUpperCoResidComp P GroupingMap.godelUnitInterval FuzzyNegation.standard f j) ∧
    inverseLowerCoResid P GroupingMap.godelUnitInterval FuzzyNegation.standard f x =
        (⨆ j : J, if directLowerGroupingComp P GroupingMap.godelUnitInterval
          FuzzyNegation.standard f j ≤ FuzzyNegation.standard (P j x) then 0
          else directLowerGroupingComp P GroupingMap.godelUnitInterval
            FuzzyNegation.standard f j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine iInf_congr fun j ↦ ?_
    change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid
      (P j x) (directUpperOverlapComp P OverlapMap.godelUnitInterval f j) = _
    exact OverlapMap.resid_ofFramePrimeBot_linear _
      (P j x) (directUpperOverlapComp P OverlapMap.godelUnitInterval f j)
  · exact iSup_congr fun _ ↦ rfl
  · exact iInf_congr fun _ ↦ rfl
  · refine iSup_congr fun j ↦ ?_
    change (GroupingMap.ofCoframeCoprimeTop I fun _ _ h ↦ max_eq_one_iff.mp h).coResid
      (FuzzyNegation.standard (P j x))
      (directLowerGroupingComp P GroupingMap.godelUnitInterval FuzzyNegation.standard f j) = _
    exact GroupingMap.coResid_ofCoframeCoprimeTop_linear _
      (FuzzyNegation.standard (P j x))
      (directLowerGroupingComp P GroupingMap.godelUnitInterval FuzzyNegation.standard f j)

/-- Specialization of the four inverse $F$-transforms to `L = [0, 1]` with Gödel maps `θ_M, η_M`
and an arbitrary lattice negator `N`. -/
theorem unitInterval_inverse_transforms_godel {X J : Type*}
    (P : LFuzzyPartition I X J) (N : LatticeNegator I) (f : LFuzzySet I X) (x : X)
    [∀ j, Decidable (P j x ≤ directUpperOverlapComp P OverlapMap.godelUnitInterval f j)]
    [∀ j, Decidable (directLowerGroupingComp P GroupingMap.godelUnitInterval N f j ≤ N (P j x))] :
    inverseUpperResid P OverlapMap.godelUnitInterval f x =
        (⨅ j : J, if P j x ≤ directUpperOverlapComp P OverlapMap.godelUnitInterval f j then 1
          else directUpperOverlapComp P OverlapMap.godelUnitInterval f j) ∧
    inverseLowerOverlap P OverlapMap.godelUnitInterval f x =
        (⨆ j : J, P j x ⊓ directLowerResidComp P OverlapMap.godelUnitInterval f j) ∧
    inverseUpperGrouping P GroupingMap.godelUnitInterval N f x =
        (⨅ j : J, N (P j x) ⊔ directUpperCoResidComp P GroupingMap.godelUnitInterval N f j) ∧
    inverseLowerCoResid P GroupingMap.godelUnitInterval N f x =
        (⨆ j : J, if directLowerGroupingComp P GroupingMap.godelUnitInterval N f j ≤ N (P j x)
          then 0 else directLowerGroupingComp P GroupingMap.godelUnitInterval N f j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine iInf_congr fun j ↦ ?_
    change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid
      (P j x) (directUpperOverlapComp P OverlapMap.godelUnitInterval f j) = _
    exact OverlapMap.resid_ofFramePrimeBot_linear _
      (P j x) (directUpperOverlapComp P OverlapMap.godelUnitInterval f j)
  · exact iSup_congr fun _ ↦ rfl
  · exact iInf_congr fun _ ↦ rfl
  · refine iSup_congr fun j ↦ ?_
    change (GroupingMap.ofCoframeCoprimeTop I fun _ _ h ↦ max_eq_one_iff.mp h).coResid
      (N (P j x)) (directLowerGroupingComp P GroupingMap.godelUnitInterval N f j) = _
    exact GroupingMap.coResid_ofCoframeCoprimeTop_linear _
      (N (P j x)) (directLowerGroupingComp P GroupingMap.godelUnitInterval N f j)

/-- Specialization of the four inverse $F$-transforms to `L = [0, 1]` with a continuous
zero-divisor-free triangular norm `T` and a continuous `1`-divisor-free triangular conorm `S`. -/
theorem unitInterval_inverse_transforms_tnorm_snorm {X J : Type*}
    (P : LFuzzyPartition I X J) (T : TNorm)
    (hTcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hTzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0)
    (S : SNorm) (hScont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hSone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1)
    (N : LatticeNegator I) (f : LFuzzySet I X) (x : X) :
    let θ := T.toOverlapMap hTcont hTzero
    let η := S.toGroupingMap hScont hSone
    inverseUpperResid P θ f x = (⨅ j : J, θ.resid (P j x) (directUpperOverlapComp P θ f j)) ∧
    inverseLowerOverlap P θ f x = (⨆ j : J, T (P j x) (directLowerResidComp P θ f j)) ∧
    inverseUpperGrouping P η N f x =
      (⨅ j : J, S (N (P j x)) (directUpperCoResidComp P η N f j)) ∧
    inverseLowerCoResid P η N f x =
      (⨆ j : J, η.coResid (N (P j x)) (directLowerGroupingComp P η N f j)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Remark41

end ExamplesAndRemarks

section ApproximationBounds

variable {L X J : Type*} [CompleteLattice L]

/-- Upper approximation property for `inverseUpperResid`: every $L$-fuzzy set `f` is bounded above
pointwise by `inverseUpperResid P θ f`. -/
theorem le_inverseUpperResid (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) : f ≤ inverseUpperResid P θ f := fun x ↦ by
  rw [inverseUpperResid_apply]
  refine le_iInf fun j ↦ ?_
  calc
    f x ≤ θ.resid (P j x) (θ (P j x) (f x)) := θ.le_resid_apply (P j x) (f x)
    _ ≤ θ.resid (P j x) (directUpperOverlapComp P θ f j) :=
      θ.resid_mono_right (P j x) ((isLeast_directUpperOverlap P θ f j).1 x)

/-- Lower approximation property for `inverseLowerOverlap`: `inverseLowerOverlap P θ f` is bounded
above pointwise by `f`. -/
theorem inverseLowerOverlap_le (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) : inverseLowerOverlap P θ f ≤ f := fun x ↦ by
  rw [inverseLowerOverlap_apply]
  refine iSup_le fun j ↦ ?_
  calc
    θ (P j x) (directLowerResidComp P θ f j)
        ≤ θ (P j x) (θ.resid (P j x) (f x)) :=
          θ.mono_right (P j x) ((isGreatest_directLowerResid P θ f j).1 x)
    _ ≤ f x := θ.apply_resid_le (P j x) (f x)

/-- Upper approximation property for `inverseUpperGrouping`: every $L$-fuzzy set `f` is bounded
above pointwise by `inverseUpperGrouping P η N f`. -/
theorem le_inverseUpperGrouping (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) : f ≤ inverseUpperGrouping P η N f := fun x ↦ by
  rw [inverseUpperGrouping_apply]
  refine le_iInf fun j ↦ ?_
  calc
    f x ≤ η (N (P j x)) (η.coResid (N (P j x)) (f x)) := η.le_apply_coResid (N (P j x)) (f x)
    _ ≤ η (N (P j x)) (directUpperCoResidComp P η N f j) :=
      η.mono_right (N (P j x)) ((isLeast_directUpperCoResid P η N f j).1 x)

/-- Lower approximation property for `inverseLowerCoResid`: `inverseLowerCoResid P η N f` is
bounded above pointwise by `f`. -/
theorem inverseLowerCoResid_le (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) : inverseLowerCoResid P η N f ≤ f := fun x ↦ by
  rw [inverseLowerCoResid_apply]
  refine iSup_le fun j ↦ ?_
  calc
    η.coResid (N (P j x)) (directLowerGroupingComp P η N f j)
        ≤ η.coResid (N (P j x)) (η (N (P j x)) (f x)) :=
          η.coResid_mono_right (N (P j x)) ((isGreatest_directLowerGrouping P η N f j).1 x)
    _ ≤ f x := η.coResid_apply_le (N (P j x)) (f x)

/-- When `η` is an inflation grouping map (`η ⊥ u ≤ u`), `inverseLowerCoResid P η N f x` is
bounded above by `η.coResid ⊥ (f x)`. -/
theorem inverseLowerCoResid_le_coResid_bot_of_isInflation (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hi : η.IsInflation) (N : L → L) (f : LFuzzySet L X) (x : X) :
    inverseLowerCoResid P η N f x ≤ η.coResid ⊥ (f x) :=
  (inverseLowerCoResid_le P η N f x).trans
    ((η.le_apply_coResid ⊥ (f x)).trans (hi (η.coResid ⊥ (f x))))

end ApproximationBounds

section Prop42Counterexample

open unitInterval

/-- The quadratic-square overlap map `θ(a, b) = (a * b)^2` on the unit interval `[0, 1]`. -/
def quadSquareOverlap : OverlapMap I where
  toFun a b := (a * b) ^ 2
  comm' a b := by rw [mul_comm]
  eq_bot_iff' a b := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hr : ((a : ℝ) * (b : ℝ)) * ((a : ℝ) * (b : ℝ)) = 0 := by
        simpa only [sq, Set.Icc.coe_mul, show ((⊥ : I) : ℝ) = 0 from rfl] using
          congrArg Subtype.val h
      rcases mul_eq_zero.mp (mul_self_eq_zero.mp hr) with ha | hb
      · exact Or.inl (Subtype.ext ha)
      · exact Or.inr (Subtype.ext hb)
    · rintro (rfl | rfl) <;> exact Subtype.ext (by simp [sq, show ((⊥ : I) : ℝ) = 0 from rfl])
  eq_top_iff' a b := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hr : ((a : ℝ) * (b : ℝ)) * ((a : ℝ) * (b : ℝ)) = 1 := by
        simpa only [sq, Set.Icc.coe_mul, show ((⊤ : I) : ℝ) = 1 from rfl] using
          congrArg Subtype.val h
      have hab0 : 0 ≤ (a : ℝ) * (b : ℝ) := mul_nonneg a.2.1 b.2.1
      have hprod : (a : ℝ) * (b : ℝ) = 1 := by nlinarith
      have ha1 : (a : ℝ) = 1 := by nlinarith [a.2.1, a.2.2, b.2.1, b.2.2]
      have hb1 : (b : ℝ) = 1 := by nlinarith [a.2.1, a.2.2, b.2.1, b.2.2]
      exact ⟨Subtype.ext ha1, Subtype.ext hb1⟩
    · rintro ⟨rfl, rfl⟩
      exact Subtype.ext (by simp [sq, show ((⊤ : I) : ℝ) = 1 from rfl])
  mono_right' u v w h := by
    have huv : u * v ≤ u * w := mul_le_mul le_rfl h (nonneg _) (nonneg _)
    simpa only [sq] using mul_le_mul huv huv (nonneg _) (nonneg _)
  map_sSup_right' u S := by
    have hcont : Continuous (fun p : I × I ↦ (p.1 * p.2) ^ 2) := by
      simpa only [sq, Function.comp_def, TNorm.product_apply] using
        TNorm.continuous_product.comp (TNorm.continuous_product.prodMk TNorm.continuous_product)
    have hmono : ∀ a : I, Monotone (fun b : I ↦ (a * b) ^ 2) := fun a b c h ↦ by
      have hab : a * b ≤ a * c := mul_le_mul le_rfl h (nonneg _) (nonneg _)
      simpa only [sq] using mul_le_mul hab hab (nonneg _) (nonneg _)
    by_cases hS : S.Nonempty
    · exact (isLeftContinuousSecond_of_continuous hcont).map_sSup hmono u hS
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, sSup_empty]
      exact Subtype.ext (by simp [sq, show ((⊥ : I) : ℝ) = 0 from rfl])
  map_sInf_left' S hS v := by
    have hcont : Continuous (fun p : I × I ↦ (p.1 * p.2) ^ 2) := by
      simpa only [sq, Function.comp_def, TNorm.product_apply] using
        TNorm.continuous_product.comp (TNorm.continuous_product.prodMk TNorm.continuous_product)
    have hmono : ∀ a : I, Monotone (fun b : I ↦ (a * b) ^ 2) := fun a b c h ↦ by
      have hab : a * b ≤ a * c := mul_le_mul le_rfl h (nonneg _) (nonneg _)
      simpa only [sq] using mul_le_mul hab hab (nonneg _) (nonneg _)
    have hcomm (a b : I) : (a * b) ^ 2 = (b * a) ^ 2 := by rw [mul_comm]
    rw [hcomm (sInf S) v]
    have himg : ((fun u ↦ (u * v) ^ 2) '' S) = ((fun u ↦ (v * u) ^ 2) '' S) := by
      ext y; simp only [Set.mem_image]; grind
    rw [himg]
    exact (isRightContinuousSecond_of_continuous hcont).map_sInf hmono v hS

/-- Pointwise evaluation of `quadSquareOverlap`. -/
@[simp, grind =]
lemma quadSquareOverlap_apply (a b : I) : quadSquareOverlap a b = (a * b) ^ 2 := rfl

/-- The dual grouping map `η(a, b) = 1 - ((1 - a) * (1 - b))^2` on `[0, 1]` induced by
`quadSquareOverlap` and the standard involutive negator `1 - x`. -/
noncomputable def quadSquareGrouping : GroupingMap I :=
  quadSquareOverlap.dualGrouping FuzzyNegation.standard.toLatticeNegator
    isInvolutive_standard_toLatticeNegator

/-- Pointwise evaluation of `quadSquareGrouping`. -/
@[simp]
lemma quadSquareGrouping_apply (a b : I) :
    quadSquareGrouping a b = σ ((σ a * σ b) ^ 2) := rfl

private lemma coe_quadSquareGrouping_bot (w : I) :
    (quadSquareGrouping ⊥ w : ℝ) = 1 - (1 - (w : ℝ)) ^ 2 := by
  rw [quadSquareGrouping_apply]
  simp only [sq, Set.Icc.coe_mul, coe_symm_eq, show ((⊥ : I) : ℝ) = 0 from rfl]
  ring

/-- Explicit evaluation `quadSquareGrouping.coResid ⊥ (3/4) = 1/2`. -/
theorem quadSquareGrouping_coResid_bot_threeQuarters :
    quadSquareGrouping.coResid ⊥ threeQuartersUnitInterval = halfUnitInterval := by
  refine le_antisymm ?_ ?_
  · rw [← quadSquareGrouping.le_apply_iff_coResid_le, ← Subtype.coe_le_coe,
      coe_threeQuartersUnitInterval, coe_quadSquareGrouping_bot, coe_halfUnitInterval]
    norm_num
  · rw [quadSquareGrouping.coResid_apply]
    refine le_sInf fun w hw ↦ ?_
    change threeQuartersUnitInterval ≤ quadSquareGrouping ⊥ w at hw
    rw [← Subtype.coe_le_coe, coe_threeQuartersUnitInterval, coe_quadSquareGrouping_bot] at hw
    rw [← Subtype.coe_le_coe, coe_halfUnitInterval]
    nlinarith [w.2.2]

/-- Explicit evaluation of `inverseLowerCoResid` for `quadSquareGrouping` on `f ≡ 3/4`:
the inverse lower transform evaluates to `3/4`. -/
theorem inverseLowerCoResid_quadSquareGrouping_threeQuarters :
    inverseLowerCoResid (LFuzzyPartition.trivialPartition Unit) quadSquareGrouping
      FuzzyNegation.standard (LFuzzySet.const threeQuartersUnitInterval) () =
      threeQuartersUnitInterval := by
  let P : LFuzzyPartition I Unit Unit := LFuzzyPartition.trivialPartition Unit
  let f : LFuzzySet I Unit := LFuzzySet.const threeQuartersUnitInterval
  have hdl : directLowerGroupingComp P quadSquareGrouping FuzzyNegation.standard f () =
      quadSquareGrouping ⊥ threeQuartersUnitInterval :=
    directLowerGrouping_const P quadSquareGrouping FuzzyNegation.standard.toLatticeNegator
      threeQuartersUnitInterval ()
  refine le_antisymm (inverseLowerCoResid_le P quadSquareGrouping FuzzyNegation.standard f ()) ?_
  rw [inverseLowerCoResid_apply]
  refine le_iSup_of_le () ?_
  have hP : FuzzyNegation.standard (P () ()) = ⊥ := FuzzyNegation.standard.map_one
  rw [hP, hdl, quadSquareGrouping.coResid_apply]
  refine le_sInf fun w hw ↦ ?_
  change quadSquareGrouping ⊥ threeQuartersUnitInterval ≤ quadSquareGrouping ⊥ w at hw
  rw [← Subtype.coe_le_coe, coe_quadSquareGrouping_bot, coe_quadSquareGrouping_bot,
    coe_threeQuartersUnitInterval] at hw
  rw [← Subtype.coe_le_coe, coe_threeQuartersUnitInterval]
  nlinarith [w.2.2]

/-- Without an inflation assumption on the grouping map, `inverseLowerCoResid P η N f x` need not
be bounded above by `η.coResid ⊥ (f x)`: on `X = Unit` with `quadSquareOverlap`, its dual grouping
map `quadSquareGrouping` with respect to the involutive standard negator
`FuzzyNegation.standard.toLatticeNegator`, and `f ≡ 3/4`, all standing Section 3/4 hypotheses hold
while the left-hand side equals `3/4` and `quadSquareGrouping.coResid ⊥ (f ()) = 1/2`, so neither
`≤` nor `=` holds. -/
theorem not_prop42_ii_literal :
    let P : LFuzzyPartition I Unit Unit := LFuzzyPartition.trivialPartition Unit
    let f : LFuzzySet I Unit := LFuzzySet.const threeQuartersUnitInterval
    FuzzyNegation.standard.toLatticeNegator.IsInvolutive ∧
    IsDualOverlapGrouping quadSquareOverlap quadSquareGrouping
      FuzzyNegation.standard.toLatticeNegator ∧
    ¬ (inverseLowerCoResid P quadSquareGrouping FuzzyNegation.standard f () ≤
      quadSquareGrouping.coResid ⊥ (f ())) ∧
    inverseLowerCoResid P quadSquareGrouping FuzzyNegation.standard f () ≠
      quadSquareGrouping.coResid ⊥ (f ()) := by
  intro P f
  have hN : FuzzyNegation.standard.toLatticeNegator.IsInvolutive :=
    isInvolutive_standard_toLatticeNegator
  have hd : IsDualOverlapGrouping quadSquareOverlap quadSquareGrouping
      FuzzyNegation.standard.toLatticeNegator :=
    quadSquareOverlap.isDualOverlapGrouping_dualGrouping FuzzyNegation.standard.toLatticeNegator hN
  have hlhs : inverseLowerCoResid P quadSquareGrouping FuzzyNegation.standard f () =
      threeQuartersUnitInterval := inverseLowerCoResid_quadSquareGrouping_threeQuarters
  have hrhs : quadSquareGrouping.coResid ⊥ (f ()) = halfUnitInterval :=
    quadSquareGrouping_coResid_bot_threeQuarters
  rw [hlhs, hrhs]
  refine ⟨hN, hd, fun hle ↦ ?_, fun heq ↦ ?_⟩
  · rw [← Subtype.coe_le_coe, coe_threeQuartersUnitInterval, coe_halfUnitInterval] at hle
    norm_num at hle
  · have hv : (threeQuartersUnitInterval : ℝ) = (halfUnitInterval : ℝ) := congrArg Subtype.val heq
    rw [coe_threeQuartersUnitInterval, coe_halfUnitInterval] at hv
    norm_num at hv

end Prop42Counterexample

section DirectOfInverseAndIdempotence

variable {L X J : Type*} [CompleteLattice L]

/-- Applying `directUpperOverlapComp` to `inverseUpperResid P θ f` recovers
`directUpperOverlapComp P θ f`. -/
theorem directUpperOverlap_inverseUpperResid (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ (inverseUpperResid P θ f) j =
      directUpperOverlapComp P θ f j := by
  refine le_antisymm ?_ (directUpperOverlap_mono P θ j (le_inverseUpperResid P θ f))
  rw [directUpperOverlapComp_def]
  refine iSup_le fun x ↦ ?_
  calc
    θ (P j x) (inverseUpperResid P θ f x)
        ≤ θ (P j x) (θ.resid (P j x) (directUpperOverlapComp P θ f j)) :=
          θ.mono_right (P j x) (iInf_le _ j)
    _ ≤ directUpperOverlapComp P θ f j :=
          θ.apply_resid_le (P j x) (directUpperOverlapComp P θ f j)

/-- Applying `directLowerResidComp` to `inverseLowerOverlap P θ f` recovers
`directLowerResidComp P θ f`. -/
theorem directLowerResid_inverseLowerOverlap (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ (inverseLowerOverlap P θ f) j =
      directLowerResidComp P θ f j := by
  refine le_antisymm (directLowerResid_mono P θ j (inverseLowerOverlap_le P θ f)) ?_
  rw [directLowerResidComp_def]
  refine le_iInf fun x ↦ ?_
  calc
    directLowerResidComp P θ f j
        ≤ θ.resid (P j x) (θ (P j x) (directLowerResidComp P θ f j)) :=
          θ.le_resid_apply (P j x) (directLowerResidComp P θ f j)
    _ ≤ θ.resid (P j x) (inverseLowerOverlap P θ f x) :=
          θ.resid_mono_right (P j x)
            (le_iSup (fun k ↦ θ (P k x) (directLowerResidComp P θ f k)) j)

/-- Idempotence of the inverse upper residual $F$-transform `inverseUpperResid`. -/
theorem inverseUpperResid_idem (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) :
    inverseUpperResid P θ (inverseUpperResid P θ f) = inverseUpperResid P θ f := by
  ext x
  simp only [inverseUpperResid_apply, directUpperOverlap_inverseUpperResid]

/-- Idempotence of the inverse lower overlap $F$-transform `inverseLowerOverlap`. -/
theorem inverseLowerOverlap_idem (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) :
    inverseLowerOverlap P θ (inverseLowerOverlap P θ f) = inverseLowerOverlap P θ f := by
  ext x
  simp only [inverseLowerOverlap_apply, directLowerResid_inverseLowerOverlap]

/-- Applying `directUpperCoResidComp` to `inverseUpperGrouping P η N f` recovers
`directUpperCoResidComp P η N f`. -/
theorem directUpperCoResid_inverseUpperGrouping (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : L → L) (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N (inverseUpperGrouping P η N f) j =
      directUpperCoResidComp P η N f j := by
  refine le_antisymm ?_ (directUpperCoResid_mono P η N j (le_inverseUpperGrouping P η N f))
  rw [directUpperCoResidComp_def]
  refine iSup_le fun x ↦ ?_
  calc
    η.coResid (N (P j x)) (inverseUpperGrouping P η N f x)
        ≤ η.coResid (N (P j x)) (η (N (P j x)) (directUpperCoResidComp P η N f j)) :=
          η.coResid_mono_right (N (P j x)) (iInf_le _ j)
    _ ≤ directUpperCoResidComp P η N f j :=
          η.coResid_apply_le (N (P j x)) (directUpperCoResidComp P η N f j)

/-- Applying `directLowerGroupingComp` to `inverseLowerCoResid P η N f` recovers
`directLowerGroupingComp P η N f`. -/
theorem directLowerGrouping_inverseLowerCoResid (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : L → L) (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N (inverseLowerCoResid P η N f) j =
      directLowerGroupingComp P η N f j := by
  refine le_antisymm (directLowerGrouping_mono P η N j (inverseLowerCoResid_le P η N f)) ?_
  rw [directLowerGroupingComp_def]
  refine le_iInf fun x ↦ ?_
  calc
    directLowerGroupingComp P η N f j
        ≤ η (N (P j x)) (η.coResid (N (P j x)) (directLowerGroupingComp P η N f j)) :=
          η.le_apply_coResid (N (P j x)) (directLowerGroupingComp P η N f j)
    _ ≤ η (N (P j x)) (inverseLowerCoResid P η N f x) :=
          η.mono_right (N (P j x))
            (le_iSup (fun k ↦ η.coResid (N (P k x)) (directLowerGroupingComp P η N f k)) j)

/-- Idempotence of the inverse upper grouping $F$-transform `inverseUpperGrouping`. -/
theorem inverseUpperGrouping_idem (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) :
    inverseUpperGrouping P η N (inverseUpperGrouping P η N f) = inverseUpperGrouping P η N f := by
  ext x
  simp only [inverseUpperGrouping_apply, directUpperCoResid_inverseUpperGrouping]

/-- Idempotence of the inverse lower co-residual $F$-transform `inverseLowerCoResid`. -/
theorem inverseLowerCoResid_idem (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) :
    inverseLowerCoResid P η N (inverseLowerCoResid P η N f) = inverseLowerCoResid P η N f := by
  ext x
  simp only [inverseLowerCoResid_apply, directLowerGrouping_inverseLowerCoResid]

end DirectOfInverseAndIdempotence

end Papers.arxiv_2301_12894
