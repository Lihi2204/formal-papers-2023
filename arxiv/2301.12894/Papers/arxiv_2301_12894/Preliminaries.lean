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

public import Papers.arxiv_2301_12894.Prerequisites.Logic.ManyValued.LatticeResidual

import Mathlib.Tactic.FinCases

/-!
# Preliminaries on Overlap Maps, Grouping Maps, and Implicators

This module formalizes the Section 2 recalls, examples, and counterexamples of Tripathi, Tiwari,
and Mahato, *F-transforms determined by overlap and grouping maps over a complete lattice*
(`arXiv:2301.12894`), inside `namespace Papers.arxiv_2301_12894`, building on
`PaperLib.Logic.ManyValued.LatticeOverlap` and `PaperLib.Logic.ManyValued.LatticeResidual`:

- Section 2 recalls: 1-to-1 transparent recalls of Example 2.1(i)–(ii), Lemmas 2.1–2.3, and the
  dual properties of co-residual implicators `I_η`.
- Example 2.1: continuous triangular norms without nontrivial zero divisors (`tnorm_toOverlapMap`)
  and frame meet on frames with prime bottom (`framePrimeBot_toOverlapMap`).
- Example 2.2: continuous triangular conorms without nontrivial `1`-divisors (`GroupingMap`), a
  counterexample (`SNorm.lukasiewicz`) showing `0`-divisor-freeness alone is insufficient for a
  grouping map, and a five-element finite distributive frame `FiveElemPrimeBot` with prime bottom
  where `u ⊔ v` fails to be a grouping map (requiring coframe + co-prime top), bundled in
  `exists_frame_primeBot_sup_not_isGroupingMap`.
- Example 2.3: explicit piecewise formulas for the Gödel residual implicator (`I_{θ_M}`) and
  co-residual implicator (`I_{η_M}`) on `[0, 1]`, together with a counterexample refuting the
  literal piecewise formula printed in Example 2.3(ii) of the preprint.

## Main declarations

- Section 2 recalls (`section Section2Recalls`): `tnorm_toOverlapMap`,
  `framePrimeBot_toOverlapMap`, `overlap_resid_adjoint`, `grouping_coResid_adjoint`,
  `resid_boundary_values`, `resid_anti_left_mono_right`, `isOP_and_isNP_resid_iff`,
  `isIP_resid_iff`, `isEP_resid_iff`, `resid_adjoint_bounds_and_bot`,
  `resid_iInf_and_iSup_left`, `iSup_resid_right_le`, `isEP_iff_resid_apply_eq_resid_resid`,
  `dual_resid_coResid`, `coResid_boundary_values`, `coResid_anti_left_mono_right`,
  `isOP_and_isNP_coResid_iff`, `isIP_coResid_iff`, `isEP_coResid_iff`,
  `coResid_adjoint_bounds_and_top`, `coResid_iSup_and_iInf_left`, `coResid_iInf_right_le`,
  `isEP_iff_coResid_apply_eq_coResid_coResid`.
- `FiveElemPrimeBot`: five-element finite distributive lattice with prime bottom `⊥` whose top is
  not co-prime (`FiveElemPrimeBot.prime_bot`, `FiveElemPrimeBot.not_isGroupingMap_sup`,
  `exists_frame_primeBot_sup_not_isGroupingMap`).
- `not_isGroupingMap_lukasiewicz`, `exists_continuous_snorm_no_zero_divisors_not_isGroupingMap`:
  the Łukasiewicz s-norm has no nontrivial zero divisors yet fails `IsGroupingMap` at `(1/2, 1/2)`.
- `godelUnitInterval_resid_eq`, `godelUnitInterval_coResid_eq`,
  `not_godelUnitInterval_coResid_eq_literal_ex23`: closed-form formulas on `[0, 1]` and
  counterexample to the printed Example 2.3(ii) branch condition.

## Source correspondence

From `main.tex` (Section 2):

- Definitions 2.1–2.5: imported from
  `PaperLib.Logic.ManyValued.{LatticeOverlap,LatticeResidual}`.
- Example 2.1: `tnorm_toOverlapMap`, `framePrimeBot_toOverlapMap`.
- Lemma 2.1: `overlap_resid_adjoint`, `grouping_coResid_adjoint`.
- Lemma 2.2(i)–(v): `resid_boundary_values`, `resid_anti_left_mono_right`,
  `isOP_and_isNP_resid_iff`, `isIP_resid_iff`, `isEP_resid_iff`.
- Lemma 2.3(i)–(iv): `resid_adjoint_bounds_and_bot`, `resid_iInf_and_iSup_left`,
  `iSup_resid_right_le`, `isEP_iff_resid_apply_eq_resid_resid`.
- Dual properties of `I_η` (lines 159–171): `dual_resid_coResid`, `coResid_boundary_values`,
  `coResid_anti_left_mono_right`, `isOP_and_isNP_coResid_iff`, `isIP_coResid_iff`,
  `isEP_coResid_iff`, `coResid_adjoint_bounds_and_top`, `coResid_iSup_and_iInf_left`,
  `coResid_iInf_right_le`, `isEP_iff_coResid_apply_eq_coResid_coResid`.
- Example 2.2: `SNorm.toGroupingMap`, `not_isGroupingMap_lukasiewicz`,
  `exists_continuous_snorm_no_zero_divisors_not_isGroupingMap`, `FiveElemPrimeBot`,
  `FiveElemPrimeBot.prime_bot`, `FiveElemPrimeBot.not_isGroupingMap_sup`,
  `exists_frame_primeBot_sup_not_isGroupingMap`, `GroupingMap.ofCoframeCoprimeTop`.
- Example 2.3: `godelUnitInterval_resid_eq`, `godelUnitInterval_coResid_eq`,
  `not_godelUnitInterval_coResid_eq_literal_ex23`.

## Formalization Notes

- Example 2.2(i) describes t-conorms "with no nontrivial zero divisors"; grouping axiom (iii)
  (`η(u, v) = 1 ↔ u = 1 ∨ v = 1`) requires no nontrivial `1`-divisors (`SNorm.lukasiewicz` has no
  nontrivial zero divisors yet `S_L(1/2, 1/2) = 1`).
- Example 2.2(ii) asserts `u ∨ v` is a grouping map on any frame with prime `0`; `FiveElemPrimeBot`
  is a finite distributive lattice (hence a frame) with prime `0` where `a ⊔ b = ⊤` for non-top
  elements `a, b` (repaired on coframes with co-prime `⊤` via `GroupingMap.ofCoframeCoprimeTop`).
- Example 2.3(ii) writes `I_{η_M}(u, v) = 0` if `u ≤ v` and `u` otherwise; the true formula is
  `0` if `v ≤ u` and `v` otherwise (`godelUnitInterval_coResid_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12894

open unitInterval

section Section2Recalls

/-- Every continuous triangular norm with no nontrivial zero divisors determines an overlap map on
the unit interval `[0, 1]`. -/
abbrev tnorm_toOverlapMap (T : TNorm) (hcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0) : OverlapMap I :=
  T.toOverlapMap hcont hzero

/-- Binary meet on a frame with prime bottom element `⊥` determines an overlap map. -/
abbrev framePrimeBot_toOverlapMap (L : Type*) [Order.Frame L]
    (hprime : ∀ u v : L, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥) : OverlapMap L :=
  OverlapMap.ofFramePrimeBot L hprime

/-- Residuation adjunction between an overlap map `θ` and its residual implicator `θ.resid`. -/
theorem overlap_resid_adjoint {L : Type*} [CompleteLattice L] (θ : OverlapMap L) (u v w : L) :
    θ u w ≤ v ↔ w ≤ θ.resid u v :=
  θ.apply_le_iff_le_resid u v w

/-- Co-residuation adjunction between a grouping map `η` and its co-residual implicator
`η.coResid`. -/
theorem grouping_coResid_adjoint {L : Type*} [CompleteLattice L] (η : GroupingMap L) (u v w : L) :
    v ≤ η u w ↔ η.coResid u v ≤ w :=
  η.le_apply_iff_coResid_le u v w

/-- Boundary values of the residual implicator `θ.resid` at `⊥` and `⊤`. -/
theorem resid_boundary_values {L : Type*} [CompleteLattice L] (θ : OverlapMap L) :
    θ.resid ⊥ ⊥ = ⊤ ∧ θ.resid ⊤ ⊤ = ⊤ ∧ θ.resid ⊤ ⊥ = ⊥ :=
  ⟨θ.resid_bot_bot, θ.resid_top_top, θ.resid_top_bot⟩

/-- The residual implicator `θ.resid` is antitone in its first argument and monotone in its second
argument. -/
theorem resid_anti_left_mono_right {L : Type*} [CompleteLattice L] (θ : OverlapMap L)
    {u v : L} (h : u ≤ v) (w : L) :
    θ.resid v w ≤ θ.resid u w ∧ θ.resid w u ≤ θ.resid w v :=
  ⟨θ.resid_anti_left h w, θ.resid_mono_right w h⟩

/-- The ordering property and neutrality property of `θ.resid` are each equivalent to `⊤` being a
neutral element of `θ`. -/
theorem isOP_and_isNP_resid_iff {L : Type*} [CompleteLattice L] (θ : OverlapMap L) :
    ((∀ u v, u ≤ v ↔ θ.resid u v = ⊤) ↔ θ.HasNeutralOne) ∧
    ((∀ u, θ.resid ⊤ u = u) ↔ θ.HasNeutralOne) :=
  ⟨θ.isOP_resid_iff, θ.isNP_resid_iff⟩

/-- The identity principle for `θ.resid` is equivalent to `θ` being a deflation overlap map. -/
theorem isIP_resid_iff {L : Type*} [CompleteLattice L] (θ : OverlapMap L) :
    (∀ u, θ.resid u u = ⊤) ↔ θ.IsDeflation :=
  θ.isIP_resid_iff

/-- The exchange principle for `θ.resid` is equivalent to `θ` being an exchange-principle overlap
map. -/
theorem isEP_resid_iff {L : Type*} [CompleteLattice L] (θ : OverlapMap L) :
    (∀ u v w, θ.resid u (θ.resid v w) = θ.resid v (θ.resid u w)) ↔ θ.IsEP :=
  θ.isEP_resid_iff

/-- Adjunction unit/counit inequalities and bottom exportation identity for `θ.resid`. -/
theorem resid_adjoint_bounds_and_bot {L : Type*} [CompleteLattice L] (θ : OverlapMap L) (u v : L) :
    θ u (θ.resid u v) ≤ v ∧ v ≤ θ.resid u (θ u v) ∧
    θ.resid (θ u v) ⊥ = θ.resid u (θ.resid v ⊥) :=
  ⟨θ.apply_resid_le u v, θ.le_resid_apply u v, θ.resid_apply_bot u v⟩

/-- `θ.resid` preserves arbitrary infima in its second argument and turns arbitrary suprema in its
first argument into infima. -/
theorem resid_iInf_and_iSup_left {L : Type*} [CompleteLattice L] (θ : OverlapMap L)
    {ι : Sort*} (u v : L) (us vs : ι → L) :
    θ.resid u (⨅ i, vs i) = (⨅ i, θ.resid u (vs i)) ∧
    θ.resid (⨆ i, us i) v = (⨅ i, θ.resid (us i) v) :=
  ⟨θ.resid_iInf_right u vs, θ.iSup_resid_left us v⟩

/-- Supremum of `θ.resid u (v i)` is bounded above by `θ.resid u (⨆ i, v i)`. -/
theorem iSup_resid_right_le {L : Type*} [CompleteLattice L] (θ : OverlapMap L)
    (u : L) {ι : Sort*} (v : ι → L) :
    (⨆ i, θ.resid u (v i)) ≤ θ.resid u (⨆ i, v i) :=
  θ.iSup_resid_right_le u v

/-- The exchange principle for `θ` is equivalent to the exportation law for `θ.resid`. -/
theorem isEP_iff_resid_apply_eq_resid_resid {L : Type*} [CompleteLattice L] (θ : OverlapMap L) :
    θ.IsEP ↔ ∀ u v w, θ.resid (θ u v) w = θ.resid u (θ.resid v w) :=
  θ.resid_apply_eq_resid_resid_iff

/-- Duality between `θ.resid` and `η.coResid` with respect to an involutive lattice negator. -/
theorem dual_resid_coResid {L : Type*} [CompleteLattice L] {θ : OverlapMap L}
    {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (u v : L) :
    η.coResid (N u) (N v) = N (θ.resid u v) ∧
    θ.resid (N u) (N v) = N (η.coResid u v) :=
  ⟨hd.coResid_neg hN u v, hd.resid_neg hN u v⟩

/-- Boundary values of the co-residual implicator `η.coResid` at `⊥` and `⊤`. -/
theorem coResid_boundary_values {L : Type*} [CompleteLattice L] (η : GroupingMap L) :
    η.coResid ⊥ ⊥ = ⊥ ∧ η.coResid ⊤ ⊤ = ⊥ ∧ η.coResid ⊥ ⊤ = ⊤ :=
  ⟨η.coResid_bot_bot, η.coResid_top_top, η.coResid_bot_top⟩

/-- The co-residual implicator `η.coResid` is antitone in its first argument and monotone in its
second argument. -/
theorem coResid_anti_left_mono_right {L : Type*} [CompleteLattice L] (η : GroupingMap L)
    {u v : L} (h : u ≤ v) (w : L) :
    η.coResid v w ≤ η.coResid u w ∧ η.coResid w u ≤ η.coResid w v :=
  ⟨η.coResid_anti_left h w, η.coResid_mono_right w h⟩

/-- The ordering property and neutrality property of `η.coResid` are each equivalent to `⊥` being a
neutral element of `η`. -/
theorem isOP_and_isNP_coResid_iff {L : Type*} [CompleteLattice L] (η : GroupingMap L) :
    ((∀ u v, v ≤ u ↔ η.coResid u v = ⊥) ↔ η.HasNeutralZero) ∧
    ((∀ u, η.coResid ⊥ u = u) ↔ η.HasNeutralZero) :=
  ⟨η.isOP_coResid_iff, η.isNP_coResid_iff⟩

/-- The identity principle for `η.coResid` is equivalent to `η` being a deflation grouping map. -/
theorem isIP_coResid_iff {L : Type*} [CompleteLattice L] (η : GroupingMap L) :
    (∀ u, η.coResid u u = ⊥) ↔ η.IsDeflation :=
  η.isIP_coResid_iff

/-- The exchange principle for `η.coResid` is equivalent to `η` being an exchange-principle
grouping map. -/
theorem isEP_coResid_iff {L : Type*} [CompleteLattice L] (η : GroupingMap L) :
    (∀ u v w, η.coResid u (η.coResid v w) = η.coResid v (η.coResid u w)) ↔ η.IsEP :=
  η.isEP_coResid_iff

/-- Co-adjunction unit/counit inequalities and top exportation identity for `η.coResid`. -/
theorem coResid_adjoint_bounds_and_top {L : Type*} [CompleteLattice L] (η : GroupingMap L)
    (u v : L) :
    v ≤ η u (η.coResid u v) ∧ η.coResid u (η u v) ≤ v ∧
    η.coResid (η u v) ⊤ = η.coResid u (η.coResid v ⊤) :=
  ⟨η.le_apply_coResid u v, η.coResid_apply_le u v, η.coResid_apply_top u v⟩

/-- `η.coResid` preserves arbitrary suprema in its second argument and turns arbitrary infima in its
first argument into suprema. -/
theorem coResid_iSup_and_iInf_left {L : Type*} [CompleteLattice L] (η : GroupingMap L)
    {ι : Sort*} (u v : L) (us vs : ι → L) :
    η.coResid u (⨆ i, vs i) = (⨆ i, η.coResid u (vs i)) ∧
    η.coResid (⨅ i, us i) v = (⨆ i, η.coResid (us i) v) :=
  ⟨η.coResid_iSup_right u vs, η.iInf_coResid_left us v⟩

/-- `η.coResid u (⨅ i, v i)` is bounded above by the infimum of `η.coResid u (v i)`. -/
theorem coResid_iInf_right_le {L : Type*} [CompleteLattice L] (η : GroupingMap L)
    (u : L) {ι : Sort*} (v : ι → L) :
    η.coResid u (⨅ i, v i) ≤ ⨅ i, η.coResid u (v i) :=
  η.coResid_iInf_right_le u v

/-- The exchange principle for `η` is equivalent to the exportation law for `η.coResid`. -/
theorem isEP_iff_coResid_apply_eq_coResid_coResid {L : Type*} [CompleteLattice L]
    (η : GroupingMap L) :
    η.IsEP ↔ ∀ u v w, η.coResid (η u v) w = η.coResid u (η.coResid v w) :=
  η.coResid_apply_eq_coResid_coResid_iff

end Section2Recalls

section Example22

/-- The Łukasiewicz s-norm has no nontrivial zero divisors (`S_L(x, y) = 0 ↔ x = 0 ∧ y = 0`)
yet fails `IsGroupingMap` because `S_L(1/2, 1/2) = 1`. -/
theorem not_isGroupingMap_lukasiewicz :
    ¬ IsGroupingMap (SNorm.lukasiewicz : I → I → I) := by
  intro h
  have heq : SNorm.lukasiewicz halfUnitInterval halfUnitInterval = ⊤ := by
    apply Subtype.ext
    rw [SNorm.coe_lukasiewicz, coe_halfUnitInterval]
    change min 1 ((1 / 2 : ℝ) + 1 / 2) = (1 : ℝ)
    norm_num
  rcases (h.2.2.1 halfUnitInterval halfUnitInterval).mp heq with h1 | h1
  · exact halfUnitInterval_ne_one h1
  · exact halfUnitInterval_ne_one h1

/-- There exists a continuous triangular conorm (`SNorm.lukasiewicz`) with no nontrivial zero
divisors that fails `IsGroupingMap`. -/
theorem exists_continuous_snorm_no_zero_divisors_not_isGroupingMap :
    ∃ S : SNorm, Continuous (fun p : I × I ↦ S p.1 p.2) ∧
      (∀ x y : I, S x y = 0 → x = 0 ∨ y = 0) ∧ ¬ IsGroupingMap (S : I → I → I) :=
  ⟨SNorm.lukasiewicz, SNorm.continuous_lukasiewicz,
    fun _ _ h ↦ Or.inl (SNorm.lukasiewicz.eq_zero_iff.mp h).1,
    not_isGroupingMap_lukasiewicz⟩

/-- Five-element finite distributive lattice `{bot < e0 < {a, b} < top}` obtained by adjoining a
new bottom element below the four-element Boolean algebra `Fin 2 → Bool`. -/
inductive FiveElemPrimeBot : Type
  | bot
  | e0
  | a
  | b
  | top
  deriving DecidableEq

namespace FiveElemPrimeBot

/-- Finite enumeration of `FiveElemPrimeBot`. -/
instance instFintype : Fintype FiveElemPrimeBot where
  elems := {.bot, .e0, .a, .b, .top}
  complete x := by cases x <;> simp

/-- Decidable order predicate on `FiveElemPrimeBot`. -/
def leRel (x y : FiveElemPrimeBot) : Bool :=
  match x, y with
  | .bot, _ => true
  | _, .top => true
  | .e0, .e0 => true
  | .e0, .a => true
  | .e0, .b => true
  | .a, .a => true
  | .b, .b => true
  | _, _ => false

/-- Binary join on `FiveElemPrimeBot`. -/
def supOp (x y : FiveElemPrimeBot) : FiveElemPrimeBot :=
  match x, y with
  | .bot, z => z
  | z, .bot => z
  | .top, _ => .top
  | _, .top => .top
  | .e0, z => z
  | z, .e0 => z
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .top
  | .b, .a => .top

/-- Binary meet on `FiveElemPrimeBot`. -/
def infOp (x y : FiveElemPrimeBot) : FiveElemPrimeBot :=
  match x, y with
  | .top, z => z
  | z, .top => z
  | .bot, _ => .bot
  | _, .bot => .bot
  | .e0, _ => .e0
  | _, .e0 => .e0
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .e0
  | .b, .a => .e0

/-- Complete supremum on `FiveElemPrimeBot`. -/
noncomputable def sSupOp (S : Set FiveElemPrimeBot) : FiveElemPrimeBot := by
  classical exact
    if .top ∈ S then .top
    else if .a ∈ S then (if .b ∈ S then .top else .a)
    else if .b ∈ S then .b
    else if .e0 ∈ S then .e0
    else .bot

/-- Complete infimum on `FiveElemPrimeBot`. -/
noncomputable def sInfOp (S : Set FiveElemPrimeBot) : FiveElemPrimeBot := by
  classical exact
    if .bot ∈ S then .bot
    else if .e0 ∈ S then .e0
    else if .a ∈ S then (if .b ∈ S then .e0 else .a)
    else if .b ∈ S then .b
    else .top

/-- Bounded distributive lattice structure on `FiveElemPrimeBot`. -/
instance instDistribLattice : DistribLattice FiveElemPrimeBot where
  le x y := leRel x y = true
  lt x y := leRel x y = true ∧ ¬ leRel y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `FiveElemPrimeBot`. -/
instance instDecidableLE : DecidableRel (· ≤ · : FiveElemPrimeBot → FiveElemPrimeBot → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

/-- Complete lattice structure on `FiveElemPrimeBot`. -/
noncomputable instance instCompleteLattice : CompleteLattice FiveElemPrimeBot where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide
  sSup := sSupOp
  isLUB_sSup S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · dsimp only [sSupOp]; split_ifs <;> cases x <;> first | contradiction | decide
    · dsimp only [sSupOp]; split_ifs with ht ha hb hb2 he0
      · exact hz ht
      · exact le_trans (by cases z <;> decide) (sup_le (hz ha) (hz hb))
      · exact hz ha
      · exact hz hb2
      · exact hz he0
      · cases z <;> decide
  sInf := sInfOp
  isGLB_sInf S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · dsimp only [sInfOp]; split_ifs <;> cases x <;> first | contradiction | decide
    · dsimp only [sInfOp]; split_ifs with hb he0 ha hb2 hb3
      · exact hz hb
      · exact hz he0
      · exact le_trans (le_inf (hz ha) (hz hb2)) (by cases z <;> decide)
      · exact hz ha
      · exact hz hb3
      · cases z <;> decide

/-- `FiveElemPrimeBot` is a frame (since it is a finite distributive lattice). -/
noncomputable instance instFrame : Order.Frame FiveElemPrimeBot :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun u s ↦ by
        classical
        refine Set.Finite.induction_on s (Set.toFinite s)
          (motive := fun s _ ↦ u ⊓ sSup s ≤ ⨆ y ∈ s, u ⊓ y) ?_ ?_
        · simp
        · intro x t _ _ ih
          rw [sSup_insert, inf_sup_left]
          refine sup_le ?_ (ih.trans (iSup_le fun y ↦ iSup_le fun hy ↦ ?_))
          · exact le_biSup (fun y ↦ u ⊓ y) (Set.mem_insert x t)
          · exact le_biSup (fun y ↦ u ⊓ y) (Set.mem_insert_of_mem x hy) }

/-- `FiveElemPrimeBot` has prime bottom element `⊥`: `u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥`. -/
theorem prime_bot : ∀ u v : FiveElemPrimeBot, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥ := by
  intro u v h
  cases u <;> cases v <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-- Binary join on the frame `FiveElemPrimeBot` (which has prime bottom `⊥`) fails `IsGroupingMap`,
since `a ⊔ b = ⊤` while `a ≠ ⊤` and `b ≠ ⊤`. -/
theorem not_isGroupingMap_sup :
    ¬ IsGroupingMap (fun u v : FiveElemPrimeBot ↦ u ⊔ v) := by
  intro h
  have htop : FiveElemPrimeBot.a ⊔ FiveElemPrimeBot.b = ⊤ := rfl
  rcases (h.2.2.1 FiveElemPrimeBot.a FiveElemPrimeBot.b).mp htop with ha | hb
  · cases ha
  · cases hb

end FiveElemPrimeBot

/-- There exists a frame (`FiveElemPrimeBot`) with prime bottom element `⊥` whose binary join
fails `IsGroupingMap`. -/
theorem exists_frame_primeBot_sup_not_isGroupingMap :
    ∃ (L : Type) (_ : Order.Frame L),
      (∀ u v : L, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥) ∧
      ¬ IsGroupingMap (fun u v : L ↦ u ⊔ v) :=
  ⟨FiveElemPrimeBot, FiveElemPrimeBot.instFrame,
    FiveElemPrimeBot.prime_bot, FiveElemPrimeBot.not_isGroupingMap_sup⟩

end Example22

section Example23

/-- Closed-form formula for the Gödel residual implicator on `[0, 1]`:
`OverlapMap.godelUnitInterval.resid u v = 1` if `u ≤ v`, and `v` otherwise. -/
theorem godelUnitInterval_resid_eq (u v : I) [Decidable (u ≤ v)] :
    OverlapMap.godelUnitInterval.resid u v = if u ≤ v then 1 else v := by
  change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid u v = _
  exact OverlapMap.resid_ofFramePrimeBot_linear _ u v

/-- Closed-form formula for the Gödel co-residual implicator on `[0, 1]`:
`GroupingMap.godelUnitInterval.coResid u v = 0` if `v ≤ u`, and `v` otherwise. -/
theorem godelUnitInterval_coResid_eq (u v : I) [Decidable (v ≤ u)] :
    GroupingMap.godelUnitInterval.coResid u v = if v ≤ u then 0 else v := by
  change (GroupingMap.ofCoframeCoprimeTop I fun _ _ h ↦ max_eq_one_iff.mp h).coResid u v = _
  exact GroupingMap.coResid_ofCoframeCoprimeTop_linear _ u v

/-- The Gödel co-residual implicator on `[0, 1]` does not equal `if u ≤ v then 0 else u` for all
`u, v : I`, since `GroupingMap.godelUnitInterval.coResid (1/3) (2/3) = 2/3 ≠ 0`. -/
theorem not_godelUnitInterval_coResid_eq_literal_ex23 :
    ¬ ∀ u v : I, [Decidable (u ≤ v)] →
      GroupingMap.godelUnitInterval.coResid u v = if u ≤ v then 0 else u := by
  classical
  intro h
  let u : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let v : I := ⟨2 / 3, by norm_num, by norm_num⟩
  have huv : u ≤ v := by change (1 / 3 : ℝ) ≤ 2 / 3; norm_num
  have hvu : ¬ v ≤ u := by change ¬ (2 / 3 : ℝ) ≤ 1 / 3; norm_num
  have h1 := h u v
  simp only [godelUnitInterval_coResid_eq, huv, ↓reduceIte, hvu] at h1
  have hv0 : (v : ℝ) = (0 : I) := congrArg Subtype.val h1
  change (2 / 3 : ℝ) = 0 at hv0
  norm_num at hv0

end Example23

end Papers.arxiv_2301_12894
