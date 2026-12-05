module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Vilmin, Pierre Faure--Giovagnoli,
   Jean-Marc Petit, Vasile-Marian Scuturici, "Functional Dependencies with Predicates: What
   Makes the $g_3$-error Easy to Compute?", arXiv:2306.09006, https://arxiv.org/abs/2306.09006.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Dependencies with Predicates, the $g_3$-Error, and Conflict Graphs

Abstract relational database definitions from Sections 2–5 of
Vilmin, Faure--Giovagnoli, Petit, and Scuturici, *Functional Dependencies with Predicates:
What Makes the $g_3$-error Easy to Compute?* (`arXiv:2306.09006`).

## Main definitions

* `Papers.arxiv_2306_09006.PredRefl`, `PredTrans`, `PredSymm`, `PredAntisymm`, `PredTotal`,
  `PredPartialOrder`, `PredTotalOrder`: predicate properties (Section 5, `main.tex:540-547`).
* `Papers.arxiv_2306_09006.Tuple`: a tuple over a relation scheme assigning to each attribute
  `A` a value in `Dom A`.
* `Papers.arxiv_2306_09006.FunctionalDep`: a functional dependency `X → A` (`lhs : Finset Attr`,
  `rhs : Attr`).
* `Papers.arxiv_2306_09006.SatisfiesWithPreds`, `Papers.arxiv_2306_09006.Satisfies`:
  satisfaction of `X → A` with respect to binary predicates `Φ` (Definition 2,
  `def:sat-with-predicates`) and with respect to classical equality (Section 2).
* `Papers.arxiv_2306_09006.maxSatisfyingCard`, `Papers.arxiv_2306_09006.g3ErrorWithPreds`,
  `Papers.arxiv_2306_09006.g3Error`, `Papers.arxiv_2306_09006.g3ErrorWithPredsReal`:
  maximum cardinality of a satisfying subrelation and the $g_3$-error with predicates
  (Definitions 1 and 3).
* `Papers.arxiv_2306_09006.IsCounterexample`, `Papers.arxiv_2306_09006.prunedRelation`,
  `Papers.arxiv_2306_09006.undirectedConflictGraph`,
  `Papers.arxiv_2306_09006.prunedConflictGraph`: counterexamples and conflict graphs.

## Main results

* `Papers.arxiv_2306_09006.predTrans_of_symm_antisymm`: symmetry and antisymmetry imply
  transitivity (Section 5, `main.tex:548`).
* `Papers.arxiv_2306_09006.g3ErrorWithPreds_eq_zero_of_satisfies`: satisfied dependencies have
  zero $g_3$-error.
* `Papers.arxiv_2306_09006.g3ErrorWithPreds_le_iff`: characterization of `g3ErrorWithPreds ≤ k`
  via satisfying subrelations.
* `Papers.arxiv_2306_09006.satisfiesWithPreds_iff_isIndepSet_prunedConflictGraph`: exact
  correspondence between satisfying subrelations and independent sets of the pruned conflict graph.
* `Papers.arxiv_2306_09006.maxSatisfyingCard_eq_indepNum_prunedConflictGraph`: the maximum
  satisfying subrelation cardinality equals the independence number of the pruned conflict graph.
-/

public section

namespace Papers.arxiv_2306_09006

universe u v

/-! ### Predicate properties -/

/-- Reflexivity (`ref`, Section 5, `main.tex:541`): `φ x x` holds for all `x`. -/
def PredRefl {α : Type*} (φ : α → α → Prop) : Prop :=
  ∀ x, φ x x

theorem predRefl_iff {α : Type*} {φ : α → α → Prop} : PredRefl φ ↔ ∀ x, φ x x := Iff.rfl

theorem PredRefl.apply {α : Type*} {φ : α → α → Prop} (h : PredRefl φ) (x : α) : φ x x := h x

/-- Transitivity (`tra`, Section 5, `main.tex:542-543`): `φ x y` and `φ y z` imply `φ x z`. -/
def PredTrans {α : Type*} (φ : α → α → Prop) : Prop :=
  ∀ ⦃x y z⦄, φ x y → φ y z → φ x z

theorem predTrans_iff {α : Type*} {φ : α → α → Prop} :
    PredTrans φ ↔ ∀ ⦃x y z⦄, φ x y → φ y z → φ x z := Iff.rfl

theorem PredTrans.apply {α : Type*} {φ : α → α → Prop} (h : PredTrans φ)
    {x y z : α} (hxy : φ x y) (hyz : φ y z) : φ x z := h hxy hyz

/-- Symmetry (`sym`, Section 5, `main.tex:544`): `φ x y` implies `φ y x`. -/
def PredSymm {α : Type*} (φ : α → α → Prop) : Prop :=
  ∀ ⦃x y⦄, φ x y → φ y x

theorem predSymm_iff {α : Type*} {φ : α → α → Prop} :
    PredSymm φ ↔ ∀ ⦃x y⦄, φ x y → φ y x := Iff.rfl

theorem PredSymm.apply {α : Type*} {φ : α → α → Prop} (h : PredSymm φ)
    {x y : α} (hxy : φ x y) : φ y x := h hxy

/-- Antisymmetry (`asym`, Section 5, `main.tex:545-546`): `φ x y` and `φ y x` imply `x = y`. -/
def PredAntisymm {α : Type*} (φ : α → α → Prop) : Prop :=
  ∀ ⦃x y⦄, φ x y → φ y x → x = y

theorem predAntisymm_iff {α : Type*} {φ : α → α → Prop} :
    PredAntisymm φ ↔ ∀ ⦃x y⦄, φ x y → φ y x → x = y := Iff.rfl

theorem PredAntisymm.apply {α : Type*} {φ : α → α → Prop} (h : PredAntisymm φ)
    {x y : α} (hxy : φ x y) (hyx : φ y x) : x = y := h hxy hyx

/-- Totality (Section 2, `main.tex:326`): for all `x, y`, either `φ x y` or `φ y x`. -/
def PredTotal {α : Type*} (φ : α → α → Prop) : Prop :=
  ∀ x y, φ x y ∨ φ y x

theorem predTotal_iff {α : Type*} {φ : α → α → Prop} :
    PredTotal φ ↔ ∀ x y, φ x y ∨ φ y x := Iff.rfl

theorem PredTotal.apply {α : Type*} {φ : α → α → Prop} (h : PredTotal φ) (x y : α) :
    φ x y ∨ φ y x := h x y

/-- A binary relation is a partial order (reflexive, transitive, antisymmetric; Section 2). -/
def PredPartialOrder {α : Type*} (φ : α → α → Prop) : Prop :=
  PredRefl φ ∧ PredTrans φ ∧ PredAntisymm φ

theorem predPartialOrder_iff {α : Type*} {φ : α → α → Prop} :
    PredPartialOrder φ ↔ PredRefl φ ∧ PredTrans φ ∧ PredAntisymm φ := Iff.rfl

theorem PredPartialOrder.refl {α : Type*} {φ : α → α → Prop} (h : PredPartialOrder φ) :
    PredRefl φ := h.1

theorem PredPartialOrder.trans {α : Type*} {φ : α → α → Prop} (h : PredPartialOrder φ) :
    PredTrans φ := h.2.1

theorem PredPartialOrder.antisymm {α : Type*} {φ : α → α → Prop} (h : PredPartialOrder φ) :
    PredAntisymm φ := h.2.2

/-- A binary relation is a total order (partial order and total; Section 2). -/
def PredTotalOrder {α : Type*} (φ : α → α → Prop) : Prop :=
  PredPartialOrder φ ∧ PredTotal φ

theorem predTotalOrder_iff {α : Type*} {φ : α → α → Prop} :
    PredTotalOrder φ ↔ PredPartialOrder φ ∧ PredTotal φ := Iff.rfl

theorem PredTotalOrder.total {α : Type*} {φ : α → α → Prop} (h : PredTotalOrder φ) :
    PredTotal φ := h.2

theorem PredTotalOrder.refl {α : Type*} {φ : α → α → Prop} (h : PredTotalOrder φ) :
    PredRefl φ := h.1.1

theorem PredTotalOrder.trans {α : Type*} {φ : α → α → Prop} (h : PredTotalOrder φ) :
    PredTrans φ := h.1.2.1

theorem PredTotalOrder.antisymm {α : Type*} {φ : α → α → Prop} (h : PredTotalOrder φ) :
    PredAntisymm φ := h.1.2.2

/-- Symmetry and antisymmetry together imply transitivity, as `φ x y` entails `x = y`
(Section 5, `main.tex:548`). -/
theorem predTrans_of_symm_antisymm {α : Type*} {φ : α → α → Prop}
    (hsym : PredSymm φ) (hasym : PredAntisymm φ) : PredTrans φ := by
  intro x y z hxy hyz
  have hxeq : x = y := hasym hxy (hsym hxy)
  simpa [hxeq] using hyz

/-- A total order is in particular a partial order. -/
theorem PredTotalOrder.predPartialOrder {α : Type*} {φ : α → α → Prop}
    (h : PredTotalOrder φ) : PredPartialOrder φ :=
  h.1

/-- Equality is reflexive, transitive, symmetric, and antisymmetric. -/
theorem eq_predPartialOrder (α : Type*) : PredPartialOrder (Eq : α → α → Prop) :=
  ⟨fun _ => rfl, fun _ _ _ h₁ h₂ => h₁.trans h₂, fun _ _ h _ => h⟩

/-- Equality is symmetric. -/
theorem eq_predSymm (α : Type*) : PredSymm (Eq : α → α → Prop) :=
  fun _ _ h => h.symm

/-! ### Relation schemes, tuples, and functional dependencies -/

/-- A tuple over a relation scheme `Attr` with per-attribute domains `Dom`. -/
abbrev Tuple {Attr : Type u} (Dom : Attr → Type v) : Type (max u v) :=
  ∀ A : Attr, Dom A

/-- A functional dependency `X → A` over a relation scheme `Attr`. -/
@[ext]
structure FunctionalDep (Attr : Type u) where
  /-- Left-hand side attribute set `X`. -/
  lhs : Finset Attr
  /-- Right-hand side attribute `A`. -/
  rhs : Attr
  deriving DecidableEq

/-- Satisfaction of a functional dependency `X → A` with respect to predicates `Φ`
(Definition 2, `def:sat-with-predicates`). -/
def SatisfiesWithPreds {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : Prop :=
  ∀ t₁ ∈ r, ∀ t₂ ∈ r,
    (∀ B ∈ fd.lhs, Φ B (t₁ B) (t₂ B)) → Φ fd.rhs (t₁ fd.rhs) (t₂ fd.rhs)

theorem satisfiesWithPreds_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr} :
    SatisfiesWithPreds Φ r fd ↔
      ∀ t₁ ∈ r, ∀ t₂ ∈ r,
        (∀ B ∈ fd.lhs, Φ B (t₁ B) (t₂ B)) → Φ fd.rhs (t₁ fd.rhs) (t₂ fd.rhs) :=
  Iff.rfl

/-- Classical satisfaction of a functional dependency `X → A` using equality on every attribute
(Section 2). -/
def Satisfies {Attr : Type u} {Dom : Attr → Type v}
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : Prop :=
  SatisfiesWithPreds (fun _ => Eq) r fd

theorem satisfies_iff {Attr : Type u} {Dom : Attr → Type v}
    {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr} :
    Satisfies r fd ↔
      ∀ t₁ ∈ r, ∀ t₂ ∈ r, (∀ B ∈ fd.lhs, t₁ B = t₂ B) → t₁ fd.rhs = t₂ fd.rhs :=
  Iff.rfl

theorem satisfiesWithPreds_empty {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop) (fd : FunctionalDep Attr) :
    SatisfiesWithPreds Φ ∅ fd := by
  intro t₁ ht₁
  exact (Finset.notMem_empty t₁ ht₁).elim

theorem SatisfiesWithPreds.subset {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r s : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hr : SatisfiesWithPreds Φ r fd) (hs : s ⊆ r) : SatisfiesWithPreds Φ s fd :=
  fun t₁ ht₁ t₂ ht₂ hX => hr t₁ (hs ht₁) t₂ (hs ht₂) hX

/-! ### The $g_3$-error with predicates -/

/-- Maximum cardinality of a subrelation `s ⊆ r` satisfying `fd` with respect to `Φ`. -/
noncomputable def maxSatisfyingCard {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : ℕ := by
  classical
  exact (r.powerset.filter (fun s => SatisfiesWithPreds Φ s fd)).sup Finset.card

theorem card_le_maxSatisfyingCard {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r s : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hsr : s ⊆ r) (hsat : SatisfiesWithPreds Φ s fd) :
    s.card ≤ maxSatisfyingCard Φ r fd := by
  classical
  unfold maxSatisfyingCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsr, hsat⟩)

theorem exists_satisfying_card_eq_maxSatisfyingCard {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    ∃ s ⊆ r, SatisfiesWithPreds Φ s fd ∧ s.card = maxSatisfyingCard Φ r fd := by
  classical
  let F := r.powerset.filter (fun s => SatisfiesWithPreds Φ s fd)
  have hF : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset r), satisfiesWithPreds_empty Φ fd⟩⟩
  obtain ⟨s, hsF, hseq⟩ := Finset.exists_mem_eq_sup F hF Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hsF
  exact ⟨s, hsF.1, hsF.2, by simpa [maxSatisfyingCard, F] using hseq.symm⟩

theorem le_maxSatisfyingCard_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    {k : ℕ} :
    k ≤ maxSatisfyingCard Φ r fd ↔
      ∃ s ⊆ r, SatisfiesWithPreds Φ s fd ∧ k ≤ s.card := by
  constructor
  · intro hk
    obtain ⟨s, hsr, hsat, hcard⟩ := exists_satisfying_card_eq_maxSatisfyingCard Φ r fd
    exact ⟨s, hsr, hsat, hcard ▸ hk⟩
  · rintro ⟨s, hsr, hsat, hk⟩
    exact hk.trans (card_le_maxSatisfyingCard hsr hsat)

theorem maxSatisfyingCard_le_card {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    maxSatisfyingCard Φ r fd ≤ r.card := by
  obtain ⟨s, hsr, _, hcard⟩ := exists_satisfying_card_eq_maxSatisfyingCard Φ r fd
  rw [← hcard]
  exact Finset.card_le_card hsr

theorem maxSatisfyingCard_eq_card_of_satisfies {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hr : SatisfiesWithPreds Φ r fd) :
    maxSatisfyingCard Φ r fd = r.card :=
  le_antisymm (maxSatisfyingCard_le_card Φ r fd)
    (card_le_maxSatisfyingCard (Finset.Subset.refl r) hr)

/-- The $g_3$-error with predicates (Definition 3, `main.tex:463-470`), as an exact rational
number (returning `0` on the empty relation to guard against `0 / 0`). -/
noncomputable def g3ErrorWithPreds {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : ℚ :=
  if r.card = 0 then 0 else 1 - (maxSatisfyingCard Φ r fd : ℚ) / (r.card : ℚ)

/-- The real-valued $g_3$-error with predicates. -/
noncomputable def g3ErrorWithPredsReal {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : ℝ :=
  (g3ErrorWithPreds Φ r fd : ℝ)

/-- The classical $g_3$-error with equality predicates (Definition 1, `main.tex:358-365`). -/
noncomputable def g3Error {Attr : Type u} {Dom : Attr → Type v}
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : ℚ :=
  g3ErrorWithPreds (fun _ => Eq) r fd

theorem g3ErrorWithPreds_of_nonempty {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hr : r.Nonempty) :
    g3ErrorWithPreds Φ r fd = 1 - (maxSatisfyingCard Φ r fd : ℚ) / (r.card : ℚ) := by
  have hne : r.card ≠ 0 := Finset.card_ne_zero.mpr hr
  simp [g3ErrorWithPreds, hne]

theorem g3ErrorWithPreds_nonneg {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    0 ≤ g3ErrorWithPreds Φ r fd := by
  unfold g3ErrorWithPreds
  split_ifs with h0
  · exact le_rfl
  · have hpos : (0 : ℚ) < (r.card : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : (maxSatisfyingCard Φ r fd : ℚ) ≤ (r.card : ℚ) := by
      exact_mod_cast maxSatisfyingCard_le_card Φ r fd
    rw [sub_nonneg, div_le_one hpos]
    exact hle

theorem g3ErrorWithPreds_le_one {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    g3ErrorWithPreds Φ r fd ≤ 1 := by
  unfold g3ErrorWithPreds
  split_ifs with h0
  · norm_num
  · have hnonneg : (0 : ℚ) ≤ (maxSatisfyingCard Φ r fd : ℚ) / (r.card : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith

theorem g3ErrorWithPreds_eq_zero_of_satisfies {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hr : SatisfiesWithPreds Φ r fd) :
    g3ErrorWithPreds Φ r fd = 0 := by
  unfold g3ErrorWithPreds
  split_ifs with h0
  · rfl
  · rw [maxSatisfyingCard_eq_card_of_satisfies hr]
    have hne : (r.card : ℚ) ≠ 0 := by exact_mod_cast h0
    rw [div_self hne, sub_self]

theorem g3ErrorWithPreds_le_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hr : r.Nonempty) (k : ℚ) :
    g3ErrorWithPreds Φ r fd ≤ k ↔
      ∃ s ⊆ r, SatisfiesWithPreds Φ s fd ∧ 1 - (s.card : ℚ) / (r.card : ℚ) ≤ k := by
  rw [g3ErrorWithPreds_of_nonempty hr]
  have hpos : (0 : ℚ) < (r.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr hr
  constructor
  · intro hk
    obtain ⟨s, hsr, hsat, hcard⟩ := exists_satisfying_card_eq_maxSatisfyingCard Φ r fd
    exact ⟨s, hsr, hsat, hcard.symm ▸ hk⟩
  · rintro ⟨s, hsr, hsat, hk⟩
    have hle : (s.card : ℚ) ≤ (maxSatisfyingCard Φ r fd : ℚ) := by
      exact_mod_cast card_le_maxSatisfyingCard hsr hsat
    have hdiv : (s.card : ℚ) / (r.card : ℚ) ≤ (maxSatisfyingCard Φ r fd : ℚ) / (r.card : ℚ) :=
      div_le_div_of_nonneg_right hle hpos.le
    linarith

theorem g3ErrorWithPreds_le_sub_div_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hr : r.Nonempty) (m : ℕ) :
    g3ErrorWithPreds Φ r fd ≤ 1 - (m : ℚ) / (r.card : ℚ) ↔
      m ≤ maxSatisfyingCard Φ r fd := by
  rw [g3ErrorWithPreds_of_nonempty hr]
  have hpos : (0 : ℚ) < (r.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr hr
  constructor
  · intro h
    have hdiv : (m : ℚ) / (r.card : ℚ) ≤ (maxSatisfyingCard Φ r fd : ℚ) / (r.card : ℚ) := by
      linarith
    have hq : (m : ℚ) ≤ (maxSatisfyingCard Φ r fd : ℚ) :=
      (div_le_div_iff_of_pos_right hpos).mp hdiv
    exact_mod_cast hq
  · intro h
    have hq : (m : ℚ) ≤ (maxSatisfyingCard Φ r fd : ℚ) := by exact_mod_cast h
    have hdiv := div_le_div_of_nonneg_right hq hpos.le
    linarith

theorem g3ErrorWithPredsReal_le_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (k : ℚ) :
    g3ErrorWithPredsReal Φ r fd ≤ (k : ℝ) ↔ g3ErrorWithPreds Φ r fd ≤ k := by
  simp only [g3ErrorWithPredsReal, Rat.cast_le]

/-! ### Counterexamples and conflict graphs -/

/-- An ordered pair of tuples `(t₁, t₂)` is a counterexample to `fd` with respect to `Φ` when they
match on all attributes in `fd.lhs` but fail `Φ fd.rhs` (Section 4, `main.tex:483-486`). -/
def IsCounterexample {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (fd : FunctionalDep Attr) (t₁ t₂ : Tuple Dom) : Prop :=
  (∀ B ∈ fd.lhs, Φ B (t₁ B) (t₂ B)) ∧ ¬ Φ fd.rhs (t₁ fd.rhs) (t₂ fd.rhs)

theorem isCounterexample_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {fd : FunctionalDep Attr} {t₁ t₂ : Tuple Dom} :
    IsCounterexample Φ fd t₁ t₂ ↔
      (∀ B ∈ fd.lhs, Φ B (t₁ B) (t₂ B)) ∧ ¬ Φ fd.rhs (t₁ fd.rhs) (t₂ fd.rhs) :=
  Iff.rfl

theorem IsCounterexample.lhs_holds {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {fd : FunctionalDep Attr} {t₁ t₂ : Tuple Dom}
    (h : IsCounterexample Φ fd t₁ t₂) {B : Attr} (hB : B ∈ fd.lhs) :
    Φ B (t₁ B) (t₂ B) :=
  h.1 B hB

theorem IsCounterexample.not_rhs {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {fd : FunctionalDep Attr} {t₁ t₂ : Tuple Dom}
    (h : IsCounterexample Φ fd t₁ t₂) :
    ¬ Φ fd.rhs (t₁ fd.rhs) (t₂ fd.rhs) :=
  h.2

theorem satisfiesWithPreds_iff_no_counterexample {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr} :
    SatisfiesWithPreds Φ r fd ↔ ∀ t₁ ∈ r, ∀ t₂ ∈ r, ¬ IsCounterexample Φ fd t₁ t₂ := by
  simp only [SatisfiesWithPreds, IsCounterexample, not_and, not_not]

/-- If `Φ fd.rhs` is reflexive, no tuple forms a self-counterexample `(t, t)`. -/
theorem not_isCounterexample_self_of_refl {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {fd : FunctionalDep Attr}
    (hrefl : PredRefl (Φ fd.rhs)) (t : Tuple Dom) :
    ¬ IsCounterexample Φ fd t t :=
  fun h => h.2 (hrefl (t fd.rhs))

/-- The relation obtained from `r` by removing self-counterexamples `{t ∈ r | {t} ⊭_Φ X → A}`
(Proof of Theorem 1, `main.tex:574`). -/
noncomputable def prunedRelation {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : Finset (Tuple Dom) := by
  classical
  exact r.filter (fun t => ¬ IsCounterexample Φ fd t t)

theorem mem_prunedRelation {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    {t : Tuple Dom} :
    t ∈ prunedRelation Φ r fd ↔ t ∈ r ∧ ¬ IsCounterexample Φ fd t t := by
  classical
  simp only [prunedRelation, Finset.mem_filter]

theorem prunedRelation_subset {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    prunedRelation Φ r fd ⊆ r := by
  intro t ht
  exact (mem_prunedRelation.mp ht).1

theorem prunedRelation_eq_self_of_refl {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} (r : Finset (Tuple Dom)) {fd : FunctionalDep Attr}
    (hrefl : PredRefl (Φ fd.rhs)) :
    prunedRelation Φ r fd = r := by
  ext t
  simp only [mem_prunedRelation, and_iff_left_iff_imp]
  intro _
  exact not_isCounterexample_self_of_refl hrefl t

/-- The underlying undirected conflict graph of `fd` on `r`: two distinct tuples are adjacent iff
at least one ordered pair `(t₁, t₂)` or `(t₂, t₁)` is a counterexample. -/
def undirectedConflictGraph {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : SimpleGraph {t // t ∈ r} where
  Adj u v := u ≠ v ∧ (IsCounterexample Φ fd u.1 v.1 ∨ IsCounterexample Φ fd v.1 u.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem undirectedConflictGraph_adj {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    {u v : {t // t ∈ r}} :
    (undirectedConflictGraph Φ r fd).Adj u v ↔
      u ≠ v ∧ (IsCounterexample Φ fd u.1 v.1 ∨ IsCounterexample Φ fd v.1 u.1) :=
  Iff.rfl

/-- The loopless undirected conflict graph on the pruned relation `prunedRelation Φ r fd`. -/
noncomputable def prunedConflictGraph {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    SimpleGraph {t // t ∈ prunedRelation Φ r fd} :=
  undirectedConflictGraph Φ (prunedRelation Φ r fd) fd

theorem prunedConflictGraph_adj {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    {u v : {t // t ∈ prunedRelation Φ r fd}} :
    (prunedConflictGraph Φ r fd).Adj u v ↔
      u ≠ v ∧ (IsCounterexample Φ fd u.1 v.1 ∨ IsCounterexample Φ fd v.1 u.1) :=
  Iff.rfl

/-- Classical conflict graph with equality predicates (Section 3, `main.tex:386`). -/
def classicalConflictGraph {Attr : Type u} {Dom : Attr → Type v}
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) : SimpleGraph {t // t ∈ r} :=
  undirectedConflictGraph (fun _ => Eq) r fd

/-- The classical conflict graph is isomorphic to the pruned conflict graph for equality
predicates. -/
noncomputable def classicalConflictGraphIsoPruned {Attr : Type u} {Dom : Attr → Type v}
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    (classicalConflictGraph r fd) ≃g prunedConflictGraph (fun _ => Eq) r fd where
  toFun u :=
    ⟨u.1, mem_prunedRelation.mpr ⟨u.2, not_isCounterexample_self_of_refl (fun _ => rfl) u.1⟩⟩
  invFun u := ⟨u.1, prunedRelation_subset _ r fd u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [classicalConflictGraph, prunedConflictGraph, undirectedConflictGraph,
      Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff]

theorem isCounterexample_comm_of_symm {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {fd : FunctionalDep Attr}
    (hsymX : ∀ B ∈ fd.lhs, PredSymm (Φ B)) (hsymA : PredSymm (Φ fd.rhs))
    {t₁ t₂ : Tuple Dom} :
    IsCounterexample Φ fd t₁ t₂ ↔ IsCounterexample Φ fd t₂ t₁ := by
  constructor <;> intro ⟨hX, hA⟩
  · exact ⟨fun B hB => hsymX B hB (hX B hB), fun h => hA (hsymA h)⟩
  · exact ⟨fun B hB => hsymX B hB (hX B hB), fun h => hA (hsymA h)⟩

theorem prunedConflictGraph_adj_of_symm {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hsymX : ∀ B ∈ fd.lhs, PredSymm (Φ B)) (hsymA : PredSymm (Φ fd.rhs))
    {u v : {t // t ∈ prunedRelation Φ r fd}} :
    (prunedConflictGraph Φ r fd).Adj u v ↔ IsCounterexample Φ fd u.1 v.1 := by
  simp only [prunedConflictGraph, undirectedConflictGraph,
    isCounterexample_comm_of_symm hsymX hsymA (t₁ := v.1) (t₂ := u.1), or_self,
    and_iff_right_iff_imp]
  intro hce heq
  subst heq
  exact (mem_prunedRelation.mp u.2).2 hce

/-- A subrelation `s ⊆ r` satisfies `fd` with respect to `Φ` if and only if `s` lies inside the
pruned relation `r'` and corresponds to an independent set in `prunedConflictGraph Φ r fd`
(Section 4 & Proof of Theorem 1, `main.tex:575-577`). -/
theorem satisfiesWithPreds_iff_isIndepSet_prunedConflictGraph
    {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r s : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hsr : s ⊆ r) :
    SatisfiesWithPreds Φ s fd ↔
      s ⊆ prunedRelation Φ r fd ∧
        (prunedConflictGraph Φ r fd).IsIndepSet
          {u : {t // t ∈ prunedRelation Φ r fd} | u.1 ∈ s} := by
  rw [satisfiesWithPreds_iff_no_counterexample]
  constructor
  · intro hno
    have hs' : s ⊆ prunedRelation Φ r fd := fun t ht =>
      mem_prunedRelation.mpr ⟨hsr ht, hno t ht t ht⟩
    refine ⟨hs', ?_⟩
    intro u hu v hv _ hadj
    rcases hadj.2 with h1 | h2
    · exact hno u.1 hu v.1 hv h1
    · exact hno v.1 hv u.1 hu h2
  · rintro ⟨hs', hind⟩ t₁ ht₁ t₂ ht₂ hce
    by_cases heq : t₁ = t₂
    · subst heq
      exact (mem_prunedRelation.mp (hs' ht₁)).2 hce
    · have hu : (⟨t₁, hs' ht₁⟩ : {t // t ∈ prunedRelation Φ r fd}) ≠ ⟨t₂, hs' ht₂⟩ :=
        fun h => heq (congrArg Subtype.val h)
      exact hind ht₁ ht₂ hu ⟨hu, Or.inl hce⟩

/-- The maximum cardinality of a satisfying subrelation equals the independence number of the
pruned conflict graph (Section 4 & Proof of Theorem 1, `main.tex:492-493, 578-579`). -/
theorem maxSatisfyingCard_eq_indepNum_prunedConflictGraph
    {Attr : Type u} {Dom : Attr → Type v}
    (Φ : ∀ A : Attr, Dom A → Dom A → Prop)
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    maxSatisfyingCard Φ r fd = (prunedConflictGraph Φ r fd).indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨s, hsr, hsat, hcard⟩ := exists_satisfying_card_eq_maxSatisfyingCard Φ r fd
    obtain ⟨hs', hind⟩ := (satisfiesWithPreds_iff_isIndepSet_prunedConflictGraph hsr).mp hsat
    let f : {t // t ∈ s} ↪ {t // t ∈ prunedRelation Φ r fd} :=
      ⟨fun x => ⟨x.1, hs' x.2⟩, fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    let S : Finset {t // t ∈ prunedRelation Φ r fd} := s.attach.map f
    have hScard : S.card = s.card := by simp [S]
    have hSind : (prunedConflictGraph Φ r fd).IsIndepSet (S : Set _) := by
      intro u hu v hv hne
      have hu' : u.1 ∈ s := by
        simp only [S, f, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists] at hu
        rcases hu with ⟨t, ht, hteq⟩
        have : t = u.1 := congrArg Subtype.val hteq
        exact this ▸ ht
      have hv' : v.1 ∈ s := by
        simp only [S, f, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists] at hv
        rcases hv with ⟨t, ht, hteq⟩
        have : t = v.1 := congrArg Subtype.val hteq
        exact this ▸ ht
      exact hind hu' hv' hne
    rw [← hcard, ← hScard]
    exact hSind.card_le_indepNum
  · obtain ⟨S, hSind, hScard⟩ := (prunedConflictGraph Φ r fd).exists_isNIndepSet_indepNum
    let s : Finset (Tuple Dom) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsr : s ⊆ r := by
      intro t ht
      simp only [s, Finset.mem_map, Function.Embedding.coeFn_mk] at ht
      rcases ht with ⟨u, _, rfl⟩
      exact prunedRelation_subset Φ r fd u.2
    have hs' : s ⊆ prunedRelation Φ r fd := by
      intro t ht
      simp only [s, Finset.mem_map, Function.Embedding.coeFn_mk] at ht
      rcases ht with ⟨u, _, rfl⟩
      exact u.2
    have hsat : SatisfiesWithPreds Φ s fd := by
      rw [satisfiesWithPreds_iff_isIndepSet_prunedConflictGraph hsr]
      refine ⟨hs', ?_⟩
      intro u hu v hv hne
      have huS : u ∈ S := by
        simp only [s, Set.mem_ofPred_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
        rcases hu with ⟨w, hw, hweq⟩
        have : w = u := Subtype.ext hweq
        exact this ▸ hw
      have hvS : v ∈ S := by
        simp only [s, Set.mem_ofPred_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
        rcases hv with ⟨w, hw, hweq⟩
        have : w = v := Subtype.ext hweq
        exact this ▸ hw
      exact hSind huS hvS hne
    have hcard : s.card = S.card := Finset.card_map _
    rw [← hScard, ← hcard]
    exact card_le_maxSatisfyingCard hsr hsat

/-- When `Φ fd.rhs` is reflexive, `maxSatisfyingCard` equals the independence number of the
unpruned `undirectedConflictGraph`. -/
theorem maxSatisfyingCard_eq_indepNum_undirectedConflictGraph
    {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} (r : Finset (Tuple Dom)) {fd : FunctionalDep Attr}
    (hrefl : PredRefl (Φ fd.rhs)) :
    maxSatisfyingCard Φ r fd = (undirectedConflictGraph Φ r fd).indepNum := by
  rw [maxSatisfyingCard_eq_indepNum_prunedConflictGraph, prunedConflictGraph,
    prunedRelation_eq_self_of_refl r hrefl]

/-- For classical equality predicates, `maxSatisfyingCard` equals the independence number of
`classicalConflictGraph` (Section 3, `main.tex:387-389`). -/
theorem maxSatisfyingCard_classical_eq_indepNum {Attr : Type u} {Dom : Attr → Type v}
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    maxSatisfyingCard (fun _ => Eq) r fd = (classicalConflictGraph r fd).indepNum :=
  maxSatisfyingCard_eq_indepNum_undirectedConflictGraph r (fun _ => rfl)

end Papers.arxiv_2306_09006
