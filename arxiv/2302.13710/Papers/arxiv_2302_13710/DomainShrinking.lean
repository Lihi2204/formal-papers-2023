module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Shuai Ma, "Global Algorithms for
   Mean-Variance Optimization in Markov Decision Processes", arXiv:2302.13710 (v1),
   https://arxiv.org/abs/2302.13710. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith

/-!
# Exact Bounded-Interval Domain Representation and Shrinking (Xia–Ma, arXiv:2302.13710)

Formalization of the bounded-interval domain representation and interval-shrinking operations
from Section 3 of Li Xia and
Shuai Ma, *"Global Algorithms for Mean-Variance Optimization in Markov Decision Processes"*
(`arXiv:2302.13710` (v1), `Global_MV_MDP_v12.tex`, lines 731–941).

## Main declarations

* `Papers.arxiv_2302_13710.MVInterval`: nonempty bounded real intervals `[lo, hi]`, `(lo, hi]`,
  `[lo, hi)`, and `(lo, hi)`, with `MVInterval.closed`, `MVInterval.toSet`,
  `MVInterval.midpoint`, `MVInterval.Lt`, `MVInterval.subClosed`, `MVInterval.subIic`,
  `MVInterval.iUnion_subClosed`, `MVInterval.foldr_subClosed`, and `MVInterval.iUnion_subIic`.
* `Papers.arxiv_2302_13710.MVDomain`: descendingly sorted, pairwise-disjoint finite unions of
  bounded intervals, with `instDecidableMemMVDomainToSet`, `MVDomain.toSet`,
  `Papers.arxiv_2302_13710.MVDomain.toSet_eq_empty_iff`, `MVDomain.init`,
  `MVDomain.firstMidpoint`, `MVDomain.shrink`, `MVDomain.shrinkLeft`, `MVDomain.activeCount`,
  `MVDomain.shrink_toSet`, `MVDomain.shrinkLeft_toSet`, `MVDomain.shrink_mem_head`,
  `MVDomain.shrink_not_mem_head`, `MVDomain.activeCount_shrink_lt`,
  `MVDomain.activeCount_shrinkLeft_le`, and `MVDomain.activeCount_shrink_shrinkLeft_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Finset

/-! ### 1. Exact Bounded-Interval Domain Representation and Shrinking -/

section IntervalAndDomain

/-- A nonempty bounded real interval `[lo, hi]`, `(lo, hi]`, `[lo, hi)`, or `(lo, hi)`. -/
@[ext]
structure MVInterval where
  /-- Left endpoint of the bounded interval. -/
  lo : ℝ
  /-- Right endpoint of the bounded interval. -/
  hi : ℝ
  /-- Whether the left endpoint `lo` belongs to the interval. -/
  loClosed : Bool
  /-- Whether the right endpoint `hi` belongs to the interval. -/
  hiClosed : Bool
  /-- Nonemptiness invariant: `lo < hi`, or `lo = hi` with both endpoints closed. -/
  nonempty : lo < hi ∨ (lo = hi ∧ loClosed = true ∧ hiClosed = true)

/-- The closed bounded interval `[a, b]` when `a ≤ b`. -/
def MVInterval.closed (a b : ℝ) (h : a ≤ b) : MVInterval where
  lo := a; hi := b; loClosed := true; hiClosed := true
  nonempty := (lt_or_eq_of_le h).elim Or.inl (fun e ↦ Or.inr ⟨e, rfl, rfl⟩)

lemma MVInterval.closed_def (a b : ℝ) (h : a ≤ b) :
    MVInterval.closed a b h =
      ⟨a, b, true, true, (lt_or_eq_of_le h).elim Or.inl (fun e ↦ Or.inr ⟨e, rfl, rfl⟩)⟩ := rfl
@[simp, grind =] lemma MVInterval.closed_lo (a b : ℝ) (h : a ≤ b) :
    (MVInterval.closed a b h).lo = a := rfl
@[simp, grind =] lemma MVInterval.closed_hi (a b : ℝ) (h : a ≤ b) :
    (MVInterval.closed a b h).hi = b := rfl
@[simp, grind =] lemma MVInterval.closed_loClosed (a b : ℝ) (h : a ≤ b) :
    (MVInterval.closed a b h).loClosed = true := rfl
@[simp, grind =] lemma MVInterval.closed_hiClosed (a b : ℝ) (h : a ≤ b) :
    (MVInterval.closed a b h).hiClosed = true := rfl

/-- The subset of `ℝ` represented by an `MVInterval`. -/
def MVInterval.toSet (J : MVInterval) : Set ℝ :=
  {x : ℝ | (if J.loClosed then J.lo ≤ x else J.lo < x) ∧
    (if J.hiClosed then x ≤ J.hi else x < J.hi)}

lemma MVInterval.toSet_def (J : MVInterval) :
    J.toSet = {x : ℝ | (if J.loClosed then J.lo ≤ x else J.lo < x) ∧
      (if J.hiClosed then x ≤ J.hi else x < J.hi)} := rfl

@[simp, grind =]
lemma MVInterval.mem_toSet_iff (J : MVInterval) (x : ℝ) :
    x ∈ J.toSet ↔ (if J.loClosed then J.lo ≤ x else J.lo < x) ∧
      (if J.hiClosed then x ≤ J.hi else x < J.hi) := Iff.rfl

@[simp, grind =]
lemma MVInterval.closed_toSet (a b : ℝ) (h : a ≤ b) :
    (MVInterval.closed a b h).toSet = Set.Icc a b := by ext x; simp [MVInterval.closed]

lemma MVInterval.lo_le_hi (J : MVInterval) : J.lo ≤ J.hi :=
  J.nonempty.elim le_of_lt (fun h ↦ le_of_eq h.1)

lemma MVInterval.lo_le_of_mem (J : MVInterval) {x : ℝ} (hx : x ∈ J.toSet) : J.lo ≤ x := by
  rw [MVInterval.mem_toSet_iff] at hx
  cases hc : J.loClosed <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
  · exact le_of_lt hx.1
  · exact hx.1

lemma MVInterval.le_hi_of_mem (J : MVInterval) {x : ℝ} (hx : x ∈ J.toSet) : x ≤ J.hi := by
  rw [MVInterval.mem_toSet_iff] at hx
  cases hc : J.hiClosed <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
  · exact le_of_lt hx.2
  · exact hx.2

/-- Midpoint `(J.lo + J.hi) / 2` of a bounded interval `J`. -/
noncomputable def MVInterval.midpoint (J : MVInterval) : ℝ := (J.lo + J.hi) / 2

lemma MVInterval.midpoint_def (J : MVInterval) : J.midpoint = (J.lo + J.hi) / 2 := rfl

/-- The midpoint of any nonempty bounded interval belongs to its represented set. -/
theorem MVInterval.midpoint_mem (J : MVInterval) : J.midpoint ∈ J.toSet := by
  rw [MVInterval.mem_toSet_iff, MVInterval.midpoint_def]
  rcases J.nonempty with hlt | ⟨heq, hlo, hhi⟩
  · exact ⟨by cases J.loClosed <;> simp <;> linarith, by cases J.hiClosed <;> simp <;> linarith⟩
  · simp [heq, hlo, hhi]

lemma MVInterval.toSet_nonempty (J : MVInterval) : J.toSet.Nonempty := ⟨J.midpoint, J.midpoint_mem⟩

/-- Strict order `I.Lt J` meaning every point of `I` lies strictly below every point of `J`. -/
def MVInterval.Lt (I J : MVInterval) : Prop :=
  I.hi < J.lo ∨ (I.hi = J.lo ∧ ¬(I.hiClosed = true ∧ J.loClosed = true))

lemma MVInterval.lt_def (I J : MVInterval) :
    I.Lt J ↔ I.hi < J.lo ∨ (I.hi = J.lo ∧ ¬(I.hiClosed = true ∧ J.loClosed = true)) := Iff.rfl

/-- Characterization of `I.Lt J` as pointwise strict separation `∀ x ∈ I.toSet, ∀ y ∈ J.toSet,
x < y`. -/
theorem MVInterval.lt_iff_forall_lt (I J : MVInterval) :
    I.Lt J ↔ ∀ x ∈ I.toSet, ∀ y ∈ J.toSet, x < y := by
  constructor
  · intro h x hx y hy; rcases h with hlt | ⟨heq, hnot⟩
    · exact lt_of_le_of_lt (I.le_hi_of_mem hx) (lt_of_lt_of_le hlt (J.lo_le_of_mem hy))
    · rw [MVInterval.mem_toSet_iff] at hx hy
      cases hIc : I.hiClosed <;> cases hJc : J.loClosed <;> simp_all <;> linarith
  · intro h; by_contra hnot; rw [MVInterval.lt_def] at hnot; push Not at hnot
    rcases eq_or_lt_of_le hnot.1 with heq | hlt'
    · obtain ⟨hIc, hJc⟩ := hnot.2 heq.symm
      have hx : I.hi ∈ I.toSet := by
        rw [MVInterval.mem_toSet_iff, hIc]; refine ⟨?_, le_rfl⟩
        rcases I.nonempty with hI | ⟨hIe, hIl, _⟩
        · cases I.loClosed <;> simp [hI, hI.le]
        · simp [hIe, hIl]
      have hy : J.lo ∈ J.toSet := by
        rw [MVInterval.mem_toSet_iff, hJc]; refine ⟨le_rfl, ?_⟩
        rcases J.nonempty with hJ | ⟨hJe, _, hJh⟩
        · cases J.hiClosed <;> simp [hJ, hJ.le]
        · simp [hJe, hJh]
      linarith [h I.hi hx J.lo hy]
    · have hy_ex : ∃ y ∈ J.toSet, y < I.hi := by
        rcases J.nonempty with hJ | ⟨hJe, hJl, hJh⟩
        · have := lt_min hJ hlt'; have := min_le_left J.hi I.hi
          refine ⟨(J.lo + min J.hi I.hi) / 2, ?_, by linarith [min_le_right J.hi I.hi]⟩
          rw [MVInterval.mem_toSet_iff]; exact ⟨by cases J.loClosed <;> simp <;> linarith,
            by cases J.hiClosed <;> simp <;> linarith⟩
        · exact ⟨J.lo, by simp [MVInterval.mem_toSet_iff, hJl, hJh, hJe], hlt'⟩
      obtain ⟨y, hy, hy_lt⟩ := hy_ex
      have hx_ex : ∃ x ∈ I.toSet, y ≤ x := by
        rcases I.nonempty with hI | ⟨hIe, hIl, hIh⟩
        · have := max_lt hI hy_lt; have := le_max_left I.lo y
          refine ⟨(max I.lo y + I.hi) / 2, ?_, by linarith [le_max_right I.lo y]⟩
          rw [MVInterval.mem_toSet_iff]; exact ⟨by cases I.loClosed <;> simp <;> linarith,
            by cases I.hiClosed <;> simp <;> linarith⟩
        · exact ⟨I.hi, by simp [MVInterval.mem_toSet_iff, hIl, hIh, hIe], hy_lt.le⟩
      obtain ⟨x, hx, _⟩ := hx_ex; linarith [h x hx y hy]

lemma MVInterval.disjoint_of_lt {I J : MVInterval} (hIJ : I.Lt J) : Disjoint I.toSet J.toSet :=
  Set.disjoint_left.mpr fun x hxI hxJ ↦
    lt_irrefl x ((MVInterval.lt_iff_forall_lt I J).mp hIJ x hxI x hxJ)

lemma MVInterval.lt_of_subset {I I' J J' : MVInterval} (hIJ : I.Lt J)
    (hI : I'.toSet ⊆ I.toSet) (hJ : J'.toSet ⊆ J.toSet) : I'.Lt J' := by
  rw [MVInterval.lt_iff_forall_lt] at hIJ ⊢; exact fun x hx y hy ↦ hIJ x (hI hx) y (hJ hy)

/-- Exact complement `J \ [a, b]` represented as a descending list of at most two `MVInterval`s.
-/
noncomputable def MVInterval.subClosed (J : MVInterval) (a b : ℝ) : List MVInterval :=
  if a ≤ b ∧ J.lo ≤ b ∧ a ≤ J.hi then
    (if hr : b < J.hi then [⟨b, J.hi, false, J.hiClosed, Or.inl hr⟩] else []) ++
      (if hl : J.lo < a then [⟨J.lo, a, J.loClosed, false, Or.inl hl⟩] else [])
  else [J]

lemma MVInterval.subClosed_def (J : MVInterval) (a b : ℝ) :
    J.subClosed a b = if a ≤ b ∧ J.lo ≤ b ∧ a ≤ J.hi then
      (if hr : b < J.hi then [⟨b, J.hi, false, J.hiClosed, Or.inl hr⟩] else []) ++
        (if hl : J.lo < a then [⟨J.lo, a, J.loClosed, false, Or.inl hl⟩] else []) else [J] := rfl

lemma MVInterval.mem_subClosed_subset (J : MVInterval) (a b : ℝ) :
    ∀ K ∈ J.subClosed a b, K.toSet ⊆ J.toSet := by
  intro K hK; rw [MVInterval.subClosed_def] at hK; split_ifs at hK with hcond hr hl
  · simp only [List.mem_append, List.mem_singleton] at hK; rcases hK with rfl | rfl
    · intro x hx; rw [MVInterval.mem_toSet_iff] at hx ⊢
      exact ⟨by cases J.loClosed <;> simp <;> linarith [(by simpa using hx.1 : b < x), hcond.2.1],
        hx.2⟩
    · intro x hx; rw [MVInterval.mem_toSet_iff] at hx ⊢
      exact ⟨hx.1, by cases J.hiClosed <;> simp <;>
        linarith [(by simpa using hx.2 : x < a), hcond.2.2]⟩
  · simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hK; subst hK
    intro x hx; rw [MVInterval.mem_toSet_iff] at hx ⊢
    exact ⟨by cases J.loClosed <;> simp <;> linarith [(by simpa using hx.1 : b < x), hcond.2.1],
      hx.2⟩
  · simp only [List.nil_append, List.mem_singleton] at hK; subst hK
    intro x hx; rw [MVInterval.mem_toSet_iff] at hx ⊢
    exact ⟨hx.1, by cases J.hiClosed <;> simp <;>
      linarith [(by simpa using hx.2 : x < a), hcond.2.2]⟩
  · simp at hK
  · simp only [List.mem_singleton] at hK; subst hK; exact Set.Subset.rfl

lemma MVInterval.pairwise_lt_subClosed (J : MVInterval) (a b : ℝ) :
    (J.subClosed a b).Pairwise (fun K₁ K₂ ↦ K₂.Lt K₁) := by
  rw [MVInterval.subClosed_def]; split_ifs with hcond hr hl
  · simp only [List.cons_append, List.nil_append]; rw [List.pairwise_cons]
    refine ⟨fun K hK ↦ ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_singleton] at hK; subst hK; rw [MVInterval.lt_def]
    exact hcond.1.lt_or_eq.elim Or.inl (fun h ↦ Or.inr ⟨h, by simp⟩)
  · exact List.pairwise_singleton _ _
  · exact List.pairwise_singleton _ _
  · exact List.Pairwise.nil
  · exact List.pairwise_singleton _ _

/-- Exact set-subtraction identity `(⋃ K ∈ J.subClosed a b, K.toSet) = J.toSet \ Set.Icc a b`. -/
theorem MVInterval.iUnion_subClosed (J : MVInterval) (a b : ℝ) :
    (⋃ K ∈ J.subClosed a b, K.toSet) = J.toSet \ Set.Icc a b := by
  ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_sdiff, Set.mem_Icc]; constructor
  · rintro ⟨K, hK, hxK⟩; refine ⟨J.mem_subClosed_subset a b K hK hxK, ?_⟩
    rw [MVInterval.subClosed_def] at hK
    split_ifs at hK with hcond hr hl
    · simp only [List.mem_append, List.mem_singleton] at hK; rcases hK with rfl | rfl
      · rw [MVInterval.mem_toSet_iff] at hxK
        intro h; linarith [(by simpa using hxK.1 : b < x), h.2]
      · rw [MVInterval.mem_toSet_iff] at hxK
        intro h; linarith [(by simpa using hxK.2 : x < a), h.1]
    · simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hK; subst hK
      rw [MVInterval.mem_toSet_iff] at hxK
      intro h; linarith [(by simpa using hxK.1 : b < x), h.2]
    · simp only [List.nil_append, List.mem_singleton] at hK; subst hK
      rw [MVInterval.mem_toSet_iff] at hxK
      intro h; linarith [(by simpa using hxK.2 : x < a), h.1]
    · simp at hK
    · simp only [List.mem_singleton] at hK; subst hK
      exact fun hIcc ↦ hcond ⟨hIcc.1.trans hIcc.2, (K.lo_le_of_mem hxK).trans hIcc.2,
        hIcc.1.trans (K.le_hi_of_mem hxK)⟩
  · rintro ⟨hxJ, hxnot⟩; rw [MVInterval.subClosed_def, not_and_or, not_le, not_le] at *
    by_cases hcond : a ≤ b ∧ J.lo ≤ b ∧ a ≤ J.hi
    · rcases hxnot with hxa | hbx
      · have hl : J.lo < a := lt_of_le_of_lt (J.lo_le_of_mem hxJ) hxa
        refine ⟨⟨J.lo, a, J.loClosed, false, Or.inl hl⟩, by simp [hcond, hl], ?_⟩
        rw [MVInterval.mem_toSet_iff] at hxJ ⊢; exact ⟨hxJ.1, by simp [hxa]⟩
      · have hr : b < J.hi := lt_of_lt_of_le hbx (J.le_hi_of_mem hxJ)
        refine ⟨⟨b, J.hi, false, J.hiClosed, Or.inl hr⟩, by simp [hcond, hr], ?_⟩
        rw [MVInterval.mem_toSet_iff] at hxJ ⊢; exact ⟨by simp [hbx], hxJ.2⟩
    · exact ⟨J, by simp [hcond], hxJ⟩

/-- `List.foldr` union formulation of `MVInterval.iUnion_subClosed`. -/
theorem MVInterval.foldr_subClosed (J : MVInterval) (a b : ℝ) :
    (J.subClosed a b).foldr (fun K s ↦ K.toSet ∪ s) ∅ = J.toSet \ Set.Icc a b := by
  rw [← MVInterval.iUnion_subClosed]
  induction (J.subClosed a b) with
  | nil => simp
  | cons K L ih => simp only [List.foldr_cons, ih]; ext x; simp

lemma MVInterval.length_subClosed_le (J : MVInterval) (a b : ℝ) : (J.subClosed a b).length ≤ 2 := by
  rw [MVInterval.subClosed_def]; split_ifs <;> simp

lemma MVInterval.length_subClosed_le_one_of_hi_le {J : MVInterval} {a b : ℝ} (h : J.hi ≤ b) :
    (J.subClosed a b).length ≤ 1 := by
  rw [MVInterval.subClosed_def]
  split_ifs with hcond hr hl <;> first | exact absurd hr (not_lt.mpr h) | simp

lemma MVInterval.subClosed_eq_nil_of_subset {J : MVInterval} {a b : ℝ}
    (hsub : J.toSet ⊆ Set.Icc a b) : J.subClosed a b = [] := by
  by_contra hne; obtain ⟨K, hK⟩ := List.exists_mem_of_ne_nil _ hne
  have hmem : K.midpoint ∈ ⋃ K' ∈ J.subClosed a b, K'.toSet :=
    Set.mem_iUnion₂.mpr ⟨K, hK, K.midpoint_mem⟩
  rw [MVInterval.iUnion_subClosed] at hmem; exact hmem.2 (hsub hmem.1)

lemma MVInterval.subset_Icc_of_not_mem {J : MVInterval} {μ : ℝ} (hμ : μ ∉ J.toSet) :
    J.toSet ⊆ Set.Icc (J.midpoint - |J.midpoint - μ|) (J.midpoint + |J.midpoint - μ|) := by
  intro x hx; have hxlo := J.lo_le_of_mem hx; have hxhi := J.le_hi_of_mem hx
  rw [MVInterval.mem_toSet_iff, not_and_or] at hμ; rw [MVInterval.mem_toSet_iff] at hx
  rw [Set.mem_Icc, MVInterval.midpoint_def]
  rcases hμ with hnotlo | hnothi
  · cases hc : J.loClosed
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, not_lt] at hnotlo hx
      rw [abs_of_nonneg (by linarith [J.lo_le_hi])]; constructor <;> linarith
    · simp only [hc, ↓reduceIte, not_le] at hnotlo hx
      rw [abs_of_nonneg (by linarith [J.lo_le_hi])]; constructor <;> linarith
  · cases hc : J.hiClosed
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, not_lt] at hnothi hx
      rw [abs_of_nonpos (by linarith [J.lo_le_hi])]; constructor <;> linarith
    · simp only [hc, ↓reduceIte, not_le] at hnothi hx
      rw [abs_of_nonpos (by linarith [J.lo_le_hi])]; constructor <;> linarith

/-- Exact complement `J \ (-∞, b]` represented as a list of at most one `MVInterval`. -/
noncomputable def MVInterval.subIic (J : MVInterval) (b : ℝ) : List MVInterval :=
  if b < J.lo then [J] else if h : b < J.hi then [⟨b, J.hi, false, J.hiClosed, Or.inl h⟩] else []

lemma MVInterval.subIic_def (J : MVInterval) (b : ℝ) :
    J.subIic b = if b < J.lo then [J]
      else if h : b < J.hi then [⟨b, J.hi, false, J.hiClosed, Or.inl h⟩] else [] := rfl

lemma MVInterval.mem_subIic_subset (J : MVInterval) (b : ℝ) :
    ∀ K ∈ J.subIic b, K.toSet ⊆ J.toSet := by
  intro K hK; rw [MVInterval.subIic_def] at hK; split_ifs at hK with h1 h2
  · simp only [List.mem_singleton] at hK; subst hK; exact Set.Subset.rfl
  · simp only [List.mem_singleton] at hK; subst hK
    intro x hx; rw [MVInterval.mem_toSet_iff] at hx ⊢
    exact ⟨by cases J.loClosed <;> simp <;>
      linarith [(by simpa using hx.1 : b < x), not_lt.mp h1], hx.2⟩
  · simp at hK

lemma MVInterval.pairwise_lt_subIic (J : MVInterval) (b : ℝ) :
    (J.subIic b).Pairwise (fun K₁ K₂ ↦ K₂.Lt K₁) := by
  rw [MVInterval.subIic_def]; split_ifs <;> simp

lemma MVInterval.length_subIic_le (J : MVInterval) (b : ℝ) : (J.subIic b).length ≤ 1 := by
  rw [MVInterval.subIic_def]; split_ifs <;> simp

/-- Exact set-subtraction identity `(⋃ K ∈ J.subIic b, K.toSet) = J.toSet \ Set.Iic b`. -/
theorem MVInterval.iUnion_subIic (J : MVInterval) (b : ℝ) :
    (⋃ K ∈ J.subIic b, K.toSet) = J.toSet \ Set.Iic b := by
  ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_sdiff, Set.mem_Iic]; constructor
  · rintro ⟨K, hK, hxK⟩; refine ⟨J.mem_subIic_subset b K hK hxK, ?_⟩
    rw [MVInterval.subIic_def] at hK; split_ifs at hK with h1 h2
    · simp only [List.mem_singleton] at hK; subst hK; linarith [K.lo_le_of_mem hxK]
    · simp only [List.mem_singleton] at hK; subst hK
      rw [MVInterval.mem_toSet_iff] at hxK; linarith [(by simpa using hxK.1 : b < x)]
    · simp at hK
  · rintro ⟨hxJ, hnot⟩; rw [not_le] at hnot; rw [MVInterval.subIic_def]; split_ifs with h1 h2
    · exact ⟨J, by simp, hxJ⟩
    · refine ⟨⟨b, J.hi, false, J.hiClosed, Or.inl h2⟩, by simp, ?_⟩
      rw [MVInterval.mem_toSet_iff] at hxJ ⊢; exact ⟨by simp [hnot], hxJ.2⟩
    · exact absurd (lt_of_lt_of_le hnot (J.le_hi_of_mem hxJ)) h2

/-- A descendingly sorted, pairwise-disjoint finite union of nonempty bounded intervals. -/
@[ext]
structure MVDomain where
  /-- Descending list of nonempty bounded intervals (`J₂.Lt J₁` whenever `J₁` precedes `J₂`). -/
  intervals : List MVInterval
  /-- Strict descending ordering invariant. -/
  pairwise_lt : intervals.Pairwise (fun J₁ J₂ ↦ J₂.Lt J₁)

/-- Subset of `ℝ` represented by an `MVDomain`. -/
def MVDomain.toSet (D : MVDomain) : Set ℝ := {x : ℝ | ∃ J ∈ D.intervals, x ∈ J.toSet}

lemma MVDomain.toSet_def (D : MVDomain) :
    D.toSet = {x : ℝ | ∃ J ∈ D.intervals, x ∈ J.toSet} := rfl
lemma MVDomain.toSet_eq_iUnion (D : MVDomain) : D.toSet = ⋃ J ∈ D.intervals, J.toSet := by
  ext x; simp only [MVDomain.toSet_def, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
@[simp, grind =] lemma MVDomain.mem_toSet_iff (D : MVDomain) (x : ℝ) :
    x ∈ D.toSet ↔ ∃ J ∈ D.intervals, x ∈ J.toSet := Iff.rfl

/-- Classical decidability instance for membership in `MVDomain.toSet`. -/
noncomputable scoped instance instDecidableMemMVDomainToSet (D : MVDomain) (x : ℝ) :
    Decidable (x ∈ D.toSet) := Classical.propDecidable (x ∈ D.toSet)

@[simp, grind =] lemma MVDomain.toSet_of_nil {D : MVDomain} (hD : D.intervals = []) :
    D.toSet = ∅ := by ext x; simp [MVDomain.mem_toSet_iff, hD]

@[simp, grind =] lemma MVDomain.toSet_eq_empty_iff (D : MVDomain) :
    D.toSet = ∅ ↔ D.intervals = [] := by
  refine ⟨fun h ↦ ?_, MVDomain.toSet_of_nil⟩
  rcases D with ⟨_ | ⟨J, rest⟩, hpw⟩
  · rfl
  · exact absurd (Set.eq_empty_iff_forall_notMem.mp h J.midpoint
      ⟨J, List.mem_cons_self, J.midpoint_mem⟩) id

/-- Initial domain `MVDomain.init a b` representing `[a, b]` (or empty if `b < a`). -/
noncomputable def MVDomain.init (a b : ℝ) : MVDomain :=
  if h : a ≤ b then ⟨[MVInterval.closed a b h], List.pairwise_singleton _ _⟩
  else ⟨[], List.Pairwise.nil⟩

lemma MVDomain.init_def (a b : ℝ) : MVDomain.init a b =
    if h : a ≤ b then ⟨[MVInterval.closed a b h], List.pairwise_singleton _ _⟩
    else ⟨[], List.Pairwise.nil⟩ := rfl
@[simp, grind =] lemma MVDomain.init_intervals_of_le {a b : ℝ} (h : a ≤ b) :
    (MVDomain.init a b).intervals = [MVInterval.closed a b h] := by
  rw [MVDomain.init_def]; split_ifs; rfl
@[simp, grind =] lemma MVDomain.init_intervals_of_lt {a b : ℝ} (h : b < a) :
    (MVDomain.init a b).intervals = [] := by
  rw [MVDomain.init_def]; split_ifs with h' <;> first | exact absurd h' (not_le.mpr h) | rfl
@[simp, grind =] lemma MVDomain.init_toSet (a b : ℝ) : (MVDomain.init a b).toSet = Set.Icc a b := by
  rw [MVDomain.init]; split_ifs with h
  · ext x; simp only [MVDomain.mem_toSet_iff, List.mem_singleton, exists_eq_left,
      MVInterval.closed_toSet]
  · ext x; simp only [MVDomain.mem_toSet_iff, List.not_mem_nil, false_and, exists_false,
      Set.mem_Icc, false_iff, not_and, not_le]; exact fun ha ↦ lt_of_lt_of_le (not_le.mp h) ha
lemma MVDomain.init_intervals_ne_nil {a b : ℝ} (h : a ≤ b) :
    (MVDomain.init a b).intervals ≠ [] := by simp [MVDomain.init, h]
lemma MVDomain.init_length {a b : ℝ} (h : a ≤ b) :
    (MVDomain.init a b).intervals.length = 1 := by simp [MVDomain.init, h]

/-- Midpoint of the leading (highest) interval `J₁` of `D` (or `0` when `D` is empty). -/
noncomputable def MVDomain.firstMidpoint (D : MVDomain) : ℝ :=
  match D.intervals with | [] => 0 | J₁ :: _ => J₁.midpoint

lemma MVDomain.firstMidpoint_def (D : MVDomain) :
    D.firstMidpoint = match D.intervals with | [] => 0 | J₁ :: _ => J₁.midpoint := rfl
@[simp, grind =] lemma MVDomain.firstMidpoint_nil {D : MVDomain} (hD : D.intervals = []) :
    D.firstMidpoint = 0 := by rw [MVDomain.firstMidpoint_def, hD]
lemma MVDomain.firstMidpoint_cons (J₁ : MVInterval) (rest : List MVInterval)
    (hpw : (J₁ :: rest).Pairwise (fun A B ↦ B.Lt A)) :
    (MVDomain.mk (J₁ :: rest) hpw).firstMidpoint = J₁.midpoint := rfl
lemma MVDomain.firstMidpoint_of_intervals_eq {D : MVDomain} {J₁ : MVInterval}
    {rest : List MVInterval} (h : D.intervals = J₁ :: rest) : D.firstMidpoint = J₁.midpoint := by
  rw [MVDomain.firstMidpoint, h]
lemma MVDomain.firstMidpoint_mem {D : MVDomain} (hD : D.intervals ≠ []) :
    D.firstMidpoint ∈ D.toSet := by
  rcases D with ⟨_ | ⟨J₁, rest⟩, hpw⟩; · exact absurd rfl hD
  · exact ⟨J₁, List.mem_cons_self, J₁.midpoint_mem⟩

lemma MVDomain.pairwise_lt_flatMap (D : MVDomain) (f : MVInterval → List MVInterval)
    (hsub : ∀ J, ∀ K ∈ f J, K.toSet ⊆ J.toSet)
    (hpw : ∀ J, (f J).Pairwise (fun K₁ K₂ ↦ K₂.Lt K₁)) :
    (D.intervals.flatMap f).Pairwise (fun K₁ K₂ ↦ K₂.Lt K₁) := by
  rw [List.pairwise_flatMap]
  exact ⟨fun J _ ↦ hpw J, D.pairwise_lt.imp fun hlt K₁ hK₁ K₂ hK₂ ↦
    MVInterval.lt_of_subset hlt (hsub _ K₂ hK₂) (hsub _ K₁ hK₁)⟩

/-- Subtract the closed interval `[y - r, y + r]` from every interval in `D`. -/
noncomputable def MVDomain.shrink (D : MVDomain) (y r : ℝ) : MVDomain where
  intervals := D.intervals.flatMap (fun J ↦ J.subClosed (y - r) (y + r))
  pairwise_lt := D.pairwise_lt_flatMap (fun J ↦ J.subClosed (y - r) (y + r))
    (fun J ↦ J.mem_subClosed_subset (y - r) (y + r))
    (fun J ↦ J.pairwise_lt_subClosed (y - r) (y + r))

lemma MVDomain.shrink_def (D : MVDomain) (y r : ℝ) : D.shrink y r =
    ⟨D.intervals.flatMap (fun J ↦ J.subClosed (y - r) (y + r)), D.pairwise_lt_flatMap _
      (fun J ↦ J.mem_subClosed_subset (y - r) (y + r))
      (fun J ↦ J.pairwise_lt_subClosed (y - r) (y + r))⟩ := rfl
@[simp, grind =] lemma MVDomain.shrink_intervals (D : MVDomain) (y r : ℝ) :
    (D.shrink y r).intervals = D.intervals.flatMap (fun J ↦ J.subClosed (y - r) (y + r)) := rfl

private lemma MVDomain.flatMap_toSet {D : MVDomain} (f : MVInterval → List MVInterval) (S : Set ℝ)
    (hf : ∀ J : MVInterval, (⋃ K ∈ f J, K.toSet) = J.toSet \ S) :
    {x : ℝ | ∃ K ∈ D.intervals.flatMap f, x ∈ K.toSet} = D.toSet \ S := by
  ext x; simp only [Set.mem_ofPred_eq, List.mem_flatMap, MVDomain.mem_toSet_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨K, ⟨J, hJD, hKJ⟩, hxK⟩
    have hxU : x ∈ ⋃ K' ∈ f J, K'.toSet := Set.mem_iUnion₂.mpr ⟨K, hKJ, hxK⟩
    rw [hf J] at hxU; exact ⟨⟨J, hJD, hxU.1⟩, hxU.2⟩
  · rintro ⟨⟨J, hJD, hxJ⟩, hxnot⟩
    have hxU : x ∈ ⋃ K' ∈ f J, K'.toSet := by rw [hf J]; exact ⟨hxJ, hxnot⟩
    obtain ⟨K, hKJ, hxK⟩ := Set.mem_iUnion₂.mp hxU; exact ⟨K, ⟨J, hJD, hKJ⟩, hxK⟩

/-- Exact set-subtraction invariant for `MVDomain.shrink`:
`(D.shrink y r).toSet = D.toSet \ Set.Icc (y - r) (y + r)`. -/
theorem MVDomain.shrink_toSet (D : MVDomain) (y r : ℝ) :
    (D.shrink y r).toSet = D.toSet \ Set.Icc (y - r) (y + r) :=
  MVDomain.flatMap_toSet _ _ (fun J ↦ J.iUnion_subClosed (y - r) (y + r))

lemma MVDomain.shrink_toSet_subset (D : MVDomain) (y r : ℝ) :
    (D.shrink y r).toSet ⊆ D.toSet := by rw [MVDomain.shrink_toSet]; exact Set.sdiff_subset

/-- Subtract the left-infinite interval `(-∞, b]` from every interval in `D`. -/
noncomputable def MVDomain.shrinkLeft (D : MVDomain) (b : ℝ) : MVDomain where
  intervals := D.intervals.flatMap (fun J ↦ J.subIic b)
  pairwise_lt := D.pairwise_lt_flatMap (fun J ↦ J.subIic b)
    (fun J ↦ J.mem_subIic_subset b) (fun J ↦ J.pairwise_lt_subIic b)

lemma MVDomain.shrinkLeft_def (D : MVDomain) (b : ℝ) : D.shrinkLeft b =
    ⟨D.intervals.flatMap (fun J ↦ J.subIic b), D.pairwise_lt_flatMap (fun J ↦ J.subIic b)
      (fun J ↦ J.mem_subIic_subset b) (fun J ↦ J.pairwise_lt_subIic b)⟩ := rfl
@[simp, grind =] lemma MVDomain.shrinkLeft_intervals (D : MVDomain) (b : ℝ) :
    (D.shrinkLeft b).intervals = D.intervals.flatMap (fun J ↦ J.subIic b) := rfl

/-- Exact set-subtraction invariant for `MVDomain.shrinkLeft`:
`(D.shrinkLeft b).toSet = D.toSet \ Set.Iic b`. -/
theorem MVDomain.shrinkLeft_toSet (D : MVDomain) (b : ℝ) :
    (D.shrinkLeft b).toSet = D.toSet \ Set.Iic b :=
  MVDomain.flatMap_toSet _ _ (fun J ↦ J.iUnion_subIic b)

lemma MVDomain.shrinkLeft_toSet_subset (D : MVDomain) (b : ℝ) :
    (D.shrinkLeft b).toSet ⊆ D.toSet := by rw [MVDomain.shrinkLeft_toSet]; exact Set.sdiff_subset

private lemma list_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β)
    (hle : ∀ x ∈ l, (f x).length ≤ 1) : (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hle a List.mem_cons_self
    have := ih (fun x hx ↦ hle x (List.mem_cons_of_mem a hx)); omega

lemma MVDomain.shrinkLeft_length_le (D : MVDomain) (b : ℝ) :
    (D.shrinkLeft b).intervals.length ≤ D.intervals.length :=
  list_length_flatMap_le D.intervals (fun J ↦ J.subIic b) (fun J _ ↦ J.length_subIic_le b)

/-- Termination potential `D.intervals.length + 2 * |means ∩ D.toSet|`. -/
noncomputable def MVDomain.activeCount (D : MVDomain) (means : Finset ℝ) : ℕ :=
  D.intervals.length + 2 * (means.filter (· ∈ D.toSet)).card

lemma MVDomain.activeCount_def (D : MVDomain) (means : Finset ℝ) :
    D.activeCount means = D.intervals.length + 2 * (means.filter (· ∈ D.toSet)).card := rfl

private lemma shrink_rest_length_le (J₁ : MVInterval) (rest : List MVInterval)
    (hpw : (J₁ :: rest).Pairwise (fun A B ↦ B.Lt A)) (μ : ℝ) :
    (rest.flatMap (fun J ↦ J.subClosed (J₁.midpoint - |J₁.midpoint - μ|)
      (J₁.midpoint + |J₁.midpoint - μ|))).length ≤ rest.length := by
  refine list_length_flatMap_le rest _ fun J hJ ↦ ?_
  have hJhi : J.hi ≤ J₁.lo := ((List.pairwise_cons.mp hpw).1 J hJ).elim le_of_lt (fun h ↦ h.1.le)
  have hmid : J₁.lo ≤ J₁.midpoint := J₁.lo_le_of_mem J₁.midpoint_mem
  exact MVInterval.length_subClosed_le_one_of_hi_le (by linarith [abs_nonneg (J₁.midpoint - μ)])

/-- When `μ` lies in the leading interval `J₁` of `D`, shrinking by `[y - |y - μ|, y + |y - μ|]`
removes `μ` from `D.toSet` and increases the interval count by at most `1`. -/
theorem MVDomain.shrink_mem_head {D : MVDomain} (hD : D.intervals ≠ []) {μ : ℝ}
    (hμ : μ ∈ (D.intervals.head hD).toSet) : let y := D.firstMidpoint; let D' := D.shrink y |y - μ|
    μ ∈ D.toSet ∧ μ ∉ D'.toSet ∧ D'.intervals.length ≤ D.intervals.length + 1 := by
  rcases D with ⟨_ | ⟨J₁, rest⟩, hpw⟩; · exact absurd rfl hD
  · dsimp only [List.head_cons] at hμ
    have hμnot : μ ∉ ((MVDomain.mk (J₁ :: rest) hpw).shrink
        J₁.midpoint |J₁.midpoint - μ|).toSet := by
      rw [MVDomain.shrink_toSet, Set.mem_sdiff, not_and, Set.mem_Icc]
      exact fun _ ↦ not_not.mpr ⟨by linarith [le_abs_self (J₁.midpoint - μ)],
        by linarith [neg_le_abs (J₁.midpoint - μ)]⟩
    have hlen : ((MVDomain.mk (J₁ :: rest) hpw).shrink J₁.midpoint
        |J₁.midpoint - μ|).intervals.length ≤ (J₁ :: rest).length + 1 := by
      simp only [MVDomain.shrink, List.flatMap_cons, List.length_append, List.length_cons]
      have := J₁.length_subClosed_le (J₁.midpoint - |J₁.midpoint - μ|)
        (J₁.midpoint + |J₁.midpoint - μ|); have := shrink_rest_length_le J₁ rest hpw μ; omega
    exact ⟨⟨J₁, List.mem_cons_self, hμ⟩, hμnot, hlen⟩

/-- When `μ` does not lie in the leading interval `J₁` of `D`, shrinking by
`[y - |y - μ|, y + |y - μ|]` completely deletes `J₁` without splitting any lower interval. -/
theorem MVDomain.shrink_not_mem_head {D : MVDomain} (hD : D.intervals ≠ []) {μ : ℝ}
    (hμ : μ ∉ (D.intervals.head hD).toSet) :
    let y := D.firstMidpoint; let D' := D.shrink y |y - μ|
    D'.intervals.length + 1 ≤ D.intervals.length := by
  rcases D with ⟨_ | ⟨J₁, rest⟩, hpw⟩; · exact absurd rfl hD
  · dsimp only [List.head_cons] at hμ
    have hnil := MVInterval.subClosed_eq_nil_of_subset (MVInterval.subset_Icc_of_not_mem hμ)
    simp only [MVDomain.shrink, MVDomain.firstMidpoint_cons, List.flatMap_cons, hnil,
      List.nil_append, List.length_cons]; have := shrink_rest_length_le J₁ rest hpw μ; omega

/-- Potential drop under `MVDomain.shrink`: for any nonempty `D` and `μ ∈ means`,
`activeCount` strictly decreases by at least `1`. -/
theorem MVDomain.activeCount_shrink_lt {D : MVDomain} (hD : D.intervals ≠ [])
    {means : Finset ℝ} {μ : ℝ} (hμ : μ ∈ means) : let y := D.firstMidpoint
    let D' := D.shrink y |y - μ|; D'.activeCount means + 1 ≤ D.activeCount means := by
  dsimp only; rw [MVDomain.activeCount_def, MVDomain.activeCount_def]
  have hsub : means.filter (· ∈ (D.shrink D.firstMidpoint |D.firstMidpoint - μ|).toSet) ⊆
      means.filter (· ∈ D.toSet) := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, D.shrink_toSet_subset D.firstMidpoint |D.firstMidpoint - μ| hx.2⟩
  by_cases hhead : μ ∈ (D.intervals.head hD).toSet
  · obtain ⟨hμD, hμnot, hlen⟩ := MVDomain.shrink_mem_head hD hhead
    have hssub : means.filter (· ∈ (D.shrink D.firstMidpoint |D.firstMidpoint - μ|).toSet) ⊂
        means.filter (· ∈ D.toSet) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
      have h1 : μ ∈ means.filter (· ∈ D.toSet) := Finset.mem_filter.mpr ⟨hμ, hμD⟩
      rw [← heq, Finset.mem_filter] at h1; exact hμnot h1.2⟩
    have := Finset.card_lt_card hssub; omega
  · have := MVDomain.shrink_not_mem_head hD hhead; have := Finset.card_le_card hsub; omega

lemma MVDomain.activeCount_shrinkLeft_le (D : MVDomain) (b : ℝ) (means : Finset ℝ) :
    (D.shrinkLeft b).activeCount means ≤ D.activeCount means := by
  rw [MVDomain.activeCount_def, MVDomain.activeCount_def]; have := D.shrinkLeft_length_le b
  have : (means.filter (· ∈ (D.shrinkLeft b).toSet)).card ≤
      (means.filter (· ∈ D.toSet)).card := Finset.card_le_card fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, D.shrinkLeft_toSet_subset b hx.2⟩
  omega

/-- Combined potential drop for left-truncated domain shrinking (`shrink` followed by `shrinkLeft`).
-/
theorem MVDomain.activeCount_shrink_shrinkLeft_lt {D : MVDomain} (hD : D.intervals ≠ [])
    {means : Finset ℝ} {μ : ℝ} (hμ : μ ∈ means) (b : ℝ) :
    let y := D.firstMidpoint; let D'' := (D.shrink y |y - μ|).shrinkLeft b
    D''.activeCount means + 1 ≤ D.activeCount means :=
  Nat.le_trans (Nat.add_le_add_right (MVDomain.activeCount_shrinkLeft_le _ b means) 1)
    (MVDomain.activeCount_shrink_lt hD hμ)

end IntervalAndDomain

end Papers.arxiv_2302_13710
