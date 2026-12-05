module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Chase, James Freitag, Lev Reyzin,
   "Applications of Littlestone dimension to query learning and to compression",
   arXiv:2310.04812 (v1), https://arxiv.org/abs/2310.04812v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Littlestone
public import PaperLib.Probability.Decision.OnlineRegret.LittlestoneApprox
public import PaperLib.Probability.Decision.OnlineRegret.SampleCompression

import Mathlib.Tactic.FinCases

/-!
# Compression Schemes and Stability (Section 4)

This module formalizes Section 4 of Chase, Freitag, and Reyzin,
*Applications of Littlestone dimension to query learning and to compression* (`arXiv:2310.04812v1`),
proving that any concept class $\mathcal{C}$ of Littlestone dimension $d$ admits an extended
$d$-compression scheme with at most $d + 1$ reconstruction functions (Theorem 4.4), answering a
question of Johnson and Laskowski, using the canonical compression
scheme API (`FinPartialConcept`, `finRestrictions`, `CompressionScheme`, `HasCompression`,
`HasBoundedCompression`) from `PaperLib.Probability.Decision.OnlineRegret.SampleCompression`.

## Main declarations

- `Papers.arxiv_2310_04812.conceptSlice`,
  `Papers.arxiv_2310_04812.IsExceptionalFor`,
  `Papers.arxiv_2310_04812.eq_of_isExceptionalFor`: Definition 4.2 (concept slices
  $\mathcal{C}_{(a, b)}$, exceptional partial functions, and uniqueness on a fixed finite domain).
- `Papers.arxiv_2310_04812.canonicalPartial`,
  `Papers.arxiv_2310_04812.canonicalTotal`,
  `Papers.arxiv_2310_04812.canonicalPartial_eq_some_of_isExceptionalFor`,
  `Papers.arxiv_2310_04812.canonicalTotal_eq_of_isExceptionalFor`: Definition 4.3 (the canonical
  partial function $f_{\mathcal{C}}$ and its extension of any exceptional partial concept).
- `Papers.arxiv_2310_04812.multiSlice`,
  `Papers.arxiv_2310_04812.exists_compressionScheme_card_le_succ`,
  `Papers.arxiv_2310_04812.hasBoundedCompression_littlestoneDim`,
  `Papers.arxiv_2310_04812.hasCompression_littlestoneDim`: Theorem 4.4,
  constructing an extended $d$-compression scheme with at most $d + 1$ reconstruction functions for
  any concept class of Littlestone dimension $d$.
-/

public section

namespace Papers.arxiv_2310_04812

open ProbabilityTheory

/-! ### Concept Slices and Exceptional Partial Functions (Definitions 4.2 and 4.3) -/

/-- The slice $\mathcal{C}_{(a, b)} := \{g \in \mathcal{C} \mid g(a) = b\}$ of a concept class
$\mathcal{C}$ fixing the value at $a \in X$ to $b \in \mathrm{Bool}$ (Definition 4.2). -/
def conceptSlice {X : Type*} (C : Set (X → Bool)) (a : X) (b : Bool) : Set (X → Bool) :=
  {g ∈ C | g a = b}

/-- Unfolding formula for `conceptSlice`. -/
lemma conceptSlice_def {X : Type*} (C : Set (X → Bool)) (a : X) (b : Bool) :
    conceptSlice C a b = {g ∈ C | g a = b} := by
  unfold conceptSlice; rfl

/-- Membership characterization for `conceptSlice`. -/
@[simp]
lemma mem_conceptSlice_iff {X : Type*} {C : Set (X → Bool)} {a : X} {b : Bool} {g : X → Bool} :
    g ∈ conceptSlice C a b ↔ g ∈ C ∧ g a = b := by
  rw [conceptSlice_def]; rfl

/-- Every slice $\mathcal{C}_{(a, b)}$ is a subset of $\mathcal{C}$. -/
lemma conceptSlice_subset {X : Type*} (C : Set (X → Bool)) (a : X) (b : Bool) :
    conceptSlice C a b ⊆ C := fun _ hg ↦ (mem_conceptSlice_iff.mp hg).1

/-- If shatterable depths for $\mathcal{C}$ are bounded above, then shatterable depths for any
slice $\mathcal{C}_{(a, b)}$ are bounded above. -/
lemma bddAbove_conceptSlice {X : Type*} {C : Set (X → Bool)} {a : X} {b : Bool}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) :
    BddAbove {k : ℕ | HasLittlestoneDimGe (conceptSlice C a b) k} :=
  hbdd.mono fun _ hk ↦ hk.mono_set (conceptSlice_subset C a b)

/-- Slicing a concept class cannot increase its Littlestone dimension. -/
lemma littlestoneDim_conceptSlice_le {X : Type*} {C : Set (X → Bool)} (a : X) (b : Bool)
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) :
    littlestoneDim (conceptSlice C a b) ≤ littlestoneDim C :=
  littlestoneDim_mono_set (conceptSlice_subset C a b) hbdd

/-- When shatterable depths for $\mathcal{C}$ are bounded above, a slice $\mathcal{C}_{(a, b)}$ is
nonempty and has Littlestone dimension equal to $\mathrm{Ldim}(\mathcal{C})$ if and only if
$\mathcal{C}_{(a, b)}$ shatters a mistake tree of depth $\mathrm{Ldim}(\mathcal{C})$. -/
lemma slice_nonempty_and_littlestoneDim_eq_iff {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) (a : X) (b : Bool) :
    ((conceptSlice C a b).Nonempty ∧ littlestoneDim (conceptSlice C a b) = littlestoneDim C) ↔
      HasLittlestoneDimGe (conceptSlice C a b) (littlestoneDim C) := by
  have hbdd_s := bddAbove_conceptSlice (a := a) (b := b) hbdd
  refine ⟨fun ⟨hne, heq⟩ ↦ (le_littlestoneDim_iff hne hbdd_s).mp heq.symm.le, fun hge ↦ ?_⟩
  have hne : (conceptSlice C a b).Nonempty :=
    hasLittlestoneDimGe_zero_iff.mp (hge.anti_depth (Nat.zero_le _))
  exact ⟨hne, le_antisymm (littlestoneDim_conceptSlice_le a b hbdd)
    ((le_littlestoneDim_iff hne hbdd_s).mpr hge)⟩

/-- At any query point $a \in X$, the `false`-slice $\mathcal{C}_{(a, 0)}$ and `true`-slice
$\mathcal{C}_{(a, 1)}$ cannot both be nonempty of Littlestone dimension
$\mathrm{Ldim}(\mathcal{C})$. -/
lemma not_both_slice_littlestoneDim_eq {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) (a : X) :
    ¬ (((conceptSlice C a false).Nonempty ∧
        littlestoneDim (conceptSlice C a false) = littlestoneDim C) ∧
      ((conceptSlice C a true).Nonempty ∧
        littlestoneDim (conceptSlice C a true) = littlestoneDim C)) := by
  rintro ⟨h0, h1⟩
  have hge0 := (slice_nonempty_and_littlestoneDim_eq_iff hbdd a false).mp h0
  have hge1 := (slice_nonempty_and_littlestoneDim_eq_iff hbdd a true).mp h1
  exact (littlestoneDim_le_iff hbdd).mp le_rfl (hasLittlestoneDimGe_succ_iff.mpr ⟨a, hge0, hge1⟩)

/-- **Definition 4.2**: A finite partial concept $f$ is *exceptional* for $\mathcal{C}$ (where
$\mathrm{Ldim}(\mathcal{C}) = d$) if for every $a \in \mathrm{dom}(f)$, the slice
$\mathcal{C}_{(a, f(a))}$ is nonempty and has Littlestone dimension
$d = \mathrm{Ldim}(\mathcal{C})$. -/
def IsExceptionalFor {X : Type*} (C : Set (X → Bool)) (f : FinPartialConcept X) : Prop :=
  ∀ a : f.dom, (conceptSlice C a.1 (f.toFun a)).Nonempty ∧
    littlestoneDim (conceptSlice C a.1 (f.toFun a)) = littlestoneDim C

/-- Unfolding formula for `IsExceptionalFor`. -/
lemma isExceptionalFor_def {X : Type*} (C : Set (X → Bool)) (f : FinPartialConcept X) :
    IsExceptionalFor C f = (∀ a : f.dom, (conceptSlice C a.1 (f.toFun a)).Nonempty ∧
      littlestoneDim (conceptSlice C a.1 (f.toFun a)) = littlestoneDim C) := by
  unfold IsExceptionalFor; rfl

/-- If $\mathcal{C}$ has finite Littlestone dimension, then on any finite domain
$F \subseteq X$ there is at most one finite partial concept $f$ with $\mathrm{dom}(f) = F$ that is
exceptional for $\mathcal{C}$. -/
theorem eq_of_isExceptionalFor {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    {f₁ f₂ : FinPartialConcept X} (hdom : f₁.dom = f₂.dom)
    (h₁ : IsExceptionalFor C f₁) (h₂ : IsExceptionalFor C f₂) : f₁ = f₂ := by
  refine FinPartialConcept.eq_of_dom_eq hdom fun x hx ↦ ?_
  have hx₁ := h₁ ⟨x, hx⟩; have hx₂ := h₂ ⟨x, hdom ▸ hx⟩; by_contra hne
  cases hb₁ : f₁.toFun ⟨x, hx⟩ <;> cases hb₂ : f₂.toFun ⟨x, hdom ▸ hx⟩
  · exact hne (hb₁.trans hb₂.symm)
  · rw [hb₁] at hx₁; rw [hb₂] at hx₂; exact not_both_slice_littlestoneDim_eq hbdd x ⟨hx₁, hx₂⟩
  · rw [hb₁] at hx₁; rw [hb₂] at hx₂; exact not_both_slice_littlestoneDim_eq hbdd x ⟨hx₂, hx₁⟩
  · exact hne (hb₁.trans hb₂.symm)

/-- When $\mathrm{Ldim}(\mathcal{C}) = 0$, every finite partial concept
$f \in \mathcal{C}_{\mathrm{fin}}$ is exceptional for $\mathcal{C}$. -/
lemma isExceptionalFor_of_littlestoneDim_eq_zero {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    (hd : littlestoneDim C = 0) {f : FinPartialConcept X} (hf : f ∈ finRestrictions C) :
    IsExceptionalFor C f := by
  obtain ⟨g, hg, hgf⟩ := mem_finRestrictions_iff.mp hf
  intro a; have := littlestoneDim_conceptSlice_le a.1 (f.toFun a) hbdd
  exact ⟨⟨g, hg, hgf a⟩, by omega⟩

/-- **Definition 4.3**: The canonical partial function
$f_{\mathcal{C}} : X \to \mathrm{Option}\,\mathrm{Bool}$ of a concept class $\mathcal{C}$ of
Littlestone dimension $d$, taking value `some false` ($0$) when
$\mathrm{Ldim}(\mathcal{C}_{(x, 0)}) = d$, `some true` ($1$) when
$\mathrm{Ldim}(\mathcal{C}_{(x, 1)}) = d$, and `none` (undefined) otherwise. -/
noncomputable def canonicalPartial {X : Type*} (C : Set (X → Bool)) (x : X) : Option Bool := by
  classical
  exact if (conceptSlice C x false).Nonempty ∧
      littlestoneDim (conceptSlice C x false) = littlestoneDim C then some false
    else if (conceptSlice C x true).Nonempty ∧
      littlestoneDim (conceptSlice C x true) = littlestoneDim C then some true
    else none

/-- Total Boolean function extending $f_{\mathcal{C}}$ (`canonicalPartial C`), defaulting to
`false` at points where $f_{\mathcal{C}}$ is undefined. -/
noncomputable def canonicalTotal {X : Type*} (C : Set (X → Bool)) (x : X) : Bool :=
  (canonicalPartial C x).getD false

/-- Unfolding formula for `canonicalTotal`. -/
lemma canonicalTotal_def {X : Type*} (C : Set (X → Bool)) (x : X) :
    canonicalTotal C x = (canonicalPartial C x).getD false := by
  unfold canonicalTotal; rfl

/-- **Line 377**: The canonical partial function $f_{\mathcal{C}}$ extends any finite partial
concept $f$ that is exceptional for $\mathcal{C}$. -/
theorem canonicalPartial_eq_some_of_isExceptionalFor {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    {f : FinPartialConcept X} (hexc : IsExceptionalFor C f) (a : f.dom) :
    canonicalPartial C a.1 = some (f.toFun a) := by
  classical
  unfold canonicalPartial; have ha := hexc a
  cases hfa : f.toFun a
  · rw [hfa] at ha; simp [ha]
  · rw [hfa] at ha
    have hnot0 : ¬ ((conceptSlice C a.1 false).Nonempty ∧
        littlestoneDim (conceptSlice C a.1 false) = littlestoneDim C) :=
      fun h0 ↦ not_both_slice_littlestoneDim_eq hbdd a.1 ⟨h0, ha⟩
    simp [hnot0, ha]

/-- The totalized canonical function `canonicalTotal C` agrees with any finite partial concept $f$
exceptional for $\mathcal{C}$ at every point of $\mathrm{dom}(f)$. -/
theorem canonicalTotal_eq_of_isExceptionalFor {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    {f : FinPartialConcept X} (hexc : IsExceptionalFor C f) (a : f.dom) :
    canonicalTotal C a.1 = f.toFun a := by
  rw [canonicalTotal_def, canonicalPartial_eq_some_of_isExceptionalFor hbdd hexc a]; rfl

/-! ### Multi-Sliced Classes and the Greedy Compression Algorithm (Theorem 4.4) -/

/-- The multi-sliced concept class
$\mathcal{C}_{(\bar{a}, \bar{d})} := \{g \in \mathcal{C} \mid
  (\forall a \in \bar{a},\, g(a) = 1) \wedge (\forall b \in \bar{d},\, g(b) = 0)\}$
used in the proof of Theorem 4.4. -/
def multiSlice {X : Type*} (C : Set (X → Bool)) (aList dList : List X) : Set (X → Bool) :=
  {g ∈ C | (∀ a ∈ aList, g a = true) ∧ (∀ b ∈ dList, g b = false)}

/-- Unfolding formula for `multiSlice`. -/
lemma multiSlice_def {X : Type*} (C : Set (X → Bool)) (aList dList : List X) :
    multiSlice C aList dList =
      {g ∈ C | (∀ a ∈ aList, g a = true) ∧ (∀ b ∈ dList, g b = false)} := by
  unfold multiSlice; rfl

/-- Membership characterization for `multiSlice`. -/
@[simp]
lemma mem_multiSlice_iff {X : Type*} {C : Set (X → Bool)} {aList dList : List X}
    {g : X → Bool} :
    g ∈ multiSlice C aList dList ↔
      g ∈ C ∧ (∀ a ∈ aList, g a = true) ∧ (∀ b ∈ dList, g b = false) := by
  rw [multiSlice_def]; rfl

/-- On empty lists, `multiSlice C [] []` is $\mathcal{C}$. -/
@[simp]
lemma multiSlice_nil_nil {X : Type*} (C : Set (X → Bool)) :
    multiSlice C [] [] = C := by ext g; simp

/-- Every multi-slice $\mathcal{C}_{(\bar{a}, \bar{d})}$ is a subset of $\mathcal{C}$. -/
lemma multiSlice_subset {X : Type*} (C : Set (X → Bool)) (aList dList : List X) :
    multiSlice C aList dList ⊆ C := fun _ hg ↦ (mem_multiSlice_iff.mp hg).1

/-- On a single positive constraint `[c]` and empty negative list `[]`, `multiSlice` reduces to
`conceptSlice C c true`. -/
lemma multiSlice_singleton_nil {X : Type*} (C : Set (X → Bool)) (c : X) :
    multiSlice C [c] [] = conceptSlice C c true := by ext g; simp

/-- On an empty positive list `[]` and a single negative constraint `[c]`, `multiSlice` reduces to
`conceptSlice C c false`. -/
lemma multiSlice_nil_singleton {X : Type*} (C : Set (X → Bool)) (c : X) :
    multiSlice C [] [c] = conceptSlice C c false := by ext g; simp

/-- Slicing `multiSlice C aList dList` at `(x, true)` appends `x` to `aList`. -/
lemma conceptSlice_multiSlice_true {X : Type*} (C : Set (X → Bool)) (aList dList : List X)
    (x : X) :
    conceptSlice (multiSlice C aList dList) x true = multiSlice C (aList ++ [x]) dList := by
  ext g; simp only [mem_conceptSlice_iff, mem_multiSlice_iff, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨⟨hg, ha, hd⟩, hx⟩ ↦ ⟨hg, by rintro a (ha' | rfl); exacts [ha a ha', hx], hd⟩,
    fun ⟨hg, ha, hd⟩ ↦ ⟨⟨hg, fun a ha' ↦ ha a (Or.inl ha'), hd⟩, ha x (Or.inr rfl)⟩⟩

/-- Slicing `multiSlice C aList dList` at `(x, false)` appends `x` to `dList`. -/
lemma conceptSlice_multiSlice_false {X : Type*} (C : Set (X → Bool)) (aList dList : List X)
    (x : X) :
    conceptSlice (multiSlice C aList dList) x false = multiSlice C aList (dList ++ [x]) := by
  ext g; simp only [mem_conceptSlice_iff, mem_multiSlice_iff, List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨⟨hg, ha, hd⟩, hx⟩ ↦ ⟨hg, ha, by rintro b (hd' | rfl); exacts [hd b hd', hx]⟩,
    fun ⟨hg, ha, hd⟩ ↦ ⟨⟨hg, ha, fun b hd' ↦ hd b (Or.inl hd')⟩, hd x (Or.inr rfl)⟩⟩

/-- If shatterable depths for $\mathcal{C}$ are bounded above, then shatterable depths for any
multi-slice $\mathcal{C}_{(\bar{a}, \bar{d})}$ are bounded above. -/
lemma bddAbove_multiSlice {X : Type*} {C : Set (X → Bool)} (aList dList : List X)
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) :
    BddAbove {k : ℕ | HasLittlestoneDimGe (multiSlice C aList dList) k} :=
  hbdd.mono fun _ hk ↦ hk.mono_set (multiSlice_subset C aList dList)

/-- Single step of the greedy compression algorithm from Theorem 4.4 (lines 393–408). -/
private noncomputable def greedyStep {X : Type*} (C : Set (X → Bool)) (f : FinPartialConcept X)
    (st : List X × List X) : List X × List X := by
  classical
  let C' := multiSlice C st.1 st.2
  exact if h : ∃ a : f.dom, littlestoneDim (conceptSlice C' a.1 (f.toFun a)) < littlestoneDim C'
    then
      let a := Classical.choose h
      if f.toFun a then (st.1 ++ [a.1], st.2) else (st.1, st.2 ++ [a.1])
    else st

/-- Iterated greedy compression trace of Theorem 4.4 run for $k$ steps starting from
$(\emptyset, \emptyset)$. -/
private noncomputable def greedyRun {X : Type*} (C : Set (X → Bool)) (f : FinPartialConcept X) :
    ℕ → List X × List X
  | 0 => ([], [])
  | k + 1 => greedyStep C f (greedyRun C f k)

private lemma not_mem_of_lt_littlestoneDim_multiSlice {X : Type*} {C : Set (X → Bool)}
    {aList dList : List X} {f : FinPartialConcept X}
    (hf : f ∈ finRestrictions (multiSlice C aList dList)) (a : f.dom)
    (hlt : littlestoneDim (conceptSlice (multiSlice C aList dList) a.1 (f.toFun a)) <
      littlestoneDim (multiSlice C aList dList)) :
    a.1 ∉ aList ∧ a.1 ∉ dList := by
  obtain ⟨g, ⟨hgC, hgA, hgD⟩, hgf⟩ := mem_finRestrictions_iff.mp hf
  refine ⟨fun ha ↦ ?_, fun hd ↦ ?_⟩
  · have hfa : f.toFun a = true := by rw [← hgf a, hgA a.1 ha]
    have heq : conceptSlice (multiSlice C aList dList) a.1 (f.toFun a) =
        multiSlice C aList dList := by
      ext h; simp only [conceptSlice, Set.mem_sep_iff, and_iff_left_iff_imp]
      intro hh; rw [hfa, hh.2.1 a.1 ha]
    rw [heq] at hlt; exact lt_irrefl _ hlt
  · have hfa : f.toFun a = false := by rw [← hgf a, hgD a.1 hd]
    have heq : conceptSlice (multiSlice C aList dList) a.1 (f.toFun a) =
        multiSlice C aList dList := by
      ext h; simp only [conceptSlice, Set.mem_sep_iff, and_iff_left_iff_imp]
      intro hh; rw [hfa, hh.2.2 a.1 hd]
    rw [heq] at hlt; exact lt_irrefl _ hlt

private lemma isExceptionalFor_of_not_exists_lt {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) {f : FinPartialConcept X}
    (hf : f ∈ finRestrictions C)
    (hnot : ¬ ∃ a : f.dom, littlestoneDim (conceptSlice C a.1 (f.toFun a)) < littlestoneDim C) :
    IsExceptionalFor C f := by
  obtain ⟨g, hg, hgf⟩ := mem_finRestrictions_iff.mp hf; intro a
  have hle := littlestoneDim_conceptSlice_le a.1 (f.toFun a) hbdd
  have hge : ¬ littlestoneDim (conceptSlice C a.1 (f.toFun a)) < littlestoneDim C :=
    fun hlt ↦ hnot ⟨a, hlt⟩
  exact ⟨⟨g, hg, hgf a⟩, by omega⟩

private lemma nodup_append_singleton {X : Type*} :
    ∀ {l : List X} {x : X}, l.Nodup → x ∉ l → (l ++ [x]).Nodup
  | [], x, _, _ => List.nodup_singleton x
  | y :: ys, x, hnd, hx => by
    rw [List.cons_append, List.nodup_cons]; rw [List.nodup_cons] at hnd
    rw [List.mem_cons, not_or] at hx; refine ⟨?_, nodup_append_singleton hnd.2 hx.2⟩
    rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨hnd.1, Ne.symm hx.1⟩

private lemma nodup_append_left_singleton {X : Type*} :
    ∀ {l₁ l₂ : List X} {x : X}, (l₁ ++ l₂).Nodup → x ∉ l₁ → x ∉ l₂ →
      ((l₁ ++ [x]) ++ l₂).Nodup
  | [], l₂, x, h, _, hx₂ => by simpa using List.nodup_cons.mpr ⟨hx₂, h⟩
  | y :: ys, l₂, x, h, hx₁, hx₂ => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton] at h ⊢
    rw [List.mem_cons, not_or] at hx₁
    refine ⟨?_, nodup_append_left_singleton h.2 hx₁.2 hx₂⟩
    rintro ((hy | rfl) | hy)
    · exact h.1 (Or.inl hy)
    · exact hx₁.1 rfl
    · exact h.1 (Or.inr hy)

private lemma nodup_append_right_singleton {X : Type*} {l₁ l₂ : List X} {x : X}
    (h : (l₁ ++ l₂).Nodup) (hx₁ : x ∉ l₁) (hx₂ : x ∉ l₂) :
    (l₁ ++ (l₂ ++ [x])).Nodup := by
  rw [← List.append_assoc]; exact nodup_append_singleton h (by simp [hx₁, hx₂])

private lemma greedyRun_invariants {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    {f : FinPartialConcept X} (hf : f ∈ finRestrictions C) (k : ℕ) :
    f ∈ finRestrictions (multiSlice C (greedyRun C f k).1 (greedyRun C f k).2) ∧
    (greedyRun C f k).1.length + (greedyRun C f k).2.length ≤ k ∧
    littlestoneDim (multiSlice C (greedyRun C f k).1 (greedyRun C f k).2) +
      ((greedyRun C f k).1.length + (greedyRun C f k).2.length) ≤ littlestoneDim C ∧
    ((greedyRun C f k).1.length + (greedyRun C f k).2.length < k →
      IsExceptionalFor (multiSlice C (greedyRun C f k).1 (greedyRun C f k).2) f) ∧
    ((greedyRun C f k).1 ++ (greedyRun C f k).2).Nodup ∧
    (∀ x ∈ (greedyRun C f k).1, x ∈ f.dom) ∧
    (∀ x ∈ (greedyRun C f k).2, x ∈ f.dom) := by
  classical
  induction k with
  | zero =>
    dsimp [greedyRun]
    exact ⟨by simpa using hf, le_rfl, by simp, fun h ↦ by omega, List.nodup_nil, by simp, by simp⟩
  | succ k ih =>
    have hrun : greedyRun C f (k + 1) = greedyStep C f (greedyRun C f k) := rfl
    rw [hrun]; set st := greedyRun C f k
    obtain ⟨hf_k, hlen_k, hdim_k, hexc_k, hnodup_k, hdom1_k, hdom2_k⟩ := ih
    let C' := multiSlice C st.1 st.2
    by_cases h : ∃ a : f.dom,
        littlestoneDim (conceptSlice C' a.1 (f.toFun a)) < littlestoneDim C'
    · set a := Classical.choose h
      have ha_lt : littlestoneDim (conceptSlice C' a.1 (f.toFun a)) < littlestoneDim C' :=
        Classical.choose_spec h
      have hnot_exc : ¬ IsExceptionalFor C' f := fun hexc ↦ (ne_of_lt ha_lt) (hexc a).2
      have hlen_eq : st.1.length + st.2.length = k := by
        by_contra hne; exact hnot_exc (hexc_k (by omega))
      have hnot_mem := not_mem_of_lt_littlestoneDim_multiSlice hf_k a ha_lt
      have hf_slice : f ∈ finRestrictions (conceptSlice C' a.1 (f.toFun a)) :=
        let ⟨g, hg, hgf⟩ := mem_finRestrictions_iff.mp hf_k
        mem_finRestrictions_iff.mpr ⟨g, ⟨hg, hgf a⟩, hgf⟩
      cases hfa : f.toFun a
      · have hstep : greedyStep C f st = (st.1, st.2 ++ [a.1]) := by
          unfold greedyStep; simp only [C', h, ↓reduceDIte, a, hfa, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]; rw [hfa, conceptSlice_multiSlice_false] at ha_lt hf_slice
        dsimp only [C'] at ha_lt
        refine ⟨hf_slice, by simp; omega, by simp; omega, fun hlt ↦ by simp at hlt; omega,
          nodup_append_right_singleton hnodup_k hnot_mem.1 hnot_mem.2, hdom1_k, ?_⟩
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hdom2_k x) (fun h ↦ h ▸ a.2)
      · have hstep : greedyStep C f st = (st.1 ++ [a.1], st.2) := by
          unfold greedyStep; simp only [C', h, ↓reduceDIte, a, hfa, ↓reduceIte]
        rw [hstep]; rw [hfa, conceptSlice_multiSlice_true] at ha_lt hf_slice
        dsimp only [C'] at ha_lt
        refine ⟨hf_slice, by simp; omega, by simp; omega, fun hlt ↦ by simp at hlt; omega,
          nodup_append_left_singleton hnodup_k hnot_mem.1 hnot_mem.2, ?_, hdom2_k⟩
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hdom1_k x) (fun h ↦ h ▸ a.2)
    · have hstep : greedyStep C f st = st := by unfold greedyStep; simp only [C', h, ↓reduceDIte]
      rw [hstep]
      have hexc := isExceptionalFor_of_not_exists_lt (bddAbove_multiSlice st.1 st.2 hbdd) hf_k h
      exact ⟨hf_k, by omega, hdim_k, fun _ ↦ hexc, hnodup_k, hdom1_k, hdom2_k⟩

private lemma greedyRun_isExceptionalFor_at_dim {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    {f : FinPartialConcept X} (hf : f ∈ finRestrictions C) {d : ℕ}
    (hd : littlestoneDim C = d) :
    IsExceptionalFor (multiSlice C (greedyRun C f d).1 (greedyRun C f d).2) f := by
  have hinv := greedyRun_invariants hbdd hf d; set st := greedyRun C f d
  obtain ⟨hf_d, hlen_d, hdim_d, hexc_d, _⟩ := hinv
  by_cases hlt : st.1.length + st.2.length < d
  · exact hexc_d hlt
  · exact isExceptionalFor_of_littlestoneDim_eq_zero
      (bddAbove_multiSlice st.1 st.2 hbdd) (by omega) hf_d

/-! ### Tuple Encoding and List Recovery Helpers for Theorem 4.4 -/

private def listToTuple {X : Type*} {d : ℕ} (L : List X) (hL : L.length = d) (j : Fin d) : X :=
  L[j.1]'(by omega)

private lemma ofFn_listToTuple {X : Type*} {d : ℕ} (L : List X) (hL : L.length = d) :
    List.ofFn (listToTuple L hL) = L := by
  apply List.ext_getElem (by simp [hL]); intro i _ _; simp [listToTuple]

private lemma listToTuple_mem {X : Type*} {d : ℕ} (L : List X) (hL : L.length = d) (j : Fin d) :
    listToTuple L hL j ∈ L := List.getElem_mem _

private lemma injective_listToTuple_iff {X : Type*} {d : ℕ} (L : List X) (hL : L.length = d) :
    Function.Injective (listToTuple L hL) ↔ L.Nodup := by
  rw [← List.nodup_ofFn, ofFn_listToTuple]

private def IsConstTuple {X : Type*} {d : ℕ} (t : Fin d → X) : Prop :=
  ∀ i j : Fin d, t i = t j

private lemma not_isConstTuple_of_mem_ne {X : Type*} {d : ℕ} (L : List X) (hL : L.length = d)
    {u v : X} (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) :
    ¬ IsConstTuple (listToTuple L hL) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact fun hconst ↦ hne (hconst ⟨i, hi.trans_eq hL⟩ ⟨j, hj.trans_eq hL⟩)

private lemma takeWhile_ne_append {X : Type*} [DecidableEq X] (a : X) :
    ∀ (xs ys : List X), (∀ x ∈ xs, x ≠ a) →
      (xs ++ a :: ys).takeWhile (fun x ↦ decide (x ≠ a)) = xs
  | [], ys, _ => by simp
  | x :: xs, ys, hxs => by
    have hx : decide (x ≠ a) = true := decide_eq_true (hxs x List.mem_cons_self)
    rw [List.cons_append, List.takeWhile_cons, hx]; simp only [↓reduceIte]
    exact congrArg (x :: ·)
      (takeWhile_ne_append a xs ys (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)))

private lemma filter_ne_append_replicate {X : Type*} [DecidableEq X] (a : X) (xs : List X)
    (k : ℕ) (hxs : ∀ x ∈ xs, x ≠ a) :
    (xs ++ List.replicate k a).filter (fun x ↦ decide (x ≠ a)) = xs := by
  rw [List.filter_append]
  have h1 : xs.filter (fun x ↦ decide (x ≠ a)) = xs :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hxs x hx)
  have h2 : (List.replicate k a).filter (fun x ↦ decide (x ≠ a)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; rw [List.eq_of_mem_replicate hx]; simp
  rw [h1, h2, List.append_nil]

private noncomputable def defaultDomElem {X : Type*} [Nonempty X]
    (f : FinPartialConcept X) : X := by
  classical
  exact if h : f.dom.Nonempty then Classical.choose h else Classical.arbitrary X

private lemma defaultDomElem_mem {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    (hdom : f.dom.Nonempty) : defaultDomElem f ∈ f.dom := by
  unfold defaultDomElem; simp only [hdom, ↓reduceDIte]; exact Classical.choose_spec hdom

/-- Encoding a pair of lists `(aList, dList)` of total length $\le d$ into a list of length $d$
following lines 410–425 of the proof of Theorem 4.4. -/
private noncomputable def encodeLists {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    (d : ℕ) (aList dList : List X) : List X :=
  if aList.length + dList.length = d then
    aList ++ dList
  else if aList.length + dList.length ≤ 1 then
    let c := match aList, dList with
      | c :: _, _ => c
      | [], c :: _ => c
      | [], [] => defaultDomElem f
    List.replicate d c
  else
    match aList, dList with
    | a' :: aTail, dList =>
      (a' :: aTail) ++ [a'] ++ dList ++
        List.replicate (d - ((a' :: aTail).length + 1 + dList.length)) a'
    | [], d' :: dTail =>
      (d' :: dTail) ++ List.replicate (d - (d' :: dTail).length) d'
    | [], [] => List.replicate d (defaultDomElem f)

private lemma encodeLists_eq_of_nil_nil {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} (hd0 : d ≠ 0) :
    encodeLists f d [] [] = List.replicate d (defaultDomElem f) := by
  unfold encodeLists
  have h1 : ¬ (([] : List X).length + ([] : List X).length = d) := by simp [hd0.symm]
  have h2 : ([] : List X).length + ([] : List X).length ≤ 1 := by simp
  simp only [h1, ↓reduceIte, h2]

private lemma encodeLists_eq_of_singleton_nil {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} (c : X) :
    encodeLists f d [c] [] = List.replicate d c := by
  unfold encodeLists; split_ifs with h1 h2
  · have hd1 : d = 1 := by simpa using h1.symm
    subst hd1; rfl
  · rfl
  · exfalso; simp at h2

private lemma encodeLists_eq_of_nil_singleton {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} (c : X) :
    encodeLists f d [] [c] = List.replicate d c := by
  unfold encodeLists; split_ifs with h1 h2
  · have hd1 : d = 1 := by simpa using h1.symm
    subst hd1; rfl
  · rfl
  · exfalso; simp at h2

private lemma encodeLists_eq_of_length_eq {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} {aList dList : List X} (h : aList.length + dList.length = d) :
    encodeLists f d aList dList = aList ++ dList := by
  unfold encodeLists; simp only [h, ↓reduceIte]

private lemma encodeLists_eq_of_nil_cons_lt {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} (d' : X) (dTail : List X) (hge2 : 2 ≤ (d' :: dTail).length)
    (hlt : (d' :: dTail).length < d) :
    encodeLists f d [] (d' :: dTail) =
      (d' :: dTail) ++ List.replicate (d - (d' :: dTail).length) d' := by
  unfold encodeLists
  have h1 : ¬ (([] : List X).length + (d' :: dTail).length = d) := by
    rw [List.length_nil, zero_add]; exact ne_of_lt hlt
  have h2 : ¬ (([] : List X).length + (d' :: dTail).length ≤ 1) := by
    rw [List.length_nil, zero_add]; omega
  simp only [h1, ↓reduceIte, h2]

private lemma encodeLists_eq_of_cons_lt {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} (a' : X) (aTail dList : List X)
    (hge2 : 2 ≤ (a' :: aTail).length + dList.length)
    (hlt : (a' :: aTail).length + dList.length < d) :
    encodeLists f d (a' :: aTail) dList =
      (a' :: aTail) ++ [a'] ++ dList ++
        List.replicate (d - ((a' :: aTail).length + 1 + dList.length)) a' := by
  unfold encodeLists
  have h1 : ¬ ((a' :: aTail).length + dList.length = d) := ne_of_lt hlt
  have h2 : ¬ ((a' :: aTail).length + dList.length ≤ 1) := by omega
  simp only [h1, ↓reduceIte, h2]

private lemma encodeLists_length {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    {d : ℕ} {aList dList : List X} (hlen : aList.length + dList.length ≤ d) :
    (encodeLists f d aList dList).length = d := by
  unfold encodeLists; split_ifs with heq hle1
  · simp [heq]
  · simp
  · rcases aList with _ | ⟨a', aTail⟩ <;> rcases dList with _ | ⟨d', dTail⟩ <;>
      simp_all <;> omega

private lemma encodeLists_mem_dom {X : Type*} [Nonempty X] (f : FinPartialConcept X)
    (hdom : f.dom.Nonempty) {d : ℕ} {aList dList : List X}
    (ha : ∀ x ∈ aList, x ∈ f.dom) (hd : ∀ x ∈ dList, x ∈ f.dom) :
    ∀ x ∈ encodeLists f d aList dList, x ∈ f.dom := by
  unfold encodeLists; split_ifs with heq hle1
  · intro x hx; rw [List.mem_append] at hx; exact hx.elim (ha x) (hd x)
  · intro x hx; rw [List.eq_of_mem_replicate hx]
    rcases aList with _ | ⟨c, aTail⟩
    · rcases dList with _ | ⟨c, dTail⟩
      · exact defaultDomElem_mem f hdom
      · exact hd c List.mem_cons_self
    · exact ha c List.mem_cons_self
  · rcases aList with _ | ⟨a', aTail⟩
    · rcases dList with _ | ⟨d', dTail⟩
      · simp at hle1
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hd x hx
        · rw [List.eq_of_mem_replicate hx]; exact hd d' List.mem_cons_self
    · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact ha x hx
      · exact ha x (hx ▸ List.mem_cons_self)
      · exact hd x hx
      · rw [List.eq_of_mem_replicate hx]; exact ha a' List.mem_cons_self

/-- The compression map $\kappa : \mathcal{C}_{\mathrm{fin}} \to X^d$ of Theorem 4.4. -/
private noncomputable def jlCompress {X : Type*} [Nonempty X] (C : Set (X → Bool))
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) (d : ℕ)
    (f : FinPartialConcept X) : Fin d → X := by
  classical
  exact if hf : f ∈ finRestrictions C then
    let st := greedyRun C f d
    listToTuple (encodeLists f d st.1 st.2)
      (encodeLists_length f (greedyRun_invariants hbdd hf d).2.1)
  else
    fun _ ↦ Classical.arbitrary X

/-- The $d + 1$ reconstruction functions $\rho_0, \rho_1, \ldots, \rho_d : X^d \to 2^X$ of
Theorem 4.4 (`\label{JLbound}`, lines 414–425). -/
private noncomputable def jlReconstructAt {X : Type*} (C : Set (X → Bool)) (d : ℕ)
    (i : Fin (d + 1)) (t : Fin d → X) : X → Bool := by
  classical
  exact if hd : d = 0 then
    canonicalTotal C
  else if IsConstTuple t then
    let c0 := t ⟨0, Nat.pos_of_ne_zero hd⟩
    if i.1 = 0 then
      if (conceptSlice C c0 false).Nonempty ∧
          littlestoneDim (conceptSlice C c0 false) = littlestoneDim C then
        canonicalTotal C
      else
        canonicalTotal (multiSlice C [] [c0])
    else
      if (conceptSlice C c0 true).Nonempty ∧
          littlestoneDim (conceptSlice C c0 true) = littlestoneDim C then
        canonicalTotal C
      else
        canonicalTotal (multiSlice C [c0] [])
  else if Function.Injective t then
    canonicalTotal (multiSlice C ((List.ofFn t).take i.1) ((List.ofFn t).drop i.1))
  else if i.1 = 0 then
    let c0 := t ⟨0, Nat.pos_of_ne_zero hd⟩
    let dList := c0 :: (List.ofFn t).tail.filter (fun x ↦ decide (x ≠ c0))
    canonicalTotal (multiSlice C [] dList)
  else
    let c0 := t ⟨0, Nat.pos_of_ne_zero hd⟩
    let aList := c0 :: (List.ofFn t).tail.takeWhile (fun x ↦ decide (x ≠ c0))
    let dList := ((List.ofFn t).drop (aList.length + 1)).filter (fun x ↦ decide (x ≠ c0))
    canonicalTotal (multiSlice C aList dList)

private lemma not_injective_of_encode_aList_cons {X : Type*} {d : ℕ}
    (a' : X) (aTail dList : List X) (L : List X)
    (hL_def : L = (a' :: aTail) ++ [a'] ++ dList ++
      List.replicate (d - ((a' :: aTail).length + 1 + dList.length)) a')
    (hL : L.length = d) :
    ¬ Function.Injective (listToTuple L hL) := by
  rw [injective_listToTuple_iff, hL_def, List.cons_append, List.cons_append,
    List.cons_append, List.nodup_cons]
  exact fun hnodup ↦ hnodup.1 (by simp)

private lemma not_injective_of_encode_dList_cons {X : Type*} {d : ℕ}
    (d' : X) (dTail : List X) (hlt : (d' :: dTail).length < d) (L : List X)
    (hL_def : L = (d' :: dTail) ++ List.replicate (d - (d' :: dTail).length) d')
    (hL : L.length = d) :
    ¬ Function.Injective (listToTuple L hL) := by
  rw [injective_listToTuple_iff, hL_def, List.cons_append, List.nodup_cons]
  exact fun hnodup ↦ hnodup.1 (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))

private lemma decode_aList_cons {X : Type*} [DecidableEq X] (a' : X) (aTail dList : List X)
    (k : ℕ) (hnodup : ((a' :: aTail) ++ dList).Nodup) :
    let L := (a' :: aTail) ++ [a'] ++ dList ++ List.replicate k a'
    let aList := a' :: L.tail.takeWhile (fun x ↦ decide (x ≠ a'))
    aList = a' :: aTail ∧
      (L.drop (aList.length + 1)).filter (fun x ↦ decide (x ≠ a')) = dList := by
  rw [List.cons_append, List.nodup_cons, List.mem_append] at hnodup
  have haTail : ∀ x ∈ aTail, x ≠ a' := fun x hx h ↦ hnodup.1 (Or.inl (h ▸ hx))
  have hdList : ∀ x ∈ dList, x ≠ a' := fun x hx h ↦ hnodup.1 (Or.inr (h ▸ hx))
  dsimp only
  have htail : ((a' :: aTail) ++ [a'] ++ dList ++ List.replicate k a').tail =
      aTail ++ a' :: (dList ++ List.replicate k a') := by simp [List.append_assoc]
  have htake : (aTail ++ a' :: (dList ++ List.replicate k a')).takeWhile
      (fun x ↦ decide (x ≠ a')) = aTail :=
    takeWhile_ne_append a' aTail (dList ++ List.replicate k a') haTail
  have haList : a' :: ((a' :: aTail) ++ [a'] ++ dList ++ List.replicate k a').tail.takeWhile
      (fun x ↦ decide (x ≠ a')) = a' :: aTail := by rw [htail, htake]
  refine ⟨haList, ?_⟩; rw [haList]
  have hdrop : ((a' :: aTail) ++ [a'] ++ dList ++ List.replicate k a').drop
      ((a' :: aTail).length + 1) = dList ++ List.replicate k a' := by
    have hlen : ((a' :: aTail) ++ [a']).length = (a' :: aTail).length + 1 := by simp
    rw [List.append_assoc ((a' :: aTail) ++ [a']), ← hlen, List.drop_left]
  rw [hdrop, filter_ne_append_replicate a' dList k hdList]

private lemma decode_dList_cons {X : Type*} [DecidableEq X] (d' : X) (dTail : List X)
    (k : ℕ) (hnodup : (d' :: dTail).Nodup) :
    let L := (d' :: dTail) ++ List.replicate k d'
    d' :: L.tail.filter (fun x ↦ decide (x ≠ d')) = d' :: dTail := by
  rw [List.nodup_cons] at hnodup
  have hdTail : ∀ x ∈ dTail, x ≠ d' := fun x hx h ↦ hnodup.1 (h ▸ hx)
  dsimp only
  have htail : ((d' :: dTail) ++ List.replicate k d').tail = dTail ++ List.replicate k d' := rfl
  rw [htail, filter_ne_append_replicate d' dTail k hdTail]

/-- **Theorem 4.4**: Any concept class $\mathcal{C}$ of finite
Littlestone dimension $d$ admits an extended $d$-compression scheme with at most $d + 1$
reconstruction functions. -/
theorem exists_compressionScheme_card_le_succ {X : Type*} {C : Set (X → Bool)}
    {d : ℕ} (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    (hd : littlestoneDim C = d) :
    ∃ S : CompressionScheme C d, S.reconstruct.card ≤ d + 1 := by
  classical
  by_cases hd0 : d = 0
  · refine ⟨⟨fun _ i ↦ Fin.elim0 (Fin.cast hd0 i), {fun _ ↦ canonicalTotal C},
      fun _ _ _ i ↦ (Fin.elim0 (Fin.cast hd0 i)), fun f hf ↦ ?_⟩, by simp⟩
    exact ⟨fun _ ↦ canonicalTotal C, Finset.mem_singleton_self _, fun x ↦
      canonicalTotal_eq_of_isExceptionalFor hbdd
        (isExceptionalFor_of_littlestoneDim_eq_zero hbdd (hd.trans hd0) hf) x⟩
  · have hC_ne : C.Nonempty := by
      by_contra hemp
      have hd_zero : littlestoneDim C = 0 := by
        refine Nat.eq_zero_of_le_zero ((littlestoneDim_le_iff hbdd).mpr fun h1 ↦ ?_)
        have h0 := hasLittlestoneDimGe_zero_iff.mp (h1.anti_depth (Nat.zero_le 1))
        exact hemp h0
      omega
    have hge1 : HasLittlestoneDimGe C 1 :=
      (le_littlestoneDim_iff hC_ne hbdd).mp (by omega)
    obtain ⟨x₀, _, _⟩ := hasLittlestoneDimGe_succ_iff.mp hge1
    have : Nonempty X := ⟨x₀⟩
    let R : Finset ((Fin d → X) → (X → Bool)) :=
      (Finset.univ : Finset (Fin (d + 1))).image (jlReconstructAt C d)
    have hR_card : R.card ≤ d + 1 := Finset.card_image_le.trans (by simp)
    refine ⟨⟨jlCompress C hbdd d, R, ?_, ?_⟩, hR_card⟩
    · intro f hf hdom i; unfold jlCompress; simp only [hf, ↓reduceDIte]
      have hinv := greedyRun_invariants hbdd hf d
      exact encodeLists_mem_dom f hdom hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2 _ (listToTuple_mem _ _ i)
    · intro f hf
      have hmem_R : ∀ i : Fin (d + 1), jlReconstructAt C d i ∈ R :=
        fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hinv := greedyRun_invariants hbdd hf d
      have hexc_d : IsExceptionalFor (multiSlice C (greedyRun C f d).1 (greedyRun C f d).2) f :=
        greedyRun_isExceptionalFor_at_dim hbdd hf hd
      set st := greedyRun C f d
      obtain ⟨hf_d, hlen_d, hdim_d, _, hnodup_d, hdom1_d, hdom2_d⟩ := hinv
      have hbdd_st := bddAbove_multiSlice st.1 st.2 hbdd
      set t := listToTuple (encodeLists f d st.1 st.2) (encodeLists_length f hlen_d)
      have ht_eq : jlCompress C hbdd d f = t := by
        unfold jlCompress; simp only [hf, ↓reduceDIte]; rfl
      have ht_ofFn : List.ofFn t = encodeLists f d st.1 st.2 := ofFn_listToTuple _ _
      by_cases hsum0 : st.1.length + st.2.length = 0
      · have hst1 : st.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hst2 : st.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hexc_C : IsExceptionalFor C f := by simpa [hst1, hst2] using hexc_d
        by_cases hdom : f.dom.Nonempty
        · let c := defaultDomElem f
          have hc_mem : c ∈ f.dom := defaultDomElem_mem f hdom
          have henc : encodeLists f d st.1 st.2 = List.replicate d c := by
            rw [hst1, hst2, encodeLists_eq_of_nil_nil f hd0]
          have hconst : IsConstTuple t := fun i j ↦ by simp [t, listToTuple, henc]
          have ht0 : t ⟨0, hd_pos⟩ = c := by simp [t, listToTuple, henc]
          have hc_exc := hexc_C ⟨c, hc_mem⟩
          cases hfc : f.toFun ⟨c, hc_mem⟩
          · rw [hfc] at hc_exc
            refine ⟨jlReconstructAt C d 0, hmem_R 0, fun x ↦ ?_⟩
            rw [ht_eq]; unfold jlReconstructAt
            simp only [hd0, ↓reduceDIte, hconst, ↓reduceIte, Fin.val_zero, ht0, hc_exc, and_self]
            exact canonicalTotal_eq_of_isExceptionalFor hbdd hexc_C x
          · rw [hfc] at hc_exc
            let i1 : Fin (d + 1) := ⟨1, by omega⟩
            refine ⟨jlReconstructAt C d i1, hmem_R i1, fun x ↦ ?_⟩
            rw [ht_eq]; unfold jlReconstructAt
            simp only [hd0, ↓reduceDIte, hconst, ↓reduceIte, i1, one_ne_zero, ht0, hc_exc,
              and_self]
            exact canonicalTotal_eq_of_isExceptionalFor hbdd hexc_C x
        · refine ⟨jlReconstructAt C d 0, hmem_R 0, fun x ↦ (hdom ⟨x.1, x.2⟩).elim⟩
      · by_cases hsum1 : st.1.length + st.2.length = 1
        · rcases st1_cases : st.1 with _ | ⟨c, aTail⟩
          · have hst2_len : st.2.length = 1 := by
              rw [st1_cases, List.length_nil, zero_add] at hsum1; exact hsum1
            obtain ⟨c, hst2⟩ := List.length_eq_one_iff.mp hst2_len
            have henc : encodeLists f d st.1 st.2 = List.replicate d c := by
              rw [st1_cases, hst2, encodeLists_eq_of_nil_singleton f c]
            have hconst : IsConstTuple t := fun i j ↦ by simp [t, listToTuple, henc]
            have ht0 : t ⟨0, hd_pos⟩ = c := by simp [t, listToTuple, henc]
            have hdim_lt : littlestoneDim (conceptSlice C c false) ≠ littlestoneDim C := by
              have hdim_d' := hdim_d
              rw [st1_cases, hst2, multiSlice_nil_singleton] at hdim_d'
              simp only [List.length_nil, List.length_singleton, zero_add] at hdim_d'; omega
            refine ⟨jlReconstructAt C d 0, hmem_R 0, fun x ↦ ?_⟩
            rw [ht_eq]; unfold jlReconstructAt
            simp only [hd0, ↓reduceDIte, hconst, ↓reduceIte, Fin.val_zero, ht0, hdim_lt,
              and_false]
            have hexc_c : IsExceptionalFor (multiSlice C [] [c]) f := by
              simpa [st1_cases, hst2] using hexc_d
            exact canonicalTotal_eq_of_isExceptionalFor (bddAbove_multiSlice [] [c] hbdd) hexc_c x
          · have haTail : aTail = [] :=
              List.eq_nil_of_length_eq_zero (by simp [st1_cases] at hsum1; omega)
            have hst2 : st.2 = [] :=
              List.eq_nil_of_length_eq_zero (by simp [st1_cases] at hsum1; omega)
            have hst1 : st.1 = [c] := by rw [st1_cases, haTail]
            have henc : encodeLists f d st.1 st.2 = List.replicate d c := by
              rw [hst1, hst2, encodeLists_eq_of_singleton_nil f c]
            have hconst : IsConstTuple t := fun i j ↦ by simp [t, listToTuple, henc]
            have ht0 : t ⟨0, hd_pos⟩ = c := by simp [t, listToTuple, henc]
            have hdim_lt : littlestoneDim (conceptSlice C c true) ≠ littlestoneDim C := by
              have hdim_d' := hdim_d
              rw [hst1, hst2, multiSlice_singleton_nil] at hdim_d'
              simp only [List.length_singleton, List.length_nil, add_zero] at hdim_d'; omega
            let i1 : Fin (d + 1) := ⟨1, by omega⟩
            refine ⟨jlReconstructAt C d i1, hmem_R i1, fun x ↦ ?_⟩
            rw [ht_eq]; unfold jlReconstructAt
            simp only [hd0, ↓reduceDIte, hconst, ↓reduceIte, i1, one_ne_zero, ht0, hdim_lt,
              and_false]
            have hexc_c : IsExceptionalFor (multiSlice C [c] []) f := by
              simpa [hst1, hst2] using hexc_d
            exact canonicalTotal_eq_of_isExceptionalFor (bddAbove_multiSlice [c] [] hbdd) hexc_c x
        · have hge2 : 2 ≤ st.1.length + st.2.length := by omega
          by_cases hsum_d : st.1.length + st.2.length = d
          · have henc : encodeLists f d st.1 st.2 = st.1 ++ st.2 :=
              encodeLists_eq_of_length_eq f hsum_d
            have hinj : Function.Injective t := by
              rw [injective_listToTuple_iff, henc]; exact hnodup_d
            have hnot_const : ¬ IsConstTuple t := by
              intro hconst
              have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
              exact h01 (hinj (hconst _ _))
            let idx : Fin (d + 1) := ⟨st.1.length, by omega⟩
            refine ⟨jlReconstructAt C d idx, hmem_R idx, fun x ↦ ?_⟩
            rw [ht_eq]; unfold jlReconstructAt
            simp only [hd0, ↓reduceDIte, hnot_const, ↓reduceIte, hinj, idx,
              ht_ofFn, henc, List.take_left, List.drop_left]
            exact canonicalTotal_eq_of_isExceptionalFor hbdd_st hexc_d x
          · have hlt_d : st.1.length + st.2.length < d := by omega
            rcases hst1 : st.1 with _ | ⟨a', aTail⟩
            · have hst2_ge2 : 2 ≤ st.2.length := by
                rw [hst1, List.length_nil, zero_add] at hge2; exact hge2
              rcases hst2 : st.2 with _ | ⟨d', _ | ⟨d₂, dRest⟩⟩
              · simp [hst2] at hst2_ge2
              · simp [hst2] at hst2_ge2
              · have hlt_d2 : (d' :: d₂ :: dRest).length < d := by
                  have hlt' := hlt_d
                  rw [hst1, hst2, List.length_nil, zero_add] at hlt'; exact hlt'
                have henc : encodeLists f d st.1 st.2 =
                    (d' :: d₂ :: dRest) ++
                      List.replicate (d - (d' :: d₂ :: dRest).length) d' := by
                  rw [hst1, hst2]
                  exact encodeLists_eq_of_nil_cons_lt f d' (d₂ :: dRest) (by simp) hlt_d2
                have hnodup2 : (d' :: d₂ :: dRest).Nodup := by
                  have hnd := hnodup_d; rw [hst1, hst2, List.nil_append] at hnd; exact hnd
                have hne_d : d' ≠ d₂ :=
                  fun h_eq ↦ (List.nodup_cons.mp hnodup2).1 (h_eq ▸ List.mem_cons_self)
                have hnot_const : ¬ IsConstTuple t :=
                  not_isConstTuple_of_mem_ne _ _ (by rw [henc]; simp) (by rw [henc]; simp) hne_d
                have hnot_inj : ¬ Function.Injective t :=
                  not_injective_of_encode_dList_cons d' (d₂ :: dRest) hlt_d2 _ henc _
                have ht0 : t ⟨0, hd_pos⟩ = d' := by simp [t, listToTuple, henc]
                have hdec := decode_dList_cons d' (d₂ :: dRest)
                  (d - (d' :: d₂ :: dRest).length) hnodup2
                refine ⟨jlReconstructAt C d 0, hmem_R 0, fun x ↦ ?_⟩
                rw [ht_eq]; unfold jlReconstructAt
                simp only [hd0, ↓reduceDIte, hnot_const, ↓reduceIte, hnot_inj, Fin.val_zero,
                  ht_ofFn, ht0, henc]
                rw [hdec, ← hst2]
                have hexc' : IsExceptionalFor (multiSlice C [] st.2) f := by
                  simpa [hst1] using hexc_d
                exact canonicalTotal_eq_of_isExceptionalFor
                  (bddAbove_multiSlice [] st.2 hbdd) hexc' x
            · have henc : encodeLists f d st.1 st.2 =
                  (a' :: aTail) ++ [a'] ++ st.2 ++
                    List.replicate (d - ((a' :: aTail).length + 1 + st.2.length)) a' := by
                rw [hst1]
                exact encodeLists_eq_of_cons_lt f a' aTail st.2
                  (by simpa [hst1] using hge2) (by simpa [hst1] using hlt_d)
              have hnodup_a : ((a' :: aTail) ++ st.2).Nodup := by
                have hnd := hnodup_d; rw [hst1] at hnd; exact hnd
              have hex_ne : ∃ v ∈ (encodeLists f d st.1 st.2), a' ≠ v := by
                rw [henc]
                rcases aTail with _ | ⟨a₂, aRest⟩
                · rcases hst2 : st.2 with _ | ⟨d', dRest⟩
                  · simp [hst1, hst2] at hge2
                  · rw [hst2] at hnodup_a
                    exact ⟨d', by simp, fun h_eq ↦ (List.nodup_cons.mp hnodup_a).1 (by simp [h_eq])⟩
                · exact ⟨a₂, by simp, fun h_eq ↦ (List.nodup_cons.mp hnodup_a).1 (by simp [h_eq])⟩
              obtain ⟨v, hv_mem, hne_v⟩ := hex_ne
              have hnot_const : ¬ IsConstTuple t :=
                not_isConstTuple_of_mem_ne _ _ (by rw [henc]; simp) hv_mem hne_v
              have hnot_inj : ¬ Function.Injective t :=
                not_injective_of_encode_aList_cons a' aTail st.2 _ henc _
              have ht0 : t ⟨0, hd_pos⟩ = a' := by simp [t, listToTuple, henc]
              have hdec := decode_aList_cons a' aTail st.2
                (d - ((a' :: aTail).length + 1 + st.2.length)) hnodup_a
              let i1 : Fin (d + 1) := ⟨1, by omega⟩
              refine ⟨jlReconstructAt C d i1, hmem_R i1, fun x ↦ ?_⟩
              rw [ht_eq]; unfold jlReconstructAt
              simp only [hd0, ↓reduceDIte, hnot_const, ↓reduceIte, hnot_inj, i1, one_ne_zero,
                ht_ofFn, ht0, henc]
              rw [hdec.2, hdec.1, ← hst1]
              exact canonicalTotal_eq_of_isExceptionalFor hbdd_st hexc_d x

/-- **Theorem 4.4 (`\label{JLbound}`, predicate form)**: Any concept class $\mathcal{C}$ of finite
Littlestone dimension $d = \mathrm{Ldim}(\mathcal{C})$ satisfies
`HasBoundedCompression C d (d + 1)`. -/
theorem hasBoundedCompression_littlestoneDim {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) :
    HasBoundedCompression C (littlestoneDim C) (littlestoneDim C + 1) :=
  hasBoundedCompression_iff.mpr (exists_compressionScheme_card_le_succ hbdd rfl)

/-- **Theorem 4.4 (unbounded corollary)**: Any concept class $\mathcal{C}$ of finite
Littlestone dimension $d = \mathrm{Ldim}(\mathcal{C})$ admits a $d$-compression scheme. -/
theorem hasCompression_littlestoneDim {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) :
    HasCompression C (littlestoneDim C) :=
  (hasBoundedCompression_littlestoneDim hbdd).hasCompression

/-- Non-vacuity witness for Theorem 4.4 (`exists_compressionScheme_card_le_succ`): the full binary
concept class `Set.univ : Set (Bool → Bool)` has Littlestone dimension $2$ and admits an extended
$2$-compression scheme with at most $3$ reconstruction functions. -/
theorem exists_nontrivial_compressionScheme_dim_two :
    ∃ (X : Type) (_ : Nontrivial X) (C : Set (X → Bool)),
      C.Nonempty ∧ littlestoneDim C = 2 ∧
      ∃ S : CompressionScheme C 2, S.reconstruct.card ≤ 3 := by
  let T : MistakeTree Bool 2 := .node false (.node true .leaf .leaf) (.node true .leaf .leaf)
  have hT : T.ShatteredBy Set.univ := by
    rw [MistakeTree.shatteredBy_iff_forall_path]; intro b
    refine ⟨fun x ↦ if x = false then b 0 else b 1, trivial, fun i ↦ ?_⟩
    fin_cases i
    · simp [T]
    · have hq : T.queryAt b 1 = true := by
        change T.queryAt b (0 : Fin 1).succ = true
        rw [MistakeTree.queryAt_node_succ]; cases b 0 <;> simp
      simp [hq]
  have hge2 : HasLittlestoneDimGe (Set.univ : Set (Bool → Bool)) 2 := by
    rw [hasLittlestoneDimGe_def]; exact ⟨T, hT⟩
  have hfin : (Set.univ : Set (Bool → Bool)).Finite := Set.finite_univ
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite hfin
  have hdim_ge : 2 ≤ littlestoneDim (Set.univ : Set (Bool → Bool)) :=
    (le_littlestoneDim_iff Set.univ_nonempty hbdd).mpr hge2
  have hnot3 : ¬ HasLittlestoneDimGe (Set.univ : Set (Bool → Bool)) 3 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T3, hT3⟩
    have hcard := two_pow_le_ncard_of_shatteredBy hT3 hfin
    have huniv : (Set.univ : Set (Bool → Bool)).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]; norm_num
    omega
  have hdim_le : littlestoneDim (Set.univ : Set (Bool → Bool)) ≤ 2 :=
    (littlestoneDim_le_iff hbdd).mpr hnot3
  have hdim2 : littlestoneDim (Set.univ : Set (Bool → Bool)) = 2 := le_antisymm hdim_le hdim_ge
  exact ⟨Bool, inferInstance, Set.univ, Set.univ_nonempty, hdim2,
    exists_compressionScheme_card_le_succ hbdd hdim2⟩

end Papers.arxiv_2310_04812
