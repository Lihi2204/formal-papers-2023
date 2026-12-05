module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Ranking and Unranking
   k-subsequence universal words", arXiv:2304.04583 (v1), https://arxiv.org/abs/2304.04583.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SubsequenceUniversal
public import PaperLib.Combinatorics.Words.Unranking
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Definitions for Ranking and Unranking k-Subsequence Universal Words

Core definitions and elementary API for Duncan Adamson,
*"Ranking and Unranking k-subsequence universal words"* (`arXiv:2304.04583v1`), built on
`PaperLib.Combinatorics.Words.SubsequenceUniversal` and
`PaperLib.Combinatorics.Words.Unranking`.

## Main declarations

- `Papers.«arxiv-2304.04583».sigmaAlphabet`, `Papers.«arxiv-2304.04583».IsWordOver`,
  `Papers.«arxiv-2304.04583».wordsOfLength`, `Papers.«arxiv-2304.04583».card_wordsOfLength`:
  the integer alphabet $\Sigma = \{1, \dots, \sigma\}$ and finite sets $\Sigma^n$ of length-$n$
  words of cardinality $\sigma^n$.
- `Papers.«arxiv-2304.04583».IsSigmaUniversal`, `Papers.«arxiv-2304.04583».universalWords`,
  `Papers.«arxiv-2304.04583».IsSigmaArch`, `Papers.«arxiv-2304.04583».archesOfLength`,
  `Papers.«arxiv-2304.04583».sigmaArchFactorisation`,
  `Papers.«arxiv-2304.04583».isSigmaUniversal_iff_archCount_ge`:
  $k$-subsequence universality, $\mathcal{U}(n, k, \sigma)$, arches, and Hebrard's arch
  factorisation over $\Sigma = \{1, \dots, \sigma\}$.
- `Papers.«arxiv-2304.04583».archUniversalIndices`, `Papers.«arxiv-2304.04583».archFreeCount`,
  `Papers.«arxiv-2304.04583».deltaCount`:
  universal subsequence positions, free symbol counts, and factor distinct-symbol counts
  $\Delta(w, i, j)$.
- `Papers.«arxiv-2304.04583».fig1WordW`, `Papers.«arxiv-2304.04583».fig1WordV`:
  concrete arch-factorisation examples from Figure 1 (`\label{fig:factorisation}`).
- `Papers.«arxiv-2304.04583».countSuffixes`:
  repaired dynamic-programming suffix counter $\mathrm{CS}(q, m, c)$ for completing $c$ arches
  with $q$ active unique symbols and $m$ free symbols.

## Source correspondence

- `main_DAC.tex` (`arXiv:2304.04583v1`):
  - Section 2 (`\label{sec:prelims}`, lines 119–135, `\label{def:k_universality}`):
    `sigmaAlphabet`, `IsWordOver`, `wordsOfLength`, `IsSigmaUniversal`, `universalWords`.
  - `\label{def:arch}` (lines 144–156): `IsSigmaArch`, `archesOfLength`, `archUniversalIndices`,
    `archFreeCount`.
  - `\label{def:arches}` & `\label{thm:arch}` (lines 158–182): `sigmaArchFactorisation`,
    `isSigmaUniversal_iff_archCount_ge`.
  - `\label{fig:factorisation}` (lines 164–174): `fig1WordW`, `fig1WordV`,
    `fig1WordW_archFactorisation`, `fig1WordV_archFactorisation`, `fig1_universality_and_parikh`.
  - `\label{lem:alph_counting}` & `\label{obs:alph_and_arches}` (lines 186–198): `deltaCount`.
  - Section 3.2 (`\label{sec:counting}`, lines 303–310): `countSuffixes`.
-/

public section

namespace Papers.arxiv_2304_04583

/-! ### 1. Alphabet $\Sigma = \{1, \dots, \sigma\}$ and Fixed-Length Words -/

/-- The standard integer alphabet $\Sigma = \{1, 2, \dots, \sigma\}$ (`Finset.Icc 1 σ`). -/
@[expose] def sigmaAlphabet (σ : ℕ) : Finset ℕ :=
  Finset.Icc 1 σ

/-- Definitional unfolding of `sigmaAlphabet`. -/
theorem sigmaAlphabet_def (σ : ℕ) : sigmaAlphabet σ = Finset.Icc 1 σ :=
  rfl

/-- Membership characterization for `sigmaAlphabet σ`. -/
@[simp]
theorem mem_sigmaAlphabet_iff {σ a : ℕ} : a ∈ sigmaAlphabet σ ↔ 1 ≤ a ∧ a ≤ σ :=
  Finset.mem_Icc

/-- Cardinality of `sigmaAlphabet σ` is `σ`. -/
@[simp]
theorem card_sigmaAlphabet (σ : ℕ) : (sigmaAlphabet σ).card = σ := by
  simp [sigmaAlphabet]

/-- Predicate asserting that every symbol of `w : List ℕ` belongs to `{1, ..., σ}`. -/
@[expose] def IsWordOver (σ : ℕ) (w : List ℕ) : Prop :=
  ∀ a ∈ w, a ∈ sigmaAlphabet σ

/-- Definitional unfolding of `IsWordOver`. -/
theorem isWordOver_def (σ : ℕ) (w : List ℕ) :
    IsWordOver σ w = (∀ a ∈ w, a ∈ sigmaAlphabet σ) :=
  rfl

/-- The empty word is over every alphabet `σ`. -/
@[simp]
theorem isWordOver_nil (σ : ℕ) : IsWordOver σ [] := by
  intro a ha
  cases ha

/-- Cons characterization of `IsWordOver`. -/
@[simp]
theorem isWordOver_cons {σ a : ℕ} {w : List ℕ} :
    IsWordOver σ (a :: w) ↔ (1 ≤ a ∧ a ≤ σ) ∧ IsWordOver σ w := by
  simp [IsWordOver]

/-- Append characterization of `IsWordOver`. -/
@[simp]
theorem isWordOver_append {σ : ℕ} {w₁ w₂ : List ℕ} :
    IsWordOver σ (w₁ ++ w₂) ↔ IsWordOver σ w₁ ∧ IsWordOver σ w₂ := by
  simp only [IsWordOver, List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha ↦ ha.elim (h₁ a) (h₂ a)⟩

/-- Decidability of `IsWordOver σ w`. -/
instance instDecidableIsWordOver (σ : ℕ) (w : List ℕ) : Decidable (IsWordOver σ w) :=
  inferInstanceAs (Decidable (∀ a ∈ w, a ∈ sigmaAlphabet σ))

/-- Finite set $\Sigma^n$ of all words of length `n` over `{1, ..., σ}`. -/
def wordsOfLength : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, σ =>
    (sigmaAlphabet σ).biUnion fun a ↦ (wordsOfLength n σ).image (a :: ·)

/-- Membership in `wordsOfLength n σ` is equivalent to `w.length = n ∧ IsWordOver σ w`. -/
@[simp]
theorem mem_wordsOfLength_iff {n σ : ℕ} {w : List ℕ} :
    w ∈ wordsOfLength n σ ↔ w.length = n ∧ IsWordOver σ w := by
  induction n generalizing w with
  | zero =>
    simp only [wordsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ isWordOver_nil σ⟩, fun h ↦ h.1⟩
  | succ n ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ha, u, ⟨hlen, hu⟩, rfl⟩
      simp only [mem_sigmaAlphabet_iff] at ha
      exact ⟨by simp [hlen], isWordOver_cons.mpr ⟨ha, hu⟩⟩
    · rintro ⟨hlen, hw⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        rw [isWordOver_cons] at hw
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨a, mem_sigmaAlphabet_iff.mpr hw.1, u, ⟨hlen, hw.2⟩, rfl⟩

/-- The cardinality of $\Sigma^n$ is $\sigma^n$. -/
@[simp]
theorem card_wordsOfLength (n σ : ℕ) : (wordsOfLength n σ).card = σ ^ n := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    rw [wordsOfLength, Finset.card_biUnion]
    · simp [Finset.card_image_of_injective _ List.cons_injective, ih, pow_succ']
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, heq⟩
      exact hab (List.cons.inj heq).1.symm

/-! ### 2. $k$-Subsequence Universality and Arches over $\Sigma = \{1, \dots, \sigma\}$ -/

/-- A word `w : List ℕ` is `k`-subsequence universal over $\Sigma = \{1, \dots, \sigma\}$ if every
symbol of `w` lies in $\Sigma$ and every length-`k` word `v` over $\Sigma$ occurs as a subsequence
of `w` (Definition `\label{def:k_universality}`). -/
@[expose] def IsSigmaUniversal (k σ : ℕ) (w : List ℕ) : Prop :=
  IsWordOver σ w ∧ ∀ v : List ℕ, v.length = k → IsWordOver σ v → List.Sublist v w

/-- Definitional unfolding of `IsSigmaUniversal`. -/
theorem isSigmaUniversal_def (k σ : ℕ) (w : List ℕ) :
    IsSigmaUniversal k σ w =
      (IsWordOver σ w ∧ ∀ v : List ℕ, v.length = k → IsWordOver σ v → List.Sublist v w) :=
  rfl

/-- Every word over `{1, ..., σ}` is `0`-subsequence universal. -/
@[simp]
theorem isSigmaUniversal_zero_iff {σ : ℕ} {w : List ℕ} :
    IsSigmaUniversal 0 σ w ↔ IsWordOver σ w := by
  simp only [IsSigmaUniversal, and_iff_left_iff_imp]
  intro _ v hv _
  cases v with
  | nil => exact List.nil_sublist w
  | cons _ _ => simp at hv

/-- A word over `{1, ..., σ}` is `1`-subsequence universal iff every `a ∈ {1, ..., σ}` occurs in
`w`. -/
theorem isSigmaUniversal_one_iff {σ : ℕ} {w : List ℕ} :
    IsSigmaUniversal 1 σ w ↔ IsWordOver σ w ∧ ∀ a ∈ sigmaAlphabet σ, a ∈ w := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hw a ha
    exact List.singleton_sublist.mp (hw [a] rfl (by simpa using ha))
  · intro ha v hv hvσ
    rcases List.length_eq_one_iff.mp hv with ⟨a, rfl⟩
    exact List.singleton_sublist.mpr (ha a (hvσ a (List.mem_singleton_self a)))

/-- Monotonicity of `IsSigmaUniversal` in `k`: `j ≤ k` and `k`-universality imply
`j`-universality. -/
theorem IsSigmaUniversal.anti_left {j k σ : ℕ} (hjk : j ≤ k) {w : List ℕ}
    (hw : IsSigmaUniversal k σ w) : IsSigmaUniversal j σ w := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hw
  · refine ⟨hw.1, fun v hv hvσ ↦ ?_⟩
    by_cases hσ : σ = 0
    · subst hσ
      cases v with
      | nil => exact List.nil_sublist w
      | cons a _ =>
        have ha := hvσ a (List.mem_cons_self ..)
        simp only [mem_sigmaAlphabet_iff] at ha
        omega
    · have h1σ : 1 ∈ sigmaAlphabet σ := mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, by omega⟩
      have hlen : (v ++ List.replicate (k - j) 1).length = k := by simp [hv]; omega
      have hover : IsWordOver σ (v ++ List.replicate (k - j) 1) := by
        rw [isWordOver_append]
        refine ⟨hvσ, fun a ha ↦ ?_⟩
        rw [List.mem_replicate] at ha
        rw [ha.2]
        exact h1σ
      exact (List.sublist_append_left v _).trans (hw.2 _ hlen hover)

/-- Lift a word `w : List ℕ` with `IsWordOver σ w` to a word over the subtype `sigmaAlphabet σ`. -/
def toSigmaWord {σ : ℕ} (w : List ℕ) (hw : IsWordOver σ w) : List (sigmaAlphabet σ) :=
  w.pmap Subtype.mk hw

@[simp]
theorem length_toSigmaWord {σ : ℕ} (w : List ℕ) (hw : IsWordOver σ w) :
    (toSigmaWord w hw).length = w.length :=
  List.length_pmap

/-- Projecting `toSigmaWord w hw` back to `List ℕ` recovers `w`. -/
theorem map_val_toSigmaWord {σ : ℕ} (w : List ℕ) (hw : IsWordOver σ w) :
    (toSigmaWord w hw).map Subtype.val = w := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg (a :: ·) (ih (isWordOver_cons.mp hw).2)

private lemma sublist_of_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : List.Sublist (l₁.map f) (l₂.map f)) : List.Sublist l₁ l₂ := by
  generalize hm₁ : l₁.map f = m₁, hm₂ : l₂.map f = m₂ at h
  induction h generalizing l₁ l₂ with
  | slnil =>
    cases l₁ with
    | nil => exact List.nil_sublist l₂
    | cons _ _ => simp at hm₁
  | cons x h' ih =>
    cases l₂ with
    | nil => simp at hm₂
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at hm₂
      exact List.Sublist.cons b (ih hm₁ hm₂.2)
  | cons_cons x h' ih =>
    cases l₁ with
    | nil => simp at hm₁
    | cons a l₁ =>
      cases l₂ with
      | nil => simp at hm₂
      | cons b l₂ =>
        simp only [List.map_cons, List.cons.injEq] at hm₁ hm₂
        have hba : b = a := hf (hm₂.1.trans hm₁.1.symm)
        rw [← hba]
        exact List.Sublist.cons_cons b (ih hm₁.2 hm₂.2)

/-- Equivalence between `IsSigmaUniversal k σ w` and `List.IsSubsequenceUniversal k` on
`toSigmaWord w hw`. -/
theorem isSigmaUniversal_iff_toSigmaWord {k σ : ℕ} {w : List ℕ} (hw : IsWordOver σ w) :
    IsSigmaUniversal k σ w ↔ List.IsSubsequenceUniversal k (toSigmaWord w hw) := by
  constructor
  · intro h v hv
    have hvσ : IsWordOver σ (v.map Subtype.val) := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.2
    have hsub := h.2 (v.map Subtype.val) (by simp [hv]) hvσ
    rw [← map_val_toSigmaWord w hw] at hsub
    exact sublist_of_map_injective Subtype.val_injective hsub
  · intro h
    refine ⟨hw, fun v hv hvσ ↦ ?_⟩
    have hsub : List.Sublist (toSigmaWord v hvσ) (toSigmaWord w hw) :=
      h (toSigmaWord v hvσ) (by simp [hv])
    have hmap := hsub.map Subtype.val
    rwa [map_val_toSigmaWord, map_val_toSigmaWord] at hmap

/-- The set $\mathcal{U}(n, k, \sigma)$ of length-`n` `k`-subsequence universal words over
$\Sigma = \{1, \dots, \sigma\}$. -/
noncomputable def universalWords (n k σ : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLength n σ).filter (IsSigmaUniversal k σ)

/-- Membership in `universalWords n k σ`. -/
@[simp]
theorem mem_universalWords_iff {n k σ : ℕ} {w : List ℕ} :
    w ∈ universalWords n k σ ↔ w.length = n ∧ IsSigmaUniversal k σ w := by
  classical
  simp only [universalWords, Finset.mem_filter, mem_wordsOfLength_iff]
  exact ⟨fun ⟨⟨hlen, _⟩, hu⟩ ↦ ⟨hlen, hu⟩, fun ⟨hlen, hu⟩ ↦ ⟨⟨hlen, hu.1⟩, hu⟩⟩

/-- Every word in `universalWords n k σ` has length at least `k * σ`. -/
theorem IsSigmaUniversal.length_ge {k σ : ℕ} {w : List ℕ} (hw : IsSigmaUniversal k σ w) :
    k * σ ≤ w.length := by
  have h1 := ((isSigmaUniversal_iff_toSigmaWord hw.1).mp hw).length_ge
  simpa [length_toSigmaWord, Fintype.card_coe, card_sigmaAlphabet] using h1

/-- An arch over $\Sigma = \{1, \dots, \sigma\}$: a `1`-subsequence universal word over $\Sigma$
with no `1`-subsequence universal strict prefix (Definition `\label{def:arch}`). -/
@[expose] def IsSigmaArch (σ : ℕ) (w : List ℕ) : Prop :=
  IsSigmaUniversal 1 σ w ∧ ∀ u : List ℕ, List.StrictPrefix u w → ¬ IsSigmaUniversal 1 σ u

/-- Definitional unfolding of `IsSigmaArch`. -/
theorem isSigmaArch_def (σ : ℕ) (w : List ℕ) :
    IsSigmaArch σ w =
      (IsSigmaUniversal 1 σ w ∧ ∀ u : List ℕ, List.StrictPrefix u w → ¬ IsSigmaUniversal 1 σ u) :=
  rfl

/-- Every arch over `{1, ..., σ}` has all symbols in `{1, ..., σ}`. -/
theorem IsSigmaArch.isWordOver {σ : ℕ} {w : List ℕ} (ha : IsSigmaArch σ w) : IsWordOver σ w :=
  ha.1.1

/-- Lift characterization of `IsSigmaArch`. -/
theorem isSigmaArch_iff_toSigmaWord {σ : ℕ} {w : List ℕ} (hw : IsWordOver σ w) :
    IsSigmaArch σ w ↔ List.IsArch (toSigmaWord w hw) := by
  constructor
  · rintro ⟨h1, hmin⟩
    refine ⟨(isSigmaUniversal_iff_toSigmaWord hw).mp h1, fun u hsp hu1 ↦ ?_⟩
    have hu_val_σ : IsWordOver σ (u.map Subtype.val) := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.2
    have hsp' : List.StrictPrefix (u.map Subtype.val) w := by
      rw [← map_val_toSigmaWord w hw]
      exact ⟨hsp.isPrefix.map Subtype.val, fun heq ↦
        hsp.ne (List.map_injective_iff.mpr Subtype.val_injective heq)⟩
    have hu_eq : toSigmaWord (u.map Subtype.val) hu_val_σ = u := by
      apply List.map_injective_iff.mpr Subtype.val_injective
      exact map_val_toSigmaWord _ _
    apply hmin (u.map Subtype.val) hsp'
    rw [isSigmaUniversal_iff_toSigmaWord hu_val_σ, hu_eq]
    exact hu1
  · rintro ⟨h1, hmin⟩
    refine ⟨(isSigmaUniversal_iff_toSigmaWord hw).mpr h1, fun u hsp hu1 ↦ ?_⟩
    have huσ : IsWordOver σ u := hu1.1
    have hsp' : List.StrictPrefix (toSigmaWord u huσ) (toSigmaWord w hw) := by
      rcases hsp with ⟨⟨t, ht⟩, hne⟩
      have htσ : IsWordOver σ t := (isWordOver_append.mp (ht ▸ hw)).2
      refine ⟨⟨toSigmaWord t htσ, ?_⟩, fun heq ↦ hne ?_⟩
      · apply List.map_injective_iff.mpr Subtype.val_injective
        rw [List.map_append, map_val_toSigmaWord, map_val_toSigmaWord, map_val_toSigmaWord, ht]
      · have hmap := congrArg (List.map Subtype.val) heq
        rwa [map_val_toSigmaWord, map_val_toSigmaWord] at hmap
    exact hmin (toSigmaWord u huσ) hsp' ((isSigmaUniversal_iff_toSigmaWord huσ).mp hu1)

/-- Finite set of all arches of length `n` over $\Sigma = \{1, \dots, \sigma\}$. -/
noncomputable def archesOfLength (n σ : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordsOfLength n σ).filter (IsSigmaArch σ)

/-- Membership in `archesOfLength n σ`. -/
@[simp]
theorem mem_archesOfLength_iff {n σ : ℕ} {w : List ℕ} :
    w ∈ archesOfLength n σ ↔ w.length = n ∧ IsSigmaArch σ w := by
  classical
  simp only [archesOfLength, Finset.mem_filter, mem_wordsOfLength_iff]
  exact ⟨fun ⟨⟨hlen, _⟩, ha⟩ ↦ ⟨hlen, ha⟩, fun ⟨hlen, ha⟩ ↦ ⟨⟨hlen, ha.1.1⟩, ha⟩⟩

/-- Greedy arch factorisation of a word `w` over $\Sigma = \{1, \dots, \sigma\}$ (`1 ≤ σ`),
returning `(arches, rem)` (Definition `\label{def:arches}`). -/
def sigmaArchFactorisation (σ : ℕ) (hσ : 1 ≤ σ) (w : List ℕ) (hw : IsWordOver σ w) :
    List (List ℕ) × List ℕ :=
  let _ : Nonempty (sigmaAlphabet σ) := ⟨⟨1, mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩⟩⟩
  let res := List.archFactorisation (toSigmaWord w hw)
  (res.1.map (List.map Subtype.val), res.2.map Subtype.val)

/-- Hebrard's theorem over $\Sigma = \{1, \dots, \sigma\}$ (`\label{thm:arch}`): `w` is
`k`-subsequence universal iff `sigmaArchFactorisation` produces at least `k` arches. -/
theorem isSigmaUniversal_iff_archCount_ge {k σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ}
    (hw : IsWordOver σ w) :
    IsSigmaUniversal k σ w ↔ k ≤ (sigmaArchFactorisation σ hσ w hw).1.length := by
  let _ : Nonempty (sigmaAlphabet σ) := ⟨⟨1, mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩⟩⟩
  rw [isSigmaUniversal_iff_toSigmaWord hw,
    List.isSubsequenceUniversal_iff_le_length_archFactorisation]
  simp [sigmaArchFactorisation]

/-- Specification of `sigmaArchFactorisation`. -/
theorem sigmaArchFactorisation_spec {σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ} (hw : IsWordOver σ w) :
    (sigmaArchFactorisation σ hσ w hw).1.flatten ++ (sigmaArchFactorisation σ hσ w hw).2 = w ∧
      (∀ a ∈ (sigmaArchFactorisation σ hσ w hw).1, IsSigmaArch σ a) ∧
      ¬ IsSigmaUniversal 1 σ (sigmaArchFactorisation σ hσ w hw).2 := by
  let _ : Nonempty (sigmaAlphabet σ) := ⟨⟨1, mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩⟩⟩
  obtain ⟨hcat, harch, hrem⟩ := List.archFactorisation_spec (toSigmaWord w hw)
  refine ⟨?_, ?_, ?_⟩
  · have hmap := congrArg (List.map Subtype.val) hcat
    rw [List.map_append, List.map_flatten, map_val_toSigmaWord] at hmap
    exact hmap
  · intro a ha
    simp only [sigmaArchFactorisation, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩
    have hbσ : IsWordOver σ (b.map Subtype.val) := fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hto : toSigmaWord (b.map Subtype.val) hbσ = b :=
      List.map_injective_iff.mpr Subtype.val_injective (map_val_toSigmaWord _ _)
    rw [isSigmaArch_iff_toSigmaWord hbσ, hto]
    exact harch b hb
  · intro h1
    apply hrem
    have hremσ : IsWordOver σ (sigmaArchFactorisation σ hσ w hw).2 := h1.1
    have hto : toSigmaWord (sigmaArchFactorisation σ hσ w hw).2 hremσ =
        (List.archFactorisation (toSigmaWord w hw)).2 :=
      List.map_injective_iff.mpr Subtype.val_injective (map_val_toSigmaWord _ _)
    rw [← hto]
    exact (isSigmaUniversal_iff_toSigmaWord hremσ).mp h1

private lemma map_val_attach_toSigmaWord {σ : ℕ} (arches : List (List ℕ))
    (h : ∀ a ∈ arches, IsWordOver σ a) :
    (arches.attach.map fun ⟨a, ha⟩ ↦ toSigmaWord a (h a ha)).map (List.map Subtype.val) =
      arches := by
  induction arches with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.attach_cons, List.map_cons, map_val_toSigmaWord]
    refine congrArg (a :: ·) ?_
    have hrest : ∀ b ∈ rest, IsWordOver σ b := fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simpa [List.map_map, Function.comp_def] using ih hrest

/-- Uniqueness of `sigmaArchFactorisation`: any decomposition `arches.flatten ++ rem = w` into
`σ`-arches and a non-`1`-universal remainder `rem` equals `sigmaArchFactorisation σ hσ w hw`. -/
theorem sigmaArchFactorisation_unique {σ : ℕ} (hσ : 1 ≤ σ) {w : List ℕ} (hw : IsWordOver σ w)
    {arches : List (List ℕ)} {rem : List ℕ}
    (hcat : arches.flatten ++ rem = w)
    (harch : ∀ a ∈ arches, IsSigmaArch σ a)
    (hrem : IsWordOver σ rem)
    (hnot : ¬ IsSigmaUniversal 1 σ rem) :
    sigmaArchFactorisation σ hσ w hw = (arches, rem) := by
  let _ : Nonempty (sigmaAlphabet σ) := ⟨⟨1, mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩⟩⟩
  have harches_over : ∀ a ∈ arches, IsWordOver σ a := fun a ha ↦ (harch a ha).1.1
  let arches' : List (List (sigmaAlphabet σ)) :=
    arches.attach.map fun ⟨a, ha⟩ ↦ toSigmaWord a (harches_over a ha)
  have hmap_arches : arches'.map (List.map Subtype.val) = arches :=
    map_val_attach_toSigmaWord arches harches_over
  have hcat' : arches'.flatten ++ toSigmaWord rem hrem = toSigmaWord w hw := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [List.map_append, List.map_flatten, hmap_arches, map_val_toSigmaWord, map_val_toSigmaWord,
      hcat]
  have harch' : ∀ b ∈ arches', List.IsArch b := by
    intro b hb
    simp only [arches', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact (isSigmaArch_iff_toSigmaWord (harches_over a ha)).mp (harch a ha)
  have hrem' : ¬ List.IsSubsequenceUniversal 1 (toSigmaWord rem hrem) := fun h1 ↦
    hnot ((isSigmaUniversal_iff_toSigmaWord hrem).mpr h1)
  have hu := List.archFactorisation_unique hcat' harch' hrem'
  simp only [sigmaArchFactorisation, hu]
  exact Prod.ext hmap_arches (map_val_toSigmaWord rem hrem)

/-! ### 3. Universal Subsequence Indices, Free Symbols & Distinct-Symbol Count $\Delta$ -/

/-- Auxiliary left-to-right scan recording 1-based positions of first occurrences. -/
def firstOccIndicesAux (pos : ℕ) (seen : Finset ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: xs =>
    if a ∈ seen then firstOccIndicesAux (pos + 1) seen xs
    else pos :: firstOccIndicesAux (pos + 1) (insert a seen) xs

/-- The 1-based positions of the first occurrence of each distinct symbol in `w` (for an arch
over `{1, ..., σ}`, this is the universal subsequence `(i_1, ..., i_σ)` of Definition
`\label{def:arch}`). -/
def archUniversalIndices (w : List ℕ) : List ℕ :=
  firstOccIndicesAux 1 ∅ w

/-- The number of free symbols in `w`, i.e. positions outside `archUniversalIndices w`. -/
def archFreeCount (w : List ℕ) : ℕ :=
  w.length - (archUniversalIndices w).length

private lemma length_firstOccIndicesAux_add_card (pos : ℕ) (seen : Finset ℕ) (w : List ℕ) :
    (firstOccIndicesAux pos seen w).length + seen.card = (seen ∪ w.toFinset).card := by
  induction w generalizing pos seen with
  | nil => simp [firstOccIndicesAux]
  | cons a xs ih =>
    simp only [firstOccIndicesAux, List.toFinset_cons]
    split_ifs with ha
    · have hunion : seen ∪ insert a xs.toFinset = seen ∪ xs.toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl ha
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      rw [hunion]
      exact ih (pos + 1) seen
    · have hcard : (insert a seen).card = seen.card + 1 := Finset.card_insert_of_notMem ha
      have hunion : insert a seen ∪ xs.toFinset = seen ∪ insert a xs.toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [List.length_cons, ← hunion]
      have hrec := ih (pos + 1) (insert a seen)
      omega

/-- The number of indices in `archUniversalIndices w` equals `w.toFinset.card`. -/
theorem length_archUniversalIndices (w : List ℕ) :
    (archUniversalIndices w).length = w.toFinset.card := by
  have h := length_firstOccIndicesAux_add_card 1 ∅ w
  simpa [archUniversalIndices] using h

/-- Base case of `firstOccIndicesAux` on the empty word. -/
@[simp] theorem firstOccIndicesAux_nil (pos : ℕ) (seen : Finset ℕ) :
    firstOccIndicesAux pos seen [] = [] := by
  rw [firstOccIndicesAux]

/-- Step equation of `firstOccIndicesAux` on `a :: xs`. -/
@[simp] theorem firstOccIndicesAux_cons (pos : ℕ) (seen : Finset ℕ) (a : ℕ) (xs : List ℕ) :
    firstOccIndicesAux pos seen (a :: xs) =
      if a ∈ seen then firstOccIndicesAux (pos + 1) seen xs
      else pos :: firstOccIndicesAux (pos + 1) (insert a seen) xs := by
  rw [firstOccIndicesAux]

/-- Definitional unfolding of `archUniversalIndices`. -/
theorem archUniversalIndices_def (w : List ℕ) :
    archUniversalIndices w = firstOccIndicesAux 1 ∅ w := by
  rw [archUniversalIndices]

/-- For an arch `w` over `{1, ..., σ}`, there are `σ` universal-subsequence positions and
`w.length - σ` free symbols. -/
theorem archFreeCount_of_isSigmaArch {σ : ℕ} {w : List ℕ} (ha : IsSigmaArch σ w) :
    archFreeCount w = w.length - σ := by
  have h1 : ∀ a ∈ sigmaAlphabet σ, a ∈ w := (isSigmaUniversal_one_iff.mp ha.1).2
  have hsub₁ : sigmaAlphabet σ ⊆ w.toFinset := fun a ha' ↦ List.mem_toFinset.mpr (h1 a ha')
  have hsub₂ : w.toFinset ⊆ sigmaAlphabet σ := fun a ha' ↦ ha.1.1 a (List.mem_toFinset.mp ha')
  have hcard : w.toFinset.card = σ := by
    rw [Finset.Subset.antisymm hsub₂ hsub₁, card_sigmaAlphabet]
  simp [archFreeCount, length_archUniversalIndices, hcard]

/-- Number of unique symbols $\Delta(w, i, j)$ in the 1-based contiguous factor $w[i, j]$
(Lemma `\label{lem:alph_counting}`). -/
@[expose] def deltaCount (w : List ℕ) (i j : ℕ) : ℕ :=
  ((w.drop (i - 1)).take (j + 1 - i)).toFinset.card

/-- Definitional unfolding of `deltaCount`. -/
theorem deltaCount_def (w : List ℕ) (i j : ℕ) :
    deltaCount w i j = ((w.drop (i - 1)).take (j + 1 - i)).toFinset.card :=
  rfl

/-! ### 4. Figure 1 Arch Factorisation Examples (`\label{fig:factorisation}`) -/

private lemma isSigmaArch_of_snoc {σ : ℕ} (hσ : 1 ≤ σ) {p : List ℕ} {a : ℕ}
    (hp : IsWordOver σ p) (ha : a ∈ sigmaAlphabet σ) (hanot : a ∉ p)
    (hall : ∀ b ∈ sigmaAlphabet σ, b ∈ p ++ [a]) :
    IsSigmaArch σ (p ++ [a]) := by
  have hpa : IsWordOver σ (p ++ [a]) := isWordOver_append.mpr ⟨hp, by simpa using ha⟩
  let _ : Nonempty (sigmaAlphabet σ) := ⟨⟨1, mem_sigmaAlphabet_iff.mpr ⟨le_refl 1, hσ⟩⟩⟩
  rw [isSigmaArch_iff_toSigmaWord hpa, List.isArch_iff_exists_snoc]
  refine ⟨(isSigmaUniversal_iff_toSigmaWord hpa).mp (isSigmaUniversal_one_iff.mpr ⟨hpa, hall⟩),
    toSigmaWord p hp, ⟨a, ha⟩, ?_, ?_⟩
  · apply List.map_injective_iff.mpr Subtype.val_injective
    rw [List.map_append, map_val_toSigmaWord, map_val_toSigmaWord]
    simp
  · intro hmem
    have hmap := List.mem_map_of_mem (f := Subtype.val) hmem
    rw [map_val_toSigmaWord] at hmap
    exact hanot hmap

/-- The word $w = 11234,4321,22314,33214,4 \in \{1,2,3,4\}^{20}$ from Figure 1. -/
@[expose] def fig1WordW : List ℕ :=
  [1, 1, 2, 3, 4, 4, 3, 2, 1, 2, 2, 3, 1, 4, 3, 3, 2, 1, 4, 4]

/-- The word $v = 12234,323134,11234,4412 \in \{1,2,3,4\}^{20}$ from Figure 1. -/
@[expose] def fig1WordV : List ℕ :=
  [1, 2, 2, 3, 4, 3, 2, 3, 1, 3, 4, 1, 1, 2, 3, 4, 4, 4, 1, 2]

/-- `fig1WordW` has length 20 and symbols in `{1, 2, 3, 4}`. -/
theorem fig1WordW_isWordOver : fig1WordW.length = 20 ∧ IsWordOver 4 fig1WordW := by
  decide

/-- `fig1WordV` has length 20 and symbols in `{1, 2, 3, 4}`. -/
theorem fig1WordV_isWordOver : fig1WordV.length = 20 ∧ IsWordOver 4 fig1WordV := by
  decide

/-- Exact arch factorisation of `fig1WordW`: 4 arches and remainder `[4]`. -/
theorem fig1WordW_archFactorisation :
    sigmaArchFactorisation 4 (by omega) fig1WordW fig1WordW_isWordOver.2 =
      ([[1, 1, 2, 3, 4], [4, 3, 2, 1], [2, 2, 3, 1, 4], [3, 3, 2, 1, 4]], [4]) := by
  rw [sigmaArchFactorisation_unique (by omega) fig1WordW_isWordOver.2
    (arches := [[1, 1, 2, 3, 4], [4, 3, 2, 1], [2, 2, 3, 1, 4], [3, 3, 2, 1, 4]]) (rem := [4])
    rfl (fun a ha ↦ ?_) (by decide) (fun h1 ↦ ?_)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact isSigmaArch_of_snoc (p := [1, 1, 2, 3]) (a := 4) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    · exact isSigmaArch_of_snoc (p := [4, 3, 2]) (a := 1) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    · exact isSigmaArch_of_snoc (p := [2, 2, 3, 1]) (a := 4) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    · exact isSigmaArch_of_snoc (p := [3, 3, 2, 1]) (a := 4) (by omega)
        (by decide) (by decide) (by decide) (by decide)
  · have hmem := (isSigmaUniversal_one_iff.mp h1).2 1 (by decide)
    simp at hmem

/-- Exact arch factorisation of `fig1WordV`: 3 arches and remainder `[4, 4, 1, 2]`. -/
theorem fig1WordV_archFactorisation :
    sigmaArchFactorisation 4 (by omega) fig1WordV fig1WordV_isWordOver.2 =
      ([[1, 2, 2, 3, 4], [3, 2, 3, 1, 3, 4], [1, 1, 2, 3, 4]], [4, 4, 1, 2]) := by
  rw [sigmaArchFactorisation_unique (by omega) fig1WordV_isWordOver.2
    (arches := [[1, 2, 2, 3, 4], [3, 2, 3, 1, 3, 4], [1, 1, 2, 3, 4]]) (rem := [4, 4, 1, 2])
    rfl (fun a ha ↦ ?_) (by decide) (fun h1 ↦ ?_)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact isSigmaArch_of_snoc (p := [1, 2, 2, 3]) (a := 4) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    · exact isSigmaArch_of_snoc (p := [3, 2, 3, 1, 3]) (a := 4) (by omega)
        (by decide) (by decide) (by decide) (by decide)
    · exact isSigmaArch_of_snoc (p := [1, 1, 2, 3]) (a := 4) (by omega)
        (by decide) (by decide) (by decide) (by decide)
  · have hmem := (isSigmaUniversal_one_iff.mp h1).2 3 (by decide)
    simp at hmem

/-- In Figure 1, `fig1WordW` is 4-subsequence universal (and not 5-universal), while `fig1WordV`
is 3-subsequence universal (and not 4-universal), despite identical symbol multiplicities
`(5, 5, 5, 5)`. -/
theorem fig1_universality_and_parikh :
    IsSigmaUniversal 4 4 fig1WordW ∧ ¬ IsSigmaUniversal 5 4 fig1WordW ∧
      IsSigmaUniversal 3 4 fig1WordV ∧ ¬ IsSigmaUniversal 4 4 fig1WordV ∧
      ∀ a ∈ sigmaAlphabet 4, fig1WordW.count a = 5 ∧ fig1WordV.count a = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isSigmaUniversal_iff_archCount_ge (by omega) fig1WordW_isWordOver.2,
      fig1WordW_archFactorisation]
    simp
  · rw [isSigmaUniversal_iff_archCount_ge (by omega) fig1WordW_isWordOver.2,
      fig1WordW_archFactorisation]
    simp
  · rw [isSigmaUniversal_iff_archCount_ge (by omega) fig1WordV_isWordOver.2,
      fig1WordV_archFactorisation]
    simp
  · rw [isSigmaUniversal_iff_archCount_ge (by omega) fig1WordV_isWordOver.2,
      fig1WordV_archFactorisation]
    simp
  · decide

/-! ### 5. Repaired Suffix-Counting Recurrence $\mathrm{CS}(q, m, c)$ -/

/-- Repaired dynamic-programming function `countSuffixesDP σ q m c` ($\mathrm{CS}(q, m, c)$)
counting completions of a prefix whose active incomplete arch currently contains `q` distinct
symbols (`0 ≤ q ≤ σ`), with `m` free symbols and `c` remaining arches to complete. -/
def countSuffixesDP (σ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, m, 0 => σ ^ m
  | q, 0, c + 1 => (σ - q).factorial * (σ.factorial) ^ c
  | q, m + 1, c + 1 =>
    if σ ≤ q then countSuffixesDP σ 0 (m + 1) c
    else (σ - q) * countSuffixesDP σ (q + 1) (m + 1) (c + 1) + q * countSuffixesDP σ q m (c + 1)
termination_by q m c => (c, m, σ - q)

/-- Base case `c = 0`: `countSuffixesDP σ q m 0 = σ ^ m`. -/
@[simp]
theorem countSuffixesDP_zero_right (σ q m : ℕ) : countSuffixesDP σ q m 0 = σ ^ m := by
  rw [countSuffixesDP]

/-- Base case `m = 0, c = c' + 1`: `countSuffixesDP σ q 0 (c + 1) = (σ - q)! * (σ!) ^ c`. -/
@[simp]
theorem countSuffixesDP_zero_middle (σ q c : ℕ) :
    countSuffixesDP σ q 0 (c + 1) = (σ - q).factorial * (σ.factorial) ^ c := by
  rw [countSuffixesDP]

/-- Boundary transition at `q = σ`: completing the active arch resets `q` to `0` and decrements
the remaining arch count `c + 1` to `c`. -/
@[simp]
theorem countSuffixesDP_sigma (σ m c : ℕ) :
    countSuffixesDP σ σ (m + 1) (c + 1) = countSuffixesDP σ 0 (m + 1) c := by
  rw [countSuffixesDP]
  simp

/-- Recursive transition for `q < σ`, `m + 1` free symbols, and `c + 1` remaining arches. -/
theorem countSuffixesDP_step {σ q : ℕ} (hq : q < σ) (m c : ℕ) :
    countSuffixesDP σ q (m + 1) (c + 1) =
      (σ - q) * countSuffixesDP σ (q + 1) (m + 1) (c + 1) + q * countSuffixesDP σ q m (c + 1) := by
  rw [countSuffixesDP]
  simp [Nat.not_le_of_gt hq]

/-- At `q = 0` with `1 ≤ σ`,
`countSuffixesDP σ 0 (m + 1) (c + 1) = σ * countSuffixesDP σ 1 (m + 1) (c + 1)`. -/
@[simp]
theorem countSuffixesDP_zero_left {σ : ℕ} (hσ : 1 ≤ σ) (m c : ℕ) :
    countSuffixesDP σ 0 (m + 1) (c + 1) = σ * countSuffixesDP σ 1 (m + 1) (c + 1) := by
  rw [countSuffixesDP_step (by omega)]
  simp

end Papers.arxiv_2304_04583
