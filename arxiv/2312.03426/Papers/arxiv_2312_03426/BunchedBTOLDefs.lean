module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03426.BunchedWeakening
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: Path Labels, Subtree Substitutions, and `BTOL`

This module formalizes the tree-addressed label machinery and the bunch-to-labeled translation
`BTOL` from Section 3.6 (`\label{def:btol}`, `main.tex:3775-3863`) of Lyon et al.
(`arXiv:2312.03426`):

- Path-indexed label letters `PathLabel R := R × List Bool` encoding tree addresses $xs$ with
  root $x \in R$ and binary path $s \in \{0, 1\}^*$, together with computable prefix-aware
  subtree substitutions (`substPrefix`, `substContract`, `substSwapChildren`,
  `substShiftLeft`, `substShiftRight`, `substUnitLeft`, `substPushChild`, `substImpR`,
  `substAssocToPremise₁`, `substAssocToPremise₂`).
- The translation `BTOL` from bunches and `LBI` sequents to `GBI` sequents (`btolBunch`,
  `btolSeq`), together with the two worked examples from `main.tex:3803-3863`
  (`btol_example_one`, `btol_example_two`).
- One-hole bunch context decomposition (`BunchCtx.pathOf`, `BunchCtx.btolCtx`,
  `btolBunch_plug`), prefix disjointness (`btolCtx_snd_and_ant_not_isPrefix`,
  `btolCtx_cons_hole_spec`, `btolCtx_not_strict_isPrefix`), and absorbing falsity propagation
  through translated bunch contexts (`btolCtx_bot`).

## Main declarations

- `Papers.arxiv_2312_03426.PathLabel`, `Papers.arxiv_2312_03426.PathLabel.left`,
  `Papers.arxiv_2312_03426.PathLabel.right`, `Papers.arxiv_2312_03426.PathLabel.IsPrefix`,
  `Papers.arxiv_2312_03426.substPrefix`.
- `Papers.arxiv_2312_03426.btolBunch`, `Papers.arxiv_2312_03426.btolSeq`,
  `Papers.arxiv_2312_03426.btol_example_one`, `Papers.arxiv_2312_03426.btol_example_two`.
- `Papers.arxiv_2312_03426.BunchCtx.pathOf`, `Papers.arxiv_2312_03426.BunchCtx.btolCtx`,
  `Papers.arxiv_2312_03426.btolBunch_plug`,
  `Papers.arxiv_2312_03426.btolCtx_snd_and_ant_not_isPrefix`,
  `Papers.arxiv_2312_03426.btolCtx_cons_hole_spec`, `Papers.arxiv_2312_03426.btolCtx_bot`.

## Source correspondence

- `main.tex` (`\label{def:btol}`, lines 3775–3863): `PathLabel`, `btolBunch`, `btolSeq`,
  `btol_example_one`, `btol_example_two`.
- `main.tex` (`\label{thm:BI-TranslationThm-BTOL}`, lines 3866–3876): `BunchCtx.pathOf`,
  `BunchCtx.btolCtx`, `btolBunch_plug`, `btolCtx_bot`.

## Formalization Notes

- None in this module (the absorbing-bottom requirement in `btolCtx_bot` reflects the repaired
  `projMAbs₁`/`projMAbs₂` rules defined in `BunchedGBI.lean`).
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Local Multiset and Label API Helpers -/

private lemma multiset_ac {α : Type*} :
    Std.Associative (α := Multiset α) (· + ·) ∧ Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨⟨Multiset.add_assoc⟩, ⟨Multiset.add_comm⟩⟩

private def castSeq {P : Type u} {L : Type v} {S₁ S₂ : GBISeq P L}
    (d : GBIDeriv S₁) (hc : S₁.cons = S₂.cons) (ha : S₁.ant = S₂.ant)
    (hs : S₁.suc = S₂.suc) : GBIDeriv S₂ :=
  (GBISeq.ext hc ha hs) ▸ d

private lemma letters_letter {L : Type v} (l : L) :
    (BILabel.letter l).letters = {l} := rfl

private lemma letters_mUnit {L : Type v} : (BILabel.mUnit : BILabel L).letters = ∅ := rfl
private lemma letters_aUnit {L : Type v} : (BILabel.aUnit : BILabel L).letters = ∅ := rfl
private lemma letters_mApp {L : Type v} (ℓ₁ ℓ₂ : BILabel L) :
    (BILabel.mApp ℓ₁ ℓ₂).letters = ℓ₁.letters ∪ ℓ₂.letters := rfl
private lemma letters_aApp {L : Type v} (ℓ₁ ℓ₂ : BILabel L) :
    (BILabel.aApp ℓ₁ ℓ₂).letters = ℓ₁.letters ∪ ℓ₂.letters := rfl

private lemma subst_letter {L : Type v} {L' : Type w} (σ : L → BILabel L') (l : L) :
    (BILabel.letter l).subst σ = σ l := rfl
private lemma subst_mUnit {L : Type v} {L' : Type w} (σ : L → BILabel L') :
    (BILabel.mUnit : BILabel L).subst σ = .mUnit := rfl
private lemma subst_aUnit {L : Type v} {L' : Type w} (σ : L → BILabel L') :
    (BILabel.aUnit : BILabel L).subst σ = .aUnit := rfl
private lemma subst_mApp {L : Type v} {L' : Type w} (σ : L → BILabel L') (ℓ₁ ℓ₂ : BILabel L) :
    (BILabel.mApp ℓ₁ ℓ₂).subst σ = .mApp (ℓ₁.subst σ) (ℓ₂.subst σ) := rfl
private lemma subst_aApp {L : Type v} {L' : Type w} (σ : L → BILabel L') (ℓ₁ ℓ₂ : BILabel L) :
    (BILabel.aApp ℓ₁ ℓ₂).subst σ = .aApp (ℓ₁.subst σ) (ℓ₂.subst σ) := rfl

private lemma plug_hole {P : Type u} (Δ : Bunch P) :
    (BunchCtx.hole : BunchCtx P).plug Δ = Δ := rfl
private lemma plug_aLeft {P : Type u} (C : BunchCtx P) (Γ Δ : Bunch P) :
    (BunchCtx.aLeft C Γ).plug Δ = .aComb (C.plug Δ) Γ := rfl
private lemma plug_aRight {P : Type u} (Γ : Bunch P) (C : BunchCtx P) (Δ : Bunch P) :
    (BunchCtx.aRight Γ C).plug Δ = .aComb Γ (C.plug Δ) := rfl
private lemma plug_mLeft {P : Type u} (C : BunchCtx P) (Γ Δ : Bunch P) :
    (BunchCtx.mLeft C Γ).plug Δ = .mComb (C.plug Δ) Γ := rfl
private lemma plug_mRight {P : Type u} (Γ : Bunch P) (C : BunchCtx P) (Δ : Bunch P) :
    (BunchCtx.mRight Γ C).plug Δ = .mComb Γ (C.plug Δ) := rfl

/-! ### Path-Indexed Label Letters and Subtree Substitutions -/

/-- Tree-addressed label letters $xs$ consisting of a root letter $x \in R$ and a binary path
$s \in \{0, 1\}^*$, where `false` encodes `0` (left child) and `true` encodes `1` (right child). -/
abbrev PathLabel (R : Type v) := R × List Bool

/-- Any element `r₀ : R` witnesses that `PathLabel R` is infinite. -/
theorem pathLabel_infinite_of_elem {R : Type v} (r₀ : R) : Infinite (PathLabel R) :=
  Infinite.of_injective (fun n : ℕ ↦ (r₀, List.replicate n false)) fun m n h ↦ by
    have hl := congrArg (List.length ∘ Prod.snd) h
    simpa using hl

namespace PathLabel
variable {R : Type v}

/-- Left child address $\delta 0$ of a path label $\delta$. -/
@[expose] def left (δ : PathLabel R) : PathLabel R := (δ.1, δ.2 ++ [false])

/-- Right child address $\delta 1$ of a path label $\delta$. -/
@[expose] def right (δ : PathLabel R) : PathLabel R := (δ.1, δ.2 ++ [true])

/-- Prefix order on path labels: $\delta_1$ is an ancestor (prefix) of $\delta_2$. -/
@[expose] def IsPrefix (δ₁ δ₂ : PathLabel R) : Prop := δ₁.1 = δ₂.1 ∧ δ₁.2 <+: δ₂.2

/-- Definitional expansion of `PathLabel.left`. -/
theorem left_def (δ : PathLabel R) : δ.left = (δ.1, δ.2 ++ [false]) := by rfl

/-- Definitional expansion of `PathLabel.right`. -/
theorem right_def (δ : PathLabel R) : δ.right = (δ.1, δ.2 ++ [true]) := by rfl

/-- Reflexivity of `PathLabel.IsPrefix`. -/
theorem isPrefix_refl (δ : PathLabel R) : δ.IsPrefix δ := ⟨rfl, List.prefix_refl _⟩

/-- Transitivity of `PathLabel.IsPrefix`. -/
theorem isPrefix_trans {δ₁ δ₂ δ₃ : PathLabel R} (h₁ : δ₁.IsPrefix δ₂) (h₂ : δ₂.IsPrefix δ₃) :
    δ₁.IsPrefix δ₃ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- `δ` is a prefix of `δ.left`. -/
theorem isPrefix_left (δ : PathLabel R) : δ.IsPrefix δ.left := ⟨rfl, ⟨[false], rfl⟩⟩

/-- `δ` is a prefix of `δ.right`. -/
theorem isPrefix_right (δ : PathLabel R) : δ.IsPrefix δ.right := ⟨rfl, ⟨[true], rfl⟩⟩

/-- Distinctness of left and right child path labels. -/
theorem left_ne_right (δ : PathLabel R) : δ.left ≠ δ.right := by
  intro h; have h2 := congrArg Prod.snd h; simp [left_def, right_def] at h2

/-- A left child is never equal to its parent. -/
theorem left_ne_self (δ : PathLabel R) : δ.left ≠ δ := by
  intro h; have hl := congrArg (List.length ∘ Prod.snd) h; simp [left_def] at hl

/-- A right child is never equal to its parent. -/
theorem right_ne_self (δ : PathLabel R) : δ.right ≠ δ := by
  intro h; have hl := congrArg (List.length ∘ Prod.snd) h; simp [right_def] at hl

/-- A right child is never a prefix of its sibling left child. -/
theorem not_isPrefix_right_left (δ : PathLabel R) : ¬ δ.right.IsPrefix δ.left := by
  rintro ⟨_, ⟨s, hs⟩⟩; simp [left_def, right_def, List.append_assoc] at hs

/-- A left child is never a prefix of its sibling right child. -/
theorem not_isPrefix_left_right (δ : PathLabel R) : ¬ δ.left.IsPrefix δ.right := by
  rintro ⟨_, ⟨s, hs⟩⟩; simp [left_def, right_def, List.append_assoc] at hs

/-- A left child is never a prefix of its parent. -/
theorem not_isPrefix_left_self (δ : PathLabel R) : ¬ δ.left.IsPrefix δ := by
  rintro ⟨_, ⟨s, hs⟩⟩; have hl := congrArg List.length hs; simp [left_def] at hl

/-- A right child is never a prefix of its parent. -/
theorem not_isPrefix_right_self (δ : PathLabel R) : ¬ δ.right.IsPrefix δ := by
  rintro ⟨_, ⟨s, hs⟩⟩; have hl := congrArg List.length hs; simp [right_def] at hl

/-- If `δ` is not a prefix of `x`, neither is its child `(δ.1, δ.2 ++ [b])`. -/
theorem child_not_isPrefix_of_not_isPrefix {δ x : PathLabel R} (b : Bool)
    (hx : ¬ δ.IsPrefix x) : ¬ PathLabel.IsPrefix (δ.1, δ.2 ++ [b]) x :=
  fun h ↦ hx (isPrefix_trans (⟨rfl, ⟨[b], rfl⟩⟩ : δ.IsPrefix (δ.1, δ.2 ++ [b])) h)

/-- Anything under `δ.right` lies outside the `δ.left` subtree. -/
theorem not_isPrefix_left_of_right {δ x : PathLabel R} (hx : δ.right.IsPrefix x) :
    ¬ δ.left.IsPrefix x := by
  intro hl
  obtain ⟨_, s₁, hs₁⟩ := hl
  obtain ⟨_, s₂, hs₂⟩ := hx
  have h1 := congrArg (List.drop δ.2.length) hs₁
  have h2 := congrArg (List.drop δ.2.length) hs₂
  rw [left_def, List.append_assoc, List.drop_left] at h1
  rw [right_def, List.append_assoc, List.drop_left] at h2
  have h3 : (false :: s₁) = (true :: s₂) := by simpa using h1.trans h2.symm
  cases h3

/-- Anything under `δ.left` lies outside the `δ.right` subtree. -/
theorem not_isPrefix_right_of_left {δ x : PathLabel R} (hx : δ.left.IsPrefix x) :
    ¬ δ.right.IsPrefix x :=
  fun hr ↦ not_isPrefix_left_of_right hr hx

/-- Antisymmetry of `PathLabel.IsPrefix`. -/
theorem eq_of_isPrefix_of_isPrefix_rev {δ x : PathLabel R}
    (h₁ : δ.IsPrefix x) (h₂ : x.IsPrefix δ) : x = δ := by
  refine Prod.ext h₂.1 ?_
  obtain ⟨s, hs⟩ := h₂.2
  have hlen := h₁.2.length_le
  have hlen2 := congrArg List.length hs
  simp only [List.length_append] at hlen2
  have hsnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hsnil; simpa using hs

end PathLabel

/-- Computable prefix stripping on binary paths: returns `some suf` iff `p ++ suf = ys`. -/
def stripPrefix : List Bool → List Bool → Option (List Bool)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x = y then stripPrefix xs ys else none

/-- Stripping a prefix `p` from `p ++ s` returns `some s`. -/
@[simp] theorem stripPrefix_append_self (p s : List Bool) : stripPrefix p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [stripPrefix, ih]

/-- Characterization of `stripPrefix p ys = some s`. -/
theorem stripPrefix_eq_some_iff {p ys s : List Bool} :
    stripPrefix p ys = some s ↔ p ++ s = ys := by
  induction p generalizing ys with
  | nil => simp [stripPrefix, eq_comm]
  | cons x xs ih =>
    cases ys with
    | nil => simp [stripPrefix]
    | cons y ys =>
      simp only [stripPrefix, List.cons_append]
      split_ifs with hxy
      · subst hxy; rw [ih, List.cons.injEq]; simp
      · simp [hxy]

/-- `stripPrefix p ys = none` whenever `¬ p <+: ys`. -/
theorem stripPrefix_eq_none_of_not_prefix {p ys : List Bool} (h : ¬ p <+: ys) :
    stripPrefix p ys = none := by
  cases hsp : stripPrefix p ys with
  | none => rfl
  | some s => exfalso; exact h ⟨s, stripPrefix_eq_some_iff.mp hsp⟩

/-- Subtree-local label substitution on `PathLabel R`: rewrites any label `(δ.1, δ.2 ++ suf)` in
the subtree rooted at `δ` via `f suf`, while leaving all labels outside `δ` unchanged. -/
def substPrefix {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (f : List Bool → BILabel (PathLabel R)) (x : PathLabel R) : BILabel (PathLabel R) :=
  if x.1 = δ.1 then
    match stripPrefix δ.2 x.2 with | some suf => f suf | none => .letter x
  else .letter x

/-- Outside the subtree rooted at `δ`, `substPrefix δ f` acts as `.letter`. -/
theorem substPrefix_of_not_isPrefix {R : Type v} [DecidableEq R] {δ x : PathLabel R}
    (f : List Bool → BILabel (PathLabel R)) (hx : ¬ δ.IsPrefix x) :
    substPrefix δ f x = .letter x := by
  simp only [substPrefix]; split_ifs with hr
  · rw [stripPrefix_eq_none_of_not_prefix fun h ↦ hx ⟨hr.symm, h⟩]
  · rfl

/-- Evaluation of `substPrefix δ f` on an address `(δ.1, δ.2 ++ suf)` inside `δ`'s subtree. -/
@[simp] theorem substPrefix_append {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (f : List Bool → BILabel (PathLabel R)) (suf : List Bool) :
    substPrefix δ f (δ.1, δ.2 ++ suf) = f suf := by simp [substPrefix]

/-- Evaluation of `substPrefix δ f` at the subtree root `δ`. -/
@[simp] theorem substPrefix_self {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (f : List Bool → BILabel (PathLabel R)) :
    substPrefix δ f δ = f [] := by
  simpa using substPrefix_append δ f []

/-- Contraction substitution collapsing the two child subtrees $\delta 0 s$ and $\delta 1 s$
back to $\delta s$. -/
def substContract {R : Type v} [DecidableEq R] (δ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun | [] => .letter δ | _ :: suf => .letter (δ.1, δ.2 ++ suf)

/-- Unfolding `substContract` on labels outside `δ`'s subtree. -/
theorem substContract_of_not_isPrefix {R : Type v} [DecidableEq R] {δ x : PathLabel R}
    (hx : ¬ δ.IsPrefix x) : substContract δ x = .letter x :=
  substPrefix_of_not_isPrefix _ hx

/-- Evaluation of `substContract δ` at the root `δ`. -/
@[simp] theorem substContract_self {R : Type v} [DecidableEq R] (δ : PathLabel R) :
    substContract δ δ = .letter δ := by simp [substContract]

/-- Evaluation of `substContract δ` on the left child subtree `(δ.1, δ.2 ++ false :: suf)`. -/
@[simp] theorem substContract_left_append {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (suf : List Bool) :
    substContract δ (δ.1, δ.2 ++ false :: suf) = .letter (δ.1, δ.2 ++ suf) := by
  simp [substContract]

/-- Evaluation of `substContract δ` on the right child subtree `(δ.1, δ.2 ++ true :: suf)`. -/
@[simp] theorem substContract_right_append {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (suf : List Bool) :
    substContract δ (δ.1, δ.2 ++ true :: suf) = .letter (δ.1, δ.2 ++ suf) := by
  simp [substContract]

/-- Child-swapping substitution exchanging $\delta 0 s$ and $\delta 1 s$ inside the subtree
rooted at `δ`. -/
def substSwapChildren {R : Type v} [DecidableEq R] (δ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun
    | [] => .letter δ
    | false :: suf => .letter (δ.1, δ.2 ++ true :: suf)
    | true :: suf => .letter (δ.1, δ.2 ++ false :: suf)

/-- Unfolding `substSwapChildren` outside `δ`'s subtree. -/
theorem substSwapChildren_of_not_isPrefix {R : Type v} [DecidableEq R] {δ x : PathLabel R}
    (hx : ¬ δ.IsPrefix x) : substSwapChildren δ x = .letter x :=
  substPrefix_of_not_isPrefix _ hx

/-- Evaluation of `substSwapChildren δ` at `δ`. -/
@[simp] theorem substSwapChildren_self {R : Type v} [DecidableEq R] (δ : PathLabel R) :
    substSwapChildren δ δ = .letter δ := by simp [substSwapChildren]

/-- Evaluation of `substSwapChildren δ` on `(δ.1, δ.2 ++ false :: suf)`. -/
@[simp] theorem substSwapChildren_left_append {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (suf : List Bool) :
    substSwapChildren δ (δ.1, δ.2 ++ false :: suf) = .letter (δ.1, δ.2 ++ true :: suf) := by
  simp [substSwapChildren]

/-- Evaluation of `substSwapChildren δ` on `(δ.1, δ.2 ++ true :: suf)`. -/
@[simp] theorem substSwapChildren_right_append {R : Type v} [DecidableEq R] (δ : PathLabel R)
    (suf : List Bool) :
    substSwapChildren δ (δ.1, δ.2 ++ true :: suf) = .letter (δ.1, δ.2 ++ false :: suf) := by
  simp [substSwapChildren]

/-- Left-unit elimination substitution collapsing $\delta 0$ to the unit label $\mathrm{r}$ and
pulling $\delta 1 s$ up to $\delta s$. -/
def substUnitLeft {R : Type v} [DecidableEq R] (op : BIOp) (δ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun
    | [] => .letter δ
    | false :: _ => .opUnit op
    | true :: suf => .letter (δ.1, δ.2 ++ suf)

/-- Unfolding `substUnitLeft` outside `δ`'s subtree. -/
theorem substUnitLeft_of_not_isPrefix {R : Type v} [DecidableEq R] (op : BIOp)
    {δ x : PathLabel R} (hx : ¬ δ.IsPrefix x) : substUnitLeft op δ x = .letter x :=
  substPrefix_of_not_isPrefix _ hx

/-- Evaluation of `substUnitLeft op δ` at `δ`. -/
@[simp] theorem substUnitLeft_self {R : Type v} [DecidableEq R] (op : BIOp) (δ : PathLabel R) :
    substUnitLeft op δ δ = .letter δ := by simp [substUnitLeft]

/-- Evaluation of `substUnitLeft op δ` at `δ.left`. -/
@[simp] theorem substUnitLeft_left {R : Type v} [DecidableEq R] (op : BIOp) (δ : PathLabel R) :
    substUnitLeft op δ δ.left = .opUnit op := by simp [substUnitLeft, PathLabel.left_def]

/-- Evaluation of `substUnitLeft op δ` on `(δ.1, δ.2 ++ true :: suf)`. -/
@[simp] theorem substUnitLeft_right_append {R : Type v} [DecidableEq R] (op : BIOp)
    (δ : PathLabel R) (suf : List Bool) :
    substUnitLeft op δ (δ.1, δ.2 ++ true :: suf) = .letter (δ.1, δ.2 ++ suf) := by
  simp [substUnitLeft]

/-- Push-down substitution mapping $\delta s$ into the child subtree $\delta b s$. -/
def substPushChild {R : Type v} [DecidableEq R] (b : Bool) (δ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun suf ↦ .letter (δ.1, δ.2 ++ b :: suf)

/-- Unfolding `substPushChild` outside `δ`'s subtree. -/
theorem substPushChild_of_not_isPrefix {R : Type v} [DecidableEq R] (b : Bool)
    {δ x : PathLabel R} (hx : ¬ δ.IsPrefix x) : substPushChild b δ x = .letter x :=
  substPrefix_of_not_isPrefix _ hx

/-- Evaluation of `substPushChild b δ` on `(δ.1, δ.2 ++ suf)`. -/
@[simp] theorem substPushChild_append {R : Type v} [DecidableEq R] (b : Bool) (δ : PathLabel R)
    (suf : List Bool) :
    substPushChild b δ (δ.1, δ.2 ++ suf) = .letter (δ.1, δ.2 ++ b :: suf) := by
  simp [substPushChild]

/-- Evaluation of `substPushChild b δ` at `δ`. -/
@[simp] theorem substPushChild_self {R : Type v} [DecidableEq R] (b : Bool) (δ : PathLabel R) :
    substPushChild b δ δ = .letter (δ.1, δ.2 ++ [b]) := by
  simpa using substPushChild_append b δ []

/-- Right-implication premise substitution mapping $\delta$ to `l₂`, $\delta 0 s$ to $\delta s$,
and $\delta 1$ to `l₁`. -/
def substImpR {R : Type v} [DecidableEq R] (δ l₁ l₂ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun
    | [] => .letter l₂
    | false :: suf => .letter (δ.1, δ.2 ++ suf)
    | true :: _ => .letter l₁

/-- Evaluation of `substImpR` at `δ`. -/
@[simp] theorem substImpR_self {R : Type v} [DecidableEq R] (δ l₁ l₂ : PathLabel R) :
    substImpR δ l₁ l₂ δ = .letter l₂ := by simp [substImpR]

/-- Evaluation of `substImpR` on `(δ.1, δ.2 ++ false :: suf)`. -/
@[simp] theorem substImpR_left_append {R : Type v} [DecidableEq R] (δ l₁ l₂ : PathLabel R)
    (suf : List Bool) :
    substImpR δ l₁ l₂ (δ.1, δ.2 ++ false :: suf) = .letter (δ.1, δ.2 ++ suf) := by
  simp [substImpR]

/-- Evaluation of `substImpR` at `δ.right`. -/
@[simp] theorem substImpR_right {R : Type v} [DecidableEq R] (δ l₁ l₂ : PathLabel R) :
    substImpR δ l₁ l₂ δ.right = .letter l₁ := by simp [substImpR, PathLabel.right_def]

/-- Associativity substitution transforming right-associated `BTOL` addresses at `δ` into the
premise of `(A¹_r)` using fresh auxiliary letter `l₀`. -/
def substAssocToPremise₁ {R : Type v} [DecidableEq R] (δ l₀ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun
    | [] => .letter δ
    | false :: suf => .letter (δ.1, δ.2 ++ false :: false :: suf)
    | [true] => .letter l₀
    | true :: false :: suf => .letter (δ.1, δ.2 ++ false :: true :: suf)
    | true :: true :: suf => .letter (δ.1, δ.2 ++ true :: suf)

/-- Unfolding `substAssocToPremise₁` outside `δ`'s subtree. -/
theorem substAssocToPremise₁_of_not_isPrefix {R : Type v} [DecidableEq R] {δ l₀ x : PathLabel R}
    (hx : ¬ δ.IsPrefix x) : substAssocToPremise₁ δ l₀ x = .letter x :=
  substPrefix_of_not_isPrefix _ hx

/-- Evaluation of `substAssocToPremise₁` on `(δ.1, δ.2 ++ suf)` matches its branch function. -/
@[simp] theorem substAssocToPremise₁_append {R : Type v} [DecidableEq R] (δ l₀ : PathLabel R)
    (suf : List Bool) :
    substAssocToPremise₁ δ l₀ (δ.1, δ.2 ++ suf) = match suf with
      | [] => .letter δ
      | false :: s => .letter (δ.1, δ.2 ++ false :: false :: s)
      | [true] => .letter l₀
      | true :: false :: s => .letter (δ.1, δ.2 ++ false :: true :: s)
      | true :: true :: s => .letter (δ.1, δ.2 ++ true :: s) := by
  simp only [substAssocToPremise₁, substPrefix_append]; rfl

/-- Associativity substitution transforming left-associated `BTOL` addresses at `δ` into the
premise of `(A²_r)` using fresh auxiliary letter `l₀`. -/
def substAssocToPremise₂ {R : Type v} [DecidableEq R] (δ l₀ : PathLabel R) :
    PathLabel R → BILabel (PathLabel R) :=
  substPrefix δ fun
    | [] => .letter δ
    | [false] => .letter l₀
    | false :: false :: suf => .letter (δ.1, δ.2 ++ false :: suf)
    | false :: true :: suf => .letter (δ.1, δ.2 ++ true :: false :: suf)
    | true :: suf => .letter (δ.1, δ.2 ++ true :: true :: suf)

/-- Unfolding `substAssocToPremise₂` outside `δ`'s subtree. -/
theorem substAssocToPremise₂_of_not_isPrefix {R : Type v} [DecidableEq R] {δ l₀ x : PathLabel R}
    (hx : ¬ δ.IsPrefix x) : substAssocToPremise₂ δ l₀ x = .letter x :=
  substPrefix_of_not_isPrefix _ hx

/-- Evaluation of `substAssocToPremise₂` on `(δ.1, δ.2 ++ suf)` matches its branch function. -/
@[simp] theorem substAssocToPremise₂_append {R : Type v} [DecidableEq R] (δ l₀ : PathLabel R)
    (suf : List Bool) :
    substAssocToPremise₂ δ l₀ (δ.1, δ.2 ++ suf) = match suf with
      | [] => .letter δ
      | [false] => .letter l₀
      | false :: false :: s => .letter (δ.1, δ.2 ++ false :: s)
      | false :: true :: s => .letter (δ.1, δ.2 ++ true :: false :: s)
      | true :: s => .letter (δ.1, δ.2 ++ true :: true :: s) := by
  simp only [substAssocToPremise₂, substPrefix_append]; rfl

/-! ### `BTOL` Translation and One-Hole Bunch Context Decomposition -/

section BTOL
variable {P : Type u} {R : Type v}

/-- `BTOL` translation $\mathrm{BT}(\Gamma, \delta)$ of a bunch $\Gamma$ at path label $\delta$
into a pair `(cons, ant)` of label constraints and labeled antecedent formulas
(`\label{def:btol}`, `main.tex:3778-3793`). -/
def btolBunch : Bunch P → PathLabel R →
    Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)) ×
      Multiset (BIFormula P × BILabel (PathLabel R))
  | .form A, δ => (0, {(A, .letter δ)})
  | .aEmpty, δ => ({(.aUnit, .letter δ)}, 0)
  | .mEmpty, δ => ({(.mUnit, .letter δ)}, 0)
  | .mComb Γ₀ Γ₁, δ =>
    let r₀ := btolBunch Γ₀ δ.left; let r₁ := btolBunch Γ₁ δ.right
    ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (r₀.1 + r₁.1), r₀.2 + r₁.2)
  | .aComb Γ₀ Γ₁, δ =>
    let r₀ := btolBunch Γ₀ δ.left; let r₁ := btolBunch Γ₁ δ.right
    ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (r₀.1 + r₁.1), r₀.2 + r₁.2)

/-- Empty bunch ($\varnothing_{\mathfrak{m}}$ or $\varnothing_{\mathfrak{a}}$) selected by
`BIOp`. -/
@[expose] def btolEmpty : BIOp → Bunch P
  | .mul => .mEmpty | .add => .aEmpty

/-- Bunch combinator ($\Gamma_0 , \Gamma_1$ or $\Gamma_0 ; \Gamma_1$) selected by `BIOp`. -/
@[expose] def btolComb : BIOp → Bunch P → Bunch P → Bunch P
  | .mul => .mComb | .add => .aComb

/-- Definitional expansion of `btolBunch (.form A) δ`. -/
@[simp] theorem btolBunch_form (A : BIFormula P) (δ : PathLabel R) :
    btolBunch (.form A) δ = (0, {(A, .letter δ)}) := by rfl

/-- Definitional expansion of `btolBunch .aEmpty δ`. -/
@[simp] theorem btolBunch_aEmpty (δ : PathLabel R) :
    (btolBunch (.aEmpty : Bunch P) δ) = ({(.aUnit, .letter δ)}, 0) := by rfl

/-- Definitional expansion of `btolBunch .mEmpty δ`. -/
@[simp] theorem btolBunch_mEmpty (δ : PathLabel R) :
    (btolBunch (.mEmpty : Bunch P) δ) = ({(.mUnit, .letter δ)}, 0) := by rfl

/-- Definitional expansion of `btolBunch (.mComb Γ₀ Γ₁) δ`. -/
@[simp] theorem btolBunch_mComb (Γ₀ Γ₁ : Bunch P) (δ : PathLabel R) :
    btolBunch (.mComb Γ₀ Γ₁) δ =
      ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((btolBunch Γ₀ δ.left).1 + (btolBunch Γ₁ δ.right).1),
       (btolBunch Γ₀ δ.left).2 + (btolBunch Γ₁ δ.right).2) := by rfl

/-- Definitional expansion of `btolBunch (.aComb Γ₀ Γ₁) δ`. -/
@[simp] theorem btolBunch_aComb (Γ₀ Γ₁ : Bunch P) (δ : PathLabel R) :
    btolBunch (.aComb Γ₀ Γ₁) δ =
      ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((btolBunch Γ₀ δ.left).1 + (btolBunch Γ₁ δ.right).1),
       (btolBunch Γ₀ δ.left).2 + (btolBunch Γ₁ δ.right).2) := by rfl

/-- Definitional expansion of `btolBunch (btolEmpty op) δ`. -/
@[simp] theorem btolBunch_empty (op : BIOp) (δ : PathLabel R) :
    btolBunch (btolEmpty op : Bunch P) δ = ({(.opUnit op, .letter δ)}, 0) := by
  cases op <;> rfl

/-- Definitional expansion of `btolBunch (btolComb op Γ₀ Γ₁) δ`. -/
@[simp] theorem btolBunch_comb (op : BIOp) (Γ₀ Γ₁ : Bunch P) (δ : PathLabel R) :
    btolBunch (btolComb op Γ₀ Γ₁) δ =
      ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((btolBunch Γ₀ δ.left).1 + (btolBunch Γ₁ δ.right).1),
       (btolBunch Γ₀ δ.left).2 + (btolBunch Γ₁ δ.right).2) := by
  cases op <;> rfl

/-- `BTOL` translation $\mathrm{BTOL}(\Gamma \Rightarrow A, \delta)$ of an `LBI` sequent at path
label $\delta$ (`\label{def:btol}`, `main.tex:3794-3797`). -/
def btolSeq (Γ : Bunch P) (A : BIFormula P) (δ : PathLabel R) : GBISeq P (PathLabel R) :=
  let r := btolBunch Γ δ; ⟨r.1, r.2, {(A, .letter δ)}⟩

/-- Definitional expansion of `btolSeq`. -/
theorem btolSeq_eq (Γ : Bunch P) (A : BIFormula P) (δ : PathLabel R) :
    btolSeq Γ A δ = ⟨(btolBunch Γ δ).1, (btolBunch Γ δ).2, {(A, .letter δ)}⟩ := by rfl

/-- First worked `BTOL` illustration from `main.tex:3803-3850`: translating
$((\varnothing_{\mathfrak{m}} , p) ; q) \Rightarrow r$ at $\delta$. -/
theorem btol_example_one (p q r : P) (δ : PathLabel R) :
    btolSeq (.aComb (.mComb .mEmpty (.form (.atom p))) (.form (.atom q))) (.atom r) δ =
      ⟨(.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        (.mApp (.letter δ.left.left) (.letter δ.left.right), .letter δ.left) ::ₘ
        {(.mUnit, .letter δ.left.left)},
       (.atom p, .letter δ.left.right) ::ₘ {(.atom q, .letter δ.right)},
       {(.atom r, .letter δ)}⟩ := by
  simp only [btolSeq_eq, btolBunch_aComb, btolBunch_mComb, btolBunch_mEmpty, btolBunch_form,
    Multiset.zero_add, Multiset.add_zero]
  refine GBISeq.ext ?_ rfl rfl
  simp only [← Multiset.singleton_add]

/-- Second worked `BTOL` illustration from `main.tex:3851-3863`: translating
$((p -\!\ast (q \supset r) ; p -\!\ast q) , p) \Rightarrow r$ at $\delta$. -/
theorem btol_example_two (p q r : P) (δ : PathLabel R) :
    btolSeq (.mComb (.aComb (.form (.mImp (.atom p) (.aImp (.atom q) (.atom r))))
          (.form (.mImp (.atom p) (.atom q)))) (.form (.atom p))) (.atom r) δ =
      ⟨(.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        {(.aApp (.letter δ.left.left) (.letter δ.left.right), .letter δ.left)},
       (.mImp (.atom p) (.aImp (.atom q) (.atom r)), .letter δ.left.left) ::ₘ
        (.mImp (.atom p) (.atom q), .letter δ.left.right) ::ₘ {(.atom p, .letter δ.right)},
       {(.atom r, .letter δ)}⟩ := by
  simp only [btolSeq_eq, btolBunch_mComb, btolBunch_aComb, btolBunch_form, Multiset.add_zero]
  refine GBISeq.ext rfl ?_ rfl
  simp only [← Multiset.singleton_add, Multiset.add_assoc]

/-- Every label letter occurring in `btolBunch Γ δ` has `δ` as a path prefix. -/
theorem btolBunch_letters_isPrefix (Γ : Bunch P) (δ x : PathLabel R)
    (hx : (∃ c ∈ (btolBunch Γ δ).1, x ∈ c.1.letters ∨ x ∈ c.2.letters) ∨
          (∃ f ∈ (btolBunch Γ δ).2, x ∈ f.2.letters)) : δ.IsPrefix x := by
  induction Γ generalizing δ with
  | form A =>
    rcases hx with ⟨c, hc, _⟩ | ⟨f, hf, hfx⟩
    · rw [btolBunch_form] at hc; simp at hc
    · rw [btolBunch_form] at hf; rw [Multiset.mem_singleton.mp hf] at hfx
      exact hfx ▸ PathLabel.isPrefix_refl δ
  | aEmpty =>
    rcases hx with ⟨c, hc, hcx⟩ | ⟨f, hf, _⟩
    · rw [btolBunch_aEmpty] at hc; rw [Multiset.mem_singleton.mp hc] at hcx
      rcases hcx with h | h
      · rw [letters_aUnit] at h; exact False.elim h
      · rw [letters_letter] at h; exact h ▸ PathLabel.isPrefix_refl δ
    · rw [btolBunch_aEmpty] at hf; simp at hf
  | mEmpty =>
    rcases hx with ⟨c, hc, hcx⟩ | ⟨f, hf, _⟩
    · rw [btolBunch_mEmpty] at hc; rw [Multiset.mem_singleton.mp hc] at hcx
      rcases hcx with h | h
      · rw [letters_mUnit] at h; exact False.elim h
      · rw [letters_letter] at h; exact h ▸ PathLabel.isPrefix_refl δ
    · rw [btolBunch_mEmpty] at hf; simp at hf
  | mComb Γ₀ Γ₁ ih₀ ih₁ =>
    rw [btolBunch_mComb] at hx
    rcases hx with ⟨c, hc, hcx⟩ | ⟨f, hf, hfx⟩
    · rcases Multiset.mem_cons.mp hc with rfl | hc'
      · rcases hcx with h | h
        · rw [letters_mApp, letters_letter, letters_letter] at h
          rcases h with h | h
          · exact h ▸ PathLabel.isPrefix_left δ
          · exact h ▸ PathLabel.isPrefix_right δ
        · rw [letters_letter] at h; exact h ▸ PathLabel.isPrefix_refl δ
      · rcases Multiset.mem_add.mp hc' with hc₀ | hc₁
        · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) (ih₀ _ (Or.inl ⟨c, hc₀, hcx⟩))
        · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ)
            (ih₁ _ (Or.inl ⟨c, hc₁, hcx⟩))
    · rcases Multiset.mem_add.mp hf with hf₀ | hf₁
      · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) (ih₀ _ (Or.inr ⟨f, hf₀, hfx⟩))
      · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) (ih₁ _ (Or.inr ⟨f, hf₁, hfx⟩))
  | aComb Γ₀ Γ₁ ih₀ ih₁ =>
    rw [btolBunch_aComb] at hx
    rcases hx with ⟨c, hc, hcx⟩ | ⟨f, hf, hfx⟩
    · rcases Multiset.mem_cons.mp hc with rfl | hc'
      · rcases hcx with h | h
        · rw [letters_aApp, letters_letter, letters_letter] at h
          rcases h with h | h
          · exact h ▸ PathLabel.isPrefix_left δ
          · exact h ▸ PathLabel.isPrefix_right δ
        · rw [letters_letter] at h; exact h ▸ PathLabel.isPrefix_refl δ
      · rcases Multiset.mem_add.mp hc' with hc₀ | hc₁
        · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) (ih₀ _ (Or.inl ⟨c, hc₀, hcx⟩))
        · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ)
            (ih₁ _ (Or.inl ⟨c, hc₁, hcx⟩))
    · rcases Multiset.mem_add.mp hf with hf₀ | hf₁
      · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) (ih₀ _ (Or.inr ⟨f, hf₀, hfx⟩))
      · exact PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) (ih₁ _ (Or.inr ⟨f, hf₁, hfx⟩))

/-- Every target label `c.2` in `(btolBunch Γ δ).1` is a letter `.letter x` with `δ.IsPrefix x`. -/
theorem btolBunch_target_letter (Γ : Bunch P) (δ : PathLabel R)
    {c : BILabel (PathLabel R) × BILabel (PathLabel R)} (hc : c ∈ (btolBunch Γ δ).1) :
    ∃ x : PathLabel R, c.2 = .letter x ∧ δ.IsPrefix x := by
  induction Γ generalizing δ with
  | form A => rw [btolBunch_form] at hc; exact absurd hc (Multiset.notMem_zero _)
  | aEmpty =>
    rw [btolBunch_aEmpty] at hc; rw [Multiset.mem_singleton.mp hc]
    exact ⟨δ, rfl, PathLabel.isPrefix_refl δ⟩
  | mEmpty =>
    rw [btolBunch_mEmpty] at hc; rw [Multiset.mem_singleton.mp hc]
    exact ⟨δ, rfl, PathLabel.isPrefix_refl δ⟩
  | mComb Γ₀ Γ₁ ih₀ ih₁ =>
    rw [btolBunch_mComb] at hc
    rcases Multiset.mem_cons.mp hc with rfl | hc'
    · exact ⟨δ, rfl, PathLabel.isPrefix_refl δ⟩
    · rcases Multiset.mem_add.mp hc' with hc₀ | hc₁
      · obtain ⟨x, hx, hp⟩ := ih₀ _ hc₀
        exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp⟩
      · obtain ⟨x, hx, hp⟩ := ih₁ _ hc₁
        exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp⟩
  | aComb Γ₀ Γ₁ ih₀ ih₁ =>
    rw [btolBunch_aComb] at hc
    rcases Multiset.mem_cons.mp hc with rfl | hc'
    · exact ⟨δ, rfl, PathLabel.isPrefix_refl δ⟩
    · rcases Multiset.mem_add.mp hc' with hc₀ | hc₁
      · obtain ⟨x, hx, hp⟩ := ih₀ _ hc₀
        exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp⟩
      · obtain ⟨x, hx, hp⟩ := ih₁ _ hc₁
        exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp⟩

/-- Every antecedent formula label `f.2` in `(btolBunch Γ δ).2` is a letter `.letter x` with
`δ.IsPrefix x`. -/
theorem btolBunch_ant_letter (Γ : Bunch P) (δ : PathLabel R)
    {f : BIFormula P × BILabel (PathLabel R)} (hf : f ∈ (btolBunch Γ δ).2) :
    ∃ x : PathLabel R, f.2 = .letter x ∧ δ.IsPrefix x := by
  induction Γ generalizing δ with
  | form A =>
    rw [btolBunch_form] at hf; rw [Multiset.mem_singleton.mp hf]
    exact ⟨δ, rfl, PathLabel.isPrefix_refl δ⟩
  | aEmpty => rw [btolBunch_aEmpty] at hf; exact absurd hf (Multiset.notMem_zero _)
  | mEmpty => rw [btolBunch_mEmpty] at hf; exact absurd hf (Multiset.notMem_zero _)
  | mComb Γ₀ Γ₁ ih₀ ih₁ =>
    rw [btolBunch_mComb] at hf
    rcases Multiset.mem_add.mp hf with hf₀ | hf₁
    · obtain ⟨x, hx, hp⟩ := ih₀ _ hf₀
      exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp⟩
    · obtain ⟨x, hx, hp⟩ := ih₁ _ hf₁
      exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp⟩
  | aComb Γ₀ Γ₁ ih₀ ih₁ =>
    rw [btolBunch_aComb] at hf
    rcases Multiset.mem_add.mp hf with hf₀ | hf₁
    · obtain ⟨x, hx, hp⟩ := ih₀ _ hf₀
      exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp⟩
    · obtain ⟨x, hx, hp⟩ := ih₁ _ hf₁
      exact ⟨x, hx, PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp⟩

/-- Relative path re-indexing on `btolBunch`: any substitution `σ` sending `(r, p ++ s)` to
`.letter (r', p' ++ s)` transforms `btolBunch Γ (r, p)` into `btolBunch Γ (r', p')`. -/
theorem btolBunch_subst_prefix (Γ : Bunch P) (r r' : R) (p p' : List Bool)
    (σ : PathLabel R → BILabel (PathLabel R))
    (hσ : ∀ s : List Bool, σ (r, p ++ s) = .letter (r', p' ++ s)) :
    ((btolBunch Γ (r, p)).1.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
     (btolBunch Γ (r, p)).2.map (fun f ↦ (f.1, f.2.subst σ))) = btolBunch Γ (r', p') := by
  induction Γ generalizing p p' with
  | form A =>
    simp only [btolBunch_form, Multiset.map_zero, Multiset.map_singleton, subst_letter]
    simpa using hσ []
  | aEmpty =>
    simp only [btolBunch_aEmpty, Multiset.map_singleton, subst_letter, subst_aUnit,
      Multiset.map_zero]
    have hs0 := hσ []; simp only [List.append_nil] at hs0
    rw [hs0]
  | mEmpty =>
    simp only [btolBunch_mEmpty, Multiset.map_singleton, subst_letter, subst_mUnit,
      Multiset.map_zero]
    have hs0 := hσ []; simp only [List.append_nil] at hs0
    rw [hs0]
  | mComb Γ₀ Γ₁ ih₀ ih₁ =>
    have h₀ := Prod.mk.inj (ih₀ (p ++ [false]) (p' ++ [false]) fun s ↦ by
      simpa [List.append_assoc] using hσ (false :: s))
    have h₁ := Prod.mk.inj (ih₁ (p ++ [true]) (p' ++ [true]) fun s ↦ by
      simpa [List.append_assoc] using hσ (true :: s))
    simp only [btolBunch_mComb, PathLabel.left_def, PathLabel.right_def, Multiset.map_cons,
      Multiset.map_add, subst_mApp, subst_letter, Prod.mk.injEq] at h₀ h₁ ⊢
    refine ⟨?_, by rw [h₀.2, h₁.2]⟩
    rw [h₀.1, h₁.1]
    have hs0 := hσ []; have hsf := hσ [false]; have hst := hσ [true]
    simp only [List.append_nil] at hs0
    rw [hs0, hsf, hst]
  | aComb Γ₀ Γ₁ ih₀ ih₁ =>
    have h₀ := Prod.mk.inj (ih₀ (p ++ [false]) (p' ++ [false]) fun s ↦ by
      simpa [List.append_assoc] using hσ (false :: s))
    have h₁ := Prod.mk.inj (ih₁ (p ++ [true]) (p' ++ [true]) fun s ↦ by
      simpa [List.append_assoc] using hσ (true :: s))
    simp only [btolBunch_aComb, PathLabel.left_def, PathLabel.right_def, Multiset.map_cons,
      Multiset.map_add, subst_aApp, subst_letter, Prod.mk.injEq] at h₀ h₁ ⊢
    refine ⟨?_, by rw [h₀.2, h₁.2]⟩
    rw [h₀.1, h₁.1]
    have hs0 := hσ []; have hsf := hσ [false]; have hst := hσ [true]
    simp only [List.append_nil] at hs0
    rw [hs0, hsf, hst]

/-- Target path address of the hole of a one-hole bunch context `C` rooted at `δ`. -/
def BunchCtx.pathOf : BunchCtx P → PathLabel R → PathLabel R
  | .hole, δ => δ
  | .aLeft C _, δ | .mLeft C _, δ => C.pathOf δ.left
  | .aRight _ C, δ | .mRight _ C, δ => C.pathOf δ.right

/-- Definitional expansion of `BunchCtx.pathOf .hole`. -/
@[simp] theorem pathOf_hole (δ : PathLabel R) :
    (BunchCtx.hole : BunchCtx P).pathOf δ = δ := by rfl
/-- Definitional expansion of `BunchCtx.pathOf (.aLeft C Θ)`. -/
@[simp] theorem pathOf_aLeft (C : BunchCtx P) (Θ : Bunch P) (δ : PathLabel R) :
    (BunchCtx.aLeft C Θ).pathOf δ = C.pathOf δ.left := by rfl
/-- Definitional expansion of `BunchCtx.pathOf (.aRight Θ C)`. -/
@[simp] theorem pathOf_aRight (Θ : Bunch P) (C : BunchCtx P) (δ : PathLabel R) :
    (BunchCtx.aRight Θ C).pathOf δ = C.pathOf δ.right := by rfl
/-- Definitional expansion of `BunchCtx.pathOf (.mLeft C Θ)`. -/
@[simp] theorem pathOf_mLeft (C : BunchCtx P) (Θ : Bunch P) (δ : PathLabel R) :
    (BunchCtx.mLeft C Θ).pathOf δ = C.pathOf δ.left := by rfl
/-- Definitional expansion of `BunchCtx.pathOf (.mRight Θ C)`. -/
@[simp] theorem pathOf_mRight (Θ : Bunch P) (C : BunchCtx P) (δ : PathLabel R) :
    (BunchCtx.mRight Θ C).pathOf δ = C.pathOf δ.right := by rfl

/-- Context translation of a one-hole bunch context `C` at `δ` (all constraints and formulas
outside the hole). -/
def BunchCtx.btolCtx : BunchCtx P → PathLabel R →
    Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)) ×
      Multiset (BIFormula P × BILabel (PathLabel R))
  | .hole, _ => (0, 0)
  | .aLeft C Θ, δ =>
    let rC := C.btolCtx δ.left; let rΘ := btolBunch Θ δ.right
    ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (rC.1 + rΘ.1), rC.2 + rΘ.2)
  | .aRight Θ C, δ =>
    let rΘ := btolBunch Θ δ.left; let rC := C.btolCtx δ.right
    ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (rΘ.1 + rC.1), rΘ.2 + rC.2)
  | .mLeft C Θ, δ =>
    let rC := C.btolCtx δ.left; let rΘ := btolBunch Θ δ.right
    ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (rC.1 + rΘ.1), rC.2 + rΘ.2)
  | .mRight Θ C, δ =>
    let rΘ := btolBunch Θ δ.left; let rC := C.btolCtx δ.right
    ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (rΘ.1 + rC.1), rΘ.2 + rC.2)

/-- Definitional expansion of `BunchCtx.btolCtx .hole`. -/
@[simp] theorem btolCtx_hole (δ : PathLabel R) :
    (BunchCtx.hole : BunchCtx P).btolCtx δ = (0, 0) := by rfl
/-- Definitional expansion of `BunchCtx.btolCtx (.aLeft C Θ)`. -/
@[simp] theorem btolCtx_aLeft (C : BunchCtx P) (Θ : Bunch P) (δ : PathLabel R) :
    (BunchCtx.aLeft C Θ).btolCtx δ =
      ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((C.btolCtx δ.left).1 + (btolBunch Θ δ.right).1),
       (C.btolCtx δ.left).2 + (btolBunch Θ δ.right).2) := by rfl
/-- Definitional expansion of `BunchCtx.btolCtx (.aRight Θ C)`. -/
@[simp] theorem btolCtx_aRight (Θ : Bunch P) (C : BunchCtx P) (δ : PathLabel R) :
    (BunchCtx.aRight Θ C).btolCtx δ =
      ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((btolBunch Θ δ.left).1 + (C.btolCtx δ.right).1),
       (btolBunch Θ δ.left).2 + (C.btolCtx δ.right).2) := by rfl
/-- Definitional expansion of `BunchCtx.btolCtx (.mLeft C Θ)`. -/
@[simp] theorem btolCtx_mLeft (C : BunchCtx P) (Θ : Bunch P) (δ : PathLabel R) :
    (BunchCtx.mLeft C Θ).btolCtx δ =
      ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((C.btolCtx δ.left).1 + (btolBunch Θ δ.right).1),
       (C.btolCtx δ.left).2 + (btolBunch Θ δ.right).2) := by rfl
/-- Definitional expansion of `BunchCtx.btolCtx (.mRight Θ C)`. -/
@[simp] theorem btolCtx_mRight (Θ : Bunch P) (C : BunchCtx P) (δ : PathLabel R) :
    (BunchCtx.mRight Θ C).btolCtx δ =
      ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((btolBunch Θ δ.left).1 + (C.btolCtx δ.right).1),
       (btolBunch Θ δ.left).2 + (C.btolCtx δ.right).2) := by rfl

/-- `BTOL` translation of `C.plug Δ` decomposes cleanly into `C.btolCtx δ` and
`btolBunch Δ (C.pathOf δ)`. -/
theorem btolBunch_plug (C : BunchCtx P) (Δ : Bunch P) (δ : PathLabel R) :
    btolBunch (C.plug Δ) δ =
      ((C.btolCtx δ).1 + (btolBunch Δ (C.pathOf δ)).1,
       (C.btolCtx δ).2 + (btolBunch Δ (C.pathOf δ)).2) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  induction C generalizing δ with
  | hole => simp [btolCtx_hole, pathOf_hole]
  | aLeft C Θ ih =>
    simp only [plug_aLeft, btolBunch_aComb, btolCtx_aLeft, pathOf_aLeft, ih δ.left, Prod.mk.injEq]
    exact ⟨by simp only [← Multiset.singleton_add]; ac_rfl, by ac_rfl⟩
  | mLeft C Θ ih =>
    simp only [plug_mLeft, btolBunch_mComb, btolCtx_mLeft, pathOf_mLeft, ih δ.left, Prod.mk.injEq]
    exact ⟨by simp only [← Multiset.singleton_add]; ac_rfl, by ac_rfl⟩
  | aRight Θ C ih =>
    simp only [plug_aRight, btolBunch_aComb, btolCtx_aRight, pathOf_aRight, ih δ.right,
      Prod.mk.injEq]
    exact ⟨by simp only [← Multiset.singleton_add]; ac_rfl, by ac_rfl⟩
  | mRight Θ C ih =>
    simp only [plug_mRight, btolBunch_mComb, btolCtx_mRight, pathOf_mRight, ih δ.right,
      Prod.mk.injEq]
    exact ⟨by simp only [← Multiset.singleton_add]; ac_rfl, by ac_rfl⟩

/-- `C.pathOf δ` always extends `δ` by a suffix. -/
theorem BunchCtx.isPrefix_pathOf (C : BunchCtx P) (δ : PathLabel R) :
    δ.IsPrefix (C.pathOf δ) := by
  induction C generalizing δ with
  | hole => exact PathLabel.isPrefix_refl δ
  | aLeft C _ ih | mLeft C _ ih => exact PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) (ih _)
  | aRight _ C ih | mRight _ C ih =>
    exact PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) (ih _)

private lemma letters_opApp_letter_pair (op : BIOp) (a b x : PathLabel R)
    (hx : x ∈ (BILabel.opApp op (.letter a) (.letter b)).letters) : x = a ∨ x = b := by
  have h' : x ∈ ({a} : Set (PathLabel R)) ∪ {b} := by cases op <;> exact hx
  rcases h' with h | h
  · exact Or.inl h
  · exact Or.inr h

private lemma btolCtx_snd_and_ant_not_isPrefix_left (op : BIOp) {C : BunchCtx P} {Θ : Bunch P}
    {δ x : PathLabel R}
    (ih : ∀ (δ' : PathLabel R),
      ((∃ c ∈ (C.btolCtx δ').1, x ∈ c.2.letters) ∨
        (∃ f ∈ (C.btolCtx δ').2, x ∈ f.2.letters)) → ¬ (C.pathOf δ').IsPrefix x)
    (hx : (∃ c ∈ ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((C.btolCtx δ.left).1 + (btolBunch Θ δ.right).1)), x ∈ c.2.letters) ∨
      (∃ f ∈ ((C.btolCtx δ.left).2 + (btolBunch Θ δ.right).2), x ∈ f.2.letters)) :
    ¬ (C.pathOf δ.left).IsPrefix x := by
  have hpref : δ.left.IsPrefix (C.pathOf δ.left) := C.isPrefix_pathOf δ.left
  rcases hx with ⟨c, hc, hcx⟩ | ⟨f, hf, hfx⟩
  · rcases Multiset.mem_cons.mp hc with rfl | hc'
    · rw [letters_letter, Set.mem_singleton_iff] at hcx
      exact fun hp ↦ PathLabel.not_isPrefix_left_self δ
        (PathLabel.isPrefix_trans hpref (hcx ▸ hp))
    · rcases Multiset.mem_add.mp hc' with hcC | hcΘ
      · exact ih δ.left (Or.inl ⟨c, hcC, hcx⟩)
      · have hΘ := btolBunch_letters_isPrefix Θ δ.right x (Or.inl ⟨c, hcΘ, Or.inr hcx⟩)
        exact fun hp ↦ PathLabel.not_isPrefix_left_of_right hΘ (PathLabel.isPrefix_trans hpref hp)
  · rcases Multiset.mem_add.mp hf with hfC | hfΘ
    · exact ih δ.left (Or.inr ⟨f, hfC, hfx⟩)
    · have hΘ := btolBunch_letters_isPrefix Θ δ.right x (Or.inr ⟨f, hfΘ, hfx⟩)
      exact fun hp ↦ PathLabel.not_isPrefix_left_of_right hΘ (PathLabel.isPrefix_trans hpref hp)

private lemma btolCtx_snd_and_ant_not_isPrefix_right (op : BIOp) {Θ : Bunch P} {C : BunchCtx P}
    {δ x : PathLabel R}
    (ih : ∀ (δ' : PathLabel R),
      ((∃ c ∈ (C.btolCtx δ').1, x ∈ c.2.letters) ∨
        (∃ f ∈ (C.btolCtx δ').2, x ∈ f.2.letters)) → ¬ (C.pathOf δ').IsPrefix x)
    (hx : (∃ c ∈ ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        ((btolBunch Θ δ.left).1 + (C.btolCtx δ.right).1)), x ∈ c.2.letters) ∨
      (∃ f ∈ ((btolBunch Θ δ.left).2 + (C.btolCtx δ.right).2), x ∈ f.2.letters)) :
    ¬ (C.pathOf δ.right).IsPrefix x := by
  have hpref : δ.right.IsPrefix (C.pathOf δ.right) := C.isPrefix_pathOf δ.right
  rcases hx with ⟨c, hc, hcx⟩ | ⟨f, hf, hfx⟩
  · rcases Multiset.mem_cons.mp hc with rfl | hc'
    · rw [letters_letter, Set.mem_singleton_iff] at hcx
      exact fun hp ↦ PathLabel.not_isPrefix_right_self δ
        (PathLabel.isPrefix_trans hpref (hcx ▸ hp))
    · rcases Multiset.mem_add.mp hc' with hcΘ | hcC
      · have hΘ := btolBunch_letters_isPrefix Θ δ.left x (Or.inl ⟨c, hcΘ, Or.inr hcx⟩)
        exact fun hp ↦ PathLabel.not_isPrefix_right_of_left hΘ (PathLabel.isPrefix_trans hpref hp)
      · exact ih δ.right (Or.inl ⟨c, hcC, hcx⟩)
  · rcases Multiset.mem_add.mp hf with hfΘ | hfC
    · have hΘ := btolBunch_letters_isPrefix Θ δ.left x (Or.inr ⟨f, hfΘ, hfx⟩)
      exact fun hp ↦ PathLabel.not_isPrefix_right_of_left hΘ (PathLabel.isPrefix_trans hpref hp)
    · exact ih δ.right (Or.inr ⟨f, hfC, hfx⟩)

/-- Every target label letter occurring in `(C.btolCtx δ).1` lies outside `C.pathOf δ`'s
subtree, and every antecedent label letter occurring in `(C.btolCtx δ).2` lies outside
`C.pathOf δ`'s subtree. -/
theorem btolCtx_snd_and_ant_not_isPrefix (C : BunchCtx P) (δ x : PathLabel R)
    (hx : (∃ c ∈ (C.btolCtx δ).1, x ∈ c.2.letters) ∨
          (∃ f ∈ (C.btolCtx δ).2, x ∈ f.2.letters)) : ¬ (C.pathOf δ).IsPrefix x := by
  induction C generalizing δ with
  | hole =>
    rcases hx with ⟨_, hc, _⟩ | ⟨_, hf, _⟩ <;> [simp at hc; simp at hf]
  | aLeft C Θ ih =>
    simp only [btolCtx_aLeft, pathOf_aLeft] at hx ⊢
    exact btolCtx_snd_and_ant_not_isPrefix_left .add (fun δ' h ↦ ih δ' h) hx
  | mLeft C Θ ih =>
    simp only [btolCtx_mLeft, pathOf_mLeft] at hx ⊢
    exact btolCtx_snd_and_ant_not_isPrefix_left .mul (fun δ' h ↦ ih δ' h) hx
  | aRight Θ C ih =>
    simp only [btolCtx_aRight, pathOf_aRight] at hx ⊢
    exact btolCtx_snd_and_ant_not_isPrefix_right .add (fun δ' h ↦ ih δ' h) hx
  | mRight Θ C ih =>
    simp only [btolCtx_mRight, pathOf_mRight] at hx ⊢
    exact btolCtx_snd_and_ant_not_isPrefix_right .mul (fun δ' h ↦ ih δ' h) hx

private lemma btolCtx_cons_hole_spec_left (op : BIOp) {C : BunchCtx P} {Θ : Bunch P}
    {δ : PathLabel R}
    (ih : ∀ (δ' : PathLabel R) (c : BILabel (PathLabel R) × BILabel (PathLabel R)),
      c ∈ (C.btolCtx δ').1 →
      (∀ x ∈ c.1.letters, ¬ (C.pathOf δ').IsPrefix x) ∨
        ∃ op' l, (c.1 = .opApp op' (.letter (C.pathOf δ')) l ∨
            c.1 = .opApp op' l (.letter (C.pathOf δ'))) ∧
          ∀ x ∈ l.letters, ¬ (C.pathOf δ').IsPrefix x)
    {c : BILabel (PathLabel R) × BILabel (PathLabel R)}
    (hc : c ∈ (.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((C.btolCtx δ.left).1 + (btolBunch Θ δ.right).1)) :
    (∀ x ∈ c.1.letters, ¬ (C.pathOf δ.left).IsPrefix x) ∨
      ∃ op' l, (c.1 = .opApp op' (.letter (C.pathOf δ.left)) l ∨
          c.1 = .opApp op' l (.letter (C.pathOf δ.left))) ∧
        ∀ x ∈ l.letters, ¬ (C.pathOf δ.left).IsPrefix x := by
  have hpref : δ.left.IsPrefix (C.pathOf δ.left) := C.isPrefix_pathOf δ.left
  rcases Multiset.mem_cons.mp hc with rfl | hc'
  · by_cases hμ : C.pathOf δ.left = δ.left
    · refine Or.inr ⟨op, .letter δ.right, Or.inl (by simp [hμ]), fun x hx ↦ ?_⟩
      rw [letters_letter, Set.mem_singleton_iff] at hx; subst hx
      rw [hμ]; exact PathLabel.not_isPrefix_left_right δ
    · refine Or.inl fun x hx hp ↦ ?_
      rcases letters_opApp_letter_pair op δ.left δ.right x hx with rfl | rfl
      · exact hμ (PathLabel.eq_of_isPrefix_of_isPrefix_rev hpref hp)
      · exact PathLabel.not_isPrefix_left_right δ (PathLabel.isPrefix_trans hpref hp)
  · rcases Multiset.mem_add.mp hc' with hcC | hcΘ
    · exact ih δ.left c hcC
    · refine Or.inl fun x hx hp ↦ PathLabel.not_isPrefix_left_of_right
        (btolBunch_letters_isPrefix Θ δ.right x (Or.inl ⟨c, hcΘ, Or.inl hx⟩))
        (PathLabel.isPrefix_trans hpref hp)

private lemma btolCtx_cons_hole_spec_right (op : BIOp) {Θ : Bunch P} {C : BunchCtx P}
    {δ : PathLabel R}
    (ih : ∀ (δ' : PathLabel R) (c : BILabel (PathLabel R) × BILabel (PathLabel R)),
      c ∈ (C.btolCtx δ').1 →
      (∀ x ∈ c.1.letters, ¬ (C.pathOf δ').IsPrefix x) ∨
        ∃ op' l, (c.1 = .opApp op' (.letter (C.pathOf δ')) l ∨
            c.1 = .opApp op' l (.letter (C.pathOf δ'))) ∧
          ∀ x ∈ l.letters, ¬ (C.pathOf δ').IsPrefix x)
    {c : BILabel (PathLabel R) × BILabel (PathLabel R)}
    (hc : c ∈ (.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Θ δ.left).1 + (C.btolCtx δ.right).1)) :
    (∀ x ∈ c.1.letters, ¬ (C.pathOf δ.right).IsPrefix x) ∨
      ∃ op' l, (c.1 = .opApp op' (.letter (C.pathOf δ.right)) l ∨
          c.1 = .opApp op' l (.letter (C.pathOf δ.right))) ∧
        ∀ x ∈ l.letters, ¬ (C.pathOf δ.right).IsPrefix x := by
  have hpref : δ.right.IsPrefix (C.pathOf δ.right) := C.isPrefix_pathOf δ.right
  rcases Multiset.mem_cons.mp hc with rfl | hc'
  · by_cases hμ : C.pathOf δ.right = δ.right
    · refine Or.inr ⟨op, .letter δ.left, Or.inr (by simp [hμ]), fun x hx ↦ ?_⟩
      rw [letters_letter, Set.mem_singleton_iff] at hx; subst hx
      rw [hμ]; exact PathLabel.not_isPrefix_right_left δ
    · refine Or.inl fun x hx hp ↦ ?_
      rcases letters_opApp_letter_pair op δ.left δ.right x hx with rfl | rfl
      · exact PathLabel.not_isPrefix_right_left δ (PathLabel.isPrefix_trans hpref hp)
      · exact hμ (PathLabel.eq_of_isPrefix_of_isPrefix_rev hpref hp)
  · rcases Multiset.mem_add.mp hc' with hcΘ | hcC
    · refine Or.inl fun x hx hp ↦ PathLabel.not_isPrefix_right_of_left
        (btolBunch_letters_isPrefix Θ δ.left x (Or.inl ⟨c, hcΘ, Or.inl hx⟩))
        (PathLabel.isPrefix_trans hpref hp)
    · exact ih δ.right c hcC

/-- Every constraint left-hand side in `(C.btolCtx δ).1` either avoids the subtree `C.pathOf δ`
entirely or is the immediate parent application containing `.letter (C.pathOf δ)` and a sibling
label avoiding `C.pathOf δ`. -/
theorem btolCtx_cons_hole_spec (C : BunchCtx P) (δ : PathLabel R)
    {c : BILabel (PathLabel R) × BILabel (PathLabel R)} (hc : c ∈ (C.btolCtx δ).1) :
    (∀ x ∈ c.1.letters, ¬ (C.pathOf δ).IsPrefix x) ∨
      ∃ op l, (c.1 = .opApp op (.letter (C.pathOf δ)) l ∨
          c.1 = .opApp op l (.letter (C.pathOf δ))) ∧
        ∀ x ∈ l.letters, ¬ (C.pathOf δ).IsPrefix x := by
  induction C generalizing δ c with
  | hole => simp at hc
  | aLeft C Θ ih =>
    simp only [btolCtx_aLeft, pathOf_aLeft] at hc ⊢
    exact btolCtx_cons_hole_spec_left .add (fun δ' c' hc' ↦ ih δ' hc') hc
  | mLeft C Θ ih =>
    simp only [btolCtx_mLeft, pathOf_mLeft] at hc ⊢
    exact btolCtx_cons_hole_spec_left .mul (fun δ' c' hc' ↦ ih δ' hc') hc
  | aRight Θ C ih =>
    simp only [btolCtx_aRight, pathOf_aRight] at hc ⊢
    exact btolCtx_cons_hole_spec_right .add (fun δ' c' hc' ↦ ih δ' hc') hc
  | mRight Θ C ih =>
    simp only [btolCtx_mRight, pathOf_mRight] at hc ⊢
    exact btolCtx_cons_hole_spec_right .mul (fun δ' c' hc' ↦ ih δ' hc') hc

/-- Every proper descendant `x ≠ C.pathOf δ` of `C.pathOf δ` is completely absent from
`C.btolCtx δ`. -/
theorem btolCtx_not_strict_isPrefix (C : BunchCtx P) (δ x : PathLabel R)
    (hp : (C.pathOf δ).IsPrefix x) (hne : x ≠ C.pathOf δ) :
    ¬ ((∃ c ∈ (C.btolCtx δ).1, x ∈ c.1.letters ∨ x ∈ c.2.letters) ∨
       (∃ f ∈ (C.btolCtx δ).2, x ∈ f.2.letters)) := by
  rintro (⟨c, hc, hcx | hcx⟩ | ⟨f, hf, hfx⟩)
  · rcases btolCtx_cons_hole_spec C δ hc with hout | ⟨op, l, (h1 | h1), hl⟩
    · exact hout x hcx hp
    · rw [h1, BILabel.letters_opApp, letters_letter, Set.mem_union, Set.mem_singleton_iff] at hcx
      exact hcx.elim hne (fun hx ↦ hl x hx hp)
    · rw [h1, BILabel.letters_opApp, letters_letter, Set.mem_union, Set.mem_singleton_iff] at hcx
      exact hcx.elim (fun hx ↦ hl x hx hp) hne
  · exact btolCtx_snd_and_ant_not_isPrefix C δ x (Or.inl ⟨c, hc, hcx⟩) hp
  · exact btolCtx_snd_and_ant_not_isPrefix C δ x (Or.inr ⟨f, hf, hfx⟩) hp

/-- Context constraints and formulas are fixed by any `substPrefix (C.pathOf δ) f` that fixes the
hole letter `C.pathOf δ`. -/
theorem btolCtx_substPrefix_eq {R : Type v} [DecidableEq R] (C : BunchCtx P) (δ : PathLabel R)
    (f : List Bool → BILabel (PathLabel R)) (h0 : f [] = .letter (C.pathOf δ)) :
    (C.btolCtx δ).1.map (fun c ↦ (c.1.subst (substPrefix (C.pathOf δ) f),
        c.2.subst (substPrefix (C.pathOf δ) f))) = (C.btolCtx δ).1 ∧
    (C.btolCtx δ).2.map (fun g ↦ (g.1, g.2.subst (substPrefix (C.pathOf δ) f))) =
        (C.btolCtx δ).2 := by
  have hroot : substPrefix (C.pathOf δ) f (C.pathOf δ) = .letter (C.pathOf δ) := by
    rw [substPrefix_self, h0]
  constructor
  · rw [map_cons_congr (σ₂ := .letter) fun c hc x hx ↦ ?_]
    · simp
    · rcases hx with hx1 | hx2
      · rcases btolCtx_cons_hole_spec C δ hc with hout | ⟨op, l, (h1 | h1), hl⟩
        · exact substPrefix_of_not_isPrefix f (hout x hx1)
        · rw [h1, BILabel.letters_opApp, letters_letter, Set.mem_union,
            Set.mem_singleton_iff] at hx1
          exact hx1.elim (fun h ↦ h ▸ hroot) (fun h ↦ substPrefix_of_not_isPrefix f (hl x h))
        · rw [h1, BILabel.letters_opApp, letters_letter, Set.mem_union,
            Set.mem_singleton_iff] at hx1
          exact hx1.elim (fun h ↦ substPrefix_of_not_isPrefix f (hl x h)) (fun h ↦ h ▸ hroot)
      · exact substPrefix_of_not_isPrefix f
          (btolCtx_snd_and_ant_not_isPrefix C δ x (Or.inl ⟨c, hc, hx2⟩))
  · rw [map_form_congr (σ₂ := .letter) fun g hg x hx ↦
      substPrefix_of_not_isPrefix f
        (btolCtx_snd_and_ant_not_isPrefix C δ x (Or.inr ⟨g, hg, hx⟩))]
    simp

/-- If `f [] = .letter (C.pathOf δ)`, then `substPrefix (C.pathOf δ) f δ = .letter δ`. -/
theorem substPrefix_pathOf_root {R : Type v} [DecidableEq R] (C : BunchCtx P) (δ : PathLabel R)
    (f : List Bool → BILabel (PathLabel R)) (h0 : f [] = .letter (C.pathOf δ)) :
    substPrefix (C.pathOf δ) f δ = .letter δ := by
  by_cases hp : (C.pathOf δ).IsPrefix δ
  · have heq := PathLabel.eq_of_isPrefix_of_isPrefix_rev (C.isPrefix_pathOf δ) hp
    have hself : substPrefix (C.pathOf δ) f (C.pathOf δ) = .letter (C.pathOf δ) :=
      (substPrefix_self (C.pathOf δ) f).trans h0
    have heq' : substPrefix (C.pathOf δ) f δ = substPrefix (C.pathOf δ) f (C.pathOf δ) :=
      congrArg (substPrefix (C.pathOf δ) f) heq.symm
    exact heq'.trans (hself.trans (congrArg BILabel.letter heq))
  · exact substPrefix_of_not_isPrefix f hp

private noncomputable def btolCtx_bot_left (op : BIOp) (δ : PathLabel R)
    (C₁ C₀ : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)))
    (Γ Δ : Multiset (BIFormula P × BILabel (PathLabel R)))
    (h : GBIDeriv ⟨(.bot, .letter δ) ::ₘ
      ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ C₁) + C₀, Γ, Δ⟩) :
    GBIDeriv ⟨(.bot, .letter δ.left) ::ₘ
      ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ C₁) + C₀, Γ, Δ⟩ := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have hw := h.wkL (C₁ := {(.opApp op .bot (.letter δ.right), .letter δ), (.bot, .letter δ.left)})
    (Γ₁ := 0)
  have hw' : GBIDeriv ⟨(.bot, .letter δ) ::ₘ (.opApp op .bot (.letter δ.right), .letter δ) ::ₘ
      (.bot, .letter δ.left) ::ₘ
      (.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (C₁ + C₀), Γ, Δ⟩ :=
    castSeq hw (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
      (Multiset.add_zero _) rfl
  have hp : GBIDeriv ⟨(.opApp op .bot (.letter δ.right), .letter δ) ::ₘ
      (.bot, .letter δ.left) ::ₘ
      (.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (C₁ + C₀), Γ, Δ⟩ := by
    cases op
    · exact .projMAbs₁ rfl hw'
    · exact .projA₁ hw'
  exact castSeq (.compat₁ op hp) (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl

private noncomputable def btolCtx_bot_right (op : BIOp) (δ : PathLabel R)
    (C₁ C₀ : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)))
    (Γ Δ : Multiset (BIFormula P × BILabel (PathLabel R)))
    (h : GBIDeriv ⟨(.bot, .letter δ) ::ₘ
      ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ C₁) + C₀, Γ, Δ⟩) :
    GBIDeriv ⟨(.bot, .letter δ.right) ::ₘ
      ((.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ C₁) + C₀, Γ, Δ⟩ := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have hw := h.wkL (C₁ := {(.opApp op (.letter δ.left) .bot, .letter δ), (.bot, .letter δ.right)})
    (Γ₁ := 0)
  have hw' : GBIDeriv ⟨(.bot, .letter δ) ::ₘ (.opApp op (.letter δ.left) .bot, .letter δ) ::ₘ
      (.bot, .letter δ.right) ::ₘ
      (.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (C₁ + C₀), Γ, Δ⟩ :=
    castSeq hw (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
      (Multiset.add_zero _) rfl
  have hp : GBIDeriv ⟨(.opApp op (.letter δ.left) .bot, .letter δ) ::ₘ
      (.bot, .letter δ.right) ::ₘ
      (.opApp op (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ (C₁ + C₀), Γ, Δ⟩ := by
    cases op
    · exact .projMAbs₂ rfl hw'
    · exact .projA₂ hw'
  exact castSeq (.compat₂ op hp) (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl

/-- Falsity propagation through translated bunch contexts in repaired `GBI`: if $\bot$ holds at
`C.pathOf δ`, then `(C.btolCtx δ).1` derives `(.bot, .letter δ)` (using `projMAbs₁`/`projMAbs₂`
at multiplicative context nodes). -/
theorem btolCtx_bot (C : BunchCtx P) (δ : PathLabel R)
    (C₀ : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)))
    (Γ Δ : Multiset (BIFormula P × BILabel (PathLabel R)))
    (h : GBIDeriv ⟨(.bot, .letter δ) ::ₘ (C.btolCtx δ).1 + C₀, Γ, Δ⟩) :
    Nonempty (GBIDeriv ⟨(.bot, .letter (C.pathOf δ)) ::ₘ (C.btolCtx δ).1 + C₀, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  induction C generalizing δ C₀ with
  | hole => exact ⟨h⟩
  | aLeft C Θ ih =>
    simp only [pathOf_aLeft, btolCtx_aLeft] at h ⊢
    obtain ⟨d⟩ := ih δ.left ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        (btolBunch Θ δ.right).1 + C₀)
      (castSeq (btolCtx_bot_left .add δ _ C₀ Γ Δ h)
        (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl)
    exact ⟨castSeq d (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩
  | aRight Θ C ih =>
    simp only [pathOf_aRight, btolCtx_aRight] at h ⊢
    obtain ⟨d⟩ := ih δ.right ((.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        (btolBunch Θ δ.left).1 + C₀)
      (castSeq (btolCtx_bot_right .add δ _ C₀ Γ Δ h)
        (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl)
    exact ⟨castSeq d (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩
  | mLeft C Θ ih =>
    simp only [pathOf_mLeft, btolCtx_mLeft] at h ⊢
    obtain ⟨d⟩ := ih δ.left ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        (btolBunch Θ δ.right).1 + C₀)
      (castSeq (btolCtx_bot_left .mul δ _ C₀ Γ Δ h)
        (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl)
    exact ⟨castSeq d (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩
  | mRight Θ C ih =>
    simp only [pathOf_mRight, btolCtx_mRight] at h ⊢
    obtain ⟨d⟩ := ih δ.right ((.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
        (btolBunch Θ δ.left).1 + C₀)
      (castSeq (btolCtx_bot_right .mul δ _ C₀ Γ Δ h)
        (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl)
    exact ⟨castSeq d (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩

end BTOL

end Papers.arxiv_2312_03426
