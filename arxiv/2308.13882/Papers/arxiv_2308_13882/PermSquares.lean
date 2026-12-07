module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v2), https://arxiv.org/abs/2308.13882v2. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2308_13882.Defs

/-!
# Word Permutations, $\gamma$-Similarity, $\gamma$-Squares, and Shuffle $\gamma$-Squares

This module formalizes the permutation-similarity and generalized shuffle-square definitions from
Section 2.1 ("Notation and terminology") of Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz
Pleszczyński, *Variations on shuffle squares* (`arXiv:2308.13882v2`):

1. **Position-permuted words (`permuteWord`)**: $\gamma(W)_i = w_{\gamma_i}$ for
   `γ : Equiv.Perm (Fin n)`, contravariant composition $\tau(\sigma(W)) = (\sigma \cdot \tau)(W)$,
   permutation equivalence `(permuteWord γ w hw).Perm w`, letter-map naturality, and exact bridge
   to `List.rotate` via `finRotate n ^ k` (`permuteWord_finRotate_pow_eq_rotate`).
2. **$\gamma$-similarity, $\gamma$-squares, and shuffle $\gamma$-squares (`ArePermSimilar`,
   `IsPermSquare`, `IsShufflePermSquare`)**: symmetry, inverse invariance, identity specialization,
   letter-map preservation, computable decidability, and length/parity properties.
3. **Universal shuffle $\gamma$-square existence**
   (`exists_isShufflePermSquare_of_forall_even_count`): every word in which each letter occurs an
   even number of times is a shuffle $\gamma$-square for some permutation $\gamma \in S_{|W|/2}$,
   together with the concrete Section 2.1 benchmarks `sword`/`words` ($\gamma = 23451$) and
   `braze`/`zebra` ($\gamma = 34512$).

## Main declarations

- `permuteWord`, `length_permuteWord`, `getElem_permuteWord`, `get_permuteWord`,
  `permuteWord_one`, `permuteWord_permuteWord`, `permuteWord_inv_permuteWord`,
  `permuteWord_perm`, `permuteWord_map`, `permuteWord_finRotate_pow_eq_rotate`: permutation
  action on words of fixed length.
- `ArePermSimilar`, `ArePermSimilar.symm`, `arePermSimilar_comm`, `arePermSimilar_inv_iff`,
  `arePermSimilar_one_iff`, `ArePermSimilar.perm`, `ArePermSimilar.map`,
  `instDecidableArePermSimilar`: symmetric $\gamma$-similarity of words.
- `IsPermSquare`, `instDecidableIsPermSquare`, `IsShufflePermSquare`,
  `IsPermSquare.isShufflePermSquare`, `IsShufflePermSquare.length_eq`,
  `IsShufflePermSquare.even_count`, `isShufflePermSquare_inv_iff`, `isShufflePermSquare_one_iff`,
  `IsShufflePermSquare.map`, `instDecidableIsShufflePermSquare`: $\gamma$-squares and shuffle
  $\gamma$-squares.
- `exists_isShufflePermSquare_of_forall_even_count`: existence of a witnessing permutation
  $\gamma \in S_{|W|/2}$ for every even word.
- `permuteWord_sword`, `arePermSimilar_braze_zebra`: concrete word benchmarks from Section 2.1.

## Source correspondence

- `Variations.tex`, Section 2.1 ("Notation and terminology",
  lines 115–120):
  - Word permutation $\gamma(W) = w_{\gamma_1}\cdots w_{\gamma_n}$, $\gamma$-similarity,
    $\gamma$-squares, shuffle $\gamma$-squares, and examples `sword`/`words` and `braze`/`zebra`
    (lines 115–118): `permuteWord`, `permuteWord_finRotate_pow_eq_rotate`, `ArePermSimilar`,
    `IsPermSquare`, `IsShufflePermSquare`, `permuteWord_sword`, `arePermSimilar_braze_zebra`.
  - Existence of a permutation $\gamma$ making any even word a shuffle $\gamma$-square (line 119):
    `exists_isShufflePermSquare_of_forall_even_count`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. Word permutations, $\gamma$-similarity, $\gamma$-squares, and shuffle $\gamma$-squares -/

section PermSquares

variable {α β : Type*}

/-- Action of a permutation `γ : Equiv.Perm (Fin n)` on a word `w : List α` of length `n`, sending
`w` to the word whose `i`-th letter is `w[γ i]` ($\gamma(W)_i = w_{\gamma_i}$). -/
def permuteWord {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) (hw : w.length = n) : List α :=
  List.ofFn fun i : Fin n ↦ w.get ((γ i).cast hw.symm)

lemma permuteWord_def {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) (hw : w.length = n) :
    permuteWord γ w hw = List.ofFn fun i : Fin n ↦ w.get ((γ i).cast hw.symm) := rfl

@[simp, grind =]
theorem length_permuteWord {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) (hw : w.length = n) :
    (permuteWord γ w hw).length = n := by simp [permuteWord]

@[simp, grind =]
theorem getElem_permuteWord {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) (hw : w.length = n)
    (i : ℕ) (hi : i < (permuteWord γ w hw).length) :
    (permuteWord γ w hw)[i] =
      w[(γ ⟨i, by simpa [length_permuteWord] using hi⟩ : ℕ)]'(by
        rw [hw]; exact (γ ⟨i, by simpa [length_permuteWord] using hi⟩).isLt) := by
  simp [permuteWord]

@[grind =]
theorem get_permuteWord {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) (hw : w.length = n)
    (i : Fin (permuteWord γ w hw).length) :
    (permuteWord γ w hw).get i =
      w.get ((γ (i.cast (length_permuteWord γ w hw))).cast hw.symm) := by
  rw [get_eq_getElem, getElem_permuteWord]; rfl

@[simp, grind =]
theorem permuteWord_one {n : ℕ} (w : List α) (hw : w.length = n) :
    permuteWord (1 : Equiv.Perm (Fin n)) w hw = w := by subst hw; simp [permuteWord]

/-- Contravariant composition law for `permuteWord`: applying `σ` then `τ` equals applying
`σ * τ` since `(τ(σ(w)))_i = (σ(w))_{τ(i)} = w_{σ(τ(i))}`. -/
theorem permuteWord_permuteWord {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (w : List α)
    (hw : w.length = n) :
    permuteWord τ (permuteWord σ w hw) (length_permuteWord σ w hw) =
      permuteWord (σ * τ) w hw := by
  refine ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [getElem_permuteWord, Equiv.Perm.coe_mul, Function.comp_apply]

@[simp]
theorem permuteWord_inv_permuteWord {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α)
    (hw : w.length = n) :
    permuteWord γ⁻¹ (permuteWord γ w hw) (length_permuteWord γ w hw) = w := by
  rw [permuteWord_permuteWord, mul_inv_cancel, permuteWord_one]

/-- Permuting the positions of a word yields a `List.Perm`-equivalent word. -/
theorem permuteWord_perm {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) (hw : w.length = n) :
    (permuteWord γ w hw).Perm w := by
  subst hw; simpa [permuteWord_def, Function.comp_def] using γ.ofFn_comp_perm w.get

/-- `permuteWord` commutes with letterwise `List.map`. -/
theorem permuteWord_map (f : α → β) {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α)
    (hw : w.length = n) :
    (permuteWord γ w hw).map f = permuteWord γ (w.map f) (by rw [length_map, hw]) := by
  refine ext_getElem (by simp) fun i hi₁ _ ↦ ?_; simp [getElem_permuteWord]

/-- Applying `finRotate n ^ k` via `permuteWord` agrees with cyclic left rotation `w.rotate k`. -/
theorem permuteWord_finRotate_pow_eq_rotate {n : ℕ} (w : List α) (hw : w.length = n) (k : ℕ) :
    permuteWord (finRotate n ^ k) w hw = w.rotate k := by
  have hone : ∀ (v : List α) (hv : v.length = n), permuteWord (finRotate n) v hv = v.rotate 1 := by
    intro v hv; subst hv; rcases v with _ | ⟨a, v'⟩
    · rfl
    · refine ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      rw [getElem_permuteWord, getElem_rotate]; congr 1
      let j : Fin v'.length.succ := ⟨i, by simpa [length_permuteWord] using hi₁⟩
      change (finRotate v'.length.succ j : ℕ) = (i + 1) % (v'.length + 1)
      rw [coe_finRotate]; split_ifs with hlast
      · have hi_eq : i = v'.length := congrArg Fin.val hlast; subst hi_eq; simp
      · have hi_lt : i < v'.length := by
          have hne : i ≠ v'.length := fun heq ↦ hlast (Fin.ext heq)
          have hj : i < v'.length + 1 := j.isLt; omega
        exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ hi_lt)).symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← permuteWord_permuteWord]
    have hrot_len : (w.rotate k).length = n := by rw [length_rotate, hw]
    have hcongr : permuteWord (finRotate n) (permuteWord (finRotate n ^ k) w hw)
        (length_permuteWord (finRotate n ^ k) w hw) =
        permuteWord (finRotate n) (w.rotate k) hrot_len := by congr 1
    rw [hcongr, hone (w.rotate k) hrot_len, rotate_rotate]

/-- Two words `u, v : List α` of length `n` are *$\gamma$-similar* (`ArePermSimilar γ u v`) if
`u = permuteWord γ v hv` or `v = permuteWord γ u hu`. -/
def ArePermSimilar {n : ℕ} (γ : Equiv.Perm (Fin n)) (u v : List α) : Prop :=
  ∃ (hu : u.length = n) (hv : v.length = n), u = permuteWord γ v hv ∨ v = permuteWord γ u hu

lemma arePermSimilar_def {n : ℕ} (γ : Equiv.Perm (Fin n)) (u v : List α) :
    ArePermSimilar γ u v =
      ∃ (hu : u.length = n) (hv : v.length = n),
        u = permuteWord γ v hv ∨ v = permuteWord γ u hu := rfl

@[grind =]
theorem arePermSimilar_iff {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α} :
    ArePermSimilar γ u v ↔
      ∃ (hu : u.length = n) (hv : v.length = n),
        u = permuteWord γ v hv ∨ v = permuteWord γ u hu := Iff.rfl

/-- Symmetry of `ArePermSimilar`. -/
theorem ArePermSimilar.symm {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α}
    (h : ArePermSimilar γ u v) : ArePermSimilar γ v u := by
  obtain ⟨hu, hv, h₁ | h₂⟩ := h; exacts [⟨hv, hu, Or.inr h₁⟩, ⟨hv, hu, Or.inl h₂⟩]

/-- Commutativity equivalence for `ArePermSimilar`. -/
theorem arePermSimilar_comm {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α} :
    ArePermSimilar γ u v ↔ ArePermSimilar γ v u := ⟨ArePermSimilar.symm, ArePermSimilar.symm⟩

private lemma eq_permuteWord_inv_iff {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α}
    (hu : u.length = n) (hv : v.length = n) :
    u = permuteWord γ v hv ↔ permuteWord γ⁻¹ u hu = v :=
  ⟨fun h ↦ by subst h; exact permuteWord_inv_permuteWord γ v hv,
   fun h ↦ by subst h; rw [permuteWord_permuteWord, inv_mul_cancel, permuteWord_one]⟩

@[simp, grind =]
theorem arePermSimilar_inv_iff {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α} :
    ArePermSimilar γ⁻¹ u v ↔ ArePermSimilar γ u v := by
  rw [arePermSimilar_iff, arePermSimilar_iff]
  refine ⟨fun ⟨hu, hv, h⟩ ↦ ⟨hu, hv, ?_⟩, fun ⟨hu, hv, h⟩ ↦ ⟨hu, hv, ?_⟩⟩
  · rcases h with h₁ | h₂
    · exact Or.inr ((eq_permuteWord_inv_iff hv hu).mpr h₁.symm)
    · exact Or.inl ((eq_permuteWord_inv_iff hu hv).mpr h₂.symm)
  · rcases h with h₁ | h₂
    · exact Or.inr ((eq_permuteWord_inv_iff hu hv).mp h₁).symm
    · exact Or.inl ((eq_permuteWord_inv_iff hv hu).mp h₂).symm

/-- Two words are $1$-similar for `1 : Equiv.Perm (Fin n)` iff they are equal and have length
`n`. -/
@[simp, grind =]
theorem arePermSimilar_one_iff {n : ℕ} {u v : List α} :
    ArePermSimilar (1 : Equiv.Perm (Fin n)) u v ↔ u.length = n ∧ u = v := by
  rw [arePermSimilar_iff]
  refine ⟨fun ⟨hu, hv, h⟩ ↦ ?_, fun ⟨hu, rfl⟩ ↦ ⟨hu, hu, Or.inl (permuteWord_one u hu).symm⟩⟩
  rw [permuteWord_one, permuteWord_one] at h; rcases h with rfl | rfl <;> exact ⟨hu, rfl⟩

/-- Any two $\gamma$-similar words are permutations (`List.Perm`) of one another. -/
theorem ArePermSimilar.perm {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α}
    (h : ArePermSimilar γ u v) : u.Perm v := by
  obtain ⟨hu, hv, rfl | rfl⟩ := h
  exacts [permuteWord_perm γ v hv, (permuteWord_perm γ u hu).symm]

/-- `ArePermSimilar` is preserved under letterwise `List.map`. -/
theorem ArePermSimilar.map (f : α → β) {n : ℕ} {γ : Equiv.Perm (Fin n)} {u v : List α}
    (h : ArePermSimilar γ u v) : ArePermSimilar γ (u.map f) (v.map f) := by
  obtain ⟨hu, hv, h₁ | h₂⟩ := h
  · exact ⟨by rw [length_map, hu], by rw [length_map, hv], Or.inl (by rw [h₁, permuteWord_map])⟩
  · exact ⟨by rw [length_map, hu], by rw [length_map, hv], Or.inr (by rw [h₂, permuteWord_map])⟩

/-- Computable decidability of `ArePermSimilar` when equality on `α` is decidable. -/
instance instDecidableArePermSimilar [DecidableEq α] {n : ℕ} (γ : Equiv.Perm (Fin n))
    (u v : List α) : Decidable (ArePermSimilar γ u v) :=
  if hu : u.length = n then
    if hv : v.length = n then
      decidable_of_iff (u = permuteWord γ v hv ∨ v = permuteWord γ u hu)
        ⟨fun h ↦ ⟨hu, hv, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, hv', _⟩ ↦ hv hv'
  else isFalse fun ⟨hu', _, _⟩ ↦ hu hu'

/-- A word `w : List α` is a *$\gamma$-square* (`IsPermSquare γ w`) if `w = u ++ v` for some
$\gamma$-similar words `u` and `v`. -/
def IsPermSquare {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) : Prop :=
  ∃ u v : List α, ArePermSimilar γ u v ∧ w = u ++ v

lemma isPermSquare_def {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) :
    IsPermSquare γ w = ∃ u v : List α, ArePermSimilar γ u v ∧ w = u ++ v := rfl

@[simp, grind =]
theorem isPermSquare_iff {n : ℕ} {γ : Equiv.Perm (Fin n)} {w : List α} :
    IsPermSquare γ w ↔ ∃ u v : List α, ArePermSimilar γ u v ∧ w = u ++ v := Iff.rfl

/-- Computable decidability of `IsPermSquare` by splitting `w` into `w.take n` and `w.drop n`. -/
instance instDecidableIsPermSquare [DecidableEq α] {n : ℕ} (γ : Equiv.Perm (Fin n))
    (w : List α) : Decidable (IsPermSquare γ w) :=
  decidable_of_iff (w.length = 2 * n ∧ ArePermSimilar γ (w.take n) (w.drop n))
    ⟨fun ⟨_, hsim⟩ ↦ ⟨w.take n, w.drop n, hsim, (take_append_drop n w).symm⟩,
     fun ⟨u, v, hsim, hw⟩ ↦ by
      have ⟨hu, hv, _⟩ := hsim; subst hw
      have hlen : (u ++ v).length = 2 * n := by rw [length_append, hu, hv]; omega
      have htake : (u ++ v).take n = u := by subst hu; exact take_left
      have hdrop : (u ++ v).drop n = v := by subst hu; exact drop_left
      rw [htake, hdrop]; exact ⟨hlen, hsim⟩⟩

/-- A word `w : List α` is a *shuffle $\gamma$-square* (`IsShufflePermSquare γ w`) if `w` splits
into two disjoint subwords `u` and `v` (`IsShuffleOf u v w`) that are $\gamma$-similar. -/
def IsShufflePermSquare {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) : Prop :=
  ∃ u v : List α, IsShuffleOf u v w ∧ ArePermSimilar γ u v

lemma isShufflePermSquare_def {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : List α) :
    IsShufflePermSquare γ w = ∃ u v : List α, IsShuffleOf u v w ∧ ArePermSimilar γ u v := rfl

@[grind =]
theorem isShufflePermSquare_iff {n : ℕ} {γ : Equiv.Perm (Fin n)} {w : List α} :
    IsShufflePermSquare γ w ↔ ∃ u v : List α, IsShuffleOf u v w ∧ ArePermSimilar γ u v := Iff.rfl

/-- Every $\gamma$-square is a shuffle $\gamma$-square. -/
theorem IsPermSquare.isShufflePermSquare {n : ℕ} {γ : Equiv.Perm (Fin n)} {w : List α}
    (h : IsPermSquare γ w) : IsShufflePermSquare γ w := by
  obtain ⟨u, v, hsim, rfl⟩ := h; exact ⟨u, v, isShuffleOf_self_append u v, hsim⟩

/-- Every shuffle $\gamma$-square for `γ : Equiv.Perm (Fin n)` has length `2 * n`. -/
theorem IsShufflePermSquare.length_eq {n : ℕ} {γ : Equiv.Perm (Fin n)} {w : List α}
    (h : IsShufflePermSquare γ w) : w.length = 2 * n := by
  obtain ⟨u, v, hshuf, hu, hv, _⟩ := h; have := hshuf.length_eq; omega

/-- Every shuffle $\gamma$-square is an even word: each letter occurs an even number of times. -/
theorem IsShufflePermSquare.even_count [DecidableEq α] {n : ℕ} {γ : Equiv.Perm (Fin n)}
    {w : List α} (h : IsShufflePermSquare γ w) (a : α) : Even (w.count a) := by
  obtain ⟨u, _, hshuf, hsim⟩ := h
  have hc := hshuf.count_eq a; rw [← hsim.perm.count_eq] at hc; exact ⟨u.count a, hc.symm⟩

@[simp, grind =]
theorem isShufflePermSquare_inv_iff {n : ℕ} {γ : Equiv.Perm (Fin n)} {w : List α} :
    IsShufflePermSquare γ⁻¹ w ↔ IsShufflePermSquare γ w := by
  simp only [isShufflePermSquare_iff, arePermSimilar_inv_iff]

/-- For the identity permutation `1 : Equiv.Perm (Fin n)`, `IsShufflePermSquare 1 w` holds iff `w`
has length `2 * n` and is a shuffle square. -/
@[simp, grind =]
theorem isShufflePermSquare_one_iff {n : ℕ} {w : List α} :
    IsShufflePermSquare (1 : Equiv.Perm (Fin n)) w ↔ w.length = 2 * n ∧ IsShuffleSquare w := by
  rw [isShufflePermSquare_iff]
  refine ⟨fun ⟨u, v, hshuf, hsim⟩ ↦ ?_, fun ⟨hlen, u, hshuf⟩ ↦ ?_⟩
  · obtain ⟨hu, rfl⟩ := arePermSimilar_one_iff.mp hsim
    have := hshuf.length_eq; exact ⟨by omega, u, hshuf⟩
  · have hu : u.length = n := by have := hshuf.length_eq; omega
    exact ⟨u, u, hshuf, arePermSimilar_one_iff.mpr ⟨hu, rfl⟩⟩

/-- `IsShufflePermSquare` is preserved under letterwise `List.map`. -/
theorem IsShufflePermSquare.map (f : α → β) {n : ℕ} {γ : Equiv.Perm (Fin n)} {w : List α}
    (h : IsShufflePermSquare γ w) : IsShufflePermSquare γ (w.map f) := by
  obtain ⟨u, v, hshuf, hsim⟩ := h; exact ⟨u.map f, v.map f, hshuf.map f, hsim.map f⟩

/-- Computable decidability of `IsShufflePermSquare` via index-subset extraction over
`Finset (Fin w.length)`. -/
instance instDecidableIsShufflePermSquare [DecidableEq α] {n : ℕ} (γ : Equiv.Perm (Fin n))
    (w : List α) : Decidable (IsShufflePermSquare γ w) :=
  decidable_of_iff
    (∃ I : Finset (Fin w.length), ArePermSimilar γ (w.extractSubword I) (w.extractSubword Iᶜ))
    ⟨fun ⟨I, hsim⟩ ↦
      ⟨w.extractSubword I, w.extractSubword Iᶜ,
        isShuffleOf_iff_exists_extractSubword.mpr ⟨I, rfl, rfl⟩, hsim⟩,
     fun ⟨u, v, hshuf, hsim⟩ ↦ by
      obtain ⟨I, rfl, rfl⟩ := isShuffleOf_iff_exists_extractSubword.mp hshuf
      exact ⟨I, hsim⟩⟩

private lemma exists_permuteWord_of_perm {u v : List α} (h : u.Perm v) :
    ∃ γ : Equiv.Perm (Fin v.length), u = permuteWord γ v rfl := by
  induction h with
  | nil => exact ⟨1, rfl⟩
  | cons x _ ih =>
    rename_i l₁ l₂ _
    obtain ⟨γ, hγ⟩ := ih
    let γ' : Equiv.Perm (Fin (l₂.length + 1)) :=
      { toFun := Fin.cases 0 (fun j ↦ (γ j).succ)
        invFun := Fin.cases 0 (fun j ↦ (γ.symm j).succ)
        left_inv := fun j ↦ Fin.cases rfl (fun k ↦ by simp) j
        right_inv := fun j ↦ Fin.cases rfl (fun k ↦ by simp) j }
    refine ⟨γ', ?_⟩; rw [hγ]
    refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_permuteWord]
    rcases i with _ | i
    · rfl
    · have hi' : i < l₂.length := by simp only [length_permuteWord, length_cons] at hi₂; omega
      have hsucc : γ' ⟨i + 1, Nat.succ_lt_succ hi'⟩ = (γ ⟨i, hi'⟩).succ := rfl
      simp only [getElem_cons_succ, hsucc, Fin.val_succ, getElem_permuteWord]
  | swap x y l =>
    let γ : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 1
    refine ⟨γ, ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_⟩
    rw [getElem_permuteWord]
    rcases i with _ | _ | i
    · have h0 : γ 0 = 1 := Equiv.swap_apply_left 0 1
      change y = (x :: y :: l)[(γ 0 : ℕ)]; simp [h0]
    · have h1 : γ 1 = 0 := Equiv.swap_apply_right 0 1
      change x = (x :: y :: l)[(γ 1 : ℕ)]; simp [h1]
    · have hi' : i + 2 < l.length + 2 := by
        simp only [length_permuteWord, length_cons] at hi₂; omega
      have hiL : i < l.length := by omega
      have h2 : γ ⟨i + 2, hi'⟩ = ⟨i + 2, hi'⟩ := by
        refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ absurd (congrArg Fin.val h) (by simp)) ?_
        intro h
        have hv : i + 2 = (1 : Fin (l.length + 2)).val := congrArg Fin.val h
        have h1v : (1 : Fin (l.length + 2)).val = 1 := by
          change 1 % (l.length + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
        omega
      change l[i]'hiL = (x :: y :: l)[(γ ⟨i + 2, hi'⟩ : ℕ)]; simp [h2]
  | trans h₁ h₂ ih₁ ih₂ =>
    rename_i l₁ l₂ l₃
    obtain ⟨γ₁, hγ₁⟩ := ih₁; obtain ⟨γ₂, hγ₂⟩ := ih₂
    have hlen : l₂.length = l₃.length := h₂.length_eq
    let γ₁' : Equiv.Perm (Fin l₃.length) := (finCongr hlen).permCongr γ₁
    refine ⟨γ₂ * γ₁', ?_⟩; rw [hγ₁]
    refine ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_permuteWord, getElem_permuteWord]
    have hi₃ : i < l₃.length := by simpa [length_permuteWord] using hi₂
    have hval : (γ₁ ⟨i, hlen.symm ▸ hi₃⟩ : ℕ) = (γ₁' ⟨i, hi₃⟩ : ℕ) := by simp [γ₁']
    simp only [hval, hγ₂, getElem_permuteWord, Equiv.Perm.coe_mul, Function.comp_apply]

private def splitEvenAux [DecidableEq α] (oddSet : Finset α) : List α → List α × List α
  | [] => ([], [])
  | c :: w =>
      if c ∈ oddSet then
        ((splitEvenAux (oddSet.erase c) w).1, c :: (splitEvenAux (oddSet.erase c) w).2)
      else
        (c :: (splitEvenAux (insert c oddSet) w).1, (splitEvenAux (insert c oddSet) w).2)

private lemma isShuffleOf_splitEvenAux [DecidableEq α] (oddSet : Finset α) (w : List α) :
    IsShuffleOf (splitEvenAux oddSet w).1 (splitEvenAux oddSet w).2 w := by
  induction w generalizing oddSet with
  | nil => exact .nil
  | cons c w ih =>
    simp only [splitEvenAux]; split_ifs
    · exact .right (ih (oddSet.erase c))
    · exact .left (ih (insert c oddSet))

private lemma count_splitEvenAux [DecidableEq α] (oddSet : Finset α) (w : List α) (a : α) :
    (splitEvenAux oddSet w).1.count a =
        (if a ∈ oddSet then w.count a / 2 else (w.count a + 1) / 2) ∧
      (splitEvenAux oddSet w).2.count a =
        (if a ∈ oddSet then (w.count a + 1) / 2 else w.count a / 2) := by
  induction w generalizing oddSet with
  | nil => simp [splitEvenAux]
  | cons c w ih =>
    by_cases hc : c ∈ oddSet <;> simp only [splitEvenAux, hc, ↓reduceIte]
    · obtain ⟨ih₁, ih₂⟩ := ih (oddSet.erase c)
      by_cases hac : a = c
      · subst hac
        simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at ih₁ ih₂
        exact ⟨by rw [ih₁]; simp only [hc, ↓reduceIte, count_cons_self],
          by rw [count_cons_self, ih₂]; simp only [hc, ↓reduceIte, count_cons_self]; omega⟩
      · simp only [Finset.mem_erase, ne_eq, hac, not_false_eq_true, true_and] at ih₁ ih₂
        refine ⟨?_, ?_⟩
        · rw [ih₁, count_cons_of_ne (Ne.symm hac)]
        · rw [count_cons_of_ne (Ne.symm hac), ih₂, count_cons_of_ne (Ne.symm hac)]
    · obtain ⟨ih₁, ih₂⟩ := ih (insert c oddSet)
      by_cases hac : a = c
      · subst hac
        simp only [Finset.mem_insert_self, ↓reduceIte] at ih₁ ih₂
        exact ⟨by rw [count_cons_self, ih₁]; simp only [hc, ↓reduceIte, count_cons_self]; omega,
          by rw [ih₂]; simp only [hc, ↓reduceIte, count_cons_self]⟩
      · simp only [Finset.mem_insert, hac, false_or] at ih₁ ih₂
        refine ⟨?_, ?_⟩
        · rw [count_cons_of_ne (Ne.symm hac), ih₁, count_cons_of_ne (Ne.symm hac)]
        · rw [ih₂, count_cons_of_ne (Ne.symm hac)]

/-- Every even word `w` (`∀ a, Even (w.count a)`) is a shuffle $\gamma$-square for some permutation
`γ : Equiv.Perm (Fin (w.length / 2))`. -/
theorem exists_isShufflePermSquare_of_forall_even_count [DecidableEq α] {w : List α}
    (hw : ∀ a : α, Even (w.count a)) :
    ∃ γ : Equiv.Perm (Fin (w.length / 2)), IsShufflePermSquare γ w := by
  let u := (splitEvenAux ∅ w).1
  let v := (splitEvenAux ∅ w).2
  have hshuf : IsShuffleOf u v w := isShuffleOf_splitEvenAux ∅ w
  have hperm : u.Perm v := perm_iff_count.mpr fun a ↦ by
    obtain ⟨c₁, c₂⟩ := count_splitEvenAux ∅ w a
    obtain ⟨k, hk⟩ := hw a
    simp only [u, v, c₁, c₂, Finset.notMem_empty, ↓reduceIte, hk]; omega
  have hv_len : v.length = w.length / 2 := by
    have := hshuf.length_eq; have := hperm.length_eq; omega
  have hu_len : u.length = w.length / 2 := hperm.length_eq.trans hv_len
  obtain ⟨γ₀, hγ₀⟩ := exists_permuteWord_of_perm hperm
  let γ : Equiv.Perm (Fin (w.length / 2)) := (finCongr hv_len).permCongr γ₀
  refine ⟨γ, u, v, hshuf, hu_len, hv_len, Or.inl ?_⟩
  rw [hγ₀]
  refine ext_getElem (by simp [hv_len]) fun i _ _ ↦ ?_
  simp [γ, getElem_permuteWord]

end PermSquares

/-! ### 2. Concrete permutation-similarity benchmarks from Section 2.1 -/

section Benchmarks

/-- Applying the cyclic shift `finRotate 5` ($\gamma = 23451$) to `sword` produces `words`. -/
theorem permuteWord_sword : permuteWord (finRotate 5) "sword".toList rfl = "words".toList := by
  decide

/-- The words `braze` and `zebra` are $\gamma$-similar under $\gamma = 34512$
(`finRotate 5 ^ 2`). -/
theorem arePermSimilar_braze_zebra :
    ArePermSimilar (finRotate 5 ^ 2) "braze".toList "zebra".toList := by decide

end Benchmarks

end Papers.arxiv_2308_13882
