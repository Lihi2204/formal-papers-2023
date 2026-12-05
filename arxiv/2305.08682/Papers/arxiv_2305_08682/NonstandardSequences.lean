module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling,
   "Quantifier-free induction for lists", arXiv:2305.08682, https://arxiv.org/abs/2305.08682,
   DOI: https://doi.org/10.1007/s00153-024-00923-8. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.Sequence

/-!
# Transfinite Sequences and Canonical Non-Standard $\omega$-Sequences (`arXiv:2305.08682`)

Formalizes the transfinite sequence associativity and left-cancellation properties of Section 2.3
and the family $\mathcal{N} = \{ w \frown N_k \mid w \in \mathbb{N}^*, k \in \mathbb{N} \}$ of
non-standard $\omega$-sequences with unique minimal tail decompositions $(w_N, k_N)$ from
Stefan Hetzl and Jannik Vierling, *Quantifier-free induction for lists* (`arXiv:2305.08682`,
Sections 2.3 and 3).

## Main declarations

- **Transfinite sequence properties** (`Papers.arxiv_2305_08682`):
  `ordSeq_append_assoc`, `ordSeq_append_left_cancel`.
- **Tail sequences & $\mathcal{N}$**: `tailSeq`, `len_tailSeq`, `tailSeq_get_natCast`,
  `cons_tailSeq_succ`, `tailSeq_inj`, `tailSeq_split`, `natCast_lt_ofList_append_tailSeq_len`,
  `ofList_append_tailSeq_get_natCast`, `ofList_append_tailSeq_get_eq`, `NonstandardN`,
  `len_eq_omega0_of_mem_NonstandardN`, `ne_ofList_of_mem_NonstandardN`,
  `tailSeq_mem_NonstandardN`, `cons_mem_NonstandardN`, `ofList_append_mem_NonstandardN`,
  `mem_NonstandardN_of_cons`, `ofList_append_tailSeq_right_cancel`.
- **Unique minimal tail decompositions**: `IsMinimalTailDecomp`, `exists_minimal_tail_decomp`,
  `le_of_isMinimalTailDecomp`, `eq_of_isMinimalTailDecomp`, `mainPrefix`, `mainIndex`,
  `mainPrefix_append_mainIndex_eq`, `isMinimalTailDecomp_mainPrefix_mainIndex`,
  `mainPrefix_eq_of_isMinimal`, `mainIndex_eq_of_isMinimal`, `mainPrefix_tailSeq`,
  `mainIndex_tailSeq`, `mainPrefix_ofList_append_tailSeq_of_lt`,
  `mainIndex_ofList_append_tailSeq_of_lt`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{def:concatenation_ord_indexed_sequences}`: `Ordinal.Seq.append`.
- `\label{lem:ordinal_indexed_sequence_concatenation_has_left_cancellation}`:
  `ordSeq_append_assoc`, `ordSeq_append_left_cancel`.
- `\label{def:suffix}`: `Ordinal.Seq.suffix`.
- `\label{def:transfinite_sequence_flattening}`: `Ordinal.Seq.flatten`, `Ordinal.Seq.repeat`.
- `\label{def:two_step:non_standard_elements}`: `tailSeq`, `NonstandardN`, `IsMinimalTailDecomp`,
  `exists_minimal_tail_decomp`, `le_of_isMinimalTailDecomp`, `eq_of_isMinimalTailDecomp`,
  `mainPrefix`, `mainIndex`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2305_08682

/-! ### 1. Associativity and Left Cancellation of Ordinal-Indexed Sequence Concatenation -/

/-- Associativity of ordinal-indexed sequence concatenation: `a ⌢ (b ⌢ c) = (a ⌢ b) ⌢ c`. -/
theorem ordSeq_append_assoc {α : Type u} (a b c : Ordinal.Seq.{u, v} α) :
    a.append (b.append c) = (a.append b).append c :=
  (Ordinal.Seq.append_assoc a b c).symm

/-- Left cancellation of ordinal-indexed sequence concatenation: if `a ⌢ b = a ⌢ c`, then
`b = c`. -/
theorem ordSeq_append_left_cancel {α : Type u} {a b c : Ordinal.Seq.{u, v} α}
    (h : a.append b = a.append c) : b = c :=
  Ordinal.Seq.append_left_cancel h

/-! ### 2. Non-Standard Sequences `tailSeq` and `NonstandardN` -/

section NonstandardElements

/-- The strictly increasing $\omega$-sequence $N_k = (k, k + 1, k + 2, \dots)$ in
`Ordinal.Seq.{0, 0} ℕ`. -/
noncomputable def tailSeq (k : ℕ) : Ordinal.Seq.{0, 0} ℕ where
  len := Ordinal.omega0
  get := fun _ hi ↦ k + Classical.choose (Ordinal.lt_omega0.mp hi)

/-- Definitional unfolding of `tailSeq`. -/
lemma tailSeq_def (k : ℕ) :
    tailSeq k = ⟨Ordinal.omega0, fun _ hi ↦ k + Classical.choose (Ordinal.lt_omega0.mp hi)⟩ := rfl

/-- Every tail sequence `tailSeq k` has ordinal length `Ordinal.omega0`. -/
@[simp, grind =]
theorem len_tailSeq (k : ℕ) : (tailSeq k).len = Ordinal.omega0 := rfl

/-- Indexing `tailSeq k` at a finite ordinal `(n : Ordinal.{0})` yields `k + n`. -/
@[simp, grind =]
theorem tailSeq_get_natCast (k n : ℕ) (hn : (n : Ordinal.{0}) < (tailSeq k).len) :
    (tailSeq k).get n hn = k + n := by
  have hk : Classical.choose (Ordinal.lt_omega0.mp hn) = n :=
    Nat.cast_inj.mp (Classical.choose_spec (Ordinal.lt_omega0.mp hn)).symm
  change k + Classical.choose (Ordinal.lt_omega0.mp hn) = k + n
  rw [hk]

/-- Prepending `k` to `tailSeq (k + 1)` recovers `tailSeq k`. -/
theorem cons_tailSeq_succ (k : ℕ) : Ordinal.Seq.cons k (tailSeq (k + 1)) = tailSeq k := by
  apply Ordinal.Seq.ext
    (by rw [Ordinal.Seq.len_cons, len_tailSeq, len_tailSeq, Ordinal.one_add_omega0])
  intro i hi₁ hi₂
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (len_tailSeq k ▸ hi₂)
  rw [tailSeq_get_natCast]
  cases n with
  | zero =>
    have h0 : (0 : Ordinal.{0}) < (Ordinal.Seq.cons k (tailSeq (k + 1))).len := by
      rw [Ordinal.Seq.len_cons, len_tailSeq, Ordinal.one_add_omega0]
      exact Ordinal.natCast_lt_omega0 0
    rw [Ordinal.Seq.get_congr rfl (Nat.cast_zero : ((0 : ℕ) : Ordinal.{0}) = 0) hi₁ h0,
      Ordinal.Seq.cons_get_zero, add_zero]
  | succ m =>
    have hm : (m : Ordinal.{0}) < (tailSeq (k + 1)).len := Ordinal.natCast_lt_omega0 m
    have heq : ((m + 1 : ℕ) : Ordinal.{0}) = 1 + (m : Ordinal.{0}) := Nat.cast_add_one_comm m
    have hi' : 1 + (m : Ordinal.{0}) < (Ordinal.Seq.cons k (tailSeq (k + 1))).len := by
      rw [Ordinal.Seq.len_cons, len_tailSeq]
      exact (add_lt_add_iff_left 1).mpr hm
    rw [Ordinal.Seq.get_congr rfl heq hi₁ hi', Ordinal.Seq.cons_get_add_one k (tailSeq (k + 1)) hm,
      tailSeq_get_natCast]
    omega

/-- `tailSeq` is injective: `tailSeq k₁ = tailSeq k₂ ↔ k₁ = k₂`. -/
@[simp, grind =]
theorem tailSeq_inj {k₁ k₂ : ℕ} : tailSeq k₁ = tailSeq k₂ ↔ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 := Ordinal.Seq.get_congr h rfl
    (by rw [len_tailSeq]; exact Ordinal.natCast_lt_omega0 0)
    (by rw [len_tailSeq]; exact Ordinal.natCast_lt_omega0 0)
  simpa only [tailSeq_get_natCast, add_zero] using h0

/-- Splitting off a finite initial block `(k, k + 1, ..., k + s - 1)` from `tailSeq k`. -/
theorem tailSeq_split (k s : ℕ) :
    (Ordinal.Seq.ofList (List.ofFn fun i : Fin s ↦ k + i.val)).append (tailSeq (k + s)) =
      tailSeq k := by
  induction s generalizing k with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have hfun : (fun i : Fin s ↦ k + (i.val + 1)) = fun i : Fin s ↦ (k + 1) + i.val := by
      funext i; omega
    rw [hfun]
    have hadd : k + (s + 1) = (k + 1) + s := by omega
    rw [hadd, ih (k + 1), cons_tailSeq_succ]

/-- Every finite natural number is strictly less than the length of `(ofList w).append (tailSeq k)`.
-/
lemma natCast_lt_ofList_append_tailSeq_len (w : List ℕ) (k n : ℕ) :
    (n : Ordinal.{0}) < ((Ordinal.Seq.ofList w).append (tailSeq k)).len := by
  rw [Ordinal.Seq.len_append, len_tailSeq, Ordinal.Seq.len_ofList, Ordinal.natCast_add_omega0]
  exact Ordinal.natCast_lt_omega0 n

/-- Pointwise evaluation of `(ofList w).append (tailSeq k)` at finite index `n`. -/
lemma ofList_append_tailSeq_get_natCast (w : List ℕ) (k n : ℕ)
    (hn : (n : Ordinal.{0}) < ((Ordinal.Seq.ofList w).append (tailSeq k)).len) :
    ((Ordinal.Seq.ofList w).append (tailSeq k)).get n hn =
      if h : n < w.length then w[n] else k + (n - w.length) := by
  split_ifs with h
  · have hlt : (n : Ordinal.{0}) < (Ordinal.Seq.ofList w).len := by
      rw [Ordinal.Seq.len_ofList]; exact Nat.cast_lt.mpr h
    rw [Ordinal.Seq.append_get_left (Ordinal.Seq.ofList w) (tailSeq k) hlt,
      Ordinal.Seq.ofList_get_natCast]
  · have hle : w.length ≤ n := Nat.le_of_not_lt h
    have hlen : ((n - w.length : ℕ) : Ordinal.{0}) < (tailSeq k).len := Ordinal.natCast_lt_omega0 _
    have hadd :
        (n : Ordinal.{0}) = (Ordinal.Seq.ofList w).len + ((n - w.length : ℕ) : Ordinal.{0}) := by
      rw [Ordinal.Seq.len_ofList, ← Nat.cast_add, Nat.add_sub_cancel' hle]
    have hadd_lt : (Ordinal.Seq.ofList w).len + ((n - w.length : ℕ) : Ordinal.{0}) <
        ((Ordinal.Seq.ofList w).append (tailSeq k)).len := by
      rw [← hadd]; exact hn
    rw [Ordinal.Seq.get_congr rfl hadd hn hadd_lt,
      Ordinal.Seq.append_get_add (Ordinal.Seq.ofList w) (tailSeq k) hlen, tailSeq_get_natCast]

/-- Entrywise equality criterion for `(ofList w₁).append (tailSeq k₁)` and
`(ofList w₂).append (tailSeq k₂)`. -/
lemma ofList_append_tailSeq_get_eq {w₁ w₂ : List ℕ} {k₁ k₂ : ℕ}
    (heq : (Ordinal.Seq.ofList w₁).append (tailSeq k₁) =
      (Ordinal.Seq.ofList w₂).append (tailSeq k₂)) (i : ℕ) :
    (if _ : i < w₁.length then w₁[i] else k₁ + (i - w₁.length)) =
      (if _ : i < w₂.length then w₂[i] else k₂ + (i - w₂.length)) := by
  have h := Ordinal.Seq.get_congr heq rfl
    (natCast_lt_ofList_append_tailSeq_len w₁ k₁ i) (natCast_lt_ofList_append_tailSeq_len w₂ k₂ i)
  rwa [ofList_append_tailSeq_get_natCast, ofList_append_tailSeq_get_natCast] at h

/-- Right cancellation for finite prefixes prepended to the same `tailSeq k`. -/
theorem ofList_append_tailSeq_right_cancel {v₁ v₂ : List ℕ} {k : ℕ}
    (h : (Ordinal.Seq.ofList v₁).append (tailSeq k) =
      (Ordinal.Seq.ofList v₂).append (tailSeq k)) : v₁ = v₂ := by
  have hlen : v₁.length = v₂.length := by
    by_contra hne
    suffices hnot : ∀ (a b : List ℕ), a.length < b.length →
        (Ordinal.Seq.ofList a).append (tailSeq k) ≠ (Ordinal.Seq.ofList b).append (tailSeq k) by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hnot v₁ v₂ hlt h
      · exact hnot v₂ v₁ hlt h.symm
    intro a b hlt hab
    have hidx := ofList_append_tailSeq_get_eq hab b.length
    have h1 : ¬ (b.length < a.length) := not_lt.mpr hlt.le
    have h2 : ¬ (b.length < b.length) := lt_irrefl _
    simp only [h1, ↓reduceDIte, h2, Nat.sub_self, add_zero] at hidx
    omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  simpa [hi₁, hi₂] using ofList_append_tailSeq_get_eq h i

/-- The set $\mathcal{N}$ of non-standard $\omega$-sequences `{ w ⌢ N_k | w : List ℕ, k : ℕ }`. -/
def NonstandardN : Set (Ordinal.Seq.{0, 0} ℕ) :=
  { s | ∃ (w : List ℕ) (k : ℕ), s = (Ordinal.Seq.ofList w).append (tailSeq k) }

@[simp, grind =]
lemma mem_NonstandardN_iff {s : Ordinal.Seq.{0, 0} ℕ} :
    s ∈ NonstandardN ↔ ∃ (w : List ℕ) (k : ℕ), s = (Ordinal.Seq.ofList w).append (tailSeq k) :=
  Iff.rfl

/-- Every sequence in `NonstandardN` has ordinal length `Ordinal.omega0`. -/
theorem len_eq_omega0_of_mem_NonstandardN {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ NonstandardN) :
    s.len = Ordinal.omega0 := by
  obtain ⟨w, k, rfl⟩ := hs
  rw [Ordinal.Seq.len_append, Ordinal.Seq.len_ofList, len_tailSeq, Ordinal.natCast_add_omega0]

/-- No sequence in `NonstandardN` equals a finite list embedding `Ordinal.Seq.ofList v`. -/
theorem ne_ofList_of_mem_NonstandardN {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ NonstandardN)
    (v : List ℕ) : s ≠ Ordinal.Seq.ofList v := by
  intro h
  have hlen : s.len = (Ordinal.Seq.ofList v).len := congrArg Ordinal.Seq.len h
  rw [len_eq_omega0_of_mem_NonstandardN hs, Ordinal.Seq.len_ofList] at hlen
  exact (Ordinal.natCast_lt_omega0 v.length).ne hlen.symm

/-- Every `tailSeq k` belongs to `NonstandardN`. -/
theorem tailSeq_mem_NonstandardN (k : ℕ) : tailSeq k ∈ NonstandardN :=
  ⟨[], k, by simp⟩

/-- `NonstandardN` is closed under prepending an element via `Ordinal.Seq.cons`. -/
theorem cons_mem_NonstandardN (a : ℕ) {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ NonstandardN) :
    Ordinal.Seq.cons a s ∈ NonstandardN := by
  obtain ⟨w, k, rfl⟩ := hs
  exact ⟨a :: w, k, by simp⟩

/-- `NonstandardN` is closed under prepending a finite list via `ofList` and `append`. -/
theorem ofList_append_mem_NonstandardN (w : List ℕ) {s : Ordinal.Seq.{0, 0} ℕ}
    (hs : s ∈ NonstandardN) : (Ordinal.Seq.ofList w).append s ∈ NonstandardN := by
  obtain ⟨w', k, rfl⟩ := hs
  exact ⟨w ++ w', k, by simp [Ordinal.Seq.append_assoc]⟩

/-- `NonstandardN` is closed under tail predecessors (`cons` inversion). -/
theorem mem_NonstandardN_of_cons {a : ℕ} {s : Ordinal.Seq.{0, 0} ℕ}
    (hs : Ordinal.Seq.cons a s ∈ NonstandardN) : s ∈ NonstandardN := by
  obtain ⟨w, k, h⟩ := hs
  cases w with
  | nil =>
    rw [Ordinal.Seq.ofList_nil, Ordinal.Seq.empty_append, ← cons_tailSeq_succ] at h
    exact ⟨[], k + 1, by simpa using (Ordinal.Seq.cons_inj.mp h).2⟩
  | cons b w' =>
    rw [Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append] at h
    exact ⟨w', k, (Ordinal.Seq.cons_inj.mp h).2⟩

/-! ### 3. Unique Minimal Tail Decompositions `(w_N, k_N)` -/

/-- Minimality predicate for a tail decomposition `(w, k)` of a non-standard sequence:
either `w` is empty, `k = 0`, or the last entry of `w` is not `k - 1`. -/
def IsMinimalTailDecomp (w : List ℕ) (k : ℕ) : Prop :=
  w = [] ∨ k = 0 ∨ w.getLast? ≠ some (k - 1)

/-- Definitional unfolding of `IsMinimalTailDecomp`. -/
lemma isMinimalTailDecomp_def (w : List ℕ) (k : ℕ) :
    IsMinimalTailDecomp w k = (w = [] ∨ k = 0 ∨ w.getLast? ≠ some (k - 1)) := rfl

/-- Every tail decomposition `(w, k)` admits a minimal decomposition `(w', k')` representing the
same sequence. -/
theorem exists_minimal_tail_decomp (w : List ℕ) (k : ℕ) :
    ∃ w' : List ℕ, ∃ k' : ℕ, IsMinimalTailDecomp w' k' ∧
      (Ordinal.Seq.ofList w').append (tailSeq k') = (Ordinal.Seq.ofList w).append (tailSeq k) := by
  suffices h : ∀ n : ℕ, ∀ (w : List ℕ) (k : ℕ), w.length = n →
      ∃ w' : List ℕ, ∃ k' : ℕ, IsMinimalTailDecomp w' k' ∧
        (Ordinal.Seq.ofList w').append (tailSeq k') = (Ordinal.Seq.ofList w).append (tailSeq k) from
    h w.length w k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w k hn
    by_cases hm : IsMinimalTailDecomp w k
    · exact ⟨w, k, hm, rfl⟩
    · have hm' : w ≠ [] ∧ k ≠ 0 ∧ w.getLast? = some (k - 1) := by
        simpa [IsMinimalTailDecomp, not_or] using hm
      rcases hm' with ⟨hwne, hk0, hlast⟩
      have hdrop : w.dropLast ++ [k - 1] = w := by
        have h1 := List.dropLast_append_getLast hwne
        have h2 : w.getLast hwne = k - 1 := by
          have := List.getLast?_eq_some_getLast hwne
          rw [hlast] at this
          exact Option.some.inj this.symm
        rwa [h2] at h1
      have hlen : w.dropLast.length < n := by
        rw [← hn, List.length_dropLast]
        exact Nat.sub_lt (List.length_pos_of_ne_nil hwne) Nat.zero_lt_one
      obtain ⟨w', k', hm', heq⟩ := ih w.dropLast.length hlen w.dropLast (k - 1) rfl
      refine ⟨w', k', hm', heq.trans ?_⟩
      conv_rhs => rw [← hdrop, Ordinal.Seq.ofList_append, Ordinal.Seq.append_assoc]
      congr 1
      rw [Ordinal.Seq.ofList_cons, Ordinal.Seq.ofList_nil, Ordinal.Seq.cons_append,
        Ordinal.Seq.empty_append]
      conv_lhs => rw [← cons_tailSeq_succ (k - 1), Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]

/-- Simultaneous minimality: if `(w₁, k₁)` is a minimal tail decomposition of a sequence equal to
`(ofList w₂).append (tailSeq k₂)`, then `w₁.length ≤ w₂.length ∧ k₁ ≤ k₂`. -/
theorem le_of_isMinimalTailDecomp {w₁ w₂ : List ℕ} {k₁ k₂ : ℕ}
    (hm : IsMinimalTailDecomp w₁ k₁)
    (heq : (Ordinal.Seq.ofList w₁).append (tailSeq k₁) =
      (Ordinal.Seq.ofList w₂).append (tailSeq k₂)) :
    w₁.length ≤ w₂.length ∧ k₁ ≤ k₂ := by
  have hlen_le : w₁.length ≤ w₂.length := by
    by_contra hlt
    push Not at hlt
    have hw1_ne : w₁ ≠ [] := fun h0 ↦ by
      rw [h0, List.length_nil] at hlt; exact Nat.not_lt_zero _ hlt
    have hidx1 := ofList_append_tailSeq_get_eq heq (w₁.length - 1)
    have hidx2 := ofList_append_tailSeq_get_eq heq w₁.length
    have hlt1 : w₁.length - 1 < w₁.length := Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.zero_lt_one
    have hnot1 : ¬ (w₁.length - 1 < w₂.length) := by omega
    have hnot2 : ¬ (w₁.length < w₁.length) := lt_irrefl _
    have hnot3 : ¬ (w₁.length < w₂.length) := not_lt.mpr hlt.le
    simp only [hlt1, ↓reduceDIte, hnot1] at hidx1
    simp only [hnot2, ↓reduceDIte, hnot3, Nat.sub_self, add_zero] at hidx2
    rcases hm with rfl | hk1_0 | hlast
    · exact hw1_ne rfl
    · omega
    · apply hlast
      rw [List.getLast?_eq_some_getLast hw1_ne, List.getLast_eq_getElem]
      congr 1
      omega
  refine ⟨hlen_le, ?_⟩
  have hidx := ofList_append_tailSeq_get_eq heq w₂.length
  have h1 : ¬ (w₂.length < w₁.length) := not_lt.mpr hlen_le
  have h2 : ¬ (w₂.length < w₂.length) := lt_irrefl _
  simp only [h1, ↓reduceDIte, h2, Nat.sub_self, add_zero] at hidx
  omega

/-- Uniqueness of minimal tail decompositions. -/
theorem eq_of_isMinimalTailDecomp {w₁ w₂ : List ℕ} {k₁ k₂ : ℕ}
    (hm₁ : IsMinimalTailDecomp w₁ k₁) (hm₂ : IsMinimalTailDecomp w₂ k₂)
    (heq : (Ordinal.Seq.ofList w₁).append (tailSeq k₁) =
      (Ordinal.Seq.ofList w₂).append (tailSeq k₂)) :
    w₁ = w₂ ∧ k₁ = k₂ := by
  have h12 := le_of_isMinimalTailDecomp hm₁ heq
  have h21 := le_of_isMinimalTailDecomp hm₂ heq.symm
  have hlen : w₁.length = w₂.length := le_antisymm h12.1 h21.1
  refine ⟨List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_, le_antisymm h12.2 h21.2⟩
  simpa [hi₁, hi₂] using ofList_append_tailSeq_get_eq heq i

/-- Existence of a minimal tail decomposition for any `s ∈ NonstandardN`. -/
lemma exists_minimal_tail_decomp_of_mem {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ NonstandardN) :
    ∃ p : List ℕ × ℕ, IsMinimalTailDecomp p.1 p.2 ∧
      (Ordinal.Seq.ofList p.1).append (tailSeq p.2) = s := by
  obtain ⟨w, k, rfl⟩ := hs
  obtain ⟨w', k', hm, heq⟩ := exists_minimal_tail_decomp w k
  exact ⟨(w', k'), hm, heq⟩

/-- The canonical minimal prefix $w_N$ of a sequence `s` (defaulting to `[]` off `NonstandardN`). -/
noncomputable def mainPrefix (s : Ordinal.Seq.{0, 0} ℕ) : List ℕ := by
  classical
  exact if hs : s ∈ NonstandardN then (exists_minimal_tail_decomp_of_mem hs).choose.1 else []

/-- Definitional unfolding of `mainPrefix`. -/
lemma mainPrefix_def (s : Ordinal.Seq.{0, 0} ℕ) :
    mainPrefix s = by classical
      exact if hs : s ∈ NonstandardN then (exists_minimal_tail_decomp_of_mem hs).choose.1 else [] :=
  rfl

/-- The canonical minimal tail index $k_N$ of a sequence `s` (defaulting to `0` off
`NonstandardN`). -/
noncomputable def mainIndex (s : Ordinal.Seq.{0, 0} ℕ) : ℕ := by
  classical
  exact if hs : s ∈ NonstandardN then (exists_minimal_tail_decomp_of_mem hs).choose.2 else 0

/-- Definitional unfolding of `mainIndex`. -/
lemma mainIndex_def (s : Ordinal.Seq.{0, 0} ℕ) :
    mainIndex s = by classical
      exact if hs : s ∈ NonstandardN then (exists_minimal_tail_decomp_of_mem hs).choose.2 else 0 :=
  rfl

/-- Every `s ∈ NonstandardN` decomposes as `(ofList (mainPrefix s)).append (tailSeq (mainIndex s))`.
-/
theorem mainPrefix_append_mainIndex_eq {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ NonstandardN) :
    (Ordinal.Seq.ofList (mainPrefix s)).append (tailSeq (mainIndex s)) = s := by
  have h1 : mainPrefix s = (exists_minimal_tail_decomp_of_mem hs).choose.1 := by
    classical dsimp only [mainPrefix]; split_ifs; rfl
  have h2 : mainIndex s = (exists_minimal_tail_decomp_of_mem hs).choose.2 := by
    classical dsimp only [mainIndex]; split_ifs; rfl
  rw [h1, h2]
  exact (exists_minimal_tail_decomp_of_mem hs).choose_spec.2

/-- For every `s : Ordinal.Seq.{0, 0} ℕ`, `(mainPrefix s, mainIndex s)` is a minimal tail
decomposition. -/
theorem isMinimalTailDecomp_mainPrefix_mainIndex (s : Ordinal.Seq.{0, 0} ℕ) :
    IsMinimalTailDecomp (mainPrefix s) (mainIndex s) := by
  classical
  dsimp only [mainPrefix, mainIndex]
  split_ifs with hs
  · exact (exists_minimal_tail_decomp_of_mem hs).choose_spec.1
  · exact Or.inl rfl

/-- Characterization of `mainPrefix` for any minimal tail decomposition. -/
theorem mainPrefix_eq_of_isMinimal {s : Ordinal.Seq.{0, 0} ℕ} {w : List ℕ} {k : ℕ}
    (hm : IsMinimalTailDecomp w k)
    (hs : (Ordinal.Seq.ofList w).append (tailSeq k) = s) : mainPrefix s = w := by
  have hmem : s ∈ NonstandardN := ⟨w, k, hs.symm⟩
  exact (eq_of_isMinimalTailDecomp (isMinimalTailDecomp_mainPrefix_mainIndex s) hm
    ((mainPrefix_append_mainIndex_eq hmem).trans hs.symm)).1

/-- Characterization of `mainIndex` for any minimal tail decomposition. -/
theorem mainIndex_eq_of_isMinimal {s : Ordinal.Seq.{0, 0} ℕ} {w : List ℕ} {k : ℕ}
    (hm : IsMinimalTailDecomp w k)
    (hs : (Ordinal.Seq.ofList w).append (tailSeq k) = s) : mainIndex s = k := by
  have hmem : s ∈ NonstandardN := ⟨w, k, hs.symm⟩
  exact (eq_of_isMinimalTailDecomp (isMinimalTailDecomp_mainPrefix_mainIndex s) hm
    ((mainPrefix_append_mainIndex_eq hmem).trans hs.symm)).2

/-- `mainPrefix (tailSeq k)` is `[]`. -/
@[simp]
theorem mainPrefix_tailSeq (k : ℕ) : mainPrefix (tailSeq k) = [] :=
  mainPrefix_eq_of_isMinimal (k := k) (Or.inl rfl) (by simp)

/-- `mainIndex (tailSeq k)` is `k`. -/
@[simp]
theorem mainIndex_tailSeq (k : ℕ) : mainIndex (tailSeq k) = k :=
  mainIndex_eq_of_isMinimal (w := []) (Or.inl rfl) (by simp)

/-- When `w` is nonempty and `w.getLast hw + 1 < k`, `(w, k)` is minimal so `mainPrefix` recovers
`w`. -/
theorem mainPrefix_ofList_append_tailSeq_of_lt {w : List ℕ} (hw : w ≠ []) {k : ℕ}
    (hk : w.getLast hw + 1 < k) :
    mainPrefix ((Ordinal.Seq.ofList w).append (tailSeq k)) = w := by
  refine mainPrefix_eq_of_isMinimal (Or.inr (Or.inr fun hlast ↦ ?_)) rfl
  rw [List.getLast?_eq_some_getLast hw] at hlast
  have heq := Option.some.inj hlast
  omega

/-- When `w` is nonempty and `w.getLast hw + 1 < k`, `mainIndex` recovers `k`. -/
theorem mainIndex_ofList_append_tailSeq_of_lt {w : List ℕ} (hw : w ≠ []) {k : ℕ}
    (hk : w.getLast hw + 1 < k) :
    mainIndex ((Ordinal.Seq.ofList w).append (tailSeq k)) = k := by
  refine mainIndex_eq_of_isMinimal (Or.inr (Or.inr fun hlast ↦ ?_)) rfl
  rw [List.getLast?_eq_some_getLast hw] at hlast
  have heq := Option.some.inj hlast
  omega

end NonstandardElements

end Papers.arxiv_2305_08682
