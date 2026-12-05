module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v1 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.StretchedEquivariance
public import Papers.arxiv_2303_14057.CombinatorialR2

/-!
# `(b, r)`-Stretched Fixed-Point Characterization, Partition Interpretation & Theorem 1.5

Formalization of the fixed-point characterization of `involutionStretched`
(Lemma 4.3, ), `(A, B, r)`-good ordered set partitions
(Definition 4.4, ), the stretched partition interpretation
(Corollary 4.5, ), the combinatorial proof of Theorem 1.5 for all `1 ≤ b` and `2 ≤ r`, and the
`b = 2, n = 1` literal
`"size 1"` wording counterexample from Engbers, Galvin, and Smyth, *"Reciprocals of thinned
exponential series"* ([arXiv:2303.14057v1](https://arxiv.org/abs/2303.14057v1),
`4-arxiv-submission-2.tex`), proved under standard Lean axioms.

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Sec. 1,  (ll. 167–173)**: `thm_odd_endedstretched`,
  `errata_thm_odd_endedstretched_b2_n1`.
- **Sec. 4.2,  (ll. 709–745)**: `CanRGroupTail`,
  `inFreezeSkipTuple`, `IsGoodStretchedRunSizes`, `IsStretchedGood`,
  `involutionStretched_eq_self_iff_isStretchedGood`, `involutionStretched_fixed_mem_posPartitions`,
  `lem_topbottomeltsstretched`.
- **Sec. 4.3,  (Def. 4.4) &
  (Cor. 4.5, ll. 754–775)**: `IsABrGood`, `stretchedGoodPartitions`, `abrGoodPartitions`,
  `cor_partitioninterp_stretched`, `cor_partitioninterpstretched`.

## Formalization notes
In `4-arxiv-submission-2.tex` (`arXiv:2303.14057v1`, Theorem 1.5, l. 172), the statement writes
`"size 1"` instead of the base block size `b` (`errata_thm_odd_endedstretched_b2_n1` at
`b = 2, n = 1` gives `c_1 = 0` vs. `1` size-`1` partition of `[1]`). The repaired statement
(`thm_odd_endedstretched`) uses base block size `b`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### `splitBy` Segment-Appending Helpers for Chains -/

section SplitByChains

private lemma splitBy_ne_nil_of_ne_nil' {α : Type*} (r : α → α → Bool) {l : List α} (hl : l ≠ []) :
    l.splitBy r ≠ [] := fun h ↦ hl (by simpa [h] using (List.flatten_splitBy r l).symm)
private lemma getLast_getLast_splitBy' {α : Type*} (r : α → α → Bool) {l : List α} (hl : l ≠ []) :
    let ms := l.splitBy r; have hms : ms ≠ [] := splitBy_ne_nil_of_ne_nil' r hl
    have hg : ms.getLast hms ≠ [] :=
      fun h0 ↦ List.nil_notMem_splitBy r l (h0 ▸ List.getLast_mem hms)
    (ms.getLast hms).getLast hg = l.getLast hl := by
  intro ms hms hg
  have hf : ms.dropLast.flatten ++ ms.getLast hms = l := by
    simpa [List.flatten_append] using
      (congrArg List.flatten (List.dropLast_append_getLast hms)).trans (List.flatten_splitBy r l)
  have hlast := congrArg (·.getLast?) hf
  rw [List.getLast?_append_of_ne_nil _ hg, List.getLast?_eq_some_getLast hl,
    List.getLast?_eq_some_getLast hg, Option.some.injEq] at hlast
  exact hlast
private lemma isChain_append_singleton_of_head' {α : Type*} (R : α → α → Prop)
    {init : List (List α)} {g : List α} (hg : g ≠ []) {x : α}
    (hc : (init ++ [g]).IsChain fun g₁ g₂ ↦ ∃ h₁ h₂, R (g₁.getLast h₁) (g₂.head h₂)) :
    (init ++ [g ++ [x]]).IsChain fun g₁ g₂ ↦ ∃ h₁ h₂, R (g₁.getLast h₁) (g₂.head h₂) := by
  induction init with
  | nil => simp
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp only [List.nil_append, List.cons_append, List.isChain_cons_cons, List.IsChain.singleton,
        and_true] at hc ⊢
      obtain ⟨h₁, _, hr⟩ := hc
      exact ⟨h₁, List.append_ne_nil_of_left_ne_nil hg _, by rwa [List.head_append_of_ne_nil hg]⟩
    · simp only [List.cons_append, List.isChain_cons_cons] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
private lemma splitBy_append_singleton_of_false' {α : Type*} (r : α → α → Bool) {l : List α}
    (hl : l ≠ []) {x : α} (hf : r (l.getLast hl) x = false) :
    (l ++ [x]).splitBy r = l.splitBy r ++ [[x]] := by
  have hms := splitBy_ne_nil_of_ne_nil' r hl
  have hspec := List.splitBy_eq_iff.mp (rfl : l.splitBy r = l.splitBy r)
  rw [List.splitBy_eq_iff, List.isChain_append]
  refine ⟨by rw [List.flatten_append, ← hspec.1, List.flatten_singleton], by simp [hspec.2.1],
    fun g hg ↦ (List.mem_append.mp hg).elim (hspec.2.2.1 g)
      (fun h ↦ List.mem_singleton.mp h ▸ List.IsChain.singleton x),
    hspec.2.2.2, List.IsChain.singleton [x], fun g hg y hy ↦ ?_⟩
  rw [Option.mem_def, List.getLast?_eq_some_getLast hms, Option.some.injEq] at hg
  rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hy; subst hg hy
  exact ⟨fun h0 ↦ hspec.2.1 (h0 ▸ List.getLast_mem hms), List.cons_ne_nil x [],
    by rw [getLast_getLast_splitBy' r hl, List.head_cons]; exact hf⟩
private lemma splitBy_append_singleton_of_true' {α : Type*} (r : α → α → Bool) {l : List α}
    (hl : l ≠ []) {x : α} (ht : r (l.getLast hl) x = true) :
    (l ++ [x]).splitBy r =
      (l.splitBy r).dropLast ++
        [(l.splitBy r).getLast (splitBy_ne_nil_of_ne_nil' r hl) ++ [x]] := by
  have hms := splitBy_ne_nil_of_ne_nil' r hl
  have hspec := List.splitBy_eq_iff.mp (rfl : l.splitBy r = l.splitBy r)
  have hgne : (l.splitBy r).getLast hms ≠ [] := fun h0 ↦ hspec.2.1 (h0 ▸ List.getLast_mem hms)
  have hf : ((l.splitBy r).dropLast ++ [(l.splitBy r).getLast hms]).flatten = l := by
    rw [List.dropLast_append_getLast hms]; exact hspec.1.symm
  have hch := hspec.2.2.2; rw [← List.dropLast_append_getLast hms] at hch
  rw [List.splitBy_eq_iff]; refine ⟨?_, ?_, ?_,
    isChain_append_singleton_of_head' (fun u v ↦ r u v = false) hgne hch⟩
  · rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc]
    simpa [List.flatten_append] using congrArg (· ++ [x]) hf.symm
  · intro hg; exact (List.mem_append.mp hg).elim (fun h ↦ hspec.2.1 (List.dropLast_subset _ h))
      fun h ↦ List.append_ne_nil_of_left_ne_nil hgne [x] (List.mem_singleton.mp h).symm
  · intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact hspec.2.2.1 g (List.dropLast_subset _ hg)
    · rw [List.mem_singleton.mp hg, List.isChain_append]
      refine ⟨hspec.2.2.1 _ (List.getLast_mem hms), List.IsChain.singleton x, fun a ha b hb ↦ ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hgne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hb
      subst ha hb; rwa [getLast_getLast_splitBy' r hl]
private lemma splitBy_of_isChain_true {α : Type*} (r : α → α → Bool) :
    ∀ {S : List α} (_ : S ≠ []) (_ : S.IsChain fun a b ↦ r a b = true), S.splitBy r = [S]
  | [], hS, _ => absurd rfl hS
  | [x], _, _ => rfl
  | x :: y :: rest, _, hch => by
    rcases List.isChain_cons_cons.mp hch with ⟨hxy, hrest⟩
    have ih := splitBy_of_isChain_true r (List.cons_ne_nil y rest) hrest
    rw [List.splitBy_eq_iff]; refine ⟨by simp, ?_, ?_, List.IsChain.singleton _⟩
    · intro h0; simp at h0
    · intro g hg; rw [List.mem_singleton.mp hg]; exact List.isChain_cons_cons.mpr ⟨hxy, hrest⟩
private lemma splitBy_append_chain_of_false {α : Type*} (r : α → α → Bool) {l S : List α}
    (hS : S ≠ []) (hSch : S.IsChain fun a b ↦ r a b = true)
    (hsep : ∀ hl : l ≠ [], r (l.getLast hl) (S.head hS) = false) :
    (l ++ S).splitBy r = l.splitBy r ++ [S] := by
  rcases eq_or_ne l [] with rfl | hl
  · simp [splitBy_of_isChain_true r hS hSch]
  · have hms := splitBy_ne_nil_of_ne_nil' r hl
    have hspec := List.splitBy_eq_iff.mp (rfl : l.splitBy r = l.splitBy r)
    rw [List.splitBy_eq_iff, List.isChain_append]
    refine ⟨by rw [List.flatten_append, ← hspec.1, List.flatten_singleton],
      fun h0 ↦ (List.mem_append.mp h0).elim hspec.2.1 fun h ↦ hS (List.mem_singleton.mp h).symm,
      fun g hg ↦ (List.mem_append.mp hg).elim (hspec.2.2.1 g)
        fun h ↦ List.mem_singleton.mp h ▸ hSch,
      hspec.2.2.2, List.IsChain.singleton S, fun g hg s' hs' ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast hms, Option.some.injEq] at hg
    rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hs'; subst hg hs'
    exact ⟨fun h0 ↦ hspec.2.1 (h0 ▸ List.getLast_mem hms), hS,
      by rw [getLast_getLast_splitBy' r hl]; exact hsep hl⟩
private lemma splitBy_append_chain_of_true {α : Type*} (r : α → α → Bool) {l S : List α}
    (hl : l ≠ []) (hS : S ≠ []) (hSch : S.IsChain fun a b ↦ r a b = true)
    (ht : r (l.getLast hl) (S.head hS) = true) :
    (l ++ S).splitBy r =
      (l.splitBy r).dropLast ++ [(l.splitBy r).getLast (splitBy_ne_nil_of_ne_nil' r hl) ++ S] := by
  induction S generalizing l with
  | nil => exact absurd rfl hS
  | cons x rest ih =>
    rcases rest with _ | ⟨y, rest'⟩
    · simpa using splitBy_append_singleton_of_true' r hl ht
    · rcases List.isChain_cons_cons.mp hSch with ⟨hxy, hrest⟩
      have hlx : l ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
      have h1 := splitBy_append_singleton_of_true' r hl (by simpa using ht)
      have hlast : (l ++ [x]).getLast hlx = x :=
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil x [])
      have h2 := ih hlx (List.cons_ne_nil y rest') hrest (by simpa [hlast] using hxy)
      have hms := splitBy_ne_nil_of_ne_nil' r hl
      have hmsx := splitBy_ne_nil_of_ne_nil' r hlx
      have hdl : ((l ++ [x]).splitBy r).dropLast = (l.splitBy r).dropLast := by
        rw [h1, List.dropLast_concat]
      have hgl : ((l ++ [x]).splitBy r).getLast hmsx = (l.splitBy r).getLast hms ++ [x] := by
        have h1' : (l ++ [x]).splitBy r =
            (l.splitBy r).dropLast ++ [(l.splitBy r).getLast hms ++ [x]] := h1
        calc ((l ++ [x]).splitBy r).getLast hmsx
            = ((l.splitBy r).dropLast ++ [(l.splitBy r).getLast hms ++ [x]]).getLast
                (h1' ▸ hmsx) := by congr 1
          _ = (l.splitBy r).getLast hms ++ [x] :=
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
      rw [show l ++ x :: y :: rest' = (l ++ [x]) ++ (y :: rest') by simp, h2, hdl, hgl,
        List.append_assoc, List.singleton_append]

end SplitByChains

/-! ### Freeze-Skip `r`-Tuple Indices and `(b, r)`-Stretched Good Run Sizes -/

section StretchedGoodDefinitions

/-- List-level `r`-group guard: `2 ≤ r ≤ K.length` and the last `r` entries of `K` have the form
`d :: rest` with `d ∈ stretchedOddSet b r` and every entry of `rest` equal to `b`. -/
def CanRGroupTail (b r : ℕ) (K : List ℕ) : Prop :=
  2 ≤ r ∧ r ≤ K.length ∧
    match K.drop (K.length - r) with
    | [] => False
    | d :: rest => (∀ m ∈ rest, m = b) ∧ d ∈ stretchedOddSet b r
theorem canRGroupTail_def (b r : ℕ) (K : List ℕ) :
    CanRGroupTail b r K = (2 ≤ r ∧ r ≤ K.length ∧
      match K.drop (K.length - r) with
      | [] => False
      | d :: rest => (∀ m ∈ rest, m = b) ∧ d ∈ stretchedOddSet b r) := by rfl
/-- The set of `0`-based indices in `K` belonging to a freeze-skip `r`-tuple formed by the
right-to-left `(b, r)`-stretched involution. -/
noncomputable def inFreezeSkipTuple (b r : ℕ) (A B : Set ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | x :: xs =>
    if 2 ≤ r ∧ r ≤ (x :: xs).length then
      match (x :: xs).drop ((x :: xs).length - r) with
      | [] => ∅
      | d :: rest =>
        @ite _ ((∀ m ∈ rest, m = b) ∧ d ∈ stretchedOddSet b r) (Classical.propDecidable _)
          (@ite _ (d + (r - 1) * b ∉ A ∪ B) (Classical.propDecidable _)
            (inFreezeSkipTuple b r A B ((x :: xs).take ((x :: xs).length - r)) ∪
              Finset.Ico ((x :: xs).length - r) (x :: xs).length)
            (inFreezeSkipTuple b r A B ((x :: xs).take ((x :: xs).length - r))))
          (inFreezeSkipTuple b r A B (x :: xs).dropLast)
    else
      inFreezeSkipTuple b r A B (x :: xs).dropLast
termination_by K => K.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_take]; omega
  · simp only [List.length_dropLast, List.length_cons]; omega
  · simp only [List.length_dropLast, List.length_cons]; omega
@[simp, grind =] theorem inFreezeSkipTuple_nil (b r : ℕ) (A B : Set ℕ) :
    inFreezeSkipTuple b r A B [] = ∅ := by simp [inFreezeSkipTuple]
private lemma inFreezeSkipTuple_of_ge {b r : ℕ} {A B : Set ℕ} {K : List ℕ}
    (hlen : 2 ≤ r ∧ r ≤ K.length) :
    inFreezeSkipTuple b r A B K =
      match K.drop (K.length - r) with
      | [] => ∅
      | d :: rest =>
        @ite _ ((∀ m ∈ rest, m = b) ∧ d ∈ stretchedOddSet b r) (Classical.propDecidable _)
          (@ite _ (d + (r - 1) * b ∉ A ∪ B) (Classical.propDecidable _)
            (inFreezeSkipTuple b r A B (K.take (K.length - r)) ∪
              Finset.Ico (K.length - r) K.length)
            (inFreezeSkipTuple b r A B (K.take (K.length - r))))
          (inFreezeSkipTuple b r A B K.dropLast) := by
  rcases K with _ | ⟨x, xs⟩
  · simp at hlen; omega
  · simp only [inFreezeSkipTuple, ite_eq_left hlen]
private lemma inFreezeSkipTuple_of_lt {b r : ℕ} {A B : Set ℕ} {K : List ℕ}
    (hlen : ¬ (2 ≤ r ∧ r ≤ K.length)) :
    inFreezeSkipTuple b r A B K = if K = [] then ∅ else inFreezeSkipTuple b r A B K.dropLast := by
  rcases K with _ | ⟨x, xs⟩
  · simp [inFreezeSkipTuple_nil]
  · simp only [inFreezeSkipTuple, ite_eq_right hlen, reduceCtorEq, ↓reduceIte]
/-- When `K.length < r`, no freeze-skip `r`-tuple can form. -/
theorem inFreezeSkipTuple_of_length_lt (b r : ℕ) (A B : Set ℕ) {K : List ℕ} (h : K.length < r) :
    inFreezeSkipTuple b r A B K = ∅ := by
  induction hlen : K.length using Nat.strong_induction_on generalizing K with
  | _ m ih =>
    rw [inFreezeSkipTuple_of_lt (by omega : ¬ (2 ≤ r ∧ r ≤ K.length))]
    split_ifs with h0
    · rfl
    · have := List.length_pos_iff.mpr h0
      exact ih K.dropLast.length (by rw [List.length_dropLast]; omega)
        (by rw [List.length_dropLast]; omega) rfl
/-- Every index in `inFreezeSkipTuple b r A B K` is strictly less than `K.length`. -/
theorem lt_length_of_mem_inFreezeSkipTuple {b r : ℕ} {A B : Set ℕ} {K : List ℕ} {i : ℕ}
    (hi : i ∈ inFreezeSkipTuple b r A B K) : i < K.length := by
  induction hlen : K.length using Nat.strong_induction_on generalizing K with
  | _ m ih =>
    by_cases hlen_r : 2 ≤ r ∧ r ≤ K.length
    · rw [inFreezeSkipTuple_of_ge hlen_r] at hi
      rcases hd : K.drop (K.length - r) with _ | ⟨d, rest⟩
      · rw [hd] at hi; simp at hi
      · rw [hd] at hi; dsimp only at hi
        by_cases hG : (∀ m ∈ rest, m = b) ∧ d ∈ stretchedOddSet b r
        · rw [ite_eq_left hG] at hi
          by_cases hnmem : d + (r - 1) * b ∉ A ∪ B
          · rw [ite_eq_left hnmem] at hi
            rcases Finset.mem_union.mp hi with hi₀ | hico
            · have hlt := ih (K.take (K.length - r)).length
                (by rw [List.length_take]; omega) hi₀ rfl
              rw [List.length_take] at hlt; omega
            · exact hlen ▸ (Finset.mem_Ico.mp hico).2
          · rw [ite_eq_right hnmem] at hi
            have hlt := ih (K.take (K.length - r)).length
              (by rw [List.length_take]; omega) hi rfl
            rw [List.length_take] at hlt; omega
        · rw [ite_eq_right hG] at hi
          have hne : K ≠ [] := fun h0 ↦ by subst h0; simp at hlen_r; omega
          have := List.length_pos_iff.mpr hne
          have hlt := ih K.dropLast.length (by rw [List.length_dropLast]; omega) hi rfl
          rw [List.length_dropLast] at hlt; omega
    · rw [inFreezeSkipTuple_of_lt hlen_r] at hi
      split_ifs at hi with h0
      · simp at hi
      · have := List.length_pos_iff.mpr h0
        have hlt := ih K.dropLast.length (by rw [List.length_dropLast]; omega) hi rfl
        rw [List.length_dropLast] at hlt; omega
/-- Appending a frozen `r`-tuple `(d, b, ..., b)` (`d ∈ stretchedOddSet b r`,
`d + (r - 1) * b ∉ A ∪ B`) adds `Finset.Ico K₀.length (K₀.length + r)` to `inFreezeSkipTuple`. -/
theorem inFreezeSkipTuple_append_freeze {b r : ℕ} (hr : 2 ≤ r) (A B : Set ℕ) (K₀ : List ℕ)
    {d : ℕ} (hd : d ∈ stretchedOddSet b r) (hnmem : d + (r - 1) * b ∉ A ∪ B) :
    inFreezeSkipTuple b r A B (K₀ ++ d :: List.replicate (r - 1) b) =
      inFreezeSkipTuple b r A B K₀ ∪ Finset.Ico K₀.length (K₀.length + r) := by
  set K := K₀ ++ d :: List.replicate (r - 1) b
  have hKlen : K.length = K₀.length + r := by
    simp [K, List.length_replicate]; omega
  have hsub : K.length - r = K₀.length := by omega
  have htake : K.take (K.length - r) = K₀ := by rw [hsub]; exact List.take_left
  have hdrop : K.drop (K.length - r) = d :: List.replicate (r - 1) b := by
    rw [hsub]; exact List.drop_left
  rw [inFreezeSkipTuple_of_ge (by omega : 2 ≤ r ∧ r ≤ K.length), hdrop, htake, hsub, hKlen]
  dsimp only
  rw [ite_eq_left ⟨fun m hm ↦ List.eq_of_mem_replicate hm, hd⟩, ite_eq_left hnmem]
/-- Appending a mergeable `r`-tuple `(d, b, ..., b)` (`d ∈ stretchedOddSet b r`,
`d + (r - 1) * b ∈ A ∪ B`) discards the suffix without freezing it. -/
theorem inFreezeSkipTuple_append_merge {b r : ℕ} (hr : 2 ≤ r) (A B : Set ℕ) (K₀ : List ℕ)
    {d : ℕ} (hd : d ∈ stretchedOddSet b r) (hmem : d + (r - 1) * b ∈ A ∪ B) :
    inFreezeSkipTuple b r A B (K₀ ++ d :: List.replicate (r - 1) b) =
      inFreezeSkipTuple b r A B K₀ := by
  set K := K₀ ++ d :: List.replicate (r - 1) b
  have hKlen : K.length = K₀.length + r := by
    simp [K, List.length_replicate]; omega
  have hsub : K.length - r = K₀.length := by omega
  have htake : K.take (K.length - r) = K₀ := by rw [hsub]; exact List.take_left
  have hdrop : K.drop (K.length - r) = d :: List.replicate (r - 1) b := by
    rw [hsub]; exact List.drop_left
  rw [inFreezeSkipTuple_of_ge (by omega : 2 ≤ r ∧ r ≤ K.length), hdrop, htake]
  dsimp only
  rw [ite_eq_left ⟨fun m hm ↦ List.eq_of_mem_replicate hm, hd⟩, ite_eq_right (not_not.mpr hmem)]
/-- Appending a single entry `x` that does not form a `CanRGroupTail` leaves `inFreezeSkipTuple`
unchanged. -/
theorem inFreezeSkipTuple_append_of_not_canRGroupTail {b r : ℕ} (A B : Set ℕ) (K₁ : List ℕ)
    (x : ℕ) (hnG : ¬ CanRGroupTail b r (K₁ ++ [x])) :
    inFreezeSkipTuple b r A B (K₁ ++ [x]) = inFreezeSkipTuple b r A B K₁ := by
  by_cases hlen : 2 ≤ r ∧ r ≤ (K₁ ++ [x]).length
  · rw [inFreezeSkipTuple_of_ge hlen]
    rcases hd : (K₁ ++ [x]).drop ((K₁ ++ [x]).length - r) with _ | ⟨d, rest⟩
    · have hne : (K₁ ++ [x]).drop ((K₁ ++ [x]).length - r) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
      exact absurd hd hne
    · have hnot : ¬ ((∀ m ∈ rest, m = b) ∧ d ∈ stretchedOddSet b r) := fun h ↦
        hnG ⟨hlen.1, hlen.2, by rw [hd]; exact h⟩
      dsimp only; rw [ite_eq_right hnot, List.dropLast_concat]
  · rw [inFreezeSkipTuple_of_lt hlen,
      ite_eq_right (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])),
      List.dropLast_concat]
/-- Structural `(b, r)`-stretched goodness on the block-size list `K` of a single increasing
run. -/
def IsGoodStretchedRunSizes (b r : ℕ) (A B : Set ℕ) (K : List ℕ) : Prop :=
  (∀ k ∈ K, k = b ∨ IsStretchedTop b r A B k ∨ IsStretchedBottom b r A B k) ∧
    (∀ (i : ℕ) (hi : i < K.length), IsStretchedTop b r A B K[i] →
      ¬ IsStretchedBottom b r A B K[i] → i ∈ inFreezeSkipTuple b r A B K) ∧
    (∀ (i : ℕ) (hi : i + (r - 1) < K.length), IsStretchedBottom b r A B K[i] →
      ¬ IsStretchedTop b r A B K[i] →
      (∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → ∃ hj : i + j < K.length, K[i + j] = b) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ r - 1 ∧ i + j ∈ inFreezeSkipTuple b r A B K)
theorem isGoodStretchedRunSizes_def (b r : ℕ) (A B : Set ℕ) (K : List ℕ) :
    IsGoodStretchedRunSizes b r A B K =
      ((∀ k ∈ K, k = b ∨ IsStretchedTop b r A B k ∨ IsStretchedBottom b r A B k) ∧
        (∀ (i : ℕ) (hi : i < K.length), IsStretchedTop b r A B K[i] →
          ¬ IsStretchedBottom b r A B K[i] → i ∈ inFreezeSkipTuple b r A B K) ∧
        (∀ (i : ℕ) (hi : i + (r - 1) < K.length), IsStretchedBottom b r A B K[i] →
          ¬ IsStretchedTop b r A B K[i] →
          (∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → ∃ hj : i + j < K.length, K[i + j] = b) →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ r - 1 ∧ i + j ∈ inFreezeSkipTuple b r A B K)) := by rfl
theorem isGoodStretchedRunSizes_iff {b r : ℕ} {A B : Set ℕ} {K : List ℕ} :
    IsGoodStretchedRunSizes b r A B K ↔
      (∀ k ∈ K, k = b ∨ IsStretchedTop b r A B k ∨ IsStretchedBottom b r A B k) ∧
        (∀ (i : ℕ) (hi : i < K.length), IsStretchedTop b r A B K[i] →
          ¬ IsStretchedBottom b r A B K[i] → i ∈ inFreezeSkipTuple b r A B K) ∧
        (∀ (i : ℕ) (hi : i + (r - 1) < K.length), IsStretchedBottom b r A B K[i] →
          ¬ IsStretchedTop b r A B K[i] →
          (∀ j : ℕ, 1 ≤ j → j ≤ r - 1 → ∃ hj : i + j < K.length, K[i + j] = b) →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ r - 1 ∧ i + j ∈ inFreezeSkipTuple b r A B K) := by rfl
@[simp] theorem isGoodStretchedRunSizes_nil (b r : ℕ) (A B : Set ℕ) :
    IsGoodStretchedRunSizes b r A B [] := by
  simp [isGoodStretchedRunSizes_iff]

/-- An ordered set partition `P` is `(b, r)`-*stretched good* for `(A, B)` when every maximal
increasing-run segment of `P` satisfies `IsGoodStretchedRunSizes b r A B`. -/
def IsStretchedGood (b r : ℕ) (A B : Set ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) : Prop :=
  ∀ seg ∈ partitionRunBlocks P, IsGoodStretchedRunSizes b r A B (seg.map Finset.card)
theorem isStretchedGood_def (b r : ℕ) (A B : Set ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) :
    IsStretchedGood b r A B P =
      ∀ seg ∈ partitionRunBlocks P, IsGoodStretchedRunSizes b r A B (seg.map Finset.card) := by rfl
theorem isStretchedGood_iff {b r : ℕ} {A B : Set ℕ} {s : Finset ℕ} {P : OrderedSetPartition s} :
    IsStretchedGood b r A B P ↔
      ∀ seg ∈ partitionRunBlocks P, IsGoodStretchedRunSizes b r A B (seg.map Finset.card) := by rfl
@[simp] theorem isStretchedGood_of_blocks_eq_nil (b r : ℕ) (A B : Set ℕ)
    {s : Finset ℕ} {P : OrderedSetPartition s} (h : P.blocks = []) :
    IsStretchedGood b r A B P := by simp [isStretchedGood_iff, h]
/-- `(A, B, r)`-goodness on ordered set partitions (`b = 1` specialization of `IsStretchedGood`). -/
def IsABrGood (A B : Set ℕ) (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) : Prop :=
  IsStretchedGood 1 r A B P
theorem isABrGood_def (A B : Set ℕ) (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) :
    IsABrGood A B r P = IsStretchedGood 1 r A B P := by rfl
/-- The finite set of `(b, r)`-stretched good ordered set partitions of `s`. -/
noncomputable def stretchedGoodPartitions (s : Finset ℕ) (b r : ℕ) (A B : Set ℕ) :
    Finset (OrderedSetPartition s) := by
  classical exact Finset.univ.filter (IsStretchedGood b r A B)
theorem stretchedGoodPartitions_def (s : Finset ℕ) (b r : ℕ) (A B : Set ℕ) :
    stretchedGoodPartitions s b r A B =
      by classical exact Finset.univ.filter (IsStretchedGood b r A B) := by rfl
@[simp, grind =] theorem mem_stretchedGoodPartitions_iff {s : Finset ℕ} {b r : ℕ} {A B : Set ℕ}
    {P : OrderedSetPartition s} :
    P ∈ stretchedGoodPartitions s b r A B ↔ IsStretchedGood b r A B P := by
  rw [stretchedGoodPartitions_def]; classical simp
/-- The finite set of `(A, B, r)`-good ordered set partitions of `s` (`b = 1` specialization). -/
noncomputable def abrGoodPartitions (s : Finset ℕ) (A B : Set ℕ) (r : ℕ) :
    Finset (OrderedSetPartition s) := stretchedGoodPartitions s 1 r A B
theorem abrGoodPartitions_def (s : Finset ℕ) (A B : Set ℕ) (r : ℕ) :
    abrGoodPartitions s A B r = stretchedGoodPartitions s 1 r A B := by rfl
@[simp, grind =] theorem mem_abrGoodPartitions_iff {s : Finset ℕ} {A B : Set ℕ} {r : ℕ}
    {P : OrderedSetPartition s} : P ∈ abrGoodPartitions s A B r ↔ IsABrGood A B r P :=
  mem_stretchedGoodPartitions_iff

end StretchedGoodDefinitions

/-! ### Run-Size Step Lemmas under Stretched Odd-Endedness -/

section RunSizeSteps

private lemma allowed_size_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {k : ℕ} :
    (k = b ∨ IsStretchedTop b r A B k ∨ IsStretchedBottom b r A B k) ↔
      (k ∈ A ∪ B ∧ k ∈ stretchedOddSet b r ∧
        (k = b ∨ k + (r - 1) * b ∉ A ∪ B ∨ k - b ∉ A ∪ B)) := by
  have hdisj := disjoint_stretchedOddSet_stretchedEvenSet hb hr
  refine ⟨fun h ↦ ?_, fun ⟨hkAB, hkO, hcases⟩ ↦ ?_⟩
  · rcases h with hk | ht | hb'
    · rw [hk]; exact ⟨Or.inl hbA, left_mem_stretchedOddSet b r, Or.inl rfl⟩
    · have hkA := isStretchedTop_mem_left hb hr hB hOE ht
      have hkO := hA hkA
      rcases (isStretchedTop_iff_union.mp ht).2 with ⟨_, htop⟩ | ⟨hkE, _⟩
      · exact ⟨Or.inl hkA, hkO, Or.inr (Or.inl htop)⟩
      · exact absurd hkO (Set.disjoint_left.mp hdisj · hkE)
    · have hkA := isStretchedBottom_mem_left hb hr hB hOE hb'
      have hkO := hA hkA
      rcases (isStretchedBottom_iff_union.mp hb').2 with ⟨_, hbot⟩ | ⟨hkE, _⟩
      · exact ⟨Or.inl hkA, hkO, hbot.elim Or.inl (Or.inr ∘ Or.inr)⟩
      · exact absurd hkO (Set.disjoint_left.mp hdisj · hkE)
  · rcases hcases with rfl | htop | hbot
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hkAB, Or.inl ⟨hkO, htop⟩⟩)
    · exact Or.inr (Or.inr ⟨hkAB, Or.inl ⟨hkO, Or.inr hbot⟩⟩)
private lemma not_allowed_of_mem_stretchedEvenSet {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {k : ℕ} (hkE : k ∈ stretchedEvenSet b r) :
    ¬ (k = b ∨ IsStretchedTop b r A B k ∨ IsStretchedBottom b r A B k) := by
  rw [allowed_size_iff hb hr hA hB hOE hbA]
  exact fun ⟨_, hkO, _⟩ ↦ Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr)
    hkO hkE
/-- Appending a frozen `r`-tuple `d :: List.replicate (r - 1) b` (`d ∈ stretchedOddSet b r`,
`d + (r - 1) * b ∉ A ∪ B`) preserves `IsGoodStretchedRunSizes b r A B` iff the prefix is good and
`d ∈ A ∪ B`. -/
theorem isGoodStretchedRunSizes_append_freeze_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) (K₀ : List ℕ) {d : ℕ}
    (hd : d ∈ stretchedOddSet b r) (hnmem : d + (r - 1) * b ∉ A ∪ B) :
    IsGoodStretchedRunSizes b r A B (K₀ ++ d :: List.replicate (r - 1) b) ↔
      IsGoodStretchedRunSizes b r A B K₀ ∧ d ∈ A ∪ B := by
  set S := d :: List.replicate (r - 1) b
  have hSlen : S.length = r := by simp [S, List.length_replicate]; omega
  have hfr := inFreezeSkipTuple_append_freeze hr A B K₀ hd hnmem
  have hd_iff : (d = b ∨ IsStretchedTop b r A B d ∨ IsStretchedBottom b r A B d) ↔ d ∈ A ∪ B := by
    rw [allowed_size_iff hb hr hA hB hOE hbA]
    exact ⟨And.left, fun h ↦ ⟨h, hd, Or.inr (Or.inl hnmem)⟩⟩
  rw [isGoodStretchedRunSizes_iff, isGoodStretchedRunSizes_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨h1K, h2K, h3K⟩
    refine ⟨⟨fun k hk ↦ h1K k (by simp [hk]), fun i hi ht hnb ↦ ?_,
      fun i hi hb' hnt hrep ↦ ?_⟩, hd_iff.mp (h1K d (by simp [S]))⟩
    · have hmem := h2K i (by simp; omega) (by simpa [List.getElem_append_left hi] using ht)
        (by simpa [List.getElem_append_left hi] using hnb)
      rw [hfr, Finset.mem_union, Finset.mem_Ico] at hmem
      exact hmem.resolve_right (by omega)
    · have hi₀ : i < K₀.length := by omega
      have hmem := h3K i (by simp; omega) (by simpa [List.getElem_append_left hi₀] using hb')
        (by simpa [List.getElem_append_left hi₀] using hnt) fun j hj1 hjr ↦ ?_
      · rcases hmem with ⟨j, hj1, hjr, hmem⟩
        rw [hfr, Finset.mem_union, Finset.mem_Ico] at hmem
        exact ⟨j, hj1, hjr, hmem.resolve_right (by omega)⟩
      · obtain ⟨hj, hEq⟩ := hrep j hj1 hjr
        exact ⟨by simp; omega, by simpa [List.getElem_append_left hj] using hEq⟩
  · rintro ⟨⟨h1K₀, h2K₀, h3K₀⟩, hdAB⟩; refine ⟨?_, ?_, ?_⟩
    · intro k hk; rcases List.mem_append.mp hk with hk | hk
      · exact h1K₀ k hk
      · rcases List.mem_cons.mp hk with rfl | hk'
        · exact hd_iff.mpr hdAB
        · exact Or.inl (List.eq_of_mem_replicate hk')
    · intro i hi ht hnb; rw [hfr, Finset.mem_union, Finset.mem_Ico]
      by_cases hlt : i < K₀.length
      · exact Or.inl (h2K₀ i hlt (by simpa [List.getElem_append_left hlt] using ht)
          (by simpa [List.getElem_append_left hlt] using hnb))
      · rw [List.length_append, hSlen] at hi; exact Or.inr ⟨by omega, hi⟩
    · intro i hi hb' hnt hrep
      by_cases hlt : i + (r - 1) < K₀.length
      · obtain ⟨j, hj1, hjr, hmem⟩ := h3K₀ i hlt
          (by simpa [List.getElem_append_left (by omega : i < K₀.length)] using hb')
          (by simpa [List.getElem_append_left (by omega : i < K₀.length)] using hnt)
          fun j hj1 hjr ↦ by
            obtain ⟨_, hEq⟩ := hrep j hj1 hjr
            exact ⟨by omega,
              by simpa [List.getElem_append_left (by omega : i + j < K₀.length)] using hEq⟩
        exact ⟨j, hj1, hjr, by rw [hfr]; exact Finset.mem_union_left _ hmem⟩
      · rw [List.length_append, hSlen] at hi
        by_cases hle : K₀.length ≤ i
        · have hj1 : 1 ≤ r - 1 := by omega
          exact ⟨r - 1, hj1, le_rfl,
            by rw [hfr, Finset.mem_union, Finset.mem_Ico]; exact Or.inr ⟨by omega, by omega⟩⟩
        · have hge : K₀.length ≤ i + (r - 1) := by omega
          refine ⟨K₀.length - i, by omega, by omega, ?_⟩
          rw [hfr, Finset.mem_union, Finset.mem_Ico]; exact Or.inr ⟨by omega, by omega⟩
/-- A run size list ending in a mergeable `r`-tuple `d :: List.replicate (r - 1) b`
(`d ∈ stretchedOddSet b r`, `d + (r - 1) * b ∈ A ∪ B`) is never good. -/
theorem not_isGoodStretchedRunSizes_append_merge {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) (K₀ : List ℕ) {d : ℕ}
    (hd : d ∈ stretchedOddSet b r) (hmem : d + (r - 1) * b ∈ A ∪ B) :
    ¬ IsGoodStretchedRunSizes b r A B (K₀ ++ d :: List.replicate (r - 1) b) := by
  set S := d :: List.replicate (r - 1) b
  have hSlen : S.length = r := by simp [S, List.length_replicate]; omega
  rw [isGoodStretchedRunSizes_iff]; rintro ⟨h1K, _, h3K⟩
  have hntop : ¬ IsStretchedTop b r A B d := by
    intro ht; rcases (isStretchedTop_iff_union.mp ht).2 with ⟨_, htop⟩ | ⟨hdE, _⟩
    · exact htop hmem
    · exact Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hd hdE
  have hbot : IsStretchedBottom b r A B d := by
    rcases h1K d (by simp [S]) with rfl | ht | hb'
    · exact isStretchedBottom_self hbA
    · exact absurd ht hntop
    · exact hb'
  have hi : K₀.length + (r - 1) < (K₀ ++ S).length := by rw [List.length_append, hSlen]; omega
  have hget₀ : (K₀ ++ S)[K₀.length]'(by simp [S]) = d := by simp [S]
  obtain ⟨j, hj1, hjr, hfr⟩ := h3K K₀.length hi (by rw [hget₀]; exact hbot)
    (by rw [hget₀]; exact hntop) fun j hj1 hjr ↦ by
      refine ⟨by rw [List.length_append, hSlen]; omega, ?_⟩
      rw [List.getElem_append_right (Nat.le_add_right K₀.length j)]
      have hjpos : j - 1 < r - 1 := by omega
      have hidx : K₀.length + j - K₀.length = (j - 1) + 1 := by omega
      simp only [S, hidx, List.getElem_cons_succ, List.getElem_replicate]
  rw [inFreezeSkipTuple_append_merge hr A B K₀ hd hmem] at hfr
  have hlt := lt_length_of_mem_inFreezeSkipTuple hfr; omega
/-- A run size list ending in a splittable `c ≠ b` (`c ∈ stretchedOddSet b r`, `c - b ∈ A ∪ B`) is
never good. -/
theorem not_isGoodStretchedRunSizes_append_split {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) (K₁ : List ℕ) {c : ℕ}
    (hc : c ≠ b) (hcO : c ∈ stretchedOddSet b r) (hmem : c - b ∈ A ∪ B) :
    ¬ IsGoodStretchedRunSizes b r A B (K₁ ++ [c]) := by
  rw [isGoodStretchedRunSizes_iff]; rintro ⟨h1K, h2K, _⟩
  have hnbot : ¬ IsStretchedBottom b r A B c := by
    intro hb'; rcases (isStretchedBottom_iff_union.mp hb').2 with ⟨_, hbot⟩ | ⟨hcE, _⟩
    · exact hbot.elim hc (· hmem)
    · exact Set.disjoint_left.mp (disjoint_stretchedOddSet_stretchedEvenSet hb hr) hcO hcE
  have htop : IsStretchedTop b r A B c := by
    rcases h1K c (by simp) with rfl | ht | hb'
    · exact absurd rfl hc
    · exact ht
    · exact absurd hb' hnbot
  have hnG : ¬ CanRGroupTail b r (K₁ ++ [c]) := by
    rintro ⟨hr2, hlen, hmatch⟩
    rcases hd : (K₁ ++ [c]).drop ((K₁ ++ [c]).length - r) with _ | ⟨d, rest⟩
    · rw [hd] at hmatch; exact hmatch
    · rw [hd] at hmatch
      have hne_r : rest ≠ [] := by
        have hdl : (d :: rest).length = r := by rw [← hd, List.length_drop]; omega
        exact List.ne_nil_of_length_pos (by simp at hdl; omega)
      have hlast : (d :: rest).getLast (List.cons_ne_nil d rest) = c := by
        have h1 : ((K₁ ++ [c]).drop ((K₁ ++ [c]).length - r)).getLast
            (by rw [hd]; exact List.cons_ne_nil d rest) = c := by
          rw [List.getLast_drop]; simp
        simp only [hd] at h1; exact h1
      rw [List.getLast_cons hne_r] at hlast
      exact hc (hlast ▸ hmatch.1 _ (List.getLast_mem hne_r))
  have hi : K₁.length < (K₁ ++ [c]).length := by simp
  have hget : (K₁ ++ [c])[K₁.length]'hi = c := by simp
  have hfr := h2K K₁.length hi (by rw [hget]; exact htop) (by rw [hget]; exact hnbot)
  rw [inFreezeSkipTuple_append_of_not_canRGroupTail A B K₁ c hnG] at hfr
  exact (lt_irrefl K₁.length) (lt_length_of_mem_inFreezeSkipTuple hfr)
/-- Appending a single skipped block size `x` (`¬ CanRGroupTail b r (K₁ ++ [x])`, and either `x = b`
or `x ∈ stretchedOddSet b r ∧ x - b ∉ A ∪ B`) preserves `IsGoodStretchedRunSizes b r A B` iff the
prefix is good and `x ∈ A ∪ B`. -/
theorem isGoodStretchedRunSizes_append_skip_iff {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) (K₁ : List ℕ) {x : ℕ}
    (hnG : ¬ CanRGroupTail b r (K₁ ++ [x]))
    (hx : x = b ∨ (x ≠ b ∧ x ∈ stretchedOddSet b r ∧ x - b ∉ A ∪ B)) :
    IsGoodStretchedRunSizes b r A B (K₁ ++ [x]) ↔
      IsGoodStretchedRunSizes b r A B K₁ ∧ x ∈ A ∪ B := by
  have hfr := inFreezeSkipTuple_append_of_not_canRGroupTail A B K₁ x hnG
  have hx_iff : (x = b ∨ IsStretchedTop b r A B x ∨ IsStretchedBottom b r A B x) ↔ x ∈ A ∪ B := by
    rw [allowed_size_iff hb hr hA hB hOE hbA]; refine ⟨And.left, fun hxAB ↦ ?_⟩
    rcases hx with hx_eq | ⟨_, hxO, hxsub⟩
    · rw [hx_eq] at hxAB ⊢; exact ⟨hxAB, left_mem_stretchedOddSet b r, Or.inl rfl⟩
    · exact ⟨hxAB, hxO, Or.inr (Or.inr hxsub)⟩
  rw [isGoodStretchedRunSizes_iff, isGoodStretchedRunSizes_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨h1K, h2K, h3K⟩
    refine ⟨⟨fun k hk ↦ h1K k (by simp [hk]), fun i hi ht hnb ↦ ?_, fun i hi hb' hnt hrep ↦ ?_⟩,
      hx_iff.mp (h1K x (by simp))⟩
    · exact hfr ▸ h2K i (by simp; omega) (by simpa [List.getElem_append_left hi] using ht)
        (by simpa [List.getElem_append_left hi] using hnb)
    · have hi₀ : i < K₁.length := by omega
      obtain ⟨j, hj1, hjr, hmem⟩ := h3K i (by simp; omega)
        (by simpa [List.getElem_append_left hi₀] using hb')
        (by simpa [List.getElem_append_left hi₀] using hnt) fun j hj1 hjr ↦ by
          obtain ⟨hj, hEq⟩ := hrep j hj1 hjr
          exact ⟨by simp; omega, by simpa [List.getElem_append_left hj] using hEq⟩
      exact ⟨j, hj1, hjr, hfr ▸ hmem⟩
  · rintro ⟨⟨h1K₁, h2K₁, h3K₁⟩, hxAB⟩
    have hxbot : IsStretchedBottom b r A B x := by
      rcases hx with rfl | ⟨_, hxO, hxsub⟩
      · exact isStretchedBottom_self hbA
      · exact ⟨hxAB, Or.inl ⟨hxO, Or.inr hxsub⟩⟩
    refine ⟨fun k hk ↦ (List.mem_append.mp hk).elim (h1K₁ k)
      (fun h ↦ List.mem_singleton.mp h ▸ hx_iff.mpr hxAB), ?_, ?_⟩
    · intro i hi ht hnb; rw [hfr]
      by_cases hlt : i < K₁.length
      · exact h2K₁ i hlt (by simpa [List.getElem_append_left hlt] using ht)
          (by simpa [List.getElem_append_left hlt] using hnb)
      · have hEq : i = K₁.length := by simp at hi; omega
        subst hEq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] at hnb; exact absurd hxbot hnb
    · intro i hi hb' hnt hrep; rw [hfr]
      by_cases hlt : i + (r - 1) < K₁.length
      · obtain ⟨j, hj1, hjr, hmem⟩ := h3K₁ i hlt
          (by simpa [List.getElem_append_left (by omega : i < K₁.length)] using hb')
          (by simpa [List.getElem_append_left (by omega : i < K₁.length)] using hnt)
          fun j hj1 hjr ↦ by
            obtain ⟨_, hEq⟩ := hrep j hj1 hjr
            exact ⟨by omega,
              by simpa [List.getElem_append_left (by omega : i + j < K₁.length)] using hEq⟩
        exact ⟨j, hj1, hjr, hmem⟩
      · have hEq : i + (r - 1) = K₁.length := by simp at hi; omega
        exfalso; apply hnG
        have hi₀ : i < K₁.length := by omega
        have hKi_O : (K₁[i]'hi₀) ∈ stretchedOddSet b r := by
          have hb'' : IsStretchedBottom b r A B (K₁[i]'hi₀) := by
            simpa [List.getElem_append_left hi₀] using hb'
          exact hA (isStretchedBottom_mem_left hb hr hB hOE hb'')
        have hK₁_eq : K₁ = K₁.take i ++ (K₁[i]'hi₀) :: List.replicate (r - 2) b := by
          refine List.ext_getElem (by simp [List.length_take, List.length_replicate]; omega)
            fun idx h1 h2 ↦ ?_
          by_cases hlti : idx < i
          · rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
            have hti : (K₁.take i).length = i := by simp [List.length_take]; omega
            rcases eq_or_ne idx i with rfl | hne_i
            · simp [hti]
            · have hj_pos : 1 ≤ idx - i := by omega
              have hj_le : idx - i ≤ r - 1 := by omega
              obtain ⟨hj_lt, hEq_b⟩ := hrep (idx - i) hj_pos hj_le
              have hidx_eq : i + (idx - i) = idx := by omega
              simp only [hidx_eq, List.getElem_append_left h1] at hEq_b
              simp only [hti]
              set m := idx - i - 1
              have hsub_i : idx - i = m + 1 := by omega
              simp only [hsub_i, List.getElem_cons_succ, List.getElem_replicate, hEq_b]
        have hx_b : x = b := by
          obtain ⟨hj_lt, hEq_b⟩ := hrep (r - 1) (by omega) le_rfl
          simpa [hEq] using hEq_b
        have hcat : K₁ ++ [x] = K₁.take i ++ ((K₁[i]'hi₀) :: List.replicate (r - 1) b) := by
          conv_lhs => rw [hK₁_eq, hx_b]
          rw [List.append_assoc]; congr 2
          rw [show r - 1 = (r - 2) + 1 by omega, List.replicate_succ', List.cons_append]
        have hlen_r : ((K₁[i]'hi₀) :: List.replicate (r - 1) b).length = r := by
          simp [List.length_replicate]; omega
        have hdrop_eq : (K₁ ++ [x]).drop ((K₁ ++ [x]).length - r) =
            (K₁[i]'hi₀) :: List.replicate (r - 1) b := by
          have hsub_len : (K₁ ++ [x]).length - r = (K₁.take i).length := by
            rw [hcat, List.length_append, hlen_r, Nat.add_sub_cancel]
          rw [hsub_len, hcat, List.drop_left]
        refine ⟨hr, by rw [hcat, List.length_append, hlen_r]; omega, ?_⟩
        rw [hdrop_eq]; exact ⟨fun m hm ↦ List.eq_of_mem_replicate hm, hKi_O⟩

end RunSizeSteps

/-! ### Fixed-Point Characterization, Lemma 4.3, Corollary 4.5, and Theorem 1.5 -/

section FixedPointAndMainTheorem

private lemma isStretchedGood_append_disjoint {b r : ℕ} {A B : Set ℕ}
    {s₁ s₂ : Finset ℕ} {P : OrderedSetPartition s₁} {Q : OrderedSetPartition s₂}
    {S : List (Finset ℕ)} (hS : S ≠ []) (hSch : S.IsChain BlockLt)
    (hblocks : P.blocks = Q.blocks ++ S)
    (hsep : ∀ hQ : Q.blocks ≠ [], ¬ BlockLt (Q.blocks.getLast hQ) (S.head hS)) :
    IsStretchedGood b r A B P ↔
      IsStretchedGood b r A B Q ∧ IsGoodStretchedRunSizes b r A B (S.map Finset.card) := by
  have hpart : partitionRunBlocks P = partitionRunBlocks Q ++ [S] := by
    rw [partitionRunBlocks_def, partitionRunBlocks_def, hblocks]
    exact splitBy_append_chain_of_false _ hS
      ((List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr hSch)
      fun hQ ↦ decide_eq_false (hsep hQ)
  rw [isStretchedGood_iff, isStretchedGood_iff, hpart]
  simp only [List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ ⟨fun g hg ↦ h g (Or.inl hg), h S (Or.inr rfl)⟩,
    fun ⟨hQ, hS'⟩ g hg ↦ hg.elim (hQ g) (· ▸ hS')⟩
private lemma isStretchedGood_append_connected {b r : ℕ} {A B : Set ℕ}
    {s₁ s₂ : Finset ℕ} {P : OrderedSetPartition s₁} {Q : OrderedSetPartition s₂}
    {S : List (Finset ℕ)} (hQ : Q.blocks ≠ []) (hS : S ≠ []) (hSch : S.IsChain BlockLt)
    (hblocks : P.blocks = Q.blocks ++ S)
    (hconn : BlockLt (Q.blocks.getLast hQ) (S.head hS)) :
    IsStretchedGood b r A B P ↔
      (∀ seg ∈ (Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).dropLast,
        IsGoodStretchedRunSizes b r A B (seg.map Finset.card)) ∧
      IsGoodStretchedRunSizes b r A B
        (((Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).getLast
          (splitBy_ne_nil_of_ne_nil' _ hQ) ++ S).map Finset.card) := by
  have hpart : partitionRunBlocks P =
      (Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).dropLast ++
        [(Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).getLast
          (splitBy_ne_nil_of_ne_nil' _ hQ) ++ S] := by
    rw [partitionRunBlocks_def, hblocks]
    exact splitBy_append_chain_of_true _ hQ hS
      ((List.IsChain.iff fun _ _ ↦ decide_eq_true_iff).mpr hSch) (decide_eq_true hconn)
  rw [isStretchedGood_iff, hpart]
  simp only [List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ ⟨fun g hg ↦ h g (Or.inl hg), h _ (Or.inr rfl)⟩,
    fun ⟨hinit, hlast⟩ g hg ↦ hg.elim (hinit g) (· ▸ hlast)⟩
private lemma isStretchedGood_iff_dropLast_and_last {b r : ℕ} {A B : Set ℕ}
    {s : Finset ℕ} (Q : OrderedSetPartition s) (hQ : Q.blocks ≠ []) :
    IsStretchedGood b r A B Q ↔
      (∀ seg ∈ (Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).dropLast,
        IsGoodStretchedRunSizes b r A B (seg.map Finset.card)) ∧
      IsGoodStretchedRunSizes b r A B
        (((Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).getLast
          (splitBy_ne_nil_of_ne_nil' _ hQ)).map Finset.card) := by
  have hms := splitBy_ne_nil_of_ne_nil' (fun C D ↦ decide (BlockLt C D)) hQ
  rw [isStretchedGood_iff, partitionRunBlocks_def]
  conv_lhs => rw [← List.dropLast_append_getLast hms]
  simp only [List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ ⟨fun g hg ↦ h g (Or.inl hg), h _ (Or.inr rfl)⟩,
    fun ⟨hinit, hlast⟩ g hg ↦ hg.elim (hinit g) (· ▸ hlast)⟩
private lemma not_isStretchedGood_of_mem_stretchedEvenSet {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {s : Finset ℕ}
    {P : OrderedSetPartition s} {C : Finset ℕ} (hC : C ∈ P.blocks)
    (hCE : C.card ∈ stretchedEvenSet b r) : ¬ IsStretchedGood b r A B P := by
  intro hP
  rw [← flatten_partitionRunBlocks P, List.mem_flatten] at hC
  rcases hC with ⟨seg, hseg, hCseg⟩
  exact not_allowed_of_mem_stretchedEvenSet hb hr hA hB hOE hbA hCE
    ((isGoodStretchedRunSizes_iff.mp (hP seg hseg)).1 C.card (List.mem_map_of_mem hCseg))
private lemma not_isStretchedGood_of_blocks_append_chain {b r : ℕ} {A B : Set ℕ}
    {s₁ s₂ : Finset ℕ} {P : OrderedSetPartition s₁} {Q : OrderedSetPartition s₂}
    {S : List (Finset ℕ)} (hS : S ≠ []) (hSch : S.IsChain BlockLt)
    (hblocks : P.blocks = Q.blocks ++ S)
    (hbad : ∀ K₀ : List ℕ, ¬ IsGoodStretchedRunSizes b r A B (K₀ ++ S.map Finset.card)) :
    ¬ IsStretchedGood b r A B P := by
  by_cases hconn : ∃ hQ : Q.blocks ≠ [], BlockLt (Q.blocks.getLast hQ) (S.head hS)
  · rcases hconn with ⟨hQ, hLt⟩
    rw [isStretchedGood_append_connected hQ hS hSch hblocks hLt]
    rintro ⟨_, hlast⟩; rw [List.map_append] at hlast; exact hbad _ hlast
  · rw [not_exists] at hconn
    rw [isStretchedGood_append_disjoint hS hSch hblocks hconn]
    rintro ⟨_, hS'⟩; simpa using hbad [] hS'
private lemma isStretchedGood_of_blocks_append_chain {b r : ℕ} {A B : Set ℕ}
    {s₁ s₂ : Finset ℕ} {P : OrderedSetPartition s₁} {Q : OrderedSetPartition s₂}
    {S : List (Finset ℕ)} (hS : S ≠ []) (hSch : S.IsChain BlockLt)
    (hblocks : P.blocks = Q.blocks ++ S)
    (hstep : ∀ seg₀ : List (Finset ℕ), (seg₀ ++ S).IsChain BlockLt →
      (∃ pref, P.blocks = pref ++ (seg₀ ++ S)) →
      (IsGoodStretchedRunSizes b r A B ((seg₀ ++ S).map Finset.card) ↔
        IsGoodStretchedRunSizes b r A B (seg₀.map Finset.card) ∧ (S.head hS).card ∈ A ∪ B)) :
    IsStretchedGood b r A B P ↔ IsStretchedGood b r A B Q ∧ (S.head hS).card ∈ A ∪ B := by
  by_cases hconn : ∃ hQ : Q.blocks ≠ [], BlockLt (Q.blocks.getLast hQ) (S.head hS)
  · rcases hconn with ⟨hQ, hLt⟩
    have hms : (Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)) ≠ [] :=
      splitBy_ne_nil_of_ne_nil' _ hQ
    set seg₀ := (Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).getLast hms
    have hseg₀_mem : seg₀ ∈ partitionRunBlocks Q := by
      rw [partitionRunBlocks_def]; exact List.getLast_mem hms
    have hseg₀_ch : (seg₀ ++ S).IsChain BlockLt := by
      rw [List.isChain_append]
      refine ⟨isChain_blockLt_of_mem_partitionRunBlocks hseg₀_mem, hSch, fun a ha b' hb' ↦ ?_⟩
      have hne₀ : seg₀ ≠ [] := fun h0 ↦ nil_notMem_partitionRunBlocks Q (h0 ▸ hseg₀_mem)
      rw [Option.mem_def, List.getLast?_eq_some_getLast hne₀, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_eq_some_head hS, Option.some.injEq] at hb'; subst ha hb'
      dsimp only [seg₀]; rwa [getLast_getLast_splitBy' _ hQ]
    have hseg₀_suf : ∃ pref, P.blocks = pref ++ (seg₀ ++ S) := by
      refine ⟨(Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).dropLast.flatten, ?_⟩
      have hQflat : (Q.blocks.splitBy fun C D ↦ decide (BlockLt C D)).dropLast.flatten ++ seg₀ =
          Q.blocks := by
        simpa [List.flatten_append, seg₀] using
          (congrArg List.flatten (List.dropLast_append_getLast hms)).trans
            (List.flatten_splitBy _ Q.blocks)
      conv_lhs => rw [hblocks, ← hQflat, List.append_assoc]
    rw [isStretchedGood_append_connected hQ hS hSch hblocks hLt,
      isStretchedGood_iff_dropLast_and_last Q hQ, hstep seg₀ hseg₀_ch hseg₀_suf]
    exact ⟨fun ⟨hinit, hlast, hc⟩ ↦ ⟨⟨hinit, hlast⟩, hc⟩,
      fun ⟨⟨hinit, hlast⟩, hc⟩ ↦ ⟨hinit, hlast, hc⟩⟩
  · rw [not_exists] at hconn
    have h0 := hstep [] hSch ⟨Q.blocks, by simpa using hblocks⟩
    simp only [List.nil_append, List.map_nil, isGoodStretchedRunSizes_nil, true_and] at h0
    rw [isStretchedGood_append_disjoint hS hSch hblocks hconn, h0]
private lemma fixed_iff_of_blocks_append_stretched {b r : ℕ} {A B : Set ℕ}
    {s₁ s₂ : Finset ℕ} {P : OrderedSetPartition s₁} {Q : OrderedSetPartition s₂}
    {S : List (Finset ℕ)} (hblocks : P.blocks = Q.blocks ++ S)
    (hinv : (involutionStretched b r A B P).blocks = (involutionStretched b r A B Q).blocks ++ S) :
    involutionStretched b r A B P = P ↔ involutionStretched b r A B Q = Q := by
  refine ⟨fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · ext1; have h := congrArg OrderedSetPartition.blocks hP; rw [hinv, hblocks] at h
    exact List.append_cancel_right h
  · ext1; rw [hinv, hblocks, hQ]

/-- **Fixed-point characterization of `involutionStretched`** (`1 ≤ b`, `2 ≤ r`, stretched
odd-ended `(A, B)`, `b ∈ A`): `P ∈ validPartitions s A B` is fixed by `involutionStretched b r A B`
iff `IsStretchedGood b r A B P`. -/
theorem involutionStretched_eq_self_iff_isStretchedGood {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {s : Finset ℕ}
    (P : OrderedSetPartition s) :
    (P ∈ validPartitions s A B ∧ involutionStretched b r A B P = P) ↔
      IsStretchedGood b r A B P := by
  induction P using involutionStretched_induct b r A B hr with
  | nil s P hne =>
    simp [involutionStretched_of_blocks_eq_nil b r A B hne, mem_validPartitions_iff, hne]
  | single s P hne hlen hcard =>
    set B₀ := P.blocks.getLast hne
    have hblk : P.blocks = [B₀] := by
      have hdl : P.blocks.dropLast = [] := by
        rw [← List.length_eq_zero_iff, List.length_dropLast, hlen]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [hdl, List.nil_append]
    rw [involutionStretched_of_length_eq_one_card_eq A B hb hr hne hlen hcard,
      mem_validPartitions_iff, isStretchedGood_iff]
    have hpart : partitionRunBlocks P = [[B₀]] := by
      rw [partitionRunBlocks_def, hblk]
      exact splitBy_of_isChain_true _ (List.cons_ne_nil _ []) (List.IsChain.singleton _)
    have hgood1 : IsGoodStretchedRunSizes b r A B [b] :=
      (isGoodStretchedRunSizes_append_skip_iff hb hr hA hB hOE hbA []
        (by rintro ⟨hr2, hlen', _⟩; simp at hlen'; omega) (Or.inl rfl)).mpr
        ⟨isGoodStretchedRunSizes_nil b r A B, Or.inl hbA⟩
    rw [hpart]; conv_lhs => rw [hblk]
    simp only [and_true, List.mem_singleton, forall_eq, hcard, List.map_singleton]
    exact ⟨fun _ ↦ hgood1, fun _ ↦ Or.inl hbA⟩
  | caseA2 s P h₂ hcard heven hLt hmem =>
    rw [involutionStretched_caseA2 A B hb hr h₂ hcard heven hLt hmem]
    have hmove : P.mergeLast h₂ ≠ P := fun hEq ↦ by
      have hl := congrArg (fun R ↦ R.blocks.length) hEq; rw [P.length_blocks_mergeLast h₂] at hl
      omega
    simp only [hmove, and_false, false_iff]
    exact not_isStretchedGood_of_mem_stretchedEvenSet hb hr hA hB hOE hbA
      (List.dropLast_subset _ (List.getLast_mem (P.dropLast_blocks_ne_nil_of_two_le h₂))) heven
  | caseA1 s P h₂ hcard heven hnot ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂
    have hL₂_mem :=
      List.dropLast_subset _ (List.getLast_mem (P.dropLast_blocks_ne_nil_of_two_le h₂))
    have hbadP := not_isStretchedGood_of_mem_stretchedEvenSet hb hr hA hB hOE hbA hL₂_mem heven
    simp only [hbadP, iff_false, not_and]
    intro hP hfix
    have hL₂_memQ : P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) ∈
        (P.dropLast hne).blocks := by
      rw [OrderedSetPartition.blocks_dropLast]; exact List.getLast_mem _
    have hbadQ := not_isStretchedGood_of_mem_stretchedEvenSet hb hr hA hB hOE hbA hL₂_memQ heven
    have hblk : P.blocks = (P.dropLast hne).blocks ++ [P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, List.dropLast_append_getLast hne]
    have hfixQ : involutionStretched b r A B (P.dropLast hne) = P.dropLast hne :=
      (fixed_iff_of_blocks_append_stretched hblk
        (blocks_involutionStretched_caseA1 A B hb hr h₂ hcard heven hnot)).mp hfix
    exact hbadQ (ih.mp ⟨dropLast_mem_validPartitions hP hne, hfixQ⟩)
  | caseB2 s P h₂ hcard hneven hG hmem =>
    rw [involutionStretched_caseB2 A B hb hr h₂ hcard hneven hG hmem]
    have hmove : mergeLastR r P hr hG.length_le ≠ P := fun hEq ↦ by
      have hl := congrArg (fun R ↦ R.blocks.length) hEq
      rw [length_blocks_mergeLastR r P hr hG.length_le] at hl
      have := hG.length_le; omega
    simp only [hmove, and_false, false_iff]
    obtain ⟨hlenR, htail, hD_odd, hch⟩ := (canRGroup_iff (by omega)).mp hG
    set tailR := P.blocks.drop (P.blocks.length - r)
    have hne_t : tailR ≠ [] :=
      List.ne_nil_of_length_pos (by dsimp [tailR]; rw [List.length_drop]; omega)
    have hcons : tailR = tailR[0]'(by dsimp [tailR]; rw [List.length_drop]; omega) :: tailR.tail :=
      (List.head_eq_getElem_zero hne_t ▸ List.cons_head_tail hne_t).symm
    have hmap_tail : tailR.tail.map Finset.card = List.replicate (r - 1) b := by
      refine List.ext_getElem (by simp [tailR, List.length_drop]; omega) fun i h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_replicate]
      exact htail _ (List.getElem_mem _)
    have hmap : tailR.map Finset.card =
        (tailR[0]'(by dsimp [tailR]; rw [List.length_drop]; omega)).card ::
          List.replicate (r - 1) b := by
      conv_lhs => rw [hcons]
      simp [hmap_tail]
    have hblk : P.blocks = (dropLastR r P).blocks ++ tailR := by
      rw [blocks_dropLastR]; exact (List.take_append_drop _ _).symm
    exact not_isStretchedGood_of_blocks_append_chain hne_t hch hblk fun K₀ ↦ by
      rw [hmap]; exact not_isGoodStretchedRunSizes_append_merge hb hr hA hB hOE hbA K₀ hD_odd hmem
  | caseB3 s P h₂ hcard hneven hG hnmem ih =>
    obtain ⟨hlenR, htail, hD_odd, hch⟩ := (canRGroup_iff (by omega)).mp hG
    set tailR := P.blocks.drop (P.blocks.length - r)
    have hne_t : tailR ≠ [] :=
      List.ne_nil_of_length_pos (by dsimp [tailR]; rw [List.length_drop]; omega)
    set D := tailR[0]'(by dsimp [tailR]; rw [List.length_drop]; omega)
    have hcons : tailR = D :: tailR.tail :=
      (List.head_eq_getElem_zero hne_t ▸ List.cons_head_tail hne_t).symm
    have hhead_t : tailR.head hne_t = D := List.head_eq_getElem_zero hne_t
    have hmap_tail : tailR.tail.map Finset.card = List.replicate (r - 1) b := by
      refine List.ext_getElem (by simp [tailR, List.length_drop]; omega) fun i h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_replicate]
      exact htail _ (List.getElem_mem _)
    have hmap : tailR.map Finset.card = D.card :: List.replicate (r - 1) b := by
      conv_lhs => rw [hcons]
      simp [hmap_tail]
    have hblk : P.blocks = (dropLastR r P).blocks ++ tailR := by
      rw [blocks_dropLastR]; exact (List.take_append_drop _ _).symm
    have hval : P ∈ validPartitions s A B ↔
        (dropLastR r P ∈ validPartitions _ A B ∧ D.card ∈ A ∪ B) := by
      simp only [mem_validPartitions_iff, Set.mem_union]; conv_lhs => rw [hblk]
      refine ⟨fun h ↦ ⟨fun C hC ↦ h C (List.mem_append_left _ hC),
          h D (List.mem_append_right _ (hcons ▸ List.mem_cons_self))⟩,
        fun ⟨hQ, hD⟩ C hC ↦ (List.mem_append.mp hC).elim (hQ C) fun hCt ↦ ?_⟩
      rw [hcons, List.mem_cons] at hCt
      rcases hCt with rfl | hM
      · exact hD
      · exact Or.inl ((htail C hM).symm ▸ hbA)
    have hinv_blk : (involutionStretched b r A B P).blocks =
        (involutionStretched b r A B (dropLastR r P)).blocks ++ tailR := by
      rw [involutionStretched_caseB3 A B hb hr h₂ hcard hneven hG hnmem, blocks_replacePrefixR]
    have hg : IsStretchedGood b r A B P ↔
        IsStretchedGood b r A B (dropLastR r P) ∧ D.card ∈ A ∪ B := by
      have h0 := isStretchedGood_of_blocks_append_chain (b := b) (r := r) (A := A) (B := B)
        hne_t hch hblk fun seg₀ _ _ ↦ by
          rw [List.map_append, hmap, hhead_t]
          exact isGoodStretchedRunSizes_append_freeze_iff hb hr hA hB hOE hbA _ hD_odd hnmem
      rwa [hhead_t] at h0
    rw [hval, fixed_iff_of_blocks_append_stretched hblk hinv_blk, hg, ← ih]
    exact ⟨fun ⟨⟨hv, hc⟩, hf⟩ ↦ ⟨⟨hv, hf⟩, hc⟩, fun ⟨⟨hv, hf⟩, hc⟩ ↦ ⟨⟨hv, hc⟩, hf⟩⟩
  | caseB_skip s P h₂ hcard hneven hnG ih =>
    have hne := P.blocks_ne_nil_of_two_le h₂
    have hblk : P.blocks = (P.dropLast hne).blocks ++ [P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, List.dropLast_append_getLast hne]
    have hval : P ∈ validPartitions s A B ↔ P.dropLast hne ∈ validPartitions _ A B := by
      simp only [mem_validPartitions_iff]; conv_lhs => rw [hblk]
      exact ⟨fun h C hC ↦ h C (List.mem_append_left _ hC), fun h C hC ↦
        (List.mem_append.mp hC).elim (h C) fun h' ↦ by
          rw [List.mem_singleton.mp h', hcard]; exact Or.inl hbA⟩
    have hg : IsStretchedGood b r A B P ↔ IsStretchedGood b r A B (P.dropLast hne) := by
      have h0 := isStretchedGood_of_blocks_append_chain (b := b) (r := r) (A := A) (B := B)
        (List.cons_ne_nil _ []) (List.IsChain.singleton _) hblk fun seg₀ hch ⟨pref, hp⟩ ↦ by
          have hnGT : ¬ CanRGroupTail b r ((seg₀ ++ [P.blocks.getLast hne]).map Finset.card) := by
            rintro ⟨hr2, hlen', hmatch⟩
            apply hnG; rw [canRGroup_def, canRGroupList_def]
            rw [List.length_map] at hlen'
            have hlen_p : r ≤ P.blocks.length := by rw [hp, List.length_append]; omega
            set seg := seg₀ ++ [P.blocks.getLast hne]
            have hdrop_eq : P.blocks.drop (P.blocks.length - r) = seg.drop (seg.length - r) := by
              have hcat :
                  P.blocks = (pref ++ seg.take (seg.length - r)) ++ seg.drop (seg.length - r) := by
                rw [hp, List.append_assoc, List.take_append_drop]
              have hplen : (pref ++ seg.take (seg.length - r)).length = P.blocks.length - r := by
                have hP_len : P.blocks.length = pref.length + seg.length := by
                  rw [hp, List.length_append]
                rw [List.length_append, List.length_take]; omega
              have h1 : P.blocks.drop (P.blocks.length - r) =
                  ((pref ++ seg.take (seg.length - r)) ++ seg.drop (seg.length - r)).drop
                    (pref ++ seg.take (seg.length - r)).length := by
                congr 1; exact hplen.symm
              exact h1.trans List.drop_left
            have hdrop_map : (seg.map Finset.card).drop ((seg.map Finset.card).length - r) =
                (seg.drop (seg.length - r)).map Finset.card := by
              rw [List.length_map, ← List.map_drop]
            rw [hdrop_map] at hmatch
            rcases hd : seg.drop (seg.length - r) with _ | ⟨D, rest⟩
            · exfalso; rw [hd] at hmatch; exact hmatch
            · rw [hd, List.map_cons] at hmatch
              refine ⟨hlen_p, ?_⟩
              rw [hdrop_eq, hd]
              have hch' : (D :: rest).IsChain BlockLt := by
                have hsplit := List.take_append_drop (seg.length - r) seg
                rw [hd] at hsplit
                exact (List.isChain_append.mp (hsplit ▸ hch)).2.1
              exact ⟨fun M hM ↦ hmatch.1 M.card (List.mem_map_of_mem hM), hmatch.2, hch'⟩
          rw [List.map_append, List.map_singleton] at hnGT ⊢
          exact isGoodStretchedRunSizes_append_skip_iff hb hr hA hB hOE hbA _ hnGT (Or.inl hcard)
      simp only [List.head_cons, hcard] at h0
      exact ⟨fun h ↦ (h0.mp h).1, fun h ↦ h0.mpr ⟨h, Or.inl hbA⟩⟩
    rw [hval, fixed_iff_of_blocks_append_stretched hblk
      (blocks_involutionStretched_caseB_skip A B hb hr h₂ hcard hneven hnG), hg, ih]
  | caseC1 s P hne heven hrb hmem =>
    rw [involutionStretched_caseC1 A B hb hr hne heven hrb hmem]
    have hmove : splitLastR b r P hb hr hne hrb ≠ P := fun hEq ↦ by
      have hl := congrArg (fun R ↦ R.blocks.length) hEq
      rw [length_blocks_splitLastR b r P hb hr hne hrb] at hl
      have := List.length_pos_iff.mpr hne; omega
    simp only [hmove, and_false, false_iff]
    exact not_isStretchedGood_of_mem_stretchedEvenSet hb hr hA hB hOE hbA
      (List.getLast_mem hne) heven
  | caseC2 s P hne hodd hcard hmem =>
    rw [involutionStretched_caseC2 A B hb hr hne hodd hcard hmem]
    have hmove : splitLastBlock b P hb hne hcard ≠ P := fun hEq ↦ by
      have hl := congrArg (fun R ↦ R.blocks.length) hEq
      rw [length_blocks_splitLastBlock b P hb hne hcard] at hl; omega
    simp only [hmove, and_false, false_iff]
    have hblk : P.blocks = (P.dropLast hne).blocks ++ [P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, List.dropLast_append_getLast hne]
    exact not_isStretchedGood_of_blocks_append_chain (List.cons_ne_nil _ [])
      (List.IsChain.singleton _) hblk fun K₀ ↦ by
        rw [List.map_singleton]
        exact not_isGoodStretchedRunSizes_append_split hb hr hA hB hOE hbA K₀ (by omega) hodd hmem
  | caseD s P hne hncard hnC1 hnC2 ih =>
    have hblk : P.blocks = (P.dropLast hne).blocks ++ [P.blocks.getLast hne] := by
      rw [OrderedSetPartition.blocks_dropLast, List.dropLast_append_getLast hne]
    by_cases hL₁_even : (P.blocks.getLast hne).card ∈ stretchedEvenSet b r
    · have hbadP := not_isStretchedGood_of_mem_stretchedEvenSet hb hr hA hB hOE hbA
        (List.getLast_mem hne) hL₁_even
      simp only [hbadP, iff_false, not_and]
      intro hP; exfalso; apply hnC1
      rcases mem_stretchedEvenSet_iff.mp hL₁_even with ⟨j, hj, hEq⟩
      have hrb : r * b ≤ (P.blocks.getLast hne).card := by
        rw [hEq, mul_assoc]; exact Nat.le_mul_of_pos_left _ hj
      exact ⟨hL₁_even, hrb, (hOE _ (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))
        hL₁_even).1⟩
    · by_cases hL₁_odd : (P.blocks.getLast hne).card ∈ stretchedOddSet b r
      · have hsub_nmem : (P.blocks.getLast hne).card - b ∉ A ∪ B := fun hmem ↦
          hnC2 ⟨hL₁_odd, lt_of_le_of_ne (le_of_mem_stretchedOddSet hL₁_odd) (Ne.symm hncard), hmem⟩
        have hval : P ∈ validPartitions s A B ↔
            (P.dropLast hne ∈ validPartitions _ A B ∧ (P.blocks.getLast hne).card ∈ A ∪ B) := by
          simp only [mem_validPartitions_iff, Set.mem_union]; conv_lhs => rw [hblk]
          exact ⟨fun h ↦ ⟨fun C hC ↦ h C (List.mem_append_left _ hC), h _ (by simp)⟩,
            fun ⟨hQ, hL₁⟩ C hC ↦
              (List.mem_append.mp hC).elim (hQ C) fun h ↦ List.mem_singleton.mp h ▸ hL₁⟩
        have hg : IsStretchedGood b r A B P ↔
            IsStretchedGood b r A B (P.dropLast hne) ∧ (P.blocks.getLast hne).card ∈ A ∪ B := by
          have h0 := isStretchedGood_of_blocks_append_chain (b := b) (r := r) (A := A) (B := B)
            (List.cons_ne_nil _ []) (List.IsChain.singleton _) hblk fun seg₀ _ _ ↦ by
              have hnGT :
                  ¬ CanRGroupTail b r ((seg₀ ++ [P.blocks.getLast hne]).map Finset.card) := by
                rintro ⟨hr2, hlen', hmatch⟩
                rcases hd : ((seg₀ ++ [P.blocks.getLast hne]).map Finset.card).drop
                    (((seg₀ ++ [P.blocks.getLast hne]).map Finset.card).length - r) with
                    _ | ⟨d, rest⟩
                · rw [hd] at hmatch; exact hmatch
                · rw [hd] at hmatch
                  have hne_r : rest ≠ [] := by
                    have hdl : (d :: rest).length = r := by rw [← hd, List.length_drop]; omega
                    exact List.ne_nil_of_length_pos (by simp at hdl; omega)
                  have hlast : (d :: rest).getLast (List.cons_ne_nil d rest) =
                      (P.blocks.getLast hne).card := by
                    have h1 : (((seg₀ ++ [P.blocks.getLast hne]).map Finset.card).drop
                        (((seg₀ ++ [P.blocks.getLast hne]).map Finset.card).length - r)).getLast
                        (by rw [hd]; exact List.cons_ne_nil d rest) =
                        (P.blocks.getLast hne).card := by
                      rw [List.getLast_drop]; simp
                    simp only [hd] at h1; exact h1
                  rw [List.getLast_cons hne_r] at hlast
                  exact hncard (hlast ▸ hmatch.1 _ (List.getLast_mem hne_r))
              rw [List.map_append, List.map_singleton] at hnGT ⊢
              exact isGoodStretchedRunSizes_append_skip_iff hb hr hA hB hOE hbA _ hnGT
                (Or.inr ⟨hncard, hL₁_odd, hsub_nmem⟩)
          simpa using h0
        have hinv_blk : (involutionStretched b r A B P).blocks =
            (involutionStretched b r A B (P.dropLast hne)).blocks ++ [P.blocks.getLast hne] := by
          have h := involutionStretched_caseD A B hb hr hne hncard hnC1 hnC2; dsimp only at h
          simp [h]
        rw [hval, fixed_iff_of_blocks_append_stretched hblk hinv_blk, hg, ← ih]
        exact ⟨fun ⟨⟨hv, hc⟩, hf⟩ ↦ ⟨⟨hv, hf⟩, hc⟩, fun ⟨⟨hv, hf⟩, hc⟩ ↦ ⟨⟨hv, hc⟩, hf⟩⟩
      · have hnotAB : (P.blocks.getLast hne).card ∉ A ∪ B := fun hmem ↦
          hmem.elim (fun h ↦ hL₁_odd (hA h)) (fun h ↦ hL₁_even (hB h))
        have hnval : P ∉ validPartitions s A B := fun hP ↦
          hnotAB (mem_validPartitions_iff.mp hP _ (List.getLast_mem hne))
        have hngood : ¬ IsStretchedGood b r A B P := fun hgood ↦ by
          have hmem : P.blocks.getLast hne ∈ (partitionRunBlocks P).flatten := by
            rw [flatten_partitionRunBlocks]; exact List.getLast_mem hne
          rw [List.mem_flatten] at hmem
          rcases hmem with ⟨seg, hseg, hCseg⟩
          exact hnotAB ((allowed_size_iff hb hr hA hB hOE hbA).mp
            ((isGoodStretchedRunSizes_iff.mp (hgood seg hseg)).1 _
              (List.mem_map_of_mem hCseg))).1
        simp [hnval, hngood]

/-- Every fixed point of `involutionStretched b r A B` in `validPartitions s A B` has zero blocks
with size in `B` and therefore lies in `posPartitions s A B`. -/
theorem involutionStretched_fixed_mem_posPartitions {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {s : Finset ℕ}
    {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B)
    (hfix : involutionStretched b r A B P = P) : P ∈ posPartitions s A B := by
  have hgood := (involutionStretched_eq_self_iff_isStretchedGood hb hr hA hB hOE hbA P).mp
    ⟨hP, hfix⟩
  rw [mem_posPartitions_iff]; refine ⟨mem_validPartitions_iff.mp hP, ?_⟩
  have h0 : negBlockCount B P = 0 := by
    rw [negBlockCount_eq_zero_iff]; intro C hC hCB
    exact not_isStretchedGood_of_mem_stretchedEvenSet hb hr hA hB hOE hbA hC (hB hCB) hgood
  rw [h0]; exact Even.zero

/-- Stretched fixed-point characterization: for `1 ≤ b`, `2 ≤ r`, stretched odd-ended
`(A, B)`, and `b ∈ A`, every fixed point `P` of `involutionStretched b r A B` in
`validPartitions s A B` has all block sizes equal to `b` or a stretched endpoint of `A ∪ B`, and
satisfies `IsStretchedGood b r A B P`. -/
theorem lem_topbottomeltsstretched {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) {s : Finset ℕ}
    {P : OrderedSetPartition s} (hP : P ∈ validPartitions s A B)
    (hfix : involutionStretched b r A B P = P) :
    (∀ C ∈ P.blocks, C.card = b ∨ IsStretchedTop b r A B C.card ∨
      IsStretchedBottom b r A B C.card) ∧ IsStretchedGood b r A B P := by
  have hgood := (involutionStretched_eq_self_iff_isStretchedGood hb hr hA hB hOE hbA P).mp
    ⟨hP, hfix⟩
  refine ⟨fun C hC ↦ ?_, hgood⟩
  rw [← flatten_partitionRunBlocks P, List.mem_flatten] at hC
  rcases hC with ⟨seg, hseg, hCseg⟩
  exact (isGoodStretchedRunSizes_iff.mp (hgood seg hseg)).1 C.card (List.mem_map_of_mem hCseg)

/-- General `(b, r)`-stretched ordered-set-partition interpretation of `(F_{A,B}(x))⁻¹`:
`n! * [x^n] (F_{A,B}(x))⁻¹ = #(stretchedGoodPartitions (Finset.Icc 1 n) b r A B)`. -/
theorem cor_partitioninterp_stretched {F : Type*} [CommRing F] [Algebra ℚ F] {b r : ℕ}
    (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ} (hA : A ⊆ stretchedOddSet b r)
    (hB : B ⊆ stretchedEvenSet b r) (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ((stretchedGoodPartitions (Finset.Icc 1 n) b r A B).card : F) := by
  have hbAB : b ∈ A ∪ B := Or.inl hbA
  have hdisj : Disjoint A B :=
    Set.disjoint_of_subset hA hB (disjoint_stretchedOddSet_stretchedEvenSet hb hr)
  rw [factorial_mul_coeff_invOfUnit_thinnedExp_eq_card_fixedPos hdisj (Finset.Icc 1 n) (by simp)
    (involutionStretched b r A B)
    (fun _ hP ↦ involutionStretched_mem_validPartitions hbAB hP)
    (fun _ hP ↦ involutionStretched_involutive hb hr hA hB hOE hP)
    (fun _ hP hmove ↦ even_negBlockCount_involutionStretched_iff hb hr hA hB hP hmove)
    (fun _ hP hfix ↦ (mem_posPartitions_iff.mp
      (involutionStretched_fixed_mem_posPartitions hb hr hA hB hOE hbA hP hfix)).2)]
  congr 2; ext P
  simp only [Finset.mem_filter, mem_stretchedGoodPartitions_iff]
  exact involutionStretched_eq_self_iff_isStretchedGood hb hr hA hB hOE hbA P

/-- The `r`-stretched ordered-set-partition interpretation (`b = 1`): for `2 ≤ r`,
`A ⊆ {x ≥ 1 | x ≡ 1 (mod r)}`, `B ⊆ {x ≥ 1 | x ≡ 0 (mod r)}`, `IsStretchedOddEnded 1 r A B`,
and `1 ∈ A`, `n! * [x^n] (F_{A,B}(x))⁻¹` counts `(A, B, r)`-good ordered set partitions of `[n]`. -/
theorem cor_partitioninterpstretched {F : Type*} [CommRing F] [Algebra ℚ F] {r : ℕ} (hr : 2 ≤ r)
    {A B : Set ℕ} (hA : A ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 1})
    (hB : B ⊆ {x : ℕ | 1 ≤ x ∧ x % r = 0})
    (hOE : IsStretchedOddEnded 1 r A B) (h1 : 1 ∈ A) (n : ℕ) :
    (n.factorial : F) *
        PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp F A B) 1) =
      ((abrGoodPartitions (Finset.Icc 1 n) A B r).card : F) := by
  have hA' : A ⊆ stretchedOddSet 1 r := fun x hx ↦
    (mem_stretchedOddSet_one_iff hr).mpr (hA hx)
  have hB' : B ⊆ stretchedEvenSet 1 r := fun x hx ↦
    (mem_stretchedEvenSet_one_iff hr).mpr (hB hx)
  exact cor_partitioninterp_stretched le_rfl hr hA' hB' hOE h1 n

/-- Stretched odd-ended reciprocal positivity and partition formula: for `1 ≤ b`, `2 ≤ r`,
`A ⊆ stretchedOddSet b r`, `B ⊆ stretchedEvenSet b r`, `IsStretchedOddEnded b r A B`, and
`b ∈ A`, `(F_{A,B}(x))⁻¹` has nonnegative coefficients over `ℚ` and `ℝ`, and its `n`-th
exponential coefficient `c_n` counts `stretchedGoodPartitions (Finset.Icc 1 n) b r A B`
(ordered set partitions of `[n]` into blocks of size `b` or stretched interval endpoints in
allowable order). -/
theorem thm_odd_endedstretched {b r : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) {A B : Set ℕ}
    (hA : A ⊆ stretchedOddSet b r) (hB : B ⊆ stretchedEvenSet b r)
    (hOE : IsStretchedOddEnded b r A B) (hbA : b ∈ A) :
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) ∧
      PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1) ∧
      ∀ n : ℕ, (n.factorial : ℚ) *
          PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) =
        ((stretchedGoodPartitions (Finset.Icc 1 n) b r A B).card : ℚ) := by
  have hQ : PowerSeries.HasNonnegCoeffs
      (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) := by
    rw [PowerSeries.hasNonnegCoeffs_iff]; intro n
    exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
      ((cor_partitioninterp_stretched (F := ℚ) hb hr hA hB hOE hbA n) ▸ Nat.cast_nonneg _)
  exact ⟨hQ, (PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real A B).mp hQ,
    cor_partitioninterp_stretched hb hr hA hB hOE hbA⟩

/-- Counterexample at `b = 2, r = 2`, `A = {2}, B = ∅`, and `n = 1`: the exponential
coefficient is `c_1 = 0`, whereas there is `1` ordered set partition of `[1]` whose blocks all
have size `1` (the base block size is `b = 2`, not `1`). -/
theorem errata_thm_odd_endedstretched_b2_n1 :
    (1 : ℚ) * PowerSeries.coeff 1
        (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ ({2} : Set ℕ) (∅ : Set ℕ)) 1) = 0 ∧
      ((Finset.univ : Finset (OrderedSetPartition (Finset.Icc 1 1))).filter
        fun P ↦ ∀ C ∈ P.blocks, C.card = 1).card = 1 := by
  have hA : ({2} : Set ℕ) ⊆ stretchedOddSet 2 2 := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact left_mem_stretchedOddSet 2 2
  have hB : (∅ : Set ℕ) ⊆ stretchedEvenSet 2 2 := Set.empty_subset _
  have hOE : IsStretchedOddEnded 2 2 ({2} : Set ℕ) (∅ : Set ℕ) := by
    intro x hx hxE; simp only [Set.union_empty, Set.mem_singleton_iff] at hx; subst hx
    rcases mem_stretchedEvenSet_iff.mp hxE with ⟨j, hj, hEq⟩; omega
  refine ⟨?_, ?_⟩
  · have hc := (thm_odd_endedstretched (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)
      hA hB hOE rfl).2.2 1
    simp only [Nat.factorial_one, Nat.cast_one] at hc
    rw [hc, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    have hgood := mem_stretchedGoodPartitions_iff.mp hP
    have hne : P.blocks ≠ [] := by
      intro h0; have hu := P.blocks_eq_nil_iff.mp h0
      exact Finset.Nonempty.ne_empty ⟨1, by simp⟩ hu
    obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil P.blocks hne
    have hsub := P.blocks_subset hC
    have hle : C.card ≤ 1 := by
      have := Finset.card_le_card hsub; simpa using this
    have hpos : 1 ≤ C.card := P.card_pos_of_mem_blocks hC
    rw [← flatten_partitionRunBlocks P, List.mem_flatten] at hC
    rcases hC with ⟨seg, hseg, hCseg⟩
    have hc2 := (isGoodStretchedRunSizes_iff.mp (hgood seg hseg)).1 C.card
      (List.mem_map_of_mem hCseg)
    rcases hc2 with h2 | ht | hb'
    · omega
    · have := isStretchedTop_mem_left (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) hB hOE ht
      rw [Set.mem_singleton_iff] at this; omega
    · have := isStretchedBottom_mem_left (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) hB hOE hb'
      rw [Set.mem_singleton_iff] at this; omega
  · have h1eq : ({1} : Finset ℕ) = Finset.Icc 1 1 := by decide
    let hP1 : OrderedSetPartition (Finset.Icc 1 1) :=
      (OrderedSetPartition.singleton (1 : ℕ)).cast h1eq
    rw [show ((Finset.univ : Finset (OrderedSetPartition (Finset.Icc 1 1))).filter
        fun P ↦ ∀ C ∈ P.blocks, C.card = 1) = {hP1} from by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun _ ↦ ?_, ?_⟩
      · have hcast : P.cast h1eq.symm = OrderedSetPartition.singleton (1 : ℕ) :=
          Subsingleton.elim _ _
        calc P = (P.cast h1eq.symm).cast h1eq := (P.cast_trans h1eq.symm h1eq).symm
          _ = hP1 := congrArg (OrderedSetPartition.cast h1eq) hcast
      · rintro rfl; simp [hP1], Finset.card_singleton]

end FixedPointAndMainTheorem

end Papers.arxiv_2303_14057

