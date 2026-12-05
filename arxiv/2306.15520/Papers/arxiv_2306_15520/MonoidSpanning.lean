module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.MonoidSpaces

/-!
# Spanning Sets of Free Monoid Counting Quotients

Spanning decompositions inside `C(M)` modulo left and right extension relations, yielding the
canonical spanning set of basis words `W` for the quotient space `Ĉ(M)`.

## Main declarations

- `Papers.arxiv_2306_15520.span_mkQ_eq_top_of_sup_eq_top`.
- `Papers.arxiv_2306_15520.FreeMonoid.monoidExtSpan`,
  `Papers.arxiv_2306_15520.FreeMonoid.monoidBasisSubmodule`,
  `Papers.arxiv_2306_15520.FreeMonoid.monoidExtSpan_le_boundedKernel`,
  `Papers.arxiv_2306_15520.FreeMonoid.elemCountFun_mem_monoidBasisSubmodule_sup_monoidExtSpan`,
  `Papers.arxiv_2306_15520.FreeMonoid.monoidBasisSubmodule_sup_monoidExtSpan_eq_top`,
  `Papers.arxiv_2306_15520.FreeMonoid.span_quotElemCount_basisWords_eq_top`.

## Source correspondence

- `\label{sec:bas}` (`main.tex`):
  free monoid spanning declarations.
- `\label{lemm:mspan}` (`main.tex`):
  `FreeMonoid.elemCountFun_mem_monoidBasisSubmodule_sup_monoidExtSpan`,
  `FreeMonoid.monoidBasisSubmodule_sup_monoidExtSpan_eq_top`,
  `FreeMonoid.span_quotElemCount_basisWords_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

/-- If `B = Submodule.span 𝕜 (Set.range f)` and `E' ≤ K` satisfy `B ⊔ E' = ⊤`, then the quotient
classes `K.mkQ (f i)` span `E ⧸ K`. -/
theorem span_mkQ_eq_top_of_sup_eq_top {𝕜 E : Type*} [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K B E' : Submodule 𝕜 E} {ι : Type*} {f : ι → E}
    (hB : B = Submodule.span 𝕜 (Set.range f)) (hle : E' ≤ K) (hsup : B ⊔ E' = ⊤) :
    Submodule.span 𝕜 (Set.range fun i ↦ K.mkQ (f i)) = ⊤ := by
  have hmap : Submodule.map K.mkQ B =
      Submodule.span 𝕜 (Set.range fun i ↦ K.mkQ (f i)) := by
    rw [hB, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, Submodule.map_mkQ_eq_top]
  exact eq_top_iff.mpr (hsup.symm.le.trans (sup_le le_sup_right (hle.trans le_sup_left)))

namespace FreeMonoid

section Spanning

variable {α : Type*}

/-- Submodule of `countingSubmodule 𝕜 α` spanned by all left and right extension relations. -/
noncomputable def monoidExtSpan (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  Submodule.span 𝕜 (Set.range (leftExt 𝕜 (α := α)) ∪ Set.range (rightExt 𝕜 (α := α)))

/-- Definitional unfolding of `FreeMonoid.monoidExtSpan`. -/
theorem monoidExtSpan_def (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    monoidExtSpan 𝕜 α =
      Submodule.span 𝕜 (Set.range (leftExt 𝕜 (α := α)) ∪ Set.range (rightExt 𝕜 (α := α))) := by
  rfl

/-- Submodule of `countingSubmodule 𝕜 α` spanned by elementary counting functions of words in
`basisWords a₁`. -/
noncomputable def monoidBasisSubmodule (𝕜 α : Type*) [Field 𝕜] (a₁ : α) :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  Submodule.span 𝕜 (Set.range fun w : basisWords a₁ ↦ elemCountFun 𝕜 α w.1)

/-- Definitional unfolding of `FreeMonoid.monoidBasisSubmodule`. -/
theorem monoidBasisSubmodule_def (𝕜 α : Type*) [Field 𝕜] (a₁ : α) :
    monoidBasisSubmodule 𝕜 α a₁ =
      Submodule.span 𝕜 (Set.range fun w : basisWords a₁ ↦ elemCountFun 𝕜 α w.1) := by
  rfl

/-- Every extension relation in `monoidExtSpan 𝕜 α` lies in `boundedKernel 𝕜 α`. -/
theorem monoidExtSpan_le_boundedKernel (𝕜 α : Type*) [NormedField 𝕜] [Fintype α] :
    monoidExtSpan 𝕜 α ≤ boundedKernel 𝕜 α := by
  rw [monoidExtSpan_def, Submodule.span_le]
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨w, rfl⟩; exact leftExt_mem_boundedKernel 𝕜 w
  · rintro _ ⟨w, rfl⟩; exact rightExt_mem_boundedKernel 𝕜 w

private lemma leftExt_mem_monoidExtSpan {𝕜 : Type*} [Field 𝕜] [Fintype α]
    (w : _root_.FreeMonoid α) :
    leftExt 𝕜 w ∈ monoidExtSpan 𝕜 α :=
  Submodule.subset_span (Or.inl ⟨w, rfl⟩)

private lemma rightExt_mem_monoidExtSpan {𝕜 : Type*} [Field 𝕜] [Fintype α]
    (w : _root_.FreeMonoid α) :
    rightExt 𝕜 w ∈ monoidExtSpan 𝕜 α :=
  Submodule.subset_span (Or.inr ⟨w, rfl⟩)

private def leadingCount [DecidableEq α] (a₁ : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a₁ then leadingCount a₁ xs + 1 else 0

private def trailingCount [DecidableEq α] (a₁ : α) (L : List α) : ℕ :=
  leadingCount a₁ L.reverse

private def monoidDefect [DecidableEq α] (a₁ : α) (L : List α) : ℕ :=
  leadingCount a₁ L + trailingCount a₁ (L.drop (leadingCount a₁ L))

private lemma leadingCount_le_length [DecidableEq α] (a₁ : α) :
    ∀ L : List α, leadingCount a₁ L ≤ L.length
  | [] => le_rfl
  | x :: xs => by
    simp only [leadingCount]; split_ifs
    · exact Nat.succ_le_succ (leadingCount_le_length a₁ xs)
    · exact Nat.zero_le _

private lemma leadingCount_eq_zero_iff [DecidableEq α] (a₁ : α) :
    ∀ L : List α, leadingCount a₁ L = 0 ↔ L.head? ≠ some a₁
  | [] => by simp [leadingCount]
  | x :: xs => by
    simp only [leadingCount, List.head?_cons, Option.some.injEq, ne_eq]
    split_ifs with h
    · subst h; simp
    · simp [h]

private lemma trailingCount_eq_zero_iff [DecidableEq α] (a₁ : α) (L : List α) :
    trailingCount a₁ L = 0 ↔ L.getLast? ≠ some a₁ := by
  rw [trailingCount, leadingCount_eq_zero_iff, List.head?_reverse]

private lemma leadingCount_append_singleton_of_ne [DecidableEq α] {a₁ s : α} (hs : s ≠ a₁) :
    ∀ L : List α, leadingCount a₁ (L ++ [s]) = leadingCount a₁ L
  | [] => by simp [leadingCount, hs]
  | x :: xs => by
    simp only [List.cons_append, leadingCount]
    split_ifs <;> simp [leadingCount_append_singleton_of_ne hs xs]

private lemma leadingCount_eq_length_iff [DecidableEq α] (a₁ : α) :
    ∀ L : List α, leadingCount a₁ L = L.length ↔ ∀ x ∈ L, x = a₁
  | [] => by simp [leadingCount]
  | x :: xs => by
    simp only [leadingCount, List.length_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · simp [h, leadingCount_eq_length_iff a₁ xs]
    · simp [h]

private lemma leadingCount_append_of_lt [DecidableEq α] (a₁ : α) :
    ∀ L B : List α, leadingCount a₁ L < L.length → leadingCount a₁ (L ++ B) = leadingCount a₁ L
  | [], _, h => by simp at h
  | x :: xs, B, h => by
    simp only [List.cons_append, leadingCount] at h ⊢
    split_ifs with hx
    · exact congrArg (· + 1) (leadingCount_append_of_lt a₁ xs B (by simpa [hx] using h))
    · rfl

private lemma trailingCount_le_monoidDefect [DecidableEq α] (a₁ : α) (L : List α) :
    trailingCount a₁ L ≤ monoidDefect a₁ L := by
  rw [monoidDefect]
  by_cases hfull : leadingCount a₁ L = L.length
  · have htr : trailingCount a₁ L = L.length := by
      rw [trailingCount, ← List.length_reverse, leadingCount_eq_length_iff]
      exact fun x hx ↦ (leadingCount_eq_length_iff a₁ L).mp hfull x (List.mem_reverse.mp hx)
    omega
  · have hlt : leadingCount a₁ L < L.length :=
      lt_of_le_of_ne (leadingCount_le_length a₁ L) hfull
    have hsplit : L = List.replicate (leadingCount a₁ L) a₁ ++ L.drop (leadingCount a₁ L) := by
      have htake : L.take (leadingCount a₁ L) = List.replicate (leadingCount a₁ L) a₁ := by
        clear hlt hfull
        induction L with
        | nil => simp [leadingCount]
        | cons x xs ih =>
          simp only [leadingCount]; split_ifs with hx
          · subst hx; simp [List.replicate_succ, ih]
          · simp
      conv_lhs => rw [← List.take_append_drop (leadingCount a₁ L) L, htake]
    have hdrop_head : (L.drop (leadingCount a₁ L)).head? ≠ some a₁ := by
      rw [← leadingCount_eq_zero_iff]
      clear hsplit hlt hfull
      induction L with
      | nil => simp [leadingCount]
      | cons x xs ih =>
        simp only [leadingCount]; split_ifs with hx
        · simpa using ih
        · simp [leadingCount, hx]
    have hnot_all : ¬ ∀ x ∈ (L.drop (leadingCount a₁ L)).reverse, x = a₁ := by
      intro hall
      cases hdl : L.drop (leadingCount a₁ L) with
      | nil =>
        have := congrArg List.length hdl
        simp only [List.length_drop, List.length_nil] at this; omega
      | cons y ys =>
        apply hdrop_head
        rw [hdl, List.head?_cons, hall y (List.mem_reverse.mpr (by simp [hdl]))]
    have hlt_rev : trailingCount a₁ (L.drop (leadingCount a₁ L)) <
        (L.drop (leadingCount a₁ L)).reverse.length :=
      lt_of_le_of_ne (leadingCount_le_length a₁ _)
        (mt (leadingCount_eq_length_iff a₁ _).mp hnot_all)
    have htr_eq : trailingCount a₁ L = trailingCount a₁ (L.drop (leadingCount a₁ L)) := by
      rw [trailingCount, trailingCount]
      conv_lhs => rw [hsplit, List.reverse_append]
      exact leadingCount_append_of_lt a₁ _ _ hlt_rev
    omega

private lemma monoidDefect_cons_self [DecidableEq α] (a₁ : α) (u : List α) :
    monoidDefect a₁ (a₁ :: u) = monoidDefect a₁ u + 1 := by
  simp only [monoidDefect, leadingCount, ↓reduceIte, List.drop_succ_cons]; omega

private lemma monoidDefect_cons_ne [DecidableEq α] {a₁ s : α} (hs : s ≠ a₁) (u : List α) :
    monoidDefect a₁ (s :: u) ≤ monoidDefect a₁ u := by
  have htr : trailingCount a₁ (s :: u) = trailingCount a₁ u := by
    rw [trailingCount, List.reverse_cons, leadingCount_append_singleton_of_ne hs]; rfl
  simp only [monoidDefect, leadingCount, hs, ↓reduceIte, List.drop_zero, zero_add, htr]
  exact trailingCount_le_monoidDefect a₁ u

private lemma monoidDefect_concat_self [DecidableEq α] {a₁ : α} {u : List α}
    (hu_ne : u ≠ []) (hu_head : u.head? ≠ some a₁) :
    monoidDefect a₁ (u ++ [a₁]) = monoidDefect a₁ u + 1 := by
  have hk_u : leadingCount a₁ u = 0 := (leadingCount_eq_zero_iff a₁ u).mpr hu_head
  have hk_ua : leadingCount a₁ (u ++ [a₁]) = 0 := by
    rw [leadingCount_eq_zero_iff]
    cases u with
    | nil => exact (hu_ne rfl).elim
    | cons _ _ => simpa using hu_head
  simp only [monoidDefect, hk_ua, hk_u, List.drop_zero, zero_add, trailingCount,
    List.reverse_append, List.reverse_singleton, List.singleton_append, leadingCount, ↓reduceIte]

private lemma monoidDefect_concat_ne [DecidableEq α] {a₁ s : α} (hs : s ≠ a₁) {u : List α}
    (hu_ne : u ≠ []) (hu_head : u.head? ≠ some a₁) :
    monoidDefect a₁ (u ++ [s]) = 0 := by
  have hk_us : leadingCount a₁ (u ++ [s]) = 0 := by
    rw [leadingCount_eq_zero_iff]
    cases u with
    | nil => exact (hu_ne rfl).elim
    | cons _ _ => simpa using hu_head
  have htr_us : trailingCount a₁ (u ++ [s]) = 0 := by
    rw [trailingCount_eq_zero_iff, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton]
    simp [hs]
  simp only [monoidDefect, hk_us, List.drop_zero, zero_add, htr_us]

private lemma elemCountFun_ext_split (𝕜 : Type*) [Field 𝕜] [DecidableEq α] [Fintype α]
    (a₁ : α) (u : _root_.FreeMonoid α) :
    (elemCountFun 𝕜 α (_root_.FreeMonoid.of a₁ * u) = elemCountFun 𝕜 α u - leftExt 𝕜 u -
      ∑ s ∈ Finset.univ.filter (fun s : α ↦ s ≠ a₁),
        elemCountFun 𝕜 α (_root_.FreeMonoid.of s * u)) ∧
    (elemCountFun 𝕜 α (u * _root_.FreeMonoid.of a₁) = elemCountFun 𝕜 α u - rightExt 𝕜 u -
      ∑ s ∈ Finset.univ.filter (fun s : α ↦ s ≠ a₁),
        elemCountFun 𝕜 α (u * _root_.FreeMonoid.of s)) := by
  have hsplit : ∀ g : α → countingSubmodule 𝕜 α,
      ∑ s : α, g s = g a₁ + ∑ s ∈ Finset.univ.filter (fun s : α ↦ s ≠ a₁), g s := fun g ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : α ↦ s = a₁)]
    have h1 : (Finset.univ.filter fun s : α ↦ s = a₁) = {a₁} := by ext s; simp
    rw [h1, Finset.sum_singleton]
  refine ⟨?_, ?_⟩
  · rw [leftExt_def, hsplit (fun s ↦ elemCountFun 𝕜 α (_root_.FreeMonoid.of s * u))]; abel
  · rw [rightExt_def, hsplit (fun s ↦ elemCountFun 𝕜 α (u * _root_.FreeMonoid.of s))]; abel

/-- Every elementary counting function `elemCountFun 𝕜 α w` on `_root_.FreeMonoid α` decomposes
into a combination of basis functions from `basisWords a₁` and extension relations in
`monoidExtSpan 𝕜 α`. -/
theorem elemCountFun_mem_monoidBasisSubmodule_sup_monoidExtSpan (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] (a₁ : α) (w : _root_.FreeMonoid α) :
    elemCountFun 𝕜 α w ∈ monoidBasisSubmodule 𝕜 α a₁ ⊔ monoidExtSpan 𝕜 α := by
  classical
  suffices h : ∀ d : ℕ, ∀ w : _root_.FreeMonoid α, monoidDefect a₁ w.toList = d →
      elemCountFun 𝕜 α w ∈ monoidBasisSubmodule 𝕜 α a₁ ⊔ monoidExtSpan 𝕜 α from
    h (monoidDefect a₁ w.toList) w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hd
    by_cases hd0 : d = 0
    · subst hd0
      have hd' : leadingCount a₁ w.toList +
          trailingCount a₁ (w.toList.drop (leadingCount a₁ w.toList)) = 0 := hd
      have hk0 : leadingCount a₁ w.toList = 0 := by omega
      have htr0 : trailingCount a₁ w.toList = 0 := by
        rw [hk0, List.drop_zero, zero_add] at hd'; exact hd'
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨w, (mem_basisWords_iff a₁ w).mpr
        ⟨(leadingCount_eq_zero_iff a₁ w.toList).mp hk0,
          (trailingCount_eq_zero_iff a₁ w.toList).mp htr0⟩⟩, rfl⟩)
    · by_cases hk_pos : 0 < leadingCount a₁ w.toList
      · have hhead : w.toList.head? = some a₁ := by
          by_contra hne; exact absurd ((leadingCount_eq_zero_iff a₁ w.toList).mpr hne) (by omega)
        cases hw_list : w.toList with
        | nil => simp [hw_list] at hhead
        | cons x V =>
          rw [hw_list, List.head?_cons, Option.some.injEq] at hhead
          subst x
          let u : _root_.FreeMonoid α := _root_.FreeMonoid.ofList V
          have hu_list : u.toList = V := rfl
          have hw_eq : w = _root_.FreeMonoid.of a₁ * u :=
            _root_.FreeMonoid.ext (by rw [_root_.FreeMonoid.toList_of_mul, hu_list, hw_list])
          have hdef_u : monoidDefect a₁ u.toList < d := by
            rw [← hd, hw_list, hu_list, monoidDefect_cons_self]; omega
          rw [hw_eq, (elemCountFun_ext_split 𝕜 a₁ u).1]
          refine Submodule.sub_mem _ (Submodule.sub_mem _ (ih _ hdef_u u rfl)
            (Submodule.mem_sup_right (leftExt_mem_monoidExtSpan u)))
            (Submodule.sum_mem _ fun s hs ↦ ?_)
          have hdef_su : monoidDefect a₁ (_root_.FreeMonoid.of s * u).toList < d := by
            rw [_root_.FreeMonoid.toList_of_mul, hu_list]
            exact (monoidDefect_cons_ne (Finset.mem_filter.mp hs).2 V).trans_lt
              (by simpa [hu_list] using hdef_u)
          exact ih _ hdef_su (_root_.FreeMonoid.of s * u) rfl
      · have hk0 : leadingCount a₁ w.toList = 0 := Nat.eq_zero_of_not_pos hk_pos
        have hd' : leadingCount a₁ w.toList +
            trailingCount a₁ (w.toList.drop (leadingCount a₁ w.toList)) = d := hd
        rw [hk0, List.drop_zero, zero_add] at hd'
        have hhead_ne : w.toList.head? ≠ some a₁ :=
          (leadingCount_eq_zero_iff a₁ w.toList).mp hk0
        have hlast : w.toList.getLast? = some a₁ := by
          by_contra hne
          exact absurd ((trailingCount_eq_zero_iff a₁ w.toList).mpr hne) (by omega)
        rcases List.eq_nil_or_concat w.toList with hnil | ⟨V, x, hw_list⟩
        · simp [hnil] at hlast
        · rw [List.concat_eq_append] at hw_list
          rw [hw_list, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
            Option.some.injEq] at hlast
          subst x
          have hV_ne : V ≠ [] := by
            rintro rfl; apply hhead_ne; rw [hw_list]; simp
          have hV_head : V.head? ≠ some a₁ := by
            cases V with
            | nil => exact (hV_ne rfl).elim
            | cons _ _ => simpa [hw_list] using hhead_ne
          let u : _root_.FreeMonoid α := _root_.FreeMonoid.ofList V
          have hu_list : u.toList = V := rfl
          have hw_eq : w = u * _root_.FreeMonoid.of a₁ :=
            _root_.FreeMonoid.ext
              (by rw [_root_.FreeMonoid.toList_mul, _root_.FreeMonoid.toList_of, hu_list, hw_list])
          have hdef_u : monoidDefect a₁ u.toList < d := by
            rw [← hd, hw_list, hu_list, monoidDefect_concat_self hV_ne hV_head]; omega
          rw [hw_eq, (elemCountFun_ext_split 𝕜 a₁ u).2]
          refine Submodule.sub_mem _ (Submodule.sub_mem _ (ih _ hdef_u u rfl)
            (Submodule.mem_sup_right (rightExt_mem_monoidExtSpan u)))
            (Submodule.sum_mem _ fun s hs ↦ ?_)
          have hdef_us : monoidDefect a₁ (u * _root_.FreeMonoid.of s).toList < d := by
            rw [_root_.FreeMonoid.toList_mul, _root_.FreeMonoid.toList_of, hu_list,
              monoidDefect_concat_ne (Finset.mem_filter.mp hs).2 hV_ne hV_head]
            omega
          exact ih _ hdef_us (u * _root_.FreeMonoid.of s) rfl

/-- The monoid basis submodule and the extension-relation submodule jointly span
`FreeMonoid.countingSubmodule 𝕜 α`. -/
theorem monoidBasisSubmodule_sup_monoidExtSpan_eq_top (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] (a₁ : α) :
    monoidBasisSubmodule 𝕜 α a₁ ⊔ monoidExtSpan 𝕜 α = ⊤ := by
  rw [eq_top_iff, ← span_elemCountFun_ne_one 𝕜 α, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact elemCountFun_mem_monoidBasisSubmodule_sup_monoidExtSpan 𝕜 a₁ w.1

/-- The quotient classes `quotElemCount 𝕜 α w` for `w ∈ basisWords a₁` span
`FreeMonoid.quotCounting 𝕜 α`. -/
theorem span_quotElemCount_basisWords_eq_top (𝕜 : Type*) [NormedField 𝕜]
    {α : Type*} [Finite α] (a₁ : α) :
    Submodule.span 𝕜 (Set.range fun w : basisWords a₁ ↦ quotElemCount 𝕜 α w.1) = ⊤ := by
  have := Fintype.ofFinite α
  simp_rw [quotElemCount_def]
  exact span_mkQ_eq_top_of_sup_eq_top (monoidBasisSubmodule_def 𝕜 α a₁)
    (monoidExtSpan_le_boundedKernel 𝕜 α)
    (monoidBasisSubmodule_sup_monoidExtSpan_eq_top 𝕜 a₁)

end Spanning

end FreeMonoid

end Papers.arxiv_2306_15520
