module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17466.AntichainVal

/-!
# Auxiliary Invariance Lemmas for $\xrightarrow{\mathbf{p}}$ in $B_0$

This module establishes the degenerate-case characterization (`precedes_degenerate_iff`) and the
rare-to-nonrare (`precedes_from_rare_of_not_rare_of_isChain`) and nonrare-to-rare
(`precedes_to_rare_of_not_rare_of_isChain`) precedence preservation lemmas used in the chain-poset
proof of Lemma 6(3) (`\label{isomorphism}`) from Section 2 of Vyacheslav Yu. Shaprynskiǐ,
*Semiring identities in the semigroup $B_0$* (`arXiv:2305.17466`).

## Main declarations

- `precedes_degenerate_iff`: in a degenerate polynomial $\mathbf{p}$ ($R(\mathbf{p}) =
  \varnothing$), $x \xrightarrow{\mathbf{p}} y$ holds iff $x = y$ or $x, y \in c(\mathbf{p})$.
- `precedes_from_rare_of_not_rare_of_isChain`: preservation of $r \xrightarrow{\mathbf{p}} a$ for
  $r \in R(\mathbf{q})$ and $a \notin R(\mathbf{q})$ when $(R(\mathbf{q}),
  \xrightarrow{\mathbf{q}})$ is a chain.
- `precedes_to_rare_of_not_rare_of_isChain`: preservation of $a \xrightarrow{\mathbf{p}} r$ for
  $a \notin R(\mathbf{q})$ and $r \in R(\mathbf{q})$ when $(R(\mathbf{q}),
  \xrightarrow{\mathbf{q}})$ is a chain.
- `del_mid_of_no_rare`, `exists_first_in_rare`, `exists_last_in_rare`.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Lemma 6 (`\label{isomorphism}`, lines 257–331): Cases 1–2 (`precedes_degenerate_iff`,
  `precedes_from_rare_of_not_rare_of_isChain`, `precedes_to_rare_of_not_rare_of_isChain`).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

section PrecedenceHelpers

variable {α : Type u}

/-- In a degenerate polynomial $\mathbf{p}$ ($R(\mathbf{p}) = \varnothing$),
$x \xrightarrow{\mathbf{p}} y$ holds iff $x = y$ or $x, y \in c(\mathbf{p})$. -/
theorem precedes_degenerate_iff [DecidableEq α] {p : addIdempSemiring.Term α}
    (hdeg : IsDegenerate p) (x y : α) :
    Precedes p x y ↔ x = y ∨ (x ∈ p.varFinset ∧ y ∈ p.varFinset) := by
  classical
  constructor
  · rintro (rfl | ⟨w, hw, l₁, l₂, l₃, hw_eq⟩)
    · exact Or.inl rfl
    · right
      have hsub := vars_subset_of_sigmaLe hw
      refine ⟨hsub (FreeSemigroup.mem_vars.mpr ?_), hsub (FreeSemigroup.mem_vars.mpr ?_)⟩ <;>
        simp [hw_eq]
  · rintro (rfl | ⟨hx, hy⟩)
    · exact precedes_refl p x
    · rw [Term.varFinset_eq_biUnion_vars, Finset.mem_biUnion] at hx hy
      rcases hx with ⟨u, hu, hxu⟩
      rcases hy with ⟨v, hv, hyv⟩
      have hnorare_u : ∀ z ∈ u.toList, ¬ IsRare p z := fun z _ hzr ↦ by
        have hm := mem_rareLetters.mpr hzr
        rw [hdeg] at hm
        exact Finset.notMem_empty z hm
      have hnorare_v : ∀ z ∈ v.toList, ¬ IsRare p z := fun z _ hzr ↦ by
        have hm := mem_rareLetters.mpr hzr
        rw [hdeg] at hm
        exact Finset.notMem_empty z hm
      have hu_ne : u.toList ≠ [] := u.toList_ne_nil
      have hv_ne : v.toList ≠ [] := v.toList_ne_nil
      have hu_sq_ne : sqList u.toList ≠ [] := by simp [FreeSemigroup.toList_def]
      have hv_sq_ne : sqList v.toList ≠ [] := by simp [FreeSemigroup.toList_def]
      have hu_self : FreeSemigroup.ofList ([] ++ u.toList ++ []) (by simp [hu_ne]) = u :=
        FreeSemigroup.toList_injective (by simp)
      have hv_self : FreeSemigroup.ofList ([] ++ v.toList ++ []) (by simp [hv_ne]) = v :=
        FreeSemigroup.toList_injective (by simp)
      have hu_sq_raw := squaring_lemma [] u.toList [] (by simp [hu_ne]) (by simp [hu_sq_ne])
        (hu_self ▸ sigmaLe_of_mem_wordSupport hu) hnorare_u
      have hv_sq_raw := squaring_lemma [] v.toList [] (by simp [hv_ne]) (by simp [hv_sq_ne])
        (hv_self ▸ sigmaLe_of_mem_wordSupport hv) hnorare_v
      have hu_sq : SigmaLe p (wordSq u).toTerm := by
        have heq : FreeSemigroup.ofList ([] ++ sqList u.toList ++ []) (by simp [hu_sq_ne]) =
            wordSq u := FreeSemigroup.toList_injective (by simp)
        rwa [heq] at hu_sq_raw
      have hv_sq : SigmaLe p (wordSq v).toTerm := by
        have heq : FreeSemigroup.ofList ([] ++ sqList v.toList ++ []) (by simp [hv_sq_ne]) =
            wordSq v := FreeSemigroup.toList_injective (by simp)
        rwa [heq] at hv_sq_raw
      rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hxu) with ⟨u₁, u₂, hu_eq⟩
      rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hyv) with ⟨v₁, v₂, hv_eq⟩
      have hu_del : SigmaLe (wordSq u).toTerm (powSuccTerm (.var x) 1) := by
        have h_u1x : SigmaLe (wordSq u).toTerm
            (FreeSemigroup.ofList (sqList u₁ ++ [x, x]) (by simp)).toTerm := by
          have heq1 :
              wordSq u = FreeSemigroup.ofList ((sqList u₁ ++ [x, x]) ++ sqList u₂) (by simp) :=
            FreeSemigroup.toList_injective (by simp [hu_eq, List.append_assoc])
          rw [heq1]
          exact sigmaLe_sqList_suffix (sqList u₁ ++ [x, x]) u₂ (by simp)
        have h_x2 : SigmaLe (FreeSemigroup.ofList (sqList u₁ ++ [x, x]) (by simp)).toTerm
            (FreeSemigroup.ofList [x, x] (by simp)).toTerm :=
          sigmaLe_sqList_prefix u₁ [x, x] (by simp)
        exact sigmaLe_trans h_u1x h_x2
      have hv_del : SigmaLe (wordSq v).toTerm (powSuccTerm (.var y) 1) := by
        have h_v1y : SigmaLe (wordSq v).toTerm
            (FreeSemigroup.ofList (sqList v₁ ++ [y, y]) (by simp)).toTerm := by
          have heq1 :
              wordSq v = FreeSemigroup.ofList ((sqList v₁ ++ [y, y]) ++ sqList v₂) (by simp) :=
            FreeSemigroup.toList_injective (by simp [hv_eq, List.append_assoc])
          rw [heq1]
          exact sigmaLe_sqList_suffix (sqList v₁ ++ [y, y]) v₂ (by simp)
        have h_y2 : SigmaLe (FreeSemigroup.ofList (sqList v₁ ++ [y, y]) (by simp)).toTerm
            (FreeSemigroup.ofList [y, y] (by simp)).toTerm :=
          sigmaLe_sqList_prefix v₁ [y, y] (by simp)
        exact sigmaLe_trans h_v1y h_y2
      have hsum : SigmaLe p (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)) :=
        sigmaLe_add_of_sigmaLe (sigmaLe_trans hu_sq hu_del) (sigmaLe_trans hv_sq hv_del)
      have hsq : SigmaEq (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1))
          (mulTerm (powSuccTerm (.var x) 3) (powSuccTerm (.var y) 1)) := by
        have h1 := sigmaEq_squareSummand (powSuccTerm (.var x) 1) (.var y)
        have h2 : SigmaEq (powSuccTerm (powSuccTerm (.var x) 1) 1) (powSuccTerm (.var x) 3) := by
          classical exact sigmaEq_of_wordSupport_eq (by
            ext z
            simp [Term.wordSupport_mulTerm, mem_mulFinset, mul_assoc])
        exact sigmaEq_trans h1 (sigmaEq_mul h2 (sigmaEq_refl _))
      let big := (FreeSemigroup.of x * FreeSemigroup.of x) *
        (FreeSemigroup.of x * FreeSemigroup.of x) *
        (FreeSemigroup.of y * FreeSemigroup.of y)
      have hbig_eq : SigmaEq (mulTerm (powSuccTerm (.var x) 3) (powSuccTerm (.var y) 1))
          big.toTerm := by
        classical exact sigmaEq_of_wordSupport_eq (by
          ext z
          simp [big, Term.wordSupport_mulTerm, mem_mulFinset, mul_assoc, eq_comm])
      exact Or.inr ⟨big, sigmaLe_congr (sigmaEq_refl p) (sigmaEq_trans hsq hbig_eq) hsum,
        [], [x, x, x], [y], by simp [big]⟩

/-- When $(R(\mathbf{q}), \xrightarrow{\mathbf{q}})$ is a chain, precedence from a rare letter $r$
to a non-rare letter $a$ is preserved from $\mathbf{p}$ to $\mathbf{q}$. -/
theorem precedes_from_rare_of_not_rare_of_isChain [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_q : IsChain (fun a b : RarePoset q ↦ a ≤ b) Set.univ)
    (hdeg_q : ¬ IsDegenerate q) {r a : α} (hr_rq : r ∈ rareLetters q)
    (ha_nrq : a ∉ rareLetters q) (ha_q : a ∈ q.varFinset) (hra_p : Precedes p r a) :
    Precedes q r a := by
  classical
  by_contra hra_nq
  obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset (p := q)
    (S := {(⟨r, hr_rq⟩ : RarePoset q)})
    (Set.subsingleton_singleton.isAntichain (fun a b : RarePoset q ↦ a ≤ b))
  have hrA : (⟨r, hr_rq⟩ : RarePoset q) ∈ A := hsubA (Set.mem_singleton _)
  have hq_val : q.realize (antichainVal q A) = .e12 := realize_antichainVal_eq_e12 hdeg_q hA
  have hva_ne : antichainVal q A a ≠ .e22 := by
    rw [Term.varFinset_eq_biUnion_vars, Finset.mem_biUnion] at ha_q
    rcases ha_q with ⟨v, hv, hav⟩
    have hrv : r ∈ v.vars :=
      rareLetters_subset_vars_of_isChain hchain_q (sigmaLe_of_mem_wordSupport hv) hr_rq
    rcases List.append_of_mem (FreeSemigroup.mem_vars.mp hav) with ⟨l₁, l₂, hv_eq⟩
    have hr_mem : r ∈ l₁ ++ a :: l₂ := by
      rw [← hv_eq]; exact FreeSemigroup.mem_vars.mp hrv
    rw [List.mem_append, List.mem_cons] at hr_mem
    rcases hr_mem with hr1 | hra_eq | hr2
    · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hl1⟩
      exact (hra_nq (Or.inr ⟨v, sigmaLe_of_mem_wordSupport hv, t₁, t₂, l₂,
        by simp [hv_eq, hl1, List.append_assoc]⟩)).elim
    · exact (hra_nq (hra_eq ▸ precedes_refl q _)).elim
    · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hl2⟩
      have har_q : Precedes q a r :=
        Or.inr ⟨v, sigmaLe_of_mem_wordSupport hv, l₁, t₁, t₂,
          by simp [hv_eq, hl2, List.append_assoc]⟩
      rw [antichainVal_eq_e11_of_not_mem (fun hr _ ↦ ha_nrq hr) ⟨⟨r, hr_rq⟩, hrA, har_q⟩]
      decide
  rcases hra_p with rfl | ⟨w₁, hw₁, hocc₁⟩
  · exact hra_nq (precedes_refl q _)
  · have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e12_ne_e22 w₁
      (antichainVal q A) hocc₁ (antichainVal_eq_e12_of_mem hrA) hva_ne
    have hp_le := satisfies_of_sigmaLe_brandtB0 hw₁ (antichainVal q A)
    rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hp_le
    have heq := h (antichainVal q A)
    rw [hq_val, ← hp_le] at heq
    cases heq

/-- When $(R(\mathbf{q}), \xrightarrow{\mathbf{q}})$ is a chain, precedence from a non-rare letter
$a$ to a rare letter $r$ is preserved from $\mathbf{p}$ to $\mathbf{q}$. -/
theorem precedes_to_rare_of_not_rare_of_isChain [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_q : IsChain (fun a b : RarePoset q ↦ a ≤ b) Set.univ)
    (hdeg_q : ¬ IsDegenerate q) {a r : α} (hr_rq : r ∈ rareLetters q)
    (ha_nrq : a ∉ rareLetters q) (har_p : Precedes p a r) :
    Precedes q a r := by
  classical
  by_contra har_nq
  obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset (p := q)
    (S := {(⟨r, hr_rq⟩ : RarePoset q)})
    (Set.subsingleton_singleton.isAntichain (fun a b : RarePoset q ↦ a ≤ b))
  have hrA : (⟨r, hr_rq⟩ : RarePoset q) ∈ A := hsubA (Set.mem_singleton _)
  have hq_val : q.realize (antichainVal q A) = .e12 := realize_antichainVal_eq_e12 hdeg_q hA
  have hva : antichainVal q A a = .e22 := by
    have h1 : ∀ hr : a ∈ rareLetters q, (⟨a, hr⟩ : RarePoset q) ∉ A :=
      fun hr _ ↦ ha_nrq hr
    have h2 : ¬ ∃ s ∈ A, Precedes q a s.1 := by
      rintro ⟨s, hsA, has⟩
      rcases q.wordSupport_nonempty with ⟨v, hv⟩
      have hr_v : r ∈ v.toList := FreeSemigroup.mem_vars.mp
        (rareLetters_subset_vars_of_isChain hchain_q (sigmaLe_of_mem_wordSupport hv) hr_rq)
      have hs_v : s.1 ∈ v.toList := FreeSemigroup.mem_vars.mp
        (rareLetters_subset_vars_of_isChain hchain_q (sigmaLe_of_mem_wordSupport hv) s.2)
      rcases List.append_of_mem hr_v with ⟨l₁, l₂, hv_eq⟩
      rw [hv_eq, List.mem_append, List.mem_cons] at hs_v
      rcases hs_v with hs1 | hs_eq | hs2
      · rcases List.append_of_mem hs1 with ⟨t₁, t₂, hl1⟩
        exact har_nq (precedes_trans has (Or.inr ⟨v, sigmaLe_of_mem_wordSupport hv,
          t₁, t₂, l₂, by simp [hv_eq, hl1, List.append_assoc]⟩))
      · exact har_nq (hs_eq ▸ has)
      · rcases List.append_of_mem hs2 with ⟨t₁, t₂, hl2⟩
        let rq : RarePoset q := ⟨r, hr_rq⟩
        have hrs_le : rq ≤ s :=
          Or.inr ⟨v, sigmaLe_of_mem_wordSupport hv, l₁, t₁, t₂,
            by simp [rq, hv_eq, hl2, List.append_assoc]⟩
        have hrs_eq : rq = s := by
          by_contra hne
          exact hA.1 hrA hsA hne hrs_le
        have hrs_val : r = s.1 := congrArg Subtype.val hrs_eq
        exact har_nq (hrs_val ▸ has)
    simp [antichainVal_def, h1, h2]
  rcases har_p with rfl | ⟨w₁, hw₁, hocc₁⟩
  · exact har_nq (precedes_refl q _)
  · have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e22_e12 w₁
      (antichainVal q A) hocc₁ hva (antichainVal_eq_e12_of_mem hrA)
    have hp_le := satisfies_of_sigmaLe_brandtB0 hw₁ (antichainVal q A)
    rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hp_le
    have heq := h (antichainVal q A)
    rw [hq_val, ← hp_le] at heq
    cases heq

/-- Deleting a non-rare middle factor `m` between nonempty `l` and `r` in a word `w_base ≥_Σ q`. -/
theorem del_mid_of_no_rare [DecidableEq α] {q : addIdempSemiring.Term α}
    (w_base : FreeSemigroup α) (hw_b : SigmaLe q w_base.toTerm)
    (l m r : List α) (hl : l ≠ []) (hr : r ≠ [])
    (h_eq : w_base.toList = l ++ m ++ r) (hm_no : ∀ a ∈ m, ¬ IsRare q a) :
    SigmaLe q (FreeSemigroup.ofList (l ++ r)
      (List.append_ne_nil_of_left_ne_nil hl r)).toTerm := by
  have hsq := squaring_lemma l m r (by simp [hl]) (by simp [hl])
    (by have heq : FreeSemigroup.ofList (l ++ m ++ r) (by simp [hl]) = w_base :=
          FreeSemigroup.toList_injective (by simp [h_eq, List.append_assoc])
        rw [heq]; exact hw_b)
    hm_no
  exact sigmaLe_trans hsq (sigmaLe_sqList_infix l m r hl hr)

/-- First occurrence in `l` of an element of `S : Finset α`. -/
theorem exists_first_in_rare (S : Finset α) :
    ∀ l : List α, (∃ r ∈ l, r ∈ S) →
      ∃ a b c, l = a ++ [b] ++ c ∧ b ∈ S ∧ ∀ r ∈ a, r ∉ S
  | [], ⟨_, h, _⟩ => by simp at h
  | hd :: tl, ⟨r, hr, hrr⟩ => by
    by_cases hhd : hd ∈ S
    · exact ⟨[], hd, tl, rfl, hhd, by simp⟩
    · rcases List.mem_cons.mp hr with rfl | hrtl
      · exact (hhd hrr).elim
      · rcases exists_first_in_rare S tl ⟨r, hrtl, hrr⟩ with ⟨a, b, c, rfl, hb, ha⟩
        refine ⟨hd :: a, b, c, rfl, hb, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hza
        · exact hhd
        · exact ha z hza

/-- Last occurrence in `l` of an element of `S : Finset α`. -/
theorem exists_last_in_rare (S : Finset α)
    (l : List α) (hex : ∃ r ∈ l, r ∈ S) :
    ∃ a b c, l = a ++ [b] ++ c ∧ b ∈ S ∧ ∀ r ∈ c, r ∉ S := by
  have hex_rev : ∃ r ∈ l.reverse, r ∈ S := by
    rcases hex with ⟨r, hr, hrr⟩; exact ⟨r, List.mem_reverse.mpr hr, hrr⟩
  rcases exists_first_in_rare S l.reverse hex_rev with ⟨a, b, c, hr_eq, hb, ha⟩
  refine ⟨c.reverse, b, a.reverse, ?_, hb, fun r hr ↦ ha r (List.mem_reverse.mp hr)⟩
  have hrev := congrArg List.reverse hr_eq
  simpa [List.append_assoc] using hrev

end PrecedenceHelpers

end Papers.arxiv_2305_17466
