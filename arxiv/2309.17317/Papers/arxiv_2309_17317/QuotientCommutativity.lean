module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Groups $\Gamma_n^4$:
   algebraic properties", arXiv:2309.17317, https://arxiv.org/abs/2309.17317v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17317.EquivalenceAndCentral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Quotient Commutativity, Lemmas `\ref{codi}`--`\ref{coal}`, and $H = (\Gamma_n^4)'$

This module develops the second half of Section 2 of O. G. Styrt, *Groups $\Gamma_n^4$:
algebraic properties* (`arXiv:2309.17317`):

* the commutator formula for $[S_P, S_Q]$ when $P, Q \in C_{[n]}^4$ are distinct;
* Lemma `\ref{codi}` (`commute_quotHom_of_ne`): in $\Gamma_n^4 / H$ ($n \ge 7$),
  $[\ol{S}_P, \ol{S}_Q] = \{e\}$ whenever $P \neq Q$;
* Lemma `\ref{coal}` (`commute_quotHom_of_mem_genSet`): all elements $\ol{s} \in \Gamma_n^4 / H$
  ($s \in S$) pairwise commute;
* commutativity of $\Gamma_n^4 / H$, the identity $(\Gamma_n^4)' = H$, and centrality of
  $(\Gamma_n^4)'$ (`commutator_eq_centralCommSubgroup`, `commutator_le_center`).

## Main declarations

* `Papers.arxiv_2309_17317.quotHom`: the quotient homomorphism $\Gamma_n^4 \to \Gamma_n^4 / H$.
* `Papers.arxiv_2309_17317.commutatorSet_genSetOf_of_card_inter_le_two` and
  `Papers.arxiv_2309_17317.commutatorSet_genSetOf_of_card_inter_eq_three`: the $[S_P, S_Q]$
  formulas.
* `Papers.arxiv_2309_17317.commute_quotHom_of_ne`: Lemma `\ref{codi}`.
* `Papers.arxiv_2309_17317.commute_quotHom_of_mem_genSet`: Lemma `\ref{coal}`.
* `Papers.arxiv_2309_17317.commutator_eq_centralCommSubgroup`: $H = (\Gamma_n^4)'$.
* `Papers.arxiv_2309_17317.commutator_le_center`: $(\Gamma_n^4)' \le Z(\Gamma_n^4)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.17317`), Section 2,
lines 394--426 (`\label{codi}`, and $H = (\Gamma_n^4)'$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_17317

open scoped commutatorElement

/-! ### 1. Commutator Formula $[S_P, S_Q]$ and Lemma `\ref{codi}` -/

private lemma genSetOf_nonempty {n : ℕ} {P : Finset (Fin n)} (hP : P.card = 4) :
    (genSetOf n P).Nonempty := by
  let e : Fin 4 ↪o Fin n := P.orderEmbOfFin hP
  let s := gen (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  refine ⟨s, ?_⟩
  have hsupp : ({e 0, e 1, e 2, e 3} : Finset (Fin n)) = P := by
    have hr := Finset.range_orderEmbOfFin P hP
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem P hP _
    · intro hx
      have hx' : x ∈ Set.range e := by rw [hr]; exact Finset.mem_coe.mpr hx
      obtain ⟨u, rfl⟩ := hx'
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rw [← hsupp]
  exact gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _

private lemma card_inter_lt_four_of_ne {n : ℕ} {P Q : Finset (Fin n)} (hP : P.card = 4)
    (hQ : Q.card = 4) (hPQ : P ≠ Q) : (P ∩ Q).card ≤ 3 := by
  have hle : (P ∩ Q).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans hP.le
  by_contra hlt
  have h4 : (P ∩ Q).card = 4 := by omega
  have hPeq : P ∩ Q = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hQeq : P ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hPQ (hPeq.symm.trans hQeq)

/-- If `n ≥ 6` and `P, Q ⊆ Fin n` are 4-element subsets whose intersection has size `3`, then any
`s₁ ∈ genSetOf n P` and `s₂ ∈ genSetOf n Q` satisfy `⁅s₁, s₂⁆ = commElem hn (P ∩ Q) hPQ`. -/
theorem commutator_eq_commElem_of_card_inter_eq_three {n : ℕ} (hn : 6 ≤ n)
    {P Q : Finset (Fin n)} (hP : P.card = 4) (hQ : Q.card = 4) (hPQ : (P ∩ Q).card = 3)
    {s₁ s₂ : Gamma4 n} (hs₁ : s₁ ∈ genSetOf n P) (hs₂ : s₂ ∈ genSetOf n Q) :
    ⁅s₁, s₂⁆ = commElem hn (P ∩ Q) hPQ := by
  have hKP : P ∩ Q ⊆ P := Finset.inter_subset_left
  have hKQ : P ∩ Q ⊆ Q := Finset.inter_subset_right
  have hPK : (P \ (P ∩ Q)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hKP, hP, hPQ]
  have hQK : (Q \ (P ∩ Q)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hKQ, hQ, hPQ]
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hPK
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hQK
  have hi_mem : i ∈ P \ (P ∩ Q) := hi_eq ▸ Finset.mem_singleton_self i
  have hj_mem : j ∈ Q \ (P ∩ Q) := hj_eq ▸ Finset.mem_singleton_self j
  have hiP : i ∈ P := (Finset.mem_sdiff.mp hi_mem).1
  have hiK : i ∉ P ∩ Q := (Finset.mem_sdiff.mp hi_mem).2
  have hjQ : j ∈ Q := (Finset.mem_sdiff.mp hj_mem).1
  have hjK : j ∉ P ∩ Q := (Finset.mem_sdiff.mp hj_mem).2
  have hij : i ≠ j := by
    rintro rfl
    exact hiK (Finset.mem_inter.mpr ⟨hiP, hjQ⟩)
  have hP_eq : P = insert i (P ∩ Q) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxP
      by_cases hxK : x ∈ P ∩ Q
      · exact Or.inr hxK
      · have hx : x ∈ P \ (P ∩ Q) := Finset.mem_sdiff.mpr ⟨hxP, hxK⟩
        rw [hi_eq, Finset.mem_singleton] at hx
        exact Or.inl hx
    · rintro (rfl | hxK)
      · exact hiP
      · exact hKP hxK
  have hQ_eq : Q = insert j (P ∩ Q) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxQ
      by_cases hxK : x ∈ P ∩ Q
      · exact Or.inr hxK
      · have hx : x ∈ Q \ (P ∩ Q) := Finset.mem_sdiff.mpr ⟨hxQ, hxK⟩
        rw [hj_eq, Finset.mem_singleton] at hx
        exact Or.inl hx
    · rintro (rfl | hxK)
      · exact hjQ
      · exact hKQ hxK
  rw [hP_eq] at hs₁
  rw [hQ_eq] at hs₂
  exact commElem_eq_commutator hn hPQ hiK hjK hij hs₁ hs₂

/-- When `P, Q ⊆ Fin n` have cardinality `4` and `(P ∩ Q).card ≤ 2`, the commutator set
`{⁅s₁, s₂⁆ | s₁ ∈ S_P, s₂ ∈ S_Q}` equals `{1}`. -/
theorem commutatorSet_genSetOf_of_card_inter_le_two {n : ℕ} {P Q : Finset (Fin n)}
    (hP : P.card = 4) (hQ : Q.card = 4) (hPQ : (P ∩ Q).card ≤ 2) :
    {z : Gamma4 n | ∃ s₁ ∈ genSetOf n P, ∃ s₂ ∈ genSetOf n Q, ⁅s₁, s₂⁆ = z} = {1} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact commutator_eq_one_of_card_inter_le_two hs₁ hs₂ hPQ
  · rintro rfl
    obtain ⟨s₁, hs₁⟩ := genSetOf_nonempty hP
    obtain ⟨s₂, hs₂⟩ := genSetOf_nonempty hQ
    exact ⟨s₁, hs₁, s₂, hs₂, commutator_eq_one_of_card_inter_le_two hs₁ hs₂ hPQ⟩

/-- When `n ≥ 6` and `P, Q ⊆ Fin n` have cardinality `4` with `(P ∩ Q).card = 3`, the commutator
set `{⁅s₁, s₂⁆ | s₁ ∈ S_P, s₂ ∈ S_Q}` equals `{commElem hn (P ∩ Q) hPQ}`. -/
theorem commutatorSet_genSetOf_of_card_inter_eq_three {n : ℕ} (hn : 6 ≤ n)
    {P Q : Finset (Fin n)} (hP : P.card = 4) (hQ : Q.card = 4) (hPQ : (P ∩ Q).card = 3) :
    {z : Gamma4 n | ∃ s₁ ∈ genSetOf n P, ∃ s₂ ∈ genSetOf n Q, ⁅s₁, s₂⁆ = z} =
      {commElem hn (P ∩ Q) hPQ} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact commutator_eq_commElem_of_card_inter_eq_three hn hP hQ hPQ hs₁ hs₂
  · rintro rfl
    obtain ⟨s₁, hs₁⟩ := genSetOf_nonempty hP
    obtain ⟨s₂, hs₂⟩ := genSetOf_nonempty hQ
    exact ⟨s₁, hs₁, s₂, hs₂, commutator_eq_commElem_of_card_inter_eq_three hn hP hQ hPQ hs₁ hs₂⟩

/-- For `n ≥ 6` and distinct 4-element subsets `P ≠ Q`, every commutator `⁅s₁, s₂⁆` with
`s₁ ∈ genSetOf n P` and `s₂ ∈ genSetOf n Q` belongs to `centralCommSubgroup n hn`. -/
theorem commutator_mem_centralCommSubgroup_of_ne {n : ℕ} (hn : 6 ≤ n)
    {P Q : Finset (Fin n)} (hP : P.card = 4) (hQ : Q.card = 4) (hPQ : P ≠ Q)
    {s₁ s₂ : Gamma4 n} (hs₁ : s₁ ∈ genSetOf n P) (hs₂ : s₂ ∈ genSetOf n Q) :
    ⁅s₁, s₂⁆ ∈ centralCommSubgroup n hn := by
  have hle : (P ∩ Q).card ≤ 3 := card_inter_lt_four_of_ne hP hQ hPQ
  by_cases h2 : (P ∩ Q).card ≤ 2
  · rw [commutator_eq_one_of_card_inter_le_two hs₁ hs₂ h2]
    exact one_mem _
  · have h3 : (P ∩ Q).card = 3 := by omega
    rw [commutator_eq_commElem_of_card_inter_eq_three hn hP hQ h3 hs₁ hs₂]
    exact commElem_mem_centralCommSubgroup hn (P ∩ Q) h3

/-- Scoped normality of `centralCommSubgroup n hn` under `[Fact (7 ≤ n)]`. -/
scoped instance instNormalCentralCommSubgroup (n : ℕ) {hn : 6 ≤ n} [hn7 : Fact (7 ≤ n)] :
    (centralCommSubgroup n hn).Normal :=
  centralCommSubgroup_normal hn7.out

/-- The canonical quotient homomorphism `π : Γ_n^4 →* Γ_n^4 / H` for `n ≥ 7`. -/
noncomputable def quotHom (n : ℕ) [Fact (7 ≤ n)] :
    Gamma4 n →* Gamma4 n ⧸ centralCommSubgroup n (Nat.le_of_succ_le Fact.out) :=
  QuotientGroup.mk' (centralCommSubgroup n (Nat.le_of_succ_le Fact.out))

/-- Definitional unfolding of `quotHom`. -/
theorem quotHom_def (n : ℕ) [Fact (7 ≤ n)] :
    quotHom n = QuotientGroup.mk' (centralCommSubgroup n (Nat.le_of_succ_le Fact.out)) := by
  unfold quotHom; rfl

/-- The quotient homomorphism `quotHom n` is surjective. -/
theorem quotHom_surjective (n : ℕ) [Fact (7 ≤ n)] : Function.Surjective (quotHom n) := by
  rw [quotHom_def]
  exact QuotientGroup.mk'_surjective _

/-- For `n ≥ 7` and distinct 4-element subsets `P ≠ Q`, `quotHom n s₁` and `quotHom n s₂`
commute for all `s₁ ∈ genSetOf n P` and `s₂ ∈ genSetOf n Q`. -/
theorem commute_quotHom_of_ne (n : ℕ) [hn : Fact (7 ≤ n)]
    {P Q : Finset (Fin n)} (hP : P.card = 4) (hQ : Q.card = 4) (hPQ : P ≠ Q)
    {s₁ s₂ : Gamma4 n} (hs₁ : s₁ ∈ genSetOf n P) (hs₂ : s₂ ∈ genSetOf n Q) :
    Commute (quotHom n s₁) (quotHom n s₂) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, quotHom_def,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact commutator_mem_centralCommSubgroup_of_ne (Nat.le_of_succ_le hn.out) hP hQ hPQ hs₁ hs₂

/-- In `Γ_n^4 / H` (`n ≥ 7`), `[π(S_P), π(S_Q)] = {1}` whenever `P ≠ Q` are 4-element
subsets of `Fin n`. -/
theorem commutatorSet_quotHom_genSetOf_of_ne (n : ℕ) [Fact (7 ≤ n)]
    {P Q : Finset (Fin n)} (hP : P.card = 4) (hQ : Q.card = 4) (hPQ : P ≠ Q) :
    {z : Gamma4 n ⧸ centralCommSubgroup n (Nat.le_of_succ_le Fact.out) |
      ∃ s₁ ∈ genSetOf n P, ∃ s₂ ∈ genSetOf n Q, ⁅quotHom n s₁, quotHom n s₂⁆ = z} = {1} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact (commute_quotHom_of_ne n hP hQ hPQ hs₁ hs₂).commutator_eq
  · rintro rfl
    obtain ⟨s₁, hs₁⟩ := genSetOf_nonempty hP
    obtain ⟨s₂, hs₂⟩ := genSetOf_nonempty hQ
    exact ⟨s₁, hs₁, s₂, hs₂, (commute_quotHom_of_ne n hP hQ hPQ hs₁ hs₂).commutator_eq⟩

/-! ### 2. Pairwise Commutativity in $\Gamma_n^4 / H$ (Lemma `\ref{coal}`) -/

private lemma gen_eq_pentagon_tail {n : ℕ} (k₁ k₂ k₃ k₄ k₅ : Fin n)
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₁₄ : k₁ ≠ k₄) (h₁₅ : k₁ ≠ k₅)
    (h₂₃ : k₂ ≠ k₃) (h₂₄ : k₂ ≠ k₄) (h₂₅ : k₂ ≠ k₅)
    (h₃₄ : k₃ ≠ k₄) (h₃₅ : k₃ ≠ k₅) (h₄₅ : k₄ ≠ k₅) :
    gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄ =
      gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm *
        gen k₅ k₃ k₁ k₄ h₃₅.symm h₁₅.symm h₄₅.symm h₁₃.symm h₃₄ h₁₄ *
        gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm *
        gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃ := by
  have hp := pentagon_cycle k₁ k₂ k₃ k₄ k₅ h₁₂ h₁₃ h₁₄ h₁₅ h₂₃ h₂₄ h₂₅ h₃₄ h₃₅ h₄₅
  have h2 : gen k₂ k₄ k₃ k₅ h₂₄ h₂₃ h₂₅ h₃₄.symm h₄₅ h₃₅ =
      gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm := by
    rw [gen_symm_swap k₂ k₄ k₃ k₅, gen_symm_left k₄ k₂ k₅ k₃]
  have h3 : gen k₃ k₅ k₄ k₁ h₃₅ h₃₄ h₁₃.symm h₄₅.symm h₁₅.symm h₁₄.symm =
      gen k₅ k₃ k₁ k₄ h₃₅.symm h₁₅.symm h₄₅.symm h₁₃.symm h₃₄ h₁₄ := by
    rw [gen_symm_swap k₃ k₅ k₄ k₁]
  have h4 : gen k₄ k₁ k₅ k₂ h₁₄.symm h₄₅ h₂₄.symm h₁₅ h₁₂ h₂₅.symm =
      gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm := by
    rw [gen_symm_left k₄ k₁ k₅ k₂]
  rw [h2, h3, h4] at hp
  let A := gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄
  let tail := gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm *
    gen k₅ k₃ k₁ k₄ h₃₅.symm h₁₅.symm h₄₅.symm h₁₃.symm h₃₄ h₁₄ *
    gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm *
    gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃
  have hp' : A * tail = 1 := by
    simpa only [A, tail, mul_assoc] using hp
  have hA2 : A * A = 1 := gen_mul_self _ _ _ _ _ _ _ _ _ _
  calc
    A = A * 1 := (mul_one A).symm
    _ = A * (A * tail) := by rw [hp']
    _ = (A * A) * tail := by simp only [mul_assoc]
    _ = 1 * tail := by rw [hA2]
    _ = tail := one_mul tail

private lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or,
    hab, hac, had, hbc, hbd, hcd, not_false_eq_true, and_self,
    Finset.card_insert_of_notMem, Finset.card_singleton]

private lemma commute_quotHom_gen_of_missing {n : ℕ} [Fact (7 ≤ n)]
    {P₁ P₂ : Finset (Fin n)} (hP₁ : P₁.card = 4) (hP₂ : P₂.card = 4)
    (x : Fin n) (hx₁ : x ∉ P₁) (hx₂ : x ∈ P₂)
    {s₁ s₂ : Gamma4 n} (hs₁ : s₁ ∈ genSetOf n P₁) (hs₂ : s₂ ∈ genSetOf n P₂) :
    Commute (quotHom n s₁) (quotHom n s₂) :=
  commute_quotHom_of_ne n hP₁ hP₂ (fun h ↦ hx₁ (h ▸ hx₂)) hs₁ hs₂

private lemma quotHom_gen_mul_swap_eq {n : ℕ} [Fact (7 ≤ n)]
    (k₁ k₂ k₃ k₄ k₅ : Fin n)
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₁₄ : k₁ ≠ k₄) (h₁₅ : k₁ ≠ k₅)
    (h₂₃ : k₂ ≠ k₃) (h₂₄ : k₂ ≠ k₄) (h₂₅ : k₂ ≠ k₅)
    (h₃₄ : k₃ ≠ k₄) (h₃₅ : k₃ ≠ k₅) (h₄₅ : k₄ ≠ k₅) :
    quotHom n (gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄) *
        quotHom n (gen k₁ k₃ k₄ k₂ h₁₃ h₁₄ h₁₂ h₃₄ h₂₃.symm h₂₄.symm) =
      quotHom n (gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm) *
        quotHom n (gen k₅ k₃ k₂ k₄ h₃₅.symm h₂₅.symm h₄₅.symm h₂₃.symm h₃₄ h₂₄) *
        quotHom n (gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm) *
        quotHom n (gen k₅ k₁ k₂ k₄ h₁₅.symm h₂₅.symm h₄₅.symm h₁₂ h₁₄ h₂₄) := by
  let π := quotHom n
  have heq1 := congrArg π (gen_eq_pentagon_tail k₁ k₂ k₃ k₄ k₅
    h₁₂ h₁₃ h₁₄ h₁₅ h₂₃ h₂₄ h₂₅ h₃₄ h₃₅ h₄₅)
  have heq2 := congrArg π (gen_eq_pentagon_tail k₁ k₄ k₃ k₂ k₅
    h₁₄ h₁₃ h₁₂ h₁₅ h₃₄.symm h₂₄.symm h₄₅ h₂₃.symm h₃₅ h₂₅)
  simp only [map_mul] at heq1 heq2
  have hs12 : gen k₅ k₄ k₂ k₃ h₄₅.symm h₂₅.symm h₃₅.symm h₂₄.symm h₃₄.symm h₂₃ =
      gen k₅ k₃ k₂ k₄ h₃₅.symm h₂₅.symm h₄₅.symm h₂₃.symm h₃₄ h₂₄ :=
    gen_symm_right _ _ _ _ _ _ _ _ _ _
  have hs41 : gen k₅ k₃ k₁ k₂ h₃₅.symm h₁₅.symm h₂₅.symm h₁₃.symm h₂₃.symm h₁₂ =
      gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃ :=
    gen_symm_right _ _ _ _ _ _ _ _ _ _
  have hs21 : gen k₅ k₄ k₁ k₃ h₄₅.symm h₁₅.symm h₃₅.symm h₁₄.symm h₃₄.symm h₁₃ =
      gen k₅ k₃ k₁ k₄ h₃₅.symm h₁₅.symm h₄₅.symm h₁₃.symm h₃₄ h₁₄ :=
    gen_symm_right _ _ _ _ _ _ _ _ _ _
  rw [hs12, hs41, hs21] at heq2
  let r₁₄ := π (gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm)
  let r₂₁ := π (gen k₅ k₃ k₁ k₄ h₃₅.symm h₁₅.symm h₄₅.symm h₁₃.symm h₃₄ h₁₄)
  let r₃₄ := π (gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm)
  let r₄₁ := π (gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃)
  let r₁₂ := π (gen k₅ k₃ k₂ k₄ h₃₅.symm h₂₅.symm h₄₅.symm h₂₃.symm h₃₄ h₂₄)
  let r₃₂ := π (gen k₅ k₁ k₂ k₄ h₁₅.symm h₂₅.symm h₄₅.symm h₁₂ h₁₄ h₂₄)
  have hQ₁₄ : ({k₅, k₂, k₄, k₃} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm
  have hQ₁₂ : ({k₅, k₃, k₂, k₄} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₃₅.symm h₂₅.symm h₄₅.symm h₂₃.symm h₃₄ h₂₄
  have hQ₂₁ : ({k₅, k₃, k₁, k₄} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₃₅.symm h₁₅.symm h₄₅.symm h₁₃.symm h₃₄ h₁₄
  have hQ₃₄ : ({k₅, k₁, k₄, k₂} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm
  have hQ₃₂ : ({k₅, k₁, k₂, k₄} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₁₅.symm h₂₅.symm h₄₅.symm h₁₂ h₁₄ h₂₄
  have hQ₄₁ : ({k₅, k₂, k₁, k₃} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₂₅.symm h₁₅.symm h₃₅.symm h₁₂.symm h₂₃ h₁₃
  have hk4_not41 : k₄ ∉ ({k₅, k₂, k₁, k₃} : Finset (Fin n)) := by
    simp [h₄₅, h₂₄.symm, h₁₄.symm, h₃₄.symm]
  have hk2_not21 : k₂ ∉ ({k₅, k₃, k₁, k₄} : Finset (Fin n)) := by
    simp [h₂₅, h₂₃, h₁₂.symm, h₂₄]
  have hk3_not34 : k₃ ∉ ({k₅, k₁, k₄, k₂} : Finset (Fin n)) := by
    simp [h₃₅, h₁₃.symm, h₃₄, h₂₃.symm]
  have hc41_12 : Commute r₄₁ r₁₂ :=
    commute_quotHom_gen_of_missing hQ₄₁ hQ₁₂ k₄ hk4_not41 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc21_34 : Commute r₂₁ r₃₄ :=
    commute_quotHom_gen_of_missing hQ₂₁ hQ₃₄ k₂ hk2_not21 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc21_12 : Commute r₂₁ r₁₂ :=
    commute_quotHom_gen_of_missing hQ₂₁ hQ₁₂ k₂ hk2_not21 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc21_32 : Commute r₂₁ r₃₂ :=
    commute_quotHom_gen_of_missing hQ₂₁ hQ₃₂ k₂ hk2_not21 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc34_12 : Commute r₃₄ r₁₂ :=
    commute_quotHom_gen_of_missing hQ₃₄ hQ₁₂ k₃ hk3_not34 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hr41_sq : r₄₁ * r₄₁ = 1 := by
    dsimp only [r₄₁, π]
    rw [← map_mul, gen_mul_self, map_one]
  have hr21_sq : r₂₁ * r₂₁ = 1 := by
    dsimp only [r₂₁, π]
    rw [← map_mul, gen_mul_self, map_one]
  change π _ * π _ = r₁₄ * r₁₂ * r₃₄ * r₃₂
  rw [heq1, heq2]
  change (r₁₄ * r₂₁ * r₃₄ * r₄₁) * (r₁₂ * r₄₁ * r₃₂ * r₂₁) = r₁₄ * r₁₂ * r₃₄ * r₃₂
  calc
    (r₁₄ * r₂₁ * r₃₄ * r₄₁) * (r₁₂ * r₄₁ * r₃₂ * r₂₁)
        = r₁₄ * r₂₁ * r₃₄ * (r₄₁ * r₁₂) * r₄₁ * r₃₂ * r₂₁ := by simp only [mul_assoc]
    _ = r₁₄ * r₂₁ * r₃₄ * (r₁₂ * r₄₁) * r₄₁ * r₃₂ * r₂₁ := by rw [hc41_12.eq]
    _ = r₁₄ * r₂₁ * r₃₄ * r₁₂ * (r₄₁ * r₄₁) * r₃₂ * r₂₁ := by simp only [mul_assoc]
    _ = r₁₄ * r₂₁ * r₃₄ * r₁₂ * r₃₂ * r₂₁ := by rw [hr41_sq, mul_one]
    _ = r₁₄ * ((r₂₁ * r₃₄) * r₁₂ * r₃₂ * r₂₁) := by simp only [mul_assoc]
    _ = r₁₄ * ((r₃₄ * r₂₁) * r₁₂ * r₃₂ * r₂₁) := by rw [hc21_34.eq]
    _ = r₁₄ * (r₃₄ * (r₂₁ * r₁₂) * r₃₂ * r₂₁) := by simp only [mul_assoc]
    _ = r₁₄ * (r₃₄ * (r₁₂ * r₂₁) * r₃₂ * r₂₁) := by rw [hc21_12.eq]
    _ = r₁₄ * (r₃₄ * r₁₂ * (r₂₁ * r₃₂) * r₂₁) := by simp only [mul_assoc]
    _ = r₁₄ * (r₃₄ * r₁₂ * (r₃₂ * r₂₁) * r₂₁) := by rw [hc21_32.eq]
    _ = r₁₄ * (r₃₄ * r₁₂ * r₃₂ * (r₂₁ * r₂₁)) := by simp only [mul_assoc]
    _ = r₁₄ * (r₃₄ * r₁₂) * r₃₂ := by rw [hr21_sq, mul_one]; simp only [mul_assoc]
    _ = r₁₄ * (r₁₂ * r₃₄) * r₃₂ := by rw [hc34_12.eq]
    _ = r₁₄ * r₁₂ * r₃₄ * r₃₂ := by simp only [mul_assoc]

private lemma commute_quotHom_gen_swap {n : ℕ} [hn : Fact (7 ≤ n)]
    (k₁ k₂ k₃ k₄ : Fin n)
    (h₁₂ : k₁ ≠ k₂) (h₁₃ : k₁ ≠ k₃) (h₁₄ : k₁ ≠ k₄)
    (h₂₃ : k₂ ≠ k₃) (h₂₄ : k₂ ≠ k₄) (h₃₄ : k₃ ≠ k₄) :
    Commute (quotHom n (gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄))
      (quotHom n (gen k₁ k₃ k₄ k₂ h₁₃ h₁₄ h₁₂ h₃₄ h₂₃.symm h₂₄.symm)) := by
  have h7 : 7 ≤ n := hn.out
  have hpos : 0 < (Finset.univ \ ({k₁, k₂, k₃, k₄} : Finset (Fin n))).card := by
    have hle : ({k₁, k₂, k₃, k₄} : Finset (Fin n)).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      refine (Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1)
    have hs := Finset.card_sdiff_add_card_inter Finset.univ ({k₁, k₂, k₃, k₄} : Finset (Fin n))
    have hinter : (Finset.univ ∩ ({k₁, k₂, k₃, k₄} : Finset (Fin n))).card ≤ 4 := by
      rw [Finset.univ_inter]
      exact hle
    rw [Finset.card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨k₅, hk₅⟩ := Finset.card_pos.mp hpos
  have hk₅_not : k₅ ∉ ({k₁, k₂, k₃, k₄} : Finset (Fin n)) := (Finset.mem_sdiff.mp hk₅).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₅_not
  rcases hk₅_not with ⟨h₅₁, h₅₂, h₅₃, h₅₄⟩
  have h₁₅ : k₁ ≠ k₅ := Ne.symm h₅₁
  have h₂₅ : k₂ ≠ k₅ := Ne.symm h₅₂
  have h₃₅ : k₃ ≠ k₅ := Ne.symm h₅₃
  have h₄₅ : k₄ ≠ k₅ := Ne.symm h₅₄
  let π := quotHom n
  have heqA := quotHom_gen_mul_swap_eq k₁ k₂ k₃ k₄ k₅
    h₁₂ h₁₃ h₁₄ h₁₅ h₂₃ h₂₄ h₂₅ h₃₄ h₃₅ h₄₅
  have heqB := quotHom_gen_mul_swap_eq k₃ k₂ k₁ k₄ k₅
    h₂₃.symm h₁₃.symm h₃₄ h₃₅ h₁₂.symm h₂₄ h₂₅ h₁₄ h₁₅ h₄₅
  have hs1 : gen k₃ k₁ k₂ k₄ h₁₃.symm h₂₃.symm h₃₄ h₁₂ h₁₄ h₂₄ =
      gen k₁ k₃ k₄ k₂ h₁₃ h₁₄ h₁₂ h₃₄ h₂₃.symm h₂₄.symm :=
    gen_symm_swap _ _ _ _ _ _ _ _ _ _
  have hs2 : gen k₃ k₁ k₄ k₂ h₁₃.symm h₃₄ h₂₃.symm h₁₄ h₁₂ h₂₄.symm =
      gen k₁ k₃ k₂ k₄ h₁₃ h₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄ :=
    gen_symm_swap _ _ _ _ _ _ _ _ _ _
  have hr1 : gen k₅ k₂ k₄ k₁ h₂₅.symm h₄₅.symm h₁₅.symm h₂₄ h₁₂.symm h₁₄.symm =
      gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm :=
    gen_symm_right _ _ _ _ _ _ _ _ _ _
  have hr3 : gen k₅ k₃ k₄ k₂ h₃₅.symm h₄₅.symm h₂₅.symm h₃₄ h₂₃.symm h₂₄.symm =
      gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm :=
    gen_symm_right _ _ _ _ _ _ _ _ _ _
  rw [hs1, hs2, hr1, hr3] at heqB
  let r₁₄ := π (gen k₅ k₂ k₄ k₃ h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm)
  let r₁₂ := π (gen k₅ k₃ k₂ k₄ h₃₅.symm h₂₅.symm h₄₅.symm h₂₃.symm h₃₄ h₂₄)
  let r₃₄ := π (gen k₅ k₁ k₄ k₂ h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm)
  let r₃₂ := π (gen k₅ k₁ k₂ k₄ h₁₅.symm h₂₅.symm h₄₅.symm h₁₂ h₁₄ h₂₄)
  have hQ₁₄ : ({k₅, k₂, k₄, k₃} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₂₅.symm h₄₅.symm h₃₅.symm h₂₄ h₂₃ h₃₄.symm
  have hQ₁₂ : ({k₅, k₃, k₂, k₄} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₃₅.symm h₂₅.symm h₄₅.symm h₂₃.symm h₃₄ h₂₄
  have hQ₃₄ : ({k₅, k₁, k₄, k₂} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₁₅.symm h₄₅.symm h₂₅.symm h₁₄ h₁₂ h₂₄.symm
  have hQ₃₂ : ({k₅, k₁, k₂, k₄} : Finset (Fin n)).card = 4 :=
    card_four_of_ne h₁₅.symm h₂₅.symm h₄₅.symm h₁₂ h₁₄ h₂₄
  have hk3_not34 : k₃ ∉ ({k₅, k₁, k₄, k₂} : Finset (Fin n)) := by
    simp [h₃₅, h₁₃.symm, h₃₄, h₂₃.symm]
  have hk3_not32 : k₃ ∉ ({k₅, k₁, k₂, k₄} : Finset (Fin n)) := by
    simp [h₃₅, h₁₃.symm, h₂₃.symm, h₃₄]
  have hc_34_14 : Commute r₃₄ r₁₄ :=
    commute_quotHom_gen_of_missing hQ₃₄ hQ₁₄ k₃ hk3_not34 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc_34_12 : Commute r₃₄ r₁₂ :=
    commute_quotHom_gen_of_missing hQ₃₄ hQ₁₂ k₃ hk3_not34 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc_32_14 : Commute r₃₂ r₁₄ :=
    commute_quotHom_gen_of_missing hQ₃₂ hQ₁₄ k₃ hk3_not32 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hc_32_12 : Commute r₃₂ r₁₂ :=
    commute_quotHom_gen_of_missing hQ₃₂ hQ₁₂ k₃ hk3_not32 (by simp)
      (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _) (gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _)
  have hcomm : r₃₄ * r₃₂ * r₁₄ * r₁₂ = r₁₄ * r₁₂ * r₃₄ * r₃₂ := by
    calc
      r₃₄ * r₃₂ * r₁₄ * r₁₂ = r₃₄ * (r₃₂ * r₁₄) * r₁₂ := by simp only [mul_assoc]
      _ = r₃₄ * (r₁₄ * r₃₂) * r₁₂ := by rw [hc_32_14.eq]
      _ = (r₃₄ * r₁₄) * (r₃₂ * r₁₂) := by simp only [mul_assoc]
      _ = (r₁₄ * r₃₄) * (r₁₂ * r₃₂) := by rw [hc_34_14.eq, hc_32_12.eq]
      _ = r₁₄ * (r₃₄ * r₁₂) * r₃₂ := by simp only [mul_assoc]
      _ = r₁₄ * (r₁₂ * r₃₄) * r₃₂ := by rw [hc_34_12.eq]
      _ = r₁₄ * r₁₂ * r₃₄ * r₃₂ := by simp only [mul_assoc]
  exact (heqA.trans hcomm.symm).trans heqB.symm

private lemma commute_quotHom_of_same_support {n : ℕ} [Fact (7 ≤ n)]
    {P : Finset (Fin n)} (hP : P.card = 4) {s₁ s₂ : Gamma4 n}
    (hs₁ : s₁ ∈ genSetOf n P) (hs₂ : s₂ ∈ genSetOf n P) :
    Commute (quotHom n s₁) (quotHom n s₂) := by
  let e : Fin 4 ↪o Fin n := P.orderEmbOfFin hP
  let u₀ := gen (e 0) (e 2) (e 1) (e 3) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  let u₁ := gen (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  let u₂ := gen (e 0) (e 1) (e 3) (e 2) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have classify {s : Gamma4 n} (hs : s ∈ genSetOf n P) : s = u₀ ∨ s = u₁ ∨ s = u₂ := by
    rw [mem_genSetOf_iff] at hs
    obtain ⟨g, hsupp, rfl⟩ := hs
    have hmem (x : Fin n) (hx : x ∈ P) : ∃ u : Fin 4, e u = x := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (h := hP)] at hx
      exact hx
    obtain ⟨a, ha⟩ := hmem g.i (hsupp ▸ by rw [Gamma4Gen.support_def]; simp)
    obtain ⟨b, hb⟩ := hmem g.j (hsupp ▸ by rw [Gamma4Gen.support_def]; simp)
    obtain ⟨c, hc⟩ := hmem g.k (hsupp ▸ by rw [Gamma4Gen.support_def]; simp)
    obtain ⟨d, hd⟩ := hmem g.l (hsupp ▸ by rw [Gamma4Gen.support_def]; simp)
    have hab : a ≠ b := fun h ↦ g.hij (by rw [← ha, ← hb, h])
    have hac : a ≠ c := fun h ↦ g.hik (by rw [← ha, ← hc, h])
    have had : a ≠ d := fun h ↦ g.hil (by rw [← ha, ← hd, h])
    have hbc : b ≠ c := fun h ↦ g.hjk (by rw [← hb, ← hc, h])
    have hbd : b ≠ d := fun h ↦ g.hjl (by rw [← hb, ← hd, h])
    have hcd : c ≠ d := fun h ↦ g.hkl (by rw [← hc, ← hd, h])
    have hgen : (PresentedGroup.of g : Gamma4 n) =
        gen (e a) (e b) (e c) (e d)
          (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had)
          (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd) := by
      simp only [gen_def, ha, hb, hc, hd]
    rw [hgen]
    have of_zero (x y z : Fin 4) (h0x : 0 ≠ x) (h0y : 0 ≠ y) (h0z : 0 ≠ z)
        (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
        gen (e 0) (e x) (e y) (e z)
          (e.injective.ne h0x) (e.injective.ne h0y) (e.injective.ne h0z)
          (e.injective.ne hxy) (e.injective.ne hxz) (e.injective.ne hyz) = u₀ ∨
        gen (e 0) (e x) (e y) (e z)
          (e.injective.ne h0x) (e.injective.ne h0y) (e.injective.ne h0z)
          (e.injective.ne hxy) (e.injective.ne hxz) (e.injective.ne hyz) = u₁ ∨
        gen (e 0) (e x) (e y) (e z)
          (e.injective.ne h0x) (e.injective.ne h0y) (e.injective.ne h0z)
          (e.injective.ne hxy) (e.injective.ne hxz) (e.injective.ne hyz) = u₂ := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> try contradiction
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (gen_symm_right _ _ _ _ _ _ _ _ _ _))
      · exact Or.inl (gen_symm_right _ _ _ _ _ _ _ _ _ _)
      · exact Or.inr (Or.inl (gen_symm_right _ _ _ _ _ _ _ _ _ _))
    have h0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
      simp only [Fin.ext_iff, Fin.val_zero]
      have := Fin.val_ne_of_ne hab
      have := Fin.val_ne_of_ne hac
      have := Fin.val_ne_of_ne had
      have := Fin.val_ne_of_ne hbc
      have := Fin.val_ne_of_ne hbd
      have := Fin.val_ne_of_ne hcd
      omega
    rcases h0 with rfl | rfl | rfl | rfl
    · exact of_zero b c d hab hac had hbc hbd hcd
    · rw [gen_symm_swap]
      exact of_zero a d c hab.symm hbd hbc had hac hcd.symm
    · rw [gen_symm_left]
      exact of_zero b a d hbc.symm hac.symm hcd hab.symm hbd had
    · rw [gen_symm_swap, gen_symm_left]
      exact of_zero a b c had.symm hbd.symm hcd.symm hab hac hbc
  have hc01 : Commute (quotHom n u₀) (quotHom n u₁) := by
    have hu₀ : u₀ = gen (e 0) (e 3) (e 1) (e 2) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) :=
      gen_symm_right _ _ _ _ _ _ _ _ _ _
    have hu₁ : u₁ = gen (e 0) (e 3) (e 2) (e 1) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) :=
      gen_symm_right _ _ _ _ _ _ _ _ _ _
    rw [hu₀, hu₁]
    exact commute_quotHom_gen_swap (e 0) (e 1) (e 3) (e 2)
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hc02 : Commute (quotHom n u₀) (quotHom n u₂) := by
    have hu₂ : u₂ = gen (e 0) (e 2) (e 3) (e 1) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) :=
      gen_symm_right _ _ _ _ _ _ _ _ _ _
    rw [hu₂]
    exact commute_quotHom_gen_swap (e 0) (e 1) (e 2) (e 3)
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hc12 : Commute (quotHom n u₁) (quotHom n u₂) :=
    commute_quotHom_gen_swap (e 0) (e 2) (e 1) (e 3)
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  rcases classify hs₁ with rfl | rfl | rfl <;> rcases classify hs₂ with rfl | rfl | rfl
  · exact Commute.refl _
  · exact hc01
  · exact hc02
  · exact hc01.symm
  · exact Commute.refl _
  · exact hc12
  · exact hc02.symm
  · exact hc12.symm
  · exact Commute.refl _

/-- For `n ≥ 7`, all images `quotHom n s` (`s ∈ genSet n`) pairwise commute in `Γ_n^4 / H`. -/
theorem commute_quotHom_of_mem_genSet (n : ℕ) [Fact (7 ≤ n)]
    {s₁ s₂ : Gamma4 n} (hs₁ : s₁ ∈ genSet n) (hs₂ : s₂ ∈ genSet n) :
    Commute (quotHom n s₁) (quotHom n s₂) := by
  obtain ⟨P, hP_mem, hs₁P⟩ := exists_genSetOf_of_mem_genSet hs₁
  obtain ⟨Q, hQ_mem, hs₂Q⟩ := exists_genSetOf_of_mem_genSet hs₂
  have hP : P.card = 4 := (Finset.mem_powersetCard.mp hP_mem).2
  have hQ : Q.card = 4 := (Finset.mem_powersetCard.mp hQ_mem).2
  by_cases hPQ : P = Q
  · subst hPQ
    exact commute_quotHom_of_same_support hP hs₁P hs₂Q
  · exact commute_quotHom_of_ne n hP hQ hPQ hs₁P hs₂Q

/-! ### 3. Commutativity of $\Gamma_n^4 / H$ and $H = (\Gamma_n^4)'$ -/

/-- For `n ≥ 7`, the quotient group `Γ_n^4 / centralCommSubgroup n _` is commutative. -/
theorem isMulCommutative_quot_centralCommSubgroup (n : ℕ) [Fact (7 ≤ n)] :
    IsMulCommutative (Gamma4 n ⧸ centralCommSubgroup n (Nat.le_of_succ_le Fact.out)) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := quotHom_surjective n a
  obtain ⟨y, rfl⟩ := quotHom_surjective n b
  have hx : x ∈ Subgroup.closure (genSet n) := closure_genSet_eq_top n ▸ Subgroup.mem_top x
  have hy : y ∈ Subgroup.closure (genSet n) := closure_genSet_eq_top n ▸ Subgroup.mem_top y
  have hleft (s : Gamma4 n) (hs : s ∈ genSet n) (z : Gamma4 n)
      (hz : z ∈ Subgroup.closure (genSet n)) : Commute (quotHom n s) (quotHom n z) := by
    induction hz using Subgroup.closure_induction with
    | mem z hz => exact commute_quotHom_of_mem_genSet n hs hz
    | one => simpa only [map_one] using Commute.one_right _
    | mul z₁ z₂ _ _ ih₁ ih₂ => simpa only [map_mul] using ih₁.mul_right ih₂
    | inv z _ ih => simpa only [map_inv] using ih.inv_right
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact (hleft x hx y hy).eq
  | one => simp only [map_one, one_mul, mul_one]
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    change Commute (quotHom n (x₁ * x₂)) (quotHom n y)
    rw [map_mul]
    exact Commute.mul_left ih₁ ih₂
  | inv x _ ih =>
    change Commute (quotHom n x⁻¹) (quotHom n y)
    rw [map_inv]
    exact Commute.inv_left ih

/-- For `n ≥ 7`, the derived subgroup `(Γ_n^4)'` is contained in `centralCommSubgroup n hn`. -/
theorem commutator_le_centralCommSubgroup {n : ℕ} (hn : 7 ≤ n) :
    _root_.commutator (Gamma4 n) ≤ centralCommSubgroup n (by omega : 6 ≤ n) := by
  have : Fact (7 ≤ n) := ⟨hn⟩
  have hcomm := isMulCommutative_quot_centralCommSubgroup n
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm

/-- For `n ≥ 7`, the derived subgroup `(Γ_n^4)'` equals `centralCommSubgroup n hn`. -/
theorem commutator_eq_centralCommSubgroup {n : ℕ} (hn : 7 ≤ n) :
    _root_.commutator (Gamma4 n) = centralCommSubgroup n (by omega : 6 ≤ n) :=
  le_antisymm (commutator_le_centralCommSubgroup hn) (centralCommSubgroup_le_commutator _)

/-- For `n ≥ 7`, the derived subgroup `(Γ_n^4)'` is contained in the center of `Γ_n^4`. -/
theorem commutator_le_center {n : ℕ} (hn : 7 ≤ n) :
    _root_.commutator (Gamma4 n) ≤ Subgroup.center (Gamma4 n) := by
  rw [commutator_eq_centralCommSubgroup hn]
  exact centralCommSubgroup_le_center hn

/-- For any `n`, the abelianization `Γ_n^4 ⧸ (Γ_n^4)'` admits a finite generating set of
cardinality at most `3 * n.choose 4` consisting of involutions. -/
theorem exists_finset_quotCommutator_card_le (n : ℕ) :
    ∃ B : Finset (Gamma4 n ⧸ _root_.commutator (Gamma4 n)),
      B.card ≤ 3 * n.choose 4 ∧
      Subgroup.closure (B : Set (Gamma4 n ⧸ _root_.commutator (Gamma4 n))) = ⊤ ∧
      ∀ x ∈ B, x * x = 1 := by
  classical
  obtain ⟨S₀, hS₀_sub, hS₀_gen, hS₀_card⟩ := exists_finset_genSet_card_le n
  let π : Gamma4 n →* Gamma4 n ⧸ _root_.commutator (Gamma4 n) :=
    QuotientGroup.mk' (_root_.commutator (Gamma4 n))
  refine ⟨S₀.image π, Finset.card_image_le.trans hS₀_card, ?_, ?_⟩
  · have himg : ((S₀.image π : Finset _) : Set (Gamma4 n ⧸ _root_.commutator (Gamma4 n))) =
        π '' (S₀ : Set (Gamma4 n)) := by
      simp [Finset.coe_image]
    rw [himg, ← MonoidHom.map_closure, hS₀_gen, Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [← map_mul, genSet_mul_self (hS₀_sub hs), map_one]

end Papers.arxiv_2309_17317
