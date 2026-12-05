module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James D. Currie, Narad Rampersad, "A small
   morphism giving Abelian repetition threshold less than 2", arXiv:2312.16665v1,
   https://arxiv.org/abs/2312.16665v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16665.Morphism

import Mathlib.Tactic.Linarith

/-!
# Preimages and Anagrams for the Currie–Rampersad Morphism (`arXiv:2312.16665v1`)

Formalizes Section 3 (`Preimages and anagrams`) of James D. Currie and Narad Rampersad,
*"A small morphism giving Abelian repetition threshold less than 2"*
(`main.tex`, `arXiv:2312.16665v1`):

1. **Optional boundary blocks (`optCrSubst`)** and boundary count inequalities `|s_i p_i|_k ≤ 10`
   together with length-difference bounds `|Δ| ≤ 1` for anagram factors
   `X_i = s_i f(x_i) p_i`.
2. **Single-excess boundary forcing**: if `|x_1|_k ≥ |x_2|_k + 1`, then `a_2 = k` or `b_2 = k`,
   leaving at most two letters where `x_1` exceeds `x_2`.
3. **Double-excess boundary forcing**: if `|x_1|_k ≥ |x_2|_k + 2`, then `|x_1| = |x_2|`,
   `a_2 = b_2 = k`, `|s_2 p_2| ≥ 18`, and `a_1 x_1 b_1 ~ a_2 x_2 b_2` (as well as
   `b_1 x_1 a_1 ~ b_2 x_2 a_2`).
4. **Balanced preimage anagram selection**: existence of balanced words
   `x̂_i ∈ {x_i, x_i b_i, a_i x_i, a_i x_i b_i}` with `x̂_1 ~ x̂_2`, together with the ordered
   variant `x̂_i ∈ {x_i, x_i a_i, b_i x_i, b_i x_i a_i}` needed for Section 4 preimages.

## Main declarations

- `Papers.arxiv_2312_16665.optCrSubst`, `Papers.arxiv_2312_16665.count_boundary_pair_le_ten`.
- `Papers.arxiv_2312_16665.abs_length_sub_le_one_of_boundary_parse`.
- `Papers.arxiv_2312_16665.eq_some_or_eq_some_of_count_add_one_le`,
  `Papers.arxiv_2312_16665.card_filter_count_lt_le_two`.
- `Papers.arxiv_2312_16665.isAnagram_of_count_add_two_le`,
  `Papers.arxiv_2312_16665.isAnagram_ordered_of_count_add_two_le`.
- `Papers.arxiv_2312_16665.exists_hat_isAnagram_ordered`,
  `Papers.arxiv_2312_16665.exists_hat_isAnagram`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.16665v1`),
Section 3 (`Preimages and anagrams`):
- Parsing setup and bounds `|s_i p_i|_k ≤ 10`, `|Δ| ≤ 1`:
  `count_boundary_pair_le_ten`, `abs_length_sub_le_one_of_boundary_parse`.
- `\label{a or b}`: `eq_some_or_eq_some_of_count_add_one_le`, `card_filter_count_lt_le_two`.
- `\label{at least 2}`: `isAnagram_of_count_add_two_le`, `isAnagram_ordered_of_count_add_two_le`.
- `\label{hats}`: `exists_hat_isAnagram`, `exists_hat_isAnagram_ordered`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Optional Boundary Substitutions and Basic Count Bounds -/

section BoundaryParsing

/-- Substitution block attached to an optional boundary letter `a : Option (Fin 8)`: `[]` for
`none` (representing `ε`) and `crSubst a₀` for `some a₀`. -/
def optCrSubst : Option (Fin 8) → List (Fin 8)
  | none => []
  | some a => crSubst a

lemma optCrSubst_def (a : Option (Fin 8)) :
    optCrSubst a = match a with | none => [] | some a₀ => crSubst a₀ := by
  cases a <;> rfl

@[simp, grind =] lemma optCrSubst_none : optCrSubst none = [] := rfl
@[simp, grind =] lemma optCrSubst_some (a : Fin 8) : optCrSubst (some a) = crSubst a := rfl

lemma optCrSubst_eq_match (a : Option (Fin 8)) :
    optCrSubst a = (match a with | none => [] | some a₀ => crSubst a₀) := by
  cases a <;> rfl

lemma length_optCrSubst_le (a : Option (Fin 8)) : (optCrSubst a).length ≤ 13 := by
  cases a <;> simp

lemma count_prefix_optCrSubst_self_le {p : List (Fin 8)} {a : Option (Fin 8)}
    (hp : p <+: optCrSubst a) (hlen : p.length ≤ 12) (k : Fin 8) : p.count k ≤ 5 := by
  cases a with
  | none =>
    simp only [optCrSubst_none, List.prefix_nil] at hp
    simp [hp]
  | some a₀ =>
    by_cases h : k = a₀
    · subst h; exact count_prefix_crSubst_self_le hp hlen
    · exact (count_prefix_crSubst_ne_le hp h).trans (by decide)

lemma count_suffix_optCrSubst_self_le {s : List (Fin 8)} {b : Option (Fin 8)}
    (hs : s <:+ optCrSubst b) (hlen : s.length ≤ 12) (k : Fin 8) : s.count k ≤ 5 := by
  cases b with
  | none =>
    simp only [optCrSubst_none, List.suffix_nil] at hs
    simp [hs]
  | some b₀ =>
    by_cases h : k = b₀
    · subst h; exact count_suffix_crSubst_self_le hs hlen
    · exact (count_suffix_crSubst_ne_le hs h).trans (by decide)

/-- Each letter `k : Fin 8` occurs at most `10` times in `s ++ p` whenever `s` is a suffix of
`optCrSubst b` of length `≤ 12` and `p` is a prefix of `optCrSubst a` of length `≤ 12`. -/
lemma count_boundary_pair_le_ten {s p : List (Fin 8)} {b a : Option (Fin 8)}
    (hs : s <:+ optCrSubst b) (hslen : s.length ≤ 12)
    (hp : p <+: optCrSubst a) (hplen : p.length ≤ 12) (k : Fin 8) :
    (s ++ p).count k ≤ 10 := by
  rw [List.count_append]
  exact Nat.add_le_add (count_suffix_optCrSubst_self_le hs hslen k)
    (count_prefix_optCrSubst_self_le hp hplen k)

private lemma eq_some_of_two_le_count_suffix {s : List (Fin 8)} {b : Option (Fin 8)} {k : Fin 8}
    (hs : s <:+ optCrSubst b) (hcount : 2 ≤ s.count k) : b = some k := by
  cases b with
  | none =>
    simp only [optCrSubst_none, List.suffix_nil] at hs
    simp [hs] at hcount
  | some b₀ =>
    by_cases hk : k = b₀
    · exact congrArg some hk.symm
    · have h1 := count_suffix_crSubst_ne_le hs hk
      omega

private lemma eq_some_of_two_le_count_prefix {p : List (Fin 8)} {a : Option (Fin 8)} {k : Fin 8}
    (hp : p <+: optCrSubst a) (hcount : 2 ≤ p.count k) : a = some k := by
  cases a with
  | none =>
    simp only [optCrSubst_none, List.prefix_nil] at hp
    simp [hp] at hcount
  | some a₀ =>
    by_cases hk : k = a₀
    · exact congrArg some hk.symm
    · have h1 := count_prefix_crSubst_ne_le hp hk
      omega

private lemma eq_some_or_eq_some_of_four_le_count {s p : List (Fin 8)} {b a : Option (Fin 8)}
    {k : Fin 8} (hs : s <:+ optCrSubst b) (hp : p <+: optCrSubst a)
    (hcount : 4 ≤ (s ++ p).count k) : a = some k ∨ b = some k := by
  rw [List.count_append] at hcount
  by_cases hs2 : 2 ≤ s.count k
  · exact Or.inr (eq_some_of_two_le_count_suffix hs hs2)
  · exact Or.inl (eq_some_of_two_le_count_prefix hp (by omega))

private lemma length_eq_of_boundary_parse {X s p x : List (Fin 8)}
    (hX : X = s ++ List.subst crSubst x ++ p) :
    X.length = 13 * x.length + (s.length + p.length) := by
  rw [hX, List.length_append, List.length_append, length_subst_crSubst]
  omega

private lemma count_eq_of_boundary_parse {X s p x : List (Fin 8)}
    (hX : X = s ++ List.subst crSubst x ++ p) (k : Fin 8) :
    X.count k = x.length + 5 * x.count k + (s ++ p).count k := by
  rw [hX, List.count_append, List.count_append, List.count_append, count_subst_crSubst]
  omega

/-- Under the boundary parsing `X_i = s_i ++ f(x_i) ++ p_i` with `|s_i|, |p_i| ≤ 12` and
`X_1 ~ X_2`, the preimage lengths differ by at most `1`: `|(x_1.length : ℤ) - x_2.length| ≤ 1`. -/
theorem abs_length_sub_le_one_of_boundary_parse {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂_len : p₂.length ≤ 12) :
    |(x₁.length : ℤ) - x₂.length| ≤ 1 := by
  have hlen := hAna.length_eq
  rw [length_eq_of_boundary_parse hX₁, length_eq_of_boundary_parse hX₂] at hlen
  rw [abs_le]
  constructor <;> omega

end BoundaryParsing

/-! ### 2. Boundary Forcing Lemmas (Lemmas 1 and 2) -/

section BoundaryForcing

/-- Lemma 1: if `X_1 ~ X_2` with `X_i = s_i f(x_i) p_i`, `f(a_i) = p_i q_i`,
`f(b_i) = r_i s_i`, `|p_i|, |s_i| ≤ 12`, and `|x_1|_k ≥ |x_2|_k + 1` for some `k : Fin 8`, then
`a_2 = some k` or `b_2 = some k`. -/
theorem eq_some_or_eq_some_of_count_add_one_le {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₂ b₂ : Option (Fin 8)} {k : Fin 8}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12)
    (hk : x₂.count k + 1 ≤ x₁.count k) :
    a₂ = some k ∨ b₂ = some k := by
  have hlen := abs_length_sub_le_one_of_boundary_parse hAna hX₁ hs₁_len hp₁_len hX₂ hs₂_len hp₂_len
  rw [abs_le] at hlen
  have hcnt := hAna.count_eq k
  rw [count_eq_of_boundary_parse hX₁ k, count_eq_of_boundary_parse hX₂ k] at hcnt
  have h4 : 4 ≤ (s₂ ++ p₂).count k := by omega
  exact eq_some_or_eq_some_of_four_le_count hs₂ hp₂ h4

/-- Consequence of Lemma 1: at most two letters `k : Fin 8` satisfy `|x_1|_k > |x_2|_k`. -/
theorem card_filter_count_lt_le_two {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₂ b₂ : Option (Fin 8)}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12) :
    (Finset.univ.filter fun k : Fin 8 ↦ x₂.count k < x₁.count k).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun k : Fin 8 ↦ x₂.count k < x₁.count k) ⊆
      a₂.toList.toFinset ∪ b₂.toList.toFinset := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hor := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len hX₂ hs₂ hs₂_len
      hp₂ hp₂_len hk.2
    rw [Finset.mem_union]
    rcases hor with rfl | rfl
    · left; simp
    · right; simp
  have ha : a₂.toList.toFinset.card ≤ 1 := by cases a₂ <;> simp
  have hb : b₂.toList.toFinset.card ≤ 1 := by cases b₂ <;> simp
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma double_excess_core {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₂ b₂ : Option (Fin 8)} {k : Fin 8}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12)
    (hk : x₂.count k + 2 ≤ x₁.count k) :
    x₁.length = x₂.length ∧ a₂ = some k ∧ b₂ = some k ∧
      x₁.count k = x₂.count k + 2 ∧
      (∀ m : Fin 8, m ≠ k → x₁.count m ≤ x₂.count m) := by
  have hlen_diff :=
    abs_length_sub_le_one_of_boundary_parse hAna hX₁ hs₁_len hp₁_len hX₂ hs₂_len hp₂_len
  rw [abs_le] at hlen_diff
  have hcnt := hAna.count_eq k
  rw [count_eq_of_boundary_parse hX₁ k, count_eq_of_boundary_parse hX₂ k] at hcnt
  have hsp₂ : (s₂ ++ p₂).count k ≤ 10 :=
    count_boundary_pair_le_ten hs₂ hs₂_len hp₂ hp₂_len k
  have hle0 : x₁.length ≤ x₂.length := by omega
  have h9 : 9 ≤ (s₂ ++ p₂).count k := by omega
  have hs₂_cnt_le : s₂.count k ≤ 5 := count_suffix_optCrSubst_self_le hs₂ hs₂_len k
  have hp₂_cnt_le : p₂.count k ≤ 5 := count_prefix_optCrSubst_self_le hp₂ hp₂_len k
  rw [List.count_append] at h9
  have hs₂_4 : 4 ≤ s₂.count k := by omega
  have hp₂_4 : 4 ≤ p₂.count k := by omega
  have hb₂ : b₂ = some k := eq_some_of_two_le_count_suffix hs₂ (by omega)
  have ha₂ : a₂ = some k := eq_some_of_two_le_count_prefix hp₂ (by omega)
  have hs₂_cr : s₂ <:+ crSubst k := by simpa only [hb₂, optCrSubst_some] using hs₂
  have hp₂_cr : p₂ <+: crSubst k := by simpa only [ha₂, optCrSubst_some] using hp₂
  have h18 : 18 ≤ s₂.length + p₂.length := by
    by_cases hs5 : 5 ≤ s₂.count k
    · exact Nat.add_le_add (ten_le_length_of_suffix_five_le_count hs₂_cr hs₂_len hs5)
        (eight_le_length_of_prefix_four_le_count hp₂_cr hp₂_len hp₂_4)
    · have hp5 : 5 ≤ p₂.count k := by omega
      exact Nat.add_le_add (eight_le_length_of_suffix_four_le_count hs₂_cr hs₂_len hs₂_4)
        (ten_le_length_of_prefix_five_le_count hp₂_cr hp₂_len hp5)
  have hlen_eq : x₁.length = x₂.length := by
    have hXlen := hAna.length_eq
    rw [length_eq_of_boundary_parse hX₁, length_eq_of_boundary_parse hX₂] at hXlen
    omega
  have hk_eq : x₁.count k = x₂.count k + 2 := by omega
  have hm_le : ∀ m : Fin 8, m ≠ k → x₁.count m ≤ x₂.count m := by
    intro m hm
    have hm_cnt := hAna.count_eq m
    rw [count_eq_of_boundary_parse hX₁ m, count_eq_of_boundary_parse hX₂ m, hlen_eq] at hm_cnt
    have hs₂_m : s₂.count m ≤ 1 := count_suffix_crSubst_ne_le hs₂_cr hm
    have hp₂_m : p₂.count m ≤ 1 := count_prefix_crSubst_ne_le hp₂_cr hm
    simp only [List.count_append] at hm_cnt
    omega
  exact ⟨hlen_eq, ha₂, hb₂, hk_eq, hm_le⟩

private lemma count_opt_toList (a : Option (Fin 8)) (m : Fin 8) :
    a.toList.count m = if a = some m then 1 else 0 := by
  cases a with
  | none => simp
  | some a₀ =>
    by_cases h : a₀ = m
    · subst h; simp
    · simp [h]

private lemma sum_count_eq_two_cases {x₁ x₂ : List (Fin 8)} {k : Fin 8}
    (hlen : x₁.length = x₂.length) (hk : x₁.count k = x₂.count k + 2)
    (hle : ∀ m : Fin 8, m ≠ k → x₁.count m ≤ x₂.count m) :
    (∃ j : Fin 8, j ≠ k ∧ x₂.count j = x₁.count j + 2 ∧
      ∀ m : Fin 8, m ≠ k → m ≠ j → x₂.count m = x₁.count m) ∨
    (∃ j₁ j₂ : Fin 8, j₁ ≠ j₂ ∧ j₁ ≠ k ∧ j₂ ≠ k ∧
      x₂.count j₁ = x₁.count j₁ + 1 ∧ x₂.count j₂ = x₁.count j₂ + 1 ∧
      ∀ m : Fin 8, m ≠ k → m ≠ j₁ → m ≠ j₂ → x₂.count m = x₁.count m) := by
  have hsum : ∑ m : Fin 8, ((x₂.count m : ℤ) - x₁.count m) = 0 := by
    rw [List.sum_int_count_sub_eq_length_sub, hlen, sub_self]
  have hsum_erase : ∑ m ∈ Finset.univ.erase k, (x₂.count m - x₁.count m) = 2 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 8))
      (fun m ↦ (x₂.count m : ℤ) - x₁.count m) (Finset.mem_univ k)
    rw [hsum, hk] at hsplit
    have hcast : (∑ m ∈ Finset.univ.erase k, ((x₂.count m : ℤ) - x₁.count m)) =
        ((∑ m ∈ Finset.univ.erase k, (x₂.count m - x₁.count m) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk := hle m (Finset.ne_of_mem_erase hm)
      omega
    omega
  have hmem_pos : ∃ j₁ ∈ Finset.univ.erase k, 0 < x₂.count j₁ - x₁.count j₁ := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ m ∈ Finset.univ.erase k, (x₂.count m - x₁.count m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ Nat.le_zero.mp (hnone m hm)
    omega
  rcases hmem_pos with ⟨j₁, hj₁_mem, hj₁_pos⟩
  have hj₁_ne : j₁ ≠ k := Finset.ne_of_mem_erase hj₁_mem
  have hj₁_le : x₂.count j₁ - x₁.count j₁ ≤ 2 := by
    have hle_sum : x₂.count j₁ - x₁.count j₁ ≤
        ∑ m ∈ Finset.univ.erase k, (x₂.count m - x₁.count m) :=
      Finset.single_le_sum (f := fun m ↦ x₂.count m - x₁.count m)
        (fun _ _ ↦ Nat.zero_le _) hj₁_mem
    omega
  by_cases hj₁_two : x₂.count j₁ - x₁.count j₁ = 2
  · left
    have hrem : ∑ m ∈ (Finset.univ.erase k).erase j₁, (x₂.count m - x₁.count m) = 0 := by
      have hsp := Finset.add_sum_erase (Finset.univ.erase k)
        (fun m ↦ x₂.count m - x₁.count m) hj₁_mem
      omega
    refine ⟨j₁, hj₁_ne, by have := hle j₁ hj₁_ne; omega, fun m hmk hmj₁ ↦ ?_⟩
    have hm_zero : x₂.count m - x₁.count m = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.sum_eq_zero_iff.mp hrem) m
        (Finset.mem_erase.mpr ⟨hmj₁, Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩⟩) |>.le)
    have := hle m hmk
    omega
  · right
    have hj₁_one : x₂.count j₁ - x₁.count j₁ = 1 := by omega
    have hrem : ∑ m ∈ (Finset.univ.erase k).erase j₁, (x₂.count m - x₁.count m) = 1 := by
      have hsp := Finset.add_sum_erase (Finset.univ.erase k)
        (fun m ↦ x₂.count m - x₁.count m) hj₁_mem
      omega
    have hj₂_ex : ∃ j₂ ∈ (Finset.univ.erase k).erase j₁, 0 < x₂.count j₂ - x₁.count j₂ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ m ∈ (Finset.univ.erase k).erase j₁, (x₂.count m - x₁.count m) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ Nat.le_zero.mp (hnone m hm)
      omega
    rcases hj₂_ex with ⟨j₂, hj₂_mem, hj₂_pos⟩
    have hj₂_ne_j₁ : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
    have hj₂_ne_k : j₂ ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂_mem).2).1
    have hj₂_le : x₂.count j₂ - x₁.count j₂ ≤ 1 := by
      have hle_sum : x₂.count j₂ - x₁.count j₂ ≤
          ∑ m ∈ (Finset.univ.erase k).erase j₁, (x₂.count m - x₁.count m) :=
        Finset.single_le_sum (f := fun m ↦ x₂.count m - x₁.count m)
          (fun _ _ ↦ Nat.zero_le _) hj₂_mem
      omega
    have hj₂_one : x₂.count j₂ - x₁.count j₂ = 1 := by omega
    have hrem2 : ∑ m ∈ ((Finset.univ.erase k).erase j₁).erase j₂,
        (x₂.count m - x₁.count m) = 0 := by
      have hsp := Finset.add_sum_erase ((Finset.univ.erase k).erase j₁)
        (fun m ↦ x₂.count m - x₁.count m) hj₂_mem
      omega
    refine ⟨j₁, j₂, hj₂_ne_j₁.symm, hj₁_ne, hj₂_ne_k,
      by have := hle j₁ hj₁_ne; omega, by have := hle j₂ hj₂_ne_k; omega,
      fun m hmk hmj₁ hmj₂ ↦ ?_⟩
    have hm_zero : x₂.count m - x₁.count m = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.sum_eq_zero_iff.mp hrem2) m
        (Finset.mem_erase.mpr ⟨hmj₂, Finset.mem_erase.mpr ⟨hmj₁,
          Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩⟩⟩) |>.le)
    have := hle m hmk
    omega

private lemma isAnagram_opt_lr {l₁ r₁ l₂ r₂ : Option (Fin 8)} {x₁ x₂ : List (Fin 8)}
    (h : ∀ m : Fin 8,
      (if l₁ = some m then 1 else 0) + x₁.count m + (if r₁ = some m then 1 else 0) =
      (if l₂ = some m then 1 else 0) + x₂.count m + (if r₂ = some m then 1 else 0)) :
    (l₁.toList ++ x₁ ++ r₁.toList).IsAnagram (l₂.toList ++ x₂ ++ r₂.toList) := by
  refine List.isAnagram_iff_count.mpr fun m ↦ ?_
  simpa only [List.count_append, count_opt_toList] using h m

private lemma isAnagram_double_case {x₁ x₂ : List (Fin 8)} {k j : Fin 8}
    (hjk : j ≠ k) (hk : x₁.count k = x₂.count k + 2) (hj : x₂.count j = x₁.count j + 2)
    (hrest : ∀ m : Fin 8, m ≠ k → m ≠ j → x₂.count m = x₁.count m) :
    ((some j).toList ++ x₁ ++ (some j).toList).IsAnagram
      ((some k).toList ++ x₂ ++ (some k).toList) := by
  refine isAnagram_opt_lr fun m ↦ ?_
  simp only [Option.some.injEq]
  by_cases hmk : m = k
  · subst hmk; simp [hjk]; omega
  · by_cases hmj : m = j
    · subst hmj; simp [hjk.symm]; omega
    · have h0 := hrest m hmk hmj
      simp [Ne.symm hmk, Ne.symm hmj]; omega

private lemma isAnagram_split_two_case {x₁ x₂ : List (Fin 8)} {k j₁ j₂ : Fin 8}
    (hj₁₂ : j₁ ≠ j₂) (hj₁k : j₁ ≠ k) (hj₂k : j₂ ≠ k)
    (hk : x₁.count k = x₂.count k + 2)
    (hj₁ : x₂.count j₁ = x₁.count j₁ + 1) (hj₂ : x₂.count j₂ = x₁.count j₂ + 1)
    (hrest : ∀ m : Fin 8, m ≠ k → m ≠ j₁ → m ≠ j₂ → x₂.count m = x₁.count m) :
    ((some j₂).toList ++ x₁ ++ (some j₁).toList).IsAnagram
      ((some k).toList ++ x₂ ++ (some k).toList) := by
  refine isAnagram_opt_lr fun m ↦ ?_
  simp only [Option.some.injEq]
  by_cases hmk : m = k
  · subst hmk; simp [hj₁k, hj₂k]; omega
  · by_cases hmj₁ : m = j₁
    · subst hmj₁; simp [hj₁k.symm, hj₁₂.symm]; omega
    · by_cases hmj₂ : m = j₂
      · subst hmj₂; simp [hj₂k.symm, hj₁₂]; omega
      · have h0 := hrest m hmk hmj₁ hmj₂
        simp [Ne.symm hmk, Ne.symm hmj₁, Ne.symm hmj₂]; omega

/-- Ordered version of Lemma 2: if `|x_1|_k ≥ |x_2|_k + 2`, then
`b_1 x_1 a_1 ~ b_2 x_2 a_2`, with `a_2 = b_2 = some k`, `a_1 ≠ some k`, `b_1 ≠ some k`, and
`a_1.isSome`, `b_1.isSome`. -/
theorem isAnagram_ordered_of_count_add_two_le {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₁ b₁ a₂ b₂ : Option (Fin 8)} {k : Fin 8}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁)
    (hs₁ : s₁ <:+ optCrSubst b₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁ : p₁ <+: optCrSubst a₁) (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12)
    (hk : x₂.count k + 2 ≤ x₁.count k) :
    (b₁.toList ++ x₁ ++ a₁.toList).IsAnagram (b₂.toList ++ x₂ ++ a₂.toList) ∧
      a₂ = some k ∧ b₂ = some k ∧ a₁ ≠ some k ∧ b₁ ≠ some k ∧ a₁.isSome ∧ b₁.isSome := by
  obtain ⟨hlen, rfl, rfl, hk_eq, hle⟩ := double_excess_core hAna hX₁ hs₁_len hp₁_len hX₂
    hs₂ hs₂_len hp₂ hp₂_len hk
  rcases sum_count_eq_two_cases hlen hk_eq hle with
    ⟨j, hjk, hj_eq, hrest⟩ | ⟨j₁, j₂, hj₁₂, hj₁k, hj₂k, hj₁_eq, hj₂_eq, hrest⟩
  · obtain ⟨_, ha₁, hb₁, _, _⟩ := double_excess_core hAna.symm hX₂ hs₂_len hp₂_len hX₁
      hs₁ hs₁_len hp₁ hp₁_len (by omega : x₁.count j + 2 ≤ x₂.count j)
    subst ha₁; subst hb₁
    exact ⟨isAnagram_double_case hjk hk_eq hj_eq hrest, rfl, rfl,
      fun h ↦ hjk (Option.some.inj h), fun h ↦ hjk (Option.some.inj h), rfl, rfl⟩
  · have h1 := eq_some_or_eq_some_of_count_add_one_le hAna.symm hX₂ hs₂_len hp₂_len hX₁
      hs₁ hs₁_len hp₁ hp₁_len (by omega : x₁.count j₁ + 1 ≤ x₂.count j₁)
    have h2 := eq_some_or_eq_some_of_count_add_one_le hAna.symm hX₂ hs₂_len hp₂_len hX₁
      hs₁ hs₁_len hp₁ hp₁_len (by omega : x₁.count j₂ + 1 ≤ x₂.count j₂)
    have hpair : (a₁ = some j₁ ∧ b₁ = some j₂) ∨ (a₁ = some j₂ ∧ b₁ = some j₁) := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (Option.some.inj (h1a.symm.trans h2a)) hj₁₂
      · exact Or.inl ⟨h1a, h2b⟩
      · exact Or.inr ⟨h2a, h1b⟩
      · exact absurd (Option.some.inj (h1b.symm.trans h2b)) hj₁₂
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨isAnagram_split_two_case hj₁₂ hj₁k hj₂k hk_eq hj₁_eq hj₂_eq hrest, rfl, rfl,
        fun h ↦ hj₁k (Option.some.inj h), fun h ↦ hj₂k (Option.some.inj h), rfl, rfl⟩
    · exact ⟨isAnagram_split_two_case hj₁₂.symm hj₂k hj₁k hk_eq hj₂_eq hj₁_eq
        (fun m hmk hm2 hm1 ↦ hrest m hmk hm1 hm2), rfl, rfl,
        fun h ↦ hj₂k (Option.some.inj h), fun h ↦ hj₁k (Option.some.inj h), rfl, rfl⟩

/-- Lemma 2: if `|x_1|_k ≥ |x_2|_k + 2`, then
`a_1 x_1 b_1 ~ a_2 x_2 b_2`. -/
theorem isAnagram_of_count_add_two_le {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₁ b₁ a₂ b₂ : Option (Fin 8)} {k : Fin 8}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁)
    (hs₁ : s₁ <:+ optCrSubst b₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁ : p₁ <+: optCrSubst a₁) (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12)
    (hk : x₂.count k + 2 ≤ x₁.count k) :
    (a₁.toList ++ x₁ ++ b₁.toList).IsAnagram (a₂.toList ++ x₂ ++ b₂.toList) := by
  have hord := (isAnagram_ordered_of_count_add_two_le hAna hX₁ hs₁ hs₁_len hp₁ hp₁_len
    hX₂ hs₂ hs₂_len hp₂ hp₂_len hk).1
  refine (List.isAnagram_iff_count.mpr fun m ↦ ?_)
  have hm := hord.count_eq m
  simp only [List.count_append] at hm ⊢
  omega

end BoundaryForcing

/-! ### 3. Balanced Preimage Anagrams (Lemma 3) -/

section HatSelection

private lemma isAnagram_one_diff_right {x₁ x₂ : List (Fin 8)} {k₁ : Fin 8}
    (hk₁ : x₁.count k₁ = x₂.count k₁ + 1)
    (hother : ∀ m : Fin 8, m ≠ k₁ → x₁.count m = x₂.count m) :
    ((none : Option (Fin 8)).toList ++ x₁ ++ (none : Option (Fin 8)).toList).IsAnagram
      ((none : Option (Fin 8)).toList ++ x₂ ++ (some k₁).toList) ∧
    ((none : Option (Fin 8)).toList ++ x₁ ++ (none : Option (Fin 8)).toList).IsAnagram
      ((some k₁).toList ++ x₂ ++ (none : Option (Fin 8)).toList) := by
  constructor <;> refine isAnagram_opt_lr fun m ↦ ?_ <;> simp only [Option.some.injEq]
  · by_cases hm : m = k₁
    · subst hm; simp [hk₁, Nat.add_comm]
    · simp [Ne.symm hm, hother m hm]
  · by_cases hm : m = k₁
    · subst hm; simp [hk₁, Nat.add_comm]
    · simp [Ne.symm hm, hother m hm]

private lemma isAnagram_two_one_lr {x₁ x₂ : List (Fin 8)} {k₁ k₂ k₃ : Fin 8}
    (hne12 : k₁ ≠ k₂) (hne13 : k₁ ≠ k₃) (hne23 : k₂ ≠ k₃)
    (hk₁ : x₁.count k₁ = x₂.count k₁ + 1) (hk₂ : x₁.count k₂ = x₂.count k₂ + 1)
    (hk₃ : x₂.count k₃ = x₁.count k₃ + 1)
    (hother : ∀ m : Fin 8, m ≠ k₁ → m ≠ k₂ → m ≠ k₃ → x₁.count m = x₂.count m)
    (l₁ r₁ l₂ r₂ : Option (Fin 8))
    (hlr₁ : (l₁ = none ∧ r₁ = some k₃) ∨ (l₁ = some k₃ ∧ r₁ = none))
    (hlr₂ : (l₂ = some k₁ ∧ r₂ = some k₂) ∨ (l₂ = some k₂ ∧ r₂ = some k₁)) :
    (l₁.toList ++ x₁ ++ r₁.toList).IsAnagram (l₂.toList ++ x₂ ++ r₂.toList) := by
  refine isAnagram_opt_lr fun m ↦ ?_
  rcases hlr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hlr₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Option.some.injEq] <;>
    · by_cases hm1 : m = k₁
      · subst hm1; simp [hne12.symm, hne13.symm]; omega
      · by_cases hm2 : m = k₂
        · subst hm2; simp [hne12, hne23.symm]; omega
        · by_cases hm3 : m = k₃
          · subst hm3; simp [hne13, hne23]; omega
          · have h0 := hother m hm1 hm2 hm3
            simp [Ne.symm hm1, Ne.symm hm2, Ne.symm hm3, h0]

private lemma isAnagram_one_one_lr {x₁ x₂ : List (Fin 8)} {k₁ k₂ : Fin 8} (hne : k₁ ≠ k₂)
    (hk₁ : x₁.count k₁ = x₂.count k₁ + 1) (hk₂ : x₂.count k₂ = x₁.count k₂ + 1)
    (hother : ∀ m : Fin 8, m ≠ k₁ → m ≠ k₂ → x₁.count m = x₂.count m)
    (l₁ r₁ l₂ r₂ : Option (Fin 8))
    (hlr₁ : (l₁ = none ∧ r₁ = some k₂) ∨ (l₁ = some k₂ ∧ r₁ = none))
    (hlr₂ : (l₂ = none ∧ r₂ = some k₁) ∨ (l₂ = some k₁ ∧ r₂ = none)) :
    (l₁.toList ++ x₁ ++ r₁.toList).IsAnagram (l₂.toList ++ x₂ ++ r₂.toList) := by
  refine isAnagram_opt_lr fun m ↦ ?_
  rcases hlr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hlr₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Option.some.injEq] <;>
    · by_cases hm1 : m = k₁
      · subst hm1; simp [hne.symm]; omega
      · by_cases hm2 : m = k₂
        · subst hm2; simp [hne]; omega
        · have h0 := hother m hm1 hm2
          simp [Ne.symm hm1, Ne.symm hm2, h0]

private lemma isAnagram_two_two_lr {x₁ x₂ : List (Fin 8)} {k₁ k₂ k₃ k₄ : Fin 8}
    (hne12 : k₁ ≠ k₂) (hne34 : k₃ ≠ k₄)
    (hne13 : k₁ ≠ k₃) (hne14 : k₁ ≠ k₄) (hne23 : k₂ ≠ k₃) (hne24 : k₂ ≠ k₄)
    (hk₁ : x₁.count k₁ = x₂.count k₁ + 1) (hk₂ : x₁.count k₂ = x₂.count k₂ + 1)
    (hk₃ : x₂.count k₃ = x₁.count k₃ + 1) (hk₄ : x₂.count k₄ = x₁.count k₄ + 1)
    (hother : ∀ m : Fin 8, m ≠ k₁ → m ≠ k₂ → m ≠ k₃ → m ≠ k₄ → x₁.count m = x₂.count m)
    (b₁ a₁ b₂ a₂ : Option (Fin 8))
    (hp₁ : (a₁ = some k₃ ∧ b₁ = some k₄) ∨ (a₁ = some k₄ ∧ b₁ = some k₃))
    (hp₂ : (a₂ = some k₁ ∧ b₂ = some k₂) ∨ (a₂ = some k₂ ∧ b₂ = some k₁)) :
    (b₁.toList ++ x₁ ++ a₁.toList).IsAnagram (b₂.toList ++ x₂ ++ a₂.toList) := by
  refine isAnagram_opt_lr fun m ↦ ?_
  rcases hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Option.some.injEq] <;>
    · by_cases hm1 : m = k₁
      · subst hm1; simp [hne12.symm, hne13.symm, hne14.symm]; omega
      · by_cases hm2 : m = k₂
        · subst hm2; simp [hne12, hne23.symm, hne24.symm]; omega
        · by_cases hm3 : m = k₃
          · subst hm3; simp [hne13, hne23, hne34.symm]; omega
          · by_cases hm4 : m = k₄
            · subst hm4; simp [hne14, hne24, hne34]; omega
            · have h0 := hother m hm1 hm2 hm3 hm4
              simp [Ne.symm hm1, Ne.symm hm2, Ne.symm hm3, Ne.symm hm4, h0]

private lemma isAnagram_ordered_of_wlog_ge {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₁ b₁ a₂ b₂ : Option (Fin 8)}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁)
    (hs₁ : s₁ <:+ optCrSubst b₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁ : p₁ <+: optCrSubst a₁) (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12)
    (hlen_ge : x₂.length ≤ x₁.length) :
    ∃ (useB₁ useA₁ useB₂ useA₂ : Bool),
      ((if useB₁ then b₁.toList else []) ++ x₁ ++
        (if useA₁ then a₁.toList else [])).IsAnagram
          ((if useB₂ then b₂.toList else []) ++ x₂ ++
            (if useA₂ then a₂.toList else [])) ∧
      (useB₁ = true → b₁.isSome) ∧ (useA₁ = true → a₁.isSome) ∧
      (useB₂ = true → b₂.isSome) ∧ (useA₂ = true → a₂.isSome) ∧
      (useA₁ = true → useB₂ = true → a₁ ≠ b₂) ∧
      (useA₂ = true → useB₁ = true → a₂ ≠ b₁) := by
  by_cases heq : ∀ k : Fin 8, x₁.count k = x₂.count k
  · refine ⟨false, false, false, false, ?_,
      by simp, by simp, by simp, by simp, by simp, by simp⟩
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
    exact List.isAnagram_iff_count.mpr heq
  · by_cases htwo : ∃ k : Fin 8, x₂.count k + 2 ≤ x₁.count k ∨ x₁.count k + 2 ≤ x₂.count k
    · rcases htwo with ⟨k, hk | hk⟩
      · obtain ⟨hord, ha₂, hb₂, ha₁, hb₁, ha₁s, hb₁s⟩ :=
          isAnagram_ordered_of_count_add_two_le hAna hX₁ hs₁ hs₁_len hp₁ hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk
        refine ⟨true, true, true, true, hord, fun _ ↦ hb₁s, fun _ ↦ ha₁s,
          fun _ ↦ by simp [hb₂], fun _ ↦ by simp [ha₂],
          fun _ _ h ↦ ha₁ (h.trans hb₂), fun _ _ h ↦ hb₁ (h.symm.trans ha₂)⟩
      · obtain ⟨hord, ha₁, hb₁, ha₂, hb₂, ha₂s, hb₂s⟩ :=
          isAnagram_ordered_of_count_add_two_le hAna.symm hX₂ hs₂ hs₂_len hp₂ hp₂_len
            hX₁ hs₁ hs₁_len hp₁ hp₁_len hk
        refine ⟨true, true, true, true, hord.symm, fun _ ↦ by simp [hb₁],
          fun _ ↦ by simp [ha₁], fun _ ↦ hb₂s, fun _ ↦ ha₂s,
          fun _ _ h ↦ hb₂ (h.symm.trans ha₁), fun _ _ h ↦ ha₂ (h.trans hb₁)⟩
    · push Not at htwo
      have hsmall : ∀ k : Fin 8, x₁.count k ≤ x₂.count k + 1 ∧ x₂.count k ≤ x₁.count k + 1 :=
        fun k ↦ ⟨Nat.le_of_lt_succ (htwo k).1, Nat.le_of_lt_succ (htwo k).2⟩
      have hdiff_le : x₁.length - x₂.length ≤ 1 := by
        have habs :=
          abs_length_sub_le_one_of_boundary_parse hAna hX₁ hs₁_len hp₁_len hX₂ hs₂_len hp₂_len
        rw [abs_le] at habs
        omega
      have hsum_int : ∑ k : Fin 8, ((x₁.count k : ℤ) - x₂.count k) =
          (x₁.length : ℤ) - x₂.length :=
        List.sum_int_count_sub_eq_length_sub x₁ x₂
      let Spos := Finset.univ.filter fun k : Fin 8 ↦ x₂.count k < x₁.count k
      let Sneg := Finset.univ.filter fun k : Fin 8 ↦ x₁.count k < x₂.count k
      have hSpos_le2 : Spos.card ≤ 2 := card_filter_count_lt_le_two hAna hX₁ hs₁_len hp₁_len
        hX₂ hs₂ hs₂_len hp₂ hp₂_len
      have hSneg_le2 : Sneg.card ≤ 2 := card_filter_count_lt_le_two hAna.symm hX₂ hs₂_len hp₂_len
        hX₁ hs₁ hs₁_len hp₁ hp₁_len
      have hSpos_Sneg : (Spos.card : ℤ) - Sneg.card = (x₁.length : ℤ) - x₂.length := by
        rw [← hsum_int]
        have h1 : (∑ k : Fin 8, ((x₁.count k : ℤ) - x₂.count k)) =
            (∑ k ∈ Spos, (1 : ℤ)) + ∑ k ∈ Sneg, (-1 : ℤ) := by
          have hfp : (∑ k ∈ Spos, (1 : ℤ)) =
              ∑ k : Fin 8, if x₂.count k < x₁.count k then (1 : ℤ) else 0 := by
            simp only [Spos, Finset.sum_filter]
          have hfn : (∑ k ∈ Sneg, (-1 : ℤ)) =
              ∑ k : Fin 8, if x₁.count k < x₂.count k then (-1 : ℤ) else 0 := by
            simp only [Sneg, Finset.sum_filter]
          rw [hfp, hfn, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk := hsmall k
          split_ifs <;> omega
        rw [h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
          mul_neg_one, ← sub_eq_add_neg]
      have hdisj_pos_neg : ∀ k : Fin 8, ¬ (k ∈ Spos ∧ k ∈ Sneg) := fun k ⟨h1, h2⟩ ↦ by
        simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
      by_cases hdelta : x₁.length = x₂.length + 1
      · have hcard_rel : Spos.card = Sneg.card + 1 := by omega
        have hpos_cases : Spos.card = 1 ∨ Spos.card = 2 := by omega
        rcases hpos_cases with hc1 | hc2
        · have hc0 : Sneg.card = 0 := by omega
          obtain ⟨k₁, hk₁⟩ := Finset.card_eq_one.mp hc1
          have hk₁_mem : k₁ ∈ Spos := by rw [hk₁]; simp
          have hk₁_lt : x₂.count k₁ < x₁.count k₁ := (Finset.mem_filter.mp hk₁_mem).2
          have hfor := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk₁_lt
          have hother : ∀ m : Fin 8, m ≠ k₁ → x₁.count m = x₂.count m := fun m hm ↦ by
            have hm1 : m ∉ Spos := by rw [hk₁, Finset.mem_singleton]; exact hm
            have hm2 : m ∉ Sneg := by rw [Finset.card_eq_zero.mp hc0]; exact Finset.notMem_empty m
            simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm1 hm2
            omega
          have hk₁_eq : x₁.count k₁ = x₂.count k₁ + 1 := by have := (hsmall k₁).1; omega
          have hlr := isAnagram_one_diff_right hk₁_eq hother
          rcases hfor with ha₂ | hb₂
          · refine ⟨false, false, false, true, ?_,
              by simp, by simp, by simp, fun _ ↦ by simp [ha₂], by simp, by simp⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none, ha₂] using hlr.1
          · refine ⟨false, false, true, false, ?_,
              by simp, by simp, fun _ ↦ by simp [hb₂], by simp, by simp, by simp⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none, hb₂] using hlr.2
        · have hc1_neg : Sneg.card = 1 := by omega
          obtain ⟨k₁, k₂, hne12, hSpos_eq⟩ := Finset.card_eq_two.mp hc2
          obtain ⟨k₃, hSneg_eq⟩ := Finset.card_eq_one.mp hc1_neg
          have hk₁_mem : k₁ ∈ Spos := by rw [hSpos_eq]; simp
          have hk₂_mem : k₂ ∈ Spos := by rw [hSpos_eq]; simp
          have hk₃_mem : k₃ ∈ Sneg := by rw [hSneg_eq]; simp
          have hk₁_lt : x₂.count k₁ < x₁.count k₁ := (Finset.mem_filter.mp hk₁_mem).2
          have hk₂_lt : x₂.count k₂ < x₁.count k₂ := (Finset.mem_filter.mp hk₂_mem).2
          have hk₃_lt : x₁.count k₃ < x₂.count k₃ := (Finset.mem_filter.mp hk₃_mem).2
          have hfor1 := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk₁_lt
          have hfor2 := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk₂_lt
          have hfor3 := eq_some_or_eq_some_of_count_add_one_le hAna.symm hX₂ hs₂_len hp₂_len
            hX₁ hs₁ hs₁_len hp₁ hp₁_len hk₃_lt
          have hpair₂ : (a₂ = some k₁ ∧ b₂ = some k₂) ∨ (a₂ = some k₂ ∧ b₂ = some k₁) := by
            rcases hfor1 with ha | hb <;> rcases hfor2 with ha' | hb'
            · exact absurd (Option.some.inj (ha.symm.trans ha')) hne12
            · exact Or.inl ⟨ha, hb'⟩
            · exact Or.inr ⟨ha', hb⟩
            · exact absurd (Option.some.inj (hb.symm.trans hb')) hne12
          have hk₁_eq : x₁.count k₁ = x₂.count k₁ + 1 := by have := (hsmall k₁).1; omega
          have hk₂_eq : x₁.count k₂ = x₂.count k₂ + 1 := by have := (hsmall k₂).1; omega
          have hk₃_eq : x₂.count k₃ = x₁.count k₃ + 1 := by have := (hsmall k₃).2; omega
          have hne13 : k₁ ≠ k₃ := fun h ↦ hdisj_pos_neg k₁ ⟨hk₁_mem, h ▸ hk₃_mem⟩
          have hne23 : k₂ ≠ k₃ := fun h ↦ hdisj_pos_neg k₂ ⟨hk₂_mem, h ▸ hk₃_mem⟩
          have hother : ∀ m : Fin 8, m ≠ k₁ → m ≠ k₂ → m ≠ k₃ → x₁.count m = x₂.count m := by
            intro m hm1 hm2 hm3
            have hm_p : m ∉ Spos := by
              rw [hSpos_eq, Finset.mem_insert, Finset.mem_singleton]
              exact not_or.mpr ⟨hm1, hm2⟩
            have hm_n : m ∉ Sneg := by rw [hSneg_eq, Finset.mem_singleton]; exact hm3
            simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ,
              true_and, not_lt] at hm_p hm_n
            omega
          have ha₂s : a₂.isSome := by rcases hpair₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
          have hb₂s : b₂.isSome := by rcases hpair₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
          have hb₂_ne : b₂ ≠ some k₃ := by
            rcases hpair₂ with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb]
            · exact fun h ↦ hne23 (Option.some.inj h)
            · exact fun h ↦ hne13 (Option.some.inj h)
          have ha₂_ne : a₂ ≠ some k₃ := by
            rcases hpair₂ with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha]
            · exact fun h ↦ hne13 (Option.some.inj h)
            · exact fun h ↦ hne23 (Option.some.inj h)
          have hpair₂' : (b₂ = some k₁ ∧ a₂ = some k₂) ∨ (b₂ = some k₂ ∧ a₂ = some k₁) := by
            rcases hpair₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
          rcases hfor3 with ha₁ | hb₁
          · refine ⟨false, true, true, true, ?_,
              by simp, fun _ ↦ by simp [ha₁], fun _ ↦ hb₂s, fun _ ↦ ha₂s,
              fun _ _ h ↦ hb₂_ne (h.symm.trans ha₁), by simp⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none] using
              isAnagram_two_one_lr hne12 hne13 hne23 hk₁_eq hk₂_eq hk₃_eq hother none a₁ b₂ a₂
                (Or.inl ⟨rfl, ha₁⟩) hpair₂'
          · refine ⟨true, false, true, true, ?_,
              fun _ ↦ by simp [hb₁], by simp, fun _ ↦ hb₂s, fun _ ↦ ha₂s, by simp,
              fun _ _ h ↦ ha₂_ne (h.trans hb₁)⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none] using
              isAnagram_two_one_lr hne12 hne13 hne23 hk₁_eq hk₂_eq hk₃_eq hother b₁ none b₂ a₂
                (Or.inr ⟨hb₁, rfl⟩) hpair₂'
      · have hlen_eq : x₁.length = x₂.length := by omega
        have hcard_eq : Spos.card = Sneg.card := by omega
        have hpos_ne0 : Spos.card ≠ 0 := by
          intro hc0
          have hc0' : Sneg.card = 0 := by omega
          apply heq; intro m
          have hm1 : m ∉ Spos := by rw [Finset.card_eq_zero.mp hc0]; exact Finset.notMem_empty m
          have hm2 : m ∉ Sneg := by rw [Finset.card_eq_zero.mp hc0']; exact Finset.notMem_empty m
          simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm1 hm2
          omega
        have hpos_cases : Spos.card = 1 ∨ Spos.card = 2 := by omega
        rcases hpos_cases with hc1 | hc2
        · have hc1' : Sneg.card = 1 := by omega
          obtain ⟨k₁, hSpos_eq⟩ := Finset.card_eq_one.mp hc1
          obtain ⟨k₂, hSneg_eq⟩ := Finset.card_eq_one.mp hc1'
          have hk₁_mem : k₁ ∈ Spos := by rw [hSpos_eq]; simp
          have hk₂_mem : k₂ ∈ Sneg := by rw [hSneg_eq]; simp
          have hk₁_lt : x₂.count k₁ < x₁.count k₁ := (Finset.mem_filter.mp hk₁_mem).2
          have hk₂_lt : x₁.count k₂ < x₂.count k₂ := (Finset.mem_filter.mp hk₂_mem).2
          have hne12 : k₁ ≠ k₂ := fun h ↦ hdisj_pos_neg k₁ ⟨hk₁_mem, h ▸ hk₂_mem⟩
          have hfor1 := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk₁_lt
          have hfor2 := eq_some_or_eq_some_of_count_add_one_le hAna.symm hX₂ hs₂_len hp₂_len
            hX₁ hs₁ hs₁_len hp₁ hp₁_len hk₂_lt
          have hk₁_eq : x₁.count k₁ = x₂.count k₁ + 1 := by have := (hsmall k₁).1; omega
          have hk₂_eq : x₂.count k₂ = x₁.count k₂ + 1 := by have := (hsmall k₂).2; omega
          have hother : ∀ m : Fin 8, m ≠ k₁ → m ≠ k₂ → x₁.count m = x₂.count m := fun m hm1 hm2 ↦ by
            have hm_p : m ∉ Spos := by rw [hSpos_eq, Finset.mem_singleton]; exact hm1
            have hm_n : m ∉ Sneg := by rw [hSneg_eq, Finset.mem_singleton]; exact hm2
            simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ,
              true_and, not_lt] at hm_p hm_n
            omega
          rcases hfor2 with ha₁ | hb₁ <;> rcases hfor1 with ha₂ | hb₂
          · refine ⟨false, true, false, true, ?_,
              by simp, fun _ ↦ by simp [ha₁], by simp, fun _ ↦ by simp [ha₂],
              by simp, by simp⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none] using
              isAnagram_one_one_lr hne12 hk₁_eq hk₂_eq hother none a₁ none a₂
                (Or.inl ⟨rfl, ha₁⟩) (Or.inl ⟨rfl, ha₂⟩)
          · refine ⟨false, true, true, false, ?_,
              by simp, fun _ ↦ by simp [ha₁], fun _ ↦ by simp [hb₂], by simp,
              fun _ _ h ↦ hne12.symm (Option.some.inj (ha₁.symm.trans (h.trans hb₂))), by simp⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none] using
              isAnagram_one_one_lr hne12 hk₁_eq hk₂_eq hother none a₁ b₂ none
                (Or.inl ⟨rfl, ha₁⟩) (Or.inr ⟨hb₂, rfl⟩)
          · refine ⟨true, false, false, true, ?_,
              fun _ ↦ by simp [hb₁], by simp, by simp, fun _ ↦ by simp [ha₂], by simp,
              fun _ _ h ↦ hne12 (Option.some.inj (ha₂.symm.trans (h.trans hb₁)))⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none] using
              isAnagram_one_one_lr hne12 hk₁_eq hk₂_eq hother b₁ none none a₂
                (Or.inr ⟨hb₁, rfl⟩) (Or.inl ⟨rfl, ha₂⟩)
          · refine ⟨true, false, true, false, ?_,
              fun _ ↦ by simp [hb₁], by simp, fun _ ↦ by simp [hb₂], by simp,
              by simp, by simp⟩
            simpa only [Bool.false_eq_true, ↓reduceIte, Option.toList_none] using
              isAnagram_one_one_lr hne12 hk₁_eq hk₂_eq hother b₁ none b₂ none
                (Or.inr ⟨hb₁, rfl⟩) (Or.inr ⟨hb₂, rfl⟩)
        · have hc2' : Sneg.card = 2 := by omega
          obtain ⟨k₁, k₂, hne12, hSpos_eq⟩ := Finset.card_eq_two.mp hc2
          obtain ⟨k₃, k₄, hne34, hSneg_eq⟩ := Finset.card_eq_two.mp hc2'
          have hk₁_mem : k₁ ∈ Spos := by rw [hSpos_eq]; simp
          have hk₂_mem : k₂ ∈ Spos := by rw [hSpos_eq]; simp
          have hk₃_mem : k₃ ∈ Sneg := by rw [hSneg_eq]; simp
          have hk₄_mem : k₄ ∈ Sneg := by rw [hSneg_eq]; simp
          have hk₁_lt : x₂.count k₁ < x₁.count k₁ := (Finset.mem_filter.mp hk₁_mem).2
          have hk₂_lt : x₂.count k₂ < x₁.count k₂ := (Finset.mem_filter.mp hk₂_mem).2
          have hk₃_lt : x₁.count k₃ < x₂.count k₃ := (Finset.mem_filter.mp hk₃_mem).2
          have hk₄_lt : x₁.count k₄ < x₂.count k₄ := (Finset.mem_filter.mp hk₄_mem).2
          have hfor1 := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk₁_lt
          have hfor2 := eq_some_or_eq_some_of_count_add_one_le hAna hX₁ hs₁_len hp₁_len
            hX₂ hs₂ hs₂_len hp₂ hp₂_len hk₂_lt
          have hfor3 := eq_some_or_eq_some_of_count_add_one_le hAna.symm hX₂ hs₂_len hp₂_len
            hX₁ hs₁ hs₁_len hp₁ hp₁_len hk₃_lt
          have hfor4 := eq_some_or_eq_some_of_count_add_one_le hAna.symm hX₂ hs₂_len hp₂_len
            hX₁ hs₁ hs₁_len hp₁ hp₁_len hk₄_lt
          have hpair₂ : (a₂ = some k₁ ∧ b₂ = some k₂) ∨ (a₂ = some k₂ ∧ b₂ = some k₁) := by
            rcases hfor1 with ha | hb <;> rcases hfor2 with ha' | hb'
            · exact absurd (Option.some.inj (ha.symm.trans ha')) hne12
            · exact Or.inl ⟨ha, hb'⟩
            · exact Or.inr ⟨ha', hb⟩
            · exact absurd (Option.some.inj (hb.symm.trans hb')) hne12
          have hpair₁ : (a₁ = some k₃ ∧ b₁ = some k₄) ∨ (a₁ = some k₄ ∧ b₁ = some k₃) := by
            rcases hfor3 with ha | hb <;> rcases hfor4 with ha' | hb'
            · exact absurd (Option.some.inj (ha.symm.trans ha')) hne34
            · exact Or.inl ⟨ha, hb'⟩
            · exact Or.inr ⟨ha', hb⟩
            · exact absurd (Option.some.inj (hb.symm.trans hb')) hne34
          have hne13 : k₁ ≠ k₃ := fun h ↦ hdisj_pos_neg k₁ ⟨hk₁_mem, h ▸ hk₃_mem⟩
          have hne14 : k₁ ≠ k₄ := fun h ↦ hdisj_pos_neg k₁ ⟨hk₁_mem, h ▸ hk₄_mem⟩
          have hne23 : k₂ ≠ k₃ := fun h ↦ hdisj_pos_neg k₂ ⟨hk₂_mem, h ▸ hk₃_mem⟩
          have hne24 : k₂ ≠ k₄ := fun h ↦ hdisj_pos_neg k₂ ⟨hk₂_mem, h ▸ hk₄_mem⟩
          have hk₁_eq : x₁.count k₁ = x₂.count k₁ + 1 := by have := (hsmall k₁).1; omega
          have hk₂_eq : x₁.count k₂ = x₂.count k₂ + 1 := by have := (hsmall k₂).1; omega
          have hk₃_eq : x₂.count k₃ = x₁.count k₃ + 1 := by have := (hsmall k₃).2; omega
          have hk₄_eq : x₂.count k₄ = x₁.count k₄ + 1 := by have := (hsmall k₄).2; omega
          have hother : ∀ m : Fin 8, m ≠ k₁ → m ≠ k₂ → m ≠ k₃ → m ≠ k₄ →
              x₁.count m = x₂.count m := by
            intro m hm1 hm2 hm3 hm4
            have hm_p : m ∉ Spos := by
              rw [hSpos_eq, Finset.mem_insert, Finset.mem_singleton]
              exact not_or.mpr ⟨hm1, hm2⟩
            have hm_n : m ∉ Sneg := by
              rw [hSneg_eq, Finset.mem_insert, Finset.mem_singleton]
              exact not_or.mpr ⟨hm3, hm4⟩
            simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ,
              true_and, not_lt] at hm_p hm_n
            omega
          have ha₁s : a₁.isSome := by rcases hpair₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
          have hb₁s : b₁.isSome := by rcases hpair₁ with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
          have ha₂s : a₂.isSome := by rcases hpair₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
          have hb₂s : b₂.isSome := by rcases hpair₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
          have hne_a₁b₂ : a₁ ≠ b₂ := by
            rcases hpair₁ with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases hpair₂ with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
              rw [ha, hb] <;> intro heq_ab <;> have hval := Option.some.inj heq_ab
            · exact hne23 hval.symm
            · exact hne13 hval.symm
            · exact hne24 hval.symm
            · exact hne14 hval.symm
          have hne_a₂b₁ : a₂ ≠ b₁ := by
            rcases hpair₁ with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases hpair₂ with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              rw [ha, hb] <;> intro heq_ab <;> have hval := Option.some.inj heq_ab
            · exact hne14 hval
            · exact hne24 hval
            · exact hne13 hval
            · exact hne23 hval
          refine ⟨true, true, true, true, ?_,
            fun _ ↦ hb₁s, fun _ ↦ ha₁s, fun _ ↦ hb₂s, fun _ ↦ ha₂s,
            fun _ _ ↦ hne_a₁b₂, fun _ _ ↦ hne_a₂b₁⟩
          exact isAnagram_two_two_lr hne12 hne34 hne13 hne14 hne23 hne24
            hk₁_eq hk₂_eq hk₃_eq hk₄_eq hother b₁ a₁ b₂ a₂ hpair₁ hpair₂

/-- Ordered version of Lemma 3, choosing
`xHat₁ ∈ {x₁, x₁ a₁, b₁ x₁, b₁ x₁ a₁}` and `xHat₂ ∈ {x₂, x₂ a₂, b₂ x₂, b₂ x₂ a₂}` with
`xHat₁ ~ xHat₂` and ensuring that `a_1` and `b_2` cannot simultaneously be selected when
`a_1 = b_2`. -/
theorem exists_hat_isAnagram_ordered {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₁ b₁ a₂ b₂ : Option (Fin 8)}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁)
    (hs₁ : s₁ <:+ optCrSubst b₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁ : p₁ <+: optCrSubst a₁) (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12) :
    ∃ (useB₁ useA₁ useB₂ useA₂ : Bool),
      ((if useB₁ then b₁.toList else []) ++ x₁ ++
        (if useA₁ then a₁.toList else [])).IsAnagram
          ((if useB₂ then b₂.toList else []) ++ x₂ ++
            (if useA₂ then a₂.toList else [])) ∧
      (useB₁ = true → b₁.isSome) ∧ (useA₁ = true → a₁.isSome) ∧
      (useB₂ = true → b₂.isSome) ∧ (useA₂ = true → a₂.isSome) ∧
      (useA₁ = true → useB₂ = true → a₁ ≠ b₂) := by
  rcases le_total x₂.length x₁.length with hle | hle
  · obtain ⟨uB₁, uA₁, uB₂, uA₂, hana, h1, h2, h3, h4, h5, _⟩ :=
      isAnagram_ordered_of_wlog_ge hAna hX₁ hs₁ hs₁_len hp₁ hp₁_len
        hX₂ hs₂ hs₂_len hp₂ hp₂_len hle
    exact ⟨uB₁, uA₁, uB₂, uA₂, hana, h1, h2, h3, h4, h5⟩
  · obtain ⟨uB₂, uA₂, uB₁, uA₁, hana, hb₂s, ha₂s, hb₁s, ha₁s, _, h5⟩ :=
      isAnagram_ordered_of_wlog_ge hAna.symm hX₂ hs₂ hs₂_len hp₂ hp₂_len
        hX₁ hs₁ hs₁_len hp₁ hp₁_len hle
    exact ⟨uB₁, uA₁, uB₂, uA₂, hana.symm, hb₁s, ha₁s, hb₂s, ha₂s, fun h1 h2 h ↦ h5 h1 h2 h⟩

private lemma isAnagram_hat_swap (uB uA : Bool) (b x a : List (Fin 8)) :
    ((if uB then b else []) ++ x ++ (if uA then a else [])).IsAnagram
      ((if uA then a else []) ++ x ++ (if uB then b else [])) := by
  refine List.isAnagram_iff_count.mpr fun m ↦ ?_
  simp only [List.count_append]
  omega

/-- Lemma 3: under the boundary parsing of Section 3, we can choose words
`xHat₁ ∈ {x_1, x_1 b_1, a_1 x_1, a_1 x_1 b_1}` and `xHat₂ ∈ {x_2, x_2 b_2, a_2 x_2, a_2 x_2 b_2}`
such that `xHat₁ ~ xHat₂`. -/
theorem exists_hat_isAnagram {X₁ X₂ s₁ p₁ x₁ s₂ p₂ x₂ : List (Fin 8)}
    {a₁ b₁ a₂ b₂ : Option (Fin 8)}
    (hAna : X₁.IsAnagram X₂)
    (hX₁ : X₁ = s₁ ++ List.subst crSubst x₁ ++ p₁)
    (hs₁ : s₁ <:+ optCrSubst b₁) (hs₁_len : s₁.length ≤ 12)
    (hp₁ : p₁ <+: optCrSubst a₁) (hp₁_len : p₁.length ≤ 12)
    (hX₂ : X₂ = s₂ ++ List.subst crSubst x₂ ++ p₂)
    (hs₂ : s₂ <:+ optCrSubst b₂) (hs₂_len : s₂.length ≤ 12)
    (hp₂ : p₂ <+: optCrSubst a₂) (hp₂_len : p₂.length ≤ 12) :
    ∃ xHat₁ ∈ [x₁, x₁ ++ b₁.toList, a₁.toList ++ x₁, a₁.toList ++ x₁ ++ b₁.toList],
      ∃ xHat₂ ∈ [x₂, x₂ ++ b₂.toList, a₂.toList ++ x₂, a₂.toList ++ x₂ ++ b₂.toList],
        xHat₁.IsAnagram xHat₂ := by
  obtain ⟨uB₁, uA₁, uB₂, uA₂, hana, _⟩ :=
    exists_hat_isAnagram_ordered hAna hX₁ hs₁ hs₁_len hp₁ hp₁_len hX₂ hs₂ hs₂_len hp₂ hp₂_len
  refine ⟨(if uA₁ then a₁.toList else []) ++ x₁ ++ (if uB₁ then b₁.toList else []), ?_,
    (if uA₂ then a₂.toList else []) ++ x₂ ++ (if uB₂ then b₂.toList else []), ?_, ?_⟩
  · cases uA₁ <;> cases uB₁ <;> simp
  · cases uA₂ <;> cases uB₂ <;> simp
  · exact (isAnagram_hat_swap uB₁ uA₁ b₁.toList x₁ a₁.toList).symm.trans
      (hana.trans (isAnagram_hat_swap uB₂ uA₂ b₂.toList x₂ a₂.toList))

end HatSelection

end Papers.arxiv_2312_16665
