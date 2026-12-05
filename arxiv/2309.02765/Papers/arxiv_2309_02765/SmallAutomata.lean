module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.BrownLazy
public import Mathlib.Computability.RegularExpressions

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Tactic.FinCases

/-!
# Section 7 Small-Automata Perfect Systems (Theorem 8 and Theorem 9)

Formalizes the two 6-state perfect Fibonacci numeration systems of Section 7 (`\label{exper}`,
`main.tex:799-861`):
- **Theorem 8** (`main.tex:816-830`): `L = 0^*(ε | 1 | 10(ε | 0 | 1) 1^* (01^+)^* (ε | 0))`
  (`one0sq`), proved regular, complete, and unambiguous via a value-preserving bijection with
  Brown's lazy representation.
- **Theorem 9** (`main.tex:839-861`): the 6-state DFA `Z` accepting `0^*`-closed binary strings
  with no `11` except possibly at the end and never ending in a positive even number of `0`s,
  proved regular, complete, and unambiguous via a value-preserving bijection with Zeckendorf
  representations.

## Main definitions

- `Papers.arxiv_2309_02765.one0sqRegex`, `Papers.arxiv_2309_02765.one0sqLang`:
  regular expression and language of Theorem 8.
- `Papers.arxiv_2309_02765.dfaZ`, `Papers.arxiv_2309_02765.dfaZLang`:
  6-state DFA `Z` and language of Theorem 9.

## Main results

- `Papers.arxiv_2309_02765.one0sqLang_isRegular`,
  `Papers.arxiv_2309_02765.isPerfectNat_one0sq`: **Theorem 8**.
- `Papers.arxiv_2309_02765.dfaZLang_isRegular`,
  `Papers.arxiv_2309_02765.isPerfectNat_dfaZ`: **Theorem 9**.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Theorem 8 (`main.tex:816-830`): The 6-state `one0sq` system -/

/-- Exact regular expression of **Theorem 8** (`main.tex:817`):
`0^* (ε | 1 | 10(ε | 0 | 1) 1^* (01^+)^* (ε | 0))`. -/
@[expose]
def one0sqRegex : RegularExpression Bool :=
  let c0 : RegularExpression Bool := .char false
  let c1 : RegularExpression Bool := .char true
  c0.star * (1 + c1 + c1 * c0 * (1 + c0 + c1) * c1.star * (c0 * c1 * c1.star).star * (1 + c0))

/-- Language `L` of **Theorem 8** (`main.tex:817`), defined directly via
`RegularExpression.matches'`. -/
@[expose]
def one0sqLang : Language Bool :=
  one0sqRegex.matches'

/-- `one0sqLang` is regular (via `Cslib.Language.IsRegular.regex`). -/
theorem one0sqLang_isRegular : one0sqLang.IsRegular :=
  Cslib.Language.IsRegular.regex one0sqRegex

private theorem mem_c0_star_iff (w : List Bool) :
    w ∈ ((RegularExpression.char false).star).matches' ↔ ∃ k, w = List.replicate k false := by
  rw [RegularExpression.matches'_star, RegularExpression.matches'_char, Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons s ss ih =>
      have hs : s = [false] := by simpa using hL s (by simp)
      have hss := ih (fun t ht ↦ hL t (by simp [ht]))
      rw [hs, List.flatten_cons, hss, List.length_cons, List.replicate_succ]
      rfl
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [false], ?_, ?_⟩
    · induction k with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]
        rfl
    · intro t ht
      rw [List.eq_of_mem_replicate ht]
      rfl

private theorem mem_c1_star_iff (w : List Bool) :
    w ∈ ((RegularExpression.char true).star).matches' ↔ ∃ k, w = List.replicate k true := by
  rw [RegularExpression.matches'_star, RegularExpression.matches'_char, Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons s ss ih =>
      have hs : s = [true] := by simpa using hL s (by simp)
      have hss := ih (fun t ht ↦ hL t (by simp [ht]))
      rw [hs, List.flatten_cons, hss, List.length_cons, List.replicate_succ]
      rfl
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [true], ?_, ?_⟩
    · induction k with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]
        rfl
    · intro t ht
      rw [List.eq_of_mem_replicate ht]
      rfl

private theorem hasNoDoubleZero_append_of_end_true {u v : List Bool}
    (hu : HasNoDoubleZero u) (hv : HasNoDoubleZero v)
    (hend : u = [] ∨ u.getLast? = some true) : HasNoDoubleZero (u ++ v) := by
  induction u with
  | nil => simpa using hv
  | cons a xs ih =>
    cases xs with
    | nil =>
      rcases hend with h | h
      · simp at h
      · simp only [List.getLast?_singleton, Option.some.injEq] at h
        subst h
        simpa using hv
    | cons b ys =>
      have hend' : b :: ys = [] ∨ (b :: ys).getLast? = some true := by
        rcases hend with h | h
        · simp at h
        · exact .inr (by simpa [List.getLast?_cons_cons] using h)
      cases a with
      | true =>
        simp only [List.cons_append, hasNoDoubleZero_cons_true]
        exact ih ((hasNoDoubleZero_cons_true _).mp hu) hend'
      | false =>
        cases b with
        | false => exact False.elim hu
        | true =>
          simp only [List.cons_append, hasNoDoubleZero_cons_false_true]
          have h2 : HasNoDoubleZero (true :: ys ++ v) :=
            ih ((hasNoDoubleZero_cons_false_true ys).mp hu |> (hasNoDoubleZero_cons_true ys).mpr)
              hend'
          simpa using h2

private theorem mem_tailRegex_iff (s : List Bool) :
    let c0 : RegularExpression Bool := .char false
    let c1 : RegularExpression Bool := .char true
    s ∈ (c1.star * (c0 * c1 * c1.star).star * (1 + c0)).matches' ↔ HasNoDoubleZero s := by
  dsimp only
  let c0 : RegularExpression Bool := .char false
  let c1 : RegularExpression Bool := .char true
  let block : RegularExpression Bool := c0 * c1 * c1.star
  have hblock : ∀ w : List Bool,
      w ∈ block.matches' ↔ ∃ k, w = false :: true :: List.replicate k true := by
    intro w
    simp only [block, c0, c1, RegularExpression.matches'_mul, RegularExpression.matches'_char,
      Language.mem_mul, mem_c1_star_iff]
    constructor
    · rintro ⟨a, ha, b, ⟨k, rfl⟩, rfl⟩
      rcases ha with ⟨a1, rfl, a2, rfl, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨[false, true], ⟨[false], rfl, [true], rfl, rfl⟩, List.replicate k true, ⟨k, rfl⟩, rfl⟩
  have hblocks_ndz : ∀ w : List Bool, w ∈ block.star.matches' →
      HasNoDoubleZero w ∧ (w = [] ∨ w.getLast? = some true) := by
    intro w hw
    rw [RegularExpression.matches'_star, Language.mem_kstar] at hw
    obtain ⟨L, rfl, hL⟩ := hw
    induction L with
    | nil => exact ⟨hasNoDoubleZero_nil, .inl rfl⟩
    | cons x xs ih =>
      obtain ⟨k, rfl⟩ := (hblock x).mp (hL x (by simp))
      obtain ⟨hxs_ndz, hxs_end⟩ := ih (fun t ht ↦ hL t (by simp [ht]))
      have hx_ndz : HasNoDoubleZero (false :: true :: List.replicate k true) := by
        rw [hasNoDoubleZero_cons_false_true]
        clear hL ih hxs_ndz hxs_end
        induction k with
        | zero => exact hasNoDoubleZero_nil
        | succ m ihm => simp [List.replicate_succ, ihm]
      have hx_end : (false :: true :: List.replicate k true).getLast? = some true := by
        clear hL ih hxs_ndz hxs_end hx_ndz
        induction k with
        | zero => rfl
        | succ m _ =>
          have h1 : false :: true :: List.replicate (m + 1) true =
              (false :: true :: List.replicate m true) ++ [true] := by
            rw [List.replicate_succ']; rfl
          rw [h1, List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
      refine ⟨hasNoDoubleZero_append_of_end_true hx_ndz hxs_ndz (.inr hx_end), ?_⟩
      rcases hxs_end with hnil | hlast
      · rw [List.flatten_cons, hnil, List.append_nil]; exact .inr hx_end
      · rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hlast)]
        exact .inr hlast
  constructor
  · intro hs
    simp only [RegularExpression.matches'_mul, RegularExpression.matches'_add,
      RegularExpression.matches'_epsilon, RegularExpression.matches'_char, Language.mem_mul,
      Language.mem_add, Language.mem_one, mem_c1_star_iff] at hs
    obtain ⟨ab, ⟨a, ⟨k, rfl⟩, b, hb, rfl⟩, c, hc, rfl⟩ := hs
    obtain ⟨hb_ndz, hb_end⟩ := hblocks_ndz b hb
    have ha_ndz : HasNoDoubleZero (List.replicate k true) := by
      clear hb hb_ndz hb_end hc
      induction k with
      | zero => exact hasNoDoubleZero_nil
      | succ m ihm => simp [List.replicate_succ, ihm]
    have ha_end : List.replicate k true = [] ∨ (List.replicate k true).getLast? = some true := by
      cases k with
      | zero => exact .inl rfl
      | succ m =>
        right
        rw [List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
    have hab_ndz := hasNoDoubleZero_append_of_end_true ha_ndz hb_ndz ha_end
    have hab_end : List.replicate k true ++ b = [] ∨
        (List.replicate k true ++ b).getLast? = some true := by
      rcases hb_end with rfl | hb_last
      · simpa using ha_end
      · right
        rw [List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hb_last)]
        exact hb_last
    have hc_ndz : HasNoDoubleZero c := by
      rcases hc with rfl | rfl <;> simp
    exact hasNoDoubleZero_append_of_end_true hab_ndz hc_ndz hab_end
  · -- Converse: any `HasNoDoubleZero s` is matched by `1* (01+)* (ε|0)`.
    have hnil_kstar : ([] : List Bool) ∈ KStar.kstar block.matches' :=
      Language.mem_kstar.mpr ⟨[], rfl, by simp⟩
    have hfrom_zero : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → HasNoDoubleZero w →
        (w = [] ∨ w.head? = some false) →
        w ∈ (block.star * (1 + c0)).matches' := by
      intro n
      induction n with
      | zero =>
        intro w hlen _ _
        have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hw
        simp only [RegularExpression.matches'_mul, RegularExpression.matches'_add,
          RegularExpression.matches'_epsilon, RegularExpression.matches'_star, Language.mem_mul,
          Language.mem_add, Language.mem_one]
        exact ⟨[], hnil_kstar, [], .inl rfl, rfl⟩
      | succ m ih =>
        intro w hlen hndz hhead
        cases w with
        | nil =>
          simp only [RegularExpression.matches'_mul, RegularExpression.matches'_add,
            RegularExpression.matches'_epsilon, RegularExpression.matches'_star, Language.mem_mul,
            Language.mem_add, Language.mem_one]
          exact ⟨[], hnil_kstar, [], .inl rfl, rfl⟩
        | cons a xs =>
          have ha : a = false := by
            rcases hhead with h | h
            · simp at h
            · simpa using h
          subst ha
          cases xs with
          | nil =>
            simp only [c0, RegularExpression.matches'_mul, RegularExpression.matches'_add,
              RegularExpression.matches'_epsilon, RegularExpression.matches'_char,
              RegularExpression.matches'_star, Language.mem_mul, Language.mem_add, Language.mem_one]
            exact ⟨[], hnil_kstar, [false], .inr rfl, rfl⟩
          | cons b ys =>
            cases b with
            | false => exact False.elim hndz
            | true =>
              -- Peel off all leading `true`s from `ys`: `ys = replicate k true ++ rest`.
              have hpeel : ∀ zs : List Bool, ∃ k rest,
                  zs = List.replicate k true ++ rest ∧ (rest = [] ∨ rest.head? = some false) := by
                intro zs
                induction zs with
                | nil => exact ⟨0, [], rfl, .inl rfl⟩
                | cons d ds ihd =>
                  cases d with
                  | false => exact ⟨0, false :: ds, rfl, .inr rfl⟩
                  | true =>
                    obtain ⟨k, rest, hrest, hhd⟩ := ihd
                    exact ⟨k + 1, rest, by rw [List.replicate_succ, List.cons_append, ← hrest], hhd⟩
              obtain ⟨k, rest, hys_eq, hrest_hd⟩ := hpeel ys
              have hndz_ys : HasNoDoubleZero ys := (hasNoDoubleZero_cons_false_true ys).mp hndz
              have hndz_rest : HasNoDoubleZero rest := by
                rw [hys_eq] at hndz_ys
                clear hlen hndz hys_eq hrest_hd ih
                induction k with
                | zero => simpa using hndz_ys
                | succ r ihr =>
                  rw [List.replicate_succ, List.cons_append, hasNoDoubleZero_cons_true] at hndz_ys
                  exact ihr hndz_ys
              have hrest_len : rest.length ≤ m := by
                have h1 := congrArg List.length hys_eq
                simp only [List.length_append, List.length_replicate] at h1
                simp only [List.length_cons] at hlen
                omega
              have hrest_mem := ih rest hrest_len hndz_rest hrest_hd
              simp only [RegularExpression.matches'_mul, RegularExpression.matches'_star,
                Language.mem_mul] at hrest_mem ⊢
              obtain ⟨u, hu, v, hv, hrest_uv⟩ := hrest_mem
              refine ⟨(false :: true :: List.replicate k true) ++ u, ?_, v, hv, ?_⟩
              · rw [Language.mem_kstar] at hu ⊢
                obtain ⟨L, rfl, hL⟩ := hu
                refine ⟨(false :: true :: List.replicate k true) :: L, rfl, fun t ht ↦ ?_⟩
                simp only [List.mem_cons] at ht
                rcases ht with rfl | ht
                · exact (hblock _).mpr ⟨k, rfl⟩
                · exact hL t ht
              · rw [List.append_assoc, hrest_uv, List.cons_append, List.cons_append, ← hys_eq]
    intro hndz
    -- Peel off leading `true`s of `s`: `s = replicate k true ++ rest`.
    have hpeel : ∀ zs : List Bool, ∃ k rest,
        zs = List.replicate k true ++ rest ∧ (rest = [] ∨ rest.head? = some false) := by
      intro zs
      induction zs with
      | nil => exact ⟨0, [], rfl, .inl rfl⟩
      | cons d ds ihd =>
        cases d with
        | false => exact ⟨0, false :: ds, rfl, .inr rfl⟩
        | true =>
          obtain ⟨k, rest, hrest, hhd⟩ := ihd
          exact ⟨k + 1, rest, by rw [List.replicate_succ, List.cons_append, ← hrest], hhd⟩
    obtain ⟨k, rest, hs_eq, hrest_hd⟩ := hpeel s
    have hndz_rest : HasNoDoubleZero rest := by
      rw [hs_eq] at hndz
      clear hs_eq hrest_hd
      induction k with
      | zero => simpa using hndz
      | succ r ihr =>
        rw [List.replicate_succ, List.cons_append, hasNoDoubleZero_cons_true] at hndz
        exact ihr hndz
    have hrest_mem := hfrom_zero rest.length rest le_rfl hndz_rest hrest_hd
    simp only [RegularExpression.matches'_mul, Language.mem_mul] at hrest_mem ⊢
    obtain ⟨u, hu, v, hv, hrest_uv⟩ := hrest_mem
    refine ⟨List.replicate k true ++ u, ⟨List.replicate k true, (mem_c1_star_iff _).mpr ⟨k, rfl⟩,
      u, hu, rfl⟩, v, hv, ?_⟩
    rw [List.append_assoc, hrest_uv, ← hs_eq]

/-- Explicit leading-zero-stripped characterization of `one0sqLang`. -/
theorem mem_one0sqLang_iff (w : List Bool) :
    w ∈ one0sqLang ↔
      match stripLeadingZeros w with
      | [] => True
      | [true] => True
      | [true, false] => True
      | true :: false :: false :: s => HasNoDoubleZero s
      | true :: false :: true :: s => HasNoDoubleZero s
      | _ => False := by
  let c0 : RegularExpression Bool := .char false
  let c1 : RegularExpression Bool := .char true
  let tail : RegularExpression Bool := c1.star * (c0 * c1 * c1.star).star * (1 + c0)
  let body : RegularExpression Bool := 1 + c1 + c1 * c0 * (1 + c0 + c1) * tail
  have hbody_nozero : ∀ x : List Bool, x ∈ body.matches' → NoLeadingZero x := by
    intro x hx
    simp only [body, c0, c1, RegularExpression.matches'_add, RegularExpression.matches'_epsilon,
      RegularExpression.matches'_char, RegularExpression.matches'_mul, Language.mem_add,
      Language.mem_one, Language.mem_mul] at hx
    rcases hx with (rfl | rfl) | ⟨a, ha, _, _, rfl⟩
    · exact noLeadingZero_nil
    · exact noLeadingZero_cons_true []
    · rcases ha with ⟨a1, ⟨_, rfl, _, rfl, rfl⟩, _, _, rfl⟩
      exact noLeadingZero_cons_true _
  have hstrip_eq : w ∈ one0sqLang ↔ stripLeadingZeros w ∈ body.matches' := by
    have h1 : one0sqRegex.matches' = (c0.star * body).matches' := by
      simp only [one0sqRegex, body, tail, c0, c1, RegularExpression.matches'_mul,
        RegularExpression.matches'_add, mul_assoc]
    rw [one0sqLang, h1, RegularExpression.matches'_mul, Language.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨k, rfl⟩ := (mem_c0_star_iff a).mp ha
      rw [stripLeadingZeros_replicate_false_append, hbody_nozero b hb]
      exact hb
    · intro hb
      obtain ⟨k, hk⟩ := exists_replicate_false_append_strip w
      exact ⟨List.replicate k false, (mem_c0_star_iff _).mpr ⟨k, rfl⟩,
        stripLeadingZeros w, hb, hk.symm⟩
  rw [hstrip_eq]
  have hbody_char : ∀ x : List Bool, x ∈ body.matches' ↔
      match x with
      | [] => True
      | [true] => True
      | [true, false] => True
      | true :: false :: false :: s => HasNoDoubleZero s
      | true :: false :: true :: s => HasNoDoubleZero s
      | _ => False := by
    intro x
    have htail : ∀ s : List Bool, s ∈ tail.matches' ↔ HasNoDoubleZero s := mem_tailRegex_iff
    have hmul : x ∈ body.matches' ↔
        x = [] ∨ x = [true] ∨
        ∃ s : List Bool, HasNoDoubleZero s ∧
          (x = true :: false :: s ∨ x = true :: false :: false :: s ∨
            x = true :: false :: true :: s) := by
      simp only [body, c0, c1, RegularExpression.matches'_add, RegularExpression.matches'_epsilon,
        RegularExpression.matches'_char, RegularExpression.matches'_mul, Language.mem_add,
        Language.mem_one, Language.mem_mul, htail]
      constructor
      · rintro ((rfl | rfl) | ⟨p, ⟨q, ⟨a, rfl, b, rfl, rfl⟩, r, hr, rfl⟩, s, hs, rfl⟩)
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · right; right
          refine ⟨s, hs, ?_⟩
          rcases hr with (rfl | rfl) | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
      · rintro (rfl | rfl | ⟨s, hs, hx⟩)
        · exact .inl (.inl rfl)
        · exact .inl (.inr rfl)
        · right
          rcases hx with rfl | rfl | rfl
          · exact ⟨[true, false], ⟨[true, false], ⟨[true], rfl, [false], rfl, rfl⟩,
              [], .inl (.inl rfl), by simp⟩, s, hs, rfl⟩
          · exact ⟨[true, false, false], ⟨[true, false], ⟨[true], rfl, [false], rfl, rfl⟩,
              [false], .inl (.inr rfl), rfl⟩, s, hs, rfl⟩
          · exact ⟨[true, false, true], ⟨[true, false], ⟨[true], rfl, [false], rfl, rfl⟩,
              [true], .inr rfl, rfl⟩, s, hs, rfl⟩
    rw [hmul]
    cases x with
    | nil => simp
    | cons a xs =>
      cases a with
      | false => simp
      | true =>
        cases xs with
        | nil => simp
        | cons b ys =>
          cases b with
          | true => simp
          | false =>
            cases ys with
            | nil => simp
            | cons c zs =>
              cases c with
              | false =>
                simp only [reduceCtorEq, false_or, List.cons.injEq, true_and]
                constructor
                · rintro ⟨s, hs, h1 | h2 | h3⟩
                  · subst h1
                    cases zs with
                    | nil => exact hasNoDoubleZero_nil
                    | cons d ds =>
                      cases d with
                      | false => exact False.elim hs
                      | true =>
                        exact (hasNoDoubleZero_cons_true ds).mpr
                          ((hasNoDoubleZero_cons_false_true ds).mp hs)
                  · subst h2; exact hs
                  · simp at h3
                · intro hzs
                  exact ⟨zs, hzs, .inr (.inl rfl)⟩
              | true =>
                simp only [reduceCtorEq, false_or, List.cons.injEq, true_and]
                constructor
                · rintro ⟨s, hs, h1 | h2 | h3⟩
                  · subst h1; exact (hasNoDoubleZero_cons_true zs).mp hs
                  · simp at h2
                  · subst h3; exact hs
                · intro hzs
                  exact ⟨zs, hzs, .inr (.inr rfl)⟩
  exact hbody_char (stripLeadingZeros w)

/-- Value-preserving bijection from stripped Brown lazy strings to stripped `one0sq` strings:
replaces a leading `11` by `100`. -/
@[expose]
def lazyToOne0sq : List Bool → List Bool
  | true :: true :: s => true :: false :: false :: s
  | w => w

/-- Inverse map from stripped `one0sq` strings to stripped Brown lazy strings:
replaces a leading `100` by `11`. -/
@[expose]
def one0sqToLazy : List Bool → List Bool
  | true :: false :: false :: s => true :: true :: s
  | w => w

private theorem fibVal_lazyToOne0sq (w : List Bool) : fibVal (lazyToOne0sq w) = fibVal w := by
  cases w with
  | nil => rfl
  | cons a xs =>
    cases a with
    | false => rfl
    | true =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        cases b with
        | false => rfl
        | true =>
          simp only [lazyToOne0sq, fibVal_cons_true, fibVal_cons_false, List.length_cons]
          have hfib : Nat.fib (ys.length + 1 + 1 + 2) =
              Nat.fib (ys.length + 2) + Nat.fib (ys.length + 1 + 2) := by
            have h1 : ys.length + 1 + 1 + 2 = (ys.length + 2) + 2 := by omega
            have h2 : ys.length + 2 + 1 = ys.length + 1 + 2 := by omega
            rw [h1, Nat.fib_add_two, h2]
          omega

private theorem fibVal_one0sqToLazy (w : List Bool) : fibVal (one0sqToLazy w) = fibVal w := by
  cases w with
  | nil => rfl
  | cons a xs =>
    cases a with
    | false => rfl
    | true =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        cases b with
        | true => rfl
        | false =>
          cases ys with
          | nil => rfl
          | cons c zs =>
            cases c with
            | true => rfl
            | false =>
              simp only [one0sqToLazy, fibVal_cons_true, fibVal_cons_false, List.length_cons]
              have hfib : Nat.fib (zs.length + 1 + 1 + 2) =
                  Nat.fib (zs.length + 2) + Nat.fib (zs.length + 1 + 2) := by
                have h1 : zs.length + 1 + 1 + 2 = (zs.length + 2) + 2 := by omega
                have h2 : zs.length + 2 + 1 = zs.length + 1 + 2 := by omega
                rw [h1, Nat.fib_add_two, h2]
              omega

/-- **Theorem 8 (`main.tex:816-830`)**:
The language `L = 0^*(ε | 1 | 10(ε | 0 | 1) 1^* (01^+)^* (ε | 0))` is complete and unambiguous
(perfect) for `ℕ`. -/
theorem isPerfectNat_one0sq : IsPerfectNat one0sqLang := by
  refine ⟨fun n ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨hno, hndz, hfv⟩ := brownLazyRep_spec n
    set u := brownLazyRep n
    refine ⟨lazyToOne0sq u, ?_, (fibVal_lazyToOne0sq u).trans hfv⟩
    rw [mem_one0sqLang_iff]
    cases hu : u with
    | nil => simp [lazyToOne0sq]
    | cons a xs =>
      cases a with
      | false =>
        rw [hu] at hno
        have := (noLeadingZero_iff_nil_or_cons_true _).mp hno
        simp at this
      | true =>
        cases xs with
        | nil => simp [lazyToOne0sq]
        | cons b ys =>
          cases b with
          | true =>
            rw [hu, hasNoDoubleZero_cons_true, hasNoDoubleZero_cons_true] at hndz
            simpa [lazyToOne0sq] using hndz
          | false =>
            cases ys with
            | nil => simp [lazyToOne0sq]
            | cons c zs =>
              cases c with
              | false => rw [hu, hasNoDoubleZero_cons_true] at hndz; exact False.elim hndz
              | true =>
                rw [hu, hasNoDoubleZero_cons_true, hasNoDoubleZero_cons_false_true] at hndz
                simpa [lazyToOne0sq] using hndz
  · rw [mem_one0sqLang_iff] at hx hy
    have hmem_lazy : ∀ w : List Bool,
        (match stripLeadingZeros w with
          | [] => True
          | [true] => True
          | [true, false] => True
          | true :: false :: false :: s => HasNoDoubleZero s
          | true :: false :: true :: s => HasNoDoubleZero s
          | _ => False) →
        one0sqToLazy (stripLeadingZeros w) ∈ brownLazyLang ∧
        NoLeadingZero (one0sqToLazy (stripLeadingZeros w)) ∧
        lazyToOne0sq (one0sqToLazy (stripLeadingZeros w)) = stripLeadingZeros w := by
      intro w hw
      cases hsw : stripLeadingZeros w with
      | nil =>
        refine ⟨?_, noLeadingZero_nil, rfl⟩
        change HasNoDoubleZero (stripLeadingZeros [])
        simp
      | cons a xs =>
        rw [hsw] at hw
        cases a with
        | false => exact False.elim hw
        | true =>
          cases xs with
          | nil =>
            refine ⟨?_, noLeadingZero_cons_true [], rfl⟩
            change HasNoDoubleZero (stripLeadingZeros [true])
            simp
          | cons b ys =>
            cases b with
            | true => exact False.elim hw
            | false =>
              cases ys with
              | nil =>
                refine ⟨?_, noLeadingZero_cons_true [false], rfl⟩
                change HasNoDoubleZero (stripLeadingZeros [true, false])
                simp
              | cons c zs =>
                cases c with
                | false =>
                  refine ⟨?_, noLeadingZero_cons_true _, rfl⟩
                  change HasNoDoubleZero (stripLeadingZeros (true :: true :: zs))
                  simpa using hw
                | true =>
                  refine ⟨?_, noLeadingZero_cons_true _, rfl⟩
                  change HasNoDoubleZero (stripLeadingZeros (true :: false :: true :: zs))
                  simpa using hw
    obtain ⟨hxL, _, hxInv⟩ := hmem_lazy x hx
    obtain ⟨hyL, _, hyInv⟩ := hmem_lazy y hy
    have hfv : fibVal (one0sqToLazy (stripLeadingZeros x)) =
        fibVal (one0sqToLazy (stripLeadingZeros y)) := by
      rw [fibVal_one0sqToLazy, fibVal_one0sqToLazy, fibVal_stripLeadingZeros,
        fibVal_stripLeadingZeros, hxy]
    have heq_lazy := isPerfectNat_brownLazy.2 _ hxL _ hyL hfv
    have hnx := (hmem_lazy x hx).2.1
    have hny := (hmem_lazy y hy).2.1
    change stripLeadingZeros (one0sqToLazy (stripLeadingZeros x)) =
      stripLeadingZeros (one0sqToLazy (stripLeadingZeros y)) at heq_lazy
    rw [hnx, hny] at heq_lazy
    change stripLeadingZeros x = stripLeadingZeros y
    rw [← hxInv, ← hyInv, heq_lazy]

/-! ## Theorem 9 (`main.tex:839-861`): The 6-state DFA `Z` -/

/-- Exact 6-state DFA `Z` of **Theorem 9** (`main.tex:839-861`):
- state `0` (accept): leading `0*`;
- state `1` (accept): ended in single `1` (no `11`);
- state `2` (accept): ended in `11` (no earlier `11`);
- state `3` (accept): after at least one `1`, odd number of trailing `0`s;
- state `4` (reject): after at least one `1`, positive even number of trailing `0`s;
- state `5` (reject/dead): `11` occurred before the end. -/
@[expose]
def dfaZ : DFA Bool (Fin 6) where
  step s b :=
    match s.val, b with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 3
    | 1, true => 2
    | 2, _ => 5
    | 3, false => 4
    | 3, true => 1
    | 4, false => 3
    | 4, true => 1
    | _, _ => 5
  start := 0
  accept := {s | s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3}

/-- Language accepted by the 6-state DFA `Z` (Theorem 9, `main.tex:839-841`). -/
@[expose]
def dfaZLang : Language Bool :=
  dfaZ.accepts

/-- `dfaZLang` is regular (accepted by the 6-state DFA `dfaZ`). -/
theorem dfaZLang_isRegular : dfaZLang.IsRegular :=
  ⟨Fin 6, inferInstance, dfaZ, rfl⟩

/-- Count leading `false` (`0`) digits of a binary string. -/
@[expose]
def leadingZerosCount : List Bool → ℕ
  | [] => 0
  | false :: xs => leadingZerosCount xs + 1
  | true :: _ => 0

/-- Count trailing `false` (`0`) digits of a binary string. -/
@[expose]
def trailingZeros (w : List Bool) : ℕ :=
  leadingZerosCount w.reverse

private theorem trailingZeros_nil : trailingZeros [] = 0 := rfl

private theorem trailingZeros_append_true (w : List Bool) :
    trailingZeros (w ++ [true]) = 0 := by
  simp [trailingZeros, leadingZerosCount]

private theorem trailingZeros_append_false (w : List Bool) :
    trailingZeros (w ++ [false]) = trailingZeros w + 1 := by
  simp [trailingZeros, leadingZerosCount]

private theorem dfaZ_eval_invariant (w : List Bool) :
    let u := stripLeadingZeros w
    match (dfaZ.eval w).val with
    | 0 => u = []
    | 1 => IsZeckendorfWord u ∧ ∃ p, u = p ++ [true] ∧ (p = [] ∨ p.getLast? = some false)
    | 2 => ∃ p, u = p ++ [true, true] ∧ IsZeckendorfWord (p ++ [true])
    | 3 => IsZeckendorfWord u ∧ u ≠ [] ∧ Odd (trailingZeros u)
    | 4 => IsZeckendorfWord u ∧ u ≠ [] ∧ 0 < trailingZeros u ∧ Even (trailingZeros u)
    | _ =>
      ¬ IsZeckendorfWord u ∧ ¬ ∃ p, u = p ++ [true, true] ∧ IsZeckendorfWord (p ++ [true]) := by
  have hzk_append_false :
      ∀ {x : List Bool}, IsZeckendorfWord (x ++ [false]) ↔ IsZeckendorfWord x := by
    intro x
    induction x with
    | nil => simp
    | cons a xs ih =>
      cases a with
      | false => simpa using ih
      | true =>
        cases xs with
        | nil => simp
        | cons b ys =>
          cases b with
          | true => simp
          | false => simpa using ih
  have hzk_append_true : ∀ {x : List Bool},
      IsZeckendorfWord (x ++ [true]) ↔ IsZeckendorfWord x ∧ (x = [] ∨ x.getLast? = some false) := by
    intro x
    induction x with
    | nil => simp
    | cons a xs ih =>
      cases xs with
      | nil =>
        cases a <;> simp
      | cons b ys =>
        cases a with
        | false =>
          simpa [List.getLast?_cons_cons] using ih
        | true =>
          cases b with
          | true => simp
          | false =>
            have h1 := ih
            simp only [List.cons_append, isZeckendorfWord_cons_true_false,
              isZeckendorfWord_cons_false, List.getLast?_cons_cons] at h1 ⊢
            simpa using h1
  induction w using List.reverseRecOn with
  | nil => simp [dfaZ]
  | append_singleton ws b ih =>
    have hu : stripLeadingZeros (ws ++ [b]) =
        if stripLeadingZeros ws = [] then (if b then [true] else [])
        else stripLeadingZeros ws ++ [b] := by
      clear ih
      induction ws with
      | nil => cases b <;> simp
      | cons a xs iha =>
        cases a
        · rw [List.cons_append, stripLeadingZeros_cons_false, stripLeadingZeros_cons_false, iha]
        · simp
    have heval : dfaZ.eval (ws ++ [b]) = dfaZ.step (dfaZ.eval ws) b :=
      DFA.eval_append_singleton dfaZ ws b
    set u0 := stripLeadingZeros ws
    change (match (dfaZ.eval (ws ++ [b])).val with
      | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | _ => _)
    rw [heval, hu]
    generalize dfaZ.eval ws = q at ih ⊢
    fin_cases q <;> cases b <;> simp only [dfaZ, Fin.isValue] at ih ⊢
    · -- q = 0, false -> 0
      simp [ih]
    · -- q = 0, true -> 1
      simp only [ih, ↓reduceIte]
      exact ⟨isZeckendorfWord_singleton true, [], rfl, .inl rfl⟩
    · -- q = 1, false -> 3
      obtain ⟨hzk, p, hp, _⟩ := ih
      have hu0_ne : u0 ≠ [] := by rw [hp]; simp
      simp only [hu0_ne, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      refine ⟨hzk_append_false.mpr hzk, ?_⟩
      rw [trailingZeros_append_false, hp, trailingZeros_append_true]
      exact ⟨0, rfl⟩
    · -- q = 1, true -> 2
      obtain ⟨hzk, p, hp, _⟩ := ih
      have hu0_ne : u0 ≠ [] := by rw [hp]; simp
      simp only [hu0_ne, ↓reduceIte]
      refine ⟨p, ?_, ?_⟩
      · rw [hp, List.append_assoc]; rfl
      · rwa [← hp]
    · -- q = 2, false -> 5
      obtain ⟨p, hp, _⟩ := ih
      have hu0_ne : u0 ≠ [] := by rw [hp]; simp
      simp only [hu0_ne, ↓reduceIte]
      constructor
      · intro hzk
        have h1 : IsZeckendorfWord (p ++ [true, true]) := by
          rw [← hp]; exact hzk_append_false.mp hzk
        have h2 : IsZeckendorfWord ((p ++ [true]) ++ [true]) := by
          simpa [List.append_assoc] using h1
        have h3 := (hzk_append_true.mp h2).2
        simp at h3
      · rintro ⟨q', hq', _⟩
        have hlast := congrArg List.getLast? hq'
        simp at hlast
    · -- q = 2, true -> 5
      obtain ⟨p, hp, _⟩ := ih
      have hu0_ne : u0 ≠ [] := by rw [hp]; simp
      simp only [hu0_ne, ↓reduceIte]
      constructor
      · intro hzk
        have h1 : IsZeckendorfWord (p ++ [true, true]) := by
          rw [← hp]; exact (hzk_append_true.mp hzk).1
        have h2 : IsZeckendorfWord ((p ++ [true]) ++ [true]) := by
          simpa [List.append_assoc] using h1
        have h3 := (hzk_append_true.mp h2).2
        simp at h3
      · rintro ⟨q', hq', hzk'⟩
        have hq'eq : q' = p ++ [true] := by
          have h1 : q' ++ [true, true] = (p ++ [true]) ++ [true, true] := by
            rw [← hq', hp]
            simp [List.append_assoc]
          exact List.append_inj_left' h1 rfl
        rw [hq'eq] at hzk'
        have h3 := (hzk_append_true.mp hzk').2
        simp at h3
    · -- q = 3, false -> 4
      obtain ⟨hzk, hu0_ne, hodd⟩ := ih
      simp only [hu0_ne, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      refine ⟨hzk_append_false.mpr hzk, ?_, ?_⟩
      · rw [trailingZeros_append_false]; omega
      · rw [trailingZeros_append_false]
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
    · -- q = 3, true -> 1
      obtain ⟨hzk, hu0_ne, hodd⟩ := ih
      have hlast0 : u0.getLast? = some false := by
        cases hrev : u0.reverse with
        | nil => exact False.elim (hu0_ne (List.reverse_eq_nil_iff.mp hrev))
        | cons c cs =>
          have hgl : u0.getLast? = some c := by
            rw [← List.head?_reverse, hrev]; rfl
          cases c with
          | false => exact hgl
          | true =>
            have ht0 : trailingZeros u0 = 0 := by
              simp [trailingZeros, hrev, leadingZerosCount]
            rw [ht0] at hodd
            obtain ⟨k, hk⟩ := hodd
            omega
      simp only [hu0_ne, ↓reduceIte]
      exact ⟨hzk_append_true.mpr ⟨hzk, .inr hlast0⟩, u0, rfl, .inr hlast0⟩
    · -- q = 4, false -> 3
      obtain ⟨hzk, hu0_ne, _, heven⟩ := ih
      simp only [hu0_ne, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      refine ⟨hzk_append_false.mpr hzk, ?_⟩
      rw [trailingZeros_append_false]
      obtain ⟨k, hk⟩ := heven
      exact ⟨k, by omega⟩
    · -- q = 4, true -> 1
      obtain ⟨hzk, hu0_ne, hpos, _⟩ := ih
      have hlast0 : u0.getLast? = some false := by
        cases hrev : u0.reverse with
        | nil => exact False.elim (hu0_ne (List.reverse_eq_nil_iff.mp hrev))
        | cons c cs =>
          have hgl : u0.getLast? = some c := by rw [← List.head?_reverse, hrev]; rfl
          cases c with
          | false => exact hgl
          | true =>
            have ht0 : trailingZeros u0 = 0 := by
              simp [trailingZeros, hrev, leadingZerosCount]
            omega
      simp only [hu0_ne, ↓reduceIte]
      exact ⟨hzk_append_true.mpr ⟨hzk, .inr hlast0⟩, u0, rfl, .inr hlast0⟩
    · -- q = 5, false -> 5
      obtain ⟨hnzk, hnend⟩ := ih
      have hu0_ne : u0 ≠ [] := fun h ↦ hnzk (by rw [h]; exact isZeckendorfWord_nil)
      simp only [hu0_ne, ↓reduceIte]
      refine ⟨fun h ↦ hnzk (hzk_append_false.mp h), ?_⟩
      rintro ⟨p, hp, _⟩
      have hlast := congrArg List.getLast? hp
      simp at hlast
    · -- q = 5, true -> 5
      obtain ⟨hnzk, hnend⟩ := ih
      have hu0_ne : u0 ≠ [] := fun h ↦ hnzk (by rw [h]; exact isZeckendorfWord_nil)
      simp only [hu0_ne, ↓reduceIte]
      refine ⟨fun h ↦ hnzk (hzk_append_true.mp h).1, ?_⟩
      rintro ⟨p, hp, hzk'⟩
      have hp_eq : u0 = p ++ [true] := by
        have h1 : u0 ++ [true] = (p ++ [true]) ++ [true] := by simpa [List.append_assoc] using hp
        exact List.append_inj_left' h1 rfl
      rw [← hp_eq] at hzk'
      exact hnzk hzk'

/-- Exact characterization of `dfaZLang` matching the prose description in `main.tex:858-860`. -/
theorem mem_dfaZLang_iff (w : List Bool) :
    w ∈ dfaZLang ↔
      let u := stripLeadingZeros w
      (IsZeckendorfWord u ∧ (trailingZeros u = 0 ∨ Odd (trailingZeros u))) ∨
      (∃ p, u = p ++ [true, true] ∧ IsZeckendorfWord (p ++ [true])) := by
  have hinv := dfaZ_eval_invariant w
  set u := stripLeadingZeros w
  change (dfaZ.eval w ∈ dfaZ.accept) ↔ _
  generalize dfaZ.eval w = q at hinv ⊢
  fin_cases q <;> simp only [dfaZ, Fin.isValue, Set.mem_ofPred_eq] at hinv ⊢
  · -- q = 0
    simp only [true_or, true_iff]
    left; rw [hinv]; exact ⟨isZeckendorfWord_nil, .inl rfl⟩
  · -- q = 1
    simp only [true_or, or_true, true_iff]
    obtain ⟨hzk, p, hp, _⟩ := hinv
    left; exact ⟨hzk, .inl (by rw [hp, trailingZeros_append_true])⟩
  · -- q = 2
    simp only [true_or, or_true, true_iff]
    exact .inr hinv
  · -- q = 3
    simp only [or_true, true_iff]
    exact .inl ⟨hinv.1, .inr hinv.2.2⟩
  · -- q = 4
    have hlhs : ¬ (4 = 0 ∨ 4 = 1 ∨ 4 = 2 ∨ 4 = 3) := by decide
    simp only [hlhs, false_iff]
    rintro (⟨_, h0 | hodd⟩ | ⟨p, hp, _⟩)
    · have := hinv.2.2.1; omega
    · obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hinv.2.2.2
      omega
    · have h1 := congrArg trailingZeros hp
      have h2 : trailingZeros (p ++ [true, true]) = 0 := by
        have : p ++ [true, true] = (p ++ [true]) ++ [true] := by simp [List.append_assoc]
        rw [this, trailingZeros_append_true]
      have := hinv.2.2.1
      omega
  · -- q = 5
    have hlhs : ¬ (5 = 0 ∨ 5 = 1 ∨ 5 = 2 ∨ 5 = 3) := by decide
    simp only [hlhs, false_iff]
    rintro (⟨hzk, _⟩ | hend)
    · exact hinv.1 hzk
    · exact hinv.2 hend

/-- Alternating block `(10)^r ++ 11` of length `2 * r + 2`, whose Fibonacci value equals
`F_{2 * r + 4}`. -/
@[expose]
def alt10End11 : ℕ → List Bool
  | 0 => [true, true]
  | r + 1 => true :: false :: alt10End11 r

private theorem length_alt10End11 (r : ℕ) : (alt10End11 r).length = 2 * r + 2 := by
  induction r with
  | zero => rfl
  | succ k ih => simp [alt10End11, ih]; omega

private theorem fibVal_alt10End11 (r : ℕ) : fibVal (alt10End11 r) = Nat.fib (2 * r + 4) := by
  induction r with
  | zero => simp [alt10End11, Nat.fib]
  | succ k ih =>
    simp only [alt10End11, fibVal_cons_true, fibVal_cons_false, List.length_cons,
      length_alt10End11, ih]
    have hfib : Nat.fib (2 * (k + 1) + 4) = Nat.fib (2 * k + 4) + Nat.fib (2 * k + 2 + 1 + 2) := by
      have h1 : 2 * (k + 1) + 4 = (2 * k + 4) + 2 := by omega
      have h2 : 2 * k + 4 + 1 = 2 * k + 2 + 1 + 2 := by omega
      rw [h1, Nat.fib_add_two, h2]
    omega

private theorem fibVal_append_eq_of_length_eq : ∀ (p u v : List Bool),
    u.length = v.length → fibVal u = fibVal v → fibVal (p ++ u) = fibVal (p ++ v)
  | [], _, _, _, hfv => hfv
  | a :: ps, u, v, hlen, hfv => by
    cases a with
    | false => simpa using fibVal_append_eq_of_length_eq ps u v hlen hfv
    | true =>
      simp only [List.cons_append, fibVal_cons_true, List.length_append, hlen]
      rw [fibVal_append_eq_of_length_eq ps u v hlen hfv]

private theorem isZeckendorfWord_alt10Prefix : ∀ r : ℕ,
    IsZeckendorfWord (alt10End11 r |>.dropLast)
  | 0 => by simp [alt10End11]
  | r + 1 => by
    have hne : alt10End11 r ≠ [] := by
      intro h; have := congrArg List.length h; rw [length_alt10End11] at this; simp at this
    simp only [alt10End11, List.dropLast_cons_of_ne_nil hne,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil false _), isZeckendorfWord_cons_true_false]
    exact isZeckendorfWord_alt10Prefix r

private theorem alt10End11_eq_dropLast_append_true (r : ℕ) :
    alt10End11 r = (alt10End11 r).dropLast ++ [true] := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hne : alt10End11 k ≠ [] := by
      intro h; have := congrArg List.length h; rw [length_alt10End11] at this; simp at this
    simp only [alt10End11, List.dropLast_cons_of_ne_nil hne,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil false _), List.cons_append]
    congr 2

private theorem alt10End11_ends_11 (r : ℕ) :
    ∃ q, alt10End11 r = q ++ [true, true] ∧ q ++ [true] = (alt10End11 r).dropLast := by
  induction r with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨q, hq1, hq2⟩ := ih
    refine ⟨true :: false :: q, ?_, ?_⟩
    · simp [alt10End11, hq1]
    · have hne : alt10End11 k ≠ [] := by
        intro h; have := congrArg List.length h; rw [length_alt10End11] at this; simp at this
      simp [alt10End11, List.dropLast_cons_of_ne_nil hne,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil false _), ← hq2]

private theorem isZeckendorfWord_append_false_append {p q : List Bool}
    (hp : IsZeckendorfWord p) (hq : IsZeckendorfWord q) :
    IsZeckendorfWord (p ++ false :: q) := by
  induction p with
  | nil => simpa using hq
  | cons a ps ih =>
    cases a with
    | false => simpa using ih ((isZeckendorfWord_cons_false ps).mp hp)
    | true =>
      cases ps with
      | nil => simpa using hq
      | cons b ys =>
        cases b with
        | true => exact False.elim hp
        | false =>
          have hys := (isZeckendorfWord_cons_true_false ys).mp hp
          simpa using ih ((isZeckendorfWord_cons_false ys).mpr hys)

private theorem split_trailingZeros (u : List Bool) (hu : u ≠ []) :
    ∃ p, u = p ++ [true] ++ List.replicate (trailingZeros u) false ∨
      u = List.replicate (trailingZeros u) false := by
  induction u using List.reverseRecOn with
  | nil => exact False.elim (hu rfl)
  | append_singleton ws b ih =>
    cases b with
    | true =>
      refine ⟨ws, .inl ?_⟩
      rw [trailingZeros_append_true]
      simp
    | false =>
      rw [trailingZeros_append_false]
      cases ws with
      | nil => exact ⟨[], .inr (by simp [trailingZeros_nil])⟩
      | cons c cs =>
        obtain ⟨p, hp | hp⟩ := ih (List.cons_ne_nil c cs)
        · refine ⟨p, .inl ?_⟩
          conv_lhs => rw [hp]
          rw [List.replicate_succ', List.append_assoc, List.append_assoc]
        · refine ⟨[], .inr ?_⟩
          conv_lhs => rw [hp]
          rw [List.replicate_succ']

/-- Repeated `(10)^r` block of length `2 * r`. -/
private def alt10Pairs : ℕ → List Bool
  | 0 => []
  | r + 1 => true :: false :: alt10Pairs r

private theorem alt10Pairs_append_pair (r : ℕ) :
    alt10Pairs r ++ [true, false] = alt10Pairs (r + 1) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [alt10Pairs, List.cons_append, ih]

private theorem alt10End11_eq_pairs (r : ℕ) :
    alt10End11 r = alt10Pairs r ++ [true, true] := by
  induction r with
  | zero => rfl
  | succ k ih => simp [alt10End11, alt10Pairs, ih]

private theorem isZeckendorfWord_append_true_iff (x : List Bool) :
    IsZeckendorfWord (x ++ [true]) ↔
      IsZeckendorfWord x ∧ (x = [] ∨ x.getLast? = some false) := by
  induction x with
  | nil => simp
  | cons a xs iha =>
    cases xs with
    | nil => cases a <;> simp
    | cons b ys =>
      cases a with
      | false => simpa [List.getLast?_cons_cons] using iha
      | true =>
        cases b with
        | true => simp
        | false =>
          have h1 := iha
          simp only [List.cons_append, isZeckendorfWord_cons_true_false,
            isZeckendorfWord_cons_false, List.getLast?_cons_cons] at h1 ⊢
          simpa using h1

private theorem isZeckendorfWord_append_false_iff (x : List Bool) :
    IsZeckendorfWord (x ++ [false]) ↔ IsZeckendorfWord x := by
  induction x with
  | nil => simp
  | cons a xs iha =>
    cases a with
    | false => simpa using iha
    | true =>
      cases xs with
      | nil => simp
      | cons b ys =>
        cases b with
        | true => simp
        | false => simpa using iha

private theorem isZeckendorfWord_append_replicate_false (x : List Bool) (k : ℕ) :
    IsZeckendorfWord (x ++ List.replicate k false) ↔ IsZeckendorfWord x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, isZeckendorfWord_append_false_iff, ih]

/-- Peel maximal trailing `(10)^r` pairs from `p` (where `p ++ [true]` is Zeckendorf) to factor
`false :: p` as `q ++ [false] ++ alt10Pairs r` with `q` Zeckendorf and not ending in `true`. -/
private theorem factor_end11_aux : ∀ (n : ℕ) (p : List Bool),
    p.length ≤ n → IsZeckendorfWord (p ++ [true]) →
    ∃ (q : List Bool) (r : ℕ),
      IsZeckendorfWord q ∧ (q = [] ∨ q.getLast? = some false) ∧
      false :: p = q ++ [false] ++ alt10Pairs r := by
  intro n
  induction n with
  | zero =>
    intro p hp _
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hp)
    subst hp0
    exact ⟨[], 0, isZeckendorfWord_nil, .inl rfl, rfl⟩
  | succ m ih =>
    intro p hp hzk
    obtain ⟨hzk_p, hp_last⟩ := (isZeckendorfWord_append_true_iff p).mp hzk
    cases hp_last with
    | inl hnil =>
      subst hnil
      exact ⟨[], 0, isZeckendorfWord_nil, .inl rfl, rfl⟩
    | inr hlast0 =>
      cases p using List.reverseRecOn with
      | nil => simp at hlast0
      | append_singleton p1 b =>
        rw [List.getLast?_append_of_ne_nil p1 (by simp)] at hlast0
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast0
        subst hlast0
        have hzk_p1 : IsZeckendorfWord p1 := (isZeckendorfWord_append_false_iff p1).mp hzk_p
        cases p1 using List.reverseRecOn with
        | nil =>
          exact ⟨[false], 0, isZeckendorfWord_singleton false, .inr rfl, rfl⟩
        | append_singleton p2 c =>
          cases c with
          | false =>
            refine ⟨false :: (p2 ++ [false]), 0, ?_, ?_, ?_⟩
            · rw [isZeckendorfWord_cons_false]
              exact hzk_p1
            · right
              change ((false :: p2) ++ [false]).getLast? = some false
              rw [List.getLast?_append_of_ne_nil (false :: p2) (by simp)]
              rfl
            · simp [alt10Pairs, List.append_assoc]
          | true =>
            have hp2_len : p2.length ≤ m := by simp at hp; omega
            obtain ⟨q, r, hq_zk, hq_last, hq_eq⟩ := ih p2 hp2_len hzk_p1
            refine ⟨q, r + 1, hq_zk, hq_last, ?_⟩
            calc
              false :: (p2 ++ [true] ++ [false])
                = (false :: p2) ++ [true, false] := by simp [List.append_assoc]
              _ = (q ++ [false] ++ alt10Pairs r) ++ [true, false] := by rw [hq_eq]
              _ = q ++ [false] ++ (alt10Pairs r ++ [true, false]) := by simp [List.append_assoc]
              _ = q ++ [false] ++ alt10Pairs (r + 1) := by rw [alt10Pairs_append_pair]

/-- **Theorem 9 (`main.tex:839-861`)**:
The language `L` accepted by the 6-state DFA `Z` is complete and unambiguous (perfect) for `ℕ`. -/
theorem isPerfectNat_dfaZ : IsPerfectNat dfaZLang := by
  have hfib_block : ∀ r : ℕ,
      fibVal (true :: List.replicate (2 * r + 2) false) = fibVal (false :: alt10End11 r) ∧
      (true :: List.replicate (2 * r + 2) false).length = (false :: alt10End11 r).length := by
    intro r
    refine ⟨?_, ?_⟩
    · simp only [fibVal_cons_true, fibVal_replicate_false, add_zero, fibVal_cons_false,
        List.length_replicate, fibVal_alt10End11]
    · simp [length_alt10End11]
  have htz_rep : ∀ (q : List Bool) (k : ℕ),
      trailingZeros (q ++ [true] ++ List.replicate k false) = k := by
    intro q k
    induction k with
    | zero => simpa using trailingZeros_append_true q
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, trailingZeros_append_false, ih]
  refine ⟨fun n ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · -- Completeness: transform `z = zeckendorfWord n` when it ends in positive even zeros.
    let z := zeckendorfWord n
    have hz_zk : IsZeckendorfWord z := isZeckendorfWord_zeckendorfWord n
    have hz_val : fibVal z = n := fibVal_zeckendorfWord n
    have hz_no : NoLeadingZero z := noLeadingZero_zeckendorfWord n
    by_cases hgood : trailingZeros z = 0 ∨ Odd (trailingZeros z)
    · refine ⟨z, ?_, hz_val⟩
      rw [mem_dfaZLang_iff]
      left
      rw [hz_no]
      exact ⟨hz_zk, hgood⟩
    · push Not at hgood
      have hpos : 0 < trailingZeros z := Nat.pos_of_ne_zero hgood.1
      have heven : Even (trailingZeros z) := hgood.2
      obtain ⟨k, hk⟩ := heven
      have hk1 : 1 ≤ k := by omega
      set r := k - 1
      have htz : trailingZeros z = 2 * r + 2 := by omega
      have hzne : z ≠ [] := by intro h; simp [h, trailingZeros_nil] at hpos
      obtain ⟨p, hp | hp⟩ := split_trailingZeros z hzne
      · rw [htz] at hp
        -- `z = p ++ [true] ++ replicate (2 * r + 2) false`
        let w := p ++ (false :: alt10End11 r)
        have hfv : fibVal w = n := by
          rw [← hz_val, hp]
          have h1 : p ++ [true] ++ List.replicate (2 * r + 2) false =
              p ++ (true :: List.replicate (2 * r + 2) false) := by simp [List.append_assoc]
          rw [h1]
          exact fibVal_append_eq_of_length_eq p _ _ (hfib_block r).2.symm (hfib_block r).1.symm
        have hp_zk : IsZeckendorfWord p := by
          rw [hp, isZeckendorfWord_append_replicate_false] at hz_zk
          exact ((isZeckendorfWord_append_true_iff p).mp hz_zk).1
        obtain ⟨q, hq1, hq2⟩ := alt10End11_ends_11 r
        have hw_mem : w ∈ dfaZLang := by
          rw [mem_dfaZLang_iff]
          right
          have hw_end : w = (p ++ false :: q) ++ [true, true] := by
            simp only [w, hq1, List.append_assoc, List.cons_append]
          have hw_zk : IsZeckendorfWord ((p ++ false :: q) ++ [true]) := by
            have h1 : (p ++ false :: q) ++ [true] = p ++ false :: (q ++ [true]) := by
              simp [List.append_assoc]
            rw [h1, hq2]
            exact isZeckendorfWord_append_false_append hp_zk (isZeckendorfWord_alt10Prefix r)
          -- Strip leading zeros from `p ++ false :: q`: since `w` ends in `true, true`,
          -- stripping leading zeros only strips from `p ++ false :: q`!
          have hstrip_w : stripLeadingZeros w =
              stripLeadingZeros (p ++ false :: q) ++ [true, true] := by
            rw [hw_end]
            have : ∀ s : List Bool,
                stripLeadingZeros (s ++ [true, true]) = stripLeadingZeros s ++ [true, true] := by
              intro s
              induction s with
              | nil => rfl
              | cons a as iha => cases a <;> simp [iha]
            exact this _
          refine ⟨stripLeadingZeros (p ++ false :: q), hstrip_w, ?_⟩
          have : stripLeadingZeros ((p ++ false :: q) ++ [true]) =
              stripLeadingZeros (p ++ false :: q) ++ [true] := by
            have : ∀ s : List Bool,
                stripLeadingZeros (s ++ [true]) = stripLeadingZeros s ++ [true] := by
              intro s
              induction s with
              | nil => rfl
              | cons a as iha => cases a <;> simp [iha]
            exact this _
          rw [← this, isZeckendorfWord_stripLeadingZeros]
          exact hw_zk
        exact ⟨w, hw_mem, hfv⟩
      · exfalso
        rcases (noLeadingZero_iff_nil_or_cons_true z).mp hz_no with hnil | ⟨t, ht⟩
        · exact hzne hnil
        · rw [ht] at hp
          have hlen := congrArg List.head? hp
          cases htz' : trailingZeros (true :: t) with
          | zero => rw [ht, htz'] at hpos; omega
          | succ m => rw [htz', List.replicate_succ] at hlen; simp at hlen
  · -- Unambiguity: map any `u ∈ dfaZLang` (stripped) injectively to its Zeckendorf word,
    -- noting Case 1 words map to Zeckendorf with 0/odd trailing zeros and Case 2 words map to
    -- Zeckendorf with positive even trailing zeros!
    rw [mem_dfaZLang_iff] at hx hy
    have hcase2_zeck : ∀ (u : List Bool), NoLeadingZero u →
        (∃ p, u = p ++ [true, true] ∧ IsZeckendorfWord (p ++ [true])) →
        ∃ (z : List Bool), IsZeckendorfWord z ∧ NoLeadingZero z ∧ fibVal z = fibVal u ∧
          0 < trailingZeros z ∧ Even (trailingZeros z) ∧
          (∀ (u' : List Bool), NoLeadingZero u' →
            (∃ p', u' = p' ++ [true, true] ∧ IsZeckendorfWord (p' ++ [true])) →
            fibVal u' = fibVal u → u' = u) := by
      intro u hno ⟨p, hp, hzk⟩
      obtain ⟨q, r, hq_zk, hq_last, hq_eq⟩ := factor_end11_aux p.length p le_rfl hzk
      have hu_eq : false :: u = q ++ (false :: alt10End11 r) := by
        rw [hp, ← List.cons_append, hq_eq, alt10End11_eq_pairs]
        simp [List.append_assoc]
      let z0 := q ++ [true] ++ List.replicate (2 * r + 2) false
      have hz0_zk : IsZeckendorfWord z0 := by
        rw [isZeckendorfWord_append_replicate_false, isZeckendorfWord_append_true_iff]
        exact ⟨hq_zk, hq_last⟩
      have hz0_val : fibVal z0 = fibVal u := by
        have h1 : z0 = q ++ (true :: List.replicate (2 * r + 2) false) := by
          simp [z0, List.append_assoc]
        rw [h1, fibVal_append_eq_of_length_eq q _ _ (hfib_block r).2 (hfib_block r).1, ← hu_eq,
          fibVal_cons_false]
      have hz0_tz : trailingZeros z0 = 2 * r + 2 := htz_rep q (2 * r + 2)
      have hstrip_tz : trailingZeros (stripLeadingZeros z0) = 2 * r + 2 := by
        have h1 : stripLeadingZeros z0 = stripLeadingZeros q ++ [true] ++
            List.replicate (2 * r + 2) false := by
          have : ∀ s : List Bool,
              stripLeadingZeros (s ++ [true] ++ List.replicate (2 * r + 2) false) =
                stripLeadingZeros s ++ [true] ++ List.replicate (2 * r + 2) false := by
            intro s
            induction s with
            | nil => simp
            | cons a as iha =>
              cases a
              · simpa [List.append_assoc] using iha
              · simp [List.append_assoc]
          exact this q
        rw [h1, htz_rep]
      refine ⟨stripLeadingZeros z0, (isZeckendorfWord_stripLeadingZeros z0).mpr hz0_zk,
        noLeadingZero_stripLeadingZeros z0, by rw [fibVal_stripLeadingZeros, hz0_val],
        by omega, ⟨r + 1, by omega⟩, ?_⟩
      intro u' hno' ⟨p', hp', hzk'⟩ hfv'
      obtain ⟨q', r', hq'_zk, hq'_last, hq'_eq⟩ := factor_end11_aux p'.length p' le_rfl hzk'
      have hu'_eq : false :: u' = q' ++ (false :: alt10End11 r') := by
        rw [hp', ← List.cons_append, hq'_eq, alt10End11_eq_pairs]
        simp [List.append_assoc]
      let z0' := q' ++ [true] ++ List.replicate (2 * r' + 2) false
      have hz0'_zk : IsZeckendorfWord z0' := by
        rw [isZeckendorfWord_append_replicate_false, isZeckendorfWord_append_true_iff]
        exact ⟨hq'_zk, hq'_last⟩
      have hz0'_val : fibVal z0' = fibVal u' := by
        have h1 : z0' = q' ++ (true :: List.replicate (2 * r' + 2) false) := by
          simp [z0', List.append_assoc]
        rw [h1, fibVal_append_eq_of_length_eq q' _ _ (hfib_block r').2 (hfib_block r').1, ← hu'_eq,
          fibVal_cons_false]
      have hz_eq : EqualUpToLeadingZeros z0' z0 :=
        isPerfectNat_zeckendorf.2 z0' hz0'_zk z0 hz0_zk (by omega)
      have hstrip_eq : stripLeadingZeros q' ++ [true] ++ List.replicate (2 * r' + 2) false =
          stripLeadingZeros q ++ [true] ++ List.replicate (2 * r + 2) false := by
        have hstrip_form : ∀ (s : List Bool) (k : ℕ),
            stripLeadingZeros (s ++ [true] ++ List.replicate k false) =
              stripLeadingZeros s ++ [true] ++ List.replicate k false := by
          intro s k
          induction s with
          | nil => simp
          | cons a as iha =>
            cases a
            · simpa [List.append_assoc] using iha
            · simp [List.append_assoc]
        change stripLeadingZeros z0' = stripLeadingZeros z0 at hz_eq
        rwa [hstrip_form, hstrip_form] at hz_eq
      have hr_eq : r' = r := by
        have h1 := congrArg trailingZeros hstrip_eq
        rw [htz_rep, htz_rep] at h1
        omega
      subst hr_eq
      have hq_strip_eq : stripLeadingZeros q' = stripLeadingZeros q := by
        have h1 := List.append_inj_left' hstrip_eq rfl
        exact List.append_inj_left' h1 rfl
      -- Now `stripLeadingZeros (false :: u') = stripLeadingZeros (false :: u)`.
      have hfu_eq : stripLeadingZeros (false :: u') = stripLeadingZeros (false :: u) := by
        rw [hu'_eq, hu_eq]
        have hstrip_tail : ∀ s : List Bool,
            stripLeadingZeros (s ++ false :: alt10End11 r') =
              stripLeadingZeros (stripLeadingZeros s ++ false :: alt10End11 r') := by
          intro s
          obtain ⟨k, hk⟩ := exists_replicate_false_append_strip s
          conv_lhs => rw [hk, List.append_assoc, stripLeadingZeros_replicate_false_append]
        rw [hstrip_tail q', hstrip_tail q, hq_strip_eq]
      simp only [stripLeadingZeros_cons_false] at hfu_eq
      rwa [hno', hno] at hfu_eq
    change stripLeadingZeros x = stripLeadingZeros y
    have hnx := noLeadingZero_stripLeadingZeros x
    have hny := noLeadingZero_stripLeadingZeros y
    have hxy' : fibVal (stripLeadingZeros x) = fibVal (stripLeadingZeros y) := by simpa using hxy
    rcases hx with ⟨hzkx, htzx⟩ | h2x <;> rcases hy with ⟨hzky, htzy⟩ | h2y
    · have h1 := isPerfectNat_zeckendorf.2 _ hzkx _ hzky hxy'
      change stripLeadingZeros (stripLeadingZeros x) = stripLeadingZeros (stripLeadingZeros y) at h1
      rwa [hnx, hny] at h1
    · exfalso
      obtain ⟨z, hzzk, hzno, hzval, hzpos, hzeven, _⟩ := hcase2_zeck _ hny h2y
      have heq : stripLeadingZeros x = z := by
        have h1 := isPerfectNat_zeckendorf.2 _ hzkx _ hzzk (hxy'.trans hzval.symm)
        change stripLeadingZeros (stripLeadingZeros x) = stripLeadingZeros z at h1
        rwa [hnx, hzno] at h1
      rw [heq] at htzx
      rcases htzx with h0 | hodd
      · omega
      · obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hzeven; omega
    · exfalso
      obtain ⟨z, hzzk, hzno, hzval, hzpos, hzeven, _⟩ := hcase2_zeck _ hnx h2x
      have heq : stripLeadingZeros y = z := by
        have h1 := isPerfectNat_zeckendorf.2 _ hzky _ hzzk (hxy'.symm.trans hzval.symm)
        change stripLeadingZeros (stripLeadingZeros y) = stripLeadingZeros z at h1
        rwa [hny, hzno] at h1
      rw [heq] at htzy
      rcases htzy with h0 | hodd
      · omega
      · obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := hzeven; omega
    · obtain ⟨_, _, _, _, _, _, huniq⟩ := hcase2_zeck _ hny h2y
      exact huniq _ hnx h2x hxy'

end Papers.arxiv_2309_02765
