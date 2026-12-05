module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and De Morgan Integer Compositions", arXiv:2307.12434,
   https://arxiv.org/abs/2307.12434, DOI: https://doi.org/10.5281/zenodo.20597443. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2307_12434.Defs
public import Papers.arxiv_2307_12434.RunDecomp

/-!
# Bijection Between Arndt and De Morgan Compositions

Formalization of Sections 1 and 2 of Brian Hopkins and Aram Tangboonduangjit,
*Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`):

- **De Morgan's odd-parts enumeration**: constructs the explicit combinatorial step bijection
  `oddPartsStepEquiv` showing that odd-parts compositions of `n + 2` (`1 ≤ n`) arise uniquely by
  increasing the last part of an odd-parts composition of `n` by `2` or appending `1` to an
  odd-parts composition of `n + 1`, yielding the Fibonacci count `card_oddPartsFinset`.
- **Bijection between Arndt and De Morgan compositions**: defines the pairwise maps
  `arndtPairToRun` and `oddRunToArndtPair`, establishes the explicit equivalence
  `arndtEquivOddParts` between $A(n)$ and $C_{\mathrm{odd}}(n)$ for all `n : ℕ`, and deduces
  Arndt's observation `card_arndtFinset`.
- **Concrete benchmarks**: verifies the Figure 1 example mapping `(6, 2, 4, 3, 3) ∈ A(18)` to
  `(1, 1, 1, 5, 7, 1, 1, 1) ∈ C_{\mathrm{odd}}(18)` together with small-value and negative checks.

## Main declarations

- `Papers.arxiv_2307_12434.oddPartsStepEquiv`,
  `Papers.arxiv_2307_12434.card_oddPartsFinset_add_two`,
  `Papers.arxiv_2307_12434.card_oddPartsFinset_one`,
  `Papers.arxiv_2307_12434.card_oddPartsFinset_two`,
  `Papers.arxiv_2307_12434.card_oddPartsFinset`.
- `Papers.arxiv_2307_12434.arndtPairToRun`, `Papers.arxiv_2307_12434.oddRunToArndtPair`,
  `Papers.arxiv_2307_12434.arndtEquivOddParts`,
  `Papers.arxiv_2307_12434.card_arndtFinset_eq_card_oddPartsFinset`,
  `Papers.arxiv_2307_12434.card_arndtFinset`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 1, De Morgan's 1846 theorem (`main.tex:92-96`): `oddPartsStepEquiv`,
  `card_oddPartsFinset_add_two`, `card_oddPartsFinset_one`, `card_oddPartsFinset_two`,
  `card_oddPartsFinset`.
- Section 2, Theorem 2.1 (, `main.tex:104-170`): `arndtPairToRun`,
  `oddRunToArndtPair`, `arndtEquivOddParts`, `card_arndtFinset_eq_card_oddPartsFinset`.
- Section 2, Figure 1 (, `main.tex:164`): `exists_arndt_fig1`,
  `blocks_arndtEquivOddParts_fig1`, `blocks_arndtEquivOddParts_symm_fig1`.
- Sections 1--2, Arndt's observation and Table 1 (, `main.tex:68, 70-84, 191`):
  `card_arndtFinset`, `card_arndtFinset_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Cardinality bridges for composition subclasses -/

private lemma card_arndtFinset_eq_fintype_card (n : ℕ) :
    #(arndtFinset n) = Fintype.card {c : Composition n // IsArndt c} := by
  rw [arndtFinset_def, Fintype.card_subtype]

private lemma card_oddPartsFinset_eq_fintype_card (n : ℕ) :
    #(oddPartsFinset n) = Fintype.card {c : Composition n // HasOddParts c} := by
  rw [oddPartsFinset_def, Fintype.card_subtype]

/-! ### De Morgan's odd-parts enumeration -/

/-- De Morgan's 1846 combinatorial step bijection for odd-parts compositions: for `1 ≤ n`, every
odd-parts composition of `n + 2` arises uniquely either by increasing the last part of an odd-parts
composition of `n` by `2` (`Sum.inl`) or by appending `1` to an odd-parts composition of `n + 1`
(`Sum.inr`). -/
def oddPartsStepEquiv {n : ℕ} (hn : 1 ≤ n) :
    {c : Composition (n + 2) // HasOddParts c} ≃
      {c : Composition n // HasOddParts c} ⊕ {c : Composition (n + 1) // HasOddParts c} where
  toFun c :=
    let hne : c.1.blocks ≠ [] := c.1.blocks_eq_nil.not.mpr (Nat.succ_ne_zero (n + 1))
    if hlast : c.1.blocks.getLast hne = 1 then
      Sum.inr
        ⟨{ blocks := c.1.blocks.dropLast
           blocks_pos := fun hx ↦ c.1.blocks_pos (List.mem_of_mem_dropLast hx)
           blocks_sum := by
             have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
             simp only [List.sum_append, List.sum_singleton, hlast, c.1.blocks_sum] at hsum
             omega },
          (hasOddParts_def _).mpr fun x hx ↦
            ((hasOddParts_def c.1).mp c.2) x (List.mem_of_mem_dropLast hx)⟩
    else
      let a := c.1.blocks.getLast hne
      have ha_odd : Odd a := ((hasOddParts_def c.1).mp c.2) a (List.getLast_mem hne)
      have ha_ge : 3 ≤ a := by rcases ha_odd with ⟨k, hk⟩; omega
      Sum.inl
        ⟨{ blocks := c.1.blocks.dropLast ++ [a - 2]
           blocks_pos := by
             intro x hx
             rcases List.mem_append.mp hx with hx | hx
             · exact c.1.blocks_pos (List.mem_of_mem_dropLast hx)
             · simp only [List.mem_singleton] at hx
               omega
           blocks_sum := by
             have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
             simp only [List.sum_append, List.sum_singleton, c.1.blocks_sum] at hsum ⊢
             change c.1.blocks.dropLast.sum + (a - 2) = n
             change c.1.blocks.dropLast.sum + a = n + 2 at hsum
             omega },
          (hasOddParts_def _).mpr (by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact ((hasOddParts_def c.1).mp c.2) x (List.mem_of_mem_dropLast hx)
            · simp only [List.mem_singleton] at hx
              subst hx
              rcases ha_odd with ⟨k, hk⟩
              exact ⟨k - 1, by omega⟩)⟩
  invFun
    | Sum.inl c =>
      let hne : c.1.blocks ≠ [] := c.1.blocks_eq_nil.not.mpr (Nat.ne_of_gt hn)
      let a := c.1.blocks.getLast hne
      have ha_odd : Odd a := ((hasOddParts_def c.1).mp c.2) a (List.getLast_mem hne)
      ⟨{ blocks := c.1.blocks.dropLast ++ [a + 2]
         blocks_pos := by
           intro x hx
           rcases List.mem_append.mp hx with hx | hx
           · exact c.1.blocks_pos (List.mem_of_mem_dropLast hx)
           · simp only [List.mem_singleton] at hx
             omega
         blocks_sum := by
           have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
           simp only [List.sum_append, List.sum_singleton, c.1.blocks_sum] at hsum ⊢
           change c.1.blocks.dropLast.sum + (a + 2) = n + 2
           change c.1.blocks.dropLast.sum + a = n at hsum
           omega },
        (hasOddParts_def _).mpr (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ((hasOddParts_def c.1).mp c.2) x (List.mem_of_mem_dropLast hx)
          · simp only [List.mem_singleton] at hx
            subst hx
            rcases ha_odd with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩)⟩
    | Sum.inr c =>
      ⟨{ blocks := c.1.blocks ++ [1]
         blocks_pos := by
           intro x hx
           rcases List.mem_append.mp hx with hx | hx
           · exact c.1.blocks_pos hx
           · simp only [List.mem_singleton] at hx
             omega
         blocks_sum := by simp },
        (hasOddParts_def _).mpr (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ((hasOddParts_def c.1).mp c.2) x hx
          · simp only [List.mem_singleton] at hx
            exact hx ▸ odd_one)⟩
  left_inv c := by
    rcases c with ⟨c, hc⟩
    dsimp only
    split_ifs with hlast
    · ext1; ext1
      simpa [hlast] using List.dropLast_append_getLast (c.blocks_eq_nil.not.mpr (by omega))
    · ext1; ext1
      dsimp only
      let hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (Nat.succ_ne_zero (n + 1))
      have ha_odd : Odd (c.blocks.getLast hne) :=
        ((hasOddParts_def c).mp hc) _ (List.getLast_mem hne)
      have ha_ge : 3 ≤ c.blocks.getLast hne := by rcases ha_odd with ⟨k, hk⟩; omega
      have hdrop :
          (c.blocks.dropLast ++ [c.blocks.getLast hne - 2]).dropLast = c.blocks.dropLast := by simp
      have hgl :
          (c.blocks.dropLast ++ [c.blocks.getLast hne - 2]).getLast (by simp) =
            c.blocks.getLast hne - 2 := by simp
      rw [hdrop, hgl, Nat.sub_add_cancel (by omega)]
      exact List.dropLast_append_getLast hne
  right_inv s := by
    rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
    · dsimp only
      let hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (Nat.ne_of_gt hn)
      split_ifs with hlast
      · exfalso
        simp only [List.getLast_append_singleton] at hlast
        omega
      · apply congrArg Sum.inl
        ext1; ext1
        dsimp only
        have hdrop :
            (c.blocks.dropLast ++ [c.blocks.getLast hne + 2]).dropLast = c.blocks.dropLast := by
          simp
        have hgl :
            (c.blocks.dropLast ++ [c.blocks.getLast hne + 2]).getLast (by simp) =
              c.blocks.getLast hne + 2 := by simp
        rw [hdrop, hgl, Nat.add_sub_cancel]
        exact List.dropLast_append_getLast hne
    · dsimp only
      split_ifs with hlast
      · apply congrArg Sum.inr
        ext1; ext1
        simp
      · exfalso
        exact hlast (by simp)

@[simp] theorem oddPartsStepEquiv_symm_apply_inr_blocks {n : ℕ} (hn : 1 ≤ n)
    (c : {c : Composition (n + 1) // HasOddParts c}) :
    ((oddPartsStepEquiv hn).symm (Sum.inr c)).1.blocks = c.1.blocks ++ [1] := by rfl

/-- Action of `(oddPartsStepEquiv hn).symm` on `Sum.inl c` increases the last block by `2`. -/
theorem oddPartsStepEquiv_symm_apply_inl_blocks {n : ℕ} (hn : 1 ≤ n)
    (c : {c : Composition n // HasOddParts c}) (hne : c.1.blocks ≠ []) :
    ((oddPartsStepEquiv hn).symm (Sum.inl c)).1.blocks =
      c.1.blocks.dropLast ++ [c.1.blocks.getLast hne + 2] := by rfl

/-- Action of `(oddPartsStepEquiv hn).symm` on `Sum.inl c` when `c.1.blocks = xs ++ [a]`. -/
theorem oddPartsStepEquiv_symm_apply_inl_blocks_of_append {n : ℕ} (hn : 1 ≤ n)
    {c : {c : Composition n // HasOddParts c}} {xs : List ℕ} {a : ℕ}
    (h : c.1.blocks = xs ++ [a]) :
    ((oddPartsStepEquiv hn).symm (Sum.inl c)).1.blocks = xs ++ [a + 2] := by
  have hne : c.1.blocks ≠ [] := by simp [h]
  rw [oddPartsStepEquiv_symm_apply_inl_blocks hn c hne]
  simp [h]

/-- Characterization of when `oddPartsStepEquiv hn c = Sum.inr d`. -/
theorem oddPartsStepEquiv_apply_eq_inr_iff {n : ℕ} (hn : 1 ≤ n)
    (c : {c : Composition (n + 2) // HasOddParts c})
    (d : {d : Composition (n + 1) // HasOddParts d}) :
    oddPartsStepEquiv hn c = Sum.inr d ↔ c.1.blocks = d.1.blocks ++ [1] := by
  rw [← (oddPartsStepEquiv hn).eq_symm_apply, Subtype.ext_iff, Composition.ext_iff]
  simp

/-- Characterization of when `oddPartsStepEquiv hn c = Sum.inl d`. -/
theorem oddPartsStepEquiv_apply_eq_inl_iff {n : ℕ} (hn : 1 ≤ n)
    (c : {c : Composition (n + 2) // HasOddParts c})
    (d : {d : Composition n // HasOddParts d}) (hne : d.1.blocks ≠ []) :
    oddPartsStepEquiv hn c = Sum.inl d ↔
      c.1.blocks = d.1.blocks.dropLast ++ [d.1.blocks.getLast hne + 2] := by
  rw [← (oddPartsStepEquiv hn).eq_symm_apply, Subtype.ext_iff, Composition.ext_iff,
    oddPartsStepEquiv_symm_apply_inl_blocks hn d hne]

/-- Forward action of `oddPartsStepEquiv hn` when the last block equals `1`. -/
theorem oddPartsStepEquiv_apply_of_getLast_eq_one {n : ℕ} (hn : 1 ≤ n)
    {c : {c : Composition (n + 2) // HasOddParts c}} (hne : c.1.blocks ≠ [])
    (hlast : c.1.blocks.getLast hne = 1) :
    ∃ d : {d : Composition (n + 1) // HasOddParts d},
      oddPartsStepEquiv hn c = Sum.inr d ∧ d.1.blocks = c.1.blocks.dropLast := by
  dsimp only [oddPartsStepEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · exact ⟨_, rfl, rfl⟩
  · exact absurd hlast h

/-- Forward action of `oddPartsStepEquiv hn` when the last block is not `1`. -/
theorem oddPartsStepEquiv_apply_of_getLast_ne_one {n : ℕ} (hn : 1 ≤ n)
    {c : {c : Composition (n + 2) // HasOddParts c}} (hne : c.1.blocks ≠ [])
    (hlast : c.1.blocks.getLast hne ≠ 1) :
    ∃ d : {d : Composition n // HasOddParts d},
      oddPartsStepEquiv hn c = Sum.inl d ∧
        d.1.blocks = c.1.blocks.dropLast ++ [c.1.blocks.getLast hne - 2] := by
  dsimp only [oddPartsStepEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · exact absurd h hlast
  · exact ⟨_, rfl, rfl⟩

/-- Recurrence for the number of odd-parts compositions: for `1 ≤ n`,
`#(oddPartsFinset (n + 2)) = #(oddPartsFinset n) + #(oddPartsFinset (n + 1))`. -/
theorem card_oddPartsFinset_add_two {n : ℕ} (hn : 1 ≤ n) :
    #(oddPartsFinset (n + 2)) = #(oddPartsFinset n) + #(oddPartsFinset (n + 1)) := by
  rw [card_oddPartsFinset_eq_fintype_card, card_oddPartsFinset_eq_fintype_card,
    card_oddPartsFinset_eq_fintype_card, Fintype.card_congr (oddPartsStepEquiv hn),
    Fintype.card_sum]

/-- Base case `n = 1` for odd-parts compositions: `#(oddPartsFinset 1) = 1`. -/
theorem card_oddPartsFinset_one : #(oddPartsFinset 1) = 1 := by
  have heq : oddPartsFinset 1 = {single 1 Nat.zero_lt_one} := by
    ext c
    simp only [mem_oddPartsFinset, Finset.mem_singleton, hasOddParts_def]
    refine ⟨fun _ ↦ (eq_single_iff_length Nat.zero_lt_one).mpr ?_, fun hc x hx ↦ ?_⟩
    · have hlen_pos : 0 < c.length := c.length_pos_iff.mpr Nat.zero_lt_one
      have hlen_le : c.length ≤ 1 := c.length_le
      omega
    · subst hc
      simp only [single_blocks, List.mem_singleton] at hx
      exact hx ▸ odd_one
  rw [heq, Finset.card_singleton]

/-- Base case `n = 2` for odd-parts compositions: `#(oddPartsFinset 2) = 1`. -/
theorem card_oddPartsFinset_two : #(oddPartsFinset 2) = 1 := by
  have heq : oddPartsFinset 2 = {ones 2} := by
    ext c
    simp only [mem_oddPartsFinset, Finset.mem_singleton, hasOddParts_def]
    refine ⟨fun hc ↦ eq_ones_iff.mpr fun x hx ↦ ?_, fun hc x hx ↦ ?_⟩
    · have hx_odd : Odd x := hc x hx
      have hx_pos : 0 < x := c.blocks_pos hx
      have hx_le : x ≤ 2 := c.blocks_le hx
      rcases hx_odd with ⟨k, hk⟩
      omega
    · subst hc
      simp only [ones_blocks, List.mem_replicate] at hx
      exact hx.2 ▸ odd_one
  rw [heq, Finset.card_singleton]

/-- De Morgan's theorem (1846): for every `1 ≤ n`, the number of compositions of `n` into odd
parts equals the `n`-th Fibonacci number `n.fib`. -/
theorem card_oddPartsFinset {n : ℕ} (hn : 1 ≤ n) : #(oddPartsFinset n) = n.fib := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact card_oddPartsFinset_one.trans Nat.fib_one.symm
    | 2 => exact card_oddPartsFinset_two.trans Nat.fib_two.symm
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hm2 : 1 ≤ m + 2 := Nat.le_add_left 1 (m + 1)
      rw [card_oddPartsFinset_add_two hm1, ih (m + 1) (by omega) hm1,
        ih (m + 2) (by omega) hm2]
      exact (Nat.fib_add_two (n := m + 1)).symm

/-! ### Bijection between Arndt and De Morgan compositions -/

/-- Pairwise map sending an Arndt pair `(a, b)` to the run descriptor `(a - b - 1, 2 * b + 1)`,
representing `a - b - 1` ones followed by the odd integer `2 * b + 1`. -/
def arndtPairToRun (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - p.2 - 1, 2 * p.2 + 1)

theorem arndtPairToRun_def (p : ℕ × ℕ) :
    arndtPairToRun p = (p.1 - p.2 - 1, 2 * p.2 + 1) := by rfl

@[simp, grind =] theorem arndtPairToRun_apply (a b : ℕ) :
    arndtPairToRun (a, b) = (a - b - 1, 2 * b + 1) := by rfl
@[simp, grind =] theorem arndtPairToRun_fst (p : ℕ × ℕ) :
    (arndtPairToRun p).1 = p.1 - p.2 - 1 := by rfl
@[simp, grind =] theorem arndtPairToRun_snd (p : ℕ × ℕ) :
    (arndtPairToRun p).2 = 2 * p.2 + 1 := by rfl

/-- Reverse pairwise map sending a run descriptor `(j, ℓ)` (representing `(1^j, ℓ)` with `ℓ` odd)
to the Arndt pair `(j + ℓ / 2 + 1, ℓ / 2)`. -/
def oddRunToArndtPair (r : ℕ × ℕ) : ℕ × ℕ := (r.1 + r.2 / 2 + 1, r.2 / 2)

theorem oddRunToArndtPair_def (r : ℕ × ℕ) :
    oddRunToArndtPair r = (r.1 + r.2 / 2 + 1, r.2 / 2) := by rfl

@[simp, grind =] theorem oddRunToArndtPair_apply (j ℓ : ℕ) :
    oddRunToArndtPair (j, ℓ) = (j + ℓ / 2 + 1, ℓ / 2) := by rfl
@[simp, grind =] theorem oddRunToArndtPair_fst (r : ℕ × ℕ) :
    (oddRunToArndtPair r).1 = r.1 + r.2 / 2 + 1 := by rfl
@[simp, grind =] theorem oddRunToArndtPair_snd (r : ℕ × ℕ) :
    (oddRunToArndtPair r).2 = r.2 / 2 := by rfl

/-- The second coordinate of `arndtPairToRun p` is always odd. -/
theorem odd_snd_arndtPairToRun (p : ℕ × ℕ) : Odd (arndtPairToRun p).2 := by
  exact ⟨p.2, rfl⟩

/-- Every image of `oddRunToArndtPair` satisfies the strict Arndt descent `p.2 < p.1`. -/
theorem snd_lt_fst_oddRunToArndtPair (r : ℕ × ℕ) :
    (oddRunToArndtPair r).2 < (oddRunToArndtPair r).1 := by
  simp only [oddRunToArndtPair_fst, oddRunToArndtPair_snd]; omega

/-- For any pair `p` with `p.2 < p.1`, `oddRunToArndtPair (arndtPairToRun p) = p`. -/
theorem oddRunToArndtPair_arndtPairToRun {p : ℕ × ℕ} (hp : p.2 < p.1) :
    oddRunToArndtPair (arndtPairToRun p) = p := by
  ext <;> simp <;> omega

/-- For any run descriptor `r` with odd second entry, `arndtPairToRun (oddRunToArndtPair r) = r`. -/
theorem arndtPairToRun_oddRunToArndtPair {r : ℕ × ℕ} (hr : Odd r.2) :
    arndtPairToRun (oddRunToArndtPair r) = r := by
  rcases hr with ⟨b, hb⟩
  ext <;> simp [hb] <;> omega

/-- For `p.2 < p.1`, `arndtPairToRun p` preserves the coordinate sum `p.1 + p.2`. -/
theorem sum_arndtPairToRun {p : ℕ × ℕ} (hp : p.2 < p.1) :
    (arndtPairToRun p).1 + (arndtPairToRun p).2 = p.1 + p.2 := by
  simp only [arndtPairToRun_fst, arndtPairToRun_snd]; omega

/-- For `Odd r.2`, `oddRunToArndtPair r` preserves the coordinate sum `r.1 + r.2`. -/
theorem sum_oddRunToArndtPair {r : ℕ × ℕ} (hr : Odd r.2) :
    (oddRunToArndtPair r).1 + (oddRunToArndtPair r).2 = r.1 + r.2 := by
  rcases hr with ⟨b, hb⟩
  simp only [oddRunToArndtPair_fst, oddRunToArndtPair_snd, hb]
  omega

/-- Mapping a valid pair list by `arndtPairToRun` yields a valid `U`-run list. -/
theorem isValidRunListU_map_arndtPairToRun {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    IsValidRunListU (ps.map arndtPairToRun) := by
  match ps with
  | [] => simp
  | [p] => simp
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    rw [List.map_cons, List.map_cons, isValidRunListU_cons_cons_iff]
    refine ⟨by simp; omega, ?_⟩
    exact isValidRunListU_map_arndtPairToRun hps.2.2

/-- Mapping a valid `U`-run list by `oddRunToArndtPair` yields a valid pair list. -/
theorem isValidPairList_map_oddRunToArndtPair {rs : List (ℕ × ℕ)} (hrs : IsValidRunListU rs) :
    IsValidPairList (rs.map oddRunToArndtPair) := by
  match rs with
  | [] => simp
  | [r] => simp
  | r :: s :: rest =>
    rw [isValidRunListU_cons_cons_iff] at hrs
    rw [List.map_cons, List.map_cons, isValidPairList_cons_cons_iff]
    refine ⟨by simp, by simp; omega, ?_⟩
    exact isValidPairList_map_oddRunToArndtPair hrs.2

/-- Every run `(j, ℓ)` in `oneRunsU d.blocks` of an odd-parts composition `d` has odd second
entry `ℓ`. -/
theorem odd_snd_of_mem_oneRunsU_of_hasOddParts {n : ℕ} {d : Composition n}
    (hd : HasOddParts d) {r : ℕ × ℕ} (hr : r ∈ oneRunsU d.blocks) : Odd r.2 := by
  have hrs : IsValidRunListU (oneRunsU d.blocks) :=
    isValidRunListU_oneRunsU fun _ hx ↦ d.blocks_pos hx
  have hr1 : 1 ≤ r.2 := one_le_snd_of_mem_of_isValidRunListU hrs hr
  have hmem_run : r.2 ∈ expandRun r := mem_expandRun_iff.mpr (Or.inr ⟨by omega, rfl⟩)
  have hmem_runs : r.2 ∈ expandRuns (oneRunsU d.blocks) :=
    mem_expandRuns_iff.mpr ⟨r, hr, hmem_run⟩
  rw [expandRuns_oneRunsU fun _ hx ↦ d.blocks_pos hx] at hmem_runs
  exact ((hasOddParts_def d).mp hd) r.2 hmem_runs

/-- Bijection between Arndt compositions of `n` and compositions of `n` into odd parts.
Maps each pair `(a, b)` in `evenPaddedPairs c` to the run `(1^(a - b - 1), 2b + 1)` and,
conversely, maps each run `(1^j, ℓ)` of `oneRunsU d.blocks` to `(j + ℓ / 2 + 1, ℓ / 2)`. -/
def arndtEquivOddParts (n : ℕ) :
    {c : Composition n // IsArndt c} ≃ {d : Composition n // HasOddParts d} where
  toFun c :=
    ⟨{ blocks := expandRuns ((evenPaddedPairs c.1).map arndtPairToRun)
       blocks_pos := fun hx ↦ pos_of_mem_expandRuns hx
       blocks_sum := by
         rw [sum_expandRuns, List.map_map]
         have hlt : ∀ p ∈ evenPaddedPairs c.1, p.2 < p.1 :=
           isArndt_iff_evenPaddedPairs.mp c.2
         have hmap :
             ((evenPaddedPairs c.1).map ((fun r ↦ r.1 + r.2) ∘ arndtPairToRun)) =
               (evenPaddedPairs c.1).map fun p ↦ p.1 + p.2 :=
           List.map_congr_left fun p hp ↦ sum_arndtPairToRun (hlt p hp)
         rw [hmap, sum_evenPaddedPairs] },
      (hasOddParts_def _).mpr (by
        intro x hx
        rcases mem_expandRuns_iff.mp hx with ⟨r, hr, hrx⟩
        rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
        rcases mem_expandRun_iff.mp hrx with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact odd_one
        · exact odd_snd_arndtPairToRun p)⟩
  invFun d :=
    let rs := oneRunsU d.1.blocks
    have hrs : IsValidRunListU rs := isValidRunListU_oneRunsU fun _ hx ↦ d.1.blocks_pos hx
    have hps : IsValidPairList (rs.map oddRunToArndtPair) :=
      isValidPairList_map_oddRunToArndtPair hrs
    have hsum : ((rs.map oddRunToArndtPair).map fun p ↦ p.1 + p.2).sum = n := by
      rw [List.map_map]
      have hmap :
          (rs.map ((fun p ↦ p.1 + p.2) ∘ oddRunToArndtPair)) =
            rs.map fun r ↦ r.1 + r.2 :=
        List.map_congr_left fun r hr ↦
          sum_oddRunToArndtPair (odd_snd_of_mem_oneRunsU_of_hasOddParts d.2 hr)
      rw [hmap, sum_oneRunsU, d.1.blocks_sum]
    ⟨ofValidPairList (rs.map oddRunToArndtPair) hps hsum,
      isArndt_iff_evenPaddedPairs.mpr (by
        intro p hp
        rw [evenPaddedPairs_ofValidPairList] at hp
        rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
        exact snd_lt_fst_oddRunToArndtPair r)⟩
  left_inv c := by
    ext1
    apply evenPaddedPairs_injective
    dsimp only
    rw [evenPaddedPairs_ofValidPairList]
    have hvalid : IsValidRunListU ((evenPaddedPairs c.1).map arndtPairToRun) :=
      isValidRunListU_map_arndtPairToRun (isValidPairList_evenPaddedPairs c.1)
    rw [oneRunsU_expandRuns hvalid, List.map_map]
    have hlt : ∀ p ∈ evenPaddedPairs c.1, p.2 < p.1 :=
      isArndt_iff_evenPaddedPairs.mp c.2
    have hmap :
        ((evenPaddedPairs c.1).map (oddRunToArndtPair ∘ arndtPairToRun)) =
          (evenPaddedPairs c.1).map id :=
      List.map_congr_left fun p hp ↦ oddRunToArndtPair_arndtPairToRun (hlt p hp)
    simpa using hmap
  right_inv d := by
    ext1; ext1
    dsimp only
    rw [evenPaddedPairs_ofValidPairList, List.map_map]
    have hmap :
        ((oneRunsU d.1.blocks).map (arndtPairToRun ∘ oddRunToArndtPair)) =
          (oneRunsU d.1.blocks).map id :=
      List.map_congr_left fun r hr ↦
        arndtPairToRun_oddRunToArndtPair (odd_snd_of_mem_oneRunsU_of_hasOddParts d.2 hr)
    rw [hmap, List.map_id, expandRuns_oneRunsU fun _ hx ↦ d.1.blocks_pos hx]

@[simp] theorem blocks_arndtEquivOddParts_apply (n : ℕ) (c : {c : Composition n // IsArndt c}) :
    (arndtEquivOddParts n c).1.blocks =
      expandRuns ((evenPaddedPairs c.1).map arndtPairToRun) := by rfl

@[simp] theorem evenPaddedPairs_arndtEquivOddParts_symm_apply (n : ℕ)
    (d : {d : Composition n // HasOddParts d}) :
    evenPaddedPairs ((arndtEquivOddParts n).symm d).1 =
      (oneRunsU d.1.blocks).map oddRunToArndtPair := by
  dsimp only [arndtEquivOddParts, Equiv.coe_fn_symm_mk]
  rw [evenPaddedPairs_ofValidPairList]

@[simp] theorem blocks_arndtEquivOddParts_symm_apply (n : ℕ)
    (d : {d : Composition n // HasOddParts d}) :
    ((arndtEquivOddParts n).symm d).1.blocks =
      unpadPairs ((oneRunsU d.1.blocks).map oddRunToArndtPair) := by
  dsimp only [arndtEquivOddParts, Equiv.coe_fn_symm_mk]
  rw [blocks_ofValidPairList]

/-- Equinumerosity of Arndt compositions and odd-parts compositions for every `n : ℕ`. -/
theorem card_arndtFinset_eq_card_oddPartsFinset (n : ℕ) :
    #(arndtFinset n) = #(oddPartsFinset n) := by
  rw [card_arndtFinset_eq_fintype_card, card_oddPartsFinset_eq_fintype_card]
  exact Fintype.card_congr (arndtEquivOddParts n)

/-! ### Arndt's observation and benchmarks -/

/-- Arndt's observation: for every `1 ≤ n`, the number of Arndt compositions of `n` equals the
`n`-th Fibonacci number `n.fib`. -/
theorem card_arndtFinset {n : ℕ} (hn : 1 ≤ n) : #(arndtFinset n) = n.fib :=
  (card_arndtFinset_eq_card_oddPartsFinset n).trans (card_oddPartsFinset hn)

/-- Edge-case check for `n = 0`: the empty composition is both Arndt and odd-parts. -/
theorem card_arndtFinset_zero : #(arndtFinset 0) = 1 := by
  have heq : arndtFinset 0 = {ones 0} := by
    ext c
    simp only [mem_arndtFinset, Finset.mem_singleton, isArndt_iff_evenPaddedPairs]
    refine ⟨fun _ ↦ by ext1; simp [c.blocks_eq_nil.mpr rfl], fun hc ↦ ?_⟩
    subst hc
    simp [evenPaddedPairs_def]
  rw [heq, Finset.card_singleton]

/-- Non-vacuity witness for Figure 1: `[6, 2, 4, 3, 3]` defines an Arndt composition of `18`. -/
theorem exists_arndt_fig1 : ∃ c : Composition 18, c.blocks = [6, 2, 4, 3, 3] ∧ IsArndt c := by
  refine ⟨⟨[6, 2, 4, 3, 3], by decide, by decide⟩, rfl, ?_⟩
  rw [isArndt_iff_evenPaddedPairs, evenPaddedPairs_def]
  simp

/-- Forward Figure 1 benchmark: the Arndt composition `(6, 2, 4, 3, 3)` of `18` maps to
`(1, 1, 1, 5, 7, 1, 1, 1)` under `arndtEquivOddParts 18`. -/
theorem blocks_arndtEquivOddParts_fig1 {c : Composition 18}
    (hblocks : c.blocks = [6, 2, 4, 3, 3]) (hc : IsArndt c) :
    (arndtEquivOddParts 18 ⟨c, hc⟩).1.blocks = [1, 1, 1, 5, 7, 1, 1, 1] := by
  simp [evenPaddedPairs_def, hblocks, expandRun_of_ne_zero]

/-- Reverse Figure 1 benchmark: the odd-parts composition `(1, 1, 1, 5, 7, 1, 1, 1)` of `18` maps
back to `(6, 2, 4, 3, 3)` under `(arndtEquivOddParts 18).symm`. -/
theorem blocks_arndtEquivOddParts_symm_fig1 {d : Composition 18}
    (hblocks : d.blocks = [1, 1, 1, 5, 7, 1, 1, 1]) (hd : HasOddParts d) :
    ((arndtEquivOddParts 18).symm ⟨d, hd⟩).1.blocks = [6, 2, 4, 3, 3] := by
  have hrun : oneRunsU [1, 1, 1, 5, 7, 1, 1, 1] = [(3, 5), (0, 7), (2, 1)] := by
    simp only [oneRunsU_one_cons, oneRunsU_cons_of_ne_one (by decide : 5 ≠ 1),
      oneRunsU_cons_of_ne_one (by decide : 7 ≠ 1), oneRunsU_nil]
  simp [hblocks, hrun]

/-- Table 1 small-value benchmark: there are `13` Arndt compositions of `7`. -/
theorem card_arndtFinset_seven : #(arndtFinset 7) = 13 := by
  rw [card_arndtFinset (by decide : 1 ≤ 7)]
  decide

/-- Negative benchmark: `[2, 2]` is a composition of `4` that is not an Arndt composition. -/
theorem not_isArndt_two_two : ∃ c : Composition 4, c.blocks = [2, 2] ∧ ¬IsArndt c := by
  refine ⟨⟨[2, 2], by decide, by decide⟩, rfl, ?_⟩
  rw [isArndt_iff_evenPaddedPairs, evenPaddedPairs_def]
  simp

/-- Negative benchmark: `[1, 2, 1]` is a composition of `4` without all odd parts. -/
theorem not_hasOddParts_one_two_one :
    ∃ c : Composition 4, c.blocks = [1, 2, 1] ∧ ¬HasOddParts c := by
  refine ⟨⟨[1, 2, 1], by decide, by decide⟩, rfl, ?_⟩
  rw [hasOddParts_def]
  intro h
  have h2 : Odd 2 := h 2 (by simp)
  exact (by decide : ¬Odd 2) h2

end Papers.arxiv_2307_12434
