module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.GlaisherBijection
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Combinatorial Glaisher Merge-Split Bijection and Euler and Glaisher Theorems

Extends the canonical `PaperLib.Combinatorics.Enumerative.GlaisherBijection` equivalence
`Nat.Partition.glaisherBaseEquiv` ($2 \le r$) to all positive integers $0 < r$ (including the
degenerate base $r = 1$), connects it to `Nat.Partition.glaisherOddDistinctEquiv` at $r = 2$, and
verifies concrete partition witnesses and $r = 0$ sharpness for Section 1 and Section 2 of
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Positive-$r$ Glaisher bijection (`0 < r`) and Euler's odd/distinct theorem: `glaisherEquiv`,
  `glaisherEquiv_parts`, `glaisherEquiv_symm_parts`,
  `glaisherEquiv_two_parts_eq_glaisherOddDistinctEquiv`, `card_odds_eq_card_distincts`,
  `card_restricted_not_dvd_eq_card_countRestricted`.
* Concrete witness and $r = 0$ sharpness: `glaisherEquiv_example_eleven_three`,
  `card_restricted_not_dvd_ne_card_countRestricted_zero`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (, , lines 124--132):
    `Nat.Partition.glaisherOddDistinctEquiv`, `card_odds_eq_card_distincts`,
    `glaisherEquiv`, `card_restricted_not_dvd_eq_card_countRestricted`.
  - Section 2 (, lines 260--271): `Nat.Partition.glaisherContractParts`,
    `Nat.Partition.glaisherExpandParts`, `glaisherEquiv`, `glaisherEquiv_example_eleven_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition

private theorem parts_eq_zero_of_mem_restricted_one {n : ℕ} {p : n.Partition}
    (hp : p ∈ restricted n (¬ 1 ∣ ·)) : p.parts = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx ↦ (Finset.mem_filter.mp hp).2 x hx (one_dvd x)

private theorem parts_eq_zero_of_mem_countRestricted_one {n : ℕ} {q : n.Partition}
    (hq : q ∈ countRestricted n 1) : q.parts = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
    have hlt := (Finset.mem_filter.mp hq).2 x hx; have hpos := Multiset.count_pos.mpr hx; omega

/-- Explicit combinatorial Glaisher merge-split equivalence
$\mathcal{O}_r(n) \simeq \mathcal{D}_r(n)$ between partitions of $n$ into parts not divisible by
$r$ and partitions of $n$ in which every integer appears fewer than $r$ times, extending
`Nat.Partition.glaisherBaseEquiv` ($2 \le r$) to all $0 < r$ (including $r = 1$). -/
def glaisherEquiv (n : ℕ) {r : ℕ} (hr : 0 < r) :
    ↥(restricted n (¬ r ∣ ·)) ≃ ↥(countRestricted n r) :=
  if hr2 : 2 ≤ r then glaisherBaseEquiv hr2
  else
    { toFun := fun p ↦ ⟨p.1, by
        have hr1 : r = 1 := by omega
        subst hr1
        rw [countRestricted, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun x hx ↦
          False.elim ((Multiset.notMem_zero x) (parts_eq_zero_of_mem_restricted_one p.2 ▸ hx))⟩⟩
      invFun := fun q ↦ ⟨q.1, by
        have hr1 : r = 1 := by omega
        subst hr1
        rw [restricted, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun x hx ↦
          False.elim ((Multiset.notMem_zero x)
            (parts_eq_zero_of_mem_countRestricted_one q.2 ▸ hx))⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Parts formula for `(glaisherEquiv n hr p).1` in terms of `Nat.Partition.glaisherContractParts`.
-/
@[simp] theorem glaisherEquiv_parts (n : ℕ) {r : ℕ} (hr : 0 < r)
    (p : ↥(restricted n (¬ r ∣ ·))) :
    (glaisherEquiv n hr p).1.parts = glaisherContractParts r p.1.parts := by
  by_cases hr2 : 2 ≤ r
  · simp [glaisherEquiv, hr2]
  · have hr1 : r = 1 := by omega
    subst hr1
    have hp0 := parts_eq_zero_of_mem_restricted_one p.2
    simp [glaisherEquiv, hr2, hp0, glaisherContractParts_def]

/-- Parts formula for `((glaisherEquiv n hr).symm q).1` in terms of
`Nat.Partition.glaisherExpandParts`. -/
@[simp] theorem glaisherEquiv_symm_parts (n : ℕ) {r : ℕ} (hr : 0 < r)
    (q : ↥(countRestricted n r)) :
    ((glaisherEquiv n hr).symm q).1.parts = glaisherExpandParts r q.1.parts := by
  by_cases hr2 : 2 ≤ r
  · simp [glaisherEquiv, hr2]
  · have hr1 : r = 1 := by omega
    subst hr1
    have hq0 := parts_eq_zero_of_mem_countRestricted_one q.2
    simp [glaisherEquiv, hr2, hq0, glaisherExpandParts_def]

/-- At $r = 2$, `glaisherEquiv` agrees on parts with `Nat.Partition.glaisherOddDistinctEquiv`. -/
theorem glaisherEquiv_two_parts_eq_glaisherOddDistinctEquiv (n : ℕ) (p : ↥(odds n)) :
    (glaisherOddDistinctEquiv n p).1.parts =
      (glaisherEquiv n Nat.two_pos
        ⟨p.1, by simpa [odds, even_iff_two_dvd] using p.2⟩).1.parts := by
  simp

/-- **Euler's partition theorem**: for every `n` (and in particular every
positive integer `n`), the number of partitions of `n` into odd parts equals the number of
partitions of `n` into distinct parts. -/
theorem card_odds_eq_card_distincts (n : ℕ) :
    (odds n).card = (distincts n).card :=
  Nat.Partition.card_odds_eq_card_distincts_bijective n

/-- **Glaisher's partition theorem** for all $0 < r$ proved via `glaisherEquiv`: for every $n$ and
every positive integer $r$, the number of partitions of $n$ into parts not divisible by $r$ equals
the number of partitions of $n$ with each integer occurring fewer than $r$ times. -/
theorem card_restricted_not_dvd_eq_card_countRestricted (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (restricted n (¬ r ∣ ·)).card = (countRestricted n r).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (glaisherEquiv n hr)

/-- Concrete evaluation of `glaisherEquiv` at $n = 11$ and $r = 3$: the $3$-regular partition
$(7, 1, 1, 1, 1)$ merges to the $3$-strict partition $(7, 3, 1)$, and `glaisherEquiv.symm` splits
$(7, 3, 1)$ back to $(7, 1, 1, 1, 1)$. -/
theorem glaisherEquiv_example_eleven_three :
    ∃ (p : ↥(restricted 11 (¬ 3 ∣ ·))) (q : ↥(countRestricted 11 3)),
      p.1.parts = {7, 1, 1, 1, 1} ∧ q.1.parts = {7, 3, 1} ∧
      glaisherEquiv 11 (by omega : 0 < 3) p = q ∧
      (glaisherEquiv 11 (by omega : 0 < 3)).symm q = p := by
  let p₀ : (11 : ℕ).Partition := ⟨{7, 1, 1, 1, 1}, by decide, by decide⟩
  have hp₀ : p₀ ∈ restricted 11 (¬ 3 ∣ ·) := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by change ∀ i ∈ ({7, 1, 1, 1, 1} : Multiset ℕ), ¬ 3 ∣ i; decide⟩
  let q₀ : (11 : ℕ).Partition := ⟨{7, 3, 1}, by decide, by decide⟩
  have hq₀ : q₀ ∈ countRestricted 11 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by change ∀ i ∈ ({7, 3, 1} : Multiset ℕ), ({7, 3, 1} : Multiset ℕ).count i < 3; decide⟩
  have hsplit : glaisherExpandParts 3 {7, 3, 1} = ({7, 1, 1, 1, 1} : Multiset ℕ) := by
    have h7 : Nat.splitBase 3 7 = (0, 7) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    have h3 : Nat.splitBase 3 3 = (1, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    have h1 : Nat.splitBase 3 1 = (0, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    rw [show ({7, 3, 1} : Multiset ℕ) = 7 ::ₘ 3 ::ₘ 1 ::ₘ 0 from rfl,
      glaisherExpandParts_cons, glaisherExpandParts_cons, glaisherExpandParts_cons,
      glaisherExpandParts_zero, h7, h3, h1]
    decide
  have hsymm : (glaisherEquiv 11 (by omega : 0 < 3)).symm ⟨q₀, hq₀⟩ = ⟨p₀, hp₀⟩ := by
    apply Subtype.ext; apply Nat.Partition.ext
    rw [glaisherEquiv_symm_parts]; exact hsplit
  exact ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, rfl, rfl, by rw [← hsymm, Equiv.apply_symm_apply], hsymm⟩

/-- Sharpness of the positivity guard $0 < r$ in Glaisher's theorem: at $r = 0$ and $n = 1$,
`restricted 1 (¬ 0 ∣ ·)` has cardinality $1$ whereas `countRestricted 1 0` is empty. -/
theorem card_restricted_not_dvd_ne_card_countRestricted_zero :
    (restricted 1 (¬ 0 ∣ ·)).card ≠ (countRestricted 1 0).card := by
  have hrest : restricted 1 (¬ 0 ∣ ·) = Finset.univ := by ext p; simp [restricted]
  have hcnt : countRestricted 1 0 = ∅ := by ext p; simp [countRestricted]
  rw [hrest, hcnt, Finset.card_univ, Fintype.card_unique, Finset.card_empty]; exact one_ne_zero

end Papers.arxiv_2312_02620
