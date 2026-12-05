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

public import Papers.arxiv_2307_12434.Defs

/-!
# Recurrence for Generalized Arndt Compositions

Bijective proof of the linear recurrence for the counts $a(n, k)$ of generalized Arndt
compositions $A(n, k)$ for all $n \ge 3$ and $k \in \mathbb{Z}$, following Section 4 of Brian
Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`),
proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_12434.genArndtOddEquiv`, `Papers.arxiv_2307_12434.card_genArndtOddFinset`:
  bijection $A^o(n, k) \simeq A(n - 1, k)$ and cardinality identity for $1 \le n$.
- `Papers.arxiv_2307_12434.genArndtEvenSumEquiv`,
  `Papers.arxiv_2307_12434.genArndtEvenEquivDouble`,
  `Papers.arxiv_2307_12434.card_genArndtEvenFinset_of_neg`: explicit bijections and cardinality
  identity $a^e(n, k) = 2 a(n - 2, k) - a(n - 2 + k, k)$ for $3 \le n$ and $k < 0$.
- `Papers.arxiv_2307_12434.card_genArndtEvenFinset_of_nonneg`: cardinality identity
  $a^e(n, k) = a^e(n - 2, k) + a(n - 3 - k, k)$ for $3 \le n$ and $0 \le k$.
- `Papers.arxiv_2307_12434.genArndtCount_rec_of_nonpos`,
  `Papers.arxiv_2307_12434.genArndtCount_rec_of_nonneg`,
  `Papers.arxiv_2307_12434.genArndtCount_rec`: the full piecewise recurrence for $a(n, k)$
  for all $3 \le n$ and $k \in \mathbb{Z}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 4, Table 9 (, `main.tex:419-433`): small-value checks
  `genArndtCount_four_neg_one`, `genArndtCount_five_neg_two`, `genArndtCount_six_one`.
- Section 4, Theorem 4.2 (, `main.tex:438-503`):
  - First bijection (`main.tex:449-459`): `genArndtOddEquiv`, `card_genArndtOddFinset`.
  - Second bijection (`main.tex:450, 482-503`): `genArndtEvenSumEquiv`, `genArndtEvenEquivDouble`,
    `card_genArndtEvenFinset_of_neg`.
  - Recurrence (`main.tex:438-442`): `genArndtCount_rec_of_nonpos`, `genArndtCount_rec_of_nonneg`,
    `genArndtCount_rec`.
- Section 4, Table 10 (, `main.tex:463-480`): `genArndtOddEquiv_example_411`,
  `genArndtOddEquiv_example_312`.
- Section 4, Table 11 (, `main.tex:507-526`): `genArndtEvenSumEquiv_example_51`,
  `genArndtEvenSumEquiv_example_3111`, `genArndtEvenSumEquiv_example_21`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Private block-level helpers -/

private lemma card_subtype_eq {α : Type*} [Fintype α] {P : α → Prop}
    [DecidablePred P] (s : Finset α) (hs : ∀ a, a ∈ s ↔ P a) :
    Fintype.card {a : α // P a} = #s := by
  classical
  rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ (hs a).symm)

private lemma subtype_blocks_ext {n : ℕ} {P : Composition n → Prop}
    {x y : {c : Composition n // P c}} (h : x.1.blocks = y.1.blocks) : x = y :=
  Subtype.ext (Composition.ext h)

private def ValidBlocks (n : ℕ) (k : ℤ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ IsGenArndtBlocks l k

private def mkGA {n : ℕ} {k : ℤ} {l : List ℕ} (h : ValidBlocks n k l) :
    {c : Composition n // IsGenArndt c k} :=
  ⟨⟨l, fun {_} hx ↦ h.1 _ hx, h.2.1⟩, isGenArndt_iff_blocks.mpr h.2.2⟩

private def mkGAE {n : ℕ} {k : ℤ} {l : List ℕ} (h : ValidBlocks n k l) (he : Even l.length) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} :=
  ⟨⟨l, fun {_} hx ↦ h.1 _ hx, h.2.1⟩, ⟨isGenArndt_iff_blocks.mpr h.2.2, he⟩⟩

private def mkGAO {n : ℕ} {k : ℤ} {l : List ℕ} (h : ValidBlocks n k l) (ho : Odd l.length) :
    {c : Composition n // IsGenArndt c k ∧ Odd c.length} :=
  ⟨⟨l, fun {_} hx ↦ h.1 _ hx, h.2.1⟩, ⟨isGenArndt_iff_blocks.mpr h.2.2, ho⟩⟩

private lemma validBlocks_append {n : ℕ} {k : ℤ} {l tail : List ℕ} (hl : Even l.length)
    (hpos : ∀ x ∈ l, 0 < x) (hga : IsGenArndtBlocks l k)
    (htpos : ∀ x ∈ tail, 0 < x) (hsum : l.sum + tail.sum = n) (htga : IsGenArndtBlocks tail k) :
    ValidBlocks n k (l ++ tail) :=
  ⟨fun x hx ↦ (List.mem_append.mp hx).elim (hpos x) (htpos x), by rw [List.sum_append, hsum],
    (isGenArndtBlocks_append_of_even hl k).mpr ⟨hga, htga⟩⟩

private lemma split_odd {n : ℕ} {k : ℤ} {c : Composition n} (hc : IsGenArndt c k)
    (ho : Odd c.length) :
    ∃ (l : List ℕ) (a : ℕ), c.blocks = l ++ [a] ∧ Even l.length ∧
      (∀ x ∈ l, 0 < x) ∧ IsGenArndtBlocks l k ∧ 0 < a ∧ l.sum + a = n := by
  have hne : c.blocks ≠ [] := by
    intro h; have h0 : c.length = 0 := by simp [Composition.length, h]
    rw [h0] at ho; exact Nat.not_odd_zero ho
  let l := c.blocks.dropLast; let a := c.blocks.getLast hne
  have hdeq : c.blocks = l ++ [a] := (List.dropLast_append_getLast hne).symm
  have hlen : c.length = l.length + 1 := by simp [Composition.length, hdeq]
  have he : Even l.length := by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
  exact ⟨l, a, hdeq, he, fun x hx ↦ c.blocks_pos (hdeq ▸ List.mem_append_left _ hx),
    ((isGenArndtBlocks_append_of_even he k).mp (hdeq ▸ isGenArndt_iff_blocks.mp hc)).1,
    c.blocks_pos (hdeq ▸ List.mem_append_right _ (by simp)),
    by have h := c.blocks_sum; rw [hdeq, List.sum_append] at h; simpa using h⟩

private lemma split_even {n : ℕ} (hn : 1 ≤ n) {k : ℤ} {c : Composition n}
    (hc : IsGenArndt c k) (he : Even c.length) :
    ∃ (l : List ℕ) (a b : ℕ), c.blocks = l ++ [a, b] ∧ Even l.length ∧ (∀ x ∈ l, 0 < x) ∧
      IsGenArndtBlocks l k ∧ 0 < a ∧ 0 < b ∧ (b : ℤ) + k < (a : ℤ) ∧ l.sum + a + b = n := by
  have hne : c.blocks ≠ [] := by intro h; have := c.blocks_sum; rw [h] at this; simp at this; omega
  let p := c.blocks.dropLast; let b := c.blocks.getLast hne
  have h1 : c.blocks = p ++ [b] := (List.dropLast_append_getLast hne).symm
  have hpne : p ≠ [] := by
    intro hp; have hl : c.length = 1 := by simp [Composition.length, h1, hp]
    rw [hl] at he; rcases he with ⟨m, hm⟩; omega
  let l := p.dropLast; let a := p.getLast hpne
  have hdeq : c.blocks = l ++ [a, b] := by
    rw [h1, (List.dropLast_append_getLast hpne).symm, List.append_assoc]; rfl
  have hl_even : Even l.length := by
    have hlen : c.length = l.length + 2 := by simp [Composition.length, hdeq]
    rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hga : IsGenArndtBlocks l k ∧ (b : ℤ) + k < (a : ℤ) := by
    have h := (isGenArndtBlocks_append_of_even hl_even k).mp (hdeq ▸ isGenArndt_iff_blocks.mp hc)
    simpa [isGenArndtBlocks_cons_cons] using h
  exact ⟨l, a, b, hdeq, hl_even, fun x hx ↦ c.blocks_pos (hdeq ▸ List.mem_append_left _ hx), hga.1,
    c.blocks_pos (hdeq ▸ List.mem_append_right _ (by simp)),
    c.blocks_pos (hdeq ▸ List.mem_append_right _ (by simp)), hga.2,
    by have h := c.blocks_sum; rw [hdeq, List.sum_append] at h; simp at h; omega⟩

private lemma odd_append_snoc {l : List ℕ} (hl : Even l.length) (a : ℕ) :
    Odd (l ++ [a]).length := by
  rcases hl with ⟨r, hr⟩; exact ⟨r, by simp; omega⟩

private lemma even_append_pair {l : List ℕ} (hl : Even l.length) (a b : ℕ) :
    Even (l ++ [a, b]).length := by
  rcases hl with ⟨r, hr⟩; exact ⟨r + 1, by simp; omega⟩

/-! ### Block-list bijective operations -/

private def addLastOdd (m : ℕ) (l : List ℕ) : List ℕ :=
  if Even l.length then l ++ [m]
  else match l.reverse with | [] => [m] | a :: r => r.reverse ++ [a + m]

private lemma addLastOdd_even (m : ℕ) {l : List ℕ} (he : Even l.length) :
    addLastOdd m l = l ++ [m] := by simp [addLastOdd, he]

private lemma addLastOdd_odd (m : ℕ) {l : List ℕ} (hl : Even l.length) (a : ℕ) :
    addLastOdd m (l ++ [a]) = l ++ [a + m] := by
  have hne : ¬ Even (l ++ [a]).length := Nat.not_even_iff_odd.mpr (odd_append_snoc hl a)
  rw [addLastOdd, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp

private def decLast (l : List ℕ) : List ℕ :=
  match l.reverse with
  | [] => []
  | a :: r => if a = 1 then r.reverse else r.reverse ++ [a - 1]

private lemma decLast_snoc (l : List ℕ) (a : ℕ) :
    decLast (l ++ [a]) = if a = 1 then l else l ++ [a - 1] := by simp [decLast]

private def evenNegFwdList (l : List ℕ) : Bool × List ℕ :=
  match l.reverse with
  | b :: a :: r =>
    if a = 1 then if b = 1 then (false, r.reverse) else (false, r.reverse ++ [b - 1])
    else if b = 1 then (true, r.reverse ++ [a - 1]) else (true, r.reverse ++ [a - 1, b - 1])
  | _ => (false, [])

private lemma evenNegFwdList_pair (l : List ℕ) (a b : ℕ) :
    evenNegFwdList (l ++ [a, b]) =
      if a = 1 then if b = 1 then (false, l) else (false, l ++ [b - 1])
      else if b = 1 then (true, l ++ [a - 1]) else (true, l ++ [a - 1, b - 1]) := by
  simp [evenNegFwdList]

private def incLastTwo (l : List ℕ) : List ℕ :=
  match l.reverse with
  | b :: a :: r => r.reverse ++ [a + 1, b + 1]
  | _ => []

private lemma incLastTwo_pair (l : List ℕ) (a b : ℕ) :
    incLastTwo (l ++ [a, b]) = l ++ [a + 1, b + 1] := by simp [incLastTwo]

private def evenNegRevLeftList (l : List ℕ) : List ℕ :=
  if Even l.length then incLastTwo l
  else match l.reverse with | [] => [] | x :: r => r.reverse ++ [x + 1, 1]

private lemma evenNegRevLeftList_odd {l : List ℕ} (hl : Even l.length) (x : ℕ) :
    evenNegRevLeftList (l ++ [x]) = l ++ [x + 1, 1] := by
  have hne : ¬ Even (l ++ [x]).length := Nat.not_even_iff_odd.mpr (odd_append_snoc hl x)
  rw [evenNegRevLeftList, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp

private lemma evenNegRevLeftList_even {l : List ℕ} (hl : Even l.length) (x y : ℕ) :
    evenNegRevLeftList (l ++ [x, y]) = l ++ [x + 1, y + 1] := by
  rw [evenNegRevLeftList, ite_eq_left_iff.mpr fun h ↦ (h (even_append_pair hl x y)).elim,
    incLastTwo_pair]

private def evenNegRevRightList (m : ℕ) (l : List ℕ) : Bool × List ℕ :=
  if Even l.length then (true, l ++ [1, 1])
  else match l.reverse with
    | [] => (true, [1, 1])
    | x :: r =>
      if x < m then (true, r.reverse ++ [1, x + 1])
      else if x = m then (false, r.reverse) else (false, r.reverse ++ [x - m])

private lemma evenNegRevRightList_even (m : ℕ) {l : List ℕ} (he : Even l.length) :
    evenNegRevRightList m l = (true, l ++ [1, 1]) := by simp [evenNegRevRightList, he]

private lemma evenNegRevRightList_odd (m : ℕ) {l : List ℕ} (hl : Even l.length) (x : ℕ) :
    evenNegRevRightList m (l ++ [x]) =
      if x < m then (true, l ++ [1, x + 1])
      else if x = m then (false, l) else (false, l ++ [x - m]) := by
  have hne : ¬ Even (l ++ [x]).length := Nat.not_even_iff_odd.mpr (odd_append_snoc hl x)
  rw [evenNegRevRightList, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp

private def evenNonnegFwdList (m : ℕ) (l : List ℕ) : Bool × List ℕ :=
  match l.reverse with
  | b :: a :: r =>
    if b = 1 then if a = m + 2 then (false, r.reverse) else (false, r.reverse ++ [a - (m + 2)])
    else (true, r.reverse ++ [a - 1, b - 1])
  | _ => (false, [])

private lemma evenNonnegFwdList_pair (m : ℕ) (l : List ℕ) (a b : ℕ) :
    evenNonnegFwdList m (l ++ [a, b]) =
      if b = 1 then if a = m + 2 then (false, l) else (false, l ++ [a - (m + 2)])
      else (true, l ++ [a - 1, b - 1]) := by simp [evenNonnegFwdList]

private def evenNonnegRevRightList (m : ℕ) (l : List ℕ) : List ℕ :=
  if Even l.length then l ++ [m + 2, 1]
  else match l.reverse with | [] => [m + 2, 1] | z :: r => r.reverse ++ [z + (m + 2), 1]

private lemma evenNonnegRevRightList_even (m : ℕ) {l : List ℕ} (he : Even l.length) :
    evenNonnegRevRightList m l = l ++ [m + 2, 1] := by simp [evenNonnegRevRightList, he]

private lemma evenNonnegRevRightList_odd (m : ℕ) {l : List ℕ} (hl : Even l.length) (z : ℕ) :
    evenNonnegRevRightList m (l ++ [z]) = l ++ [z + (m + 2), 1] := by
  have hne : ¬ Even (l ++ [z]).length := Nat.not_even_iff_odd.mpr (odd_append_snoc hl z)
  rw [evenNonnegRevRightList, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp

/-! ### First bijection: odd-length generalized Arndt compositions -/

private def oddFwd {n : ℕ} (hn : 1 ≤ n) (k : ℤ)
    (c : {c : Composition n // IsGenArndt c k ∧ Odd c.length}) :
    {c : Composition (n - 1) // IsGenArndt c k} :=
  mkGA (l := decLast c.1.blocks) <| by
    obtain ⟨l, a, hdeq, hl, hpos, hga, ha, hsum⟩ := split_odd c.2.1 c.2.2
    rw [hdeq, decLast_snoc]; split_ifs with ha1
    · exact ⟨hpos, by omega, hga⟩
    · exact validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp)

private def oddRev {n : ℕ} (hn : 1 ≤ n) (k : ℤ)
    (d : {c : Composition (n - 1) // IsGenArndt c k}) :
    {c : Composition n // IsGenArndt c k ∧ Odd c.length} :=
  have hs : ValidBlocks n k (addLastOdd 1 d.1.blocks) ∧ Odd (addLastOdd 1 d.1.blocks).length := by
    by_cases he : Even d.1.length
    · rw [addLastOdd_even 1 he]
      exact ⟨validBlocks_append he (fun _ hx ↦ d.1.blocks_pos hx) (isGenArndt_iff_blocks.mp d.2)
          (by simp) (by simp [d.1.blocks_sum]; omega) (by simp), odd_append_snoc he 1⟩
    · obtain ⟨l, a, hdeq, hl, hpos, hga, ha, hsum⟩ := split_odd d.2 (Nat.not_even_iff_odd.mp he)
      rw [hdeq, addLastOdd_odd 1 hl]
      exact ⟨validBlocks_append hl hpos hga (by simp) (by simp; omega) (by simp),
        odd_append_snoc hl (a + 1)⟩
  mkGAO hs.1 hs.2

/-- Bijection between odd-length generalized Arndt compositions $A^o(n, k)$ and $A(n - 1, k)$ for
all `1 ≤ n` and `k : ℤ`, obtained by decrementing (or removing) the final part. -/
def genArndtOddEquiv {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    {c : Composition n // IsGenArndt c k ∧ Odd c.length} ≃
      {c : Composition (n - 1) // IsGenArndt c k} where
  toFun := oddFwd hn k
  invFun := oddRev hn k
  left_inv c := by
    apply subtype_blocks_ext; dsimp only [oddFwd, oddRev, mkGA, mkGAO]
    obtain ⟨l, a, hdeq, hl, _, _, ha, _⟩ := split_odd c.2.1 c.2.2
    rw [hdeq, decLast_snoc]; split_ifs with ha1
    · rw [addLastOdd_even 1 hl, ha1]
    · rw [addLastOdd_odd 1 hl]; congr 2; omega
  right_inv d := by
    apply subtype_blocks_ext; dsimp only [oddFwd, oddRev, mkGA, mkGAO]
    by_cases he : Even d.1.length
    · rw [addLastOdd_even 1 he, decLast_snoc]; simp
    · obtain ⟨l, a, hdeq, hl, _, _, ha, _⟩ := split_odd d.2 (Nat.not_even_iff_odd.mp he)
      rw [hdeq, addLastOdd_odd 1 hl, decLast_snoc]
      have hne1 : a + 1 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim]; simp

/-- For `1 ≤ n` and any `k : ℤ`, the number of odd-length generalized Arndt compositions of `n`
equals the total number of generalized Arndt compositions of `n - 1`. -/
theorem card_genArndtOddFinset {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    #(genArndtOddFinset n k) = #(genArndtFinset (n - 1) k) := by
  rw [← card_subtype_eq _ fun _ ↦ mem_genArndtOddFinset,
    ← card_subtype_eq _ fun _ ↦ mem_genArndtFinset]
  exact Fintype.card_congr (genArndtOddEquiv hn k)

/-! ### Second bijection: even-length generalized Arndt compositions for `k < 0` -/

private def evenNegFwdEven {n : ℕ} (hn : 3 ≤ n) {k : ℤ}
    (c : {c : Composition n // IsGenArndt c k ∧ Even c.length}) :
    {c : Composition (n - 2) // IsGenArndt c k} ⊕ {c : Composition (n - 2) // IsGenArndt c k} :=
  let r := mkGA (l := (evenNegFwdList c.1.blocks).2) <| by
    obtain ⟨l, a, b, hdeq, hl, hpos, hga, ha, hb, hab, hsum⟩ := split_even (by omega) c.2.1 c.2.2
    rw [hdeq, evenNegFwdList_pair]; split_ifs with ha1 hb1 hb1
    · exact ⟨hpos, by simp; omega, hga⟩
    · exact validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp)
    · exact validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp)
    · exact validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp; omega)
  if (evenNegFwdList c.1.blocks).1 then Sum.inl r else Sum.inr r

private def evenNegFwdRem {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0) (hnk : 0 ≤ (n : ℤ) - 2 + k)
    (d : {c : Composition ((n : ℤ) - 2 + k).toNat // IsGenArndt c k}) :
    {c : Composition (n - 2) // IsGenArndt c k} :=
  mkGA (l := addLastOdd (-k).toNat d.1.blocks) <| by
    by_cases he : Even d.1.length
    · rw [addLastOdd_even (-k).toNat he]
      exact validBlocks_append he (fun _ hx ↦ d.1.blocks_pos hx) (isGenArndt_iff_blocks.mp d.2)
        (by simp; omega) (by simp [d.1.blocks_sum]; omega) (by simp)
    · obtain ⟨l, z, hdeq, hl, hpos, hga, hz, hsum⟩ := split_odd d.2 (Nat.not_even_iff_odd.mp he)
      rw [hdeq, addLastOdd_odd (-k).toNat hl]
      exact validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp)

private def evenNegRevLeft {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (e : {c : Composition (n - 2) // IsGenArndt c k}) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} :=
  have hs : ValidBlocks n k (evenNegRevLeftList e.1.blocks) ∧
      Even (evenNegRevLeftList e.1.blocks).length := by
    by_cases he : Even e.1.length
    · obtain ⟨l, x, y, hdeq, hl, hpos, hga, hx, hy, hxy, hsum⟩ := split_even (by omega) e.2 he
      rw [hdeq, evenNegRevLeftList_even hl]
      exact ⟨validBlocks_append hl hpos hga (by simp) (by simp; omega) (by simp; omega),
        even_append_pair hl _ _⟩
    · obtain ⟨l, x, hdeq, hl, hpos, hga, hx, hsum⟩ := split_odd e.2 (Nat.not_even_iff_odd.mp he)
      rw [hdeq, evenNegRevLeftList_odd hl]
      exact ⟨validBlocks_append hl hpos hga (by simp) (by simp; omega) (by simp; omega),
        even_append_pair hl _ _⟩
  mkGAE hs.1 hs.2

private lemma evenNegRevRight_spec {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (e : {c : Composition (n - 2) // IsGenArndt c k}) :
    let res := evenNegRevRightList (-k).toNat e.1.blocks
    (res.1 = true → ValidBlocks n k res.2 ∧ Even res.2.length) ∧
      (res.1 = false → 0 ≤ (n : ℤ) - 2 + k ∧ ValidBlocks ((n : ℤ) - 2 + k).toNat k res.2) := by
  by_cases he : Even e.1.length
  · dsimp only; rw [evenNegRevRightList_even (-k).toNat he]
    exact ⟨fun _ ↦ ⟨validBlocks_append he (fun _ hx ↦ e.1.blocks_pos hx)
        (isGenArndt_iff_blocks.mp e.2) (by simp) (by simp [e.1.blocks_sum]; omega) (by simp; omega),
        even_append_pair he _ _⟩, fun h ↦ by simp at h⟩
  · obtain ⟨l, x, hdeq, hl, hpos, hga, hx, hsum⟩ := split_odd e.2 (Nat.not_even_iff_odd.mp he)
    dsimp only; rw [hdeq, evenNegRevRightList_odd (-k).toNat hl]
    split_ifs with hxm hxmeq
    · exact ⟨fun _ ↦ ⟨validBlocks_append hl hpos hga (by simp) (by simp; omega) (by simp; omega),
        even_append_pair hl _ _⟩, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨by omega, ⟨hpos, by simp; omega, hga⟩⟩⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨by omega,
        validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp)⟩⟩

private def evenNegRevRight {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (e : {c : Composition (n - 2) // IsGenArndt c k}) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} ⊕
      {c : Composition ((n : ℤ) - 2 + k).toNat // IsGenArndt c k} :=
  have hs := evenNegRevRight_spec hn hk e
  if hf : (evenNegRevRightList (-k).toNat e.1.blocks).1 = true then
    Sum.inl (mkGAE (hs.1 hf).1 (hs.1 hf).2)
  else Sum.inr (mkGA (hs.2 (Bool.eq_false_iff.mpr hf)).2)

private def evenNegRevRightLt {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (hnk : (n : ℤ) - 2 + k < 0) (e : {c : Composition (n - 2) // IsGenArndt c k}) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} :=
  have hs := evenNegRevRight_spec hn hk e
  have hf : (evenNegRevRightList (-k).toNat e.1.blocks).1 = true := by
    by_contra h; exact (not_le.mpr hnk) (hs.2 (Bool.eq_false_iff.mpr h)).1
  mkGAE (hs.1 hf).1 (hs.1 hf).2

private lemma evenNegFwdEven_evenNegRevLeft {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (e : {c : Composition (n - 2) // IsGenArndt c k}) :
    evenNegFwdEven hn (evenNegRevLeft hn hk e) = Sum.inl e := by
  have hblk : evenNegFwdList (evenNegRevLeftList e.1.blocks) = (true, e.1.blocks) := by
    by_cases he : Even e.1.length
    · obtain ⟨l, x, y, hdeq, hl, _, _, hx, hy, _, _⟩ := split_even (by omega) e.2 he
      rw [hdeq, evenNegRevLeftList_even hl, evenNegFwdList_pair]
      have hx1 : x + 1 ≠ 1 := by omega
      have hy1 : y + 1 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hx1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hy1 h).elim]
      simp
    · obtain ⟨l, x, hdeq, hl, _, _, hx, _⟩ := split_odd e.2 (Nat.not_even_iff_odd.mp he)
      rw [hdeq, evenNegRevLeftList_odd hl, evenNegFwdList_pair]
      have hx1 : x + 1 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hx1 h).elim]; simp
  dsimp only [evenNegFwdEven, evenNegRevLeft, mkGA, mkGAE]
  simp only [hblk, ↓reduceIte]

private lemma evenNeg_left_inv_list {n : ℕ} (hn : 3 ≤ n) {k : ℤ}
    (c : {c : Composition n // IsGenArndt c k ∧ Even c.length}) :
    let res := evenNegFwdList c.1.blocks
    (res.1 = true → evenNegRevLeftList res.2 = c.1.blocks) ∧
      (res.1 = false → evenNegRevRightList (-k).toNat res.2 = (true, c.1.blocks)) := by
  obtain ⟨l, a, b, hdeq, hl, _, _, ha, hb, hab, _⟩ := split_even (by omega) c.2.1 c.2.2
  dsimp only; rw [hdeq, evenNegFwdList_pair]; split_ifs with ha1 hb1 hb1
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by rw [evenNegRevRightList_even (-k).toNat hl, ha1, hb1]⟩
  · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
    rw [evenNegRevRightList_odd (-k).toNat hl]
    have hlt : b - 1 < (-k).toNat := by omega
    have hb' : b - 1 + 1 = b := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, hb', ha1]
  · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    rw [evenNegRevLeftList_odd hl]
    have ha' : a - 1 + 1 = a := by omega
    rw [ha', hb1]
  · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    rw [evenNegRevLeftList_even hl]
    have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    rw [ha', hb']

private lemma evenNeg_right_inv_inr_list {n : ℕ} {k : ℤ}
    (e : {c : Composition (n - 2) // IsGenArndt c k}) :
    let m := (-k).toNat; let res := evenNegRevRightList m e.1.blocks
    (res.1 = true → evenNegFwdList res.2 = (false, e.1.blocks)) ∧
      (res.1 = false → addLastOdd m res.2 = e.1.blocks) := by
  intro m; by_cases he : Even e.1.length
  · dsimp only; rw [evenNegRevRightList_even m he]
    exact ⟨fun _ ↦ by rw [evenNegFwdList_pair]; simp, fun h ↦ by simp at h⟩
  · obtain ⟨l, x, hdeq, hl, _, _, hx, _⟩ := split_odd e.2 (Nat.not_even_iff_odd.mp he)
    dsimp only; rw [hdeq, evenNegRevRightList_odd m hl]; split_ifs with hxm hxmeq
    · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
      rw [evenNegFwdList_pair]; have hx1 : x + 1 ≠ 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_right_iff.mpr fun h ↦ (hx1 h).elim]
      simp
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ by rw [addLastOdd_even m hl, hxmeq]⟩
    · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
      rw [addLastOdd_odd m hl]
      have hadd : x - m + m = x := by omega
      rw [hadd]

/-- Second bijection for generalized Arndt compositions when `3 ≤ n`, `k < 0`, and
`0 ≤ (n : ℤ) - 2 + k`:
$A^e(n, k) \oplus A(n - 2 + k, k) \simeq A(n - 2, k) \oplus A(n - 2, k)$. -/
def genArndtEvenSumEquiv {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (hnk : 0 ≤ (n : ℤ) - 2 + k) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} ⊕
        {c : Composition ((n : ℤ) - 2 + k).toNat // IsGenArndt c k} ≃
      {c : Composition (n - 2) // IsGenArndt c k} ⊕
        {c : Composition (n - 2) // IsGenArndt c k} where
  toFun := Sum.elim (evenNegFwdEven hn) (fun d ↦ Sum.inr (evenNegFwdRem hn hk hnk d))
  invFun := Sum.elim (fun e ↦ Sum.inl (evenNegRevLeft hn hk e)) (evenNegRevRight hn hk)
  left_inv x := by
    rcases x with c | d
    · have hl := evenNeg_left_inv_list hn c
      dsimp only [Sum.elim, evenNegFwdEven]; split_ifs with hf
      · exact congrArg Sum.inl (subtype_blocks_ext (by
          dsimp only [Sum.elim, evenNegRevLeft, mkGA, mkGAE]; exact hl.1 hf))
      · have hr := hl.2 (Bool.eq_false_iff.mpr hf)
        dsimp only [Sum.elim, evenNegRevRight, mkGA, mkGAE]
        simp only [hr, ↓reduceDIte]
    · have hblk : evenNegRevRightList (-k).toNat (addLastOdd (-k).toNat d.1.blocks) =
          (false, d.1.blocks) := by
        by_cases he : Even d.1.length
        · rw [addLastOdd_even (-k).toNat he, evenNegRevRightList_odd (-k).toNat he]; simp
        · obtain ⟨l, z, hdeq, hl, _, _, hz, _⟩ := split_odd d.2 (Nat.not_even_iff_odd.mp he)
          rw [hdeq, addLastOdd_odd (-k).toNat hl, evenNegRevRightList_odd (-k).toNat hl]
          have hlt : ¬ z + (-k).toNat < (-k).toNat := by omega
          have hne : z + (-k).toNat ≠ (-k).toNat := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          simp
      dsimp only [Sum.elim, evenNegRevRight, evenNegFwdRem, mkGA, mkGAE]
      simp only [hblk, Bool.false_eq_true, ↓reduceDIte]
  right_inv y := by
    rcases y with e | e
    · simpa [Sum.elim] using evenNegFwdEven_evenNegRevLeft hn hk e
    · have hr := evenNeg_right_inv_inr_list e
      dsimp only [Sum.elim, evenNegRevRight]; split_ifs with hf
      · have hfwd := hr.1 hf
        dsimp only [Sum.elim, evenNegFwdEven, mkGA, mkGAE]
        simp only [hfwd, Bool.false_eq_true, ↓reduceIte]
      · exact congrArg Sum.inr (subtype_blocks_ext (by
          dsimp only [Sum.elim, evenNegFwdRem, mkGA]; exact hr.2 (Bool.eq_false_iff.mpr hf)))

/-- Second bijection for generalized Arndt compositions when `3 ≤ n`, `k < 0`, and
`(n : ℤ) - 2 + k < 0`:
$A^e(n, k) \simeq A(n - 2, k) \oplus A(n - 2, k)$. -/
def genArndtEvenEquivDouble {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0)
    (hnk : (n : ℤ) - 2 + k < 0) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} ≃
      {c : Composition (n - 2) // IsGenArndt c k} ⊕
        {c : Composition (n - 2) // IsGenArndt c k} where
  toFun := evenNegFwdEven hn
  invFun := Sum.elim (evenNegRevLeft hn hk) (evenNegRevRightLt hn hk hnk)
  left_inv c := by
    have hl := evenNeg_left_inv_list hn c
    dsimp only [evenNegFwdEven]; split_ifs with hf
    · exact subtype_blocks_ext (by
        dsimp only [Sum.elim, evenNegRevLeft, mkGA, mkGAE]; exact hl.1 hf)
    · exact subtype_blocks_ext (by
        dsimp only [Sum.elim, evenNegRevRightLt, mkGA, mkGAE]; rw [hl.2 (Bool.eq_false_iff.mpr hf)])
  right_inv y := by
    rcases y with e | e
    · simpa [Sum.elim] using evenNegFwdEven_evenNegRevLeft hn hk e
    · have hr := evenNeg_right_inv_inr_list e
      have hs := evenNegRevRight_spec hn hk e
      have hf : (evenNegRevRightList (-k).toNat e.1.blocks).1 = true := by
        by_contra h; exact (not_le.mpr hnk) (hs.2 (Bool.eq_false_iff.mpr h)).1
      have hfwd := hr.1 hf
      dsimp only [Sum.elim, evenNegRevRightLt, evenNegFwdEven, mkGA, mkGAE]
      simp only [hfwd, Bool.false_eq_true, ↓reduceIte]

/-- For `3 ≤ n` and `k < 0`, the even-length generalized Arndt composition count satisfies
$a^e(n, k) = 2 a(n - 2, k) - a(n - 2 + k, k)$. -/
theorem card_genArndtEvenFinset_of_neg {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k < 0) :
    (#(genArndtEvenFinset n k) : ℤ) =
      2 * genArndtCount ((n : ℤ) - 2) k - genArndtCount ((n : ℤ) - 2 + k) k := by
  have hn2 : genArndtCount ((n : ℤ) - 2) k = (#(genArndtFinset (n - 2) k) : ℤ) := by
    have h : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
    rw [h, genArndtCount_natCast]
  rw [hn2]
  by_cases hnk : 0 ≤ (n : ℤ) - 2 + k
  · have hcard := Fintype.card_congr (genArndtEvenSumEquiv hn hk hnk)
    simp only [Fintype.card_sum, card_subtype_eq _ fun _ ↦ mem_genArndtEvenFinset,
      card_subtype_eq _ fun _ ↦ mem_genArndtFinset] at hcard
    rw [genArndtCount_def, ite_eq_left_iff.mpr fun h ↦ (h hnk).elim]; omega
  · have hlt : (n : ℤ) - 2 + k < 0 := not_le.mp hnk
    have hcard := Fintype.card_congr (genArndtEvenEquivDouble hn hk hlt)
    simp only [Fintype.card_sum, card_subtype_eq _ fun _ ↦ mem_genArndtEvenFinset,
      card_subtype_eq _ fun _ ↦ mem_genArndtFinset] at hcard
    rw [genArndtCount_of_neg hlt]; omega

/-! ### Even-length bijection for `0 ≤ k` -/

private lemma genArndtEvenFinset_eq_empty_of_lt {r : ℕ} (hr : 1 ≤ r) {k : ℤ}
    (h : (r : ℤ) < k + 3) : genArndtEvenFinset r k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc; rw [mem_genArndtEvenFinset] at hc
  obtain ⟨_, _, _, _, _, _, _, _, _, hab, hsum⟩ := split_even hr hc.1 hc.2; omega

private lemma evenNonnegFwd_spec {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : 0 ≤ k)
    (hnk : 0 ≤ (n : ℤ) - 3 - k) (c : {c : Composition n // IsGenArndt c k ∧ Even c.length}) :
    let res := evenNonnegFwdList k.toNat c.1.blocks
    (res.1 = true → ValidBlocks (n - 2) k res.2 ∧ Even res.2.length) ∧
      (res.1 = false → ValidBlocks ((n : ℤ) - 3 - k).toNat k res.2) := by
  have hm : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  obtain ⟨l, a, b, hdeq, hl, hpos, hga, ha, hb, hab, hsum⟩ := split_even (by omega) c.2.1 c.2.2
  dsimp only; rw [hdeq, evenNonnegFwdList_pair]; split_ifs with hb1 ham
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨hpos, by simp; omega, hga⟩⟩
  · exact ⟨fun h ↦ by simp at h,
      fun _ ↦ validBlocks_append hl hpos hga (by simp; omega) (by simp; omega) (by simp)⟩
  · exact ⟨fun _ ↦ ⟨validBlocks_append hl hpos hga (by simp; omega) (by simp; omega)
        (by simp; omega), even_append_pair hl _ _⟩, fun h ↦ by simp at h⟩

private def evenNonnegFwd {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : 0 ≤ k)
    (hnk : 0 ≤ (n : ℤ) - 3 - k)
    (c : {c : Composition n // IsGenArndt c k ∧ Even c.length}) :
    {c : Composition (n - 2) // IsGenArndt c k ∧ Even c.length} ⊕
      {c : Composition ((n : ℤ) - 3 - k).toNat // IsGenArndt c k} :=
  have hs := evenNonnegFwd_spec hn hk hnk c
  if hf : (evenNonnegFwdList k.toNat c.1.blocks).1 = true then
    Sum.inl (mkGAE (hs.1 hf).1 (hs.1 hf).2)
  else Sum.inr (mkGA (hs.2 (Bool.eq_false_iff.mpr hf)))

private def evenNonnegRev {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : 0 ≤ k)
    (hnk : 0 ≤ (n : ℤ) - 3 - k) :
    {c : Composition (n - 2) // IsGenArndt c k ∧ Even c.length} ⊕
        {c : Composition ((n : ℤ) - 3 - k).toNat // IsGenArndt c k} →
      {c : Composition n // IsGenArndt c k ∧ Even c.length}
  | Sum.inl d =>
    have hs : ValidBlocks n k (incLastTwo d.1.blocks) ∧ Even (incLastTwo d.1.blocks).length := by
      obtain ⟨l, x, y, hdeq, hl, hpos, hga, hx, hy, hxy, hsum⟩ := split_even (by omega) d.2.1 d.2.2
      rw [hdeq, incLastTwo_pair]
      exact ⟨validBlocks_append hl hpos hga (by simp) (by simp; omega) (by simp; omega),
        even_append_pair hl _ _⟩
    mkGAE hs.1 hs.2
  | Sum.inr d =>
    have hm : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    have hs : ValidBlocks n k (evenNonnegRevRightList k.toNat d.1.blocks) ∧
        Even (evenNonnegRevRightList k.toNat d.1.blocks).length := by
      by_cases he : Even d.1.length
      · rw [evenNonnegRevRightList_even k.toNat he]
        exact ⟨validBlocks_append he (fun _ hx ↦ d.1.blocks_pos hx) (isGenArndt_iff_blocks.mp d.2)
            (by simp) (by simp [d.1.blocks_sum]; omega) (by simp; omega), even_append_pair he _ _⟩
      · obtain ⟨l, z, hdeq, hl, hpos, hga, hz, hsum⟩ := split_odd d.2 (Nat.not_even_iff_odd.mp he)
        rw [hdeq, evenNonnegRevRightList_odd k.toNat hl]
        exact ⟨validBlocks_append hl hpos hga (by simp) (by simp; omega) (by simp; omega),
          even_append_pair hl _ _⟩
    mkGAE hs.1 hs.2

private def evenNonnegSumEquiv {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : 0 ≤ k)
    (hnk : 0 ≤ (n : ℤ) - 3 - k) :
    {c : Composition n // IsGenArndt c k ∧ Even c.length} ≃
      {c : Composition (n - 2) // IsGenArndt c k ∧ Even c.length} ⊕
        {c : Composition ((n : ℤ) - 3 - k).toNat // IsGenArndt c k} where
  toFun := evenNonnegFwd hn hk hnk
  invFun := evenNonnegRev hn hk hnk
  left_inv c := by
    have hm : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    obtain ⟨l, a, b, hdeq, hl, _, _, ha, hb, hab, _⟩ := split_even (by omega) c.2.1 c.2.2
    have hinv :
        let res := evenNonnegFwdList k.toNat c.1.blocks
        (res.1 = true → incLastTwo res.2 = c.1.blocks) ∧
          (res.1 = false → evenNonnegRevRightList k.toNat res.2 = c.1.blocks) := by
      dsimp only; rw [hdeq, evenNonnegFwdList_pair]; split_ifs with hb1 ham
      · exact ⟨fun h ↦ by simp at h,
          fun _ ↦ by rw [evenNonnegRevRightList_even k.toNat hl, hb1, ham]⟩
      · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
        rw [evenNonnegRevRightList_odd k.toNat hl]
        have ha' : a - (k.toNat + 2) + (k.toNat + 2) = a := by omega
        rw [ha', hb1]
      · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
        rw [incLastTwo_pair]
        have ha' : a - 1 + 1 = a := by omega
        have hb' : b - 1 + 1 = b := by omega
        rw [ha', hb']
    dsimp only [evenNonnegFwd]; split_ifs with hf
    · exact subtype_blocks_ext (by dsimp only [evenNonnegRev, mkGAE]; exact hinv.1 hf)
    · exact subtype_blocks_ext (by
        dsimp only [evenNonnegRev, mkGA, mkGAE]; exact hinv.2 (Bool.eq_false_iff.mpr hf))
  right_inv y := by
    rcases y with d | d
    · obtain ⟨l, x, y, hdeq, _, _, _, _, hy, _, _⟩ := split_even (by omega) d.2.1 d.2.2
      have hblk : evenNonnegFwdList k.toNat (incLastTwo d.1.blocks) = (true, d.1.blocks) := by
        rw [hdeq, incLastTwo_pair, evenNonnegFwdList_pair]
        have hy1 : y + 1 ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hy1 h).elim]; simp
      dsimp only [evenNonnegRev, evenNonnegFwd, mkGA, mkGAE]
      simp only [hblk, ↓reduceDIte]
    · have hblk : evenNonnegFwdList k.toNat (evenNonnegRevRightList k.toNat d.1.blocks) =
          (false, d.1.blocks) := by
        by_cases he : Even d.1.length
        · rw [evenNonnegRevRightList_even k.toNat he, evenNonnegFwdList_pair]; simp
        · obtain ⟨l, z, hdeq, hl, _, _, hz, _⟩ := split_odd d.2 (Nat.not_even_iff_odd.mp he)
          rw [hdeq, evenNonnegRevRightList_odd k.toNat hl, evenNonnegFwdList_pair]
          have hne : z + (k.toNat + 2) ≠ k.toNat + 2 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp
      dsimp only [evenNonnegRev, evenNonnegFwd, mkGA, mkGAE]
      simp only [hblk, Bool.false_eq_true, ↓reduceDIte]

/-- For `3 ≤ n` and `0 ≤ k`, the even-length generalized Arndt composition count satisfies
$a^e(n, k) = a^e(n - 2, k) + a(n - 3 - k, k)$. -/
theorem card_genArndtEvenFinset_of_nonneg {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : 0 ≤ k) :
    (#(genArndtEvenFinset n k) : ℤ) =
      #(genArndtEvenFinset (n - 2) k) + genArndtCount ((n : ℤ) - 3 - k) k := by
  by_cases hnk : 0 ≤ (n : ℤ) - 3 - k
  · have hcard := Fintype.card_congr (evenNonnegSumEquiv hn hk hnk)
    simp only [Fintype.card_sum, card_subtype_eq _ fun _ ↦ mem_genArndtEvenFinset,
      card_subtype_eq _ fun _ ↦ mem_genArndtFinset] at hcard
    rw [genArndtCount_def, ite_eq_left_iff.mpr fun h ↦ (h hnk).elim]; omega
  · have hlt : (n : ℤ) - 3 - k < 0 := not_le.mp hnk
    rw [genArndtEvenFinset_eq_empty_of_lt (by omega) (by omega),
      genArndtEvenFinset_eq_empty_of_lt (by omega) (by omega), genArndtCount_of_neg hlt]; simp

/-! ### Full recurrence for generalized Arndt compositions -/

private lemma genArndtCount_sub_of_le {n : ℕ} {d : ℕ} (h : d ≤ n) (k : ℤ) :
    genArndtCount ((n : ℤ) - (d : ℤ)) k = (#(genArndtFinset (n - d) k) : ℤ) := by
  have heq : (n : ℤ) - (d : ℤ) = ((n - d : ℕ) : ℤ) := by omega
  rw [heq, genArndtCount_natCast]

/-- Recurrence for `genArndtCount` when `3 ≤ n` and `0 ≤ k`:
$a(n, k) = a(n - 1, k) + a(n - 2, k) - a(n - 3, k) + a(n - 3 - k, k)$. -/
theorem genArndtCount_rec_of_nonneg {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : 0 ≤ k) :
    genArndtCount n k =
      genArndtCount ((n : ℤ) - 1) k + genArndtCount ((n : ℤ) - 2) k -
        genArndtCount ((n : ℤ) - 3) k + genArndtCount ((n : ℤ) - 3 - k) k := by
  have h1 : genArndtCount ((n : ℤ) - 1) k = (#(genArndtFinset (n - 1) k) : ℤ) := by
    simpa using genArndtCount_sub_of_le (n := n) (d := 1) (by omega) k
  have h2 : genArndtCount ((n : ℤ) - 2) k = (#(genArndtFinset (n - 2) k) : ℤ) := by
    simpa using genArndtCount_sub_of_le (n := n) (d := 2) (by omega) k
  have h3 : genArndtCount ((n : ℤ) - 3) k = (#(genArndtFinset (n - 3) k) : ℤ) := by
    simpa using genArndtCount_sub_of_le (n := n) (d := 3) (by omega) k
  rw [genArndtCount_natCast, h1, h2, h3]
  have hpart := card_genArndtFinset_eq_odd_add_even n k
  have hodd := card_genArndtOddFinset (n := n) (by omega) k
  have heven := card_genArndtEvenFinset_of_nonneg hn hk
  have hpart2 := card_genArndtFinset_eq_odd_add_even (n - 2) k
  have hodd2 := card_genArndtOddFinset (n := n - 2) (by omega) k
  have hsub : n - 2 - 1 = n - 3 := by omega
  rw [hsub] at hodd2; omega

/-- Recurrence for `genArndtCount` when `3 ≤ n` and `k ≤ 0`:
$a(n, k) = a(n - 1, k) + 2 a(n - 2, k) - a(n - 2 + k, k)$. -/
theorem genArndtCount_rec_of_nonpos {n : ℕ} (hn : 3 ≤ n) {k : ℤ} (hk : k ≤ 0) :
    genArndtCount n k =
      genArndtCount ((n : ℤ) - 1) k + 2 * genArndtCount ((n : ℤ) - 2) k -
        genArndtCount ((n : ℤ) - 2 + k) k := by
  rcases hk.lt_or_eq with hlt | rfl
  · have h1 : genArndtCount ((n : ℤ) - 1) k = (#(genArndtFinset (n - 1) k) : ℤ) := by
      simpa using genArndtCount_sub_of_le (n := n) (d := 1) (by omega) k
    rw [genArndtCount_natCast, h1]
    have hpart := card_genArndtFinset_eq_odd_add_even n k
    have hodd := card_genArndtOddFinset (n := n) (by omega) k
    have heven := card_genArndtEvenFinset_of_neg hn hlt
    omega
  · have h0 := genArndtCount_rec_of_nonneg hn (le_refl (0 : ℤ))
    simp only [sub_zero, add_zero] at h0 ⊢; omega

/-- Combined piecewise recurrence for generalized Arndt composition counts $a(n, k)$ valid for
all `3 ≤ n` and `k : ℤ`. -/
theorem genArndtCount_rec {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    genArndtCount n k =
      if k ≤ 0 then
        genArndtCount ((n : ℤ) - 1) k + 2 * genArndtCount ((n : ℤ) - 2) k -
          genArndtCount ((n : ℤ) - 2 + k) k
      else
        genArndtCount ((n : ℤ) - 1) k + genArndtCount ((n : ℤ) - 2) k -
          genArndtCount ((n : ℤ) - 3) k + genArndtCount ((n : ℤ) - 3 - k) k := by
  split_ifs with hk
  · exact genArndtCount_rec_of_nonpos hn hk
  · exact genArndtCount_rec_of_nonneg hn (by omega)

/-! ### Base cases and concrete examples -/

/-- For every `k : ℤ`, there is a unique generalized Arndt composition of `1`. -/
theorem card_genArndtFinset_one (k : ℤ) : #(genArndtFinset 1 k) = 1 := by
  have heq : genArndtFinset 1 k = {ones 1} := by
    ext c
    have hc : c = ones 1 := by
      ext1; match hb : c.blocks with
      | [] => have := c.blocks_sum; simp [hb] at this
      | [a] => have := c.blocks_sum; simp [hb] at this; simp [this]
      | a :: b :: _ =>
        have ha : 0 < a := c.blocks_pos (by simp [hb])
        have hb' : 0 < b := c.blocks_pos (by simp [hb])
        have := c.blocks_sum; simp [hb] at this; omega
    subst hc; simp [isGenArndt_iff_blocks]
  rw [heq, Finset.card_singleton]

/-- For `k : ℤ`, the number of generalized Arndt compositions of `2` is `2` if `k < 0` and `1`
if `0 ≤ k`. -/
theorem card_genArndtFinset_two (k : ℤ) :
    #(genArndtFinset 2 k) = if k < 0 then 2 else 1 := by
  let c2 : Composition 2 := ⟨[2], by simp, by simp⟩
  let c11 : Composition 2 := ⟨[1, 1], by simp, by simp⟩
  have hne : c2 ≠ c11 := fun h ↦ absurd (congrArg Composition.blocks h) (by simp [c2, c11])
  have hall : ∀ c : Composition 2, c = c2 ∨ c = c11 := by
    intro c; match hb : c.blocks with
    | [] => have := c.blocks_sum; simp [hb] at this
    | [a] => left; ext1; have := c.blocks_sum; simp [hb] at this; simp [c2, hb, this]
    | [a, b] =>
      have ha : 0 < a := c.blocks_pos (by simp [hb])
      have hb' : 0 < b := c.blocks_pos (by simp [hb])
      have := c.blocks_sum; simp [hb] at this; right; ext1; simp [c11, hb]; omega
    | a :: b :: d :: _ =>
      have ha : 0 < a := c.blocks_pos (by simp [hb])
      have hb' : 0 < b := c.blocks_pos (by simp [hb])
      have hd : 0 < d := c.blocks_pos (by simp [hb])
      have := c.blocks_sum; simp [hb] at this; omega
  have hc2 : IsGenArndt c2 k := by simp [isGenArndt_iff_blocks, c2]
  have hc11 : IsGenArndt c11 k ↔ k < 0 := by
    simp only [isGenArndt_iff_blocks, c11, isGenArndtBlocks_cons_cons, isGenArndtBlocks_nil,
      and_true]; omega
  split_ifs with hk
  · have heq : genArndtFinset 2 k = {c2, c11} := by
      ext c; rcases hall c with rfl | rfl <;> simp [hc2, hc11.mpr hk]
    rw [heq, Finset.card_pair hne]
  · have heq : genArndtFinset 2 k = {c2} := by
      ext c; rcases hall c with rfl | rfl
      · simp [hc2]
      · simp [hne.symm, hc11, hk]
    rw [heq, Finset.card_singleton]

private lemma genArndtCount_small (k : ℤ) :
    genArndtCount 0 k = 1 ∧ genArndtCount 1 k = 1 ∧
      genArndtCount 2 k = if k < 0 then 2 else 1 := by
  refine ⟨by simpa using genArndtCount_natCast 0 k,
    by simpa [card_genArndtFinset_one k] using genArndtCount_natCast 1 k, ?_⟩
  have h := genArndtCount_natCast 2 k; rw [card_genArndtFinset_two k] at h
  split_ifs at h ⊢ <;> simpa using h

/-- Small-value verification: $a(4, -1) = 6$. -/
theorem genArndtCount_four_neg_one : genArndtCount 4 (-1) = 6 := by
  obtain ⟨h0, h1, h2⟩ := genArndtCount_small (-1)
  have h2' : genArndtCount 2 (-1) = 2 := by simpa using h2
  have h3 : genArndtCount 3 (-1) = genArndtCount 2 (-1) + 2 * genArndtCount 1 (-1) -
      genArndtCount 0 (-1) := genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := -1) (by omega)
  have h4 : genArndtCount 4 (-1) = genArndtCount 3 (-1) + 2 * genArndtCount 2 (-1) -
      genArndtCount 1 (-1) := genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := -1) (by omega)
  omega

/-- Small-value verification: $a(5, -2) = 14$. -/
theorem genArndtCount_five_neg_two : genArndtCount 5 (-2) = 14 := by
  have hm1 : genArndtCount (-1) (-2) = 0 := genArndtCount_of_neg (by omega) (-2)
  obtain ⟨h0, h1, h2⟩ := genArndtCount_small (-2)
  have h2' : genArndtCount 2 (-2) = 2 := by simpa using h2
  have h3 : genArndtCount 3 (-2) = genArndtCount 2 (-2) + 2 * genArndtCount 1 (-2) -
      genArndtCount (-1) (-2) :=
    genArndtCount_rec_of_nonpos (n := 3) (by omega) (k := -2) (by omega)
  have h4 : genArndtCount 4 (-2) = genArndtCount 3 (-2) + 2 * genArndtCount 2 (-2) -
      genArndtCount 0 (-2) := genArndtCount_rec_of_nonpos (n := 4) (by omega) (k := -2) (by omega)
  have h5 : genArndtCount 5 (-2) = genArndtCount 4 (-2) + 2 * genArndtCount 3 (-2) -
      genArndtCount 1 (-2) := genArndtCount_rec_of_nonpos (n := 5) (by omega) (k := -2) (by omega)
  omega

/-- Small-value verification: $a(6, 1) = 5$. -/
theorem genArndtCount_six_one : genArndtCount 6 1 = 5 := by
  have hm1 : genArndtCount (-1) 1 = 0 := genArndtCount_of_neg (by omega) 1
  obtain ⟨h0, h1, h2⟩ := genArndtCount_small 1
  have h2' : genArndtCount 2 1 = 1 := by simpa using h2
  have h3 : genArndtCount 3 1 = genArndtCount 2 1 + genArndtCount 1 1 -
      genArndtCount 0 1 + genArndtCount (-1) 1 :=
    genArndtCount_rec_of_nonneg (n := 3) (by omega) (k := 1) (by omega)
  have h4 : genArndtCount 4 1 = genArndtCount 3 1 + genArndtCount 2 1 -
      genArndtCount 1 1 + genArndtCount 0 1 :=
    genArndtCount_rec_of_nonneg (n := 4) (by omega) (k := 1) (by omega)
  have h5 : genArndtCount 5 1 = genArndtCount 4 1 + genArndtCount 3 1 -
      genArndtCount 2 1 + genArndtCount 1 1 :=
    genArndtCount_rec_of_nonneg (n := 5) (by omega) (k := 1) (by omega)
  have h6 : genArndtCount 6 1 = genArndtCount 5 1 + genArndtCount 4 1 -
      genArndtCount 3 1 + genArndtCount 2 1 :=
    genArndtCount_rec_of_nonneg (n := 6) (by omega) (k := 1) (by omega)
  omega

/-- Explicit evaluation of `genArndtOddEquiv` on `(4, 1, 1) ∈ A^o(6, -1)`, yielding `(4, 1)`. -/
theorem genArndtOddEquiv_example_411 :
    (genArndtOddEquiv (n := 6) (by omega) (-1)
      ⟨⟨[4, 1, 1], by decide, by decide⟩,
        ⟨by simp [isGenArndt_iff_blocks], ⟨1, by decide⟩⟩⟩).1.blocks = [4, 1] := by
  dsimp only [genArndtOddEquiv, Equiv.coe_fn_mk, oddFwd, mkGA]
  simpa using decLast_snoc [4, 1] 1

/-- Explicit evaluation of `genArndtOddEquiv` on `(3, 1, 2) ∈ A^o(6, -1)`, yielding `(3, 1, 1)`. -/
theorem genArndtOddEquiv_example_312 :
    (genArndtOddEquiv (n := 6) (by omega) (-1)
      ⟨⟨[3, 1, 2], by decide, by decide⟩,
        ⟨by simp [isGenArndt_iff_blocks], ⟨1, by decide⟩⟩⟩).1.blocks = [3, 1, 1] := by
  dsimp only [genArndtOddEquiv, Equiv.coe_fn_mk, oddFwd, mkGA]
  simpa using decLast_snoc [3, 1] 2

/-- Explicit evaluation of `genArndtEvenSumEquiv` on `Sum.inl (5, 1) ∈ A^e(6, -1)`, yielding
`Sum.inl (4)` in the first copy of `A(4, -1)`. -/
theorem genArndtEvenSumEquiv_example_51 :
    (genArndtEvenSumEquiv (n := 6) (by omega) (k := -1) (by omega) (by omega)
      (Sum.inl ⟨⟨[5, 1], by decide, by decide⟩,
        ⟨by simp [isGenArndt_iff_blocks], ⟨1, by decide⟩⟩⟩)).elim
      (fun e ↦ Sum.inl e.1.blocks) (fun e ↦ Sum.inr e.1.blocks) = Sum.inl [4] := by
  dsimp only [genArndtEvenSumEquiv, Equiv.coe_fn_mk, Sum.elim, evenNegFwdEven, mkGA]
  have h : evenNegFwdList [5, 1] = (true, [4]) := by simpa using evenNegFwdList_pair [] 5 1
  simp [h]

/-- Explicit evaluation of `genArndtEvenSumEquiv` on `Sum.inl (3, 1, 1, 1) ∈ A^e(6, -1)`,
yielding `Sum.inr (3, 1)` in the second copy of `A(4, -1)`. -/
theorem genArndtEvenSumEquiv_example_3111 :
    (genArndtEvenSumEquiv (n := 6) (by omega) (k := -1) (by omega) (by omega)
      (Sum.inl ⟨⟨[3, 1, 1, 1], by decide, by decide⟩,
        ⟨by simp [isGenArndt_iff_blocks], ⟨2, by decide⟩⟩⟩)).elim
      (fun e ↦ Sum.inl e.1.blocks) (fun e ↦ Sum.inr e.1.blocks) = Sum.inr [3, 1] := by
  dsimp only [genArndtEvenSumEquiv, Equiv.coe_fn_mk, Sum.elim, evenNegFwdEven, mkGA]
  have h : evenNegFwdList [3, 1, 1, 1] = (false, [3, 1]) := by
    simpa using evenNegFwdList_pair [3, 1] 1 1
  simp [h]

/-- Explicit evaluation of `genArndtEvenSumEquiv` on `Sum.inr (2, 1) ∈ A(3, -1)`, yielding
`Sum.inr (2, 1, 1)` in the second copy of `A(4, -1)`. -/
theorem genArndtEvenSumEquiv_example_21 :
    (genArndtEvenSumEquiv (n := 6) (by omega) (k := -1) (by omega) (by omega)
      (Sum.inr ⟨⟨[2, 1], by decide, by decide⟩,
        by simp [isGenArndt_iff_blocks]⟩)).elim
      (fun e ↦ Sum.inl e.1.blocks) (fun e ↦ Sum.inr e.1.blocks) = Sum.inr [2, 1, 1] := by
  dsimp only [genArndtEvenSumEquiv, Equiv.coe_fn_mk, Sum.elim, evenNegFwdRem, mkGA]
  have h : addLastOdd 1 [2, 1] = [2, 1, 1] := by
    simpa using addLastOdd_even 1 (l := [2, 1]) ⟨1, rfl⟩
  simp [h]

end Papers.arxiv_2307_12434
