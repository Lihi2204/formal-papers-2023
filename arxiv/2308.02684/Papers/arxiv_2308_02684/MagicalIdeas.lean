module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Fernandez de soto Guerrero,
   "The odd Hummer principle", arXiv:2308.02684 (v2), https://arxiv.org/abs/2308.02684v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_02684.DatoAndOddHummer

/-!
# Magical Ideas: Three-Attribute Regularity, Combined Shuffles, and Odd Packet Flips

This module formalizes Section 6 of Sergio Fernandez de soto Guerrero, *The Odd Hummer
Principle* (`arXiv:2308.02684v2`) using the canonical `SignedPerm` carrier:

- `Corollary 6.1` (`main.tex:L307-L313`): three-attribute
  (color, orientation, position parity) determination law on alternating-color face-down decks
  under `datoSubgroup n` (when `Odd n`, unconditionally fixing the ternary XOR to `false`) and
  under `catoEvenGenSubgroup n` (when `Even n`, preserving a uniform deck-wide ternary XOR bit).
- `Example 6.2` (`main.tex:L316-L323`): explicit 6-card suited deck
  $(A\spadesuit, 2\heartsuit, 3\spadesuit, 4\heartsuit, 5\spadesuit, 6\heartsuit)$ under
  $\delta_2$, $\alpha$, $\delta_4$, yielding
  $(\overline{5\spadesuit}, \overline{4\heartsuit}, \overline{3\spadesuit}, A\spadesuit,
  6\heartsuit, \overline{2\heartsuit})$ with 5th card face-down red (`6♥`).
- `Example 6.3` (`main.tex:L326-L332`, *DATO and CATO together*): splitting an even-sized
  CATO-shuffled deck into two odd-sized piles (including `20 = 7 + 13`), applying DATO shuffles
  to the odd piles, recombining in either order, and proving the uniform three-attribute regularity
  still holds across the full deck.
- `Theorem 6.4` (`main.tex:L348-L354`, *More than DATO*) and `Example 6.5` (`main.tex:L357-L359`):
  odd-packet-flip groups $\langle \tau_m, \alpha \rangle$ (`Even n`) and
  $\langle \tau_m, \gamma_j \rangle$ (`Odd n`) preserving alternation of any binary card property,
  specialized to 17-card and 20-card alternating decks.
-/

@[expose] public section

namespace Papers.arxiv_2308_02684

/-! ## Alternating decks and Corollary 6.1 -/

private lemma xor_rot3 (q s p : Bool) : xor q (xor s p) = xor s (xor p q) := by
  decide +revert

private lemma xor_flip_last (c o p b : Bool) (h : xor c (xor o (!p)) = b) :
    xor c (xor o p) = !b := by
  decide +revert

private lemma xor_eval_flip_last (c o p b : Bool) (h : xor c (xor o p) = !b) :
    xor c (xor o (!p)) = b := by
  decide +revert

private lemma xor_eval_flip_last' (c o p b : Bool) (h : xor c (xor o p) = b) :
    xor c (xor o (!p)) = !b := by
  decide +revert

private lemma three_attr_reconstruct (b c o p : Bool)
    (h : xor c (xor o p) = b) :
    c = xor b (xor o p) ∧ o = xor b (xor c p) ∧ p = xor b (xor c o) := by
  decide +revert

private lemma cardColor_of_beq_black (col : CardColor) (x : Bool)
    (h : (col == .black) = x) :
    col = (if x then .black else .red) := by
  cases col
  · subst h
    rfl
  · subst h
    rfl

/-- `Corollary 6.1` (odd-`n` DATO case, `main.tex:L307-L313`):
given a deck of `n` face-down cards (`Odd n`) alternating `red, black, red, black, ...`, after any
DATO shuffle `g ∈ datoSubgroup n`, at every position `i : Fin n` any two of the three attributes
(color `(A i).1`, orientation `(A i).2`, parity of 1-based position `Even (i.val + 1)`) uniquely
determine the third. -/
theorem coro_tree_caulities_odd {n : ℕ} (hn : Odd n) {g : SignedPerm n}
    (hg : g ∈ datoSubgroup n) (i : Fin n) :
    let A := shuffleDeck (altRedBlackDeck n) g
    (A i).1 = (if xor (A i).2 (decide (Even (i.val + 1))) then .black else .red) ∧
      (A i).2 = xor ((A i).1 == .black) (decide (Even (i.val + 1))) ∧
      decide (Even (i.val + 1)) = xor ((A i).1 == .black) (A i).2 := by
  intro A
  have hbit : cardParityBit g i = false := datoSubgroup_le_zeroParitySubgroup hn hg i
  have hc_eq : ((A i).1 == .black) = decide (Even ((g.perm i).val + 1)) := by
    simp [A, shuffleDeck_apply, altRedBlackDeck_is_black_beq]
  have ho_eq : (A i).2 = g.sign i := by
    simp [A, shuffleDeck_apply]
  have hxor : xor ((A i).1 == .black) (xor (A i).2 (decide (Even (i.val + 1)))) = false := by
    rw [hc_eq, ho_eq, xor_rot3]
    exact hbit
  rcases three_attr_reconstruct false ((A i).1 == .black) (A i).2 (decide (Even (i.val + 1)))
    hxor with ⟨hc, ho, hp⟩
  simp only [Bool.false_xor] at hc ho hp
  exact ⟨cardColor_of_beq_black (A i).1 _ hc, ho, hp⟩

/-- `Corollary 6.1` (unified odd-DATO and even-CATO deck-wide law,
`main.tex:L307-L313`): given `altRedBlackDeck n` shuffled by `g ∈ datoSubgroup n` (when `Odd n`)
or `g ∈ catoEvenGenSubgroup n` (when `Even n`), there exists a uniform deck-wide parity bit
`b : Bool` (`b = false` for all odd-`n` DATO shuffles; for even-`n` CATO shuffles, `b` equals the
cut-shift parity and is determined by inspecting any single reference card) such that at every
position `i : Fin n`, any two of `(color, orientation, position parity)` uniquely determine the
third. -/
theorem coro_tree_caulities_uniform (n : ℕ) {g : SignedPerm n}
    (hg : (Odd n ∧ g ∈ datoSubgroup n) ∨ (Even n ∧ g ∈ catoEvenGenSubgroup n)) :
    let A := shuffleDeck (altRedBlackDeck n) g
    ∃ b : Bool,
      (Odd n → b = false) ∧
      ∀ i : Fin n,
        (A i).1 = (if xor b (xor (A i).2 (decide (Even (i.val + 1)))) then .black else .red) ∧
          (A i).2 = xor b (xor ((A i).1 == .black) (decide (Even (i.val + 1)))) ∧
          decide (Even (i.val + 1)) = xor b (xor ((A i).1 == .black) (A i).2) := by
  intro A
  have hunif : ∃ b : Bool, (Odd n → b = false) ∧ ∀ i : Fin n, cardParityBit g i = b := by
    rcases hg with ⟨hn, hgd⟩ | ⟨hne, hgc⟩
    · exact ⟨false, fun _ ↦ rfl, datoSubgroup_le_zeroParitySubgroup hn hgd⟩
    · rcases catoEvenGenSubgroup_le_uniformParitySubgroup hne hgc with ⟨b, hb⟩
      refine ⟨b, fun hodd ↦ ?_, hb⟩
      exact absurd hne (Nat.not_even_iff_odd.mpr hodd)
  rcases hunif with ⟨b, hb_odd, hb⟩
  refine ⟨b, hb_odd, fun i ↦ ?_⟩
  have hbi := hb i
  have hc_eq : ((A i).1 == .black) = decide (Even ((g.perm i).val + 1)) := by
    simp [A, shuffleDeck_apply, altRedBlackDeck_is_black_beq]
  have ho_eq : (A i).2 = g.sign i := by
    simp [A, shuffleDeck_apply]
  have hxor : xor ((A i).1 == .black) (xor (A i).2 (decide (Even (i.val + 1)))) = b := by
    rw [hc_eq, ho_eq, xor_rot3]
    exact hbi
  rcases three_attr_reconstruct b ((A i).1 == .black) (A i).2 (decide (Even (i.val + 1)))
    hxor with ⟨hc, ho, hp⟩
  exact ⟨cardColor_of_beq_black (A i).1 _ hc, ho, hp⟩

/-! ## Example 6.2 (`main.tex:L316-L323`) -/

/-- Initial 6-card face-down suited deck $(A\spadesuit, 2\heartsuit, 3\spadesuit, 4\heartsuit,
5\spadesuit, 6\heartsuit)$ from `Example 6.2` (`main.tex:L319`). -/
def exampleSixSuitDeck : Fin 6 → (ℕ × CardSuit) × Bool :=
  ![((1, .spades), false), ((2, .hearts), false), ((3, .spades), false),
    ((4, .hearts), false), ((5, .spades), false), ((6, .hearts), false)]

/-- Composite CATO shuffle $\delta_2 \alpha \delta_4$ from `Example 6.2` (`main.tex:L319-L320`). -/
def exampleSixCatoShuffle : SignedPerm 6 :=
  flipTop 6 2 * cutOne 6 * flipTop 6 4

/-- `Example 6.2` (`main.tex:L316-L323`): applying $\delta_2$, then $\alpha$, then $\delta_4$ to
$(A\spadesuit, 2\heartsuit, 3\spadesuit, 4\heartsuit, 5\spadesuit, 6\heartsuit)$ yields
$(\overline{5\spadesuit}, \overline{4\heartsuit}, \overline{3\spadesuit}, A\spadesuit,
6\heartsuit, \overline{2\heartsuit})$, lies in `catoSubgroup 3`, and places a face-down red card
(`6♥`) in the fifth position (`Fin` index `4`). -/
theorem example_6_2_six_card_cato :
    exampleSixCatoShuffle ∈ catoSubgroup 3 ∧
      List.ofFn (shuffleDeck exampleSixSuitDeck exampleSixCatoShuffle) =
        [((5, .spades), true), ((4, .hearts), true), ((3, .spades), true),
         ((1, .spades), false), ((6, .hearts), false), ((2, .hearts), true)] ∧
      (shuffleDeck exampleSixSuitDeck exampleSixCatoShuffle 4).2 = false ∧
      (shuffleDeck exampleSixSuitDeck exampleSixCatoShuffle 4).1.2.color = .red := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact flipTop_mem_catoSubgroup (n := 3) ⟨1, rfl⟩ (by decide)
    · exact cutOne_mem_catoSubgroup 3
    · exact flipTop_mem_catoSubgroup (n := 3) ⟨2, rfl⟩ (by decide)
  · decide
  · decide
  · decide

/-! ## Example 6.3 (`main.tex:L326-L332`): DATO and CATO together -/

/-- Top `m₁`-card pile cut from an `(m₁ + m₂)`-card deck (`Example 6.3`, `main.tex:L330-L332`). -/
def topPile {m₁ m₂ : ℕ} {α : Type*} (D : Fin (m₁ + m₂) → α × Bool) : Fin m₁ → α × Bool :=
  fun i ↦ D (Fin.castAdd m₂ i)

/-- Bottom `m₂`-card pile remaining after cutting `m₁` cards (`Example 6.3`,
`main.tex:L330-L332`). -/
def bottomPile {m₁ m₂ : ℕ} {α : Type*} (D : Fin (m₁ + m₂) → α × Bool) : Fin m₂ → α × Bool :=
  fun j ↦ D (Fin.natAdd m₁ j)

/-- Recombining an `m₁`-card pile on top of an `m₂`-card pile (`Example 6.3`,
`main.tex:L330-L332`). -/
def recombinePiles {m₁ m₂ : ℕ} {α : Type*} (P₁ : Fin m₁ → α × Bool) (P₂ : Fin m₂ → α × Bool) :
    Fin (m₁ + m₂) → α × Bool :=
  Fin.append P₁ P₂

private lemma decide_even_natAdd_odd {m₁ m₂ : ℕ} (hm₁ : Odd m₁) (q : Fin m₂) :
    decide (Even ((Fin.natAdd m₁ q).val + 1)) = !decide (Even (q.val + 1)) := by
  simp only [Fin.val_natAdd]
  rcases hm₁ with ⟨r, rfl⟩
  have hx := xor_decide_even_eq_true (a := 2 * r + 1 + q.val + 1) (b := q.val + 1) (by omega)
  generalize decide (Even (2 * r + 1 + q.val + 1)) = x at hx ⊢
  generalize decide (Even (q.val + 1)) = y at hx ⊢
  revert hx
  decide +revert

/-- General theorem for *DATO and CATO together* (`main.tex:L326-L332`): let `m₁` and `m₂` be odd
(so `m₁ + m₂` is even). Starting from `altRedBlackDeck (m₁ + m₂)`, applying any CATO shuffle
`g_cato ∈ catoEvenGenSubgroup (m₁ + m₂)`, cutting into two odd-sized piles of sizes `m₁` and `m₂`,
applying arbitrary DATO shuffles `g₁ ∈ datoSubgroup m₁` and `g₂ ∈ datoSubgroup m₂` to the two
piles, and recombining them (either `P₁'` atop `P₂'` or `P₂'` atop `P₁'`) preserves the uniform
three-attribute XOR regularity across the entire `(m₁ + m₂)`-card deck. -/
theorem dato_and_cato_together {m₁ m₂ : ℕ} (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    {g_cato : SignedPerm (m₁ + m₂)}
    (hcato : g_cato ∈ catoEvenGenSubgroup (m₁ + m₂))
    {g₁ : SignedPerm m₁} (hg₁ : g₁ ∈ datoSubgroup m₁)
    {g₂ : SignedPerm m₂} (hg₂ : g₂ ∈ datoSubgroup m₂) :
    let D₁ := shuffleDeck (altRedBlackDeck (m₁ + m₂)) g_cato
    let P₁' := shuffleDeck (topPile D₁) g₁
    let P₂' := shuffleDeck (bottomPile D₁) g₂
    (∃ b : Bool, ∀ i : Fin (m₁ + m₂),
      let c := recombinePiles P₁' P₂' i
      xor (c.1 == .black) (xor c.2 (decide (Even (i.val + 1)))) = b) ∧
    (∃ b' : Bool, ∀ i : Fin (m₂ + m₁),
      let c := recombinePiles P₂' P₁' i
      xor (c.1 == .black) (xor c.2 (decide (Even (i.val + 1)))) = b') := by
  intro D₁ P₁' P₂'
  have hev_sum : Even (m₁ + m₂) := hm₁.add_odd hm₂
  rcases catoEvenGenSubgroup_le_uniformParitySubgroup hev_sum hcato with ⟨b, hb⟩
  have hD₁ : ∀ k : Fin (m₁ + m₂),
      xor ((D₁ k).1 == .black) (xor (D₁ k).2 (decide (Even (k.val + 1)))) = b := by
    intro k
    have hbk := hb k
    simp only [D₁, shuffleDeck_apply, altRedBlackDeck_is_black_beq, altRedBlackDeck_snd,
      Bool.xor_false]
    rw [xor_rot3]
    exact hbk
  have hP₁' : ∀ i : Fin m₁,
      xor ((P₁' i).1 == .black) (xor (P₁' i).2 (decide (Even (i.val + 1)))) = b := by
    intro i
    have hcol : (P₁' i).1 = (topPile D₁ (g₁.perm i)).1 := rfl
    rw [hcol, dato_shuffleDeck_orient_pos_xor hm₁ (topPile D₁) hg₁ i]
    simpa [topPile] using hD₁ (Fin.castAdd m₂ (g₁.perm i))
  have hP₂' : ∀ j : Fin m₂,
      xor ((P₂' j).1 == .black) (xor (P₂' j).2 (decide (Even (j.val + 1)))) = !b := by
    intro j
    have hcol : (P₂' j).1 = (bottomPile D₁ (g₂.perm j)).1 := rfl
    rw [hcol, dato_shuffleDeck_orient_pos_xor hm₂ (bottomPile D₁) hg₂ j]
    have hbase := hD₁ (Fin.natAdd m₁ (g₂.perm j))
    rw [decide_even_natAdd_odd hm₁] at hbase
    exact xor_flip_last _ _ _ b hbase
  refine ⟨⟨b, fun i ↦ ?_⟩, ⟨!b, fun i ↦ ?_⟩⟩
  · by_cases hi : i.val < m₁
    · let i₁ : Fin m₁ := ⟨i.val, hi⟩
      have hi_eq : i = Fin.castAdd m₂ i₁ := Fin.ext rfl
      rw [hi_eq]
      simpa [recombinePiles, Fin.append_left] using hP₁' i₁
    · let j₂ : Fin m₂ := ⟨i.val - m₁, by omega⟩
      have hi_eq : i = Fin.natAdd m₁ j₂ := by
        ext
        simp only [Fin.val_natAdd, j₂]
        omega
      rw [hi_eq]
      simp only [recombinePiles, Fin.append_right]
      rw [decide_even_natAdd_odd hm₁]
      exact xor_eval_flip_last _ _ _ b (hP₂' j₂)
  · by_cases hi : i.val < m₂
    · let j₂ : Fin m₂ := ⟨i.val, hi⟩
      have hi_eq : i = Fin.castAdd m₁ j₂ := Fin.ext rfl
      rw [hi_eq]
      simpa [recombinePiles, Fin.append_left] using hP₂' j₂
    · let i₁ : Fin m₁ := ⟨i.val - m₂, by omega⟩
      have hi_eq : i = Fin.natAdd m₂ i₁ := by
        ext
        simp only [Fin.val_natAdd, i₁]
        omega
      rw [hi_eq]
      simp only [recombinePiles, Fin.append_right]
      rw [decide_even_natAdd_odd hm₂]
      exact xor_eval_flip_last' _ _ _ b (hP₁' i₁)

/-- `Example 6.3` (`main.tex:L330-L332`): concrete 20-card specialization where a 20-card
CATO-shuffled alternating deck is split into a 7-card stack left on the table (`g₁ = 1`) and a
13-card hand pile shuffled by any `g₂ ∈ datoSubgroup 13`, then recombined into 20 cards while
preserving the uniform three-attribute `Corollary 6.1` regularity. -/
theorem example_6_3_twenty_split_seven_thirteen
    {g_cato : SignedPerm (7 + 13)}
    (hcato : g_cato ∈ catoEvenGenSubgroup (7 + 13))
    {g₂ : SignedPerm 13} (hg₂ : g₂ ∈ datoSubgroup 13) :
    let D₁ := shuffleDeck (altRedBlackDeck (7 + 13)) g_cato
    let D_final := recombinePiles (topPile D₁) (shuffleDeck (bottomPile D₁) g₂)
    ∃ b : Bool, ∀ i : Fin (7 + 13),
      (D_final i).1 =
        (if xor b (xor (D_final i).2 (decide (Even (i.val + 1)))) then .black else .red) ∧
      (D_final i).2 = xor b (xor ((D_final i).1 == .black) (decide (Even (i.val + 1)))) ∧
      decide (Even (i.val + 1)) = xor b (xor ((D_final i).1 == .black) (D_final i).2) := by
  intro D₁ D_final
  have hmain := dato_and_cato_together (m₁ := 7) (m₂ := 13) ⟨3, by decide⟩ ⟨6, by decide⟩
    hcato (Subgroup.one_mem (datoSubgroup 7)) hg₂
  rcases hmain.1 with ⟨b, hb⟩
  refine ⟨b, fun i ↦ ?_⟩
  have hbi : xor ((D_final i).1 == .black) (xor (D_final i).2 (decide (Even (i.val + 1)))) = b := by
    simpa [D_final, D₁, shuffleDeck_one] using hb i
  rcases three_attr_reconstruct b ((D_final i).1 == .black) (D_final i).2
    (decide (Even (i.val + 1))) hbi with ⟨hc, ho, hp⟩
  exact ⟨cardColor_of_beq_black (D_final i).1 _ hc, ho, hp⟩

/-! ## Theorem 6.4 (`More than DATO`, `main.tex:L348-L354`) and Example 6.5 (`L357-L359`) -/

/-- Position-parity shift bit `xor (Even pos) (Even origPos)` ignoring orientation. -/
def posParityShiftBit {m : ℕ} (g : SignedPerm m) (i : Fin m) : Bool :=
  xor (decide (Even (i.val + 1))) (decide (Even ((g.perm i).val + 1)))

@[simp]
lemma posParityShiftBit_one (m : ℕ) (i : Fin m) :
    posParityShiftBit (1 : SignedPerm m) i = false := by
  by_cases h : Even (i.val + 1)
  · simp [posParityShiftBit, h]
  · simp [posParityShiftBit, h]

private lemma xor_trans_three (p₀ p₁ p₂ : Bool) :
    xor p₀ p₂ = xor (xor p₁ p₂) (xor p₀ p₁) := by
  decide +revert

private lemma xor_eq_false_symm (a b : Bool) (h : xor a b = false) : b = a := by
  decide +revert

lemma posParityShiftBit_mul {m : ℕ} (g₁ g₂ : SignedPerm m) (i : Fin m) :
    posParityShiftBit (g₁ * g₂) i =
      xor (posParityShiftBit g₁ (g₂.perm i)) (posParityShiftBit g₂ i) := by
  simp only [posParityShiftBit, SignedPerm.mul_perm, Equiv.Perm.mul_apply]
  exact xor_trans_three _ _ _

/-- Subgroup of signed permutations shifting position parity by a uniform boolean `s : Bool` across
all positions `i : Fin m`. -/
def uniformPosParitySubgroup (m : ℕ) : Subgroup (SignedPerm m) where
  carrier := {g | ∃ s : Bool, ∀ i : Fin m, posParityShiftBit g i = s}
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rcases hg₁ with ⟨s₁, h₁⟩
    rcases hg₂ with ⟨s₂, h₂⟩
    refine ⟨xor s₁ s₂, fun i ↦ ?_⟩
    rw [posParityShiftBit_mul, h₁, h₂]
  one_mem' := ⟨false, posParityShiftBit_one m⟩
  inv_mem' {g} hg := by
    rcases hg with ⟨s, h⟩
    refine ⟨s, fun i ↦ ?_⟩
    have h1 : posParityShiftBit (g * g⁻¹) i = false := by
      rw [mul_inv_cancel]
      exact posParityShiftBit_one m i
    rw [posParityShiftBit_mul, h] at h1
    exact xor_eq_false_symm s (posParityShiftBit g⁻¹ i) h1

/-- Subgroup of signed permutations preserving position parity at every index (`posParityShiftBit =
false`). -/
def zeroPosParitySubgroup (m : ℕ) : Subgroup (SignedPerm m) where
  carrier := {g | ∀ i : Fin m, posParityShiftBit g i = false}
  mul_mem' {g₁ g₂} hg₁ hg₂ i := by
    rw [posParityShiftBit_mul, hg₁, hg₂]
    rfl
  one_mem' := posParityShiftBit_one m
  inv_mem' {g} hg i := by
    have h1 : posParityShiftBit (g * g⁻¹) i = false := by
      rw [mul_inv_cancel]
      exact posParityShiftBit_one m i
    rw [posParityShiftBit_mul, hg] at h1
    simpa using h1

lemma flipTop_odd_mem_zeroPosParitySubgroup {n m : ℕ} (hm : Odd m) (hmn : m ≤ n) :
    flipTop n m ∈ zeroPosParitySubgroup n := by
  intro i
  unfold posParityShiftBit
  rw [flipTop_perm_val hmn]
  rcases hm with ⟨r, rfl⟩
  by_cases hi : i.val < 2 * r + 1
  · simp only [hi, ↓reduceIte]
    apply xor_decide_even_eq_false
    omega
  · simp only [hi, ↓reduceIte]
    apply xor_decide_even_eq_false
    rfl

lemma oddFlipDatoSubgroup_le_zeroPosParitySubgroup {n : ℕ} (hn : Odd n) :
    oddFlipDatoSubgroup n ≤ zeroPosParitySubgroup n := by
  rw [oddFlipDatoSubgroup_def, Subgroup.closure_le]
  rintro g (⟨m, hm, hmn, rfl⟩ | ⟨j, hj, hjn, rfl⟩)
  · exact flipTop_odd_mem_zeroPosParitySubgroup hm hmn
  · intro i
    have hbi := dealComplete_mem_zeroParitySubgroup hn hj hjn i
    rw [cardParityBit_def, dealComplete_sign, Bool.false_xor] at hbi
    exact hbi

lemma oddFlipCatoSubgroup_le_uniformPosParitySubgroup (n : ℕ) :
    oddFlipCatoSubgroup n ≤ uniformPosParitySubgroup (2 * n) := by
  rw [oddFlipCatoSubgroup_def, Subgroup.closure_le]
  rintro g (rfl | ⟨m, hm, hmn, rfl⟩)
  · refine ⟨true, fun i ↦ ?_⟩
    have hc := cutOne_cardParityBit_even (m := 2 * n) ⟨n, by ring⟩ i
    rw [cardParityBit_def, cutOne_sign, Bool.false_xor] at hc
    exact hc
  · exact ⟨false, flipTop_odd_mem_zeroPosParitySubgroup hm hmn⟩

private lemma prop_val_of_shift (b₀ s p q : Bool) (h : xor p q = s) :
    xor b₀ q = (if p then !xor b₀ s else xor b₀ s) := by
  decide +revert

/-- `Theorem 6.4` (`More than DATO`, even-deck branch, `main.tex:L348-L354`): on an array of
`2 * n` face-down cards `fun i ↦ (P i, false)` interspersed by a binary property
`P : Fin (2 * n) → Bool` (`∀ i, P i = xor b₀ (decide (Even (i.val + 1)))`), under any shuffle
`g ∈ oddFlipCatoSubgroup n` ($\langle \tau_m, \alpha \rangle$), there exists a value `v_even : Bool`
such that all cards in even positions have property value `v_even` and all cards in odd positions
have the opposite value `!v_even`. -/
theorem theorem_6_4_more_than_dato_even (n : ℕ) (b₀ : Bool) (P : Fin (2 * n) → Bool)
    (hP : ∀ i : Fin (2 * n), P i = xor b₀ (decide (Even (i.val + 1))))
    {g : SignedPerm (2 * n)} (hg : g ∈ oddFlipCatoSubgroup n) :
    ∃ v_even : Bool, ∀ i : Fin (2 * n),
      (shuffleDeck (fun k ↦ (P k, false)) g i).1 =
        (if Even (i.val + 1) then v_even else !v_even) := by
  rcases oddFlipCatoSubgroup_le_uniformPosParitySubgroup n hg with ⟨s, hs⟩
  refine ⟨!xor b₀ s, fun i ↦ ?_⟩
  have hsi := prop_val_of_shift b₀ s (decide (Even (i.val + 1)))
    (decide (Even ((g.perm i).val + 1))) (hs i)
  simp only [shuffleDeck_apply, hP (g.perm i)]
  by_cases he : Even (i.val + 1)
  · simpa [he] using hsi
  · simpa [he] using hsi

/-- `Theorem 6.4` (`More than DATO`, odd-deck branch, `main.tex:L348-L354`): on an array of `n`
(`Odd n`) face-down cards `fun i ↦ (P i, false)` interspersed by a binary property
(`∀ i, P i = xor b₀ (decide (Even (i.val + 1)))`), under any shuffle `g ∈ oddFlipDatoSubgroup n`
($\langle \tau_m, \gamma_j \rangle$), all cards in even positions have property value `!b₀` and all
cards in odd positions have the opposite value `b₀`. -/
theorem theorem_6_4_more_than_dato_odd {n : ℕ} (hn : Odd n) (b₀ : Bool)
    (P : Fin n → Bool)
    (hP : ∀ i : Fin n, P i = xor b₀ (decide (Even (i.val + 1))))
    {g : SignedPerm n} (hg : g ∈ oddFlipDatoSubgroup n) (i : Fin n) :
    (shuffleDeck (fun k ↦ (P k, false)) g i).1 = (if Even (i.val + 1) then !b₀ else b₀) := by
  have hz := oddFlipDatoSubgroup_le_zeroPosParitySubgroup hn hg i
  have hsi := prop_val_of_shift b₀ false (decide (Even (i.val + 1)))
    (decide (Even ((g.perm i).val + 1))) hz
  simp only [Bool.xor_false] at hsi
  simp only [shuffleDeck_apply, hP (g.perm i)]
  by_cases he : Even (i.val + 1)
  · simpa [he] using hsi
  · simpa [he] using hsi

/-- `Example 6.5` (`main.tex:L357-L359`, 17-card $\langle \tau_m, \gamma_j \rangle$ case): for any
17-card alternating-color array `A : Fin 17 → CardColor × Bool`, after any shuffle
`g ∈ oddFlipDatoSubgroup 17`, every card in an odd position shares the color of the first card
`(shuffleDeck A g 0).1` and every card in an even position has the opposite color (in particular,
if the first card is `.black`, all odd positions are `.black` and all even positions are `.red`). -/
theorem example_6_5_seventeen_cards (c₀ : CardColor) (A : Fin 17 → CardColor × Bool)
    (hA : ∀ i : Fin 17, (A i).1 = if Even (i.val + 1) then c₀.opposite else c₀)
    {g : SignedPerm 17} (hg : g ∈ oddFlipDatoSubgroup 17) :
    let D := shuffleDeck A g
    (∀ i : Fin 17,
      (D i).1 = if Even (i.val + 1) then (D 0).1.opposite else (D 0).1) ∧
    ((D 0).1 = .black →
      ∀ i : Fin 17,
        (Odd (i.val + 1) → (D i).1 = .black) ∧ (Even (i.val + 1) → (D i).1 = .red)) := by
  intro D
  have hz_all := oddFlipDatoSubgroup_le_zeroPosParitySubgroup ⟨8, by decide⟩ hg
  have hD_eq : ∀ i : Fin 17, (D i).1 = if Even (i.val + 1) then c₀.opposite else c₀ := by
    intro i
    have hdec := xor_eq_false_symm _ _ (hz_all i)
    have hev_iff : Even ((g.perm i).val + 1) ↔ Even (i.val + 1) := by
      simpa only [decide_eq_decide] using hdec
    simp only [D, shuffleDeck_apply, hA (g.perm i)]
    by_cases he : Even (i.val + 1)
    · have he_src : Even ((g.perm i).val + 1) := hev_iff.mpr he
      simp [he, he_src]
    · have hne_src : ¬ Even ((g.perm i).val + 1) := fun h ↦ he (hev_iff.mp h)
      simp [he, hne_src]
  have hD0 : (D 0).1 = c₀ := by
    have := hD_eq 0
    simpa using this
  refine ⟨fun i ↦ ?_, fun hblack i ↦ ?_⟩
  · rw [hD_eq i, hD0]
  · refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
    · have hne : ¬ Even (i.val + 1) := Nat.not_even_iff_odd.mpr ho
      rw [hD_eq i, ← hD0, hblack]
      simp [hne]
    · rw [hD_eq i, ← hD0, hblack]
      simp [he]

private lemma xor_eq_true_iff_not (a b : Bool) (h : xor a b = true) : b = !a := by
  decide +revert

/-- `Example 6.5` (`main.tex:L357-L359`, 20-card $\langle \tau_m, \alpha \rangle$ case): starting
from the 20-card alternating `red, black, ...` deck `altRedBlackDeck 20`, after any shuffle
`g ∈ oddFlipCatoSubgroup 10`, if the first card is `.black` (non-vacuously realized by
`g = cutOne 20`), then all cards in odd positions are `.black` and all cards in even positions are
`.red`. -/
theorem example_6_5_twenty_cards :
    (shuffleDeck (altRedBlackDeck 20) (cutOne 20) 0).1 = .black ∧
      ∀ {g : SignedPerm 20}, g ∈ oddFlipCatoSubgroup 10 →
        (shuffleDeck (altRedBlackDeck 20) g 0).1 = .black →
        ∀ i : Fin 20,
          (Odd (i.val + 1) → (shuffleDeck (altRedBlackDeck 20) g i).1 = .black) ∧
          (Even (i.val + 1) → (shuffleDeck (altRedBlackDeck 20) g i).1 = .red) := by
  refine ⟨by decide, fun {g} hg h0 i ↦ ?_⟩
  rcases oddFlipCatoSubgroup_le_uniformPosParitySubgroup 10 hg with ⟨s, hs⟩
  have hs0 := hs 0
  unfold posParityShiftBit at hs0
  simp only [shuffleDeck_apply, altRedBlackDeck_def] at h0
  have he_src0 : Even ((g.perm 0).val + 1) := by
    by_cases he : Even ((g.perm 0).val + 1)
    · exact he
    · simp [he] at h0
  have hs_true : s = true := by
    simpa [he_src0] using hs0
  have hsi := hs i
  rw [hs_true] at hsi
  have hdec := xor_eq_true_iff_not _ _ hsi
  refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
  · have hne : ¬ Even (i.val + 1) := Nat.not_even_iff_odd.mpr ho
    have he_src : Even ((g.perm i).val + 1) := by
      simpa [hne] using hdec
    simp [shuffleDeck_apply, altRedBlackDeck_def, he_src]
  · have hne_src : ¬ Even ((g.perm i).val + 1) := by
      simpa [he] using hdec
    simp [shuffleDeck_apply, altRedBlackDeck_def, hne_src]

end Papers.arxiv_2308_02684
