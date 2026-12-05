module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Fernandez de soto Guerrero,
   "The odd Hummer principle", arXiv:2308.02684 (v2), https://arxiv.org/abs/2308.02684v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_02684.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases

/-!
# CATO Shuffles, Red-Black Separation, Hummer's Principle, and Baby Hummer Invariants

This module formalizes Sections 1–4 of Sergio Fernandez de soto Guerrero,
*The Odd Hummer Principle* (`arXiv:2308.02684v2`):

- **Section 2**: `Theorem 2.3` (Red-black separation
  principle), deck-wide CATO parity uniformity, `Theorem 2.2`
  and the Introduction unnumbered Hummer's principle (`main.tex:L72-L79`), derived from Red-black
  separation as noted in `Remark 2.4` (`main.tex:L141-L144`).
- **Section 3**: Explicit cyclic-cut formula (`main.tex:L158-L161`), `Proposition 3.1` showing
  every even packet flip $\delta_k$ lies in
  $\langle \alpha, \beta \rangle$ under left-to-right composition (`main.tex:L177`) so
  `catoSubgroup n = Subgroup.closure {cutOne (2 * n), flipTopTwo (2 * n)}`, and `Remark 3.2`
  (`main.tex:L180-L186`) proving non-commutativity of $\alpha$ and $\beta$ for $n \ge 2$ together
  with both the even-$k$ and odd-$k$ prefix-reversal formulas for the inductive word in $\alpha$ and
  $\beta$.
- **Section 4**: Concrete 6-card malorientation examples (`main.tex:L203`), `Proposition 4.2`
  (`main.tex:L209-L211`) proving invariance of single-maloriented 4-card arrays under
  $H = \langle \alpha, \beta \rangle$, and `Proposition 4.3` (`main.tex:L213-L215`) proving that
  in the Baby Hummer orbit of $(\overline{1}, 2, 3, 4)$, card `3` is always two positions away
  from the unique maloriented card.
-/

@[expose] public section

namespace Papers.arxiv_2308_02684

/-! ## Cyclic cuts and parity subgroups -/

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    by_cases hp : p x
    · simp [hp]
    · simp [hp]
  · rw [Finset.disjoint_filter]
    intro x _ hp hnp
    exact hnp hp

lemma val_finRotate_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  rcases m with _ | k
  · omega
  · have hrot : finRotate (k + 1) i = i + 1 := by simp
    rw [hrot]
    rcases k with _ | r
    · simp
    · rw [Fin.val_add]
      have h1 : (1 : Fin (r + 2)).val = 1 := rfl
      rw [h1]

lemma val_finRotate_pow_apply {m : ℕ} (hm : 0 < m) (j : ℕ) (i : Fin m) :
    ((finRotate m ^ j) i).val = (i.val + j) % m := by
  induction j generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih (finRotate m i), val_finRotate_apply hm i]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j]

lemma val_finRotate_inv_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((finRotate m)⁻¹ i).val = if i.val = 0 then m - 1 else i.val - 1 := by
  have hrot := val_finRotate_apply hm ((finRotate m)⁻¹ i)
  have happ : finRotate m ((finRotate m)⁻¹ i) = i := (finRotate m).apply_symm_apply i
  rw [happ] at hrot
  have hlt : ((finRotate m)⁻¹ i).val < m := ((finRotate m)⁻¹ i).isLt
  by_cases hlast : ((finRotate m)⁻¹ i).val + 1 = m
  · have hi0 : i.val = 0 := by
      rw [hrot, hlast, Nat.mod_self]
    simp only [hi0, ↓reduceIte]
    omega
  · have hi_eq : i.val = ((finRotate m)⁻¹ i).val + 1 := by
      rw [hrot, Nat.mod_eq_of_lt (by omega)]
    have hi0 : i.val ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    omega

/-- Explicit index formula for cutting an `m`-card deck after the `j`-th card
(`main.tex:L158-L161`): `(1, ..., j, ..., m) ↦ (j + 1, ..., m, 1, ..., j)`. -/
theorem cutAt_perm_val {m j : ℕ} (hjm : j ≤ m) (i : Fin m) :
    ((cutAt m j).perm i).val = if i.val < m - j then i.val + j else i.val + j - m := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  rw [cutAt_perm, val_finRotate_pow_apply hm j i]
  by_cases hi : i.val < m - j
  · simp only [hi, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [hi, ↓reduceIte]
    have hlt : i.val + j - m < m := by omega
    have heq : i.val + j = (i.val + j - m) + m := by omega
    calc
      (i.val + j) % m = ((i.val + j - m) + m) % m := by rw [← heq]
      _ = (i.val + j - m) % m := Nat.add_mod_right _ _
      _ = i.val + j - m := Nat.mod_eq_of_lt hlt

/-- Position-orientation-origin parity bit `xor orient (xor (Even pos) (Even origPos))` at 0-based
index `i : Fin m` after applying `g : SignedPerm m` to the initial face-down deck. -/
def cardParityBit {m : ℕ} (g : SignedPerm m) (i : Fin m) : Bool :=
  xor (g.sign i) (xor (decide (Even (i.val + 1))) (decide (Even ((g.perm i).val + 1))))

lemma cardParityBit_def {m : ℕ} (g : SignedPerm m) (i : Fin m) :
    cardParityBit g i =
      xor (g.sign i) (xor (decide (Even (i.val + 1))) (decide (Even ((g.perm i).val + 1)))) := rfl

@[simp]
lemma cardParityBit_one (m : ℕ) (i : Fin m) : cardParityBit (1 : SignedPerm m) i = false := by
  by_cases h : Even (i.val + 1)
  · simp [cardParityBit, h]
  · simp [cardParityBit, h]

private lemma xor_middle_cancel (s₁ s₂ p₀ p₁ p₂ : Bool) :
    xor (xor s₁ s₂) (xor p₀ p₂) = xor (xor s₁ (xor p₁ p₂)) (xor s₂ (xor p₀ p₁)) := by
  decide +revert

private lemma xor_eq_false_eq (a b : Bool) (h : xor a b = false) : a = b := by
  decide +revert

lemma cardParityBit_mul {m : ℕ} (g₁ g₂ : SignedPerm m) (i : Fin m) :
    cardParityBit (g₁ * g₂) i =
      xor (cardParityBit g₁ (g₂.perm i)) (cardParityBit g₂ i) := by
  simp only [cardParityBit, SignedPerm.mul_perm, SignedPerm.mul_sign, Equiv.Perm.mul_apply]
  exact xor_middle_cancel _ _ _ _ _

/-- Subgroup of signed permutations on `m` cards for which `cardParityBit g i` takes a single
deck-wide value `b : Bool` across all positions `i : Fin m`. -/
def uniformParitySubgroup (m : ℕ) : Subgroup (SignedPerm m) where
  carrier := {g | ∃ b : Bool, ∀ i : Fin m, cardParityBit g i = b}
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rcases hg₁ with ⟨b₁, hb₁⟩
    rcases hg₂ with ⟨b₂, hb₂⟩
    refine ⟨xor b₁ b₂, fun i ↦ ?_⟩
    rw [cardParityBit_mul, hb₁, hb₂]
  one_mem' := ⟨false, cardParityBit_one m⟩
  inv_mem' {g} hg := by
    rcases hg with ⟨b, hb⟩
    refine ⟨b, fun i ↦ ?_⟩
    have h1 : cardParityBit (g * g⁻¹) i = false := by
      rw [mul_inv_cancel]
      exact cardParityBit_one m i
    rw [cardParityBit_mul, hb] at h1
    exact (xor_eq_false_eq b (cardParityBit g⁻¹ i) h1).symm

/-- Subgroup of signed permutations on `m` cards for which `cardParityBit g i = false` at every
position `i : Fin m` (the exact per-card Hummer/DATO parity invariant). -/
def zeroParitySubgroup (m : ℕ) : Subgroup (SignedPerm m) where
  carrier := {g | ∀ i : Fin m, cardParityBit g i = false}
  mul_mem' {g₁ g₂} hg₁ hg₂ i := by
    rw [cardParityBit_mul, hg₁, hg₂]
    rfl
  one_mem' := cardParityBit_one m
  inv_mem' {g} hg i := by
    have h1 : cardParityBit (g * g⁻¹) i = false := by
      rw [mul_inv_cancel]
      exact cardParityBit_one m i
    rw [cardParityBit_mul, hg] at h1
    simpa using h1

lemma zeroParitySubgroup_le_uniformParitySubgroup (m : ℕ) :
    zeroParitySubgroup m ≤ uniformParitySubgroup m :=
  fun _ hg ↦ ⟨false, hg⟩

lemma flipTop_mem_zeroParitySubgroup {m k : ℕ} (hk : Even k) (hkm : k ≤ m) :
    flipTop m k ∈ zeroParitySubgroup m := by
  intro i
  unfold cardParityBit
  rw [flipTop_perm_val hkm, flipTop_sign hkm]
  by_cases hi : i.val < k
  · simp only [hi, ↓reduceIte, decide_true]
    rcases hk with ⟨r, rfl⟩
    by_cases he : Even (i.val + 1)
    · have hne : ¬ Even (r + r - 1 - i.val + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      simp [he, hne]
    · have he' : Even (r + r - 1 - i.val + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      simp [he, he']
  · simp [hi]

lemma cutOne_cardParityBit_even {m : ℕ} (hm : Even m) (i : Fin m) :
    cardParityBit (cutOne m) i = true := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt i.isLt
  unfold cardParityBit
  rw [cutOne_sign, cutOne_perm, val_finRotate_apply hm_pos i, Bool.false_xor]
  rcases hm with ⟨n, rfl⟩
  by_cases hlast : i.val + 1 = n + n
  · rw [hlast, Nat.mod_self]
    have he : Even (n + n) := ⟨n, rfl⟩
    simp [he]
  · have hlt : i.val + 1 < n + n := by
      have := i.isLt
      omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases he : Even (i.val + 1)
    · have hne : ¬ Even (i.val + 1 + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      simp [he, hne]
    · have he' : Even (i.val + 1 + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      simp [he, he']

lemma cutOne_mem_uniformParitySubgroup_of_even {m : ℕ} (hm : Even m) :
    cutOne m ∈ uniformParitySubgroup m :=
  ⟨true, cutOne_cardParityBit_even hm⟩

lemma catoEvenGenSubgroup_le_uniformParitySubgroup {m : ℕ} (hm : Even m) :
    catoEvenGenSubgroup m ≤ uniformParitySubgroup m := by
  rw [catoEvenGenSubgroup_def, Subgroup.closure_le]
  rintro g (⟨j, rfl⟩ | ⟨k, hk, hkm, rfl⟩)
  · exact Subgroup.pow_mem _ (cutOne_mem_uniformParitySubgroup_of_even hm) j
  · exact zeroParitySubgroup_le_uniformParitySubgroup m (flipTop_mem_zeroParitySubgroup hk hkm)

lemma catoSubgroup_le_uniformParitySubgroup (n : ℕ) :
    catoSubgroup n ≤ uniformParitySubgroup (2 * n) :=
  catoEvenGenSubgroup_le_uniformParitySubgroup ⟨n, by ring⟩

/-! ## Section 2: Red-Black Separation Principle and Hummer's Principle -/

/-- `Theorem 2.3` (`Red-black separation principle`,
`main.tex:L127-L137`): given a finite deck `d : α → CardColor` with `n` red cards and `n` black
cards, shuffled by any permutation `σ : Equiv.Perm α` and separated into two disjoint piles `A` and
`B` covering the deck with the same number of cards (`A.card = B.card`), the number of red cards in
pile `A` equals the number of black cards in pile `B`. -/
theorem red_black_separation {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (d : α → CardColor)
    (hred : (Finset.univ.filter (fun i : α ↦ d i = .red)).card = n)
    (hblack : (Finset.univ.filter (fun i : α ↦ d i = .black)).card = n)
    (σ : Equiv.Perm α) (A B : Finset α)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (heq_card : A.card = B.card) :
    (A.filter (fun i ↦ d (σ i) = .red)).card = (B.filter (fun i ↦ d (σ i) = .black)).card := by
  have htot : Fintype.card α = n + n := by
    have hp := card_filter_add_not (Finset.univ : Finset α) (fun i : α ↦ d i = .red)
    have hneg : Finset.univ.filter (fun i : α ↦ ¬ d i = .red) =
        Finset.univ.filter (fun i : α ↦ d i = .black) := by
      ext i
      simp
    rw [hneg, hred, hblack, Finset.card_univ] at hp
    exact hp.symm
  have hB : B.card = n := by
    have hu : (A ∪ B).card = Fintype.card α := by
      rw [hcov, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj, heq_card, htot] at hu
    omega
  have hshuf_red : (Finset.univ.filter (fun i : α ↦ d (σ i) = .red)).card = n := by
    rw [← hred]
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simpa using hj
  have hunion :
      (A.filter (fun i ↦ d (σ i) = .red)).card + (B.filter (fun i ↦ d (σ i) = .red)).card = n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ← Finset.filter_union, hcov, hshuf_red]
  have hB_part :
      (B.filter (fun i ↦ d (σ i) = .red)).card +
        (B.filter (fun i ↦ d (σ i) = .black)).card = n := by
    have hnot : B.filter (fun i ↦ d (σ i) = .black) = B.filter (fun i ↦ ¬ d (σ i) = .red) := by
      ext i
      simp
    rw [hnot, card_filter_add_not, hB]
  omega

private lemma card_even_pos_two_mul (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * n) ↦ Even (i.val + 1))).card = n := by
  have hbij :
      (Finset.univ.filter (fun i : Fin (2 * n) ↦ Even (i.val + 1))).card =
        (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun i _ ↦ ⟨i.val / 2, by omega⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have hval := congrArg Fin.val heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff] at hi₁ hi₂ hval
      ext
      omega
    · intro j _
      refine ⟨⟨2 * j.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j.val + 1, by omega⟩
      · ext
        simp only
        omega
  simpa using hbij

private lemma card_odd_pos_two_mul (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * n) ↦ Odd (i.val + 1))).card = n := by
  have hnot :
      Finset.univ.filter (fun i : Fin (2 * n) ↦ Odd (i.val + 1)) =
        Finset.univ.filter (fun i : Fin (2 * n) ↦ ¬ Even (i.val + 1)) := by
    ext i
    simp [Nat.not_even_iff_odd]
  have htot := card_filter_add_not
    (Finset.univ : Finset (Fin (2 * n))) (fun i : Fin (2 * n) ↦ Even (i.val + 1))
  rw [card_even_pos_two_mul n, Finset.card_univ, Fintype.card_fin] at htot
  rw [hnot]
  omega

private lemma xor_true_eq_iff (b s p : Bool) :
    (xor s (xor true p) = b) ↔ (s = !xor b p) := by
  decide +revert

private lemma xor_false_eq_iff (b s p : Bool) :
    (xor s (xor false p) = b) ↔ (s = xor b p) := by
  decide +revert

/-- `Theorem 2.2` (`Hummer principle`, `main.tex:L116-L123`,
and `Remark 2.4`, `main.tex:L141-L144`): starting from a deck of `2 * n` face-down cards, after any
CATO shuffle `g ∈ catoSubgroup n`, the number of face-up cards in even-numbered positions equals
the number of face-up cards in odd-numbered positions. Proved directly from
`red_black_separation` (`Theorem 2.3`) as indicated in `Remark 2.4`. -/
theorem hummer_principle (n : ℕ) {g : SignedPerm (2 * n)} (hg : g ∈ catoSubgroup n) :
    (Finset.univ.filter (fun i : Fin (2 * n) ↦ Even (i.val + 1) ∧ g.sign i = true)).card =
      (Finset.univ.filter (fun i : Fin (2 * n) ↦ Odd (i.val + 1) ∧ g.sign i = true)).card := by
  rcases catoSubgroup_le_uniformParitySubgroup n hg with ⟨b, hb⟩
  let d : Fin (2 * n) → CardColor := fun k ↦
    if xor b (decide (Even (k.val + 1))) then .black else .red
  have hred : (Finset.univ.filter (fun k : Fin (2 * n) ↦ d k = .red)).card = n := by
    cases b
    · have heq : Finset.univ.filter (fun k : Fin (2 * n) ↦ d k = .red) =
          Finset.univ.filter (fun k : Fin (2 * n) ↦ Odd (k.val + 1)) := by
        ext k
        simp [d, Nat.not_even_iff_odd]
      rw [heq, card_odd_pos_two_mul]
    · have heq : Finset.univ.filter (fun k : Fin (2 * n) ↦ d k = .red) =
          Finset.univ.filter (fun k : Fin (2 * n) ↦ Even (k.val + 1)) := by
        ext k
        simp [d]
      rw [heq, card_even_pos_two_mul]
  have hblack : (Finset.univ.filter (fun k : Fin (2 * n) ↦ d k = .black)).card = n := by
    cases b
    · have heq : Finset.univ.filter (fun k : Fin (2 * n) ↦ d k = .black) =
          Finset.univ.filter (fun k : Fin (2 * n) ↦ Even (k.val + 1)) := by
        ext k
        simp [d]
      rw [heq, card_even_pos_two_mul]
    · have heq : Finset.univ.filter (fun k : Fin (2 * n) ↦ d k = .black) =
          Finset.univ.filter (fun k : Fin (2 * n) ↦ Odd (k.val + 1)) := by
        ext k
        simp [d, Nat.not_even_iff_odd]
      rw [heq, card_odd_pos_two_mul]
  let A := Finset.univ.filter (fun i : Fin (2 * n) ↦ Even (i.val + 1))
  let B := Finset.univ.filter (fun i : Fin (2 * n) ↦ Odd (i.val + 1))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro i _ he ho
    exact (Nat.not_even_iff_odd.mpr ho) he
  have hcov : A ∪ B = Finset.univ := by
    ext i
    simp [A, B, ← Nat.not_even_iff_odd, em]
  have heq_card : A.card = B.card := by
    rw [card_even_pos_two_mul n, card_odd_pos_two_mul n]
  have hsep := red_black_separation n d hred hblack g.perm A B hdisj hcov heq_card
  have hA_eq :
      A.filter (fun i ↦ d (g.perm i) = .red) =
        Finset.univ.filter
          (fun i : Fin (2 * n) ↦ Even (i.val + 1) ∧ g.sign i = true) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine and_congr_right fun he ↦ ?_
    have hbi := hb i
    simp only [cardParityBit, he, decide_true] at hbi
    have hs := (xor_true_eq_iff b (g.sign i) (decide (Even ((g.perm i).val + 1)))).mp hbi
    simp only [d, hs]
    cases hx : xor b (decide (Even ((g.perm i).val + 1))) <;> simp
  have hB_eq :
      B.filter (fun i ↦ d (g.perm i) = .black) =
        Finset.univ.filter
          (fun i : Fin (2 * n) ↦ Odd (i.val + 1) ∧ g.sign i = true) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine and_congr_right fun ho ↦ ?_
    have hne : ¬ Even (i.val + 1) := Nat.not_even_iff_odd.mpr ho
    have hbi := hb i
    simp only [cardParityBit, hne, decide_false] at hbi
    have hs := (xor_false_eq_iff b (g.sign i) (decide (Even ((g.perm i).val + 1)))).mp hbi
    simp only [d, hs]
    cases hx : xor b (decide (Even ((g.perm i).val + 1))) <;> simp
  rw [← hA_eq, ← hB_eq]
  exact hsep

/-- Introduction unnumbered Theorem (`Hummer's principle`, `main.tex:L72-L79`): on the shuffled
deck array `shuffleDeck (initDeck (2 * n)) g`, the quantity of face-up cards in even-numbered
positions equals the quantity of face-up cards in odd-numbered positions. -/
theorem intro_hummers_principle (n : ℕ) {g : SignedPerm (2 * n)} (hg : g ∈ catoSubgroup n) :
    (Finset.univ.filter (fun i : Fin (2 * n) ↦
        Even (i.val + 1) ∧ (shuffleDeck (initDeck (2 * n)) g i).2 = true)).card =
      (Finset.univ.filter (fun i : Fin (2 * n) ↦
        Odd (i.val + 1) ∧ (shuffleDeck (initDeck (2 * n)) g i).2 = true)).card := by
  simpa [shuffleDeck_initDeck] using hummer_principle n hg

/-! ## Section 3: CATO Shuffles as Group Actions -/

/-- Inductive factor $\beta (\alpha \beta)^i \alpha^{-i}$ appearing in the proof of
`Proposition 3.1` and `Remark 3.2` (`main.tex:L177, L183-L185`). -/
def catoWordFactor (n i : ℕ) : SignedPerm (2 * n) :=
  flipTopTwo (2 * n) * (cutOne (2 * n) * flipTopTwo (2 * n)) ^ i * (cutOne (2 * n)) ^ (-(i : ℤ))

/-- Inductive word in $\alpha$ and $\beta$ (`main.tex:L177, L183-L185`): descending product
$\prod_{i = k - 2}^{0} \beta (\alpha \beta)^i \alpha^{-i}$ for $k \ge 2$ (`1` for $k \le 1$). -/
def catoPrefixWord (n : ℕ) : ℕ → SignedPerm (2 * n)
  | 0 => 1
  | 1 => 1
  | m + 2 => catoWordFactor n m * catoPrefixWord n (m + 1)

lemma catoWordFactor_succ (n m : ℕ) :
    catoWordFactor n (m + 1) =
      (flipTopTwo (2 * n) * cutOne (2 * n)) * catoWordFactor n m * (cutOne (2 * n))⁻¹ := by
  simp only [catoWordFactor]
  have hz : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) + (-1 : ℤ) := by omega
  rw [pow_succ', hz, zpow_add, zpow_neg_one]
  simp [mul_assoc]

lemma catoWordFactor_mem_closure (n m : ℕ) :
    catoWordFactor n m ∈ Subgroup.closure ({cutOne (2 * n), flipTopTwo (2 * n)} : Set _) := by
  have ha : cutOne (2 * n) ∈ Subgroup.closure ({cutOne (2 * n), flipTopTwo (2 * n)} : Set _) :=
    Subgroup.subset_closure (by simp)
  have hb : flipTopTwo (2 * n) ∈ Subgroup.closure ({cutOne (2 * n), flipTopTwo (2 * n)} : Set _) :=
    Subgroup.subset_closure (by simp)
  refine Subgroup.mul_mem _
    (Subgroup.mul_mem _ hb (Subgroup.pow_mem _ (Subgroup.mul_mem _ ha hb) m)) ?_
  exact Subgroup.zpow_mem _ ha (-(m : ℤ))

lemma catoPrefixWord_mem_closure (n k : ℕ) :
    catoPrefixWord n k ∈ Subgroup.closure ({cutOne (2 * n), flipTopTwo (2 * n)} : Set _) := by
  induction k with
  | zero => exact Subgroup.one_mem _
  | succ k ih =>
    rcases k with _ | m
    · exact Subgroup.one_mem _
    · exact Subgroup.mul_mem _ (catoWordFactor_mem_closure n m) ih

private lemma catoWordFactor_perm_val {n m : ℕ} (hm : m + 2 ≤ 2 * n) (i : Fin (2 * n)) :
    ((catoWordFactor n m).perm i).val =
      if i.val ≤ m then i.val + 1
      else if i.val = m + 1 then 0
      else i.val := by
  induction m generalizing i with
  | zero =>
    have hc0 : catoWordFactor n 0 = flipTop (2 * n) 2 := by
      simp [catoWordFactor, flipTopTwo_def]
    rw [hc0, flipTop_perm_val hm]
    split_ifs <;> omega
  | succ m ih =>
    have hm' : m + 2 ≤ 2 * n := by omega
    have h2n_pos : 0 < 2 * n := by omega
    have h2 : 2 ≤ 2 * n := by omega
    rw [catoWordFactor_succ, SignedPerm.mul_perm, SignedPerm.mul_perm, SignedPerm.mul_perm,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      SignedPerm.inv_perm, cutOne_perm, flipTopTwo_def]
    set j : Fin (2 * n) := (finRotate (2 * n))⁻¹ i
    have hj_val : j.val = if i.val = 0 then 2 * n - 1 else i.val - 1 :=
      val_finRotate_inv_apply h2n_pos i
    have hrot_j : finRotate (2 * n) j = i := (finRotate (2 * n)).apply_symm_apply i
    have hfm : ((catoWordFactor n m).perm j).val =
        if j.val ≤ m then j.val + 1 else if j.val = m + 1 then 0 else j.val := ih hm' j
    by_cases hi0 : i.val = 0
    · have hj_eq : j.val = 2 * n - 1 := by simp [hj_val, hi0]
      have hj_gt : ¬ j.val ≤ m ∧ j.val ≠ m + 1 := by omega
      have hperm_j : (catoWordFactor n m).perm j = j := by
        ext
        rw [hfm]
        simp [hj_gt.1, hj_gt.2]
      rw [hperm_j, hrot_j, flipTop_perm_val h2]
      simp [hi0]
    · have hj_eq : j.val = i.val - 1 := by simp [hj_val, hi0]
      by_cases hi_le : i.val ≤ m + 1
      · have hj_le : j.val ≤ m := by omega
        have hperm_val : ((catoWordFactor n m).perm j).val = i.val := by
          rw [hfm]
          simp only [hj_le, ↓reduceIte]
          omega
        have hrot_val : (finRotate (2 * n) ((catoWordFactor n m).perm j)).val = i.val + 1 := by
          rw [val_finRotate_apply h2n_pos, hperm_val]
          exact Nat.mod_eq_of_lt (by omega)
        rw [flipTop_perm_val h2, hrot_val]
        have hge2 : ¬ i.val + 1 < 2 := by omega
        simp [hi_le, hge2]
      · by_cases hi_eq : i.val = m + 1 + 1
        · have hj_eq1 : j.val = m + 1 := by omega
          have hperm_0 : ((catoWordFactor n m).perm j).val = 0 := by
            rw [hfm]
            simp [hj_eq1]
          have hrot_1 : (finRotate (2 * n) ((catoWordFactor n m).perm j)).val = 1 := by
            rw [val_finRotate_apply h2n_pos, hperm_0]
            exact Nat.mod_eq_of_lt (by omega)
          rw [flipTop_perm_val h2, hrot_1]
          simp [hi_eq]
        · have hj_gt : ¬ j.val ≤ m ∧ j.val ≠ m + 1 := by omega
          have hperm_j : (catoWordFactor n m).perm j = j := by
            ext
            rw [hfm]
            simp [hj_gt.1, hj_gt.2]
          rw [hperm_j, hrot_j, flipTop_perm_val h2]
          have hge2 : ¬ i.val < 2 := by omega
          simp [hi_le, hi_eq, hge2]

private lemma catoWordFactor_sign {n m : ℕ} (hm : m + 2 ≤ 2 * n) (i : Fin (2 * n)) :
    (catoWordFactor n m).sign i =
      if i.val ≤ m then true
      else if i.val = m + 1 then decide (Even m)
      else false := by
  induction m generalizing i with
  | zero =>
    have hc0 : catoWordFactor n 0 = flipTop (2 * n) 2 := by
      simp [catoWordFactor, flipTopTwo_def]
    rw [hc0, flipTop_sign hm]
    split_ifs <;> simp_all
    omega
  | succ m ih =>
    have hm' : m + 2 ≤ 2 * n := by omega
    have h2n_pos : 0 < 2 * n := by omega
    have h2 : 2 ≤ 2 * n := by omega
    simp only [catoWordFactor_succ, SignedPerm.mul_sign, SignedPerm.inv_perm, SignedPerm.inv_sign,
      cutOne_perm, cutOne_sign, Bool.xor_false, flipTopTwo_def]
    set j : Fin (2 * n) := (finRotate (2 * n))⁻¹ i
    have hj_val : j.val = if i.val = 0 then 2 * n - 1 else i.val - 1 :=
      val_finRotate_inv_apply h2n_pos i
    have hrot_j : finRotate (2 * n) j = i := (finRotate (2 * n)).apply_symm_apply i
    have hpm := catoWordFactor_perm_val hm' j
    have hsm := ih hm' j
    by_cases hi0 : i.val = 0
    · have hj_eq : j.val = 2 * n - 1 := by simp [hj_val, hi0]
      have hj_gt : ¬ j.val ≤ m ∧ j.val ≠ m + 1 := by omega
      have hperm_j : (catoWordFactor n m).perm j = j := by
        ext
        rw [hpm]
        simp [hj_gt.1, hj_gt.2]
      have hsign_j : (catoWordFactor n m).sign j = false := by
        rw [hsm]
        simp [hj_gt.1, hj_gt.2]
      rw [hperm_j, hrot_j, hsign_j, flipTop_sign h2, Bool.xor_false]
      simp [hi0]
    · have hj_eq : j.val = i.val - 1 := by simp [hj_val, hi0]
      by_cases hi_le : i.val ≤ m + 1
      · have hj_le : j.val ≤ m := by omega
        have hperm_val : ((catoWordFactor n m).perm j).val = i.val := by
          rw [hpm]
          simp only [hj_le, ↓reduceIte]
          omega
        have hrot_val : (finRotate (2 * n) ((catoWordFactor n m).perm j)).val = i.val + 1 := by
          rw [val_finRotate_apply h2n_pos, hperm_val]
          exact Nat.mod_eq_of_lt (by omega)
        have hsign_j : (catoWordFactor n m).sign j = true := by
          rw [hsm]
          simp [hj_le]
        rw [flipTop_sign h2, hrot_val, hsign_j]
        have hge2 : ¬ i.val + 1 < 2 := by omega
        simp [hi_le, hge2]
      · by_cases hi_eq : i.val = m + 1 + 1
        · have hj_eq1 : j.val = m + 1 := by omega
          have hperm_0 : ((catoWordFactor n m).perm j).val = 0 := by
            rw [hpm]
            simp [hj_eq1]
          have hrot_1 : (finRotate (2 * n) ((catoWordFactor n m).perm j)).val = 1 := by
            rw [val_finRotate_apply h2n_pos, hperm_0]
            exact Nat.mod_eq_of_lt (by omega)
          have hsign_j : (catoWordFactor n m).sign j = decide (Even m) := by
            rw [hsm]
            simp [hj_eq1]
          rw [flipTop_sign h2, hrot_1, hsign_j]
          have hev_iff : (!decide (Even m)) = decide (Even (m + 1)) := by
            by_cases he : Even m
            · have hne : ¬ Even (m + 1) := by
                rw [Nat.even_iff] at he ⊢
                omega
              simp [he, hne]
            · have he1 : Even (m + 1) := by
                rw [Nat.even_iff] at he ⊢
                omega
              simp [he, he1]
          have hnle : ¬ m + 1 + 1 ≤ m + 1 := by omega
          simp only [show decide ((1 : ℕ) < 2) = true from rfl, Bool.true_xor, ↓reduceIte,
            hi_eq, hnle, hev_iff]
        · have hj_gt : ¬ j.val ≤ m ∧ j.val ≠ m + 1 := by omega
          have hperm_j : (catoWordFactor n m).perm j = j := by
            ext
            rw [hpm]
            simp [hj_gt.1, hj_gt.2]
          have hsign_j : (catoWordFactor n m).sign j = false := by
            rw [hsm]
            simp [hj_gt.1, hj_gt.2]
          rw [hperm_j, hrot_j, hsign_j, flipTop_sign h2]
          have hge2 : ¬ i.val < 2 := by omega
          simp [hi_le, hi_eq, hge2]

/-- `Remark 3.2` (`main.tex:L180-L186`): for every `k ≤ 2 * n`, the inductive word
`catoPrefixWord n k` equals `flipTop (2 * n) k` when `k` is even (`(\overline{k}, ...,
\overline{1}, k + 1, ..., 2n)`) and `topReverseUnsig (2 * n) k` when `k` is odd
(`(k, ..., 2, 1, k + 1, ..., 2n)`). -/
theorem catoPrefixWord_eq (n k : ℕ) (hk : k ≤ 2 * n) :
    catoPrefixWord n k =
      if Even k then flipTop (2 * n) k else topReverseUnsig (2 * n) k := by
  induction k with
  | zero =>
    simp [catoPrefixWord]
  | succ k ih =>
    rcases k with _ | m
    · have hnot : ¬ Even 1 := by decide
      simp only [catoPrefixWord, hnot, ↓reduceIte]
      refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
      · simp only [SignedPerm.one_perm, Equiv.Perm.one_apply]
        by_cases h1 : 1 ≤ 2 * n
        · have hv := topReverseUnsig_perm_val h1 i
          by_cases hi0 : i.val < 1
          · rw [hv]
            simp only [hi0, ↓reduceIte]
            omega
          · simp [hv, hi0]
        · simp [topReverseUnsig_def, h1]
      · simp
    · have hm1 : m + 1 ≤ 2 * n := by omega
      have hprev := ih hm1
      rw [catoPrefixWord, hprev]
      by_cases hev : Even (m + 2)
      · have hnot_m1 : ¬ Even (m + 1) := by
          rw [Nat.even_iff] at hev ⊢
          omega
        have hev_m : Even m := by
          rw [Nat.even_iff] at hev ⊢
          omega
        simp only [hev, ↓reduceIte, hnot_m1]
        refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
        · simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply]
          rw [catoWordFactor_perm_val hk, flipTop_perm_val hk, topReverseUnsig_perm_val hm1]
          by_cases hi_lt : i.val < m + 1
          · simp only [hi_lt, ↓reduceIte]
            split_ifs <;> omega
          · simp only [hi_lt, ↓reduceIte]
            split_ifs <;> omega
        · simp only [SignedPerm.mul_sign, topReverseUnsig_sign, Bool.xor_false]
          rw [catoWordFactor_sign hk, flipTop_sign hk, topReverseUnsig_perm_val hm1]
          by_cases hi_lt : i.val < m + 1
          · have hi_lt2 : i.val < m + 2 := by omega
            simp [hi_lt, hi_lt2]
          · by_cases hi_eq : i.val = m + 1
            · have hnle : ¬ m + 1 ≤ m := by omega
              have hi_lt2 : m + 1 < m + 2 := by omega
              simp [hi_eq, hnle, hi_lt2, hev_m]
            · have hnle : ¬ i.val ≤ m := by omega
              have hi_nlt2 : ¬ i.val < m + 2 := by omega
              simp [hi_lt, hi_eq, hnle, hi_nlt2]
      · have hev_m1 : Even (m + 1) := by
          rw [Nat.even_iff] at hev ⊢
          omega
        have hnot_m : ¬ Even m := by
          rw [Nat.even_iff] at hev ⊢
          omega
        simp only [hev, ↓reduceIte, hev_m1]
        refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
        · simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply]
          rw [catoWordFactor_perm_val hk, topReverseUnsig_perm_val hk, flipTop_perm_val hm1]
          by_cases hi_lt : i.val < m + 1
          · simp only [hi_lt, ↓reduceIte]
            split_ifs <;> omega
          · simp only [hi_lt, ↓reduceIte]
            split_ifs <;> omega
        · simp only [SignedPerm.mul_sign, topReverseUnsig_sign]
          rw [catoWordFactor_sign hk, flipTop_sign hm1, flipTop_perm_val hm1]
          by_cases hi_lt : i.val < m + 1
          · simp [hi_lt]
          · by_cases hi_eq : i.val = m + 1
            · have hnle : ¬ m + 1 ≤ m := by omega
              simp [hi_eq, hnle, hnot_m]
            · have hnle : ¬ i.val ≤ m := by omega
              simp [hi_lt, hi_eq, hnle]

/-- `Proposition 3.1` (`main.tex:L172-L178`): for any even
number `k ≤ 2 * n`, the action `flipTop (2 * n) k` ($\delta_k$) of flipping the top `k` cards as a
single packet belongs to the subgroup generated by `cutOne (2 * n)` ($\alpha$) and
`flipTopTwo (2 * n)` ($\beta$). -/
theorem cato_flipTop_mem_closure_alpha_beta {n k : ℕ} (hk : Even k) (hkn : k ≤ 2 * n) :
    flipTop (2 * n) k ∈
      Subgroup.closure ({cutOne (2 * n), flipTopTwo (2 * n)} : Set (SignedPerm (2 * n))) := by
  have heq := catoPrefixWord_eq n k hkn
  simp only [hk, ↓reduceIte] at heq
  rw [← heq]
  exact catoPrefixWord_mem_closure n k

/-- Group-equality corollary of `Proposition 3.1`
(`main.tex:L188`): the full CATO shuffle group `catoSubgroup n` coincides with the two-generator
subgroup $\langle \alpha, \beta \rangle$. -/
theorem catoSubgroup_eq_closure_alpha_beta (n : ℕ) :
    catoSubgroup n =
      Subgroup.closure ({cutOne (2 * n), flipTopTwo (2 * n)} : Set (SignedPerm (2 * n))) := by
  apply le_antisymm
  · rw [catoSubgroup_def, Subgroup.closure_le]
    rintro g (⟨j, rfl⟩ | ⟨k, hk, hkn, rfl⟩)
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) j
    · exact cato_flipTop_mem_closure_alpha_beta hk hkn
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact cutOne_mem_catoSubgroup n
    · by_cases hn : 1 ≤ n
      · exact flipTop_mem_catoSubgroup ⟨1, rfl⟩ (by omega)
      · have hn0 : n = 0 := by omega
        subst hn0
        have h1 : flipTopTwo 0 = 1 :=
          SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
        rw [h1]
        exact Subgroup.one_mem _

/-- `Remark 3.2` (`main.tex:L180-L181`): for `n ≥ 2` (`2 * n ≥ 4`), the generators
$\alpha = \mathrm{cutOne}\ (2n)$ and $\beta = \mathrm{flipTopTwo}\ (2n)$ do not commute. -/
theorem cutOne_mul_flipTopTwo_ne_comm {n : ℕ} (hn : 2 ≤ n) :
    cutOne (2 * n) * flipTopTwo (2 * n) ≠ flipTopTwo (2 * n) * cutOne (2 * n) := by
  intro hcomm
  have h2 : 2 ≤ 2 * n := by omega
  have h2n_pos : 0 < 2 * n := by omega
  have hval := congrArg (fun g : SignedPerm (2 * n) ↦ (g.perm ⟨0, h2n_pos⟩).val) hcomm
  have hlhs_val : ((cutOne (2 * n) * flipTopTwo (2 * n)).perm ⟨0, h2n_pos⟩).val = 2 := by
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, cutOne_perm, flipTopTwo_def]
    have hβ : ((flipTop (2 * n) 2).perm ⟨0, h2n_pos⟩).val = 1 := by
      rw [flipTop_perm_val h2]
      simp
    rw [val_finRotate_apply h2n_pos, hβ]
    exact Nat.mod_eq_of_lt (show 1 + 1 < 2 * n by omega)
  have hrhs_val : ((flipTopTwo (2 * n) * cutOne (2 * n)).perm ⟨0, h2n_pos⟩).val = 0 := by
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, cutOne_perm, flipTopTwo_def]
    have hα : (finRotate (2 * n) ⟨0, h2n_pos⟩).val = 1 := by
      rw [val_finRotate_apply h2n_pos]
      change (0 + 1) % (2 * n) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [flipTop_perm_val h2, hα]
    simp
  rw [hlhs_val, hrhs_val] at hval
  omega

/-! ## Section 4: Maloriented Cards and Baby Hummer Invariants -/

/-- First 6-card malorientation example (`main.tex:L203`): in
$(\overline{5}, \overline{4}, \overline{1}, 3, 6, \overline{2})$, there are `2` maloriented cards,
namely cards `3` and `6` (at 0-based positions `3` and `4`). -/
def exampleMalorientedDeckOne : Fin 6 → Fin 6 × Bool :=
  ![(⟨4, by decide⟩, true), (⟨3, by decide⟩, true), (⟨0, by decide⟩, true),
    (⟨2, by decide⟩, false), (⟨5, by decide⟩, false), (⟨1, by decide⟩, true)]

/-- Verification of the first 6-card malorientation example (`Definition 4.1`, `main.tex:L203`). -/
theorem exampleMalorientedDeckOne_spec :
    HasMalorientedCardCount exampleMalorientedDeckOne 2 ∧
      (Finset.univ.filter (IsMalorientedCardAt exampleMalorientedDeckOne)).image
        (fun k ↦ (exampleMalorientedDeckOne k).1.val + 1) = ({3, 6} : Finset ℕ) := by
  refine ⟨⟨by decide, ⟨true, by decide⟩⟩, ?_⟩
  decide

/-- Second 6-card malorientation example (`main.tex:L203`): in
$(\overline{1}, 3, 4, 5, 6, \overline{2})$, there are `2` maloriented cards, namely cards `1` and
`2` (at 0-based positions `0` and `5`). -/
def exampleMalorientedDeckTwo : Fin 6 → Fin 6 × Bool :=
  ![(⟨0, by decide⟩, true), (⟨2, by decide⟩, false), (⟨3, by decide⟩, false),
    (⟨4, by decide⟩, false), (⟨5, by decide⟩, false), (⟨1, by decide⟩, true)]

/-- Verification of the second 6-card malorientation example (`Definition 4.1`, `main.tex:L203`). -/
theorem exampleMalorientedDeckTwo_spec :
    HasMalorientedCardCount exampleMalorientedDeckTwo 2 ∧
      (Finset.univ.filter (IsMalorientedCardAt exampleMalorientedDeckTwo)).image
        (fun k ↦ (exampleMalorientedDeckTwo k).1.val + 1) = ({1, 2} : Finset ℕ) := by
  refine ⟨⟨by decide, ⟨false, by decide⟩⟩, ?_⟩
  decide

private lemma cato_four_preserves {α : Type*} (P : (Fin 4 → α × Bool) → Prop)
    (hcut : ∀ B, P B → P (shuffleDeck B (cutOne 4)))
    (hflip : ∀ B, P B → P (shuffleDeck B (flipTopTwo 4)))
    {h : SignedPerm 4} (hh : h ∈ catoSubgroup 2)
    {A : Fin 4 → α × Bool} (hA : P A) :
    P (shuffleDeck A h) := by
  rw [catoSubgroup_eq_closure_alpha_beta 2] at hh
  have hmem :
      ∀ g ∈ Subgroup.closure ({cutOne 4, flipTopTwo 4} : Set (SignedPerm 4)),
        ∀ B : Fin 4 → α × Bool, P B → P (shuffleDeck B g) := by
    intro g hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro x hx B hB
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact hcut B hB
      · rcases Set.mem_singleton_iff.mp hx2 with rfl
        exact hflip B hB
    · intro B hB
      simpa using hB
    · intro x y _ _ ihx ihy B hB
      rw [shuffleDeck_mul B]
      exact ihy (shuffleDeck B x) (ihx B hB)
    · intro x _ ihx B hB
      rcases (⟨Fintype.card (SignedPerm 4), Fintype.card_pos, pow_card_eq_one⟩ :
          ∃ m : ℕ, 0 < m ∧ x ^ m = 1) with ⟨m, hm, hpow⟩
      have hinv : x⁻¹ = x ^ (m - 1) := by
        apply mul_left_cancel (a := x)
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hm, hpow]
      rw [hinv]
      have hpow_preserve : ∀ r : ℕ, P (shuffleDeck B (x ^ r)) := by
        intro r
        induction r with
        | zero => simpa using hB
        | succ r ihr =>
          rw [pow_succ, shuffleDeck_mul B]
          exact ihx _ ihr
      exact hpow_preserve (m - 1)
  exact hmem h hh A hA

private lemma hasMalorientedCardCount_one_iff_four {α : Type*} (A : Fin 4 → α × Bool) :
    HasMalorientedCardCount A 1 ↔
      (Finset.univ.filter (fun k : Fin 4 ↦ (A k).2 = true)).card = 1 ∨
        (Finset.univ.filter (fun k : Fin 4 ↦ (A k).2 = true)).card = 3 := by
  have hpart := card_filter_add_not
    (Finset.univ : Finset (Fin 4)) (fun k : Fin 4 ↦ (A k).2 = true)
  have hfalse : Finset.univ.filter (fun k : Fin 4 ↦ ¬ (A k).2 = true) =
      Finset.univ.filter (fun k : Fin 4 ↦ (A k).2 = false) := by
    ext k
    simp
  rw [hfalse, Finset.card_univ, Fintype.card_fin] at hpart
  constructor
  · rintro ⟨_, b, hb⟩
    cases b
    · left
      omega
    · right
      omega
  · intro hor
    refine ⟨by omega, ?_⟩
    rcases hor with h1 | h3
    · exact ⟨false, by omega⟩
    · exact ⟨true, by omega⟩

private lemma flipTopTwo_four_preserves_one_maloriented (s₀ s₁ s₂ s₃ : Bool) :
    (Finset.univ.filter (fun k : Fin 4 ↦ (![s₀, s₁, s₂, s₃] k) = true)).card = 1 ∨
      (Finset.univ.filter (fun k : Fin 4 ↦ (![s₀, s₁, s₂, s₃] k) = true)).card = 3 →
    (Finset.univ.filter (fun k : Fin 4 ↦ (![!s₁, !s₀, s₂, s₃] k) = true)).card = 1 ∨
      (Finset.univ.filter (fun k : Fin 4 ↦ (![!s₁, !s₀, s₂, s₃] k) = true)).card = 3 := by
  decide +revert

/-- `Proposition 4.2` (`main.tex:L209-L211`): let `C` be the set of 4-card arrays with one
maloriented card. Under $H = \langle \alpha, \beta \rangle = \mathrm{catoSubgroup}\ 2$, every array
in `C` continues to have one maloriented card. -/
theorem proposition_4_2_one_maloriented_invariant {α : Type*} (A : Fin 4 → α × Bool)
    (hA : HasMalorientedCardCount A 1) {h : SignedPerm 4} (hh : h ∈ catoSubgroup 2) :
    HasMalorientedCardCount (shuffleDeck A h) 1 := by
  refine cato_four_preserves (fun B ↦ HasMalorientedCardCount B 1) ?_ ?_ hh hA
  · intro B hB
    rw [hasMalorientedCardCount_one_iff_four] at hB ⊢
    have hrot :
        (Finset.univ.filter (fun k : Fin 4 ↦ (shuffleDeck B (cutOne 4) k).2 = true)).card =
          (Finset.univ.filter (fun k : Fin 4 ↦ (B k).2 = true)).card := by
      refine Finset.card_bij (fun k _ ↦ finRotate 4 k) ?_ ?_ ?_
      · intro k hk
        simpa [shuffleDeck_apply] using hk
      · intro k₁ _ k₂ _ heq
        exact (finRotate 4).injective heq
      · intro j hj
        refine ⟨(finRotate 4).symm j, ?_, (finRotate 4).apply_symm_apply j⟩
        simpa [shuffleDeck_apply] using hj
    rwa [hrot]
  · intro B hB
    rw [hasMalorientedCardCount_one_iff_four] at hB ⊢
    have hset_in :
        Finset.univ.filter (fun k : Fin 4 ↦ (B k).2 = true) =
          Finset.univ.filter
            (fun k : Fin 4 ↦ (![(B 0).2, (B 1).2, (B 2).2, (B 3).2] k) = true) := by
      ext k
      fin_cases k <;> rfl
    have hset_out :
        Finset.univ.filter (fun k : Fin 4 ↦ (shuffleDeck B (flipTopTwo 4) k).2 = true) =
          Finset.univ.filter
            (fun k : Fin 4 ↦ (![!(B 1).2, !(B 0).2, (B 2).2, (B 3).2] k) = true) := by
      ext k
      fin_cases k <;> simp [shuffleDeck_apply, flipTopTwo_four_perm, flipTopTwo_four_sign]
    rw [hset_in] at hB
    rw [hset_out]
    exact flipTopTwo_four_preserves_one_maloriented (B 0).2 (B 1).2 (B 2).2 (B 3).2 hB

/-- Initial 4-card Baby Hummer array $(\overline{1}, 2, 3, 4)$ (`main.tex:L205, L214`). -/
def babyHummerInit : Fin 4 → Fin 4 × Bool :=
  ![(0, true), (1, false), (2, false), (3, false)]

private def babyHummerStateInv (A : Fin 4 → Fin 4 × Bool) : Prop :=
  ∃ k3 : Fin 4,
    (∀ i : Fin 4, (A i).1 = 2 ↔ i = k3) ∧
      ∀ i : Fin 4, (A i).2 = (if (k3.val + 2) % 4 = i.val then !(A k3).2 else (A k3).2)

private lemma babyHummerStateInv_init : babyHummerStateInv babyHummerInit := by
  refine ⟨2, ?_, ?_⟩
  · decide
  · decide

private lemma cutOne_sign_pattern_four (k3 i : Fin 4) (s : Bool) :
    (if (k3.val + 2) % 4 = (finRotate 4 i).val then !s else s) =
      (if (((finRotate 4).symm k3).val + 2) % 4 = i.val then !s else s) := by
  decide +revert

private lemma babyHummerStateInv_cutOne {A : Fin 4 → Fin 4 × Bool} (hA : babyHummerStateInv A) :
    babyHummerStateInv (shuffleDeck A (cutOne 4)) := by
  rcases hA with ⟨k3, hk3, hsign⟩
  let k3' : Fin 4 := (finRotate 4).symm k3
  refine ⟨k3', ?_, ?_⟩
  · intro i
    simp only [shuffleDeck_apply, cutOne_perm, cutOne_sign, Bool.false_xor, hk3]
    constructor
    · intro h
      have := congrArg (finRotate 4).symm h
      simpa [k3'] using this
    · rintro rfl
      exact (finRotate 4).apply_symm_apply k3
  · intro i
    have hrot_k3 : finRotate 4 k3' = k3 := (finRotate 4).apply_symm_apply k3
    simp only [shuffleDeck_apply, cutOne_perm, cutOne_sign, Bool.false_xor, hrot_k3]
    rw [hsign (finRotate 4 i)]
    exact cutOne_sign_pattern_four k3 i (A k3).2

private lemma flipTopTwo_idx_iff_four (k3 i : Fin 4) :
    (![1, 0, 2, 3] i = k3) ↔ (i = ![1, 0, 2, 3] k3) := by
  decide +revert

private lemma flipTopTwo_sign_pattern_four (k3 i : Fin 4) (s : Bool) :
    let sw : Fin 4 → Fin 4 := ![1, 0, 2, 3]
    let fl : Fin 4 → Bool := ![true, true, false, false]
    let f : Fin 4 → Bool := fun j ↦ if (k3.val + 2) % 4 = j.val then !s else s
    let k3' : Fin 4 := sw k3
    let s' : Bool := xor (fl k3') (f (sw k3'))
    xor (fl i) (f (sw i)) = (if (k3'.val + 2) % 4 = i.val then !s' else s') := by
  decide +revert

private lemma babyHummerStateInv_flipTopTwo {A : Fin 4 → Fin 4 × Bool}
    (hA : babyHummerStateInv A) :
    babyHummerStateInv (shuffleDeck A (flipTopTwo 4)) := by
  rcases hA with ⟨k3, hk3, hsign⟩
  have hperm : ∀ i : Fin 4,
      (shuffleDeck A (flipTopTwo 4) i).1 = (A (![1, 0, 2, 3] i)).1 := by
    intro i
    fin_cases i <;> simp [shuffleDeck_apply, flipTopTwo_four_perm]
  have hsnd : ∀ i : Fin 4,
      (shuffleDeck A (flipTopTwo 4) i).2 =
        xor (![true, true, false, false] i) (A (![1, 0, 2, 3] i)).2 := by
    intro i
    fin_cases i <;> simp [shuffleDeck_apply, flipTopTwo_four_perm, flipTopTwo_four_sign]
  let k3' : Fin 4 := ![1, 0, 2, 3] k3
  refine ⟨k3', ?_, ?_⟩
  · intro i
    rw [hperm i, hk3]
    exact flipTopTwo_idx_iff_four k3 i
  · intro i
    rw [hsnd i, hsnd k3', hsign (![1, 0, 2, 3] i), hsign (![1, 0, 2, 3] k3')]
    exact flipTopTwo_sign_pattern_four k3 i (A k3).2

private lemma babyHummerStateInv_cato {h : SignedPerm 4} (hh : h ∈ catoSubgroup 2) :
    babyHummerStateInv (shuffleDeck babyHummerInit h) :=
  cato_four_preserves babyHummerStateInv
    (fun _ ↦ babyHummerStateInv_cutOne)
    (fun _ ↦ babyHummerStateInv_flipTopTwo)
    hh babyHummerStateInv_init

private lemma dist_two_of_sign_pattern (k3 k_mal : Fin 4) (s : Bool) :
    let signFn : Fin 4 → Bool := fun j ↦ if (k3.val + 2) % 4 = j.val then !s else s
    (Finset.univ.filter (fun j : Fin 4 ↦ signFn j = signFn k_mal)).card <
      (Finset.univ.filter (fun j : Fin 4 ↦ signFn j ≠ signFn k_mal)).card →
    Int.natAbs ((k3.val : ℤ) - (k_mal.val : ℤ)) = 2 ∧ (k3.val + 2) % 4 = k_mal.val := by
  decide +revert

/-- `Proposition 4.3` (`main.tex:L213-L215`): starting from the 4-card Baby Hummer array
$(\overline{1}, 2, 3, 4)$, under any shuffle `h ∈ catoSubgroup 2` ($H = \langle \alpha, \beta
\rangle$), there is a unique maloriented card and card `3` (`Fin` value `2`) is always two
positions away from the maloriented card (both linearly `|k_three - k_mal| = 2` and cyclically
`(k_three + 2) % 4 = k_mal`). -/
theorem proposition_4_3_baby_hummer_card_three_dist_two {h : SignedPerm 4}
    (hh : h ∈ catoSubgroup 2) :
    let A := shuffleDeck babyHummerInit h
    HasMalorientedCardCount A 1 ∧
      ∀ k_mal k_three : Fin 4,
        IsMalorientedCardAt A k_mal →
        (A k_three).1 = 2 →
        Int.natAbs ((k_three.val : ℤ) - (k_mal.val : ℤ)) = 2 ∧
          (k_three.val + 2) % 4 = k_mal.val := by
  intro A
  have hmal1 : HasMalorientedCardCount A 1 :=
    proposition_4_2_one_maloriented_invariant babyHummerInit
      ⟨by decide, ⟨false, by decide⟩⟩ hh
  refine ⟨hmal1, fun k_mal k_three hk_mal hk3 ↦ ?_⟩
  rcases babyHummerStateInv_cato hh with ⟨k3, hk3_iff, hsign⟩
  obtain rfl : k_three = k3 := (hk3_iff k_three).mp hk3
  rw [IsMalorientedCardAt_iff] at hk_mal
  set s := (A k_three).2
  have hs_eq : ∀ j : Fin 4, (A j).2 = (if (k_three.val + 2) % 4 = j.val then !s else s) := hsign
  have hset_eq :
      Finset.univ.filter (fun j : Fin 4 ↦ (A j).2 = (A k_mal).2) =
        Finset.univ.filter (fun j : Fin 4 ↦
          (if (k_three.val + 2) % 4 = j.val then !s else s) =
            (if (k_three.val + 2) % 4 = k_mal.val then !s else s)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs_eq j, hs_eq k_mal]
  have hset_ne :
      Finset.univ.filter (fun j : Fin 4 ↦ (A j).2 ≠ (A k_mal).2) =
        Finset.univ.filter (fun j : Fin 4 ↦
          (if (k_three.val + 2) % 4 = j.val then !s else s) ≠
            (if (k_three.val + 2) % 4 = k_mal.val then !s else s)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs_eq j, hs_eq k_mal]
  rw [hset_eq, hset_ne] at hk_mal
  exact dist_two_of_sign_pattern k_three k_mal s hk_mal

/-- Standalone producer witness for `HasMalorientedCardCount` on `babyHummerInit`
(`Proposition 4.2` & `Proposition 4.3`, `main.tex:L209-L215`). -/
theorem hasMalorientedCardCount_babyHummerInit :
    HasMalorientedCardCount babyHummerInit 1 :=
  ⟨by decide, ⟨false, by decide⟩⟩

end Papers.arxiv_2308_02684
