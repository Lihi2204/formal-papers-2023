module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Fernandez de soto Guerrero,
   "The odd Hummer principle", arXiv:2308.02684 (v2), https://arxiv.org/abs/2308.02684v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_02684.CatoAndHummer

/-!
# DATO Shuffles, the Odd Hummer Principle, and Odd-Deck Cut Analogues

This module formalizes Section 5 (and the Introduction Odd Hummer Principle) of Sergio Fernandez
de soto Guerrero, *The Odd Hummer Principle* (`arXiv:2308.02684v2`) using the canonical
`SignedPerm` carrier:

- Explicit forward (`dealComplete n j`) and inverse/card-destination (`(dealComplete n j)⁻¹`)
  position formulas for $\gamma_j$ (`Definition 5.1`, `main.tex:L241-L242`,
  and the proof of `Theorem 5.2`, `main.tex:L270-L274`, printed in `arXiv:2308.02684v2` as
  $i - j$ for $i \ge j$ and $n + 1 - i$ for $i < j$, with sharp 1-based boundary split $j < i$ vs.
  $i \le j$), together with 1-based parity preservation.
- Invariance of `cardParityBit g i = false` across all elements `g ∈ datoSubgroup n` when `Odd n`.
- `Theorem 5.2` (`Odd Hummer Principle`, `main.tex:L247-L254`)
  and the Introduction unnumbered Odd Hummer Principle (`main.tex:L88-L94`), together with the
  companion face-down position-parity law, general deck-array parity preservation, and
  non-vacuity of `Theorem 5.2` (`odd_hummer_principle_nonvacuous`).
- Verification of the Section 5 observation (`main.tex:L238`) explaining why CATO cuts $\alpha$
  fail to preserve the per-card parity condition on odd-sized decks.
- `Remark 5.3` (`main.tex:L283-L298`): coordinate formulas and parity-invariant properties of the
  cut-like maps $\lambda_l$ (`lambdaCut`) and $\omega_l$ (`omegaCut`) for odd `l` on odd `n`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02684

/-! ## Parity decision helpers and explicit action of $\gamma_j$ (`dealComplete`) -/

lemma xor_decide_even_eq_false {a b : ℕ} (h : a % 2 = b % 2) :
    xor (decide (Even a)) (decide (Even b)) = false := by
  have hiff : Even a ↔ Even b := by
    rw [Nat.even_iff, Nat.even_iff, h]
  by_cases ha : Even a
  · have hb : Even b := hiff.mp ha
    simp [ha, hb]
  · have hb : ¬ Even b := fun hb ↦ ha (hiff.mpr hb)
    simp [ha, hb]

lemma xor_decide_even_eq_true {a b : ℕ} (h : a % 2 ≠ b % 2) :
    xor (decide (Even a)) (decide (Even b)) = true := by
  have hiff : Even a ↔ ¬ Even b := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  by_cases hb : Even b
  · have ha : ¬ Even a := fun ha ↦ (hiff.mp ha) hb
    simp [ha, hb]
  · have ha : Even a := hiff.mpr hb
    simp [ha, hb]

/-- Explicit index formula for `dealComplete n j` ($\gamma_j$, `Definition 5.1`,
`main.tex:L241-L242`): $(1, 2, \ldots, j, \ldots, n) \mapsto (j + 1, \ldots, n, j, \ldots, 1)$. -/
theorem dealComplete_perm_val {n j : ℕ} (hjn : j ≤ n) (i : Fin n) :
    ((dealComplete n j).perm i).val =
      if i.val < n - j then i.val + j else n - 1 - i.val := by
  simp only [dealComplete_def, hjn, ↓reduceIte, SignedPerm.mul_perm, Equiv.Perm.mul_apply]
  have hcut := cutAt_perm_val hjn i
  have hrev := topReverseUnsig_perm_val hjn ((cutAt n j).perm i)
  rw [hrev, hcut]
  by_cases hi : i.val < n - j
  · have hnlt : ¬ i.val + j < j := by omega
    simp [hi, hnlt]
  · have hlt : i.val + j - n < j := by
      have := i.isLt
      omega
    simp only [hi, ↓reduceIte, hlt]
    have := i.isLt
    omega

/-- The inverse deal permutation `(dealComplete n j)⁻¹` preserves card orientation (all signs
remain `false`). -/
theorem dealComplete_inv_sign (n j : ℕ) (i : Fin n) :
    (dealComplete n j)⁻¹.sign i = false := by
  simp

/-- Explicit 0-based inverse (card-destination) index formula for `(dealComplete n j)⁻¹` when
`j ≤ n`: a card starting at 0-based position `i` lands at `i - j` if `j ≤ i` and at
`n - 1 - i` if `i < j`. -/
theorem dealComplete_inv_perm_val {n j : ℕ} (hjn : j ≤ n) (i : Fin n) :
    ((dealComplete n j)⁻¹.perm i).val =
      if j ≤ i.val then i.val - j else n - 1 - i.val := by
  have hi_lt := i.isLt
  rw [SignedPerm.inv_perm]
  by_cases hji : j ≤ i.val
  · simp only [hji, ↓reduceIte]
    let i' : Fin n := ⟨i.val - j, by omega⟩
    have hp : (dealComplete n j).perm i' = i := by
      ext
      rw [dealComplete_perm_val hjn i']
      have hlt : i'.val < n - j := by
        dsimp only [i']
        omega
      simp only [hlt, ↓reduceIte]
      dsimp only [i']
      omega
    have hinv : (dealComplete n j).perm⁻¹ i = i' := by
      rw [← hp]
      exact (dealComplete n j).perm.symm_apply_apply i'
    rw [hinv]
  · simp only [hji, ↓reduceIte]
    let i' : Fin n := ⟨n - 1 - i.val, by omega⟩
    have hp : (dealComplete n j).perm i' = i := by
      ext
      rw [dealComplete_perm_val hjn i']
      have hnlt : ¬ i'.val < n - j := by
        dsimp only [i']
        omega
      simp only [hnlt, ↓reduceIte]
      dsimp only [i']
      omega
    have hinv : (dealComplete n j).perm⁻¹ i = i' := by
      rw [← hp]
      exact (dealComplete n j).perm.symm_apply_apply i'
    rw [hinv]

/-- 1-based card-destination formula for `(dealComplete n j)⁻¹` corresponding to the proof of
`Theorem 5.2` (`main.tex:L270-L274`, printed in
`arXiv:2308.02684v2` as `i - j` for `i ≥ j` and `n + 1 - i` for `i < j`, with sharp boundary
split `j < i` vs. `i ≤ j`): `i ↦ i - j` for `j < i` and `i ↦ n + 1 - i` for `i ≤ j`. -/
theorem dealComplete_inv_one_based_val {n j : ℕ} (hjn : j ≤ n) (i : Fin n) :
    ((dealComplete n j)⁻¹.perm i).val + 1 =
      if j < i.val + 1 then (i.val + 1) - j else n + 1 - (i.val + 1) := by
  rw [dealComplete_inv_perm_val hjn i]
  have := i.isLt
  by_cases hji : j ≤ i.val
  · have hlt : j < i.val + 1 := by omega
    simp only [hji, hlt, ↓reduceIte]
    omega
  · have hnlt : ¬ j < i.val + 1 := by omega
    simp only [hji, hnlt, ↓reduceIte]
    omega

/-- Under an even deal `dealComplete n j` on an odd-sized deck (`Odd n`, `Even j`, `j ≤ n`),
every card preserves its 1-based position parity (`Theorem 5.2`, `main.tex:L270-L276`). -/
theorem dealComplete_inv_parity_preserved {n j : ℕ} (hn : Odd n) (hj : Even j) (hjn : j ≤ n)
    (i : Fin n) :
    Even (((dealComplete n j)⁻¹.perm i).val + 1) ↔ Even (i.val + 1) := by
  rw [dealComplete_inv_one_based_val hjn i]
  rcases hn with ⟨m, rfl⟩
  rcases hj with ⟨r, rfl⟩
  have := i.isLt
  rw [Nat.even_iff, Nat.even_iff]
  by_cases hlt : r + r < i.val + 1
  · simp only [hlt, ↓reduceIte]
    omega
  · simp only [hlt, ↓reduceIte]
    omega

lemma dealComplete_mem_zeroParitySubgroup {n j : ℕ} (hn : Odd n) (hj : Even j) (hjn : j ≤ n) :
    dealComplete n j ∈ zeroParitySubgroup n := by
  intro i
  rw [cardParityBit_def, dealComplete_sign, Bool.false_xor, dealComplete_perm_val hjn]
  rcases hn with ⟨m, rfl⟩
  rcases hj with ⟨r, rfl⟩
  by_cases hi : i.val < 2 * m + 1 - (r + r)
  · simp only [hi, ↓reduceIte]
    apply xor_decide_even_eq_false
    omega
  · simp only [hi, ↓reduceIte]
    apply xor_decide_even_eq_false
    have := i.isLt
    omega

/-- Every DATO shuffle on an odd-sized deck satisfies the exact per-card parity invariant
`cardParityBit g i = false` (`Definition 5.1` and `Theorem 5.2`). -/
theorem datoSubgroup_le_zeroParitySubgroup {n : ℕ} (hn : Odd n) :
    datoSubgroup n ≤ zeroParitySubgroup n := by
  rw [datoSubgroup_def, Subgroup.closure_le]
  rintro g (⟨j, hj, hjn, rfl⟩ | ⟨k, hk, hkn, rfl⟩)
  · exact dealComplete_mem_zeroParitySubgroup hn hj hjn
  · exact flipTop_mem_zeroParitySubgroup hk hkn

/-! ## Section 5: The Odd Hummer Principle -/

private lemma xor_true_eq_false_neg (p q : Bool) (h : xor true (xor p q) = false) :
    p = !q := by
  decide +revert

private lemma xor_false_eq_false_eq (p q : Bool) (h : xor false (xor p q) = false) :
    p = q := by
  decide +revert

/-- `Theorem 5.2` (`Odd Hummer Principle`, `main.tex:L247-L254`):
let `n` be odd, and consider a deck of `n` face-down cards. After any DATO shuffle
`g ∈ datoSubgroup n`, every face-up card at position `i` (`g.sign i = true`) is at an even
1-based position if and only if its original 1-based position was odd, and at an odd 1-based
position if and only if its original 1-based position was even. -/
theorem odd_hummer_principle {n : ℕ} (hn : Odd n) {g : SignedPerm n}
    (hg : g ∈ datoSubgroup n) (i : Fin n) (hup : g.sign i = true) :
    (Even (i.val + 1) ↔ Odd ((g.perm i).val + 1)) ∧
      (Odd (i.val + 1) ↔ Even ((g.perm i).val + 1)) := by
  have hbit : cardParityBit g i = false := datoSubgroup_le_zeroParitySubgroup hn hg i
  rw [cardParityBit_def, hup] at hbit
  have hneq := xor_true_eq_false_neg (decide (Even (i.val + 1)))
    (decide (Even ((g.perm i).val + 1))) hbit
  constructor
  · rw [← Nat.not_even_iff_odd]
    by_cases he : Even ((g.perm i).val + 1)
    · simp [he] at hneq
      simp [he, hneq]
    · simp [he] at hneq
      simp [he, hneq]
  · rw [← Nat.not_even_iff_odd]
    by_cases he : Even ((g.perm i).val + 1)
    · simp [he] at hneq
      simp [he, hneq]
    · simp [he] at hneq
      simp [he, hneq]

/-- Introduction unnumbered Theorem (`Odd Hummer Principle`, `main.tex:L88-L94`): stated directly
on the shuffled deck array `shuffleDeck (initDeck n) g` for odd `n` and `g ∈ datoSubgroup n`. -/
theorem intro_odd_hummer_principle {n : ℕ} (hn : Odd n) {g : SignedPerm n}
    (hg : g ∈ datoSubgroup n) (i : Fin n)
    (hup : (shuffleDeck (initDeck n) g i).2 = true) :
    (Even (i.val + 1) ↔ Odd ((shuffleDeck (initDeck n) g i).1.val + 1)) ∧
      (Odd (i.val + 1) ↔ Even ((shuffleDeck (initDeck n) g i).1.val + 1)) := by
  rw [shuffleDeck_initDeck] at hup ⊢
  exact odd_hummer_principle hn hg i hup

/-- Non-vacuity witness for `Theorem 5.2`: on a 3-card deck,
the DATO flip `flipTop 3 2` leaves card `2` face-up at 0-based position `0`. -/
theorem odd_hummer_principle_nonvacuous :
    ∃ (n : ℕ) (g : SignedPerm n) (i : Fin n),
      Odd n ∧ g ∈ datoSubgroup n ∧ (shuffleDeck (initDeck n) g i).2 = true := by
  refine ⟨3, flipTop 3 2, ⟨0, by omega⟩, ⟨1, rfl⟩,
    flipTop_mem_datoSubgroup ⟨1, rfl⟩ (by omega), ?_⟩
  rw [shuffleDeck_initDeck]
  exact (flipTop_sign (by omega : 2 ≤ 3) ⟨0, by omega⟩).trans (by decide)

/-- Companion face-down law of `Theorem 5.2`: after any DATO
shuffle `g ∈ datoSubgroup n` on an odd-sized face-down deck, every card still facing down at
position `i` preserves its original position parity. -/
theorem odd_hummer_faceDown_parity {n : ℕ} (hn : Odd n) {g : SignedPerm n}
    (hg : g ∈ datoSubgroup n) (i : Fin n) (hdown : g.sign i = false) :
    (Even (i.val + 1) ↔ Even ((g.perm i).val + 1)) ∧
      (Odd (i.val + 1) ↔ Odd ((g.perm i).val + 1)) := by
  have hbit : cardParityBit g i = false := datoSubgroup_le_zeroParitySubgroup hn hg i
  rw [cardParityBit_def, hdown] at hbit
  have hdec := xor_false_eq_false_eq (decide (Even (i.val + 1)))
    (decide (Even ((g.perm i).val + 1))) hbit
  have hev_iff : Even (i.val + 1) ↔ Even ((g.perm i).val + 1) := by
    simpa only [decide_eq_decide] using hdec
  refine ⟨hev_iff, ?_⟩
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hev_iff]

private lemma xor_orient_pos_helper (s a p q : Bool) (h : xor s (xor p q) = false) :
    xor (xor s a) p = xor a q := by
  decide +revert

/-- General array formulation of DATO parity preservation: for any initial `n`-card array
`A : Fin n → α × Bool` with `Odd n` and any `g ∈ datoSubgroup n`, each card's orientation-XOR-parity
`xor orient (Even pos)` after `shuffleDeck A g` equals its pre-shuffle orientation-XOR-parity at
its source index `g.perm i`. -/
theorem dato_shuffleDeck_orient_pos_xor {n : ℕ} {α : Type*} (hn : Odd n)
    (A : Fin n → α × Bool) {g : SignedPerm n} (hg : g ∈ datoSubgroup n) (i : Fin n) :
    xor (shuffleDeck A g i).2 (decide (Even (i.val + 1))) =
      xor (A (g.perm i)).2 (decide (Even ((g.perm i).val + 1))) := by
  have hbit : cardParityBit g i = false := datoSubgroup_le_zeroParitySubgroup hn hg i
  exact xor_orient_pos_helper (g.sign i) (A (g.perm i)).2
    (decide (Even (i.val + 1))) (decide (Even ((g.perm i).val + 1))) hbit

/-- Formalization of the Section 5 observation (`main.tex:L238`): on an odd-sized deck (`Odd n`,
`1 ≤ n`), a single CATO cut `cutOne n` ($\alpha$) preserves position parity for the original first
card (which lands at the last position `n - 1`) while flipping position parity at every other
position `i` (`i.val + 1 < n`). -/
theorem cutOne_odd_split_parity {n : ℕ} (hn : Odd n) (hn_pos : 1 ≤ n) :
    cardParityBit (cutOne n) ⟨n - 1, by omega⟩ = false ∧
      ∀ i : Fin n, i.val + 1 < n → cardParityBit (cutOne n) i = true := by
  rcases hn with ⟨m, rfl⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [cardParityBit_def, cutOne_sign, cutOne_perm, val_finRotate_apply hn_pos, Bool.false_xor]
    simp only
    have hmod : (2 * m + 1 - 1 + 1) % (2 * m + 1) = 0 := by
      have hsub : 2 * m + 1 - 1 + 1 = 2 * m + 1 := by omega
      rw [hsub, Nat.mod_self]
    rw [hmod]
    apply xor_decide_even_eq_false
    omega
  · rw [cardParityBit_def, cutOne_sign, cutOne_perm, val_finRotate_apply hn_pos, Bool.false_xor,
      Nat.mod_eq_of_lt hi]
    apply xor_decide_even_eq_true
    omega

/-! ## Remark 5.3: Cut-like actions $\lambda_l$ and $\omega_l$ -/

/-- Explicit action of $\lambda_l$ (`Remark 5.3`, `main.tex:L288-L290`): for `l ≤ n`,
`(1, ..., l, ..., n) ↦ (l + 1, ..., n, \overline{l}, ..., \overline{1})`. -/
theorem lambdaCut_apply_false {n l : ℕ} (hln : l ≤ n) (i : Fin n) :
    ((lambdaCut n l).perm i, (lambdaCut n l).sign i) =
      if h : i.val < n - l then
        (⟨i.val + l, by omega⟩, false)
      else
        (⟨n - 1 - i.val, by omega⟩, true) := by
  have hcut := cutAt_perm_val hln i
  have hflip := flipTop_perm_val hln ((cutAt n l).perm i)
  have hperm : ((lambdaCut n l).perm i).val =
      if i.val < n - l then i.val + l else n - 1 - i.val := by
    simp only [lambdaCut_def, hln, ↓reduceIte, SignedPerm.mul_perm, Equiv.Perm.mul_apply]
    rw [hflip, hcut]
    by_cases hi : i.val < n - l
    · have hnlt : ¬ i.val + l < l := by omega
      simp [hi, hnlt]
    · have hlt : i.val + l - n < l := by
        have := i.isLt
        omega
      simp only [hi, ↓reduceIte, hlt]
      have := i.isLt
      omega
  have hsign := lambdaCut_sign hln i
  by_cases hi : i.val < n - l
  · have hnot : ¬ n - l ≤ i.val := by omega
    simp only [hi, ↓reduceDIte]
    ext
    · simp [hperm, hi]
    · simp [hsign, hnot]
  · have hle : n - l ≤ i.val := by omega
    simp only [hi, ↓reduceDIte]
    ext
    · simp [hperm, hi]
    · simp [hsign, hle]

/-- For odd `n` and odd `l ≤ n` (`Remark 5.3`, `main.tex:L288-L290`), $\lambda_l$ shifts
`cardParityBit` uniformly to `true` across the entire deck (the odd-deck analogue of a 1-card CATO
cut $\alpha$); consequently $\lambda_l \in \mathrm{uniformParitySubgroup}\ n$ and any pair
$\lambda_{l_1} \lambda_{l_2}$ lies in `zeroParitySubgroup n`. -/
theorem lambdaCut_cardParityBit_odd {n l : ℕ} (hn : Odd n) (hl : Odd l) (hln : l ≤ n)
    (i : Fin n) :
    cardParityBit (lambdaCut n l) i = true := by
  have happ := lambdaCut_apply_false hln i
  have hperm : ((lambdaCut n l).perm i).val =
      if i.val < n - l then i.val + l else n - 1 - i.val := by
    have h1 := congrArg (fun p : Fin n × Bool ↦ p.1.val) happ
    simp only at h1
    rw [h1]
    split_ifs <;> rfl
  have hsign : (lambdaCut n l).sign i = decide (¬ i.val < n - l) := by
    rw [lambdaCut_sign hln i]
    by_cases hi : i.val < n - l
    · have hnot : ¬ n - l ≤ i.val := by omega
      simp [hi, hnot]
    · have hle : n - l ≤ i.val := by omega
      simp [hi, hle]
  rw [cardParityBit_def, hperm, hsign]
  rcases hn with ⟨m, rfl⟩
  rcases hl with ⟨r, rfl⟩
  by_cases hi : i.val < 2 * m + 1 - (2 * r + 1)
  · simp only [hi, not_true_eq_false, decide_false, Bool.false_xor, ↓reduceIte]
    apply xor_decide_even_eq_true
    omega
  · simp only [hi, not_false_eq_true, decide_true, Bool.true_xor, ↓reduceIte]
    have hf : xor (decide (Even (i.val + 1)))
        (decide (Even (2 * m + 1 - 1 - i.val + 1))) = false := by
      apply xor_decide_even_eq_false
      have := i.isLt
      omega
    rw [hf]
    rfl

theorem lambdaCut_mul_mem_zeroParitySubgroup {n l₁ l₂ : ℕ} (hn : Odd n) (hl₁ : Odd l₁)
    (hl₂ : Odd l₂) (h₁ : l₁ ≤ n) (h₂ : l₂ ≤ n) :
    lambdaCut n l₁ * lambdaCut n l₂ ∈ zeroParitySubgroup n := by
  intro i
  rw [cardParityBit_mul, lambdaCut_cardParityBit_odd hn hl₁ h₁,
    lambdaCut_cardParityBit_odd hn hl₂ h₂]
  rfl

/-- Explicit action of $\omega_l$ (`Remark 5.3`, `main.tex:L291-L293`): for `l + 1 ≤ n`,
`(1, ..., l, l + 1, l + 2, ..., n) ↦ (l + 2, ..., n, l + 1, 1, 2, ..., l)`. -/
theorem omegaCut_apply_false {n l : ℕ} (hln : l + 1 ≤ n) (i : Fin n) :
    ((omegaCut n l).perm i, (omegaCut n l).sign i) =
      if h1 : i.val < n - (l + 1) then
        (⟨i.val + l + 1, by omega⟩, false)
      else if i.val = n - (l + 1) then
        (⟨l, by omega⟩, false)
      else
        (⟨i.val - (n - l), by omega⟩, false) := by
  have hl_le : l ≤ n := by omega
  have hdeal := dealComplete_perm_val hln i
  have hrev := topReverseUnsig_perm_val hl_le ((dealComplete n (l + 1)).perm i)
  have hperm : ((omegaCut n l).perm i).val =
      if i.val < n - (l + 1) then i.val + l + 1
      else if i.val = n - (l + 1) then l
      else i.val - (n - l) := by
    simp only [omegaCut_def, hln, ↓reduceIte, SignedPerm.mul_perm, Equiv.Perm.mul_apply]
    rw [hrev]
    by_cases hi1 : i.val < n - (l + 1)
    · have hdeal' : ((dealComplete n (l + 1)).perm i).val = i.val + (l + 1) := by
        simp [hdeal, hi1]
      have hnlt : ¬ i.val + (l + 1) < l := by omega
      rw [hdeal']
      simp only [hnlt, hi1, ↓reduceIte]
      omega
    · simp only [hi1, ↓reduceIte]
      by_cases hi2 : i.val = n - (l + 1)
      · have hdeal' : ((dealComplete n (l + 1)).perm i).val = l := by
          simp only [hdeal, hi1, ↓reduceIte]
          omega
        rw [hdeal']
        simp only [lt_self_iff_false, hi2, ↓reduceIte]
      · have hdeal' : ((dealComplete n (l + 1)).perm i).val = n - 1 - i.val := by
          simp [hdeal, hi1]
        have hlt : n - 1 - i.val < l := by
          have := i.isLt
          omega
        rw [hdeal']
        simp only [hlt, hi2, ↓reduceIte]
        have := i.isLt
        omega
  by_cases hi1 : i.val < n - (l + 1)
  · simp only [hi1, ↓reduceDIte]
    ext
    · simp [hperm, hi1]
    · exact omegaCut_sign n l i
  · simp only [hi1, ↓reduceDIte]
    by_cases hi2 : i.val = n - (l + 1)
    · simp only [hi2, ↓reduceIte]
      ext
      · simp [hperm, hi2]
      · exact omegaCut_sign n l i
    · simp only [hi2, ↓reduceIte]
      ext
      · simp [hperm, hi1, hi2]
      · exact omegaCut_sign n l i

/-- For odd `n` and odd `l` with `l + 1 ≤ n` (`Remark 5.3`, `main.tex:L291-L293`), the cut-like
action $\omega_l$ preserves the exact Odd Hummer parity invariant (`omegaCut n l ∈
zeroParitySubgroup n`). -/
theorem omegaCut_mem_zeroParitySubgroup {n l : ℕ} (hn : Odd n) (hl : Odd l) (hln : l + 1 ≤ n) :
    omegaCut n l ∈ zeroParitySubgroup n := by
  intro i
  have happ := omegaCut_apply_false hln i
  have hperm : ((omegaCut n l).perm i).val =
      if i.val < n - (l + 1) then i.val + l + 1
      else if i.val = n - (l + 1) then l
      else i.val - (n - l) := by
    have h1 := congrArg (fun p : Fin n × Bool ↦ p.1.val) happ
    simp only at h1
    rw [h1]
    split_ifs <;> rfl
  rw [cardParityBit_def, omegaCut_sign, Bool.false_xor, hperm]
  rcases hn with ⟨m, rfl⟩
  rcases hl with ⟨r, rfl⟩
  split_ifs with hi1 hi2
  · apply xor_decide_even_eq_false
    omega
  · apply xor_decide_even_eq_false
    omega
  · apply xor_decide_even_eq_false
    have := i.isLt
    omega

end Papers.arxiv_2308_02684
