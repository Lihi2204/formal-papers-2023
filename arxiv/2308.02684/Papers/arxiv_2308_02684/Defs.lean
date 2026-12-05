module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Fernandez de soto Guerrero,
   "The odd Hummer principle", arXiv:2308.02684 (v2), https://arxiv.org/abs/2308.02684v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Card Decks, Signed-Permutation Shuffles, and CATO/DATO Subgroups

This module defines the card-attribute types, elementary signed-permutation shuffles,
malorientation predicates, and shuffle subgroups studied in Sergio Fernandez de soto Guerrero,
*The Odd Hummer Principle* (`arXiv:2308.02684v2`).

Following Sections 3–5 of the paper (`main.tex:L157, L188, L199, L241`), the signed-permutation
group $B_n$ acting on `n` oriented cards
$D'_n = \{1, \ldots, n, \overline{1}, \ldots, \overline{n}\}$ is represented canonically by
`SignedPerm n` (`PaperLib.Combinatorics.SignedPermutation.Basic`), with `SignedPerm.signedVal`
giving the signed card labels in `{±1, ..., ±n}` and
`wreathEquivSignedPerm n` / `permOfSigned n : SignedPerm n →* Equiv.Perm (Fin n × Bool)` bridging
via `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)` and
`TauCeti.WreathProduct.imprimitiveToPerm` to fiber-preserving permutations of `Fin n × Bool`.
Applying `g : SignedPerm n` to an `n`-card array `A : Fin n → α × Bool` via `shuffleDeck A g`
places at 0-based index `i : Fin n` (1-based position `i.val + 1`) the card from `A (g.perm i)`
with orientation toggled by `g.sign i`. Starting from `initDeck n` (`fun i ↦ (i, false)`),
`shuffleDeck (initDeck n) g i = (g.perm i, g.sign i) = permOfSigned n g (i, false)`.

## Main declarations

- `CardColor`, `CardSuit`: binary card colors and standard four-suit deck attributes.
- `wreathEquivSignedPerm`, `permOfSigned`, `initDeck`, `altRedBlackDeck`, `shuffleDeck`,
  `instMulActionSignedPerm`: canonical isomorphism between
  `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)` and `SignedPerm n`, embedding into
  `Equiv.Perm (Fin n × Bool)` via `TauCeti.WreathProduct.imprimitiveToPerm`, initial and
  alternating red-black face-down decks, deck-shuffling action, and `MulAction` instance.
- `cutOne`, `cutAt`, `flipTop`, `flipTopTwo`, `topReverseUnsig`: cyclic cuts $\alpha$, $\alpha^j$,
  packet flips $\delta_k$ / $\tau_m$ via `SignedPerm.signedRevRange`, top-pair flip $\beta$, and
  unsigned prefix reversals via `SignedPerm.revRangePerm`.
- `catoGenSet`, `catoSubgroup`, `catoEvenGenSubgroup`: CATO shuffle subgroups
  (`Definition 2.1`).
- `HasMalorientedCardCount`, `IsMalorientedCardAt`: maloriented card counts and positions on
  arrays in `(Fin n × Bool)^n` (`Definition 4.1`).
- `dealComplete`, `datoGenSet`, `datoSubgroup`, `lambdaCut`, `omegaCut`: DATO dealing operation
  $\gamma_j$, DATO shuffle subgroup (`Definition 5.1`), and cut-like maps
  $\lambda_l$, $\omega_l$ (`Remark 5.3`).
- `oddFlipCatoSubgroup`, `oddFlipDatoSubgroup`: odd-packet-flip shuffle subgroups
  $\langle \tau_m, \alpha \rangle$ and $\langle \tau_m, \gamma_j \rangle$ (`Section 6`).

## Source correspondence

- `Definition 2.1` (`\label{def:cato-shuffle}`, `main.tex:L105-L112`): `cutOne`, `cutAt`,
  `flipTop`, `flipTopTwo`, `catoGenSet`, `catoSubgroup`, `catoEvenGenSubgroup`.
- `Definition 4.1` (`main.tex:L199-L201`): `HasMalorientedCardCount`, `IsMalorientedCardAt`.
- `Definition 5.1` (`\label{def:dato}`, `main.tex:L223-L230`): `dealComplete`, `datoGenSet`,
  `datoSubgroup`.
- `Remark 5.3` (`main.tex:L283-L298`): `lambdaCut`, `omegaCut`.
- `Section 6` (`main.tex:L338-L345`): `oddFlipCatoSubgroup`, `oddFlipDatoSubgroup`.

## Formalization notes

None in definitions; see `Counterexamples.lean` and `README.md` for formalization notes on
`Proposition 3.1`, `Theorem 5.2`, `Remark 5.3`, and `Corollary 6.1`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02684

/-! ## Card colors and suits -/

/-- Binary color attribute of a playing card (`red` or `black`). -/
inductive CardColor : Type
  | red : CardColor
  | black : CardColor
  deriving DecidableEq, Repr

/-- Opposite card color, swapping `red` and `black`. -/
def CardColor.opposite : CardColor → CardColor
  | .red => .black
  | .black => .red

@[simp]
lemma CardColor.opposite_red : CardColor.opposite .red = .black := rfl

@[simp]
lemma CardColor.opposite_black : CardColor.opposite .black = .red := rfl

@[simp]
lemma CardColor.opposite_opposite (c : CardColor) : c.opposite.opposite = c := by
  cases c <;> rfl

@[simp]
lemma CardColor.ne_red_iff (c : CardColor) : c ≠ .red ↔ c = .black := by
  cases c <;> simp

@[simp]
lemma CardColor.ne_black_iff (c : CardColor) : c ≠ .black ↔ c = .red := by
  cases c <;> simp

/-- Standard four suits of a modern deck of playing cards (`Example 6.2`, `main.tex:L316-L318`). -/
inductive CardSuit : Type
  | spades : CardSuit
  | clubs : CardSuit
  | diamonds : CardSuit
  | hearts : CardSuit
  deriving DecidableEq, Repr

/-- Color of a standard playing-card suit: spades and clubs are black; diamonds and hearts are
red (`Example 6.2`, `main.tex:L316-L318`). -/
def CardSuit.color : CardSuit → CardColor
  | .spades => .black
  | .clubs => .black
  | .diamonds => .red
  | .hearts => .red

@[simp]
lemma CardSuit.color_spades : CardSuit.spades.color = .black := rfl

@[simp]
lemma CardSuit.color_clubs : CardSuit.clubs.color = .black := rfl

@[simp]
lemma CardSuit.color_diamonds : CardSuit.diamonds.color = .red := rfl

@[simp]
lemma CardSuit.color_hearts : CardSuit.hearts.color = .red := rfl

/-! ## Bridge between `SignedPerm`, `TauCeti.WreathProduct`, and `Equiv.Perm (Fin n × Bool)` -/

private lemma perm_bool_apply (p : Equiv.Perm Bool) (b : Bool) : p b = xor (p false) b := by
  have hinj : p true ≠ p false := p.injective.ne (by decide)
  cases b
  · simp
  · cases h : p false <;> cases h' : p true <;> simp_all

private lemma perm_bool_eq_ite (p : Equiv.Perm Bool) :
    p = if p false then Equiv.swap false true else 1 := by
  ext b
  rw [perm_bool_apply]
  cases p false <;> cases b <;> simp

/-- Canonical group isomorphism between `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)` and
`SignedPerm n`. -/
def wreathEquivSignedPerm (n : ℕ) :
    TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n) ≃* SignedPerm n where
  toFun w := ⟨w.right, fun k ↦ w.left (w.right k) false⟩
  invFun g := ⟨fun i ↦ if g.sign (g.perm⁻¹ i) then Equiv.swap false true else 1, g.perm⟩
  left_inv w := by
    ext i b
    · have hk : w.right (w.right⁻¹ i) = i := show (w.right * w.right⁻¹) i = i by simp
      have hite := congrArg (fun p : Equiv.Perm Bool ↦ p b) (perm_bool_eq_ite (w.left i)).symm
      simpa [hk] using hite
    · rfl
  right_inv g := by
    ext k
    · rfl
    · have hk : g.perm⁻¹ (g.perm k) = k := show (g.perm⁻¹ * g.perm) k = k by simp
      simp only [hk]
      cases g.sign k <;> rfl
  map_mul' w₁ w₂ := by
    ext k
    · rfl
    · have hk : w₁.right⁻¹ ((w₁ * w₂).right k) = w₂.right k := by
        change (w₁.right⁻¹ * (w₁.right * w₂.right)) k = w₂.right k
        simp
      simp only [SignedPerm.mul_sign, Equiv.Perm.mul_apply,
        TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, hk]
      exact perm_bool_apply (w₁.left (w₁.right (w₂.right k))) (w₂.left (w₂.right k) false)

@[simp]
lemma wreathEquivSignedPerm_perm {n : ℕ}
    (w : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)) :
    (wreathEquivSignedPerm n w).perm = w.right := rfl

@[simp]
lemma wreathEquivSignedPerm_sign {n : ℕ}
    (w : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)) (k : Fin n) :
    (wreathEquivSignedPerm n w).sign k = w.left (w.right k) false := rfl

@[simp]
lemma wreathEquivSignedPerm_symm_right {n : ℕ} (g : SignedPerm n) :
    ((wreathEquivSignedPerm n).symm g).right = g.perm := rfl

@[simp]
lemma wreathEquivSignedPerm_symm_left {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    ((wreathEquivSignedPerm n).symm g).left i =
      if g.sign (g.perm⁻¹ i) then Equiv.swap false true else 1 := rfl

/-- Canonical embedding of `SignedPerm n` into `Equiv.Perm (Fin n × Bool)` via the imprimitive
action `TauCeti.WreathProduct.imprimitiveToPerm` on $D'_n =
  \mathrm{Fin}\ n \times \mathrm{Bool}$. -/
def permOfSigned (n : ℕ) : SignedPerm n →* Equiv.Perm (Fin n × Bool) :=
  (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool).comp
    (wreathEquivSignedPerm n).symm.toMonoidHom

lemma permOfSigned_def (n : ℕ) :
    permOfSigned n =
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool).comp
        (wreathEquivSignedPerm n).symm.toMonoidHom := rfl

@[simp]
lemma permOfSigned_apply {n : ℕ} (g : SignedPerm n) (i : Fin n) (b : Bool) :
    permOfSigned n g (i, b) = (g.perm i, xor (g.sign i) b) := by
  have hk : g.perm⁻¹ (g.perm i) = i := show (g.perm⁻¹ * g.perm) i = i by simp
  simp only [permOfSigned, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.WreathProduct.imprimitiveToPerm_apply, wreathEquivSignedPerm_symm_right,
    wreathEquivSignedPerm_symm_left, Equiv.Perm.smul_def, hk]
  cases g.sign i <;> cases b <;> rfl

lemma permOfSigned_injective (n : ℕ) : Function.Injective (permOfSigned n) :=
  (TauCeti.WreathProduct.imprimitiveToPerm_injective
    (D := Equiv.Perm Bool) (ι := Fin n) (Λ := Bool)).comp
    (wreathEquivSignedPerm n).symm.injective

lemma permOfSigned_range (n : ℕ) :
    (permOfSigned n).range =
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool).range := by
  ext σ
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(wreathEquivSignedPerm n).symm g, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨wreathEquivSignedPerm n w, by simp [permOfSigned]⟩

lemma permOfSigned_mem_imprimitiveRange {n : ℕ} (g : SignedPerm n) :
    permOfSigned n g ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool).range :=
  ⟨(wreathEquivSignedPerm n).symm g, rfl⟩

lemma rightHom_wreathEquivSignedPerm_symm {n : ℕ} (g : SignedPerm n) :
    SemidirectProduct.rightHom ((wreathEquivSignedPerm n).symm g) = SignedPerm.permHom n g := rfl

/-! ## Initial decks and signed-permutation action -/

/-- Initial all-face-down deck `(1, 2, ..., n)` in `(Fin n × Bool)^n`. -/
def initDeck (n : ℕ) : Fin n → Fin n × Bool :=
  fun i ↦ (i, false)

@[simp]
lemma initDeck_apply (n : ℕ) (i : Fin n) : initDeck n i = (i, false) := rfl

/-- Canonical `n`-card face-down deck alternating `red, black, red, black, ...` by 1-based position
(`Corollary 6.1`, `main.tex:L307-L308`): odd 1-based positions are
`.red`, even 1-based positions are `.black`, and all cards start face-down (`false`). -/
def altRedBlackDeck (n : ℕ) : Fin n → CardColor × Bool :=
  fun i ↦ (if Even (i.val + 1) then .black else .red, false)

lemma altRedBlackDeck_def (n : ℕ) :
    altRedBlackDeck n = fun i ↦ (if Even (i.val + 1) then .black else .red, false) := rfl

@[simp]
lemma altRedBlackDeck_snd (n : ℕ) (i : Fin n) : (altRedBlackDeck n i).2 = false := rfl

lemma altRedBlackDeck_is_black_beq (n : ℕ) (i : Fin n) :
    ((altRedBlackDeck n i).1 == .black) = decide (Even (i.val + 1)) := by
  by_cases he : Even (i.val + 1)
  · simp [altRedBlackDeck, he]
  · simp [altRedBlackDeck, he]

/-- Applies a signed permutation `g : SignedPerm n` to an `n`-card array
`A : Fin n → α × Bool` of cards with arbitrary face values in `α` and orientations in `Bool`. -/
def shuffleDeck {n : ℕ} {α : Type*} (A : Fin n → α × Bool)
    (g : SignedPerm n) : Fin n → α × Bool :=
  fun i ↦ ((A (g.perm i)).1, xor (g.sign i) (A (g.perm i)).2)

lemma shuffleDeck_apply {n : ℕ} {α : Type*} (A : Fin n → α × Bool)
    (g : SignedPerm n) (i : Fin n) :
    shuffleDeck A g i = ((A (g.perm i)).1, xor (g.sign i) (A (g.perm i)).2) :=
  rfl

@[simp]
lemma shuffleDeck_one {n : ℕ} {α : Type*} (A : Fin n → α × Bool) :
    shuffleDeck A (1 : SignedPerm n) = A := by
  funext i
  simp [shuffleDeck]

@[simp]
lemma shuffleDeck_initDeck {n : ℕ} (g : SignedPerm n) :
    shuffleDeck (initDeck n) g = fun i ↦ (g.perm i, g.sign i) := by
  funext i
  simp [shuffleDeck]

lemma shuffleDeck_initDeck_eq_permOfSigned {n : ℕ} (g : SignedPerm n) :
    shuffleDeck (initDeck n) g = fun i ↦ permOfSigned n g (i, false) := by
  funext i
  simp

lemma shuffleDeck_mul {n : ℕ} {α : Type*} (A : Fin n → α × Bool)
    (g₁ g₂ : SignedPerm n) :
    shuffleDeck A (g₁ * g₂) = shuffleDeck (shuffleDeck A g₁) g₂ := by
  funext i
  simp only [shuffleDeck, SignedPerm.mul_perm, Equiv.Perm.mul_apply, SignedPerm.mul_sign]
  ext
  · rfl
  · simp only
    rw [Bool.xor_comm (g₁.sign (g₂.perm i)) (g₂.sign i), Bool.xor_assoc]

/-- Left `MulAction` of `SignedPerm n` on `n`-card arrays `Fin n → α × Bool` via
`g • A := shuffleDeck A g⁻¹`. -/
instance instMulActionSignedPerm (n : ℕ) (α : Type*) :
    MulAction (SignedPerm n) (Fin n → α × Bool) where
  smul g A := shuffleDeck A g⁻¹
  one_smul A := by
    change shuffleDeck A 1 = A
    exact shuffleDeck_one A
  mul_smul g₁ g₂ A := by
    change shuffleDeck A (g₁ * g₂)⁻¹ = shuffleDeck (shuffleDeck A g₂⁻¹) g₁⁻¹
    rw [mul_inv_rev]
    exact shuffleDeck_mul A g₂⁻¹ g₁⁻¹

/-! ## Elementary CATO moves and subgroups -/

/-- Single-card cut $\alpha$ (`main.tex:L157`): cyclic left shift moving the top card to the
bottom without changing any card's orientation,
$(x_1, x_2, \ldots, x_n) \mapsto (x_2, x_3, \ldots, x_n, x_1)$. -/
def cutOne (n : ℕ) : SignedPerm n :=
  ⟨finRotate n, fun _ ↦ false⟩

@[simp]
lemma cutOne_perm (n : ℕ) : (cutOne n).perm = finRotate n := rfl

@[simp]
lemma cutOne_sign (n : ℕ) (i : Fin n) : (cutOne n).sign i = false := rfl

/-- Cutting an `n`-card deck after the `j`-th card (`main.tex:L158-L161`), as $\alpha^j$. -/
def cutAt (n j : ℕ) : SignedPerm n :=
  (cutOne n) ^ j

lemma cutAt_def (n j : ℕ) : cutAt n j = (cutOne n) ^ j := rfl

@[simp]
lemma cutAt_zero (n : ℕ) : cutAt n 0 = 1 := rfl

@[simp]
lemma cutAt_one (n : ℕ) : cutAt n 1 = cutOne n := pow_one (cutOne n)

@[simp]
lemma cutAt_perm (n j : ℕ) : (cutAt n j).perm = finRotate n ^ j := by
  rw [cutAt_def]
  simpa using map_pow (SignedPerm.permHom n) (cutOne n) j

@[simp]
lemma cutAt_sign (n j : ℕ) (i : Fin n) : (cutAt n j).sign i = false := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [cutAt_def, pow_succ, SignedPerm.mul_sign, ← cutAt_def, ih, cutOne_sign]
    rfl

/-- Turning over the top `k` cards of an `n`-card deck as a single packet ($\delta_k$ when `k` is
even in `Definition 2.1` and `Definition 5.1`, and
$\tau_m$ when `k = m` is odd in `main.tex:L338-L342`): reverses positions `0, ..., k - 1` and
flips their orientations via `SignedPerm.signedRevRange` when `0 < k ≤ n`, and acts as `1` when
`k = 0` or `n < k`. -/
def flipTop (n k : ℕ) : SignedPerm n :=
  if h : 0 < k ∧ k ≤ n then
    SignedPerm.signedRevRange ⟨0, lt_of_lt_of_le h.1 h.2⟩
      ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2⟩
  else
    1

lemma flipTop_def (n k : ℕ) :
    flipTop n k =
      if h : 0 < k ∧ k ≤ n then
        SignedPerm.signedRevRange ⟨0, lt_of_lt_of_le h.1 h.2⟩
          ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2⟩
      else
        1 := rfl

@[simp]
lemma flipTop_zero (n : ℕ) : flipTop n 0 = 1 := by
  rw [flipTop, dite_eq_right]
  omega

lemma flipTop_perm_val {n k : ℕ} (hkn : k ≤ n) (i : Fin n) :
    ((flipTop n k).perm i).val = if i.val < k then k - 1 - i.val else i.val := by
  by_cases hk : 0 < k
  · have h : 0 < k ∧ k ≤ n := ⟨hk, hkn⟩
    simp only [flipTop, h, and_self, ↓reduceDIte, SignedPerm.signedRevRange_perm,
      SignedPerm.val_revRangePerm]
    have hiff : ((⟨0, lt_of_lt_of_le hk hkn⟩ : Fin n) ≤ i ∧
        i ≤ ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩) ↔ i.val < k := by
      change (0 ≤ i.val ∧ i.val ≤ k - 1) ↔ i.val < k
      omega
    by_cases hi : i.val < k
    · simp [hi, hiff.mpr hi]
    · simp [hi, mt hiff.mp hi]
  · obtain rfl : k = 0 := by omega
    simp

lemma flipTop_sign {n k : ℕ} (hkn : k ≤ n) (i : Fin n) :
    (flipTop n k).sign i = decide (i.val < k) := by
  by_cases hk : 0 < k
  · have h : 0 < k ∧ k ≤ n := ⟨hk, hkn⟩
    simp only [flipTop, h, and_self, ↓reduceDIte, SignedPerm.signedRevRange_sign]
    have hiff : ((⟨0, lt_of_lt_of_le hk hkn⟩ : Fin n) ≤ i ∧
        i ≤ ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩) ↔ i.val < k := by
      change (0 ≤ i.val ∧ i.val ≤ k - 1) ↔ i.val < k
      omega
    by_cases hi : i.val < k
    · simp [hi, hiff.mpr hi]
    · simp [hi, mt hiff.mp hi]
  · obtain rfl : k = 0 := by omega
    simp

@[simp]
lemma flipTop_mul_self (n k : ℕ) : flipTop n k * flipTop n k = 1 := by
  by_cases h : 0 < k ∧ k ≤ n
  · simp only [flipTop, h, and_self, ↓reduceDIte, SignedPerm.signedRevRange_mul_self]
  · simp only [flipTop, h, ↓reduceDIte, mul_one]

/-- Concrete 6-card packet-flip example from `main.tex:L114`: turning over the top 4 cards of
`(1, 2, 3, 4, 5, 6)` produces `(-4, -3, -2, -1, 5, 6)`. -/
theorem flipTop_six_four_signedVal :
    List.ofFn (fun i : Fin 6 ↦ (flipTop 6 4).signedVal i) = [-4, -3, -2, -1, 5, 6] := by
  decide

/-- Flipping the top two cards as a single packet ($\beta = \delta_2$ in `main.tex:L168`). -/
def flipTopTwo (n : ℕ) : SignedPerm n :=
  flipTop n 2

lemma flipTopTwo_def (n : ℕ) : flipTopTwo n = flipTop n 2 := rfl

lemma flipTopTwo_four_perm (i : Fin 4) :
    (flipTopTwo 4).perm i = ![1, 0, 2, 3] i := by
  revert i
  decide

lemma flipTopTwo_four_sign (i : Fin 4) :
    (flipTopTwo 4).sign i = ![true, true, false, false] i := by
  revert i
  decide

/-- Unsigned reversal of the top `k` cards without changing their orientations (`k ≤ n`). Used to
express dealing $\gamma_j$ and the odd-`k` branch of `Remark 3.2`. -/
def topReverseUnsig (n k : ℕ) : SignedPerm n :=
  if h : 0 < k ∧ k ≤ n then
    ⟨SignedPerm.revRangePerm ⟨0, lt_of_lt_of_le h.1 h.2⟩
      ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2⟩, fun _ ↦ false⟩
  else
    1

lemma topReverseUnsig_def (n k : ℕ) :
    topReverseUnsig n k =
      if h : 0 < k ∧ k ≤ n then
        ⟨SignedPerm.revRangePerm ⟨0, lt_of_lt_of_le h.1 h.2⟩
          ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2⟩, fun _ ↦ false⟩
      else
        1 := rfl

@[simp]
lemma topReverseUnsig_zero (n : ℕ) : topReverseUnsig n 0 = 1 := by
  rw [topReverseUnsig, dite_eq_right]
  omega

@[simp]
lemma topReverseUnsig_sign (n k : ℕ) (i : Fin n) :
    (topReverseUnsig n k).sign i = false := by
  by_cases h : 0 < k ∧ k ≤ n
  · simp [topReverseUnsig, h]
  · simp [topReverseUnsig, h]

lemma topReverseUnsig_perm_val {n k : ℕ} (hkn : k ≤ n) (i : Fin n) :
    ((topReverseUnsig n k).perm i).val = if i.val < k then k - 1 - i.val else i.val := by
  by_cases hk : 0 < k
  · have h : 0 < k ∧ k ≤ n := ⟨hk, hkn⟩
    simp only [topReverseUnsig, h, and_self, ↓reduceDIte, SignedPerm.val_revRangePerm]
    have hiff : ((⟨0, lt_of_lt_of_le hk hkn⟩ : Fin n) ≤ i ∧
        i ≤ ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩) ↔ i.val < k := by
      change (0 ≤ i.val ∧ i.val ≤ k - 1) ↔ i.val < k
      omega
    by_cases hi : i.val < k
    · simp [hi, hiff.mpr hi]
    · simp [hi, mt hiff.mp hi]
  · obtain rfl : k = 0 := by omega
    simp

/-- Generating set of elementary CATO moves on an `m`-card deck (`Definition 2.1`,
`main.tex:L105-L112`): cutting at any point `j` and flipping any even
number `k ≤ m` of top cards as a single packet. -/
def catoGenSet (m : ℕ) : Set (SignedPerm m) :=
  {g | ∃ j : ℕ, g = cutAt m j} ∪ {g | ∃ k : ℕ, Even k ∧ k ≤ m ∧ g = flipTop m k}

/-- The CATO shuffle subgroup on a deck of `2 * n` cards (`Definition 2.1`,
`main.tex:L105-L112`), generated by arbitrary cuts and even-sized top
packet flips. -/
def catoSubgroup (n : ℕ) : Subgroup (SignedPerm (2 * n)) :=
  Subgroup.closure (catoGenSet (2 * n))

lemma catoSubgroup_def (n : ℕ) : catoSubgroup n = Subgroup.closure (catoGenSet (2 * n)) := rfl

/-- The CATO shuffle subgroup on a deck of `m` cards (used when `Even m`, as in `Corollary 6.1`). -/
def catoEvenGenSubgroup (m : ℕ) : Subgroup (SignedPerm m) :=
  Subgroup.closure (catoGenSet m)

lemma catoEvenGenSubgroup_def (m : ℕ) :
    catoEvenGenSubgroup m = Subgroup.closure (catoGenSet m) := rfl

@[simp]
lemma catoEvenGenSubgroup_two_mul (n : ℕ) : catoEvenGenSubgroup (2 * n) = catoSubgroup n := rfl

lemma cutAt_mem_catoEvenGenSubgroup (m j : ℕ) : cutAt m j ∈ catoEvenGenSubgroup m :=
  Subgroup.subset_closure (Or.inl ⟨j, rfl⟩)

lemma cutOne_mem_catoEvenGenSubgroup (m : ℕ) : cutOne m ∈ catoEvenGenSubgroup m := by
  simpa using cutAt_mem_catoEvenGenSubgroup m 1

lemma cutAt_mem_catoSubgroup (n j : ℕ) : cutAt (2 * n) j ∈ catoSubgroup n :=
  cutAt_mem_catoEvenGenSubgroup (2 * n) j

lemma cutOne_mem_catoSubgroup (n : ℕ) : cutOne (2 * n) ∈ catoSubgroup n :=
  cutOne_mem_catoEvenGenSubgroup (2 * n)

lemma flipTop_mem_catoEvenGenSubgroup {m k : ℕ} (hk : Even k) (hkm : k ≤ m) :
    flipTop m k ∈ catoEvenGenSubgroup m :=
  Subgroup.subset_closure (Or.inr ⟨k, hk, hkm, rfl⟩)

lemma flipTop_mem_catoSubgroup {n k : ℕ} (hk : Even k) (hkn : k ≤ 2 * n) :
    flipTop (2 * n) k ∈ catoSubgroup n :=
  flipTop_mem_catoEvenGenSubgroup hk hkn

/-! ## Maloriented cards (`Definition 4.1`) -/

/-- `Definition 4.1` (`Maloriented cards`, `main.tex:L199-L201`): an array `A : Fin n → α × Bool`
of `n` oriented cards has `i` maloriented cards if `i < n - i` and `n - i` cards share a common
orientation `b : Bool`. -/
def HasMalorientedCardCount {n : ℕ} {α : Type*} (A : Fin n → α × Bool) (i : ℕ) : Prop :=
  i < n - i ∧ ∃ b : Bool, (Finset.univ.filter (fun k : Fin n ↦ (A k).2 = b)).card = n - i

/-- Position `k : Fin n` holds a maloriented card in `A : Fin n → α × Bool` (`Definition 4.1`,
`main.tex:L199-L203`) if strictly fewer cards share `(A k).2` than have the opposite
orientation. -/
def IsMalorientedCardAt {n : ℕ} {α : Type*} (A : Fin n → α × Bool) (k : Fin n) : Prop :=
  (Finset.univ.filter (fun j : Fin n ↦ (A j).2 = (A k).2)).card <
    (Finset.univ.filter (fun j : Fin n ↦ (A j).2 ≠ (A k).2)).card

lemma IsMalorientedCardAt_iff {n : ℕ} {α : Type*} (A : Fin n → α × Bool) (k : Fin n) :
    IsMalorientedCardAt A k ↔
      (Finset.univ.filter (fun j : Fin n ↦ (A j).2 = (A k).2)).card <
        (Finset.univ.filter (fun j : Fin n ↦ (A j).2 ≠ (A k).2)).card := Iff.rfl

/-- Decidability of `IsMalorientedCardAt A` on any finite `n`-card array. -/
instance instDecidablePredIsMalorientedCardAt {n : ℕ} {α : Type*} (A : Fin n → α × Bool) :
    DecidablePred (IsMalorientedCardAt A) := by
  intro k
  unfold IsMalorientedCardAt
  infer_instance

/-! ## DATO deals, cut-like maps, and odd-packet-flip subgroups -/

/-- Dealing `j` cards onto the table one-by-one (reversing their order without flipping
orientation) and dropping the remaining `n - j` cards on top ($\gamma_j$ in `Definition 5.1`,
`main.tex:L227, L241-L242`):
$(1, 2, \ldots, j, \ldots, n) \mapsto (j + 1, \ldots, n, j, j - 1, \ldots, 2, 1)$ for `j ≤ n`. -/
def dealComplete (n j : ℕ) : SignedPerm n :=
  if j ≤ n then
    topReverseUnsig n j * cutAt n j
  else
    1

lemma dealComplete_def (n j : ℕ) :
    dealComplete n j = if j ≤ n then topReverseUnsig n j * cutAt n j else 1 := rfl

@[simp]
lemma dealComplete_zero (n : ℕ) : dealComplete n 0 = 1 := by
  simp [dealComplete]

@[simp]
lemma dealComplete_sign (n j : ℕ) (i : Fin n) :
    (dealComplete n j).sign i = false := by
  by_cases hjn : j ≤ n
  · simp [dealComplete, hjn]
  · simp [dealComplete, hjn]

/-- Generating set of elementary DATO moves on an `n`-card deck (`Definition 5.1`,
`main.tex:L223-L230, L244`): dealing an even number `j ≤ n` of cards and
completing the deck ($\gamma_j$), and flipping an even number `k ≤ n` of top cards as a single
packet ($\delta_k$). -/
def datoGenSet (n : ℕ) : Set (SignedPerm n) :=
  {g | ∃ j : ℕ, Even j ∧ j ≤ n ∧ g = dealComplete n j} ∪
    {g | ∃ k : ℕ, Even k ∧ k ≤ n ∧ g = flipTop n k}

/-- The DATO (Deal And Turn Over) shuffle subgroup $\langle \gamma_j, \delta_k \rangle$ on an
`n`-card deck (`Definition 5.1`, `main.tex:L223-L230, L244`). -/
def datoSubgroup (n : ℕ) : Subgroup (SignedPerm n) :=
  Subgroup.closure (datoGenSet n)

lemma datoSubgroup_def (n : ℕ) : datoSubgroup n = Subgroup.closure (datoGenSet n) := rfl

lemma dealComplete_mem_datoSubgroup {n j : ℕ} (hj : Even j) (hjn : j ≤ n) :
    dealComplete n j ∈ datoSubgroup n :=
  Subgroup.subset_closure (Or.inl ⟨j, hj, hjn, rfl⟩)

lemma flipTop_mem_datoSubgroup {n k : ℕ} (hk : Even k) (hkn : k ≤ n) :
    flipTop n k ∈ datoSubgroup n :=
  Subgroup.subset_closure (Or.inr ⟨k, hk, hkn, rfl⟩)

/-- Cut-like action $\lambda_l$ (`Remark 5.3`, `main.tex:L288-L290`): take `l` cards from the top,
flip them over as a packet, and place them at the bottom,
$(1, \ldots, l, \ldots, n) \mapsto (l + 1, \ldots, n, \overline{l}, \ldots, \overline{1})$. -/
def lambdaCut (n l : ℕ) : SignedPerm n :=
  if l ≤ n then
    flipTop n l * cutAt n l
  else
    1

lemma lambdaCut_def (n l : ℕ) :
    lambdaCut n l = if l ≤ n then flipTop n l * cutAt n l else 1 := rfl

@[simp]
lemma lambdaCut_zero (n : ℕ) : lambdaCut n 0 = 1 := by
  simp [lambdaCut]

private lemma val_finRotate_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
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

private lemma val_finRotate_pow_apply {m : ℕ} (hm : 0 < m) (j : ℕ) (i : Fin m) :
    ((finRotate m ^ j) i).val = (i.val + j) % m := by
  induction j generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih (finRotate m i), val_finRotate_apply hm i]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j]

lemma lambdaCut_sign {n l : ℕ} (hln : l ≤ n) (i : Fin n) :
    (lambdaCut n l).sign i = decide (n - l ≤ i.val) := by
  simp only [lambdaCut, hln, ↓reduceIte, SignedPerm.mul_sign, cutAt_sign, Bool.xor_false,
    cutAt_perm]
  rw [flipTop_sign hln ((finRotate n ^ l) i),
    val_finRotate_pow_apply (Nat.zero_lt_of_lt i.isLt) l i]
  by_cases hi : n - l ≤ i.val
  · have hq : i.val + l = (i.val + l - n) + n := by omega
    have hlt : i.val + l - n < l := by
      have := i.isLt
      omega
    have hltn : i.val + l - n < n := by omega
    have hmod : (i.val + l) % n = i.val + l - n := by
      calc (i.val + l) % n = ((i.val + l - n) + n) % n := by rw [← hq]
        _ = (i.val + l - n) % n := Nat.add_mod_right _ _
        _ = i.val + l - n := Nat.mod_eq_of_lt hltn
    simp [hi, hmod, hlt]
  · have hlt : i.val + l < n := by omega
    have hnlt : ¬ i.val + l < l := by omega
    simp [hi, Nat.mod_eq_of_lt hlt, hnlt]

/-- Cut-like action $\omega_l$ (`Remark 5.3`, `main.tex:L291-L293`): for `l < n`,
$(1, \ldots, l, l + 1, l + 2, \ldots, n) \mapsto (l + 2, \ldots, n, l + 1, 1, 2, \ldots, l)$. -/
def omegaCut (n l : ℕ) : SignedPerm n :=
  if l + 1 ≤ n then
    topReverseUnsig n l * dealComplete n (l + 1)
  else
    1

lemma omegaCut_def (n l : ℕ) :
    omegaCut n l = if l + 1 ≤ n then topReverseUnsig n l * dealComplete n (l + 1) else 1 := rfl

lemma omegaCut_zero (n : ℕ) : omegaCut n 0 = dealComplete n 1 := by
  by_cases h : 1 ≤ n
  · simp [omegaCut, h]
  · simp [omegaCut, dealComplete, h]

@[simp]
lemma omegaCut_sign (n l : ℕ) (i : Fin n) :
    (omegaCut n l).sign i = false := by
  by_cases hln : l + 1 ≤ n
  · simp [omegaCut, hln]
  · simp [omegaCut, hln]

/-- Odd-flip + cut shuffle subgroup $\langle \tau_m, \alpha \rangle$ on an even-sized deck of
`2 * n` cards (`Section 6`, `main.tex:L344-L350`), where $\tau_m = \mathrm{flipTop}\ (2n)\ m$ for
odd `m ≤ 2 * n`. -/
def oddFlipCatoSubgroup (n : ℕ) : Subgroup (SignedPerm (2 * n)) :=
  Subgroup.closure
    ({cutOne (2 * n)} ∪ {g | ∃ m : ℕ, Odd m ∧ m ≤ 2 * n ∧ g = flipTop (2 * n) m})

lemma oddFlipCatoSubgroup_def (n : ℕ) :
    oddFlipCatoSubgroup n = Subgroup.closure
      ({cutOne (2 * n)} ∪ {g | ∃ m : ℕ, Odd m ∧ m ≤ 2 * n ∧ g = flipTop (2 * n) m}) := rfl

lemma cutOne_mem_oddFlipCatoSubgroup (n : ℕ) :
    cutOne (2 * n) ∈ oddFlipCatoSubgroup n :=
  Subgroup.subset_closure (Or.inl rfl)

lemma cutAt_mem_oddFlipCatoSubgroup (n j : ℕ) :
    cutAt (2 * n) j ∈ oddFlipCatoSubgroup n :=
  Subgroup.pow_mem _ (cutOne_mem_oddFlipCatoSubgroup n) j

lemma flipTop_mem_oddFlipCatoSubgroup {n m : ℕ} (hm : Odd m) (hmn : m ≤ 2 * n) :
    flipTop (2 * n) m ∈ oddFlipCatoSubgroup n :=
  Subgroup.subset_closure (Or.inr ⟨m, hm, hmn, rfl⟩)

/-- Odd-flip + deal shuffle subgroup $\langle \tau_m, \gamma_j \rangle$ on an `n`-card deck
(`Section 6`, `main.tex:L344-L350`), generated by odd packet flips $\tau_m$ (`Odd m`, `m ≤ n`) and
even deals $\gamma_j$ (`Even j`, `j ≤ n`). -/
def oddFlipDatoSubgroup (n : ℕ) : Subgroup (SignedPerm n) :=
  Subgroup.closure
    ({g | ∃ m : ℕ, Odd m ∧ m ≤ n ∧ g = flipTop n m} ∪
      {g | ∃ j : ℕ, Even j ∧ j ≤ n ∧ g = dealComplete n j})

lemma oddFlipDatoSubgroup_def (n : ℕ) :
    oddFlipDatoSubgroup n = Subgroup.closure
      ({g | ∃ m : ℕ, Odd m ∧ m ≤ n ∧ g = flipTop n m} ∪
        {g | ∃ j : ℕ, Even j ∧ j ≤ n ∧ g = dealComplete n j}) := rfl

lemma flipTop_mem_oddFlipDatoSubgroup {n m : ℕ} (hm : Odd m) (hmn : m ≤ n) :
    flipTop n m ∈ oddFlipDatoSubgroup n :=
  Subgroup.subset_closure (Or.inl ⟨m, hm, hmn, rfl⟩)

lemma dealComplete_mem_oddFlipDatoSubgroup {n j : ℕ} (hj : Even j) (hjn : j ≤ n) :
    dealComplete n j ∈ oddFlipDatoSubgroup n :=
  Subgroup.subset_closure (Or.inr ⟨j, hj, hjn, rfl⟩)

end Papers.arxiv_2308_02684
