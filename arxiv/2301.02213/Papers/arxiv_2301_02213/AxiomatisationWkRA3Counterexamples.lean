module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.AxiomatisationWkRA3

/-!
# Section 4 Counterexamples: Refutation of Literal Lemma 2 and Theorem 2 Completeness

Machine-checked counterexamples refuting the two false claims in Section 4 of
`main.tex`:

1. **Counterexample 1 (Disproof of literal Lemma 2, `lem:phi3frame`, `main.tex:572-585`)**:
   The $6$-element bounded cyclic involutive unital $d\ell$-magma `Phi3CE` (dual to the
   $4$-element diamond relevance frame `phi3CEFrame`) satisfies every axiom of $\Phi_3$
   (`phi3CE_satisfiesPhi3`), yet `primeFilterFrame Phi3CE` violates condition `wk3i2`
   (`phi3CE_not_satisfiesPhi3Frame`), refuting $\mathcal{A} \models \Phi_3 \implies
   \mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$ (`not_lemma2_phi3_imp_phi3Frame`).
2. **Counterexample 2 (Disproof of Theorem 2 completeness, `theo:wk2`, `main.tex:601-603`)**:
   The $8$-element Boolean non-associative relation algebra `NonSemiAssocB3` satisfies $\Phi_3$,
   $\Phi_3^{\sharp}$, and all five frame conditions of `SatisfiesPhi3Frame` on
   `primeFilterFrame NonSemiAssocB3`, yet $\forall$ wins the $3$-pebble frame game
   $G^3(\mathcal{F}(\mathcal{A}))$ in two moves (`nonSemiAssocB3_not_inWkRA_three`), refuting
   both $\mathcal{A} \models \Phi_3 \iff \mathcal{A} \in \mathsf{wkRA}_3$ and
   $\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3) \implies \mathcal{A} \in
   \mathsf{wkRA}_3$. The same algebra also refutes the literal $|N'| \le 2$ formulation
   (`main.tex:480`) of the $2$-pebble game (`nonSemiAssocB3_not_existsWins_literal_two`).
3. **Non-vacuity**: `WeakeningRel PUnit` is nontrivial and satisfies all standing and local
   hypotheses (`nonvacuity_wkRA3_standing_hypotheses`).

## Main declarations

- `phi3CEFrame`, `phi3CEFrame_not_satisfiesPhi3Frame`: $4$-element diamond relevance frame
  violating `wk3i2`.
- `Phi3CE`, `phi3CE_satisfiesPhi3`, `phi3CE_not_satisfiesPhi3Frame`,
  `not_lemma2_phi3_imp_phi3Frame`: $6$-element algebra refuting literal Lemma 2.
- `NonSemiAssocB3`, `nonSemiAssocB3_satisfiesPhi3`, `nonSemiAssocB3_satisfiesPhi3Sharp`,
  `nonSemiAssocB3_satisfiesPhi3Frame`, `nonSemiAssocB3_not_inWkRA_three`,
  `not_theorem2_phi3_axiomatises_wkRA3`, `not_theorem2_phi3Frame_imp_wkRA3`: $8$-element Boolean
  algebra refuting Theorem 2 completeness.
- `WithinPebbleBoundLiteral`, `ExistsWinsPebbleFrameGameLiteral`,
  `nonSemiAssocB3_not_existsWins_literal_two`: refutation of the literal $|N'| \le 2$ game bound.
- `nonvacuity_wkRA3_standing_hypotheses`: non-vacuity witness on `WeakeningRel PUnit`.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 3–4:
- Lemma 2 (`lem:phi3frame`, `main.tex:572-585`): `phi3CEFrame`, `Phi3CE`,
  `not_lemma2_phi3_imp_phi3Frame`.
- Theorem 2 (`theo:wk2`, `main.tex:601-603`): `NonSemiAssocB3`,
  `not_theorem2_phi3_axiomatises_wkRA3`, `not_theorem2_phi3Frame_imp_wkRA3`.
- Pebble bound (`main.tex:480`): `WithinPebbleBoundLiteral`, `ExistsWinsPebbleFrameGameLiteral`,
  `nonSemiAssocB3_not_existsWins_literal_two`.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Counterexample 1: $4$-Element Diamond Frame and $6$-Element Algebra `Phi3CE` -/

section Lemma2Counterexample

/-- Order predicate on the $4$-element diamond relevance frame `0 < 1, 2 < 3`. -/
def diamondLe (a b : Fin 4) : Bool :=
  a == 0 || b == 3 || a == b

/-- Involution on the $4$-element diamond relevance frame. -/
def diamondHat : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | 3 => 0

/-- Identity predicate $I = \{1, 2\}$ on the $4$-element diamond relevance frame. -/
def diamondI (a : Fin 4) : Bool :=
  a == 1 || a == 2

/-- Ternary relation $R$ on the $4$-element diamond relevance frame. -/
def diamondR (a b c : Fin 4) : Bool :=
  match a with
  | 0 => !(b == 0 && c == 0)
  | 1 => (b == 1 && c == 1) || b == 3 || c == 3
  | 2 => (b == 2 && c == 2) || b == 3 || c == 3
  | 3 => (b == 3 && c != 0) || (c == 3 && b != 0)

/-- The $4$-element diamond relevance frame (`0 < 1, 2 < 3`, $I = \{1, 2\}$,
$\hat{0}=3, \hat{3}=0, \hat{1}=1, \hat{2}=2$) whose complex algebra refutes literal Lemma 2. -/
def phi3CEFrame : RelevanceFrame (Fin 4) where
  le a b := diamondLe a b = true
  lt a b := diamondLe a b = true ∧ ¬(diamondLe b a = true)
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by decide
  I a := diamondI a = true
  R a b c := diamondR a b c = true
  hat := diamondHat
  hat_hat := by decide
  hat_anti := by decide
  le_iff_exists_I_left := by decide
  le_iff_exists_I_right := by decide
  r_down_first := by decide
  r_up_second := by decide
  r_up_third := by decide

/-- `phi3CEFrame` violates `SatisfiesPhi3Frame` at `a = 3, b = 2, c = 3, d = 1` (`wk3i2`). -/
theorem phi3CEFrame_not_satisfiesPhi3Frame : ¬SatisfiesPhi3Frame phi3CEFrame := by
  intro h
  have ⟨_, _, _, _, hwk3i2, _⟩ := (satisfiesPhi3Frame_iff phi3CEFrame).mp h
  have hRMin : phi3CEFrame.RMin 3 2 3 := by
    refine (RelevanceFrame.rMin_iff phi3CEFrame 3 2 3).mpr ?_
    change diamondR 3 2 3 = true ∧
      ∀ b' c' : Fin 4, diamondR 3 b' c' = true →
        diamondLe b' 2 = true → diamondLe c' 3 = true → b' = 2 ∧ c' = 3
    decide
  have hI1 : phi3CEFrame.I 1 := by
    change diamondI 1 = true
    decide
  have hR313 : phi3CEFrame.R 3 1 3 := by
    change diamondR 3 1 3 = true
    decide
  have hR : phi3CEFrame.R 2 1 2 := hwk3i2 3 2 3 1 rfl hI1 hR313 hRMin
  change diamondR 2 1 2 = true at hR
  revert hR
  decide

/-- Carrier of the $6$-element counterexample algebra (`bot < zero < d1, d2 < one < top`) refuting
the left-to-right implication of literal Lemma 2 (`lem:phi3frame`, `main.tex:572-585`). -/
inductive Phi3CE : Type
  | bot
  | zero
  | d1
  | d2
  | one
  | top
  deriving DecidableEq

namespace Phi3CE

/-- Embedding of `Phi3CE` into `Fin 6`. -/
def toFin : Phi3CE → Fin 6
  | .bot => 0
  | .zero => 1
  | .d1 => 2
  | .d2 => 3
  | .one => 4
  | .top => 5

/-- Projection from `Fin 6` onto `Phi3CE`. -/
def ofFin : Fin 6 → Phi3CE
  | 0 => .bot
  | 1 => .zero
  | 2 => .d1
  | 3 => .d2
  | 4 => .one
  | 5 => .top

instance : Fintype Phi3CE :=
  Fintype.ofEquiv (Fin 6)
    { toFun := ofFin
      invFun := toFin
      left_inv x := by fin_cases x <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Boolean order relation on `Phi3CE` (`bot < zero < d1, d2 < one < top`). -/
def leBool : Phi3CE → Phi3CE → Bool
  | bot, _ => true
  | _, top => true
  | zero, zero | zero, d1 | zero, d2 | zero, one => true
  | d1, d1 | d1, one => true
  | d2, d2 | d2, one => true
  | one, one => true
  | _, _ => false

/-- Binary meet on `Phi3CE`. -/
def infOp : Phi3CE → Phi3CE → Phi3CE
  | bot, _ | _, bot => bot
  | top, x | x, top => x
  | one, x | x, one => x
  | zero, _ | _, zero => zero
  | d1, d1 => d1
  | d2, d2 => d2
  | d1, d2 | d2, d1 => zero

/-- Binary join on `Phi3CE`. -/
def supOp : Phi3CE → Phi3CE → Phi3CE
  | top, _ | _, top => top
  | bot, x | x, bot => x
  | zero, x | x, zero => x
  | one, _ | _, one => one
  | d1, d1 => d1
  | d2, d2 => d2
  | d1, d2 | d2, d1 => one

/-- Cyclic involution on `Phi3CE`. -/
def tildeOp : Phi3CE → Phi3CE
  | bot => top
  | top => bot
  | zero => one
  | one => zero
  | d1 => d2
  | d2 => d1

/-- Magma composition on `Phi3CE`. -/
def mulOp : Phi3CE → Phi3CE → Phi3CE
  | bot, _ | _, bot => bot
  | one, x | x, one => x
  | zero, zero => bot
  | zero, d1 | d1, zero => zero
  | zero, d2 | d2, zero => zero
  | d1, d1 => d1
  | d2, d2 => d2
  | d1, d2 | d2, d1 => zero
  | zero, top | top, zero => one
  | d1, top | top, d1 => top
  | d2, top | top, d2 => top
  | top, top => top

instance : DistribLattice Phi3CE where
  le a b := leBool a b = true
  lt a b := leBool a b = true ∧ ¬(leBool b a = true)
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by decide
  inf := infOp
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  sup := supOp
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  le_sup_inf := by decide

instance : DecidableRel (· ≤ · : Phi3CE → Phi3CE → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leBool a b = true))

instance : BoundedOrder Phi3CE where
  top := top
  bot := bot
  le_top := by decide
  bot_le := by decide

instance : Mul Phi3CE where
  mul := mulOp

instance : One Phi3CE where
  one := one

instance : HasTilde Phi3CE where
  tilde := tildeOp

instance : CyclicInvolutiveUnitalDLatticeMagma Phi3CE where
  sup_mul_sup := by decide
  mul_bot := by decide
  bot_mul := by decide
  mul_one := by decide
  one_mul := by decide
  tilde_tilde := by decide
  tilde_inf := by decide

end Phi3CE

/-- The $6$-element algebra `Phi3CE` satisfies all axioms of literal $\Phi_3$. -/
theorem phi3CE_satisfiesPhi3 : SatisfiesPhi3 Phi3CE := by
  rw [satisfiesPhi3_iff, satisfiesPhi2_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

private def phi3CEPrimeFilter (a : Phi3CE) (hPrime : ∀ x y : Phi3CE, a ≤ x ⊔ y → a ≤ x ∨ a ≤ y)
    (hne : a ≠ Phi3CE.bot) : PrimeFilterCarrier Phi3CE :=
  let F : Order.PFilter Phi3CE := Order.PFilter.principal a
  let I : Order.Ideal Phi3CE :=
    { carrier := {x : Phi3CE | ¬(a ≤ x)}
      lower' := fun _ _ hxy hy hax ↦ hy (hax.trans hxy)
      nonempty' := ⟨Phi3CE.bot, fun hab ↦ hne (le_bot_iff.mp hab)⟩
      directed' := fun x hx y hy ↦
        ⟨x ⊔ y, fun hxy ↦ (hPrime x y hxy).elim hx hy, le_sup_left, le_sup_right⟩ }
  let pair : Order.Ideal.PrimePair Phi3CE :=
    { I := I
      F := F
      isCompl_I_F := by
        have hc : (I : Set Phi3CE)ᶜ = (F : Set Phi3CE) := by
          ext x
          exact not_not
        rw [← hc]
        exact isCompl_compl }
  ⟨F, pair.F_isPrime⟩

private theorem mem_phi3CEPrimeFilter_iff {a : Phi3CE}
    {hPrime : ∀ x y : Phi3CE, a ≤ x ⊔ y → a ≤ x ∨ a ≤ y} {hne : a ≠ Phi3CE.bot} (x : Phi3CE) :
    x ∈ phi3CEPrimeFilter a hPrime hne ↔ a ≤ x :=
  Order.PFilter.mem_principal

/-- `primeFilterFrame Phi3CE` violates condition `wk3i2` of `SatisfiesPhi3Frame`. -/
theorem phi3CE_not_satisfiesPhi3Frame : ¬SatisfiesPhi3Frame (primeFilterFrame Phi3CE) := by
  intro hFrame
  have ⟨_, _, _, _, hwk3i2, _⟩ := (satisfiesPhi3Frame_iff (primeFilterFrame Phi3CE)).mp hFrame
  let U := phi3CEPrimeFilter Phi3CE.top (by decide) (by decide)
  let V := phi3CEPrimeFilter Phi3CE.d2 (by decide) (by decide)
  let W := phi3CEPrimeFilter Phi3CE.top (by decide) (by decide)
  let D := phi3CEPrimeFilter Phi3CE.d1 (by decide) (by decide)
  have hhatD : D = (primeFilterFrame Phi3CE).hat D := by
    ext x
    change x ∈ D ↔ x ∈ D.hat
    rw [PrimeFilterCarrier.mem_hat, mem_phi3CEPrimeFilter_iff, mem_phi3CEPrimeFilter_iff]
    revert x
    decide
  have hID : (primeFilterFrame Phi3CE).I D := by
    change (1 : Phi3CE) ∈ D
    rw [mem_phi3CEPrimeFilter_iff]
    decide
  have hRUDU : (primeFilterFrame Phi3CE).R U D U := by
    intro x hx y hy
    rw [mem_phi3CEPrimeFilter_iff] at hx hy ⊢
    revert x y
    decide
  have hRUVW : (primeFilterFrame Phi3CE).R U V W := by
    intro x hx y hy
    rw [mem_phi3CEPrimeFilter_iff] at hx hy ⊢
    revert x y
    decide
  have hRMin : (primeFilterFrame Phi3CE).RMin U V W := by
    refine (RelevanceFrame.rMin_iff (primeFilterFrame Phi3CE) U V W).mpr
      ⟨hRUVW, fun V' W' hR' hV'V hW'W ↦ ⟨?_, ?_⟩⟩
    · ext x
      refine ⟨fun hxV' ↦ ?_, fun hxV ↦ hV'V hxV⟩
      rw [mem_phi3CEPrimeFilter_iff]
      by_contra hnot
      have hzeroV' : Phi3CE.zero ∈ V' := by
        have hinf : x ⊓ Phi3CE.d2 ∈ V' :=
          V'.inf_mem hxV' (hV'V ((mem_phi3CEPrimeFilter_iff Phi3CE.d2).mpr le_rfl))
        have hle : x ⊓ Phi3CE.d2 ≤ Phi3CE.zero :=
          (by decide : ∀ z : Phi3CE, ¬(Phi3CE.d2 ≤ z) → z ⊓ Phi3CE.d2 ≤ Phi3CE.zero) x hnot
        exact V'.mem_of_le hle hinf
      have htopW' : Phi3CE.top ∈ W' := hW'W ((mem_phi3CEPrimeFilter_iff Phi3CE.top).mpr le_rfl)
      have honeU : Phi3CE.zero * Phi3CE.top ∈ U := hR' Phi3CE.zero hzeroV' Phi3CE.top htopW'
      rw [mem_phi3CEPrimeFilter_iff] at honeU
      revert honeU
      decide
    · ext y
      refine ⟨fun hyW' ↦ ?_, fun hyW ↦ hW'W hyW⟩
      rw [mem_phi3CEPrimeFilter_iff]
      by_contra hnot
      have hyOne : y ≤ Phi3CE.one :=
        (by decide : ∀ z : Phi3CE, ¬(Phi3CE.top ≤ z) → z ≤ Phi3CE.one) y hnot
      have honeW' : Phi3CE.one ∈ W' := W'.mem_of_le hyOne hyW'
      have hd2V' : Phi3CE.d2 ∈ V' := hV'V ((mem_phi3CEPrimeFilter_iff Phi3CE.d2).mpr le_rfl)
      have hd2U : Phi3CE.d2 * Phi3CE.one ∈ U := hR' Phi3CE.d2 hd2V' Phi3CE.one honeW'
      rw [mem_phi3CEPrimeFilter_iff] at hd2U
      revert hd2U
      decide
  have hRVDV : (primeFilterFrame Phi3CE).R V D V := hwk3i2 U V W D hhatD hID hRUDU hRMin
  have hmem : Phi3CE.d1 * Phi3CE.d2 ∈ V :=
    hRVDV Phi3CE.d1 ((mem_phi3CEPrimeFilter_iff Phi3CE.d1).mpr le_rfl)
      Phi3CE.d2 ((mem_phi3CEPrimeFilter_iff Phi3CE.d2).mpr le_rfl)
  rw [mem_phi3CEPrimeFilter_iff] at hmem
  revert hmem
  decide

/-- Corollary: `Phi3CE` does not belong to $\mathsf{wkRA}_3$. -/
theorem phi3CE_not_inWkRA_three : ¬InWkRA 3 Phi3CE :=
  fun h ↦ phi3CE_not_satisfiesPhi3Frame (@inWkRA_three_imp_satisfiesPhi3Frame Phi3CE _ h)

/-- **Disproof of literal Lemma 2** (`lem:phi3frame`, `main.tex:572-585`): $\mathcal{A} \models
\Phi_3$ does not imply $\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$. -/
theorem not_lemma2_phi3_imp_phi3Frame :
    ¬(∀ (A : Type) [CyclicInvolutiveUnitalDLatticeMagma A],
      SatisfiesPhi3 A → SatisfiesPhi3Frame (primeFilterFrame A)) :=
  fun h ↦ phi3CE_not_satisfiesPhi3Frame (h Phi3CE phi3CE_satisfiesPhi3)

end Lemma2Counterexample

/-! ### Counterexample 2: $8$-Element Boolean Non-Associative Relation Algebra `NonSemiAssocB3` -/

section Theorem2Counterexample

/-- Carrier of the $8$-element Boolean non-associative relation algebra with atoms $\{0, 1, 2\}$,
identity $\{0\}$, symmetric atoms $1, 2$ satisfying $1 ; 1 = \{0\}$, $2 ; 2 = \{0\}$, and
$1 ; 2 = 2 ; 1 = \emptyset$, represented as $3$-bit Boolean tuples. -/
@[ext]
structure NonSemiAssocB3 : Type where
  /-- Membership bit for identity atom $0$. -/
  b0 : Bool
  /-- Membership bit for symmetric atom $1$. -/
  b1 : Bool
  /-- Membership bit for symmetric atom $2$. -/
  b2 : Bool
  deriving DecidableEq

namespace NonSemiAssocB3

instance : Fintype NonSemiAssocB3 :=
  Fintype.ofEquiv (Bool × Bool × Bool)
    { toFun p := ⟨p.1, p.2.1, p.2.2⟩
      invFun a := (a.b0, a.b1, a.b2)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Boolean componentwise inclusion on `NonSemiAssocB3`. -/
def leBool (a b : NonSemiAssocB3) : Bool :=
  (!a.b0 || b.b0) && (!a.b1 || b.b1) && (!a.b2 || b.b2)

/-- Extract bit `i : Fin 3` of an element of `NonSemiAssocB3`. -/
def bit (i : Fin 3) (a : NonSemiAssocB3) : Bool :=
  match i with
  | 0 => a.b0
  | 1 => a.b1
  | 2 => a.b2

/-- Singleton atom element `atom i` in `NonSemiAssocB3`. -/
def atom (i : Fin 3) : NonSemiAssocB3 :=
  match i with
  | 0 => ⟨true, false, false⟩
  | 1 => ⟨false, true, false⟩
  | 2 => ⟨false, false, true⟩

instance : LE NonSemiAssocB3 where
  le a b := leBool a b = true

instance : DecidableRel (· ≤ · : NonSemiAssocB3 → NonSemiAssocB3 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leBool a b = true))

instance : DistribLattice NonSemiAssocB3 where
  lt a b := leBool a b = true ∧ ¬(leBool b a = true)
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by decide
  inf a b := ⟨a.b0 && b.b0, a.b1 && b.b1, a.b2 && b.b2⟩
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  sup a b := ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2⟩
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  le_sup_inf := by decide

instance : BoundedOrder NonSemiAssocB3 where
  top := ⟨true, true, true⟩
  bot := ⟨false, false, false⟩
  le_top := by decide
  bot_le := by decide

instance : Mul NonSemiAssocB3 where
  mul a b :=
    ⟨(a.b0 && b.b0) || (a.b1 && b.b1) || (a.b2 && b.b2),
      (a.b0 && b.b1) || (a.b1 && b.b0),
      (a.b0 && b.b2) || (a.b2 && b.b0)⟩

instance : One NonSemiAssocB3 where
  one := ⟨true, false, false⟩

instance : HasTilde NonSemiAssocB3 where
  tilde a := ⟨!a.b0, !a.b1, !a.b2⟩

instance : CyclicInvolutiveUnitalDLatticeMagma NonSemiAssocB3 where
  sup_mul_sup := by decide
  mul_bot := by decide
  bot_mul := by decide
  mul_one := by decide
  one_mul := by decide
  tilde_tilde := by decide
  tilde_inf := by decide

end NonSemiAssocB3

/-- `NonSemiAssocB3` satisfies the literal first-order theory $\Phi_3$. -/
theorem nonSemiAssocB3_satisfiesPhi3 : SatisfiesPhi3 NonSemiAssocB3 := by
  rw [satisfiesPhi3_iff, satisfiesPhi2_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- `NonSemiAssocB3` satisfies the sharp equational theory $\Phi_3^{\sharp}$. -/
theorem nonSemiAssocB3_satisfiesPhi3Sharp : SatisfiesPhi3Sharp NonSemiAssocB3 := by
  rw [satisfiesPhi3Sharp_iff]
  have h3 := (satisfiesPhi3_iff NonSemiAssocB3).mp nonSemiAssocB3_satisfiesPhi3
  refine ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, ?_, ?_⟩
  · decide
  · decide

/-- `primeFilterFrame NonSemiAssocB3` satisfies all five frame conditions of
`SatisfiesPhi3Frame`. -/
theorem nonSemiAssocB3_satisfiesPhi3Frame :
    SatisfiesPhi3Frame (primeFilterFrame NonSemiAssocB3) :=
  (satisfiesPhi3Sharp_iff_satisfiesPhi3Frame NonSemiAssocB3).mp nonSemiAssocB3_satisfiesPhi3Sharp

private def b3PrimeFilter (i : Fin 3) : PrimeFilterCarrier NonSemiAssocB3 :=
  let F : Order.PFilter NonSemiAssocB3 := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {s : NonSemiAssocB3 | s.bit i = true})
      ⟨⊤, by fin_cases i <;> decide⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, by fin_cases i <;> revert x y <;> decide,
        inf_le_left, inf_le_right⟩)
      (fun {x y} hxy hx ↦ by fin_cases i <;> revert x y <;> decide)
  let I : Order.Ideal NonSemiAssocB3 :=
    { carrier := {s : NonSemiAssocB3 | s.bit i = false}
      lower' := fun x y hxy hy ↦ by fin_cases i <;> revert x y <;> decide
      nonempty' := ⟨⊥, by fin_cases i <;> decide⟩
      directed' := fun x hx y hy ↦
        ⟨x ⊔ y, by fin_cases i <;> revert x y <;> decide, le_sup_left, le_sup_right⟩ }
  let pair : Order.Ideal.PrimePair NonSemiAssocB3 :=
    { I := I
      F := F
      isCompl_I_F := by
        have hc : (I : Set NonSemiAssocB3)ᶜ = (F : Set NonSemiAssocB3) := by
          ext s
          change ¬(s.bit i = false) ↔ s.bit i = true
          cases s.bit i <;> decide
        rw [← hc]
        exact isCompl_compl }
  ⟨F, pair.F_isPrime⟩

private theorem mem_b3PrimeFilter_iff (i : Fin 3) (s : NonSemiAssocB3) :
    s ∈ b3PrimeFilter i ↔ s.bit i = true :=
  Iff.rfl

private theorem b3_primeFilter_eq_some (U : PrimeFilterCarrier NonSemiAssocB3) :
    ∃ i : Fin 3, U = b3PrimeFilter i := by
  have hTop : NonSemiAssocB3.atom 0 ⊔ (NonSemiAssocB3.atom 1 ⊔ NonSemiAssocB3.atom 2) ∈ U := by
    have heq :
        NonSemiAssocB3.atom 0 ⊔ (NonSemiAssocB3.atom 1 ⊔ NonSemiAssocB3.atom 2) = ⊤ := by
      decide
    rw [heq]
    exact U.top_mem
  have hAtom : ∃ i : Fin 3, NonSemiAssocB3.atom i ∈ U := by
    rcases (U.sup_mem_iff _ _).mp hTop with h0 | h12
    · exact ⟨0, h0⟩
    · rcases (U.sup_mem_iff _ _).mp h12 with h1 | h2
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  obtain ⟨i, hi⟩ := hAtom
  have hBotOf : ∀ s : NonSemiAssocB3, s.bit i = false → NonSemiAssocB3.atom i ⊓ s = ⊥ := by
    fin_cases i <;> decide
  refine ⟨i, PrimeFilterCarrier.ext fun s ↦ ?_⟩
  rw [mem_b3PrimeFilter_iff]
  refine ⟨fun hsU ↦ ?_, fun his ↦ U.mem_of_le (by fin_cases i <;> revert s <;> decide) hi⟩
  cases hbit : s.bit i with
  | true => rfl
  | false => exact False.elim (U.bot_notMem (hBotOf s hbit ▸ U.inf_mem hi hsU))

private theorem b3_I_iff (U : PrimeFilterCarrier NonSemiAssocB3) :
    (primeFilterFrame NonSemiAssocB3).I U ↔ U = b3PrimeFilter 0 := by
  obtain ⟨i, rfl⟩ := b3_primeFilter_eq_some U
  change (1 : NonSemiAssocB3) ∈ b3PrimeFilter i ↔ b3PrimeFilter i = b3PrimeFilter 0
  rw [mem_b3PrimeFilter_iff]
  fin_cases i
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by decide) fun h ↦ by
      have hmem : NonSemiAssocB3.atom 1 ∈ b3PrimeFilter 0 := h ▸ rfl
      rw [mem_b3PrimeFilter_iff] at hmem
      revert hmem
      decide
  · exact iff_of_false (by decide) fun h ↦ by
      have hmem : NonSemiAssocB3.atom 2 ∈ b3PrimeFilter 0 := h ▸ rfl
      rw [mem_b3PrimeFilter_iff] at hmem
      revert hmem
      decide

private theorem b3_rMin_u0_u1_u1 :
    (primeFilterFrame NonSemiAssocB3).RMin
      (b3PrimeFilter 0) (b3PrimeFilter 1) (b3PrimeFilter 1) := by
  refine (RelevanceFrame.rMin_iff (primeFilterFrame NonSemiAssocB3)
    (b3PrimeFilter 0) (b3PrimeFilter 1) (b3PrimeFilter 1)).mpr
      ⟨fun s hs t ht ↦ ?_, fun V W _ hVU hWU ↦ ?_⟩
  · rw [mem_b3PrimeFilter_iff] at hs ht ⊢
    revert s t
    decide
  · obtain ⟨i, rfl⟩ := b3_primeFilter_eq_some V
    obtain ⟨j, rfl⟩ := b3_primeFilter_eq_some W
    have hi : NonSemiAssocB3.atom 1 ∈ b3PrimeFilter i := hVU rfl
    have hj : NonSemiAssocB3.atom 1 ∈ b3PrimeFilter j := hWU rfl
    rw [mem_b3PrimeFilter_iff] at hi hj
    fin_cases i <;> fin_cases j <;> simp_all [NonSemiAssocB3.bit, NonSemiAssocB3.atom]

private theorem b3_not_r_u2_u1 (W : PrimeFilterCarrier NonSemiAssocB3) :
    ¬(primeFilterFrame NonSemiAssocB3).R (b3PrimeFilter 2) (b3PrimeFilter 1) W := by
  obtain ⟨j, rfl⟩ := b3_primeFilter_eq_some W
  intro hR
  have hmem := hR (NonSemiAssocB3.atom 1) rfl (NonSemiAssocB3.atom j)
    ((mem_b3PrimeFilter_iff j (NonSemiAssocB3.atom j)).mpr (by fin_cases j <;> decide))
  rw [mem_b3PrimeFilter_iff] at hmem
  fin_cases j <;> revert hmem <;> decide

/-- `NonSemiAssocB3` does not belong to $\mathsf{wkRA}_3$: $\forall$ wins the $3$-pebble frame
game $G^3(\mathcal{F}(\mathcal{A}))$ by initializing with $U_2$ and playing the witness
$R^{\min}(U_0, U_1, U_1)$ on the $2$-node subnetwork $\{x_0, y_0\}$. -/
theorem nonSemiAssocB3_not_inWkRA_three : ¬InWkRA 3 NonSemiAssocB3 := by
  intro hWin
  obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ :=
    (existsWinsPebbleFrameGame_omega_iff (primeFilterFrame NonSemiAssocB3) 3).mp
      hWin.exists_wins (b3PrimeFilter 2)
  rw [existsWinsPebbleFrameGameInf_iff] at hInf
  obtain ⟨P, hPN₀, hP⟩ := hInf
  obtain ⟨hCons₀, hMove₀⟩ := (pebbleFrameGameStep_iff _ _ _ _).mp (hP N₀ hPN₀)
  have hDiag : N₀.label x₀ x₀ = b3PrimeFilter 0 :=
    (b3_I_iff (N₀.label x₀ x₀)).mp (hCons₀.diag_I x₀)
  classical
  let N' := N₀.subnetwork ({x₀, y₀} : Set N₀.nodes)
  let S : Finset N₀.nodes := {x₀, y₀}
  let e : N'.nodes ≃ S :=
    { toFun z := ⟨z.1, Finset.mem_insert.mpr (by
        rcases z.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mpr h2))⟩
      invFun z := ⟨z.1, by
        rcases Finset.mem_insert.mp z.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mp h2)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let instFin : Fintype N'.nodes := Fintype.ofEquiv S e.symm
  have hBound : WithinPebbleBound 3 N' := by
    rw [show (3 : WithTop ℕ) = ((3 : ℕ) : WithTop ℕ) from rfl, withinPebbleBound_coe_iff]
    refine ⟨instFin, ?_⟩
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact Nat.lt_succ_of_le Finset.card_le_two
  let x' : N'.nodes := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
  let y' : N'.nodes := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
  have hRMin' :
      (primeFilterFrame NonSemiAssocB3).RMin (N'.label x' x')
        (b3PrimeFilter 1) (b3PrimeFilter 1) := by
    change (primeFilterFrame NonSemiAssocB3).RMin (N₀.label x₀ x₀)
      (b3PrimeFilter 1) (b3PrimeFilter 1)
    rw [hDiag]
    exact b3_rMin_u0_u1_u1
  obtain ⟨M₁, f₁, z, hxz, _, hPM₁⟩ :=
    hMove₀ N' (N₀.subnetworkHom {x₀, y₀}) hBound x' x' (b3PrimeFilter 1) (b3PrimeFilter 1) hRMin'
  obtain ⟨hCons₁, _⟩ := (pebbleFrameGameStep_iff _ _ _ _).mp (hP M₁ hPM₁)
  have hxy₁ : M₁.label (f₁ x') (f₁ y') = b3PrimeFilter 2 := by
    rw [← f₁.map_label x' y']
    exact hLabel
  have htri := hCons₁.tri_R (f₁ x') (f₁ y') z
  rw [hxy₁, hxz] at htri
  exact b3_not_r_u2_u1 (M₁.label z (f₁ y')) htri

/-- **Disproof of Theorem 2** (`theo:wk2`, `main.tex:601-603`): $\mathcal{A} \models \Phi_3$
does not axiomatise $\mathsf{wkRA}_3$. -/
theorem not_theorem2_phi3_axiomatises_wkRA3 :
    ¬(∀ (A : Type) [CyclicInvolutiveUnitalDLatticeMagma A],
      SatisfiesPhi3 A ↔ InWkRA 3 A) :=
  fun h ↦ nonSemiAssocB3_not_inWkRA_three ((h NonSemiAssocB3).mp nonSemiAssocB3_satisfiesPhi3)

/-- **Disproof of Theorem 2 frame completeness** (`theo:wk2`, `main.tex:601-603`): satisfying
all five frame conditions of `SatisfiesPhi3Frame` on `primeFilterFrame A` does not imply
`InWkRA 3 A`. -/
theorem not_theorem2_phi3Frame_imp_wkRA3 :
    ¬(∀ (A : Type) [CyclicInvolutiveUnitalDLatticeMagma A],
      SatisfiesPhi3Frame (primeFilterFrame A) → InWkRA 3 A) :=
  fun h ↦ nonSemiAssocB3_not_inWkRA_three (h NonSemiAssocB3 nonSemiAssocB3_satisfiesPhi3Frame)

/-! ### Literal $|N'| \le k$ Pebble Bound Counterexample (`main.tex:480`) -/

/-- Literal cardinality bound $|N'| \le k$ (`main.tex:480`) in place of the corrected strict bound
$|N'| < k$. -/
def WithinPebbleBoundLiteral {F : Type*} {ℱ : RelevanceFrame F}
    (k : ℕ) (N' : FrameNetwork ℱ) : Prop :=
  ∃ (_ : Fintype N'.nodes), Fintype.card N'.nodes ≤ k

/-- Definitional characterization of `WithinPebbleBoundLiteral`. -/
theorem withinPebbleBoundLiteral_iff {F : Type*} {ℱ : RelevanceFrame F}
    (k : ℕ) (N' : FrameNetwork ℱ) :
    WithinPebbleBoundLiteral k N' ↔ ∃ (_ : Fintype N'.nodes), Fintype.card N'.nodes ≤ k :=
  Iff.rfl

/-- Single-step condition for $\exists$ under the literal $|N'| \le k$ subnetwork bound. -/
def PebbleFrameGameStepLiteral {F : Type*} (ℱ : RelevanceFrame F) (k : ℕ)
    (P : FrameNetwork ℱ → Prop) (M : FrameNetwork ℱ) : Prop :=
  M.IsConsistent ∧
    ∀ (N' : FrameNetwork ℱ), FrameNetwork.PrenetworkHom N' M →
      WithinPebbleBoundLiteral k N' →
      ∀ (x y : N'.nodes) (a b : F), ℱ.RMin (N'.label x y) a b →
        ∃ (M' : FrameNetwork ℱ) (f : FrameNetwork.PrenetworkHom N' M') (z : M'.nodes),
          M'.label (f x) z = a ∧ M'.label z (f y) = b ∧ P M'

/-- Infinite-round winning predicate for $\exists$ under the literal $|N'| \le k$ bound. -/
def ExistsWinsPebbleFrameGameInfLiteral {F : Type*} (ℱ : RelevanceFrame F) (k : ℕ)
    (N : FrameNetwork ℱ) : Prop :=
  ∃ P : FrameNetwork ℱ → Prop,
    P N ∧ ∀ M : FrameNetwork ℱ, P M → PebbleFrameGameStepLiteral ℱ k P M

/-- Winning strategy predicate for $\exists$ under the literal $|N'| \le k$ bound. -/
def ExistsWinsPebbleFrameGameLiteral {F : Type*} (ℱ : RelevanceFrame F) (k : ℕ) : Prop :=
  ∀ a : F, ∃ (N₀ : FrameNetwork ℱ) (x y : N₀.nodes),
    N₀.label x y = a ∧ ExistsWinsPebbleFrameGameInfLiteral ℱ k N₀

/-- `NonSemiAssocB3` belongs to $\mathsf{wkRA}_2$ (under the corrected bound $|N'| < 2$). -/
theorem nonSemiAssocB3_inWkRA_two : InWkRA 2 NonSemiAssocB3 :=
  (inWkRA_two_iff_satisfiesPhi2 NonSemiAssocB3).mpr nonSemiAssocB3_satisfiesPhi3.toSatisfiesPhi2

/-- Under the literal $|N'| \le 2$ bound (`main.tex:480`), $\exists$ loses on
`primeFilterFrame NonSemiAssocB3` by the same $2$-node subnetwork move as in $G^3$. -/
theorem nonSemiAssocB3_not_existsWins_literal_two :
    ¬ExistsWinsPebbleFrameGameLiteral (primeFilterFrame NonSemiAssocB3) 2 := by
  intro hWin
  obtain ⟨N₀, x₀, y₀, hLabel, P, hPN₀, hP⟩ := hWin (b3PrimeFilter 2)
  obtain ⟨hCons₀, hMove₀⟩ := hP N₀ hPN₀
  have hDiag : N₀.label x₀ x₀ = b3PrimeFilter 0 :=
    (b3_I_iff (N₀.label x₀ x₀)).mp (hCons₀.diag_I x₀)
  classical
  let N' := N₀.subnetwork ({x₀, y₀} : Set N₀.nodes)
  let S : Finset N₀.nodes := {x₀, y₀}
  let e : N'.nodes ≃ S :=
    { toFun z := ⟨z.1, Finset.mem_insert.mpr (by
        rcases z.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mpr h2))⟩
      invFun z := ⟨z.1, by
        rcases Finset.mem_insert.mp z.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mp h2)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let instFin : Fintype N'.nodes := Fintype.ofEquiv S e.symm
  have hBound : WithinPebbleBoundLiteral 2 N' := by
    refine ⟨instFin, ?_⟩
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact Finset.card_le_two
  let x' : N'.nodes := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
  let y' : N'.nodes := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
  have hRMin' :
      (primeFilterFrame NonSemiAssocB3).RMin (N'.label x' x')
        (b3PrimeFilter 1) (b3PrimeFilter 1) := by
    change (primeFilterFrame NonSemiAssocB3).RMin (N₀.label x₀ x₀)
      (b3PrimeFilter 1) (b3PrimeFilter 1)
    rw [hDiag]
    exact b3_rMin_u0_u1_u1
  obtain ⟨M₁, f₁, z, hxz, _, hPM₁⟩ :=
    hMove₀ N' (N₀.subnetworkHom {x₀, y₀}) hBound x' x' (b3PrimeFilter 1) (b3PrimeFilter 1) hRMin'
  obtain ⟨hCons₁, _⟩ := hP M₁ hPM₁
  have hxy₁ : M₁.label (f₁ x') (f₁ y') = b3PrimeFilter 2 := by
    rw [← f₁.map_label x' y']
    exact hLabel
  have htri := hCons₁.tri_R (f₁ x') (f₁ y') z
  rw [hxy₁, hxz] at htri
  exact b3_not_r_u2_u1 (M₁.label z (f₁ y')) htri

end Theorem2Counterexample

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

private theorem primeFilterCarrier_weakeningRel_punit_subsingleton :
    Subsingleton (PrimeFilterCarrier (WeakeningRel PUnit.{1})) := by
  refine ⟨fun U V ↦ PrimeFilterCarrier.ext fun R ↦ ?_⟩
  have hCases : R = ⊥ ∨ R = ⊤ := by
    by_cases hmem : (PUnit.unit, PUnit.unit) ∈ R
    · right
      ext ⟨u, v⟩
      cases u
      cases v
      exact iff_of_true hmem trivial
    · left
      ext ⟨u, v⟩
      cases u
      cases v
      exact iff_of_false hmem False.elim
  rcases hCases with rfl | rfl
  · exact iff_of_false U.bot_notMem V.bot_notMem
  · exact iff_of_true U.top_mem V.top_mem

private theorem primeFilterCarrier_weakeningRel_punit_unique
    (U : PrimeFilterCarrier (WeakeningRel PUnit.{1})) :
    (primeFilterFrame (WeakeningRel PUnit.{1})).I U ∧
      (primeFilterFrame (WeakeningRel PUnit.{1})).hat U = U ∧
      (primeFilterFrame (WeakeningRel PUnit.{1})).R U U U := by
  have h1 : (1 : WeakeningRel PUnit.{1}) = ⊤ := by
    ext ⟨u, v⟩
    cases u
    cases v
    rw [WeakeningRel.mem_carrier, WeakeningRel.mem_carrier, WeakeningRel.mem_one,
      WeakeningRel.mem_top]
    exact iff_of_true le_rfl trivial
  have hI : (primeFilterFrame (WeakeningRel PUnit.{1})).I U := by
    change (1 : WeakeningRel PUnit.{1}) ∈ U
    rw [h1]
    exact U.top_mem
  have hhat : (primeFilterFrame (WeakeningRel PUnit.{1})).hat U = U :=
    @Subsingleton.elim _ primeFilterCarrier_weakeningRel_punit_subsingleton _ _
  have hR : (primeFilterFrame (WeakeningRel PUnit.{1})).R U U U := by
    intro R hRU S hSU
    have hR1 : R = ⊤ := by
      by_contra hne
      have hbot : R = ⊥ := by
        ext ⟨u, v⟩
        cases u
        cases v
        refine ⟨fun h ↦ False.elim (hne ?_), False.elim⟩
        ext ⟨u', v'⟩
        cases u'
        cases v'
        exact iff_of_true h trivial
      exact U.bot_notMem (hbot ▸ hRU)
    have hS1 : S = ⊤ := by
      by_contra hne
      have hbot : S = ⊥ := by
        ext ⟨u, v⟩
        cases u
        cases v
        refine ⟨fun h ↦ False.elim (hne ?_), False.elim⟩
        ext ⟨u', v'⟩
        cases u'
        cases v'
        exact iff_of_true h trivial
      exact U.bot_notMem (hbot ▸ hSU)
    rw [hR1, hS1]
    have hTopMul : (⊤ : WeakeningRel PUnit.{1}) * ⊤ = ⊤ := by
      ext ⟨u, v⟩
      cases u
      cases v
      rw [WeakeningRel.mem_carrier, WeakeningRel.mem_carrier, WeakeningRel.mem_mul,
        WeakeningRel.mem_top]
      exact iff_of_true ⟨PUnit.unit, trivial, trivial⟩ trivial
    rw [hTopMul]
    exact U.top_mem
  exact ⟨hI, hhat, hR⟩

/-- The nontrivial $2$-element concrete algebra `WeakeningRel PUnit` belongs to
$\mathsf{wkRA}_3$. -/
theorem weakeningRel_punit_inWkRA_three : InWkRA 3 (WeakeningRel PUnit.{1}) := by
  let _ := primeFilterCarrier_weakeningRel_punit_subsingleton
  have hConsAll :
      ∀ N : FrameNetwork (primeFilterFrame (WeakeningRel PUnit.{1})), N.IsConsistent := by
    intro N
    rw [FrameNetwork.isConsistent_iff]
    refine ⟨fun x ↦ (primeFilterCarrier_weakeningRel_punit_unique (N.label x x)).1,
      fun x y ↦ Subsingleton.elim _ _,
      fun x y z ↦ ?_⟩
    rw [Subsingleton.elim (N.label x z) (N.label x y),
      Subsingleton.elim (N.label z y) (N.label x y)]
    exact (primeFilterCarrier_weakeningRel_punit_unique (N.label x y)).2.2
  rw [inWkRA_iff, existsWinsPebbleFrameGame_omega_iff]
  intro a
  let N₀ : FrameNetwork (primeFilterFrame (WeakeningRel PUnit.{1})) :=
    { nodes := PUnit.{1}
      label _ _ := a }
  refine ⟨N₀, PUnit.unit, PUnit.unit, rfl,
    (existsWinsPebbleFrameGameInf_iff (primeFilterFrame (WeakeningRel PUnit.{1})) 3 N₀).mpr
      ⟨fun _ ↦ True, trivial, fun M _ ↦ ?_⟩⟩
  rw [pebbleFrameGameStep_iff]
  exact ⟨hConsAll M, fun N' _ _ x y b c _ ↦
    ⟨N', FrameNetwork.PrenetworkHom.id N', x, Subsingleton.elim _ _, Subsingleton.elim _ _,
      trivial⟩⟩

/-- **Non-vacuity witness**: there exists a nontrivial bounded cyclic involutive unital
$d\ell$-magma `A` (namely `WeakeningRel PUnit`) simultaneously satisfying $\Phi_3$,
$\Phi_3^{\sharp}$, `SatisfiesPhi3Frame (primeFilterFrame A)`, and `InWkRA 3 A`. -/
theorem nonvacuity_wkRA3_standing_hypotheses :
    ∃ (A : Type) (_ : CyclicInvolutiveUnitalDLatticeMagma A),
      Nontrivial A ∧
        SatisfiesPhi3 A ∧
        SatisfiesPhi3Sharp A ∧
        SatisfiesPhi3Frame (primeFilterFrame A) ∧
        InWkRA 3 A := by
  have hIn3 : InWkRA 3 (WeakeningRel PUnit.{1}) := weakeningRel_punit_inWkRA_three
  exact ⟨WeakeningRel PUnit.{1}, inferInstance,
    weakeningRel_punit_nontrivial_satisfiesPhi2_inWkRA_two.1,
    inWkRA_three_imp_satisfiesPhi3 (WeakeningRel PUnit.{1}),
    inWkRA_three_imp_satisfiesPhi3Sharp (WeakeningRel PUnit.{1}),
    inWkRA_three_imp_satisfiesPhi3Frame (WeakeningRel PUnit.{1}),
    hIn3⟩

end NonVacuity

end Papers.arxiv_2301_02213
