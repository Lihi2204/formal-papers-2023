module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "HMC real numbers in
   Countable Mathematical Analysis", arXiv:2308.04474 (v1), https://arxiv.org/abs/2308.04474.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Positivity

/-!
# Weak Ordered Fields and HMC Cantorean Real Numbers

This module formalizes the first part of Section 3 of Martin Klazar's *HMC real numbers in
Countable Mathematical Analysis* (`arXiv:2308.04474v1`) under standard Lean axioms. Rather than
forming uncountable equivalence classes of Cauchy sequences, Countable Mathematical Analysis (CMA)
works directly on the type `HMCReal` of `ℕ+`-indexed rational Cauchy sequences equipped with the
closeness equivalence relation `≈` and componentwise ring operations, forming an ordered field
congruent to `≈` (a weak ordered field).

## Main declarations

- `Papers.arxiv_2308_04474.IsOpCongruent`, `Papers.arxiv_2308_04474.IsRelCongruent`:
  congruence of binary operations and binary relations with respect to `eqv`.
- `Papers.arxiv_2308_04474.IsOrderedFieldCongruent`: ordered fields congruent to `eqv`, general
  consequences, and `Papers.arxiv_2308_04474.instIsOrderedFieldCongruentEq`
  (`Papers.arxiv_2308_04474.rat_isOrderedFieldCongruent_eq`).
- `Papers.arxiv_2308_04474.PowerRing`, `Papers.arxiv_2308_04474.powerRingEquivPi`:
  the `ℕ+`-th power commutative ring `R^ℕ+`.
- `Papers.arxiv_2308_04474.IsRationalCauchy`, `Papers.arxiv_2308_04474.HMCReal`,
  `Papers.arxiv_2308_04474.ratCauchySubring`,
  `Papers.arxiv_2308_04474.hmcRealRingEquivSubring`: rational Cauchy sequences and HMC reals.
- `Papers.arxiv_2308_04474.HMCReal.Closeness`, `Papers.arxiv_2308_04474.instSetoidHMCReal`,
  `Papers.arxiv_2308_04474.HMCReal.StrictLt`, `Papers.arxiv_2308_04474.HMCReal.WeakLe`,
  `Papers.arxiv_2308_04474.instPreorderHMCReal`: closeness `≈`, strict `<`, and weak `≤` orders.
- `Papers.arxiv_2308_04474.hmcInvSeq`, `Papers.arxiv_2308_04474.hmcInv`,
  `Papers.arxiv_2308_04474.hmcReal_isOrderedFieldCongruent`,
  `Papers.arxiv_2308_04474.instIsOrderedFieldCongruentHMCReal`: weak inverses and weak ordered
  field structure on `HMCReal`.
- `Papers.arxiv_2308_04474.ratEmbed`, `Papers.arxiv_2308_04474.RationalHMCReals`,
  `Papers.arxiv_2308_04474.ratEmbedOrderRingIso`: rational HMC reals `ℚ_C` and `ℚ ≃+*o ℚ_C`.
- `Papers.arxiv_2308_04474.CantoreanReal`, `Papers.arxiv_2308_04474.HMCReal.toReal`,
  `Papers.arxiv_2308_04474.HMCReal.ofReal`,
  `Papers.arxiv_2308_04474.cantoreanRealOrderRingIso`: Cantorean quotient `C / ~ ≃+*o ℝ`.

## Source correspondence

- Section 3 (`arXiv:2308.04474v1`, lines 220–228): `IsOpCongruent`, `IsRelCongruent`.
- Definition 3.1 (`\label{def_weakOF}`, lines 230–264): `IsOrderedFieldCongruent`,
  `instIsOrderedFieldCongruentEq`, `rat_isOrderedFieldCongruent_eq`.
- Definition 3.2 (`\label{def_HMCreals}`, lines 268–321): `IsRationalCauchy`, `HMCReal`,
  `HMCReal.Closeness`, `HMCReal.closeness_iff_double_index`, `HMCReal.StrictLt`,
  `HMCReal.lt_iff_double_index`, `HMCReal.WeakLe`, `instPreorderHMCReal`.
- Proposition 3.3 (`\label{prop_powerRing}`, lines 323–332): `PowerRing`, `powerRingEquivPi`.
- Theorem 3.4 (`\label{thm_HMCreals}`, lines 336–405): `IsRationalCauchy.exists_abs_le`,
  `ratCauchySubring`, `hmcRealRingEquivSubring`, `hmcInvSeq`, `hmcInv`, `mul_hmcInv_equiv_one`,
  `hmcReal_isOrderedFieldCongruent`.
- Rational HMC reals and Cantorean quotient (lines 292–295, 408–419): `ratEmbed`,
  `RationalHMCReals`, `equiv_iff_eq_on_rationalHMCReals`, `ratEmbedOrderRingIso`,
  `CantoreanReal`, `cantoreanRealOrderRingIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04474

/-! ### Congruence of Binary Operations and Binary Relations -/

/-- A binary operation `op : X → X → X` is congruent to `eqv` if `eqv`-related inputs produce
`eqv`-related outputs in both arguments. -/
def IsOpCongruent {X : Type*} (eqv : X → X → Prop) (op : X → X → X) : Prop :=
  ∀ ⦃a a' b b' : X⦄, eqv a a' → eqv b b' → eqv (op a b) (op a' b')

/-- Definitional unfolding of `IsOpCongruent`. -/
theorem isOpCongruent_def {X : Type*} (eqv : X → X → Prop) (op : X → X → X) :
    IsOpCongruent eqv op = (∀ ⦃a a' b b' : X⦄, eqv a a' → eqv b b' → eqv (op a b) (op a' b')) :=
  rfl

@[simp, grind =] theorem isOpCongruent_iff {X : Type*} {eqv : X → X → Prop} {op : X → X → X} :
    IsOpCongruent eqv op ↔ ∀ ⦃a a' b b' : X⦄, eqv a a' → eqv b b' → eqv (op a b) (op a' b') :=
  Iff.rfl

/-- A binary relation `rel : X → X → Prop` is congruent to `eqv` if replacing both arguments by
`eqv`-related elements preserves truth values. -/
def IsRelCongruent {X : Type*} (eqv : X → X → Prop) (rel : X → X → Prop) : Prop :=
  ∀ ⦃a a' b b' : X⦄, eqv a a' → eqv b b' → (rel a b ↔ rel a' b')

/-- Definitional unfolding of `IsRelCongruent`. -/
theorem isRelCongruent_def {X : Type*} (eqv : X → X → Prop) (rel : X → X → Prop) :
    IsRelCongruent eqv rel =
      (∀ ⦃a a' b b' : X⦄, eqv a a' → eqv b b' → (rel a b ↔ rel a' b')) := rfl

@[simp, grind =] theorem isRelCongruent_iff {X : Type*} {eqv : X → X → Prop} {rel : X → X → Prop} :
    IsRelCongruent eqv rel ↔ ∀ ⦃a a' b b' : X⦄, eqv a a' → eqv b b' → (rel a b ↔ rel a' b') :=
  Iff.rfl

/-! ### Ordered Fields Congruent to an Equivalence Relation -/

/-- A commutative ring `X` with `<` is an ordered field congruent to `eqv` if `eqv` is an
equivalence relation compatible with `+`, `*`, and `<`, `<` is irreflexive, transitive,
translation-invariant, positive-product preserving, and weakly trichotomic up to `eqv`, and every
element not congruent to `0` admits a weak multiplicative inverse modulo `eqv`. -/
class IsOrderedFieldCongruent (X : Type*) [CommRing X] [LT X] (eqv : X → X → Prop) : Prop where
  /-- The relation `eqv` is an equivalence relation on `X`. -/
  equiv_eqv : Equivalence eqv
  /-- Addition on `X` is congruent to `eqv`. -/
  add_congr : IsOpCongruent eqv (· + ·)
  /-- Multiplication on `X` is congruent to `eqv`. -/
  mul_congr : IsOpCongruent eqv (· * ·)
  /-- Strict inequality `<` is irreflexive on `X`. -/
  lt_irrefl : ∀ a : X, ¬ a < a
  /-- Strict inequality `<` is transitive on `X`. -/
  lt_trans : ∀ ⦃a b c : X⦄, a < b → b < c → a < c
  /-- Strict inequality `<` is congruent to `eqv`. -/
  lt_congr : IsRelCongruent eqv (· < ·)
  /-- Adding a constant on the right preserves strict inequality. -/
  add_lt_add_right : ∀ ⦃a b : X⦄ (c : X), a < b → a + c < b + c
  /-- The product of two strictly positive elements is strictly positive. -/
  mul_pos : ∀ ⦃a b : X⦄, (0 : X) < a → (0 : X) < b → (0 : X) < a * b
  /-- Every element not congruent to `0` admits a multiplicative inverse modulo `eqv`. -/
  exists_weak_inv : ∀ ⦃a : X⦄, ¬ eqv a 0 → ∃ b : X, eqv (a * b) 1
  /-- Any two elements of `X` satisfy `a < b`, `b < a`, or `eqv a b`. -/
  weak_trichotomy : ∀ a b : X, a < b ∨ b < a ∨ eqv a b

namespace IsOrderedFieldCongruent

section General

variable {X : Type*} [CommRing X] [LT X]

/-- Negation is congruent to `eqv` in any ordered field congruent to `eqv`. -/
theorem neg_congr {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] ⦃a a' : X⦄
    (ha : eqv a a') : eqv (-a) (-a') := by
  simpa only [neg_one_mul] using mul_congr (equiv_eqv.refl (-1 : X)) ha

/-- Subtraction is congruent to `eqv` in any ordered field congruent to `eqv`. -/
theorem sub_congr {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] :
    IsOpCongruent eqv (· - ·) := fun _ _ _ _ ha hb ↦ by
  simpa only [sub_eq_add_neg] using add_congr ha (neg_congr hb)

/-- Strictly ordered elements cannot be `eqv`-congruent. -/
theorem not_eqv_of_lt {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] ⦃a b : X⦄
    (hab : a < b) : ¬ eqv a b :=
  fun heqv ↦ lt_irrefl eqv b ((lt_congr heqv (equiv_eqv.refl b)).mp hab)

/-- Strict inequality is asymmetric in any ordered field congruent to `eqv`. -/
theorem lt_asymm {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] ⦃a b : X⦄ (hab : a < b) :
    ¬ b < a :=
  fun hba ↦ lt_irrefl eqv a (lt_trans eqv hab hba)

/-- Adding a constant on the left preserves strict inequality. -/
theorem add_lt_add_left {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] ⦃a b : X⦄ (c : X)
    (hab : a < b) : c + a < c + b := by
  simpa only [add_comm c] using add_lt_add_right eqv c hab

/-- Componentwise addition of strict inequalities preserves strict inequality. -/
theorem add_lt_add {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] ⦃a b c d : X⦄
    (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans eqv (add_lt_add_right eqv c hab) (add_lt_add_left (eqv := eqv) b hcd)

/-- Negation reverses strict inequality in any ordered field congruent to `eqv`. -/
theorem neg_lt_neg_iff {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv] {a b : X} :
    -b < -a ↔ a < b := by
  have hstep : ∀ {u v : X}, u < v → -v < -u := fun {u v} huv ↦ by
    have h := add_lt_add_right eqv (-u + -v) huv
    have h1 : u + (-u + -v) = -v := by ring
    have h2 : v + (-u + -v) = -u := by ring
    rwa [h1, h2] at h
  exact ⟨fun h ↦ by simpa only [neg_neg] using hstep h, hstep⟩

/-- Whenever `1` and `0` are not `eqv`-congruent, `0 < 1` holds in `X`. -/
theorem zero_lt_one_of_not_eqv {eqv : X → X → Prop} [IsOrderedFieldCongruent X eqv]
    (h10 : ¬ eqv (1 : X) 0) : (0 : X) < 1 := by
  rcases weak_trichotomy (eqv := eqv) (0 : X) 1 with h01 | h10_lt | h01_eqv
  · exact h01
  · have hneg : (0 : X) < -1 := by
      simpa only [neg_zero] using (neg_lt_neg_iff (eqv := eqv)).mpr h10_lt
    have hone : (0 : X) < 1 := by simpa using mul_pos eqv hneg hneg
    exact False.elim (lt_asymm (eqv := eqv) hone h10_lt)
  · exact False.elim (h10 (equiv_eqv.symm h01_eqv))

end General

end IsOrderedFieldCongruent

/-- Every linearly ordered field is an ordered field congruent to standard equality `Eq`. -/
instance instIsOrderedFieldCongruentEq {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : IsOrderedFieldCongruent F Eq where
  equiv_eqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  add_congr := by intro _ _ _ _ ha hb; rw [ha, hb]
  mul_congr := by intro _ _ _ _ ha hb; rw [ha, hb]
  lt_irrefl := _root_.lt_irrefl
  lt_trans := fun _ _ _ ↦ _root_.lt_trans
  lt_congr := by intro _ _ _ _ ha hb; rw [ha, hb]
  add_lt_add_right := fun _ _ c h ↦ _root_.add_lt_add_left h c
  mul_pos := fun _ _ ↦ _root_.mul_pos
  exists_weak_inv := fun _ ha ↦ ⟨_, mul_inv_cancel₀ ha⟩
  weak_trichotomy a b := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl h)

/-- The field `ℚ` of rational numbers is an ordered field congruent to standard equality `Eq`. -/
theorem rat_isOrderedFieldCongruent_eq : IsOrderedFieldCongruent ℚ Eq := inferInstance

/-! ### The `ℕ+`-th Power Ring `R^ℕ+` -/

/-- The `ℕ+`-th power ring `R^ℕ+` of `ℕ+`-indexed sequences in `R` with componentwise operations. -/
@[ext]
structure PowerRing (R : Type*) where
  /-- Underlying `ℕ+`-indexed sequence in `R`. -/
  seq : ℕ+ → R

namespace PowerRing

section CommRing

variable {R : Type*} [CommRing R]

/-- Componentwise zero sequence in `PowerRing R`. -/
instance instZero : Zero (PowerRing R) := ⟨⟨fun _ ↦ 0⟩⟩
/-- Componentwise identity sequence in `PowerRing R`. -/
instance instOne : One (PowerRing R) := ⟨⟨fun _ ↦ 1⟩⟩
/-- Componentwise addition on `PowerRing R`. -/
instance instAdd : Add (PowerRing R) := ⟨fun a b ↦ ⟨fun n ↦ a.seq n + b.seq n⟩⟩
/-- Componentwise negation on `PowerRing R`. -/
instance instNeg : Neg (PowerRing R) := ⟨fun a ↦ ⟨fun n ↦ -a.seq n⟩⟩
/-- Componentwise subtraction on `PowerRing R`. -/
instance instSub : Sub (PowerRing R) := ⟨fun a b ↦ ⟨fun n ↦ a.seq n - b.seq n⟩⟩
/-- Componentwise multiplication on `PowerRing R`. -/
instance instMul : Mul (PowerRing R) := ⟨fun a b ↦ ⟨fun n ↦ a.seq n * b.seq n⟩⟩
/-- Componentwise natural-number power on `PowerRing R`. -/
instance instPow : Pow (PowerRing R) ℕ := ⟨fun a m ↦ ⟨fun n ↦ a.seq n ^ m⟩⟩
/-- Componentwise natural-number scalar multiplication on `PowerRing R`. -/
instance instSMulNat : SMul ℕ (PowerRing R) := ⟨fun m a ↦ ⟨fun n ↦ m • a.seq n⟩⟩
/-- Componentwise integer scalar multiplication on `PowerRing R`. -/
instance instSMulInt : SMul ℤ (PowerRing R) := ⟨fun z a ↦ ⟨fun n ↦ z • a.seq n⟩⟩
/-- Constant natural-number cast into `PowerRing R`. -/
instance instNatCast : NatCast (PowerRing R) := ⟨fun m ↦ ⟨fun _ ↦ m⟩⟩
/-- Constant integer cast into `PowerRing R`. -/
instance instIntCast : IntCast (PowerRing R) := ⟨fun z ↦ ⟨fun _ ↦ z⟩⟩

@[simp, grind =] theorem zero_seq (n : ℕ+) : (0 : PowerRing R).seq n = 0 := rfl
@[simp, grind =] theorem one_seq (n : ℕ+) : (1 : PowerRing R).seq n = 1 := rfl
@[simp, grind =] theorem add_seq (a b : PowerRing R) (n : ℕ+) :
    (a + b).seq n = a.seq n + b.seq n := rfl
@[simp, grind =] theorem neg_seq (a : PowerRing R) (n : ℕ+) : (-a).seq n = -a.seq n := rfl
@[simp, grind =] theorem sub_seq (a b : PowerRing R) (n : ℕ+) :
    (a - b).seq n = a.seq n - b.seq n := rfl
@[simp, grind =] theorem mul_seq (a b : PowerRing R) (n : ℕ+) :
    (a * b).seq n = a.seq n * b.seq n := rfl
@[simp, grind =] theorem pow_seq (a : PowerRing R) (m : ℕ) (n : ℕ+) :
    (a ^ m).seq n = a.seq n ^ m := rfl
@[simp, grind =] theorem natCast_seq (m : ℕ) (n : ℕ+) : (m : PowerRing R).seq n = m := rfl
@[simp, grind =] theorem intCast_seq (z : ℤ) (n : ℕ+) : (z : PowerRing R).seq n = z := rfl

/-- Componentwise commutative ring structure on `PowerRing R`. -/
instance instCommRing : CommRing (PowerRing R) :=
  Function.Injective.commRing PowerRing.seq (by intro _ _ h; exact PowerRing.ext h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

end CommRing

end PowerRing

/-- Ring isomorphism between `PowerRing R` and the function ring `ℕ+ → R`. -/
def powerRingEquivPi {R : Type*} [CommRing R] : PowerRing R ≃+* (ℕ+ → R) where
  toFun p := p.seq
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem powerRingEquivPi_apply {R : Type*} [CommRing R] (p : PowerRing R) :
    powerRingEquivPi p = p.seq := rfl
@[simp, grind =] theorem powerRingEquivPi_symm_apply {R : Type*} [CommRing R] (f : ℕ+ → R) :
    powerRingEquivPi.symm f = ⟨f⟩ := rfl

/-! ### Rational Cauchy Sequences `C` and HMC Real Numbers -/

private lemma pnat_cast_rat_pos (k : ℕ+) : (0 : ℚ) < (k : ℚ) := by exact_mod_cast k.pos
private lemma pnat_cast_rat_ne_zero (k : ℕ+) : (k : ℚ) ≠ 0 := (pnat_cast_rat_pos k).ne'
private lemma pnat_one_div_pos (k : ℕ+) : (0 : ℚ) < 1 / (k : ℚ) :=
  one_div_pos.mpr (pnat_cast_rat_pos k)

private lemma pnat_cast_mul_rat (a b : ℕ+) : ((a * b : ℕ+) : ℚ) = (a : ℚ) * (b : ℚ) := by
  change ((a.val * b.val : ℕ) : ℚ) = (a.val : ℚ) * (b.val : ℚ); push_cast; rfl

private lemma pnat_two_mul_one_div_add (k : ℕ+) :
    1 / ((2 * k : ℕ+) : ℚ) + 1 / ((2 * k : ℕ+) : ℚ) = 1 / (k : ℚ) := by
  have hk := pnat_cast_rat_ne_zero k
  rw [pnat_cast_mul_rat]; change 1 / (2 * (k : ℚ)) + 1 / (2 * (k : ℚ)) = 1 / (k : ℚ)
  field_simp; ring

private lemma pnat_four_mul_one_div_add (k : ℕ+) :
    1 / ((4 * k : ℕ+) : ℚ) + 1 / ((4 * k : ℕ+) : ℚ) + 1 / ((2 * k : ℕ+) : ℚ) = 1 / (k : ℚ) := by
  have hk := pnat_cast_rat_ne_zero k
  rw [pnat_cast_mul_rat, pnat_cast_mul_rat]
  change 1 / (4 * (k : ℚ)) + 1 / (4 * (k : ℚ)) + 1 / (2 * (k : ℚ)) = 1 / (k : ℚ)
  field_simp; ring

private lemma rat_mul_sub_bound {a₁ a₂ b₁ b₂ : ℚ} {l k : ℕ+}
    (ha : |a₁| ≤ (l : ℚ)) (hb : |b₂| ≤ (l : ℚ))
    (hda : |a₁ - a₂| ≤ 1 / ((2 * l * k : ℕ+) : ℚ))
    (hdb : |b₁ - b₂| ≤ 1 / ((2 * l * k : ℕ+) : ℚ)) :
    |a₁ * b₁ - a₂ * b₂| ≤ 1 / (k : ℚ) := by
  have hsplit : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  have hl_ne := pnat_cast_rat_ne_zero l
  have hk_ne := pnat_cast_rat_ne_zero k
  have hcast : ((2 * l * k : ℕ+) : ℚ) = 2 * (l : ℚ) * (k : ℚ) := by
    rw [pnat_cast_mul_rat, pnat_cast_mul_rat]; rfl
  calc
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := hsplit ▸ abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ (l : ℚ) * (1 / ((2 * l * k : ℕ+) : ℚ)) +
          (1 / ((2 * l * k : ℕ+) : ℚ)) * (l : ℚ) := by gcongr
    _ = 1 / (k : ℚ) := by rw [hcast]; field_simp; ring

/-- A sequence `a : ℕ+ → ℚ` is a rational Cauchy sequence if for every `k : ℕ+` there exists an
index `n₀ : ℕ+` such that `|a m - a n| ≤ 1 / k` whenever `m ≥ n₀` and `n ≥ n₀`. -/
def IsRationalCauchy (a : ℕ+ → ℚ) : Prop :=
  ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ m ≥ n₀, ∀ n ≥ n₀, |a m - a n| ≤ 1 / (k : ℚ)

/-- Definitional unfolding of `IsRationalCauchy`. -/
theorem isRationalCauchy_def (a : ℕ+ → ℚ) :
    IsRationalCauchy a = (∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ m ≥ n₀, ∀ n ≥ n₀, |a m - a n| ≤ 1 / (k : ℚ)) :=
  rfl

@[simp, grind =] theorem isRationalCauchy_iff {a : ℕ+ → ℚ} :
    IsRationalCauchy a ↔ ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ m ≥ n₀, ∀ n ≥ n₀, |a m - a n| ≤ 1 / (k : ℚ) :=
  Iff.rfl

/-- Every constant rational sequence is a rational Cauchy sequence. -/
theorem isRationalCauchy_const (q : ℚ) : IsRationalCauchy (fun _ ↦ q) :=
  fun k ↦ ⟨1, fun _ _ _ _ ↦ by simp only [sub_self, abs_zero]; exact (pnat_one_div_pos k).le⟩

/-- Every rational Cauchy sequence is uniformly bounded in absolute value by some `l : ℕ+`. -/
theorem IsRationalCauchy.exists_abs_le {a : ℕ+ → ℚ} (ha : IsRationalCauchy a) :
    ∃ l : ℕ+, ∀ n : ℕ+, |a n| ≤ (l : ℚ) := by
  obtain ⟨n₀, hn₀⟩ := ha 1
  let M : ℚ := 1 + |a n₀| + ∑ i : Fin n₀.val, |a ⟨i.val + 1, Nat.succ_pos i.val⟩|
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n ↦ ?_⟩
  have hMn : |a n| ≤ M := by
    by_cases hge : n₀ ≤ n
    · have hdiff : |a n - a n₀| ≤ 1 := by simpa using hn₀ n hge n₀ le_rfl
      have htri : |a n| ≤ |a n - a n₀| + |a n₀| := by
        simpa only [sub_add_cancel] using abs_add_le (a n - a n₀) (a n₀)
      have hsum : (0 : ℚ) ≤ ∑ i : Fin n₀.val, |a ⟨i.val + 1, Nat.succ_pos i.val⟩| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg (a ⟨i.val + 1, Nat.succ_pos i.val⟩)
      linarith
    · have hlt : n.val < n₀.val := not_le.mp hge
      let idx : Fin n₀.val := ⟨n.val - 1, by have := n.pos; omega⟩
      have hidx : (⟨idx.val + 1, Nat.succ_pos idx.val⟩ : ℕ+) = n := by
        ext; exact Nat.sub_add_cancel n.pos
      have hmem : |a n| ≤ ∑ i : Fin n₀.val, |a ⟨i.val + 1, Nat.succ_pos i.val⟩| := by
        rw [← hidx]
        exact Finset.single_le_sum
          (fun i _ ↦ abs_nonneg (a ⟨i.val + 1, Nat.succ_pos i.val⟩)) (Finset.mem_univ idx)
      have h0 : (0 : ℚ) ≤ 1 + |a n₀| := by positivity
      linarith
  have hcast : (N : ℚ) ≤ ((⟨N + 1, Nat.succ_pos N⟩ : ℕ+) : ℚ) := by
    change (N : ℚ) ≤ ((N + 1 : ℕ) : ℚ); push_cast; linarith
  exact hMn.trans (hN.trans hcast)

private lemma isRationalCauchy_neg {a : ℕ+ → ℚ} (ha : IsRationalCauchy a) :
    IsRationalCauchy (fun n ↦ -a n) := fun k ↦ by
  obtain ⟨n₀, hn₀⟩ := ha k
  refine ⟨n₀, fun m hm n hn ↦ ?_⟩
  have heq : |-a m - -a n| = |a m - a n| := by rw [← abs_neg]; ring_nf
  exact heq ▸ hn₀ m hm n hn

private lemma isRationalCauchy_add {a b : ℕ+ → ℚ} (ha : IsRationalCauchy a)
    (hb : IsRationalCauchy b) : IsRationalCauchy (fun n ↦ a n + b n) := fun k ↦ by
  obtain ⟨n₁, hn₁⟩ := ha (2 * k)
  obtain ⟨n₂, hn₂⟩ := hb (2 * k)
  refine ⟨max n₁ n₂, fun m hm n hn ↦ ?_⟩
  have hma := hn₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hmb := hn₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hsplit : a m + b m - (a n + b n) = (a m - a n) + (b m - b n) := by ring
  exact (hsplit ▸ abs_add_le _ _).trans
    ((add_le_add hma hmb).trans_eq (pnat_two_mul_one_div_add k))

private lemma isRationalCauchy_mul {a b : ℕ+ → ℚ} (ha : IsRationalCauchy a)
    (hb : IsRationalCauchy b) : IsRationalCauchy (fun n ↦ a n * b n) := by
  obtain ⟨l₁, hl₁⟩ := ha.exists_abs_le
  obtain ⟨l₂, hl₂⟩ := hb.exists_abs_le
  let l : ℕ+ := max l₁ l₂
  intro k
  obtain ⟨n₁, hn₁⟩ := ha (2 * l * k)
  obtain ⟨n₂, hn₂⟩ := hb (2 * l * k)
  refine ⟨max n₁ n₂, fun m hm n hn ↦ rat_mul_sub_bound
    ((hl₁ m).trans (by exact_mod_cast le_max_left l₁ l₂))
    ((hl₂ n).trans (by exact_mod_cast le_max_right l₁ l₂))
    (hn₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn))
    (hn₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn))⟩

/-- The subring `{p : PowerRing ℚ | IsRationalCauchy p.seq}` of rational Cauchy sequences inside
`PowerRing ℚ`. -/
def ratCauchySubring : Subring (PowerRing ℚ) where
  carrier := {p | IsRationalCauchy p.seq}
  mul_mem' {a b} ha hb := by exact isRationalCauchy_mul ha hb
  one_mem' := by exact isRationalCauchy_const 1
  add_mem' {a b} ha hb := by exact isRationalCauchy_add ha hb
  zero_mem' := by exact isRationalCauchy_const 0
  neg_mem' {a} ha := by exact isRationalCauchy_neg ha

/-- An HMC real number in Countable Mathematical Analysis is directly an `ℕ+`-indexed rational
Cauchy sequence. -/
@[ext]
structure HMCReal where
  /-- Underlying `ℕ+`-indexed rational sequence `(a_n)`. -/
  seq : ℕ+ → ℚ
  /-- Proof that `seq` satisfies the rational Cauchy modulus condition. -/
  isCauchy : IsRationalCauchy seq

namespace HMCReal

/-- Zero HMC real `0_C = (0, 0, …)`. -/
instance instZero : Zero HMCReal := ⟨⟨fun _ ↦ 0, by exact isRationalCauchy_const 0⟩⟩
/-- Unit HMC real `1_C = (1, 1, …)`. -/
instance instOne : One HMCReal := ⟨⟨fun _ ↦ 1, by exact isRationalCauchy_const 1⟩⟩
/-- Componentwise addition of HMC reals. -/
instance instAdd : Add HMCReal :=
  ⟨fun a b ↦ ⟨fun n ↦ a.seq n + b.seq n, by exact isRationalCauchy_add a.isCauchy b.isCauchy⟩⟩
/-- Componentwise negation of HMC reals. -/
instance instNeg : Neg HMCReal :=
  ⟨fun a ↦ ⟨fun n ↦ -a.seq n, by exact isRationalCauchy_neg a.isCauchy⟩⟩
/-- Componentwise subtraction of HMC reals. -/
instance instSub : Sub HMCReal :=
  ⟨fun a b ↦ ⟨fun n ↦ a.seq n - b.seq n, by
    simpa only [sub_eq_add_neg] using
      isRationalCauchy_add a.isCauchy (isRationalCauchy_neg b.isCauchy)⟩⟩
/-- Componentwise multiplication of HMC reals. -/
instance instMul : Mul HMCReal :=
  ⟨fun a b ↦ ⟨fun n ↦ a.seq n * b.seq n, by exact isRationalCauchy_mul a.isCauchy b.isCauchy⟩⟩

private lemma isRationalCauchy_pow (a : HMCReal) : ∀ m : ℕ, IsRationalCauchy (fun n ↦ a.seq n ^ m)
  | 0 => by simpa only [pow_zero] using isRationalCauchy_const 1
  | m + 1 => by
      simpa only [pow_succ] using isRationalCauchy_mul (isRationalCauchy_pow a m) a.isCauchy

/-- Componentwise natural-number power of HMC reals. -/
instance instPowNat : Pow HMCReal ℕ :=
  ⟨fun a m ↦ ⟨fun n ↦ a.seq n ^ m, by exact isRationalCauchy_pow a m⟩⟩
/-- Componentwise natural-number scalar multiplication on HMC reals. -/
instance instSMulNat : SMul ℕ HMCReal :=
  ⟨fun m a ↦ ⟨fun n ↦ m • a.seq n, by
    simpa only [nsmul_eq_mul] using isRationalCauchy_mul (isRationalCauchy_const m) a.isCauchy⟩⟩
/-- Componentwise integer scalar multiplication on HMC reals. -/
instance instSMulInt : SMul ℤ HMCReal :=
  ⟨fun z a ↦ ⟨fun n ↦ z • a.seq n, by
    simpa only [zsmul_eq_mul] using isRationalCauchy_mul (isRationalCauchy_const z) a.isCauchy⟩⟩
/-- Constant natural-number cast into HMC reals. -/
instance instNatCast : NatCast HMCReal := ⟨fun m ↦ ⟨fun _ ↦ m, by exact isRationalCauchy_const m⟩⟩
/-- Constant integer cast into HMC reals. -/
instance instIntCast : IntCast HMCReal := ⟨fun z ↦ ⟨fun _ ↦ z, by exact isRationalCauchy_const z⟩⟩

@[simp, grind =] theorem zero_seq (n : ℕ+) : (0 : HMCReal).seq n = 0 := rfl
@[simp, grind =] theorem one_seq (n : ℕ+) : (1 : HMCReal).seq n = 1 := rfl
@[simp, grind =] theorem add_seq (a b : HMCReal) (n : ℕ+) : (a + b).seq n = a.seq n + b.seq n := rfl
@[simp, grind =] theorem neg_seq (a : HMCReal) (n : ℕ+) : (-a).seq n = -a.seq n := rfl
@[simp, grind =] theorem sub_seq (a b : HMCReal) (n : ℕ+) : (a - b).seq n = a.seq n - b.seq n := rfl
@[simp, grind =] theorem mul_seq (a b : HMCReal) (n : ℕ+) : (a * b).seq n = a.seq n * b.seq n := rfl
@[simp, grind =] theorem pow_seq (a : HMCReal) (m : ℕ) (n : ℕ+) :
    (a ^ m).seq n = a.seq n ^ m := rfl
@[simp, grind =] theorem natCast_seq (m : ℕ) (n : ℕ+) : (m : HMCReal).seq n = (m : ℚ) := rfl
@[simp, grind =] theorem intCast_seq (z : ℤ) (n : ℕ+) : (z : HMCReal).seq n = (z : ℚ) := rfl

/-- Commutative ring structure on `HMCReal` with componentwise operations. -/
instance instCommRing : CommRing HMCReal :=
  Function.Injective.commRing HMCReal.seq (by intro _ _ h; exact HMCReal.ext h) rfl rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

end HMCReal

/-- Ring isomorphism identifying `HMCReal` with `ratCauchySubring` inside `PowerRing ℚ`. -/
def hmcRealRingEquivSubring : HMCReal ≃+* ratCauchySubring where
  toFun a := ⟨⟨a.seq⟩, a.isCauchy⟩
  invFun p := ⟨p.1.seq, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem hmcRealRingEquivSubring_apply_seq (a : HMCReal) :
    (hmcRealRingEquivSubring a).1.seq = a.seq := rfl
@[simp, grind =] theorem hmcRealRingEquivSubring_symm_apply_seq (p : ratCauchySubring) :
    (hmcRealRingEquivSubring.symm p).seq = p.1.seq := rfl

/-! ### Closeness Equivalence Relation and Preorder on `HMCReal` -/

namespace HMCReal

/-- Two HMC reals `a` and `b` are close (`Closeness a b`) if for every `k : ℕ+` there exists
`n₀ : ℕ+` such that `|a.seq n - b.seq n| ≤ 1 / k` for all `n ≥ n₀`. -/
def Closeness (a b : HMCReal) : Prop :=
  ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀, |a.seq n - b.seq n| ≤ 1 / (k : ℚ)

/-- Definitional unfolding of `HMCReal.Closeness`. -/
theorem closeness_def (a b : HMCReal) :
    Closeness a b = (∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀, |a.seq n - b.seq n| ≤ 1 / (k : ℚ)) := rfl

/-- Single-index closeness `|a.seq n - b.seq n| ≤ 1 / k` is equivalent to the double-index
condition `|a.seq m - b.seq n| ≤ 1 / k` for `m, n ≥ n₀`. -/
theorem closeness_iff_double_index {a b : HMCReal} :
    Closeness a b ↔ ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ m ≥ n₀, ∀ n ≥ n₀, |a.seq m - b.seq n| ≤ 1 / (k : ℚ) := by
  refine ⟨fun hab k ↦ ?_, fun h k ↦ let ⟨n₀, hn₀⟩ := h k; ⟨n₀, fun n hn ↦ hn₀ n hn n hn⟩⟩
  obtain ⟨n₁, hn₁⟩ := a.isCauchy (2 * k)
  obtain ⟨n₂, hn₂⟩ := hab (2 * k)
  refine ⟨max n₁ n₂, fun m hm n hn ↦ ?_⟩
  have h1 := hn₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have h2 := hn₂ n (le_trans (le_max_right _ _) hn)
  have hsplit : a.seq m - b.seq n = (a.seq m - a.seq n) + (a.seq n - b.seq n) := by ring
  exact (hsplit ▸ abs_add_le _ _).trans
    ((add_le_add h1 h2).trans_eq (pnat_two_mul_one_div_add k))

/-- `HMCReal.Closeness` is an equivalence relation on `HMCReal`. -/
theorem equivalence_closeness : Equivalence Closeness where
  refl _ k := ⟨1, fun _ _ ↦ by simp only [sub_self, abs_zero]; exact (pnat_one_div_pos k).le⟩
  symm hab k := let ⟨n₀, hn₀⟩ := hab k; ⟨n₀, fun n hn ↦ by rw [abs_sub_comm]; exact hn₀ n hn⟩
  trans {a b c} hab hbc k := by
    obtain ⟨n₁, hn₁⟩ := hab (2 * k)
    obtain ⟨n₂, hn₂⟩ := hbc (2 * k)
    refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
    have h1 := hn₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hn₂ n (le_trans (le_max_right _ _) hn)
    have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by ring
    exact (hsplit ▸ abs_add_le _ _).trans
      ((add_le_add h1 h2).trans_eq (pnat_two_mul_one_div_add k))

end HMCReal

/-- Setoid structure on `HMCReal` induced by `HMCReal.Closeness`. -/
instance instSetoidHMCReal : Setoid HMCReal :=
  ⟨HMCReal.Closeness, HMCReal.equivalence_closeness⟩

namespace HMCReal

@[simp low] theorem equiv_iff_closeness {a b : HMCReal} : (a ≈ b) ↔ Closeness a b := Iff.rfl

/-- Strict inequality `StrictLt a b` on `HMCReal`: `∃ k n₀, ∀ n ≥ n₀, a.seq n < b.seq n - 1 / k`. -/
def StrictLt (a b : HMCReal) : Prop :=
  ∃ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀, a.seq n < b.seq n - 1 / (k : ℚ)

/-- Weak inequality `WeakLe a b` on `HMCReal`, defined as `StrictLt a b ∨ (a ≈ b)`. -/
def WeakLe (a b : HMCReal) : Prop := StrictLt a b ∨ (a ≈ b)

private lemma strictLt_irrefl (a : HMCReal) : ¬ StrictLt a a := fun ⟨k, n₀, hn₀⟩ ↦ by
  linarith [hn₀ n₀ le_rfl, pnat_one_div_pos k]

private lemma strictLt_trans ⦃a b c : HMCReal⦄ (hab : StrictLt a b) (hbc : StrictLt b c) :
    StrictLt a c := by
  rcases hab with ⟨k₁, n₁, hn₁⟩
  rcases hbc with ⟨k₂, n₂, hn₂⟩
  refine ⟨max k₁ k₂, max n₁ n₂, fun n hn ↦ ?_⟩
  have hle : 1 / ((max k₁ k₂ : ℕ+) : ℚ) ≤ 1 / (k₂ : ℚ) :=
    one_div_le_one_div_of_le (pnat_cast_rat_pos k₂) (by exact_mod_cast le_max_right k₁ k₂)
  linarith [hn₁ n (le_trans (le_max_left _ _) hn), hn₂ n (le_trans (le_max_right _ _) hn),
    pnat_one_div_pos k₁]

private lemma strictLt_congr : IsRelCongruent Closeness StrictLt := by
  have imp_dir : ∀ ⦃a a' b b' : HMCReal⦄, Closeness a a' → Closeness b b' →
      StrictLt a b → StrictLt a' b' := by
    intro a a' b b' ha hb ⟨k, n₀, hn₀⟩
    obtain ⟨n₁, hn₁⟩ := ha (4 * k)
    obtain ⟨n₂, hn₂⟩ := hb (4 * k)
    refine ⟨2 * k, max n₀ (max n₁ n₂), fun n hn ↦ ?_⟩
    have hn' : max n₁ n₂ ≤ n := le_trans (le_max_right _ _) hn
    have h1 := abs_le.mp (hn₁ n (le_trans (le_max_left _ _) hn'))
    have h2 := abs_le.mp (hn₂ n (le_trans (le_max_right _ _) hn'))
    linarith [hn₀ n (le_trans (le_max_left _ _) hn), h1.1, h2.2, pnat_four_mul_one_div_add k]
  exact fun _ _ _ _ ha hb ↦
    ⟨imp_dir ha hb, imp_dir (equivalence_closeness.symm ha) (equivalence_closeness.symm hb)⟩

private lemma strictLt_of_gap_at_cauchy {a b : HMCReal} {k n₁ n₂ m : ℕ+}
    (ha : ∀ u ≥ n₁, ∀ v ≥ n₁, |a.seq u - a.seq v| ≤ 1 / ((4 * k : ℕ+) : ℚ))
    (hb : ∀ u ≥ n₂, ∀ v ≥ n₂, |b.seq u - b.seq v| ≤ 1 / ((4 * k : ℕ+) : ℚ))
    (hm₁ : n₁ ≤ m) (hm₂ : n₂ ≤ m) (hgap : 1 / (k : ℚ) < b.seq m - a.seq m) :
    StrictLt a b := by
  refine ⟨2 * k, max n₁ n₂, fun n hn ↦ ?_⟩
  have h1 := abs_le.mp (ha n (le_trans (le_max_left _ _) hn) m hm₁)
  have h2 := abs_le.mp (hb m hm₂ n (le_trans (le_max_right _ _) hn))
  linarith [h1.2, h2.2, pnat_four_mul_one_div_add k]

private lemma strictLt_weak_trichotomy (a b : HMCReal) :
    StrictLt a b ∨ StrictLt b a ∨ Closeness a b := by
  by_cases hclose : Closeness a b
  · exact Or.inr (Or.inr hclose)
  · rw [closeness_def] at hclose
    push Not at hclose
    obtain ⟨k, hk⟩ := hclose
    obtain ⟨n₁, hn₁⟩ := a.isCauchy (4 * k)
    obtain ⟨n₂, hn₂⟩ := b.isCauchy (4 * k)
    obtain ⟨m, hm, hgap⟩ := hk (max n₁ n₂)
    have hm₁ : n₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm₂ : n₂ ≤ m := le_trans (le_max_right _ _) hm
    rcases lt_abs.mp hgap with hpos | hneg
    · exact Or.inr (Or.inl (strictLt_of_gap_at_cauchy hn₂ hn₁ hm₂ hm₁ (by linarith)))
    · exact Or.inl (strictLt_of_gap_at_cauchy hn₁ hn₂ hm₁ hm₂ (by linarith))

end HMCReal

/-- Preorder on `HMCReal` with `<` given by `HMCReal.StrictLt` and `≤` given by
`HMCReal.WeakLe`. -/
instance instPreorderHMCReal : Preorder HMCReal where
  le := HMCReal.WeakLe
  lt := HMCReal.StrictLt
  le_refl a := by exact Or.inr (Setoid.refl a)
  le_trans a b c hab hbc := by
    rcases hab with hab_lt | hab_eq <;> rcases hbc with hbc_lt | hbc_eq
    · exact Or.inl (HMCReal.strictLt_trans hab_lt hbc_lt)
    · exact Or.inl ((HMCReal.strictLt_congr (Setoid.refl a) hbc_eq).mp hab_lt)
    · exact Or.inl ((HMCReal.strictLt_congr (Setoid.symm hab_eq) (Setoid.refl c)).mp hbc_lt)
    · exact Or.inr (Setoid.trans hab_eq hbc_eq)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab ↦ ⟨Or.inl hab, ?_⟩, ?_⟩
    · rintro (hba | hba_eq)
      · exact HMCReal.strictLt_irrefl a (HMCReal.strictLt_trans hab hba)
      · exact HMCReal.strictLt_irrefl b
          ((HMCReal.strictLt_congr (Setoid.symm hba_eq) (Setoid.refl b)).mp hab)
    · rintro ⟨hab | hab_eq, hnot⟩
      · exact hab
      · exact False.elim (hnot (Or.inr (Setoid.symm hab_eq)))

namespace HMCReal

/-- Definitional characterization of `<` on `HMCReal`. -/
theorem lt_def (a b : HMCReal) :
    (a < b) = (∃ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀, a.seq n < b.seq n - 1 / (k : ℚ)) := rfl

/-- Double-index characterization of strict inequality `a < b` on `HMCReal`. -/
theorem lt_iff_double_index {a b : HMCReal} :
    a < b ↔ ∃ k : ℕ+, ∃ n₀ : ℕ+, ∀ m ≥ n₀, ∀ n ≥ n₀, a.seq m < b.seq n - 1 / (k : ℚ) := by
  refine ⟨?_, fun ⟨k, n₀, hn₀⟩ ↦ ⟨k, n₀, fun n hn ↦ hn₀ n hn n hn⟩⟩
  rintro ⟨k, n₁, hn₁⟩
  obtain ⟨n₂, hn₂⟩ := a.isCauchy (2 * k)
  refine ⟨2 * k, max n₁ n₂, fun m hm n hn ↦ ?_⟩
  have h1 := abs_le.mp (hn₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn))
  linarith [h1.2, hn₁ n (le_trans (le_max_left _ _) hn), pnat_two_mul_one_div_add k]

/-- Weak inequality `a ≤ b` holds if and only if `a < b` or `a ≈ b`. -/
theorem le_iff_lt_or_equiv {a b : HMCReal} : a ≤ b ↔ a < b ∨ (a ≈ b) := Iff.rfl

/-- Negation of weak inequality on `HMCReal` reverses strict inequality. -/
theorem not_le_iff_lt {a b : HMCReal} : ¬ (a ≤ b) ↔ b < a := by
  refine ⟨fun hnot ↦ ?_, fun hba hab ↦ (lt_iff_le_not_ge.mp hba).2 hab⟩
  rcases strictLt_weak_trichotomy a b with hab | hba | heqv
  · exact False.elim (hnot (Or.inl hab))
  · exact hba
  · exact False.elim (hnot (Or.inr heqv))

/-- Negation of strict inequality on `HMCReal` is equivalent to reversed weak inequality. -/
theorem not_lt_iff_le {a b : HMCReal} : ¬ (a < b) ↔ b ≤ a := by
  rw [← not_le_iff_lt, Classical.not_not]

/-- Weak antisymmetry on `HMCReal`: `a ≤ b ∧ b ≤ a` holds if and only if `a ≈ b`. -/
theorem le_antisymm_equiv {a b : HMCReal} : a ≤ b ∧ b ≤ a ↔ (a ≈ b) := by
  refine ⟨?_, fun heqv ↦ ⟨Or.inr heqv, Or.inr (Setoid.symm heqv)⟩⟩
  rintro ⟨hab | hab_eq, hba⟩
  · exact False.elim ((lt_iff_le_not_ge.mp hab).2 hba)
  · exact hab_eq

/-- Weak inequality `≤` on `HMCReal` is congruent to closeness `≈`. -/
theorem le_congr {a a' b b' : HMCReal} (ha : a ≈ a') (hb : b ≈ b') : a ≤ b ↔ a' ≤ b' := by
  refine or_congr (strictLt_congr ha hb) ⟨fun hab ↦ ?_, fun ha'b' ↦ ?_⟩
  · exact Setoid.trans (Setoid.symm ha) (Setoid.trans hab hb)
  · exact Setoid.trans ha (Setoid.trans ha'b' (Setoid.symm hb))

/-- Weak inequality on `HMCReal` is total. -/
theorem le_total (a b : HMCReal) : a ≤ b ∨ b ≤ a := by
  rcases strictLt_weak_trichotomy a b with hab | hba | heqv
  · exact Or.inl (Or.inl hab)
  · exact Or.inr (Or.inl hba)
  · exact Or.inl (Or.inr heqv)

private lemma add_lt_add_right_hmc ⦃a b : HMCReal⦄ (c : HMCReal) (hab : a < b) :
    a + c < b + c := by
  rcases hab with ⟨k, n₀, hn₀⟩
  exact ⟨k, n₀, fun n hn ↦ by simp only [add_seq]; linarith [hn₀ n hn]⟩

private lemma add_congr_hmc : IsOpCongruent Closeness (· + · : HMCReal → HMCReal → HMCReal) := by
  intro a a' b b' ha hb k
  obtain ⟨n₁, hn₁⟩ := ha (2 * k)
  obtain ⟨n₂, hn₂⟩ := hb (2 * k)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have h1 := hn₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hn₂ n (le_trans (le_max_right _ _) hn)
  simp only [add_seq]
  have hsplit : a.seq n + b.seq n - (a'.seq n + b'.seq n) =
      (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by ring
  exact (hsplit ▸ abs_add_le _ _).trans
    ((add_le_add h1 h2).trans_eq (pnat_two_mul_one_div_add k))

/-- Addition of weak inequalities on `HMCReal`. -/
theorem add_le_add {a b c d : HMCReal} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rcases hab with hab_lt | hab_eq <;> rcases hcd with hcd_lt | hcd_eq
  · have h2 : b + c < b + d := by
      rw [add_comm b c, add_comm b d]; exact add_lt_add_right_hmc b hcd_lt
    exact Or.inl (strictLt_trans (add_lt_add_right_hmc c hab_lt) h2)
  · exact Or.inl ((strictLt_congr (Setoid.refl (a + c))
      (add_congr_hmc (Setoid.refl b) hcd_eq)).mp (add_lt_add_right_hmc c hab_lt))
  · have h2 : b + c < b + d := by
      rw [add_comm b c, add_comm b d]; exact add_lt_add_right_hmc b hcd_lt
    exact Or.inl ((strictLt_congr
      (equivalence_closeness.symm (add_congr_hmc hab_eq (Setoid.refl c)))
      (Setoid.refl (b + d))).mp h2)
  · exact Or.inr (add_congr_hmc hab_eq hcd_eq)

/-- Strict positivity of the multiplicative identity `0 < 1` in `HMCReal`. -/
theorem zero_lt_one : (0 : HMCReal) < 1 := ⟨2, 1, fun _ _ ↦ by norm_num⟩

/-- `0` and `1` in `HMCReal` are not close. -/
theorem not_zero_equiv_one : ¬ ((0 : HMCReal) ≈ 1) :=
  fun h ↦ (lt_iff_le_not_ge.mp zero_lt_one).2 (Or.inr (Setoid.symm h))

end HMCReal

/-! ### Weak Multiplicative Inverses and Weak Ordered Field Structure on `HMCReal` -/

/-- Pointwise reciprocal sequence `b_n = 0` if `a_n = 0` and `1 / a_n` if `a_n ≠ 0`. -/
def hmcInvSeq (a : HMCReal) (n : ℕ+) : ℚ :=
  if a.seq n = 0 then 0 else 1 / a.seq n

/-- Any HMC real `a` not close to `0` satisfies `1 / k ≤ |a.seq n|` for all `n ≥ n₀`. -/
theorem exists_eventually_abs_ge_of_not_equiv_zero {a : HMCReal} (ha : ¬ (a ≈ 0)) :
    ∃ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀, 1 / (k : ℚ) ≤ |a.seq n| := by
  rcases HMCReal.strictLt_weak_trichotomy a 0 with ⟨k, n₀, hn₀⟩ | ⟨k, n₀, hn₀⟩ | heqv
  · refine ⟨k, n₀, fun n hn ↦ ?_⟩
    have h := hn₀ n hn; simp only [HMCReal.zero_seq, zero_sub] at h
    linarith [neg_le_abs (a.seq n)]
  · refine ⟨k, n₀, fun n hn ↦ ?_⟩
    have h := hn₀ n hn; simp only [HMCReal.zero_seq] at h
    linarith [le_abs_self (a.seq n)]
  · exact False.elim (ha heqv)

/-- Whenever `¬ (a ≈ 0)`, the sequence `hmcInvSeq a` is a rational Cauchy sequence. -/
theorem isRationalCauchy_hmcInvSeq {a : HMCReal} (ha : ¬ (a ≈ 0)) :
    IsRationalCauchy (hmcInvSeq a) := by
  obtain ⟨k, n₀, hn₀⟩ := exists_eventually_abs_ge_of_not_equiv_zero ha
  intro l
  obtain ⟨n₂, hn₂⟩ := a.isCauchy (k * k * l)
  refine ⟨max n₀ n₂, fun m hm n hn ↦ ?_⟩
  have hkm := hn₀ m (le_trans (le_max_left _ _) hm)
  have hkn := hn₀ n (le_trans (le_max_left _ _) hn)
  have hkpos := pnat_one_div_pos k
  have ham_ne : a.seq m ≠ 0 := abs_pos.mp (hkpos.trans_le hkm)
  have han_ne : a.seq n ≠ 0 := abs_pos.mp (hkpos.trans_le hkn)
  have hdiff := hn₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  simp only [hmcInvSeq, ham_ne, han_ne, ↓reduceIte]
  have hsub : 1 / a.seq m - 1 / a.seq n = (a.seq n - a.seq m) / (a.seq m * a.seq n) := by
    field_simp
  rw [hsub, abs_div, abs_mul, abs_sub_comm]
  have hprod : (1 / (k : ℚ)) * (1 / (k : ℚ)) ≤ |a.seq m| * |a.seq n| :=
    mul_le_mul hkm hkn hkpos.le (hkpos.trans_le hkm).le
  have hk_ne := pnat_cast_rat_ne_zero k
  have hl_ne := pnat_cast_rat_ne_zero l
  have hcast : ((k * k * l : ℕ+) : ℚ) = (k : ℚ) * (k : ℚ) * (l : ℚ) := by
    rw [pnat_cast_mul_rat, pnat_cast_mul_rat]
  have hinv_le : 1 / (|a.seq m| * |a.seq n|) ≤ (k : ℚ) * (k : ℚ) := by
    have := one_div_le_one_div_of_le (mul_pos hkpos hkpos) hprod
    have hsimp : 1 / ((1 / (k : ℚ)) * (1 / (k : ℚ))) = (k : ℚ) * (k : ℚ) := by field_simp
    rwa [hsimp] at this
  calc
    |a.seq m - a.seq n| / (|a.seq m| * |a.seq n|)
      = |a.seq m - a.seq n| * (1 / (|a.seq m| * |a.seq n|)) := div_eq_mul_one_div _ _
    _ ≤ (1 / ((k * k * l : ℕ+) : ℚ)) * ((k : ℚ) * (k : ℚ)) :=
      mul_le_mul hdiff hinv_le (by positivity) (by positivity)
    _ = 1 / (l : ℚ) := by rw [hcast]; field_simp

/-- Explicit weak multiplicative inverse of an HMC real `a` satisfying `¬ (a ≈ 0)`. -/
def hmcInv (a : HMCReal) (ha : ¬ (a ≈ 0)) : HMCReal where
  seq := hmcInvSeq a
  isCauchy := by exact isRationalCauchy_hmcInvSeq ha

@[simp] theorem hmcInv_seq (a : HMCReal) (ha : ¬ (a ≈ 0)) (n : ℕ+) :
    (hmcInv a ha).seq n = hmcInvSeq a n := rfl

/-- Multiplying `a` by its weak inverse `hmcInv a ha` yields a sequence close to `1`. -/
theorem mul_hmcInv_equiv_one (a : HMCReal) (ha : ¬ (a ≈ 0)) : a * hmcInv a ha ≈ 1 := by
  obtain ⟨k, n₀, hn₀⟩ := exists_eventually_abs_ge_of_not_equiv_zero ha
  refine fun l ↦ ⟨n₀, fun n hn ↦ ?_⟩
  have han_ne : a.seq n ≠ 0 := abs_pos.mp ((pnat_one_div_pos k).trans_le (hn₀ n hn))
  simp only [HMCReal.mul_seq, hmcInv_seq, hmcInvSeq, han_ne, ↓reduceIte, HMCReal.one_seq,
    mul_one_div_cancel han_ne, sub_self, abs_zero]
  exact (pnat_one_div_pos l).le

private lemma mul_congr_hmc :
    IsOpCongruent HMCReal.Closeness (· * · : HMCReal → HMCReal → HMCReal) := by
  intro a a' b b' ha hb
  obtain ⟨l₁, hl₁⟩ := a.isCauchy.exists_abs_le
  obtain ⟨l₂, hl₂⟩ := b'.isCauchy.exists_abs_le
  let l : ℕ+ := max l₁ l₂
  intro k
  obtain ⟨n₁, hn₁⟩ := hb (2 * l * k)
  obtain ⟨n₂, hn₂⟩ := ha (2 * l * k)
  refine ⟨max n₁ n₂, fun n hn ↦ rat_mul_sub_bound
    ((hl₁ n).trans (by exact_mod_cast le_max_left l₁ l₂))
    ((hl₂ n).trans (by exact_mod_cast le_max_right l₁ l₂))
    (hn₂ n (le_trans (le_max_right _ _) hn)) (hn₁ n (le_trans (le_max_left _ _) hn))⟩

private lemma mul_pos_hmc ⦃a b : HMCReal⦄ (ha : (0 : HMCReal) < a) (hb : (0 : HMCReal) < b) :
    (0 : HMCReal) < a * b := by
  rcases ha with ⟨k₁, n₁, hn₁⟩
  rcases hb with ⟨k₂, n₂, hn₂⟩
  refine ⟨k₁ * k₂, max n₁ n₂, fun n hn ↦ ?_⟩
  have h1 : 1 / (k₁ : ℚ) < a.seq n := by
    have := hn₁ n (le_trans (le_max_left _ _) hn); simp only [HMCReal.zero_seq] at this; linarith
  have h2 : 1 / (k₂ : ℚ) < b.seq n := by
    have := hn₂ n (le_trans (le_max_right _ _) hn); simp only [HMCReal.zero_seq] at this; linarith
  have hprod := mul_lt_mul'' h1 h2 (pnat_one_div_pos k₁).le (pnat_one_div_pos k₂).le
  have hcast : 1 / ((k₁ * k₂ : ℕ+) : ℚ) = (1 / (k₁ : ℚ)) * (1 / (k₂ : ℚ)) := by
    rw [pnat_cast_mul_rat, one_div_mul_one_div]
  simp only [HMCReal.zero_seq, HMCReal.mul_seq]; linarith

/-- HMC real numbers `(HMCReal, 0, 1, +, *, <)` form an ordered field congruent to the closeness
relation `HMCReal.Closeness`. -/
theorem hmcReal_isOrderedFieldCongruent : IsOrderedFieldCongruent HMCReal HMCReal.Closeness where
  equiv_eqv := HMCReal.equivalence_closeness
  add_congr := HMCReal.add_congr_hmc
  mul_congr := mul_congr_hmc
  lt_irrefl := HMCReal.strictLt_irrefl
  lt_trans := HMCReal.strictLt_trans
  lt_congr := HMCReal.strictLt_congr
  add_lt_add_right := HMCReal.add_lt_add_right_hmc
  mul_pos := mul_pos_hmc
  exists_weak_inv a ha := ⟨hmcInv a ha, mul_hmcInv_equiv_one a ha⟩
  weak_trichotomy := HMCReal.strictLt_weak_trichotomy

/-- Typeclass instance registering `HMCReal` as an ordered field congruent to
`HMCReal.Closeness`. -/
instance instIsOrderedFieldCongruentHMCReal :
    IsOrderedFieldCongruent HMCReal HMCReal.Closeness :=
  hmcReal_isOrderedFieldCongruent

/-! ### Rational HMC Reals `ℚ_C` and Ordered-Field Embedding of `ℚ` -/

/-- Constant sequence embedding `E : ℚ → HMCReal`, sending `q` to `(q, q, …)`. -/
def ratEmbed (q : ℚ) : HMCReal where
  seq := fun _ ↦ q
  isCauchy := by exact isRationalCauchy_const q

@[simp, grind =] theorem ratEmbed_seq (q : ℚ) (n : ℕ+) : (ratEmbed q).seq n = q := rfl
@[simp, grind =] theorem ratEmbed_zero : ratEmbed 0 = 0 := rfl
@[simp, grind =] theorem ratEmbed_one : ratEmbed 1 = 1 := rfl
@[simp, grind =] theorem ratEmbed_add (q r : ℚ) : ratEmbed (q + r) = ratEmbed q + ratEmbed r := rfl
@[simp, grind =] theorem ratEmbed_neg (q : ℚ) : ratEmbed (-q) = -ratEmbed q := rfl
@[simp, grind =] theorem ratEmbed_sub (q r : ℚ) : ratEmbed (q - r) = ratEmbed q - ratEmbed r := rfl
@[simp, grind =] theorem ratEmbed_mul (q r : ℚ) : ratEmbed (q * r) = ratEmbed q * ratEmbed r := rfl

/-- Ring homomorphism `E : ℚ →+* HMCReal` sending each rational to its constant HMC real. -/
def ratEmbedRingHom : ℚ →+* HMCReal where
  toFun := ratEmbed
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem ratEmbedRingHom_apply (q : ℚ) : ratEmbedRingHom q = ratEmbed q := rfl

/-- The constant rational embedding `ratEmbed : ℚ → HMCReal` is injective. -/
theorem ratEmbed_injective : Function.Injective ratEmbed :=
  fun _ _ h ↦ congrArg (fun x ↦ x.seq 1) h

@[simp high, grind =] theorem ratEmbed_equiv_iff {q r : ℚ} :
    (ratEmbed q ≈ ratEmbed r) ↔ q = r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Setoid.refl _⟩
  by_contra hne
  have hpos : (0 : ℚ) < |q - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |q - r|)
  let k : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  have hk_gt : 1 / |q - r| < (k : ℚ) :=
    hN.trans (by change (N : ℚ) < ((N + 1 : ℕ) : ℚ); push_cast; linarith)
  obtain ⟨n₀, hn₀⟩ := h k
  have hle : |q - r| ≤ 1 / (k : ℚ) := by simpa using hn₀ n₀ le_rfl
  linarith [(one_div_lt hpos (pnat_cast_rat_pos k)).mp hk_gt]

@[simp, grind =] theorem ratEmbed_lt_iff {q r : ℚ} : ratEmbed q < ratEmbed r ↔ q < r := by
  constructor
  · rintro ⟨k, n₀, hn₀⟩
    have h := hn₀ n₀ le_rfl; simp only [ratEmbed_seq] at h; linarith [pnat_one_div_pos k]
  · intro hqr
    have hpos : (0 : ℚ) < r - q := sub_pos.mpr hqr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - q))
    let k : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    have hk_gt : 1 / (r - q) < (k : ℚ) :=
      hN.trans (by change (N : ℚ) < ((N + 1 : ℕ) : ℚ); push_cast; linarith)
    have hk_lt := (one_div_lt hpos (pnat_cast_rat_pos k)).mp hk_gt
    exact ⟨k, 1, fun _ _ ↦ by simp only [ratEmbed_seq]; linarith⟩

@[simp, grind =] theorem ratEmbed_le_iff {q r : ℚ} : ratEmbed q ≤ ratEmbed r ↔ q ≤ r := by
  rw [HMCReal.le_iff_lt_or_equiv, ratEmbed_lt_iff, ratEmbed_equiv_iff, le_iff_lt_or_eq]

/-- The subring `ℚ_C` of rational HMC reals, defined as the range of `ratEmbedRingHom`. -/
def RationalHMCReals : Subring HMCReal := ratEmbedRingHom.range

/-- Underlying carrier set of `RationalHMCReals` equals `Set.range ratEmbed`. -/
theorem coe_rationalHMCReals : (RationalHMCReals : Set HMCReal) = Set.range ratEmbed := rfl

/-- The set `ℚ_C` of rational HMC reals is countable. -/
theorem countable_rationalHMCReals : (RationalHMCReals : Set HMCReal).Countable := by
  have hcount : Countable ℚ := Function.Injective.countable (f := fun q : ℚ ↦ (q.num, q.den))
    fun _ _ h ↦ Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [coe_rationalHMCReals]
  exact Set.countable_range ratEmbed

private lemma ratEmbed_seq_one_eq {x : HMCReal} (hx : x ∈ RationalHMCReals) :
    ratEmbed (x.seq 1) = x := by rcases hx with ⟨q, rfl⟩; rfl

/-- On rational HMC reals `ℚ_C`, the closeness relation `≈` upgrades to genuine equality `=`. -/
theorem equiv_iff_eq_on_rationalHMCReals {x y : HMCReal} (hx : x ∈ RationalHMCReals)
    (hy : y ∈ RationalHMCReals) : (x ≈ y) ↔ x = y := by
  rcases hx with ⟨q, rfl⟩; rcases hy with ⟨r, rfl⟩
  change (ratEmbed q ≈ ratEmbed r) ↔ ratEmbed q = ratEmbed r
  rw [ratEmbed_equiv_iff, ratEmbed_injective.eq_iff]

/-- Field structure on `RationalHMCReals` extending its subring commutative ring structure. -/
instance instFieldRationalHMCReals : Field RationalHMCReals where
  toCommRing := inferInstance
  inv x := ⟨ratEmbed (x.1.seq 1)⁻¹, by exact ⟨(x.1.seq 1)⁻¹, rfl⟩⟩
  exists_pair_ne := ⟨0, 1, by
    intro h; exact zero_ne_one (congrArg (fun z : RationalHMCReals ↦ z.1.seq 1) h)⟩
  mul_inv_cancel x hx := by
    apply Subtype.ext
    have hseq : x.1.seq 1 ≠ 0 := fun h0 ↦ hx <| Subtype.ext <| by
      rw [← ratEmbed_seq_one_eq x.2, h0]; rfl
    let q : ℚ := x.1.seq 1
    have hxq : ratEmbed q = x.1 := ratEmbed_seq_one_eq x.2
    change x.1 * ratEmbed q⁻¹ = 1
    rw [← hxq, ← ratEmbed_mul, mul_inv_cancel₀ hseq, ratEmbed_one]
  inv_zero := by apply Subtype.ext; change ratEmbed ((0 : HMCReal).seq 1)⁻¹ = 0; simp
  nnqsmul := _
  qsmul := _

/-- Linear order on `RationalHMCReals` restricting the preorder of `HMCReal`. -/
noncomputable instance instLinearOrderRationalHMCReals : LinearOrder RationalHMCReals where
  toPreorder := inferInstance
  le_antisymm x y hxy hyx := by
    exact Subtype.ext <|
      (equiv_iff_eq_on_rationalHMCReals x.2 y.2).mp (HMCReal.le_antisymm_equiv.mp ⟨hxy, hyx⟩)
  le_total x y := by exact HMCReal.le_total x.1 y.1
  toDecidableLE x y := Classical.dec (x.1 ≤ y.1)

/-- Ordered additive monoid structure on `RationalHMCReals`. -/
instance instIsOrderedAddMonoidRationalHMCReals : IsOrderedAddMonoid RationalHMCReals where
  add_le_add_left _ _ hab c := by exact HMCReal.add_le_add hab (le_refl c.1)

/-- Nonnegativity `0 ≤ 1` on `RationalHMCReals`. -/
instance instZeroLEOneClassRationalHMCReals : ZeroLEOneClass RationalHMCReals where
  zero_le_one := by exact le_of_lt (show (0 : RationalHMCReals) < 1 from HMCReal.zero_lt_one)

/-- Strict ordered ring structure on `RationalHMCReals`. -/
noncomputable instance instIsStrictOrderedRingRationalHMCReals :
    IsStrictOrderedRing RationalHMCReals :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    exact mul_pos_hmc (a := a.1) (b := b.1) ha hb

/-- Ordered-field isomorphism `E : ℚ ≃+*o RationalHMCReals` between `ℚ` and `ℚ_C`. -/
def ratEmbedOrderRingIso : ℚ ≃+*o RationalHMCReals where
  toFun q := ⟨ratEmbed q, ⟨q, rfl⟩⟩
  invFun x := x.1.seq 1
  left_inv _ := rfl
  right_inv x := by exact Subtype.ext (ratEmbed_seq_one_eq x.2)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_le_map_iff' := by exact ratEmbed_le_iff

@[simp, grind =] theorem ratEmbedOrderRingIso_apply_coe (q : ℚ) :
    ((ratEmbedOrderRingIso q : RationalHMCReals) : HMCReal) = ratEmbed q := rfl
@[simp, grind =] theorem ratEmbedOrderRingIso_symm_apply (x : RationalHMCReals) :
    ratEmbedOrderRingIso.symm x = x.1.seq 1 := rfl

/-! ### Standard Cantorean Quotient `C / ~` and Ordered-Field Isomorphism with `ℝ` -/

private lemma hmcReal_cauchySeq_real (a : HMCReal) :
    CauchySeq (fun n : ℕ ↦ (a.seq ⟨n + 1, Nat.succ_pos n⟩ : ℝ)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let k : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  obtain ⟨n₀, hn₀⟩ := a.isCauchy k
  refine ⟨n₀.val, fun i hi j hj ↦ ?_⟩
  let pi : ℕ+ := ⟨i + 1, Nat.succ_pos i⟩
  let pj : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
  have hpi : n₀ ≤ pi := by change n₀.val ≤ i + 1; omega
  have hpj : n₀ ≤ pj := by change n₀.val ≤ j + 1; omega
  have hcast : |(a.seq pi : ℝ) - (a.seq pj : ℝ)| ≤ ((1 / (k : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hn₀ pi hpi pj hpj
  have hk_eq : ((1 / (k : ℚ) : ℚ) : ℝ) = 1 / ((N : ℝ) + 1) := by
    change ((1 / ((N + 1 : ℕ) : ℚ) : ℚ) : ℝ) = 1 / ((N : ℝ) + 1); push_cast; rfl
  rw [Real.dist_eq]
  exact (hcast.trans_eq hk_eq).trans_lt hN

/-- Limit in `ℝ` of the rational Cauchy sequence underlying an HMC real `a`. -/
noncomputable def HMCReal.toReal (a : HMCReal) : ℝ :=
  (cauchySeq_tendsto_of_complete
    (u := fun n : ℕ ↦ (a.seq ⟨n + 1, Nat.succ_pos n⟩ : ℝ))
    (by exact hmcReal_cauchySeq_real a)).choose

/-- For every `a : HMCReal`, `n ↦ (a.seq (n + 1) : ℝ)` converges to `a.toReal`. -/
theorem tendsto_seq_toReal (a : HMCReal) :
    Filter.Tendsto (fun n : ℕ ↦ (a.seq ⟨n + 1, Nat.succ_pos n⟩ : ℝ)) Filter.atTop
      (nhds a.toReal) :=
  (cauchySeq_tendsto_of_complete
    (u := fun n : ℕ ↦ (a.seq ⟨n + 1, Nat.succ_pos n⟩ : ℝ))
    (by exact hmcReal_cauchySeq_real a)).choose_spec

@[simp] theorem toReal_ratEmbed (q : ℚ) : (ratEmbed q).toReal = (q : ℝ) :=
  tendsto_nhds_unique (tendsto_seq_toReal (ratEmbed q)) tendsto_const_nhds

@[simp] theorem toReal_zero : (0 : HMCReal).toReal = 0 := by simpa using toReal_ratEmbed 0
@[simp] theorem toReal_one : (1 : HMCReal).toReal = 1 := by simpa using toReal_ratEmbed 1

@[simp] theorem toReal_add (a b : HMCReal) : (a + b).toReal = a.toReal + b.toReal := by
  have h := (tendsto_seq_toReal a).add (tendsto_seq_toReal b)
  simp only [← Rat.cast_add] at h
  exact tendsto_nhds_unique (tendsto_seq_toReal (a + b)) h

@[simp] theorem toReal_neg (a : HMCReal) : (-a).toReal = -a.toReal := by
  have h := (tendsto_seq_toReal a).neg
  simp only [← Rat.cast_neg] at h
  exact tendsto_nhds_unique (tendsto_seq_toReal (-a)) h

@[simp] theorem toReal_sub (a b : HMCReal) : (a - b).toReal = a.toReal - b.toReal := by
  have h := (tendsto_seq_toReal a).sub (tendsto_seq_toReal b)
  simp only [← Rat.cast_sub] at h
  exact tendsto_nhds_unique (tendsto_seq_toReal (a - b)) h

@[simp] theorem toReal_mul (a b : HMCReal) : (a * b).toReal = a.toReal * b.toReal := by
  have h := (tendsto_seq_toReal a).mul (tendsto_seq_toReal b)
  simp only [← Rat.cast_mul] at h
  exact tendsto_nhds_unique (tendsto_seq_toReal (a * b)) h

private lemma floor_div_sub_abs_le (x : ℝ) (n : ℕ+) :
    |(((⌊x * (n : ℝ)⌋ : ℚ) / (n : ℚ) : ℚ) : ℝ) - x| ≤ 1 / (n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hcast : (((⌊x * (n : ℝ)⌋ : ℚ) / (n : ℚ) : ℚ) : ℝ) = (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ) := by
    push_cast; rfl
  rw [hcast, abs_le]; refine ⟨?_, ?_⟩
  · have hdiv : (x * (n : ℝ) - 1) / (n : ℝ) ≤ (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (x * (n : ℝ))]) hn.le
    have hsimp : (x * (n : ℝ) - 1) / (n : ℝ) = x - 1 / (n : ℝ) := by field_simp
    linarith
  · have hdiv : (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ) ≤ (x * (n : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Int.floor_le _) hn.le
    have hsimp : (x * (n : ℝ)) / (n : ℝ) = x := mul_div_cancel_right₀ x hn.ne'
    have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

private lemma isRationalCauchy_ofReal_seq (x : ℝ) :
    IsRationalCauchy (fun n : ℕ+ ↦ (⌊x * (n : ℝ)⌋ : ℚ) / (n : ℚ)) := fun k ↦ by
  refine ⟨2 * k, fun m hm n hn ↦ ?_⟩
  have hm_le : 1 / (m : ℝ) ≤ 1 / ((2 * k : ℕ+) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (2 * k).pos) (by exact_mod_cast hm)
  have hn_le : 1 / (n : ℝ) ≤ 1 / ((2 * k : ℕ+) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (2 * k).pos) (by exact_mod_cast hn)
  have hreal : |(((⌊x * (m : ℝ)⌋ : ℚ) / (m : ℚ) - (⌊x * (n : ℝ)⌋ : ℚ) / (n : ℚ) : ℚ) : ℝ)| ≤
      ((1 / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    have htri : |(⌊x * (m : ℝ)⌋ : ℝ) / (m : ℝ) - (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ)| ≤
        |(⌊x * (m : ℝ)⌋ : ℝ) / (m : ℝ) - x| + |x - (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ)| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le ((⌊x * (m : ℝ)⌋ : ℝ) / (m : ℝ) - x) (x - (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ))
    have hm_abs : |(⌊x * (m : ℝ)⌋ : ℝ) / (m : ℝ) - x| ≤ 1 / (m : ℝ) := by
      simpa using floor_div_sub_abs_le x m
    have hn_abs : |x - (⌊x * (n : ℝ)⌋ : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
      rw [abs_sub_comm]; simpa using floor_div_sub_abs_le x n
    have htwo : 1 / ((2 * k : ℕ+) : ℝ) + 1 / ((2 * k : ℕ+) : ℝ) = 1 / (k : ℝ) := by
      have hk : (k : ℝ) ≠ 0 := by exact_mod_cast k.pos.ne'
      change 1 / (((2 * k.val : ℕ) : ℝ)) + 1 / (((2 * k.val : ℕ) : ℝ)) = 1 / (k.val : ℝ)
      push_cast; field_simp; ring
    linarith
  exact_mod_cast hreal

/-- Canonical rational Cauchy approximation `n ↦ ⌊x * n⌋ / n` of `x : ℝ`. -/
noncomputable def HMCReal.ofReal (x : ℝ) : HMCReal where
  seq n := (⌊x * (n : ℝ)⌋ : ℚ) / (n : ℚ)
  isCauchy := by exact isRationalCauchy_ofReal_seq x

@[simp] theorem toReal_ofReal (x : ℝ) : (HMCReal.ofReal x).toReal = x := by
  refine tendsto_nhds_unique (tendsto_seq_toReal (HMCReal.ofReal x)) ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := floor_div_sub_abs_le x ⟨n + 1, Nat.succ_pos n⟩
  have hle : (N : ℝ) + 1 ≤ ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) := by
    change (N : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ hn
  have h2 : 1 / ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hle
  exact (h1.trans h2).trans_lt hN

/-- Two HMC reals have the same real limit if and only if they are close (`a ≈ b`). -/
theorem toReal_eq_iff_equiv {a b : HMCReal} : a.toReal = b.toReal ↔ (a ≈ b) := by
  constructor
  · intro heq k
    have hsub : Filter.Tendsto
        (fun n : ℕ ↦ (a.seq ⟨n + 1, Nat.succ_pos n⟩ : ℝ) - (b.seq ⟨n + 1, Nat.succ_pos n⟩ : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [heq] using (tendsto_seq_toReal a).sub (tendsto_seq_toReal b)
    rw [Metric.tendsto_atTop] at hsub
    have hk : (0 : ℝ) < 1 / (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
      positivity
    obtain ⟨N, hN⟩ := hsub (1 / (k : ℝ)) hk
    refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
    have hn_ge : N ≤ n.val - 1 := by have : N + 1 ≤ n.val := hn; omega
    have hdist := hN (n.val - 1) hn_ge
    rw [Real.dist_eq, sub_zero] at hdist
    have hidx : (⟨n.val - 1 + 1, Nat.succ_pos (n.val - 1)⟩ : ℕ+) = n := by
      ext; exact Nat.sub_add_cancel n.pos
    rw [hidx] at hdist
    have hcast : (|a.seq n - b.seq n| : ℝ) ≤ ((1 / (k : ℚ) : ℚ) : ℝ) := by
      push_cast; exact hdist.le
    exact_mod_cast hcast
  · intro hab
    by_contra hne
    have hpos : (0 : ℝ) < |a.toReal - b.toReal| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hpos)
    let k : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
    obtain ⟨n₀, hn₀⟩ := hab k
    have hle : |a.toReal - b.toReal| ≤ 1 / ((N : ℝ) + 1) := by
      refine le_of_tendsto (((tendsto_seq_toReal a).sub (tendsto_seq_toReal b)).abs)
        (Filter.eventually_atTop.mpr ⟨n₀.val, fun n hn ↦ ?_⟩)
      let pn : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hpn : n₀ ≤ pn := by change n₀.val ≤ n + 1; omega
      have hcast : |(a.seq pn : ℝ) - (b.seq pn : ℝ)| ≤ ((1 / (k : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hn₀ pn hpn
      have hk_eq : ((1 / (k : ℚ) : ℚ) : ℝ) = 1 / ((N : ℝ) + 1) := by
        change ((1 / ((N + 1 : ℕ) : ℚ) : ℚ) : ℝ) = 1 / ((N : ℝ) + 1); push_cast; rfl
      exact hcast.trans_eq hk_eq
    linarith

/-- Every HMC real `a` is close to `HMCReal.ofReal a.toReal`. -/
theorem ofReal_toReal_equiv (a : HMCReal) : HMCReal.ofReal a.toReal ≈ a := by
  rw [← toReal_eq_iff_equiv, toReal_ofReal]

private lemma toReal_le_sub_of_strictLt {a b : HMCReal} {k n₀ : ℕ+}
    (hn₀ : ∀ n ≥ n₀, a.seq n < b.seq n - 1 / (k : ℚ)) :
    a.toReal ≤ b.toReal - 1 / (k : ℝ) :=
  le_of_tendsto_of_tendsto (tendsto_seq_toReal a)
    ((tendsto_seq_toReal b).sub tendsto_const_nhds) <|
    Filter.eventually_atTop.mpr ⟨n₀.val, fun n hn ↦ by
      let pn : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hpn : n₀ ≤ pn := by change n₀.val ≤ n + 1; omega
      have hq : (a.seq pn : ℝ) ≤ ((b.seq pn - 1 / (k : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast (hn₀ pn hpn).le
      simpa [pn] using hq⟩

/-- Strict inequality in `ℝ` agrees with strict inequality on `HMCReal`. -/
theorem toReal_lt_iff {a b : HMCReal} : a.toReal < b.toReal ↔ a < b := by
  constructor
  · intro hlt
    rcases HMCReal.strictLt_weak_trichotomy a b with hab | ⟨k, n₀, hn₀⟩ | heqv
    · exact hab
    · have hk : (0 : ℝ) < 1 / (k : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
        positivity
      linarith [toReal_le_sub_of_strictLt hn₀]
    · rw [toReal_eq_iff_equiv.mpr heqv] at hlt; exact False.elim (lt_irrefl _ hlt)
  · rintro ⟨k, n₀, hn₀⟩
    have hk : (0 : ℝ) < 1 / (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
      positivity
    linarith [toReal_le_sub_of_strictLt hn₀]

/-- Weak inequality in `ℝ` agrees with weak inequality on `HMCReal`. -/
theorem toReal_le_iff {a b : HMCReal} : a.toReal ≤ b.toReal ↔ a ≤ b := by
  rw [le_iff_lt_or_eq, toReal_lt_iff, toReal_eq_iff_equiv, HMCReal.le_iff_lt_or_equiv]

/-- Standard Cantorean real numbers `C / ~`, defined as `Quotient instSetoidHMCReal`. -/
def CantoreanReal : Type := Quotient instSetoidHMCReal

namespace CantoreanReal

/-- Quotient projection `HMCReal → CantoreanReal`. -/
def mk (a : HMCReal) : CantoreanReal := Quotient.mk instSetoidHMCReal a

/-- Evaluation of a Cantorean real in `ℝ` via `HMCReal.toReal`. -/
noncomputable def toReal (x : CantoreanReal) : ℝ :=
  Quotient.lift HMCReal.toReal (by intro _ _ hab; exact toReal_eq_iff_equiv.mpr hab) x

/-- Embedding `ℝ → CantoreanReal` via `HMCReal.ofReal`. -/
noncomputable def ofReal (r : ℝ) : CantoreanReal := mk (HMCReal.ofReal r)

@[simp] theorem toReal_mk (a : HMCReal) : (mk a).toReal = a.toReal := rfl
@[simp] theorem toReal_ofReal_eq (r : ℝ) : (ofReal r).toReal = r :=
  Papers.arxiv_2308_04474.toReal_ofReal r
@[simp] theorem ofReal_toReal (x : CantoreanReal) : ofReal x.toReal = x :=
  Quotient.inductionOn x fun a ↦ Quotient.sound (ofReal_toReal_equiv a)

/-- Evaluation in `ℝ` is injective on `CantoreanReal`. -/
theorem toReal_injective : Function.Injective toReal :=
  fun x y h ↦ by rw [← ofReal_toReal x, ← ofReal_toReal y, h]

/-- Zero in `CantoreanReal`. -/
instance instZero : Zero CantoreanReal := ⟨mk 0⟩
/-- Multiplicative identity in `CantoreanReal`. -/
instance instOne : One CantoreanReal := ⟨mk 1⟩
/-- Addition on `CantoreanReal` lifted from `HMCReal`. -/
instance instAdd : Add CantoreanReal where
  add := Quotient.lift₂ (fun a b ↦ mk (a + b)) fun _ _ _ _ ha hb ↦ by
    exact Quotient.sound (IsOrderedFieldCongruent.add_congr (eqv := HMCReal.Closeness) ha hb)
/-- Negation on `CantoreanReal` lifted from `HMCReal`. -/
instance instNeg : Neg CantoreanReal where
  neg := Quotient.lift (fun a ↦ mk (-a)) fun _ _ ha ↦ by
    exact Quotient.sound (IsOrderedFieldCongruent.neg_congr (eqv := HMCReal.Closeness) ha)
/-- Subtraction on `CantoreanReal` lifted from `HMCReal`. -/
instance instSub : Sub CantoreanReal where
  sub := Quotient.lift₂ (fun a b ↦ mk (a - b)) fun _ _ _ _ ha hb ↦ by
    exact Quotient.sound (IsOrderedFieldCongruent.sub_congr (eqv := HMCReal.Closeness) ha hb)
/-- Multiplication on `CantoreanReal` lifted from `HMCReal`. -/
instance instMul : Mul CantoreanReal where
  mul := Quotient.lift₂ (fun a b ↦ mk (a * b)) fun _ _ _ _ ha hb ↦ by
    exact Quotient.sound (IsOrderedFieldCongruent.mul_congr (eqv := HMCReal.Closeness) ha hb)
/-- Multiplicative inverse on `CantoreanReal`. -/
noncomputable instance instInv : Inv CantoreanReal := ⟨fun x ↦ ofReal x.toReal⁻¹⟩
/-- Natural-number power on `CantoreanReal`. -/
noncomputable instance instPowNat : Pow CantoreanReal ℕ := ⟨fun x n ↦ ofReal (x.toReal ^ n)⟩
/-- Natural-number scalar multiplication on `CantoreanReal`. -/
noncomputable instance instSMulNat : SMul ℕ CantoreanReal := ⟨fun n x ↦ ofReal (n • x.toReal)⟩
/-- Integer scalar multiplication on `CantoreanReal`. -/
noncomputable instance instSMulInt : SMul ℤ CantoreanReal := ⟨fun z x ↦ ofReal (z • x.toReal)⟩
/-- Natural-number cast into `CantoreanReal`. -/
instance instNatCast : NatCast CantoreanReal := ⟨fun n ↦ mk n⟩
/-- Integer cast into `CantoreanReal`. -/
instance instIntCast : IntCast CantoreanReal := ⟨fun z ↦ mk z⟩

@[simp] theorem toReal_zero_eq : (0 : CantoreanReal).toReal = 0 := toReal_zero
@[simp] theorem toReal_one_eq : (1 : CantoreanReal).toReal = 1 := toReal_one
@[simp] theorem toReal_add_eq (x y : CantoreanReal) : (x + y).toReal = x.toReal + y.toReal :=
  Quotient.inductionOn₂ x y toReal_add
@[simp] theorem toReal_neg_eq (x : CantoreanReal) : (-x).toReal = -x.toReal :=
  Quotient.inductionOn x fun a ↦ toReal_neg a
@[simp] theorem toReal_sub_eq (x y : CantoreanReal) : (x - y).toReal = x.toReal - y.toReal :=
  Quotient.inductionOn₂ x y toReal_sub
@[simp] theorem toReal_mul_eq (x y : CantoreanReal) : (x * y).toReal = x.toReal * y.toReal :=
  Quotient.inductionOn₂ x y toReal_mul
@[simp] theorem toReal_inv_eq (x : CantoreanReal) : x⁻¹.toReal = x.toReal⁻¹ := toReal_ofReal_eq _

/-- Commutative ring structure on `CantoreanReal`. -/
noncomputable instance instCommRing : CommRing CantoreanReal :=
  Function.Injective.commRing toReal toReal_injective toReal_zero_eq toReal_one_eq toReal_add_eq
    toReal_mul_eq toReal_neg_eq toReal_sub_eq (fun n x ↦ toReal_ofReal_eq (n • x.toReal))
    (fun z x ↦ toReal_ofReal_eq (z • x.toReal)) (fun x n ↦ toReal_ofReal_eq (x.toReal ^ n))
    (by intro n; change (ratEmbed (n : ℚ)).toReal = (n : ℝ); simp)
    (by intro z; change (ratEmbed (z : ℚ)).toReal = (z : ℝ); simp)

/-- Field structure on `CantoreanReal`. -/
noncomputable instance instField : Field CantoreanReal where
  toCommRing := inferInstance
  exists_pair_ne := ⟨0, 1, by
    intro h; have h' := congrArg toReal h
    simp only [toReal_zero_eq, toReal_one_eq] at h'; exact zero_ne_one h'⟩
  mul_inv_cancel x hx := by
    have hx' : x.toReal ≠ 0 := fun h ↦ hx (toReal_injective (by rw [h, toReal_zero_eq]))
    apply toReal_injective; simp [hx']
  inv_zero := by apply toReal_injective; simp
  nnqsmul := _
  qsmul := _

/-- Linear order on `CantoreanReal` lifted from the weak order on `HMCReal`. -/
noncomputable instance instLinearOrder : LinearOrder CantoreanReal where
  le := Quotient.lift₂ (· ≤ ·) fun _ _ _ _ ha hb ↦ by exact propext (HMCReal.le_congr ha hb)
  lt := Quotient.lift₂ (· < ·) fun _ _ _ _ ha hb ↦ by
    exact propext (IsOrderedFieldCongruent.lt_congr (eqv := HMCReal.Closeness) ha hb)
  le_refl x := by exact Quotient.inductionOn x le_refl
  le_trans x y z := by exact Quotient.inductionOn₃ x y z fun _ _ _ ↦ le_trans
  lt_iff_le_not_ge x y := by exact Quotient.inductionOn₂ x y fun _ _ ↦ lt_iff_le_not_ge
  le_antisymm x y := by
    exact Quotient.inductionOn₂ x y fun _ _ hxy hyx ↦
      Quotient.sound (HMCReal.le_antisymm_equiv.mp ⟨hxy, hyx⟩)
  le_total x y := by exact Quotient.inductionOn₂ x y HMCReal.le_total
  toDecidableLE x y := Classical.dec
    (Quotient.lift₂ (· ≤ ·) (fun _ _ _ _ ha hb ↦ by exact propext (HMCReal.le_congr ha hb)) x y)

@[simp] theorem mk_le_mk {a b : HMCReal} : mk a ≤ mk b ↔ a ≤ b := Iff.rfl
@[simp] theorem mk_lt_mk {a b : HMCReal} : mk a < mk b ↔ a < b := Iff.rfl
@[simp] theorem toReal_le_toReal_iff {x y : CantoreanReal} : x.toReal ≤ y.toReal ↔ x ≤ y :=
  Quotient.inductionOn₂ x y fun _ _ ↦ toReal_le_iff
@[simp] theorem toReal_lt_toReal_iff {x y : CantoreanReal} : x.toReal < y.toReal ↔ x < y :=
  Quotient.inductionOn₂ x y fun _ _ ↦ toReal_lt_iff

/-- Ordered additive monoid structure on `CantoreanReal`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid CantoreanReal where
  add_le_add_left x y hxy z := by
    exact Quotient.inductionOn₃ x y z (fun a b c h ↦ HMCReal.add_le_add h (le_refl c)) hxy

/-- Nonnegativity `0 ≤ 1` on `CantoreanReal`. -/
instance instZeroLEOneClass : ZeroLEOneClass CantoreanReal where
  zero_le_one := by exact le_of_lt (show (0 : CantoreanReal) < 1 from HMCReal.zero_lt_one)

/-- Strict ordered ring structure on `CantoreanReal`. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing CantoreanReal :=
  IsStrictOrderedRing.of_mul_pos fun x y ↦
    Quotient.inductionOn₂ x y fun a b ha hb ↦ by exact mul_pos_hmc (a := a) (b := b) ha hb

end CantoreanReal

/-- Ordered-field isomorphism `CantoreanReal ≃+*o ℝ` identifying `C / ~` with `ℝ`. -/
noncomputable def cantoreanRealOrderRingIso : CantoreanReal ≃+*o ℝ where
  toFun := CantoreanReal.toReal
  invFun := CantoreanReal.ofReal
  left_inv := CantoreanReal.ofReal_toReal
  right_inv := CantoreanReal.toReal_ofReal_eq
  map_mul' := CantoreanReal.toReal_mul_eq
  map_add' := CantoreanReal.toReal_add_eq
  map_le_map_iff' := CantoreanReal.toReal_le_toReal_iff

@[simp] theorem cantoreanRealOrderRingIso_apply (x : CantoreanReal) :
    cantoreanRealOrderRingIso x = x.toReal := rfl
@[simp] theorem cantoreanRealOrderRingIso_symm_apply (r : ℝ) :
    cantoreanRealOrderRingIso.symm r = CantoreanReal.ofReal r := rfl

end Papers.arxiv_2308_04474
