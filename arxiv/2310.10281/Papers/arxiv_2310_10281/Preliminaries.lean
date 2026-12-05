module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Nagy, Csaba Tóth, "On a
   probabilistic problem on finite semigroups", arXiv:2310.10281,
   https://arxiv.org/abs/2310.10281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Semigroup Regular Representations, Rees Quotients, and Mediality

This module formalizes Sections 1–2 and the quotient-commutativity criterion of Section 3 from
Attila Nagy and Csaba Tóth, *"On a probabilistic problem on finite semigroups"*
(`arXiv:2310.10281`):

- Right translations, inner right translations, the right regular representation, and its kernel
  congruence $\theta_S$ (`IsRightTranslation`, `RightTranslation`, `innerRightTranslation`,
  `rightRegularRep`, `rightRegKernel`).
- The coincidence probability $P_{\theta_S}(S)$, its lower bound $1 / \lvert S / \theta_S \rvert$,
  and its equipartition equality characterization (`rightRegProb`, `one_div_card_le_rightRegProb`,
  `rightRegProb_eq_one_div_card_iff`).
- Two-sided semigroup ideals, Rees congruences and factor semigroups, retract ideals, left/right
  zero semigroups, bands, semilattices, zero semigroups, and the characterization of semigroups
  with $\theta_S = \omega_S$ (`TwoSidedIdeal`, `TwoSidedIdeal.reesCon`, `ReesQuotient`,
  `IsRetractIdeal`, `IsRetractLeftZeroByZero`, `rightRegKernel_eq_top_iff`).
- Left commutative, right commutative, and medial semigroups, their quotient criteria modulo
  $\theta_S$, and the classification of two-element left commutative semigroups
  (`IsLeftCommutative`, `IsRightCommutative`, `IsMedial`,
  `isMedial_iff_quotient_isLeftCommutative`, `isRightCommutative_iff_quotient_comm`,
  `two_elem_isLeftCommutative_classification`).

## Main declarations

- `IsRightTranslation`, `RightTranslation`, `innerRightTranslation`, `rightRegularRep`,
  `rightRegKernel`.
- `rightRegProb`, `one_div_card_le_rightRegProb`, `rightRegProb_eq_one_div_card_iff`.
- `TwoSidedIdeal`, `TwoSidedIdeal.reesCon`, `ReesQuotient`, `IsRetractIdeal`,
  `IsRetractLeftZeroByZero`.
- `rightRegKernel_eq_top_iff`, `thetaClass_retract_of_mul_closed`,
  `retract_leftZero_extension_props`.
- `IsLeftCommutative`, `IsRightCommutative`, `IsMedial`,
  `isMedial_iff_quotient_isLeftCommutative`, `isRightCommutative_iff_quotient_comm`,
  `two_elem_isLeftCommutative_classification`.

## Source correspondence

- `main.tex` (`arXiv:2310.10281`):
  - : `rightRegProb`, `one_div_card_le_rightRegProb`,
    `rightRegProb_eq_one_div_card_iff`.
  - , : `IsRightTranslation`, `RightTranslation`,
    `innerRightTranslation`, `rightRegularRep`, `rightRegKernel`, `subsingleton_mul_thetaClass`.
  - , , : `TwoSidedIdeal`, `TwoSidedIdeal.reesCon`,
    `IsRetractIdeal`, `rightRegKernel_eq_top_iff`, `thetaClass_retract_of_mul_closed`,
    `retract_leftZero_extension_props`.
  - , : `IsLeftCommutative`, `IsRightCommutative`, `IsMedial`,
    `isMedial_iff_quotient_isLeftCommutative`, `isRightCommutative_iff_quotient_comm`,
    `two_elem_isLeftCommutative_classification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_10281

/-! ### Right translations and kernel of the right regular representation -/

section RightRegular

/-- A transformation `ρ : S → S` (written on the left) is a right translation of `S` if
`ρ (x * y) = x * ρ y` for all `x, y ∈ S`. -/
def IsRightTranslation {S : Type*} [Mul S] (ρ : S → S) : Prop :=
  ∀ x y : S, ρ (x * y) = x * ρ y

/-- The semigroup of right translations of `S`, with multiplication `(ρ₁ * ρ₂) x = ρ₂ (ρ₁ x)`
corresponding to right-acting composition. -/
@[ext]
structure RightTranslation (S : Type*) [Mul S] where
  /-- The underlying map `S → S`. -/
  toFun : S → S
  /-- Right translation compatibility with multiplication. -/
  map_mul_right' : IsRightTranslation toFun

instance {S : Type*} [Mul S] : CoeFun (RightTranslation S) (fun _ ↦ S → S) where
  coe := RightTranslation.toFun

@[simp]
theorem RightTranslation.coe_mk {S : Type*} [Mul S] (f : S → S) (hf : IsRightTranslation f) :
    ((⟨f, hf⟩ : RightTranslation S) : S → S) = f :=
  rfl

theorem RightTranslation.map_mul_right {S : Type*} [Mul S] (ρ : RightTranslation S) (x y : S) :
    ρ (x * y) = x * ρ y :=
  ρ.map_mul_right' x y

instance {S : Type*} [Mul S] : Semigroup (RightTranslation S) where
  mul ρ₁ ρ₂ :=
    { toFun := fun x ↦ ρ₂.toFun (ρ₁.toFun x)
      map_mul_right' := fun x y ↦ by
        change ρ₂ (ρ₁ (x * y)) = x * ρ₂ (ρ₁ y)
        rw [ρ₁.map_mul_right, ρ₂.map_mul_right] }
  mul_assoc _ _ _ := rfl

@[simp]
theorem RightTranslation.mul_apply {S : Type*} [Mul S] (ρ₁ ρ₂ : RightTranslation S) (x : S) :
    (ρ₁ * ρ₂) x = ρ₂ (ρ₁ x) :=
  rfl

/-- The inner right translation `x ↦ x * a` determined by `a ∈ S`. -/
def innerRightTranslation {S : Type*} [Mul S] (a : S) : S → S :=
  fun x ↦ x * a

@[simp]
theorem innerRightTranslation_apply {S : Type*} [Mul S] (a x : S) :
    innerRightTranslation a x = x * a :=
  rfl

/-- The right regular representation `Φ_S : S →ₙ* RightTranslation S` sending `a` to `x ↦ x * a`. -/
def rightRegularRep (S : Type*) [Semigroup S] : S →ₙ* RightTranslation S where
  toFun a :=
    { toFun := innerRightTranslation a
      map_mul_right' := fun x y ↦ mul_assoc x y a }
  map_mul' a b := by
    ext x
    change x * (a * b) = (x * a) * b
    exact (mul_assoc x a b).symm

@[simp]
theorem rightRegularRep_apply {S : Type*} [Semigroup S] (a x : S) :
    rightRegularRep S a x = x * a :=
  rfl

/-- The kernel congruence `θ_S` of the right regular representation of `S`:
`(a, b) ∈ θ_S` iff `s * a = s * b` for all `s ∈ S`. -/
def rightRegKernel (S : Type*) [Semigroup S] : Con S where
  r a b := ∀ s : S, s * a = s * b
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h s ↦ (h s).symm
      trans := fun h₁ h₂ s ↦ (h₁ s).trans (h₂ s) }
  mul' {w x y z} h₁ h₂ s := by
    calc
      s * (w * y) = (s * w) * y := (mul_assoc s w y).symm
      _ = (s * x) * y := by rw [h₁ s]
      _ = s * (x * y) := mul_assoc s x y
      _ = (s * x) * y := (mul_assoc s x y).symm
      _ = (s * x) * z := by rw [h₂ (s * x)]
      _ = s * (x * z) := mul_assoc s x z

theorem rightRegKernel_iff {S : Type*} [Semigroup S] {a b : S} :
    rightRegKernel S a b ↔ ∀ s : S, s * a = s * b :=
  Iff.rfl

theorem rightRegKernel_eq_ker (S : Type*) [Semigroup S] :
    rightRegKernel S = Con.ker (rightRegularRep S) := by
  ext a b
  rw [rightRegKernel_iff, Con.ker_rel, RightTranslation.ext_iff, funext_iff]
  simp only [rightRegularRep_apply]

/-- Remark 2.1: for any `θ_S`-class `q` and any `s ∈ S`, the set `sA` has at
most one element (and hence cardinality `1` when `q` is nonempty). -/
theorem subsingleton_mul_thetaClass {S : Type*} [Semigroup S]
    (q : (rightRegKernel S).Quotient) (s : S) :
    ({y : S | ∃ a : S, (a : (rightRegKernel S).Quotient) = q ∧ s * a = y}).Subsingleton := by
  rintro _ ⟨a₁, h₁, rfl⟩ _ ⟨a₂, h₂, rfl⟩
  have hrel : rightRegKernel S a₁ a₂ := (rightRegKernel S).eq.mp (h₁.trans h₂.symm)
  exact hrel s

/-- Corollary of Remark 2.1 for finite semigroups: `(sA).card = 1`. -/
theorem card_image_mul_thetaClass {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    (q : (rightRegKernel S).Quotient) (s : S) :
    by
      classical
      exact ((Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q).image
        (fun a ↦ s * a)).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep q
  refine ⟨s * a₀, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨?_, fun hy ↦ ⟨a₀, ha₀, hy.symm⟩⟩
  rintro ⟨a, ha, rfl⟩
  have hrel : rightRegKernel S a a₀ := (rightRegKernel S).eq.mp (ha.trans ha₀.symm)
  exact hrel s

end RightRegular

/-! ### Coincidence probability $P_{\theta_S}(S)$ -/

section Probability

/-- The probability `P_{θ_S}(S)` that two elements chosen independently and uniformly with
replacement from a finite semigroup `S` lie in the same `θ_S`-class. -/
noncomputable def rightRegProb (S : Type*) [Semigroup S] [Fintype S] : ℚ := by
  classical
  exact ((Finset.univ.filter fun p : S × S ↦ rightRegKernel S p.1 p.2).card : ℚ) /
    ((Fintype.card S : ℚ) ^ 2)

private lemma card_kernel_pairs_eq_sum_sq (S : Type*) [Semigroup S] [Fintype S]
    [Fintype (rightRegKernel S).Quotient] [DecidablePred fun p : S × S ↦ rightRegKernel S p.1 p.2]
    [∀ q : (rightRegKernel S).Quotient,
      DecidablePred fun a : S ↦ (a : (rightRegKernel S).Quotient) = q] :
    (Finset.univ.filter fun p : S × S ↦ rightRegKernel S p.1 p.2).card =
      ∑ q : (rightRegKernel S).Quotient,
        ((Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q).card) ^ 2 := by
  classical
  have hsq : ∀ q : (rightRegKernel S).Quotient,
      ((Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q).card) ^ 2 =
      (Finset.univ.filter fun p : S × S ↦
        (p.1 : (rightRegKernel S).Quotient) = q ∧
          (p.2 : (rightRegKernel S).Quotient) = q).card := by
    intro q
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp
  rw [Finset.sum_congr rfl fun q _ ↦ hsq q]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  simp only [← (rightRegKernel S).eq]
  by_cases hab : (a : (rightRegKernel S).Quotient) = (b : (rightRegKernel S).Quotient)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
      Finset.sum_eq_single (b : (rightRegKernel S).Quotient)]
    · simp [hab]
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    symm
    apply Finset.sum_eq_zero
    intro x _
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hax hbx
    exact hab (hax.trans hbx.symm)

private lemma card_eq_sum_class_card (S : Type*) [Semigroup S] [Fintype S]
    [Fintype (rightRegKernel S).Quotient]
    [∀ q : (rightRegKernel S).Quotient,
      DecidablePred fun a : S ↦ (a : (rightRegKernel S).Quotient) = q] :
    Fintype.card S =
      ∑ q : (rightRegKernel S).Quotient,
        (Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ a : S,
      (∑ q : (rightRegKernel S).Quotient,
        if (a : (rightRegKernel S).Quotient) = q then 1 else 0) = 1 := by
    intro a
    rw [Finset.sum_eq_single (a : (rightRegKernel S).Quotient)]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp [h1]

private lemma sum_mul_sum {ι : Type*} (s : Finset ι) (a b : ι → ℚ) :
    (∑ i ∈ s, a i) * (∑ j ∈ s, b j) = ∑ i ∈ s, ∑ j ∈ s, a i * b j := by
  classical
  have hconst : ∀ (t : Finset ι) (c : ℚ) (g : ι → ℚ), (∑ i ∈ t, c * g i) = c * ∑ i ∈ t, g i := by
    intro t c g
    induction t using Finset.induction_on with
    | empty => simp
    | insert y t hy ih => simp [Finset.sum_insert hy, ih, mul_add]
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx, add_mul, mul_add, ih, Finset.sum_add_distrib]
    simp_rw [mul_comm _ (b x)]
    rw [hconst s (b x) a, hconst s (a x) b]
    ring

private lemma natCast_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ((∑ i ∈ s, g i : ℕ) : ℚ) = ∑ i ∈ s, (g i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma sum_sq_diff_identity {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * ((Fintype.card ι : ℚ) * ∑ i : ι, f i ^ 2 - (∑ i : ι, f i) ^ 2) := by
  classical
  have hterm : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j ↦ by
    ring
  have hconst : ∀ (c : ℚ) (g : ι → ℚ), (∑ i : ι, c * g i) = c * ∑ i : ι, g i := by
    intro c g
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih, mul_add]
  have hswap1 : (∑ i : ι, ∑ j : ι, f i ^ 2) = (Fintype.card ι : ℚ) * ∑ i : ι, f i ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hconst]
  have hswap2 : (∑ i : ι, ∑ j : ι, f j ^ 2) = (Fintype.card ι : ℚ) * ∑ i : ι, f i ^ 2 := by
    rw [Finset.sum_comm]
    exact hswap1
  have h2 : (∑ i : ι, ∑ j : ι, 2 * (f i * f j)) = 2 * ∑ i : ι, ∑ j : ι, f i * f j := by
    simp_rw [hconst 2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hswap1, hswap2, h2, sq, sum_mul_sum]
  ring

/-- Lower bound from Nagy–Tóth (2022) cited in Section 1: for every finite nonempty semigroup `S`,
`1 / |S / θ_S| ≤ P_{θ_S}(S)`. -/
theorem one_div_card_le_rightRegProb (S : Type*) [Semigroup S] [Fintype S] [Nonempty S] :
    (1 : ℚ) / (Nat.card (rightRegKernel S).Quotient : ℚ) ≤ rightRegProb S := by
  classical
  have : Finite (rightRegKernel S).Quotient := Finite.of_surjective _ Quotient.mk''_surjective
  have : Fintype (rightRegKernel S).Quotient := Fintype.ofFinite _
  have : Nonempty (rightRegKernel S).Quotient := Nonempty.map (↑) ‹Nonempty S›
  dsimp only [rightRegProb]
  rw [card_kernel_pairs_eq_sum_sq, Nat.card_eq_fintype_card]
  let f : (rightRegKernel S).Quotient → ℚ := fun q ↦
    ((Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q).card : ℚ)
  have hS : (Fintype.card S : ℚ) = ∑ q, f q := by
    have hcard := congrArg (Nat.cast : ℕ → ℚ) (card_eq_sum_class_card S)
    simpa only [natCast_sum] using hcard
  have hSpos : (0 : ℚ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hQpos : (0 : ℚ) < Fintype.card (rightRegKernel S).Quotient :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ ∑ q₁, ∑ q₂, (f q₁ - f q₂) ^ 2 :=
    Finset.sum_nonneg fun q₁ _ ↦ Finset.sum_nonneg fun q₂ _ ↦ sq_nonneg _
  rw [sum_sq_diff_identity] at hnonneg
  rw [div_le_div_iff₀ hQpos (sq_pos_of_pos hSpos), one_mul, hS]
  simp only [natCast_sum, Nat.cast_pow]
  have hgoal :
      (∑ q, f q) ^ 2 ≤ (∑ q, f q ^ 2) * (Fintype.card (rightRegKernel S).Quotient : ℚ) := by
    linarith
  exact hgoal

/-- Equality characterization from Nagy–Tóth (2022) cited in Section 1: `P_{θ_S}(S) = 1 / |S / θ_S|`
if and only if every `θ_S`-class has the same cardinality. -/
theorem rightRegProb_eq_one_div_card_iff (S : Type*) [Semigroup S] [Fintype S] [Nonempty S] :
    rightRegProb S = (1 : ℚ) / (Nat.card (rightRegKernel S).Quotient : ℚ) ↔
      ∀ q₁ q₂ : (rightRegKernel S).Quotient,
        Nat.card {a : S // (a : (rightRegKernel S).Quotient) = q₁} =
          Nat.card {a : S // (a : (rightRegKernel S).Quotient) = q₂} := by
  classical
  have : Finite (rightRegKernel S).Quotient := Finite.of_surjective _ Quotient.mk''_surjective
  have : Fintype (rightRegKernel S).Quotient := Fintype.ofFinite _
  have : Nonempty (rightRegKernel S).Quotient := Nonempty.map (↑) ‹Nonempty S›
  dsimp only [rightRegProb]
  rw [card_kernel_pairs_eq_sum_sq, Nat.card_eq_fintype_card]
  let f : (rightRegKernel S).Quotient → ℚ := fun q ↦
    ((Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q).card : ℚ)
  have hS : (Fintype.card S : ℚ) = ∑ q, f q := by
    have hcard := congrArg (Nat.cast : ℕ → ℚ) (card_eq_sum_class_card S)
    simpa only [natCast_sum] using hcard
  have hSpos : (0 : ℚ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hQpos : (0 : ℚ) < Fintype.card (rightRegKernel S).Quotient :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff (sq_pos_of_pos hSpos).ne' hQpos.ne', one_mul, hS]
  simp only [natCast_sum, Nat.cast_pow]
  have hiff :
      (∑ q, f q ^ 2) * (Fintype.card (rightRegKernel S).Quotient : ℚ) = (∑ q, f q) ^ 2 ↔
        ∑ q₁, ∑ q₂, (f q₁ - f q₂) ^ 2 = 0 := by
    rw [sum_sq_diff_identity]
    constructor <;> intro h <;> linarith
  rw [hiff,
    Finset.sum_eq_zero_iff_of_nonneg (fun q₁ _ ↦ Finset.sum_nonneg fun q₂ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun q₂ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro heq q₁ q₂
    have h1 := heq q₁ q₂
    dsimp only [f] at h1
    have hcard : (Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q₁).card =
        (Finset.univ.filter fun a : S ↦ (a : (rightRegKernel S).Quotient) = q₂).card := by
      exact_mod_cast h1
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard
  · intro heq q₁ q₂
    dsimp only [f]
    have hq := heq q₁ q₂
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hq
    exact_mod_cast hq

/-- Specialization of `rightRegProb_eq_one_div_card_iff` when `|S / θ_S| = 2`. -/
theorem rightRegProb_eq_half_iff_of_card_eq_two (S : Type*) [Semigroup S] [Fintype S]
    (h2 : Nat.card (rightRegKernel S).Quotient = 2) :
    rightRegProb S = 1 / 2 ↔
      ∀ q₁ q₂ : (rightRegKernel S).Quotient,
        Nat.card {a : S // (a : (rightRegKernel S).Quotient) = q₁} =
          Nat.card {a : S // (a : (rightRegKernel S).Quotient) = q₂} := by
  have hneQ : Nonempty (rightRegKernel S).Quotient :=
    (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨⟨a₀⟩⟩ := hneQ
  have : Nonempty S := ⟨a₀⟩
  have h := rightRegProb_eq_one_div_card_iff S
  rw [h2] at h
  norm_num at h
  exact h

end Probability

/-! ### Ideals, Rees factor semigroups, and special classes of semigroups -/

section IdealsAndClasses

/-- A two-sided ideal of a semigroup `S` is a nonempty subset `I ⊆ S` closed under left and right
multiplication by elements of `S`. -/
@[ext]
structure TwoSidedIdeal (S : Type*) [Mul S] where
  /-- The underlying subset of `S`. -/
  carrier : Set S
  /-- Every ideal is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Closure under left multiplication by `S`. -/
  mul_left_mem' : ∀ {a : S}, a ∈ carrier → ∀ s : S, s * a ∈ carrier
  /-- Closure under right multiplication by `S`. -/
  mul_right_mem' : ∀ {a : S}, a ∈ carrier → ∀ s : S, a * s ∈ carrier

instance {S : Type*} [Mul S] : SetLike (TwoSidedIdeal S) S where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

theorem TwoSidedIdeal.nonempty {S : Type*} [Mul S] (I : TwoSidedIdeal S) :
    (I : Set S).Nonempty :=
  I.nonempty'

instance {S : Type*} [Mul S] (I : TwoSidedIdeal S) : Nonempty I :=
  I.nonempty.to_subtype

theorem TwoSidedIdeal.mul_left_mem {S : Type*} [Mul S] (I : TwoSidedIdeal S) {a : S}
    (ha : a ∈ I) (s : S) : s * a ∈ I :=
  I.mul_left_mem' ha s

theorem TwoSidedIdeal.mul_right_mem {S : Type*} [Mul S] (I : TwoSidedIdeal S) {a : S}
    (ha : a ∈ I) (s : S) : a * s ∈ I :=
  I.mul_right_mem' ha s

instance {S : Type*} [Mul S] (I : TwoSidedIdeal S) : Mul I where
  mul x y := ⟨x.1 * y.1, I.mul_right_mem x.2 y.1⟩

@[simp]
theorem TwoSidedIdeal.coe_mul {S : Type*} [Mul S] (I : TwoSidedIdeal S) (x y : I) :
    ((x * y : I) : S) = x.1 * y.1 :=
  rfl

instance {S : Type*} [Semigroup S] (I : TwoSidedIdeal S) : Semigroup I where
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)

/-- The Rees congruence `ϱ_I` on `S` determined by a two-sided ideal `I`:
`(a, b) ∈ ϱ_I` iff `a = b` or `a, b ∈ I`. -/
def TwoSidedIdeal.reesCon {S : Type*} [Semigroup S] (I : TwoSidedIdeal S) : Con S where
  r a b := a = b ∨ (a ∈ I ∧ b ∈ I)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)
      trans := by
        rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩ }
  mul' {w x y z} h₁ h₂ := by
    rcases h₁ with rfl | ⟨hw, hx⟩
    · rcases h₂ with rfl | ⟨hy, hz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨I.mul_left_mem hy w, I.mul_left_mem hz w⟩
    · exact Or.inr ⟨I.mul_right_mem hw y, I.mul_right_mem hx z⟩

/-- The Rees factor semigroup `S / I = S / ϱ_I` modulo a two-sided ideal `I`. -/
abbrev ReesQuotient {S : Type*} [Semigroup S] (I : TwoSidedIdeal S) :=
  I.reesCon.Quotient

/-- A two-sided ideal `I` of `S` is a retract ideal if there exists a semigroup homomorphism
`φ : S →ₙ* I` fixing every element of `I`. -/
def IsRetractIdeal {S : Type*} [Semigroup S] (I : TwoSidedIdeal S) : Prop :=
  ∃ φ : S →ₙ* I, ∀ e : I, φ e = e

/-- A magma/semigroup is a band if every element is idempotent (`e * e = e`). -/
def IsBand (S : Type*) [Mul S] : Prop :=
  ∀ e : S, IsIdempotentElem e

/-- A semigroup is a left zero semigroup if `a * b = a` for all `a, b`. -/
def IsLeftZeroSemigroup (S : Type*) [Mul S] : Prop :=
  ∀ a b : S, a * b = a

/-- A semigroup is a right zero semigroup if `a * b = b` for all `a, b`. -/
def IsRightZeroSemigroup (S : Type*) [Mul S] : Prop :=
  ∀ a b : S, a * b = b

/-- A semigroup is a semilattice if it is a commutative band. -/
def IsSemilatticeSemigroup (S : Type*) [Mul S] : Prop :=
  IsBand S ∧ ∀ a b : S, a * b = b * a

/-- A semigroup is a zero semigroup if there exists an element `z` such that `a * b = z` for all
`a, b`. -/
def IsZeroSemigroup (S : Type*) [Mul S] : Prop :=
  ∃ z : S, ∀ a b : S, a * b = z

theorem IsLeftZeroSemigroup.isBand {S : Type*} [Mul S] (h : IsLeftZeroSemigroup S) :
    IsBand S :=
  fun e ↦ h e e

theorem IsRightZeroSemigroup.isBand {S : Type*} [Mul S] (h : IsRightZeroSemigroup S) :
    IsBand S :=
  fun e ↦ h e e

theorem IsSemilatticeSemigroup.isBand {S : Type*} [Mul S] (h : IsSemilatticeSemigroup S) :
    IsBand S :=
  h.1

/-- `S` is a retract ideal extension of a left zero semigroup by a zero semigroup if there exists a
two-sided ideal `I` of `S` that is a left zero semigroup, a retract ideal of `S`, and whose Rees
factor semigroup `S / I` is a zero semigroup. -/
def IsRetractLeftZeroByZero (S : Type*) [Semigroup S] : Prop :=
  ∃ (I : TwoSidedIdeal S),
    IsLeftZeroSemigroup I ∧ IsZeroSemigroup (ReesQuotient I) ∧ IsRetractIdeal I

theorem isZeroSemigroup_reesQuotient_iff {S : Type*} [Semigroup S] (I : TwoSidedIdeal S) :
    IsZeroSemigroup (ReesQuotient I) ↔ ∀ x y : S, x * y ∈ I := by
  constructor
  · rintro ⟨z, hz⟩ x y
    obtain ⟨e₀, he₀⟩ := I.nonempty
    have h₁ : ((x * y : S) : ReesQuotient I) = z := hz x y
    have h₂ : ((e₀ * e₀ : S) : ReesQuotient I) = z := hz e₀ e₀
    have hrel : I.reesCon (x * y) (e₀ * e₀) := I.reesCon.eq.mp (h₁.trans h₂.symm)
    rcases hrel with heq | ⟨hxy, _⟩
    · rw [heq]
      exact I.mul_right_mem he₀ e₀
    · exact hxy
  · intro hall
    obtain ⟨e₀, he₀⟩ := I.nonempty
    refine ⟨(e₀ : ReesQuotient I), fun x y ↦ ?_⟩
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        rw [← Con.coe_mul, Con.eq]
        exact Or.inr ⟨hall x y, he₀⟩

/-- Lemma 2.2 (, citing Nagy–Tóth 2022, Theorem 3.2): a nonempty semigroup `S` has
`θ_S = ω_S` if and only if `S` is a retract ideal extension of a left zero semigroup by a zero
semigroup. -/
theorem rightRegKernel_eq_top_iff (S : Type*) [Semigroup S] [Nonempty S] :
    rightRegKernel S = ⊤ ↔ IsRetractLeftZeroByZero S := by
  constructor
  · intro htop
    have huniv : ∀ s a b : S, s * a = s * b := fun s a b ↦ by
      have hab : rightRegKernel S a b := by rw [htop]; trivial
      exact hab s
    let I : TwoSidedIdeal S :=
      { carrier := {x : S | ∃ u v : S, u * v = x}
        nonempty' := by
          obtain ⟨s₀⟩ := ‹Nonempty S›
          exact ⟨s₀ * s₀, s₀, s₀, rfl⟩
        mul_left_mem' := by
          rintro _ ⟨u, v, rfl⟩ s
          exact ⟨s * u, v, mul_assoc s u v⟩
        mul_right_mem' := by
          rintro _ ⟨u, v, rfl⟩ s
          exact ⟨u, v * s, (mul_assoc u v s).symm⟩ }
    have hI_lz : IsLeftZeroSemigroup I := by
      rintro ⟨_, u₁, v₁, rfl⟩ ⟨_, u₂, v₂, rfl⟩
      apply Subtype.ext
      calc
        (u₁ * v₁) * (u₂ * v₂) = u₁ * (v₁ * (u₂ * v₂)) := mul_assoc _ _ _
        _ = u₁ * v₁ := by rw [huniv u₁ (v₁ * (u₂ * v₂)) v₁]
    have hI_zero : IsZeroSemigroup (ReesQuotient I) :=
      (isZeroSemigroup_reesQuotient_iff I).mpr fun x y ↦ ⟨x, y, rfl⟩
    obtain ⟨s₀⟩ := ‹Nonempty S›
    let φ : S →ₙ* I :=
      { toFun := fun x ↦ ⟨x * s₀, x, s₀, rfl⟩
        map_mul' := fun x y ↦ by
          apply Subtype.ext
          change (x * y) * s₀ = (x * s₀) * (y * s₀)
          calc
            (x * y) * s₀ = x * (y * s₀) := mul_assoc x y s₀
            _ = x * (s₀ * (y * s₀)) := huniv x (y * s₀) (s₀ * (y * s₀))
            _ = (x * s₀) * (y * s₀) := (mul_assoc x s₀ (y * s₀)).symm }
    have hφ : ∀ e : I, φ e = e := by
      rintro ⟨_, u, v, rfl⟩
      apply Subtype.ext
      change (u * v) * s₀ = u * v
      calc
        (u * v) * s₀ = u * (v * s₀) := mul_assoc u v s₀
        _ = u * v := huniv u (v * s₀) v
    exact ⟨I, hI_lz, hI_zero, φ, hφ⟩
  · rintro ⟨I, hI_lz, hI_zero, φ, hφ⟩
    have hall : ∀ x y : S, x * y ∈ I := (isZeroSemigroup_reesQuotient_iff I).mp hI_zero
    ext a b
    rw [rightRegKernel_iff]
    refine ⟨fun _ ↦ trivial, fun _ s ↦ ?_⟩
    have h1 : (⟨s * a, hall s a⟩ : I) = φ s * φ a := by
      rw [← φ.map_mul, hφ ⟨s * a, hall s a⟩]
    have h2 : (⟨s * b, hall s b⟩ : I) = φ s * φ b := by
      rw [← φ.map_mul, hφ ⟨s * b, hall s b⟩]
    have h1' : s * a = (φ s : S) := by
      have := congrArg Subtype.val h1
      simpa [hI_lz (φ s) (φ a)] using this
    have h2' : s * b = (φ s : S) := by
      have := congrArg Subtype.val h2
      simpa [hI_lz (φ s) (φ b)] using this
    exact h1'.trans h2'.symm

/-- Remark 2.3: if a `θ_S`-class `A` is closed under multiplication (a
subsemigroup of `S`), then `θ_A = ω_A` and `A` is a retract ideal extension of a left zero
semigroup by a zero semigroup. -/
theorem thetaClass_retract_of_mul_closed {S : Type*} [Semigroup S]
    (q : (rightRegKernel S).Quotient)
    (hmul : ∀ a b : S, (a : (rightRegKernel S).Quotient) = q →
      (b : (rightRegKernel S).Quotient) = q →
      ((a * b : S) : (rightRegKernel S).Quotient) = q) :
    @IsRetractLeftZeroByZero {a : S // (a : (rightRegKernel S).Quotient) = q}
      { mul := fun x y ↦ ⟨x.1 * y.1, hmul x.1 y.1 x.2 y.2⟩
        mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1) } := by
  let instA : Semigroup {a : S // (a : (rightRegKernel S).Quotient) = q} :=
    { mul := fun x y ↦ ⟨x.1 * y.1, hmul x.1 y.1 x.2 y.2⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1) }
  obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep q
  have : Nonempty {a : S // (a : (rightRegKernel S).Quotient) = q} := ⟨⟨a₀, ha₀⟩⟩
  rw [← @rightRegKernel_eq_top_iff _ instA _]
  apply Con.ext
  rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
  rw [@rightRegKernel_iff _ instA]
  refine ⟨fun _ ↦ trivial, fun _ ⟨a, ha⟩ ↦ ?_⟩
  apply Subtype.ext
  have hrel : rightRegKernel S a₁ a₂ := (rightRegKernel S).eq.mp (ha₁.trans ha₂.symm)
  exact hrel a

/-- Remark 2.4: if `A` is a retract ideal extension of a left zero semigroup `E_A`
by a zero semigroup with retract homomorphism `φ_A : A →ₙ* E_A`, then `A^2 = E_A`, the set of
idempotents of `A` is `E_A`, and `a₁ * a₂ = φ_A a₁` for all `a₁, a₂ ∈ A`. -/
theorem retract_leftZero_extension_props {A : Type*} [Semigroup A] (I : TwoSidedIdeal A)
    (hI : IsLeftZeroSemigroup I) (hZ : IsZeroSemigroup (ReesQuotient I))
    (φ : A →ₙ* I) (hφ : ∀ e : I, φ e = e) :
    (Set.range (fun p : A × A ↦ p.1 * p.2) = (I : Set A)) ∧
    ({e : A | IsIdempotentElem e} = (I : Set A)) ∧
    (∀ a₁ a₂ : A, a₁ * a₂ = (φ a₁ : A)) := by
  have hall : ∀ x y : A, x * y ∈ I := (isZeroSemigroup_reesQuotient_iff I).mp hZ
  have hprod : ∀ a₁ a₂ : A, a₁ * a₂ = (φ a₁ : A) := by
    intro a₁ a₂
    have h1 : (⟨a₁ * a₂, hall a₁ a₂⟩ : I) = φ a₁ * φ a₂ := by
      rw [← φ.map_mul, hφ ⟨a₁ * a₂, hall a₁ a₂⟩]
    have := congrArg Subtype.val h1
    simpa [hI (φ a₁) (φ a₂)] using this
  refine ⟨?_, ?_, hprod⟩
  · ext x
    simp only [Set.mem_range, Prod.exists, SetLike.mem_coe]
    refine ⟨?_, fun hx ↦ ⟨x, x, ?_⟩⟩
    · rintro ⟨a₁, a₂, rfl⟩
      exact hall a₁ a₂
    · exact congrArg Subtype.val (hI ⟨x, hx⟩ ⟨x, hx⟩)
  · ext e
    simp only [Set.mem_ofPred_eq, IsIdempotentElem, SetLike.mem_coe]
    refine ⟨fun he ↦ he ▸ hall e e, fun he ↦ ?_⟩
    exact congrArg Subtype.val (hI ⟨e, he⟩ ⟨e, he⟩)

end IdealsAndClasses

/-! ### Left commutative, right commutative, and medial semigroups -/

section MedialAndQuotient

/-- A semigroup is left commutative if `x * y * a = y * x * a` for all `x, y, a`. -/
def IsLeftCommutative (S : Type*) [Mul S] : Prop :=
  ∀ x y a : S, x * y * a = y * x * a

/-- A semigroup is right commutative if `a * x * y = a * y * x` for all `a, x, y`. -/
def IsRightCommutative (S : Type*) [Mul S] : Prop :=
  ∀ a x y : S, a * x * y = a * y * x

/-- A semigroup is medial if `a * x * y * b = a * y * x * b` for all `a, x, y, b`. -/
def IsMedial (S : Type*) [Mul S] : Prop :=
  ∀ a x y b : S, a * x * y * b = a * y * x * b

theorem IsLeftCommutative.isMedial {S : Type*} [Semigroup S] (h : IsLeftCommutative S) :
    IsMedial S :=
  fun a x y b ↦ by
    calc
      a * x * y * b = a * (x * y * b) := by simp only [mul_assoc]
      _ = a * (y * x * b) := congrArg (a * ·) (h x y b)
      _ = a * y * x * b := by simp only [mul_assoc]

theorem IsRightCommutative.isMedial {S : Type*} [Semigroup S] (h : IsRightCommutative S) :
    IsMedial S :=
  fun a x y b ↦ by
    calc
      a * x * y * b = ((a * x) * y) * b := rfl
      _ = ((a * x) * b) * y := h (a * x) y b
      _ = (a * (x * b)) * y := congrArg (· * y) (mul_assoc a x b)
      _ = (a * y) * (x * b) := h a (x * b) y
      _ = a * y * x * b := (mul_assoc (a * y) x b).symm

/-- Lemma 2.5 (, citing Nagy 2022, Lemma 3.1): a semigroup `S` is medial if and only
if `S / θ_S` is left commutative. -/
theorem isMedial_iff_quotient_isLeftCommutative (S : Type*) [Semigroup S] :
    IsMedial S ↔ IsLeftCommutative (rightRegKernel S).Quotient := by
  constructor
  · intro hm x y a
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        induction a using Con.induction_on with
        | H a =>
          simp only [← Con.coe_mul, Con.eq, rightRegKernel_iff]
          intro s
          simpa only [mul_assoc] using hm s x y a
  · intro hlc a x y b
    have h := hlc x y b
    simp only [← Con.coe_mul, Con.eq, rightRegKernel_iff] at h
    simpa only [mul_assoc] using h a

/-- Dual of Lemma 3.2 of Nagy (2022) cited in Section 3: a semigroup `S` is right commutative if
and only if `S / θ_S` is commutative. -/
theorem isRightCommutative_iff_quotient_comm (S : Type*) [Semigroup S] :
    IsRightCommutative S ↔ ∀ x y : (rightRegKernel S).Quotient, x * y = y * x := by
  constructor
  · intro hrc x y
    induction x using Con.induction_on with
    | H x =>
      induction y using Con.induction_on with
      | H y =>
        simp only [← Con.coe_mul, Con.eq, rightRegKernel_iff]
        intro a
        simpa only [mul_assoc] using hrc a x y
  · intro hcomm a x y
    have h := hcomm x y
    simp only [← Con.coe_mul, Con.eq, rightRegKernel_iff] at h
    simpa only [mul_assoc] using h a

/-- Canonical two-element semilattice (`0` absorbing, `1` identity). -/
inductive TwoElemSemilattice : Type
  | zero
  | one
  deriving DecidableEq

instance : Fintype TwoElemSemilattice :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .one else .zero
      invFun := fun
        | .zero => false
        | .one => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : Semigroup TwoElemSemilattice where
  mul
    | .one, .one => .one
    | _, _ => .zero
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Canonical two-element zero semigroup (`z * w = zero`). -/
inductive TwoElemZeroSemigroup : Type
  | zero
  | nonZero
  deriving DecidableEq

instance : Fintype TwoElemZeroSemigroup :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .nonZero else .zero
      invFun := fun
        | .zero => false
        | .nonZero => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : Semigroup TwoElemZeroSemigroup where
  mul _ _ := .zero
  mul_assoc _ _ _ := rfl

/-- Canonical two-element group (`ℤ / 2ℤ`). -/
inductive TwoElemGroup : Type
  | one
  | inv
  deriving DecidableEq

instance : Fintype TwoElemGroup :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .inv else .one
      invFun := fun
        | .one => false
        | .inv => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : Semigroup TwoElemGroup where
  mul
    | .one, x => x
    | x, .one => x
    | .inv, .inv => .one
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Canonical two-element right zero semigroup (`a * b = b`). -/
inductive TwoElemRightZeroSemigroup : Type
  | fst
  | snd
  deriving DecidableEq

instance : Fintype TwoElemRightZeroSemigroup :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .snd else .fst
      invFun := fun
        | .fst => false
        | .snd => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : Semigroup TwoElemRightZeroSemigroup where
  mul _ b := b
  mul_assoc _ _ _ := rfl

/-- Remark 2.6 (, part 1): a left zero semigroup with at least two elements is not
left commutative. -/
theorem not_isLeftCommutative_of_isLeftZeroSemigroup {S : Type*} [Mul S] [Nontrivial S]
    (h : IsLeftZeroSemigroup S) : ¬ IsLeftCommutative S := by
  intro hlc
  obtain ⟨x, y, hne⟩ := exists_pair_ne S
  have h1 := hlc x y x
  rw [h x y, h x x, h y x, h y x] at h1
  exact hne h1

private def boolMulTable (b₀₀ b₀₁ b₁₀ b₁₁ : Bool) : Bool → Bool → Bool
  | false, false => b₀₀
  | false, true => b₀₁
  | true, false => b₁₀
  | true, true => b₁₁

private lemma boolMulTable_leftComm_classification (b₀₀ b₀₁ b₁₀ b₁₁ : Bool)
    (hass : ∀ x y z : Bool, boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) z =
      boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ y z))
    (hlc : ∀ x y a : Bool, boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) a =
      boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ y x) a) :
    (∃ f : Bool → TwoElemSemilattice, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) ∨
    (∃ f : Bool → TwoElemZeroSemigroup, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) ∨
    (∃ f : Bool → TwoElemGroup, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) ∨
    (∃ f : Bool → TwoElemRightZeroSemigroup, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) := by
  revert b₀₀ b₀₁ b₁₀ b₁₁ hass hlc
  decide

/-- Remark 2.6 (, part 2): every two-element left commutative semigroup is
isomorphic to a two-element semilattice, a two-element zero semigroup, a two-element group, or a
two-element right zero semigroup. -/
theorem two_elem_isLeftCommutative_classification (Q : Type*) [Semigroup Q]
    (hcard : Nat.card Q = 2) (hlc : IsLeftCommutative Q) :
    Nonempty (Q ≃* TwoElemSemilattice) ∨
    Nonempty (Q ≃* TwoElemZeroSemigroup) ∨
    Nonempty (Q ≃* TwoElemGroup) ∨
    Nonempty (Q ≃* TwoElemRightZeroSemigroup) := by
  classical
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype Q := Fintype.ofFinite Q
  have hfcard : (Finset.univ : Finset Q).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp hfcard
  have hcases : ∀ x : Q, x = u ∨ x = v := fun x ↦ by
    have hx : x ∈ (Finset.univ : Finset Q) := Finset.mem_univ x
    rw [huniv] at hx
    simpa using hx
  let e : Bool ≃ Q :=
    { toFun := fun b ↦ if b then v else u
      invFun := fun x ↦ if x = u then false else true
      left_inv := fun b ↦ by cases b <;> simp [huv.symm]
      right_inv := fun x ↦ by
        rcases hcases x with rfl | rfl <;> simp [huv.symm] }
  let op : Bool → Bool → Bool := fun x y ↦ e.symm (e x * e y)
  have hop_eq :
      op = boolMulTable (op false false) (op false true) (op true false) (op true true) := by
    funext x y
    cases x <;> cases y <;> rfl
  have hass : ∀ x y z : Bool, op (op x y) z = op x (op y z) := fun x y z ↦ by
    dsimp only [op]
    rw [Equiv.apply_symm_apply e, Equiv.apply_symm_apply e]
    exact congrArg e.symm (mul_assoc (e x) (e y) (e z))
  have hlcB : ∀ x y a : Bool, op (op x y) a = op (op y x) a := fun x y a ↦ by
    dsimp only [op]
    rw [Equiv.apply_symm_apply e, Equiv.apply_symm_apply e]
    exact congrArg e.symm (hlc (e x) (e y) (e a))
  rw [hop_eq] at hass hlcB
  have hxy : ∀ x y : Q, op (e.symm x) (e.symm y) = e.symm (x * y) := fun x y ↦ by
    dsimp only [op]
    rw [Equiv.apply_symm_apply e, Equiv.apply_symm_apply e]
  rcases boolMulTable_leftComm_classification _ _ _ _ hass hlcB with
    ⟨f, hbij, hmul⟩ | ⟨f, hbij, hmul⟩ | ⟨f, hbij, hmul⟩ | ⟨f, hbij, hmul⟩
  · refine Or.inl ⟨{
      toEquiv := e.symm.trans (Equiv.ofBijective f hbij)
      map_mul' := fun x y ↦ by
        change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
        rw [← hxy, hop_eq, hmul] }⟩
  · refine Or.inr <| Or.inl ⟨{
      toEquiv := e.symm.trans (Equiv.ofBijective f hbij)
      map_mul' := fun x y ↦ by
        change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
        rw [← hxy, hop_eq, hmul] }⟩
  · refine Or.inr <| Or.inr <| Or.inl ⟨{
      toEquiv := e.symm.trans (Equiv.ofBijective f hbij)
      map_mul' := fun x y ↦ by
        change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
        rw [← hxy, hop_eq, hmul] }⟩
  · refine Or.inr <| Or.inr <| Or.inr ⟨{
      toEquiv := e.symm.trans (Equiv.ofBijective f hbij)
      map_mul' := fun x y ↦ by
        change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
        rw [← hxy, hop_eq, hmul] }⟩

end MedialAndQuotient

end Papers.arxiv_2310_10281
