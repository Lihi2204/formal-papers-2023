module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "$\phi$-$(k,n)$-absorbing
   and $\phi$-$(k,n)$-absorbing primary hyperideals in a krasner $(m,n)$-hyperring",
   arXiv:2305.00364v1, https://arxiv.org/abs/2305.00364. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00364.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerMNLift
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Krasner $(2, 2)$-Hyperring Examples

This module formalizes Examples 3.2 and 4.3 from Mahdi Anbarloei,
"$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in a Krasner
$(m,n)$-hyperring" (`arXiv:2305.00364v1`), proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00364.ThreeElem`, `threeElemQ`, `threeElemPhi`,
  `example_threeElem_isPhiAbsorbing`: three-element Krasner $(2, 2)$-hyperring $R = \{0, 1, x\}$
  with $Q = \{0, x\}$ and $\phi(I) = g(I^{(2)})$.
- `Papers.arxiv_2305_00364.UnitInterval`, `unitIntervalPhi`, `unitIntervalHalf`,
  `example_unitIntervalHalf_isPhiAbsorbingPrimary`,
  `example_unitIntervalHalf_not_isPhiAbsorbing`: unit-interval Krasner $(2, 2)$-hyperring
  $R = [0, 1]$ separating $\phi$-$(2, 2)$-absorbing primary hyperideals from
  $\phi$-$(2, 2)$-absorbing hyperideals.

## Source correspondence

- `main.tex` (`arXiv:2305.00364v1`):
  - Section 3, Example 3.2 (L176--200): `ThreeElem`, `threeElem_nonSingleValued`, `threeElemQ`,
    `threeElemPhi`, `threeElemPhi_threeElemQ`, `example_threeElem_isPhiAbsorbing`.
  - Section 4, Example 4.3 (`\label{exa2}`, L279--284): `UnitInterval`,
    `unitInterval_nonSingleValued`, `unitIntervalPhi`, `unitIntervalHalf`, `unitIntervalPhi_half`,
    `mem_radical_unitIntervalHalf`, `example_unitIntervalHalf_isPhiAbsorbingPrimary`,
    `example_unitIntervalHalf_not_isPhiAbsorbing`.

## Formalization Notes

None in the two examples formalized here; see `Papers/arxiv_2305_00364/Counterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_00364

open Hyperstructure

private lemma hadd2_ofCommKrasnerHyperring {R : Type*} [CommKrasnerHyperring R]
    (a : Fin 2 → R) :
    @CanonicalMAryHypergroup.hadd 2 R
      (CommKrasnerMNHyperring.ofCommKrasnerHyperring 2 2 le_rfl le_rfl R).toCanonicalMAryHypergroup
      a = HyperAdd.hadd (a 0) (a 1) := by
  let hMN := CommKrasnerMNHyperring.ofCommKrasnerHyperring 2 2 le_rfl le_rfl R
  have ha : a = pairPad (m := 2)
      (@OfNat.ofNat R 0 (@Zero.toOfNat0 R hMN.toZero)) (a 0) (a 1) := by
    funext i; fin_cases i <;> simp [pairPad_apply]
  have hbin := CommKrasnerMNHyperring.ofCommKrasnerHyperring_binAdd le_rfl le_rfl (a 0) (a 1)
  rwa [binAdd_def, ← ha] at hbin

private lemma firstSub_two_two_eq : firstSub 2 2 = ({0, 1} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [firstSub_def]

private lemma card_two_fin3_eq :
    ∀ S : Finset (Fin 3), S.card = 2 → S = {0, 1} ∨ S = {1, 2} ∨ S = {0, 2} := by
  decide

/-! ### Section 1: Three-Element Krasner $(2, 2)$-Hyperring $R = \{0, 1, x\}$ -/

/-- Carrier of the three-element Krasner hyperring $\{0, 1, x\}$. -/
inductive ThreeElem : Type
  | zero : ThreeElem
  | one : ThreeElem
  | x : ThreeElem
  deriving DecidableEq

/-- Finite enumeration of `ThreeElem`. -/
instance instFintypeThreeElem : Fintype ThreeElem where
  elems := {.zero, .one, .x}
  complete a := by cases a <;> simp

private lemma exists_threeElem {P : ThreeElem → Prop} :
    (∃ u : ThreeElem, P u) ↔ P .zero ∨ P .one ∨ P .x :=
  ⟨fun ⟨u, hu⟩ ↦ by cases u <;> simp [hu],
   fun h ↦ by rcases h with h | h | h; exacts [⟨.zero, h⟩, ⟨.one, h⟩, ⟨.x, h⟩]⟩

/-- Binary hyperaddition on `ThreeElem`: `0` is the scalar identity, `1 + 1 = univ`,
`1 + x = x + 1 = {1}`, and `x + x = {0, x}`. -/
@[expose]
def threeElemHadd : ThreeElem → ThreeElem → Set ThreeElem
  | .zero, b => {b}
  | .one, .zero => {.one}
  | .one, .one => Set.univ
  | .one, .x => {.one}
  | .x, .zero => {.x}
  | .x, .one => {.one}
  | .x, .x => {.zero, .x}

/-- Binary multiplication on `ThreeElem`: `0` absorbs, `1` is the identity, and `x * x = 0`. -/
@[expose]
def threeElemMul : ThreeElem → ThreeElem → ThreeElem
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | .x, .x => .zero

/-- Scalar zero on `ThreeElem`. -/
instance instZeroThreeElem : Zero ThreeElem := ⟨.zero⟩

/-- Scalar identity on `ThreeElem`. -/
instance instOneThreeElem : One ThreeElem := ⟨.one⟩

/-- Self-inverse negation `-a = a` on `ThreeElem`. -/
instance instNegThreeElem : Neg ThreeElem := ⟨fun a ↦ a⟩

/-- Multiplication on `ThreeElem`. -/
instance instMulThreeElem : Mul ThreeElem := ⟨threeElemMul⟩

/-- Binary hyperaddition instance on `ThreeElem`. -/
instance instHyperAddThreeElem : HyperAdd ThreeElem := ⟨threeElemHadd⟩

@[simp]
lemma hadd_threeElem_one_one : HyperAdd.hadd ThreeElem.one ThreeElem.one = Set.univ := by rfl

/-- Binary commutative Krasner hyperring structure on `ThreeElem`. -/
instance instCommKrasnerHyperringThreeElem : CommKrasnerHyperring ThreeElem where
  hadd_nonempty a b := by
    cases a <;> cases b
    exacts [⟨.zero, rfl⟩, ⟨.one, rfl⟩, ⟨.x, rfl⟩, ⟨.one, rfl⟩, ⟨.zero, trivial⟩,
      ⟨.one, rfl⟩, ⟨.x, rfl⟩, ⟨.one, rfl⟩, ⟨.zero, Or.inl rfl⟩]
  hadd_assoc a b c := by
    ext w
    rw [mem_haddRight_iff, mem_haddLeft_iff]
    change (∃ u, u ∈ threeElemHadd a b ∧ w ∈ threeElemHadd u c) ↔
      (∃ v, v ∈ threeElemHadd b c ∧ w ∈ threeElemHadd a v)
    simp only [exists_threeElem]
    cases a <;> cases b <;> cases c <;> cases w <;> simp [threeElemHadd]
  zero_hadd a := by cases a <;> rfl
  hadd_zero a := by cases a <;> rfl
  mem_hadd_rev {a b z} hz := by
    change z ∈ threeElemHadd a b at hz
    change a ∈ threeElemHadd z b ∧ b ∈ threeElemHadd a z
    cases a <;> cases b <;> cases z <;> simp [threeElemHadd] at hz ⊢
  hadd_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_hadd a b c := by
    ext w
    change (∃ u, u ∈ threeElemHadd b c ∧ threeElemMul a u = w) ↔
      w ∈ threeElemHadd (threeElemMul a b) (threeElemMul a c)
    simp only [exists_threeElem]
    cases a <;> cases b <;> cases c <;> cases w <;> simp [threeElemHadd, threeElemMul]
  hadd_mul a b c := by
    ext w
    change (∃ u, u ∈ threeElemHadd a b ∧ threeElemMul u c = w) ↔
      w ∈ threeElemHadd (threeElemMul a c) (threeElemMul b c)
    simp only [exists_threeElem]
    cases a <;> cases b <;> cases c <;> cases w <;> simp [threeElemHadd, threeElemMul]

/-- Canonical lifted commutative Krasner `(2, 2)`-hyperring structure on `ThreeElem`. -/
instance (priority := low) instCommKrasnerMNHyperringThreeElem :
    CommKrasnerMNHyperring 2 2 ThreeElem :=
  CommKrasnerMNHyperring.ofCommKrasnerHyperring 2 2 le_rfl le_rfl ThreeElem

/-- The hyperaddition on `ThreeElem` is genuinely multivalued (`1 + 1 = univ` is not a
subsingleton). -/
theorem threeElem_nonSingleValued :
    ¬ (CanonicalMAryHypergroup.hadd (m := 2) ![ThreeElem.one, ThreeElem.one]).Subsingleton := by
  intro hsub
  have hhadd : CanonicalMAryHypergroup.hadd (m := 2) ![ThreeElem.one, ThreeElem.one] =
      Set.univ := by
    rw [hadd2_ofCommKrasnerHyperring]; rfl
  have h0 : ThreeElem.zero ∈
      CanonicalMAryHypergroup.hadd (m := 2) ![ThreeElem.one, ThreeElem.one] := by
    rw [hhadd]; trivial
  have h1 : ThreeElem.one ∈
      CanonicalMAryHypergroup.hadd (m := 2) ![ThreeElem.one, ThreeElem.one] := by
    rw [hhadd]; trivial
  exact absurd (hsub h0 h1) (by decide)

/-- The proper hyperideal `Q = {0, x}` of `ThreeElem`. -/
def threeElemQ : Hyperideal 2 2 ThreeElem where
  carrier := {.zero, .x}
  zero_mem' := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl]; exact Or.inl rfl
  neg_mem' {a} ha := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_neg le_rfl le_rfl]; exact ha
  hadd_mem' {a} ha z hz := by
    have h0 := ha 0; have h1 := ha 1
    rw [hadd2_ofCommKrasnerHyperring] at hz
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rw [h0, h1] at hz <;> cases z <;> simp [HyperAdd.hadd, threeElemHadd] at hz ⊢
  hmul_mem' {a} i hi := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul le_rfl le_rfl, Fin.prod_univ_two]
    fin_cases i <;>
      (cases h0 : a 0 <;> cases h1 : a 1 <;>
        simp [h0, h1, HMul.hMul, Mul.mul, threeElemMul] at hi ⊢)

@[simp]
lemma mem_threeElemQ_iff {a : ThreeElem} :
    a ∈ threeElemQ ↔ a = .zero ∨ a = .x := Iff.rfl

/-- `threeElemQ` is a proper hyperideal of `ThreeElem`. -/
theorem threeElemQ_ne_top : threeElemQ ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem,
    CommKrasnerMNHyperring.ofCommKrasnerHyperring_one le_rfl le_rfl, mem_threeElemQ_iff]
  decide

private lemma threeElem_hmulSet_sq_eq (I : Hyperideal 2 2 ThreeElem) :
    hmulSet (m := 2) (fun _ : Fin 2 ↦ (I : Set ThreeElem)) =
      {w : ThreeElem | w = .zero ∨ .one ∈ I} := by
  ext z
  simp only [mem_hmulSet, Set.mem_ofPred]
  by_cases h1 : ThreeElem.one ∈ I
  · simp only [h1, or_true, iff_true]
    refine ⟨![.one, z], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact h1
      · have h1' : @OfNat.ofNat ThreeElem 1
            instCommKrasnerMNHyperringThreeElem.toOne.toOfNat1 ∈ I := by
          rwa [CommKrasnerMNHyperring.ofCommKrasnerHyperring_one le_rfl le_rfl]
        rw [Hyperideal.eq_top_iff_one_mem.mpr h1']; exact Hyperideal.mem_top z
    · rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul le_rfl le_rfl, Fin.prod_univ_two]
      cases z <;> rfl
  · simp only [h1, or_false]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha0 := ha 0; have ha1 := ha 1
      rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul le_rfl le_rfl, Fin.prod_univ_two]
      cases h0 : a 0 <;> cases h1a : a 1 <;> (rw [h0] at ha0; rw [h1a] at ha1)
      all_goals first | exact absurd ha0 h1 | exact absurd ha1 h1 | rfl
    · rintro rfl
      have hzI : ThreeElem.zero ∈ I := by
        have h := I.zero_mem
        rwa [CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl] at h
      refine ⟨![.zero, .zero], fun i ↦ by fin_cases i <;> exact hzI, ?_⟩
      rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul le_rfl le_rfl, Fin.prod_univ_two]
      rfl

/-- The square hyperideal $g(I^{(2)})$ of a hyperideal `I` in `ThreeElem`. -/
def threeElemSqIdeal (I : Hyperideal 2 2 ThreeElem) : Hyperideal 2 2 ThreeElem where
  carrier := hmulSet (m := 2) (fun _ : Fin 2 ↦ (I : Set ThreeElem))
  zero_mem' := by
    rw [threeElem_hmulSet_sq_eq,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl]
    exact Or.inl rfl
  neg_mem' {a} ha := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_neg le_rfl le_rfl]; exact ha
  hadd_mem' {a} ha z hz := by
    rw [threeElem_hmulSet_sq_eq] at ha ⊢
    rw [hadd2_ofCommKrasnerHyperring] at hz
    by_cases h1 : ThreeElem.one ∈ I
    · exact Or.inr h1
    · have h0 : a 0 = .zero := (ha 0).resolve_right h1
      have h1' : a 1 = .zero := (ha 1).resolve_right h1
      rw [h0, h1'] at hz; exact Or.inl hz
  hmul_mem' {a} i hi := by
    rw [threeElem_hmulSet_sq_eq] at hi ⊢
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul le_rfl le_rfl]
    rcases hi with hi0 | h1
    · exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
    · exact Or.inr h1

/-- The hyperideal function $\phi(I) = g(I^{(2)})$ on `ThreeElem`. -/
def threeElemPhi : HyperidealFn 2 2 ThreeElem :=
  fun I ↦ some (threeElemSqIdeal I)

/-- Evaluating `threeElemPhi` at `threeElemQ = {0, x}` yields `some ⊥`. -/
theorem threeElemPhi_threeElemQ : threeElemPhi threeElemQ = some ⊥ := by
  simp only [threeElemPhi, Option.some.injEq]
  ext z
  have h1 : ThreeElem.one ∉ threeElemQ := by rw [mem_threeElemQ_iff]; decide
  change z ∈ hmulSet (m := 2) (fun _ : Fin 2 ↦ (threeElemQ : Set ThreeElem)) ↔
    z ∈ (⊥ : Hyperideal 2 2 ThreeElem)
  rw [threeElem_hmulSet_sq_eq, Set.mem_ofPred, Hyperideal.mem_bot,
    CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl]
  exact or_iff_left h1

/-- In `ThreeElem`, the hyperideal `Q = {0, x}` is `φ-(2, 2)`-absorbing for
`φ(I) = g(I^{(2)})`. -/
theorem example_threeElem_isPhiAbsorbing : IsPhiAbsorbing threeElemPhi 2 threeElemQ := by
  rw [isPhiAbsorbing_iff]
  refine ⟨threeElemQ_ne_top, fun r hr _ ↦ ?_⟩
  have hprod : r 0 * r 1 * r 2 ∈ threeElemQ := by
    rwa [CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter le_rfl le_rfl 2 r,
      Fin.prod_univ_three] at hr
  have hpair : ∀ i j : Fin 3, i ≠ j →
      CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) ({i, j} : Finset (Fin 3)) r =
        r i * r j := fun i j hij ↦ by
    rw [CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
      CommKrasnerMNHyperring.finsetProd_singleton]
    exact CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul le_rfl le_rfl (r i) (r j)
  by_cases hr0 : r 0 ∈ threeElemQ
  · refine ⟨{0, 1}, by decide, ?_⟩
    rw [hpair 0 1 (by decide),
      ← CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul le_rfl le_rfl]
    exact threeElemQ.binMul_mem_right (r 1) hr0
  · refine ⟨{1, 2}, by decide, ?_⟩
    rw [hpair 1 2 (by decide)]
    have h0eq : r 0 = 1 := by
      rw [mem_threeElemQ_iff] at hr0
      cases h : r 0 <;> simp [h] at hr0; rfl
    rwa [h0eq, one_mul] at hprod

/-! ### Section 2: Unit-Interval Krasner $(2, 2)$-Hyperring $R = [0, 1]$ -/

/-- Carrier of the unit-interval Krasner hyperring $[0, 1] \subseteq \mathbb{R}$. -/
@[ext]
structure UnitInterval : Type where
  /-- Underlying real coordinate in $[0, 1]$. -/
  val : ℝ
  /-- Nonnegativity `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace UnitInterval

/-- Scalar zero `0 ∈ [0, 1]`. -/
instance instZero : Zero UnitInterval := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- Scalar identity `1 ∈ [0, 1]`. -/
instance instOne : One UnitInterval := ⟨⟨1, zero_le_one, le_rfl⟩⟩

/-- Self-inverse negation `-a = a` on `UnitInterval`. -/
instance instNeg : Neg UnitInterval := ⟨fun a ↦ a⟩

/-- Usual real multiplication restricted to `UnitInterval`. -/
instance instMul : Mul UnitInterval where
  mul a b := ⟨a.val * b.val, mul_nonneg a.nonneg b.nonneg,
    (mul_le_of_le_one_left b.nonneg a.le_one).trans b.le_one⟩

@[simp] lemma val_zero : (0 : UnitInterval).val = 0 := by rfl
@[simp] lemma val_one : (1 : UnitInterval).val = 1 := by rfl
@[simp] lemma val_neg (a : UnitInterval) : (-a).val = a.val := by rfl
@[simp] lemma val_mul (a b : UnitInterval) : (a * b).val = a.val * b.val := by rfl

/-- Commutative monoid-with-zero structure on `UnitInterval`. -/
instance instCommMonoidWithZero : CommMonoidWithZero UnitInterval where
  mul_assoc a b c := UnitInterval.ext (mul_assoc a.val b.val c.val)
  one_mul a := UnitInterval.ext (one_mul a.val)
  mul_one a := UnitInterval.ext (mul_one a.val)
  mul_comm a b := UnitInterval.ext (mul_comm a.val b.val)
  zero_mul a := UnitInterval.ext (zero_mul a.val)
  mul_zero a := UnitInterval.ext (mul_zero a.val)

@[simp] lemma val_pow (a : UnitInterval) (n : ℕ) : (a ^ n).val = a.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, val_mul, ih]

@[simp] lemma val_prod {ι : Type*} (s : Finset ι) (f : ι → UnitInterval) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, val_mul, ih]

/-- Binary hyperaddition on `UnitInterval`: `a ⊕ a = [0, a]` and `a ⊕ b = {max a b}` for
`a ≠ b`. -/
noncomputable instance instHyperAdd : HyperAdd UnitInterval where
  hadd a b := {z | (a = b ∧ z.val ≤ a.val) ∨ (a ≠ b ∧ z.val = max a.val b.val)}

lemma mem_hadd_iff (a b z : UnitInterval) :
    z ∈ HyperAdd.hadd a b ↔
      (a.val = b.val ∧ z.val ≤ a.val) ∨
      (a.val = z.val ∧ b.val ≤ a.val) ∨
      (b.val = z.val ∧ a.val ≤ b.val) := by
  change ((a = b ∧ z.val ≤ a.val) ∨ (a ≠ b ∧ z.val = max a.val b.val)) ↔ _
  by_cases hab : a = b
  · subst hab; simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact ⟨Or.inl, fun h ↦ by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith⟩
  · simp only [hab, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    rcases lt_or_gt_of_ne (fun h : a.val = b.val ↦ hab (UnitInterval.ext h)) with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt)]
      exact ⟨fun h ↦ Or.inr (Or.inr ⟨h.symm, le_of_lt hlt⟩),
        fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, h2⟩ | ⟨h, _⟩ <;> linarith⟩
    · rw [max_eq_left (le_of_lt hgt)]
      exact ⟨fun h ↦ Or.inr (Or.inl ⟨h.symm, le_of_lt hgt⟩),
        fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h2⟩ <;> linarith⟩

/-- Pairwise maximum in `UnitInterval`. -/
def maxElem (a b : UnitInterval) : UnitInterval :=
  ⟨max a.val b.val, le_max_of_le_left a.nonneg, max_le a.le_one b.le_one⟩

@[simp] lemma val_maxElem (a b : UnitInterval) : (maxElem a b).val = max a.val b.val := by rfl

lemma maxElem_mem_hadd (a b : UnitInterval) : maxElem a b ∈ HyperAdd.hadd a b := by
  rw [mem_hadd_iff, val_maxElem]
  rcases le_total a.val b.val with h | h
  · exact Or.inr (Or.inr ⟨(max_eq_right h).symm, h⟩)
  · exact Or.inr (Or.inl ⟨(max_eq_left h).symm, h⟩)

private lemma mem_haddRight_iff_four (a b c d : UnitInterval) :
    d ∈ haddRight (HyperAdd.hadd a b) c ↔
      (a.val = b.val ∧ c.val ≤ a.val ∧ d.val ≤ a.val) ∨
      (a.val = c.val ∧ b.val ≤ a.val ∧ d.val ≤ a.val) ∨
      (a.val = d.val ∧ b.val ≤ a.val ∧ c.val ≤ a.val) ∨
      (b.val = c.val ∧ a.val ≤ b.val ∧ d.val ≤ b.val) ∨
      (b.val = d.val ∧ a.val ≤ b.val ∧ c.val ≤ b.val) ∨
      (c.val = d.val ∧ a.val ≤ c.val ∧ b.val ≤ c.val) := by
  rw [mem_haddRight_iff]
  constructor
  · rintro ⟨u, hu, hd⟩
    rw [mem_hadd_iff] at hu hd
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hd with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h1, by linarith, by linarith⟩
    · exact Or.inl ⟨h1, by linarith, by linarith⟩
    · rcases le_total a.val c.val with hac | hca
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, hac, by linarith⟩))))
      · exact Or.inl ⟨h1, hca, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, h2, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h2, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h2, by linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h2, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩))))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨maxElem c d, (mem_hadd_iff _ _ _).mpr (Or.inl ⟨h1, max_le h2 h3⟩), ?_⟩
      rw [mem_hadd_iff, val_maxElem]
      rcases le_total c.val d.val with hcd | hdc
      · exact Or.inr (Or.inl ⟨max_eq_right hcd, by rw [max_eq_right hcd]; exact hcd⟩)
      · exact Or.inl ⟨max_eq_left hdc, by rw [max_eq_left hdc]; exact hdc⟩
    · exact ⟨a, (mem_hadd_iff a b a).mpr (Or.inr (Or.inl ⟨rfl, h2⟩)),
        (mem_hadd_iff a c d).mpr (Or.inl ⟨h1, h3⟩)⟩
    · exact ⟨a, (mem_hadd_iff a b a).mpr (Or.inr (Or.inl ⟨rfl, h2⟩)),
        (mem_hadd_iff a c d).mpr (Or.inr (Or.inl ⟨h1, h3⟩))⟩
    · exact ⟨b, (mem_hadd_iff a b b).mpr (Or.inr (Or.inr ⟨rfl, h2⟩)),
        (mem_hadd_iff b c d).mpr (Or.inl ⟨h1, h3⟩)⟩
    · exact ⟨b, (mem_hadd_iff a b b).mpr (Or.inr (Or.inr ⟨rfl, h2⟩)),
        (mem_hadd_iff b c d).mpr (Or.inr (Or.inl ⟨h1, h3⟩))⟩
    · exact ⟨maxElem a b, maxElem_mem_hadd a b,
        (mem_hadd_iff _ c d).mpr (Or.inr (Or.inr ⟨h1, max_le h2 h3⟩))⟩

lemma hadd_comm_eq (a b : UnitInterval) : HyperAdd.hadd a b = HyperAdd.hadd b a := by
  ext z; simp only [mem_hadd_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals first
    | exact Or.inl ⟨h1.symm, by linarith⟩
    | exact Or.inr (Or.inr ⟨h1, h2⟩)
    | exact Or.inr (Or.inl ⟨h1, h2⟩)

lemma mul_hadd_eq (x y z : UnitInterval) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  ext w; simp only [Set.mem_image, mem_hadd_iff]
  by_cases hx0 : x.val = 0
  · constructor
    · rintro ⟨_, _, rfl⟩; simp [val_mul, hx0]
    · intro hw; simp only [val_mul, hx0, zero_mul] at hw
      have hw0 : w.val = 0 := by
        have := w.nonneg; rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      exact ⟨maxElem y z, (mem_hadd_iff _ _ _).mp (maxElem_mem_hadd y z),
        UnitInterval.ext (by simp [val_mul, hx0, hw0])⟩
  · have hxpos : 0 < x.val := lt_of_le_of_ne x.nonneg (Ne.symm hx0)
    constructor
    · rintro ⟨u, hu, rfl⟩; simp only [val_mul]
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], mul_le_mul_of_nonneg_left h2 x.nonneg⟩
      · exact Or.inr (Or.inl ⟨by rw [h1], mul_le_mul_of_nonneg_left h2 x.nonneg⟩)
      · exact Or.inr (Or.inr ⟨by rw [h1], mul_le_mul_of_nonneg_left h2 x.nonneg⟩)
    · intro hw; simp only [val_mul] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hdiv : w.val / x.val ≤ y.val := (div_le_iff₀' hxpos).mpr h2
        exact ⟨⟨w.val / x.val, div_nonneg w.nonneg x.nonneg, hdiv.trans y.le_one⟩,
          Or.inl ⟨mul_left_cancel₀ hx0 h1, hdiv⟩, UnitInterval.ext (mul_div_cancel₀ w.val hx0)⟩
      · exact ⟨y, Or.inr (Or.inl ⟨rfl, le_of_mul_le_mul_left h2 hxpos⟩), UnitInterval.ext h1⟩
      · exact ⟨z, Or.inr (Or.inr ⟨rfl, le_of_mul_le_mul_left h2 hxpos⟩), UnitInterval.ext h1⟩

private lemma zero_hadd_eq (a : UnitInterval) : HyperAdd.hadd 0 a = {a} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ UnitInterval.ext ?_, fun hza ↦ by
    rw [hza]; exact Or.inr (Or.inr ⟨rfl, a.nonneg⟩)⟩
  simp only [val_zero] at h
  have := a.nonneg; have := z.nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Binary commutative Krasner hyperring structure on `UnitInterval`. -/
noncomputable instance instCommKrasnerHyperring : CommKrasnerHyperring UnitInterval where
  hadd_nonempty a b := ⟨maxElem a b, maxElem_mem_hadd a b⟩
  hadd_comm a b := by exact hadd_comm_eq a b
  hadd_assoc a b c := by
    ext d
    have hleft : d ∈ haddLeft a (HyperAdd.hadd b c) ↔ d ∈ haddRight (HyperAdd.hadd b c) a := by
      simp only [mem_haddLeft_iff, mem_haddRight_iff, hadd_comm_eq a]
    rw [hleft, mem_haddRight_iff_four, mem_haddRight_iff_four]
    constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, by linarith, by linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by linarith, by linarith⟩))))
    · exact Or.inl ⟨h1, by linarith, by linarith⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩)))
    · exact Or.inl ⟨h1.symm, by linarith, by linarith⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩))))
    · exact Or.inr (Or.inl ⟨h1.symm, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by linarith, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩))
  zero_hadd a := by exact zero_hadd_eq a
  hadd_zero a := by exact (hadd_comm_eq a 0).trans (zero_hadd_eq a)
  mem_hadd_rev {a b z} hz := by
    rw [mem_hadd_iff] at hz
    refine ⟨(mem_hadd_iff z (-b) a).mpr ?_, (mem_hadd_iff (-a) z b).mpr ?_⟩ <;>
      simp only [val_neg]
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1.symm, by linarith⟩)
      · exact Or.inr (Or.inl ⟨h1.symm, by linarith⟩)
      · exact Or.inl ⟨h1.symm, by linarith⟩
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, by linarith⟩)
      · exact Or.inl ⟨h1, by linarith⟩
      · exact Or.inr (Or.inr ⟨h1.symm, by linarith⟩)
  mul_hadd := mul_hadd_eq
  hadd_mul x y z := by
    have hmul : (fun u : UnitInterval ↦ u * z) = (z * ·) := funext fun u ↦ mul_comm u z
    rw [hmul, mul_comm x z, mul_comm y z]; exact mul_hadd_eq z x y

/-- Canonical lifted commutative Krasner `(2, 2)`-hyperring structure on `UnitInterval`. -/
noncomputable instance (priority := low) instCommKrasnerMNHyperring :
    CommKrasnerMNHyperring 2 2 UnitInterval :=
  CommKrasnerMNHyperring.ofCommKrasnerHyperring 2 2 le_rfl le_rfl UnitInterval

end UnitInterval

/-- Hyperaddition on `UnitInterval` is genuinely multivalued (`1 ⊕ 1 = [0, 1]` contains both `0`
and `1`). -/
theorem unitInterval_nonSingleValued :
    ¬ (CanonicalMAryHypergroup.hadd (m := 2) ![(1 : UnitInterval), 1]).Subsingleton := by
  intro hsub
  let z0 : UnitInterval := ⟨0, le_rfl, zero_le_one⟩
  have hz0 : z0 ∈ CanonicalMAryHypergroup.hadd (m := 2) ![(1 : UnitInterval), 1] := by
    rw [hadd2_ofCommKrasnerHyperring, UnitInterval.mem_hadd_iff]
    exact Or.inl ⟨rfl, by norm_num [z0]⟩
  have hz1 : (1 : UnitInterval) ∈
      CanonicalMAryHypergroup.hadd (m := 2) ![(1 : UnitInterval), 1] := by
    rw [hadd2_ofCommKrasnerHyperring, UnitInterval.mem_hadd_iff]
    exact Or.inl ⟨rfl, le_rfl⟩
  exact (fun h : z0 = 1 ↦ zero_ne_one (congrArg UnitInterval.val h)) (hsub hz0 hz1)

/-- Every hyperideal `I` of `UnitInterval` is downward closed (`x ∈ I` and `y ≤ x` imply
`y ∈ I`). -/
theorem unitInterval_hyperideal_downward (I : Hyperideal 2 2 UnitInterval)
    {x y : UnitInterval} (hx : x ∈ I) (hyx : y.val ≤ x.val) : y ∈ I :=
  I.binAdd_mem hx hx <| by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_binAdd le_rfl le_rfl,
      UnitInterval.mem_hadd_iff]
    exact Or.inl ⟨rfl, hyx⟩

private noncomputable def unitIntervalHyperidealOfDownward (S : Set UnitInterval)
    (h0 : (0 : UnitInterval) ∈ S)
    (hdown : ∀ {z w : UnitInterval}, z ∈ S → w.val ≤ z.val → w ∈ S) :
    Hyperideal 2 2 UnitInterval where
  carrier := S
  zero_mem' := by rwa [CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl]
  neg_mem' ha := by rwa [CommKrasnerMNHyperring.ofCommKrasnerHyperring_neg le_rfl le_rfl]
  hadd_mem' {a} ha z hz := by
    rw [hadd2_ofCommKrasnerHyperring, UnitInterval.mem_hadd_iff] at hz
    rcases hz with ⟨_, hzle⟩ | ⟨hzeq, _⟩ | ⟨hzeq, _⟩
    · exact hdown (ha 0) hzle
    · exact hdown (ha 0) (le_of_eq hzeq.symm)
    · exact hdown (ha 1) (le_of_eq hzeq.symm)
  hmul_mem' {a} i hi := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul le_rfl le_rfl, Fin.prod_univ_two]
    fin_cases i
    · exact hdown hi (mul_le_of_le_one_right (a 0).nonneg (a 1).le_one)
    · exact hdown hi (mul_le_of_le_one_left (a 1).nonneg (a 0).le_one)

/-- The $(k + 1)$-fold product hyperideal $g(I^{(k + 1)})$ in `UnitInterval`. -/
noncomputable def unitIntervalPowerIdeal (I : Hyperideal 2 2 UnitInterval) (k : ℕ) :
    Hyperideal 2 2 UnitInterval :=
  have hzI : (0 : UnitInterval) ∈ I := by
    have h := I.zero_mem
    rwa [CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl] at h
  have hg : ∀ b : Fin (k * (2 - 1) + 1) → UnitInterval,
      gIter (m := 2) (n := 2) k b = ∏ j, b j :=
    CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter le_rfl le_rfl k
  have hzero_g : (0 : UnitInterval) ∈
      gIterSet (m := 2) (n := 2) k (fun _ ↦ (I : Set UnitInterval)) := by
    rw [mem_gIterSet]
    refine ⟨fun _ ↦ (0 : UnitInterval), fun _ ↦ hzI, ?_⟩
    rw [hg]; exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.succ_pos _⟩ : Fin _)) rfl
  unitIntervalHyperidealOfDownward
    (gIterSet (m := 2) (n := 2) k (fun _ ↦ (I : Set UnitInterval))) hzero_g fun {z w} hz hwz ↦ by
      rw [mem_gIterSet] at hz
      rcases hz with ⟨a, ha, rfl⟩
      rw [hg a] at hwz
      by_cases hz0 : (∏ j, a j).val = 0
      · have hw0 : w = (0 : UnitInterval) :=
          UnitInterval.ext (by have := w.nonneg; rw [UnitInterval.val_zero]; linarith)
        exact hw0 ▸ hzero_g
      · have hzpos : 0 < (∏ j, a j).val := lt_of_le_of_ne (∏ j, a j).nonneg (Ne.symm hz0)
        let s : UnitInterval :=
          ⟨w.val / (∏ j, a j).val, div_nonneg w.nonneg (le_of_lt hzpos),
            (div_le_one hzpos).mpr hwz⟩
        let j₀ : Fin (k * (2 - 1) + 1) := ⟨0, Nat.succ_pos _⟩
        let b : Fin (k * (2 - 1) + 1) → UnitInterval := Function.update a j₀ (s * a j₀)
        rw [mem_gIterSet]
        refine ⟨b, fun j ↦ ?_, ?_⟩
        · by_cases hj : j = j₀
          · subst hj; simp only [b, Function.update_self]
            exact unitInterval_hyperideal_downward I (ha j₀)
              (mul_le_of_le_one_left (a j₀).nonneg s.le_one)
          · simp [b, hj, ha j]
        · rw [hg]; apply UnitInterval.ext; rw [UnitInterval.val_prod]
          have hupd : ∏ j, (b j).val =
              (∏ j ∈ Finset.univ.erase j₀, (a j).val) * (s * a j₀).val := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (b j).val) (Finset.mem_univ j₀)]
            simp only [b, Function.update_self, mul_comm]
            exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
          have htot : (∏ j, a j).val =
              (a j₀).val * ∏ j ∈ Finset.univ.erase j₀, (a j).val := by
            rw [UnitInterval.val_prod,
              ← Finset.mul_prod_erase Finset.univ (fun j ↦ (a j).val) (Finset.mem_univ j₀)]
          rw [hupd, UnitInterval.val_mul]
          calc
            (∏ j ∈ Finset.univ.erase j₀, (a j).val) * (s.val * (a j₀).val)
              = s.val * ((a j₀).val * ∏ j ∈ Finset.univ.erase j₀, (a j).val) := by ring
            _ = (w.val / (∏ j, a j).val) * (∏ j, a j).val := by rw [← htot]
            _ = w.val := div_mul_cancel₀ w.val hz0

/-- The hyperideal function $\phi(I) = \bigcap_{i = 1}^{\infty} g(I^{(i)})$ on `UnitInterval`. -/
noncomputable def unitIntervalPhi : HyperidealFn 2 2 UnitInterval :=
  fun I ↦ some (sInf (Set.range (unitIntervalPowerIdeal I)))

/-- The hyperideal $Q = [0, 1 / 2]$ in `UnitInterval`. -/
noncomputable def unitIntervalHalf : Hyperideal 2 2 UnitInterval :=
  unitIntervalHyperidealOfDownward {a : UnitInterval | a.val ≤ 1 / 2} (by simp)
    (fun hz hwz ↦ hwz.trans hz)

@[simp]
lemma mem_unitIntervalHalf_iff {a : UnitInterval} :
    a ∈ unitIntervalHalf ↔ a.val ≤ 1 / 2 := Iff.rfl

/-- `unitIntervalHalf` is a proper hyperideal of `UnitInterval`. -/
theorem unitIntervalHalf_ne_top : unitIntervalHalf ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem,
    CommKrasnerMNHyperring.ofCommKrasnerHyperring_one le_rfl le_rfl,
    mem_unitIntervalHalf_iff, UnitInterval.val_one]
  norm_num

private lemma prod_val_le_half_pow :
    ∀ (M : ℕ) (f : Fin M → UnitInterval),
      (∀ j, (f j).val ≤ 1 / 2) → (∏ j : Fin M, (f j).val) ≤ (1 / 2 : ℝ) ^ M
  | 0, _, _ => by simp
  | M + 1, f, hf => by
    rw [Fin.prod_univ_succ, pow_succ', ← UnitInterval.val_prod]
    exact mul_le_mul (hf 0)
      (by rw [UnitInterval.val_prod]; exact prod_val_le_half_pow M _ (fun i ↦ hf i.succ))
      (∏ i : Fin M, f i.succ).nonneg (by norm_num)

/-- Evaluating `unitIntervalPhi` at $Q = [0, 1 / 2]$ yields `some ⊥`. -/
theorem unitIntervalPhi_half : unitIntervalPhi unitIntervalHalf = some ⊥ := by
  simp only [unitIntervalPhi, Option.some.injEq]
  ext z; rw [Hyperideal.mem_sInf, Hyperideal.mem_bot]
  refine ⟨fun hz ↦ ?_, by
    rintro rfl _ ⟨k, rfl⟩; exact (unitIntervalPowerIdeal unitIntervalHalf k).zero_mem⟩
  by_contra hne
  rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl] at hne
  have hzpos : 0 < z.val := lt_of_le_of_ne z.nonneg fun h ↦ hne (UnitInterval.ext h.symm)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hzpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem : z ∈ unitIntervalPowerIdeal unitIntervalHalf k := hz _ ⟨k, rfl⟩
  change z ∈ gIterSet (m := 2) (n := 2) k (fun _ ↦ (unitIntervalHalf : Set UnitInterval)) at hmem
  rcases mem_gIterSet.mp hmem with ⟨a, ha, rfl⟩
  have hval : (gIter (m := 2) (n := 2) k a).val ≤ (1 / 2 : ℝ) ^ (k * (2 - 1) + 1) := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter le_rfl le_rfl k a,
      UnitInterval.val_prod]
    exact prod_val_le_half_pow _ a ha
  have hidx : k * (2 - 1) + 1 = k + 1 := by omega
  rw [hidx, pow_succ] at hval
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  linarith

/-- The radical of $Q = [0, 1 / 2]$ in `UnitInterval` is $[0, 1)$. -/
theorem mem_radical_unitIntervalHalf (a : UnitInterval) :
    a ∈ unitIntervalHalf.radical ↔ a.val < 1 := by
  rw [Hyperideal.mem_radical_iff_binPow]
  constructor
  · rintro ⟨t, _, ht⟩
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_binPow le_rfl le_rfl,
      mem_unitIntervalHalf_iff, UnitInterval.val_pow] at ht
    exact lt_of_le_of_ne a.le_one fun h1 ↦ by rw [h1, one_pow] at ht; linarith
  · intro hlt
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hlt
    have ht0 : 0 < t := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero] at ht; linarith
    refine ⟨t, ht0, ?_⟩
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_binPow le_rfl le_rfl,
      mem_unitIntervalHalf_iff, UnitInterval.val_pow]
    exact le_of_lt ht

/-- In `UnitInterval`, $Q = [0, 1 / 2]$ is a $\phi$-$(2, 2)$-absorbing primary hyperideal for
$\phi(I) = \bigcap_{i = 1}^{\infty} g(I^{(i)})$. -/
theorem example_unitIntervalHalf_isPhiAbsorbingPrimary :
    IsPhiAbsorbingPrimary unitIntervalPhi 2 unitIntervalHalf := by
  rw [isPhiAbsorbingPrimary_iff]
  refine ⟨unitIntervalHalf_ne_top, fun r hr _ ↦ ?_⟩
  by_cases hfirst :
      CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) (firstSub 2 2) r ∈ unitIntervalHalf
  · exact Or.inl hfirst
  · right
    have hpair : ∀ i j : Fin 3, i ≠ j →
        CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) ({i, j} : Finset (Fin 3)) r =
          r i * r j := fun i j hij ↦ by
      rw [CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
        CommKrasnerMNHyperring.finsetProd_singleton]
      exact CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul le_rfl le_rfl (r i) (r j)
    rw [firstSub_two_two_eq, hpair 0 1 (by decide), mem_unitIntervalHalf_iff, UnitInterval.val_mul,
      not_le] at hfirst
    rw [mem_unitIntervalHalf_iff,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter le_rfl le_rfl,
      UnitInterval.val_prod, Fin.prod_univ_three] at hr
    have hr2_lt : (r 2).val < 1 :=
      lt_of_le_of_ne (r 2).le_one fun h1 ↦ by rw [h1, mul_one] at hr; linarith
    refine ⟨{1, 2}, by decide, by rw [firstSub_two_two_eq]; decide, ?_⟩
    rw [hpair 1 2 (by decide), mem_radical_unitIntervalHalf, UnitInterval.val_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (r 2).nonneg (r 1).le_one) hr2_lt

/-- In `UnitInterval`, $Q = [0, 1 / 2]$ is not $\phi$-$(2, 2)$-absorbing for
$\phi(I) = \bigcap_{i = 1}^{\infty} g(I^{(i)})$. -/
theorem example_unitIntervalHalf_not_isPhiAbsorbing :
    ¬ IsPhiAbsorbing unitIntervalPhi 2 unitIntervalHalf := by
  rw [isPhiAbsorbing_iff]
  rintro ⟨_, h⟩
  let a : UnitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let r : Fin 3 → UnitInterval := fun _ ↦ a
  have hg_val : (gIter (m := 2) (n := 2) 2 r).val = 27 / 64 := by
    rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter le_rfl le_rfl,
      UnitInterval.val_prod, Fin.prod_univ_three]
    norm_num [r, a]
  have hrQ : gIter (m := 2) (n := 2) 2 r ∈ unitIntervalHalf := by
    rw [mem_unitIntervalHalf_iff, hg_val]; norm_num
  have hr_nphi : gIter (m := 2) (n := 2) 2 r ∉ evalSet unitIntervalPhi unitIntervalHalf := by
    rw [evalSet_eq_coe_of_some unitIntervalPhi_half, SetLike.mem_coe, Hyperideal.mem_bot,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero le_rfl le_rfl]
    intro h0; have hval := congrArg UnitInterval.val h0
    rw [hg_val, UnitInterval.val_zero] at hval; norm_num at hval
  rcases h r hrQ hr_nphi with ⟨S, hScard, hSmem⟩
  have hpair : ∀ i j : Fin 3, i ≠ j →
      (CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) ({i, j} : Finset (Fin 3)) r).val =
        9 / 16 := fun i j hij ↦ by
    rw [CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
      CommKrasnerMNHyperring.finsetProd_singleton,
      CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul le_rfl le_rfl, UnitInterval.val_mul]
    norm_num [r, a]
  rw [mem_unitIntervalHalf_iff] at hSmem
  rcases card_two_fin3_eq S hScard with rfl | rfl | rfl
  · rw [hpair 0 1 (by decide)] at hSmem; norm_num at hSmem
  · rw [hpair 1 2 (by decide)] at hSmem; norm_num at hSmem
  · rw [hpair 0 2 (by decide)] at hSmem; norm_num at hSmem


end Papers.arxiv_2305_00364
