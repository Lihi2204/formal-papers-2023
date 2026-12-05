module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2303_00322.Syntax

import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Semirings, Kleene Algebras, KAT, and KAWT

This module formalizes the core algebraic structures from Sections 3–5 of
*Kleene Algebra With Tests for Weighted Programs* (`arXiv:2303.00322` by Igor Sedlár):

## Main definitions

- `Papers.arxiv_2303_00322.naturalLE`: the natural preorder `x ⪯ y ↔ ∃ z, x + z = y`
  (Definition 2, `main.tex:207-209`).
- `Papers.arxiv_2303_00322.CompleteSemiring` and `CompleteIdemSemiring`: complete semirings
  and complete idempotent semirings / quantales (Definition 2, `main.tex:193-206`).
- `Papers.arxiv_2303_00322.TropicalENat`, `LukasiewiczUnit`, and `BoolSemiring`: the tropical
  semiring `T = (ℕ∞, min, +, 0, ∞)`, the Łukasiewicz semiring `Ł = ([0, 1], max, ⊗, 1, 0)`
  (Example 2, `main.tex:211-225`), and the two-element Boolean semiring `Bo` (`main.tex:455`).
- `Papers.arxiv_2303_00322.StarContinuousKleeneAlgebra`: `*`-continuous Kleene algebras
  (Definition 5, `main.tex:275-287`), built on `Mathlib.Algebra.Order.Kleene.KleeneAlgebra`.
- `Papers.arxiv_2303_00322.TestSubalgebra`, `KleeneAlgebraWithTests`, `StarContinuousKAT`,
  `KAWT`, `StarContinuousKAWT`, `KAWTEquiv`, `KATEquiv`, `Valuation`, `ProgEquiv`:
  Kleene algebras with tests (Definition 6, `main.tex:307-315`) and Kleene algebras with weights
  and tests (Definition 7, `main.tex:363-373`).

## Main results

- `naturalLE_iff_le` / `naturalLE_iff_add_eq_right`: in idempotent semirings the natural order
  coincides with the semilattice order (`main.tex:209`).
- `kleeneAlgebraOfStarContinuous`: `*`-continuity implies Kozen's Kleene star axioms
  (`main.tex:785`).
- `kleeneRightIndTypo_trivial`: demonstrates that the typographical slip
  `y + z * x ≤ y → y * x∗ ≤ z` in `main.tex:281` forces `1 = 0` in any idempotent semiring.
- `TropicalENat.instCompleteIdemSemiring`, `LukasiewiczUnit.instCompleteIdemSemiring`,
  `BoolSemiring.instCompleteIdemSemiring`: complete idempotent semiring instances.
-/

public section

namespace Papers.arxiv_2303_00322

universe u

open scoped Computability

/-! ### Natural order on semirings (Definition 2, `main.tex:207-209`) -/

/-- The natural preorder `x ⪯ y ↔ ∃ z, x + z = y` on an additive structure (`main.tex:208`). -/
def naturalLE {S : Type*} [Add S] (x y : S) : Prop :=
  ∃ z, x + z = y

/-- In an idempotent semiring, the natural order coincides with the semilattice order `x ≤ y`
(`main.tex:209`). -/
theorem naturalLE_iff_le {S : Type*} [IdemSemiring S] {x y : S} :
    naturalLE x y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, rfl⟩
    exact le_self_add
  · intro h
    exact ⟨y, h.add_eq_right⟩

/-- In an idempotent semiring, the natural order satisfies `x ⪯ y ↔ x + y = y` (`main.tex:209`). -/
theorem naturalLE_iff_add_eq_right {S : Type*} [IdemSemiring S] {x y : S} :
    naturalLE x y ↔ x + y = y :=
  naturalLE_iff_le.trans add_eq_right_iff_le.symm

/-- In any `IdemSemiring`, the bottom element `⊥` coincides with `0`. -/
@[simp]
theorem idemSemiring_bot_eq_zero {S : Type*} [IdemSemiring S] : (⊥ : S) = 0 := by
  have h1 : (⊥ : S) + 0 = ⊥ := add_zero ⊥
  have h2 : (⊥ : S) + 0 = 0 := by rw [add_eq_sup, bot_sup_eq]
  exact h1.symm.trans h2

/-! ### Complete semirings and complete idempotent semirings (Definition 2, `main.tex:193-206`) -/

/-- A complete semiring in the sense of Kuich–Salomaa / Droste–Kuich–Vogler
(Definition 2, `main.tex:201-206`): a semiring equipped with an infinitary sum `csum` satisfying
complete commutative monoid laws and arbitrary left/right distributivity. -/
class CompleteSemiring (S : Type u) extends Semiring S where
  /-- Infinitary sum over an index family in universe `u`. -/
  csum : ∀ {ι : Type u}, (ι → S) → S
  /-- The empty sum is `0`. -/
  csum_empty : ∀ f : PEmpty.{u + 1} → S, csum f = 0
  /-- The singleton sum evaluates at the unique index. -/
  csum_unique : ∀ f : PUnit.{u + 1} → S, csum f = f PUnit.unit
  /-- Binary sums agree with semiring addition. -/
  csum_pbool : ∀ f : ULift.{u} Bool → S, csum f = f ⟨true⟩ + f ⟨false⟩
  /-- Infinitary sums are invariant under reindexing by equivalences. -/
  csum_equiv : ∀ {ι κ : Type u} (e : ι ≃ κ) (f : κ → S), csum (f ∘ e) = csum f
  /-- Partition / associativity law for infinitary sums. -/
  csum_sigma : ∀ {ι : Type u} {κ : ι → Type u} (f : (i : ι) → κ i → S),
    csum (fun p : Σ i, κ i ↦ f p.1 p.2) = csum (fun i ↦ csum (f i))
  /-- Left distributivity of multiplication over infinitary sums (`main.tex:203`). -/
  mul_csum : ∀ {ι : Type u} (x : S) (f : ι → S), x * csum f = csum (fun i ↦ x * f i)
  /-- Right distributivity of multiplication over infinitary sums (`main.tex:204`). -/
  csum_mul : ∀ {ι : Type u} (f : ι → S) (x : S), csum f * x = csum (fun i ↦ f i * x)

/-- In a complete semiring, the sum of an identically zero family is `0`. -/
theorem CompleteSemiring.csum_zero {S : Type u} [CompleteSemiring S] {ι : Type u} :
    CompleteSemiring.csum (fun _ : ι ↦ (0 : S)) = 0 := by
  have h := CompleteSemiring.mul_csum (0 : S) (fun _ : ι ↦ (0 : S))
  simpa only [zero_mul] using h.symm

/-- In a complete semiring, summing a family with at most one nonzero entry at `i₀`
equals `f i₀`. -/
theorem CompleteSemiring.csum_eq_single {S : Type u} [CompleteSemiring S] {ι : Type u}
    (f : ι → S) (i₀ : ι) (h0 : ∀ i, i ≠ i₀ → f i = 0) :
    CompleteSemiring.csum f = f i₀ := by
  classical
  let κ : ULift.{u} Bool → Type u :=
    fun b ↦ if b.down then PUnit.{u + 1} else {i : ι // i ≠ i₀}
  let e : (Σ b : ULift.{u} Bool, κ b) ≃ ι :=
    { toFun := fun p ↦ match p with
        | ⟨⟨true⟩, _⟩ => i₀
        | ⟨⟨false⟩, j⟩ => j.1
      invFun := fun i ↦ if hi : i = i₀ then ⟨⟨true⟩, PUnit.unit⟩ else ⟨⟨false⟩, ⟨i, hi⟩⟩
      left_inv := by
        rintro ⟨⟨b⟩, x⟩
        cases b
        · simp [x.2]
        · cases x; simp
      right_inv := by
        intro i
        by_cases hi : i = i₀
        · simp [hi]
        · simp [hi] }
  rw [← CompleteSemiring.csum_equiv e f]
  have hsig := CompleteSemiring.csum_sigma (κ := κ) (fun b x ↦ f (e ⟨b, x⟩))
  change CompleteSemiring.csum (fun p ↦ f (e p)) = f i₀
  rw [hsig, CompleteSemiring.csum_pbool]
  have ht : CompleteSemiring.csum (fun x : κ ⟨true⟩ ↦ f (e ⟨⟨true⟩, x⟩)) = f i₀ := by
    simpa [κ, e] using CompleteSemiring.csum_unique (fun _ : PUnit.{u + 1} ↦ f i₀)
  have hf : CompleteSemiring.csum (fun x : κ ⟨false⟩ ↦ f (e ⟨⟨false⟩, x⟩)) = 0 := by
    have hfun : (fun x : κ ⟨false⟩ ↦ f (e ⟨⟨false⟩, x⟩)) = fun _ ↦ (0 : S) := by
      funext x
      exact h0 x.1 x.2
    rw [hfun]
    exact CompleteSemiring.csum_zero
  exact (congrArg₂ (· + ·) ht hf).trans (add_zero _)

/-- In a complete semiring, infinitary sums commute with binary addition. -/
theorem CompleteSemiring.csum_add {S : Type u} [CompleteSemiring S] {ι : Type u} (f g : ι → S) :
    CompleteSemiring.csum (fun i ↦ f i + g i) =
      CompleteSemiring.csum f + CompleteSemiring.csum g := by
  have h1 : ∀ i, f i + g i = CompleteSemiring.csum (fun b : ULift.{u} Bool ↦
      if b.down then f i else g i) := fun i ↦ by
    rw [CompleteSemiring.csum_pbool]
    rfl
  simp_rw [h1]
  rw [← CompleteSemiring.csum_sigma]
  let e : (Σ _b : ULift.{u} Bool, ι) ≃ (Σ _i : ι, ULift.{u} Bool) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← CompleteSemiring.csum_equiv e]
  have hsig := CompleteSemiring.csum_sigma
    (ι := ULift.{u} Bool) (κ := fun _ ↦ ι)
    (fun b i ↦ if b.down then f i else g i)
  calc
    CompleteSemiring.csum (fun p : Σ _b : ULift.{u} Bool, ι ↦
        if p.1.down then f p.2 else g p.2)
      = CompleteSemiring.csum (fun b : ULift.{u} Bool ↦
          CompleteSemiring.csum (fun i : ι ↦ if b.down then f i else g i)) := hsig
    _ = CompleteSemiring.csum f + CompleteSemiring.csum g := by
      rw [CompleteSemiring.csum_pbool]
      rfl

/-- A complete idempotent semiring (also known as a unital quantale, Definition 2,
`main.tex:201-207`): an `IdemSemiring` that is a `CompleteLattice` whose multiplication distributes
over arbitrary suprema (`IsQuantale`). -/
class CompleteIdemSemiring (S : Type*) extends IdemSemiring S, CompleteLattice S, IsQuantale S

/-- Every complete idempotent semiring is a `CompleteSemiring` with `csum f = ⨆ i, f i`. -/
@[expose, instance_reducible]
def CompleteIdemSemiring.toCompleteSemiring (S : Type u) [CompleteIdemSemiring S] :
    CompleteSemiring S where
  csum f := ⨆ i, f i
  csum_empty f := by
    rw [iSup_of_empty', sSup_empty, idemSemiring_bot_eq_zero]
  csum_unique f := iSup_unique f
  csum_pbool f := by
    rw [add_eq_sup]
    apply le_antisymm
    · refine iSup_le fun b ↦ ?_
      cases b with | up b => cases b <;> simp
    · exact sup_le (le_iSup f ⟨true⟩) (le_iSup f ⟨false⟩)
  csum_equiv e f := e.iSup_comp (g := f)
  csum_sigma f := iSup_sigma
  mul_csum x f := Quantale.mul_iSup_distrib
  csum_mul f x := Quantale.iSup_mul_distrib

section CompleteIdemSemiring

variable {S : Type*} [CompleteIdemSemiring S]

/-- Kleene star defined as the countable supremum `⨆ n : ℕ, a ^ n` in a complete idempotent
semiring (Definition 4 / Definition 9, `main.tex:265, 483`). -/
@[expose] def CompleteIdemSemiring.kstar (a : S) : S :=
  ⨆ n : ℕ, a ^ n

/-- Countable supremum distributes on the left of multiplication in a complete idempotent
semiring. -/
theorem CompleteIdemSemiring.mul_iSup {ι : Sort*} (x : S) (f : ι → S) :
    x * (⨆ i, f i) = ⨆ i, x * f i := by
  rw [← iSup_plift_down (f := f), Quantale.mul_iSup_distrib]
  exact iSup_plift_down (fun i ↦ x * f i)

/-- Countable supremum distributes on the right of multiplication in a complete idempotent
semiring. -/
theorem CompleteIdemSemiring.iSup_mul {ι : Sort*} (f : ι → S) (x : S) :
    (⨆ i, f i) * x = ⨆ i, f i * x := by
  rw [← iSup_plift_down (f := f), Quantale.iSup_mul_distrib]
  exact iSup_plift_down (fun i ↦ f i * x)

end CompleteIdemSemiring

/-! ### `*`-continuous Kleene algebras (Definition 5, `main.tex:275-287`) -/

/-- A `*`-continuous Kleene algebra (Definition 5, `main.tex:283-286`): a `KleeneAlgebra` in which
`x * y∗ * z` is the least upper bound of `{x * y ^ n * z | n : ℕ}`. -/
class StarContinuousKleeneAlgebra (K : Type*) extends KleeneAlgebra K where
  /-- `*`-continuity: `x * y∗ * z = ∑_{n ≥ 0} x * y^n * z` (`main.tex:285`). -/
  mul_kstar_mul_isLUB (x y z : K) :
    IsLUB (Set.range fun n : ℕ ↦ x * y ^ n * z) (x * y∗ * z)

/-- Construct a `StarContinuousKleeneAlgebra` from an `IdemSemiring` with a `KStar` operation
satisfying the `*`-continuity condition (`main.tex:785`). -/
@[expose, instance_reducible]
def kleeneAlgebraOfStarContinuous {K : Type*} [IdemSemiring K] [KStar K]
    (hstar : ∀ x y z : K, IsLUB (Set.range fun n : ℕ ↦ x * y ^ n * z) (x * y∗ * z)) :
    StarContinuousKleeneAlgebra K where
  one_le_kstar a := by
    have h := (hstar 1 a 1).1 ⟨0, rfl⟩
    simpa only [one_mul, mul_one, pow_zero] using h
  mul_kstar_le_kstar a := by
    have hLUB := hstar a a 1
    have hupper : a∗ ∈ upperBounds (Set.range fun n : ℕ ↦ a * a ^ n * 1) := by
      rintro _ ⟨n, rfl⟩
      have h := (hstar 1 a 1).1 ⟨n + 1, rfl⟩
      simpa only [one_mul, mul_one, pow_succ'] using h
    simpa only [mul_one] using hLUB.2 hupper
  kstar_mul_le_kstar a := by
    have hLUB := hstar 1 a a
    have hupper : a∗ ∈ upperBounds (Set.range fun n : ℕ ↦ 1 * a ^ n * a) := by
      rintro _ ⟨n, rfl⟩
      have h := (hstar 1 a 1).1 ⟨n + 1, rfl⟩
      simpa only [one_mul, mul_one, pow_succ] using h
    simpa only [one_mul] using hLUB.2 hupper
  mul_kstar_le_self a b hba := by
    have hLUB := hstar b a 1
    have hupper : b ∈ upperBounds (Set.range fun n : ℕ ↦ b * a ^ n * 1) := by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [mul_one]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc]
        exact (mul_le_mul_left ih a).trans hba
    simpa only [mul_one] using hLUB.2 hupper
  kstar_mul_le_self a b hab := by
    have hLUB := hstar 1 a b
    have hupper : b ∈ upperBounds (Set.range fun n : ℕ ↦ 1 * a ^ n * b) := by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [one_mul]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_right ih a).trans hab
    simpa only [one_mul] using hLUB.2 hupper
  mul_kstar_mul_isLUB := hstar

/-- Every `CompleteIdemSemiring` with `a∗ = ⨆ n : ℕ, a ^ n` is a
`StarContinuousKleeneAlgebra`. -/
@[expose, instance_reducible]
def starContinuousKleeneAlgebraOfComplete (S : Type*) [CompleteIdemSemiring S] [KStar S]
    (hkstar : ∀ a : S, a∗ = ⨆ n : ℕ, a ^ n) :
    StarContinuousKleeneAlgebra S :=
  kleeneAlgebraOfStarContinuous fun x y z ↦ by
    have heq : x * y∗ * z = ⨆ n : ℕ, x * y ^ n * z := by
      rw [hkstar y, CompleteIdemSemiring.mul_iSup, CompleteIdemSemiring.iSup_mul]
    rw [heq]
    exact isLUB_iSup

/-- Disproof of the literal right-induction typo in `main.tex:281`:
the printed condition `∀ x y z, y + z * x ≤ y → y * x∗ ≤ z` forces `1 = 0` in any idempotent
semiring with `KStar`. -/
theorem kleeneRightIndTypo_trivial {K : Type*} [IdemSemiring K] [KStar K]
    (h_one_le : ∀ x : K, 1 ≤ x∗)
    (h_typo : ∀ x y z : K, y + z * x ≤ y → y * x∗ ≤ z) :
    (1 : K) = 0 := by
  have hpre : (1 : K) + 0 * 0 ≤ 1 := by simp
  have h1 : (1 : K) * (0 : K)∗ ≤ 0 := h_typo 0 1 0 hpre
  have h2 : (1 : K) ≤ 0 := by
    calc
      (1 : K) ≤ (0 : K)∗ := h_one_le 0
      _ = 1 * (0 : K)∗ := (one_mul _).symm
      _ ≤ 0 := h1
  exact le_antisymm h2 (by rw [← idemSemiring_bot_eq_zero]; exact bot_le)

/-! ### Example 2(1): Tropical semiring over `ℕ∞` (`main.tex:212-222`) -/

/-- The tropical semiring `T = (ℕ∞, min, +, 0^ℕ, ∞)` over extended natural numbers
(Example 2(1), `main.tex:212-222`). Its semilattice order satisfies `x ≤ y ↔ min x y = y`,
so `∞ = 0` is the bottom element and `0^ℕ = 1` is the top element. -/
@[ext]
structure TropicalENat : Type where
  /-- The underlying extended natural number in `ℕ∞`. -/
  val : ENat
  deriving DecidableEq

namespace TropicalENat

/-- Embed a natural number `n : ℕ` into `TropicalENat`. -/
def ofNat (n : ℕ) : TropicalENat := ⟨(n : ENat)⟩

/-- The infinite element `∞` (additive zero `0` of `TropicalENat`). -/
def infty : TropicalENat := ⟨⊤⟩

@[simp]
theorem ofNat_val (n : ℕ) : (ofNat n).val = (n : ENat) := by rfl

@[simp]
theorem infty_val : infty.val = ⊤ := by rfl

theorem ofNat_injective : Function.Injective ofNat := by
  intro m n h
  have := congrArg TropicalENat.val h
  exact Nat.cast_injective this

@[simp]
theorem ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n :=
  ofNat_injective.eq_iff

noncomputable instance : CompleteLattice TropicalENat where
  le x y := y.val ≤ x.val
  lt x y := y.val < x.val
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := le_trans hbc hab
  le_antisymm _ _ hab hba := TropicalENat.ext (le_antisymm hba hab)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨min x.val y.val⟩
  le_sup_left _ _ := min_le_left _ _
  le_sup_right _ _ := min_le_right _ _
  sup_le _ _ _ hac hbc := le_min hac hbc
  inf x y := ⟨max x.val y.val⟩
  inf_le_left _ _ := le_max_left _ _
  inf_le_right _ _ := le_max_right _ _
  le_inf _ _ _ hca hcb := max_le hca hcb
  sSup s := ⟨⨅ x ∈ s, x.val⟩
  sInf s := ⟨⨆ x ∈ s, x.val⟩
  isLUB_sSup s := by
    constructor
    · intro a ha
      exact biInf_le TropicalENat.val ha
    · intro a ha
      change a.val ≤ ⨅ b ∈ s, b.val
      exact le_iInf₂ fun b hb ↦ ha hb
  isGLB_sInf s := by
    constructor
    · intro a ha
      exact le_biSup TropicalENat.val ha
    · intro a ha
      change (⨆ b ∈ s, b.val) ≤ a.val
      exact iSup₂_le fun b hb ↦ ha hb
  bot := ⟨⊤⟩
  top := ⟨0⟩
  le_top _ := zero_le
  bot_le x := le_top (a := x.val)

instance : Zero TropicalENat := ⟨⟨⊤⟩⟩
instance : One TropicalENat := ⟨⟨0⟩⟩
noncomputable instance : Add TropicalENat := ⟨fun x y ↦ x ⊔ y⟩
instance : Mul TropicalENat := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

@[simp] theorem zero_val : (0 : TropicalENat).val = ⊤ := by rfl
@[simp] theorem one_val : (1 : TropicalENat).val = 0 := by rfl
@[simp] theorem mul_val (x y : TropicalENat) : (x * y).val = x.val + y.val := by rfl
@[simp] theorem sup_val (x y : TropicalENat) : (x ⊔ y).val = min x.val y.val := by rfl
@[simp] theorem add_val (x y : TropicalENat) : (x + y).val = min x.val y.val := by rfl
theorem bot_val : (⊥ : TropicalENat).val = ⊤ := by rfl
@[simp] theorem top_val : (⊤ : TropicalENat).val = 0 := by rfl
@[simp] theorem sSup_val (s : Set TropicalENat) : (sSup s).val = ⨅ x ∈ s, x.val := by rfl

theorem le_iff {x y : TropicalENat} : x ≤ y ↔ y.val ≤ x.val := Iff.rfl

@[simp]
theorem iSup_val {ι : Sort*} (f : ι → TropicalENat) : (⨆ i, f i).val = ⨅ i, (f i).val := by
  change (sSup (Set.range f)).val = ⨅ i, (f i).val
  rw [sSup_val, iInf_range]

@[simp]
theorem ofNat_zero : ofNat 0 = 1 := by rfl

@[simp]
theorem ofNat_add (m n : ℕ) : ofNat m * ofNat n = ofNat (m + n) := by
  ext; simp

@[simp]
theorem ofNat_min (m n : ℕ) : ofNat m + ofNat n = ofNat (min m n) := by
  ext
  simp only [add_val, ofNat_val]
  rcases le_total m n with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

@[simp]
theorem ofNat_ne_zero (n : ℕ) : ofNat n ≠ 0 := by
  intro h
  have := congrArg TropicalENat.val h
  simp at this

instance : Nontrivial TropicalENat := ⟨⟨1, 0, ofNat_ne_zero 0⟩⟩

noncomputable instance : CommSemiring TropicalENat where
  add_assoc a b c := TropicalENat.ext (min_assoc _ _ _)
  zero_add a := TropicalENat.ext (min_top_left _)
  add_zero a := TropicalENat.ext (min_top_right _)
  add_comm a b := TropicalENat.ext (min_comm _ _)
  nsmul := nsmulRec
  mul_assoc a b c := TropicalENat.ext (add_assoc _ _ _)
  one_mul a := TropicalENat.ext (zero_add _)
  mul_one a := TropicalENat.ext (add_zero _)
  mul_comm a b := TropicalENat.ext (add_comm _ _)
  left_distrib a b c := TropicalENat.ext (min_add_add_left _ _ _).symm
  right_distrib a b c := TropicalENat.ext (min_add_add_right _ _ _).symm
  zero_mul a := TropicalENat.ext (top_add _)
  mul_zero a := TropicalENat.ext (add_top _)

noncomputable instance : CompleteIdemSemiring TropicalENat where
  add_eq_sup _ _ := rfl
  mul_sSup_distrib x s := by
    ext
    rw [mul_val, sSup_val]
    have hrhs : (⨆ y ∈ s, x * y).val = ⨅ y ∈ s, x.val + y.val := by
      simp only [iSup_val, mul_val]
    rw [hrhs]
    have h := ENat.add_iInf (a := x.val) (f := fun y : s ↦ y.1.val)
    simpa only [iInf_subtype] using h
  sSup_mul_distrib s y := by
    ext
    rw [mul_val, sSup_val]
    have hrhs : (⨆ x ∈ s, x * y).val = ⨅ x ∈ s, x.val + y.val := by
      simp only [iSup_val, mul_val]
    rw [hrhs]
    have h := ENat.iInf_add (a := y.val) (f := fun x : s ↦ x.1.val)
    simpa only [iInf_subtype] using h

/-- `1 = 0^ℕ` is the top element of `TropicalENat` (`main.tex:578`). -/
theorem le_one (x : TropicalENat) : x ≤ 1 := by
  rw [le_iff, one_val]
  exact zero_le

/-- `TropicalENat` is isomorphic as a semiring to Mathlib's `MinTropical ENat`. -/
noncomputable def equivMinTropical : TropicalENat ≃+* MinTropical ENat where
  toFun x := MinTropical.trop x.val
  invFun x := ⟨MinTropical.untrop x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end TropicalENat

/-! ### Example 2(2): Łukasiewicz semiring (`main.tex:224`) -/

/-- The Łukasiewicz semiring `Ł = ([0, 1], max, ⊗, 1, 0)` where `x ⊗ y = max(0, x + y - 1)`
(Example 2(2), `main.tex:224`). -/
@[ext]
structure LukasiewiczUnit : Type where
  /-- The underlying element of the real unit interval `[0, 1]`. -/
  val : unitInterval

namespace LukasiewiczUnit

/-- Real-valued coercion of a `LukasiewiczUnit` element. -/
@[expose] def toReal (x : LukasiewiczUnit) : ℝ := x.val

theorem ext_toReal {x y : LukasiewiczUnit} (h : x.toReal = y.toReal) : x = y :=
  LukasiewiczUnit.ext (Subtype.ext h)

theorem toReal_nonneg (x : LukasiewiczUnit) : 0 ≤ x.toReal := x.val.2.1
theorem toReal_le_one (x : LukasiewiczUnit) : x.toReal ≤ 1 := x.val.2.2

/-- Underlying real value of the Łukasiewicz supremum of a subset `s ⊆ [0, 1]`. -/
noncomputable def sSupReal (s : Set LukasiewiczUnit) : ℝ :=
  @ite _ s.Nonempty (Classical.propDecidable _) (sSup (toReal '' s)) 0

/-- Underlying real value of the Łukasiewicz infimum of a subset `s ⊆ [0, 1]`. -/
noncomputable def sInfReal (s : Set LukasiewiczUnit) : ℝ :=
  @ite _ s.Nonempty (Classical.propDecidable _) (sInf (toReal '' s)) 1

theorem sSupReal_mem (s : Set LukasiewiczUnit) : sSupReal s ∈ unitInterval := by
  classical
  unfold sSupReal
  split_ifs with hs
  · have hne : (toReal '' s).Nonempty := hs.image _
    have hbdd : BddAbove (toReal '' s) :=
      ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.toReal_le_one⟩
    refine ⟨?_, csSup_le hne ?_⟩
    · rcases hs with ⟨x, hx⟩
      exact x.toReal_nonneg.trans (le_csSup hbdd ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, _, rfl⟩
      exact x.toReal_le_one
  · exact ⟨le_rfl, zero_le_one⟩

theorem sInfReal_mem (s : Set LukasiewiczUnit) : sInfReal s ∈ unitInterval := by
  classical
  unfold sInfReal
  split_ifs with hs
  · have hne : (toReal '' s).Nonempty := hs.image _
    have hbdd : BddBelow (toReal '' s) :=
      ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.toReal_nonneg⟩
    refine ⟨le_csInf hne ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact x.toReal_nonneg
    · rcases hs with ⟨x, hx⟩
      exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans x.toReal_le_one
  · exact ⟨zero_le_one, le_rfl⟩

theorem tnorm_mem (x y : unitInterval) :
    max (0 : ℝ) ((x : ℝ) + (y : ℝ) - 1) ∈ unitInterval := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  linarith [x.2.2, y.2.2]

noncomputable instance : CompleteLattice LukasiewiczUnit where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hab hba := LukasiewiczUnit.ext (le_antisymm hab hba)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨max x.val y.val⟩
  le_sup_left _ _ := le_max_left _ _
  le_sup_right _ _ := le_max_right _ _
  sup_le _ _ _ := max_le
  inf x y := ⟨min x.val y.val⟩
  inf_le_left _ _ := min_le_left _ _
  inf_le_right _ _ := min_le_right _ _
  le_inf _ _ _ := le_min
  sSup s := ⟨⟨sSupReal s, sSupReal_mem s⟩⟩
  sInf s := ⟨⟨sInfReal s, sInfReal_mem s⟩⟩
  isLUB_sSup s := by
    classical
    constructor
    · intro a ha
      have hs : s.Nonempty := ⟨a, ha⟩
      change a.toReal ≤ sSupReal s
      simp only [sSupReal, hs, ↓reduceIte]
      refine le_csSup ⟨1, ?_⟩ ⟨a, ha, rfl⟩
      rintro _ ⟨x, _, rfl⟩
      exact x.toReal_le_one
    · intro a ha
      change sSupReal s ≤ a.toReal
      unfold sSupReal
      split_ifs with hs
      · refine csSup_le (hs.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ha hx
      · exact a.toReal_nonneg
  isGLB_sInf s := by
    classical
    constructor
    · intro a ha
      have hs : s.Nonempty := ⟨a, ha⟩
      change sInfReal s ≤ a.toReal
      simp only [sInfReal, hs, ↓reduceIte]
      refine csInf_le ⟨0, ?_⟩ ⟨a, ha, rfl⟩
      rintro _ ⟨x, _, rfl⟩
      exact x.toReal_nonneg
    · intro a ha
      change a.toReal ≤ sInfReal s
      unfold sInfReal
      split_ifs with hs
      · refine le_csInf (hs.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ha hx
      · exact a.toReal_le_one
  bot := ⟨0⟩
  top := ⟨1⟩
  le_top x := x.toReal_le_one
  bot_le x := x.toReal_nonneg

instance : Zero LukasiewiczUnit := ⟨⟨0⟩⟩
instance : One LukasiewiczUnit := ⟨⟨1⟩⟩
noncomputable instance : Add LukasiewiczUnit := ⟨fun x y ↦ x ⊔ y⟩
instance : Mul LukasiewiczUnit :=
  ⟨fun x y ↦ ⟨⟨max 0 ((x.val : ℝ) + (y.val : ℝ) - 1), tnorm_mem x.val y.val⟩⟩⟩

@[simp] theorem toReal_zero : (0 : LukasiewiczUnit).toReal = 0 := by rfl
@[simp] theorem toReal_one : (1 : LukasiewiczUnit).toReal = 1 := by rfl
theorem toReal_bot : (⊥ : LukasiewiczUnit).toReal = 0 := by rfl
@[simp] theorem toReal_top : (⊤ : LukasiewiczUnit).toReal = 1 := by rfl
@[simp] theorem toReal_sup (x y : LukasiewiczUnit) :
    (x ⊔ y).toReal = max x.toReal y.toReal := by rfl
@[simp] theorem toReal_add (x y : LukasiewiczUnit) :
    (x + y).toReal = max x.toReal y.toReal := by rfl
@[simp] theorem toReal_mul (x y : LukasiewiczUnit) :
    (x * y).toReal = max 0 (x.toReal + y.toReal - 1) := by rfl

theorem le_iff {x y : LukasiewiczUnit} : x ≤ y ↔ x.toReal ≤ y.toReal := by rfl

noncomputable instance : CommSemiring LukasiewiczUnit where
  add_assoc a b c := ext_toReal (by simp [max_assoc])
  zero_add a := ext_toReal (by simp [max_eq_right a.toReal_nonneg])
  add_zero a := ext_toReal (by simp [max_eq_left a.toReal_nonneg])
  add_comm a b := ext_toReal (by simp [max_comm])
  nsmul := nsmulRec
  mul_assoc a b c := by
    apply ext_toReal
    simp only [toReal_mul]
    have ha := a.toReal_le_one
    have hc := c.toReal_le_one
    rcases le_total 0 (a.toReal + b.toReal - 1) with hab | hab <;>
      rcases le_total 0 (b.toReal + c.toReal - 1) with hbc | hbc
    · rw [max_eq_right hab, max_eq_right hbc]; ring_nf
    · rw [max_eq_right hab, max_eq_left hbc]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_left hab, max_eq_right hbc]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_left hab, max_eq_left hbc]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  one_mul a := ext_toReal (by simp [a.toReal_nonneg])
  mul_one a := ext_toReal (by simp [a.toReal_nonneg])
  mul_comm a b := ext_toReal (by simp [add_comm])
  left_distrib a b c := by
    apply ext_toReal
    simp only [toReal_mul, toReal_add]
    rcases le_total b.toReal c.toReal with hbc | hcb
    · rw [max_eq_right hbc, max_eq_right (max_le_max_left 0 (by linarith))]
    · rw [max_eq_left hcb, max_eq_left (max_le_max_left 0 (by linarith))]
  right_distrib a b c := by
    apply ext_toReal
    simp only [toReal_mul, toReal_add]
    rcases le_total a.toReal b.toReal with hab | hba
    · rw [max_eq_right hab, max_eq_right (max_le_max_left 0 (by linarith))]
    · rw [max_eq_left hba, max_eq_left (max_le_max_left 0 (by linarith))]
  zero_mul a := ext_toReal (by simp [max_eq_left (sub_nonpos.mpr a.toReal_le_one)])
  mul_zero a := ext_toReal (by simp [max_eq_left (sub_nonpos.mpr a.toReal_le_one)])

/-- Left distributivity of Łukasiewicz multiplication over arbitrary suprema. -/
theorem mul_sSup_eq (x : LukasiewiczUnit) (s : Set LukasiewiczUnit) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · set M : LukasiewiczUnit := ⨆ y ∈ s, x * y
      rw [le_iff, toReal_mul]
      refine max_le M.toReal_nonneg ?_
      have hle : (sSup s).toReal ≤ M.toReal + 1 - x.toReal := by
        let bound : LukasiewiczUnit :=
          ⟨⟨min 1 (M.toReal + 1 - x.toReal),
            ⟨le_min zero_le_one (by linarith [M.toReal_nonneg, x.toReal_le_one]),
              min_le_left _ _⟩⟩⟩
        have hsub : sSup s ≤ bound := by
          refine sSup_le fun y hy ↦ ?_
          rw [le_iff]
          change y.toReal ≤ min 1 (M.toReal + 1 - x.toReal)
          refine le_min y.toReal_le_one ?_
          have hyM : x * y ≤ M := le_iSup₂_of_le y hy le_rfl
          rw [le_iff, toReal_mul] at hyM
          have hyM' : x.toReal + y.toReal - 1 ≤ M.toReal := (le_max_right _ _).trans hyM
          linarith
        exact le_trans (le_iff.mp hsub) (min_le_right _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, sSup_empty]
      have h0 : (⊥ : LukasiewiczUnit) = 0 := ext_toReal (by simp [toReal_bot])
      rw [h0, mul_zero, ← h0]
      exact bot_le
  · refine iSup₂_le fun y hy ↦ ?_
    rw [le_iff, toReal_mul, toReal_mul]
    have hys : y.toReal ≤ (sSup s).toReal := le_iff.mp (le_sSup hy)
    exact max_le_max_left 0 (by linarith)

noncomputable instance : CompleteIdemSemiring LukasiewiczUnit where
  add_eq_sup _ _ := rfl
  mul_sSup_distrib := mul_sSup_eq
  sSup_mul_distrib s y := by
    rw [mul_comm, mul_sSup_eq]
    simp_rw [mul_comm y]

end LukasiewiczUnit

/-! ### Two-element Boolean semiring `Bo` (`main.tex:455`) -/

/-- The two-element Boolean semiring `Bo = ({1, 0}, ∧, ∨, 1, 0)` (`main.tex:455`). -/
@[ext]
structure BoolSemiring : Type where
  /-- The underlying Boolean value (`false = 0`, `true = 1`). -/
  val : Bool
  deriving DecidableEq

namespace BoolSemiring

noncomputable instance : CompleteLattice BoolSemiring where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hab hba := BoolSemiring.ext (le_antisymm hab hba)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨x.val || y.val⟩
  le_sup_left a b := by cases a.val <;> cases b.val <;> simp
  le_sup_right a b := by cases a.val <;> cases b.val <;> simp
  sup_le a b c hab hbc := by
    cases ha : a.val <;> cases hb : b.val <;> cases hc : c.val <;> simp_all
  inf x y := ⟨x.val && y.val⟩
  inf_le_left a b := by cases a.val <;> cases b.val <;> simp
  inf_le_right a b := by cases a.val <;> cases b.val <;> simp
  le_inf a b c hab hac := by
    cases ha : a.val <;> cases hb : b.val <;> cases hc : c.val <;> simp_all
  sSup s := ⟨@decide (∃ x ∈ s, x.val = true) (Classical.propDecidable _)⟩
  sInf s := ⟨@decide (∀ x ∈ s, x.val = true) (Classical.propDecidable _)⟩
  isLUB_sSup s := by
    classical
    constructor
    · intro a ha
      change a.val ≤ decide (∃ x ∈ s, x.val = true)
      cases h : a.val
      · simp
      · rw [decide_eq_true ⟨a, ha, h⟩]
    · intro a ha
      change decide (∃ x ∈ s, x.val = true) ≤ a.val
      by_cases h : ∃ x ∈ s, x.val = true
      · rcases h with ⟨x, hx, hxt⟩
        have hxa : x.val ≤ a.val := ha hx
        rw [hxt] at hxa
        rw [decide_eq_true ⟨x, hx, hxt⟩]
        exact hxa
      · simp [h]
  isGLB_sInf s := by
    classical
    constructor
    · intro a ha
      change decide (∀ x ∈ s, x.val = true) ≤ a.val
      by_cases h : ∀ x ∈ s, x.val = true
      · simp [h a ha]
      · simp [h]
    · intro a ha
      change a.val ≤ decide (∀ x ∈ s, x.val = true)
      cases h : a.val
      · simp
      · have hall : ∀ x ∈ s, x.val = true := by
          intro x hx
          have hax : a.val ≤ x.val := ha hx
          rw [h] at hax
          cases hxv : x.val
          · rw [hxv] at hax
            exact absurd hax (by decide)
          · rfl
        rw [decide_eq_true hall]
  bot := ⟨false⟩
  top := ⟨true⟩
  le_top a := by cases a.val <;> simp
  bot_le a := by cases a.val <;> simp

instance : Zero BoolSemiring := ⟨⟨false⟩⟩
instance : One BoolSemiring := ⟨⟨true⟩⟩
noncomputable instance : Add BoolSemiring := ⟨fun x y ↦ x ⊔ y⟩
instance : Mul BoolSemiring := ⟨fun x y ↦ ⟨x.val && y.val⟩⟩

@[simp] theorem zero_val : (0 : BoolSemiring).val = false := by rfl
@[simp] theorem one_val : (1 : BoolSemiring).val = true := by rfl
theorem bot_val : (⊥ : BoolSemiring).val = false := by rfl
@[simp] theorem top_val : (⊤ : BoolSemiring).val = true := by rfl
@[simp] theorem sup_val (x y : BoolSemiring) : (x ⊔ y).val = (x.val || y.val) := by rfl
@[simp] theorem add_val (x y : BoolSemiring) : (x + y).val = (x.val || y.val) := by rfl
@[simp] theorem mul_val (x y : BoolSemiring) : (x * y).val = (x.val && y.val) := by rfl

instance : Nontrivial BoolSemiring := ⟨⟨1, 0, by decide⟩⟩

noncomputable instance : CommSemiring BoolSemiring where
  add_assoc a b c := BoolSemiring.ext (by simp [Bool.or_assoc])
  zero_add a := BoolSemiring.ext (by simp)
  add_zero a := BoolSemiring.ext (by simp)
  add_comm a b := BoolSemiring.ext (by simp [Bool.or_comm])
  nsmul := nsmulRec
  mul_assoc a b c := BoolSemiring.ext (by simp [Bool.and_assoc])
  one_mul a := BoolSemiring.ext (by simp)
  mul_one a := BoolSemiring.ext (by simp)
  mul_comm a b := BoolSemiring.ext (by simp [Bool.and_comm])
  left_distrib a b c := BoolSemiring.ext (by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> simp)
  right_distrib a b c := BoolSemiring.ext (by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> simp)
  zero_mul a := BoolSemiring.ext (by simp)
  mul_zero a := BoolSemiring.ext (by simp)

noncomputable instance : CompleteIdemSemiring BoolSemiring where
  add_eq_sup _ _ := rfl
  mul_sSup_distrib x s := by
    rcases x with ⟨bx⟩
    cases bx
    · apply le_antisymm
      · change (0 : BoolSemiring) * sSup s ≤ _
        rw [zero_mul]
        exact bot_le (a := (⨆ y ∈ s, (0 : BoolSemiring) * y))
      · refine iSup₂_le fun y _ ↦ ?_
        change (0 : BoolSemiring) * y ≤ (0 : BoolSemiring) * sSup s
        simp
    · apply le_antisymm
      · change (1 : BoolSemiring) * sSup s ≤ ⨆ y ∈ s, (1 : BoolSemiring) * y
        rw [one_mul]
        refine sSup_le fun y hy ↦ ?_
        simpa only [one_mul] using le_iSup₂_of_le y hy (le_rfl : y ≤ y)
      · refine iSup₂_le fun y hy ↦ ?_
        change (1 : BoolSemiring) * y ≤ (1 : BoolSemiring) * sSup s
        simpa only [one_mul] using le_sSup hy
  sSup_mul_distrib s y := by
    rw [mul_comm]
    have h : y * sSup s = ⨆ x ∈ s, y * x := by
      rcases y with ⟨by_⟩
      cases by_
      · apply le_antisymm
        · change (0 : BoolSemiring) * sSup s ≤ _
          rw [zero_mul]
          exact bot_le (a := (⨆ x ∈ s, (0 : BoolSemiring) * x))
        · refine iSup₂_le fun x _ ↦ ?_
          change (0 : BoolSemiring) * x ≤ (0 : BoolSemiring) * sSup s
          simp
      · apply le_antisymm
        · change (1 : BoolSemiring) * sSup s ≤ ⨆ x ∈ s, (1 : BoolSemiring) * x
          rw [one_mul]
          refine sSup_le fun x hx ↦ ?_
          simpa only [one_mul] using le_iSup₂_of_le x hx (le_rfl : x ≤ x)
        · refine iSup₂_le fun x hx ↦ ?_
          change (1 : BoolSemiring) * x ≤ (1 : BoolSemiring) * sSup s
          simpa only [one_mul] using le_sSup hx
    simpa only [mul_comm y] using h

end BoolSemiring

/-! ### Test subalgebras, KAT, KAWT, isomorphisms, and valuations (Defs 6 & 7) -/

/-- A Boolean test subalgebra `B ⊆ K` inside a Kleene algebra `K`
(Definition 6, `main.tex:307-315`): a subsemiring closed under a Boolean complementation `compl`
forming a Boolean algebra under `(·, +, ⁻, 1, 0)`. -/
structure TestSubalgebra (K : Type*) [KleeneAlgebra K] extends Subsemiring K where
  /-- Boolean complementation `⁻ : B → B`. -/
  compl : toSubsemiring → toSubsemiring
  /-- Every test lies below `1`. -/
  le_one' : ∀ {b : K}, b ∈ carrier → b ≤ 1
  /-- Multiplication of tests is commutative (meet). -/
  mul_comm' : ∀ {b c : K}, b ∈ carrier → c ∈ carrier → b * c = c * b
  /-- Meet of a test and its complement is `0`. -/
  mul_compl' : ∀ b : toSubsemiring, (b : K) * (compl b : K) = 0
  /-- Join of a test and its complement is `1`. -/
  add_compl' : ∀ b : toSubsemiring, (b : K) + (compl b : K) = 1

namespace TestSubalgebra

section

variable {K : Type*} [KleeneAlgebra K]

instance : SetLike (TestSubalgebra K) K where
  coe B := B.carrier
  coe_injective := by
    rintro ⟨S₁, c₁, hle₁, hcomm₁, hmc₁, hac₁⟩ ⟨S₂, c₂, hle₂, hcomm₂, hmc₂, hac₂⟩ h
    have hS : S₁ = S₂ := SetLike.coe_injective h
    subst hS
    congr
    funext b
    apply Subtype.ext
    have h1 : (c₁ b : K) = (c₁ b : K) * (c₂ b : K) := by
      calc
        (c₁ b : K) = (c₁ b : K) * 1 := (mul_one _).symm
        _ = (c₁ b : K) * ((b : K) + (c₂ b : K)) := by rw [hac₂ b]
        _ = (c₁ b : K) * (b : K) + (c₁ b : K) * (c₂ b : K) := left_distrib _ _ _
        _ = (b : K) * (c₁ b : K) + (c₁ b : K) * (c₂ b : K) := by
          rw [hcomm₁ (c₁ b).2 b.2]
        _ = 0 + (c₁ b : K) * (c₂ b : K) := by rw [hmc₁ b]
        _ = (c₁ b : K) * (c₂ b : K) := zero_add _
    have h2 : (c₂ b : K) = (c₁ b : K) * (c₂ b : K) := by
      calc
        (c₂ b : K) = 1 * (c₂ b : K) := (one_mul _).symm
        _ = ((b : K) + (c₁ b : K)) * (c₂ b : K) := by rw [hac₁ b]
        _ = (b : K) * (c₂ b : K) + (c₁ b : K) * (c₂ b : K) := right_distrib _ _ _
        _ = 0 + (c₁ b : K) * (c₂ b : K) := by rw [hmc₂ b]
        _ = (c₁ b : K) * (c₂ b : K) := zero_add _
    exact h1.trans h2.symm

@[ext]
theorem ext {B₁ B₂ : TestSubalgebra K} (h : ∀ x, x ∈ B₁ ↔ x ∈ B₂) : B₁ = B₂ :=
  SetLike.ext h

theorem zero_mem (B : TestSubalgebra K) : (0 : K) ∈ B := B.toSubsemiring.zero_mem
theorem one_mem (B : TestSubalgebra K) : (1 : K) ∈ B := B.toSubsemiring.one_mem
theorem add_mem (B : TestSubalgebra K) {a b : K} (ha : a ∈ B) (hb : b ∈ B) : a + b ∈ B :=
  B.toSubsemiring.add_mem ha hb
theorem mul_mem (B : TestSubalgebra K) {a b : K} (ha : a ∈ B) (hb : b ∈ B) : a * b ∈ B :=
  B.toSubsemiring.mul_mem ha hb
theorem le_one (B : TestSubalgebra K) {b : K} (hb : b ∈ B) : b ≤ 1 := B.le_one' hb
theorem mul_comm (B : TestSubalgebra K) {b c : K} (hb : b ∈ B) (hc : c ∈ B) :
    b * c = c * b := B.mul_comm' hb hc

/-- Every test in a `TestSubalgebra` is multiplicatively idempotent (`b * b = b`). -/
theorem mul_self (B : TestSubalgebra K) {b : K} (hb : b ∈ B) : b * b = b := by
  let b' : B.toSubsemiring := ⟨b, hb⟩
  calc
    b * b = b * b + 0 := (add_zero _).symm
    _ = b * b + b * (B.compl b' : K) := by rw [B.mul_compl' b']
    _ = b * (b + (B.compl b' : K)) := (left_distrib _ _ _).symm
    _ = b * 1 := by rw [B.add_compl' b']
    _ = b := mul_one _

/-- Addition distributes over multiplication on tests (`b + c * d = (b + c) * (b + d)`). -/
theorem add_mul_distrib (B : TestSubalgebra K) {b c d : K}
    (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) :
    b + c * d = (b + c) * (b + d) := by
  have hbd : b * d ≤ b := by simpa only [mul_one] using mul_le_mul_right (B.le_one hd) b
  have hcb : c * b ≤ b := by simpa only [one_mul] using mul_le_mul_left (B.le_one hc) b
  symm
  calc
    (b + c) * (b + d) = b * b + b * d + (c * b + c * d) := by
      rw [right_distrib, left_distrib, left_distrib]
    _ = (b + b * d) + c * b + c * d := by rw [B.mul_self hb]; simp only [add_assoc]
    _ = b + c * b + c * d := by rw [hbd.add_eq_left]
    _ = b + c * d := by rw [hcb.add_eq_left]

/-- `B` carries a canonical `BooleanAlgebra` structure with `⊔ = +`, `⊓ = *`, `⊤ = 1`, `⊥ = 0`,
and `ᶜ = B.compl`. -/
instance instBooleanAlgebra (B : TestSubalgebra K) : BooleanAlgebra B where
  le a b := (a : K) ≤ (b : K)
  lt a b := (a : K) < (b : K)
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hab hba := Subtype.ext (le_antisymm hab hba)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup a b := ⟨(a : K) + (b : K), B.add_mem a.2 b.2⟩
  le_sup_left a b := by
    change (a : K) ≤ (a : K) + (b : K)
    rw [add_eq_sup]
    exact le_sup_left
  le_sup_right a b := by
    change (b : K) ≤ (a : K) + (b : K)
    rw [add_eq_sup]
    exact le_sup_right
  sup_le a b c hac hbc := by
    change (a : K) + (b : K) ≤ (c : K)
    exact add_le hac hbc
  inf a b := ⟨(a : K) * (b : K), B.mul_mem a.2 b.2⟩
  inf_le_left a b := by
    change (a : K) * (b : K) ≤ (a : K)
    simpa only [mul_one] using mul_le_mul_right (B.le_one b.2) (a : K)
  inf_le_right a b := by
    change (a : K) * (b : K) ≤ (b : K)
    simpa only [one_mul] using mul_le_mul_left (B.le_one a.2) (b : K)
  le_inf a b c hab hac := by
    change (a : K) ≤ (b : K) * (c : K)
    rw [← B.mul_self a.2]
    exact mul_le_mul' hab hac
  le_sup_inf a b c := by
    change ((a : K) + (b : K)) * ((a : K) + (c : K)) ≤ (a : K) + (b : K) * (c : K)
    rw [← B.add_mul_distrib a.2 b.2 c.2]
  bot := ⟨0, B.zero_mem⟩
  bot_le a := by
    change (0 : K) ≤ (a : K)
    rw [← idemSemiring_bot_eq_zero]
    exact bot_le
  top := ⟨1, B.one_mem⟩
  le_top a := B.le_one a.2
  compl a := ⟨(B.compl ⟨a.1, a.2⟩ : K), (B.compl ⟨a.1, a.2⟩).2⟩
  sdiff a b := ⟨(a : K) * (B.compl ⟨b.1, b.2⟩ : K), B.mul_mem a.2 (B.compl ⟨b.1, b.2⟩).2⟩
  himp a b := ⟨(B.compl ⟨a.1, a.2⟩ : K) + (b : K), B.add_mem (B.compl ⟨a.1, a.2⟩).2 b.2⟩
  inf_compl_le_bot a := by
    change (a : K) * (B.compl ⟨a.1, a.2⟩ : K) ≤ 0
    rw [B.mul_compl' ⟨a.1, a.2⟩]
  top_le_sup_compl a := by
    change (1 : K) ≤ (a : K) + (B.compl ⟨a.1, a.2⟩ : K)
    rw [B.add_compl' ⟨a.1, a.2⟩]
  sdiff_eq _ _ := rfl
  himp_eq _ _ := by
    apply Subtype.ext
    change (B.compl _ : K) + _ = _ + (B.compl _ : K)
    exact add_comm _ _

end

/-- Example 4(1) (`main.tex:320`): every Kleene algebra carries the trivial test subalgebra
`B = {0, 1}`. -/
noncomputable def trivial (K : Type*) [KleeneAlgebra K] : TestSubalgebra K where
  carrier := {0, 1}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr rfl
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (zero_add 1)
    · exact Or.inr (add_zero 1)
    · exact Or.inr (add_idem 1)
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_zero 0)
    · exact Or.inl (zero_mul 1)
    · exact Or.inl (mul_zero 1)
    · exact Or.inr (mul_one 1)
  compl b := by
    classical
    exact if (b : K) = 0 then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
  le_one' := by
    rintro b (rfl | rfl)
    · rw [← idemSemiring_bot_eq_zero]; exact bot_le
    · exact le_rfl
  mul_comm' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  mul_compl' := by
    classical
    rintro ⟨b, rfl | rfl⟩
    · simp
    · by_cases h : (1 : K) = 0 <;> simp [h]
  add_compl' := by
    classical
    rintro ⟨b, rfl | rfl⟩
    · simp
    · by_cases h : (1 : K) = 0 <;> simp [h]

end TestSubalgebra

/-- A Kleene algebra with tests (KAT, Definition 6, `main.tex:307-315`): a Kleene algebra `K`
equipped with a Boolean test subalgebra `tests`. -/
class KleeneAlgebraWithTests (K : Type*) extends KleeneAlgebra K where
  /-- The Boolean subalgebra `B ⊆ K` of tests. -/
  tests : TestSubalgebra K

/-- A `*`-continuous Kleene algebra with tests (`main.tex:314`). -/
class StarContinuousKAT (K : Type*) extends StarContinuousKleeneAlgebra K, KleeneAlgebraWithTests K

/-- A Kleene algebra with weights and tests (KAWT, Definition 7, `main.tex:363-373`): a KAT
equipped with a subsemiring `weights` (`S ⊆ K`) of weight elements. -/
class KAWT (K : Type*) extends KleeneAlgebraWithTests K where
  /-- The subsemiring `S ⊆ K` of weights. -/
  weights : Subsemiring K

/-- A `*`-continuous Kleene algebra with weights and tests (`main.tex:495`). -/
class StarContinuousKAWT (K : Type*) extends StarContinuousKAT K, KAWT K

/-- Remark at `main.tex:375`: every KAT `K` becomes a KAWT by choosing any subsemiring `S ⊆ K`. -/
@[expose, instance_reducible]
def kawtOfKAT {K : Type*} [KleeneAlgebraWithTests K] (S : Subsemiring K) : KAWT K where
  weights := S

/-- An isomorphism of Kleene algebras with tests preserving all KAT operations and the test
subalgebra (`main.tex:406`). -/
structure KATEquiv (K₁ K₂ : Type*) [KleeneAlgebraWithTests K₁] [KleeneAlgebraWithTests K₂]
    extends K₁ ≃+* K₂ where
  /-- Preservation of Kleene star. -/
  map_kstar' : ∀ x : K₁, toFun x∗ = (toFun x)∗
  /-- Exact correspondence of test subalgebras. -/
  mem_tests_iff' : ∀ x : K₁, x ∈ KleeneAlgebraWithTests.tests ↔
    toFun x ∈ KleeneAlgebraWithTests.tests
  /-- Preservation of test complementation. -/
  map_compl' : ∀ b : KleeneAlgebraWithTests.tests (K := K₁),
    toFun (KleeneAlgebraWithTests.tests.compl b : K₁) =
      (KleeneAlgebraWithTests.tests.compl ⟨toFun b.1, (mem_tests_iff' b.1).mp b.2⟩ : K₂)

/-- An isomorphism of Kleene algebras with weights and tests (`main.tex:537, 832-880`). -/
structure KAWTEquiv (K₁ K₂ : Type*) [KAWT K₁] [KAWT K₂]
    extends KATEquiv K₁ K₂ where
  /-- Exact correspondence of weight subsemirings. -/
  mem_weights_iff' : ∀ x : K₁, x ∈ KAWT.weights ↔ toFun x ∈ KAWT.weights

/-- A valuation of signature `Σ = (P, B, F)` in a KAWT `K` (Definition 7, `main.tex:372`):
an assignment of atomic programs to `K`, Boolean variables to `K.tests`, and weighting variables
to `K.weights`, extended homomorphically to `WRP_Σ`. -/
structure Valuation (P B F K : Type*) [KAWT K] where
  /-- Interpretation of atomic program variables `p ∈ P`. -/
  valProg : P → K
  /-- Interpretation of atomic Boolean variables `b ∈ B` as tests. -/
  valBool : B → KleeneAlgebraWithTests.tests (K := K)
  /-- Interpretation of atomic weighting variables `f ∈ F` as weights. -/
  valWeight : F → KAWT.weights (K := K)

namespace Valuation

variable {P B F K : Type*} [KAWT K]

/-- Homomorphic evaluation of Boolean test expressions into the Boolean algebra of tests
`K.tests` (Definition 7, `main.tex:372`). -/
def evalBoolSub (v : Valuation P B F K) :
    BoolExpr B → KleeneAlgebraWithTests.tests (K := K)
  | .var b => v.valBool b
  | .zero => ⊥
  | .one => ⊤
  | .mul b c => v.evalBoolSub b ⊓ v.evalBoolSub c
  | .add b c => v.evalBoolSub b ⊔ v.evalBoolSub c
  | .neg b => (v.evalBoolSub b)ᶜ

/-- Evaluation of Boolean test expressions as elements of `K`. -/
def evalBool (v : Valuation P B F K) (b : BoolExpr B) : K :=
  (v.evalBoolSub b : K)

theorem evalBool_mem_tests (v : Valuation P B F K) (b : BoolExpr B) :
    v.evalBool b ∈ KleeneAlgebraWithTests.tests :=
  (v.evalBoolSub b).2

theorem evalBool_le_one (v : Valuation P B F K) (b : BoolExpr B) :
    v.evalBool b ≤ 1 :=
  KleeneAlgebraWithTests.tests.le_one (v.evalBool_mem_tests b)

@[simp] theorem evalBool_var (v : Valuation P B F K) (b : B) :
    v.evalBool (.var b) = (v.valBool b : K) := by rfl
@[simp] theorem evalBool_zero (v : Valuation P B F K) :
    v.evalBool .zero = 0 := by rfl
@[simp] theorem evalBool_one (v : Valuation P B F K) :
    v.evalBool .one = 1 := by rfl
@[simp] theorem evalBool_mul (v : Valuation P B F K) (b c : BoolExpr B) :
    v.evalBool (.mul b c) = v.evalBool b * v.evalBool c := by rfl
@[simp] theorem evalBool_add (v : Valuation P B F K) (b c : BoolExpr B) :
    v.evalBool (.add b c) = v.evalBool b + v.evalBool c := by rfl
@[simp] theorem evalBoolSub_var (v : Valuation P B F K) (b : B) :
    v.evalBoolSub (.var b) = v.valBool b := by rfl
@[simp] theorem evalBool_neg (v : Valuation P B F K) (b : BoolExpr B) :
    v.evalBool (.neg b) = (KleeneAlgebraWithTests.tests.compl (v.evalBoolSub b) : K) := by rfl

/-- Homomorphic evaluation of weighting expressions into the subsemiring `K.weights`
(Definition 7, `main.tex:372`). -/
def evalWeightSub (v : Valuation P B F K) : WeightExpr F → KAWT.weights (K := K)
  | .var f => v.valWeight f
  | .zero => 0
  | .one => 1
  | .mul f g => v.evalWeightSub f * v.evalWeightSub g
  | .add f g => v.evalWeightSub f + v.evalWeightSub g

/-- Evaluation of weighting expressions as elements of `K`. -/
def evalWeight (v : Valuation P B F K) (f : WeightExpr F) : K :=
  (v.evalWeightSub f : K)

theorem evalWeight_mem_weights (v : Valuation P B F K) (f : WeightExpr F) :
    v.evalWeight f ∈ KAWT.weights :=
  (v.evalWeightSub f).2

@[simp] theorem evalWeight_var (v : Valuation P B F K) (f : F) :
    v.evalWeight (.var f) = (v.valWeight f : K) := by rfl
@[simp] theorem evalWeight_zero (v : Valuation P B F K) :
    v.evalWeight .zero = 0 := by rfl
@[simp] theorem evalWeight_one (v : Valuation P B F K) :
    v.evalWeight .one = 1 := by rfl
@[simp] theorem evalWeight_mul (v : Valuation P B F K) (f g : WeightExpr F) :
    v.evalWeight (.mul f g) = v.evalWeight f * v.evalWeight g := by rfl
@[simp] theorem evalWeight_add (v : Valuation P B F K) (f g : WeightExpr F) :
    v.evalWeight (.add f g) = v.evalWeight f + v.evalWeight g := by rfl

/-- Homomorphic evaluation of weighted regular programs `WRP_Σ` in a KAWT `K`
(Definition 7, `main.tex:372`). -/
def evalProg (v : Valuation P B F K) : WeightedProg P B F → K
  | .atom p => v.valProg p
  | .test b => v.evalBool b
  | .weight f => v.evalWeight f
  | .add p q => v.evalProg p + v.evalProg q
  | .mul p q => v.evalProg p * v.evalProg q
  | .star p => (v.evalProg p)∗

@[simp] theorem evalProg_atom (v : Valuation P B F K) (p : P) :
    v.evalProg (.atom p) = v.valProg p := by rfl
@[simp] theorem evalProg_test (v : Valuation P B F K) (b : BoolExpr B) :
    v.evalProg (.test b) = v.evalBool b := by rfl
@[simp] theorem evalProg_weight (v : Valuation P B F K) (f : WeightExpr F) :
    v.evalProg (.weight f) = v.evalWeight f := by rfl
@[simp] theorem evalProg_add (v : Valuation P B F K) (p q : WeightedProg P B F) :
    v.evalProg (.add p q) = v.evalProg p + v.evalProg q := by rfl
@[simp] theorem evalProg_mul (v : Valuation P B F K) (p q : WeightedProg P B F) :
    v.evalProg (.mul p q) = v.evalProg p * v.evalProg q := by rfl
@[simp] theorem evalProg_star (v : Valuation P B F K) (p : WeightedProg P B F) :
    v.evalProg (.star p) = (v.evalProg p)∗ := by rfl

@[simp]
theorem evalProg_pow (v : Valuation P B F K) (p : WeightedProg P B F) (n : ℕ) :
    v.evalProg (p.pow n) = (v.evalProg p) ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => simp [ih, pow_succ]

end Valuation

/-- Equivalence of two weighted regular programs `p, q ∈ WRP_Σ` across a class `ClassK` of KAWTs
(Definition 7, `main.tex:372-373`). -/
def ProgEquiv {P B F : Type*} (ClassK : ∀ K : Type u, KAWT K → Prop)
    (p q : WeightedProg P B F) : Prop :=
  ∀ (K : Type u) (inst : KAWT K), ClassK K inst →
    ∀ v : Valuation P B F K, v.evalProg p = v.evalProg q

end Papers.arxiv_2303_00322
