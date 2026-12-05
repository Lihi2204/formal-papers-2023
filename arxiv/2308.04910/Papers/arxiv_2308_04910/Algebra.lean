module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Algebraic Semiring Properties and Infinitary Operations

Algebraic properties of commutative naturally ordered semirings (additive, multiplicative, full,
and `n`-idempotence; absorption; lattice semirings) and bijection-invariant infinitary sum and
product operations from Sections 2, 3.1, and 4 of Brinke, Grädel, and Mrkonjić,
*Ehrenfeucht–Fraïssé Games in Semiring Semantics* (`arXiv:2308.04910v1`).

## Main declarations

* `Papers.arxiv_2308_04910.IsAddIdempotent`, `IsMulIdempotent`, `IsFullyIdempotent`,
  `IsAbsorptive`, `IsLatticeSemiring`, `IsFinNIdempotent`, `IsInfNIdempotent`: algebraic classes
  of commutative naturally ordered semirings.
* `Papers.arxiv_2308_04910.InfinitarySemiring`, `isum`, `iprod`: commutative naturally ordered
  semirings equipped with bijection-invariant infinitary sums and products extending finite `∑`
  and `∏`.
* `Papers.arxiv_2308_04910.InfinitaryHom`, `InfinitaryEquiv`: infinitary semiring homomorphisms
  and isomorphisms.

## Source correspondence

* Section 2 (`sect:defs`, `BrinkeGraedelMrkonjic.tex` L569–578): Semiring definitions, natural
  order, additive/multiplicative/full idempotence, and absorption.
* Section 3.1 (`BrinkeGraedelMrkonjic.tex` L842–848, L861): `n`-idempotence and equivalence of
  `1`-idempotence with full idempotence.
* Section 4 (`BrinkeGraedelMrkonjic.tex` L1125–1132): Infinitary sum and product operations.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2308_04910

universe w w' s t

/-! ### Algebraic properties of commutative naturally ordered semirings -/

/-- A semiring `S` is additively idempotent if `a + a = a` for all `a : S`. -/
def IsAddIdempotent (S : Type s) [Add S] : Prop :=
  ∀ a : S, a + a = a

theorem isAddIdempotent_def (S : Type s) [Add S] :
    IsAddIdempotent S = ∀ a : S, a + a = a := by rfl

@[simp]
theorem isAddIdempotent_iff {S : Type s} [Add S] :
    IsAddIdempotent S ↔ ∀ a : S, a + a = a := by rfl

/-- A semiring `S` is multiplicatively idempotent if `a * a = a` for all `a : S`. -/
def IsMulIdempotent (S : Type s) [Mul S] : Prop :=
  ∀ a : S, a * a = a

theorem isMulIdempotent_def (S : Type s) [Mul S] :
    IsMulIdempotent S = ∀ a : S, a * a = a := by rfl

@[simp]
theorem isMulIdempotent_iff {S : Type s} [Mul S] :
    IsMulIdempotent S ↔ ∀ a : S, a * a = a := by rfl

/-- A semiring `S` is fully idempotent if both addition and multiplication are idempotent. -/
def IsFullyIdempotent (S : Type s) [Add S] [Mul S] : Prop :=
  IsAddIdempotent S ∧ IsMulIdempotent S

theorem isFullyIdempotent_def (S : Type s) [Add S] [Mul S] :
    IsFullyIdempotent S = (IsAddIdempotent S ∧ IsMulIdempotent S) := by rfl

@[simp]
theorem isFullyIdempotent_iff {S : Type s} [Add S] [Mul S] :
    IsFullyIdempotent S ↔ IsAddIdempotent S ∧ IsMulIdempotent S := by rfl

/-- A semiring `S` is absorptive if `a + a * b = a` for all `a b : S`. -/
def IsAbsorptive (S : Type s) [Add S] [Mul S] : Prop :=
  ∀ a b : S, a + a * b = a

theorem isAbsorptive_def (S : Type s) [Add S] [Mul S] :
    IsAbsorptive S = ∀ a b : S, a + a * b = a := by rfl

@[simp]
theorem isAbsorptive_iff {S : Type s} [Add S] [Mul S] :
    IsAbsorptive S ↔ ∀ a b : S, a + a * b = a := by rfl

/-- Absorption `a + a * b = a` is equivalent to `a * b ≤ a` in the natural order. -/
theorem isAbsorptive_iff_mul_le {S : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] :
    IsAbsorptive S ↔ ∀ a b : S, a * b ≤ a := by
  constructor
  · intro h a b
    have h1 : a + a * b = a := h a b
    have hle : a * b ≤ a + a * b := le_add_self
    rwa [h1] at hle
  · intro h a b
    have h1 : 1 + b = 1 := le_antisymm (by simpa using h 1 (1 + b)) le_self_add
    calc
      a + a * b = a * (1 + b) := by rw [mul_add, mul_one]
      _ = a := by rw [h1, mul_one]

/-- Every absorptive semiring is additively idempotent. -/
theorem IsAbsorptive.isAddIdempotent {S : Type s} [Semiring S] (h : IsAbsorptive S) :
    IsAddIdempotent S := by
  intro a
  simpa using h a 1

/-- In an additively idempotent naturally ordered commutative monoid, `a ≤ b ↔ a + b = b`. -/
theorem le_iff_add_eq_right_of_isAddIdempotent {S : Type s} [AddCommMonoid S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hidem : IsAddIdempotent S) {a b : S} :
    a ≤ b ↔ a + b = b := by
  constructor
  · intro hab
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    rw [← add_assoc, hidem a]
  · intro h
    rw [← h]
    exact le_self_add

/-- A lattice semiring is a semiring that is both fully idempotent and absorptive. -/
def IsLatticeSemiring (S : Type s) [Add S] [Mul S] : Prop :=
  IsFullyIdempotent S ∧ IsAbsorptive S

theorem isLatticeSemiring_def (S : Type s) [Add S] [Mul S] :
    IsLatticeSemiring S = (IsFullyIdempotent S ∧ IsAbsorptive S) := by rfl

@[simp]
theorem isLatticeSemiring_iff {S : Type s} [Add S] [Mul S] :
    IsLatticeSemiring S ↔ IsFullyIdempotent S ∧ IsAbsorptive S := by rfl

/-- Finitary `n`-idempotence: for all `a : S` and `k, l ≥ n`, `k • a = l • a` and `a ^ k = a ^ l`.
-/
def IsFinNIdempotent (S : Type s) [Semiring S] (n : ℕ) : Prop :=
  ∀ (a : S) ⦃k l : ℕ⦄, n ≤ k → n ≤ l → k • a = l • a ∧ a ^ k = a ^ l

theorem isFinNIdempotent_def (S : Type s) [Semiring S] (n : ℕ) :
    IsFinNIdempotent S n =
      ∀ (a : S) ⦃k l : ℕ⦄, n ≤ k → n ≤ l → k • a = l • a ∧ a ^ k = a ^ l := by rfl

@[simp]
theorem isFinNIdempotent_iff {S : Type s} [Semiring S] {n : ℕ} :
    IsFinNIdempotent S n ↔
      ∀ (a : S) ⦃k l : ℕ⦄, n ≤ k → n ≤ l → k • a = l • a ∧ a ^ k = a ^ l := by rfl

/-- No nontrivial semiring is `0`-idempotent. -/
theorem not_isFinNIdempotent_zero {S : Type s} [Semiring S] [Nontrivial S] :
    ¬ IsFinNIdempotent S 0 := by
  intro h
  have h01 := (h (1 : S) (Nat.zero_le 0) (Nat.zero_le 1)).1
  simp at h01

/-- `1`-idempotence coincides with full idempotence. -/
theorem isFinNIdempotent_one_iff_isFullyIdempotent {S : Type s} [Semiring S] :
    IsFinNIdempotent S 1 ↔ IsFullyIdempotent S := by
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have ha := (h a (le_refl 1) (by decide : 1 ≤ 2)).1
      rwa [one_nsmul, two_nsmul, eq_comm] at ha
    · have ha := (h a (le_refl 1) (by decide : 1 ≤ 2)).2
      rwa [pow_one, sq, eq_comm] at ha
  · rintro ⟨hadd, hmul⟩ a k l hk hl
    have hnsmul : ∀ m : ℕ, 1 ≤ m → m • a = a := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with heq | hlt
        · obtain rfl : m = 0 := by omega
          simp
        · rw [succ_nsmul, ih (Nat.le_of_lt_succ hlt), hadd a]
    have hpow : ∀ m : ℕ, 1 ≤ m → a ^ m = a := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with heq | hlt
        · obtain rfl : m = 0 := by omega
          simp
        · rw [pow_succ, ih (Nat.le_of_lt_succ hlt), hmul a]
    exact ⟨(hnsmul k hk).trans (hnsmul l hl).symm, (hpow k hk).trans (hpow l hl).symm⟩

/-! ### Infinitary semirings and homomorphisms -/

/-- Fiber multiplicity profile `a ↦ ENat.card {i : ι // f i = a}` of an indexed family `f : ι → S`.
-/
noncomputable def fiberMult {S : Type s} {ι : Type w} (f : ι → S) (a : S) : ℕ∞ :=
  ENat.card {i : ι // f i = a}

theorem fiberMult_def {S : Type s} {ι : Type w} (f : ι → S) (a : S) :
    fiberMult f a = ENat.card {i : ι // f i = a} := by rfl

@[simp]
theorem fiberMult_comp_equiv {S : Type s} {ι : Type w} {ι' : Type w'} (e : ι' ≃ ι) (f : ι → S) :
    fiberMult (f ∘ e) = fiberMult f := by
  ext a
  unfold fiberMult
  refine ENat.card_congr ?_
  exact
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- Multiplicity profile of a constant family of cardinality `k : ℕ∞` with value `a : S`. -/
noncomputable def constMult {S : Type s} (a : S) (k : ℕ∞) (x : S) : ℕ∞ :=
  @ite _ (x = a) (Classical.propDecidable (x = a)) k 0

theorem constMult_def {S : Type s} (a : S) (k : ℕ∞) (x : S) :
    constMult a k x = @ite _ (x = a) (Classical.propDecidable (x = a)) k 0 := by rfl

@[simp]
theorem fiberMult_const {S : Type s} (ι : Type w) (a : S) :
    fiberMult (fun _ : ι ↦ a) = constMult a (ENat.card ι) := by
  classical
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp only [fiberMult, constMult, ↓reduceIte]
    exact ENat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)
  · have hemp : IsEmpty {i : ι // a = x} := ⟨fun ⟨_, h⟩ ↦ hxa h.symm⟩
    simp only [fiberMult, constMult, hxa, ↓reduceIte]
    exact (ENat.card_eq_zero_iff_empty _).mpr hemp

/-- Canonical realization index type in `Type s` for a multiplicity profile `μ : S → ℕ∞`. -/
abbrev MultCarrier {S : Type s} (μ : S → ℕ∞) : Type s :=
  Σ a : S, {n : ℕ // (n : ℕ∞) < μ a}

private lemma enat_card_lt_nat_eq (k : ℕ∞) :
    ENat.card {n : ℕ // (n : ℕ∞) < k} = k := by
  cases k with
  | top =>
    have hinf : Infinite {n : ℕ // (n : ℕ∞) < ⊤} :=
      Infinite.of_injective (fun n : ℕ ↦ (⟨n, ENat.natCast_lt_top n⟩ : {n : ℕ // (n : ℕ∞) < ⊤}))
        fun _ _ h ↦ congrArg Subtype.val h
    exact ENat.card_eq_top_of_infinite
  | coe m =>
    have e : {n : ℕ // (n : ℕ∞) < (m : ℕ∞)} ≃ Fin m :=
      { toFun := fun x ↦ ⟨x.1, Nat.cast_lt.mp x.2⟩
        invFun := fun y ↦ ⟨y.1, Nat.cast_lt.mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa using ENat.card_congr e

@[simp]
theorem fiberMult_multCarrier_fst {S : Type s} (μ : S → ℕ∞) :
    fiberMult (Sigma.fst : MultCarrier μ → S) = μ := by
  ext a
  unfold fiberMult
  have e : {x : Σ b : S, {n : ℕ // (n : ℕ∞) < μ b} // x.1 = a} ≃ {n : ℕ // (n : ℕ∞) < μ a} :=
    { toFun := fun ⟨⟨b, n⟩, hb⟩ ↦ hb ▸ n
      invFun := fun n ↦ ⟨⟨a, n⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hb⟩ ↦ by subst hb; rfl
      right_inv := fun _ ↦ rfl }
  rw [ENat.card_congr e, enat_card_lt_nat_eq]

private lemma fiberMult_comp_eq_of_fiberMult_eq {S : Type s} {T : Type t} (h : S → T)
    {ι₁ : Type w} {ι₂ : Type w'} (f₁ : ι₁ → S) (f₂ : ι₂ → S)
    (hμ : fiberMult f₁ = fiberMult f₂) :
    fiberMult (h ∘ f₁) = fiberMult (h ∘ f₂) := by
  ext b
  simp only [fiberMult, Function.comp_apply]
  have e₁ : {i : ι₁ // h (f₁ i) = b} ≃ Σ a : {a : S // h a = b}, {i : ι₁ // f₁ i = a.1} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨⟨f₁ i, hi⟩, ⟨i, rfl⟩⟩
      invFun := fun ⟨a, ⟨i, hi⟩⟩ ↦ ⟨i, by rw [hi]; exact a.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨a, ha⟩, ⟨i, hi⟩⟩ ↦ by
        dsimp at hi ⊢
        subst hi
        rfl }
  have e₂ : {i : ι₂ // h (f₂ i) = b} ≃ Σ a : {a : S // h a = b}, {i : ι₂ // f₂ i = a.1} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨⟨f₂ i, hi⟩, ⟨i, rfl⟩⟩
      invFun := fun ⟨a, ⟨i, hi⟩⟩ ↦ ⟨i, by rw [hi]; exact a.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨a, ha⟩, ⟨i, hi⟩⟩ ↦ by
        dsimp at hi ⊢
        subst hi
        rfl }
  rw [ENat.card_congr e₁, ENat.card_congr e₂]
  have hcard (a : S) : ENat.card {i : ι₁ // f₁ i = a} = ENat.card {i : ι₂ // f₂ i = a} :=
    congrFun hμ a
  by_cases hfin₁ : Finite (Σ a : {a : S // h a = b}, {i : ι₁ // f₁ i = a.1})
  · have hfib_eqv (a : {a : S // h a = b}) :
        Nonempty ({i : ι₁ // f₁ i = a.1} ≃ {i : ι₂ // f₂ i = a.1}) := by
      have hfib₁ : Finite {i : ι₁ // f₁ i = a.1} :=
        Finite.of_injective
          (fun x : {i : ι₁ // f₁ i = a.1} ↦ (⟨a, x⟩ : Σ u, {i : ι₁ // f₁ i = u.1}))
          fun _ _ h' ↦ by cases h'; rfl
      have hfib₂ : Finite {i : ι₂ // f₂ i = a.1} := by
        rw [← ENat.card_lt_top, ← hcard a.1, ENat.card_lt_top]
        exact hfib₁
      let _ := Fintype.ofFinite {i : ι₁ // f₁ i = a.1}
      let _ := Fintype.ofFinite {i : ι₂ // f₂ i = a.1}
      have hc : Fintype.card {i : ι₁ // f₁ i = a.1} = Fintype.card {i : ι₂ // f₂ i = a.1} := by
        simpa using hcard a.1
      exact ⟨Fintype.equivOfCardEq hc⟩
    let eqv := fun a ↦ Classical.choice (hfib_eqv a)
    exact ENat.card_congr (Equiv.sigmaCongrRight eqv)
  · have hinf₁ : Infinite (Σ a : {a : S // h a = b}, {i : ι₁ // f₁ i = a.1}) :=
      not_finite_iff_infinite.mp hfin₁
    have hinf₂ : Infinite (Σ a : {a : S // h a = b}, {i : ι₂ // f₂ i = a.1}) := by
      by_contra hnot
      have hfin₂ : Finite (Σ a : {a : S // h a = b}, {i : ι₂ // f₂ i = a.1}) :=
        not_infinite_iff_finite.mp hnot
      have hfib_eqv (a : {a : S // h a = b}) :
          Nonempty ({i : ι₁ // f₁ i = a.1} ≃ {i : ι₂ // f₂ i = a.1}) := by
        have hfib₂ : Finite {i : ι₂ // f₂ i = a.1} :=
          Finite.of_injective
            (fun x : {i : ι₂ // f₂ i = a.1} ↦ (⟨a, x⟩ : Σ u, {i : ι₂ // f₂ i = u.1}))
            fun _ _ h' ↦ by cases h'; rfl
        have hfib₁ : Finite {i : ι₁ // f₁ i = a.1} := by
          rw [← ENat.card_lt_top, hcard a.1, ENat.card_lt_top]
          exact hfib₂
        let _ := Fintype.ofFinite {i : ι₁ // f₁ i = a.1}
        let _ := Fintype.ofFinite {i : ι₂ // f₂ i = a.1}
        have hc : Fintype.card {i : ι₁ // f₁ i = a.1} = Fintype.card {i : ι₂ // f₂ i = a.1} := by
          simpa using hcard a.1
        exact ⟨Fintype.equivOfCardEq hc⟩
      let eqv := fun a ↦ Classical.choice (hfib_eqv a)
      exact hfin₁ (Finite.of_equiv _ (Equiv.sigmaCongrRight eqv).symm)
    rw [ENat.card_eq_top_of_infinite, ENat.card_eq_top_of_infinite]

/-- A commutative naturally ordered nontrivial semiring equipped with infinitary sum and product
operations on multiplicity profiles extending finite sums and products and satisfying zero
neutrality, binary additivity/multiplicativity on disjoint unions, monotonicity, and fiberwise
associativity (`BrinkeGraedelMrkonjic.tex` L1128–1132, L1616). -/
class InfinitarySemiring (S : Type s) extends CommSemiring S, PartialOrder S,
    CanonicallyOrderedAdd S, Nontrivial S where
  /-- Infinitary sum determined by fiber multiplicities in `ℕ∞`. -/
  msum : (S → ℕ∞) → S
  /-- Infinitary product determined by fiber multiplicities in `ℕ∞`. -/
  mprod : (S → ℕ∞) → S
  /-- Agreement of `msum` with finite sums on `Fin k`. -/
  msum_fin : ∀ {k : ℕ} (f : Fin k → S), msum (fiberMult f) = ∑ i, f i
  /-- Agreement of `mprod` with finite products on `Fin k`. -/
  mprod_fin : ∀ {k : ℕ} (f : Fin k → S), mprod (fiberMult f) = ∏ i, f i
  /-- Constant `0` sums evaluate to `0`. -/
  msum_const_zero : ∀ k : ℕ∞, msum (constMult 0 k) = 0
  /-- Any product containing at least one `0` factor evaluates to `0`. -/
  mprod_of_zero_pos : ∀ μ : S → ℕ∞, μ 0 ≠ 0 → mprod μ = 0
  /-- Disjoint-union additivity of `msum`. -/
  msum_add : ∀ μ₁ μ₂ : S → ℕ∞, msum (μ₁ + μ₂) = msum μ₁ + msum μ₂
  /-- Disjoint-union multiplicativity of `mprod`. -/
  mprod_add : ∀ μ₁ μ₂ : S → ℕ∞, mprod (μ₁ + μ₂) = mprod μ₁ * mprod μ₂
  /-- Pointwise monotonicity of `msum` over `Type s` index sets. -/
  msum_mono_carrier : ∀ {ι : Type s} {f g : ι → S},
    (∀ i, f i ≤ g i) → msum (fiberMult f) ≤ msum (fiberMult g)
  /-- Pointwise monotonicity of `mprod` over `Type s` index sets. -/
  mprod_mono_carrier : ∀ {ι : Type s} {f g : ι → S},
    (∀ i, f i ≤ g i) → mprod (fiberMult f) ≤ mprod (fiberMult g)
  /-- Fiberwise associativity of `msum`. -/
  msum_fiber : ∀ μ : S → ℕ∞,
    msum μ = msum (fiberMult fun a : S ↦ msum (constMult a (μ a)))
  /-- Fiberwise associativity of `mprod`. -/
  mprod_fiber : ∀ μ : S → ℕ∞,
    mprod μ = mprod (fiberMult fun a : S ↦ mprod (constMult a (μ a)))

/-- Infinitary sum `∑_{i : ι} f i` in an `InfinitarySemiring`. -/
noncomputable def isum {S : Type s} [InfinitarySemiring S] {ι : Type w} (f : ι → S) : S :=
  InfinitarySemiring.msum (fiberMult f)

theorem isum_def {S : Type s} [InfinitarySemiring S] {ι : Type w} (f : ι → S) :
    isum f = InfinitarySemiring.msum (fiberMult f) := by rfl

/-- Infinitary product `∏_{i : ι} f i` in an `InfinitarySemiring`. -/
noncomputable def iprod {S : Type s} [InfinitarySemiring S] {ι : Type w} (f : ι → S) : S :=
  InfinitarySemiring.mprod (fiberMult f)

theorem iprod_def {S : Type s} [InfinitarySemiring S] {ι : Type w} (f : ι → S) :
    iprod f = InfinitarySemiring.mprod (fiberMult f) := by rfl

@[simp]
theorem isum_comp_equiv {S : Type s} [InfinitarySemiring S] {ι : Type w} {ι' : Type w'}
    (e : ι' ≃ ι) (f : ι → S) : isum (f ∘ e) = isum f := by
  simp [isum]

@[simp]
theorem iprod_comp_equiv {S : Type s} [InfinitarySemiring S] {ι : Type w} {ι' : Type w'}
    (e : ι' ≃ ι) (f : ι → S) : iprod (f ∘ e) = iprod f := by
  simp [iprod]

@[simp]
theorem isum_fintype {S : Type s} [InfinitarySemiring S] {ι : Type w} [Fintype ι] (f : ι → S) :
    isum f = ∑ i, f i := by
  classical
  let e := Fintype.equivFin ι
  have h1 : isum f = isum (f ∘ e.symm) := (isum_comp_equiv e.symm f).symm
  rw [h1, isum, InfinitarySemiring.msum_fin]
  exact Equiv.sum_comp e.symm f

@[simp]
theorem iprod_fintype {S : Type s} [InfinitarySemiring S] {ι : Type w} [Fintype ι] (f : ι → S) :
    iprod f = ∏ i, f i := by
  classical
  let e := Fintype.equivFin ι
  have h1 : iprod f = iprod (f ∘ e.symm) := (iprod_comp_equiv e.symm f).symm
  rw [h1, iprod, InfinitarySemiring.mprod_fin]
  exact Equiv.prod_comp e.symm f

@[simp]
theorem isum_zero {S : Type s} [InfinitarySemiring S] (ι : Type w) :
    isum (fun _ : ι ↦ (0 : S)) = 0 := by
  simp [isum, InfinitarySemiring.msum_const_zero]

theorem iprod_eq_zero_of_exists_zero {S : Type s} [InfinitarySemiring S] {ι : Type w}
    {f : ι → S} (h : ∃ i, f i = 0) : iprod f = 0 := by
  apply InfinitarySemiring.mprod_of_zero_pos
  obtain ⟨i, hi⟩ := h
  have _ : Nonempty {j : ι // f j = 0} := ⟨⟨i, hi⟩⟩
  simp [fiberMult]

theorem fiberMult_sumElim {S : Type s} {ι₁ : Type w} {ι₂ : Type w'}
    (f₁ : ι₁ → S) (f₂ : ι₂ → S) :
    fiberMult (Sum.elim f₁ f₂) = fiberMult f₁ + fiberMult f₂ := by
  ext a
  simp only [fiberMult, Pi.add_apply]
  have e : {x : ι₁ ⊕ ι₂ // Sum.elim f₁ f₂ x = a} ≃
      {i : ι₁ // f₁ i = a} ⊕ {j : ι₂ // f₂ j = a} :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl i => .inl ⟨i, hx⟩
        | .inr j => .inr ⟨j, hx⟩
      invFun := fun y ↦
        match y with
        | .inl ⟨i, hi⟩ => ⟨.inl i, hi⟩
        | .inr ⟨j, hj⟩ => ⟨.inr j, hj⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }
  rw [ENat.card_congr e, ENat.card_sum]

theorem isum_sumElim {S : Type s} [InfinitarySemiring S] {ι₁ : Type w} {ι₂ : Type w'}
    (f₁ : ι₁ → S) (f₂ : ι₂ → S) :
    isum (Sum.elim f₁ f₂) = isum f₁ + isum f₂ := by
  rw [isum, fiberMult_sumElim, InfinitarySemiring.msum_add, ← isum, ← isum]

theorem iprod_sumElim {S : Type s} [InfinitarySemiring S] {ι₁ : Type w} {ι₂ : Type w'}
    (f₁ : ι₁ → S) (f₂ : ι₂ → S) :
    iprod (Sum.elim f₁ f₂) = iprod f₁ * iprod f₂ := by
  rw [iprod, fiberMult_sumElim, InfinitarySemiring.mprod_add, ← iprod, ← iprod]

/-- Universe-polymorphic monotonicity of `isum`. -/
theorem isum_mono {S : Type s} [InfinitarySemiring S] {ι : Type w} {f g : ι → S}
    (h : ∀ i, f i ≤ g i) : isum f ≤ isum g := by
  let fg : ι → {p : S × S // p.1 ≤ p.2} := fun i ↦ ⟨(f i, g i), h i⟩
  let M := MultCarrier (fiberMult fg)
  have hμ : fiberMult (Sigma.fst : M → {p : S × S // p.1 ≤ p.2}) = fiberMult fg :=
    fiberMult_multCarrier_fst _
  have hf : fiberMult ((fun x : {p : S × S // p.1 ≤ p.2} ↦ x.1.1) ∘ (Sigma.fst : M → _)) =
      fiberMult f :=
    fiberMult_comp_eq_of_fiberMult_eq (fun x ↦ x.1.1) _ fg hμ
  have hg : fiberMult ((fun x : {p : S × S // p.1 ≤ p.2} ↦ x.1.2) ∘ (Sigma.fst : M → _)) =
      fiberMult g :=
    fiberMult_comp_eq_of_fiberMult_eq (fun x ↦ x.1.2) _ fg hμ
  rw [isum, isum, ← hf, ← hg]
  exact InfinitarySemiring.msum_mono_carrier fun z ↦ z.1.2

/-- Universe-polymorphic monotonicity of `iprod`. -/
theorem iprod_mono {S : Type s} [InfinitarySemiring S] {ι : Type w} {f g : ι → S}
    (h : ∀ i, f i ≤ g i) : iprod f ≤ iprod g := by
  let fg : ι → {p : S × S // p.1 ≤ p.2} := fun i ↦ ⟨(f i, g i), h i⟩
  let M := MultCarrier (fiberMult fg)
  have hμ : fiberMult (Sigma.fst : M → {p : S × S // p.1 ≤ p.2}) = fiberMult fg :=
    fiberMult_multCarrier_fst _
  have hf : fiberMult ((fun x : {p : S × S // p.1 ≤ p.2} ↦ x.1.1) ∘ (Sigma.fst : M → _)) =
      fiberMult f :=
    fiberMult_comp_eq_of_fiberMult_eq (fun x ↦ x.1.1) _ fg hμ
  have hg : fiberMult ((fun x : {p : S × S // p.1 ≤ p.2} ↦ x.1.2) ∘ (Sigma.fst : M → _)) =
      fiberMult g :=
    fiberMult_comp_eq_of_fiberMult_eq (fun x ↦ x.1.2) _ fg hμ
  rw [iprod, iprod, ← hf, ← hg]
  exact InfinitarySemiring.mprod_mono_carrier fun z ↦ z.1.2

/-- Infinitary `n`-idempotence (`BrinkeGraedelMrkonjic.tex` L842–848 and L1132): constant sums and
products agree across all finite or infinite index sets of cardinality at least `n`. -/
def IsInfNIdempotent (S : Type s) [InfinitarySemiring S] (n : ℕ) : Prop :=
  ∀ (a : S) ⦃k l : ℕ∞⦄, (n : ℕ∞) ≤ k → (n : ℕ∞) ≤ l →
    InfinitarySemiring.msum (constMult a k) = InfinitarySemiring.msum (constMult a l) ∧
    InfinitarySemiring.mprod (constMult a k) = InfinitarySemiring.mprod (constMult a l)

theorem isInfNIdempotent_def (S : Type s) [InfinitarySemiring S] (n : ℕ) :
  IsInfNIdempotent S n =
    ∀ (a : S) ⦃k l : ℕ∞⦄, (n : ℕ∞) ≤ k → (n : ℕ∞) ≤ l →
      InfinitarySemiring.msum (constMult a k) = InfinitarySemiring.msum (constMult a l) ∧
      InfinitarySemiring.mprod (constMult a k) = InfinitarySemiring.mprod (constMult a l) := by
  rfl

theorem IsInfNIdempotent.isum_const_eq {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (h : IsInfNIdempotent S n) (a : S) {I : Type w} {J : Type w'}
    (hI : (n : ℕ∞) ≤ ENat.card I) (hJ : (n : ℕ∞) ≤ ENat.card J) :
    isum (fun _ : I ↦ a) = isum (fun _ : J ↦ a) := by
  simpa [isum] using (h a hI hJ).1

theorem IsInfNIdempotent.iprod_const_eq {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (h : IsInfNIdempotent S n) (a : S) {I : Type w} {J : Type w'}
    (hI : (n : ℕ∞) ≤ ENat.card I) (hJ : (n : ℕ∞) ≤ ENat.card J) :
    iprod (fun _ : I ↦ a) = iprod (fun _ : J ↦ a) := by
  simpa [iprod] using (h a hI hJ).2

theorem IsInfNIdempotent.isFinNIdempotent {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (h : IsInfNIdempotent S n) : IsFinNIdempotent S n := by
  intro a k l hk hl
  have hI : (n : ℕ∞) ≤ ENat.card (Fin k) := by simpa using hk
  have hJ : (n : ℕ∞) ≤ ENat.card (Fin l) := by simpa using hl
  have hs := h.isum_const_eq a hI hJ
  have hp := h.iprod_const_eq a hI hJ
  simpa using And.intro hs hp

theorem not_isInfNIdempotent_zero {S : Type s} [InfinitarySemiring S] :
    ¬ IsInfNIdempotent S 0 :=
  fun h ↦ not_isFinNIdempotent_zero h.isFinNIdempotent

/-- Under `IsInfNIdempotent S n`, `isum` depends only on fiber multiplicities capped at `n`. -/
theorem IsInfNIdempotent.isum_eq_of_min_fiberMult_eq {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (hn : IsInfNIdempotent S n) {ι₁ : Type w} {ι₂ : Type w'} (f : ι₁ → S) (g : ι₂ → S)
    (hmin : ∀ a : S, min (fiberMult f a) (n : ℕ∞) = min (fiberMult g a) (n : ℕ∞)) :
    isum f = isum g := by
  rw [isum, isum, InfinitarySemiring.msum_fiber (fiberMult f),
    InfinitarySemiring.msum_fiber (fiberMult g)]
  congr 2
  ext a
  by_cases hfa : (n : ℕ∞) ≤ fiberMult f a
  · have hga : (n : ℕ∞) ≤ fiberMult g a := by
      have hm := hmin a
      rw [min_eq_right hfa] at hm
      exact hm ▸ min_le_left _ _
    exact (hn a hfa hga).1
  · have hlt : fiberMult f a < (n : ℕ∞) := not_le.mp hfa
    have hm := hmin a
    rw [min_eq_left hlt.le] at hm
    have hga : fiberMult g a = fiberMult f a := by
      rcases le_total (fiberMult g a) (n : ℕ∞) with hle | hge
      · rw [min_eq_left hle] at hm
        exact hm.symm
      · rw [min_eq_right hge] at hm
        exact absurd hm hlt.ne
    rw [hga]

/-- Under `IsInfNIdempotent S n`, `iprod` depends only on fiber multiplicities capped at `n`. -/
theorem IsInfNIdempotent.iprod_eq_of_min_fiberMult_eq {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (hn : IsInfNIdempotent S n) {ι₁ : Type w} {ι₂ : Type w'} (f : ι₁ → S) (g : ι₂ → S)
    (hmin : ∀ a : S, min (fiberMult f a) (n : ℕ∞) = min (fiberMult g a) (n : ℕ∞)) :
    iprod f = iprod g := by
  rw [iprod, iprod, InfinitarySemiring.mprod_fiber (fiberMult f),
    InfinitarySemiring.mprod_fiber (fiberMult g)]
  congr 2
  ext a
  by_cases hfa : (n : ℕ∞) ≤ fiberMult f a
  · have hga : (n : ℕ∞) ≤ fiberMult g a := by
      have hm := hmin a
      rw [min_eq_right hfa] at hm
      exact hm ▸ min_le_left _ _
    exact (hn a hfa hga).2
  · have hlt : fiberMult f a < (n : ℕ∞) := not_le.mp hfa
    have hm := hmin a
    rw [min_eq_left hlt.le] at hm
    have hga : fiberMult g a = fiberMult f a := by
      rcases le_total (fiberMult g a) (n : ℕ∞) with hle | hge
      · rw [min_eq_left hle] at hm
        exact hm.symm
      · rw [min_eq_right hge] at hm
        exact absurd hm hlt.ne
    rw [hga]

/-- A semiring homomorphism between infinitary semirings that preserves infinitary sums and
products across arbitrary index types. -/
structure InfinitaryHom (S : Type s) (T : Type t) [InfinitarySemiring S] [InfinitarySemiring T]
    extends S →+* T where
  /-- Preservation of infinitary sums on canonical `MultCarrier` families. -/
  map_isum_carrier' : ∀ μ : S → ℕ∞,
    toRingHom (isum (Sigma.fst : MultCarrier μ → S)) =
      isum (fun x : MultCarrier μ ↦ toRingHom x.1)
  /-- Preservation of infinitary products on canonical `MultCarrier` families. -/
  map_iprod_carrier' : ∀ μ : S → ℕ∞,
    toRingHom (iprod (Sigma.fst : MultCarrier μ → S)) =
      iprod (fun x : MultCarrier μ ↦ toRingHom x.1)

instance instFunLikeInfinitaryHom (S : Type s) (T : Type t) [InfinitarySemiring S]
    [InfinitarySemiring T] : FunLike (InfinitaryHom S T) S T where
  coe f := f.toRingHom
  coe_injective f g h := by
    cases f with | mk rf hf1 hf2 =>
    cases g with | mk rg hg1 hg2 =>
    have hr : rf = rg := DFunLike.coe_injective h
    subst hr
    rfl

@[ext]
theorem InfinitaryHom.ext {S : Type s} {T : Type t} [InfinitarySemiring S] [InfinitarySemiring T]
    {f g : InfinitaryHom S T} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem InfinitaryHom.coe_toRingHom {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (f : InfinitaryHom S T) (x : S) : f.toRingHom x = f x := by rfl

@[simp]
theorem InfinitaryHom.map_zero {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (f : InfinitaryHom S T) : f 0 = 0 := f.toRingHom.map_zero

@[simp]
theorem InfinitaryHom.map_one {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (f : InfinitaryHom S T) : f 1 = 1 := f.toRingHom.map_one

@[simp]
theorem InfinitaryHom.map_add {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (f : InfinitaryHom S T) (x y : S) : f (x + y) = f x + f y :=
  f.toRingHom.map_add x y

@[simp]
theorem InfinitaryHom.map_mul {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (f : InfinitaryHom S T) (x y : S) : f (x * y) = f x * f y :=
  f.toRingHom.map_mul x y

@[simp]
theorem InfinitaryHom.map_isum {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (φ : InfinitaryHom S T) {ι : Type w} (f : ι → S) :
    φ (isum f) = isum (φ ∘ f) := by
  have h1 : isum f = isum (Sigma.fst : MultCarrier (fiberMult f) → S) := by
    simp [isum]
  have h2 : fiberMult (φ ∘ (Sigma.fst : MultCarrier (fiberMult f) → S)) = fiberMult (φ ∘ f) :=
    fiberMult_comp_eq_of_fiberMult_eq φ _ f (fiberMult_multCarrier_fst (fiberMult f))
  rw [h1]
  exact (φ.map_isum_carrier' (fiberMult f)).trans (congrArg InfinitarySemiring.msum h2)

@[simp]
theorem InfinitaryHom.map_iprod {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (φ : InfinitaryHom S T) {ι : Type w} (f : ι → S) :
    φ (iprod f) = iprod (φ ∘ f) := by
  have h1 : iprod f = iprod (Sigma.fst : MultCarrier (fiberMult f) → S) := by
    simp [iprod]
  have h2 : fiberMult (φ ∘ (Sigma.fst : MultCarrier (fiberMult f) → S)) = fiberMult (φ ∘ f) :=
    fiberMult_comp_eq_of_fiberMult_eq φ _ f (fiberMult_multCarrier_fst (fiberMult f))
  rw [h1]
  exact (φ.map_iprod_carrier' (fiberMult f)).trans (congrArg InfinitarySemiring.mprod h2)

/-- Helper constructor for `InfinitaryHom` from preservation of `isum` and `iprod` on `Type s`. -/
def InfinitaryHom.ofMap {S : Type s} {T : Type t} [InfinitarySemiring S] [InfinitarySemiring T]
    (h : S →+* T)
    (hsum : ∀ {ι : Type s} (f : ι → S), h (isum f) = isum (h ∘ f))
    (hprod : ∀ {ι : Type s} (f : ι → S), h (iprod f) = iprod (h ∘ f)) :
    InfinitaryHom S T where
  toRingHom := h
  map_isum_carrier' _ := hsum _
  map_iprod_carrier' _ := hprod _

@[simp]
theorem InfinitaryHom.ofMap_apply {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (h : S →+* T)
    (hsum : ∀ {ι : Type s} (f : ι → S), h (isum f) = isum (h ∘ f))
    (hprod : ∀ {ι : Type s} (f : ι → S), h (iprod f) = iprod (h ∘ f)) (x : S) :
    InfinitaryHom.ofMap h hsum hprod x = h x := by rfl

/-- An isomorphism of infinitary semirings. -/
structure InfinitaryEquiv (S : Type s) (T : Type t) [InfinitarySemiring S] [InfinitarySemiring T]
    extends S ≃+* T where
  /-- Forward preservation of infinitary sums. -/
  map_isum' : ∀ {ι : Type s} (f : ι → S), toRingEquiv (isum f) = isum (toRingEquiv ∘ f)
  /-- Forward preservation of infinitary products. -/
  map_iprod' : ∀ {ι : Type s} (f : ι → S), toRingEquiv (iprod f) = iprod (toRingEquiv ∘ f)

/-- Forward `InfinitaryHom` of an `InfinitaryEquiv`. -/
def InfinitaryEquiv.toInfinitaryHom {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (e : InfinitaryEquiv S T) : InfinitaryHom S T :=
  InfinitaryHom.ofMap e.toRingEquiv.toRingHom e.map_isum' e.map_iprod'

/-- Inverse `InfinitaryHom` of an `InfinitaryEquiv`. -/
def InfinitaryEquiv.symmInfinitaryHom {S : Type s} {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] (e : InfinitaryEquiv S T) : InfinitaryHom T S :=
  InfinitaryHom.ofMap e.toRingEquiv.symm.toRingHom
    (fun {ι} g ↦ by
      apply e.toRingEquiv.injective
      have h := e.toInfinitaryHom.map_isum (fun i : ι ↦ e.toRingEquiv.symm (g i))
      have hfg : (e.toInfinitaryHom ∘ fun i : ι ↦ e.toRingEquiv.symm (g i)) = g := by
        ext i
        exact e.toRingEquiv.apply_symm_apply (g i)
      have hlhs : e.toRingEquiv (e.toRingEquiv.symm (isum g)) = isum g :=
        e.toRingEquiv.apply_symm_apply (isum g)
      have hrhs : e.toRingEquiv (isum fun i : ι ↦ e.toRingEquiv.symm (g i)) = isum g := by
        calc
          e.toRingEquiv (isum fun i : ι ↦ e.toRingEquiv.symm (g i)) =
              e.toInfinitaryHom (isum fun i : ι ↦ e.toRingEquiv.symm (g i)) := rfl
          _ = isum (e.toInfinitaryHom ∘ fun i : ι ↦ e.toRingEquiv.symm (g i)) := h
          _ = isum g := by rw [hfg]
      exact hlhs.trans hrhs.symm)
    (fun {ι} g ↦ by
      apply e.toRingEquiv.injective
      have h := e.toInfinitaryHom.map_iprod (fun i : ι ↦ e.toRingEquiv.symm (g i))
      have hfg : (e.toInfinitaryHom ∘ fun i : ι ↦ e.toRingEquiv.symm (g i)) = g := by
        ext i
        exact e.toRingEquiv.apply_symm_apply (g i)
      have hlhs : e.toRingEquiv (e.toRingEquiv.symm (iprod g)) = iprod g :=
        e.toRingEquiv.apply_symm_apply (iprod g)
      have hrhs : e.toRingEquiv (iprod fun i : ι ↦ e.toRingEquiv.symm (g i)) = iprod g := by
        calc
          e.toRingEquiv (iprod fun i : ι ↦ e.toRingEquiv.symm (g i)) =
              e.toInfinitaryHom (iprod fun i : ι ↦ e.toRingEquiv.symm (g i)) := rfl
          _ = iprod (e.toInfinitaryHom ∘ fun i : ι ↦ e.toRingEquiv.symm (g i)) := h
          _ = iprod g := by rw [hfg]
      exact hlhs.trans hrhs.symm)

end Papers.arxiv_2308_04910
