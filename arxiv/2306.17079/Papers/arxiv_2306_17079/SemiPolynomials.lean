module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v1),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Semi-polynomials over a Field and the Identity Principle

This file formalizes Section 2.2 of Antonio Pasini, *Embeddings and hyperplanes of the Lie
incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$* (`arXiv:2306.17079v1`), under standard Lean
axioms.

Given a field `F`, we construct:
1. The free `ℤ`-module `AutModule F` (`\mathfrak{M}(\mathbb{F})`) on the automorphism group
   `F ≃+* F` and its nonnegative submonoid `AutPosMonoid F` (`\mathfrak{M}^+(\mathbb{F})`),
   together with the additive weight `autPosWeight` (`w(\gamma)`) and the evaluation map
   `autEval` (`t^\gamma = \prod_\sigma \sigma(t^{k_\sigma})`).
2. The congruence relation `autPosAddCon F` (`\gamma_1 \sim \gamma_2 \iff \forall t, t^{\gamma_1} =
   t^{\gamma_2}`), the quotient commutative monoid `AutQuotMonoid F`
   (`\mathfrak{M}^{[+]}(\mathbb{F})`), its quotient map `mkAutQuot`, well-defined evaluation
   `autQuotEval`, and minimal representative weight `autQuotWeight`, together with the sharp
   finite-field bound `autQuotWeight X < Fintype.card F`.
3. Multi-variable semi-monomials `SemiMonomial F m` and semi-polynomials `SemiPolynomial F m`
   with `WithBot ℕ`-valued degree (`⊥` for the null semi-monomial / null semi-polynomial) and
   evaluation `SemiPolynomial.eval`, culminating in the multi-variable Identity Principle.
4. Coefficient-extraction lemmas (`fin_sum_autQuotEval_eq_zero_iff` and
   `eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type`) and single-variable exponent separation
   lemmas in `AutQuotMonoid F` used in the uniqueness analysis of twisted embeddings.

## Main declarations

* `Papers.arxiv_2306_17079.AutModule`: the free `ℤ`-module `(F ≃+* F) →₀ ℤ`.
* `Papers.arxiv_2306_17079.AutPosMonoid`: the nonnegative exponent monoid `(F ≃+* F) →₀ ℕ`.
* `Papers.arxiv_2306_17079.autPosToModule`: injective embedding `AutPosMonoid F →+ AutModule F`
  whose range is `{η | ∀ σ, 0 ≤ η σ}`.
* `Papers.arxiv_2306_17079.autPosWeight`: weight `w(γ) = ∑ σ, γ σ` on `AutPosMonoid F`.
* `Papers.arxiv_2306_17079.autEval`: evaluation `t^γ = ∏ σ, σ (t ^ γ σ)`.
* `Papers.arxiv_2306_17079.AutQuotMonoid`: quotient monoid `\mathfrak{M}^{[+]}(\mathbb{F})` of
  `AutPosMonoid F` modulo pointwise evaluation equality on `F`.
* `Papers.arxiv_2306_17079.autQuotWeight`: minimal weight `w(X)` on `AutQuotMonoid F`, satisfying
  `autQuotWeight X < Fintype.card F` on finite fields (`autQuotWeight_lt_card`).
* `Papers.arxiv_2306_17079.exists_autQuotWeight_lt_id_coeff`: witness over $\mathbb{F}_4$ with
  $k = 2 < 4$ and $w([2 \cdot \mathrm{id}_{\mathbb{F}_4}]) = 1 \neq 2$.
* `Papers.arxiv_2306_17079.SemiMonomial`, `Papers.arxiv_2306_17079.SemiPolynomial`:
  semi-monomials and semi-polynomials in `m` variables over `F`.
* `Papers.arxiv_2306_17079.SemiPolynomial.exists_eval_ne_zero`: the Identity Principle.
* `Papers.arxiv_2306_17079.eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type`: vanishing of the
  coefficient attached to any exponent type occurring uniquely in an identically zero sum.

## Source correspondence

* Section 2.2, lines 242–245 (`\mathfrak{M}(\mathbb{F})`, `\mathfrak{M}^+(\mathbb{F})`, `w(\gamma)`,
  `t^\gamma`): `AutModule`, `AutPosMonoid`, `autPosToModule`, `range_autPosToModule`,
  `autPosWeight`, `autEval`.
* Section 2.2, line 248 (`\sim`, `\mathfrak{M}^{[+]}(\mathbb{F})`, `w(X)`, finite-field bound
  `w(X) < |\mathbb{F}|`): `autPosSetoid`, `autPosAddCon`, `AutQuotMonoid`, `mkAutQuot`,
  `autQuotEval`, `autQuotWeight`, `autQuotWeight_lt_card`.
* Section 2.2, lines 250–255 (semi-monomials, semi-polynomials, degree, null degree `-\infty`):
  `SemiMonomial`, `SemiMonomial.degree`, `SemiMonomial.eval`, `SemiPolynomial`,
  `SemiPolynomial.degree`, `SemiPolynomial.eval`.
* Section 2.2, Theorem 2.1 (`\label{Princ}`, Identity Principle, lines 258–270):
  `SemiPolynomial.exists_eval_ne_zero`, `SemiPolynomial.eval_eq_zero_iff`,
  `SemiPolynomial.ext_eval`.

## Formalization Notes

* Section 2.2, inline example on line 248 (`arXiv:2306.17079v1`): the parenthetical illustration
  states that if $X \in \mathfrak{M}^{[+]}(\mathbb{F})$ contains $k \cdot \mathrm{id}_{\mathbb{F}}$
  with $0 \le k < |\mathbb{F}|$, then $k = w(X)$. Over $\mathbb{F}_4$ (`GaloisField 2 2`,
  cardinality $4$) with $k = 2$, the Frobenius automorphism $\varphi(t) = t^2$ satisfies
  $t^{2 \cdot \mathrm{id}} = t^{1 \cdot \varphi}$ for all $t \in \mathbb{F}_4$, so
  $[2 \cdot \mathrm{id}_{\mathbb{F}_4}] = [1 \cdot \varphi]$ has weight $1 < 2$
  (`exists_autQuotWeight_lt_id_coeff`). The equality $w([k \cdot \sigma]) = k$ holds unconditionally
  over every field for $k \le 1$ (`autQuotWeight_single_of_le_one`), and the bound
  $w(X) < |\mathbb{F}|$ on line 248 holds unconditionally (`autQuotWeight_lt_card`).
-/

public section

namespace Papers.arxiv_2306_17079

/-! ### Free automorphism module, positive submonoid, weight, and evaluation -/

section AutPosMonoid

variable (F : Type*) [Field F]

/-- The free `ℤ`-module on the field automorphisms `F ≃+* F`, formalizing
$\mathfrak{M}(\mathbb{F})$. -/
abbrev AutModule : Type _ := (F ≃+* F) →₀ ℤ

/-- The additive commutative monoid of finitely supported `ℕ`-linear combinations of field
automorphisms `F ≃+* F`, formalizing $\mathfrak{M}^+(\mathbb{F})$. -/
abbrev AutPosMonoid : Type _ := (F ≃+* F) →₀ ℕ

variable {F}

/-- The canonical additive monoid embedding from `AutPosMonoid F` into `AutModule F`. -/
noncomputable def autPosToModule : AutPosMonoid F →+ AutModule F :=
  Finsupp.mapRange.addMonoidHom Int.ofNatHom

lemma autPosToModule_def (γ : AutPosMonoid F) :
    autPosToModule γ = γ.mapRange Int.ofNat rfl := by
  rfl

@[simp, grind =]
lemma autPosToModule_apply (γ : AutPosMonoid F) (σ : F ≃+* F) :
    autPosToModule γ σ = (γ σ : ℤ) := by
  simp [autPosToModule]

/-- The canonical embedding `autPosToModule` is injective. -/
theorem autPosToModule_injective : Function.Injective (autPosToModule (F := F)) := by
  intro γ₁ γ₂ h
  ext σ
  have hσ := DFunLike.congr_fun h σ
  simp only [autPosToModule_apply, Nat.cast_inj] at hσ
  exact hσ

/-- The image of `AutPosMonoid F` inside `AutModule F` consists precisely of the formal combinations
with nonnegative integer coefficients. -/
theorem range_autPosToModule :
    Set.range (autPosToModule (F := F)) = {η : AutModule F | ∀ σ : F ≃+* F, 0 ≤ η σ} := by
  ext η
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, rfl⟩ σ
    exact Int.natCast_nonneg (γ σ)
  · intro hη
    refine ⟨η.mapRange Int.toNat (by simp), ?_⟩
    ext σ
    simp [Int.toNat_of_nonneg (hη σ)]

/-- The weight $w(\gamma) = \sum_{\sigma} k_\sigma$ of a nonnegative formal combination of field
automorphisms. -/
def autPosWeight (γ : AutPosMonoid F) : ℕ :=
  γ.sum fun _ k ↦ k

lemma autPosWeight_def (γ : AutPosMonoid F) :
    autPosWeight γ = γ.sum fun _ k ↦ k := by
  rfl

@[simp, grind =]
lemma autPosWeight_zero : autPosWeight (0 : AutPosMonoid F) = 0 := by
  simp [autPosWeight]

@[simp, grind =]
lemma autPosWeight_add (γ₁ γ₂ : AutPosMonoid F) :
    autPosWeight (γ₁ + γ₂) = autPosWeight γ₁ + autPosWeight γ₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =]
lemma autPosWeight_single (σ : F ≃+* F) (k : ℕ) :
    autPosWeight (Finsupp.single σ k) = k := by
  simp [autPosWeight]

@[simp, grind =]
lemma autPosWeight_eq_zero_iff {γ : AutPosMonoid F} :
    autPosWeight γ = 0 ↔ γ = 0 := by
  classical
  unfold autPosWeight Finsupp.sum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext σ
    by_cases hσ : σ ∈ γ.support
    · exact h σ hσ
    · exact Finsupp.notMem_support_iff.mp hσ
  · rintro rfl σ hσ
    simp at hσ

/-- Evaluation $t^\gamma = \prod_\sigma \sigma(t^{k_\sigma})$ of an element $\gamma \in
\mathfrak{M}^+(\mathbb{F})$ at a scalar $t \in \mathbb{F}$. -/
def autEval (γ : AutPosMonoid F) (t : F) : F :=
  γ.prod fun σ k ↦ σ (t ^ k)

lemma autEval_def (γ : AutPosMonoid F) (t : F) :
    autEval γ t = γ.prod fun σ k ↦ σ (t ^ k) := by
  rfl

@[simp, grind =]
lemma autEval_zero (t : F) : autEval (0 : AutPosMonoid F) t = 1 := by
  simp [autEval]

@[simp, grind =]
lemma autEval_add (γ₁ γ₂ : AutPosMonoid F) (t : F) :
    autEval (γ₁ + γ₂) t = autEval γ₁ t * autEval γ₂ t :=
  Finsupp.prod_add_index' (fun σ ↦ by simp) (fun σ k₁ k₂ ↦ by rw [pow_add, map_mul])

@[simp, grind =]
lemma autEval_single (σ : F ≃+* F) (k : ℕ) (t : F) :
    autEval (Finsupp.single σ k) t = σ (t ^ k) := by
  simp [autEval]

@[simp, grind =]
lemma autEval_one (γ : AutPosMonoid F) : autEval γ (1 : F) = 1 := by
  unfold autEval Finsupp.prod
  exact Finset.prod_eq_one fun σ _ ↦ by simp

@[simp, grind =]
lemma autEval_mul (γ : AutPosMonoid F) (c d : F) :
    autEval γ (c * d) = autEval γ c * autEval γ d := by
  unfold autEval Finsupp.prod
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  dsimp only
  rw [mul_pow, map_mul]

@[simp, grind =]
lemma autEval_zero_arg [DecidableEq (AutPosMonoid F)] (γ : AutPosMonoid F) :
    autEval γ (0 : F) = if γ = 0 then 1 else 0 := by
  split_ifs with hγ
  · subst hγ
    exact autEval_zero 0
  · obtain ⟨σ, hσ⟩ : ∃ σ, γ σ ≠ 0 := by
      by_contra! h
      apply hγ
      ext τ
      exact h τ
    unfold autEval Finsupp.prod
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hσ) ?_
    dsimp only
    rw [zero_pow hσ, map_zero]

lemma autEval_zero_eq_one_iff {γ : AutPosMonoid F} :
    autEval γ (0 : F) = 1 ↔ γ = 0 := by
  classical
  rw [autEval_zero_arg]
  split_ifs with h <;> simp [h]

lemma autEval_zero_eq_zero_iff {γ : AutPosMonoid F} :
    autEval γ (0 : F) = 0 ↔ γ ≠ 0 := by
  classical
  rw [autEval_zero_arg]
  split_ifs with h <;> simp [h]

lemma autEval_ne_zero {γ : AutPosMonoid F} {t : F} (ht : t ≠ 0) :
    autEval γ t ≠ 0 := by
  unfold autEval Finsupp.prod
  refine Finset.prod_ne_zero_iff.mpr fun σ _ ↦ ?_
  simp [ht]

end AutPosMonoid

/-! ### Congruence relation, quotient monoid $\mathfrak{M}^{[+]}(\mathbb{F})$, and weight -/

section AutQuotMonoid

variable (F : Type*) [Field F]

/-- The equivalence relation $\gamma_1 \sim \gamma_2 \iff \forall t \in \mathbb{F},
t^{\gamma_1} = t^{\gamma_2}$ on `AutPosMonoid F`. -/
def autPosSetoid : Setoid (AutPosMonoid F) where
  r γ₁ γ₂ := ∀ t : F, autEval γ₁ t = autEval γ₂ t
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h t ↦ (h t).symm
      trans := fun h₁ h₂ t ↦ (h₁ t).trans (h₂ t) }

/-- The additive congruence relation on `AutPosMonoid F` induced by pointwise equality of
`autEval` on `F`. -/
noncomputable def autPosAddCon : AddCon (AutPosMonoid F) where
  toSetoid := autPosSetoid F
  add' h₁ h₂ t := by simp [autEval_add, h₁ t, h₂ t]

/-- The quotient commutative monoid $\mathfrak{M}^{[+]}(\mathbb{F}) = \mathfrak{M}^+(\mathbb{F}) /
{\sim}$ of nonnegative automorphism combinations modulo evaluation equivalence on `F`. -/
def AutQuotMonoid : Type _ := (autPosAddCon F).Quotient

/-- Additive commutative monoid structure on `AutQuotMonoid F`. -/
noncomputable instance instAddCommMonoidAutQuotMonoid : AddCommMonoid (AutQuotMonoid F) :=
  inferInstanceAs (AddCommMonoid (autPosAddCon F).Quotient)

variable {F}

@[simp, grind =]
lemma autPosSetoid_rel {γ₁ γ₂ : AutPosMonoid F} :
    (autPosSetoid F).r γ₁ γ₂ ↔ ∀ t : F, autEval γ₁ t = autEval γ₂ t :=
  Iff.rfl

@[simp, grind =]
lemma autPosAddCon_rel {γ₁ γ₂ : AutPosMonoid F} :
    autPosAddCon F γ₁ γ₂ ↔ ∀ t : F, autEval γ₁ t = autEval γ₂ t :=
  Iff.rfl

/-- The quotient additive monoid homomorphism $\gamma \mapsto [\gamma]$ from `AutPosMonoid F` onto
`AutQuotMonoid F`. -/
noncomputable def mkAutQuot : AutPosMonoid F →+ AutQuotMonoid F :=
  (autPosAddCon F).mk'

/-- Every element of `AutQuotMonoid F` has a representative in `AutPosMonoid F`. -/
theorem mkAutQuot_surjective : Function.Surjective (mkAutQuot (F := F)) :=
  AddCon.mk'_surjective

lemma mkAutQuot_eq_iff {γ₁ γ₂ : AutPosMonoid F} :
    mkAutQuot γ₁ = mkAutQuot γ₂ ↔ ∀ t : F, autEval γ₁ t = autEval γ₂ t :=
  (autPosAddCon F).eq

@[simp, grind =]
lemma mkAutQuot_eq_zero_iff {γ : AutPosMonoid F} :
    mkAutQuot γ = 0 ↔ γ = 0 := by
  rw [← map_zero mkAutQuot, mkAutQuot_eq_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [autEval_zero, autEval_zero_eq_one_iff] at h0
    exact h0
  · rintro rfl _
    rfl

/-- Well-defined evaluation $t^X$ of an equivalence class $X \in \mathfrak{M}^{[+]}(\mathbb{F})$ at
a scalar $t \in \mathbb{F}$. -/
noncomputable def autQuotEval (X : AutQuotMonoid F) (t : F) : F :=
  Quotient.liftOn' X (fun γ ↦ autEval γ t) fun _ _ h ↦ h t

@[simp, grind =]
lemma autQuotEval_mk (γ : AutPosMonoid F) (t : F) :
    autQuotEval (mkAutQuot γ) t = autEval γ t := by
  rfl

@[simp, grind =]
lemma autQuotEval_zero (t : F) : autQuotEval (0 : AutQuotMonoid F) t = 1 :=
  autEval_zero t

@[simp, grind =]
lemma autQuotEval_add (X Y : AutQuotMonoid F) (t : F) :
    autQuotEval (X + Y) t = autQuotEval X t * autQuotEval Y t := by
  obtain ⟨γ₁, rfl⟩ := mkAutQuot_surjective X
  obtain ⟨γ₂, rfl⟩ := mkAutQuot_surjective Y
  rw [← map_add, autQuotEval_mk, autQuotEval_mk, autQuotEval_mk, autEval_add]

@[simp, grind =]
lemma autQuotEval_one (X : AutQuotMonoid F) : autQuotEval X (1 : F) = 1 := by
  obtain ⟨γ, rfl⟩ := mkAutQuot_surjective X
  exact autEval_one γ

@[simp, grind =]
lemma autQuotEval_mul (X : AutQuotMonoid F) (c d : F) :
    autQuotEval X (c * d) = autQuotEval X c * autQuotEval X d := by
  obtain ⟨γ, rfl⟩ := mkAutQuot_surjective X
  exact autEval_mul γ c d

/-- Two classes in `AutQuotMonoid F` are equal if and only if their evaluations agree at every
element of `F`. -/
@[ext]
theorem AutQuotMonoid.ext {X Y : AutQuotMonoid F}
    (h : ∀ t : F, autQuotEval X t = autQuotEval Y t) : X = Y := by
  obtain ⟨γ₁, rfl⟩ := mkAutQuot_surjective X
  obtain ⟨γ₂, rfl⟩ := mkAutQuot_surjective Y
  exact mkAutQuot_eq_iff.mpr h

@[simp, grind =]
lemma autQuotEval_zero_arg (X : AutQuotMonoid F) [Decidable (X = 0)] :
    autQuotEval X (0 : F) = if X = 0 then 1 else 0 := by
  classical
  obtain ⟨γ, rfl⟩ := mkAutQuot_surjective X
  rw [autQuotEval_mk, autEval_zero_arg]
  by_cases hγ : γ = 0 <;> simp [hγ]

/-- Characterization of $X = 0$ by evaluating at $0 \in \mathbb{F}$. -/
theorem autQuotEval_zero_eq_one_iff {X : AutQuotMonoid F} :
    autQuotEval X (0 : F) = 1 ↔ X = 0 := by
  classical
  rw [autQuotEval_zero_arg]
  split_ifs with h <;> simp [h]

/-- Nonzero classes in `AutQuotMonoid F` are precisely those vanishing at $0 \in \mathbb{F}$. -/
theorem autQuotEval_zero_eq_zero_iff {X : AutQuotMonoid F} :
    autQuotEval X (0 : F) = 0 ↔ X ≠ 0 := by
  classical
  rw [autQuotEval_zero_arg]
  split_ifs with h <;> simp [h]

/-- Combined characterization of $0 \in \mathfrak{M}^{[+]}(\mathbb{F})$ via evaluation at
$0 \in \mathbb{F}$. -/
theorem autQuotEval_zero_arg_iff {X : AutQuotMonoid F} :
    (X = 0 ↔ autQuotEval X 0 = 1) ∧ (X ≠ 0 ↔ autQuotEval X 0 = 0) :=
  ⟨autQuotEval_zero_eq_one_iff.symm, autQuotEval_zero_eq_zero_iff.symm⟩

lemma autQuotEval_ne_zero {X : AutQuotMonoid F} {t : F} (ht : t ≠ 0) :
    autQuotEval X t ≠ 0 := by
  obtain ⟨γ, rfl⟩ := mkAutQuot_surjective X
  exact autEval_ne_zero ht

/-- The weight $w(X)$ of a class $X \in \mathfrak{M}^{[+]}(\mathbb{F})$, defined as the minimum
weight among all representatives $\gamma \in \mathfrak{M}^+(\mathbb{F})$ of $X$. -/
noncomputable def autQuotWeight (X : AutQuotMonoid F) : ℕ :=
  sInf (autPosWeight '' {γ : AutPosMonoid F | mkAutQuot γ = X})

lemma autQuotWeight_def (X : AutQuotMonoid F) :
    autQuotWeight X = sInf (autPosWeight '' {γ : AutPosMonoid F | mkAutQuot γ = X}) := by
  rfl

private lemma autQuotWeight_image_nonempty (X : AutQuotMonoid F) :
    (autPosWeight '' {γ : AutPosMonoid F | mkAutQuot γ = X}).Nonempty := by
  obtain ⟨γ, rfl⟩ := mkAutQuot_surjective X
  exact ⟨autPosWeight γ, γ, rfl, rfl⟩

/-- The weight of an equivalence class is at most the weight of any representative. -/
theorem autQuotWeight_le_autPosWeight (γ : AutPosMonoid F) :
    autQuotWeight (mkAutQuot γ) ≤ autPosWeight γ :=
  Nat.sInf_le ⟨γ, rfl, rfl⟩

/-- Every equivalence class $X \in \mathfrak{M}^{[+]}(\mathbb{F})$ admits a representative realizing
its minimal weight $w(X)$. -/
theorem exists_rep_autQuotWeight (X : AutQuotMonoid F) :
    ∃ γ : AutPosMonoid F, mkAutQuot γ = X ∧ autPosWeight γ = autQuotWeight X := by
  obtain ⟨γ, hγ, hw⟩ := Nat.sInf_mem (autQuotWeight_image_nonempty X)
  exact ⟨γ, hγ, hw⟩

@[simp, grind =]
lemma autQuotWeight_zero : autQuotWeight (0 : AutQuotMonoid F) = 0 :=
  Nat.eq_zero_of_le_zero <| by simpa using autQuotWeight_le_autPosWeight (0 : AutPosMonoid F)

@[simp, grind =]
lemma autQuotWeight_eq_zero_iff {X : AutQuotMonoid F} :
    autQuotWeight X = 0 ↔ X = 0 := by
  constructor
  · intro h
    obtain ⟨γ, rfl, hw⟩ := exists_rep_autQuotWeight X
    rw [h, autPosWeight_eq_zero_iff] at hw
    simp [hw]
  · rintro rfl
    exact autQuotWeight_zero

/-- Subadditivity of minimal weight on `AutQuotMonoid F`. -/
theorem autQuotWeight_add_le (X Y : AutQuotMonoid F) :
    autQuotWeight (X + Y) ≤ autQuotWeight X + autQuotWeight Y := by
  obtain ⟨γ₁, rfl, hw₁⟩ := exists_rep_autQuotWeight X
  obtain ⟨γ₂, rfl, hw₂⟩ := exists_rep_autQuotWeight Y
  rw [← map_add, ← hw₁, ← hw₂, ← autPosWeight_add]
  exact autQuotWeight_le_autPosWeight (γ₁ + γ₂)

/-- For $k \le 1$, any single-automorphism multiple $k \cdot \sigma$ has minimal weight $k$ in
`AutQuotMonoid F` over an arbitrary field `F`. -/
theorem autQuotWeight_single_of_le_one (σ : F ≃+* F) {k : ℕ} (hk : k ≤ 1) :
    autQuotWeight (mkAutQuot (Finsupp.single σ k)) = k := by
  interval_cases k
  · simp
  · refine le_antisymm ?_ ?_
    · simpa using autQuotWeight_le_autPosWeight (Finsupp.single σ 1)
    · rw [Nat.one_le_iff_ne_zero, ne_eq, autQuotWeight_eq_zero_iff, mkAutQuot_eq_zero_iff]
      intro h
      have := DFunLike.congr_fun h σ
      simp at this

/-- Over a finite field `F`, every class $X \in \mathfrak{M}^{[+]}(\mathbb{F})$ satisfies
$w(X) < |\mathbb{F}|$. -/
theorem autQuotWeight_lt_card [Fintype F] (X : AutQuotMonoid F) :
    autQuotWeight X < Fintype.card F := by
  classical
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  by_cases hX : X = 0
  · subst hX
    rw [autQuotWeight_zero]
    exact Nat.zero_lt_of_lt hcard
  · let φ : Fˣ →* Fˣ :=
      { toFun := fun u ↦ Units.mk0 (autQuotEval X (u : F)) (autQuotEval_ne_zero u.ne_zero)
        map_one' := by ext; simp
        map_mul' := fun u v ↦ by ext; simp [autQuotEval_mul] }
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
    obtain ⟨m, hm⟩ := hg (φ g)
    have hpow_units : ∀ u : Fˣ, autQuotEval X (u : F) = (u : F) ^ m := by
      intro u
      obtain ⟨r, rfl⟩ := hg u
      have hφ : φ (g ^ r) = (g ^ r) ^ m := by
        rw [map_pow, ← hm, ← pow_mul, mul_comm m r, pow_mul]
      exact congr_arg Units.val hφ
    let q1 : ℕ := Fintype.card F - 1
    have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt hcard
    have hcard_units : Fintype.card Fˣ = q1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
    let k : ℕ := if m % q1 = 0 then q1 else m % q1
    have hk_pos : 0 < k := by
      dsimp [k]
      split_ifs with hmod
      · exact hq1_pos
      · exact Nat.pos_of_ne_zero hmod
    have hk_le : k ≤ q1 := by
      dsimp [k]
      split_ifs with hmod
      · exact le_rfl
      · exact le_of_lt (Nat.mod_lt m hq1_pos)
    have hk_lt : k < Fintype.card F :=
      lt_of_le_of_lt hk_le (Nat.sub_lt (zero_lt_one.trans hcard) zero_lt_one)
    have hrep : X = mkAutQuot (Finsupp.single (RingEquiv.refl F) k) := by
      ext t
      rw [autQuotEval_mk, autEval_single, RingEquiv.refl_apply]
      by_cases ht : t = 0
      · subst ht
        rw [autQuotEval_zero_eq_zero_iff.mpr hX, zero_pow hk_pos.ne']
      · let u : Fˣ := Units.mk0 t ht
        have hu : (u : F) = t := rfl
        rw [← hu, hpow_units u]
        have hu_q1 : u ^ q1 = 1 := by
          rw [← hcard_units]
          exact pow_card_eq_one
        have hm_div : u ^ m = u ^ (m % q1) := by
          conv_lhs => rw [← Nat.div_add_mod m q1]
          rw [pow_add, pow_mul, hu_q1, one_pow, one_mul]
        have huk : u ^ m = u ^ k := by
          dsimp [k]
          split_ifs with hmod
          · rw [hm_div, hmod, pow_zero, hu_q1]
          · exact hm_div
        exact congr_arg Units.val huk
    rw [hrep]
    refine lt_of_le_of_lt (autQuotWeight_le_autPosWeight _) ?_
    simpa using hk_lt

/-- Witness for the inline weight remark in Section 2.2: over $\mathbb{F}_4$, the element
$2 \cdot \mathrm{id}_{\mathbb{F}_4}$ has $0 \le 2 < 4 = |\mathbb{F}_4|$, yet its equivalence class
in $\mathfrak{M}^{[+]}(\mathbb{F}_4)$ equals $[1 \cdot \varphi]$ for the Frobenius automorphism
$\varphi(t) = t^2$ and therefore has weight $1 \neq 2$. -/
theorem exists_autQuotWeight_lt_id_coeff :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (k : ℕ),
      Fintype.card F = 4 ∧ k < Fintype.card F ∧
        autQuotWeight (mkAutQuot (Finsupp.single (RingEquiv.refl F) k)) = 1 ∧ k = 2 := by
  let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n := 2) (by decide)]
    norm_num
  let frob : GaloisField 2 2 ≃+* GaloisField 2 2 := frobeniusEquiv (GaloisField 2 2) 2
  have hrel :
      mkAutQuot (Finsupp.single (RingEquiv.refl (GaloisField 2 2)) 2) =
        mkAutQuot (Finsupp.single frob 1) := by
    ext t
    simp [frob, frobenius_def]
  refine ⟨GaloisField 2 2, inferInstance, instFin, 2, hcard, by omega, ?_, rfl⟩
  rw [hrel]
  exact autQuotWeight_single_of_le_one frob le_rfl

end AutQuotMonoid

/-! ### Multi-variable semi-monomials, semi-polynomials, and the Identity Principle -/

section SemiPolynomials

variable (F : Type*) [Field F] (m : ℕ)

/-- A semi-monomial over `F` in `m` variables, either the null semi-monomial or a non-null formal
product $a \cdot t_1^{X_1} \cdots t_m^{X_m}$ with $a \in F \setminus \{0\}$ and exponent type
$X \in \mathrm{Fin}\, m \to \mathfrak{M}^{[+]}(\mathbb{F})$. -/
inductive SemiMonomial : Type _
  | zero : SemiMonomial
  | mkNonNull (coeff : F) (hcoeff : coeff ≠ 0) (expType : Fin m → AutQuotMonoid F) : SemiMonomial

namespace SemiMonomial

variable {F m}

/-- Zero instance on `SemiMonomial F m` representing the null semi-monomial. -/
instance instZero : Zero (SemiMonomial F m) := ⟨zero⟩

/-- Definitional unfolding of `SemiMonomial.zero` as `0`. -/
lemma zero_def : (zero : SemiMonomial F m) = 0 := rfl

/-- The degree of a semi-monomial in `WithBot ℕ`, equal to `⊥` (`-∞`) on the null semi-monomial and
$\sum_{i=1}^m w(X_i)$ on a non-null semi-monomial of type $X$. -/
noncomputable def degree : SemiMonomial F m → WithBot ℕ
  | zero => ⊥
  | mkNonNull _ _ X => ↑(∑ i : Fin m, autQuotWeight (X i))

@[simp, grind =]
lemma degree_zero : (0 : SemiMonomial F m).degree = ⊥ := by
  rfl

@[simp, grind =]
lemma degree_mkNonNull (a : F) (ha : a ≠ 0) (X : Fin m → AutQuotMonoid F) :
    (mkNonNull a ha X).degree = ↑(∑ i : Fin m, autQuotWeight (X i)) := by
  rfl

/-- The optional exponent type of a semi-monomial: `none` for the null semi-monomial and `some X`
for a non-null semi-monomial of type `X`. -/
def expTypeOpt : SemiMonomial F m → Option (Fin m → AutQuotMonoid F)
  | zero => none
  | mkNonNull _ _ X => some X

@[simp, grind =]
lemma expTypeOpt_zero : (0 : SemiMonomial F m).expTypeOpt = none := by
  rfl

@[simp, grind =]
lemma expTypeOpt_mkNonNull (a : F) (ha : a ≠ 0) (X : Fin m → AutQuotMonoid F) :
    (mkNonNull a ha X).expTypeOpt = some X := by
  rfl

/-- Evaluation of a semi-monomial at an `m`-tuple $c \in \mathbb{F}^m$. -/
noncomputable def eval : SemiMonomial F m → (Fin m → F) → F
  | zero, _ => 0
  | mkNonNull a _ X, c => a * ∏ i : Fin m, autQuotEval (X i) (c i)

@[simp, grind =]
lemma eval_zero (c : Fin m → F) : (0 : SemiMonomial F m).eval c = 0 := by
  rfl

@[simp, grind =]
lemma eval_mkNonNull (a : F) (ha : a ≠ 0) (X : Fin m → AutQuotMonoid F) (c : Fin m → F) :
    (mkNonNull a ha X).eval c = a * ∏ i : Fin m, autQuotEval (X i) (c i) := by
  rfl

end SemiMonomial

/-- A semi-polynomial over `F` in `m` variables, represented as a finitely supported formal sum of
semi-monomials indexed by their pairwise distinct exponent types
`Fin m → AutQuotMonoid F`. -/
abbrev SemiPolynomial : Type _ := (Fin m → AutQuotMonoid F) →₀ F

namespace SemiPolynomial

variable {F m}

/-- The semi-polynomial consisting of a single semi-monomial $a \cdot t_1^{X_1} \cdots t_m^{X_m}$
(or `0` when `a = 0`). -/
noncomputable def monomial (X : Fin m → AutQuotMonoid F) (a : F) : SemiPolynomial F m :=
  Finsupp.single X a

lemma monomial_def (X : Fin m → AutQuotMonoid F) (a : F) :
    monomial X a = Finsupp.single X a := by
  rfl

@[simp, grind =]
lemma monomial_zero (X : Fin m → AutQuotMonoid F) :
    monomial X (0 : F) = 0 :=
  Finsupp.single_zero X

@[simp, grind =]
lemma monomial_add (X : Fin m → AutQuotMonoid F) (a b : F) :
    monomial X (a + b) = monomial X a + monomial X b :=
  Finsupp.single_add X a b

@[simp, grind =]
lemma monomial_apply_same (X : Fin m → AutQuotMonoid F) (a : F) :
    monomial X a X = a :=
  Finsupp.single_eq_same

lemma monomial_apply [DecidableEq (Fin m → AutQuotMonoid F)]
    (X Y : Fin m → AutQuotMonoid F) (a : F) :
    monomial X a Y = if X = Y then a else 0 :=
  Finsupp.single_apply

/-- Embedding of `SemiMonomial F m` into `SemiPolynomial F m`. -/
noncomputable def ofSemiMonomial : SemiMonomial F m → SemiPolynomial F m
  | .zero => 0
  | .mkNonNull a _ X => monomial X a

@[simp, grind =]
lemma ofSemiMonomial_zero : ofSemiMonomial (0 : SemiMonomial F m) = 0 := by
  rfl

@[simp, grind =]
lemma ofSemiMonomial_mkNonNull (a : F) (ha : a ≠ 0) (X : Fin m → AutQuotMonoid F) :
    ofSemiMonomial (SemiMonomial.mkNonNull a ha X) = monomial X a := by
  rfl

/-- The degree of a semi-polynomial in `WithBot ℕ`, equal to `⊥` (`-∞`) on the null
semi-polynomial and the maximum of $\sum_{i=1}^m w(X_i)$ over its support when non-null. -/
noncomputable def degree (P : SemiPolynomial F m) : WithBot ℕ :=
  P.support.sup fun X ↦ (↑(∑ i : Fin m, autQuotWeight (X i)) : WithBot ℕ)

lemma degree_def (P : SemiPolynomial F m) :
    P.degree = P.support.sup fun X ↦ (↑(∑ i : Fin m, autQuotWeight (X i)) : WithBot ℕ) := by
  rfl

@[simp, grind =]
lemma degree_zero : degree (0 : SemiPolynomial F m) = ⊥ := by
  simp [degree]

@[simp, grind =]
lemma degree_eq_bot_iff {P : SemiPolynomial F m} :
    P.degree = ⊥ ↔ P = 0 := by
  unfold degree
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h
    ext X
    by_contra hPX
    have hbot := h X (Finsupp.mem_support_iff.mpr hPX)
    exact WithBot.coe_ne_bot hbot
  · rintro rfl X hX
    simp at hX

@[simp, grind =]
lemma degree_monomial_of_ne_zero (X : Fin m → AutQuotMonoid F) {a : F} (ha : a ≠ 0) :
    (monomial X a).degree = ↑(∑ i : Fin m, autQuotWeight (X i)) := by
  classical
  change (Finsupp.single X a).support.sup (fun Y ↦ (↑(∑ i, autQuotWeight (Y i)) : WithBot ℕ)) = _
  rw [Finsupp.support_single X ha, Finset.sup_singleton]
  rfl

@[simp, grind =]
lemma degree_ofSemiMonomial (M : SemiMonomial F m) :
    (ofSemiMonomial M).degree = M.degree := by
  cases M with
  | zero => rw [SemiMonomial.zero_def]; simp
  | mkNonNull a ha X => simp [ha]

/-- Evaluation of a semi-polynomial $P \in \mathrm{SemiPolynomial}\, F\, m$ at an `m`-tuple
$c \in \mathbb{F}^m$. -/
noncomputable def eval (P : SemiPolynomial F m) (c : Fin m → F) : F :=
  P.sum fun X a ↦ a * ∏ i : Fin m, autQuotEval (X i) (c i)

lemma eval_def (P : SemiPolynomial F m) (c : Fin m → F) :
    P.eval c = P.sum fun X a ↦ a * ∏ i : Fin m, autQuotEval (X i) (c i) := by
  rfl

@[simp, grind =]
lemma eval_zero (c : Fin m → F) : eval (0 : SemiPolynomial F m) c = 0 := by
  simp [eval]

@[simp, grind =]
lemma eval_add (P Q : SemiPolynomial F m) (c : Fin m → F) :
    eval (P + Q) c = eval P c + eval Q c :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =]
lemma eval_neg (P : SemiPolynomial F m) (c : Fin m → F) :
    eval (-P) c = -eval P c := by
  have h := (eval_add P (-P) c).symm
  rw [add_neg_cancel, eval_zero] at h
  exact eq_neg_of_add_eq_zero_right h

@[simp, grind =]
lemma eval_sub (P Q : SemiPolynomial F m) (c : Fin m → F) :
    eval (P - Q) c = eval P c - eval Q c := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

@[simp, grind =]
lemma eval_smul (r : F) (P : SemiPolynomial F m) (c : Fin m → F) :
    eval (r • P) c = r * eval P c := by
  unfold eval
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp [mul_assoc]

@[simp, grind =]
lemma eval_monomial (X : Fin m → AutQuotMonoid F) (a : F) (c : Fin m → F) :
    eval (monomial X a) c = a * ∏ i : Fin m, autQuotEval (X i) (c i) := by
  simp [eval, monomial]

@[simp, grind =]
lemma eval_ofSemiMonomial (M : SemiMonomial F m) (c : Fin m → F) :
    eval (ofSemiMonomial M) c = M.eval c := by
  cases M with
  | zero => rw [SemiMonomial.zero_def]; simp
  | mkNonNull a ha X => simp

@[simp, grind =]
lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SemiPolynomial F m) (c : Fin m → F) :
    eval (∑ i ∈ s, f i) c = ∑ i ∈ s, eval (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, eval_add, ih, Finset.sum_insert hi]

/-! #### Single-variable Artin-type independence and multi-variable induction -/

/-- One-variable Artin-type independence for characters `t ↦ autQuotEval X t` of `AutQuotMonoid F`:
if a finite linear combination over a `Finset` of distinct classes vanishes identically on `F`,
every coefficient in the combination is `0`. -/
private lemma oneVar_sum_eq_zero (s : Finset (AutQuotMonoid F)) (a : AutQuotMonoid F → F)
    (h : ∀ c : F, ∑ X ∈ s, a X * autQuotEval X c = 0) :
    ∀ X ∈ s, a X = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
      intro X hX
      simp at hX
  | insert X₀ s hX₀ ih =>
      intro X hX
      by_cases ha₀ : a X₀ = 0
      · have hs : ∀ c : F, ∑ Y ∈ s, a Y * autQuotEval Y c = 0 := by
          intro c
          have hc := h c
          rw [Finset.sum_insert hX₀, ha₀, zero_mul, zero_add] at hc
          exact hc
        rcases Finset.mem_insert.mp hX with rfl | hXs
        · exact ha₀
        · exact ih a hs X hXs
      · exfalso
        have hrel : ∀ c : F,
            autQuotEval X₀ c = ∑ Y ∈ s, (-(a X₀)⁻¹ * a Y) * autQuotEval Y c := by
          intro c
          have hc := h c
          rw [Finset.sum_insert hX₀] at hc
          have h1 : a X₀ * autQuotEval X₀ c = -∑ Y ∈ s, a Y * autQuotEval Y c :=
            eq_neg_of_add_eq_zero_left hc
          calc
            autQuotEval X₀ c = (a X₀)⁻¹ * (a X₀ * autQuotEval X₀ c) := by
              rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
            _ = (a X₀)⁻¹ * (-∑ Y ∈ s, a Y * autQuotEval Y c) := by rw [h1]
            _ = ∑ Y ∈ s, (-(a X₀)⁻¹ * a Y) * autQuotEval Y c := by
              rw [mul_neg, ← neg_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun Y _ ↦ ?_
              ring
        have hdiff : ∀ d c : F,
            ∑ Y ∈ s, (-(a X₀)⁻¹ * a Y * (autQuotEval Y d - autQuotEval X₀ d)) *
              autQuotEval Y c = 0 := by
          intro d c
          have hcd : autQuotEval X₀ (c * d) = autQuotEval X₀ c * autQuotEval X₀ d :=
            autQuotEval_mul X₀ c d
          rw [hrel (c * d), hrel c, Finset.sum_mul] at hcd
          have hsub := sub_eq_zero.mpr hcd
          rw [← Finset.sum_sub_distrib] at hsub
          refine Eq.trans (Finset.sum_congr rfl fun Y _ ↦ ?_) hsub
          rw [autQuotEval_mul]
          ring
        have hcoeff : ∀ d : F, ∀ Y ∈ s,
            -(a X₀)⁻¹ * a Y * (autQuotEval Y d - autQuotEval X₀ d) = 0 :=
          fun d ↦ ih _ (hdiff d)
        by_cases hs_ne : ∃ Y ∈ s, a Y ≠ 0
        · obtain ⟨Y, hYs, haY⟩ := hs_ne
          have hYX₀ : Y = X₀ := by
            ext d
            have hd := hcoeff d Y hYs
            have hnz : -(a X₀)⁻¹ * a Y ≠ 0 :=
              mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha₀)) haY
            exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hnz)
          exact hX₀ (hYX₀ ▸ hYs)
        · push Not at hs_ne
          have h1 := hrel 1
          rw [autQuotEval_one, Finset.sum_eq_zero fun Y hY ↦ by simp [hs_ne Y hY]] at h1
          exact one_ne_zero h1

/-- If a semi-polynomial vanishes at every `m`-tuple in `F^m`, then it is the null semi-polynomial.
-/
theorem eq_zero_of_forall_eval_eq_zero {P : SemiPolynomial F m}
    (hP : ∀ c : Fin m → F, P.eval c = 0) : P = 0 := by
  classical
  induction m with
  | zero =>
      refine Finsupp.ext fun X ↦ ?_
      have hc := hP Fin.elim0
      unfold eval Finsupp.sum at hc
      by_cases hX : X ∈ P.support
      · have hsup : P.support = {X} := by
          ext Y
          rw [Finset.mem_singleton, Subsingleton.elim Y X]
          simp [hX]
        rw [hsup, Finset.sum_singleton] at hc
        simpa using hc
      · exact Finsupp.notMem_support_iff.mp hX
  | succ m ih =>
      let S₁ : Finset (Fin m → AutQuotMonoid F) := P.support.image Fin.init
      let S₂ : Finset (AutQuotMonoid F) := P.support.image fun X ↦ X (Fin.last m)
      let slice (Z : AutQuotMonoid F) : SemiPolynomial F m :=
        Finsupp.onFinset S₁ (fun Y ↦ P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) Y Z)) fun Y hY ↦ by
          refine Finset.mem_image.mpr
            ⟨Fin.snoc (α := fun _ ↦ AutQuotMonoid F) Y Z, Finsupp.mem_support_iff.mpr hY, ?_⟩
          simp
      have hdecomp : ∀ (c' : Fin m → F) (t : F),
          P.eval (Fin.snoc (α := fun _ ↦ F) c' t) =
            ∑ Z ∈ S₂, (slice Z).eval c' * autQuotEval Z t := by
        intro c' t
        have hLHS : P.eval (Fin.snoc (α := fun _ ↦ F) c' t) =
            ∑ Z ∈ S₂, ∑ Y ∈ S₁,
              P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) Y Z) *
                ((∏ i : Fin m, autQuotEval (Y i) (c' i)) * autQuotEval Z t) := by
          rw [← Finset.sum_product_right']
          unfold eval Finsupp.sum
          have hinj : ∀ X₁ ∈ P.support, ∀ X₂ ∈ P.support,
              (Fin.init X₁, X₁ (Fin.last m)) = (Fin.init X₂, X₂ (Fin.last m)) → X₁ = X₂ := by
            intro X₁ _ X₂ _ hEq
            rw [← Fin.snoc_init_self X₁, ← Fin.snoc_init_self X₂]
            exact congr_arg₂ (Fin.snoc (α := fun _ ↦ AutQuotMonoid F))
              (congr_arg Prod.fst hEq) (congr_arg Prod.snd hEq)
          have hmaps : ∀ X ∈ P.support, (Fin.init X, X (Fin.last m)) ∈ S₁ ×ˢ S₂ := fun X hX ↦
            Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem _ hX, Finset.mem_image_of_mem _ hX⟩
          have hterm : (∑ X ∈ P.support,
              P X * ∏ i : Fin (m + 1), autQuotEval (X i) (Fin.snoc (α := fun _ ↦ F) c' t i)) =
              ∑ X ∈ P.support,
                P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) (Fin.init X) (X (Fin.last m))) *
                  ((∏ i : Fin m, autQuotEval (Fin.init X i) (c' i)) *
                    autQuotEval (X (Fin.last m)) t) := by
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [Fin.snoc_init_self X, Fin.prod_univ_castSucc]
            congr 1
            congr 1
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [Fin.snoc_castSucc (α := fun _ ↦ F)]
              rfl
            · rw [Fin.snoc_last (α := fun _ ↦ F)]
          dsimp only
          rw [hterm]
          let g : (Fin m → AutQuotMonoid F) × AutQuotMonoid F → F := fun p ↦
            P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) p.1 p.2) *
              ((∏ i : Fin m, autQuotEval (p.1 i) (c' i)) * autQuotEval p.2 t)
          change (∑ X ∈ P.support, g (Fin.init X, X (Fin.last m))) = ∑ p ∈ S₁ ×ˢ S₂, g p
          rw [← Finset.sum_image (f := g) hinj]
          refine Finset.sum_subset (Finset.image_subset_iff.mpr hmaps) fun p _ hp_not ↦ ?_
          have hPZ : P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) p.1 p.2) = 0 := by
            by_contra hne
            apply hp_not
            refine Finset.mem_image.mpr
              ⟨Fin.snoc (α := fun _ ↦ AutQuotMonoid F) p.1 p.2,
                Finsupp.mem_support_iff.mpr hne, ?_⟩
            ext <;> simp
          dsimp only [g]
          rw [hPZ, zero_mul]
        rw [hLHS]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        have hslice : (slice Z).eval c' =
            ∑ Y ∈ S₁, P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) Y Z) *
              ∏ i : Fin m, autQuotEval (Y i) (c' i) := by
          unfold eval Finsupp.sum
          dsimp only
          have hsub : (∑ Y ∈ (slice Z).support,
              slice Z Y * ∏ i : Fin m, autQuotEval (Y i) (c' i)) =
              ∑ Y ∈ S₁, slice Z Y * ∏ i : Fin m, autQuotEval (Y i) (c' i) := by
            refine Finset.sum_subset Finsupp.support_onFinset_subset fun Y _ hYn ↦ ?_
            rw [Finsupp.notMem_support_iff.mp hYn, zero_mul]
          rw [hsub]
          rfl
        rw [hslice, Finset.sum_mul]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        ring
      have hslice_zero : ∀ Z ∈ S₂, slice Z = 0 := by
        intro Z hZ
        refine ih fun c' ↦ ?_
        refine oneVar_sum_eq_zero S₂ (fun W ↦ (slice W).eval c') ?_ Z hZ
        intro t
        rw [← hdecomp c' t]
        exact hP (Fin.snoc (α := fun _ ↦ F) c' t)
      refine Finsupp.ext fun X ↦ ?_
      by_cases hX : X ∈ P.support
      · have hZ : X (Fin.last m) ∈ S₂ := Finset.mem_image_of_mem _ hX
        have hs0 := DFunLike.congr_fun (hslice_zero (X (Fin.last m)) hZ) (Fin.init X)
        change P (Fin.snoc (α := fun _ ↦ AutQuotMonoid F) (Fin.init X) (X (Fin.last m))) = 0 at hs0
        rwa [Fin.snoc_init_self X] at hs0
      · exact Finsupp.notMem_support_iff.mp hX

/-- The Identity Principle for semi-polynomials: every non-null semi-polynomial over a field `F` in
`m` variables takes a nonzero value at some `m`-tuple in `F^m`. -/
theorem exists_eval_ne_zero {P : SemiPolynomial F m} (hP : P ≠ 0) :
    ∃ c : Fin m → F, P.eval c ≠ 0 := by
  by_contra! hall
  exact hP (eq_zero_of_forall_eval_eq_zero hall)

/-- Evaluation of a semi-polynomial vanishes identically on `F^m` if and only if the
semi-polynomial is `0`. -/
@[simp]
theorem eval_eq_zero_iff {P : SemiPolynomial F m} :
    (∀ c : Fin m → F, P.eval c = 0) ↔ P = 0 :=
  ⟨eq_zero_of_forall_eval_eq_zero, fun h _ ↦ by simp [h]⟩

/-- Two semi-polynomials over `F` in `m` variables are equal if and only if their evaluations agree
at every `m`-tuple in `F^m`. -/
theorem ext_eval {P Q : SemiPolynomial F m} :
    P = Q ↔ ∀ c : Fin m → F, P.eval c = Q.eval c := by
  rw [← sub_eq_zero, ← eval_eq_zero_iff]
  simp [sub_eq_zero]

end SemiPolynomial

end SemiPolynomials

/-! ### Coefficient-extraction and exponent-separation lemmas for downstream sections -/

section DownstreamHelpers

variable {F : Type*} [Field F] {m : ℕ}

/-- If an exponent tuple `X i₀` occurs uniquely among `i : ι` (`∀ j ≠ i₀, X j ≠ X i₀`), and the
linear combination $\sum_{i \in s} a_i \prod_k c_k^{X_{i,k}}$ vanishes for all $c \in F^m$, then
$a_{i_0} = 0$. -/
theorem eq_zero_of_finset_sum_autQuotEval_eq_zero_at_unique_type {ι : Type*}
    (s : Finset ι) (X : ι → Fin m → AutQuotMonoid F) (a : ι → F) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (huniq : ∀ j ∈ s, j ≠ i₀ → X j ≠ X i₀)
    (heval : ∀ c : Fin m → F,
      ∑ i ∈ s, a i * (∏ k : Fin m, autQuotEval (X i k) (c k)) = 0) :
    a i₀ = 0 := by
  classical
  let P : SemiPolynomial F m := ∑ i ∈ s, SemiPolynomial.monomial (X i) (a i)
  have hP0 : P = 0 := by
    refine SemiPolynomial.eval_eq_zero_iff.mp fun c ↦ ?_
    simpa [P] using heval c
  have hval := DFunLike.congr_fun hP0 (X i₀)
  rw [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_apply'] at hval
  rw [Finset.sum_eq_single i₀] at hval
  · simpa using hval
  · intro j hj hjne
    rw [SemiPolynomial.monomial_apply, ite_eq_right (huniq j hj hjne)]
  · intro hnot
    exact absurd hi₀ hnot

/-- Fintype version of unique-type coefficient vanishing: if a finite sum
$\sum_i a_i \prod_k c_k^{X_{i,k}}$ vanishes identically on $F^m$ and `X i₀` is distinct from `X j`
for all `j ≠ i₀`, then `a i₀ = 0` (even if other indices share exponent types). -/
theorem eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type {ι : Type*} [Fintype ι]
    (X : ι → Fin m → AutQuotMonoid F) (a : ι → F) {i₀ : ι}
    (huniq : ∀ j : ι, j ≠ i₀ → X j ≠ X i₀)
    (heval : ∀ c : Fin m → F,
      ∑ i : ι, a i * (∏ k : Fin m, autQuotEval (X i k) (c k)) = 0) :
    a i₀ = 0 :=
  eq_zero_of_finset_sum_autQuotEval_eq_zero_at_unique_type Finset.univ X a (Finset.mem_univ i₀)
    (fun j _ hj ↦ huniq j hj) heval

/-- Linear independence of distinct multi-variable semi-monomial functions: for an injective family
`X : ι → Fin m → AutQuotMonoid F` on a `Fintype ι`, the sum
$\sum_i a_i \prod_k c_k^{X_{i,k}}$ vanishes identically on $F^m$ if and only if every coefficient
`a i` is `0`. -/
theorem fin_sum_autQuotEval_eq_zero_iff {ι : Type*} [Fintype ι]
    {X : ι → Fin m → AutQuotMonoid F} (hX : Function.Injective X) {a : ι → F} :
    (∀ c : Fin m → F, ∑ i : ι, a i * (∏ k : Fin m, autQuotEval (X i k) (c k)) = 0) ↔
      ∀ i : ι, a i = 0 := by
  constructor
  · intro heval i
    exact eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type X a
      (fun j hj ↦ fun hEq ↦ hj (hX hEq)) heval
  · intro ha c
    simp [ha]

/-- For $k \ge 1$ and $\sigma \in \mathrm{Aut}(F)$, the class $[k \cdot \sigma]$ in
`AutQuotMonoid F` is nonzero. -/
theorem single_autQuot_ne_zero (σ : F ≃+* F) {k : ℕ} (hk : 1 ≤ k) :
    mkAutQuot (Finsupp.single σ k) ≠ 0 := by
  rw [ne_eq, mkAutQuot_eq_zero_iff]
  intro h
  have := DFunLike.congr_fun h σ
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
  omega

/-- Single weight-`1` automorphism classes determine the automorphism uniquely:
$[1 \cdot \rho] = [1 \cdot \sigma] \iff \rho = \sigma$. -/
@[simp, grind =]
theorem single_one_autQuot_eq_iff {ρ σ : F ≃+* F} :
    mkAutQuot (Finsupp.single ρ 1) = mkAutQuot (Finsupp.single σ 1) ↔ ρ = σ := by
  rw [AutQuotMonoid.ext_iff]
  constructor
  · intro h
    ext t
    simpa using h t
  · rintro rfl _
    rfl

/-- Injectivity of $\sigma \mapsto [1 \cdot \sigma]$ from `F ≃+* F` into `AutQuotMonoid F`. -/
theorem single_one_autQuot_injective :
    Function.Injective (fun σ : F ≃+* F ↦ mkAutQuot (Finsupp.single σ 1)) :=
  fun _ _ h ↦ single_one_autQuot_eq_iff.mp h

/-- Cancellation of a weight-`1` automorphism class on sums of weight-`1` automorphism classes:
$[1 \cdot \alpha] + [1 \cdot \beta] = [1 \cdot \alpha] + [1 \cdot \gamma] \iff \beta = \gamma$. -/
@[simp, grind =]
theorem mkAutQuot_single_add_eq_iff {α β γ : F ≃+* F} :
    mkAutQuot (Finsupp.single α 1) + mkAutQuot (Finsupp.single β 1) =
      mkAutQuot (Finsupp.single α 1) + mkAutQuot (Finsupp.single γ 1) ↔ β = γ := by
  rw [← map_add, ← map_add, AutQuotMonoid.ext_iff]
  constructor
  · intro h
    ext t
    by_cases ht : t = 0
    · subst ht
      simp
    · have hc := h t
      simp only [autQuotEval_mk, autEval_add, autEval_single, pow_one] at hc
      have hα : α t ≠ 0 := by simpa using ht
      exact mul_left_cancel₀ hα hc
  · rintro rfl _
    rfl

/-- Equivalent unexpanded-sum form of `mkAutQuot_single_add_eq_iff`. -/
theorem add_single_one_eq_add_single_one_iff {α β γ : F ≃+* F} :
    mkAutQuot (Finsupp.single α 1 + Finsupp.single β 1) =
      mkAutQuot (Finsupp.single α 1 + Finsupp.single γ 1) ↔ β = γ := by
  rw [map_add, map_add, mkAutQuot_single_add_eq_iff]

/-- Characterization of $[2 \cdot \mathrm{id}_F] = [1 \cdot \sigma]$: it holds if and only if
$\sigma(t) = t^2$ for every $t \in F$ (i.e. `F` has characteristic `2` and $\sigma$ is the
Frobenius automorphism). -/
theorem two_id_eq_single_iff {σ : F ≃+* F} :
    mkAutQuot (Finsupp.single (RingEquiv.refl F) 2) = mkAutQuot (Finsupp.single σ 1) ↔
      ∀ t : F, σ t = t ^ 2 := by
  rw [AutQuotMonoid.ext_iff]
  constructor
  · intro h t
    simpa using (h t).symm
  · intro h t
    simpa using (h t).symm

/-- When `F ≃+* F` is nontrivial, $[2 \cdot \sigma] \neq [1 \cdot \sigma]$ for every
$\sigma \in \mathrm{Aut}(F)$. -/
theorem two_single_ne_single_one_of_nontrivial_aut (σ : F ≃+* F) [Nontrivial (F ≃+* F)] :
    mkAutQuot (Finsupp.single σ 2) ≠ mkAutQuot (Finsupp.single σ 1) := by
  intro h
  obtain ⟨ρ, τ, hρτ⟩ := exists_pair_ne (F ≃+* F)
  apply hρτ
  ext x
  have hx : x ^ 2 = x := by
    have hx' := AutQuotMonoid.ext_iff.mp h x
    simp only [autQuotEval_mk, autEval_single, pow_one, map_pow] at hx'
    exact σ.injective (by simpa [map_pow] using hx')
  have hx01 : x = 0 ∨ x = 1 := by
    have hmul : x * (x - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hmul with rfl | hx1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hx1)
  rcases hx01 with rfl | rfl <;> simp

/-- If $\sigma \neq \mathrm{id}_F$, then $[2 \cdot \tau] \neq [1 \cdot \tau]$ for every
$\tau \in \mathrm{Aut}(F)$. -/
theorem two_single_ne_single_one_of_ne_refl {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    (τ : F ≃+* F) :
    mkAutQuot (Finsupp.single τ 2) ≠ mkAutQuot (Finsupp.single τ 1) := by
  have : Nontrivial (F ≃+* F) := ⟨⟨σ, RingEquiv.refl F, hσ⟩⟩
  exact two_single_ne_single_one_of_nontrivial_aut τ

/-- A weight-`1` automorphism class $[1 \cdot \tau]$ can never equal the sum
$[1 \cdot \alpha + 1 \cdot \beta]$ of two distinct automorphisms $\alpha \neq \beta$. -/
theorem single_one_ne_add_single_one (τ : F ≃+* F) {α β : F ≃+* F} (hαβ : α ≠ β) :
    mkAutQuot (Finsupp.single τ 1) ≠ mkAutQuot (Finsupp.single α 1 + Finsupp.single β 1) := by
  intro h
  have hfun : ∀ t : F, τ t = α t * β t := by
    intro t
    have ht := AutQuotMonoid.ext_iff.mp h t
    simpa [autEval_add] using ht
  have htwo : (2 : F) = 0 := by
    have h2 := hfun (1 + 1)
    simp only [map_add, map_one] at h2
    linear_combination -h2
  apply hαβ
  ext x
  have h1x := hfun (1 + x)
  simp only [map_add, map_one] at h1x
  have hadd : α x + β x = 0 := by linear_combination hfun x - h1x
  have hsub : α x - β x = 0 := by linear_combination hadd - β x * htwo
  exact sub_eq_zero.mp hsub

end DownstreamHelpers

end Papers.arxiv_2306_17079
