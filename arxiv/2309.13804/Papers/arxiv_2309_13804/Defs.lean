module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "Symmetric Functions over
   Finite Fields", arXiv:2309.13804 (v1), https://arxiv.org/abs/2309.13804, DOI:
   https://doi.org/10.4204/EPTCS.389.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Symmetric Functions over Finite Fields: Definitions and Algebras

This module formalizes Section 2 ("Definitions and notations") of Mihai Prunescu,
*Symmetric Functions over Finite Fields* (`arXiv:2309.13804v1`).

## Main declarations

- `Papers.arxiv_2309_13804.Mon`, `Papers.arxiv_2309_13804.card_mon`: exponent tuples in
  $\mathrm{Mon}(q, n)$ with $0 \le \alpha_i < q$ and $\#\mathrm{Mon}(q, n) = q^n$ (Definition 2.1).
- `Papers.arxiv_2309_13804.RestrictedMvPolynomial`, `Papers.arxiv_2309_13804.monBasis`,
  `Papers.arxiv_2309_13804.pow_card_eq_self`,
  `Papers.arxiv_2309_13804.fieldEquationIdeal`, `Papers.arxiv_2309_13804.ReducedMvPolynomial`,
  `Papers.arxiv_2309_13804.quotientHom`, `Papers.arxiv_2309_13804.restrictedEquivQuotient`:
  both canonical presentations of $\mathbb{F}_q\{E_1, \dots, E_n\}$ and their canonical linear
  isomorphism (Definition 2.2).
- `Papers.arxiv_2309_13804.permActFun`, `Papers.arxiv_2309_13804.IsSymmetricFun`,
  `Papers.arxiv_2309_13804.FunSpace`, `Papers.arxiv_2309_13804.SymmetricFunSubalgebra`:
  $\mathcal{F}(q, n)$ and $\mathcal{S}(q, n)$ (Definitions 2.3–2.4).
- `Papers.arxiv_2309_13804.permActPoly`, `Papers.arxiv_2309_13804.esymmPoly`,
  `Papers.arxiv_2309_13804.esymmTuple`: symmetric and elementary symmetric polynomials
  (Definitions 2.5–2.6).
- `Papers.arxiv_2309_13804.phiRestricted`, `Papers.arxiv_2309_13804.phiQuotient`,
  `Papers.arxiv_2309_13804.algebraicRelationSubmodule`,
  `Papers.arxiv_2309_13804.algebraicRelationIdeal`, `Papers.arxiv_2309_13804.psiQuotient`,
  `Papers.arxiv_2309_13804.gammaQuotient`, `Papers.arxiv_2309_13804.gamma_comp_psi_eq_phi`:
  $\Phi$, $\mathcal{I}(q, n) = \ker \Phi$, $\Psi$, $\Gamma$, and $\Phi = \Gamma \circ \Psi$
  (Definitions 2.7–2.8).
- `Papers.arxiv_2309_13804.evalAlgHom_permActPoly`,
  `Papers.arxiv_2309_13804.permActPoly_mem_fieldEquationIdeal`,
  `Papers.arxiv_2309_13804.permActQuotient`: $S_n$-equivariance of polynomial evaluation and
  the induced $S_n$-action on $\mathbb{F}_q\{X_1, \dots, X_n\}$ (Section 1).
-/

@[expose] public section

namespace Papers.arxiv_2309_13804

open Finset MvPolynomial

noncomputable section

variable {Fq : Type*} {n : ℕ}

/-! ### Section 2, Definition 2.1: Bounded-degree monomials $\mathrm{Mon}(q, n)$ -/

/-- The type $\mathrm{Mon}(q, n)$ of exponent multi-indices $\alpha = (\alpha_1, \dots, \alpha_n)$
with $0 \le \alpha_i < q$, indexing the monomials $E_1^{\alpha_1} \dots E_n^{\alpha_n}$ of
individual degree strictly less than $q = \#\mathbb{F}_q$. -/
def Mon (Fq : Type*) [Fintype Fq] (n : ℕ) : Type :=
  {s : Fin n →₀ ℕ // ∀ i : Fin n, s i < Fintype.card Fq}

instance instDecidableEqMon [Fintype Fq] : DecidableEq (Mon Fq n) :=
  Subtype.instDecidableEq

/-- Equivalence between $\mathrm{Mon}(q, n)$ and $\mathrm{Fin}\, n \to \mathrm{Fin}\, q$. -/
def monEquivFun (Fq : Type*) [Fintype Fq] (n : ℕ) :
    Mon Fq n ≃ (Fin n → Fin (Fintype.card Fq)) where
  toFun m i := ⟨m.1 i, m.2 i⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1), fun i ↦ (f i).2⟩
  left_inv _ := Subtype.ext <| Finsupp.ext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ Fin.ext rfl

@[simp]
lemma monEquivFun_apply [Fintype Fq] (m : Mon Fq n) (i : Fin n) :
    (monEquivFun Fq n m i : ℕ) = m.1 i := rfl

@[simp]
lemma monEquivFun_symm_apply [Fintype Fq] (f : Fin n → Fin (Fintype.card Fq)) (i : Fin n) :
    ((monEquivFun Fq n).symm f).1 i = (f i).1 := rfl

instance instFintypeMon [Fintype Fq] : Fintype (Mon Fq n) :=
  Fintype.ofEquiv (Fin n → Fin (Fintype.card Fq)) (monEquivFun Fq n).symm

/-- There are $q^n$ monomials in $\mathrm{Mon}(q, n)$ (Definition 2.1). -/
@[simp]
theorem card_mon (Fq : Type*) [Fintype Fq] (n : ℕ) :
    Fintype.card (Mon Fq n) = (Fintype.card Fq) ^ n := by
  rw [Fintype.card_congr (monEquivFun Fq n), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The zero exponent tuple in $\mathrm{Mon}(q, n)$, corresponding to the constant monomial $1$. -/
def monZero (Fq : Type*) [Fintype Fq] [Nonempty Fq] (n : ℕ) : Mon Fq n :=
  ⟨0, fun _ ↦ Fintype.card_pos⟩

@[simp]
lemma monZero_coe [Fintype Fq] [Nonempty Fq] : (monZero Fq n).1 = 0 := rfl

/-- The monic monomial $E_1^{\alpha_1} \dots E_n^{\alpha_n} \in \mathbb{F}_q[E_1, \dots, E_n]$
associated to $m = (\alpha_1, \dots, \alpha_n) \in \mathrm{Mon}(q, n)$. -/
def monPoly [CommSemiring Fq] [Fintype Fq] (m : Mon Fq n) : MvPolynomial (Fin n) Fq :=
  monomial m.1 1

lemma monPoly_def [CommSemiring Fq] [Fintype Fq] (m : Mon Fq n) :
    monPoly m = monomial m.1 (1 : Fq) := rfl

/-- Each monic monomial in $\mathrm{Mon}(q, n)$ is the product $\prod_{i=1}^n E_i^{\alpha_i}$. -/
theorem monPoly_eq_prod_X_pow [CommSemiring Fq] [Fintype Fq] (m : Mon Fq n) :
    monPoly m = ∏ i : Fin n, (X i : MvPolynomial (Fin n) Fq) ^ (m.1 i) := by
  rw [monPoly, ← prod_X_pow_eq_monomial]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

@[simp]
theorem eval_monPoly [CommSemiring Fq] [Fintype Fq] (m : Mon Fq n) (x : Fin n → Fq) :
    eval x (monPoly m) = ∏ i : Fin n, (x i) ^ (m.1 i) := by
  rw [monPoly_eq_prod_X_pow, map_prod]; simp

@[simp]
theorem monPoly_monZero [CommSemiring Fq] [Fintype Fq] [Nonempty Fq] :
    monPoly (monZero Fq n) = 1 := by simp [monPoly, monZero]

/-- Every monomial in $\mathrm{Mon}(q, n)$ lies in the bounded-degree subspace
`MvPolynomial.restrictDegree (Fin n) Fq (Fintype.card Fq - 1)`. -/
theorem monPoly_mem_restrictDegree [CommRing Fq] [Fintype Fq] (m : Mon Fq n) :
    monPoly m ∈ restrictDegree (Fin n) Fq (Fintype.card Fq - 1) := by
  rw [mem_restrictDegree]; intro s hs i
  have hsupp : s = m.1 := Finset.mem_singleton.mp (support_monomial_subset hs)
  subst hsupp; exact Nat.le_sub_one_of_lt (m.2 i)

/-- The $\mathbb{F}_q$-vector space of multivariate polynomials in $n$ variables over $\mathbb{F}_q$
whose degree in each variable is strictly less than $q = \#\mathbb{F}_q$ (Definition 2.2). -/
abbrev RestrictedMvPolynomial (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) : Type _ :=
  restrictDegree (Fin n) Fq (Fintype.card Fq - 1)

/-- The monomial $m \in \mathrm{Mon}(q, n)$ viewed as an element of the bounded-degree vector space
`RestrictedMvPolynomial Fq n`. -/
def monRestricted [CommRing Fq] [Fintype Fq] (m : Mon Fq n) : RestrictedMvPolynomial Fq n :=
  ⟨monPoly m, monPoly_mem_restrictDegree m⟩

@[simp]
lemma monRestricted_coe [CommRing Fq] [Fintype Fq] (m : Mon Fq n) :
    (monRestricted m : MvPolynomial (Fin n) Fq) = monPoly m := rfl

/-! ### Section 2, Definition 2.2: The space and quotient ring $\mathbb{F}_q\{E_1, \dots, E_n\}$ -/

/-- Equivalence between $\mathrm{Mon}(q, n)$ and the support subtype of
`MvPolynomial.restrictDegree (Fin n) Fq (Fintype.card Fq - 1)`. -/
def monEquivRestrictSupport (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    Mon Fq n ≃ {s : Fin n →₀ ℕ | ∀ i : Fin n, s i ≤ Fintype.card Fq - 1} where
  toFun m := ⟨m.1, fun i ↦ Nat.le_sub_one_of_lt (m.2 i)⟩
  invFun s := ⟨s.1, fun i ↦ Nat.lt_of_le_pred Fintype.card_pos (s.2 i)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The canonical $\mathbb{F}_q$-vector space basis of `RestrictedMvPolynomial Fq n` indexed by
$\mathrm{Mon}(q, n)$ (Definition 2.2). -/
def monBasis (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    Module.Basis (Mon Fq n) Fq (RestrictedMvPolynomial Fq n) :=
  Module.Basis.ofRepr
    ((AddMonoidAlgebra.supportedEquivFinsupp
      {s : Fin n →₀ ℕ | ∀ i : Fin n, s i ≤ Fintype.card Fq - 1}).trans
        (Finsupp.domLCongr (monEquivRestrictSupport Fq n).symm))

@[simp]
theorem monBasis_repr_apply [CommRing Fq] [Fintype Fq]
    (p : RestrictedMvPolynomial Fq n) (m : Mon Fq n) :
    (monBasis Fq n).repr p m = p.1.coeff m.1 := rfl

@[simp]
theorem monBasis_apply [CommRing Fq] [Fintype Fq] (m : Mon Fq n) :
    monBasis Fq n m = monRestricted m := by
  apply (monBasis Fq n).repr.injective; ext k
  rw [Module.Basis.repr_self, monBasis_repr_apply, monRestricted_coe, monPoly,
    coeff_monomial, Finsupp.single_apply]
  exact if_congr Subtype.ext_iff rfl rfl

scoped instance instModuleFiniteRestrictedMvPolynomial [Field Fq] [Fintype Fq] :
    Module.Finite Fq (RestrictedMvPolynomial Fq n) :=
  Module.Finite.of_basis (monBasis Fq n)

/-- The vector space `RestrictedMvPolynomial Fq n` freely generated by $\mathrm{Mon}(q, n)$ has
dimension $q^n$ over $\mathbb{F}_q$ (Definition 2.2). -/
theorem finrank_R_eq_pow (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Module.finrank Fq (RestrictedMvPolynomial Fq n) = (Fintype.card Fq) ^ n := by
  rw [Module.finrank_eq_card_basis (monBasis Fq n), card_mon]

/-- Every element of a finite field $\mathbb{F}_q$ satisfies $x^q = x$ (Definition 2.2). -/
theorem pow_card_eq_self [Field Fq] [Fintype Fq] (x : Fq) :
    x ^ Fintype.card Fq = x := FiniteField.pow_card x

/-- The ideal $(E_1^q - E_1, \dots, E_n^q - E_n) \subset \mathbb{F}_q[E_1, \dots, E_n]$
generated by the field equations $E_i^q - E_i$ (Definition 2.2). -/
def fieldEquationIdeal (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) Fq) :=
  Ideal.span (Set.range fun i : Fin n ↦
    (X i : MvPolynomial (Fin n) Fq) ^ Fintype.card Fq - X i)

theorem X_pow_card_sub_X_mem_fieldEquationIdeal [CommRing Fq] [Fintype Fq] (i : Fin n) :
    (X i : MvPolynomial (Fin n) Fq) ^ Fintype.card Fq - X i ∈ fieldEquationIdeal Fq n :=
  Ideal.subset_span ⟨i, rfl⟩

/-- The finite commutative ring and $\mathbb{F}_q$-algebra
$\mathbb{F}_q\{E_1, \dots, E_n\} =
\mathbb{F}_q[E_1, \dots, E_n] / (E_1^q - E_1, \dots, E_n^q - E_n)$ (Definition 2.2). -/
abbrev ReducedMvPolynomial (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) : Type _ :=
  MvPolynomial (Fin n) Fq ⧸ fieldEquationIdeal Fq n

/-- The canonical epimorphism
$s : \mathbb{F}_q[E_1, \dots, E_n] \to \mathbb{F}_q\{E_1, \dots, E_n\}$
with kernel $(E_1^q - E_1, \dots, E_n^q - E_n)$ (Definition 2.2). -/
def quotientHom (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    MvPolynomial (Fin n) Fq →ₐ[Fq] ReducedMvPolynomial Fq n :=
  Ideal.Quotient.mkₐ Fq (fieldEquationIdeal Fq n)

theorem quotientHom_surjective (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    Function.Surjective (quotientHom Fq n) := Ideal.Quotient.mk_surjective

theorem ker_quotientHom (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    RingHom.ker (quotientHom Fq n).toRingHom = fieldEquationIdeal Fq n := Ideal.mk_ker

@[simp]
theorem quotientHom_X_pow_card [CommRing Fq] [Fintype Fq] (i : Fin n) :
    quotientHom Fq n ((X i : MvPolynomial (Fin n) Fq) ^ Fintype.card Fq) =
      quotientHom Fq n (X i) := by
  rw [← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (X_pow_card_sub_X_mem_fieldEquationIdeal i)

/-- The $\mathbb{F}_q$-linear map restricting $s : \mathbb{F}_q[E_1, \dots, E_n] \to
\mathbb{F}_q\{E_1, \dots, E_n\}$ to the bounded-degree subspace `RestrictedMvPolynomial Fq n`. -/
def restrictedToQuotientLinearMap (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    RestrictedMvPolynomial Fq n →ₗ[Fq] ReducedMvPolynomial Fq n :=
  (quotientHom Fq n).toLinearMap.comp (restrictDegree (Fin n) Fq (Fintype.card Fq - 1)).subtype

@[simp]
lemma restrictedToQuotientLinearMap_apply [CommRing Fq] [Fintype Fq]
    (p : RestrictedMvPolynomial Fq n) :
    restrictedToQuotientLinearMap Fq n p = quotientHom Fq n p.1 := rfl

private lemma monomial_mem_restrictDegree [CommRing Fq] [Fintype Fq]
    (s : Fin n →₀ ℕ) (hs : ∀ j : Fin n, s j ≤ Fintype.card Fq - 1) (c : Fq) :
    monomial s c ∈ restrictDegree (Fin n) Fq (Fintype.card Fq - 1) := by
  rw [mem_restrictDegree]; intro t ht j
  have hts : t = s := Finset.mem_singleton.mp (support_monomial_subset ht)
  subst hts; exact hs j

private lemma monomial_mul_X_exists_restricted [Field Fq] [Fintype Fq]
    (s : Fin n →₀ ℕ) (hs : ∀ j : Fin n, s j ≤ Fintype.card Fq - 1) (c : Fq) (i : Fin n) :
    ∃ r : RestrictedMvPolynomial Fq n,
      quotientHom Fq n r.1 = quotientHom Fq n (monomial s c * X i) := by
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  rw [X, monomial_mul_monomial, mul_one]
  by_cases hlt : s i + 1 ≤ Fintype.card Fq - 1
  · refine ⟨⟨monomial (s + Finsupp.single i 1) c, monomial_mem_restrictDegree _ ?_ c⟩, rfl⟩
    intro j; rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; exact hlt
    · rw [add_zero]; exact hs j
  · have hsi : s i + 1 = Fintype.card Fq := by have hle := hs i; omega
    let s' : Fin n →₀ ℕ := s.update i 1
    have hs'_bound : ∀ j : Fin n, s' j ≤ Fintype.card Fq - 1 := by
      intro j; simp only [s', Finsupp.coe_update, Function.update_apply]
      split_ifs with hji
      · omega
      · exact hs j
    refine ⟨⟨monomial s' c, monomial_mem_restrictDegree s' hs'_bound c⟩, ?_⟩
    change quotientHom Fq n (monomial s' c) =
      quotientHom Fq n (monomial (s + Finsupp.single i 1) c)
    have hdecomp1 : s + Finsupp.single i 1 = s.erase i + Finsupp.single i (Fintype.card Fq) := by
      ext j
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.erase_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp [hsi]
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
    have hdecomp2 : s' = s.erase i + Finsupp.single i 1 := by
      ext j
      simp only [s', Finsupp.coe_update, Function.update_apply, Finsupp.add_apply,
        Finsupp.erase_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
    have hmul1 : (monomial (s + Finsupp.single i 1) c : MvPolynomial (Fin n) Fq) =
        monomial (s.erase i) c * (X i : MvPolynomial (Fin n) Fq) ^ Fintype.card Fq := by
      rw [hdecomp1, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have hmul2 : (monomial s' c : MvPolynomial (Fin n) Fq) =
        monomial (s.erase i) c * (X i : MvPolynomial (Fin n) Fq) := by
      rw [hdecomp2, X, monomial_mul_monomial, mul_one]
    rw [hmul1, hmul2, map_mul, map_mul, quotientHom_X_pow_card]

theorem restrictedToQuotientLinearMap_surjective (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Function.Surjective (restrictedToQuotientLinearMap Fq n) := by
  intro q
  obtain ⟨p, rfl⟩ := quotientHom_surjective Fq n q
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨⟨C a, ?_⟩, rfl⟩; rw [← monomial_zero']
    exact monomial_mem_restrictDegree 0 (fun _ ↦ Nat.zero_le _) a
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁⟩; rcases ih₂ with ⟨r₂, hr₂⟩
    exact ⟨r₁ + r₂, by rw [map_add, map_add, hr₁, hr₂]⟩
  | mul_X p i ih =>
    rcases ih with ⟨r, hr⟩
    change quotientHom Fq n r.1 = quotientHom Fq n p at hr
    have hmul : quotientHom Fq n (p * X i) = quotientHom Fq n (r.1 * X i) := by
      rw [map_mul, map_mul, hr]
    rw [hmul, r.1.as_sum, Finset.sum_mul, map_sum]
    have hterm : ∀ s ∈ r.1.support, ∃ t : RestrictedMvPolynomial Fq n,
        quotientHom Fq n t.1 =
          quotientHom Fq n (monomial s (r.1.coeff s) * X i) := fun s hs ↦
      monomial_mul_X_exists_restricted s ((mem_restrictDegree _ _ _).1 r.2 s hs)
        (r.1.coeff s) i
    choose f hf using hterm
    refine ⟨∑ s ∈ r.1.support.attach, f s.1 s.2, ?_⟩
    rw [map_sum, ← Finset.sum_attach r.1.support]
    exact Finset.sum_congr rfl fun s _ ↦ hf s.1 s.2

/-! ### Section 2, Definitions 2.3 & 2.4: $\mathcal{F}(q, n)$ and $\mathcal{S}(q, n)$ -/

/-- The finite ring and $\mathbb{F}_q$-algebra $\mathcal{F}(q, n)$ of all functions
$f : \mathbb{F}_q^n \to \mathbb{F}_q$ equipped with pointwise operations (Definition 2.4). -/
abbrev FunSpace (Fq : Type*) (n : ℕ) : Type _ :=
  (Fin n → Fq) → Fq

/-- The evaluation $\mathbb{F}_q$-algebra homomorphism $\mathbb{F}_q[X_1, \dots, X_n] \to
\mathcal{F}(q, n)$ sending $Q$ to its polynomial function $\vec a \mapsto Q(\vec a)$. -/
def evalAlgHom (Fq : Type*) [CommSemiring Fq] (n : ℕ) :
    MvPolynomial (Fin n) Fq →ₐ[Fq] FunSpace Fq n :=
  AlgHom.pi fun x : Fin n → Fq ↦ aeval x

@[simp]
theorem evalAlgHom_apply [CommSemiring Fq] (p : MvPolynomial (Fin n) Fq) (x : Fin n → Fq) :
    evalAlgHom Fq n p x = eval x p := rfl

/-- Evaluation of bounded-degree polynomials `RestrictedMvPolynomial Fq n` as an
$\mathbb{F}_q$-linear map into `FunSpace Fq n`. -/
def restrictedEvalLinearMap (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    RestrictedMvPolynomial Fq n →ₗ[Fq] FunSpace Fq n :=
  (MvPolynomial.evalₗ Fq (Fin n)).comp (restrictDegree (Fin n) Fq (Fintype.card Fq - 1)).subtype

@[simp]
theorem restrictedEvalLinearMap_apply [CommRing Fq] [Fintype Fq]
    (p : RestrictedMvPolynomial Fq n) (x : Fin n → Fq) :
    restrictedEvalLinearMap Fq n p x = eval x p.1 := rfl

theorem range_restrictedEvalLinearMap (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    LinearMap.range (restrictedEvalLinearMap Fq n) = ⊤ := by
  rw [restrictedEvalLinearMap, LinearMap.range_comp, Submodule.range_subtype]
  exact MvPolynomial.map_restrict_dom_evalₗ Fq (Fin n)

theorem ker_restrictedEvalLinearMap (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    LinearMap.ker (restrictedEvalLinearMap Fq n) = ⊥ := by
  refine (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank ?_).mpr
    (range_restrictedEvalLinearMap Fq n)
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, finrank_R_eq_pow]

theorem fieldEquationIdeal_le_ker_evalAlgHom (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    fieldEquationIdeal Fq n ≤ RingHom.ker (evalAlgHom Fq n).toRingHom := by
  dsimp [fieldEquationIdeal]; rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]; ext x; simp [pow_card_eq_self]

/-- The homomorphism $\Gamma : \mathbb{F}_q\{X_1, \dots, X_n\} \to \mathcal{F}(q, n)$ associating
to every class in $\mathbb{F}_q\{X_1, \dots, X_n\}$ its polynomial function (Section 2, lines
184–189). -/
def gammaQuotient (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    ReducedMvPolynomial Fq n →ₐ[Fq] FunSpace Fq n :=
  Ideal.Quotient.liftₐ (fieldEquationIdeal Fq n) (evalAlgHom Fq n)
    (fieldEquationIdeal_le_ker_evalAlgHom Fq n)

@[simp]
theorem gammaQuotient_quotientHom [Field Fq] [Fintype Fq] (p : MvPolynomial (Fin n) Fq) :
    gammaQuotient Fq n (quotientHom Fq n p) = evalAlgHom Fq n p := rfl

@[simp]
theorem gammaQuotient_comp_restrictedToQuotient (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (gammaQuotient Fq n).toLinearMap.comp (restrictedToQuotientLinearMap Fq n) =
      restrictedEvalLinearMap Fq n := by ext p x; rfl

theorem restrictedToQuotientLinearMap_injective (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Function.Injective (restrictedToQuotientLinearMap Fq n) := by
  intro p q hpq
  have heval : restrictedEvalLinearMap Fq n p = restrictedEvalLinearMap Fq n q := by
    rw [← gammaQuotient_comp_restrictedToQuotient, LinearMap.comp_apply, LinearMap.comp_apply, hpq]
  exact LinearMap.ker_eq_bot.mp (ker_restrictedEvalLinearMap Fq n) heval

/-- The canonical $\mathbb{F}_q$-linear isomorphism between the bounded-degree subspace
`RestrictedMvPolynomial Fq n` (freely generated by $\mathrm{Mon}(q, n)$) and the quotient algebra
$\mathbb{F}_q\{E_1, \dots, E_n\} =
\mathbb{F}_q[E_1, \dots, E_n] / (E_1^q - E_1, \dots, E_n^q - E_n)$ (Definition 2.2). -/
def restrictedEquivQuotient (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    RestrictedMvPolynomial Fq n ≃ₗ[Fq] ReducedMvPolynomial Fq n :=
  LinearEquiv.ofBijective (restrictedToQuotientLinearMap Fq n)
    ⟨restrictedToQuotientLinearMap_injective Fq n, restrictedToQuotientLinearMap_surjective Fq n⟩

@[simp]
theorem restrictedEquivQuotient_apply [Field Fq] [Fintype Fq] (p : RestrictedMvPolynomial Fq n) :
    restrictedEquivQuotient Fq n p = quotientHom Fq n p.1 := rfl

/-- The quotient ring $\mathbb{F}_q\{E_1, \dots, E_n\}$ has dimension $q^n$ over $\mathbb{F}_q$
(Definition 2.2). -/
theorem finrank_reducedMvPolynomial (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Module.finrank Fq (ReducedMvPolynomial Fq n) = (Fintype.card Fq) ^ n := by
  rw [← (restrictedEquivQuotient Fq n).finrank_eq, finrank_R_eq_pow]

/-- The basis of $\mathbb{F}_q\{E_1, \dots, E_n\}$ indexed by $\mathrm{Mon}(q, n)$
(Definition 2.2). -/
def reducedMonBasis (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Module.Basis (Mon Fq n) Fq (ReducedMvPolynomial Fq n) :=
  (monBasis Fq n).map (restrictedEquivQuotient Fq n)

@[simp]
theorem reducedMonBasis_apply [Field Fq] [Fintype Fq] (m : Mon Fq n) :
    reducedMonBasis Fq n m = quotientHom Fq n (monPoly m) := by simp [reducedMonBasis]

/-- The kernel of polynomial evaluation $\mathbb{F}_q[X_1, \dots, X_n] \to \mathcal{F}(q, n)$ is
precisely the field-equation ideal $(X_1^q - X_1, \dots, X_n^q - X_n)$. -/
theorem ker_evalAlgHom_eq_fieldEquationIdeal (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    RingHom.ker (evalAlgHom Fq n).toRingHom = fieldEquationIdeal Fq n := by
  apply le_antisymm _ (fieldEquationIdeal_le_ker_evalAlgHom Fq n)
  intro p hp; rw [RingHom.mem_ker] at hp
  obtain ⟨r, hr⟩ := restrictedToQuotientLinearMap_surjective Fq n (quotientHom Fq n p)
  have heval_r : restrictedEvalLinearMap Fq n r = 0 := by
    rw [← gammaQuotient_comp_restrictedToQuotient, LinearMap.comp_apply, hr]; exact hp
  have hr0 : r = 0 := LinearMap.ker_eq_bot.mp (ker_restrictedEvalLinearMap Fq n) heval_r
  have hq0 : quotientHom Fq n p = 0 := by rw [← hr, hr0, map_zero]
  rwa [← ker_quotientHom, RingHom.mem_ker]

/-- For any polynomial $g \in \mathbb{F}_q[X_1, \dots, X_n]$, $g^q - g$ lies in the ideal
$(X_1^q - X_1, \dots, X_n^q - X_n)$. -/
theorem pow_card_sub_self_mem_fieldEquationIdeal [Field Fq] [Fintype Fq]
    (g : MvPolynomial (Fin n) Fq) :
    g ^ Fintype.card Fq - g ∈ fieldEquationIdeal Fq n := by
  rw [← ker_evalAlgHom_eq_fieldEquationIdeal, RingHom.mem_ker]; ext x; simp [pow_card_eq_self]

/-- For $f : \mathbb{F}_q^n \to \mathbb{F}_q$ and $\sigma \in S_n$, the permuted function
$f^\sigma(\vec X) = f(\sigma(\vec X))$ where
$\sigma(\vec X) = (X_{\sigma(1)}, \dots, X_{\sigma(n)})$ (Definition 2.3). -/
def permActFun (σ : Equiv.Perm (Fin n)) (f : FunSpace Fq n) : FunSpace Fq n :=
  fun x ↦ f (x ∘ σ)

@[simp]
lemma permActFun_apply (σ : Equiv.Perm (Fin n)) (f : FunSpace Fq n) (x : Fin n → Fq) :
    permActFun σ f x = f (x ∘ σ) := rfl

/-- A function $f : \mathbb{F}_q^n \to \mathbb{F}_q$ is symmetric if $f^\sigma = f$ for all
$\sigma \in S_n$ (Definition 2.3). -/
def IsSymmetricFun (f : FunSpace Fq n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permActFun σ f = f

@[simp]
theorem isSymmetricFun_iff (f : FunSpace Fq n) :
    IsSymmetricFun f ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Fq), f (x ∘ σ) = f x :=
  ⟨fun h σ x ↦ congr_fun (h σ) x, fun h σ ↦ funext (h σ)⟩

/-- The subalgebra $\mathcal{S}(q, n) \subset \mathcal{F}(q, n)$ of symmetric functions
$f : \mathbb{F}_q^n \to \mathbb{F}_q$ equipped with pointwise ring and $\mathbb{F}_q$-vector space
operations (Definition 2.4). -/
def SymmetricFunSubalgebra (Fq : Type*) [CommSemiring Fq] (n : ℕ) :
    Subalgebra Fq (FunSpace Fq n) where
  carrier := {f | IsSymmetricFun f}
  mul_mem' {f g} hf hg σ := by
    ext x; change f (x ∘ σ) * g (x ∘ σ) = f x * g x
    have hf' : f (x ∘ σ) = f x := congr_fun (hf σ) x
    have hg' : g (x ∘ σ) = g x := congr_fun (hg σ) x
    rw [hf', hg']
  one_mem' _ := rfl
  add_mem' {f g} hf hg σ := by
    ext x; change f (x ∘ σ) + g (x ∘ σ) = f x + g x
    have hf' : f (x ∘ σ) = f x := congr_fun (hf σ) x
    have hg' : g (x ∘ σ) = g x := congr_fun (hg σ) x
    rw [hf', hg']
  zero_mem' _ := rfl
  algebraMap_mem' _ _ := rfl

@[simp]
theorem mem_symmetricFunSubalgebra [CommSemiring Fq] (f : FunSpace Fq n) :
    f ∈ SymmetricFunSubalgebra Fq n ↔ IsSymmetricFun f := Iff.rfl

/-- Finite-type structure on $\mathcal{S}(q, n)$ when $\mathbb{F}_q$ has decidable equality. -/
scoped instance instFintypeSymmetricFunSubalgebra [CommSemiring Fq] [Fintype Fq] [DecidableEq Fq] :
    Fintype (SymmetricFunSubalgebra Fq n) :=
  Subtype.fintype fun f ↦ ∀ σ : Equiv.Perm (Fin n), permActFun σ f = f

/-! ### Section 2, Definitions 2.5 & 2.6: Symmetric and elementary symmetric polynomials -/

/-- The action of $\sigma \in S_n$ on $F \in \mathbb{F}_q[X_1, \dots, X_n]$ given by
$F^\sigma(X_1, \dots, X_n) = F(X_{\sigma(1)}, \dots, X_{\sigma(n)})$ (Definition 2.5). -/
def permActPoly [CommSemiring Fq] (σ : Equiv.Perm (Fin n))
    (F : MvPolynomial (Fin n) Fq) : MvPolynomial (Fin n) Fq :=
  rename σ F

@[simp]
theorem permActPoly_def [CommSemiring Fq] (σ : Equiv.Perm (Fin n))
    (F : MvPolynomial (Fin n) Fq) :
    permActPoly σ F = rename σ F := rfl

theorem eval_permActPoly [CommSemiring Fq] (σ : Equiv.Perm (Fin n))
    (F : MvPolynomial (Fin n) Fq) (x : Fin n → Fq) :
    eval x (permActPoly σ F) = eval (x ∘ σ) F := by simp [permActPoly, eval_rename]

/-- Evaluation $\mathbb{F}_q[X_1, \dots, X_n] \to \mathcal{F}(q, n)$ is $S_n$-equivariant
(Section 1, lines 95–96). -/
theorem evalAlgHom_permActPoly [CommSemiring Fq] (σ : Equiv.Perm (Fin n))
    (F : MvPolynomial (Fin n) Fq) :
    evalAlgHom Fq n (permActPoly σ F) = permActFun σ (evalAlgHom Fq n F) := by
  ext x; exact eval_permActPoly σ F x

/-- Compatibility of `MvPolynomial.IsSymmetric` with Definition 2.5 ($F^\sigma = F$ for all
$\sigma \in S_n$). -/
theorem isSymmetric_iff_forall_permActPoly [CommSemiring Fq] (F : MvPolynomial (Fin n) Fq) :
    F.IsSymmetric ↔ ∀ σ : Equiv.Perm (Fin n), permActPoly σ F = F := Iff.rfl

/-- Evaluating a symmetric polynomial $F \in \mathbb{F}_q[X_1, \dots, X_n]$ yields a symmetric
function in $\mathcal{S}(q, n)$. -/
theorem isSymmetricFun_evalAlgHom [CommSemiring Fq] {F : MvPolynomial (Fin n) Fq}
    (hF : F.IsSymmetric) :
    IsSymmetricFun (evalAlgHom Fq n F) := by
  intro σ; ext x
  rw [permActFun_apply, evalAlgHom_apply, ← eval_permActPoly, permActPoly, hF σ, evalAlgHom_apply]

/-- The $k$-th elementary symmetric polynomial $e_k(X_1, \dots, X_n) \in
\mathbb{F}_q[X_1, \dots, X_n]$ (Definition 2.6). -/
def esymmPoly (Fq : Type*) [CommSemiring Fq] (n k : ℕ) : MvPolynomial (Fin n) Fq :=
  MvPolynomial.esymm (Fin n) Fq k

@[simp]
theorem esymmPoly_zero (Fq : Type*) [CommSemiring Fq] (n : ℕ) :
    esymmPoly Fq n 0 = 1 :=
  MvPolynomial.esymm_zero (Fin n) Fq

/-- Explicit formula for $e_k(X_1, \dots, X_n) = \sum_{J \in \mathcal{P}^n_k} \prod_{i \in J} X_i$
matching Definition 2.6. -/
theorem esymmPoly_eq_sum_powersetCard (Fq : Type*) [CommSemiring Fq] (n k : ℕ) :
    esymmPoly Fq n k = ∑ J ∈ powersetCard k (univ : Finset (Fin n)), ∏ i ∈ J, X i := rfl

theorem isSymmetric_esymmPoly (Fq : Type*) [CommSemiring Fq] (n k : ℕ) :
    (esymmPoly Fq n k).IsSymmetric :=
  MvPolynomial.esymm_isSymmetric (Fin n) Fq k

/-- The tuple $(e_1(\vec a), \dots, e_n(\vec a)) \in \mathbb{F}_q^n$ of elementary symmetric
polynomials evaluated at $\vec a \in \mathbb{F}_q^n$ (Definition 2.7). -/
def esymmTuple [CommSemiring Fq] (a : Fin n → Fq) : Fin n → Fq :=
  fun i ↦ eval a (esymmPoly Fq n (i.1 + 1))

@[simp]
lemma esymmTuple_apply [CommSemiring Fq] (a : Fin n → Fq) (i : Fin n) :
    esymmTuple a i = eval a (esymmPoly Fq n (i.1 + 1)) := rfl

theorem esymmTuple_comp_perm [CommSemiring Fq] (a : Fin n → Fq) (σ : Equiv.Perm (Fin n)) :
    esymmTuple (a ∘ σ) = esymmTuple a := by
  ext i
  rw [esymmTuple_apply, esymmTuple_apply, ← eval_permActPoly, permActPoly,
    isSymmetric_esymmPoly Fq n (i.1 + 1) σ]

theorem esymmPoly_eval_zero [CommSemiring Fq] {k : ℕ} (hk : 0 < k) :
    eval (0 : Fin n → Fq) (esymmPoly Fq n k) = 0 := by
  rw [esymmPoly_eq_sum_powersetCard, map_sum]
  refine Finset.sum_eq_zero fun J hJ ↦ ?_
  have hcard : #J = k := (mem_powersetCard.mp hJ).2
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hcard.symm ▸ hk)
  rw [map_prod]; exact Finset.prod_eq_zero hi (by simp)

@[simp]
theorem esymmTuple_zero [CommSemiring Fq] :
    esymmTuple (0 : Fin n → Fq) = 0 := by
  ext i; exact esymmPoly_eval_zero (Nat.succ_pos i.1)

/-! ### Section 2, Definitions 2.7 & 2.8: $\Phi$, $\mathcal{I}(q, n)$, $\Psi$, and $\Gamma$ -/

/-- The substitution $\mathbb{F}_q$-algebra homomorphism
$\mathbb{F}_q[E_1, \dots, E_n] \to \mathbb{F}_q[X_1, \dots, X_n]$ sending $E_k \mapsto e_k(\vec X)$
(Section 1, line 106; Section 2, line 187). -/
def esymmSubstAlgHom (Fq : Type*) [CommSemiring Fq] (n : ℕ) :
    MvPolynomial (Fin n) Fq →ₐ[Fq] MvPolynomial (Fin n) Fq :=
  aeval fun i : Fin n ↦ esymmPoly Fq n (i.1 + 1)

@[simp]
theorem esymmSubstAlgHom_X [CommSemiring Fq] (i : Fin n) :
    esymmSubstAlgHom Fq n (X i) = esymmPoly Fq n (i.1 + 1) := aeval_X _ i

theorem esymmSubstAlgHom_eq_esymmAlgHom [CommSemiring Fq] (p : MvPolynomial (Fin n) Fq) :
    esymmSubstAlgHom Fq n p = (MvPolynomial.esymmAlgHom (Fin n) Fq n p).1 :=
  (MvPolynomial.esymmAlgHom_apply p).symm

theorem isSymmetric_esymmSubstAlgHom [CommSemiring Fq] (p : MvPolynomial (Fin n) Fq) :
    (esymmSubstAlgHom Fq n p).IsSymmetric := by
  rw [esymmSubstAlgHom_eq_esymmAlgHom]
  exact (MvPolynomial.esymmAlgHom (Fin n) Fq n p).2

@[simp]
theorem eval_esymmSubstAlgHom [CommSemiring Fq] (p : MvPolynomial (Fin n) Fq) (a : Fin n → Fq) :
    eval a (esymmSubstAlgHom Fq n p) = eval (esymmTuple a) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [esymmSubstAlgHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, esymmTuple_apply]

/-- The evaluation homomorphism $\mathbb{F}_q[E_1, \dots, E_n] \to \mathcal{S}(q, n)$ sending
$f \mapsto (\vec a \mapsto f(e_1(\vec a), \dots, e_n(\vec a)))$ (Definition 2.7). -/
def phiPolyAlgHom (Fq : Type*) [CommSemiring Fq] (n : ℕ) :
    MvPolynomial (Fin n) Fq →ₐ[Fq] SymmetricFunSubalgebra Fq n where
  toFun f := ⟨fun a ↦ eval (esymmTuple a) f, fun σ ↦ by
    ext a; dsimp [permActFun]; rw [esymmTuple_comp_perm]⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ map_mul _ _ _
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
  commutes' _ := Subtype.ext <| funext fun _ ↦ eval_C _

@[simp]
theorem phiPolyAlgHom_apply [CommSemiring Fq] (f : MvPolynomial (Fin n) Fq) (a : Fin n → Fq) :
    (phiPolyAlgHom Fq n f).1 a = eval (esymmTuple a) f := rfl

theorem fieldEquationIdeal_le_ker_phiPolyAlgHom (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    fieldEquationIdeal Fq n ≤ RingHom.ker (phiPolyAlgHom Fq n).toRingHom := by
  dsimp [fieldEquationIdeal]; rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker]; ext a; simp [pow_card_eq_self]

/-- The homomorphism $\Phi : \mathbb{F}_q\{E_1, \dots, E_n\} \to \mathcal{S}(q, n)$ defined on the
quotient algebra `ReducedMvPolynomial Fq n` by
$\Phi(f)(\vec a) = f(e_1(\vec a), \dots, e_n(\vec a))$ (Definition 2.7). -/
def phiQuotient (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    ReducedMvPolynomial Fq n →ₐ[Fq] SymmetricFunSubalgebra Fq n :=
  Ideal.Quotient.liftₐ (fieldEquationIdeal Fq n) (phiPolyAlgHom Fq n)
    (fieldEquationIdeal_le_ker_phiPolyAlgHom Fq n)

@[simp]
theorem phiQuotient_quotientHom [Field Fq] [Fintype Fq]
    (f : MvPolynomial (Fin n) Fq) (a : Fin n → Fq) :
    (phiQuotient Fq n (quotientHom Fq n f)).1 a = eval (esymmTuple a) f := rfl

/-- The linear map $\Phi : \mathbb{F}_q\{E_1, \dots, E_n\} \to \mathcal{S}(q, n)$ defined on the
bounded-degree vector space `RestrictedMvPolynomial Fq n` (Definition 2.7). -/
def phiRestricted (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    RestrictedMvPolynomial Fq n →ₗ[Fq] SymmetricFunSubalgebra Fq n :=
  (phiPolyAlgHom Fq n).toLinearMap.comp (restrictDegree (Fin n) Fq (Fintype.card Fq - 1)).subtype

@[simp]
theorem phiRestricted_apply [CommRing Fq] [Fintype Fq]
    (f : RestrictedMvPolynomial Fq n) (a : Fin n → Fq) :
    (phiRestricted Fq n f).1 a = eval (esymmTuple a) f.1 := rfl

@[simp]
theorem phiQuotient_comp_restrictedEquivQuotient (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (phiQuotient Fq n).toLinearMap.comp (restrictedEquivQuotient Fq n).toLinearMap =
      phiRestricted Fq n := by ext f a; rfl

/-- The ideal $\mathcal{I}(q, n) = \ker \Phi \subset \mathbb{F}_q\{E_1, \dots, E_n\}$ of algebraic
relations between elementary symmetric functions over $\mathbb{F}_q$ (Definition 2.8). -/
def algebraicRelationIdeal (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Ideal (ReducedMvPolynomial Fq n) :=
  RingHom.ker (phiQuotient Fq n).toRingHom

@[simp]
theorem mem_algebraicRelationIdeal [Field Fq] [Fintype Fq] (f : ReducedMvPolynomial Fq n) :
    f ∈ algebraicRelationIdeal Fq n ↔ phiQuotient Fq n f = 0 := Iff.rfl

/-- The vector subspace $\mathcal{I}(q, n) = \ker \Phi \subset \mathbb{F}_q\{E_1, \dots, E_n\}$
modeled in the bounded-degree vector space `RestrictedMvPolynomial Fq n` (Definition 2.8). -/
def algebraicRelationSubmodule (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    Submodule Fq (RestrictedMvPolynomial Fq n) :=
  LinearMap.ker (phiRestricted Fq n)

@[simp]
theorem mem_algebraicRelationSubmodule [CommRing Fq] [Fintype Fq]
    (f : RestrictedMvPolynomial Fq n) :
    f ∈ algebraicRelationSubmodule Fq n ↔ phiRestricted Fq n f = 0 := Iff.rfl

theorem mem_algebraicRelationSubmodule_iff_forall_eval [CommRing Fq] [Fintype Fq]
    (f : RestrictedMvPolynomial Fq n) :
    f ∈ algebraicRelationSubmodule Fq n ↔ ∀ a : Fin n → Fq, eval (esymmTuple a) f.1 = 0 := by
  rw [mem_algebraicRelationSubmodule, Subtype.ext_iff, funext_iff]; rfl

/-- The linear isomorphism `restrictedEquivQuotient` identifies `algebraicRelationSubmodule Fq n`
with `algebraicRelationIdeal Fq n`. -/
def algebraicRelationSubmoduleEquivIdeal (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    algebraicRelationSubmodule Fq n ≃ₗ[Fq] algebraicRelationIdeal Fq n where
  toFun p := ⟨restrictedEquivQuotient Fq n p.1, by
    change phiQuotient Fq n (restrictedEquivQuotient Fq n p.1) = 0; exact p.2⟩
  invFun q := ⟨(restrictedEquivQuotient Fq n).symm q.1, by
    change phiQuotient Fq n (restrictedEquivQuotient Fq n
      ((restrictedEquivQuotient Fq n).symm q.1)) = 0
    rw [LinearEquiv.apply_symm_apply]; exact q.2⟩
  left_inv p := Subtype.ext <| (restrictedEquivQuotient Fq n).symm_apply_apply p.1
  right_inv q := Subtype.ext <| (restrictedEquivQuotient Fq n).apply_symm_apply q.1
  map_add' p₁ p₂ := Subtype.ext <| map_add (restrictedEquivQuotient Fq n) p₁.1 p₂.1
  map_smul' c p := Subtype.ext <| map_smul (restrictedEquivQuotient Fq n) c p.1

theorem fieldEquationIdeal_le_ker_quotientHom_comp_esymmSubstAlgHom
    (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    fieldEquationIdeal Fq n ≤
      RingHom.ker ((quotientHom Fq n).comp (esymmSubstAlgHom Fq n)).toRingHom := by
  dsimp [fieldEquationIdeal]; rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change quotientHom Fq n (esymmSubstAlgHom Fq n (X i ^ Fintype.card Fq - X i)) = 0
  rw [map_sub, map_pow, esymmSubstAlgHom_X]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (pow_card_sub_self_mem_fieldEquationIdeal (esymmPoly Fq n (i.1 + 1)))

/-- The substitution homomorphism $\Psi : \mathbb{F}_q\{E_1, \dots, E_n\} \to
\mathbb{F}_q\{X_1, \dots, X_n\}$ defined by $\Psi(P) = P(e_1(\vec X), \dots, e_n(\vec X))$
(Section 1, line 106; Section 2, lines 184–188). -/
def psiQuotient (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    ReducedMvPolynomial Fq n →ₐ[Fq] ReducedMvPolynomial Fq n :=
  Ideal.Quotient.liftₐ (fieldEquationIdeal Fq n)
    ((quotientHom Fq n).comp (esymmSubstAlgHom Fq n))
    (fieldEquationIdeal_le_ker_quotientHom_comp_esymmSubstAlgHom Fq n)

@[simp]
theorem psiQuotient_quotientHom [Field Fq] [Fintype Fq] (p : MvPolynomial (Fin n) Fq) :
    psiQuotient Fq n (quotientHom Fq n p) = quotientHom Fq n (esymmSubstAlgHom Fq n p) := rfl

/-- The factorization $\Phi = \Gamma \circ \Psi$ (Section 2, lines 184–189). -/
theorem gamma_comp_psi_eq_phi (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (gammaQuotient Fq n).comp (psiQuotient Fq n) =
      (SymmetricFunSubalgebra Fq n).val.comp (phiQuotient Fq n) := by
  apply AlgHom.ext; intro q; obtain ⟨p, rfl⟩ := quotientHom_surjective Fq n q; ext a; simp

/-- The field-equation ideal $(X_1^q - X_1, \dots, X_n^q - X_n)$ is stable under $S_n$
(Section 1, lines 101–102). -/
theorem permActPoly_mem_fieldEquationIdeal [CommRing Fq] [Fintype Fq] (σ : Equiv.Perm (Fin n))
    {p : MvPolynomial (Fin n) Fq} (hp : p ∈ fieldEquationIdeal Fq n) :
    permActPoly σ p ∈ fieldEquationIdeal Fq n := by
  have hle : fieldEquationIdeal Fq n ≤
      RingHom.ker ((quotientHom Fq n).comp (rename (R := Fq) σ)).toRingHom := by
    dsimp [fieldEquationIdeal]; rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change quotientHom Fq n (rename σ (X i ^ Fintype.card Fq - X i)) = 0
    rw [map_sub, map_pow, rename_X]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (X_pow_card_sub_X_mem_fieldEquationIdeal (σ i))
  exact (Ideal.Quotient.eq_zero_iff_mem).mp (hle hp)

/-- The induced $\mathbb{F}_q$-algebra automorphism of $\mathbb{F}_q\{X_1, \dots, X_n\}$ for
$\sigma \in S_n$ (Section 1, lines 101–102). -/
def permActQuotient (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ReducedMvPolynomial Fq n ≃ₐ[Fq] ReducedMvPolynomial Fq n :=
  let hom (τ : Equiv.Perm (Fin n)) :
      ReducedMvPolynomial Fq n →ₐ[Fq] ReducedMvPolynomial Fq n :=
    Ideal.Quotient.liftₐ (fieldEquationIdeal Fq n)
      ((quotientHom Fq n).comp (rename (R := Fq) τ))
      fun _ hp ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (permActPoly_mem_fieldEquationIdeal τ hp)
  AlgEquiv.ofAlgHom (hom σ) (hom σ.symm)
    (AlgHom.ext fun q ↦ by
      obtain ⟨p, rfl⟩ := quotientHom_surjective Fq n q
      change quotientHom Fq n (rename σ (rename σ.symm p)) = quotientHom Fq n p
      simp [rename_rename])
    (AlgHom.ext fun q ↦ by
      obtain ⟨p, rfl⟩ := quotientHom_surjective Fq n q
      change quotientHom Fq n (rename σ.symm (rename σ p)) = quotientHom Fq n p
      simp [rename_rename])

@[simp]
theorem permActQuotient_quotientHom [CommRing Fq] [Fintype Fq] (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) Fq) :
    permActQuotient Fq n σ (quotientHom Fq n p) = quotientHom Fq n (permActPoly σ p) := rfl

/-! ### Section 3, Definitions 3.1 & 3.3: $\mathrm{WM}(q, n)$, $\mathrm{wm}(q, n)$, and $M(q, n)$ -/

/-- The type $\mathrm{WM}(q, n)$ of weakly monotone increasing tuples $(a_1, \dots, a_n)$ in
$\mathbb{F}_q$ according to a fixed linear order (Definition 3.1). -/
def WM (Fq : Type*) [LinearOrder Fq] (n : ℕ) : Type _ :=
  {a : Fin n → Fq // Monotone a}

instance instDecidableEqWM [LinearOrder Fq] : DecidableEq (WM Fq n) :=
  Subtype.instDecidableEq

instance instFintypeWM [Fintype Fq] [LinearOrder Fq] : Fintype (WM Fq n) :=
  Subtype.fintype fun a : Fin n → Fq ↦ Monotone a

/-- The cardinality $\mathrm{wm}(q, n) = \#\mathrm{WM}(q, n)$ (Definition 3.1). -/
def wm (Fq : Type*) [Fintype Fq] [LinearOrder Fq] (n : ℕ) : ℕ :=
  Fintype.card (WM Fq n)

theorem wm_def (Fq : Type*) [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    wm Fq n = Fintype.card (WM Fq n) := rfl

/-- Sorting a tuple $a : \mathrm{Fin}\, n \to \mathbb{F}_q$ into weakly monotone increasing order
in $\mathrm{WM}(q, n)$. -/
def wmSort [LinearOrder Fq] (a : Fin n → Fq) : WM Fq n :=
  ⟨a ∘ Tuple.sort a, Tuple.monotone_sort a⟩

@[simp]
lemma wmSort_coe [LinearOrder Fq] (a : Fin n → Fq) :
    (wmSort a).1 = a ∘ Tuple.sort a := rfl

@[simp]
theorem wmSort_eq_self [LinearOrder Fq] (ι : WM Fq n) :
    wmSort ι.1 = ι := by
  apply Subtype.ext
  ext i
  rw [wmSort_coe, Tuple.sort_eq_refl_iff_monotone.mpr ι.2]
  rfl

theorem wmSort_comp_perm [LinearOrder Fq] (a : Fin n → Fq) (σ : Equiv.Perm (Fin n)) :
    wmSort (a ∘ σ) = wmSort a :=
  Subtype.ext Tuple.comp_perm_comp_sort_eq_comp_sort

theorem symmetricFun_apply_wmSort [CommSemiring Fq] [LinearOrder Fq]
    (f : SymmetricFunSubalgebra Fq n) (a : Fin n → Fq) :
    f.1 (wmSort a).1 = f.1 a :=
  congr_fun (f.2 (Tuple.sort a)) a

/-- A symmetric function $f \in \mathcal{S}(q, n)$ is uniquely determined by its values on
$\mathrm{WM}(q, n)$ (Lemma 3.2 proof, lines 204–205). -/
def symmetricFunEquivWMFun (Fq : Type*) [CommSemiring Fq] [LinearOrder Fq] (n : ℕ) :
    SymmetricFunSubalgebra Fq n ≃ₗ[Fq] (WM Fq n → Fq) where
  toFun f ι := f.1 ι.1
  invFun g := ⟨fun a ↦ g (wmSort a), fun σ ↦ by
    ext a; dsimp [permActFun]; rw [wmSort_comp_perm]⟩
  left_inv f := Subtype.ext <| funext fun a ↦ symmetricFun_apply_wmSort f a
  right_inv g := funext fun ι ↦ congr_arg g (wmSort_eq_self ι)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The evaluation matrix $M(q, n) \in \mathcal{M}(\mathrm{wm}(q, n) \times q^n, \mathbb{F}_q)$
with rows indexed by $\vec \iota \in \mathrm{WM}(q, n)$ and columns by $m \in \mathrm{Mon}(q, n)$,
and entries $a(\vec \iota, m) = [\Phi(m)](\vec \iota) = \prod_i e_i(\vec \iota)^{\alpha_i}$
(Definition 3.3). -/
def evaluationMatrix (Fq : Type*) [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Matrix (WM Fq n) (Mon Fq n) Fq :=
  fun ι m ↦ (phiRestricted Fq n (monRestricted m)).1 ι.1

@[simp]
theorem evaluationMatrix_apply [CommRing Fq] [Fintype Fq] [LinearOrder Fq]
    (ι : WM Fq n) (m : Mon Fq n) :
    evaluationMatrix Fq n ι m = ∏ i : Fin n, (esymmTuple ι.1 i) ^ (m.1 i) := by
  simp [evaluationMatrix]

end

end Papers.arxiv_2309_13804
