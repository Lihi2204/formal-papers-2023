module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14580.Samples

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Zero-Function Ideal and Canonical Euclidean Reduction (`arXiv:2308.14580`, Section 4)

Formalization of the ideal-theoretic and Euclidean reduction foundations in Section 4
(`\label{sec:multivar}`, lines 395–417) of *Distribution of the number of zeros of polynomials over
a finite field* (`arXiv:2308.14580`):

1. Zero-function ideal `zeroFunctionIdeal`, vanishing on `Fin n → F`, invariance of
   `evalZeroCount`, and `mem_zeroFunctionIdeal_iff_forall_eval_eq_zero`.
2. Last-variable specialization `evalLastAlgHom` and prefix embedding `liftCastSuccAlgHom`, with
   evaluation, `degreeOf`, and `MvPolynomial.restrictDegree` APIs.
3. Canonical Euclidean reduction modulo `(X i ^ Fintype.card F - X i)`
   (`existsUnique_restrictDegree_add_sum_mul`), `restrictDegree` containment of quotient summands
   (`mul_mem_restrictDegree_of_eq_add_sum_mul`), and identity remainder when already reduced
   (`eq_zero_of_mem_restrictDegree_eq_add_sum_mul`).

## Main declarations

- `Papers.arxiv_2308_14580.zeroFunctionIdeal`,
  `Papers.arxiv_2308_14580.zeroFunctionIdeal_def`,
  `Papers.arxiv_2308_14580.eval_eq_zero_of_mem_zeroFunctionIdeal`,
  `Papers.arxiv_2308_14580.evalZeroCount_eq_of_sub_mem_zeroFunctionIdeal`,
  `Papers.arxiv_2308_14580.mem_zeroFunctionIdeal_iff_forall_eval_eq_zero`
- `Papers.arxiv_2308_14580.evalLastAlgHom`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_def`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_X_castSucc`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_X_last`,
  `Papers.arxiv_2308_14580.eval_evalLastAlgHom`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_toMvPolynomial_last`,
  `Papers.arxiv_2308_14580.mem_restrictDegree_iff_degreeOf_le`,
  `Papers.arxiv_2308_14580.degreeOf_toMvPolynomial_le`,
  `Papers.arxiv_2308_14580.degreeOf_toMvPolynomial_of_ne`,
  `Papers.arxiv_2308_14580.degreeOf_evalLastAlgHom_le`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_mem_restrictDegree`
- `Papers.arxiv_2308_14580.liftCastSuccAlgHom`,
  `Papers.arxiv_2308_14580.liftCastSuccAlgHom_def`,
  `Papers.arxiv_2308_14580.liftCastSuccAlgHom_X`,
  `Papers.arxiv_2308_14580.eval_liftCastSuccAlgHom`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_liftCastSuccAlgHom`,
  `Papers.arxiv_2308_14580.degreeOf_liftCastSuccAlgHom_castSucc`,
  `Papers.arxiv_2308_14580.degreeOf_liftCastSuccAlgHom_last`,
  `Papers.arxiv_2308_14580.liftCastSuccAlgHom_mem_restrictDegree`
- `Papers.arxiv_2308_14580.eq_zero_of_eval_eq_zero_restrictDegree`,
  `Papers.arxiv_2308_14580.existsUnique_restrictDegree_add_sum_mul`,
  `Papers.arxiv_2308_14580.mul_mem_restrictDegree_of_eq_add_sum_mul`,
  `Papers.arxiv_2308_14580.eq_zero_of_mem_restrictDegree_eq_add_sum_mul`

## Source correspondence

`Probability_distribution.tex` (Section 4, lines 395–425):
- `\label{eqn:idealforzerofunctions}`: `zeroFunctionIdeal`,
  `eval_eq_zero_of_mem_zeroFunctionIdeal`, `mem_zeroFunctionIdeal_iff_forall_eval_eq_zero`.
- `\label{lem:interpolation1}`: `existsUnique_restrictDegree_add_sum_mul`,
  `mul_mem_restrictDegree_of_eq_add_sum_mul`.

## Formalization Notes

See `Interpolation.lean` and `README.md#formalization-notes` for Erratum 3 concerning the literal
divisibility condition
in `\label{lem:interpolation1}` (lines 416 and 424); the sharp partial-degree condition is
`(h i).degreeOf j < Fintype.card F` for `j < i`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MvPolynomial

/-! ### 1. Zero-function ideal -/

/-- The ideal `(X 0 ^ q - X 0, ..., X (n - 1) ^ q - X (n - 1))` in `MvPolynomial (Fin n) F` over
a finite field `F` of cardinality `q = Fintype.card F`. -/
def zeroFunctionIdeal (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range fun i : Fin n ↦ X i ^ Fintype.card F - X i)

/-- Definitional unfolding of `zeroFunctionIdeal`. -/
theorem zeroFunctionIdeal_def (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    zeroFunctionIdeal n F = Ideal.span (Set.range fun i : Fin n ↦ X i ^ Fintype.card F - X i) :=
  (rfl)

/-- Every polynomial in `zeroFunctionIdeal n F` evaluates to `0` at every point of
`Fin n → F`. -/
theorem eval_eq_zero_of_mem_zeroFunctionIdeal {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin n) F} (hf : f ∈ zeroFunctionIdeal n F) (x : Fin n → F) :
    eval x f = 0 := by
  have hle : zeroFunctionIdeal n F ≤ RingHom.ker (eval x) := by
    rw [zeroFunctionIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [FiniteField.pow_card]
  exact RingHom.mem_ker.mp (hle hf)

/-- Two polynomials differing by an element of `zeroFunctionIdeal n F` have the same number of
zeros in `Fin n → F`. -/
theorem evalZeroCount_eq_of_sub_mem_zeroFunctionIdeal {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {f g : MvPolynomial (Fin n) F} (h : f - g ∈ zeroFunctionIdeal n F) :
    evalZeroCount f = evalZeroCount g :=
  evalZeroCount_eq_of_forall_eval_eq fun x ↦
    sub_eq_zero.mp <| by simpa using eval_eq_zero_of_mem_zeroFunctionIdeal h x

/-! ### 2. Last-variable specialization and prefix-variable embedding -/

/-- Algebra homomorphism `MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R` evaluating
the last variable `X (Fin.last n)` at `a : R` and preserving earlier variables
`X i.castSucc ↦ X i`. -/
def evalLastAlgHom {n : ℕ} {R : Type*} [CommSemiring R] (a : R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Fin.lastCases (C a) X)

/-- Definitional unfolding of `evalLastAlgHom`. -/
theorem evalLastAlgHom_def {n : ℕ} {R : Type*} [CommSemiring R] (a : R) :
    evalLastAlgHom (n := n) a = aeval (Fin.lastCases (C a) X) :=
  (rfl)

@[simp]
theorem evalLastAlgHom_X_castSucc {n : ℕ} {R : Type*} [CommSemiring R] (a : R) (i : Fin n) :
    evalLastAlgHom a (X i.castSucc) = X i := by
  simp [evalLastAlgHom_def]

@[simp]
theorem evalLastAlgHom_X_last {n : ℕ} {R : Type*} [CommSemiring R] (a : R) :
    evalLastAlgHom a (X (Fin.last n)) = C a := by
  simp [evalLastAlgHom_def]

@[simp]
theorem eval_evalLastAlgHom {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) (a : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    eval x (evalLastAlgHom a f) = eval (Fin.snoc x a) f := by
  have hcomp :
      (eval x).comp (evalLastAlgHom (n := n) a).toRingHom = eval (Fin.snoc x a) := by
    refine ringHom_ext (fun r ↦ by simp) fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  exact RingHom.congr_fun hcomp f

@[simp]
theorem evalLastAlgHom_toMvPolynomial_last {n : ℕ} {R : Type*} [CommSemiring R] (a : R)
    (p : Polynomial R) :
    evalLastAlgHom a (p.toMvPolynomial (Fin.last n)) = C (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k r => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp

/-- Membership in `MvPolynomial.restrictDegree σ R d` characterized by partial degrees. -/
theorem mem_restrictDegree_iff_degreeOf_le {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (d : ℕ) :
    p ∈ restrictDegree σ R d ↔ ∀ i, p.degreeOf i ≤ d :=
  ⟨fun hp i ↦ degreeOf_le_iff.mpr fun s hs ↦ (mem_restrictDegree _ _ _).mp hp s hs i,
   fun h ↦ (mem_restrictDegree _ _ _).mpr fun s hs i ↦ degreeOf_le_iff.mp (h i) s hs⟩

private theorem degreeOf_X_le {σ R : Type*} [CommSemiring R] (i j : σ) :
    (X i : MvPolynomial σ R).degreeOf j ≤ 1 := by
  classical
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hsub : m ∈ ({Finsupp.single i 1} : Finset (σ →₀ ℕ)) := by
    rw [X] at hm; exact support_monomial_subset hm
  rw [Finset.mem_singleton] at hsub
  subst hsub
  simp only [Finsupp.single_apply]
  split_ifs <;> omega

private theorem degreeOf_monomial_le {σ R : Type*} [CommSemiring R] (s : σ →₀ ℕ) (a : R)
    (i : σ) : (monomial s a).degreeOf i ≤ s i := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (degreeOf_monomial_eq s i ha).le

private lemma toMvPolynomial_eq_sum {σ R : Type*} [CommSemiring R] (p : Polynomial R) (i : σ) :
    p.toMvPolynomial i = ∑ k ∈ p.support, C (p.coeff k) * X i ^ k := by
  conv_lhs => arg 2; rw [Polynomial.as_sum_support_C_mul_X_pow p]
  simp

/-- The partial degree of `p.toMvPolynomial i` in variable `i` is at most `p.natDegree`. -/
theorem degreeOf_toMvPolynomial_le {σ R : Type*} [CommSemiring R]
    (p : Polynomial R) (i : σ) : (p.toMvPolynomial i).degreeOf i ≤ p.natDegree := by
  rw [toMvPolynomial_eq_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_pow_le i (X i) k).trans ?_)
  exact (Nat.mul_le_mul_left k (degreeOf_X_le i i)).trans
    ((mul_one k).trans_le (Polynomial.le_natDegree_of_mem_supp k hk))

/-- For `j ≠ i`, `p.toMvPolynomial i` has partial degree `0` in variable `j`. -/
theorem degreeOf_toMvPolynomial_of_ne {σ R : Type*} [CommSemiring R]
    (p : Polynomial R) {i j : σ} (h : j ≠ i) : (p.toMvPolynomial i).degreeOf j = 0 := by
  rw [toMvPolynomial_eq_sum]
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le j _ _).trans (Finset.sup_le fun k _ ↦ ?_))
  exact (degreeOf_C_mul_le _ j _).trans (by rw [degreeOf_X_pow_of_ne k h])

/-- Evaluating the last variable at `a` does not increase the partial degree in any earlier
variable `i : Fin n`. -/
theorem degreeOf_evalLastAlgHom_le {n : ℕ} {R : Type*} [CommSemiring R] (a : R)
    (f : MvPolynomial (Fin (n + 1)) R) (i : Fin n) :
    (evalLastAlgHom a f).degreeOf i ≤ f.degreeOf i.castSucc := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  have hmon :
      evalLastAlgHom a (monomial m (f.coeff m)) =
        C (f.coeff m * a ^ m (Fin.last n)) * ∏ k : Fin n, X k ^ m k.castSucc := by
    rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      Fin.prod_univ_castSucc]
    simp only [algHom_C, algebraMap_eq, map_pow, evalLastAlgHom_X_castSucc, evalLastAlgHom_X_last]
    rw [← C_pow, mul_comm (∏ k : Fin n, X k ^ m k.castSucc), ← mul_assoc, ← C_mul]
  rw [hmon]
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  have hprod :
      ∑ k : Fin n, (X k ^ m k.castSucc : MvPolynomial (Fin n) R).degreeOf i ≤ m i.castSucc := by
    rw [Finset.sum_eq_single i]
    · exact (degreeOf_pow_le i (X i) (m i.castSucc)).trans
        (by simpa only [mul_one] using Nat.mul_le_mul_left (m i.castSucc) (degreeOf_X_le i i))
    · exact fun k _ hki ↦ degreeOf_X_pow_of_ne _ hki.symm
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  exact hprod.trans (monomial_le_degreeOf i.castSucc hm)

/-- Last-variable evaluation preserves `MvPolynomial.restrictDegree`. -/
theorem evalLastAlgHom_mem_restrictDegree {n d : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ∈ restrictDegree (Fin (n + 1)) R d) (a : R) :
    evalLastAlgHom a f ∈ restrictDegree (Fin n) R d := by
  rw [mem_restrictDegree_iff_degreeOf_le] at hf ⊢
  exact fun i ↦ (degreeOf_evalLastAlgHom_le a f i).trans (hf i.castSucc)

/-- Embedding `MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R` sending `X i` to
`X i.castSucc`. -/
def liftCastSuccAlgHom {n : ℕ} {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  rename Fin.castSucc

/-- Definitional unfolding of `liftCastSuccAlgHom`. -/
theorem liftCastSuccAlgHom_def {n : ℕ} {R : Type*} [CommSemiring R] :
    liftCastSuccAlgHom (n := n) (R := R) = rename Fin.castSucc :=
  (rfl)

@[simp]
theorem liftCastSuccAlgHom_X {n : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    liftCastSuccAlgHom (X i : MvPolynomial (Fin n) R) = X i.castSucc := by
  simp [liftCastSuccAlgHom_def]

@[simp]
theorem eval_liftCastSuccAlgHom {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin (n + 1) → R)
    (p : MvPolynomial (Fin n) R) :
    eval x (liftCastSuccAlgHom p) = eval (Fin.init x) p := by
  rw [liftCastSuccAlgHom_def, eval_rename]; rfl

@[simp]
theorem evalLastAlgHom_liftCastSuccAlgHom {n : ℕ} {R : Type*} [CommSemiring R] (a : R)
    (p : MvPolynomial (Fin n) R) :
    evalLastAlgHom a (liftCastSuccAlgHom p) = p := by
  have hcomp : (evalLastAlgHom (n := n) a).comp (liftCastSuccAlgHom (n := n)) = AlgHom.id R _ :=
    algHom_ext fun i ↦ by simp
  exact AlgHom.congr_fun hcomp p

@[simp]
theorem degreeOf_liftCastSuccAlgHom_castSucc {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) (i : Fin n) :
    (liftCastSuccAlgHom p).degreeOf i.castSucc = p.degreeOf i :=
  degreeOf_rename_of_injective (Fin.castSucc_injective n) i

@[simp]
theorem degreeOf_liftCastSuccAlgHom_last {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    (liftCastSuccAlgHom p).degreeOf (Fin.last n) = 0 := by
  classical
  by_contra hne
  obtain ⟨i, _, hi⟩ := mem_vars_rename Fin.castSucc p (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  exact Fin.castSucc_ne_last i hi

/-- Prefix-variable embedding preserves `MvPolynomial.restrictDegree`. -/
theorem liftCastSuccAlgHom_mem_restrictDegree {n d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p ∈ restrictDegree (Fin n) R d) :
    liftCastSuccAlgHom p ∈ restrictDegree (Fin (n + 1)) R d := by
  rw [mem_restrictDegree_iff_degreeOf_le] at hp ⊢
  refine Fin.lastCases ?_ fun i ↦ ?_
  · simp
  · simpa using hp i

/-! ### 3. Canonical Euclidean reduction modulo `(X i ^ q - X i)` -/

/-- Vanishing theorem: a polynomial in `MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)`
that evaluates to `0` at every point of `Fin n → F` is the zero polynomial. -/
theorem eq_zero_of_eval_eq_zero_restrictDegree :
    ∀ {n : ℕ} {F : Type*} [Field F] [Fintype F] (p : MvPolynomial (Fin n) F),
      p ∈ restrictDegree (Fin n) F (Fintype.card F - 1) →
      (∀ x : Fin n → F, eval x p = 0) → p = 0
  | 0, _, _, _, p, _, heval => by
    have hp : p = C (p.coeff 0) := p.eq_C_of_isEmpty
    have h0 : p.coeff 0 = 0 := by have h := heval Fin.elim0; rwa [hp, eval_C] at h
    rw [hp, h0, map_zero]
  | n + 1, F, _, _, p, hp, heval => by
    let Q := finSuccEquiv F n p
    have hcoeff_mem (k : ℕ) : Q.coeff k ∈ restrictDegree (Fin n) F (Fintype.card F - 1) :=
      (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun j ↦
        (degreeOf_coeff_finSuccEquiv p j k).trans
          ((mem_restrictDegree_iff_degreeOf_le _ _).mp hp j.succ)
    have hcoeff_eval (x' : Fin n → F) (k : ℕ) : eval x' (Q.coeff k) = 0 := by
      let q : Polynomial F := Q.map (eval x')
      have hq_nat : q.natDegree < Fintype.card F := by
        have h1 : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
        have h2 : Q.natDegree = p.degreeOf 0 := natDegree_finSuccEquiv p
        have h3 : p.degreeOf 0 ≤ Fintype.card F - 1 :=
          (mem_restrictDegree_iff_degreeOf_le p _).mp hp 0
        have hpos : 0 < Fintype.card F := Fintype.card_pos; omega
      have hq_deg : q.degree < (Finset.univ : Finset F).card := by
        rw [Finset.card_univ]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · simpa [Polynomial.degree_eq_natDegree hq0] using hq_nat
      have hq_zero : q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Finset.univ
        hq_deg fun a _ ↦ by rw [← eval_eq_eval_mv_eval']; exact heval (Fin.cons a x')
      simpa [q] using congrArg (fun r : Polynomial F ↦ r.coeff k) hq_zero
    refine (finSuccEquiv F n).injective (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_))
    simpa [Q] using eq_zero_of_eval_eq_zero_restrictDegree (Q.coeff k) (hcoeff_mem k)
      (hcoeff_eval · k)

private lemma exists_reduceVar {σ F : Type*} [Field F] [Fintype F]
    (p : MvPolynomial σ F) (i : σ) :
    ∃ rem h : MvPolynomial σ F,
      p = rem + (X i ^ Fintype.card F - X i) * h ∧
      rem.degreeOf i < Fintype.card F ∧
      (∀ j, rem.degreeOf j ≤ p.degreeOf j) ∧
      (∀ j, j ≠ i → h.degreeOf j ≤ p.degreeOf j) ∧
      (∀ j, ((X i ^ Fintype.card F - X i) * h).degreeOf j ≤ p.degreeOf j) ∧
      (p.degreeOf i < Fintype.card F → h = 0) := by
  classical
  let q := Fintype.card F
  let M : Polynomial F := Polynomial.X ^ q - Polynomial.X
  have h1lt : 1 < q := Fintype.one_lt_card
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub (by simpa using h1lt)
  have hM_natDeg : M.natDegree = q := Polynomial.natDegree_X_pow_sub_X h1lt
  have hM_ne_one : M ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1
    rw [hM_natDeg, Polynomial.natDegree_one] at hd; omega
  let r : ℕ → Polynomial F := fun k ↦ (Polynomial.X ^ k : Polynomial F) %ₘ M
  let s : ℕ → Polynomial F := fun k ↦ (Polynomial.X ^ k : Polynomial F) /ₘ M
  have hr_deg (k : ℕ) : (r k).natDegree < q := by
    simpa [r, hM_natDeg] using
      Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hM_monic hM_ne_one
  have hs_zero {k : ℕ} (hk : k < q) : s k = 0 := by
    dsimp [s]; rw [Polynomial.divByMonic_eq_zero_iff hM_monic, Polynomial.degree_X_pow,
      Polynomial.degree_eq_natDegree hM_monic.ne_zero, hM_natDeg]
    exact WithBot.coe_lt_coe.mpr hk
  have hMs_deg (k : ℕ) : (M * s k).natDegree ≤ k := by
    by_cases hs0 : s k = 0
    · simp [hs0]
    · have hmul : (M * s k).natDegree = q + (s k).natDegree := by
        rw [hM_monic.natDegree_mul' hs0, hM_natDeg]
      have hnat := Polynomial.natDegree_add_eq_right_of_natDegree_lt
        ((hr_deg k).trans_le (hmul ▸ Nat.le_add_right q _))
      rw [Polynomial.modByMonic_add_div (Polynomial.X ^ k) M, Polynomial.natDegree_X_pow] at hnat
      exact hnat.symm.le
  let rem : MvPolynomial σ F :=
    ∑ ν ∈ p.support, monomial (ν.erase i) (p.coeff ν) * (r (ν i)).toMvPolynomial i
  let h : MvPolynomial σ F :=
    ∑ ν ∈ p.support, monomial (ν.erase i) (p.coeff ν) * (s (ν i)).toMvPolynomial i
  have hM_mv : M.toMvPolynomial i = X i ^ q - X i := by simp [M]
  have hsum_eq : p = rem + (X i ^ q - X i) * h := by
    rw [← hM_mv, Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hdiv : (r (ν i)).toMvPolynomial i + M.toMvPolynomial i * (s (ν i)).toMvPolynomial i =
        X i ^ (ν i) := by
      rw [← map_mul, ← map_add, Polynomial.modByMonic_add_div (Polynomial.X ^ (ν i)) M,
        map_pow, Polynomial.toMvPolynomial_X]
    calc
      monomial ν (p.coeff ν) = monomial (ν.erase i) (p.coeff ν) * X i ^ (ν i) := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
      _ = monomial (ν.erase i) (p.coeff ν) * (r (ν i)).toMvPolynomial i +
          M.toMvPolynomial i * (monomial (ν.erase i) (p.coeff ν) * (s (ν i)).toMvPolynomial i) := by
        rw [← hdiv]; ring
  have hrem_i : rem.degreeOf i < q := by
    refine (degreeOf_sum_le i _ _).trans_lt ((Finset.sup_lt_iff Fintype.card_pos).mpr fun ν _ ↦ ?_)
    refine (degreeOf_mul_le i _ _).trans_lt ?_
    have h1 : (monomial (ν.erase i) (p.coeff ν)).degreeOf i = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_monomial_le _ _ i).trans (by simp))
    have h2 : ((r (ν i)).toMvPolynomial i).degreeOf i < q :=
      (degreeOf_toMvPolynomial_le _ i).trans_lt (hr_deg _)
    omega
  have hsum_ne (f : ℕ → Polynomial F) {j : σ} (hj : j ≠ i) :
      (∑ ν ∈ p.support, monomial (ν.erase i) (p.coeff ν) * (f (ν i)).toMvPolynomial i).degreeOf j ≤
        p.degreeOf j := by
    refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun ν hν ↦ (degreeOf_mul_le j _ _).trans ?_)
    rw [degreeOf_toMvPolynomial_of_ne _ hj, add_zero]
    exact (degreeOf_monomial_le _ _ j).trans
      ((by simp [Finsupp.erase_ne hj] : (ν.erase i) j ≤ ν j).trans (monomial_le_degreeOf j hν))
  have hh_zero : p.degreeOf i < q → h = 0 := fun hlt ↦ Finset.sum_eq_zero fun ν hν ↦ by
    simp [hs_zero ((monomial_le_degreeOf i hν).trans_lt hlt)]
  refine ⟨rem, h, hsum_eq, hrem_i, fun j ↦ ?_, fun j hj ↦ hsum_ne s hj, fun j ↦ ?_, hh_zero⟩
  · by_cases hji : j = i
    · subst hji
      by_cases hp : p.degreeOf j < q
      · rw [hh_zero hp, mul_zero, add_zero] at hsum_eq; rw [hsum_eq]
      · exact hrem_i.le.trans (Nat.le_of_not_lt hp)
    · exact hsum_ne r hji
  · have hprod : (X i ^ q - X i) * h =
        ∑ ν ∈ p.support, monomial (ν.erase i) (p.coeff ν) * (M * s (ν i)).toMvPolynomial i := by
      rw [← hM_mv, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_mul]; ring
    rw [hprod]
    by_cases hji : j = i
    · subst hji
      refine (degreeOf_sum_le j _ _).trans
        (Finset.sup_le fun ν hν ↦ (degreeOf_mul_le j _ _).trans ?_)
      have h1 : (monomial (ν.erase j) (p.coeff ν)).degreeOf j = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_monomial_le _ _ j).trans (by simp))
      have h2 : ((M * s (ν j)).toMvPolynomial j).degreeOf j ≤ p.degreeOf j :=
        (degreeOf_toMvPolynomial_le _ j).trans ((hMs_deg _).trans (monomial_le_degreeOf j hν))
      omega
    · exact hsum_ne (fun k ↦ M * s k) hji

private lemma exists_partial_reduce_fin :
    ∀ {n : ℕ} (k : ℕ), k ≤ n → ∀ {F : Type*} [Field F] [Fintype F]
      (p : MvPolynomial (Fin n) F),
      ∃ (r : MvPolynomial (Fin n) F) (h : Fin n → MvPolynomial (Fin n) F),
        p = r + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h i ∧
        (∀ i : Fin n, i.1 < k → r.degreeOf i < Fintype.card F) ∧
        (∀ i : Fin n, k ≤ i.1 → h i = 0) ∧
        (∀ i j : Fin n, j < i → (h i).degreeOf j < Fintype.card F) ∧
        (∀ i j : Fin n, ((X i ^ Fintype.card F - X i) * h i).degreeOf j ≤ p.degreeOf j) ∧
        (∀ j : Fin n, r.degreeOf j ≤ p.degreeOf j) ∧
        (∀ i : Fin n, p.degreeOf i < Fintype.card F → h i = 0)
  | _, 0, _, _, _, _, p =>
    ⟨p, 0, by simp, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ ↦ rfl,
      fun _ _ _ ↦ by simpa using Fintype.card_pos, fun _ _ ↦ by simp, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  | n, k + 1, hkn, F, _, _, p => by
    classical
    obtain ⟨r₀, h₀, hp, hr₀_lt, hh₀_ge, hh₀_prior, hh₀_deg, hr₀_deg, hh₀_lt⟩ :=
      exists_partial_reduce_fin k (Nat.le_of_succ_le hkn) p
    let i₀ : Fin n := ⟨k, hkn⟩
    obtain ⟨r₁, g, hr₀_eq, hr₁_lt, hr₁_deg, hg_ne, hg_deg, hg_zero⟩ := exists_reduceVar r₀ i₀
    let h₁ : Fin n → MvPolynomial (Fin n) F := Function.update h₀ i₀ g
    have hsum : ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h₁ i =
        (X i₀ ^ Fintype.card F - X i₀) * g +
          ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h₀ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      conv_rhs =>
        rw [← Finset.add_sum_erase _ (fun i ↦ (X i ^ Fintype.card F - X i) * h₀ i)
          (Finset.mem_univ i₀), hh₀_ge i₀ le_rfl, mul_zero, zero_add]
      exact congrArg₂ (· + ·) (by simp [h₁]) (Finset.sum_congr rfl fun i hi ↦ by
        simp [h₁, Function.update_of_ne (Finset.mem_erase.mp hi).1])
    refine ⟨r₁, h₁, ?_, ?_, ?_, ?_, ?_, fun j ↦ (hr₁_deg j).trans (hr₀_deg j), ?_⟩
    · rw [hp, hr₀_eq, hsum]; ring
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
      · exact (hr₁_deg i).trans_lt (hr₀_lt i hik)
      · exact (Fin.ext hik : i = i₀) ▸ hr₁_lt
    · intro i hi
      have hne : i ≠ i₀ := fun h ↦ by simp [i₀, h] at hi
      simp [h₁, Function.update_of_ne hne, hh₀_ge i (Nat.le_of_succ_le hi)]
    · intro i j hji
      by_cases hii₀ : i = i₀
      · subst hii₀; simpa [h₁] using (hg_ne j (ne_of_lt hji)).trans_lt (hr₀_lt j hji)
      · simp [h₁, Function.update_of_ne hii₀, hh₀_prior i j hji]
    · intro i j
      by_cases hii₀ : i = i₀
      · subst hii₀; simpa [h₁] using (hg_deg j).trans (hr₀_deg j)
      · simpa [h₁, Function.update_of_ne hii₀] using hh₀_deg i j
    · intro i hi
      by_cases hii₀ : i = i₀
      · subst hii₀; simpa [h₁] using hg_zero ((hr₀_deg i₀).trans_lt hi)
      · simpa [h₁, Function.update_of_ne hii₀] using hh₀_lt i hi

private lemma card_le_degreeOf_X_pow_card_sub_X_mul {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (i : Fin n) {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    Fintype.card F ≤ ((X i ^ Fintype.card F - X i) * p).degreeOf i := by
  classical
  let e : MvPolynomial (Fin n) F ≃ₐ[F] Polynomial (MvPolynomial {b // b ≠ i} F) :=
    (renameEquiv F (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft F {b // b ≠ i})
  have hdeg (q : MvPolynomial (Fin n) F) : q.degreeOf i = (e q).natDegree := by
    simpa [e] using degreeOf_eq_natDegree i q
  have hM : e (X i ^ Fintype.card F - X i) =
      (Polynomial.X ^ Fintype.card F - Polynomial.X :
        Polynomial (MvPolynomial {b // b ≠ i} F)) := by simp [e]
  have hM_monic :
      (Polynomial.X ^ Fintype.card F - Polynomial.X :
        Polynomial (MvPolynomial {b // b ≠ i} F)).Monic :=
    Polynomial.monic_X_pow_sub (by simpa using Fintype.one_lt_card (α := F))
  rw [hdeg, map_mul, hM, hM_monic.natDegree_mul' (by simpa using hp),
    Polynomial.natDegree_X_pow_sub_X (by simpa using Fintype.one_lt_card (α := F))]
  exact Nat.le_add_right _ _

private lemma eq_zero_of_sum_mul_eq_zero {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {d : Fin n → MvPolynomial (Fin n) F}
    (hd_prior : ∀ i j : Fin n, j < i → (d i).degreeOf j < Fintype.card F)
    (hsum : ∑ i : Fin n, (X i ^ Fintype.card F - X i) * d i = 0) :
    ∀ i : Fin n, d i = 0 := by
  classical
  have hstrong : ∀ k : ℕ, ∀ i : Fin n, i.1 = k → d i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hik
      subst hik
      have hbefore : ∀ m : Fin n, m < i → d m = 0 := fun m hmi ↦ ih m.1 hmi m rfl
      have hsum_split :
          (X i ^ Fintype.card F - X i) * d i =
            - ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ i < m),
                (X m ^ Fintype.card F - X m) * d m := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_filter,
          ← Finset.add_sum_erase _ (fun m : Fin n ↦
            if i < m then (X m ^ Fintype.card F - X m) * d m else 0) (Finset.mem_univ i),
          ite_eq_right (lt_irrefl i), zero_add]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        by_cases hlt : i < m
        · simp [hlt]
        · have hmlt : m < i := lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp hm).1
          simp [hlt, hbefore m hmlt]
      have hdeg_lt : ((X i ^ Fintype.card F - X i) * d i).degreeOf i < Fintype.card F := by
        rw [hsum_split, degreeOf_neg]
        refine (degreeOf_sum_le i _ _).trans_lt
          ((Finset.sup_lt_iff Fintype.card_pos).mpr fun m hm ↦ ?_)
        have him : i < m := (Finset.mem_filter.mp hm).2
        refine (degreeOf_mul_le i _ _).trans_lt ?_
        have hXm : (X m ^ Fintype.card F - X m : MvPolynomial (Fin n) F).degreeOf i = 0 := by
          have hmi : i ≠ m := ne_of_lt him
          exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le i _ _).trans
            (max_le (by rw [degreeOf_X_pow_of_ne _ hmi]) (by rw [degreeOf_X_of_ne hmi])))
        rw [hXm, zero_add]
        exact hd_prior m i him
      by_contra hdi
      exact hdeg_lt.not_ge (card_le_degreeOf_X_pow_card_sub_X_mul i hdi)
  exact fun i ↦ hstrong i.1 i rfl

private lemma restrictDegree_add_sum_mul_unique {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {r₁ r₂ : restrictDegree (Fin n) F (Fintype.card F - 1)}
    {h₁ h₂ : Fin n → MvPolynomial (Fin n) F}
    (hh₁ : ∀ i j : Fin n, j < i → (h₁ i).degreeOf j < Fintype.card F)
    (hh₂ : ∀ i j : Fin n, j < i → (h₂ i).degreeOf j < Fintype.card F)
    (heq : r₁.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h₁ i =
      r₂.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h₂ i) :
    r₁ = r₂ ∧ h₁ = h₂ := by
  have hr : r₁ = r₂ := by
    apply Subtype.ext
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero_restrictDegree (r₁.1 - r₂.1) (Submodule.sub_mem _ r₁.2 r₂.2)
      fun x ↦ ?_
    have hx := congrArg (eval x) heq
    simp only [map_add, map_sum, map_mul, map_sub, map_pow, eval_X, FiniteField.pow_card,
      sub_self, zero_mul, Finset.sum_const_zero, add_zero] at hx
    rw [map_sub, hx, sub_self]
  refine ⟨hr, funext fun i ↦ ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_mul_eq_zero (d := h₁ - h₂) (fun j k hkj ↦ ?_) ?_ i
  · exact (degreeOf_sub_le k _ _).trans_lt (max_lt (hh₁ j k hkj) (hh₂ j k hkj))
  · have hrval : r₁.1 = r₂.1 := congrArg Subtype.val hr
    rw [← hrval] at heq
    have hdiff := sub_eq_zero.mpr (add_left_cancel heq)
    simpa [mul_sub, Finset.sum_sub_distrib] using hdiff

/-- Canonical Euclidean decomposition and uniqueness: every `f : MvPolynomial (Fin n) F`
decomposes uniquely as `f = r.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h i` with
`r : restrictDegree (Fin n) F (Fintype.card F - 1)` and
`∀ i j : Fin n, j < i → (h i).degreeOf j < Fintype.card F`. -/
theorem existsUnique_restrictDegree_add_sum_mul {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin n) F) :
    ∃! p : restrictDegree (Fin n) F (Fintype.card F - 1) ×
        {h : Fin n → MvPolynomial (Fin n) F //
          ∀ i j : Fin n, j < i → (h i).degreeOf j < Fintype.card F},
      f = p.1.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * p.2.1 i := by
  obtain ⟨r, h, hf, hr_lt, _, hh_prior, _, _, _⟩ := exists_partial_reduce_fin n le_rfl f
  have hr_mem : r ∈ restrictDegree (Fin n) F (Fintype.card F - 1) :=
    (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun i ↦ Nat.le_sub_one_of_lt (hr_lt i (Fin.isLt i))
  refine ⟨(⟨r, hr_mem⟩, ⟨h, hh_prior⟩), hf, fun ⟨r', ⟨h', hh'⟩⟩ hf' ↦ ?_⟩
  obtain ⟨hr_eq, hh_eq⟩ := restrictDegree_add_sum_mul_unique (r₁ := r') (r₂ := ⟨r, hr_mem⟩)
    hh' hh_prior (hf'.symm.trans hf)
  exact Prod.ext hr_eq (Subtype.ext hh_eq)

/-- In the canonical Euclidean decomposition of `f ∈ restrictDegree (Fin n) F d`, every summand
`(X i ^ Fintype.card F - X i) * h i` also belongs to `restrictDegree (Fin n) F d`. -/
theorem mul_mem_restrictDegree_of_eq_add_sum_mul {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin n) F} (hf : f ∈ restrictDegree (Fin n) F d)
    {r : restrictDegree (Fin n) F (Fintype.card F - 1)}
    {h : Fin n → MvPolynomial (Fin n) F}
    (hh : ∀ i j : Fin n, j < i → (h i).degreeOf j < Fintype.card F)
    (hsum : f = r.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h i) (i : Fin n) :
    (X i ^ Fintype.card F - X i) * h i ∈ restrictDegree (Fin n) F d := by
  obtain ⟨r₀, h₀, hf₀, hr₀_lt, _, hh₀_prior, hh₀_deg, _, _⟩ :=
    exists_partial_reduce_fin n le_rfl f
  have hr₀_mem : r₀ ∈ restrictDegree (Fin n) F (Fintype.card F - 1) :=
    (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun j ↦
      Nat.le_sub_one_of_lt (hr₀_lt j (Fin.isLt j))
  obtain ⟨_, hh_eq⟩ := restrictDegree_add_sum_mul_unique (r₁ := r) (r₂ := ⟨r₀, hr₀_mem⟩)
    hh hh₀_prior (hsum.symm.trans hf₀)
  rw [hh_eq, mem_restrictDegree_iff_degreeOf_le]
  exact fun j ↦ (hh₀_deg i j).trans ((mem_restrictDegree_iff_degreeOf_le _ _).mp hf j)

/-- If `f` already lies in `restrictDegree (Fin n) F (Fintype.card F - 1)`, then its canonical
Euclidean remainder equals `f` and every quotient `h i` vanishes. -/
theorem eq_zero_of_mem_restrictDegree_eq_add_sum_mul {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin n) F} (hf : f ∈ restrictDegree (Fin n) F (Fintype.card F - 1))
    {r : restrictDegree (Fin n) F (Fintype.card F - 1)}
    {h : Fin n → MvPolynomial (Fin n) F}
    (hh : ∀ i j : Fin n, j < i → (h i).degreeOf j < Fintype.card F)
    (hsum : f = r.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h i) :
    r.1 = f ∧ ∀ i : Fin n, h i = 0 := by
  have h0 : ∀ i j : Fin n, j < i →
      ((0 : Fin n → MvPolynomial (Fin n) F) i).degreeOf j < Fintype.card F :=
    fun _ _ _ ↦ by simpa using Fintype.card_pos
  have hf0 : r.1 + ∑ i : Fin n, (X i ^ Fintype.card F - X i) * h i =
      (⟨f, hf⟩ : restrictDegree (Fin n) F (Fintype.card F - 1)).1 +
        ∑ i : Fin n, (X i ^ Fintype.card F - X i) * (0 : Fin n → MvPolynomial (Fin n) F) i := by
    simpa using hsum.symm
  obtain ⟨hr_eq, hh_eq⟩ := restrictDegree_add_sum_mul_unique hh h0 hf0
  exact ⟨congrArg Subtype.val hr_eq, fun i ↦ congrFun hh_eq i⟩

/-- A polynomial in `MvPolynomial (Fin n) F` belongs to `zeroFunctionIdeal n F` if and only if
it vanishes at every point of `Fin n → F`. -/
theorem mem_zeroFunctionIdeal_iff_forall_eval_eq_zero {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin n) F) :
    f ∈ zeroFunctionIdeal n F ↔ ∀ x : Fin n → F, eval x f = 0 := by
  refine ⟨eval_eq_zero_of_mem_zeroFunctionIdeal, fun heval ↦ ?_⟩
  obtain ⟨⟨r, h⟩, hf, _⟩ := existsUnique_restrictDegree_add_sum_mul f
  have hr0 : r.1 = 0 := by
    refine eq_zero_of_eval_eq_zero_restrictDegree r.1 r.2 fun x ↦ ?_
    have hx := heval x
    rw [hf, map_add, map_sum] at hx
    simpa [FiniteField.pow_card] using hx
  rw [hf, hr0, zero_add]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))

end Papers.arxiv_2308_14580
