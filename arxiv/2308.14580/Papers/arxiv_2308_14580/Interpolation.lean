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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2308_14580.EuclideanReduction

import Mathlib.FieldTheory.Finite.Polynomial

/-!
# Lagrange Interpolation and CRT Equivalences (`arXiv:2308.14580`, Section 4)

Formalization of the Lagrange interpolation and Chinese Remainder Theorem foundations in
Section 4 (`\label{sec:multivar}`, lines 405–441) of *Distribution of the number of zeros of
polynomials over a finite field* (`arXiv:2308.14580`):

1. Compiling disproof of the literal erratum in `\label{lem:interpolation1}`
   (`not_exists_interpolation_fin_two_zmod_two`) and the repaired Lagrange interpolation
   decomposition (`eq_sum_lagrange_mul_liftCastSucc_add_sum_mul`).
2. Unique interpolation (`existsUnique_restrictDegree_evalLast_eq`), linear equivalences
   `restrictDegreeSuccEquivFun` and `restrictDegreeEvalEquiv`, evaluation surjectivity for
   `q - 1 ≤ d`, and the CRT ideal intersection (`quotientSpanXLastPowSubEquivPi`).

## Main declarations

- `Papers.arxiv_2308_14580.not_exists_interpolation_fin_two_zmod_two`,
  `Papers.arxiv_2308_14580.eq_sum_lagrange_mul_liftCastSucc_add_sum_mul`,
  `Papers.arxiv_2308_14580.eq_sum_lagrange_mul_liftCastSucc_of_mem_restrictDegree`
- `Papers.arxiv_2308_14580.existsUnique_restrictDegree_evalLast_eq`,
  `Papers.arxiv_2308_14580.restrictDegreeSuccEquivFun`,
  `Papers.arxiv_2308_14580.restrictDegreeSuccEquivFun_apply`,
  `Papers.arxiv_2308_14580.restrictDegreeSuccEquivFun_symm_apply`,
  `Papers.arxiv_2308_14580.evalLastAlgHom_restrictDegreeSuccEquivFun_symm`,
  `Papers.arxiv_2308_14580.eval_restrictDegreeSuccEquivFun_symm`,
  `Papers.arxiv_2308_14580.restrictDegreeEvalEquiv`,
  `Papers.arxiv_2308_14580.restrictDegreeEvalEquiv_apply`,
  `Papers.arxiv_2308_14580.eval_restrictDegreeEvalEquiv_symm`,
  `Papers.arxiv_2308_14580.surjective_eval_restrictDegree`
- `Papers.arxiv_2308_14580.pairwise_isCoprime_span_X_last_sub_C`,
  `Papers.arxiv_2308_14580.iInf_span_X_last_sub_C_eq`,
  `Papers.arxiv_2308_14580.ker_evalLastAlgHom`,
  `Papers.arxiv_2308_14580.sub_liftCastSucc_mem_span_X_last_sub_C_iff`,
  `Papers.arxiv_2308_14580.quotientSpanXLastPowSubEquivPi`,
  `Papers.arxiv_2308_14580.quotientSpanXLastPowSubEquivPi_mk_apply`,
  `Papers.arxiv_2308_14580.quotientSpanXLastPowSubEquivPi_symm_apply`

## Source correspondence

`Probability_distribution.tex` (Section 4, lines 405–441):
- `\label{eqn:Lpolynomial}`: `Lagrange.basis Finset.univ (id : F → F) a` via `toMvPolynomial`.
- `\label{lem:interpolation1}`, `\label{eqn:interpolation}`:
  `not_exists_interpolation_fin_two_zmod_two`, `eq_sum_lagrange_mul_liftCastSucc_add_sum_mul`.
- `\label{lem:interpolation2}`, `\label{eqn:congruence}`:
  `existsUnique_restrictDegree_evalLast_eq`, `restrictDegreeSuccEquivFun`,
  `restrictDegreeEvalEquiv`, `pairwise_isCoprime_span_X_last_sub_C`,
  `iInf_span_X_last_sub_C_eq`, `quotientSpanXLastPowSubEquivPi`.

## Formalization Notes

In `Probability_distribution.tex`, `\label{lem:interpolation1}`
(lines 411–417) claims every `f` decomposes as `∑ a, L_a(x_n) f(..., a) + ∑ i, (x_i^q - x_i) h_i`
where "`h_i` is not a multiple of `(x_j^q - x_j)` for `j < i`". Literally stated, this is false
for `f = 0` over `ZMod 2` in `2` variables (`not_exists_interpolation_fin_two_zmod_two`), as
`(x_0^2 - x_0) h_0 + (x_1^2 - x_1) h_1 = 0` forces `(x_0^2 - x_0) ∣ h_1` (and `0` is a multiple).
Line 424 also has slips `x_i^p - x_i` (for `x_i^q - x_i`) and "`h_i` divides `x_j^q - x_j`" (for
"`x_j^q - x_j` divides `h_i`"). The sharp condition (`existsUnique_restrictDegree_add_sum_mul`) is
`(h i).degreeOf j < q` for `j < i`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MvPolynomial

/-! ### 1. Compiling erratum disproof and repaired `\label{lem:interpolation1}` -/

/-- Compiling disproof of the non-divisibility condition for multivariate Lagrange remainder
terms: over `ZMod 2` in `2` variables, there is no family
`h : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)` satisfying
`0 = ∑ a : ZMod 2, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last 1) *
liftCastSuccAlgHom (evalLastAlgHom a 0) + ∑ i : Fin 2, (X i ^ Fintype.card (ZMod 2) - X i) * h i`
together with `∀ i j, j < i → ¬ (X j ^ Fintype.card (ZMod 2) - X j ∣ h i)`, since
`(X 0 ^ 2 - X 0) * h 0 + (X 1 ^ 2 - X 1) * h 1 = 0` forces `X 0 ^ 2 - X 0 ∣ h 1`. -/
theorem not_exists_interpolation_fin_two_zmod_two :
    ¬ ∃ h : Fin 2 → MvPolynomial (Fin 2) (ZMod 2),
      ((0 : MvPolynomial (Fin 2) (ZMod 2)) =
          ∑ a : ZMod 2, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last 1) *
            liftCastSuccAlgHom (evalLastAlgHom a 0) +
          ∑ i : Fin 2, (X i ^ Fintype.card (ZMod 2) - X i) * h i) ∧
        (∀ i j : Fin 2, j < i → ¬ (X j ^ Fintype.card (ZMod 2) - X j ∣ h i)) := by
  rintro ⟨h, heq, hndvd⟩
  simp only [map_zero, mul_zero, Finset.sum_const_zero, zero_add, ZMod.card, Fin.sum_univ_two,
    Fin.isValue] at heq
  have h01 : (X 0 ^ 2 - X 0) * h 0 + (X 1 ^ 2 - X 1) * h 1 = 0 := heq.symm
  let e := finSuccEquiv (ZMod 2) 1
  let c : MvPolynomial (Fin 1) (ZMod 2) := X 0 ^ 2 - X 0
  let p₀ : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) := e (h 0)
  let p₁ : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) := e (h 1)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 1) (ZMod 2) ↦
      p.coeff (Finsupp.single 0 2)) hc0
    have h12 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 2 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    dsimp [c] at hcoeff
    rw [X_pow_eq_monomial, X, coeff_monomial, coeff_monomial] at hcoeff
    simp [h12] at hcoeff
  have hX0 : e (X (0 : Fin 2)) = Polynomial.X := finSuccEquiv_X_zero
  have hX1 : e (X (1 : Fin 2)) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have heq_poly : (Polynomial.X ^ 2 - Polynomial.X) * p₀ + Polynomial.C c * p₁ = 0 := by
    have hmap := congrArg e h01
    simp only [map_add, map_mul, map_sub, map_pow, hX0, hX1, map_zero] at hmap
    simpa [p₀, p₁, c] using hmap
  have hp₁_eval (z : MvPolynomial (Fin 1) (ZMod 2)) (hz : z ^ 2 - z = 0) : p₁.eval z = 0 := by
    have hev := congrArg (Polynomial.eval z) heq_poly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, hz, zero_mul, zero_add] at hev
    exact (mul_eq_zero.mp hev).resolve_left hc_ne
  obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr (hp₁_eval 0 (by simp))
  have hq₀_one : q₀.eval 1 = 0 := by
    have h1 := congrArg (Polynomial.eval (1 : MvPolynomial (Fin 1) (ZMod 2))) hq₀
    simp only [hp₁_eval 1 (by simp), Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_zero, one_mul] at h1
    exact h1.symm
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hq₀_one
  have hp₁_dvd : (Polynomial.X ^ 2 - Polynomial.X) ∣ p₁ := by
    refine ⟨q, ?_⟩
    rw [hq₀, hq]; simp only [Polynomial.C_0, sub_zero, Polynomial.C_1]; ring
  have hdvd : X (0 : Fin 2) ^ Fintype.card (ZMod 2) - X 0 ∣ h 1 := by
    obtain ⟨u, hu⟩ := hp₁_dvd
    refine ⟨e.symm u, ?_⟩
    apply_fun e.symm at hu
    simp only [p₁, map_mul, AlgEquiv.symm_apply_apply] at hu
    have hsub : e.symm (Polynomial.X ^ 2 - Polynomial.X) = X (0 : Fin 2) ^ 2 - X 0 := by
      rw [← hX0, ← map_pow, ← map_sub, AlgEquiv.symm_apply_apply]
    rw [hsub] at hu; simpa [ZMod.card] using hu
  exact hndvd 1 0 (by decide) hdvd

private lemma eval_lagrange_last_mul_liftCastSucc {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (g : F → MvPolynomial (Fin n) F)
    (x : Fin (n + 1) → F) :
    eval x (∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
        liftCastSuccAlgHom (g a)) =
      eval (Fin.init x) (g (x (Fin.last n))) := by
  simp only [map_sum, map_mul, eval_toMvPolynomial, eval_liftCastSuccAlgHom]
  rw [Finset.sum_eq_single (x (Fin.last n))]
  · have hself : (Lagrange.basis Finset.univ (id : F → F) (x (Fin.last n))).eval
        (x (Fin.last n)) = 1 :=
      Lagrange.eval_basis_self Function.injective_id.injOn (Finset.mem_univ _)
    rw [hself, one_mul]
  · intro a _ ha
    have hne : (Lagrange.basis Finset.univ (id : F → F) a).eval (x (Fin.last n)) = 0 :=
      Lagrange.eval_basis_of_ne (v := (id : F → F)) ha (Finset.mem_univ _)
    rw [hne, zero_mul]
  · exact fun hx ↦ absurd (Finset.mem_univ _) hx

private lemma evalLastAlgHom_lagrange_last_mul_liftCastSucc {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (g : F → MvPolynomial (Fin n) F) (b : F) :
    evalLastAlgHom b
        (∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
          liftCastSuccAlgHom (g a)) =
      g b := by
  simp only [map_sum, map_mul, evalLastAlgHom_toMvPolynomial_last,
    evalLastAlgHom_liftCastSuccAlgHom]
  rw [Finset.sum_eq_single b]
  · have hself : (Lagrange.basis Finset.univ (id : F → F) b).eval b = 1 :=
      Lagrange.eval_basis_self Function.injective_id.injOn (Finset.mem_univ b)
    rw [hself, map_one, one_mul]
  · intro a _ hab
    have hne : (Lagrange.basis Finset.univ (id : F → F) a).eval b = 0 :=
      Lagrange.eval_basis_of_ne (v := (id : F → F)) hab (Finset.mem_univ b)
    rw [hne, map_zero, zero_mul]
  · exact fun hb ↦ absurd (Finset.mem_univ b) hb

private lemma lagrange_last_mul_liftCastSucc_mem_restrictDegree {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hd : Fintype.card F - 1 ≤ d)
    (g : F → MvPolynomial (Fin n) F) (hg : ∀ a : F, g a ∈ restrictDegree (Fin n) F d) :
    (∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
        liftCastSuccAlgHom (g a)) ∈ restrictDegree (Fin (n + 1)) F d := by
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro j
  refine (degreeOf_mul_le j _ _).trans ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hdeg1 : ((Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n)).degreeOf
        (Fin.last n) ≤ Fintype.card F - 1 := by
      refine (degreeOf_toMvPolynomial_le _ _).trans ?_
      simpa using (Lagrange.natDegree_basis (s := (Finset.univ : Finset F))
        Function.injective_id.injOn (Finset.mem_univ a)).le
    rw [degreeOf_liftCastSuccAlgHom_last, add_zero]
    exact hdeg1.trans hd
  · have hdeg1 : ((Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n)).degreeOf
        i.castSucc = 0 :=
      degreeOf_toMvPolynomial_of_ne _ (Fin.castSucc_ne_last i)
    rw [hdeg1, zero_add, degreeOf_liftCastSuccAlgHom_castSucc]
    exact (mem_restrictDegree_iff_degreeOf_le _ _).mp (hg a) i

/-- Multivariate Lagrange interpolation decomposition with Euclidean remainder terms: every
polynomial `f : MvPolynomial (Fin (n + 1)) F` decomposes as
`∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
liftCastSuccAlgHom (evalLastAlgHom a f) + ∑ i : Fin (n + 1), (X i ^ Fintype.card F - X i) * h i`
for some `h` with `(h i).degreeOf j < Fintype.card F` whenever `j < i`. -/
theorem eq_sum_lagrange_mul_liftCastSucc_add_sum_mul {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (f : MvPolynomial (Fin (n + 1)) F) :
    ∃ h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F,
      (∀ i j : Fin (n + 1), j < i → (h i).degreeOf j < Fintype.card F) ∧
      f = ∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
            liftCastSuccAlgHom (evalLastAlgHom a f) +
          ∑ i : Fin (n + 1), (X i ^ Fintype.card F - X i) * h i := by
  let L : MvPolynomial (Fin (n + 1)) F :=
    ∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
      liftCastSuccAlgHom (evalLastAlgHom a f)
  obtain ⟨⟨r, h⟩, hdiff, _⟩ := existsUnique_restrictDegree_add_sum_mul (f - L)
  have hr0 : r.1 = 0 := by
    refine eq_zero_of_eval_eq_zero_restrictDegree r.1 r.2 fun x ↦ ?_
    have hevL : eval x L = eval x f := by
      rw [eval_lagrange_last_mul_liftCastSucc, eval_evalLastAlgHom, Fin.snoc_init_self]
    have hx := congrArg (eval x) hdiff
    rw [map_sub, hevL, sub_self, map_add, map_sum] at hx
    simpa [FiniteField.pow_card] using hx.symm
  refine ⟨h.1, h.2, ?_⟩
  rw [hr0, zero_add] at hdiff
  exact eq_add_of_sub_eq' hdiff

/-- If `f ∈ restrictDegree (Fin (n + 1)) F (Fintype.card F - 1)`, then `f` equals its Lagrange
interpolation expansion in the last variable without remainder terms. -/
theorem eq_sum_lagrange_mul_liftCastSucc_of_mem_restrictDegree {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {f : MvPolynomial (Fin (n + 1)) F}
    (hf : f ∈ restrictDegree (Fin (n + 1)) F (Fintype.card F - 1)) :
    f = ∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
      liftCastSuccAlgHom (evalLastAlgHom a f) := by
  let L : MvPolynomial (Fin (n + 1)) F :=
    ∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
      liftCastSuccAlgHom (evalLastAlgHom a f)
  have hL : L ∈ restrictDegree (Fin (n + 1)) F (Fintype.card F - 1) :=
    lagrange_last_mul_liftCastSucc_mem_restrictDegree le_rfl _ fun a ↦
      evalLastAlgHom_mem_restrictDegree hf a
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_restrictDegree (f - L) (Submodule.sub_mem _ hf hL) fun x ↦ ?_
  rw [map_sub, eval_lagrange_last_mul_liftCastSucc, eval_evalLastAlgHom, Fin.snoc_init_self,
    sub_self]

/-! ### 2. Unique interpolation, linear equivalences, and CRT -/

/-- Bundled `F`-linear equivalence identifying
`MvPolynomial.restrictDegree (Fin (n + 1)) F (Fintype.card F - 1)` with functions
`F → MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)` via `evalLastAlgHom` and
Lagrange interpolation in `X (Fin.last n)`. -/
def restrictDegreeSuccEquivFun (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    restrictDegree (Fin (n + 1)) F (Fintype.card F - 1) ≃ₗ[F]
      (F → restrictDegree (Fin n) F (Fintype.card F - 1)) where
  toFun f a := ⟨evalLastAlgHom a f.1, evalLastAlgHom_mem_restrictDegree f.2 a⟩
  invFun g := by
    classical
    exact
      ⟨∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
          liftCastSuccAlgHom (g a).1,
        lagrange_last_mul_liftCastSucc_mem_restrictDegree le_rfl (fun a ↦ (g a).1) fun a ↦ (g a).2⟩
  map_add' _ _ := by ext a : 2; simp
  map_smul' _ _ := by ext a : 2; simp
  left_inv f := by
    classical exact Subtype.ext (eq_sum_lagrange_mul_liftCastSucc_of_mem_restrictDegree f.2).symm
  right_inv g := by
    classical ext b : 2; exact evalLastAlgHom_lagrange_last_mul_liftCastSucc (fun a ↦ (g a).1) b

@[simp]
theorem restrictDegreeSuccEquivFun_apply {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (f : restrictDegree (Fin (n + 1)) F (Fintype.card F - 1)) (a : F) :
    (restrictDegreeSuccEquivFun n F f a : MvPolynomial (Fin n) F) = evalLastAlgHom a f.1 :=
  (rfl)

/-- Specializing `(restrictDegreeSuccEquivFun n F).symm g` at `a` in the last variable recovers
`(g a).1`. -/
theorem evalLastAlgHom_restrictDegreeSuccEquivFun_symm {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : F → restrictDegree (Fin n) F (Fintype.card F - 1)) (a : F) :
    evalLastAlgHom a ((restrictDegreeSuccEquivFun n F).symm g : MvPolynomial (Fin (n + 1)) F) =
      (g a).1 :=
  congrArg Subtype.val (congrFun ((restrictDegreeSuccEquivFun n F).apply_symm_apply g) a)

@[simp]
theorem restrictDegreeSuccEquivFun_symm_apply {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (g : F → restrictDegree (Fin n) F (Fintype.card F - 1)) :
    ((restrictDegreeSuccEquivFun n F).symm g : MvPolynomial (Fin (n + 1)) F) =
      ∑ a : F, (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
        liftCastSuccAlgHom (g a).1 := by
  conv_lhs =>
    rw [eq_sum_lagrange_mul_liftCastSucc_of_mem_restrictDegree
      ((restrictDegreeSuccEquivFun n F).symm g).2]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [evalLastAlgHom_restrictDegreeSuccEquivFun_symm]

/-- Evaluating `(restrictDegreeSuccEquivFun n F).symm g` at `x : Fin (n + 1) → F` gives
`eval (Fin.init x) (g (x (Fin.last n))).1`. -/
theorem eval_restrictDegreeSuccEquivFun_symm {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : F → restrictDegree (Fin n) F (Fintype.card F - 1)) (x : Fin (n + 1) → F) :
    eval x ((restrictDegreeSuccEquivFun n F).symm g : MvPolynomial (Fin (n + 1)) F) =
      eval (Fin.init x) (g (x (Fin.last n))).1 := by
  conv_lhs => rw [← Fin.snoc_init_self x, ← eval_evalLastAlgHom]
  rw [evalLastAlgHom_restrictDegreeSuccEquivFun_symm]

/-- Unique last-variable interpolation: for any `F`-indexed family
`g : F → MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)`, there exists a unique
`f : MvPolynomial.restrictDegree (Fin (n + 1)) F (Fintype.card F - 1)` satisfying
`∀ a : F, evalLastAlgHom a f.1 = (g a).1`. -/
theorem existsUnique_restrictDegree_evalLast_eq {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : F → restrictDegree (Fin n) F (Fintype.card F - 1)) :
    ∃! f : restrictDegree (Fin (n + 1)) F (Fintype.card F - 1),
      ∀ a : F, evalLastAlgHom a f.1 = (g a).1 := by
  refine ⟨(restrictDegreeSuccEquivFun n F).symm g,
    evalLastAlgHom_restrictDegreeSuccEquivFun_symm g, fun f₁ hf₁ ↦ ?_⟩
  have h1 : restrictDegreeSuccEquivFun n F f₁ = g := by ext a : 2; exact hf₁ a
  exact h1 ▸ (restrictDegreeSuccEquivFun n F).symm_apply_apply f₁ |>.symm

/-- Global `F`-linear equivalence identifying
`MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)` with all functions
`(Fin n → F) → F` via evaluation. -/
def restrictDegreeEvalEquiv (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    restrictDegree (Fin n) F (Fintype.card F - 1) ≃ₗ[F] ((Fin n → F) → F) :=
  LinearEquiv.ofBijective
    ((evalₗ F (Fin n)).comp (restrictDegree (Fin n) F (Fintype.card F - 1)).subtype)
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf
        exact Subtype.ext (eq_zero_of_eval_eq_zero_restrictDegree f.1 f.2 fun x ↦ congrFun hf x),
     by rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
        exact map_restrict_dom_evalₗ F (Fin n)⟩

@[simp]
theorem restrictDegreeEvalEquiv_apply {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (f : restrictDegree (Fin n) F (Fintype.card F - 1)) (x : Fin n → F) :
    restrictDegreeEvalEquiv n F f x = eval x f.1 :=
  (rfl)

@[simp]
theorem eval_restrictDegreeEvalEquiv_symm {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (φ : (Fin n → F) → F) (x : Fin n → F) :
    eval x ((restrictDegreeEvalEquiv n F).symm φ : MvPolynomial (Fin n) F) = φ x :=
  congrFun ((restrictDegreeEvalEquiv n F).apply_symm_apply φ) x

/-- Point evaluation from `MvPolynomial.restrictDegree (Fin n) F d` to `(Fin n → F) → F` is
surjective whenever `Fintype.card F - 1 ≤ d`. -/
theorem surjective_eval_restrictDegree {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : Fintype.card F - 1 ≤ d) :
    Function.Surjective
      fun f : restrictDegree (Fin n) F d ↦ fun x : Fin n → F ↦ eval x f.1 := fun φ ↦
  ⟨⟨((restrictDegreeEvalEquiv n F).symm φ).1, (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun j ↦
      ((mem_restrictDegree_iff_degreeOf_le _ _).mp
        ((restrictDegreeEvalEquiv n F).symm φ).2 j).trans hd⟩,
    funext (eval_restrictDegreeEvalEquiv_symm φ)⟩

/-- The principal ideals `(X (Fin.last n) - C a)` for `a : F` are pairwise coprime in
`MvPolynomial (Fin (n + 1)) F`. -/
theorem pairwise_isCoprime_span_X_last_sub_C (n : ℕ) (F : Type*) [Field F] :
    Pairwise (Function.onFun IsCoprime
      fun a : F ↦ Ideal.span ({X (Fin.last n) - C a} : Set (MvPolynomial (Fin (n + 1)) F))) := by
  intro a b hab
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨C (b - a)⁻¹ * (X (Fin.last n) - C a),
     Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)),
     -(C (b - a)⁻¹ * (X (Fin.last n) - C b)),
     neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc C (b - a)⁻¹ * (X (Fin.last n) - C a) + -(C (b - a)⁻¹ * (X (Fin.last n) - C b))
      = C ((b - a)⁻¹ * (b - a)) := by rw [map_mul, map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

/-- Chinese Remainder Theorem ideal intersection in the last variable:
`⨅ a : F, Ideal.span {X (Fin.last n) - C a} =
Ideal.span {X (Fin.last n) ^ Fintype.card F - X (Fin.last n)}`. -/
theorem iInf_span_X_last_sub_C_eq (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (⨅ a : F, Ideal.span ({X (Fin.last n) - C a} : Set (MvPolynomial (Fin (n + 1)) F))) =
      Ideal.span {X (Fin.last n) ^ Fintype.card F - X (Fin.last n)} := by
  have hsplit : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      ← Finset.card_def, Finset.card_univ, Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
  have hmonic : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).Monic :=
    Polynomial.monic_X_pow_sub (by simpa using Fintype.one_lt_card (α := F))
  have hprod_poly : (∏ a : F, (Polynomial.X - Polynomial.C a)) =
      Polynomial.X ^ Fintype.card F - Polynomial.X := by
    have h := (hsplit.eq_prod_roots_of_monic hmonic).symm
    rwa [FiniteField.roots_X_pow_card_sub_X, ← Finset.prod_eq_multiset_prod] at h
  have hprod_mv : (∏ a : F, (X (Fin.last n) - C a : MvPolynomial (Fin (n + 1)) F)) =
      X (Fin.last n) ^ Fintype.card F - X (Fin.last n) := by
    simpa using congrArg (Polynomial.toMvPolynomial (Fin.last n)) hprod_poly
  have hiInf :
      (⨅ a : F, Ideal.span ({X (Fin.last n) - C a} : Set (MvPolynomial (Fin (n + 1)) F))) =
        ∏ a : F, Ideal.span ({X (Fin.last n) - C a} : Set (MvPolynomial (Fin (n + 1)) F)) := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      ((pairwise_isCoprime_span_X_last_sub_C n F).set_pairwise (Finset.univ : Finset F))).symm
  rw [hiInf, Ideal.prod_span_singleton, hprod_mv]

/-- The kernel of `evalLastAlgHom a` is the principal ideal `(X (Fin.last n) - C a)`. -/
theorem ker_evalLastAlgHom (n : ℕ) {R : Type*} [CommRing R] (a : R) :
    RingHom.ker (evalLastAlgHom (n := n) a).toRingHom = Ideal.span {X (Fin.last n) - C a} := by
  let q :=
    Ideal.Quotient.mk (Ideal.span ({X (Fin.last n) - C a} : Set (MvPolynomial (Fin (n + 1)) R)))
  have hrel : q (X (Fin.last n)) = q (C a) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hcomp :
      (q.comp (liftCastSuccAlgHom (n := n)).toRingHom).comp (evalLastAlgHom (n := n) a).toRingHom =
        q := by
    refine ringHom_ext (fun r ↦ by simp) fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hrel]
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hf0 : evalLastAlgHom a f = 0 := RingHom.mem_ker.mp hf
    have hq0 := RingHom.congr_fun hcomp f
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf0, map_zero] at hq0
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0.symm
  · rintro _ rfl; simp [RingHom.mem_ker]

/-- Congruence modulo `X (Fin.last n) - C a` against a lifted polynomial `p` is equivalent to
evaluating the last variable at `a` to `p`. -/
theorem sub_liftCastSucc_mem_span_X_last_sub_C_iff {n : ℕ} {R : Type*} [CommRing R] (a : R)
    (f : MvPolynomial (Fin (n + 1)) R) (p : MvPolynomial (Fin n) R) :
    f - liftCastSuccAlgHom p ∈ Ideal.span ({X (Fin.last n) - C a} : Set _) ↔
      evalLastAlgHom a f = p := by
  rw [← ker_evalLastAlgHom, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_sub, evalLastAlgHom_liftCastSuccAlgHom, sub_eq_zero]

/-- Chinese Remainder Theorem ring isomorphism modulo
`X (Fin.last n) ^ Fintype.card F - X (Fin.last n)`. -/
def quotientSpanXLastPowSubEquivPi (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (MvPolynomial (Fin (n + 1)) F ⧸
        Ideal.span ({X (Fin.last n) ^ Fintype.card F - X (Fin.last n)} :
          Set (MvPolynomial (Fin (n + 1)) F))) ≃+*
      (F → MvPolynomial (Fin n) F) :=
  (Ideal.quotEquivOfEq (iInf_span_X_last_sub_C_eq n F).symm).trans
    ((Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_span_X_last_sub_C n F)).trans
      (RingEquiv.piCongrRight fun a ↦
        (Ideal.quotEquivOfEq (ker_evalLastAlgHom n a).symm).trans
          ((evalLastAlgHom a).toRingHom.quotientKerEquivOfSurjective fun p ↦
            ⟨liftCastSuccAlgHom p, by simp⟩)))

@[simp]
theorem quotientSpanXLastPowSubEquivPi_mk_apply {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin (n + 1)) F) (a : F) :
    quotientSpanXLastPowSubEquivPi n F (Ideal.Quotient.mk _ f) a = evalLastAlgHom a f :=
  (rfl)

@[simp]
theorem quotientSpanXLastPowSubEquivPi_symm_apply {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (g : F → MvPolynomial (Fin n) F) :
    (quotientSpanXLastPowSubEquivPi n F).symm g =
      Ideal.Quotient.mk _ (∑ a : F,
        (Lagrange.basis Finset.univ id a).toMvPolynomial (Fin.last n) *
          liftCastSuccAlgHom (g a)) := by
  apply (quotientSpanXLastPowSubEquivPi n F).injective
  refine funext fun b ↦ ?_
  rw [RingEquiv.apply_symm_apply, quotientSpanXLastPowSubEquivPi_mk_apply,
    evalLastAlgHom_lagrange_last_mul_liftCastSucc]

end Papers.arxiv_2308_14580
