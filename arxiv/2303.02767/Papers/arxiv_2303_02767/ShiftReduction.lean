module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiongyan Wang, Xiao Yao, "Difference
   independence of the Euler gamma function", arXiv:2303.02767,
   https://arxiv.org/abs/2303.02767. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Defs
public import Papers.arxiv_2303_02767.AnalyticDomain
public import Papers.arxiv_2303_02767.MonomialOrder

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Vanishing Ideal, Shift Operator, and Euclidean Reduction

This module formalizes the difference-algebraic reduction step in the proof of difference
independence of the Euler gamma function `Γ` over `ℂ`:

1. **Vanishing ideal** (`vanishingIdeal`): the ideal `𝒮` of polynomials
   `P ∈ ℂ[X, Y_0, …, Y_{n-1}]` vanishing along `(s, Γ(s + a_0), …, Γ(s + a_{n-1}))` on
   `poleFreeSet a`, together with analytic continuation from nonempty open sets
   (`mem_vanishingIdeal_of_isOpen`) and non-membership of nonzero height-zero polynomials
   (`not_mem_vanishingIdeal_of_leadingMonomial_eq_zero`).
2. **Difference shift operator** (`gammaShiftOp`): the `ℂ`-algebra endomorphism `T` sending
   `X ↦ X + 1` and `Y_k ↦ (X + a_k) Y_k`, its compatibility with `evalGamma` via the `Γ`
   functional equation (`evalGamma_gammaShiftOp`), and invariance of `vanishingIdeal a`.
3. **Leading-term and Euclidean reduction**: explicit coefficient formula for `T(Q)` under
   `splitXEquiv`, preservation of `leadingMonomial`, formula and degree of
   `leadingPolyCoeff (gammaShiftOp a Q)`, existence of a lexicographically minimal nonzero
   element `Q ∈ vanishingIdeal a` of minimal leading-coefficient degree (`IsMinimalCounterexample`),
   and the divisibility relation `T(Q) = R(X) Q` with `R.natDegree = polyHeight Q`.
4. **Euclidean-division remainder witness**: an explicit witness showing that dividing the shifted
   leading coefficient by `leadingPolyCoeff Q` in `ℂ[X]` can produce a nonzero constant remainder
   of degree `0`.

## Main declarations
- `Papers.arxiv_2303_02767.vanishingIdeal`, `Papers.arxiv_2303_02767.mem_vanishingIdeal_iff`,
  `Papers.arxiv_2303_02767.mem_vanishingIdeal_of_isOpen`,
  `Papers.arxiv_2303_02767.not_mem_vanishingIdeal_of_leadingMonomial_eq_zero`,
  `Papers.arxiv_2303_02767.pos_polyHeight_of_mem_vanishingIdeal`.
- `Papers.arxiv_2303_02767.gammaShiftOp`, `Papers.arxiv_2303_02767.gammaShiftOp_X_zero`,
  `Papers.arxiv_2303_02767.gammaShiftOp_X_succ`, `Papers.arxiv_2303_02767.gammaShiftOp_C`,
  `Papers.arxiv_2303_02767.evalGamma_gammaShiftOp`,
  `Papers.arxiv_2303_02767.gammaShiftOp_mem_vanishingIdeal`.
- `Papers.arxiv_2303_02767.splitXEquiv_gammaShiftOp_coeff`,
  `Papers.arxiv_2303_02767.leadingMonomial_gammaShiftOp`,
  `Papers.arxiv_2303_02767.leadingPolyCoeff_gammaShiftOp`,
  `Papers.arxiv_2303_02767.natDegree_leadingPolyCoeff_gammaShiftOp`,
  `Papers.arxiv_2303_02767.IsMinimalCounterexample`,
  `Papers.arxiv_2303_02767.isMinimalCounterexample_iff`,
  `Papers.arxiv_2303_02767.exists_minimalCounterexample`,
  `Papers.arxiv_2303_02767.gammaShiftOp_eq_mul_of_minimal`.
- `Papers.arxiv_2303_02767.exists_shift_leadingPolyCoeff_mod_natDegree_zero`.

## Source correspondence
- `arXiv:2303.02767` (`main.tex`), Section 2: vanishing ideal `𝒮`, difference shift operator `T`
  (`eq-def-T`), minimal counterexample selection, and Euclidean reduction to `T(Q) = R(X) Q`
  (`eq-TQ`).

## Formalization Notes
- Section 2 (Euclidean remainder degree): when dividing the shifted leading coefficient by the
  leading coefficient `Ψ_j` in `ℂ[X]`, a nonzero remainder `U` need not satisfy `0 < deg U` (it
  may be a nonzero constant of degree `0`, as witnessed by
  `exists_shift_leadingPolyCoeff_mod_natDegree_zero`), though `U ≠ 0` still satisfies
  `deg U < deg Ψ_j`, which suffices for the minimality contradiction.
-/

public section

namespace Papers.arxiv_2303_02767

/-! ### Vanishing ideal along shifted `Γ` -/

/-- The ideal of polynomials in `ℂ[X, Y_0, …, Y_{n-1}]` whose evaluation along
`(s, Γ(s + a_0), …, Γ(s + a_{n-1}))` vanishes identically on `poleFreeSet a`. -/
noncomputable def vanishingIdeal {n : ℕ} (a : Fin n → ℂ) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) where
  carrier := {P | ∀ s ∈ poleFreeSet a, evalGamma a P s = 0}
  zero_mem' s _ := evalGamma_zero a s
  add_mem' {P Q} hP hQ s hs := by
    rw [evalGamma_add, hP s hs, hQ s hs, add_zero]
  smul_mem' c {P} hP s hs := by
    change evalGamma a (c * P) s = 0
    rw [evalGamma_mul, hP s hs, mul_zero]

/-- Membership characterization for `vanishingIdeal`. -/
lemma mem_vanishingIdeal_iff {n : ℕ} (a : Fin n → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ) :
    P ∈ vanishingIdeal a ↔ ∀ s ∈ poleFreeSet a, evalGamma a P s = 0 :=
  Iff.rfl

/-- If `evalGamma a P` vanishes on `U ∩ poleFreeSet a` for some nonempty open set `U ⊆ ℂ`, then
`P` belongs to `vanishingIdeal a`. -/
theorem mem_vanishingIdeal_of_isOpen {n : ℕ} (a : Fin n → ℂ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hvan : ∀ s ∈ U, s ∈ poleFreeSet a → evalGamma a P s = 0) :
    P ∈ vanishingIdeal a :=
  eqOn_zero_poleFreeSet_of_isOpen a P hU hne hvan

/-- A nonzero polynomial with `leadingMonomial Q = 0` cannot lie in `vanishingIdeal a`. -/
theorem not_mem_vanishingIdeal_of_leadingMonomial_eq_zero {n : ℕ} (a : Fin n → ℂ)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) (h0 : leadingMonomial Q = 0) :
    Q ∉ vanishingIdeal a := by
  classical
  intro hmem
  set Ψ : Polynomial ℂ := leadingPolyCoeff Q
  have hΨ : Ψ ≠ 0 := leadingPolyCoeff_ne_zero hQ
  have hsplit : splitXEquiv n Q = MvPolynomial.C Ψ :=
    eq_C_leadingPolyCoeff_of_leadingMonomial_eq_zero h0
  have hsub : poleFreeSet a ⊆ {s : ℂ | s ∈ Ψ.roots} := by
    intro s hs
    rw [Set.mem_ofPred_eq, Polynomial.mem_roots hΨ, Polynomial.IsRoot.def]
    have hev : evalGamma a Q s = 0 := (mem_vanishingIdeal_iff a Q).1 hmem s hs
    rw [evalGamma_def, eval_eq_eval_splitXEquiv, hsplit, MvPolynomial.map_C] at hev
    simpa using hev
  exact (infinite_poleFreeSet a) ((Multiset.finite_toSet Ψ.roots).subset hsub)

/-- Every nonzero polynomial in `vanishingIdeal a` has positive `polyHeight`. -/
theorem pos_polyHeight_of_mem_vanishingIdeal {n : ℕ} (a : Fin n → ℂ)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ_mem : Q ∈ vanishingIdeal a) (hQ_ne : Q ≠ 0) :
    0 < polyHeight Q := by
  have hlm_ne : leadingMonomial Q ≠ 0 :=
    fun h0 => not_mem_vanishingIdeal_of_leadingMonomial_eq_zero a hQ_ne h0 hQ_mem
  obtain ⟨k, hk⟩ := DFunLike.ne_iff.mp hlm_ne
  rw [polyHeight_def, monomialDeg_def]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero hk⟩

/-! ### Difference shift operator -/

/-- The `ℂ`-algebra endomorphism on `ℂ[X, Y_0, …, Y_{n-1}]` sending `X ↦ X + 1` and
`Y_k ↦ (X + a_k) Y_k`. -/
noncomputable def gammaShiftOp {n : ℕ} (a : Fin n → ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval
    (Fin.cons (MvPolynomial.X 0 + 1)
      (fun k : Fin n => (MvPolynomial.X 0 + MvPolynomial.C (a k)) * MvPolynomial.X k.succ))

/-- Action of `gammaShiftOp` on `X 0`. -/
@[simp]
lemma gammaShiftOp_X_zero {n : ℕ} (a : Fin n → ℂ) :
    gammaShiftOp a (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  simp [gammaShiftOp]

/-- Action of `gammaShiftOp` on `X k.succ`. -/
@[simp]
lemma gammaShiftOp_X_succ {n : ℕ} (a : Fin n → ℂ) (k : Fin n) :
    gammaShiftOp a (MvPolynomial.X k.succ) =
      (MvPolynomial.X 0 + MvPolynomial.C (a k)) * MvPolynomial.X k.succ := by
  simp [gammaShiftOp]

/-- Action of `gammaShiftOp` on constants `C c`. -/
lemma gammaShiftOp_C {n : ℕ} (a : Fin n → ℂ) (c : ℂ) :
    gammaShiftOp a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [gammaShiftOp]

/-- Evaluating `gammaShiftOp a Q` along `Γ` at `s ∈ poleFreeSet a` equals evaluating `Q` at
`s + 1`. -/
theorem evalGamma_gammaShiftOp {n : ℕ} (a : Fin n → ℂ) (Q : MvPolynomial (Fin (n + 1)) ℂ)
    {s : ℂ} (hs : s ∈ poleFreeSet a) :
    evalGamma a (gammaShiftOp a Q) s = evalGamma a Q (s + 1) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp
  | add P Q hP hQ =>
    simp [hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, evalGamma_mul, evalGamma_mul, hP]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [gammaShiftOp_X_zero, evalGamma_add, evalGamma_X_zero, evalGamma_X_zero, evalGamma_one]
    · simp only [gammaShiftOp_X_succ, evalGamma_mul, evalGamma_add, evalGamma_X_zero,
        evalGamma_C, evalGamma_X_succ]
      exact (gamma_add_one_of_mem_poleFreeSet hs k).symm

/-- The vanishing ideal `vanishingIdeal a` is invariant under `gammaShiftOp a`. -/
theorem gammaShiftOp_mem_vanishingIdeal {n : ℕ} (a : Fin n → ℂ)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ∈ vanishingIdeal a) :
    gammaShiftOp a Q ∈ vanishingIdeal a := by
  rw [mem_vanishingIdeal_iff] at hQ ⊢
  intro s hs
  rw [evalGamma_gammaShiftOp a Q hs]
  exact hQ (s + 1) (add_one_mem_poleFreeSet hs)

/-! ### Leading term and Euclidean reduction under `gammaShiftOp` -/

private noncomputable def polyShiftHom : Polynomial ℂ →+* Polynomial ℂ where
  toFun p := p.comp (Polynomial.X + 1)
  map_one' := Polynomial.one_comp
  map_mul' p q := Polynomial.mul_comp p q (Polynomial.X + 1)
  map_zero' := Polynomial.zero_comp
  map_add' _ _ := Polynomial.add_comp

private lemma polyShiftHom_eq_zero_iff (p : Polynomial ℂ) :
    polyShiftHom p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    have hcomp : (polyShiftHom p).comp (Polynomial.X - 1) = 0 := by
      rw [hp, Polynomial.zero_comp]
    change (p.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = 0 at hcomp
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      sub_add_cancel, Polynomial.comp_X] at hcomp
    exact hcomp
  · rintro rfl
    exact Polynomial.zero_comp

private lemma natDegree_polyShiftHom (p : Polynomial ℂ) :
    (polyShiftHom p).natDegree = p.natDegree := by
  change (p.comp (Polynomial.X + 1)).natDegree = p.natDegree
  rw [Polynomial.natDegree_comp, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]

private lemma monic_and_natDegree_prod_X_add_C {n : ℕ} (a : Fin n → ℂ) (i : Fin n →₀ ℕ) :
    (∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (i k)).Monic ∧
      (∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (i k)).natDegree = monomialDeg i := by
  classical
  have hfin : ∀ s : Finset (Fin n),
      (∏ k ∈ s, (Polynomial.X + Polynomial.C (a k)) ^ (i k)).Monic ∧
        (∏ k ∈ s, (Polynomial.X + Polynomial.C (a k)) ^ (i k)).natDegree = ∑ k ∈ s, i k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [Polynomial.monic_one]
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      have hk_monic : ((Polynomial.X + Polynomial.C (a k)) ^ (i k)).Monic :=
        (Polynomial.monic_X_add_C (a k)).pow (i k)
      have hk_deg : ((Polynomial.X + Polynomial.C (a k)) ^ (i k)).natDegree = i k := by
        rw [(Polynomial.monic_X_add_C (a k)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      refine ⟨hk_monic.mul ih.1, ?_⟩
      rw [Polynomial.natDegree_mul hk_monic.ne_zero ih.1.ne_zero, hk_deg, ih.2]
  rw [monomialDeg_def]
  exact hfin Finset.univ

/-- Coefficient formula for `splitXEquiv n (gammaShiftOp a Q)` at multi-index `i`. -/
theorem splitXEquiv_gammaShiftOp_coeff {n : ℕ} (a : Fin n → ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) (i : Fin n →₀ ℕ) :
    (splitXEquiv n (gammaShiftOp a Q)).coeff i =
      ((splitXEquiv n Q).coeff i).comp (Polynomial.X + 1) *
        ∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (i k) := by
  classical
  let F : MvPolynomial (Fin n) (Polynomial ℂ) →+* MvPolynomial (Fin n) (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp polyShiftHom)
      (fun k : Fin n => MvPolynomial.C (Polynomial.X + Polynomial.C (a k)) * MvPolynomial.X k)
  have hF_split : splitXEquiv n (gammaShiftOp a Q) = F (splitXEquiv n Q) := by
    let lhs : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) (Polynomial ℂ) :=
      (splitXEquiv n).toRingHom.comp (gammaShiftOp a).toRingHom
    let rhs : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) (Polynomial ℂ) :=
      F.comp (splitXEquiv n).toRingHom
    change lhs Q = rhs Q
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lhs, rhs, F, polyShiftHom]
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [lhs, rhs, F, polyShiftHom]
      · simp [lhs, rhs, F]
  have hF_coeff : ∀ P : MvPolynomial (Fin n) (Polynomial ℂ),
      (F P).coeff i = polyShiftHom (P.coeff i) *
        ∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (i k) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial u p =>
      have hmon : MvPolynomial.monomial u p =
          MvPolynomial.C p * ∏ k : Fin n, MvPolynomial.X k ^ (u k) := by
        rw [MvPolynomial.monomial_eq]
        congr 1
        exact Finsupp.prod_fintype u (fun k e => MvPolynomial.X k ^ e) (fun _ => pow_zero _)
      have hprodC :
          ((∏ k : Fin n, MvPolynomial.C (Polynomial.X + Polynomial.C (a k)) ^ (u k)) :
              MvPolynomial (Fin n) (Polynomial ℂ)) =
            MvPolynomial.C (∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (u k)) := by
        simp [map_prod]
      have hF_mon : F (MvPolynomial.monomial u p) =
          MvPolynomial.monomial u
            (polyShiftHom p * ∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (u k)) := by
        rw [hmon, map_mul, map_prod]
        simp only [F, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_pow,
          MvPolynomial.eval₂Hom_X', mul_pow]
        rw [Finset.prod_mul_distrib, hprodC, ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq]
        congr 1
        exact (Finsupp.prod_fintype u (fun k e => MvPolynomial.X k ^ e) (fun _ => pow_zero _)).symm
      rw [hF_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h
        rfl
      · simp
    | add P₁ P₂ h₁ h₂ =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, h₁, h₂]
  rw [hF_split]
  exact hF_coeff (splitXEquiv n Q)

/-- Applying `gammaShiftOp a` preserves `leadingMonomial`. -/
theorem leadingMonomial_gammaShiftOp {n : ℕ} (a : Fin n → ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    leadingMonomial (gammaShiftOp a Q) = leadingMonomial Q := by
  have hcoeff_iff : ∀ u : Fin n →₀ ℕ,
      (splitXEquiv n (gammaShiftOp a Q)).coeff u = 0 ↔ (splitXEquiv n Q).coeff u = 0 := by
    intro u
    rw [splitXEquiv_gammaShiftOp_coeff]
    have hprod_ne : (∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (u k)) ≠ 0 :=
      (monic_and_natDegree_prod_X_add_C a u).1.ne_zero
    rw [mul_eq_zero, or_iff_left hprod_ne]
    exact polyShiftHom_eq_zero_iff ((splitXEquiv n Q).coeff u)
  by_cases hQ : Q = 0
  · subst hQ
    simp
  · refine leadingMonomial_eq_of_coeff_top ?_ ?_
    · rw [ne_eq, hcoeff_iff, ← leadingPolyCoeff_def]
      exact leadingPolyCoeff_ne_zero hQ
    · intro u hu
      rw [hcoeff_iff]
      exact splitXEquiv_coeff_eq_zero_of_lexLt Q hu

/-- Formula for the leading polynomial coefficient of `gammaShiftOp a Q`. -/
theorem leadingPolyCoeff_gammaShiftOp {n : ℕ} (a : Fin n → ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    leadingPolyCoeff (gammaShiftOp a Q) =
      (leadingPolyCoeff Q).comp (Polynomial.X + 1) *
        ∏ k : Fin n, (Polynomial.X + Polynomial.C (a k)) ^ (leadingMonomial Q k) := by
  rw [leadingPolyCoeff_def, leadingMonomial_gammaShiftOp, splitXEquiv_gammaShiftOp_coeff,
    leadingPolyCoeff_def]

/-- For nonzero `Q`, applying `gammaShiftOp a` increases `natDegree` of `leadingPolyCoeff` by
`polyHeight Q`. -/
theorem natDegree_leadingPolyCoeff_gammaShiftOp {n : ℕ} (a : Fin n → ℂ)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    (leadingPolyCoeff (gammaShiftOp a Q)).natDegree =
      (leadingPolyCoeff Q).natDegree + polyHeight Q := by
  rw [leadingPolyCoeff_gammaShiftOp]
  have hΨ : leadingPolyCoeff Q ≠ 0 := leadingPolyCoeff_ne_zero hQ
  have hshift_ne : (leadingPolyCoeff Q).comp (Polynomial.X + 1) ≠ 0 :=
    mt (polyShiftHom_eq_zero_iff (leadingPolyCoeff Q)).1 hΨ
  have hprod := monic_and_natDegree_prod_X_add_C a (leadingMonomial Q)
  rw [Polynomial.natDegree_mul hshift_ne hprod.1.ne_zero]
  have hdeg_shift : ((leadingPolyCoeff Q).comp (Polynomial.X + 1)).natDegree =
      (leadingPolyCoeff Q).natDegree :=
    natDegree_polyShiftHom (leadingPolyCoeff Q)
  rw [hdeg_shift, hprod.2, polyHeight_def]

/-- A nonzero element `Q ∈ vanishingIdeal a` is minimal if it minimizes `leadingMonomial Q`
with respect to `lexLe` among all nonzero elements of `vanishingIdeal a`, and minimizes
`(leadingPolyCoeff Q).natDegree` among all nonzero elements of `vanishingIdeal a` with the same
leading monomial. -/
def IsMinimalCounterexample {n : ℕ} (a : Fin n → ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Q ∈ vanishingIdeal a ∧ Q ≠ 0 ∧
    (∀ P ∈ vanishingIdeal a, P ≠ 0 → lexLe (leadingMonomial Q) (leadingMonomial P)) ∧
    (∀ P ∈ vanishingIdeal a, P ≠ 0 → leadingMonomial P = leadingMonomial Q →
      (leadingPolyCoeff Q).natDegree ≤ (leadingPolyCoeff P).natDegree)

/-- Unfolding characterization of `IsMinimalCounterexample`. -/
theorem isMinimalCounterexample_iff {n : ℕ} (a : Fin n → ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    IsMinimalCounterexample a Q ↔
      Q ∈ vanishingIdeal a ∧ Q ≠ 0 ∧
        (∀ P ∈ vanishingIdeal a, P ≠ 0 → lexLe (leadingMonomial Q) (leadingMonomial P)) ∧
        (∀ P ∈ vanishingIdeal a, P ≠ 0 → leadingMonomial P = leadingMonomial Q →
          (leadingPolyCoeff Q).natDegree ≤ (leadingPolyCoeff P).natDegree) :=
  Iff.rfl

/-- If `vanishingIdeal a` contains a nonzero element, then it contains a minimal element in the
sense of `IsMinimalCounterexample`. -/
theorem exists_minimalCounterexample {n : ℕ} (a : Fin n → ℂ)
    (hne : ∃ P ∈ vanishingIdeal a, P ≠ 0) :
    ∃ Q, IsMinimalCounterexample a Q := by
  classical
  let M : Set (Fin n →₀ ℕ) :=
    {m | ∃ P ∈ vanishingIdeal a, P ≠ 0 ∧ leadingMonomial P = m}
  have hM_ne : M.Nonempty := by
    obtain ⟨P₀, hP₀_mem, hP₀_ne⟩ := hne
    exact ⟨leadingMonomial P₀, P₀, hP₀_mem, hP₀_ne, rfl⟩
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := exists_min_of_wellFounded_lexLt M hM_ne
  let D : Set ℕ :=
    {d | ∃ P ∈ vanishingIdeal a, P ≠ 0 ∧ leadingMonomial P = m₀ ∧
      (leadingPolyCoeff P).natDegree = d}
  have hD_ne : D.Nonempty := by
    obtain ⟨P₁, hP₁_mem, hP₁_ne, hP₁_lm⟩ := hm₀_mem
    exact ⟨(leadingPolyCoeff P₁).natDegree, P₁, hP₁_mem, hP₁_ne, hP₁_lm, rfl⟩
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := WellFounded.has_min Nat.lt_wfRel.wf D hD_ne
  obtain ⟨Q, hQ_mem, hQ_ne, hQ_lm, hQ_deg⟩ := hd₀_mem
  refine ⟨Q, hQ_mem, hQ_ne, ?_, ?_⟩
  · intro P hP_mem hP_ne
    rw [hQ_lm]
    rcases lexLe_total m₀ (leadingMonomial P) with hle | hle
    · exact hle
    · rcases (lexLe_def _ _).1 hle with hlt | heq
      · exact absurd hlt (hm₀_min (leadingMonomial P) ⟨P, hP_mem, hP_ne, rfl⟩)
      · exact heq ▸ lexLe_refl m₀
  · intro P hP_mem hP_ne hP_lm
    rw [hQ_deg]
    by_contra! hlt
    exact hd₀_min (leadingPolyCoeff P).natDegree
      ⟨P, hP_mem, hP_ne, hP_lm.trans hQ_lm, rfl⟩ hlt

/-- Euclidean reduction for a minimal element `Q ∈ vanishingIdeal a`: `gammaShiftOp a Q` is a
`ℂ[X]`-multiple `R(X) * Q` with `R.natDegree = polyHeight Q` (and hence `0 < R.natDegree`). -/
theorem gammaShiftOp_eq_mul_of_minimal {n : ℕ} {a : Fin n → ℂ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hmin : IsMinimalCounterexample a Q) :
    ∃ R : Polynomial ℂ,
      gammaShiftOp a Q = (splitXEquiv n).symm (MvPolynomial.C R) * Q ∧
        R.natDegree = polyHeight Q := by
  obtain ⟨hQ_mem, hQ_ne, hmin_lm, hmin_deg⟩ := hmin
  set j : Fin n →₀ ℕ := leadingMonomial Q
  set Ψ : Polynomial ℂ := leadingPolyCoeff Q
  set ΨHat : Polynomial ℂ := leadingPolyCoeff (gammaShiftOp a Q)
  have hΨ_ne : Ψ ≠ 0 := leadingPolyCoeff_ne_zero hQ_ne
  set R : Polynomial ℂ := ΨHat / Ψ
  set U : Polynomial ℂ := ΨHat % Ψ
  have hdiv : Ψ * R + U = ΨHat := EuclideanDomain.div_add_mod ΨHat Ψ
  let H : MvPolynomial (Fin (n + 1)) ℂ :=
    gammaShiftOp a Q - (splitXEquiv n).symm (MvPolynomial.C R) * Q
  have hH_mem : H ∈ vanishingIdeal a :=
    (vanishingIdeal a).sub_mem (gammaShiftOp_mem_vanishingIdeal a hQ_mem)
      ((vanishingIdeal a).mul_mem_left _ hQ_mem)
  have hH_coeff : ∀ i : Fin n →₀ ℕ,
      (splitXEquiv n H).coeff i =
        (splitXEquiv n (gammaShiftOp a Q)).coeff i - R * (splitXEquiv n Q).coeff i := by
    intro i
    simp only [H, map_sub, map_mul, AlgEquiv.apply_symm_apply, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
  have hH_coeff_j : (splitXEquiv n H).coeff j = U := by
    rw [hH_coeff j]
    have h1 : (splitXEquiv n (gammaShiftOp a Q)).coeff j = ΨHat := by
      change (splitXEquiv n (gammaShiftOp a Q)).coeff (leadingMonomial Q) = ΨHat
      rw [← leadingMonomial_gammaShiftOp a Q, ← leadingPolyCoeff_def]
    have h2 : (splitXEquiv n Q).coeff j = Ψ := (leadingPolyCoeff_def Q).symm
    rw [h1, h2]
    linear_combination -hdiv
  have hH_coeff_top : ∀ i : Fin n →₀ ℕ, lexLt j i → (splitXEquiv n H).coeff i = 0 := by
    intro i hi
    rw [hH_coeff i]
    have h1 : (splitXEquiv n (gammaShiftOp a Q)).coeff i = 0 :=
      splitXEquiv_coeff_eq_zero_of_lexLt (gammaShiftOp a Q)
        ((leadingMonomial_gammaShiftOp a Q).symm ▸ hi)
    have h2 : (splitXEquiv n Q).coeff i = 0 := splitXEquiv_coeff_eq_zero_of_lexLt Q hi
    rw [h1, h2, mul_zero, sub_zero]
  have hU_zero : U = 0 := by
    by_contra hU_ne
    have hdeg_lt : U.natDegree < Ψ.natDegree := by
      have hdeg := Polynomial.degree_mod_lt ΨHat hΨ_ne
      change U.degree < Ψ.degree at hdeg
      rw [Polynomial.degree_eq_natDegree hU_ne, Polynomial.degree_eq_natDegree hΨ_ne] at hdeg
      exact Nat.cast_lt.mp hdeg
    have hH_coeff_ne : (splitXEquiv n H).coeff j ≠ 0 := by
      rw [hH_coeff_j]
      exact hU_ne
    have hH_ne : H ≠ 0 := by
      intro h0
      rw [h0, map_zero, AddMonoidAlgebra.coeff_zero] at hH_coeff_ne
      exact hH_coeff_ne rfl
    have hH_lm : leadingMonomial H = j :=
      leadingMonomial_eq_of_coeff_top hH_coeff_ne hH_coeff_top
    have hH_lc : leadingPolyCoeff H = U := by
      rw [leadingPolyCoeff_def, hH_lm, hH_coeff_j]
    have hle := hmin_deg H hH_mem hH_ne hH_lm
    change Ψ.natDegree ≤ (leadingPolyCoeff H).natDegree at hle
    rw [hH_lc] at hle
    omega
  have hH_zero : H = 0 := by
    by_contra hH_ne
    have hH_lm_ne : leadingMonomial H ≠ j := by
      intro heq
      have hne := leadingPolyCoeff_ne_zero hH_ne
      rw [leadingPolyCoeff_def, heq, hH_coeff_j, hU_zero] at hne
      exact hne rfl
    have hnot_lt : ¬lexLt j (leadingMonomial H) := by
      intro hlt
      have hne := leadingPolyCoeff_ne_zero hH_ne
      rw [leadingPolyCoeff_def, hH_coeff_top (leadingMonomial H) hlt] at hne
      exact hne rfl
    have hlt_j : lexLt (leadingMonomial H) j := by
      rcases lexLt_trichotomy (leadingMonomial H) j with hlt | heq | hgt
      · exact hlt
      · exact absurd heq hH_lm_ne
      · exact absurd hgt hnot_lt
    exact not_lexLe_of_lexLt hlt_j (hmin_lm H hH_mem hH_ne)
  have hmul : gammaShiftOp a Q = (splitXEquiv n).symm (MvPolynomial.C R) * Q :=
    sub_eq_zero.mp hH_zero
  refine ⟨R, hmul, ?_⟩
  have hmul_poly : R * Ψ = ΨHat := by
    linear_combination hdiv - hU_zero
  have hΨHat_ne : ΨHat ≠ 0 := by
    change leadingPolyCoeff (gammaShiftOp a Q) ≠ 0
    rw [leadingPolyCoeff_gammaShiftOp]
    have hshift_ne : Ψ.comp (Polynomial.X + 1) ≠ 0 :=
      mt (polyShiftHom_eq_zero_iff Ψ).1 hΨ_ne
    exact mul_ne_zero hshift_ne (monic_and_natDegree_prod_X_add_C a j).1.ne_zero
  have hR_ne : R ≠ 0 := by
    intro hR0
    rw [hR0, zero_mul] at hmul_poly
    exact hΨHat_ne hmul_poly.symm
  have hdeg_eq : ΨHat.natDegree = R.natDegree + Ψ.natDegree := by
    rw [← hmul_poly, Polynomial.natDegree_mul hR_ne hΨ_ne]
  have hdeg_shift : ΨHat.natDegree = Ψ.natDegree + polyHeight Q :=
    natDegree_leadingPolyCoeff_gammaShiftOp a hQ_ne
  omega

/-! ### Section 2 Euclidean-division remainder witness -/

/-- Witness showing that when dividing `leadingPolyCoeff (gammaShiftOp a Q)` by
`leadingPolyCoeff Q` in `ℂ[X]` for a nonzero polynomial `Q` of positive height with
`a ∈ nonIntDiffSet 1`, the remainder `U` can be a nonzero constant of degree `0` (rather than
satisfying `0 < deg U`): for `a = ![0]` and `Q = (X + 1) Y_0`, one has `Ψ = X + 1`,
`ΨHat = (X + 2) X = (X + 1)^2 - 1`, and `U = -1`. -/
theorem exists_shift_leadingPolyCoeff_mod_natDegree_zero :
    ∃ (a : Fin 1 → ℂ) (Q : MvPolynomial (Fin 2) ℂ),
      a ∈ nonIntDiffSet 1 ∧ Q ≠ 0 ∧ 0 < polyHeight Q ∧
        leadingPolyCoeff (gammaShiftOp a Q) % leadingPolyCoeff Q ≠ 0 ∧
        (leadingPolyCoeff (gammaShiftOp a Q) % leadingPolyCoeff Q).natDegree = 0 ∧
        (leadingPolyCoeff (gammaShiftOp a Q) % leadingPolyCoeff Q).natDegree <
          (leadingPolyCoeff Q).natDegree := by
  let a : Fin 1 → ℂ := ![0]
  let Q : MvPolynomial (Fin 2) ℂ := (MvPolynomial.X 0 + 1) * MvPolynomial.X 1
  have ha : a ∈ nonIntDiffSet 1 := by
    rw [mem_nonIntDiffSet_iff]
    intro i j hij
    omega
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hQ_split : splitXEquiv 1 Q = MvPolynomial.C (Polynomial.X + 1) * MvPolynomial.X 0 := by
    simp only [Q, h1, map_mul, map_add, map_one, splitXEquiv_X_zero, splitXEquiv_X_succ]
  have hX1_ne : (Polynomial.X + 1 : Polynomial ℂ) ≠ 0 := by
    simpa only [Polynomial.C_1] using (Polynomial.monic_X_add_C (1 : ℂ)).ne_zero
  have hQ_coeff : (splitXEquiv 1 Q).coeff (Finsupp.single 0 1) = Polynomial.X + 1 := by
    rw [hQ_split, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
  have hQ_lm : leadingMonomial Q = Finsupp.single 0 1 := by
    refine leadingMonomial_eq_of_coeff_top (hQ_coeff.symm ▸ hX1_ne) fun u hu => ?_
    have hne : Finsupp.single (0 : Fin 1) 1 ≠ u := fun h => lexLt_irrefl u (h ▸ hu)
    rw [hQ_split, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right hne, mul_zero]
  have hQ_ne : Q ≠ 0 := fun h0 =>
    hX1_ne (by rw [← hQ_coeff, h0, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  have hQ_ht : 0 < polyHeight Q := by
    rw [polyHeight_def, hQ_lm, monomialDeg_single]
    exact Nat.zero_lt_one
  have hψ : leadingPolyCoeff Q = Polynomial.X + 1 := by
    rw [leadingPolyCoeff_def, hQ_lm, hQ_coeff]
  have hψHat : leadingPolyCoeff (gammaShiftOp a Q) = (Polynomial.X + 2) * Polynomial.X := by
    rw [leadingPolyCoeff_gammaShiftOp, hψ, hQ_lm]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      Fin.prod_univ_one, Finsupp.single_eq_same, pow_one, a, Matrix.cons_val_zero,
      map_zero, add_zero]
    ring
  have hmod : leadingPolyCoeff (gammaShiftOp a Q) % leadingPolyCoeff Q = -1 := by
    rw [hψHat, hψ]
    have hdecomp : (Polynomial.X + 2) * Polynomial.X =
        (Polynomial.X + 1) * (Polynomial.X + 1) + (-1 : Polynomial ℂ) := by ring
    have hdiv := EuclideanDomain.div_add_mod
      (((Polynomial.X + 2) * Polynomial.X : Polynomial ℂ)) (Polynomial.X + 1)
    have hlt := Polynomial.degree_mod_lt ((Polynomial.X + 2) * Polynomial.X) hX1_ne
    set q : Polynomial ℂ := ((Polynomial.X + 2) * Polynomial.X) / (Polynomial.X + 1)
    set r : Polynomial ℂ := ((Polynomial.X + 2) * Polynomial.X) % (Polynomial.X + 1)
    have hr_deg : r.natDegree = 0 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · rw [Polynomial.degree_eq_natDegree hr0, ← Polynomial.C_1,
          Polynomial.degree_X_add_C] at hlt
        have hnat : r.natDegree < 1 := Nat.cast_lt.mp hlt
        omega
    have hq_eq : q = Polynomial.X + 1 := by
      by_contra hq_ne
      have hd_ne : q - (Polynomial.X + 1) ≠ 0 := sub_ne_zero.mpr hq_ne
      have heq : (Polynomial.X + 1) * (q - (Polynomial.X + 1)) = (-1 : Polynomial ℂ) - r := by
        linear_combination hdiv - hdecomp
      have hdeg_lhs : ((Polynomial.X + 1) * (q - (Polynomial.X + 1))).natDegree =
          1 + (q - (Polynomial.X + 1)).natDegree := by
        rw [Polynomial.natDegree_mul hX1_ne hd_ne, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
      have hdeg_rhs : ((-1 : Polynomial ℂ) - r).natDegree ≤ 0 := by
        have hle := Polynomial.natDegree_sub_le (-1 : Polynomial ℂ) r
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_one, hr_deg] at hle
        exact hle
      rw [heq] at hdeg_lhs
      omega
    linear_combination hdiv - hdecomp - (Polynomial.X + 1) * hq_eq
  refine ⟨a, Q, ha, hQ_ne, hQ_ht, ?_, ?_, ?_⟩
  · rw [hmod]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [hmod, Polynomial.natDegree_neg, Polynomial.natDegree_one]
  · rw [hmod, Polynomial.natDegree_neg, Polynomial.natDegree_one, hψ, ← Polynomial.C_1,
      Polynomial.natDegree_X_add_C]
    exact Nat.zero_lt_one

end Papers.arxiv_2303_02767
end
