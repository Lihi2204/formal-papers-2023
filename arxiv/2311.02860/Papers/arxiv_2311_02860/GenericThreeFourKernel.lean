module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_02860.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Graded Quadratic Evaluation and the Specialized Four-Quadric Kernel in Three Variables

Shared graded evaluation maps and the explicit four-quadric specialization
`g = (xy, xz, yz, x^2 + y^2 + z^2)` in `k[x, y, z]` used to prove Theorem 9 of Section 2
(`main.tex` lines 171–174) of Ralf Fröberg, *Hilbert coefficients of quadratic algebras*
(`arXiv:2311.02860v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.02860».gradedQuadAevalMap`,
  `Papers.«arxiv-2311.02860».range_gradedQuadAevalMap_eq`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_pow_add_finrank_range_gradedQuadAevalMap`,
  `Papers.«arxiv-2311.02860».finrank_range_add_finrank_ker_gradedQuadAevalMap`: graded restriction
  of `MvPolynomial.aeval f` for `r` homogeneous quadratic forms in `n` variables and its
  kernel/image dimension identities.
* `Papers.«arxiv-2311.02860».three_multichoose_eq_choose`,
  `Papers.«arxiv-2311.02860».four_multichoose_eq_choose`,
  `Papers.«arxiv-2311.02860».six_mul_choose_add_three`,
  `Papers.«arxiv-2311.02860».choose_two_mul_add_two_eq`,
  `Papers.«arxiv-2311.02860».choose_two_mul_add_two_sub_three_four`: binomial identities for
  three-variable and four-variable Hilbert-function counts.
* `Papers.«arxiv-2311.02860».specialThreeFourQuadrics`,
  `Papers.«arxiv-2311.02860».specialThreeFourHom`,
  `Papers.«arxiv-2311.02860».specialThreeFourQuartic`,
  `Papers.«arxiv-2311.02860».ker_specialThreeFourHom`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_specialThreeFour_two_mul`: explicit specialization
  `g = ![X 0 * X 1, X 0 * X 2, X 1 * X 2, X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2]`, characteristic-free proof
  that `ker (aeval g) = Ideal.span {Y_0 Y_1 Y_2 Y_3 - Y_0^2 Y_1^2 - Y_0^2 Y_2^2 - Y_1^2 Y_2^2}`,
  and exact degree-`2s` Hilbert function `3s - 1` for `1 ≤ s`.

## Source correspondence

* `arXiv:2311.02860v1`, Section 2, Theorem 9 (lines 171–174): `gradedQuadAevalMap`,
  `specialThreeFourQuadrics`, `ker_specialThreeFourHom`,
  `quotientHilbertFun_specialThreeFour_two_mul`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Graded quadratic evaluation maps and binomial helper identities -/

section GradedQuadAeval

private lemma prod_pow_mem_ideal_pow {R : Type*} [CommRing R] {r : ℕ}
    (I : Ideal R) {f : Fin r → R} (hf : ∀ j, f j ∈ I) (α : Fin r →₀ ℕ) :
    ∏ j : Fin r, f j ^ α j ∈ I ^ (∑ j : Fin r, α j) := by
  have hgen : ∀ T : Finset (Fin r), ∏ j ∈ T, f j ^ α j ∈ I ^ (∑ j ∈ T, α j) := by
    intro T
    classical
    induction T using Finset.induction with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hf a) (α a)) ih
  exact hgen Finset.univ

private lemma exists_homogeneousComponent_two_mul_eq_aeval {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) :
    ∀ (s : ℕ) (z : MvPolynomial (Fin n) k), z ∈ Ideal.span (Set.range f) ^ s →
      ∃ p ∈ homogeneousSubmodule (Fin r) k s,
        homogeneousComponent (2 * s) z = MvPolynomial.aeval f p
  | 0, z, _ => by
    refine ⟨C (z.coeff 0), ?_, ?_⟩
    · rw [mem_homogeneousSubmodule]; exact isHomogeneous_C _ _
    · rw [mul_zero, aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
      ext α
      rw [coeff_homogeneousComponent, coeff_C]
      by_cases hα : α = 0
      · subst hα
        rw [map_zero Finsupp.degree, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · have hdeg : α.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff α).mp hα
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hα]
  | s + 1, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on
      (C := fun z ↦ ∃ p ∈ homogeneousSubmodule (Fin r) k (s + 1),
        homogeneousComponent (2 * (s + 1)) z = MvPolynomial.aeval f p) hz ?_ ?_
    · intro a ha b hb
      have hb_sub : b ∈ (Ideal.span (Set.range f) : Submodule (MvPolynomial (Fin n) k) _) := hb
      refine Submodule.span_induction
        (p := fun b _ ↦ ∀ a ∈ Ideal.span (Set.range f) ^ s,
          ∃ p ∈ homogeneousSubmodule (Fin r) k (s + 1),
            homogeneousComponent (2 * (s + 1)) (a * b) = MvPolynomial.aeval f p)
        ?_ ?_ ?_ ?_ hb_sub a ha
      · rintro _ ⟨j, rfl⟩ a₀ ha₀
        obtain ⟨p₀, hp₀, hp₀_eq⟩ := exists_homogeneousComponent_two_mul_eq_aeval hf s a₀ ha₀
        refine ⟨p₀ * X j, ?_, ?_⟩
        · rw [mem_homogeneousSubmodule] at hp₀ ⊢
          exact hp₀.mul (isHomogeneous_X k j)
        · rw [map_mul (MvPolynomial.aeval f), aeval_X, ← hp₀_eq,
            (hf j).homogeneousComponent_mul_right a₀ (2 * (s + 1))]
          have hle : 2 ≤ 2 * (s + 1) := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, show 2 * (s + 1) - 2 = 2 * s by omega]
      · intro a₀ _
        exact ⟨0, Submodule.zero_mem _, by simp⟩
      · intro b₁ b₂ _ _ ih₁ ih₂ a₀ ha₀
        obtain ⟨p₁, hp₁, h₁⟩ := ih₁ a₀ ha₀
        obtain ⟨p₂, hp₂, h₂⟩ := ih₂ a₀ ha₀
        exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, by
          rw [mul_add a₀ b₁ b₂, map_add (homogeneousComponent _), h₁, h₂,
            ← map_add (MvPolynomial.aeval f)]⟩
      · intro c b₀ _ ih a₀ ha₀
        obtain ⟨p, hp, hp_eq⟩ := ih (c * a₀) (Ideal.mul_mem_left _ c ha₀)
        refine ⟨p, hp, ?_⟩
        rw [smul_eq_mul, ← mul_assoc, mul_comm a₀ c, hp_eq]
    · intro x y ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
      exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, by
        rw [map_add (homogeneousComponent _), h₁, h₂, ← map_add (MvPolynomial.aeval f)]⟩

/-- Graded restriction of `MvPolynomial.aeval f` sending degree-`s` homogeneous polynomials in `r`
variables to degree-`(2 * s)` homogeneous polynomials in `n` variables when every `f j` is
homogeneous of degree `2`. -/
noncomputable def gradedQuadAevalMap {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (s : ℕ) :
    homogeneousSubmodule (Fin r) k s →ₗ[k] homogeneousSubmodule (Fin n) k (2 * s) where
  toFun p := ⟨MvPolynomial.aeval f p.1, (mem_homogeneousSubmodule (2 * s) _).mpr <|
    ((mem_homogeneousSubmodule s _).mp p.2).aeval f hf⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.aeval f) p.1 q.1)
  map_smul' c p := Subtype.ext <| by
    change MvPolynomial.aeval f (c • p.1) = c • MvPolynomial.aeval f p.1
    exact map_smul (MvPolynomial.aeval f) c p.1

@[simp]
lemma gradedQuadAevalMap_apply {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (s : ℕ)
    (p : homogeneousSubmodule (Fin r) k s) :
    (gradedQuadAevalMap hf s p : MvPolynomial (Fin n) k) = MvPolynomial.aeval f p.1 := by
  rfl

/-- The range of `gradedQuadAevalMap hf s` coincides with the degree-`(2 * s)` piece of
`Ideal.span (Set.range f) ^ s`. -/
theorem range_gradedQuadAevalMap_eq {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (s : ℕ)
    (q : homogeneousSubmodule (Fin n) k (2 * s)) :
    q ∈ LinearMap.range (gradedQuadAevalMap hf s) ↔
      (q : MvPolynomial (Fin n) k) ∈ Ideal.span (Set.range f) ^ s := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [gradedQuadAevalMap_apply, p.1.as_sum, map_sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hdeg : ∑ j : Fin r, α j = s := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact ((mem_homogeneousSubmodule s _).mp p.2) (mem_support_iff.mp hα)
    refine Ideal.mul_mem_left _ _ ?_
    rw [← hdeg]
    exact prod_pow_mem_ideal_pow (Ideal.span (Set.range f)) (f := f)
      (fun j ↦ Ideal.subset_span ⟨j, rfl⟩) α
  · intro hq
    obtain ⟨p, hp, hp_eq⟩ := exists_homogeneousComponent_two_mul_eq_aeval hf s q.1 hq
    refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
    rw [gradedQuadAevalMap_apply, ← hp_eq, homogeneousComponent_eq_self]
    exact (mem_homogeneousSubmodule (2 * s) _).mp q.2

/-- Complementarity between `quotientHilbertFun k n (Ideal.span (Set.range f) ^ s) (2 * s)` and
the `k`-dimension of `LinearMap.range (gradedQuadAevalMap hf s)`. -/
theorem quotientHilbertFun_pow_add_finrank_range_gradedQuadAevalMap {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (s : ℕ) :
    quotientHilbertFun k n (Ideal.span (Set.range f) ^ s) (2 * s) +
        Module.finrank k (LinearMap.range (gradedQuadAevalMap hf s)) =
      n.multichoose (2 * s) := by
  let J := Ideal.span (Set.range f) ^ s
  let qMap : homogeneousSubmodule (Fin n) k (2 * s) →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) k) J (2 * s) :=
    { toFun := fun x ↦ ⟨Ideal.Quotient.mk J x.1,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule (Fin n) k) J x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (Ideal.Quotient.mk J) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (Ideal.Quotient.mkₐ k J) c x.1) }
  have hsurj : Function.Surjective qMap := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff (homogeneousSubmodule (Fin n) k) J).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker qMap = LinearMap.range (gradedQuadAevalMap hf s) := by
    ext q
    rw [LinearMap.mem_ker, Subtype.ext_iff, range_gradedQuadAevalMap_eq hf s q]
    change Ideal.Quotient.mk J q.1 = 0 ↔ q.1 ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hrk := LinearMap.finrank_range_add_finrank_ker qMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, ← quotientHilbertFun_def,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin] at hrk
  exact hrk

/-- Rank-nullity identity for `gradedQuadAevalMap hf s`. -/
theorem finrank_range_add_finrank_ker_gradedQuadAevalMap {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (s : ℕ) :
    Module.finrank k (LinearMap.range (gradedQuadAevalMap hf s)) +
        Module.finrank k (LinearMap.ker (gradedQuadAevalMap hf s)) =
      r.multichoose s := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (gradedQuadAevalMap hf s)
  rwa [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin] at hrk

/-- `3.multichoose i = Nat.choose (i + 2) 2`. -/
theorem three_multichoose_eq_choose (i : ℕ) : (3 : ℕ).multichoose i = Nat.choose (i + 2) 2 := by
  rw [Nat.multichoose_eq, show 3 + i - 1 = i + 2 by omega]
  exact Nat.choose_symm_of_eq_add rfl

/-- `4.multichoose s = Nat.choose (s + 3) 3`. -/
theorem four_multichoose_eq_choose (s : ℕ) : (4 : ℕ).multichoose s = Nat.choose (s + 3) 3 := by
  rw [Nat.multichoose_eq, show 4 + s - 1 = s + 3 by omega]
  exact Nat.choose_symm_of_eq_add rfl

/-- `6 * Nat.choose (m + 3) 3 = (m + 3) * (m + 2) * (m + 1)`. -/
theorem six_mul_choose_add_three :
    ∀ m : ℕ, 6 * Nat.choose (m + 3) 3 = (m + 3) * (m + 2) * (m + 1)
  | 0 => by decide
  | m + 1 => by
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.choose_succ_succ (m + 3) 2, mul_add,
      six_mul_choose_add_three m]
    have hdvd : 2 ∣ (m + 3) * (m + 2) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
      · exact ⟨(t + 2) * (2 * t + 3), by ring⟩
    have h2 : 2 * Nat.choose (m + 3) 2 = (m + 3) * (m + 2) := by
      rw [Nat.choose_two_right, show m + 3 - 1 = m + 2 by omega]
      exact Nat.mul_div_cancel' hdvd
    linarith

/-- Closed form `Nat.choose (2 * s + 2) 2 = 2 * s ^ 2 + 3 * s + 1`. -/
theorem choose_two_mul_add_two_eq (s : ℕ) :
    Nat.choose (2 * s + 2) 2 = 2 * s ^ 2 + 3 * s + 1 := by
  rw [Nat.choose_two_right, show 2 * s + 2 - 1 = 2 * s + 1 by omega,
    show (2 * s + 2) * (2 * s + 1) = 2 * ((s + 1) * (2 * s + 1)) by ring,
    Nat.mul_div_cancel_left _ (by decide)]
  ring

/-- Binomial dimension difference for Theorem 9: for all `1 ≤ s`,
`C(2s + 2, 2) - (C(s + 3, 3) - (if s < 4 then 0 else C(s - 1, 3))) = 3s - 1`. -/
theorem choose_two_mul_add_two_sub_three_four {s : ℕ} (hs : 1 ≤ s) :
    Nat.choose (2 * s + 2) 2 -
        (Nat.choose (s + 3) 3 - if s < 4 then 0 else Nat.choose (s - 1) 3) =
      3 * s - 1 := by
  by_cases hs4 : s < 4
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs4 h, Nat.sub_zero]
    interval_cases s <;> decide
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs4]
    have hge4 : 4 ≤ s := Nat.le_of_not_lt hs4
    have h1 := six_mul_choose_add_three s
    have h2 := six_mul_choose_add_three (s - 4)
    rw [show s - 4 + 3 = s - 1 by omega, show s - 4 + 2 = s - 2 by omega,
      show s - 4 + 1 = s - 3 by omega] at h2
    have h3 : 6 * Nat.choose (2 * s + 2) 2 = 6 * (2 * s ^ 2 + 3 * s + 1) := by
      rw [choose_two_mul_add_two_eq]
    have hle1 : Nat.choose (s - 1) 3 ≤ Nat.choose (s + 3) 3 :=
      Nat.choose_le_choose 3 (by omega)
    have h1s3 : 1 ≤ 3 * s := by omega
    have hsum : 6 * (Nat.choose (2 * s + 2) 2 + Nat.choose (s - 1) 3) =
        6 * (Nat.choose (s + 3) 3 + (3 * s - 1)) := by
      zify [h1s3, show 1 ≤ s by omega, show 2 ≤ s by omega, show 3 ≤ s by omega, hge4] at h1 h2 h3 ⊢
      ring_nf at h1 h2 h3 ⊢
      linarith
    omega

end GradedQuadAeval

/-! ### 2. The specialized four-quadric map `g` and its quartic syzygy kernel -/

section SpecializedThreeFour

private noncomputable def mkFin3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] private lemma mkFin3_zero (a b c : ℕ) : mkFin3 a b c 0 = a := by simp [mkFin3]
@[simp] private lemma mkFin3_one (a b c : ℕ) : mkFin3 a b c 1 = b := by simp [mkFin3]
@[simp] private lemma mkFin3_two (a b c : ℕ) : mkFin3 a b c 2 = c := by simp [mkFin3]

private lemma fin3_eq {f g : Fin 3 →₀ ℕ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma fin4_eq {f g : Fin 4 →₀ ℕ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma mkFin3_eta (α : Fin 3 →₀ ℕ) : mkFin3 (α 0) (α 1) (α 2) = α :=
  fin3_eq (mkFin3_zero _ _ _) (mkFin3_one _ _ _) (mkFin3_two _ _ _)

private noncomputable def mkFin4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

@[simp] private lemma mkFin4_zero (a b c d : ℕ) : mkFin4 a b c d 0 = a := by simp [mkFin4]
@[simp] private lemma mkFin4_one (a b c d : ℕ) : mkFin4 a b c d 1 = b := by simp [mkFin4]
@[simp] private lemma mkFin4_two (a b c d : ℕ) : mkFin4 a b c d 2 = c := by simp [mkFin4]
@[simp] private lemma mkFin4_three (a b c d : ℕ) : mkFin4 a b c d 3 = d := by simp [mkFin4]

private noncomputable def edgeMap (β : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  mkFin3 (β 0 + β 1) (β 0 + β 2) (β 1 + β 2)

@[simp] private lemma edgeMap_zero (β : Fin 3 →₀ ℕ) : edgeMap β 0 = β 0 + β 1 := mkFin3_zero _ _ _
@[simp] private lemma edgeMap_one (β : Fin 3 →₀ ℕ) : edgeMap β 1 = β 0 + β 2 := mkFin3_one _ _ _
@[simp] private lemma edgeMap_two (β : Fin 3 →₀ ℕ) : edgeMap β 2 = β 1 + β 2 := mkFin3_two _ _ _

private lemma edgeMap_degree (β : Fin 3 →₀ ℕ) :
    (edgeMap β).degree = 2 * (β 0 + β 1 + β 2) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, edgeMap_zero, edgeMap_one, edgeMap_two]
  omega

private lemma edgeMap_injective : Function.Injective edgeMap := by
  intro β γ h
  have h0 : β 0 + β 1 = γ 0 + γ 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
  have h1 : β 0 + β 2 = γ 0 + γ 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
  have h2 : β 1 + β 2 = γ 1 + γ 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
  exact fin3_eq (by omega) (by omega) (by omega)

private def IsTriangleEven (α : Fin 3 →₀ ℕ) : Prop :=
  α.degree % 2 = 0 ∧ ∀ i : Fin 3, 2 * α i ≤ α.degree

private noncomputable def edgeInv (α : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  mkFin3 ((α 0 + α 1 - α 2) / 2) ((α 0 + α 2 - α 1) / 2) ((α 1 + α 2 - α 0) / 2)

private lemma edgeMap_edgeInv {α : Fin 3 →₀ ℕ} (hα : IsTriangleEven α) :
    edgeMap (edgeInv α) = α := by
  rcases hα with ⟨hpar, hle⟩
  have hdeg : α.degree = α 0 + α 1 + α 2 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have h0 : 2 * α 0 ≤ α 0 + α 1 + α 2 := hdeg ▸ hle 0
  have h1 : 2 * α 1 ≤ α 0 + α 1 + α 2 := hdeg ▸ hle 1
  have h2 : 2 * α 2 ≤ α 0 + α 1 + α 2 := hdeg ▸ hle 2
  rw [hdeg] at hpar
  refine fin3_eq ?_ ?_ ?_
  · simp only [edgeMap_zero, edgeInv, mkFin3_zero, mkFin3_one]; omega
  · simp only [edgeMap_one, edgeInv, mkFin3_zero, mkFin3_two]; omega
  · simp only [edgeMap_two, edgeInv, mkFin3_one, mkFin3_two]; omega

private lemma isTriangleEven_edgeMap (β : Fin 3 →₀ ℕ) : IsTriangleEven (edgeMap β) := by
  refine ⟨by rw [edgeMap_degree]; omega, fun i ↦ ?_⟩
  rw [edgeMap_degree]
  fin_cases i <;> simp

/-- The explicit four-quadric specialization `![x y, x z, y z, x^2 + y^2 + z^2]` in
`MvPolynomial (Fin 3) k`. -/
noncomputable def specialThreeFourQuadrics (k : Type*) [CommSemiring k] :
    Fin 4 → MvPolynomial (Fin 3) k :=
  ![X 0 * X 1, X 0 * X 2, X 1 * X 2, X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2]

lemma specialThreeFourQuadrics_def (k : Type*) [CommSemiring k] :
    specialThreeFourQuadrics k =
      ![X 0 * X 1, X 0 * X 2, X 1 * X 2, X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2] := by
  rfl

/-- Every generator of `specialThreeFourQuadrics k` is homogeneous of degree `2`. -/
theorem isHomogeneous_specialThreeFourQuadrics (k : Type*) [CommSemiring k] (j : Fin 4) :
    (specialThreeFourQuadrics k j).IsHomogeneous 2 := by
  rw [specialThreeFourQuadrics_def]
  fin_cases j
  · simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k 1)
  · simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k 2)
  · simpa using (isHomogeneous_X k (1 : Fin 3)).mul (isHomogeneous_X k 2)
  · exact ((isHomogeneous_X k (0 : Fin 3)).pow 2).add
      ((isHomogeneous_X k (1 : Fin 3)).pow 2) |>.add ((isHomogeneous_X k (2 : Fin 3)).pow 2)

/-- The `k`-algebra homomorphism `MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k` sending the
four variables to `specialThreeFourQuadrics k`. -/
noncomputable def specialThreeFourHom (k : Type*) [CommRing k] :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval (specialThreeFourQuadrics k)

lemma specialThreeFourHom_def (k : Type*) [CommRing k] :
    specialThreeFourHom k = MvPolynomial.aeval (specialThreeFourQuadrics k) := by
  rfl

/-- The quartic syzygy `Y_0 Y_1 Y_2 Y_3 - Y_0^2 Y_1^2 - Y_0^2 Y_2^2 - Y_1^2 Y_2^2` generating the
kernel of `specialThreeFourHom k`. -/
noncomputable def specialThreeFourQuartic (k : Type*) [CommRing k] : MvPolynomial (Fin 4) k :=
  X 0 * X 1 * X 2 * X 3 - X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 2 * X 2 ^ 2 - X 1 ^ 2 * X 2 ^ 2

lemma specialThreeFourQuartic_def (k : Type*) [CommRing k] :
    specialThreeFourQuartic k =
      X 0 * X 1 * X 2 * X 3 - X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 2 * X 2 ^ 2 - X 1 ^ 2 * X 2 ^ 2 := by
  rfl

/-- `specialThreeFourQuartic k` is homogeneous of degree `4`. -/
theorem isHomogeneous_specialThreeFourQuartic (k : Type*) [CommRing k] :
    (specialThreeFourQuartic k).IsHomogeneous 4 := by
  rw [specialThreeFourQuartic_def]
  have h1 : ((X 0 : MvPolynomial (Fin 4) k) * X 1 * X 2 * X 3).IsHomogeneous 4 :=
    (((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2)).mul
      (isHomogeneous_X k 3)
  have h2 : ((X 0 : MvPolynomial (Fin 4) k) ^ 2 * X 1 ^ 2).IsHomogeneous 4 :=
    ((isHomogeneous_X k 0).pow 2).mul ((isHomogeneous_X k 1).pow 2)
  have h3 : ((X 0 : MvPolynomial (Fin 4) k) ^ 2 * X 2 ^ 2).IsHomogeneous 4 :=
    ((isHomogeneous_X k 0).pow 2).mul ((isHomogeneous_X k 2).pow 2)
  have h4 : ((X 1 : MvPolynomial (Fin 4) k) ^ 2 * X 2 ^ 2).IsHomogeneous 4 :=
    ((isHomogeneous_X k 1).pow 2).mul ((isHomogeneous_X k 2).pow 2)
  exact ((h1.sub h2).sub h3).sub h4

/-- Over any nontrivial commutative ring `k`, `specialThreeFourQuartic k ≠ 0`. -/
theorem specialThreeFourQuartic_ne_zero (k : Type*) [CommRing k] [Nontrivial k] :
    specialThreeFourQuartic k ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 4) k ↦ p.coeff (mkFin4 1 1 1 1)) h0
  rw [specialThreeFourQuartic_def] at hc
  have hm0 : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) k) = monomial (mkFin4 1 1 1 1) 1 := by
    rw [X, X, X, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
      mul_one, mul_one, mul_one, mkFin4]
  have hm1 : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 4) k) = monomial (mkFin4 2 2 0 0) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      show Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 2 = mkFin4 2 2 0 0 from
        fin4_eq (by simp) (by simp) (by simp) (by simp)]
  have hm2 : (X 0 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 4) k) = monomial (mkFin4 2 0 2 0) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      show Finsupp.single (0 : Fin 4) 2 + Finsupp.single 2 2 = mkFin4 2 0 2 0 from
        fin4_eq (by simp) (by simp) (by simp) (by simp)]
  have hm3 : (X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 4) k) = monomial (mkFin4 0 2 2 0) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      show Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2 = mkFin4 0 2 2 0 from
        fin4_eq (by simp) (by simp) (by simp) (by simp)]
  have hne1 : mkFin4 2 2 0 0 ≠ mkFin4 1 1 1 1 := fun h ↦ by
    have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h; simp at this
  have hne2 : mkFin4 2 0 2 0 ≠ mkFin4 1 1 1 1 := fun h ↦ by
    have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h; simp at this
  have hne3 : mkFin4 0 2 2 0 ≠ mkFin4 1 1 1 1 := fun h ↦ by
    have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h; simp at this
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hm0, hm1, hm2, hm3, coeff_monomial,
    coeff_monomial, coeff_monomial, coeff_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne3, sub_zero, sub_zero, sub_zero] at hc
  exact one_ne_zero hc

/-- `specialThreeFourQuartic k` lies in the kernel of `specialThreeFourHom k`. -/
theorem specialThreeFourHom_quartic (k : Type*) [CommRing k] :
    specialThreeFourHom k (specialThreeFourQuartic k) = 0 := by
  rw [specialThreeFourHom_def, specialThreeFourQuartic_def]
  simp only [map_sub, map_mul, map_pow, aeval_X, specialThreeFourQuadrics_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private noncomputable def threeEdgeHom (k : Type*) [CommRing k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![X 0 * X 1, X 0 * X 2, X 1 * X 2]

private lemma threeEdgeHom_monomial {k : Type*} [CommRing k] (β : Fin 3 →₀ ℕ) (c : k) :
    threeEdgeHom k (monomial β c) = monomial (edgeMap β) c := by
  rw [threeEdgeHom, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul,
    mul_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one, C_mul_monomial]
  refine congrArg (fun γ ↦ monomial γ c) (fin3_eq ?_ ?_ ?_) <;> simp

private lemma coeff_threeEdgeHom {k : Type*} [CommRing k] (Q : MvPolynomial (Fin 3) k)
    (α : Fin 3 →₀ ℕ) :
    (threeEdgeHom k Q).coeff α =
      ∑ β ∈ Q.support, if edgeMap β = α then Q.coeff β else 0 := by
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [coeff_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by
    rw [threeEdgeHom_monomial, coeff_monomial]

private lemma coeff_threeEdgeHom_edgeMap {k : Type*} [CommRing k] (Q : MvPolynomial (Fin 3) k)
    (β : Fin 3 →₀ ℕ) :
    (threeEdgeHom k Q).coeff (edgeMap β) = Q.coeff β := by
  classical
  rw [coeff_threeEdgeHom]
  by_cases hβ : β ∈ Q.support
  · rw [Finset.sum_eq_single β
      (fun γ _ hγ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (edgeMap_injective h) hγ)
      (fun hnot ↦ absurd hβ hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by rwa [← edgeMap_injective h]) hβ,
      notMem_support_iff.mp hβ]

private lemma coeff_threeEdgeHom_of_not_isTriangleEven {k : Type*} [CommRing k]
    (Q : MvPolynomial (Fin 3) k) {α : Fin 3 →₀ ℕ} (hα : ¬ IsTriangleEven α) :
    (threeEdgeHom k Q).coeff α = 0 := by
  rw [coeff_threeEdgeHom]
  exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (h ▸ isTriangleEven_edgeMap β) hα

private lemma threeEdgeHom_injective {k : Type*} [CommRing k] :
    Function.Injective (threeEdgeHom k) := by
  intro Q₁ Q₂ heq
  ext β
  have h := congrArg (fun p : MvPolynomial (Fin 3) k ↦ p.coeff (edgeMap β)) heq
  rwa [coeff_threeEdgeHom_edgeMap, coeff_threeEdgeHom_edgeMap] at h

private noncomputable def threeSqSum (k : Type*) [CommRing k] : MvPolynomial (Fin 3) k :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

private lemma threeSqSum_eq_sum (k : Type*) [CommRing k] :
    threeSqSum k = ∑ j : Fin 3, (X j : MvPolynomial (Fin 3) k) ^ 2 := by
  rw [threeSqSum, Fin.sum_univ_three]

private lemma threeSqSum_ne_zero (k : Type*) [Field k] : threeSqSum k ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
  simp [threeSqSum] at hev

private lemma coeff_monomial_one_mul {k : Type*} [CommRing k] (e α : Fin 3 →₀ ℕ)
    (G : MvPolynomial (Fin 3) k) :
    (monomial e 1 * G).coeff α = if e ≤ α then G.coeff (α - e) else 0 := by
  classical
  conv_lhs => rw [G.as_sum, Finset.mul_sum]
  rw [coeff_sum]
  have hterm : ∀ β ∈ G.support,
      (monomial e 1 * monomial β (G.coeff β)).coeff α =
        if e + β = α then G.coeff β else 0 := fun β _ ↦ by
    rw [monomial_mul_monomial, one_mul, coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hle
  · have hsub_eq : ∀ β : Fin 3 →₀ ℕ, e + β = α ↔ β = α - e := fun β ↦
      ⟨fun heq ↦ by rw [← heq, add_tsub_cancel_left],
        fun heq ↦ by rw [heq, add_tsub_cancel_of_le hle]⟩
    by_cases hsub : α - e ∈ G.support
    · rw [Finset.sum_eq_single (α - e)
        (fun β _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ((hsub_eq β).mp heq) hne)
        (fun hnot ↦ absurd hsub hnot),
        ite_eq_left_iff.mpr fun h ↦ absurd (add_tsub_cancel_of_le hle) h]
    · rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd ((hsub_eq β).mp heq ▸ hβ) hsub,
        notMem_support_iff.mp hsub]
  · exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (heq ▸ le_self_add) hle

private lemma coeff_threeSqSum_mul_eq_sum {k : Type*} [CommRing k] (G : MvPolynomial (Fin 3) k)
    (α : Fin 3 →₀ ℕ) :
    (threeSqSum k * G).coeff α =
      ∑ j : Fin 3, if 2 ≤ α j then G.coeff (α - Finsupp.single j 2) else 0 := by
  rw [threeSqSum_eq_sum, Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [X_pow_eq_monomial, coeff_monomial_one_mul, Finsupp.single_le_iff]

private lemma isTriangleEven_of_threeEdgeHom_eq_threeSqSum_mul {k : Type*} [Field k]
    {Q G : MvPolynomial (Fin 3) k} (hQG : threeEdgeHom k Q = threeSqSum k * G)
    {γ : Fin 3 →₀ ℕ} (hγ : γ ∈ G.support) : IsTriangleEven γ := by
  have hpar : γ.degree % 2 = 0 := by
    by_contra hodd
    let oddSet := G.support.filter fun δ ↦ δ.degree % 2 ≠ 0
    have hne : oddSet.Nonempty := ⟨γ, Finset.mem_filter.mpr ⟨hγ, hodd⟩⟩
    obtain ⟨α, hα_mem, hα_max⟩ := oddSet.exists_max_image (fun δ ↦ δ 0) hne
    rcases Finset.mem_filter.mp hα_mem with ⟨hαG, hαodd⟩
    let α' := α + Finsupp.single 0 2
    have hα'_deg : α'.degree = α.degree + 2 := by rw [map_add, Finsupp.degree_single]
    have hα'_not : ¬ IsTriangleEven α' := fun ⟨hp, _⟩ ↦ hαodd (by omega)
    have hzero : (threeSqSum k * G).coeff α' = 0 := by
      rw [← hQG, coeff_threeEdgeHom_of_not_isTriangleEven Q hα'_not]
    rw [coeff_threeSqSum_mul_eq_sum] at hzero
    rw [Finset.sum_eq_single (0 : Fin 3) (fun j _ hj ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ 0) hnot),
      ite_eq_left_iff.mpr fun h ↦ absurd (show 2 ≤ α' 0 by simp [α']) h,
      show α' - Finsupp.single 0 2 = α by simp [α']] at hzero
    · exact mem_support_iff.mp hαG hzero
    · split_ifs with h2j
      · by_contra hc
        have hle_j : Finsupp.single j 2 ≤ α' := Finsupp.single_le_iff.mpr h2j
        have hdeg_sub : (α' - Finsupp.single j 2).degree = α.degree := by
          have hadd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle_j)
          rw [map_add, Finsupp.degree_single] at hadd
          omega
        have hm : α' - Finsupp.single j 2 ∈ oddSet := Finset.mem_filter.mpr
          ⟨mem_support_iff.mpr hc, by rw [hdeg_sub]; exact hαodd⟩
        have hmax := hα_max _ hm
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hj.symm] at hmax
        omega
      · rfl
  have htri : ∀ i : Fin 3, 2 * γ i ≤ γ.degree := by
    intro i
    by_contra hgt
    obtain ⟨α, hαG, hα_max⟩ :=
      G.support.exists_max_image (fun δ ↦ 2 * δ i - δ.degree) ⟨γ, hγ⟩
    have hM : 1 ≤ 2 * α i - α.degree := by
      have := hα_max γ hγ
      omega
    let α' := α + Finsupp.single i 2
    have hα'_deg : α'.degree = α.degree + 2 := by rw [map_add, Finsupp.degree_single]
    have hα'_i : α' i = α i + 2 := by simp [α']
    have hα'_not : ¬ IsTriangleEven α' := fun ⟨_, hle⟩ ↦ by
      have := hle i
      omega
    have hzero : (threeSqSum k * G).coeff α' = 0 := by
      rw [← hQG, coeff_threeEdgeHom_of_not_isTriangleEven Q hα'_not]
    rw [coeff_threeSqSum_mul_eq_sum] at hzero
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ i) hnot),
      ite_eq_left_iff.mpr fun h ↦ absurd (show 2 ≤ α' i by omega) h,
      show α' - Finsupp.single i 2 = α by simp [α']] at hzero
    · exact mem_support_iff.mp hαG hzero
    · split_ifs with h2j
      · by_contra hc
        have hle_j : Finsupp.single j 2 ≤ α' := Finsupp.single_le_iff.mpr h2j
        have hdeg_sub : (α' - Finsupp.single j 2).degree = α.degree := by
          have hadd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle_j)
          rw [map_add, Finsupp.degree_single] at hadd
          omega
        have hi_sub : (α' - Finsupp.single j 2 : Fin 3 →₀ ℕ) i = α i + 2 := by
          rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hj.symm]
          omega
        have hmax := hα_max _ (mem_support_iff.mpr hc)
        omega
      · rfl
  exact ⟨hpar, htri⟩

private lemma coeff_edgeMap_eq_zero_of_two_mul_eq_degree {k : Type*} [Field k]
    {Q G : MvPolynomial (Fin 3) k} (hQG : threeEdgeHom k Q = threeSqSum k * G)
    (hG_even : ∀ δ : Fin 3 →₀ ℕ, G.coeff δ ≠ 0 → IsTriangleEven δ)
    {β : Fin 3 →₀ ℕ} {i : Fin 3} (heq : 2 * edgeMap β i = (edgeMap β).degree) :
    G.coeff (edgeMap β) = 0 := by
  let α := edgeMap β + Finsupp.single i 2
  have hα_deg : α.degree = (edgeMap β).degree + 2 := by rw [map_add, Finsupp.degree_single]
  have hα_i : α i = edgeMap β i + 2 := by simp [α]
  have hα_not : ¬ IsTriangleEven α := fun ⟨_, hle⟩ ↦ by
    have := hle i
    omega
  have hzero : (threeSqSum k * G).coeff α = 0 := by
    rw [← hQG, coeff_threeEdgeHom_of_not_isTriangleEven Q hα_not]
  rw [coeff_threeSqSum_mul_eq_sum] at hzero
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ i) hnot),
    ite_eq_left_iff.mpr fun h ↦ absurd (show 2 ≤ α i by omega) h,
    show α - Finsupp.single i 2 = edgeMap β by simp [α]] at hzero
  · exact hzero
  · split_ifs with h2j
    · by_contra hc
      obtain ⟨_, htri⟩ := hG_even _ hc
      have hle_j : Finsupp.single j 2 ≤ α := Finsupp.single_le_iff.mpr h2j
      have hdeg_sub : (α - Finsupp.single j 2).degree = (edgeMap β).degree := by
        have hadd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle_j)
        rw [map_add, Finsupp.degree_single] at hadd
        omega
      have hi_sub : (α - Finsupp.single j 2 : Fin 3 →₀ ℕ) i = edgeMap β i + 2 := by
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hj.symm]
        omega
      have htri_i := htri i
      omega
    · rfl

private lemma exists_factor_of_threeEdgeHom_eq_threeSqSum_mul {k : Type*} [Field k]
    {Q G : MvPolynomial (Fin 3) k} (hQG : threeEdgeHom k Q = threeSqSum k * G) :
    ∃ H : MvPolynomial (Fin 3) k,
      Q = (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2) * H ∧
      G = threeEdgeHom k (X 0 * X 1 * X 2 * H) := by
  let G₀ : MvPolynomial (Fin 3) k := ∑ α ∈ G.support, monomial (edgeInv α) (G.coeff α)
  have hG₀ : threeEdgeHom k G₀ = G := by
    rw [map_sum]
    conv_rhs => rw [G.as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [threeEdgeHom_monomial,
      edgeMap_edgeInv (isTriangleEven_of_threeEdgeHom_eq_threeSqSum_mul hQG hα)]
  have hG_even : ∀ δ : Fin 3 →₀ ℕ, G.coeff δ ≠ 0 → IsTriangleEven δ := fun δ hδ ↦
    isTriangleEven_of_threeEdgeHom_eq_threeSqSum_mul hQG (mem_support_iff.mpr hδ)
  have hsupp_pos : ∀ β ∈ G₀.support, 1 ≤ β 0 ∧ 1 ≤ β 1 ∧ 1 ≤ β 2 := by
    intro β hβ
    have hG_edge : G.coeff (edgeMap β) ≠ 0 := by
      have := mem_support_iff.mp hβ
      rwa [← hG₀, coeff_threeEdgeHom_edgeMap]
    have h2 : β 2 ≠ 0 := fun h ↦ hG_edge <|
      coeff_edgeMap_eq_zero_of_two_mul_eq_degree hQG hG_even (i := 0) <| by
        rw [edgeMap_degree, edgeMap_zero]; omega
    have h1 : β 1 ≠ 0 := fun h ↦ hG_edge <|
      coeff_edgeMap_eq_zero_of_two_mul_eq_degree hQG hG_even (i := 1) <| by
        rw [edgeMap_degree, edgeMap_one]; omega
    have h0 : β 0 ≠ 0 := fun h ↦ hG_edge <|
      coeff_edgeMap_eq_zero_of_two_mul_eq_degree hQG hG_even (i := 2) <| by
        rw [edgeMap_degree, edgeMap_two]; omega
    exact ⟨Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩
  let H : MvPolynomial (Fin 3) k := ∑ β ∈ G₀.support, monomial (β - mkFin3 1 1 1) (G₀.coeff β)
  have hG₀_eq : G₀ = X 0 * X 1 * X 2 * H := by
    have hX123 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) k) = monomial (mkFin3 1 1 1) 1 := by
      rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, mkFin3]
    rw [hX123, Finset.mul_sum]
    conv_lhs => rw [G₀.as_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    obtain ⟨hb0, hb1, hb2⟩ := hsupp_pos β hβ
    rw [monomial_mul_monomial, one_mul]
    refine congrArg (fun γ ↦ monomial γ (G₀.coeff β)) (fin3_eq ?_ ?_ ?_) <;> simp <;> omega
  have hrel : threeEdgeHom k (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2) =
      threeSqSum k * threeEdgeHom k (X 0 * X 1 * X 2) := by
    simp only [threeEdgeHom, threeSqSum, map_add, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨H, threeEdgeHom_injective ?_, hG₀_eq ▸ hG₀.symm⟩
  rw [map_mul, hrel, mul_assoc, ← map_mul, ← hG₀_eq, hG₀, hQG]

private lemma edgeQuartic_isHomogeneous (k : Type*) [Field k] :
    ((X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 :
      MvPolynomial (Fin 3) k)).IsHomogeneous 4 :=
  ((((isHomogeneous_X k 0).pow 2).mul ((isHomogeneous_X k 1).pow 2)).add
    (((isHomogeneous_X k 0).pow 2).mul ((isHomogeneous_X k 2).pow 2))).add
    (((isHomogeneous_X k 1).pow 2).mul ((isHomogeneous_X k 2).pow 2))

private lemma edgeQuartic_ne_zero (k : Type*) [Field k] :
    (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) k) ≠ 0 := by
  intro hz
  have hev := congrArg (MvPolynomial.eval ![1, 1, 0]) hz
  simp at hev

private lemma ker_specialThreeFourHom_of_isHomogeneous {k : Type*} [Field k] :
    ∀ (s : ℕ) (P : MvPolynomial (Fin 4) k), P.IsHomogeneous s →
      specialThreeFourHom k P = 0 → P ∈ Ideal.span {specialThreeFourQuartic k}
  | s, P, hP, hker => by
    let Q : MvPolynomial (Fin 3) k :=
      ∑ β ∈ P.support.filter (fun β ↦ β 3 = 0),
        monomial (mkFin3 (β 0) (β 1) (β 2)) (P.coeff β)
    let P₁ : MvPolynomial (Fin 4) k :=
      ∑ β ∈ P.support.filter (fun β ↦ β 3 ≠ 0),
        monomial (β - Finsupp.single 3 1) (P.coeff β)
    let ι₃ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 4) k :=
      MvPolynomial.rename Fin.castSucc
    have hP_split : P = ι₃ Q + X 3 * P₁ := by
      have hι₃_term : ∀ β ∈ P.support.filter (fun β ↦ β 3 = 0),
          ι₃ (monomial (mkFin3 (β 0) (β 1) (β 2)) (P.coeff β)) = monomial β (P.coeff β) := by
        intro β hβ
        have hβ3 : β 3 = 0 := (Finset.mem_filter.mp hβ).2
        rw [rename_monomial]
        refine congrArg (fun γ ↦ monomial γ (P.coeff β)) (fin4_eq ?_ ?_ ?_ ?_) <;>
          simp [mkFin3, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hβ3]
      have hX3_term : ∀ β ∈ P.support.filter (fun β ↦ β 3 ≠ 0),
          X 3 * monomial (β - Finsupp.single 3 1) (P.coeff β) = monomial β (P.coeff β) := by
        intro β hβ
        have hβ3 : 1 ≤ β 3 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hβ).2
        rw [X, monomial_mul_monomial, one_mul]
        refine congrArg (fun γ ↦ monomial γ (P.coeff β)) (fin4_eq ?_ ?_ ?_ ?_)
        · simp
        · simp
        · simp
        · simp; omega
      rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl hι₃_term, Finset.sum_congr rfl hX3_term,
        Finset.sum_filter_add_sum_filter_not, ← P.as_sum]
    have hcomp : (specialThreeFourHom k).comp ι₃ = threeEdgeHom k := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;>
        simp [ι₃, specialThreeFourHom_def, threeEdgeHom, specialThreeFourQuadrics_def]
    have hP₁_hom : P₁.IsHomogeneous (s - 1) := by
      rw [← mem_homogeneousSubmodule]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      rw [mem_homogeneousSubmodule]
      refine isHomogeneous_monomial _ ?_
      have hβ_deg : β.degree = s := by
        rw [Finsupp.degree_eq_weight_one]
        exact hP (mem_support_iff.mp (Finset.mem_filter.mp hβ).1)
      have hβ3 : 1 ≤ β 3 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hβ).2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hβ_deg ⊢
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
      omega
    have hker' : threeEdgeHom k Q = threeSqSum k * (-specialThreeFourHom k P₁) := by
      have h0 : specialThreeFourHom k (ι₃ Q) +
          specialThreeFourHom k (X 3) * specialThreeFourHom k P₁ = 0 := by
        rw [← map_mul, ← map_add, ← hP_split, hker]
      have h1 : specialThreeFourHom k (ι₃ Q) = threeEdgeHom k Q :=
        AlgHom.congr_fun hcomp Q
      have h2 : specialThreeFourHom k (X 3) = threeSqSum k := by
        rw [specialThreeFourHom_def, aeval_X, specialThreeFourQuadrics_def, threeSqSum]
        rfl
      rw [h1, h2] at h0
      rw [mul_neg, eq_neg_iff_add_eq_zero]
      exact h0
    obtain ⟨H, hQ_eq, hG_eq⟩ := exists_factor_of_threeEdgeHom_eq_threeSqSum_mul hker'
    have hP₁_eq : specialThreeFourHom k (ι₃ (X 0 * X 1 * X 2 * H) + P₁) = 0 := by
      have h_id : specialThreeFourHom k (ι₃ (X 0 * X 1 * X 2 * H)) =
          threeEdgeHom k (X 0 * X 1 * X 2 * H) :=
        AlgHom.congr_fun hcomp (X 0 * X 1 * X 2 * H)
      rw [map_add, h_id, ← hG_eq]
      ring
    have hR_mem : ι₃ (X 0 * X 1 * X 2 * H) + P₁ ∈ Ideal.span {specialThreeFourQuartic k} := by
      have hQ_hom : Q.IsHomogeneous s := by
        rw [← mem_homogeneousSubmodule]
        refine Submodule.sum_mem _ fun β hβ ↦ ?_
        rw [mem_homogeneousSubmodule]
        refine isHomogeneous_monomial _ ?_
        have hβ_deg : β.degree = s := by
          rw [Finsupp.degree_eq_weight_one]
          exact hP (mem_support_iff.mp (Finset.mem_filter.mp hβ).1)
        have hβ3 : β 3 = 0 := (Finset.mem_filter.mp hβ).2
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_four, hβ3, add_zero] at hβ_deg
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
        simp [mkFin3, hβ_deg]
      cases s with
      | zero =>
        have hP₁0 : P₁ = 0 := by
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          exfalso
          have hβ_deg : β.degree = 0 := by
            rw [Finsupp.degree_eq_weight_one]
            exact hP (mem_support_iff.mp (Finset.mem_filter.mp hβ).1)
          have hβ3 : β 3 ≠ 0 := (Finset.mem_filter.mp hβ).2
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hβ_deg
          omega
        have hH0 : H = 0 := by
          by_contra hne
          have hQ_ne : Q ≠ 0 := hQ_eq ▸ mul_ne_zero (edgeQuartic_ne_zero k) hne
          have hd := congrArg totalDegree hQ_eq
          rw [hQ_hom.totalDegree hQ_ne,
            totalDegree_mul_of_isDomain (edgeQuartic_ne_zero k) hne,
            (edgeQuartic_isHomogeneous k).totalDegree (edgeQuartic_ne_zero k)] at hd
          omega
        rw [hH0, hP₁0, mul_zero, map_zero, add_zero]
        exact Submodule.zero_mem _
      | succ s =>
        have hXH_hom : (X 0 * X 1 * X 2 * H : MvPolynomial (Fin 3) k).IsHomogeneous s := by
          by_cases hH : H = 0
          · rw [hH, mul_zero]; exact isHomogeneous_zero _ _ _
          · have hQ_ne : Q ≠ 0 := hQ_eq ▸ mul_ne_zero (edgeQuartic_ne_zero k) hH
            have hH_hom := (hQ_eq ▸ hQ_hom).of_mul_right (edgeQuartic_ne_zero k)
            have hd := congrArg totalDegree hQ_eq
            rw [hQ_hom.totalDegree hQ_ne,
              totalDegree_mul_of_isDomain (edgeQuartic_ne_zero k) hH,
              (edgeQuartic_isHomogeneous k).totalDegree (edgeQuartic_ne_zero k)] at hd
            have hXH := (((isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k 1)).mul
              (isHomogeneous_X k 2)).mul hH_hom
            rwa [show 1 + 1 + 1 + H.totalDegree = s by omega] at hXH
        have hR_hom : (ι₃ (X 0 * X 1 * X 2 * H) + P₁).IsHomogeneous s :=
          (hXH_hom.rename_isHomogeneous).add (by simpa using hP₁_hom)
        exact ker_specialThreeFourHom_of_isHomogeneous s _ hR_hom hP₁_eq
    have hP_rel : P = X 3 * (ι₃ (X 0 * X 1 * X 2 * H) + P₁) -
        specialThreeFourQuartic k * ι₃ H := by
      have hQ_ι : ι₃ Q = (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2) * ι₃ H := by
        rw [hQ_eq, map_mul]
        congr 1
        simp only [ι₃, map_add, map_mul, map_pow, rename_X]
        rfl
      have hX_ι : ι₃ (X 0 * X 1 * X 2 * H) = X 0 * X 1 * X 2 * ι₃ H := by
        simp only [ι₃, map_mul, rename_X]
        rfl
      rw [hP_split, hQ_ι, hX_ι, specialThreeFourQuartic_def]
      ring
    rw [hP_rel]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hR_mem)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))

/-- Exact kernel characterization over any field `k`:
`RingHom.ker (specialThreeFourHom k).toRingHom = Ideal.span {specialThreeFourQuartic k}`. -/
theorem ker_specialThreeFourHom (k : Type*) [Field k] :
    RingHom.ker (specialThreeFourHom k).toRingHom =
      Ideal.span {specialThreeFourQuartic k} := by
  refine le_antisymm ?_ ?_
  · intro P hP
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hP
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    refine ker_specialThreeFourHom_of_isHomogeneous d (homogeneousComponent d P)
      (homogeneousComponent_isHomogeneous d P) ?_
    ext α
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hα : α.degree = 2 * d
    · by_cases hdt : d ≤ P.totalDegree
      · have hsum_coeff : (specialThreeFourHom k P).coeff α =
            ∑ m ∈ Finset.range (P.totalDegree + 1),
              (specialThreeFourHom k (homogeneousComponent m P)).coeff α := by
          conv_lhs => rw [← sum_homogeneousComponent P, map_sum, coeff_sum]
        have hmem : d ∈ Finset.range (P.totalDegree + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hdt)
        rw [Finset.sum_eq_single d
          (fun m _ hm ↦ by
            have hm_hom : (specialThreeFourHom k (homogeneousComponent m P)).IsHomogeneous
                (2 * m) :=
              (homogeneousComponent_isHomogeneous m P).aeval _
                (isHomogeneous_specialThreeFourQuadrics k)
            refine hm_hom.coeff_eq_zero ?_
            omega)
          (fun hnot ↦ absurd hmem hnot)] at hsum_coeff
        rw [← hsum_coeff, hP, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [homogeneousComponent_eq_zero (n := d) (φ := P) (Nat.lt_of_not_le hdt), map_zero,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · have hd_hom : (specialThreeFourHom k (homogeneousComponent d P)).IsHomogeneous (2 * d) :=
        (homogeneousComponent_isHomogeneous d P).aeval _
          (isHomogeneous_specialThreeFourQuadrics k)
      exact hd_hom.coeff_eq_zero (by omega)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    exact specialThreeFourHom_quartic k

/-- For every field `k` and `1 ≤ s`, the degree-`(2 * s)` Hilbert function of the specialized
four-quadric ideal `Ideal.span (Set.range (specialThreeFourQuadrics k)) ^ s` equals `3 * s - 1`. -/
theorem quotientHilbertFun_specialThreeFour_two_mul (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    quotientHilbertFun k 3 (Ideal.span (Set.range (specialThreeFourQuadrics k)) ^ s) (2 * s) =
      3 * s - 1 := by
  let hf := isHomogeneous_specialThreeFourQuadrics k
  have h1 := quotientHilbertFun_pow_add_finrank_range_gradedQuadAevalMap hf s
  have h2 := finrank_range_add_finrank_ker_gradedQuadAevalMap hf s
  rw [three_multichoose_eq_choose] at h1
  rw [four_multichoose_eq_choose] at h2
  have hker_dim : Module.finrank k (LinearMap.ker (gradedQuadAevalMap hf s)) =
      if s < 4 then 0 else Nat.choose (s - 1) 3 := by
    by_cases hs4 : s < 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs4 h]
      have hbot : LinearMap.ker (gradedQuadAevalMap hf s) = ⊥ := by
        rw [eq_bot_iff]
        rintro p hp
        rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
          gradedQuadAevalMap_apply] at hp
        have hmem : p.1 ∈ Ideal.span {specialThreeFourQuartic k} := by
          rw [← ker_specialThreeFourHom k, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom]
          exact hp
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
        rw [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
        by_contra hp0
        have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hp0 hq
        have hp_deg : p.1.totalDegree = s :=
          ((mem_homogeneousSubmodule s _).mp p.2).totalDegree hp0
        have hd := congrArg totalDegree hq
        rw [hp_deg, totalDegree_mul_of_isDomain (specialThreeFourQuartic_ne_zero k) hq0,
          (isHomogeneous_specialThreeFourQuartic k).totalDegree
            (specialThreeFourQuartic_ne_zero k)] at hd
        omega
      rw [hbot, finrank_bot]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs4]
      have hge4 : 4 ≤ s := Nat.le_of_not_lt hs4
      let mulH₀ : homogeneousSubmodule (Fin 4) k (s - 4) →ₗ[k]
          LinearMap.ker (gradedQuadAevalMap hf s) :=
        { toFun := fun q ↦ ⟨⟨specialThreeFourQuartic k * q.1,
            (mem_homogeneousSubmodule s _).mpr <| by
              have hhom := (isHomogeneous_specialThreeFourQuartic k).mul
                ((mem_homogeneousSubmodule (s - 4) _).mp q.2)
              rwa [show 4 + (s - 4) = s by omega] at hhom⟩, by
            rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
              gradedQuadAevalMap_apply, map_mul]
            change specialThreeFourHom k (specialThreeFourQuartic k) * _ = 0
            rw [specialThreeFourHom_quartic, zero_mul]⟩
          map_add' := fun q₁ q₂ ↦ Subtype.ext <| Subtype.ext (mul_add _ _ _)
          map_smul' := fun c q ↦ Subtype.ext <| Subtype.ext <|
            mul_smul_comm c (specialThreeFourQuartic k) q.1 }
      have hbij : Function.Bijective mulH₀ := by
        refine ⟨fun q₁ q₂ heq ↦ Subtype.ext ?_, fun ⟨p, hp⟩ ↦ ?_⟩
        · have h := congrArg (fun x : LinearMap.ker (gradedQuadAevalMap hf s) ↦
            (x.1 : MvPolynomial (Fin 4) k)) heq
          exact mul_left_cancel₀ (specialThreeFourQuartic_ne_zero k) h
        · rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
            gradedQuadAevalMap_apply] at hp
          have hmem : p.1 ∈ Ideal.span {specialThreeFourQuartic k} := by
            rw [← ker_specialThreeFourHom k, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
              AlgHom.coe_toRingHom]
            exact hp
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
          have hq_mem : q ∈ homogeneousSubmodule (Fin 4) k (s - 4) := by
            rw [mem_homogeneousSubmodule]
            by_cases hp0 : p.1 = 0
            · have hq0 : q = 0 := by
                rcases mul_eq_zero.mp (hq.symm.trans hp0) with h | h
                · exact absurd h (specialThreeFourQuartic_ne_zero k)
                · exact h
              rw [hq0]; exact isHomogeneous_zero _ _ _
            · have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hp0 hq
              have hp_hom := (mem_homogeneousSubmodule s _).mp p.2
              have hq_hom := (hq ▸ hp_hom).of_mul_right (specialThreeFourQuartic_ne_zero k)
              have hd := congrArg totalDegree hq
              rw [hp_hom.totalDegree hp0,
                totalDegree_mul_of_isDomain (specialThreeFourQuartic_ne_zero k) hq0,
                (isHomogeneous_specialThreeFourQuartic k).totalDegree
                  (specialThreeFourQuartic_ne_zero k)] at hd
              rwa [show q.totalDegree = s - 4 by omega] at hq_hom
          exact ⟨⟨q, hq_mem⟩, Subtype.ext <| Subtype.ext hq.symm⟩
      rw [← (LinearEquiv.ofBijective mulH₀ hbij).finrank_eq,
        TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
        four_multichoose_eq_choose, show s - 4 + 3 = s - 1 by omega]
  have hdiff := choose_two_mul_add_two_sub_three_four hs
  omega

end SpecializedThreeFour

end Papers.arxiv_2311_02860
