module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy Richard Bossoto, "A New Hyperbola based Approach to factoring Integers",
   arXiv:2304.07474v1, https://arxiv.org/abs/2304.07474v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Int.Sqrt
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Papers.arxiv_2304_07474.CurveTransformations
public import Papers.arxiv_2304_07474.HyperbolaGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Reconstruction, Factorization Algorithm, and Torsion on $E_w$

This module formalizes the Section 2 backward reconstruction algorithm, Diophantine integrality
characterization, counterexamples, and $2$-torsion/node classification of Gilda Rech
Bansimba, Regis Freguin Babindamana, and Basile Guy Richard Bossoto, *"A New Hyperbola based
Approach to factoring Integers"* (`arXiv:2304.07474v1`) in Lean under standard Lean axioms.

## Main declarations

- **Integrality on $J_Q(X, Z)$** (`Hyperbo_approach.tex`, lines 525–540):
  `jacobiQuarticPolyZ`, `jacobiQuarticPolyZ_monic`, `jacobiQuarticPolyZ_map`,
  `jacobiQuarticPoly_rational_root_dvd`, `jacobiQuarticPoly_exists_int_root_dvd`, `jacobi_at_e`,
  `jacobi_Z_isInt_of_X_isInt`, `jacobi_posBranch_int_square_iff`,
  `jacobi_posBranch_yields_semiprime_pair_iff`.
- **4-step backward reconstruction and diagram** (`Hyperbo_approach.tex`, lines 671–715):
  `backwardStep1`, `backwardStep2`, `backwardStep3`, `backwardToR`, `forwardFromR`,
  `recoverAbscissaPair`, `backwardToR_mem_quarticR`, `ntsukunu_repaired`,
  `ntsukunu_repaired_iff`, `forwardFromR_backwardToR`, `backwardToR_forwardFromR`,
  `semiprime_diagram_roundTrip`.
- **Counterexamples**: `erratum_jacobi_posBranch_counterexample`,
  `erratum_ntsukunu_nonreal_roots`, `erratum_ntsukunu_P0_P4_trivial_gcd`,
  `erratum_ntsukunu_node_zero_div`.
- **Rational $2$-torsion, singular node, and numerical examples** (`Hyperbo_approach.tex`, lines
  579–583 and 716–724): `jacobi_X_zero_solutions`, `weierstrassNodePoint`,
  `shortWeierstrassNodePoint`, `weierstrassNodePoint_not_nonsingular`,
  `shortWeierstrassNodePoint_not_nonsingular`, `weierstrassTwoTorsionPoint`,
  `shortWeierstrassTwoTorsionPoint`, `weierstrassTwoTorsionPoint_two_nsmul`,
  `shortWeierstrassTwoTorsionPoint_two_nsmul`,
  `weierstrassTwoMulEPoint_nonsingular_not_two_torsion`, `factorization_example_15`,
  `factorization_example_21`, `factorization_example_35`.
-/

public section

namespace Papers.arxiv_2304_07474

private lemma coprime_add_one (m : ℕ) : Nat.Coprime (m + 1) m :=
  Nat.coprime_of_dvd' fun _ _ hk1 hk2 ↦ by simpa using Nat.dvd_sub hk1 hk2

private lemma pointP0_x (N : ℕ) : (pointP0 N).x = 4 * (N : ℤ) := rfl

private lemma pointP2_x (p q : ℕ) [NeZero q] : (pointP2 p q).x = (p : ℤ) * ((q : ℤ) + 1) ^ 2 := rfl

private lemma pointP3_x (p q : ℕ) [NeZero p] : (pointP3 p q).x = (q : ℤ) * ((p : ℤ) + 1) ^ 2 := rfl

private lemma pointP4_x (N : ℕ) [NeZero N] : (pointP4 N).x = ((N : ℤ) + 1) ^ 2 := rfl

private lemma rat_curve_nonzero {n : ℚ} (hn : 1 < n) :
    (2 : ℚ) ≠ 0 ∧ n ≠ 0 ∧ n ^ 2 - 1 ≠ 0 ∧ n ^ 2 + 1 ≠ 0 ∧ jacobiE n ≠ 0 :=
  ⟨by norm_num, by linarith, by nlinarith, by positivity, (jacobiE_pos n).ne'⟩

/-! ### Rational Root Theorem and Integrality on $J_Q(X, Z)$ -/

section JacobiIntegrality

/-- The monic integer quartic polynomial
$X^4 - 16n X^3 + (2n^4 + 92n^2 + 2) X^2 - (16n^5 + 224n^3 + 16n) X + (n^4 + 14n^2 + 1)^2$
over $\mathbb{Z}$. -/
@[expose]
noncomputable def jacobiQuarticPolyZ (n : ℤ) : Polynomial ℤ :=
  Polynomial.quarticPoly 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2)

/-- Definitional unfolding of `jacobiQuarticPolyZ`. -/
theorem jacobiQuarticPolyZ_def (n : ℤ) :
    jacobiQuarticPolyZ n =
      Polynomial.quarticPoly 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2) := rfl

/-- Explicit expanded coefficients of `jacobiQuarticPolyZ n`. -/
theorem jacobiQuarticPolyZ_eq (n : ℤ) :
    jacobiQuarticPolyZ n =
      Polynomial.quarticPoly 1 (-16 * n) (2 * n ^ 4 + 92 * n ^ 2 + 2)
        (-(16 * n ^ 5 + 224 * n ^ 3 + 16 * n)) ((n ^ 4 + 14 * n ^ 2 + 1) ^ 2) := rfl

/-- `jacobiQuarticPolyZ n` is monic over $\mathbb{Z}$. -/
theorem jacobiQuarticPolyZ_monic (n : ℤ) : (jacobiQuarticPolyZ n).Monic :=
  Polynomial.monic_quarticPoly_one _ _ _ _

/-- Base-changing `jacobiQuarticPolyZ n` from $\mathbb{Z}$ to $\mathbb{Q}$ yields
`jacobiQuarticPoly (n : ℚ)`. -/
theorem jacobiQuarticPolyZ_map (n : ℤ) :
    (jacobiQuarticPolyZ n).map (Int.castRingHom ℚ) = jacobiQuarticPoly (n : ℚ) := by
  rw [jacobiQuarticPolyZ_def, jacobiQuarticPoly_def, Polynomial.quarticPoly_def,
    Polynomial.quarticPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def]
  simp only [map_one, map_neg, map_add, map_mul, map_pow, map_ofNat, eq_intCast]

/-- By the Rational Root Theorem, every rational root $X \in \mathbb{Q}$ of
`jacobiQuarticPoly (n : ℚ)` is an integer dividing $(n^4 + 14n^2 + 1)^2$. -/
theorem jacobiQuarticPoly_rational_root_dvd (n : ℤ) {X : ℚ}
    (hX : (jacobiQuarticPoly (n : ℚ)).IsRoot X) :
    IsLocalization.IsInteger ℤ X ∧ X.num ∣ (n ^ 4 + 14 * n ^ 2 + 1) ^ 2 := by
  have halg : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext fun z ↦ eq_intCast _ z
  have haeval : Polynomial.aeval X (jacobiQuarticPolyZ n) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, halg, jacobiQuarticPolyZ_map,
      Polynomial.IsRoot.eq_zero hX]
  have hint : IsLocalization.IsInteger ℤ X :=
    isInteger_of_is_root_of_monic (jacobiQuarticPolyZ_monic n) haeval
  have hdvd : IsFractionRing.num ℤ X ∣ (jacobiQuarticPolyZ n).coeff 0 :=
    num_dvd_of_is_root haeval
  obtain ⟨k, hk⟩ := hint
  have hk' : (k : ℚ) = X := by simpa [halg] using hk
  refine ⟨⟨k, hk⟩, ?_⟩
  have hden_ne : (IsFractionRing.den ℤ X : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hmk : ((IsFractionRing.num ℤ X : ℤ) : ℚ) / ((IsFractionRing.den ℤ X : ℤ) : ℚ) =
      (k : ℚ) := by simpa [hk'] using IsFractionRing.mk'_num_den' ℤ X
  have hmulZ : IsFractionRing.num ℤ X = k * (IsFractionRing.den ℤ X : ℤ) :=
    Int.cast_injective (α := ℚ)
      (by rw [Int.cast_mul]; exact (div_eq_iff (Int.cast_ne_zero.mpr hden_ne)).mp hmk)
  have hcoeff : (jacobiQuarticPolyZ n).coeff 0 = (n ^ 4 + 14 * n ^ 2 + 1) ^ 2 := by
    rw [jacobiQuarticPolyZ_eq, Polynomial.coeff_quarticPoly_zero]
  rw [← hk', Rat.num_intCast, ← hcoeff]
  exact dvd_trans ⟨(IsFractionRing.den ℤ X : ℤ), hmulZ⟩ hdvd

/-- Integer-witness form of `jacobiQuarticPoly_rational_root_dvd`: any rational root of
`jacobiQuarticPoly (n : ℚ)` equals `(k : ℚ)` for some $k \in \mathbb{Z}$ dividing
$(n^4 + 14n^2 + 1)^2$. -/
theorem jacobiQuarticPoly_exists_int_root_dvd (n : ℤ) {X : ℚ}
    (hX : (jacobiQuarticPoly (n : ℚ)).IsRoot X) :
    ∃ k : ℤ, X = (k : ℚ) ∧ k ∣ (n ^ 4 + 14 * n ^ 2 + 1) ^ 2 := by
  obtain ⟨⟨k, hk⟩, hdvd⟩ := jacobiQuarticPoly_rational_root_dvd n hX
  have hk' : (k : ℚ) = X := by simpa using hk
  refine ⟨k, hk'.symm, by rwa [← hk', Rat.num_intCast] at hdvd⟩

/-- At $X = n^4 + 14n^2 + 1$, both $Z = \pm (n^4 + 14n^2 - 8n + 2)(n^4 + 14n^2 + 1)$ satisfy
`JacobiEquation n X Z`. -/
theorem jacobi_at_e {R : Type*} [CommRing R] (n : R) :
    let X : R := n ^ 4 + 14 * n ^ 2 + 1
    let Z : R := (n ^ 4 + 14 * n ^ 2 - 8 * n + 2) * (n ^ 4 + 14 * n ^ 2 + 1)
    JacobiEquation n X Z ∧ JacobiEquation n X (-Z) := by
  intro X Z
  rw [jacobiEquation_iff, jacobiEquation_iff,
    jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def]
  constructor <;> dsimp only [X, Z] <;> ring1

private lemma rat_isInt_of_sq_eq_int {Z : ℚ} {k : ℤ} (hZ : Z ^ 2 = (k : ℚ)) :
    ∃ m : ℤ, Z = (m : ℚ) := by
  have haeval : Polynomial.aeval Z (Polynomial.X ^ 2 - Polynomial.C k : Polynomial ℤ) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, hZ, sub_self]
  obtain ⟨m, hm⟩ :=
    isInteger_of_is_root_of_monic (Polynomial.monic_X_pow_sub_C k (by decide)) haeval
  exact ⟨m, by simpa using hm.symm⟩

/-- For $n \in \mathbb{Z}$, if $(X, Z) \in \mathbb{Q} \times \mathbb{Q}$ satisfies
`JacobiEquation (n : ℚ) X Z` and $X$ is an integer, then $Z$ is also an integer. -/
theorem jacobi_Z_isInt_of_X_isInt (n : ℤ) {X Z : ℚ}
    (hJ : JacobiEquation (n : ℚ) X Z) (hX : ∃ x : ℤ, X = (x : ℚ)) :
    ∃ z : ℤ, Z = (z : ℚ) := by
  obtain ⟨x, rfl⟩ := hX
  rw [jacobiEquation_iff, jacobiRHS_eq_sq, jacobiE_def] at hJ
  have hsq : Z ^ 2 = (((x ^ 2 - 8 * n * x + (n ^ 4 + 14 * n ^ 2 + 1)) ^ 2 : ℤ) : ℚ) := by
    push_cast; exact hJ
  exact rat_isInt_of_sq_eq_int hsq

private lemma int_mul_eq_semiprime_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {d₁ d₂ : ℤ} (hmul : d₁ * d₂ = (p : ℤ) * (q : ℤ)) :
    (d₁ = 1 ∧ d₂ = (p : ℤ) * (q : ℤ)) ∨
    (d₁ = (p : ℤ) * (q : ℤ) ∧ d₂ = 1) ∨
    (d₁ = q ∧ d₂ = p) ∨
    (d₁ = p ∧ d₂ = q) ∨
    (d₁ = -1 ∧ d₂ = -((p : ℤ) * (q : ℤ))) ∨
    (d₁ = -((p : ℤ) * (q : ℤ)) ∧ d₂ = -1) ∨
    (d₁ = -q ∧ d₂ = -p) ∨
    (d₁ = -p ∧ d₂ = -q) := by
  have hpos_cases : ∀ {a b : ℤ}, 0 < a → 0 < b → a * b = (p : ℤ) * (q : ℤ) →
      (a = 1 ∧ b = (p : ℤ) * (q : ℤ)) ∨ (a = (p : ℤ) * (q : ℤ) ∧ b = 1) ∨
      (a = q ∧ b = p) ∨ (a = p ∧ b = q) := by
    intro a b ha hb hab
    have hmulZ : (a.toNat : ℤ) * (b.toNat : ℤ) = (p : ℤ) * (q : ℤ) := by
      rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le, hab]
    have hmulN : a.toNat * b.toNat = p * q := by exact_mod_cast hmulZ
    obtain ⟨a₁, a₂, ha₁, ha₂, ha_eq⟩ := Nat.dvd_mul.mp ⟨b.toNat, hmulN.symm⟩
    rcases (Nat.dvd_prime hp).mp ha₁ with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp ha₂ with rfl | rfl
    · simp only [one_mul] at ha_eq
      have : b.toNat = p * q := by simpa [← ha_eq] using hmulN
      exact Or.inl ⟨by omega, by omega⟩
    · simp only [one_mul] at ha_eq
      have : b.toNat = p := by nlinarith [hq.pos]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · simp only [mul_one] at ha_eq
      have : b.toNat = q := Nat.mul_left_cancel hp.pos (by simpa [← ha_eq] using hmulN)
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · have : b.toNat = 1 :=
        Nat.mul_left_cancel (mul_pos hp.pos hq.pos) (by simpa [ha_eq] using hmulN)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hpq_pos : (0 : ℤ) < (p : ℤ) * (q : ℤ) :=
    mul_pos (Int.natCast_pos.mpr hp.pos) (Int.natCast_pos.mpr hq.pos)
  have hd1 : d₁ ≠ 0 := fun h => by simp [h, hp.ne_zero, hq.ne_zero] at hmul
  have hd2 : d₂ ≠ 0 := fun h => by simp [h, hp.ne_zero, hq.ne_zero] at hmul
  rcases lt_or_gt_of_ne hd1 with h1 | h1 <;> rcases lt_or_gt_of_ne hd2 with h2 | h2
  · rcases hpos_cases (by omega : 0 < -d₁) (by omega : 0 < -d₂) (by linarith) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [neg_eq_iff_eq_neg] at ha hb <;> tauto
  · have : d₁ * d₂ < 0 := mul_neg_of_neg_of_pos h1 h2; linarith
  · have : d₁ * d₂ < 0 := mul_neg_of_pos_of_neg h1 h2; linarith
  · rcases hpos_cases h1 h2 hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> tauto

private lemma posBranch_int_square_cases (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) {X Y : ℤ}
    (hpar : ((p * q : ℕ) + 1 : ℤ) ^ 2 * Y =
      ((p * q : ℕ) : ℤ) * (X + (((p * q : ℕ) : ℤ) - 1) ^ 2) ^ 2)
    (hX : 0 < X) (hY : 0 < Y) (hsq : IsSquare (X ^ 2 - 4 * Y)) :
    (X = (pointP2 p q).x + (pointP3 p q).x ∧ Y = (pointP2 p q).x * (pointP3 p q).x) ∨
    (X = (pointP0 (p * q)).x + (pointP4 (p * q)).x ∧
      Y = (pointP0 (p * q)).x * (pointP4 (p * q)).x) := by
  set n : ℤ := ((p * q : ℕ) : ℤ)
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hn_pos : 0 < n := Int.natCast_pos.mpr (mul_pos hp.pos hq.pos)
  have hn1_ne : n - 1 ≠ 0 := by
    have : (6 : ℤ) ≤ n := by dsimp only [n]; exact_mod_cast (by nlinarith : 6 ≤ p * q)
    omega
  have hn_add_ne : (n + 1 : ℤ) ≠ 0 := by omega
  have hcop : IsCoprime ((n + 1) ^ 2) n := by
    dsimp only [n]
    exact_mod_cast (coprime_add_one (p * q)).pow_left 2
  obtain ⟨k₁, hk₁_mul⟩ : n ∣ Y := hcop.symm.dvd_of_dvd_mul_left ⟨(X + (n - 1) ^ 2) ^ 2, hpar⟩
  rcases hk₁_mul with rfl
  have hk₁_eq : (n + 1) ^ 2 * k₁ = (X + (n - 1) ^ 2) ^ 2 :=
    mul_left_cancel₀ hn_pos.ne' (by linear_combination hpar)
  have hk₁_rat : (((X + (n - 1) ^ 2 : ℤ) : ℚ) / ((n + 1 : ℤ) : ℚ)) ^ 2 = (k₁ : ℚ) := by
    have hneQ : ((n + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn_add_ne
    have hk₁Q : ((n + 1 : ℤ) : ℚ) ^ 2 * (k₁ : ℚ) = ((X + (n - 1) ^ 2 : ℤ) : ℚ) ^ 2 := by
      exact_mod_cast hk₁_eq
    field_simp
    linear_combination -hk₁Q
  obtain ⟨k, hkQ⟩ := rat_isInt_of_sq_eq_int hk₁_rat
  have hX_eq : X = k * (n + 1) - (n - 1) ^ 2 := by
    have hneQ : ((n + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn_add_ne
    have hXQ : ((X + (n - 1) ^ 2 : ℤ) : ℚ) = ((k * (n + 1) : ℤ) : ℚ) := by
      rw [Int.cast_mul, ← hkQ, div_mul_cancel₀ _ hneQ]
    linarith [Int.cast_injective hXQ]
  have hk₁_sq : k₁ = k ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 hn_add_ne) (by rw [hk₁_eq, hX_eq]; ring)
  set m : ℤ := k - (n + 1)
  have hXm : X = m * (n + 1) + 4 * n := by dsimp only [m]; linarith
  have hYm : n * k₁ = (m + n + 1) ^ 2 * n := by rw [hk₁_sq]; dsimp only [m]; ring
  obtain ⟨r, hr⟩ := hsq
  have hdisc_id : X ^ 2 - 4 * (n * k₁) = (n - 1) ^ 2 * (m ^ 2 - 4 * n) := by
    rw [hXm, hYm]; ring
  have hm_rat : (((r : ℤ) : ℚ) / ((n - 1 : ℤ) : ℚ)) ^ 2 = ((m ^ 2 - 4 * n : ℤ) : ℚ) := by
    have hneQ : ((n - 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn1_ne
    have hrQ : ((r : ℤ) : ℚ) ^ 2 = ((n - 1 : ℤ) : ℚ) ^ 2 * ((m ^ 2 - 4 * n : ℤ) : ℚ) := by
      rw [sq]
      exact_mod_cast hr.symm.trans hdisc_id
    field_simp
    linear_combination hrQ
  obtain ⟨s, hsQ⟩ := rat_isInt_of_sq_eq_int hm_rat
  have hms : (m - s) * (m + s) = 4 * n := by
    have hsQ' : ((m ^ 2 - 4 * n : ℤ) : ℚ) = ((s ^ 2 : ℤ) : ℚ) := by
      rw [← hm_rat, hsQ, Int.cast_pow]
    linear_combination Int.cast_injective hsQ'
  have hdvd_sub : (2 : ℤ) ∣ m - s := by
    have hev : Even ((m - s) * (m + s)) := even_iff_two_dvd.mpr ⟨2 * n, by linear_combination hms⟩
    rcases Int.even_mul.mp hev with h1 | h2
    · exact even_iff_two_dvd.mp h1
    · obtain ⟨t, ht⟩ := even_iff_two_dvd.mp h2
      exact ⟨t - s, by linear_combination ht⟩
  obtain ⟨d₁, hd₁⟩ := hdvd_sub
  obtain ⟨d₂, hd₂⟩ : (2 : ℤ) ∣ m + s := ⟨d₁ + s, by linarith⟩
  have hd_mul : d₁ * d₂ = (p : ℤ) * (q : ℤ) := by
    have h4 : 4 * (d₁ * d₂) = 4 * ((p : ℤ) * (q : ℤ)) := by
      calc 4 * (d₁ * d₂) = (2 * d₁) * (2 * d₂) := by ring
        _ = (m - s) * (m + s) := by rw [← hd₁, ← hd₂]
        _ = 4 * n := hms
        _ = 4 * ((p : ℤ) * (q : ℤ)) := by simp [n, Nat.cast_mul]
    linarith
  have hm_sum : m = d₁ + d₂ := by linarith
  have hneg_1 : d₁ + d₂ = -(n + 1) → False := by
    intro hm0
    have h0 : n * k₁ = 0 := by rw [hYm, hm_sum, hm0]; ring
    linarith
  have hneg_pq : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b →
      d₁ = -(a : ℤ) → d₂ = -(b : ℤ) → n = (a : ℤ) * (b : ℤ) → False := by
    intro a b ha hb hd1_eq hd2_eq hnab
    have hneg : X = -(a : ℤ) * ((b : ℤ) - 1) ^ 2 - (b : ℤ) * ((a : ℤ) - 1) ^ 2 := by
      rw [hXm, hm_sum, hd1_eq, hd2_eq, hnab]; ring
    have haZ : (0 : ℤ) < a := by omega
    have hbZ : (0 : ℤ) < b := by omega
    have ha1 : (0 : ℤ) < (a : ℤ) - 1 := by omega
    have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
    nlinarith
  rcases int_mul_eq_semiprime_cases hp hq hd_mul with
    ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ |
    ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · right; rw [hXm, hYm, hm_sum, hd1, hd2]
    simp only [pointP0_x, pointP4_x, n, Nat.cast_mul]; constructor <;> ring
  · right; rw [hXm, hYm, hm_sum, hd1, hd2]
    simp only [pointP0_x, pointP4_x, n, Nat.cast_mul]; constructor <;> ring
  · left; rw [hXm, hYm, hm_sum, hd1, hd2]
    simp only [pointP2_x, pointP3_x, n, Nat.cast_mul]; constructor <;> ring
  · left; rw [hXm, hYm, hm_sum, hd1, hd2]
    simp only [pointP2_x, pointP3_x, n, Nat.cast_mul]; constructor <;> ring
  · exact False.elim (hneg_1 (by simp only [n, Nat.cast_mul]; linarith))
  · exact False.elim (hneg_1 (by simp only [n, Nat.cast_mul]; linarith))
  · exact False.elim (hneg_pq hq2 (by omega) hd1 hd2 (by simp [n, mul_comm]))
  · exact False.elim (hneg_pq (by omega) hq2 hd1 hd2 (by simp [n]))

private lemma one_lt_semiprime_rat {p q : ℕ} (hq : q.Prime) (hqp : q < p) :
    (1 : ℚ) < ((p * q : ℕ) : ℚ) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : 3 ≤ p := by omega
  exact_mod_cast (by nlinarith : 1 < p * q)

private lemma parab_eq_of_jacobi_pos {n X Z : ℚ} (hn : 1 < n)
    (hJ : JacobiEquation n X Z) (hZ : 0 < Z) :
    (n + 1) ^ 2 * isoJacobiToRY n X Z = n * (X + (n - 1) ^ 2) ^ 2 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hn2 : n ^ 2 + 1 ≠ 0 := by positivity
  set Y := isoJacobiToRY n X Z
  have hR : quarticR n X Y = 0 := (jacobiEquation_iff_quarticR_eq_zero h2 hn0 hn1 hn2 X Z).mp hJ
  have hrt := congrArg Prod.snd (isoRToJacobi_isoJacobiToR h2 hn0 hn1 hn2 (X, Z))
  simp only [isoRToJacobi_snd, isoJacobiToR_fst, isoJacobiToR_snd] at hrt
  have hZ_pos : 0 < isoRToJacobiZ n X Y := by
    change isoRToJacobiZ n X Y = Z at hrt
    rwa [hrt]
  have hpar := (parabolic_equation_repaired hn hR hZ_pos).2
  have hn_add : n + 1 ≠ 0 := by linarith
  rw [hpar]
  field_simp

/-- On the positive branch $Z > 0$ of `JacobiEquation (p * q : ℚ) X Z` for distinct primes
$q < p$, setting $Y = \mathrm{isoJacobiToRY}\ (p q)\ X\ Z$, $(X, Y)$ consists of positive integers
with $\mathrm{IsSquare}(X^2 - 4Y)$ if and only if $(X, Y)$ equals either
$(x_{P_2} + x_{P_3}, x_{P_2} x_{P_3})$ or $(x_{P_0} + x_{P_4}, x_{P_0} x_{P_4})$. -/
theorem jacobi_posBranch_int_square_iff (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) {X Z : ℚ}
    (hJ : JacobiEquation ((p * q : ℕ) : ℚ) X Z) (hZ : 0 < Z) :
    let n : ℕ := p * q
    let Y : ℚ := isoJacobiToRY (n : ℚ) X Z
    (∃ x y : ℤ, X = (x : ℚ) ∧ Y = (y : ℚ) ∧ 0 < x ∧ 0 < y ∧
      IsSquare (x ^ 2 - 4 * y)) ↔
    ((X, Y) = ((((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ),
        (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)) ∨
     (X, Y) = ((((pointP0 n).x + (pointP4 n).x : ℤ) : ℚ),
        (((pointP0 n).x * (pointP4 n).x : ℤ) : ℚ))) := by
  intro n Y
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (mul_pos hp.pos hq.pos)
  have hnQ : (1 : ℚ) < (n : ℚ) := one_lt_semiprime_rat hq hqp
  constructor
  · rintro ⟨x, y, hxQ, hyQ, hx, hy, hsq⟩
    have hparQ : ((n : ℚ) + 1) ^ 2 * Y = (n : ℚ) * (X + ((n : ℚ) - 1) ^ 2) ^ 2 :=
      parab_eq_of_jacobi_pos hnQ hJ hZ
    rw [hxQ, hyQ] at hparQ
    have hparZ : ((n : ℤ) + 1) ^ 2 * y = (n : ℤ) * (x + ((n : ℤ) - 1) ^ 2) ^ 2 := by
      exact_mod_cast hparQ
    rcases posBranch_int_square_cases p q hp hq hqp hparZ hx hy hsq with
      ⟨hx23, hy23⟩ | ⟨hx04, hy04⟩
    · left; ext <;> dsimp only
      · rw [hxQ, hx23]
      · rw [hyQ, hy23]
    · right; ext <;> dsimp only
      · rw [hxQ, hx04]
      · rw [hyQ, hy04]
  · rintro (h23 | h04)
    · have hx2 := (pointP2 p q).hx
      have hx3 := (pointP3 p q).hx
      refine ⟨(pointP2 p q).x + (pointP3 p q).x, (pointP2 p q).x * (pointP3 p q).x,
        congrArg Prod.fst h23, congrArg Prod.snd h23, by linarith, by nlinarith,
        ⟨(pointP2 p q).x - (pointP3 p q).x, by ring⟩⟩
    · have hx0 := (pointP0 n).hx
      have hx4 := (pointP4 n).hx
      refine ⟨(pointP0 n).x + (pointP4 n).x, (pointP0 n).x * (pointP4 n).x,
        congrArg Prod.fst h04, congrArg Prod.snd h04, by linarith, by nlinarith,
        ⟨(pointP0 n).x - (pointP4 n).x, by ring⟩⟩

/-- On the positive branch $Z > 0$ of `JacobiEquation (p * q : ℚ) X Z` for distinct primes
$q < p$, setting $Y = \mathrm{isoJacobiToRY}\ (p q)\ X\ Z$, $(X, Y)$ equals
$(x_{P_2} + x_{P_3}, x_{P_2} x_{P_3})$ if and only if $(X, Y)$ are positive integers with
$\mathrm{IsSquare}(X^2 - 4Y)$ and $X < (p q)^2 + 6 p q + 1$. -/
theorem jacobi_posBranch_yields_semiprime_pair_iff (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) {X Z : ℚ}
    (hJ : JacobiEquation ((p * q : ℕ) : ℚ) X Z) (hZ : 0 < Z) :
    let n : ℕ := p * q
    let Y : ℚ := isoJacobiToRY (n : ℚ) X Z
    (X, Y) = ((((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ),
        (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)) ↔
      (∃ x y : ℤ, X = (x : ℚ) ∧ Y = (y : ℚ) ∧ 0 < x ∧ 0 < y ∧
        IsSquare (x ^ 2 - 4 * y) ∧ x < (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1) := by
  intro n Y
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hiff := jacobi_posBranch_int_square_iff p q hp hq hqp hJ hZ
  dsimp only at hiff
  constructor
  · intro h23
    obtain ⟨x, y, hxQ, hyQ, hx, hy, hsq⟩ := hiff.mpr (Or.inl h23)
    refine ⟨x, y, hxQ, hyQ, hx, hy, hsq, ?_⟩
    have hxZ : x = (pointP2 p q).x + (pointP3 p q).x :=
      Int.cast_injective (hxQ.symm.trans (congrArg Prod.fst h23))
    rw [hxZ]
    have hdiff : (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1 - ((pointP2 p q).x + (pointP3 p q).x) =
        ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((p : ℤ) * (q : ℤ) + 1) := by
      simp only [pointP2_x, pointP3_x, n, Nat.cast_mul]; ring
    have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by omega
    have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
    have hpq1 : (0 : ℤ) < (p : ℤ) * (q : ℤ) + 1 := by positivity
    linarith [mul_pos (mul_pos hp1 hq1) hpq1]
  · rintro ⟨x, y, hxQ, hyQ, hx, hy, hsq, hlt⟩
    rcases hiff.mp ⟨x, y, hxQ, hyQ, hx, hy, hsq⟩ with h23 | h04
    · exact h23
    · exfalso
      have hxZ : x = (pointP0 n).x + (pointP4 n).x :=
        Int.cast_injective (hxQ.symm.trans (congrArg Prod.fst h04))
      have hsum : (pointP0 n).x + (pointP4 n).x = (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1 := by
        simp only [pointP0_x, pointP4_x]; ring
      linarith

end JacobiIntegrality

/-! ### 4-Step Backward Reconstruction, Theorem `ntsukunu`, and Commutative Diagram -/

section BackwardAlgorithm

section FieldMaps

variable {K : Type*} [Field K]

/-- First backward step $\mathcal{K}^{-1} : E_{k \neq 2, 3}(X', Y) \to E_w(x, y)$. -/
@[expose]
def backwardStep1 (n : K) (p : K × K) : K × K := isoShortToWeierstrass n p

/-- Definitional unfolding of `backwardStep1`. -/
theorem backwardStep1_def (n : K) (p : K × K) :
    backwardStep1 n p = isoShortToWeierstrass n p := rfl

/-- Evaluation of `backwardStep1` as `isoShortToWeierstrass`. -/
@[simp, grind =] theorem backwardStep1_apply (n : K) (p : K × K) :
    backwardStep1 n p = isoShortToWeierstrass n p := rfl

/-- Second backward step $\mathcal{J}^{-1} : E_w(x, y) \to J_Q(X, Z)$. -/
@[expose]
def backwardStep2 (n : K) (p : K × K) : K × K := mapWeierstrassToJacobi n p

/-- Definitional unfolding of `backwardStep2`. -/
theorem backwardStep2_def (n : K) (p : K × K) :
    backwardStep2 n p = mapWeierstrassToJacobi n p := rfl

/-- Evaluation of `backwardStep2` as `mapWeierstrassToJacobi`. -/
@[simp, grind =] theorem backwardStep2_apply (n : K) (p : K × K) :
    backwardStep2 n p = mapWeierstrassToJacobi n p := rfl

/-- Third backward step $\mathcal{I}^{-1} : J_Q(X, Z) \to R_n(X, Y)$. -/
@[expose]
def backwardStep3 (n : K) (p : K × K) : K × K := isoJacobiToR n p

/-- Definitional unfolding of `backwardStep3`. -/
theorem backwardStep3_def (n : K) (p : K × K) :
    backwardStep3 n p = isoJacobiToR n p := rfl

/-- Evaluation of `backwardStep3` as `isoJacobiToR`. -/
@[simp, grind =] theorem backwardStep3_apply (n : K) (p : K × K) :
    backwardStep3 n p = isoJacobiToR n p := rfl

/-- Composite 3-step backward map $\mathcal{I}^{-1} \circ \mathcal{J}^{-1} \circ \mathcal{K}^{-1}$
sending $E_{k \neq 2, 3}(X', Y)$ to $R_n(X, Y)$. -/
@[expose]
def backwardToR (n : K) : K × K → K × K :=
  backwardStep3 n ∘ backwardStep2 n ∘ backwardStep1 n

/-- Definitional unfolding of `backwardToR`. -/
theorem backwardToR_def (n : K) :
    backwardToR n = backwardStep3 n ∘ backwardStep2 n ∘ backwardStep1 n := rfl

/-- Pointwise evaluation of `backwardToR`. -/
@[simp, grind =] theorem backwardToR_apply (n : K) (p : K × K) :
    backwardToR n p = backwardStep3 n (backwardStep2 n (backwardStep1 n p)) := rfl

/-- Composite 3-step forward map $\mathcal{K} \circ \mathcal{J} \circ \mathcal{I}$
sending $R_n(X, Y)$ to $E_{k \neq 2, 3}(X', Y)$. -/
@[expose]
def forwardFromR (n : K) : K × K → K × K :=
  isoWeierstrassToShort n ∘ mapJacobiToWeierstrass n ∘ isoRToJacobi n

/-- Definitional unfolding of `forwardFromR`. -/
theorem forwardFromR_def (n : K) :
    forwardFromR n = isoWeierstrassToShort n ∘ mapJacobiToWeierstrass n ∘ isoRToJacobi n := rfl

/-- Pointwise evaluation of `forwardFromR`. -/
@[simp, grind =] theorem forwardFromR_apply (n : K) (p : K × K) :
    forwardFromR n p = isoWeierstrassToShort n (mapJacobiToWeierstrass n (isoRToJacobi n p)) :=
  rfl

end FieldMaps

/-- Fourth backward step $h^{-1}(X, Y) = \left(\frac{X + \sqrt{X^2 - 4Y}}{2},
\frac{X - \sqrt{X^2 - 4Y}}{2}\right)$, recovering the two integer abscissas from their sum
$X$ and product $Y$. -/
@[expose]
def recoverAbscissaPair (X Y : ℤ) : ℤ × ℤ :=
  ((X + Int.sqrt (X ^ 2 - 4 * Y)) / 2, (X - Int.sqrt (X ^ 2 - 4 * Y)) / 2)

/-- Definitional unfolding of `recoverAbscissaPair`. -/
theorem recoverAbscissaPair_def (X Y : ℤ) :
    recoverAbscissaPair X Y =
      ((X + Int.sqrt (X ^ 2 - 4 * Y)) / 2, (X - Int.sqrt (X ^ 2 - 4 * Y)) / 2) := rfl

/-- First coordinate of `recoverAbscissaPair`. -/
@[simp, grind =] theorem recoverAbscissaPair_fst (X Y : ℤ) :
    (recoverAbscissaPair X Y).1 = (X + Int.sqrt (X ^ 2 - 4 * Y)) / 2 := rfl

/-- Second coordinate of `recoverAbscissaPair`. -/
@[simp, grind =] theorem recoverAbscissaPair_snd (X Y : ℤ) :
    (recoverAbscissaPair X Y).2 = (X - Int.sqrt (X ^ 2 - 4 * Y)) / 2 := rfl

/-- Counterexample showing the literal Proposition (`Hyperbo_approach.tex`, lines 532–535) fails
on the positive branch $Z > 0$ of $J_Q(X, Z)$ without $\mathrm{IsSquare}(X^2 - 4Y)$ and
$X < n^2 + 6n + 1$: at $n = 15 = 5 \cdot 3$, $(28, 51200) \in J_Q$ gives $(X, Y) = (28, 2940) \in
\mathbb{Z}_{>0}^2$ with $\neg\mathrm{IsSquare}(28^2 - 4 \cdot 2940)$ and $\gcd(28, 15) = 1$,
while $(316, 115712) \in J_Q$ gives $(X, Y) = (316, 15360) \in \mathbb{Z}_{>0}^2$ with
$\mathrm{IsSquare}(316^2 - 4 \cdot 15360)$ yet splits into $((P_4)_x, (P_0)_x) = (256, 60)$ with
trivial $\gcd$s ($\gcd(316, 15) = 1$, $\gcd(15360, 15) = 15$, $\gcd(256, 15) = 1$). -/
theorem erratum_jacobi_posBranch_counterexample :
    let n : ℚ := 15
    (JacobiEquation n 28 51200 ∧ (0 : ℚ) < 51200 ∧
      isoJacobiToRY n 28 51200 = ((2940 : ℤ) : ℚ) ∧
      (0 : ℤ) < 28 ∧ (0 : ℤ) < 2940 ∧ ¬ IsSquare ((28 : ℤ) ^ 2 - 4 * 2940) ∧
      Int.gcd 28 15 = 1 ∧ Int.gcd 2940 15 = 15) ∧
    (JacobiEquation n 316 115712 ∧ (0 : ℚ) < 115712 ∧
      isoJacobiToRY n 316 115712 = ((15360 : ℤ) : ℚ) ∧
      (0 : ℤ) < 316 ∧ (0 : ℤ) < 15360 ∧ IsSquare ((316 : ℤ) ^ 2 - 4 * 15360) ∧
      recoverAbscissaPair 316 15360 = ((pointP4 15).x, (pointP0 15).x) ∧
      Int.gcd 316 15 = 1 ∧ Int.gcd 15360 15 = 15 ∧
      Int.gcd (pointP4 15).x 15 = 1 ∧ Int.gcd (pointP0 15).x 15 = 15) := by
  intro n
  refine ⟨⟨?_, by norm_num, ?_, by decide, by decide, ?_, by decide, by decide⟩,
    ⟨?_, by norm_num, ?_, by decide, by decide, ⟨196, by decide⟩, ?_,
      by decide, by decide, by decide, by decide⟩⟩
  · rw [jacobiEquation_iff, jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def]; norm_num [n]
  · rw [isoJacobiToRY_def]; norm_num [n]
  · rintro ⟨s, hs⟩; nlinarith
  · rw [jacobiEquation_iff, jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def]; norm_num [n]
  · rw [isoJacobiToRY_def]; norm_num [n]
  · have hsqrt : Int.sqrt ((316 : ℤ) ^ 2 - 4 * 15360) = 196 := by
      rw [show (316 : ℤ) ^ 2 - 4 * 15360 = 196 * 196 by norm_num, Int.sqrt_eq]; norm_num
    ext
    · rw [recoverAbscissaPair_fst, hsqrt, pointP4_x]; norm_num
    · rw [recoverAbscissaPair_snd, hsqrt, pointP0_x]; norm_num

private lemma backward_jacobi_of_short {n X' Y' : ℚ} (hn : 1 < n)
    (hEq : (shortWeierstrassModel n).toAffine.Equation X' Y')
    (hy : (isoShortToWeierstrass n (X', Y')).2 ≠ 0) :
    let q := mapWeierstrassToJacobi n (isoShortToWeierstrass n (X', Y'))
    JacobiEquation n q.1 q.2 ∧ 0 < q.2 ∧ q.1 ≠ 0 ∧
      (weierstrassModel n).toAffine.Equation
        (isoShortToWeierstrass n (X', Y')).1 (isoShortToWeierstrass n (X', Y')).2 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  set p := isoShortToWeierstrass n (X', Y')
  have hEqW : (weierstrassModel n).toAffine.Equation p.1 p.2 := by
    rw [equation_shortWeierstrass_iff n p, isoWeierstrassToShort_isoShortToWeierstrass]
    exact hEq
  have hx : p.1 ≠ -(weierstrassModel n).a₂ :=
    x_ne_neg_a₂_of_weierstrassModel_equation hEqW hy
  have hbij :
      Set.BijOn (mapWeierstrassToJacobi n)
        {p : ℚ × ℚ | (weierstrassModel n).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
          p.1 ≠ -(weierstrassModel n).a₂}
        {p : ℚ × ℚ | JacobiEquation n p.1 p.2 ∧ p.1 ≠ 0 ∧
          WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n)
            p.1 p.2 ≠ 0} :=
    WeierstrassCurve.bijOn_weierstrassToQuartic h2 he
  obtain ⟨hJ, hX0, _⟩ := hbij.mapsTo (x := p) ⟨hEqW, hy, hx⟩
  exact ⟨hJ, mapWeierstrassToJacobi_snd_pos hn hEqW hy, hX0, hEqW⟩

/-- For $n > 1$ over $\mathbb{Q}$, any point $(X', Y')$ on `shortWeierstrassModel n` with
$(\mathrm{isoShortToWeierstrass}\ n\ (X', Y')).2 \neq 0$ maps under `backwardToR n` into a
solution of `quarticR n _ _ = 0`. -/
theorem backwardToR_mem_quarticR {n X' Y' : ℚ} (hn : 1 < n)
    (hEq : (shortWeierstrassModel n).toAffine.Equation X' Y')
    (hy : (isoShortToWeierstrass n (X', Y')).2 ≠ 0) :
    quarticR n (backwardToR n (X', Y')).1 (backwardToR n (X', Y')).2 = 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hn2 : n ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨hJ, _, _, _⟩ := backward_jacobi_of_short hn hEq hy
  simp only [backwardToR_apply, backwardStep1_apply, backwardStep2_apply, backwardStep3_apply,
    isoJacobiToR_fst, isoJacobiToR_snd]
  exact (jacobiEquation_iff_quarticR_eq_zero h2 hn0 hn1 hn2 _ _).mp hJ

private lemma semiprime_abscissa_gcd (p q : ℕ) [NeZero p] [NeZero q]
    (hq : q.Prime) (hqp : q < p) :
    (pointP2 p q).x < (pointP3 p q).x ∧
      Int.gcd (pointP3 p q).x ((p * q : ℕ) : ℤ) = q ∧
      Int.gcd (pointP2 p q).x ((p * q : ℕ) : ℤ) = p := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hlt : (pointP2 p q).x < (pointP3 p q).x := by
    have hdiff : (pointP3 p q).x - (pointP2 p q).x =
        ((p : ℤ) - (q : ℤ)) * ((p : ℤ) * (q : ℤ) - 1) := by
      simp only [pointP2_x, pointP3_x]; ring
    have hpq_sub : (0 : ℤ) < (p : ℤ) - (q : ℤ) := by omega
    have hpq_mul : (0 : ℤ) < (p : ℤ) * (q : ℤ) - 1 := by
      have : (6 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by exact_mod_cast (by nlinarith : 6 ≤ p * q)
      omega
    linarith [mul_pos hpq_sub hpq_mul]
  have hgcd3 : Int.gcd (pointP3 p q).x ((p * q : ℕ) : ℤ) = q := by
    have hx3 : (pointP3 p q).x = ((q * (p + 1) ^ 2 : ℕ) : ℤ) := by
      simp only [pointP3_x]; push_cast; ring
    have hmul : ((p * q : ℕ) : ℤ) = ((q * p : ℕ) : ℤ) := by rw [mul_comm]
    rw [hx3, hmul, Int.gcd_natCast_natCast, Nat.gcd_mul_left,
      (coprime_add_one p).pow_left 2, mul_one]
  have hgcd2 : Int.gcd (pointP2 p q).x ((p * q : ℕ) : ℤ) = p := by
    have hx2 : (pointP2 p q).x = ((p * (q + 1) ^ 2 : ℕ) : ℤ) := by
      simp only [pointP2_x]; push_cast; ring
    rw [hx2, Int.gcd_natCast_natCast, Nat.gcd_mul_left,
      (coprime_add_one q).pow_left 2, mul_one]
  exact ⟨hlt, hgcd3, hgcd2⟩

private lemma recoverAbscissaPair_semiprime (p q : ℕ) [NeZero p] [NeZero q]
    (hq : q.Prime) (hqp : q < p) :
    let X := (pointP2 p q).x + (pointP3 p q).x
    let Y := (pointP2 p q).x * (pointP3 p q).x
    let pair := recoverAbscissaPair X Y
    pair = ((pointP3 p q).x, (pointP2 p q).x) ∧
      Int.sqrt (pair.1 ^ 2 - 4 * ((p * q : ℕ) : ℤ) * pair.1) = (pointP3 p q).y ∧
      Int.sqrt (pair.2 ^ 2 - 4 * ((p * q : ℕ) : ℤ) * pair.2) = (pointP2 p q).y ∧
      Int.gcd pair.1 ((p * q : ℕ) : ℤ) = q ∧
      Int.gcd pair.2 ((p * q : ℕ) : ℤ) = p := by
  intro X Y pair
  obtain ⟨hlt, hgcd3, hgcd2⟩ := semiprime_abscissa_gcd p q hq hqp
  have hdisc : X ^ 2 - 4 * Y =
      ((pointP3 p q).x - (pointP2 p q).x) * ((pointP3 p q).x - (pointP2 p q).x) := by
    dsimp only [X, Y]; ring
  have hsqrt : Int.sqrt (X ^ 2 - 4 * Y) = (pointP3 p q).x - (pointP2 p q).x := by
    rw [hdisc, Int.sqrt_eq]
    exact Int.natAbs_of_nonneg (by omega)
  have hpair : pair = ((pointP3 p q).x, (pointP2 p q).x) := by
    ext <;> simp only [pair, recoverAbscissaPair_fst, recoverAbscissaPair_snd, hsqrt, X] <;> omega
  have hy3 : Int.sqrt ((pointP3 p q).x ^ 2 - 4 * ((p * q : ℕ) : ℤ) * (pointP3 p q).x) =
      (pointP3 p q).y := by
    rw [show (pointP3 p q).x ^ 2 - 4 * ((p * q : ℕ) : ℤ) * (pointP3 p q).x =
        (pointP3 p q).y * (pointP3 p q).y by rw [← sq, (pointP3 p q).eq], Int.sqrt_eq]
    exact Int.natAbs_of_nonneg (pointP3 p q).hy
  have hy2 : Int.sqrt ((pointP2 p q).x ^ 2 - 4 * ((p * q : ℕ) : ℤ) * (pointP2 p q).x) =
      (pointP2 p q).y := by
    rw [show (pointP2 p q).x ^ 2 - 4 * ((p * q : ℕ) : ℤ) * (pointP2 p q).x =
        (pointP2 p q).y * (pointP2 p q).y by rw [← sq, (pointP2 p q).eq], Int.sqrt_eq]
    exact Int.natAbs_of_nonneg (pointP2 p q).hy
  rw [hpair]
  exact ⟨rfl, hy3, hy2, hgcd3, hgcd2⟩

/-- Repaired 4-step factorization theorem (`ntsukunu`): for distinct primes $q < p$ with $n = p q$,
any point $(X', Y')$ on `shortWeierstrassModel (n : ℚ)` with
$y = (\mathrm{isoShortToWeierstrass}\ n\ (X', Y')).2 \neq 0$ whose backward image under Steps 1–3
is $((X : \mathbb{Q}), (Y : \mathbb{Q}))$ with $X, Y \in \mathbb{Z}_{>0}$,
$\mathrm{IsSquare}(X^2 - 4Y)$, and $X < n^2 + 6n + 1$ splits under `recoverAbscissaPair X Y`
into $((P_3)_x, (P_2)_x)$, recovering the ordinates of $P_3, P_2 \in \mathcal{B}_n^+(\mathbb{Z})$
and the prime factors $q = \gcd((P_3)_x, n)$ and $p = \gcd((P_2)_x, n)$. -/
theorem ntsukunu_repaired (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) {X' Y' : ℚ}
    (hEq : (shortWeierstrassModel ((p * q : ℕ) : ℚ)).toAffine.Equation X' Y')
    (hy : (isoShortToWeierstrass ((p * q : ℕ) : ℚ) (X', Y')).2 ≠ 0) {X Y : ℤ}
    (hback : backwardToR ((p * q : ℕ) : ℚ) (X', Y') = ((X : ℚ), (Y : ℚ)))
    (hX : 0 < X) (hY : 0 < Y) (hsq : IsSquare (X ^ 2 - 4 * Y))
    (hlt : X < ((p * q : ℕ) : ℤ) ^ 2 + 6 * ((p * q : ℕ) : ℤ) + 1) :
    let n : ℕ := p * q
    let pair := recoverAbscissaPair X Y
    pair = ((pointP3 p q).x, (pointP2 p q).x) ∧
      Int.sqrt (pair.1 ^ 2 - 4 * (n : ℤ) * pair.1) = (pointP3 p q).y ∧
      Int.sqrt (pair.2 ^ 2 - 4 * (n : ℤ) * pair.2) = (pointP2 p q).y ∧
      Int.gcd pair.1 (n : ℤ) = q ∧
      Int.gcd pair.2 (n : ℤ) = p := by
  intro n pair
  have hnQ : (1 : ℚ) < (n : ℚ) := one_lt_semiprime_rat hq hqp
  obtain ⟨hJ, hZ, _, _⟩ := backward_jacobi_of_short hnQ hEq hy
  set qJ := mapWeierstrassToJacobi (n : ℚ) (isoShortToWeierstrass (n : ℚ) (X', Y'))
  have hX_eq : qJ.1 = (X : ℚ) := by
    change (backwardToR (n : ℚ) (X', Y')).1 = (X : ℚ); rw [hback]
  have hY_eq : isoJacobiToRY (n : ℚ) qJ.1 qJ.2 = (Y : ℚ) := by
    change (backwardToR (n : ℚ) (X', Y')).2 = (Y : ℚ); rw [hback]
  have hiff := (jacobi_posBranch_yields_semiprime_pair_iff p q hp hq hqp hJ hZ).mpr
    ⟨X, Y, hX_eq, hY_eq, hX, hY, hsq, hlt⟩
  have hXZ : X = (pointP2 p q).x + (pointP3 p q).x :=
    Int.cast_injective (hX_eq.symm.trans (congrArg Prod.fst hiff))
  have hYZ : Y = (pointP2 p q).x * (pointP3 p q).x :=
    Int.cast_injective (hY_eq.symm.trans (congrArg Prod.snd hiff))
  have hrec := recoverAbscissaPair_semiprime p q hq hqp
  dsimp only at hrec
  simpa [pair, hXZ, hYZ, n] using hrec

/-- Round-trip identity $\mathcal{K} \circ \mathcal{J} \circ \mathcal{I} \circ
\mathcal{I}^{-1} \circ \mathcal{J}^{-1} \circ \mathcal{K}^{-1}(X', Y') = (X', Y')$ over
$\mathbb{Q}$ for $n > 1$ on the locus where
$(\mathrm{isoShortToWeierstrass}\ n\ (X', Y')).2 \neq 0$. -/
theorem forwardFromR_backwardToR {n X' Y' : ℚ} (hn : 1 < n)
    (hEq : (shortWeierstrassModel n).toAffine.Equation X' Y')
    (hy : (isoShortToWeierstrass n (X', Y')).2 ≠ 0) :
    forwardFromR n (backwardToR n (X', Y')) = (X', Y') := by
  obtain ⟨h2, hn0, hn1, hn2, he⟩ := rat_curve_nonzero hn
  obtain ⟨_, _, _, hEqW⟩ := backward_jacobi_of_short hn hEq hy
  have hx : (isoShortToWeierstrass n (X', Y')).1 ≠ -(weierstrassModel n).a₂ :=
    x_ne_neg_a₂_of_weierstrassModel_equation hEqW hy
  simp only [forwardFromR_apply, backwardToR_apply, backwardStep1_apply, backwardStep2_apply,
    backwardStep3_apply]
  rw [isoRToJacobi_isoJacobiToR h2 hn0 hn1 hn2]
  change isoWeierstrassToShort n
      (WeierstrassCurve.quarticToWeierstrass (jacobiC n) (jacobiD n) (jacobiE n)
        (WeierstrassCurve.weierstrassToQuartic (jacobiC n) (jacobiD n) (jacobiE n)
          ((isoShortToWeierstrass n (X', Y')).1, (isoShortToWeierstrass n (X', Y')).2))) =
      (X', Y')
  rw [WeierstrassCurve.quarticToWeierstrass_weierstrassToQuartic h2 he hy hx]
  exact isoWeierstrassToShort_isoShortToWeierstrass n (X', Y')

/-- Round-trip identity $\mathcal{I}^{-1} \circ \mathcal{J}^{-1} \circ \mathcal{K}^{-1} \circ
\mathcal{K} \circ \mathcal{J} \circ \mathcal{I}(X, Y) = (X, Y)$ over $\mathbb{Q}$ for $n > 1$ on
the positive-branch locus $R_n(X, Y) = 0$ with $X \neq 0$ and
$\mathrm{isoRToJacobiZ}\ n\ X\ Y > 0$. -/
theorem backwardToR_forwardFromR {n X Y : ℚ} (hn : 1 < n) (hR : quarticR n X Y = 0)
    (hX : X ≠ 0) (hZ : 0 < isoRToJacobiZ n X Y) :
    backwardToR n (forwardFromR n (X, Y)) = (X, Y) := by
  obtain ⟨h2, hn0, hn1, hn2, he⟩ := rat_curve_nonzero hn
  have hJ : JacobiEquation n X (isoRToJacobiZ n X Y) :=
    (quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2 X Y).mp hR
  have hY : WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n)
      X (isoRToJacobiZ n X Y) ≠ 0 :=
    quarticToWeierstrassY_ne_zero_of_jacobiPlus hn hJ hX hZ
  simp only [backwardToR_apply, forwardFromR_apply, backwardStep1_apply, backwardStep2_apply,
    backwardStep3_apply, isoShortToWeierstrass_isoWeierstrassToShort]
  change isoJacobiToR n
      (WeierstrassCurve.weierstrassToQuartic (jacobiC n) (jacobiD n) (jacobiE n)
        (WeierstrassCurve.quarticToWeierstrass (jacobiC n) (jacobiD n) (jacobiE n)
          (X, isoRToJacobiZ n X Y))) = (X, Y)
  rw [WeierstrassCurve.weierstrassToQuartic_quarticToWeierstrass h2 he hX hY]
  exact isoJacobiToR_isoRToJacobi h2 hn0 hn1 hn2 (X, Y)

private lemma regular_forward_of_posBranch {n X Y : ℚ} (hn : 1 < n)
    (hR : quarticR n X Y = 0) (hX : X ≠ 0) (hZ : 0 < isoRToJacobiZ n X Y) :
    let pJ := isoRToJacobi n (X, Y)
    let pW := mapJacobiToWeierstrass n pJ
    let pS := isoWeierstrassToShort n pW
    JacobiEquation n pJ.1 pJ.2 ∧ 0 < pJ.2 ∧
      (weierstrassModel n).toAffine.Equation pW.1 pW.2 ∧ pW.2 ≠ 0 ∧
      (shortWeierstrassModel n).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass n pS).2 ≠ 0 ∧
      backwardToR n pS = (X, Y) := by
  intro pJ pW pS
  obtain ⟨h2, hn0, hn1, hn2, he⟩ := rat_curve_nonzero hn
  have hJ : JacobiEquation n pJ.1 pJ.2 :=
    (quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2 X Y).mp hR
  have hYW : WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n)
      pJ.1 pJ.2 ≠ 0 :=
    quarticToWeierstrassY_ne_zero_of_jacobiPlus hn hJ hX hZ
  have hpW2 : pW.2 ≠ 0 := hYW
  have hEqW : (weierstrassModel n).toAffine.Equation pW.1 pW.2 :=
    (bijOnJacobiRegToWeierstrassReg h2 he).mapsTo (x := pJ) ⟨hJ, hX, hYW⟩ |>.1
  have hEqS : (shortWeierstrassModel n).toAffine.Equation pS.1 pS.2 :=
    (equation_shortWeierstrass_iff n pW).mp hEqW
  have hyS : (isoShortToWeierstrass n pS).2 ≠ 0 := by
    simpa [pS, isoShortToWeierstrass_isoWeierstrassToShort] using hpW2
  exact ⟨hJ, hZ, hEqW, hpW2, hEqS, hyS, backwardToR_forwardFromR hn hR hX hZ⟩

private lemma semiprime_forward_valid (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let n : ℚ := ((p * q : ℕ) : ℚ)
    let X : ℚ := (((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ)
    let Y : ℚ := (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)
    let pJ := isoRToJacobi n (X, Y)
    let pW := mapJacobiToWeierstrass n pJ
    let pS := isoWeierstrassToShort n pW
    quarticR n X Y = 0 ∧
      JacobiEquation n pJ.1 pJ.2 ∧ 0 < pJ.2 ∧
      (weierstrassModel n).toAffine.Equation pW.1 pW.2 ∧ pW.2 ≠ 0 ∧
      (shortWeierstrassModel n).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass n pS).2 ≠ 0 ∧
      backwardToR n pS = (X, Y) := by
  intro n X Y pJ pW pS
  have hnQ : 1 < n := one_lt_semiprime_rat hq hqp
  obtain ⟨h2, hn0, hn1, hn2, _⟩ := rat_curve_nonzero hnQ
  have hn_posZ : (0 : ℤ) < ((p * q : ℕ) : ℤ) := Int.natCast_pos.mpr (mul_pos hp.pos hq.pos)
  have hx2Z : (0 : ℤ) < (pointP2 p q).x := by linarith [(pointP2 p q).hx]
  have hx3Z : (0 : ℤ) < (pointP3 p q).x := by linarith [(pointP3 p q).hx]
  have hXpos : (0 : ℚ) < X := by dsimp only [X]; exact_mod_cast add_pos hx2Z hx3Z
  have hYpos : (0 : ℚ) < Y := by dsimp only [Y]; exact_mod_cast mul_pos hx2Z hx3Z
  have hR : quarticR n X Y = 0 := by
    rw [quarticR_eq_factor]
    have hfac : (n + 1) ^ 2 * Y = n * (X + (n - 1) ^ 2) ^ 2 := by
      simp only [X, Y, pointP2_x, pointP3_x, n, Nat.cast_mul]; push_cast; ring
    rw [show 16 * n ^ 3 * (X + (n - 1) ^ 2) ^ 2 - 16 * n ^ 2 * (n + 1) ^ 2 * Y = 0 by
      linear_combination -16 * n ^ 2 * hfac, zero_mul]
  have hJ : JacobiEquation n pJ.1 pJ.2 :=
    (quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2 X Y).mp hR
  have hZpos : 0 < isoRToJacobiZ n X Y := by
    rcases (jacobiEquation_iff_eq_or_eq_neg n pJ.1 pJ.2).mp hJ with hplus | hminus
    · change 0 < pJ.2; rw [hplus]; exact jacobiPlus_pos_of_one_lt hnQ pJ.1
    · exfalso
      have hrt := congrArg Prod.snd (isoJacobiToR_isoRToJacobi h2 hn0 hn1 hn2 (X, Y))
      simp only [isoJacobiToR_snd] at hrt
      change isoJacobiToRY n pJ.1 pJ.2 = Y at hrt
      have hY_nonpos : Y ≤ 0 := by
        rw [← hrt, hminus, isoJacobiToRY_def, jacobiE_def]
        have hnum : 32 * n ^ 3 * (n ^ 2 + 1) * (-(pJ.1 ^ 2 - 8 * n * pJ.1 +
            (n ^ 4 + 14 * n ^ 2 + 1))) - (64 * n ^ 4 * pJ.1 ^ 2 -
            (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * pJ.1 +
            (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4)) =
            -32 * n ^ 3 * (n + 1) ^ 2 * (pJ.1 - (n + 1) ^ 2) ^ 2 := by ring
        rw [hnum]
        have hden : 0 < 32 * (n ^ 3 - n) ^ 2 := by
          have : n ^ 3 - n ≠ 0 := by
            rw [show n ^ 3 - n = n * (n ^ 2 - 1) by ring]; exact mul_ne_zero hn0 hn1
          positivity
        have hnum_nonpos : -32 * n ^ 3 * (n + 1) ^ 2 * (pJ.1 - (n + 1) ^ 2) ^ 2 ≤ 0 := by
          have : 0 ≤ 32 * n ^ 3 * (n + 1) ^ 2 * (pJ.1 - (n + 1) ^ 2) ^ 2 := by positivity
          linarith
        exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden.le
      linarith
  exact ⟨hR, regular_forward_of_posBranch hnQ hR hXpos.ne' hZpos⟩

/-- Complete equivalence version of `ntsukunu_repaired`: for distinct primes $q < p$ with
$n = p q$, a point $(X', Y')$ on `shortWeierstrassModel (n : ℚ)` with
$(\mathrm{isoShortToWeierstrass}\ n\ (X', Y')).2 \neq 0$ maps under `backwardToR n` to integers
$(X, Y) \in \mathbb{Z}_{>0}^2$ with $\mathrm{IsSquare}(X^2 - 4Y)$ and $X < n^2 + 6n + 1$
if and only if $(X', Y')$ is the forward image `forwardFromR n ((pointP2 p q).x + (pointP3 p q).x,
(pointP2 p q).x * (pointP3 p q).x)`. -/
theorem ntsukunu_repaired_iff (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) {X' Y' : ℚ}
    (hEq : (shortWeierstrassModel ((p * q : ℕ) : ℚ)).toAffine.Equation X' Y')
    (hy : (isoShortToWeierstrass ((p * q : ℕ) : ℚ) (X', Y')).2 ≠ 0) :
    let n : ℕ := p * q
    (∃ X Y : ℤ, backwardToR (n : ℚ) (X', Y') = ((X : ℚ), (Y : ℚ)) ∧
      0 < X ∧ 0 < Y ∧ IsSquare (X ^ 2 - 4 * Y) ∧
      X < (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1) ↔
    (X', Y') = forwardFromR (n : ℚ)
      ((((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ),
       (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)) := by
  intro n
  have hnQ : (1 : ℚ) < (n : ℚ) := one_lt_semiprime_rat hq hqp
  constructor
  · rintro ⟨X, Y, hback, hX, hY, hsq, hlt⟩
    obtain ⟨hJ, hZ, _, _⟩ := backward_jacobi_of_short hnQ hEq hy
    set qJ := mapWeierstrassToJacobi (n : ℚ) (isoShortToWeierstrass (n : ℚ) (X', Y'))
    have hX_eq : qJ.1 = (X : ℚ) := by
      change (backwardToR (n : ℚ) (X', Y')).1 = (X : ℚ); rw [hback]
    have hY_eq : isoJacobiToRY (n : ℚ) qJ.1 qJ.2 = (Y : ℚ) := by
      change (backwardToR (n : ℚ) (X', Y')).2 = (Y : ℚ); rw [hback]
    have h23 := (jacobi_posBranch_yields_semiprime_pair_iff p q hp hq hqp hJ hZ).mpr
      ⟨X, Y, hX_eq, hY_eq, hX, hY, hsq, hlt⟩
    have hX23 : qJ.1 = (((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ) := congrArg Prod.fst h23
    have hY23 : isoJacobiToRY (n : ℚ) qJ.1 qJ.2 =
        (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ) := congrArg Prod.snd h23
    have hback23 : backwardToR (n : ℚ) (X', Y') =
        ((((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ),
         (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)) := by
      rw [hback]; ext <;> [exact hX_eq.symm.trans hX23; exact hY_eq.symm.trans hY23]
    calc (X', Y') = forwardFromR (n : ℚ) (backwardToR (n : ℚ) (X', Y')) :=
          (forwardFromR_backwardToR hnQ hEq hy).symm
      _ = forwardFromR (n : ℚ) _ := by rw [hback23]
  · intro hXY
    rw [hXY]
    obtain ⟨_, hJ, hZ, _, _, _, _, hback⟩ := semiprime_forward_valid p q hp hq hqp
    set X0 : ℚ := (((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ)
    set Y0 : ℚ := (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)
    obtain ⟨h2, hn0, hn1, hn2, _⟩ := rat_curve_nonzero hnQ
    have hself : (X0, isoJacobiToRY (n : ℚ) X0 (isoRToJacobiZ (n : ℚ) X0 Y0)) = (X0, Y0) :=
      isoJacobiToR_isoRToJacobi h2 hn0 hn1 hn2 (X0, Y0)
    obtain ⟨X, Y, hX_eq, hY_eq, hX, hY, hsq, hlt⟩ :=
      (jacobi_posBranch_yields_semiprime_pair_iff p q hp hq hqp hJ hZ).mp hself
    refine ⟨X, Y, ?_, hX, hY, hsq, hlt⟩
    trans (X0, Y0)
    · exact hback
    · ext <;> [exact hX_eq; exact (congrArg Prod.snd hself).symm.trans hY_eq]

/-- Complete 5-node commutative diagram round-trip for a semiprime $n = p q$ ($q < p$ primes):
starting from $\{P_2, P_3\} \subset \mathcal{B}_n^+(\mathbb{Z})$, the forward maps
$h \to \mathcal{I} \to \mathcal{J} \to \mathcal{K}$ produce valid points on $R_n$, $J_Q$, $E_w$,
and $E_{k \neq 2, 3}$, and the backward maps $\mathcal{K}^{-1} \to \mathcal{J}^{-1} \to
\mathcal{I}^{-1} \to h^{-1}$ invert the chain back to $((P_3)_x, (P_2)_x)$ and recover the prime
factors $q$ and $p$. -/
theorem semiprime_diagram_roundTrip (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let n : ℕ := p * q
    let X0 : ℚ := (((pointP2 p q).x + (pointP3 p q).x : ℤ) : ℚ)
    let Y0 : ℚ := (((pointP2 p q).x * (pointP3 p q).x : ℤ) : ℚ)
    let pJ := isoRToJacobi (n : ℚ) (X0, Y0)
    let pW := mapJacobiToWeierstrass (n : ℚ) pJ
    let pS := isoWeierstrassToShort (n : ℚ) pW
    quarticR (n : ℚ) X0 Y0 = 0 ∧
      JacobiEquation (n : ℚ) pJ.1 pJ.2 ∧ 0 < pJ.2 ∧
      (weierstrassModel (n : ℚ)).toAffine.Equation pW.1 pW.2 ∧ pW.2 ≠ 0 ∧
      (shortWeierstrassModel (n : ℚ)).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass (n : ℚ) pS).2 ≠ 0 ∧
      backwardToR (n : ℚ) pS = (X0, Y0) ∧
      recoverAbscissaPair ((pointP2 p q).x + (pointP3 p q).x)
        ((pointP2 p q).x * (pointP3 p q).x) = ((pointP3 p q).x, (pointP2 p q).x) ∧
      Int.gcd (pointP3 p q).x (n : ℤ) = q ∧
      Int.gcd (pointP2 p q).x (n : ℤ) = p := by
  intro n X0 Y0 pJ pW pS
  obtain ⟨hR, hJ, hZ, hEqW, hYW, hEqS, hyS, hback⟩ := semiprime_forward_valid p q hp hq hqp
  obtain ⟨_, hgcd3, hgcd2⟩ := semiprime_abscissa_gcd p q hq hqp
  exact ⟨hR, hJ, hZ, hEqW, hYW, hEqS, hyS, hback,
    (recoverAbscissaPair_semiprime p q hq hqp).1, hgcd3, hgcd2⟩

/-- Counterexample 1 for `ntsukunu`: at $n = 15 = 5 \cdot 3$, the forward image of
$(X, Y) = (28, 2940)$ is a valid affine point $(X', Y')$ on `shortWeierstrassModel 15` with
$(\mathrm{isoShortToWeierstrass}\ 15\ (X', Y')).2 \neq 0$ whose backward image under Steps 1–3
is $(28, 2940) \in \mathbb{Z}_{>0}^2$ on $R_{15}(X, Y) = 0$, yet $28^2 - 4 \cdot 2940 = -10976 < 0$
(so $t^2 - 28 t + 2940 = 0$ has no rational roots) and $\gcd(28, 15) = 1$, $\gcd(2940, 15) = 15$. -/
theorem erratum_ntsukunu_nonreal_roots :
    let n : ℚ := 15
    let pS := forwardFromR n (28, 2940)
    (shortWeierstrassModel n).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass n pS).2 ≠ 0 ∧
      backwardToR n pS = (((28 : ℤ) : ℚ), ((2940 : ℤ) : ℚ)) ∧
      (0 : ℤ) < 28 ∧ (0 : ℤ) < 2940 ∧
      quarticR n 28 2940 = 0 ∧
      (28 : ℤ) ^ 2 - 4 * 2940 < 0 ∧
      ¬ IsSquare ((28 : ℤ) ^ 2 - 4 * 2940) ∧
      (∀ t : ℚ, t ^ 2 - 28 * t + 2940 ≠ 0) ∧
      Int.gcd 28 15 = 1 ∧
      Int.gcd 2940 15 = 15 := by
  intro n pS
  have hn : 1 < n := by norm_num [n]
  have hR : quarticR n 28 2940 = 0 := by rw [quarticR_eq_factor]; norm_num [n]
  have hZ : 0 < isoRToJacobiZ n 28 2940 := by rw [isoRToJacobiZ_def]; norm_num [n]
  obtain ⟨_, _, _, _, hEqS, hyS, hback⟩ :=
    regular_forward_of_posBranch hn hR (by norm_num) hZ
  refine ⟨hEqS, hyS, by simpa [pS] using hback, by decide, by decide, hR, by decide, ?_, ?_,
    by decide, by decide⟩
  · rintro ⟨s, hs⟩
    have : 0 ≤ s * s := mul_self_nonneg s
    omega
  · intro t ht
    have hsq : (t - 14) ^ 2 + 2744 = 0 := by linear_combination ht
    nlinarith [sq_nonneg (t - 14)]

/-- Counterexample 2 for `ntsukunu`: for any distinct primes $q < p$ ($n = p q$), the pair
$(X, Y) = (n^2 + 6n + 1, 4n(n + 1)^2)$ is the backward image of a valid affine point $(X', Y')$ on
`shortWeierstrassModel (n : ℚ)` with $y \neq 0$, $0 < X$, $0 < Y$, $8n \le X$,
$\mathrm{IsSquare}(X^2 - 4Y)$, and $R_n(X, Y) = 0$, yet `recoverAbscissaPair X Y` splits into
$x_1 = (n + 1)^2 = (P_4)_x$ and $x_2 = 4n = (P_0)_x$ with trivial greatest common divisors
$\gcd(x_1, n) = 1$ and $\gcd(x_2, n) = n$. -/
theorem erratum_ntsukunu_P0_P4_trivial_gcd (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let n : ℕ := p * q
    let X : ℤ := (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1
    let Y : ℤ := 4 * (n : ℤ) * ((n : ℤ) + 1) ^ 2
    let pS := forwardFromR (n : ℚ) ((X : ℚ), (Y : ℚ))
    (shortWeierstrassModel (n : ℚ)).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass (n : ℚ) pS).2 ≠ 0 ∧
      backwardToR (n : ℚ) pS = ((X : ℚ), (Y : ℚ)) ∧
      0 < X ∧ 0 < Y ∧
      quarticR (n : ℚ) (X : ℚ) (Y : ℚ) = 0 ∧
      recoverAbscissaPair X Y = ((pointP4 n).x, (pointP0 n).x) ∧
      Int.gcd (recoverAbscissaPair X Y).1 (n : ℤ) = 1 ∧
      Int.gcd (recoverAbscissaPair X Y).2 (n : ℤ) = n := by
  intro n X Y pS
  have hnQ : (1 : ℚ) < (n : ℚ) := one_lt_semiprime_rat hq hqp
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hn1 : (n : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hR : quarticR (n : ℚ) (X : ℚ) (Y : ℚ) = 0 := by
    rw [quarticR_eq_factor]
    have hfirst : 16 * (n : ℚ) ^ 3 * ((X : ℚ) + ((n : ℚ) - 1) ^ 2) ^ 2 -
        16 * (n : ℚ) ^ 2 * ((n : ℚ) + 1) ^ 2 * (Y : ℚ) = 0 := by
      simp only [X, Y]; push_cast; ring
    rw [hfirst, zero_mul]
  have hZ : 0 < isoRToJacobiZ (n : ℚ) (X : ℚ) (Y : ℚ) := by
    have hZ_eq : isoRToJacobiZ (n : ℚ) (X : ℚ) (Y : ℚ) =
        ((X : ℚ) ^ 2 - 8 * (n : ℚ) * (X : ℚ) + jacobiE (n : ℚ)) := by
      rw [isoRToJacobiZ_def, jacobiE_def]
      simp only [X, Y]; push_cast
      have hcube : ((n : ℚ) ^ 3 - (n : ℚ)) ^ 2 ≠ 0 := by
        rw [show (n : ℚ) ^ 3 - (n : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) by ring]
        exact pow_ne_zero 2 (mul_ne_zero hn0 hn1)
      field_simp; ring
    rw [hZ_eq]
    exact jacobiPlus_pos_of_one_lt hnQ (X : ℚ)
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (mul_pos hp.pos hq.pos)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hX0 : (X : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX_pos.ne'
  obtain ⟨_, _, _, _, hEqS, hyS, hback⟩ := regular_forward_of_posBranch hnQ hR hX0 hZ
  have hdisc : X ^ 2 - 4 * Y = ((n : ℤ) - 1) ^ 2 * ((n : ℤ) - 1) ^ 2 := by
    dsimp only [X, Y]; ring
  have hsqrt : Int.sqrt (X ^ 2 - 4 * Y) = ((n : ℤ) - 1) ^ 2 := by
    rw [hdisc, Int.sqrt_eq]
    exact Int.natAbs_of_nonneg (sq_nonneg _)
  have hrec : recoverAbscissaPair X Y = ((pointP4 n).x, (pointP0 n).x) := by
    ext <;> simp only [recoverAbscissaPair_fst, recoverAbscissaPair_snd, hsqrt]
    · exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by simp only [X, pointP4_x]; ring)
    · exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by simp only [X, pointP0_x]; ring)
  have hgcd1 : Int.gcd (recoverAbscissaPair X Y).1 (n : ℤ) = 1 := by
    rw [hrec]
    have hx4 : (pointP4 n).x = (((n + 1) ^ 2 : ℕ) : ℤ) := by
      simp only [pointP4_x]; push_cast; ring
    rw [hx4, Int.gcd_natCast_natCast]
    exact (coprime_add_one n).pow_left 2
  have hgcd2 : Int.gcd (recoverAbscissaPair X Y).2 (n : ℤ) = n := by
    rw [hrec]
    have hx0 : (pointP0 n).x = ((4 * n : ℕ) : ℤ) := by
      simp only [pointP0_x]; push_cast; ring
    rw [hx0, Int.gcd_natCast_natCast]
    exact Nat.gcd_eq_right (dvd_mul_left n 4)
  exact ⟨hEqS, hyS, hback, hX_pos, hY_pos, hR, hrec, hgcd1, hgcd2⟩

/-- Counterexample 3 for `ntsukunu`: over any field $K$ with $\mathrm{char}(K) \neq 2, 3$ and
$e = n^4 + 14n^2 + 1 \neq 0$, the point $(X', Y') = (-2e + A/3, 0)$ lies on
`shortWeierstrassModel n` yet satisfies $(\mathrm{isoShortToWeierstrass}\ n\ (X', Y')).2 = 0$,
causing division by zero in Step 2 ($\mathcal{J}^{-1}$). -/
theorem erratum_ntsukunu_node_zero_div {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {n : K} (he : jacobiE n ≠ 0) :
    let X' : K := -2 * jacobiE n + shortWeierstrassShiftA n / 3
    let Y' : K := 0
    (shortWeierstrassModel n).toAffine.Equation X' Y' ∧
      (isoShortToWeierstrass n (X', Y')).2 = 0 := by
  intro X' Y'
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hiso : isoWeierstrassToShort n (-2 * jacobiE n, 0) = (X', Y') := by
    ext
    · simp only [isoWeierstrassToShort_fst, X']
    · simp only [isoWeierstrassToShort_snd, Y', weierstrassModel_a₁_of_ne_zero he,
        weierstrassModel_a₃, jacobiB_def]
      field_simp; ring
  have hy0 : (isoShortToWeierstrass n (X', Y')).2 = 0 := by
    rw [← hiso, isoShortToWeierstrass_isoWeierstrassToShort]
  refine ⟨?_, hy0⟩
  have hX' : X' = (isoWeierstrassToShort n (-2 * jacobiE n, 0)).1 :=
    (congrArg Prod.fst hiso).symm
  have hY' : Y' = (isoWeierstrassToShort n (-2 * jacobiE n, 0)).2 :=
    (congrArg Prod.snd hiso).symm
  change (shortWeierstrassModel n).toAffine.Equation X' Y'
  rw [hX', hY']
  refine (equation_shortWeierstrass_iff n (-2 * jacobiE n, 0)).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
    weierstrassModel_a₃, weierstrassModel_a₄, weierstrassModel_a₆_eq_neg_eight_mul_e_cube h2 he,
    jacobiB_def]
  ring

end BackwardAlgorithm

/-! ### Singular Node vs. Genuine Rational $2$-Torsion and Worked Examples -/

section TorsionAndExamples

/-- Setting $X = 0$ in `JacobiEquation n X Z` over an integral domain yields $Z = e$ or
$Z = -e$. -/
theorem jacobi_X_zero_solutions {R : Type*} [CommRing R] [IsDomain R] (n Z : R) :
    JacobiEquation n 0 Z ↔ Z = jacobiE n ∨ Z = -jacobiE n := by
  rw [jacobiEquation_iff_eq_or_eq_neg]
  have h0 : (0 : R) ^ 2 - 8 * n * 0 + jacobiE n = jacobiE n := by ring1
  rw [h0]

section WeierstrassPoints

variable {K : Type*} [Field K]

/-- The singular node $(-2e, 0)$ of $E_w(x, y)$. -/
@[expose]
def weierstrassNodePoint (n : K) : K × K := (-2 * jacobiE n, 0)

/-- Definitional unfolding of `weierstrassNodePoint`. -/
theorem weierstrassNodePoint_def (n : K) :
    weierstrassNodePoint n = (-2 * jacobiE n, 0) := rfl

/-- First coordinate of `weierstrassNodePoint`. -/
@[simp, grind =] theorem weierstrassNodePoint_fst (n : K) :
    (weierstrassNodePoint n).1 = -2 * jacobiE n := rfl

/-- Second coordinate of `weierstrassNodePoint`. -/
@[simp, grind =] theorem weierstrassNodePoint_snd (n : K) :
    (weierstrassNodePoint n).2 = 0 := rfl

/-- The $\mathcal{K}$-image
$\left(\frac{1}{3}\left(-2a_2 + \frac{a_1^2}{4}\right), \frac{1}{2}(a_1 a_2 - a_3)\right)$
of the singular node on $E_{k \neq 2, 3}(X', Y)$. -/
@[expose]
def shortWeierstrassNodePoint (n : K) : K × K :=
  ((1 / 3) * (-2 * (weierstrassModel n).a₂ + (weierstrassModel n).a₁ ^ 2 / 4),
   (1 / 2) * ((weierstrassModel n).a₁ * (weierstrassModel n).a₂ - (weierstrassModel n).a₃))

/-- Definitional unfolding of `shortWeierstrassNodePoint`. -/
theorem shortWeierstrassNodePoint_def (n : K) :
    shortWeierstrassNodePoint n =
      ((1 / 3) * (-2 * (weierstrassModel n).a₂ + (weierstrassModel n).a₁ ^ 2 / 4),
       (1 / 2) * ((weierstrassModel n).a₁ * (weierstrassModel n).a₂ - (weierstrassModel n).a₃)) :=
  rfl

/-- First coordinate of `shortWeierstrassNodePoint`. -/
@[simp, grind =] theorem shortWeierstrassNodePoint_fst (n : K) :
    (shortWeierstrassNodePoint n).1 =
      (1 / 3) * (-2 * (weierstrassModel n).a₂ + (weierstrassModel n).a₁ ^ 2 / 4) := rfl

/-- Second coordinate of `shortWeierstrassNodePoint`. -/
@[simp, grind =] theorem shortWeierstrassNodePoint_snd (n : K) :
    (shortWeierstrassNodePoint n).2 =
      (1 / 2) * ((weierstrassModel n).a₁ * (weierstrassModel n).a₂ - (weierstrassModel n).a₃) := rfl

/-- `shortWeierstrassNodePoint n` is the image of `weierstrassNodePoint n` under $\mathcal{K}$
whenever $\mathrm{char}(K) \neq 2, 3$ and $e \neq 0$. -/
theorem shortWeierstrassNodePoint_eq_iso [NeZero (2 : K)] [NeZero (3 : K)] {n : K}
    (he : jacobiE n ≠ 0) :
    shortWeierstrassNodePoint n = isoWeierstrassToShort n (weierstrassNodePoint n) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring1]; exact mul_ne_zero h2 h2
  ext
  · simp only [shortWeierstrassNodePoint_fst, isoWeierstrassToShort_fst, weierstrassNodePoint_fst,
      shortWeierstrassShiftA_def, weierstrassModel_a₂_eq_two_mul_e h2 he,
      weierstrassModel_a₁_of_ne_zero he]
    field_simp; ring1
  · simp only [shortWeierstrassNodePoint_snd, isoWeierstrassToShort_snd, weierstrassNodePoint_fst,
      weierstrassNodePoint_snd, weierstrassModel_a₂_eq_two_mul_e h2 he,
      weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₃, jacobiB_def]
    field_simp; ring1

/-- `weierstrassNodePoint n` satisfies the affine equation of `weierstrassModel n` whenever
$2 \neq 0$ and $e \neq 0$. -/
theorem weierstrassNodePoint_equation {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    (weierstrassModel n).toAffine.Equation
      (weierstrassNodePoint n).1 (weierstrassNodePoint n).2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [weierstrassNodePoint_fst, weierstrassNodePoint_snd, weierstrassModel_a₁_of_ne_zero he,
    weierstrassModel_a₂_eq_two_mul_e h2 he, weierstrassModel_a₃, weierstrassModel_a₄,
    weierstrassModel_a₆_eq_neg_eight_mul_e_cube h2 he, jacobiB_def]
  ring1

/-- `weierstrassNodePoint n` is a singular point of `weierstrassModel n` (both partial
derivatives vanish). -/
theorem weierstrassNodePoint_not_nonsingular {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    ¬ (weierstrassModel n).toAffine.Nonsingular
      (weierstrassNodePoint n).1 (weierstrassNodePoint n).2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  rintro ⟨_, hX | hY⟩
  · apply hX; simp only [weierstrassNodePoint_fst, weierstrassNodePoint_snd,
      weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
      weierstrassModel_a₄]; ring1
  · apply hY; simp only [weierstrassNodePoint_fst, weierstrassNodePoint_snd,
      weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₃, jacobiB_def]; ring1

/-- `shortWeierstrassNodePoint n` satisfies the affine equation of `shortWeierstrassModel n`
whenever $\mathrm{char}(K) \neq 2, 3$ and $e \neq 0$. -/
theorem shortWeierstrassNodePoint_equation [NeZero (2 : K)] [NeZero (3 : K)] {n : K}
    (he : jacobiE n ≠ 0) :
    (shortWeierstrassModel n).toAffine.Equation
      (shortWeierstrassNodePoint n).1 (shortWeierstrassNodePoint n).2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [shortWeierstrassNodePoint_eq_iso he]
  exact (equation_shortWeierstrass_iff n _).mp (weierstrassNodePoint_equation h2 he)

/-- `shortWeierstrassNodePoint n` is a singular point of `shortWeierstrassModel n` (both partial
derivatives vanish). -/
theorem shortWeierstrassNodePoint_not_nonsingular [NeZero (2 : K)] [NeZero (3 : K)] {n : K}
    (he : jacobiE n ≠ 0) :
    ¬ (shortWeierstrassModel n).toAffine.Nonsingular
      (shortWeierstrassNodePoint n).1 (shortWeierstrassNodePoint n).2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring1]; exact mul_ne_zero h2 h2
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  rintro ⟨_, hX | hY⟩
  · apply hX
    change (shortWeierstrassModel n).a₁ * (shortWeierstrassNodePoint n).2 -
      (3 * (shortWeierstrassNodePoint n).1 ^ 2 +
        2 * (shortWeierstrassModel n).a₂ * (shortWeierstrassNodePoint n).1 +
        (shortWeierstrassModel n).a₄) = 0
    simp only [shortWeierstrassNodePoint_fst, shortWeierstrassNodePoint_snd,
      shortWeierstrassModel_a₁, shortWeierstrassModel_a₂, shortWeierstrassModel_a₄,
      shortWeierstrassA_def, shortWeierstrassShiftA_eq h2 he, shortWeierstrassShiftB_eq h2 he,
      weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
      jacobiC_def, jacobiE_def]
    field_simp; ring1
  · apply hY
    change 2 * (shortWeierstrassNodePoint n).2 + (shortWeierstrassModel n).a₁ *
      (shortWeierstrassNodePoint n).1 + (shortWeierstrassModel n).a₃ = 0
    simp only [shortWeierstrassNodePoint_fst, shortWeierstrassNodePoint_snd,
      shortWeierstrassModel_a₁, shortWeierstrassModel_a₃, weierstrassModel_a₁_of_ne_zero he,
      weierstrassModel_a₂_eq_two_mul_e h2 he, weierstrassModel_a₃, jacobiB_def]
    field_simp; ring1

/-- The genuine nonsingular rational $2$-torsion point $(2e - 64n^2, 32n(e - 16n^2))$ on
$E_w(x, y)$. -/
@[expose]
def weierstrassTwoTorsionPoint (n : K) : K × K :=
  (2 * jacobiE n - 64 * n ^ 2, 32 * n * (jacobiE n - 16 * n ^ 2))

/-- Definitional unfolding of `weierstrassTwoTorsionPoint`. -/
theorem weierstrassTwoTorsionPoint_def (n : K) :
    weierstrassTwoTorsionPoint n =
      (2 * jacobiE n - 64 * n ^ 2, 32 * n * (jacobiE n - 16 * n ^ 2)) := rfl

/-- First coordinate of `weierstrassTwoTorsionPoint`. -/
@[simp, grind =] theorem weierstrassTwoTorsionPoint_fst (n : K) :
    (weierstrassTwoTorsionPoint n).1 = 2 * jacobiE n - 64 * n ^ 2 := rfl

/-- Second coordinate of `weierstrassTwoTorsionPoint`. -/
@[simp, grind =] theorem weierstrassTwoTorsionPoint_snd (n : K) :
    (weierstrassTwoTorsionPoint n).2 = 32 * n * (jacobiE n - 16 * n ^ 2) := rfl

/-- The $\mathcal{K}$-image $\left(\frac{8e - 128n^2}{3}, 0\right)$ of
`weierstrassTwoTorsionPoint n` on $E_{k \neq 2, 3}(X', Y)$. -/
@[expose]
def shortWeierstrassTwoTorsionPoint (n : K) : K × K :=
  ((8 * jacobiE n - 128 * n ^ 2) / 3, 0)

/-- Definitional unfolding of `shortWeierstrassTwoTorsionPoint`. -/
theorem shortWeierstrassTwoTorsionPoint_def (n : K) :
    shortWeierstrassTwoTorsionPoint n = ((8 * jacobiE n - 128 * n ^ 2) / 3, 0) := rfl

/-- First coordinate of `shortWeierstrassTwoTorsionPoint`. -/
@[simp, grind =] theorem shortWeierstrassTwoTorsionPoint_fst (n : K) :
    (shortWeierstrassTwoTorsionPoint n).1 = (8 * jacobiE n - 128 * n ^ 2) / 3 := rfl

/-- Second coordinate of `shortWeierstrassTwoTorsionPoint`. -/
@[simp, grind =] theorem shortWeierstrassTwoTorsionPoint_snd (n : K) :
    (shortWeierstrassTwoTorsionPoint n).2 = 0 := rfl

/-- `shortWeierstrassTwoTorsionPoint n` is the image of `weierstrassTwoTorsionPoint n` under
$\mathcal{K}$ whenever $\mathrm{char}(K) \neq 2, 3$ and $e \neq 0$. -/
theorem shortWeierstrassTwoTorsionPoint_eq_iso [NeZero (2 : K)] [NeZero (3 : K)] {n : K}
    (he : jacobiE n ≠ 0) :
    shortWeierstrassTwoTorsionPoint n =
      isoWeierstrassToShort n (weierstrassTwoTorsionPoint n) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring1]; exact mul_ne_zero h2 h2
  ext
  · simp only [shortWeierstrassTwoTorsionPoint_fst, isoWeierstrassToShort_fst,
      weierstrassTwoTorsionPoint_fst, shortWeierstrassShiftA_def,
      weierstrassModel_a₂_eq_two_mul_e h2 he, weierstrassModel_a₁_of_ne_zero he]
    field_simp; ring1
  · simp only [shortWeierstrassTwoTorsionPoint_snd, isoWeierstrassToShort_snd,
      weierstrassTwoTorsionPoint_fst, weierstrassTwoTorsionPoint_snd,
      weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₃, jacobiB_def]
    field_simp; ring1

/-- `weierstrassTwoTorsionPoint n` is nonsingular on `weierstrassModel n` whenever $2 \neq 0$,
$e \neq 0$, and $n^2 - 1 \neq 0$. -/
theorem weierstrassTwoTorsionPoint_nonsingular {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0)
    (hne : n ^ 2 - 1 ≠ 0) :
    (weierstrassModel n).toAffine.Nonsingular
      (weierstrassTwoTorsionPoint n).1 (weierstrassTwoTorsionPoint n).2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [weierstrassTwoTorsionPoint_fst, weierstrassTwoTorsionPoint_snd,
      weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
      weierstrassModel_a₃, weierstrassModel_a₄,
      weierstrassModel_a₆_eq_neg_eight_mul_e_cube h2 he, jacobiB_def]
    ring1
  · change (weierstrassModel n).a₁ * (weierstrassTwoTorsionPoint n).2 -
      (3 * (weierstrassTwoTorsionPoint n).1 ^ 2 +
        2 * (weierstrassModel n).a₂ * (weierstrassTwoTorsionPoint n).1 +
        (weierstrassModel n).a₄) ≠ 0
    rw [show (weierstrassModel n).a₁ * (weierstrassTwoTorsionPoint n).2 -
        (3 * (weierstrassTwoTorsionPoint n).1 ^ 2 +
          2 * (weierstrassModel n).a₂ * (weierstrassTwoTorsionPoint n).1 +
          (weierstrassModel n).a₄) = -16 * (n ^ 2 - 1) ^ 4 by
      simp only [weierstrassTwoTorsionPoint_fst, weierstrassTwoTorsionPoint_snd,
        weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
        weierstrassModel_a₄, jacobiE_def]; ring1]
    have h16 : (16 : K) ≠ 0 := by have h := pow_ne_zero 4 h2; norm_num at h; exact h
    exact mul_ne_zero (neg_ne_zero.mpr h16) (pow_ne_zero 4 hne)

/-- `shortWeierstrassTwoTorsionPoint n` is nonsingular on `shortWeierstrassModel n` whenever
$\mathrm{char}(K) \neq 2, 3$, $e \neq 0$, and $n^2 - 1 \neq 0$. -/
theorem shortWeierstrassTwoTorsionPoint_nonsingular [NeZero (2 : K)] [NeZero (3 : K)] {n : K}
    (he : jacobiE n ≠ 0) (hne : n ^ 2 - 1 ≠ 0) :
    (shortWeierstrassModel n).toAffine.Nonsingular
      (shortWeierstrassTwoTorsionPoint n).1 (shortWeierstrassTwoTorsionPoint n).2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [shortWeierstrassTwoTorsionPoint_eq_iso he]
    exact (equation_shortWeierstrass_iff n _).mp
      (weierstrassTwoTorsionPoint_nonsingular h2 he hne).1
  · change (shortWeierstrassModel n).a₁ * (shortWeierstrassTwoTorsionPoint n).2 -
      (3 * (shortWeierstrassTwoTorsionPoint n).1 ^ 2 +
        2 * (shortWeierstrassModel n).a₂ * (shortWeierstrassTwoTorsionPoint n).1 +
        (shortWeierstrassModel n).a₄) ≠ 0
    rw [show (shortWeierstrassModel n).a₁ * (shortWeierstrassTwoTorsionPoint n).2 -
        (3 * (shortWeierstrassTwoTorsionPoint n).1 ^ 2 +
          2 * (shortWeierstrassModel n).a₂ * (shortWeierstrassTwoTorsionPoint n).1 +
          (shortWeierstrassModel n).a₄) = -16 * (n ^ 2 - 1) ^ 4 by
      simp only [shortWeierstrassTwoTorsionPoint_fst, shortWeierstrassTwoTorsionPoint_snd,
        shortWeierstrassModel_a₁, shortWeierstrassModel_a₂, shortWeierstrassModel_a₄,
        shortWeierstrassA_def, shortWeierstrassShiftA_eq h2 he, shortWeierstrassShiftB_eq h2 he,
        jacobiC_def, jacobiE_def]; field_simp; ring1]
    have h16 : (16 : K) ≠ 0 := by have h := pow_ne_zero 4 h2; norm_num at h; exact h
    exact mul_ne_zero (neg_ne_zero.mpr h16) (pow_ne_zero 4 hne)

end WeierstrassPoints

/-- Over $\mathbb{Q}$ for $n > 1$, `weierstrassTwoTorsionPoint n` defines a genuine nonsingular
point $P$ in `(weierstrassModel n).toAffine.Point` satisfying $2 \cdot P = 0$ and $P \neq 0$. -/
theorem weierstrassTwoTorsionPoint_two_nsmul {n : ℚ} (hn : 1 < n) :
    ∃ hns : (weierstrassModel n).toAffine.Nonsingular
        (weierstrassTwoTorsionPoint n).1 (weierstrassTwoTorsionPoint n).2,
      let P : (weierstrassModel n).toAffine.Point :=
        WeierstrassCurve.Affine.Point.some _ _ hns
      2 • P = 0 ∧ P ≠ 0 := by
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  have hne : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hns := weierstrassTwoTorsionPoint_nonsingular (by norm_num) he hne
  refine ⟨hns, ?_, WeierstrassCurve.Affine.Point.some_ne_zero hns⟩
  rw [two_nsmul]
  refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
  rw [WeierstrassCurve.Affine.negY]
  simp only [weierstrassTwoTorsionPoint_fst, weierstrassTwoTorsionPoint_snd,
    weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₃, jacobiB_def]
  ring1

/-- Over $\mathbb{Q}$ for $n > 1$, `shortWeierstrassTwoTorsionPoint n` defines a genuine
nonsingular point $P'$ in `(shortWeierstrassModel n).toAffine.Point` satisfying $2 \cdot P' = 0$
and $P' \neq 0$. -/
theorem shortWeierstrassTwoTorsionPoint_two_nsmul {n : ℚ} (hn : 1 < n) :
    ∃ hns : (shortWeierstrassModel n).toAffine.Nonsingular
        (shortWeierstrassTwoTorsionPoint n).1 (shortWeierstrassTwoTorsionPoint n).2,
      let P' : (shortWeierstrassModel n).toAffine.Point :=
        WeierstrassCurve.Affine.Point.some _ _ hns
      2 • P' = 0 ∧ P' ≠ 0 := by
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  have hne : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hns := shortWeierstrassTwoTorsionPoint_nonsingular (n := n) he hne
  refine ⟨hns, ?_, WeierstrassCurve.Affine.Point.some_ne_zero hns⟩
  rw [two_nsmul]
  refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
  rw [WeierstrassCurve.Affine.negY]
  simp only [shortWeierstrassTwoTorsionPoint_fst, shortWeierstrassTwoTorsionPoint_snd,
    shortWeierstrassModel_a₁, shortWeierstrassModel_a₃]
  ring1

/-- Over $\mathbb{Q}$ for $n > 1$, the point $(2e, 0)$ lies on `weierstrassModel n` and is
nonsingular, yet is not a $2$-torsion point because $-(2e, 0) = (2e, 64ne) \neq (2e, 0)$. -/
theorem weierstrassTwoMulEPoint_nonsingular_not_two_torsion {n : ℚ} (hn : 1 < n) :
    ∃ hns : (weierstrassModel n).toAffine.Nonsingular (2 * jacobiE n) 0,
      let Q : (weierstrassModel n).toAffine.Point :=
        WeierstrassCurve.Affine.Point.some _ _ hns
      2 • Q ≠ 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  have hns : (weierstrassModel n).toAffine.Nonsingular (2 * jacobiE n) 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inl ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
        weierstrassModel_a₃, weierstrassModel_a₄,
        weierstrassModel_a₆_eq_neg_eight_mul_e_cube h2 he, jacobiB_def]
      ring1
    · have hpx : (weierstrassModel n).a₁ * 0 -
          (3 * (2 * jacobiE n) ^ 2 + 2 * (weierstrassModel n).a₂ * (2 * jacobiE n) +
            (weierstrassModel n).a₄) = -16 * jacobiE n ^ 2 := by
        simp only [weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₂_eq_two_mul_e h2 he,
          weierstrassModel_a₄]
        ring1
      change (weierstrassModel n).a₁ * 0 -
          (3 * (2 * jacobiE n) ^ 2 + 2 * (weierstrassModel n).a₂ * (2 * jacobiE n) +
            (weierstrassModel n).a₄) ≠ 0
      rw [hpx]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he)
  refine ⟨hns, ?_⟩
  have hy_ne : (0 : ℚ) ≠ (weierstrassModel n).toAffine.negY (2 * jacobiE n) 0 := by
    rw [WeierstrassCurve.Affine.negY]
    simp only [weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₃, jacobiB_def]
    have hval : -0 - -16 * n * (2 * jacobiE n) - 2 * jacobiE n * (-16 * n) =
        64 * n * jacobiE n := by ring1
    rw [hval]
    have he_pos := jacobiE_pos n
    positivity
  dsimp only
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma semiprime_short_example (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (nQ : ℚ) (nZ X Y x3 x2 : ℤ)
    (hnQ : ((p * q : ℕ) : ℚ) = nQ) (hnZ : ((p * q : ℕ) : ℤ) = nZ)
    (hx3 : (pointP3 p q).x = x3) (hx2 : (pointP2 p q).x = x2)
    (hX : x2 + x3 = X) (hY : x2 * x3 = Y) :
    let pS := forwardFromR nQ ((X : ℚ), (Y : ℚ))
    (shortWeierstrassModel nQ).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass nQ pS).2 ≠ 0 ∧
      backwardToR nQ pS = ((X : ℚ), (Y : ℚ)) ∧
      recoverAbscissaPair X Y = (x3, x2) ∧
      Int.gcd x3 nZ = q ∧
      Int.gcd x2 nZ = p := by
  subst hnQ hnZ hx3 hx2 hX hY
  obtain ⟨_, _, _, _, _, hEqS, hyS, hback, hrec, hg3, hg2⟩ :=
    semiprime_diagram_roundTrip p q hp hq hqp
  exact ⟨hEqS, hyS, hback, hrec, hg3, hg2⟩

/-- End-to-end worked factorization example for $n = 15 = 5 \cdot 3$: starting from
$(X', Y') = \left(\frac{2241142784}{6627}, \frac{19013403934720}{103823}\right)$ on
`shortWeierstrassModel 15`, backward reconstruction yields $(X, Y) = (188, 8640)$, abscissas
$(108, 80) = ((P_3)_x, (P_2)_x)$, and prime factors $\gcd(108, 15) = 3$ and $\gcd(80, 15) = 5$. -/
theorem factorization_example_15 :
    let n : ℚ := 15
    let X' : ℚ := 2241142784 / 6627
    let Y' : ℚ := 19013403934720 / 103823
    (shortWeierstrassModel n).toAffine.Equation X' Y' ∧
      (isoShortToWeierstrass n (X', Y')).2 ≠ 0 ∧
      backwardToR n (X', Y') = (((188 : ℤ) : ℚ), ((8640 : ℤ) : ℚ)) ∧
      recoverAbscissaPair 188 8640 = (108, 80) ∧
      Int.gcd 108 15 = 3 ∧
      Int.gcd 80 15 = 5 := by
  intro n X' Y'
  have hex := semiprime_short_example 5 3 (by decide) (by decide) (by decide)
    15 15 188 8640 108 80 (by norm_num) rfl (by decide) (by decide) rfl rfl
  have he15 : jacobiE (15 : ℚ) ≠ 0 := by rw [jacobiE_def]; norm_num
  have hforw : forwardFromR 15 (((188 : ℤ) : ℚ), ((8640 : ℤ) : ℚ)) = (X', Y') := by
    ext <;> simp only [forwardFromR_apply, isoWeierstrassToShort_fst, isoWeierstrassToShort_snd,
      mapJacobiToWeierstrass_def, WeierstrassCurve.quarticToWeierstrass_fst,
      WeierstrassCurve.quarticToWeierstrass_snd, WeierstrassCurve.quarticToWeierstrassX_def,
      WeierstrassCurve.quarticToWeierstrassY_def, isoRToJacobi_fst, isoRToJacobi_snd,
      isoRToJacobiZ_def, shortWeierstrassShiftA_def, weierstrassModel_a₁_of_ne_zero he15,
      weierstrassModel_a₂_eq_two_mul_e (by norm_num) he15, weierstrassModel_a₃, jacobiB_def,
      jacobiC_def, jacobiD_def, jacobiE_def] <;> norm_num [X', Y']
  dsimp only at hex
  rw [hforw] at hex; exact hex

/-- End-to-end worked factorization example for $n = 21 = 7 \cdot 3$: starting from
`forwardFromR 21 (304, 21504)` on `shortWeierstrassModel 21`, backward reconstruction recovers
$(X, Y) = (304, 21504)$, abscissas $(192, 112) = ((P_3)_x, (P_2)_x)$, and prime factors
$\gcd(192, 21) = 3$ and $\gcd(112, 21) = 7$. -/
theorem factorization_example_21 :
    let n : ℚ := 21
    let pS := forwardFromR n (304, 21504)
    (shortWeierstrassModel n).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass n pS).2 ≠ 0 ∧
      backwardToR n pS = (((304 : ℤ) : ℚ), ((21504 : ℤ) : ℚ)) ∧
      recoverAbscissaPair 304 21504 = (192, 112) ∧
      Int.gcd 192 21 = 3 ∧
      Int.gcd 112 21 = 7 :=
  semiprime_short_example 7 3 (by decide) (by decide) (by decide)
    21 21 304 21504 192 112 (by norm_num) rfl (by decide) (by decide) rfl rfl

/-- End-to-end worked factorization example for $n = 35 = 7 \cdot 5$: starting from
`forwardFromR 35 (572, 80640)` on `shortWeierstrassModel 35`, backward reconstruction recovers
$(X, Y) = (572, 80640)$, abscissas $(320, 252) = ((P_3)_x, (P_2)_x)$, and prime factors
$\gcd(320, 35) = 5$ and $\gcd(252, 35) = 7$. -/
theorem factorization_example_35 :
    let n : ℚ := 35
    let pS := forwardFromR n (572, 80640)
    (shortWeierstrassModel n).toAffine.Equation pS.1 pS.2 ∧
      (isoShortToWeierstrass n pS).2 ≠ 0 ∧
      backwardToR n pS = (((572 : ℤ) : ℚ), ((80640 : ℤ) : ℚ)) ∧
      recoverAbscissaPair 572 80640 = (320, 252) ∧
      Int.gcd 320 35 = 5 ∧
      Int.gcd 252 35 = 7 :=
  semiprime_short_example 7 5 (by decide) (by decide) (by decide)
    35 35 572 80640 320 252 (by norm_num) rfl (by decide) (by decide) rfl rfl

end TorsionAndExamples

end Papers.arxiv_2304_07474
