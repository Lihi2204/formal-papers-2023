module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11768.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Classification of Reduced Weierstrass Elliptic Curves over Finite Fields

This module formalizes Section 3.1 of `main-25July.tex`
(`arXiv:2310.11768v2`): counting nonsingular reduced Weierstrass curves, orbit sizes,
automorphism group orders, and isomorphism classes over a finite field $F$ with $2 \ne 0$ and
$3 \ne 0$.

## Main declarations

- `not_dvd_natCard_of_prime_of_natCast_ne_zero`, `natCard_coprime_six`,
  `natCard_mod_twelve_mem`: divisibility constraints $|F| \equiv 1, 5, 7, 11 \pmod{12}$ when
  $2, 3 \ne 0$ in $F$.
- `singularShortEquiv`, `numReducedCurves_finiteField`: parametrization $c \mapsto (-3c^2, 2c^3)$
  of singular short pairs and $N_r(F) = |F|^2 - |F|$ (, `196-199`).
- `numIsomReducedCurves_finiteField_eq`: orbit size $(|F| - 1) / |\mathrm{Aut}(W)|$
  (, `206-209`).
- `natCard_autGroup_of_a₄_ne_zero_of_a₆_ne_zero`, `natCard_autGroup_of_a₄_eq_zero`,
  `natCard_autGroup_of_a₆_eq_zero`: classification of $|\mathrm{Aut}(W)| \in \{2, 4, 6\}$
  according to whether $a_4 = 0$, $a_6 = 0$, or both are nonzero.
- `sum_div_natCard_autGroup_reduced`: the orbit-counting identity
  $\sum_{E_k} (|F| - 1)/|\mathrm{Aut}(E_k)| = |F|^2 - |F|$.
- `numReducedClasses_finiteField`: closed formula for $C_r(F)$ according to $|F| \bmod 12$
  (, `211-223`).
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section FiniteFieldCardinality

/-- In a finite field `F`, if a prime `p` is nonzero as an element `(p : F)`, then `p` does not
divide `Nat.card F`. -/
theorem not_dvd_natCard_of_prime_of_natCast_ne_zero (F : Type*) [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) (hpF : (p : F) ≠ 0) : ¬ p ∣ Nat.card F := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  intro hdvd
  obtain ⟨x, hx⟩ := @exists_prime_addOrderOf_dvd_card F _ _ p ⟨hp⟩ hdvd
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  have hmul : (p : F) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  exact hpF ((mul_eq_zero.mp hmul).resolve_right hx0)

/-- In a finite field `F` with `(2 : F) ≠ 0`, `Nat.card F` is odd (`Nat.card F % 2 = 1`). -/
theorem natCard_mod_two_eq_one (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card F % 2 = 1 := by
  have hnd := not_dvd_natCard_of_prime_of_natCast_ne_zero F Nat.prime_two
    (by exact_mod_cast h2)
  omega

/-- In a finite field `F` with `(3 : F) ≠ 0`, `3` does not divide `Nat.card F`. -/
theorem not_three_dvd_natCard (F : Type*) [Field F] [Finite F] (h3 : (3 : F) ≠ 0) :
    ¬ 3 ∣ Nat.card F :=
  not_dvd_natCard_of_prime_of_natCast_ne_zero F Nat.prime_three (by exact_mod_cast h3)

/-- In a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `Nat.card F` is coprime to `6`. -/
theorem natCard_coprime_six (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.Coprime (Nat.card F) 6 := by
  have hnd2 := not_dvd_natCard_of_prime_of_natCast_ne_zero F Nat.prime_two
    (by exact_mod_cast h2)
  have hnd3 := not_three_dvd_natCard F h3
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact Nat.Coprime.mul_right
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
    (Nat.prime_three.coprime_iff_not_dvd.mpr hnd3).symm

/-- In a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
`Nat.card F % 12 ∈ {1, 5, 7, 11}`. -/
theorem natCard_mod_twelve_mem (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card F % 12 = 1 ∨ Nat.card F % 12 = 5 ∨
      Nat.card F % 12 = 7 ∨ Nat.card F % 12 = 11 := by
  have hnd2 := not_dvd_natCard_of_prime_of_natCast_ne_zero F Nat.prime_two
    (by exact_mod_cast h2)
  have hnd3 := not_three_dvd_natCard F h3
  omega

/-- A finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` has at least `5` elements. -/
theorem five_le_natCard (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    5 ≤ Nat.card F := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  rcases natCard_mod_twelve_mem F h2 h3 with h | h | h | h <;> omega

end FiniteFieldCardinality

section SingularCount

/-- Parametrization $c \mapsto (-3c^2, 2c^3)$ of singular short Weierstrass pairs over a field `F`
with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, with inverse `(a, b) ↦ -3b / (2a)` for `a ≠ 0` (`0` for
`a = 0`). -/
@[expose]
noncomputable def singularShortEquiv (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    F ≃ { p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic } where
  toFun c := ⟨(-3 * c ^ 2, 2 * c ^ 3), by
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2.isUnit]
    have hzero : 4 * (-3 * c ^ 2) ^ 3 + 27 * (2 * c ^ 3) ^ 2 = 0 := by ring
    rw [hzero]
    exact not_isUnit_zero⟩
  invFun p := by
    classical
    exact if p.1.1 = 0 then 0 else -3 * p.1.2 / (2 * p.1.1)
  left_inv c := by
    classical
    dsimp only
    split_ifs with hc
    · have h30 : (-3 : F) ≠ 0 := neg_ne_zero.mpr h3
      exact ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        ((mul_eq_zero.mp hc).resolve_left h30)).symm
    · have hc0 : c ≠ 0 := by
        intro h
        apply hc
        rw [h, sq, mul_zero, mul_zero]
      field_simp
  right_inv p := by
    classical
    rcases p with ⟨⟨a, b⟩, hp⟩
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2.isUnit, isUnit_iff_ne_zero,
      not_not] at hp
    ext1
    dsimp only
    split_ifs with ha
    · have h27 : (27 : F) ≠ 0 := by
        rw [show (27 : F) = 3 ^ 3 by norm_num]
        exact pow_ne_zero 3 h3
      rw [ha, zero_pow three_ne_zero, mul_zero, zero_add] at hp
      have hb : b = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        ((mul_eq_zero.mp hp).resolve_left h27)
      ext <;> simp [ha, hb]
    · ext
      · dsimp only
        field_simp
        linear_combination -hp
      · dsimp only
        field_simp
        linear_combination -b * hp

/-- Forward evaluation of `singularShortEquiv`. -/
@[simp]
theorem singularShortEquiv_apply {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c : F) :
    (singularShortEquiv F h2 h3 c : F × F) = (-3 * c ^ 2, 2 * c ^ 3) :=
  rfl

/-- Inverse evaluation of `singularShortEquiv` when `a = 0`. -/
@[simp]
theorem singularShortEquiv_symm_apply_of_eq_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {p : { p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic }} (hp : p.1.1 = 0) :
    (singularShortEquiv F h2 h3).symm p = 0 := by
  classical
  change (if p.1.1 = 0 then 0 else -3 * p.1.2 / (2 * p.1.1)) = 0
  simp [hp]

/-- Inverse evaluation of `singularShortEquiv` when `a ≠ 0`. -/
@[simp]
theorem singularShortEquiv_symm_apply_of_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {p : { p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic }} (hp : p.1.1 ≠ 0) :
    (singularShortEquiv F h2 h3).symm p = -3 * p.1.2 / (2 * p.1.1) := by
  classical
  change (if p.1.1 = 0 then 0 else -3 * p.1.2 / (2 * p.1.1)) = -3 * p.1.2 / (2 * p.1.1)
  simp [hp]

/-- Over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, the singular short pairs
`(a, b) : F × F` have cardinality `Nat.card F`. -/
theorem natCard_singularShortPairs {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card { p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic } = Nat.card F :=
  Nat.card_congr (singularShortEquiv F h2 h3).symm

/-- Over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, the number of nonsingular
reduced Weierstrass elliptic curves is `Nat.card F ^ 2 - Nat.card F`. -/
theorem numReducedCurves_finiteField (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    numReducedCurves F = Nat.card F ^ 2 - Nat.card F := by
  classical
  rw [numReducedCurves_eq_card_pairs]
  have hsum :
      Nat.card { p : F × F // (shortCurve p.1 p.2).IsElliptic } +
        Nat.card { p : F × F // ¬ (shortCurve p.1 p.2).IsElliptic } =
        Nat.card (F × F) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr
      (Equiv.sumCompl fun p : F × F ↦ (shortCurve p.1 p.2).IsElliptic)
  rw [natCard_singularShortPairs h2 h3, Nat.card_prod, ← sq] at hsum
  exact Nat.eq_sub_of_add_eq hsum

/-- Over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, for any reduced elliptic
Weierstrass curve `W`, `Nat.card W.autGroup ∣ Nat.card F - 1` and
`numIsomReducedCurves W = (Nat.card F - 1) / Nat.card W.autGroup`. -/
theorem numIsomReducedCurves_finiteField_eq {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (W : WeierstrassCurve F)
    [W.IsShortNF] [W.IsElliptic] :
    Nat.card W.autGroup ∣ Nat.card F - 1 ∧
      numIsomReducedCurves W = (Nat.card F - 1) / Nat.card W.autGroup := by
  rw [← Nat.card_units (α := F)]
  exact numIsomReducedCurves_eq h2.isUnit h3.isUnit W

end SingularCount

section AutomorphismOrders

/-- A finite field `F` contains a unit of multiplicative order `d > 0` if and only if
`d ∣ Nat.card F - 1`. -/
theorem exists_orderOf_eq_iff_dvd_natCard_sub_one (F : Type*) [Field F] [Finite F]
    {d : ℕ} (hd0 : 0 < d) :
    (∃ u : Fˣ, orderOf u = d) ↔ d ∣ Nat.card F - 1 := by
  rw [← Nat.card_units (α := F)]
  constructor
  · rintro ⟨u, rfl⟩
    exact orderOf_dvd_natCard u
  · intro hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    have hne : orderOf g ≠ 0 := by
      rw [hord]
      exact Nat.card_pos.ne'
    exact ⟨g ^ (orderOf g / d), orderOf_pow_orderOf_div hne (hord ▸ hd)⟩

/-- Over a finite field `F` with `(3 : F) ≠ 0`, `∃ ζ : F, ζ ^ 2 + ζ + 1 = 0` holds if and only
if `Nat.card F % 3 = 1`. -/
theorem exists_sq_add_self_add_one_eq_zero_iff (F : Type*) [Field F] [Finite F]
    (h3 : (3 : F) ≠ 0) :
    (∃ ζ : F, ζ ^ 2 + ζ + 1 = 0) ↔ Nat.card F % 3 = 1 := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hmod : (3 ∣ Nat.card F - 1) ↔ Nat.card F % 3 = 1 := by omega
  rw [← hmod, ← exists_orderOf_eq_iff_dvd_natCard_sub_one F (by decide : 0 < 3)]
  constructor
  · rintro ⟨ζ, hζ⟩
    refine ⟨cubeRootUnityUnit hζ, ?_⟩
    have h3p : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ?_ ?_
    · ext
      rw [Units.val_pow_eq_pow_val, coe_cubeRootUnityUnit, Units.val_one]
      linear_combination (ζ - 1) * hζ
    · intro h1
      have hζ1 : ζ = 1 := by
        simpa [coe_cubeRootUnityUnit] using congrArg Units.val h1
      apply h3
      rw [hζ1] at hζ
      linear_combination hζ
  · rintro ⟨α, hα⟩
    refine ⟨(α : F), ?_⟩
    have hpow : (α : F) ^ 3 = 1 := by
      have h1 := pow_orderOf_eq_one α
      rw [hα] at h1
      simpa using congrArg Units.val h1
    have hne : (α : F) - 1 ≠ 0 := by
      intro h
      have hα1 : α = 1 := Units.ext (sub_eq_zero.mp h)
      rw [hα1, orderOf_one] at hα
      exact absurd hα (by decide)
    have hfac : ((α : F) - 1) * ((α : F) ^ 2 + (α : F) + 1) = 0 := by
      linear_combination hpow
    exact (mul_eq_zero.mp hfac).resolve_left hne

/-- Over a finite field `F` with `(2 : F) ≠ 0`, `-1` is a square in `F` if and only if
`Nat.card F % 4 = 1`. -/
theorem isSquare_neg_one_iff_mod_four (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) :
    IsSquare (-1 : F) ↔ Nat.card F % 4 = 1 := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hmod : (4 ∣ Nat.card F - 1) ↔ Nat.card F % 4 = 1 := by omega
  rw [← hmod, ← exists_orderOf_eq_iff_dvd_natCard_sub_one F (by decide : 0 < 4)]
  constructor
  · rintro ⟨i, hi⟩
    have hi2 : i ^ 2 = -1 := by
      rw [sq, ← hi]
    let u : Fˣ := unitOfSqEqNegOne hi2
    refine ⟨u, (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_, fun m hm4 hm0 hm1 ↦ ?_⟩⟩
    · ext
      rw [Units.val_pow_eq_pow_val, coe_unitOfSqEqNegOne, Units.val_one]
      linear_combination (i ^ 2 - 1) * hi2
    · have hval : i ^ m = 1 := by
        simpa [u, Units.val_pow_eq_pow_val, coe_unitOfSqEqNegOne] using congrArg Units.val hm1
      interval_cases m
      · rw [pow_one] at hval
        exact h2 (by rw [hval] at hi2; linear_combination hi2)
      · exact h2 (by linear_combination hi2 - hval)
      · have hm1' : i = -1 := by linear_combination i * hi2 - hval
        exact h2 (by rw [hm1'] at hi2; linear_combination hi2)
  · rintro ⟨β, hβ⟩
    have hpow4 : (β : F) ^ 4 = 1 := by
      have h1 := pow_orderOf_eq_one β
      rw [hβ] at h1
      simpa using congrArg Units.val h1
    have hne2 : (β : F) ^ 2 ≠ 1 := by
      intro h
      have hβ2 : β ^ 2 = 1 := Units.ext (by simpa using h)
      exact pow_ne_one_of_lt_orderOf (by decide : 2 ≠ 0) (by omega) hβ2
    have hfac : ((β : F) ^ 2 - 1) * ((β : F) ^ 2 + 1) = 0 := by
      linear_combination hpow4
    have hsq : (β : F) ^ 2 = -1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne2))
    exact ⟨(β : F), by rw [← sq, hsq]⟩

/-- For a reduced elliptic curve `W` over a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
if `W.a₄ ≠ 0` and `W.a₆ ≠ 0` (so `W.j ≠ 0, 1728`), then `Nat.card W.autGroup = 2`. -/
theorem natCard_autGroup_of_a₄_ne_zero_of_a₆_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (W : WeierstrassCurve F)
    [W.IsShortNF] [W.IsElliptic] (ha4 : W.a₄ ≠ 0) (ha6 : W.a₆ ≠ 0) :
    Nat.card W.autGroup = 2 := by
  have hc4 : W.c₄ ≠ 0 := by
    rw [c₄_of_isShortNF]
    have h48 : (-48 : F) ≠ 0 := by
      rw [show (-48 : F) = -(2 ^ 4 * 3) by norm_num]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) h3)
    exact mul_ne_zero h48 ha4
  have hc6 : W.c₆ ≠ 0 := by
    rw [c₆_of_isShortNF]
    have h864 : (-864 : F) ≠ 0 := by
      rw [show (-864 : F) = -(2 ^ 5 * 3 ^ 3) by norm_num]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3))
    exact mul_ne_zero h864 ha6
  have hj0 : W.j ≠ 0 := W.j_eq_zero_iff.not.mpr hc4
  have hj1728 : W.j ≠ 1728 := W.j_eq_1728_iff.not.mpr hc6
  rw [Nat.card_congr (W.autGroupMulEquiv hj0 hj1728).toEquiv, Nat.card_eq_fintype_card]
  decide

/-- For a reduced elliptic curve `W` over a field `F`, `W.a₄ = 0` implies `W.a₆ ≠ 0`. -/
theorem a₆_ne_zero_of_isShortNF_of_a₄_eq_zero {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha4 : W.a₄ = 0) :
    W.a₆ ≠ 0 := by
  intro ha6
  have hΔ : W.Δ = 0 := by
    rw [Δ_of_isShortNF, ha4, ha6]
    ring
  exact W.isUnit_Δ.ne_zero hΔ

/-- For a reduced elliptic curve `W` over a field `F`, `W.a₆ = 0` implies `W.a₄ ≠ 0`. -/
theorem a₄_ne_zero_of_isShortNF_of_a₆_eq_zero {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha6 : W.a₆ = 0) :
    W.a₄ ≠ 0 := by
  intro ha4
  exact a₆_ne_zero_of_isShortNF_of_a₄_eq_zero W ha4 ha6

/-- For a reduced elliptic curve `W` over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
if `W.a₄ = 0` (so `j = 0`), then `Nat.card W.autGroup = if Nat.card F % 3 = 1 then 6 else 2`. -/
theorem natCard_autGroup_of_a₄_eq_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (W : WeierstrassCurve F)
    [W.IsShortNF] [W.IsElliptic] (ha4 : W.a₄ = 0) :
    Nat.card W.autGroup = if Nat.card F % 3 = 1 then 6 else 2 := by
  have ha6 : W.a₆ ≠ 0 := a₆_ne_zero_of_isShortNF_of_a₄_eq_zero W ha4
  have hW : shortCurve 0 W.a₆ = W := by
    rw [← ha4, shortCurve_a₄_a₆ W]
  rw [← hW]
  split_ifs with hmod
  · obtain ⟨ζ, hζ⟩ := (exists_sq_add_self_add_one_eq_zero_iff F h3).mpr hmod
    exact (natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one h2 h3 ha6 hζ).1
  · have hno : ∀ x : F, x ^ 2 + x + 1 ≠ 0 := fun x hx ↦
      hmod ((exists_sq_add_self_add_one_eq_zero_iff F h3).mp ⟨x, hx⟩)
    exact natCard_autGroup_shortCurve_zero_left_of_forall_ne_zero h2 h3 ha6 hno

/-- For a reduced elliptic curve `W` over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`,
if `W.a₆ = 0` (so `j = 1728`), then `Nat.card W.autGroup = if Nat.card F % 4 = 1 then 4 else 2`. -/
theorem natCard_autGroup_of_a₆_eq_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (W : WeierstrassCurve F)
    [W.IsShortNF] [W.IsElliptic] (ha6 : W.a₆ = 0) :
    Nat.card W.autGroup = if Nat.card F % 4 = 1 then 4 else 2 := by
  have ha4 : W.a₄ ≠ 0 := a₄_ne_zero_of_isShortNF_of_a₆_eq_zero W ha6
  have hW : shortCurve W.a₄ 0 = W := by
    rw [← ha6, shortCurve_a₄_a₆ W]
  rw [← hW]
  split_ifs with hmod
  · obtain ⟨i, hi⟩ := (isSquare_neg_one_iff_mod_four F h2).mpr hmod
    have hi2 : i ^ 2 = -1 := by
      rw [sq, ← hi]
    exact (natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one h2 h3 ha4 hi2).1
  · have hni : ¬ IsSquare (-1 : F) :=
      mt (isSquare_neg_one_iff_mod_four F h2).mp hmod
    exact natCard_autGroup_shortCurve_zero_right_of_not_isSquare h2 h3 ha4 hni

end AutomorphismOrders

section OrbitCountingAndClassCount

private def fiberReducedEquiv {F : Type*} [Field F] (c : Quotient (reducedSetoid F)) :
    { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
      Quotient.mk (reducedSetoid F) W = c } ≃
      { W' : WeierstrassCurve F //
        W'.IsShortNF ∧ W'.IsElliptic ∧ ∃ C : VariableChange F, C • c.out.1 = W' } where
  toFun W := ⟨W.1.1, W.1.2.1, W.1.2.2,
    (reducedSetoid_iff c.out W.1).mp (Quotient.exact ((Quotient.out_eq c).trans W.2.symm))⟩
  invFun W' := ⟨⟨W'.1, W'.2.1, W'.2.2.1⟩,
    (Quotient.sound ((reducedSetoid_iff c.out ⟨W'.1, W'.2.1, W'.2.2.1⟩).mpr W'.2.2.2)).symm.trans
      (Quotient.out_eq c)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma natCard_fiberReduced_eq {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (c : Quotient (reducedSetoid F)) :
    Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
        Quotient.mk (reducedSetoid F) W = c } =
      (Nat.card F - 1) / Nat.card c.out.1.autGroup := by
  rw [Nat.card_congr (fiberReducedEquiv c), ← numIsomReducedCurves_def]
  let _ := c.out.2.1
  let _ := c.out.2.2
  exact (numIsomReducedCurves_finiteField_eq h2 h3 c.out.1).2

/-- Orbit-counting identity for reduced Weierstrass elliptic curves over a finite field `F` with
`(2 : F) ≠ 0` and `(3 : F) ≠ 0`: summing `(Nat.card F - 1) / Nat.card c.out.1.autGroup` over the
isomorphism classes `c` gives `Nat.card F ^ 2 - Nat.card F`. -/
theorem sum_div_natCard_autGroup_reduced (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    [Fintype (Quotient (reducedSetoid F))] :
    ∑ c : Quotient (reducedSetoid F),
        (Nat.card F - 1) / Nat.card c.out.1.autGroup =
      Nat.card F ^ 2 - Nat.card F := by
  classical
  have : Finite (WeierstrassCurve F) := finite_weierstrassCurve
  let _ : Fintype { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } :=
    Fintype.ofFinite _
  let _ : ∀ c : Quotient (reducedSetoid F),
      Fintype { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
        Quotient.mk (reducedSetoid F) W = c } := fun _ ↦ Fintype.ofFinite _
  let e : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } ≃
      Σ c : Quotient (reducedSetoid F),
        { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
          Quotient.mk (reducedSetoid F) W = c } :=
    { toFun := fun W ↦ ⟨Quotient.mk (reducedSetoid F) W, ⟨W, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨c, ⟨W, hWc⟩⟩ ↦ by subst hWc; rfl }
  have hcard :
      numReducedCurves F =
        ∑ c : Quotient (reducedSetoid F),
          (Nat.card F - 1) / Nat.card c.out.1.autGroup := by
    rw [numReducedCurves_def, Nat.card_eq_fintype_card, Fintype.card_congr e,
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact natCard_fiberReduced_eq h2 h3 c
  rw [← hcard, numReducedCurves_finiteField F h2 h3]

private lemma reducedSetoid_a₄_eq_zero_iff {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W₁ W₂ : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic })
    (hr : (reducedSetoid F).r W₁ W₂) :
    W₁.1.a₄ = 0 ↔ W₂.1.a₄ = 0 := by
  let _ := W₁.2.1
  let _ := W₂.2.1
  rcases (exists_variableChange_iff_exists_scaleHom h2.isUnit h3.isUnit W₁.1 W₂.1).mp
    ((reducedSetoid_iff W₁ W₂).mp hr) with ⟨u, hu⟩
  have h4 : W₂.1.a₄ = (u⁻¹ : Fˣ) ^ 4 * W₁.1.a₄ := by
    have h := congrArg WeierstrassCurve.a₄ hu
    rw [← shortCurve_a₄_a₆ W₁.1, VariableChange.scaleHom_smul_shortCurve, shortCurve_a₄] at h
    exact h.symm
  rw [h4, mul_eq_zero]
  simp

private lemma reducedSetoid_a₆_eq_zero_iff {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W₁ W₂ : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic })
    (hr : (reducedSetoid F).r W₁ W₂) :
    W₁.1.a₆ = 0 ↔ W₂.1.a₆ = 0 := by
  let _ := W₁.2.1
  let _ := W₂.2.1
  rcases (exists_variableChange_iff_exists_scaleHom h2.isUnit h3.isUnit W₁.1 W₂.1).mp
    ((reducedSetoid_iff W₁ W₂).mp hr) with ⟨u, hu⟩
  have h6 : W₂.1.a₆ = (u⁻¹ : Fˣ) ^ 6 * W₁.1.a₆ := by
    have h := congrArg WeierstrassCurve.a₆ hu
    rw [← shortCurve_a₄_a₆ W₁.1, VariableChange.scaleHom_smul_shortCurve, shortCurve_a₆] at h
    exact h.symm
  rw [h6, mul_eq_zero]
  simp

private lemma natCard_classes_of_const_aut {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (P : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } → Prop)
    (hP : ∀ W₁ W₂, (reducedSetoid F).r W₁ W₂ → (P W₁ ↔ P W₂))
    {d k : ℕ} (hd0 : 0 < d) (hdd : d ∣ Nat.card F - 1)
    (hcard_aut : ∀ W, P W → Nat.card W.1.autGroup = d)
    (hcard_W : Nat.card { W // P W } = k * ((Nat.card F - 1) / d)) :
    Nat.card { c : Quotient (reducedSetoid F) // P c.out } = k := by
  classical
  have : Finite (WeierstrassCurve F) := finite_weierstrassCurve
  have : Finite (Quotient (reducedSetoid F)) := Quotient.finite _
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } :=
    Fintype.ofFinite _
  let _ : Fintype { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } // P W } :=
    Fintype.ofFinite _
  let _ : Fintype { c : Quotient (reducedSetoid F) // P c.out } := Fintype.ofFinite _
  let _ : ∀ c : Quotient (reducedSetoid F),
      Fintype { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
        Quotient.mk (reducedSetoid F) W = c } := fun _ ↦ Fintype.ofFinite _
  let e :
      { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } // P W } ≃
        Σ c : { c : Quotient (reducedSetoid F) // P c.out },
          { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
            Quotient.mk (reducedSetoid F) W = c.1 } :=
    { toFun := fun ⟨W, hW⟩ ↦
        ⟨⟨Quotient.mk (reducedSetoid F) W,
          (hP W (Quotient.mk (reducedSetoid F) W).out
            (Quotient.exact (Quotient.out_eq _).symm)).mp hW⟩,
          ⟨W, rfl⟩⟩
      invFun := fun ⟨⟨c, hc⟩, ⟨W, hWc⟩⟩ ↦
        ⟨W, (hP W c.out (Quotient.exact (hWc.trans (Quotient.out_eq c).symm))).mpr hc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨c, hc⟩, ⟨W, hWc⟩⟩
        dsimp only at hWc ⊢
        cases hWc
        rfl }
  have hsum :
      Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } // P W } =
        Nat.card { c : Quotient (reducedSetoid F) // P c.out } *
          ((Nat.card F - 1) / d) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
    calc
      ∑ c : { c : Quotient (reducedSetoid F) // P c.out },
          Fintype.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
            Quotient.mk (reducedSetoid F) W = c.1 }
        = ∑ c : { c : Quotient (reducedSetoid F) // P c.out },
            (Nat.card F - 1) / d := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Nat.card_eq_fintype_card, natCard_fiberReduced_eq h2 h3 c.1,
            hcard_aut c.1.out c.2]
      _ = Nat.card { c : Quotient (reducedSetoid F) // P c.out } *
            ((Nat.card F - 1) / d) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.card_eq_fintype_card (α := { c : Quotient (reducedSetoid F) // P c.out })]
  have hpos : 0 < (Nat.card F - 1) / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Finite.one_lt_card) hdd) hd0
  exact Nat.eq_of_mul_eq_mul_right hpos (hsum.symm.trans hcard_W)

private def shortCurveZeroA4EquivUnits {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Fˣ ≃ { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
      W.1.a₄ = 0 } where
  toFun b := ⟨⟨shortCurve 0 (b : F), inferInstance, by
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2.isUnit]
    have h27 : IsUnit (27 : F) := by
      rw [show (27 : F) = 3 ^ 3 by norm_num]
      exact h3.isUnit.pow 3
    simpa using h27.mul (b.isUnit.pow 2)⟩, shortCurve_a₄ 0 (b : F)⟩
  invFun W := Units.mk0 W.1.1.a₆ (by
    let _ := W.1.2.1
    let _ := W.1.2.2
    exact a₆_ne_zero_of_isShortNF_of_a₄_eq_zero W.1.1 W.2)
  left_inv b := Units.ext (shortCurve_a₆ 0 (b : F))
  right_inv W := by
    rcases W with ⟨⟨W, hshort, hell⟩, ha4⟩
    ext1
    ext1
    dsimp only
    rw [Units.val_mk0, ← ha4]
    exact shortCurve_a₄_a₆ W

private def shortCurveZeroA6EquivUnits {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Fˣ ≃ { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
      W.1.a₆ = 0 } where
  toFun a := ⟨⟨shortCurve (a : F) 0, inferInstance, by
    rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two h2.isUnit]
    have h4 : IsUnit (4 : F) := by
      rw [show (4 : F) = 2 ^ 2 by norm_num]
      exact h2.isUnit.pow 2
    simpa using h4.mul (a.isUnit.pow 3)⟩, shortCurve_a₆ (a : F) 0⟩
  invFun W := Units.mk0 W.1.1.a₄ (by
    let _ := W.1.2.1
    let _ := W.1.2.2
    exact a₄_ne_zero_of_isShortNF_of_a₆_eq_zero W.1.1 W.2)
  left_inv a := Units.ext (shortCurve_a₄ (a : F) 0)
  right_inv W := by
    rcases W with ⟨⟨W, hshort, hell⟩, ha6⟩
    ext1
    ext1
    dsimp only
    rw [Units.val_mk0, ← ha6]
    exact shortCurve_a₄_a₆ W

/-- Number of reduced isomorphism classes over `F` with `a₄ = 0` (`j = 0`) is `6` if
`Nat.card F % 3 = 1`, and `2` otherwise. -/
theorem natCard_reducedClasses_a₄_eq_zero (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card { c : Quotient (reducedSetoid F) // c.out.1.a₄ = 0 } =
      if Nat.card F % 3 = 1 then 6 else 2 := by
  let d : ℕ := if Nat.card F % 3 = 1 then 6 else 2
  have hd0 : 0 < d := by dsimp [d]; split_ifs <;> decide
  have hmod2 : Nat.card F % 2 = 1 := natCard_mod_two_eq_one F h2
  have hdd : d ∣ Nat.card F - 1 := by
    dsimp [d]
    split_ifs with hmod3
    · omega
    · omega
  have hcard_W :
      Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
          W.1.a₄ = 0 } = d * ((Nat.card F - 1) / d) := by
    rw [← Nat.card_congr (shortCurveZeroA4EquivUnits h2 h3), Nat.card_units,
      Nat.mul_div_cancel' hdd]
  refine natCard_classes_of_const_aut h2 h3 (fun W ↦ W.1.a₄ = 0)
    (reducedSetoid_a₄_eq_zero_iff h2 h3) hd0 hdd (fun W hW ↦ ?_) hcard_W
  let _ := W.2.1
  let _ := W.2.2
  exact natCard_autGroup_of_a₄_eq_zero h2 h3 W.1 hW

/-- Number of reduced isomorphism classes over `F` with `a₆ = 0` (`j = 1728`) is `4` if
`Nat.card F % 4 = 1`, and `2` otherwise. -/
theorem natCard_reducedClasses_a₆_eq_zero (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card { c : Quotient (reducedSetoid F) // c.out.1.a₆ = 0 } =
      if Nat.card F % 4 = 1 then 4 else 2 := by
  let d : ℕ := if Nat.card F % 4 = 1 then 4 else 2
  have hd0 : 0 < d := by dsimp [d]; split_ifs <;> decide
  have hmod2 : Nat.card F % 2 = 1 := natCard_mod_two_eq_one F h2
  have hdd : d ∣ Nat.card F - 1 := by
    dsimp [d]
    split_ifs with hmod4
    · omega
    · omega
  have hcard_W :
      Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
          W.1.a₆ = 0 } = d * ((Nat.card F - 1) / d) := by
    rw [← Nat.card_congr (shortCurveZeroA6EquivUnits h2), Nat.card_units,
      Nat.mul_div_cancel' hdd]
  refine natCard_classes_of_const_aut h2 h3 (fun W ↦ W.1.a₆ = 0)
    (reducedSetoid_a₆_eq_zero_iff h2 h3) hd0 hdd (fun W hW ↦ ?_) hcard_W
  let _ := W.2.1
  let _ := W.2.2
  exact natCard_autGroup_of_a₆_eq_zero h2 h3 W.1 hW

/-- Three-way disjoint partition of a type `α` by predicates `P` and `Q` with `P x → ¬ Q x`. -/
private noncomputable def threeWayPartitionEquiv {α : Type*} (P Q : α → Prop)
    (hPQ : ∀ x, P x → ¬ Q x) :
    α ≃ { x : α // P x } ⊕ { x : α // Q x } ⊕ { x : α // ¬ P x ∧ ¬ Q x } := by
  classical
  exact
    { toFun := fun x ↦
        if hP : P x then Sum.inl ⟨x, hP⟩
        else if hQ : Q x then Sum.inr (Sum.inl ⟨x, hQ⟩)
        else Sum.inr (Sum.inr ⟨x, hP, hQ⟩)
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl x) => x.1
        | Sum.inr (Sum.inr x) => x.1
      left_inv := fun x ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
        · dsimp only
          simp [hx]
        · dsimp only
          by_cases hP : P x
          · exact absurd hx (hPQ x hP)
          · simp [hP, hx]
        · dsimp only
          simp [hx.1, hx.2] }

/-- Number of reduced isomorphism classes over `F` with `a₄ ≠ 0` and `a₆ ≠ 0`
(`j ≠ 0, 1728`) is `2 * Nat.card F - 4`. -/
theorem natCard_reducedClasses_a₄_ne_zero_a₆_ne_zero (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card { c : Quotient (reducedSetoid F) // c.out.1.a₄ ≠ 0 ∧ c.out.1.a₆ ≠ 0 } =
      2 * Nat.card F - 4 := by
  have : Finite (WeierstrassCurve F) := finite_weierstrassCurve
  have hpart :
      Nat.card { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } =
        Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
            W.1.a₄ = 0 } +
          Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
              W.1.a₆ = 0 } +
          Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
              W.1.a₄ ≠ 0 ∧ W.1.a₆ ≠ 0 } := by
    have he := threeWayPartitionEquiv
      (fun W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } ↦ W.1.a₄ = 0)
      (fun W ↦ W.1.a₆ = 0)
      (fun W h4 ↦ by
        let _ := W.2.1; let _ := W.2.2
        exact a₆_ne_zero_of_isShortNF_of_a₄_eq_zero W.1 h4)
    rw [Nat.card_congr he, Nat.card_sum, Nat.card_sum, add_assoc]
  rw [← numReducedCurves_def, numReducedCurves_finiteField F h2 h3,
    ← Nat.card_congr (shortCurveZeroA4EquivUnits h2 h3),
    ← Nat.card_congr (shortCurveZeroA6EquivUnits h2), Nat.card_units] at hpart
  have hq5 : 5 ≤ Nat.card F := five_le_natCard F h2 h3
  have hmod2 : Nat.card F % 2 = 1 := natCard_mod_two_eq_one F h2
  have hdd2 : 2 ∣ Nat.card F - 1 := by omega
  have hcard_W :
      Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
          W.1.a₄ ≠ 0 ∧ W.1.a₆ ≠ 0 } =
        (2 * Nat.card F - 4) * ((Nat.card F - 1) / 2) := by
    have hsub :
        Nat.card { W : { W : WeierstrassCurve F // W.IsShortNF ∧ W.IsElliptic } //
            W.1.a₄ ≠ 0 ∧ W.1.a₆ ≠ 0 } = (Nat.card F - 1) * (Nat.card F - 2) := by
      have hsq : Nat.card F ^ 2 - Nat.card F =
          (Nat.card F - 1) + (Nat.card F - 1) + (Nat.card F - 1) * (Nat.card F - 2) := by
        zify [show 1 ≤ Nat.card F by omega, show 2 ≤ Nat.card F by omega,
          show Nat.card F ≤ Nat.card F ^ 2 by nlinarith]
        ring
      omega
    rw [hsub]
    calc
      (Nat.card F - 1) * (Nat.card F - 2)
        = (2 * ((Nat.card F - 1) / 2)) * (Nat.card F - 2) := by
            rw [Nat.mul_div_cancel' hdd2]
      _ = (2 * (Nat.card F - 2)) * ((Nat.card F - 1) / 2) := by ring
      _ = (2 * Nat.card F - 4) * ((Nat.card F - 1) / 2) := by
            congr 1
            omega
  refine natCard_classes_of_const_aut h2 h3
    (fun W ↦ W.1.a₄ ≠ 0 ∧ W.1.a₆ ≠ 0)
    (fun W₁ W₂ hr ↦ and_congr (not_congr (reducedSetoid_a₄_eq_zero_iff h2 h3 W₁ W₂ hr))
      (not_congr (reducedSetoid_a₆_eq_zero_iff h2 h3 W₁ W₂ hr)))
    (by decide : 0 < 2) hdd2 (fun W hW ↦ ?_) hcard_W
  let _ := W.2.1
  let _ := W.2.2
  exact natCard_autGroup_of_a₄_ne_zero_of_a₆_ne_zero h2 h3 W.1 hW.1 hW.2

/-- Number of isomorphism classes of reduced Weierstrass elliptic curves over a finite field `F`
with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, classified by `Nat.card F % 12`. -/
theorem numReducedClasses_finiteField (F : Type*) [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    numReducedClasses F =
      if Nat.card F % 12 = 1 then 2 * Nat.card F + 6
      else if Nat.card F % 12 = 5 then 2 * Nat.card F + 2
      else if Nat.card F % 12 = 7 then 2 * Nat.card F + 4
      else 2 * Nat.card F := by
  have : Finite (WeierstrassCurve F) := finite_weierstrassCurve
  have : Finite (Quotient (reducedSetoid F)) := Quotient.finite _
  have hpart :
      numReducedClasses F =
        Nat.card { c : Quotient (reducedSetoid F) // c.out.1.a₄ = 0 } +
          Nat.card { c : Quotient (reducedSetoid F) // c.out.1.a₆ = 0 } +
          Nat.card { c : Quotient (reducedSetoid F) // c.out.1.a₄ ≠ 0 ∧ c.out.1.a₆ ≠ 0 } := by
    have he := threeWayPartitionEquiv
      (fun c : Quotient (reducedSetoid F) ↦ c.out.1.a₄ = 0)
      (fun c ↦ c.out.1.a₆ = 0)
      (fun c h4 ↦ by
        let _ := c.out.2.1; let _ := c.out.2.2
        exact a₆_ne_zero_of_isShortNF_of_a₄_eq_zero c.out.1 h4)
    rw [numReducedClasses_def, Nat.card_congr he, Nat.card_sum, Nat.card_sum, add_assoc]
  rw [hpart, natCard_reducedClasses_a₄_eq_zero F h2 h3,
    natCard_reducedClasses_a₆_eq_zero F h2 h3,
    natCard_reducedClasses_a₄_ne_zero_a₆_ne_zero F h2 h3]
  have hq5 : 5 ≤ Nat.card F := five_le_natCard F h2 h3
  rcases natCard_mod_twelve_mem F h2 h3 with h12 | h12 | h12 | h12
  · have hm3 : Nat.card F % 3 = 1 := by omega
    have hm4 : Nat.card F % 4 = 1 := by omega
    simp [h12, hm3, hm4]
    omega
  · have hm3 : Nat.card F % 3 = 2 := by omega
    have hm4 : Nat.card F % 4 = 1 := by omega
    simp [h12, hm3, hm4]
    omega
  · have hm3 : Nat.card F % 3 = 1 := by omega
    have hm4 : Nat.card F % 4 = 3 := by omega
    simp [h12, hm3, hm4]
    omega
  · have hm3 : Nat.card F % 3 = 2 := by omega
    have hm4 : Nat.card F % 4 = 3 := by omega
    simp [h12, hm3, hm4]
    omega

end OrbitCountingAndClassCount

end Papers.arxiv_2310_11768
