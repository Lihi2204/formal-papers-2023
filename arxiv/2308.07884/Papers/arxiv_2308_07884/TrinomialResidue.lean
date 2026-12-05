module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Grand Motzkin paths and
   $\{0,1,2\}$-trees -- a simple bijection", arXiv:2308.07884, https://arxiv.org/abs/2308.07884.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07884.GeneratingSeries

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Comtet Trinomial Coefficients, Prodinger's Substitution, and Formal Laurent Residue Extraction

This module formalizes the Comtet trinomial coefficients $\binom{n, 3}{k} = [z^k](1+z+z^2)^n$,
Prodinger's formal substitution parameter $z(v) = v / (1 + v + v^2)$, compositional inversion with
the $\{0, 1, 2\}$-tree generating series $Q(z)$, the rational transformation of
$(1 - 2z - 3z^2)^{-1/2}$, and formal Laurent residue extractions over $\mathbb{Q}\llparenthesis v
\rrparenthesis$ from Section 3 of Helmut Prodinger, *"Grand Motzkin paths and $\{0,1,2\}$-trees --
a simple bijection"* (`arXiv:2308.07884v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.07884».trinomialCoeff`, `Papers.«arxiv-2308.07884».intTrinomialCoeff`,
  `Papers.«arxiv-2308.07884».trinomialCoeff_self_eq_centralTrinomial`,
  `Papers.«arxiv-2308.07884».trinomialCoeff_symm`,
  `Papers.«arxiv-2308.07884».trinomialCoeff_succ_add_two`,
  `Papers.«arxiv-2308.07884».intTrinomialCoeff_succ`:
  Comtet trinomial coefficients $\binom{n, 3}{k} = [z^k](1 + z + z^2)^n$, symmetry, and three-term
  recurrences.
- `Papers.«arxiv-2308.07884».prodingerSubst`,
  `Papers.«arxiv-2308.07884».subst_prodingerSubst_unaryBinaryTreeSeries`,
  `Papers.«arxiv-2308.07884».subst_prodingerSubst_grandMotzkinSeries`,
  `Papers.«arxiv-2308.07884».derivative_prodingerSubst`:
  Prodinger's parameter $z(v) = v / (1 + v + v^2)$, compositional inversion with $Q(z)$, rational
  transformation $(1 - 2z - 3z^2)^{-1/2} = (1 + v + v^2)/(1 - v^2)$, and formal derivative
  $dz/dv = (1 - v^2)/(1 + v + v^2)^2$.
- `Papers.«arxiv-2308.07884».coeff_grandMotzkinSeries`,
  `Papers.«arxiv-2308.07884».coeff_unaryBinaryTreeSeries_pow`,
  `Papers.«arxiv-2308.07884».motzkin_eq_intTrinomialCoeff_sub`,
  `Papers.«arxiv-2308.07884».coeff_levelMotzkinSeries`:
  exact formal Laurent residue extractions $[z^n] (1 - 2z - 3z^2)^{-1/2} = \binom{n, 3}{n}$ and
  $[z^n] Q^j = \binom{n - 1, 3}{n - j} - \binom{n - 1, 3}{n - j - 2}$ for $n \ge 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.07884v1`):

- Section 3, lines 273--295: Comtet trinomial coefficients $\binom{n, 3}{k} = [z^k](1 + z + z^2)^n$,
  substitution $z = v / (1 + v + v^2)$ with $Q(z) = v$ and
  $(1 - 2z - 3z^2)^{-1/2} = (1 + v + v^2)/(1 - v^2)$, and the formal coefficient extractions
  $[z^n](1 - 2z - 3z^2)^{-1/2} = \binom{n, 3}{n}$ and
  $[z^n] Q^j = \binom{n - 1, 3}{n - j} - \binom{n - 1, 3}{n - j - 2}$.
-/

@[expose] public section

open Filter Finset
open scoped LaurentSeries PowerSeries

namespace Papers.arxiv_2308_07884

/-! ### Comtet trinomial coefficients and Prodinger's rational substitution -/

section TrinomialAndSubstitution

/-- Comtet's trinomial coefficient $\binom{n, 3}{k} = [X^k](1 + X + X^2)^n \in \mathbb{N}$. -/
noncomputable def trinomialCoeff (n k : ℕ) : ℕ :=
  ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k

/-- Definitional expansion of `trinomialCoeff`. -/
theorem trinomialCoeff_def (n k : ℕ) :
    trinomialCoeff n k = ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k :=
  rfl

/-- Integer-indexed Comtet trinomial coefficient $\binom{n, 3}{k} \in \mathbb{Z}$ for $n \in
\mathbb{N}$ and $k \in \mathbb{Z}$, equal to $[v^k](1 + v + v^2)^n$ in $\mathbb{Z}\llparenthesis v
\rrparenthesis$ (hence $0$ for $k < 0$ or $k > 2n$). -/
noncomputable def intTrinomialCoeff (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (trinomialCoeff n k.toNat : ℤ) else 0

/-- Definitional expansion of `intTrinomialCoeff`. -/
theorem intTrinomialCoeff_def (n : ℕ) (k : ℤ) :
    intTrinomialCoeff n k = if 0 ≤ k then (trinomialCoeff n k.toNat : ℤ) else 0 :=
  rfl

/-- On nonnegative integer indices, `intTrinomialCoeff` casts `trinomialCoeff`. -/
@[simp, grind =]
theorem intTrinomialCoeff_natCast (n k : ℕ) :
    intTrinomialCoeff n (k : ℤ) = (trinomialCoeff n k : ℤ) := by
  simp [intTrinomialCoeff_def]

/-- On strictly negative integer indices, `intTrinomialCoeff` vanishes. -/
@[simp, grind =]
theorem intTrinomialCoeff_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) :
    intTrinomialCoeff n k = 0 := by
  rw [intTrinomialCoeff_def, ite_eq_right (not_le.mpr hk)]

/-- Combinatorial interpretation: `trinomialCoeff n k` counts ternary words $w : \mathrm{Fin}\, n
\to \mathrm{Fin}\, 3$ with coordinate sum $k$. -/
theorem trinomialCoeff_eq_card_fin_three (n k : ℕ) :
    trinomialCoeff n k =
      (Finset.univ.filter fun w : Fin n → Fin 3 ↦ ∑ i : Fin n, (w i : ℕ) = k).card := by
  rw [trinomialCoeff_def, Nat.coeff_one_add_X_add_X_sq_pow]

/-- At $n = 0$, $\binom{0, 3}{k} = \delta_{k, 0}$. -/
@[simp]
theorem trinomialCoeff_zero_left (k : ℕ) :
    trinomialCoeff 0 k = if k = 0 then 1 else 0 := by
  simp [trinomialCoeff_def, Polynomial.coeff_one]

/-- At $k = 0$, $\binom{n, 3}{0} = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem trinomialCoeff_zero_right (n : ℕ) : trinomialCoeff n 0 = 1 := by
  rw [trinomialCoeff_eq_card_fin_three]
  have hsingle : (Finset.univ.filter fun w : Fin n → Fin 3 ↦ ∑ i : Fin n, (w i : ℕ) = 0) =
      {fun _ ↦ 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.sum_eq_zero_iff]
    constructor
    · intro hw
      ext i
      exact hw i trivial
    · rintro rfl i _
      rfl
  rw [hsingle, Finset.card_singleton]

/-- Diagonal specialization: $\binom{n, 3}{n}$ equals the central trinomial coefficient
`Nat.centralTrinomial n`. -/
@[simp, grind =]
theorem trinomialCoeff_self_eq_centralTrinomial (n : ℕ) :
    trinomialCoeff n n = Nat.centralTrinomial n := by
  rw [trinomialCoeff_def, Nat.centralTrinomial_def]

/-- Support bound: $\binom{n, 3}{k} = 0$ whenever $k > 2n$. -/
theorem trinomialCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 * n < k) :
    trinomialCoeff n k = 0 := by
  rw [trinomialCoeff_eq_card_fin_three, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hsum
  have hle : ∑ i : Fin n, (w i : ℕ) ≤ ∑ _i : Fin n, 2 :=
    Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (w i).isLt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

/-- Integer support bound: `intTrinomialCoeff n k = 0` whenever $k > 2n$. -/
theorem intTrinomialCoeff_eq_zero_of_gt {n : ℕ} {k : ℤ} (hk : (2 * n : ℤ) < k) :
    intTrinomialCoeff n k = 0 := by
  rw [intTrinomialCoeff_def]
  split_ifs with h0
  · rw [trinomialCoeff_eq_zero_of_gt (by omega), Nat.cast_zero]
  · rfl

/-- Palindromic symmetry $\binom{n, 3}{2n - k} = \binom{n, 3}{k}$ for $0 \le k \le 2n$. -/
theorem trinomialCoeff_symm {n k : ℕ} (hk : k ≤ 2 * n) :
    trinomialCoeff n (2 * n - k) = trinomialCoeff n k := by
  rw [trinomialCoeff_eq_card_fin_three, trinomialCoeff_eq_card_fin_three]
  let flip : (Fin n → Fin 3) → (Fin n → Fin 3) :=
    fun w i ↦ ⟨2 - (w i : ℕ), by omega⟩
  have hflip_sum : ∀ w : Fin n → Fin 3,
      ∑ i : Fin n, (flip w i : ℕ) = 2 * n - ∑ i : Fin n, (w i : ℕ) := by
    intro w
    have hadd : (∑ i : Fin n, (flip w i : ℕ)) + ∑ i : Fin n, (w i : ℕ) = 2 * n := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin n, (flip w i : ℕ) + (w i : ℕ) = 2 := fun i ↦ by
        have hi := (w i).isLt
        change (2 - (w i : ℕ)) + (w i : ℕ) = 2
        omega
      simp_rw [hterm]
      simp [mul_comm]
    omega
  have hflip_invol : ∀ w : Fin n → Fin 3, flip (flip w) = w := by
    intro w
    ext i
    have hi := (w i).isLt
    change 2 - (2 - (w i : ℕ)) = (w i : ℕ)
    omega
  refine Finset.card_bij (fun w _ ↦ flip w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hflip_sum, hw]
    omega
  · intro w₁ _ w₂ _ h
    calc
      w₁ = flip (flip w₁) := (hflip_invol w₁).symm
      _ = flip (flip w₂) := congrArg flip h
      _ = w₂ := hflip_invol w₂
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨flip w, ?_, hflip_invol w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflip_sum, hw]

/-- Unrestricted integer symmetry $\binom{n, 3}{2n - k} = \binom{n, 3}{k}$ for all $k \in
\mathbb{Z}$. -/
theorem intTrinomialCoeff_symm (n : ℕ) (k : ℤ) :
    intTrinomialCoeff n ((2 * n : ℤ) - k) = intTrinomialCoeff n k := by
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [intTrinomialCoeff_of_neg n hk0, intTrinomialCoeff_eq_zero_of_gt (by omega)]
  · rcases lt_or_ge (2 * n : ℤ) k with hkn | hkn
    · rw [intTrinomialCoeff_of_neg n (by omega), intTrinomialCoeff_eq_zero_of_gt hkn]
    · lift k to ℕ using hk0
      have hk_le : k ≤ 2 * n := by omega
      have hsub : ((2 * n : ℤ) - (k : ℤ)) = ((2 * n - k : ℕ) : ℤ) := by omega
      rw [hsub, intTrinomialCoeff_natCast, intTrinomialCoeff_natCast, trinomialCoeff_symm hk_le]

/-- Coefficient extraction of $(1 + X + X^2)^n$ in any formal power series ring $R\llbracket X
\rrbracket$: $[X^k](1 + X + X^2)^n = \binom{n, 3}{k}$. -/
theorem coeff_one_add_X_add_X_sq_pow_powerSeries (R : Type*) [Semiring R] (n k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) ^ n) =
      (trinomialCoeff n k : R) := by
  have hpoly : (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n : Polynomial ℕ) :
      ℕ⟦X⟧) = (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℕ⟦X⟧) ^ n := by
    simp
  have hnat : PowerSeries.coeff k ((1 + PowerSeries.X + PowerSeries.X ^ 2 : ℕ⟦X⟧) ^ n) =
      trinomialCoeff n k := by
    rw [← hpoly, Polynomial.coeff_coe, trinomialCoeff_def]
  have hmap := congrArg (fun x : ℕ ↦ (x : R)) hnat
  have hser : ((1 + PowerSeries.X + PowerSeries.X ^ 2 : ℕ⟦X⟧) ^ n).map (Nat.castRingHom R) =
      (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) ^ n := by
    simp
  rw [← hser, PowerSeries.coeff_map]
  simpa using hmap

/-- Three-term Pascal--trinomial recurrence for `trinomialCoeff`:
$\binom{n+1, 3}{k+2} = \binom{n, 3}{k+2} + \binom{n, 3}{k+1} + \binom{n, 3}{k}$. -/
theorem trinomialCoeff_succ_add_two (n k : ℕ) :
    trinomialCoeff (n + 1) (k + 2) =
      trinomialCoeff n (k + 2) + trinomialCoeff n (k + 1) + trinomialCoeff n k := by
  let P : Polynomial ℕ := (1 + Polynomial.X + Polynomial.X ^ 2) ^ n
  have hexp : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (n + 1) =
      P + P * Polynomial.X + P * Polynomial.X ^ 2 := by
    dsimp [P]
    rw [pow_succ]
    ring
  rw [trinomialCoeff_def, hexp, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_pow]
  rfl

/-- Unrestricted integer-indexed Pascal--trinomial recurrence valid for every $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$:
$\binom{n+1, 3}{k} = \binom{n, 3}{k} + \binom{n, 3}{k-1} + \binom{n, 3}{k-2}$. -/
theorem intTrinomialCoeff_succ (n : ℕ) (k : ℤ) :
    intTrinomialCoeff (n + 1) k =
      intTrinomialCoeff n k + intTrinomialCoeff n (k - 1) + intTrinomialCoeff n (k - 2) := by
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [intTrinomialCoeff_of_neg _ hk0, intTrinomialCoeff_of_neg _ hk0,
      intTrinomialCoeff_of_neg _ (by omega), intTrinomialCoeff_of_neg _ (by omega)]
    simp
  · lift k to ℕ using hk0
    rcases k with _ | _ | m
    · change intTrinomialCoeff (n + 1) 0 =
          intTrinomialCoeff n 0 + intTrinomialCoeff n (0 - 1) + intTrinomialCoeff n (0 - 2)
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, intTrinomialCoeff_natCast,
        intTrinomialCoeff_natCast, trinomialCoeff_zero_right, trinomialCoeff_zero_right,
        intTrinomialCoeff_of_neg _ (by omega), intTrinomialCoeff_of_neg _ (by omega)]
      simp
    · change intTrinomialCoeff (n + 1) 1 =
          intTrinomialCoeff n 1 + intTrinomialCoeff n (1 - 1) + intTrinomialCoeff n (1 - 2)
      rw [show (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, intTrinomialCoeff_natCast,
        intTrinomialCoeff_natCast, intTrinomialCoeff_natCast,
        intTrinomialCoeff_of_neg _ (by omega), add_zero]
      let P : Polynomial ℕ := (1 + Polynomial.X + Polynomial.X ^ 2) ^ n
      have hexp : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (n + 1) =
          P + P * Polynomial.X + P * Polynomial.X ^ 2 := by
        dsimp [P]; rw [pow_succ]; ring
      norm_cast
      rw [trinomialCoeff_def, hexp, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_mul_X]
      have hX2 : (P * Polynomial.X ^ 2).coeff 1 = 0 := by
        rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
      rw [hX2, add_zero]
      rfl
    · have h1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have h2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
      rw [intTrinomialCoeff_natCast, intTrinomialCoeff_natCast, h1, h2,
        intTrinomialCoeff_natCast, intTrinomialCoeff_natCast, trinomialCoeff_succ_add_two]
      push_cast
      ring

/-- Prodinger's formal substitution parameter $z(X) = X (1 + X + X^2)^{-1} \in R\llbracket X
\rrbracket$. -/
noncomputable def prodingerSubst (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.lagrangeParam (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) (by simp)

/-- Definitional expansion of `prodingerSubst`. -/
theorem prodingerSubst_def (R : Type*) [CommRing R] :
    prodingerSubst R =
      PowerSeries.lagrangeParam (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) (by simp) :=
  rfl

/-- Explicit `invOfUnit` formula $z(X) = X \cdot (1 + X + X^2)^{-1}$ for `prodingerSubst R`. -/
theorem prodingerSubst_eq_X_mul_invOfUnit (R : Type*) [CommRing R] :
    prodingerSubst R =
      PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) 1 := by
  have hc : PowerSeries.constantCoeff (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) = 1 := by simp
  have hmul : prodingerSubst R * (1 + PowerSeries.X + PowerSeries.X ^ 2) = PowerSeries.X :=
    PowerSeries.lagrangeParam_mul_self _ (by simp)
  calc
    prodingerSubst R
      = prodingerSubst R * ((1 + PowerSeries.X + PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hc, mul_one]
    _ = (prodingerSubst R * (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
          PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 := by ring
    _ = PowerSeries.X *
          PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) 1 := by
        rw [hmul]

/-- Clearing the denominator of `prodingerSubst R`: $z(X)(1 + X + X^2) = X$. -/
theorem prodingerSubst_mul_one_add_X_add_X_sq (R : Type*) [CommRing R] :
    prodingerSubst R * (1 + PowerSeries.X + PowerSeries.X ^ 2) = PowerSeries.X :=
  PowerSeries.lagrangeParam_mul_self _ (by simp)

/-- The constant coefficient of `prodingerSubst R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_prodingerSubst {R : Type*} [CommRing R] :
    PowerSeries.constantCoeff (prodingerSubst R) = 0 :=
  PowerSeries.constantCoeff_lagrangeParam _ _

/-- The linear coefficient $[X^1] z(X)$ of `prodingerSubst R` is `1`. -/
@[simp, grind =]
theorem coeff_one_prodingerSubst {R : Type*} [CommRing R] :
    PowerSeries.coeff 1 (prodingerSubst R) = 1 := by
  have hc := congrArg (PowerSeries.coeff 1) (prodingerSubst_mul_one_add_X_add_X_sq R)
  rw [prodingerSubst_eq_X_mul_invOfUnit, mul_assoc, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_invOfUnit] at hc
  simp only [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, add_zero, zero_pow
    (by decide : 2 ≠ 0), mul_one, PowerSeries.coeff_one_X, inv_one] at hc
  rw [prodingerSubst_eq_X_mul_invOfUnit, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
  simp

/-- `prodingerSubst R` is substitutable into arbitrary formal power series. -/
theorem hasSubst_prodingerSubst (R : Type*) [CommRing R] :
    PowerSeries.HasSubst (prodingerSubst R) :=
  .of_constantCoeff_zero' constantCoeff_prodingerSubst

/-- `unaryBinaryTreeSeries R` coincides with the Lagrange solution series `lagrangeSeries` attached
to $\phi(X) = 1 + X + X^2$. -/
theorem unaryBinaryTreeSeries_eq_lagrangeSeries (R : Type*) [CommRing R] :
    unaryBinaryTreeSeries R =
      PowerSeries.lagrangeSeries (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) (by simp) := by
  refine (PowerSeries.eq_lagrangeSeries_iff _ (by simp)).mpr
    ⟨constantCoeff_unaryBinaryTreeSeries, ?_⟩
  have hQ : PowerSeries.HasSubst (unaryBinaryTreeSeries R) :=
    .of_constantCoeff_zero' constantCoeff_unaryBinaryTreeSeries
  have hsub : (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧).subst (unaryBinaryTreeSeries R) =
      1 + unaryBinaryTreeSeries R + unaryBinaryTreeSeries R ^ 2 := by
    rw [← PowerSeries.coe_substAlgHom hQ, map_add, map_add, map_one, map_pow,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hQ]
  rw [hsub]
  calc
    unaryBinaryTreeSeries R
      = PowerSeries.X + PowerSeries.X * unaryBinaryTreeSeries R +
          PowerSeries.X * unaryBinaryTreeSeries R ^ 2 :=
        (unaryBinaryTreeSeries_eq R).symm
    _ = PowerSeries.X *
          (1 + unaryBinaryTreeSeries R + unaryBinaryTreeSeries R ^ 2) := by ring

/-- First Prodinger substitution identity: $Q_R(z(v)) = v$ in $R\llbracket v \rrbracket$. -/
theorem subst_prodingerSubst_unaryBinaryTreeSeries (R : Type*) [CommRing R] :
    (unaryBinaryTreeSeries R).subst (prodingerSubst R) = PowerSeries.X := by
  rw [unaryBinaryTreeSeries_eq_lagrangeSeries, prodingerSubst_def]
  exact PowerSeries.subst_lagrangeSeries_left _ _

/-- Reciprocal compositional inverse identity: $z(Q_R(X)) = X$ in $R\llbracket X \rrbracket$. -/
theorem subst_unaryBinaryTreeSeries_prodingerSubst (R : Type*) [CommRing R] :
    (prodingerSubst R).subst (unaryBinaryTreeSeries R) = PowerSeries.X := by
  rw [unaryBinaryTreeSeries_eq_lagrangeSeries, prodingerSubst_def]
  exact PowerSeries.subst_lagrangeSeries_right _ _

/-- Substituting $z(v) = v / (1 + v + v^2)$ into the Motzkin generating series gives
$M_R(z(v)) = 1 + v + v^2$. -/
theorem subst_prodingerSubst_motzkinSeries (R : Type*) [CommRing R] :
    (PowerSeries.motzkinSeries R).subst (prodingerSubst R) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 := by
  have hz : PowerSeries.HasSubst (prodingerSubst R) := hasSubst_prodingerSubst R
  have h := congrArg (PowerSeries.substAlgHom hz)
    (one_add_unaryBinaryTreeSeries_add_sq R).symm
  simp only [map_add, map_one, map_pow, PowerSeries.coe_substAlgHom,
    subst_prodingerSubst_unaryBinaryTreeSeries] at h
  exact h

/-- Second Prodinger substitution identity: substituting $z = v / (1 + v + v^2)$ into the Grand
Motzkin series transforms it into $(1 + v + v^2) / (1 - v^2)$. -/
theorem subst_prodingerSubst_grandMotzkinSeries (R : Type*) [CommRing R] :
    (grandMotzkinSeries R).subst (prodingerSubst R) =
      (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : R⟦X⟧) 1 := by
  have hz : PowerSeries.HasSubst (prodingerSubst R) := hasSubst_prodingerSubst R
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ 2 : R⟦X⟧) = 1 := by simp
  have hmul := congrArg (PowerSeries.substAlgHom hz) (one_sub_sq_mul_grandMotzkinSeries R)
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
    subst_prodingerSubst_unaryBinaryTreeSeries, subst_prodingerSubst_motzkinSeries] at hmul
  calc
    (grandMotzkinSeries R).subst (prodingerSubst R)
      = 1 * (grandMotzkinSeries R).subst (prodingerSubst R) := (one_mul _).symm
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : R⟦X⟧) 1 * (1 - PowerSeries.X ^ 2)) *
          (grandMotzkinSeries R).subst (prodingerSubst R) := by
        rw [PowerSeries.invOfUnit_mul _ 1 hc]
    _ = ((1 - PowerSeries.X ^ 2) * (grandMotzkinSeries R).subst (prodingerSubst R)) *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : R⟦X⟧) 1 := by ring
    _ = (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : R⟦X⟧) 1 := by
        rw [hmul]

/-- Radical form of the second Prodinger substitution identity over rings with $2 \in R^\times$:
$(1 - 2z - 3z^2)^{-1/2}\big|_{z = v / (1 + v + v^2)} = (1 + v + v^2) / (1 - v^2)$. -/
theorem subst_prodingerSubst_invOfUnit_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (PowerSeries.invOfUnit (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)) 1).subst
        (prodingerSubst R) =
      (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : R⟦X⟧) 1 := by
  rw [← grandMotzkinSeries_eq_invOfUnit_posSqrt, subst_prodingerSubst_grandMotzkinSeries]

/-- Formal derivative identity $(1 + v + v^2)^2 z'(v) = 1 - v^2$ over any commutative ring $R$. -/
theorem mul_sq_derivative_prodingerSubst (R : Type*) [CommRing R] :
    (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) ^ 2 * d⁄dX (prodingerSubst R) =
      1 - PowerSeries.X ^ 2 := by
  let φ : R⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  have hdφ : d⁄dX φ = 1 + 2 * PowerSeries.X := by
    dsimp [φ]
    rw [map_add, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
      PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp
  have hprod : d⁄dX (prodingerSubst R * φ) = d⁄dX PowerSeries.X :=
    congrArg (d⁄dX) (prodingerSubst_mul_one_add_X_add_X_sq R)
  rw [Derivation.leibniz, PowerSeries.derivative_X, hdφ, smul_eq_mul, smul_eq_mul] at hprod
  have hmul : φ * (prodingerSubst R * (1 + 2 * PowerSeries.X) + φ * d⁄dX (prodingerSubst R)) =
      φ * 1 := congrArg (φ * ·) hprod
  have hzx : φ * prodingerSubst R = PowerSeries.X := by
    dsimp [φ]
    rw [mul_comm, prodingerSubst_mul_one_add_X_add_X_sq]
  calc
    φ ^ 2 * d⁄dX (prodingerSubst R)
      = φ * (prodingerSubst R * (1 + 2 * PowerSeries.X) + φ * d⁄dX (prodingerSubst R)) -
          (φ * prodingerSubst R) * (1 + 2 * PowerSeries.X) := by ring
    _ = φ * 1 - PowerSeries.X * (1 + 2 * PowerSeries.X) := by rw [hmul, hzx]
    _ = 1 - PowerSeries.X ^ 2 := by dsimp [φ]; ring

/-- Explicit formal derivative formula
$\frac{d}{dv}\!\left(\frac{v}{1 + v + v^2}\right) = \frac{1 - v^2}{(1 + v + v^2)^2}$ in
$R\llbracket v \rrbracket$. -/
theorem derivative_prodingerSubst (R : Type*) [CommRing R] :
    d⁄dX (prodingerSubst R) =
      (1 - PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) 1 ^ 2 := by
  let φ : R⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  have hc : PowerSeries.constantCoeff φ = 1 := by simp [φ]
  calc
    d⁄dX (prodingerSubst R)
      = (φ ^ 2 * d⁄dX (prodingerSubst R)) * PowerSeries.invOfUnit φ 1 ^ 2 := by
        calc
          d⁄dX (prodingerSubst R)
            = d⁄dX (prodingerSubst R) * (φ * PowerSeries.invOfUnit φ 1) ^ 2 := by
              rw [PowerSeries.mul_invOfUnit φ 1 hc, one_pow, mul_one]
          _ = (φ ^ 2 * d⁄dX (prodingerSubst R)) * PowerSeries.invOfUnit φ 1 ^ 2 := by ring
    _ = (1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit φ 1 ^ 2 := by
        rw [mul_sq_derivative_prodingerSubst]

end TrinomialAndSubstitution

/-! ### Formal Laurent residue extraction of coefficients -/

section FormalLaurentExtraction

private theorem single_neg_one_pow_rat (m : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ m = HahnSeries.single (-(m : ℤ)) (1 : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hexp : -(m : ℤ) + (-1 : ℤ) = -(((m + 1 : ℕ) : ℤ)) := by omega
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one, hexp]

private theorem prodingerSubst_order_rat : (prodingerSubst ℚ).order = 1 := by
  rw [← Nat.cast_one, PowerSeries.order_eq_nat]
  refine ⟨by simp, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private theorem prodingerSubst_ne_zero_rat : prodingerSubst ℚ ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  simp at hc

private theorem prodingerSubst_laurent_inv_rat :
    ((prodingerSubst ℚ : ℚ⸨X⸩))⁻¹ =
      HahnSeries.single (-1 : ℤ) (1 : ℚ) *
        ((1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    (prodingerSubst ℚ : ℚ⸨X⸩) *
        (HahnSeries.single (-1 : ℤ) (1 : ℚ) *
          ((1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) : ℚ⸨X⸩))
      = HahnSeries.single (-1 : ℤ) (1 : ℚ) *
          (((prodingerSubst ℚ : ℚ⸨X⸩) *
            ((1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) : ℚ⸨X⸩))) := by
        rw [mul_left_comm]
    _ = HahnSeries.single (-1 : ℤ) (1 : ℚ) *
          ((prodingerSubst ℚ * (1 + PowerSeries.X + PowerSeries.X ^ 2) : ℚ⟦X⟧) : ℚ⸨X⸩) := by
        rw [← PowerSeries.coe_mul]
    _ = HahnSeries.single (-1 : ℤ) (1 : ℚ) * HahnSeries.single 1 1 := by
        rw [prodingerSubst_mul_one_add_X_add_X_sq, PowerSeries.coe_X]
    _ = 1 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
        rfl

private theorem prodingerSubst_laurent_zpow_neg_succ_rat (n : ℕ) :
    (prodingerSubst ℚ : ℚ⸨X⸩) ^ (-((n + 1 : ℕ) : ℤ)) =
      HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) *
        (((1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ (n + 1)) : ℚ⸨X⸩) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, prodingerSubst_laurent_inv_rat, mul_pow,
    single_neg_one_pow_rat, ← PowerSeries.coe_pow]

/-- Formal Laurent residue computation over $\mathbb{Q}\llparenthesis X \rrparenthesis$ of the first
contour extraction: $[X^n] G_{\mathbb{Q}}(X) = \binom{n, 3}{n}$. -/
private theorem coeff_grandMotzkinSeries_rat (n : ℕ) :
    PowerSeries.coeff n (grandMotzkinSeries ℚ) = (trinomialCoeff n n : ℚ) := by
  let zQ : ℚ⟦X⟧ := prodingerSubst ℚ
  let φ : ℚ⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  have hz0 : PowerSeries.constantCoeff zQ = 0 := constantCoeff_prodingerSubst
  have hzne : zQ ≠ 0 := prodingerSubst_ne_zero_rat
  let F : ℚ⸨X⸩ := HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) * (grandMotzkinSeries ℚ : ℚ⸨X⸩)
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative
    hz0 hzne prodingerSubst_order_rat F
  have hidx : (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have hnonneg : ¬(n : ℤ) < 0 := by omega
  have hF_rhs : F.coeff (-1) = PowerSeries.coeff n (grandMotzkinSeries ℚ) := by
    rw [HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe, ite_eq_right hnonneg,
      Int.natAbs_natCast]
  have hcancel : ((grandMotzkinSeries ℚ).subst zQ) * (φ ^ (n + 1) * d⁄dX zQ) = φ ^ n := by
    have hc1 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ 2 : ℚ⟦X⟧) = 1 := by simp
    have hinv_cancel : (1 - PowerSeries.X ^ 2 : ℚ⟦X⟧) *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : ℚ⟦X⟧) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 hc1
    calc
      ((grandMotzkinSeries ℚ).subst zQ) * (φ ^ (n + 1) * d⁄dX zQ)
        = (φ * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : ℚ⟦X⟧) 1) *
            (φ ^ (n + 1) * d⁄dX zQ) := by
          rw [subst_prodingerSubst_grandMotzkinSeries]
      _ = φ ^ n * ((φ ^ 2 * d⁄dX zQ) *
            PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : ℚ⟦X⟧) 1) := by
          rw [pow_succ φ n]
          ring
      _ = φ ^ n * ((1 - PowerSeries.X ^ 2) *
            PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : ℚ⟦X⟧) 1) := by
          rw [mul_sq_derivative_prodingerSubst]
      _ = φ ^ n := by rw [hinv_cancel, mul_one]
  have hF_lhs :
      (TauCeti.LaurentSeries.substAlgHom hz0 hzne F *
          _root_.LaurentSeries.derivative ℚ (zQ : ℚ⸨X⸩)).coeff (-1) =
        (trinomialCoeff n n : ℚ) := by
    have hprod : TauCeti.LaurentSeries.substAlgHom hz0 hzne F *
        _root_.LaurentSeries.derivative ℚ (zQ : ℚ⸨X⸩) =
        HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ℚ) * ((φ ^ n : ℚ⟦X⟧) : ℚ⸨X⸩) := by
      rw [TauCeti.LaurentSeries.substAlgHom_single_mul_coe, ← PowerSeries.coe_derivative,
        prodingerSubst_laurent_zpow_neg_succ_rat, mul_assoc, mul_assoc, ← PowerSeries.coe_pow]
      congr 2
      rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul]
      congr 1
      calc
        (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ (n + 1) *
            ((grandMotzkinSeries ℚ).subst zQ * d⁄dX zQ)
          = ((grandMotzkinSeries ℚ).subst zQ) * (φ ^ (n + 1) * d⁄dX zQ) := by
            change φ ^ (n + 1) * _ = _; ring
        _ = φ ^ n := hcancel
    rw [hprod, HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe,
      ite_eq_right hnonneg, Int.natAbs_natCast, coeff_one_add_X_add_X_sq_pow_powerSeries]
  rw [← hF_rhs, ← hres, hF_lhs]

/-- First exact enumeration formula: over any commutative ring $R$, the $n$-th coefficient of
`grandMotzkinSeries R` equals the central trinomial coefficient $\binom{n, 3}{n}$. -/
theorem coeff_grandMotzkinSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (grandMotzkinSeries R) = (trinomialCoeff n n : R) := by
  have hint : PowerSeries.coeff n (grandMotzkinSeries ℤ) = (trinomialCoeff n n : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    have hmap := congrArg (PowerSeries.coeff n) (map_grandMotzkinSeries ℤ (Int.castRingHom ℚ))
    rw [PowerSeries.coeff_map] at hmap
    simpa [Int.castRingHom] using hmap.trans (coeff_grandMotzkinSeries_rat n)
  have hR := congrArg (PowerSeries.coeff n) (map_grandMotzkinSeries ℤ (Int.castRingHom R))
  rw [PowerSeries.coeff_map, hint] at hR
  simpa using hR.symm

/-- Radical form of the first enumeration formula: over any commutative ring $R$ in which $2$ is
invertible, $[X^n] (1 - 2X - 3X^2)^{-1/2} = \binom{n, 3}{n}$. -/
theorem coeff_invOfUnit_posSqrt_motzkinDiscriminant (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.invOfUnit (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)) 1) =
      (trinomialCoeff n n : R) := by
  rw [← grandMotzkinSeries_eq_invOfUnit_posSqrt, coeff_grandMotzkinSeries]

/-- Equivalence with `Nat.centralTrinomial`: $[X^n] G_R(X) = C_n$. -/
theorem coeff_grandMotzkinSeries_eq_centralTrinomial (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (grandMotzkinSeries R) = (Nat.centralTrinomial n : R) := by
  rw [coeff_grandMotzkinSeries, trinomialCoeff_self_eq_centralTrinomial]

/-- For every $n \in \mathbb{N}$, $[X^{n+2}] \text{superTreeSeries } R = \binom{n, 3}{n}$. -/
theorem coeff_add_two_superTreeSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (n + 2) (superTreeSeries R) = (trinomialCoeff n n : R) := by
  rw [superTreeSeries_eq_X_sq_mul_grandMotzkinSeries, PowerSeries.coeff_X_pow_mul,
    coeff_grandMotzkinSeries]

/-- Formal Laurent residue computation over $\mathbb{Q}\llparenthesis X \rrparenthesis$ of the
second contour extraction: for every $n, j \in \mathbb{N}$,
$[X^{n+1}] Q_{\mathbb{Q}}(X)^j = \binom{n, 3}{n + 1 - j} - \binom{n, 3}{n - 1 - j}$. -/
private theorem coeff_succ_unaryBinaryTreeSeries_pow_rat (n j : ℕ) :
    PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries ℚ ^ j) =
      (intTrinomialCoeff n ((n + 1 : ℤ) - j) -
        intTrinomialCoeff n ((n : ℤ) - j - 1) : ℚ) := by
  let zQ : ℚ⟦X⟧ := prodingerSubst ℚ
  let φ : ℚ⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  have hz0 : PowerSeries.constantCoeff zQ = 0 := constantCoeff_prodingerSubst
  have hzne : zQ ≠ 0 := prodingerSubst_ne_zero_rat
  let F : ℚ⸨X⸩ := HahnSeries.single (-((n + 2 : ℕ) : ℤ)) (1 : ℚ) *
    ((unaryBinaryTreeSeries ℚ ^ j : ℚ⟦X⟧) : ℚ⸨X⸩)
  have hres := TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative
    hz0 hzne prodingerSubst_order_rat F
  have hidx : (-1 : ℤ) - -((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
  have hnonneg : ¬((n + 1 : ℕ) : ℤ) < 0 := by omega
  have hF_rhs : F.coeff (-1) = PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries ℚ ^ j) := by
    rw [HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe, ite_eq_right hnonneg,
      Int.natAbs_natCast]
  have hQj_sub : (unaryBinaryTreeSeries ℚ ^ j).subst zQ = PowerSeries.X ^ j := by
    have hz : PowerSeries.HasSubst zQ := hasSubst_prodingerSubst ℚ
    rw [← PowerSeries.coe_substAlgHom hz, map_pow, PowerSeries.coe_substAlgHom,
      subst_prodingerSubst_unaryBinaryTreeSeries]
  have hcancel : PowerSeries.X ^ j * (φ ^ (n + 2) * d⁄dX zQ) =
      PowerSeries.X ^ j * ((1 - PowerSeries.X ^ 2) * φ ^ n) := by
    calc
      PowerSeries.X ^ j * (φ ^ (n + 2) * d⁄dX zQ)
        = PowerSeries.X ^ j * ((φ ^ 2 * d⁄dX zQ) * φ ^ n) := by
          rw [show n + 2 = n + 1 + 1 from rfl, pow_succ φ (n + 1), pow_succ φ n]
          ring
      _ = PowerSeries.X ^ j * ((1 - PowerSeries.X ^ 2) * φ ^ n) := by
          rw [mul_sq_derivative_prodingerSubst]
  have hprod : TauCeti.LaurentSeries.substAlgHom hz0 hzne F *
      _root_.LaurentSeries.derivative ℚ (zQ : ℚ⸨X⸩) =
      HahnSeries.single (-((n + 2 : ℕ) : ℤ)) (1 : ℚ) *
        (((PowerSeries.X ^ j * ((1 - PowerSeries.X ^ 2) * φ ^ n)) : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [TauCeti.LaurentSeries.substAlgHom_single_mul_coe, hQj_sub, ← PowerSeries.coe_derivative,
      prodingerSubst_laurent_zpow_neg_succ_rat (n + 1), mul_assoc, mul_assoc,
      ← PowerSeries.coe_pow]
    congr 2
    rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul]
    congr 1
    calc
      (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ (n + 1 + 1) *
          (PowerSeries.X ^ j * d⁄dX zQ)
        = PowerSeries.X ^ j * (φ ^ (n + 2) * d⁄dX zQ) := by
          change φ ^ (n + 2) * _ = _; ring
      _ = PowerSeries.X ^ j * ((1 - PowerSeries.X ^ 2) * φ ^ n) := hcancel
  have hcoeff_poly : PowerSeries.coeff (n + 1)
      (PowerSeries.X ^ j * ((1 - PowerSeries.X ^ 2) * φ ^ n)) =
      (intTrinomialCoeff n ((n + 1 : ℤ) - j) -
        intTrinomialCoeff n ((n : ℤ) - j - 1) : ℚ) := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hjn
    · have hexp : (1 - PowerSeries.X ^ 2) * φ ^ n = φ ^ n - PowerSeries.X ^ 2 * φ ^ n := by ring
      rw [hexp, map_sub, coeff_one_add_X_add_X_sq_pow_powerSeries, PowerSeries.coeff_X_pow_mul']
      have h1 : ((n + 1 : ℤ) - (j : ℤ)) = ((n + 1 - j : ℕ) : ℤ) := by omega
      rw [h1, intTrinomialCoeff_natCast]
      split_ifs with h2
      · rw [coeff_one_add_X_add_X_sq_pow_powerSeries]
        have h2' : ((n : ℤ) - (j : ℤ) - 1) = ((n + 1 - j - 2 : ℕ) : ℤ) := by omega
        rw [h2', intTrinomialCoeff_natCast]
        push_cast
        rfl
      · rw [intTrinomialCoeff_of_neg n (by omega)]
        simp
    · rw [intTrinomialCoeff_of_neg n (by omega), intTrinomialCoeff_of_neg n (by omega)]
      simp
  rw [← hF_rhs, ← hres, hprod, HahnSeries.coeff_single_mul, one_mul, hidx, PowerSeries.coeff_coe,
    ite_eq_right hnonneg, Int.natAbs_natCast, hcoeff_poly]

/-- Second exact enumeration formula (successor degree form, valid for all $n, j \in \mathbb{N}$
over any ring $R$):
$[X^{n+1}] Q_R(X)^j = \binom{n, 3}{n + 1 - j} - \binom{n, 3}{n - j - 1}$. -/
theorem coeff_succ_unaryBinaryTreeSeries_pow (R : Type*) [Ring R] (n j : ℕ) :
    PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries R ^ j) =
      (intTrinomialCoeff n ((n + 1 : ℤ) - j) -
        intTrinomialCoeff n ((n : ℤ) - j - 1) : R) := by
  have hint : PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries ℤ ^ j) =
      intTrinomialCoeff n ((n + 1 : ℤ) - j) - intTrinomialCoeff n ((n : ℤ) - j - 1) := by
    apply Int.cast_injective (α := ℚ)
    have hmap := congrArg (PowerSeries.coeff (n + 1))
      (show (unaryBinaryTreeSeries ℤ ^ j).map (Int.castRingHom ℚ) = unaryBinaryTreeSeries ℚ ^ j by
        rw [map_pow, map_unaryBinaryTreeSeries])
    rw [PowerSeries.coeff_map] at hmap
    simpa [Int.castRingHom] using hmap.trans (coeff_succ_unaryBinaryTreeSeries_pow_rat n j)
  have hR := congrArg (PowerSeries.coeff (n + 1))
    (show (unaryBinaryTreeSeries ℤ ^ j).map (Int.castRingHom R) = unaryBinaryTreeSeries R ^ j by
      rw [map_pow, map_unaryBinaryTreeSeries])
  rw [PowerSeries.coeff_map, hint] at hR
  simpa using hR.symm

/-- Second exact enumeration formula matching $[z^n] Q^j = \binom{n - 1, 3}{n - j} -
\binom{n - 1, 3}{n - j - 2}$ for all $n \ge 1$ and $j \in \mathbb{N}$ over any ring $R$. -/
theorem coeff_unaryBinaryTreeSeries_pow (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    PowerSeries.coeff n (unaryBinaryTreeSeries R ^ j) =
      (intTrinomialCoeff (n - 1) ((n : ℤ) - j) -
        intTrinomialCoeff (n - 1) ((n : ℤ) - j - 2) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm1 : m + 1 - 1 = m := by omega
  have hlhs : ((m + 1 : ℕ) : ℤ) - (j : ℤ) = (m + 1 : ℤ) - (j : ℤ) := by push_cast; rfl
  rw [hm1, hlhs]
  have hrhs : (m : ℤ) + 1 - (j : ℤ) - 2 = (m : ℤ) - (j : ℤ) - 1 := by omega
  rw [hrhs]
  exact coeff_succ_unaryBinaryTreeSeries_pow R m j

/-- Motzkin--trinomial identity ($j = 1$ specialization): for every $n \in \mathbb{N}$,
$M_n = \binom{n, 3}{n} - \binom{n, 3}{n - 2}$. -/
theorem motzkin_eq_intTrinomialCoeff_sub (n : ℕ) :
    (Nat.motzkin n : ℤ) = intTrinomialCoeff n n - intTrinomialCoeff n ((n : ℤ) - 2) := by
  have h := coeff_succ_unaryBinaryTreeSeries_pow ℤ n 1
  rw [pow_one, coeff_succ_unaryBinaryTreeSeries] at h
  have h1 : (n + 1 : ℤ) - ((1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have h2 : (n : ℤ) - ((1 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 := by omega
  rw [h1, h2] at h
  simpa using h

/-- Exact trinomial formula for Motzkin paths of length $n$ ending at level $k$:
$[X^n]\bigl(X^k M_{\mathbb{Z}}(X)^{k+1}\bigr) = \binom{n, 3}{n - k} - \binom{n, 3}{n - k - 2}$ for
all $n, k \in \mathbb{N}$. -/
theorem coeff_levelMotzkinSeries (R : Type*) [CommRing R] (n k : ℕ) :
    PowerSeries.coeff n (levelMotzkinSeries R k) =
      (intTrinomialCoeff n ((n : ℤ) - k) -
        intTrinomialCoeff n ((n : ℤ) - k - 2) : R) := by
  have hXQ : PowerSeries.X * levelMotzkinSeries R k = unaryBinaryTreeSeries R ^ (k + 1) := by
    rw [levelMotzkinSeries_def, unaryBinaryTreeSeries_def]
    ring
  calc
    PowerSeries.coeff n (levelMotzkinSeries R k)
      = PowerSeries.coeff (n + 1) (PowerSeries.X * levelMotzkinSeries R k) :=
        (PowerSeries.coeff_succ_X_mul n _).symm
    _ = PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries R ^ (k + 1)) := by rw [hXQ]
    _ = (intTrinomialCoeff n ((n : ℤ) - k) -
          intTrinomialCoeff n ((n : ℤ) - k - 2) : R) := by
        rw [coeff_succ_unaryBinaryTreeSeries_pow]
        have h1 : (n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
        have h2 : (n : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = (n : ℤ) - (k : ℤ) - 2 := by omega
        rw [h1, h2]

end FormalLaurentExtraction

end Papers.arxiv_2308_07884
