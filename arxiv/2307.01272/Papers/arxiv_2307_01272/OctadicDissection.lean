module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James A. Sellers,
"An Elementary Proof of a Conjecture of Saikia on Congruences for t-Colored Overpartitions",
arXiv:2307.01272 (v1), https://arxiv.org/abs/2307.01272v1 (published in Boletin de la Sociedad
Matematica Mexicana 30 (2024), Article 2). Original paper copyright (c) 2023 James A. Sellers,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.QSeries.DyadicTheta

/-!
# Octadic Dissection of Powers of the Dyadic Theta Prefix

Formal $8$-dissection and $2$-adic coefficient divisibility theory for powers of the three-factor
dyadic Ramanujan theta prefix
\[
  \theta_{\mathrm{oct}}(X) := \varphi(X)\,\varphi(X^2)^2\,\varphi(X^4)^4
    = \prod_{i = 0}^{2} \varphi\bigl(X^{2^i}\bigr)^{2^i}.
\]
Using the iterated $2$-dissections of $\varphi(X)$, $\varphi(X^2)$, and $\varphi(X^4)$ into series
in $X^8$, $X^{16}$, and $X^{32}$, we establish Sellers's explicit polynomial expansion of
$\theta_{\mathrm{oct}}(X)$ and prove via residue-class weight calculus on $\mathbb{Z}[\![X]\!]$
that for every integer $t \ge 1$ (and in particular every odd integer $t \ge 1$), the
$8$-dissection components of $\theta_{\mathrm{oct}}(X)^t$ are divisible by the moduli
$[1, 2, 4, 8, 2, 8, 8, 32]$ in residue classes $0, 1, \dots, 7$ modulo $8$.

## Main declarations

* `ColoredOverpartition.thetaOctadicPrefix`,
  `ColoredOverpartition.constantCoeff_thetaOctadicPrefix`,
  `ColoredOverpartition.isUnit_thetaOctadicPrefix`,
  `ColoredOverpartition.map_thetaOctadicPrefix`,
  `ColoredOverpartition.prod_range_three_dyadicRamanujanPhiFactor`: the three-factor dyadic theta
  prefix $\varphi(X)\varphi(X^2)^2\varphi(X^4)^4$ and its bridge to
  `PowerSeries.dyadicRamanujanPhiFactor`.
* `ColoredOverpartition.expand_two_ramanujanPhi_eq`,
  `ColoredOverpartition.expand_four_ramanujanPhi_eq`,
  `ColoredOverpartition.ramanujanPhi_eq_expand_sixteen_add`,
  `ColoredOverpartition.thetaOctadicPrefix_eq_factored`,
  `ColoredOverpartition.thetaOctadicPrefix_eq_expanded`: iterated $2$-dissection identities and
  Sellers's $24$-group basis expansion of $\varphi(X)\varphi(X^2)^2\varphi(X^4)^4$.
* `ColoredOverpartition.octadicModulus`, `ColoredOverpartition.octadicSqModulus`,
  `ColoredOverpartition.HasOctadicWeights`, `ColoredOverpartition.HasOctadicWeights.mono`,
  `ColoredOverpartition.HasOctadicWeights.add`, `ColoredOverpartition.hasOctadicWeights_mul`,
  `ColoredOverpartition.HasOctadicWeights.mul_expand_eight`,
  `ColoredOverpartition.hasOctadicWeights_C_mul_X_pow_mul_expand_eight`,
  `ColoredOverpartition.hasOctadicWeights_iff_dvd_coeff_dissect_eight`: residue-class weight
  calculus modulo $8$ on $\mathbb{Z}[\![X]\!]$.
* `ColoredOverpartition.hasOctadicWeights_thetaOctadicPrefix`,
  `ColoredOverpartition.hasOctadicWeights_thetaOctadicPrefix_sq`,
  `ColoredOverpartition.HasOctadicWeights.mul_thetaOctadicPrefix_sq`,
  `ColoredOverpartition.hasOctadicWeights_thetaOctadicPrefix_pow_of_odd`,
  `ColoredOverpartition.hasOctadicWeights_thetaOctadicPrefix_pow_of_pos`,
  `ColoredOverpartition.dvd_coeff_dissect_eight_thetaOctadicPrefix_pow_of_pos`,
  `ColoredOverpartition.dvd_coeff_dissect_eight_thetaOctadicPrefix_pow_of_odd`,
  `ColoredOverpartition.octadicNormalizedDissect`,
  `ColoredOverpartition.exists_octadic_decomposition_thetaOctadicPrefix_pow`,
  `ColoredOverpartition.exists_octadic_decomposition_thetaOctadicPrefix_pow_of_pos`: basis case
  ($t = 1$), squared step factor ($t = 2$), inductive $2$-adic divisibility of $8$-dissections, and
  the $8$-dissection decomposition of $\bigl(\varphi(X)\varphi(X^2)^2\varphi(X^4)^4\bigr)^t$.

## Source correspondence

Corresponds to `arXiv:2307.01272v1` (`main.tex`):

* Section 1 (`2-dissection`): iterated $2$-dissection dilations
  `ColoredOverpartition.expand_two_ramanujanPhi_eq`,
  `ColoredOverpartition.expand_four_ramanujanPhi_eq`, and
  `ColoredOverpartition.ramanujanPhi_eq_expand_sixteen_add` built from
  `PowerSeries.ramanujanPhi_eq_expand_four_add`.
* Section 2 (`mainthm2`, `table:1`, `table:2`): prefix factorization
  `ColoredOverpartition.prod_range_three_dyadicRamanujanPhiFactor`, explicit basis expansion
  `ColoredOverpartition.thetaOctadicPrefix_eq_expanded`, basis and induction-step divisibility
  checks `ColoredOverpartition.hasOctadicWeights_thetaOctadicPrefix`,
  `ColoredOverpartition.hasOctadicWeights_thetaOctadicPrefix_sq`, and
  `ColoredOverpartition.HasOctadicWeights.mul_thetaOctadicPrefix_sq`, and the $8$-dissection
  decomposition `ColoredOverpartition.exists_octadic_decomposition_thetaOctadicPrefix_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01272

namespace ColoredOverpartition

open scoped PowerSeries

/-! ### The Three-Factor Dyadic Theta Prefix and Iterated $2$-Dissections -/

section ThetaOctadicPrefix

private lemma expand_congr_left {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (hp : p ≠ 0) (hq : q ≠ 0 := by omega) (f : R⟦X⟧) :
    PowerSeries.expand p hp f = PowerSeries.expand q hq f := by
  subst h; rfl

section CommRing
variable (R : Type*) [CommRing R]

/-- The three-factor dyadic Ramanujan theta prefix
$\varphi(X)\,\varphi(X^2)^2\,\varphi(X^4)^4 \in R[\![X]\!]$. -/
noncomputable def thetaOctadicPrefix : R⟦X⟧ :=
  PowerSeries.ramanujanPhi R *
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi R) ^ 2 *
    PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi R) ^ 4

lemma thetaOctadicPrefix_def :
    thetaOctadicPrefix R =
      PowerSeries.ramanujanPhi R *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi R) ^ 2 *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi R) ^ 4 := rfl

@[simp, grind =] lemma constantCoeff_thetaOctadicPrefix :
    PowerSeries.constantCoeff (thetaOctadicPrefix R) = 1 := by
  rw [thetaOctadicPrefix_def, map_mul, map_mul, map_pow, map_pow,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    PowerSeries.constantCoeff_ramanujanPhi]
  ring

/-- The octadic theta prefix `thetaOctadicPrefix R` is a unit in `R⟦X⟧`. -/
theorem isUnit_thetaOctadicPrefix : IsUnit (thetaOctadicPrefix R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_thetaOctadicPrefix]
  exact isUnit_one

/-- Product of the first three dyadic Ramanujan theta factors:
$\prod_{i = 0}^{2} \varphi(X^{2^i})^{2^i} = \varphi(X)\,\varphi(X^2)^2\,\varphi(X^4)^4$. -/
theorem prod_range_three_dyadicRamanujanPhiFactor :
    (∏ i ∈ Finset.range 3, PowerSeries.dyadicRamanujanPhiFactor R i) =
      thetaOctadicPrefix R := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    PowerSeries.dyadicRamanujanPhiFactor_zero, PowerSeries.dyadicRamanujanPhiFactor_def R 1,
    PowerSeries.dyadicRamanujanPhiFactor_def R 2,
    expand_congr_left (show 2 ^ 1 = 2 from rfl),
    expand_congr_left (show 2 ^ 2 = 4 from rfl), thetaOctadicPrefix_def]
  ring

/-- Dilated $2$-dissection identity $\varphi(X^2) = \varphi(X^8) + 2 X^2 \psi(X^{16})$ in
`R⟦X⟧`. -/
theorem expand_two_ramanujanPhi_eq :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi R) =
      PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) +
        2 * PowerSeries.X ^ 2 *
          PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) := by
  have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
    (PowerSeries.ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, map_nsmul, map_mul, PowerSeries.expand_X,
    ← PowerSeries.expand_mul 2 (NeZero.ne 2) 4 (NeZero.ne 4),
    expand_congr_left (show 2 * 4 = 8 from rfl),
    ← PowerSeries.expand_mul 2 (NeZero.ne 2) 8 (NeZero.ne 8),
    expand_congr_left (show 2 * 8 = 16 from rfl), nsmul_eq_mul] at h
  rw [h]
  ring

/-- Dilated $2$-dissection identity $\varphi(X^4) = \varphi(X^{16}) + 2 X^4 \psi(X^{32})$ in
`R⟦X⟧`. -/
theorem expand_four_ramanujanPhi_eq :
    PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi R) =
      PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) +
        2 * PowerSeries.X ^ 4 *
          PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) := by
  have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
    (PowerSeries.ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, map_nsmul, map_mul, PowerSeries.expand_X,
    ← PowerSeries.expand_mul 4 (NeZero.ne 4) 4 (NeZero.ne 4),
    expand_congr_left (show 4 * 4 = 16 from rfl),
    ← PowerSeries.expand_mul 4 (NeZero.ne 4) 8 (NeZero.ne 8),
    expand_congr_left (show 4 * 8 = 32 from rfl), nsmul_eq_mul] at h
  rw [h]
  ring

/-- Two-step $4$- and $8$-dissection of $\varphi(X)$:
$\varphi(X) = \varphi(X^{16}) + 2 X^4 \psi(X^{32}) + 2 X \psi(X^8)$ in `R⟦X⟧`. -/
theorem ramanujanPhi_eq_expand_sixteen_add :
    PowerSeries.ramanujanPhi R =
      PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) +
        2 * PowerSeries.X ^ 4 *
          PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) +
        2 * PowerSeries.X *
          PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) := by
  conv_lhs => rw [PowerSeries.ramanujanPhi_eq_expand_four_add, expand_four_ramanujanPhi_eq]
  rw [nsmul_eq_mul]
  ring

/-- Factored octadic substitution for $\varphi(X)\varphi(X^2)^2\varphi(X^4)^4$ in terms of
$\varphi(X^8)$, $\varphi(X^{16})$, $\psi(X^8)$, $\psi(X^{16})$, and $\psi(X^{32})$. -/
theorem thetaOctadicPrefix_eq_factored :
    thetaOctadicPrefix R =
      ((PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) +
          2 * PowerSeries.X ^ 4 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R)) +
        2 * PowerSeries.X *
          PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R)) *
      (PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) +
        2 * PowerSeries.X ^ 2 *
          PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R)) ^ 2 *
      (PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) +
        2 * PowerSeries.X ^ 4 *
          PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R)) ^ 4 := by
  rw [thetaOctadicPrefix_def, expand_two_ramanujanPhi_eq, expand_four_ramanujanPhi_eq]
  nth_rw 1 [ramanujanPhi_eq_expand_sixteen_add]

/-- Complete $24$-degree-group polynomial expansion of $\varphi(X)\varphi(X^2)^2\varphi(X^4)^4$ in
powers of $X$ with coefficients in $\mathbb{Z}[\varphi(X^8), \varphi(X^{16}), \psi(X^8),
\psi(X^{16}), \psi(X^{32})]$ over any commutative ring `R`. -/
theorem thetaOctadicPrefix_eq_expanded :
    thetaOctadicPrefix R =
      128 * PowerSeries.X ^ 24 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 5 +
      128 * PowerSeries.X ^ 22 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 5 +
      128 * PowerSeries.X ^ 21 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 4 +
      PowerSeries.X ^ 20 *
        (32 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 5 +
          320 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 4) +
      128 * PowerSeries.X ^ 19 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 4 +
      320 * PowerSeries.X ^ 18 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 4 +
      PowerSeries.X ^ 17 *
        (32 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 4 +
          256 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 3) +
      PowerSeries.X ^ 16 *
        (80 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 4 +
          320 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 3) +
      256 * PowerSeries.X ^ 15 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 3 +
      320 * PowerSeries.X ^ 14 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 2 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 3 +
      PowerSeries.X ^ 13 *
        (64 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 3 +
          192 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 2) +
      PowerSeries.X ^ 12 *
        (80 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 3 +
          160 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 3 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 2) +
      192 * PowerSeries.X ^ 11 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 2 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 2 +
      160 * PowerSeries.X ^ 10 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 3 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 2 +
      PowerSeries.X ^ 9 *
        (48 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 2 +
          64 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 3 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R)) +
      PowerSeries.X ^ 8 *
        (40 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 3 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) ^ 2 +
          40 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 4 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R)) +
      64 * PowerSeries.X ^ 7 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 3 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) +
      40 * PowerSeries.X ^ 6 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 4 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) +
      PowerSeries.X ^ 5 *
        (16 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 3 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) +
          8 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 4 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2) +
      PowerSeries.X ^ 4 *
        (10 * PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 4 *
            PowerSeries.expand 32 (NeZero.ne 32) (PowerSeries.ramanujanPsi R) +
          4 * PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 5 *
            PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) ^ 2) +
      8 * PowerSeries.X ^ 3 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 4 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) +
      4 * PowerSeries.X ^ 2 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 5 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPsi R) +
      2 * PowerSeries.X *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 4 *
        PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi R) +
      PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPhi R) ^ 2 *
        PowerSeries.expand 16 (NeZero.ne 16) (PowerSeries.ramanujanPhi R) ^ 5 := by
  rw [thetaOctadicPrefix_eq_factored]
  ring

end CommRing

@[simp] lemma map_thetaOctadicPrefix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (thetaOctadicPrefix R) = thetaOctadicPrefix S := by
  have hphi : PowerSeries.map φ (PowerSeries.ramanujanPhi R) = PowerSeries.ramanujanPhi S := by
    rw [PowerSeries.ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries,
      PowerSeries.ramanujanPhi_eq_one_add_two_mul_positiveSquareSeries,
      map_add, map_one, map_mul, map_ofNat, PowerSeries.map_positiveSquareSeries]
  rw [thetaOctadicPrefix_def, thetaOctadicPrefix_def, map_mul, map_mul, map_pow, map_pow,
    PowerSeries.map_expand, PowerSeries.map_expand, hphi]

end ThetaOctadicPrefix

/-! ### Octadic Moduli and Residue-Class Weight Calculus on $\mathbb{Z}[\![X]\!]$ -/

section OctadicWeights

/-- Residue-class divisibility moduli $[1, 2, 4, 8, 2, 8, 8, 32]$ modulo $8$ governing the
$8$-dissection of powers of `thetaOctadicPrefix ℤ`. -/
def octadicModulus : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 32

lemma octadicModulus_def (j : Fin 8) :
    octadicModulus j =
      match j with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 4
      | ⟨3, _⟩ => 8
      | ⟨4, _⟩ => 2
      | ⟨5, _⟩ => 8
      | ⟨6, _⟩ => 8
      | ⟨7, _⟩ => 32 := rfl

@[simp, grind =] lemma octadicModulus_zero : octadicModulus 0 = 1 := rfl
@[simp, grind =] lemma octadicModulus_one : octadicModulus 1 = 2 := rfl
@[simp, grind =] lemma octadicModulus_two : octadicModulus 2 = 4 := rfl
@[simp, grind =] lemma octadicModulus_three : octadicModulus 3 = 8 := rfl
@[simp, grind =] lemma octadicModulus_four : octadicModulus 4 = 2 := rfl
@[simp, grind =] lemma octadicModulus_five : octadicModulus 5 = 8 := rfl
@[simp, grind =] lemma octadicModulus_six : octadicModulus 6 = 8 := rfl
@[simp, grind =] lemma octadicModulus_seven : octadicModulus 7 = 32 := rfl

/-- Every octadic modulus `octadicModulus j` is strictly positive. -/
theorem octadicModulus_pos (j : Fin 8) : 0 < octadicModulus j := by
  revert j; decide

/-- Every octadic modulus `octadicModulus j` divides $32$. -/
theorem octadicModulus_dvd_thirty_two (j : Fin 8) : octadicModulus j ∣ 32 := by
  revert j; decide

/-- Strengthened residue-class divisibility moduli $[1, 4, 4, 32, 4, 8, 32, 32]$ modulo $8$
satisfied by the squared prefix `thetaOctadicPrefix ℤ ^ 2`. -/
def octadicSqModulus : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 32
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 32
  | ⟨7, _⟩ => 32

lemma octadicSqModulus_def (j : Fin 8) :
    octadicSqModulus j =
      match j with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 4
      | ⟨2, _⟩ => 4
      | ⟨3, _⟩ => 32
      | ⟨4, _⟩ => 4
      | ⟨5, _⟩ => 8
      | ⟨6, _⟩ => 32
      | ⟨7, _⟩ => 32 := rfl

@[simp, grind =] lemma octadicSqModulus_zero : octadicSqModulus 0 = 1 := rfl
@[simp, grind =] lemma octadicSqModulus_one : octadicSqModulus 1 = 4 := rfl
@[simp, grind =] lemma octadicSqModulus_two : octadicSqModulus 2 = 4 := rfl
@[simp, grind =] lemma octadicSqModulus_three : octadicSqModulus 3 = 32 := rfl
@[simp, grind =] lemma octadicSqModulus_four : octadicSqModulus 4 = 4 := rfl
@[simp, grind =] lemma octadicSqModulus_five : octadicSqModulus 5 = 8 := rfl
@[simp, grind =] lemma octadicSqModulus_six : octadicSqModulus 6 = 32 := rfl
@[simp, grind =] lemma octadicSqModulus_seven : octadicSqModulus 7 = 32 := rfl

/-- Every squared-step octadic modulus `octadicSqModulus j` is strictly positive. -/
theorem octadicSqModulus_pos (j : Fin 8) : 0 < octadicSqModulus j := by
  revert j; decide

/-- Pointwise divisibility `octadicModulus j ∣ octadicSqModulus j` for every residue class
`j : Fin 8`. -/
theorem octadicModulus_dvd_octadicSqModulus (j : Fin 8) :
    octadicModulus j ∣ octadicSqModulus j := by
  revert j; decide

/-- Coefficientwise residue-class divisibility predicate on `ℤ⟦X⟧`: for every $n \in \mathbb{N}$,
`w (Fin.ofNat 8 n)` divides `[X^n] f`. -/
def HasOctadicWeights (w : Fin 8 → ℕ) (f : ℤ⟦X⟧) : Prop :=
  ∀ n : ℕ, (w (Fin.ofNat 8 n) : ℤ) ∣ PowerSeries.coeff n f

lemma HasOctadicWeights_def (w : Fin 8 → ℕ) (f : ℤ⟦X⟧) :
    HasOctadicWeights w f = ∀ n : ℕ, (w (Fin.ofNat 8 n) : ℤ) ∣ PowerSeries.coeff n f := rfl

@[simp, grind =] lemma hasOctadicWeights_iff (w : Fin 8 → ℕ) (f : ℤ⟦X⟧) :
    HasOctadicWeights w f ↔ ∀ n : ℕ, (w (Fin.ofNat 8 n) : ℤ) ∣ PowerSeries.coeff n f := Iff.rfl

private lemma fin_ofNat_eight_add (a b : ℕ) :
    Fin.ofNat 8 (a + b) = Fin.ofNat 8 a + Fin.ofNat 8 b := by
  ext
  simp [Fin.add_def, Nat.add_mod]

private lemma fin_ofNat_eight_mul_add (j : Fin 8) (q : ℕ) :
    Fin.ofNat 8 (8 * q + j.1) = j := by
  ext
  have hj : j.1 < 8 := j.2
  change (8 * q + j.1) % 8 = j.1
  omega

/-- Monotonicity of `HasOctadicWeights` under pointwise modulus divisibility. -/
theorem HasOctadicWeights.mono {w₁ w₂ : Fin 8 → ℕ} (h : ∀ j, w₁ j ∣ w₂ j) {f : ℤ⟦X⟧}
    (hf : HasOctadicWeights w₂ f) : HasOctadicWeights w₁ f :=
  fun n ↦ (Int.ofNat_dvd.mpr (h (Fin.ofNat 8 n))).trans (hf n)

/-- The zero series satisfies `HasOctadicWeights w` for every weight profile `w`. -/
theorem HasOctadicWeights.zero (w : Fin 8 → ℕ) : HasOctadicWeights w 0 :=
  fun n ↦ by simp

/-- Closure of `HasOctadicWeights w` under addition in `ℤ⟦X⟧`. -/
theorem HasOctadicWeights.add {w : Fin 8 → ℕ} {f g : ℤ⟦X⟧}
    (hf : HasOctadicWeights w f) (hg : HasOctadicWeights w g) :
    HasOctadicWeights w (f + g) :=
  fun n ↦ by rw [map_add]; exact dvd_add (hf n) (hg n)

/-- Cauchy-product weight rule on `ℤ⟦X⟧`: if `w₃ (i + j) ∣ w₁ i * w₂ j` for all `i, j : Fin 8`,
then `HasOctadicWeights w₁ f` and `HasOctadicWeights w₂ g` imply
`HasOctadicWeights w₃ (f * g)`. -/
theorem hasOctadicWeights_mul {w₁ w₂ w₃ : Fin 8 → ℕ}
    (hw : ∀ i j : Fin 8, w₃ (i + j) ∣ w₁ i * w₂ j) {f g : ℤ⟦X⟧}
    (hf : HasOctadicWeights w₁ f) (hg : HasOctadicWeights w₂ g) :
    HasOctadicWeights w₃ (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp, fin_ofNat_eight_add]
  have hcast : (w₃ (Fin.ofNat 8 p.1 + Fin.ofNat 8 p.2) : ℤ) ∣
      (w₁ (Fin.ofNat 8 p.1) : ℤ) * (w₂ (Fin.ofNat 8 p.2) : ℤ) := by
    exact_mod_cast hw (Fin.ofNat 8 p.1) (Fin.ofNat 8 p.2)
  exact hcast.trans (mul_dvd_mul (hf p.1) (hg p.2))

/-- Right multiplication by any $X^8$-dilated series `expand 8 g` preserves `HasOctadicWeights w`.
-/
theorem HasOctadicWeights.mul_expand_eight {w : Fin 8 → ℕ} {f : ℤ⟦X⟧}
    (hf : HasOctadicWeights w f) (g : ℤ⟦X⟧) :
    HasOctadicWeights w (f * PowerSeries.expand 8 (NeZero.ne 8) g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases hdvd : 8 ∣ p.2
  · obtain ⟨q, hq⟩ := hdvd
    have hfin : Fin.ofNat 8 n = Fin.ofNat 8 p.1 := by
      ext
      change n % 8 = p.1 % 8
      omega
    rw [hfin]
    exact dvd_mul_of_dvd_left (hf p.1) _
  · rw [PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) g hdvd, mul_zero]
    exact dvd_zero _

/-- Left multiplication by any $X^8$-dilated series `expand 8 f` preserves `HasOctadicWeights w`.
-/
theorem HasOctadicWeights.expand_eight_mul {w : Fin 8 → ℕ} (f : ℤ⟦X⟧) {g : ℤ⟦X⟧}
    (hg : HasOctadicWeights w g) :
    HasOctadicWeights w (PowerSeries.expand 8 (NeZero.ne 8) f * g) := by
  rw [mul_comm]
  exact hg.mul_expand_eight f

private lemma hasOctadicWeights_C_mul_X_pow {w : Fin 8 → ℕ} {c : ℤ} {k : ℕ}
    (hc : (w (Fin.ofNat 8 k) : ℤ) ∣ c) :
    HasOctadicWeights w (PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ k) := by
  intro n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hnk : n = k
  · subst hnk; simpa using hc
  · simp [hnk]

/-- Monomial-shifted $X^8$-series rule: if `w (Fin.ofNat 8 k)` divides `c`, then
`C c * X ^ k * expand 8 g` satisfies `HasOctadicWeights w`. -/
theorem hasOctadicWeights_C_mul_X_pow_mul_expand_eight {w : Fin 8 → ℕ} {c : ℤ} {k : ℕ}
    (hc : (w (Fin.ofNat 8 k) : ℤ) ∣ c) (g : ℤ⟦X⟧) :
    HasOctadicWeights w
      (PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ k *
        PowerSeries.expand 8 (NeZero.ne 8) g) :=
  (hasOctadicWeights_C_mul_X_pow hc).mul_expand_eight g

private lemma hasOctadicWeights_expand_eight {w : Fin 8 → ℕ}
    (hw0 : (w 0 : ℤ) ∣ 1) (g : ℤ⟦X⟧) :
    HasOctadicWeights w (PowerSeries.expand 8 (NeZero.ne 8) g) := by
  simpa using hasOctadicWeights_C_mul_X_pow_mul_expand_eight (k := 0) (c := 1) hw0 g

private lemma hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight {w : Fin 8 → ℕ}
    {m k : ℕ} (hm : w (Fin.ofNat 8 k) ∣ m) (g : ℤ⟦X⟧) :
    HasOctadicWeights w
      ((m : ℤ⟦X⟧) * (PowerSeries.X : ℤ⟦X⟧) ^ k *
        PowerSeries.expand 8 (NeZero.ne 8) g) := by
  have hc : (w (Fin.ofNat 8 k) : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hm
  have hC : (PowerSeries.C (m : ℤ) : ℤ⟦X⟧) = (m : ℤ⟦X⟧) := map_natCast PowerSeries.C m
  simpa [hC] using hasOctadicWeights_C_mul_X_pow_mul_expand_eight hc g

/-- Equivalence between `HasOctadicWeights w f` and coefficientwise divisibility of the eight
dissection components `dissect 8 j.1 f`. -/
theorem hasOctadicWeights_iff_dvd_coeff_dissect_eight (w : Fin 8 → ℕ) (f : ℤ⟦X⟧) :
    HasOctadicWeights w f ↔
      ∀ (j : Fin 8) (n : ℕ),
        (w j : ℤ) ∣ PowerSeries.coeff n (PowerSeries.dissect 8 j.1 f) := by
  constructor
  · intro hf j n
    rw [PowerSeries.coeff_dissect]
    have h := hf (8 * n + j.1)
    rwa [fin_ofNat_eight_mul_add j n] at h
  · intro h m
    have hdiv : 8 * (m / 8) + (Fin.ofNat 8 m).1 = m := Nat.div_add_mod m 8
    have hm := h (Fin.ofNat 8 m) (m / 8)
    rwa [PowerSeries.coeff_dissect, hdiv] at hm

end OctadicWeights

/-! ### Basis Case ($t = 1$), Squared Step ($t = 2$), and $8$-Dissection Decomposition -/

section MainOctadicTheorem

private def weightPhiOne : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨4, _⟩ => 2
  | _ => 32

private def weightUFour : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨4, _⟩ => 8
  | _ => 32

private def weightUEight : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨4, _⟩ => 16
  | _ => 32

private def weightOddA : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 16
  | _ => 32

private def weightPhiTwoSq : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨4, _⟩ => 4
  | _ => 32

private def weightPhiTwoFourth : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨2, _⟩ => 8
  | ⟨4, _⟩ => 8
  | _ => 32

private lemma expand_sixteen_eq_expand_eight (f : ℤ⟦X⟧) :
    PowerSeries.expand 16 (NeZero.ne 16) f =
      PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.expand 2 (NeZero.ne 2) f) := by
  rw [← PowerSeries.expand_mul 8 (NeZero.ne 8) 2 (NeZero.ne 2),
    expand_congr_left (show 8 * 2 = 16 from rfl)]

private lemma expand_thirty_two_eq_expand_eight (f : ℤ⟦X⟧) :
    PowerSeries.expand 32 (NeZero.ne 32) f =
      PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.expand 4 (NeZero.ne 4) f) := by
  rw [← PowerSeries.expand_mul 8 (NeZero.ne 8) 4 (NeZero.ne 4),
    expand_congr_left (show 8 * 4 = 32 from rfl)]

private lemma hasOctadicWeights_u_four_and_eight :
    HasOctadicWeights weightUFour
        (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 4) ∧
      HasOctadicWeights weightUEight
        (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 8) := by
  set p16g := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ)
  set s32g := PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ)
  have hu2 : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 2 =
      PowerSeries.expand 8 (NeZero.ne 8) (p16g ^ 2 + 4 * PowerSeries.X * s32g ^ 2) +
        ((4 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
          PowerSeries.expand 8 (NeZero.ne 8) (p16g * s32g) := by
    rw [expand_four_ramanujanPhi_eq, expand_sixteen_eq_expand_eight,
      expand_thirty_two_eq_expand_eight]
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
    ring
  set v0 := p16g ^ 2 + 4 * PowerSeries.X * s32g ^ 2
  set v4 := p16g * s32g
  have hu4 : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 4 =
      PowerSeries.expand 8 (NeZero.ne 8) (v0 ^ 2 + 16 * PowerSeries.X * v4 ^ 2) +
        ((8 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
          PowerSeries.expand 8 (NeZero.ne 8) (v0 * v4) := by
    calc PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 4
        = (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 2) ^ 2 := by ring
      _ = _ := by
          rw [hu2]
          simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
          ring
  set w0 := v0 ^ 2 + 16 * PowerSeries.X * v4 ^ 2
  set w4 := v0 * v4
  have hu8 : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 8 =
      PowerSeries.expand 8 (NeZero.ne 8) (w0 ^ 2 + 64 * PowerSeries.X * w4 ^ 2) +
        ((16 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
          PowerSeries.expand 8 (NeZero.ne 8) (w0 * w4) := by
    calc PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 8
        = (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 4) ^ 2 := by ring
      _ = _ := by
          rw [hu4]
          simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
          ring
  constructor
  · rw [hu4]
    exact (hasOctadicWeights_expand_eight (by decide) _).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 8) (k := 4) (by decide) _)
  · rw [hu8]
    exact (hasOctadicWeights_expand_eight (by decide) _).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 16) (k := 4) (by decide) _)

/-- Basis case ($t = 1$): the octadic theta prefix `thetaOctadicPrefix ℤ` satisfies
`HasOctadicWeights octadicModulus`. -/
theorem hasOctadicWeights_thetaOctadicPrefix :
    HasOctadicWeights octadicModulus (thetaOctadicPrefix ℤ) := by
  have hphi1 : HasOctadicWeights weightPhiOne (PowerSeries.ramanujanPhi ℤ) := by
    have heq : PowerSeries.ramanujanPhi ℤ =
        PowerSeries.expand 8 (NeZero.ne 8)
            (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ)) +
          ((2 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
            PowerSeries.expand 8 (NeZero.ne 8)
              (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ)) +
          ((2 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 1 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) := by
      conv_lhs => rw [ramanujanPhi_eq_expand_sixteen_add]
      rw [expand_sixteen_eq_expand_eight, expand_thirty_two_eq_expand_eight]
      ring
    rw [heq]
    exact ((hasOctadicWeights_expand_eight (by decide) _).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 2) (k := 4) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 2) (k := 1) (by decide) _)
  have hphi2sq : HasOctadicWeights weightPhiTwoSq
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 2) := by
    set p8 := PowerSeries.ramanujanPhi ℤ
    set s16g := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ)
    have heq : PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 2 =
        PowerSeries.expand 8 (NeZero.ne 8) (p8 ^ 2) +
          ((4 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (p8 * s16g) +
          ((4 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
            PowerSeries.expand 8 (NeZero.ne 8) (s16g ^ 2) := by
      rw [expand_two_ramanujanPhi_eq, expand_sixteen_eq_expand_eight, map_pow, map_mul, map_pow]
      ring
    rw [heq]
    exact ((hasOctadicWeights_expand_eight (by decide) _).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 4) (k := 2) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 4) (k := 4) (by decide) _)
  have hoddA : HasOctadicWeights weightOddA
      (PowerSeries.ramanujanPhi ℤ *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 4) :=
    hasOctadicWeights_mul (by decide) hphi1 hasOctadicWeights_u_four_and_eight.1
  have hrew : thetaOctadicPrefix ℤ =
      (PowerSeries.ramanujanPhi ℤ *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 4) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 2 := by
    rw [thetaOctadicPrefix_def]; ring
  rw [hrew]
  exact hasOctadicWeights_mul (by decide) hoddA hphi2sq

/-- Quadratic step factor ($t = 2$): `thetaOctadicPrefix ℤ ^ 2` satisfies the strengthened weight
profile `HasOctadicWeights octadicSqModulus`. -/
theorem hasOctadicWeights_thetaOctadicPrefix_sq :
    HasOctadicWeights octadicSqModulus (thetaOctadicPrefix ℤ ^ 2) := by
  have hphi1sq : HasOctadicWeights octadicSqModulus (PowerSeries.ramanujanPhi ℤ ^ 2) := by
    set p16g := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ)
    set s8 := PowerSeries.ramanujanPsi ℤ
    set s32g := PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ)
    have heq : PowerSeries.ramanujanPhi ℤ ^ 2 =
        PowerSeries.expand 8 (NeZero.ne 8) (p16g ^ 2 + 4 * PowerSeries.X * s32g ^ 2) +
          ((4 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 1 *
            PowerSeries.expand 8 (NeZero.ne 8) (p16g * s8) +
          ((4 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (s8 ^ 2) +
          ((4 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
            PowerSeries.expand 8 (NeZero.ne 8) (p16g * s32g) +
          ((8 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 5 *
            PowerSeries.expand 8 (NeZero.ne 8) (s8 * s32g) := by
      rw [ramanujanPhi_eq_expand_sixteen_add, expand_sixteen_eq_expand_eight,
        expand_thirty_two_eq_expand_eight, map_add, map_pow, map_mul, map_mul, map_ofNat,
        PowerSeries.expand_X, map_pow, map_mul, map_pow, map_mul, map_mul]
      ring
    rw [heq]
    exact ((((hasOctadicWeights_expand_eight (by decide) _).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 4) (k := 1) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 4) (k := 2) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 4) (k := 4) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 8) (k := 5) (by decide) _)
  have hphi2fourth : HasOctadicWeights weightPhiTwoFourth
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 4) := by
    set p8 := PowerSeries.ramanujanPhi ℤ
    set s16g := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPsi ℤ)
    have heq : PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 4 =
        PowerSeries.expand 8 (NeZero.ne 8) (p8 ^ 4 + 16 * PowerSeries.X * s16g ^ 4) +
          ((8 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (p8 ^ 3 * s16g) +
          ((24 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 4 *
            PowerSeries.expand 8 (NeZero.ne 8) (p8 ^ 2 * s16g ^ 2) +
          ((32 : ℕ) : ℤ⟦X⟧) * PowerSeries.X ^ 6 *
            PowerSeries.expand 8 (NeZero.ne 8) (p8 * s16g ^ 3) := by
      rw [expand_two_ramanujanPhi_eq, expand_sixteen_eq_expand_eight, map_add, map_pow, map_mul,
        map_mul, map_ofNat, PowerSeries.expand_X, map_pow, map_mul, map_pow, map_mul, map_pow,
        map_pow, map_mul, map_pow]
      ring
    rw [heq]
    exact (((hasOctadicWeights_expand_eight (by decide) _).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 8) (k := 2) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 24) (k := 4) (by decide) _)).add
      (hasOctadicWeights_intCast_mul_X_pow_mul_expand_eight (m := 32) (k := 6) (by decide) _)
  have hpartA : HasOctadicWeights octadicSqModulus
      (PowerSeries.ramanujanPhi ℤ ^ 2 *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 8) :=
    hasOctadicWeights_mul (by decide) hphi1sq hasOctadicWeights_u_four_and_eight.2
  have hrew : thetaOctadicPrefix ℤ ^ 2 =
      (PowerSeries.ramanujanPhi ℤ ^ 2 *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 8) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 4 := by
    rw [thetaOctadicPrefix_def]; ring
  rw [hrew]
  exact hasOctadicWeights_mul (by decide) hpartA hphi2fourth

/-- Inductive step: multiplying any series satisfying `HasOctadicWeights octadicModulus` by
`thetaOctadicPrefix ℤ ^ 2` preserves `HasOctadicWeights octadicModulus`. -/
theorem HasOctadicWeights.mul_thetaOctadicPrefix_sq {f : ℤ⟦X⟧}
    (hf : HasOctadicWeights octadicModulus f) :
    HasOctadicWeights octadicModulus (f * thetaOctadicPrefix ℤ ^ 2) :=
  hasOctadicWeights_mul (by decide) hf hasOctadicWeights_thetaOctadicPrefix_sq

/-- For every odd natural number $t$, `thetaOctadicPrefix ℤ ^ t` satisfies
`HasOctadicWeights octadicModulus`. -/
theorem hasOctadicWeights_thetaOctadicPrefix_pow_of_odd {t : ℕ} (ht : Odd t) :
    HasOctadicWeights octadicModulus (thetaOctadicPrefix ℤ ^ t) := by
  obtain ⟨k, rfl⟩ := ht
  induction k with
  | zero => simpa using hasOctadicWeights_thetaOctadicPrefix
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    exact ih.mul_thetaOctadicPrefix_sq

/-- For every integer $t \ge 1$, `thetaOctadicPrefix ℤ ^ t` satisfies
`HasOctadicWeights octadicModulus`. -/
theorem hasOctadicWeights_thetaOctadicPrefix_pow_of_pos {t : ℕ} (ht : 1 ≤ t) :
    HasOctadicWeights octadicModulus (thetaOctadicPrefix ℤ ^ t) := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | hodd
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero =>
      simpa using hasOctadicWeights_thetaOctadicPrefix_sq.mono octadicModulus_dvd_octadicSqModulus
    | succ m ih =>
      rw [show m + 1 + 1 + (m + 1 + 1) = (m + 1 + (m + 1)) + 2 by omega, pow_add]
      exact (ih (by omega)).mul_thetaOctadicPrefix_sq
  · exact hasOctadicWeights_thetaOctadicPrefix_pow_of_odd hodd

/-- For every $t \ge 1$, $j \in \{0, \dots, 7\}$, and $n \in \mathbb{N}$, `octadicModulus j`
divides the $X^n$-coefficient of the $j$-th $8$-dissection component of
`thetaOctadicPrefix ℤ ^ t`. -/
theorem dvd_coeff_dissect_eight_thetaOctadicPrefix_pow_of_pos {t : ℕ} (ht : 1 ≤ t) (j : Fin 8)
    (n : ℕ) :
    (octadicModulus j : ℤ) ∣
      PowerSeries.coeff n (PowerSeries.dissect 8 j.1 (thetaOctadicPrefix ℤ ^ t)) :=
  (hasOctadicWeights_iff_dvd_coeff_dissect_eight _ _).mp
    (hasOctadicWeights_thetaOctadicPrefix_pow_of_pos ht) j n

/-- For every odd natural number $t$, $j \in \{0, \dots, 7\}$, and $n \in \mathbb{N}$,
`octadicModulus j` divides the $X^n$-coefficient of the $j$-th $8$-dissection component of
`thetaOctadicPrefix ℤ ^ t`. -/
theorem dvd_coeff_dissect_eight_thetaOctadicPrefix_pow_of_odd {t : ℕ} (ht : Odd t) (j : Fin 8)
    (n : ℕ) :
    (octadicModulus j : ℤ) ∣
      PowerSeries.coeff n (PowerSeries.dissect 8 j.1 (thetaOctadicPrefix ℤ ^ t)) :=
  (hasOctadicWeights_iff_dvd_coeff_dissect_eight _ _).mp
    (hasOctadicWeights_thetaOctadicPrefix_pow_of_odd ht) j n

/-- Canonical quotient series $\sum_{n \ge 0} ([X^{8n + j}] f / m_j) X^n \in \mathbb{Z}[\![X]\!]$
associated to the $j$-th $8$-dissection component of $f$ divided by the strictly positive modulus
$m_j = \mathrm{octadicModulus}(j)$. -/
noncomputable def octadicNormalizedDissect (f : ℤ⟦X⟧) (j : Fin 8) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (8 * n + j.1) f / (octadicModulus j : ℤ)

lemma octadicNormalizedDissect_def (f : ℤ⟦X⟧) (j : Fin 8) :
    octadicNormalizedDissect f j =
      PowerSeries.mk fun n ↦ PowerSeries.coeff (8 * n + j.1) f / (octadicModulus j : ℤ) := rfl

@[simp, grind =] lemma coeff_octadicNormalizedDissect (f : ℤ⟦X⟧) (j : Fin 8) (n : ℕ) :
    PowerSeries.coeff n (octadicNormalizedDissect f j) =
      PowerSeries.coeff (8 * n + j.1) f / (octadicModulus j : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Exact reconstruction of the $j$-th $8$-dissection component from `octadicNormalizedDissect`
whenever `HasOctadicWeights octadicModulus f`. -/
theorem HasOctadicWeights.C_octadicModulus_mul_octadicNormalizedDissect {f : ℤ⟦X⟧}
    (hf : HasOctadicWeights octadicModulus f) (j : Fin 8) :
    PowerSeries.C (octadicModulus j : ℤ) * octadicNormalizedDissect f j =
      PowerSeries.dissect 8 j.1 f := by
  ext n
  rw [PowerSeries.coeff_C_mul, coeff_octadicNormalizedDissect, PowerSeries.coeff_dissect]
  have hdvd := hf (8 * n + j.1)
  rw [fin_ofNat_eight_mul_add j n] at hdvd
  exact Int.mul_ediv_cancel' hdvd

/-- Canonical $8$-dissection decomposition of any series `f : ℤ⟦X⟧` satisfying
`HasOctadicWeights octadicModulus f` into moduli `octadicModulus j` times `X ^ j * expand 8`. -/
theorem HasOctadicWeights.eq_sum_octadicModulus_mul_octadicNormalizedDissect {f : ℤ⟦X⟧}
    (hf : HasOctadicWeights octadicModulus f) :
    f =
      ∑ j : Fin 8,
        PowerSeries.C (octadicModulus j : ℤ) * PowerSeries.X ^ (j : ℕ) *
          PowerSeries.expand 8 (NeZero.ne 8) (octadicNormalizedDissect f j) := by
  conv_lhs => rw [PowerSeries.eq_sum_expand_dissect (NeZero.ne 8) f]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hf.C_octadicModulus_mul_octadicNormalizedDissect j, map_mul,
    PowerSeries.expand_C 8 (NeZero.ne 8)]
  ring

/-- For every integer $t \ge 1$, $\bigl(\varphi(X)\varphi(X^2)^2\varphi(X^4)^4\bigr)^t$ admits an
$8$-dissection $\sum_{j = 0}^{7} a_j X^j F_j(X^8)$ over $\mathbb{Z}[\![X]\!]$ whose scalar factors
$a_1, \dots, a_7$ are divisible by $2, 4, 8, 2, 8, 8, 32$, respectively. -/
theorem exists_octadic_decomposition_thetaOctadicPrefix_pow_of_pos {t : ℕ} (ht : 1 ≤ t) :
    ∃ (a : Fin 8 → ℤ) (F : Fin 8 → ℤ⟦X⟧),
      thetaOctadicPrefix ℤ ^ t =
        ∑ j : Fin 8,
          PowerSeries.C (a j) * PowerSeries.X ^ (j : ℕ) *
            PowerSeries.expand 8 (NeZero.ne 8) (F j) ∧
      a 1 ≡ 0 [ZMOD 2] ∧
      a 2 ≡ 0 [ZMOD 4] ∧
      a 3 ≡ 0 [ZMOD 8] ∧
      a 4 ≡ 0 [ZMOD 2] ∧
      a 5 ≡ 0 [ZMOD 8] ∧
      a 6 ≡ 0 [ZMOD 8] ∧
      a 7 ≡ 0 [ZMOD 32] :=
  ⟨fun j ↦ (octadicModulus j : ℤ), octadicNormalizedDissect (thetaOctadicPrefix ℤ ^ t),
    (hasOctadicWeights_thetaOctadicPrefix_pow_of_pos
      ht).eq_sum_octadicModulus_mul_octadicNormalizedDissect,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- For every odd natural number $t$, $\bigl(\varphi(X)\varphi(X^2)^2\varphi(X^4)^4\bigr)^t$ admits
an $8$-dissection $\sum_{j = 0}^{7} a_j X^j F_j(X^8)$ over $\mathbb{Z}[\![X]\!]$ whose scalar
factors $a_1, \dots, a_7$ are divisible by $2, 4, 8, 2, 8, 8, 32$, respectively. -/
theorem exists_octadic_decomposition_thetaOctadicPrefix_pow {t : ℕ} (ht : Odd t) :
    ∃ (a : Fin 8 → ℤ) (F : Fin 8 → ℤ⟦X⟧),
      thetaOctadicPrefix ℤ ^ t =
        ∑ j : Fin 8,
          PowerSeries.C (a j) * PowerSeries.X ^ (j : ℕ) *
            PowerSeries.expand 8 (NeZero.ne 8) (F j) ∧
      a 1 ≡ 0 [ZMOD 2] ∧
      a 2 ≡ 0 [ZMOD 4] ∧
      a 3 ≡ 0 [ZMOD 8] ∧
      a 4 ≡ 0 [ZMOD 2] ∧
      a 5 ≡ 0 [ZMOD 8] ∧
      a 6 ≡ 0 [ZMOD 8] ∧
      a 7 ≡ 0 [ZMOD 32] :=
  exists_octadic_decomposition_thetaOctadicPrefix_pow_of_pos ht.pos

end MainOctadicTheorem

end ColoredOverpartition

end Papers.arxiv_2307_01272
