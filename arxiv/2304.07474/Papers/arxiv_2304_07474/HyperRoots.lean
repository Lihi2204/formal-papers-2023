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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2304_07474.CurveTransformations
public import Papers.arxiv_2304_07474.HyperbolaGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Hyperbola X-Root and Y-Root Factorization Framework

This module formalizes the integer-factorization and hyperbola-root framework of Section 2
(`Hyperbo_approach.tex`, lines 224–474) of Gilda Rech Bansimba, Regis Freguin Babindamana, and
Basile Guy Richard Bossoto, *"A New Hyperbola based Approach to factoring Integers"*
(`arXiv:2304.07474v1`), in Lean under standard Lean axioms:

1. **Factoring $n = p q$ from non-trivial integral points on $\mathcal{B}_n(\mathbb{Z})$**:
   For distinct primes $p \neq q$, $\gcd(x_{P_2}, p q) = p$ and $\gcd(x_{P_3}, p q) = q$ (and
   likewise on their reflected abscissae $-x + 4 n$), while for distinct odd primes $q < p$, any
   integral point $P \in \mathcal{B}_{pq}(\mathbb{Z})$ outside the six-point trivial locus
   $\{(0, 0), (4n, 0), ((n + 1)^2, \pm(n^2 - 1)), (-(n - 1)^2, \pm(n^2 - 1))\}$ explicitly
   recovers $p$ and $q$ (`gcd_pointP2_x`, `gcd_pointP3_x`, `factor_of_hyperbolaPointZ_ne`,
   `factorFromHyperbolaPoint_eq`, `erratum_P4_conjugates_trivial_gcd`).
2. **Bilinear system $(X_1, X_2, Y_1, Y_2)$ and Erratum 2**:
   The coordinates $X_1 = x_{P_2} - 2N$, $X_2 = x_{P_3} - 2N$, $Y_1 = y_{P_2}$, $Y_2 = y_{P_3}$
   solve `BilinearFactorSystem N X₁ X₂ Y₁ Y₂` together with the hyperbola relation
   $X_1^2 - Y_1^2 = 4N^2$ (`pointP2_pointP3_bilinearFactorSystem`). Over $\mathbb{Z}_{>0}^4$,
   adjoining $X_1^2 - Y_1^2 = 4N^2$ characterizes $\{(P_2, P_3), (P_3, P_2)\}$ uniquely
   (`bilinearFactorSystem_repaired_iff`), whereas omitting the curve relation admits spurious
   positive solutions such as $(X_1, X_2, Y_1, Y_2) = (26, 150, 24, 120)$ at $N = 15$ that fail
   to lie on $\mathcal{B}_{15}$ and yield trivial gcds with $15$
   (`erratum_bilinear_system_spurious_solution`).
3. **Rational and polynomial link between $P_2$ and $P_3$**:
   Elimination in `BilinearFactorSystem` expresses $(X_1, Y_1)$ as rational functions of
   $(X_2, Y_2)$ whenever $X_2^2 - Y_2^2 \neq 0$ (`rational_link_P2_P3`), reducing to linear
   polynomials when $X_2^2 - Y_2^2 = 4N^2$ and $2N \neq 0$ (`poly_link_P2_P3`).
4. **Hyper-X and Hyper-Y roots and the quartic $R_n(X, Y) = 0$**:
   Defining `hyperX p q` $= x_{P_2} + x_{P_3}$ and `hyperY p q` $= x_{P_2} x_{P_3}$, we establish
   their $k = (p + 1)(q + 1)$ parameterization (`hyperX_eq_k_param`, `hyperY_eq_k_param`), the
   parabolic relation over $\mathbb{Q}$ (`hyperX_hyperY_parabolic`), and the vanishing of
   `quarticR (p * q) (hyperX p q) (hyperY p q)` over every commutative ring
   (`hyperX_hyperY_satisfy_quarticR`, `hyperX_hyperY_satisfy_quarticR_rat`).
5. **The $\varepsilon$-parameterization and eight parameter identities**:
   For distinct odd primes $q < p$, $\varepsilon = (pq - (p + q) - 1)/2 > 0$
   (`epsOfSemiprime_pos`, `two_mul_epsOfSemiprime`), yielding $k = 2(n - \varepsilon)$
   (`k_eq_two_mul_sub_eps`) and all eight algebraic, totient, and radical parameter identities
   (`eps_param_1_sum` through `eps_param_8_hyperX_ab`).
6. **Unconditional proof of the $\Gamma(n) = \{\varepsilon_1, \varepsilon_2, n\}$ conjecture and
   symmetric relations**:
   Factoring $f_2(n, \varepsilon) = (n - 1)^2 f_1(n, \varepsilon)$ (`conjecturePolyF2_eq`), we
   prove unconditionally for every odd semiprime $n = p q$ ($q < p$) that
   `gammaSet n = {ε₁, ε₂, n}` with $0 < \varepsilon_1 < \varepsilon_2 < n$,
   $\varepsilon_1 + \varepsilon_2 = n - 1$,
   $f_2(n, \varepsilon_1) = f_1(n, n) f_1(n, \varepsilon_1)$, $|\Gamma(n)| = 3$,
   $\min \Gamma(n) = \varepsilon_1$, and $\max \Gamma(n) = n$ (`conjecture_gammaSet_eq`),
   together with the symmetric sum/product/difference identities for $\varphi_{\varepsilon_i}$ and
   $X_{\varepsilon_i}$ (`lemma_phiEps_add_mul`, `lemma_hyperXEps_add_sub`).
7. **Fiber and quartic decomposition remarks**:
   Characterization of the fiber of $(P, Q) \mapsto (x_P + x_Q, x_P x_Q)$ on
   $\mathcal{B}_{pq}^+(\mathbb{Z})$ (`remark_fiber_hyperMap`) and the additive decomposition and
   boundary vanishing of $R_n(X, Y)$ (`remark_quarticR_decomp_vanishing`).

## Main declarations

- `gcd_pointP2_x`, `gcd_pointP2_symm_x`, `gcd_pointP3_x`, `gcd_pointP3_symm_x`,
  `factorFromHyperbolaPoint`, `factor_of_hyperbolaPointZ_ne`, `factorFromHyperbolaPoint_eq`,
  `erratum_P4_conjugates_trivial_gcd`:
  factoring $n = p q$ via integral points outside the trivial locus and $P_4$-conjugate note.
- `BilinearFactorSystem`, `pointP2_pointP3_bilinearFactorSystem`,
  `bilinearFactorSystem_repaired_iff`, `erratum_bilinear_system_spurious_solution`:
  bilinear factorization system, curve-condition repair, and spurious-solution counterexample.
- `rational_link_P2_P3`, `poly_link_P2_P3`: rational and linear links between $P_2$ and $P_3$.
- `hyperX`, `hyperY`, `hyperX_eq_add_x`, `hyperY_eq_mul_x`, `hyperX_eq_k_param`,
  `hyperY_eq_k_param`, `hyperX_hyperY_parabolic`, `hyperX_hyperY_satisfy_quarticR`,
  `hyperX_hyperY_satisfy_quarticR_rat`: Hyper-X/Hyper-Y roots and quartic vanishing.
- `epsOfSemiprime`, `epsOfSemiprime_pos`, `two_mul_epsOfSemiprime`, `k_eq_two_mul_sub_eps`,
  `hyperY_eq_eps`, `eps_param_1_sum`–`eps_param_8_hyperX_ab`: $\varepsilon$-parameterization.
- `conjecturePolyF1`, `conjecturePolyF2`, `conjecturePolyF2_eq`, `gammaSet`,
  `conjecture_gammaSet_eq`, `phiEps`, `hyperXEps`, `lemma_phiEps_add_mul`,
  `lemma_hyperXEps_add_sub`: unconditional proof of the $\Gamma(n)$ characterization and
  symmetric parameter identities.
- `remark_fiber_hyperMap`, `remark_quarticR_decomp_vanishing`: fiber and quartic decomposition
  remarks.

## Source correspondence

- **Section 2, factoring via $\mathcal{B}_n(\mathbb{Z}) \setminus \{O, P_0, P_4\}$
  (`Hyperbo_approach.tex`, lines 227 & 263)**: `gcd_pointP2_x`, `gcd_pointP2_symm_x`,
  `gcd_pointP3_x`, `gcd_pointP3_symm_x`, `factorFromHyperbolaPoint`,
  `factor_of_hyperbolaPointZ_ne`, `factorFromHyperbolaPoint_eq`,
  `erratum_P4_conjugates_trivial_gcd`.
- **Section 2, Proposition on bilinear system (`Hyperbo_approach.tex`, lines 229–265)**:
  `BilinearFactorSystem`, `pointP2_pointP3_bilinearFactorSystem`,
  `bilinearFactorSystem_repaired_iff`, `erratum_bilinear_system_spurious_solution`.
- **Section 2, Corollary on rational link (`Hyperbo_approach.tex`, lines 267–297)**:
  `rational_link_P2_P3`, `poly_link_P2_P3`.
- **Section 2, Definition and Lemma `lem` on Hyper-X/Hyper-Y and $R_n(X, Y)$
  (`Hyperbo_approach.tex`, lines 298–389)**: `hyperX`, `hyperY`, `hyperX_eq_add_x`,
  `hyperY_eq_mul_x`, `hyperX_eq_k_param`, `hyperY_eq_k_param`, `hyperX_hyperY_parabolic`,
  `hyperX_hyperY_satisfy_quarticR`, `hyperX_hyperY_satisfy_quarticR_rat`.
- **Section 2, Proposition `prr` and Proposition on $\varepsilon$-identities
  (`Hyperbo_approach.tex`, lines 390–434)**: `epsOfSemiprime`, `epsOfSemiprime_pos`,
  `two_mul_epsOfSemiprime`, `k_eq_two_mul_sub_eps`, `hyperY_eq_eps`,
  `eps_param_1_sum`–`eps_param_8_hyperX_ab`.
- **Section 2, Conjecture and Lemma on $\Gamma(n)$ (`Hyperbo_approach.tex`, lines 436–461)**:
  `conjecturePolyF1`, `conjecturePolyF2`, `conjecturePolyF2_eq`, `gammaSet`,
  `conjecture_gammaSet_eq`, `phiEps`, `hyperXEps`, `lemma_phiEps_add_mul`,
  `lemma_hyperXEps_add_sub`.
- **Section 2, Remark `remark` (`Hyperbo_approach.tex`, lines 463–473)**:
  `remark_fiber_hyperMap`, `remark_quarticR_decomp_vanishing`.
-/

public section

namespace Papers.arxiv_2304_07474

/-! ### Private Coordinate Accessors and Arithmetic Helpers -/

private lemma pointP0_x_eq (N : ℕ) : (pointP0 N).x = 4 * (N : ℤ) := rfl

private lemma pointP0_y_eq (N : ℕ) : (pointP0 N).y = 0 := rfl

private lemma pointP1_x_eq (p q : ℕ) (hqp : q ≤ p) :
    (pointP1 p q hqp).x = ((p : ℤ) + (q : ℤ)) ^ 2 := rfl

private lemma pointP1_y_eq (p q : ℕ) (hqp : q ≤ p) :
    (pointP1 p q hqp).y = (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := rfl

private lemma pointP2_x_eq (p q : ℕ) [NeZero q] :
    (pointP2 p q).x = (p : ℤ) * ((q : ℤ) + 1) ^ 2 := rfl

private lemma pointP2_y_eq (p q : ℕ) [NeZero q] :
    (pointP2 p q).y = (p : ℤ) * ((q : ℤ) ^ 2 - 1) := rfl

private lemma pointP3_x_eq (p q : ℕ) [NeZero p] :
    (pointP3 p q).x = (q : ℤ) * ((p : ℤ) + 1) ^ 2 := rfl

private lemma pointP3_y_eq (p q : ℕ) [NeZero p] :
    (pointP3 p q).y = (q : ℤ) * ((p : ℤ) ^ 2 - 1) := rfl

private lemma pointP4_x_eq (N : ℕ) [NeZero N] : (pointP4 N).x = ((N : ℤ) + 1) ^ 2 := rfl

private lemma pointP4_y_eq (N : ℕ) [NeZero N] : (pointP4 N).y = (N : ℤ) ^ 2 - 1 := rfl

private lemma odd_prime_ge_three {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) : 3 ≤ q := by
  have h2 := hq.two_le
  obtain ⟨k, rfl⟩ := hq_odd
  omega

private lemma gt_odd_prime_ge_five {p q : ℕ} (hp : p.Prime) (hq3 : 3 ≤ q) (hqp : q < p) :
    5 ≤ p := by
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  omega

/-! ### 1. Factoring $n = p q$ via $\mathcal{B}_n(\mathbb{Z}) \setminus \{O, P_0, P_4\}$ -/

section FactoringFromPoints

private lemma nat_gcd_mul_sq_add_one (p q : ℕ) : Nat.gcd (p * (q + 1) ^ 2) (p * q) = p := by
  have hcop : Nat.Coprime (q + 1) q := by
    rw [add_comm q 1]
    exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left q)
  rw [Nat.gcd_mul_left, (hcop.pow_left 2).gcd_eq_one, mul_one]

private lemma nat_gcd_mul_sq_sub_one (p q : ℕ) (hq : 1 ≤ q) :
    Nat.gcd (p * (q - 1) ^ 2) (p * q) = p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hcop : Nat.Coprime (k + 1 - 1) (k + 1) := by simp
  rw [Nat.gcd_mul_left, (hcop.pow_left 2).gcd_eq_one, mul_one]

/-- For any natural numbers `p, q`, the greatest common divisor of `(pointP2 p q).x` and `p * q`
equals `p`. -/
theorem gcd_pointP2_x (p q : ℕ) [NeZero q] :
    Int.gcd (pointP2 p q).x (p * q) = p := by
  rw [pointP2_x_eq]
  have hcast : ((p : ℤ) * ((q : ℤ) + 1) ^ 2) = ((p * (q + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((p * q : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, hcastN, Int.gcd_natCast_natCast, nat_gcd_mul_sq_add_one]

/-- For any natural numbers `p, q` with `q ≠ 0`, the greatest common divisor of the reflected
abscissa `-(pointP2 p q).x + 4 * (p * q)` and `p * q` equals `p`. -/
theorem gcd_pointP2_symm_x (p q : ℕ) [NeZero q] :
    Int.gcd (-(pointP2 p q).x + 4 * (p * q)) (p * q) = p := by
  rw [pointP2_x_eq]
  have hq1 : 1 ≤ q := NeZero.pos q
  have hsub : (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) := (Int.ofNat_sub hq1).symm
  have hid : -((p : ℤ) * ((q : ℤ) + 1) ^ 2) + 4 * ((p : ℤ) * (q : ℤ)) =
      -((p * (q - 1) ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [← hsub]
    ring
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((p * q : ℕ) : ℤ) := by push_cast; ring
  rw [hid, hcastN, Int.neg_gcd, Int.gcd_natCast_natCast]
  exact nat_gcd_mul_sq_sub_one p q hq1

/-- For any natural numbers `p, q`, the greatest common divisor of `(pointP3 p q).x` and `p * q`
equals `q`. -/
theorem gcd_pointP3_x (p q : ℕ) [NeZero p] :
    Int.gcd (pointP3 p q).x (p * q) = q := by
  rw [pointP3_x_eq]
  have hcast : ((q : ℤ) * ((p : ℤ) + 1) ^ 2) = ((q * (p + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((q * p : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, hcastN, Int.gcd_natCast_natCast, nat_gcd_mul_sq_add_one]

/-- For any natural numbers `p, q` with `p ≠ 0`, the greatest common divisor of the reflected
abscissa `-(pointP3 p q).x + 4 * (p * q)` and `p * q` equals `q`. -/
theorem gcd_pointP3_symm_x (p q : ℕ) [NeZero p] :
    Int.gcd (-(pointP3 p q).x + 4 * (p * q)) (p * q) = q := by
  rw [pointP3_x_eq]
  have hp1 : 1 ≤ p := NeZero.pos p
  have hsub : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := (Int.ofNat_sub hp1).symm
  have hid : -((q : ℤ) * ((p : ℤ) + 1) ^ 2) + 4 * ((p : ℤ) * (q : ℤ)) =
      -((q * (p - 1) ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [← hsub]
    ring
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((q * p : ℕ) : ℤ) := by push_cast; ring
  rw [hid, hcastN, Int.neg_gcd, Int.gcd_natCast_natCast]
  exact nat_gcd_mul_sq_sub_one q p hp1

private lemma gcd_pointP1_abs_add (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q < p) :
    Int.gcd (|((p : ℤ) + (q : ℤ)) ^ 2| + |(p : ℤ) ^ 2 - (q : ℤ) ^ 2|) (p * q) = p := by
  have hx_nonneg : 0 ≤ ((p : ℤ) + (q : ℤ)) ^ 2 := sq_nonneg _
  have hy_nonneg : 0 ≤ (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
    have hqpZ : (q : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr hqp.le
    nlinarith
  rw [abs_of_nonneg hx_nonneg, abs_of_nonneg hy_nonneg]
  have hid : ((p : ℤ) + (q : ℤ)) ^ 2 + ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) =
      ((p * (2 * (p + q)) : ℕ) : ℤ) := by push_cast; ring
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((p * q : ℕ) : ℤ) := by push_cast; ring
  rw [hid, hcastN, Int.gcd_natCast_natCast, Nat.gcd_mul_left]
  have hcop2 : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr hq_odd.not_two_dvd_nat
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have hcop_add : Nat.Coprime (p + q) q := Nat.coprime_add_self_left.mpr hcop_pq
  rw [(hcop2.mul_left hcop_add).gcd_eq_one, mul_one]

private lemma gcd_pointP1_symm_abs_add (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q < p) :
    Int.gcd (|-(((p : ℤ) + (q : ℤ)) ^ 2) + 4 * ((p : ℤ) * (q : ℤ))| +
      |(p : ℤ) ^ 2 - (q : ℤ) ^ 2|) (p * q) = p := by
  have hid_x : -(((p : ℤ) + (q : ℤ)) ^ 2) + 4 * ((p : ℤ) * (q : ℤ)) =
      -((p : ℤ) - (q : ℤ)) ^ 2 := by ring
  have hy_nonneg : 0 ≤ (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
    have hqpZ : (q : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr hqp.le
    nlinarith
  rw [hid_x, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hy_nonneg]
  have hsub : (p : ℤ) - (q : ℤ) = ((p - q : ℕ) : ℤ) := (Int.ofNat_sub hqp.le).symm
  have hid : ((p : ℤ) - (q : ℤ)) ^ 2 + ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) =
      ((p * (2 * (p - q)) : ℕ) : ℤ) := by
    push_cast
    rw [← hsub]
    ring
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((p * q : ℕ) : ℤ) := by push_cast; ring
  rw [hid, hcastN, Int.gcd_natCast_natCast, Nat.gcd_mul_left]
  have hcop2 : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr hq_odd.not_two_dvd_nat
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have hcop_sub : Nat.Coprime (p - q) q := by
    have h1 : p - q + q = p := Nat.sub_add_cancel hqp.le
    rw [← Nat.coprime_add_self_left, h1]
    exact hcop_pq
  rw [(hcop2.mul_left hcop_sub).gcd_eq_one, mul_one]

/-- Explicit factorization map recovering `(g, n / g)` from an integral point `P` on
`y ^ 2 = x ^ 2 - 4 * n * x`, using `Int.gcd P.x n` when nontrivial and `Int.gcd (|P.x| + |P.y|) n`
otherwise. -/
@[expose]
def factorFromHyperbolaPoint (n : ℕ) (P : HyperbolaPointZ n) : ℕ × ℕ :=
  let g := if 1 < Int.gcd P.x n then Int.gcd P.x n else Int.gcd (|P.x| + |P.y|) n
  (g, n / g)

/-- Definitional unfolding of `factorFromHyperbolaPoint`. -/
theorem factorFromHyperbolaPoint_def (n : ℕ) (P : HyperbolaPointZ n) :
    factorFromHyperbolaPoint n P =
      let g := if 1 < Int.gcd P.x n then Int.gcd P.x n else Int.gcd (|P.x| + |P.y|) n
      (g, n / g) := rfl

private lemma pointP1_symm_recovery (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q < p) (P : HyperbolaPointZ (p * q))
    (hsym : (P.x = (pointP1 p q hqp.le).x ∧ P.y = (pointP1 p q hqp.le).y) ∨
      (P.x = (pointP1 p q hqp.le).x ∧ P.y = -(pointP1 p q hqp.le).y) ∨
      (P.x = -(pointP1 p q hqp.le).x + 4 * ((p * q : ℕ) : ℤ) ∧
        P.y = (pointP1 p q hqp.le).y) ∨
      (P.x = -(pointP1 p q hqp.le).x + 4 * ((p * q : ℕ) : ℤ) ∧
        P.y = -(pointP1 p q hqp.le).y)) :
    Int.gcd (|P.x| + |P.y|) (p * q) = p ∧
      (p * q) / Int.gcd (|P.x| + |P.y|) (p * q) = q ∧
      ((0 < P.x ∧ Int.sqrt P.x = p + q) ∨ (P.x < 0 ∧ Int.sqrt (-P.x) = p - q)) := by
  have hdiv : (p * q) / p = q := Nat.mul_div_cancel_left q hp.pos
  have hpos_x : 0 < ((p : ℤ) + (q : ℤ)) ^ 2 :=
    sq_pos_of_pos (add_pos (Int.natCast_pos.mpr hp.pos) (Int.natCast_pos.mpr hq.pos))
  have hsqrt_add : Int.sqrt (((p : ℤ) + (q : ℤ)) ^ 2) = (p : ℤ) + (q : ℤ) := by
    rw [sq, Int.sqrt_eq, Int.natAbs_of_nonneg (by positivity)]
  have hsqrt_sub : Int.sqrt (((p : ℤ) - (q : ℤ)) ^ 2) = (p : ℤ) - (q : ℤ) := by
    have hnn : 0 ≤ (p : ℤ) - (q : ℤ) := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hqp.le)
    rw [sq, Int.sqrt_eq, Int.natAbs_of_nonneg hnn]
  rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [hx, hy, pointP1_x_eq, pointP1_y_eq]
  · refine ⟨gcd_pointP1_abs_add p q hp hq hq_odd hqp,
      by rw [gcd_pointP1_abs_add p q hp hq hq_odd hqp, hdiv], Or.inl ⟨hpos_x, hsqrt_add⟩⟩
  · rw [abs_neg]
    refine ⟨gcd_pointP1_abs_add p q hp hq hq_odd hqp,
      by rw [gcd_pointP1_abs_add p q hp hq hq_odd hqp, hdiv], Or.inl ⟨hpos_x, hsqrt_add⟩⟩
  · push_cast
    refine ⟨gcd_pointP1_symm_abs_add p q hp hq hq_odd hqp,
      by rw [gcd_pointP1_symm_abs_add p q hp hq hq_odd hqp, hdiv], Or.inr ⟨?_, ?_⟩⟩
    · have hqpZ : (q : ℤ) < p := Int.ofNat_lt.mpr hqp; nlinarith
    · rw [show -(-(((p : ℤ) + q) ^ 2) + 4 * ((p : ℤ) * q)) = ((p : ℤ) - q) ^ 2 by ring,
        hsqrt_sub]
  · rw [abs_neg]; push_cast
    refine ⟨gcd_pointP1_symm_abs_add p q hp hq hq_odd hqp,
      by rw [gcd_pointP1_symm_abs_add p q hp hq hq_odd hqp, hdiv], Or.inr ⟨?_, ?_⟩⟩
    · have hqpZ : (q : ℤ) < p := Int.ofNat_lt.mpr hqp; nlinarith
    · rw [show -(-(((p : ℤ) + q) ^ 2) + 4 * ((p : ℤ) * q)) = ((p : ℤ) - q) ^ 2 by ring,
        hsqrt_sub]

private lemma not_symmetry_pointP0 {p q : ℕ} {P : HyperbolaPointZ (p * q)}
    (h0 : (P.x, P.y) ≠ (0, 0)) (hP0 : (P.x, P.y) ≠ (4 * ((p : ℤ) * (q : ℤ)), 0))
    (hsym : (P.x = (pointP0 (p * q)).x ∧ P.y = (pointP0 (p * q)).y) ∨
      (P.x = (pointP0 (p * q)).x ∧ P.y = -(pointP0 (p * q)).y) ∨
      (P.x = -(pointP0 (p * q)).x + 4 * ((p * q : ℕ) : ℤ) ∧ P.y = (pointP0 (p * q)).y) ∨
      (P.x = -(pointP0 (p * q)).x + 4 * ((p * q : ℕ) : ℤ) ∧
        P.y = -(pointP0 (p * q)).y)) : False := by
  rw [pointP0_x_eq, pointP0_y_eq] at hsym
  push_cast at hsym
  rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hP0 (Prod.ext hx hy)
  · exact hP0 (Prod.ext hx (by simpa using hy))
  · exact h0 (Prod.ext (by linarith) hy)
  · exact h0 (Prod.ext (by linarith) (by simpa using hy))

private lemma not_symmetry_pointP4 {p q : ℕ} [NeZero p] [NeZero q]
    {P : HyperbolaPointZ (p * q)}
    (hP4a : (P.x, P.y) ≠ (((p : ℤ) * (q : ℤ) + 1) ^ 2, ((p : ℤ) * (q : ℤ)) ^ 2 - 1))
    (hP4b : (P.x, P.y) ≠ (((p : ℤ) * (q : ℤ) + 1) ^ 2, -(((p : ℤ) * (q : ℤ)) ^ 2 - 1)))
    (hP4c : (P.x, P.y) ≠ (-(((p : ℤ) * (q : ℤ) - 1) ^ 2), ((p : ℤ) * (q : ℤ)) ^ 2 - 1))
    (hP4d : (P.x, P.y) ≠ (-(((p : ℤ) * (q : ℤ) - 1) ^ 2), -(((p : ℤ) * (q : ℤ)) ^ 2 - 1)))
    (hsym : (P.x = (pointP4 (p * q)).x ∧ P.y = (pointP4 (p * q)).y) ∨
      (P.x = (pointP4 (p * q)).x ∧ P.y = -(pointP4 (p * q)).y) ∨
      (P.x = -(pointP4 (p * q)).x + 4 * ((p * q : ℕ) : ℤ) ∧ P.y = (pointP4 (p * q)).y) ∨
      (P.x = -(pointP4 (p * q)).x + 4 * ((p * q : ℕ) : ℤ) ∧
        P.y = -(pointP4 (p * q)).y)) : False := by
  rw [pointP4_x_eq, pointP4_y_eq] at hsym
  push_cast at hsym
  rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hP4a (Prod.ext hx hy)
  · exact hP4b (Prod.ext hx hy)
  · exact hP4c (Prod.ext (by linear_combination hx) hy)
  · exact hP4d (Prod.ext (by linear_combination hx) hy)

private lemma pointP2_symm_gcd (p q : ℕ) [NeZero q] {P : HyperbolaPointZ (p * q)}
    (hsym : (P.x = (pointP2 p q).x ∧ P.y = (pointP2 p q).y) ∨
      (P.x = (pointP2 p q).x ∧ P.y = -(pointP2 p q).y) ∨
      (P.x = -(pointP2 p q).x + 4 * ((p * q : ℕ) : ℤ) ∧ P.y = (pointP2 p q).y) ∨
      (P.x = -(pointP2 p q).x + 4 * ((p * q : ℕ) : ℤ) ∧ P.y = -(pointP2 p q).y)) :
    Int.gcd P.x (p * q) = p := by
  rcases hsym with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    [rw [hx]; rw [hx]; (rw [hx]; push_cast); (rw [hx]; push_cast)] <;>
    first | exact gcd_pointP2_x p q | exact gcd_pointP2_symm_x p q

private lemma pointP3_symm_gcd (p q : ℕ) [NeZero p] {P : HyperbolaPointZ (p * q)}
    (hsym : (P.x = (pointP3 p q).x ∧ P.y = (pointP3 p q).y) ∨
      (P.x = (pointP3 p q).x ∧ P.y = -(pointP3 p q).y) ∨
      (P.x = -(pointP3 p q).x + 4 * ((p * q : ℕ) : ℤ) ∧ P.y = (pointP3 p q).y) ∨
      (P.x = -(pointP3 p q).x + 4 * ((p * q : ℕ) : ℤ) ∧ P.y = -(pointP3 p q).y)) :
    Int.gcd P.x (p * q) = q := by
  rcases hsym with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    [rw [hx]; rw [hx]; (rw [hx]; push_cast); (rw [hx]; push_cast)] <;>
    first | exact gcd_pointP3_x p q | exact gcd_pointP3_symm_x p q

private lemma pointP1_symm_gcd_x_eq_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    {P : HyperbolaPointZ (p * q)}
    (hsym : (P.x = (pointP1 p q hqp.le).x ∧ P.y = (pointP1 p q hqp.le).y) ∨
      (P.x = (pointP1 p q hqp.le).x ∧ P.y = -(pointP1 p q hqp.le).y) ∨
      (P.x = -(pointP1 p q hqp.le).x + 4 * ((p * q : ℕ) : ℤ) ∧
        P.y = (pointP1 p q hqp.le).y) ∨
      (P.x = -(pointP1 p q hqp.le).x + 4 * ((p * q : ℕ) : ℤ) ∧
        P.y = -(pointP1 p q hqp.le).y)) :
    Int.gcd P.x (p * q) = 1 := by
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have hcop_add_p : Nat.Coprime (p + q) p := by
    rw [add_comm p q]; exact Nat.coprime_add_self_left.mpr hcop_pq.symm
  have hcop_add : Nat.Coprime ((p + q) ^ 2) (p * q) :=
    (hcop_add_p.mul_right (Nat.coprime_add_self_left.mpr hcop_pq)).pow_left 2
  have hsub_q : Nat.Coprime (p - q) q := by
    have h1 : p - q + q = p := Nat.sub_add_cancel hqp.le
    exact Nat.coprime_add_self_left.mp (by rw [h1]; exact hcop_pq)
  have hsub_p : Nat.Coprime (p - q) p := by
    have h1 : (p - q) + q = p := Nat.sub_add_cancel hqp.le
    conv_rhs => rw [← h1]
    exact Nat.coprime_self_add_right.mpr hsub_q
  have hcop_sub : Nat.Coprime ((p - q) ^ 2) (p * q) := (hsub_p.mul_right hsub_q).pow_left 2
  rw [pointP1_x_eq] at hsym
  have hcastN : ((p : ℤ) * (q : ℤ)) = ((p * q : ℕ) : ℤ) := by push_cast; ring
  have hsubZ : (p : ℤ) - (q : ℤ) = ((p - q : ℕ) : ℤ) := (Int.ofNat_sub hqp.le).symm
  rcases hsym with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx]
  · rw [show ((p : ℤ) + q) ^ 2 = (((p + q) ^ 2 : ℕ) : ℤ) by push_cast; ring, hcastN,
      Int.gcd_natCast_natCast, hcop_add.gcd_eq_one]
  · rw [show ((p : ℤ) + q) ^ 2 = (((p + q) ^ 2 : ℕ) : ℤ) by push_cast; ring, hcastN,
      Int.gcd_natCast_natCast, hcop_add.gcd_eq_one]
  · push_cast; rw [show -(((p : ℤ) + q) ^ 2) + 4 * ((p : ℤ) * q) =
      -(((p - q) ^ 2 : ℕ) : ℤ) by push_cast; rw [← hsubZ]; ring,
      hcastN, Int.neg_gcd, Int.gcd_natCast_natCast, hcop_sub.gcd_eq_one]
  · push_cast; rw [show -(((p : ℤ) + q) ^ 2) + 4 * ((p : ℤ) * q) =
      -(((p - q) ^ 2 : ℕ) : ℤ) by push_cast; rw [← hsubZ]; ring,
      hcastN, Int.neg_gcd, Int.gcd_natCast_natCast, hcop_sub.gcd_eq_one]

/-- For distinct odd primes $q < p$ ($n = p q$), any integral point `P : HyperbolaPointZ (p * q)`
outside the six-point trivial locus
`{(0, 0), (4n, 0), ((n + 1)^2, ±(n^2 - 1)), (-(n - 1)^2, ±(n^2 - 1))}` explicitly recovers
`p` and `q` via `Int.gcd P.x (p * q)` on $P_2, P_3$ symmetries or `Int.gcd (|P.x| + |P.y|) (p * q)`
and `Int.sqrt` on $P_1$ symmetries. -/
theorem factor_of_hyperbolaPointZ_ne (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hqp : q < p)
    (P : HyperbolaPointZ (p * q))
    (h0 : (P.x, P.y) ≠ (0, 0))
    (hP0 : (P.x, P.y) ≠ (4 * ((p : ℤ) * (q : ℤ)), 0))
    (hP4a : (P.x, P.y) ≠ (((p : ℤ) * (q : ℤ) + 1) ^ 2, ((p : ℤ) * (q : ℤ)) ^ 2 - 1))
    (hP4b : (P.x, P.y) ≠ (((p : ℤ) * (q : ℤ) + 1) ^ 2, -(((p : ℤ) * (q : ℤ)) ^ 2 - 1)))
    (hP4c : (P.x, P.y) ≠ (-(((p : ℤ) * (q : ℤ) - 1) ^ 2), ((p : ℤ) * (q : ℤ)) ^ 2 - 1))
    (hP4d : (P.x, P.y) ≠ (-(((p : ℤ) * (q : ℤ) - 1) ^ 2), -(((p : ℤ) * (q : ℤ)) ^ 2 - 1))) :
    (Int.gcd P.x (p * q) = p ∧ (p * q) / Int.gcd P.x (p * q) = q) ∨
      (Int.gcd P.x (p * q) = q ∧ (p * q) / Int.gcd P.x (p * q) = p) ∨
      (Int.gcd (|P.x| + |P.y|) (p * q) = p ∧
        (p * q) / Int.gcd (|P.x| + |P.y|) (p * q) = q ∧
        ((0 < P.x ∧ Int.sqrt P.x = p + q) ∨ (P.x < 0 ∧ Int.sqrt (-P.x) = p - q))) := by
  obtain ⟨Q, hQ, hsym⟩ := hyperbolaPointZ_semiprime_exhaustion p q hp hq hqp P
  rcases hQ with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (not_symmetry_pointP0 h0 hP0 hsym)
  · exact Or.inr (Or.inr (pointP1_symm_recovery p q hp hq hq_odd hqp P hsym))
  · have hg := pointP2_symm_gcd p q hsym
    exact Or.inl ⟨hg, by rw [hg, Nat.mul_div_cancel_left q hp.pos]⟩
  · have hg := pointP3_symm_gcd p q hsym
    exact Or.inr (Or.inl ⟨hg, by rw [hg, Nat.mul_div_cancel p hq.pos]⟩)
  · exact False.elim (not_symmetry_pointP4 hP4a hP4b hP4c hP4d hsym)

/-- Outside the six-point trivial locus, `factorFromHyperbolaPoint (p * q) P` produces either
`(p, q)` or `(q, p)`. -/
theorem factorFromHyperbolaPoint_eq (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hqp : q < p)
    (P : HyperbolaPointZ (p * q))
    (h0 : (P.x, P.y) ≠ (0, 0))
    (hP0 : (P.x, P.y) ≠ (4 * ((p : ℤ) * (q : ℤ)), 0))
    (hP4a : (P.x, P.y) ≠ (((p : ℤ) * (q : ℤ) + 1) ^ 2, ((p : ℤ) * (q : ℤ)) ^ 2 - 1))
    (hP4b : (P.x, P.y) ≠ (((p : ℤ) * (q : ℤ) + 1) ^ 2, -(((p : ℤ) * (q : ℤ)) ^ 2 - 1)))
    (hP4c : (P.x, P.y) ≠ (-(((p : ℤ) * (q : ℤ) - 1) ^ 2), ((p : ℤ) * (q : ℤ)) ^ 2 - 1))
    (hP4d : (P.x, P.y) ≠ (-(((p : ℤ) * (q : ℤ) - 1) ^ 2), -(((p : ℤ) * (q : ℤ)) ^ 2 - 1))) :
    factorFromHyperbolaPoint (p * q) P = (p, q) ∨
      factorFromHyperbolaPoint (p * q) P = (q, p) := by
  rw [factorFromHyperbolaPoint_def]
  simp only [Nat.cast_mul]
  obtain ⟨Q, hQ, hsym⟩ := hyperbolaPointZ_semiprime_exhaustion p q hp hq hqp P
  rcases hQ with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (not_symmetry_pointP0 h0 hP0 hsym)
  · obtain ⟨hg, hdiv, _⟩ := pointP1_symm_recovery p q hp hq hq_odd hqp P hsym
    have h1 := pointP1_symm_gcd_x_eq_one p q hp hq hqp hsym
    rw [h1]
    simp only [lt_self_iff_false, ↓reduceIte]
    exact Or.inl (Prod.ext hg hdiv)
  · have hg := pointP2_symm_gcd p q hsym
    split_ifs with hif
    · exact Or.inl (Prod.ext hg (by rw [hg, Nat.mul_div_cancel_left q hp.pos]))
    · exact False.elim (hif (by rw [hg]; exact hp.one_lt))
  · have hg := pointP3_symm_gcd p q hsym
    split_ifs with hif
    · exact Or.inr (Prod.ext hg (by rw [hg, Nat.mul_div_cancel p hq.pos]))
    · exact False.elim (hif (by rw [hg]; exact hq.one_lt))
  · exact False.elim (not_symmetry_pointP4 hP4a hP4b hP4c hP4d hsym)

/-- Counterexample showing that excluding only `{O, P₀, P₄}` from `HyperbolaPointZ (p * q)`
leaves the three conjugate reflections `((n + 1) ^ 2, -(n ^ 2 - 1))` and
`(-(n - 1) ^ 2, ±(n ^ 2 - 1))` of `P₄`, each lying in `HyperbolaPointZ (p * q) \ {O, P₀, P₄}`
yet yielding `Int.gcd Q.x (p * q) = 1` and `factorFromHyperbolaPoint (p * q) Q = (p * q, 1)`. -/
theorem erratum_P4_conjugates_trivial_gcd (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let Q₁ : HyperbolaPointZ (p * q) := ⟨(n + 1) ^ 2, -(n ^ 2 - 1), by ring⟩
    let Q₂ : HyperbolaPointZ (p * q) := ⟨-(n - 1) ^ 2, n ^ 2 - 1, by ring⟩
    let Q₃ : HyperbolaPointZ (p * q) := ⟨-(n - 1) ^ 2, -(n ^ 2 - 1), by ring⟩
    ∀ Q ∈ ([Q₁, Q₂, Q₃] : List (HyperbolaPointZ (p * q))),
      (Q.x, Q.y) ≠ (0, 0) ∧ (Q.x, Q.y) ≠ (4 * n, 0) ∧
        (Q.x, Q.y) ≠ ((n + 1) ^ 2, n ^ 2 - 1) ∧
        Int.gcd Q.x (p * q) = 1 ∧ factorFromHyperbolaPoint (p * q) Q = (p * q, 1) := by
  intro n Q₁ Q₂ Q₃ Q hQ
  have h1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hn6 : (6 : ℤ) ≤ n := by
    have hq2 : 2 ≤ q := hq.two_le; have hp3 : 3 ≤ p := by omega
    dsimp only [n]; exact_mod_cast (by nlinarith : 6 ≤ p * q)
  have hcop1 : Nat.Coprime (p * q + 1) (p * q) := by
    rw [add_comm]; exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  have hcop2 : Nat.Coprime (p * q - 1) (p * q) := Nat.coprime_of_dvd' fun _ _ hk1 hk2 => by
    have := Nat.dvd_sub hk2 hk1; rwa [Nat.sub_sub_self h1] at this
  have hsubZ : n - 1 = ((p * q - 1 : ℕ) : ℤ) := by
    rw [show n = ((p * q : ℕ) : ℤ) by push_cast; rfl]; exact (Int.ofNat_sub h1).symm
  have hg_mul : ∀ m : ℤ, Int.gcd (((p * q : ℕ) : ℤ) * m) ((p * q : ℕ) : ℤ) = p * q :=
    fun m => by
      have h := Int.gcd_mul_left ((p * q : ℕ) : ℤ) m 1
      rw [mul_one, Int.gcd_one_right, mul_one, Int.natAbs_natCast] at h
      exact h
  have hfac : ∀ R : HyperbolaPointZ (p * q),
      Int.gcd R.x (p * q) = 1 → Int.gcd (|R.x| + |R.y|) (p * q) = p * q →
      factorFromHyperbolaPoint (p * q) R = (p * q, 1) := fun R hx hs => by
    rw [factorFromHyperbolaPoint_def]; simp only [Nat.cast_mul] at hx hs ⊢
    rw [hx, hs]; simp only [lt_self_iff_false, ↓reduceIte, Nat.div_self h1]
  have hneg : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1),
      let R : HyperbolaPointZ (p * q) := ⟨-(n - 1) ^ 2, s * (n ^ 2 - 1), by
        rcases hs with rfl | rfl <;> ring⟩
      (R.x, R.y) ≠ (0, 0) ∧ (R.x, R.y) ≠ (4 * n, 0) ∧
        (R.x, R.y) ≠ ((n + 1) ^ 2, n ^ 2 - 1) ∧
        Int.gcd R.x (p * q) = 1 ∧ factorFromHyperbolaPoint (p * q) R = (p * q, 1) := by
    intro s hs R
    have hgx : Int.gcd R.x (p * q) = 1 := by
      rw [show R.x = -(((p * q - 1) ^ 2 : ℕ) : ℤ) by push_cast; rw [← hsubZ],
        ← Nat.cast_mul p q, Int.neg_gcd, Int.gcd_natCast_natCast, (hcop2.pow_left 2).gcd_eq_one]
    have hyabs : |s * (n ^ 2 - 1)| = n ^ 2 - 1 := by
      rcases hs with rfl | rfl
      · rw [one_mul]; exact abs_of_nonneg (by nlinarith)
      · rw [neg_one_mul, abs_neg]; exact abs_of_nonneg (by nlinarith)
    have hgs : Int.gcd (|R.x| + |R.y|) (p * q) = p * q := by
      simp only [R]; rw [abs_neg, abs_of_nonneg (sq_nonneg _), hyabs,
        show (n - 1) ^ 2 + (n ^ 2 - 1) = ((p * q : ℕ) : ℤ) * (2 * (n - 1)) by push_cast; ring,
        ← Nat.cast_mul p q]
      exact hg_mul _
    refine ⟨fun h => by have := congrArg Prod.fst h; simp [R] at this; nlinarith,
      fun h => by
        have hy := congrArg Prod.snd h; simp only [R] at hy
        rcases hs with rfl | rfl <;> nlinarith,
      fun h => by have := congrArg Prod.fst h; simp [R] at this; nlinarith, hgx, hfac R hgx hgs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl
  · have hgx : Int.gcd Q₁.x (p * q) = 1 := by
      rw [show Q₁.x = (((p * q + 1) ^ 2 : ℕ) : ℤ) by simp [Q₁, n], ← Nat.cast_mul p q,
        Int.gcd_natCast_natCast, (hcop1.pow_left 2).gcd_eq_one]
    have hgs : Int.gcd (|Q₁.x| + |Q₁.y|) (p * q) = p * q := by
      simp only [Q₁]; rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by nlinarith),
        show (n + 1) ^ 2 + (n ^ 2 - 1) = ((p * q : ℕ) : ℤ) * (2 * (n + 1)) by push_cast; ring,
        ← Nat.cast_mul p q]
      exact hg_mul _
    exact ⟨fun h => by have := congrArg Prod.fst h; simp [Q₁] at this; nlinarith,
      fun h => by have := congrArg Prod.snd h; simp [Q₁] at this; nlinarith,
      fun h => by have := congrArg Prod.snd h; simp [Q₁] at this; nlinarith, hgx, hfac Q₁ hgx hgs⟩
  · simpa [Q₂] using hneg 1 (Or.inl rfl)
  · simpa [Q₃] using hneg (-1) (Or.inr rfl)

end FactoringFromPoints

/-! ### 2. Bilinear System $(X_1, X_2, Y_1, Y_2)$ and Erratum 2 -/

section BilinearSystem

/-- The bilinear system `X₁ * X₂ + Y₁ * Y₂ = 2 * N * (N ^ 2 + 1)` and
`X₂ * Y₁ + X₁ * Y₂ = 2 * N * (N ^ 2 - 1)` arising from `P₂ + P₃ = P₄`. -/
@[expose]
def BilinearFactorSystem (N X₁ X₂ Y₁ Y₂ : ℤ) : Prop :=
  X₁ * X₂ + Y₁ * Y₂ = 2 * N * (N ^ 2 + 1) ∧ X₂ * Y₁ + X₁ * Y₂ = 2 * N * (N ^ 2 - 1)

/-- Definitional unfolding of `BilinearFactorSystem`. -/
theorem bilinearFactorSystem_def (N X₁ X₂ Y₁ Y₂ : ℤ) :
    BilinearFactorSystem N X₁ X₂ Y₁ Y₂ ↔
      X₁ * X₂ + Y₁ * Y₂ = 2 * N * (N ^ 2 + 1) ∧
        X₂ * Y₁ + X₁ * Y₂ = 2 * N * (N ^ 2 - 1) :=
  Iff.rfl

/-- Characterization of `BilinearFactorSystem`. -/
@[simp, grind =]
theorem bilinearFactorSystem_iff (N X₁ X₂ Y₁ Y₂ : ℤ) :
    BilinearFactorSystem N X₁ X₂ Y₁ Y₂ ↔
      X₁ * X₂ + Y₁ * Y₂ = 2 * N * (N ^ 2 + 1) ∧
        X₂ * Y₁ + X₁ * Y₂ = 2 * N * (N ^ 2 - 1) :=
  Iff.rfl

/-- For primes $q, p$ ($N = p q$), the shifted coordinates $X_1 = x_{P_2} - 2N$,
$X_2 = x_{P_3} - 2N$, $Y_1 = y_{P_2}$, $Y_2 = y_{P_3}$ are strictly positive, satisfy
`BilinearFactorSystem N X₁ X₂ Y₁ Y₂`, and satisfy the hyperbola curve condition
$X_1^2 - Y_1^2 = 4N^2$. -/
theorem pointP2_pointP3_bilinearFactorSystem (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) :
    let N : ℤ := (p : ℤ) * (q : ℤ)
    let X₁ : ℤ := (pointP2 p q).x - 2 * N
    let X₂ : ℤ := (pointP3 p q).x - 2 * N
    let Y₁ : ℤ := (pointP2 p q).y
    let Y₂ : ℤ := (pointP3 p q).y
    0 < X₁ ∧ 0 < X₂ ∧ 0 < Y₁ ∧ 0 < Y₂ ∧
      BilinearFactorSystem N X₁ X₂ Y₁ Y₂ ∧ X₁ ^ 2 - Y₁ ^ 2 = 4 * N ^ 2 := by
  intro N X₁ X₂ Y₁ Y₂
  have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
  have hq2 : (2 : ℤ) ≤ q := Int.ofNat_le.mpr hq.two_le
  have hp_sq : (1 : ℤ) < (p : ℤ) ^ 2 := by nlinarith
  have hq_sq : (1 : ℤ) < (q : ℤ) ^ 2 := by nlinarith
  have hX₁_eq : X₁ = (p : ℤ) * ((q : ℤ) ^ 2 + 1) := by dsimp only [X₁, N]; rw [pointP2_x_eq]; ring
  have hX₂_eq : X₂ = (q : ℤ) * ((p : ℤ) ^ 2 + 1) := by dsimp only [X₂, N]; rw [pointP3_x_eq]; ring
  have hY₁_eq : Y₁ = (p : ℤ) * ((q : ℤ) ^ 2 - 1) := pointP2_y_eq p q
  have hY₂_eq : Y₂ = (q : ℤ) * ((p : ℤ) ^ 2 - 1) := pointP3_y_eq p q
  refine ⟨by rw [hX₁_eq]; nlinarith, by rw [hX₂_eq]; nlinarith,
    by rw [hY₁_eq]; nlinarith, by rw [hY₂_eq]; nlinarith, ?_, ?_⟩
  · rw [bilinearFactorSystem_iff, hX₁_eq, hX₂_eq, hY₁_eq, hY₂_eq]
    dsimp only [N]; exact ⟨by ring, by ring⟩
  · rw [hX₁_eq, hY₁_eq]; dsimp only [N]; ring

/-- Repaired characterization of the bilinear factorization system: for $N = p q$ with distinct odd
primes $q < p$ and $X_1, Y_1, Y_2 > 0$, `BilinearFactorSystem N X₁ X₂ Y₁ Y₂` together with
the curve condition $X_1^2 - Y_1^2 = 4N^2$ holds if and only if
$(X_1 + 2N, Y_1, X_2 + 2N, Y_2)$ equals `(pointP2 p q, pointP3 p q)` or
`(pointP3 p q, pointP2 p q)`. -/
theorem bilinearFactorSystem_repaired_iff (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q) (hqp : q < p)
    {X₁ X₂ Y₁ Y₂ : ℤ} (hX₁ : 0 < X₁) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    let N : ℤ := (p : ℤ) * (q : ℤ)
    (BilinearFactorSystem N X₁ X₂ Y₁ Y₂ ∧ X₁ ^ 2 - Y₁ ^ 2 = 4 * N ^ 2) ↔
      ((X₁ + 2 * N, Y₁, X₂ + 2 * N, Y₂) =
         ((pointP2 p q).x, (pointP2 p q).y, (pointP3 p q).x, (pointP3 p q).y) ∨
       (X₁ + 2 * N, Y₁, X₂ + 2 * N, Y₂) =
         ((pointP3 p q).x, (pointP3 p q).y, (pointP2 p q).x, (pointP2 p q).y)) := by
  intro N
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  have hN_pos : 0 < N := mul_pos (Int.natCast_pos.mpr hp.pos) (Int.natCast_pos.mpr hq.pos)
  constructor
  · rintro ⟨hsys, hcurve⟩
    rw [bilinearFactorSystem_iff] at hsys
    rcases hsys with ⟨h1, h2⟩
    have hx_ge : 4 * ((p * q : ℕ) : ℤ) ≤ X₁ + 2 * N := by
      have hsq : (2 * N) ^ 2 < X₁ ^ 2 := by nlinarith [sq_pos_of_pos hY₁]
      have h2N_lt : 2 * N < X₁ := by nlinarith
      push_cast; dsimp only [N] at h2N_lt ⊢; linarith
    let P : HyperbolaPointPos (p * q) :=
      { x := X₁ + 2 * N, y := Y₁, hx := hx_ge, hy := hY₁.le
        eq := by push_cast; dsimp only [N] at hcurve ⊢; linear_combination -hcurve }
    have hadd_prod : (X₁ + Y₁) * (X₂ + Y₂) = 4 * N ^ 3 := by linear_combination h1 + h2
    have hsub_prod : (X₁ - Y₁) * (X₂ - Y₂) = 4 * N := by linear_combination h1 - h2
    rcases hyperbolaPointPos_semiprime_exhaustion p q hp hq hqp P with
      hP0 | hP1 | hP2 | hP3 | hP4
    · exfalso; exact hY₁.ne' (by change P.y = 0; rw [hP0, pointP0_y_eq])
    · exfalso
      have hx1 : P.x = ((p : ℤ) + q) ^ 2 := by rw [hP1, pointP1_x_eq]
      have hy1 : P.y = (p : ℤ) ^ 2 - q ^ 2 := by rw [hP1, pointP1_y_eq]
      have hX₁_val : X₁ = (p : ℤ) ^ 2 + q ^ 2 := by
        change X₁ + 2 * N = ((p : ℤ) + q) ^ 2 at hx1; dsimp only [N] at hx1; linarith
      have hY₁_val : Y₁ = (p : ℤ) ^ 2 - q ^ 2 := hy1
      have hmul : (2 * (q : ℤ)) * ((q : ℤ) * (X₂ - Y₂)) = (2 * (q : ℤ)) * (2 * p) := by
        rw [hX₁_val, hY₁_val] at hsub_prod
        dsimp only [N] at hsub_prod; linear_combination hsub_prod
      have hsub_eq : (q : ℤ) * (X₂ - Y₂) = 2 * p :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num) hq0) hmul
      rcases hq.dvd_mul.mp (Int.ofNat_dvd.mp (by simpa using ⟨X₂ - Y₂, hsub_eq.symm⟩)) with
        hq2 | hqp_dvd
      · have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
        rw [h2] at hq_odd; exact absurd hq_odd (by decide)
      · exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd)
    · left
      have hx2 : P.x = (p : ℤ) * (q + 1) ^ 2 := by rw [hP2, pointP2_x_eq]
      have hy2 : P.y = (p : ℤ) * (q ^ 2 - 1) := by rw [hP2, pointP2_y_eq]
      have hX₁_val : X₁ = (p : ℤ) * (q ^ 2 + 1) := by
        change X₁ + 2 * N = (p : ℤ) * (q + 1) ^ 2 at hx2; dsimp only [N] at hx2; linarith
      have hY₁_val : Y₁ = (p : ℤ) * (q ^ 2 - 1) := hy2
      have hmul_add : (2 * (p : ℤ) * q ^ 2) * (X₂ + Y₂) =
          (2 * (p : ℤ) * q ^ 2) * (2 * (p : ℤ) ^ 2 * q) := by
        rw [hX₁_val, hY₁_val] at hadd_prod
        dsimp only [N] at hadd_prod; linear_combination hadd_prod
      have hadd_eq : X₂ + Y₂ = 2 * (p : ℤ) ^ 2 * q :=
        mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hp0) (pow_ne_zero 2 hq0)) hmul_add
      have hmul_sub : (2 * (p : ℤ)) * (X₂ - Y₂) = (2 * (p : ℤ)) * (2 * q) := by
        rw [hX₁_val, hY₁_val] at hsub_prod
        dsimp only [N] at hsub_prod; linear_combination hsub_prod
      have hsub_eq : X₂ - Y₂ = 2 * q :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num) hp0) hmul_sub
      rw [pointP2_x_eq, pointP2_y_eq, pointP3_x_eq, pointP3_y_eq]
      ext <;> dsimp only <;> [exact hx2; exact hy2; (dsimp only [N]; linarith); linarith]
    · right
      have hx3 : P.x = (q : ℤ) * (p + 1) ^ 2 := by rw [hP3, pointP3_x_eq]
      have hy3 : P.y = (q : ℤ) * (p ^ 2 - 1) := by rw [hP3, pointP3_y_eq]
      have hX₁_val : X₁ = (q : ℤ) * (p ^ 2 + 1) := by
        change X₁ + 2 * N = (q : ℤ) * (p + 1) ^ 2 at hx3; dsimp only [N] at hx3; linarith
      have hY₁_val : Y₁ = (q : ℤ) * (p ^ 2 - 1) := hy3
      have hmul_add : (2 * (q : ℤ) * p ^ 2) * (X₂ + Y₂) =
          (2 * (q : ℤ) * p ^ 2) * (2 * (p : ℤ) * q ^ 2) := by
        rw [hX₁_val, hY₁_val] at hadd_prod
        dsimp only [N] at hadd_prod; linear_combination hadd_prod
      have hadd_eq : X₂ + Y₂ = 2 * (p : ℤ) * q ^ 2 :=
        mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero 2 hp0)) hmul_add
      have hmul_sub : (2 * (q : ℤ)) * (X₂ - Y₂) = (2 * (q : ℤ)) * (2 * p) := by
        rw [hX₁_val, hY₁_val] at hsub_prod
        dsimp only [N] at hsub_prod; linear_combination hsub_prod
      have hsub_eq : X₂ - Y₂ = 2 * p :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num) hq0) hmul_sub
      rw [pointP3_x_eq, pointP3_y_eq, pointP2_x_eq, pointP2_y_eq]
      ext <;> dsimp only <;> [exact hx3; exact hy3; (dsimp only [N]; linarith); linarith]
    · exfalso
      have hx4 : P.x = ((p : ℤ) * q + 1) ^ 2 := by rw [hP4, pointP4_x_eq]; push_cast; rfl
      have hy4 : P.y = ((p : ℤ) * q) ^ 2 - 1 := by rw [hP4, pointP4_y_eq]; push_cast; rfl
      have hX₁_val : X₁ = N ^ 2 + 1 := by change X₁ + 2 * N = (N + 1) ^ 2 at hx4; linarith
      have hY₁_val : Y₁ = N ^ 2 - 1 := hy4
      have hmul_add : (2 * N ^ 2) * (X₂ + Y₂) = (2 * N ^ 2) * (2 * N) := by
        rw [hX₁_val, hY₁_val] at hadd_prod; linear_combination hadd_prod
      have hadd_eq : X₂ + Y₂ = 2 * N :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hN_pos.ne')) hmul_add
      have hmul_sub : (2 : ℤ) * (X₂ - Y₂) = (2 : ℤ) * (2 * N) := by
        rw [hX₁_val, hY₁_val] at hsub_prod; linear_combination hsub_prod
      have hsub_eq : X₂ - Y₂ = 2 * N := mul_left_cancel₀ (by norm_num) hmul_sub
      linarith
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> rcases h with ⟨h1, h2, h3, h4⟩
    · obtain ⟨_, _, _, _, hsys, hcurve⟩ := pointP2_pointP3_bilinearFactorSystem p q hp hq
      rw [show X₁ = (pointP2 p q).x - 2 * N by linarith,
        show X₂ = (pointP3 p q).x - 2 * N by linarith, h2, h4]; exact ⟨hsys, hcurve⟩
    · obtain ⟨_, _, _, _, hsys, hcurve⟩ := pointP2_pointP3_bilinearFactorSystem q p hq hp
      rw [show X₁ = (pointP3 p q).x - 2 * N by linarith,
        show X₂ = (pointP2 p q).x - 2 * N by linarith, h2, h4]
      simp only [pointP3_x_eq, pointP3_y_eq, pointP2_x_eq, pointP2_y_eq,
        bilinearFactorSystem_iff] at hsys hcurve ⊢
      dsimp only [N]
      exact ⟨⟨by linear_combination hsys.1, by linear_combination hsys.2⟩,
        by linear_combination hcurve⟩

/-- Counterexample showing that without the curve condition $X_1^2 - Y_1^2 = 4N^2$, the bilinear
system admits spurious positive integer solutions: at $N = 15 = 5 \cdot 3$, the tuple
$(X_1, X_2, Y_1, Y_2) = (26, 150, 24, 120)$ satisfies $X_1, X_2, Y_1, Y_2 > 0$ and
`BilinearFactorSystem 15 26 150 24 120`, yet $(26 + 30)^2 - 4 \cdot 15 \cdot (26 + 30) \neq 24^2$
(so $(56, 24) \notin \mathcal{B}_{15}(\mathbb{Z})$) and $\gcd(56, 15) = 1$, $\gcd(180, 15) = 15$. -/
theorem erratum_bilinear_system_spurious_solution :
    let N : ℤ := 15
    let X₁ : ℤ := 26
    let X₂ : ℤ := 150
    let Y₁ : ℤ := 24
    let Y₂ : ℤ := 120
    0 < X₁ ∧ 0 < X₂ ∧ 0 < Y₁ ∧ 0 < Y₂ ∧
      BilinearFactorSystem N X₁ X₂ Y₁ Y₂ ∧
      (X₁ + 2 * N) ^ 2 - 4 * N * (X₁ + 2 * N) ≠ Y₁ ^ 2 ∧
      Int.gcd (X₁ + 2 * N) N = 1 ∧ Int.gcd (X₂ + 2 * N) N = 15 := by
  norm_num [bilinearFactorSystem_iff]

end BilinearSystem

/-! ### 3. Rational and Polynomial Link Between $P_2$ and $P_3$ -/

section RationalLink

/-- Over any field $K$, setting $a = 2N(N^2 + 1)$ and $b = 2N(N^2 - 1)$, any solution to
$X_1 X_2 + Y_1 Y_2 = a$ and $Y_1 X_2 + X_1 Y_2 = b$ with $X_2^2 - Y_2^2 \neq 0$ expresses
$(X_1, Y_1)$ rationally in terms of $(X_2, Y_2)$. -/
theorem rational_link_P2_P3 {K : Type*} [Field K] {N X₁ X₂ Y₁ Y₂ : K}
    (h1 : X₁ * X₂ + Y₁ * Y₂ = 2 * N * (N ^ 2 + 1))
    (h2 : Y₁ * X₂ + X₁ * Y₂ = 2 * N * (N ^ 2 - 1))
    (hden : X₂ ^ 2 - Y₂ ^ 2 ≠ 0) :
    let a : K := 2 * N * (N ^ 2 + 1)
    let b : K := 2 * N * (N ^ 2 - 1)
    Y₁ = (b * X₂ - a * Y₂) / (X₂ ^ 2 - Y₂ ^ 2) ∧
      X₁ = (b * Y₂ - a * X₂) / (Y₂ ^ 2 - X₂ ^ 2) := by
  intro a b
  have hden' : Y₂ ^ 2 - X₂ ^ 2 ≠ 0 := fun h => hden (by linear_combination -h)
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination X₂ * h2 - Y₂ * h1
  · field_simp
    linear_combination Y₂ * h2 - X₂ * h1

/-- When furthermore $X_2^2 - Y_2^2 = 4N^2$ and $2N \neq 0$, the rational link between
$(X_1, Y_1)$ and $(X_2, Y_2)$ simplifies to linear polynomials in $(X_2, Y_2)$. -/
theorem poly_link_P2_P3 {K : Type*} [Field K] {N X₁ X₂ Y₁ Y₂ : K}
    (h1 : X₁ * X₂ + Y₁ * Y₂ = 2 * N * (N ^ 2 + 1))
    (h2 : Y₁ * X₂ + X₁ * Y₂ = 2 * N * (N ^ 2 - 1))
    (hcurve : X₂ ^ 2 - Y₂ ^ 2 = 4 * N ^ 2)
    (h2N : 2 * N ≠ 0) :
    X₁ = ((N ^ 2 + 1) * X₂ - (N ^ 2 - 1) * Y₂) / (2 * N) ∧
      Y₁ = ((N ^ 2 - 1) * X₂ - (N ^ 2 + 1) * Y₂) / (2 * N) := by
  have h2_ne : (2 : K) ≠ 0 := fun h => h2N (by rw [h, zero_mul])
  have hN_ne : N ≠ 0 := fun h => h2N (by rw [h, mul_zero])
  have h4_ne : (4 : K) ≠ 0 := fun h => h2_ne (by rw [← sq_eq_zero_iff]; linear_combination h)
  have h4N2 : 4 * N ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hN_ne)
  have hden : X₂ ^ 2 - Y₂ ^ 2 ≠ 0 := hcurve ▸ h4N2
  obtain ⟨hY₁, hX₁⟩ := rational_link_P2_P3 h1 h2 hden
  have hden' : Y₂ ^ 2 - X₂ ^ 2 = -(4 * N ^ 2) := by linear_combination -hcurve
  refine ⟨?_, ?_⟩
  · rw [hX₁, hden']
    field_simp
    ring
  · rw [hY₁, hcurve]
    field_simp
    ring

end RationalLink

/-! ### 4. Hyper-X and Hyper-Y Roots and Quartic $R_n(X, Y) = 0$ -/

section HyperRootsQuartic

/-- The Hyperbola X-root $\mathrm{Hyper\text{-}X} = q(p + 1)^2 + p(q + 1)^2$. -/
@[expose]
def hyperX (p q : ℕ) : ℤ :=
  (q : ℤ) * ((p : ℤ) + 1) ^ 2 + (p : ℤ) * ((q : ℤ) + 1) ^ 2

/-- Definitional unfolding of `hyperX`. -/
theorem hyperX_def (p q : ℕ) :
    hyperX p q = (q : ℤ) * ((p : ℤ) + 1) ^ 2 + (p : ℤ) * ((q : ℤ) + 1) ^ 2 := rfl

/-- The Hyperbola Y-root $\mathrm{Hyper\text{-}Y} = q(p + 1)^2 \cdot p(q + 1)^2$. -/
@[expose]
def hyperY (p q : ℕ) : ℤ :=
  ((q : ℤ) * ((p : ℤ) + 1) ^ 2) * ((p : ℤ) * ((q : ℤ) + 1) ^ 2)

/-- Definitional unfolding of `hyperY`. -/
theorem hyperY_def (p q : ℕ) :
    hyperY p q = ((q : ℤ) * ((p : ℤ) + 1) ^ 2) * ((p : ℤ) * ((q : ℤ) + 1) ^ 2) := rfl

/-- `hyperX p q` equals `(pointP2 p q).x + (pointP3 p q).x`. -/
@[simp, grind =]
theorem hyperX_eq_add_x (p q : ℕ) [NeZero p] [NeZero q] :
    hyperX p q = (pointP2 p q).x + (pointP3 p q).x := by
  rw [hyperX_def, pointP2_x_eq, pointP3_x_eq]
  ring

/-- `hyperY p q` equals `(pointP2 p q).x * (pointP3 p q).x`. -/
@[simp, grind =]
theorem hyperY_eq_mul_x (p q : ℕ) [NeZero p] [NeZero q] :
    hyperY p q = (pointP2 p q).x * (pointP3 p q).x := by
  rw [hyperY_def, pointP2_x_eq, pointP3_x_eq]
  ring

/-- Parameterization of `hyperX p q` in terms of $n = p q$ and $k = (p + 1)(q + 1)$:
$X = k(n + 1) - (n - 1)^2$. -/
theorem hyperX_eq_k_param (p q : ℕ) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let k : ℤ := ((p : ℤ) + 1) * ((q : ℤ) + 1)
    hyperX p q = k * (n + 1) - (n - 1) ^ 2 := by
  rw [hyperX_def]
  ring

/-- Parameterization of `hyperY p q` in terms of $n = p q$ and $k = (p + 1)(q + 1)$:
$Y = k^2 n$. -/
theorem hyperY_eq_k_param (p q : ℕ) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let k : ℤ := ((p : ℤ) + 1) * ((q : ℤ) + 1)
    hyperY p q = k ^ 2 * n := by
  rw [hyperY_def]
  ring

/-- Parabolic relation satisfied by `(hyperX p q, hyperY p q)` over $\mathbb{Q}$ for nonzero
`p, q`: $(X + (n - 1)^2)^2 = (n + 1 / n + 2) Y = \frac{(n + 1)^2}{n} Y$. -/
theorem hyperX_hyperY_parabolic (p q : ℕ) [NeZero p] [NeZero q] :
    let n : ℚ := ((p * q : ℕ) : ℚ)
    let X : ℚ := (hyperX p q : ℚ)
    let Y : ℚ := (hyperY p q : ℚ)
    (X + (n - 1) ^ 2) ^ 2 = (n + 1 / n + 2) * Y ∧
      (X + (n - 1) ^ 2) ^ 2 = (n + 1) ^ 2 / n * Y := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  intro n X Y
  have hn0 : n ≠ 0 := by simp [n, hp0, hq0]
  dsimp only [n, X, Y]
  rw [hyperX_def, hyperY_def]
  push_cast
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- Over every commutative ring $R$, the pair `(hyperX p q, hyperY p q)` is a zero of the
quartic polynomial `quarticR (p * q)`. -/
theorem hyperX_hyperY_satisfy_quarticR {R : Type*} [CommRing R] (p q : ℕ) :
    quarticR ((p * q : ℕ) : R) (hyperX p q : R) (hyperY p q : R) = 0 := by
  rw [quarticR_eq_factor, hyperX_def, hyperY_def]
  push_cast
  ring

/-- Specialization of `hyperX_hyperY_satisfy_quarticR` to $\mathbb{Q}$. -/
theorem hyperX_hyperY_satisfy_quarticR_rat (p q : ℕ) :
    quarticR ((p * q : ℕ) : ℚ) (hyperX p q : ℚ) (hyperY p q : ℚ) = 0 :=
  hyperX_hyperY_satisfy_quarticR p q

end HyperRootsQuartic

/-! ### 5. The $\varepsilon$-Parameterization and Eight Parameter Identities -/

section EpsilonParameterization

/-- The integer parameter $\varepsilon = (p q - (p + q) - 1) / 2$ for a semiprime $n = p q$. -/
@[expose]
def epsOfSemiprime (p q : ℕ) : ℕ := (p * q - (p + q) - 1) / 2

/-- Definitional unfolding of `epsOfSemiprime`. -/
theorem epsOfSemiprime_def (p q : ℕ) :
    epsOfSemiprime p q = (p * q - (p + q) - 1) / 2 := rfl

/-- For distinct odd primes $q < p$, `epsOfSemiprime p q` is strictly positive. -/
theorem epsOfSemiprime_pos (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q < p) : 0 < epsOfSemiprime p q := by
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hq_odd
  have hp5 : 5 ≤ p := gt_odd_prime_ge_five hp hq3 hqp
  have hsub : 6 ≤ p * q - (p + q) - 1 := by
    have h1 : ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) =
        (p : ℤ) * (q : ℤ) + 1 - ((p : ℤ) + (q : ℤ)) := by
      zify [hp.pos, hq.pos]; ring
    have h2 : (8 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
      have hpZ : (5 : ℤ) ≤ p := Int.ofNat_le.mpr hp5
      have hqZ : (3 : ℤ) ≤ q := Int.ofNat_le.mpr hq3
      zify [hp.pos, hq.pos]; nlinarith
    omega
  rw [epsOfSemiprime_def]
  omega

/-- Exact division identity `2 * (epsOfSemiprime p q : ℤ) = p * q - (p + q) - 1` for any
distinct primes $p \neq q$. -/
theorem two_mul_epsOfSemiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    2 * (epsOfSemiprime p q : ℤ) = (p : ℤ) * (q : ℤ) - ((p : ℤ) + (q : ℤ)) - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hle : p + q + 1 ≤ p * q := by
    have hpZ : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp2
    have hqZ : (2 : ℤ) ≤ q := Int.ofNat_le.mpr hq2
    have h1 : ((p : ℤ) - 1) * ((q : ℤ) - 1) =
        (p : ℤ) * (q : ℤ) + 1 - ((p : ℤ) + (q : ℤ)) := by ring
    have h2 : (2 : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have : (p : ℤ) < q := Int.ofNat_lt.mpr hlt
        nlinarith
      · have : (q : ℤ) < p := Int.ofNat_lt.mpr hgt
        nlinarith
    omega
  have heven : 2 ∣ (p * q - (p + q) - 1) := by
    have hle1 : p + q ≤ p * q := by omega
    have hle2 : 1 ≤ p * q - (p + q) := by omega
    have hz : ((p * q - (p + q) - 1 : ℕ) : ℤ) =
        (p : ℤ) * (q : ℤ) - ((p : ℤ) + (q : ℤ)) - 1 := by
      zify [hle1, hle2]
    rw [← Int.ofNat_dvd, hz]
    by_cases hp2_eq : p = 2
    · obtain ⟨b, hb⟩ := hq.odd_of_ne_two (hp2_eq ▸ hpq.symm)
      rw [hp2_eq, hb]
      exact ⟨(b : ℤ) - 1, by push_cast; ring⟩
    · obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2_eq
      by_cases hq2_eq : q = 2
      · rw [ha, hq2_eq]
        exact ⟨(a : ℤ) - 1, by push_cast; ring⟩
      · obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2_eq
        rw [ha, hb]
        exact ⟨2 * (a : ℤ) * b - 1, by push_cast; ring⟩
  rw [epsOfSemiprime_def]
  have hnat : 2 * ((p * q - (p + q) - 1) / 2) = p * q - (p + q) - 1 :=
    Nat.mul_div_cancel' heven
  omega

/-- Parameter identity $k = (p + 1)(q + 1) = 2(n - \varepsilon)$. -/
theorem k_eq_two_mul_sub_eps (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    ((p : ℤ) + 1) * ((q : ℤ) + 1) = 2 * (n - ε) := by
  have h2e := two_mul_epsOfSemiprime p q hp hq hpq
  dsimp only
  linarith

/-- Parameter identity $Y = 4 n (n - \varepsilon)^2$ for `hyperY p q`. -/
theorem hyperY_eq_eps (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    hyperY p q = 4 * n * (n - ε) ^ 2 := by
  have hk := k_eq_two_mul_sub_eps p q hp hq hpq
  dsimp only at hk ⊢
  rw [hyperY_eq_k_param, hk]
  ring

/-- Sum parameterization $p + q = n - 1 - 2\varepsilon$. -/
theorem eps_param_1_sum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    (p : ℤ) + (q : ℤ) = n - 1 - 2 * ε := by
  have h2e := two_mul_epsOfSemiprime p q hp hq hpq
  dsimp only
  linarith

/-- Real radical difference parameterization $p - q = \sqrt{(n - 1 - 2\varepsilon)^2 - 4n}$ for
distinct primes $q < p$. -/
theorem eps_param_2_diff (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let n : ℝ := ((p * q : ℕ) : ℝ)
    let ε : ℝ := (epsOfSemiprime p q : ℝ)
    (p : ℝ) - (q : ℝ) = Real.sqrt ((n - 1 - 2 * ε) ^ 2 - 4 * n) := by
  have h2e : 2 * (epsOfSemiprime p q : ℝ) =
      (p : ℝ) * (q : ℝ) - ((p : ℝ) + (q : ℝ)) - 1 := by
    exact_mod_cast two_mul_epsOfSemiprime p q hp hq hqp.ne'
  dsimp only
  have hid : (((p * q : ℕ) : ℝ) - 1 - 2 * (epsOfSemiprime p q : ℝ)) ^ 2 -
      4 * ((p * q : ℕ) : ℝ) = ((p : ℝ) - (q : ℝ)) ^ 2 := by
    push_cast
    have hsum : (p : ℝ) * (q : ℝ) - 1 - 2 * (epsOfSemiprime p q : ℝ) =
        (p : ℝ) + (q : ℝ) := by
      linarith
    rw [hsum]
    ring
  rw [hid, Real.sqrt_sq (sub_nonneg.mpr (Nat.cast_le.mpr hqp.le))]

/-- Integer square-root difference parameterization
$p - q = \mathrm{Int.sqrt}((n - 1 - 2\varepsilon)^2 - 4n)$ for distinct primes $q < p$. -/
theorem eps_param_2_diff_int (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    (p : ℤ) - (q : ℤ) = Int.sqrt ((n - 1 - 2 * ε) ^ 2 - 4 * n) := by
  have hsum := eps_param_1_sum p q hp hq hqp.ne'
  dsimp only at hsum ⊢
  have hid : ((p : ℤ) * (q : ℤ) - 1 - 2 * (epsOfSemiprime p q : ℤ)) ^ 2 -
      4 * ((p : ℤ) * (q : ℤ)) = ((p : ℤ) - (q : ℤ)) * ((p : ℤ) - (q : ℤ)) := by
    rw [← hsum]
    ring
  rw [hid, Int.sqrt_eq, Int.natAbs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hqp.le))]

/-- Product parameterization $n = 2\varepsilon + 1 + p + q$. -/
theorem eps_param_3_prod (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    n = 2 * ε + 1 + ((p : ℤ) + (q : ℤ)) := by
  have h2e := two_mul_epsOfSemiprime p q hp hq hpq
  dsimp only
  linarith

/-- Euler totient parameterization $\varphi(p q) = 2(\varepsilon + 1)$. -/
theorem eps_param_4_totient (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.totient (p * q) = 2 * (epsOfSemiprime p q + 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have h2e := two_mul_epsOfSemiprime p q hp hq hpq
  zify [hp.pos, hq.pos]
  linarith

/-- Factored $\varepsilon$-form:
$\mathrm{Hyper\text{-}X} = 2(n - \varepsilon)(n + 1) - (n - 1)^2$. -/
theorem eps_param_5_hyperX (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    hyperX p q = 2 * (n - ε) * (n + 1) - (n - 1) ^ 2 := by
  have hk := k_eq_two_mul_sub_eps p q hp hq hpq
  dsimp only at hk ⊢
  rw [hyperX_eq_k_param, hk]

/-- Expanded $\varepsilon$-form $\mathrm{Hyper\text{-}X} = n^2 + 4n - 2\varepsilon(n + 1) - 1$. -/
theorem eps_param_6_hyperX_expanded (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    hyperX p q = n ^ 2 + 4 * n - 2 * ε * (n + 1) - 1 := by
  have h5 := eps_param_5_hyperX p q hp hq hpq
  dsimp only at h5 ⊢
  rw [h5]
  ring

/-- Shifted $\varepsilon$-form $\mathrm{Hyper\text{-}X} = n^2 - (2\varepsilon - 4)(n + 1) - 5$. -/
theorem eps_param_7_hyperX_shifted (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    hyperX p q = n ^ 2 - (2 * ε - 4) * (n + 1) - 5 := by
  have h6 := eps_param_6_hyperX_expanded p q hp hq hpq
  dsimp only at h6 ⊢
  rw [h6]
  ring

/-- Polynomial form $\mathrm{Hyper\text{-}X} = n^2 - a n - b$: for distinct odd primes $q < p$,
setting $a = 2\varepsilon - 4$ and $b = 2\varepsilon + 1$ gives $a > 0$, $b > 0$, $b - a = 5$,
$\mathrm{Hyper\text{-}X} = n^2 - a n - b$, and $a + k = 2n - 4$. -/
theorem eps_param_8_hyperX_ab (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q < p) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε : ℤ := (epsOfSemiprime p q : ℤ)
    let a : ℤ := 2 * ε - 4
    let b : ℤ := 2 * ε + 1
    let k : ℤ := ((p : ℤ) + 1) * ((q : ℤ) + 1)
    0 < a ∧ 0 < b ∧ b - a = 5 ∧ hyperX p q = n ^ 2 - a * n - b ∧ a + k = 2 * n - 4 := by
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hq_odd
  have hp5 : 5 ≤ p := gt_odd_prime_ge_five hp hq3 hqp
  have h2e := two_mul_epsOfSemiprime p q hp hq hqp.ne'
  have h7 := eps_param_7_hyperX_shifted p q hp hq hqp.ne'
  dsimp only at h7 ⊢
  have he3 : 3 ≤ (epsOfSemiprime p q : ℤ) := by
    have h1 : ((p : ℤ) - 1) * ((q : ℤ) - 1) ≥ 8 := by
      have hpZ : (5 : ℤ) ≤ p := Int.ofNat_le.mpr hp5
      have hqZ : (3 : ℤ) ≤ q := Int.ofNat_le.mpr hq3
      nlinarith
    linarith
  refine ⟨by omega, by omega, by ring, ?_, ?_⟩
  · rw [h7]; ring
  · linarith

end EpsilonParameterization

/-! ### 6. Unconditional Proof of the $\Gamma(n)$ Characterization and Symmetric Lemma -/

section GammaSetConjecture

/-- The first quadratic polynomial
$f_1(n, \varepsilon) = 4\varepsilon^2 + 4(1 - n)\varepsilon + n^2 - 6n + 1$. -/
@[expose]
def conjecturePolyF1 (n ε : ℤ) : ℤ :=
  4 * ε ^ 2 + 4 * (1 - n) * ε + n ^ 2 - 6 * n + 1

/-- Definitional unfolding of `conjecturePolyF1`. -/
theorem conjecturePolyF1_def (n ε : ℤ) :
    conjecturePolyF1 n ε = 4 * ε ^ 2 + 4 * (1 - n) * ε + n ^ 2 - 6 * n + 1 := rfl

/-- The second quadratic polynomial
$f_2(n, \varepsilon) = 4(n^2 - 2n + 1)\varepsilon^2 + 4(3n^2 - n^3 - 3n + 1)\varepsilon +
n^4 - 8n^3 + 14n^2 - 8n + 1$. -/
@[expose]
def conjecturePolyF2 (n ε : ℤ) : ℤ :=
  4 * (n ^ 2 - 2 * n + 1) * ε ^ 2 + 4 * (3 * n ^ 2 - n ^ 3 - 3 * n + 1) * ε +
    n ^ 4 - 8 * n ^ 3 + 14 * n ^ 2 - 8 * n + 1

/-- Definitional unfolding of `conjecturePolyF2`. -/
theorem conjecturePolyF2_def (n ε : ℤ) :
    conjecturePolyF2 n ε =
      4 * (n ^ 2 - 2 * n + 1) * ε ^ 2 + 4 * (3 * n ^ 2 - n ^ 3 - 3 * n + 1) * ε +
        n ^ 4 - 8 * n ^ 3 + 14 * n ^ 2 - 8 * n + 1 := rfl

/-- Exact factorization $f_2(n, \varepsilon) = (n - 1)^2 f_1(n, \varepsilon)$. -/
theorem conjecturePolyF2_eq (n ε : ℤ) :
    conjecturePolyF2 n ε = (n - 1) ^ 2 * conjecturePolyF1 n ε := by
  rw [conjecturePolyF2_def, conjecturePolyF1_def]
  ring

/-- The set $\Gamma(n) = \{i \in \mathbb{Z}_{>0} \mid \mathrm{IsSquare}(f_1(n, i)) \lor
\mathrm{IsSquare}(f_2(n, i))\}$. -/
@[expose]
def gammaSet (n : ℤ) : Set ℤ :=
  {i : ℤ | 0 < i ∧ (IsSquare (conjecturePolyF1 n i) ∨ IsSquare (conjecturePolyF2 n i))}

/-- Membership characterization of `gammaSet`. -/
@[simp, grind =]
theorem mem_gammaSet_iff (n i : ℤ) :
    i ∈ gammaSet n ↔
      0 < i ∧ (IsSquare (conjecturePolyF1 n i) ∨ IsSquare (conjecturePolyF2 n i)) :=
  Iff.rfl

private lemma isSquare_of_sq_mul {a b : ℤ} (ha : a ≠ 0) (h : IsSquare (a ^ 2 * b)) :
    IsSquare b := by
  rcases h with ⟨z, hz⟩
  let d : ℕ := Int.gcd a z
  have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_left z ha
  have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a z
  obtain ⟨z', hz'⟩ := Int.gcd_dvd_right a z
  have hcop : Nat.Coprime a'.natAbs z'.natAbs := by
    have hgcd1 : Int.gcd a' z' = 1 := by
      have hd_abs : (d : ℤ).natAbs = d := Int.natAbs_natCast d
      have hmul : d * Int.gcd a' z' = d * 1 := by
        calc d * Int.gcd a' z'
            = (d : ℤ).natAbs * Int.gcd a' z' := by rw [hd_abs]
          _ = Int.gcd ((d : ℤ) * a') ((d : ℤ) * z') := (Int.gcd_mul_left (d : ℤ) a' z').symm
          _ = Int.gcd a z := by rw [← ha', ← hz']
          _ = d * 1 := (mul_one d).symm
      exact Nat.mul_left_cancel hd_pos hmul
    exact hgcd1
  have hred : a' ^ 2 * b = z' ^ 2 := by
    have hmul : (d : ℤ) ^ 2 * (a' ^ 2 * b) = (d : ℤ) ^ 2 * (z' ^ 2) := by
      calc (d : ℤ) ^ 2 * (a' ^ 2 * b)
          = ((d : ℤ) * a') ^ 2 * b := by ring
        _ = a ^ 2 * b := by rw [← ha']
        _ = z * z := hz
        _ = ((d : ℤ) * z') ^ 2 := by rw [← hz']; ring
        _ = (d : ℤ) ^ 2 * (z' ^ 2) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hd_ne) hmul
  have hdvd_nat : a'.natAbs ^ 2 ∣ z'.natAbs ^ 2 := by
    have h1 : (a'.natAbs : ℤ) ^ 2 ∣ (z'.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      exact ⟨b, by linear_combination -hred⟩
    exact Int.ofNat_dvd.mp (by simpa [Nat.cast_pow] using h1)
  have hunit : a'.natAbs ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one
      ((hcop.pow 2 2).dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  have ha'_sq : a' ^ 2 = 1 := by
    have h1 : ((a'.natAbs ^ 2 : ℕ) : ℤ) = 1 := by exact_mod_cast hunit
    simpa [Int.natAbs_sq] using h1
  rw [ha'_sq, one_mul] at hred
  exact ⟨z', by rw [hred, sq]⟩

private lemma isSquare_conjecturePolyF2_iff {n : ℤ} (hn : n ≠ 1) (i : ℤ) :
    IsSquare (conjecturePolyF2 n i) ↔ IsSquare (conjecturePolyF1 n i) := by
  rw [conjecturePolyF2_eq]
  refine ⟨isSquare_of_sq_mul (sub_ne_zero.mpr hn), ?_⟩
  rintro ⟨y, hy⟩
  exact ⟨(n - 1) * y, by rw [hy]; ring⟩

private lemma int_mul_eq_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u v : ℤ} (huv : u * v = (p : ℤ) * (q : ℤ)) :
    u + v = (p : ℤ) + (q : ℤ) ∨ u + v = -((p : ℤ) + (q : ℤ)) ∨
      u + v = (p : ℤ) * (q : ℤ) + 1 ∨ u + v = -((p : ℤ) * (q : ℤ) + 1) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdiv_pq : ∀ x y : ℤ, x * y = (p : ℤ) * (q : ℤ) → (p : ℤ) ∣ x →
      x + y = (p : ℤ) + (q : ℤ) ∨ x + y = -((p : ℤ) + (q : ℤ)) ∨
        x + y = (p : ℤ) * (q : ℤ) + 1 ∨ x + y = -((p : ℤ) * (q : ℤ) + 1) := by
    rintro x y hxy ⟨k, rfl⟩
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hky : k * y = (q : ℤ) := by
      apply mul_left_cancel₀ hp0
      linear_combination hxy
    have hk_dvd : k.natAbs ∣ q := by
      have h1 : ((k.natAbs : ℕ) : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd_left.mpr ⟨y.natAbs, by
        rw [← Int.natAbs_mul, hky, Int.natAbs_natCast]⟩
      exact Int.ofNat_dvd.mp h1
    rcases (Nat.dvd_prime hq).mp hk_dvd with hk1 | hkq
    · rcases Int.natAbs_eq k with hk_pos | hk_neg
      · have hk_eq : k = 1 := by omega
        rw [hk_eq] at hky ⊢
        left; linear_combination hky
      · have hk_eq : k = -1 := by omega
        rw [hk_eq] at hky ⊢
        right; left; linear_combination -hky
    · rcases Int.natAbs_eq k with hk_pos | hk_neg
      · have hk_eq : k = (q : ℤ) := by omega
        have hy1 : y = 1 := by
          apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne_zero)
          rw [hk_eq] at hky; linarith
        right; right; left; rw [hk_eq, hy1]
      · have hk_eq : k = -(q : ℤ) := by omega
        have hy1 : y = -1 := by
          apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq.ne_zero)
          rw [hk_eq] at hky; linarith
        right; right; right; rw [hk_eq, hy1]; ring
  rcases hp_int.dvd_or_dvd ⟨(q : ℤ), huv⟩ with hpu | hpv
  · exact hdiv_pq u v huv hpu
  · rw [add_comm u v]
    exact hdiv_pq v u (mul_comm u v ▸ huv) hpv

/-- Unconditional proof of the $\Gamma(n)$ conjecture: for distinct odd primes $q < p$ ($n = p q$),
with $\varepsilon_1 = (n - 1 - p - q) / 2$ and $\varepsilon_2 = (n - 1 + p + q) / 2$, we have
$\Gamma(n) = \{\varepsilon_1, \varepsilon_2, n\}$, $0 < \varepsilon_1 < \varepsilon_2 < n$,
$\varepsilon_1 + \varepsilon_2 = n - 1$,
$f_2(n, \varepsilon_1) = f_1(n, n) f_1(n, \varepsilon_1)$, $|\Gamma(n)| = 3$,
$\min \Gamma(n) = \varepsilon_1$, and $\max \Gamma(n) = n$. -/
theorem conjecture_gammaSet_eq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q < p) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    let ε₁ : ℤ := (n - 1 - (p : ℤ) - (q : ℤ)) / 2
    let ε₂ : ℤ := (n - 1 + (p : ℤ) + (q : ℤ)) / 2
    gammaSet n = {ε₁, ε₂, n} ∧
      (0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < n) ∧
      ε₁ + ε₂ = n - 1 ∧
      conjecturePolyF2 n ε₁ = conjecturePolyF1 n n * conjecturePolyF1 n ε₁ ∧
      Nat.card (gammaSet n) = 3 ∧
      IsLeast (gammaSet n) ε₁ ∧
      IsGreatest (gammaSet n) n := by
  intro n ε₁ ε₂
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hq_odd
  have hp5 : 5 ≤ p := gt_odd_prime_ge_five hp hq3 hqp
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpZ : (5 : ℤ) ≤ p := Int.ofNat_le.mpr hp5
  have hqZ : (3 : ℤ) ≤ q := Int.ofNat_le.mpr hq3
  obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd
  have haZ : (p : ℤ) = 2 * a + 1 := by exact_mod_cast ha
  have hbZ : (q : ℤ) = 2 * b + 1 := by exact_mod_cast hb
  have h2e1 : 2 * ε₁ = n - 1 - (p : ℤ) - (q : ℤ) := by
    have hdiv : (n - 1 - (p : ℤ) - (q : ℤ)) = 2 * (2 * (a : ℤ) * b - 1) := by
      dsimp only [n]; rw [haZ, hbZ]; ring
    dsimp only [ε₁]; rw [hdiv, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2e2 : 2 * ε₂ = n - 1 + (p : ℤ) + (q : ℤ) := by
    have hdiv : (n - 1 + (p : ℤ) + (q : ℤ)) = 2 * (2 * (a : ℤ) * b + 2 * a + 2 * b + 1) := by
      dsimp only [n]; rw [haZ, hbZ]; ring
    dsimp only [ε₂]; rw [hdiv, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hord : 0 < ε₁ ∧ ε₁ < ε₂ ∧ ε₂ < n := by
    have hn_ge : (p : ℤ) + (q : ℤ) + 7 ≤ n := by
      have h1 : ((p : ℤ) - 1) * ((q : ℤ) - 1) ≥ 8 := by nlinarith
      dsimp only [n]
      linarith
    refine ⟨by omega, by omega, by omega⟩
  have hsum : ε₁ + ε₂ = n - 1 := by omega
  have hf2_eq : conjecturePolyF2 n ε₁ = conjecturePolyF1 n n * conjecturePolyF1 n ε₁ := by
    have hfn : conjecturePolyF1 n n = (n - 1) ^ 2 := by rw [conjecturePolyF1_def]; ring
    rw [conjecturePolyF2_eq, hfn]
  have hset : gammaSet n = {ε₁, ε₂, n} := by
    have hn1 : n ≠ 1 := by nlinarith
    ext i
    rw [mem_gammaSet_iff, isSquare_conjecturePolyF2_iff hn1, or_self]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hi_pos, ⟨y, hy⟩⟩
      have hsq : (n - 1 - 2 * i) ^ 2 - 4 * n = y ^ 2 := by
        rw [conjecturePolyF1_def] at hy
        linear_combination hy
      have hmul : (n - 1 - 2 * i - y) * (n - 1 - 2 * i + y) = 4 * ((p : ℤ) * (q : ℤ)) := by
        dsimp only [n] at hsq ⊢
        linear_combination hsq
      have heven : Even ((n - 1 - 2 * i - y) * (n - 1 - 2 * i + y)) :=
        even_iff_two_dvd.mpr ⟨2 * ((p : ℤ) * (q : ℤ)), by linear_combination hmul⟩
      have hdvd2 : (2 : ℤ) ∣ (n - 1 - 2 * i - y) ∧ (2 : ℤ) ∣ (n - 1 - 2 * i + y) := by
        rcases Int.even_mul.mp heven with ha | hb
        · rw [even_iff_two_dvd] at ha
          exact ⟨ha, by
            have hd : n - 1 - 2 * i + y = (n - 1 - 2 * i - y) + 2 * y := by ring
            rw [hd]; exact dvd_add ha ⟨y, rfl⟩⟩
        · rw [even_iff_two_dvd] at hb
          exact ⟨by
            have hd : n - 1 - 2 * i - y = (n - 1 - 2 * i + y) - 2 * y := by ring
            rw [hd]; exact dvd_sub hb ⟨y, rfl⟩, hb⟩
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hdvd2
      have huv : u * v = (p : ℤ) * (q : ℤ) := by
        have h4 : 4 * (u * v) = 4 * ((p : ℤ) * (q : ℤ)) := by
          linear_combination -hu * (n - 1 - 2 * i + y) - (2 * u) * hv + hmul
        exact mul_left_cancel₀ (by norm_num) h4
      have huv_sum : n - 1 - 2 * i = u + v := by linarith
      rcases int_mul_eq_prime_mul_prime hp hq huv with hcase | hcase | hcase | hcase
      · left; omega
      · right; left; omega
      · exfalso
        have hn_def : n = (p : ℤ) * (q : ℤ) := rfl
        omega
      · right; right
        have hn_def : n = (p : ℤ) * (q : ℤ) := rfl
        omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨hord.1, ⟨(p : ℤ) - (q : ℤ), ?_⟩⟩
        rw [conjecturePolyF1_def]
        have h1 : 2 * ε₁ = n - 1 - (p : ℤ) - (q : ℤ) := h2e1
        have h2 : n = (p : ℤ) * (q : ℤ) := rfl
        calc 4 * ε₁ ^ 2 + 4 * (1 - n) * ε₁ + n ^ 2 - 6 * n + 1
            = (n - 1 - 2 * ε₁) ^ 2 - 4 * n := by ring
          _ = ((p : ℤ) + (q : ℤ)) ^ 2 - 4 * ((p : ℤ) * (q : ℤ)) := by rw [h1, h2]; ring
          _ = ((p : ℤ) - (q : ℤ)) * ((p : ℤ) - (q : ℤ)) := by ring
      · refine ⟨by linarith, ⟨(p : ℤ) - (q : ℤ), ?_⟩⟩
        rw [conjecturePolyF1_def]
        have h1 : 2 * ε₂ = n - 1 + (p : ℤ) + (q : ℤ) := h2e2
        have h2 : n = (p : ℤ) * (q : ℤ) := rfl
        calc 4 * ε₂ ^ 2 + 4 * (1 - n) * ε₂ + n ^ 2 - 6 * n + 1
            = (n - 1 - 2 * ε₂) ^ 2 - 4 * n := by ring
          _ = (-((p : ℤ) + (q : ℤ))) ^ 2 - 4 * ((p : ℤ) * (q : ℤ)) := by rw [h1, h2]; ring
          _ = ((p : ℤ) - (q : ℤ)) * ((p : ℤ) - (q : ℤ)) := by ring
      · refine ⟨by linarith, ⟨n - 1, ?_⟩⟩
        rw [conjecturePolyF1_def]
        ring
  have hcard : Nat.card (gammaSet n) = 3 := by
    have hcoe : (({ε₁, ε₂, n} : Finset ℤ) : Set ℤ) = {ε₁, ε₂, n} := by simp
    rw [hset, ← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hleast : IsLeast (gammaSet n) ε₁ := by
    rw [hset]
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hgreatest : IsGreatest (gammaSet n) n := by
    rw [hset]
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  exact ⟨hset, hord, hsum, hf2_eq, hcard, hleast, hgreatest⟩

/-- The totient parameterization $\varphi_\varepsilon = 2(\varepsilon + 1)$. -/
@[expose]
def phiEps (ε : ℤ) : ℤ := 2 * (ε + 1)

/-- Definitional unfolding of `phiEps`. -/
@[simp, grind =]
theorem phiEps_def (ε : ℤ) : phiEps ε = 2 * (ε + 1) := rfl

/-- The Hyper-X parameterization $X_\varepsilon = n^2 + 4n - 2\varepsilon(n + 1) - 1$. -/
@[expose]
def hyperXEps (n ε : ℤ) : ℤ := n ^ 2 + 4 * n - 2 * ε * (n + 1) - 1

/-- Definitional unfolding of `hyperXEps`. -/
@[simp, grind =]
theorem hyperXEps_def (n ε : ℤ) :
    hyperXEps n ε = n ^ 2 + 4 * n - 2 * ε * (n + 1) - 1 := rfl

/-- Shifted parameterization $X_\varepsilon = 2(n - \varepsilon)(n + 1) - (n - 1)^2$. -/
theorem hyperXEps_eq_shifted (n ε : ℤ) :
    hyperXEps n ε = 2 * (n - ε) * (n + 1) - (n - 1) ^ 2 := by
  rw [hyperXEps_def]
  ring

/-- For distinct primes $p \neq q$, `phiEps (epsOfSemiprime p q)` equals `Nat.totient (p * q)`. -/
theorem phiEps_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    phiEps (epsOfSemiprime p q) = (Nat.totient (p * q) : ℤ) := by
  rw [phiEps_def, eps_param_4_totient p q hp hq hpq]
  push_cast
  ring

/-- For distinct primes $p \neq q$, `hyperXEps (p * q) (epsOfSemiprime p q)` equals `hyperX p q`. -/
theorem hyperXEps_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    hyperXEps ((p : ℤ) * (q : ℤ)) (epsOfSemiprime p q) = hyperX p q := by
  rw [hyperXEps_def, eps_param_6_hyperX_expanded p q hp hq hpq]

/-- Symmetric sum and product identities for $\varphi_{\varepsilon_1}$ and
$\varphi_{\varepsilon_2}$ when $\varepsilon_1 + \varepsilon_2 = n - 1$. -/
theorem lemma_phiEps_add_mul (n ε₁ ε₂ : ℤ) (hsum : ε₁ + ε₂ = n - 1) :
    phiEps ε₁ + phiEps ε₂ = 2 * (n + 1) ∧
      phiEps ε₁ * phiEps ε₂ = 4 * (ε₁ * ε₂ + n) := by
  rw [phiEps_def, phiEps_def]
  exact ⟨by linear_combination 2 * hsum, by linear_combination 4 * hsum⟩

/-- Symmetric sum and difference identities for $X_{\varepsilon_1}$ and $X_{\varepsilon_2}$ when
$\varepsilon_1 + \varepsilon_2 = n - 1$ and $n$ is odd. -/
theorem lemma_hyperXEps_add_sub (n ε₁ ε₂ : ℤ) (hsum : ε₁ + ε₂ = n - 1) (hn : Odd n) :
    hyperXEps n ε₁ + hyperXEps n ε₂ = 8 * n ∧
      hyperXEps n ε₁ - hyperXEps n ε₂ = 4 * (((n + 1) / 2) * (ε₂ - ε₁)) := by
  obtain ⟨m, rfl⟩ := hn
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hyperXEps_def, hyperXEps_def, hdiv]
  refine ⟨by linear_combination -2 * (2 * m + 2) * hsum, by ring⟩

end GammaSetConjecture

/-! ### 7. Fiber Characterization and Quartic Decomposition Remarks -/

section FiberAndDecompositionRemarks

private lemma hyperbolaPointPos_ext_of_x_eq {N : ℕ} {P Q : HyperbolaPointPos N}
    (hx : P.x = Q.x) : P = Q := by
  have hysq : P.y ^ 2 = Q.y ^ 2 := by rw [P.eq, Q.eq, hx]
  have hy : P.y = Q.y := by
    have habs : |P.y| = |Q.y| :=
      (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa [sq_abs] using hysq)
    rwa [abs_of_nonneg P.hy, abs_of_nonneg Q.hy] at habs
  exact HyperbolaPointPos.ext hx hy

/-- Fiber characterization of $(P, Q) \mapsto (x_P + x_Q, x_P x_Q)$ on
`HyperbolaPointPos (p * q)`: for any nonzero natural numbers $p, q$, a pair $(P, Q)$ maps to
`(hyperX p q, hyperY p q)` if and only if `{P, Q} = {pointP2 p q, pointP3 p q}`. -/
theorem remark_fiber_hyperMap (p q : ℕ) [NeZero p] [NeZero q]
    (P Q : HyperbolaPointPos (p * q)) :
    P.x + Q.x = hyperX p q ∧ P.x * Q.x = hyperY p q ↔
      (P = pointP2 p q ∧ Q = pointP3 p q) ∨ (P = pointP3 p q ∧ Q = pointP2 p q) := by
  constructor
  · rintro ⟨hadd, hmul⟩
    rw [hyperX_eq_add_x] at hadd
    rw [hyperY_eq_mul_x] at hmul
    have hprod : (P.x - (pointP2 p q).x) * (P.x - (pointP3 p q).x) = 0 := by
      linear_combination P.x * hadd - hmul
    rcases mul_eq_zero.mp hprod with hx2 | hx3
    · have hPx : P.x = (pointP2 p q).x := sub_eq_zero.mp hx2
      have hQx : Q.x = (pointP3 p q).x := by linarith
      exact Or.inl ⟨hyperbolaPointPos_ext_of_x_eq hPx, hyperbolaPointPos_ext_of_x_eq hQx⟩
    · have hPx : P.x = (pointP3 p q).x := sub_eq_zero.mp hx3
      have hQx : Q.x = (pointP2 p q).x := by linarith
      exact Or.inr ⟨hyperbolaPointPos_ext_of_x_eq hPx, hyperbolaPointPos_ext_of_x_eq hQx⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(hyperX_eq_add_x p q).symm, (hyperY_eq_mul_x p q).symm⟩
    · exact ⟨(add_comm _ _).trans (hyperX_eq_add_x p q).symm,
        (mul_comm _ _).trans (hyperY_eq_mul_x p q).symm⟩

/-- Additive decomposition $R_n(X, Y) = R_X(X) + R_{XY}(X, Y) + \gamma$, boundary vanishing at
$4n$, $0$, $(n + 1)^2$, $-(n - 1)^2$, and $(4n, 4n^2)$, and vanishing of the decomposed sum at
$(\mathrm{Hyper\text{-}X}, \mathrm{Hyper\text{-}Y})$. -/
theorem remark_quarticR_decomp_vanishing {R : Type*} [CommRing R] (p q : ℕ) (X Y : R) :
    let n : R := ((p * q : ℕ) : R)
    quarticR n X Y = quarticRX n X + quarticRXY n X Y + quarticGamma n ∧
      quarticRX n (4 * n) = 0 ∧
      quarticRX n 0 = 0 ∧
      quarticRX n ((n + 1) ^ 2) + quarticGamma n = 0 ∧
      quarticRX n (-(n - 1) ^ 2) + quarticGamma n = 0 ∧
      quarticRXY n (4 * n) (4 * n ^ 2) = 0 ∧
      quarticRX n (hyperX p q : R) + quarticRXY n (hyperX p q : R) (hyperY p q : R) +
        quarticGamma n = 0 := by
  intro n
  obtain ⟨h1, h2, h3, h4, h5⟩ := remark_quarticRX_vanishing n
  refine ⟨quarticR_eq_decomp n X Y, h1, h2, h3, h4, h5, ?_⟩
  rw [← quarticR_eq_decomp]
  exact hyperX_hyperY_satisfy_quarticR p q

end FiberAndDecompositionRemarks

end Papers.arxiv_2304_07474
