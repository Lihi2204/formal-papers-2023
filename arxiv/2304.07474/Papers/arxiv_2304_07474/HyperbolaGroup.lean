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
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Divisors

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Hyperbola Curve $\mathcal{B}_N$, Rational Group Law, and Integral Point Enumeration

This module formalizes Section 1 (and the hyperbola group law from Section 2) under standard Lean
axioms of Gilda Rech Bansimba, Regis Freguin Babindamana, and Basile Guy Richard Bossoto,
*"A New Hyperbola based Approach to factoring Integers"* (`arXiv:2304.07474v1`):

1. **Rational points and abelian group law**:
   For $N \in \mathbb{Q}^\times$, the affine hyperbola
   $\mathcal{B}_N(\mathbb{Q}) = \{(x, y) \in \mathbb{Q}^2 \mid y^2 = x^2 - 4 N x\}$
   (`HyperbolaPointQ`) carries an abelian group structure (`instAddCommGroupHyperbolaPointQ`)
   with identity $\mathcal{O} = P_0 = (4N, 0)$ (`identityPoint`), negation $-(x, y) = (x, -y)$,
   and addition law
   $$(x_1, y_1) + (x_2, y_2) =
     \left(\frac{(x_1 - 2N)(x_2 - 2N) + y_1 y_2}{2N} + 2N,\;
           \frac{y_1(x_2 - 2N) + y_2(x_1 - 2N)}{2N}\right),$$
   isomorphic via $(x, y) \mapsto \frac{x - 2N + y}{2N}$ to $\mathbb{Q}^\times$
   (`hyperbolaMulEquiv`).
2. **2-torsion subgroup and non-cyclicity**:
   The point $O = (0, 0)$ (`originPoint`) satisfies $O + O = \mathcal{O}$ and generates the unique
   subgroup of order $2$ (`twoTorsionSubgroup`), which coincides with the full torsion subgroup of
   $\mathcal{B}_N(\mathbb{Q})$. No element of $\mathcal{B}_N(\mathbb{Q})$ has odd prime order
   (`addOrderOf_ne_odd_prime`), and $\mathcal{B}_N(\mathbb{Q})$ is not cyclic
   (`not_isAddCyclic_hyperbolaPointQ`).
3. **Integral and positive-abscissa points via divisor pairs**:
   Integral points (`HyperbolaPointZ`) and first-quadrant points with $x \ge 4N, y \ge 0$
   (`HyperbolaPointPos`) correspond bijectively to factorizations of $N^2$ over $\mathbb{Z}$
   (`hyperbolaPointZEquivDivisorPairs`) and ordered factorizations over $\mathbb{N}$
   (`hyperbolaPointPosEquivDivisorPairs`). This yields the general relation
   $|\mathcal{B}_N(\mathbb{Z})| = 4 |\mathcal{B}_N^+(\mathbb{Z})| - 2$
   (`card_hyperbolaPointZ_eq_four_mul_sub_two`), prime-power counts $\alpha + 1$ and $4\alpha + 2$
   (`card_hyperbolaPointPos_prime_pow`, `card_hyperbolaPointZ_prime_pow`), and the auxiliary
   curve $\omega = 2^{(n-1)/2}$ for odd $n$ (`card_hyperbolaPoint_omega`).
4. **Semiprime point exhaustion and subgroup generation**:
   For $N = p q$ with distinct primes $q < p$, $|\mathcal{B}_{pq}^+(\mathbb{Z})| = 5$ and
   $|\mathcal{B}_{pq}(\mathbb{Z})| = 18$ with $v_3(18) = 2$ (`card_hyperbolaPointPos_semiprime`,
   `card_hyperbolaPointZ_semiprime`, `padicValNat_three_card_hyperbolaPointZ_semiprime`).
   The five points $P_0, P_1, P_2, P_3, P_4$ (`pointP0`–`pointP4`) exhaust
   $\mathcal{B}_{pq}^+(\mathbb{Z})$ (`hyperbolaPointPos_semiprime_exhaustion`), their four-fold
   symmetries $(x, \pm y)$ and $(-x + 4N, \pm y)$ exhaust the $18$ points of
   $\mathcal{B}_{pq}(\mathbb{Z})$ (`hyperbolaPointZ_semiprime_exhaustion`), $P_1 + P_2 = P_3$ and
   $P_2 + P_3 = P_1 + 2 P_2 = P_4$ (`pointP1_add_pointP2`, `pointP2_add_pointP3`,
   `pointP1_add_two_nsmul_pointP2`), $\{P_1, P_2\}$ generates all of
   $\mathcal{B}_{pq}^+(\mathbb{Z})$ inside $\mathcal{B}_{pq}(\mathbb{Q})$
   (`pointPos_mem_closure_P1_P2`), and $\{O, P_1, P_2\}$ generates all of
   $\mathcal{B}_{pq}(\mathbb{Z})$ inside $\mathcal{B}_{pq}(\mathbb{Q})$
   (`pointZ_mem_closure_O_P1_P2`).

## Main declarations

- `HyperbolaPointQ`, `originPoint`, `identityPoint`, `addOfNeZero`, `hyperbolaMulEquiv`:
  rational hyperbola points, group operations, and multiplicative isomorphism with `ℚˣ`.
- `twoTorsionSubgroup`, `originPoint_add_originPoint`, `twoTorsionSubgroup_eq_zmultiples`,
  `natCard_twoTorsionSubgroup`, `mem_twoTorsionSubgroup_iff`,
  `mem_twoTorsionSubgroup_iff_two_nsmul`, `addOrderOf_ne_odd_prime`,
  `not_isAddCyclic_hyperbolaPointQ`: $2$-torsion subgroup and non-cyclicity.
- `HyperbolaPointZ`, `HyperbolaPointZ.toQ`, `HyperbolaPointPos`, `HyperbolaPointPos.toZ`,
  `HyperbolaPointPos.toQ`, `hyperbolaPointZEquivDivisorPairs`,
  `hyperbolaPointPosEquivDivisorPairs`: integral and positive-abscissa hyperbola points and
  divisor-pair bijections.
- `card_hyperbolaPointZ_eq_four_mul_sub_two`, `even_card_hyperbolaPointZ`,
  `card_hyperbolaPointPos_prime_pow`, `card_hyperbolaPointZ_prime_pow`,
  `card_hyperbolaPoint_omega`: general, prime-power, and $\omega$-curve cardinalities.
- `pointP0`, `pointP1`, `pointP2`, `pointP3`, `pointP4`, `card_hyperbolaPointPos_semiprime`,
  `card_hyperbolaPointZ_semiprime`, `padicValNat_three_card_hyperbolaPointZ_semiprime`,
  `hyperbolaPointPos_semiprime_exhaustion`, `hyperbolaPointZ_semiprime_exhaustion`,
  `hyperbolaPointZ_semiprime_list_exhaustion`, `pointP1_add_pointP2`, `pointP2_add_pointP3`,
  `pointP1_add_two_nsmul_pointP2`, `pointPos_mem_closure_P1_P2`, `pointZ_mem_closure_O_P1_P2`:
  semiprime enumeration, group relations, and subgroup generation.
- `lagrange_hyperbola_subgroup`, `cauchy_hyperbola_subgroup`, `finite_subgroup_card_dvd_two`,
  `not_exists_subgroup_card_odd`, `not_exists_subgroup_card_two_mul_add_one`,
  `not_exists_subgroup_card_prime_pow`, `not_exists_subgroup_card_nine`,
  `not_exists_subgroup_card_eighteen`, `erratum_hyperbolaZ_not_closed`,
  `erratum_origin_not_mem_closure_P0_P1_P2`:
  Lagrange/Cauchy bridges and Erratum 1 counterexamples.

## Source correspondence

- **Section 1 (Nomenclature, Subsection 1.1, Proposition 1)**:
  rational, integral, and $x \ge 4N$ point sets (`HyperbolaPointQ`, `HyperbolaPointZ`,
  `HyperbolaPointPos`), general cardinality identity (`card_hyperbolaPointZ_eq_four_mul_sub_two`),
  prime-power counts (`card_hyperbolaPointPos_prime_pow`, `card_hyperbolaPointZ_prime_pow`),
  $18$-point semiprime listing (`hyperbolaPointZ_semiprime_list_exhaustion`), non-cyclicity and
  order-$2$ subgroup $\langle O \rangle = \{O, \mathcal{O}\}$ (`twoTorsionSubgroup`,
  `not_isAddCyclic_hyperbolaPointQ`), and repaired generation by $\{O, P_1, P_2\}$
  (`pointZ_mem_closure_O_P1_P2`).
- **Subsection 1.2 (Lagrange, Cauchy, Lemma 1, Theorem 1, Remark) and Subsection 1.3**:
  bridges to Mathlib's Lagrange (`Subgroup.card_mul_index`) and Cauchy
  (`exists_prime_orderOf_dvd_card`) theorems, parity of $|\mathcal{B}_N(\mathbb{Z})|$
  (`even_card_hyperbolaPointZ`), semiprime counts and $3$-adic valuation
  (`card_hyperbolaPointPos_semiprime`, `card_hyperbolaPointZ_semiprime`,
  `padicValNat_three_card_hyperbolaPointZ_semiprime`), and $\omega = 2^{(n-1)/2}$ counts
  (`card_hyperbolaPoint_omega`).
- **Subsection 1.3 and Section 2 (Group Law)**:
  explicit addition law (`addOfNeZero`, `instAddCommGroupHyperbolaPointQ`), multiplicative
  isomorphism with $\mathbb{Q}^\times$ (`hyperbolaMulEquiv`), and relations
  $P_1 + P_2 = P_3$, $P_2 + P_3 = P_1 + 2 P_2 = P_4$ (`pointP1_add_pointP2`,
  `pointP2_add_pointP3`, `pointP1_add_two_nsmul_pointP2`).
-/

public section

namespace Papers.arxiv_2304_07474

/-! ### Rational Points and Abelian Group Law on $\mathcal{B}_N$ -/

/-- A rational point `(x, y)` on the affine hyperbola `y ^ 2 = x ^ 2 - 4 * N * x`. -/
@[ext]
structure HyperbolaPointQ (N : ℚ) where
  /-- Rational abscissa `x`. -/
  x : ℚ
  /-- Rational ordinate `y`. -/
  y : ℚ
  eq : y ^ 2 = x ^ 2 - 4 * N * x
  deriving DecidableEq

/-- The 2-torsion point `O = (0, 0)` on the hyperbola `y ^ 2 = x ^ 2 - 4 * N * x`. -/
@[expose]
def originPoint (N : ℚ) : HyperbolaPointQ N := ⟨0, 0, by ring⟩

@[simp] theorem originPoint_x (N : ℚ) : (originPoint N).x = 0 := rfl

@[simp] theorem originPoint_y (N : ℚ) : (originPoint N).y = 0 := rfl

/-- The group identity point `P₀ = (4 * N, 0)` on the hyperbola `y ^ 2 = x ^ 2 - 4 * N * x`. -/
@[expose]
def identityPoint (N : ℚ) : HyperbolaPointQ N := ⟨4 * N, 0, by ring⟩

@[simp] theorem identityPoint_x (N : ℚ) : (identityPoint N).x = 4 * N := rfl

@[simp] theorem identityPoint_y (N : ℚ) : (identityPoint N).y = 0 := rfl

instance instZeroHyperbolaPointQ (N : ℚ) : Zero (HyperbolaPointQ N) := ⟨identityPoint N⟩

@[simp] theorem zero_x (N : ℚ) : (0 : HyperbolaPointQ N).x = 4 * N := rfl

@[simp] theorem zero_y (N : ℚ) : (0 : HyperbolaPointQ N).y = 0 := rfl

/-- The zero element of `HyperbolaPointQ N` is `identityPoint N = (4 * N, 0)`. -/
theorem zero_eq_identityPoint (N : ℚ) : (0 : HyperbolaPointQ N) = identityPoint N := rfl

instance instNegHyperbolaPointQ (N : ℚ) : Neg (HyperbolaPointQ N) :=
  ⟨fun P => ⟨P.x, -P.y, by rw [neg_sq, P.eq]⟩⟩

@[simp] theorem neg_x (N : ℚ) (P : HyperbolaPointQ N) : (-P).x = P.x := rfl

@[simp] theorem neg_y (N : ℚ) (P : HyperbolaPointQ N) : (-P).y = -P.y := rfl

/-- Addition of two rational points on `HyperbolaPointQ N` for `N ≠ 0`. -/
@[expose]
def addOfNeZero {N : ℚ} (hN : N ≠ 0) (P Q : HyperbolaPointQ N) : HyperbolaPointQ N where
  x := ((P.x - 2 * N) * (Q.x - 2 * N) + P.y * Q.y) / (2 * N) + 2 * N
  y := (P.y * (Q.x - 2 * N) + Q.y * (P.x - 2 * N)) / (2 * N)
  eq := by
    have hP : (P.x - 2 * N) ^ 2 - P.y ^ 2 = 4 * N ^ 2 := by linear_combination -P.eq
    have hQ : (Q.x - 2 * N) ^ 2 - Q.y ^ 2 = 4 * N ^ 2 := by linear_combination -Q.eq
    have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN
    rw [eq_sub_iff_add_eq]
    field_simp
    linear_combination -((Q.x - 2 * N) ^ 2 - Q.y ^ 2) * hP - 4 * N ^ 2 * hQ

instance instAddHyperbolaPointQ (N : ℚ) [NeZero N] : Add (HyperbolaPointQ N) :=
  ⟨addOfNeZero (NeZero.ne N)⟩

@[simp]
theorem add_x (N : ℚ) [NeZero N] (P Q : HyperbolaPointQ N) :
    (P + Q).x = ((P.x - 2 * N) * (Q.x - 2 * N) + P.y * Q.y) / (2 * N) + 2 * N :=
  rfl

@[simp]
theorem add_y (N : ℚ) [NeZero N] (P Q : HyperbolaPointQ N) :
    (P + Q).y = (P.y * (Q.x - 2 * N) + Q.y * (P.x - 2 * N)) / (2 * N) :=
  rfl

instance instAddCommGroupHyperbolaPointQ (N : ℚ) [NeZero N] :
    AddCommGroup (HyperbolaPointQ N) where
  add := (· + ·)
  add_assoc P Q R := by
    have hN : N ≠ 0 := NeZero.ne N
    ext <;> simp <;> field_simp <;> ring
  zero := 0
  zero_add P := by
    have hN : N ≠ 0 := NeZero.ne N
    ext <;> simp <;> field_simp <;> ring
  add_zero P := by
    have hN : N ≠ 0 := NeZero.ne N
    ext <;> simp <;> field_simp <;> ring
  nsmul := nsmulRec
  neg := (-·)
  zsmul := zsmulRec
  neg_add_cancel P := by
    have hN : N ≠ 0 := NeZero.ne N
    have hP : (P.x - 2 * N) ^ 2 - P.y ^ 2 = 4 * N ^ 2 := by linear_combination -P.eq
    ext
    · simp only [add_x, neg_x, neg_y, zero_x]
      field_simp
      linear_combination hP
    · simp only [add_y, neg_x, neg_y, zero_y]
      field_simp
      ring
  add_comm P Q := by
    ext <;> simp <;> ring

/-- Explicit multiplicative group isomorphism between `Multiplicative (HyperbolaPointQ N)`
and `ℚˣ`, sending `(x, y)` to `(x - 2 * N + y) / (2 * N)` with inverse
`u ↦ (N * (u + u⁻¹) + 2 * N, N * (u - u⁻¹))`. -/
@[expose]
def hyperbolaMulEquiv (N : ℚ) [NeZero N] : Multiplicative (HyperbolaPointQ N) ≃* ℚˣ where
  toFun P := Units.mk0 ((P.toAdd.x - 2 * N + P.toAdd.y) / (2 * N)) (by
    intro h0
    have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne N)
    have hnum : P.toAdd.x - 2 * N + P.toAdd.y = 0 := (div_eq_zero_iff.mp h0).resolve_right h2N
    have hsq : (P.toAdd.x - 2 * N) ^ 2 - P.toAdd.y ^ 2 = 4 * N ^ 2 := by
      linear_combination -P.toAdd.eq
    have hzero : (2 * N) * (2 * N) = 0 := by
      linear_combination -hsq + (P.toAdd.x - 2 * N - P.toAdd.y) * hnum
    exact h2N (mul_self_eq_zero.mp hzero))
  invFun u := Multiplicative.ofAdd
    { x := N * ((u : ℚ) + (u : ℚ)⁻¹) + 2 * N
      y := N * ((u : ℚ) - (u : ℚ)⁻¹)
      eq := by
        have hu : (u : ℚ) ≠ 0 := u.ne_zero
        field_simp
        ring }
  left_inv P := by
    have hN : N ≠ 0 := NeZero.ne N
    let Q := P.toAdd
    have hQ : (Q.x - 2 * N) ^ 2 - Q.y ^ 2 = 4 * N ^ 2 := by linear_combination -Q.eq
    have hinv : ((Q.x - 2 * N + Q.y) / (2 * N))⁻¹ = (Q.x - 2 * N - Q.y) / (2 * N) := by
      rw [inv_div]
      have hne : Q.x - 2 * N + Q.y ≠ 0 := by
        intro h0
        have hzero : (2 * N) * (2 * N) = 0 := by
          linear_combination -hQ + (Q.x - 2 * N - Q.y) * h0
        exact mul_ne_zero two_ne_zero hN (mul_self_eq_zero.mp hzero)
      field_simp
      linear_combination -hQ
    apply Multiplicative.toAdd.injective
    ext
    · change N * (((Q.x - 2 * N + Q.y) / (2 * N)) +
        ((Q.x - 2 * N + Q.y) / (2 * N))⁻¹) + 2 * N = Q.x
      rw [hinv]; field_simp; ring
    · change N * (((Q.x - 2 * N + Q.y) / (2 * N)) -
        ((Q.x - 2 * N + Q.y) / (2 * N))⁻¹) = Q.y
      rw [hinv]; field_simp; ring
  right_inv u := by
    have hN : N ≠ 0 := NeZero.ne N
    have hu : (u : ℚ) ≠ 0 := u.ne_zero
    ext
    change (N * ((u : ℚ) + (u : ℚ)⁻¹) + 2 * N - 2 * N +
      N * ((u : ℚ) - (u : ℚ)⁻¹)) / (2 * N) = (u : ℚ)
    field_simp
    ring
  map_mul' P Q := by
    have hN : N ≠ 0 := NeZero.ne N
    ext
    change ((P.toAdd + Q.toAdd).x - 2 * N + (P.toAdd + Q.toAdd).y) / (2 * N) =
      ((P.toAdd.x - 2 * N + P.toAdd.y) / (2 * N)) *
        ((Q.toAdd.x - 2 * N + Q.toAdd.y) / (2 * N))
    simp only [add_x, add_y]
    field_simp
    ring

@[simp]
theorem hyperbolaMulEquiv_apply (N : ℚ) [NeZero N] (P : Multiplicative (HyperbolaPointQ N)) :
    ((hyperbolaMulEquiv N P : ℚˣ) : ℚ) = (P.toAdd.x - 2 * N + P.toAdd.y) / (2 * N) :=
  rfl

@[simp]
theorem hyperbolaMulEquiv_symm_x (N : ℚ) [NeZero N] (u : ℚˣ) :
    ((hyperbolaMulEquiv N).symm u).toAdd.x = N * ((u : ℚ) + (u : ℚ)⁻¹) + 2 * N :=
  rfl

@[simp]
theorem hyperbolaMulEquiv_symm_y (N : ℚ) [NeZero N] (u : ℚˣ) :
    ((hyperbolaMulEquiv N).symm u).toAdd.y = N * ((u : ℚ) - (u : ℚ)⁻¹) :=
  rfl

/-- Under `hyperbolaMulEquiv N`, `originPoint N = (0, 0)` maps to `-1 : ℚˣ`. -/
theorem hyperbolaMulEquiv_origin (N : ℚ) [NeZero N] :
    hyperbolaMulEquiv N (Multiplicative.ofAdd (originPoint N)) = -1 := by
  have hN : N ≠ 0 := NeZero.ne N
  ext
  simp only [hyperbolaMulEquiv_apply, toAdd_ofAdd, originPoint_x, originPoint_y,
    Units.val_neg, Units.val_one]
  field_simp
  ring

/-- For `N ≠ 0`, `originPoint N = (0, 0)` is distinct from the identity `0 = (4 * N, 0)`. -/
theorem originPoint_ne_zero (N : ℚ) [NeZero N] : originPoint N ≠ 0 := by
  intro h
  have hx := congrArg HyperbolaPointQ.x h
  simp only [originPoint_x, zero_x] at hx
  exact NeZero.ne N (by linarith)

/-! ### Subgroup of Order 2, Absence of Odd Prime Torsion, and Non-Cyclicity -/

/-- The 2-torsion subgroup `{P | 2 • P = 0}` of `HyperbolaPointQ N`. -/
def twoTorsionSubgroup (N : ℚ) [NeZero N] : AddSubgroup (HyperbolaPointQ N) where
  carrier := {P | 2 • P = 0}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    change 2 • (P + Q) = 0
    rw [nsmul_add, hP, hQ, add_zero]
  neg_mem' {P} hP := by
    change 2 • (-P) = 0
    rw [smul_neg, hP, neg_zero]

/-- Doubling `originPoint N = (0, 0)` yields the identity `0 = (4 * N, 0)`. -/
theorem originPoint_add_originPoint (N : ℚ) [NeZero N] :
    originPoint N + originPoint N = 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  ext
  · simp only [add_x, originPoint_x, originPoint_y, zero_x]
    field_simp
    ring
  · simp only [add_y, originPoint_x, originPoint_y, zero_y]
    field_simp
    ring

/-- Membership in `twoTorsionSubgroup N` is equivalent to `2 • P = 0`. -/
theorem mem_twoTorsionSubgroup_iff_two_nsmul (N : ℚ) [NeZero N] (P : HyperbolaPointQ N) :
    P ∈ twoTorsionSubgroup N ↔ 2 • P = 0 :=
  ⟨fun hP => hP, fun hP => hP⟩

/-- Every 2-torsion point on `HyperbolaPointQ N` is either `0 = (4 * N, 0)` or
`originPoint N = (0, 0)`. -/
theorem mem_twoTorsionSubgroup_iff (N : ℚ) [NeZero N] (P : HyperbolaPointQ N) :
    P ∈ twoTorsionSubgroup N ↔ P = 0 ∨ P = originPoint N := by
  rw [mem_twoTorsionSubgroup_iff_two_nsmul]
  constructor
  · intro h2P
    have hmul : (hyperbolaMulEquiv N (Multiplicative.ofAdd P)) ^ 2 = 1 := by
      rw [← map_pow, ← ofAdd_nsmul, h2P, ofAdd_zero, map_one]
    have hval : ((hyperbolaMulEquiv N (Multiplicative.ofAdd P) : ℚˣ) : ℚ) ^ 2 = 1 := by
      simpa using congrArg (fun x : ℚˣ => (x : ℚ)) hmul
    rcases sq_eq_one_iff.mp hval with h1 | hm1
    · left
      have hu : hyperbolaMulEquiv N (Multiplicative.ofAdd P) = 1 := Units.ext h1
      have hP' := (hyperbolaMulEquiv N).injective (hu.trans (map_one (hyperbolaMulEquiv N)).symm)
      exact Multiplicative.ofAdd.injective hP'
    · right
      have hu : hyperbolaMulEquiv N (Multiplicative.ofAdd P) = -1 := Units.ext hm1
      have hP' := (hyperbolaMulEquiv N).injective (hu.trans (hyperbolaMulEquiv_origin N).symm)
      exact Multiplicative.ofAdd.injective hP'
  · rintro (rfl | rfl)
    · simp
    · rw [two_nsmul, originPoint_add_originPoint]

/-- `twoTorsionSubgroup N` equals the cyclic subgroup generated by `originPoint N`. -/
theorem twoTorsionSubgroup_eq_zmultiples (N : ℚ) [NeZero N] :
    twoTorsionSubgroup N = AddSubgroup.zmultiples (originPoint N) := by
  ext P
  rw [mem_twoTorsionSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, zero_zsmul _⟩
    · exact ⟨1, one_zsmul _⟩
  · rintro ⟨k, rfl⟩
    rw [← mem_twoTorsionSubgroup_iff, mem_twoTorsionSubgroup_iff_two_nsmul]
    rw [smul_comm, two_nsmul, originPoint_add_originPoint, smul_zero]

/-- The 2-torsion subgroup of `HyperbolaPointQ N` has cardinality `2`. -/
theorem natCard_twoTorsionSubgroup (N : ℚ) [NeZero N] :
    Nat.card (twoTorsionSubgroup N) = 2 := by
  let e : twoTorsionSubgroup N ≃ Bool :=
    { toFun := fun P => decide (P.1 = originPoint N)
      invFun := fun b =>
        if b then ⟨originPoint N, (mem_twoTorsionSubgroup_iff N _).mpr (Or.inr rfl)⟩
        else ⟨0, (mem_twoTorsionSubgroup_iff N _).mpr (Or.inl rfl)⟩
      left_inv := fun P => by
        rcases P with ⟨P, hP⟩
        rcases (mem_twoTorsionSubgroup_iff N P).mp hP with rfl | rfl
        · simp [(originPoint_ne_zero N).symm]
        · simp
      right_inv := fun b => by
        cases b
        · simp [(originPoint_ne_zero N).symm]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- No element of `HyperbolaPointQ N` has odd prime order. -/
theorem addOrderOf_ne_odd_prime (N : ℚ) [NeZero N] :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ P : HyperbolaPointQ N, addOrderOf P ≠ p := by
  intro p hp hp2 P hord
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hpP : p • P = 0 := hord ▸ addOrderOf_nsmul_eq_zero P
  let u := hyperbolaMulEquiv N (Multiplicative.ofAdd P)
  have hu_pow : (u : ℚ) ^ p = 1 := by
    have h1 : u ^ p = 1 := by
      rw [← map_pow, ← ofAdd_nsmul, hpP, ofAdd_zero, map_one]
    simpa using congrArg (fun x : ℚˣ => (x : ℚ)) h1
  have hu1 : (u : ℚ) = 1 := by
    rcases lt_trichotomy (u : ℚ) 1 with hlt | heq | hgt
    · exfalso
      rcases le_or_gt 0 (u : ℚ) with h0 | h0
      · have hpow_lt : (u : ℚ) ^ p < (1 : ℚ) ^ p := pow_lt_pow_left₀ hlt h0 hp.ne_zero
        rw [one_pow] at hpow_lt
        linarith
      · obtain ⟨m, rfl⟩ := hp_odd
        rw [pow_add, pow_mul, pow_one] at hu_pow
        have hle : ((u : ℚ) ^ 2) ^ m * (u : ℚ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg (u : ℚ)) m) h0.le
        linarith
    · exact heq
    · exfalso
      have hpow_gt : (1 : ℚ) ^ p < (u : ℚ) ^ p := pow_lt_pow_left₀ hgt zero_le_one hp.ne_zero
      rw [one_pow] at hpow_gt
      linarith
  have hP0 : P = 0 := by
    have hu_unit : u = 1 := Units.ext hu1
    exact Multiplicative.ofAdd.injective
      ((hyperbolaMulEquiv N).injective (hu_unit.trans (map_one (hyperbolaMulEquiv N)).symm))
  rw [hP0, addOrderOf_zero] at hord
  exact hp.ne_one hord.symm

/-- `HyperbolaPointQ N` is not an additive cyclic group. -/
theorem not_isAddCyclic_hyperbolaPointQ (N : ℚ) [NeZero N] :
    ¬ IsAddCyclic (HyperbolaPointQ N) := by
  rintro ⟨G, hG⟩
  let g : ℚˣ := hyperbolaMulEquiv N (Multiplicative.ofAdd G)
  obtain ⟨k, hk⟩ := hG (originPoint N)
  dsimp only at hk
  have hgk : (g : ℚ) ^ k = -1 := by
    have h1 : g ^ k = -1 := by
      rw [← map_zpow, ← ofAdd_zsmul, hk, hyperbolaMulEquiv_origin]
    simpa using congrArg (fun x : ℚˣ => (x : ℚ)) h1
  have hk_ne : k ≠ 0 := by
    rintro rfl
    norm_num at hgk
  have habs : |(g : ℚ)| = 1 := by
    have hsq : |(g : ℚ)| ^ k.natAbs = 1 := by
      rcases Int.natAbs_eq k with hk_pos | hk_neg
      · have hpow : (g : ℚ) ^ k.natAbs = -1 := by
          have hk' : (g : ℚ) ^ k = (g : ℚ) ^ k.natAbs := by
            conv_lhs => rw [hk_pos, zpow_natCast]
          rwa [hk'] at hgk
        rw [← abs_pow, hpow, abs_neg, abs_one]
      · have hpow : (g : ℚ) ^ k.natAbs = -1 := by
          have hk' : (g : ℚ) ^ k = ((g : ℚ) ^ k.natAbs)⁻¹ := by
            conv_lhs => rw [hk_neg, zpow_neg, zpow_natCast]
          rw [hk', inv_eq_iff_eq_inv] at hgk
          simpa using hgk
        rw [← abs_pow, hpow, abs_neg, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (Int.natAbs_ne_zero.mpr hk_ne)).mp hsq
  let twoUnit : ℚˣ := Units.mk0 2 two_ne_zero
  let P2 : HyperbolaPointQ N := ((hyperbolaMulEquiv N).symm twoUnit).toAdd
  obtain ⟨n, hn⟩ := hG P2
  dsimp only at hn
  have hgn : (g : ℚ) ^ n = 2 := by
    have h1 : g ^ n = twoUnit := by
      rw [← map_zpow, ← ofAdd_zsmul, hn, ofAdd_toAdd, MulEquiv.apply_symm_apply]
    simpa [twoUnit] using congrArg (fun x : ℚˣ => (x : ℚ)) h1
  rcases abs_eq zero_le_one |>.mp habs with hg1 | hgm1
  · rw [hg1, one_zpow] at hgn
    norm_num at hgn
  · rw [hgm1] at hgn
    rcases Int.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, zpow_mul] at hgn
      norm_num at hgn
    · rw [zpow_add₀ (by norm_num), zpow_mul] at hgn
      norm_num at hgn

/-! ### Integral Points, Positive-Abscissa Points, and Divisor-Pair Bijections -/

/-- An integral point `(x, y)` on the hyperbola `y ^ 2 = x ^ 2 - 4 * N * x`. -/
@[ext]
structure HyperbolaPointZ (N : ℤ) where
  /-- Integer abscissa `x`. -/
  x : ℤ
  /-- Integer ordinate `y`. -/
  y : ℤ
  eq : y ^ 2 = x ^ 2 - 4 * N * x
  deriving DecidableEq

/-- Canonical embedding of an integral hyperbola point into `HyperbolaPointQ (N : ℚ)`. -/
@[expose]
def HyperbolaPointZ.toQ {N : ℤ} (P : HyperbolaPointZ N) : HyperbolaPointQ (N : ℚ) where
  x := P.x
  y := P.y
  eq := by exact_mod_cast P.eq

@[simp] theorem HyperbolaPointZ.toQ_x {N : ℤ} (P : HyperbolaPointZ N) : P.toQ.x = P.x := rfl

@[simp] theorem HyperbolaPointZ.toQ_y {N : ℤ} (P : HyperbolaPointZ N) : P.toQ.y = P.y := rfl

/-- The embedding `HyperbolaPointZ.toQ` is injective. -/
theorem HyperbolaPointZ.toQ_injective {N : ℤ} :
    Function.Injective (@HyperbolaPointZ.toQ N) := by
  intro P Q h
  ext
  · exact Int.cast_injective (congrArg HyperbolaPointQ.x h)
  · exact Int.cast_injective (congrArg HyperbolaPointQ.y h)

/-- An integral point `(x, y)` on `y ^ 2 = x ^ 2 - 4 * N * x` with `4 * N ≤ x` and `0 ≤ y`. -/
@[ext]
structure HyperbolaPointPos (N : ℕ) where
  /-- Positive-branch integer abscissa `x ≥ 4 * N`. -/
  x : ℤ
  /-- Nonnegative integer ordinate `y ≥ 0`. -/
  y : ℤ
  hx : 4 * (N : ℤ) ≤ x
  hy : 0 ≤ y
  eq : y ^ 2 = x ^ 2 - 4 * (N : ℤ) * x
  deriving DecidableEq

/-- Canonical embedding of `HyperbolaPointPos N` into `HyperbolaPointZ (N : ℤ)`. -/
@[expose]
def HyperbolaPointPos.toZ {N : ℕ} (P : HyperbolaPointPos N) : HyperbolaPointZ (N : ℤ) where
  x := P.x
  y := P.y
  eq := P.eq

@[simp]
theorem HyperbolaPointPos.toZ_x {N : ℕ} (P : HyperbolaPointPos N) : P.toZ.x = P.x :=
  rfl

@[simp]
theorem HyperbolaPointPos.toZ_y {N : ℕ} (P : HyperbolaPointPos N) : P.toZ.y = P.y :=
  rfl

/-- The embedding `HyperbolaPointPos.toZ` is injective. -/
theorem HyperbolaPointPos.toZ_injective {N : ℕ} :
    Function.Injective (@HyperbolaPointPos.toZ N) := by
  intro P Q h
  ext
  · exact congrArg HyperbolaPointZ.x h
  · exact congrArg HyperbolaPointZ.y h

/-- Canonical embedding of `HyperbolaPointPos N` into `HyperbolaPointQ (N : ℚ)`. -/
@[expose]
def HyperbolaPointPos.toQ {N : ℕ} (P : HyperbolaPointPos N) : HyperbolaPointQ (N : ℚ) :=
  P.toZ.toQ

@[simp]
theorem HyperbolaPointPos.toQ_x {N : ℕ} (P : HyperbolaPointPos N) : P.toQ.x = P.x :=
  rfl

@[simp]
theorem HyperbolaPointPos.toQ_y {N : ℕ} (P : HyperbolaPointPos N) : P.toQ.y = P.y :=
  rfl

/-- The embedding `HyperbolaPointPos.toQ` is injective. -/
theorem HyperbolaPointPos.toQ_injective {N : ℕ} :
    Function.Injective (@HyperbolaPointPos.toQ N) :=
  HyperbolaPointZ.toQ_injective.comp HyperbolaPointPos.toZ_injective

private lemma two_dvd_sub_and_add_of_hyperbola {N x y : ℤ} (h : y ^ 2 = x ^ 2 - 4 * N * x) :
    (2 : ℤ) ∣ (x - 2 * N - y) ∧ (2 : ℤ) ∣ (x - 2 * N + y) := by
  have hprod : (x - 2 * N - y) * (x - 2 * N + y) = 2 * (2 * N ^ 2) := by
    linear_combination -h
  have heven : Even ((x - 2 * N - y) * (x - 2 * N + y)) :=
    even_iff_two_dvd.mpr ⟨2 * N ^ 2, hprod⟩
  rcases Int.even_mul.mp heven with h1 | h2
  · rw [even_iff_two_dvd] at h1
    exact ⟨h1, by
      have hdiff : x - 2 * N + y = (x - 2 * N - y) + 2 * y := by ring
      rw [hdiff]
      exact dvd_add h1 ⟨y, rfl⟩⟩
  · rw [even_iff_two_dvd] at h2
    exact ⟨by
      have hdiff : x - 2 * N - y = (x - 2 * N + y) - 2 * y := by ring
      rw [hdiff]
      exact dvd_sub h2 ⟨y, rfl⟩, h2⟩

/-- Explicit bijection between integral points on `y ^ 2 = x ^ 2 - 4 * N * x` and integer
divisor pairs `(d₁, d₂)` with `d₁ * d₂ = N ^ 2`, given by
`d₁ = (x - 2 * N - y) / 2`, `d₂ = (x - 2 * N + y) / 2` and inverse
`x = d₁ + d₂ + 2 * N`, `y = d₂ - d₁`. -/
def hyperbolaPointZEquivDivisorPairs (N : ℕ) :
    HyperbolaPointZ N ≃ { d : ℤ × ℤ // d.1 * d.2 = (N : ℤ) ^ 2 } where
  toFun P :=
    ⟨((P.x - 2 * (N : ℤ) - P.y) / 2, (P.x - 2 * (N : ℤ) + P.y) / 2), by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_sub_and_add_of_hyperbola P.eq
      have hmul : (2 * a) * (2 * b) = 4 * (N : ℤ) ^ 2 := by
        rw [← ha, ← hb]
        linear_combination -P.eq
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      linarith⟩
  invFun d :=
    ⟨d.1.1 + d.1.2 + 2 * (N : ℤ), d.1.2 - d.1.1, by
      have hd : d.1.1 * d.1.2 = (N : ℤ) ^ 2 := d.2
      linear_combination -4 * hd⟩
  left_inv P := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_sub_and_add_of_hyperbola P.eq
    ext <;> dsimp only <;> rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)] <;> omega
  right_inv d := by
    ext <;> dsimp only <;> omega

private lemma pos_div_bounds {N : ℕ} (hN : 0 < N) (P : HyperbolaPointPos N) {a b : ℤ}
    (ha : P.x - 2 * (N : ℤ) - P.y = 2 * a) (hb : P.x - 2 * (N : ℤ) + P.y = 2 * b) :
    0 ≤ a ∧ 0 ≤ b ∧ (P.x - 2 * (N : ℤ) - P.y) / 2 = a ∧
      (P.x - 2 * (N : ℤ) + P.y) / 2 = b := by
  have hN_pos : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  have hx_pos : 0 < P.x - 2 * (N : ℤ) := by linarith [P.hx]
  have hy_sq : P.y ^ 2 < (P.x - 2 * (N : ℤ)) ^ 2 := by
    have h1 : (P.x - 2 * (N : ℤ)) ^ 2 - P.y ^ 2 = 4 * (N : ℤ) ^ 2 := by
      linear_combination -P.eq
    nlinarith
  have hy_lt : P.y < P.x - 2 * (N : ℤ) := by nlinarith [P.hy]
  exact ⟨by linarith, by linarith [P.hy],
    by rw [ha, Int.mul_ediv_cancel_left _ (by norm_num)],
    by rw [hb, Int.mul_ediv_cancel_left _ (by norm_num)]⟩

/-- Explicit bijection between positive-abscissa integral points `HyperbolaPointPos N` and
ordered natural divisor pairs `(d₁, d₂)` with `d₁ * d₂ = N ^ 2` and `d₁ ≤ d₂`. -/
def hyperbolaPointPosEquivDivisorPairs (N : ℕ) (hN : 0 < N) :
    HyperbolaPointPos N ≃ { d : ℕ × ℕ // d.1 * d.2 = N ^ 2 ∧ d.1 ≤ d.2 } where
  toFun P :=
    ⟨(Int.toNat ((P.x - 2 * (N : ℤ) - P.y) / 2),
      Int.toNat ((P.x - 2 * (N : ℤ) + P.y) / 2)), by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_sub_and_add_of_hyperbola P.eq
      obtain ⟨ha0, hb0, ha_div, hb_div⟩ := pos_div_bounds hN P ha hb
      rw [ha_div, hb_div]
      refine ⟨?_, Int.toNat_le_toNat (by linarith [P.hy])⟩
      have hmulZ : (Int.toNat a : ℤ) * (Int.toNat b : ℤ) = (N : ℤ) ^ 2 := by
        rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
        have hmul : (2 * a) * (2 * b) = 4 * (N : ℤ) ^ 2 := by
          rw [← ha, ← hb]
          linear_combination -P.eq
        linarith
      exact_mod_cast hmulZ⟩
  invFun d :=
    { x := (d.1.1 : ℤ) + (d.1.2 : ℤ) + 2 * (N : ℤ)
      y := (d.1.2 : ℤ) - (d.1.1 : ℤ)
      hx := by
        have hd : (d.1.1 : ℤ) * (d.1.2 : ℤ) = (N : ℤ) ^ 2 := by exact_mod_cast d.2.1
        have hsq : ((d.1.1 : ℤ) + (d.1.2 : ℤ)) ^ 2 ≥ (2 * (N : ℤ)) ^ 2 := by
          nlinarith [sq_nonneg ((d.1.2 : ℤ) - (d.1.1 : ℤ))]
        have hsum : 2 * (N : ℤ) ≤ (d.1.1 : ℤ) + (d.1.2 : ℤ) := by nlinarith
        linarith
      hy := by omega
      eq := by
        have hd : (d.1.1 : ℤ) * (d.1.2 : ℤ) = (N : ℤ) ^ 2 := by exact_mod_cast d.2.1
        linear_combination -4 * hd }
  left_inv P := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_sub_and_add_of_hyperbola P.eq
    obtain ⟨ha0, hb0, ha_div, hb_div⟩ := pos_div_bounds hN P ha hb
    ext <;> dsimp only <;>
      rw [ha_div, hb_div, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] <;> omega
  right_inv d := by
    rcases d with ⟨⟨a, b⟩, hab⟩
    ext <;> dsimp only
    · rw [show ((a : ℤ) + b + 2 * N - 2 * N - (b - a)) / 2 = a from by omega, Int.toNat_natCast]
    · rw [show ((a : ℤ) + b + 2 * N - 2 * N + (b - a)) / 2 = b from by omega, Int.toNat_natCast]

instance instFintypeHyperbolaPointPos (N : ℕ) [NeZero N] :
    Fintype (HyperbolaPointPos N) :=
  Fintype.ofEquiv ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 ≤ d.2))
    ((hyperbolaPointPosEquivDivisorPairs N (NeZero.pos N)).trans
      ({ toFun := fun d => ⟨d.1, Finset.mem_filter.mpr
            ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨d.2.1, Nat.ne_of_gt (sq_pos_of_pos (NeZero.pos N))⟩,
              d.2.2⟩⟩
         invFun := fun d => ⟨d.1, (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp d.2).1).1,
            (Finset.mem_filter.mp d.2).2⟩
         left_inv := fun ⟨_, _⟩ => rfl
         right_inv := fun ⟨_, _⟩ => rfl } :
        { d : ℕ × ℕ // d.1 * d.2 = N ^ 2 ∧ d.1 ≤ d.2 } ≃
          ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 ≤ d.2)))).symm

instance instFintypeHyperbolaPointZ (N : ℤ) [NeZero N] :
    Fintype (HyperbolaPointZ N) :=
  Fintype.ofEquiv (Int.divisorsAntidiag (N ^ 2))
    { toFun := fun d =>
        ⟨d.1.1 + d.1.2 + 2 * N, d.1.2 - d.1.1, by
          have hd : d.1.1 * d.1.2 = N ^ 2 := (Int.mem_divisorsAntidiag.mp d.2).1
          linear_combination -4 * hd⟩
      invFun := fun P =>
        ⟨((P.x - 2 * N - P.y) / 2, (P.x - 2 * N + P.y) / 2),
          Int.mem_divisorsAntidiag.mpr ⟨by
            obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_sub_and_add_of_hyperbola P.eq
            have hmul : (2 * a) * (2 * b) = 4 * N ^ 2 := by
              rw [← ha, ← hb]
              linear_combination -P.eq
            rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
              Int.mul_ediv_cancel_left _ (by norm_num)]
            linarith, pow_ne_zero 2 (NeZero.ne N)⟩⟩
      left_inv := fun d => by ext <;> dsimp only <;> omega
      right_inv := fun P => by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := two_dvd_sub_and_add_of_hyperbola P.eq
        ext <;> dsimp only <;> rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num)] <;> omega }

/-! ### General, Prime-Power, and Auxiliary-Curve Cardinalities -/

private lemma card_divisorsAntidiagonal_eq (n : ℕ) :
    (Nat.divisorsAntidiagonal n).card = (Nat.divisors n).card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

private lemma card_hyperbolaPointZ_eq_two_mul_divisors (N : ℕ) (hN : 0 < N)
    [inst : Fintype (HyperbolaPointZ (N : ℤ))] :
    Fintype.card (HyperbolaPointZ (N : ℤ)) = 2 * (Nat.divisors (N ^ 2)).card := by
  have hne : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN.ne'
  let inst0 : Fintype (HyperbolaPointZ (N : ℤ)) :=
    @instFintypeHyperbolaPointZ (N : ℤ) ⟨hne⟩
  rw [Subsingleton.elim inst inst0]
  have e1 := hyperbolaPointZEquivDivisorPairs N
  let e2 : { d : ℤ × ℤ // d.1 * d.2 = (N : ℤ) ^ 2 } ≃ Int.divisorsAntidiag ((N : ℤ) ^ 2) :=
    { toFun := fun d => ⟨d.1, Int.mem_divisorsAntidiag.mpr ⟨d.2, pow_ne_zero 2 hne⟩⟩
      invFun := fun d => ⟨d.1, (Int.mem_divisorsAntidiag.mp d.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [@Fintype.card_congr _ _ inst0 _ (e1.trans e2), Fintype.card_coe]
  have hcast : ((N : ℤ) ^ 2) = ((N ^ 2 : ℕ) : ℤ) := by norm_cast
  rw [hcast, Int.divisorsAntidiag_natCast, Finset.card_disjUnion,
    Finset.card_map, Finset.card_map, card_divisorsAntidiagonal_eq, two_mul]

private lemma card_hyperbolaPointZ_of_eq_natCast {M : ℤ} (N : ℕ) (hMN : M = (N : ℤ))
    (hN : 0 < N) [inst : Fintype (HyperbolaPointZ M)] :
    Fintype.card (HyperbolaPointZ M) = 2 * (Nat.divisors (N ^ 2)).card := by
  subst hMN
  exact card_hyperbolaPointZ_eq_two_mul_divisors N hN

private lemma finset_card_filter_disj {α : Type*} (s : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ s, p x → ¬ q x)
    (huniv : ∀ x ∈ s, p x ∨ q x) :
    (s.filter p).card + (s.filter q).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr hpq)]
  congr 1
  ext x
  by_cases hxs : x ∈ s
  · simp only [Finset.mem_union, Finset.mem_filter, hxs, true_and, iff_true]
    exact huniv x hxs
  · simp only [Finset.mem_union, Finset.mem_filter, hxs, false_and, or_self]

private lemma two_mul_card_hyperbolaPointPos_eq_divisors_add_one (N : ℕ) (hN : 0 < N)
    [inst : Fintype (HyperbolaPointPos N)] :
    2 * Fintype.card (HyperbolaPointPos N) = (Nat.divisors (N ^ 2)).card + 1 := by
  let inst0 : Fintype (HyperbolaPointPos N) :=
    @instFintypeHyperbolaPointPos N ⟨hN.ne'⟩
  rw [Subsingleton.elim inst inst0]
  let e := (hyperbolaPointPosEquivDivisorPairs N hN).trans
    ({ toFun := fun d => ⟨d.1, Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨d.2.1, Nat.ne_of_gt (sq_pos_of_pos hN)⟩, d.2.2⟩⟩
       invFun := fun d => ⟨d.1, (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp d.2).1).1,
          (Finset.mem_filter.mp d.2).2⟩
       left_inv := fun ⟨_, _⟩ => rfl
       right_inv := fun ⟨_, _⟩ => rfl } :
      { d : ℕ × ℕ // d.1 * d.2 = N ^ 2 ∧ d.1 ≤ d.2 } ≃
        ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 ≤ d.2)))
  rw [@Fintype.card_congr _ _ inst0 _ e, Fintype.card_coe]
  have hS_split := finset_card_filter_disj (Nat.divisorsAntidiagonal (N ^ 2))
    (fun d => d.1 ≤ d.2) (fun d => d.2 < d.1) (fun d _ h => by omega) (fun d _ => by omega)
  have hlt_split := finset_card_filter_disj
    ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 ≤ d.2))
    (fun d => d.1 < d.2) (fun d => d.1 = d.2) (fun d _ h => by omega)
    (fun d hd => by have := (Finset.mem_filter.mp hd).2; omega)
  have hlt_eq : ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 ≤ d.2)).filter
      (fun d => d.1 < d.2) = (Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 < d.2) := by
    ext d; by_cases hd : d ∈ Nat.divisorsAntidiagonal (N ^ 2) <;> simp [hd]; omega
  have heq_eq : ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 ≤ d.2)).filter
      (fun d => d.1 = d.2) = (Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 = d.2) := by
    ext d; by_cases hd : d ∈ Nat.divisorsAntidiagonal (N ^ 2) <;> simp [hd]; omega
  rw [hlt_eq, heq_eq] at hlt_split
  have hswap : ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.2 < d.1)).card =
      ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 < d.2)).card := by
    refine Finset.card_bij (fun d _ => (d.2, d.1))
      (fun d hd => by
        rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hd ⊢
        exact ⟨⟨by rw [mul_comm]; exact hd.1.1, hd.1.2⟩, hd.2⟩)
      (fun d1 _ d2 _ h => by ext <;> simp_all)
      (fun d hd => by
        rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hd
        exact ⟨(d.2, d.1), Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm]; exact hd.1.1, hd.1.2⟩, hd.2⟩,
          by ext <;> rfl⟩)
  have hdiag : (Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 = d.2) = {(N, N)} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hmul, _⟩, heq⟩
      have hsq : d.1 * d.1 = N * N := by rw [← heq] at hmul; simpa [sq] using hmul
      have hd1 : d.1 = N := by nlinarith
      ext <;> simp [hd1, ← heq]
    · rintro rfl
      exact ⟨⟨by ring, Nat.ne_of_gt (sq_pos_of_pos hN)⟩, rfl⟩
  have hdiag_card : ((Nat.divisorsAntidiagonal (N ^ 2)).filter (fun d => d.1 = d.2)).card = 1 := by
    rw [hdiag, Finset.card_singleton]
  rw [card_divisorsAntidiagonal_eq] at hS_split
  omega

/-- For any positive integer `N`, the number of integral points on `y ^ 2 = x ^ 2 - 4 * N * x`
equals `4 * Fintype.card (HyperbolaPointPos N) - 2`. -/
theorem card_hyperbolaPointZ_eq_four_mul_sub_two (N : ℕ) (hN : 0 < N)
    [Fintype (HyperbolaPointZ N)] [Fintype (HyperbolaPointPos N)] :
    Fintype.card (HyperbolaPointZ N) = 4 * Fintype.card (HyperbolaPointPos N) - 2 := by
  have hZ := card_hyperbolaPointZ_eq_two_mul_divisors N hN
  have hP := two_mul_card_hyperbolaPointPos_eq_divisors_add_one N hN
  omega

/-- For any positive integer `N`, the number of integral points on `y ^ 2 = x ^ 2 - 4 * N * x`
is even. -/
theorem even_card_hyperbolaPointZ (N : ℕ) (hN : 0 < N) [Fintype (HyperbolaPointZ N)] :
    Even (Fintype.card (HyperbolaPointZ N)) := by
  rw [card_hyperbolaPointZ_eq_two_mul_divisors N hN]
  exact even_two_mul _

/-- For a prime `p` and natural number `α`, the number of positive-abscissa integral points
on `y ^ 2 = x ^ 2 - 4 * p ^ α * x` is `α + 1`. -/
theorem card_hyperbolaPointPos_prime_pow (p α : ℕ) (hp : p.Prime)
    [Fintype (HyperbolaPointPos (p ^ α))] :
    Fintype.card (HyperbolaPointPos (p ^ α)) = α + 1 := by
  have hN : 0 < p ^ α := pow_pos hp.pos α
  have h2P := two_mul_card_hyperbolaPointPos_eq_divisors_add_one (p ^ α) hN
  have hdiv : (Nat.divisors ((p ^ α) ^ 2)).card = 2 * α + 1 := by
    rw [← pow_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    omega
  omega

/-- For a prime `p` and natural number `α`, the number of integral points on
`y ^ 2 = x ^ 2 - 4 * p ^ α * x` is `4 * α + 2`. -/
theorem card_hyperbolaPointZ_prime_pow (p α : ℕ) (hp : p.Prime)
    [Fintype (HyperbolaPointZ (p ^ α))] :
    Fintype.card (HyperbolaPointZ (p ^ α)) = 4 * α + 2 := by
  have hN : 0 < p ^ α := pow_pos hp.pos α
  have hZ := card_hyperbolaPointZ_of_eq_natCast (p ^ α) (Nat.cast_pow p α).symm hN
  rw [hZ, ← pow_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  omega

/-- For an odd natural number `n` and `ω = 2 ^ ((n - 1) / 2)`, the curve
`y ^ 2 = x ^ 2 - 4 * ω * x` has `(n + 1) / 2` positive-abscissa integral points and
`2 * n` integral points in total. -/
theorem card_hyperbolaPoint_omega (n : ℕ) (hn_odd : Odd n) :
    let ω := 2 ^ ((n - 1) / 2)
    Fintype.card (HyperbolaPointPos ω) = (n + 1) / 2 ∧
      Fintype.card (HyperbolaPointZ ω) = 2 * n := by
  obtain ⟨k, rfl⟩ := hn_odd
  intro ω
  have hpos : Fintype.card (HyperbolaPointPos ω) = (2 * k + 1 - 1) / 2 + 1 :=
    card_hyperbolaPointPos_prime_pow 2 ((2 * k + 1 - 1) / 2) Nat.prime_two
  have hZ : Fintype.card (HyperbolaPointZ ω) = 4 * ((2 * k + 1 - 1) / 2) + 2 := by
    have hZ' := card_hyperbolaPointZ_prime_pow 2 ((2 * k + 1 - 1) / 2) Nat.prime_two
    have hcongr : Fintype.card (HyperbolaPointZ ω) =
        Fintype.card (HyperbolaPointZ (((2 : ℕ) : ℤ) ^ ((2 * k + 1 - 1) / 2))) :=
      Fintype.card_congr
        { toFun := fun P => ⟨P.x, P.y, by simpa [ω] using P.eq⟩
          invFun := fun P => ⟨P.x, P.y, by simpa [ω] using P.eq⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcongr, hZ']
  rw [hpos, hZ]
  omega

/-! ### Semiprime Points, Exhaustion, Group Relations, and Closure -/

/-- The identity integral point `P₀ = (4 * N, 0)` in `HyperbolaPointPos N`. -/
@[expose]
def pointP0 (N : ℕ) : HyperbolaPointPos N where
  x := 4 * (N : ℤ)
  y := 0
  hx := le_rfl
  hy := le_rfl
  eq := by ring

/-- The semiprime point `P₁ = ((p + q) ^ 2, p ^ 2 - q ^ 2)` in `HyperbolaPointPos (p * q)`
for `q ≤ p`. -/
@[expose]
def pointP1 (p q : ℕ) (hqp : q ≤ p) : HyperbolaPointPos (p * q) where
  x := ((p : ℤ) + (q : ℤ)) ^ 2
  y := (p : ℤ) ^ 2 - (q : ℤ) ^ 2
  hx := by
    push_cast
    nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]
  hy := by
    have hqp' : (q : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr hqp
    nlinarith
  eq := by
    push_cast
    ring

/-- The semiprime point `P₂ = (p * (q + 1) ^ 2, p * (q ^ 2 - 1))` in `HyperbolaPointPos (p * q)`. -/
@[expose]
def pointP2 (p q : ℕ) [NeZero q] : HyperbolaPointPos (p * q) where
  x := (p : ℤ) * ((q : ℤ) + 1) ^ 2
  y := (p : ℤ) * ((q : ℤ) ^ 2 - 1)
  hx := by
    push_cast
    nlinarith [sq_nonneg ((q : ℤ) - 1)]
  hy := by
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr (NeZero.pos q)
    exact mul_nonneg (Int.natCast_nonneg p) (by nlinarith)
  eq := by
    push_cast
    ring

/-- The semiprime point `P₃ = (q * (p + 1) ^ 2, q * (p ^ 2 - 1))` in `HyperbolaPointPos (p * q)`. -/
@[expose]
def pointP3 (p q : ℕ) [NeZero p] : HyperbolaPointPos (p * q) where
  x := (q : ℤ) * ((p : ℤ) + 1) ^ 2
  y := (q : ℤ) * ((p : ℤ) ^ 2 - 1)
  hx := by
    push_cast
    nlinarith [sq_nonneg ((p : ℤ) - 1)]
  hy := by
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr (NeZero.pos p)
    exact mul_nonneg (Int.natCast_nonneg q) (by nlinarith)
  eq := by
    push_cast
    ring

/-- The point `P₄ = ((N + 1) ^ 2, N ^ 2 - 1)` in `HyperbolaPointPos N` for `N ≠ 0`. -/
@[expose]
def pointP4 (N : ℕ) [NeZero N] : HyperbolaPointPos N where
  x := ((N : ℤ) + 1) ^ 2
  y := (N : ℤ) ^ 2 - 1
  hx := by
    nlinarith [sq_nonneg ((N : ℤ) - 1)]
  hy := by
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr (NeZero.pos N)
    nlinarith
  eq := by ring

private lemma pointPos_eq_of_fst_eq {N : ℕ} (hN : 0 < N) {P Q : HyperbolaPointPos N}
    (hfst : (hyperbolaPointPosEquivDivisorPairs N hN P).1.1 =
      (hyperbolaPointPosEquivDivisorPairs N hN Q).1.1) : P = Q := by
  let dP := hyperbolaPointPosEquivDivisorPairs N hN P
  let dQ := hyperbolaPointPosEquivDivisorPairs N hN Q
  have hdP_pos : 0 < dP.1.1 := by
    rcases Nat.eq_zero_or_pos dP.1.1 with h0 | hpos
    · exfalso
      have hmul := dP.2.1
      rw [h0, zero_mul] at hmul
      exact (Nat.ne_of_gt (sq_pos_of_pos hN)) hmul.symm
    · exact hpos
  have hsnd : dP.1.2 = dQ.1.2 := by
    have hmul : dP.1.1 * dP.1.2 = dP.1.1 * dQ.1.2 := by
      rw [dP.2.1]
      conv_rhs => rw [hfst]
      exact dQ.2.1.symm
    exact Nat.mul_left_cancel hdP_pos hmul
  have hd_eq : dP = dQ := Subtype.ext (Prod.ext hfst hsnd)
  exact (hyperbolaPointPosEquivDivisorPairs N hN).injective hd_eq

/-- For distinct primes `q < p`, every positive-abscissa integral point on
`y ^ 2 = x ^ 2 - 4 * (p * q) * x` is one of `P₀, P₁, P₂, P₃, P₄`. -/
theorem hyperbolaPointPos_semiprime_exhaustion (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (P : HyperbolaPointPos (p * q)) :
    P = pointP0 (p * q) ∨ P = pointP1 p q hqp.le ∨ P = pointP2 p q ∨
      P = pointP3 p q ∨ P = pointP4 (p * q) := by
  have hN : 0 < p * q := mul_pos hp.pos hq.pos
  let d := hyperbolaPointPosEquivDivisorPairs (p * q) hN P
  have hd_mul : d.1.1 * d.1.2 = p ^ 2 * q ^ 2 := by
    simpa [mul_pow] using d.2.1
  have hd_le : d.1.1 ≤ d.1.2 := d.2.2
  have hd1_dvd : d.1.1 ∣ p ^ 2 * q ^ 2 := ⟨d.1.2, hd_mul.symm⟩
  obtain ⟨a, b, ha_dvd, hb_dvd, hab⟩ := Nat.dvd_mul.mp hd1_dvd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hb_dvd
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hdiv2 : ∀ {a : ℤ} {n : ℕ}, a = 2 * (n : ℤ) → (a / 2).toNat = n := by
    intro a n h
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast]
  have hfst_eq : ∀ Q : HyperbolaPointPos (p * q),
      (hyperbolaPointPosEquivDivisorPairs (p * q) hN Q).1.1 =
        Int.toNat ((Q.x - 2 * ((p * q : ℕ) : ℤ) - Q.y) / 2) :=
    fun _ => rfl
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    try simp only [pow_zero, pow_one, one_mul, mul_one] at hab
  · right; right; right; right
    exact pointPos_eq_of_fst_eq hN
      (by rw [← hab, hfst_eq]; simp only [pointP4, Nat.cast_mul]
          exact (hdiv2 (by push_cast; ring)).symm)
  · right; right; right; left
    exact pointPos_eq_of_fst_eq hN
      (by rw [← hab, hfst_eq]; simp only [pointP3, Nat.cast_mul]
          exact (hdiv2 (by ring)).symm)
  · right; left
    exact pointPos_eq_of_fst_eq hN
      (by rw [← hab, hfst_eq]; simp only [pointP1, Nat.cast_mul]
          exact (hdiv2 (by push_cast; ring)).symm)
  · right; right; left
    exact pointPos_eq_of_fst_eq hN
      (by rw [← hab, hfst_eq]; simp only [pointP2, Nat.cast_mul]
          exact (hdiv2 (by ring)).symm)
  · left
    exact pointPos_eq_of_fst_eq hN
      (by rw [← hab, hfst_eq]; simp only [pointP0, Nat.cast_mul]
          exact (hdiv2 (by push_cast; ring)).symm)
  · exfalso; have hd2 : d.1.2 = p := by nlinarith
    nlinarith
  · exfalso; have hd2 : d.1.2 = q ^ 2 := by nlinarith
    nlinarith
  · exfalso; have hd2 : d.1.2 = q := by nlinarith
    nlinarith
  · exfalso; have hd2 : d.1.2 = 1 := by nlinarith
    nlinarith

private lemma card_hyperbolaPointPos_semiprime_of_lt (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) [inst : Fintype (HyperbolaPointPos (p * q))] :
    Fintype.card (HyperbolaPointPos (p * q)) = 5 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hN : 0 < p * q := mul_pos hp.pos hq.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp_ne_sq : p ≠ q ^ 2 := by
    rintro rfl
    rw [sq] at hp
    exact Nat.not_prime_mul hq.ne_one hq.ne_one hp
  let f : HyperbolaPointPos (p * q) → ℕ :=
    fun P => (hyperbolaPointPosEquivDivisorPairs (p * q) hN P).1.1
  let pts : List (HyperbolaPointPos (p * q)) :=
    [pointP0 (p * q), pointP1 p q hqp.le, pointP2 p q, pointP3 p q, pointP4 (p * q)]
  have hdiv2 : ∀ {a : ℤ} {n : ℕ}, a = 2 * (n : ℤ) → (a / 2).toNat = n := by
    intro a n h
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_natCast]
  have hmap : pts.map f = [p * q, q ^ 2, p, q, 1] := by
    simp only [pts, f, hyperbolaPointPosEquivDivisorPairs, pointP0, pointP1, pointP2, pointP3,
      pointP4, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨hdiv2 (by push_cast; ring), hdiv2 (by push_cast; ring),
      hdiv2 (by push_cast; ring), hdiv2 (by push_cast; ring), hdiv2 (by push_cast; ring)⟩
  have hnodup_vals : ([p * q, q ^ 2, p, q, 1] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨by intro h; nlinarith, by intro h; nlinarith, by intro h; nlinarith,
        by intro h; nlinarith⟩,
      ⟨fun h => hp_ne_sq h.symm, by intro h; nlinarith, by intro h; nlinarith⟩,
      ⟨by intro h; nlinarith, by intro h; nlinarith⟩, by intro h; nlinarith⟩
  have hnodup : pts.Nodup := by
    rw [← hmap] at hnodup_vals
    exact hnodup_vals.of_map f
  have huniv : @Finset.univ (HyperbolaPointPos (p * q)) inst = pts.toFinset := by
    ext P
    simp only [Finset.mem_univ, List.mem_toFinset, pts, List.mem_cons, List.not_mem_nil,
      or_false, true_iff]
    exact hyperbolaPointPos_semiprime_exhaustion p q hp hq hqp P
  change (@Finset.univ (HyperbolaPointPos (p * q)) inst).card = 5
  rw [huniv, List.toFinset_card_of_nodup hnodup]
  rfl

private def hyperbolaPointPosCast {m n : ℕ} (h : m = n) :
    HyperbolaPointPos m ≃ HyperbolaPointPos n := by
  subst h
  exact Equiv.refl _

private def hyperbolaPointZCast {m n : ℤ} (h : m = n) :
    HyperbolaPointZ m ≃ HyperbolaPointZ n := by
  subst h
  exact Equiv.refl _

/-- For distinct primes `p ≠ q`, the number of positive-abscissa integral points on
`y ^ 2 = x ^ 2 - 4 * (p * q) * x` is `5`. -/
theorem card_hyperbolaPointPos_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [Fintype (HyperbolaPointPos (p * q))] :
    Fintype.card (HyperbolaPointPos (p * q)) = 5 := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have : NeZero (q * p) := ⟨(mul_pos hq.pos hp.pos).ne'⟩
    rw [Fintype.card_congr (hyperbolaPointPosCast (mul_comm p q))]
    exact card_hyperbolaPointPos_semiprime_of_lt q p hq hp hlt
  · exact card_hyperbolaPointPos_semiprime_of_lt p q hp hq hgt

/-- For distinct primes `p ≠ q`, the number of integral points on
`y ^ 2 = x ^ 2 - 4 * (p * q) * x` is `18`. -/
theorem card_hyperbolaPointZ_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [Fintype (HyperbolaPointZ (p * q))] :
    Fintype.card (HyperbolaPointZ (p * q)) = 18 := by
  have hN : 0 < p * q := mul_pos hp.pos hq.pos
  have : NeZero (p * q) := ⟨hN.ne'⟩
  have hpos := card_hyperbolaPointPos_semiprime p q hp hq hpq
  have hrel := card_hyperbolaPointZ_eq_four_mul_sub_two (p * q) hN
  have hZ : Fintype.card (HyperbolaPointZ (p * q)) =
      Fintype.card (HyperbolaPointZ ((p * q : ℕ) : ℤ)) :=
    Fintype.card_congr (hyperbolaPointZCast (Nat.cast_mul p q).symm)
  omega

/-- For distinct primes `p ≠ q`, the 3-adic valuation of the number of integral points on
`y ^ 2 = x ^ 2 - 4 * (p * q) * x` is `2`. -/
theorem padicValNat_three_card_hyperbolaPointZ_semiprime (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) [Fintype (HyperbolaPointZ (p * q))] :
    padicValNat 3 (Fintype.card (HyperbolaPointZ (p * q))) = 2 := by
  rw [card_hyperbolaPointZ_semiprime p q hp hq hpq, Nat.padicValNat_def,
    show (18 : ℕ) = 3 ^ 2 * 2 by rfl,
    multiplicity_base_pow_mul (by decide) (by decide) 2,
    multiplicity_eq_zero_of_not_dvd (by decide)]

/-- Every integral point `Q` on `y ^ 2 = x ^ 2 - 4 * N * x` is obtained from some
`P : HyperbolaPointPos N` via one of the four symmetries
`(x, y)`, `(x, -y)`, `(-x + 4 * N, y)`, or `(-x + 4 * N, -y)`. -/
theorem hyperbolaPointZ_eq_symmetry_of_pos (N : ℕ) (Q : HyperbolaPointZ N) :
    ∃ P : HyperbolaPointPos N,
      (Q.x = P.x ∧ Q.y = P.y) ∨
      (Q.x = P.x ∧ Q.y = -P.y) ∨
      (Q.x = -P.x + 4 * (N : ℤ) ∧ Q.y = P.y) ∨
      (Q.x = -P.x + 4 * (N : ℤ) ∧ Q.y = -P.y) := by
  have hx_dich : 4 * (N : ℤ) ≤ Q.x ∨ 4 * (N : ℤ) ≤ -Q.x + 4 * (N : ℤ) := by
    by_cases hx : 4 * (N : ℤ) ≤ Q.x
    · exact Or.inl hx
    · right
      have hx_lt : Q.x < 4 * (N : ℤ) := lt_of_not_ge hx
      have hQx_nonpos : Q.x ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : Q.x ^ 2 - 4 * (N : ℤ) * Q.x < 0 := by nlinarith
        linarith [Q.eq, sq_nonneg Q.y]
      omega
  rcases hx_dich with hx_ge | hx_refl
  · rcases le_total 0 Q.y with hy_pos | hy_neg
    · exact ⟨⟨Q.x, Q.y, hx_ge, hy_pos, Q.eq⟩, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨Q.x, -Q.y, hx_ge, by omega, by rw [neg_sq, Q.eq]⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      ring
  · rcases le_total 0 Q.y with hy_pos | hy_neg
    · refine ⟨⟨-Q.x + 4 * (N : ℤ), Q.y, hx_refl, hy_pos, by rw [Q.eq]; ring⟩,
        Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩))⟩
      ring
    · refine ⟨⟨-Q.x + 4 * (N : ℤ), -Q.y, hx_refl, by omega, by rw [neg_sq, Q.eq]; ring⟩,
        Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩ <;> ring

/-- For distinct primes `q < p`, every integral point `Q : HyperbolaPointZ (p * q)` is one of the
four symmetries `(P.x, ±P.y)`, `(-P.x + 4 * p * q, ±P.y)` of `P ∈ {P₀, P₁, P₂, P₃, P₄}`. -/
theorem hyperbolaPointZ_semiprime_exhaustion (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (Q : HyperbolaPointZ (p * q)) :
    ∃ P : HyperbolaPointPos (p * q),
      (P = pointP0 (p * q) ∨ P = pointP1 p q hqp.le ∨ P = pointP2 p q ∨
        P = pointP3 p q ∨ P = pointP4 (p * q)) ∧
      ((Q.x = P.x ∧ Q.y = P.y) ∨
       (Q.x = P.x ∧ Q.y = -P.y) ∨
       (Q.x = -P.x + 4 * ((p * q : ℕ) : ℤ) ∧ Q.y = P.y) ∨
       (Q.x = -P.x + 4 * ((p * q : ℕ) : ℤ) ∧ Q.y = -P.y)) := by
  obtain ⟨P, hsym⟩ := hyperbolaPointZ_eq_symmetry_of_pos (p * q) Q
  exact ⟨P, hyperbolaPointPos_semiprime_exhaustion p q hp hq hqp P, hsym⟩

private def symmQuad (a b n : ℤ) : List (ℤ × ℤ) :=
  [(a, b), (a, -b), (-a + 4 * n, b), (-a + 4 * n, -b)]

private lemma mem_symmQuad (a b n x' y' : ℤ)
    (hsym : (x' = a ∧ y' = b) ∨ (x' = a ∧ y' = -b) ∨
      (x' = -a + 4 * n ∧ y' = b) ∨ (x' = -a + 4 * n ∧ y' = -b)) :
    (x', y') ∈ symmQuad a b n := by
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [symmQuad]

/-- Explicit 18-point coordinate exhaustion of `HyperbolaPointZ (p * q)` for distinct primes
`q < p`, matching the 18 listed integral points of `y ^ 2 = x ^ 2 - 4 * n * x` (`n = p * q`). -/
theorem hyperbolaPointZ_semiprime_list_exhaustion (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (Q : HyperbolaPointZ (p * q)) :
    let n : ℤ := (p : ℤ) * (q : ℤ)
    (Q.x, Q.y) ∈ ([
      ((p : ℤ) * (q + 1) ^ 2, (p : ℤ) * (q ^ 2 - 1)),
      ((p : ℤ) * (q + 1) ^ 2, -(p : ℤ) * (q ^ 2 - 1)),
      (-(p : ℤ) * (q + 1) ^ 2 + 4 * n, (p : ℤ) * (q ^ 2 - 1)),
      (-(p : ℤ) * (q + 1) ^ 2 + 4 * n, -(p : ℤ) * (q ^ 2 - 1)),
      (4 * n, 0),
      (0, 0),
      ((q : ℤ) * (p + 1) ^ 2, (q : ℤ) * (p ^ 2 - 1)),
      ((q : ℤ) * (p + 1) ^ 2, -(q : ℤ) * (p ^ 2 - 1)),
      (-(q : ℤ) * (p + 1) ^ 2 + 4 * n, (q : ℤ) * (p ^ 2 - 1)),
      (-(q : ℤ) * (p + 1) ^ 2 + 4 * n, -(q : ℤ) * (p ^ 2 - 1)),
      (((p : ℤ) + q) ^ 2, (p : ℤ) ^ 2 - q ^ 2),
      (((p : ℤ) + q) ^ 2, -(p : ℤ) ^ 2 + q ^ 2),
      (-((p : ℤ) + q) ^ 2 + 4 * n, (p : ℤ) ^ 2 - q ^ 2),
      (-((p : ℤ) + q) ^ 2 + 4 * n, -(p : ℤ) ^ 2 + q ^ 2),
      ((n + 1) ^ 2, n ^ 2 - 1),
      ((n + 1) ^ 2, -n ^ 2 + 1),
      (-(n + 1) ^ 2 + 4 * n, n ^ 2 - 1),
      (-(n + 1) ^ 2 + 4 * n, -n ^ 2 + 1)
    ] : List (ℤ × ℤ)) := by
  intro n
  obtain ⟨P, hP_cases, hsym⟩ := hyperbolaPointZ_semiprime_exhaustion p q hp hq hqp Q
  have hsym' : (Q.x = P.x ∧ Q.y = P.y) ∨ (Q.x = P.x ∧ Q.y = -P.y) ∨
      (Q.x = -P.x + 4 * n ∧ Q.y = P.y) ∨ (Q.x = -P.x + 4 * n ∧ Q.y = -P.y) := by
    simpa [n, Nat.cast_mul] using hsym
  have hquad := mem_symmQuad P.x P.y n Q.x Q.y hsym'
  suffices hmem : (Q.x, Q.y) ∈
      symmQuad ((p : ℤ) * (q + 1) ^ 2) ((p : ℤ) * (q ^ 2 - 1)) n ++
      [(4 * n, 0), (0, 0)] ++
      symmQuad ((q : ℤ) * (p + 1) ^ 2) ((q : ℤ) * (p ^ 2 - 1)) n ++
      symmQuad (((p : ℤ) + q) ^ 2) ((p : ℤ) ^ 2 - q ^ 2) n ++
      symmQuad ((n + 1) ^ 2) (n ^ 2 - 1) n by
    convert hmem using 2
    simp only [symmQuad, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq]
    repeat' constructor
    all_goals ring
  simp only [List.mem_append]
  rcases hP_cases with rfl | rfl | rfl | rfl | rfl
  · left; left; left; right
    simp only [pointP0, Nat.cast_mul, symmQuad, List.mem_cons, List.not_mem_nil,
      or_false] at hquad
    rcases hquad with h | h | h | h <;> rw [h] <;> simp [n]
  · left; right
    exact hquad
  · left; left; left; left
    exact hquad
  · left; left; right
    exact hquad
  · right
    simpa [pointP4, n, Nat.cast_mul] using hquad

/-- In `HyperbolaPointQ (p * q)`, `P₁ + P₂ = P₃`. -/
theorem pointP1_add_pointP2 (p q : ℕ) [NeZero p] [NeZero q] (hqp : q ≤ p) :
    (pointP1 p q hqp).toQ + (pointP2 p q).toQ = (pointP3 p q).toQ := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext <;> (simp [pointP1, pointP2, pointP3]; field_simp; ring)

/-- In `HyperbolaPointQ (p * q)`, `P₂ + P₃ = P₄`. -/
theorem pointP2_add_pointP3 (p q : ℕ) [NeZero p] [NeZero q] :
    (pointP2 p q).toQ + (pointP3 p q).toQ = (pointP4 (p * q)).toQ := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext <;> (simp [pointP2, pointP3, pointP4]; field_simp; ring)

/-- In `HyperbolaPointQ (p * q)`, `P₁ + 2 • P₂ = P₄`. -/
theorem pointP1_add_two_nsmul_pointP2 (p q : ℕ) [NeZero p] [NeZero q] (hqp : q ≤ p) :
    (pointP1 p q hqp).toQ + 2 • (pointP2 p q).toQ = (pointP4 (p * q)).toQ := by
  rw [two_nsmul, ← add_assoc, pointP1_add_pointP2 p q hqp, add_comm, pointP2_add_pointP3 p q]

/-- For distinct primes `q < p`, every positive-abscissa integral point
`P : HyperbolaPointPos (p * q)` lies in the subgroup of `HyperbolaPointQ (p * q)` generated by
`{P₁, P₂}`. -/
theorem pointPos_mem_closure_P1_P2 (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (P : HyperbolaPointPos (p * q)) :
    P.toQ ∈ AddSubgroup.closure {(pointP1 p q hqp.le).toQ, (pointP2 p q).toQ} := by
  have hP1 : (pointP1 p q hqp.le).toQ ∈
      AddSubgroup.closure {(pointP1 p q hqp.le).toQ, (pointP2 p q).toQ} :=
    AddSubgroup.subset_closure (by simp)
  have hP2 : (pointP2 p q).toQ ∈
      AddSubgroup.closure {(pointP1 p q hqp.le).toQ, (pointP2 p q).toQ} :=
    AddSubgroup.subset_closure (by simp)
  rcases hyperbolaPointPos_semiprime_exhaustion p q hp hq hqp P with
    rfl | rfl | rfl | rfl | rfl
  · have hP0 : (pointP0 (p * q)).toQ = 0 := by
      ext <;> simp [pointP0]
    rw [hP0]
    exact AddSubgroup.zero_mem _
  · exact hP1
  · exact hP2
  · rw [← pointP1_add_pointP2 p q hqp.le]
    exact AddSubgroup.add_mem _ hP1 hP2
  · rw [← pointP1_add_two_nsmul_pointP2 p q hqp.le]
    exact AddSubgroup.add_mem _ hP1 (AddSubgroup.nsmul_mem _ hP2 2)

private lemma symmetry_toQ_mem_closure {N : ℕ} [NeZero N] (S : Set (HyperbolaPointQ (N : ℚ)))
    (hO : originPoint (N : ℚ) ∈ AddSubgroup.closure S) {P : HyperbolaPointPos N}
    (hP : P.toQ ∈ AddSubgroup.closure S) {Q : HyperbolaPointZ (N : ℤ)}
    (hsym : (Q.x = P.x ∧ Q.y = P.y) ∨ (Q.x = P.x ∧ Q.y = -P.y) ∨
      (Q.x = -P.x + 4 * (N : ℤ) ∧ Q.y = P.y) ∨
      (Q.x = -P.x + 4 * (N : ℤ) ∧ Q.y = -P.y)) :
    (⟨Q.x, Q.y, by exact_mod_cast Q.eq⟩ : HyperbolaPointQ (N : ℚ)) ∈ AddSubgroup.closure S := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hQ : (⟨Q.x, Q.y, by exact_mod_cast Q.eq⟩ : HyperbolaPointQ (N : ℚ)) = P.toQ := by
      ext <;> simp [hx, hy]
    rwa [hQ]
  · have hQ : (⟨Q.x, Q.y, by exact_mod_cast Q.eq⟩ : HyperbolaPointQ (N : ℚ)) = -P.toQ := by
      ext <;> simp [hx, hy]
    rw [hQ]
    exact AddSubgroup.neg_mem _ hP
  · have hQ : (⟨Q.x, Q.y, by exact_mod_cast Q.eq⟩ : HyperbolaPointQ (N : ℚ)) =
        originPoint (N : ℚ) - P.toQ := by
      refine HyperbolaPointQ.ext ?_ ?_
      · simp only [sub_eq_add_neg, add_x, neg_x, neg_y, originPoint_x, originPoint_y,
          HyperbolaPointPos.toQ_x, HyperbolaPointPos.toQ_y]
        rw [hx]; field_simp; push_cast; ring
      · simp only [sub_eq_add_neg, add_y, neg_x, neg_y, originPoint_x, originPoint_y,
          HyperbolaPointPos.toQ_x, HyperbolaPointPos.toQ_y]
        rw [hy]; field_simp; ring
    rw [hQ]; exact AddSubgroup.sub_mem _ hO hP
  · have hQ : (⟨Q.x, Q.y, by exact_mod_cast Q.eq⟩ : HyperbolaPointQ (N : ℚ)) =
        originPoint (N : ℚ) + P.toQ := by
      refine HyperbolaPointQ.ext ?_ ?_
      · simp only [add_x, originPoint_x, originPoint_y,
          HyperbolaPointPos.toQ_x, HyperbolaPointPos.toQ_y]
        rw [hx]; field_simp; push_cast; ring
      · simp only [add_y, originPoint_x, originPoint_y,
          HyperbolaPointPos.toQ_x, HyperbolaPointPos.toQ_y]
        rw [hy]; field_simp; push_cast; ring
    rw [hQ]; exact AddSubgroup.add_mem _ hO hP

/-- For distinct primes `q < p`, every integral point `Q : HyperbolaPointZ (p * q)` lies in the
subgroup of `HyperbolaPointQ (p * q)` generated by `{O, P₁, P₂}`. -/
theorem pointZ_mem_closure_O_P1_P2 (p q : ℕ) [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (Q : HyperbolaPointZ (p * q)) :
    Q.toQ ∈ AddSubgroup.closure
      {originPoint ((p * q : ℕ) : ℚ), (pointP1 p q hqp.le).toQ, (pointP2 p q).toQ} := by
  set S : Set (HyperbolaPointQ ((p * q : ℕ) : ℚ)) :=
    {originPoint ((p * q : ℕ) : ℚ), (pointP1 p q hqp.le).toQ, (pointP2 p q).toQ}
  have hO : originPoint ((p * q : ℕ) : ℚ) ∈ AddSubgroup.closure S :=
    AddSubgroup.subset_closure (by simp [S])
  obtain ⟨P, hsym⟩ := hyperbolaPointZ_eq_symmetry_of_pos (p * q) Q
  have hP_sub : AddSubgroup.closure {(pointP1 p q hqp.le).toQ, (pointP2 p q).toQ} ≤
      AddSubgroup.closure S := by
    apply AddSubgroup.closure_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact symmetry_toQ_mem_closure S hO (hP_sub (pointPos_mem_closure_P1_P2 p q hp hq hqp P)) hsym

/-! ### Lagrange and Cauchy Bridges and Erratum 1 Counterexamples -/

/-- Lagrange's theorem bridge for subgroups of `Multiplicative (HyperbolaPointQ N)`:
the product of a subgroup's cardinality and its index equals the ambient subgroup's
cardinality, and `Nat.card K ∣ Nat.card H`. -/
theorem lagrange_hyperbola_subgroup (N : ℚ) [NeZero N]
    (H : Subgroup (Multiplicative (HyperbolaPointQ N))) (K : Subgroup H) :
    Nat.card K * K.index = Nat.card H ∧ Nat.card K ∣ Nat.card H :=
  ⟨Subgroup.card_mul_index K, ⟨K.index, (Subgroup.card_mul_index K).symm⟩⟩

/-- Cauchy's theorem bridge for finite subgroups of `Multiplicative (HyperbolaPointQ N)`:
any prime `p` dividing `Fintype.card H` yields an element of order `p` in `H`, and hence `p = 2`. -/
theorem cauchy_hyperbola_subgroup (N : ℚ) [NeZero N]
    (H : Subgroup (Multiplicative (HyperbolaPointQ N))) [Fintype H]
    (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Fintype.card H) :
    (∃ x : H, orderOf x = p) ∧ p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
  refine ⟨⟨x, hx⟩, ?_⟩
  by_contra hp2
  have hord : addOrderOf x.1.toAdd = p :=
    ((Subgroup.orderOf_coe x).symm.trans (orderOf_ofAdd_eq_addOrderOf x.1.toAdd)).symm.trans hx
  exact addOrderOf_ne_odd_prime N p hp hp2 x.1.toAdd hord

/-- Every finite additive subgroup `H` of `HyperbolaPointQ N` is contained in
`twoTorsionSubgroup N` and has cardinality dividing `2`. -/
theorem finite_subgroup_card_dvd_two (N : ℚ) [NeZero N]
    (H : AddSubgroup (HyperbolaPointQ N)) [Fintype H] :
    H ≤ twoTorsionSubgroup N ∧ Fintype.card H ∣ 2 := by
  have hle : H ≤ twoTorsionSubgroup N := by
    intro P hP
    rw [mem_twoTorsionSubgroup_iff_two_nsmul]
    obtain ⟨n, hn_pos, hn_smul⟩ :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (⟨P, hP⟩ : H))
    have hnP : n • P = 0 := congrArg Subtype.val hn_smul
    have hfin : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, hnP⟩
    have hpos : 0 < addOrderOf P := hfin.addOrderOf_pos
    let u := hyperbolaMulEquiv N (Multiplicative.ofAdd P)
    have hu_pow : (u : ℚ) ^ addOrderOf P = 1 := by
      have h1 : u ^ addOrderOf P = 1 := by
        rw [← map_pow, ← ofAdd_nsmul, addOrderOf_nsmul_eq_zero, ofAdd_zero, map_one]
      simpa using congrArg (fun x : ℚˣ => (x : ℚ)) h1
    have habs : |(u : ℚ)| = 1 := by
      have h1 : |(u : ℚ)| ^ addOrderOf P = 1 := by
        rw [← abs_pow, hu_pow, abs_one]
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hpos.ne').mp h1
    have hu_sq : u ^ 2 = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [← sq_abs, habs, one_pow]
    have h2 : Multiplicative.ofAdd (2 • P) = 1 := by
      apply (hyperbolaMulEquiv N).injective
      rw [ofAdd_nsmul, map_pow, hu_sq, map_one]
    exact Multiplicative.ofAdd.injective h2
  refine ⟨hle, ?_⟩
  let f : H →+ twoTorsionSubgroup N :=
    { toFun := fun P => ⟨P.1, hle P.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf_inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : twoTorsionSubgroup N => (z : HyperbolaPointQ N)) h)
  have hfin_two : Finite (twoTorsionSubgroup N) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_twoTorsionSubgroup]; omega)
  let _ : Fintype (twoTorsionSubgroup N) := Fintype.ofFinite (twoTorsionSubgroup N)
  have hcard_two : Fintype.card (twoTorsionSubgroup N) = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_twoTorsionSubgroup]
  have hdvd := AddSubgroup.card_dvd_of_injective f hf_inj
  simpa [Nat.card_eq_fintype_card, hcard_two] using hdvd

private lemma not_exists_subgroup_card_of_not_dvd_two (N : ℚ) [NeZero N] {m : ℕ}
    (hm_pos : 0 < m) (hm_ndvd : ¬ m ∣ 2) :
    ¬ ∃ H : AddSubgroup (HyperbolaPointQ N), Nat.card H = m := by
  rintro ⟨H, hcard⟩
  have hfin : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  have hdvd : Fintype.card H ∣ 2 := (finite_subgroup_card_dvd_two N H).2
  rw [← Nat.card_eq_fintype_card, hcard] at hdvd
  exact hm_ndvd hdvd

/-- No finite additive subgroup of `HyperbolaPointQ N` has odd cardinality `m > 1` (refuting
subgroups of odd prime order `2 * α + 1` in Lemma `lem1`, order `3` or `9` in Theorem 1(a)/(c),
and odd prime orders `p, q` on `B_ω` in the Remark and Subsection 1.3). -/
theorem not_exists_subgroup_card_odd (N : ℚ) [NeZero N] {m : ℕ} (hm_odd : Odd m) (hm1 : 1 < m) :
    ¬ ∃ H : AddSubgroup (HyperbolaPointQ N), Nat.card H = m :=
  not_exists_subgroup_card_of_not_dvd_two N (by omega) fun hdvd => by
    rcases hm_odd with ⟨k, rfl⟩
    have := Nat.le_of_dvd (by decide) hdvd
    omega

/-- For any `α ≥ 1`, no additive subgroup of `HyperbolaPointQ N` has cardinality `2 * α + 1`. -/
theorem not_exists_subgroup_card_two_mul_add_one (N : ℚ) [NeZero N] (α : ℕ) (hα : 0 < α) :
    ¬ ∃ H : AddSubgroup (HyperbolaPointQ N), Nat.card H = 2 * α + 1 :=
  not_exists_subgroup_card_odd N ⟨α, rfl⟩ (by omega)

/-- For any `α ≥ 1`, no additive subgroup of `HyperbolaPointQ N` has cardinality `4 * α + 2`. -/
theorem not_exists_subgroup_card_prime_pow (N : ℚ) [NeZero N] (α : ℕ) (hα : 0 < α) :
    ¬ ∃ H : AddSubgroup (HyperbolaPointQ N), Nat.card H = 4 * α + 2 :=
  not_exists_subgroup_card_of_not_dvd_two N (by omega) fun h =>
    by have := Nat.le_of_dvd (by decide) h; omega

/-- No additive subgroup of `HyperbolaPointQ N` has cardinality `9` (3-Sylow order). -/
theorem not_exists_subgroup_card_nine (N : ℚ) [NeZero N] :
    ¬ ∃ H : AddSubgroup (HyperbolaPointQ N), Nat.card H = 9 :=
  not_exists_subgroup_card_odd N (by decide) (by decide)

/-- No additive subgroup of `HyperbolaPointQ N` has cardinality `18`. -/
theorem not_exists_subgroup_card_eighteen (N : ℚ) [NeZero N] :
    ¬ ∃ H : AddSubgroup (HyperbolaPointQ N), Nat.card H = 18 :=
  not_exists_subgroup_card_prime_pow N 4 (by decide)

/-- Counterexample to closure of integral points under the hyperbola group law: for
`N = 15 = 5 * 3`, `P₁ = (64, 16) ∈ HyperbolaPointPos 15` satisfies
`(P₁ + P₁).x = 1156 / 15 ∉ Set.range Int.cast`. -/
theorem erratum_hyperbolaZ_not_closed :
    let P1 := (pointP1 5 3 (by decide)).toQ
    (P1 + P1).x = 1156 / 15 ∧ (P1 + P1).x ∉ Set.range (Int.cast : ℤ → ℚ) := by
  intro P1
  have hx : (P1 + P1).x = 1156 / 15 := by simp [P1, pointP1]; norm_num
  refine ⟨hx, fun ⟨k, hk⟩ => ?_⟩
  rw [hx] at hk
  have hmulZ : k * 15 = 1156 := by exact_mod_cast (show (k : ℚ) * 15 = 1156 by rw [hk]; norm_num)
  omega

/-- Counterexample showing `originPoint (5 * 3) = (0, 0)` does not belong to
`AddSubgroup.closure {P₀, P₁, P₂}` for `N = 15 = 5 * 3`. -/
theorem erratum_origin_not_mem_closure_P0_P1_P2 :
    originPoint (((5 * 3 : ℕ) : ℚ)) ∉
      AddSubgroup.closure
        {(pointP0 15).toQ, (pointP1 5 3 (by decide)).toQ, (pointP2 5 3).toQ} := by
  intro hmem
  set N : ℚ := ((5 * 3 : ℕ) : ℚ)
  have hpos : ∀ Q ∈ AddSubgroup.closure
      {(pointP0 15).toQ, (pointP1 5 3 (by decide)).toQ, (pointP2 5 3).toQ},
      (0 : ℚ) < (hyperbolaMulEquiv N (Multiplicative.ofAdd Q) : ℚ) := by
    intro Q hQ
    induction hQ using AddSubgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> (simp [N, pointP0, pointP1, pointP2]; norm_num)
    | zero => simp
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, Units.val_mul]; exact mul_pos hx hy
    | neg x _ hx => rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.mpr hx
  have hO := hpos (originPoint N) hmem
  rw [hyperbolaMulEquiv_origin N] at hO; norm_num at hO

end Papers.arxiv_2304_07474
