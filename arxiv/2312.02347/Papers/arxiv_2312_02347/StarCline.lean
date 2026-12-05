module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Cui, Peter Danchev, Yuedi Zeng, "Some
   New Results on Pseudo n-Strong Drazin Inverses in Rings", arXiv:2312.02347,
   https://arxiv.org/abs/2312.02347, DOI: https://doi.org/10.1142/s0219498826502725. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2312_02347.PseudoPolarBridge

/-!
# Star-Projection Characterization and Cline's Formula for $pns$-Drazin Inverses

This module formalizes the first half of Section 3 of Jian Cui, Peter Danchev, and Yuedi Zeng's
*Some New Results on Pseudo $n$-Strong Drazin Inverses in Rings* (`arXiv:2312.02347v1`,
*J. Algebra Appl.*, 2025), strictly inside `namespace Papers.arxiv_2312_02347` and proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_02347.isStarPnsDrazinInvertible_iff_exists_isStarProjection`,
  `Papers.arxiv_2312_02347.isStarPnsDrazinInverseOf_ringInverse_mul_pow_mul`,
  `Papers.arxiv_2312_02347.starPnsDrazinInverse_eq_ringInverse_mul_pow_mul`,
  `Papers.arxiv_2312_02347.IsStarPnsDrazinInvertible.starPnsDrazinInverse_eq_ringInverse_mul`:
  star-projection characterization of $pns$-$*$-Drazin invertibility and explicit inverse formula
  $(1 + a^n - p)^{-1} a^{n - 1} p$.
* `Papers.arxiv_2312_02347.isStarPnsDrazinInvertible_of_mem_sqrtJacobson`,
  `Papers.arxiv_2312_02347.starPnsDrazinInverse_of_mem_sqrtJacobson`,
  `Papers.arxiv_2312_02347.isStarPnsDrazinInvertible_of_isNilpotent`,
  `Papers.arxiv_2312_02347.isStarPnsDrazinInvertible_of_mem_jacobson`,
  `Papers.arxiv_2312_02347.IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection`:
  radical, nilpotent, Jacobson-radical, and idempotent criteria for $pns$-$*$-Drazin
  invertibility.
* `Papers.arxiv_2312_02347.cline_isPnsDrazinInvertible_iff`,
  `Papers.arxiv_2312_02347.cline_pnsDrazinInverse_left`,
  `Papers.arxiv_2312_02347.cline_pnsDrazinInverse_right`: Mosić's generalized Cline formula for
  $pns$-Drazin inverses under $a b a = a c a$.
* `Papers.arxiv_2312_02347.clineFailureMatrixA`,
  `Papers.arxiv_2312_02347.clineFailureMatrixB`,
  `Papers.arxiv_2312_02347.clineFailure_example_transpose`,
  `Papers.arxiv_2312_02347.clineFailure_example_trivialStar`: $2 \times 2$ matrix counterexample
  over any nontrivial commutative ring showing Cline's formula fails for $pns$-$*$-Drazin
  inverses.
* `Papers.arxiv_2312_02347.starCline_isStarPnsDrazinInvertible_iff`,
  `Papers.arxiv_2312_02347.starCline_starPnsDrazinInverse_left`,
  `Papers.arxiv_2312_02347.starCline_starPnsDrazinInverse_right`,
  `Papers.arxiv_2312_02347.starCline_mul_comm_isStarPnsDrazinInvertible_iff`,
  `Papers.arxiv_2312_02347.starCline_mul_comm_starPnsDrazinInverse_left`,
  `Papers.arxiv_2312_02347.starCline_mul_comm_starPnsDrazinInverse_right`,
  `Papers.arxiv_2312_02347.exists_joint_witness_starCline`: Cline's formula for
  $pns$-$*$-Drazin inverses under $a b a = b a^2 = a^2 c = a c a$, its $b = c$ specialization, and
  a noncommutative matrix joint witness in $M_3(\mathbb{Q})$.

## Source correspondence

* `main.tex` (`arXiv:2312.02347v1`, Section 3, lines 649–769):
  - Proposition (`\label{1-10}`, lines 649–655):
    `isStarPnsDrazinInvertible_iff_exists_isStarProjection`,
    `isStarPnsDrazinInverseOf_ringInverse_mul_pow_mul`,
    `starPnsDrazinInverse_eq_ringInverse_mul_pow_mul`,
    `IsStarPnsDrazinInvertible.starPnsDrazinInverse_eq_ringInverse_mul`.
  - Example (`\label{3-3}`, lines 671–674):
    `isStarPnsDrazinInvertible_of_mem_sqrtJacobson`,
    `starPnsDrazinInverse_of_mem_sqrtJacobson`,
    `isStarPnsDrazinInvertible_of_isNilpotent`,
    `isStarPnsDrazinInvertible_of_mem_jacobson`,
    `IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection`.
  - Lemma (`\label{3-1}`, lines 704–710):
    `cline_isPnsDrazinInvertible_iff`,
    `cline_pnsDrazinInverse_left`,
    `cline_pnsDrazinInverse_right`.
  - Example (`\label{6-20}`, lines 714–726):
    `clineFailureMatrixA`, `clineFailureMatrixB`,
    `clineFailure_example_transpose`, `clineFailure_example_trivialStar`.
  - Theorem (`\label{525-1}`, lines 730–736):
    `starCline_isStarPnsDrazinInvertible_iff`,
    `starCline_starPnsDrazinInverse_left`,
    `starCline_starPnsDrazinInverse_right`.
  - Unlabelled Corollary (lines 767–769):
    `starCline_mul_comm_isStarPnsDrazinInvertible_iff`,
    `starCline_mul_comm_starPnsDrazinInverse_left`,
    `starCline_mul_comm_starPnsDrazinInverse_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02347

/-! ### Star-Projection Characterization and Basic Examples -/

section StarPnsProjection
variable {R : Type*} [Ring R] [StarRing R]

/-- Explicit construction of the $pns$-$*$-Drazin inverse from a star projection
$p \in \mathrm{comm}^2(a)$ satisfying $a^n - p \in \sqrt{J(R)}$ ($1 \le n$). -/
theorem isStarPnsDrazinInverseOf_ringInverse_mul_pow_mul {n : ℕ} {a p : R} (hn : 1 ≤ n)
    (hp : IsStarProjection p) (hbic : p ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hsub : a ^ n - p ∈ Ring.sqrtJacobson R) :
    IsStarPnsDrazinInverseOf n a (Ring.inverse (1 + a ^ n - p) * a ^ (n - 1) * p) := by
  have hx := isPnsDrazinInverseOf_ringInverse_mul_pow_mul hn hp.isIdempotentElem hbic hsub
  have hax : a * (Ring.inverse (1 + a ^ n - p) * a ^ (n - 1) * p) = p :=
    (pnsSpectralIdem_eq_mul_of_isPnsDrazinInverseOf hx).symm.trans
      (eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson hn hp.isIdempotentElem hbic
        hsub).symm
  exact isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul.mpr
    ⟨hx, hax.symm ▸ hp.isSelfAdjoint.star_eq⟩

/-- **Star-projection characterization of $pns$-$*$-Drazin invertibility**: for $1 \le n$, an
element $a \in R$ is $pns$-$*$-Drazin invertible if and only if there exists a star projection
$p \in \mathrm{comm}^2(a)$ such that $a^n - p \in \sqrt{J(R)}$. -/
theorem isStarPnsDrazinInvertible_iff_exists_isStarProjection {n : ℕ} {a : R} (hn : 1 ≤ n) :
    IsStarPnsDrazinInvertible n a ↔
      ∃ p : R, IsStarProjection p ∧ p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        a ^ n - p ∈ Ring.sqrtJacobson R := by
  refine ⟨fun ha ↦ ?_, fun ⟨p, hp, hbic, hsub⟩ ↦ ?_⟩
  · obtain ⟨ha_pns, hp⟩ :=
      isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_isStarProjection.mp ha
    exact ⟨pnsSpectralIdem n a, hp, mem_bicommutant_pnsSpectralIdem n a,
      pnsSpectralIdem_def n a ▸
        ha_pns.isPnsDrazinInverseOf_pnsDrazinInverse.pow_sub_mul_mem_sqrtJacobson⟩
  · exact isStarPnsDrazinInvertible_iff.mpr
      ⟨_, isStarPnsDrazinInverseOf_ringInverse_mul_pow_mul hn hp hbic hsub⟩

/-- Explicit formula for `starPnsDrazinInverse n a` in terms of a star projection
$p \in \mathrm{comm}^2(a)$ satisfying $a^n - p \in \sqrt{J(R)}$ ($1 \le n$). -/
theorem starPnsDrazinInverse_eq_ringInverse_mul_pow_mul {n : ℕ} {a p : R} (hn : 1 ≤ n)
    (hp : IsStarProjection p) (hbic : p ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hsub : a ^ n - p ∈ Ring.sqrtJacobson R) :
    starPnsDrazinInverse n a = Ring.inverse (1 + a ^ n - p) * a ^ (n - 1) * p :=
  (isStarPnsDrazinInverseOf_ringInverse_mul_pow_mul hn hp hbic hsub).eq_starPnsDrazinInverse.symm

/-- Explicit formula $a^\diamond = (1 + a^n - a^\Pi)^{-1} a^{n - 1} a^\Pi$ for a
$pns$-$*$-Drazin invertible element $a \in R$ ($1 \le n$). -/
theorem IsStarPnsDrazinInvertible.starPnsDrazinInverse_eq_ringInverse_mul {n : ℕ} {a : R}
    (ha : IsStarPnsDrazinInvertible n a) (hn : 1 ≤ n) :
    starPnsDrazinInverse n a =
      Ring.inverse (1 + a ^ n - pnsSpectralIdem n a) * a ^ (n - 1) * pnsSpectralIdem n a :=
  ha.starPnsDrazinInverse_eq_pnsDrazinInverse.trans
    (ha.isPnsDrazinInvertible.pnsDrazinInverse_eq_ringInverse_mul hn)

/-- For $1 \le n$, every element of `Ring.sqrtJacobson R` is $pns$-$*$-Drazin invertible. -/
theorem isStarPnsDrazinInvertible_of_mem_sqrtJacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.sqrtJacobson R) : IsStarPnsDrazinInvertible n a :=
  (isStarPnsDrazinInvertible_iff_exists_isStarProjection hn).mpr
    ⟨0, IsStarProjection.zero R, Set.zero_mem_centralizer,
      by simpa only [sub_zero] using (Ring.mem_sqrtJacobson_pow_iff hn).mp ha⟩

/-- For $1 \le n$ and $a \in \sqrt{J(R)}$, `starPnsDrazinInverse n a = 0`. -/
theorem starPnsDrazinInverse_of_mem_sqrtJacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.sqrtJacobson R) : starPnsDrazinInverse n a = 0 :=
  (isStarPnsDrazinInvertible_of_mem_sqrtJacobson hn ha).starPnsDrazinInverse_eq_pnsDrazinInverse
    |>.trans (pnsDrazinInverse_of_mem_sqrtJacobson hn ha)

/-- For $1 \le n$, every nilpotent element of $R$ is $pns$-$*$-Drazin invertible. -/
theorem isStarPnsDrazinInvertible_of_isNilpotent {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : IsNilpotent a) : IsStarPnsDrazinInvertible n a :=
  isStarPnsDrazinInvertible_of_mem_sqrtJacobson hn ha.mem_sqrtJacobson

/-- For $1 \le n$, every element of `Ring.jacobson R` is $pns$-$*$-Drazin invertible. -/
theorem isStarPnsDrazinInvertible_of_mem_jacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.jacobson R) : IsStarPnsDrazinInvertible n a :=
  isStarPnsDrazinInvertible_of_mem_sqrtJacobson hn (Ring.mem_sqrtJacobson_of_mem_jacobson ha)

/-- For $1 \le n$, an idempotent $e \in R$ is $pns$-$*$-Drazin invertible if and only if $e$ is a
star projection. -/
theorem IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection {n : ℕ} {e : R}
    (hn : 1 ≤ n) (he : IsIdempotentElem e) :
    IsStarPnsDrazinInvertible n e ↔ IsStarProjection e := by
  refine ⟨fun ha ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨p, hp, hbic, hsub⟩ :=
      (isStarPnsDrazinInvertible_iff_exists_isStarProjection hn).mp ha
    have hep : Commute e p := Ring.commute_of_mem_bicommutant hbic
    have hsub' : e - p ∈ Ring.sqrtJacobson R :=
      isIdempotentElem_pow_of_one_le he hn ▸ hsub
    have hcube : (e - p) ^ 3 = e - p := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
      calc (e - p) * (e - p) * (e - p)
        _ = (e * e - (e * p + p * e) + p * p) * (e - p) := by noncomm_ring
        _ = (e - 2 * (e * p) + p) * (e - p) := by
            rw [he.eq, hp.isIdempotentElem.eq, ← hep.eq, two_mul]
        _ = e * e - e * p - 2 * (e * (p * e)) + 2 * (e * (p * p)) + p * e - p * p := by
            noncomm_ring
        _ = e - p := by
            rw [he.eq, hp.isIdempotentElem.eq, ← hep.eq, ← mul_assoc e e p, he.eq]; abel
    have hsq_idem : IsIdempotentElem ((e - p) ^ 2) := by
      rw [IsIdempotentElem, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ, hcube, sq]
    have hsq_mem : (e - p) ^ 2 ∈ Ring.sqrtJacobson R :=
      (Ring.mem_sqrtJacobson_pow_iff (by decide : 1 ≤ 2)).mp hsub'
    have hsq_zero : (e - p) ^ 2 = 0 := hsq_idem.eq_zero_of_mem_sqrtJacobson hsq_mem
    have hep_eq : e = p := sub_eq_zero.mp <| by
      rw [← hcube, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hsq_zero, zero_mul]
    exact hep_eq ▸ hp
  · exact (isStarPnsDrazinInvertible_iff_exists_isStarProjection hn).mpr
      ⟨e, hp, Set.subset_centralizer_centralizer (Set.mem_singleton e), by
        rw [isIdempotentElem_pow_of_one_le he hn, sub_self]; exact Ring.zero_mem_sqrtJacobson⟩

end StarPnsProjection

/-! ### Generalized Cline's Formula for $pns$-Drazin Inverses -/

section PnsCline
variable {R : Type*} [Ring R]

private lemma cline_pow_two_mul_right {x u : R} (hx : x * u * x = x) (hc : Commute u x) :
    x ^ 2 * u = x := by
  calc x ^ 2 * u = x * (x * u) := by rw [sq, mul_assoc]
    _ = x * (u * x) := by rw [hc.eq]
    _ = x := by rw [← mul_assoc, hx]

private lemma cline_mul_pow_two_left {x u : R} (hx : x * u * x = x) (hc : Commute u x) :
    u * x ^ 2 = x := by
  calc u * x ^ 2 = (u * x) * x := by rw [sq, ← mul_assoc]
    _ = (x * u) * x := by rw [hc.eq]
    _ = x := hx

private lemma cline_pow_succ_succ_mul {x u : R} (hx : x * u * x = x) (hc : Commute u x)
    (m : ℕ) : x ^ (m + 2) * u = x ^ (m + 1) := by
  calc x ^ (m + 2) * u = x ^ m * (x ^ 2 * u) := by rw [pow_add, mul_assoc]
    _ = x ^ (m + 1) := by rw [cline_pow_two_mul_right hx hc, ← pow_succ]

private lemma cline_pow_five_mul_pow_three {x u : R} (hx : x * u * x = x) (hc : Commute u x) :
    x ^ 5 * u ^ 3 = x ^ 2 := by
  calc x ^ 5 * u ^ 3 = (x ^ 5 * u) * u * u := by
        rw [show u ^ 3 = u * u * u from by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]]
        simp only [mul_assoc]
    _ = (x ^ 4 * u) * u := by rw [cline_pow_succ_succ_mul hx hc 3]
    _ = x ^ 3 * u := by rw [cline_pow_succ_succ_mul hx hc 2]
    _ = x ^ 2 := cline_pow_succ_succ_mul hx hc 1

private lemma cline_pow_three_mul_pow_three_mul_sq {x u : R} (hx : x * u * x = x)
    (hc : Commute u x) : x ^ 3 * u ^ 3 * x ^ 2 = x ^ 2 := by
  calc x ^ 3 * u ^ 3 * x ^ 2 = (x ^ 3 * u) * u * (u * x ^ 2) := by
        rw [show u ^ 3 = u * u * u from by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]]
        simp only [mul_assoc]
    _ = (x ^ 2 * u) * x := by
        rw [cline_pow_succ_succ_mul hx hc 1, cline_mul_pow_two_left hx hc]
    _ = x ^ 2 := by rw [cline_pow_two_mul_right hx hc, sq]

private lemma cline_pow_ac_succ {a b c : R} (h : a * b * a = a * c * a) (k : ℕ) :
    (a * c) ^ (k + 1) = a * (b * a) ^ k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (a * c) ^ (k + 2) = (a * c) * (a * c) ^ (k + 1) := pow_succ' (a * c) (k + 1)
      _ = a * c * (a * (b * a) ^ k * c) := by rw [ih]
      _ = (a * c * a) * (b * a) ^ k * c := by simp only [mul_assoc]
      _ = (a * b * a) * (b * a) ^ k * c := by rw [h]
      _ = a * ((b * a) * (b * a) ^ k) * c := by simp only [mul_assoc]
      _ = a * (b * a) ^ (k + 1) * c := by rw [← pow_succ']

private lemma cline_mem_bicommutant {a b c x : R} (h : a * b * a = a * c * a)
    (hx_bic : x ∈ Set.centralizer (Set.centralizer ({b * a} : Set R)))
    (hc : Commute (b * a) x) (hx : x * (b * a) * x = x) :
    a * x ^ 2 * c ∈ Set.centralizer (Set.centralizer ({a * c} : Set R)) := by
  intro w hw'
  have hw : (a * c) * w = w * (a * c) := hw' (a * c) (Set.mem_singleton (a * c))
  let z : R := b * a * c * w * a * c * a
  have hz_mem : z ∈ Set.centralizer ({b * a} : Set R) := by
    intro m hm
    rw [Set.mem_singleton_iff.mp hm]
    calc (b * a) * z
      _ = b * (a * b * a) * c * w * a * c * a := by simp only [z, mul_assoc]
      _ = b * (a * c * a) * c * w * a * c * a := by rw [h]
      _ = b * a * c * ((a * c) * w) * a * c * a := by simp only [mul_assoc]
      _ = b * a * c * (w * (a * c)) * a * c * a := by rw [hw]
      _ = b * a * c * w * a * c * (a * c * a) := by simp only [mul_assoc]
      _ = b * a * c * w * a * c * (a * b * a) := by rw [← h]
      _ = z * (b * a) := by simp only [z, mul_assoc]
  have hzx5 : z * x ^ 5 = x ^ 5 * z :=
    (Commute.pow_right (hx_bic z hz_mem) 5).eq
  have hx5_ba3 : x ^ 5 * (b * a) ^ 3 = x ^ 2 := cline_pow_five_mul_pow_three hx hc
  have hba3_cw : (b * a) ^ 3 * c * w = z * c := by
    calc (b * a) ^ 3 * c * w
      _ = b * (a * b * a) * (b * a) * c * w := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; simp only [mul_assoc]
      _ = b * (a * c * a) * (b * a) * c * w := by rw [h]
      _ = b * a * c * (a * b * a) * c * w := by simp only [mul_assoc]
      _ = b * a * c * (a * c * a) * c * w := by rw [h]
      _ = b * a * c * ((a * c) * ((a * c) * w)) := by simp only [mul_assoc]
      _ = b * a * c * ((a * c) * (w * (a * c))) := by rw [hw]
      _ = b * a * c * (((a * c) * w) * (a * c)) := by simp only [mul_assoc]
      _ = b * a * c * ((w * (a * c)) * (a * c)) := by rw [hw]
      _ = z * c := by simp only [z, mul_assoc]
  have haz : a * z = w * a * (b * a) ^ 3 := by
    calc a * z
      _ = (a * b * a) * c * w * a * c * a := by simp only [z, mul_assoc]
      _ = (a * c * a) * c * w * a * c * a := by rw [h]
      _ = (a * c) * ((a * c) * w) * a * c * a := by simp only [mul_assoc]
      _ = (a * c) * (w * (a * c)) * a * c * a := by rw [hw]
      _ = ((a * c) * w) * (a * c) * a * c * a := by simp only [mul_assoc]
      _ = (w * (a * c)) * (a * c) * a * c * a := by rw [hw]
      _ = w * (a * c * a) * c * (a * c * a) := by simp only [mul_assoc]
      _ = w * (a * b * a) * c * (a * b * a) := by rw [← h]
      _ = w * a * b * (a * c * a) * b * a := by simp only [mul_assoc]
      _ = w * a * b * (a * b * a) * b * a := by rw [← h]
      _ = w * a * (b * a) ^ 3 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; simp only [mul_assoc]
  calc w * (a * x ^ 2 * c)
    _ = w * a * (x ^ 5 * (b * a) ^ 3) * c := by rw [hx5_ba3]; simp only [mul_assoc]
    _ = w * a * ((b * a) ^ 3 * x ^ 5) * c := by rw [((hc.pow_left 3).pow_right 5).eq]
    _ = (w * a * (b * a) ^ 3) * x ^ 5 * c := by simp only [mul_assoc]
    _ = (a * z) * x ^ 5 * c := by rw [haz]
    _ = a * (z * x ^ 5) * c := by simp only [mul_assoc]
    _ = a * (x ^ 5 * z) * c := by rw [hzx5]
    _ = a * x ^ 5 * (z * c) := by simp only [mul_assoc]
    _ = a * x ^ 5 * ((b * a) ^ 3 * c * w) := by rw [hba3_cw]
    _ = a * (x ^ 5 * (b * a) ^ 3) * c * w := by simp only [mul_assoc]
    _ = (a * x ^ 2 * c) * w := by rw [hx5_ba3]

private lemma cline_mul_self {a b c x : R} (h : a * b * a = a * c * a)
    (hc : Commute (b * a) x) (hx : x * (b * a) * x = x) :
    (a * x ^ 2 * c) * (a * c) * (a * x ^ 2 * c) = a * x ^ 2 * c := by
  have hx3_ba : x ^ 3 * (b * a) = x ^ 2 := cline_pow_succ_succ_mul hx hc 1
  have hx3_ba3_x2 : x ^ 3 * (b * a) ^ 3 * x ^ 2 = x ^ 2 :=
    cline_pow_three_mul_pow_three_mul_sq hx hc
  calc (a * x ^ 2 * c) * (a * c) * (a * x ^ 2 * c)
    _ = a * (x ^ 3 * (b * a)) * c * a * c * a * x ^ 2 * c := by
        rw [hx3_ba]; simp only [mul_assoc]
    _ = a * x ^ 3 * (b * (a * c * a) * c * a) * x ^ 2 * c := by simp only [mul_assoc]
    _ = a * x ^ 3 * (b * (a * b * a) * c * a) * x ^ 2 * c := by rw [← h]
    _ = a * x ^ 3 * (b * a * b * (a * c * a)) * x ^ 2 * c := by simp only [mul_assoc]
    _ = a * x ^ 3 * (b * a * b * (a * b * a)) * x ^ 2 * c := by rw [← h]
    _ = a * (x ^ 3 * (b * a) ^ 3 * x ^ 2) * c := by
        rw [show (b * a) ^ 3 = (b * a) * (b * a) * (b * a) from by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]]
        simp only [mul_assoc]
    _ = a * x ^ 2 * c := by rw [hx3_ba3_x2]

private lemma cline_conj_sqrtJacobson {n : ℕ} {a b c x : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) (hc : Commute (b * a) x)
    (hr : (b * a) ^ n - (b * a) * x ∈ Ring.sqrtJacobson R) :
    a * ((b * a) ^ n - (b * a) * x) * c ∈ Ring.sqrtJacobson R := by
  let r : R := (b * a) ^ n - (b * a) * x
  have hbaca : (b * a) * (c * a) = (b * a) ^ 2 := by
    calc (b * a) * (c * a) = b * (a * c * a) := by simp only [mul_assoc]
      _ = b * (a * b * a) := by rw [← h]
      _ = (b * a) ^ 2 := by rw [sq]; simp only [mul_assoc]
  have hrca : r * (c * a) = r * (b * a) := by
    have hpow_ca : (b * a) ^ n * (c * a) = (b * a) ^ n * (b * a) := by
      rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_assoc ((b * a) ^ (n - 1)), hbaca, sq,
        ← mul_assoc]
    have hx_ca : ((b * a) * x) * (c * a) = ((b * a) * x) * (b * a) := by
      rw [hc.eq, mul_assoc x (b * a), hbaca, sq, ← mul_assoc]
    dsimp only [r]; rw [sub_mul, sub_mul, hpow_ca, hx_ca]
  have hcomm_r : Commute r (b * a) :=
    ((Commute.refl (b * a)).pow_left n).sub_left ((Commute.refl (b * a)).mul_left hc.symm)
  have hpow : ∀ m : ℕ, (a * r * c) ^ (m + 1) = a * r ^ (m + 1) * (b * a) ^ m * c := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc (a * r * c) ^ (m + 2)
        _ = (a * r * c) ^ (m + 1) * (a * r * c) := pow_succ (a * r * c) (m + 1)
        _ = (a * r ^ (m + 1) * (b * a) ^ m * c) * (a * r * c) := by rw [ih]
        _ = a * (r ^ (m + 1) * (b * a) ^ m) * (c * a) * r * c := by simp only [mul_assoc]
        _ = a * ((b * a) ^ m * r ^ (m + 1)) * (c * a) * r * c := by
            rw [((hcomm_r.pow_left (m + 1)).pow_right m).eq]
        _ = a * ((b * a) ^ m * r ^ m) * (r * (c * a)) * r * c := by
            rw [pow_succ r m]; simp only [mul_assoc]
        _ = a * ((b * a) ^ m * r ^ m) * (r * (b * a)) * r * c := by rw [hrca]
        _ = a * ((b * a) ^ m * r ^ (m + 1)) * ((b * a) * r) * c := by
            rw [pow_succ r m]; simp only [mul_assoc]
        _ = a * ((b * a) ^ m * r ^ (m + 1)) * (r * (b * a)) * c := by rw [hcomm_r.symm.eq]
        _ = a * ((b * a) ^ m * r ^ (m + 2)) * (b * a) * c := by
            rw [pow_succ r (m + 1)]; simp only [mul_assoc]
        _ = a * (r ^ (m + 2) * (b * a) ^ m) * (b * a) * c := by
            rw [((hcomm_r.pow_left (m + 2)).pow_right m).symm.eq]
        _ = a * r ^ (m + 2) * (b * a) ^ (m + 1) * c := by
            rw [pow_succ (b * a) m]; simp only [mul_assoc]
  obtain ⟨k, hk, hkJ⟩ := Ring.mem_sqrtJacobson_iff.mp hr
  refine Ring.mem_sqrtJacobson_iff.mpr ⟨k, hk, ?_⟩
  rw [← Nat.sub_add_cancel hk, hpow (k - 1), Nat.sub_add_cancel hk]
  have h1 : a * r ^ k ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_left a hkJ
  have h2 : a * r ^ k * (b * a) ^ (k - 1) ∈ Ring.jacobson R :=
    (Ring.jacobson R).mul_mem_right _ h1
  exact (Ring.jacobson R).mul_mem_right c h2

private lemma isPnsDrazinInverseOf_cline_of_right {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) (hba : IsPnsDrazinInvertible n (b * a)) :
    IsPnsDrazinInverseOf n (a * c) (a * (pnsDrazinInverse n (b * a)) ^ 2 * c) := by
  let x : R := pnsDrazinInverse n (b * a)
  let y : R := a * x ^ 2 * c
  have hx_inv : IsPnsDrazinInverseOf n (b * a) x := hba.isPnsDrazinInverseOf_pnsDrazinInverse
  have hx_bic : x ∈ Set.centralizer (Set.centralizer ({b * a} : Set R)) := hx_inv.mem_bicommutant
  have hc : Commute (b * a) x := hx_inv.commute
  have hx : x * (b * a) * x = x := hx_inv.mul_self
  have hr : (b * a) ^ n - (b * a) * x ∈ Ring.sqrtJacobson R :=
    hx_inv.pow_sub_mul_mem_sqrtJacobson
  have hy_bic : y ∈ Set.centralizer (Set.centralizer ({a * c} : Set R)) :=
    cline_mem_bicommutant h hx_bic hc hx
  have hy_self : y * (a * c) * y = y := cline_mul_self h hc hx
  have harc_mem : a * ((b * a) ^ n - (b * a) * x) * c ∈ Ring.sqrtJacobson R :=
    cline_conj_sqrtJacobson hn h hc hr
  have hac_sq_y : (a * c) ^ 2 * y = a * ((b * a) * x) * c := by
    calc (a * c) ^ 2 * y
      _ = (a * c * a) * c * a * x ^ 2 * c := by rw [sq]; simp only [y, mul_assoc]
      _ = (a * b * a) * c * a * x ^ 2 * c := by rw [h]
      _ = a * b * (a * c * a) * x ^ 2 * c := by simp only [mul_assoc]
      _ = a * b * (a * b * a) * x ^ 2 * c := by rw [← h]
      _ = a * (b * a) * ((b * a) * x ^ 2) * c := by simp only [mul_assoc]
      _ = a * ((b * a) * x) * c := by
          rw [cline_mul_pow_two_left hx hc]; simp only [mul_assoc]
  have harc_eq : a * ((b * a) ^ n - (b * a) * x) * c = (a * c) ^ (n + 1) - (a * c) ^ 2 * y := by
    rw [mul_sub, sub_mul, ← cline_pow_ac_succ h n, ← hac_sq_y]
  let e : R := (a * c) * y
  have he : IsIdempotentElem e := isIdempotentElem_mul_of_mul_self hy_self
  have hacy : Commute (a * c) y := Ring.commute_of_mem_bicommutant hy_bic
  have hace : Commute (a * c) e := (Commute.refl (a * c)).mul_right hacy
  have hac1e : Commute (a * c) (1 - e) := (Commute.one_right (a * c)).sub_right hace
  have hye : Commute y e := by
    have h1 : y * e = y := by dsimp only [e]; rw [← mul_assoc, hy_self]
    have h2 : e * y = y := by dsimp only [e]; rw [hacy.eq, hy_self]
    exact h1.trans h2.symm
  have harc_y : Commute (a * ((b * a) ^ n - (b * a) * x) * c) y := by
    rw [harc_eq]
    exact (hacy.pow_left (n + 1)).sub_left ((hacy.pow_left 2).mul_left (Commute.refl y))
  have harc_1e : Commute (a * ((b * a) ^ n - (b * a) * x) * c) (1 - e) := by
    rw [harc_eq]
    exact (hac1e.pow_left (n + 1)).sub_left
      ((hac1e.pow_left 2).mul_left ((Commute.one_right y).sub_right hye))
  have hpow_n1 : ((a * c) * (1 - e)) ^ (n + 1) =
      (a * ((b * a) ^ n - (b * a) * x) * c) * (1 - e) := by
    rw [hac1e.mul_pow, isIdempotentElem_pow_of_one_le he.one_sub (by omega), harc_eq, sub_mul,
      sq, mul_assoc (a * c), mul_assoc (a * c), ← show e = (a * c) * y from rfl,
      he.mul_one_sub_self, mul_zero, sub_zero]
  have hac1e_mem : (a * c) * (1 - e) ∈ Ring.sqrtJacobson R :=
    (Ring.mem_sqrtJacobson_pow_iff (by omega : 1 ≤ n + 1)).mpr
      (hpow_n1 ▸ harc_1e.mul_mem_sqrtJacobson_left harc_mem)
  have hleft_mem : ((a * c) ^ n - e) * (1 - e) ∈ Ring.sqrtJacobson R := by
    have hpow_n : ((a * c) * (1 - e)) ^ n = ((a * c) ^ n - e) * (1 - e) := by
      rw [hac1e.mul_pow, isIdempotentElem_pow_of_one_le he.one_sub hn, sub_mul,
        he.mul_one_sub_self, sub_zero]
    exact hpow_n ▸ (Ring.mem_sqrtJacobson_pow_iff hn).mp hac1e_mem
  have hright_eq : ((a * c) ^ n - e) * e = (a * ((b * a) ^ n - (b * a) * x) * c) * y := by
    rw [harc_eq, sub_mul, sub_mul, he.eq]
    congr 1
    · dsimp only [e]; rw [← mul_assoc, ← pow_succ]
    · rw [sq, mul_assoc (a * c), mul_assoc (a * c),
        show a * c * y * y = y from by rw [hacy.eq, hy_self]]
  have hright_mem : ((a * c) ^ n - e) * e ∈ Ring.sqrtJacobson R :=
    hright_eq ▸ harc_y.mul_mem_sqrtJacobson_left harc_mem
  have hcomm_parts : Commute (((a * c) ^ n - e) * e) (((a * c) ^ n - e) * (1 - e)) :=
    commute_mul_idem_mul_one_sub he ((hace.pow_left n).sub_left (Commute.refl e))
      ((hac1e.pow_left n).sub_left ((Commute.one_right e).sub_right (Commute.refl e)))
  have hsub_mem : (a * c) ^ n - e ∈ Ring.sqrtJacobson R :=
    (show ((a * c) ^ n - e) * e + ((a * c) ^ n - e) * (1 - e) = (a * c) ^ n - e by noncomm_ring) ▸
      hcomm_parts.add_mem_sqrtJacobson hright_mem hleft_mem
  exact isPnsDrazinInverseOf_iff.mpr ⟨hy_bic, hy_self, hsub_mem⟩

/-- **Generalized Cline's formula for $pns$-Drazin invertibility**: for $1 \le n$ and
$a, b, c \in R$ satisfying $a b a = a c a$, $a c$ is $pns$-Drazin invertible if and only if $b a$
is $pns$-Drazin invertible. -/
theorem cline_isPnsDrazinInvertible_iff {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) :
    IsPnsDrazinInvertible n (a * c) ↔ IsPnsDrazinInvertible n (b * a) := by
  refine ⟨fun hac ↦ ?_,
    fun hba ↦ isPnsDrazinInvertible_iff.mpr ⟨_, isPnsDrazinInverseOf_cline_of_right hn h hba⟩⟩
  have h_op : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
      MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
    simp only [← MulOpposite.op_mul, ← mul_assoc, h]
  have hac_op : IsPnsDrazinInvertible n (MulOpposite.op c * MulOpposite.op a) := by
    rw [← MulOpposite.op_mul]; exact isPnsDrazinInvertible_op_iff.mpr hac
  have hba_op := isPnsDrazinInverseOf_cline_of_right hn h_op hac_op
  rw [← MulOpposite.op_mul] at hba_op
  exact isPnsDrazinInvertible_op_iff.mp (isPnsDrazinInvertible_iff.mpr ⟨_, hba_op⟩)

/-- Under $a b a = a c a$ and $1 \le n$,
$(a c)^{\textcircled{D}} = a ((b a)^{\textcircled{D}})^2 c$. -/
theorem cline_pnsDrazinInverse_left {n : ℕ} {a b c : R} (hn : 1 ≤ n) (h : a * b * a = a * c * a) :
    pnsDrazinInverse n (a * c) = a * (pnsDrazinInverse n (b * a)) ^ 2 * c := by
  by_cases hba : IsPnsDrazinInvertible n (b * a)
  · exact (isPnsDrazinInverseOf_cline_of_right hn h hba).eq_pnsDrazinInverse.symm
  · have hac : ¬ IsPnsDrazinInvertible n (a * c) :=
      mt (cline_isPnsDrazinInvertible_iff hn h).mp hba
    rw [pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible hac,
      pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible hba, sq, zero_mul, mul_zero, zero_mul]

/-- Under $a b a = a c a$ and $1 \le n$,
$(b a)^{\textcircled{D}} = b ((a c)^{\textcircled{D}})^2 a$. -/
theorem cline_pnsDrazinInverse_right {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) :
    pnsDrazinInverse n (b * a) = b * (pnsDrazinInverse n (a * c)) ^ 2 * a := by
  have h_op : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
      MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
    simp only [← MulOpposite.op_mul, ← mul_assoc, h]
  have hop := cline_pnsDrazinInverse_left (a := MulOpposite.op a) (b := MulOpposite.op c)
    (c := MulOpposite.op b) hn h_op
  rw [← MulOpposite.op_mul b a, ← MulOpposite.op_mul a c, pnsDrazinInverse_op,
    pnsDrazinInverse_op, ← MulOpposite.op_pow, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    ← mul_assoc] at hop
  exact MulOpposite.op_injective hop

end PnsCline

/-! ### Failure of Cline's Formula for $pns$-$*$-Drazin Inverses -/

section ClineFailureCounterexample

/-- First $2 \times 2$ counterexample matrix
$A = \begin{pmatrix} 0 & 0 \\ 1 & 1 \end{pmatrix}$ over a ring $S$. -/
def clineFailureMatrixA (S : Type*) [Ring S] : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 1
    | 1, 1 => 1

/-- Definitional unfolding of `clineFailureMatrixA`. -/
theorem clineFailureMatrixA_def (S : Type*) [Ring S] :
    clineFailureMatrixA S = Matrix.of fun
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => 1
      | 1, 1 => 1 := by
  rfl

/-- Entrywise evaluation of `clineFailureMatrixA`. -/
@[simp] theorem clineFailureMatrixA_apply {S : Type*} [Ring S] (i j : Fin 2) :
    clineFailureMatrixA S i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => 1
      | 1, 1 => 1 := by
  rfl

/-- Second $2 \times 2$ counterexample matrix
$B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ over a ring $S$. -/
def clineFailureMatrixB (S : Type*) [Ring S] : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 0

/-- Definitional unfolding of `clineFailureMatrixB`. -/
theorem clineFailureMatrixB_def (S : Type*) [Ring S] :
    clineFailureMatrixB S = Matrix.of fun
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 0 := by
  rfl

/-- Entrywise evaluation of `clineFailureMatrixB`. -/
@[simp] theorem clineFailureMatrixB_apply {S : Type*} [Ring S] (i j : Fin 2) :
    clineFailureMatrixB S i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 0 := by
  rfl

/-- Over any nontrivial commutative $*$-ring with trivial involution (so the matrix involution
coincides with transpose), `A * B` and `B * A` are both idempotent, `A * B` is a star projection
and hence $pns$-$*$-Drazin invertible for all $n \ge 1$, whereas `B * A` is not a star projection
and not $pns$-$*$-Drazin invertible for any $n \ge 1$. -/
theorem clineFailure_example_trivialStar {S : Type*} [CommRing S] [Nontrivial S] [StarRing S]
    [TrivialStar S] :
    let A := clineFailureMatrixA S
    let B := clineFailureMatrixB S
    IsIdempotentElem (A * B) ∧ IsIdempotentElem (B * A) ∧
      IsStarProjection (A * B) ∧ (∀ {n : ℕ}, 1 ≤ n → IsStarPnsDrazinInvertible n (A * B)) ∧
      ¬ IsStarProjection (B * A) ∧
        (∀ {n : ℕ}, 1 ≤ n → ¬ IsStarPnsDrazinInvertible n (B * A)) := by
  let A := clineFailureMatrixA S
  let B := clineFailureMatrixB S
  have hAB_idem : IsIdempotentElem (A * B) := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA_idem : IsIdempotentElem (B * A) := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hAB_proj : IsStarProjection (A * B) := by
    refine isStarProjection_iff'.mpr ⟨hAB_idem.eq, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA_nproj : ¬ IsStarProjection (B * A) := by
    intro hproj
    have h01 := congrFun (congrFun hproj.isSelfAdjoint.star_eq 0) 1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h01
    simp [A, B, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨hAB_idem, hBA_idem, hAB_proj,
    fun hn ↦ (IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn hAB_idem).mpr
      hAB_proj,
    hBA_nproj,
    fun hn hinv ↦ hBA_nproj
      ((IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn hBA_idem).mp hinv)⟩

/-- Transpose-involution counterexample on $M_2(S)$ using `starRingOfComm` for any nontrivial
commutative ring $S$: `A * B` is a star projection (hence $pns$-$*$-Drazin invertible for all
$n \ge 1$), while `B * A` is idempotent but not a star projection (hence not $pns$-$*$-Drazin
invertible for any $n \ge 1$). -/
theorem clineFailure_example_transpose {S : Type*} [CommRing S] [Nontrivial S] :
    let _ : StarRing S := starRingOfComm
    let A := clineFailureMatrixA S
    let B := clineFailureMatrixB S
    IsIdempotentElem (A * B) ∧ IsIdempotentElem (B * A) ∧
      IsStarProjection (A * B) ∧ (∀ {n : ℕ}, 1 ≤ n → IsStarPnsDrazinInvertible n (A * B)) ∧
      ¬ IsStarProjection (B * A) ∧
        (∀ {n : ℕ}, 1 ≤ n → ¬ IsStarPnsDrazinInvertible n (B * A)) := by
  dsimp only
  let _ : StarRing S := starRingOfComm
  have _ : TrivialStar S := ⟨fun _ ↦ rfl⟩
  exact clineFailure_example_trivialStar

end ClineFailureCounterexample

/-! ### Cline's Formula for $pns$-$*$-Drazin Inverses -/

section StarPnsCline
variable {R : Type*} [Ring R] [StarRing R]

private lemma starCline_mp_and_formula {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) (hac : IsStarPnsDrazinInvertible n (a * c)) :
    IsStarPnsDrazinInvertible n (b * a) ∧
      starPnsDrazinInverse n (b * a) = b * (starPnsDrazinInverse n (a * c)) ^ 2 * a := by
  let x : R := starPnsDrazinInverse n (a * c)
  let y : R := b * x ^ 2 * a
  have h_aba_aca : a * b * a = a * c * a := h₁.trans (h₂.trans h₃)
  have hx_star := hac.isStarPnsDrazinInverseOf_starPnsDrazinInverse
  have hx_eq : x = pnsDrazinInverse n (a * c) := hac.starPnsDrazinInverse_eq_pnsDrazinInverse
  have hba_pns : IsPnsDrazinInvertible n (b * a) :=
    (cline_isPnsDrazinInvertible_iff hn h_aba_aca).mp hac.isPnsDrazinInvertible
  have hy_eq : y = pnsDrazinInverse n (b * a) := by
    dsimp only [y, x]
    rw [cline_pnsDrazinInverse_right hn h_aba_aca, hac.starPnsDrazinInverse_eq_pnsDrazinInverse]
  have hy_pns : IsPnsDrazinInverseOf n (b * a) y :=
    hy_eq ▸ hba_pns.isPnsDrazinInverseOf_pnsDrazinInverse
  have hx_acx2 : x = (a * c) * x ^ 2 := by
    calc x = x * (a * c) * x := hx_star.mul_self.symm
      _ = (a * c) * x * x := by rw [hx_star.commute.eq]
      _ = (a * c) * x ^ 2 := by rw [sq, mul_assoc]
  have hx2_acx3 : x ^ 2 = (a * c) * x ^ 3 := by
    calc x ^ 2 = x * x := sq x
      _ = ((a * c) * x ^ 2) * x := by nth_rw 1 [hx_acx2]
      _ = (a * c) * x ^ 3 := by rw [mul_assoc, ← pow_succ x 2]
  have hac2x3 : (a * c) * ((a * c) * x ^ 3) = x := by
    rw [← hx2_acx3, ← hx_acx2]
  have ha_comm_ac : a * (a * c) = (a * c) * a := by rw [← mul_assoc, ← sq, h₃]
  have ha_comm_x : x * a = a * x :=
    (hx_star.mem_bicommutant a fun m hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]; exact ha_comm_ac.symm).symm
  have hba_a_eq : (b * a) * a = a * c * a := by rw [mul_assoc, ← sq, h₂, h₃]
  have hbay : (b * a) * y = (a * c) * x := by
    calc (b * a) * y
      _ = b * a * b * x ^ 2 * a := by simp only [y, mul_assoc]
      _ = b * a * b * ((a * c) * x ^ 3) * a := by rw [hx2_acx3]
      _ = b * (a * b * a) * c * x ^ 3 * a := by simp only [mul_assoc]
      _ = b * (a * c * a) * c * x ^ 3 * a := by rw [h_aba_aca]
      _ = b * ((a * c) * ((a * c) * x ^ 3)) * a := by simp only [mul_assoc]
      _ = b * x * a := by rw [hac2x3]
      _ = b * (a * x) := by rw [mul_assoc, ha_comm_x]
      _ = ((b * a) * a) * c * x ^ 2 := by nth_rw 1 [hx_acx2]; simp only [mul_assoc]
      _ = (a * c) * ((a * c) * x ^ 2) := by rw [hba_a_eq]; simp only [mul_assoc]
      _ = (a * c) * x := by rw [← hx_acx2]
  have hy_star : IsStarPnsDrazinInverseOf n (b * a) y :=
    isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul.mpr
      ⟨hy_pns, by rw [hbay, hx_star.star_mul]⟩
  exact ⟨isStarPnsDrazinInvertible_iff.mpr ⟨y, hy_star⟩, hy_star.eq_starPnsDrazinInverse.symm⟩

/-- **Cline's formula for $pns$-$*$-Drazin invertibility**: if $a, b, c \in R$ satisfy
$a b a = b a^2 = a^2 c = a c a$ and $1 \le n$, then $a c$ is $pns$-$*$-Drazin invertible if and
only if $b a$ is $pns$-$*$-Drazin invertible. -/
theorem starCline_isStarPnsDrazinInvertible_iff {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) :
    IsStarPnsDrazinInvertible n (a * c) ↔ IsStarPnsDrazinInvertible n (b * a) := by
  refine ⟨fun hac ↦ (starCline_mp_and_formula hn h₁ h₂ h₃ hac).1, fun hba ↦ ?_⟩
  have h₁' : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
      MulOpposite.op c * (MulOpposite.op a) ^ 2 := by
    simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← mul_assoc, h₃]
  have h₂' : MulOpposite.op c * (MulOpposite.op a) ^ 2 =
      (MulOpposite.op a) ^ 2 * MulOpposite.op b := by
    simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, h₂]
  have h₃' : (MulOpposite.op a) ^ 2 * MulOpposite.op b =
      MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
    simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← mul_assoc, h₁]
  have hba_op : IsStarPnsDrazinInvertible n (MulOpposite.op a * MulOpposite.op b) := by
    rw [← MulOpposite.op_mul]; exact isStarPnsDrazinInvertible_op_iff.mpr hba
  have hac_op := (starCline_mp_and_formula hn h₁' h₂' h₃' hba_op).1
  rw [← MulOpposite.op_mul] at hac_op
  exact isStarPnsDrazinInvertible_op_iff.mp hac_op

/-- Under $a b a = b a^2 = a^2 c = a c a$ and $1 \le n$,
$(a c)^\diamond = a ((b a)^\diamond)^2 c$. -/
theorem starCline_starPnsDrazinInverse_left {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) :
    starPnsDrazinInverse n (a * c) = a * (starPnsDrazinInverse n (b * a)) ^ 2 * c := by
  by_cases hba : IsStarPnsDrazinInvertible n (b * a)
  · have h₁' : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
        MulOpposite.op c * (MulOpposite.op a) ^ 2 := by
      simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← mul_assoc, h₃]
    have h₂' : MulOpposite.op c * (MulOpposite.op a) ^ 2 =
        (MulOpposite.op a) ^ 2 * MulOpposite.op b := by
      simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, h₂]
    have h₃' : (MulOpposite.op a) ^ 2 * MulOpposite.op b =
        MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
      simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← mul_assoc, h₁]
    have hba_op : IsStarPnsDrazinInvertible n (MulOpposite.op a * MulOpposite.op b) := by
      rw [← MulOpposite.op_mul]; exact isStarPnsDrazinInvertible_op_iff.mpr hba
    have hop := (starCline_mp_and_formula hn h₁' h₂' h₃' hba_op).2
    rw [← MulOpposite.op_mul a c, ← MulOpposite.op_mul b a, starPnsDrazinInverse_op,
      starPnsDrazinInverse_op, ← MulOpposite.op_pow, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← mul_assoc] at hop
    exact MulOpposite.op_injective hop
  · have hac : ¬ IsStarPnsDrazinInvertible n (a * c) :=
      mt (starCline_isStarPnsDrazinInvertible_iff hn h₁ h₂ h₃).mp hba
    rw [starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible hac,
      starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible hba, sq, zero_mul, mul_zero,
      zero_mul]

/-- Under $a b a = b a^2 = a^2 c = a c a$ and $1 \le n$,
$(b a)^\diamond = b ((a c)^\diamond)^2 a$. -/
theorem starCline_starPnsDrazinInverse_right {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) :
    starPnsDrazinInverse n (b * a) = b * (starPnsDrazinInverse n (a * c)) ^ 2 * a := by
  by_cases hac : IsStarPnsDrazinInvertible n (a * c)
  · exact (starCline_mp_and_formula hn h₁ h₂ h₃ hac).2
  · have hba : ¬ IsStarPnsDrazinInvertible n (b * a) :=
      mt (starCline_isStarPnsDrazinInvertible_iff hn h₁ h₂ h₃).mpr hac
    rw [starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible hba,
      starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible hac, sq, zero_mul, mul_zero,
      zero_mul]

/-- Specialization of Cline's formula for $pns$-$*$-Drazin invertibility to two elements ($b = c$):
if $a b a = b a^2 = a^2 b$ and $1 \le n$, then $a b$ is $pns$-$*$-Drazin invertible if and only if
$b a$ is $pns$-$*$-Drazin invertible. -/
theorem starCline_mul_comm_isStarPnsDrazinInvertible_iff {n : ℕ} {a b : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * b) :
    IsStarPnsDrazinInvertible n (a * b) ↔ IsStarPnsDrazinInvertible n (b * a) :=
  starCline_isStarPnsDrazinInvertible_iff hn h₁ h₂ (h₁.trans h₂).symm

/-- Under $a b a = b a^2 = a^2 b$ and $1 \le n$, $(a b)^\diamond = a ((b a)^\diamond)^2 b$. -/
theorem starCline_mul_comm_starPnsDrazinInverse_left {n : ℕ} {a b : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * b) :
    starPnsDrazinInverse n (a * b) = a * (starPnsDrazinInverse n (b * a)) ^ 2 * b :=
  starCline_starPnsDrazinInverse_left hn h₁ h₂ (h₁.trans h₂).symm

/-- Under $a b a = b a^2 = a^2 b$ and $1 \le n$, $(b a)^\diamond = b ((a b)^\diamond)^2 a$. -/
theorem starCline_mul_comm_starPnsDrazinInverse_right {n : ℕ} {a b : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * b) :
    starPnsDrazinInverse n (b * a) = b * (starPnsDrazinInverse n (a * b)) ^ 2 * a :=
  starCline_starPnsDrazinInverse_right hn h₁ h₂ (h₁.trans h₂).symm

end StarPnsCline

/-! ### Non-Vacuity Witness in $M_3(\mathbb{Q})$ -/

section StarClineWitness

/-- Joint noncommutative matrix witness in $M_3(\mathbb{Q})$ satisfying all hypotheses of Cline's
formula for $pns$-$*$-Drazin inverses (and its $b = c$ specialization) with $a b \ne b a$,
$b \ne c$, $b a \ne a c$, and nontrivial spectral projection $E_{00}$ for every $n \ge 1$. -/
theorem exists_joint_witness_starCline :
    ∃ a b c : Matrix (Fin 3) (Fin 3) ℚ,
      a * b ≠ b * a ∧ b ≠ c ∧ b * a ≠ a * c ∧
      (a * b * a = b * a ^ 2 ∧ b * a ^ 2 = a ^ 2 * c ∧ a ^ 2 * c = a * c * a) ∧
      (a * b * a = b * a ^ 2 ∧ b * a ^ 2 = a ^ 2 * b) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        IsStarPnsDrazinInvertible n (b * a) ∧ IsStarPnsDrazinInvertible n (a * c) ∧
        IsStarPnsDrazinInvertible n (a * b) ∧
        pnsSpectralIdem n (b * a) ≠ 0 ∧ pnsSpectralIdem n (b * a) ≠ 1 ∧
        pnsSpectralIdem n (b * a) =
          (Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0) ∧
        pnsSpectralIdem n (a * c) = pnsSpectralIdem n (b * a) ∧
        pnsSpectralIdem n (a * b) = pnsSpectralIdem n (b * a) := by
  let a : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun
    | 0, 0 => 1
    | 1, 2 => 1
    | _, _ => 0
  let b : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun
    | 0, 0 => 1
    | 2, 2 => 1
    | _, _ => 0
  let c : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun
    | 0, 0 => 1
    | 2, 2 => 2
    | _, _ => 0
  let E : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0
  have hba_eq : b * a = E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, E, Matrix.mul_apply, Fin.sum_univ_three]
  have h_a2 : a ^ 2 = E := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, E, Matrix.mul_apply, Fin.sum_univ_three]
  have h_aba : a * b * a = E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, E, Matrix.mul_apply, Fin.sum_univ_three]
  have h_ba2 : b * a ^ 2 = E := by
    rw [h_a2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, E, Matrix.mul_apply]
  have h_a2c : a ^ 2 * c = E := by
    rw [h_a2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [c, E, Matrix.mul_apply]
  have h_aca : a * c * a = E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, c, E, Matrix.mul_apply, Fin.sum_univ_three]
  have h_a2b : a ^ 2 * b = E := by
    rw [h_a2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, E, Matrix.mul_apply]
  have h1 : a * b * a = b * a ^ 2 := h_aba.trans h_ba2.symm
  have h2 : b * a ^ 2 = a ^ 2 * c := h_ba2.trans h_a2c.symm
  have h3 : a ^ 2 * c = a * c * a := h_a2c.trans h_aca.symm
  have h2' : b * a ^ 2 = a ^ 2 * b := h_ba2.trans h_a2b.symm
  have hE_idem : IsIdempotentElem E := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply]
  have hE_proj : IsStarProjection E := by
    refine isStarProjection_iff'.mpr ⟨hE_idem.eq, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.transpose_apply]
  have hab_nba : a * b ≠ b * a := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    simp [a, b, Matrix.mul_apply, Fin.sum_univ_three] at h12
  have hbc : b ≠ c := by
    intro h
    have h22 := congrFun (congrFun h 2) 2
    simp [b, c] at h22
  have hba_nac : b * a ≠ a * c := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_three] at h12
  have hE_ne0 : E ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; simp [E] at h00
  have hE_ne1 : E ≠ 1 := by
    intro h; have h11 := congrFun (congrFun h 1) 1; simp [E] at h11
  refine ⟨a, b, c, hab_nba, hbc, hba_nac, ⟨h1, h2, h3⟩, ⟨h1, h2'⟩, fun {n} hn ↦ ?_⟩
  have hba_star : IsStarPnsDrazinInvertible n (b * a) := by
    rw [hba_eq]
    exact (IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn hE_idem).mpr hE_proj
  have hac_star : IsStarPnsDrazinInvertible n (a * c) :=
    (starCline_isStarPnsDrazinInvertible_iff hn h1 h2 h3).mpr hba_star
  have hab_star : IsStarPnsDrazinInvertible n (a * b) :=
    (starCline_mul_comm_isStarPnsDrazinInvertible_iff hn h1 h2').mpr hba_star
  have hba_inv_eq : pnsDrazinInverse n (b * a) = E := by
    rw [hba_eq]; exact pnsDrazinInverse_of_isIdempotentElem hE_idem hn
  have hpi_ba : pnsSpectralIdem n (b * a) = E := by
    rw [hba_eq]; exact pnsSpectralIdem_of_isIdempotentElem hE_idem hn
  have hpi_ac : pnsSpectralIdem n (a * c) = E := by
    rw [pnsSpectralIdem_def, ← hac_star.starPnsDrazinInverse_eq_pnsDrazinInverse,
      starCline_starPnsDrazinInverse_left hn h1 h2 h3,
      hba_star.starPnsDrazinInverse_eq_pnsDrazinInverse, hba_inv_eq, sq, hE_idem.eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, c, E, Matrix.mul_apply, Fin.sum_univ_three]
  have hpi_ab : pnsSpectralIdem n (a * b) = E := by
    rw [pnsSpectralIdem_def, ← hab_star.starPnsDrazinInverse_eq_pnsDrazinInverse,
      starCline_mul_comm_starPnsDrazinInverse_left hn h1 h2',
      hba_star.starPnsDrazinInverse_eq_pnsDrazinInverse, hba_inv_eq, sq, hE_idem.eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, E, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hba_star, hac_star, hab_star, hpi_ba ▸ hE_ne0, hpi_ba ▸ hE_ne1, hpi_ba,
    hpi_ac.trans hpi_ba.symm, hpi_ab.trans hpi_ba.symm⟩

end StarClineWitness

end Papers.arxiv_2312_02347
