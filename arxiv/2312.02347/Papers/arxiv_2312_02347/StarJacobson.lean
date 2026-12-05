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

public import Papers.arxiv_2312_02347.StarCline

import TauCeti.RingTheory.Jacobson.Basic

/-!
# Extended Jacobson's Lemma for $pns$-Drazin and $pns$-$*$-Drazin Inverses

This module formalizes the second half of Section 3 of Jian Cui, Peter Danchev, and Yuedi Zeng's
*Some New Results on Pseudo $n$-Strong Drazin Inverses in Rings* (`arXiv:2312.02347v1`,
*J. Algebra Appl.*, 2025), strictly inside `namespace Papers.arxiv_2312_02347` and proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_02347.isUnit_one_sub_mul_one_sub_pnsSpectralIdem_mul_sum`,
  `Papers.arxiv_2312_02347.one_sub_pnsSpectralIdem_mul_pow_three_mul_ringInverse`,
  `Papers.arxiv_2312_02347.mem_bicommutant_ringInverse_one_sub_sum`,
  `Papers.arxiv_2312_02347.jacobsonLemma_isPnsDrazinInvertible_iff`,
  `Papers.arxiv_2312_02347.jacobsonLemma_pnsDrazinInverse_right`,
  `Papers.arxiv_2312_02347.jacobsonLemma_pnsDrazinInverse_left`: extended Jacobson's lemma for
  $pns$-Drazin inverses under $a b a = a c a$, together with unit-inversion helpers and explicit
  formulas for $(1 - a c)^{\textcircled{D}}$ and $(1 - b a)^{\textcircled{D}}$.
* `Papers.arxiv_2312_02347.starJacobsonFailure_example_trivialStar`,
  `Papers.arxiv_2312_02347.starJacobsonFailure_example_transpose`: $2 \times 2$ matrix
  counterexample over any nontrivial commutative ring showing Jacobson's lemma fails for
  $pns$-$*$-Drazin inverses.
* `Papers.arxiv_2312_02347.zmod6_erratum_remark_3_10_of_star_eq_id`,
  `Papers.arxiv_2312_02347.zmod6_erratum_remark_3_10`,
  `Papers.arxiv_2312_02347.zmod5_starPnsDrazin_not_one_sub`,
  `Papers.arxiv_2312_02347.rat_starPnsDrazin_not_one_sub`: refutation of the Remark 3.10(2)
  $\mathbb{Z}_6$ claim and valid repairs over $\mathbb{Z}_5$ and $\mathbb{Q}$ showing
  $a \in R^\diamond$ does not imply $1 - a \in R^\diamond$.
* `Papers.arxiv_2312_02347.starJacobson_isStarPnsDrazinInvertible_iff`,
  `Papers.arxiv_2312_02347.starJacobson_starPnsDrazinInverse_right`,
  `Papers.arxiv_2312_02347.starJacobson_starPnsDrazinInverse_left`,
  `Papers.arxiv_2312_02347.starJacobson_mul_comm_isStarPnsDrazinInvertible_iff`,
  `Papers.arxiv_2312_02347.starJacobson_mul_comm_starPnsDrazinInverse_right`,
  `Papers.arxiv_2312_02347.starJacobson_mul_comm_starPnsDrazinInverse_left`,
  `Papers.arxiv_2312_02347.exists_joint_witness_starJacobson`: extended Jacobson's lemma for
  $pns$-$*$-Drazin inverses under $a b a = b a^2 = a^2 c = a c a$, its $b = c$ specialization, and
  a noncommutative matrix joint witness in $M_3(\mathbb{Q})$.

## Source correspondence

* `main.tex` (`arXiv:2312.02347v1`, Section 3, lines 777–988):
  - Lemma (`\label{3-2}`, lines 777–924): `jacobsonLemma_isPnsDrazinInvertible_iff`,
    `jacobsonLemma_pnsDrazinInverse_right`, `jacobsonLemma_pnsDrazinInverse_left`.
  - Remark (1) (lines 928–936): `starJacobsonFailure_example_trivialStar`,
    `starJacobsonFailure_example_transpose`.
  - Remark (2) (lines 937–945): `zmod6_erratum_remark_3_10_of_star_eq_id`,
    `zmod6_erratum_remark_3_10`, `zmod5_starPnsDrazin_not_one_sub`, `rat_starPnsDrazin_not_one_sub`.
  - Theorem (`\label{525-2}`, lines 949–982): `starJacobson_isStarPnsDrazinInvertible_iff`,
    `starJacobson_starPnsDrazinInverse_right`, `starJacobson_starPnsDrazinInverse_left`.
  - Unlabelled Corollary (lines 986–988):
    `starJacobson_mul_comm_isStarPnsDrazinInvertible_iff`,
    `starJacobson_mul_comm_starPnsDrazinInverse_right`,
    `starJacobson_mul_comm_starPnsDrazinInverse_left`.

## Formalization Notes

* In `main.tex` (Remark (2), lines 937–945), the authors claim that
  in $R = \mathbb{Z}_6$ with trivial involution $* = \mathrm{id}_R$, $0$ and $1$ are the only
  projections and $1 - (-1) = 2$ is not $pns$-$*$-Drazin invertible at $n = 2$. However,
  $(3 : \mathbb{Z}_6)$ and $(4 : \mathbb{Z}_6)$ are nontrivial projections, and $2^2 = 4$ makes
  $(2 : \mathbb{Z}_6)$ $pns$-$*$-Drazin invertible at $n = 2$ with $2^\diamond = 2$ (indeed every
  element of $\mathbb{Z}_6$ satisfies $x^2 = x^4$ and is $pns$-$*$-Drazin invertible at $n = 2$;
  see `zmod6_erratum_remark_3_10`). Replacing $\mathbb{Z}_6$ by $\mathbb{Z}_5$
  (`zmod5_starPnsDrazin_not_one_sub`) or $\mathbb{Q}$ (`rat_starPnsDrazin_not_one_sub`) yields
  valid counterexamples where $\sqrt{J(R)} = \{0\}$, the only projections are $0$ and $1$,
  $-1 \in R^\diamond$ at $n = 2$, and $1 - (-1) = 2 \notin R^\diamond$.
-/

public section

namespace Papers.arxiv_2312_02347

/-! ### Algebraic and Unit-Inversion Helpers for Jacobson's Lemma -/

section JacobsonUnitHelpers
variable {R : Type*} [Ring R]

private lemma ringInverse_op (t : R) :
    Ring.inverse (MulOpposite.op t) = MulOpposite.op (Ring.inverse t) := by
  by_cases ht : IsUnit t
  · obtain ⟨u, rfl⟩ := ht
    let uop : Rᵐᵒᵖˣ :=
      ⟨MulOpposite.op (u : R), MulOpposite.op (↑u⁻¹ : R),
        by rw [← MulOpposite.op_mul, u.inv_mul, MulOpposite.op_one],
        by rw [← MulOpposite.op_mul, u.mul_inv, MulOpposite.op_one]⟩
    have huop : MulOpposite.op (u : R) = (uop : Rᵐᵒᵖ) := rfl
    rw [Ring.inverse_unit u, huop, Ring.inverse_unit uop]
    rfl
  · have hnop : ¬ IsUnit (MulOpposite.op t) := fun ⟨v, hv⟩ ↦ ht
      ⟨⟨MulOpposite.unop (v : Rᵐᵒᵖ), MulOpposite.unop (↑v⁻¹ : Rᵐᵒᵖ),
        by rw [← MulOpposite.unop_mul, v.inv_mul, MulOpposite.unop_one],
        by rw [← MulOpposite.unop_mul, v.mul_inv, MulOpposite.unop_one]⟩,
        congrArg MulOpposite.unop hv⟩
    rw [Ring.inverse_non_unit _ ht, Ring.inverse_non_unit _ hnop, MulOpposite.op_zero]

private lemma mul_sum_range_one_sub (r : R) (n : ℕ) :
    (1 - r) * (∑ i ∈ Finset.range n, r ^ i) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; noncomm_ring

private lemma sum_range_mul_one_sub (r : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; noncomm_ring

private lemma sum_range_three_eq (x : R) :
    ∑ i ∈ Finset.range 3, x ^ i = 1 + x + x ^ 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private lemma one_sub_mul_sum_range_three (x : R) :
    (1 - x) * ∑ i ∈ Finset.range 3, x ^ i = 1 - x ^ 3 :=
  mul_sum_range_one_sub x 3

private lemma sum_range_three_mem_bicommutant (x : R) :
    ∑ i ∈ Finset.range 3, x ^ i ∈ Set.centralizer (Set.centralizer ({1 - x} : Set R)) := by
  have hx_bic0 : 1 - (1 - x) ∈ Set.centralizer (Set.centralizer ({1 - x} : Set R)) :=
    sub_mem_bicommutant Set.one_mem_centralizer
      (Set.subset_centralizer_centralizer (Set.mem_singleton (1 - x)))
  have hx_bic : x ∈ Set.centralizer (Set.centralizer ({1 - x} : Set R)) := by
    simpa only [sub_sub_cancel] using hx_bic0
  rw [sum_range_three_eq]
  exact Set.add_mem_centralizer
    (Set.add_mem_centralizer Set.one_mem_centralizer hx_bic)
    (by rw [sq]; exact Set.mul_mem_centralizer hx_bic hx_bic)

/-- Whenever $1 - x \in R$ is $pns$-Drazin invertible at exponent $1 \le n$, the element
$1 - (1 - x) (1 - (1 - x)^\Pi) \sum_{i = 0}^{2} x^i$ is a two-sided unit in $R$. -/
theorem isUnit_one_sub_mul_one_sub_pnsSpectralIdem_mul_sum {n : ℕ} {x : R} (hn : 1 ≤ n)
    (hx : IsPnsDrazinInvertible n (1 - x)) :
    IsUnit (1 - (1 - x) * (1 - pnsSpectralIdem n (1 - x)) * ∑ i ∈ Finset.range 3, x ^ i) := by
  let α : R := 1 - x
  let αpi : R := 1 - pnsSpectralIdem n α
  let s : R := ∑ i ∈ Finset.range 3, x ^ i
  have hα_rad : α * αpi ∈ Ring.sqrtJacobson R :=
    ((isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff
      (isIdempotentElem_pnsSpectralIdem n α) hn).mp ⟨hx, rfl⟩).2.1
  have hαpi_bic : αpi ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    sub_mem_bicommutant Set.one_mem_centralizer (mem_bicommutant_pnsSpectralIdem n α)
  have hs_comm_α : Commute α s :=
    Ring.commute_of_mem_bicommutant (sum_range_three_mem_bicommutant x)
  have hs_comm_αpi : Commute αpi s :=
    (hαpi_bic s fun m hm ↦ by rw [Set.mem_singleton_iff.mp hm]; exact hs_comm_α.eq).symm
  exact Ring.isUnit_one_sub_of_mem_sqrtJacobson
    ((hs_comm_α.mul_left hs_comm_αpi).mul_mem_sqrtJacobson_left hα_rad)

/-- Absorption identity for the inverse unit factor $u = (1 - \alpha \alpha^\pi \sum_{i = 0}^{2}
x^i)^{-1}$: $\alpha^\pi x^3 u = \alpha^\pi$. -/
theorem one_sub_pnsSpectralIdem_mul_pow_three_mul_ringInverse {n : ℕ} {x : R} (hn : 1 ≤ n)
    (hx : IsPnsDrazinInvertible n (1 - x)) :
    let α : R := 1 - x
    let αpi : R := 1 - pnsSpectralIdem n α
    let u : R := Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, x ^ i)
    αpi * x ^ 3 * u = αpi := by
  intro α αpi u
  let s : R := ∑ i ∈ Finset.range 3, x ^ i
  let t : R := 1 - α * αpi * s
  have hu : IsUnit t := isUnit_one_sub_mul_one_sub_pnsSpectralIdem_mul_sum hn hx
  have hαpi_idem : IsIdempotentElem αpi := (isIdempotentElem_pnsSpectralIdem n α).one_sub
  have hcomm_αpi_α : Commute αpi α :=
    (Commute.one_left α).sub_left (commute_pnsSpectralIdem n α).symm
  have hαpi_t : αpi * t = αpi * x ^ 3 := by
    calc αpi * t = αpi - (αpi * α * αpi) * s := by
          dsimp only [t]; rw [mul_sub, mul_one]; simp only [mul_assoc]
      _ = αpi - (α * (αpi * αpi)) * s := by rw [hcomm_αpi_α.eq, mul_assoc α]
      _ = αpi - αpi * (α * s) := by
          rw [hαpi_idem.eq, hcomm_αpi_α.symm.eq, mul_assoc αpi α s]
      _ = αpi * (1 - α * s) := by rw [mul_sub, mul_one]
      _ = αpi * x ^ 3 := by
          dsimp only [α, s]; rw [one_sub_mul_sum_range_three, sub_sub_cancel]
  calc αpi * x ^ 3 * u = (αpi * t) * u := by rw [hαpi_t]
    _ = αpi := Ring.mul_inverse_cancel_right t αpi hu

/-- For $1 \le n$ and $1 - x$ $pns$-Drazin invertible, the unit inverse
$u = (1 - \alpha \alpha^\pi \sum_{i = 0}^{2} x^i)^{-1}$ lies in $\mathrm{comm}^2(1 - x)$. -/
theorem mem_bicommutant_ringInverse_one_sub_sum {n : ℕ} {x : R} (hn : 1 ≤ n)
    (hx : IsPnsDrazinInvertible n (1 - x)) :
    let α : R := 1 - x
    let αpi : R := 1 - pnsSpectralIdem n α
    Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, x ^ i) ∈
      Set.centralizer (Set.centralizer ({α} : Set R)) := by
  intro α αpi
  have hu := isUnit_one_sub_mul_one_sub_pnsSpectralIdem_mul_sum hn hx
  have hα_bic : α ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    Set.subset_centralizer_centralizer (Set.mem_singleton α)
  have hαpi_bic : αpi ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    sub_mem_bicommutant Set.one_mem_centralizer (mem_bicommutant_pnsSpectralIdem n α)
  have hs_bic : ∑ i ∈ Finset.range 3, x ^ i ∈
      Set.centralizer (Set.centralizer ({α} : Set R)) :=
    sum_range_three_mem_bicommutant x
  exact Ring.mem_bicommutant_ringInverse hu
    (sub_mem_bicommutant Set.one_mem_centralizer
      (Set.mul_mem_centralizer (Set.mul_mem_centralizer hα_bic hαpi_bic) hs_bic))

end JacobsonUnitHelpers

/-! ### Extended Jacobson's Lemma for $pns$-Drazin Inverses (Lemma 3.9) -/

section JacobsonLemmaPns
variable {R : Type*} [Ring R]

private lemma mul_one_sub_ca_pow_eq {a b c : R} (h : a * b * a = a * c * a) (k : ℕ) :
    a * (1 - c * a) ^ k = a * (1 - b * a) ^ k ∧
      (b * a) * (1 - c * a) ^ k = (b * a) * (1 - b * a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha_step : a * (1 - c * a) ^ (k + 1) = a * (1 - b * a) ^ (k + 1) := by
      calc a * (1 - c * a) ^ (k + 1)
        _ = (a * (1 - c * a)) * (1 - c * a) ^ k := by rw [pow_succ', mul_assoc]
        _ = (a - a * c * a) * (1 - c * a) ^ k := by
            rw [mul_sub, mul_one, mul_assoc a c a, ← mul_assoc]
        _ = (a - a * b * a) * (1 - c * a) ^ k := by rw [h]
        _ = a * (1 - c * a) ^ k - a * ((b * a) * (1 - c * a) ^ k) := by noncomm_ring
        _ = a * (1 - b * a) ^ k - a * ((b * a) * (1 - b * a) ^ k) := by rw [ih.1, ih.2]
        _ = (a * (1 - b * a)) * (1 - b * a) ^ k := by noncomm_ring
        _ = a * (1 - b * a) ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
    have hba_step : (b * a) * (1 - c * a) ^ (k + 1) = (b * a) * (1 - b * a) ^ (k + 1) := by
      calc (b * a) * (1 - c * a) ^ (k + 1)
        _ = (b * a - b * (a * c * a)) * (1 - c * a) ^ k := by
            rw [pow_succ']; noncomm_ring
        _ = (b * a - b * (a * b * a)) * (1 - c * a) ^ k := by rw [h]
        _ = (1 - b * a) * ((b * a) * (1 - c * a) ^ k) := by noncomm_ring
        _ = (1 - b * a) * ((b * a) * (1 - b * a) ^ k) := by rw [ih.2]
        _ = (b * a) * (1 - b * a) ^ (k + 1) := by
            rw [← mul_assoc (1 - b * a), ((Commute.one_left (b * a)).sub_left
              (Commute.refl (b * a))).eq, mul_assoc, ← pow_succ']
    exact ⟨ha_step, hba_step⟩

private lemma one_sub_ac_pow_mul_eq {a c : R} (k : ℕ) :
    (1 - a * c) ^ k * a = a * (1 - c * a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (1 - a * c) ^ (k + 1) * a
      _ = (1 - a * c) ^ k * ((1 - a * c) * a) := by rw [pow_succ, mul_assoc]
      _ = ((1 - a * c) ^ k * a) * (1 - c * a) := by noncomm_ring
      _ = a * (1 - c * a) ^ (k + 1) := by rw [ih, mul_assoc, ← pow_succ]

private lemma jacobsonLemma_mp_and_formula {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) (hα : IsPnsDrazinInvertible n (1 - b * a)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * c
    let αpi : R := 1 - pnsSpectralIdem n α
    let u : R := Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, (b * a) ^ i)
    IsPnsDrazinInvertible n β ∧
      pnsDrazinInverse n β =
        1 - a * αpi * u * (b * a) ^ 2 * c + a * α * pnsDrazinInverse n α * c +
          a * pnsDrazinInverse n α * c * a * c ∧
      pnsSpectralIdem n β = 1 - a * αpi * u * (b * a) ^ 2 * c := by
  intro α β αpi u
  let αD : R := pnsDrazinInverse n α
  let x : R :=
    1 - a * αpi * u * (b * a) ^ 2 * c + a * α * αD * c + a * αD * c * a * c
  have hα_inv := hα.isPnsDrazinInverseOf_pnsDrazinInverse
  have hαpi_idem : IsIdempotentElem αpi := (isIdempotentElem_pnsSpectralIdem n α).one_sub
  have hu_bic : u ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    mem_bicommutant_ringInverse_one_sub_sum hn hα
  have hαpi_bic : αpi ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    sub_mem_bicommutant Set.one_mem_centralizer (mem_bicommutant_pnsSpectralIdem n α)
  have hαD_bic : αD ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    mem_bicommutant_pnsDrazinInverse n α
  have hba_mem_comm : b * a ∈ Set.centralizer ({α} : Set R) := by
    intro m hm; rw [Set.mem_singleton_iff.mp hm]
    dsimp only [α]; rw [mul_sub, sub_mul, mul_one, one_mul]
  have hcomm_ba_u : Commute (b * a) u := hu_bic (b * a) hba_mem_comm
  have hcomm_ba_αpi : Commute (b * a) αpi := hαpi_bic (b * a) hba_mem_comm
  have hcomm_ba_αD : Commute (b * a) αD := hαD_bic (b * a) hba_mem_comm
  have hαpi_abs : αpi * u * (b * a) ^ 3 = αpi := by
    rw [mul_assoc αpi u ((b * a) ^ 3), (hcomm_ba_u.symm.pow_right 3).eq, ← mul_assoc]
    exact one_sub_pnsSpectralIdem_mul_pow_three_mul_ringInverse hn hα
  have hba2_ca : (b * a) ^ 2 * (c * a) = (b * a) ^ 3 := by
    calc (b * a) ^ 2 * (c * a) = b * a * b * (a * c * a) := by rw [sq]; simp only [mul_assoc]
      _ = b * a * b * (a * b * a) := by rw [h]
      _ = (b * a) ^ 3 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; simp only [mul_assoc]
  have hcomm_step : ∀ y : R, Commute y β →
      y * (a * αpi * u * (b * a) ^ 2 * c) = (a * αpi * u * (b * a) ^ 2 * c) * y ∧
      y * (a * α * αD * c) = (a * α * αD * c) * y ∧
      y * (a * αD * c * a * c) = (a * αD * c * a * c) * y := by
    intro y hyβ
    have hyac : y * (a * c) = (a * c) * y := by
      have hy1 : y * (1 - a * c) = (1 - a * c) * y := hyβ.eq
      rw [mul_sub, sub_mul, mul_one, one_mul] at hy1
      exact sub_right_injective hy1
    let z : R := b * a * c * y * a
    have hz_mem : z ∈ Set.centralizer ({α} : Set R) := by
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      calc α * z
        _ = z - b * (a * b * a) * c * y * a := by
            dsimp only [α, z]; rw [sub_mul, one_mul]; simp only [mul_assoc]
        _ = z - b * (a * c * a) * c * y * a := by rw [h]
        _ = z - b * a * c * ((a * c) * y) * a := by simp only [mul_assoc]
        _ = z - b * a * c * (y * (a * c)) * a := by rw [hyac]
        _ = z - b * a * c * y * (a * c * a) := by simp only [mul_assoc]
        _ = z - b * a * c * y * (a * b * a) := by rw [← h]
        _ = z * α := by dsimp only [α, z]; rw [mul_sub, mul_one]; simp only [mul_assoc]
    have hya_ba2 : y * a * (b * a) ^ 2 = a * z := by
      calc y * a * (b * a) ^ 2
        _ = y * (a * b * a) * (b * a) := by rw [sq]; simp only [mul_assoc]
        _ = y * (a * c * a) * (b * a) := by rw [h]
        _ = (y * (a * c)) * (a * b * a) := by simp only [mul_assoc]
        _ = ((a * c) * y) * (a * c * a) := by rw [hyac, h]
        _ = (a * c) * (y * (a * c)) * a := by simp only [mul_assoc]
        _ = (a * c) * ((a * c) * y) * a := by rw [hyac]
        _ = (a * c * a) * c * y * a := by simp only [mul_assoc]
        _ = (a * b * a) * c * y * a := by rw [← h]
        _ = a * z := by simp only [z, mul_assoc]
    have hzc : z * c = (b * a) ^ 2 * c * y := by
      calc z * c
        _ = b * a * c * (y * (a * c)) := by simp only [z, mul_assoc]
        _ = b * a * c * ((a * c) * y) := by rw [hyac]
        _ = b * (a * c * a) * c * y := by simp only [mul_assoc]
        _ = b * (a * b * a) * c * y := by rw [← h]
        _ = (b * a) ^ 2 * c * y := by rw [sq]; simp only [mul_assoc]
    have h13 : y * (a * αpi * u * (b * a) ^ 2 * c) = (a * αpi * u * (b * a) ^ 2 * c) * y := by
      have hc1 : Commute ((b * a) ^ 2) (αpi * u) :=
        (hcomm_ba_αpi.pow_left 2).mul_right (hcomm_ba_u.pow_left 2)
      calc y * (a * αpi * u * (b * a) ^ 2 * c)
        _ = y * a * ((αpi * u) * (b * a) ^ 2) * c := by simp only [mul_assoc]
        _ = (y * a * (b * a) ^ 2) * (αpi * u) * c := by rw [hc1.symm.eq]; simp only [mul_assoc]
        _ = a * (z * (αpi * u)) * c := by rw [hya_ba2]; simp only [mul_assoc]
        _ = a * ((αpi * u) * z) * c := by
            rw [(Set.mul_mem_centralizer hαpi_bic hu_bic z hz_mem).symm]
        _ = a * (αpi * u) * (z * c) := by simp only [mul_assoc]
        _ = a * αpi * u * (b * a) ^ 2 * c * y := by rw [hzc]; simp only [mul_assoc]
    have hαpi_comm : y * (a * αpi * c) = (a * αpi * c) * y := by
      have hl : y * (a * αpi * c) = y * (a * αpi * u * (b * a) ^ 2 * c) * (a * c) := by
        calc y * (a * αpi * c)
          _ = y * a * (αpi * u * (b * a) ^ 3) * c := by rw [hαpi_abs]; simp only [mul_assoc]
          _ = y * a * αpi * u * ((b * a) ^ 2 * (c * a)) * c := by
              rw [hba2_ca]; simp only [mul_assoc]
          _ = y * (a * αpi * u * (b * a) ^ 2 * c) * (a * c) := by simp only [mul_assoc]
      have hr : (a * αpi * u * (b * a) ^ 2 * c) * (a * c) = a * αpi * c := by
        calc (a * αpi * u * (b * a) ^ 2 * c) * (a * c)
          _ = a * (αpi * u * ((b * a) ^ 2 * (c * a))) * c := by simp only [mul_assoc]
          _ = a * αpi * c := by rw [hba2_ca, hαpi_abs]
      calc y * (a * αpi * c)
        _ = (y * (a * αpi * u * (b * a) ^ 2 * c)) * (a * c) := hl
        _ = ((a * αpi * u * (b * a) ^ 2 * c) * y) * (a * c) := by rw [h13]
        _ = (a * αpi * u * (b * a) ^ 2 * c) * ((a * c) * y) := by rw [mul_assoc, hyac]
        _ = (a * αpi * c) * y := by rw [← mul_assoc, hr]
    have h14 : y * (a * α * αD * c) = (a * α * αD * c) * y := by
      have hαPi_eq : α * αD = 1 - αpi := by
        dsimp only [αpi, αD]; rw [pnsSpectralIdem_def n α, sub_sub_cancel]
      have hsplit : a * α * αD * c = a * c - a * αpi * c := by
        rw [mul_assoc a α αD, hαPi_eq]; noncomm_ring
      rw [hsplit, mul_sub, sub_mul, hyac, hαpi_comm]
    have h15 : y * (a * b * a * α * αD * c * a * c) =
        (a * b * a * α * αD * c * a * c) * y := by
      calc y * (a * b * a * α * αD * c * a * c)
        _ = (y * (a * c)) * (a * α * αD * c) * (a * c) := by rw [h]; simp only [mul_assoc]
        _ = (a * c) * (y * (a * α * αD * c)) * (a * c) := by rw [hyac]; simp only [mul_assoc]
        _ = (a * c) * ((a * α * αD * c) * y) * (a * c) := by rw [h14]
        _ = (a * c * a) * α * αD * c * (y * (a * c)) := by simp only [mul_assoc]
        _ = (a * b * a * α * αD * c * a * c) * y := by rw [hyac, ← h]; simp only [mul_assoc]
    have h16 : y * (a * b * a * (1 - α) * αD * c * a * c) =
        (a * b * a * (1 - α) * αD * c * a * c) * y := by
      have hrew : a * b * a * (1 - α) * αD * c * a * c = a * (b * a) ^ 2 * αD * c * a * c := by
        rw [show 1 - α = b * a by dsimp only [α]; abel, sq]; simp only [mul_assoc]
      have hstep : a * (b * a) ^ 2 * αD * c * a * c = a * (b * a) ^ 3 * αD * c := by
        calc a * (b * a) ^ 2 * αD * c * a * c
          _ = a * (((b * a) ^ 2 * αD) * (c * a)) * c := by simp only [mul_assoc]
          _ = a * ((αD * (b * a) ^ 2) * (c * a)) * c := by
              rw [(hcomm_ba_αD.pow_left 2).eq]
          _ = a * (αD * ((b * a) ^ 2 * (c * a))) * c := by simp only [mul_assoc]
          _ = a * (αD * (b * a) ^ 3) * c := by rw [hba2_ca]
          _ = a * (b * a) ^ 3 * αD * c := by
              rw [(hcomm_ba_αD.symm.pow_right 3).eq]; simp only [mul_assoc]
      have hba_bic : b * a ∈ Set.centralizer (Set.centralizer ({α} : Set R)) := by
        have h1 : 1 - α ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
          sub_mem_bicommutant Set.one_mem_centralizer
            (Set.subset_centralizer_centralizer (Set.mem_singleton α))
        have hba_eq : 1 - α = b * a := by dsimp only [α]; abel
        exact hba_eq ▸ h1
      have hz_comm : z * (b * a * αD) = (b * a * αD) * z :=
        Set.mul_mem_centralizer hba_bic hαD_bic z hz_mem
      rw [hrew, hstep]
      calc y * (a * (b * a) ^ 3 * αD * c)
        _ = (y * a * (b * a) ^ 2) * (b * a * αD) * c := by
            rw [show (b * a) ^ 3 = (b * a) ^ 2 * (b * a) from pow_succ (b * a) 2]
            simp only [mul_assoc]
        _ = a * (z * (b * a * αD)) * c := by rw [hya_ba2]; simp only [mul_assoc]
        _ = a * ((b * a * αD) * z) * c := by rw [hz_comm]
        _ = a * (b * a * αD) * (z * c) := by simp only [mul_assoc]
        _ = a * (b * a) * (αD * (b * a) ^ 2) * c * y := by rw [hzc]; simp only [mul_assoc]
        _ = a * (b * a) ^ 3 * αD * c * y := by
            rw [← (hcomm_ba_αD.pow_left 2).eq, mul_assoc a (b * a) ((b * a) ^ 2 * αD),
              ← mul_assoc (b * a) ((b * a) ^ 2) αD, ← pow_succ' (b * a) 2]
            simp only [mul_assoc]
    have h17 : y * (a * b * a * αD * c * a * c) = (a * b * a * αD * c * a * c) * y := by
      have heq : a * b * a * αD * c * a * c =
          a * b * a * α * αD * c * a * c + a * b * a * (1 - α) * αD * c * a * c := by
        noncomm_ring
      rw [heq, mul_add, add_mul, h15, h16]
    have h18 : y * (a * αD * c * a * c) = (a * αD * c * a * c) * y := by
      have hα_mul : y * (a * α * αD * c * a * c) = (a * α * αD * c * a * c) * y := by
        calc y * (a * α * αD * c * a * c)
          _ = (y * (a * α * αD * c)) * (a * c) := by simp only [mul_assoc]
          _ = (a * α * αD * c) * (y * (a * c)) := by rw [h14]; simp only [mul_assoc]
          _ = (a * α * αD * c * a * c) * y := by rw [hyac]; simp only [mul_assoc]
      have heq : a * αD * c * a * c =
          a * α * αD * c * a * c + a * b * a * αD * c * a * c := by
        dsimp only [α]; noncomm_ring
      rw [heq, mul_add, add_mul, hα_mul, h17]
    exact ⟨h13, h14, h18⟩
  have hx_bic : x ∈ Set.centralizer (Set.centralizer ({β} : Set R)) := by
    intro y hy
    obtain ⟨h13, h14, h18⟩ := hcomm_step y (hy β (Set.mem_singleton β)).symm
    dsimp only [x]
    rw [add_mul, add_mul, sub_mul, one_mul, mul_add, mul_add, mul_sub, mul_one,
      h13, h14, h18]
  have hβx_comm : Commute β x := Ring.commute_of_mem_bicommutant hx_bic
  have hT3_ac : (a * αD * c * a * c) * (a * c) = (a * c) * (a * αD * c * a * c) :=
    (hcomm_step (a * c) ((Commute.one_right (a * c)).sub_right (Commute.refl (a * c)))).2.2.symm
  have hxβ_eq : x * β = 1 - a * αpi * u * (b * a) ^ 2 * c := by
    have hT1_ac : (a * αpi * u * (b * a) ^ 2 * c) * (a * c) = a * αpi * c := by
      calc (a * αpi * u * (b * a) ^ 2 * c) * (a * c)
        _ = a * (αpi * u * ((b * a) ^ 2 * (c * a))) * c := by simp only [mul_assoc]
        _ = a * αpi * c := by rw [hba2_ca, hαpi_abs]
    have hαpi_add : a * αpi * c + a * α * αD * c = a * c := by
      have h1 : αpi + α * αD = 1 := by
        dsimp only [αpi, αD]; rw [pnsSpectralIdem_def n α, sub_add_cancel]
      calc a * αpi * c + a * α * αD * c = a * (αpi + α * αD) * c := by noncomm_ring
        _ = a * c := by rw [h1, mul_one]
    have hT3_diff : -((a * α * αD * c) * (a * c)) + (a * αD * c * a * c) -
        (a * αD * c * a * c) * (a * c) = 0 := by
      rw [hT3_ac]
      have hsub : -((a * α * αD * c) * (a * c)) + (a * αD * c * a * c) =
          a * (b * a) * αD * c * a * c := by
        dsimp only [α]; noncomm_ring
      calc -((a * α * αD * c) * (a * c)) + (a * αD * c * a * c) -
            (a * c) * (a * αD * c * a * c)
        _ = a * (b * a) * αD * c * a * c - (a * c) * (a * αD * c * a * c) := by rw [hsub]
        _ = (a * b * a - a * c * a) * αD * c * a * c := by noncomm_ring
        _ = 0 := by rw [h, sub_self]; simp only [zero_mul]
    dsimp only [x, β]
    rw [mul_sub, mul_one]
    calc (1 - a * αpi * u * (b * a) ^ 2 * c + a * α * αD * c + a * αD * c * a * c) -
          (1 - a * αpi * u * (b * a) ^ 2 * c + a * α * αD * c + a * αD * c * a * c) * (a * c)
      _ = 1 - a * αpi * u * (b * a) ^ 2 * c - a * c +
            ((a * αpi * u * (b * a) ^ 2 * c) * (a * c) + a * α * αD * c) +
            (-((a * α * αD * c) * (a * c)) + a * αD * c * a * c -
              (a * αD * c * a * c) * (a * c)) := by
          rw [add_mul, add_mul, sub_mul, one_mul]; abel
      _ = 1 - a * αpi * u * (b * a) ^ 2 * c := by
          rw [hT1_ac, hαpi_add, hT3_diff, add_zero, sub_add_cancel]
  have hxβx : x * β * x = x := by
    let T₁ : R := a * αpi * u * (b * a) ^ 2 * c
    have hT1_sq : T₁ * T₁ = T₁ := by
      calc T₁ * T₁
        _ = a * (αpi * u * ((b * a) ^ 2 * (c * a))) * αpi * u * (b * a) ^ 2 * c := by
            dsimp only [T₁]; simp only [mul_assoc]
        _ = a * (αpi * αpi) * u * (b * a) ^ 2 * c := by
            rw [hba2_ca, hαpi_abs]; simp only [mul_assoc]
        _ = T₁ := by dsimp only [T₁]; rw [hαpi_idem.eq]
    have hT1_T2 : T₁ * (a * α * αD * c) = 0 := by
      have h0 : αpi * (α * αD) = 0 := by
        dsimp only [αpi, αD]; rw [← pnsSpectralIdem_def n α]
        exact (isIdempotentElem_pnsSpectralIdem n α).one_sub_mul_self
      calc T₁ * (a * α * αD * c)
        _ = a * (αpi * u * ((b * a) ^ 2 * (c * a))) * (α * αD) * c := by
            dsimp only [T₁]; simp only [mul_assoc]
        _ = a * (αpi * (α * αD)) * c := by rw [hba2_ca, hαpi_abs, mul_assoc a αpi]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    have hT1_T3 : T₁ * (a * αD * c * a * c) = 0 := by
      have h0 : αpi * αD = 0 := by
        dsimp only [αpi, αD]
        rw [sub_mul, one_mul, pnsSpectralIdem_mul_pnsDrazinInverse, sub_self]
      calc T₁ * (a * αD * c * a * c)
        _ = a * (αpi * u * ((b * a) ^ 2 * (c * a))) * αD * c * a * c := by
            dsimp only [T₁]; simp only [mul_assoc]
        _ = a * (αpi * αD) * c * a * c := by rw [hba2_ca, hαpi_abs, mul_assoc a αpi αD]
        _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul, zero_mul]
    calc x * β * x
      _ = (1 - T₁) * (1 - T₁ + a * α * αD * c + a * αD * c * a * c) := by rw [hxβ_eq]
      _ = 1 - T₁ - T₁ + T₁ * T₁ + (a * α * αD * c - T₁ * (a * α * αD * c)) +
            (a * αD * c * a * c - T₁ * (a * αD * c * a * c)) := by noncomm_ring
      _ = x := by rw [hT1_sq, hT1_T2, hT1_T3]; dsimp only [x, T₁]; abel
  have hmem_rad : β ^ n - β * x ∈ Ring.sqrtJacobson R := by
    let w₁ : R := -c * ∑ i ∈ Finset.range n, (1 - a * c) ^ i
    let w : R := αpi * u * (b * a) ^ 2 * c + w₁
    have haw1 : a * w₁ = β ^ n - 1 := by
      have hs : (a * c) * ∑ i ∈ Finset.range n, (1 - a * c) ^ i = 1 - (1 - a * c) ^ n := by
        simpa only [sub_sub_cancel] using mul_sum_range_one_sub (1 - a * c) n
      calc a * w₁ = -((a * c) * ∑ i ∈ Finset.range n, (1 - a * c) ^ i) := by
            dsimp only [w₁]; rw [neg_mul, mul_neg, mul_assoc]
        _ = β ^ n - 1 := by dsimp only [β]; rw [hs]; abel
    have hw1a : w₁ * a = (1 - c * a) ^ n - 1 := by
      have hs : (c * a) * ∑ i ∈ Finset.range n, (1 - c * a) ^ i = 1 - (1 - c * a) ^ n := by
        simpa only [sub_sub_cancel] using mul_sum_range_one_sub (1 - c * a) n
      calc w₁ * a
        _ = -(c * (∑ i ∈ Finset.range n, (1 - a * c) ^ i * a)) := by
            dsimp only [w₁]; rw [neg_mul, neg_mul, mul_assoc, Finset.sum_mul]
        _ = -(c * ∑ i ∈ Finset.range n, a * (1 - c * a) ^ i) := by
            congr 2; exact Finset.sum_congr rfl fun i _ ↦ one_sub_ac_pow_mul_eq i
        _ = -((c * a) * ∑ i ∈ Finset.range n, (1 - c * a) ^ i) := by
            rw [← Finset.mul_sum, mul_assoc]
        _ = (1 - c * a) ^ n - 1 := by rw [hs]; abel
    have haw : a * w = β ^ n - x * β := by
      calc a * w = a * αpi * u * (b * a) ^ 2 * c + a * w₁ := by
            dsimp only [w]; rw [mul_add]; simp only [mul_assoc]
        _ = (1 - x * β) + (β ^ n - 1) := by rw [haw1, hxβ_eq, sub_sub_cancel]
        _ = β ^ n - x * β := by abel
    have hwa : w * a = (1 - c * a) ^ n - α * αD := by
      have hterm1 : (αpi * u * (b * a) ^ 2 * c) * a = αpi := by
        calc (αpi * u * (b * a) ^ 2 * c) * a
          _ = αpi * u * ((b * a) ^ 2 * (c * a)) := by simp only [mul_assoc]
          _ = αpi := by rw [hba2_ca, hαpi_abs]
      calc w * a = αpi + ((1 - c * a) ^ n - 1) := by dsimp only [w]; rw [add_mul, hterm1, hw1a]
        _ = (1 - c * a) ^ n - α * αD := by
            dsimp only [αpi, αD]; rw [pnsSpectralIdem_def n α]; abel
    let r : R := α ^ n - α * αD
    have hawa : a * (w * a) = a * r := by
      rw [hwa, mul_sub, mul_sub, (mul_one_sub_ca_pow_eq h n).1]
    have hr_comm_ba : Commute r (b * a) := by
      have h1 : Commute α (b * a) := (Commute.one_left (b * a)).sub_left (Commute.refl (b * a))
      exact (h1.pow_left n).sub_left (h1.mul_left hcomm_ba_αD.symm)
    have hr_factor : ∃ q : R, r = q * (b * a) := by
      have hαn : α ^ n - 1 = -(∑ i ∈ Finset.range n, α ^ i) * (b * a) := by
        have hs := sum_range_mul_one_sub α n
        rw [show 1 - α = b * a by dsimp only [α]; abel] at hs
        rw [← neg_sub 1 (α ^ n), ← hs, neg_mul]
      have hαpi_f : αpi = (αpi * u * (b * a) ^ 2) * (b * a) := by
        rw [mul_assoc (αpi * u), ← pow_succ (b * a) 2, hαpi_abs]
      refine ⟨-(∑ i ∈ Finset.range n, α ^ i) + αpi * u * (b * a) ^ 2, ?_⟩
      calc r = (α ^ n - 1) + αpi := by dsimp only [r, αpi, αD]; rw [pnsSpectralIdem_def n α]; abel
        _ = (-(∑ i ∈ Finset.range n, α ^ i) + αpi * u * (b * a) ^ 2) * (b * a) := by
            rw [add_mul, ← hαn, ← hαpi_f]
    obtain ⟨q, hq⟩ := hr_factor
    have hr_ca_ba : r * (c * a) = r * (b * a) := by
      have hbaca : (b * a) * (c * a) = (b * a) * (b * a) := by
        calc (b * a) * (c * a) = b * (a * c * a) := by simp only [mul_assoc]
          _ = b * (a * b * a) := by rw [h]
          _ = (b * a) * (b * a) := by simp only [mul_assoc]
      rw [hq, mul_assoc q (b * a) (c * a), hbaca, ← mul_assoc q]
    have hr_pow_ca : ∀ k : ℕ, r * (1 - c * a) ^ k = r * (1 - b * a) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hcomm_r_pow : Commute r ((1 - b * a) ^ k) :=
          ((Commute.one_right r).sub_right hr_comm_ba).pow_right k
        have hrcb : r * (1 - c * a) = r * (1 - b * a) := by
          rw [mul_sub, mul_sub, hr_ca_ba]
        calc r * (1 - c * a) ^ (k + 1)
          _ = (r * (1 - c * a) ^ k) * (1 - c * a) := by rw [pow_succ, ← mul_assoc]
          _ = (r * (1 - b * a) ^ k) * (1 - c * a) := by rw [ih]
          _ = (1 - b * a) ^ k * (r * (1 - c * a)) := by rw [hcomm_r_pow.eq, mul_assoc]
          _ = (1 - b * a) ^ k * (r * (1 - b * a)) := by rw [hrcb]
          _ = r * (1 - b * a) ^ (k + 1) := by
              rw [← mul_assoc, hcomm_r_pow.symm.eq, mul_assoc, ← pow_succ]
    have hrwa : r * (w * a) = r * r := by
      rw [hwa, mul_sub, mul_sub, hr_pow_ca n]
    have hpow_m : ∀ m : ℕ, (β ^ n - x * β) ^ (m + 1) = a * r ^ m * w := by
      intro m; induction m with
      | zero => simp [haw]
      | succ m ih =>
        calc (β ^ n - x * β) ^ (m + 2)
          _ = (β ^ n - x * β) ^ (m + 1) * (β ^ n - x * β) := pow_succ _ (m + 1)
          _ = (a * r ^ m * w) * (a * w) := by rw [ih, haw]
          _ = a * r ^ m * (w * a) * w := by simp only [mul_assoc]
          _ = a * r ^ (m + 1) * w := by
              cases m with
              | zero =>
                calc a * r ^ 0 * (w * a) * w
                  _ = (a * (w * a)) * w := by rw [pow_zero, mul_one, mul_assoc]
                  _ = a * r ^ (0 + 1) * w := by rw [hawa, zero_add, pow_one]
              | succ m' =>
                calc a * r ^ (m' + 1) * (w * a) * w
                  _ = a * r ^ m' * (r * (w * a)) * w := by
                      rw [pow_succ r m']; simp only [mul_assoc]
                  _ = a * r ^ m' * (r * r) * w := by rw [hrwa]
                  _ = a * r ^ (m' + 2) * w := by
                      rw [pow_succ r (m' + 1), pow_succ r m']; simp only [mul_assoc]
    obtain ⟨k, hk, hkJ⟩ := Ring.mem_sqrtJacobson_iff.mp hα_inv.pow_sub_mul_mem_sqrtJacobson
    refine Ring.mem_sqrtJacobson_iff.mpr ⟨k + 1, by omega, ?_⟩
    rw [hβx_comm.eq, hpow_m k]
    exact (Ring.jacobson R).mul_mem_right w ((Ring.jacobson R).mul_mem_left a hkJ)
  have hx_pns : IsPnsDrazinInverseOf n β x :=
    isPnsDrazinInverseOf_iff.mpr ⟨hx_bic, hxβx, hmem_rad⟩
  have hβ_inv : IsPnsDrazinInvertible n β := isPnsDrazinInvertible_iff.mpr ⟨x, hx_pns⟩
  refine ⟨hβ_inv, hx_pns.eq_pnsDrazinInverse.symm, ?_⟩
  rw [pnsSpectralIdem_def n β, ← hx_pns.eq_pnsDrazinInverse, hβx_comm.eq, hxβ_eq]

/-- **Extended Jacobson's lemma for $pns$-Drazin invertibility** (Lemma 3.9): if $a, b, c \in R$
satisfy $a b a = a c a$ and $1 \le n$, then $1 - b a$ is $pns$-Drazin invertible if and only if
$1 - a c$ is $pns$-Drazin invertible. -/
theorem jacobsonLemma_isPnsDrazinInvertible_iff {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) :
    IsPnsDrazinInvertible n (1 - b * a) ↔ IsPnsDrazinInvertible n (1 - a * c) := by
  refine ⟨fun hα ↦ (jacobsonLemma_mp_and_formula hn h hα).1, fun hβ ↦ ?_⟩
  have h_op : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
      MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
    simp only [← MulOpposite.op_mul, ← mul_assoc, h]
  have hβ_op : IsPnsDrazinInvertible n (1 - MulOpposite.op c * MulOpposite.op a) := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_sub]
    exact isPnsDrazinInvertible_op_iff.mpr hβ
  have hα_op := (jacobsonLemma_mp_and_formula hn h_op hβ_op).1
  rw [← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_sub] at hα_op
  exact isPnsDrazinInvertible_op_iff.mp hα_op

/-- Under $a b a = a c a$, $1 \le n$, and `IsPnsDrazinInvertible n (1 - b * a)`, explicit formula
for $(1 - a c)^{\textcircled{D}}$. -/
theorem jacobsonLemma_pnsDrazinInverse_right {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) (hα : IsPnsDrazinInvertible n (1 - b * a)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * c
    let αpi : R := 1 - pnsSpectralIdem n α
    let u : R := Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, (b * a) ^ i)
    pnsDrazinInverse n β =
      1 - a * αpi * u * (b * a) ^ 2 * c + a * α * pnsDrazinInverse n α * c +
        a * pnsDrazinInverse n α * c * a * c :=
  (jacobsonLemma_mp_and_formula hn h hα).2.1

/-- Under $a b a = a c a$, $1 \le n$, and `IsPnsDrazinInvertible n (1 - a * c)`, explicit formula
for $(1 - b a)^{\textcircled{D}}$. -/
theorem jacobsonLemma_pnsDrazinInverse_left {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h : a * b * a = a * c * a) (hβ : IsPnsDrazinInvertible n (1 - a * c)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * c
    let βpi : R := 1 - pnsSpectralIdem n β
    let v : R := Ring.inverse (1 - β * βpi * ∑ i ∈ Finset.range 3, (a * c) ^ i)
    pnsDrazinInverse n α =
      1 - b * βpi * v * (a * c) ^ 2 * a + b * β * pnsDrazinInverse n β * a +
        b * pnsDrazinInverse n β * a * b * a := by
  intro α β βpi v
  let βD : R := pnsDrazinInverse n β
  let s : R := ∑ i ∈ Finset.range 3, (a * c) ^ i
  have h_op : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
      MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
    simp only [← MulOpposite.op_mul, ← mul_assoc, h]
  have hβ_op : IsPnsDrazinInvertible n (1 - MulOpposite.op c * MulOpposite.op a) := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_sub]
    exact isPnsDrazinInvertible_op_iff.mpr hβ
  have hop := (jacobsonLemma_mp_and_formula hn h_op hβ_op).2.1
  have hsum_op : ∑ i ∈ Finset.range 3, (MulOpposite.op c * MulOpposite.op a) ^ i =
      MulOpposite.op s := by
    dsimp only [s]
    rw [sum_range_three_eq, sum_range_three_eq, ← MulOpposite.op_mul, ← MulOpposite.op_pow,
      ← MulOpposite.op_one, ← MulOpposite.op_add, ← MulOpposite.op_add]
  have hac_mem_comm : a * c ∈ Set.centralizer ({β} : Set R) := by
    intro m hm; rw [Set.mem_singleton_iff.mp hm]
    dsimp only [β]; rw [mul_sub, sub_mul, mul_one, one_mul]
  have hβpi_bic : βpi ∈ Set.centralizer (Set.centralizer ({β} : Set R)) :=
    sub_mem_bicommutant Set.one_mem_centralizer (mem_bicommutant_pnsSpectralIdem n β)
  have hv_bic : v ∈ Set.centralizer (Set.centralizer ({β} : Set R)) :=
    mem_bicommutant_ringInverse_one_sub_sum hn hβ
  have hβ_comm_βpi : Commute β βpi :=
    (Commute.one_right β).sub_right (commute_pnsSpectralIdem n β)
  have hs_comm_β : Commute β s :=
    Ring.commute_of_mem_bicommutant (sum_range_three_mem_bicommutant (a * c))
  have hs_comm_βpi : Commute βpi s :=
    (hβpi_bic s fun m hm ↦ by rw [Set.mem_singleton_iff.mp hm]; exact hs_comm_β.eq).symm
  have ht_comm_βpi : Commute (1 - β * βpi * s) βpi :=
    (Commute.one_left βpi).sub_left ((hβ_comm_βpi.mul_left (Commute.refl βpi)).mul_left
      hs_comm_βpi.symm)
  have hcomm_v_βpi : Commute v βpi :=
    commute_ringInverse_of_isUnit (isUnit_one_sub_mul_one_sub_pnsSpectralIdem_mul_sum hn hβ)
      ht_comm_βpi
  have hcomm_ac_βpi : Commute (a * c) βpi := hβpi_bic (a * c) hac_mem_comm
  have hcomm_ac_v : Commute (a * c) v := hv_bic (a * c) hac_mem_comm
  have hβ_op_eq : 1 - MulOpposite.op c * MulOpposite.op a = MulOpposite.op β := by
    rw [← MulOpposite.op_mul a c, ← MulOpposite.op_one, ← MulOpposite.op_sub]
  have hα_op_eq : 1 - MulOpposite.op a * MulOpposite.op b = MulOpposite.op α := by
    rw [← MulOpposite.op_mul b a, ← MulOpposite.op_one, ← MulOpposite.op_sub]
  have hac2_op : (MulOpposite.op c * MulOpposite.op a) ^ 2 = MulOpposite.op ((a * c) ^ 2) := by
    rw [← MulOpposite.op_mul a c, ← MulOpposite.op_pow]
  have hv_op : Ring.inverse (1 - (1 - MulOpposite.op c * MulOpposite.op a) *
      (1 - pnsSpectralIdem n (1 - MulOpposite.op c * MulOpposite.op a)) *
        ∑ i ∈ Finset.range 3, (MulOpposite.op c * MulOpposite.op a) ^ i) = MulOpposite.op v := by
    rw [hsum_op, hβ_op_eq, pnsSpectralIdem_op, ← MulOpposite.op_one, ← MulOpposite.op_sub,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub]
    have hcomm_rev : 1 - s * βpi * β = 1 - β * βpi * s := by
      calc 1 - s * βpi * β = 1 - (βpi * s) * β := by rw [hs_comm_βpi.symm.eq]
        _ = 1 - βpi * (β * s) := by rw [mul_assoc, hs_comm_β.symm.eq]
        _ = 1 - β * βpi * s := by rw [← mul_assoc, hβ_comm_βpi.symm.eq]
    rw [← mul_assoc s _ β, hcomm_rev, ringInverse_op]
  rw [hv_op, hα_op_eq, hβ_op_eq, hac2_op, pnsDrazinInverse_op, pnsDrazinInverse_op,
    pnsSpectralIdem_op] at hop
  have hop_eq : pnsDrazinInverse n α =
      1 - b * (a * c) ^ 2 * v * βpi * a + b * βD * β * a + b * a * b * βD * a := by
    apply MulOpposite.op_injective
    rw [hop]
    simp only [βpi, βD, MulOpposite.op_add, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul, mul_assoc]
  have hrearr1 : b * (a * c) ^ 2 * v * βpi * a = b * βpi * v * (a * c) ^ 2 * a := by
    calc b * (a * c) ^ 2 * v * βpi * a
      _ = b * ((a * c) ^ 2 * (v * βpi)) * a := by simp only [mul_assoc]
      _ = b * ((v * βpi) * (a * c) ^ 2) * a := by
          rw [((hcomm_ac_v.pow_left 2).mul_right (hcomm_ac_βpi.pow_left 2)).eq]
      _ = b * βpi * v * (a * c) ^ 2 * a := by rw [hcomm_v_βpi.eq]; simp only [mul_assoc]
  have hrearr2 : b * βD * β * a = b * β * βD * a := by
    rw [mul_assoc b βD β, (hβ.isPnsDrazinInverseOf_pnsDrazinInverse.commute).symm.eq,
      ← mul_assoc]
  have hrearr3 : b * a * b * βD * a = b * βD * a * b * a := by
    let d : R := a * b - a * c
    have hd_ac : d * (a * c) = 0 := by
      calc d * (a * c) = (a * b * a - a * c * a) * c := by dsimp only [d]; noncomm_ring
        _ = 0 := by rw [h, sub_self, zero_mul]
    have hd_β : d * β = d := by dsimp only [β]; rw [mul_sub, mul_one, hd_ac, sub_zero]
    have hd_a : d * a = 0 := by dsimp only [d]; rw [sub_mul, h, sub_self]
    have hβ_rad : β * βpi ∈ Ring.sqrtJacobson R :=
      ((isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff
        (isIdempotentElem_pnsSpectralIdem n β) hn).mp ⟨hβ, rfl⟩).2.1
    have hu_pi : IsUnit (1 - β * βpi) := Ring.isUnit_one_sub_of_mem_sqrtJacobson hβ_rad
    have hβpi_idem : IsIdempotentElem βpi := (isIdempotentElem_pnsSpectralIdem n β).one_sub
    have hd_βpi_zero : d * βpi * (1 - β * βpi) = 0 := by
      calc d * βpi * (1 - β * βpi)
        _ = d * βpi - d * (βpi * β) * βpi := by rw [mul_sub, mul_one]; simp only [mul_assoc]
        _ = d * βpi - (d * β) * (βpi * βpi) := by rw [hβ_comm_βpi.symm.eq]; simp only [mul_assoc]
        _ = 0 := by rw [hd_β, hβpi_idem.eq, sub_self]
    have hd_βpi : d * βpi = 0 := by
      calc d * βpi = (d * βpi * (1 - β * βpi)) * Ring.inverse (1 - β * βpi) := by
            rw [mul_assoc, Ring.mul_inverse_cancel _ hu_pi, mul_one]
        _ = 0 := by rw [hd_βpi_zero, zero_mul]
    have hd_βD : d * βD = d := by
      have h1 : d * (β * βD) = d := by
        calc d * (β * βD) = d * (1 - βpi) := by
              dsimp only [βpi, βD]; rw [pnsSpectralIdem_def n β, sub_sub_cancel]
          _ = d := by rw [mul_sub, mul_one, hd_βpi, sub_zero]
      calc d * βD = (d * β) * βD := by rw [hd_β]
        _ = d := by rw [mul_assoc, h1]
    have hab_βD_a : a * b * βD * a = a * c * βD * a := by
      have h0 : d * βD * a = 0 := by rw [hd_βD, hd_a]
      have hdiff : a * b * βD * a - a * c * βD * a = 0 := by
        calc a * b * βD * a - a * c * βD * a = d * βD * a := by dsimp only [d]; noncomm_ring
          _ = 0 := h0
      exact sub_eq_zero.mp hdiff
    have hcomm_ac_βD : Commute (a * c) βD :=
      mem_bicommutant_pnsDrazinInverse n β (a * c) hac_mem_comm
    calc b * a * b * βD * a
      _ = b * (a * b * βD * a) := by simp only [mul_assoc]
      _ = b * (a * c * βD * a) := by rw [hab_βD_a]
      _ = b * (βD * (a * c * a)) := by rw [hcomm_ac_βD.eq]; simp only [mul_assoc]
      _ = b * βD * a * b * a := by rw [← h]; simp only [mul_assoc]
  rw [hop_eq, hrearr1, hrearr2, hrearr3]

end JacobsonLemmaPns

/-! ### Failure of Jacobson's Lemma for $pns$-$*$-Drazin Inverses (Remark 3.10) -/

section Remark310

/-- Over any nontrivial commutative $*$-ring with trivial involution, the matrices
$A = \begin{pmatrix} 0 & 0 \\ 1 & 1 \end{pmatrix}$ and
$B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ satisfy that $1 - A B$ is a star projection
(hence $pns$-$*$-Drazin invertible for all $1 \le n$), whereas $1 - B A$ is idempotent but not a
star projection (hence not $pns$-$*$-Drazin invertible for any $1 \le n$). -/
theorem starJacobsonFailure_example_trivialStar {S : Type*} [CommRing S] [Nontrivial S]
    [StarRing S] [TrivialStar S] :
    let A := clineFailureMatrixA S
    let B := clineFailureMatrixB S
    IsIdempotentElem (1 - A * B) ∧ IsIdempotentElem (1 - B * A) ∧
      IsStarProjection (1 - A * B) ∧
      (∀ {n : ℕ}, 1 ≤ n → IsStarPnsDrazinInvertible n (1 - A * B)) ∧
      ¬ IsStarProjection (1 - B * A) ∧
      (∀ {n : ℕ}, 1 ≤ n → ¬ IsStarPnsDrazinInvertible n (1 - B * A)) := by
  dsimp only
  obtain ⟨hAB_idem, hBA_idem, hAB_proj, _, hBA_nproj, _⟩ :=
    clineFailure_example_trivialStar (S := S)
  let A := clineFailureMatrixA S
  let B := clineFailureMatrixB S
  have h1AB_idem : IsIdempotentElem (1 - A * B) := hAB_idem.one_sub
  have h1BA_idem : IsIdempotentElem (1 - B * A) := hBA_idem.one_sub
  have h1AB_proj : IsStarProjection (1 - A * B) :=
    isStarProjection_iff'.mpr
      ⟨h1AB_idem.eq, by rw [star_sub, star_one, hAB_proj.isSelfAdjoint.star_eq]⟩
  have h1BA_nproj : ¬ IsStarProjection (1 - B * A) := by
    intro hproj
    have hstar : star (B * A) = B * A := by
      have hs := hproj.isSelfAdjoint.star_eq
      rw [star_sub, star_one] at hs
      exact sub_right_injective hs
    exact hBA_nproj (isStarProjection_iff'.mpr ⟨hBA_idem.eq, hstar⟩)
  exact ⟨h1AB_idem, h1BA_idem, h1AB_proj,
    fun hn ↦ (IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn h1AB_idem).mpr
      h1AB_proj,
    h1BA_nproj,
    fun hn hinv ↦ h1BA_nproj
      ((IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn h1BA_idem).mp hinv)⟩

/-- Transpose-involution counterexample to Jacobson's lemma for $pns$-$*$-Drazin inverses on
$M_2(S)$ using `starRingOfComm` for any nontrivial commutative ring $S$. -/
theorem starJacobsonFailure_example_transpose {S : Type*} [CommRing S] [Nontrivial S] :
    let _ : StarRing S := starRingOfComm
    let A := clineFailureMatrixA S
    let B := clineFailureMatrixB S
    IsIdempotentElem (1 - A * B) ∧ IsIdempotentElem (1 - B * A) ∧
      IsStarProjection (1 - A * B) ∧
      (∀ {n : ℕ}, 1 ≤ n → IsStarPnsDrazinInvertible n (1 - A * B)) ∧
      ¬ IsStarProjection (1 - B * A) ∧
      (∀ {n : ℕ}, 1 ≤ n → ¬ IsStarPnsDrazinInvertible n (1 - B * A)) := by
  dsimp only
  let _ : StarRing S := starRingOfComm
  have _ : TrivialStar S := ⟨fun _ ↦ rfl⟩
  exact starJacobsonFailure_example_trivialStar

/-- Refutation of Remark 3.10(2) on $\mathbb{Z}_6$ for any `StarRing (ZMod 6)` with trivial
involution: $\sqrt{J(\mathbb{Z}_6)} = \{0\}$, yet $3$ and $4$ are nontrivial projections, and
every element of $\mathbb{Z}_6$ (in particular $1 - (-1) = 2$, with $2^\diamond = 2$) is
$pns$-$*$-Drazin invertible at $n = 2$. -/
theorem zmod6_erratum_remark_3_10_of_star_eq_id (inst : StarRing (ZMod 6))
    (hstar : let _ := inst; ∀ x : ZMod 6, star x = x) :
    let _ := inst
    Ring.sqrtJacobson (ZMod 6) = {0} ∧
    (IsStarProjection (3 : ZMod 6) ∧ (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1) ∧
    (IsStarProjection (4 : ZMod 6) ∧ (4 : ZMod 6) ≠ 0 ∧ (4 : ZMod 6) ≠ 1) ∧
    IsStarPnsDrazinInvertible 2 (-1 : ZMod 6) ∧
    IsStarPnsDrazinInvertible 2 (1 - (-1 : ZMod 6)) ∧
    starPnsDrazinInverse 2 (1 - (-1 : ZMod 6)) = (2 : ZMod 6) ∧
    (∀ x : ZMod 6, IsStarPnsDrazinInvertible 2 x) := by
  dsimp only
  let _ := inst
  have hsqrt : Ring.sqrtJacobson (ZMod 6) = {0} := by
    ext x
    simp only [Ring.mem_sqrtJacobson_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun h0 ↦ ⟨1, le_rfl, by simp [h0]⟩⟩
    have hpow_bot : x ^ k = 0 :=
      (by decide : ∀ z : ZMod 6, (∀ y : ZMod 6, IsUnit (1 + y * z)) → z = 0) (x ^ k)
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxk)
    have hcube : ∀ z : ZMod 6, z ^ 3 = z := by decide
    have hodd : ∀ m : ℕ, x ^ (2 * m + 1) = x := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by omega, pow_add]
        calc x ^ (2 * m + 1) * x ^ 2 = x * x ^ 2 := by rw [ih]
          _ = x ^ 3 := by rw [← pow_succ']
          _ = x := hcube x
    have hk_eq : x ^ (2 * k + 1) = 0 := by
      rw [show 2 * k + 1 = k + (k + 1) from by omega, pow_add, hpow_bot, zero_mul]
    exact (hodd k).symm.trans hk_eq
  have h3_proj : IsStarProjection (3 : ZMod 6) :=
    isStarProjection_iff'.mpr ⟨by decide, hstar 3⟩
  have h4_proj : IsStarProjection (4 : ZMod 6) :=
    isStarProjection_iff'.mpr ⟨by decide, hstar 4⟩
  have hall : ∀ x : ZMod 6, IsStarPnsDrazinInvertible 2 x := by
    intro x
    have hx2_idem : x ^ 2 * x ^ 2 = x ^ 2 :=
      (by decide : ∀ z : ZMod 6, z ^ 2 * z ^ 2 = z ^ 2) x
    have hx2_proj : IsStarProjection (x ^ 2) :=
      isStarProjection_iff'.mpr ⟨hx2_idem, hstar (x ^ 2)⟩
    refine (isStarPnsDrazinInvertible_iff_exists_isStarProjection (by decide : 1 ≤ 2)).mpr
      ⟨x ^ 2, hx2_proj, fun c _ ↦ mul_comm c (x ^ 2), ?_⟩
    rw [sub_self]; exact Ring.zero_mem_sqrtJacobson
  have h2_inv : IsStarPnsDrazinInverseOf 2 (1 - (-1 : ZMod 6)) (2 : ZMod 6) := by
    have h12 : (1 - (-1 : ZMod 6)) = (2 : ZMod 6) := by decide
    rw [h12]
    refine isStarPnsDrazinInverseOf_iff.mpr
      ⟨Set.subset_centralizer_centralizer (Set.mem_singleton _), by decide, hstar _, ?_⟩
    rw [show (2 : ZMod 6) ^ 2 - 2 * 2 = 0 by decide]
    exact Ring.zero_mem_sqrtJacobson
  exact ⟨hsqrt, ⟨h3_proj, by decide, by decide⟩, ⟨h4_proj, by decide, by decide⟩,
    hall (-1), hall (1 - (-1 : ZMod 6)), h2_inv.eq_starPnsDrazinInverse.symm, hall⟩

/-- Specialized refutation of Remark 3.10(2) on $\mathbb{Z}_6$ with `starRingOfComm`. -/
theorem zmod6_erratum_remark_3_10 :
    let _ : StarRing (ZMod 6) := starRingOfComm
    Ring.sqrtJacobson (ZMod 6) = {0} ∧
    (IsStarProjection (3 : ZMod 6) ∧ (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1) ∧
    (IsStarProjection (4 : ZMod 6) ∧ (4 : ZMod 6) ≠ 0 ∧ (4 : ZMod 6) ≠ 1) ∧
    IsStarPnsDrazinInvertible 2 (-1 : ZMod 6) ∧
    IsStarPnsDrazinInvertible 2 (1 - (-1 : ZMod 6)) ∧
    starPnsDrazinInverse 2 (1 - (-1 : ZMod 6)) = (2 : ZMod 6) ∧
    (∀ x : ZMod 6, IsStarPnsDrazinInvertible 2 x) := by
  dsimp only
  let _ : StarRing (ZMod 6) := starRingOfComm
  exact zmod6_erratum_remark_3_10_of_star_eq_id starRingOfComm (fun _ ↦ rfl)

/-- Valid finite repaired counterexample to $a \in R^\diamond \implies 1 - a \in R^\diamond$:
in $\mathbb{Z}_5$ with `starRingOfComm`, $\sqrt{J(\mathbb{Z}_5)} = \{0\}$, the only projections
are $0$ and $1$, $-1$ is $pns$-$*$-Drazin invertible at $n = 2$, and $1 - (-1) = 2$ is not. -/
theorem zmod5_starPnsDrazin_not_one_sub :
    let _ : StarRing (ZMod 5) := starRingOfComm
    Ring.sqrtJacobson (ZMod 5) = {0} ∧
    (∀ p : ZMod 5, IsStarProjection p → p = 0 ∨ p = 1) ∧
    IsStarPnsDrazinInvertible 2 (-1 : ZMod 5) ∧
    ¬ IsStarPnsDrazinInvertible 2 (1 - (-1 : ZMod 5)) := by
  dsimp only
  let _ : StarRing (ZMod 5) := starRingOfComm
  have hsqrt : Ring.sqrtJacobson (ZMod 5) = {0} := by
    ext x
    simp only [Ring.mem_sqrtJacobson_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun h0 ↦ ⟨1, le_rfl, by simp [h0]⟩⟩
    have hpow_bot : x ^ k = 0 :=
      (by decide : ∀ z : ZMod 5, (∀ y : ZMod 5, IsUnit (1 + y * z)) → z = 0) (x ^ k)
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxk)
    have hflt : ∀ z : ZMod 5, z ^ 5 = z := by decide
    have hstep : ∀ m : ℕ, x ^ (4 * m + 1) = x := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 from by omega, pow_add]
        calc x ^ (4 * m + 1) * x ^ 4 = x * x ^ 4 := by rw [ih]
          _ = x ^ 5 := by rw [← pow_succ']
          _ = x := hflt x
    have hk_eq : x ^ (4 * k + 1) = 0 := by
      rw [show 4 * k + 1 = k + (3 * k + 1) from by omega, pow_add, hpow_bot, zero_mul]
    exact (hstep k).symm.trans hk_eq
  have hproj : ∀ p : ZMod 5, IsStarProjection p → p = 0 ∨ p = 1 :=
    fun p hp ↦ (by decide : ∀ z : ZMod 5, z * z = z → z = 0 ∨ z = 1) p hp.isIdempotentElem.eq
  have hm1 : IsStarPnsDrazinInvertible 2 (-1 : ZMod 5) := by
    refine (isStarPnsDrazinInvertible_iff_exists_isStarProjection (by decide : 1 ≤ 2)).mpr
      ⟨1, IsStarProjection.one _, Set.one_mem_centralizer, ?_⟩
    rw [show (-1 : ZMod 5) ^ 2 - 1 = 0 by decide]
    exact Ring.zero_mem_sqrtJacobson
  have hnot2 : ¬ IsStarPnsDrazinInvertible 2 (1 - (-1 : ZMod 5)) := by
    intro hinv
    obtain ⟨p, hp, _, hsub⟩ :=
      (isStarPnsDrazinInvertible_iff_exists_isStarProjection (by decide : 1 ≤ 2)).mp hinv
    have hmem0 : (1 - (-1 : ZMod 5)) ^ 2 - p ∈ ({0} : Set (ZMod 5)) := hsqrt ▸ hsub
    have hpeq : p = (4 : ZMod 5) := by
      have heq := sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem0)
      rw [← heq]; decide
    rcases hproj p hp with rfl | rfl <;> exact absurd hpeq (by decide)
  exact ⟨hsqrt, hproj, hm1, hnot2⟩

/-- Valid characteristic-zero repaired counterexample over $\mathbb{Q}$:
$\sqrt{J(\mathbb{Q})} = \{0\}$, the only projections are $0$ and $1$, $-1 \in \mathbb{Q}^\diamond$
at $n = 2$, whereas $1 - (-1) = 2 \notin \mathbb{Q}^\diamond$ (indeed $2 \notin \mathbb{Q}^\diamond$
for every $1 \le n$). -/
theorem rat_starPnsDrazin_not_one_sub :
    Ring.sqrtJacobson ℚ = {0} ∧
    (∀ p : ℚ, IsStarProjection p → p = 0 ∨ p = 1) ∧
    IsStarPnsDrazinInvertible 2 (-1 : ℚ) ∧
    ¬ IsStarPnsDrazinInvertible 2 (1 - (-1 : ℚ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ¬ IsStarPnsDrazinInvertible n (2 : ℚ)) := by
  have hJ : Ring.jacobson ℚ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]
    by_contra hx0
    have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (-x⁻¹)
    rw [neg_mul, inv_mul_cancel₀ hx0, add_neg_cancel] at hu
    exact not_isUnit_zero hu
  have hsqrt : Ring.sqrtJacobson ℚ = {0} := by
    ext x
    simp only [Ring.mem_sqrtJacobson_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, _, hxk⟩ ↦ ?_, fun h0 ↦ ⟨1, le_rfl, by simp [h0]⟩⟩
    rw [hJ, Ideal.mem_bot] at hxk
    exact eq_zero_of_pow_eq_zero hxk
  have hproj : ∀ p : ℚ, IsStarProjection p → p = 0 ∨ p = 1 := by
    intro p hp
    have hp0 : p * (p - 1) = 0 := by linear_combination hp.isIdempotentElem.eq
    rcases mul_eq_zero.mp hp0 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  have hm1 : IsStarPnsDrazinInvertible 2 (-1 : ℚ) := by
    refine (isStarPnsDrazinInvertible_iff_exists_isStarProjection (by decide : 1 ≤ 2)).mpr
      ⟨1, IsStarProjection.one _, Set.one_mem_centralizer, ?_⟩
    rw [show (-1 : ℚ) ^ 2 - 1 = 0 by norm_num]
    exact Ring.zero_mem_sqrtJacobson
  have hnot_all : ∀ {n : ℕ}, 1 ≤ n → ¬ IsStarPnsDrazinInvertible n (2 : ℚ) := by
    intro n hn hinv
    obtain ⟨p, hp, _, hsub⟩ :=
      (isStarPnsDrazinInvertible_iff_exists_isStarProjection hn).mp hinv
    have hpeq : (2 : ℚ) ^ n = p :=
      sub_eq_zero.mp (Set.mem_singleton_iff.mp (hsqrt ▸ hsub))
    rcases hproj p hp with rfl | rfl
    · exact pow_ne_zero n (by norm_num) hpeq
    · have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
      linarith
  have hnot2 : ¬ IsStarPnsDrazinInvertible 2 (1 - (-1 : ℚ)) := by
    rw [show (1 - (-1 : ℚ)) = 2 by norm_num]
    exact hnot_all (by decide)
  exact ⟨hsqrt, hproj, hm1, hnot2, hnot_all⟩

end Remark310

/-! ### Extended Jacobson's Lemma for $pns$-$*$-Drazin Inverses (Theorem 3.11) -/

section StarJacobsonThm
variable {R : Type*} [Ring R] [StarRing R]

private lemma starJacobson_mp_and_spectral {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) (hα : IsStarPnsDrazinInvertible n (1 - b * a)) :
    IsStarPnsDrazinInvertible n (1 - a * c) ∧
      pnsSpectralIdem n (1 - a * c) = pnsSpectralIdem n (1 - b * a) := by
  let α : R := 1 - b * a
  let β : R := 1 - a * c
  let αpi : R := 1 - pnsSpectralIdem n α
  let u : R := Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, (b * a) ^ i)
  have h_aba_aca : a * b * a = a * c * a := h₁.trans (h₂.trans h₃)
  have hα_pns : IsPnsDrazinInvertible n α := hα.isPnsDrazinInvertible
  obtain ⟨hβ_pns, _, hβ_idem⟩ := jacobsonLemma_mp_and_formula hn h_aba_aca hα_pns
  have ha_comm_ba : Commute a (b * a) := by
    calc a * (b * a) = a * b * a := (mul_assoc a b a).symm
      _ = b * a ^ 2 := h₁
      _ = (b * a) * a := by rw [sq, mul_assoc]
  have ha_mem_comm : a ∈ Set.centralizer ({α} : Set R) := by
    intro m hm; rw [Set.mem_singleton_iff.mp hm]
    dsimp only [α]; rw [mul_sub, sub_mul, mul_one, one_mul, ha_comm_ba.eq]
  have hαpi_bic : αpi ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    sub_mem_bicommutant Set.one_mem_centralizer (mem_bicommutant_pnsSpectralIdem n α)
  have hu_bic : u ∈ Set.centralizer (Set.centralizer ({α} : Set R)) :=
    mem_bicommutant_ringInverse_one_sub_sum hn hα_pns
  have ha_comm_prod : a * (αpi * u) = (αpi * u) * a :=
    Set.mul_mem_centralizer hαpi_bic hu_bic a ha_mem_comm
  have hba2_ac : (b * a) ^ 2 * (a * c) = (b * a) ^ 3 := by
    calc (b * a) ^ 2 * (a * c) = (b * a) * b * (a ^ 2 * c) := by
          rw [sq, sq]; simp only [mul_assoc]
      _ = (b * a) * b * (a * b * a) := by rw [← h₂, ← h₁]
      _ = (b * a) ^ 3 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; simp only [mul_assoc]
  have hαpi_abs : αpi * u * (b * a) ^ 3 = αpi := by
    have hba_mem : b * a ∈ Set.centralizer ({α} : Set R) := by
      intro m hm; rw [Set.mem_singleton_iff.mp hm]
      dsimp only [α]; rw [mul_sub, sub_mul, mul_one, one_mul]
    have hcomm_ba_u : Commute (b * a) u := hu_bic (b * a) hba_mem
    rw [mul_assoc αpi u ((b * a) ^ 3), (hcomm_ba_u.symm.pow_right 3).eq, ← mul_assoc]
    exact one_sub_pnsSpectralIdem_mul_pow_three_mul_ringInverse hn hα_pns
  have hβpi_eq : pnsSpectralIdem n β = pnsSpectralIdem n α := by
    rw [hβ_idem]
    calc 1 - a * αpi * u * (b * a) ^ 2 * c
      _ = 1 - (a * (αpi * u)) * (b * a) ^ 2 * c := by simp only [mul_assoc]
      _ = 1 - (αpi * u) * (a * (b * a) ^ 2) * c := by rw [ha_comm_prod]; simp only [mul_assoc]
      _ = 1 - (αpi * u) * ((b * a) ^ 2 * a) * c := by rw [(ha_comm_ba.pow_right 2).eq]
      _ = 1 - αpi * u * ((b * a) ^ 2 * (a * c)) := by simp only [mul_assoc]
      _ = 1 - αpi := by rw [hba2_ac, hαpi_abs]
      _ = pnsSpectralIdem n α := by dsimp only [αpi]; abel
  have hstar_α :=
    (isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_star_pnsSpectralIdem.mp hα).2
  have hβ_star : IsStarPnsDrazinInvertible n β :=
    isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_star_pnsSpectralIdem.mpr
      ⟨hβ_pns, by rw [hβpi_eq, hstar_α]⟩
  exact ⟨hβ_star, hβpi_eq⟩

/-- **Extended Jacobson's lemma for $pns$-$*$-Drazin invertibility** (Theorem 3.11): if
$a, b, c \in R$ satisfy $a b a = b a^2 = a^2 c = a c a$ and $1 \le n$, then $1 - b a$ is
$pns$-$*$-Drazin invertible if and only if $1 - a c$ is $pns$-$*$-Drazin invertible. -/
theorem starJacobson_isStarPnsDrazinInvertible_iff {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) :
    IsStarPnsDrazinInvertible n (1 - b * a) ↔ IsStarPnsDrazinInvertible n (1 - a * c) := by
  refine ⟨fun hα ↦ (starJacobson_mp_and_spectral hn h₁ h₂ h₃ hα).1, fun hβ ↦ ?_⟩
  have h₁' : MulOpposite.op a * MulOpposite.op c * MulOpposite.op a =
      MulOpposite.op c * (MulOpposite.op a) ^ 2 := by
    simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← mul_assoc, h₃]
  have h₂' : MulOpposite.op c * (MulOpposite.op a) ^ 2 =
      (MulOpposite.op a) ^ 2 * MulOpposite.op b := by
    simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, h₂]
  have h₃' : (MulOpposite.op a) ^ 2 * MulOpposite.op b =
      MulOpposite.op a * MulOpposite.op b * MulOpposite.op a := by
    simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← mul_assoc, h₁]
  have hβ_op : IsStarPnsDrazinInvertible n (1 - MulOpposite.op c * MulOpposite.op a) := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_sub]
    exact isStarPnsDrazinInvertible_op_iff.mpr hβ
  have hα_op := (starJacobson_mp_and_spectral hn h₁' h₂' h₃' hβ_op).1
  rw [← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_sub] at hα_op
  exact isStarPnsDrazinInvertible_op_iff.mp hα_op

/-- Under $a b a = b a^2 = a^2 c = a c a$, $1 \le n$, and
`IsStarPnsDrazinInvertible n (1 - b * a)`, explicit formula for $(1 - a c)^\diamond$. -/
theorem starJacobson_starPnsDrazinInverse_right {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) (hα : IsStarPnsDrazinInvertible n (1 - b * a)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * c
    let αpi : R := 1 - α * starPnsDrazinInverse n α
    let u : R := Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, (b * a) ^ i)
    starPnsDrazinInverse n β =
      1 - a * αpi * u * (b * a) ^ 2 * c + a * α * starPnsDrazinInverse n α * c +
        a * starPnsDrazinInverse n α * c * a * c := by
  intro α β αpi u
  have hβ := (starJacobson_isStarPnsDrazinInvertible_iff hn h₁ h₂ h₃).mp hα
  have h_aba_aca : a * b * a = a * c * a := h₁.trans (h₂.trans h₃)
  have hform := jacobsonLemma_pnsDrazinInverse_right hn h_aba_aca hα.isPnsDrazinInvertible
  dsimp only [α, β, αpi, u]
  rw [hβ.starPnsDrazinInverse_eq_pnsDrazinInverse,
    hα.starPnsDrazinInverse_eq_pnsDrazinInverse, ← pnsSpectralIdem_def n (1 - b * a)]
  exact hform

/-- Under $a b a = b a^2 = a^2 c = a c a$, $1 \le n$, and
`IsStarPnsDrazinInvertible n (1 - a * c)`, explicit formula for $(1 - b a)^\diamond$. -/
theorem starJacobson_starPnsDrazinInverse_left {n : ℕ} {a b c : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * c)
    (h₃ : a ^ 2 * c = a * c * a) (hβ : IsStarPnsDrazinInvertible n (1 - a * c)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * c
    let βpi : R := 1 - β * starPnsDrazinInverse n β
    let v : R := Ring.inverse (1 - β * βpi * ∑ i ∈ Finset.range 3, (a * c) ^ i)
    starPnsDrazinInverse n α =
      1 - b * βpi * v * (a * c) ^ 2 * a + b * β * starPnsDrazinInverse n β * a +
        b * starPnsDrazinInverse n β * a * b * a := by
  intro α β βpi v
  have hα := (starJacobson_isStarPnsDrazinInvertible_iff hn h₁ h₂ h₃).mpr hβ
  have h_aba_aca : a * b * a = a * c * a := h₁.trans (h₂.trans h₃)
  have hform := jacobsonLemma_pnsDrazinInverse_left hn h_aba_aca hβ.isPnsDrazinInvertible
  dsimp only [α, β, βpi, v]
  rw [hα.starPnsDrazinInverse_eq_pnsDrazinInverse,
    hβ.starPnsDrazinInverse_eq_pnsDrazinInverse, ← pnsSpectralIdem_def n (1 - a * c)]
  exact hform

/-- Specialization of the extended Jacobson's lemma for $pns$-$*$-Drazin invertibility to two
elements ($b = c$): if $a b a = b a^2 = a^2 b$ and $1 \le n$, then $1 - b a$ is $pns$-$*$-Drazin
invertible if and only if $1 - a b$ is $pns$-$*$-Drazin invertible. -/
theorem starJacobson_mul_comm_isStarPnsDrazinInvertible_iff {n : ℕ} {a b : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * b) :
    IsStarPnsDrazinInvertible n (1 - b * a) ↔ IsStarPnsDrazinInvertible n (1 - a * b) :=
  starJacobson_isStarPnsDrazinInvertible_iff hn h₁ h₂ (h₁.trans h₂).symm

/-- Under $a b a = b a^2 = a^2 b$, $1 \le n$, and `IsStarPnsDrazinInvertible n (1 - b * a)`,
explicit formula for $(1 - a b)^\diamond$. -/
theorem starJacobson_mul_comm_starPnsDrazinInverse_right {n : ℕ} {a b : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * b)
    (hα : IsStarPnsDrazinInvertible n (1 - b * a)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * b
    let αpi : R := 1 - α * starPnsDrazinInverse n α
    let u : R := Ring.inverse (1 - α * αpi * ∑ i ∈ Finset.range 3, (b * a) ^ i)
    starPnsDrazinInverse n β =
      1 - a * αpi * u * (b * a) ^ 2 * b + a * α * starPnsDrazinInverse n α * b +
        a * starPnsDrazinInverse n α * b * a * b :=
  starJacobson_starPnsDrazinInverse_right hn h₁ h₂ (h₁.trans h₂).symm hα

/-- Under $a b a = b a^2 = a^2 b$, $1 \le n$, and `IsStarPnsDrazinInvertible n (1 - a * b)`,
explicit formula for $(1 - b a)^\diamond$. -/
theorem starJacobson_mul_comm_starPnsDrazinInverse_left {n : ℕ} {a b : R} (hn : 1 ≤ n)
    (h₁ : a * b * a = b * a ^ 2) (h₂ : b * a ^ 2 = a ^ 2 * b)
    (hβ : IsStarPnsDrazinInvertible n (1 - a * b)) :
    let α : R := 1 - b * a
    let β : R := 1 - a * b
    let βpi : R := 1 - β * starPnsDrazinInverse n β
    let v : R := Ring.inverse (1 - β * βpi * ∑ i ∈ Finset.range 3, (a * b) ^ i)
    starPnsDrazinInverse n α =
      1 - b * βpi * v * (a * b) ^ 2 * a + b * β * starPnsDrazinInverse n β * a +
        b * starPnsDrazinInverse n β * a * b * a :=
  starJacobson_starPnsDrazinInverse_left hn h₁ h₂ (h₁.trans h₂).symm hβ

end StarJacobsonThm

/-! ### Non-Vacuity Witness in $M_3(\mathbb{Q})$ -/

section StarJacobsonWitness

/-- Joint noncommutative matrix witness in $M_3(\mathbb{Q})$ satisfying all hypotheses of the
extended Jacobson's lemma for $pns$-$*$-Drazin inverses (and its $b = c$ specialization) with
$a b \ne b a$, $b \ne c$, $1 - b a \ne 1 - a c$, and nontrivial spectral projection $1 - E_{00}$
for every $1 \le n$. -/
theorem exists_joint_witness_starJacobson :
    ∃ a b c : Matrix (Fin 3) (Fin 3) ℚ,
      a * b ≠ b * a ∧ b ≠ c ∧ 1 - b * a ≠ 1 - a * c ∧
      (a * b * a = b * a ^ 2 ∧ b * a ^ 2 = a ^ 2 * c ∧ a ^ 2 * c = a * c * a) ∧
      (a * b * a = b * a ^ 2 ∧ b * a ^ 2 = a ^ 2 * b) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        IsStarPnsDrazinInvertible n (1 - b * a) ∧ IsStarPnsDrazinInvertible n (1 - a * c) ∧
        IsStarPnsDrazinInvertible n (1 - a * b) ∧
        pnsSpectralIdem n (1 - b * a) ≠ 0 ∧ pnsSpectralIdem n (1 - b * a) ≠ 1 ∧
        pnsSpectralIdem n (1 - b * a) =
          1 - (Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0) ∧
        pnsSpectralIdem n (1 - a * c) = pnsSpectralIdem n (1 - b * a) ∧
        pnsSpectralIdem n (1 - a * b) = pnsSpectralIdem n (1 - b * a) := by
  let a : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun
    | 0, 0 => 1
    | 1, 2 => 1
    | _, _ => 0
  let b : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun
    | 0, 0 => 1
    | 1, 1 => 1
    | _, _ => 0
  let c : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun
    | 0, 0 => 1
    | _, _ => 0
  let E : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0
  have hac_eq : a * c = E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, c, E, Matrix.mul_apply, Fin.sum_univ_three]
  have hab_eq : a * b = E := by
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
  have h1E_idem : IsIdempotentElem (1 - E) := hE_idem.one_sub
  have hE_proj : IsStarProjection E := by
    refine isStarProjection_iff'.mpr ⟨hE_idem.eq, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.transpose_apply]
  have h1E_proj : IsStarProjection (1 - E) :=
    isStarProjection_iff'.mpr
      ⟨h1E_idem.eq, by rw [star_sub, star_one, hE_proj.isSelfAdjoint.star_eq]⟩
  have hab_nba : a * b ≠ b * a := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    simp [a, b, Matrix.mul_apply, Fin.sum_univ_three] at h12
  have hbc : b ≠ c := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [b, c] at h11
  have h1ba_n1ac : 1 - b * a ≠ 1 - a * c := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_three] at h12
  have h1E_ne0 : 1 - E ≠ 0 := by
    intro h; have h11 := congrFun (congrFun h 1) 1; simp [E] at h11
  have h1E_ne1 : 1 - E ≠ 1 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; simp [E] at h00
  refine ⟨a, b, c, hab_nba, hbc, h1ba_n1ac, ⟨h1, h2, h3⟩, ⟨h1, h2'⟩, fun {n} hn ↦ ?_⟩
  have hac_star : IsStarPnsDrazinInvertible n (1 - a * c) := by
    rw [hac_eq]
    exact (IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn h1E_idem).mpr h1E_proj
  have hab_star : IsStarPnsDrazinInvertible n (1 - a * b) := by
    rw [hab_eq]
    exact (IsIdempotentElem.isStarPnsDrazinInvertible_iff_isStarProjection hn h1E_idem).mpr h1E_proj
  have hba_star : IsStarPnsDrazinInvertible n (1 - b * a) :=
    (starJacobson_isStarPnsDrazinInvertible_iff hn h1 h2 h3).mpr hac_star
  have hpi_ba : pnsSpectralIdem n (1 - b * a) = 1 - E := by
    have hsp := (starJacobson_mp_and_spectral hn h1 h2 h3 hba_star).2
    rw [← hsp, hac_eq]
    exact pnsSpectralIdem_of_isIdempotentElem h1E_idem hn
  have hpi_ac : pnsSpectralIdem n (1 - a * c) = 1 - E := by
    rw [hac_eq]; exact pnsSpectralIdem_of_isIdempotentElem h1E_idem hn
  have hpi_ab : pnsSpectralIdem n (1 - a * b) = 1 - E := by
    rw [hab_eq]; exact pnsSpectralIdem_of_isIdempotentElem h1E_idem hn
  exact ⟨hba_star, hac_star, hab_star, hpi_ba ▸ h1E_ne0, hpi_ba ▸ h1E_ne1, hpi_ba,
    hpi_ac.trans hpi_ba.symm, hpi_ab.trans hpi_ba.symm⟩

end StarJacobsonWitness

end Papers.arxiv_2312_02347
