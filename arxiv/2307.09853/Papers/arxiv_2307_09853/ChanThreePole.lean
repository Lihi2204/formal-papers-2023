module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.ChanLambert

/-!
# Three-Pole Partial Fraction Identity

Establishes the finite Lagrange partial-fraction identity over any commutative ring, the finite
three-pole $q$-Pochhammer identity, and the infinite three-pole partial-fraction expansion
`chan_three_pole_pf` (together with its ring-unit form `chan_three_pole_pf_unit`) in `K⸨X⸩`.

## Main declarations

* `Papers.arxiv_2307_09853.threePoleSingleFamily`: the bilateral summable family for the
  single-pole partial-fraction decomposition.
* `Papers.arxiv_2307_09853.threePoleSingleUnitFamily`: unit-valued ring form of
  `threePoleSingleFamily` over `R⸨X⸩`.
* `Papers.arxiv_2307_09853.chan_three_pole_pf_unit`: three-pole partial-fraction identity over
  `R⸨X⸩` for any commutative ring `R`.
* `Papers.arxiv_2307_09853.chan_three_pole_pf`: three-pole partial-fraction identity over `K⸨X⸩`
  for any field `K`.

## Source correspondence

`main.tex`: intermediate three-pole partial-fraction identity
underlying `\eqref{chan0}` (lines 605–611).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries Polynomial
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Finite Lagrange Partial-Fraction Identity Over a Commutative Ring -/

section FiniteLagrange

private lemma eq_zero_of_degree_lt_of_eval_unit {R ι : Type*} [CommRing R] [Nontrivial R]
    {S : Finset ι} {α : ι → R}
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (α i - α j)) :
    ∀ {P : R[X]}, P.degree < (S.card : WithBot ℕ) → (∀ i ∈ S, P.eval (α i) = 0) → P = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro P hdeg _
    rw [Finset.card_empty, Nat.cast_zero] at hdeg
    cases hp : P.degree with
    | bot => exact Polynomial.degree_eq_bot.mp hp
    | coe d =>
      rw [hp] at hdeg
      exact absurd hdeg (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
  | @insert x s hx ih =>
    intro P hdeg heval
    have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr (heval x (Finset.mem_insert_self x s))
    have hmonic : (X - Polynomial.C (α x)).Monic := Polynomial.monic_X_sub_C (α x)
    have hQdeg : Q.degree < (s.card : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      have hne : (X - Polynomial.C (α x)).leadingCoeff * Q.leadingCoeff ≠ 0 := by
        rw [hmonic.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.mpr hQ0
      have hm : ((X - Polynomial.C (α x)) * Q).degree = 1 + Q.degree := by
        rw [Polynomial.degree_mul' hne, Polynomial.degree_X_sub_C (α x)]
      rw [hPQ, hm, hcard] at hdeg
      cases hq : Q.degree with
      | bot => simp
      | coe d =>
        have h1 : ((1 + d : ℕ) : WithBot ℕ) < ((s.card + 1 : ℕ) : WithBot ℕ) := by
          simpa only [hq, ← WithBot.coe_one, ← WithBot.coe_add, Nat.cast_withBot] using hdeg
        have hlt : 1 + d < s.card + 1 := WithBot.coe_lt_coe.mp h1
        simpa only [hq, Nat.cast_withBot] using (WithBot.coe_lt_coe.mpr (by omega : d < s.card))
    have hQeval : ∀ y ∈ s, Q.eval (α y) = 0 := fun y hy ↦ by
      have hPy : P.eval (α y) = 0 := heval y (Finset.mem_insert_of_mem hy)
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C] at hPy
      exact (hdiff y (Finset.mem_insert_of_mem hy) x (Finset.mem_insert_self x s)
        (fun h ↦ hx (h ▸ hy))).mul_right_eq_zero.mp hPy
    rw [ih (fun i hi j hj hij ↦ hdiff i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) hij) hQdeg hQeval, mul_zero] at hPQ
    exact hPQ

/-- Finite Lagrange partial-fraction identity over any commutative ring `R`:
for `M < #S`, if `1 - α i` and `α i - α j` (`i ≠ j`) are units on `S`, then
`∏ i ∈ S, Ring.inverse (1 - α i) =
  ∑ i ∈ S, α i ^ (#S - 1 - M) * Ring.inverse (1 - α i) *
    ∏ j ∈ S.erase i, Ring.inverse (α i - α j)`. -/
theorem finite_lagrange_pf_unit {R ι : Type*} [CommRing R] [DecidableEq ι]
    (S : Finset ι) (α : ι → R) (M : ℕ) (hM : M < S.card)
    (hu₁ : ∀ i ∈ S, IsUnit (1 - α i))
    (hu₂ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (α i - α j)) :
    ∏ i ∈ S, Ring.inverse (1 - α i) =
      ∑ i ∈ S, α i ^ (S.card - 1 - M) * Ring.inverse (1 - α i) *
        ∏ j ∈ S.erase i, Ring.inverse (α i - α j) := by
  by_cases hR : Subsingleton R; · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  set k : ℕ := S.card - 1 - M
  have hk : k < S.card := by omega
  let L : R[X] := ∑ i ∈ S, Polynomial.C (α i ^ k * ∏ j ∈ S.erase i, Ring.inverse (α i - α j)) *
    ∏ j ∈ S.erase i, (X - Polynomial.C (α j))
  have hdegL : L.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe S.card)]
    intro i hi
    have hdeg_prod : (∏ j ∈ S.erase i, (X - Polynomial.C (α j))).degree ≤
        ((S.erase i).card : WithBot ℕ) :=
      (Polynomial.degree_prod_le _ _).trans (by simp [Polynomial.degree_X_sub_C])
    have hcard_er : (S.erase i).card < S.card := by
      rw [Finset.card_erase_of_mem hi]; exact Nat.sub_lt (Nat.zero_lt_of_lt hM) zero_lt_one
    rw [← Nat.cast_withBot]
    exact (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
      hdeg_prod).trans_lt (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hcard_er))
  have heval : ∀ m ∈ S, ((X : R[X]) ^ k - L).eval (α m) = 0 := fun m hm ↦ by
    rw [eval_sub, eval_pow, eval_X, sub_eq_zero]
    dsimp only [L]; rw [eval_finsetSum, ← Finset.add_sum_erase _ _ hm]
    have hself : eval (α m) (Polynomial.C (α m ^ k *
          ∏ j ∈ S.erase m, Ring.inverse (α m - α j)) *
        ∏ j ∈ S.erase m, (X - Polynomial.C (α j))) = α m ^ k := by
      rw [eval_mul, eval_C, eval_prod, mul_assoc, ← Finset.prod_mul_distrib]
      have h1 : ∏ j ∈ S.erase m, Ring.inverse (α m - α j) *
          eval (α m) (X - Polynomial.C (α j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [eval_sub, eval_X, eval_C]
          exact Ring.inverse_mul_cancel _ (hu₂ m hm j (Finset.mem_of_mem_erase hj)
            (Finset.ne_of_mem_erase hj).symm)
      rw [h1, mul_one]
    have hother : ∑ i ∈ S.erase m,
        eval (α m) (Polynomial.C (α i ^ k * ∏ j ∈ S.erase i, Ring.inverse (α i - α j)) *
          ∏ j ∈ S.erase i, (X - Polynomial.C (α j))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hz : ∏ j ∈ S.erase i, eval (α m) (X - Polynomial.C (α j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, hm⟩)
            (by rw [eval_sub, eval_X, eval_C, sub_self])
        rw [eval_mul, eval_prod, hz, mul_zero]
    rw [hself, hother, add_zero]
  have hpoly : (X : R[X]) ^ k - L = 0 := eq_zero_of_degree_lt_of_eval_unit hu₂
    ((Polynomial.degree_sub_le _ _).trans_lt (max_lt
      ((Polynomial.degree_X_pow_le k).trans_lt (WithBot.coe_lt_coe.mpr hk)) hdegL)) heval
  have hL1 : L.eval 1 = 1 := by
    simpa only [eval_pow, eval_X, one_pow] using (congrArg (eval 1) (sub_eq_zero.mp hpoly)).symm
  dsimp only [L] at hL1; rw [eval_finsetSum] at hL1
  have hmul := congrArg (· * ∏ i ∈ S, Ring.inverse (1 - α i)) hL1
  rw [one_mul, Finset.sum_mul] at hmul; rw [← hmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase S (fun j ↦ Ring.inverse (1 - α j)) hi]
  have hcancel : (∏ j ∈ S.erase i, (1 - α j)) * ∏ j ∈ S.erase i, Ring.inverse (1 - α j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj ↦
      Ring.mul_inverse_cancel _ (hu₁ j (Finset.mem_of_mem_erase hj))
  rw [show (α i ^ k * ∏ j ∈ S.erase i, Ring.inverse (α i - α j)) *
      (∏ j ∈ S.erase i, eval 1 (X - Polynomial.C (α j))) *
      (Ring.inverse (1 - α i) * ∏ j ∈ S.erase i, Ring.inverse (1 - α j)) =
      α i ^ k * Ring.inverse (1 - α i) * (∏ j ∈ S.erase i, Ring.inverse (α i - α j)) *
      ((∏ j ∈ S.erase i, (1 - α j)) * ∏ j ∈ S.erase i, Ring.inverse (1 - α j)) by
    simp only [eval_sub, eval_X, eval_C]; ring, hcancel, mul_one]

end FiniteLagrange

/-! ### Section 2: Finite Three-Pole `q`-Pochhammer Identity -/

section FiniteThreePole

private lemma prod_Icc_eq_prod_range_add {M : Type*} [CommMonoid M] (a b : ℤ) (hab : a ≤ b + 1)
    (f : ℤ → M) :
    ∏ x ∈ Finset.Icc a b, f x = ∏ r ∈ Finset.range (b + 1 - a).toNat, f (a + r) :=
  Finset.prod_nbij' (fun x ↦ (x - a).toNat) (fun r ↦ a + r)
    (fun x hx ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; congr 1; omega)

private lemma prod_Icc_eq_prod_range_sub {M : Type*} [CommMonoid M] (a b : ℤ) (hab : a ≤ b + 1)
    (f : ℤ → M) :
    ∏ x ∈ Finset.Icc a b, f x = ∏ r ∈ Finset.range (b + 1 - a).toNat, f (b - r) :=
  Finset.prod_nbij' (fun x ↦ (b - x).toNat) (fun r ↦ b - r)
    (fun x hx ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; omega)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; congr 1; omega)

private lemma sum_range_succ_eq_tri (N : ℕ) :
    ∑ r ∈ Finset.range N, (r + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self N))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (N + 1)))
    exact Nat.eq_of_mul_eq_mul_left two_pos (by rw [mul_add, h1, h2]; ring)

private lemma units_zpow_one_add_nat_neg {R : Type*} [CommRing R] (q : Rˣ) (r : ℕ) :
    (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R)) * (q : R) * (q : R) ^ r = 1 := by
  have h1 : (q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) * q * q ^ r = 1 := by
    rw [← zpow_natCast q r, mul_assoc, ← zpow_one_add, ← zpow_add,
      show -((r + 1 : ℕ) : ℤ) + (1 + (r : ℤ)) = 0 by omega, zpow_zero]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (Units.val : Rˣ → R) h1

private lemma prod_range_unit_zpow {G : Type*} [CommGroup G] (q : G) (s : Finset ℕ) (e : ℕ → ℤ) :
    ∏ x ∈ s, q ^ e x = q ^ ∑ x ∈ s, e x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.prod_cons, ih, ← zpow_add, Finset.sum_cons]

private lemma int_cast_nat_tri (n : ℕ) :
    ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) / 2 := by
  have hz : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  omega

private lemma prod_range_unit_neg_succ_zpow {R : Type*} [CommRing R] (q : Rˣ) (N : ℕ) :
    ∏ x ∈ Finset.range N, (((q ^ (-((x + 1 : ℕ) : ℤ)) : Rˣ) : R)) =
      (((q ^ (-(N * (N + 1) / 2 : ℤ)) : Rˣ) : R)) := by
  have hu : (∏ x ∈ Finset.range N, (q ^ (-((x + 1 : ℕ) : ℤ)) : Rˣ)) =
      q ^ (-(N * (N + 1) / 2 : ℤ)) := by
    rw [prod_range_unit_zpow, Finset.sum_neg_distrib, ← Nat.cast_sum, sum_range_succ_eq_tri,
      int_cast_nat_tri]
  simpa only [Units.coeHom_apply, hu] using
    (map_prod (Units.coeHom R) (fun x ↦ (q ^ (-((x + 1 : ℕ) : ℤ)) : Rˣ)) (Finset.range N)).symm

private lemma neg_one_unit_zpow_eq_of_even_sub {R : Type*} [CommRing R] {a b : ℤ}
    (hab : Even (a - b)) : ((-1 : Rˣ) ^ a : Rˣ) = (-1 : Rˣ) ^ b := by
  obtain ⟨k, hk⟩ := hab
  have h1 : (-1 : Rˣ) * -1 = 1 := Units.ext (by simp)
  rw [show a = b + 2 * k by omega, zpow_add, zpow_mul, zpow_two, h1, one_zpow, mul_one]

/-- Helper for finite `Icc (-N) N` product of `1 - a * q^m`. -/
private lemma prod_Icc_one_sub_mul_zpow {R : Type*} [CommRing R] (a q : Rˣ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) N, (1 - (a : R) * (((q ^ m : Rˣ) : R))) =
      (-(a : R)) ^ N * (((q ^ (-(N * (N + 1) / 2 : ℤ)) : Rˣ) : R)) *
        TauCeti.qPochhammer (a : R) (q : R) (N + 1) *
        TauCeti.qPochhammer ((q : R) * (↑a⁻¹ : R)) (q : R) N := by
  have hsplit : Finset.Icc (-(N : ℤ)) N = Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc 0 N := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) (Finset.Icc 0 N) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hpos : ∏ m ∈ Finset.Icc (0 : ℤ) N, (1 - (a : R) * (((q ^ m : Rˣ) : R))) =
      TauCeti.qPochhammer (a : R) (q : R) (N + 1) := by
    rw [prod_Icc_eq_prod_range_add 0 N (by omega), TauCeti.qPochhammer_def,
      show ((N : ℤ) + 1 - 0).toNat = N + 1 by omega]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [zero_add, zpow_natCast, Units.val_pow_eq_pow_val]
  have hneg : ∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), (1 - (a : R) * (((q ^ m : Rˣ) : R))) =
      (-(a : R)) ^ N * (((q ^ (-(N * (N + 1) / 2 : ℤ)) : Rˣ) : R)) *
        TauCeti.qPochhammer ((q : R) * (↑a⁻¹ : R)) (q : R) N := by
    rw [prod_Icc_eq_prod_range_sub (-(N : ℤ)) (-1) (by omega),
      show ((-1 : ℤ) + 1 - -(N : ℤ)).toNat = N by omega, TauCeti.qPochhammer_def]
    have hfac : ∀ r ∈ Finset.range N,
        1 - (a : R) * (((q ^ ((-1 : ℤ) - (r : ℤ)) : Rˣ) : R)) =
          (-(a : R) * (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R))) *
            (1 - (q : R) * (↑a⁻¹ : R) * (q : R) ^ r) := fun r _ ↦ by
      rw [show (-1 : ℤ) - (r : ℤ) = -((r + 1 : ℕ) : ℤ) by omega]
      calc 1 - (a : R) * (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R))
          = ((a : R) * (↑a⁻¹ : R)) *
              ((((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R)) * (q : R) * (q : R) ^ r) -
              (a : R) * (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
            rw [a.mul_inv, units_zpow_one_add_nat_neg q r, mul_one]
        _ = _ := by ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, prod_range_unit_neg_succ_zpow]
  rw [hneg, hpos]; ring

private lemma prod_Icc_lt_sub {R : Type*} [CommRing R] (a b q : Rˣ) {N : ℕ} {n : ℤ}
    (hn : -(N : ℤ) ≤ n) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) (n - 1),
        ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R))) =
      (-(b : R) * (((q ^ n : Rˣ) : R))) ^ (N + n).toNat *
        (((q ^ (-((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) *
        TauCeti.qPochhammer ((q : R) * (a : R) * (↑b⁻¹ : R)) (q : R) (N + n).toNat := by
  rw [prod_Icc_eq_prod_range_sub (-(N : ℤ)) (n - 1) (by omega),
    show (n - 1 + 1 - -(N : ℤ)).toNat = (N + n).toNat by omega, TauCeti.qPochhammer_def]
  have hfac : ∀ r ∈ Finset.range (N + n).toNat,
      (a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ (n - 1 - (r : ℤ)) : Rˣ) : R)) =
        (-(b : R) * (((q ^ n : Rˣ) : R)) * (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R))) *
          (1 - (q : R) * (a : R) * (↑b⁻¹ : R) * (q : R) ^ r) := fun r _ ↦ by
    have hq1 : (((q ^ (n - 1 - (r : ℤ)) : Rˣ) : R)) =
        (((q ^ n : Rˣ) : R)) * (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    calc (a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ (n - 1 - (r : ℤ)) : Rˣ) : R))
        = (a : R) * ((b : R) * (↑b⁻¹ : R)) * (((q ^ n : Rˣ) : R)) *
            ((((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R)) * (q : R) * (q : R) ^ r) -
            (b : R) * (((q ^ n : Rˣ) : R)) * (((q ^ (-((r + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
          rw [b.mul_inv, units_zpow_one_add_nat_neg q r, hq1]; ring
      _ = _ := by ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, prod_range_unit_neg_succ_zpow]

private lemma prod_Icc_erase_sub_self {R : Type*} [CommRing R] (a q : Rˣ) {N : ℕ} {n : ℤ}
    (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    ∏ m ∈ (Finset.Icc (-(N : ℤ)) N).erase n,
        ((a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R))) =
      (((-1 : Rˣ) ^ (N + n).toNat : Rˣ) : R) * (a : R) ^ (2 * N) *
        (((q ^ (2 * (N : ℤ) * n - ((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) *
        TauCeti.qPochhammer (q : R) (q : R) (N - n).toNat *
        TauCeti.qPochhammer (q : R) (q : R) (N + n).toNat := by
  rw [Finset.mem_Icc] at hn
  have hsplit : (Finset.Icc (-(N : ℤ)) N).erase n =
      Finset.Icc (-(N : ℤ)) (n - 1) ∪ Finset.Icc (n + 1) N := by
    ext m; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
    rw [Finset.mem_Icc] at h1 h2; omega)]
  have hhi : ∏ m ∈ Finset.Icc (n + 1) N,
        ((a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R))) =
      ((a : R) * (((q ^ n : Rˣ) : R))) ^ (N - n).toNat *
        TauCeti.qPochhammer (q : R) (q : R) (N - n).toNat := by
    rw [prod_Icc_eq_prod_range_add (n + 1) N (by omega),
      show (N + 1 - (n + 1)).toNat = (N - n).toNat by omega, TauCeti.qPochhammer_def]
    have hfac : ∀ r ∈ Finset.range (N - n).toNat,
        (a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ (n + 1 + (r : ℤ)) : Rˣ) : R)) =
          ((a : R) * (((q ^ n : Rˣ) : R))) * (1 - (q : R) * (q : R) ^ r) := fun r _ ↦ by
      have hqv := congrArg (Units.val : Rˣ → R) (show q ^ (n + 1 + (r : ℤ)) = q ^ n * q * q ^ r by
        rw [← zpow_natCast q r, ← zpow_add_one, ← zpow_add])
      simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hqv; rw [hqv]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hlo := prod_Icc_lt_sub a a q hn.1
  rw [mul_assoc (q : R) (a : R), a.mul_inv, mul_one] at hlo
  rw [hlo, hhi]
  have ha_pow : (a : R) ^ (N - n).toNat * (-(a : R)) ^ (N + n).toNat =
      (((-1 : Rˣ) ^ (N + n).toNat : Rˣ) : R) * (a : R) ^ (2 * N) := by
    rw [neg_eq_neg_one_mul (a : R), mul_pow, Units.val_pow_eq_pow_val, Units.coe_neg_one,
      show (a : R) ^ (N - n).toNat * ((-1 : R) ^ (N + n).toNat * (a : R) ^ (N + n).toNat) =
        (-1 : R) ^ (N + n).toNat * (a : R) ^ ((N - n).toNat + (N + n).toNat) by
        rw [pow_add]; ring, show (N - n).toNat + (N + n).toNat = 2 * N by omega]
  have hq_pow : (((q ^ n : Rˣ) : R)) ^ (N - n).toNat * (((q ^ n : Rˣ) : R)) ^ (N + n).toNat *
        (((q ^ (-((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) =
      (((q ^ (2 * (N : ℤ) * n - ((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2; have hsum : ((N - n).toNat : ℤ) + ((N + n).toNat : ℤ) = 2 * (N : ℤ) := by omega
    nlinarith
  calc _ = ((a : R) ^ (N - n).toNat * (-(a : R)) ^ (N + n).toNat) *
          ((((q ^ n : Rˣ) : R)) ^ (N - n).toNat * (((q ^ n : Rˣ) : R)) ^ (N + n).toNat *
            (((q ^ (-((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R))) *
          TauCeti.qPochhammer (q : R) (q : R) (N - n).toNat *
          TauCeti.qPochhammer (q : R) (q : R) (N + n).toNat := by simp only [mul_pow, neg_mul]; ring
    _ = _ := by rw [ha_pow, hq_pow]

private lemma prod_Icc_sub_other {R : Type*} [CommRing R] (a b q : Rˣ) {N : ℕ} {n : ℤ}
    (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) N,
        ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R))) =
      (((-1 : Rˣ) ^ (N + n).toNat : Rˣ) : R) *
        (a : R) ^ (N - n + 1).toNat * (b : R) ^ (N + n).toNat *
        (((q ^ ((2 * (N : ℤ) + 1) * n -
          ((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) *
        TauCeti.qPochhammer ((b : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat *
        TauCeti.qPochhammer ((q : R) * (a : R) * (↑b⁻¹ : R)) (q : R) (N + n).toNat := by
  rw [Finset.mem_Icc] at hn
  have hsplit : Finset.Icc (-(N : ℤ)) N = Finset.Icc (-(N : ℤ)) (n - 1) ∪ Finset.Icc n N := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
    rw [Finset.mem_Icc] at h1 h2; omega)]
  have hhi : ∏ m ∈ Finset.Icc n N,
        ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R))) =
      ((a : R) * (((q ^ n : Rˣ) : R))) ^ (N - n + 1).toNat *
        TauCeti.qPochhammer ((b : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat := by
    rw [prod_Icc_eq_prod_range_add n N (by omega),
      show (N + 1 - n).toNat = (N - n + 1).toNat by omega, TauCeti.qPochhammer_def]
    have hfac : ∀ r ∈ Finset.range (N - n + 1).toNat,
        (a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ (n + (r : ℤ)) : Rˣ) : R)) =
          ((a : R) * (((q ^ n : Rˣ) : R))) * (1 - (b : R) * (↑a⁻¹ : R) * (q : R) ^ r) :=
      fun r _ ↦ by
        have hq : (((q ^ (n + (r : ℤ)) : Rˣ) : R)) = (((q ^ n : Rˣ) : R)) * (q : R) ^ r := by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
        calc (a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ (n + (r : ℤ)) : Rˣ) : R))
            = (a : R) * (((q ^ n : Rˣ) : R)) -
                ((a : R) * (↑a⁻¹ : R)) * (b : R) * (((q ^ n : Rˣ) : R)) * (q : R) ^ r := by
              rw [a.mul_inv, hq]; ring
          _ = _ := by ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [prod_Icc_lt_sub a b q hn.1, hhi]
  have hb_pow : (-(b : R)) ^ (N + n).toNat =
      (((-1 : Rˣ) ^ (N + n).toNat : Rˣ) : R) * (b : R) ^ (N + n).toNat := by
    rw [neg_eq_neg_one_mul (b : R), mul_pow, Units.val_pow_eq_pow_val, Units.coe_neg_one]
  have hq_pow : (((q ^ n : Rˣ) : R)) ^ (N - n + 1).toNat * (((q ^ n : Rˣ) : R)) ^ (N + n).toNat *
        (((q ^ (-((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) =
      (((q ^ ((2 * (N : ℤ) + 1) * n -
        ((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R)) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2; have hsum : ((N - n + 1).toNat : ℤ) + ((N + n).toNat : ℤ) = 2 * (N : ℤ) + 1 := by
      omega
    nlinarith
  calc _ = ((a : R) ^ (N - n + 1).toNat * (-(b : R)) ^ (N + n).toNat) *
          ((((q ^ n : Rˣ) : R)) ^ (N - n + 1).toNat * (((q ^ n : Rˣ) : R)) ^ (N + n).toNat *
            (((q ^ (-((N + n).toNat * ((N + n).toNat + 1) / 2 : ℤ)) : Rˣ) : R))) *
          TauCeti.qPochhammer ((b : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat *
          TauCeti.qPochhammer ((q : R) * (a : R) * (↑b⁻¹ : R)) (q : R) (N + n).toNat := by
        simp only [mul_pow, neg_mul]; ring
    _ = _ := by rw [hb_pow, hq_pow]; ring

private lemma ring_inverse_mul_of_isUnit {R : Type*} [CommRing R] {x y : R}
    (hx : IsUnit x) (hy : IsUnit y) : Ring.inverse (x * y) = Ring.inverse x * Ring.inverse y := by
  obtain ⟨ux, rfl⟩ := hx; obtain ⟨uy, rfl⟩ := hy
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    mul_comm, Units.val_mul]

private lemma isUnit_and_ring_inverse_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, IsUnit (f i)) :
    IsUnit (∏ i ∈ s, f i) ∧ Ring.inverse (∏ i ∈ s, f i) = ∏ i ∈ s, Ring.inverse (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    have hfx : IsUnit (f x) := hf x (Finset.mem_cons_self x s)
    have ih' := ih fun y hy ↦ hf y (Finset.mem_cons_of_mem hy)
    rw [Finset.prod_cons, Finset.prod_cons]
    exact ⟨hfx.mul ih'.1, by rw [ring_inverse_mul_of_isUnit hfx ih'.1, ih'.2]⟩

private lemma isUnit_sub_self_factor {R : Type*} [CommRing R] (a q : Rˣ) {N : ℕ} {m n : ℤ}
    (hm : m ∈ Finset.Icc (-(N : ℤ)) N) (hn : n ∈ Finset.Icc (-(N : ℤ)) N) (hne : m ≠ n)
    (hqq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → IsUnit (1 - (q : R) ^ k)) :
    IsUnit ((a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R))) := by
  rw [Finset.mem_Icc] at hm hn
  have h1 : ∀ {i j : ℤ}, -(N : ℤ) ≤ i → i ≤ N → -(N : ℤ) ≤ j → j ≤ N → i < j →
      IsUnit ((a : R) * (((q ^ j : Rˣ) : R)) - (a : R) * (((q ^ i : Rˣ) : R))) :=
    fun {i j} hi₁ hi₂ hj₁ hj₂ hij ↦ by
      have hq : (((q ^ j : Rˣ) : R)) = (((q ^ i : Rˣ) : R)) * (q : R) ^ (j - i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]; congr 2; omega
      rw [show (a : R) * (((q ^ j : Rˣ) : R)) - (a : R) * (((q ^ i : Rˣ) : R)) =
          (((a * q ^ i : Rˣ) : R)) * ((q : R) ^ (j - i).toNat - 1) by rw [Units.val_mul, hq]; ring]
      exact (a * q ^ i).isUnit.mul (by simpa only [neg_sub] using (hqq (j - i).toNat (by omega)
        (by omega)).neg)
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact h1 hm.1 hm.2 hn.1 hn.2 hmn
  · exact by simpa only [neg_sub] using (h1 hn.1 hn.2 hm.1 hm.2 hnm).neg

private lemma isUnit_sub_other_factor {R : Type*} [CommRing R] (a b q : Rˣ) {N : ℕ} {m n : ℤ}
    (hm : m ∈ Finset.Icc (-(N : ℤ)) N) (hn : n ∈ Finset.Icc (-(N : ℤ)) N)
    (hab : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      IsUnit (1 - ((b / a : Rˣ) : R) * (((q ^ k : Rˣ) : R)))) :
    IsUnit ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R))) ∧
    IsUnit ((b : R) * (((q ^ m : Rˣ) : R)) - (a : R) * (((q ^ n : Rˣ) : R))) := by
  rw [Finset.mem_Icc] at hm hn
  have hk : m - n ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N) := Finset.mem_Icc.mpr (by omega)
  have hu := hab (m - n) hk
  have heq : (a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R)) =
      (((a * q ^ n : Rˣ) : R)) * (1 - ((b / a : Rˣ) : R) * (((q ^ (m - n) : Rˣ) : R))) := by
    have hu' : (a * q ^ n) * ((b / a) * q ^ (m - n)) = b * q ^ m := by
      calc (a * q ^ n) * ((b / a) * q ^ (m - n))
          = (a * (b / a)) * (q ^ n * q ^ (m - n)) := by ac_rfl
        _ = b * q ^ m := by
          rw [mul_div_cancel, ← zpow_add, show n + (m - n) = m by omega]
    have h1 := congrArg (Units.val : Rˣ → R) hu'
    simp only [Units.val_mul] at h1
    rw [Units.val_mul, mul_sub, mul_one, h1]
  have h1 : IsUnit ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R))) := by
    rw [heq]; exact (a * q ^ n).isUnit.mul hu
  exact ⟨h1, by simpa only [neg_sub] using h1.neg⟩

/-- Numerator finite `q`-Pochhammer product in Chan's three-pole identity. -/
def threePoleNumFactor {R : Type*} [CommRing R] (a b c q : Rˣ) (N : ℕ) : R :=
  (TauCeti.qPochhammer (a : R) (q : R) (N + 1) *
    TauCeti.qPochhammer ((q : R) * (↑a⁻¹ : R)) (q : R) N) *
  (TauCeti.qPochhammer (b : R) (q : R) (N + 1) *
    TauCeti.qPochhammer ((q : R) * (↑b⁻¹ : R)) (q : R) N) *
  (TauCeti.qPochhammer (c : R) (q : R) (N + 1) *
    TauCeti.qPochhammer ((q : R) * (↑c⁻¹ : R)) (q : R) N)

/-- Defining formula for `threePoleNumFactor`. -/
theorem threePoleNumFactor_def {R : Type*} [CommRing R] (a b c q : Rˣ) (N : ℕ) :
    threePoleNumFactor a b c q N =
      (TauCeti.qPochhammer (a : R) (q : R) (N + 1) *
        TauCeti.qPochhammer ((q : R) * (↑a⁻¹ : R)) (q : R) N) *
      (TauCeti.qPochhammer (b : R) (q : R) (N + 1) *
        TauCeti.qPochhammer ((q : R) * (↑b⁻¹ : R)) (q : R) N) *
      (TauCeti.qPochhammer (c : R) (q : R) (N + 1) *
        TauCeti.qPochhammer ((q : R) * (↑c⁻¹ : R)) (q : R) N) := rfl

/-- Denominator finite `q`-Pochhammer product in Chan's three-pole identity. -/
def threePoleDenFactor {R : Type*} [CommRing R] (a b c q : Rˣ) (N : ℕ) (n : ℤ) : R :=
  (TauCeti.qPochhammer (q : R) (q : R) (N - n).toNat *
    TauCeti.qPochhammer (q : R) (q : R) (N + n).toNat) *
  (TauCeti.qPochhammer ((b : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat *
    TauCeti.qPochhammer ((q : R) * (a : R) * (↑b⁻¹ : R)) (q : R) (N + n).toNat) *
  (TauCeti.qPochhammer ((c : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat *
    TauCeti.qPochhammer ((q : R) * (a : R) * (↑c⁻¹ : R)) (q : R) (N + n).toNat)

/-- Defining formula for `threePoleDenFactor`. -/
theorem threePoleDenFactor_def {R : Type*} [CommRing R] (a b c q : Rˣ) (N : ℕ) (n : ℤ) :
    threePoleDenFactor a b c q N n =
      (TauCeti.qPochhammer (q : R) (q : R) (N - n).toNat *
        TauCeti.qPochhammer (q : R) (q : R) (N + n).toNat) *
      (TauCeti.qPochhammer ((b : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat *
        TauCeti.qPochhammer ((q : R) * (a : R) * (↑b⁻¹ : R)) (q : R) (N + n).toNat) *
      (TauCeti.qPochhammer ((c : R) * (↑a⁻¹ : R)) (q : R) (N - n + 1).toNat *
        TauCeti.qPochhammer ((q : R) * (a : R) * (↑c⁻¹ : R)) (q : R) (N + n).toNat) := rfl

/-- Finite three-pole partial-fraction summand at index `n` for truncation `N`. -/
noncomputable def threePoleFiniteSingle {R : Type*} [CommRing R] (a b c q : Rˣ)
    (N : ℕ) (n : ℤ) : R :=
  (((((-1 : Rˣ) ^ n * a * q ^ (3 * n * (n + 1) / 2) * (a ^ 2 * q / (b * c)) ^ n : Rˣ) : R))) *
    Ring.inverse (1 - (a : R) * (((q ^ n : Rˣ) : R))) *
    threePoleNumFactor a b c q N * Ring.inverse (threePoleDenFactor a b c q N n)

/-- Defining formula for `threePoleFiniteSingle`. -/
theorem threePoleFiniteSingle_def {R : Type*} [CommRing R] (a b c q : Rˣ) (N : ℕ) (n : ℤ) :
    threePoleFiniteSingle a b c q N n =
      (((((-1 : Rˣ) ^ n * a * q ^ (3 * n * (n + 1) / 2) *
          (a ^ 2 * q / (b * c)) ^ n : Rˣ) : R))) *
        Ring.inverse (1 - (a : R) * (((q ^ n : Rˣ) : R))) *
        threePoleNumFactor a b c q N * Ring.inverse (threePoleDenFactor a b c q N n) := rfl

private lemma finite_three_pole_unit_algebra {R : Type*} [CommRing R] (a b c q : Rˣ) (N : ℕ)
    {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    let triN : ℤ := ((N * (N + 1) / 2 : ℕ) : ℤ)
    let triNn : ℤ := ((N + n).toNat : ℤ) * ((N + n).toNat + 1) / 2
    let vN : Rˣ := (-1 : Rˣ) ^ (3 * N) * (a * b * c) ^ N * q ^ (-(3 * triN))
    let uN : Rˣ := (-1 : Rˣ) ^ (3 * (N + n).toNat) *
      a ^ (2 * N + 2 * (N - n + 1).toNat) * b ^ (N + n).toNat * c ^ (N + n).toNat *
      q ^ ((6 * (N : ℤ) + 2) * n - 3 * triNn)
    ((a * q ^ n) ^ (3 * N + 3) : Rˣ) * vN * uN⁻¹ =
      (-1 : Rˣ) ^ n * a * q ^ (3 * n * (n + 1) / 2) * (a ^ 2 * q / (b * c)) ^ n := by
  intro triN triNn vN uN
  rw [Finset.mem_Icc] at hn
  have hNn : ((N + n).toNat : ℤ) = N + n := by omega
  have hNn1 : ((N - n + 1).toNat : ℤ) = N - n + 1 := by omega
  have h2triN : 2 * triN = (N : ℤ) * (N + 1) := by
    dsimp [triN]
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self N))
  have h2triNn : 2 * triNn = (N + n) * (N + n + 1) := by
    dsimp [triNn]
    have hz : (2 : ℤ) * (((N + n).toNat * ((N + n).toNat + 1) / 2 : ℕ) : ℤ) =
        ((N + n).toNat : ℤ) * (((N + n).toNat : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel'
        (even_iff_two_dvd.mp (Nat.even_mul_succ_self (N + n).toNat))
    rw [← int_cast_nat_tri (N + n).toNat, hz, hNn]
  have h2trin : 2 * (3 * n * (n + 1) / 2) = 3 * n * (n + 1) := by
    obtain ⟨m, hm⟩ := (Int.even_mul_succ_self n).two_dvd
    exact Int.mul_ediv_cancel' ⟨3 * m, by linear_combination 3 * hm⟩
  have h_neg1 : ((-1 : Rˣ) ^ (3 * N) : Rˣ) * ((-1 : Rˣ) ^ (3 * (N + n).toNat))⁻¹ =
      (-1 : Rˣ) ^ n := by
    rw [← zpow_natCast (-1 : Rˣ), ← zpow_natCast (-1 : Rˣ), ← zpow_neg, ← zpow_add]
    exact neg_one_unit_zpow_eq_of_even_sub ⟨-2 * n, by push_cast; rw [hNn]; ring⟩
  have h_a : a ^ (3 * N + 3) * a ^ N * (a ^ (2 * N + 2 * (N - n + 1).toNat))⁻¹ =
      a * (a ^ 2) ^ n := by
    rw [← zpow_natCast a, ← zpow_natCast a, ← zpow_natCast a, ← zpow_natCast a,
      ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_mul, ← zpow_one_add]
    congr 1; push_cast; rw [hNn1]; ring
  have h_inv_pow : ∀ u : Rˣ, u ^ N * (u ^ (N + n).toNat)⁻¹ = (u⁻¹) ^ n := fun u ↦ by
    rw [← zpow_natCast u, ← zpow_natCast u, inv_zpow, ← zpow_neg, ← zpow_neg, ← zpow_add]
    congr 1; rw [hNn]; ring
  have h_q : (q ^ n) ^ (3 * N + 3) * q ^ (-(3 * triN)) *
      (q ^ ((6 * (N : ℤ) + 2) * n - 3 * triNn))⁻¹ = q ^ (3 * n * (n + 1) / 2) * q ^ n := by
    rw [← zpow_natCast (q ^ n), ← zpow_mul, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]
    congr 1
    have hlin : (2 : ℤ) * (n * ((3 * N + 3 : ℕ) : ℤ) + -(3 * triN) +
        -((6 * (N : ℤ) + 2) * n - 3 * triNn)) = 2 * (3 * n * (n + 1) / 2 + n) := by
      have h1 : (2 : ℤ) * (3 * n * (n + 1) / 2 + n) = 3 * n * (n + 1) + 2 * n := by
        rw [mul_add, h2trin]
      rw [h1]; push_cast; linear_combination -3 * h2triN + 3 * h2triNn
    exact Int.eq_of_mul_eq_mul_left (by decide) hlin
  conv_rhs => rw [div_eq_mul_inv, mul_zpow, mul_zpow, mul_inv_rev, mul_zpow]
  rw [show ((a * q ^ n) ^ (3 * N + 3) : Rˣ) * vN * uN⁻¹ =
      ((-1 : Rˣ) ^ (3 * N) * ((-1 : Rˣ) ^ (3 * (N + n).toNat))⁻¹) *
        (a ^ (3 * N + 3) * a ^ N * (a ^ (2 * N + 2 * (N - n + 1).toNat))⁻¹) *
        (b ^ N * (b ^ (N + n).toNat)⁻¹) * (c ^ N * (c ^ (N + n).toNat)⁻¹) *
        ((q ^ n) ^ (3 * N + 3) * q ^ (-(3 * triN)) *
          (q ^ ((6 * (N : ℤ) + 2) * n - 3 * triNn))⁻¹) by
      dsimp only [vN, uN]; simp only [mul_pow, mul_inv_rev]
      apply Units.ext; simp only [Units.val_mul]; ring,
    h_neg1, h_a, h_inv_pow b, h_inv_pow c, h_q]
  apply Units.ext; simp only [Units.val_mul]; ring

private lemma finite_three_pole_term {R : Type*} [CommRing R] (a b c q : Rˣ) {N : ℕ}
    (hqq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → IsUnit (1 - (q : R) ^ k))
    (hab : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      IsUnit (1 - ((b / a : Rˣ) : R) * (((q ^ k : Rˣ) : R))))
    (hac : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      IsUnit (1 - ((c / a : Rˣ) : R) * (((q ^ k : Rˣ) : R))))
    {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    ((a : R) * (((q ^ n : Rˣ) : R))) ^ (3 * N + 3) *
        Ring.inverse (1 - (a : R) * (((q ^ n : Rˣ) : R))) *
        ((∏ m ∈ Finset.Icc (-(N : ℤ)) N, (1 - (a : R) * (((q ^ m : Rˣ) : R)))) *
          (∏ m ∈ Finset.Icc (-(N : ℤ)) N, (1 - (b : R) * (((q ^ m : Rˣ) : R)))) *
          (∏ m ∈ Finset.Icc (-(N : ℤ)) N, (1 - (c : R) * (((q ^ m : Rˣ) : R))))) *
        (∏ m ∈ (Finset.Icc (-(N : ℤ)) N).erase n,
          Ring.inverse ((a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R)))) *
        (∏ m ∈ Finset.Icc (-(N : ℤ)) N,
          Ring.inverse ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R)))) *
        (∏ m ∈ Finset.Icc (-(N : ℤ)) N,
          Ring.inverse ((a : R) * (((q ^ n : Rˣ) : R)) - (c : R) * (((q ^ m : Rˣ) : R)))) =
      threePoleFiniteSingle a b c q N n := by
  let I := Finset.Icc (-(N : ℤ)) N
  have haa := isUnit_and_ring_inverse_prod (I.erase n)
    (fun m ↦ (a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R)))
    (fun m hm ↦ isUnit_sub_self_factor a q (Finset.mem_of_mem_erase hm) hn
      (Finset.ne_of_mem_erase hm) hqq)
  have hab' := isUnit_and_ring_inverse_prod I
    (fun m ↦ (a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R)))
    (fun m hm ↦ (isUnit_sub_other_factor a b q hm hn hab).1)
  have hac' := isUnit_and_ring_inverse_prod I
    (fun m ↦ (a : R) * (((q ^ n : Rˣ) : R)) - (c : R) * (((q ^ m : Rˣ) : R)))
    (fun m hm ↦ (isUnit_sub_other_factor a c q hm hn hac).1)
  rw [← haa.2, ← hab'.2, ← hac'.2]
  have hnum : (∏ m ∈ I, (1 - (a : R) * (((q ^ m : Rˣ) : R)))) *
      (∏ m ∈ I, (1 - (b : R) * (((q ^ m : Rˣ) : R)))) *
      (∏ m ∈ I, (1 - (c : R) * (((q ^ m : Rˣ) : R)))) =
      ((((-1 : Rˣ) ^ (3 * N) * (a * b * c) ^ N *
        q ^ (-(3 * ((N * (N + 1) / 2 : ℕ) : ℤ))) : Rˣ) : R)) *
        threePoleNumFactor a b c q N := by
    rw [prod_Icc_one_sub_mul_zpow a q N, prod_Icc_one_sub_mul_zpow b q N,
      prod_Icc_one_sub_mul_zpow c q N]
    have hneg : ∀ x : Rˣ, (-(x : R)) ^ N = ((-1 : Rˣ) ^ N : Rˣ) * (x : R) ^ N := fun x ↦ by
      rw [neg_eq_neg_one_mul (x : R), mul_pow, ← Units.coe_neg_one, ← Units.val_pow_eq_pow_val]
    have hq3 : (((q ^ (-(3 * ((N * (N + 1) / 2 : ℕ) : ℤ))) : Rˣ) : R)) =
        (((q ^ (-(N * (N + 1) / 2 : ℤ)) : Rˣ) : R)) ^ 3 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, int_cast_nat_tri]
      congr 2; ring
    rw [hneg a, hneg b, hneg c, threePoleNumFactor,
      show 3 * N = N + N + N by omega, pow_add, pow_add]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]; rw [hq3]; ring
  let triNn : ℤ := ((N + n).toNat : ℤ) * ((N + n).toNat + 1) / 2
  let uN : Rˣ := (-1 : Rˣ) ^ (3 * (N + n).toNat) *
    a ^ (2 * N + 2 * (N - n + 1).toNat) * b ^ (N + n).toNat * c ^ (N + n).toNat *
    q ^ ((6 * (N : ℤ) + 2) * n - 3 * triNn)
  have hden : (∏ m ∈ I.erase n,
        ((a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R)))) *
      (∏ m ∈ I, ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R)))) *
      (∏ m ∈ I, ((a : R) * (((q ^ n : Rˣ) : R)) - (c : R) * (((q ^ m : Rˣ) : R)))) =
      (uN : R) * threePoleDenFactor a b c q N n := by
    rw [prod_Icc_erase_sub_self a q hn, prod_Icc_sub_other a b q hn, prod_Icc_sub_other a c q hn]
    have hq3 : (((q ^ ((6 * (N : ℤ) + 2) * n - 3 * triNn) : Rˣ) : R)) =
        (((q ^ (2 * (N : ℤ) * n - triNn) : Rˣ) : R)) *
        (((q ^ ((2 * (N : ℤ) + 1) * n - triNn) : Rˣ) : R)) ^ 2 := by
      rw [sq, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; ring
    have hu : (uN : R) = ((((-1 : Rˣ) ^ (N + n).toNat : Rˣ) : R) ^ 3 * (a : R) ^ (2 * N) *
        ((a : R) ^ (N - n + 1).toNat) ^ 2 * (b : R) ^ (N + n).toNat * (c : R) ^ (N + n).toNat *
        (((q ^ (2 * (N : ℤ) * n - triNn) : Rˣ) : R)) *
        (((q ^ ((2 * (N : ℤ) + 1) * n - triNn) : Rˣ) : R)) ^ 2) := by
      dsimp only [uN]; simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hq3, show 3 * (N + n).toNat = (N + n).toNat * 3 by omega,
        show 2 * N + 2 * (N - n + 1).toNat = 2 * N + (N - n + 1).toNat * 2 by omega,
        pow_add, pow_mul, pow_mul]; ring
    dsimp only [triNn] at hu; rw [hu, threePoleDenFactor]; ring
  have hden_unit : IsUnit (threePoleDenFactor a b c q N n) := by
    have h := (uN⁻¹).isUnit.mul ((haa.1.mul hab'.1).mul hac'.1)
    rwa [hden, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h
  have hinv_den : Ring.inverse (∏ m ∈ I.erase n,
        ((a : R) * (((q ^ n : Rˣ) : R)) - (a : R) * (((q ^ m : Rˣ) : R)))) *
      Ring.inverse (∏ m ∈ I, ((a : R) * (((q ^ n : Rˣ) : R)) - (b : R) * (((q ^ m : Rˣ) : R)))) *
      Ring.inverse (∏ m ∈ I, ((a : R) * (((q ^ n : Rˣ) : R)) - (c : R) * (((q ^ m : Rˣ) : R)))) =
      (↑uN⁻¹ : R) * Ring.inverse (threePoleDenFactor a b c q N n) := by
    rw [← ring_inverse_mul_of_isUnit haa.1 hab'.1,
      ← ring_inverse_mul_of_isUnit (haa.1.mul hab'.1) hac'.1, hden,
      ring_inverse_mul_of_isUnit uN.isUnit hden_unit, Ring.inverse_unit]
  have halg : ((((a * q ^ n) ^ (3 * N + 3) : Rˣ) : R) *
      ((((-1 : Rˣ) ^ (3 * N) * (a * b * c) ^ N *
        q ^ (-(3 * ((N * (N + 1) / 2 : ℕ) : ℤ))) : Rˣ) : R)) * (↑uN⁻¹ : R)) =
      ((((-1 : Rˣ) ^ n * a * q ^ (3 * n * (n + 1) / 2) *
        (a ^ 2 * q / (b * c)) ^ n : Rˣ) : R)) := by
    rw [← Units.val_mul, ← Units.val_mul]
    exact congrArg (Units.val : Rˣ → R) (finite_three_pole_unit_algebra a b c q N hn)
  rw [mul_assoc _ (Ring.inverse (∏ m ∈ I.erase n, _)),
    mul_assoc _ (Ring.inverse (∏ m ∈ I.erase n, _) * Ring.inverse (∏ m ∈ I, _)),
    hinv_den, hnum, show ((a : R) * (((q ^ n : Rˣ) : R))) ^ (3 * N + 3) =
      (((a * q ^ n) ^ (3 * N + 3) : Rˣ) : R) by rw [Units.val_pow_eq_pow_val, Units.val_mul]]
  dsimp only [threePoleFiniteSingle]; rw [← halg]; ring

private lemma isUnit_one_sub_swap_div_pt {R : Type*} [CommRing R] (a b q : Rˣ) (k : ℤ)
    (hab : IsUnit (1 - ((b / a : Rˣ) : R) * (((q ^ (-k) : Rˣ) : R)))) :
    IsUnit (1 - ((a / b : Rˣ) : R) * (((q ^ k : Rˣ) : R))) := by
  have hu : (a / b * q ^ k) * (b / a * q ^ (-k)) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc a * b⁻¹ * q ^ k * (b * a⁻¹ * q ^ (-k))
        = (a * a⁻¹) * (b⁻¹ * b) * (q ^ k * q ^ (-k)) := by ac_rfl
      _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, ← zpow_add, add_neg_cancel, zpow_zero,
          one_mul, one_mul]
  have hv := congrArg (Units.val : Rˣ → R) hu
  simp only [Units.val_mul, Units.val_one] at hv
  rw [show 1 - ((a / b : Rˣ) : R) * (((q ^ k : Rˣ) : R)) =
      -((((a / b * q ^ k : Rˣ) : R))) *
        (1 - ((b / a : Rˣ) : R) * (((q ^ (-k) : Rˣ) : R))) by
    rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, Units.val_mul]; linear_combination -hv]
  exact (-(a / b * q ^ k)).isUnit.mul hab

/-- Finite three-pole partial-fraction identity for `N ≥ 1` over any commutative ring `R`. -/
theorem finite_three_pole_unit {R : Type*} [CommRing R] (b₁ b₂ b₃ q : Rˣ) {N : ℕ}
    (hN : 1 ≤ N)
    (hb₁ : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, IsUnit (1 - (b₁ : R) * (((q ^ m : Rˣ) : R))))
    (hb₂ : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, IsUnit (1 - (b₂ : R) * (((q ^ m : Rˣ) : R))))
    (hb₃ : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, IsUnit (1 - (b₃ : R) * (((q ^ m : Rˣ) : R))))
    (hqq : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N → IsUnit (1 - (q : R) ^ k))
    (h₁₂ : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      IsUnit (1 - ((b₂ / b₁ : Rˣ) : R) * (((q ^ k : Rˣ) : R))))
    (h₁₃ : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      IsUnit (1 - ((b₃ / b₁ : Rˣ) : R) * (((q ^ k : Rˣ) : R))))
    (h₂₃ : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      IsUnit (1 - ((b₃ / b₂ : Rˣ) : R) * (((q ^ k : Rˣ) : R)))) :
    (1 : R) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, threePoleFiniteSingle b₁ b₂ b₃ q N n +
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, threePoleFiniteSingle b₂ b₃ b₁ q N n +
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, threePoleFiniteSingle b₃ b₁ b₂ q N n := by
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let S : Finset (ℤ ⊕ (ℤ ⊕ ℤ)) := I.disjSum (I.disjSum I)
  have hI_card : I.card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  have hS_card : S.card = 6 * N + 3 := by simp only [S, Finset.card_disjSum, hI_card]; omega
  let α : ℤ ⊕ (ℤ ⊕ ℤ) → R
    | Sum.inl n => (b₁ : R) * (((q ^ n : Rˣ) : R))
    | Sum.inr (Sum.inl n) => (b₂ : R) * (((q ^ n : Rˣ) : R))
    | Sum.inr (Sum.inr n) => (b₃ : R) * (((q ^ n : Rˣ) : R))
  have hm1 : ∀ {n}, Sum.inl n ∈ S → n ∈ I := fun h ↦ by simpa [S] using h
  have hm2 : ∀ {n}, Sum.inr (Sum.inl n) ∈ S → n ∈ I := fun h ↦ by simpa [S] using h
  have hm3 : ∀ {n}, Sum.inr (Sum.inr n) ∈ S → n ∈ I := fun h ↦ by simpa [S] using h
  have hu₁ : ∀ i ∈ S, IsUnit (1 - α i) := by
    rintro (n | n | n) hi <;> [exact hb₁ n (hm1 hi); exact hb₂ n (hm2 hi); exact hb₃ n (hm3 hi)]
  have hu₂ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (α i - α j) := by
    rintro (n | n | n) hi (m | m | m) hj hij
    · exact isUnit_sub_self_factor b₁ q (hm1 hj) (hm1 hi) (fun h ↦ hij (by subst h; rfl)) hqq
    · exact (isUnit_sub_other_factor b₁ b₂ q (hm2 hj) (hm1 hi) h₁₂).1
    · exact (isUnit_sub_other_factor b₁ b₃ q (hm3 hj) (hm1 hi) h₁₃).1
    · exact (isUnit_sub_other_factor b₁ b₂ q (hm2 hi) (hm1 hj) h₁₂).2
    · exact isUnit_sub_self_factor b₂ q (hm2 hj) (hm2 hi) (fun h ↦ hij (by subst h; rfl)) hqq
    · exact (isUnit_sub_other_factor b₂ b₃ q (hm3 hj) (hm2 hi) h₂₃).1
    · exact (isUnit_sub_other_factor b₁ b₃ q (hm3 hi) (hm1 hj) h₁₃).2
    · exact (isUnit_sub_other_factor b₂ b₃ q (hm3 hi) (hm2 hj) h₂₃).2
    · exact isUnit_sub_self_factor b₃ q (hm3 hj) (hm3 hi) (fun h ↦ hij (by subst h; rfl)) hqq
  have hlag := finite_lagrange_pf_unit S α (3 * N - 1) (by rw [hS_card]; omega) hu₁ hu₂
  rw [hS_card, show 6 * N + 3 - 1 - (3 * N - 1) = 3 * N + 3 by omega] at hlag
  let P : R := ∏ i ∈ S, (1 - α i)
  have hP_eq : P = (∏ m ∈ I, (1 - (b₁ : R) * (((q ^ m : Rˣ) : R)))) *
      (∏ m ∈ I, (1 - (b₂ : R) * (((q ^ m : Rˣ) : R)))) *
      (∏ m ∈ I, (1 - (b₃ : R) * (((q ^ m : Rˣ) : R)))) := by
    simp only [P, S, Finset.prod_disjSum, α]; ring
  have hP_cancel : P * ∏ i ∈ S, Ring.inverse (1 - α i) = 1 := by
    rw [show P = ∏ i ∈ S, (1 - α i) from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i hi ↦ Ring.mul_inverse_cancel _ (hu₁ i hi)
  have hmul := congrArg (P * ·) hlag
  rw [hP_cancel, Finset.mul_sum] at hmul; rw [hmul]; simp only [S, Finset.sum_disjSum]
  have hswap : ∀ {a b : Rˣ},
      (∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        IsUnit (1 - ((b / a : Rˣ) : R) * (((q ^ k : Rˣ) : R)))) →
      ∀ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        IsUnit (1 - ((a / b : Rˣ) : R) * (((q ^ k : Rˣ) : R))) := fun {a b} hab k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact isUnit_one_sub_swap_div_pt a b q k (hab (-k) (Finset.mem_Icc.mpr (by omega)))
  rw [← add_assoc]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    refine Finset.sum_congr rfl fun n hn ↦ ?_
  · rw [show S.erase (Sum.inl n) = (I.erase n).disjSum (I.disjSum I) by
        ext x; rcases x with m | m | m <;> simp [S], Finset.prod_disjSum, Finset.prod_disjSum,
      ← finite_three_pole_term b₁ b₂ b₃ q hqq h₁₂ h₁₃ hn, hP_eq]; simp only [α]; ring
  · rw [show S.erase (Sum.inr (Sum.inl n)) = I.disjSum ((I.erase n).disjSum I) by
        ext x; rcases x with m | m | m <;> simp [S], Finset.prod_disjSum, Finset.prod_disjSum,
      ← finite_three_pole_term b₂ b₃ b₁ q hqq h₂₃ (hswap h₁₂) hn, hP_eq]; simp only [α]; ring
  · rw [show S.erase (Sum.inr (Sum.inr n)) = I.disjSum (I.disjSum (I.erase n)) by
        ext x; rcases x with m | m | m <;> simp [S], Finset.prod_disjSum, Finset.prod_disjSum,
      ← finite_three_pole_term b₃ b₁ b₂ q hqq (hswap h₁₃) (hswap h₂₃) hn, hP_eq]
    simp only [α]; ring

end FiniteThreePole

/-! ### Section 4: Infinite Three-Pole Partial-Fraction Identity -/

section InfiniteThreePole

private lemma three_mul_tri_nonneg (n : ℤ) : 0 ≤ 3 * n * (n + 1) / 2 := by
  have h0 : 0 ≤ n * (n + 1) := by rcases le_or_gt n (-1) with h | h <;> nlinarith
  rw [mul_assoc]; exact Int.ediv_nonneg (mul_nonneg (by decide) h0) (by decide)

private lemma two_mul_three_tri (n : ℤ) : 2 * (3 * n * (n + 1) / 2) = 3 * n * (n + 1) := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self n).two_dvd
  exact Int.mul_ediv_cancel' ⟨3 * m, by linear_combination 3 * hm⟩

private lemma orderTop_ge_neg_order_natAbs {R : Type*} [CommRing R] (x : R⸨X⸩) :
    ((-(x.order.natAbs : ℤ) : ℤ) : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]; omega

private lemma orderTop_mul_ge {R : Type*} [CommRing R] {x y : R⸨X⸩} {cx cy : ℤ}
    (hx : (cx : WithTop ℤ) ≤ x.orderTop) (hy : (cy : WithTop ℤ) ≤ y.orderTop) :
    ((cx + cy : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [WithTop.coe_add]; exact (add_le_add hx hy).trans orderTop_add_le_mul

private lemma isUnit_one_sub_of_orderTop_pos {R : Type*} [CommRing R] {u : R⸨X⸩}
    (hu : 0 < u.orderTop) : IsUnit (1 - u) := by
  rw [← LaurentSeries.toPowerSeries_coe hu.le, ← PowerSeries.coe_one, ← PowerSeries.coe_sub]
  exact (HahnSeries.ofPowerSeries ℤ R).isUnit_map (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [LaurentSeries.constantCoeff_toPowerSeries_eq_zero hu]))

private lemma orderTop_ring_inverse_one_sub_of_orderTop_pos {R : Type*} [CommRing R]
    [Nontrivial R] {u : R⸨X⸩} (hu : 0 < u.orderTop) :
    (Ring.inverse (1 - u)).orderTop = 0 := by
  let p : R⟦X⟧ := 1 - LaurentSeries.toPowerSeries u
  have hp_const : PowerSeries.constantCoeff p = 1 := by
    simp [p, LaurentSeries.constantCoeff_toPowerSeries_eq_zero hu]
  let up := (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hp_const]; exact isUnit_one)).unit
  have h1 : (1 - u : R⸨X⸩) =
      (((Units.map (HahnSeries.ofPowerSeries ℤ R).toMonoidHom up : (R⸨X⸩)ˣ) : R⸨X⸩)) := by
    change (1 - u : R⸨X⸩) = (p : R⸨X⸩)
    rw [map_sub, map_one, LaurentSeries.toPowerSeries_coe hu.le]
  rw [h1, Ring.inverse_unit, ← map_inv, Units.coe_map]
  change ((((up⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) : R⸨X⸩)).orderTop = 0
  have hc0 : ((((up⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) : R⸨X⸩)).coeff 0 = 1 := by
    rw [PowerSeries.coeff_coe]; split_ifs; · omega
    simp only [Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff]
    have hcc := congrArg PowerSeries.constantCoeff up.mul_inv
    rwa [map_mul, map_one, show PowerSeries.constantCoeff (up : R⟦X⟧) = 1 from hp_const,
      one_mul] at hcc
  refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc0]; exact one_ne_zero)) ?_
  rw [HahnSeries.le_orderTop_iff_forall]; intro g hg
  have hg0 : g < 0 := WithTop.coe_lt_coe.mp hg
  rw [PowerSeries.coeff_coe]; split_ifs; rfl

private lemma ring_inverse_mul_comm_ring {R : Type*} [CommRing R] (x y : R) :
    Ring.inverse (x * y) = Ring.inverse x * Ring.inverse y := by
  classical
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · exact ring_inverse_mul_of_isUnit hx hy
    · simp [Ring.inverse_non_unit _ hy,
        Ring.inverse_non_unit _ (fun h ↦ hy (IsUnit.mul_iff.mp h).2)]
  · simp [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ (fun h ↦ hx (IsUnit.mul_iff.mp h).1)]

private lemma orderTop_ring_inverse_one_sub_unit_zpow_ge {R : Type*} [CommRing R] [Nontrivial R]
    (a q : (R⸨X⸩)ˣ) (hq : 0 < (q : R⸨X⸩).orderTop) :
    ∃ C : ℤ, ∀ n : ℤ, (C : WithTop ℤ) ≤
      (Ring.inverse (1 - (a : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))).orderTop := by
  obtain ⟨N₁, hN₁⟩ := exists_orderTop_pos_mul_pow (a : R⸨X⸩) hq
  obtain ⟨N₂, hN₂⟩ := exists_orderTop_pos_mul_pow (↑a⁻¹ : R⸨X⸩) hq
  let f : ℤ → R⸨X⸩ := fun k ↦ Ring.inverse (1 - (a : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩)))
  set S : ℤ := ∑ k ∈ Finset.Icc (-(N₂ : ℤ)) N₁, ((f k).order.natAbs : ℤ)
  set C : ℤ := -((↑a⁻¹ : R⸨X⸩).order.natAbs : ℤ) - S
  refine ⟨C, fun n ↦ ?_⟩
  have hsum_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hq_nn : ∀ k : ℕ, 0 ≤ ((q : R⸨X⸩) ^ k).orderTop := fun k ↦
    (WithTop.coe_nonneg.mpr (Nat.cast_nonneg k)).trans (orderTop_pow_ge_nat q.ne_zero hq k)
  by_cases hhi : (N₁ : ℤ) ≤ n
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - N₁ by omega)
    have hu : 0 < ((a : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))).orderTop := by
      rw [show n = ((N₁ + k : ℕ) : ℤ) by push_cast; omega, zpow_natCast,
        Units.val_pow_eq_pow_val, pow_add, ← mul_assoc]
      exact (add_pos_of_pos_of_nonneg hN₁ (hq_nn k)).trans_le orderTop_add_le_mul
    change (C : WithTop ℤ) ≤ (f n).orderTop
    dsimp [f]; rw [orderTop_ring_inverse_one_sub_of_orderTop_pos hu]
    exact WithTop.coe_le_coe.mpr (by omega)
  · by_cases hlo : n ≤ -(N₂ : ℤ)
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - N₂ by omega)
      have hn : -n = ((N₂ + k : ℕ) : ℤ) := by push_cast; omega
      have hu : 0 < ((↑a⁻¹ : R⸨X⸩) * (q : R⸨X⸩) ^ (N₂ + k)).orderTop := by
        rw [pow_add, ← mul_assoc]
        exact (add_pos_of_pos_of_nonneg hN₂ (hq_nn k)).trans_le orderTop_add_le_mul
      have h1 : (a * q ^ n) * (a⁻¹ * q ^ (-n)) = 1 := by
        calc (a * q ^ n) * (a⁻¹ * q ^ (-n)) = (a * a⁻¹) * (q ^ n * q ^ (-n)) := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      have hv := congrArg (Units.val : (R⸨X⸩)ˣ → R⸨X⸩) h1
      simp only [Units.val_mul, Units.val_one] at hv
      have heq : 1 - (a : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) =
          ((-(a * q ^ n) : (R⸨X⸩)ˣ) : R⸨X⸩) * (1 - (↑a⁻¹ : R⸨X⸩) * (q : R⸨X⸩) ^ (N₂ + k)) := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← hn, Units.val_neg, Units.val_mul]
        linear_combination -hv
      have hinv_u : ((-(a * q ^ n) : (R⸨X⸩)ˣ)⁻¹ : (R⸨X⸩)ˣ) = -(a⁻¹ * q ^ (-n)) :=
        inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg]; exact h1)
      change (C : WithTop ℤ) ≤ (f n).orderTop
      dsimp [f]; rw [heq, ring_inverse_mul_comm_ring, Ring.inverse_unit, hinv_u]
      have hC_le : (C : WithTop ℤ) ≤ (↑a⁻¹ : R⸨X⸩).orderTop :=
        (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_ge_neg_order_natAbs (↑a⁻¹ : R⸨X⸩))
      have hneg_ord : (↑a⁻¹ : R⸨X⸩).orderTop ≤
          (((-(a⁻¹ * q ^ (-n)) : (R⸨X⸩)ˣ) : R⸨X⸩)).orderTop := by
        rw [Units.val_neg, orderTop_neg, Units.val_mul, hn, zpow_natCast, Units.val_pow_eq_pow_val]
        simpa [add_zero] using (add_le_add le_rfl (hq_nn (N₂ + k))).trans orderTop_add_le_mul
      simpa [add_zero] using (add_le_add (hC_le.trans hneg_ord)
        (orderTop_ring_inverse_one_sub_of_orderTop_pos hu).ge).trans orderTop_add_le_mul
    · have hle : ((f n).order.natAbs : ℤ) ≤ S := Finset.single_le_sum
        (f := fun k ↦ ((f k).order.natAbs : ℤ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_Icc.mpr (by omega))
      exact (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_ge_neg_order_natAbs (f n))

/-- Cofinite order bound for the bilateral single-pole partial-fraction summand in `R⸨X⸩`. -/
theorem finite_threePoleSingleUnitTerm {R : Type*} [CommRing R] (b₁ b₂ b₃ q : (R⸨X⸩)ˣ)
    (hq : 0 < (q : R⸨X⸩).orderTop) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (((((-1 : (R⸨X⸩)ˣ) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
          (b₁ ^ 2 * q / (b₂ * b₃)) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        Ring.inverse (1 - (b₁ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))).orderTop}.Finite := by
  by_cases hR : Subsingleton R
  · refine Set.finite_empty.subset fun n hn ↦ ?_
    have : Subsingleton R⸨X⸩ := ⟨fun x y ↦ HahnSeries.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
    exact hn (by
      rw [Subsingleton.elim (_ * Ring.inverse _) (0 : R⸨X⸩), orderTop_zero]; exact le_top)
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  obtain ⟨Cinv, hCinv⟩ := orderTop_ring_inverse_one_sub_unit_zpow_ge b₁ q hq
  set C₀ : ℤ := -((b₁ : R⸨X⸩).order.natAbs : ℤ) + Cinv
  have hfin := finite_quad_unit_term (b₁ ^ 2 * q / (b₂ * b₃)) (q : R⸨X⸩) hq
    (fun n ↦ (-1 : (R⸨X⸩)ˣ) ^ n) neg_one_unit_zpow_or
    (fun n ↦ (3 * n * (n + 1) / 2).toNat)
    (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      have h3 : 6 ≤ 3 * n * (n + 1) := by
        rcases le_or_gt n (-2) with h1 | h1; · nlinarith
        · have : 2 ≤ n := by omega
          nlinarith
      have := two_mul_three_tri n; omega)
    (fun n ↦ by
      have h2t := two_mul_three_tri n
      have hnat : ((3 * n * (n + 1) / 2).toNat : ℤ) = 3 * n * (n + 1) / 2 :=
        Int.toNat_of_nonneg (three_mul_tri_nonneg n)
      have hsq : (n.natAbs : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
      rcases le_or_gt 0 n with hn0 | hn0
      · have := Int.natAbs_of_nonneg hn0; nlinarith
      · have : (n.natAbs : ℤ) = -n := by omega
        nlinarith)
    1 0 (D - C₀)
  refine hfin.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢; intro hquad; apply hn
  rw [show ((((-1 : (R⸨X⸩)ˣ) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
          (b₁ ^ 2 * q / (b₂ * b₃)) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        Ring.inverse (1 - (b₁ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))) =
      ((b₁ : R⸨X⸩) * Ring.inverse (1 - (b₁ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))) *
        ((((-1 : (R⸨X⸩)ˣ) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) *
          (q : R⸨X⸩) ^ (3 * n * (n + 1) / 2).toNat *
          ((((b₁ ^ 2 * q / (b₂ * b₃)) ^ (1 * n + 0) : (R⸨X⸩)ˣ) : R⸨X⸩))) by
    rw [one_mul, add_zero, show (q : R⸨X⸩) ^ (3 * n * (n + 1) / 2).toNat =
        (((q ^ (3 * n * (n + 1) / 2) : (R⸨X⸩)ˣ) : R⸨X⸩)) by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast,
        Int.toNat_of_nonneg (three_mul_tri_nonneg n)],
      Units.val_mul, Units.val_mul, Units.val_mul]; ring,
    show D = C₀ + (D - C₀) by ring]
  exact orderTop_mul_ge (orderTop_mul_ge (orderTop_ge_neg_order_natAbs (b₁ : R⸨X⸩)) (hCinv n))
    hquad

/-- Unit-valued bilateral summable family over `R⸨X⸩` for the single-pole term in
`chan_three_pole_pf_unit`, guarded to `0` when `¬ 0 < (q : R⸨X⸩).orderTop`. -/
noncomputable def threePoleSingleUnitFamily {R : Type*} [CommRing R]
    (b₁ b₂ b₃ q : (R⸨X⸩)ˣ) : HahnSeries.SummableFamily ℤ R ℤ := by
  classical
  exact if hq : 0 < (q : R⸨X⸩).orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦
      ((((-1 : (R⸨X⸩)ˣ) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
        (b₁ ^ 2 * q / (b₂ * b₃)) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        Ring.inverse (1 - (b₁ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))))
      (finite_threePoleSingleUnitTerm b₁ b₂ b₃ q hq)
  else 0

/-- Pointwise evaluation of `threePoleSingleUnitFamily` when `0 < (q : R⸨X⸩).orderTop`. -/
@[simp, grind =]
theorem threePoleSingleUnitFamily_apply {R : Type*} [CommRing R]
    (b₁ b₂ b₃ : (R⸨X⸩)ˣ) {q : (R⸨X⸩)ˣ} (hq : 0 < (q : R⸨X⸩).orderTop) (n : ℤ) :
    threePoleSingleUnitFamily b₁ b₂ b₃ q n =
      ((((-1 : (R⸨X⸩)ˣ) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
        (b₁ ^ 2 * q / (b₂ * b₃)) ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)) *
        Ring.inverse (1 - (b₁ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))) := by
  classical
  rw [threePoleSingleUnitFamily, dite_eq_left hq]
  exact summableFamilyOfOrderTopFinite_apply _ _ n

/-- Bilateral summable family over `K⸨X⸩` for the single-pole sum
`n ↦ (-1)^n b₁ q^{3n(n+1)/2} (b₁^2 q / (b₂ b₃))^n / (1 - b₁ q^n)`, guarded to `0` when
`¬ (0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0)`. -/
noncomputable def threePoleSingleFamily {K : Type*} [Field K] (b₁ b₂ b₃ q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact if h : 0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 then
    threePoleSingleUnitFamily (Units.mk0 b₁ h.2.2.1) (Units.mk0 b₂ h.2.2.2.1)
      (Units.mk0 b₃ h.2.2.2.2) (Units.mk0 q h.2.1)
  else 0

private lemma threePoleSingleFamily_eq_unit {K : Type*} [Field K] {b₁ b₂ b₃ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) :
    threePoleSingleFamily b₁ b₂ b₃ q =
      threePoleSingleUnitFamily (Units.mk0 b₁ hb₁) (Units.mk0 b₂ hb₂) (Units.mk0 b₃ hb₃)
        (Units.mk0 q hq0) := by
  classical
  change (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ b₃ ≠ 0 then _ else 0) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨hq, hq0, hb₁, hb₂, hb₃⟩ h

/-- Pointwise evaluation of `threePoleSingleFamily`. -/
@[simp, grind =]
theorem threePoleSingleFamily_apply {K : Type*} [Field K] {b₁ b₂ b₃ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) (n : ℤ) :
    threePoleSingleFamily b₁ b₂ b₃ q n =
      (-1 : K⸨X⸩) ^ n * b₁ * q ^ (3 * n * (n + 1) / 2) *
        (b₁ ^ 2 * q / (b₂ * b₃)) ^ n / (1 - b₁ * q ^ n) := by
  rw [threePoleSingleFamily_eq_unit hq hq0 hb₁ hb₂ hb₃,
    threePoleSingleUnitFamily_apply _ _ _ (by simpa using hq)]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_mk0,
    Ring.inverse_eq_inv, div_eq_mul_inv]

private lemma orderTop_qPoch_tail_nonneg {R : Type*} [CommRing R] [Nontrivial R]
    {u q : R⸨X⸩} (hu : 0 < u.orderTop) (hq : 0 < q.orderTop) (K : ℕ) :
    (0 : WithTop ℤ) ≤ (TauCeti.qPochhammer u q K).orderTop ∧
    (0 : WithTop ℤ) ≤ (Ring.inverse (TauCeti.qPochhammer u q K)).orderTop := by
  rw [TauCeti.qPochhammer_def]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ring_inverse_mul_comm_ring]
    have hqk : 0 ≤ (q ^ k).orderTop := by
      cases k with
      | zero => simp
      | succ d => exact (nsmul_nonneg hq.le (d + 1)).trans orderTop_nsmul_le_orderTop_pow
    have huk : 0 < (u * q ^ k).orderTop :=
      (add_pos_of_pos_of_nonneg hu hqk).trans_le orderTop_add_le_mul
    exact ⟨by simpa using (add_le_add ih.1 (orderTop_one_sub_eq_zero huk).ge).trans
                orderTop_add_le_mul,
      by simpa using (add_le_add ih.2
                (orderTop_ring_inverse_one_sub_of_orderTop_pos huk).ge).trans
                orderTop_add_le_mul⟩

private lemma uniform_orderTop_of_split {R : Type*} [CommRing R] (g : ℕ → R⸨X⸩) (N₀ : ℕ)
    (hsplit : ∀ K : ℕ, (g N₀).orderTop ≤ (g (N₀ + K)).orderTop) :
    ∃ C : ℤ, ∀ M : ℕ, (C : WithTop ℤ) ≤ (g M).orderTop := by
  refine ⟨-∑ m ∈ Finset.range (N₀ + 1), ((g m).order.natAbs : ℤ), fun M ↦ ?_⟩
  have hle : ∀ m ≤ N₀, ((-∑ k ∈ Finset.range (N₀ + 1), ((g k).order.natAbs : ℤ) : ℤ) :
      WithTop ℤ) ≤ (g m).orderTop := fun m hm ↦ (WithTop.coe_le_coe.mpr (by
    have := Finset.single_le_sum (f := fun k ↦ ((g k).order.natAbs : ℤ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega : m < N₀ + 1))
    omega)).trans (orderTop_ge_neg_order_natAbs (g m))
  rcases le_or_gt M N₀ with hM | hM
  · exact hle M hM
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ M by omega)
    exact (hle N₀ le_rfl).trans (hsplit K)

private lemma uniform_orderTop_qPoch_and_inv {R : Type*} [CommRing R] [Nontrivial R]
    (x q : R⸨X⸩) (hq : 0 < q.orderTop) :
    (∃ C : ℤ, ∀ M : ℕ, (C : WithTop ℤ) ≤ (TauCeti.qPochhammer x q M).orderTop) ∧
    (∃ C : ℤ, ∀ M : ℕ,
      (C : WithTop ℤ) ≤ (Ring.inverse (TauCeti.qPochhammer x q M)).orderTop) := by
  obtain ⟨N₀, hN₀⟩ := exists_orderTop_pos_mul_pow x hq
  exact ⟨uniform_orderTop_of_split _ N₀ fun K ↦ by
      rw [TauCeti.qPochhammer_add, ← add_zero (TauCeti.qPochhammer x q N₀).orderTop]
      exact (add_le_add le_rfl (orderTop_qPoch_tail_nonneg hN₀ hq K).1).trans orderTop_add_le_mul,
    uniform_orderTop_of_split _ N₀ fun K ↦ by
      rw [TauCeti.qPochhammer_add, ring_inverse_mul_comm_ring,
        ← add_zero (Ring.inverse (TauCeti.qPochhammer x q N₀)).orderTop]
      exact (add_le_add le_rfl (orderTop_qPoch_tail_nonneg hN₀ hq K).2).trans orderTop_add_le_mul⟩

private lemma uniform_orderTop_pair_qPoch_ge {R : Type*} [CommRing R] [Nontrivial R]
    (x y q : R⸨X⸩) (hq : 0 < q.orderTop) :
    (∃ C : ℤ, ∀ M N : ℕ, (C : WithTop ℤ) ≤
      (TauCeti.qPochhammer x q M * TauCeti.qPochhammer y q N).orderTop) ∧
    (∃ C : ℤ, ∀ M N : ℕ, (C : WithTop ℤ) ≤
      (Ring.inverse (TauCeti.qPochhammer x q M * TauCeti.qPochhammer y q N)).orderTop) := by
  obtain ⟨⟨Cx, hCx⟩, ⟨Dx, hDx⟩⟩ := uniform_orderTop_qPoch_and_inv x q hq
  obtain ⟨⟨Cy, hCy⟩, ⟨Dy, hDy⟩⟩ := uniform_orderTop_qPoch_and_inv y q hq
  refine ⟨⟨Cx + Cy, fun M N ↦ orderTop_mul_ge (hCx M) (hCy N)⟩,
    ⟨Dx + Dy, fun M N ↦ by
      rw [ring_inverse_mul_comm_ring]; exact orderTop_mul_ge (hDx M) (hDy N)⟩⟩

private lemma uniform_orderTop_six_qPoch_ge {R : Type*} [CommRing R] [Nontrivial R]
    (x₁ y₁ x₂ y₂ x₃ y₃ q : R⸨X⸩) (hq : 0 < q.orderTop) :
    (∃ C : ℤ, ∀ M₁ N₁ M₂ N₂ M₃ N₃ : ℕ, (C : WithTop ℤ) ≤
      ((TauCeti.qPochhammer x₁ q M₁ * TauCeti.qPochhammer y₁ q N₁) *
        (TauCeti.qPochhammer x₂ q M₂ * TauCeti.qPochhammer y₂ q N₂) *
        (TauCeti.qPochhammer x₃ q M₃ * TauCeti.qPochhammer y₃ q N₃)).orderTop) ∧
    (∃ C : ℤ, ∀ M₁ N₁ M₂ N₂ M₃ N₃ : ℕ, (C : WithTop ℤ) ≤
      (Ring.inverse ((TauCeti.qPochhammer x₁ q M₁ * TauCeti.qPochhammer y₁ q N₁) *
        (TauCeti.qPochhammer x₂ q M₂ * TauCeti.qPochhammer y₂ q N₂) *
        (TauCeti.qPochhammer x₃ q M₃ * TauCeti.qPochhammer y₃ q N₃))).orderTop) := by
  obtain ⟨⟨C₁, hC₁⟩, ⟨D₁, hD₁⟩⟩ := uniform_orderTop_pair_qPoch_ge x₁ y₁ q hq
  obtain ⟨⟨C₂, hC₂⟩, ⟨D₂, hD₂⟩⟩ := uniform_orderTop_pair_qPoch_ge x₂ y₂ q hq
  obtain ⟨⟨C₃, hC₃⟩, ⟨D₃, hD₃⟩⟩ := uniform_orderTop_pair_qPoch_ge x₃ y₃ q hq
  refine ⟨⟨C₁ + C₂ + C₃, fun M₁ N₁ M₂ N₂ M₃ N₃ ↦
      orderTop_mul_ge (orderTop_mul_ge (hC₁ M₁ N₁) (hC₂ M₂ N₂)) (hC₃ M₃ N₃)⟩,
    ⟨D₁ + D₂ + D₃, fun M₁ N₁ M₂ N₂ M₃ N₃ ↦ by
      rw [ring_inverse_mul_comm_ring, ring_inverse_mul_comm_ring]
      exact orderTop_mul_ge (orderTop_mul_ge (hD₁ M₁ N₁) (hD₂ M₂ N₂)) (hD₃ M₃ N₃)⟩⟩

private lemma isUnit_qPochInf_of_forall_isUnit {R : Type*} [CommRing R] (x : R⸨X⸩) {q : R⸨X⸩}
    (hq : 0 < q.orderTop) (hx : ∀ k : ℕ, IsUnit (1 - x * q ^ k)) : IsUnit (qPochInf x q) := by
  obtain ⟨N₀, hN₀⟩ := exists_orderTop_pos_mul_pow x hq
  rw [qPochInf_eq_qPochhammer_mul x hq N₀, TauCeti.qPochhammer_def]
  exact ((isUnit_and_ring_inverse_prod (Finset.range N₀) (fun k ↦ 1 - x * q ^ k)
    fun k _ ↦ hx k).1).mul (isUnit_qPochInf_of_orderTop_pos hN₀ hq)

private lemma isUnit_qBracketUnit_of_forall_isUnit {R : Type*} [CommRing R] (a q : (R⸨X⸩)ˣ)
    (hq : 0 < (q : R⸨X⸩).orderTop)
    (ha : ∀ n : ℤ, IsUnit (1 - (a : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))) :
    IsUnit (qBracketUnit a (q : R⸨X⸩)) := by
  rw [qBracketUnit_def]
  refine (isUnit_qPochInf_of_forall_isUnit (a : R⸨X⸩) hq fun k ↦ ?_).mul
    (isUnit_qPochInf_of_forall_isUnit ((q : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) hq fun k ↦ ?_)
  · simpa only [zpow_natCast, Units.val_pow_eq_pow_val] using ha (k : ℤ)
  · have hsw := isUnit_one_sub_swap_div_pt 1 a q ((k + 1 : ℕ) : ℤ)
      (by simpa only [div_one] using ha (-((k + 1 : ℕ) : ℤ)))
    rwa [show ((1 / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ ((k + 1 : ℕ) : ℤ) : (R⸨X⸩)ˣ) : R⸨X⸩)) =
        (q : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩) * (q : R⸨X⸩) ^ k by
      rw [one_div, zpow_natCast, Units.val_pow_eq_pow_val, pow_succ']; ring] at hsw

private lemma orderTop_mul_sub_mul_ge {R : Type*} [CommRing R] {a₁ a₂ b₁ b₂ : R⸨X⸩}
    {C D : ℤ} (ha : (C : WithTop ℤ) ≤ a₁.orderTop) (hb : (C : WithTop ℤ) ≤ b₂.orderTop)
    (hda : ((D - C : ℤ) : WithTop ℤ) ≤ (a₁ - a₂).orderTop)
    (hdb : ((D - C : ℤ) : WithTop ℤ) ≤ (b₁ - b₂).orderTop) :
    (D : WithTop ℤ) ≤ (a₁ * b₁ - a₂ * b₂).orderTop := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  exact le_trans (le_min
    (by simpa [show C + (D - C) = D by ring] using orderTop_mul_ge ha hdb)
    (by simpa [show (D - C) + C = D by ring] using orderTop_mul_ge hda hb))
    min_orderTop_le_orderTop_add

private lemma orderTop_pair_qPoch_sub_ge {R : Type*} [CommRing R] [Nontrivial R]
    (x y q : R⸨X⸩) (hq : 0 < q.orderTop) (D : ℤ) :
    ∃ B : ℕ, ∀ M N : ℕ, B ≤ M → B ≤ N →
      (D : WithTop ℤ) ≤ (TauCeti.qPochhammer x q M * TauCeti.qPochhammer y q N -
        qPochInf x q * qPochInf y q).orderTop := by
  obtain ⟨⟨Cx, hCx⟩, _⟩ := uniform_orderTop_qPoch_and_inv x q hq
  set C : ℤ := min Cx (-((qPochInf y q).order.natAbs : ℤ))
  obtain ⟨B₁, hB₁⟩ := orderTop_sub_prod_range_qPochInf x hq (D - C)
  obtain ⟨B₂, hB₂⟩ := orderTop_sub_prod_range_qPochInf y hq (D - C)
  refine ⟨max B₁ B₂, fun M N hM hN ↦ orderTop_mul_sub_mul_ge
    ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (hCx M))
    ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (orderTop_ge_neg_order_natAbs _))
    (by rw [← orderTop_neg, neg_sub]; exact hB₁ M ((le_max_left _ _).trans hM))
    (by rw [← orderTop_neg, neg_sub]; exact hB₂ N ((le_max_right _ _).trans hN))⟩

private lemma orderTop_six_qPoch_sub_ge {R : Type*} [CommRing R] [Nontrivial R]
    (x₁ y₁ x₂ y₂ x₃ y₃ q : R⸨X⸩) (hq : 0 < q.orderTop) (D : ℤ) :
    ∃ B : ℕ, ∀ M₁ N₁ M₂ N₂ M₃ N₃ : ℕ,
      B ≤ M₁ → B ≤ N₁ → B ≤ M₂ → B ≤ N₂ → B ≤ M₃ → B ≤ N₃ →
      (D : WithTop ℤ) ≤
        ((TauCeti.qPochhammer x₁ q M₁ * TauCeti.qPochhammer y₁ q N₁) *
          (TauCeti.qPochhammer x₂ q M₂ * TauCeti.qPochhammer y₂ q N₂) *
          (TauCeti.qPochhammer x₃ q M₃ * TauCeti.qPochhammer y₃ q N₃) -
          (qPochInf x₁ q * qPochInf y₁ q) *
          (qPochInf x₂ q * qPochInf y₂ q) *
          (qPochInf x₃ q * qPochInf y₃ q)).orderTop := by
  obtain ⟨⟨C₁, hC₁⟩, _⟩ := uniform_orderTop_pair_qPoch_ge x₁ y₁ q hq
  obtain ⟨⟨C₂, hC₂⟩, _⟩ := uniform_orderTop_pair_qPoch_ge x₂ y₂ q hq
  set C : ℤ := min C₁ (min C₂ (min (2 * C₁) (min
    (-((qPochInf x₂ q * qPochInf y₂ q).order.natAbs : ℤ))
    (-((qPochInf x₃ q * qPochInf y₃ q).order.natAbs : ℤ)))))
  set C' : ℤ := min C (2 * C)
  obtain ⟨B₁, hB₁⟩ := orderTop_pair_qPoch_sub_ge x₁ y₁ q hq (D - C' - C)
  obtain ⟨B₂, hB₂⟩ := orderTop_pair_qPoch_sub_ge x₂ y₂ q hq (D - C' - C)
  obtain ⟨B₃, hB₃⟩ := orderTop_pair_qPoch_sub_ge x₃ y₃ q hq (D - C')
  refine ⟨max B₁ (max B₂ B₃), fun M₁ N₁ M₂ N₂ M₃ N₃ hM₁ hN₁ hM₂ hN₂ hM₃ hN₃ ↦ ?_⟩
  have h1 : (C : WithTop ℤ) ≤
      (TauCeti.qPochhammer x₁ q M₁ * TauCeti.qPochhammer y₁ q N₁).orderTop :=
    (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (hC₁ M₁ N₁)
  have h12 := orderTop_mul_sub_mul_ge h1 ((WithTop.coe_le_coe.mpr (by omega)).trans
      (orderTop_ge_neg_order_natAbs (qPochInf x₂ q * qPochInf y₂ q)))
    (hB₁ M₁ N₁ ((le_max_left _ _).trans hM₁) ((le_max_left _ _).trans hN₁))
    (hB₂ M₂ N₂ ((le_max_left B₂ B₃).trans (le_max_right B₁ _) |>.trans hM₂)
      ((le_max_left B₂ B₃).trans (le_max_right B₁ _) |>.trans hN₂))
  exact orderTop_mul_sub_mul_ge ((WithTop.coe_le_coe.mpr (show C' ≤ C + C by omega)).trans
      (orderTop_mul_ge h1 ((WithTop.coe_le_coe.mpr (show C ≤ C₂ by omega)).trans (hC₂ M₂ N₂))))
    ((WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_ge_neg_order_natAbs _)) h12
    (hB₃ M₃ N₃ ((le_max_right B₂ B₃).trans (le_max_right B₁ _) |>.trans hM₃)
      ((le_max_right B₂ B₃).trans (le_max_right B₁ _) |>.trans hN₃))

private lemma isUnit_threePoleDenFactor {R : Type*} [CommRing R] (a b c q : (R⸨X⸩)ˣ)
    (N : ℕ) (n : ℤ) (hqq : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - (q : R⸨X⸩) ^ k))
    (hab : ∀ k : ℤ, IsUnit (1 - ((b / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (hac : ∀ k : ℤ, IsUnit (1 - ((c / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩)))) :
    IsUnit (threePoleDenFactor a b c q N n) := by
  have hI : ∀ {x : R⸨X⸩} {M : ℕ}, (∀ k < M, IsUnit (1 - x * (q : R⸨X⸩) ^ k)) →
      IsUnit (TauCeti.qPochhammer x (q : R⸨X⸩) M) := fun {x M} hx ↦ by
    rw [TauCeti.qPochhammer_def]
    exact (isUnit_and_ring_inverse_prod (Finset.range M) (fun k ↦ 1 - x * (q : R⸨X⸩) ^ k)
      fun k hk ↦ hx k (Finset.mem_range.mp hk)).1
  have hI_q : ∀ M : ℕ, IsUnit (TauCeti.qPochhammer (q : R⸨X⸩) (q : R⸨X⸩) M) := fun M ↦
    hI fun k _ ↦ by rw [← pow_succ']; exact hqq (k + 1) (by omega)
  have hI_div : ∀ (d : (R⸨X⸩)ˣ),
      (∀ k : ℤ, IsUnit (1 - ((d / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩)))) →
      (∀ M : ℕ, IsUnit (TauCeti.qPochhammer ((d : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) (q : R⸨X⸩) M)) ∧
      (∀ M : ℕ, IsUnit (TauCeti.qPochhammer ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑d⁻¹ : R⸨X⸩))
        (q : R⸨X⸩) M)) := fun d hd ↦ ⟨fun M ↦ hI fun k _ ↦ by
    simpa only [div_eq_mul_inv, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val] using
      hd (k : ℤ),
    fun M ↦ hI fun k _ ↦ by
      have hsw := isUnit_one_sub_swap_div_pt a d q ((k + 1 : ℕ) : ℤ) (hd _)
      rwa [show ((a / d : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ ((k + 1 : ℕ) : ℤ) : (R⸨X⸩)ˣ) : R⸨X⸩)) =
          (q : R⸨X⸩) * (a : R⸨X⸩) * (↑d⁻¹ : R⸨X⸩) * (q : R⸨X⸩) ^ k by
        rw [div_eq_mul_inv, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_succ']
        ring] at hsw⟩
  rw [threePoleDenFactor]
  exact ((hI_q _).mul (hI_q _)).mul (((hI_div b hab).1 _).mul ((hI_div b hab).2 _)) |>.mul
    (((hI_div c hac).1 _).mul ((hI_div c hac).2 _))

private lemma threePoleWeighted_tendsto {R : Type*} [CommRing R] [Nontrivial R]
    (a b c q : (R⸨X⸩)ˣ) (hq : 0 < (q : R⸨X⸩).orderTop)
    (hqq : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - (q : R⸨X⸩) ^ k))
    (hab : ∀ k : ℤ, IsUnit (1 - ((b / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (hac : ∀ k : ℤ, IsUnit (1 - ((c / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (t : R⸨X⸩) (numN : ℕ → R⸨X⸩) (numInf : R⸨X⸩) (Cnum : ℤ)
    (hCnum : ∀ N : ℕ, (Cnum : WithTop ℤ) ≤ (numN N).orderTop)
    (hnum_lim : ∀ D : ℤ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N → (D : WithTop ℤ) ≤ (numN N - numInf).orderTop)
    (n D : ℤ) :
    ∃ B : ℕ, n.natAbs ≤ B ∧ ∀ N : ℕ, B ≤ N →
      (D : WithTop ℤ) ≤ (t * numN N * Ring.inverse (threePoleDenFactor a b c q N n) -
        t * (numInf * Ring.inverse (jSeries 1 (q : R⸨X⸩) ^ 2 * qBracketUnit (b / a) (q : R⸨X⸩) *
          qBracketUnit (c / a) (q : R⸨X⸩)))).orderTop := by
  let denInf : R⸨X⸩ :=
    jSeries 1 (q : R⸨X⸩) ^ 2 * qBracketUnit (b / a) (q : R⸨X⸩) * qBracketUnit (c / a) (q : R⸨X⸩)
  have hdenInf_unit : IsUnit denInf := (((isUnit_jSeries one_pos hq).pow 2).mul
    (isUnit_qBracketUnit_of_forall_isUnit (b / a) q hq hab)).mul
    (isUnit_qBracketUnit_of_forall_isUnit (c / a) q hq hac)
  obtain ⟨_, ⟨Cinv_den, hCinv_den⟩⟩ := uniform_orderTop_six_qPoch_ge
    (q : R⸨X⸩) (q : R⸨X⸩) ((b : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑b⁻¹ : R⸨X⸩))
    ((c : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑c⁻¹ : R⸨X⸩)) (q : R⸨X⸩) hq
  set CT₀ : ℤ := -(t.order.natAbs : ℤ)
  set Cinv_inf : ℤ := -((Ring.inverse denInf).order.natAbs : ℤ)
  set Cprod : ℤ := min Cnum Cinv_inf; set D₀ : ℤ := D - CT₀
  obtain ⟨Bnum, hBnum⟩ := hnum_lim (D₀ - Cprod)
  obtain ⟨Bden, hBden⟩ := orderTop_six_qPoch_sub_ge
    (q : R⸨X⸩) (q : R⸨X⸩) ((b : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑b⁻¹ : R⸨X⸩))
    ((c : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑c⁻¹ : R⸨X⸩)) (q : R⸨X⸩) hq
    (D₀ - Cprod - Cinv_den - Cinv_inf)
  refine ⟨max n.natAbs (max Bnum (Bden + n.natAbs)), le_max_left _ _, fun N hN ↦ ?_⟩
  have hn_le : n.natAbs ≤ N := (le_max_left _ _).trans hN
  have hB₀ : max Bnum (Bden + n.natAbs) ≤ N := (le_max_right _ _).trans hN
  have hden_diff : ((D₀ - Cprod - Cinv_den - Cinv_inf : ℤ) : WithTop ℤ) ≤
      (threePoleDenFactor a b c q N n - denInf).orderTop := by
    have heq_den : denInf =
        (qPochInf (q : R⸨X⸩) (q : R⸨X⸩) * qPochInf (q : R⸨X⸩) (q : R⸨X⸩)) *
        (qPochInf ((b : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) (q : R⸨X⸩) *
          qPochInf ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑b⁻¹ : R⸨X⸩)) (q : R⸨X⸩)) *
        (qPochInf ((c : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) (q : R⸨X⸩) *
          qPochInf ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑c⁻¹ : R⸨X⸩)) (q : R⸨X⸩)) := by
      simp only [denInf, jSeries_def, pow_one, sq, qBracketUnit_def, div_eq_mul_inv,
        Units.val_mul, mul_inv_rev, inv_inv, mul_assoc]
    rw [threePoleDenFactor, heq_den]
    exact hBden (N - n).toNat (N + n).toNat (N - n + 1).toNat (N + n).toNat (N - n + 1).toNat
      (N + n).toNat (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hinv_diff : ((D₀ - Cprod : ℤ) : WithTop ℤ) ≤
      (Ring.inverse (threePoleDenFactor a b c q N n) - Ring.inverse denInf).orderTop := by
    have h1 := Ring.inverse_mul_cancel _ (isUnit_threePoleDenFactor a b c q N n hqq hab hac)
    have h2 := Ring.mul_inverse_cancel _ hdenInf_unit
    rw [show Ring.inverse (threePoleDenFactor a b c q N n) - Ring.inverse denInf =
        Ring.inverse (threePoleDenFactor a b c q N n) *
          (denInf - threePoleDenFactor a b c q N n) * Ring.inverse denInf by
      linear_combination Ring.inverse denInf * h1 -
        Ring.inverse (threePoleDenFactor a b c q N n) * h2,
      show D₀ - Cprod = Cinv_den + (D₀ - Cprod - Cinv_den - Cinv_inf) + Cinv_inf by ring]
    exact orderTop_mul_ge (orderTop_mul_ge (hCinv_den _ _ _ _ _ _)
      (by rw [← orderTop_neg, neg_sub]; exact hden_diff)) (orderTop_ge_neg_order_natAbs _)
  rw [show t * numN N * Ring.inverse (threePoleDenFactor a b c q N n) -
        t * (numInf * Ring.inverse denInf) =
      t * (numN N * Ring.inverse (threePoleDenFactor a b c q N n) -
        numInf * Ring.inverse denInf) by ring, show D = CT₀ + D₀ by ring]
  exact orderTop_mul_ge (orderTop_ge_neg_order_natAbs _) (orderTop_mul_sub_mul_ge
    ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (hCnum N))
    ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (orderTop_ge_neg_order_natAbs _))
    (hBnum N ((le_max_left _ _).trans hB₀)) hinv_diff)

/-- Coefficient-wise limit of a weighted finite three-pole sum over `Icc (-N) N`. -/
theorem threePoleWeighted_cycle_eq {R : Type*} [CommRing R] [Nontrivial R]
    (a b c q : (R⸨X⸩)ˣ) (hq : 0 < (q : R⸨X⸩).orderTop)
    (hqq : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - (q : R⸨X⸩) ^ k))
    (hab : ∀ k : ℤ, IsUnit (1 - ((b / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (hac : ∀ k : ℤ, IsUnit (1 - ((c / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (F : HahnSeries.SummableFamily ℤ R ℤ)
    (hF : ∀ K : ℤ, {n : ℤ | ¬ (K : WithTop ℤ) ≤ (F n).orderTop}.Finite)
    (numN : ℕ → R⸨X⸩) (numInf : R⸨X⸩) (Cnum : ℤ)
    (hCnum : ∀ N : ℕ, (Cnum : WithTop ℤ) ≤ (numN N).orderTop)
    (hnum_lim : ∀ D : ℤ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N → (D : WithTop ℤ) ≤ (numN N - numInf).orderTop)
    (d : ℤ) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          F n * numN N * Ring.inverse (threePoleDenFactor a b c q N n)).coeff d =
        (numInf * Ring.inverse (jSeries 1 (q : R⸨X⸩) ^ 2 * qBracketUnit (b / a) (q : R⸨X⸩) *
            qBracketUnit (c / a) (q : R⸨X⸩)) * F.hsum).coeff d := by
  let cInf : R⸨X⸩ := numInf * Ring.inverse
    (jSeries 1 (q : R⸨X⸩) ^ 2 * qBracketUnit (b / a) (q : R⸨X⸩) * qBracketUnit (c / a) (q : R⸨X⸩))
  obtain ⟨_, ⟨Cd, hCd⟩⟩ := uniform_orderTop_six_qPoch_ge
    (q : R⸨X⸩) (q : R⸨X⸩) ((b : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑b⁻¹ : R⸨X⸩))
    ((c : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) ((q : R⸨X⸩) * (a : R⸨X⸩) * (↑c⁻¹ : R⸨X⸩)) (q : R⸨X⸩) hq
  set Cnd : ℤ := Cnum + Cd
  let Sfin : Finset ℤ :=
    (hF (d + 1 - Cnd)).toFinset ∪ (hF (d + 1 + (cInf.order.natAbs : ℤ))).toFinset
  set N₀ : ℕ := max 1 (Sfin.sup Int.natAbs + 1)
  have hbound : ∀ K n, K ∈ ({d + 1 - Cnd, d + 1 + (cInf.order.natAbs : ℤ)} : Set ℤ) →
      n ∉ Finset.Icc (-(N₀ : ℤ)) N₀ → (K : WithTop ℤ) ≤ (F n).orderTop := fun K n hK hn ↦ by
    by_contra hlt
    have hm : n ∈ Sfin := by
      rcases hK with rfl | rfl
      · exact Finset.mem_union_left _ ((hF _).mem_toFinset.mpr hlt)
      · exact Finset.mem_union_right _ ((hF _).mem_toFinset.mpr hlt)
    have := Finset.le_sup (f := Int.natAbs) hm; exact hn (Finset.mem_Icc.mpr (by omega))
  classical
  choose Bn _ hBn using fun n (_ : n ∈ Finset.Icc (-(N₀ : ℤ)) N₀) ↦
    threePoleWeighted_tendsto a b c q hq hqq hab hac (F n) numN numInf Cnum hCnum hnum_lim n (d + 1)
  set B : ℕ := max N₀ ((Finset.Icc (-(N₀ : ℤ)) N₀).attach.sup fun m ↦ Bn m.1 m.2)
  refine ⟨B, fun N hN ↦ ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hsub : Finset.Icc (-(N₀ : ℤ)) N₀ ⊆ Finset.Icc (-(N : ℤ)) N := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢; omega
  rw [← Finset.sum_sdiff hsub (f := fun n ↦
    F n * numN N * Ring.inverse (threePoleDenFactor a b c q N n)), HahnSeries.coeff_add]
  have hsdiff_zero : (∑ n ∈ Finset.Icc (-(N : ℤ)) N \ Finset.Icc (-(N₀ : ℤ)) N₀,
      F n * numN N * Ring.inverse (threePoleDenFactor a b c q N n)).coeff d = 0 := by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le ?_)
    rw [mul_assoc, show d + 1 = (d + 1 - Cnd) + (Cnum + Cd) by ring]
    exact orderTop_mul_ge (hbound _ n (Or.inl rfl) (Finset.mem_sdiff.mp hn).2)
      (orderTop_mul_ge (hCnum N) (hCd _ _ _ _ _ _))
  have hmid_eq : (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀,
        F n * numN N * Ring.inverse (threePoleDenFactor a b c q N n)).coeff d =
      (cInf * ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, F n).coeff d := by
    rw [Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hBn_le : Bn n hn ≤ N := ((Finset.le_sup (f := fun m :
        {x // x ∈ Finset.Icc (-(N₀ : ℤ)) N₀} ↦ Bn m.1 m.2)
      (Finset.mem_attach _ ⟨n, hn⟩)).trans (le_max_right _ _)).trans hN
    have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le (hBn n hn N hBn_le))
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hc0; rw [hc0, mul_comm]
  have htail_eq : (cInf * ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, F n).coeff d =
      (cInf * F.hsum).coeff d := by
    have hord_f : ((d + 1 + (cInf.order.natAbs : ℤ) : ℤ) : WithTop ℤ) ≤
        (F.hsum - ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) N₀, F n).orderTop := by
      rw [le_orderTop_iff_forall]; intro g hg
      rw [HahnSeries.coeff_sub, HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_sum,
        sub_eq_zero]
      refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
      simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hn ⊢
      by_contra hnot
      exact hn (HahnSeries.coeff_eq_zero_of_lt_orderTop
        (hg.trans_le (hbound _ n (Or.inr rfl) hnot)))
    have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le
        (by simpa [show -(cInf.order.natAbs : ℤ) + (d + 1 + (cInf.order.natAbs : ℤ)) =
          d + 1 by ring] using orderTop_mul_ge (orderTop_ge_neg_order_natAbs cInf) hord_f))
    rw [mul_sub, HahnSeries.coeff_sub, sub_eq_zero] at hc0; exact hc0.symm
  rw [hsdiff_zero, zero_add, hmid_eq, htail_eq]

private lemma chan_three_pole_cycle_eq {R : Type*} [CommRing R] [Nontrivial R]
    (a b c q : (R⸨X⸩)ˣ) (hq : 0 < (q : R⸨X⸩).orderTop)
    (hqq : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - (q : R⸨X⸩) ^ k))
    (hab : ∀ k : ℤ, IsUnit (1 - ((b / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (hac : ∀ k : ℤ, IsUnit (1 - ((c / a : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ k : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (d : ℤ) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, threePoleFiniteSingle a b c q N n).coeff d =
        (qBracketUnit a (q : R⸨X⸩) * qBracketUnit b (q : R⸨X⸩) * qBracketUnit c (q : R⸨X⸩) *
          Ring.inverse (jSeries 1 (q : R⸨X⸩) ^ 2 * qBracketUnit (b / a) (q : R⸨X⸩) *
            qBracketUnit (c / a) (q : R⸨X⸩)) *
          (threePoleSingleUnitFamily a b c q).hsum).coeff d := by
  obtain ⟨⟨Cn, hCn⟩, _⟩ := uniform_orderTop_six_qPoch_ge
    (a : R⸨X⸩) ((q : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩)) (b : R⸨X⸩) ((q : R⸨X⸩) * (↑b⁻¹ : R⸨X⸩))
    (c : R⸨X⸩) ((q : R⸨X⸩) * (↑c⁻¹ : R⸨X⸩)) (q : R⸨X⸩) hq
  have h := threePoleWeighted_cycle_eq a b c q hq hqq hab hac
    (threePoleSingleUnitFamily a b c q)
    (fun K ↦ (finite_threePoleSingleUnitTerm a b c q hq K).subset
      fun n hn ↦ by simpa only [threePoleSingleUnitFamily_apply _ _ _ hq] using hn)
    (threePoleNumFactor a b c q)
    (qBracketUnit a (q : R⸨X⸩) * qBracketUnit b (q : R⸨X⸩) * qBracketUnit c (q : R⸨X⸩)) Cn
    (fun N ↦ hCn (N + 1) N (N + 1) N (N + 1) N) (fun D ↦ by
      obtain ⟨B, hB⟩ := orderTop_six_qPoch_sub_ge (a : R⸨X⸩) ((q : R⸨X⸩) * (↑a⁻¹ : R⸨X⸩))
        (b : R⸨X⸩) ((q : R⸨X⸩) * (↑b⁻¹ : R⸨X⸩)) (c : R⸨X⸩) ((q : R⸨X⸩) * (↑c⁻¹ : R⸨X⸩))
        (q : R⸨X⸩) hq D
      exact ⟨B, fun N hN ↦ by
        simpa only [threePoleNumFactor, qBracketUnit_def] using
          hB (N + 1) N (N + 1) N (N + 1) N (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)⟩) d
  simpa only [threePoleFiniteSingle, threePoleSingleUnitFamily_apply _ _ _ hq] using h

/-- **Chan's three-pole partial-fraction identity** over `R⸨X⸩` for any commutative ring `R`:
unit-valued version in terms of `qBracketUnit`, `jSeries 1 q`, and `threePoleSingleUnitFamily`. -/
theorem chan_three_pole_pf_unit {R : Type*} [CommRing R] (b₁ b₂ b₃ q : (R⸨X⸩)ˣ)
    (hq : 0 < (q : R⸨X⸩).orderTop)
    (hb₁ : ∀ n : ℤ, IsUnit (1 - (b₁ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (hb₂ : ∀ n : ℤ, IsUnit (1 - (b₂ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (hb₃ : ∀ n : ℤ, IsUnit (1 - (b₃ : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (h₁₂ : ∀ n : ℤ, IsUnit (1 - ((b₂ / b₁ : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (h₁₃ : ∀ n : ℤ, IsUnit (1 - ((b₃ / b₁ : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩))))
    (h₂₃ : ∀ n : ℤ, IsUnit (1 - ((b₃ / b₂ : (R⸨X⸩)ˣ) : R⸨X⸩) * (((q ^ n : (R⸨X⸩)ˣ) : R⸨X⸩)))) :
    jSeries 1 (q : R⸨X⸩) ^ 2 *
        Ring.inverse (qBracketUnit b₁ (q : R⸨X⸩) * qBracketUnit b₂ (q : R⸨X⸩) *
          qBracketUnit b₃ (q : R⸨X⸩)) =
      Ring.inverse (qBracketUnit (b₂ / b₁) (q : R⸨X⸩) * qBracketUnit (b₃ / b₁) (q : R⸨X⸩)) *
          (threePoleSingleUnitFamily b₁ b₂ b₃ q).hsum +
        Ring.inverse (qBracketUnit (b₃ / b₂) (q : R⸨X⸩) * qBracketUnit (b₁ / b₂) (q : R⸨X⸩)) *
          (threePoleSingleUnitFamily b₂ b₃ b₁ q).hsum +
        Ring.inverse (qBracketUnit (b₁ / b₃) (q : R⸨X⸩) * qBracketUnit (b₂ / b₃) (q : R⸨X⸩)) *
          (threePoleSingleUnitFamily b₃ b₁ b₂ q).hsum := by
  by_cases hR : Subsingleton R
  · have : Subsingleton R⸨X⸩ := ⟨fun x y ↦ HahnSeries.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
    exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have hqq : ∀ k : ℕ, 1 ≤ k → IsUnit (1 - (q : R⸨X⸩) ^ k) := fun k hk ↦
    isUnit_one_sub_of_orderTop_pos ((WithTop.coe_pos.mpr (by omega : (0 : ℤ) < k)).trans_le
      (orderTop_pow_ge_nat q.ne_zero hq k))
  let numInf : R⸨X⸩ :=
    qBracketUnit b₁ (q : R⸨X⸩) * qBracketUnit b₂ (q : R⸨X⸩) * qBracketUnit b₃ (q : R⸨X⸩)
  let denInf : (R⸨X⸩)ˣ → (R⸨X⸩)ˣ → R⸨X⸩ := fun x y ↦
    jSeries 1 (q : R⸨X⸩) ^ 2 * qBracketUnit x (q : R⸨X⸩) * qBracketUnit y (q : R⸨X⸩)
  let c₁ := numInf * Ring.inverse (denInf (b₂ / b₁) (b₃ / b₁))
  let c₂ := numInf * Ring.inverse (denInf (b₃ / b₂) (b₁ / b₂))
  let c₃ := numInf * Ring.inverse (denInf (b₁ / b₃) (b₂ / b₃))
  have hlim : (1 : R⸨X⸩) = c₁ * (threePoleSingleUnitFamily b₁ b₂ b₃ q).hsum +
      c₂ * (threePoleSingleUnitFamily b₂ b₃ b₁ q).hsum +
      c₃ * (threePoleSingleUnitFamily b₃ b₁ b₂ q).hsum := by
    ext d
    obtain ⟨B₁, hB₁⟩ := chan_three_pole_cycle_eq b₁ b₂ b₃ q hq hqq h₁₂ h₁₃ d
    obtain ⟨B₂, hB₂⟩ := chan_three_pole_cycle_eq b₂ b₃ b₁ q hq hqq h₂₃
      (fun k ↦ isUnit_one_sub_swap_div_pt b₁ b₂ q k (h₁₂ (-k))) d
    obtain ⟨B₃, hB₃⟩ := chan_three_pole_cycle_eq b₃ b₁ b₂ q hq hqq
      (fun k ↦ isUnit_one_sub_swap_div_pt b₁ b₃ q k (h₁₃ (-k)))
      (fun k ↦ isUnit_one_sub_swap_div_pt b₂ b₃ q k (h₂₃ (-k))) d
    set N : ℕ := max 1 (max B₁ (max B₂ B₃))
    have hfin := congrArg (fun x : R⸨X⸩ ↦ x.coeff d)
      (finite_three_pole_unit b₁ b₂ b₃ q (N := N) (le_max_left _ _) (fun m _ ↦ hb₁ m)
        (fun m _ ↦ hb₂ m) (fun m _ ↦ hb₃ m) (fun k hk _ ↦ hqq k hk) (fun k _ ↦ h₁₂ k)
        (fun k _ ↦ h₁₃ k) (fun k _ ↦ h₂₃ k))
    have h1 := hB₁ N ((le_max_left _ _).trans (le_max_right _ _))
    have h2 := hB₂ N (((le_max_left B₂ B₃).trans (le_max_right B₁ _)).trans (le_max_right _ _))
    have h3 := hB₃ N (((le_max_right B₂ B₃).trans (le_max_right B₁ _)).trans (le_max_right _ _))
    have hn2 : qBracketUnit b₂ (q : R⸨X⸩) * qBracketUnit b₃ (q : R⸨X⸩) *
        qBracketUnit b₁ (q : R⸨X⸩) = numInf := by dsimp [numInf]; ring
    have hn3 : qBracketUnit b₃ (q : R⸨X⸩) * qBracketUnit b₁ (q : R⸨X⸩) *
        qBracketUnit b₂ (q : R⸨X⸩) = numInf := by dsimp [numInf]; ring
    rw [hn2] at h2; rw [hn3] at h3
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add] at hfin ⊢; rw [← h1, ← h2, ← h3]; exact hfin
  have hnum_unit : IsUnit numInf :=
    ((isUnit_qBracketUnit_of_forall_isUnit b₁ q hq hb₁).mul
      (isUnit_qBracketUnit_of_forall_isUnit b₂ q hq hb₂)).mul
      (isUnit_qBracketUnit_of_forall_isUnit b₃ q hq hb₃)
  have hj_unit : IsUnit (jSeries 1 (q : R⸨X⸩) ^ 2) := (isUnit_jSeries one_pos hq).pow 2
  have hmul := congrArg (fun x : R⸨X⸩ ↦ jSeries 1 (q : R⸨X⸩) ^ 2 * Ring.inverse numInf * x) hlim
  have hden_split : ∀ x y : (R⸨X⸩)ˣ,
      jSeries 1 (q : R⸨X⸩) ^ 2 * Ring.inverse numInf * (numInf * Ring.inverse (denInf x y)) =
      Ring.inverse (qBracketUnit x (q : R⸨X⸩) * qBracketUnit y (q : R⸨X⸩)) := fun x y ↦ by
    dsimp [denInf]
    rw [mul_assoc (jSeries 1 _ ^ 2) (qBracketUnit x _),
      ring_inverse_mul_comm_ring (jSeries 1 _ ^ 2)]
    calc jSeries 1 _ ^ 2 * Ring.inverse numInf * (numInf * (Ring.inverse (jSeries 1 _ ^ 2) *
            Ring.inverse (qBracketUnit x _ * qBracketUnit y _)))
        = (jSeries 1 _ ^ 2 * Ring.inverse (jSeries 1 _ ^ 2)) * (Ring.inverse numInf * numInf) *
            Ring.inverse (qBracketUnit x _ * qBracketUnit y _) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hj_unit, Ring.inverse_mul_cancel _ hnum_unit,
          one_mul, one_mul]
  rw [mul_one, mul_add, mul_add, ← mul_assoc _ c₁, ← mul_assoc _ c₂, ← mul_assoc _ c₃] at hmul
  dsimp only [c₁, c₂, c₃] at hmul
  rwa [hden_split (b₂ / b₁) (b₃ / b₁), hden_split (b₃ / b₂) (b₁ / b₂),
    hden_split (b₁ / b₃) (b₂ / b₃)] at hmul

/-- **Chan's three-pole partial-fraction identity** over `K⸨X⸩` for any field `K`:
`jSeries 1 q ^ 2 / ([b₁, b₂, b₃; q]_\infty) = ...`. -/
theorem chan_three_pole_pf {K : Type*} [Field K] {b₁ b₂ b₃ q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hbq₁ : ∀ n : ℤ, b₁ ≠ q ^ n) (hbq₂ : ∀ n : ℤ, b₂ ≠ q ^ n) (hbq₃ : ∀ n : ℤ, b₃ ≠ q ^ n)
    (h₁₂ : ∀ n : ℤ, b₂ / b₁ ≠ q ^ n) (h₁₃ : ∀ n : ℤ, b₃ / b₁ ≠ q ^ n)
    (h₂₃ : ∀ n : ℤ, b₃ / b₂ ≠ q ^ n) :
    jSeries 1 q ^ 2 / (qBracket b₁ q * qBracket b₂ q * qBracket b₃ q) =
      (threePoleSingleFamily b₁ b₂ b₃ q).hsum / (qBracket (b₂ / b₁) q * qBracket (b₃ / b₁) q) +
      (threePoleSingleFamily b₂ b₃ b₁ q).hsum / (qBracket (b₁ / b₂) q * qBracket (b₃ / b₂) q) +
      (threePoleSingleFamily b₃ b₁ b₂ q).hsum /
        (qBracket (b₁ / b₃) q * qBracket (b₂ / b₃) q) := by
  let ub₁ := Units.mk0 b₁ hb₁; let ub₂ := Units.mk0 b₂ hb₂
  let ub₃ := Units.mk0 b₃ hb₃; let uq := Units.mk0 q hq0
  have hu : ∀ (x : K⸨X⸩) (hx : x ≠ 0), (∀ n : ℤ, x ≠ q ^ n) → ∀ n : ℤ, IsUnit
      (1 - ((Units.mk0 x hx : (K⸨X⸩)ˣ) : K⸨X⸩) * (((uq ^ n : (K⸨X⸩)ˣ) : K⸨X⸩))) :=
    fun x hx hxq n ↦ by
      rw [isUnit_iff_ne_zero, sub_ne_zero, Units.val_mk0, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact fun h1 ↦ hxq (-n) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1.symm)
  have hunit := chan_three_pole_pf_unit ub₁ ub₂ ub₃ uq (by simpa [uq] using hq)
    (hu b₁ hb₁ hbq₁) (hu b₂ hb₂ hbq₂) (hu b₃ hb₃ hbq₃)
    (by simpa [ub₁, ub₂] using hu _ (div_ne_zero hb₂ hb₁) h₁₂)
    (by simpa [ub₁, ub₃] using hu _ (div_ne_zero hb₃ hb₁) h₁₃)
    (by simpa [ub₂, ub₃] using hu _ (div_ne_zero hb₃ hb₂) h₂₃)
  have hqb : ∀ x : (K⸨X⸩)ˣ, qBracketUnit x q = qBracket (x : K⸨X⸩) q :=
    fun x ↦ (qBracket_eq_qBracketUnit x q).symm
  simp only [uq, Units.val_mk0, Ring.inverse_eq_inv, hqb, ub₁, ub₂, ub₃,
    Units.val_div_eq_div_val] at hunit
  rw [← threePoleSingleFamily_eq_unit hq hq0 hb₁ hb₂ hb₃,
    ← threePoleSingleFamily_eq_unit hq hq0 hb₂ hb₃ hb₁,
    ← threePoleSingleFamily_eq_unit hq hq0 hb₃ hb₁ hb₂,
    mul_comm (qBracket (b₃ / b₂) q) (qBracket (b₁ / b₂) q)] at hunit
  simpa only [div_eq_mul_inv, mul_comm _ (qBracket _ q * qBracket _ q)⁻¹] using hunit

end InfiniteThreePole

end Papers.arxiv_2307_09853
