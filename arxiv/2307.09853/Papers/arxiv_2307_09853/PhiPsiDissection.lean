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

public import Papers.arxiv_2307_09853.BerndtPhiPsi

/-!
# `substAlgHom` Compatibility and `φ²` 4-Dissection

Establishes compatibility of `TauCeti.LaurentSeries.substAlgHom` with `qPochInf`, `jSeries`,
`phiSeries`, `psiSeries`, and `qBracket`, and proves the 4-dissection of $\varphi(q)^2$
(`main.tex` `\eqref{v-16}`).

## Main declarations

* `Papers.arxiv_2307_09853.substAlgHom_qPochInf`, `substAlgHom_jSeries`,
  `substAlgHom_phiSeries`, `substAlgHom_psiSeries`, `substAlgHom_qBracket`:
  commutation of Laurent-series substitution with `qPochInf`, `jSeries`, `phiSeries`, `psiSeries`,
  and `qBracket`.
* `Papers.arxiv_2307_09853.phiSeries_mul_psiSeries_sq`:
  $\varphi(q)\,\psi(q^2) = \psi(q)^2$.
* `Papers.arxiv_2307_09853.phiSeries_sq_eq_four_dissect`:
  $\varphi(q)^2 = \varphi(q^4)^2 + 4 q \psi(q^4)^2 + 4 q^2 \psi(q^8)^2$ (`\eqref{v-16}`).

## Source correspondence

`main.tex`: `\eqref{v-16}` (lines 477–485).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

section SubstAndFourDissect

open TauCeti.LaurentSeries in
/-- Substitution by `φ` with `constantCoeff φ = 0` and `φ ≠ 0` preserves `0 < orderTop`. -/
theorem orderTop_substAlgHom_pos {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    {f : K⸨X⸩} (hf : 0 < f.orderTop) :
    0 < (substAlgHom hφ hφ₀ f).orderTop := by
  rw [orderTop_substAlgHom]
  exact nsmul_pos hf (PowerSeries.toNat_order_ne_zero hφ hφ₀)

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `LaurentSeries.qPochInf` when `0 < q.orderTop`. -/
theorem substAlgHom_qPochInf {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    (a : K⸨X⸩) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (qPochInf a q) =
      qPochInf (substAlgHom hφ hφ₀ a) (substAlgHom hφ hφ₀ q) := by
  set S := substAlgHom hφ hφ₀
  have hSq : 0 < (S q).orderTop := orderTop_substAlgHom_pos hφ hφ₀ hq
  have hm : 1 ≤ φ.order.toNat :=
    Nat.pos_of_ne_zero (PowerSeries.toNat_order_ne_zero hφ hφ₀)
  ext d
  set D : ℤ := max (d + 1) 0
  obtain ⟨B₁, hB₁⟩ := orderTop_sub_prod_range_qPochInf a hq D
  obtain ⟨B₂, hB₂⟩ := orderTop_sub_prod_range_qPochInf (S a) hSq D
  set M : ℕ := max B₁ B₂
  have hpoch : S (TauCeti.qPochhammer a q M) = TauCeti.qPochhammer (S a) (S q) M := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, map_mul, ih, map_sub, map_one,
        map_mul, map_pow]
  have h1 : (D : WithTop ℤ) ≤
      (S (qPochInf a q) - TauCeti.qPochhammer (S a) (S q) M).orderTop := by
    rw [← hpoch, ← map_sub, orderTop_substAlgHom]
    have hb := hB₁ M (le_max_left _ _)
    cases hord : (qPochInf a q - TauCeti.qPochhammer a q M).orderTop with
    | top =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (PowerSeries.toNat_order_ne_zero hφ hφ₀)
      rw [hk, succ_nsmul, WithTop.add_top]; exact le_top
    | coe x =>
      rw [hord, WithTop.coe_le_coe] at hb
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
      have hD0 : 0 ≤ D := le_max_right _ _
      nlinarith
  have h2 : (D : WithTop ℤ) ≤
      (qPochInf (S a) (S q) - TauCeti.qPochhammer (S a) (S q) M).orderTop :=
    hB₂ M (le_max_right _ _)
  have hdD : d < D := lt_of_lt_of_le (lt_add_one d) (le_max_left _ _)
  have hc1 := HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hdD).trans_le h1)
  have hc2 := HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hdD).trans_le h2)
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hc1 hc2
  rw [hc1, ← hc2]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `LaurentSeries.jSeries` for `0 < m` and `0 < q.orderTop`. -/
theorem substAlgHom_jSeries {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    {m : ℕ} (hm : 0 < m) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (jSeries m q) = jSeries m (substAlgHom hφ hφ₀ q) := by
  have hqm : 0 < (q ^ m).orderTop := by
    by_cases hq0 : q = 0
    · simp [hq0, hm.ne']
    · exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑m)).trans_le (orderTop_pow_ge_nat hq0 hq m)
  rw [jSeries_def, jSeries_def, substAlgHom_qPochInf hφ hφ₀ (q ^ m) hqm, map_pow]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `phiSeries` when `0 < q.orderTop`. -/
theorem substAlgHom_phiSeries {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (phiSeries q) = phiSeries (substAlgHom hφ hφ₀ q) := by
  rw [phiSeries_def, phiSeries_def, map_div₀, map_pow, map_mul, map_pow, map_pow,
    substAlgHom_jSeries hφ hφ₀ (by omega) hq, substAlgHom_jSeries hφ hφ₀ one_pos hq,
    substAlgHom_jSeries hφ hφ₀ (by omega) hq]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `psiSeries` when `0 < q.orderTop`. -/
theorem substAlgHom_psiSeries {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (psiSeries q) = psiSeries (substAlgHom hφ hφ₀ q) := by
  rw [psiSeries_def, psiSeries_def, map_div₀, map_pow,
    substAlgHom_jSeries hφ hφ₀ (by omega) hq, substAlgHom_jSeries hφ hφ₀ one_pos hq]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `LaurentSeries.qBracket` when `0 < q.orderTop`. -/
theorem substAlgHom_qBracket {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    (a : K⸨X⸩) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (qBracket a q) =
      qBracket (substAlgHom hφ hφ₀ a) (substAlgHom hφ hφ₀ q) := by
  rw [qBracket_def, qBracket_def, map_mul, substAlgHom_qPochInf hφ hφ₀ a hq,
    substAlgHom_qPochInf hφ hφ₀ (q / a) hq, map_div₀]

/-- Product identity $\varphi(q)\,\psi(q^2) = \psi(q)^2$ for `0 < q.orderTop`. -/
theorem phiSeries_mul_psiSeries_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    phiSeries q * psiSeries (q ^ 2) = psiSeries q ^ 2 := by
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hj4 : jSeries 4 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hj2_1 : jSeries 1 (q ^ 2) = jSeries 2 q := by simp only [jSeries_def, pow_one]
  have hj2_2 : jSeries 2 (q ^ 2) = jSeries 4 q := by
    simp only [jSeries_def, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  rw [phiSeries_def, psiSeries_def, psiSeries_def, hj2_1, hj2_2]
  field_simp [hj1, hj2, hj4]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

private lemma berndt_x_add_neg_x :
    let x : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    (berndtOddLambertFamily x).hsum + (berndtOddLambertFamily (-x)).hsum =
      2 * (berndtOddLambertFamily (x ^ 2)).hsum := by
  intro x
  have hx : 0 < x.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hnx : 0 < (-x).orderTop := by rwa [orderTop_neg]
  have hx2 : 0 < (x ^ 2).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le
      (orderTop_pow_ge_nat (HahnSeries.single_ne_zero one_ne_zero) hx 2)
  ext d
  rw [HahnSeries.coeff_add, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum,
    show (2 : ℚ⸨X⸩) = HahnSeries.C 2 from by simp, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.SummableFamily.coeff_hsum]
  have hf1 := (berndtOddLambertFamily x).finite_co_support d
  have hf2 := (berndtOddLambertFamily (-x)).finite_co_support d
  have hf3 := (berndtOddLambertFamily (x ^ 2)).finite_co_support d
  set M : ℕ := max (hf1.toFinset.sup id + 1)
    (max (hf2.toFinset.sup id + 1) (hf3.toFinset.sup id + 1))
  have hs1 : Function.support (fun n ↦ (berndtOddLambertFamily x n).coeff d) ⊆
      Finset.range (2 * M) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : n ≤ hf1.toFinset.sup id := Finset.le_sup (f := id) (hf1.mem_toFinset.mpr hn)
    have : M ≥ hf1.toFinset.sup id + 1 := le_max_left _ _; omega
  have hs2 : Function.support (fun n ↦ (berndtOddLambertFamily (-x) n).coeff d) ⊆
      Finset.range (2 * M) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : n ≤ hf2.toFinset.sup id := Finset.le_sup (f := id) (hf2.mem_toFinset.mpr hn)
    have : M ≥ hf2.toFinset.sup id + 1 := (le_max_left _ _).trans (le_max_right _ _); omega
  have hs3 : Function.support (fun n ↦ (berndtOddLambertFamily (x ^ 2) n).coeff d) ⊆
      Finset.range M := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : n ≤ hf3.toFinset.sup id := Finset.le_sup (f := id) (hf3.mem_toFinset.mpr hn)
    have : M ≥ hf3.toFinset.sup id + 1 := (le_max_right _ _).trans (le_max_right _ _); omega
  rw [finsum_eq_sum_of_support_subset _ hs1, finsum_eq_sum_of_support_subset _ hs2,
    finsum_eq_sum_of_support_subset _ hs3, ← Finset.sum_add_distrib, sum_range_two_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heven : berndtOddLambertFamily x (2 * k) + berndtOddLambertFamily (-x) (2 * k) = 0 := by
    rw [berndtOddLambertFamily_apply hx, berndtOddLambertFamily_apply hnx]
    have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
      rw [neg_pow, show (-1 : ℚ⸨X⸩) ^ (2 * k + 1) = -1 by
        rw [pow_add, pow_mul]; norm_num, neg_one_mul]
    have hev : (-x) ^ (2 * (2 * k + 1)) = x ^ (2 * (2 * k + 1)) := by
      rw [neg_pow, show (-1 : ℚ⸨X⸩) ^ (2 * (2 * k + 1)) = 1 by
        rw [pow_mul]; norm_num, one_mul]
    rw [hodd, hev]; ring
  have hodd_t : berndtOddLambertFamily x (2 * k + 1) + berndtOddLambertFamily (-x) (2 * k + 1) =
      2 * berndtOddLambertFamily (x ^ 2) k := by
    rw [berndtOddLambertFamily_apply hx, berndtOddLambertFamily_apply hnx,
      berndtOddLambertFamily_apply hx2]
    have h1 : (-x) ^ (2 * k + 1 + 1) = x ^ (2 * k + 1 + 1) := by
      rw [neg_pow, show (-1 : ℚ⸨X⸩) ^ (2 * k + 1 + 1) = 1 by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num, one_mul]
    have h2 : (-x) ^ (2 * (2 * k + 1 + 1)) = x ^ (2 * (2 * k + 1 + 1)) := by
      rw [neg_pow, show (-1 : ℚ⸨X⸩) ^ (2 * (2 * k + 1 + 1)) = 1 by
        rw [pow_mul]; norm_num, one_mul]
    have h3 : (x ^ 2) ^ (k + 1) = x ^ (2 * k + 1 + 1) := by rw [← pow_mul]; ring
    have h4 : (x ^ 2) ^ (2 * (k + 1)) = x ^ (2 * (2 * k + 1 + 1)) := by rw [← pow_mul]; ring
    rw [h1, h2, h3, h4]; ring
  have hcoeff0 : (berndtOddLambertFamily x (2 * k)).coeff d +
      (berndtOddLambertFamily (-x) (2 * k)).coeff d = 0 := by
    rw [← HahnSeries.coeff_add, heven, HahnSeries.coeff_zero]
  have hcoeff1 : (berndtOddLambertFamily x (2 * k + 1)).coeff d +
      (berndtOddLambertFamily (-x) (2 * k + 1)).coeff d =
      2 * (berndtOddLambertFamily (x ^ 2) k).coeff d := by
    rw [← HahnSeries.coeff_add, hodd_t,
      show (2 : ℚ⸨X⸩) = HahnSeries.C 2 from by simp, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul]
  rw [hcoeff0, hcoeff1, zero_add]

private lemma map_ramanujanPhi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.ramanujanPhi R) = PowerSeries.ramanujanPhi S := by
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPhi, PowerSeries.coeff_ramanujanPhi]
  split_ifs
  · exact map_one φ
  · exact map_ofNat φ 2
  · exact map_zero φ

private lemma map_ramanujanPsi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.ramanujanPsi R) = PowerSeries.ramanujanPsi S := by
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPsi, PowerSeries.coeff_ramanujanPsi]
  dsimp only; split_ifs
  · exact map_one φ
  · exact map_zero φ

private lemma subst_X_pow_eq_expand_ps {K : Type*} [Field K] {m : ℕ} (hm : m ≠ 0) (f : K⟦X⟧) :
    PowerSeries.subst ((PowerSeries.X : K⟦X⟧) ^ m) f = PowerSeries.expand m hm f := by
  ext n
  have hsub := TauCeti.LaurentSeries.substAlgHom_coe (K := K)
    (φ := (PowerSeries.X : K⟦X⟧) ^ m) (by simp [hm]) (pow_ne_zero m PowerSeries.X_ne_zero) f
  have hc := congrArg (fun g : K⸨X⸩ ↦ g.coeff (n : ℤ)) hsub
  rw [PowerSeries.coeff_coe, ite_eq_right (not_lt.mpr (Int.natCast_nonneg n)),
    Int.natAbs_natCast] at hc
  rw [← hc]
  by_cases hdvd : m ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hmul := TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_mul hm (f : K⸨X⸩) (k : ℤ)
    rw [show ((m * k : ℕ) : ℤ) = (m : ℤ) * (k : ℤ) by push_cast; ring, hmul,
      PowerSeries.coeff_coe, ite_eq_right (not_lt.mpr (Int.natCast_nonneg k)),
      Int.natAbs_natCast, PowerSeries.coeff_expand_mul]
  · have hndvd : ¬ (m : ℤ) ∣ (n : ℤ) := by exact_mod_cast hdvd
    rw [TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_of_not_dvd hm (f : K⸨X⸩) hndvd]
    exact (PowerSeries.coeff_expand_of_not_dvd m hm f hdvd).symm

private lemma phiSeries_X_pow {K : Type*} [Field K] {m : ℕ} (hm : m ≠ 0) :
    phiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ m) =
      ((PowerSeries.expand m hm (PowerSeries.ramanujanPhi K) : K⟦X⟧) : K⸨X⸩) := by
  have hx : 0 < (HahnSeries.single 1 (1 : K) : K⸨X⸩).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hSx : TauCeti.LaurentSeries.substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ m)
      (by simp [hm]) (pow_ne_zero m PowerSeries.X_ne_zero) (HahnSeries.single 1 (1 : K)) =
      (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ m := by
    rw [TauCeti.LaurentSeries.substAlgHom_single_one, PowerSeries.coe_pow, PowerSeries.coe_X]
  rw [← hSx, ← substAlgHom_phiSeries _ _ hx, phiSeries_X,
    TauCeti.LaurentSeries.substAlgHom_coe, subst_X_pow_eq_expand_ps hm]

private lemma psiSeries_X_pow {K : Type*} [Field K] {m : ℕ} (hm : m ≠ 0) :
    psiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ m) =
      ((PowerSeries.expand m hm (PowerSeries.ramanujanPsi K) : K⟦X⟧) : K⸨X⸩) := by
  have hx : 0 < (HahnSeries.single 1 (1 : K) : K⸨X⸩).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hSx : TauCeti.LaurentSeries.substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ m)
      (by simp [hm]) (pow_ne_zero m PowerSeries.X_ne_zero) (HahnSeries.single 1 (1 : K)) =
      (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ m := by
    rw [TauCeti.LaurentSeries.substAlgHom_single_one, PowerSeries.coe_pow, PowerSeries.coe_X]
  rw [← hSx, ← substAlgHom_psiSeries _ _ hx, psiSeries_X,
    TauCeti.LaurentSeries.substAlgHom_coe, subst_X_pow_eq_expand_ps hm]

private lemma ramanujanPhi_sq_eq_four_dissect_int :
    PowerSeries.ramanujanPhi ℤ ^ 2 =
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 2 +
          4 * PowerSeries.X *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ) ^ 2 ∧
      PowerSeries.ramanujanPhi ℤ ^ 2 =
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 2 +
          4 * PowerSeries.X *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ) ^ 2 +
          4 * PowerSeries.X ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) ^ 2 := by
  let x : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
  have hx0 : x ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hx : 0 < x.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hnx : 0 < (-x).orderTop := by rwa [orderTop_neg]
  have hx20 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hx2 : 0 < (x ^ 2).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hx0 hx 2)
  have hx4 : 0 < (x ^ 4).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 4)).trans_le (orderTop_pow_ge_nat hx0 hx 4)
  have hx8 : 0 < (x ^ 8).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hx0 hx 8)
  have h2q : (2 : ℚ⸨X⸩) ≠ 0 := fun h0 ↦ (by norm_num : (2 : ℚ) ≠ 0) (by
    have hC : (HahnSeries.C (2 : ℚ) : ℚ⸨X⸩) = 0 := by simpa only [map_ofNat] using h0
    have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0) hC
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
    exact hc)
  have h4q : (4 : ℚ⸨X⸩) ≠ 0 := by
    rw [show (4 : ℚ⸨X⸩) = 2 * 2 by ring]; exact mul_ne_zero h2q h2q
  have hberndt_sum := berndt_x_add_neg_x
  change (berndtOddLambertFamily x).hsum + (berndtOddLambertFamily (-x)).hsum =
    2 * (berndtOddLambertFamily (x ^ 2)).hsum at hberndt_sum
  rw [berndtOddLambert_eq_phi_sq_sub_one hx0 hx,
    berndtOddLambert_eq_phi_sq_sub_one hnx0 hnx,
    berndtOddLambert_eq_phi_sq_sub_one hx20 hx2] at hberndt_sum
  have hphi_sum : phiSeries x ^ 2 + phiSeries (-x) ^ 2 = 2 * phiSeries (x ^ 2) ^ 2 := by
    field_simp [h4q] at hberndt_sum
    linear_combination hberndt_sum
  have hx4_dis : phiSeries x = phiSeries (x ^ 4) + 2 * x * psiSeries (x ^ 8) := by
    have h := congrArg (fun p : ℚ⟦X⟧ ↦ (p : ℚ⸨X⸩))
      (PowerSeries.ramanujanPhi_eq_expand_four_add (R := ℚ))
    rw [PowerSeries.coe_add, ← phiSeries_X, ← phiSeries_X_pow (NeZero.ne 4)] at h
    rw [h, nsmul_eq_mul, Nat.cast_ofNat, PowerSeries.coe_mul, PowerSeries.coe_mul,
      PowerSeries.coe_X, ← psiSeries_X_pow (NeZero.ne 8)]
    have h2coe : ((2 : ℚ⟦X⟧) : ℚ⸨X⸩) = (2 : ℚ⸨X⸩) := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coe_C, map_ofNat]
    change phiSeries (x ^ 4) + ((2 : ℚ⟦X⟧) : ℚ⸨X⸩) * (x * psiSeries (x ^ 8)) = _
    rw [h2coe]; ring
  have hnx4_dis : phiSeries (-x) = phiSeries (x ^ 4) - 2 * x * psiSeries (x ^ 8) := by
    let Sneg := TauCeti.LaurentSeries.substAlgHom (K := ℚ) (φ := -PowerSeries.X)
      (by simp) (neg_ne_zero.mpr PowerSeries.X_ne_zero)
    have hSneg_x : Sneg x = -x := by
      dsimp [Sneg, x]; rw [TauCeti.LaurentSeries.substAlgHom_single_one]; simp
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h8 : (-x) ^ 8 = x ^ 8 := by ring
    have hS := congrArg Sneg hx4_dis
    rw [substAlgHom_phiSeries _ _ hx, map_add, substAlgHom_phiSeries _ _ hx4,
      map_mul, map_mul, map_ofNat, substAlgHom_psiSeries _ _ hx8,
      map_pow, map_pow, hSneg_x, h4, h8] at hS
    linear_combination hS
  have hcross : phiSeries (x ^ 4) * psiSeries (x ^ 8) = psiSeries (x ^ 4) ^ 2 := by
    have h := phiSeries_mul_psiSeries_sq hx4
    rwa [show (x ^ 4) ^ 2 = x ^ 8 by ring] at h
  have heq1_q : phiSeries x ^ 2 = phiSeries (x ^ 2) ^ 2 + 4 * x * psiSeries (x ^ 4) ^ 2 := by
    have hdiff : phiSeries x ^ 2 - phiSeries (-x) ^ 2 = 8 * x * psiSeries (x ^ 4) ^ 2 := by
      rw [hx4_dis, hnx4_dis, ← hcross]; ring
    apply mul_left_cancel₀ h2q; linear_combination hphi_sum + hdiff
  have heq2_q : phiSeries x ^ 2 = phiSeries (x ^ 4) ^ 2 +
      4 * x * psiSeries (x ^ 4) ^ 2 + 4 * x ^ 2 * psiSeries (x ^ 8) ^ 2 := by
    have hsum2 : phiSeries x ^ 2 + phiSeries (-x) ^ 2 =
        2 * phiSeries (x ^ 4) ^ 2 + 8 * x ^ 2 * psiSeries (x ^ 8) ^ 2 := by
      rw [hx4_dis, hnx4_dis]; ring
    have hdiff : phiSeries x ^ 2 - phiSeries (-x) ^ 2 = 8 * x * psiSeries (x ^ 4) ^ 2 := by
      rw [hx4_dis, hnx4_dis, ← hcross]; ring
    apply mul_left_cancel₀ h2q; linear_combination hsum2 + hdiff
  rw [phiSeries_X, phiSeries_X_pow (NeZero.ne 2), psiSeries_X_pow (NeZero.ne 4)] at heq1_q
  rw [phiSeries_X, phiSeries_X_pow (NeZero.ne 4), psiSeries_X_pow (NeZero.ne 4),
    psiSeries_X_pow (NeZero.ne 8)] at heq2_q
  dsimp [x] at heq1_q heq2_q
  rw [← PowerSeries.coe_X] at heq1_q heq2_q
  have h4coe : (4 : ℚ⸨X⸩) = ((4 : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [← map_ofNat PowerSeries.C 4, PowerSeries.coe_C, map_ofNat]
  have hp1_q : PowerSeries.ramanujanPhi ℚ ^ 2 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℚ) ^ 2 +
        4 * PowerSeries.X *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℚ) ^ 2 := by
    rw [h4coe] at heq1_q
    rw [← PowerSeries.coe_pow, ← PowerSeries.coe_pow, ← PowerSeries.coe_pow,
      ← PowerSeries.coe_mul, ← PowerSeries.coe_mul, ← PowerSeries.coe_add] at heq1_q
    exact HahnSeries.ofPowerSeries_injective heq1_q
  have hp2_q : PowerSeries.ramanujanPhi ℚ ^ 2 =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℚ) ^ 2 +
        4 * PowerSeries.X *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℚ) ^ 2 +
        4 * PowerSeries.X ^ 2 *
          PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℚ) ^ 2 := by
    rw [h4coe] at heq2_q
    rw [← PowerSeries.coe_pow, ← PowerSeries.coe_pow, ← PowerSeries.coe_pow,
      ← PowerSeries.coe_pow, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul,
      ← PowerSeries.coe_mul, ← PowerSeries.coe_mul, ← PowerSeries.coe_mul,
      ← PowerSeries.coe_add, ← PowerSeries.coe_add] at heq2_q
    exact HahnSeries.ofPowerSeries_injective heq2_q
  have hinj : Function.Injective (PowerSeries.map (Int.castRingHom ℚ)) :=
    fun f g h ↦ by ext n; exact Int.cast_injective (by
      have := congrArg (PowerSeries.coeff n) h
      rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at this)
  have hmap_eq1 : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.ramanujanPhi ℤ ^ 2) =
      PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.ramanujanPhi ℤ) ^ 2 +
          4 * PowerSeries.X *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_ramanujanPhi, map_ramanujanPsi]
    exact hp1_q
  have hmap_eq2 : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.ramanujanPhi ℤ ^ 2) =
      PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPhi ℤ) ^ 2 +
          4 * PowerSeries.X *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.ramanujanPsi ℤ) ^ 2 +
          4 * PowerSeries.X ^ 2 *
            PowerSeries.expand 8 (NeZero.ne 8) (PowerSeries.ramanujanPsi ℤ) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_ramanujanPhi, map_ramanujanPsi]
    exact hp2_q
  exact ⟨hinj hmap_eq1, hinj hmap_eq2⟩

private lemma phiSeries_sq_four_dissect_X (K : Type*) [Field K] :
    phiSeries (HahnSeries.single 1 (1 : K)) ^ 2 =
        phiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 2) ^ 2 +
          4 * HahnSeries.single 1 (1 : K) *
            psiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 4) ^ 2 ∧
      phiSeries (HahnSeries.single 1 (1 : K)) ^ 2 =
        phiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 4) ^ 2 +
          4 * HahnSeries.single 1 (1 : K) *
            psiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 4) ^ 2 +
          4 * (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 2 *
            psiSeries ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 8) ^ 2 := by
  have hint := ramanujanPhi_sq_eq_four_dissect_int
  have hk1 := congrArg (fun p : ℤ⟦X⟧ ↦ ((PowerSeries.map (Int.castRingHom K) p : K⟦X⟧) : K⸨X⸩))
    hint.1
  have hk2 := congrArg (fun p : ℤ⟦X⟧ ↦ ((PowerSeries.map (Int.castRingHom K) p : K⟦X⟧) : K⸨X⸩))
    hint.2
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, map_ramanujanPhi, map_ramanujanPsi, PowerSeries.coe_X] at hk1 hk2
  rw [← phiSeries_X, ← phiSeries_X_pow (NeZero.ne 2),
    ← psiSeries_X_pow (NeZero.ne 4)] at hk1
  rw [← phiSeries_X, ← phiSeries_X_pow (NeZero.ne 4),
    ← psiSeries_X_pow (NeZero.ne 4), ← psiSeries_X_pow (NeZero.ne 8)] at hk2
  exact ⟨hk1, hk2⟩

/-- **4-dissection of $\varphi(q)^2$** (`main.tex` `\eqref{v-16}`, Berndt Entry 25(v)–(vi)):
$\varphi(q)^2 = \varphi(q^2)^2 + 4 q \psi(q^4)^2$ and
$\varphi(q)^2 = \varphi(q^4)^2 + 4 q \psi(q^4)^2 + 4 q^2 \psi(q^8)^2$
for any field `K` and any `q : K⸨X⸩` with `0 < q.orderTop`. -/
theorem phiSeries_sq_eq_four_dissect {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    phiSeries q ^ 2 = phiSeries (q ^ 2) ^ 2 + 4 * q * psiSeries (q ^ 4) ^ 2 ∧
      phiSeries q ^ 2 = phiSeries (q ^ 4) ^ 2 + 4 * q * psiSeries (q ^ 4) ^ 2 +
        4 * q ^ 2 * psiSeries (q ^ 8) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hq_pow : ∀ {m : ℕ}, 0 < m → jSeries m (0 : K⸨X⸩) = 1 := fun {m} hm ↦ by
      rw [jSeries_def, zero_pow hm.ne', qPochInf_zero_left]
    have hphi0 : phiSeries (0 : K⸨X⸩) = 1 := by
      rw [phiSeries_def, hq_pow (by omega), hq_pow one_pos, hq_pow (by omega)]; simp
    have hpsi0 : psiSeries (0 : K⸨X⸩) = 1 := by
      rw [psiSeries_def, hq_pow (by omega), hq_pow one_pos]; simp
    simp [hphi0, hpsi0]
  have hφ : PowerSeries.constantCoeff (toPowerSeries q) = 0 :=
    constantCoeff_toPowerSeries_eq_zero hq
  have hφ₀ : toPowerSeries q ≠ 0 := fun h ↦ hq0 (by
    rw [← toPowerSeries_coe hq.le, h, PowerSeries.coe_zero])
  have hx0 : (HahnSeries.single 1 (1 : K) : K⸨X⸩) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hx : 0 < (HahnSeries.single 1 (1 : K) : K⸨X⸩).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hx2 : 0 < ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 2).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hx0 hx 2)
  have hx4 : 0 < ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 4).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 4)).trans_le (orderTop_pow_ge_nat hx0 hx 4)
  have hx8 : 0 < ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 8).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hx0 hx 8)
  have hSx : TauCeti.LaurentSeries.substAlgHom hφ hφ₀ (HahnSeries.single 1 (1 : K)) = q := by
    rw [TauCeti.LaurentSeries.substAlgHom_single_one, toPowerSeries_coe hq.le]
  have hSx2 : TauCeti.LaurentSeries.substAlgHom hφ hφ₀ ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 2) =
      q ^ 2 := by
    rw [map_pow, hSx]
  have hSx4 : TauCeti.LaurentSeries.substAlgHom hφ hφ₀ ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 4) =
      q ^ 4 := by
    rw [map_pow, hSx]
  have hSx8 : TauCeti.LaurentSeries.substAlgHom hφ hφ₀ ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 8) =
      q ^ 8 := by
    rw [map_pow, hSx]
  have ⟨hk1, hk2⟩ := phiSeries_sq_four_dissect_X K
  have hs1 := congrArg (TauCeti.LaurentSeries.substAlgHom hφ hφ₀) hk1
  have hs2 := congrArg (TauCeti.LaurentSeries.substAlgHom hφ hφ₀) hk2
  simp only [map_add, map_mul, map_pow, map_ofNat] at hs1 hs2
  rw [substAlgHom_phiSeries hφ hφ₀ hx, substAlgHom_phiSeries hφ hφ₀ hx2,
    substAlgHom_psiSeries hφ hφ₀ hx4, hSx, hSx2, hSx4] at hs1
  rw [substAlgHom_phiSeries hφ hφ₀ hx, substAlgHom_phiSeries hφ hφ₀ hx4,
    substAlgHom_psiSeries hφ hφ₀ hx4, substAlgHom_psiSeries hφ hφ₀ hx8,
    hSx, hSx4, hSx8] at hs2
  exact ⟨hs1, hs2⟩

end SubstAndFourDissect

end Papers.arxiv_2307_09853
