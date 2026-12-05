module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs of
   Congruences for POND and PEND Partitions", arXiv:2308.09999,
   https://arxiv.org/abs/2308.09999. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2308_09999.Defs

open scoped PowerSeries.WithPiTopology

/-!
# Bilateral Theta Series, Weierstrass's Three-Term Identity, and $m = 6$ Theta Relations

Formalizes the bilateral Jacobi theta series $\theta(c X^a, X^m)$, its parity-splitting
bilinear product law, Weierstrass's three-term theta identity, and the $m = 6$ specializations
needed for Sellers' $q$-series dissections (`\label{H_22.7.5}` and companion identities).

## Main declarations

* `Papers.arxiv_2308_09999.thetaExp`, `Papers.arxiv_2308_09999.thetaSeries`:
  the bilateral theta series $\theta(c X^a, X^m) = \sum_{n \in \mathbb{Z}} (-1)^n c^n
  X^{m n (n - 1) / 2 + a n}$ in $R\llbracket X \rrbracket$.
* `Papers.arxiv_2308_09999.thetaSeries_mul_thetaSeries`,
  `Papers.arxiv_2308_09999.weierstrass_three_term`:
  the bilinear parity-splitting identity and Weierstrass's three-term theta identity.
* `Papers.arxiv_2308_09999.thetaSeries_eq_jacobi_tprod`:
  Jacobi triple product evaluation of $\theta(c X^a, X^m)$ for $1 \le a < m$.
* `Papers.arxiv_2308_09999.H_22_7_5_mul`, `Papers.arxiv_2308_09999.H_22_7_5`:
  Lemma 13, $\frac{f_3^3}{f_1} - X \frac{f_{12}^3}{f_4} =
  \frac{f_4^3 f_6^2}{f_2^2 f_{12}}$.
* `Papers.arxiv_2308_09999.theta_aux_f4_over_f1_a`,
  `Papers.arxiv_2308_09999.theta_aux_f4_over_f1_b`:
  the two companion $m = 6$ theta identities used in proving Lemma 12 (`f4_over_f1`).

## Source correspondence

Corresponds to Lemma 13 (`\label{H_22.7.5}`, Section 2) and companion theta identities
supporting Lemma 12 in `main.tex` (`arXiv:2308.09999`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09999

open PowerSeries QAnalogue

/-! ### Bilateral Theta Series and Exponent Bounds -/

section ThetaSeriesDefs

/-- Quadratic-linear exponent $\frac{m n (n - 1)}{2} + a n$ for $\theta(c X^a, X^m)$. -/
def thetaExp (m a : ℕ) (n : ℤ) : ℕ :=
  Int.toNat (((m : ℤ) * n * (n - 1)) / 2 + (a : ℤ) * n)

private lemma two_mul_ediv_two_mul_pred (m : ℕ) (n : ℤ) :
    2 * (((m : ℤ) * n * (n - 1)) / 2) = (m : ℤ) * n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (m : ℤ) * (k + k) * (k + k - 1) = 2 * ((m : ℤ) * k * (k + k - 1)) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by decide)]
  · have h : (m : ℤ) * (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((m : ℤ) * (2 * k + 1) * k) := by ring
    rw [h, Int.mul_ediv_cancel_left _ (by decide)]

private lemma thetaExp_int_nonneg {m a : ℕ} (ha : a ≤ m) (n : ℤ) :
    0 ≤ ((m : ℤ) * n * (n - 1)) / 2 + (a : ℤ) * n := by
  have h2 := two_mul_ediv_two_mul_pred m n
  suffices h : 0 ≤ (m : ℤ) * n * (n - 1) + 2 * (a : ℤ) * n by
    have he : 2 * ((a : ℤ) * n) = 2 * (a : ℤ) * n := by ring
    linarith
  rcases le_or_gt 0 n with hn | hn
  · rcases eq_or_lt_of_le hn with rfl | hn_pos
    · simp
    · have h1 : (0 : ℤ) ≤ (m : ℤ) * n * (n - 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hn) (by omega)
      have h2' : (0 : ℤ) ≤ 2 * (a : ℤ) * n :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg a)) hn
      linarith
  · have hn1 : 1 ≤ -n := by omega
    have hrew : (m : ℤ) * n * (n - 1) + 2 * (a : ℤ) * n =
        (-n) * ((m : ℤ) * (-n + 1) - 2 * (a : ℤ)) := by ring
    rw [hrew]
    have hge : 2 * (a : ℤ) ≤ (m : ℤ) * (-n + 1) := by nlinarith
    exact mul_nonneg (by omega) (by linarith)

lemma two_mul_thetaExp {m a : ℕ} (_hm : 1 ≤ m) (ha : a ≤ m) (n : ℤ) :
    2 * (thetaExp m a n : ℤ) = (m : ℤ) * n * (n - 1) + 2 * (a : ℤ) * n := by
  have hnn := thetaExp_int_nonneg ha n
  have h2 := two_mul_ediv_two_mul_pred m n
  dsimp only [thetaExp]
  rw [Int.toNat_of_nonneg hnn, mul_add, h2]
  ring

lemma lt_thetaExp_of_notMem_Icc {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) (d : ℕ) {n : ℤ}
    (hn : n ∉ Finset.Icc (-(d + 1 : ℤ)) (d + 1)) :
    d < thetaExp m a n := by
  have h2 := two_mul_thetaExp hm ha n
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  suffices h : 2 * (d : ℤ) < 2 * (thetaExp m a n : ℤ) by omega
  rw [h2]
  rcases hn with hlt | hgt
  · have hk : (d : ℤ) + 2 ≤ -n := by omega
    have hrew : (m : ℤ) * n * (n - 1) + 2 * (a : ℤ) * n =
        (-n) * ((m : ℤ) * (-n + 1) - 2 * (a : ℤ)) := by ring
    rw [hrew]
    have h1 : (m : ℤ) * (-n - 1) ≤ (m : ℤ) * (-n + 1) - 2 * (a : ℤ) := by nlinarith
    have h2' : (-n) * ((m : ℤ) * (-n - 1)) ≤ (-n) * ((m : ℤ) * (-n + 1) - 2 * (a : ℤ)) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : (-n - 1) ≤ (m : ℤ) * (-n - 1) := by nlinarith
    have h4 : (-n) * (-n - 1) ≤ (-n) * ((m : ℤ) * (-n - 1)) :=
      mul_le_mul_of_nonneg_left h3 (by omega)
    nlinarith
  · have hk : (d : ℤ) + 2 ≤ n := by omega
    have hnn : (0 : ℤ) ≤ n * (n - 1) := mul_nonneg (by omega) (by omega)
    have h1 : n * (n - 1) ≤ (m : ℤ) * n * (n - 1) := by nlinarith
    have h2' : (0 : ℤ) ≤ 2 * (a : ℤ) * n := mul_nonneg (by positivity) (by omega)
    nlinarith

lemma mem_Icc_of_thetaExp_le {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {d : ℕ} {n : ℤ}
    (hle : thetaExp m a n ≤ d) :
    n ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1) := by
  by_contra hn
  exact absurd (lt_thetaExp_of_notMem_Icc hm ha d hn) (by omega)

private lemma lt_thetaExp_neg_succ {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    d < thetaExp m 0 (-(d + 1 : ℤ)) := by
  have e := two_mul_thetaExp hm (Nat.zero_le m) (-(d + 1 : ℤ))
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have h1 : ((d : ℤ) + 1) * ((d : ℤ) + 2) ≤
      (m : ℤ) * (-(d + 1 : ℤ)) * (-(d + 1 : ℤ) - 1) := by
    have hnn : (0 : ℤ) ≤ ((d : ℤ) + 1) * ((d : ℤ) + 2) := by positivity
    calc ((d : ℤ) + 1) * ((d : ℤ) + 2)
        = 1 * (((d : ℤ) + 1) * ((d : ℤ) + 2)) := (one_mul _).symm
      _ ≤ (m : ℤ) * (((d : ℤ) + 1) * ((d : ℤ) + 2)) := mul_le_mul_of_nonneg_right hm1 hnn
      _ = (m : ℤ) * (-(d + 1 : ℤ)) * (-(d + 1 : ℤ) - 1) := by ring
  have h2 : 2 * (d : ℤ) < ((d : ℤ) + 1) * ((d : ℤ) + 2) := by nlinarith
  omega

/-- Bilateral theta series $\theta(c X^a, X^m) = \sum_{n \in \mathbb{Z}} (-1)^n c^n
X^{m n (n - 1) / 2 + a n}$ in `R⟦X⟧`. -/
noncomputable def thetaSeries {R : Type*} [CommRing R] (c : Rˣ) (m a : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ∑ n ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
      if thetaExp m a n = d then n.negOnePow • (c ^ n : Rˣ).val else 0

lemma coeff_thetaSeries {R : Type*} [CommRing R] (c : Rˣ) (m a d : ℕ) :
    coeff d (thetaSeries c m a) =
      ∑ n ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
        if thetaExp m a n = d then n.negOnePow • (c ^ n : Rˣ).val else 0 :=
  coeff_mk d _

lemma coeff_thetaSeries_eq_sum_Icc {R : Type*} [CommRing R] (c : Rˣ) {m a : ℕ}
    (hm : 1 ≤ m) (ha : a ≤ m) (d : ℕ) {B : ℤ} (hB : (d + 1 : ℤ) ≤ B) :
    coeff d (thetaSeries c m a) =
      ∑ n ∈ Finset.Icc (-B) B,
        if thetaExp m a n = d then n.negOnePow • (c ^ n : Rˣ).val else 0 := by
  rw [coeff_thetaSeries]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hB) fun n _ hn ↦ ?_
  have hlt := lt_thetaExp_of_notMem_Icc hm ha d hn
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Bilateral series convergence for `thetaSeries c m a` when `1 ≤ m` and `a ≤ m`. -/
theorem hasSum_thetaSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (c : Rˣ) {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    HasSum (fun n : ℤ ↦ (n.negOnePow • (c ^ n : Rˣ).val) • (X : R⟦X⟧) ^ thetaExp m a n)
      (thetaSeries c m a) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_thetaSeries]
  have hsum : ∑ n ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
      (if thetaExp m a n = d then n.negOnePow • (c ^ n : Rˣ).val else 0) =
      ∑ n ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1),
        coeff d ((n.negOnePow • (c ^ n : Rˣ).val) • (X : R⟦X⟧) ^ thetaExp m a n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, coeff_X_pow]
    by_cases h : thetaExp m a n = d
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) fun n hn ↦ ?_
  rw [map_smul, coeff_X_pow]
  have hlt := lt_thetaExp_of_notMem_Icc hm ha d hn
  have hne : d ≠ thetaExp m a n := by omega
  simp [hne]

/-- Bilateral `tsum` formula for `thetaSeries c m a` under `[T2Space R]`. -/
theorem thetaSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : Rˣ) {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    thetaSeries c m a =
      ∑' n : ℤ, (n.negOnePow • (c ^ n : Rˣ).val) • (X : R⟦X⟧) ^ thetaExp m a n :=
  (hasSum_thetaSeries c hm ha).tsum_eq.symm

lemma thetaSeries_one_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    thetaSeries (1 : Rˣ) m 0 = 0 := by
  ext d
  rw [coeff_thetaSeries, map_zero]
  have h_bot : (-(d + 1 : ℤ)) ∉ Finset.Icc (-d : ℤ) (d + 1) := by
    rw [Finset.mem_Icc]; omega
  have h_union : Finset.Icc (-(d + 1 : ℤ)) (d + 1) =
      insert (-(d + 1 : ℤ)) (Finset.Icc (-d : ℤ) (d + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h_union, Finset.sum_insert h_bot]
  have h_bot_zero : (if thetaExp m 0 (-(d + 1 : ℤ)) = d then
      (-(d + 1 : ℤ)).negOnePow • ((1 : Rˣ) ^ (-(d + 1 : ℤ))).val else (0 : R)) = 0 := by
    have hlt := lt_thetaExp_neg_succ hm d
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [h_bot_zero, zero_add]
  have hdisj : Disjoint (Finset.Icc (-d : ℤ) 0) (Finset.Icc (1 : ℤ) (d + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hsplit : Finset.Icc (-d : ℤ) (d + 1) =
      Finset.Icc (-d : ℤ) 0 ∪ Finset.Icc (1 : ℤ) (d + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpair : ∑ n ∈ Finset.Icc (-d : ℤ) 0,
      (if thetaExp m 0 n = d then n.negOnePow • ((1 : Rˣ) ^ n).val else (0 : R)) =
      -(∑ n ∈ Finset.Icc (1 : ℤ) (d + 1),
        (if thetaExp m 0 n = d then n.negOnePow • ((1 : Rˣ) ^ n).val else (0 : R))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun n _ ↦ 1 - n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨1 - k, ?_, by omega⟩) (fun n _ ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · have hexp : thetaExp m 0 (1 - n) = thetaExp m 0 n := by
        have e1 := two_mul_thetaExp hm (Nat.zero_le m) (1 - n)
        have e2 := two_mul_thetaExp hm (Nat.zero_le m) n
        simp only [Nat.cast_zero] at e1 e2
        have hring : (m : ℤ) * (1 - n) * (1 - n - 1) + 2 * 0 * (1 - n) =
            (m : ℤ) * n * (n - 1) + 2 * 0 * n := by ring
        rw [hring] at e1
        omega
      rw [hexp]
      split_ifs
      · have hpar : (1 - n).negOnePow = -n.negOnePow := by
          rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, neg_one_mul]
        simp only [one_zpow, Units.val_one, Units.smul_def, zsmul_eq_mul, mul_one, hpar,
          Units.val_neg, Int.cast_neg, neg_neg]
      · simp
  rw [hpair, neg_add_cancel]

lemma thetaSeries_shift_top {R : Type*} [CommRing R] (c : Rˣ) {m : ℕ} (hm : 1 ≤ m) :
    thetaSeries c m m = -(c⁻¹).val • thetaSeries c m 0 := by
  ext d
  rw [coeff_thetaSeries, map_smul, coeff_thetaSeries]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hexp : thetaExp m 0 (n + 1) = thetaExp m m n := by
      have e1 := two_mul_thetaExp hm (Nat.zero_le m) (n + 1)
      have e2 := two_mul_thetaExp hm le_rfl n
      simp only [Nat.cast_zero] at e1
      have hring : (m : ℤ) * (n + 1) * (n + 1 - 1) + 2 * 0 * (n + 1) =
          (m : ℤ) * n * (n - 1) + 2 * (m : ℤ) * n := by ring
      rw [hring] at e1
      omega
    have hmem := Finset.mem_Icc.mp (mem_Icc_of_thetaExp_le hm (Nat.zero_le m)
      (by omega : thetaExp m 0 (n + 1) ≤ d))
    exact ⟨hmem, by omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hexp : thetaExp m m (k - 1) = thetaExp m 0 k := by
      have e1 := two_mul_thetaExp hm le_rfl (k - 1)
      have e2 := two_mul_thetaExp hm (Nat.zero_le m) k
      simp only [Nat.cast_zero] at e2
      have hring : (m : ℤ) * (k - 1) * (k - 1 - 1) + 2 * (m : ℤ) * (k - 1) =
          (m : ℤ) * k * (k - 1) + 2 * 0 * k := by ring
      rw [hring] at e1
      omega
    have hmem := Finset.mem_Icc.mp (mem_Icc_of_thetaExp_le hm le_rfl
      (by omega : thetaExp m m (k - 1) ≤ d))
    exact ⟨hmem, by omega⟩
  · intro n _
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]
    have hpar : (n + 1).negOnePow = -n.negOnePow := by
      rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]
    have hpow : (c ^ (n + 1)).val = (c ^ n).val * c.val := by
      rw [zpow_add, zpow_one, Units.val_mul]
    rw [hpar, hpow, Units.val_neg, Int.cast_neg]
    calc (n.negOnePow : R) * (c ^ n).val
        = (n.negOnePow : R) * (c ^ n).val * (c.val * (c⁻¹).val) := by
          rw [Units.mul_inv, mul_one]
      _ = -(c⁻¹).val * (-↑n.negOnePow * ((c ^ n).val * c.val)) := by ring

lemma thetaSeries_one_top {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    thetaSeries (1 : Rˣ) m m = 0 := by
  rw [thetaSeries_shift_top 1 hm, thetaSeries_one_zero hm, smul_zero]

lemma thetaSeries_neg_one_top {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    thetaSeries (-1 : Rˣ) m m = thetaSeries (-1 : Rˣ) m 0 := by
  rw [thetaSeries_shift_top (-1 : Rˣ) hm]
  have hinv : ((-1 : Rˣ)⁻¹).val = (-1 : R) := by
    rw [inv_neg, inv_one, Units.val_neg, Units.val_one]
  rw [hinv, neg_neg, one_smul]

private lemma negOnePow_smul_neg_one_zpow {R : Type*} [CommRing R] (n : ℤ) :
    n.negOnePow • ((-1 : Rˣ) ^ n).val = (1 : R) := by
  rw [Int.negOnePow_def, Units.smul_def, zsmul_eq_mul]
  have hcast : ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : R) = ((-1 : Rˣ) ^ n).val := by
    have hneg : Units.map (Int.castRingHom R).toMonoidHom (-1 : ℤˣ) = (-1 : Rˣ) := by
      ext; simp
    have h : Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ n) = (-1 : Rˣ) ^ n := by
      rw [map_zpow, hneg]
    have hv := congrArg Units.val h
    rw [Units.coe_map] at hv
    exact hv
  rw [hcast, ← Units.val_mul, ← mul_zpow, neg_mul, one_mul, neg_neg, one_zpow, Units.val_one]

private lemma thetaSeries_neg_one_one_zero (R : Type*) [CommRing R] :
    thetaSeries (-1 : Rˣ) 1 0 = 2 * ramanujanPsi R := by
  ext d
  rw [coeff_thetaSeries, show (2 : R⟦X⟧) * ramanujanPsi R = C (2 : R) * ramanujanPsi R by
    rw [map_ofNat], coeff_C_mul, coeff_ramanujanPsi]
  dsimp only
  simp_rw [negOnePow_smul_neg_one_zpow (R := R)]
  have h_bot : (-(d + 1 : ℤ)) ∉ Finset.Icc (-d : ℤ) (d + 1) := by
    rw [Finset.mem_Icc]; omega
  have h_union : Finset.Icc (-(d + 1 : ℤ)) (d + 1) =
      insert (-(d + 1 : ℤ)) (Finset.Icc (-d : ℤ) (d + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h_union, Finset.sum_insert h_bot]
  have h_bot_zero : (if thetaExp 1 0 (-(d + 1 : ℤ)) = d then (1 : R) else 0) = 0 := by
    have hlt := lt_thetaExp_neg_succ le_rfl d
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [h_bot_zero, zero_add]
  have hdisj : Disjoint (Finset.Icc (-d : ℤ) 0) (Finset.Icc (1 : ℤ) (d + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hsplit : Finset.Icc (-d : ℤ) (d + 1) =
      Finset.Icc (-d : ℤ) 0 ∪ Finset.Icc (1 : ℤ) (d + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsym : ∑ n ∈ Finset.Icc (-d : ℤ) 0, (if thetaExp 1 0 n = d then (1 : R) else 0) =
      ∑ n ∈ Finset.Icc (1 : ℤ) (d + 1), (if thetaExp 1 0 n = d then (1 : R) else 0) := by
    refine Finset.sum_bij (fun n _ ↦ 1 - n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨1 - k, ?_, by omega⟩) (fun n _ ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · have hexp : thetaExp 1 0 (1 - n) = thetaExp 1 0 n := by
        have e1 := two_mul_thetaExp le_rfl (Nat.zero_le 1) (1 - n)
        have e2 := two_mul_thetaExp le_rfl (Nat.zero_le 1) n
        simp only [Nat.cast_one, Nat.cast_zero] at e1 e2
        have hring : 1 * (1 - n) * (1 - n - 1) + 2 * 0 * (1 - n) =
            1 * n * (n - 1) + 2 * 0 * n := by ring
        rw [hring] at e1
        omega
      rw [hexp]
  rw [hsym, ← two_mul]
  congr 1
  have htri_eq : ∀ k : ℕ, thetaExp 1 0 ((k + 1 : ℕ) : ℤ) = k * (k + 1) / 2 := fun k ↦ by
    have e1 := two_mul_thetaExp le_rfl (Nat.zero_le 1) ((k + 1 : ℕ) : ℤ)
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h2z : 2 * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast h2
    have hring : ((1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) +
        2 * ((0 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      push_cast; ring
    rw [hring] at e1
    omega
  have hsum_nat : ∑ n ∈ Finset.Icc (1 : ℤ) (d + 1), (if thetaExp 1 0 n = d then (1 : R) else 0) =
      ∑ k ∈ Finset.range (d + 1), (if k * (k + 1) / 2 = d then (1 : R) else 0) := by
    refine Finset.sum_bij (fun n _ ↦ (n - 1).toNat) (fun n hn ↦ ?_)
      (fun n₁ hn₁ n₂ hn₂ h ↦ ?_) (fun k hk ↦ ⟨(k + 1 : ℕ), ?_, by omega⟩) (fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hn
      have hn_eq : n = (((n - 1).toNat + 1 : ℕ) : ℤ) := by omega
      have hite : thetaExp 1 0 n = (n - 1).toNat * ((n - 1).toNat + 1) / 2 := by
        nth_rw 1 [hn_eq]; exact htri_eq _
      rw [hite]
  rw [hsum_nat]
  set k₀ := (Nat.sqrt (8 * d + 1) - 1) / 2
  by_cases hk₀ : k₀ * (k₀ + 1) / 2 = d
  · have hk₀_lt : k₀ < d + 1 := by
      have h2 : 2 * (k₀ * (k₀ + 1) / 2) = k₀ * (k₀ + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k₀))
      nlinarith
    have hk₀_mem : k₀ ∈ Finset.range (d + 1) := Finset.mem_range.mpr hk₀_lt
    rw [← Finset.add_sum_erase _ _ hk₀_mem, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h)]
    have hrest : ∑ k ∈ (Finset.range (d + 1)).erase k₀,
        (if k * (k + 1) / 2 = d then (1 : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      refine ite_eq_right_iff.mpr fun hkd ↦ absurd ?_ hne
      have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have h2 : 2 * (k₀ * (k₀ + 1) / 2) = k₀ * (k₀ + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k₀))
      nlinarith
    rw [hrest, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk₀)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hkd ↦ absurd ?_ hk₀
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h8 : 8 * d + 1 = (2 * k + 1) * (2 * k + 1) := by linarith
    have hk_eq : k₀ = k := by
      dsimp only [k₀]; rw [h8, Nat.sqrt_eq]; omega
    rwa [hk_eq]

private lemma thetaExp_zero_scale {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    thetaExp m 0 n = m * thetaExp 1 0 n := by
  have e1 := two_mul_thetaExp hm (Nat.zero_le m) n
  have e2 := two_mul_thetaExp le_rfl (Nat.zero_le 1) n
  simp only [Nat.cast_one, Nat.cast_zero] at e1 e2
  have h2m : 2 * ((m * thetaExp 1 0 n : ℕ) : ℤ) = (m : ℤ) * (2 * (thetaExp 1 0 n : ℤ)) := by
    push_cast; ring
  rw [e2] at h2m
  have hring : (m : ℤ) * (1 * n * (n - 1) + 2 * 0 * n) = (m : ℤ) * n * (n - 1) + 2 * 0 * n := by
    ring
  rw [hring] at h2m
  omega

lemma thetaSeries_neg_one_zero_eq_two_mul_expand (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    thetaSeries (-1 : Rˣ) m 0 = 2 * expand m (by omega) (ramanujanPsi R) := by
  have hm0 : m ≠ 0 := by omega
  rw [show (2 : R⟦X⟧) * expand m hm0 (ramanujanPsi R) = expand m hm0 (2 * ramanujanPsi R) by
    rw [map_mul, map_ofNat], ← thetaSeries_neg_one_one_zero R]
  ext d
  by_cases hd : m ∣ d
  · obtain ⟨q, rfl⟩ := hd
    rw [coeff_expand_mul m hm0 _ q, coeff_thetaSeries, coeff_thetaSeries]
    simp_rw [negOnePow_smul_neg_one_zpow (R := R)]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ ↦ n) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hexp := thetaExp_zero_scale hm n
      have hq : thetaExp 1 0 n = q :=
        mul_left_cancel₀ hm0 (by rw [← hexp]; exact hn.2)
      have hmem := Finset.mem_Icc.mp (mem_Icc_of_thetaExp_le le_rfl (Nat.zero_le 1) hq.le)
      exact ⟨hmem, hq⟩
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hexp := thetaExp_zero_scale hm n
      have hmq : thetaExp m 0 n = m * q := by rw [hexp, hn.2]
      exact ⟨n, Finset.mem_filter.mpr
        ⟨mem_Icc_of_thetaExp_le hm (Nat.zero_le m) (by omega : thetaExp m 0 n ≤ m * q), hmq⟩, rfl⟩
  · rw [coeff_expand_of_not_dvd m hm0 _ hd, coeff_thetaSeries]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hnd ↦ absurd ?_ hd
    exact ⟨thetaExp 1 0 n, by rw [← thetaExp_zero_scale hm n]; exact hnd.symm⟩

private lemma expand_congr {R : Type*} [CommRing R] {a b : ℕ} (h : a = b) (ha : a ≠ 0)
    (hb : b ≠ 0) (f : R⟦X⟧) : expand a ha f = expand b hb f := by
  subst h; rfl

lemma fSeries_mul_thetaSeries_neg_one_zero (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    fSeries R m (by omega) * thetaSeries (-1 : Rˣ) m 0 =
      2 * fSeries R (2 * m) (by omega) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have h1 := congrArg (expand m hm0) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, ← expand_mul, expand_congr (mul_comm m 2) _ (by omega),
    ← fSeries_def, ← fSeries_def] at h1
  rw [thetaSeries_neg_one_zero_eq_two_mul_expand R hm]
  calc fSeries R m hm0 * (2 * expand m hm0 (ramanujanPsi R))
      = 2 * (fSeries R m hm0 * expand m hm0 (ramanujanPsi R)) := by ring
    _ = 2 * fSeries R (2 * m) (by omega) ^ 2 := by rw [h1]

end ThetaSeriesDefs

/-! ### Bilinear Parity Splitting and Weierstrass's Three-Term Identity -/

section WeierstrassThreeTerm

private lemma coeff_thetaSeries_mul {R : Type*} [CommRing R] (c₁ c₂ : Rˣ) {m₁ a₁ m₂ a₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (ha₁ : a₁ ≤ m₁) (hm₂ : 1 ≤ m₂) (ha₂ : a₂ ≤ m₂) (d : ℕ) :
    coeff d (thetaSeries c₁ m₁ a₁ * thetaSeries c₂ m₂ a₂) =
      ∑ p ∈ (Finset.Icc (-(d + 1 : ℤ)) (d + 1) ×ˢ Finset.Icc (-(d + 1 : ℤ)) (d + 1)).filter
        (fun p ↦ thetaExp m₁ a₁ p.1 + thetaExp m₂ a₂ p.2 = d),
        (p.1 + p.2).negOnePow • ((c₁ ^ p.1 * c₂ ^ p.2 : Rˣ).val) := by
  rw [coeff_mul]
  set I := Finset.Icc (-(d + 1 : ℤ)) (d + 1)
  have h1 : ∀ x ∈ Finset.antidiagonal d,
      coeff x.1 (thetaSeries c₁ m₁ a₁) * coeff x.2 (thetaSeries c₂ m₂ a₂) =
        ∑ p ∈ I ×ˢ I,
          (if thetaExp m₁ a₁ p.1 = x.1 then p.1.negOnePow • (c₁ ^ p.1 : Rˣ).val else 0) *
          (if thetaExp m₂ a₂ p.2 = x.2 then p.2.negOnePow • (c₂ ^ p.2 : Rˣ).val else 0) := by
    intro x hx
    have hx1 : x.1 ≤ d := by have := Finset.mem_antidiagonal.mp hx; omega
    have hx2 : x.2 ≤ d := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [coeff_thetaSeries_eq_sum_Icc c₁ hm₁ ha₁ x.1 (B := (d + 1 : ℤ)) (by omega),
      coeff_thetaSeries_eq_sum_Icc c₂ hm₂ ha₂ x.2 (B := (d + 1 : ℤ)) (by omega),
      Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hterm : ∀ x : ℕ × ℕ,
      (if thetaExp m₁ a₁ p.1 = x.1 then p.1.negOnePow • (c₁ ^ p.1 : Rˣ).val else 0) *
      (if thetaExp m₂ a₂ p.2 = x.2 then p.2.negOnePow • (c₂ ^ p.2 : Rˣ).val else 0) =
      if x = (thetaExp m₁ a₁ p.1, thetaExp m₂ a₂ p.2) then
        (p.1 + p.2).negOnePow • ((c₁ ^ p.1 * c₂ ^ p.2 : Rˣ).val)
      else 0 := by
    intro ⟨u, v⟩
    by_cases hcond : (u, v) = (thetaExp m₁ a₁ p.1, thetaExp m₂ a₂ p.2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
      simp only [↓reduceIte, Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.negOnePow_add,
        Int.cast_mul]
      ring
    · have hor : thetaExp m₁ a₁ p.1 ≠ u ∨ thetaExp m₂ a₂ p.2 ≠ v := by
        by_contra hnot; push Not at hnot; exact hcond (Prod.ext hnot.1.symm hnot.2.symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      rcases hor with hne | hne
      · simp [hne]
      · simp [hne]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  simp only [Finset.sum_ite_eq', Finset.mem_antidiagonal]

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (c : R) (b d : ℕ) (f : R⟦X⟧) :
    coeff d (C c * (X : R⟦X⟧) ^ b * f) = if b ≤ d then c * coeff (d - b) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private lemma units_split_neg_prod {R : Type*} [CommRing R] (c₁ c₂ : Rˣ) (u v : ℤ) :
    ((-c₁ * c₂) ^ u * (-c₁ * c₂⁻¹) ^ v : Rˣ).val =
      ((-1 : Rˣ) ^ (u + v)).val * (c₁ ^ (u + v) * c₂ ^ (u - v)).val := by
  have h1 : (-c₁ * c₂) = (-1 : Rˣ) * (c₁ * c₂) := by rw [neg_mul, neg_mul, one_mul]
  have h2 : (-c₁ * c₂⁻¹) = (-1 : Rˣ) * (c₁ * c₂⁻¹) := by rw [neg_mul, neg_mul, one_mul]
  have hun : (-c₁ * c₂) ^ u * (-c₁ * c₂⁻¹) ^ v =
      (-1 : Rˣ) ^ (u + v) * (c₁ ^ (u + v) * c₂ ^ (u - v)) := by
    rw [h1, h2, mul_zpow, mul_zpow, mul_zpow, mul_zpow, zpow_add, zpow_add, zpow_sub, inv_zpow]
    ac_rfl
  rw [hun, Units.val_mul]

private lemma thetaExp_even_split {m a b : ℕ} (hm : 1 ≤ m) (hba : b ≤ a) (hab : a + b ≤ m)
    (u v : ℤ) :
    thetaExp m a (u + v) + thetaExp m b (u - v) =
      thetaExp (2 * m) (a + b) u + thetaExp (2 * m) (m + a - b) v := by
  have e1 := two_mul_thetaExp hm (by omega : a ≤ m) (u + v)
  have e2 := two_mul_thetaExp hm (by omega : b ≤ m) (u - v)
  have e3 := two_mul_thetaExp (by omega : 1 ≤ 2 * m) (by omega : a + b ≤ 2 * m) u
  have e4 := two_mul_thetaExp (by omega : 1 ≤ 2 * m) (by omega : m + a - b ≤ 2 * m) v
  have hL : 2 * ((thetaExp m a (u + v) : ℤ) + thetaExp m b (u - v)) =
      (m : ℤ) * (u + v) * (u + v - 1) + 2 * (a : ℤ) * (u + v) +
        ((m : ℤ) * (u - v) * (u - v - 1) + 2 * (b : ℤ) * (u - v)) := by
    rw [mul_add, e1, e2]
  have hR : 2 * ((thetaExp (2 * m) (a + b) u : ℤ) + thetaExp (2 * m) (m + a - b) v) =
      2 * (m : ℤ) * u * (u - 1) + 2 * ((a : ℤ) + (b : ℤ)) * u +
        (2 * (m : ℤ) * v * (v - 1) + 2 * ((m : ℤ) + (a : ℤ) - (b : ℤ)) * v) := by
    have hm2c : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; rfl
    have habc : ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by push_cast; rfl
    have hmabc : ((m + a - b : ℕ) : ℤ) = (m : ℤ) + (a : ℤ) - (b : ℤ) := by omega
    rw [mul_add, e3, e4, hm2c, habc, hmabc]
  have hring :
      (m : ℤ) * (u + v) * (u + v - 1) + 2 * (a : ℤ) * (u + v) +
        ((m : ℤ) * (u - v) * (u - v - 1) + 2 * (b : ℤ) * (u - v)) =
      2 * (m : ℤ) * u * (u - 1) + 2 * ((a : ℤ) + (b : ℤ)) * u +
        (2 * (m : ℤ) * v * (v - 1) + 2 * ((m : ℤ) + (a : ℤ) - (b : ℤ)) * v) := by ring
  rw [hring] at hL
  omega

private lemma thetaExp_odd_split {m a b : ℕ} (hm : 1 ≤ m) (hba : b ≤ a) (hab : a + b ≤ m)
    (u v : ℤ) :
    thetaExp m a (u + v) + thetaExp m b (u - v + 1) =
      b + thetaExp (2 * m) (m + a + b) u + thetaExp (2 * m) (a - b) v := by
  have e1 := two_mul_thetaExp hm (by omega : a ≤ m) (u + v)
  have e2 := two_mul_thetaExp hm (by omega : b ≤ m) (u - v + 1)
  have e3 := two_mul_thetaExp (by omega : 1 ≤ 2 * m) (by omega : m + a + b ≤ 2 * m) u
  have e4 := two_mul_thetaExp (by omega : 1 ≤ 2 * m) (by omega : a - b ≤ 2 * m) v
  have hL : 2 * ((thetaExp m a (u + v) : ℤ) + thetaExp m b (u - v + 1)) =
      (m : ℤ) * (u + v) * (u + v - 1) + 2 * (a : ℤ) * (u + v) +
        ((m : ℤ) * (u - v + 1) * (u - v + 1 - 1) + 2 * (b : ℤ) * (u - v + 1)) := by
    rw [mul_add, e1, e2]
  have hR : 2 * ((b : ℤ) + thetaExp (2 * m) (m + a + b) u + thetaExp (2 * m) (a - b) v) =
      2 * (b : ℤ) + (2 * (m : ℤ) * u * (u - 1) + 2 * ((m : ℤ) + (a : ℤ) + (b : ℤ)) * u) +
        (2 * (m : ℤ) * v * (v - 1) + 2 * ((a : ℤ) - (b : ℤ)) * v) := by
    have hm2c : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; rfl
    have hmabpc : ((m + a + b : ℕ) : ℤ) = (m : ℤ) + (a : ℤ) + (b : ℤ) := by push_cast; rfl
    have habmc : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
    rw [mul_add, mul_add, e3, e4, hm2c, hmabpc, habmc]
  have hring :
      (m : ℤ) * (u + v) * (u + v - 1) + 2 * (a : ℤ) * (u + v) +
        ((m : ℤ) * (u - v + 1) * (u - v + 1 - 1) + 2 * (b : ℤ) * (u - v + 1)) =
      2 * (b : ℤ) + (2 * (m : ℤ) * u * (u - 1) + 2 * ((m : ℤ) + (a : ℤ) + (b : ℤ)) * u) +
        (2 * (m : ℤ) * v * (v - 1) + 2 * ((a : ℤ) - (b : ℤ)) * v) := by ring
  rw [hring] at hL
  omega

/-- Bilinear parity-splitting identity for products of bilateral theta series: for $1 \le m$
and $0 \le b \le a$ with $a + b \le m$,
$$\theta(c_1 X^a, X^m) \theta(c_2 X^b, X^m) =
  \theta(-c_1 c_2 X^{a+b}, X^{2m}) \theta(-c_1 c_2^{-1} X^{m+a-b}, X^{2m}) -
  c_2 X^b \theta(-c_1 c_2 X^{m+a+b}, X^{2m}) \theta(-c_1 c_2^{-1} X^{a-b}, X^{2m}).$$ -/
theorem thetaSeries_mul_thetaSeries {R : Type*} [CommRing R] (c₁ c₂ : Rˣ) {m a b : ℕ}
    (hm : 1 ≤ m) (hba : b ≤ a) (hab : a + b ≤ m) :
    thetaSeries c₁ m a * thetaSeries c₂ m b =
      thetaSeries (-c₁ * c₂) (2 * m) (a + b) * thetaSeries (-c₁ * c₂⁻¹) (2 * m) (m + a - b) -
        C c₂.val * (X : R⟦X⟧) ^ b *
          (thetaSeries (-c₁ * c₂) (2 * m) (m + a + b) *
            thetaSeries (-c₁ * c₂⁻¹) (2 * m) (a - b)) := by
  have hm2 : 1 ≤ 2 * m := by omega
  have ham : a ≤ m := by omega
  have hbm : b ≤ m := by omega
  have hab2 : a + b ≤ 2 * m := by omega
  have hmab2 : m + a - b ≤ 2 * m := by omega
  have hmabp2 : m + a + b ≤ 2 * m := by omega
  have habm2 : a - b ≤ 2 * m := by omega
  ext d
  rw [map_sub, sub_eq_add_neg, coeff_thetaSeries_mul c₁ c₂ hm ham hm hbm d,
    coeff_thetaSeries_mul (-c₁ * c₂) (-c₁ * c₂⁻¹) hm2 hab2 hm2 hmab2 d,
    coeff_C_mul_X_pow_mul]
  set I := Finset.Icc (-(d + 1 : ℤ)) (d + 1)
  set L := (I ×ˢ I).filter (fun p ↦ thetaExp m a p.1 + thetaExp m b p.2 = d)
  rw [← Finset.sum_filter_add_sum_filter_not L (fun p ↦ Even (p.1 + p.2))]
  congr 1
  · refine (Finset.sum_bij (fun q _ ↦ (q.1 + q.2, q.1 - q.2)) ?_ ?_ ?_ ?_).symm
    · intro ⟨u, v⟩ hq
      rw [Finset.mem_filter] at hq
      dsimp only at hq
      have hexp := thetaExp_even_split hm hba hab u v
      have h1 := mem_Icc_of_thetaExp_le hm ham (by omega : thetaExp m a (u + v) ≤ d)
      have h2 := mem_Icc_of_thetaExp_le hm hbm (by omega : thetaExp m b (u - v) ≤ d)
      dsimp only [L]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by dsimp only; omega⟩,
          ⟨u, by dsimp only; omega⟩⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) (by omega)
    · intro ⟨n₁, n₂⟩ hn
      dsimp only [L] at hn
      rw [Finset.mem_filter, Finset.mem_filter] at hn
      dsimp only at hn
      obtain ⟨⟨_, hd_eq⟩, ⟨u, hu⟩⟩ := hn
      refine ⟨(u, n₁ - u), ?_, Prod.ext (by omega) (by omega)⟩
      have hn1 : n₁ = u + (n₁ - u) := by omega
      have hn2 : n₂ = u - (n₁ - u) := by omega
      have hexp := thetaExp_even_split hm hba hab u (n₁ - u)
      rw [← hn1, ← hn2] at hexp
      have h1 := mem_Icc_of_thetaExp_le hm2 hab2 (by omega : thetaExp (2 * m) (a + b) u ≤ d)
      have h2 := mem_Icc_of_thetaExp_le hm2 hmab2
        (by omega : thetaExp (2 * m) (m + a - b) (n₁ - u) ≤ d)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by dsimp only; omega⟩
    · intro ⟨u, v⟩ _
      dsimp only
      have hpar : ((u + v) + (u - v)).negOnePow = (1 : ℤˣ) := by
        rw [show (u + v) + (u - v) = 2 * u by ring, Int.negOnePow_two_mul]
      rw [hpar, one_smul, units_split_neg_prod c₁ c₂ u v, Units.smul_def, zsmul_eq_mul,
        ← mul_assoc]
      have hsign : ((u + v).negOnePow : ℤ) • ((-1 : Rˣ) ^ (u + v)).val = (1 : R) :=
        negOnePow_smul_neg_one_zpow (u + v)
      rw [← zsmul_eq_mul, hsign, one_mul]
  · by_cases hbd : b ≤ d
    · simp only [hbd, ↓reduceIte]
      rw [coeff_thetaSeries_mul (-c₁ * c₂) (-c₁ * c₂⁻¹) hm2 hmabp2 hm2 habm2 (d - b),
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun q _ ↦ (q.1 + q.2, q.1 - q.2 + 1)) ?_ ?_ ?_ ?_).symm
      · intro ⟨u, v⟩ hq
        rw [Finset.mem_filter] at hq
        dsimp only at hq
        have hexp := thetaExp_odd_split hm hba hab u v
        have h1 := mem_Icc_of_thetaExp_le hm ham (by omega : thetaExp m a (u + v) ≤ d)
        have h2 := mem_Icc_of_thetaExp_le hm hbm (by omega : thetaExp m b (u - v + 1) ≤ d)
        dsimp only [L]
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by dsimp only; omega⟩, ?_⟩
        rw [Int.not_even_iff_odd]
        exact ⟨u, by dsimp only; omega⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (by omega) (by omega)
      · intro ⟨n₁, n₂⟩ hn
        dsimp only [L] at hn
        rw [Finset.mem_filter, Finset.mem_filter, Int.not_even_iff_odd] at hn
        dsimp only at hn
        obtain ⟨⟨_, hd_eq⟩, ⟨u, hu⟩⟩ := hn
        refine ⟨(u, n₁ - u), ?_, Prod.ext (by omega) (by omega)⟩
        have hn1 : n₁ = u + (n₁ - u) := by omega
        have hn2 : n₂ = u - (n₁ - u) + 1 := by omega
        have hexp := thetaExp_odd_split hm hba hab u (n₁ - u)
        rw [← hn1, ← hn2] at hexp
        have h1 := mem_Icc_of_thetaExp_le hm2 hmabp2
          (by omega : thetaExp (2 * m) (m + a + b) u ≤ d - b)
        have h2 := mem_Icc_of_thetaExp_le hm2 habm2
          (by omega : thetaExp (2 * m) (a - b) (n₁ - u) ≤ d - b)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by dsimp only; omega⟩
      · intro ⟨u, v⟩ _
        dsimp only
        have hpar : ((u + v) + (u - v + 1)).negOnePow = (-1 : ℤˣ) := by
          rw [show (u + v) + (u - v + 1) = 2 * u + 1 by ring, Int.negOnePow_two_mul_add_one]
        have hpow_c2 : c₂ ^ (u - v + 1) = c₂ ^ (u - v) * c₂ := by rw [zpow_add, zpow_one]
        have hsign : ((u + v).negOnePow : ℤ) • ((-1 : Rˣ) ^ (u + v)).val = (1 : R) :=
          negOnePow_smul_neg_one_zpow (u + v)
        rw [hpar, Units.neg_smul, one_smul]
        congr 1
        rw [hpow_c2, ← mul_assoc (c₁ ^ (u + v)), Units.val_mul (c₁ ^ (u + v) * c₂ ^ (u - v)) c₂,
          units_split_neg_prod c₁ c₂ u v, Units.smul_def, ← smul_mul_assoc, hsign, one_mul,
          mul_comm]
    · simp only [hbd, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun ⟨n₁, n₂⟩ hn ↦ ?_
      dsimp only [L] at hn
      rw [Finset.mem_filter, Finset.mem_filter, Int.not_even_iff_odd] at hn
      dsimp only at hn
      obtain ⟨⟨_, hd_eq⟩, ⟨u, hu⟩⟩ := hn
      exfalso
      have hn1 : n₁ = u + (n₁ - u) := by omega
      have hn2 : n₂ = u - (n₁ - u) + 1 := by omega
      have hexp := thetaExp_odd_split hm hba hab u (n₁ - u)
      rw [← hn1, ← hn2] at hexp
      omega

/-- **Weierstrass's three-term theta identity**: for $1 \le m$, units $c_x, c_y, c_z \in R^\times$,
and $a_z \le a_y \le a_x$ with $2 a_x \le m$, setting $x = c_x X^{a_x}$, $y = c_y X^{a_y}$,
$z = c_z X^{a_z}$,
$$y \theta(x y)\theta(x / y)\theta(z)^2 - z \theta(x z)\theta(x / z)\theta(y)^2 +
  z \theta(y z)\theta(y / z)\theta(x)^2 = 0.$$ -/
theorem weierstrass_three_term {R : Type*} [CommRing R] (c_x c_y c_z : Rˣ)
    {m a_x a_y a_z : ℕ} (hm : 1 ≤ m) (hzy : a_z ≤ a_y) (hyx : a_y ≤ a_x) (h2x : 2 * a_x ≤ m) :
    (C c_y.val * (X : R⟦X⟧) ^ a_y) *
        (thetaSeries (c_x * c_y) m (a_x + a_y) * thetaSeries (c_x * c_y⁻¹) m (a_x - a_y)) *
        thetaSeries c_z m a_z ^ 2 -
      (C c_z.val * (X : R⟦X⟧) ^ a_z) *
        (thetaSeries (c_x * c_z) m (a_x + a_z) * thetaSeries (c_x * c_z⁻¹) m (a_x - a_z)) *
        thetaSeries c_y m a_y ^ 2 +
      (C c_z.val * (X : R⟦X⟧) ^ a_z) *
        (thetaSeries (c_y * c_z) m (a_y + a_z) * thetaSeries (c_y * c_z⁻¹) m (a_y - a_z)) *
        thetaSeries c_x m a_x ^ 2 = 0 := by
  have hsq : ∀ (c : Rˣ) (a : ℕ), 2 * a ≤ m →
      thetaSeries c m a ^ 2 =
        thetaSeries (-1 : Rˣ) (2 * m) m * thetaSeries (-c ^ 2) (2 * m) (2 * a) -
          (C c.val * X ^ a) * thetaSeries (-1 : Rˣ) (2 * m) 0 *
            thetaSeries (-c ^ 2) (2 * m) (m + 2 * a) := by
    intro c a ha
    rw [sq, thetaSeries_mul_thetaSeries c c hm le_rfl (by omega)]
    have hc1 : -c * c = -c ^ 2 := by rw [neg_mul, sq]
    have hc2 : -c * c⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel]
    have ha1 : a + a = 2 * a := by omega
    have ha2 : m + a - a = m := by omega
    have ha3 : m + a + a = m + 2 * a := by omega
    have ha4 : a - a = 0 := by omega
    rw [hc1, hc2, ha1, ha2, ha3, ha4]
    ring
  have hpair : ∀ (c₁ c₂ : Rˣ) (a₁ a₂ : ℕ), a₂ ≤ a₁ → 2 * a₁ ≤ m →
      (C c₂.val * (X : R⟦X⟧) ^ a₂) *
          (thetaSeries (c₁ * c₂) m (a₁ + a₂) * thetaSeries (c₁ * c₂⁻¹) m (a₁ - a₂)) =
        (C c₂.val * X ^ a₂) * thetaSeries (-c₁ ^ 2) (2 * m) (2 * a₁) *
            thetaSeries (-c₂ ^ 2) (2 * m) (m + 2 * a₂) -
          (C c₁.val * X ^ a₁) * thetaSeries (-c₁ ^ 2) (2 * m) (m + 2 * a₁) *
            thetaSeries (-c₂ ^ 2) (2 * m) (2 * a₂) := by
    intro c₁ c₂ a₁ a₂ hle ha1
    rw [thetaSeries_mul_thetaSeries (c₁ * c₂) (c₁ * c₂⁻¹) hm (by omega) (by omega)]
    have hc1 : -(c₁ * c₂) * (c₁ * c₂⁻¹) = -c₁ ^ 2 := by
      calc -(c₁ * c₂) * (c₁ * c₂⁻¹) = -((c₁ * c₁) * (c₂ * c₂⁻¹)) := by rw [neg_mul]; congr 1; ac_rfl
        _ = -c₁ ^ 2 := by rw [mul_inv_cancel, mul_one, sq]
    have hc2 : -(c₁ * c₂) * (c₁ * c₂⁻¹)⁻¹ = -c₂ ^ 2 := by
      calc -(c₁ * c₂) * (c₁ * c₂⁻¹)⁻¹
          = -((c₁ * c₁⁻¹) * (c₂ * c₂)) := by rw [mul_inv, inv_inv, neg_mul]; congr 1; ac_rfl
        _ = -c₂ ^ 2 := by rw [mul_inv_cancel, one_mul, sq]
    have ha_sum : (a₁ + a₂) + (a₁ - a₂) = 2 * a₁ := by omega
    have ha_diff1 : m + (a₁ + a₂) - (a₁ - a₂) = m + 2 * a₂ := by omega
    have ha_sum2 : m + (a₁ + a₂) + (a₁ - a₂) = m + 2 * a₁ := by omega
    have ha_diff2 : (a₁ + a₂) - (a₁ - a₂) = 2 * a₂ := by omega
    rw [hc1, hc2, ha_sum, ha_diff1, ha_sum2, ha_diff2, mul_sub]
    congr 1
    · ring
    · have hmon : (C c₂.val * (X : R⟦X⟧) ^ a₂) * (C (c₁ * c₂⁻¹).val * X ^ (a₁ - a₂)) =
          C c₁.val * X ^ a₁ := by
        calc (C c₂.val * (X : R⟦X⟧) ^ a₂) * (C (c₁ * c₂⁻¹).val * X ^ (a₁ - a₂))
            = (C c₂.val * C (c₁ * c₂⁻¹).val) * ((X : R⟦X⟧) ^ a₂ * X ^ (a₁ - a₂)) := by ring
          _ = C (c₂.val * (c₁.val * (c₂⁻¹).val)) * X ^ (a₂ + (a₁ - a₂)) := by
              rw [← map_mul, Units.val_mul, ← pow_add]
          _ = C (c₁.val * (c₂.val * (c₂⁻¹).val)) * X ^ a₁ := by
              rw [Nat.add_sub_of_le hle]; ring_nf
          _ = C c₁.val * X ^ a₁ := by rw [Units.mul_inv, mul_one]
      calc (C c₂.val * (X : R⟦X⟧) ^ a₂) *
            (C (c₁ * c₂⁻¹).val * X ^ (a₁ - a₂) *
              (thetaSeries (-c₁ ^ 2) (2 * m) (m + 2 * a₁) *
                thetaSeries (-c₂ ^ 2) (2 * m) (2 * a₂)))
          = ((C c₂.val * X ^ a₂) * (C (c₁ * c₂⁻¹).val * X ^ (a₁ - a₂))) *
              thetaSeries (-c₁ ^ 2) (2 * m) (m + 2 * a₁) *
              thetaSeries (-c₂ ^ 2) (2 * m) (2 * a₂) := by ring
        _ = (C c₁.val * X ^ a₁) * thetaSeries (-c₁ ^ 2) (2 * m) (m + 2 * a₁) *
              thetaSeries (-c₂ ^ 2) (2 * m) (2 * a₂) := by rw [hmon]
  rw [hpair c_x c_y a_x a_y hyx h2x, hpair c_x c_z a_x a_z (by omega) h2x,
    hpair c_y c_z a_y a_z hzy (by omega), hsq c_x a_x h2x, hsq c_y a_y (by omega),
    hsq c_z a_z (by omega)]
  ring

end WeierstrassThreeTerm

/-! ### Jacobi Triple Product Evaluation and $m = 6$ Theta Identities -/

section ModSixIdentities

private lemma jacobiTerm_theta_eval {R : Type*} [CommRing R] (c : Rˣ) {m a : ℕ}
    (hm : 1 ≤ m) (ha : a ≤ m) (k : ℤ) :
    jacobiTerm (-C c.val * (X : R⟦X⟧) ^ a) (-C (c⁻¹).val * (X : R⟦X⟧) ^ (m - a)) k =
      (k.negOnePow • (c ^ k : Rˣ).val) • (X : R⟦X⟧) ^ thetaExp m a k := by
  rw [jacobiTerm_eq_mul_pow]
  have hab : (-C c.val * (X : R⟦X⟧) ^ a) * (-C (c⁻¹).val * (X : R⟦X⟧) ^ (m - a)) =
      (X : R⟦X⟧) ^ m := by
    calc (-C c.val * (X : R⟦X⟧) ^ a) * (-C (c⁻¹).val * (X : R⟦X⟧) ^ (m - a))
        = (C c.val * C (c⁻¹).val) * ((X : R⟦X⟧) ^ a * X ^ (m - a)) := by ring
      _ = C (c.val * (c⁻¹).val) * X ^ (a + (m - a)) := by rw [← map_mul, ← pow_add]
      _ = (X : R⟦X⟧) ^ m := by rw [Units.mul_inv, map_one, one_mul, Nat.add_sub_of_le ha]
  rw [hab]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    have hexp : a * n + m * (n * (n - 1) / 2) = thetaExp m a (n : ℤ) := by
      have e1 := two_mul_thetaExp hm ha (n : ℤ)
      have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hn : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        cases n <;> simp
      have h2z : 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        rw [← hn]; exact_mod_cast h2
      zify at h2z ⊢
      nlinarith
    have hcoeff : (-C c.val) ^ n = C ((n : ℤ).negOnePow • (c ^ (n : ℤ) : Rˣ).val) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_pow, ← map_one (C : R →+* R⟦X⟧), ← map_neg,
        ← map_pow, ← map_mul]
      simp [Int.negOnePow_def, Units.smul_def]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, hexp, hcoeff, Algebra.smul_def,
      algebraMap_eq]
  | negSucc n =>
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    simp only [hnot, ↓reduceIte, Int.natAbs_negSucc]
    have hexp : (m - a) * (n + 1) + m * ((n + 1) * (n + 1 - 1) / 2) =
        thetaExp m a (Int.negSucc n) := by
      have e1 := two_mul_thetaExp hm ha (Int.negSucc n)
      have h2 : 2 * ((n + 1) * (n + 1 - 1) / 2) = (n + 1) * (n + 1 - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n + 1)))
      have hcast : ((m - a : ℕ) : ℤ) = (m : ℤ) - (a : ℤ) := by omega
      have h2z : 2 * (((n + 1) * (n + 1 - 1) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * (n : ℤ) := by
        have hnat : ((n + 1) * (n + 1 - 1) : ℕ) = (n + 1) * n := by rw [Nat.add_sub_cancel]
        rw [hnat] at h2
        exact_mod_cast h2
      rw [Int.negSucc_eq] at e1 ⊢
      zify at h2z ⊢
      nlinarith
    have hcoeff : (-C (c⁻¹).val) ^ (n + 1) =
        C ((Int.negSucc n).negOnePow • (c ^ (Int.negSucc n) : Rˣ).val) := by
      have h1 : ((Int.negSucc n).negOnePow : ℤ) = ((-1 : ℤ) ^ (n + 1)) := by
        rw [Int.negOnePow_def, zpow_negSucc, ← inv_pow]
        have hinv : (-1 : ℤˣ)⁻¹ = -1 := by decide
        rw [hinv, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      have h2 : (c ^ (Int.negSucc n) : Rˣ).val = ((c⁻¹).val) ^ (n + 1) := by
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      rw [Units.smul_def, zsmul_eq_mul, h1, h2, neg_eq_neg_one_mul, mul_pow, ← map_pow,
        ← map_one (C : R →+* R⟦X⟧), ← map_neg, ← map_pow, ← map_mul]
      simp
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, hexp, hcoeff, Algebra.smul_def,
      algebraMap_eq]

/-- Jacobi triple product representation of $\theta(c X^a, X^m)$ for $1 \le a < m$:
$$\theta(c X^a, X^m) = f_m \cdot \left(\prod_{n=0}^{\infty} (1 - c X^{m n + a})\right) \cdot
  \left(\prod_{n=0}^{\infty} (1 - c^{-1} X^{m n + (m - a)})\right).$$ -/
theorem thetaSeries_eq_jacobi_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : Rˣ) {m a : ℕ} (ha1 : 1 ≤ a) (ham : a < m) :
    thetaSeries c m a =
      fSeries R m (by omega) *
        (∏' n : ℕ, (1 - C c.val * (X : R⟦X⟧) ^ (m * n + a))) *
        (∏' n : ℕ, (1 - C (c⁻¹).val * (X : R⟦X⟧) ^ (m * n + (m - a)))) := by
  have hm : 1 ≤ m := by omega
  have ha_le : a ≤ m := by omega
  set A : R⟦X⟧ := -C c.val * X ^ a
  set B : R⟦X⟧ := -C (c⁻¹).val * X ^ (m - a)
  have hA0 : constantCoeff A = 0 := by
    simp [A, constantCoeff_X, zero_pow (by omega : a ≠ 0)]
  have hB0 : constantCoeff B = 0 := by
    simp [B, constantCoeff_X, zero_pow (by omega : m - a ≠ 0)]
  have hAB : A * B = (X : R⟦X⟧) ^ m := by
    calc (-C c.val * (X : R⟦X⟧) ^ a) * (-C (c⁻¹).val * (X : R⟦X⟧) ^ (m - a))
        = (C c.val * C (c⁻¹).val) * ((X : R⟦X⟧) ^ a * X ^ (m - a)) := by ring
      _ = C (c.val * (c⁻¹).val) * X ^ (a + (m - a)) := by rw [← map_mul, ← pow_add]
      _ = (X : R⟦X⟧) ^ m := by rw [Units.mul_inv, map_one, one_mul, Nat.add_sub_of_le ha_le]
  have hjtp := jacobi_triple_product hA0 hB0
  have hsum_eq : (∑' k : ℤ, jacobiTerm A B k) = thetaSeries c m a := by
    rw [thetaSeries_eq_tsum c hm ha_le]
    congr 1; funext k
    exact jacobiTerm_theta_eval c hm ha_le k
  rw [hsum_eq, hAB] at hjtp
  rw [← hjtp]
  congr 1
  · congr 1
    · rw [fSeries_eq_tprod R m (by omega)]
      congr 1; funext n; rw [← pow_mul]
    · congr 1; funext n
      dsimp only [A]
      rw [← pow_mul, mul_comm m n, pow_add]
      ring
  · congr 1; funext n
    dsimp only [B]
    rw [← pow_mul, mul_comm m n, pow_add]
    ring

private lemma dvd_one_sub_X_pow_lin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (d : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℤ⟦X⟧) ^ (a * i + b)) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))⟩

private lemma dvd_one_add_X_pow_lin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (d : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ (1 + (X : ℤ⟦X⟧) ^ (a * i + b)) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [add_sub_cancel_left]
    exact pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)⟩

private lemma fSeries_int_ne_zero {r : ℕ} (hr : r ≠ 0) : fSeries ℤ r hr ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  simp at hc

private lemma X_int_ne_zero : (X : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have hc := congrArg (coeff 1) h
  simp at hc

private lemma tprod_one_sub_X_pow_eq {f g : ℕ → ℕ} (h : ∀ n, f n = g n) :
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ f n)) = ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ g n) := by
  simp_rw [h]

private lemma tprod_one_add_X_pow_eq {f g : ℕ → ℕ} (h : ∀ n, f n = g n) :
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ f n)) = ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ g n) := by
  simp_rw [h]

private noncomputable def posProd6 (a : ℕ) : ℤ⟦X⟧ :=
  ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + a))

private noncomputable def negProd6 (a : ℕ) : ℤ⟦X⟧ :=
  ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + a))

private noncomputable def evenPoch (k : ℕ) : ℤ⟦X⟧ :=
  ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k * (n + 1)))

private lemma evenPoch_mul_fSeries_int {k : ℕ} (hk : k ≠ 0) :
    evenPoch k * fSeries ℤ k hk = fSeries ℤ (2 * k) (mul_ne_zero (by decide) hk) := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  dsimp only [evenPoch]
  rw [fSeries_eq_tprod ℤ k hk, fSeries_eq_tprod ℤ (2 * k) (mul_ne_zero (by decide) hk),
    tprod_mul_tprod
      (by simpa [mul_add, mul_one] using dvd_one_add_X_pow_lin k k hk1 hk1)
      (by simpa [mul_add, mul_one] using dvd_one_sub_X_pow_lin k k hk1 hk1)]
  congr 1; funext n
  rw [show 2 * k * (n + 1) = k * (n + 1) + k * (n + 1) by ring, pow_add]
  ring

private lemma posProd6_six : posProd6 6 = fSeries ℤ 6 (by decide) := by
  dsimp only [posProd6]
  rw [fSeries_eq_tprod ℤ 6 (by decide)]
  exact tprod_one_sub_X_pow_eq fun n ↦ by ring

private lemma fSeries_one_posProd6 :
    fSeries ℤ 1 = posProd6 1 * posProd6 2 * posProd6 3 * posProd6 4 * posProd6 5 *
      fSeries ℤ 6 (by decide) := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 6)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (1 * i + 1)) (dvd_one_sub_X_pow_lin 1 1 le_rfl le_rfl)
  have hF1_eq : (∏' i : ℕ, (1 - (X : ℤ⟦X⟧) ^ (1 * i + 1))) = fSeries ℤ 1 := by
    rw [fSeries_eq_tprod ℤ 1 one_ne_zero]
    exact tprod_one_sub_X_pow_eq fun n ↦ by ring
  rw [hF1_eq] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 0 + 1))) = posProd6 1 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1 + 1))) = posProd6 2 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 2 + 1))) = posProd6 3 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3 + 1))) = posProd6 4 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 4 + 1))) = posProd6 5 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h5 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5 + 1))) = posProd6 6 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  rw [h, h0, h1, h2, h3, h4, h5, posProd6_six]

private lemma fSeries_two_posProd6 :
    fSeries ℤ 2 (by decide) = posProd6 2 * posProd6 4 * fSeries ℤ 6 (by decide) := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * i + 2))
    (dvd_one_sub_X_pow_lin 2 2 (by decide) (by decide))
  have hF2_eq : (∏' i : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * i + 2))) = fSeries ℤ 2 (by decide) := by
    rw [fSeries_eq_tprod ℤ 2 (by decide)]
    exact tprod_one_sub_X_pow_eq fun n ↦ by ring
  rw [hF2_eq] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (3 * n + 0) + 2))) = posProd6 2 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (3 * n + 1) + 2))) = posProd6 4 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h6 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (3 * n + 2) + 2))) = posProd6 6 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  rw [h, h2, h4, h6, posProd6_six]

private lemma fSeries_three_posProd6 :
    fSeries ℤ 3 (by decide) = posProd6 3 * fSeries ℤ 6 (by decide) := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (3 * i + 3))
    (dvd_one_sub_X_pow_lin 3 3 (by decide) (by decide))
  have hF3_eq : (∏' i : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * i + 3))) = fSeries ℤ 3 (by decide) := by
    rw [fSeries_eq_tprod ℤ 3 (by decide)]
    exact tprod_one_sub_X_pow_eq fun n ↦ by ring
  rw [hF3_eq] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (2 * n + 0) + 3))) = posProd6 3 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  have h6 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (2 * n + 1) + 3))) = posProd6 6 :=
    tprod_one_sub_X_pow_eq fun n ↦ by ring
  rw [h, h3, h6, posProd6_six]

private lemma evenPoch_one_negProd6 :
    evenPoch 1 = negProd6 1 * negProd6 2 * negProd6 3 * negProd6 4 * negProd6 5 * evenPoch 6 := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 6)
    (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (1 * i + 1)) (dvd_one_add_X_pow_lin 1 1 le_rfl le_rfl)
  have hE1_eq : (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (1 * i + 1))) = evenPoch 1 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  rw [hE1_eq] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have h0 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 0 + 1))) = negProd6 1 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1 + 1))) = negProd6 2 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 2 + 1))) = negProd6 3 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h3 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3 + 1))) = negProd6 4 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h4 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 4 + 1))) = negProd6 5 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h5 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5 + 1))) = evenPoch 6 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  rw [h, h0, h1, h2, h3, h4, h5]

private lemma evenPoch_two_negProd6 :
    evenPoch 2 = negProd6 2 * negProd6 4 * evenPoch 6 := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * i + 2))
    (dvd_one_add_X_pow_lin 2 2 (by decide) (by decide))
  have hE2_eq : (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * i + 2))) = evenPoch 2 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  rw [hE2_eq] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have h2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 0) + 2))) = negProd6 2 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h4 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 1) + 2))) = negProd6 4 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h6 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 2) + 2))) = evenPoch 6 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  rw [h, h2, h4, h6]

private lemma evenPoch_three_negProd6 :
    evenPoch 3 = negProd6 3 * evenPoch 6 := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2)
    (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (3 * i + 3))
    (dvd_one_add_X_pow_lin 3 3 (by decide) (by decide))
  have hE3_eq : (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * i + 3))) = evenPoch 3 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  rw [hE3_eq] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have h3 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (2 * n + 0) + 3))) = negProd6 3 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  have h6 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (2 * n + 1) + 3))) = evenPoch 6 :=
    tprod_one_add_X_pow_eq fun n ↦ by ring
  rw [h, h3, h6]

private lemma theta_pos_six_form (a : ℕ) (ha1 : 1 ≤ a) (ha6 : a < 6) :
    thetaSeries (1 : ℤˣ) 6 a = fSeries ℤ 6 (by decide) * posProd6 a * posProd6 (6 - a) := by
  rw [thetaSeries_eq_jacobi_tprod (1 : ℤˣ) ha1 ha6]
  simp [posProd6]

private lemma theta_neg_six_form (a : ℕ) (ha1 : 1 ≤ a) (ha6 : a < 6) :
    thetaSeries (-1 : ℤˣ) 6 a = fSeries ℤ 6 (by decide) * negProd6 a * negProd6 (6 - a) := by
  rw [thetaSeries_eq_jacobi_tprod (-1 : ℤˣ) ha1 ha6]
  have hinv : ((-1 : ℤˣ)⁻¹).val = (-1 : ℤ) := by decide
  simp only [Units.val_neg, Units.val_one, hinv, map_neg, map_one, neg_mul, one_mul,
    sub_neg_eq_add]
  rfl

private lemma theta_six_evals_int :
    (thetaSeries (1 : ℤˣ) 6 1 * (fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide)) =
        fSeries ℤ 1 * fSeries ℤ 6 (by decide) ^ 2) ∧
    (thetaSeries (1 : ℤˣ) 6 5 = thetaSeries (1 : ℤˣ) 6 1) ∧
    (thetaSeries (1 : ℤˣ) 6 2 = fSeries ℤ 2 (by decide)) ∧
    (thetaSeries (1 : ℤˣ) 6 4 = thetaSeries (1 : ℤˣ) 6 2) ∧
    (thetaSeries (1 : ℤˣ) 6 3 * fSeries ℤ 6 (by decide) = fSeries ℤ 3 (by decide) ^ 2) ∧
    (thetaSeries (-1 : ℤˣ) 6 0 * fSeries ℤ 6 (by decide) = 2 * fSeries ℤ 12 (by decide) ^ 2) ∧
    (thetaSeries (-1 : ℤˣ) 6 1 *
        (fSeries ℤ 1 * fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide)) =
        fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) ∧
    (thetaSeries (-1 : ℤˣ) 6 5 = thetaSeries (-1 : ℤˣ) 6 1) ∧
    (thetaSeries (-1 : ℤˣ) 6 2 * (fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide)) =
        fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) ^ 2) ∧
    (thetaSeries (-1 : ℤˣ) 6 4 = thetaSeries (-1 : ℤˣ) 6 2) ∧
    (thetaSeries (-1 : ℤˣ) 6 3 * (fSeries ℤ 3 (by decide) ^ 2 * fSeries ℤ 12 (by decide) ^ 2) =
        fSeries ℤ 6 (by decide) ^ 5) := by
  have hEF1 := evenPoch_mul_fSeries_int one_ne_zero
  have hEF2 := evenPoch_mul_fSeries_int (by decide : 2 ≠ 0)
  have hEF3 := evenPoch_mul_fSeries_int (by decide : 3 ≠ 0)
  have hEF6 := evenPoch_mul_fSeries_int (by decide : 6 ≠ 0)
  have ht1 : thetaSeries (1 : ℤˣ) 6 1 * (fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide)) =
      fSeries ℤ 1 * fSeries ℤ 6 (by decide) ^ 2 := by
    rw [theta_pos_six_form 1 le_rfl (by decide), fSeries_one_posProd6, fSeries_two_posProd6,
      fSeries_three_posProd6]
    ring
  have ht5 : thetaSeries (1 : ℤˣ) 6 5 = thetaSeries (1 : ℤˣ) 6 1 := by
    rw [theta_pos_six_form 5 (by decide) (by decide), theta_pos_six_form 1 le_rfl (by decide)]
    ring
  have ht2 : thetaSeries (1 : ℤˣ) 6 2 = fSeries ℤ 2 (by decide) := by
    rw [theta_pos_six_form 2 (by decide) (by decide), fSeries_two_posProd6]
    ring
  have ht4 : thetaSeries (1 : ℤˣ) 6 4 = thetaSeries (1 : ℤˣ) 6 2 := by
    rw [theta_pos_six_form 4 (by decide) (by decide), theta_pos_six_form 2 (by decide) (by decide)]
    ring
  have ht3 : thetaSeries (1 : ℤˣ) 6 3 * fSeries ℤ 6 (by decide) = fSeries ℤ 3 (by decide) ^ 2 := by
    rw [theta_pos_six_form 3 (by decide) (by decide), fSeries_three_posProd6]
    ring
  have htm0 : thetaSeries (-1 : ℤˣ) 6 0 * fSeries ℤ 6 (by decide) =
      2 * fSeries ℤ 12 (by decide) ^ 2 := by
    rw [mul_comm, fSeries_mul_thetaSeries_neg_one_zero ℤ (by decide)]
  have hPn3_F3_F12 : negProd6 3 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide) =
      fSeries ℤ 6 (by decide) ^ 2 := by
    calc negProd6 3 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)
        = negProd6 3 * fSeries ℤ 3 (by decide) * (evenPoch 6 * fSeries ℤ 6 (by decide)) := by
            rw [hEF6]
      _ = ((negProd6 3 * evenPoch 6) * fSeries ℤ 3 (by decide)) * fSeries ℤ 6 (by decide) := by
            ring
      _ = (evenPoch 3 * fSeries ℤ 3 (by decide)) * fSeries ℤ 6 (by decide) := by
            rw [← evenPoch_three_negProd6]
      _ = fSeries ℤ 6 (by decide) ^ 2 := by rw [hEF3, sq]
  have hPn24_F2_F12 : negProd6 2 * negProd6 4 * fSeries ℤ 2 (by decide) *
      fSeries ℤ 12 (by decide) = fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) := by
    calc negProd6 2 * negProd6 4 * fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide)
        = negProd6 2 * negProd6 4 * fSeries ℤ 2 (by decide) *
            (evenPoch 6 * fSeries ℤ 6 (by decide)) := by rw [hEF6]
      _ = ((negProd6 2 * negProd6 4 * evenPoch 6) * fSeries ℤ 2 (by decide)) *
            fSeries ℤ 6 (by decide) := by ring
      _ = (evenPoch 2 * fSeries ℤ 2 (by decide)) * fSeries ℤ 6 (by decide) := by
            rw [← evenPoch_two_negProd6]
      _ = fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) := by rw [hEF2]
  have htm1 : thetaSeries (-1 : ℤˣ) 6 1 *
      (fSeries ℤ 1 * fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide)) =
      fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide) := by
    rw [theta_neg_six_form 1 le_rfl (by decide)]
    have hmul : (fSeries ℤ 6 (by decide) * negProd6 1 * negProd6 5 *
          (fSeries ℤ 1 * fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide))) *
        (fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide)) =
        (fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) *
        (fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide)) := by
      calc (fSeries ℤ 6 (by decide) * negProd6 1 * negProd6 5 *
              (fSeries ℤ 1 * fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide))) *
            (fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide))
          = (negProd6 1 * negProd6 5) * fSeries ℤ 1 *
              (fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide)) *
              (fSeries ℤ 6 (by decide) ^ 2) * fSeries ℤ 12 (by decide) := by ring
        _ = (negProd6 1 * negProd6 5) * fSeries ℤ 1 *
              (negProd6 2 * negProd6 4 * fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide)) *
              (negProd6 3 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) *
              fSeries ℤ 12 (by decide) := by rw [hPn24_F2_F12, hPn3_F3_F12]
        _ = (negProd6 1 * negProd6 5) * fSeries ℤ 1 *
              (negProd6 2 * negProd6 4 * fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide)) *
              (negProd6 3 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) *
              (evenPoch 6 * fSeries ℤ 6 (by decide)) := by rw [hEF6]
        _ = ((negProd6 1 * negProd6 2 * negProd6 3 * negProd6 4 * negProd6 5 * evenPoch 6) *
              fSeries ℤ 1) * fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide) *
              fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide) ^ 2 := by ring
        _ = (evenPoch 1 * fSeries ℤ 1) * fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide) *
              fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide) ^ 2 := by
            rw [← evenPoch_one_negProd6]
        _ = (fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) *
              (fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide)) := by
            rw [hEF1, show fSeries ℤ (2 * 1) (by decide) = fSeries ℤ 2 (by decide) from rfl]
            ring
    exact mul_right_cancel₀ (mul_ne_zero (fSeries_int_ne_zero (by decide))
      (fSeries_int_ne_zero (by decide))) hmul
  have htm5 : thetaSeries (-1 : ℤˣ) 6 5 = thetaSeries (-1 : ℤˣ) 6 1 := by
    rw [theta_neg_six_form 5 (by decide) (by decide), theta_neg_six_form 1 le_rfl (by decide)]
    ring
  have htm2 : thetaSeries (-1 : ℤˣ) 6 2 * (fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide)) =
      fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) ^ 2 := by
    rw [theta_neg_six_form 2 (by decide) (by decide)]
    calc fSeries ℤ 6 (by decide) * negProd6 2 * negProd6 4 *
          (fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide))
        = (negProd6 2 * negProd6 4 * fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide)) *
            fSeries ℤ 6 (by decide) := by ring
      _ = (fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide)) * fSeries ℤ 6 (by decide) := by
            rw [hPn24_F2_F12]
      _ = fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) ^ 2 := by ring
  have htm4 : thetaSeries (-1 : ℤˣ) 6 4 = thetaSeries (-1 : ℤˣ) 6 2 := by
    rw [theta_neg_six_form 4 (by decide) (by decide), theta_neg_six_form 2 (by decide) (by decide)]
    ring
  have htm3 : thetaSeries (-1 : ℤˣ) 6 3 *
      (fSeries ℤ 3 (by decide) ^ 2 * fSeries ℤ 12 (by decide) ^ 2) =
      fSeries ℤ 6 (by decide) ^ 5 := by
    rw [theta_neg_six_form 3 (by decide) (by decide)]
    calc fSeries ℤ 6 (by decide) * negProd6 3 * negProd6 3 *
          (fSeries ℤ 3 (by decide) ^ 2 * fSeries ℤ 12 (by decide) ^ 2)
        = fSeries ℤ 6 (by decide) *
            (negProd6 3 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) ^ 2 := by ring
      _ = fSeries ℤ 6 (by decide) * (fSeries ℤ 6 (by decide) ^ 2) ^ 2 := by rw [hPn3_F3_F12]
      _ = fSeries ℤ 6 (by decide) ^ 5 := by ring
  exact ⟨ht1, ht5, ht2, ht4, ht3, htm0, htm1, htm5, htm2, htm4, htm3⟩

private lemma poly_H_22_7_5 {A : Type*} [CommRing A]
    (q F1 F2 F3 F4 F6 F12 T1 T2 T3 Tm1 Tm2 Tm3 : A)
    (ht1 : T1 * (F2 * F3) = F1 * F6 ^ 2)
    (ht2 : T2 = F2)
    (ht3 : T3 * F6 = F3 ^ 2)
    (htm1 : Tm1 * (F1 * F4 * F6) = F2 ^ 2 * F3 * F12)
    (htm2 : Tm2 * (F2 * F12) = F4 * F6 ^ 2)
    (htm3 : Tm3 * (F3 ^ 2 * F12 ^ 2) = F6 ^ 5)
    (hw : q ^ 2 * T1 ^ 2 * Tm1 ^ 2 + q * Tm2 ^ 2 * T2 ^ 2 - q * T3 ^ 2 * Tm3 * Tm1 = 0) :
    (q * F1 * F2 ^ 4 * F3 ^ 4 * F6 ^ 6 * F12 ^ 2) *
      (q * F1 * F2 ^ 2 * F12 ^ 4 + F1 * F4 ^ 4 * F6 ^ 2 - F2 ^ 2 * F3 ^ 3 * F4 * F12) = 0 := by
  have hmul := congrArg (· * ((F2 * F3) ^ 2 * (F1 * F4 * F6) ^ 2 *
    (F2 * F12) ^ 2 * F6 ^ 2 * (F3 ^ 2 * F12 ^ 2))) hw
  rw [zero_mul] at hmul
  have hexp :
      (q ^ 2 * T1 ^ 2 * Tm1 ^ 2 + q * Tm2 ^ 2 * T2 ^ 2 - q * T3 ^ 2 * Tm3 * Tm1) *
        ((F2 * F3) ^ 2 * (F1 * F4 * F6) ^ 2 * (F2 * F12) ^ 2 * F6 ^ 2 * (F3 ^ 2 * F12 ^ 2)) =
      q ^ 2 * (T1 * (F2 * F3)) ^ 2 * (Tm1 * (F1 * F4 * F6)) ^ 2 *
          ((F2 * F12) ^ 2 * F6 ^ 2 * (F3 ^ 2 * F12 ^ 2)) +
        q * (Tm2 * (F2 * F12)) ^ 2 * T2 ^ 2 *
          ((F2 * F3) ^ 2 * (F1 * F4 * F6) ^ 2 * F6 ^ 2 * (F3 ^ 2 * F12 ^ 2)) -
        q * (T3 * F6) ^ 2 * (Tm3 * (F3 ^ 2 * F12 ^ 2)) * (Tm1 * (F1 * F4 * F6)) *
          ((F2 * F3) ^ 2 * (F1 * F4 * F6) * (F2 * F12) ^ 2) := by ring
  rw [hexp, ht1, htm1, htm2, ht2, ht3, htm3] at hmul
  calc (q * F1 * F2 ^ 4 * F3 ^ 4 * F6 ^ 6 * F12 ^ 2) *
        (q * F1 * F2 ^ 2 * F12 ^ 4 + F1 * F4 ^ 4 * F6 ^ 2 - F2 ^ 2 * F3 ^ 3 * F4 * F12)
      = q ^ 2 * (F1 * F6 ^ 2) ^ 2 * (F2 ^ 2 * F3 * F12) ^ 2 *
            ((F2 * F12) ^ 2 * F6 ^ 2 * (F3 ^ 2 * F12 ^ 2)) +
          q * (F4 * F6 ^ 2) ^ 2 * F2 ^ 2 *
            ((F2 * F3) ^ 2 * (F1 * F4 * F6) ^ 2 * F6 ^ 2 * (F3 ^ 2 * F12 ^ 2)) -
          q * (F3 ^ 2) ^ 2 * F6 ^ 5 * (F2 ^ 2 * F3 * F12) *
            ((F2 * F3) ^ 2 * (F1 * F4 * F6) * (F2 * F12) ^ 2) := by ring
    _ = 0 := hmul

private lemma poly_aux_a {A : Type*} [CommRing A]
    (q F1 F2 F3 F4 F6 F12 T1 T2 T3 Tm0 Tm1 Tm2 Tm3 : A)
    (ht1 : T1 * (F2 * F3) = F1 * F6 ^ 2)
    (ht2 : T2 = F2)
    (ht3 : T3 * F6 = F3 ^ 2)
    (htm0 : Tm0 * F6 = 2 * F12 ^ 2)
    (htm1 : Tm1 * (F1 * F4 * F6) = F2 ^ 2 * F3 * F12)
    (htm2 : Tm2 * (F2 * F12) = F4 * F6 ^ 2)
    (htm3 : Tm3 * (F3 ^ 2 * F12 ^ 2) = F6 ^ 5)
    (hw : -q ^ 2 * Tm2 * Tm0 * T1 ^ 2 - q * T3 * T1 * Tm2 ^ 2 + q * Tm3 * Tm1 * T2 ^ 2 = 0) :
    (q * F2 * F3 ^ 2 * F6 ^ 6 * F12 ^ 2) *
      (F2 ^ 7 * F3 * F12 -
        (F1 ^ 2 * F3 ^ 3 * F4 ^ 3 * F6 + 2 * q * F1 ^ 3 * F4 ^ 2 * F6 * F12 ^ 3)) = 0 := by
  have hmul := congrArg (· * ((F2 * F12) ^ 2 * F6 * (F2 * F3) ^ 2 *
    (F3 ^ 2 * F12 ^ 2) * (F1 * F4 * F6))) hw
  rw [zero_mul] at hmul
  have hexp :
      (-q ^ 2 * Tm2 * Tm0 * T1 ^ 2 - q * T3 * T1 * Tm2 ^ 2 + q * Tm3 * Tm1 * T2 ^ 2) *
        ((F2 * F12) ^ 2 * F6 * (F2 * F3) ^ 2 * (F3 ^ 2 * F12 ^ 2) * (F1 * F4 * F6)) =
      -q ^ 2 * (Tm2 * (F2 * F12)) * (Tm0 * F6) * (T1 * (F2 * F3)) ^ 2 *
          ((F2 * F12) * (F3 ^ 2 * F12 ^ 2) * (F1 * F4 * F6)) -
        q * (T3 * F6) * (T1 * (F2 * F3)) * (Tm2 * (F2 * F12)) ^ 2 *
          ((F2 * F3) * (F3 ^ 2 * F12 ^ 2) * (F1 * F4 * F6)) +
        q * (Tm3 * (F3 ^ 2 * F12 ^ 2)) * (Tm1 * (F1 * F4 * F6)) * T2 ^ 2 *
          ((F2 * F12) ^ 2 * F6 * (F2 * F3) ^ 2) := by ring
  rw [hexp, htm2, htm0, ht1, ht3, htm3, htm1, ht2] at hmul
  calc (q * F2 * F3 ^ 2 * F6 ^ 6 * F12 ^ 2) *
        (F2 ^ 7 * F3 * F12 -
          (F1 ^ 2 * F3 ^ 3 * F4 ^ 3 * F6 + 2 * q * F1 ^ 3 * F4 ^ 2 * F6 * F12 ^ 3))
      = -q ^ 2 * (F4 * F6 ^ 2) * (2 * F12 ^ 2) * (F1 * F6 ^ 2) ^ 2 *
            ((F2 * F12) * (F3 ^ 2 * F12 ^ 2) * (F1 * F4 * F6)) -
          q * F3 ^ 2 * (F1 * F6 ^ 2) * (F4 * F6 ^ 2) ^ 2 *
            ((F2 * F3) * (F3 ^ 2 * F12 ^ 2) * (F1 * F4 * F6)) +
          q * F6 ^ 5 * (F2 ^ 2 * F3 * F12) * F2 ^ 2 *
            ((F2 * F12) ^ 2 * F6 * (F2 * F3) ^ 2) := by ring
    _ = 0 := hmul

private lemma poly_aux_b {A : Type*} [CommRing A]
    (q F1 F2 F3 F4 F6 F12 T1 T2 T3 Tm0 Tm1 Tm2 : A)
    (ht1 : T1 * (F2 * F3) = F1 * F6 ^ 2)
    (ht2 : T2 = F2)
    (ht3 : T3 * F6 = F3 ^ 2)
    (htm0 : Tm0 * F6 = 2 * F12 ^ 2)
    (htm1 : Tm1 * (F1 * F4 * F6) = F2 ^ 2 * F3 * F12)
    (htm2 : Tm2 * (F2 * F12) = F4 * F6 ^ 2)
    (hw : q * T3 * T1 * Tm0 ^ 2 + Tm2 ^ 2 * T1 ^ 2 - Tm1 ^ 2 * T2 ^ 2 = 0) :
    F6 ^ 3 * (F1 ^ 4 * F4 ^ 4 * F6 ^ 10 +
      4 * q * F1 ^ 3 * F2 ^ 3 * F3 ^ 3 * F4 ^ 2 * F6 * F12 ^ 6 -
      F2 ^ 10 * F3 ^ 4 * F12 ^ 4) = 0 := by
  have hmul := congrArg (· * (F6 ^ 3 * (F2 * F3) ^ 2 * (F2 * F12) ^ 2 * (F1 * F4 * F6) ^ 2)) hw
  rw [zero_mul] at hmul
  have hexp :
      (q * T3 * T1 * Tm0 ^ 2 + Tm2 ^ 2 * T1 ^ 2 - Tm1 ^ 2 * T2 ^ 2) *
        (F6 ^ 3 * (F2 * F3) ^ 2 * (F2 * F12) ^ 2 * (F1 * F4 * F6) ^ 2) =
      q * (T3 * F6) * (T1 * (F2 * F3)) * (Tm0 * F6) ^ 2 *
          ((F2 * F3) * (F2 * F12) ^ 2 * (F1 * F4 * F6) ^ 2) +
        (Tm2 * (F2 * F12)) ^ 2 * (T1 * (F2 * F3)) ^ 2 * (F6 ^ 3 * (F1 * F4 * F6) ^ 2) -
        (Tm1 * (F1 * F4 * F6)) ^ 2 * T2 ^ 2 * (F6 ^ 3 * (F2 * F3) ^ 2 * (F2 * F12) ^ 2) := by
    ring
  rw [hexp, ht3, ht1, htm0, htm2, htm1, ht2] at hmul
  calc F6 ^ 3 * (F1 ^ 4 * F4 ^ 4 * F6 ^ 10 +
        4 * q * F1 ^ 3 * F2 ^ 3 * F3 ^ 3 * F4 ^ 2 * F6 * F12 ^ 6 -
        F2 ^ 10 * F3 ^ 4 * F12 ^ 4)
      = q * F3 ^ 2 * (F1 * F6 ^ 2) * (2 * F12 ^ 2) ^ 2 *
            ((F2 * F3) * (F2 * F12) ^ 2 * (F1 * F4 * F6) ^ 2) +
          (F4 * F6 ^ 2) ^ 2 * (F1 * F6 ^ 2) ^ 2 * (F6 ^ 3 * (F1 * F4 * F6) ^ 2) -
          (F2 ^ 2 * F3 * F12) ^ 2 * F2 ^ 2 * (F6 ^ 3 * (F2 * F3) ^ 2 * (F2 * F12) ^ 2) := by
          ring
    _ = 0 := hmul

/-- Denominator-free form of Lemma 13:
$f_2^2 f_3^3 f_4 f_{12} - X f_1 f_2^2 f_{12}^4 = f_1 f_4^4 f_6^2$. -/
theorem H_22_7_5_mul (R : Type*) [CommRing R] :
    fSeries R 2 (by decide) ^ 2 * fSeries R 3 (by decide) ^ 3 *
        fSeries R 4 (by decide) * fSeries R 12 (by decide) -
      (X : R⟦X⟧) * fSeries R 1 * fSeries R 2 (by decide) ^ 2 * fSeries R 12 (by decide) ^ 4 =
    fSeries R 1 * fSeries R 4 (by decide) ^ 4 * fSeries R 6 (by decide) ^ 2 := by
  suffices hZ :
      fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) ^ 3 *
          fSeries ℤ 4 (by decide) * fSeries ℤ 12 (by decide) -
        (X : ℤ⟦X⟧) * fSeries ℤ 1 * fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 12 (by decide) ^ 4 =
      fSeries ℤ 1 * fSeries ℤ 4 (by decide) ^ 4 * fSeries ℤ 6 (by decide) ^ 2 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simp only [map_sub, map_mul, map_pow, PowerSeries.map_X, map_fSeries] at hmap
    exact hmap
  obtain ⟨ht1, ht5, ht2, _, ht3, _, htm1, _, htm2, htm4, htm3⟩ := theta_six_evals_int
  have hw := weierstrass_three_term (1 : ℤˣ) (1 : ℤˣ) (-1 : ℤˣ)
    (m := 6) (a_x := 3) (a_y := 2) (a_z := 1) (by decide) (by decide) (by decide) (by decide)
  have hc1 : (1 : ℤˣ) * (1 : ℤˣ)⁻¹ = 1 := by decide
  have hc2 : (1 : ℤˣ) * (-1 : ℤˣ) = -1 := by decide
  have hc3 : (1 : ℤˣ) * (-1 : ℤˣ)⁻¹ = -1 := by decide
  simp only [one_mul, hc1, hc2, hc3, Units.val_one, Units.val_neg, map_one, map_neg, pow_one,
    Nat.reduceAdd, Nat.reduceSub, ht5, htm4] at hw
  have hpoly := poly_H_22_7_5 (X : ℤ⟦X⟧) (fSeries ℤ 1) (fSeries ℤ 2 (by decide))
    (fSeries ℤ 3 (by decide)) (fSeries ℤ 4 (by decide)) (fSeries ℤ 6 (by decide))
    (fSeries ℤ 12 (by decide)) (thetaSeries (1 : ℤˣ) 6 1) (thetaSeries (1 : ℤˣ) 6 2)
    (thetaSeries (1 : ℤˣ) 6 3) (thetaSeries (-1 : ℤˣ) 6 1) (thetaSeries (-1 : ℤˣ) 6 2)
    (thetaSeries (-1 : ℤˣ) 6 3) ht1 ht2 ht3 htm1 htm2 htm3 (by linear_combination hw)
  have hG_ne : (X : ℤ⟦X⟧) * fSeries ℤ 1 * fSeries ℤ 2 (by decide) ^ 4 *
      fSeries ℤ 3 (by decide) ^ 4 * fSeries ℤ 6 (by decide) ^ 6 *
      fSeries ℤ 12 (by decide) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      X_int_ne_zero (fSeries_int_ne_zero one_ne_zero))
      (pow_ne_zero 4 (fSeries_int_ne_zero (r := 2) (by decide))))
      (pow_ne_zero 4 (fSeries_int_ne_zero (r := 3) (by decide))))
      (pow_ne_zero 6 (fSeries_int_ne_zero (r := 6) (by decide))))
      (pow_ne_zero 2 (fSeries_int_ne_zero (r := 12) (by decide)))
  have hzero := (mul_eq_zero.mp hpoly).resolve_left hG_ne
  linear_combination -hzero

/-- Lemma 13:
$\frac{f_3^3}{f_1} - X \frac{f_{12}^3}{f_4} = \frac{f_4^3 f_6^2}{f_2^2 f_{12}}$. -/
theorem H_22_7_5 (R : Type*) [CommRing R] :
    fSeries R 3 (by decide) ^ 3 * invFSeries R 1 -
      (X : R⟦X⟧) * fSeries R 12 (by decide) ^ 3 * invFSeries R 4 (by decide) =
    fSeries R 4 (by decide) ^ 3 * fSeries R 6 (by decide) ^ 2 *
      invFSeries R 2 (by decide) ^ 2 * invFSeries R 12 (by decide) := by
  set F1 := fSeries R 1
  set F2 := fSeries R 2 (by decide)
  set F4 := fSeries R 4 (by decide)
  set F6 := fSeries R 6 (by decide)
  set F12 := fSeries R 12 (by decide)
  set I1 := invFSeries R 1
  set I2 := invFSeries R 2 (by decide)
  set I4 := invFSeries R 4 (by decide)
  set I12 := invFSeries R 12 (by decide)
  have hi1 : F1 * I1 = 1 := fSeries_mul_invFSeries R 1 one_ne_zero
  have hi2 : F2 * I2 = 1 := fSeries_mul_invFSeries R 2 (by decide)
  have hi4 : F4 * I4 = 1 := fSeries_mul_invFSeries R 4 (by decide)
  have hi12 : F12 * I12 = 1 := fSeries_mul_invFSeries R 12 (by decide)
  calc fSeries R 3 (by decide) ^ 3 * I1 - (X : R⟦X⟧) * F12 ^ 3 * I4
      = fSeries R 3 (by decide) ^ 3 * I1 * (F2 * I2) ^ 2 * (F4 * I4) * (F12 * I12) -
          (X : R⟦X⟧) * F12 ^ 3 * I4 * (F1 * I1) * (F2 * I2) ^ 2 * (F12 * I12) := by
        rw [hi1, hi2, hi4, hi12]; ring
    _ = (F2 ^ 2 * fSeries R 3 (by decide) ^ 3 * F4 * F12 -
          (X : R⟦X⟧) * F1 * F2 ^ 2 * F12 ^ 4) * (I1 * I2 ^ 2 * I4 * I12) := by ring
    _ = (F1 * F4 ^ 4 * F6 ^ 2) * (I1 * I2 ^ 2 * I4 * I12) := by rw [H_22_7_5_mul R]
    _ = F4 ^ 3 * F6 ^ 2 * I2 ^ 2 * I12 * ((F1 * I1) * (F4 * I4)) := by ring
    _ = F4 ^ 3 * F6 ^ 2 * I2 ^ 2 * I12 := by rw [hi1, hi4, mul_one, mul_one]

/-- First companion $m = 6$ theta identity for Lemma 12 (`f4_over_f1`):
$f_1^2 f_3^3 f_4^3 f_6 + 2 X f_1^3 f_4^2 f_6 f_{12}^3 = f_2^7 f_3 f_{12}$. -/
theorem theta_aux_f4_over_f1_a (R : Type*) [CommRing R] :
    fSeries R 1 ^ 2 * fSeries R 3 (by decide) ^ 3 * fSeries R 4 (by decide) ^ 3 *
        fSeries R 6 (by decide) +
      2 * (X : R⟦X⟧) * fSeries R 1 ^ 3 * fSeries R 4 (by decide) ^ 2 *
        fSeries R 6 (by decide) * fSeries R 12 (by decide) ^ 3 =
    fSeries R 2 (by decide) ^ 7 * fSeries R 3 (by decide) * fSeries R 12 (by decide) := by
  suffices hZ :
      fSeries ℤ 1 ^ 2 * fSeries ℤ 3 (by decide) ^ 3 * fSeries ℤ 4 (by decide) ^ 3 *
          fSeries ℤ 6 (by decide) +
        2 * (X : ℤ⟦X⟧) * fSeries ℤ 1 ^ 3 * fSeries ℤ 4 (by decide) ^ 2 *
          fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide) ^ 3 =
      fSeries ℤ 2 (by decide) ^ 7 * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries] at hmap
    exact hmap
  obtain ⟨ht1, _, ht2, _, ht3, htm0, htm1, _, htm2, htm4, htm3⟩ := theta_six_evals_int
  have hw := weierstrass_three_term (1 : ℤˣ) (-1 : ℤˣ) (1 : ℤˣ)
    (m := 6) (a_x := 2) (a_y := 2) (a_z := 1) (by decide) (by decide) (by decide) (by decide)
  have hc1 : (-1 : ℤˣ)⁻¹ = -1 := by decide
  have hc2 : (1 : ℤˣ) * (-1 : ℤˣ) = -1 := by decide
  have hc3 : (-1 : ℤˣ) * (1 : ℤˣ) = -1 := by decide
  simp only [one_mul, mul_one, inv_one, hc1, hc2, hc3, Units.val_one, Units.val_neg, map_one,
    map_neg, pow_one, Nat.reduceAdd, Nat.reduceSub, htm4] at hw
  have hpoly := poly_aux_a (X : ℤ⟦X⟧) (fSeries ℤ 1) (fSeries ℤ 2 (by decide))
    (fSeries ℤ 3 (by decide)) (fSeries ℤ 4 (by decide)) (fSeries ℤ 6 (by decide))
    (fSeries ℤ 12 (by decide)) (thetaSeries (1 : ℤˣ) 6 1) (thetaSeries (1 : ℤˣ) 6 2)
    (thetaSeries (1 : ℤˣ) 6 3) (thetaSeries (-1 : ℤˣ) 6 0) (thetaSeries (-1 : ℤˣ) 6 1)
    (thetaSeries (-1 : ℤˣ) 6 2) (thetaSeries (-1 : ℤˣ) 6 3)
    ht1 ht2 ht3 htm0 htm1 htm2 htm3 (by linear_combination hw)
  have hG_ne : (X : ℤ⟦X⟧) * fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide) ^ 2 *
      fSeries ℤ 6 (by decide) ^ 6 * fSeries ℤ 12 (by decide) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      X_int_ne_zero (fSeries_int_ne_zero (r := 2) (by decide)))
      (pow_ne_zero 2 (fSeries_int_ne_zero (r := 3) (by decide))))
      (pow_ne_zero 6 (fSeries_int_ne_zero (r := 6) (by decide))))
      (pow_ne_zero 2 (fSeries_int_ne_zero (r := 12) (by decide)))
  have hzero := (mul_eq_zero.mp hpoly).resolve_left hG_ne
  linear_combination -hzero

/-- Second companion $m = 6$ theta identity for Lemma 12 (`f4_over_f1`):
$f_1^4 f_4^4 f_6^{10} + 4 X f_1^3 f_2^3 f_3^3 f_4^2 f_6 f_{12}^6 = f_2^{10} f_3^4 f_{12}^4$. -/
theorem theta_aux_f4_over_f1_b (R : Type*) [CommRing R] :
    fSeries R 1 ^ 4 * fSeries R 4 (by decide) ^ 4 * fSeries R 6 (by decide) ^ 10 +
      4 * (X : R⟦X⟧) * fSeries R 1 ^ 3 * fSeries R 2 (by decide) ^ 3 *
        fSeries R 3 (by decide) ^ 3 * fSeries R 4 (by decide) ^ 2 *
        fSeries R 6 (by decide) * fSeries R 12 (by decide) ^ 6 =
    fSeries R 2 (by decide) ^ 10 * fSeries R 3 (by decide) ^ 4 * fSeries R 12 (by decide) ^ 4 := by
  suffices hZ :
      fSeries ℤ 1 ^ 4 * fSeries ℤ 4 (by decide) ^ 4 * fSeries ℤ 6 (by decide) ^ 10 +
        4 * (X : ℤ⟦X⟧) * fSeries ℤ 1 ^ 3 * fSeries ℤ 2 (by decide) ^ 3 *
          fSeries ℤ 3 (by decide) ^ 3 * fSeries ℤ 4 (by decide) ^ 2 *
          fSeries ℤ 6 (by decide) * fSeries ℤ 12 (by decide) ^ 6 =
      fSeries ℤ 2 (by decide) ^ 10 * fSeries ℤ 3 (by decide) ^ 4 * fSeries ℤ 12 (by decide) ^ 4 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries] at hmap
    exact hmap
  obtain ⟨ht1, _, ht2, _, ht3, htm0, htm1, _, htm2, _, _⟩ := theta_six_evals_int
  have hw := weierstrass_three_term (1 : ℤˣ) (1 : ℤˣ) (-1 : ℤˣ)
    (m := 6) (a_x := 2) (a_y := 1) (a_z := 0) (by decide) (by decide) (by decide) (by decide)
  have hc1 : (1 : ℤˣ) * (1 : ℤˣ)⁻¹ = 1 := by decide
  have hc2 : (1 : ℤˣ) * (-1 : ℤˣ) = -1 := by decide
  have hc3 : (1 : ℤˣ) * (-1 : ℤˣ)⁻¹ = -1 := by decide
  simp only [one_mul, hc1, hc2, hc3, Units.val_one, Units.val_neg, map_one, map_neg, pow_zero,
    pow_one, Nat.reduceAdd, Nat.reduceSub] at hw
  have hpoly := poly_aux_b (X : ℤ⟦X⟧) (fSeries ℤ 1) (fSeries ℤ 2 (by decide))
    (fSeries ℤ 3 (by decide)) (fSeries ℤ 4 (by decide)) (fSeries ℤ 6 (by decide))
    (fSeries ℤ 12 (by decide)) (thetaSeries (1 : ℤˣ) 6 1) (thetaSeries (1 : ℤˣ) 6 2)
    (thetaSeries (1 : ℤˣ) 6 3) (thetaSeries (-1 : ℤˣ) 6 0) (thetaSeries (-1 : ℤˣ) 6 1)
    (thetaSeries (-1 : ℤˣ) 6 2) ht1 ht2 ht3 htm0 htm1 htm2 (by linear_combination hw)
  have hG_ne : fSeries ℤ 6 (by decide) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (fSeries_int_ne_zero (r := 6) (by decide))
  have hzero := (mul_eq_zero.mp hpoly).resolve_left hG_ne
  linear_combination hzero

end ModSixIdentities

end Papers.arxiv_2308_09999
