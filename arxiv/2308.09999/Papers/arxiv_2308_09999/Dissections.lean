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

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2308_09999.Defs

import PaperLib.NumberTheory.QSeries.CongruenceDissection
import Papers.arxiv_2308_09999.CubeRootNorm
import Papers.arxiv_2308_09999.ThetaIdentities

/-!
# Preliminary 3-Dissections and Overpartition / PED Generating-Series Identities

Formalizes the six $3$-dissections of $q$-Pochhammer products and quotients together with their
combinatorial generating-series identifications from Section 2 of Sellers' paper on POND and PEND
partitions, over any commutative ring $R$.

## Main declarations

* `Papers.arxiv_2308_09999.f2squared_over_f1`: $3$-dissection of $f_2^2 / f_1$.
* `Papers.arxiv_2308_09999.f2_over_f1squared`: $3$-dissection of $f_2 / f_1^2$.
* `Papers.arxiv_2308_09999.f2_over_f1squared_eq_overpartitionSeries`:
  $f_2 / f_1^2 = \sum_{n \ge 0} \overline{p}(n) X^n$.
* `Papers.arxiv_2308_09999.f1f2`: $3$-dissection of $f_1 f_2$.
* `Papers.arxiv_2308_09999.one_over_f1f2`: $3$-dissection of $1 / (f_1 f_2)$.
* `Papers.arxiv_2308_09999.f2_over_f1f4`: $3$-dissection of $f_2 / (f_1 f_4)$.
* `Papers.arxiv_2308_09999.f4_over_f1`: $3$-dissection of $f_4 / f_1$.
* `Papers.arxiv_2308_09999.f4_over_f1_eq_pedSeries`:
  $f_4 / f_1 = \sum_{n \ge 0} \mathrm{ped}(n) X^n$.

## Source correspondence

Corresponds to Section 2 (`sec:prelims`) of `main.tex` (`arXiv:2308.09999`):

* `\label{f2_over_f1f4}` (Lemma 7): `Papers.arxiv_2308_09999.f2_over_f1f4`.
* `\label{f1f2}` (Lemma 8): `Papers.arxiv_2308_09999.f1f2`.
* `\label{1_over_f1f2}` (Lemma 9): `Papers.arxiv_2308_09999.one_over_f1f2`.
* `\label{f2squared_over_f1}` (Lemma 10): `Papers.arxiv_2308_09999.f2squared_over_f1`.
* `\label{f2_over_f1squared}` (Lemma 11): `Papers.arxiv_2308_09999.f2_over_f1squared`.
* Remark 1: `Papers.arxiv_2308_09999.f2_over_f1squared_eq_overpartitionSeries`.
* `\label{f4_over_f1}` (Lemma 12): `Papers.arxiv_2308_09999.f4_over_f1`.
* Remark 2: `Papers.arxiv_2308_09999.f4_over_f1_eq_pedSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09999

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Private Helper Lemmas -/

private lemma fSeries_one_eq (R : Type*) [CommRing R] :
    fSeries R 1 = pentagonalSeries R := by
  rw [fSeries_def, expand_one, AlgHom.id_apply]

private lemma fi (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0 := by decide) :
    fSeries R r hr * invFSeries R r hr = 1 :=
  fSeries_mul_invFSeries R r hr

private lemma fSeries_congr (R : Type*) [CommRing R] (a b : ℕ) (h : a = b)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) :
    fSeries R a ha = fSeries R b hb := by subst h; rfl

private lemma invFSeries_congr (R : Type*) [CommRing R] (a b : ℕ) (h : a = b)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) :
    invFSeries R a ha = invFSeries R b hb := by subst h; rfl

private lemma expand3_fSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 3 * a = b := by decide) :
    expand 3 (NeZero.ne 3) (fSeries R a ha) = fSeries R b hb := by
  rw [expand_fSeries R (NeZero.ne 3) ha]
  exact fSeries_congr R (3 * a) b h (mul_ne_zero (NeZero.ne 3) ha) hb

private lemma expand3_invFSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 3 * a = b := by decide) :
    expand 3 (NeZero.ne 3) (invFSeries R a ha) = invFSeries R b hb := by
  rw [expand_invFSeries R (NeZero.ne 3) ha]
  exact invFSeries_congr R (3 * a) b h (mul_ne_zero (NeZero.ne 3) ha) hb

private lemma expand2_fSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 2 * a = b := by decide) :
    expand 2 (NeZero.ne 2) (fSeries R a ha) = fSeries R b hb := by
  rw [expand_fSeries R (NeZero.ne 2) ha]
  exact fSeries_congr R (2 * a) b h (mul_ne_zero (NeZero.ne 2) ha) hb

private lemma expand2_invFSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 2 * a = b := by decide) :
    expand 2 (NeZero.ne 2) (invFSeries R a ha) = invFSeries R b hb := by
  rw [expand_invFSeries R (NeZero.ne 2) ha]
  exact invFSeries_congr R (2 * a) b h (mul_ne_zero (NeZero.ne 2) ha) hb

private lemma gDissectSeries_eq (R : Type*) [CommRing R] :
    gDissectSeries R = fSeries R 1 * fSeries R 6 (by decide) ^ 2 *
      invFSeries R 2 (by decide) * invFSeries R 3 (by decide) := by
  rw [gDissectSeries_def, ← fSeries_def R 6 (by decide), ← fSeries_def R 2 (by decide),
    ← fSeries_def R 3 (by decide), ← fSeries_one_eq R,
    ← invFSeries_eq_ringInverse R 2 (by decide), ← invFSeries_eq_ringInverse R 3 (by decide)]

private lemma cubeRootNorm_fSeries_three (r a3 : ℕ) (hr : r ≠ 0) (hr3 : ¬ 3 ∣ r) (ha3 : a3 ≠ 0)
    (h1 : 3 * r = a3) : cubeRootNorm (fSeries ℤ r hr) = PowerSeries.map cubeRootHom
      (expand 3 (NeZero.ne 3) (fSeries ℤ r hr ^ 4 * invFSeries ℤ a3 ha3)) := by
  rw [cubeRootNorm_fSeries_not_dvd_eq hr hr3]; refine congrArg (PowerSeries.map cubeRootHom) ?_
  rw [map_mul, map_pow, expand_fSeries ℤ (NeZero.ne 3) hr, expand_invFSeries ℤ (NeZero.ne 3) ha3]
  exact congrArg₂ (· * ·) (congrArg (· ^ 4) (fSeries_congr ℤ (3 * r) (3 * r) rfl
    (mul_ne_zero (by decide) hr) (mul_ne_zero (NeZero.ne 3) hr)))
    (invFSeries_congr ℤ (9 * r) (3 * a3) (by omega)
      (mul_ne_zero (by decide) hr) (mul_ne_zero (NeZero.ne 3) ha3))

private lemma cubeRootNorm_invFSeries_three (r a3 : ℕ) (hr : r ≠ 0) (hr3 : ¬ 3 ∣ r) (ha3 : a3 ≠ 0)
    (h1 : 3 * r = a3) : cubeRootNorm (invFSeries ℤ r hr) = PowerSeries.map cubeRootHom
      (expand 3 (NeZero.ne 3) (invFSeries ℤ r hr ^ 4 * fSeries ℤ a3 ha3)) := by
  rw [cubeRootNorm_invFSeries_not_dvd_eq hr hr3]; refine congrArg (PowerSeries.map cubeRootHom) ?_
  rw [map_mul, map_pow, expand_invFSeries ℤ (NeZero.ne 3) hr, expand_fSeries ℤ (NeZero.ne 3) ha3]
  exact congrArg₂ (· * ·) (congrArg (· ^ 4) (invFSeries_congr ℤ (3 * r) (3 * r) rfl
    (mul_ne_zero (by decide) hr) (mul_ne_zero (NeZero.ne 3) hr)))
    (fSeries_congr ℤ (9 * r) (3 * a3) (by omega)
      (mul_ne_zero (by decide) hr) (mul_ne_zero (NeZero.ne 3) ha3))

private lemma dissect3_inv_eq_of_mul_eq_one {F I a₀ a₁ a₂ M c₀ c₁ c₂ : ℤ⟦X⟧} (M_inv : ℤ⟦X⟧)
    (hF : F = expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) a₂) (hFI : I * F = 1)
    (hnorm : cubeRootNorm F = PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) M))
    (hMM : M * M_inv = 1) (hc0 : (a₀ ^ 2 - X * a₁ * a₂) * M_inv = c₀)
    (hc1 : (X * a₂ ^ 2 - a₀ * a₁) * M_inv = c₁) (hc2 : (a₁ ^ 2 - a₀ * a₂) * M_inv = c₂) :
    I = expand 3 (NeZero.ne 3) c₀ + X * expand 3 (NeZero.ne 3) c₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) c₂ := by
  have hinv := dissect3_inv_mul_eq hF hFI hnorm
  calc I = I * expand 3 (NeZero.ne 3) (M * M_inv) := by rw [hMM, map_one, mul_one]
    _ = (I * expand 3 (NeZero.ne 3) M) * expand 3 (NeZero.ne 3) M_inv := by
        rw [map_mul, ← mul_assoc]
    _ = expand 3 (NeZero.ne 3) ((a₀ ^ 2 - X * a₁ * a₂) * M_inv) +
          X * expand 3 (NeZero.ne 3) ((X * a₂ ^ 2 - a₀ * a₁) * M_inv) +
          X ^ 2 * expand 3 (NeZero.ne 3) ((a₁ ^ 2 - a₀ * a₂) * M_inv) := by
        rw [hinv]; simp only [add_mul, mul_assoc, ← map_mul]
    _ = _ := by rw [hc0, hc1, hc2]

private lemma cancel_mul_eq {R : Type*} [CommRing R] {D D_inv x y : R⟦X⟧}
    (hDD : D_inv * D = 1) (hxy : D * x = D * y) : x = y := by
  calc x = (D_inv * D) * x := by rw [hDD, one_mul]
    _ = D_inv * (D * y) := by rw [mul_assoc, hxy]
    _ = y := by rw [← mul_assoc, hDD, one_mul]

private lemma negOnePow_smul_neg_one_zpow_int (n : ℤ) :
    n.negOnePow • ((-1 : ℤˣ) ^ n).val = (1 : ℤ) := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Int.negOnePow_two_mul k, show (-1 : ℤˣ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num]; rfl
  · rw [Int.negOnePow_two_mul_add_one k,
      show (-1 : ℤˣ) ^ (2 * k + 1) = -1 by rw [zpow_add, zpow_mul]; norm_num]; rfl

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma tri_mul_two_mod3 (k : ℕ) :
    (∃ q, k = 3 * q ∧ k * (k + 1) = 3 * (3 * q ^ 2 + q)) ∨
      (∃ q, k = 3 * q + 1 ∧ k * (k + 1) = 9 * (q * (q + 1)) + 2) ∨
      (∃ q, k = 3 * q + 2 ∧ k * (k + 1) = 3 * (3 * q ^ 2 + 5 * q + 2)) := by
  set q := k / 3; have hkq : k = 3 * q + k % 3 := (Nat.div_add_mod k 3).symm
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr
  · exact Or.inl ⟨q, by omega, by rw [hkq, hr]; ring⟩
  · exact Or.inr (Or.inl ⟨q, by omega, by rw [hkq, hr]; ring⟩)
  · exact Or.inr (Or.inr ⟨q, by omega, by rw [hkq, hr]; ring⟩)

private lemma dissect3_two_ramanujanPsi_int :
    dissect 3 2 (ramanujanPsi ℤ) = 0 := by
  ext n; rw [coeff_dissect, map_zero, coeff_ramanujanPsi_eq_zero]
  intro k hk; have h2 := two_mul_tri_nat k
  rcases tri_mul_two_mod3 k with ⟨q, -, hmul⟩ | ⟨q, -, hmul⟩ | ⟨q, -, hmul⟩ <;> omega

private lemma dissect3_one_ramanujanPsi_int :
    dissect 3 1 (ramanujanPsi ℤ) = expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) := by
  ext n; rw [coeff_dissect, coeff_expand]
  have hmod : ∀ k : ℕ, k * (k + 1) / 2 = 3 * n + 1 →
      ∃ m : ℕ, k = 3 * m + 1 ∧ 3 * (m * (m + 1) / 2) = n := by
    intro k hk; have h2 := two_mul_tri_nat k
    rcases tri_mul_two_mod3 k with ⟨q, -, hmul⟩ | ⟨q, hkq, hmul⟩ | ⟨q, -, hmul⟩
    · omega
    · have hm := two_mul_tri_nat q; exact ⟨q, hkq, by omega⟩
    · omega
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left q (by decide)]
    by_cases htri : ∃ m : ℕ, m * (m + 1) / 2 = q
    · obtain ⟨m, hm⟩ := htri
      have hk : (3 * m + 1) * (3 * m + 1 + 1) / 2 = 3 * (3 * q) + 1 := by
        have h2m := two_mul_tri_nat m; have h2k := two_mul_tri_nat (3 * m + 1)
        have hmul : (3 * m + 1) * (3 * m + 1 + 1) = 9 * (m * (m + 1)) + 2 := by ring
        omega
      rw [← hk, coeff_ramanujanPsi_tri ℤ, ← hm, coeff_ramanujanPsi_tri ℤ]
    · rw [coeff_ramanujanPsi_eq_zero ℤ (fun m hm ↦ htri ⟨m, hm⟩),
        coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ ?_]
      obtain ⟨m, _, hm⟩ := hmod k hk; exact htri ⟨m, by omega⟩
  · rw [coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ ?_]
    obtain ⟨m, _, hm⟩ := hmod k hk; exact hdvd ⟨m * (m + 1) / 2, by omega⟩

private lemma thetaExp_three_two_inj : Function.Injective (thetaExp 3 2) := by
  intro n₁ n₂ hn
  have e1 := two_mul_thetaExp (m := 3) (a := 2) (by decide) (by decide) n₁
  have e2 := two_mul_thetaExp (m := 3) (a := 2) (by decide) (by decide) n₂
  simp only [Nat.cast_ofNat] at e1 e2
  have h12 : (thetaExp 3 2 n₁ : ℤ) = thetaExp 3 2 n₂ := congrArg Nat.cast hn
  have hsq : (6 * n₁ + 1) ^ 2 = (6 * n₂ + 1) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega

private lemma exists_thetaExp_three_two_iff (d : ℕ) :
    (∃ n : ℤ, thetaExp 3 2 n = d) ↔ ∃ k : ℕ, k * (k + 1) / 2 = 3 * d := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases le_or_gt 0 n with hn | hn
    · set m := n.toNat; have hm : n = (m : ℤ) := (Int.toNat_of_nonneg hn).symm
      have e := two_mul_thetaExp (m := 3) (a := 2) (by decide) (by decide) (m : ℤ)
      have h2z : (2 * (3 * m * (3 * m + 1) / 2) : ℤ) = (3 * m * (3 * m + 1) : ℤ) := by
        exact_mod_cast two_mul_tri_nat (3 * m)
      simp only [Nat.cast_ofNat] at e; rw [hm]
      exact ⟨3 * m, by exact_mod_cast (by linarith :
        (3 * m * (3 * m + 1) / 2 : ℤ) = 3 * (thetaExp 3 2 (m : ℤ) : ℤ))⟩
    · set m := (-n - 1).toNat; have hm : n = -((m : ℤ) + 1) := by omega
      have e := two_mul_thetaExp (m := 3) (a := 2) (by decide) (by decide) (-((m : ℤ) + 1))
      have h2z : (2 * ((3 * m + 2) * (3 * m + 2 + 1) / 2) : ℤ) =
          ((3 * m + 2) * (3 * m + 2 + 1) : ℤ) := by
        exact_mod_cast two_mul_tri_nat (3 * m + 2)
      simp only [Nat.cast_ofNat] at e; rw [hm]
      exact ⟨3 * m + 2, by exact_mod_cast (by linarith :
        ((3 * m + 2) * (3 * m + 2 + 1) / 2 : ℤ) = 3 * (thetaExp 3 2 (-((m : ℤ) + 1)) : ℤ))⟩
  · rintro ⟨k, hk⟩
    have h2 := two_mul_tri_nat k
    rcases tri_mul_two_mod3 k with ⟨q, -, hmul⟩ | ⟨q, -, hmul⟩ | ⟨q, -, hmul⟩
    · have e := two_mul_thetaExp (m := 3) (a := 2) (by decide) (by decide) (q : ℤ)
      simp only [Nat.cast_ofNat] at e
      have hqz : (3 * (q : ℤ) ^ 2 + (q : ℤ)) = 2 * (d : ℤ) := by
        exact_mod_cast (by omega : 3 * q ^ 2 + q = 2 * d)
      exact ⟨(q : ℤ), by exact_mod_cast (by linarith : (thetaExp 3 2 (q : ℤ) : ℤ) = d)⟩
    · omega
    · have e := two_mul_thetaExp (m := 3) (a := 2) (by decide) (by decide) (-((q : ℤ) + 1))
      simp only [Nat.cast_ofNat] at e
      have hqz : 3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 2 = 2 * (d : ℤ) := by
        exact_mod_cast (by omega : 3 * q ^ 2 + 5 * q + 2 = 2 * d)
      exact ⟨-((q : ℤ) + 1),
        by exact_mod_cast (by linarith : (thetaExp 3 2 (-((q : ℤ) + 1)) : ℤ) = d)⟩

private lemma dissect3_zero_ramanujanPsi_int :
    dissect 3 0 (ramanujanPsi ℤ) = thetaSeries (-1 : ℤˣ) 3 2 := by
  ext d; rw [coeff_dissect, add_zero, coeff_thetaSeries]
  simp_rw [negOnePow_smul_neg_one_zpow_int]
  by_cases hex : ∃ n : ℤ, thetaExp 3 2 n = d
  · obtain ⟨n₀, hn₀⟩ := hex; obtain ⟨k, hk⟩ := (exists_thetaExp_three_two_iff d).mp ⟨n₀, hn₀⟩
    rw [← hk, coeff_ramanujanPsi_tri ℤ]
    have hmem := mem_Icc_of_thetaExp_le (m := 3) (a := 2) (by decide) (by decide) hn₀.le
    symm; rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (thetaExp_three_two_inj (h.trans hn₀.symm)) hne) fun hnot ↦ absurd hmem hnot]
    simp [hn₀]
  · rw [coeff_ramanujanPsi_eq_zero ℤ
      fun k hk ↦ hex ((exists_thetaExp_three_two_iff d).mpr ⟨k, hk⟩)]
    exact (Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨n, h⟩ hex).symm

private lemma thetaSeries_neg_one_three_two_mul_int :
    thetaSeries (-1 : ℤˣ) 3 2 * fSeries ℤ 1 * fSeries ℤ 6 (by decide) =
      fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide) ^ 2 := by
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have htheta := thetaSeries_eq_jacobi_tprod (-1 : ℤˣ) (m := 3) (a := 2) (by decide) (by decide)
  have hinv : ((-1 : ℤˣ)⁻¹).val = (-1 : ℤ) := by decide
  simp only [Units.val_neg, Units.val_one, hinv, map_neg, map_one, neg_mul, one_mul,
    sub_neg_eq_add, show (3 - 2 : ℕ) = 1 from rfl] at htheta
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (i + 1)) fun d ↦
      ⟨d + 1, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)⟩
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at hsplit
  have hp2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * n + 1 + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2)) :=
    tprod_congr fun n ↦ congrArg (fun k ↦ 1 + (X : ℤ⟦X⟧) ^ k) (by omega)
  have hp3 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2 + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1))) :=
    tprod_congr fun n ↦ congrArg (fun k ↦ 1 + (X : ℤ⟦X⟧) ^ k) (by omega)
  rw [hp2, hp3] at hsplit
  have h_even := tprod_one_add_succ_mul_pentagonalSeries (R := ℤ)
  have hm_add : Multipliable fun n : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
      rw [add_sub_cancel_left]
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); exact pow_dvd_pow _ (by omega)
      ).multipliable
  have h_even3 := congrArg (expand 3 (NeZero.ne 3)) h_even
  rw [map_mul, expand_tprod hm_add, ← expand_mul] at h_even3
  have hf6 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1)))) * fSeries ℤ 3 (by decide) =
      fSeries ℤ 6 (by decide) := by
    rw [show (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 + (X : ℤ⟦X⟧) ^ (n + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1))) from
      tprod_congr fun n ↦ by simp [map_add, map_one, map_pow, expand_X, ← pow_mul]] at h_even3
    rwa [← fSeries_def ℤ 3 (by decide), ← fSeries_def ℤ (3 * 2) (by decide),
      fSeries_congr ℤ (3 * 2) 6 (by decide)] at h_even3
  rw [← fSeries_def ℤ 2 (by decide), ← fSeries_one_eq ℤ] at h_even
  calc thetaSeries (-1 : ℤˣ) 3 2 * fSeries ℤ 1 * fSeries ℤ 6 (by decide)
      = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * n + 1))) *
          (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2))) *
          (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1)))) * fSeries ℤ 1) *
          fSeries ℤ 3 (by decide) ^ 2 := by rw [htheta, ← hf6]; ring
    _ = fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide) ^ 2 := by rw [← hsplit, h_even]

/-! ### Preliminary 3-Dissections and Overpartition / PED Identities -/

/-- $3$-dissection of $f_2^2 / f_1$:
$f_2^2 / f_1 = f_6 f_9^2 / (f_3 f_{18}) + X f_{18}^2 / f_9$ over any commutative ring $R$. -/
theorem f2squared_over_f1 (R : Type*) [CommRing R] :
    fSeries R 2 (by decide) ^ 2 * invFSeries R 1 =
      fSeries R 6 (by decide) * fSeries R 9 (by decide) ^ 2 *
          invFSeries R 3 (by decide) * invFSeries R 18 (by decide) +
        (X : R⟦X⟧) * fSeries R 18 (by decide) ^ 2 * invFSeries R 9 (by decide) := by
  suffices hZ :
      fSeries ℤ 2 (by decide) ^ 2 * invFSeries ℤ 1 =
        fSeries ℤ 6 (by decide) * fSeries ℤ 9 (by decide) ^ 2 *
            invFSeries ℤ 3 (by decide) * invFSeries ℤ 18 (by decide) +
          (X : ℤ⟦X⟧) * fSeries ℤ 18 (by decide) ^ 2 * invFSeries ℤ 9 (by decide) by
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_fSeries, map_invFSeries] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hpsi : fSeries ℤ 2 (by decide) ^ 2 * invFSeries ℤ 1 = ramanujanPsi ℤ := by
    have hp := pentagonalSeries_mul_ramanujanPsi (R := ℤ)
    rw [← fSeries_def ℤ 2 (by decide), ← fSeries_one_eq ℤ] at hp
    calc fSeries ℤ 2 (by decide) ^ 2 * invFSeries ℤ 1
        = (invFSeries ℤ 1 * fSeries ℤ 1) * ramanujanPsi ℤ := by rw [← hp]; ring
      _ = ramanujanPsi ℤ := by rw [invFSeries_mul_fSeries, one_mul]
  have hterm0 : expand 3 (NeZero.ne 3) (thetaSeries (-1 : ℤˣ) 3 2) =
      fSeries ℤ 6 (by decide) * fSeries ℤ 9 (by decide) ^ 2 *
        invFSeries ℤ 3 (by decide) * invFSeries ℤ 18 (by decide) := by
    have h3 := congrArg (expand 3 (NeZero.ne 3)) thetaSeries_neg_one_three_two_mul_int
    rw [map_mul, map_mul, map_mul, map_pow, expand3_fSeries ℤ 1 3, expand3_fSeries ℤ 6 18,
      expand3_fSeries ℤ 2 6, expand3_fSeries ℤ 3 9] at h3
    refine cancel_mul_eq (D := fSeries ℤ 3 (by decide) * fSeries ℤ 18 (by decide))
      (D_inv := invFSeries ℤ 3 (by decide) * invFSeries ℤ 18 (by decide)) ?_ ?_
    · rw [show (invFSeries ℤ 3 (by decide) * invFSeries ℤ 18 (by decide)) *
          (fSeries ℤ 3 (by decide) * fSeries ℤ 18 (by decide)) =
          (fSeries ℤ 3 (by decide) * invFSeries ℤ 3 (by decide)) *
          (fSeries ℤ 18 (by decide) * invFSeries ℤ 18 (by decide)) by ring,
        fi ℤ 3, fi ℤ 18, mul_one]
    · calc (fSeries ℤ 3 (by decide) * fSeries ℤ 18 (by decide)) *
            expand 3 (NeZero.ne 3) (thetaSeries (-1 : ℤˣ) 3 2)
          = (fSeries ℤ 3 (by decide) * invFSeries ℤ 3 (by decide)) *
              (fSeries ℤ 18 (by decide) * invFSeries ℤ 18 (by decide)) *
              (fSeries ℤ 6 (by decide) * fSeries ℤ 9 (by decide) ^ 2) := by
            rw [fi ℤ 3, fi ℤ 18, ← h3]; ring
        _ = _ := by ring
  have hterm1 : expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
      fSeries ℤ 18 (by decide) ^ 2 * invFSeries ℤ 9 (by decide) := by
    rw [← expand_mul, ← hpsi, map_mul, map_pow, expand_fSeries, expand_invFSeries,
      fSeries_congr ℤ (3 * 3 * 2) 18 (by decide), invFSeries_congr ℤ (3 * 3 * 1) 9 (by decide)]
  have hsplit := eq_sum_expand_dissect (NeZero.ne 3) (ramanujanPsi ℤ)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
    pow_one, dissect3_zero_ramanujanPsi_int, dissect3_one_ramanujanPsi_int,
    dissect3_two_ramanujanPsi_int, map_zero, mul_zero, add_zero, hterm0, hterm1] at hsplit
  rw [hpsi, hsplit]; ring

/-- $3$-dissection of $f_2 / f_1^2$:
$f_2 / f_1^2 = f_6^4 f_9^6 / (f_3^8 f_{18}^3) + 2 X f_6^3 f_9^3 / f_3^7 +
4 X^2 f_6^2 f_{18}^3 / f_3^6$ over any commutative ring $R$. -/
theorem f2_over_f1squared (R : Type*) [CommRing R] :
    fSeries R 2 (by decide) * invFSeries R 1 ^ 2 =
      fSeries R 6 (by decide) ^ 4 * fSeries R 9 (by decide) ^ 6 *
          invFSeries R 3 (by decide) ^ 8 * invFSeries R 18 (by decide) ^ 3 +
        2 * (X : R⟦X⟧) * fSeries R 6 (by decide) ^ 3 * fSeries R 9 (by decide) ^ 3 *
          invFSeries R 3 (by decide) ^ 7 +
        4 * (X : R⟦X⟧) ^ 2 * fSeries R 6 (by decide) ^ 2 * fSeries R 18 (by decide) ^ 3 *
          invFSeries R 3 (by decide) ^ 6 := by
  suffices hZ : fSeries ℤ 2 (by decide) * invFSeries ℤ 1 ^ 2 =
      fSeries ℤ 6 (by decide) ^ 4 * fSeries ℤ 9 (by decide) ^ 6 *
          invFSeries ℤ 3 (by decide) ^ 8 * invFSeries ℤ 18 (by decide) ^ 3 +
        2 * (X : ℤ⟦X⟧) * fSeries ℤ 6 (by decide) ^ 3 * fSeries ℤ 9 (by decide) ^ 3 *
          invFSeries ℤ 3 (by decide) ^ 7 +
        4 * (X : ℤ⟦X⟧) ^ 2 * fSeries ℤ 6 (by decide) ^ 2 * fSeries ℤ 18 (by decide) ^ 3 *
          invFSeries ℤ 3 (by decide) ^ 6 by
    simpa only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries,
      map_invFSeries] using congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  set F1 := fSeries ℤ 1; set F2 := fSeries ℤ 2 (by decide)
  set F3 := fSeries ℤ 3 (by decide); set F6 := fSeries ℤ 6 (by decide)
  set I1 := invFSeries ℤ 1; set I2 := invFSeries ℤ 2 (by decide)
  set I3 := invFSeries ℤ 3 (by decide); set I6 := invFSeries ℤ 6 (by decide)
  have hi1 : F1 * I1 = 1 := fi ℤ 1; have hi2 : F2 * I2 = 1 := fi ℤ 2
  have hi3 : F3 * I3 = 1 := fi ℤ 3; have hi6 : F6 * I6 = 1 := fi ℤ 6
  set F : ℤ⟦X⟧ := F1 ^ 2 * I2; set I : ℤ⟦X⟧ := F2 * I1 ^ 2
  set a₀ : ℤ⟦X⟧ := F3 ^ 2 * I6; set a₁ : ℤ⟦X⟧ := -2 * gDissectSeries ℤ
  set M : ℤ⟦X⟧ := F1 ^ 8 * F6 * I2 ^ 4 * I3 ^ 2
  set M_inv : ℤ⟦X⟧ := I1 ^ 8 * I6 * F2 ^ 4 * F3 ^ 2
  have hFI : I * F = 1 := by
    calc I * F = (F1 * I1) ^ 2 * (F2 * I2) := by dsimp [I, F]; ring
      _ = 1 := by rw [hi1, hi2, one_pow, one_mul]
  have hF : F = expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
    have h3 := pentagonalSeries_sq_mul_inverse_eq_dissect_three ℤ
    rw [← fSeries_def ℤ 2 (by decide), ← fSeries_def ℤ 9 (by decide),
      ← fSeries_def ℤ 18 (by decide), ← fSeries_one_eq ℤ,
      ← invFSeries_eq_ringInverse ℤ 2 (by decide),
      ← invFSeries_eq_ringInverse ℤ 18 (by decide)] at h3
    dsimp only [F, a₀, a₁, F1, F3, I2, I6]
    simp only [map_mul, map_pow, map_neg, map_ofNat, map_zero, mul_zero, add_zero]
    rw [h3, expand3_fSeries ℤ 3 9, expand3_invFSeries ℤ 6 18, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hnorm : cubeRootNorm F = PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) M) := by
    rw [show F = fSeries ℤ 1 ^ 2 * invFSeries ℤ 2 (by decide) from rfl, cubeRootNorm_mul,
      cubeRootNorm_pow, cubeRootNorm_fSeries_three 1 3 one_ne_zero (by decide) (by decide) rfl,
      cubeRootNorm_invFSeries_three 2 6 (by decide) (by decide) (by decide) rfl,
      ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    exact congrArg (fun t ↦ PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) t))
      (by dsimp only [M, F1, F6, I2, I3]; ring)
  have hI : I = expand 3 (NeZero.ne 3) (F2 ^ 4 * F3 ^ 6 * I1 ^ 8 * I6 ^ 3) +
      X * expand 3 (NeZero.ne 3) (2 * F2 ^ 3 * F3 ^ 3 * I1 ^ 7) +
      X ^ 2 * expand 3 (NeZero.ne 3) (4 * F2 ^ 2 * F6 ^ 3 * I1 ^ 6) := by
    refine dissect3_inv_eq_of_mul_eq_one M_inv hF hFI hnorm ?_ ?_ ?_ ?_
    · rw [show M * M_inv = (F1 * I1) ^ 8 * (F6 * I6) * (F2 * I2) ^ 4 * (F3 * I3) ^ 2 by
        dsimp [M, M_inv]; ring, hi1, hi2, hi3, hi6]; norm_num
    · dsimp only [a₀, M_inv]; ring
    · calc (X * (0 : ℤ⟦X⟧) ^ 2 - a₀ * a₁) * M_inv
          = 2 * (F1 * I1) * (F2 * I2) * (F3 * I3) * (F6 * I6) ^ 2 * F2 ^ 3 * F3 ^ 3 * I1 ^ 7 := by
            dsimp only [a₀, a₁, M_inv]; rw [gDissectSeries_eq ℤ]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi6]; ring
    · calc (a₁ ^ 2 - a₀ * 0) * M_inv
          = 4 * (F1 * I1) ^ 2 * (F2 * I2) ^ 2 * (F3 * I3) ^ 2 * (F6 * I6) *
              F2 ^ 2 * F6 ^ 3 * I1 ^ 6 := by
            dsimp only [a₁, M_inv]; rw [gDissectSeries_eq ℤ]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi6]; ring
  rw [hI]; simp only [map_mul, map_pow, map_ofNat]
  dsimp only [F2, F3, F6, I1, I6]
  rw [expand3_fSeries ℤ 2 6, expand3_fSeries ℤ 3 9, expand3_fSeries ℤ 6 18,
    expand3_invFSeries ℤ 1 3, expand3_invFSeries ℤ 6 18]
  ring

/-- Identification of $f_2 / f_1^2$ with the overpartition generating series
$\sum_{n \ge 0} \overline{p}(n) X^n$ over any commutative ring $R$. -/
theorem f2_over_f1squared_eq_overpartitionSeries (R : Type*) [CommRing R] :
    fSeries R 2 (by decide) * invFSeries R 1 ^ 2 = Nat.Partition.overpartitionSeries R := by
  have h := Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq R
  rw [← fSeries_def R 2 (by decide), ← fSeries_one_eq R] at h
  rw [show fSeries R 2 (by decide) * invFSeries R 1 ^ 2 =
      Nat.Partition.overpartitionSeries R * (fSeries R 1 * invFSeries R 1) ^ 2 by rw [← h]; ring,
    fSeries_mul_invFSeries, one_pow, mul_one]

/-- $3$-dissection of $f_1 f_2$:
$f_1 f_2 = f_6 f_9^4 / (f_3 f_{18}^2) - X f_9 f_{18} - 2 X^2 f_3 f_{18}^4 / (f_6 f_9^2)$
over any commutative ring $R$. -/
theorem f1f2 (R : Type*) [CommRing R] :
    fSeries R 1 * fSeries R 2 (by decide) =
      fSeries R 6 (by decide) * fSeries R 9 (by decide) ^ 4 *
          invFSeries R 3 (by decide) * invFSeries R 18 (by decide) ^ 2 -
        (X : R⟦X⟧) * fSeries R 9 (by decide) * fSeries R 18 (by decide) -
        2 * (X : R⟦X⟧) ^ 2 * fSeries R 3 (by decide) * fSeries R 18 (by decide) ^ 4 *
          invFSeries R 6 (by decide) * invFSeries R 9 (by decide) ^ 2 := by
  have h12 : fSeries R 1 ^ 2 * invFSeries R 2 (by decide) =
      fSeries R 9 (by decide) ^ 2 * invFSeries R 18 (by decide) -
        2 * (X : R⟦X⟧) * fSeries R 3 (by decide) * fSeries R 18 (by decide) ^ 2 *
          invFSeries R 6 (by decide) * invFSeries R 9 (by decide) := by
    have h := pentagonalSeries_sq_mul_inverse_eq_dissect_three R
    rw [← fSeries_def R 2 (by decide), ← fSeries_def R 9 (by decide),
      ← fSeries_def R 18 (by decide), ← fSeries_one_eq R,
      ← invFSeries_eq_ringInverse R 2 (by decide),
      ← invFSeries_eq_ringInverse R 18 (by decide), gDissectSeries_eq R, map_mul, map_mul,
      map_mul, map_pow, expand3_fSeries R 1 3, expand3_fSeries R 6 18,
      expand3_invFSeries R 2 6, expand3_invFSeries R 3 9, nsmul_eq_mul, Nat.cast_ofNat] at h
    rw [h]; ring
  set F1 := fSeries R 1; set F2 := fSeries R 2 (by decide)
  set F3 := fSeries R 3 (by decide); set F6 := fSeries R 6 (by decide)
  set F9 := fSeries R 9 (by decide); set F18 := fSeries R 18 (by decide)
  set I1 := invFSeries R 1; set I2 := invFSeries R 2 (by decide)
  set I3 := invFSeries R 3 (by decide); set I6 := invFSeries R 6 (by decide)
  set I9 := invFSeries R 9 (by decide); set I18 := invFSeries R 18 (by decide)
  have hi1 : F1 * I1 = 1 := fi R 1; have hi2 : F2 * I2 = 1 := fi R 2
  have hi3 : F3 * I3 = 1 := fi R 3; have hi6 : F6 * I6 = 1 := fi R 6
  have hi9 : F9 * I9 = 1 := fi R 9; have hi18 : F18 * I18 = 1 := fi R 18
  calc F1 * F2
      = (F1 * F2) * (F1 * I1) * (F2 * I2) := by rw [hi1, hi2, mul_one, mul_one]
    _ = (F1 ^ 2 * I2) * (F2 ^ 2 * I1) := by ring
    _ = (F9 ^ 2 * I18 - 2 * (X : R⟦X⟧) * F3 * F18 ^ 2 * I6 * I9) *
          (F6 * F9 ^ 2 * I3 * I18 + (X : R⟦X⟧) * F18 ^ 2 * I9) := by rw [h12, f2squared_over_f1 R]
    _ = F6 * F9 ^ 4 * I3 * I18 ^ 2 + (X : R⟦X⟧) * F9 * F18 * (F9 * I9) * (F18 * I18) -
          2 * (X : R⟦X⟧) * F9 * F18 * (F3 * I3) * (F6 * I6) * (F9 * I9) * (F18 * I18) -
          2 * (X : R⟦X⟧) ^ 2 * F3 * F18 ^ 4 * I6 * I9 ^ 2 := by ring
    _ = _ := by rw [hi3, hi6, hi9, hi18]; ring

/-- $3$-dissection of $1 / (f_1 f_2)$:
$1 / (f_1 f_2) = f_9^9 / (f_3^6 f_6^2 f_{18}^3) + X f_9^6 / (f_3^5 f_6^3) +
3 X^2 f_9^3 f_{18}^3 / (f_3^4 f_6^4) - 2 X^3 f_{18}^6 / (f_3^3 f_6^5) +
4 X^4 f_{18}^9 / (f_3^2 f_6^6 f_9^3)$ over any commutative ring $R$. -/
theorem one_over_f1f2 (R : Type*) [CommRing R] :
    invFSeries R 1 * invFSeries R 2 (by decide) =
      fSeries R 9 (by decide) ^ 9 * invFSeries R 3 (by decide) ^ 6 *
          invFSeries R 6 (by decide) ^ 2 * invFSeries R 18 (by decide) ^ 3 +
        (X : R⟦X⟧) * fSeries R 9 (by decide) ^ 6 * invFSeries R 3 (by decide) ^ 5 *
          invFSeries R 6 (by decide) ^ 3 +
        3 * (X : R⟦X⟧) ^ 2 * fSeries R 9 (by decide) ^ 3 * fSeries R 18 (by decide) ^ 3 *
          invFSeries R 3 (by decide) ^ 4 * invFSeries R 6 (by decide) ^ 4 -
        2 * (X : R⟦X⟧) ^ 3 * fSeries R 18 (by decide) ^ 6 * invFSeries R 3 (by decide) ^ 3 *
          invFSeries R 6 (by decide) ^ 5 +
        4 * (X : R⟦X⟧) ^ 4 * fSeries R 18 (by decide) ^ 9 * invFSeries R 3 (by decide) ^ 2 *
          invFSeries R 6 (by decide) ^ 6 * invFSeries R 9 (by decide) ^ 3 := by
  suffices hZ : invFSeries ℤ 1 * invFSeries ℤ 2 (by decide) =
      fSeries ℤ 9 (by decide) ^ 9 * invFSeries ℤ 3 (by decide) ^ 6 *
          invFSeries ℤ 6 (by decide) ^ 2 * invFSeries ℤ 18 (by decide) ^ 3 +
        (X : ℤ⟦X⟧) * fSeries ℤ 9 (by decide) ^ 6 * invFSeries ℤ 3 (by decide) ^ 5 *
          invFSeries ℤ 6 (by decide) ^ 3 +
        3 * (X : ℤ⟦X⟧) ^ 2 * fSeries ℤ 9 (by decide) ^ 3 * fSeries ℤ 18 (by decide) ^ 3 *
          invFSeries ℤ 3 (by decide) ^ 4 * invFSeries ℤ 6 (by decide) ^ 4 -
        2 * (X : ℤ⟦X⟧) ^ 3 * fSeries ℤ 18 (by decide) ^ 6 * invFSeries ℤ 3 (by decide) ^ 3 *
          invFSeries ℤ 6 (by decide) ^ 5 +
        4 * (X : ℤ⟦X⟧) ^ 4 * fSeries ℤ 18 (by decide) ^ 9 * invFSeries ℤ 3 (by decide) ^ 2 *
          invFSeries ℤ 6 (by decide) ^ 6 * invFSeries ℤ 9 (by decide) ^ 3 by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries,
      map_invFSeries] using congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  set F1 := fSeries ℤ 1; set F2 := fSeries ℤ 2 (by decide)
  set F3 := fSeries ℤ 3 (by decide); set F6 := fSeries ℤ 6 (by decide)
  set I1 := invFSeries ℤ 1; set I2 := invFSeries ℤ 2 (by decide)
  set I3 := invFSeries ℤ 3 (by decide); set I6 := invFSeries ℤ 6 (by decide)
  have hi1 : F1 * I1 = 1 := fi ℤ 1; have hi2 : F2 * I2 = 1 := fi ℤ 2
  have hi3 : F3 * I3 = 1 := fi ℤ 3; have hi6 : F6 * I6 = 1 := fi ℤ 6
  set F : ℤ⟦X⟧ := F1 * F2; set I : ℤ⟦X⟧ := I1 * I2
  set a₀ : ℤ⟦X⟧ := F2 * F3 ^ 4 * I1 * I6 ^ 2; set a₁ : ℤ⟦X⟧ := -(F3 * F6)
  set a₂ : ℤ⟦X⟧ := -2 * F1 * F6 ^ 4 * I2 * I3 ^ 2
  set M : ℤ⟦X⟧ := F1 ^ 4 * F2 ^ 4 * I3 * I6; set M_inv : ℤ⟦X⟧ := I1 ^ 4 * I2 ^ 4 * F3 * F6
  have hFI : I * F = 1 := by
    calc I * F = (F1 * I1) * (F2 * I2) := by dsimp [I, F]; ring
      _ = 1 := by rw [hi1, hi2, mul_one]
  have hF : F = expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) a₂ := by
    dsimp only [F, a₀, a₁, a₂, F1, F2, F3, F6, I1, I2, I3, I6]
    simp only [map_neg, map_mul, map_pow, map_ofNat]
    rw [expand3_fSeries ℤ 1 3, expand3_fSeries ℤ 2 6, expand3_fSeries ℤ 3 9,
      expand3_fSeries ℤ 6 18, expand3_invFSeries ℤ 1 3, expand3_invFSeries ℤ 2 6,
      expand3_invFSeries ℤ 3 9, expand3_invFSeries ℤ 6 18, f1f2 ℤ]
    ring
  have hnorm : cubeRootNorm F = PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) M) := by
    rw [show F = fSeries ℤ 1 * fSeries ℤ 2 (by decide) from rfl, cubeRootNorm_mul,
      cubeRootNorm_fSeries_three 1 3 one_ne_zero (by decide) (by decide) rfl,
      cubeRootNorm_fSeries_three 2 6 (by decide) (by decide) (by decide) rfl,
      ← map_mul, ← map_mul]
    exact congrArg (fun t ↦ PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) t))
      (by dsimp only [M, F1, F2, I3, I6]; ring)
  have hI : I = expand 3 (NeZero.ne 3)
        (F3 ^ 9 * I1 ^ 6 * I2 ^ 2 * I6 ^ 3 - 2 * X * F6 ^ 6 * I1 ^ 3 * I2 ^ 5) +
      X * expand 3 (NeZero.ne 3)
        (F3 ^ 6 * I1 ^ 5 * I2 ^ 3 + 4 * X * F6 ^ 9 * I1 ^ 2 * I2 ^ 6 * I3 ^ 3) +
      X ^ 2 * expand 3 (NeZero.ne 3) (3 * F3 ^ 3 * F6 ^ 3 * I1 ^ 4 * I2 ^ 4) := by
    refine dissect3_inv_eq_of_mul_eq_one M_inv hF hFI hnorm ?_ ?_ ?_ ?_
    · rw [show M * M_inv = (F1 * I1) ^ 4 * (F2 * I2) ^ 4 * (F3 * I3) * (F6 * I6) by
        dsimp [M, M_inv]; ring, hi1, hi2, hi3, hi6]; norm_num
    · calc (a₀ ^ 2 - X * a₁ * a₂) * M_inv
          = (F2 * I2) ^ 2 * (F6 * I6) * F3 ^ 9 * I1 ^ 6 * I2 ^ 2 * I6 ^ 3 -
              2 * X * (F1 * I1) * (F3 * I3) ^ 2 * F6 ^ 6 * I1 ^ 3 * I2 ^ 5 := by
            dsimp only [a₀, a₁, a₂, M_inv]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi6]; ring
    · calc (X * a₂ ^ 2 - a₀ * a₁) * M_inv
          = (F2 * I2) * (F6 * I6) ^ 2 * F3 ^ 6 * I1 ^ 5 * I2 ^ 3 +
              4 * X * (F1 * I1) ^ 2 * (F3 * I3) * F6 ^ 9 * I1 ^ 2 * I2 ^ 6 * I3 ^ 3 := by
            dsimp only [a₀, a₁, a₂, M_inv]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi6]; ring
    · calc (a₁ ^ 2 - a₀ * a₂) * M_inv
          = (1 + 2 * (F1 * I1) * (F2 * I2) * (F3 * I3) ^ 2 * (F6 * I6) ^ 2) *
              F3 ^ 3 * F6 ^ 3 * I1 ^ 4 * I2 ^ 4 := by
            dsimp only [a₀, a₁, a₂, M_inv]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi6]; ring
  rw [hI]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X]
  dsimp only [F3, F6, I1, I2, I3, I6]
  rw [expand3_fSeries ℤ 3 9, expand3_fSeries ℤ 6 18, expand3_invFSeries ℤ 1 3,
    expand3_invFSeries ℤ 2 6, expand3_invFSeries ℤ 3 9, expand3_invFSeries ℤ 6 18]
  ring

/-- $3$-dissection of $f_2 / (f_1 f_4)$:
$f_2 / (f_1 f_4) = f_{18}^9 / (f_3^2 f_9^3 f_{12}^2 f_{36}^3) +
X f_6^2 f_{18}^3 / (f_3^3 f_{12}^3) +
X^2 f_6^4 f_9^3 f_{36}^3 / (f_3^4 f_{12}^4 f_{18}^3)$ over any commutative ring $R$. -/
theorem f2_over_f1f4 (R : Type*) [CommRing R] :
    fSeries R 2 (by decide) * invFSeries R 1 * invFSeries R 4 (by decide) =
      fSeries R 18 (by decide) ^ 9 * invFSeries R 3 (by decide) ^ 2 *
          invFSeries R 9 (by decide) ^ 3 * invFSeries R 12 (by decide) ^ 2 *
          invFSeries R 36 (by decide) ^ 3 +
        (X : R⟦X⟧) * fSeries R 6 (by decide) ^ 2 * fSeries R 18 (by decide) ^ 3 *
          invFSeries R 3 (by decide) ^ 3 * invFSeries R 12 (by decide) ^ 3 +
        (X : R⟦X⟧) ^ 2 * fSeries R 6 (by decide) ^ 4 * fSeries R 9 (by decide) ^ 3 *
          fSeries R 36 (by decide) ^ 3 * invFSeries R 3 (by decide) ^ 4 *
          invFSeries R 12 (by decide) ^ 4 * invFSeries R 18 (by decide) ^ 3 := by
  suffices hZ : fSeries ℤ 2 (by decide) * invFSeries ℤ 1 * invFSeries ℤ 4 (by decide) =
      fSeries ℤ 18 (by decide) ^ 9 * invFSeries ℤ 3 (by decide) ^ 2 *
          invFSeries ℤ 9 (by decide) ^ 3 * invFSeries ℤ 12 (by decide) ^ 2 *
          invFSeries ℤ 36 (by decide) ^ 3 +
        (X : ℤ⟦X⟧) * fSeries ℤ 6 (by decide) ^ 2 * fSeries ℤ 18 (by decide) ^ 3 *
          invFSeries ℤ 3 (by decide) ^ 3 * invFSeries ℤ 12 (by decide) ^ 3 +
        (X : ℤ⟦X⟧) ^ 2 * fSeries ℤ 6 (by decide) ^ 4 * fSeries ℤ 9 (by decide) ^ 3 *
          fSeries ℤ 36 (by decide) ^ 3 * invFSeries ℤ 3 (by decide) ^ 4 *
          invFSeries ℤ 12 (by decide) ^ 4 * invFSeries ℤ 18 (by decide) ^ 3 by
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_fSeries, map_invFSeries] using
      congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  set F1 := fSeries ℤ 1; set F2 := fSeries ℤ 2 (by decide)
  set F3 := fSeries ℤ 3 (by decide); set F4 := fSeries ℤ 4 (by decide)
  set F6 := fSeries ℤ 6 (by decide); set F9 := fSeries ℤ 9 (by decide)
  set F12 := fSeries ℤ 12 (by decide); set F18 := fSeries ℤ 18 (by decide)
  set F36 := fSeries ℤ 36 (by decide); set I1 := invFSeries ℤ 1
  set I2 := invFSeries ℤ 2 (by decide); set I3 := invFSeries ℤ 3 (by decide)
  set I4 := invFSeries ℤ 4 (by decide); set I6 := invFSeries ℤ 6 (by decide)
  set I9 := invFSeries ℤ 9 (by decide); set I12 := invFSeries ℤ 12 (by decide)
  set I18 := invFSeries ℤ 18 (by decide); set I36 := invFSeries ℤ 36 (by decide)
  have hi1 : F1 * I1 = 1 := fi ℤ 1; have hi2 : F2 * I2 = 1 := fi ℤ 2
  have hi3 : F3 * I3 = 1 := fi ℤ 3; have hi4 : F4 * I4 = 1 := fi ℤ 4
  have hi6 : F6 * I6 = 1 := fi ℤ 6; have hi12 : F12 * I12 = 1 := fi ℤ 12
  have hi18 : F18 * I18 = 1 := fi ℤ 18
  set F : ℤ⟦X⟧ := F1 * F4 * I2; set I : ℤ⟦X⟧ := F2 * I1 * I4
  set a₀ : ℤ⟦X⟧ := F1 * F4 * F6 ^ 5 * I2 ^ 2 * I3 ^ 2 * I12 ^ 2
  set a₁ : ℤ⟦X⟧ := -(F3 * F12 * I6)
  set M : ℤ⟦X⟧ := F1 ^ 4 * F4 ^ 4 * F6 * I2 ^ 4 * I3 * I12
  set M_inv : ℤ⟦X⟧ := I1 ^ 4 * I4 ^ 4 * I6 * F2 ^ 4 * F3 * F12
  have hFI : I * F = 1 := by
    calc I * F = (F1 * I1) * (F2 * I2) * (F4 * I4) := by dsimp [I, F]; ring
      _ = 1 := by rw [hi1, hi2, hi4, mul_one, mul_one]
  have hF : F = expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
    have hres := congrArg (rescale (-1 : ℤ)) (f2squared_over_f1 ℤ)
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      rescale_X, rescale_even_fSeries ℤ (by decide : 2 ≠ 0) (by decide),
      rescale_even_fSeries ℤ (by decide : 6 ≠ 0) (by decide),
      rescale_even_fSeries ℤ (by decide : 18 ≠ 0) (by decide),
      rescale_even_invFSeries ℤ (by decide : 18 ≠ 0) (by decide),
      rescale_neg_one_invFSeries_odd ℤ one_ne_zero odd_one,
      rescale_neg_one_fSeries_odd ℤ (by decide : 9 ≠ 0) (by decide),
      rescale_neg_one_invFSeries_odd ℤ (by decide : 3 ≠ 0) (by decide),
      rescale_neg_one_invFSeries_odd ℤ (by decide : 9 ≠ 0) (by decide),
      fSeries_congr ℤ (2 * 1) 2 (by decide), fSeries_congr ℤ (4 * 1) 4 (by decide),
      invFSeries_congr ℤ (2 * 1) 2 (by decide), fSeries_congr ℤ (2 * 9) 18 (by decide),
      invFSeries_congr ℤ (4 * 9) 36 (by decide), fSeries_congr ℤ (4 * 3) 12 (by decide),
      invFSeries_congr ℤ (2 * 3) 6 (by decide), fSeries_congr ℤ (4 * 9) 36 (by decide),
      invFSeries_congr ℤ (2 * 9) 18 (by decide)] at hres
    have hlhs : fSeries ℤ 2 (by decide) ^ 2 *
        (fSeries ℤ 1 * fSeries ℤ 4 (by decide) * invFSeries ℤ 2 (by decide) ^ 3) = F := by
      calc F2 ^ 2 * (F1 * F4 * I2 ^ 3) = (F2 * I2) ^ 2 * F := by dsimp [F]; ring
        _ = F := by rw [hi2, one_pow, one_mul]
    have hrhs : F6 * (F18 ^ 3 * I9 * I36) ^ 2 * (F3 * F12 * I6 ^ 3) * I18 +
          C (-1 : ℤ) * X * F18 ^ 2 * (F9 * F36 * I18 ^ 3) =
        expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ := by
      dsimp only [a₀, a₁, F1, F3, F4, F6, F9, F12, F18, F36, I2, I3, I6, I9, I12, I18, I36]
      simp only [map_neg, map_mul, map_pow, map_one, neg_one_mul]
      rw [expand3_fSeries ℤ 1 3, expand3_fSeries ℤ 3 9, expand3_fSeries ℤ 4 12,
        expand3_fSeries ℤ 6 18, expand3_fSeries ℤ 12 36, expand3_invFSeries ℤ 2 6,
        expand3_invFSeries ℤ 3 9, expand3_invFSeries ℤ 6 18, expand3_invFSeries ℤ 12 36]
      calc _ = (F6 * I6) * (F18 * I18) * (F3 * F12 * F18 ^ 5 * I6 ^ 2 * I9 ^ 2 * I36 ^ 2) +
              X * -(F9 * F36 * I18) * (F18 * I18) ^ 2 := by ring
        _ = _ := by rw [hi6, hi18]; ring
    rw [hlhs, hrhs] at hres; rw [hres, map_zero, mul_zero, add_zero]
  have hnorm : cubeRootNorm F = PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) M) := by
    rw [show F = fSeries ℤ 1 * fSeries ℤ 4 (by decide) * invFSeries ℤ 2 (by decide) from rfl,
      cubeRootNorm_mul, cubeRootNorm_mul,
      cubeRootNorm_fSeries_three 1 3 one_ne_zero (by decide) (by decide) rfl,
      cubeRootNorm_fSeries_three 4 12 (by decide) (by decide) (by decide) rfl,
      cubeRootNorm_invFSeries_three 2 6 (by decide) (by decide) (by decide) rfl,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg (fun t ↦ PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) t))
      (by dsimp only [M, F1, F4, F6, I2, I3, I12]; ring)
  have hI : I = expand 3 (NeZero.ne 3) (F6 ^ 9 * I1 ^ 2 * I3 ^ 3 * I4 ^ 2 * I12 ^ 3) +
      X * expand 3 (NeZero.ne 3) (F2 ^ 2 * F6 ^ 3 * I1 ^ 3 * I4 ^ 3) +
      X ^ 2 * expand 3 (NeZero.ne 3)
        (F2 ^ 4 * F3 ^ 3 * F12 ^ 3 * I1 ^ 4 * I4 ^ 4 * I6 ^ 3) := by
    refine dissect3_inv_eq_of_mul_eq_one M_inv hF hFI hnorm ?_ ?_ ?_ ?_
    · rw [show M * M_inv = (F1 * I1) ^ 4 * (F4 * I4) ^ 4 * (F6 * I6) *
        (F2 * I2) ^ 4 * (F3 * I3) * (F12 * I12) by dsimp [M, M_inv]; ring,
        hi1, hi2, hi3, hi4, hi6, hi12]; norm_num
    · calc (a₀ ^ 2 - X * a₁ * 0) * M_inv
          = (F1 * I1) ^ 2 * (F2 * I2) ^ 4 * (F3 * I3) * (F4 * I4) ^ 2 * (F6 * I6) *
              (F12 * I12) * F6 ^ 9 * I1 ^ 2 * I3 ^ 3 * I4 ^ 2 * I12 ^ 3 := by
            dsimp only [a₀, M_inv]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi4, hi6, hi12]; ring
    · calc (X * (0 : ℤ⟦X⟧) ^ 2 - a₀ * a₁) * M_inv
          = (F1 * I1) * (F2 * I2) ^ 2 * (F3 * I3) ^ 2 * (F4 * I4) * (F6 * I6) ^ 2 *
              (F12 * I12) ^ 2 * (F2 ^ 2 * F6 ^ 3 * I1 ^ 3 * I4 ^ 3) := by
            dsimp only [a₀, a₁, M_inv]; ring
        _ = _ := by rw [hi1, hi2, hi3, hi4, hi6, hi12]; ring
    · dsimp only [a₁, M_inv]; ring
  rw [hI]; simp only [map_mul, map_pow]
  dsimp only [F2, F3, F6, F12, I1, I3, I4, I6, I12]
  rw [expand3_fSeries ℤ 2 6, expand3_fSeries ℤ 3 9, expand3_fSeries ℤ 6 18,
    expand3_fSeries ℤ 12 36, expand3_invFSeries ℤ 1 3, expand3_invFSeries ℤ 3 9,
    expand3_invFSeries ℤ 4 12, expand3_invFSeries ℤ 6 18, expand3_invFSeries ℤ 12 36]
  ring

/-- $3$-dissection of $f_4 / f_1$:
$f_4 / f_1 = f_{12} f_{18}^4 / (f_3^3 f_{36}^2) + X f_6^2 f_9^3 f_{36} / (f_3^4 f_{18}^2) +
2 X^2 f_6 f_{18} f_{36} / f_3^3$ over any commutative ring $R$. -/
theorem f4_over_f1 (R : Type*) [CommRing R] :
    fSeries R 4 (by decide) * invFSeries R 1 =
      fSeries R 12 (by decide) * fSeries R 18 (by decide) ^ 4 *
          invFSeries R 3 (by decide) ^ 3 * invFSeries R 36 (by decide) ^ 2 +
        (X : R⟦X⟧) * fSeries R 6 (by decide) ^ 2 * fSeries R 9 (by decide) ^ 3 *
          fSeries R 36 (by decide) * invFSeries R 3 (by decide) ^ 4 *
          invFSeries R 18 (by decide) ^ 2 +
        2 * (X : R⟦X⟧) ^ 2 * fSeries R 6 (by decide) * fSeries R 18 (by decide) *
          fSeries R 36 (by decide) * invFSeries R 3 (by decide) ^ 3 := by
  set F2 := fSeries R 2 (by decide); set F3 := fSeries R 3 (by decide)
  set F4 := fSeries R 4 (by decide); set F6 := fSeries R 6 (by decide)
  set F9 := fSeries R 9 (by decide); set F12 := fSeries R 12 (by decide)
  set F18 := fSeries R 18 (by decide); set F36 := fSeries R 36 (by decide)
  set I1 := invFSeries R 1; set I2 := invFSeries R 2 (by decide)
  set I3 := invFSeries R 3 (by decide); set I6 := invFSeries R 6 (by decide)
  set I9 := invFSeries R 9 (by decide); set I18 := invFSeries R 18 (by decide)
  set I36 := invFSeries R 36 (by decide)
  have hi2 : F2 * I2 = 1 := fi R 2; have hi3 : F3 * I3 = 1 := fi R 3
  have hi6 : F6 * I6 = 1 := fi R 6; have hi9 : F9 * I9 = 1 := fi R 9
  have hi18 : F18 * I18 = 1 := fi R 18; have hi36 : F36 * I36 = 1 := fi R 36
  have h21 := f2squared_over_f1 R
  have h42 := congrArg (expand 2 (NeZero.ne 2)) (f2_over_f1squared R)
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X] at h42
  rw [expand2_fSeries R 2 4, expand2_fSeries R 6 12, expand2_fSeries R 9 18,
    expand2_fSeries R 18 36, expand2_invFSeries R 1 2, expand2_invFSeries R 3 6,
    expand2_invFSeries R 18 36] at h42
  have ha := congrArg (expand 3 (NeZero.ne 3)) (theta_aux_f4_over_f1_a R)
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X] at ha
  rw [expand3_fSeries R 1 3, expand3_fSeries R 3 9, expand3_fSeries R 4 12,
    expand3_fSeries R 6 18, expand3_fSeries R 12 36, expand3_fSeries R 2 6] at ha
  have hb := congrArg (expand 3 (NeZero.ne 3)) (theta_aux_f4_over_f1_b R)
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X] at hb
  rw [expand3_fSeries R 1 3, expand3_fSeries R 4 12, expand3_fSeries R 6 18,
    expand3_fSeries R 2 6, expand3_fSeries R 3 9, expand3_fSeries R 12 36] at hb
  set A₀ := F6 * F9 ^ 2 * I3 * I18; set A₁ := F18 ^ 2 * I9
  set B₀ := F12 ^ 4 * F18 ^ 6 * I6 ^ 8 * I36 ^ 3
  set B₂ := 2 * F12 ^ 3 * F18 ^ 3 * I6 ^ 7; set B₄ := 4 * F12 ^ 2 * F36 ^ 3 * I6 ^ 6
  have hterm0 : A₀ * B₀ + X ^ 3 * A₁ * B₂ = F12 * F18 ^ 4 * I3 ^ 3 * I36 ^ 2 := by
    refine cancel_mul_eq (D := F3 ^ 3 * F6 ^ 7 * F9 * F36 ^ 3)
      (D_inv := I3 ^ 3 * I6 ^ 7 * I9 * I36 ^ 3) ?_ ?_
    · rw [show (I3 ^ 3 * I6 ^ 7 * I9 * I36 ^ 3) * (F3 ^ 3 * F6 ^ 7 * F9 * F36 ^ 3) =
        (F3 * I3) ^ 3 * (F6 * I6) ^ 7 * (F9 * I9) * (F36 * I36) ^ 3 by ring,
        hi3, hi6, hi9, hi36]; norm_num
    · calc (F3 ^ 3 * F6 ^ 7 * F9 * F36 ^ 3) * (A₀ * B₀ + X ^ 3 * A₁ * B₂)
          = (F3 * I3) * (F6 * I6) ^ 8 * (F18 * I18) * (F36 * I36) ^ 3 *
              (F3 ^ 2 * F9 ^ 3 * F12 ^ 4 * F18 ^ 5) +
            (F6 * I6) ^ 7 * (F9 * I9) *
              (2 * X ^ 3 * F3 ^ 3 * F12 ^ 3 * F18 ^ 5 * F36 ^ 3) := by
            dsimp only [A₀, A₁, B₀, B₂]; ring
        _ = F12 * F18 ^ 4 * (F3 ^ 2 * F9 ^ 3 * F12 ^ 3 * F18 +
              2 * X ^ 3 * F3 ^ 3 * F12 ^ 2 * F18 * F36 ^ 3) := by
            rw [hi3, hi6, hi9, hi18, hi36]; ring
        _ = (F3 * I3) ^ 3 * (F36 * I36) ^ 2 * (F12 * F18 ^ 4 * (F6 ^ 7 * F9 * F36)) := by
            rw [ha, hi3, hi36]; ring
        _ = _ := by ring
  have hterm1 : A₁ * B₀ + X ^ 3 * A₀ * B₄ = F6 ^ 2 * F9 ^ 3 * F36 * I3 ^ 4 * I18 ^ 2 := by
    refine cancel_mul_eq (D := F3 ^ 4 * F6 ^ 8 * F9 * F18 ^ 2 * F36 ^ 3)
      (D_inv := I3 ^ 4 * I6 ^ 8 * I9 * I18 ^ 2 * I36 ^ 3) ?_ ?_
    · rw [show (I3 ^ 4 * I6 ^ 8 * I9 * I18 ^ 2 * I36 ^ 3) *
        (F3 ^ 4 * F6 ^ 8 * F9 * F18 ^ 2 * F36 ^ 3) =
        (F3 * I3) ^ 4 * (F6 * I6) ^ 8 * (F9 * I9) * (F18 * I18) ^ 2 * (F36 * I36) ^ 3 by ring,
        hi3, hi6, hi9, hi18, hi36]; norm_num
    · calc (F3 ^ 4 * F6 ^ 8 * F9 * F18 ^ 2 * F36 ^ 3) * (A₁ * B₀ + X ^ 3 * A₀ * B₄)
          = (F6 * I6) ^ 8 * (F9 * I9) * (F36 * I36) ^ 3 * (F3 ^ 4 * F12 ^ 4 * F18 ^ 10) +
            (F3 * I3) * (F6 * I6) ^ 6 * (F18 * I18) *
              (4 * X ^ 3 * F3 ^ 3 * F6 ^ 3 * F9 ^ 3 * F12 ^ 2 * F18 * F36 ^ 6) := by
            dsimp only [A₀, A₁, B₀, B₄]; ring
        _ = F3 ^ 4 * F12 ^ 4 * F18 ^ 10 +
              4 * X ^ 3 * F3 ^ 3 * F6 ^ 3 * F9 ^ 3 * F12 ^ 2 * F18 * F36 ^ 6 := by
            rw [hi3, hi6, hi9, hi18, hi36]; ring
        _ = (F3 * I3) ^ 4 * (F18 * I18) ^ 2 * (F6 ^ 10 * F9 ^ 4 * F36 ^ 4) := by
            rw [hb, hi3, hi18]; ring
        _ = _ := by ring
  have hterm2 : A₀ * B₂ + X ^ 3 * A₁ * B₄ = 2 * F6 * F18 * F36 * I3 ^ 3 := by
    refine cancel_mul_eq (D := F3 ^ 3 * F6 ^ 6 * F9) (D_inv := I3 ^ 3 * I6 ^ 6 * I9) ?_ ?_
    · rw [show (I3 ^ 3 * I6 ^ 6 * I9) * (F3 ^ 3 * F6 ^ 6 * F9) =
        (F3 * I3) ^ 3 * (F6 * I6) ^ 6 * (F9 * I9) by ring, hi3, hi6, hi9]; norm_num
    · calc (F3 ^ 3 * F6 ^ 6 * F9) * (A₀ * B₂ + X ^ 3 * A₁ * B₄)
          = (F3 * I3) * (F6 * I6) ^ 7 * (F18 * I18) *
              (2 * F3 ^ 2 * F9 ^ 3 * F12 ^ 3 * F18 ^ 2) +
            (F6 * I6) ^ 6 * (F9 * I9) *
              (4 * X ^ 3 * F3 ^ 3 * F12 ^ 2 * F18 ^ 2 * F36 ^ 3) := by
            dsimp only [A₀, A₁, B₂, B₄]; ring
        _ = 2 * F18 * (F3 ^ 2 * F9 ^ 3 * F12 ^ 3 * F18 +
              2 * X ^ 3 * F3 ^ 3 * F12 ^ 2 * F18 * F36 ^ 3) := by rw [hi3, hi6, hi9, hi18]; ring
        _ = (F3 * I3) ^ 3 * (2 * F18 * (F6 ^ 7 * F9 * F36)) := by rw [ha, hi3]; ring
        _ = _ := by ring
  calc F4 * I1
      = (F2 * I2) ^ 2 * (F4 * I1) := by rw [hi2, one_pow, one_mul]
    _ = (F2 ^ 2 * I1) * (F4 * I2 ^ 2) := by ring
    _ = (A₀ + X * A₁) * (B₀ + X ^ 2 * B₂ + X ^ 4 * B₄) := by
        dsimp only [F2, F4, I1, I2]; rw [h21, h42]
        dsimp only [A₀, A₁, B₀, B₂, B₄, F6, F9, F12, F18, F36, I3, I6, I9, I18, I36]; ring
    _ = (A₀ * B₀ + X ^ 3 * A₁ * B₂) + X * (A₁ * B₀ + X ^ 3 * A₀ * B₄) +
          X ^ 2 * (A₀ * B₂ + X ^ 3 * A₁ * B₄) := by ring
    _ = _ := by rw [hterm0, hterm1, hterm2]; ring

/-- Identification of $f_4 / f_1$ with the PED partition generating series
$\sum_{n \ge 0} \mathrm{ped}(n) X^n$ over any commutative ring $R$. -/
theorem f4_over_f1_eq_pedSeries (R : Type*) [CommRing R] :
    fSeries R 4 (by decide) * invFSeries R 1 = Nat.Partition.pedSeries R := by
  have h := Nat.Partition.pedSeries_mul_pentagonalSeries R
  rw [← fSeries_def R 4 (by decide), ← fSeries_one_eq R] at h
  rw [show fSeries R 4 (by decide) * invFSeries R 1 =
      Nat.Partition.pedSeries R * (fSeries R 1 * invFSeries R 1) by rw [← h]; ring,
    fSeries_mul_invFSeries, mul_one]

end Papers.arxiv_2308_09999
