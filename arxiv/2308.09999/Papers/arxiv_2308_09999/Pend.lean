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

public import Papers.arxiv_2308_09999.Defs

import Papers.arxiv_2308_09999.Dissections

/-!
# Generating Function and Congruences Modulo $3$ for $\mathrm{pend}(n)$

Formalizes the generating function for $\mathrm{pend}(n)$, the mod-$3$ $3$-dissections of its
generating series, the sporadic congruence $\mathrm{pend}(27n + 19) \equiv 0 \pmod{3}$, the
internal congruence $\mathrm{pend}(27n + 10) \equiv \mathrm{pend}(3n + 1) \pmod{3}$, and the
infinite family of congruences $\mathrm{pend}(3^{2\alpha + 1} n + (17 \cdot 3^{2\alpha} - 1)/8)
\equiv 0 \pmod{3}$ for all $\alpha \ge 1$ and $n \ge 0$.

## Main declarations

* `Papers.arxiv_2308_09999.pend_genfn`, `Papers.arxiv_2308_09999.coeff_pend_genfn`:
  generating function $\sum_{n \ge 0} \mathrm{pend}(n) X^n = \frac{f_2 f_{12}}{f_1 f_4 f_6}$
  over any commutative ring and its coefficient bridge.
* `Papers.arxiv_2308_09999.pend_dissect_3n1_mod3`,
  `Papers.arxiv_2308_09999.pend_dissect_9n1_mod3`,
  `Papers.arxiv_2308_09999.pend_dissect_27n10_mod3`: mod-$3$ generating series for
  $\mathrm{pend}(3n + 1)$, $\mathrm{pend}(9n + 1)$, and $\mathrm{pend}(27n + 10)$.
* `Papers.arxiv_2308_09999.pend_cong`: $\mathrm{pend}(27n + 19) \equiv 0 \pmod{3}$ for all $n$.
* `Papers.arxiv_2308_09999.pend_internal`:
  $\mathrm{pend}(27n + 10) \equiv \mathrm{pend}(3n + 1) \pmod{3}$ for all $n$.
* `Papers.arxiv_2308_09999.dvd_pend_shift`,
  `Papers.arxiv_2308_09999.pend_infinite_family_congs`:
  $8 \mid 17 \cdot 3^{2\alpha} - 1$ and
  $\mathrm{pend}(3^{2\alpha + 1} n + (17 \cdot 3^{2\alpha} - 1)/8) \equiv 0 \pmod{3}$
  for all $\alpha \ge 1$ and $n \ge 0$.
* `Papers.arxiv_2308_09999.pend_two`, `Papers.arxiv_2308_09999.pend_three`,
  `Papers.arxiv_2308_09999.pend_four`:
  concrete low-weight evaluations $\mathrm{pend}(2) = 1$, $\mathrm{pend}(3) = 2$, and
  $\mathrm{pend}(4) = 3$ (matching OEIS A265254).

## Source correspondence

Corresponds to Section 1 and Section 4 (`sec:pend`) of `main.tex` (`arXiv:2308.09999`):

* `\label{thm:pend_genfn}` (Theorem 16): `Papers.arxiv_2308_09999.pend_genfn`,
  `Papers.arxiv_2308_09999.coeff_pend_genfn`.
* Equations (4.1)–(4.3):
  `Papers.arxiv_2308_09999.pend_dissect_3n1_mod3`,
  `Papers.arxiv_2308_09999.pend_dissect_9n1_mod3`,
  `Papers.arxiv_2308_09999.pend_dissect_27n10_mod3`.
* `\label{thm:pend_cong}` (Theorem 2): `Papers.arxiv_2308_09999.pend_cong`.
* `\label{thm:pend_internal}` (Theorem 4): `Papers.arxiv_2308_09999.pend_internal`.
* `\label{thm:pend_infinite_family_congs}` (Theorem 6):
  `Papers.arxiv_2308_09999.dvd_pend_shift` and
  `Papers.arxiv_2308_09999.pend_infinite_family_congs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09999

open PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Generating Function for $\mathrm{pend}(n)$ (Theorem 16) -/

section PendGenFn

private lemma fSeries_one_eq_pentagonal (R : Type*) [CommRing R] :
    fSeries R 1 = pentagonalSeries R := by
  rw [fSeries_def, expand_one, AlgHom.id_apply]

private lemma fSeries_congr_nat (R : Type*) [CommRing R] (a b : ℕ) (h : a = b)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) :
    fSeries R a ha = fSeries R b hb := by
  subst h; rfl

private lemma expand_one_add_succ_tprod (m : ℕ) (hm : m ≠ 0) (hm2 : 2 * m ≠ 0) :
    let _ : TopologicalSpace ℤ := ⊥
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m * (n + 1)))) * fSeries ℤ m hm =
      fSeries ℤ (2 * m) hm2 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hm_add : Multipliable fun n : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [add_sub_cancel_left]
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).multipliable
  have h := congrArg (expand m hm) (tprod_one_add_succ_mul_pentagonalSeries (R := ℤ))
  rw [map_mul, expand_tprod hm_add, ← expand_mul] at h
  have hprod : (∏' n : ℕ, expand m hm (1 + (X : ℤ⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (m * (n + 1))) :=
    tprod_congr fun n ↦ by simp [map_add, map_one, map_pow, expand_X, ← pow_mul]
  rw [hprod, ← fSeries_def ℤ m hm, ← fSeries_def ℤ (m * 2) (mul_ne_zero hm (by decide)),
    fSeries_congr_nat ℤ (m * 2) (2 * m) (mul_comm m 2) (mul_ne_zero hm (by decide)) hm2] at h
  exact h

private lemma pendSeries_mul_fSeries_int :
    pendSeries ℤ * fSeries ℤ 1 * fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) =
      fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let w : ℕ → ℕ → ℤ := fun i c ↦ if Even i ∧ c = 1 then 0 else 1
  let a : ℕ → ℤ⟦X⟧ := fun i ↦
    1 + ∑' j : ℕ, w (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))
  let b : ℕ → ℤ⟦X⟧ := fun i ↦ 1 - (X : ℤ⟦X⟧) ^ (i + 1)
  let c : ℕ → ℤ⟦X⟧ := fun i ↦ if Even (i + 1) then 1 + (X : ℤ⟦X⟧) ^ (i + 1) else 1
  have hpend : pendSeries ℤ = ∏' i : ℕ, a i := by
    dsimp only [a, w]
    rw [pendSeries_eq_genFun ℤ, Nat.Partition.genFun_eq_tprod]
    exact tprod_congr fun i ↦ congrArg (1 + ·) (tsum_congr fun j ↦ rfl)
  have hf1 : fSeries ℤ 1 = ∏' i : ℕ, b i := by
    rw [fSeries_one_eq_pentagonal, WithPiTopology.tprod_one_sub_X_pow]
  have ha_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ a i - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      rw [show a i - 1 = ∑' j : ℕ, w (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) by
        dsimp [a]; ring]
      rw [X_pow_dvd_iff]
      intro k hk
      have hs := Nat.Partition.summable_genFun_term w i
      refine (hs.map_tsum (coeff k).toAddMonoidHom
        (WithPiTopology.continuous_coeff ℤ k)).trans ?_
      rw [tsum_congr fun j ↦ ?_, tsum_zero]
      change coeff k (w (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 0
      rw [map_zsmul, coeff_X_pow]
      have hne : k ≠ (i + 1) * (j + 1) := by nlinarith
      simp [hne]⟩
  have hb_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ b i - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      dsimp [b]; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩
  have hc_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ c i - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      dsimp [c]; split_ifs
      · rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
      · rw [sub_self]; exact dvd_zero _⟩
  have hab_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ a i * b i - 1 := fun d ↦ by
    obtain ⟨Ba, hBa⟩ := ha_dvd d
    obtain ⟨Bb, hBb⟩ := hb_dvd d
    refine ⟨max Ba Bb, fun i hi ↦ ?_⟩
    rw [show a i * b i - 1 = (a i - 1) * b i + (b i - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hBa i (le_of_max_le_left hi)) _)
      (hBb i (le_of_max_le_right hi))
  have habc_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ a i * b i * c i - 1 :=
    fun d ↦ by
      obtain ⟨Bab, hBab⟩ := hab_dvd d
      obtain ⟨Bc, hBc⟩ := hc_dvd d
      refine ⟨max Bab Bc, fun i hi ↦ ?_⟩
      rw [show a i * b i * c i - 1 = (a i * b i - 1) * c i + (c i - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hBab i (le_of_max_le_left hi)) _)
        (hBc i (le_of_max_le_right hi))
  have hfactor : ∀ i : ℕ,
      (¬ Even (i + 1) → a i * b i * c i = 1) ∧
      (Even (i + 1) → a i * b i * c i = 1 + (X : ℤ⟦X⟧) ^ (3 * (i + 1))) := by
    intro i
    set q : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (i + 1)
    have hq0 : constantCoeff q = 0 := by simp [q]
    have hqsum : Summable (fun j : ℕ ↦ q ^ j) :=
      WithPiTopology.summable_pow_of_constantCoeff_eq_zero hq0
    have hgeom : (1 - q) * (∑' j : ℕ, q ^ j) = 1 :=
      WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hq0
    have hqpow : ∀ j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) = q ^ (j + 1) := fun j ↦ by
      dsimp [q]; rw [← pow_mul]
    constructor
    · intro hodd
      have hci : c i = 1 := by simp [c, hodd]
      have hai : a i = ∑' j : ℕ, q ^ j := by
        dsimp [a]
        have hw1 : (∑' j : ℕ, w (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
            ∑' j : ℕ, q ^ (j + 1) := tsum_congr fun j ↦ by simp [w, hodd, hqpow]
        rw [hw1, hqsum.tsum_eq_zero_add, pow_zero]
      rw [hci, mul_one, mul_comm (a i) (b i), hai]
      exact hgeom
    · intro heven
      have hci : c i = 1 + q := by simp [c, heven, q]
      have hai : a i = (∑' j : ℕ, q ^ j) - q := by
        dsimp [a]
        have hws : Summable fun j : ℕ ↦ w (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) :=
          Nat.Partition.summable_genFun_term w i
        have hw0 : w (i + 1) (0 + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (0 + 1)) = 0 := by
          simp [w, heven]
        have hw_tail : (∑' k : ℕ, w (i + 1) (k + 1 + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (k + 1 + 1))) =
            ∑' k : ℕ, q ^ (k + 2) := tsum_congr fun k ↦ by simp [w, heven, hqpow]
        rw [hws.tsum_eq_zero_add, hw0, zero_add, hw_tail]
        have hsum_shift : Summable fun j : ℕ ↦ q ^ (j + 1) :=
          (summable_nat_add_iff 1).mpr hqsum
        have hq_expand : (∑' j : ℕ, q ^ j) = 1 + (q + ∑' k : ℕ, q ^ (k + 2)) := by
          rw [hqsum.tsum_eq_zero_add, pow_zero, hsum_shift.tsum_eq_zero_add, pow_one]
        linear_combination -hq_expand
      have habi : a i * b i = 1 - q + q ^ 2 := by
        calc a i * b i = (1 - q) * ((∑' j : ℕ, q ^ j) - q) := by
              rw [hai]; dsimp [b, q]; ring
          _ = (1 - q) * (∑' j : ℕ, q ^ j) - (1 - q) * q := by ring
          _ = 1 - q + q ^ 2 := by rw [hgeom]; ring
      calc a i * b i * c i = (1 - q + q ^ 2) * (1 + q) := by rw [habi, hci]
        _ = 1 + q ^ 3 := by ring
        _ = 1 + (X : ℤ⟦X⟧) ^ (3 * (i + 1)) := by dsimp [q]; rw [← pow_mul, mul_comm (i + 1) 3]
  have hc_prod : (∏' i : ℕ, c i) * fSeries ℤ 2 (by decide) = fSeries ℤ 4 (by decide) := by
    have hsplit := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2) hc_dvd
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at hsplit
    have hc_even : (∏' n : ℕ, c (2 * n)) = 1 := by
      have hfun : (fun n : ℕ ↦ c (2 * n)) = fun _ ↦ 1 := funext fun n ↦ by
        simp [c, show ¬ Even (2 * n + 1) by simp]
      rw [hfun, tprod_one]
    have hc_odd : (∏' n : ℕ, c (2 * n + 1)) = ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) :=
      tprod_congr fun n ↦ by
        simp [c, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    rw [hsplit, hc_even, one_mul, hc_odd]
    exact expand_one_add_succ_tprod 2 (by decide) (by decide)
  have habc_prod : (∏' i : ℕ, a i * b i * c i) * fSeries ℤ 6 (by decide) =
      fSeries ℤ 12 (by decide) := by
    have hsplit := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2) habc_dvd
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero] at hsplit
    have heven_part : (∏' n : ℕ, a (2 * n) * b (2 * n) * c (2 * n)) = 1 := by
      have hfun : (fun n : ℕ ↦ a (2 * n) * b (2 * n) * c (2 * n)) = fun _ ↦ 1 := funext fun n ↦
        (hfactor (2 * n)).1 (by simp)
      rw [hfun, tprod_one]
    have hodd_part : (∏' n : ℕ, a (2 * n + 1) * b (2 * n + 1) * c (2 * n + 1)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * (n + 1))) :=
      tprod_congr fun n ↦ by
        rw [(hfactor (2 * n + 1)).2 ⟨n + 1, by omega⟩,
          show 3 * (2 * n + 1 + 1) = 6 * (n + 1) by omega]
    rw [hsplit, heven_part, one_mul, hodd_part]
    exact expand_one_add_succ_tprod 6 (by decide) (by decide)
  have hmul : (∏' i : ℕ, a i) * (∏' i : ℕ, b i) * (∏' i : ℕ, c i) =
      ∏' i : ℕ, a i * b i * c i := by
    rw [tprod_mul_tprod ha_dvd hb_dvd, tprod_mul_tprod hab_dvd hc_dvd]
  calc pendSeries ℤ * fSeries ℤ 1 * fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide)
      = (∏' i : ℕ, a i) * (∏' i : ℕ, b i) * ((∏' i : ℕ, c i) * fSeries ℤ 2 (by decide)) *
          fSeries ℤ 6 (by decide) := by rw [hpend, hf1, hc_prod]
    _ = fSeries ℤ 2 (by decide) *
          (((∏' i : ℕ, a i) * (∏' i : ℕ, b i) * (∏' i : ℕ, c i)) *
            fSeries ℤ 6 (by decide)) := by ring
    _ = fSeries ℤ 2 (by decide) * fSeries ℤ 12 (by decide) := by rw [hmul, habc_prod]

/-- Generating function for $\mathrm{pend}(n)$:
$\sum_{n \ge 0} \mathrm{pend}(n) X^n = \frac{f_2 f_{12}}{f_1 f_4 f_6}$ over any commutative ring
$R$. -/
theorem pend_genfn (R : Type*) [CommRing R] :
    pendSeries R =
      fSeries R 2 (by decide) * fSeries R 12 (by decide) *
        invFSeries R 1 * invFSeries R 4 (by decide) * invFSeries R 6 (by decide) := by
  have hR := congrArg (PowerSeries.map (Int.castRingHom R)) pendSeries_mul_fSeries_int
  simp only [map_mul, map_pendSeries, map_fSeries] at hR
  calc pendSeries R
      = (pendSeries R * fSeries R 1 * fSeries R 4 (by decide) * fSeries R 6 (by decide)) *
          (invFSeries R 1 * invFSeries R 4 (by decide) * invFSeries R 6 (by decide)) := by
        calc pendSeries R
            = pendSeries R * (fSeries R 1 * invFSeries R 1) *
                (fSeries R 4 (by decide) * invFSeries R 4 (by decide)) *
                (fSeries R 6 (by decide) * invFSeries R 6 (by decide)) := by
              rw [fSeries_mul_invFSeries, fSeries_mul_invFSeries, fSeries_mul_invFSeries]; ring
          _ = _ := by ring
    _ = (fSeries R 2 (by decide) * fSeries R 12 (by decide)) *
          (invFSeries R 1 * invFSeries R 4 (by decide) * invFSeries R 6 (by decide)) := by
        rw [hR]
    _ = _ := by ring

/-- Coefficient bridge from the combinatorial count `pend n` to the $q$-series quotient
$f_2 f_{12} / (f_1 f_4 f_6)$. -/
theorem coeff_pend_genfn (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (fSeries R 2 (by decide) * fSeries R 12 (by decide) *
      invFSeries R 1 * invFSeries R 4 (by decide) * invFSeries R 6 (by decide)) =
      (pend n : R) := by
  rw [← pend_genfn R, coeff_pendSeries]

end PendGenFn

/-! ### Mod-3 Dissections and Congruences for $\mathrm{pend}(n)$ (Section 4) -/

section PendMod3

private lemma fi3 (r : ℕ) (hr : r ≠ 0 := by decide) :
    fSeries (ZMod 3) r hr * invFSeries (ZMod 3) r hr = 1 :=
  fSeries_mul_invFSeries (ZMod 3) r hr

private lemma expand3_f3 (a b : ℕ) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (h : 3 * a = b := by decide) :
    expand 3 (NeZero.ne 3) (fSeries (ZMod 3) a ha) = fSeries (ZMod 3) b hb := by
  rw [expand_fSeries (ZMod 3) (NeZero.ne 3) ha]
  exact fSeries_congr_nat (ZMod 3) (3 * a) b h (mul_ne_zero (NeZero.ne 3) ha) hb

private lemma expand3_invF3 (a b : ℕ) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (h : 3 * a = b := by decide) :
    expand 3 (NeZero.ne 3) (invFSeries (ZMod 3) a ha) = invFSeries (ZMod 3) b hb := by
  rw [expand_invFSeries (ZMod 3) (NeZero.ne 3) ha]
  subst h; rfl

private lemma expand2_f3 (a b : ℕ) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (h : 2 * a = b := by decide) :
    expand 2 (NeZero.ne 2) (fSeries (ZMod 3) a ha) = fSeries (ZMod 3) b hb := by
  rw [expand_fSeries (ZMod 3) (NeZero.ne 2) ha]
  exact fSeries_congr_nat (ZMod 3) (2 * a) b h (mul_ne_zero (NeZero.ne 2) ha) hb

private lemma expand2_invF3 (a b : ℕ) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (h : 2 * a = b := by decide) :
    expand 2 (NeZero.ne 2) (invFSeries (ZMod 3) a ha) = invFSeries (ZMod 3) b hb := by
  rw [expand_invFSeries (ZMod 3) (NeZero.ne 2) ha]
  subst h; rfl

private lemma dissect3_X_mul_expand_zero (g : (ZMod 3)⟦X⟧) :
    dissect 3 0 (X * expand 3 (NeZero.ne 3) g) = 0 := by
  ext n; rw [coeff_dissect, add_zero, map_zero, ← pow_one (X : (ZMod 3)⟦X⟧), coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g (by omega)
  · rfl

private lemma dissect3_X_mul_expand_one (g : (ZMod 3)⟦X⟧) :
    dissect 3 1 (X * expand 3 (NeZero.ne 3) g) = g := by
  rw [← pow_one (X : (ZMod 3)⟦X⟧), dissect_X_pow_mul, dissect_expand_zero]

private lemma dissect3_X_mul_expand_two (g : (ZMod 3)⟦X⟧) :
    dissect 3 2 (X * expand 3 (NeZero.ne 3) g) = 0 := by
  ext n; rw [coeff_dissect, map_zero, ← pow_one (X : (ZMod 3)⟦X⟧), coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g (by omega)
  · rfl

private lemma dissect3_X_sq_mul_expand_zero (g : (ZMod 3)⟦X⟧) :
    dissect 3 0 (X ^ 2 * expand 3 (NeZero.ne 3) g) = 0 := by
  ext n; rw [coeff_dissect, add_zero, map_zero, coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) g (by omega)
  · rfl

/-- Generating function modulo $3$ for $\mathrm{pend}(3n + 1)$:
$\sum_{n \ge 0} \mathrm{pend}(3n + 1) X^n \equiv \frac{f_2 f_4 f_6^3}{f_3 f_{12}} \pmod{3}$. -/
theorem pend_dissect_3n1_mod3 :
    dissect 3 1 (pendSeries (ZMod 3)) =
      fSeries (ZMod 3) 2 (by decide) * fSeries (ZMod 3) 4 (by decide) *
        fSeries (ZMod 3) 6 (by decide) ^ 3 *
        invFSeries (ZMod 3) 3 (by decide) * invFSeries (ZMod 3) 12 (by decide) := by
  set F1 := fSeries (ZMod 3) 1; set F2 := fSeries (ZMod 3) 2 (by decide)
  set F3 := fSeries (ZMod 3) 3 (by decide); set F4 := fSeries (ZMod 3) 4 (by decide)
  set F6 := fSeries (ZMod 3) 6 (by decide); set F12 := fSeries (ZMod 3) 12 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I2 := invFSeries (ZMod 3) 2 (by decide)
  set I3 := invFSeries (ZMod 3) 3 (by decide); set I4 := invFSeries (ZMod 3) 4 (by decide)
  set I6 := invFSeries (ZMod 3) 6 (by decide); set I12 := invFSeries (ZMod 3) 12 (by decide)
  have h24 : pendSeries (ZMod 3) =
      expand 3 (NeZero.ne 3) (F4 * I2) * (F2 * I1 * I4) := by
    rw [pend_genfn (ZMod 3), map_mul, expand3_f3 4 12, expand3_invF3 2 6]
    dsimp only [F1, F2, F4, F6, F12, I1, I2, I4, I6]
    ring
  rw [h24, dissect_expand_mul (NeZero.ne 3) (by decide), f2_over_f1f4 (ZMod 3),
    dissect_add, dissect_add]
  have h0 : dissect 3 1
      (fSeries (ZMod 3) 18 (by decide) ^ 9 * invFSeries (ZMod 3) 3 (by decide) ^ 2 *
        invFSeries (ZMod 3) 9 (by decide) ^ 3 * invFSeries (ZMod 3) 12 (by decide) ^ 2 *
        invFSeries (ZMod 3) 36 (by decide) ^ 3) = 0 := by
    have heq : fSeries (ZMod 3) 18 (by decide) ^ 9 * invFSeries (ZMod 3) 3 (by decide) ^ 2 *
        invFSeries (ZMod 3) 9 (by decide) ^ 3 * invFSeries (ZMod 3) 12 (by decide) ^ 2 *
        invFSeries (ZMod 3) 36 (by decide) ^ 3 =
        expand 3 (NeZero.ne 3) (fSeries (ZMod 3) 6 (by decide) ^ 9 * I1 ^ 2 *
          I3 ^ 3 * I4 ^ 2 * I12 ^ 3) := by
      simp only [map_mul, map_pow]
      dsimp only [I1, I3, I4, I12]
      rw [expand3_f3 6 18, expand3_invF3 1 3, expand3_invF3 3 9,
        expand3_invF3 4 12, expand3_invF3 12 36]
    rw [heq]
    exact dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide) _
  have h1 : dissect 3 1
      ((X : (ZMod 3)⟦X⟧) * fSeries (ZMod 3) 6 (by decide) ^ 2 *
        fSeries (ZMod 3) 18 (by decide) ^ 3 *
        invFSeries (ZMod 3) 3 (by decide) ^ 3 * invFSeries (ZMod 3) 12 (by decide) ^ 3) =
      F2 ^ 2 * F6 ^ 3 * I1 ^ 3 * I4 ^ 3 := by
    have heq : (X : (ZMod 3)⟦X⟧) * fSeries (ZMod 3) 6 (by decide) ^ 2 *
        fSeries (ZMod 3) 18 (by decide) ^ 3 *
        invFSeries (ZMod 3) 3 (by decide) ^ 3 * invFSeries (ZMod 3) 12 (by decide) ^ 3 =
        X * expand 3 (NeZero.ne 3) (F2 ^ 2 * F6 ^ 3 * I1 ^ 3 * I4 ^ 3) := by
      simp only [map_mul, map_pow]
      dsimp only [F2, F6, I1, I4]
      rw [expand3_f3 2 6, expand3_f3 6 18, expand3_invF3 1 3, expand3_invF3 4 12]
      ring
    rw [heq, dissect3_X_mul_expand_one]
  have h2 : dissect 3 1
      ((X : (ZMod 3)⟦X⟧) ^ 2 * fSeries (ZMod 3) 6 (by decide) ^ 4 *
        fSeries (ZMod 3) 9 (by decide) ^ 3 * fSeries (ZMod 3) 36 (by decide) ^ 3 *
        invFSeries (ZMod 3) 3 (by decide) ^ 4 * invFSeries (ZMod 3) 12 (by decide) ^ 4 *
        invFSeries (ZMod 3) 18 (by decide) ^ 3) = 0 := by
    have heq : (X : (ZMod 3)⟦X⟧) ^ 2 * fSeries (ZMod 3) 6 (by decide) ^ 4 *
        fSeries (ZMod 3) 9 (by decide) ^ 3 * fSeries (ZMod 3) 36 (by decide) ^ 3 *
        invFSeries (ZMod 3) 3 (by decide) ^ 4 * invFSeries (ZMod 3) 12 (by decide) ^ 4 *
        invFSeries (ZMod 3) 18 (by decide) ^ 3 =
        X ^ 2 * expand 3 (NeZero.ne 3)
          (F2 ^ 4 * F3 ^ 3 * F12 ^ 3 * I1 ^ 4 * I4 ^ 4 * I6 ^ 3) := by
      simp only [map_mul, map_pow]
      dsimp only [F2, F3, F12, I1, I4, I6]
      rw [expand3_f3 2 6, expand3_f3 3 9, expand3_f3 12 36, expand3_invF3 1 3,
        expand3_invF3 4 12, expand3_invF3 6 18]
      ring
    rw [heq]
    ext n; rw [coeff_dissect, map_zero, coeff_X_pow_mul']
    split_ifs with h
    · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
    · rfl
  rw [h0, h1, h2, zero_add, add_zero]
  have hI3 : I1 ^ 3 = I3 := (invFSeries_three_mul_zmod3 (m := 1) le_rfl).symm
  have hI12 : I4 ^ 3 = I12 := (invFSeries_three_mul_zmod3 (m := 4) (by decide)).symm
  calc (F4 * I2) * (F2 ^ 2 * F6 ^ 3 * I1 ^ 3 * I4 ^ 3)
      = (F2 * I2) * (F4 * I4) * (F2 * F6 ^ 3 * I1 ^ 3 * I4 ^ 2) := by ring
    _ = F2 * F6 ^ 3 * I3 * ((F4 * I4) * I4 ^ 2) := by
        rw [fi3 2, fi3 4, hI3]; ring
    _ = F2 * F4 * F6 ^ 3 * I3 * I12 := by rw [← hI12]; ring

/-- Generating function modulo $3$ for $\mathrm{pend}(9n + 1)$:
$\sum_{n \ge 0} \mathrm{pend}(9n + 1) X^n \equiv \left(\frac{f_6 f_9^2}{f_3 f_{18}} +
X \frac{f_{18}^2}{f_9}\right) \frac{f_6^4}{f_{12}^2} \pmod{3}$. -/
theorem pend_dissect_9n1_mod3 :
    dissect 3 0 (dissect 3 1 (pendSeries (ZMod 3))) =
      (fSeries (ZMod 3) 6 (by decide) * fSeries (ZMod 3) 9 (by decide) ^ 2 *
          invFSeries (ZMod 3) 3 (by decide) * invFSeries (ZMod 3) 18 (by decide) +
        (X : (ZMod 3)⟦X⟧) * fSeries (ZMod 3) 18 (by decide) ^ 2 *
          invFSeries (ZMod 3) 9 (by decide)) *
        fSeries (ZMod 3) 6 (by decide) ^ 4 * invFSeries (ZMod 3) 12 (by decide) ^ 2 := by
  set F1 := fSeries (ZMod 3) 1; set F2 := fSeries (ZMod 3) 2 (by decide)
  set F3 := fSeries (ZMod 3) 3 (by decide); set F4 := fSeries (ZMod 3) 4 (by decide)
  set F6 := fSeries (ZMod 3) 6 (by decide); set F9 := fSeries (ZMod 3) 9 (by decide)
  set F12 := fSeries (ZMod 3) 12 (by decide); set F18 := fSeries (ZMod 3) 18 (by decide)
  set F36 := fSeries (ZMod 3) 36 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I2 := invFSeries (ZMod 3) 2 (by decide)
  set I3 := invFSeries (ZMod 3) 3 (by decide); set I4 := invFSeries (ZMod 3) 4 (by decide)
  set I6 := invFSeries (ZMod 3) 6 (by decide); set I9 := invFSeries (ZMod 3) 9 (by decide)
  set I12 := invFSeries (ZMod 3) 12 (by decide); set I18 := invFSeries (ZMod 3) 18 (by decide)
  set I36 := invFSeries (ZMod 3) 36 (by decide)
  have hf24 : F2 * F4 =
      expand 3 (NeZero.ne 3) (F4 * F6 ^ 4 * I2 * I12 ^ 2) +
      X ^ 2 * expand 3 (NeZero.ne 3) (-(F6 * F12)) +
      X * expand 3 (NeZero.ne 3) (X * F2 * F12 ^ 4 * I4 * I6 ^ 2) := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (f1f2 (ZMod 3))
    simp only [map_sub, map_mul, map_pow, map_ofNat, expand_X] at h
    rw [expand2_f3 1 2, expand2_f3 2 4, expand2_f3 6 12, expand2_f3 9 18, expand2_f3 3 6,
      expand2_f3 18 36, expand2_invF3 3 6, expand2_invF3 18 36, expand2_invF3 6 12,
      expand2_invF3 9 18] at h
    rw [h]
    have ht0 : F12 * F18 ^ 4 * I6 * I36 ^ 2 =
        expand 3 (NeZero.ne 3) (F4 * F6 ^ 4 * I2 * I12 ^ 2) := by
      simp only [map_mul, map_pow]
      dsimp only [F4, F6, I2, I12]
      rw [expand3_f3 4 12, expand3_f3 6 18, expand3_invF3 2 6, expand3_invF3 12 36]
    have ht1 : (X : (ZMod 3)⟦X⟧) ^ 2 * F18 * F36 =
        -(X ^ 2 * expand 3 (NeZero.ne 3) (-(F6 * F12))) := by
      simp only [map_neg, map_mul]
      dsimp only [F6, F12]
      rw [expand3_f3 6 18, expand3_f3 12 36]; ring
    have ht2 : -(2 * ((X : (ZMod 3)⟦X⟧) ^ 2) ^ 2 * F6 * F36 ^ 4 * I12 * I18 ^ 2) =
        X * expand 3 (NeZero.ne 3) (X * F2 * F12 ^ 4 * I4 * I6 ^ 2) := by
      have hneg2 : -(2 : (ZMod 3)⟦X⟧) = 1 := by
        rw [← map_ofNat C 2, ← map_neg, show (-2 : ZMod 3) = 1 by decide, map_one]
      simp only [map_mul, map_pow, expand_X]
      dsimp only [F2, F12, I4, I6]
      rw [expand3_f3 2 6, expand3_f3 12 36, expand3_invF3 4 12, expand3_invF3 6 18]
      calc -(2 * ((X : (ZMod 3)⟦X⟧) ^ 2) ^ 2 * F6 * F36 ^ 4 * I12 * I18 ^ 2)
          = (-(2 : (ZMod 3)⟦X⟧)) * (X ^ 4 * F6 * F36 ^ 4 * I12 * I18 ^ 2) := by ring
        _ = X * (X ^ 3 * F6 * F36 ^ 4 * I12 * I18 ^ 2) := by rw [hneg2]; ring
    calc F12 * F18 ^ 4 * I6 * I36 ^ 2 - (X : (ZMod 3)⟦X⟧) ^ 2 * F18 * F36 -
          2 * ((X : (ZMod 3)⟦X⟧) ^ 2) ^ 2 * F6 * F36 ^ 4 * I12 * I18 ^ 2
        = F12 * F18 ^ 4 * I6 * I36 ^ 2 - (X : (ZMod 3)⟦X⟧) ^ 2 * F18 * F36 +
            -(2 * ((X : (ZMod 3)⟦X⟧) ^ 2) ^ 2 * F6 * F36 ^ 4 * I12 * I18 ^ 2) := by ring
      _ = _ := by rw [ht0, ht1, ht2]; ring
  have h31 : dissect 3 1 (pendSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (F2 ^ 3 * I1 * I4) * (F2 * F4) := by
    rw [pend_dissect_3n1_mod3, map_mul, map_mul, map_pow, expand3_f3 2 6, expand3_invF3 1 3,
      expand3_invF3 4 12]
    dsimp only [F2, F3, F4, F6, I3, I12]; ring
  rw [h31, dissect_expand_mul (NeZero.ne 3) (by decide), hf24, dissect_add, dissect_add,
    dissect_expand_zero, dissect3_X_sq_mul_expand_zero, dissect3_X_mul_expand_zero,
    add_zero, add_zero]
  calc (F2 ^ 3 * I1 * I4) * (F4 * F6 ^ 4 * I2 * I12 ^ 2)
      = (F2 * I2) * (F4 * I4) * (F2 ^ 2 * I1) * F6 ^ 4 * I12 ^ 2 := by ring
    _ = (F2 ^ 2 * I1) * F6 ^ 4 * I12 ^ 2 := by rw [fi3 2, fi3 4, one_mul, one_mul]
    _ = (F6 * F9 ^ 2 * I3 * I18 + (X : (ZMod 3)⟦X⟧) * F18 ^ 2 * I9) * F6 ^ 4 * I12 ^ 2 := by
        rw [f2squared_over_f1 (ZMod 3)]

/-- Generating function modulo $3$ for $\mathrm{pend}(27n + 10)$:
$\sum_{n \ge 0} \mathrm{pend}(27n + 10) X^n \equiv \frac{f_2^4 f_6^2}{f_3 f_4^2} \pmod{3}$. -/
theorem pend_dissect_27n10_mod3 :
    dissect 3 1 (dissect 3 0 (dissect 3 1 (pendSeries (ZMod 3)))) =
      fSeries (ZMod 3) 2 (by decide) ^ 4 * fSeries (ZMod 3) 6 (by decide) ^ 2 *
        invFSeries (ZMod 3) 3 (by decide) * invFSeries (ZMod 3) 4 (by decide) ^ 2 := by
  set F2 := fSeries (ZMod 3) 2 (by decide); set F3 := fSeries (ZMod 3) 3 (by decide)
  set F4 := fSeries (ZMod 3) 4 (by decide); set F6 := fSeries (ZMod 3) 6 (by decide)
  set F9 := fSeries (ZMod 3) 9 (by decide); set F12 := fSeries (ZMod 3) 12 (by decide)
  set F18 := fSeries (ZMod 3) 18 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I3 := invFSeries (ZMod 3) 3 (by decide)
  set I4 := invFSeries (ZMod 3) 4 (by decide); set I6 := invFSeries (ZMod 3) 6 (by decide)
  set I9 := invFSeries (ZMod 3) 9 (by decide); set I12 := invFSeries (ZMod 3) 12 (by decide)
  set I18 := invFSeries (ZMod 3) 18 (by decide)
  have h91 : dissect 3 0 (dissect 3 1 (pendSeries (ZMod 3))) =
      expand 3 (NeZero.ne 3) (F2 * F3 ^ 2 * I1 * I6 * F2 ^ 4 * I4 ^ 2) +
      X * expand 3 (NeZero.ne 3) (F6 ^ 2 * I3 * F2 ^ 4 * I4 ^ 2) := by
    rw [pend_dissect_9n1_mod3]
    simp only [map_mul, map_pow]
    dsimp only [F2, F3, F4, F6, F9, F12, F18, I1, I3, I4, I6, I9, I12, I18]
    rw [expand3_f3 2 6, expand3_f3 3 9, expand3_f3 6 18, expand3_invF3 1 3,
      expand3_invF3 6 18, expand3_invF3 3 9, expand3_invF3 4 12]
    ring
  rw [h91, dissect_add, dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide),
    dissect3_X_mul_expand_one, zero_add]
  ring

/-- Sporadic congruence modulo $3$: $\mathrm{pend}(27n + 19) \equiv 0 \pmod{3}$ for all
$n \ge 0$. -/
theorem pend_cong (n : ℕ) : pend (27 * n + 19) ≡ 0 [MOD 3] := by
  have h0 : dissect 3 2 (dissect 3 0 (dissect 3 1 (pendSeries (ZMod 3)))) = 0 := by
    have h91 : dissect 3 0 (dissect 3 1 (pendSeries (ZMod 3))) =
        expand 3 (NeZero.ne 3)
          (fSeries (ZMod 3) 2 (by decide) * fSeries (ZMod 3) 3 (by decide) ^ 2 *
            invFSeries (ZMod 3) 1 * invFSeries (ZMod 3) 6 (by decide) *
            fSeries (ZMod 3) 2 (by decide) ^ 4 * invFSeries (ZMod 3) 4 (by decide) ^ 2) +
        X * expand 3 (NeZero.ne 3)
          (fSeries (ZMod 3) 6 (by decide) ^ 2 * invFSeries (ZMod 3) 3 (by decide) *
            fSeries (ZMod 3) 2 (by decide) ^ 4 * invFSeries (ZMod 3) 4 (by decide) ^ 2) := by
      rw [pend_dissect_9n1_mod3]
      simp only [map_mul, map_pow]
      rw [expand3_f3 2 6, expand3_f3 3 9, expand3_f3 6 18, expand3_invF3 1 3,
        expand3_invF3 6 18, expand3_invF3 3 9, expand3_invF3 4 12]
      ring
    rw [h91, dissect_add, dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide),
      dissect3_X_mul_expand_two, zero_add]
  have hc := congrArg (coeff n) h0
  rw [coeff_dissect, coeff_dissect, coeff_dissect, coeff_pendSeries, map_zero,
    show 3 * (3 * (3 * n + 2) + 0) + 1 = 27 * n + 19 by ring] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff (pend (27 * n + 19)) 3).mp hc)

/-- Internal congruence modulo $3$:
$\mathrm{pend}(27n + 10) \equiv \mathrm{pend}(3n + 1) \pmod{3}$ for all $n \ge 0$. -/
theorem pend_internal (n : ℕ) : pend (27 * n + 10) ≡ pend (3 * n + 1) [MOD 3] := by
  have hseries : dissect 3 1 (dissect 3 0 (dissect 3 1 (pendSeries (ZMod 3)))) =
      dissect 3 1 (pendSeries (ZMod 3)) := by
    rw [pend_dissect_27n10_mod3, pend_dissect_3n1_mod3]
    have hf6 : fSeries (ZMod 3) 6 (by decide) = fSeries (ZMod 3) 2 (by decide) ^ 3 :=
      fSeries_three_mul_zmod3 (m := 2) (by decide)
    have hi12 : invFSeries (ZMod 3) 12 (by decide) = invFSeries (ZMod 3) 4 (by decide) ^ 3 :=
      invFSeries_three_mul_zmod3 (m := 4) (by decide)
    calc fSeries (ZMod 3) 2 (by decide) ^ 4 * fSeries (ZMod 3) 6 (by decide) ^ 2 *
          invFSeries (ZMod 3) 3 (by decide) * invFSeries (ZMod 3) 4 (by decide) ^ 2
        = fSeries (ZMod 3) 2 (by decide) * fSeries (ZMod 3) 2 (by decide) ^ 3 *
            fSeries (ZMod 3) 6 (by decide) ^ 2 * invFSeries (ZMod 3) 3 (by decide) *
            (fSeries (ZMod 3) 4 (by decide) * invFSeries (ZMod 3) 4 (by decide)) *
            invFSeries (ZMod 3) 4 (by decide) ^ 2 := by
          rw [fi3 4]; ring
      _ = fSeries (ZMod 3) 2 (by decide) * fSeries (ZMod 3) 4 (by decide) *
            fSeries (ZMod 3) 6 (by decide) ^ 3 * invFSeries (ZMod 3) 3 (by decide) *
            invFSeries (ZMod 3) 12 (by decide) := by
          rw [← hf6, hi12]; ring
  have hc := congrArg (coeff n) hseries
  rw [coeff_dissect, coeff_dissect, coeff_dissect, coeff_dissect, coeff_pendSeries,
    coeff_pendSeries, show 3 * (3 * (3 * n + 1) + 0) + 1 = 27 * n + 10 by ring] at hc
  exact (ZMod.natCast_eq_natCast_iff (pend (27 * n + 10)) (pend (3 * n + 1)) 3).mp hc

/-- Divisibility of the arithmetic-progression shift $17 \cdot 3^{2\alpha} - 1$ by $8$ for all
$\alpha \ge 0$. -/
theorem dvd_pend_shift (α : ℕ) : 8 ∣ 17 * 3 ^ (2 * α) - 1 := by
  induction α with
  | zero => decide
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    have hpos : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
    refine ⟨9 * q + 1, ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show 3 ^ 2 = 9 by decide]
    omega

/-- Infinite family of congruences modulo $3$:
$\mathrm{pend}(3^{2\alpha + 1} n + (17 \cdot 3^{2\alpha} - 1)/8) \equiv 0 \pmod{3}$
for all $\alpha \ge 1$ and $n \ge 0$. -/
theorem pend_infinite_family_congs {α : ℕ} (hα : 1 ≤ α) (n : ℕ) :
    pend (3 ^ (2 * α + 1) * n + (17 * 3 ^ (2 * α) - 1) / 8) ≡ 0 [MOD 3] := by
  obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
  clear hα
  induction k generalizing n with
  | zero =>
    simpa [show 3 ^ (2 * 1 + 1) = 27 by decide,
      show (17 * 3 ^ (2 * 1) - 1) / 8 = 19 by decide] using pend_cong n
  | succ k ih =>
    obtain ⟨q, hq⟩ := dvd_pend_shift k
    have hpos0 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
    have hdiv1 : (17 * 3 ^ (2 * (k + 1)) - 1) / 8 = 9 * q + 1 := by
      have heq : 17 * 3 ^ (2 * (k + 1)) - 1 = 8 * (9 * q + 1) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, show 3 ^ 2 = 9 by decide]
        omega
      rw [heq, Nat.mul_div_cancel_left _ (by decide)]
    have hdiv2 : (17 * 3 ^ (2 * (k + 1 + 1)) - 1) / 8 = 81 * q + 10 := by
      have heq : 17 * 3 ^ (2 * (k + 1 + 1)) - 1 = 8 * (81 * q + 10) := by
        rw [show 2 * (k + 1 + 1) = 2 * k + 4 by ring, pow_add, show 3 ^ 4 = 81 by decide]
        omega
      rw [heq, Nat.mul_div_cancel_left _ (by decide)]
    set M := 3 ^ (2 * (k + 1)) * n + 3 * q
    have h3M : 3 * M + 1 = 3 ^ (2 * (k + 1) + 1) * n + (17 * 3 ^ (2 * (k + 1)) - 1) / 8 := by
      rw [hdiv1, pow_succ']; dsimp [M]; ring
    have h27M : 27 * M + 10 =
        3 ^ (2 * (k + 1 + 1) + 1) * n + (17 * 3 ^ (2 * (k + 1 + 1)) - 1) / 8 := by
      rw [hdiv2, show 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 3 by ring, pow_add,
        show 3 ^ 3 = 27 by decide]
      dsimp [M]; ring
    rw [← h27M]
    exact (pend_internal M).trans (by rw [h3M]; exact ih n)

end PendMod3

/-! ### Non-Vacuity Checks -/

section NonVacuity

/-- Concrete non-vacuity check: $\mathrm{pend}(2) = 1$ (only $1 + 1$ is a PEND partition of
$2$). -/
theorem pend_two : pend 2 = 1 := by
  let p0 : { p : Nat.Partition 2 // IsPendPartition p } :=
    ⟨⟨Multiset.replicate 2 1, by simp, by simp⟩, fun k hk ↦ by
      rw [Multiset.count_replicate]
      split_ifs with h
      · subst h; exact absurd hk (by decide)
      · exact zero_ne_one⟩
  rw [pend_def, Fintype.card_eq_one_iff]
  refine ⟨p0, fun ⟨q, hq⟩ ↦ Subtype.ext (Nat.Partition.ext ?_)⟩
  have hno2 : 2 ∉ q.parts := by
    intro h2
    have hsum : (q.parts.erase 2).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, q.parts_sum] at hs
      omega
    have he0 : q.parts.erase 2 = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have hpos : 0 < x := q.parts_pos (Multiset.mem_of_mem_erase hx)
      have hle : x ≤ (q.parts.erase 2).sum := Multiset.le_sum_of_mem hx
      omega
    have hq2 : q.parts = {2} := by
      simpa [he0] using (Multiset.cons_erase h2).symm
    have hc : q.parts.count 2 = 1 := by rw [hq2]; simp
    exact hq 2 (by decide) hc
  have hall1 : ∀ x ∈ q.parts, x = 1 := fun x hx ↦ by
    have hpos := q.parts_pos hx
    have hle := q.le_of_mem_parts hx
    have hne2 : x ≠ 2 := fun h ↦ hno2 (h ▸ hx)
    omega
  have hcard : q.parts.card = 2 := by
    have hmap : q.parts = q.parts.map (fun _ ↦ 1) :=
      (Multiset.map_id' q.parts).symm.trans (Multiset.map_congr rfl hall1)
    have hs : q.parts.sum = q.parts.card * 1 := by
      calc q.parts.sum = (q.parts.map (fun _ ↦ 1)).sum := congrArg Multiset.sum hmap
        _ = q.parts.card * 1 := by simp
    rw [q.parts_sum] at hs; omega
  exact Multiset.eq_replicate.mpr ⟨hcard, hall1⟩

/-- Concrete non-vacuity check: $\mathrm{pend}(3) = 2$ ($3$ and $1 + 1 + 1$ are the PEND
partitions of $3$). -/
theorem pend_three : pend 3 = 2 := by
  let p1 : { p : Nat.Partition 3 // IsPendPartition p } :=
    ⟨Nat.Partition.indiscrete 3, fun k hk ↦ by
      rw [Nat.Partition.indiscrete_parts (by decide), Multiset.count_singleton]
      split_ifs with h
      · subst h; exact absurd hk (by decide)
      · exact zero_ne_one⟩
  let p2 : { p : Nat.Partition 3 // IsPendPartition p } :=
    ⟨⟨Multiset.replicate 3 1, by simp, by simp⟩, fun k hk ↦ by
      rw [Multiset.count_replicate]
      split_ifs with h
      · subst h; exact absurd hk (by decide)
      · exact zero_ne_one⟩
  rw [pend_def]
  refine (Fintype.card_congr (α := { p : Nat.Partition 3 // IsPendPartition p }) (β := Bool)
    { toFun := fun ⟨q, _⟩ ↦ decide (3 ∈ q.parts)
      invFun := fun b ↦ if b then p1 else p2
      left_inv := fun ⟨q, hq⟩ ↦ by
        have hno2 : 2 ∉ q.parts := by
          intro h2
          have hsum : (q.parts.erase 2).sum = 1 := by
            have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
            rw [Multiset.sum_cons, q.parts_sum] at hs
            omega
          have h1mem : 1 ∈ q.parts.erase 2 := by
            by_contra h1
            have hge2 : ∀ x ∈ q.parts.erase 2, 2 ≤ x := fun x hx ↦ by
              have hpos := q.parts_pos (Multiset.mem_of_mem_erase hx)
              have hne1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
              omega
            have hne0 : q.parts.erase 2 ≠ 0 := fun h0 ↦ by simp [h0] at hsum
            obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne0
            have hx2 := hge2 x hx
            have hle := Multiset.le_sum_of_mem hx
            omega
          have he0 : (q.parts.erase 2).erase 1 = 0 := by
            have hsum' : ((q.parts.erase 2).erase 1).sum = 0 := by
              have hs := congrArg Multiset.sum (Multiset.cons_erase h1mem)
              rw [Multiset.sum_cons, hsum] at hs
              omega
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro x hx
            have hpos := q.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
            have hle := Multiset.le_sum_of_mem hx
            omega
          have hq21 : q.parts = {2, 1} := by
            have h1 := Multiset.cons_erase h1mem
            rw [he0] at h1
            have h2' := Multiset.cons_erase h2
            rw [← h1] at h2'
            simpa using h2'.symm
          have hc : q.parts.count 2 = 1 := by rw [hq21]; simp
          exact hq 2 (by decide) hc
        by_cases h3 : 3 ∈ q.parts
        · simp only [h3, decide_true, ↓reduceIte]
          refine Subtype.ext (Nat.Partition.ext ?_)
          have he0 : q.parts.erase 3 = 0 := by
            have hsum : (q.parts.erase 3).sum = 0 := by
              have hs := congrArg Multiset.sum (Multiset.cons_erase h3)
              rw [Multiset.sum_cons, q.parts_sum] at hs
              omega
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro x hx
            have hpos := q.parts_pos (Multiset.mem_of_mem_erase hx)
            have hle := Multiset.le_sum_of_mem hx
            omega
          simpa [p1, Nat.Partition.indiscrete_parts, he0] using (Multiset.cons_erase h3)
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine Subtype.ext (Nat.Partition.ext ?_)
          have hall1 : ∀ x ∈ q.parts, x = 1 := fun x hx ↦ by
            have hpos := q.parts_pos hx
            have hle := q.le_of_mem_parts hx
            have hne2 : x ≠ 2 := fun h ↦ hno2 (h ▸ hx)
            have hne3 : x ≠ 3 := fun h ↦ h3 (h ▸ hx)
            omega
          have hcard : q.parts.card = 3 := by
            have hmap : q.parts = q.parts.map (fun _ ↦ 1) :=
              (Multiset.map_id' q.parts).symm.trans (Multiset.map_congr rfl hall1)
            have hs : q.parts.sum = q.parts.card * 1 := by
              calc q.parts.sum = (q.parts.map (fun _ ↦ 1)).sum := congrArg Multiset.sum hmap
                _ = q.parts.card * 1 := by simp
            rw [q.parts_sum] at hs; omega
          exact (Multiset.eq_replicate.mpr ⟨hcard, hall1⟩).symm
      right_inv := fun b ↦ by
        cases b <;> simp [p1, p2, Nat.Partition.indiscrete_parts] }).trans Fintype.card_bool

private lemma notMem_range_pentagonal_three_four {k : ℕ} (hk : k = 3 ∨ k = 4) :
    k ∉ Set.range pentagonal := by
  rintro ⟨m, hm⟩
  have h2 := two_mul_natCast_pentagonal m
  rw [hm] at h2
  rcases (by omega : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m) with
    h | rfl | rfl | rfl | h <;> rcases hk with rfl | rfl <;> norm_num at h2 <;> nlinarith

private lemma coeff_fSeries_zero_int (r : ℕ) (hr : r ≠ 0) : coeff 0 (fSeries ℤ r hr) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_fSeries]

private lemma coeff_fSeries_self_int (r : ℕ) (hr : r ≠ 0) : coeff r (fSeries ℤ r hr) = -1 := by
  have hp1 : pentagonal 1 = 1 := by rw [pentagonal_def]; decide
  rw [fSeries_def]; conv_lhs => arg 1; rw [← mul_one r]
  rw [coeff_expand_mul r hr, ← hp1, coeff_pentagonalSeries_pentagonal]; decide

private lemma coeff_fSeries_lt_int {d r : ℕ} (hd : 1 ≤ d) (hdr : d < r) :
    coeff d (fSeries ℤ r (by omega)) = 0 := by
  rw [fSeries_def]
  exact coeff_expand_of_not_dvd r (by omega) _ (Nat.not_dvd_of_pos_of_lt (by omega) hdr)

private lemma coeff_fSeries_one_two_int : coeff 2 (fSeries ℤ 1) = -1 := by
  have hp2 : pentagonal (-1) = 2 := by rw [pentagonal_def]; decide
  rw [fSeries_one_eq_pentagonal, ← hp2, coeff_pentagonalSeries_pentagonal]; decide

private lemma coeff_fSeries_one_three_int : coeff 3 (fSeries ℤ 1) = 0 := by
  rw [fSeries_one_eq_pentagonal]
  exact coeff_pentagonalSeries_eq_zero ℤ (notMem_range_pentagonal_three_four (Or.inl rfl))

private lemma coeff_fSeries_one_four_int : coeff 4 (fSeries ℤ 1) = 0 := by
  rw [fSeries_one_eq_pentagonal]
  exact coeff_pentagonalSeries_eq_zero ℤ (notMem_range_pentagonal_three_four (Or.inr rfl))

private lemma coeff_fSeries_two_three_int : coeff 3 (fSeries ℤ 2 (by decide)) = 0 := by
  rw [fSeries_def]
  exact coeff_expand_of_not_dvd 2 (by decide) _ (by decide)

private lemma coeff_fSeries_two_four_int : coeff 4 (fSeries ℤ 2 (by decide)) = -1 := by
  have hp2 : pentagonal (-1) = 2 := by rw [pentagonal_def]; decide
  rw [fSeries_def]; conv_lhs => arg 1; rw [show (4 : ℕ) = 2 * 2 by decide]
  rw [coeff_expand_mul 2 (by decide), ← hp2, coeff_pentagonalSeries_pentagonal]; decide

private lemma coeff_mul_range_int {f g : ℤ⟦X⟧} (k : ℕ) :
    coeff k (f * g) = ∑ i ∈ Finset.range (k + 1), coeff i f * coeff (k - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g) k

/-- Concrete non-vacuity check: $\mathrm{pend}(4) = 3$ ($3 + 1$, $2 + 2$, and $1 + 1 + 1 + 1$). -/
theorem pend_four : pend 4 = 3 := by
  have hc := congrArg (coeff 4) pendSeries_mul_fSeries_int
  simp only [mul_assoc] at hc
  simp only [coeff_mul_range_int, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_self, Nat.sub_zero, show (4 - 1 : ℕ) = 3 by decide,
    show (4 - 2 : ℕ) = 2 by decide, show (4 - 3 : ℕ) = 1 by decide,
    coeff_pendSeries, pend_zero, pend_one, pend_two, pend_three,
    coeff_fSeries_zero_int, coeff_fSeries_self_int,
    coeff_fSeries_one_two_int, coeff_fSeries_one_three_int, coeff_fSeries_one_four_int,
    coeff_fSeries_two_three_int, coeff_fSeries_two_four_int,
    coeff_fSeries_lt_int (d := 1) (r := 2) le_rfl (by decide),
    coeff_fSeries_lt_int (d := 1) (r := 4) le_rfl (by decide),
    coeff_fSeries_lt_int (d := 2) (r := 4) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 3) (r := 4) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 1) (r := 6) le_rfl (by decide),
    coeff_fSeries_lt_int (d := 2) (r := 6) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 3) (r := 6) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 4) (r := 6) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 1) (r := 12) le_rfl (by decide),
    coeff_fSeries_lt_int (d := 2) (r := 12) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 3) (r := 12) (by decide) (by decide),
    coeff_fSeries_lt_int (d := 4) (r := 12) (by decide) (by decide)] at hc
  norm_num at hc; omega

end NonVacuity

end Papers.arxiv_2308_09999
