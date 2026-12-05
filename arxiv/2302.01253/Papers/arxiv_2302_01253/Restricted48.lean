module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.ParityCombinatorics
public import Papers.arxiv_2302_01253.QuintupleRestricted

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mod-$48$ Restricted Partition Identities ($c(n)$ and $d(n)$)

This module proves Theorem 1.5 and Corollaries 1.6 and 1.7 of Cristina Ballantine and Mircea Merca,
"$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities"
(`arXiv:2302.01253v1`), establishing the generating-function and linear identities connecting
$c(n)$, $d(n)$, $Q_2(n)$, $b_6(n)$, $b_{6,e}(n)$, $b_{6,o}(n)$, $b_{6,ee}(n)$, and $b_{6,eo}(n)$
via Watson's quintuple product identity (`watson_quintuple_product_X`).

## Main declarations

- **Generating-function identities for $c(n)$ and $d(n)$**:
  `cSeries_mul_pentagonalSeries_eq_tprod`, `cSeries_mul_pentagonalSeries_eq_tsum`,
  `dSeries_mul_pentagonalSeries_eq_tprod`, `dSeries_mul_pentagonalSeries_eq_tsum`,
  `cSeries_sub_X_sq_mul_dSeries`, `cSeries_add_X_sq_mul_dSeries`.
- **Linear identities for $Q_2(n)$ and $b_6(n)$**:
  `q2_eq_cCount_sub_dInt`, `dInt_sub_two_le_cCount`, `q2_eq_cCount_sub_dInt_nat`,
  `q2_eq_cCount_sub_dCount`, `b6_eq_cCount_add_dInt`, `b6_eq_cCount_add_dCount`.
- **Combinatorial parity interpretations**:
  `b6e_eq_cCount_or_dInt`, `b6e_of_even`, `b6e_of_odd`, `b6o_eq_cCount_or_dInt`, `b6o_of_odd`,
  `b6o_of_even`, `cCount_eq_b6ee`, `dCount_eq_b6eo_add_two`, `b6eo_eq_dInt`,
  `cCount_seven`, `dCount_five`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 297–303 (Theorem 1.5, `\label{Th:3}`): `q2_eq_cCount_sub_dInt`, `dInt_sub_two_le_cCount`,
  `q2_eq_cCount_sub_dInt_nat`, `q2_eq_cCount_sub_dCount`, `b6_eq_cCount_add_dInt`,
  `b6_eq_cCount_add_dCount`.
- Lines 307–319 (Corollary 1.6, `\label{Cor 1.5}`): `b6e_eq_cCount_or_dInt`, `b6e_of_even`,
  `b6e_of_odd`, `b6o_eq_cCount_or_dInt`, `b6o_of_odd`, `b6o_of_even`.
- Lines 349–357 (Corollary 1.7): `cCount_eq_b6ee`, `dCount_eq_b6eo_add_two`, `b6eo_eq_dInt`,
  `cCount_seven`, `dCount_five`.
- Lines 634–682 (Section 4): `cSeries_mul_pentagonalSeries_eq_tprod`,
  `cSeries_mul_pentagonalSeries_eq_tsum`, `dSeries_mul_pentagonalSeries_eq_tprod`,
  `dSeries_mul_pentagonalSeries_eq_tsum`, `cSeries_sub_X_sq_mul_dSeries`,
  `cSeries_add_X_sq_mul_dSeries`.

## Formalization notes

None.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Generating Functions for $c(n)$ and $d(n)$ via Watson's Quintuple Product -/

private lemma restricted_series_mul_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {P : ℕ → Prop} [DecidablePred P] :
    PowerSeries.mk (fun n : ℕ ↦ (#(Nat.Partition.restricted n P) : R)) *
        PowerSeries.pentagonalSeries R =
      ∏' i : ℕ, if P (i + 1) then 1 else 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1) := by
  let f : ℕ → ℕ → R := fun i _ ↦ if P i then 1 else 0
  have hterm_summable : ∀ i : ℕ, Summable fun j : ℕ ↦
      f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := fun i ↦ by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
    refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    have hlt : d < (i + 1) * (j + 1) := by nlinarith
    simp [PowerSeries.coeff_X_pow, hlt.ne]
  have hgen : PowerSeries.mk (fun n : ℕ ↦ (#(Nat.Partition.restricted n P) : R)) =
      ∏' i : ℕ, (1 + ∑' j : ℕ, f (i + 1) (j + 1) •
        (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) := by
    have hprod := Nat.Partition.hasProd_genFun f (R := R)
    convert hprod.tprod_eq.symm using 2; ext n
    rw [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun, Nat.Partition.restricted,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f,
      Finset.prod_boole, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Multiset.mem_toFinset]
  have hfac : ∀ i : ℕ,
      (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) =
        if P (i + 1) then 1 else 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1) := by
    intro i; by_cases hP : P (i + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]
      let g : R⟦X⟧ := PowerSeries.mk fun k ↦ if (i + 1) ∣ k then (1 : R) else 0
      have hgeom : (1 + ∑' j : ℕ, f (i + 1) (j + 1) •
          (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = g := by
        ext k
        rw [map_add, (hterm_summable i).map_tsum _
          (PowerSeries.WithPiTopology.continuous_coeff R k), PowerSeries.coeff_one,
          PowerSeries.coeff_mk]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp only [dvd_zero, ↓reduceIte]
          have h0 : ∀ j : ℕ, PowerSeries.coeff 0
              (f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := fun j ↦ by
            have hne : (0 : ℕ) ≠ (i + 1) * (j + 1) := (Nat.mul_pos (Nat.succ_pos i)
              (Nat.succ_pos j)).ne
            simp [PowerSeries.coeff_X_pow, hne]
          simp [h0]
        · simp only [hk0.ne', ↓reduceIte, zero_add]
          by_cases hd : (i + 1) ∣ k
          · obtain ⟨q, hq⟩ := hd
            have hqpos : 0 < q := by
              rcases Nat.eq_zero_or_pos q with rfl | hqp
              · simp at hq; omega
              · exact hqp
            obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
            rw [hq, tsum_eq_single q']
            · simp [f, hP]
            · intro j hj; have hne : (i + 1) * (q' + 1) ≠ (i + 1) * (j + 1) := fun heq ↦
                hj (Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) heq)).symm
              simp [PowerSeries.coeff_X_pow, hne]
          · have h0 : ∀ j : ℕ, PowerSeries.coeff k (f (i + 1) (j + 1) •
                (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := fun j ↦ by
              have hne : k ≠ (i + 1) * (j + 1) := fun heq ↦ hd ⟨j + 1, heq⟩
              simp [PowerSeries.coeff_X_pow, hne]
            simp [hd, h0]
      rw [hgeom]; ext k
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, mul_comm g ((PowerSeries.X : R⟦X⟧) ^ _)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [g]
      · simp only [hk.ne', ↓reduceIte]; rcases lt_or_ge k (i + 1) with hlt | hge
        · have hnd : ¬ (i + 1) ∣ k := Nat.not_dvd_of_pos_of_lt hk hlt
          rw [PowerSeries.coeff_X_pow_mul']
          simp [g, hnd, not_le_of_gt hlt]
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
          rw [add_comm (i + 1) r, PowerSeries.coeff_X_pow_mul]
          by_cases hd : (i + 1) ∣ r
          · have hd' : (i + 1) ∣ r + (i + 1) := dvd_add hd dvd_rfl
            simp [g, hd, hd']
          · have hd' : ¬ (i + 1) ∣ r + (i + 1) := fun h ↦
              hd ((Nat.dvd_add_left dvd_rfl).mp h)
            simp [g, hd, hd']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP]
      have h0 : (1 + ∑' j : ℕ, f (i + 1) (j + 1) •
          (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
        simp [f, hP]
      rw [h0, one_mul]
  have hf_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left, PowerSeries.X_pow_dvd_iff]; intro k hk
      rw [(hterm_summable i).map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R k)]
      have h0 : ∀ j : ℕ, PowerSeries.coeff k
          (f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := fun j ↦ by
        have hlt : k < (i + 1) * (j + 1) := by nlinarith
        simp [PowerSeries.coeff_X_pow, hlt.ne]
      simp [h0]⟩
  have hg_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
  rw [hgen, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
    PowerSeries.tprod_mul_tprod hf_dvd hg_dvd]
  exact tprod_congr hfac

private lemma tprod_ite_mod48_eq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (P : ℕ → Prop) [DecidablePred P] (hP48 : ∀ m, P m ↔ P (m % 48))
    (S : Finset ℕ) (hS : S = (Finset.Icc 1 48).filter (fun m ↦ ¬ P m)) :
    (∏' i : ℕ, if P (i + 1) then (1 : R⟦X⟧) else 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) =
      ∏ m ∈ S, ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + m)) := by
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 48)
    (g := fun i : ℕ ↦ if P (i + 1) then (1 : R⟦X⟧)
      else 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1))
    fun d ↦ ⟨d, fun i hi ↦ by
      split_ifs
      · simp
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (Nat.succ_le_succ hi))⟩
  rw [hsplit]
  have hterm : ∀ r ∈ Finset.range 48,
      (∏' k : ℕ, (if P (48 * k + r + 1) then (1 : R⟦X⟧)
          else 1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + r + 1))) =
        if P (r + 1) then 1 else ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + (r + 1))) :=
    fun r _ ↦ by
      have hPe : ∀ k : ℕ, P (48 * k + r + 1) ↔ P (r + 1) := fun k ↦ by
        rw [hP48 (48 * k + r + 1), hP48 (r + 1),
          show (48 * k + r + 1) % 48 = (r + 1) % 48 by omega]
      simp_rw [hPe]
      split_ifs
      · exact tprod_one
      · exact tprod_congr fun k ↦ by rw [add_assoc]
  rw [Finset.prod_congr rfl hterm]
  let f : ℕ → R⟦X⟧ := fun m ↦ ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + m))
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range 48) (fun r ↦ P (r + 1))]
  have h1 : (∏ r ∈ (Finset.range 48).filter (fun r ↦ P (r + 1)),
      if P (r + 1) then (1 : R⟦X⟧) else f (r + 1)) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
  have h2 : (∏ r ∈ (Finset.range 48).filter (fun r ↦ ¬ P (r + 1)),
      if P (r + 1) then (1 : R⟦X⟧) else f (r + 1)) =
      ∏ r ∈ (Finset.range 48).filter (fun r ↦ ¬ P (r + 1)), f (r + 1) :=
    Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
  rw [h1, h2, one_mul, hS]
  refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr ⊢
    exact ⟨⟨by omega, by omega⟩, hr.2⟩
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hm.1.1]; exact hm.2
  · intro r _; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm; omega

private lemma tprod_one_sub_twenty_four_pair (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + r))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + (24 + r)))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + r)) := by
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
    (g := fun j : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (24 * j + r))
    fun d ↦ ⟨d + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by nlinarith))⟩
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  rw [hsplit]; congr 1
  · congr 1; funext k; congr 2; ring
  · congr 1; funext k; congr 2; ring

private lemma tprod_one_sub_twenty_four_pair_48 (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1))) := by
  have heq : (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 24)) :=
    tprod_congr fun k ↦ by congr 2
  rw [heq]
  exact tprod_one_sub_twenty_four_pair R 24

private lemma isAllowedC_mod_48 (m : ℕ) : IsAllowedC m ↔ IsAllowedC (m % 48) := by
  simp only [isAllowedC_def, Nat.mod_mod]

private lemma isAllowedD_mod_48 (m : ℕ) : IsAllowedD m ↔ IsAllowedD (m % 48) := by
  simp only [isAllowedD_def, Nat.mod_mod]

private lemma filter_not_isAllowedC_Icc :
    ((Finset.Icc 1 48).filter fun m ↦ ¬ IsAllowedC m) = {2, 20, 22, 24, 26, 28, 46, 48} := by
  decide

private lemma filter_not_isAllowedD_Icc :
    ((Finset.Icc 1 48).filter fun m ↦ ¬ IsAllowedD m) = {4, 10, 14, 24, 34, 38, 44, 48} := by
  decide

/-- Infinite-product formula for $(\sum_{n \ge 0} c(n) X^n) (X; X)_\infty$ via Watson's quintuple
product:
$$\Bigl(\sum_{n = 0}^{\infty} c(n) X^n\Bigr) (X; X)_\infty
  = (X^2, X^{22}, X^{24}; X^{24})_\infty \, (X^{20}, X^{28}; X^{48})_\infty.$$ -/
theorem cSeries_mul_pentagonalSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    cSeries R * PowerSeries.pentagonalSeries R =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 2))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 22))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 20))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 28))) := by
  have hc : cSeries R = PowerSeries.mk fun n : ℕ ↦ (#(Nat.Partition.restricted n IsAllowedC) : R) :=
    rfl
  rw [hc, restricted_series_mul_pentagonalSeries,
    tprod_ite_mod48_eq R IsAllowedC isAllowedC_mod_48 _ filter_not_isAllowedC_Icc]
  have hprod : (∏ m ∈ ({2, 20, 22, 24, 26, 28, 46, 48} : Finset ℕ),
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + m)))) =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 2))) *
        ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 20))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 22))) *
            ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
              ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 26))) *
                ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 28))) *
                  ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 46))) *
                    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48))))))))) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  erw [hprod]
  have h2 := tprod_one_sub_twenty_four_pair R 2
  have h22 := tprod_one_sub_twenty_four_pair R 22
  have h24 := tprod_one_sub_twenty_four_pair_48 R
  calc
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 2))) *
        ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 20))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 22))) *
            ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
              ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 26))) *
                ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 28))) *
                  ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 46))) *
                    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48)))))))))
      = ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 2))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 26)))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 22))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 46)))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 20))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 28))) := by ring
    _ = _ := by rw [h2, h22, h24]

/-- Infinite-series formula for $(\sum_{n \ge 0} c(n) X^n) (X; X)_\infty$:
$$\Bigl(\sum_{n = 0}^{\infty} c(n) X^n\Bigr) (X; X)_\infty
  = \sum_{n = -\infty}^{\infty} \bigl(X^{6 n (6 n + 1)} - X^{(6 n + 1)(6 n + 2)}\bigr).$$ -/
theorem cSeries_mul_pentagonalSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    cSeries R * PowerSeries.pentagonalSeries R =
      ∑' n : ℤ, ((PowerSeries.X : R⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
        (PowerSeries.X : R⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat) := by
  rw [cSeries_mul_pentagonalSeries_eq_tprod]
  have hw := watson_quintuple_product_X R (M := 24) (L := 2) (by decide) (by decide)
  rw [show 24 - 2 = 22 by rfl, show 2 * 24 = 48 by rfl, show 24 + 2 * 2 = 28 by rfl,
    show 24 - 2 * 2 = 20 by rfl] at hw
  have hlhs :
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 2))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 22))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 20))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 28))) =
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 2))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 22))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 28))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 20))) := by ring
  rw [hlhs, hw]
  refine tsum_congr fun n ↦ ?_
  have hpn := two_mul_natCast_pentagonal_neg n
  have he1 : ((24 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) - 3 * ((2 : ℕ) : ℤ) * n =
      6 * n * (6 * n + 1) := by
    change 24 * (pentagonal (-n) : ℤ) - 3 * 2 * n = _; linarith
  have he2 : ((24 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) + ((2 : ℕ) : ℤ) * (3 * n + 1) =
      (6 * n + 1) * (6 * n + 2) := by
    change 24 * (pentagonal (-n) : ℤ) + 2 * (3 * n + 1) = _; linarith
  rw [he1, he2]

/-- Infinite-product formula for $(\sum_{n \ge 0} d(n) X^n) (X; X)_\infty$ via Watson's quintuple
product:
$$\Bigl(\sum_{n = 0}^{\infty} d(n) X^n\Bigr) (X; X)_\infty
  = (X^{10}, X^{14}, X^{24}; X^{24})_\infty \, (X^4, X^{44}; X^{48})_\infty.$$ -/
theorem dSeries_mul_pentagonalSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    dSeries R * PowerSeries.pentagonalSeries R =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 10))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 14))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 4))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 44))) := by
  have hd : dSeries R = PowerSeries.mk fun n : ℕ ↦ (#(Nat.Partition.restricted n IsAllowedD) : R) :=
    rfl
  rw [hd, restricted_series_mul_pentagonalSeries,
    tprod_ite_mod48_eq R IsAllowedD isAllowedD_mod_48 _ filter_not_isAllowedD_Icc]
  have hprod : (∏ m ∈ ({4, 10, 14, 24, 34, 38, 44, 48} : Finset ℕ),
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + m)))) =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 4))) *
        ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 10))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 14))) *
            ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
              ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 34))) *
                ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 38))) *
                  ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 44))) *
                    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48))))))))) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  erw [hprod]
  have h10 := tprod_one_sub_twenty_four_pair R 10
  have h14 := tprod_one_sub_twenty_four_pair R 14
  have h24 := tprod_one_sub_twenty_four_pair_48 R
  calc
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 4))) *
        ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 10))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 14))) *
            ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
              ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 34))) *
                ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 38))) *
                  ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 44))) *
                    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48)))))))))
      = ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 10))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 34)))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 14))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 38)))) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 24))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 48)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 4))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 44))) := by ring
    _ = _ := by rw [h10, h14, h24]

/-- Infinite-series formula for $(\sum_{n \ge 0} d(n) X^n) (X; X)_\infty$:
$$\Bigl(\sum_{n = 0}^{\infty} d(n) X^n\Bigr) (X; X)_\infty
  = \sum_{n = -\infty}^{\infty} \bigl(X^{6 n (6 n - 3)} - X^{(6 n + 2)(6 n + 5)}\bigr).$$ -/
theorem dSeries_mul_pentagonalSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    dSeries R * PowerSeries.pentagonalSeries R =
      ∑' n : ℤ, ((PowerSeries.X : R⟦X⟧) ^ (6 * n * (6 * n - 3)).toNat -
        (PowerSeries.X : R⟦X⟧) ^ ((6 * n + 2) * (6 * n + 5)).toNat) := by
  rw [dSeries_mul_pentagonalSeries_eq_tprod]
  have hw := watson_quintuple_product_X R (M := 24) (L := 10) (by decide) (by decide)
  rw [show 24 - 10 = 14 by rfl, show 2 * 24 = 48 by rfl, show 24 + 2 * 10 = 44 by rfl,
    show 24 - 2 * 10 = 4 by rfl] at hw
  have hlhs :
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 10))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 14))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 4))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 44))) =
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 10))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * k + 14))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (24 * (k + 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 44))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (48 * k + 4))) := by ring
  rw [hlhs, hw]
  refine tsum_congr fun n ↦ ?_
  have hpn := two_mul_natCast_pentagonal_neg n
  have he1 : ((24 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) - 3 * ((10 : ℕ) : ℤ) * n =
      6 * n * (6 * n - 3) := by
    change 24 * (pentagonal (-n) : ℤ) - 3 * 10 * n = _; linarith
  have he2 : ((24 : ℕ) : ℤ) * (pentagonal (-n) : ℤ) + ((10 : ℕ) : ℤ) * (3 * n + 1) =
      (6 * n + 2) * (6 * n + 5) := by
    change 24 * (pentagonal (-n) : ℤ) + 10 * (3 * n + 1) = _; linarith
  rw [he1, he2]

/-! ### 2. Linear Relations Among $c(n)$, $d(n)$, $Q_2(n)$, and $b_6(n)$ -/

private lemma nonneg_six_mul_sub_three (n : ℤ) : 0 ≤ 6 * n * (6 * n - 3) := by
  rcases le_or_gt n 0 with hn | hn; · nlinarith
  · have : 1 ≤ n := by omega
    nlinarith

private lemma nonneg_six_mul_add_two_add_five (n : ℤ) : 0 ≤ (6 * n + 2) * (6 * n + 5) := by
  rcases le_or_gt n (-1) with hn | hn; · nlinarith
  · have : 0 ≤ n := by omega
    nlinarith

private lemma summable_of_Icc_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    (g : ℤ → R⟦X⟧)
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    Summable g := by
  choose B hB using hg
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(B d : ℤ)) (B d)) fun n hn ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  have hgt : (B d : ℤ) < |n| := by
    rcases hn with h | h
    · have : n ≤ 0 := by omega
      rw [abs_of_nonpos this]; omega
    · have : 0 ≤ n := by omega
      rw [abs_of_nonneg this]; omega
  exact PowerSeries.X_pow_dvd_iff.mp (hB d n hgt) d (Nat.lt_succ_self d)

private lemma dvd_Icc_tail_sum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (g : ℤ → R⟦X⟧)
    (hg : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n)
    (d B : ℕ) (hB : ∀ n : ℤ, (B : ℤ) < |n| → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g n) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∑' n : ℤ, g n) - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, g n := by
  have hsum : Summable g := summable_of_Icc_X_pow_dvd g hg
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, sub_eq_zero, hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R k)]
  set M := max (hg k).choose B
  have htsum : (∑' n : ℤ, PowerSeries.coeff k (g n)) =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M, PowerSeries.coeff k (g n) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hgt : ((hg k).choose : ℤ) < |n| := by
      rcases hn with h | h
      · have hnp : n ≤ 0 := by omega
        have hle : (hg k).choose ≤ M := le_max_left _ _
        rw [abs_of_nonpos hnp]; omega
      · have hnn : 0 ≤ n := by omega
        have hle : (hg k).choose ≤ M := le_max_left _ _
        rw [abs_of_nonneg hnn]; omega
    exact PowerSeries.X_pow_dvd_iff.mp ((hg k).choose_spec n hgt) k (Nat.lt_succ_self k)
  rw [htsum, map_sum]
  have hBM : -(M : ℤ) ≤ -(B : ℤ) := Int.neg_le_neg (Int.ofNat_le.mpr (le_max_right _ _))
  have hBM' : (B : ℤ) ≤ M := Int.ofNat_le.mpr (le_max_right _ _)
  refine (Finset.sum_subset (Finset.Icc_subset_Icc hBM hBM') fun n _ hn ↦ ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  have hgt : (B : ℤ) < |n| := by
    rcases hn with h | h
    · have hnp : n ≤ 0 := by omega
      rw [abs_of_nonpos hnp]; omega
    · have hnn : 0 ≤ n := by omega
      rw [abs_of_nonneg hnn]; omega
  exact PowerSeries.X_pow_dvd_iff.mp (hB n hgt) k hk

private lemma sum_Icc_even_add_neg_odd {A : Type*} [AddCommMonoid A] (h : ℤ → A) (B : ℕ) :
    (∑ n ∈ Finset.Icc (-(B : ℤ)) B, h (2 * n)) +
        (∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B, h (-2 * n - 1)) =
      ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1), h m := by
  classical
  have he : (∑ n ∈ Finset.Icc (-(B : ℤ)) B, h (2 * n)) =
      ∑ m ∈ (Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1)).filter
        (fun m : ℤ ↦ m % 2 = 0), h m := by
    refine Finset.sum_nbij' (fun n : ℤ ↦ 2 * n) (fun m : ℤ ↦ m / 2) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n hn; simp only [Finset.mem_Icc, Finset.mem_filter] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro n _; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm; omega
  have ho : (∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B, h (-2 * n - 1)) =
      ∑ m ∈ (Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1)).filter
        (fun m : ℤ ↦ ¬ m % 2 = 0), h m := by
    refine Finset.sum_nbij' (fun n : ℤ ↦ -2 * n - 1) (fun m : ℤ ↦ -(m + 1) / 2)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n hn; simp only [Finset.mem_Icc, Finset.mem_filter] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro n _; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm; omega
  rw [he, ho, Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1)) (p := fun m : ℤ ↦ m % 2 = 0)]

private lemma six_mul_exponents (n : ℤ) :
    (6 * n * (6 * n + 1)).toNat = (3 * (-2 * n) * (3 * (-2 * n) - 1)).toNat ∧
      ((6 * n + 1) * (6 * n + 2)).toNat = ((3 * (2 * n) + 1) * (3 * (2 * n) + 2)).toNat ∧
      (2 + (6 * (-n) * (6 * (-n) - 3)).toNat) =
        ((3 * (2 * n) + 1) * (3 * (2 * n) + 2)).toNat ∧
      (2 + ((6 * n + 2) * (6 * n + 5)).toNat) =
        (3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1)).toNat := by
  have h1 : (6 * n * (6 * n + 1)).toNat = (3 * (-2 * n) * (3 * (-2 * n) - 1)).toNat :=
    congrArg Int.toNat (by ring)
  have h2 : ((6 * n + 1) * (6 * n + 2)).toNat = ((3 * (2 * n) + 1) * (3 * (2 * n) + 2)).toNat :=
    congrArg Int.toNat (by ring)
  have h3 : (2 + (6 * (-n) * (6 * (-n) - 3)).toNat) =
      ((3 * (2 * n) + 1) * (3 * (2 * n) + 2)).toNat := by
    have hnn := nonneg_six_mul_sub_three (-n)
    have hnn2 : 0 ≤ (3 * (2 * n) + 1) * (3 * (2 * n) + 2) := by
      rcases le_or_gt n (-1) with h | h <;> nlinarith
    have hz : ((2 + (6 * (-n) * (6 * (-n) - 3)).toNat : ℕ) : ℤ) =
        (3 * (2 * n) + 1) * (3 * (2 * n) + 2) := by
      rw [Nat.cast_add, Int.toNat_of_nonneg hnn]; ring
    exact Int.ofNat.inj (hz.trans (Int.toNat_of_nonneg hnn2).symm)
  have h4 : (2 + ((6 * n + 2) * (6 * n + 5)).toNat) =
      (3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1)).toNat := by
    have hnn := nonneg_six_mul_add_two_add_five n
    have hnn2 : 0 ≤ 3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1) := by
      rcases le_or_gt n (-1) with h | h <;> nlinarith
    have hz : ((2 + ((6 * n + 2) * (6 * n + 5)).toNat : ℕ) : ℤ) =
        3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1) := by
      rw [Nat.cast_add, Int.toNat_of_nonneg hnn]; ring
    exact Int.ofNat.inj (hz.trans (Int.toNat_of_nonneg hnn2).symm)
  exact ⟨h1, h2, h3, h4⟩

private lemma two_add_mul_tsum_dSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (PowerSeries.X : R⟦X⟧) ^ 2 * (dSeries R * PowerSeries.pentagonalSeries R) =
      ∑' n : ℤ, ((PowerSeries.X : R⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) -
        (PowerSeries.X : R⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat)) := by
  rw [dSeries_mul_pentagonalSeries_eq_tsum]
  have h_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        ((PowerSeries.X : R⟦X⟧) ^ (6 * n * (6 * n - 3)).toNat -
          (PowerSeries.X : R⟦X⟧) ^ ((6 * n + 2) * (6 * n + 5)).toNat) := fun d ↦
    ⟨d + 2, fun n hn ↦ by
      have h1 : (d + 1 : ℤ) ≤ 6 * n * (6 * n - 3) := by
        rcases le_or_gt n 0 with h | h
        · have : n ≤ -(d + 3 : ℤ) := by
            have := abs_of_nonpos h; omega
          nlinarith
        · have : (d + 3 : ℤ) ≤ n := by
            have := abs_of_pos h; omega
          nlinarith
      have h2 : (d + 1 : ℤ) ≤ (6 * n + 2) * (6 * n + 5) := by
        rcases le_or_gt n 0 with h | h
        · have : n ≤ -(d + 3 : ℤ) := by
            have := abs_of_nonpos h; omega
          nlinarith
        · have : (d + 3 : ℤ) ≤ n := by
            have := abs_of_pos h; omega
          nlinarith
      exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))⟩
  have h_dvd2 : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        ((PowerSeries.X : R⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) -
          (PowerSeries.X : R⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat)) := fun d ↦
    ⟨(h_dvd d).choose, fun n hn ↦ by
      rw [pow_add (PowerSeries.X : R⟦X⟧) 2, pow_add (PowerSeries.X : R⟦X⟧) 2]
      have hpow :
          (PowerSeries.X : R⟦X⟧) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (6 * n * (6 * n - 3)).toNat -
            (PowerSeries.X : R⟦X⟧) ^ 2 *
              (PowerSeries.X : R⟦X⟧) ^ ((6 * n + 2) * (6 * n + 5)).toNat =
          (PowerSeries.X : R⟦X⟧) ^ 2 *
            ((PowerSeries.X : R⟦X⟧) ^ (6 * n * (6 * n - 3)).toNat -
              (PowerSeries.X : R⟦X⟧) ^ ((6 * n + 2) * (6 * n + 5)).toNat) :=
        (mul_sub _ _ _).symm
      rw [hpow]
      exact dvd_mul_of_dvd_right ((h_dvd d).choose_spec n hn) _⟩
  ext k
  have hs1 := summable_of_Icc_X_pow_dvd _ h_dvd
  have hs2 := summable_of_Icc_X_pow_dvd _ h_dvd2
  rw [PowerSeries.coeff_X_pow_mul']
  rcases lt_or_ge k 2 with hk | hk
  · have hnot : ¬ 2 ≤ k := not_le_of_gt hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      hs2.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R k)]
    symm
    have hz : (fun n : ℤ ↦ PowerSeries.coeff k
        ((PowerSeries.X : R⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) -
          (PowerSeries.X : R⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat))) = fun _ ↦ 0 := by
      funext n
      rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_self]
    rw [hz, tsum_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      hs1.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R (k - 2)),
      hs2.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff R k)]
    refine tsum_congr fun n ↦ ?_
    rw [map_sub, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    have e1 : (k - 2 = (6 * n * (6 * n - 3)).toNat) ↔
        (k = 2 + (6 * n * (6 * n - 3)).toNat) := by omega
    have e2 : (k - 2 = ((6 * n + 2) * (6 * n + 5)).toNat) ↔
        (k = 2 + ((6 * n + 2) * (6 * n + 5)).toNat) := by omega
    simp only [e1, e2]

private lemma tprod_split_three_mul {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m₀ * (j + 1)))) =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * m₀ * k + m₀))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * m₀ * k + 2 * m₀))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * m₀ * (k + 1)))) := by
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun j : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (m₀ * (j + 1)))
    fun d ↦ ⟨d + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow _ ?_)
      nlinarith⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  rw [hsplit]; congr 1
  · congr 1
    · congr 1; funext k; congr 2; ring
    · congr 1; funext k; congr 2; ring
  · congr 1; funext k; congr 2; ring

private lemma tprod_split_two_six {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (b : ℕ) :
    (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * j + b))) =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + b))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + (6 + b)))) := by
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2)
    (g := fun j : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (6 * j + b))
    fun d ↦ ⟨d + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by nlinarith))⟩
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  rw [hsplit]; congr 1
  · congr 1; funext k; congr 2; ring
  · congr 1; funext k; congr 2; ring

private lemma tprod_one_sub_six_mul_six_add_six (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 2))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 4))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1)))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + 10))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + 2))) =
      (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1)))) *
        PowerSeries.pentagonalSeries R := by
  set X : R⟦X⟧ := PowerSeries.X
  set A2 := ∏' k : ℕ, (1 - X ^ (6 * k + 2))
  set A4 := ∏' k : ℕ, (1 - X ^ (6 * k + 4))
  set A6 := ∏' k : ℕ, (1 - X ^ (6 * (k + 1)))
  set B2 := ∏' k : ℕ, (1 - X ^ (12 * k + 2))
  set B4 := ∏' k : ℕ, (1 - X ^ (12 * k + 4))
  set B8 := ∏' k : ℕ, (1 - X ^ (12 * k + 8))
  set B10 := ∏' k : ℕ, (1 - X ^ (12 * k + 10))
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)
  set P2 := ∏' k : ℕ, (1 - X ^ (2 * (k + 1)))
  set P4 := ∏' k : ℕ, (1 - X ^ (4 * k + 2))
  set C6 := ∏' k : ℕ, (1 + X ^ (6 * (k + 1)))
  have hP2_eq : P2 = A2 * A4 * A6 := tprod_split_three_mul 2 (by decide)
  have hA2_split : A2 = B2 * B8 := tprod_split_two_six 2
  have hA4_split : A4 = B4 * B10 := tprod_split_two_six 4
  have hP2_E2 : P2 = E2 :=
    (PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)).symm
  have hP4_E4 : P4 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) = E2 :=
    PowerSeries.tprod_one_sub_four_add_two_mul_expand_four
  have h_e4 : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) =
      B4 * B8 * (∏' k : ℕ, (1 - X ^ (12 * (k + 1)))) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
    exact tprod_split_three_mul 4 (by decide)
  have hC6_A6 : A6 * C6 = ∏' k : ℕ, (1 - X ^ (12 * (k + 1))) := by
    rw [PowerSeries.tprod_mul_tprod
      (fun d ↦ ⟨d + 1, fun k hk ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩)
      (fun d ↦ ⟨d + 1, fun k hk ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩)]
    congr 1; funext k; rw [show 12 * (k + 1) = 6 * (k + 1) + 6 * (k + 1) by omega, pow_add]; ring
  have hE4_eq : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R) =
      B4 * B8 * (A6 * C6) := by rw [h_e4, hC6_A6]
  have hA6_u : IsUnit A6 := by
    have heq : A6 = ∏' k : ℕ, (1 - X ^ 6 * (X ^ 6) ^ k) :=
      tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add]; congr 2; omega
    rw [heq]
    exact PowerSeries.isUnit_tprod_one_sub_mul_pow
      (show PowerSeries.constantCoeff (X ^ 6) = 0 by simp [X])
      (show PowerSeries.constantCoeff (X ^ 6) = 0 by simp [X])
  have hodd_u : IsUnit (∏' k : ℕ, (1 - X ^ (2 * k + 1))) := by
    have heq : (∏' k : ℕ, (1 - X ^ (2 * k + 1))) = ∏' k : ℕ, (1 - X * (X ^ 2) ^ k) :=
      tprod_congr fun k ↦ by rw [← pow_mul, ← pow_succ']
    rw [heq]
    exact PowerSeries.isUnit_tprod_one_sub_mul_pow
      (show PowerSeries.constantCoeff X = 0 by simp [X])
      (show PowerSeries.constantCoeff (X ^ 2) = 0 by simp [X])
  have hB48_u : IsUnit (B4 * B8) := by
    have hb4 : IsUnit B4 := by
      have heq : B4 = ∏' k : ℕ, (1 - X ^ 4 * (X ^ 12) ^ k) :=
        tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add, add_comm]
      rw [heq]
      exact PowerSeries.isUnit_tprod_one_sub_mul_pow
        (show PowerSeries.constantCoeff (X ^ 4) = 0 by simp [X])
        (show PowerSeries.constantCoeff (X ^ 12) = 0 by simp [X])
    have hb8 : IsUnit B8 := by
      have heq : B8 = ∏' k : ℕ, (1 - X ^ 8 * (X ^ 12) ^ k) :=
        tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add, add_comm]
      rw [heq]
      exact PowerSeries.isUnit_tprod_one_sub_mul_pow
        (show PowerSeries.constantCoeff (X ^ 8) = 0 by simp [X])
        (show PowerSeries.constantCoeff (X ^ 12) = 0 by simp [X])
    exact hb4.mul hb8
  have hodd_eq : (∏' k : ℕ, (1 - X ^ (2 * k + 1))) * ((∏' k : ℕ, (1 + X ^ (2 * k + 1))) * C6 *
        PowerSeries.pentagonalSeries R) = P4 * C6 * PowerSeries.pentagonalSeries R := by
    have ho := PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd (R := R)
    calc
      (∏' k : ℕ, (1 - X ^ (2 * k + 1))) * ((∏' k : ℕ, (1 + X ^ (2 * k + 1))) * C6 *
          PowerSeries.pentagonalSeries R)
        = ((∏' k : ℕ, (1 + X ^ (2 * k + 1))) * (∏' k : ℕ, (1 - X ^ (2 * k + 1)))) * C6 *
            PowerSeries.pentagonalSeries R := by ring
      _ = P4 * C6 * PowerSeries.pentagonalSeries R := by rw [ho]
  have hP_eq : PowerSeries.pentagonalSeries R =
      (∏' k : ℕ, (1 - X ^ (2 * k + 1))) * E2 :=
    (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hE4_L : A6 * ((∏' k : ℕ, (1 - X ^ (2 * k + 1))) * (B4 * B8 * (A2 * A4 * A6 * B10 * B2))) =
      A6 * ((∏' k : ℕ, (1 - X ^ (2 * k + 1))) *
        (B4 * B8 * ((∏' k : ℕ, (1 + X ^ (2 * k + 1))) * C6 * PowerSeries.pentagonalSeries R))) := by
    calc
      A6 * ((∏' k : ℕ, (1 - X ^ (2 * k + 1))) * (B4 * B8 * (A2 * A4 * A6 * B10 * B2)))
        = (A2 * A4 * A6) * A6 * ((B4 * B10) * (B2 * B8)) *
            (∏' k : ℕ, (1 - X ^ (2 * k + 1))) := by ring
      _ = (A2 * A4 * A6) * (A2 * A4 * A6) * (∏' k : ℕ, (1 - X ^ (2 * k + 1))) := by
            rw [← hA4_split, ← hA2_split]; ring
      _ = E2 * E2 * (∏' k : ℕ, (1 - X ^ (2 * k + 1))) := by rw [← hP2_eq, hP2_E2]
      _ = E2 * ((∏' k : ℕ, (1 - X ^ (2 * k + 1))) * E2) := by ring
      _ = E2 * PowerSeries.pentagonalSeries R := by rw [← hP_eq]
      _ = (P4 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries R)) *
            PowerSeries.pentagonalSeries R := by rw [hP4_E4]
      _ = (B4 * B8 * A6) * (P4 * C6 * PowerSeries.pentagonalSeries R) := by rw [hE4_eq]; ring
      _ = A6 * ((∏' k : ℕ, (1 - X ^ (2 * k + 1))) *
            (B4 * B8 * ((∏' k : ℕ, (1 + X ^ (2 * k + 1))) * C6 *
              PowerSeries.pentagonalSeries R))) := by
            rw [← hodd_eq]; ring
  exact hB48_u.mul_left_cancel (hodd_u.mul_left_cancel (hA6_u.mul_left_cancel hE4_L))

private lemma q2Series_mul_pentagonalSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    q2Series R * PowerSeries.pentagonalSeries R =
      ∑' m : ℤ, ((PowerSeries.X : R⟦X⟧) ^ (3 * m * (3 * m - 1)).toNat -
        (PowerSeries.X : R⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2)).toNat) := by
  have hw := watson_quintuple_product_X R (M := 6) (L := 2) (by decide) (by decide)
  rw [show 6 - 2 = 4 by rfl, show 2 * 6 = 12 by rfl, show 6 + 2 * 2 = 10 by rfl,
    show 6 - 2 * 2 = 2 by rfl] at hw
  have hprod := tprod_one_sub_six_mul_six_add_six R
  have h6_eq : (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * k + 6))) =
      ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1))) :=
    tprod_congr fun k ↦ by congr 2
  rw [q2Series_eq_tprod_odd_mul_six, h6_eq, ← hprod, hw]
  refine tsum_congr fun m ↦ ?_
  have hpn := two_mul_natCast_pentagonal_neg m
  have he1 : ((6 : ℕ) : ℤ) * (pentagonal (-m) : ℤ) - 3 * ((2 : ℕ) : ℤ) * m =
      3 * m * (3 * m - 1) := by
    change 6 * (pentagonal (-m) : ℤ) - 3 * 2 * m = _; linarith
  have he2 : ((6 : ℕ) : ℤ) * (pentagonal (-m) : ℤ) + ((2 : ℕ) : ℤ) * (3 * m + 1) =
      (3 * m + 1) * (3 * m + 2) := by
    change 6 * (pentagonal (-m) : ℤ) + 2 * (3 * m + 1) = _; linarith
  rw [he1, he2]

private lemma c_exp1_ge {d : ℕ} {n : ℤ} (hn : (d + 2 : ℤ) < |n|) :
    (d + 1 : ℤ) ≤ 6 * n * (6 * n + 1) := by
  rcases le_or_gt n 0 with h | h
  · have : n ≤ -(d + 3 : ℤ) := by
      have : |n| = -n := abs_of_nonpos h
      omega
    nlinarith
  · have : (d + 3 : ℤ) ≤ n := by
      have : |n| = n := abs_of_pos h
      omega
    nlinarith

private lemma c_exp2_ge {d : ℕ} {n : ℤ} (hn : (d + 2 : ℤ) < |n|) :
    (d + 1 : ℤ) ≤ (6 * n + 1) * (6 * n + 2) := by
  rcases le_or_gt n 0 with h | h
  · have : n ≤ -(d + 3 : ℤ) := by
      have : |n| = -n := abs_of_nonpos h
      omega
    nlinarith
  · have : (d + 3 : ℤ) ≤ n := by
      have : |n| = n := abs_of_pos h
      omega
    nlinarith

private lemma d_exp1_ge {d : ℕ} {n : ℤ} (hn : (d + 2 : ℤ) < |n|) :
    (d + 1 : ℤ) ≤ 2 + 6 * n * (6 * n - 3) := by
  rcases le_or_gt n 0 with h | h
  · have : n ≤ -(d + 3 : ℤ) := by
      have : |n| = -n := abs_of_nonpos h
      omega
    nlinarith
  · have : (d + 3 : ℤ) ≤ n := by
      have : |n| = n := abs_of_pos h
      omega
    nlinarith

private lemma d_exp2_ge {d : ℕ} {n : ℤ} (hn : (d + 2 : ℤ) < |n|) :
    (d + 1 : ℤ) ≤ 2 + (6 * n + 2) * (6 * n + 5) := by
  rcases le_or_gt n 0 with h | h
  · have : n ≤ -(d + 3 : ℤ) := by
      have : |n| = -n := abs_of_nonpos h
      omega
    nlinarith
  · have : (d + 3 : ℤ) ≤ n := by
      have : |n| = n := abs_of_pos h
      omega
    nlinarith

private lemma q_exp1_ge {d : ℕ} {m : ℤ} (hm : (d + 2 : ℤ) < |m|) :
    (d + 1 : ℤ) ≤ 3 * m * (3 * m - 1) := by
  rcases le_or_gt m 0 with h | h
  · have : m ≤ -(d + 3 : ℤ) := by
      have : |m| = -m := abs_of_nonpos h
      omega
    nlinarith
  · have : (d + 3 : ℤ) ≤ m := by
      have : |m| = m := abs_of_pos h
      omega
    nlinarith

private lemma q_exp2_ge {d : ℕ} {m : ℤ} (hm : (d + 2 : ℤ) < |m|) :
    (d + 1 : ℤ) ≤ (3 * m + 1) * (3 * m + 2) := by
  rcases le_or_gt m 0 with h | h
  · have : m ≤ -(d + 3 : ℤ) := by
      have : |m| = -m := abs_of_nonpos h
      omega
    nlinarith
  · have : (d + 3 : ℤ) ≤ m := by
      have : |m| = m := abs_of_pos h
      omega
    nlinarith

private lemma nonneg_six_mul_add_one_add_two (n : ℤ) : 0 ≤ (6 * n + 1) * (6 * n + 2) := by
  rcases le_or_gt n (-1) with h | h; · nlinarith
  · have : 0 ≤ n := by omega
    nlinarith

/-- Power-series identity $(\sum_{n \ge 0} c(n) X^n) - X^2 (\sum_{n \ge 0} d(n) X^n)
  = \sum_{n \ge 0} Q_2(n) X^n$ over any commutative ring `R`. -/
theorem cSeries_sub_X_sq_mul_dSeries (R : Type*) [CommRing R] :
    cSeries R - (PowerSeries.X : R⟦X⟧) ^ 2 * dSeries R = q2Series R := by
  have hℤ : cSeries ℤ - (PowerSeries.X : ℤ⟦X⟧) ^ 2 * dSeries ℤ = q2Series ℤ := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
    rw [sub_mul, mul_assoc, cSeries_mul_pentagonalSeries_eq_tsum, two_add_mul_tsum_dSeries,
      q2Series_mul_pentagonalSeries_eq_tsum]
    set f1 : ℤ → ℤ⟦X⟧ := fun n ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
      (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat
    set f2 : ℤ → ℤ⟦X⟧ := fun n ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) -
      (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat)
    set g : ℤ → ℤ⟦X⟧ := fun m ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (3 * m * (3 * m - 1)).toNat -
      (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2)).toNat
    have hf1_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ f1 n := fun d ↦ ⟨d + 2, fun n hn ↦
      dvd_sub (pow_dvd_pow _ (by have := c_exp1_ge hn; omega))
        (pow_dvd_pow _ (by have := c_exp2_ge hn; omega))⟩
    have hf2_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ f2 n := fun d ↦ ⟨d + 2, fun n hn ↦ by
      have h1 := d_exp1_ge hn; have h2 := d_exp2_ge hn
      have hn1 := nonneg_six_mul_sub_three n; have hn2 := nonneg_six_mul_add_two_add_five n
      exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))⟩
    have hg_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℤ, (B : ℤ) < |m| →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ g m := fun d ↦ ⟨d + 2, fun m hm ↦
      dvd_sub (pow_dvd_pow _ (by have := q_exp1_ge hm; omega))
        (pow_dvd_pow _ (by have := q_exp2_ge hm; omega))⟩
    ext d; set B := d + 2
    have hd1 := dvd_Icc_tail_sum f1 hf1_dvd d B fun n hn ↦
      dvd_sub (pow_dvd_pow _ (by have := c_exp1_ge hn; omega))
        (pow_dvd_pow _ (by have := c_exp2_ge hn; omega))
    have hd2 := dvd_Icc_tail_sum f2 hf2_dvd d B fun n hn ↦ by
      have h1 := d_exp1_ge hn; have h2 := d_exp2_ge hn
      have hn1 := nonneg_six_mul_sub_three n; have hn2 := nonneg_six_mul_add_two_add_five n
      exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have hdg : (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
        (∑' m : ℤ, g m) -
          ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1), g m := by
      refine dvd_Icc_tail_sum g hg_dvd d (2 * B + 1) fun m hm ↦ ?_
      have hm' : (d + 2 : ℤ) < |m| := by dsimp [B] at hm ⊢; omega
      exact dvd_sub (pow_dvd_pow _ (by have := q_exp1_ge hm'; omega))
        (pow_dvd_pow _ (by have := q_exp2_ge hm'; omega))
    have hcoeff_lhs : PowerSeries.coeff d ((∑' n : ℤ, f1 n) - ∑' n : ℤ, f2 n) =
        PowerSeries.coeff d (∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n -
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) := by
      have hd_l : (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ ((∑' n : ℤ, f1 n) - ∑' n : ℤ, f2 n) -
          (∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) := by
        rw [show ((∑' n : ℤ, f1 n) - ∑' n : ℤ, f2 n) -
            (∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) =
            ((∑' n : ℤ, f1 n) - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n) -
            ((∑' n : ℤ, f2 n) - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) by ring]
        exact dvd_sub hd1 hd2
      have h0 := PowerSeries.X_pow_dvd_iff.mp hd_l d (Nat.lt_succ_self d)
      rwa [map_sub, sub_eq_zero] at h0
    have hcoeff_rhs : PowerSeries.coeff d (∑' m : ℤ, g m) =
        PowerSeries.coeff d (∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1), g m) := by
      have h0 := PowerSeries.X_pow_dvd_iff.mp hdg d (Nat.lt_succ_self d)
      rwa [map_sub, sub_eq_zero] at h0
    rw [hcoeff_lhs, hcoeff_rhs]
    have h_extra1 : PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^
        (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) *
          (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) - 1)).toNat) = 0 := by
      rw [PowerSeries.coeff_X_pow]
      refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
      have hpos : (d + 1 : ℤ) ≤ (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) *
          (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) - 1)) := by dsimp [B]; nlinarith
      have hnn : 0 ≤ (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) *
          (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) - 1)) := by dsimp [B]; nlinarith
      omega
    have h_extra2 : PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^
        ((3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 1) *
          (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 2)).toNat) = 0 := by
      rw [PowerSeries.coeff_X_pow]
      refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
      have hpos : (d + 1 : ℤ) ≤ ((3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 1) *
          (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 2)) := by dsimp [B]; nlinarith
      have hnn : 0 ≤ ((3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 1) *
          (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 2)) := by dsimp [B]; nlinarith
      omega
    have hsum_g : ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1), g m =
        (∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
            (PowerSeries.X : ℤ⟦X⟧) ^ (3 * m * (3 * m - 1)).toNat) -
          ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
            (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2)).toNat := by
      simp only [g, Finset.sum_sub_distrib]
    have h_even_odd1 : ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
          (PowerSeries.X : ℤ⟦X⟧) ^ (3 * m * (3 * m - 1)).toNat =
        (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (-2 * n) * (3 * (-2 * n) - 1)).toNat) +
          ∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1)).toNat := by
      rw [← sum_Icc_even_add_neg_odd
        (fun m ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (3 * m * (3 * m - 1)).toNat) B]
      congr 1
      refine (Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ ?_).symm
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n _; ring
      · intro n _; ring
      · intro n _; congr 2; ring
    have h_even_odd2 : ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
          (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2)).toNat =
        (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (2 * n) + 1) * (3 * (2 * n) + 2)).toNat) +
          ∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (-2 * n - 1) + 1) * (3 * (-2 * n - 1) + 2)).toNat := by
      rw [← sum_Icc_even_add_neg_odd
        (fun m ↦ (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2)).toNat) B]
    have hsplit1 : ∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1)).toNat =
        (PowerSeries.X : ℤ⟦X⟧) ^
            (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) *
              (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) - 1)).toNat +
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1)).toNat := by
      have hIcc : Finset.Icc (-((B + 1 : ℕ) : ℤ)) B =
          insert (-((B + 1 : ℕ) : ℤ)) (Finset.Icc (-(B : ℤ)) B) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hsplit2 : ∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (-2 * n - 1) + 1) * (3 * (-2 * n - 1) + 2)).toNat =
        (PowerSeries.X : ℤ⟦X⟧) ^
            ((3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 1) *
              (3 * (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) + 2)).toNat +
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (-2 * n - 1) + 1) * (3 * (-2 * n - 1) + 2)).toNat := by
      have hIcc : Finset.Icc (-((B + 1 : ℕ) : ℤ)) B =
          insert (-((B + 1 : ℕ) : ℤ)) (Finset.Icc (-(B : ℤ)) B) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have h_flip : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (-2 * n - 1) + 1) * (3 * (-2 * n - 1) + 2)).toNat =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) := by
      refine (Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ ?_).symm
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro n _; ring
      · intro n _; ring
      · intro n _
        have hnn := nonneg_six_mul_sub_three n
        have hnn2 : 0 ≤ (3 * (-2 * (-n) - 1) + 1) * (3 * (-2 * (-n) - 1) + 2) := by
          rcases le_or_gt n (-1) with h | h <;> nlinarith
        have hz : ((2 + (6 * n * (6 * n - 3)).toNat : ℕ) : ℤ) =
            (3 * (-2 * (-n) - 1) + 1) * (3 * (-2 * (-n) - 1) + 2) := by
          rw [Nat.cast_add, Int.toNat_of_nonneg hnn]; ring
        rw [Int.ofNat.inj (hz.trans (Int.toNat_of_nonneg hnn2).symm)]
    have hA : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (-2 * n) * (3 * (-2 * n) - 1)).toNat :=
      Finset.sum_congr rfl fun n _ ↦ by rw [(six_mul_exponents n).1]
    have hC : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ ((3 * (2 * n) + 1) * (3 * (2 * n) + 2)).toNat :=
      Finset.sum_congr rfl fun n _ ↦ by rw [(six_mul_exponents n).2.1]
    have hD : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat) =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (-2 * n - 1) * (3 * (-2 * n - 1) - 1)).toNat :=
      Finset.sum_congr rfl fun n _ ↦ by rw [(six_mul_exponents n).2.2.2]
    have hsum1 : ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n =
        (∑ n ∈ Finset.Icc (-(B : ℤ)) B, (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat) -
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat := by
      simp only [f1, Finset.sum_sub_distrib]
    have hsum2 : ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n =
        (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat)) -
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat) := by
      simp only [f2, Finset.sum_sub_distrib]
    rw [hsum_g, h_even_odd1, h_even_odd2, hsplit1, hsplit2, h_flip, hsum1, hsum2, hA, hC, hD]
    simp only [map_sub, map_add, h_extra1, h_extra2]; ring
  simpa only [map_sub, map_mul, map_pow, PowerSeries.map_X, map_cSeries, map_dSeries,
    map_q2Series] using congrArg (PowerSeries.map (Int.castRingHom R)) hℤ

/-- Power-series identity $(\sum_{n \ge 0} c(n) X^n) + X^2 (\sum_{n \ge 0} d(n) X^n)
  = \sum_{n \ge 0} b_6(n) X^n$ over any commutative ring `R`. -/
theorem cSeries_add_X_sq_mul_dSeries (R : Type*) [CommRing R] :
    cSeries R + (PowerSeries.X : R⟦X⟧) ^ 2 * dSeries R = bRegularSeries R 6 := by
  have hℤ : cSeries ℤ + (PowerSeries.X : ℤ⟦X⟧) ^ 2 * dSeries ℤ = bRegularSeries ℤ 6 := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
    rw [add_mul, mul_assoc, cSeries_mul_pentagonalSeries_eq_tsum, two_add_mul_tsum_dSeries,
      bRegularSeries_six_mul_pentagonalSeries]
    set f1 : ℤ → ℤ⟦X⟧ := fun n ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
      (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat
    set f2 : ℤ → ℤ⟦X⟧ := fun n ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) -
      (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat)
    have hf1_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ f1 n := fun d ↦ ⟨d + 2, fun n hn ↦
      dvd_sub (pow_dvd_pow _ (by have := c_exp1_ge hn; omega))
        (pow_dvd_pow _ (by have := c_exp2_ge hn; omega))⟩
    have hf2_dvd : ∀ d : ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) < |n| →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ f2 n := fun d ↦ ⟨d + 2, fun n hn ↦ by
      have h1 := d_exp1_ge hn; have h2 := d_exp2_ge hn
      have hn1 := nonneg_six_mul_sub_three n; have hn2 := nonneg_six_mul_add_two_add_five n
      exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))⟩
    ext d; set B := d + 2
    have hd1 := dvd_Icc_tail_sum f1 hf1_dvd d B fun n hn ↦
      dvd_sub (pow_dvd_pow _ (by have := c_exp1_ge hn; omega))
        (pow_dvd_pow _ (by have := c_exp2_ge hn; omega))
    have hd2 := dvd_Icc_tail_sum f2 hf2_dvd d B fun n hn ↦ by
      have h1 := d_exp1_ge hn; have h2 := d_exp2_ge hn
      have hn1 := nonneg_six_mul_sub_three n; have hn2 := nonneg_six_mul_add_two_add_five n
      exact dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have hcoeff_lhs : PowerSeries.coeff d ((∑' n : ℤ, f1 n) + ∑' n : ℤ, f2 n) =
        PowerSeries.coeff d (∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n +
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) := by
      have hd_l : (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣ ((∑' n : ℤ, f1 n) + ∑' n : ℤ, f2 n) -
          (∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n + ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) := by
        rw [show ((∑' n : ℤ, f1 n) + ∑' n : ℤ, f2 n) -
            (∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n + ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) =
            ((∑' n : ℤ, f1 n) - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n) +
            ((∑' n : ℤ, f2 n) - ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n) by ring]
        exact dvd_add hd1 hd2
      have h0 := PowerSeries.X_pow_dvd_iff.mp hd_l d (Nat.lt_succ_self d)
      rwa [map_sub, sub_eq_zero] at h0
    have hcoeff_cancel : ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n +
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n =
        ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          ((PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
            (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat)) := by
      have hmid : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat) =
          ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
            (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat := by
        refine (Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ ?_).symm
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n _; ring
        · intro n _; ring
        · intro n _
          have hnn := nonneg_six_mul_sub_three (-n)
          have hnn2 := nonneg_six_mul_add_one_add_two n
          have hexp :
              2 + (6 * (-n) * (6 * (-n) - 3)).toNat = ((6 * n + 1) * (6 * n + 2)).toNat := by
            have hz : ((2 + (6 * (-n) * (6 * (-n) - 3)).toNat : ℕ) : ℤ) =
                (6 * n + 1) * (6 * n + 2) := by
              rw [Nat.cast_add, Int.toNat_of_nonneg hnn]; ring
            have hz2 : (((6 * n + 1) * (6 * n + 2)).toNat : ℤ) = (6 * n + 1) * (6 * n + 2) :=
              Int.toNat_of_nonneg hnn2
            exact Int.ofNat.inj (hz.trans hz2.symm)
          rw [hexp]
      have hsum1 : ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f1 n =
          (∑ n ∈ Finset.Icc (-(B : ℤ)) B, (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat) -
            ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * n + 1) * (6 * n + 2)).toNat := by
        simp only [f1, Finset.sum_sub_distrib]
      have hsum2 : ∑ n ∈ Finset.Icc (-(B : ℤ)) B, f2 n =
          (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              (PowerSeries.X : ℤ⟦X⟧) ^ (2 + (6 * n * (6 * n - 3)).toNat)) -
            ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat) := by
        simp only [f2, Finset.sum_sub_distrib]
      rw [hsum1, hsum2, hmid, Finset.sum_sub_distrib]; abel
    have hcoeff_rhs : PowerSeries.coeff d
          (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ)) =
        PowerSeries.coeff d (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
          ((PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
            (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat))) := by
      have hexp_eq : ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
            (m.negOnePow : ℤ⟦X⟧) * (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal m) =
          (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              ((PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
                (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat))) -
            (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal (-2 * (-((B + 1 : ℕ) : ℤ)) - 1)) := by
        rw [← sum_Icc_even_add_neg_odd
          (fun m ↦ (m.negOnePow : ℤ⟦X⟧) * (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal m)) B]
        have hpos : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              ((2 * n).negOnePow : ℤ⟦X⟧) * (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal (2 * n)) =
            ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat := by
          refine (Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ ?_).symm
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n _; ring
          · intro n _; ring
          · intro n _
            have hpe : (2 * (-n)).negOnePow = 1 := Int.negOnePow_even _ ⟨-n, by omega⟩
            have he6 : 6 * pentagonal (2 * (-n)) = (6 * n * (6 * n + 1)).toNat := by
              have hp := two_mul_natCast_pentagonal (2 * (-n))
              have hnn : 0 ≤ 6 * n * (6 * n + 1) := by
                rcases le_or_gt n (-1) with h | h <;> nlinarith
              have hz : ((6 * pentagonal (2 * (-n)) : ℕ) : ℤ) = 6 * n * (6 * n + 1) := by
                rw [Nat.cast_mul]; change (6 : ℤ) * (pentagonal (2 * (-n)) : ℤ) = _; linarith
              exact Int.ofNat.inj (hz.trans (Int.toNat_of_nonneg hnn).symm)
            rw [hpe, he6]; push_cast; ring
        have hneg_sum : ∑ n ∈ Finset.Icc (-((B + 1 : ℕ) : ℤ)) B,
              ((-2 * n - 1).negOnePow : ℤ⟦X⟧) *
                (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal (-2 * n - 1)) =
            -(PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal (-2 * (-((B + 1 : ℕ) : ℤ)) - 1)) -
              ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
                (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat) := by
          have hIcc : Finset.Icc (-((B + 1 : ℕ) : ℤ)) B =
              insert (-((B + 1 : ℕ) : ℤ)) (Finset.Icc (-(B : ℤ)) B) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hpe0 : (-2 * (-((B + 1 : ℕ) : ℤ)) - 2).negOnePow = 1 :=
            Int.negOnePow_even _ ⟨B, by omega⟩
          have hpo0 : (-2 * (-((B + 1 : ℕ) : ℤ)) - 1).negOnePow = -1 := by
            have : -2 * (-((B + 1 : ℕ) : ℤ)) - 1 = (-2 * (-((B + 1 : ℕ) : ℤ)) - 2) + 1 := by ring
            rw [this, Int.negOnePow_add, hpe0]; decide
          have hsum_rest : ∑ n ∈ Finset.Icc (-(B : ℤ)) B,
                ((-2 * n - 1).negOnePow : ℤ⟦X⟧) *
                  (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal (-2 * n - 1)) =
              -∑ n ∈ Finset.Icc (-(B : ℤ)) B,
                (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hpe : (-2 * n - 2).negOnePow = 1 := Int.negOnePow_even _ ⟨-n - 1, by omega⟩
            have hpo : (-2 * n - 1).negOnePow = -1 := by
              have : -2 * n - 1 = (-2 * n - 2) + 1 := by ring
              rw [this, Int.negOnePow_add, hpe]; decide
            have ho6 : 6 * pentagonal (-2 * n - 1) = 2 + ((6 * n + 2) * (6 * n + 5)).toNat := by
              have hp := two_mul_natCast_pentagonal (-2 * n - 1)
              have hnn := nonneg_six_mul_add_two_add_five n
              have hz : ((6 * pentagonal (-2 * n - 1) : ℕ) : ℤ) =
                  2 + (6 * n + 2) * (6 * n + 5) := by
                rw [Nat.cast_mul]; change (6 : ℤ) * (pentagonal (-2 * n - 1) : ℤ) = _; linarith
              have hz2 : ((2 + ((6 * n + 2) * (6 * n + 5)).toNat : ℕ) : ℤ) =
                  2 + (6 * n + 2) * (6 * n + 5) := by
                rw [Nat.cast_add, Int.toNat_of_nonneg hnn]; ring
              exact Int.ofNat.inj (hz.trans hz2.symm)
            rw [hpo, ho6]; push_cast; ring
          rw [hpo0, hsum_rest]; push_cast; ring
        rw [hpos, hneg_sum, Finset.sum_sub_distrib]; ring
      have h_extra_rhs : PowerSeries.coeff d
            ((PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal (-2 * (-((B + 1 : ℕ) : ℤ)) - 1))) = 0 := by
        rw [PowerSeries.coeff_X_pow]
        refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
        have hp := two_mul_natCast_pentagonal (-2 * (-((B + 1 : ℕ) : ℤ)) - 1)
        have hlt : (d + 1 : ℤ) ≤ 6 * (pentagonal (-2 * (-((B + 1 : ℕ) : ℤ)) - 1) : ℤ) := by
          dsimp [B] at hp ⊢; nlinarith
        omega
      have h_eq_d : PowerSeries.coeff d
            (∑ n ∈ Finset.Icc (-(B : ℤ)) B,
              ((PowerSeries.X : ℤ⟦X⟧) ^ (6 * n * (6 * n + 1)).toNat -
                (PowerSeries.X : ℤ⟦X⟧) ^ (2 + ((6 * n + 2) * (6 * n + 5)).toNat))) =
          PowerSeries.coeff d (∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
            (m.negOnePow : ℤ⟦X⟧) * (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal m)) := by
        have hc := congrArg (PowerSeries.coeff d) hexp_eq
        rw [map_sub, h_extra_rhs, sub_zero] at hc
        exact hc.symm
      rw [h_eq_d]; clear hexp_eq h_eq_d
      by_cases hd6 : 6 ∣ d
      · obtain ⟨q, rfl⟩ := hd6
        rw [PowerSeries.coeff_expand_mul]
        have hneg_pow : ∀ m : ℤ, (-1 : ℤ) ^ m.natAbs = (m.negOnePow : ℤ) := fun m ↦ by
          rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [Int.negOnePow_even _ ⟨r, by omega⟩]
            have hev : Even (r + r).natAbs := by
              rw [show r + r = 2 * r by ring, Int.natAbs_mul]; exact even_two_mul _
            simp [hev.neg_one_pow]
          · rw [Int.negOnePow_odd _ ⟨r, by omega⟩]
            have hod : Odd (2 * r + 1).natAbs := by
              rcases le_or_gt 0 (2 * r + 1) with h | h
              · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * r + 1 = (2 * k + 1 : ℕ) :=
                  ⟨r.toNat, by omega⟩
                rw [hk, Int.natAbs_natCast]; exact ⟨k, by omega⟩
              · obtain ⟨k, hk⟩ : ∃ k : ℕ, -(2 * r + 1) = (2 * k + 1 : ℕ) :=
                  ⟨(-r - 1).toNat, by omega⟩
                rw [← Int.natAbs_neg, hk, Int.natAbs_natCast]; exact ⟨k, by omega⟩
            simp [hod.neg_one_pow]
        have hsum_c : PowerSeries.coeff (6 * q)
              (∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
                (m.negOnePow : ℤ⟦X⟧) * (PowerSeries.X : ℤ⟦X⟧) ^ (6 * pentagonal m)) =
            ∑ m ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1),
              (m.negOnePow : ℤ) * (if q = pentagonal m then 1 else 0) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) (m.negOnePow : ℤ),
            PowerSeries.coeff_C_mul_X_pow]
          split_ifs with h1 h2 h2
          · simp [hneg_pow]
          · exfalso; exact h2 (Nat.mul_left_cancel (by decide : 0 < 6) h1)
          · exfalso; exact h1 (congrArg (6 * ·) h2)
          · simp
        rw [hsum_c]
        by_cases hq : q ∈ Set.range pentagonal
        · obtain ⟨k, rfl⟩ := hq
          rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
          have hk_mem : k ∈ Finset.Icc (-((2 * B + 1 : ℕ) : ℤ)) (2 * B + 1) := by
            have h2k : |k| ≤ ((2 * B + 1 : ℕ) : ℤ) := by
              have htp := two_mul_natCast_pentagonal k
              have hkn : k * (3 * k - 1) ≤ 2 * (6 * (pentagonal k : ℤ)) := by linarith
              rcases le_or_gt k 0 with h | h
              · have : |k| = -k := abs_of_nonpos h
                dsimp [B]; nlinarith
              · have : |k| = k := abs_of_pos h
                dsimp [B]; nlinarith
            rw [Finset.mem_Icc]
            have : -|k| ≤ k := neg_abs_le k
            have : k ≤ |k| := le_abs_self k
            omega
          rw [Finset.sum_eq_single k]
          · simp [hneg_pow]
          · intro m _ hm; simp [pentagonal_injective.ne hm.symm]
          · exact fun hnot ↦ absurd hk_mem hnot
        · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hq]
          symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hne : q ≠ pentagonal m := fun h ↦ hq ⟨m, h.symm⟩
          simp [hne]
      · rw [PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ hd6, map_sum]
        symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [← map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) (m.negOnePow : ℤ),
          PowerSeries.coeff_C_mul_X_pow]
        split_ifs with h1
        · exact absurd ⟨pentagonal m, h1⟩ hd6
        · rfl
    rw [hcoeff_lhs, hcoeff_cancel, hcoeff_rhs]
  simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_cSeries, map_dSeries,
    map_bRegularSeries] using congrArg (PowerSeries.map (Int.castRingHom R)) hℤ

/-! ### 3. Theorem 1.5 and Corollaries 1.6 and 1.7 -/

private lemma coeff_X_sq_mul_dSeries (R : Type*) [CommRing R] (n : ℕ) :
    ((PowerSeries.X : R⟦X⟧) ^ 2 * dSeries R).coeff n = (dInt ((n : ℤ) - 2) : R) := by
  rw [PowerSeries.coeff_X_pow_mul']
  rcases lt_or_ge n 2 with hn | hn
  · have hnot : ¬ 2 ≤ n := not_le_of_gt hn
    have hlt : (n : ℤ) - 2 < 0 := by omega
    simp [hnot, dInt_of_neg hlt]
  · have hnn : 0 ≤ (n : ℤ) - 2 := by omega
    have htn : ((n : ℤ) - 2).toNat = n - 2 := by omega
    simp [hn, dInt_of_nonneg hnn, htn]

/-- **Theorem 1.5 (i)**: $Q_2(n) = c(n) - d(n - 2)$ in $\mathbb{Z}$ (with $d(z) = 0$ for
$z < 0$). -/
theorem q2_eq_cCount_sub_dInt (n : ℕ) : (q2 n : ℤ) = (cCount n : ℤ) - (dInt ((n : ℤ) - 2) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (cSeries_sub_X_sq_mul_dSeries ℤ)
  simpa [coeff_X_sq_mul_dSeries] using h.symm

/-- Nonnegativity inequality $d(n - 2) \le c(n)$ for all $n \in \mathbb{N}$. -/
theorem dInt_sub_two_le_cCount (n : ℕ) : dInt ((n : ℤ) - 2) ≤ cCount n := by
  have h := q2_eq_cCount_sub_dInt n; omega

/-- Natural-number subtraction form of **Theorem 1.5 (i)**: $Q_2(n) = c(n) - d(n - 2)$ in
$\mathbb{N}$. -/
theorem q2_eq_cCount_sub_dInt_nat (n : ℕ) : q2 n = cCount n - dInt ((n : ℤ) - 2) := by
  have h := q2_eq_cCount_sub_dInt n; omega

/-- **Theorem 1.5 (i)** for $n \ge 2$: $Q_2(n) = c(n) - d(n - 2)$ in $\mathbb{N}$. -/
theorem q2_eq_cCount_sub_dCount {n : ℕ} (hn : 2 ≤ n) : q2 n = cCount n - dCount (n - 2) := by
  have h := q2_eq_cCount_sub_dInt_nat n
  rw [dInt_of_nonneg (by omega), show ((n : ℤ) - 2).toNat = n - 2 by omega] at h
  exact h

/-- **Theorem 1.5 (ii)**: $b_6(n) = c(n) + d(n - 2)$ for all $n \in \mathbb{N}$ (with $d(z) = 0$
for $z < 0$). -/
theorem b6_eq_cCount_add_dInt (n : ℕ) : b6 n = cCount n + dInt ((n : ℤ) - 2) := by
  have h := congrArg (PowerSeries.coeff n) (cSeries_add_X_sq_mul_dSeries ℤ)
  rw [map_add, coeff_cSeries, coeff_X_sq_mul_dSeries, coeff_bRegularSeries] at h
  refine Int.ofNat.inj ?_
  simpa [b6_def] using h.symm

/-- **Theorem 1.5 (ii)** for $n \ge 2$: $b_6(n) = c(n) + d(n - 2)$ in $\mathbb{N}$. -/
theorem b6_eq_cCount_add_dCount {n : ℕ} (hn : 2 ≤ n) : b6 n = cCount n + dCount (n - 2) := by
  have h := b6_eq_cCount_add_dInt n
  rw [dInt_of_nonneg (by omega), show ((n : ℤ) - 2).toNat = n - 2 by omega] at h
  exact h

/-- **Corollary 1.6 (i)**: $b_{6,e}(n) = c(n)$ if $n$ is even, and $d(n - 2)$ if $n$ is odd. -/
theorem b6e_eq_cCount_or_dInt (n : ℕ) :
    b6e n = if Even n then cCount n else dInt ((n : ℤ) - 2) := by
  have hpar := neg_one_pow_mul_q2_eq_b6e_sub_b6o n
  have hadd := b6_eq_cCount_add_dInt n
  have hsub := q2_eq_cCount_sub_dInt n
  have hsum : b6e n + b6o n = cCount n + dInt ((n : ℤ) - 2) := by
    rw [← b6_eq_b6e_add_b6o, hadd]
  split_ifs with hn
  · rw [hn.neg_one_pow, one_mul] at hpar; omega
  · rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow, neg_one_mul] at hpar; omega

/-- When $n$ is even, $b_{6,e}(n) = c(n)$. -/
theorem b6e_of_even {n : ℕ} (hn : Even n) : b6e n = cCount n := by
  rw [b6e_eq_cCount_or_dInt, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- When $n$ is odd, $b_{6,e}(n) = d(n - 2)$. -/
theorem b6e_of_odd {n : ℕ} (hn : Odd n) : b6e n = dInt ((n : ℤ) - 2) := by
  rw [b6e_eq_cCount_or_dInt, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-- **Corollary 1.6 (ii)**: $b_{6,o}(n) = d(n - 2)$ if $n$ is even, and $c(n)$ if $n$ is odd. -/
theorem b6o_eq_cCount_or_dInt (n : ℕ) :
    b6o n = if Even n then dInt ((n : ℤ) - 2) else cCount n := by
  have hsum : b6e n + b6o n = cCount n + dInt ((n : ℤ) - 2) := by
    rw [← b6_eq_b6e_add_b6o, b6_eq_cCount_add_dInt]
  rw [b6e_eq_cCount_or_dInt] at hsum; split_ifs at hsum ⊢ <;> omega

/-- When $n$ is odd, $b_{6,o}(n) = c(n)$. -/
theorem b6o_of_odd {n : ℕ} (hn : Odd n) : b6o n = cCount n := by
  rw [b6o_eq_cCount_or_dInt, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-- When $n$ is even, $b_{6,o}(n) = d(n - 2)$. -/
theorem b6o_of_even {n : ℕ} (hn : Even n) : b6o n = dInt ((n : ℤ) - 2) := by
  rw [b6o_eq_cCount_or_dInt, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- **Corollary 1.7 (i)**: $c(n) = b_{6,ee}(n)$ for all $n \in \mathbb{N}$. -/
theorem cCount_eq_b6ee (n : ℕ) : cCount n = b6ee n := by
  rw [b6ee_eq_ite]; split_ifs with hn
  · exact (b6e_of_even hn).symm
  · exact (b6o_of_odd (Nat.not_even_iff_odd.mp hn)).symm

/-- **Corollary 1.7 (ii)**: $d(n) = b_{6,eo}(n + 2)$ for all $n \in \mathbb{N}$. -/
theorem dCount_eq_b6eo_add_two (n : ℕ) : dCount n = b6eo (n + 2) := by
  rw [b6eo_eq_ite]; split_ifs with hn
  · have h := (b6o_of_even hn).symm
    rwa [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, dInt_natCast] at h
  · have h := (b6e_of_odd (Nat.not_even_iff_odd.mp hn)).symm
    rwa [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, dInt_natCast] at h

/-- Equivalent form $b_{6,eo}(n) = d(n - 2)$ for all $n \in \mathbb{N}$. -/
theorem b6eo_eq_dInt (n : ℕ) : b6eo n = dInt ((n : ℤ) - 2) := by
  rw [b6eo_eq_ite]; split_ifs with hn
  · exact b6o_of_even hn
  · exact b6e_of_odd (Nat.not_even_iff_odd.mp hn)

/-- Concrete check: $c(7) = b_{6,ee}(7) = 8$. -/
theorem cCount_seven : cCount 7 = 8 := by rw [cCount_eq_b6ee, b6ee_seven]

/-- Concrete check: $d(5) = b_{6,eo}(7) = 6$. -/
theorem dCount_five : dCount 5 = 6 := by rw [dCount_eq_b6eo_add_two, b6eo_seven]

end Papers.arxiv_2302_01253

