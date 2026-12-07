module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding, Wenguang Zhai, and Lilu Zhao,
   "On a conjecture of Ramírez Alfonsín and Skałba II",
   arXiv:2309.09796 (v2), https://arxiv.org/abs/2309.09796v2.
   Copyright (c) 2023 Yuchen Ding, Wenguang Zhai, and Lilu Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2309_09796.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Minor-Arc Estimates and Mean Value of the Pair Exponential Sum (`arXiv:2309.09796v2`)

Pointwise minor-arc cancellation for the prime exponential sum $f(\alpha)$, the $L^1$ mean-value
estimate for $h(-\alpha)$, and the resulting minor-arc integral bound from Section 3 of Yuchen Ding,
Wenguang Zhai, and Lilu Zhao, *On a conjecture of Ramírez Alfonsín and Skałba II*
(`arXiv:2309.09796v2`, `main.tex`).

## Main declarations

- **Nearest-integer distance and cap helpers**:
  - `Papers.arxiv_2309_09796.distInt_eq_self_of_nonneg_of_le_half`,
    `Papers.arxiv_2309_09796.inv_natCast_le_distInt_div`,
    `Papers.arxiv_2309_09796.sum_Icc_inv_distInt_div_le`,
    `Papers.arxiv_2309_09796.measurable_expSumCap`.
- **Minor-arc prime exponential sum bound**:
  - `Papers.arxiv_2309_09796.norm_frobeniusPrimeExpSum_le_of_mem_minorArcs`,
    `Papers.arxiv_2309_09796.sSup_norm_frobeniusPrimeExpSum_minorArcs_le`.
- **$L^1$ bound for the pair exponential sum**:
  - `Papers.arxiv_2309_09796.integral_zero_half_expSumCap_mul_le`,
    `Papers.arxiv_2309_09796.integral_expSumCap_mul_le`,
    `Papers.arxiv_2309_09796.integral_norm_frobeniusPairExpSum_le`.
- **Minor-arc integral estimate**:
  - `Papers.arxiv_2309_09796.norm_integral_minorArcs_le`.

## Source correspondence

- `main.tex`:
  - Section 3 (, lines 208–231):
    `norm_frobeniusPrimeExpSum_le_of_mem_minorArcs`,
    `sSup_norm_frobeniusPrimeExpSum_minorArcs_le`.
  - Section 3 (, , lines 233–320):
    `integral_zero_half_expSumCap_mul_le`, `integral_expSumCap_mul_le`,
    `integral_norm_frobeniusPairExpSum_le`.
  - Section 3 (, lines 201–205, 322–328):
    `norm_integral_minorArcs_le`.

## Formalization Notes

None in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2309_09796

open Finset MeasureTheory

/-! ### 1. Nearest-Integer Distance, Harmonic Sums, and Measurability Helpers -/

/-- For $0 \le x \le 1/2$, the nearest-integer distance satisfies $\|x\| = x$. -/
theorem distInt_eq_self_of_nonneg_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.distInt x = x := by
  refine le_antisymm ?_ ?_
  · calc Real.distInt x
        ≤ |x - (0 : ℤ)| := Real.distInt_le_abs_sub_int x 0
      _ = x := by simp [abs_of_nonneg hx0]
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
    rw [hm]
    rcases lt_trichotomy m 0 with hm_lt | rfl | hm_gt
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
      exact (show x ≤ 1 by linarith).trans ((by linarith : 1 ≤ x - m).trans (le_abs_self _))
    · simp [abs_of_nonneg hx0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_gt
      have hneg : -(x - (m : ℝ)) ≤ |x - (m : ℝ)| := neg_le_abs _
      linarith

/-- If $q \ge 1$ and $q \nmid k$, then $\|k / q\| \ge 1 / q$. -/
theorem inv_natCast_le_distInt_div {q : ℕ} (hq : 1 ≤ q) {k : ℤ} (hdvd : ¬ ((q : ℤ) ∣ k)) :
    1 / (q : ℝ) ≤ Real.distInt ((k : ℝ) / q) := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((k : ℝ) / q)
  rw [hm]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnum_ge : (1 : ℝ) ≤ |((k - m * (q : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (fun h0 ↦ hdvd ⟨m, by linarith⟩)
  have hfrac : (k : ℝ) / q - m = ((k - m * (q : ℤ) : ℤ) : ℝ) / q := by
    field_simp [hq_pos.ne']; push_cast; ring
  rw [hfrac, abs_div, abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right hnum_ge hq_pos.le

/-- Harmonic reciprocal bound $\sum_{r=1}^{N-1} \|r / N\|^{-1} \le 2 N (1 + \log N)$ for
$N \ge 2$. -/
theorem sum_Icc_inv_distInt_div_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ r ∈ Finset.Icc 1 (N - 1), (Real.distInt ((r : ℝ) / N))⁻¹ ≤
      2 * (N : ℝ) * (1 + Real.log N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpart : Finset.Icc 1 (N - 1) = Finset.Icc 1 (N / 2) ∪ Finset.Ioc (N / 2) (N - 1) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (N / 2)) (Finset.Ioc (N / 2) (N - 1)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hleft : ∑ r ∈ Finset.Icc 1 (N / 2), (Real.distInt ((r : ℝ) / N))⁻¹ ≤
      (N : ℝ) * (1 + Real.log N) := by
    have hcongr : ∑ r ∈ Finset.Icc 1 (N / 2), (Real.distInt ((r : ℝ) / N))⁻¹ =
        (N : ℝ) * ∑ r ∈ Finset.Icc 1 (N / 2), (r : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hr_half : (r : ℝ) / N ≤ 1 / 2 := by
        have h2r : 2 * (r : ℝ) ≤ N := by exact_mod_cast (show 2 * r ≤ N by omega)
        rw [div_le_div_iff₀ hN_pos two_pos]; linarith
      rw [distInt_eq_self_of_nonneg_of_le_half (by positivity) hr_half, inv_div, div_eq_mul_inv]
    have hsub : ∑ r ∈ Finset.Icc 1 (N / 2), (r : ℝ)⁻¹ ≤ ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        (fun _ _ _ ↦ by positivity)
    have hharm : ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ = (harmonic N : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left (hsub.trans (hharm ▸ harmonic_le_one_add_log N)) hN_pos.le
  have hright : ∑ r ∈ Finset.Ioc (N / 2) (N - 1), (Real.distInt ((r : ℝ) / N))⁻¹ ≤
      (N : ℝ) * (1 + Real.log N) := by
    have hsym : ∑ r ∈ Finset.Ioc (N / 2) (N - 1), (Real.distInt ((r : ℝ) / N))⁻¹ =
        ∑ r ∈ Finset.Ioc (N / 2) (N - 1), (Real.distInt (((N - r : ℕ) : ℝ) / N))⁻¹ := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ioc] at hr
      have hcast : ((N - r : ℕ) : ℝ) / N = 1 - (r : ℝ) / N := by
        rw [Nat.cast_sub (by omega)]; field_simp [hN_pos.ne']
      rw [hcast, show 1 - (r : ℝ) / N = -((r : ℝ) / N - 1) by ring, Real.distInt_neg,
        Real.distInt_sub_one]
    have hinj : Set.InjOn (fun r ↦ N - r) (Finset.Ioc (N / 2) (N - 1) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_Ioc] at hr₁ hr₂; dsimp at heq
      omega
    have himg_sub : (Finset.Ioc (N / 2) (N - 1)).image (fun r ↦ N - r) ⊆
        Finset.Icc 1 (N / 2) := by
      intro s hs; rw [Finset.mem_image] at hs; rcases hs with ⟨r, hr, rfl⟩
      rw [Finset.mem_Ioc] at hr; exact Finset.mem_Icc.mpr (by omega)
    have himg_eq := Finset.sum_image (f := fun s : ℕ ↦ (Real.distInt ((s : ℝ) / N))⁻¹)
      (g := fun r ↦ N - r) (fun r₁ hr₁ r₂ hr₂ heq ↦ hinj hr₁ hr₂ heq)
    rw [hsym, ← himg_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
      (fun _ _ _ ↦ inv_nonneg.mpr (Real.distInt_nonneg _))).trans hleft
  rw [hpart, Finset.sum_union hdisj]; linarith

/-- Measurability of the guarded reciprocal geometric-sum cap `Real.expSumCap Y`. -/
theorem measurable_expSumCap (Y : ℝ) : Measurable (Real.expSumCap Y) := by
  have hfun : Real.expSumCap Y =
      fun β ↦ if Real.distInt β = 0 then Y else min Y (Real.distInt β)⁻¹ :=
    funext (Real.expSumCap_def Y)
  rw [hfun]
  have hmeas_dist : Measurable Real.distInt := Real.continuous_distInt.measurable
  exact Measurable.ite (hmeas_dist (measurableSet_singleton 0)) measurable_const
    (measurable_const.min hmeas_dist.inv)

/-! ### 2. Private Logarithmic and Arithmetic Helpers -/

private lemma one_lt_log_three : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three

private lemma log_four_add_four_le_six : Real.log 4 + 4 ≤ 6 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma log_mul_le_three_log_frobeniusBound {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    Real.log ((c : ℝ) * d) ≤ 3 * Real.log (frobeniusBound c d) := by
  have hg3 : 3 ≤ frobeniusBound c d := three_le_frobeniusBound (by omega) hcd hcop hne
  have hg_pos : (0 : ℝ) < frobeniusBound c d := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1 < Real.log (frobeniusBound c d) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hg3))
  have hmul_bound : (c : ℝ) * d ≤ (10 / 3 : ℝ) * frobeniusBound c d := by
    have hnat : (3 : ℝ) * ((c : ℝ) * d) ≤ 10 * (frobeniusBound c d : ℝ) := by
      exact_mod_cast three_mul_le_ten_mul_frobeniusBound hc hcd hcop hne
    linarith
  have hlog_le :
      Real.log ((c : ℝ) * d) ≤ Real.log (10 / 3 : ℝ) + Real.log (frobeniusBound c d) :=
    (Real.log_le_log (mul_pos hc_pos hd_pos) hmul_bound).trans_eq
      (Real.log_mul (by norm_num) hg_pos.ne')
  have hexp2 : (10 / 3 : ℝ) < Real.exp 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    linarith [show (Real.exp 1) ^ 2 = Real.exp 2 by rw [← Real.exp_nat_mul]; norm_num]
  have hlog_10_3 : Real.log (10 / 3 : ℝ) < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  linarith

/-! ### 3. Pointwise and Supremum Minor-Arc Bounds -/

private lemma exists_rat_approx_of_mem_minorArcs_large {c d Q : ℕ}
    (hQ : 1 ≤ Q) (hQQ2 : Q * (Q + 2) < frobeniusBound c d)
    {α : ℝ} (hα : α ∈ minorArcs c d Q) :
    ∃ (q : ℕ) (a : ℤ), IsCoprime a (q : ℤ) ∧ Q < q ∧
      (q : ℝ) ≤ (frobeniusBound c d : ℝ) / Q ∧
      |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * frobeniusBound c d) := by
  set g : ℕ := frobeniusBound c d
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQ_lt_div : (Q : ℝ) < (g : ℝ) / Q := by
    rw [lt_div_iff₀ hQ_pos]; have hQQ2R : (Q : ℝ) * (Q + 2) < g := by exact_mod_cast hQQ2
    nlinarith
  set n : ℕ := ⌊(g : ℝ) / Q⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr ((by exact_mod_cast hQ : (1 : ℝ) ≤ Q).trans hQ_lt_div.le)
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn_pos
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq_pos : 1 ≤ q := r.pos
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hcop : IsCoprime a (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ r.reduced)
  have hq_le : (q : ℝ) ≤ (g : ℝ) / Q :=
    (Nat.cast_le.mpr hr_den).trans (Nat.floor_le (div_nonneg hg_pos.le hQ_pos.le))
  have happrox : |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * g) := by
    have hr_eq : (r : ℝ) = (a : ℝ) / q := by exact_mod_cast Rat.num_div_den r |>.symm
    have hden_lt : ((g : ℝ) / Q) * q < ((n : ℝ) + 1) * q :=
      mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hqR_pos
    have hcomb : 1 / (((g : ℝ) / Q) * q) = (Q : ℝ) / ((q : ℝ) * g) := by
      field_simp [hQ_pos.ne', hqR_pos.ne', hg_pos.ne']
    rw [← hr_eq, ← hcomb]
    exact hr_approx.trans (one_div_le_one_div_of_le (mul_pos (div_pos hg_pos hQ_pos) hqR_pos)
      hden_lt.le)
  refine ⟨q, a, hcop, ?_, hq_le, happrox⟩
  by_contra! hqQ
  rw [mem_minorArcs_iff] at hα
  have hIcc : α ∈ Set.Icc (((Q : ℝ) + 1) / g) (1 + ((Q : ℝ) + 1) / g) := hα.1
  rw [Set.mem_Icc] at hIcc
  have habs := abs_sub_le_iff.mp happrox
  rcases le_or_gt a 0 with ha0 | ha1
  · have haR : (a : ℝ) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) hqR_pos.le
    have hq_rad : (Q : ℝ) / ((q : ℝ) * g) ≤ (Q : ℝ) / g := div_le_div_of_nonneg_left hQ_pos.le
      hg_pos (le_mul_of_one_le_left hg_pos.le (by exact_mod_cast hq_pos))
    have hlt_left : (Q : ℝ) / g < ((Q : ℝ) + 1) / g := div_lt_div_of_pos_right (by linarith) hg_pos
    linarith [habs.1]
  · rcases le_or_gt a (q : ℤ) with haq | ha_gt
    · have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have hcopN : Nat.Coprime a.toNat q := by
        rw [← Nat.isCoprime_iff_coprime, ha_eq]; exact hcop
      apply hα.2; rw [mem_majorArcs_iff]
      refine ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hqQ⟩, a.toNat,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcopN, ?_⟩
      rw [mem_majorArcInterval_iff, show (a.toNat : ℝ) = (a : ℝ) by exact_mod_cast ha_eq]
      exact happrox
    · have ha_ge : (q : ℝ) + 1 ≤ a := by exact_mod_cast (show (q : ℤ) + 1 ≤ a by omega)
      have hfrac_ge : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / q := by
        rw [show 1 + 1 / (q : ℝ) = ((q : ℝ) + 1) / q by field_simp [hqR_pos.ne']]
        exact div_le_div_of_nonneg_right ha_ge hqR_pos.le
      have hQg : (Q : ℝ) < g := by
        have h1 : (Q : ℝ) * (Q + 2) < g := by exact_mod_cast hQQ2
        nlinarith
      have hmul_ge : 1 / (Q : ℝ) * (1 - (Q : ℝ) / g) ≤ 1 / (q : ℝ) * (1 - (Q : ℝ) / g) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hqR_pos (by exact_mod_cast hqQ))
          (sub_nonneg.mpr ((div_le_one hg_pos).mpr hQg.le))
      have hgap : ((Q : ℝ) + 1) / g < 1 / (Q : ℝ) * (1 - (Q : ℝ) / g) := by
        have hQQ2R : (Q : ℝ) * (Q + 2) < g := by exact_mod_cast hQQ2
        have heq : 1 / (Q : ℝ) * (1 - (Q : ℝ) / g) - ((Q : ℝ) + 1) / g =
            ((g : ℝ) - (Q : ℝ) * ((Q : ℝ) + 2)) / ((Q : ℝ) * g) := by
          field_simp [hQ_pos.ne', hg_pos.ne']; ring
        have hpos : 0 < ((g : ℝ) - (Q : ℝ) * ((Q : ℝ) + 2)) / ((Q : ℝ) * g) :=
          div_pos (by linarith) (mul_pos hQ_pos hg_pos)
        linarith
      have hcomb : 1 / (q : ℝ) - (Q : ℝ) / ((q : ℝ) * g) = 1 / (q : ℝ) * (1 - (Q : ℝ) / g) := by
        field_simp [hqR_pos.ne', hg_pos.ne']
      linarith [habs.2]

/-- **Minor-arc bound for the prime exponential sum**: for $1 < c < d$,
$1 \le Q < (g_{c,d}/2)^{1/3}$, and $\alpha \in \mathfrak{m}(Q)$,
$\|f(\alpha)\| \le 2400\bigl(g_{c,d} (\log g_{c,d})^4 Q^{-1/2} +
g_{c,d}^{4/5} (\log g_{c,d})^4\bigr)$. -/
theorem norm_frobeniusPrimeExpSum_le_of_mem_minorArcs {c d Q : ℕ}
    (hc : 1 < c) (hcd : c < d) (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ))
    {α : ℝ} (hα : α ∈ minorArcs c d Q) :
    ‖frobeniusPrimeExpSum c d α‖ ≤
      2400 * ((frobeniusBound c d : ℝ) * (Real.log (frobeniusBound c d)) ^ 4 / Real.sqrt Q +
        (frobeniusBound c d : ℝ) ^ (4 / 5 : ℝ) * (Real.log (frobeniusBound c d)) ^ 4) := by
  set g : ℕ := frobeniusBound c d
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (frobeniusBound_pos hc hcd)
  have hg3 : 3 ≤ g := three_le_frobeniusBound_of_Q_lt hQ hQlt
  have hlog_gt1 : 1 < Real.log g :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hg3))
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  by_cases hg4 : g ≤ 4
  · have hcube : 2 * Q ^ 3 < g := two_mul_cube_lt_frobeniusBound hQlt
    have hQ1 : Q = 1 := by
      by_contra hne1
      have hQ2 : 2 ≤ Q := by omega
      have hpow : 2 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ2 3
      omega
    have h6g : ‖frobeniusPrimeExpSum c d α‖ ≤ 6 * (g : ℝ) :=
      (norm_frobeniusPrimeExpSum_le_psi c d α).trans
        ((Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg g)).trans
          (mul_le_mul_of_nonneg_right log_four_add_four_le_six (by positivity)))
    have hlog4_ge1 : 1 ≤ (Real.log g) ^ 4 := one_le_pow₀ hlog_gt1.le
    have hpow_nn : 0 ≤ (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log g) ^ 4 := by
      have : 0 ≤ Real.log g := by linarith
      positivity
    rw [show Real.sqrt (Q : ℝ) = 1 by simp [hQ1], div_one]
    nlinarith [show 6 * (g : ℝ) ≤ 2400 * ((g : ℝ) * (Real.log g) ^ 4) by nlinarith]
  · have hg5 : 5 ≤ g := by omega
    have hQQ2 : Q * (Q + 2) < g := by
      rcases eq_or_lt_of_le hQ with rfl | hQ2
      · omega
      · have hcube : 2 * Q ^ 3 < g := two_mul_cube_lt_frobeniusBound hQlt
        have h1 : Q * (Q + 2) ≤ 2 * Q ^ 3 := by
          have hQsq : Q + 2 ≤ 2 * Q * Q := by nlinarith
          nlinarith
        omega
    obtain ⟨q, a, hcop, hQq, hqg, happrox⟩ :=
      exists_rat_approx_of_mem_minorArcs_large hQ hQQ2 hα
    have hq1 : 1 ≤ q := hQ.trans hQq.le
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hα_q2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
      refine happrox.trans ?_
      have hqQg : (q : ℝ) * Q ≤ g := (le_div_iff₀ hQ_pos).mp hqg
      rw [div_le_div_iff₀ (mul_pos hq_pos hg_pos) (sq_pos_of_pos hq_pos), one_mul]; nlinarith
    have hvin := CircleMethod.norm_primeExpSum_le_of_rat_approx (N := (g : ℝ))
      (by exact_mod_cast (by omega : 2 ≤ g)) hq1 hcop hα_q2
    rw [← frobeniusPrimeExpSum_eq_primeExpSum c d α] at hvin
    have hL_le : 75 * (1 + Real.log g) ^ 4 ≤ 1200 * (Real.log g) ^ 4 := by
      have hpow : (1 + Real.log g) ^ 4 ≤ (2 * Real.log g) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith [show (2 * Real.log g) ^ 4 = 16 * (Real.log g) ^ 4 by ring]
    have hq_inv : (g : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (g : ℝ) / Real.sqrt Q := by
      rw [Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hg_pos.le (Real.sqrt_pos.mpr hQ_pos)
        (Real.sqrt_le_sqrt (by exact_mod_cast hQq.le))
    have hq_half : (g : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ (g : ℝ) / Real.sqrt Q := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      calc Real.sqrt g * Real.sqrt q
          ≤ Real.sqrt g * Real.sqrt ((g : ℝ) / Q) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqg) (Real.sqrt_nonneg _)
        _ = (Real.sqrt g * Real.sqrt g) / Real.sqrt Q := by rw [Real.sqrt_div hg_pos.le]; ring
        _ = (g : ℝ) / Real.sqrt Q := by rw [Real.mul_self_sqrt hg_pos.le]
    have hmain : (g : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (g : ℝ) ^ (4 / 5 : ℝ) +
          (g : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * ((g : ℝ) / Real.sqrt Q + (g : ℝ) ^ (4 / 5 : ℝ)) := by
      have hpow45 : 0 ≤ (g : ℝ) ^ (4 / 5 : ℝ) := by positivity
      linarith
    have hlog_nn : 0 ≤ Real.log g := by linarith
    refine hvin.trans ((mul_le_mul hL_le hmain (by positivity) (by positivity)).trans_eq ?_)
    ring

/-- Supremum version of the minor-arc prime exponential sum bound. -/
theorem sSup_norm_frobeniusPrimeExpSum_minorArcs_le {c d Q : ℕ}
    (hc : 1 < c) (hcd : c < d) (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    sSup ((fun α ↦ ‖frobeniusPrimeExpSum c d α‖) '' minorArcs c d Q) ≤
      2400 * ((frobeniusBound c d : ℝ) * (Real.log (frobeniusBound c d)) ^ 4 / Real.sqrt Q +
        (frobeniusBound c d : ℝ) ^ (4 / 5 : ℝ) * (Real.log (frobeniusBound c d)) ^ 4) := by
  have hg3 : 3 ≤ frobeniusBound c d := three_le_frobeniusBound_of_Q_lt hQ hQlt
  have hlog_nn : 0 ≤ Real.log (frobeniusBound c d) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ frobeniusBound c d))
  have hB_nn : 0 ≤ 2400 * ((frobeniusBound c d : ℝ) * (Real.log (frobeniusBound c d)) ^ 4 /
      Real.sqrt Q +
      (frobeniusBound c d : ℝ) ^ (4 / 5 : ℝ) * (Real.log (frobeniusBound c d)) ^ 4) := by
    positivity
  by_cases hne : (minorArcs c d Q).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact norm_frobeniusPrimeExpSum_le_of_mem_minorArcs hc hcd hQ hQlt hα
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    exact hB_nn

/-! ### 4. Mean Value of the Pair Exponential Sum -/

private lemma integrableOn_expSumCap_mul {c d : ℕ} {s : Set ℝ} (hs : volume s < ⊤) :
    IntegrableOn
      (fun α ↦ Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α)) s := by
  have hmeas : Measurable
      (fun α ↦ Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α)) :=
    ((measurable_expSumCap d).comp (measurable_const.mul measurable_id)).mul
      ((measurable_expSumCap c).comp (measurable_const.mul measurable_id))
  refine IntegrableOn.of_bound hs hmeas.aestronglyMeasurable ((d : ℝ) * c)
    (Filter.Eventually.of_forall fun α ↦ ?_)
  have h1_nn : 0 ≤ Real.expSumCap d ((c : ℝ) * α) := Real.expSumCap_nonneg (Nat.cast_nonneg d) _
  have h2_nn : 0 ≤ Real.expSumCap c ((d : ℝ) * α) := Real.expSumCap_nonneg (Nat.cast_nonneg c) _
  rw [Real.norm_of_nonneg (mul_nonneg h1_nn h2_nn)]
  exact mul_le_mul (Real.expSumCap_le_left d _) (Real.expSumCap_le_left c _)
    h2_nn (Nat.cast_nonneg d)

private lemma intervalIntegrable_shifted_expSumCap_mul {a b ℓ : ℕ} {r₀ : ℝ} :
    IntervalIntegrable
      (fun θ ↦ Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b) *
        Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a)) volume (-r₀) r₀ := by
  have h1 : Measurable (fun θ : ℝ ↦ Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b)) :=
    (measurable_expSumCap b).comp ((measurable_const.mul measurable_id).add measurable_const)
  have h2 : Measurable (fun θ : ℝ ↦ Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a)) :=
    (measurable_expSumCap a).comp ((measurable_const.mul measurable_id).add measurable_const)
  refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top
    (h1.mul h2).aestronglyMeasurable ((b : ℝ) * a) (Filter.Eventually.of_forall fun θ ↦ ?_))
  have h1_nn : 0 ≤ Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b) :=
    Real.expSumCap_nonneg (Nat.cast_nonneg b) _
  have h2_nn : 0 ≤ Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a) :=
    Real.expSumCap_nonneg (Nat.cast_nonneg a) _
  rw [Real.norm_of_nonneg (mul_nonneg h1_nn h2_nn)]
  exact mul_le_mul (Real.expSumCap_le_left b _) (Real.expSumCap_le_left a _)
    h2_nn (Nat.cast_nonneg b)

private lemma expSumCap_add_div_le_of_not_dvd {a b ℓ : ℕ} {Y θ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hndvd : ¬ b ∣ ℓ)
    (hθ : |θ| ≤ 1 / (2 * (a : ℝ) * b)) :
    Real.expSumCap Y ((a : ℝ) * θ + (ℓ : ℝ) / b) ≤ 2 * (Real.distInt ((ℓ : ℝ) / b))⁻¹ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hdist_lb : 1 / (b : ℝ) ≤ Real.distInt ((ℓ : ℝ) / b) :=
    inv_natCast_le_distInt_div hb (Int.ofNat_dvd.not.mpr hndvd)
  have haθ_bound : Real.distInt ((a : ℝ) * θ) ≤ 1 / (2 * (b : ℝ)) := by
    refine (Real.distInt_le_abs_sub_int ((a : ℝ) * θ) 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos ha_pos]
    exact (mul_le_mul_of_nonneg_left hθ ha_pos.le).trans_eq
      (by field_simp [ha_pos.ne', hb_pos.ne'])
  have htri : Real.distInt ((ℓ : ℝ) / b) ≤
      Real.distInt ((a : ℝ) * θ + (ℓ : ℝ) / b) + Real.distInt ((a : ℝ) * θ) := by
    have hsplit : (ℓ : ℝ) / b = ((a : ℝ) * θ + (ℓ : ℝ) / b) + (-(a : ℝ) * θ) := by ring
    calc Real.distInt ((ℓ : ℝ) / b)
        ≤ Real.distInt ((a : ℝ) * θ + (ℓ : ℝ) / b) + Real.distInt (-(a : ℝ) * θ) := by
          conv_lhs => rw [hsplit]
          exact Real.distInt_add_le _ _
      _ = Real.distInt ((a : ℝ) * θ + (ℓ : ℝ) / b) + Real.distInt ((a : ℝ) * θ) := by
          rw [show -(a : ℝ) * θ = -((a : ℝ) * θ) by ring, Real.distInt_neg]
  have hhalf_b : 1 / (2 * (b : ℝ)) = (1 / 2 : ℝ) * (1 / (b : ℝ)) := by ring
  have hhalf_lb : (1 / 2 : ℝ) * Real.distInt ((ℓ : ℝ) / b) ≤
      Real.distInt ((a : ℝ) * θ + (ℓ : ℝ) / b) := by linarith
  have hdist_pos : 0 < Real.distInt ((a : ℝ) * θ + (ℓ : ℝ) / b) := by
    have hpos_b : 0 < (1 / 2 : ℝ) * (1 / (b : ℝ)) := by positivity
    linarith
  have hinv := one_div_le_one_div_of_le
    (mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hdist_lb)) hhalf_lb
  rw [one_div, one_div, mul_inv, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at hinv
  exact (Real.expSumCap_le_inv_distInt (Y := Y) hdist_pos).trans hinv

private lemma distInt_nat_div_eq_mod {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    Real.distInt ((ℓ : ℝ) / m) = Real.distInt (((ℓ % m : ℕ) : ℝ) / m) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hdiv : ℓ = (ℓ % m) + m * (ℓ / m) := by rw [add_comm]; exact (Nat.div_add_mod ℓ m).symm
  have hcast : (ℓ : ℝ) / m = ((ℓ % m : ℕ) : ℝ) / m + ((ℓ / m : ℕ) : ℤ) := by
    have h1 : (ℓ : ℝ) = ((ℓ % m : ℕ) : ℝ) + (m : ℝ) * ((ℓ / m : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [h1, Int.cast_natCast]; field_simp [hm_ne]
  rw [hcast, Real.distInt_add_intCast]

private lemma eq_of_mod_eq_of_lt_mul {c d ℓ₁ ℓ₂ : ℕ} (hcop : Nat.Coprime c d)
    (h₁ : ℓ₁ < c * d) (h₂ : ℓ₂ < c * d)
    (hc_eq : ℓ₁ % c = ℓ₂ % c) (hd_eq : ℓ₁ % d = ℓ₂ % d) : ℓ₁ = ℓ₂ := by
  have hmod : ℓ₁ ≡ ℓ₂ [MOD c * d] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc_eq, hd_eq⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hmod
  exact hmod

private lemma sum_case_one_dvd_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ a * b / 2 ∧ ¬ a ∣ ℓ ∧ b ∣ ℓ) :
    ∑ ℓ ∈ S, ∫ θ in (-(1 / (2 * ((a : ℝ) * b))))..(1 / (2 * ((a : ℝ) * b))),
        Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b) *
          Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a) ≤
      4 * (1 + Real.log a) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have hb_pos : (0 : ℝ) < b := by positivity
  set r₀ : ℝ := 1 / (2 * ((a : ℝ) * b))
  have hr₀_nn : 0 ≤ r₀ := by positivity
  have hint_term : ∀ ℓ ∈ S,
      (∫ θ in (-r₀)..r₀, Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b) *
          Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a)) ≤
        (2 / (a : ℝ)) * (Real.distInt ((ℓ : ℝ) / a))⁻¹ := by
    intro ℓ hℓ
    obtain ⟨_, _, hndvd_a, _⟩ := hS ℓ hℓ
    have hpt : ∀ θ ∈ Set.Icc (-r₀) r₀,
        Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b) *
          Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a) ≤
        (b : ℝ) * (2 * (Real.distInt ((ℓ : ℝ) / a))⁻¹) := fun θ hθ ↦ by
      have hθ_abs : |θ| ≤ 1 / (2 * (b : ℝ) * a) := by
        rw [abs_le, show 1 / (2 * (b : ℝ) * a) = r₀ by dsimp [r₀]; ring]; exact hθ
      exact mul_le_mul (Real.expSumCap_le_left b _)
        (expSumCap_add_div_le_of_not_dvd (Y := a) (by omega) (by omega) hndvd_a hθ_abs)
        (Real.expSumCap_nonneg ha_pos.le _) hb_pos.le
    have hle_const := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_shifted_expSumCap_mul intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
    have hlen : r₀ - -r₀ = 1 / ((a : ℝ) * b) := by
      dsimp [r₀]; field_simp [ha_pos.ne', hb_pos.ne']; ring
    rw [hlen] at hle_const
    refine hle_const.trans_eq ?_; field_simp [ha_pos.ne', hb_pos.ne']
  have hinj : Set.InjOn (fun ℓ ↦ ℓ % a) (S : Set ℕ) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [Finset.mem_coe] at hℓ₁ hℓ₂
    obtain ⟨_, hℓ₁_le, _, hdvd₁⟩ := hS ℓ₁ hℓ₁
    obtain ⟨_, hℓ₂_le, _, hdvd₂⟩ := hS ℓ₂ hℓ₂
    exact eq_of_mod_eq_of_lt_mul hcop (lt_of_le_of_lt hℓ₁_le (by omega))
      (lt_of_le_of_lt hℓ₂_le (by omega)) heq
      (by rw [Nat.dvd_iff_mod_eq_zero.mp hdvd₁, Nat.dvd_iff_mod_eq_zero.mp hdvd₂])
  have himg_sub : S.image (fun ℓ ↦ ℓ % a) ⊆ Finset.Icc 1 (a - 1) := by
    intro r hr; rw [Finset.mem_image] at hr; rcases hr with ⟨ℓ, hℓ, rfl⟩
    have hne0 : ℓ % a ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp (hS ℓ hℓ).2.2.1
    have hlt : ℓ % a < a := Nat.mod_lt ℓ (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc ∑ ℓ ∈ S, ∫ θ in (-r₀)..r₀, Real.expSumCap b ((a : ℝ) * θ + (ℓ : ℝ) / b) *
          Real.expSumCap a ((b : ℝ) * θ + (ℓ : ℝ) / a)
      ≤ ∑ ℓ ∈ S, (2 / (a : ℝ)) * (Real.distInt ((ℓ : ℝ) / a))⁻¹ := Finset.sum_le_sum hint_term
    _ = (2 / (a : ℝ)) * ∑ ℓ ∈ S, (Real.distInt (((ℓ % a : ℕ) : ℝ) / a))⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [distInt_nat_div_eq_mod (by omega) ℓ]
    _ = (2 / (a : ℝ)) * ∑ r ∈ S.image (fun ℓ ↦ ℓ % a), (Real.distInt ((r : ℝ) / a))⁻¹ := by
        rw [Finset.sum_image (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ hinj hℓ₁ hℓ₂ heq)]
    _ ≤ (2 / (a : ℝ)) * ∑ r ∈ Finset.Icc 1 (a - 1), (Real.distInt ((r : ℝ) / a))⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          (fun _ _ _ ↦ inv_nonneg.mpr (Real.distInt_nonneg _))) (by positivity)
    _ ≤ (2 / (a : ℝ)) * (2 * (a : ℝ) * (1 + Real.log a)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_distInt_div_le ha) (by positivity)
    _ = 4 * (1 + Real.log a) := by field_simp [ha_pos.ne']; ring

private lemma sum_case_both_not_dvd_le {c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hcop : Nat.Coprime c d) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ c * d / 2 ∧ ¬ c ∣ ℓ ∧ ¬ d ∣ ℓ) :
    ∑ ℓ ∈ S, ∫ θ in (-(1 / (2 * ((c : ℝ) * d))))..(1 / (2 * ((c : ℝ) * d))),
        Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) *
          Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c) ≤
      16 * (1 + Real.log c) * (1 + Real.log d) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  set r₀ : ℝ := 1 / (2 * ((c : ℝ) * d))
  have hr₀_nn : 0 ≤ r₀ := by positivity
  have hint_term : ∀ ℓ ∈ S,
      (∫ θ in (-r₀)..r₀, Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) *
          Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c)) ≤
        (4 / ((c : ℝ) * d)) *
          ((Real.distInt ((ℓ : ℝ) / c))⁻¹ * (Real.distInt ((ℓ : ℝ) / d))⁻¹) := by
    intro ℓ hℓ
    obtain ⟨_, _, hndvd_c, hndvd_d⟩ := hS ℓ hℓ
    have hpt : ∀ θ ∈ Set.Icc (-r₀) r₀,
        Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) *
          Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c) ≤
        (2 * (Real.distInt ((ℓ : ℝ) / d))⁻¹) * (2 * (Real.distInt ((ℓ : ℝ) / c))⁻¹) := by
      intro θ hθ
      have hθ1 : |θ| ≤ 1 / (2 * (c : ℝ) * d) := by
        rw [abs_le, show 1 / (2 * (c : ℝ) * d) = r₀ by dsimp [r₀]; ring]; exact hθ
      have hθ2 : |θ| ≤ 1 / (2 * (d : ℝ) * c) := by
        rw [abs_le, show 1 / (2 * (d : ℝ) * c) = r₀ by dsimp [r₀]; ring]; exact hθ
      exact mul_le_mul (expSumCap_add_div_le_of_not_dvd (Y := d) (by omega) (by omega) hndvd_d hθ1)
        (expSumCap_add_div_le_of_not_dvd (Y := c) (by omega) (by omega) hndvd_c hθ2)
        (Real.expSumCap_nonneg hc_pos.le _)
        (mul_nonneg zero_le_two (inv_nonneg.mpr (Real.distInt_nonneg _)))
    have hle_const := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_shifted_expSumCap_mul intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
    have hlen : r₀ - -r₀ = 1 / ((c : ℝ) * d) := by
      dsimp [r₀]; field_simp [hc_pos.ne', hd_pos.ne']; ring
    rw [hlen] at hle_const
    refine hle_const.trans_eq ?_; ring
  have hinj : Set.InjOn (fun ℓ ↦ (ℓ % c, ℓ % d)) (S : Set ℕ) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [Finset.mem_coe] at hℓ₁ hℓ₂
    obtain ⟨_, hℓ₁_le, _, _⟩ := hS ℓ₁ hℓ₁
    obtain ⟨_, hℓ₂_le, _, _⟩ := hS ℓ₂ hℓ₂
    have hp := Prod.mk.inj heq
    exact eq_of_mod_eq_of_lt_mul hcop (lt_of_le_of_lt hℓ₁_le (by omega))
      (lt_of_le_of_lt hℓ₂_le (by omega)) hp.1 hp.2
  have himg_sub : S.image (fun ℓ ↦ (ℓ % c, ℓ % d)) ⊆
      Finset.Icc 1 (c - 1) ×ˢ Finset.Icc 1 (d - 1) := by
    intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨ℓ, hℓ, rfl⟩
    have hne_c : ℓ % c ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp (hS ℓ hℓ).2.2.1
    have hne_d : ℓ % d ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp (hS ℓ hℓ).2.2.2
    have hlt_c : ℓ % c < c := Nat.mod_lt ℓ (by omega)
    have hlt_d : ℓ % d < d := Nat.mod_lt ℓ (by omega)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsum_prod :
      ∑ p ∈ Finset.Icc 1 (c - 1) ×ˢ Finset.Icc 1 (d - 1),
          (Real.distInt ((p.1 : ℝ) / c))⁻¹ * (Real.distInt ((p.2 : ℝ) / d))⁻¹ =
        (∑ r ∈ Finset.Icc 1 (c - 1), (Real.distInt ((r : ℝ) / c))⁻¹) *
          (∑ s ∈ Finset.Icc 1 (d - 1), (Real.distInt ((s : ℝ) / d))⁻¹) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only
    exact (Finset.mul_sum _ _ _).symm
  calc ∑ ℓ ∈ S, ∫ θ in (-r₀)..r₀, Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) *
          Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c)
      ≤ ∑ ℓ ∈ S, (4 / ((c : ℝ) * d)) *
          ((Real.distInt ((ℓ : ℝ) / c))⁻¹ * (Real.distInt ((ℓ : ℝ) / d))⁻¹) :=
        Finset.sum_le_sum hint_term
    _ = (4 / ((c : ℝ) * d)) * ∑ ℓ ∈ S,
          (Real.distInt (((ℓ % c : ℕ) : ℝ) / c))⁻¹ *
            (Real.distInt (((ℓ % d : ℕ) : ℝ) / d))⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [distInt_nat_div_eq_mod (by omega) ℓ, distInt_nat_div_eq_mod (by omega) ℓ]
    _ = (4 / ((c : ℝ) * d)) * ∑ p ∈ S.image (fun ℓ ↦ (ℓ % c, ℓ % d)),
          (Real.distInt ((p.1 : ℝ) / c))⁻¹ * (Real.distInt ((p.2 : ℝ) / d))⁻¹ := by
        rw [Finset.sum_image (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ hinj hℓ₁ hℓ₂ heq)]
    _ ≤ (4 / ((c : ℝ) * d)) * ∑ p ∈ Finset.Icc 1 (c - 1) ×ˢ Finset.Icc 1 (d - 1),
          (Real.distInt ((p.1 : ℝ) / c))⁻¹ * (Real.distInt ((p.2 : ℝ) / d))⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          (fun _ _ _ ↦ mul_nonneg (inv_nonneg.mpr (Real.distInt_nonneg _))
            (inv_nonneg.mpr (Real.distInt_nonneg _)))) (by positivity)
    _ ≤ (4 / ((c : ℝ) * d)) *
          ((2 * (c : ℝ) * (1 + Real.log c)) * (2 * (d : ℝ) * (1 + Real.log d))) := by
        rw [hsum_prod]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (sum_Icc_inv_distInt_div_le hc)
          (sum_Icc_inv_distInt_div_le hd) (Finset.sum_nonneg fun _ _ ↦
            inv_nonneg.mpr (Real.distInt_nonneg _)) (by positivity)) (by positivity)
    _ = 16 * (1 + Real.log c) * (1 + Real.log d) := by
        field_simp [hc_pos.ne', hd_pos.ne']; ring

private lemma ioc_tail_subset_biUnion {c d : ℕ} (hcd_ge : 10 ≤ c * d) :
    Set.Ioc (1 / (2 * Real.sqrt ((c : ℝ) * d))) (1 / 2) ⊆
      ⋃ ℓ ∈ Finset.Icc 1 (c * d / 2),
        Set.Ioc ((ℓ : ℝ) / ((c : ℝ) * d) - 1 / (2 * ((c : ℝ) * d)))
          ((ℓ : ℝ) / ((c : ℝ) * d) + 1 / (2 * ((c : ℝ) * d))) := by
  have hcd_pos : (0 : ℝ) < (c : ℝ) * d := by
    have : (10 : ℝ) ≤ (c : ℝ) * d := by exact_mod_cast hcd_ge
    linarith
  have hsqrt_le : Real.sqrt ((c : ℝ) * d) ≤ (c : ℝ) * d := by
    refine Real.sqrt_le_iff.mpr ⟨hcd_pos.le, ?_⟩
    have : (1 : ℝ) ≤ (c : ℝ) * d := by
      have : (10 : ℝ) ≤ (c : ℝ) * d := by exact_mod_cast hcd_ge
      linarith
    nlinarith
  intro α hα
  rw [Set.mem_Ioc] at hα
  have hα_gt : 1 / (2 * ((c : ℝ) * d)) < α :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.mpr hcd_pos))
      (by linarith)) hα.1
  set y : ℝ := α * ((c : ℝ) * d) - 1 / 2
  have hy_pos : 0 < y := by
    have h1 : 1 / 2 < α * ((c : ℝ) * d) := (div_lt_iff₀ hcd_pos).mp (by
      have : 1 / (2 * ((c : ℝ) * d)) = (1 / 2 : ℝ) / ((c : ℝ) * d) := by ring
      linarith)
    dsimp [y]; linarith
  set ℓ : ℕ := ⌈y⌉₊
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr hy_pos
  have hℓ_hi : ℓ ≤ c * d / 2 := by
    refine Nat.ceil_le.mpr ?_
    have hα_mul : α * ((c : ℝ) * d) ≤ ((c * d : ℕ) : ℝ) / 2 := by
      have h1 : α * ((c : ℝ) * d) ≤ (1 / 2 : ℝ) * ((c : ℝ) * d) :=
        mul_le_mul_of_nonneg_right hα.2 hcd_pos.le
      have hcast : ((c * d : ℕ) : ℝ) = (c : ℝ) * d := by push_cast; ring
      linarith
    have hdiv_real : ((c * d : ℕ) : ℝ) ≤ 2 * ((c * d / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : c * d ≤ 2 * (c * d / 2) + 1)
    dsimp [y]; linarith
  have hℓ_lo_lt : (ℓ : ℝ) - 1 < y := by
    have h1 : ((ℓ - 1 : ℕ) : ℝ) < y := Nat.lt_ceil.mp (by omega)
    rwa [Nat.cast_sub hℓ1, Nat.cast_one] at h1
  have hℓ_hi_le : y ≤ (ℓ : ℝ) := Nat.le_ceil y
  refine Set.mem_iUnion₂.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ1, hℓ_hi⟩, Set.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · have hsub : (ℓ : ℝ) / ((c : ℝ) * d) - 1 / (2 * ((c : ℝ) * d)) =
        ((ℓ : ℝ) - 1 / 2) / ((c : ℝ) * d) := by field_simp [hcd_pos.ne']
    rw [hsub, div_lt_iff₀ hcd_pos]; dsimp [y] at hℓ_lo_lt; linarith
  · have hadd : (ℓ : ℝ) / ((c : ℝ) * d) + 1 / (2 * ((c : ℝ) * d)) =
        ((ℓ : ℝ) + 1 / 2) / ((c : ℝ) * d) := by field_simp [hcd_pos.ne']
    rw [hadd, le_div_iff₀ hcd_pos]; dsimp [y] at hℓ_hi_le; linarith

/-- Half-interval mean-value bound for the product of geometric-progression caps:
$\int_0^{1/2} \kappa(d, c\alpha)\,\kappa(c, d\alpha)\,d\alpha \le 1000\,(\log g_{c,d})^2$. -/
theorem integral_zero_half_expSumCap_mul_le {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
        Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α) ≤
      1000 * (Real.log (frobeniusBound c d)) ^ 2 := by
  set F : ℝ → ℝ := fun α ↦ Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α)
  set g : ℕ := frobeniusBound c d
  have hc2 : 2 ≤ c := by omega
  have hcd_ge10 : 10 ≤ c * d := by
    rcases eq_or_lt_of_le hc2 with rfl | hc3
    · have hne4 : d ≠ 4 := by
        rintro rfl; have h2 : 2 ∣ Nat.gcd 2 4 := by decide
        rw [hcop.gcd_eq_one] at h2; omega
      have hd5 : 5 ≤ d := by omega
      nlinarith
    · have hd4 : 4 ≤ d := by omega
      nlinarith
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcd_pos : (0 : ℝ) < (c : ℝ) * d := mul_pos hc_pos hd_pos
  have hg3 : 3 ≤ g := three_le_frobeniusBound hc2 hcd hcop hne
  have hlog_ge1 : 1 < Real.log g :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hg3))
  have hlog_sq_ge1 : 1 ≤ (Real.log g) ^ 2 := one_le_pow₀ hlog_ge1.le
  have hlog_le_sq : Real.log g ≤ (Real.log g) ^ 2 := by nlinarith
  have hlog_cd : Real.log ((c : ℝ) * d) ≤ 3 * Real.log g :=
    log_mul_le_three_log_frobeniusBound hc hcd hcop hne
  set A : ℝ := 1 / ((c : ℝ) * d)
  set B : ℝ := 1 / (2 * Real.sqrt ((c : ℝ) * d))
  have hA_pos : 0 < A := by positivity
  have hA_le_B : A ≤ B := by
    dsimp [A, B]; refine one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.mpr hcd_pos)) ?_
    have h4cd : 4 ≤ (c : ℝ) * d := by exact_mod_cast (by omega : 4 ≤ c * d)
    have hsq : (2 * Real.sqrt ((c : ℝ) * d)) ^ 2 ≤ ((c : ℝ) * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcd_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg ((c : ℝ) * d)]
  have hB_le_half : B ≤ 1 / 2 := by
    dsimp [B]; refine one_div_le_one_div_of_le two_pos ?_
    have h1cd : (1 : ℝ) ≤ (c : ℝ) * d := by exact_mod_cast (by omega : 1 ≤ c * d)
    linarith [Real.one_le_sqrt.mpr h1cd]
  have hint_iv : ∀ a b : ℝ, IntervalIntegrable F volume a b :=
    fun _ _ ↦ intervalIntegrable_iff.mpr (integrableOn_expSumCap_mul measure_Ioc_lt_top)
  have hsplit1 : ∫ α in (0 : ℝ)..(1 / 2 : ℝ), F α =
      (∫ α in (0 : ℝ)..A, F α) + (∫ α in A..B, F α) + (∫ α in B..(1 / 2 : ℝ), F α) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_iv 0 A)
        ((hint_iv A B).trans (hint_iv B (1 / 2))),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_iv A B) (hint_iv B (1 / 2))]; ring
  have hpiece1 : ∫ α in (0 : ℝ)..A, F α ≤ 1 := by
    have hpt : ∀ α ∈ Set.Icc (0 : ℝ) A, F α ≤ (c : ℝ) * d := fun α _ ↦
      (mul_le_mul (Real.expSumCap_le_left (d : ℝ) _)
        (Real.expSumCap_le_left (c : ℝ) _) (Real.expSumCap_nonneg hc_pos.le _)
        hd_pos.le).trans_eq (mul_comm _ _)
    have hmono := intervalIntegral.integral_mono_on hA_pos.le (hint_iv 0 A)
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    refine hmono.trans_eq ?_; dsimp [A]; field_simp [hcd_pos.ne']
  have hpiece2 : ∫ α in A..B, F α ≤ 3 * Real.log g := by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc A B := by
      intro h0; rw [Set.mem_uIcc] at h0; rcases h0 with ⟨h0a, _⟩ | ⟨h0b, _⟩ <;> linarith
    have hint_inv : IntervalIntegrable (fun α : ℝ ↦ α⁻¹) volume A B :=
      intervalIntegrable_inv_iff.mpr (Or.inr hnot0)
    have hpt : ∀ α ∈ Set.Icc A B, F α ≤ α⁻¹ := fun α hα ↦ by
      rw [Set.mem_Icc] at hα
      have hcα_half : (c : ℝ) * α ≤ 1 / 2 := by
        have h1 : (c : ℝ) * α ≤ (c : ℝ) * B := mul_le_mul_of_nonneg_left hα.2 hc_pos.le
        have hsq : ((c : ℝ) * B) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          dsimp [B]
          rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hcd_pos.le,
            mul_one_div, div_le_iff₀ (by positivity)]
          have hcd_le : (c : ℝ) < d := by exact_mod_cast hcd
          nlinarith
        have hB_nn : 0 ≤ (c : ℝ) * B := by dsimp [B]; positivity
        nlinarith
      have hdist : Real.distInt ((c : ℝ) * α) = (c : ℝ) * α :=
        distInt_eq_self_of_nonneg_of_le_half (mul_pos hc_pos (hA_pos.trans_le hα.1)).le hcα_half
      have hdist_pos : 0 < Real.distInt ((c : ℝ) * α) := by
        rw [hdist]; exact mul_pos hc_pos (hA_pos.trans_le hα.1)
      have h1 : Real.expSumCap d ((c : ℝ) * α) ≤ ((c : ℝ) * α)⁻¹ :=
        (Real.expSumCap_le_inv_distInt hdist_pos).trans_eq (by rw [hdist])
      calc F α
          ≤ ((c : ℝ) * α)⁻¹ * c := mul_le_mul h1 (Real.expSumCap_le_left c _)
            (Real.expSumCap_nonneg hc_pos.le _)
            (inv_nonneg.mpr (mul_pos hc_pos (hA_pos.trans_le hα.1)).le)
        _ = α⁻¹ := by field_simp [hc_pos.ne', (hA_pos.trans_le hα.1).ne']
    have hmono := intervalIntegral.integral_mono_on hA_le_B (hint_iv A B) hint_inv hpt
    rw [integral_inv hnot0] at hmono
    have hBA_pos : 0 < B / A := div_pos (hA_pos.trans_le hA_le_B) hA_pos
    have hBA_le : B / A ≤ (c : ℝ) * d := by
      dsimp [A]; rw [one_div, div_inv_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hB_le_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
        hcd_pos.le).trans_eq (one_mul _)
    exact hmono.trans ((Real.log_le_log hBA_pos hBA_le).trans hlog_cd)
  have hpiece3 : ∫ α in B..(1 / 2 : ℝ), F α ≤
      16 * (1 + Real.log c) * (1 + Real.log d) + 4 * (1 + Real.log c) + 4 * (1 + Real.log d) := by
    let I : ℕ → Set ℝ := fun ℓ ↦
      Set.Ioc ((ℓ : ℝ) / ((c : ℝ) * d) - 1 / (2 * ((c : ℝ) * d)))
        ((ℓ : ℝ) / ((c : ℝ) * d) + 1 / (2 * ((c : ℝ) * d)))
    let S : Finset ℕ := Finset.Icc 1 (c * d / 2)
    have hF_nn : ∀ α, 0 ≤ F α := fun α ↦
      mul_nonneg (Real.expSumCap_nonneg hd_pos.le _) (Real.expSumCap_nonneg hc_pos.le _)
    have hcov : Set.Ioc B (1 / 2) ⊆ ⋃ ℓ ∈ S, I ℓ := ioc_tail_subset_biUnion hcd_ge10
    have hdisj_I : (S : Set ℕ).Pairwise (Function.onFun Disjoint I) := by
      have hlt : ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ → Disjoint (I ℓ₁) (I ℓ₂) := by
        intro ℓ₁ ℓ₂ h12; refine Set.disjoint_left.mpr fun α h1 h2 ↦ ?_
        dsimp only [I] at h1 h2; rw [Set.mem_Ioc] at h1 h2
        have hstep : (ℓ₁ : ℝ) + 1 ≤ ℓ₂ := by exact_mod_cast (by omega : ℓ₁ + 1 ≤ ℓ₂)
        have hsub : 1 / ((c : ℝ) * d) ≤ (ℓ₂ : ℝ) / ((c : ℝ) * d) - (ℓ₁ : ℝ) / ((c : ℝ) * d) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hcd_pos.le
        have htwo : 2 * (1 / (2 * ((c : ℝ) * d))) = 1 / ((c : ℝ) * d) := by field_simp [hcd_pos.ne']
        linarith
      intro ℓ₁ _ ℓ₂ _ hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact hlt ℓ₁ ℓ₂ h12
      · exact (hlt ℓ₂ ℓ₁ h21).symm
    have hint_union : IntegrableOn F (⋃ ℓ ∈ S, I ℓ) :=
      MeasureTheory.integrableOn_finset_iUnion.mpr fun _ _ ↦
        integrableOn_expSumCap_mul measure_Ioc_lt_top
    have hint_mono : ∫ α in B..(1 / 2 : ℝ), F α ≤ ∑ ℓ ∈ S, ∫ α in I ℓ, F α := by
      rw [intervalIntegral.integral_of_le hB_le_half]
      refine (MeasureTheory.setIntegral_mono_set hint_union
        (Filter.Eventually.of_forall hF_nn) hcov.eventuallySubset).trans_eq ?_
      exact MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) hdisj_I
        fun _ _ ↦ integrableOn_expSumCap_mul measure_Ioc_lt_top
    set r₀ : ℝ := 1 / (2 * ((c : ℝ) * d))
    have hr₀_nn : 0 ≤ r₀ := by positivity
    have hshift_eq : ∑ ℓ ∈ S, ∫ α in I ℓ, F α =
        ∑ ℓ ∈ S, ∫ θ in (-r₀)..r₀,
          Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) *
            Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hle : (ℓ : ℝ) / ((c : ℝ) * d) - r₀ ≤ (ℓ : ℝ) / ((c : ℝ) * d) + r₀ := by linarith
      rw [← intervalIntegral.integral_of_le hle, sub_eq_add_neg ((ℓ : ℝ) / ((c : ℝ) * d))]
      have hcomp := intervalIntegral.integral_comp_add_left F ((ℓ : ℝ) / ((c : ℝ) * d))
        (a := -r₀) (b := r₀)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [F]
      have h1 : (c : ℝ) * ((ℓ : ℝ) / ((c : ℝ) * d) + θ) = (c : ℝ) * θ + (ℓ : ℝ) / d := by
        field_simp [hc_pos.ne', hd_pos.ne']; ring
      have h2 : (d : ℝ) * ((ℓ : ℝ) / ((c : ℝ) * d) + θ) = (d : ℝ) * θ + (ℓ : ℝ) / c := by
        field_simp [hc_pos.ne', hd_pos.ne']; ring
      rw [h1, h2]
    let J : ℕ → ℝ := fun ℓ ↦ ∫ θ in (-r₀)..r₀,
      Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) *
        Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c)
    let S₁ := S.filter (fun ℓ ↦ ¬ c ∣ ℓ ∧ ¬ d ∣ ℓ)
    let S₂ := S.filter (fun ℓ ↦ ¬ c ∣ ℓ ∧ d ∣ ℓ)
    let S₃ := S.filter (fun ℓ ↦ c ∣ ℓ ∧ ¬ d ∣ ℓ)
    have hS4 : S.filter (fun ℓ ↦ c ∣ ℓ ∧ d ∣ ℓ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ; rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
      have hle := Nat.le_of_dvd hℓ.1.1 (hcop.mul_dvd_of_dvd_of_dvd hℓ.2.1 hℓ.2.2); omega
    have hsplit_S : ∑ ℓ ∈ S, J ℓ = ∑ ℓ ∈ S₁, J ℓ + ∑ ℓ ∈ S₂, J ℓ + ∑ ℓ ∈ S₃, J ℓ := by
      have hsplit_c := Finset.sum_filter_add_sum_filter_not S (fun ℓ ↦ c ∣ ℓ) J
      have hsplit_nc := Finset.sum_filter_add_sum_filter_not
        (S.filter (fun ℓ ↦ ¬ c ∣ ℓ)) (fun ℓ ↦ d ∣ ℓ) J
      have hsplit_c' := Finset.sum_filter_add_sum_filter_not
        (S.filter (fun ℓ ↦ c ∣ ℓ)) (fun ℓ ↦ d ∣ ℓ) J
      simp only [Finset.filter_filter] at hsplit_nc hsplit_c'
      have hS4_sum : ∑ ℓ ∈ S.filter (fun ℓ ↦ c ∣ ℓ ∧ d ∣ ℓ), J ℓ = 0 := by
        rw [hS4, Finset.sum_empty]
      change _ = ∑ ℓ ∈ S₁, J ℓ + ∑ ℓ ∈ S₂, J ℓ + ∑ ℓ ∈ S₃, J ℓ
      linarith
    have hI_le : ∑ ℓ ∈ S₁, J ℓ ≤ 16 * (1 + Real.log c) * (1 + Real.log d) := by
      refine sum_case_both_not_dvd_le hc2 (by omega : 2 ≤ d) hcop S₁ fun ℓ hℓ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hℓ; exact ⟨hℓ.1.1, hℓ.1.2, hℓ.2.1, hℓ.2.2⟩
    have hII_le : ∑ ℓ ∈ S₂, J ℓ ≤ 4 * (1 + Real.log c) := by
      refine sum_case_one_dvd_le hc2 (by omega : 2 ≤ d) hcop S₂ fun ℓ hℓ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hℓ; exact ⟨hℓ.1.1, hℓ.1.2, hℓ.2.1, hℓ.2.2⟩
    have hIII_le : ∑ ℓ ∈ S₃, J ℓ ≤ 4 * (1 + Real.log d) := by
      have hrew : ∑ ℓ ∈ S₃, J ℓ =
          ∑ ℓ ∈ S₃, ∫ θ in (-(1 / (2 * ((d : ℝ) * c))))..(1 / (2 * ((d : ℝ) * c))),
            Real.expSumCap c ((d : ℝ) * θ + (ℓ : ℝ) / c) *
              Real.expSumCap d ((c : ℝ) * θ + (ℓ : ℝ) / d) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hcomm : (2 * ((d : ℝ) * c)) = 2 * ((c : ℝ) * d) := by ring
        dsimp only [J, r₀]; rw [hcomm]; exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
      rw [hrew]
      refine sum_case_one_dvd_le (by omega : 2 ≤ d) hc2 hcop.symm S₃ fun ℓ hℓ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
      exact ⟨hℓ.1.1, by rw [Nat.mul_comm]; exact hℓ.1.2, hℓ.2.2, hℓ.2.1⟩
    exact hint_mono.trans (hshift_eq ▸ (by linarith : ∑ ℓ ∈ S, J ℓ ≤ _))
  have hlog_c_le : 1 + Real.log c ≤ 4 * Real.log g := by
    have hle : Real.log c ≤ Real.log ((c : ℝ) * d) := Real.log_le_log hc_pos
      (le_mul_of_one_le_right hc_pos.le (by exact_mod_cast (by omega : 1 ≤ d)))
    linarith
  have hlog_d_le : 1 + Real.log d ≤ 4 * Real.log g := by
    have hle : Real.log d ≤ Real.log ((c : ℝ) * d) := Real.log_le_log hd_pos
      (le_mul_of_one_le_left hd_pos.le (by exact_mod_cast (by omega : 1 ≤ c)))
    linarith
  have h1d_nn : 0 ≤ 1 + Real.log d :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
  have hprod_le : 16 * (1 + Real.log c) * (1 + Real.log d) ≤ 256 * (Real.log g) ^ 2 := by
    have h1 := mul_le_mul hlog_c_le hlog_d_le h1d_nn (by positivity); nlinarith
  linarith

/-- Full-period mean-value bound for the product of geometric-progression caps:
$\int_0^1 \kappa(d, c\alpha)\,\kappa(c, d\alpha)\,d\alpha \le 2000\,(\log g_{c,d})^2$. -/
theorem integral_expSumCap_mul_le {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    ∫ α in (0 : ℝ)..1,
        Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α) ≤
      2000 * (Real.log (frobeniusBound c d)) ^ 2 := by
  set F : ℝ → ℝ := fun α ↦ Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α)
  have hsymm : ∀ α : ℝ, F (1 - α) = F α := fun α ↦ by
    dsimp only [F]
    have h1 : (c : ℝ) * (1 - α) = -((c : ℝ) * α) + (c : ℤ) := by push_cast; ring
    have h2 : (d : ℝ) * (1 - α) = -((d : ℝ) * α) + (d : ℤ) := by push_cast; ring
    rw [h1, h2, Real.expSumCap_add_intCast_right, Real.expSumCap_add_intCast_right,
      Real.expSumCap_neg_right, Real.expSumCap_neg_right]
  have hint1 : IntervalIntegrable F volume 0 (1 / 2) :=
    intervalIntegrable_iff.mpr (integrableOn_expSumCap_mul measure_Ioc_lt_top)
  have hint2 : IntervalIntegrable F volume (1 / 2) 1 :=
    intervalIntegrable_iff.mpr (integrableOn_expSumCap_mul measure_Ioc_lt_top)
  have hsplit : ∫ α in (0 : ℝ)..1, F α =
      (∫ α in (0 : ℝ)..(1 / 2 : ℝ), F α) + ∫ α in (1 / 2 : ℝ)..1, F α :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hhalf_eq : ∫ α in (1 / 2 : ℝ)..1, F α = ∫ α in (0 : ℝ)..(1 / 2 : ℝ), F α := by
    have hcomp := intervalIntegral.integral_comp_sub_left F (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    have hcongr : ∫ α in (1 / 2 : ℝ)..1, F (1 - α) = ∫ α in (1 / 2 : ℝ)..1, F α :=
      intervalIntegral.integral_congr fun α _ ↦ hsymm α
    rw [← hcongr, hcomp]; norm_num
  have hle := integral_zero_half_expSumCap_mul_le hc hcd hcop hne
  linarith

/-- **$L^1$ mean-value estimate for the pair exponential sum**:
$\int_0^1 \|h(-\alpha)\|\,d\alpha \le 8000\,(\log g_{c,d})^2$. -/
theorem integral_norm_frobeniusPairExpSum_le {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    ∫ α in (0 : ℝ)..1, ‖frobeniusPairExpSum c d (-α)‖ ≤
      8000 * (Real.log (frobeniusBound c d)) ^ 2 := by
  have hint_lhs : IntervalIntegrable (fun α ↦ ‖frobeniusPairExpSum c d (-α)‖) volume 0 1 :=
    ((continuous_frobeniusPairExpSum c d).comp continuous_neg).norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun α ↦ 4 * (Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α)))
      volume 0 1 :=
    (intervalIntegrable_iff.mpr (integrableOn_expSumCap_mul measure_Ioc_lt_top)).const_mul 4
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖frobeniusPairExpSum c d (-α)‖ ≤
        4 * (Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α)) := fun α _ ↦
    (norm_frobeniusPairExpSum_neg_le_cap (by omega) (by omega) α).trans_eq (by ring)
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hcap := integral_expSumCap_mul_le hc hcd hcop hne
  linarith

/-! ### 5. Minor-Arc Integral Estimate -/

/-- **Minor-arc integral estimate**: for $1 < c < d$ coprime with
$(c, d) \neq (2, 3)$ and $1 \le Q < (g_{c,d}/2)^{1/3}$,
$\left\|\int_{\mathfrak{m}(Q)} f(\alpha)\,h(-\alpha)\,d\alpha\right\| \le
2 \times 10^7 \bigl(g_{c,d} (\log g_{c,d})^6 Q^{-1/2} +
g_{c,d}^{4/5} (\log g_{c,d})^6\bigr)$. -/
theorem norm_integral_minorArcs_le {c d Q : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    ‖∫ α in minorArcs c d Q,
        frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)‖ ≤
      20000000 * ((frobeniusBound c d : ℝ) * (Real.log (frobeniusBound c d)) ^ 6 /
        Real.sqrt Q +
        (frobeniusBound c d : ℝ) ^ (4 / 5 : ℝ) * (Real.log (frobeniusBound c d)) ^ 6) := by
  set g : ℕ := frobeniusBound c d
  set M : ℝ := 2400 * ((g : ℝ) * (Real.log g) ^ 4 / Real.sqrt Q +
    (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log g) ^ 4)
  set F : ℝ → ℂ := fun α ↦ frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)
  set G : ℝ → ℝ := fun α ↦ ‖frobeniusPairExpSum c d (-α)‖
  set a₀ : ℝ := ((Q : ℝ) + 1) / g
  have hshifted_eq : shiftedUnitInterval c d Q = Set.Icc a₀ (1 + a₀) := rfl
  have hF_cont : Continuous F :=
    (continuous_frobeniusPrimeExpSum c d).mul
      ((continuous_frobeniusPairExpSum c d).comp continuous_neg)
  have hG_cont : Continuous G := ((continuous_frobeniusPairExpSum c d).comp continuous_neg).norm
  have hint_F : IntegrableOn (fun α ↦ ‖F α‖) (minorArcs c d Q) :=
    (hshifted_eq ▸ hF_cont.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (minorArcs_subset_shiftedUnitInterval c d Q)
  have hint_G_unit : IntegrableOn G (shiftedUnitInterval c d Q) :=
    hshifted_eq ▸ hG_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hint_G : IntegrableOn G (minorArcs c d Q) :=
    hint_G_unit.mono_set (minorArcs_subset_shiftedUnitInterval c d Q)
  have hstep1 : ‖∫ α in minorArcs c d Q, F α‖ ≤ ∫ α in minorArcs c d Q, ‖F α‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hstep2 : ∫ α in minorArcs c d Q, ‖F α‖ ≤ M * ∫ α in minorArcs c d Q, G α := by
    have hpt : ∀ α ∈ minorArcs c d Q, ‖F α‖ ≤ M * G α := fun α hα ↦ by
      dsimp only [F, G]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_frobeniusPrimeExpSum_le_of_mem_minorArcs hc hcd hQ hQlt hα) (norm_nonneg _)
    exact (MeasureTheory.setIntegral_mono_on hint_F (hint_G.const_mul M)
      (measurableSet_minorArcs c d Q) hpt).trans_eq (MeasureTheory.integral_const_mul M _)
  have hG_per : Function.Periodic G 1 := fun α ↦ by
    dsimp only [G]; rw [show -(α + 1) = -α - 1 by ring]
    have hper : frobeniusPairExpSum c d (-α - 1) = frobeniusPairExpSum c d (-α) := by
      have h1 := (frobeniusPairExpSum_periodic c d (-α - 1)).symm; simpa [sub_add_cancel] using h1
    rw [hper]
  have hstep3 : ∫ α in minorArcs c d Q, G α ≤ ∫ α in (0 : ℝ)..1, G α := by
    have hmono := MeasureTheory.setIntegral_mono_set hint_G_unit
      (Filter.Eventually.of_forall fun α ↦ norm_nonneg _)
      (minorArcs_subset_shiftedUnitInterval c d Q).eventuallySubset
    have hIcc_eq : ∫ α in shiftedUnitInterval c d Q, G α = ∫ α in a₀..(a₀ + 1), G α := by
      rw [hshifted_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, add_comm 1 a₀,
        ← intervalIntegral.integral_of_le (by linarith : a₀ ≤ a₀ + 1)]
    have hshift := hG_per.intervalIntegral_add_eq 0 a₀
    rw [zero_add] at hshift; linarith
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne
  have hlog_nn : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))
  have hM_nn : 0 ≤ M := by positivity
  have hL1 := integral_norm_frobeniusPairExpSum_le hc hcd hcop hne
  have hcomb : M * (8000 * (Real.log g) ^ 2) ≤
      20000000 * ((g : ℝ) * (Real.log g) ^ 6 / Real.sqrt Q +
        (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log g) ^ 6) := by
    rw [show M * (8000 * (Real.log g) ^ 2) = 19200000 * ((g : ℝ) * (Real.log g) ^ 6 / Real.sqrt Q +
      (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log g) ^ 6) by dsimp only [M]; ring]
    have hnn : 0 ≤ (g : ℝ) * (Real.log g) ^ 6 / Real.sqrt Q +
        (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log g) ^ 6 := by positivity
    linarith
  calc ‖∫ α in minorArcs c d Q, F α‖
      ≤ ∫ α in minorArcs c d Q, ‖F α‖ := hstep1
    _ ≤ M * ∫ α in minorArcs c d Q, G α := hstep2
    _ ≤ M * ∫ α in (0 : ℝ)..1, G α := mul_le_mul_of_nonneg_left hstep3 hM_nn
    _ ≤ M * (8000 * (Real.log g) ^ 2) := mul_le_mul_of_nonneg_left hL1 hM_nn
    _ ≤ 20000000 * ((g : ℝ) * (Real.log g) ^ 6 / Real.sqrt Q +
          (g : ℝ) ^ (4 / 5 : ℝ) * (Real.log g) ^ 6) := hcomb

end Papers.arxiv_2309_09796
