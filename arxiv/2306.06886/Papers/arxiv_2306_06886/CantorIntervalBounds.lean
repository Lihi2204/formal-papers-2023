module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.CantorJumpMeasure

/-!
# Repaired Lemma 5.13: Fundamental Interval Measure Bounds for Exponents $s' < s$

This module formalizes the repaired version of Lemma 5.13 from
Section 5.2.4 of Brown-Sarre, González Robert, and Hussain (`arXiv:2306.06886v1`), proved under
standard Lean axioms. While the literal statement at $s = s_M(B)$ fails along $n = n_k - 1$
(`not_cantorMeasure_fundamentalInterval_le_diam_rpow_self`), for every smaller exponent
$s' \in (0, s)$ there exists a uniform constant $C > 0$ such that
$\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^{s'}$ for all $n \ge 1$ and $\mathbf{d} \in D_n$.

## Main declarations

* `Papers.arxiv_2306_06886.diam_fundamentalInterval_le_lurothCylinderLength`: upper diameter
  bound $|J_n(\mathbf{d})| \le |I_n(\mathbf{d})|$.
* `Papers.arxiv_2306_06886.exists_cantorMeasure_fundamentalInterval_le_rpow_aux`,
  `Papers.arxiv_2306_06886.exists_cantorMeasure_fundamentalInterval_le_rpow`: repaired Lemma 5.13
  giving $\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^{s'}$ uniformly over $n \ge 1$ and
  $\mathbf{d} \in D_n$ for every $s' \in (0, s)$.

## Source correspondence

* Section 5.2.4 (`\label{LE:TEO04:LB:BOLAS}`, lines 1625–1839): repaired fundamental interval
  measure bound (`exists_cantorMeasure_fundamentalInterval_le_rpow`).

## Formalization Notes

* Lemma 5.13 (`\label{LE:TEO04:LB:BOLAS}`, lines 1625–1631 of `arXiv:2306.06886v1`) asserts
  $\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^s$ at $s = s_M(B)$, which fails super-exponentially
  at $n = n_k - 1$ (`not_cantorMeasure_fundamentalInterval_le_diam_rpow_self`). Replacing $s$ with
  any $s' \in (0, s)$ restores the uniform bound across all levels $n \ge 1$ because the
  super-exponential normal-block decay $\alpha_0^{-(s - s') n_k}$ dominates the jump products
  $\prod_{r=1}^{k-1} 64 (\alpha_0 \alpha_1)^{n_r}$ (`k * ∑_{r=1}^{k-1} n_r ≤ n_k`).
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

private lemma rpow_diam_factor {c A D₀ D s' : ℝ} (hc : 1 ≤ c) (hA : 0 < A) (hD₀ : 0 < D₀)
    (hs' : s' ∈ Set.Ioo 0 1) (hgt : 1 / (c * A) * D₀ < D) :
    (1 / A) ^ s' * D₀ ^ s' ≤ c * D ^ s' := by
  have hc0 : 0 < c := by linarith
  have h1 : (1 / (c * A) * D₀) ^ s' ≤ D ^ s' := Real.rpow_le_rpow (by positivity) hgt.le hs'.1.le
  have hcs : c ^ s' ≤ c := by simpa using Real.rpow_le_rpow_of_exponent_le hc hs'.2.le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hc0 s').le).trans
    (mul_le_mul_of_nonneg_right hcs (Real.rpow_nonneg (lt_trans (by positivity) hgt).le s')))
  rw [← Real.mul_rpow hc0.le (by positivity), ← Real.mul_rpow (by positivity) hD₀.le]
  exact le_of_eq (congrArg (· ^ s') (by field_simp [hc0.ne', hA.ne']))

private lemma pred_jump_rpow_bound {α₀ α₁ s s' : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ a ∈ Finset.Icc 2 M, 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s)) = 1)
    (hs' : s' ∈ Set.Ioo 0 s) :
    ∃ C₁ ≥ (2 : ℝ), ∀ k ≥ 1, ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq k - 1),
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
        C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := by
  have hα₀1 : 1 < α₀ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hα₁1 : 1 < α₁ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.1
  have hα₀ : 0 < α₀ := zero_lt_one.trans hα₀1
  have hs'1 : s' < 1 := hs'.2.trans hs.2
  have hαε : 1 < α₀ ^ (s - s') := Real.one_lt_rpow hα₀1 (sub_pos.2 hs'.2)
  obtain ⟨K₁, hK₁⟩ := (tendsto_pow_atTop_atTop_of_one_lt hαε).eventually
    (Filter.eventually_ge_atTop (64 * α₀ ^ 2 * α₁)) |>.exists
  let K₀ : ℕ := max 2 K₁
  let C₁ : ℝ := 2 * (64 * α₀ ^ 2 * α₁) ^ (∑ r ∈ Finset.Icc 1 K₀, nSeq r)
  have hbase1 : 1 ≤ 64 * α₀ ^ 2 * α₁ := by nlinarith [sq_nonneg α₀]
  have hC₁ : 2 ≤ C₁ := by
    have : 1 ≤ (64 * α₀ ^ 2 * α₁) ^ (∑ r ∈ Finset.Icc 1 K₀, nSeq r) := one_le_pow₀ hbase1
    dsimp [C₁]; linarith
  refine ⟨C₁, hC₁, fun k hk d hd ↦ ?_⟩
  have h3k := three_mul_le_admissibleJumpSeq hn hk
  have hd2 := two_le_of_mem_cantorPrefixSet hn hd
  have hL_pos := lurothCylinderLength_pos hd2
  have hJ_gt := (diam_fundamentalInterval_pred_jump_bounds hn hM hk hd2).1
  have hJ_pos : 0 < Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) :=
    lt_trans (by positivity) hJ_gt
  let a : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ nSeq k - 1 then d ⟨m - 1, by omega⟩ else 2
  have hratio_le : (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
      (lurothCylinderLength d) ^ s' ≤
      α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) := by
    rw [cantorMeasureReal_fundamentalInterval hn hM hsum (by omega) hd,
      lurothCylinderLength_rpow_eq hd2, ← Finset.prod_div_distrib,
      show (∏ j : Fin (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq (j.1 + 1) (d j) /
          (1 / ((d j : ℝ) * ((d j : ℝ) - 1))) ^ s') =
        ∏ m ∈ Finset.Icc 1 (nSeq k - 1), cantorCoordWeightReal α₀ α₁ s M nSeq m (a m) /
          (1 / ((a m : ℝ) * ((a m : ℝ) - 1))) ^ s' by
        rw [← prod_fin_eq_prod_Icc]; exact Finset.prod_congr rfl fun j _ ↦ by simp [a, j.2]]
    exact prod_ratio_pred_jump_le hn hM hs hs' a hk fun m hm ↦ by
      have hmb := Finset.mem_Icc.1 hm
      simpa [a, hmb, show m - 1 + 1 = m by omega] using
        mem_cantorPrefixSet_iff.1 hd ⟨m - 1, by omega⟩
  have hL_div : (lurothCylinderLength d) ^ s' /
      (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' ≤ 2 * α₀ ^ (s' * (nSeq k : ℝ)) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hJ_pos s')]
    have hle : lurothCylinderLength d ≤
        2 * α₀ ^ (nSeq k) * Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := by
      have := mul_lt_mul_of_pos_left hJ_gt (by positivity : 0 < 2 * α₀ ^ (nSeq k))
      rw [one_div, mul_inv_cancel_left₀ (by positivity)] at this; linarith
    have h2s : (2 : ℝ) ^ s' ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs'1.le
    calc (lurothCylinderLength d) ^ s'
        ≤ (2 * α₀ ^ (nSeq k) * Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' :=
          Real.rpow_le_rpow hL_pos.le hle hs'.1.le
      _ = (2 : ℝ) ^ s' * α₀ ^ (s' * (nSeq k : ℝ)) *
            (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := by
          rw [Real.mul_rpow (by positivity) hJ_pos.le, Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast α₀, ← Real.rpow_mul hα₀.le, mul_comm (nSeq k : ℝ) s']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2s (by positivity))
          (by positivity)
  suffices hq : (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
      (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' ≤ C₁ from
    (div_le_iff₀ (Real.rpow_pos_of_pos hJ_pos s')).1 hq
  have hquot : (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
      (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' ≤
      2 * α₀ ^ (-(s - s') * (nSeq k : ℝ)) * α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) := by
    have hmul := mul_le_mul hratio_le hL_div (by positivity) (by positivity)
    have hLs : (lurothCylinderLength d) ^ s' ≠ 0 := (Real.rpow_pos_of_pos hL_pos s').ne'
    rw [show (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
        (lurothCylinderLength d) ^ s' *
        ((lurothCylinderLength d) ^ s' / (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s') =
        (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
          (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' by field_simp] at hmul
    refine hmul.trans_eq ?_
    have hcomb : α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) * α₀ ^ (s' * (nSeq k : ℝ)) =
        α₀ ^ (-(s - s') * (nSeq k : ℝ)) * α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hα₀, ← Real.rpow_add hα₀, Nat.cast_sub (by omega : 2 * k - 1 ≤ nSeq k)]
      congr 1; ring
    rw [show α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) *
        (2 * α₀ ^ (s' * (nSeq k : ℝ))) =
      2 * (α₀ ^ (-s * ((nSeq k - (2 * k - 1) : ℕ) : ℝ)) * α₀ ^ (s' * (nSeq k : ℝ))) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) by ring, hcomb]; ring
  refine hquot.trans ?_
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show 1 - 1 = 0 by rfl, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one,
      show 2 * 1 - 1 = 1 by rfl, Nat.cast_one, mul_one]
    have hneg : α₀ ^ (-(s - s') * (nSeq 1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hα₀1.le (by nlinarith [hs'.2])
    have hαs : α₀ ^ s ≤ α₀ := by simpa using Real.rpow_le_rpow_of_exponent_le hα₀1.le hs.2.le
    have hS1 : 1 ≤ ∑ r ∈ Finset.Icc 1 K₀, nSeq r := by
      have h1K : 1 ≤ K₀ := le_trans (by decide : 1 ≤ 2) (le_max_left 2 K₁)
      have := Finset.single_le_sum (f := nSeq) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.2 ⟨le_rfl, h1K⟩)
      have := three_mul_le_admissibleJumpSeq hn le_rfl; omega
    have hα_le : α₀ ≤ (64 * α₀ ^ 2 * α₁) ^ (∑ r ∈ Finset.Icc 1 K₀, nSeq r) :=
      (by nlinarith : α₀ ≤ 64 * α₀ ^ 2 * α₁).trans
        (by simpa using pow_le_pow_right₀ hbase1 hS1)
    have : 2 * α₀ ^ (-(s - s') * (nSeq 1 : ℝ)) * α₀ ^ s ≤ 2 * 1 * α₀ := by gcongr
    dsimp [C₁]; linarith
  · let S : ℕ := ∑ r ∈ Finset.Icc 1 (k - 1), nSeq r
    have hS3 : 3 * (k - 1) ≤ S := by
      calc 3 * (k - 1) = ∑ _r ∈ Finset.Icc 1 (k - 1), 3 := by
            rw [Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, smul_eq_mul]
            ring
        _ ≤ S := Finset.sum_le_sum fun r hr ↦ by
            have hr1 := (Finset.mem_Icc.1 hr).1
            have := three_mul_le_admissibleJumpSeq hn hr1; omega
    have hsparse : k * S ≤ nSeq k :=
      ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.2.2.2.2.2.2 k hk2
    have hprod_eq : (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) =
        (64 : ℝ) ^ (k - 1) * (α₀ * α₁) ^ S := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show k - 1 + 1 - 1 = k - 1 by omega, Finset.prod_pow_eq_pow_sum]
    have h64 : (64 : ℝ) ^ (k - 1) ≤ (64 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
    have hα_mid : α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) ≤ α₀ ^ S := by
      rw [← Real.rpow_natCast α₀ S]
      refine Real.rpow_le_rpow_of_exponent_le hα₀1.le ?_
      have : ((2 * k - 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 2 * k - 1 ≤ S)
      nlinarith [hs.2]
    have hneg_le : α₀ ^ (-(s - s') * (nSeq k : ℝ)) ≤ (((α₀ ^ (s - s')) ^ k)⁻¹) ^ S := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hα₀.le, ← Real.rpow_neg hα₀.le,
        ← Real.rpow_natCast _ S, ← Real.rpow_mul hα₀.le]
      refine Real.rpow_le_rpow_of_exponent_le hα₀1.le ?_
      have : (k : ℝ) * (S : ℝ) ≤ (nSeq k : ℝ) := by exact_mod_cast hsparse
      nlinarith [hs'.2]
    have hcomb : 2 * α₀ ^ (-(s - s') * (nSeq k : ℝ)) * α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (64 * (α₀ * α₁) ^ (nSeq r))) ≤
        2 * (64 * α₀ ^ 2 * α₁ / (α₀ ^ (s - s')) ^ k) ^ S := by
      rw [hprod_eq]
      calc 2 * α₀ ^ (-(s - s') * (nSeq k : ℝ)) * α₀ ^ (s * ((2 * k - 1 : ℕ) : ℝ)) *
              ((64 : ℝ) ^ (k - 1) * (α₀ * α₁) ^ S)
          ≤ 2 * (((α₀ ^ (s - s')) ^ k)⁻¹) ^ S * α₀ ^ S * ((64 : ℝ) ^ S * (α₀ * α₁) ^ S) := by
            gcongr
        _ = 2 * (64 * α₀ ^ 2 * α₁ / (α₀ ^ (s - s')) ^ k) ^ S := by
            rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, mul_pow, sq, mul_pow]; ring
    refine hcomb.trans ?_
    by_cases hkK : K₀ ≤ k
    · have hle1 : 64 * α₀ ^ 2 * α₁ / (α₀ ^ (s - s')) ^ k ≤ 1 :=
        (div_le_one (by positivity)).2
          (hK₁.trans (pow_le_pow_right₀ hαε.le ((le_max_right 2 K₁).trans hkK)))
      have := pow_le_one₀ (n := S) (by positivity) hle1; linarith
    · have hS_le : S ≤ ∑ r ∈ Finset.Icc 1 K₀, nSeq r :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
      have hdiv_le : 64 * α₀ ^ 2 * α₁ / (α₀ ^ (s - s')) ^ k ≤ 64 * α₀ ^ 2 * α₁ :=
        div_le_self (by positivity) (one_le_pow₀ hαε.le)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le S)
        (by norm_num)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase1 hS_le)
          (by norm_num))

private lemma jump1_rpow_bound {α₀ α₁ s s' C₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ a ∈ Finset.Icc 2 M, 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s)) = 1)
    (hid1 : 1 / α₀ = (1 / (α₀ * α₁)) ^ s) (hs' : s' ∈ Set.Ioo 0 s) (hC₁ : 0 < C₁)
    (hpred : ∀ k ≥ 1, ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq k - 1),
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
        C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s')
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k) {d : Fin (n + 1) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1)) :
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
      16 * C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := by
  have hα₀1 : 1 < α₀ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hα₁1 : 1 < α₁ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.1
  have hinit := init_mem_cantorPrefixSet hd
  have h40 := (four_le_pow_admissibleJumpSeq hn hk).1
  have hpred_d : (cantorMeasure α₀ α₁ s M nSeq).real
      (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) ≤
      C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init d))) ^ s' := by
    have : n = nSeq k - 1 := by omega
    subst this; exact hpred k hk (Fin.init d) hinit
  have hJ0_pos : 0 < Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) := by
    have : n = nSeq k - 1 := by omega
    subst this
    have := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hinit)
    exact lt_trans (by positivity) (diam_fundamentalInterval_pred_jump_bounds hn hM hk
      (two_le_of_mem_cantorPrefixSet hn hinit)).1
  have hid1' : 1 / α₀ ≤ (1 / (α₀ * α₁)) ^ s' := hid1.le.trans
    (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (div_le_one_of_le₀ (by nlinarith) (by positivity)) hs'.2.le)
  have hpow_le : 1 / α₀ ^ (nSeq k) ≤ (1 / (α₀ ^ (nSeq k) * α₁ ^ (nSeq k))) ^ s' := by
    simpa [mul_pow] using one_div_pow_le_rpow_of_le (by linarith) (by positivity) hid1' (nSeq k)
  have hgt := diam_fundamentalInterval_jump_first_gt hn hM hk hnk hd
  rw [mul_assoc (8 : ℝ)] at hgt
  have hdiam := rpow_diam_factor (by norm_num) (by positivity) hJ0_pos ⟨hs'.1, hs'.2.trans hs.2⟩ hgt
  rw [cantorMeasureReal_fundamentalInterval_jump_first hn hM hsum hk hnk hd, div_eq_mul_inv,
    ← one_div, cantorDigitFinset_jump_first M hn hk]
  calc _ ≤ (C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init d))) ^ s') *
          (2 / α₀ ^ (nSeq k)) :=
        mul_le_mul hpred_d (inv_card_jumpIcc_lt_two_div h40).le (by positivity) (by positivity)
    _ = 2 * C₁ * ((1 / α₀ ^ (nSeq k)) *
          (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init d))) ^ s') := by ring
    _ ≤ 2 * C₁ * ((1 / (α₀ ^ (nSeq k) * α₁ ^ (nSeq k))) ^ s' *
          (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init d))) ^ s') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          (by positivity)
    _ ≤ 2 * C₁ * (8 * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s') :=
        mul_le_mul_of_nonneg_left hdiam (by positivity)
    _ = _ := by ring

private lemma jump2_rpow_bound {α₀ α₁ s s' C₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ a ∈ Finset.Icc 2 M, 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s)) = 1)
    (hid2 : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s) (hs' : s' ∈ Set.Ioo 0 s) (hC₁ : 0 < C₁)
    (hpred : ∀ k ≥ 1, ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq (nSeq k - 1),
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
        C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s')
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k) {d : Fin (n + 2) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 2)) :
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
      256 * C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := by
  have hα₀1 : 1 < α₀ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hα₁1 : 1 < α₁ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).2.1
  have hinit2 := init_mem_cantorPrefixSet (init_mem_cantorPrefixSet hd)
  obtain ⟨h40, h41⟩ := four_le_pow_admissibleJumpSeq hn hk
  have hpred_d : (cantorMeasure α₀ α₁ s M nSeq).real
      (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) ≤
      C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d)))) ^ s' := by
    have : n = nSeq k - 1 := by omega
    subst this; exact hpred k hk (Fin.init (Fin.init d)) hinit2
  have hJ0_pos : 0 < Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) := by
    have : n = nSeq k - 1 := by omega
    subst this
    have := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hinit2)
    exact lt_trans (by positivity) (diam_fundamentalInterval_pred_jump_bounds hn hM hk
      (two_le_of_mem_cantorPrefixSet hn hinit2)).1
  have hid2' : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s' := hid2.trans
    (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (div_le_one_of_le₀ (by nlinarith [sq_nonneg α₁]) (by positivity)) hs'.2.le)
  have hpow_le : 1 / (α₀ ^ (nSeq k) * α₁ ^ (nSeq k)) ≤
      (1 / (α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k))) ^ s' := by
    simpa [mul_pow, ← pow_mul] using
      one_div_pow_le_rpow_of_le (by positivity) (by positivity) hid2' (nSeq k)
  have hgt : 1 / ((64 : ℝ) * (α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k))) *
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) <
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := by
    simpa only [show (2 : ℝ) ^ 6 * α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k) =
      (64 : ℝ) * (α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k)) by ring] using
      diam_fundamentalInterval_jump_second_gt hn hM hk hnk hd
  have hdiam := rpow_diam_factor (by norm_num) (by positivity) hJ0_pos ⟨hs'.1, hs'.2.trans hs.2⟩ hgt
  have hinv_prod : (1 / ((Finset.Icc ⌈α₀ ^ (nSeq k)⌉₊ ⌊2 * α₀ ^ (nSeq k)⌋₊).card : ℝ)) *
      (1 / ((Finset.Icc ⌈α₁ ^ (nSeq k)⌉₊ ⌊2 * α₁ ^ (nSeq k)⌋₊).card : ℝ)) ≤
      4 * (1 / (α₀ ^ (nSeq k) * α₁ ^ (nSeq k))) :=
    (mul_le_mul (inv_card_jumpIcc_lt_two_div h40).le (inv_card_jumpIcc_lt_two_div h41).le
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [cantorMeasureReal_fundamentalInterval_jump_second hn hM hsum hk hnk hd,
    cantorDigitFinset_jump_first M hn hk, cantorDigitFinset_jump_second M hn hk, div_eq_mul_inv,
    mul_inv, ← one_div, ← one_div]
  calc _ ≤ (C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d)))) ^ s') *
          (4 * (1 / (α₀ ^ (nSeq k) * α₁ ^ (nSeq k)))) :=
        mul_le_mul hpred_d hinv_prod (by positivity) (by positivity)
    _ = 4 * C₁ * ((1 / (α₀ ^ (nSeq k) * α₁ ^ (nSeq k))) *
          (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d)))) ^ s') := by ring
    _ ≤ 4 * C₁ * ((1 / (α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k))) ^ s' *
          (Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d)))) ^ s') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          (by positivity)
    _ ≤ 4 * C₁ * (64 * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s') :=
        mul_le_mul_of_nonneg_left hdiam (by positivity)
    _ = _ := by ring

/-- Upper diameter comparison $|J_n(\mathbf{d})| \le |I_n(\mathbf{d})|$ for every word with
$d_j \ge 2$. -/
theorem diam_fundamentalInterval_le_lurothCylinderLength {α₀ α₁ : ℝ} {M : ℕ}
    {nSeq : ℕ → ℕ} (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ}
    {d : Fin n → ℕ} (hd : ∀ j : Fin n, 2 ≤ d j) :
    Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ≤ lurothCylinderLength d := by
  rw [diam_fundamentalInterval hn hM hd]
  let S := cantorDigitFinset α₀ α₁ M nSeq (n + 1)
  let hS := cantorDigitFinset_nonempty hn hM (n + 1)
  have hmin : (2 : ℝ) ≤ ((S.min' hS : ℕ) : ℝ) := by
    exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
  have hmax : (2 : ℝ) ≤ ((S.max' hS : ℕ) : ℝ) := by
    exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.max'_mem S hS)
  refine mul_le_of_le_one_left (lurothCylinderLength_pos hd).le ?_
  have : 1 / (((S.min' hS : ℕ) : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have : 0 ≤ 1 / ((S.max' hS : ℕ) : ℝ) := by positivity
  linarith

private lemma normal_run_measure_div_len_le {α₀ α₁ s s' : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ a ∈ Finset.Icc 2 M, 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s)) = 1)
    (hs' : s' ∈ Set.Ioo 0 s) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∀ {n : ℕ} (hle : n₀ ≤ n),
      (∀ m, n₀ < m → m ≤ n → (∀ j ≥ 1, m ≠ nSeq j) ∧ (∀ j ≥ 1, m ≠ nSeq j + 1)) →
      ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq n,
        (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
            (lurothCylinderLength d) ^ s' ≤
          (cantorMeasure α₀ α₁ s M nSeq).real
              (fundamentalInterval α₀ α₁ M nSeq
                (fun j : Fin n₀ ↦ d ⟨j.1, lt_of_lt_of_le j.2 hle⟩)) /
            (lurothCylinderLength (fun j : Fin n₀ ↦ d ⟨j.1, lt_of_lt_of_le j.2 hle⟩)) ^ s' := by
  have hα₀1 : 1 < α₀ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  intro n hle
  induction n, hle using Nat.le_induction with
  | base => intro _ _ _; exact le_rfl
  | succ n hle ih =>
    intro hrun d hd
    have hinit := init_mem_cantorPrefixSet hd
    have hnorm := hrun (n + 1) (by omega) le_rfl
    have ha_mem : d (Fin.last n) ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := by
      simpa [Fin.val_last] using mem_cantorPrefixSet_iff.1 hd (Fin.last n)
    have ha_Icc : d (Fin.last n) ∈ Finset.Icc 2 M :=
      (cantorDigitFinset_normal M hnorm.1 hnorm.2) ▸ ha_mem
    have ha2 : (2 : ℝ) ≤ (d (Fin.last n) : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ha_Icc).1
    have hstep_le : cantorCoordWeightReal α₀ α₁ s M nSeq (n + 1) (d (Fin.last n)) /
        (1 / ((d (Fin.last n) : ℝ) * ((d (Fin.last n) : ℝ) - 1))) ^ s' ≤ 1 :=
      (coord_ratio_normal_le hn hs'.2.le hnorm.1 hnorm.2 ha_Icc).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hα₀1.le (by linarith [hs.1]))
    have hL_init := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hinit)
    have hstep_eq : (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) /
        (lurothCylinderLength d) ^ s' =
        ((cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) /
          (lurothCylinderLength (Fin.init d)) ^ s') *
        (cantorCoordWeightReal α₀ α₁ s M nSeq (n + 1) (d (Fin.last n)) /
          (1 / ((d (Fin.last n) : ℝ) * ((d (Fin.last n) : ℝ) - 1))) ^ s') := by
      conv_lhs => rw [← Fin.snoc_init_self d]
      rw [cantorMeasureReal_fundamentalInterval_snoc hn hM hsum (by omega) hinit ha_mem,
        lurothCylinderLength_snoc, Real.mul_rpow hL_init.le (one_div_pos.2 (by nlinarith)).le,
        mul_div_mul_comm]
    rw [hstep_eq]
    have hnn : 0 ≤ (cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) /
        (lurothCylinderLength (Fin.init d)) ^ s' :=
      div_nonneg (cantorMeasureReal_fundamentalInterval_pos hn hM hsum (by omega) hinit).le
        (Real.rpow_pos_of_pos hL_init s').le
    exact (mul_le_of_le_one_right hnn hstep_le).trans
      (ih (fun m hm1 hm2 ↦ hrun m hm1 (Nat.le_succ_of_le hm2)) (Fin.init d) hinit)

/-- Auxiliary parameter-level repaired Lemma 5.13: for any
admissible parameters satisfying the normal pressure condition and Lemma 5.11 scaling bounds,
every $s' \in (0, s)$ admits $C > 0$ with $\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^{s'}$
for all $n \ge 1$ and $\mathbf{d} \in D_n$. -/
theorem exists_cantorMeasure_fundamentalInterval_le_rpow_aux {α₀ α₁ s s' : ℝ} {M : ℕ}
    {nSeq : ℕ → ℕ} (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ a ∈ Finset.Icc 2 M, 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s)) = 1)
    (hid1 : 1 / α₀ = (1 / (α₀ * α₁)) ^ s) (hid2 : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s)
    (hs' : s' ∈ Set.Ioo 0 s) :
    ∃ C > 0, ∀ n ≥ 1, ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq n,
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
        C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := by
  have hα₀1 : 1 < α₀ := ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hs'1 : s' < 1 := hs'.2.trans hs.2
  obtain ⟨C₁, hC₁_ge2, hpred⟩ := pred_jump_rpow_bound hn hM hs hsum hs'
  have hC₁ : 0 < C₁ := by linarith
  refine ⟨512 * C₁, by positivity, fun n hn1 d hd ↦ ?_⟩
  by_cases h1 : ∃ k ≥ 1, n = nSeq k - 1
  · obtain ⟨k, hk, rfl⟩ := h1
    exact (hpred k hk d hd).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · by_cases h2 : ∃ k ≥ 1, n = nSeq k
    · obtain ⟨k, hk, rfl⟩ := h2
      have h3k := three_mul_le_admissibleJumpSeq hn hk
      have hrew : ∀ {m : ℕ} (_ : m = nSeq k - 1 + 1) (e : Fin m → ℕ),
          e ∈ cantorPrefixSet α₀ α₁ M nSeq m →
          (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq e) ≤
            16 * C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq e)) ^ s' := by
        rintro _ rfl e he; exact jump1_rpow_bound hn hM hs hsum hid1 hs' hC₁ hpred hk (by omega) he
      exact (hrew (by omega) d hd).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · by_cases h3 : ∃ k ≥ 1, n = nSeq k + 1
      · obtain ⟨k, hk, rfl⟩ := h3
        have h3k := three_mul_le_admissibleJumpSeq hn hk
        have hrew : ∀ {m : ℕ} (_ : m = (nSeq k - 1) + 2) (e : Fin m → ℕ),
            e ∈ cantorPrefixSet α₀ α₁ M nSeq m →
            (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq e) ≤
              256 * C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq e)) ^ s' := by
          rintro _ rfl e he
          exact jump2_rpow_bound hn hM hs hsum hid2 hs' hC₁ hpred hk (by omega) he
        exact (hrew (by omega) d hd).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · have hnorm1 : ∀ k ≥ 1, n + 1 ≠ nSeq k := fun k hk h ↦ h1 ⟨k, hk, by omega⟩
        have hnorm2 : ∀ k ≥ 1, n + 1 ≠ nSeq k + 1 := fun k hk h ↦ h2 ⟨k, hk, by omega⟩
        have hd2 := two_le_of_mem_cantorPrefixSet hn hd
        have hL_pos := lurothCylinderLength_pos hd2
        have hL_le : (lurothCylinderLength d) ^ s' ≤
            2 * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := by
          have hJ_ge := (diam_fundamentalInterval_normal_bounds hn hM hnorm1 hnorm2 hd2).1
          have h2s : (2 : ℝ) ^ s' ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs'1.le
          exact (Real.rpow_le_rpow hL_pos.le (by linarith) hs'.1.le).trans
            ((Real.mul_rpow (by norm_num) Metric.diam_nonneg).le.trans
              (mul_le_mul_of_nonneg_right h2s (by positivity)))
        have hex : ∃ k : ℕ, 1 ≤ k ∧ n < nSeq k :=
          ⟨n + 1, by omega, by
            have := three_mul_le_admissibleJumpSeq hn (by omega : 1 ≤ n + 1); omega⟩
        classical
        let k := Nat.find hex
        have hk_spec : 1 ≤ k ∧ n < nSeq k := Nat.find_spec hex
        rcases eq_or_lt_of_le hk_spec.1 with hk1 | hk2
        · have hn_lt : n < nSeq 1 := hk1 ▸ hk_spec.2
          have hmeas_le : (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
              (lurothCylinderLength d) ^ s' := by
            rw [cantorMeasureReal_fundamentalInterval hn hM hsum hn1 hd,
              lurothCylinderLength_rpow_eq hd2]
            refine Finset.prod_le_prod₀ (fun j _ ↦ (cantorCoordWeightReal_pos s hn hM
              (mem_cantorPrefixSet_iff.1 hd j)).le) fun j _ ↦ ?_
            have hnorm := normal_before_first_jump hn (m := j.1 + 1) (by omega)
            have hmem : d j ∈ Finset.Icc 2 M :=
              (cantorDigitFinset_normal M hnorm.1 hnorm.2) ▸ mem_cantorPrefixSet_iff.1 hd j
            have h2 : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd2 j
            exact ((div_le_iff₀ (Real.rpow_pos_of_pos (one_div_pos.2 (by nlinarith)) s')).1
              ((coord_ratio_normal_le hn hs'.2.le hnorm.1 hnorm.2 hmem).trans
                (Real.rpow_le_one_of_one_le_of_nonpos hα₀1.le (by linarith [hs.1])))).trans_eq
              (one_mul _)
          exact hmeas_le.trans (hL_le.trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
        · have hk_lt : n < nSeq k := hk_spec.2
          have hle_prev : nSeq (k - 1) ≤ n := by
            by_contra hlt; exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, by omega⟩
          have hn0_lt : nSeq (k - 1) + 1 < n := by
            have : n ≠ nSeq (k - 1) := fun h ↦ h2 ⟨k - 1, by omega, h⟩
            have : n ≠ nSeq (k - 1) + 1 := fun h ↦ h3 ⟨k - 1, by omega, h⟩
            omega
          let n₀ : ℕ := nSeq (k - 1) + 1
          let d₀ : Fin n₀ → ℕ := fun j ↦ d ⟨j.1, lt_of_lt_of_le j.2 hn0_lt.le⟩
          have hd₀ : d₀ ∈ cantorPrefixSet α₀ α₁ M nSeq n₀ :=
            mem_cantorPrefixSet_iff.2 fun j ↦
              mem_cantorPrefixSet_iff.1 hd ⟨j.1, lt_of_lt_of_le j.2 hn0_lt.le⟩
          have hL₀ := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hd₀)
          have h3k1 := three_mul_le_admissibleJumpSeq hn (by omega : 1 ≤ k - 1)
          have hmeas_d₀ : (cantorMeasure α₀ α₁ s M nSeq).real
              (fundamentalInterval α₀ α₁ M nSeq d₀) ≤
                256 * C₁ * (lurothCylinderLength d₀) ^ s' := by
            have hrew : ∀ {m : ℕ} (_ : m = (nSeq (k - 1) - 1) + 2) (e : Fin m → ℕ),
                e ∈ cantorPrefixSet α₀ α₁ M nSeq m →
                (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq e) ≤
                  256 * C₁ * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq e)) ^ s' := by
              rintro _ rfl e he
              exact jump2_rpow_bound hn hM hs hsum hid2 hs' hC₁ hpred (k := k - 1)
                (by omega) (by omega) he
            exact (hrew (by omega) d₀ hd₀).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow Metric.diam_nonneg
                (diam_fundamentalInterval_le_lurothCylinderLength hn hM
                  (two_le_of_mem_cantorPrefixSet hn hd₀)) hs'.1.le) (by positivity))
          have hrun := normal_run_measure_div_len_le hn hM hs hsum hs' (n₀ := n₀) (by omega)
            hn0_lt.le (fun m hm1 hm2 ↦ normal_between_jumps hn (by omega : 1 ≤ k - 1) (m := m)
              (by omega) (by rw [show k - 1 + 1 = k by omega]; omega)) d hd
          have hmeas_L : (cantorMeasure α₀ α₁ s M nSeq).real
              (fundamentalInterval α₀ α₁ M nSeq d) ≤ 256 * C₁ * (lurothCylinderLength d) ^ s' :=
            (div_le_iff₀ (Real.rpow_pos_of_pos hL_pos s')).1
              (hrun.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hL₀ s')).2 hmeas_d₀))
          exact hmeas_L.trans ((mul_le_mul_of_nonneg_left hL_le (by positivity)).trans_eq (by ring))

/-- Repaired Lemma 5.13: for every $s' \in (0, s)$, there exists
$C > 0$ such that $\mu(J_n(\mathbf{d})) \le C |J_n(\mathbf{d})|^{s'}$ for all $n \ge 1$ and
$\mathbf{d} \in D_n$. -/
theorem exists_cantorMeasure_fundamentalInterval_le_rpow {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hcase : 0 < s / t 1 - (2 * s - 1) / t 0) {M : ℕ} (hM : 5 ≤ M)
    (hpress : finitePressure t B M s = 1) {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq ((balanceBase t B s) ^ (1 / t 0))
      ((B / balanceBase t B s) ^ (1 / t 1)) nSeq)
    {s' : ℝ} (hs' : s' ∈ Set.Ioo 0 s) :
    let α₀ := (balanceBase t B s) ^ (1 / t 0)
    let α₁ := (B / balanceBase t B s) ^ (1 / t 1)
    ∃ C > 0, ∀ n ≥ 1, ∀ d ∈ cantorPrefixSet α₀ α₁ M nSeq n,
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) ≤
        C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' :=
  have ⟨_, _, hid1, hid2⟩ := cantorBase_bounds_and_identities ht hB hs hcase
  exists_cantorMeasure_fundamentalInterval_le_rpow_aux hn hM hs
    ((sum_normalWeight_eq_finitePressure ht hB hs M).trans hpress) hid1 hid2 hs'

end Papers.arxiv_2306_06886
end
