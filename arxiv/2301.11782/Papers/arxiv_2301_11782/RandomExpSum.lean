module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v3, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11782.RandomExpSumConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic $(x, t)$-Interpolation for Random Beurling Prime Exponential Sums

This module formalizes the deterministic $(x, t)$-interpolation argument and resulting almost-sure
exponential-sum bound from the proof of Theorem 1.3 in Broucke--Kouroupis--Perfekt
(`arXiv:2301.11782`, `D12.tex`, lines 347--358):

* For any sample $\omega$ with $\omega(n) \in (\mathrm{liNode}(n+1), \mathrm{liNode}(n+2))$
  that lies in only finitely many `badExpSumEvent`, we absorb the finitely many exceptions into a
  constant, extend from $m \ge 1$ to $m \in \mathbb{Z}$ via complex conjugation, interpolate
  $x \in [1, \infty)$ using unit-mass node intervals, and interpolate $t \in \mathbb{R}$ by
  partial summation / integration by parts (`exists_expSum_bound_of_finite_badExpSumEvent`,
  `ae_expSum_bound_infinitePi`).

## Main declarations

- `Papers.arxiv_2301_11782.exists_expSum_bound_of_finite_badExpSumEvent`
- `Papers.arxiv_2301_11782.ae_expSum_bound_infinitePi`

## Source correspondence

- `D12.tex`, proof of `\label{th: Bohr+RH+LH}`, `\label{exp sum}`
  (lines 347--358): deterministic $(x, t)$-interpolation
  `Papers.arxiv_2301_11782.exists_expSum_bound_of_finite_badExpSumEvent` and almost-sure
  exponential-sum bound `Papers.arxiv_2301_11782.ae_expSum_bound_infinitePi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma cpow_neg_mul_I_eq_exp {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) = Complex.exp ((-(t * Real.log u) : ℝ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]
  congr 1; push_cast; ring

private lemma cpow_neg_mul_I_re {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)).re = Real.cos (t * Real.log u) := by
  rw [cpow_neg_mul_I_eq_exp hu, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma cpow_neg_mul_I_im {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)).im = -Real.sin (t * Real.log u) := by
  rw [cpow_neg_mul_I_eq_exp hu, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma norm_cpow_neg_mul_I {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [cpow_neg_mul_I_eq_exp hu, Complex.norm_exp_ofReal_mul_I]

private lemma star_cpow_neg_mul_I {u : ℝ} (hu : 0 < u) (t : ℝ) :
    star (((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)) = ((u : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ) * I) := by
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re, cpow_neg_mul_I_re hu,
      cpow_neg_mul_I_re hu, neg_mul, Real.cos_neg]
  · rw [Complex.star_def, Complex.conj_im, cpow_neg_mul_I_im hu,
      cpow_neg_mul_I_im hu, neg_mul, Real.sin_neg]

private lemma continuousOn_cpow_neg_mul_I (t : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I)) (Set.Ioi 0) :=
  (ContinuousOn.cexp
    ((Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuousOn_log.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).ne').const_mul t).neg).mul
      continuousOn_const)).congr fun _ hu ↦ cpow_neg_mul_I_eq_exp hu t

private lemma continuousOn_cpow_mul_modLiIntegrand (t : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ))
      (Set.Ioi 0) :=
  (continuousOn_cpow_neg_mul_I t).mul
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_modLiIntegrand)

private lemma intervalIntegrable_cpow_mul_modLiIntegrand (t : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ))
      volume a b :=
  ((continuousOn_cpow_mul_modLiIntegrand t).mono fun _ hu ↦ by
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩
    · exact Set.mem_Ioi.mpr (ha.trans_le h)
    · exact Set.mem_Ioi.mpr (hb.trans_le h)).intervalIntegrable

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp



/-! ### 3. Deterministic `(x, t)`-Interpolation and Almost-Sure Bound -/

private lemma div_log_le_four_mul_div_log_add_one {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    y / Real.log y ≤ 4 * (x / Real.log (x + 1)) := by
  have hx2 : 2 ≤ x := hy.trans hyx
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hlogx1_le : Real.log (x + 1) ≤ 2 * Real.log x := by
    have hsq : x + 1 ≤ x ^ 2 := by nlinarith
    calc Real.log (x + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hhalf : x / Real.log x ≤ 2 * (x / Real.log (x + 1)) := by
    rw [show 2 * (x / Real.log (x + 1)) = (2 * x) / Real.log (x + 1) by ring,
      div_le_div_iff₀ hlogx_pos hlogx1_pos]
    nlinarith
  have hy_le : y / Real.log y ≤ 2 * (x / Real.log x) := by
    rcases le_or_gt (Real.exp 1) y with hge | hlt
    · have h1_le : 1 ≤ Real.log y := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hge
      have hratio_ge : 1 ≤ x / y := (one_le_div hy_pos).mpr hyx
      have hlog_div : Real.log (x / y) ≤ x / y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
      have hlog_eq : Real.log x = Real.log y + Real.log (x / y) := by
        rw [Real.log_div hx_pos.ne' hy_pos.ne']; ring
      have hlogx_le : Real.log x ≤ (x / y) * Real.log y := by nlinarith
      have hmono : y / Real.log y ≤ x / Real.log x := by
        rw [div_le_div_iff₀ hlogy_pos hlogx_pos]
        have hmul := mul_le_mul_of_nonneg_left hlogx_le hy_pos.le
        rw [← mul_assoc, mul_div_cancel₀ _ hy_pos.ne'] at hmul
        linarith
      linarith [div_nonneg hx_pos.le hlogx_pos.le]
    · have hexp_le_x : Real.exp 1 ≤ x / Real.log x := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (Real.exp_pos 1))
        rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        rw [le_div_iff₀ hlogx_pos]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
        linarith
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have he_lt4 : Real.exp 1 < 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
        have h1 := Real.log_lt_log (Real.exp_pos 1) he_lt4
        rw [Real.log_exp, Real.log_pow] at h1
        norm_num at h1; linarith
      have hlogy_ge : (1 : ℝ) / 2 ≤ Real.log y :=
        hlog2_ge.trans (Real.log_le_log two_pos hy)
      calc y / Real.log y ≤ Real.exp 1 / (1 / 2) :=
            div_le_div₀ (Real.exp_pos 1).le hlt.le (by norm_num) hlogy_ge
        _ = 2 * Real.exp 1 := by ring
        _ ≤ 2 * (x / Real.log x) := mul_le_mul_of_nonneg_left hexp_le_x zero_le_two
  linarith

private lemma expSum_rhs_ge_sqrt {x t : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x ≤
      Real.sqrt (x / Real.log (x + 1)) *
        (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1))) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hmul : Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (x + 1)) = Real.sqrt x := by
    rw [← Real.sqrt_mul (div_nonneg hx_pos.le hlog_pos.le), div_mul_cancel₀ _ hlog_pos.ne']
  rw [← hmul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private noncomputable def expSumErr (ω : ℕ → ℝ) (k m : ℕ) : ℝ :=
  ‖(∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m : ℂ) * I))) - modLiExpInt (m : ℝ) (liNode k)‖

private lemma exists_nat_expSum_bound_of_finite {ω : ℕ → ℝ}
    (hfin : {p : ℕ × ℕ | ω ∈ badExpSumEvent (p.1 + 1) (p.2 + 1)}.Finite) :
    ∃ C₀ ≥ (8 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
      expSumErr ω k m ≤
        C₀ * Real.sqrt (liNode k / Real.log (liNode k)) *
          (Real.sqrt (Real.log (liNode k)) + Real.sqrt (Real.log (m : ℝ))) := by
  let F : Finset (ℕ × ℕ) := hfin.toFinset
  let C₀ : ℝ := 8 + ∑ p ∈ F, expSumErr ω (p.1 + 1) (p.2 + 1)
  have hC₀_ge : 8 ≤ C₀ := by
    have hnonneg : 0 ≤ ∑ p ∈ F, expSumErr ω (p.1 + 1) (p.2 + 1) :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨C₀, hC₀_ge, fun k hk m ↦ ?_⟩
  have hx_pos : 0 < liNode k := liNode_pos k
  have hlogx_pos : 0 < Real.log (liNode k) := Real.log_pos (one_lt_liNode_succ 0 |>.trans_le
    (strictMono_liNode.monotone hk))
  set B : ℝ := Real.sqrt (liNode k / Real.log (liNode k)) *
      (Real.sqrt (Real.log (liNode k)) + Real.sqrt (Real.log (m : ℝ)))
  have hB_ge_one : 1 ≤ B := by
    have hmul : Real.sqrt (liNode k / Real.log (liNode k)) * Real.sqrt (Real.log (liNode k)) =
        Real.sqrt (liNode k) := by
      rw [← Real.sqrt_mul (div_nonneg hx_pos.le hlogx_pos.le), div_mul_cancel₀ _ hlogx_pos.ne']
    have h1 : (1 : ℝ) ≤ Real.sqrt (liNode k) := by
      simpa using Real.sqrt_le_sqrt (one_le_liNode k)
    calc (1 : ℝ) ≤ Real.sqrt (liNode k) := h1
      _ = Real.sqrt (liNode k / Real.log (liNode k)) * Real.sqrt (Real.log (liNode k)) := hmul.symm
      _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
  rw [mul_assoc]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have herr0 : expSumErr ω k 0 = 1 := by
      rw [expSumErr, Nat.cast_zero, Nat.cast_zero, modLiExpInt_zero hx_pos, modLi_liNode]
      simp only [neg_zero, zero_mul, Complex.cpow_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      have hsub : (k : ℂ) - (((k : ℝ) - 1 : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [hsub, norm_one]
    change expSumErr ω k 0 ≤ C₀ * B
    rw [herr0]; nlinarith
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change expSumErr ω (k' + 1) (m' + 1) ≤ C₀ * B
    by_cases hmem : (k', m') ∈ F
    · have hle_sum : expSumErr ω (k' + 1) (m' + 1) ≤
          ∑ p ∈ F, expSumErr ω (p.1 + 1) (p.2 + 1) :=
        Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ expSumErr ω (p.1 + 1) (p.2 + 1))
          (s := F) (a := (k', m')) (fun p _ ↦ norm_nonneg _) hmem
      have hle_C₀ : expSumErr ω (k' + 1) (m' + 1) ≤ C₀ := by linarith
      exact hle_C₀.trans (le_mul_of_one_le_right (by linarith) hB_ge_one)
    · have hnot : ω ∉ badExpSumEvent (k' + 1) (m' + 1) := fun h ↦
        hmem (hfin.mem_toFinset.mpr h)
      rw [mem_badExpSumEvent_iff, not_le] at hnot
      have hInt_eq :
          ∫ u in liNode 1..liNode (k' + 1),
            ((u : ℝ) : ℂ) ^ (-(((m' + 1 : ℕ) : ℂ) * I)) * (modLiIntegrand u : ℂ) =
            modLiExpInt ((m' + 1 : ℕ) : ℝ) (liNode (k' + 1)) := by
        rw [modLiExpInt_def]; congr 1 with u; rw [Complex.ofReal_natCast, neg_mul]
      rw [hInt_eq] at hnot
      have hlt : expSumErr ω (k' + 1) (m' + 1) < 8 * B := by
        simpa [expSumErr, B, mul_assoc] using hnot
      exact hlt.le.trans (mul_le_mul_of_nonneg_right hC₀_ge (by linarith))

private lemma liNode_floor_modLi_interval {x : ℝ} (hx : liNode 1 ≤ x) :
    1 ≤ Nat.floor (modLi x) ∧
      liNode (Nat.floor (modLi x)) ≤ x ∧ x < liNode (Nat.floor (modLi x) + 1) := by
  have hx_pos : 0 < x := (liNode_pos 1).trans_le hx
  have hmod_ge1 : (1 : ℝ) ≤ modLi x := by
    have := strictMonoOn_modLi.monotoneOn (liNode_pos 1) hx_pos hx
    rwa [modLi_liNode, Nat.cast_one] at this
  refine ⟨Nat.le_floor (by exact_mod_cast hmod_ge1), ?_, ?_⟩
  · by_contra! hlt
    have := strictMonoOn_modLi hx_pos (liNode_pos _) hlt
    rw [modLi_liNode] at this
    linarith [Nat.floor_le (by linarith : 0 ≤ modLi x)]
  · by_contra! hge
    have := strictMonoOn_modLi.monotoneOn (liNode_pos _) hx_pos hge
    rw [modLi_liNode, Nat.cast_add, Nat.cast_one] at this
    linarith [Nat.lt_floor_add_one (modLi x)]

private lemma exists_expSum_bound_int_of_finite_badExpSumEvent {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    (hfin : {p : ℕ × ℕ | ω ∈ badExpSumEvent (p.1 + 1) (p.2 + 1)}.Finite) :
    ∃ C₁ > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → ∀ m : ℤ,
      ‖primeExpSumDiff ω (m : ℝ) x‖ ≤
        C₁ * Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|(m : ℝ)| + 1))) := by
  have hpos : ∀ n : ℕ, 0 < ω n := fun n ↦ (liNode_pos (n + 1)).trans (hIoo n).1
  obtain ⟨C₀, hC₀_ge, hnat_bound⟩ := exists_nat_expSum_bound_of_finite hfin
  refine ⟨2 * C₀ + 2, by linarith, fun x hx m ↦ ?_⟩
  set R : ℝ := Real.sqrt (x / Real.log (x + 1)) *
      (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|(m : ℝ)| + 1)))
  have h1_le_R : 1 ≤ R :=
    (by simpa using Real.sqrt_le_sqrt hx : (1 : ℝ) ≤ Real.sqrt x).trans (expSum_rhs_ge_sqrt hx)
  rw [mul_assoc]
  rcases lt_or_ge x (liNode 1) with hx_lt | hx_ge
  · have hsum0 : primeExpSum ω (m : ℝ) x = 0 :=
      primeExpSum_eq_zero_of_forall_gt fun n ↦
        hx_lt.trans ((strictMono_liNode.monotone (Nat.succ_pos n)).trans_lt (hIoo n).1)
    have hnorm_int : ‖modLiExpInt (m : ℝ) x‖ ≤ 1 := by
      have h := norm_modLiExpInt_sub_le (m : ℝ) (by linarith : (0 : ℝ) < x) hx_lt.le
      rw [modLiExpInt_liNode_one, zero_sub, norm_neg, modLi_liNode, Nat.cast_one] at h
      linarith [modLi_nonneg hx]
    rw [primeExpSumDiff_def, hsum0, zero_sub, norm_neg]; nlinarith
  · have hx_pos : 0 < x := by linarith
    set k : ℕ := Nat.floor (modLi x)
    obtain ⟨hk_ge1, hxk_le, hx_lt_succ⟩ := liNode_floor_modLi_interval hx_ge
    let Sk : ℂ := ∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I)
    have hsum_diff : ‖primeExpSum ω (m : ℝ) x - Sk‖ ≤ 1 := by
      have hfin_eq : primeExpSum ω (m : ℝ) x =
          ∑ n ∈ Finset.range k,
            if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) else 0 :=
        primeExpSum_eq_sum_range fun n hn ↦
          hx_lt_succ.trans ((strictMono_liNode.monotone (Nat.succ_le_succ hn)).trans_lt (hIoo n).1)
      rw [hfin_eq]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      dsimp only [Sk]; rw [hj, Finset.sum_range_succ, Finset.sum_range_succ]
      have hprefix :
          (∑ n ∈ Finset.range j,
            if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) else 0) =
          ∑ n ∈ Finset.range j, ((ω n : ℝ) : ℂ) ^ (-((m : ℝ) : ℂ) * I) := by
        refine Finset.sum_congr rfl fun n hn ↦ ite_eq_left ?_
        exact ((hIoo n).2.trans_le
          ((strictMono_liNode.monotone (by rw [Finset.mem_range] at hn; omega)).trans hxk_le)).le
      rw [hprefix, add_sub_add_left_eq_sub]
      split_ifs
      · simp
      · rw [zero_sub, norm_neg, norm_cpow_neg_mul_I (hpos j)]
    have hint_diff : ‖modLiExpInt (m : ℝ) x - modLiExpInt (m : ℝ) (liNode k)‖ ≤ 1 := by
      have h := norm_modLiExpInt_sub_le (m : ℝ) (liNode_pos k) hxk_le
      rw [modLi_liNode] at h
      have hlt : modLi x < (k : ℝ) + 1 := Nat.lt_floor_add_one (modLi x)
      linarith
    have hZ_err : ‖Sk - modLiExpInt (m : ℝ) (liNode k)‖ =
        ‖(∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((m.natAbs : ℂ) * I))) -
          modLiExpInt (m.natAbs : ℝ) (liNode k)‖ := by
      rcases Int.natAbs_eq m with hm_eq | hm_eq
      · have hm_cast : (m : ℝ) = ((m.natAbs : ℕ) : ℝ) := by
          conv_lhs => rw [hm_eq]; rw [Int.cast_natCast]
        dsimp only [Sk]; rw [hm_cast]
        congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.ofReal_natCast, neg_mul]
      · have hm_cast : (m : ℝ) = -((m.natAbs : ℕ) : ℝ) := by
          conv_lhs => rw [hm_eq]; rw [Int.cast_neg, Int.cast_natCast]
        dsimp only [Sk]; rw [hm_cast, modLiExpInt_neg _ (liNode_pos k)]
        have hsum_star :
            (∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-((-((m.natAbs : ℕ) : ℝ) : ℝ) : ℂ) * I)) =
              star (∑ n ∈ Finset.range k, ((ω n : ℝ) : ℂ) ^ (-(((m.natAbs : ℕ) : ℂ) * I))) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← star_cpow_neg_mul_I (hpos n) (m.natAbs : ℝ), Complex.ofReal_natCast, neg_mul]
        rw [hsum_star, ← star_sub, norm_star]
    have htri : ‖primeExpSumDiff ω (m : ℝ) x‖ ≤ ‖Sk - modLiExpInt (m : ℝ) (liNode k)‖ + 2 := by
      have hdecomp : primeExpSumDiff ω (m : ℝ) x =
          (primeExpSum ω (m : ℝ) x - Sk) + (Sk - modLiExpInt (m : ℝ) (liNode k)) -
          (modLiExpInt (m : ℝ) x - modLiExpInt (m : ℝ) (liNode k)) := by
        rw [primeExpSumDiff_def]; ring
      rw [hdecomp]
      calc ‖(primeExpSum ω (m : ℝ) x - Sk) + (Sk - modLiExpInt (m : ℝ) (liNode k)) -
              (modLiExpInt (m : ℝ) x - modLiExpInt (m : ℝ) (liNode k))‖
          ≤ ‖(primeExpSum ω (m : ℝ) x - Sk) + (Sk - modLiExpInt (m : ℝ) (liNode k))‖ +
              ‖modLiExpInt (m : ℝ) x - modLiExpInt (m : ℝ) (liNode k)‖ := norm_sub_le _ _
        _ ≤ ‖primeExpSum ω (m : ℝ) x - Sk‖ + ‖Sk - modLiExpInt (m : ℝ) (liNode k)‖ +
              ‖modLiExpInt (m : ℝ) x - modLiExpInt (m : ℝ) (liNode k)‖ := by
              gcongr; exact norm_add_le _ _
        _ ≤ ‖Sk - modLiExpInt (m : ℝ) (liNode k)‖ + 2 := by linarith
    have hlog_m : Real.log (m.natAbs : ℝ) ≤ Real.log (|(m : ℝ)| + 1) := by
      have habs : (m.natAbs : ℝ) = |(m : ℝ)| := by
        rcases Int.natAbs_eq m with hm_eq | hm_eq
        · rw [show (m : ℝ) = (m.natAbs : ℝ) by conv_lhs => rw [hm_eq]; rw [Int.cast_natCast],
            abs_of_nonneg (Nat.cast_nonneg _)]
        · rw [show (m : ℝ) = -(m.natAbs : ℝ) by
            conv_lhs => rw [hm_eq]; rw [Int.cast_neg, Int.cast_natCast],
            abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs]
      rcases eq_or_lt_of_le (abs_nonneg (m : ℝ)) with h0 | hpos_m
      · rw [← h0, Real.log_zero, zero_add, Real.log_one]
      · exact Real.log_le_log hpos_m (by linarith)
    have hxk_gt2 : 2 < liNode k := two_lt_liNode_one.trans_le (strictMono_liNode.monotone hk_ge1)
    have hB_cmp :
        Real.sqrt (liNode k / Real.log (liNode k)) *
          (Real.sqrt (Real.log (liNode k)) + Real.sqrt (Real.log (m.natAbs : ℝ))) ≤ 2 * R := by
      have hlogxk_pos : 0 < Real.log (liNode k) := Real.log_pos (by linarith)
      have hlogx1_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
      have hsqrt_div : Real.sqrt (liNode k / Real.log (liNode k)) ≤
          2 * Real.sqrt (x / Real.log (x + 1)) := by
        have h := Real.sqrt_le_sqrt (div_log_le_four_mul_div_log_add_one hxk_gt2.le hxk_le)
        rwa [Real.sqrt_mul (by norm_num), sqrt_four_eq_two] at h
      have hterm1 : Real.sqrt (liNode k / Real.log (liNode k)) * Real.sqrt (Real.log (liNode k)) ≤
          Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (x + 1)) := by
        rw [← Real.sqrt_mul (div_nonneg (liNode_pos k).le hlogxk_pos.le),
          div_mul_cancel₀ _ hlogxk_pos.ne',
          ← Real.sqrt_mul (div_nonneg hx_pos.le hlogx1_pos.le),
          div_mul_cancel₀ _ hlogx1_pos.ne']
        exact Real.sqrt_le_sqrt hxk_le
      have hterm2 :
          Real.sqrt (liNode k / Real.log (liNode k)) * Real.sqrt (Real.log (m.natAbs : ℝ)) ≤
            2 * Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (|(m : ℝ)| + 1)) :=
        mul_le_mul hsqrt_div (Real.sqrt_le_sqrt hlog_m) (Real.sqrt_nonneg _)
          (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      have hnonneg1 : 0 ≤ Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (x + 1)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      dsimp only [R]; rw [mul_add, mul_add]; linarith
    have herr_bd := hnat_bound k hk_ge1 m.natAbs
    rw [expSumErr, ← hZ_err, mul_assoc] at herr_bd
    nlinarith

private lemma hasDerivAt_ofReal_cpow_neg_mul_I {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I))
      ((-(θ : ℂ) * I) * ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1)) u := by
  have h := (Complex.hasStrictDerivAt_cpow_const
    (c := -(θ : ℂ) * I) (Complex.ofReal_mem_slitPlane.mpr hu)).hasDerivAt.comp_ofReal
  simpa only [Function.comp_def] using h

private lemma continuousOn_ofReal_cpow_neg_mul_I_sub_one (θ : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1)) (Set.Ioi 0) :=
  ((continuousOn_cpow_neg_mul_I θ).mul
    ((Complex.continuous_ofReal.continuousOn).inv₀ fun _ hu ↦
      Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne')).congr fun u hu ↦ by
    have hu_ne : ((u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'
    rw [Complex.cpow_sub _ _ hu_ne, Complex.cpow_one, div_eq_mul_inv]; rfl

private lemma indicator_cpow_ibp {a b x m θ : ℝ} (ha : 0 < a) (hab : a < b) (hax : a ≤ x) :
    ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * (if b ≤ x then ((b : ℝ) : ℂ) ^ (-(m : ℂ) * I) else 0) +
      ((θ : ℂ) * I) * ∫ u in a..x, (Set.Ici b).indicator
        (fun v ↦ ((v : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * ((b : ℝ) : ℂ) ^ (-(m : ℂ) * I)) u =
      if b ≤ x then ((b : ℝ) : ℂ) ^ (-((m + θ : ℝ) : ℂ) * I) else 0 := by
  let g : ℝ → ℂ := fun u ↦ ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1)
  let c : ℂ := ((b : ℝ) : ℂ) ^ (-(m : ℂ) * I)
  have hb_pos : 0 < b := ha.trans hab
  by_cases hle : b ≤ x
  · rw [ite_eq_left hle, ite_eq_left hle]
    have hg_cont : ContinuousOn g (Set.Icc a x) :=
      (continuousOn_ofReal_cpow_neg_mul_I_sub_one θ).mono fun _ hu ↦
        Set.mem_Ioi.mpr (ha.trans_le hu.1)
    have hsplit_l : IntervalIntegrable
        (fun u : ℝ ↦ (Set.Ici b).indicator (fun v ↦ g v * c) u) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact (((hg_cont.mono (Set.Icc_subset_Icc_right hle)).mul
        continuousOn_const).integrableOn_Icc (μ := volume).mono_set
        Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
    have hsplit_r : IntervalIntegrable
        (fun u : ℝ ↦ (Set.Ici b).indicator (fun v ↦ g v * c) u) volume b x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact (((hg_cont.mono (Set.Icc_subset_Icc_left hab.le)).mul
        continuousOn_const).integrableOn_Icc (μ := volume).mono_set
        Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
    have hleft : (∫ u in a..b, (Set.Ici b).indicator (fun v ↦ g v * c) u) = 0 := by
      have hcongr : (∫ u in a..b, (Set.Ici b).indicator (fun v ↦ g v * c) u) =
          ∫ _ in a..b, (0 : ℂ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ u : ℝ ∂volume, u ≠ b := by rw [ae_iff]; simp
        filter_upwards [hae] with u hu hmem
        rw [Set.uIoc_of_le hab.le] at hmem
        exact Set.indicator_of_notMem (not_le.mpr (lt_of_le_of_ne hmem.2 hu)) _
      rw [hcongr, intervalIntegral.integral_zero]
    have hright : (∫ u in b..x, (Set.Ici b).indicator (fun v ↦ g v * c) u) =
        (∫ u in b..x, g u) * c := by
      have hcongr : (∫ u in b..x, (Set.Ici b).indicator (fun v ↦ g v * c) u) =
          ∫ u in b..x, g u * c := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hle] at hu; exact Set.indicator_of_mem hu.1 _
      rw [hcongr, intervalIntegral.integral_mul_const]
    have hftc : ((-(θ : ℂ) * I) * ∫ u in b..x, g u) =
        ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) - ((b : ℝ) : ℂ) ^ (-(θ : ℂ) * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := x)
        (f := fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I))
        (f' := fun r : ℝ ↦ (-(θ : ℂ) * I) * g r) (fun u hu ↦ ?_) ?_
      · rw [Set.uIcc_of_le hle] at hu
        exact hasDerivAt_ofReal_cpow_neg_mul_I (hb_pos.trans_le hu.1) θ
      · refine ((continuousOn_const.mul (hg_cont.mono (Set.Icc_subset_Icc_left hab.le)) :
          ContinuousOn (fun r : ℝ ↦ (-(θ : ℂ) * I) * g r) _)).intervalIntegrable_of_Icc hle
    have hθI : ((θ : ℂ) * I) * ∫ u in b..x, g u =
        ((b : ℝ) : ℂ) ^ (-(θ : ℂ) * I) - ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) := by
      linear_combination -hftc
    rw [← intervalIntegral.integral_add_adjacent_intervals hsplit_l hsplit_r,
      hleft, zero_add, hright]
    have hcomb : ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * c +
        ((θ : ℂ) * I) * ((∫ u in b..x, g u) * c) = ((b : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * c := by
      calc ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * c + ((θ : ℂ) * I) * ((∫ u in b..x, g u) * c)
          = (((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) + ((θ : ℂ) * I) * ∫ u in b..x, g u) * c := by ring
        _ = ((b : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * c := by rw [hθI]; ring
    rw [hcomb]; dsimp only [c]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb_pos.ne')]
    congr 1; push_cast; ring
  · rw [ite_eq_right hle, ite_eq_right hle, mul_zero, zero_add]
    have hzero : (∫ u in a..x, (Set.Ici b).indicator (fun v ↦ g v * c) u) = 0 := by
      rw [intervalIntegral.integral_of_le hax]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        Set.indicator_of_notMem (not_le.mpr (hu.2.trans_lt (not_le.mp hle))) _
    rw [hzero, mul_zero]

private lemma primeExpSum_ibp {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    {x : ℝ} (hx : liNode 1 ≤ x) (m θ : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSum ω m u)
      volume (liNode 1) x ∧
    primeExpSum ω (m + θ) x =
      ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * primeExpSum ω m x +
      ((θ : ℂ) * I) *
        ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSum ω m u := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp tendsto_liNode_atTop x).exists_forall_of_atTop
  have hxN : x ≤ liNode (N + 1) := hN (N + 1) (Nat.le_succ N)
  let g : ℝ → ℂ := fun u ↦ ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1)
  let c : ℕ → ℂ := fun n ↦ ((ω n : ℝ) : ℂ) ^ (-(m : ℂ) * I)
  have hg_cont : ContinuousOn g (Set.Icc (liNode 1) x) :=
    (continuousOn_ofReal_cpow_neg_mul_I_sub_one θ).mono fun _ hu ↦
      Set.mem_Ioi.mpr ((liNode_pos 1).trans_le hu.1)
  have hterm_int : ∀ n : ℕ,
      IntervalIntegrable
        (fun u : ℝ ↦ (Set.Ici (ω n)).indicator (fun v ↦ g v * c n) u) volume (liNode 1) x := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact ((hg_cont.mul continuousOn_const).integrableOn_Icc (μ := volume).mono_set
      Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
  have hcongr_u : ∀ u ∈ Set.Icc (liNode 1) x,
      g u * primeExpSum ω m u =
        ∑ n ∈ Finset.range N, (Set.Ici (ω n)).indicator (fun v ↦ g v * c n) u := by
    intro u hu
    have huN : ∀ n : ℕ, N ≤ n → u < ω n := fun n hn ↦
      (hu.2.trans hxN).trans_lt
        ((strictMono_liNode.monotone (Nat.succ_le_succ hn)).trans_lt (hIoo n).1)
    rw [primeExpSum_eq_sum_range huN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hle : ω n ≤ u
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hle), ite_eq_left hle]
    · rw [Set.indicator_of_notMem (by rwa [Set.mem_Ici]), ite_eq_right hle, mul_zero]
  have hint_sum : IntervalIntegrable
      (fun u : ℝ ↦ ∑ n ∈ Finset.range N, (Set.Ici (ω n)).indicator (fun v ↦ g v * c n) u)
      volume (liNode 1) x :=
    (IntervalIntegrable.sum (Finset.range N) fun n _ ↦ hterm_int n).congr
      fun _ _ ↦ by simp only [Finset.sum_apply]
  refine ⟨hint_sum.congr fun u hu ↦ by
    rw [Set.uIoc_of_le hx] at hu; exact (hcongr_u u (Set.Ioc_subset_Icc_self hu)).symm, ?_⟩
  have hInt_eq :
      (∫ u in liNode 1..x, g u * primeExpSum ω m u) =
        ∑ n ∈ Finset.range N,
          ∫ u in liNode 1..x, (Set.Ici (ω n)).indicator (fun v ↦ g v * c n) u := by
    rw [intervalIntegral.integral_congr (fun u hu ↦ hcongr_u u (by rwa [Set.uIcc_of_le hx] at hu)),
      intervalIntegral.integral_finsetSum fun n _ ↦ hterm_int n]
  have hx_lt_N : ∀ n : ℕ, N ≤ n → x < ω n := fun n hn ↦
    hxN.trans_lt ((strictMono_liNode.monotone (Nat.succ_le_succ hn)).trans_lt (hIoo n).1)
  rw [primeExpSum_eq_sum_range hx_lt_N, primeExpSum_eq_sum_range hx_lt_N, hInt_eq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hωn_gt : liNode 1 < ω n :=
    (strictMono_liNode.monotone (Nat.succ_pos n)).trans_lt (hIoo n).1
  exact (indicator_cpow_ibp (liNode_pos 1) hωn_gt hx).symm

private lemma modLiExpInt_ibp {x : ℝ} (hx : liNode 1 ≤ x) (m θ : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * modLiExpInt m u)
      volume (liNode 1) x ∧
    modLiExpInt (m + θ) x =
      ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * modLiExpInt m x +
      ((θ : ℂ) * I) *
        ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * modLiExpInt m u := by
  let u : ℝ → ℂ := fun r ↦ ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I)
  let u' : ℝ → ℂ := fun r ↦ (-(θ : ℂ) * I) * ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1)
  let v : ℝ → ℂ := fun r ↦ modLiExpInt m r
  let v' : ℝ → ℂ := fun r ↦ ((r : ℝ) : ℂ) ^ (-(m : ℂ) * I) * (modLiIntegrand r : ℂ)
  have hu : ∀ r ∈ Set.uIcc (liNode 1) x, HasDerivAt u (u' r) r := fun r hr ↦ by
    rw [Set.uIcc_of_le hx] at hr
    exact hasDerivAt_ofReal_cpow_neg_mul_I ((liNode_pos 1).trans_le hr.1) θ
  have hv : ∀ r ∈ Set.uIcc (liNode 1) x, HasDerivAt v (v' r) r := fun r hr ↦ by
    rw [Set.uIcc_of_le hx] at hr
    have hr_pos : 0 < r := (liNode_pos 1).trans_le hr.1
    rw [show v = fun s ↦ ∫ t in liNode 1..s, v' t from funext (modLiExpInt_def m)]
    have hsm : StronglyMeasurableAtFilter v' (𝓝 r) volume :=
      (continuousOn_cpow_mul_modLiIntegrand m).stronglyMeasurableAtFilter isOpen_Ioi r hr_pos
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_cpow_mul_modLiIntegrand m (liNode_pos 1) hr_pos)
      hsm ((continuousOn_cpow_mul_modLiIntegrand m).continuousAt (Ioi_mem_nhds hr_pos))
  have hu' : IntervalIntegrable u' volume (liNode 1) x :=
    ((continuousOn_const.mul (continuousOn_ofReal_cpow_neg_mul_I_sub_one θ)).mono fun _ hr ↦ by
      rw [Set.uIcc_of_le hx] at hr
      exact Set.mem_Ioi.mpr ((liNode_pos 1).trans_le hr.1)).intervalIntegrable
  have hv' : IntervalIntegrable v' volume (liNode 1) x :=
    intervalIntegrable_cpow_mul_modLiIntegrand m (liNode_pos 1) ((liNode_pos 1).trans_le hx)
  have hv_cont : ContinuousOn v (Set.uIcc (liNode 1) x) :=
    fun r hr ↦ (hv r hr).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * v r)
      volume (liNode 1) x :=
    (((continuousOn_ofReal_cpow_neg_mul_I_sub_one θ).mono fun _ hr ↦ by
      rw [Set.uIcc_of_le hx] at hr
      exact Set.mem_Ioi.mpr ((liNode_pos 1).trans_le hr.1)).mul hv_cont).intervalIntegrable
  refine ⟨hint, ?_⟩
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : (∫ r in liNode 1..x, u r * v' r) = modLiExpInt (m + θ) x := by
    rw [modLiExpInt_def]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hx] at hr
    have hr_pos : 0 < r := (liNode_pos 1).trans_le hr.1
    dsimp only [u, v']
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    congr 2; push_cast; ring
  have hrhs_int : (∫ r in liNode 1..x, u' r * v r) =
      (-(θ : ℂ) * I) * ∫ r in liNode 1..x, ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * v r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [u']; ring
  rw [hlhs, hrhs_int, show v (liNode 1) = 0 from modLiExpInt_liNode_one m, mul_zero,
    sub_zero] at hibp
  calc modLiExpInt (m + θ) x
      = u x * v x - (-(θ : ℂ) * I) *
          ∫ r in liNode 1..x, ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * v r := hibp
    _ = ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * modLiExpInt m x +
          ((θ : ℂ) * I) *
            ∫ r in liNode 1..x, ((r : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * modLiExpInt m r := by
        dsimp only [u, v]; ring

private lemma integral_inv_mul_sqrt_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, u⁻¹ * Real.sqrt u) = 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun r : ℝ ↦ 2 * Real.sqrt r) (u⁻¹ * Real.sqrt u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    have h := (Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2
    convert h using 1
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    have hsu_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hu_pos.ne', hsu_ne]; linarith
  have hint : IntervalIntegrable (fun u : ℝ ↦ u⁻¹ * Real.sqrt u) volume a b := by
    refine (ContinuousOn.mul ?_ Real.continuous_sqrt.continuousOn).intervalIntegrable
    exact continuousOn_inv₀.mono fun _ hu ↦ by
      rw [Set.uIcc_of_le hab] at hu; exact (ha.trans_le hu.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_inv_mul_sqrt_div_log_add_one_le {x : ℝ} (hx : liNode 1 ≤ x) :
    (∫ u in liNode 1..x, u⁻¹ * Real.sqrt (u / Real.log (u + 1))) ≤
      8 * Real.sqrt (x / Real.log (x + 1)) := by
  have hx_gt2 : 2 < x := two_lt_liNode_one.trans_le hx
  have hx_pos : 0 < x := by linarith
  have hlogx1_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  set a : ℝ := max (liNode 1) (Real.sqrt x)
  have h1_le_a : liNode 1 ≤ a := le_max_left _ _
  have ha_pos : 0 < a := (liNode_pos 1).trans_le h1_le_a
  have hsqrt_le_a : Real.sqrt x ≤ a := le_max_right _ _
  have ha_le_x : a ≤ x := max_le hx (by nlinarith [Real.sq_sqrt hx_pos.le, Real.sqrt_nonneg x])
  have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * Real.sqrt (u / Real.log (u + 1))) (Set.Ioi 1) := by
    refine ContinuousOn.mul (continuousOn_inv₀.mono fun _ hu ↦ (zero_lt_one.trans hu).ne') ?_
    refine ContinuousOn.sqrt (continuousOn_id.div ?_ fun _ hu ↦
      (Real.log_pos (by linarith [Set.mem_Ioi.mp hu])).ne')
    exact Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) fun u hu ↦
      Set.mem_compl_singleton_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
  have hint_fn : ∀ {p q : ℝ}, liNode 1 ≤ p → p ≤ q →
      IntervalIntegrable (fun u : ℝ ↦ u⁻¹ * Real.sqrt (u / Real.log (u + 1))) volume p q :=
    fun hp hpq ↦ (hcont.mono fun _ hu ↦ by
      rw [Set.uIcc_of_le hpq] at hu
      exact Set.mem_Ioi.mpr ((one_lt_liNode_succ 0).trans_le (hp.trans hu.1))).intervalIntegrable
  have hint_sqrt : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      IntervalIntegrable (fun u : ℝ ↦ u⁻¹ * Real.sqrt u) volume p q := fun hp hpq ↦
    ((continuousOn_inv₀.mono fun _ hu ↦ by
      rw [Set.uIcc_of_le hpq] at hu; exact (hp.trans_le hu.1).ne').mul
      Real.continuous_sqrt.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_fn le_rfl h1_le_a) (hint_fn h1_le_a ha_le_x)]
  have hpart1 : (∫ u in liNode 1..a, u⁻¹ * Real.sqrt (u / Real.log (u + 1))) ≤
      4 * Real.sqrt (x / Real.log (x + 1)) := by
    rcases le_or_gt (Real.sqrt x) (liNode 1) with hle | hlt
    · rw [show a = liNode 1 from max_eq_left hle, intervalIntegral.integral_same]; positivity
    · rw [show a = Real.sqrt x from max_eq_right hlt.le]
      have hmono1 : (∫ u in liNode 1..Real.sqrt x, u⁻¹ * Real.sqrt (u / Real.log (u + 1))) ≤
          ∫ u in liNode 1..Real.sqrt x, u⁻¹ * Real.sqrt u := by
        refine intervalIntegral.integral_mono_on hlt.le
          (hint_fn le_rfl hlt.le) (hint_sqrt (liNode_pos 1) hlt.le) fun u hu ↦ ?_
        have hlogu1_ge : 1 ≤ Real.log (u + 1) := by
          have he_lt3 : Real.exp 1 < u + 1 := by
            linarith [two_lt_liNode_one.trans_le hu.1, Real.exp_one_lt_d9]
          simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) he_lt3).le
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt
            (div_le_self (by linarith [two_lt_liNode_one.trans_le hu.1]) hlogu1_ge))
          (inv_nonneg.mpr (by linarith [two_lt_liNode_one.trans_le hu.1]))
      have hlogx1_le : Real.log (x + 1) ≤ 2 * Real.sqrt x := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x + 1))
        have h2 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
          rw [Real.log_sqrt (by linarith)]; ring
        have h3 : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt hx_pos.le, Real.sqrt_nonneg x]
        linarith
      have hsqrt_cmp : Real.sqrt (Real.sqrt x) ≤ 2 * Real.sqrt (x / Real.log (x + 1)) := by
        have hsq : Real.sqrt x ≤ 4 * (x / Real.log (x + 1)) := by
          rw [show 4 * (x / Real.log (x + 1)) = (4 * x) / Real.log (x + 1) by ring,
            le_div_iff₀ hlogx1_pos]
          have hmul := mul_le_mul_of_nonneg_left hlogx1_le (Real.sqrt_nonneg x)
          rw [mul_left_comm, Real.mul_self_sqrt hx_pos.le] at hmul; linarith
        simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two] using
          Real.sqrt_le_sqrt hsq
      rw [integral_inv_mul_sqrt_eq (liNode_pos 1) hlt.le] at hmono1
      linarith [Real.sqrt_nonneg (liNode 1)]
  have hpart2 : (∫ u in a..x, u⁻¹ * Real.sqrt (u / Real.log (u + 1))) ≤
      4 * Real.sqrt (x / Real.log (x + 1)) := by
    have hmono2 : (∫ u in a..x, u⁻¹ * Real.sqrt (u / Real.log (u + 1))) ≤
        ∫ u in a..x, Real.sqrt (2 / Real.log (x + 1)) * (u⁻¹ * Real.sqrt u) := by
      refine intervalIntegral.integral_mono_on ha_le_x (hint_fn h1_le_a ha_le_x)
        ((hint_sqrt ha_pos ha_le_x).const_mul _) fun u hu ↦ ?_
      have hu_pos : 0 < u := ha_pos.trans_le hu.1
      have hlogu1_ge : Real.log (x + 1) / 2 ≤ Real.log (u + 1) := by
        have hsq : x + 1 ≤ (Real.sqrt x + 1) ^ 2 := by
          nlinarith [Real.sq_sqrt hx_pos.le, Real.sqrt_nonneg x]
        have h1 : Real.log (x + 1) ≤ 2 * Real.log (Real.sqrt x + 1) := by
          calc Real.log (x + 1) ≤ Real.log ((Real.sqrt x + 1) ^ 2) :=
                Real.log_le_log (by linarith) hsq
            _ = 2 * Real.log (Real.sqrt x + 1) := by rw [Real.log_pow]; norm_num
        have h2 : Real.log (Real.sqrt x + 1) ≤ Real.log (u + 1) :=
          Real.log_le_log (by positivity) (by linarith [hsqrt_le_a.trans hu.1])
        linarith
      have hdiv : u / Real.log (u + 1) ≤ (2 / Real.log (x + 1)) * u := by
        calc u / Real.log (u + 1) ≤ u / (Real.log (x + 1) / 2) :=
              div_le_div_of_nonneg_left hu_pos.le (half_pos hlogx1_pos) hlogu1_ge
          _ = (2 / Real.log (x + 1)) * u := by ring
      calc u⁻¹ * Real.sqrt (u / Real.log (u + 1))
          ≤ u⁻¹ * Real.sqrt ((2 / Real.log (x + 1)) * u) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (inv_nonneg.mpr hu_pos.le)
        _ = Real.sqrt (2 / Real.log (x + 1)) * (u⁻¹ * Real.sqrt u) := by
            rw [Real.sqrt_mul (div_nonneg zero_le_two hlogx1_pos.le)]; ring
    rw [intervalIntegral.integral_const_mul, integral_inv_mul_sqrt_eq ha_pos ha_le_x] at hmono2
    have hsqrt2 : Real.sqrt (2 / Real.log (x + 1)) * Real.sqrt x =
        Real.sqrt 2 * Real.sqrt (x / Real.log (x + 1)) := by
      rw [← Real.sqrt_mul (div_nonneg zero_le_two hlogx1_pos.le), ← Real.sqrt_mul zero_le_two]
      congr 1; ring
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have hbound : Real.sqrt (2 / Real.log (x + 1)) * (2 * Real.sqrt x - 2 * Real.sqrt a) ≤
        4 * Real.sqrt (x / Real.log (x + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg a] :
        2 * Real.sqrt x - 2 * Real.sqrt a ≤ 2 * Real.sqrt x)
        (Real.sqrt_nonneg (2 / Real.log (x + 1)))
      have h2 : Real.sqrt (2 / Real.log (x + 1)) * (2 * Real.sqrt x) =
          2 * (Real.sqrt 2 * Real.sqrt (x / Real.log (x + 1))) := by rw [← hsqrt2]; ring
      nlinarith [Real.sqrt_nonneg (x / Real.log (x + 1))]
    exact hmono2.trans hbound
  linarith

private lemma primeExpSumDiff_ibp {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    {x : ℝ} (hx : liNode 1 ≤ x) (m θ : ℝ) :
    primeExpSumDiff ω (m + θ) x =
      ((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * primeExpSumDiff ω m x +
      ((θ : ℂ) * I) *
        ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω m u := by
  obtain ⟨hi1, hibp1⟩ := primeExpSum_ibp hIoo hx m θ
  obtain ⟨hi2, hibp2⟩ := modLiExpInt_ibp hx m θ
  rw [primeExpSumDiff_def, hibp1, hibp2]
  have hsub_int :
      (∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω m u) =
      (∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSum ω m u) -
      (∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * modLiExpInt m u) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1 with u; rw [primeExpSumDiff_def, mul_sub]
  rw [hsub_int, primeExpSumDiff_def]; ring

private lemma norm_integral_cpow_mul_primeExpSumDiff_le {ω : ℕ → ℝ} {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ x : ℝ, 1 ≤ x → ∀ m : ℤ,
      ‖primeExpSumDiff ω (m : ℝ) x‖ ≤
        C₁ * Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|(m : ℝ)| + 1))))
    {x : ℝ} (hx_ge : liNode 1 ≤ x) {m : ℤ} {t θ : ℝ}
    (hlog_m_le : Real.log (|(m : ℝ)| + 1) ≤ Real.log (|t| + 1)) :
    ‖∫ u in liNode 1..x,
        ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω (m : ℝ) u‖ ≤
      8 * C₁ * (Real.sqrt (x / Real.log (x + 1)) *
        (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1)))) := by
  let g₁ : ℝ → ℝ := fun u ↦ C₁ * (u⁻¹ * Real.sqrt u)
  let g₂ : ℝ → ℝ := fun u ↦
    C₁ * Real.sqrt (Real.log (|t| + 1)) * (u⁻¹ * Real.sqrt (u / Real.log (u + 1)))
  have hg₁_int : IntervalIntegrable g₁ volume (liNode 1) x :=
    (((continuousOn_inv₀.mono fun _ hu ↦ by
      rw [Set.uIcc_of_le hx_ge] at hu
      exact ((liNode_pos 1).trans_le hu.1).ne').mul
      Real.continuous_sqrt.continuousOn).intervalIntegrable).const_mul _
  have hg₂_int : IntervalIntegrable g₂ volume (liNode 1) x := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * Real.sqrt (u / Real.log (u + 1)))
        (Set.Icc (liNode 1) x) := by
      refine ContinuousOn.mul
        (continuousOn_inv₀.mono fun _ hu ↦ ((liNode_pos 1).trans_le hu.1).ne') ?_
      refine ContinuousOn.sqrt (continuousOn_id.div ?_ fun _ hu ↦
        (Real.log_pos (by linarith [one_lt_liNode_succ 0, hu.1])).ne')
      exact Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) fun u hu ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [one_lt_liNode_succ 0, hu.1])
    exact (hcont.intervalIntegrable_of_Icc hx_ge).const_mul _
  have hle_int : ‖∫ u in liNode 1..x,
        ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω (m : ℝ) u‖ ≤
      ∫ u in liNode 1..x, (g₁ u + g₂ u) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx_ge
      (ae_of_all _ fun u hu ↦ ?_) (hg₁_int.add hg₂_int)
    have hu_gt1 : 1 < u := (one_lt_liNode_succ 0).trans hu.1
    have hu_pos : 0 < u := by linarith
    have hlogu1_pos : 0 < Real.log (u + 1) := Real.log_pos (by linarith)
    have hnorm_pow : ‖((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1)‖ = u⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (-(θ : ℂ) * I - 1).re = -1 := by simp
      rw [hre, Real.rpow_neg_one]
    rw [norm_mul, hnorm_pow]
    have hdiff_u := (hC₁ u hu_gt1.le m).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.sqrt_le_sqrt hlog_m_le) _)
      (mul_nonneg hC₁_pos.le (Real.sqrt_nonneg _)))
    have hmul_u : Real.sqrt (u / Real.log (u + 1)) * Real.sqrt (Real.log (u + 1)) =
        Real.sqrt u := by
      rw [← Real.sqrt_mul (div_nonneg hu_pos.le hlogu1_pos.le), div_mul_cancel₀ _ hlogu1_pos.ne']
    refine (mul_le_mul_of_nonneg_left hdiff_u (inv_nonneg.mpr hu_pos.le)).trans_eq ?_
    dsimp only [g₁, g₂]; rw [mul_add, mul_assoc C₁, hmul_u]; ring
  rw [intervalIntegral.integral_add hg₁_int hg₂_int] at hle_int
  have hI1 : (∫ u in liNode 1..x, g₁ u) ≤
      2 * C₁ * Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (x + 1)) := by
    dsimp only [g₁]
    rw [intervalIntegral.integral_const_mul, integral_inv_mul_sqrt_eq (liNode_pos 1) hx_ge]
    have hx_pos : 0 < x := (liNode_pos 1).trans_le hx_ge
    have hlogx1_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith [one_lt_liNode_succ 0])
    have hmul : Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (x + 1)) = Real.sqrt x := by
      rw [← Real.sqrt_mul (div_nonneg hx_pos.le hlogx1_pos.le), div_mul_cancel₀ _ hlogx1_pos.ne']
    rw [mul_assoc, hmul]; nlinarith [Real.sqrt_nonneg (liNode 1)]
  have hI2 : (∫ u in liNode 1..x, g₂ u) ≤
      8 * C₁ * Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (|t| + 1)) := by
    dsimp only [g₂]; rw [intervalIntegral.integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (integral_inv_mul_sqrt_div_log_add_one_le hx_ge)
      (mul_nonneg hC₁_pos.le (Real.sqrt_nonneg (Real.log (|t| + 1))))
    linarith
  have hnonneg1 : 0 ≤ C₁ * Real.sqrt (x / Real.log (x + 1)) * Real.sqrt (Real.log (x + 1)) := by
    positivity
  calc ‖∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω (m : ℝ) u‖
      ≤ (∫ u in liNode 1..x, g₁ u) + ∫ u in liNode 1..x, g₂ u := hle_int
    _ ≤ 8 * C₁ * (Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1)))) := by
        rw [mul_assoc, mul_add]; linarith

/-- Deterministic $(x, t)$-interpolation: if $\omega$ lies in the open unit-mass intervals
$(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2))$ and hits only finitely many bad events
`badExpSumEvent (k + 1) (m + 1)`, then `primeExpSumDiff ω t x` obeys the uniform
exponential-sum bound for all $x \ge 1$ and $t \in \mathbb{R}$. -/
theorem exists_expSum_bound_of_finite_badExpSumEvent {ω : ℕ → ℝ}
    (hIoo : ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))
    (hfin : {p : ℕ × ℕ | ω ∈ badExpSumEvent (p.1 + 1) (p.2 + 1)}.Finite) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      ‖primeExpSumDiff ω t x‖ ≤
        C * Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1))) := by
  have hpos : ∀ n : ℕ, 0 < ω n := fun n ↦ (liNode_pos (n + 1)).trans (hIoo n).1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_expSum_bound_int_of_finite_badExpSumEvent hIoo hfin
  have hnonneg_t : ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ, 0 ≤ t →
      ‖primeExpSumDiff ω t x‖ ≤
        (9 * C₁ + 1) * Real.sqrt (x / Real.log (x + 1)) *
          (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1))) := by
    intro x hx t ht
    set R : ℝ := Real.sqrt (x / Real.log (x + 1)) *
        (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1)))
    have h1_le_R : 1 ≤ R :=
      (by simpa using Real.sqrt_le_sqrt hx : (1 : ℝ) ≤ Real.sqrt x).trans (expSum_rhs_ge_sqrt hx)
    rcases lt_or_ge x (liNode 1) with hx_lt | hx_ge
    · have hsum0 : primeExpSum ω t x = 0 :=
        primeExpSum_eq_zero_of_forall_gt fun n ↦
          hx_lt.trans ((strictMono_liNode.monotone (Nat.succ_pos n)).trans_lt (hIoo n).1)
      have hnorm_int : ‖modLiExpInt t x‖ ≤ 1 := by
        have h := norm_modLiExpInt_sub_le t (by linarith : (0 : ℝ) < x) hx_lt.le
        rw [modLiExpInt_liNode_one, zero_sub, norm_neg, modLi_liNode, Nat.cast_one] at h
        linarith [modLi_nonneg hx]
      rw [primeExpSumDiff_def, hsum0, zero_sub, norm_neg, mul_assoc]; nlinarith
    · set m : ℤ := ⌊t⌋
      set θ : ℝ := t - (m : ℝ)
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ht
      have hm_le_t : (m : ℝ) ≤ t := Int.floor_le t
      have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr hm_le_t
      have hθ_lt_one : θ < 1 := by linarith [Int.lt_floor_add_one t]
      have ht_eq : (m : ℝ) + θ = t := by ring
      have habs_m_le : |(m : ℝ)| ≤ |t| := by
        rw [abs_of_nonneg hm_nonneg, abs_of_nonneg ht]; exact hm_le_t
      have hlog_m_le : Real.log (|(m : ℝ)| + 1) ≤ Real.log (|t| + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hibp_diff := ht_eq ▸ primeExpSumDiff_ibp hIoo hx_ge (m : ℝ) θ
      have hnorm_bdy : ‖((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * primeExpSumDiff ω (m : ℝ) x‖ ≤ C₁ * R := by
        rw [norm_mul, norm_cpow_neg_mul_I (by linarith) θ, one_mul]
        have hstep := hC₁ x hx m
        rw [mul_assoc] at hstep
        refine hstep.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add_right (Real.sqrt_le_sqrt hlog_m_le) _) (Real.sqrt_nonneg _)) hC₁_pos.le)
      have hnorm_int :=
        norm_integral_cpow_mul_primeExpSumDiff_le hC₁_pos hC₁ hx_ge hlog_m_le (θ := θ)
      have hnorm_θI : ‖(θ : ℂ) * I‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hθ_nonneg]
        exact hθ_lt_one.le
      have hmul_int : ‖((θ : ℂ) * I) *
          ∫ u in liNode 1..x,
            ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω (m : ℝ) u‖ ≤ 8 * C₁ * R := by
        rw [norm_mul]
        exact (mul_le_mul hnorm_θI hnorm_int (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [mul_assoc]
      calc ‖primeExpSumDiff ω t x‖
          ≤ ‖((x : ℝ) : ℂ) ^ (-(θ : ℂ) * I) * primeExpSumDiff ω (m : ℝ) x‖ +
            ‖((θ : ℂ) * I) *
              ∫ u in liNode 1..x,
                ((u : ℝ) : ℂ) ^ (-(θ : ℂ) * I - 1) * primeExpSumDiff ω (m : ℝ) u‖ := by
              rw [hibp_diff]; exact norm_add_le _ _
        _ ≤ C₁ * R + 8 * C₁ * R := add_le_add hnorm_bdy hmul_int
        _ ≤ (9 * C₁ + 1) * R := by nlinarith
  refine ⟨9 * C₁ + 1, by linarith, fun x hx t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hnonneg_t x hx t ht
  · rw [← norm_primeExpSumDiff_neg hpos t (by linarith)]
    simpa [abs_neg] using hnonneg_t x hx (-t) (neg_nonneg.mpr ht)

/-- Almost surely under `Measure.infinitePi liNodeMeasure`, the random Beurling prime
exponential sum satisfies the uniform bound
$\bigl|\sum_{\omega(n) \le x} \omega(n)^{-it} - \int_{\mathrm{liNode}(1)}^x u^{-it}\,
\mathrm{modLiIntegrand}(u)\,du\bigr| \le C \sqrt{x / \log(x+1)}(\sqrt{\log(x+1)} +
\sqrt{\log(|t|+1)})$ for all $x \ge 1$ and $t \in \mathbb{R}$. -/
theorem ae_expSum_bound_infinitePi :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure,
      ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
        ‖(∑' n : ℕ, if ω n ≤ x then ((ω n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0) -
          ∫ u in liNode 1..x, ((u : ℝ) : ℂ) ^ (-(t : ℂ) * I) * (modLiIntegrand u : ℂ)‖ ≤
          C * Real.sqrt (x / Real.log (x + 1)) *
            (Real.sqrt (Real.log (x + 1)) + Real.sqrt (Real.log (|t| + 1))) := by
  filter_upwards [ae_mem_Ioo_liNode_infinitePi, ae_finite_badExpSumEvent_infinitePi]
    with ω hIoo hfin
  simpa only [primeExpSumDiff_def, primeExpSum_def, modLiExpInt_def] using
    exists_expSum_bound_of_finite_badExpSumEvent hIoo hfin


end Papers.arxiv_2301_11782
