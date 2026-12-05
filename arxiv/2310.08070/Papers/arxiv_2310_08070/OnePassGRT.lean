module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08070.SignificantState
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Pass `L₂`-Extractor Learning Lower Bound (`arXiv:2310.08070`, Section 4.2)

This module proves unconditionally under standard Lean axioms the one-pass learning theorem of
Garg–Raz–Tal (`setup.tex`, Theorem 4 / `theo:GRT-extractor`) by instantiating the truncated
progress analysis from `SignificantState.lean` for `j = 1`, `High = ∅`, and `ch = cb = 0`,
together with an elementary treatment of the `T ≤ 1` regime valid for any number of passes.

## Main definitions

- `onePassReach`: recursive layer-by-layer truncated one-pass reachability (`setup.tex:72-125`).
- `onePassTruncatedPass`: `TruncatedPass` instance for a one-pass learning program.

## Main results

- `exists_goodEvent_of_T_le_one`: flat good event for any `q`-pass program of length `T ≤ 1`.
- `theo_GRT_extractor`: unconditional proof of Theorem 4 (`setup.tex:129-151`).
-/

public section

namespace Papers.arxiv_2310_08070

private theorem exp_le_two_rpow {x c : ℝ} (hx : x ≤ c * Real.log 2) :
    Real.exp x ≤ (2 : ℝ) ^ c := by
  calc Real.exp x
      ≤ Real.exp (c * Real.log 2) := Real.exp_le_exp.mpr hx
    _ = (2 : ℝ) ^ c := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- **Core Significant-State Bound (`significant-analysis.tex`, Lemma 9)**:
Unrolling `lemma_Zi_grow` gives an explicit upper bound on `Pr[v₀ → s]` for every significant
state `s` at any layer `i ≤ T`, parameterized by `δ, C_inv, C_ce, C_M`. -/
theorem TruncatedPass.lemma_sig_state_core {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    {M : A → X → ℤˣ} {k_ext r_ext ell_s ell_sigv ell_high ell_bias : ℝ}
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {ell_ext δ C_inv C_ce C_M : ℝ}
    (hM_ext : IsL2Extractor M k_ext ell_ext r_ext)
    (hk : 1 ≤ k_ext / 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hbias_nonneg : 0 ≤ ell_bias)
    (hCinv : 1 ≤ (1 - (9 / 4 : ℝ) * δ) * (1 + C_inv * δ)) (hCinv_nn : 0 ≤ C_inv)
    (hCce_nonHigh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ C_ce⁻¹)
    (hCce_high : (1 / 2 : ℝ) * (1 - δ / 4) ≥ C_ce⁻¹)
    (hCce_pos : 0 < C_ce)
    (hge1 : 1 ≤ C_ce * (2 : ℝ) ^ (ell_s + ell_bias))
    (hr_ext : (2 : ℝ) ^ (-r_ext) ≤ δ)
    (hsigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ / 4))
    (hell_ext : C_ce ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) ≤ (2 : ℝ) ^ ell_ext)
    (hCM : (T : ℝ) * ((C_inv + 1) * δ + 2 * (2 : ℝ) ^ (-(k_ext / 2))) ≤ C_M * Real.log 2)
    (i : Fin (T + 1)) (s : V)
    (hsig : (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (B.reach i s))) :
    unifProb (B.reach i s) ≤
      ((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (C_M + ell_high + ell_bias - 2 * ell_s)) := by
  by_cases hs : 0 < unifProb (B.reach i s)
  · set k : ℝ := k_ext / 2
    set M_step : ℝ := (1 + (2 : ℝ) ^ (-k)) * (1 + C_inv * δ) * (1 + δ + (2 : ℝ) ^ (-k))
    set Ps : X → ℝ := condDistX (B.reach i s)
    have hPs_nn : ∀ x, 0 ≤ Ps x := condDistX_nonneg _
    have hPs_sum : ∑ x : X, Ps x = 1 := sum_condDistX hs
    have hPs_l2 := B.coro_sig_state_ell2_bound hδ_pos hδ_le hbias_nonneg hCce_nonHigh hCce_high
      hCce_pos hge1 hr_ext hsigv i s hs
    have hM_ge1 : 1 ≤ M_step := by
      have h1 : 1 ≤ 1 + (2 : ℝ) ^ (-k) := by
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k)]
      have h2 : 1 ≤ 1 + C_inv * δ := by nlinarith
      have h3 : 1 ≤ 1 + δ + (2 : ℝ) ^ (-k) := by
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k)]
      have h12 : 1 ≤ (1 + (2 : ℝ) ^ (-k)) * (1 + C_inv * δ) := by nlinarith
      dsimp only [M_step]; nlinarith
    have hZ_bound : ∀ (m : ℕ) (hm : m ≤ T),
        B.progressZ k Ps ⟨m, Nat.lt_succ_of_le hm⟩ ≤
          ((m : ℝ) + 1) * (M_step ^ (m : ℝ)) ^ k * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ : Fin (T + 1)) = 0 from rfl,
          B.progressZ_zero hPs_sum]
        simp
      | succ m ih =>
        intro hm
        have hstep := B.lemma_Zi_grow hM_ext hk hδ_pos hδ_le hbias_nonneg hCinv hCinv_nn
          hCce_nonHigh hCce_high hCce_pos hr_ext hsigv hell_ext hPs_nn hPs_l2 ⟨m, hm⟩
        have hprev := ih (Nat.le_of_succ_le hm)
        have hpow_step :
            M_step ^ k * (M_step ^ (m : ℝ)) ^ k = (M_step ^ ((m + 1 : ℕ) : ℝ)) ^ k := by
          rw [← Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _),
            Nat.cast_add, Nat.cast_one, Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
        have hpow_ge1 : 1 ≤ (M_step ^ ((m + 1 : ℕ) : ℝ)) ^ k :=
          Real.one_le_rpow (Real.one_le_rpow hM_ge1 (Nat.cast_nonneg _)) (by linarith)
        have hbase_nn : 0 ≤ ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := Real.rpow_nonneg (sq_nonneg _) _
        calc B.progressZ k Ps ⟨m + 1, Nat.lt_succ_of_le hm⟩
            ≤ M_step ^ k * B.progressZ k Ps ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ +
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := hstep
          _ ≤ M_step ^ k * (((m : ℝ) + 1) * (M_step ^ (m : ℝ)) ^ k *
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k) +
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
              add_le_add (mul_le_mul_of_nonneg_left hprev (Real.rpow_nonneg (by linarith) _)) le_rfl
          _ = ((m : ℝ) + 1) * (M_step ^ ((m + 1 : ℕ) : ℝ)) ^ k *
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k +
                1 * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by rw [← hpow_step]; ring
          _ ≤ ((m : ℝ) + 1) * (M_step ^ ((m + 1 : ℕ) : ℝ)) ^ k *
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k +
                (M_step ^ ((m + 1 : ℕ) : ℝ)) ^ k * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow_ge1 hbase_nn)
          _ = (((m + 1 : ℕ) : ℝ) + 1) * (M_step ^ ((m + 1 : ℕ) : ℝ)) ^ k *
                ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by push_cast; ring
    have hM_le_exp : M_step ≤ Real.exp ((C_inv + 1) * δ + 2 * (2 : ℝ) ^ (-k)) := by
      have h1 : 1 + (2 : ℝ) ^ (-k) ≤ Real.exp ((2 : ℝ) ^ (-k)) := by
        linarith [Real.add_one_le_exp ((2 : ℝ) ^ (-k))]
      have h2 : 1 + C_inv * δ ≤ Real.exp (C_inv * δ) := by
        linarith [Real.add_one_le_exp (C_inv * δ)]
      have h3 : 1 + δ + (2 : ℝ) ^ (-k) ≤ Real.exp (δ + (2 : ℝ) ^ (-k)) := by
        linarith [Real.add_one_le_exp (δ + (2 : ℝ) ^ (-k))]
      calc M_step
          ≤ Real.exp ((2 : ℝ) ^ (-k)) * Real.exp (C_inv * δ) * Real.exp (δ + (2 : ℝ) ^ (-k)) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (le_of_lt (Real.exp_pos _)))
              h3 (by positivity) (by positivity)
        _ = Real.exp ((C_inv + 1) * δ + 2 * (2 : ℝ) ^ (-k)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hMT : M_step ^ (i.val : ℝ) ≤ (2 : ℝ) ^ C_M := by
      have hiT : (i.val : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      calc M_step ^ (i.val : ℝ)
          ≤ M_step ^ (T : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_ge1 hiT
        _ ≤ (Real.exp ((C_inv + 1) * δ + 2 * (2 : ℝ) ^ (-k))) ^ (T : ℝ) :=
            Real.rpow_le_rpow (by linarith) hM_le_exp (Nat.cast_nonneg T)
        _ = Real.exp ((T : ℝ) * ((C_inv + 1) * δ + 2 * (2 : ℝ) ^ (-k))) := by
            rw [← Real.exp_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ C_M := exp_le_two_rpow hCM
    have hsingle : unifProb (B.reach i s) *
        (2 : ℝ) ^ (-k * ((B.ch i s : ℝ) + (B.cb i s : ℝ))) *
        (innerX Ps Ps) ^ k ≤ B.progressZ k Ps i :=
      B.progressZ_ge_single hPs_nn i s
    have hinner_ge : (2 : ℝ) ^ (2 * k * ell_s) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k ≤
        (innerX Ps Ps) ^ k := by
      rw [innerX_self]
      have hsq : ((2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹) ^ 2 ≤ l2Norm Ps ^ 2 :=
        sq_le_sq' (by linarith [l2Norm_nonneg Ps,
          show (0 : ℝ) ≤ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ by positivity]) hsig
      have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by linarith : (0 : ℝ) ≤ k)
      rw [mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
        ← Real.rpow_natCast ((2 : ℝ) ^ ell_s) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
      convert hpow using 2
      congr 1; push_cast; ring
    have hcnt_ge : (2 : ℝ) ^ (-k * (ell_high + ell_bias)) ≤
        (2 : ℝ) ^ (-k * ((B.ch i s : ℝ) + (B.cb i s : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hch := B.ch_le i s hs
      have hcb := B.cb_le i s hs
      nlinarith
    have hZi_le : B.progressZ k Ps i ≤
        ((T : ℝ) + 1) * (2 : ℝ) ^ (k * C_M) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
      have hiT : (i.val : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      have hz := hZ_bound i.val (Nat.le_of_lt_succ i.isLt)
      have hpow_MT : (M_step ^ (i.val : ℝ)) ^ k ≤ (2 : ℝ) ^ (k * C_M) := by
        calc (M_step ^ (i.val : ℝ)) ^ k
            ≤ ((2 : ℝ) ^ C_M) ^ k :=
              Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hMT (by linarith)
          _ = (2 : ℝ) ^ (k * C_M) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
      calc B.progressZ k Ps i
          ≤ ((i.val : ℝ) + 1) * (M_step ^ (i.val : ℝ)) ^ k * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := hz
        _ ≤ ((T : ℝ) + 1) * (2 : ℝ) ^ (k * C_M) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hpow_MT
                (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
                (by positivity))
              (Real.rpow_nonneg (sq_nonneg _) _)
    have hXbase_pos : 0 < ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k :=
      Real.rpow_pos_of_pos (sq_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))) _
    have hcomb : unifProb (B.reach i s) *
        (2 : ℝ) ^ (-k * (ell_high + ell_bias) + 2 * k * ell_s) *
        ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k ≤
        ((T : ℝ) + 1) * (2 : ℝ) ^ (k * C_M) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := by
      calc unifProb (B.reach i s) *
            (2 : ℝ) ^ (-k * (ell_high + ell_bias) + 2 * k * ell_s) *
            ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k
          = unifProb (B.reach i s) * (2 : ℝ) ^ (-k * (ell_high + ell_bias)) *
              ((2 : ℝ) ^ (2 * k * ell_s) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k) := by
            rw [Real.rpow_add (by norm_num)]; ring
        _ ≤ unifProb (B.reach i s) *
              (2 : ℝ) ^ (-k * ((B.ch i s : ℝ) + (B.cb i s : ℝ))) *
              (innerX Ps Ps) ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcnt_ge (le_of_lt hs)) hinner_ge
              (by positivity) (by positivity)
        _ ≤ B.progressZ k Ps i := hsingle
        _ ≤ ((T : ℝ) + 1) * (2 : ℝ) ^ (k * C_M) * ((Fintype.card X : ℝ)⁻¹ ^ 2) ^ k := hZi_le
    have hcancel := le_of_mul_le_mul_right hcomb hXbase_pos
    have h2pos : 0 < (2 : ℝ) ^ (-k * (ell_high + ell_bias) + 2 * k * ell_s) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [← le_div_iff₀ h2pos] at hcancel
    refine hcancel.trans (le_of_eq ?_)
    rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]
    congr 2; ring
  · have h0 : unifProb (B.reach i s) = 0 := le_antisymm (not_lt.mp hs) (unifProb_nonneg _)
    rw [h0]
    positivity

/-- **Lemma 9 (`significant-analysis.tex:43-66`, `lemma:sig-state-multi-pass`)**:
Exact published statement of the multi-pass significant-state probability bound. -/
theorem TruncatedPass.lemma_sig_state_multi_pass {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    {M : A → X → ℤˣ} {k_ext r_ext ell_s ell_sigv ell_high ell_bias : ℝ}
    (B : TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv ell_high ell_bias)
    {ell_ext r_len : ℝ}
    (hM_ext : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (hs_nn : 0 ≤ ell_s) (hbias_nn : 0 ≤ ell_bias)
    (h_ext : ell_s + ell_sigv + ell_bias + 5 ≤ ell_ext)
    (h_sigv : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s + ell_bias + 2 * r_len + 5) ≤ (2 : ℝ) ^ ell_sigv)
    (hr_r : r_len ≤ r_ext / 2) (hr_k : r_len ≤ k_ext / 4)
    (i : Fin (T + 1)) (s : V)
    (hsig : (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (B.reach i s))) :
    unifProb (B.reach i s) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell_s - ell_bias - ell_high - 5)) := by
  have hk_ge1 : 1 ≤ k_ext / 2 := by linarith
  set δ' : ℝ := (2 : ℝ) ^ (-2 * r_len)
  have hδ'_pos : 0 < δ' := Real.rpow_pos_of_pos (by norm_num) _
  have hδ'_le : δ' ≤ 1 / 4 := by
    calc δ' ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hCinv' : 1 ≤ (1 - (9 / 4 : ℝ) * δ') * (1 + 6 * δ') := by nlinarith
  have hCce_nh' : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ') ≥ (5 : ℝ)⁻¹ := by linarith
  have hCce_h' : (1 / 2 : ℝ) * (1 - δ' / 4) ≥ (5 : ℝ)⁻¹ := by linarith
  have hge1 : 1 ≤ (5 : ℝ) * (2 : ℝ) ^ (ell_s + ell_bias) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (ell_s + ell_bias) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  have hr_ext_le' : (2 : ℝ) ^ (-r_ext) ≤ δ' :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsigv' : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
      (2 : ℝ) ^ (-ell_bias - 1) * (δ' / 4) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ell_sigv := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s) ≤
        (2 : ℝ) ^ (-ell_bias - 2 * r_len - 5) * (2 : ℝ) ^ ell_sigv := by
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ell_bias + 2 * r_len + 5)
      have hmul : (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s) * (2 : ℝ) ^ (ell_bias + 2 * r_len + 5) ≤
          (2 : ℝ) ^ ell_sigv := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]
        convert h_sigv using 2; congr 1; ring
      calc (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s)
          ≤ (2 : ℝ) ^ ell_sigv / (2 : ℝ) ^ (ell_bias + 2 * r_len + 5) :=
            (le_div_iff₀ hpos).mpr hmul
        _ = (2 : ℝ) ^ (-ell_bias - 2 * r_len - 5) * (2 : ℝ) ^ ell_sigv := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]; congr 2; ring
    calc (B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv)
        = ((B.j : ℝ) * (2 : ℝ) ^ (2 * ell_s)) / (2 : ℝ) ^ ell_sigv := by
          rw [Real.rpow_sub (by norm_num), mul_div_assoc]
      _ ≤ (2 : ℝ) ^ (-ell_bias - 2 * r_len - 5) := (div_le_iff₀ h2pos).mpr h1
      _ ≤ (2 : ℝ) ^ (-ell_bias - 2 * r_len - 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-ell_bias - 1) * (δ' / 4) := by
          simp only [δ']
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h4, div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
  have hell_ext' : (5 : ℝ) ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) ≤ (2 : ℝ) ^ ell_ext := by
    calc (5 : ℝ) ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias)
        ≤ (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias) := by
          have : (5 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (ell_s + ell_sigv + ell_bias + 5) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ell_ext := Real.rpow_le_rpow_of_exponent_le (by norm_num) h_ext
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hTδ' : (T : ℝ) * δ' ≤ 1 / 2 := by
    calc (T : ℝ) * δ'
        ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-2 * r_len) :=
          mul_le_mul_of_nonneg_right hT (le_of_lt hδ'_pos)
      _ = (2 : ℝ) ^ (-r_len) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hTk : (T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2)) ≤ 1 / 2 := by
    calc (T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2))
        ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-2 * r_len) :=
          mul_le_mul hT (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-r_len) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hCM : (T : ℝ) * ((6 + 1) * δ' + 2 * (2 : ℝ) ^ (-(k_ext / 2))) ≤ 7 * Real.log 2 := by
    have h1 : (T : ℝ) * ((6 + 1) * δ' + 2 * (2 : ℝ) ^ (-(k_ext / 2))) =
        7 * ((T : ℝ) * δ') + 2 * ((T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2))) := by ring
    rw [h1]; linarith
  have hcore := B.lemma_sig_state_core hM_ext hk_ge1 hδ'_pos hδ'_le hbias_nn hCinv' (by norm_num)
    hCce_nh' hCce_h' (by norm_num) hge1 hr_ext_le' hsigv' hell_ext' hCM i s hsig
  by_cases htriv : ell_s - ell_bias - ell_high - 5 ≤ 0
  · refine (unifProb_le_one _).trans ?_
    have hexp : 0 ≤ -(1 / 2 : ℝ) * k_ext * (ell_s - ell_bias - ell_high - 5) := by nlinarith
    exact Real.one_le_rpow (by norm_num) hexp
  · push Not at htriv
    have hhi_nn : 0 ≤ ell_high := by
      have h0 : 0 < unifProb (B.reach 0 B.start) := by
        rw [unifProb_pos_iff]
        exact ⟨(Classical.arbitrary X, fun _ => Classical.arbitrary A), (B.reach_zero _ _).mpr rfl⟩
      have := B.ch_le 0 B.start h0
      rw [B.ch_zero] at this
      simpa using this
    have hell_s_ge5 : 5 ≤ ell_s := by linarith
    have hT1 : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (k_ext / 2) := by
      have h2r : (2 : ℝ) ^ r_len + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
        linarith
      calc (T : ℝ) + 1
          ≤ (2 : ℝ) ^ r_len + 1 := by linarith
        _ ≤ (2 : ℝ) ^ (r_len + 1) := h2r
        _ ≤ (2 : ℝ) ^ (k_ext / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc unifProb (B.reach i s)
        ≤ ((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (7 + ell_high + ell_bias - 2 * ell_s)) := hcore
      _ ≤ (2 : ℝ) ^ (k_ext / 2) *
            (2 : ℝ) ^ ((k_ext / 2) * (7 + ell_high + ell_bias - 2 * ell_s)) :=
          mul_le_mul_of_nonneg_right hT1 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((k_ext / 2) * (8 + ell_high + ell_bias - 2 * ell_s)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell_s - ell_bias - ell_high - 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-! ### Elementary `T ≤ 1` Good Event (for Any `q`-Pass Learning Program) -/

/-- For `T ≤ 1`, any `q`-pass learning program `B` reads at most one sample `(a₀, M(a₀, x))`
repeatedly, so thresholding the marginal label probability at `2^(-ℓ)` yields a flat good event
with failure probability at most `2^(-ℓ)` and posterior `ℓ_∞`-norm at most `2^ℓ · |X|⁻¹`. -/
theorem exists_goodEvent_of_T_le_one {q T : ℕ} {V A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP q T V A X) (M : A → X → ℤˣ) {ell : ℝ} (hell : 1 ≤ ell) (hT : T ≤ 1) :
    ∃ G : X × (Fin T → A) → Prop,
      unifProb (fun p => ¬ G p) ≤ (2 : ℝ) ^ (-ell) ∧
      ∀ v : V,
        0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
        l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
  classical
  have hTcases : T = 0 ∨ T = 1 := by omega
  rcases hTcases with rfl | rfl
  · refine ⟨fun _ => True, ?_, ?_⟩
    · have h0 : unifProb (fun _ : X × (Fin 0 → A) => ¬ True) = 0 := by
        rw [unifProb_eq_zero_iff]; intro _ h; exact h trivial
      rw [h0]; positivity
    · intro v hv
      have hconst : ∀ x₁ x₂ (as₁ as₂ : Fin 0 → A),
          B.finalVertex M x₁ as₁ = B.finalVertex M x₂ as₂ := by
        intro x₁ x₂ as₁ as₂
        have hpass : ∀ (p : Fin q) (u : V), B.runPass M x₁ as₁ p u = B.runPass M x₂ as₂ p u := by
          intro p u
          simp only [LearningBP.runPass_eq_runPassPrefix, LearningBP.runPassPrefix_zero]
        have hpasses : ∀ (k : ℕ) (hk : k ≤ q),
            B.runPasses M x₁ as₁ k hk = B.runPasses M x₂ as₂ k hk := by
          intro k
          induction k with
          | zero => intro _; simp only [LearningBP.runPasses_zero]
          | succ k ih =>
            intro hk
            simp only [LearningBP.runPasses_succ, ih (Nat.le_of_succ_le hk)]
            exact hpass _ _
        simp only [LearningBP.finalVertex_eq]
        exact hpasses q le_rfl
      rcases (unifProb_pos_iff _).mp hv with ⟨⟨x₀, as₀⟩, hv₀, _⟩
      have hall : ∀ p : X × (Fin 0 → A), (B.finalVertex M p.1 p.2 = v ∧ True) ↔ True := by
        intro p
        simp only [and_true, iff_true]
        rw [hconst p.1 x₀ p.2 as₀, hv₀]
      have hdist : condDistX (fun p : X × (Fin 0 → A) => B.finalVertex M p.1 p.2 = v ∧ True) =
          fun _ : X => (Fintype.card X : ℝ)⁻¹ := by
        rw [condDistX_congr hall]
        funext x; exact condDistX_true x
      rw [hdist, l2Norm_unif, linfNorm_unif]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ell := Real.one_le_rpow (by norm_num) (by linarith)
      have hXnn : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      exact ⟨by nlinarith, by nlinarith⟩
  · let pSign : A → ℤˣ → ℝ := fun a b => unifProb (fun x' : X => M a x' = b)
    let G : X × (Fin 1 → A) → Prop := fun p => (2 : ℝ) ^ (-ell) ≤ pSign (p.2 0) (M (p.2 0) p.1)
    refine ⟨G, ?_, ?_⟩
    · have hswap : unifProb (fun p : X × (Fin 1 → A) => ¬ G p) =
          unifExpect (fun as : Fin 1 → A =>
            unifProb (fun x : X => ¬ ((2 : ℝ) ^ (-ell) ≤ pSign (as 0) (M (as 0) x)))) := by
        rw [← unifProb_equiv (Equiv.prodComm (Fin 1 → A) X), unifProb_prod]; rfl
      rw [hswap]
      calc unifExpect (fun as : Fin 1 → A =>
              unifProb (fun x : X => ¬ ((2 : ℝ) ^ (-ell) ≤ pSign (as 0) (M (as 0) x))))
          ≤ unifExpect (fun _ : Fin 1 → A => (2 : ℝ) ^ (-ell)) := by
            refine unifExpect_mono fun as => ?_
            set a : A := as 0
            have hsum1 : pSign a 1 + pSign a (-1) = 1 := by
              dsimp only [pSign]
              have hd : unifProb (fun x : X => M a x = 1 ∨ M a x = -1) =
                  pSign a 1 + pSign a (-1) := by
                have := unifProb_sum_disjoint (Finset.univ : Finset ℤˣ) (fun b x => M a x = b)
                  (fun b₁ _ b₂ _ hne x ⟨h1, h2⟩ => hne (h1.symm.trans h2))
                have h2 : ∑ b : ℤˣ, unifProb (fun x : X => M a x = b) =
                    pSign a 1 + pSign a (-1) := by
                  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
                  rw [huniv, Finset.sum_pair (by decide)]
                rw [← h2, ← this]
                exact unifProb_congr fun x => by
                  rcases Int.units_eq_one_or (M a x) with h | h <;> simp [h]
              rw [← hd, ← unifProb_true (Ω := X)]
              exact unifProb_congr fun x => by
                rcases Int.units_eq_one_or (M a x) with h | h <;> simp [h]
            have hhalf : (2 : ℝ) ^ (-ell) ≤ 1 / 2 := by
              calc (2 : ℝ) ^ (-ell) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 1 / 2 := by norm_num
            by_cases h1 : (2 : ℝ) ^ (-ell) ≤ pSign a 1
            · by_cases h2 : (2 : ℝ) ^ (-ell) ≤ pSign a (-1)
              · have h0 : unifProb (fun x : X => ¬ ((2 : ℝ) ^ (-ell) ≤ pSign a (M a x))) = 0 := by
                  rw [unifProb_eq_zero_iff]
                  intro x hx
                  rcases Int.units_eq_one_or (M a x) with hM | hM <;> rw [hM] at hx
                  · exact hx h1
                  · exact hx h2
                rw [h0]; positivity
              · have hlt : pSign a (-1) < (2 : ℝ) ^ (-ell) := not_le.mp h2
                calc unifProb (fun x : X => ¬ ((2 : ℝ) ^ (-ell) ≤ pSign a (M a x)))
                    ≤ pSign a (-1) := by
                      refine unifProb_mono fun x hx => ?_
                      rcases Int.units_eq_one_or (M a x) with hM | hM
                      · rw [hM] at hx; exact absurd h1 hx
                      · exact hM
                  _ ≤ (2 : ℝ) ^ (-ell) := le_of_lt hlt
            · have hlt : pSign a 1 < (2 : ℝ) ^ (-ell) := not_le.mp h1
              have h2 : (2 : ℝ) ^ (-ell) ≤ pSign a (-1) := by linarith
              calc unifProb (fun x : X => ¬ ((2 : ℝ) ^ (-ell) ≤ pSign a (M a x)))
                  ≤ pSign a 1 := by
                    refine unifProb_mono fun x hx => ?_
                    rcases Int.units_eq_one_or (M a x) with hM | hM
                    · exact hM
                    · rw [hM] at hx; exact absurd h2 hx
                _ ≤ (2 : ℝ) ^ (-ell) := le_of_lt hlt
        _ = (2 : ℝ) ^ (-ell) := unifExpect_const _
    · intro v hv
      have hfinal_eq : ∀ (x₁ x₂ : X) (as₁ as₂ : Fin 1 → A),
          as₁ 0 = as₂ 0 → M (as₁ 0) x₁ = M (as₂ 0) x₂ →
          B.finalVertex M x₁ as₁ = B.finalVertex M x₂ as₂ := by
        intro x₁ x₂ as₁ as₂ ha hM
        have hpass : ∀ (p : Fin q) (u : V), B.runPass M x₁ as₁ p u = B.runPass M x₂ as₂ p u := by
          intro p u
          simp only [LearningBP.runPass_eq_runPassPrefix, LearningBP.runPassPrefix_succ,
            LearningBP.runPassPrefix_zero]
          change B.step p 0 u (as₁ 0) (M (as₁ 0) x₁) = B.step p 0 u (as₂ 0) (M (as₂ 0) x₂)
          rw [hM, ha]
        have hpasses : ∀ (k : ℕ) (hk : k ≤ q),
            B.runPasses M x₁ as₁ k hk = B.runPasses M x₂ as₂ k hk := by
          intro k
          induction k with
          | zero => intro _; simp only [LearningBP.runPasses_zero]
          | succ k ih =>
            intro hk
            simp only [LearningBP.runPasses_succ, ih (Nat.le_of_succ_le hk)]
            exact hpass _ _
        simp only [LearningBP.finalVertex_eq]
        exact hpasses q le_rfl
      have hlinf : linfNorm (condDistX (fun p : X × (Fin 1 → A) =>
          B.finalVertex M p.1 p.2 = v ∧ G p)) ≤ (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
        set E : X × (Fin 1 → A) → Prop := fun p => B.finalVertex M p.1 p.2 = v ∧ G p
        let Eab : A → ℤˣ → X × (Fin 1 → A) → Prop := fun a b p =>
          E p ∧ p.2 0 = a ∧ M a p.1 = b
        set S : Finset (A × ℤˣ) := Finset.univ.filter fun ab => 0 < unifProb (Eab ab.1 ab.2)
        have hpart : unifProb E = ∑ ab ∈ S, unifProb (Eab ab.1 ab.2) := by
          rw [Finset.sum_filter]
          have hall : ∑ ab : A × ℤˣ, unifProb (Eab ab.1 ab.2) = unifProb E := by
            rw [← unifProb_sum_disjoint Finset.univ]
            · exact unifProb_congr fun p =>
                ⟨fun ⟨_, _, hEp, _, _⟩ => hEp,
                 fun hEp => ⟨(p.2 0, M (p.2 0) p.1), Finset.mem_univ _, hEp, rfl, rfl⟩⟩
            · intro ab₁ _ ab₂ _ hne p ⟨⟨_, ha₁, hM₁⟩, ⟨_, ha₂, hM₂⟩⟩
              apply hne
              have ha : ab₁.1 = ab₂.1 := ha₁.symm.trans ha₂
              have hb : ab₁.2 = ab₂.2 := by rw [← hM₁, ha, hM₂]
              exact Prod.ext ha hb
          rw [← hall]
          refine Finset.sum_congr rfl fun ab _ => ?_
          split_ifs with h
          · rfl
          · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
        have hconv : condDistX E = fun x =>
            ∑ ab ∈ S, (unifProb (Eab ab.1 ab.2) / unifProb E) * condDistX (Eab ab.1 ab.2) x := by
          funext x
          have hnum : unifProb (fun p : X × (Fin 1 → A) => p.1 = x ∧ E p) =
              ∑ ab ∈ S, unifProb (fun p : X × (Fin 1 → A) => p.1 = x ∧ Eab ab.1 ab.2 p) := by
            rw [Finset.sum_filter]
            have hall : ∑ ab : A × ℤˣ,
                unifProb (fun p : X × (Fin 1 → A) => p.1 = x ∧ Eab ab.1 ab.2 p) =
                unifProb (fun p : X × (Fin 1 → A) => p.1 = x ∧ E p) := by
              rw [← unifProb_sum_disjoint Finset.univ]
              · exact unifProb_congr fun p =>
                  ⟨fun ⟨_, _, hp1, hEp, _, _⟩ => ⟨hp1, hEp⟩,
                   fun ⟨hp1, hEp⟩ =>
                     ⟨(p.2 0, M (p.2 0) p.1), Finset.mem_univ _, hp1, hEp, rfl, rfl⟩⟩
              · intro ab₁ _ ab₂ _ hne p ⟨⟨_, _, ha₁, hM₁⟩, ⟨_, _, ha₂, hM₂⟩⟩
                apply hne
                have ha : ab₁.1 = ab₂.1 := ha₁.symm.trans ha₂
                have hb : ab₁.2 = ab₂.2 := by rw [← hM₁, ha, hM₂]
                exact Prod.ext ha hb
            rw [← hall]
            refine Finset.sum_congr rfl fun ab _ => ?_
            split_ifs with h
            · rfl
            · have h0 : unifProb (Eab ab.1 ab.2) = 0 :=
                le_antisymm (not_lt.mp h) (unifProb_nonneg _)
              exact le_antisymm ((unifProb_mono fun _ hp => hp.2).trans (le_of_eq h0))
                (unifProb_nonneg _)
          apply mul_right_cancel₀ (ne_of_gt hv)
          rw [condDistX_mul_prob, hnum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [← condDistX_mul_prob]
          field_simp [ne_of_gt hv]
        rw [hconv]
        refine linfNorm_convex_combo_le S _ _
          (fun ab _ => div_nonneg (unifProb_nonneg _) (le_of_lt hv))
          (by rw [← Finset.sum_div, ← hpart, div_self (ne_of_gt hv)])
          fun ab hab => ?_
        have hab_pos : 0 < unifProb (Eab ab.1 ab.2) := (Finset.mem_filter.mp hab).2
        rcases (unifProb_pos_iff _).mp hab_pos with ⟨⟨x₀, as₀⟩, ⟨hv₀, hG₀⟩, ha₀, hM₀⟩
        dsimp only at ha₀ hM₀
        have hpSign_ge : (2 : ℝ) ^ (-ell) ≤ pSign ab.1 ab.2 := by
          dsimp only [G] at hG₀
          rw [ha₀, hM₀] at hG₀
          exact hG₀
        have hiff : ∀ p : X × (Fin 1 → A), Eab ab.1 ab.2 p ↔ p.2 0 = ab.1 ∧ M ab.1 p.1 = ab.2 := by
          intro p
          constructor
          · rintro ⟨_, ha, hM⟩; exact ⟨ha, hM⟩
          · rintro ⟨ha, hM⟩
            refine ⟨⟨?_, ?_⟩, ha, hM⟩
            · rw [hfinal_eq p.1 x₀ p.2 as₀ (ha.trans ha₀.symm)
                (by rw [ha, ha₀, hM, hM₀]), hv₀]
            · dsimp only [G]
              rw [ha, hM]
              exact hpSign_ge
        have hpSign_pos : 0 < pSign ab.1 ab.2 :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hpSign_ge
        rw [linfNorm_le_iff]
        intro x
        rw [abs_of_nonneg (condDistX_nonneg _ _), condDistX_eq_div]
        have hprob_ab : unifProb (Eab ab.1 ab.2) =
            pSign ab.1 ab.2 * unifProb (fun as : Fin 1 → A => as 0 = ab.1) := by
          rw [unifProb_congr hiff, unifProb_congr (fun _ => and_comm)]
          exact unifProb_prod_and (fun x' : X => M ab.1 x' = ab.2)
            (fun as : Fin 1 → A => as 0 = ab.1)
        have hprob_x : unifProb (fun as : Fin 1 → A => Eab ab.1 ab.2 (x, as)) ≤
            unifProb (fun as : Fin 1 → A => as 0 = ab.1) :=
          unifProb_mono fun as h => ((hiff (x, as)).mp h).1
        have ha_pos : 0 < unifProb (fun as : Fin 1 → A => as 0 = ab.1) :=
          (unifProb_pos_iff _).mpr ⟨fun _ => ab.1, rfl⟩
        have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        rw [hprob_ab]
        calc unifProb (fun as : Fin 1 → A => Eab ab.1 ab.2 (x, as)) /
              ((Fintype.card X : ℝ) *
                (pSign ab.1 ab.2 * unifProb (fun as : Fin 1 → A => as 0 = ab.1)))
            ≤ unifProb (fun as : Fin 1 → A => as 0 = ab.1) /
              ((Fintype.card X : ℝ) *
                (pSign ab.1 ab.2 * unifProb (fun as : Fin 1 → A => as 0 = ab.1))) :=
              div_le_div_of_nonneg_right hprob_x (by positivity)
          _ = (pSign ab.1 ab.2)⁻¹ * (Fintype.card X : ℝ)⁻¹ := by
              field_simp [ne_of_gt hXpos, ne_of_gt hpSign_pos, ne_of_gt ha_pos]
          _ ≤ (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt hXpos))
              rw [inv_le_comm₀ hpSign_pos (Real.rpow_pos_of_pos (by norm_num) _),
                ← Real.rpow_neg (by norm_num)]
              exact hpSign_ge
      exact ⟨(l2Norm_le_linfNorm _).trans hlinf, hlinf⟩

/-! ### Unconditional Proof of the One-Pass GRT Theorem (`setup.tex`, Theorem 4) -/

/-- Recursive layer-by-layer truncated one-pass reachability (`setup.tex:72-125`), with
significant-state threshold `ell_s`, significant-value threshold `ell_sigv`, and bad-edge
threshold `r_ext`. -/
noncomputable def onePassReach {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (r_ext ell_s ell_sigv : ℝ) :
    (k : ℕ) → k ≤ T → V → X × (Fin T → A) → Prop
  | 0, _, v, _ => v = B.start
  | k + 1, hk, v, p =>
    ∃ u : V,
      let R := onePassReach B M r_ext ell_s ell_sigv k (Nat.le_of_succ_le hk) u
      let Pu := condDistX R
      R p ∧
      l2Norm Pu < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
      Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
      |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x)) Pu| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
      B.step ⟨0, Nat.zero_lt_one⟩ ⟨k, hk⟩ u (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v

theorem onePassReach_zero {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (r_ext ell_s ell_sigv : ℝ)
    (h0 : 0 ≤ T) (v : V) (p : X × (Fin T → A)) :
    onePassReach B M r_ext ell_s ell_sigv 0 h0 v p ↔ v = B.start := by
  rfl

theorem onePassReach_succ {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (r_ext ell_s ell_sigv : ℝ)
    (k : ℕ) (hk : k + 1 ≤ T) (v : V) (p : X × (Fin T → A)) :
    onePassReach B M r_ext ell_s ell_sigv (k + 1) hk v p ↔
      ∃ u : V,
        let R := onePassReach B M r_ext ell_s ell_sigv k (Nat.le_of_succ_le hk) u
        let Pu := condDistX R
        R p ∧
        l2Norm Pu < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
        Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x)) Pu| <
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
        B.step ⟨0, Nat.zero_lt_one⟩ ⟨k, hk⟩ u (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v := by
  rfl

theorem onePassReach_eq_runPassPrefix {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (r_ext ell_s ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (v : V) (p : X × (Fin T → A))
    (hr : onePassReach B M r_ext ell_s ell_sigv k hk v p) :
    B.runPassPrefix M p.1 p.2 ⟨0, Nat.zero_lt_one⟩ B.start k hk = v := by
  induction k generalizing v with
  | zero =>
    rw [LearningBP.runPassPrefix_zero]
    exact hr.symm
  | succ k ih =>
    rcases hr with ⟨u, hru, _, _, _, hstep⟩
    rw [LearningBP.runPassPrefix_succ, ih (Nat.le_of_succ_le hk) u hru, hstep]

theorem onePassReach_disjoint {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (r_ext ell_s ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (u₁ u₂ : V) (p : X × (Fin T → A))
    (h1 : onePassReach B M r_ext ell_s ell_sigv k hk u₁ p)
    (h2 : onePassReach B M r_ext ell_s ell_sigv k hk u₂ p) : u₁ = u₂ := by
  rw [← onePassReach_eq_runPassPrefix B M r_ext ell_s ell_sigv k hk u₁ p h1,
    onePassReach_eq_runPassPrefix B M r_ext ell_s ell_sigv k hk u₂ p h2]

theorem onePassReach_prefix {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (r_ext ell_s ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (v : V) (x : X) (a₁ a₂ : Fin T → A)
    (heq : ∀ t : Fin T, t.val < k → a₁ t = a₂ t) :
    onePassReach B M r_ext ell_s ell_sigv k hk v (x, a₁) ↔
      onePassReach B M r_ext ell_s ell_sigv k hk v (x, a₂) := by
  induction k generalizing v with
  | zero => simp [onePassReach]
  | succ k ih =>
    have heq' : ∀ t : Fin T, t.val < k → a₁ t = a₂ t := fun t ht => heq t (by omega)
    have hak : a₁ ⟨k, hk⟩ = a₂ ⟨k, hk⟩ := heq ⟨k, hk⟩ (Nat.lt_succ_self k)
    simp only [onePassReach, hak]
    refine exists_congr fun u => ?_
    rw [ih (Nat.le_of_succ_le hk) u heq']

theorem innerX_sign_to_massOf_bounds {X : Type*} [Fintype X] [Nonempty X]
    {p : X → ℝ} (hp_sum : ∑ x : X, p x = 1) {r_ext : ℝ} {M_a : X → ℤˣ} (b : ℤˣ)
    (hinner : |innerX (fun x => signReal (M_a x)) p| <
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹) :
    (1 / 2 : ℝ) - (2 : ℝ) ^ (-r_ext) ≤ massOf (fun x => M_a x = b) p ∧
    massOf (fun x => M_a x = b) p ≤ (1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext) := by
  classical
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x : X, (if M_a x = b then p x else 0) =
      (1 / 2 : ℝ) * (p x + signReal b * (signReal (M_a x) * p x)) := by
    intro x
    rcases Int.units_eq_one_or (M_a x) with hM | hM <;>
    rcases Int.units_eq_one_or b with hb | hb <;>
    simp [hM, hb] <;> ring
  have hsum : massOf (fun x => M_a x = b) p =
      (1 / 2 : ℝ) * (1 + signReal b * ((Fintype.card X : ℝ) *
        innerX (fun x => signReal (M_a x)) p)) := by
    rw [massOf_eq_sum]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
    rw [innerX_eq_unifExpect, unifExpect_eq_div, mul_div_cancel₀ _ (ne_of_gt hXpos)]
  rw [hsum]
  have habs : |signReal b * ((Fintype.card X : ℝ) * innerX (fun x => signReal (M_a x)) p)| ≤
      2 * (2 : ℝ) ^ (-r_ext) := by
    rw [abs_mul, abs_signReal, one_mul, abs_mul, abs_of_pos hXpos]
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hinner) (le_of_lt hXpos)
    have hsimp : (Fintype.card X : ℝ) * (2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹) =
        2 * (2 : ℝ) ^ (-r_ext) := by field_simp [ne_of_gt hXpos]
    linarith
  have hlo := neg_le_of_abs_le habs
  have hhi := le_of_abs_le habs
  exact ⟨by linarith, by linarith⟩

/-- Build a `TruncatedPass` instance from `onePassReach` (`j = 1`, `High = ∅`, `ch = cb = 0`). -/
noncomputable def onePassTruncatedPass {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell_s ell_sigv : ℝ) :
    TruncatedPass T V A X M k_ext r_ext ell_s ell_sigv 0 0 where
  start := B.start
  step i u a b := B.step ⟨0, Nat.zero_lt_one⟩ i u a b
  ch _ _ := 0
  cb _ _ := 0
  j := 1
  hj := le_rfl
  reach i v p := onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt_succ i.isLt) v p
  sigValAll i u x :=
    (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
      condDistX (onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u) x
  high _ _ _ := False
  canTraverse i u a _ :=
    let R := onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u
    l2Norm (condDistX R) < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
      |innerX (fun x => signReal (M a x)) (condDistX R)| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹
  edgeReach i u a b p :=
    let R := onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u
    R p ∧
      ¬ ((2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ condDistX R p.1) ∧
      p.2 i = a ∧ M a p.1 = b ∧
      l2Norm (condDistX R) < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
      |innerX (fun x => signReal (M a x)) (condDistX R)| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹
  reach_zero _ _ := Iff.rfl
  ch_zero := rfl
  cb_zero := rfl
  reach_disjoint i u₁ u₂ p h1 h2 :=
    onePassReach_disjoint B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt_succ i.isLt) u₁ u₂ p h1 h2
  reach_prefix i u x a₁ a₂ heq :=
    onePassReach_prefix B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u x a₁ a₂ heq
  edgeReach_iff _ _ _ _ _ := Iff.rfl
  reach_succ i v p := by
    simp only [Fin.val_succ, onePassReach]
    constructor
    · rintro ⟨u, hru, hl2, hsig, hbad, hst⟩
      exact ⟨u, p.2 i, M (p.2 i) p.1, ⟨hru, not_le.mpr hsig, rfl, rfl, hl2, hbad⟩, hst⟩
    · rintro ⟨u, a, b, ⟨hru, hsig, rfl, rfl, hl2, hbad⟩, hst⟩
      exact ⟨u, hru, hl2, not_le.mp hsig, hbad, hst⟩
  not_sig_of_canTraverse _ _ _ _ hcan _ := le_of_lt hcan.1
  not_sigValAll_le _ _ _ _ _ _ hx := le_of_lt (not_le.mp hx)
  sigValAll_tail i u _ _ hcan _ := by
    have h := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell_s) (ell_sigv := ell_sigv)
      le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (le_of_lt hcan.1) (fun t => Fin.elim0 t)
    have hcongr : massOf (fun x : X =>
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u) x)
        (condDistX (onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u)) =
      massOf (fun x : X =>
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u) x ∨
        ∃ t : Fin (1 - 1),
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x)
        (condDistX (onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u)) :=
      massOf_congr (fun _ => by simp) _
    have hcast : (fun p => onePassReach B M r_ext ell_s ell_sigv i.castSucc.val
        (Nat.le_of_lt_succ i.castSucc.isLt) u p) =
      onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt i.isLt) u := rfl
    rw [hcast, hcongr]; exact h
  high_card _ _ := by rw [unifProb_false]; positivity
  nonHigh_unbiased i u a b hcan _ hu :=
    (innerX_sign_to_massOf_bounds (sum_condDistX hu) b hcan.2).1
  nonHigh_counters _ _ _ _ _ _ := ⟨rfl, rfl⟩
  high_counters _ _ _ _ _ h _ := False.elim h
  ch_le _ _ _ := by simp
  cb_le _ _ _ := by simp

theorem onePassTruncatedPass_j {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell_s ell_sigv : ℝ) :
    (onePassTruncatedPass B M k_ext r_ext ell_s ell_sigv).j = 1 := by
  rfl

theorem onePassTruncatedPass_reach {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell_s ell_sigv : ℝ)
    (i : Fin (T + 1)) (v : V) :
    (onePassTruncatedPass B M k_ext r_ext ell_s ell_sigv).reach i v =
      onePassReach B M r_ext ell_s ell_sigv i.val (Nat.le_of_lt_succ i.isLt) v := by
  rfl

/-- Helper for `theo_GRT_extractor_general`: significant-state stopping probability bound
`≤ (1/8) * 2^(-ell)` in both the `3 r ≤ r_ext` and `(2 r ≤ r_ext ∧ 16 ≤ ell)` regimes. -/
private theorem onePass_stopSigState_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 1 T V A X) (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r) (hr_ell : 3 * r ≤ ell)
    (hr_rext_or : 3 * r ≤ r_ext ∨ (2 * r ≤ r_ext ∧ 16 ≤ ell))
    (hellext_ge : 4 * ell + 4 ≤ ell_ext)
    (hk_r : 12 * r + 4 ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r) :
    let ell_s := (2 / 3 : ℝ) * ell
    let ell_sigv := 3 * ell + 1
    let TP := onePassTruncatedPass B M k_ext r_ext ell_s ell_sigv
    unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V,
        TP.reach i v p ∧
          (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP.reach i v))) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-ell) := by
  classical
  dsimp only
  set ell_s : ℝ := (2 / 3 : ℝ) * ell with hell_s_def
  set ell_sigv : ℝ := 3 * ell + 1
  set TP := onePassTruncatedPass B M k_ext r_ext ell_s ell_sigv
  let stopSigState : Fin (T + 1) → V → X × (Fin T → A) → Prop := fun i v p =>
    TP.reach i v p ∧ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP.reach i v))
  have hell_ge3 : 3 ≤ ell := by linarith
  have hk : 1 ≤ k_ext / 2 := by linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hTk : (T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2)) ≤ 1 / 64 := by
    calc (T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2))
        ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-(6 * r + 2)) :=
          mul_le_mul hT (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-5 * r - 2) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 64 := by norm_num
  have hunion : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p) ≤
      ∑ i : Fin (T + 1), ∑ v : V, unifProb (stopSigState i v) := by
    calc unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p)
        = unifProb (fun p => ∃ iv ∈ (Finset.univ : Finset (Fin (T + 1) × V)),
            stopSigState iv.1 iv.2 p) := unifProb_congr fun _ => by simp
      _ ≤ ∑ iv : Fin (T + 1) × V, unifProb (stopSigState iv.1 iv.2) :=
          unifProb_exists_le Finset.univ _
      _ = ∑ i : Fin (T + 1), ∑ v : V, unifProb (stopSigState i v) := Fintype.sum_prod_type _
  have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  rcases hr_rext_or with hr_rext | ⟨h2r_rext, hell_ge16⟩
  · set δ : ℝ := (2 : ℝ) ^ (-3 * r)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
    have hδ_le8 : δ ≤ 1 / 8 := by
      calc δ ≤ (2 : ℝ) ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 8 := by norm_num
    have hδ_le : δ ≤ 1 / 4 := by linarith
    have hCinv : 1 ≤ (1 - (9 / 4 : ℝ) * δ) * (1 + 4 * δ) := by nlinarith
    have hCce_nh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ (3 : ℝ)⁻¹ := by linarith
    have hCce_h : (1 / 2 : ℝ) * (1 - δ / 4) ≥ (3 : ℝ)⁻¹ := by linarith
    have hge1 : 1 ≤ (3 : ℝ) * (2 : ℝ) ^ (ell_s + 0) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (ell_s + 0) := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    have hr_ext_le : (2 : ℝ) ^ (-r_ext) ≤ δ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsigv : (TP.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
        (2 : ℝ) ^ (-(0 : ℝ) - 1) * (δ / 4) := by
      have h1 : (TP.j : ℝ) = 1 := by simp [TP, onePassTruncatedPass]
      rw [h1, one_mul]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hrhs : (2 : ℝ) ^ (-(0 : ℝ) - 1) * (δ / 4) = (2 : ℝ) ^ (-3 * r - 3) := by
        simp only [δ]
        rw [h4, div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [hrhs]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hell_ext : (3 : ℝ) ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + 0) ≤ (2 : ℝ) ^ ell_ext := by
      calc (3 : ℝ) ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + 0)
          ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (ell_s + ell_sigv + 0) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (ell_s + ell_sigv + 4) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ell_ext := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hTδ : (T : ℝ) * δ ≤ 1 / 4 := by
      calc (T : ℝ) * δ
          ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-3 * r) :=
            mul_le_mul_of_nonneg_right hT (le_of_lt hδ_pos)
        _ = (2 : ℝ) ^ (-2 * r) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 4 := by norm_num
    have hCM : (T : ℝ) * ((4 + 1) * δ + 2 * (2 : ℝ) ^ (-(k_ext / 2))) ≤ 2 * Real.log 2 := by
      have h1 : (T : ℝ) * ((4 + 1) * δ + 2 * (2 : ℝ) ^ (-(k_ext / 2))) =
          5 * ((T : ℝ) * δ) + 2 * ((T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2))) := by ring
      rw [h1]; linarith
    have hterm : ∀ i : Fin (T + 1), ∀ v : V,
        unifProb (stopSigState i v) ≤
          ((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (2 - 2 * ell_s)) := by
      intro i v
      by_cases hs :
          (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP.reach i v))
      · have hle : unifProb (stopSigState i v) ≤ unifProb (TP.reach i v) :=
          unifProb_mono fun _ h => h.1
        have hcore := TP.lemma_sig_state_core hM hk hδ_pos hδ_le le_rfl hCinv (by norm_num)
          hCce_nh hCce_h (by norm_num) hge1 hr_ext_le hsigv hell_ext hCM i v hs
        simpa using hle.trans hcore
      · have h0 : unifProb (stopSigState i v) = 0 := by
          rw [unifProb_eq_zero_iff]; intro _ h; exact hs h.2
        rw [h0]; positivity
    calc unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p)
        ≤ ∑ i : Fin (T + 1), ∑ v : V,
            ((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (2 - 2 * ell_s)) :=
          hunion.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => hterm i v)
      _ = ((T : ℝ) + 1) * ((Fintype.card V : ℝ) *
            (((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (2 - 2 * ell_s)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (2 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) *
            ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ ((k_ext / 2) * (2 - 2 * ell_s)))) :=
          mul_le_mul hT1_le
            (mul_le_mul hcardV
              (mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _))
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * r + 2 + (1 / 8 : ℝ) * k_ext * ell +
            (k_ext / 2) * (2 - 2 * ell_s)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-ell - 3) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hexp_eq : 2 * r + 2 + (1 / 8 : ℝ) * k_ext * ell +
              (k_ext / 2) * (2 - 2 * ell_s) =
              2 * r + 2 + k_ext * (1 - (13 / 24 : ℝ) * ell) := by rw [hell_s_def]; ring
          rw [hexp_eq]
          have hneg : 1 - (13 / 24 : ℝ) * ell ≤ -(5 / 24 : ℝ) * ell := by linarith
          have hmul : k_ext * (1 - (13 / 24 : ℝ) * ell) ≤ 16 * (-(5 / 24 : ℝ) * ell) := by
            nlinarith
          linarith
      _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  · set δ : ℝ := (2 : ℝ) ^ (-2 * r)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
    have hδ_le : δ ≤ 1 / 4 := by
      calc δ ≤ (2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 4 := by norm_num
    have hCinv : 1 ≤ (1 - (9 / 4 : ℝ) * δ) * (1 + 6 * δ) := by nlinarith
    have hCce_nh : (1 / 2 : ℝ) * (1 - (9 / 4 : ℝ) * δ) ≥ (5 : ℝ)⁻¹ := by linarith
    have hCce_h : (1 / 2 : ℝ) * (1 - δ / 4) ≥ (5 : ℝ)⁻¹ := by linarith
    have hge1 : 1 ≤ (5 : ℝ) * (2 : ℝ) ^ (ell_s + 0) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (ell_s + 0) := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    have hr_ext_le : (2 : ℝ) ^ (-r_ext) ≤ δ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsigv : (TP.j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) ≤
        (2 : ℝ) ^ (-(0 : ℝ) - 1) * (δ / 4) := by
      have h1 : (TP.j : ℝ) = 1 := by simp [TP, onePassTruncatedPass]
      rw [h1, one_mul]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hrhs : (2 : ℝ) ^ (-(0 : ℝ) - 1) * (δ / 4) = (2 : ℝ) ^ (-2 * r - 3) := by
        simp only [δ]
        rw [h4, div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [hrhs]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hell_ext : (5 : ℝ) ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + 0) ≤ (2 : ℝ) ^ ell_ext := by
      calc (5 : ℝ) ^ 2 * (2 : ℝ) ^ (ell_s + ell_sigv + 0)
          ≤ (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ (ell_s + ell_sigv + 0) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (ell_s + ell_sigv + 5) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ell_ext := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hTδ : (T : ℝ) * δ ≤ 1 / 2 := by
      calc (T : ℝ) * δ
          ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-2 * r) :=
            mul_le_mul_of_nonneg_right hT (le_of_lt hδ_pos)
        _ = (2 : ℝ) ^ (-r) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hCM : (T : ℝ) * ((6 + 1) * δ + 2 * (2 : ℝ) ^ (-(k_ext / 2))) ≤ 6 * Real.log 2 := by
      have h1 : (T : ℝ) * ((6 + 1) * δ + 2 * (2 : ℝ) ^ (-(k_ext / 2))) =
          7 * ((T : ℝ) * δ) + 2 * ((T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2))) := by ring
      rw [h1]; linarith
    have hterm : ∀ i : Fin (T + 1), ∀ v : V,
        unifProb (stopSigState i v) ≤
          ((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (6 - 2 * ell_s)) := by
      intro i v
      by_cases hs :
          (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP.reach i v))
      · have hle : unifProb (stopSigState i v) ≤ unifProb (TP.reach i v) :=
          unifProb_mono fun _ h => h.1
        have hcore := TP.lemma_sig_state_core hM hk hδ_pos hδ_le le_rfl hCinv (by norm_num)
          hCce_nh hCce_h (by norm_num) hge1 hr_ext_le hsigv hell_ext hCM i v hs
        simpa using hle.trans hcore
      · have h0 : unifProb (stopSigState i v) = 0 := by
          rw [unifProb_eq_zero_iff]; intro _ h; exact hs h.2
        rw [h0]; positivity
    calc unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p)
        ≤ ∑ i : Fin (T + 1), ∑ v : V,
            ((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (6 - 2 * ell_s)) :=
          hunion.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => hterm i v)
      _ = ((T : ℝ) + 1) * ((Fintype.card V : ℝ) *
            (((T : ℝ) + 1) * (2 : ℝ) ^ ((k_ext / 2) * (6 - 2 * ell_s)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (2 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) *
            ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ ((k_ext / 2) * (6 - 2 * ell_s)))) :=
          mul_le_mul hT1_le
            (mul_le_mul hcardV
              (mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _))
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * r + 2 + (1 / 8 : ℝ) * k_ext * ell +
            (k_ext / 2) * (6 - 2 * ell_s)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-ell - 3) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hexp_eq : 2 * r + 2 + (1 / 8 : ℝ) * k_ext * ell +
              (k_ext / 2) * (6 - 2 * ell_s) =
              2 * r + 2 + k_ext * (3 - (13 / 24 : ℝ) * ell) := by rw [hell_s_def]; ring
          rw [hexp_eq]
          have hneg : 3 - (13 / 24 : ℝ) * ell ≤ -(1 / 3 : ℝ) * ell := by linarith
          have hmul : k_ext * (3 - (13 / 24 : ℝ) * ell) ≤ 16 * (-(1 / 3 : ℝ) * ell) := by
            nlinarith
          linarith
      _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Parameter-flexible version of `theo_GRT_extractor` (`setup.tex`, Theorem 4), supporting
both the standard `3 r ≤ r_ext` regime and the two-pass transfer regime (`2 r ≤ r_ext`,
`16 ≤ ell`, `ell + r + 2 ≤ k_ext`). -/
theorem theo_GRT_extractor_general {T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hell_pos : 1 ≤ ell)
    (hellext_ge : 4 * ell + 4 ≤ ell_ext)
    (hr_rext_or : 3 * r ≤ r_ext ∨ (2 * r ≤ r_ext ∧ 16 ≤ ell))
    (hr_ell : 3 * r ≤ ell)
    (hk_ext : max (ell + r + 2) (max (12 * r + 4) 16) ≤ k_ext)
    (B : LearningBP 1 T V A X)
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r) :
    ∃ G : X × (Fin T → A) → Prop,
      unifProb (fun p => ¬ G p) ≤ (2 : ℝ) ^ (-ell) ∧
      ∀ v : V,
        0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
        l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ ∧
        linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (3 * ell + 4) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  by_cases hT1 : T ≤ 1
  · rcases exists_goodEvent_of_T_le_one B M hell_pos hT1 with ⟨G, hG, hflat⟩
    refine ⟨G, hG, fun v hv => ?_⟩
    rcases hflat v hv with ⟨hl2, hlinf⟩
    have hXnn : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine ⟨hl2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hXnn),
      hlinf.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hXnn)⟩
  · have hTge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
    have hr_ge1 : 1 ≤ r := by
      by_contra hlt
      have h1 : (2 : ℝ) ^ r < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (not_le.mp hlt)
      rw [Real.rpow_one] at h1
      linarith
    have hell_ge3 : 3 ≤ ell := by linarith
    have hk_bad : ell + r + 2 ≤ k_ext := (le_max_left _ _).trans hk_ext
    have hk_r : 12 * r + 4 ≤ k_ext :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hk_ext
    let _ : Fintype V := Fintype.ofFinite V
    have hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) := by
      rwa [Nat.card_eq_fintype_card] at hwidth
    set ell_s : ℝ := (2 / 3 : ℝ) * ell with hell_s_def
    set ell_sigv : ℝ := 3 * ell + 1 with hell_sigv_def
    set TP := onePassTruncatedPass B M k_ext r_ext ell_s ell_sigv
    let G : X × (Fin T → A) → Prop := fun p =>
      ∃ v : V,
        let R := TP.reach ⟨T, Nat.lt_succ_self T⟩ v
        R p ∧
        l2Norm (condDistX R) < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
        condDistX R p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹
    let stopSigState : Fin (T + 1) → V → X × (Fin T → A) → Prop := fun i v p =>
      TP.reach i v p ∧ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP.reach i v))
    let stopSigVal : Fin (T + 1) → V → X × (Fin T → A) → Prop := fun i v p =>
      TP.reach i v p ∧
      l2Norm (condDistX (TP.reach i v)) < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
      (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ condDistX (TP.reach i v) p.1
    let stopBadEdge : Fin T → V → X × (Fin T → A) → Prop := fun i v p =>
      TP.reach i.castSucc v p ∧
      l2Norm (condDistX (TP.reach i.castSucc v)) < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ∧
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M (p.2 i) x)) (condDistX (TP.reach i.castSucc v))|
    have hcover : ∀ p : X × (Fin T → A), ¬ G p →
        (∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p) ∨
        (∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p) ∨
        (∃ i : Fin T, ∃ v : V, stopBadEdge i v p) := by
      intro p hnotG
      have hreach_or : ∀ (k : ℕ) (hk : k ≤ T),
          (∃ v : V, TP.reach ⟨k, Nat.lt_succ_of_le hk⟩ v p) ∨
          (∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p) ∨
          (∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p) ∨
          (∃ i : Fin T, ∃ v : V, stopBadEdge i v p) := by
        intro k
        induction k with
        | zero => intro _; exact Or.inl ⟨B.start, rfl⟩
        | succ k ih =>
          intro hk
          rcases ih (Nat.le_of_succ_le hk) with ⟨u, hru⟩ | hstop
          · by_cases hsig : (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤
                l2Norm (condDistX (TP.reach ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ u))
            · exact Or.inr (Or.inl ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, u, hru, hsig⟩)
            · push Not at hsig
              by_cases hval : (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                  condDistX (TP.reach ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ u) p.1
              · exact Or.inr (Or.inr (Or.inl
                  ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, u, hru, hsig, hval⟩))
              · push Not at hval
                by_cases hbad : 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                    |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x))
                      (condDistX (TP.reach ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ u))|
                · exact Or.inr (Or.inr (Or.inr ⟨⟨k, hk⟩, u, hru, hsig, hbad⟩))
                · push Not at hbad
                  exact Or.inl ⟨B.step ⟨0, Nat.zero_lt_one⟩ ⟨k, hk⟩ u (p.2 ⟨k, hk⟩)
                    (M (p.2 ⟨k, hk⟩) p.1), ⟨u, hru, hsig, hval, hbad, rfl⟩⟩
          · exact Or.inr hstop
      rcases hreach_or T le_rfl with ⟨v, hrv⟩ | hstop
      · by_cases hsig : (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ ≤
            l2Norm (condDistX (TP.reach ⟨T, Nat.lt_succ_self T⟩ v))
        · exact Or.inl ⟨⟨T, Nat.lt_succ_self T⟩, v, hrv, hsig⟩
        · push Not at hsig
          by_cases hval : (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (TP.reach ⟨T, Nat.lt_succ_self T⟩ v) p.1
          · exact Or.inr (Or.inl ⟨⟨T, Nat.lt_succ_self T⟩, v, hrv, hsig, hval⟩)
          · push Not at hval
            exact absurd ⟨v, hrv, hsig, hval⟩ hnotG
      · exact hstop
    -- Bound 1: Significant-state stopping probability `≤ (1/8) * 2^(-ell)`.
    have hprob_sigState :
        unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p) ≤
          (1 / 8 : ℝ) * (2 : ℝ) ^ (-ell) :=
      onePass_stopSigState_le B M hM hr_ge1 hr_ell hr_rext_or hellext_ge hk_r hcardV hT
    -- Bound 2: Significant-value stopping probability `≤ (1/2) * 2^(-ell)`.
    have hprob_sigVal :
        unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-ell) := by
      have hunion : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p) ≤
          ∑ i : Fin (T + 1), ∑ v : V, unifProb (stopSigVal i v) := by
        calc unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p)
            = unifProb (fun p => ∃ iv ∈ (Finset.univ : Finset (Fin (T + 1) × V)),
                stopSigVal iv.1 iv.2 p) := unifProb_congr fun _ => by simp
          _ ≤ ∑ iv : Fin (T + 1) × V, unifProb (stopSigVal iv.1 iv.2) :=
              unifProb_exists_le Finset.univ _
          _ = ∑ i : Fin (T + 1), ∑ v : V, unifProb (stopSigVal i v) := Fintype.sum_prod_type _
      have hper_layer : ∀ i : Fin (T + 1),
          ∑ v : V, unifProb (stopSigVal i v) ≤ (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
        intro i
        have hper_v : ∀ v : V,
            unifProb (stopSigVal i v) ≤
              unifProb (TP.reach i v) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
          intro v
          by_cases hl2 :
              l2Norm (condDistX (TP.reach i v)) < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹
          · have heq : unifProb (stopSigVal i v) =
                unifProb (fun p => TP.reach i v p ∧
                  (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ condDistX (TP.reach i v) p.1) :=
              unifProb_congr fun p => by simp [stopSigVal, hl2]
            rw [heq, unifProb_and_of_X_pred_massOf (TP.reach i v)
              (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ condDistX (TP.reach i v) x)]
            refine mul_le_mul_of_nonneg_left ?_ (unifProb_nonneg _)
            have htail := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell_s)
              (ell_sigv := ell_sigv) le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t)
              (fun t => Fin.elim0 t) (le_of_lt hl2) (fun t => Fin.elim0 t)
            have hc : massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (TP.reach i v) x) (condDistX (TP.reach i v)) =
              massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (TP.reach i v) x ∨
                ∃ t : Fin (1 - 1),
                  (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x)
                (condDistX (TP.reach i v)) := massOf_congr (fun _ => by simp) _
            rw [hc]
            simpa only [Nat.cast_one, one_mul] using htail
          · have h0 : unifProb (stopSigVal i v) = 0 := by
              rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
            rw [h0]
            exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        have hsum_reach : ∑ v : V, unifProb (TP.reach i v) ≤ 1 := by
          rw [← unifProb_sum_disjoint Finset.univ _
            (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ => hne (TP.reach_disjoint i u₁ u₂ p h1 h2))]
          exact unifProb_le_one _
        calc ∑ v : V, unifProb (stopSigVal i v)
            ≤ ∑ v : V, unifProb (TP.reach i v) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) :=
              Finset.sum_le_sum fun v _ => hper_v v
          _ = (∑ v : V, unifProb (TP.reach i v)) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (2 : ℝ) ^ (2 * ell_s - ell_sigv) :=
              mul_le_mul_of_nonneg_right hsum_reach (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (2 * ell_s - ell_sigv) := one_mul _
      have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) (by linarith)
        linarith
      calc unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p)
          ≤ ∑ _i : Fin (T + 1), (2 : ℝ) ^ (2 * ell_s - ell_sigv) :=
            hunion.trans (Finset.sum_le_sum fun i _ => hper_layer i)
        _ = ((T : ℝ) + 1) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
            simp [Nat.cast_add, Nat.cast_one]
        _ ≤ (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) :=
            mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (r + 1 + 2 * ell_s - ell_sigv) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-ell - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-ell) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    -- Bound 3: Bad-edge stopping probability `≤ (1/4) * 2^(-ell)`.
    have hprob_badEdge :
        unifProb (fun p => ∃ i : Fin T, ∃ v : V, stopBadEdge i v p) ≤
          (1 / 4 : ℝ) * (2 : ℝ) ^ (-ell) := by
      have hunion : unifProb (fun p => ∃ i : Fin T, ∃ v : V, stopBadEdge i v p) ≤
          ∑ i : Fin T, ∑ v : V, unifProb (stopBadEdge i v) := by
        calc unifProb (fun p => ∃ i : Fin T, ∃ v : V, stopBadEdge i v p)
            = unifProb (fun p => ∃ iv ∈ (Finset.univ : Finset (Fin T × V)),
                stopBadEdge iv.1 iv.2 p) := unifProb_congr fun _ => by simp
          _ ≤ ∑ iv : Fin T × V, unifProb (stopBadEdge iv.1 iv.2) :=
              unifProb_exists_le Finset.univ _
          _ = ∑ i : Fin T, ∑ v : V, unifProb (stopBadEdge i v) := Fintype.sum_prod_type _
      have hper_layer : ∀ i : Fin T, ∑ v : V, unifProb (stopBadEdge i v) ≤ (2 : ℝ) ^ (-k_ext) := by
        intro i
        have hper_v : ∀ v : V, unifProb (stopBadEdge i v) ≤
            unifProb (TP.reach i.castSucc v) * (2 : ℝ) ^ (-k_ext) := by
          intro v
          by_cases hv : 0 < unifProb (TP.reach i.castSucc v)
          · by_cases hl2 : l2Norm (condDistX (TP.reach i.castSucc v)) <
                (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹
            · set Pv := condDistX (TP.reach i.castSucc v)
              let badA : A → Prop := fun a =>
                2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                  |innerX (fun x => signReal (M a x)) Pv|
              have hbadA : unifProb badA ≤ (2 : ℝ) ^ (-k_ext) := by
                have hl1_eq : l1Norm Pv = (Fintype.card X : ℝ)⁻¹ := l1Norm_condDistX hv
                have hl1_pos : 0 < l1Norm Pv := by
                  rw [hl1_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
                have hl2_ext : l2Norm Pv ≤ (2 : ℝ) ^ ell_ext * l1Norm Pv := by
                  rw [hl1_eq]
                  exact (le_of_lt hl2).trans (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                    (inv_nonneg.mpr (Nat.cast_nonneg _)))
                refine (unifProb_mono fun a ha => ?_).trans
                  (hM.apply Pv (condDistX_nonneg _) hl1_pos hl2_ext)
                rw [hl1_eq]
                dsimp only [badA] at ha
                have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by positivity
                linarith
              have hfactor : unifProb (stopBadEdge i v) =
                  unifProb (TP.reach i.castSucc v) * unifProb badA := by
                have hsum_a : unifProb (stopBadEdge i v) =
                    ∑ a ∈ Finset.univ.filter badA,
                      unifProb (fun p : X × (Fin T → A) =>
                        TP.reach i.castSucc v p ∧ p.2 i = a) := by
                  rw [← unifProb_sum_disjoint]
                  · refine unifProb_congr fun p => ?_
                    simp only [stopBadEdge, Finset.mem_filter, Finset.mem_univ, true_and, badA]
                    constructor
                    · rintro ⟨hr, _, hb⟩; exact ⟨p.2 i, hb, hr, rfl⟩
                    · rintro ⟨a, hb, hr, rfl⟩; exact ⟨hr, hl2, hb⟩
                  · intro a₁ _ a₂ _ hne p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
                    exact hne (h1.symm.trans h2)
                rw [hsum_a]
                have hper_a : ∀ a : A,
                    unifProb (fun p : X × (Fin T → A) => TP.reach i.castSucc v p ∧ p.2 i = a) =
                      (Fintype.card A : ℝ)⁻¹ * unifProb (TP.reach i.castSucc v) := by
                  intro a
                  have h := unifProb_prefix_and_coord i (TP.reach i.castSucc v)
                    (TP.reach_prefix i v) (fun _ => True) a
                  simpa using h
                simp_rw [hper_a, Finset.sum_const, nsmul_eq_mul, unifProb_eq_card_div,
                  div_eq_mul_inv]
                ring
              rw [hfactor]
              exact mul_le_mul_of_nonneg_left hbadA (le_of_lt hv)
            · have h0 : unifProb (stopBadEdge i v) = 0 := by
                rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
              rw [h0]
              exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
          · have h0 : unifProb (stopBadEdge i v) = 0 :=
              le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hv)) (unifProb_nonneg _)
            rw [h0]
            exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        have hsum_reach : ∑ v : V, unifProb (TP.reach i.castSucc v) ≤ 1 := by
          rw [← unifProb_sum_disjoint Finset.univ _
            (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ => hne (TP.reach_disjoint i.castSucc u₁ u₂ p h1 h2))]
          exact unifProb_le_one _
        calc ∑ v : V, unifProb (stopBadEdge i v)
            ≤ ∑ v : V, unifProb (TP.reach i.castSucc v) * (2 : ℝ) ^ (-k_ext) :=
              Finset.sum_le_sum fun v _ => hper_v v
          _ = (∑ v : V, unifProb (TP.reach i.castSucc v)) * (2 : ℝ) ^ (-k_ext) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (2 : ℝ) ^ (-k_ext) :=
              mul_le_mul_of_nonneg_right hsum_reach (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-k_ext) := one_mul _
      calc unifProb (fun p => ∃ i : Fin T, ∃ v : V, stopBadEdge i v p)
          ≤ ∑ _i : Fin T, (2 : ℝ) ^ (-k_ext) :=
            hunion.trans (Finset.sum_le_sum fun i _ => hper_layer i)
        _ = (T : ℝ) * (2 : ℝ) ^ (-k_ext) := by simp
        _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-k_ext) :=
            mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (r - k_ext) := by rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
        _ ≤ (2 : ℝ) ^ (-ell - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-ell) := by
            rw [Real.rpow_sub (by norm_num)]; norm_num; ring
    refine ⟨G, ?_, ?_⟩
    · have hnotG_le : unifProb (fun p => ¬ G p) ≤
          unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p) +
          unifProb (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p) +
          unifProb (fun p => ∃ i : Fin T, ∃ v : V, stopBadEdge i v p) := by
        have h1 := unifProb_mono hcover
        have h2 := unifProb_or_le
          (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigState i v p)
          (fun p => (∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p) ∨
            (∃ i : Fin T, ∃ v : V, stopBadEdge i v p))
        have h3 := unifProb_or_le
          (fun p => ∃ i : Fin (T + 1), ∃ v : V, stopSigVal i v p)
          (fun p => ∃ i : Fin T, ∃ v : V, stopBadEdge i v p)
        linarith
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-ell) := Real.rpow_pos_of_pos (by norm_num) _
      linarith
    · intro v hv
      set Rv : X × (Fin T → A) → Prop := TP.reach ⟨T, Nat.lt_succ_self T⟩ v
      set Pv : X → ℝ := condDistX Rv
      have hPv_l2 : l2Norm Pv < (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ := by
        rcases (unifProb_pos_iff _).mp hv with ⟨p, hfv, w, hrw, hl2w, _⟩
        have hwv : w = v := by
          have h1 := onePassReach_eq_runPassPrefix B M r_ext ell_s ell_sigv T le_rfl w p hrw
          rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_zero,
            LearningBP.runPass_eq_runPassPrefix] at hfv
          exact h1.symm.trans hfv
        subst hwv; exact hl2w
      have hev_iff : ∀ p : X × (Fin T → A),
          (B.finalVertex M p.1 p.2 = v ∧ G p) ↔
            Rv p ∧ Pv p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ := by
        intro p
        constructor
        · rintro ⟨hfv, w, hrw, _, hvalw⟩
          have hwv : w = v := by
            have h1 := onePassReach_eq_runPassPrefix B M r_ext ell_s ell_sigv T le_rfl w p hrw
            rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_zero,
              LearningBP.runPass_eq_runPassPrefix] at hfv
            exact h1.symm.trans hfv
          subst hwv; exact ⟨hrw, hvalw⟩
        · rintro ⟨hrv, hvalv⟩
          have hfv : B.finalVertex M p.1 p.2 = v := by
            rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_zero,
              LearningBP.runPass_eq_runPassPrefix]
            exact onePassReach_eq_runPassPrefix B M r_ext ell_s ell_sigv T le_rfl v p hrv
          exact ⟨hfv, v, hrv, hPv_l2, hvalv⟩
      have hRv_pos : 0 < unifProb Rv := by
        rcases (unifProb_pos_iff _).mp hv with ⟨p, hp⟩
        exact (unifProb_pos_iff _).mpr ⟨p, ((hev_iff p).mp hp).1⟩
      set keep : X → Prop := fun x => Pv x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹
      have hdrop : massOf (fun x => ¬ keep x) Pv ≤ 1 / 2 := by
        have htail := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell_s)
          (ell_sigv := ell_sigv) le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t)
          (fun t => Fin.elim0 t) (le_of_lt hPv_l2) (fun t => Fin.elim0 t)
        have hcongr : massOf (fun x => ¬ keep x) Pv =
            massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Pv x ∨
              ∃ t : Fin (1 - 1),
                (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x) Pv :=
          massOf_congr (fun x => by simp [keep, not_lt]) Pv
        rw [hcongr]
        calc massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Pv x ∨
                ∃ t : Fin (1 - 1),
                  (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x) Pv
            ≤ (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by simpa only [Nat.cast_one, one_mul] using htail
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have hkeep_sum : (1 / 2 : ℝ) ≤ massOf keep Pv := by
        have htot := massOf_add_compl keep Pv
        rw [sum_condDistX hRv_pos] at htot
        linarith
      have hEv_prob : (1 / 2 : ℝ) * unifProb Rv ≤
          unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) := by
        rw [unifProb_congr hev_iff, unifProb_and_of_X_pred_massOf Rv keep]
        nlinarith [le_of_lt hRv_pos]
      have hpt_le : ∀ x : X,
          condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) x ≤
            if keep x then 2 * Pv x else 0 := by
        intro x
        by_cases hkx : keep x
        · simp only [hkx, ↓reduceIte]
          rw [condDistX_eq_div_unifProb]
          have hnum : unifProb (fun p : X × (Fin T → A) =>
              p.1 = x ∧ (B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
              unifProb (fun p : X × (Fin T → A) => p.1 = x ∧ Rv p) :=
            unifProb_mono fun p ⟨h1, h2⟩ => ⟨h1, ((hev_iff p).mp h2).1⟩
          calc unifProb (fun p : X × (Fin T → A) =>
                  p.1 = x ∧ (B.finalVertex M p.1 p.2 = v ∧ G p)) /
                unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)
              ≤ unifProb (fun p : X × (Fin T → A) => p.1 = x ∧ Rv p) /
                  ((1 / 2 : ℝ) * unifProb Rv) :=
                div_le_div₀ (unifProb_nonneg _) hnum (by positivity) hEv_prob
            _ = 2 * Pv x := by
                rw [show Pv x = unifProb (fun p : X × (Fin T → A) => p.1 = x ∧ Rv p) / unifProb Rv
                  from condDistX_eq_div_unifProb Rv x]
                field_simp [ne_of_gt hRv_pos]
        · simp only [hkx, ↓reduceIte]
          have h0 : unifProb (fun p : X × (Fin T → A) =>
              p.1 = x ∧ (B.finalVertex M p.1 p.2 = v ∧ G p)) = 0 := by
            rw [unifProb_eq_zero_iff]
            rintro p ⟨hp1, hp2⟩
            have h := ((hev_iff p).mp hp2).2
            rw [hp1] at h
            exact hkx h
          rw [condDistX_eq_div_unifProb, h0, zero_div]
      constructor
      · calc l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p))
            ≤ l2Norm (fun x => 2 * Pv x) := by
              refine l2Norm_mono (condDistX_nonneg _) fun x => (hpt_le x).trans ?_
              split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (condDistX_nonneg _ _)]
          _ = 2 * l2Norm Pv := l2Norm_const_mul (by norm_num) Pv
          _ ≤ 2 * ((2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹) := by linarith
          _ = (2 : ℝ) ^ (ell_s + 1) * (Fintype.card X : ℝ)⁻¹ := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
          _ ≤ (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                (inv_nonneg.mpr (Nat.cast_nonneg _))
      · rw [linfNorm_le_iff]
        intro x
        rw [abs_of_nonneg (condDistX_nonneg _ _)]
        refine (hpt_le x).trans ?_
        by_cases hkx : keep x
        · simp only [hkx, ↓reduceIte]
          calc 2 * Pv x
              ≤ 2 * ((2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) := by linarith [hkx]
            _ = (2 : ℝ) ^ (ell_sigv + 1) * (Fintype.card X : ℝ)⁻¹ := by
                rw [show (2 : ℝ) ^ (ell_sigv + 1) = (2 : ℝ) ^ ell_sigv * 2 from
                  Real.rpow_add_one (by norm_num) ell_sigv]; ring
            _ ≤ (2 : ℝ) ^ (3 * ell + 4) * (Fintype.card X : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (inv_nonneg.mpr (Nat.cast_nonneg _))
        · simp only [hkx, ↓reduceIte]; positivity

/-- **Theorem 4 (`setup.tex:129-151`, `theo:GRT-extractor`, Main Theorem of Garg–Raz–Tal)**:
Unconditional proof under standard Lean axioms that any one-pass branching program of width at
most `2^((1/8) k_ext ℓ)` and length `T ≤ 2^r` for a `(k_ext, ℓ_ext, r_ext)`-`L₂`-extractor admits
a good event `G` failing with probability at most `2^(-ℓ)` such that every reachable final vertex
conditioned on `G` has `‖ℙ‖₂ ≤ 2^(ℓ + 1) · |X|⁻¹` and `‖ℙ‖_∞ ≤ 2^(3ℓ + 4) · |X|⁻¹`. -/
theorem theo_GRT_extractor {T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hell_pos : 1 ≤ ell)
    (h4ell : 4 * ell ≤ min k_ext ell_ext - 4)
    (hr : r ≤ (1 / 3 : ℝ) * min r_ext (min k_ext ell))
    (B : LearningBP 1 T V A X)
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r) :
    ∃ G : X × (Fin T → A) → Prop,
      unifProb (fun p => ¬ G p) ≤ (2 : ℝ) ^ (-ell) ∧
      ∀ v : V,
        0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
        l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ ∧
        linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (3 * ell + 4) * (Fintype.card X : ℝ)⁻¹ := by
  by_cases hT1 : T ≤ 1
  · rcases exists_goodEvent_of_T_le_one B M hell_pos hT1 with ⟨G, hG, hflat⟩
    refine ⟨G, hG, fun v hv => ?_⟩
    rcases hflat v hv with ⟨hl2, hlinf⟩
    have hXnn : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine ⟨hl2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hXnn),
      hlinf.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hXnn)⟩
  · have hTge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
    have hr_ge1 : 1 ≤ r := by
      by_contra hlt
      push Not at hlt
      have hpow : (2 : ℝ) ^ r < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      rw [Real.rpow_one] at hpow
      linarith
    have hr_rext : 3 * r ≤ r_ext := by
      have : r ≤ (1 / 3 : ℝ) * r_ext :=
        hr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      linarith
    have hr_ell : 3 * r ≤ ell := by
      have : r ≤ (1 / 3 : ℝ) * ell :=
        hr.trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
      linarith
    have hk_ge : 4 * ell + 4 ≤ k_ext := by
      have := h4ell.trans (sub_le_sub_right (min_le_left _ _) 4)
      linarith
    have hellext_ge : 4 * ell + 4 ≤ ell_ext := by
      have := h4ell.trans (sub_le_sub_right (min_le_right _ _) 4)
      linarith
    exact theo_GRT_extractor_general M hM hell_pos hellext_ge (Or.inl hr_rext) hr_ell
      (max_le (by linarith) (max_le (by linarith) (by linarith))) B hwidth hT

end Papers.arxiv_2310_08070
