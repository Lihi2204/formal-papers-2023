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

public import Papers.arxiv_2310_08070.MultiPassCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Non-Transfer Stopping Bounds (`arXiv:2310.08070`)

This module proves the four stopping-rule probability bounds of Section 5.4
(`multi-pass-analysis.tex`) that do not require the multi-pass transfer lemma:
pass-`0` stopping, pass-`(j + 1)` high-probability edge counter (`ch`) overflow, bad non-high
edge stops, and significant-state stops.

## Main results

- `card_mpState_le_eighth`: uniform `2^((1/8) · k_ext · ℓ)` bound on `|MPState ... j|` for `j < q`.
- `mp_stopPass0_le`: pass-`0` stopping probability bound (`≤ (3 / 64) · 2^(-20 ℓ)`).
- `mp_stopChOv_le`: pass-`(j + 1)` high-probability counter overflow
  (`≤ (1 / 64) · 2^(-20 ℓ - j - 1)`).
- `mp_stopBad_le`: pass-`(j + 1)` bad non-high edge stop (`≤ (1 / 64) · 2^(-20 ℓ - j - 1)`).
- `mp_stopSigState_le`: pass-`(j + 1)` significant-state stop (`≤ (1 / 64) · 2^(-20 ℓ - j - 1)`).
-/

namespace Papers.arxiv_2310_08070

public section

/-- Uniform `2^((1/8) * k_ext * ell)` upper bound on `|MPState ... j|` for any `j < q` (`q ≥ 2`). -/
theorem card_mpState_le_eighth {V : Type*} [Fintype V] {k_ext ell : ℝ} {q j : ℕ}
    (hq : 2 ≤ q) (hjq : j < q) (hell : 15 ≤ ell)
    (hk : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q)))) :
    (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) j) : ℝ) ≤
      (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) := by
  have h1 := MPState.card_mpState_le hq hjq hell hk hcardV
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hk_pos : 0 < k_ext := by
    have : (0 : ℝ) < 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by positivity
    linarith
  have hke : 0 ≤ k_ext * ell := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (4 * q) := by positivity
  have hnat : 3 * j + 2 ≤ 3 * q := by omega
  have h3j : ((3 * j + 2 : ℕ) : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hnat
  have hqpow : 7 * (q : ℝ) ≤ 2 * (q : ℝ) ^ (4 * q) := by
    have hnat2 : 7 * q ≤ 2 * q ^ (4 * q) := by
      have hge1 : 4 * q ≤ q ^ (4 * q) := by
        have hq2 : 8 ≤ q ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
        have hq4 : q ^ 4 ≤ q ^ (4 * q) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 4 * q ≤ q ^ 4 := by
          calc 4 * q ≤ 8 * q := by omega
            _ ≤ q ^ 3 * q := Nat.mul_le_mul_right q hq2
            _ = q ^ 4 := by ring
        exact h1.trans hq4
      omega
    exact_mod_cast hnat2
  have hcomb : ((3 * j + 2 : ℕ) : ℝ) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) +
      k_ext * ell / (16 * (q : ℝ) ^ (4 * q)) =
      (2 * ((3 * j + 2 : ℕ) : ℝ) + 1) * (k_ext * ell) / (16 * (q : ℝ) ^ (4 * q)) := by ring
  rw [hcomb, div_le_iff₀ (by positivity)]
  have hcoeff : 2 * ((3 * j + 2 : ℕ) : ℝ) + 1 ≤ 7 * (q : ℝ) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  calc (2 * ((3 * j + 2 : ℕ) : ℝ) + 1) * (k_ext * ell)
      ≤ (7 * (q : ℝ)) * (k_ext * ell) := mul_le_mul_of_nonneg_right hcoeff hke
    _ ≤ (2 * (q : ℝ) ^ (4 * q)) * (k_ext * ell) := mul_le_mul_of_nonneg_right hqpow hke
    _ = (1 / 8 : ℝ) * k_ext * ell * (16 * (q : ℝ) ^ (4 * q)) := by ring

private theorem mp_hundred_tower_ge_million {q : ℕ} (hq : 2 ≤ q) :
    (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
  calc (1000000 : ℝ) = (100 : ℝ) ^ 3 := by norm_num
    _ ≤ (100 : ℝ) ^ (3 ^ (q - 1)) :=
        pow_le_pow_right₀ (by norm_num) (by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega))

private theorem mp_k_ext_lower {q : ℕ} {k_ext ell : ℝ} (hq : 2 ≤ q) (hell : 15 ≤ ell)
    (hk : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext) :
    10 * (q : ℝ) * 1000000 * ell ≤ k_ext ∧ 20000000 * ell ≤ k_ext := by
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := mp_hundred_tower_ge_million hq
  have h1 : 10 * (q : ℝ) * 1000000 * ell ≤ k_ext := by
    calc 10 * (q : ℝ) * 1000000 * ell
        ≤ 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by gcongr
      _ ≤ k_ext := hk
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact ⟨h1, by nlinarith⟩

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]

/-- Bound on pass-`0` stopping probability (significant state, significant value, or bad edge)
for any `q ≥ 2` `BridgedBP`: at most `(3 / 64) · 2^(-20 · ell)`. -/
theorem mp_stopPass0_le [Fintype V] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext)
    (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let h0 : 0 < q := by omega
    let R0 := mpReachFull B M k_ext r_ext ell ell_sigv 0 h0
    let RC0 := mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0
    unifProb (fun p : X × (Fin T → A) =>
      (∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        R0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (RC0 i.val (Nat.le_of_lt_succ i.isLt) u))) ∨
      (∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        R0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        l2Norm (condDistX (RC0 i.val (Nat.le_of_lt_succ i.isLt) u)) <
          (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (RC0 i.val (Nat.le_of_lt_succ i.isLt) u) p.1) ∨
      (∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        R0 i.val (Nat.le_of_lt i.isLt) u p ∧
        l2Norm (condDistX (RC0 i.val (Nat.le_of_lt i.isLt) u)) <
          (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (RC0 i.val (Nat.le_of_lt i.isLt) u))|)) ≤
      (3 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
  classical
  dsimp only
  have h0 : 0 < q := by omega
  have hell_ge15 : 15 ≤ ell := by linarith
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := mp_hundred_tower_ge_million hq
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hk_big : 20000000 * ell ≤ k_ext := (mp_k_ext_lower hq hell_ge15 hk_ext).2
  have hsigv_big : 1000000 * ell ≤ ell_sigv := by nlinarith
  have hellext_big : 20000000 * ell ≤ ell_ext := by nlinarith
  have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  set u₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 := MPState.startZero (B.bridge ⟨0, h0⟩ B.start)
  have hu₀ : u₀.IsLayerZero := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  set TP0 := mpTruncatedPass B.step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
    (by linarith) 0 h0 u₀ hu₀
  have hR0_iff : ∀ (k : ℕ) (hk : k ≤ T) (u : MPState V (mpChCap ell) (mpCbCap ell) 0) p,
      mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 k hk u p ↔
        TP0.reach ⟨k, Nat.lt_succ_of_le hk⟩ u p := by
    intro k hk u p
    rw [mpTruncatedPass_reach, mpReachFull_iff, mpReachFullCore_zero_pass]
    refine and_congr_left fun _ => ?_
    constructor
    · intro hb
      refine ⟨funext fun t => ?_, funext fun t => Fin.elim0 t,
        funext fun t => Fin.elim0 t, funext fun t => Fin.elim0 t⟩
      rw [Fin.eq_zero t]; exact hb.1.symm
    · intro hsh
      exact ⟨(congrFun hsh.1 0).symm, fun t => Fin.elim0 t⟩
  have hcard0 : (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) 0) : ℝ) ≤
      (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) :=
    card_mpState_le_eighth hq h0 hell_ge15 hk_ext hcardV
  have hS0 : mpEllS ell 0 = ell := mpEllS_zero ell
  have hB0 : mpEllBias ell 0 = 0 := mpEllBias_zero ell
  -- Part 1: pass-0 significant state.
  have hb1 : unifProb (fun p => ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
      mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
      (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
          (Nat.le_of_lt_succ i.isLt) u))) ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
    have hunion : unifProb (fun p => ∃ i : Fin (T + 1),
          ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
            (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u))) ≤
        ∑ i : Fin (T + 1), ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
            (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u))) := by
      calc _ = unifProb (fun p =>
            ∃ iu ∈ (Finset.univ : Finset (Fin (T + 1) × MPState V (mpChCap ell) (mpCbCap ell) 0)),
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                (Nat.le_of_lt_succ iu.1.isLt) iu.2 p ∧
              (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                  (Nat.le_of_lt_succ iu.1.isLt) iu.2))) := unifProb_congr fun _ => by simp
        _ ≤ _ := unifProb_exists_le Finset.univ _
        _ = _ := Fintype.sum_prod_type _
    have hsigv_cond : (TP0.j : ℝ) *
        (2 : ℝ) ^ (2 * mpEllS ell 0 + mpEllBias ell 0 + 2 * r_len + 5) ≤ (2 : ℝ) ^ ell_sigv := by
      rw [mpTruncatedPass_j, hS0, hB0, Nat.cast_one, one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hper : ∀ i : Fin (T + 1), ∀ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        unifProb (fun p =>
          mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
          (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u))) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 5)) := by
      intro i u
      by_cases hpos : 0 < unifProb (fun p =>
          mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
          (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u)))
      · rcases (unifProb_pos_iff _).mp hpos with ⟨p₀, hrf, hs⟩
        have htr : TP0.reach i u p₀ := (hR0_iff i.val _ u p₀).mp hrf
        have hsh : MPState.SameHistory u₀ u := ((mpTruncatedPass_reach ..).mp htr).1
        have hcd : condDistX (TP0.reach i u) =
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u) :=
          condDistX_congr fun p => by rw [mpTruncatedPass_reach]; exact and_iff_right hsh
        have hle : unifProb (fun p =>
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
              (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt_succ i.isLt) u))) ≤ unifProb (TP0.reach i u) :=
          unifProb_mono fun p hp => (hR0_iff i.val _ u p).mp hp.1
        have hsig := TP0.lemma_sig_state_multi_pass hM hr_ge1 hT (by rw [hS0]; linarith)
          (by rw [hB0]) (by rw [hS0, hB0]; nlinarith) hsigv_cond (by linarith) (by linarith)
          i u (by rwa [hcd])
        simp only [hS0, hB0, ↓reduceIte, sub_zero] at hsig
        exact hle.trans hsig
      · exact (le_antisymm (not_lt.mp hpos) (unifProb_nonneg _)).trans_le
          (Real.rpow_nonneg (by norm_num) _)
    calc _ ≤ ∑ _i : Fin (T + 1), ∑ _u : MPState V (mpChCap ell) (mpCbCap ell) 0,
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 5)) :=
          hunion.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => hper i u)
      _ = ((T : ℝ) + 1) * ((Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) 0) : ℝ) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 5))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (2 : ℝ) ^ (r_len + 1) * ((2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 5))) :=
          mul_le_mul hT1_le (mul_le_mul_of_nonneg_right hcard0 (Real.rpow_nonneg (by norm_num) _))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (r_len + 1 + (1 / 8 : ℝ) * k_ext * ell - (1 / 2 : ℝ) * k_ext * (ell - 5)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-20 * ell - 6) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h1 : (2 / 3 : ℝ) * ell ≤ ell - 5 := by linarith
          have h2 : (1 / 2 : ℝ) * k_ext * ((2 / 3 : ℝ) * ell) ≤
              (1 / 2 : ℝ) * k_ext * (ell - 5) := mul_le_mul_of_nonneg_left h1 (by linarith)
          nlinarith
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  -- Part 2: pass-0 significant value.
  have hb2 : unifProb (fun p => ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
      mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
        (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
      (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
        condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
          (Nat.le_of_lt_succ i.isLt) u) p.1) ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
    have hunion : unifProb (fun p => ∃ i : Fin (T + 1),
          ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) p.1) ≤
        ∑ i : Fin (T + 1), ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) p.1) := by
      calc _ = unifProb (fun p =>
            ∃ iu ∈ (Finset.univ : Finset (Fin (T + 1) × MPState V (mpChCap ell) (mpCbCap ell) 0)),
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                (Nat.le_of_lt_succ iu.1.isLt) iu.2 p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                (Nat.le_of_lt_succ iu.1.isLt) iu.2)) <
                (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                  (Nat.le_of_lt_succ iu.1.isLt) iu.2) p.1) := unifProb_congr fun _ => by simp
        _ ≤ _ := unifProb_exists_le Finset.univ _
        _ = _ := Fintype.sum_prod_type _
    have hlayer : ∀ i : Fin (T + 1),
        ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) p.1) ≤ (2 : ℝ) ^ (2 * ell - ell_sigv) := by
      intro i
      have hper : ∀ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) p.1) ≤
          unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt_succ i.isLt) u) * (2 : ℝ) ^ (2 * ell - ell_sigv) := by
        intro u
        by_cases hpos : 0 < unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt_succ i.isLt) u)
        · rcases (unifProb_pos_iff _).mp hpos with ⟨_, hb, _⟩
          have hcd : condDistX (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) =
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) :=
            condDistX_congr fun p => by
              rw [mpReachFull_iff, mpReachFullCore_zero_pass]; exact and_iff_right hb
          by_cases hl2 : l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0
              i.val (Nat.le_of_lt_succ i.isLt) u)) <
              (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹
          · have heq : unifProb (fun p =>
                mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt_succ i.isLt) u)) <
                  (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
                (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                  condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                    (Nat.le_of_lt_succ i.isLt) u) p.1) =
              unifProb (fun p =>
                mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
                (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                  condDistX (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                    (Nat.le_of_lt_succ i.isLt) u) p.1) :=
              unifProb_congr fun _ => by simp only [hl2, hcd, true_and]
            rw [heq, unifProb_and_of_X_pred_massOf
              (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u)
              (fun x : X => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt_succ i.isLt) u) x)]
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
            rw [hS0] at hl2
            have h1 := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell)
              (ell_sigv := ell_sigv) le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t)
              (fun t => Fin.elim0 t) (by rw [hcd]; exact le_of_lt hl2) (fun t => Fin.elim0 t)
            simp only [Nat.cast_one, one_mul] at h1
            exact (massOf_mono (fun _ h => Or.inl h) (condDistX_nonneg _)).trans h1
          · have h0' : unifProb (fun p =>
                mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt_succ i.isLt) u)) <
                  (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
                (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                  condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                    (Nat.le_of_lt_succ i.isLt) u) p.1) = 0 := by
              rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
            rw [h0']; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        · have h0' : unifProb (fun p =>
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u)) <
                (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt_succ i.isLt) u) p.1) = 0 :=
            le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hpos)) (unifProb_nonneg _)
          rw [h0']; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      have hsum : ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt_succ i.isLt) u) ≤ 1 := by
        rw [← unifProb_sum_disjoint Finset.univ _ (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
          hne (mpReachFull_disjoint B M k_ext r_ext ell ell_sigv 0 h0 i.val _ u₁ u₂ p h1 h2))]
        exact unifProb_le_one _
      calc _ ≤ ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
              unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u) * (2 : ℝ) ^ (2 * ell - ell_sigv) :=
            Finset.sum_le_sum fun u _ => hper u
        _ = (∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
              unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) u)) * (2 : ℝ) ^ (2 * ell - ell_sigv) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 : ℝ) ^ (2 * ell - ell_sigv) :=
            mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (2 * ell - ell_sigv) := one_mul _
    calc _ ≤ ∑ _i : Fin (T + 1), (2 : ℝ) ^ (2 * ell - ell_sigv) :=
          hunion.trans (Finset.sum_le_sum fun i _ => hlayer i)
      _ = ((T : ℝ) + 1) * (2 : ℝ) ^ (2 * ell - ell_sigv) := by simp [Nat.cast_add, Nat.cast_one]
      _ ≤ (2 : ℝ) ^ (r_len + 1) * (2 : ℝ) ^ (2 * ell - ell_sigv) :=
          mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (r_len + 1 + 2 * ell - ell_sigv) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-20 * ell - 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  -- Part 3: pass-0 bad edge.
  have hb3 : unifProb (fun p => ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
      mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
        (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M (p.2 i) x))
          (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt i.isLt) u))|) ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
    have hunion : unifProb (fun p => ∃ i : Fin T,
          ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt i.isLt) u))|) ≤
        ∑ i : Fin T, ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt i.isLt) u))|) := by
      calc _ = unifProb (fun p =>
            ∃ iu ∈ (Finset.univ : Finset (Fin T × MPState V (mpChCap ell) (mpCbCap ell) 0)),
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                (Nat.le_of_lt iu.1.isLt) iu.2 p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                (Nat.le_of_lt iu.1.isLt) iu.2)) <
                (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 iu.1) x))
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 iu.1.val
                    (Nat.le_of_lt iu.1.isLt) iu.2))|) := unifProb_congr fun _ => by simp
        _ ≤ _ := unifProb_exists_le Finset.univ _
        _ = _ := Fintype.sum_prod_type _
    have hlayer : ∀ i : Fin T,
        ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt i.isLt) u))|) ≤ (2 : ℝ) ^ (-k_ext) := by
      intro i
      have hper : ∀ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt i.isLt) u))|) ≤
          unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u) *
            (2 : ℝ) ^ (-k_ext) := by
        intro u
        by_cases hpos : 0 < unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt i.isLt) u)
        · rcases (unifProb_pos_iff _).mp hpos with ⟨_, hb, _⟩
          set RC := mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt i.isLt) u
          set Pu := condDistX RC
          by_cases hl2 : l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹
          · have hRC_pos : 0 < unifProb RC :=
              lt_of_lt_of_le hpos (unifProb_mono fun p hp =>
                (mpReachFullCore_zero_pass B.step M k_ext r_ext ell ell_sigv i.val _ h0 u p).mp
                  hp.2)
            let badA : A → Prop := fun a =>
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M a x)) Pu|
            have hbadA : unifProb badA ≤ (2 : ℝ) ^ (-k_ext) := by
              have hl1_eq : l1Norm Pu = (Fintype.card X : ℝ)⁻¹ := l1Norm_condDistX hRC_pos
              have hl1_pos : 0 < l1Norm Pu := by
                rw [hl1_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
              have hl2_ext : l2Norm Pu ≤ (2 : ℝ) ^ ell_ext * l1Norm Pu := by
                rw [hl1_eq]
                rw [hS0] at hl2
                exact (le_of_lt hl2).trans (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (inv_nonneg.mpr (Nat.cast_nonneg _)))
              refine (unifProb_mono fun a ha => ?_).trans
                (hM.apply Pu (condDistX_nonneg _) hl1_pos hl2_ext)
              rw [hl1_eq]; dsimp only [badA] at ha
              have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by positivity
              linarith
            have hRF_eq : ∀ p, mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt i.isLt) u p ↔ RC p := fun p => by
              rw [mpReachFull_iff, mpReachFullCore_zero_pass]; exact and_iff_right hb
            have hfac : unifProb (fun p => mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt i.isLt) u p ∧
                  l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧ badA (p.2 i)) =
                unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt i.isLt) u) * unifProb badA := by
              rw [unifProb_congr hRF_eq]
              have hsum_a : unifProb (fun p => mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                    (Nat.le_of_lt i.isLt) u p ∧
                    l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧ badA (p.2 i)) =
                  ∑ a ∈ Finset.univ.filter badA,
                    unifProb (fun p : X × (Fin T → A) => RC p ∧ p.2 i = a) := by
                rw [← unifProb_sum_disjoint]
                · refine unifProb_congr fun p => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hRF_eq]
                  constructor
                  · rintro ⟨hr, _, hb'⟩; exact ⟨p.2 i, hb', hr, rfl⟩
                  · rintro ⟨a, hb', hr, rfl⟩; exact ⟨hr, hl2, hb'⟩
                · intro a₁ _ a₂ _ hne p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact hne (h1.symm.trans h2)
              rw [hsum_a]
              have hper_a : ∀ a : A, unifProb (fun p : X × (Fin T → A) => RC p ∧ p.2 i = a) =
                  (Fintype.card A : ℝ)⁻¹ * unifProb RC := by
                intro a
                have h := unifProb_prefix_and_coord i RC
                  (mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                    (Nat.le_of_lt i.isLt) u) (fun _ => True) a
                simpa using h
              simp_rw [hper_a, Finset.sum_const, nsmul_eq_mul, unifProb_eq_card_div,
                div_eq_mul_inv]
              ring
            rw [hfac]
            exact mul_le_mul_of_nonneg_left hbadA (le_of_lt hpos)
          · have h0' : unifProb (fun p =>
                mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
                l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
                2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                  |innerX (fun x => signReal (M (p.2 i) x)) Pu|) = 0 := by
              rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
            rw [h0']; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        · have h0' : unifProb (fun p =>
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 i) x))
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                    (Nat.le_of_lt i.isLt) u))|) = 0 :=
            le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hpos)) (unifProb_nonneg _)
          rw [h0']; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      have hsum : ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u) ≤
          1 := by
        rw [← unifProb_sum_disjoint Finset.univ _ (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
          hne (mpReachFull_disjoint B M k_ext r_ext ell ell_sigv 0 h0 i.val _ u₁ u₂ p h1 h2))]
        exact unifProb_le_one _
      calc _ ≤ ∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
              unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt i.isLt) u) * (2 : ℝ) ^ (-k_ext) :=
            Finset.sum_le_sum fun u _ => hper u
        _ = (∑ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
              unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt i.isLt) u)) * (2 : ℝ) ^ (-k_ext) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 : ℝ) ^ (-k_ext) :=
            mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-k_ext) := one_mul _
    calc _ ≤ ∑ _i : Fin T, (2 : ℝ) ^ (-k_ext) :=
          hunion.trans (Finset.sum_le_sum fun i _ => hlayer i)
      _ = (T : ℝ) * (2 : ℝ) ^ (-k_ext) := by simp
      _ ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-k_ext) :=
          mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (r_len - k_ext) := by rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-20 * ell - 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  refine (unifProb_or_le _ _).trans ?_
  refine (add_le_add hb1 ((unifProb_or_le _ _).trans (add_le_add hb2 hb3))).trans ?_
  linarith

/-- Bound on pass-`(j + 1)` high-probability edge counter (`ch`) overflow
(`multi-pass-analysis.tex`, Section 5.4.1): at most `(1 / 64) · 2^(-20 · ell - (j + 1))`. -/
theorem mp_stopChOv_le [Fintype V] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv r_len : ℝ}
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q) (hr_ge1 : 1 ≤ r_len) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt) u p ∧
        mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i) ∧
        mpChCap ell (j + 1) < (u.curCh (Fin.last (j + 1))).val + 1) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
  classical
  have hell_ge15 : 15 ≤ ell := by linarith
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hjqR : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hj
  have hk_q := (mp_k_ext_lower hq hell_ge15 hk_ext).1
  have hk_big := (mp_k_ext_lower hq hell_ge15 hk_ext).2
  set m : ℕ := mpChCap ell (j + 1)
  have hm_gt : ell < ((m + 1 : ℕ) : ℝ) := by
    simp only [m, mpChCap_succ, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one ell
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
  let evOf : MPState V (mpChCap ell) (mpCbCap ell) (j + 1) → X × (Fin T → A) → Prop :=
    fun u₀ p =>
      u₀.IsLayerZero ∧
      ∃ (k : ℕ) (hk : k < T) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)),
        MPState.SameHistory u₀ u ∧
        mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u p ∧
        mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩) ∧
        m ≤ (u.curCh (Fin.last (j + 1))).val
  have hper : ∀ u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
      unifProb (evOf u₀) ≤
        (T : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((m + 1 : ℕ) : ℝ)) := by
    intro u₀
    by_cases hu₀ : u₀.IsLayerZero
    · have hcov : unifProb (evOf u₀) ≤
          unifProb (fun p : X × (Fin T → A) =>
            ∃ (k : ℕ) (hk : k < T) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)),
              (MPState.SameHistory u₀ u ∧
                mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_lt hk) u p) ∧
              mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩) ∧
              m ≤ (u.curCh (Fin.last (j + 1))).val) :=
        unifProb_mono fun _ ⟨_, k, hk, u, hsh, hr, hh, hm'⟩ => ⟨k, hk, u, ⟨hsh, hr⟩, hh, hm'⟩
      refine hcov.trans (highProb_overflow_le
        (fun k hk u p => MPState.SameHistory u₀ u ∧
          mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u p)
        (fun _ _ u => (u.curCh (Fin.last (j + 1))).val)
        (mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj) m
        (fun k hk u x a₁ a₂ ha => and_congr_right fun _ =>
          mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u x a₁ a₂ ha)
        (fun k hk u₁ u₂ p h1 h2 =>
          mpReachPassCore_disjoint B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u₁ u₂ p
            (mpSameHistory_trans (mpSameHistory_symm h1.1) h2.1) h1.2 h2.2)
        (fun h0 u p ⟨_, hr⟩ => by
          rw [mpReachPassCore_zero] at hr; exact hr.2.1 (Fin.last (j + 1)))
        (fun k hk v p ⟨hshv, hr⟩ => by
          rw [mpReachPassCore_succ_iff_edgeOK] at hr
          rcases hr with ⟨u, hru, _, hedge, hst⟩
          have hsh_uv := mpStepCore_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)
          rw [hst] at hsh_uv
          refine ⟨u, ⟨mpSameHistory_trans hshv (mpSameHistory_symm hsh_uv), hru⟩, ?_⟩
          by_cases hh : mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩)
          · right
            have hch' : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1) := by
              have h := hedge.2.2.2.1; simpa only [hh, ↓reduceIte] using h
            have hcb' : (u.curCb (Fin.last (j + 1))).val +
                biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u))) ≤ mpCbCap ell (j + 1) := by
              have h := hedge.2.2.2.2.1; simpa only [hh, ↓reduceIte] using h
            have hc := (mpStepCore_counters_high B.step M k_ext r_ext ell ell_sigv j hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh hch' hcb').1
            exact ⟨hh, by rw [← hst, hc]⟩
          · left
            have hc := (mpStepCore_counters_nonHigh B.step M k_ext r_ext ell ell_sigv j hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh).1
            rw [← hst, hc])
        (fun k hk u => mpHighCore_unifProb_le B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u))
    · have h0' : unifProb (evOf u₀) = 0 := by
        rw [unifProb_eq_zero_iff]; intro _ h; exact hu₀ h.1
      rw [h0']; positivity
  have hTm : (T : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (r_len * ((m + 1 : ℕ) : ℝ)) := by
    calc (T : ℝ) ^ (m + 1)
        ≤ ((2 : ℝ) ^ r_len) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
      _ = (2 : ℝ) ^ (r_len * ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ r_len), ← Real.rpow_mul (by norm_num)]
  have hterm_le : (T : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((m + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) := by
    calc (T : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((m + 1 : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (r_len * ((m + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-(k_ext / 2) * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hTm (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((r_len - k_ext / 2) * ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hr_k : r_len ≤ k_ext / 24 := by linarith
          have h1 : r_len - k_ext / 2 ≤ -(11 / 24 : ℝ) * k_ext := by linarith
          have h2 : (r_len - k_ext / 2) * ((m + 1 : ℕ) : ℝ) ≤
              (-(11 / 24 : ℝ) * k_ext) * ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hm_pos)
          nlinarith
  have hcard := card_mpState_le_eighth (V := V) hq hj hell_ge15 hk_ext hcardV
  have hcov_all : unifProb (fun p : X × (Fin T → A) =>
        ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt) u p ∧
          mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i) ∧
          m < (u.curCh (Fin.last (j + 1))).val + 1) ≤
      unifProb (fun p => ∃ u₀ ∈ (Finset.univ :
          Finset (MPState V (mpChCap ell) (mpCbCap ell) (j + 1))), evOf u₀ p) := by
    refine unifProb_mono fun p ⟨i, u, hrf, hh, hgt⟩ => ?_
    have hrp : mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        (Nat.le_of_lt i.isLt) u p :=
      ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv j hj i.val _ u p).mp hrf.2).2
    rcases mpReachPassCore_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
      (Nat.le_of_lt i.isLt) u p hrp with ⟨u₀, hu₀, hsh⟩
    exact ⟨u₀, Finset.mem_univ _, hu₀, i.val, i.isLt, u, hsh, hrp, hh, by omega⟩
  calc _ ≤ ∑ u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1), unifProb (evOf u₀) :=
        hcov_all.trans (unifProb_exists_le Finset.univ _)
    _ ≤ ∑ _u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) :=
        Finset.sum_le_sum fun u₀ _ => (hper u₀).trans hterm_le
    _ = (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) : ℝ) *
          (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) := by simp
    _ ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) * (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(1 / 3 : ℝ) * k_ext * ell) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ) - 6) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hq_le_k : (q : ℝ) ≤ k_ext := by nlinarith
        nlinarith
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Bound on pass-`(j + 1)` bad non-high edge stops (`multi-pass-analysis.tex`, Section 5.4.1):
at most `(1 / 64) · 2^(-20 · ell - (j + 1))`. -/
theorem mp_stopBad_le [Finite V] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q) (hr_ge1 : 1 ≤ r_len) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt) u p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
          (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              (Nat.le_of_lt i.isLt) u))| ∧
        ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hell_ge15 : 15 ≤ ell := by linarith
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hjqR : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hj
  have hk_q := (mp_k_ext_lower hq hell_ge15 hk_ext).1
  have hk_big := (mp_k_ext_lower hq hell_ge15 hk_ext).2
  have hS_le_ext : mpEllS ell (j + 1) ≤ ell_ext := by
    have h1 : mpEllS ell (j + 1) ≤ ell * (100 : ℝ) ^ (3 ^ (q - 1)) := by
      rw [mpEllS_eq]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (by linarith)
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hsigv_pos : 0 ≤ ell_sigv := by
      have : 0 ≤ ell * (100 : ℝ) ^ (3 ^ (q - 1)) := by positivity
      linarith
    nlinarith
  let badLayer : Fin T → X × (Fin T → A) → Prop := fun i p =>
    ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
      mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt) u p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M (p.2 i) x))
          (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt i.isLt) u))| ∧
      ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)
  have hlayer : ∀ i : Fin T, unifProb (badLayer i) ≤ (2 : ℝ) ^ (-(k_ext / 2)) := by
    intro i
    let FR := mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt)
    have hsum_FR : ∑ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1), unifProb (FR u) ≤ 1 := by
      rw [← unifProb_sum_disjoint Finset.univ FR (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
        hne (mpReachFull_disjoint B M k_ext r_ext ell ell_sigv (j + 1) hj i.val _ u₁ u₂ p h1 h2))]
      exact unifProb_le_one _
    have hper : ∀ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        unifProb (fun p => FR u p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt i.isLt) u)) <
            (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
            |innerX (fun x => signReal (M (p.2 i) x))
              (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                (Nat.le_of_lt i.isLt) u))| ∧
          ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)) ≤
        unifProb (FR u) * (2 : ℝ) ^ (-(k_ext / 2)) := by
      intro u
      set RC := mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        (Nat.le_of_lt i.isLt) u
      set Pu := condDistX RC
      by_cases hFR : 0 < unifProb (FR u)
      · rcases (unifProb_pos_iff _).mp hFR with ⟨_, hb, _⟩
        by_cases hl2 : l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹
        · have hRC_pos : 0 < unifProb RC :=
            lt_of_lt_of_le hFR (unifProb_mono fun p hp =>
              ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv j hj i.val _ u p).mp
                hp.2).2)
          let badA : A → Prop := fun a =>
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M a x)) Pu|
          have hbadA : unifProb badA ≤ (2 : ℝ) ^ (-k_ext) := by
            have hl1_eq : l1Norm Pu = (Fintype.card X : ℝ)⁻¹ := l1Norm_condDistX hRC_pos
            have hl1_pos : 0 < l1Norm Pu := by
              rw [hl1_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
            have hl2_ext : l2Norm Pu ≤ (2 : ℝ) ^ ell_ext * l1Norm Pu := by
              rw [hl1_eq]
              exact (le_of_lt hl2).trans (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_le_ext)
                (inv_nonneg.mpr (Nat.cast_nonneg _)))
            refine (unifProb_mono fun a ha => ?_).trans
              (hM.apply Pu (condDistX_nonneg _) hl1_pos hl2_ext)
            rw [hl1_eq]; dsimp only [badA] at ha
            have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by positivity
            linarith
          let S := Finset.univ.filter (fun a : A => badA a ∧
            ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u a)
          have hpart_a : unifProb (fun p => FR u p ∧
                l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
                badA (p.2 i) ∧
                ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)) =
              ∑ a ∈ S, unifProb (fun p => p.2 i = a ∧ FR u p) := by
            rw [← unifProb_sum_disjoint S]
            · refine unifProb_congr fun p => ?_
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, _, h3, h4⟩; exact ⟨p.2 i, ⟨h3, h4⟩, rfl, h1⟩
              · rintro ⟨a, ⟨h3, h4⟩, rfl, h1⟩; exact ⟨h1, hl2, h3, h4⟩
            · intro a₁ _ a₂ _ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hne (h1.symm.trans h2)
          have hcard_S : (S.card : ℝ) * (Fintype.card A : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-k_ext) := by
            have hsub : S ⊆ Finset.univ.filter badA := fun a ha =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
            calc (S.card : ℝ) * (Fintype.card A : ℝ)⁻¹
                ≤ ((Finset.univ.filter badA).card : ℝ) * (Fintype.card A : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
                    (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = unifProb badA := by rw [unifProb_eq_card_div, div_eq_mul_inv]
              _ ≤ (2 : ℝ) ^ (-k_ext) := hbadA
          have hper_a : ∀ a ∈ S, unifProb (fun p => p.2 i = a ∧ FR u p) ≤
              unifProb (FR u) * ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹) := by
            intro a ha
            have hnh : ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u a :=
              (Finset.mem_filter.mp ha).2.2
            rw [mpHighCore_succ_iff, not_le] at hnh
            have hcp_eq := mpReachFull_condProb_eq_core B M k_ext r_ext ell ell_sigv (j + 1) hj
              i.val (Nat.le_of_lt i.isLt) u hb (fun p : X × (Fin T → A) => p.2 i = a)
            have hlt : condProb (fun p : X × (Fin T → A) => p.2 i = a) (FR u) <
                (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ := by
              rw [show FR u = mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                (Nat.le_of_lt i.isLt) u from rfl, hcp_eq]
              exact hnh
            have heq : unifProb (fun p => p.2 i = a ∧ FR u p) =
                unifProb (FR u) * condProb (fun p : X × (Fin T → A) => p.2 i = a) (FR u) := by
              rw [condProb_eq_div, mul_div_cancel₀ _ (ne_of_gt hFR)]
            rw [heq]
            exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hFR)
          rw [hpart_a]
          calc ∑ a ∈ S, unifProb (fun p => p.2 i = a ∧ FR u p)
              ≤ ∑ _a ∈ S, unifProb (FR u) * ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹) :=
                Finset.sum_le_sum hper_a
            _ = unifProb (FR u) * ((2 : ℝ) ^ (k_ext / 2) *
                  ((S.card : ℝ) * (Fintype.card A : ℝ)⁻¹)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ unifProb (FR u) * ((2 : ℝ) ^ (k_ext / 2) * (2 : ℝ) ^ (-k_ext)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcard_S (Real.rpow_nonneg (by norm_num) _))
                  (le_of_lt hFR)
            _ = unifProb (FR u) * (2 : ℝ) ^ (-(k_ext / 2)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 2; ring
        · have h0' : unifProb (fun p => FR u p ∧
              l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 i) x)) Pu| ∧
              ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)) =
              0 := by
            rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
          rw [h0']; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      · have h0' : unifProb (fun p => FR u p ∧
            l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x)) Pu| ∧
            ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)) =
            0 :=
          le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hFR)) (unifProb_nonneg _)
        rw [h0']; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    calc unifProb (badLayer i)
        = unifProb (fun p =>
            ∃ u ∈ (Finset.univ : Finset (MPState V (mpChCap ell) (mpCbCap ell) (j + 1))),
              FR u p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                (Nat.le_of_lt i.isLt) u)) <
                (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 i) x))
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                    (Nat.le_of_lt i.isLt) u))| ∧
              ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u (p.2 i)) :=
          unifProb_congr fun _ => by simp [badLayer, FR]
      _ ≤ ∑ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
            unifProb (FR u) * (2 : ℝ) ^ (-(k_ext / 2)) :=
          (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun u _ => hper u)
      _ = (∑ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1), unifProb (FR u)) *
            (2 : ℝ) ^ (-(k_ext / 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (2 : ℝ) ^ (-(k_ext / 2)) :=
          mul_le_mul_of_nonneg_right hsum_FR (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(k_ext / 2)) := one_mul _
  calc unifProb (fun p => ∃ i : Fin T, badLayer i p)
      = unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin T)), badLayer i p) :=
        unifProb_congr fun _ => by simp
    _ ≤ ∑ i : Fin T, unifProb (badLayer i) := unifProb_exists_le Finset.univ _
    _ ≤ ∑ _i : Fin T, (2 : ℝ) ^ (-(k_ext / 2)) := Finset.sum_le_sum fun i _ => hlayer i
    _ = (T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2)) := by simp
    _ ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-(k_ext / 2)) :=
        mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (r_len - k_ext / 2) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ) - 6) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hq_le_k : (q : ℝ) ≤ (1 / 4 : ℝ) * k_ext := by nlinarith
        linarith
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Bound on pass-`(j + 1)` significant-state stopping probability (`multi-pass-analysis.tex`,
Section 5.4.3): at most `(1 / 64) · 2^(-20 · ell - (j + 1))`. -/
theorem mp_stopSigState_le [Fintype V] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt_succ i.isLt) u))) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
  classical
  have hell_ge15 : 15 ≤ ell := by linarith
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := mp_hundred_tower_ge_million hq
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hjqR : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hj
  have hk_q := (mp_k_ext_lower hq hell_ge15 hk_ext).1
  have hk_big := (mp_k_ext_lower hq hell_ge15 hk_ext).2
  have hS_ge100 : 100 * ell ≤ mpEllS ell (j + 1) := by
    rw [mpEllS_eq]
    have h1 : (100 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by
      have h3 : 2 ≤ 3 ^ (j + 1) := by
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (100 : ℝ) = (100 : ℝ) ^ 1 := (pow_one 100).symm
        _ ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hS_le_sigv : mpEllS ell (j + 1) ≤ (1 / 100 : ℝ) * ell_sigv := by
    have h1 : 100 * mpEllS ell (j + 1) ≤ ell * (100 : ℝ) ^ (3 ^ (q - 1)) := by
      rw [mpEllS_eq]
      have hsub : 3 ^ (j + 1) - 1 + 1 ≤ 3 ^ (q - 1) := by
        have hpos : 1 ≤ 3 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
        have hle : 3 ^ (j + 1) ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hp : (100 : ℝ) * (100 : ℝ) ^ (3 ^ (j + 1) - 1) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) hsub
      nlinarith
    linarith
  have hB_le : mpEllBias ell (j + 1) ≤ (1 / 2 : ℝ) * mpEllS ell (j + 1) :=
    mpEllBias_le_half_S (by linarith) (j + 1)
  have hgap : (1 / 3 : ℝ) * mpEllS ell (j + 1) ≤
      mpEllS ell (j + 1) - mpEllBias ell (j + 1) - ell - 5 := by linarith
  have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  have hsigv_big : 1000000 * ell ≤ ell_sigv := by nlinarith
  have hsigv_cond : (((j + 1 + 1 : ℕ) : ℝ)) *
      (2 : ℝ) ^ (2 * mpEllS ell (j + 1) + mpEllBias ell (j + 1) + 2 * r_len + 5) ≤
      (2 : ℝ) ^ ell_sigv := by
    have hj_le_pow : ((j + 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
      have hnat : j + 1 + 1 ≤ 2 ^ q := by
        calc j + 1 + 1 ≤ q := by omega
          _ ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
      calc ((j + 1 + 1 : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (2 : ℝ) ^ (q : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hq_le_sigv : (q : ℝ) ≤ (1 / 4 : ℝ) * ell_sigv := by
      have htower := sixtyfour_q_pow_le_hundred_tower q hq
      have hq4 : (q : ℝ) ≤ 64 * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1) := by
        have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
        have h3 : (q : ℝ) ≤ (q : ℝ) ^ (4 * q) := by
          have : q ≤ q ^ (4 * q) := Nat.le_self_pow (by omega) q
          exact_mod_cast this
        nlinarith
      nlinarith
    calc ((j + 1 + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ (2 * mpEllS ell (j + 1) + mpEllBias ell (j + 1) + 2 * r_len + 5)
        ≤ (2 : ℝ) ^ (q : ℝ) *
            (2 : ℝ) ^ (2 * mpEllS ell (j + 1) + mpEllBias ell (j + 1) + 2 * r_len + 5) :=
          mul_le_mul_of_nonneg_right hj_le_pow (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((q : ℝ) + 2 * mpEllS ell (j + 1) + mpEllBias ell (j + 1) + 2 * r_len + 5) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ell_sigv :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hper : ∀ i : Fin (T + 1), ∀ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
      unifProb (fun p =>
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt_succ i.isLt) u))) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * ((1 / 3 : ℝ) * mpEllS ell (j + 1))) := by
    intro i u
    by_cases hs : (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
          (Nat.le_of_lt_succ i.isLt) u))
    · set u₀ := layerZeroOf ell u
      have hu₀ : u₀.IsLayerZero := layerZeroOf_isLayerZero ell u
      have hsh : MPState.SameHistory u₀ u := ⟨rfl, rfl, rfl, rfl⟩
      set TP := mpTruncatedPass B.step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
        (by linarith) (j + 1) hj u₀ hu₀
      have hcd : condDistX (TP.reach i u) =
          condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt_succ i.isLt) u) :=
        condDistX_congr fun p => by rw [mpTruncatedPass_reach]; exact and_iff_right hsh
      have hle : unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              (Nat.le_of_lt_succ i.isLt) u p ∧
            (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                (Nat.le_of_lt_succ i.isLt) u))) ≤ unifProb (TP.reach i u) :=
        unifProb_mono fun p hp => by
          rw [mpTruncatedPass_reach]
          exact ⟨hsh, ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv j hj i.val _
            u p).mp hp.1.2).2⟩
      have hsig := TP.lemma_sig_state_multi_pass hM hr_ge1 hT
        (mpEllS_nonneg (by linarith) _) (mpEllBias_nonneg (by linarith) _)
        (by nlinarith) (by rw [mpTruncatedPass_j]; exact hsigv_cond)
        (by linarith) (by linarith) i u (by rwa [hcd])
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hsig
      refine (hle.trans hsig).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      nlinarith
    · have h0' : unifProb (fun p =>
          mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt_succ i.isLt) u p ∧
          (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              (Nat.le_of_lt_succ i.isLt) u))) = 0 := by
        rw [unifProb_eq_zero_iff]; intro _ h; exact hs h.2
      rw [h0']; positivity
  have hcard := card_mpState_le_eighth (V := V) hq hj hell_ge15 hk_ext hcardV
  calc unifProb (fun p => ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt_succ i.isLt) u)))
      = unifProb (fun p =>
          ∃ iu ∈ (Finset.univ :
            Finset (Fin (T + 1) × MPState V (mpChCap ell) (mpCbCap ell) (j + 1))),
            mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj iu.1.val
              (Nat.le_of_lt_succ iu.1.isLt) iu.2 p ∧
            (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj
                iu.1.val (Nat.le_of_lt_succ iu.1.isLt) iu.2))) := unifProb_congr fun _ => by simp
    _ ≤ ∑ i : Fin (T + 1), ∑ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * ((1 / 3 : ℝ) * mpEllS ell (j + 1))) := by
        refine (unifProb_exists_le Finset.univ _).trans ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => hper i u
    _ = ((T : ℝ) + 1) * ((Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) : ℝ) *
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * ((1 / 3 : ℝ) * mpEllS ell (j + 1)))) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ (2 : ℝ) ^ (r_len + 1) * ((2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) *
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * ((1 / 3 : ℝ) * mpEllS ell (j + 1)))) :=
        mul_le_mul hT1_le (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by norm_num) _))
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (r_len + 1 + (1 / 8 : ℝ) * k_ext * ell -
          (1 / 6 : ℝ) * k_ext * mpEllS ell (j + 1)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ) - 6) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hkm : 100 * k_ext * ell ≤ k_ext * mpEllS ell (j + 1) := by nlinarith
        have hq_le_k : (q : ℝ) ≤ k_ext := by nlinarith
        nlinarith
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

end

end Papers.arxiv_2310_08070
