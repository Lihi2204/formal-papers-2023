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

public import Papers.arxiv_2310_08070.MultiPassSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Subprogram `B_{> i}` for Multi-Pass Transfer (`arXiv:2310.08070`)

This module formalizes Section 5.2.1 (`multi-pass-transfer.tex:292-336`) of Lyu–Tal–Wu–Yang
(`arXiv:2310.08070`): the probabilistic subprogram `B_{> i}` obtained by fixing internal
randomness `(xTilde, a_pref)` into bridges while keeping `step` completely deterministic and
independent of `(xTilde, a_pref)`, its width bound `|MPSubVert| ≤ 2^(k_ext · ℓ / (8 m^(4 m)))`,
and the exact connection identity (`claim:probab-B-connection`).

## Main definitions

- `MPSubVert`, `mpSubStep`, `mpSubBP`, `BridgedBP.passStart`.

## Main results

- `card_mpSubVert_le`: width bound for the `m`-pass subprogram (`1 ≤ m < q`).
- `mpSubBP_exec_eq_runModHybrid`: exact execution correspondence with `runModHybrid`.
- `mpSubBP_prob_and_eq`, `claim_probab_B_connection`: exact probability factorization
  (`multi-pass-transfer.tex`, Claim 6 / `claim:probab-B-connection`).
-/

namespace Papers.arxiv_2310_08070

public section

/-- Vertex space of the `m`-pass probabilistic subprogram `B_{> i}`: `none` is the dummy initial
vertex, and `some ⟨τ, u⟩` stores a modified state `u` of pass `τ < m`. -/
abbrev MPSubVert (V : Type*) (ell : ℝ) (m : ℕ) : Type _ :=
  Option (Σ τ : Fin m, MPState V (mpChCap ell) (mpCbCap ell) τ.val)

/-- Width bound for the `m`-pass probabilistic subprogram (`multi-pass-transfer.tex:556`):
for `1 ≤ m < q`, `|MPSubVert V ell m| ≤ 2^(k_ext · ell / (8 · m^(4 m)))`. -/
theorem card_mpSubVert_le {V : Type*} [Fintype V] {k_ext ell : ℝ} {q m : ℕ}
    (hm : 1 ≤ m) (hmq : m < q) (hell : 15 ≤ ell)
    (hk : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q)))) :
    (Fintype.card (MPSubVert V ell m) : ℝ) ≤
      (2 : ℝ) ^ (k_ext * ell / (8 * (m : ℝ) ^ (4 * m))) := by
  have hq : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (4 * q) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ (4 * m) := by positivity
  have hk_pos : 0 < k_ext := by
    have : (0 : ℝ) < 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by positivity
    linarith
  have hcard_eq : (Fintype.card (MPSubVert V ell m) : ℝ) =
      1 + ∑ τ : Fin m, (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) τ.val) : ℝ) := by
    rw [Fintype.card_option, Fintype.card_sigma]
    push_cast; ring
  have hper : ∀ τ : Fin m,
      (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) τ.val) : ℝ) ≤
        (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
    intro τ
    have h1 := MPState.card_mpState_le hq (lt_trans τ.isLt hmq) hell hk hcardV
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have htau : ((3 * τ.val + 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) - 1 := by
      have : 3 * τ.val + 2 + 1 ≤ 3 * m := by omega
      have hcast : ((3 * τ.val + 2 + 1 : ℕ) : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢; linarith
    have hke : 0 ≤ k_ext * ell := by positivity
    have hnum : ((3 * τ.val + 2 : ℕ) : ℝ) * k_ext * ell * 2 + k_ext * ell ≤
        (6 * (m : ℝ) - 1) * k_ext * ell := by
      have h1 : (2 * ((3 * τ.val + 2 : ℕ) : ℝ) + 1) * (k_ext * ell) ≤
          (6 * (m : ℝ) - 1) * (k_ext * ell) :=
        mul_le_mul_of_nonneg_right (by linarith) hke
      linarith
    have heq1 : ((3 * τ.val + 2 : ℕ) : ℝ) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) +
        k_ext * ell / (16 * (q : ℝ) ^ (4 * q)) =
        (((3 * τ.val + 2 : ℕ) : ℝ) * k_ext * ell * 2 + k_ext * ell) /
          (16 * (q : ℝ) ^ (4 * q)) := by ring
    rw [heq1]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hsum_le : (Fintype.card (MPSubVert V ell m) : ℝ) ≤
      ((m : ℝ) + 1) * (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
    rw [hcard_eq]
    have hge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
      refine Real.one_le_rpow (by norm_num) (div_nonneg ?_ (by positivity))
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hke : 0 ≤ k_ext * ell := by positivity
      calc (0 : ℝ) ≤ (6 * (m : ℝ) - 1) * (k_ext * ell) := mul_nonneg (by linarith) hke
        _ = (6 * (m : ℝ) - 1) * k_ext * ell := by ring
    calc 1 + ∑ τ : Fin m, (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) τ.val) : ℝ)
        ≤ (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) +
          ∑ _τ : Fin m,
            (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) :=
          add_le_add hge1 (Finset.sum_le_sum fun τ _ => hper τ)
      _ = ((m : ℝ) + 1) *
            (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hm1_le : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
    have hnat : m + 1 ≤ 2 ^ q := by
      calc m + 1 ≤ q := hmq
        _ ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
    have hq_exp : (q : ℝ) ≤ k_ext * ell / (16 * (q : ℝ) ^ (4 * q)) := by
      rw [le_div_iff₀ (by positivity)]
      have htower := sixtyfour_q_pow_le_hundred_tower q hq
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
      calc (q : ℝ) * (16 * (q : ℝ) ^ (4 * q))
          ≤ (q : ℝ) * (64 * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
            have h16 : (16 : ℝ) ≤ 64 * (3 : ℝ) ^ (q - 1) := by linarith
            calc 16 * (q : ℝ) ^ (4 * q)
                ≤ (64 * (3 : ℝ) ^ (q - 1)) * (q : ℝ) ^ (4 * q) :=
                  mul_le_mul_of_nonneg_right h16 (le_of_lt hq_pos)
              _ = 64 * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1) := by ring
        _ ≤ (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) := by gcongr
        _ ≤ (10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell) * ell := by
            have h100 : (0 : ℝ) ≤ (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) := by positivity
            have h1e : (1 : ℝ) ≤ 10 * ell * ell := by nlinarith
            calc (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))
                = ((q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) * 1 := (mul_one _).symm
              _ ≤ ((q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) * (10 * ell * ell) :=
                  mul_le_mul_of_nonneg_left h1e h100
              _ = (10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell) * ell := by ring
        _ ≤ k_ext * ell := mul_le_mul_of_nonneg_right hk (by linarith)
    calc (m : ℝ) + 1 ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (2 : ℝ) ^ (q : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_exp
  have hq_dom : 3 * (m : ℝ) * (m : ℝ) ^ (4 * m) ≤ (q : ℝ) ^ (4 * q) := by
    have hnat : 3 * m * m ^ (4 * m) ≤ q ^ (4 * q) := by
      have h1 : 3 * m ≤ (m + 1) ^ 4 := by
        have hsq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
        have h2 : 3 * m ≤ (m + 1) ^ 2 := by nlinarith
        have h3 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2 : m ^ (4 * m) ≤ (m + 1) ^ (4 * m) := Nat.pow_le_pow_left (Nat.le_succ m) _
      have h3 : (m + 1) ^ 4 * (m + 1) ^ (4 * m) = (m + 1) ^ (4 * (m + 1)) := by
        rw [← pow_add]; congr 1; omega
      have h4 : (m + 1) ^ (4 * (m + 1)) ≤ q ^ (4 * q) := by
        calc (m + 1) ^ (4 * (m + 1)) ≤ q ^ (4 * (m + 1)) := Nat.pow_le_pow_left hmq _
          _ ≤ q ^ (4 * q) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 3 * m * m ^ (4 * m) ≤ (m + 1) ^ 4 * (m + 1) ^ (4 * m) := Nat.mul_le_mul h1 h2
        _ = (m + 1) ^ (4 * (m + 1)) := h3
        _ ≤ q ^ (4 * q) := h4
    exact_mod_cast hnat
  calc (Fintype.card (MPSubVert V ell m) : ℝ)
      ≤ (2 : ℝ) ^ (k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) *
          (2 : ℝ) ^ ((6 * (m : ℝ) - 1) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hm1_le (Real.rpow_nonneg (by norm_num) _))
    _ = (2 : ℝ) ^ (6 * (m : ℝ) * k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (m : ℝ) ^ (4 * m))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hke : 0 ≤ k_ext * ell := by positivity
        calc 6 * (m : ℝ) * k_ext * ell * (8 * (m : ℝ) ^ (4 * m))
            = (16 * (k_ext * ell)) * (3 * (m : ℝ) * (m : ℝ) ^ (4 * m)) := by ring
          _ ≤ (16 * (k_ext * ell)) * (q : ℝ) ^ (4 * q) :=
              mul_le_mul_of_nonneg_left hq_dom (by positivity)
          _ = k_ext * ell * (16 * (q : ℝ) ^ (4 * q)) := by ring

section SubBP

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]

/-- Step function of the `m`-pass probabilistic subprogram `B_{> i}` (`m ≤ q`, `i ≤ T`):
manifestly independent of `(xTilde, a_pref)`! -/
noncomputable def mpSubStep (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (m : ℕ) (hm : m ≤ q) (i : ℕ) (hi : i ≤ T) :
    Fin m → Fin (T - i) → MPSubVert V ell m → A → ℤˣ → MPSubVert V ell m :=
  fun τ d v a b =>
    match v with
    | none => none
    | some ⟨τ', u⟩ =>
      if h : τ' = τ then
        some ⟨τ, mpStepCore step M k_ext r_ext ell ell_sigv τ.val (lt_of_lt_of_le τ.isLt hm)
          (i + d.val) (by omega) (h ▸ u) a b⟩
      else none

/-- Pad a length-`i` prefix `a_pref : Fin i → A` to a length-`T` stream using a default element. -/
@[expose] noncomputable def padPrefix [Nonempty A] {T i : ℕ} (hi : i ≤ T) (a_pref : Fin i → A) :
    Fin T → A :=
  (streamSplitEquiv hi A).symm (a_pref, fun _ => Classical.arbitrary A)

/-- The `m`-pass deterministic subprogram obtained from `B_{> i}` by fixing the internal randomness
`(xTilde, a_pref)` (`multi-pass-transfer.tex:292-309`). Its `step` is `mpSubStep B.step ...`,
completely independent of `(xTilde, a_pref)`. -/
noncomputable def mpSubBP [Nonempty A] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (m : ℕ) (hm : m ≤ q) (i : ℕ) (hi : i ≤ T)
    (xTilde : X) (a_pref : Fin i → A) : BridgedBP m (T - i) (MPSubVert V ell m) A X where
  start := none
  bridge τ v_prev :=
    let aFull := padPrefix hi a_pref
    match τ.val, τ.isLt with
    | 0, h0 =>
      let u₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 :=
        MPState.startZero (B.bridge ⟨0, lt_of_lt_of_le h0 hm⟩ B.start)
      some ⟨⟨0, h0⟩,
        runModSlice B.step M k_ext r_ext ell ell_sigv 0 (lt_of_lt_of_le h0 hm) 0 u₀
          xTilde aFull i (by omega)⟩
    | τ' + 1, hsucc =>
      match v_prev with
      | some ⟨⟨τ_p, _⟩, w⟩ =>
        if h : τ_p = τ' then
          let w' : MPState V (mpChCap ell) (mpCbCap ell) τ' := h ▸ w
          let u₀ := MPState.liftStart w'
            (B.bridge ⟨τ' + 1, lt_of_lt_of_le hsucc hm⟩ (w'.curV (Fin.last τ')))
          some ⟨⟨τ' + 1, hsucc⟩,
            runModSlice B.step M k_ext r_ext ell ell_sigv (τ' + 1) (lt_of_lt_of_le hsucc hm)
              0 u₀ xTilde aFull i (by omega)⟩
        else none
      | none => none
  step := mpSubStep B.step M k_ext r_ext ell ell_sigv m hm i hi
  output _ := xTilde

theorem mpSubBP_step_eq [Nonempty A] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (m : ℕ) (hm : m ≤ q) (i : ℕ) (hi : i ≤ T)
    (xTilde : X) (a_pref : Fin i → A) :
    (mpSubBP B M k_ext r_ext ell ell_sigv m hm i hi xTilde a_pref).step =
      mpSubStep B.step M k_ext r_ext ell ell_sigv m hm i hi := by
  rfl

/-- Starting vertex of pass `τ` in any `BridgedBP`: `B.bridge τ (B.runPasses M x a τ.val _)`. -/
@[expose] def BridgedBP.passStart {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (τ : Fin q) : V :=
  B.bridge τ (B.runPasses M x a τ.val (Nat.le_of_lt τ.isLt))

theorem BridgedBP.passStart_eq {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (τ : Fin q) :
    B.passStart M x a τ = B.bridge τ (B.runPasses M x a τ.val (Nat.le_of_lt τ.isLt)) :=
  rfl

theorem BridgedBP.passStart_zero {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (h0 : 0 < q) :
    B.passStart M x a ⟨0, h0⟩ = B.bridge ⟨0, h0⟩ B.start := by
  rw [BridgedBP.passStart_eq, BridgedBP.runPasses_zero]

/-- Running `d` steps of `mpSubStep` from `some ⟨τ, u⟩` on `a_suf` equals `runModSlice` on the
combined stream `(a_pref, a_suf)`. -/
theorem mpSubBP_runPassPrefix_eq [Nonempty A] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (m : ℕ) (hm : m ≤ q) (i : ℕ) (hi : i ≤ T)
    (xTilde x : X) (a_pref : Fin i → A) (a_suf : Fin (T - i) → A) (τ : Fin m)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) τ.val) :
    ∀ (d : ℕ) (hd : d ≤ T - i),
      (mpSubBP B M k_ext r_ext ell ell_sigv m hm i hi xTilde a_pref).runPassPrefix M x a_suf τ
        (some ⟨τ, u₀⟩) d hd =
      some ⟨τ, runModSlice B.step M k_ext r_ext ell ell_sigv τ.val (lt_of_lt_of_le τ.isLt hm)
        i u₀ x ((streamSplitEquiv hi A).symm (a_pref, a_suf)) d (by omega)⟩ := by
  intro d
  induction d with
  | zero => intro _; rw [BridgedBP.runPassPrefix_zero, runModSlice_zero]
  | succ d ih =>
    intro hd
    rw [BridgedBP.runPassPrefix_succ, ih (Nat.le_of_succ_le hd), mpSubBP_step_eq]
    simp only [mpSubStep, ↓reduceDIte]
    rw [runModSlice_succ]
    have ha_eq : ((streamSplitEquiv hi A).symm (a_pref, a_suf)) ⟨i + d, by omega⟩ =
        a_suf ⟨d, hd⟩ := by
      rw [streamSplitEquiv_symm_ge hi A a_pref a_suf ⟨i + d, by omega⟩ (Nat.le_add_right i d)]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left i d)
    rw [ha_eq]

/-- Exact correspondence between `mpSubBP` execution on `(x, a_suf)` (with internal randomness
`(xTilde, a_pref)`) and `runModHybrid` on `(xTilde, x, (a_pref, a_suf))`. -/
theorem mpSubBP_exec_eq_runModHybrid [Nonempty A] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (m : ℕ) (hm : m ≤ q) (i : ℕ) (hi : i ≤ T)
    (xTilde x : X) (a_pref : Fin i → A) (a_suf : Fin (T - i) → A) :
    ∀ (τ : ℕ) (hτ : τ < m),
      (mpSubBP B M k_ext r_ext ell ell_sigv m hm i hi xTilde a_pref).passStart M x a_suf
          ⟨τ, hτ⟩ =
        some ⟨⟨τ, hτ⟩,
          (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x
            ((streamSplitEquiv hi A).symm (a_pref, a_suf)) τ (lt_of_lt_of_le hτ hm)).1⟩ ∧
      (mpSubBP B M k_ext r_ext ell ell_sigv m hm i hi xTilde a_pref).runPasses M x a_suf
          (τ + 1) hτ =
        some ⟨⟨τ, hτ⟩,
          (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x
            ((streamSplitEquiv hi A).symm (a_pref, a_suf)) τ (lt_of_lt_of_le hτ hm)).2⟩ := by
  set aFull := (streamSplitEquiv hi A).symm (a_pref, a_suf)
  set Bsub := mpSubBP B M k_ext r_ext ell ell_sigv m hm i hi xTilde a_pref
  have hpref_eq : ∀ t : Fin T, t.val < i → padPrefix hi a_pref t = aFull t := fun t ht => by
    dsimp only [padPrefix, aFull]
    rw [streamSplitEquiv_symm_lt hi A _ _ t ht, streamSplitEquiv_symm_lt hi A _ _ t ht]
  intro τ
  induction τ with
  | zero =>
    intro h0
    have hps : Bsub.passStart M x a_suf ⟨0, h0⟩ =
        some ⟨⟨0, h0⟩,
          (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull 0
            (lt_of_lt_of_le h0 hm)).1⟩ := by
      unfold BridgedBP.passStart
      rw [BridgedBP.runPasses_zero, runModHybrid_zero_eq]
      dsimp only [Bsub, mpSubBP]
      congr 2
      exact runModSlice_congr_a B.step M k_ext r_ext ell ell_sigv 0 (lt_of_lt_of_le h0 hm) 0
        (MPState.startZero (B.bridge ⟨0, lt_of_lt_of_le h0 hm⟩ B.start)) xTilde
        (padPrefix hi a_pref) aFull i (by omega) (fun t _ ht => hpref_eq t (by omega))
    refine ⟨hps, ?_⟩
    rw [BridgedBP.runPasses_succ, BridgedBP.runPass_eq_runPassPrefix]
    change Bsub.runPassPrefix M x a_suf ⟨0, h0⟩ (Bsub.passStart M x a_suf ⟨0, h0⟩) (T - i)
      le_rfl = _
    rw [hps, mpSubBP_runPassPrefix_eq, runModHybrid_zero_eq]
  | succ τ ih =>
    intro hsucc
    rcases ih (Nat.lt_of_succ_lt hsucc) with ⟨_, hprev_end⟩
    have hps : Bsub.passStart M x a_suf ⟨τ + 1, hsucc⟩ =
        some ⟨⟨τ + 1, hsucc⟩,
          (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull (τ + 1)
            (lt_of_lt_of_le hsucc hm)).1⟩ := by
      unfold BridgedBP.passStart
      rw [hprev_end, runModHybrid_succ_eq]
      dsimp only [Bsub, mpSubBP]
      simp only [↓reduceDIte]
      congr 2
      exact runModSlice_congr_a B.step M k_ext r_ext ell ell_sigv (τ + 1)
        (lt_of_lt_of_le hsucc hm) 0 _ xTilde (padPrefix hi a_pref) aFull i (by omega)
        (fun t _ ht => hpref_eq t (by omega))
    refine ⟨hps, ?_⟩
    rw [BridgedBP.runPasses_succ, BridgedBP.runPass_eq_runPassPrefix]
    change Bsub.runPassPrefix M x a_suf ⟨τ + 1, hsucc⟩ (Bsub.passStart M x a_suf ⟨τ + 1, hsucc⟩)
      (T - i) le_rfl = _
    rw [hps, mpSubBP_runPassPrefix_eq, runModHybrid_succ_eq]

/-- Exact logical characterization of `B_{> i}` reaching `w'` at the start of its last pass `j + 1`:
equivalent to `mpUntruncPrefix (j + 1) i w' (xTilde, a) ∧ mpUntruncSuffix j i w'.prevCur
w'.prevFinal (x, a)`. -/
theorem mpSubBP_passStart_iff_untrunc [Nonempty A] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j + 1 < q) (i : ℕ) (hi : i ≤ T)
    (xTilde x : X) (a_pref : Fin i → A) (a_suf : Fin (T - i) → A)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hb : MPState.BridgeCompat B hj w') :
    ((mpSubBP B M k_ext r_ext ell ell_sigv (j + 2) (by omega) i hi xTilde a_pref).passStart
        M x a_suf ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ =
        some ⟨⟨j + 1, Nat.lt_succ_self (j + 1)⟩, w'⟩) ↔
      (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w'
          (xTilde, (streamSplitEquiv hi A).symm (a_pref, a_suf)) ∧
       mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
         w'.prevCur w'.prevFinal (x, (streamSplitEquiv hi A).symm (a_pref, a_suf))) := by
  set aFull := (streamSplitEquiv hi A).symm (a_pref, a_suf)
  have hexec := (mpSubBP_exec_eq_runModHybrid B M k_ext r_ext ell ell_sigv (j + 2) (by omega) i hi
    xTilde x a_pref a_suf (j + 1) (Nat.lt_succ_self (j + 1))).1
  rw [hexec]
  have hsome_iff :
      (some (⟨⟨j + 1, Nat.lt_succ_self (j + 1)⟩,
          (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull (j + 1) hj).1⟩ :
          Σ τ : Fin (j + 2), MPState V (mpChCap ell) (mpCbCap ell) τ.val) =
        some ⟨⟨j + 1, Nat.lt_succ_self (j + 1)⟩, w'⟩) ↔
      (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull (j + 1) hj).1 = w' := by
    constructor
    · intro h
      have h1 := Option.some.inj h
      exact eq_of_heq (Sigma.ext_iff.mp h1).2
    · intro h; rw [h]
  rw [hsome_iff]
  set prev := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull j (by omega)
  have hprev_prop := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull
    j (by omega) prev.1 prev.2).mpr rfl
  constructor
  · intro heq
    set res := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull (j + 1) hj
    have hres_prop := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull
      (j + 1) hj res.1 res.2).mpr rfl
    have hpre : mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w'
        (xTilde, aFull) := by
      rw [← heq]; exact hres_prop.2.2.1
    have hpre_p : mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
        w'.prevCur (xTilde, aFull) := by
      rw [mpUntruncPrefix_iff] at hpre ⊢
      rw [← layerZeroOf_prevCur, ← runModSlice_prevCur (hj := hj), hpre]
    have hres1_eq : res.1 = runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0
        (MPState.liftStart prev.2 (B.bridge ⟨j + 1, hj⟩ (prev.2.curV (Fin.last j))))
        xTilde aFull i (by omega) := by
      rw [show res = runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull (j + 1) hj
        from rfl, runModHybrid_succ_eq]
    have hpf : w'.prevFinal = prev.2 := by
      rw [← heq, hres1_eq]
      set u₀ := MPState.liftStart prev.2 (B.bridge ⟨j + 1, hj⟩ (prev.2.curV (Fin.last j)))
      have hsh1 := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀
        xTilde aFull i (by omega)
      have h1 : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde aFull i
          (by omega)).prevFinal = u₀.prevFinal := by
        ext t
        · exact congrFun hsh1.1.symm t.castSucc
        · exact congrFun hsh1.2.1.symm t.castSucc
        · exact congrArg Fin.val (congrFun hsh1.2.2.1.symm t.castSucc)
        · exact congrArg Fin.val (congrFun hsh1.2.2.2.symm t.castSucc)
        · exact congrFun hsh1.2.1.symm t
        · exact congrArg Fin.val (congrFun hsh1.2.2.1.symm t)
        · exact congrArg Fin.val (congrFun hsh1.2.2.2.symm t)
      rw [h1, MPState.liftStart_prevFinal _ _ hprev_prop.2.1]
    have hpc : w'.prevCur = prev.1 := by
      have hsh_p : MPState.SameHistory prev.1 prev.2 := by
        have h := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv j (by omega) i prev.1
          x aFull (T - i) (by omega)
        rwa [hprev_prop.2.2.2] at h
      have hlz : layerZeroOf ell w'.prevCur = layerZeroOf ell prev.1 := by
        ext t
        · exact (congrFun (congrArg MPState.starts hpf) t).trans (congrFun hsh_p.1.symm t)
        · exact (congrFun (congrArg MPState.ends hpf) t).trans (congrFun hsh_p.2.1.symm t)
        · exact congrArg Fin.val
            ((congrFun (congrArg MPState.endCh hpf) t).trans (congrFun hsh_p.2.2.1.symm t))
        · exact congrArg Fin.val
            ((congrFun (congrArg MPState.endCb hpf) t).trans (congrFun hsh_p.2.2.2.symm t))
        · exact (congrFun (congrArg MPState.starts hpf) t).trans (congrFun hsh_p.1.symm t)
        · rfl
        · rfl
      rw [mpUntruncPrefix_iff] at hpre_p
      have hp_pre := hprev_prop.2.2.1
      rw [mpUntruncPrefix_iff] at hp_pre
      rw [← hpre_p, hlz, hp_pre]
    refine ⟨hpre, ?_⟩
    rw [hpc, hpf]
    exact hprev_prop.2.2.2
  · rintro ⟨hpre, hsuf⟩
    have hpre_p : mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
        w'.prevCur (xTilde, aFull) := by
      rw [mpUntruncPrefix_iff] at hpre ⊢
      rw [← layerZeroOf_prevCur, ← runModSlice_prevCur (hj := hj), hpre]
    have hc_pf : w'.prevFinal.IsFinalConsistent := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hpair := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x aFull j
      (by omega) w'.prevCur w'.prevFinal).mp ⟨hb.prevCur, hc_pf, hpre_p, hsuf⟩
    have hpf : w'.prevFinal = prev.2 := congrArg Prod.snd hpair
    have hlz : MPState.liftStart prev.2 (B.bridge ⟨j + 1, hj⟩ (prev.2.curV (Fin.last j))) =
        layerZeroOf ell w' := by
      rw [← hpf]
      ext t
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [MPState.liftStart_starts, MPState.prevFinal_curV, layerZeroOf_starts,
            Fin.snoc_last]
          exact (hb.2 (Fin.last j)).symm
        · simp only [MPState.liftStart_starts, MPState.prevFinal_starts, layerZeroOf_starts,
            Fin.snoc_castSucc]
      · rfl
      · rfl
      · rfl
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [MPState.liftStart_curV, MPState.prevFinal_curV, layerZeroOf_curV,
            Fin.snoc_last]
          exact (hb.2 (Fin.last j)).symm
        · simp only [MPState.liftStart_curV, MPState.prevFinal_starts, layerZeroOf_curV,
            Fin.snoc_castSucc]
      · rfl
      · rfl
    rw [runModHybrid_succ_eq]
    dsimp only
    rw [hlz]
    exact hpre

/-- Generalized **Claim 6 (`claim:probab-B-connection`, `multi-pass-transfer.tex:313-336`)** with an
arbitrary suffix predicate `Q : X × (Fin (T - i) → A) → Prop`:
`Pr_{(xTilde, a_pref), (x, a_suf)}[B_{> i} reaches w' ∧ Q (x, a_suf)] =
  Pr[v_{j-1} ⇝ w'] · Pr[w'.prevCur ⇝ w'.prevFinal ∧ Q]`. -/
theorem mpSubBP_prob_and_eq [Nonempty A] (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j + 1 < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hb : MPState.BridgeCompat B hj w')
    (Q : X × (Fin (T - i) → A) → Prop) :
    unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
        (mpSubBP B M k_ext r_ext ell ell_sigv (j + 2) (by omega) i hi q.1.1 q.1.2).passStart
          M q.2.1 q.2.2 ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ =
          some ⟨⟨j + 1, Nat.lt_succ_self (j + 1)⟩, w'⟩ ∧ Q q.2) =
      unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w') *
        unifProb (fun p : X × (Fin T → A) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
            w'.prevCur w'.prevFinal p ∧ Q (p.1, (streamSplitEquiv hi A p.2).2)) := by
  classical
  let eSplit := streamSplitEquiv hi A
  let P₁ : X × (Fin i → A) → Prop := fun p₁ =>
    mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w'
      (p₁.1, eSplit.symm (p₁.2, fun _ => Classical.arbitrary A))
  let P₂ : X × (Fin (T - i) → A) → Prop := fun p₂ =>
    mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
      w'.prevCur w'.prevFinal (p₂.1, eSplit.symm (fun _ => Classical.arbitrary A, p₂.2)) ∧ Q p₂
  have h1 : unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w') =
      unifProb P₁ := by
    let e : (X × (Fin i → A)) × (Fin (T - i) → A) ≃ X × (Fin T → A) :=
      (Equiv.prodAssoc X (Fin i → A) (Fin (T - i) → A)).trans
        (Equiv.prodCongrRight fun _ => eSplit.symm)
    rw [← unifProb_equiv e]
    have hcongr : unifProb (fun q : (X × (Fin i → A)) × (Fin (T - i) → A) =>
          mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w' (e q)) =
        unifProb (fun q : (X × (Fin i → A)) × (Fin (T - i) → A) => P₁ q.1) := by
      refine unifProb_congr fun q => ?_
      exact mpUntruncPrefix_prefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w' q.1.1 _ _
        (fun t ht => by
          simp only [eSplit, Equiv.prodAssoc_apply]
          rw [streamSplitEquiv_symm_lt hi A _ _ t ht, streamSplitEquiv_symm_lt hi A _ _ t ht])
    rw [hcongr, unifProb_fst (E₁ := P₁)]
  have h2 : unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
          w'.prevCur w'.prevFinal p ∧ Q (p.1, (eSplit p.2).2)) =
      unifProb P₂ := by
    let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
      ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
        (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
    rw [← unifProb_equiv e]
    have hcongr : unifProb (fun q : (Fin i → A) × (X × (Fin (T - i) → A)) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
            w'.prevCur w'.prevFinal (e q) ∧ Q ((e q).1, (eSplit (e q).2).2)) =
        unifProb (fun q : (Fin i → A) × (X × (Fin (T - i) → A)) => P₂ q.2) := by
      refine unifProb_congr fun q => and_congr ?_ ?_
      · exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
          w'.prevCur w'.prevFinal q.2.1 _ _
          (fun t ht => by
            simp only [eSplit, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
              Prod.swap_prod_mk, Prod.fst_swap]
            rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])
      · have hsnd : (eSplit (e q).2).2 = q.2.2 := by
          simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
            Equiv.prodCongrRight_apply, Prod.swap_prod_mk, Prod.fst_swap, Equiv.apply_symm_apply]
        rw [hsnd]; rfl
    rw [hcongr, unifProb_snd (E₂ := P₂)]
  rw [h1, h2, ← unifProb_prod_and P₁ P₂]
  refine unifProb_congr fun q => ?_
  rw [mpSubBP_passStart_iff_untrunc B M k_ext r_ext ell ell_sigv j hj i hi q.1.1 q.2.1 q.1.2 q.2.2
    w' hb, and_assoc]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact mpUntruncPrefix_prefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w' q.1.1 _ _
      (fun t ht => by
        dsimp only [eSplit]
        rw [streamSplitEquiv_symm_lt hi A _ _ t ht, streamSplitEquiv_symm_lt hi A _ _ t ht])
  · exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
      w'.prevCur w'.prevFinal q.2.1 _ _
      (fun t ht => by
        dsimp only [eSplit]
        rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])

/-- **Claim 6 (`claim:probab-B-connection`, `multi-pass-transfer.tex:313-336`)**:
`Pr[B_{> i} reaches w'] = Pr[v_{j-1} ⇝ w'] · Pr[w'.prevCur ⇝ w'.prevFinal]`. -/
theorem claim_probab_B_connection [Nonempty A] (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j + 1 < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hb : MPState.BridgeCompat B hj w') :
    unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
        (mpSubBP B M k_ext r_ext ell ell_sigv (j + 2) (by omega) i hi q.1.1 q.1.2).passStart
          M q.2.1 q.2.2 ⟨j + 1, Nat.lt_succ_self (j + 1)⟩ =
          some ⟨⟨j + 1, Nat.lt_succ_self (j + 1)⟩, w'⟩) =
      unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi w') *
        unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
          w'.prevCur w'.prevFinal) := by
  have h := mpSubBP_prob_and_eq B M k_ext r_ext ell ell_sigv j hj i hi w' hb (fun _ => True)
  simpa only [and_true] using h

end SubBP

end

end Papers.arxiv_2310_08070
