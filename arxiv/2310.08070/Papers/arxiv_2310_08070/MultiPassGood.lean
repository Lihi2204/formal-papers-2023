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

public import Papers.arxiv_2310_08070.MultiPassSubprogram
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Good Events and Subprogram Flatness (`arXiv:2310.08070`)

This module formalizes the global multi-pass good event `mpGoodEvent`, the outer strong-induction
hypothesis `MPOuterIH`, the internal-randomness-independent subprogram good event `mpSubGoodEvent`
(`multi-pass-transfer.tex`, Section 5.2.2), `claim_multi_transfer_Gv_useful`, and the pass-`0`
suffix good event `mpPass0_exists_good`.

## Main definitions

- `mpGoodEvent`: global multi-pass good event for a `q`-pass `BridgedBP`.
- `MPOuterIH`: outer strong-induction hypothesis on `m`-pass `BridgedBP` programs (`2 ≤ m`).
- `MPSubHistoryCompat`, `mpSubGoodEvent`: subprogram good event `G_{w'}` independent of
  `(xTilde, a_pref)`.
- `mpPass0SuffixBP`: one-pass suffix subprogram of pass `0` for base transfer (`j = 0`).

## Main results

- `mpGoodEvent_flat_bounds`: `L₂` and `L_∞` posterior flatness of `mpGoodEvent` at every reachable
  original final vertex.
- `claim_multi_transfer_Gv_useful`: `L_∞` flatness of `(w' ⇝ w) ∧ G_{w'}`
  (`multi-pass-transfer.tex`, `claim:multi-transfer-Gv-useful`).
- `mpGoodEvent_subBP_implies_mpSubGoodEvent`: `mpGoodEvent` on `mpSubBP` implies `mpSubGoodEvent`.
- `mpPass0_exists_good`: pass-`0` GRT suffix good event with failure `≤ 2^(-90 ℓ)`.
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Structural Helper Lemmas on `MPState`, `mpReachFull`, and `runModSlice` -/

theorem MPState.projCur_isFinalConsistent {V : Type*} {chCap cbCap : ℕ → ℕ} :
    ∀ {j : ℕ} (v : MPState V chCap cbCap j), v.IsFinalConsistent →
      ∀ (t : ℕ) (ht : t ≤ j), (v.projCur t ht).IsFinalConsistent
  | 0, _, _, 0, _ => ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | j + 1, v, hc, t, ht => by
    by_cases h : t = j + 1
    · subst h; rw [MPState.projCur_self]; exact hc
    · rw [MPState.projCur_le v t (by omega)]
      have hpc : v.prevCur.IsFinalConsistent :=
        ⟨fun s => hc.1 s.castSucc, fun s => hc.2.1 s.castSucc, fun s => hc.2.2 s.castSucc⟩
      exact MPState.projCur_isFinalConsistent v.prevCur hpc t (by omega)

theorem MPState.projCur_bridgeCompat {q T : ℕ} {V A X : Type*} {chCap cbCap : ℕ → ℕ}
    {B : BridgedBP q T V A X} :
    ∀ {j : ℕ} {hj : j < q} (v : MPState V chCap cbCap j), MPState.BridgeCompat B hj v →
      ∀ (t : ℕ) (ht : t ≤ j), MPState.BridgeCompat B (lt_of_le_of_lt ht hj) (v.projCur t ht)
  | 0, _, _, hb, 0, _ => hb
  | j + 1, _, v, hb, t, ht => by
    by_cases h : t = j + 1
    · subst h; rw [MPState.projCur_self]; exact hb
    · rw [MPState.projCur_le v t (by omega)]
      exact MPState.projCur_bridgeCompat v.prevCur hb.prevCur t (by omega)

theorem MPState.projCur_curV_last {V : Type*} {chCap cbCap : ℕ → ℕ} :
    ∀ {j : ℕ} (v : MPState V chCap cbCap j) (t : ℕ) (ht : t ≤ j),
      (v.projCur t ht).curV (Fin.last t) = v.curV ⟨t, Nat.lt_succ_of_le ht⟩
  | 0, _, 0, _ => rfl
  | j + 1, v, t, ht => by
    by_cases h : t = j + 1
    · subst h; rw [MPState.projCur_self]; rfl
    · rw [MPState.projCur_le v t (by omega)]
      exact MPState.projCur_curV_last v.prevCur t (by omega)

theorem MPState.projCur_starts {V : Type*} {chCap cbCap : ℕ → ℕ} :
    ∀ {j : ℕ} (v : MPState V chCap cbCap j) (t : ℕ) (ht : t ≤ j) (s : Fin (t + 1)),
      (v.projCur t ht).starts s = v.starts ⟨s.val, by omega⟩
  | 0, _, t, ht, s => by
    obtain rfl : t = 0 := by omega
    rfl
  | j + 1, v, t, ht, s => by
    by_cases h : t = j + 1
    · subst h; simp only [MPState.projCur_self]
    · rw [MPState.projCur_le v t (by omega)]
      exact MPState.projCur_starts v.prevCur t (by omega) s

theorem MPState.projCur_trans {V : Type*} {chCap cbCap : ℕ → ℕ} :
    ∀ {j : ℕ} (v : MPState V chCap cbCap j) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2j : t₂ ≤ j),
      (v.projCur t₂ h2j).projCur t₁ h12 = v.projCur t₁ (le_trans h12 h2j)
  | 0, _, t₁, t₂, h12, h2j => by
    obtain rfl : t₁ = 0 := by omega
    obtain rfl : t₂ = 0 := by omega
    rfl
  | j + 1, v, t₁, t₂, h12, h2j => by
    by_cases h : t₂ = j + 1
    · subst h; simp only [MPState.projCur_self]
    · rw [MPState.projCur_le v t₂ (by omega), MPState.projCur_le v t₁ (by omega)]
      exact MPState.projCur_trans v.prevCur h12 (by omega)

theorem mpReachFull_implies_prevCur {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ)
    (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (p : X × (Fin T → A))
    (hr : mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj k hk u p) :
    mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) k hk u.prevCur p := by
  rcases hr with ⟨hb, hf⟩
  rw [mpReachFullCore_succ_pass] at hf
  refine ⟨hb.prevCur, ?_⟩
  have hpc := mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j hj k hk u p hf.2
  cases j with
  | zero =>
    exact (mpReachFullCore_zero_pass B.step M k_ext r_ext ell ell_sigv k hk _ u.prevCur p).mpr hpc
  | succ j' =>
    rw [mpReachFullCore_succ_pass]
    have hprev := ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv j' (by omega)
      T le_rfl u.prevFinal p).mp hf.1).1
    exact ⟨hprev, hpc⟩

theorem runModSlice_congr_d {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A)
    {d₁ d₂ : ℕ} (h1 : s + d₁ ≤ T) (h2 : s + d₂ ≤ T) (heq : d₁ = d₂) :
    runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a d₁ h1 =
      runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a d₂ h2 := by
  subst heq; rfl

theorem runModSlice_congr_s {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q)
    {s₁ s₂ : ℕ} (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A)
    (d : ℕ) (h1 : s₁ + d ≤ T) (h2 : s₂ + d ≤ T) (heq : s₁ = s₂) :
    runModSlice step M k_ext r_ext ell ell_sigv j hj s₁ u₀ x a d h1 =
      runModSlice step M k_ext r_ext ell ell_sigv j hj s₂ u₀ x a d h2 := by
  subst heq; rfl

theorem runModSlice_add {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A)
    (d₁ : ℕ) :
    ∀ (d₂ : ℕ) (hd : s + (d₁ + d₂) ≤ T),
      runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a (d₁ + d₂) hd =
        runModSlice step M k_ext r_ext ell ell_sigv j hj (s + d₁)
          (runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a d₁ (by omega))
          x a d₂ (by omega) := by
  intro d₂
  induction d₂ with
  | zero =>
    intro hd
    rw [runModSlice_zero]
    exact runModSlice_congr_d step M k_ext r_ext ell ell_sigv j hj s u₀ x a hd (by omega)
      (Nat.add_zero d₁)
  | succ d₂ ih =>
    intro hd
    have h1 := runModSlice_congr_d step M k_ext r_ext ell ell_sigv j hj s u₀ x a hd (by omega)
      (show d₁ + (d₂ + 1) = (d₁ + d₂) + 1 by omega)
    rw [h1, runModSlice_succ, runModSlice_succ, ih (by omega)]
    have hidx : s + (d₁ + d₂) = s + d₁ + d₂ := by omega
    simp only [hidx]

theorem mpUntruncSuffix_of_reachFull_and_prefix {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ)
    (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' w : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A))
    (hsh : MPState.SameHistory w' w)
    (hpre : mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w' p)
    (hrw : mpReachPassCore B.step M k_ext r_ext ell ell_sigv j hj T le_rfl w p) :
    mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w p := by
  have htot := mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j hj T
    le_rfl w p hrw
  have hlz : layerZeroOf ell w = layerZeroOf ell w' := by
    ext t
    · exact congrFun hsh.1.symm t
    · exact congrFun hsh.2.1.symm t
    · exact congrArg Fin.val (congrFun hsh.2.2.1.symm t)
    · exact congrArg Fin.val (congrFun hsh.2.2.2.symm t)
    · exact congrFun hsh.1.symm t
    · rfl
    · rfl
  rw [mpUntruncPrefix_iff] at htot hpre
  rw [mpUntruncSuffix_iff]
  have h1 := runModSlice_add B.step M k_ext r_ext ell ell_sigv j hj 0 (layerZeroOf ell w') p.1 p.2
    i (T - i) (by omega)
  have h2 := runModSlice_congr_s B.step M k_ext r_ext ell ell_sigv j hj
    (runModSlice B.step M k_ext r_ext ell ell_sigv j hj 0 (layerZeroOf ell w') p.1 p.2 i (by omega))
    p.1 p.2 (T - i) (by omega) (by omega) (Nat.zero_add i)
  have h3 := runModSlice_congr_d B.step M k_ext r_ext ell ell_sigv j hj 0 (layerZeroOf ell w')
    p.1 p.2 (by omega) (by omega) (show i + (T - i) = T by omega)
  rw [← hpre, ← h2, ← h1, h3, ← hlz, htot]

theorem runModHybrid_projCur {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ)
    (i : ℕ) (hi : i ≤ T) (xTilde x : X) (a : Fin T → A) :
    ∀ (τ₂ : ℕ) (h2 : τ₂ < q) (τ₁ : ℕ) (h12 : τ₁ ≤ τ₂),
      (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a τ₂ h2).1.projCur τ₁ h12 =
        (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a τ₁
          (lt_of_le_of_lt h12 h2)).1 := by
  intro τ₂
  induction τ₂ with
  | zero =>
    intro h2 τ₁ h12
    have h0 : τ₁ = 0 := by omega
    subst h0; rw [MPState.projCur_self]
  | succ τ₂ ih =>
    intro h2 τ₁ h12
    by_cases heq : τ₁ = τ₂ + 1
    · subst heq; rw [MPState.projCur_self]
    · rw [MPState.projCur_le _ τ₁ (by omega)]
      have hstep : (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a (τ₂ + 1) h2).1.prevCur
          = (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a τ₂ (by omega)).1 := by
        set res := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a (τ₂ + 1) h2
        set prev := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a τ₂ (by omega)
        have hres := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a
          (τ₂ + 1) h2 res.1 res.2).mpr rfl
        have hpre_prev : mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv τ₂ (by omega) i hi
            res.1.prevCur (xTilde, a) := by
          have hpre := hres.2.2.1
          rw [mpUntruncPrefix_iff] at hpre ⊢
          rw [← layerZeroOf_prevCur, ← runModSlice_prevCur (hj := h2), hpre]
        have hprev_prop := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a
          τ₂ (by omega) prev.1 prev.2).mpr rfl
        have hres1_eq : res.1 = runModSlice B.step M k_ext r_ext ell ell_sigv (τ₂ + 1) h2 0
            (MPState.liftStart prev.2 (B.bridge ⟨τ₂ + 1, h2⟩ (prev.2.curV (Fin.last τ₂))))
            xTilde a i (by omega) := by
          rw [show res = runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a (τ₂ + 1) h2
            from rfl, runModHybrid_succ_eq]
        have hsh_p : MPState.SameHistory prev.1 prev.2 := by
          have h := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv τ₂ (by omega) i
            prev.1 x a (T - i) (by omega)
          rwa [hprev_prop.2.2.2] at h
        have hsh1 := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv (τ₂ + 1) h2 0
          (MPState.liftStart prev.2 (B.bridge ⟨τ₂ + 1, h2⟩ (prev.2.curV (Fin.last τ₂))))
          xTilde a i (by omega)
        rw [← hres1_eq] at hsh1
        have hlz : layerZeroOf ell res.1.prevCur = layerZeroOf ell prev.1 := by
          ext t
          · simp only [layerZeroOf_starts, MPState.prevCur_starts]
            rw [← congrFun hsh1.1 t.castSucc, MPState.liftStart_starts, Fin.snoc_castSucc]
            exact congrFun hsh_p.1.symm t
          · simp only [layerZeroOf_ends, MPState.prevCur_ends]
            rw [← congrFun hsh1.2.1 t.castSucc, MPState.liftStart_ends,
              hprev_prop.2.1.1 t, ← hsh_p.2.1]
          · simp only [layerZeroOf_endCh, MPState.prevCur_endCh]
            rw [← congrFun hsh1.2.2.1 t.castSucc, MPState.liftStart_endCh,
              hprev_prop.2.1.2.1 t, ← hsh_p.2.2.1]
          · simp only [layerZeroOf_endCb, MPState.prevCur_endCb]
            rw [← congrFun hsh1.2.2.2 t.castSucc, MPState.liftStart_endCb,
              hprev_prop.2.1.2.2 t, ← hsh_p.2.2.2]
          · simp only [layerZeroOf_curV, MPState.prevCur_starts]
            rw [← congrFun hsh1.1 t.castSucc, MPState.liftStart_starts, Fin.snoc_castSucc]
            exact congrFun hsh_p.1.symm t
          · rfl
          · rfl
        have hp_pre := hprev_prop.2.2.1
        rw [mpUntruncPrefix_iff] at hpre_prev hp_pre
        rw [← hpre_prev, hlz, hp_pre]
      rw [hstep]
      exact ih (by omega) τ₁ (by omega)

/-! ### Global Multi-Pass Good Event (`mpGoodEvent`) and Flatness Bounds -/

/-- The canonical global multi-pass good event for a `q`-pass `BridgedBP` (`1 ≤ q`):
the input survives all `q` truncated passes to a final-consistent state whose posterior at every
pass `t < q` is neither a significant state nor a significant value. -/
@[expose] def mpGoodEvent {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (hq : 1 ≤ q) (p : X × (Fin T → A)) : Prop :=
  ∃ v : MPState V (mpChCap ell) (mpCbCap ell) (q - 1),
    v.IsFinalConsistent ∧
    mpReachFull B M k_ext r_ext ell ell_sigv (q - 1) (by omega) T le_rfl v p ∧
    (∀ t : Fin q,
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t.val (by omega)
        T le_rfl (v.projCur t.val (by omega)))) <
        (2 : ℝ) ^ (mpEllS ell t.val) * (Fintype.card X : ℝ)⁻¹ ∧
      condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t.val (by omega)
        T le_rfl (v.projCur t.val (by omega))) p.1 <
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹)

/-- Helper: `q * 2^(2 * mpEllS ell (q - 1) - ell_sigv) ≤ 1 / 2` for `q ≥ 2`, `ell ≥ 15`, and
`ell * 100^(3^(q - 1)) ≤ ell_sigv`. -/
theorem mp_sigv_tail_le_half {q : ℕ} {ell ell_sigv : ℝ}
    (hq : 2 ≤ q) (hell : 15 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv) :
    (q : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell (q - 1) - ell_sigv) ≤ 1 / 2 := by
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
    calc (1000000 : ℝ) = (100 : ℝ) ^ 3 := by norm_num
      _ ≤ (100 : ℝ) ^ (3 ^ (q - 1)) :=
          pow_le_pow_right₀ (by norm_num) (by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have hsigv_big : 1000000 * ell ≤ ell_sigv := by nlinarith
  have hq_le_pow : (q : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
    have hnat : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
    calc (q : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (2 : ℝ) ^ (q : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hq_le_sigv : (q : ℝ) ≤ (1 / 4 : ℝ) * ell_sigv := by
    have htower := sixtyfour_q_pow_le_hundred_tower q hq
    have hq4 : (q : ℝ) ≤ 64 * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1) := by
      have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
      have h3 : (q : ℝ) ≤ (q : ℝ) ^ (4 * q) := by
        exact_mod_cast Nat.le_self_pow (by omega) q
      nlinarith
    nlinarith
  have hS_le : 2 * mpEllS ell (q - 1) ≤ (1 / 50 : ℝ) * ell_sigv := by
    have h1 := mpEllS_eq_flat_div_100 ell (q - 1)
    rw [mpEllFlat_eq] at h1
    linarith
  calc (q : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell (q - 1) - ell_sigv)
      ≤ (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell (q - 1) - ell_sigv) :=
        mul_le_mul_of_nonneg_right hq_le_pow (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((q : ℝ) + 2 * mpEllS ell (q - 1) - ell_sigv) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

/-- `L₂` and `L_∞` posterior flatness bounds for `mpGoodEvent` at every reachable original final
vertex `v_orig`. -/
theorem mpGoodEvent_flat_bounds {q T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv : ℝ}
    (hq : 2 ≤ q) (hell : 15 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (v_orig : V)
    (hv_orig : 0 < unifProb (fun p : X × (Fin T → A) =>
      B.finalVertex M p.1 p.2 = v_orig ∧
        mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega) p)) :
    l2Norm (condDistX (fun p : X × (Fin T → A) =>
        B.finalVertex M p.1 p.2 = v_orig ∧
          mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega) p)) ≤
      (2 : ℝ) ^ (mpEllS ell (q - 1) + 1) * (Fintype.card X : ℝ)⁻¹ ∧
    linfNorm (condDistX (fun p : X × (Fin T → A) =>
        B.finalVertex M p.1 p.2 = v_orig ∧
          mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega) p)) ≤
      (2 : ℝ) ^ (ell_sigv + 1) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hqm1 : q - 1 < q := by omega
  set Ev : X × (Fin T → A) → Prop := fun p =>
    B.finalVertex M p.1 p.2 = v_orig ∧ mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega) p
  let Valid : MPState V (mpChCap ell) (mpCbCap ell) (q - 1) → Prop := fun v =>
    v.IsFinalConsistent ∧ MPState.BridgeCompat B hqm1 v ∧
    v.curV (Fin.last (q - 1)) = v_orig ∧
    ∀ t : Fin q,
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t.val t.isLt T le_rfl
        (v.projCur t.val (by omega)))) < (2 : ℝ) ^ (mpEllS ell t.val) * (Fintype.card X : ℝ)⁻¹
  let SubEv : MPState V (mpChCap ell) (mpCbCap ell) (q - 1) → X × (Fin T → A) → Prop := fun v p =>
    mpReachPassCore B.step M k_ext r_ext ell ell_sigv (q - 1) hqm1 T le_rfl v p ∧
    ∀ t : Fin q,
      condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t.val t.isLt T le_rfl
        (v.projCur t.val (by omega))) p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹
  have hfinal_eq : ∀ (v : MPState V (mpChCap ell) (mpCbCap ell) (q - 1)) (p : X × (Fin T → A)),
      mpReachFull B M k_ext r_ext ell ell_sigv (q - 1) hqm1 T le_rfl v p →
      B.finalVertex M p.1 p.2 = v.curV (Fin.last (q - 1)) := by
    intro v p hrf
    have h1 := mpReachFull_runPasses_eq B M k_ext r_ext ell ell_sigv (q - 1) hqm1 v p hrf
    have hcongr : ∀ {k₁ k₂ : ℕ} (h1 : k₁ ≤ q) (h2 : k₂ ≤ q), k₁ = k₂ →
        B.runPasses M p.1 p.2 k₁ h1 = B.runPasses M p.1 p.2 k₂ h2 := by
      rintro _ _ _ _ rfl; rfl
    rw [BridgedBP.finalVertex_eq, hcongr le_rfl (by omega : q - 1 + 1 ≤ q) (by omega)]
    exact h1
  have hEv_iff : ∀ p : X × (Fin T → A),
      Ev p ↔ ∃ v : MPState V (mpChCap ell) (mpCbCap ell) (q - 1), Valid v ∧ SubEv v p := by
    intro p
    constructor
    · rintro ⟨hfv, v, hc, hrf, hall⟩
      have hv_orig' : v.curV (Fin.last (q - 1)) = v_orig := (hfinal_eq v p hrf).symm.trans hfv
      have hpass := (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv (q - 1)
        hqm1 v hc p).mp hrf.2
      exact ⟨v, ⟨hc, hrf.1, hv_orig', fun t => (hall t).1⟩, hpass, fun t => (hall t).2⟩
    · rintro ⟨v, ⟨hc, hb, hv_orig', hl2⟩, hpass, hval⟩
      have hrf : mpReachFull B M k_ext r_ext ell ell_sigv (q - 1) hqm1 T le_rfl v p :=
        ⟨hb, (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv (q - 1) hqm1 v
          hc p).mpr hpass⟩
      exact ⟨(hfinal_eq v p hrf).trans hv_orig', v, hc, hrf, fun t => ⟨hl2 t, hval t⟩⟩
  set SV := (Finset.univ : Finset (MPState V (mpChCap ell) (mpCbCap ell) (q - 1))).filter Valid
  set S := SV.filter (fun v => 0 < unifProb (SubEv v))
  have hdisj : ∀ v₁ ∈ SV, ∀ v₂ ∈ SV, v₁ ≠ v₂ → ∀ p, ¬ (SubEv v₁ p ∧ SubEv v₂ p) := by
    intro v₁ hv₁ v₂ hv₂ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    rcases (Finset.mem_filter.mp hv₁).2 with ⟨hc1, hb1, _, _⟩
    rcases (Finset.mem_filter.mp hv₂).2 with ⟨hc2, hb2, _, _⟩
    exact hne (mpReachFull_disjoint B M k_ext r_ext ell ell_sigv (q - 1) hqm1 T le_rfl v₁ v₂ p
      ⟨hb1, (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv (q - 1) hqm1 v₁
        hc1 p).mpr h1⟩
      ⟨hb2, (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv (q - 1) hqm1 v₂
        hc2 p).mpr h2⟩)
  have hpart : unifProb Ev = ∑ v ∈ S, unifProb (SubEv v) := by
    have hall : unifProb Ev = ∑ v ∈ SV, unifProb (SubEv v) := by
      rw [← unifProb_sum_disjoint SV SubEv hdisj]
      refine unifProb_congr fun p => ?_
      rw [hEv_iff p]; simp [SV]
    rw [hall, Finset.sum_filter (s := SV)]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
  have hconv : condDistX Ev = fun x =>
      ∑ v ∈ S, (unifProb (SubEv v) / unifProb Ev) * condDistX (SubEv v) x := by
    funext x
    have hnum : unifProb (fun p => p.1 = x ∧ Ev p) =
        ∑ v ∈ S, unifProb (fun p => p.1 = x ∧ SubEv v p) := by
      have hall : unifProb (fun p => p.1 = x ∧ Ev p) =
          ∑ v ∈ SV, unifProb (fun p => p.1 = x ∧ SubEv v p) := by
        rw [← unifProb_sum_disjoint SV (fun v p => p.1 = x ∧ SubEv v p)
          (fun v₁ h1 v₂ h2 hne p ⟨⟨_, a1⟩, ⟨_, a2⟩⟩ => hdisj v₁ h1 v₂ h2 hne p ⟨a1, a2⟩)]
        refine unifProb_congr fun p => ?_
        rw [hEv_iff p]; simp only [SV, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, v, hv, hs⟩; exact ⟨v, hv, hx, hs⟩
        · rintro ⟨v, hv, hx, hs⟩; exact ⟨hx, v, hv, hs⟩
      rw [hall, Finset.sum_filter (s := SV)]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h
      · rfl
      · have h0 : unifProb (SubEv v) = 0 := le_antisymm (not_lt.mp h) (unifProb_nonneg _)
        exact le_antisymm ((unifProb_mono fun _ hp => hp.2).trans (le_of_eq h0)) (unifProb_nonneg _)
    apply mul_right_cancel₀ (ne_of_gt hv_orig)
    rw [condDistX_mul_prob, hnum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← condDistX_mul_prob]
    field_simp [ne_of_gt hv_orig]
  have hper_v : ∀ v ∈ S,
      l2Norm (condDistX (SubEv v)) ≤
        (2 : ℝ) ^ (mpEllS ell (q - 1) + 1) * (Fintype.card X : ℝ)⁻¹ ∧
      linfNorm (condDistX (SubEv v)) ≤
        (2 : ℝ) ^ (ell_sigv + 1) * (Fintype.card X : ℝ)⁻¹ := by
    intro v hv
    have hv_SV : v ∈ SV := (Finset.mem_filter.mp hv).1
    have hpos_v : 0 < unifProb (SubEv v) := (Finset.mem_filter.mp hv).2
    rcases (Finset.mem_filter.mp hv_SV).2 with ⟨_, _, _, hl2_all⟩
    set Rlast := mpReachPassCore B.step M k_ext r_ext ell ell_sigv (q - 1) hqm1 T le_rfl v
    set Plast := condDistX Rlast
    have hRlast_pos : 0 < unifProb Rlast := lt_of_lt_of_le hpos_v (unifProb_mono fun _ h => h.1)
    have hPlast_l2 : l2Norm Plast < (2 : ℝ) ^ (mpEllS ell (q - 1)) * (Fintype.card X : ℝ)⁻¹ := by
      have h := hl2_all ⟨q - 1, hqm1⟩
      simpa only [MPState.projCur_self] using h
    let keep : X → Prop := fun x =>
      ∀ t : Fin q,
        condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t.val t.isLt T le_rfl
          (v.projCur t.val (by omega))) x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹
    have hdrop : massOf (fun x => ¬ keep x) Plast ≤ 1 / 2 := by
      let Q : Fin (q - 1) → X → ℝ := fun t =>
        condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t.val (by omega) T le_rfl
          (v.projCur t.val (by omega)))
      have hQ_l2 : ∀ t : Fin (q - 1),
          l2Norm (Q t) ≤ (2 : ℝ) ^ (mpEllS ell (q - 1)) * (Fintype.card X : ℝ)⁻¹ := by
        intro t
        have ht := hl2_all ⟨t.val, by omega⟩
        refine (le_of_lt ht).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mpEllS_mono (by linarith) (by omega)))
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
      have h1 := claim_v1_sig_value_stop (X := X) (j := q) (ell_s := mpEllS ell (q - 1))
        (ell_sigv := ell_sigv) (by omega) (condDistX_nonneg _) Q (fun _ => condDistX_nonneg _)
        (le_of_lt hPlast_l2) hQ_l2
      have hmono : massOf (fun x => ¬ keep x) Plast ≤
          massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Plast x ∨
            ∃ t : Fin (q - 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Q t x) Plast := by
        refine massOf_mono (fun x hx => ?_) (condDistX_nonneg _)
        simp only [keep, not_forall, not_lt] at hx
        rcases hx with ⟨t, ht⟩
        by_cases hlast : t.val = q - 1
        · left
          have ht' : t = ⟨q - 1, hqm1⟩ := Fin.ext hlast
          subst ht'
          simpa only [Plast, Rlast, MPState.projCur_self] using ht
        · right
          exact ⟨⟨t.val, by omega⟩, ht⟩
      exact (hmono.trans h1).trans (mp_sigv_tail_le_half hq hell hsigv_lo)
    have hkeep_ge : (1 / 2 : ℝ) ≤ massOf keep Plast := by
      have htot := massOf_add_compl keep Plast
      rw [sum_condDistX hRlast_pos] at htot
      linarith
    have hSub_ge : (1 / 2 : ℝ) * unifProb Rlast ≤ unifProb (SubEv v) := by
      have hc : unifProb (SubEv v) = unifProb (fun p => Rlast p ∧ keep p.1) := rfl
      rw [hc, unifProb_and_of_X_pred_massOf Rlast keep]
      nlinarith [le_of_lt hRlast_pos]
    have hpt : ∀ x : X, condDistX (SubEv v) x ≤ if keep x then 2 * Plast x else 0 := by
      intro x
      by_cases hkx : keep x
      · simp only [hkx, ↓reduceIte]
        rw [condDistX_eq_div_unifProb]
        have hnum : unifProb (fun p => p.1 = x ∧ SubEv v p) ≤
            unifProb (fun p => p.1 = x ∧ Rlast p) :=
          unifProb_mono fun _ h => ⟨h.1, h.2.1⟩
        calc unifProb (fun p => p.1 = x ∧ SubEv v p) / unifProb (SubEv v)
            ≤ unifProb (fun p => p.1 = x ∧ Rlast p) / ((1 / 2 : ℝ) * unifProb Rlast) :=
              div_le_div₀ (unifProb_nonneg _) hnum (by positivity) hSub_ge
          _ = 2 * Plast x := by
              rw [show Plast x = unifProb (fun p => p.1 = x ∧ Rlast p) / unifProb Rlast from
                condDistX_eq_div_unifProb _ x]
              field_simp [ne_of_gt hRlast_pos]
      · simp only [hkx, ↓reduceIte]
        have h0 : unifProb (fun p => p.1 = x ∧ SubEv v p) = 0 := by
          rw [unifProb_eq_zero_iff]
          rintro p ⟨hp1, _, hkp⟩
          exact hkx (hp1 ▸ hkp)
        rw [condDistX_eq_div_unifProb, h0, zero_div]
    constructor
    · calc l2Norm (condDistX (SubEv v))
          ≤ l2Norm (fun x => 2 * Plast x) := by
            refine l2Norm_mono (condDistX_nonneg _) fun x => (hpt x).trans ?_
            split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (condDistX_nonneg _ _)]
        _ = 2 * l2Norm Plast := l2Norm_const_mul (by norm_num) Plast
        _ ≤ 2 * ((2 : ℝ) ^ (mpEllS ell (q - 1)) * (Fintype.card X : ℝ)⁻¹) := by linarith
        _ = (2 : ℝ) ^ (mpEllS ell (q - 1) + 1) * (Fintype.card X : ℝ)⁻¹ := by
            rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
    · rw [linfNorm_le_iff]
      intro x
      rw [abs_of_nonneg (condDistX_nonneg _ _)]
      refine (hpt x).trans ?_
      by_cases hkx : keep x
      · simp only [hkx, ↓reduceIte]
        have hlast_x : Plast x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ := by
          have h := hkx ⟨q - 1, hqm1⟩
          simpa only [Plast, Rlast, MPState.projCur_self] using h
        calc 2 * Plast x
            ≤ 2 * ((2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) := by linarith
          _ = (2 : ℝ) ^ (ell_sigv + 1) * (Fintype.card X : ℝ)⁻¹ := by
              rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
      · simp only [hkx, ↓reduceIte]; positivity
  have hw_nn : ∀ v ∈ S, 0 ≤ unifProb (SubEv v) / unifProb Ev := fun v _ =>
    div_nonneg (unifProb_nonneg _) (le_of_lt hv_orig)
  have hw_sum : ∑ v ∈ S, unifProb (SubEv v) / unifProb Ev = 1 := by
    rw [← Finset.sum_div, ← hpart, div_self (ne_of_gt hv_orig)]
  rw [hconv]
  exact ⟨l2Norm_convex_combo_le S _ _ hw_nn hw_sum fun v hv => (hper_v v hv).1,
    linfNorm_convex_combo_le S _ _ hw_nn hw_sum fun v hv => (hper_v v hv).2⟩

/-! ### Outer Strong-Induction Hypothesis and Subprogram Good Events `G_{w'}` -/

/-- Outer inductive hypothesis for `m`-pass bridged programs (`2 ≤ m`) over vertex types in universe
`u`: the concrete good event `mpGoodEvent` fails with probability at most `2^(-(ell / 2^m))`. -/
@[expose] def MPOuterIH.{u} {A X : Type*} [Fintype A] [Fintype X]
    (m : ℕ) (M : A → X → ℤˣ) (k_ext ell_ext r_ext : ℝ) : Prop :=
  ∀ (T : ℕ) (V : Type u) [Fintype V] (B : BridgedBP m T V A X) (ell ell_sigv r_len : ℝ)
    (hm : 2 ≤ m),
    1 ≤ r_len → 4 * r_len ≤ r_ext → 3 * r_len + 12 ≤ ell →
    ell * (100 : ℝ) ^ (3 ^ (m - 1)) ≤ ell_sigv →
    10 * (m : ℝ) * ell_sigv ≤ ell_ext →
    10 * (m : ℝ) * (100 : ℝ) ^ (3 ^ (m - 1)) * ell ≤ k_ext →
    (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (m : ℝ) ^ (4 * m))) →
    (T : ℝ) ≤ (2 : ℝ) ^ r_len →
    unifProb (fun p : X × (Fin T → A) =>
      ¬ mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega : 1 ≤ m) p) ≤
      (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ m))

/-- History compatibility between a layer-`i` pass-`(j' + 1)` state `w'` of the original modified
program and a layer-`(T - i)` state `v_sub` of the `(j' + 2)`-pass subprogram `B_{> i}`:
every pass `t < j' + 2` starts at `some ⟨t, w'.projCur t _⟩`. -/
@[expose] def MPSubHistoryCompat {V : Type*} {ell ell' : ℝ} {j' : ℕ}
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1))
    (v_sub : MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell') (j' + 1)) : Prop :=
  ∀ t : Fin (j' + 2),
    v_sub.starts t = some ⟨t, w'.projCur t.val (Nat.le_of_lt_succ t.isLt)⟩

/-- The internal-randomness-independent subprogram good event `G_{w'}` for pass `j' + 1`
(`j' + 2 < q`, `multi-pass-transfer.tex`, Section 5.2.2). Depends ONLY on `B.step` and `(x, a_suf)`
— manifestly independent of `(xTilde, a_pref)`. -/
@[expose] def mpSubGoodEvent {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j' : ℕ) (hj : j' + 2 < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1))
    (p_suf : X × (Fin (T - i) → A)) : Prop :=
  let ell' := (2 : ℝ) ^ (j' + 5) * mpEllFlat ell (j' + 1)
  let ell_g := mpEllGood ell (j' + 1)
  let subStep := mpSubStep step M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
  ∃ v_sub : MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell') (j' + 1),
    MPSubHistoryCompat w' v_sub ∧
    v_sub.IsFinalConsistent ∧
    mpReachPassCore subStep M k_ext r_ext ell' ell_g (j' + 1) (Nat.lt_succ_self (j' + 1))
      (T - i) le_rfl v_sub p_suf ∧
    (∀ t : Fin (j' + 2),
      l2Norm (condDistX (mpReachPassCore subStep M k_ext r_ext ell' ell_g t.val t.isLt
        (T - i) le_rfl (v_sub.projCur t.val (Nat.le_of_lt_succ t.isLt)))) <
        (2 : ℝ) ^ (mpEllS ell' t.val) * (Fintype.card X : ℝ)⁻¹ ∧
      condDistX (mpReachPassCore subStep M k_ext r_ext ell' ell_g t.val t.isLt
        (T - i) le_rfl (v_sub.projCur t.val (Nat.le_of_lt_succ t.isLt))) p_suf.1 <
        (2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹)

/-- Pairwise disjointness of `mpSubGoodEvent` witnesses `v_sub` sharing `MPSubHistoryCompat w'`
and `IsFinalConsistent`. -/
theorem mpSubGoodEvent_disjoint {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j' : ℕ) (hj : j' + 2 < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1)) :
    let ell' := (2 : ℝ) ^ (j' + 5) * mpEllFlat ell (j' + 1)
    let ell_g := mpEllGood ell (j' + 1)
    let subStep := mpSubStep step M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
    ∀ (v₁ v₂ : MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell') (j' + 1))
      (p_suf : X × (Fin (T - i) → A)),
      MPSubHistoryCompat w' v₁ → v₁.IsFinalConsistent →
      MPSubHistoryCompat w' v₂ → v₂.IsFinalConsistent →
      mpReachPassCore subStep M k_ext r_ext ell' ell_g (j' + 1) (Nat.lt_succ_self (j' + 1))
        (T - i) le_rfl v₁ p_suf →
      mpReachPassCore subStep M k_ext r_ext ell' ell_g (j' + 1) (Nat.lt_succ_self (j' + 1))
        (T - i) le_rfl v₂ p_suf →
      v₁ = v₂ := by
  dsimp only
  set ell' := (2 : ℝ) ^ (j' + 5) * mpEllFlat ell (j' + 1)
  set ell_g := mpEllGood ell (j' + 1)
  set subStep := mpSubStep step M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
  intro v₁ v₂ p_suf hcomp1 hc1 hcomp2 hc2 hr1 hr2
  have hproj : ∀ (τ : ℕ) (hτ : τ ≤ j' + 1), v₁.projCur τ hτ = v₂.projCur τ hτ := by
    intro τ
    induction τ with
    | zero =>
      intro h0
      have hst : (v₁.projCur 0 h0).starts = (v₂.projCur 0 h0).starts := by
        funext s
        rw [MPState.projCur_starts v₁ 0 h0 s, MPState.projCur_starts v₂ 0 h0 s,
          hcomp1 ⟨s.val, by omega⟩, hcomp2 ⟨s.val, by omega⟩]
      have hsh : MPState.SameHistory (v₁.projCur 0 h0) (v₂.projCur 0 h0) :=
        ⟨hst, funext fun t => Fin.elim0 t, funext fun t => Fin.elim0 t, funext fun t => Fin.elim0 t⟩
      exact mpReachPassCore_disjoint subStep M k_ext r_ext ell' ell_g 0 (Nat.zero_lt_succ _)
        (T - i) le_rfl _ _ p_suf hsh
        (mpReachPassCore_implies_projCur subStep M k_ext r_ext ell' ell_g (j' + 1)
          (Nat.lt_succ_self (j' + 1)) 0 h0 (T - i) le_rfl v₁ p_suf hr1)
        (mpReachPassCore_implies_projCur subStep M k_ext r_ext ell' ell_g (j' + 1)
          (Nat.lt_succ_self (j' + 1)) 0 h0 (T - i) le_rfl v₂ p_suf hr2)
    | succ τ ih =>
      intro hτ
      have hprev := ih (Nat.le_of_succ_le hτ)
      have hc1_s := MPState.projCur_isFinalConsistent v₁ hc1 (τ + 1) hτ
      have hc2_s := MPState.projCur_isFinalConsistent v₂ hc2 (τ + 1) hτ
      have hp1 : (v₁.projCur (τ + 1) hτ).prevCur = v₁.projCur τ (Nat.le_of_succ_le hτ) := by
        have h1 := MPState.projCur_le (v₁.projCur (τ + 1) hτ) τ le_rfl
        rw [MPState.projCur_self] at h1
        rw [← h1, MPState.projCur_trans]
      have hp2 : (v₂.projCur (τ + 1) hτ).prevCur = v₂.projCur τ (Nat.le_of_succ_le hτ) := by
        have h1 := MPState.projCur_le (v₂.projCur (τ + 1) hτ) τ le_rfl
        rw [MPState.projCur_self] at h1
        rw [← h1, MPState.projCur_trans]
      have hend : (v₁.projCur (τ + 1) hτ).ends = (v₂.projCur (τ + 1) hτ).ends := by
        funext s
        rw [← hc1_s.1 s, ← hc2_s.1 s]
        exact congrArg (fun u => u.curV s) (hp1.trans (hprev.trans hp2.symm))
      have hendCh : (v₁.projCur (τ + 1) hτ).endCh = (v₂.projCur (τ + 1) hτ).endCh := by
        funext s
        rw [← hc1_s.2.1 s, ← hc2_s.2.1 s]
        exact congrArg (fun u => u.curCh s) (hp1.trans (hprev.trans hp2.symm))
      have hendCb : (v₁.projCur (τ + 1) hτ).endCb = (v₂.projCur (τ + 1) hτ).endCb := by
        funext s
        rw [← hc1_s.2.2 s, ← hc2_s.2.2 s]
        exact congrArg (fun u => u.curCb s) (hp1.trans (hprev.trans hp2.symm))
      have hst : (v₁.projCur (τ + 1) hτ).starts = (v₂.projCur (τ + 1) hτ).starts := by
        funext s
        rw [MPState.projCur_starts v₁ (τ + 1) hτ s, MPState.projCur_starts v₂ (τ + 1) hτ s,
          hcomp1 ⟨s.val, by omega⟩, hcomp2 ⟨s.val, by omega⟩]
      exact mpReachPassCore_disjoint subStep M k_ext r_ext ell' ell_g (τ + 1) (by omega)
        (T - i) le_rfl _ _ p_suf ⟨hst, hend, hendCh, hendCb⟩
        (mpReachPassCore_implies_projCur subStep M k_ext r_ext ell' ell_g (j' + 1)
          (Nat.lt_succ_self (j' + 1)) (τ + 1) hτ (T - i) le_rfl v₁ p_suf hr1)
        (mpReachPassCore_implies_projCur subStep M k_ext r_ext ell' ell_g (j' + 1)
          (Nat.lt_succ_self (j' + 1)) (τ + 1) hτ (T - i) le_rfl v₂ p_suf hr2)
  have h := hproj (j' + 1) le_rfl
  simpa only [MPState.projCur_self] using h

/-- **Claim (`claim:multi-transfer-Gv-useful`, `multi-pass-transfer.tex:450-474`)**:
For every layer-`i` state `w'` and layer-`T` state `w` of pass `j' + 1` (`j' + 2 < q`),
conditioning on `(w' ⇝ w) ∧ G_{w'}` yields `L_∞`-norm at most
`2^(mpEllGood ell (j' + 1) + 1) · |X|⁻¹`. -/
theorem claim_multi_transfer_Gv_useful {q T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv : ℝ} (hell : 15 ≤ ell)
    (j' : ℕ) (hj : j' + 2 < q) (i : ℕ) (hi : i ≤ T)
    (w' w : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1))
    (hpos : 0 < unifProb (fun p : X × (Fin T → A) =>
      mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' w p ∧
      mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
        (p.1, (streamSplitEquiv hi A p.2).2))) :
    linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' w p ∧
        mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
          (p.1, (streamSplitEquiv hi A p.2).2))) ≤
      (2 : ℝ) ^ (mpEllGood ell (j' + 1) + 1) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set ell' := (2 : ℝ) ^ (j' + 5) * mpEllFlat ell (j' + 1)
  set ell_g := mpEllGood ell (j' + 1)
  set subStep := mpSubStep B.step M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
  let eSplit := streamSplitEquiv hi A
  let dummyPref : Fin i → A := fun _ => Classical.arbitrary A
  let EvFull : X × (Fin T → A) → Prop := fun p =>
    mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' w p ∧
    mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' (p.1, (eSplit p.2).2)
  let EvSuf : X × (Fin (T - i) → A) → Prop := fun q =>
    mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' w
      (q.1, eSplit.symm (dummyPref, q.2)) ∧
    mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q
  have hcond_eq : condDistX EvFull = condDistX EvSuf := by
    let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
      ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
        (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
    have hcongr_ev : ∀ r : (Fin i → A) × (X × (Fin (T - i) → A)), EvFull (e r) ↔ EvSuf r.2 := by
      intro r
      have hsnd : (eSplit (e r).2).2 = r.2.2 := by
        simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
          Equiv.prodCongrRight_apply, Prod.swap_prod_mk, Prod.fst_swap, Equiv.apply_symm_apply]
      have hfst : (e r).1 = r.2.1 := rfl
      refine and_congr ?_ (by rw [hfst, hsnd])
      exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi
        w' w r.2.1 _ _ (fun t ht => by
          simp only [eSplit, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
            Prod.swap_prod_mk, Prod.fst_swap]
          rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])
    have hprob_eq : unifProb EvFull = unifProb EvSuf := by
      rw [← unifProb_equiv e, unifProb_congr hcongr_ev, unifProb_snd (E₂ := EvSuf)]
    funext x
    rw [condDistX_eq_div_unifProb, condDistX_eq_div_unifProb, hprob_eq]
    congr 1
    rw [← unifProb_equiv e]
    have hcongr_x : ∀ r : (Fin i → A) × (X × (Fin (T - i) → A)),
        ((e r).1 = x ∧ EvFull (e r)) ↔ (r.2.1 = x ∧ EvSuf r.2) := fun r =>
      and_congr Iff.rfl (hcongr_ev r)
    rw [unifProb_congr hcongr_x, unifProb_snd (E₂ := fun q => q.1 = x ∧ EvSuf q)]
  have hSuf_pos : 0 < unifProb EvSuf := by
    rcases (unifProb_pos_iff _).mp hpos with ⟨p₀, hp₀⟩
    refine (unifProb_pos_iff _).mpr ⟨(p₀.1, (eSplit p₀.2).2), ?_, hp₀.2⟩
    refine (mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi
      w' w p₀.1 _ p₀.2 (fun t ht => ?_)).mpr hp₀.1
    dsimp only [eSplit]
    rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_snd]
    exact congrArg p₀.2 (Fin.ext (by dsimp only; omega))
  rw [hcond_eq]
  have hcurV_eq : ∀ (v_sub : MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell')
      (j' + 1)) (q : X × (Fin (T - i) → A)),
      MPSubHistoryCompat w' v_sub →
      mpReachPassCore subStep M k_ext r_ext ell' ell_g (j' + 1) (Nat.lt_succ_self (j' + 1))
        (T - i) le_rfl v_sub q →
      v_sub.curV (Fin.last (j' + 1)) =
        some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩,
          runModSlice B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i w' q.1
            (eSplit.symm (dummyPref, q.2)) (T - i) (by omega)⟩ := by
    intro v_sub q hcomp hr
    set Bsub := mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1 dummyPref
    have hstep_eq : Bsub.step = subStep :=
      mpSubBP_step_eq B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1 dummyPref
    have hr' : mpReachPassCore Bsub.step M k_ext r_ext ell' ell_g (j' + 1)
        (Nat.lt_succ_self (j' + 1)) (T - i) le_rfl v_sub q := by
      rw [hstep_eq]; exact hr
    have h1 := mpReachPassCore_curV_eq Bsub M k_ext r_ext ell' ell_g (j' + 1)
      (Nat.lt_succ_self (j' + 1)) (T - i) le_rfl v_sub q hr'
    rw [← h1]
    have hst : v_sub.starts (Fin.last (j' + 1)) =
        some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ := by
      have hc := hcomp ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩
      change v_sub.starts ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ = _
      simpa only [MPState.projCur_self] using hc
    rw [hst]
    exact mpSubBP_runPassPrefix_eq B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1 q.1
      dummyPref q.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ w' (T - i) le_rfl
  let Valid : MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell') (j' + 1) → Prop :=
    fun v =>
      MPSubHistoryCompat w' v ∧ v.IsFinalConsistent ∧
      v.curV (Fin.last (j' + 1)) = some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w⟩ ∧
      ∀ t : Fin (j' + 2),
        l2Norm (condDistX (mpReachPassCore subStep M k_ext r_ext ell' ell_g t.val t.isLt
          (T - i) le_rfl (v.projCur t.val (Nat.le_of_lt_succ t.isLt)))) <
          (2 : ℝ) ^ (mpEllS ell' t.val) * (Fintype.card X : ℝ)⁻¹
  let SubEv : MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell') (j' + 1) →
      X × (Fin (T - i) → A) → Prop := fun v q =>
    mpReachPassCore subStep M k_ext r_ext ell' ell_g (j' + 1) (Nat.lt_succ_self (j' + 1))
      (T - i) le_rfl v q ∧
    ∀ t : Fin (j' + 2),
      condDistX (mpReachPassCore subStep M k_ext r_ext ell' ell_g t.val t.isLt
        (T - i) le_rfl (v.projCur t.val (Nat.le_of_lt_succ t.isLt))) q.1 <
        (2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹
  have hEv_iff : ∀ q : X × (Fin (T - i) → A),
      EvSuf q ↔ ∃ v, Valid v ∧ SubEv v q := by
    intro q
    constructor
    · rintro ⟨hsuf, v, hcomp, hc, hr, hall⟩
      have hcur := hcurV_eq v q hcomp hr
      rw [mpUntruncSuffix_iff] at hsuf
      rw [hsuf] at hcur
      exact ⟨v, ⟨hcomp, hc, hcur, fun t => (hall t).1⟩, hr, fun t => (hall t).2⟩
    · rintro ⟨v, ⟨hcomp, hc, hcur, hl2⟩, hr, hval⟩
      have hcur' := hcurV_eq v q hcomp hr
      have hsuf : mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' w
          (q.1, eSplit.symm (dummyPref, q.2)) := by
        rw [mpUntruncSuffix_iff]
        have hsome := Option.some.inj (hcur'.symm.trans hcur)
        exact eq_of_heq (Sigma.ext_iff.mp hsome).2
      exact ⟨hsuf, v, hcomp, hc, hr, fun t => ⟨hl2 t, hval t⟩⟩
  set SV := (Finset.univ :
    Finset (MPState (MPSubVert V ell (j' + 2)) (mpChCap ell') (mpCbCap ell') (j' + 1))).filter Valid
  set S := SV.filter (fun v => 0 < unifProb (SubEv v))
  have hdisj : ∀ v₁ ∈ SV, ∀ v₂ ∈ SV, v₁ ≠ v₂ → ∀ q, ¬ (SubEv v₁ q ∧ SubEv v₂ q) := by
    intro v₁ hv₁ v₂ hv₂ hne q ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    rcases (Finset.mem_filter.mp hv₁).2 with ⟨hcomp1, hc1, _, _⟩
    rcases (Finset.mem_filter.mp hv₂).2 with ⟨hcomp2, hc2, _, _⟩
    exact hne (mpSubGoodEvent_disjoint B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
      v₁ v₂ q hcomp1 hc1 hcomp2 hc2 h1 h2)
  have hpart : unifProb EvSuf = ∑ v ∈ S, unifProb (SubEv v) := by
    have hall : unifProb EvSuf = ∑ v ∈ SV, unifProb (SubEv v) := by
      rw [← unifProb_sum_disjoint SV SubEv hdisj]
      refine unifProb_congr fun q => ?_
      rw [hEv_iff q]; simp [SV]
    rw [hall, Finset.sum_filter (s := SV)]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
  have hconv : condDistX EvSuf = fun x =>
      ∑ v ∈ S, (unifProb (SubEv v) / unifProb EvSuf) * condDistX (SubEv v) x := by
    funext x
    have hnum : unifProb (fun q => q.1 = x ∧ EvSuf q) =
        ∑ v ∈ S, unifProb (fun q => q.1 = x ∧ SubEv v q) := by
      have hall : unifProb (fun q => q.1 = x ∧ EvSuf q) =
          ∑ v ∈ SV, unifProb (fun q => q.1 = x ∧ SubEv v q) := by
        rw [← unifProb_sum_disjoint SV (fun v q => q.1 = x ∧ SubEv v q)
          (fun v₁ h1 v₂ h2 hne q ⟨⟨_, a1⟩, ⟨_, a2⟩⟩ => hdisj v₁ h1 v₂ h2 hne q ⟨a1, a2⟩)]
        refine unifProb_congr fun q => ?_
        rw [hEv_iff q]; simp only [SV, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, v, hv, hs⟩; exact ⟨v, hv, hx, hs⟩
        · rintro ⟨v, hv, hx, hs⟩; exact ⟨hx, v, hv, hs⟩
      rw [hall, Finset.sum_filter (s := SV)]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h
      · rfl
      · have h0 : unifProb (SubEv v) = 0 := le_antisymm (not_lt.mp h) (unifProb_nonneg _)
        exact le_antisymm ((unifProb_mono fun _ hp => hp.2).trans (le_of_eq h0)) (unifProb_nonneg _)
    apply mul_right_cancel₀ (ne_of_gt hSuf_pos)
    rw [condDistX_mul_prob, hnum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← condDistX_mul_prob]
    field_simp [ne_of_gt hSuf_pos]
  have hell'_ge15 : 15 ≤ ell' := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j' + 5) := one_le_pow₀ (by norm_num)
    have h2 : ell ≤ mpEllFlat ell (j' + 1) := by
      rw [mpEllFlat_eq]
      have : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j' + 1)) := one_le_pow₀ (by norm_num)
      nlinarith
    dsimp only [ell']; nlinarith
  have hsigv_eq : ell' * (100 : ℝ) ^ (3 ^ ((j' + 2) - 1)) = ell_g := by
    dsimp only [ell', ell_g]
    rw [mpEllFlat_eq, mpEllGood_succ]
    have hsub : (j' + 2) - 1 = j' + 1 := by omega
    rw [hsub]
    have h2 : (100 : ℝ) ^ (3 ^ (j' + 1)) * (100 : ℝ) ^ (3 ^ (j' + 1)) =
        (100 : ℝ) ^ (2 * 3 ^ (j' + 1)) := by rw [← pow_add]; congr 1; omega
    calc (2 : ℝ) ^ (j' + 5) * (ell * (100 : ℝ) ^ (3 ^ (j' + 1))) * (100 : ℝ) ^ (3 ^ (j' + 1))
        = ell * (2 : ℝ) ^ (j' + 5) *
            ((100 : ℝ) ^ (3 ^ (j' + 1)) * (100 : ℝ) ^ (3 ^ (j' + 1))) := by ring
      _ = ell * (2 : ℝ) ^ (j' + 5) * (100 : ℝ) ^ (2 * 3 ^ (j' + 1)) := by rw [h2]
  have hper_v : ∀ v ∈ S,
      linfNorm (condDistX (SubEv v)) ≤ (2 : ℝ) ^ (ell_g + 1) * (Fintype.card X : ℝ)⁻¹ := by
    intro v hv
    have hv_SV : v ∈ SV := (Finset.mem_filter.mp hv).1
    have hpos_v : 0 < unifProb (SubEv v) := (Finset.mem_filter.mp hv).2
    rcases (Finset.mem_filter.mp hv_SV).2 with ⟨_, _, _, hl2_all⟩
    set Rlast := mpReachPassCore subStep M k_ext r_ext ell' ell_g (j' + 1)
      (Nat.lt_succ_self (j' + 1)) (T - i) le_rfl v
    set Plast := condDistX Rlast
    have hRlast_pos : 0 < unifProb Rlast := lt_of_lt_of_le hpos_v (unifProb_mono fun _ h => h.1)
    have hPlast_l2 : l2Norm Plast < (2 : ℝ) ^ (mpEllS ell' (j' + 1)) * (Fintype.card X : ℝ)⁻¹ := by
      have h := hl2_all ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩
      simpa only [MPState.projCur_self] using h
    let keep : X → Prop := fun x =>
      ∀ t : Fin (j' + 2),
        condDistX (mpReachPassCore subStep M k_ext r_ext ell' ell_g t.val t.isLt
          (T - i) le_rfl (v.projCur t.val (Nat.le_of_lt_succ t.isLt))) x <
          (2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹
    have hdrop : massOf (fun x => ¬ keep x) Plast ≤ 1 / 2 := by
      let Q : Fin (j' + 1) → X → ℝ := fun t =>
        condDistX (mpReachPassCore subStep M k_ext r_ext ell' ell_g t.val (by omega)
          (T - i) le_rfl (v.projCur t.val (by omega)))
      have hQ_l2 : ∀ t : Fin (j' + 1),
          l2Norm (Q t) ≤ (2 : ℝ) ^ (mpEllS ell' (j' + 1)) * (Fintype.card X : ℝ)⁻¹ := by
        intro t
        have ht := hl2_all ⟨t.val, by omega⟩
        refine (le_of_lt ht).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mpEllS_mono (by linarith) (by omega)))
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
      have h1 := claim_v1_sig_value_stop (X := X) (j := j' + 2) (ell_s := mpEllS ell' (j' + 1))
        (ell_sigv := ell_g) (by omega) (condDistX_nonneg _) Q (fun _ => condDistX_nonneg _)
        (le_of_lt hPlast_l2) hQ_l2
      have hmono : massOf (fun x => ¬ keep x) Plast ≤
          massOf (fun x => (2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹ ≤ Plast x ∨
            ∃ t : Fin ((j' + 2) - 1), (2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹ ≤ Q t x) Plast := by
        refine massOf_mono (fun x hx => ?_) (condDistX_nonneg _)
        simp only [keep, not_forall, not_lt] at hx
        rcases hx with ⟨t, ht⟩
        by_cases hlast : t.val = j' + 1
        · left
          have ht' : t = ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ := Fin.ext hlast
          subst ht'
          simpa only [Plast, Rlast, MPState.projCur_self] using ht
        · right
          exact ⟨⟨t.val, by omega⟩, ht⟩
      exact (hmono.trans h1).trans
        (mp_sigv_tail_le_half (q := j' + 2) (by omega) hell'_ge15 (le_of_eq hsigv_eq))
    have hkeep_ge : (1 / 2 : ℝ) ≤ massOf keep Plast := by
      have htot := massOf_add_compl keep Plast
      rw [sum_condDistX hRlast_pos] at htot
      linarith
    have hSub_ge : (1 / 2 : ℝ) * unifProb Rlast ≤ unifProb (SubEv v) := by
      have hc : unifProb (SubEv v) = unifProb (fun q => Rlast q ∧ keep q.1) := rfl
      rw [hc, unifProb_and_of_X_pred_massOf Rlast keep]
      nlinarith [le_of_lt hRlast_pos]
    rw [linfNorm_le_iff]
    intro x
    rw [abs_of_nonneg (condDistX_nonneg _ _)]
    by_cases hkx : keep x
    · rw [condDistX_eq_div_unifProb]
      have hnum : unifProb (fun q => q.1 = x ∧ SubEv v q) ≤
          unifProb (fun q => q.1 = x ∧ Rlast q) :=
        unifProb_mono fun _ h => ⟨h.1, h.2.1⟩
      have hlast_x : Plast x < (2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹ := by
        have h := hkx ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩
        simpa only [Plast, Rlast, MPState.projCur_self] using h
      calc unifProb (fun q => q.1 = x ∧ SubEv v q) / unifProb (SubEv v)
          ≤ unifProb (fun q => q.1 = x ∧ Rlast q) / ((1 / 2 : ℝ) * unifProb Rlast) :=
            div_le_div₀ (unifProb_nonneg _) hnum (by positivity) hSub_ge
        _ = 2 * Plast x := by
            rw [show Plast x = unifProb (fun q => q.1 = x ∧ Rlast q) / unifProb Rlast from
              condDistX_eq_div_unifProb _ x]
            field_simp [ne_of_gt hRlast_pos]
        _ ≤ 2 * ((2 : ℝ) ^ ell_g * (Fintype.card X : ℝ)⁻¹) := by linarith
        _ = (2 : ℝ) ^ (ell_g + 1) * (Fintype.card X : ℝ)⁻¹ := by
            rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
    · have h0 : unifProb (fun q => q.1 = x ∧ SubEv v q) = 0 := by
        rw [unifProb_eq_zero_iff]
        rintro q ⟨hq1, _, hkq⟩
        exact hkx (hq1 ▸ hkq)
      rw [condDistX_eq_div_unifProb, h0, zero_div]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hw_nn : ∀ v ∈ S, 0 ≤ unifProb (SubEv v) / unifProb EvSuf := fun v _ =>
    div_nonneg (unifProb_nonneg _) (le_of_lt hSuf_pos)
  have hw_sum : ∑ v ∈ S, unifProb (SubEv v) / unifProb EvSuf = 1 := by
    rw [← Finset.sum_div, ← hpart, div_self (ne_of_gt hSuf_pos)]
  rw [hconv]
  exact linfNorm_convex_combo_le S _ _ hw_nn hw_sum hper_v

/-- Whenever the subprogram `mpSubBP` starts pass `j' + 1` at `w'` and satisfies its global good
event `mpGoodEvent`, the internal-randomness-independent event `mpSubGoodEvent w'` holds. -/
theorem mpGoodEvent_subBP_implies_mpSubGoodEvent {q T : ℕ} {V A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j' : ℕ) (hj : j' + 2 < q) (i : ℕ) (hi : i ≤ T)
    (xTilde : X) (a_pref : Fin i → A) (p_suf : X × (Fin (T - i) → A))
    (w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1))
    (hstart :
      (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi xTilde a_pref).passStart
        M p_suf.1 p_suf.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
        some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩)
    (hgood : mpGoodEvent
      (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi xTilde a_pref) M
      k_ext r_ext ((2 : ℝ) ^ (j' + 5) * mpEllFlat ell (j' + 1)) (mpEllGood ell (j' + 1))
      (by omega) p_suf) :
    mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' p_suf := by
  set Bsub := mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi xTilde a_pref
  set ell' := (2 : ℝ) ^ (j' + 5) * mpEllFlat ell (j' + 1)
  set ell_g := mpEllGood ell (j' + 1)
  rcases hgood with ⟨v_sub, hc, hrf, hall⟩
  have hpass : mpReachPassCore Bsub.step M k_ext r_ext ell' ell_g (j' + 1)
      (Nat.lt_succ_self (j' + 1)) (T - i) le_rfl v_sub p_suf :=
    (mpReachPassCore_final_iff_fullCore Bsub.step M k_ext r_ext ell' ell_g (j' + 1)
      (Nat.lt_succ_self (j' + 1)) v_sub hc p_suf).mp hrf.2
  have hcomp : MPSubHistoryCompat w' v_sub := by
    set aFull := (streamSplitEquiv hi A).symm (a_pref, p_suf.2)
    have hw'_eq : (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde p_suf.1 aFull (j' + 1)
        (by omega)).1 = w' := by
      have hex := (mpSubBP_exec_eq_runModHybrid B M k_ext r_ext ell ell_sigv (j' + 2) (by omega)
        i hi xTilde p_suf.1 a_pref p_suf.2 (j' + 1) (Nat.lt_succ_self (j' + 1))).1
      have h1 := Option.some.inj (hex.symm.trans hstart)
      exact eq_of_heq (Sigma.ext_iff.mp h1).2
    intro t
    have hps_eq : v_sub.starts t = Bsub.passStart M p_suf.1 p_suf.2 t := by
      refine Fin.cases ?_ (fun t' => ?_) t
      · rw [BridgedBP.passStart_eq]; simp only [Fin.val_zero]
        rw [BridgedBP.runPasses_zero]; exact hrf.1.1
      · rw [hrf.1.2 t', BridgedBP.passStart_eq]
        dsimp only [Fin.val_succ]
        congr 1
        have ht'_le : t'.val ≤ j' + 1 := Nat.le_of_lt t'.isLt
        have hproj_rf : mpReachFull Bsub M k_ext r_ext ell' ell_g t'.val (by omega) (T - i) le_rfl
            (v_sub.projCur t'.val ht'_le) p_suf := by
          refine ⟨MPState.projCur_bridgeCompat v_sub hrf.1 t'.val ht'_le, ?_⟩
          exact (mpReachPassCore_final_iff_fullCore Bsub.step M k_ext r_ext ell' ell_g t'.val
            (by omega) _ (MPState.projCur_isFinalConsistent v_sub hc t'.val ht'_le) p_suf).mpr
            (mpReachPassCore_implies_projCur Bsub.step M k_ext r_ext ell' ell_g (j' + 1)
              (Nat.lt_succ_self (j' + 1)) t'.val ht'_le (T - i) le_rfl v_sub p_suf hpass)
        have hrun := mpReachFull_runPasses_eq Bsub M k_ext r_ext ell' ell_g t'.val (by omega)
          (v_sub.projCur t'.val ht'_le) p_suf hproj_rf
        rw [hrun, MPState.projCur_curV_last]
        exact (hc.1 t').symm
    rw [hps_eq, (mpSubBP_exec_eq_runModHybrid B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
      xTilde p_suf.1 a_pref p_suf.2 t.val t.isLt).1, ← hw'_eq,
      runModHybrid_projCur B M k_ext r_ext ell ell_sigv i hi xTilde p_suf.1 aFull (j' + 1)
        (by omega) t.val (Nat.le_of_lt_succ t.isLt)]
  have hstep_eq : Bsub.step = mpSubStep B.step M k_ext r_ext ell ell_sigv (j' + 2) (by omega)
      i hi :=
    mpSubBP_step_eq B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi xTilde a_pref
  rw [hstep_eq] at hpass hall
  exact ⟨v_sub, hcomp, hc, hpass, hall⟩

/-! ### Pass-0 Suffix Subprogram (`j = 0`) -/

/-- One-pass suffix subprogram of pass `0` of a `BridgedBP` starting at layer `i ≤ T` from `v₀`. -/
def mpPass0SuffixBP {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X) (hq : 0 < q)
    (i : ℕ) (hi : i ≤ T) (v₀ : V) : LearningBP 1 (T - i) V A X where
  start := v₀
  step _ d u a b := B.step ⟨0, hq⟩ ⟨i + d.val, by omega⟩ u a b
  output := B.output

theorem mpPass0SuffixBP_finalVertex {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ)
    (hq : 0 < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) 0) (x : X) (a : Fin T → A) :
    (mpPass0SuffixBP B hq i hi (w'.curV 0)).finalVertex M x (streamSplitEquiv hi A a).2 =
      (runModSlice B.step M k_ext r_ext ell ell_sigv 0 hq i w' x a (T - i) (by omega)).curV 0 := by
  have hgen : ∀ (d : ℕ) (hd : d ≤ T - i),
      (mpPass0SuffixBP B hq i hi (w'.curV 0)).runPassPrefix M x (streamSplitEquiv hi A a).2
        ⟨0, Nat.zero_lt_one⟩ (w'.curV 0) d hd =
      (runModSlice B.step M k_ext r_ext ell ell_sigv 0 hq i w' x a d (by omega)).curV 0 := by
    intro d
    induction d with
    | zero => intro _; rw [LearningBP.runPassPrefix_zero, runModSlice_zero]
    | succ d ih =>
      intro hd
      rw [LearningBP.runPassPrefix_succ, runModSlice_succ, mpStepCore_zero_eq,
        ih (Nat.le_of_succ_le hd)]
      rfl
  rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_zero,
    LearningBP.runPass_eq_runPassPrefix]
  exact hgen (T - i) le_rfl

/-- Concrete pass-`0` good suffix event `G₀(i, w')` extracted via `theo_GRT_extractor_general` at
parameter `90 * ell`: fails with probability `≤ 2^(-90 * ell)` and guarantees
`‖ℙ_{x | (w' ⇝ w) ∧ G₀}‖_∞ ≤ 2^(mpEllGood ell 0 + 1) · |X|⁻¹`. -/
theorem mpPass0_exists_good {q T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext)
    (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (i : ℕ) (hi : i ≤ T) (w' : MPState V (mpChCap ell) (mpCbCap ell) 0) :
    ∃ G : X × (Fin (T - i) → A) → Prop,
      unifProb (fun q => ¬ G q) ≤ (2 : ℝ) ^ (-(90 * ell)) ∧
      ∀ w : MPState V (mpChCap ell) (mpCbCap ell) 0,
        0 < unifProb (fun p : X × (Fin T → A) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ∧
          G (p.1, (streamSplitEquiv hi A p.2).2)) →
        linfNorm (condDistX (fun p : X × (Fin T → A) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ∧
          G (p.1, (streamSplitEquiv hi A p.2).2))) ≤
          (2 : ℝ) ^ (mpEllGood ell 0 + 1) * (Fintype.card X : ℝ)⁻¹ := by
  have hell_ge15 : 15 ≤ ell := by linarith
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
    calc (1000000 : ℝ) = (100 : ℝ) ^ 3 := by norm_num
      _ ≤ (100 : ℝ) ^ (3 ^ (q - 1)) :=
          pow_le_pow_right₀ (by norm_num) (by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hk_big : 20000000 * ell ≤ k_ext := by
    have h1 : 10 * (2 : ℝ) * 1000000 * ell ≤ 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by
      gcongr
    linarith
  have hsigv_big : 1000000 * ell ≤ ell_sigv := by nlinarith
  have hellext_big : 20000000 * ell ≤ ell_ext := by
    have h1 : 10 * (2 : ℝ) * (1000000 * ell) ≤ 10 * (q : ℝ) * ell_sigv := by gcongr
    linarith
  have hwidth_sub : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * (90 * ell)) := by
    rw [Nat.card_eq_fintype_card]
    refine hcardV.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ (4 * q) := one_le_pow₀ (by linarith)
    have hk_pos : 0 < k_ext := by linarith
    have hke : 0 ≤ k_ext * ell := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h1 : k_ext * ell ≤ (1 / 8 : ℝ) * k_ext * (90 * ell) * 8 := by nlinarith
    have h2 : (1 / 8 : ℝ) * k_ext * (90 * ell) * 8 ≤
        (1 / 8 : ℝ) * k_ext * (90 * ell) * (8 * (q : ℝ) ^ (4 * q)) := by
      have h8 : (8 : ℝ) ≤ 8 * (q : ℝ) ^ (4 * q) := by linarith
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    exact h1.trans h2
  have hT_sub : ((T - i : ℕ) : ℝ) ≤ (2 : ℝ) ^ r_len :=
    (Nat.cast_le.mpr (Nat.sub_le T i)).trans hT
  rcases theo_GRT_extractor_general M hM (by linarith : 1 ≤ 90 * ell) (by linarith)
      (Or.inl (by linarith)) (by linarith)
      (max_le (by linarith) (max_le (by linarith) (by linarith)))
      (mpPass0SuffixBP B (by omega) i hi (w'.curV 0)) hwidth_sub hT_sub with ⟨G, hG, hflat⟩
  refine ⟨G, hG, fun w hpos => ?_⟩
  rcases (unifProb_pos_iff _).mp hpos with ⟨p₀, hsuf₀, _⟩
  have hsh : MPState.SameHistory w' w := by
    have h := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv 0 (by omega) i w' p₀.1
      p₀.2 (T - i) (by omega)
    rwa [hsuf₀] at h
  have hch_w : (w.curCh 0).val = 0 := by
    have := (w.curCh 0).isLt; simp only [Fin.val_zero, mpChCap_zero] at this; omega
  have hcb_w : (w.curCb 0).val = 0 := by
    have := (w.curCb 0).isLt; simp only [Fin.val_zero, mpCbCap_zero] at this; omega
  have hiff_fv : ∀ p : X × (Fin T → A),
      mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ↔
        (mpPass0SuffixBP B (by omega) i hi (w'.curV 0)).finalVertex M p.1
          (streamSplitEquiv hi A p.2).2 = w.curV 0 := by
    intro p
    rw [mpPass0SuffixBP_finalVertex B M k_ext r_ext ell ell_sigv (by omega) i hi w' p.1 p.2,
      mpUntruncSuffix_iff]
    constructor
    · intro h; rw [h]
    · intro hcur
      have hsh' := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv 0 (by omega) i w'
        p.1 p.2 (T - i) (by omega)
      ext t
      · exact (congrFun hsh'.1.symm t).trans (congrFun hsh.1 t)
      · exact Fin.elim0 t
      · exact Fin.elim0 t
      · exact Fin.elim0 t
      · rw [Fin.eq_zero t]; exact hcur
      · have h0 := (runModSlice B.step M k_ext r_ext ell ell_sigv 0 (by omega) i w' p.1 p.2
          (T - i) (by omega) |>.curCh t).isLt
        rw [Fin.eq_zero t] at h0 ⊢
        simp only [Fin.val_zero, mpChCap_zero] at h0
        omega
      · have h0 := (runModSlice B.step M k_ext r_ext ell ell_sigv 0 (by omega) i w' p.1 p.2
          (T - i) (by omega) |>.curCb t).isLt
        rw [Fin.eq_zero t] at h0 ⊢
        simp only [Fin.val_zero, mpCbCap_zero] at h0
        omega
  let eSplit := streamSplitEquiv hi A
  let EvSuf : X × (Fin (T - i) → A) → Prop := fun q =>
    (mpPass0SuffixBP B (by omega) i hi (w'.curV 0)).finalVertex M q.1 q.2 = w.curV 0 ∧ G q
  have hcond_eq : condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ∧
        G (p.1, (eSplit p.2).2)) = condDistX EvSuf := by
    let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
      ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
        (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
    have hcongr : ∀ r : (Fin i → A) × (X × (Fin (T - i) → A)),
        (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w (e r) ∧
          G ((e r).1, (eSplit (e r).2).2)) ↔ EvSuf r.2 := by
      intro r
      rw [hiff_fv (e r)]
      have hsnd : (eSplit (e r).2).2 = r.2.2 := by
        simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
          Equiv.prodCongrRight_apply, Prod.swap_prod_mk, Prod.fst_swap, Equiv.apply_symm_apply]
      rw [hsnd]; rfl
    have hprob_eq : unifProb (fun p : X × (Fin T → A) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ∧
          G (p.1, (eSplit p.2).2)) = unifProb EvSuf := by
      rw [← unifProb_equiv e, unifProb_congr hcongr, unifProb_snd (E₂ := EvSuf)]
    funext x
    rw [condDistX_eq_div_unifProb, condDistX_eq_div_unifProb, hprob_eq]
    congr 1
    rw [← unifProb_equiv e]
    have hcongr_x : ∀ r : (Fin i → A) × (X × (Fin (T - i) → A)),
        ((e r).1 = x ∧ mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w
          (e r) ∧ G ((e r).1, (eSplit (e r).2).2)) ↔ (r.2.1 = x ∧ EvSuf r.2) := fun r =>
      and_congr Iff.rfl (hcongr r)
    rw [unifProb_congr hcongr_x, unifProb_snd (E₂ := fun q => q.1 = x ∧ EvSuf q)]
  have hSuf_pos : 0 < unifProb EvSuf := by
    rcases (unifProb_pos_iff _).mp hpos with ⟨p, h1, h2⟩
    exact (unifProb_pos_iff _).mpr ⟨(p.1, (eSplit p.2).2), (hiff_fv p).mp h1, h2⟩
  rw [hcond_eq]
  refine (hflat (w.curV 0) hSuf_pos).2.trans (mul_le_mul_of_nonneg_right ?_
    (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [mpEllGood_zero]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end

end Papers.arxiv_2310_08070
