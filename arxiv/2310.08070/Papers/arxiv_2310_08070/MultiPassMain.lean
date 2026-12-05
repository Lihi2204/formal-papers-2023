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

public import Papers.arxiv_2310_08070.MultiPassTransferStops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Strong Induction and Transfer Lemmas (`arXiv:2310.08070`)

This module completes the strong-induction proof of the multi-pass learning lower bound
(`multi-pass-analysis.tex`, Section 5.4) and exports the unconditional multi-pass transfer and
pass-elimination lemmas (`multi-pass-transfer.tex`, Lemma `lemma:multi-pass-transfer` and
Lemma `lemma:pass-elimination`).

## Main results

- `theo_multi_pass_bridged`: strong induction proving `MPOuterIH q` for all `q ≥ 2`.
- `lemma_pass_elimination`: unconditional pass-elimination bound (`multi-pass-transfer.tex`).
- `lemma_multi_pass_transfer`: unconditional multi-pass transfer lemma (`multi-pass-transfer.tex`).
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Helper Lemmas for Multi-Pass Induction and Cover -/

private theorem sum_two_rpow_neg_succ_le (m : ℕ) (c : ℝ) :
    ∑ j : Fin m, (2 : ℝ) ^ (c - ((j.val + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ c := by
  have heq : ∀ n : ℕ, ∑ j : Fin n, (2 : ℝ) ^ (c - ((j.val + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ c - (2 : ℝ) ^ (c - (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hhalf : (2 : ℝ) ^ (c - ((n + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ (c - ((n + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (c - (n : ℝ)) := by
        have hexp : c - (n : ℝ) = (c - ((n + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
        rw [hexp, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
      linarith
  rw [heq m]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (c - (m : ℝ)) := Real.rpow_nonneg (by norm_num) _
  linarith

private theorem mpReachFull_implies_projCur {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ) :
    ∀ (j : ℕ) (hj : j < q) (t : ℕ) (ht : t ≤ j) (k : ℕ) (hk : k ≤ T)
      (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachFull B M k_ext r_ext ell ell_sigv j hj k hk u p →
      mpReachFull B M k_ext r_ext ell ell_sigv t (lt_of_le_of_lt ht hj) k hk
        (u.projCur t ht) p := by
  intro j
  induction j with
  | zero =>
    intro hj t ht k hk u p hr
    obtain rfl : t = 0 := by omega
    simpa only [MPState.projCur_self] using hr
  | succ j ih =>
    intro hj t ht k hk u p hr
    by_cases h : t = j + 1
    · subst h; simpa only [MPState.projCur_self] using hr
    · rw [MPState.projCur_le u t (by omega)]
      exact ih (by omega) t (by omega) k hk u.prevCur p
        (mpReachFull_implies_prevCur B M k_ext r_ext ell ell_sigv j hj k hk u p hr)

private theorem mpReachPassCore_step_down {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) :
    ∀ (m : ℕ) (hm : m ≤ T) (k : ℕ) (hkm : k ≤ m)
      (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj m hm v p →
      ∃ u : MPState V (mpChCap ell) (mpCbCap ell) j,
        MPState.SameHistory u v ∧
        mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k (le_trans hkm hm) u p := by
  intro m
  induction m with
  | zero =>
    intro hm k hkm v p hr
    obtain rfl : k = 0 := by omega
    exact ⟨v, ⟨rfl, rfl, rfl, rfl⟩, hr⟩
  | succ m ih =>
    intro hm k hkm v p hr
    by_cases heq : k = m + 1
    · subst heq; exact ⟨v, ⟨rfl, rfl, rfl, rfl⟩, hr⟩
    · rcases (mpReachPassCore_struct step M k_ext r_ext ell ell_sigv j hj).2.1 m hm v p hr with
        ⟨w, hrw, hshw, _⟩
      rcases ih (Nat.le_of_succ_le hm) k (by omega) w p hrw with ⟨u, hshu, hru⟩
      exact ⟨u, mpSameHistory_trans hshu hshw, hru⟩

private theorem mpReachPassCore_implies_edgeOK_of_final {q T : ℕ} {V A X : Type*}
    [Fintype A] [Fintype X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) (k : ℕ) (hk : k + 1 ≤ T)
    (u v_end : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A))
    (hsh : MPState.SameHistory u v_end)
    (hru : mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k (Nat.le_of_succ_le hk) u p)
    (hrv : mpReachPassCore step M k_ext r_ext ell ell_sigv j hj T le_rfl v_end p) :
    mpEdgeOK step M k_ext r_ext ell ell_sigv j hj k hk u (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) := by
  rcases mpReachPassCore_step_down step M k_ext r_ext ell ell_sigv j hj T le_rfl (k + 1) hk
      v_end p hrv with ⟨w, hshw, hrw⟩
  rw [mpReachPassCore_succ_iff_edgeOK] at hrw
  rcases hrw with ⟨u', hru', _, hedge', hst'⟩
  have hsh_u'w := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j hj k hk u'
    (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)
  rw [hst'] at hsh_u'w
  have hsh_uu' : MPState.SameHistory u u' :=
    mpSameHistory_trans hsh (mpSameHistory_symm (mpSameHistory_trans hsh_u'w hshw))
  have heq : u = u' := mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv j hj k
    (Nat.le_of_succ_le hk) u u' p hsh_uu' hru hru'
  rwa [heq]

/-! ### Strong Induction Proving `MPOuterIH q` for All `q ≥ 2` -/

/-- Strong-induction master theorem for bridged `q`-pass learning branching programs (`q ≥ 2`):
for every `q ≥ 2`, `MPOuterIH q` holds unconditionally under standard Lean axioms. -/
theorem theo_multi_pass_bridged.{u} {A X : Type*} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (M : A → X → ℤˣ) {k_ext ell_ext r_ext : ℝ} (hM : IsL2Extractor M k_ext ell_ext r_ext) :
    ∀ q : ℕ, MPOuterIH.{u} q M k_ext ell_ext r_ext := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q hIH =>
    intro T V _ B ell ell_sigv r_len hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi hk_ext hcardV hT
    classical
    have hell_ge15 : 15 ≤ ell := by linarith
    have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    -- Construct the flat pass-`j` good suffix family `G_all j` (`0 ≤ j < q - 1`).
    let G₀ : ∀ i : Fin (T + 1), MPState V (mpChCap ell) (mpCbCap ell) 0 →
        X × (Fin (T - i.val) → A) → Prop := fun i w' =>
      Classical.choose (mpPass0_exists_good B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
        hk_ext hcardV hT i.val (Nat.le_of_lt_succ i.isLt) w')
    have hG₀_spec : ∀ (i : Fin (T + 1)) (w' : MPState V (mpChCap ell) (mpCbCap ell) 0),
        unifProb (fun q => ¬ G₀ i w' q) ≤ (2 : ℝ) ^ (-(90 * ell)) ∧
        ∀ w : MPState V (mpChCap ell) (mpCbCap ell) 0,
          0 < unifProb (fun p : X × (Fin T → A) =>
            mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i.val
              (Nat.le_of_lt_succ i.isLt) w' w p ∧
            G₀ i w' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) →
          linfNorm (condDistX (fun p : X × (Fin T → A) =>
            mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i.val
              (Nat.le_of_lt_succ i.isLt) w' w p ∧
            G₀ i w' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))) ≤
            (2 : ℝ) ^ (mpEllGood ell 0 + 1) * (Fintype.card X : ℝ)⁻¹ := fun i w' =>
      Classical.choose_spec (mpPass0_exists_good B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
        hk_ext hcardV hT i.val (Nat.le_of_lt_succ i.isLt) w')
    let G_all : ∀ (j : ℕ), j + 1 < q → ∀ i : Fin (T + 1),
        MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin (T - i.val) → A) → Prop :=
      fun j hj i u' =>
        match j, hj, u' with
        | 0, _, u' => G₀ i u'
        | j' + 1, hj', u' =>
          mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj' i.val
            (Nat.le_of_lt_succ i.isLt) u'
    have hG_flat : ∀ (j : ℕ) (hj : j + 1 < q) (i : Fin (T + 1))
        (u' u : MPState V (mpChCap ell) (mpCbCap ell) j),
        0 < unifProb (fun p : X × (Fin T → A) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) u' u p ∧
          G_all j hj i u' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) →
        linfNorm (condDistX (fun p : X × (Fin T → A) =>
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) u' u p ∧
          G_all j hj i u' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))) ≤
          (2 : ℝ) ^ (mpEllGood ell j + 1) * (Fintype.card X : ℝ)⁻¹ := by
      intro j hj i u' u hpos
      cases j with
      | zero => exact (hG₀_spec i u').2 u hpos
      | succ j' =>
        exact claim_multi_transfer_Gv_useful B M hell_ge15 j' hj i.val
          (Nat.le_of_lt_succ i.isLt) u' u hpos
    -- Define the 7 global stopping events covering `¬ mpGoodEvent`.
    have h0 : 0 < q := by omega
    let stop0 : X × (Fin T → A) → Prop := fun p =>
      (∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt_succ i.isLt) u))) ∨
      (∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
          (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt_succ i.isLt) u) p.1) ∨
      (∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt i.isLt) u p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
          (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
              (Nat.le_of_lt i.isLt) u))|)
    let stopCh : X × (Fin T → A) → Prop := fun p =>
      ∃ j : Fin (q - 1), ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
          (Nat.le_of_lt i.isLt) u p ∧
        mpHighCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val i.isLt u (p.2 i) ∧
        mpChCap ell (j.val + 1) < (u.curCh (Fin.last (j.val + 1))).val + 1
    let stopBad : X × (Fin T → A) → Prop := fun p =>
      ∃ j : Fin (q - 1), ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
          (Nat.le_of_lt i.isLt) u p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega)
          i.val (Nat.le_of_lt i.isLt) u)) <
          (2 : ℝ) ^ (mpEllS ell (j.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega)
              i.val (Nat.le_of_lt i.isLt) u))| ∧
        ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val i.isLt u (p.2 i)
    let stopSigState : X × (Fin T → A) → Prop := fun p =>
      ∃ j : Fin (q - 1), ∃ i : Fin (T + 1),
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) u p ∧
          (2 : ℝ) ^ (mpEllS ell (j.val + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
            l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
              (by omega) i.val (Nat.le_of_lt_succ i.isLt) u))
    let stopBadTrans : X × (Fin T → A) → Prop := fun p =>
      ∃ i : Fin (T + 1),
        (∃ w' : MPState V (mpChCap ell) (mpCbCap ell) 0,
          mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) w' p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
            (Nat.le_of_lt_succ i.isLt) w')) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
          ¬ G₀ i w' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) ∨
        (∃ j' : Fin (q - 2), ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j'.val + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j'.val + 1) (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) w' p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j'.val + 1)
            (by omega) i.val (Nat.le_of_lt_succ i.isLt) w')) <
            (2 : ℝ) ^ (mpEllS ell (j'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          G_all j'.val (by omega) i w'.prevCur
            (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2) ∧
          ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j'.val (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) w'
            (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))
    let stopSigVal : X × (Fin T → A) → Prop := fun p =>
      ∃ j : Fin (q - 1), ∃ i : Fin (T + 1),
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) u p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
            (by omega) i.val (Nat.le_of_lt_succ i.isLt) u)) <
            (2 : ℝ) ^ (mpEllS ell (j.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega)
              i.val (Nat.le_of_lt_succ i.isLt) u) p.1 ∧
          G_all j.val (by omega) i u.prevCur
            (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)
    let stopCb : X × (Fin T → A) → Prop := fun p =>
      ∃ j : Fin (q - 1), ∃ i : Fin T,
        ∃ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j.val,
          v_prev.IsFinalConsistent ∧
          mpReachFull B M k_ext r_ext ell ell_sigv j.val (by omega) T le_rfl v_prev p ∧
          (mpCoupledPasses B.step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
            (by linarith) j.val (by omega)
            (mp_coupled_eta_bounds hq j.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo).1
            (mp_coupled_eta_bounds hq j.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo).2
            (MPState.liftStart v_prev (B.bridge ⟨j.val + 1, by omega⟩
              (v_prev.curV (Fin.last j.val))))
            (MPState.liftStart_isLayerZero _ _)).biasOverflowAt i v' p ∧
          G_all j.val (by omega) i.succ v'
            (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.succ.isLt) A p.2).2)
    -- Step 1: Deterministic cover lemma (`¬ mpGoodEvent → one of the 7 stopping events`).
    have hcover : ∀ p : X × (Fin T → A),
        ¬ mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega) p →
        stop0 p ∨ stopCh p ∨ stopBad p ∨ stopSigState p ∨ stopBadTrans p ∨
          stopSigVal p ∨ stopCb p := by
      intro p hnotG
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨hns0, hnsCh, hnsBad, hnsSS, hnsBT, hnsSV, hnsCb⟩
      -- Helper 1: every reachable state at any pass `t < q` is non-significant.
      have h_l2 : ∀ (t : ℕ) (ht : t < q) (i : Fin (T + 1))
          (u : MPState V (mpChCap ell) (mpCbCap ell) t),
          mpReachFull B M k_ext r_ext ell ell_sigv t ht i.val (Nat.le_of_lt_succ i.isLt) u p →
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t ht i.val
            (Nat.le_of_lt_succ i.isLt) u)) <
            (2 : ℝ) ^ (mpEllS ell t) * (Fintype.card X : ℝ)⁻¹ := by
        intro t ht i u hru
        by_contra hge; push Not at hge
        cases t with
        | zero => exact hns0 (Or.inl ⟨i, u, hru, hge⟩)
        | succ t' => exact hnsSS ⟨⟨t', by omega⟩, i, u, hru, hge⟩
      -- Helper 2: every reachable state at pass `j < q - 1` satisfies `G_all j`.
      have h_Gok : ∀ (j : ℕ) (hj : j + 1 < q) (i : Fin (T + 1))
          (w' : MPState V (mpChCap ell) (mpCbCap ell) j),
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i.val
            (Nat.le_of_lt_succ i.isLt) w' p →
          G_all j hj i w' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2) := by
        intro j
        induction j with
        | zero =>
          intro hj i w' hrw
          by_contra hng
          exact hnsBT ⟨i, Or.inl ⟨w', hrw, h_l2 0 h0 i w' hrw, hng⟩⟩
        | succ j' ihj =>
          intro hj i w' hrw
          have hprev_G := ihj (by omega) i w'.prevCur
            (mpReachFull_implies_prevCur B M k_ext r_ext ell ell_sigv j' (by omega) i.val
              (Nat.le_of_lt_succ i.isLt) w' p hrw)
          by_contra hng
          exact hnsBT ⟨i, Or.inr ⟨⟨j', by omega⟩, w', hrw, h_l2 (j' + 1) (by omega) i w' hrw,
            hprev_G, hng⟩⟩
      -- Helper 3: every reachable state at any pass `t < q` is not a significant value.
      have h_val : ∀ (t : ℕ) (ht : t < q) (i : Fin (T + 1))
          (u : MPState V (mpChCap ell) (mpCbCap ell) t),
          mpReachFull B M k_ext r_ext ell ell_sigv t ht i.val (Nat.le_of_lt_succ i.isLt) u p →
          condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv t ht i.val
            (Nat.le_of_lt_succ i.isLt) u) p.1 <
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ := by
        intro t ht i u hru
        by_contra hge; push Not at hge
        cases t with
        | zero => exact hns0 (Or.inr (Or.inl ⟨i, u, hru, h_l2 0 h0 i u hru, hge⟩))
        | succ t' =>
          have hG := h_Gok t' ht i u.prevCur
            (mpReachFull_implies_prevCur B M k_ext r_ext ell ell_sigv t' ht i.val
              (Nat.le_of_lt_succ i.isLt) u p hru)
          exact hnsSV ⟨⟨t', by omega⟩, i, u, hru, h_l2 (t' + 1) ht i u hru, hge, hG⟩
      -- Helper 4: trace every pass `t < q` through all layers `0..T` without stopping!
      have h_survive : ∀ (t : ℕ) (ht : t < q),
          ∃ v : MPState V (mpChCap ell) (mpCbCap ell) t,
            v.IsFinalConsistent ∧ mpReachFull B M k_ext r_ext ell ell_sigv t ht T le_rfl v p := by
        intro t
        induction t with
        | zero =>
          intro h0'
          have hk_all : ∀ (k : ℕ) (hk : k ≤ T),
              ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
                mpReachFull B M k_ext r_ext ell ell_sigv 0 h0' k hk u p := by
            intro k
            induction k with
            | zero =>
              intro hk0
              refine ⟨MPState.startZero (B.bridge ⟨0, h0'⟩ B.start),
                ⟨rfl, fun t => Fin.elim0 t⟩, ?_⟩
              rw [mpReachFullCore_zero_pass, mpReachPassCore_zero]
              exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
            | succ k ihk =>
              intro hk
              rcases ihk (Nat.le_of_succ_le hk) with ⟨u, hru⟩
              have hl2 := h_l2 0 h0' ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ u hru
              have hval := h_val 0 h0' ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ u hru
              have hbad : |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x))
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0' k
                    (Nat.le_of_succ_le hk) u))| <
                  2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
                by_contra hge; push Not at hge
                exact hns0 (Or.inr (Or.inr ⟨⟨k, hk⟩, u, hru, hl2, hge⟩))
              set v := mpStepCore B.step M k_ext r_ext ell ell_sigv 0 h0' k hk u
                (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)
              have hsh := mpStepCore_sameHistory B.step M k_ext r_ext ell ell_sigv 0 h0' k hk u
                (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)
              refine ⟨v, hru.1.of_sameHistory hsh, ?_⟩
              rw [mpReachFullCore_zero_pass, mpReachPassCore_succ_iff_edgeOK]
              have hru_pass := (mpReachFullCore_zero_pass B.step M k_ext r_ext ell ell_sigv k
                (Nat.le_of_succ_le hk) h0' u p).mp hru.2
              have hmass0 : 0 < massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0' k
                    (Nat.le_of_succ_le hk) u)) := by
                have hpos_r : 0 < unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0'
                    k (Nat.le_of_succ_le hk) u) := (unifProb_pos_iff _).mpr ⟨p, hru_pass⟩
                have hpos_and : 0 < unifProb (fun q : X × (Fin T → A) =>
                    mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0' k
                      (Nat.le_of_succ_le hk) u q ∧
                    M (p.2 ⟨k, hk⟩) q.1 = M (p.2 ⟨k, hk⟩) p.1) :=
                  (unifProb_pos_iff _).mpr ⟨p, hru_pass, rfl⟩
                rw [unifProb_and_of_X_pred_massOf
                  (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0' k
                    (Nat.le_of_succ_le hk) u)
                  (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)] at hpos_and
                exact pos_of_mul_pos_right hpos_and (le_of_lt hpos_r)
              refine ⟨u, hru_pass, fun s => ?_, ⟨hl2, hbad, hmass0⟩, rfl⟩
              have hs0 : s.val = 0 := by omega
              obtain rfl : s = 0 := Fin.ext hs0
              simpa only [Fin.val_zero, MPState.projCur_self] using hval
          rcases hk_all T le_rfl with ⟨v, hrv⟩
          exact ⟨v, ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩, hrv⟩
        | succ j ihj =>
          intro hj
          rcases ihj (by omega) with ⟨v_prev, hc_prev, hr_prev⟩
          set u₀ := MPState.liftStart v_prev (B.bridge ⟨j + 1, hj⟩ (v_prev.curV (Fin.last j)))
          have hbu₀ : MPState.BridgeCompat B hj u₀ := by
            refine ⟨?_, fun s => ?_⟩
            · simp only [u₀, MPState.liftStart_starts]
              have h0s : (⟨0, Nat.zero_lt_succ (j + 1)⟩ : Fin (j + 2)) =
                  (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1)).castSucc := rfl
              rw [h0s, Fin.snoc_castSucc]; exact hr_prev.1.1
            · refine Fin.lastCases ?_ (fun s' => ?_) s
              · simp only [u₀, MPState.liftStart_starts, MPState.liftStart_ends, Fin.succ_last,
                  Fin.snoc_last, Fin.val_last]
              · simp only [u₀, MPState.liftStart_starts, MPState.liftStart_ends]
                have h1 : s'.castSucc.succ = s'.succ.castSucc := rfl
                rw [h1, Fin.snoc_castSucc, hr_prev.1.2 s', ← hc_prev.1 s']; rfl
          have hsh_vp : MPState.SameHistory u₀.prevCur v_prev := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · funext s
              simp only [u₀, MPState.prevCur_starts, MPState.liftStart_starts, Fin.snoc_castSucc]
            · funext s; exact hc_prev.1 s
            · funext s; exact hc_prev.2.1 s
            · funext s; exact hc_prev.2.2 s
          have hprev_pass := (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv
            j (by omega) v_prev hc_prev p).mp hr_prev.2
          have hk_all : ∀ (k : ℕ) (hk : k ≤ T),
              ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
                MPState.SameHistory u₀ u ∧
                mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj k hk u p := by
            intro k
            induction k with
            | zero =>
              intro hk0
              refine ⟨u₀, ⟨rfl, rfl, rfl, rfl⟩, hbu₀, ?_⟩
              rw [mpReachFullCore_succ_pass, MPState.liftStart_prevFinal _ _ hc_prev,
                mpReachPassCore_zero]
              exact ⟨hr_prev.2, MPState.liftStart_isLayerZero _ _⟩
            | succ k ihk =>
              intro hk
              rcases ihk (Nat.le_of_succ_le hk) with ⟨u, hshu, hru⟩
              have hk_le : k ≤ T := Nat.le_of_succ_le hk
              have hru_pass := ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv j hj
                k hk_le u p).mp hru.2).2
              have hru_pc := mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j hj
                k hk_le u p hru_pass
              have hsh_pc : MPState.SameHistory u.prevCur v_prev := by
                have h1 : MPState.SameHistory u₀.prevCur u.prevCur :=
                  ⟨congrArg (· ∘ Fin.castSucc) hshu.1, congrArg (· ∘ Fin.castSucc) hshu.2.1,
                   funext fun s => congrFun hshu.2.2.1 s.castSucc,
                   funext fun s => congrFun hshu.2.2.2 s.castSucc⟩
                exact mpSameHistory_trans (mpSameHistory_symm h1) hsh_vp
              have hedge_prev := mpReachPassCore_implies_edgeOK_of_final B.step M k_ext r_ext ell
                ell_sigv j (by omega) k hk u.prevCur v_prev p hsh_pc hru_pc hprev_pass
              have hval_all : ∀ s : Fin (j + 2),
                  condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv s.val (by omega)
                    k hk_le (u.projCur s.val (Nat.le_of_lt_succ s.isLt))) p.1 <
                    (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ := fun s =>
                h_val s.val (by omega) ⟨k, Nat.lt_succ_of_le hk_le⟩ (u.projCur s.val _)
                  (mpReachFull_implies_projCur B M k_ext r_ext ell ell_sigv (j + 1) hj s.val _ k
                    hk_le u p hru)
              have hl2 := h_l2 (j + 1) hj ⟨k, Nat.lt_succ_of_le hk_le⟩ u hru
              set idx : Fin T := ⟨k, hk⟩
              set a := p.2 idx
              set b := M a p.1
              have hbad : ¬ (2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                    |innerX (fun x => signReal (M a x))
                      (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k
                        hk_le u))| ∧
                  ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a) := by
                rintro ⟨h1, h2⟩
                exact hnsBad ⟨⟨j, by omega⟩, idx, u, hru, hl2, h1, h2⟩
              have hch : (if mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
                    then (u.curCh (Fin.last (j + 1))).val + 1 else (u.curCh (Fin.last (j + 1))).val)
                  ≤ mpChCap ell (j + 1) := by
                by_cases hh : mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
                · simp only [hh, ↓reduceIte]
                  by_contra hgt; push Not at hgt
                  exact hnsCh ⟨⟨j, by omega⟩, idx, u, hru, hh, hgt⟩
                · simp only [hh, ↓reduceIte]; exact Nat.le_of_lt_succ (u.curCh _).isLt
              set Δ := biasDelta (massOf (fun x => M a x = b)
                (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  hk_le u)))
              have hcb : (if mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
                    then (u.curCb (Fin.last (j + 1))).val + Δ else (u.curCb (Fin.last (j + 1))).val)
                  ≤ mpCbCap ell (j + 1) := by
                by_cases hh : mpHighCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
                · simp only [hh, ↓reduceIte]
                  by_contra hgt; push Not at hgt
                  have hcb_gt : mpEllBias ell (j + 1) <
                      ((u.curCb (Fin.last (j + 1))).val : ℝ) + (Δ : ℝ) := by
                    have hnat : mpCbCap ell (j + 1) + 1 ≤ (u.curCb (Fin.last (j + 1))).val + Δ := by
                      omega
                    have hreal : ((mpCbCap ell (j + 1) + 1 : ℕ) : ℝ) ≤
                        (((u.curCb (Fin.last (j + 1))).val + Δ : ℕ) : ℝ) := by exact_mod_cast hnat
                    have hfl : mpEllBias ell (j + 1) < (mpCbCap ell (j + 1) : ℝ) + 1 := by
                      rw [mpCbCap_succ]
                      exact Nat.lt_floor_add_one (mpEllBias ell (j + 1))
                    push_cast at hreal; linarith
                  set v' := mpStepCore B.step M k_ext r_ext ell ell_sigv j (by omega) k hk
                    u.prevCur a b
                  have hv'_pass : mpReachPassCore B.step M k_ext r_ext ell ell_sigv j (by omega)
                      (k + 1) hk v' p := by
                    rw [mpReachPassCore_succ_iff_edgeOK]
                    refine ⟨u.prevCur, hru_pc, fun s => ?_, hedge_prev, rfl⟩
                    have hs := hval_all s.castSucc
                    simp only [Fin.val_castSucc] at hs
                    rwa [MPState.projCur_le u s.val (Nat.le_of_lt_succ s.isLt)] at hs
                  have hsh_v' := mpStepCore_sameHistory B.step M k_ext r_ext ell ell_sigv j
                    (by omega) k hk u.prevCur a b
                  have hv'_rf : mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) (k + 1) hk
                      v' p := by
                    refine ⟨hru.1.prevCur.of_sameHistory hsh_v', ?_⟩
                    cases j with
                    | zero =>
                      exact (mpReachFullCore_zero_pass B.step M k_ext r_ext ell ell_sigv
                        (k + 1) hk (by omega) v' p).mpr hv'_pass
                    | succ j'' =>
                      rw [mpReachFullCore_succ_pass]
                      have hprev'' := ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv
                        j'' (by omega) T le_rfl v_prev p).mp hr_prev.2).1
                      have hpf_eq : v'.prevFinal = v_prev.prevFinal := by
                        have hsh_tot := mpSameHistory_trans (mpSameHistory_symm hsh_v') hsh_pc
                        ext s
                        · exact congrFun hsh_tot.1 s.castSucc
                        · exact congrFun hsh_tot.2.1 s.castSucc
                        · exact congrArg Fin.val (congrFun hsh_tot.2.2.1 s.castSucc)
                        · exact congrArg Fin.val (congrFun hsh_tot.2.2.2 s.castSucc)
                        · exact congrFun hsh_tot.2.1 s
                        · exact congrArg Fin.val (congrFun hsh_tot.2.2.1 s)
                        · exact congrArg Fin.val (congrFun hsh_tot.2.2.2 s)
                      rw [hpf_eq]
                      exact ⟨hprev'', hv'_pass⟩
                  have hv'_G := h_Gok j hj idx.succ v' hv'_rf
                  have hη := mp_coupled_eta_bounds hq j hj hr_ge1 hr_rext hr_ell hsigv_lo
                  set C := mpCoupledPasses B.step M (k_ext := k_ext) (r_ext := r_ext)
                    (ell_sigv := ell_sigv) (by linarith) j hj hη.1 hη.2 u₀
                    (MPState.liftStart_isLayerZero _ _)
                  have hov_ev : C.biasOverflowAt idx v' p := by
                    rw [CoupledPasses.biasOverflowAt_iff]
                    refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [mpCoupledPasses_reach₂_iff]; exact ⟨hshu, hru_pass⟩
                    · rw [mpCoupledPasses_proj_eq, mpCoupledPasses_edgeReach₁_iff]
                      refine ⟨⟨congrArg (· ∘ Fin.castSucc) hshu.1,
                          congrArg (· ∘ Fin.castSucc) hshu.2.1,
                          funext fun s => congrFun hshu.2.2.1 s.castSucc,
                          funext fun s => congrFun hshu.2.2.2 s.castSucc⟩,
                        hru_pc, fun s => ?_, hedge_prev, rfl, rfl⟩
                      have hs := hval_all s.castSucc
                      simp only [Fin.val_castSucc] at hs
                      rwa [MPState.projCur_le u s.val (Nat.le_of_lt_succ s.isLt)] at hs
                    · rw [mpCoupledPasses_proj_eq, mpCoupledPasses_step₁_eq]
                    · rw [mpCoupledPasses_potEdgeOK_iff]
                      exact ⟨hedge_prev, hl2, hbad, hch⟩
                    · rw [mpCoupledPasses_high₂_iff]; exact hh
                    · rw [mpCoupledPasses_cb₂_eq, CoupledPasses.labelProb_eq]
                      have hcd : condDistX (C.reach₂ idx.castSucc u) =
                          condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k
                            hk_le u) :=
                        condDistX_congr fun q => by
                          rw [mpCoupledPasses_reach₂_iff]; exact and_iff_right hshu
                      rw [hcd]
                      exact hcb_gt
                  exact hnsCb ⟨⟨j, by omega⟩, idx, v', v_prev, hc_prev, hr_prev, hov_ev, hv'_G⟩
                · simp only [hh, ↓reduceIte]; exact Nat.le_of_lt_succ (u.curCb _).isLt
              have hmass_pos : 0 < massOf (fun x => M a x = b)
                  (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    hk_le u)) := by
                have hpos_r : 0 < unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv
                    (j + 1) hj k hk_le u) := (unifProb_pos_iff _).mpr ⟨p, hru_pass⟩
                have hpos_and : 0 < unifProb (fun q : X × (Fin T → A) =>
                    mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk_le u q ∧
                    M a q.1 = b) := (unifProb_pos_iff _).mpr ⟨p, hru_pass, rfl⟩
                rw [unifProb_and_of_X_pred_massOf
                  (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk_le u)
                  (fun x => M a x = b)] at hpos_and
                exact pos_of_mul_pos_right hpos_and (le_of_lt hpos_r)
              set v := mpStepCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a b
              have hsh_uv := mpStepCore_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj
                k hk u a b
              have hsh_u0v := mpSameHistory_trans hshu hsh_uv
              have hpf_eq : v.prevFinal = v_prev := by
                have h1 : v.prevFinal = u₀.prevFinal := by
                  ext s
                  · exact congrFun hsh_u0v.1.symm s.castSucc
                  · exact congrFun hsh_u0v.2.1.symm s.castSucc
                  · exact congrArg Fin.val (congrFun hsh_u0v.2.2.1.symm s.castSucc)
                  · exact congrArg Fin.val (congrFun hsh_u0v.2.2.2.symm s.castSucc)
                  · exact congrFun hsh_u0v.2.1.symm s
                  · exact congrArg Fin.val (congrFun hsh_u0v.2.2.1.symm s)
                  · exact congrArg Fin.val (congrFun hsh_u0v.2.2.2.symm s)
                rw [h1, MPState.liftStart_prevFinal _ _ hc_prev]
              refine ⟨v, hsh_u0v, hbu₀.of_sameHistory hsh_u0v, ?_⟩
              rw [mpReachFullCore_succ_pass, hpf_eq]
              refine ⟨hr_prev.2, ?_⟩
              rw [mpReachPassCore_succ_iff_edgeOK]
              exact ⟨u, hru_pass, hval_all, ⟨hedge_prev, hl2, hbad, hch, hcb, hmass_pos⟩, rfl⟩
          rcases hk_all T le_rfl with ⟨v, hsh_u0v, hrv⟩
          have hv_pass := ((mpReachFullCore_succ_pass B.step M k_ext r_ext ell ell_sigv j hj T
            le_rfl v p).mp hrv.2).2
          have hsh_vpc : MPState.SameHistory v.prevCur v_prev := by
            have h1 : MPState.SameHistory u₀.prevCur v.prevCur :=
              ⟨congrArg (· ∘ Fin.castSucc) hsh_u0v.1, congrArg (· ∘ Fin.castSucc) hsh_u0v.2.1,
               funext fun s => congrFun hsh_u0v.2.2.1 s.castSucc,
               funext fun s => congrFun hsh_u0v.2.2.2 s.castSucc⟩
            exact mpSameHistory_trans (mpSameHistory_symm h1) hsh_vp
          have hv_pc_eq : v.prevCur = v_prev := mpReachPassCore_disjoint B.step M k_ext r_ext ell
            ell_sigv j (by omega) T le_rfl v.prevCur v_prev p hsh_vpc
            (mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j hj T le_rfl v p
              hv_pass) hprev_pass
          have hcv : v.IsFinalConsistent := by
            refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
            · rw [← congrFun hsh_u0v.2.1 s]; exact congrArg (fun w => w.curV s) hv_pc_eq
            · rw [← congrFun hsh_u0v.2.2.1 s]; exact congrArg (fun w => w.curCh s) hv_pc_eq
            · rw [← congrFun hsh_u0v.2.2.2 s]; exact congrArg (fun w => w.curCb s) hv_pc_eq
          exact ⟨v, hcv, hrv⟩
      rcases h_survive (q - 1) (by omega) with ⟨v, hcv, hrv⟩
      apply hnotG
      refine ⟨v, hcv, hrv, fun s => ?_⟩
      have hrf_s := mpReachFull_implies_projCur B M k_ext r_ext ell ell_sigv (q - 1) (by omega)
        s.val (by omega) T le_rfl v p hrv
      exact ⟨h_l2 s.val s.isLt ⟨T, Nat.lt_succ_self T⟩ _ hrf_s,
        h_val s.val s.isLt ⟨T, Nat.lt_succ_self T⟩ _ hrf_s⟩
    -- Step 2: Bound each of the 7 stopping events and sum!
    have hb0 : unifProb stop0 ≤ (3 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
      mp_stopPass0_le B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi hk_ext hcardV hT
    have hbCh : unifProb stopCh ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
      calc unifProb stopCh
          = unifProb (fun p => ∃ j ∈ (Finset.univ : Finset (Fin (q - 1))),
              ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
                mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
                  (Nat.le_of_lt i.isLt) u p ∧
                mpHighCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val i.isLt u
                  (p.2 i) ∧
                mpChCap ell (j.val + 1) < (u.curCh (Fin.last (j.val + 1))).val + 1) :=
            unifProb_congr fun _ => by simp only [stopCh, Finset.mem_univ, true_and]
        _ ≤ ∑ j : Fin (q - 1), (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun j _ =>
              mp_stopChOv_le B M hq j.val (by omega) hr_ge1 hr_ell hk_ext hcardV hT)
        _ = (1 / 64 : ℝ) * ∑ j : Fin (q - 1), (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
            mul_le_mul_of_nonneg_left (sum_two_rpow_neg_succ_le (q - 1) (-20 * ell)) (by norm_num)
    have hbBad : unifProb stopBad ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
      calc unifProb stopBad
          = unifProb (fun p => ∃ j ∈ (Finset.univ : Finset (Fin (q - 1))),
              ∃ i : Fin T, ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
                mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
                  (Nat.le_of_lt i.isLt) u p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
                  (by omega) i.val (Nat.le_of_lt i.isLt) u)) <
                  (2 : ℝ) ^ (mpEllS ell (j.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
                2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                  |innerX (fun x => signReal (M (p.2 i) x))
                    (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
                      (by omega) i.val (Nat.le_of_lt i.isLt) u))| ∧
                ¬ mpHighCore B.step M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val i.isLt u
                  (p.2 i)) :=
            unifProb_congr fun _ => by simp only [stopBad, Finset.mem_univ, true_and]
        _ ≤ ∑ j : Fin (q - 1), (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun j _ =>
              mp_stopBad_le B M hM hq j.val (by omega) hr_ge1 hr_ell hsigv_lo hsigv_hi hk_ext hT)
        _ = (1 / 64 : ℝ) * ∑ j : Fin (q - 1), (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
            mul_le_mul_of_nonneg_left (sum_two_rpow_neg_succ_le (q - 1) (-20 * ell)) (by norm_num)
    have hbSS : unifProb stopSigState ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
      calc unifProb stopSigState
          = unifProb (fun p => ∃ j ∈ (Finset.univ : Finset (Fin (q - 1))),
              ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
                mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
                  (Nat.le_of_lt_succ i.isLt) u p ∧
                (2 : ℝ) ^ (mpEllS ell (j.val + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
                  l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
                    (by omega) i.val (Nat.le_of_lt_succ i.isLt) u))) :=
            unifProb_congr fun _ => by simp only [stopSigState, Finset.mem_univ, true_and]
        _ ≤ ∑ j : Fin (q - 1), (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun j _ =>
              mp_stopSigState_le B M hM hq j.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
                hk_ext hcardV hT)
        _ = (1 / 64 : ℝ) * ∑ j : Fin (q - 1), (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
            mul_le_mul_of_nonneg_left (sum_two_rpow_neg_succ_le (q - 1) (-20 * ell)) (by norm_num)
    have hbBT : unifProb stopBadTrans ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
      have hlayer : ∀ i : Fin (T + 1),
          unifProb (fun p =>
            (∃ w' : MPState V (mpChCap ell) (mpCbCap ell) 0,
              mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt) w' p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                (Nat.le_of_lt_succ i.isLt) w')) <
                (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
              ¬ G₀ i w' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) ∨
            (∃ j' : Fin (q - 2), ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j'.val + 1),
              mpReachFull B M k_ext r_ext ell ell_sigv (j'.val + 1) (by omega) i.val
                (Nat.le_of_lt_succ i.isLt) w' p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j'.val + 1)
                (by omega) i.val (Nat.le_of_lt_succ i.isLt) w')) <
                (2 : ℝ) ^ (mpEllS ell (j'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
              G_all j'.val (by omega) i w'.prevCur
                (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2) ∧
              ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j'.val (by omega) i.val
                (Nat.le_of_lt_succ i.isLt) w'
                (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))) ≤
          (2 : ℝ) ^ (-40 * ell + 1) := by
        intro i
        have h0_le := mpBadTrans_zero_le B M (k_ext := k_ext) (r_ext := r_ext)
          (ell_sigv := ell_sigv) hq hell_ge15 i.val (Nat.le_of_lt_succ i.isLt) (G₀ i)
          (fun w' => (hG₀_spec i w').1)
        have hrest_le : unifProb (fun p =>
              ∃ j' : Fin (q - 2), ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j'.val + 1),
                mpReachFull B M k_ext r_ext ell ell_sigv (j'.val + 1) (by omega) i.val
                  (Nat.le_of_lt_succ i.isLt) w' p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j'.val + 1)
                  (by omega) i.val (Nat.le_of_lt_succ i.isLt) w')) <
                  (2 : ℝ) ^ (mpEllS ell (j'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
                G_all j'.val (by omega) i w'.prevCur
                  (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2) ∧
                ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j'.val (by omega) i.val
                  (Nat.le_of_lt_succ i.isLt) w'
                  (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) ≤
            (2 : ℝ) ^ (-100 * ell - 8) := by
          calc _ = unifProb (fun p => ∃ j' ∈ (Finset.univ : Finset (Fin (q - 2))),
                    ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j'.val + 1),
                      mpReachFull B M k_ext r_ext ell ell_sigv (j'.val + 1) (by omega) i.val
                        (Nat.le_of_lt_succ i.isLt) w' p ∧
                      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv
                        (j'.val + 1) (by omega) i.val (Nat.le_of_lt_succ i.isLt) w')) <
                        (2 : ℝ) ^ (mpEllS ell (j'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
                      G_all j'.val (by omega) i w'.prevCur
                        (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2) ∧
                      ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j'.val (by omega) i.val
                        (Nat.le_of_lt_succ i.isLt) w'
                        (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) :=
                  unifProb_congr fun _ => by simp
            _ ≤ ∑ j' : Fin (q - 2),
                  (2 : ℝ) ^ (-100 * ell - 8 - ((j'.val + 1 : ℕ) : ℝ)) := by
                refine (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun j' _ => ?_)
                have hst := mpBadTrans_step_le B M hq j'.val (by omega) (hIH (j'.val + 2)
                  (by omega)) hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi hk_ext hcardV hT i.val
                  (Nat.le_of_lt_succ i.isLt) (G_all j'.val (by omega) i)
                  (hG_flat j'.val (by omega) i)
                refine hst.trans (le_of_eq ?_)
                congr 1; ring
            _ ≤ (2 : ℝ) ^ (-100 * ell - 8) := sum_two_rpow_neg_succ_le (q - 2) (-100 * ell - 8)
        have hle_sum := (unifProb_or_le _ _).trans (add_le_add h0_le hrest_le)
        have hsmall : (2 : ℝ) ^ (-100 * ell - 8) ≤ (2 : ℝ) ^ (-40 * ell) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2x : (2 : ℝ) ^ (-40 * ell) + (2 : ℝ) ^ (-40 * ell) = (2 : ℝ) ^ (-40 * ell + 1) := by
          rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
        linarith
      calc unifProb stopBadTrans
          = unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin (T + 1))),
              (∃ w' : MPState V (mpChCap ell) (mpCbCap ell) 0,
                mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i.val (Nat.le_of_lt_succ i.isLt)
                  w' p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i.val
                  (Nat.le_of_lt_succ i.isLt) w')) <
                  (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
                ¬ G₀ i w' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) ∨
              (∃ j' : Fin (q - 2), ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j'.val + 1),
                mpReachFull B M k_ext r_ext ell ell_sigv (j'.val + 1) (by omega) i.val
                  (Nat.le_of_lt_succ i.isLt) w' p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j'.val + 1)
                  (by omega) i.val (Nat.le_of_lt_succ i.isLt) w')) <
                  (2 : ℝ) ^ (mpEllS ell (j'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
                G_all j'.val (by omega) i w'.prevCur
                  (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2) ∧
                ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j'.val (by omega) i.val
                  (Nat.le_of_lt_succ i.isLt) w'
                  (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))) :=
            unifProb_congr fun _ => by simp only [stopBadTrans, Finset.mem_univ, true_and]
        _ ≤ ∑ _i : Fin (T + 1), (2 : ℝ) ^ (-40 * ell + 1) :=
            (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hlayer i)
        _ = ((T : ℝ) + 1) * (2 : ℝ) ^ (-40 * ell + 1) := by simp [Nat.cast_add, Nat.cast_one]
        _ ≤ (2 : ℝ) ^ (r_len + 1) * (2 : ℝ) ^ (-40 * ell + 1) :=
            mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (r_len + 2 - 40 * ell) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-20 * ell - 6) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
            rw [Real.rpow_sub (by norm_num)]; norm_num; ring
    have hbSV : unifProb stopSigVal ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
      calc unifProb stopSigVal
          = unifProb (fun p => ∃ j ∈ (Finset.univ : Finset (Fin (q - 1))),
              ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j.val + 1),
                mpReachFull B M k_ext r_ext ell ell_sigv (j.val + 1) (by omega) i.val
                  (Nat.le_of_lt_succ i.isLt) u p ∧
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
                  (by omega) i.val (Nat.le_of_lt_succ i.isLt) u)) <
                  (2 : ℝ) ^ (mpEllS ell (j.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
                (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                  condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j.val + 1)
                    (by omega) i.val (Nat.le_of_lt_succ i.isLt) u) p.1 ∧
                G_all j.val (by omega) i u.prevCur
                  (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) :=
            unifProb_congr fun _ => by simp only [stopSigVal, Finset.mem_univ, true_and]
        _ ≤ ∑ j : Fin (q - 1), (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun j _ =>
              mp_stopSigVal_on_good_le B M hq j.val (by omega) hr_ge1 hr_ell hsigv_lo hT
                (G_all j.val (by omega)) (hG_flat j.val (by omega)))
        _ = (1 / 64 : ℝ) * ∑ j : Fin (q - 1), (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
            mul_le_mul_of_nonneg_left (sum_two_rpow_neg_succ_le (q - 1) (-20 * ell)) (by norm_num)
    have hbCb : unifProb stopCb ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
      calc unifProb stopCb
          = unifProb (fun p => ∃ j ∈ (Finset.univ : Finset (Fin (q - 1))),
              ∃ i : Fin T, ∃ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j.val,
                v_prev.IsFinalConsistent ∧
                mpReachFull B M k_ext r_ext ell ell_sigv j.val (by omega) T le_rfl v_prev p ∧
                (mpCoupledPasses B.step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
                  (by linarith) j.val (by omega)
                  (mp_coupled_eta_bounds hq j.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo).1
                  (mp_coupled_eta_bounds hq j.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo).2
                  (MPState.liftStart v_prev (B.bridge ⟨j.val + 1, by omega⟩
                    (v_prev.curV (Fin.last j.val))))
                  (MPState.liftStart_isLayerZero _ _)).biasOverflowAt i v' p ∧
                G_all j.val (by omega) i.succ v'
                  (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.succ.isLt) A p.2).2)) :=
            unifProb_congr fun _ => by simp only [stopCb, Finset.mem_univ, true_and]
        _ ≤ ∑ j : Fin (q - 1), (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun j _ =>
              mp_stopCbOv_on_good_le B M hq j.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo hT
                (G_all j.val (by omega)) (hG_flat j.val (by omega)))
        _ = (1 / 64 : ℝ) * ∑ j : Fin (q - 1), (2 : ℝ) ^ (-20 * ell - ((j.val + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
            mul_le_mul_of_nonneg_left (sum_two_rpow_neg_succ_le (q - 1) (-20 * ell)) (by norm_num)
    have hsum_all : unifProb (fun p => ¬ mpGoodEvent B M k_ext r_ext ell ell_sigv (by omega) p) ≤
        unifProb stop0 + unifProb stopCh + unifProb stopBad + unifProb stopSigState +
          unifProb stopBadTrans + unifProb stopSigVal + unifProb stopCb := by
      have h0' := unifProb_mono hcover
      have h1 := unifProb_or_le stop0 (fun p => stopCh p ∨ stopBad p ∨ stopSigState p ∨
        stopBadTrans p ∨ stopSigVal p ∨ stopCb p)
      have h2 := unifProb_or_le stopCh (fun p => stopBad p ∨ stopSigState p ∨ stopBadTrans p ∨
        stopSigVal p ∨ stopCb p)
      have h3 := unifProb_or_le stopBad (fun p => stopSigState p ∨ stopBadTrans p ∨ stopSigVal p ∨
        stopCb p)
      have h4 := unifProb_or_le stopSigState (fun p => stopBadTrans p ∨ stopSigVal p ∨ stopCb p)
      have h5 := unifProb_or_le stopBadTrans (fun p => stopSigVal p ∨ stopCb p)
      have h6 := unifProb_or_le stopSigVal stopCb
      linarith
    have hfinal_exp : (2 : ℝ) ^ (-20 * ell) ≤ (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have hdiv : ell / (2 : ℝ) ^ q ≤ ell := div_le_self (by linarith) h2q
      linarith
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-20 * ell) := Real.rpow_nonneg (by norm_num) _
    linarith

/-! ### Unconditional Multi-Pass Pass-Elimination and Transfer Lemmas -/

/-- Shared layer-`i` bad-transfer probability bound for any pass `j` with `j + 1 < q`: using the
flat pass-`0` good family `G₀` and the recursive subprogram good events `mpSubGoodEvent`, reaching
any pass-`j` state `u'` at layer `i` where its good event fails has probability at most
`2^(-15 * ell)`. -/
private theorem mp_layer_bad_good_le {q T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) (i : ℕ) (hi : i ≤ T)
    (G₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 → X × (Fin (T - i) → A) → Prop)
    (hG₀_prob : ∀ w', unifProb (fun q => ¬ G₀ w' q) ≤ (2 : ℝ) ^ (-(90 * ell)))
    (hG₀_flat : ∀ w' w : MPState V (mpChCap ell) (mpCbCap ell) 0,
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ∧
        G₀ w' (p.1, (streamSplitEquiv hi A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' w p ∧
        G₀ w' (p.1, (streamSplitEquiv hi A p.2).2))) ≤
        (2 : ℝ) ^ (mpEllGood ell 0 + 1) * (Fintype.card X : ℝ)⁻¹) :
    let G_all : ∀ (t : ℕ), t + 1 < q → MPState V (mpChCap ell) (mpCbCap ell) t →
        X × (Fin (T - i) → A) → Prop := fun t ht u' =>
      match t, ht, u' with
      | 0, _, u' => G₀ u'
      | t' + 1, ht', u' => mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv t' ht' i hi u'
    unifProb (fun p : X × (Fin T → A) =>
      ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) j,
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i hi u' p ∧
        ¬ G_all j hj u' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (-15 * ell) := by
  classical
  dsimp only
  have hell_ge15 : 15 ≤ ell := by linarith
  have h0 : 0 < q := by omega
  let G_all : ∀ (t : ℕ), t + 1 < q → MPState V (mpChCap ell) (mpCbCap ell) t →
      X × (Fin (T - i) → A) → Prop := fun t ht u' =>
    match t, ht, u' with
    | 0, _, u' => G₀ u'
    | t' + 1, ht', u' => mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv t' ht' i hi u'
  have hG_flat : ∀ (t : ℕ) (ht : t + 1 < q) (u' u : MPState V (mpChCap ell) (mpCbCap ell) t),
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv t (by omega) i hi u' u p ∧
        G_all t ht u' (p.1, (streamSplitEquiv hi A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv t (by omega) i hi u' u p ∧
        G_all t ht u' (p.1, (streamSplitEquiv hi A p.2).2))) ≤
        (2 : ℝ) ^ (mpEllGood ell t + 1) * (Fintype.card X : ℝ)⁻¹ := by
    intro t ht u' u hpos
    cases t with
    | zero => exact hG₀_flat u' u hpos
    | succ t' => exact claim_multi_transfer_Gv_useful B M hell_ge15 t' ht i hi u' u hpos
  let EvSig0 : X × (Fin T → A) → Prop := fun p =>
    ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) 0,
      mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i hi u' p ∧
      (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ≤
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i hi u'))
  let EvSigPos : X × (Fin T → A) → Prop := fun p =>
    ∃ t : Fin (q - 1), ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) (t.val + 1),
      mpReachFull B M k_ext r_ext ell ell_sigv (t.val + 1) (by omega) i hi u' p ∧
      (2 : ℝ) ^ (mpEllS ell (t.val + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (t.val + 1)
          (by omega) i hi u'))
  let EvBT0 : X × (Fin T → A) → Prop := fun p =>
    ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) 0,
      mpReachFull B M k_ext r_ext ell ell_sigv 0 h0 i hi u' p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0 i hi u')) <
        (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
      ¬ G₀ u' (p.1, (streamSplitEquiv hi A p.2).2)
  let EvBTPos : X × (Fin T → A) → Prop := fun p =>
    ∃ t' : Fin (q - 2), ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) (t'.val + 1),
      mpReachFull B M k_ext r_ext ell ell_sigv (t'.val + 1) (by omega) i hi u' p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (t'.val + 1)
        (by omega) i hi u')) <
        (2 : ℝ) ^ (mpEllS ell (t'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
      G_all t'.val (by omega) u'.prevCur (p.1, (streamSplitEquiv hi A p.2).2) ∧
      ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv t'.val (by omega) i hi u'
        (p.1, (streamSplitEquiv hi A p.2).2)
  have hcov : ∀ p, (∃ u' : MPState V (mpChCap ell) (mpCbCap ell) j,
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i hi u' p ∧
        ¬ G_all j hj u' (p.1, (streamSplitEquiv hi A p.2).2)) →
      EvSig0 p ∨ EvSigPos p ∨ EvBT0 p ∨ EvBTPos p := by
    rintro p ⟨u', hru, hng⟩
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hns0, hnsP, hnb0, hnbP⟩
    have hG_ok : ∀ (t : ℕ) (ht : t + 1 < q) (w' : MPState V (mpChCap ell) (mpCbCap ell) t),
        mpReachFull B M k_ext r_ext ell ell_sigv t (by omega) i hi w' p →
        G_all t ht w' (p.1, (streamSplitEquiv hi A p.2).2) := by
      intro t
      induction t with
      | zero =>
        intro ht w' hrw
        have hl2 : l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 h0
            i hi w')) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ := by
          by_contra hge; push Not at hge; exact hns0 ⟨w', hrw, hge⟩
        by_contra hng0; exact hnb0 ⟨w', hrw, hl2, hng0⟩
      | succ t' iht =>
        intro ht w' hrw
        have hl2 : l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (t' + 1)
            (by omega) i hi w')) <
            (2 : ℝ) ^ (mpEllS ell (t' + 1)) * (Fintype.card X : ℝ)⁻¹ := by
          by_contra hge; push Not at hge; exact hnsP ⟨⟨t', by omega⟩, w', hrw, hge⟩
        have hprev := iht (by omega) w'.prevCur
          (mpReachFull_implies_prevCur B M k_ext r_ext ell ell_sigv t' (by omega) i hi w' p hrw)
        by_contra hng1; exact hnbP ⟨⟨t', by omega⟩, w', hrw, hl2, hprev, hng1⟩
    exact hng (hG_ok j hj u' hru)
  have hbSig0 : unifProb EvSig0 ≤ (3 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
    (unifProb_mono fun p ⟨u', h1, h2⟩ =>
      Or.inl ⟨⟨i, Nat.lt_succ_of_le hi⟩, u', h1, h2⟩).trans
      (mp_stopPass0_le B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi hk_ext hcardV hT)
  have hbSigPos : unifProb EvSigPos ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) := by
    calc unifProb EvSigPos
        = unifProb (fun p => ∃ t ∈ (Finset.univ : Finset (Fin (q - 1))),
            ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) (t.val + 1),
              mpReachFull B M k_ext r_ext ell ell_sigv (t.val + 1) (by omega) i hi u' p ∧
              (2 : ℝ) ^ (mpEllS ell (t.val + 1)) * (Fintype.card X : ℝ)⁻¹ ≤
                l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (t.val + 1)
                  (by omega) i hi u'))) :=
          unifProb_congr fun _ => by simp only [EvSigPos, Finset.mem_univ, true_and]
      _ ≤ ∑ t : Fin (q - 1), (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((t.val + 1 : ℕ) : ℝ)) :=
          (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun t _ =>
            (unifProb_mono fun p ⟨u', h1, h2⟩ =>
              ⟨⟨i, Nat.lt_succ_of_le hi⟩, u', h1, h2⟩).trans
              (mp_stopSigState_le B M hM hq t.val (by omega) hr_ge1 hr_rext hr_ell hsigv_lo
                hsigv_hi hk_ext hcardV hT))
      _ = (1 / 64 : ℝ) * ∑ t : Fin (q - 1), (2 : ℝ) ^ (-20 * ell - ((t.val + 1 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell) :=
          mul_le_mul_of_nonneg_left (sum_two_rpow_neg_succ_le (q - 1) (-20 * ell)) (by norm_num)
  have hbBT0 : unifProb EvBT0 ≤ (2 : ℝ) ^ (-40 * ell) :=
    mpBadTrans_zero_le B M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv) hq hell_ge15
      i hi G₀ hG₀_prob
  have hbBTPos : unifProb EvBTPos ≤ (2 : ℝ) ^ (-100 * ell - 8) := by
    calc unifProb EvBTPos
        = unifProb (fun p => ∃ t' ∈ (Finset.univ : Finset (Fin (q - 2))),
            ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) (t'.val + 1),
              mpReachFull B M k_ext r_ext ell ell_sigv (t'.val + 1) (by omega) i hi u' p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (t'.val + 1)
                (by omega) i hi u')) <
                (2 : ℝ) ^ (mpEllS ell (t'.val + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
              G_all t'.val (by omega) u'.prevCur (p.1, (streamSplitEquiv hi A p.2).2) ∧
              ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv t'.val (by omega) i hi u'
                (p.1, (streamSplitEquiv hi A p.2).2)) :=
          unifProb_congr fun _ => by simp only [EvBTPos, Finset.mem_univ, true_and]
      _ ≤ ∑ t' : Fin (q - 2), (2 : ℝ) ^ (-100 * ell - 8 - ((t'.val + 1 : ℕ) : ℝ)) := by
          refine (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun t' _ => ?_)
          have hst := mpBadTrans_step_le B M hq t'.val (by omega)
            (theo_multi_pass_bridged M hM (t'.val + 2)) hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
            hk_ext hcardV hT i hi (G_all t'.val (by omega)) (hG_flat t'.val (by omega))
          refine hst.trans (le_of_eq ?_); congr 1; ring
      _ ≤ (2 : ℝ) ^ (-100 * ell - 8) := sum_two_rpow_neg_succ_le (q - 2) (-100 * ell - 8)
  have hsum : unifProb (fun p : X × (Fin T → A) =>
        ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) j,
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i hi u' p ∧
          ¬ G_all j hj u' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      unifProb EvSig0 + unifProb EvSigPos + unifProb EvBT0 + unifProb EvBTPos := by
    have h0' := unifProb_mono hcov
    have h1 := unifProb_or_le EvSig0 (fun p => EvSigPos p ∨ EvBT0 p ∨ EvBTPos p)
    have h2 := unifProb_or_le EvSigPos (fun p => EvBT0 p ∨ EvBTPos p)
    have h3 := unifProb_or_le EvBT0 EvBTPos
    linarith
  have h1 : (2 : ℝ) ^ (-20 * ell) ≤ (2 : ℝ) ^ (-15 * ell) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-40 * ell) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-15 * ell) := by
    calc (2 : ℝ) ^ (-40 * ell) ≤ (2 : ℝ) ^ (-15 * ell - 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-15 * ell) := by rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  have h3 : (2 : ℝ) ^ (-100 * ell - 8) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-15 * ell) := by
    calc (2 : ℝ) ^ (-100 * ell - 8) ≤ (2 : ℝ) ^ (-15 * ell - 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-15 * ell) := by rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-15 * ell) := Real.rpow_nonneg (by norm_num) _
  linarith

/-- **Lemma (`lemma:pass-elimination`, `multi-pass-transfer.tex:498-503`)**:
For every `q ≥ 2`, `j' + 2 < q`, and layer `i ≤ T`, the probability of reaching a non-significant
pass-`(j' + 1)` state `w'` at layer `i` while `¬ mpSubGoodEvent w'` holds is at most
`2^((j' + 2 : ℝ) - ell)`. -/
theorem lemma_pass_elimination {q T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (j' : ℕ) (hj : j' + 2 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) (i : ℕ) (hi : i ≤ T) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
          i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
        ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
          (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (((j' + 2 : ℕ) : ℝ) - ell) := by
  let G₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 → X × (Fin (T - i) → A) → Prop := fun w' =>
    Classical.choose (mpPass0_exists_good B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
      hk_ext hcardV hT i hi w')
  have hG₀_spec := fun w' =>
    Classical.choose_spec (mpPass0_exists_good B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
      hk_ext hcardV hT i hi w')
  have hb := mp_layer_bad_good_le B M hM hq (j' + 1) hj hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
    hk_ext hcardV hT i hi G₀ (fun w' => (hG₀_spec w').1) (fun w' => (hG₀_spec w').2)
  refine (unifProb_mono fun p ⟨w', hrf, _, hng⟩ => ⟨w', hrf, hng⟩).trans (hb.trans ?_)
  have hjnn : (0 : ℝ) ≤ ((j' + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Lemma (`lemma:multi-pass-transfer`, `multi-pass-transfer.tex:5-19`)**:
Unconditional multi-pass transfer lemma. Fixing pass `j + 1 < q` (i.e., pass `j + 2` in 1-indexed
notation), layer `i ≤ T`, and any predicate `E : X → MPState ... (j + 1) → Prop`, if for every
consistent pair `(u', u)` of a layer-`i` bridge-compatible pass-`j` state `u'` and a final
consistent pass-`j` state `u` we have
`∑_{v ∈ S(u', u)} ℙ[(v_j → v) ∧ E(x, v)] ≤ 2^(-k) · ℙ[v_{j-1} → u']`,
then `∑_v ℙ[(v₀ → v) ∧ E(x, v)] ≤ 2^(-k + ℓ_good^(j) + 1) + 2^(j + 2 - ℓ)`. -/
theorem lemma_multi_pass_transfer {q T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len k : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) (i : ℕ) (hi : i ≤ T)
    (E : X → MPState V (mpChCap ell) (mpCbCap ell) (j + 1) → Prop)
    (hE : ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j,
      MPState.BridgeCompat B (by omega) u' → u.IsFinalConsistent → MPState.SameHistory u' u →
      ∑ v ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) (j + 1))
          (fun v => MPState.BridgeCompat B hj v ∧ v.prevCur = u' ∧ v.prevFinal = u)
          (Classical.decPred _) Finset.univ,
        unifProb (fun p : X × (Fin T → A) =>
          mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v) ≤
        (2 : ℝ) ^ (-k) *
          unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi u')) :
    ∑ v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
      unifProb (fun p : X × (Fin T → A) =>
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v) ≤
      (2 : ℝ) ^ (-k + mpEllGood ell j + 1) + (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) - ell) := by
  classical
  have hell_ge15 : 15 ≤ ell := by linarith
  let G₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 → X × (Fin (T - i) → A) → Prop := fun w' =>
    Classical.choose (mpPass0_exists_good B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
      hk_ext hcardV hT i hi w')
  have hG₀_spec := fun w' =>
    Classical.choose_spec (mpPass0_exists_good B M hM hq hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
      hk_ext hcardV hT i hi w')
  let G_j : MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin (T - i) → A) → Prop :=
    match j, hj with
    | 0, _ => G₀
    | j' + 1, hj' => mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj' i hi
  have hG_flat : ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j,
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi u' u p ∧
        G_j u' (p.1, (streamSplitEquiv hi A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi u' u p ∧
        G_j u' (p.1, (streamSplitEquiv hi A p.2).2))) ≤
        (2 : ℝ) ^ (mpEllGood ell j + 1) * (Fintype.card X : ℝ)⁻¹ := by
    intro u' u hpos
    cases j with
    | zero => exact (hG₀_spec u').2 u hpos
    | succ j' => exact claim_multi_transfer_Gv_useful B M hell_ge15 j' hj i hi u' u hpos
  let F : MPState V (mpChCap ell) (mpCbCap ell) j → MPState V (mpChCap ell) (mpCbCap ell) j →
      X × (Fin T → A) → Prop := fun u' u p =>
    ∃ v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
      MPState.BridgeCompat B hj v ∧ v.prevCur = u' ∧ v.prevFinal = u ∧
      mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v
  have hF_pref : ∀ u' u x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
      (F u' u (x, a₁) ↔ F u' u (x, a₂)) := fun u' u x a₁ a₂ ha =>
    exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_left fun _ =>
        mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi v x a₁ a₂ ha
  have hF_impl : ∀ u' u p, F u' u p →
      MPState.SameHistory u' u ∧
      mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi u' p := by
    rintro u' u p ⟨v, _, rfl, rfl, hrp, _⟩
    exact ⟨⟨rfl, rfl, rfl, rfl⟩,
      mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
        v.prevCur p (mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j hj i hi
          v p hrp)⟩
  have hF_bound : ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j,
      MPState.BridgeCompat B (by omega) u' → u.IsFinalConsistent →
      unifProb (F u' u) ≤
        (2 : ℝ) ^ (-k) *
          unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi u') := by
    intro u' u hbu' hcu
    by_cases hsh : MPState.SameHistory u' u
    · set S := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) (j + 1))
        (fun v => MPState.BridgeCompat B hj v ∧ v.prevCur = u' ∧ v.prevFinal = u)
        (Classical.decPred _) Finset.univ
      have hle : unifProb (F u' u) ≤ ∑ v ∈ S, unifProb (fun p =>
          mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v) := by
        calc unifProb (F u' u)
            = unifProb (fun p => ∃ v ∈ S,
                mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧
                E p.1 v) := by
              refine unifProb_congr fun p => ?_
              simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨v, h1, h2, h3, h4, h5⟩; exact ⟨v, ⟨h1, h2, h3⟩, h4, h5⟩
              · rintro ⟨v, ⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨v, h1, h2, h3, h4, h5⟩
          _ ≤ _ := unifProb_exists_le S _
      exact hle.trans (hE u' u hbu' hcu hsh)
    · have h0 : unifProb (F u' u) = 0 := by
        rw [unifProb_eq_zero_iff]; intro p hp; exact hsh (hF_impl u' u p hp).1
      rw [h0]; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _)
  have hsum_eq : ∑ v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
      unifProb (fun p : X × (Fin T → A) =>
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v) =
      unifProb (fun p : X × (Fin T → A) =>
        ∃ v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v) := by
    rw [← unifProb_sum_disjoint Finset.univ
      (fun (v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (p : X × (Fin T → A)) =>
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v)
      (fun v₁ _ v₂ _ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ =>
        hne (mpReachFull_disjoint B M k_ext r_ext ell ell_sigv (j + 1) hj i hi v₁ v₂ p h1 h2))]
    exact unifProb_congr fun _ => by simp
  set S₁ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
    (fun u' => MPState.BridgeCompat B (by omega) u') (Classical.decPred _) Finset.univ
  set S₂ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
    (fun u => u.IsFinalConsistent) (Classical.decPred _) Finset.univ
  have hcov : ∀ p, (∃ v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i hi v p ∧ E p.1 v) →
      (∃ u' ∈ S₁, ∃ u ∈ S₂,
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl u p ∧
        F u' u p ∧ G_j u' (p.1, (streamSplitEquiv hi A p.2).2)) ∨
      (∃ u' : MPState V (mpChCap ell) (mpCbCap ell) j,
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i hi u' p ∧
        ¬ G_j u' (p.1, (streamSplitEquiv hi A p.2).2)) := by
    rintro p ⟨v, ⟨hb, hf⟩, hEv⟩
    have hpc := mpReachFull_implies_prevCur B M k_ext r_ext ell ell_sigv j hj i hi v p ⟨hb, hf⟩
    by_cases hG : G_j v.prevCur (p.1, (streamSplitEquiv hi A p.2).2)
    · rw [mpReachFullCore_succ_pass] at hf
      exact Or.inl ⟨v.prevCur, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.prevCur⟩,
        v.prevFinal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ => rfl, fun _ => rfl,
          fun _ => rfl⟩⟩,
        ⟨hb.prevFinal, hf.1⟩, ⟨v, hb, rfl, rfl, hf.2, hEv⟩, hG⟩
    · exact Or.inr ⟨v.prevCur, hpc, hG⟩
  have hgood_le : unifProb (fun p => ∃ u' ∈ S₁, ∃ u ∈ S₂,
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl u p ∧
        F u' u p ∧ G_j u' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (-k + mpEllGood ell j + 1) :=
    ((unifProb_exists_le S₁ _).trans (Finset.sum_le_sum fun u' _ => unifProb_exists_le S₂ _)).trans
      (mpTransfer_on_good B M (k := k) (ell_g := mpEllGood ell j) j (by omega) i hi G_j hG_flat
        F hF_pref hF_impl hF_bound)
  have hbad_le : unifProb (fun p => ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) j,
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i hi u' p ∧
        ¬ G_j u' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) - ell) := by
    have hb := mp_layer_bad_good_le B M hM hq j hj hr_ge1 hr_rext hr_ell hsigv_lo hsigv_hi
      hk_ext hcardV hT i hi G₀ (fun w' => (hG₀_spec w').1) (fun w' => (hG₀_spec w').2)
    have heq : unifProb (fun p => ∃ u' : MPState V (mpChCap ell) (mpCbCap ell) j,
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) i hi u' p ∧
          ¬ G_j u' (p.1, (streamSplitEquiv hi A p.2).2)) ≤ (2 : ℝ) ^ (-15 * ell) := by
      cases j with
      | zero => exact hb
      | succ j' => exact hb
    have hjnn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact heq.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  rw [hsum_eq]
  exact ((unifProb_mono hcov).trans (unifProb_or_le _ _)).trans (add_le_add hgood_le hbad_le)

end

end Papers.arxiv_2310_08070
