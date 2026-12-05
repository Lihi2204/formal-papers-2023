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

public import Papers.arxiv_2310_08070.MultiPassGood
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Reflection-Trick Transfer and Pass Elimination (`arXiv:2310.08070`)

This module proves the core reflection-trick transfer inequality (`mpTransfer_on_good`), the
pass-`0` bad-transfer bound (`mpBadTrans_zero_le`), and the inductive pass-elimination step
(`mpBadTrans_step_le`, `multi-pass-transfer.tex`, Lemma `lemma:pass-elimination`) of
Lyu–Tal–Wu–Yang (`arXiv:2310.08070`).

## Main results

- `mpTransfer_on_good`: core reflection-trick transfer inequality on any flat suffix family `G`.
- `mpBadTrans_zero_le`: pass-`0` bad-transfer bound (`≤ 2^(-40 ℓ)`).
- `mpBadTrans_step_le`: inductive pass-elimination step (`≤ 2^(-100 ℓ - (j' + 1) - 8)`).
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Core Reflection-Trick Transfer Lemma (Zero Additive Error on Flat Suffix Events) -/

/-- Core reflection-trick transfer inequality (`multi-pass-transfer.tex:605-656`):
given ANY pass `j < q`, layer `i ≤ T`, flat suffix family `G w'` with `‖ℙ_{x | (w' ⇝ w) ∧ G w'}‖_∞
≤ 2^(ell_g + 1) · |X|⁻¹`, and prefix-measurable family `F w' w` implying `SameHistory w' w ∧
mpUntruncPrefix j i w'` with `Pr[F w' w] ≤ 2^(-k) · Pr[mpUntruncPrefix j i w']`,
summing `Pr[mpReachFull j T w ∧ F w' w ∧ G w']` over all `(w', w)` is at most
`2^(-k + ell_g + 1)`. -/
theorem mpTransfer_on_good {q T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv k ell_g : ℝ}
    (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (G : MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin (T - i) → A) → Prop)
    (hG_flat : ∀ w' w : MPState V (mpChCap ell) (mpCbCap ell) j,
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w p ∧
        G w' (p.1, (streamSplitEquiv hi A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w p ∧
        G w' (p.1, (streamSplitEquiv hi A p.2).2))) ≤
        (2 : ℝ) ^ (ell_g + 1) * (Fintype.card X : ℝ)⁻¹)
    (F : MPState V (mpChCap ell) (mpCbCap ell) j →
         MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin T → A) → Prop)
    (hF_pref : ∀ w' w x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
      (F w' w (x, a₁) ↔ F w' w (x, a₂)))
    (hF_impl : ∀ w' w p, F w' w p →
      MPState.SameHistory w' w ∧
      mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w' p)
    (hF_bound : ∀ w' w : MPState V (mpChCap ell) (mpCbCap ell) j,
      MPState.BridgeCompat B hj w' → w.IsFinalConsistent →
      unifProb (F w' w) ≤
        (2 : ℝ) ^ (-k) *
          unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w')) :
    ∑ w' ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
        (fun w' => MPState.BridgeCompat B hj w') (Classical.decPred _) Finset.univ,
      ∑ w ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
          (fun w => w.IsFinalConsistent) (Classical.decPred _) Finset.univ,
        unifProb (fun p : X × (Fin T → A) =>
          mpReachFull B M k_ext r_ext ell ell_sigv j hj T le_rfl w p ∧
          F w' w p ∧ G w' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (-k + ell_g + 1) := by
  classical
  let eSplit := streamSplitEquiv hi A
  let dummyPref : Fin i → A := fun _ => Classical.arbitrary A
  have hper : ∀ w' w : MPState V (mpChCap ell) (mpCbCap ell) j,
      MPState.BridgeCompat B hj w' → w.IsFinalConsistent →
      unifProb (fun p : X × (Fin T → A) =>
        mpReachFull B M k_ext r_ext ell ell_sigv j hj T le_rfl w p ∧
        F w' w p ∧ G w' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (-k + ell_g + 1) *
        (unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') *
         unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w)) := by
    intro w' w hbw hcw
    let E₂ : X × (Fin (T - i) → A) → Prop := fun q =>
      mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w
        (q.1, eSplit.symm (dummyPref, q.2)) ∧ G w' q
    have hmono : unifProb (fun p : X × (Fin T → A) =>
          mpReachFull B M k_ext r_ext ell ell_sigv j hj T le_rfl w p ∧
          F w' w p ∧ G w' (p.1, (streamSplitEquiv hi A p.2).2)) ≤
        unifProb (fun p : X × (Fin T → A) =>
          F w' w p ∧ E₂ (p.1, (streamSplitEquiv hi A p.2).2)) := by
      refine unifProb_mono fun p ⟨hrw, hFw, hGw⟩ => ?_
      rcases hF_impl w' w p hFw with ⟨hsh, hpre⟩
      have hpass := (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv j hj w
        hcw p).mp hrw.2
      have hsuf := mpUntruncSuffix_of_reachFull_and_prefix B M k_ext r_ext ell ell_sigv j hj i hi
        w' w p hsh hpre hpass
      refine ⟨hFw, ?_, hGw⟩
      refine (mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w p.1 _ p.2
        (fun t ht => ?_)).mpr hsuf
      dsimp only [eSplit]
      rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_snd]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))
    let Efull : X × (Fin T → A) → Prop := fun p =>
      mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w p ∧
        G w' (p.1, (eSplit p.2).2)
    have hE₂_prob : unifProb E₂ = unifProb Efull := by
      let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
        ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
          (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
      symm; rw [← unifProb_equiv e]
      have hc : unifProb (fun r : (Fin i → A) × (X × (Fin (T - i) → A)) => Efull (e r)) =
          unifProb (fun r : (Fin i → A) × (X × (Fin (T - i) → A)) => E₂ r.2) := by
        refine unifProb_congr fun r => ?_
        have hsnd : (eSplit (e r).2).2 = r.2.2 := by
          simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
            Equiv.prodCongrRight_apply, Prod.swap_prod_mk, Prod.fst_swap, Equiv.apply_symm_apply]
        refine and_congr ?_ (by rw [hsnd]; rfl)
        exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w r.2.1 _ _
          (fun t ht => by
            simp only [eSplit, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
              Prod.swap_prod_mk, Prod.fst_swap]
            rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])
      rw [hc, unifProb_snd (E₂ := E₂)]
    have hE₂_cond : ∀ x : X,
        unifProb (fun suf : Fin (T - i) → A => E₂ (x, suf)) ≤
          (2 : ℝ) ^ (ell_g + 1) *
            unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) := by
      intro x
      by_cases hEpos : 0 < unifProb Efull
      · have hE2_pos : 0 < unifProb E₂ := by rwa [hE₂_prob]
        have hcd_eq : condDistX E₂ x = condDistX Efull x := by
          let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
            ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
              (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
          rw [condDistX_eq_div_unifProb, condDistX_eq_div_unifProb, hE₂_prob]
          congr 1
          symm; rw [← unifProb_equiv e]
          have hc : unifProb (fun r : (Fin i → A) × (X × (Fin (T - i) → A)) =>
                (e r).1 = x ∧ Efull (e r)) =
              unifProb (fun r : (Fin i → A) × (X × (Fin (T - i) → A)) =>
                r.2.1 = x ∧ E₂ r.2) := by
            refine unifProb_congr fun r => and_congr Iff.rfl ?_
            have hsnd : (eSplit (e r).2).2 = r.2.2 := by
              simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
                Equiv.prodCongrRight_apply, Prod.swap_prod_mk, Prod.fst_swap,
                Equiv.apply_symm_apply]
            refine and_congr ?_ (by rw [hsnd]; rfl)
            exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w r.2.1 _ _
              (fun t ht => by
                simp only [eSplit, Equiv.trans_apply, Equiv.prodComm_apply,
                  Equiv.prodAssoc_apply, Prod.swap_prod_mk, Prod.fst_swap]
                rw [streamSplitEquiv_symm_ge hi A _ _ t ht,
                  streamSplitEquiv_symm_ge hi A _ _ t ht])
          rw [hc, unifProb_snd (E₂ := fun q => q.1 = x ∧ E₂ q)]
        have hfl := linfNorm_le_iff.mp (hG_flat w' w hEpos) x
        rw [abs_of_nonneg (condDistX_nonneg _ _), ← hcd_eq] at hfl
        have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hmul_eq : unifProb (fun suf : Fin (T - i) → A => E₂ (x, suf)) =
            (Fintype.card X : ℝ) * unifProb E₂ * condDistX E₂ x := by
          rw [condDistX_eq_div]
          field_simp [ne_of_gt hXpos, ne_of_gt hE2_pos]
        rw [hmul_eq]
        calc (Fintype.card X : ℝ) * unifProb E₂ * condDistX E₂ x
            ≤ (Fintype.card X : ℝ) * unifProb E₂ *
                ((2 : ℝ) ^ (ell_g + 1) * (Fintype.card X : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hfl (by positivity)
          _ = (2 : ℝ) ^ (ell_g + 1) * unifProb Efull := by
              rw [hE₂_prob]; field_simp [ne_of_gt hXpos]
          _ ≤ (2 : ℝ) ^ (ell_g + 1) *
                unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) :=
              mul_le_mul_of_nonneg_left (unifProb_mono fun _ h => h.1)
                (Real.rpow_nonneg (by norm_num) _)
      · have hE2_0 : unifProb E₂ = 0 := by
          rw [hE₂_prob]; exact le_antisymm (not_lt.mp hEpos) (unifProb_nonneg _)
        have hx0 : unifProb (fun suf : Fin (T - i) → A => E₂ (x, suf)) = 0 := by
          rw [unifProb_eq_zero_iff] at hE2_0 ⊢
          intro suf hsuf; exact hE2_0 (x, suf) hsuf
        rw [hx0]; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _)
    calc unifProb (fun p : X × (Fin T → A) =>
            mpReachFull B M k_ext r_ext ell ell_sigv j hj T le_rfl w p ∧
            F w' w p ∧ G w' (p.1, (streamSplitEquiv hi A p.2).2))
        ≤ unifProb (fun p : X × (Fin T → A) =>
            F w' w p ∧ E₂ (p.1, (streamSplitEquiv hi A p.2).2)) := hmono
      _ ≤ unifProb (F w' w) * ((2 : ℝ) ^ (ell_g + 1) *
            unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w)) :=
          unifProb_prefix_and_suffix_le hi (F w' w) (hF_pref w' w) E₂ hE₂_cond
      _ ≤ ((2 : ℝ) ^ (-k) *
            unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w')) *
          ((2 : ℝ) ^ (ell_g + 1) *
            unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w)) :=
          mul_le_mul_of_nonneg_right (hF_bound w' w hbw hcw)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _))
      _ = (2 : ℝ) ^ (-k + ell_g + 1) *
            (unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') *
             unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w)) := by
          rw [show (2 : ℝ) ^ (-k + ell_g + 1) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (ell_g + 1) by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring]
          ring
  calc ∑ w' ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
          (fun w' => MPState.BridgeCompat B hj w') (Classical.decPred _) Finset.univ,
        ∑ w ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
            (fun w => w.IsFinalConsistent) (Classical.decPred _) Finset.univ,
          unifProb (fun p : X × (Fin T → A) =>
            mpReachFull B M k_ext r_ext ell ell_sigv j hj T le_rfl w p ∧
            F w' w p ∧ G w' (p.1, (streamSplitEquiv hi A p.2).2))
      ≤ ∑ w' ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
            (fun w' => MPState.BridgeCompat B hj w') (Classical.decPred _) Finset.univ,
          ∑ w ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
              (fun w => w.IsFinalConsistent) (Classical.decPred _) Finset.univ,
            (2 : ℝ) ^ (-k + ell_g + 1) *
              (unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') *
               unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w)) :=
        Finset.sum_le_sum fun w' hw' => Finset.sum_le_sum fun w hw =>
          hper w' w (Finset.mem_filter.mp hw').2 (Finset.mem_filter.mp hw).2
    _ = (2 : ℝ) ^ (-k + ell_g + 1) *
          ∑ w' ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
              (fun w' => MPState.BridgeCompat B hj w') (Classical.decPred _) Finset.univ,
            ∑ w ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
                (fun w => w.IsFinalConsistent) (Classical.decPred _) Finset.univ,
              unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') *
                unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) := by
        simp_rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ (-k + ell_g + 1) * 1 := by
        rw [mpReflection_sum_eq_one B M k_ext r_ext ell ell_sigv j hj i hi]
    _ = (2 : ℝ) ^ (-k + ell_g + 1) := mul_one _

/-! ### Pass Elimination (`lemma:pass-elimination`) -/

/-- Pass-`0` bad-transfer bound: given the pass-`0` GRT good events `G₀`, the probability of
reaching a non-significant pass-`0` state `w'` at layer `i` while `¬ G₀ w'` holds is at most
`2^(-40 * ell)`. -/
theorem mpBadTrans_zero_le {q T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv : ℝ} (hq : 2 ≤ q) (hell : 15 ≤ ell)
    (i : ℕ) (hi : i ≤ T)
    (G₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 → X × (Fin (T - i) → A) → Prop)
    (hG₀_prob : ∀ w', unifProb (fun q => ¬ G₀ w' q) ≤ (2 : ℝ) ^ (-(90 * ell))) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) 0,
        mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 (by omega)
          i hi w')) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        ¬ G₀ w' (p.1, (streamSplitEquiv hi A p.2).2)) ≤ (2 : ℝ) ^ (-40 * ell) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eSplit := streamSplitEquiv hi A
  let NS := (Finset.univ : Finset (MPState V (mpChCap ell) (mpCbCap ell) 0)).filter (fun w' =>
    l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 (by omega)
      i hi w')) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹)
  have hsum_R0 : ∑ w' ∈ NS,
      unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w') ≤ 1 := by
    rw [← unifProb_sum_disjoint NS _ (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
      hne (mpReachFull_disjoint B M k_ext r_ext ell ell_sigv 0 (by omega) i hi u₁ u₂ p h1 h2))]
    exact unifProb_le_one _
  have hper : ∀ w' ∈ NS,
      unifProb (fun p : X × (Fin T → A) =>
        mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' p ∧
        ¬ G₀ w' (p.1, (eSplit p.2).2)) ≤
      unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w') *
        (2 : ℝ) ^ (-40 * ell) := by
    intro w' hw'
    have hns := (Finset.mem_filter.mp hw').2
    rw [mpEllS_zero] at hns
    set R := mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w'
    by_cases hpos : 0 < unifProb R
    · rcases (unifProb_pos_iff _).mp hpos with ⟨_, hb, _⟩
      have hcd_eq : condDistX R = condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0
          (by omega) i hi w') :=
        condDistX_congr fun p => by
          dsimp only [R]; rw [mpReachFull_iff, mpReachFullCore_zero_pass]; exact and_iff_right hb
      have hl2 : l2Norm (condDistX R) ≤ (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
        rw [hcd_eq]; exact le_of_lt hns
      rcases claim_flat_no_sigv R (ell_s := ell) (ell_flat := 45 * ell) (by linarith) hl2 with
        ⟨hlar, hflat⟩
      let Rflat : X × (Fin T → A) → Prop := fun p =>
        R p ∧ condDistX R p.1 ≤ (2 : ℝ) ^ (45 * ell) * (Fintype.card X : ℝ)⁻¹
      have hsplit : unifProb (fun p => R p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2)) ≤
          unifProb (fun p => R p ∧ ¬ Rflat p) +
          unifProb (fun p => Rflat p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2)) := by
        refine (unifProb_mono fun p ⟨hR, hG⟩ => ?_).trans (unifProb_or_le _ _)
        by_cases hf : Rflat p
        · exact Or.inr ⟨hf, hG⟩
        · exact Or.inl ⟨hR, hf⟩
      have hRflat_pref : ∀ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
          (Rflat (x, a₁) ↔ Rflat (x, a₂)) := by
        intro x a₁ a₂ ha
        refine and_congr_left fun _ => and_congr_right fun _ => ?_
        rw [mpReachFullCore_zero_pass, mpReachFullCore_zero_pass]
        exact mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' x
          a₁ a₂ ha
      have hRflat_x : ∀ x : X, unifProb (fun as : Fin T → A => Rflat (x, as)) ≤
          (2 : ℝ) ^ (45 * ell + 1) * unifProb R := by
        intro x
        have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        by_cases hRf_pos : 0 < unifProb Rflat
        · have hmul : unifProb (fun as : Fin T → A => Rflat (x, as)) =
              (Fintype.card X : ℝ) * unifProb Rflat * condDistX Rflat x := by
            rw [condDistX_eq_div]; field_simp [ne_of_gt hXpos, ne_of_gt hRf_pos]
          rw [hmul]
          calc (Fintype.card X : ℝ) * unifProb Rflat * condDistX Rflat x
              ≤ (Fintype.card X : ℝ) * unifProb Rflat *
                  ((2 : ℝ) ^ (45 * ell + 1) * (Fintype.card X : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left (hflat x) (by positivity)
            _ = (2 : ℝ) ^ (45 * ell + 1) * unifProb Rflat := by field_simp [ne_of_gt hXpos]
            _ ≤ (2 : ℝ) ^ (45 * ell + 1) * unifProb R :=
                mul_le_mul_of_nonneg_left (unifProb_mono fun _ h => h.1)
                  (Real.rpow_nonneg (by norm_num) _)
        · have hRf0 : unifProb Rflat = 0 := le_antisymm (not_lt.mp hRf_pos) (unifProb_nonneg _)
          have hx0 : unifProb (fun as : Fin T → A => Rflat (x, as)) = 0 := by
            rw [unifProb_eq_zero_iff] at hRf0 ⊢
            intro as has; exact hRf0 (x, as) has
          rw [hx0]; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _)
      have hpart2 : unifProb (fun p => Rflat p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2)) ≤
          (2 : ℝ) ^ (-45 * ell + 1) * unifProb R := by
        calc unifProb (fun p => Rflat p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2))
            ≤ ((2 : ℝ) ^ (45 * ell + 1) * unifProb R) * unifProb (fun q => ¬ G₀ w' q) :=
              unifProb_prefix_and_suffix_le' hi Rflat hRflat_pref (fun q => ¬ G₀ w' q) hRflat_x
          _ ≤ ((2 : ℝ) ^ (45 * ell + 1) * unifProb R) * (2 : ℝ) ^ (-(90 * ell)) :=
              mul_le_mul_of_nonneg_left (hG₀_prob w') (by positivity)
          _ = (2 : ℝ) ^ (-45 * ell + 1) * unifProb R := by
              have heq : (2 : ℝ) ^ (45 * ell + 1) * (2 : ℝ) ^ (-(90 * ell)) =
                  (2 : ℝ) ^ (-45 * ell + 1) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              calc ((2 : ℝ) ^ (45 * ell + 1) * unifProb R) * (2 : ℝ) ^ (-(90 * ell))
                  = ((2 : ℝ) ^ (45 * ell + 1) * (2 : ℝ) ^ (-(90 * ell))) * unifProb R := by ring
                _ = (2 : ℝ) ^ (-45 * ell + 1) * unifProb R := by rw [heq]
      have hsum_exp : (2 : ℝ) ^ (2 * ell - 45 * ell) + (2 : ℝ) ^ (-45 * ell + 1) ≤
          (2 : ℝ) ^ (-40 * ell) := by
        have h1 : (2 : ℝ) ^ (2 * ell - 45 * ell) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-40 * ell) := by
          calc (2 : ℝ) ^ (2 * ell - 45 * ell)
              ≤ (2 : ℝ) ^ (-40 * ell - 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-40 * ell) := by
                rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
        have h2 : (2 : ℝ) ^ (-45 * ell + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-40 * ell) := by
          calc (2 : ℝ) ^ (-45 * ell + 1)
              ≤ (2 : ℝ) ^ (-40 * ell - 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-40 * ell) := by
                rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
        linarith
      calc unifProb (fun p => R p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2))
          ≤ unifProb (fun p => R p ∧ ¬ Rflat p) +
              unifProb (fun p => Rflat p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2)) := hsplit
        _ ≤ (2 : ℝ) ^ (2 * ell - 45 * ell) * unifProb R +
              (2 : ℝ) ^ (-45 * ell + 1) * unifProb R := add_le_add hlar hpart2
        _ = ((2 : ℝ) ^ (2 * ell - 45 * ell) + (2 : ℝ) ^ (-45 * ell + 1)) * unifProb R := by ring
        _ ≤ (2 : ℝ) ^ (-40 * ell) * unifProb R :=
            mul_le_mul_of_nonneg_right hsum_exp (unifProb_nonneg _)
        _ = unifProb R * (2 : ℝ) ^ (-40 * ell) := mul_comm _ _
    · have h0 : unifProb (fun p => R p ∧ ¬ G₀ w' (p.1, (eSplit p.2).2)) = 0 :=
        le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hpos)) (unifProb_nonneg _)
      rw [h0]; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  calc unifProb (fun p : X × (Fin T → A) =>
        ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) 0,
          mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv 0 (by omega)
            i hi w')) < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
          ¬ G₀ w' (p.1, (eSplit p.2).2))
      = unifProb (fun p => ∃ w' ∈ NS,
          mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' p ∧
          ¬ G₀ w' (p.1, (eSplit p.2).2)) := by
        refine unifProb_congr fun p => ?_
        simp only [NS, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w', h1, h2, h3⟩; exact ⟨w', h2, h1, h3⟩
        · rintro ⟨w', h2, h1, h3⟩; exact ⟨w', h1, h2, h3⟩
    _ ≤ ∑ w' ∈ NS, unifProb (fun p =>
          mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w' p ∧
          ¬ G₀ w' (p.1, (eSplit p.2).2)) := unifProb_exists_le NS _
    _ ≤ ∑ w' ∈ NS, unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w') *
          (2 : ℝ) ^ (-40 * ell) := Finset.sum_le_sum hper
    _ = (∑ w' ∈ NS, unifProb (mpReachFull B M k_ext r_ext ell ell_sigv 0 (by omega) i hi w')) *
          (2 : ℝ) ^ (-40 * ell) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (2 : ℝ) ^ (-40 * ell) :=
        mul_le_mul_of_nonneg_right hsum_R0 (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-40 * ell) := one_mul _

/-- Inductive pass-elimination step (`multi-pass-transfer.tex`, Lemma `lemma:pass-elimination`):
for `j' + 2 < q` and any layer `i ≤ T`, given the outer IH for `m = j' + 2` passes and any flat
pass-`j'` suffix good-event family `G_prev` (with `L_∞ ≤ 2^(mpEllGood ell j' + 1) · |X|⁻¹`), the
probability that `p` reaches a non-significant pass-`(j' + 1)` state `w'` with `G_prev w'.prevCur`
and `¬ mpSubGoodEvent w'` is at most `2^(-100 * ell - (j' + 1) - 8)`. -/
theorem mpBadTrans_step_le.{u} {q T : ℕ} {V : Type u} {A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell ell_sigv r_len : ℝ}
    (hq : 2 ≤ q) (j' : ℕ) (hj : j' + 2 < q)
    (hOuter : MPOuterIH.{u} (j' + 2) M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext)
    (hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (i : ℕ) (hi : i ≤ T)
    (G_prev : MPState V (mpChCap ell) (mpCbCap ell) j' → X × (Fin (T - i) → A) → Prop)
    (hG_prev_flat : ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j',
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi u' u p ∧
        G_prev u' (p.1, (streamSplitEquiv hi A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi u' u p ∧
        G_prev u' (p.1, (streamSplitEquiv hi A p.2).2))) ≤
        (2 : ℝ) ^ (mpEllGood ell j' + 1) * (Fintype.card X : ℝ)⁻¹) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
          i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
        G_prev w'.prevCur (p.1, (streamSplitEquiv hi A p.2).2) ∧
        ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
          (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 8) := by
  classical
  have hell_ge15 : 15 ≤ ell := by linarith
  let eSplit := streamSplitEquiv hi A
  set ell_flat := mpEllFlat ell (j' + 1)
  set ell' := (2 : ℝ) ^ (j' + 5) * ell_flat
  set ell_g := mpEllGood ell (j' + 1)
  let EvLar : X × (Fin T → A) → Prop := fun p =>
    ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1),
      mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
        i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
      G_prev w'.prevCur (p.1, (eSplit p.2).2) ∧
      (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
        condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
          i hi w') p.1
  let EvNonLar : X × (Fin T → A) → Prop := fun p =>
    ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1),
      mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
      l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
        i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
      condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
        i hi w') p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ∧
      ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' (p.1, (eSplit p.2).2)
  have hsplit : unifProb (fun p : X × (Fin T → A) =>
        ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
            i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          G_prev w'.prevCur (p.1, (eSplit p.2).2) ∧
          ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' (p.1, (eSplit p.2).2)) ≤
      unifProb EvLar + unifProb EvNonLar := by
    refine (unifProb_mono fun p ⟨w', hrf, hns, hGp, hng⟩ => ?_).trans (unifProb_or_le _ _)
    by_cases hlar : (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
        condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
          i hi w') p.1
    · exact Or.inl ⟨w', hrf, hns, hGp, hlar⟩
    · exact Or.inr ⟨w', hrf, hns, not_lt.mp hlar, hng⟩
  -- Part 1: bound `EvLar` via `mpTransfer_on_good` at pass `j'`.
  have hPart1 : unifProb EvLar ≤ (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) := by
    let F : MPState V (mpChCap ell) (mpCbCap ell) j' →
            MPState V (mpChCap ell) (mpCbCap ell) j' → X × (Fin T → A) → Prop :=
      fun u' u p =>
        ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j' + 1),
          MPState.BridgeCompat B (by omega) w' ∧
          w'.prevCur = u' ∧ w'.prevFinal = u ∧
          mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
            i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
              i hi w') p.1
    have hF_pref : ∀ u' u x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
        (F u' u (x, a₁) ↔ F u' u (x, a₂)) := fun u' u x a₁ a₂ ha =>
      exists_congr fun w' => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_left fun _ =>
          mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' x
            a₁ a₂ ha
    have hF_impl : ∀ u' u p, F u' u p →
        MPState.SameHistory u' u ∧
        mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi u' p := by
      rintro u' u p ⟨w', _, rfl, rfl, hrw, _, _⟩
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      exact mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j' (by omega)
        i hi w'.prevCur p (mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j'
          (by omega) i hi w' p hrw)
    have hF_bound : ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j',
        MPState.BridgeCompat B (by omega) u' → u.IsFinalConsistent →
        unifProb (F u' u) ≤
          (2 : ℝ) ^ (-(ell_flat - 2 * mpEllS ell (j' + 1))) *
            unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi u') := by
      intro u' u _ _
      set W := (Finset.univ : Finset (MPState V (mpChCap ell) (mpCbCap ell) (j' + 1))).filter
        (fun w' => MPState.BridgeCompat B (by omega) w' ∧ w'.prevCur = u' ∧ w'.prevFinal = u ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
            i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹)
      have hW_sh : ∀ w₁ ∈ W, ∀ w₂ ∈ W, MPState.SameHistory w₁ w₂ := by
        intro w₁ hw₁ w₂ hw₂
        rcases (Finset.mem_filter.mp hw₁).2 with ⟨hb1, _, hpf1, _⟩
        rcases (Finset.mem_filter.mp hw₂).2 with ⟨hb2, _, hpf2, _⟩
        have hpf : w₁.prevFinal = w₂.prevFinal := hpf1.trans hpf2.symm
        have he : w₁.ends = w₂.ends := congrArg (·.curV) hpf
        have hech : w₁.endCh = w₂.endCh := congrArg (·.curCh) hpf
        have hecb : w₁.endCb = w₂.endCb := congrArg (·.curCb) hpf
        have hs : w₁.starts = w₂.starts := by
          funext t
          refine Fin.cases ?_ (fun t' => ?_) t
          · exact hb1.1.trans hb2.1.symm
          · rw [hb1.2 t', hb2.2 t', he]
        exact ⟨hs, he, hech, hecb⟩
      have hper_w : ∀ w' ∈ W,
          unifProb (fun p =>
            mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
            (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                i hi w') p.1) ≤
          (2 : ℝ) ^ (-(ell_flat - 2 * mpEllS ell (j' + 1))) *
            unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
              i hi w') := by
        intro w' hw'
        have hl2 := (Finset.mem_filter.mp hw').2.2.2.2
        set Rw := mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w'
        have hflat_ge : 2 * mpEllS ell (j' + 1) + 1 ≤ ell_flat := by
          have h1 := mpEllFlat_dom hell_ge15 (j := j' + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h1
          have h2 : 0 ≤ mpEllGood ell j' := mpEllGood_nonneg (by linarith) j'
          have h3 : (0 : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          dsimp only [ell_flat]; linarith
        have hc := (claim_flat_no_sigv Rw hflat_ge (le_of_lt hl2)).1
        have heq1 : unifProb (fun p => Rw p ∧ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
              condDistX Rw p.1) =
            unifProb (fun p => Rw p ∧ ¬ (Rw p ∧ condDistX Rw p.1 ≤
              (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹)) :=
          unifProb_congr fun _ => by simp only [not_and, not_le]; tauto
        rw [heq1, show -(ell_flat - 2 * mpEllS ell (j' + 1)) =
          2 * mpEllS ell (j' + 1) - ell_flat by ring]
        exact hc
      have hsum_W : ∑ w' ∈ W,
          unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w') ≤
          unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi u') := by
        rw [← unifProb_sum_disjoint W _ (fun w₁ hw₁ w₂ hw₂ hne p ⟨h1, h2⟩ =>
          hne (mpReachPassCore_disjoint B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
            i hi w₁ w₂ p (hW_sh w₁ hw₁ w₂ hw₂) h1 h2))]
        refine unifProb_mono fun p ⟨w', hw', hrw⟩ => ?_
        have hpc := (Finset.mem_filter.mp hw').2.2.1
        rw [← hpc]
        exact mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j' (by omega)
          i hi w'.prevCur p (mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j'
            (by omega) i hi w' p hrw)
      calc unifProb (F u' u)
          = unifProb (fun p => ∃ w' ∈ W,
              mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
              (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                  i hi w') p.1) := by
            refine unifProb_congr fun p => ?_
            simp only [F, W, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w', h1, h2, h3, h4, h5, h6⟩; exact ⟨w', ⟨h1, h2, h3, h5⟩, h4, h6⟩
            · rintro ⟨w', ⟨h1, h2, h3, h5⟩, h4, h6⟩; exact ⟨w', h1, h2, h3, h4, h5, h6⟩
        _ ≤ ∑ w' ∈ W, unifProb (fun p =>
              mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
              (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ <
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                  i hi w') p.1) := unifProb_exists_le W _
        _ ≤ ∑ w' ∈ W, (2 : ℝ) ^ (-(ell_flat - 2 * mpEllS ell (j' + 1))) *
              unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                i hi w') := Finset.sum_le_sum hper_w
        _ = (2 : ℝ) ^ (-(ell_flat - 2 * mpEllS ell (j' + 1))) *
              ∑ w' ∈ W, unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1)
                (by omega) i hi w') := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ (-(ell_flat - 2 * mpEllS ell (j' + 1))) *
              unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi u') :=
            mul_le_mul_of_nonneg_left hsum_W (Real.rpow_nonneg (by norm_num) _)
    set S₁ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j')
      (fun u' => MPState.BridgeCompat B (by omega) u') (Classical.decPred _) Finset.univ
    set S₂ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j')
      (fun u => u.IsFinalConsistent) (Classical.decPred _) Finset.univ
    have hcov : ∀ p, EvLar p →
        ∃ u' ∈ S₁, ∃ u ∈ S₂,
          mpReachFull B M k_ext r_ext ell ell_sigv j' (by omega) T le_rfl u p ∧
          F u' u p ∧ G_prev u' (p.1, (eSplit p.2).2) := by
      rintro p ⟨w', ⟨hb, hf⟩, hns, hGp, hlar⟩
      rw [mpReachFullCore_succ_pass] at hf
      exact ⟨w'.prevCur, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.prevCur⟩,
        w'.prevFinal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ => rfl, fun _ => rfl,
          fun _ => rfl⟩⟩,
        ⟨hb.prevFinal, hf.1⟩, ⟨w', hb, rfl, rfl, hf.2, hns, hlar⟩, hGp⟩
    have htr := mpTransfer_on_good B M (k := ell_flat - 2 * mpEllS ell (j' + 1))
      (ell_g := mpEllGood ell j') j' (by omega) i hi G_prev hG_prev_flat F hF_pref hF_impl hF_bound
    have hdom := mpEllFlat_dom hell_ge15 (j := j' + 1) (by omega)
    calc unifProb EvLar
        ≤ unifProb (fun p => ∃ u' ∈ S₁, ∃ u ∈ S₂,
            mpReachFull B M k_ext r_ext ell ell_sigv j' (by omega) T le_rfl u p ∧
            F u' u p ∧ G_prev u' (p.1, (eSplit p.2).2)) := unifProb_mono hcov
      _ ≤ ∑ u' ∈ S₁, ∑ u ∈ S₂,
            unifProb (fun p =>
              mpReachFull B M k_ext r_ext ell ell_sigv j' (by omega) T le_rfl u p ∧
              F u' u p ∧ G_prev u' (p.1, (eSplit p.2).2)) :=
          (unifProb_exists_le S₁ _).trans (Finset.sum_le_sum fun u' _ => unifProb_exists_le S₂ _)
      _ ≤ (2 : ℝ) ^ (-(ell_flat - 2 * mpEllS ell (j' + 1)) + mpEllGood ell j' + 1) := htr
      _ ≤ (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          simp only [Nat.add_sub_cancel] at hdom
          linarith
  -- Part 2: bound `EvNonLar` via `claim_flat_no_sigv` + `mpSubBP_prob_and_eq` + outer IH on `j'+2`.
  have hPart2 : unifProb EvNonLar ≤ (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) := by
    set W := (Finset.univ : Finset (MPState V (mpChCap ell) (mpCbCap ell) (j' + 1))).filter
      (fun w' => MPState.BridgeCompat B (by omega) w' ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
          i hi w')) < (2 : ℝ) ^ (mpEllS ell (j' + 1)) * (Fintype.card X : ℝ)⁻¹)
    have hper_w : ∀ w' ∈ W,
        unifProb (fun p =>
          mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
          condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
            i hi w') p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ∧
          ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
            (p.1, (eSplit p.2).2)) ≤
        (2 : ℝ) ^ (ell_flat + 1) *
          unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
            (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1.1 q.1.2).passStart
              M q.2.1 q.2.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
              some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ ∧
            ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q.2) := by
      intro w' hw'
      rcases (Finset.mem_filter.mp hw').2 with ⟨hbw, hl2⟩
      set Rw := mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w'
      let Rflat : X × (Fin T → A) → Prop := fun p =>
        Rw p ∧ condDistX Rw p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹
      have hflat_ge : 2 * mpEllS ell (j' + 1) + 1 ≤ ell_flat := by
        have h1 := mpEllFlat_dom hell_ge15 (j := j' + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        have h2 : 0 ≤ mpEllGood ell j' := mpEllGood_nonneg (by linarith) j'
        have h3 : (0 : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        dsimp only [ell_flat]; linarith
      have hflat := (claim_flat_no_sigv Rw hflat_ge (le_of_lt hl2)).2
      let dummyPref : Fin i → A := fun _ => Classical.arbitrary A
      let E₂ : X × (Fin (T - i) → A) → Prop := fun q =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi
          w'.prevCur w'.prevFinal (q.1, eSplit.symm (dummyPref, q.2)) ∧
        ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q
      have hmono : unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
            condDistX Rw p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ∧
            ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
              (p.1, (eSplit p.2).2)) ≤
          unifProb (fun p => Rflat p ∧ E₂ (p.1, (eSplit p.2).2)) := by
        refine unifProb_mono fun p ⟨⟨_, hf⟩, hle, hng⟩ => ?_
        rw [mpReachFullCore_succ_pass] at hf
        have hpc := mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv j' (by omega)
          i hi w' p hf.2
        have hpre_p := mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j'
          (by omega) i hi w'.prevCur p hpc
        have hpass_pf := (mpReachPassCore_final_iff_fullCore B.step M k_ext r_ext ell ell_sigv j'
          (by omega) w'.prevFinal ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ p).mp hf.1
        have hsuf := mpUntruncSuffix_of_reachFull_and_prefix B M k_ext r_ext ell ell_sigv j'
          (by omega) i hi w'.prevCur w'.prevFinal p ⟨rfl, rfl, rfl, rfl⟩ hpre_p hpass_pf
        refine ⟨⟨hf.2, hle⟩, ?_, hng⟩
        refine (mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi
          w'.prevCur w'.prevFinal p.1 _ p.2 (fun t ht => ?_)).mpr hsuf
        dsimp only [eSplit]
        rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_snd]
        exact congrArg p.2 (Fin.ext (by dsimp only; omega))
      have hRf_pref : ∀ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
          (Rflat (x, a₁) ↔ Rflat (x, a₂)) := fun x a₁ a₂ ha =>
        and_congr_left fun _ =>
          mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' x
            a₁ a₂ ha
      have hRf_x : ∀ x : X, unifProb (fun as : Fin T → A => Rflat (x, as)) ≤
          (2 : ℝ) ^ (ell_flat + 1) *
            unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
              i hi w') := by
        intro x
        have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        by_cases hRf_pos : 0 < unifProb Rflat
        · have hmul : unifProb (fun as : Fin T → A => Rflat (x, as)) =
              (Fintype.card X : ℝ) * unifProb Rflat * condDistX Rflat x := by
            rw [condDistX_eq_div]; field_simp [ne_of_gt hXpos, ne_of_gt hRf_pos]
          rw [hmul]
          calc (Fintype.card X : ℝ) * unifProb Rflat * condDistX Rflat x
              ≤ (Fintype.card X : ℝ) * unifProb Rflat *
                  ((2 : ℝ) ^ (ell_flat + 1) * (Fintype.card X : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left (hflat x) (by positivity)
            _ = (2 : ℝ) ^ (ell_flat + 1) * unifProb Rflat := by field_simp [ne_of_gt hXpos]
            _ ≤ (2 : ℝ) ^ (ell_flat + 1) *
                  unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                    i hi w') :=
                mul_le_mul_of_nonneg_left (unifProb_mono fun p hp =>
                  mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv (j' + 1)
                    (by omega) i hi w' p hp.1) (Real.rpow_nonneg (by norm_num) _)
        · have hRf0 : unifProb Rflat = 0 := le_antisymm (not_lt.mp hRf_pos) (unifProb_nonneg _)
          have hx0 : unifProb (fun as : Fin T → A => Rflat (x, as)) = 0 := by
            rw [unifProb_eq_zero_iff] at hRf0 ⊢; intro as has; exact hRf0 (x, as) has
          rw [hx0]; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _)
      have hE₂_eq : unifProb E₂ = unifProb (fun p : X × (Fin T → A) =>
            mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi
              w'.prevCur w'.prevFinal p ∧
            ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
              (p.1, (streamSplitEquiv hi A p.2).2)) := by
        let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
          ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
            (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
        symm; rw [← unifProb_equiv e]
        have hc : unifProb (fun r : (Fin i → A) × (X × (Fin (T - i) → A)) =>
              mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi
                w'.prevCur w'.prevFinal (e r) ∧
              ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
                ((e r).1, (streamSplitEquiv hi A (e r).2).2)) =
            unifProb (fun r : (Fin i → A) × (X × (Fin (T - i) → A)) => E₂ r.2) := by
          refine unifProb_congr fun r => ?_
          have hsnd : (streamSplitEquiv hi A (e r).2).2 = r.2.2 := by
            simp only [e, eSplit, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
              Equiv.prodCongrRight_apply, Prod.swap_prod_mk, Prod.fst_swap, Equiv.apply_symm_apply]
          refine and_congr ?_ (by rw [hsnd]; rfl)
          exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi
            w'.prevCur w'.prevFinal r.2.1 _ _ (fun t ht => by
              simp only [eSplit, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
                Prod.swap_prod_mk, Prod.fst_swap]
              rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])
        rw [hc, unifProb_snd (E₂ := E₂)]
      calc unifProb (fun p =>
              mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
              condDistX Rw p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ∧
              ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
                (p.1, (eSplit p.2).2))
          ≤ unifProb (fun p => Rflat p ∧ E₂ (p.1, (eSplit p.2).2)) := hmono
        _ ≤ ((2 : ℝ) ^ (ell_flat + 1) *
              unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                i hi w')) * unifProb E₂ :=
            unifProb_prefix_and_suffix_le' hi Rflat hRf_pref E₂ hRf_x
        _ = (2 : ℝ) ^ (ell_flat + 1) *
              (unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
                i hi w') *
               unifProb (fun p : X × (Fin T → A) =>
                 mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j' (by omega) i hi
                   w'.prevCur w'.prevFinal p ∧
                 ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
                   (p.1, (streamSplitEquiv hi A p.2).2))) := by rw [hE₂_eq, mul_assoc]
        _ = (2 : ℝ) ^ (ell_flat + 1) *
              unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
                (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
                  q.1.1 q.1.2).passStart M q.2.1 q.2.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
                  some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ ∧
                ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q.2) := by
            congr 1
            exact (mpSubBP_prob_and_eq B M k_ext r_ext ell ell_sigv j' (by omega) i hi w' hbw
              (fun q => ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q)).symm
    have hsum_sub : ∑ w' ∈ W,
        unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
          (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1.1 q.1.2).passStart
            M q.2.1 q.2.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
            some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ ∧
          ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q.2) ≤
        (2 : ℝ) ^ (-(ell' / (2 : ℝ) ^ (j' + 2))) := by
      rw [← unifProb_sum_disjoint W]
      · have hle_notG : unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
              ∃ w' ∈ W,
                (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
                  q.1.1 q.1.2).passStart M q.2.1 q.2.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
                  some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ ∧
                ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q.2) ≤
            unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
              ¬ mpGoodEvent (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
                  q.1.1 q.1.2) M k_ext r_ext ell' ell_g (by omega) q.2) := by
          refine unifProb_mono fun q ⟨w', _, hst, hng⟩ hg => hng ?_
          exact mpGoodEvent_subBP_implies_mpSubGoodEvent B M k_ext r_ext ell ell_sigv j' hj i hi
            q.1.1 q.1.2 q.2 w' hst hg
        refine hle_notG.trans ?_
        have hdom := mpSubParam_dom (by linarith : 0 ≤ ell) (j := j' + 2) (q := q) (by omega) hj
        have hsub1 : j' + 2 - 1 = j' + 1 := by omega
        have hpow_eq : j' + 2 + 3 = j' + 5 := by omega
        have hdom' : 10 * ((j' + 2 : ℕ) : ℝ) * (100 : ℝ) ^ (3 ^ ((j' + 2) - 1)) * ell' ≤
            10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by
          simpa only [ell', ell_flat, hsub1, hpow_eq] using hdom
        have hsigv_sub_eq : ell' * (100 : ℝ) ^ (3 ^ ((j' + 2) - 1)) = ell_g := by
          dsimp only [ell', ell_flat, ell_g]
          rw [hsub1, mpEllFlat_eq, mpEllGood_succ]
          have h2 : (100 : ℝ) ^ (3 ^ (j' + 1)) * (100 : ℝ) ^ (3 ^ (j' + 1)) =
              (100 : ℝ) ^ (2 * 3 ^ (j' + 1)) := by rw [← pow_add]; congr 1; omega
          calc (2 : ℝ) ^ (j' + 5) * (ell * (100 : ℝ) ^ (3 ^ (j' + 1))) *
                  (100 : ℝ) ^ (3 ^ (j' + 1))
              = ell * (2 : ℝ) ^ (j' + 5) *
                  ((100 : ℝ) ^ (3 ^ (j' + 1)) * (100 : ℝ) ^ (3 ^ (j' + 1))) := by ring
            _ = ell * (2 : ℝ) ^ (j' + 5) * (100 : ℝ) ^ (2 * 3 ^ (j' + 1)) := by rw [h2]
        have hell_le_ell' : ell ≤ ell' := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j' + 5) := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j' + 1)) := one_le_pow₀ (by norm_num)
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (j' + 5) * (100 : ℝ) ^ (3 ^ (j' + 1)) := by nlinarith
          have heq : ell' = ell * ((2 : ℝ) ^ (j' + 5) * (100 : ℝ) ^ (3 ^ (j' + 1))) := by
            dsimp only [ell', ell_flat]; rw [mpEllFlat_eq]; ring
          rw [heq]; nlinarith
        have hcard_sub : (Fintype.card (MPSubVert V ell (j' + 2)) : ℝ) ≤
            (2 : ℝ) ^ (k_ext * ell' / (8 * ((j' + 2 : ℕ) : ℝ) ^ (4 * (j' + 2)))) := by
          refine (card_mpSubVert_le (by omega) hj hell_ge15 hk_ext hcardV).trans ?_
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hk_nn : 0 ≤ k_ext := by
            have : (0 : ℝ) ≤ 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by positivity
            linarith
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hell_le_ell' hk_nn)
            (by positivity)
        have hellext_sub : 10 * ((j' + 2 : ℕ) : ℝ) * ell_g ≤ ell_ext := by
          have h1 : 10 * ((j' + 2 : ℕ) : ℝ) * ell_g =
              10 * ((j' + 2 : ℕ) : ℝ) * (100 : ℝ) ^ (3 ^ ((j' + 2) - 1)) * ell' := by
            rw [← hsigv_sub_eq]; ring
          have h2 : 10 * (q : ℝ) * (ell * (100 : ℝ) ^ (3 ^ (q - 1))) ≤ 10 * (q : ℝ) * ell_sigv :=
            mul_le_mul_of_nonneg_left hsigv_lo (by positivity)
          linarith
        have hpt : ∀ p₁ : X × (Fin i → A),
            unifProb (fun p₂ : X × (Fin (T - i) → A) =>
              ¬ mpGoodEvent (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi
                  p₁.1 p₁.2) M k_ext r_ext ell' ell_g (by omega) p₂) ≤
              (2 : ℝ) ^ (-(ell' / (2 : ℝ) ^ (j' + 2))) := fun p₁ =>
          hOuter (T - i) (MPSubVert V ell (j' + 2))
            (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi p₁.1 p₁.2)
            ell' ell_g r_len (by omega) hr_ge1 hr_rext (by linarith) (le_of_eq hsigv_sub_eq)
            hellext_sub (hdom'.trans hk_ext) hcard_sub ((Nat.cast_le.mpr (Nat.sub_le T i)).trans hT)
        rw [unifProb_prod]
        exact (unifExpect_mono hpt).trans (le_of_eq (unifExpect_const _))
      · intro w₁ _ w₂ _ hne q ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        apply hne
        have hsome := Option.some.inj (h1.symm.trans h2)
        exact eq_of_heq (Sigma.ext_iff.mp hsome).2
    have hdiv_eq : ell' / (2 : ℝ) ^ (j' + 2) = 8 * ell_flat := by
      dsimp only [ell']
      have h2pow : (2 : ℝ) ^ (j' + 5) = 8 * (2 : ℝ) ^ (j' + 2) := by
        rw [show j' + 5 = (j' + 2) + 3 by omega, pow_add]; norm_num; ring
      rw [h2pow]
      have hne : (2 : ℝ) ^ (j' + 2) ≠ 0 := by positivity
      field_simp [hne]
    have hdom := mpEllFlat_dom hell_ge15 (j := j' + 1) (by omega)
    have hS_nn : 0 ≤ mpEllS ell (j' + 1) := mpEllS_nonneg (by linarith) _
    have hG_nn : 0 ≤ mpEllGood ell j' := mpEllGood_nonneg (by linarith) j'
    calc unifProb EvNonLar
        = unifProb (fun p => ∃ w' ∈ W,
            mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
              i hi w') p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ∧
            ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
              (p.1, (eSplit p.2).2)) := by
          refine unifProb_congr fun p => ?_
          simp only [EvNonLar, W, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w', hrf, hns, hle, hng⟩; exact ⟨w', ⟨hrf.1, hns⟩, hrf, hle, hng⟩
          · rintro ⟨w', ⟨_, hns⟩, hrf, hle, hng⟩; exact ⟨w', hrf, hns, hle, hng⟩
      _ ≤ ∑ w' ∈ W, unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i hi w' p ∧
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j' + 1) (by omega)
              i hi w') p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ∧
            ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w'
              (p.1, (eSplit p.2).2)) := unifProb_exists_le W _
      _ ≤ ∑ w' ∈ W, (2 : ℝ) ^ (ell_flat + 1) *
            unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
              (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1.1 q.1.2).passStart
                M q.2.1 q.2.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
                some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ ∧
              ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q.2) :=
          Finset.sum_le_sum hper_w
      _ = (2 : ℝ) ^ (ell_flat + 1) * ∑ w' ∈ W,
            unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
              (mpSubBP B M k_ext r_ext ell ell_sigv (j' + 2) (by omega) i hi q.1.1 q.1.2).passStart
                M q.2.1 q.2.2 ⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩ =
                some ⟨⟨j' + 1, Nat.lt_succ_self (j' + 1)⟩, w'⟩ ∧
              ¬ mpSubGoodEvent B.step M k_ext r_ext ell ell_sigv j' hj i hi w' q.2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ (ell_flat + 1) * (2 : ℝ) ^ (-(ell' / (2 : ℝ) ^ (j' + 2))) :=
          mul_le_mul_of_nonneg_left hsum_sub (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-7 * ell_flat + 1) := by
          rw [hdiv_eq, ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          simp only [Nat.add_sub_cancel] at hdom
          linarith
  have hcombine : (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) +
      (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) =
      (2 : ℝ) ^ (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 8) := by
    have h1 : (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 8 : ℝ) =
        (-100 * ell - ((j' + 1 : ℕ) : ℝ) - 9) + 1 := by ring
    rw [h1, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
  linarith

end

end Papers.arxiv_2310_08070
