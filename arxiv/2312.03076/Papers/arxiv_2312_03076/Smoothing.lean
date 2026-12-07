module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.SmoothingDefs
public import Papers.arxiv_2312_03076.SmoothingHelpers
public import Papers.arxiv_2312_03076.MkProtocolDist
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothing Protocols

This module formalizes Section 7.1 (`sim-analysis-2.tex:215-297`) of Iyer and Rao, *XOR Lemmas for
Communication via Marginal Information* (arXiv:2312.03076):

* `smoothing_core`: core smoothing construction preserving `margXY`, producing a `β`-smooth
  protocol with `C' = 1 + (C - 1) * (4 * K + 1)` messages and external marginal information
  increase at most `8 * I * C * exp (-4 * β^2 * K)`.
* `thm_smoothing` (`thm:smoothing`, `sim-analysis-2.tex:224-226`): every bit-by-bit protocol
  distribution $p$ with finite $\mathsf{M}^{\mathsf{ext}}_I(p, f)$ can be smoothed to a
  $\beta$-smooth protocol $p'$ with $C' = O(C \log(I C) / \beta^2)$ messages and
  $\mathsf{M}^{\mathsf{ext}}_I(p', f) \le \mathsf{M}^{\mathsf{ext}}_I(p, f) + 1$.
* `thm_smoothing_add_I`: the $+I$ variant with $C' = O(C \log C / \beta^2)$ independent of $I$,
  used in Section 8 (`external-info.tex:6`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section Smoothing

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Smoothness of `smoothProtoDist`: every round `j > 1` satisfies
`|condMsgGivenXY p' j x y m' - 1/2| ≤ β`. -/
private theorem smoothProtoDist_isBetaSmooth {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    IsBetaSmooth (smoothProtoDist (K := K) hC hM_bool p hβ0 hβ1) β := by
  refine ⟨fun j hj => smoothMNew_eq_bool K hC M hj, ?_⟩
  intro x y m' j hj hmem
  have hcond := condMsgGivenXY_mkProtocolDist (margXY p) (smoothMu0 (K := K) hC p)
    (smoothPiA hC hM_bool p hβ0 hβ1) (smoothPiB hC hM_bool p hβ0 hβ1) hmem
    (Nat.lt_trans Nat.zero_lt_one hj)
  have hEqB : smoothMNew K hC M j = Bool := smoothMNew_eq_bool K hC M hj
  set b : Bool := cast hEqB (m' j)
  have hm'j : m' j = cast hEqB.symm b := (cast_cast hEqB hEqB.symm (m' j)).symm
  dsimp only [smoothProtoDist_eq]; rw [hcond]
  split_ifs with hodd
  · rw [hm'j]
    by_cases hoff : ((j.val - 2) % (4 * K + 1)) % 2 = 1
    · rw [smoothPiA_apply_gt_one_odd hC hM_bool p hβ0 hβ1 _ hj hoff]; simp; linarith
    · rw [smoothPiA_apply_gt_one_even hC hM_bool p hβ0 hβ1 _ hj hoff]
      have h01 := smoothPTrueA_mem_Icc hM_bool p (smoothBlockOrigIdx hC j)
        (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)) x
        (smoothDecodePrefix hC hM_bool j hj (prefixLT m' j))
      exact blockStepProb_smooth hβ0 hβ1 h01.1 h01.2 _ _ b
  · rw [hm'j]
    by_cases hoff : ((j.val - 2) % (4 * K + 1)) % 2 = 1
    · rw [smoothPiB_apply_odd hC hM_bool p hβ0 hβ1 _ hj hoff]; simp; linarith
    · rw [smoothPiB_apply_even hC hM_bool p hβ0 hβ1 _ hj hoff]
      have h01 := smoothPTrueB_mem_Icc hM_bool p (smoothBlockOrigIdx hC j)
        (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)) y
        (smoothDecodePrefix hC hM_bool j hj (prefixLT m' j))
      exact blockStepProb_smooth hβ0 hβ1 h01.1 h01.2 _ _ b

/-- Bridge between a computable `DecidablePred` sum and a `Classical.propDecidable` sum. -/
private theorem sum_ite_eq_classical {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (f : α → ℝ) :
    (∑ u : α, if P u then f u else 0) =
      ∑ u : α, @ite _ (P u) (Classical.propDecidable _) (f u) 0 :=
  Finset.sum_congr rfl fun u _ => by by_cases h : P u <;> simp [h]

/-- Binary-alphabet prefix sum helper for Alice (`X`) and Bob (`Y`) projections. -/
private theorem sum_prefixLE_false_true {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (m : Transcript M)
    {A : Type*} (proj : X × Y × Transcript M → A)
    (z : A) (i' : Fin (C + 1)) (hi' : 1 < i'.val) :
    (∑ u : X × Y × Transcript M,
      @ite _ ((z, fun k : { k : Fin (C + 1) // k.val ≤ i'.val } =>
        if hlt : k.1.val < i'.val then prefixLT m i' ⟨k.1, hlt⟩
        else cast (congrArg M (show i' = k.1 from
          Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i' hi' false)) =
        (proj u, prefixLE u.2.2 i')) (Classical.propDecidable _) ((p u).toReal) (0)) +
    (∑ u : X × Y × Transcript M,
      @ite _ ((z, fun k : { k : Fin (C + 1) // k.val ≤ i'.val } =>
        if hlt : k.1.val < i'.val then prefixLT m i' ⟨k.1, hlt⟩
        else cast (congrArg M (show i' = k.1 from
          Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i' hi' true)) =
        (proj u, prefixLE u.2.2 i')) (Classical.propDecidable _) ((p u).toReal) (0)) =
    ∑ u : X × Y × Transcript M,
      @ite _ ((z, prefixLT m i') =
        (proj u, prefixLT u.2.2 i')) (Classical.propDecidable _) ((p u).toReal) (0) := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : (z, prefixLT m i') = (proj u, prefixLT u.2.2 i')
  · simp only [hu, ↓reduceIte]
    have hmk : ∀ b : Bool,
        ((z, fun k : { k : Fin (C + 1) // k.val ≤ i'.val } =>
          if hlt : k.1.val < i'.val then prefixLT m i' ⟨k.1, hlt⟩
          else cast (congrArg M (show i' = k.1 from
            Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i' hi' b)) =
          (proj u, prefixLE u.2.2 i')) ↔ toBoolM hM_bool i' hi' (u.2.2 i') = b := fun b => by
      simp only [Prod.mk.injEq, (Prod.mk.inj hu).1, true_and]
      constructor
      · intro hc
        have := congrFun hc ⟨i', le_rfl⟩
        simp only [lt_irrefl, ↓reduceDIte, prefixLE_apply, cast_eq] at this
        have := congrArg (toBoolM hM_bool i' hi') this
        rw [toBoolM_ofBoolM] at this; exact this.symm
      · intro hb; funext k; by_cases hk : k.1.val < i'.val
        · simpa [prefixLT_apply, prefixLE_apply, hk] using congrFun (Prod.mk.inj hu).2 ⟨k.1, hk⟩
        · have hki : k.1 = i' := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
          rcases k with ⟨k1, hk1_le⟩; dsimp only at hki ⊢; subst hki
          simp [prefixLE_apply, ← hb, ofBoolM_toBoolM]
    simp only [hmk false, hmk true]
    cases toBoolM hM_bool i' hi' (u.2.2 i') <;> simp
  · have h1 : ∀ b : Bool,
        (z, fun k : { k : Fin (C + 1) // k.val ≤ i'.val } =>
          if hlt : k.1.val < i'.val then prefixLT m i' ⟨k.1, hlt⟩
          else cast (congrArg M (show i' = k.1 from
            Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i' hi' b)) ≠
        (proj u, prefixLE u.2.2 i') := fun b hc => hu (by
      simp only [Prod.mk.injEq] at hc ⊢
      exact ⟨hc.1, funext fun k => by
        have := congrFun hc.2 ⟨k.1, le_of_lt k.2⟩
        simpa [prefixLT_apply, prefixLE_apply, k.2] using this⟩)
    simp only [hu, h1 false, h1 true, ↓reduceIte, add_zero]

/-- Pointwise lower bound on `smoothProtoDist` in terms of `p` and block weights. -/
private theorem smoothProtoDist_apply_ge {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (x : X) (y : Y) (m' : Transcript (smoothMNew K hC M))
    (hp_pos : 0 < (p (x, y, smoothDecodeTrans hC hM_bool m')).toReal) :
    let m := smoothDecodeTrans hC hM_bool m'
    (p (x, y, m)).toReal *
      (∏ blk : Fin (C - 1),
        let a := toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
          (m ⟨blk.val + 2, by omega⟩)
        biasedBlockWeight β a (smoothRealBits hC m' blk.val blk.isLt)) *
      ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K))) ≤
    (smoothProtoDist (K := K) hC hM_bool p hβ0 hβ1 (x, y, m')).toReal := by
  classical
  set L : ℕ := 2 * K + 1
  set Blen : ℕ := 4 * K + 1
  set m := smoothDecodeTrans hC hM_bool m'
  dsimp only [smoothProtoDist_eq]
  rw [mkProtocolDist_apply]
  have hm0_eq : (smoothMu0 (K := K) hC p (m' 0)).toReal = (margM0 p (m 0)).toReal := by
    have h0 : m' 0 = cast (smoothMNew_zero K hC M).symm (m 0) := by
      dsimp [m, smoothDecodeTrans_apply]; exact (cast_cast _ _ (m' 0)).symm
    rw [h0, smoothMu0_eq, cast_map_apply_toReal]
  rw [hm0_eq]
  let j1 : { j : Fin (smoothC' C K + 1) // 0 < j.val } := ⟨smoothIdx1New K, Nat.zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j1)]
  have hj1_eq :
      (if hodd : j1.1.val % 2 = 1 then
        (smoothPiA hC hM_bool p hβ0 hβ1 ⟨j1.1, j1.2, hodd⟩ x (prefixLT m' j1.1) (m' j1.1)).toReal
      else
        (smoothPiB hC hM_bool p hβ0 hβ1 ⟨j1.1, j1.2, by omega⟩ y
          (prefixLT m' j1.1) (m' j1.1)).toReal) =
      condMsgGivenX p (smoothIdx1 hC) x m := by
    have hj1_odd : j1.1.val % 2 = 1 := rfl
    simp only [hj1_odd, ↓reduceDIte]
    have hpos1 : 0 < (margXPrefixLT p (smoothIdx1 hC) (x, prefixLT m (smoothIdx1 hC))).toReal := by
      have hle := PMF.le_map_apply p (fun t => (t.1, prefixLT t.2.2 (smoothIdx1 hC))) (x, y, m)
      exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    have hpre0 : (fun k : { k : Fin (C + 1) // k.val < (smoothIdx1 hC).val } =>
        cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
          Fin.ext (by have hk := k.2; dsimp only [smoothIdx1_eq] at hk; rw [Fin.val_zero]; omega)))
          (cast (smoothMNew_zero K hC M) (prefixLT m' (smoothIdx1New K)
            ⟨0, by rw [Fin.val_zero]; exact Nat.zero_lt_one⟩))) =
        prefixLT m (smoothIdx1 hC) := by
      funext k
      have hk : k.1 = 0 := Fin.ext (by
        have hk' := k.2; dsimp only [smoothIdx1_eq] at hk'; rw [Fin.val_zero]; omega)
      rcases k with ⟨k1, hk1⟩; dsimp only at hk ⊢; subst hk
      dsimp [prefixLT_apply, m, smoothDecodeTrans_apply]
    have hm1_cast : m' (smoothIdx1New K) =
        cast (smoothMNew_one K hC M).symm (m (smoothIdx1 hC)) := by
      dsimp only [m, smoothDecodeTrans_apply]
      have h1 : (smoothIdx1 hC).val = 1 := rfl
      simp only [h1, Nat.one_ne_zero, ↓reduceDIte]
      rw [cast_eq, cast_cast, cast_eq]
    have hle_eq : (fun k : { k : Fin (C + 1) // k.val ≤ (smoothIdx1 hC).val } =>
        if hlt : k.1.val < 1 then
          cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
            Fin.ext (by rw [Fin.val_zero]; omega)))
            (cast (smoothMNew_zero K hC M) (prefixLT m' (smoothIdx1New K)
              ⟨0, by rw [Fin.val_zero]; exact Nat.zero_lt_one⟩))
        else
          cast (congrArg M (show smoothIdx1 hC = k.1 from
            Fin.ext (by have hk := k.2; dsimp only [smoothIdx1_eq] at hk ⊢; omega)))
            (m (smoothIdx1 hC))) =
        prefixLE m (smoothIdx1 hC) := by
      funext k; by_cases hk : k.1.val < 1
      · have hk0 : k.1 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rcases k with ⟨k1, hk1_le⟩; dsimp only at hk0 ⊢; subst hk0
        simp [prefixLE_apply, prefixLT_apply, m, smoothDecodeTrans_apply]
      · have hk1 : k.1 = smoothIdx1 hC := Fin.ext
          (by have hk' := k.2; dsimp only [smoothIdx1_eq] at hk' ⊢; omega)
        rcases k with ⟨k1, hk1_le⟩; dsimp only at hk1 ⊢; subst hk1; simp [prefixLE_apply, hk]
    dsimp only [j1]
    rw [hm1_cast, smoothPiA_one_apply_toReal (h1 := rfl) (hpos := by rwa [hpre0]), hpre0, hle_eq]
    simp_rw [condMsgGivenX_eq_div]
  -- Group remaining rounds by `(blk, off)`!
  have hblocks_ge :
      (∏ blk : Fin (C - 1),
        (if (blk.val + 2) % 2 = 1 then condMsgGivenX p ⟨blk.val + 2, by omega⟩ x m
         else condMsgGivenY p ⟨blk.val + 2, by omega⟩ y m) *
        biasedBlockWeight β
          (toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
            (m ⟨blk.val + 2, by omega⟩))
          (smoothRealBits hC m' blk.val blk.isLt)) *
      ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K))) ≤
      ∏ j ∈ Finset.univ.erase j1,
        if hodd : j.1.val % 2 = 1 then
          (smoothPiA hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, hodd⟩ x (prefixLT m' j.1) (m' j.1)).toReal
        else
          (smoothPiB hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, by omega⟩ y
            (prefixLT m' j.1) (m' j.1)).toReal := by
    let eIdx : Fin (C - 1) × Fin Blen ≃
        { j : { j : Fin (smoothC' C K + 1) // 0 < j.val } // j ∈ Finset.univ.erase j1 } :=
      { toFun := fun z => ⟨⟨⟨2 + z.1.val * Blen + z.2.val, by
          have h1 : z.1.val * Blen + z.2.val < (z.1.val + 1) * Blen := by
            rw [Nat.add_mul, one_mul]; omega
          have h2 : (z.1.val + 1) * Blen ≤ (C - 1) * Blen := Nat.mul_le_mul_right _ (by omega)
          dsimp [smoothC'_eq, Blen] at *; omega⟩, by dsimp; omega⟩,
        Finset.mem_erase.mpr ⟨by
          intro h; have hval := congrArg (fun u => u.1.val) h
          dsimp [j1, smoothIdx1New_val] at hval; omega,
          Finset.mem_univ _⟩⟩
        invFun := fun j =>
          have hj2 : 2 ≤ j.1.1.val := by
            have hne : j.1 ≠ j1 := (Finset.mem_erase.mp j.2).1
            have : j.1.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
            have := j.1.2; omega
          (⟨(j.1.1.val - 2) / Blen, Nat.div_lt_of_lt_mul
            (by have hj_lt := j.1.1.isLt; dsimp only [smoothC'_eq, Blen] at hj_lt ⊢
                have hcomm : (C - 1) * (4 * K + 1) = (4 * K + 1) * (C - 1) := Nat.mul_comm _ _
                omega)⟩,
           ⟨(j.1.1.val - 2) % Blen, Nat.mod_lt _ (by dsimp [Blen]; omega)⟩)
        left_inv := fun ⟨blk, off⟩ => Prod.ext
          (Fin.ext (by
            dsimp only
            rw [show 2 + blk.val * Blen + off.val - 2 = Blen * blk.val + off.val by
                rw [Nat.mul_comm]; omega,
              Nat.mul_add_div (by dsimp [Blen]; omega), Nat.div_eq_of_lt off.isLt, add_zero]))
          (Fin.ext (by
            dsimp only
            rw [show 2 + blk.val * Blen + off.val - 2 = Blen * blk.val + off.val by
                rw [Nat.mul_comm]; omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]))
        right_inv := fun j => Subtype.ext (Subtype.ext (Fin.ext (by
          have hne : j.1 ≠ j1 := (Finset.mem_erase.mp j.2).1
          have : j.1.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
          have hj0 := j.1.2
          have hdiv : (j.1.1.val - 2) / Blen * Blen + (j.1.1.val - 2) % Blen = j.1.1.val - 2 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          dsimp only [Blen] at hdiv ⊢; omega))) }
    rw [← Finset.prod_coe_sort (Finset.univ.erase j1), ← eIdx.prod_comp, Fintype.prod_prod_type]
    have hpow_split : ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K))) =
        ∏ _blk : Fin (C - 1), ((1 / 2 : ℝ) ^ (2 * K)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hpow_split, ← Finset.prod_mul_distrib]
    have hprod_le : ∀ {ι : Type} {s : Finset ι} {F G : ι → ℝ},
        (∀ i ∈ s, 0 ≤ F i) → (∀ i ∈ s, F i ≤ G i) → ∏ i ∈ s, F i ≤ ∏ i ∈ s, G i := by
      intro ι s F G hF hFG
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hFG a (Finset.mem_insert_self a s))
          (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
            (fun i hi => hFG i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => hF i (Finset.mem_insert_of_mem hi))
          (le_trans (hF a (Finset.mem_insert_self a s)) (hFG a (Finset.mem_insert_self a s)))
    refine hprod_le (fun blk _ => ?_) (fun blk _ => ?_)
    · exact mul_nonneg (mul_nonneg
        (by split_ifs <;> exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (biasedBlockWeight_nonneg hβ0.le hβ1 _ _)) (by positivity)
    let eOff : Fin L ⊕ Fin (2 * K) ≃ Fin Blen :=
      { toFun := fun s => match s with
          | Sum.inl t => ⟨2 * t.val, by dsimp [Blen, L]; omega⟩
          | Sum.inr t => ⟨2 * t.val + 1, by dsimp [Blen]; omega⟩
        invFun := fun o => if h : o.val % 2 = 0 then
          Sum.inl ⟨o.val / 2, by dsimp [Blen, L] at *; omega⟩
          else Sum.inr ⟨o.val / 2, by dsimp [Blen] at *; omega⟩
        left_inv := fun s => by cases s with
          | inl t => simp
          | inr t =>
            have hodd : (2 * t.val + 1) % 2 ≠ 0 := by omega
            simp only [hodd, ↓reduceDIte, Sum.inr.injEq]
            exact Fin.ext (by change (2 * t.val + 1) / 2 = t.val; omega)
        right_inv := fun o => by
          by_cases h : o.val % 2 = 0
          · simp only [h, ↓reduceDIte]
            exact Fin.ext (by change 2 * (o.val / 2) = o.val; omega)
          · simp only [h, ↓reduceDIte]
            exact Fin.ext (by change 2 * (o.val / 2) + 1 = o.val; omega) }
    rw [← eOff.prod_comp, Fintype.prod_sum_type]
    -- Odd offsets each contribute `1/2`!
    have hodd_prod : (∏ t : Fin (2 * K),
        (let j := (eIdx (blk, eOff (Sum.inr t))).1
         if hodd : j.1.val % 2 = 1 then
           (smoothPiA hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, hodd⟩ x (prefixLT m' j.1) (m' j.1)).toReal
         else
           (smoothPiB hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, by omega⟩ y
             (prefixLT m' j.1) (m' j.1)).toReal)) =
        (1 / 2 : ℝ) ^ (2 * K) := by
      calc
        _ = ∏ _t : Fin (2 * K), (1 / 2 : ℝ) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          have hmod : (2 + blk.val * Blen + (2 * t.val + 1) - 2) % Blen = 2 * t.val + 1 := by
            rw [show 2 + blk.val * Blen + (2 * t.val + 1) - 2 =
                Blen * blk.val + (2 * t.val + 1) by rw [Nat.mul_comm]; omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [Blen]; omega)]
          have hoff : ((2 + blk.val * Blen + (2 * t.val + 1) - 2) % Blen) % 2 = 1 := by
            rw [hmod]; omega
          have hj_gt : 1 < (eIdx (blk, eOff (Sum.inr t))).1.1.val := by dsimp [eIdx, eOff]; omega
          have hEqB : smoothMNew K hC M (eIdx (blk, eOff (Sum.inr t))).1.1 = Bool :=
            smoothMNew_eq_bool K hC M hj_gt
          have hm'j : m' (eIdx (blk, eOff (Sum.inr t))).1.1 =
              cast hEqB.symm (cast hEqB (m' (eIdx (blk, eOff (Sum.inr t))).1.1)) :=
            (cast_cast hEqB hEqB.symm _).symm
          have hoff' : (((eIdx (blk, eOff (Sum.inr t))).1.1.val - 2) % (4 * K + 1)) % 2 = 1 := hoff
          dsimp only
          split_ifs with hodd
          · rw [hm'j, smoothPiA_apply_gt_one_odd hC hM_bool p hβ0 hβ1 _ hj_gt hoff']
          · rw [hm'j, smoothPiB_apply_odd hC hM_bool p hβ0 hβ1 _ hj_gt hoff']
        _ = (1 / 2 : ℝ) ^ (2 * K) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hodd_prod]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    -- Even offsets telescope via `blockStepProb_tele`!
    let i : Fin (C + 1) := ⟨blk.val + 2, by omega⟩
    let a : Bool := toBoolM hM_bool i (by dsimp [i]; omega) (m i)
    have hpar : ∀ t : Fin L, (2 + blk.val * Blen + 2 * t.val) % 2 = i.val % 2 := fun t => by
      dsimp only [i, Blen]
      have hrew : 2 + blk.val * (4 * K + 1) + 2 * t.val =
          (blk.val + 2) + 2 * (blk.val * (2 * K) + t.val) := by ring
      rw [hrew]; omega
    have hpos_i : (if i.val % 2 = 1 then 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal
        else 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal) := by
      split_ifs
      · have hle := PMF.le_map_apply p (fun t => (t.1, prefixLT t.2.2 i)) (x, y, m)
        exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
      · have hle := PMF.le_map_apply p (fun t => (t.2.1, prefixLT t.2.2 i)) (x, y, m)
        exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    have htele_ge : ∀ (pT : ℝ), 0 ≤ pT → pT ≤ 1 →
        (if a then pT else 1 - pT) * biasedBlockWeight β a (smoothRealBits hC m' blk.val blk.isLt) ≤
        ∏ t : Fin L, blockStepProb β pT t.val
          (fun k : Fin t.val => smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩)
          (smoothRealBits hC m' blk.val blk.isLt t) := fun pT hp0 hp1 => by
      rw [blockStepProb_tele hβ0 hβ1 hp0 hp1]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [mul_nonneg hp0
          (biasedBlockWeight_nonneg hβ0.le hβ1 true (smoothRealBits hC m' blk.val blk.isLt))]
      · simp only [↓reduceIte]
        linarith [mul_nonneg (sub_nonneg.mpr hp1)
          (biasedBlockWeight_nonneg hβ0.le hβ1 false (smoothRealBits hC m' blk.val blk.isLt))]
    have hpre_eq : ∀ t : Fin L,
        let j := (eIdx (blk, eOff (Sum.inl t))).1
        smoothDecodePrefix hC hM_bool j.1 (by dsimp [j, eIdx, eOff]; omega) (prefixLT m' j.1) =
        cast (congrArg (PrefixLT M) (show
          (⟨(j.1.val - 2) / Blen + 2, _⟩ : Fin (C + 1)) = i from Fin.ext (by
            dsimp [j, eIdx, eOff, i]
            rw [show 2 + blk.val * Blen + 2 * t.val - 2 = Blen * blk.val + 2 * t.val by
                rw [Nat.mul_comm]; omega,
              Nat.mul_add_div (by dsimp [Blen]; omega),
              Nat.div_eq_of_lt (by dsimp [Blen, L]; omega), add_zero])).symm)
          (prefixLT m i) := fun t => by
      have hi_eq : (⟨(2 + blk.val * Blen + 2 * t.val - 2) / Blen + 2, by
          have : (2 + blk.val * Blen + 2 * t.val - 2) / Blen < C - 1 := by
            rw [show 2 + blk.val * Blen + 2 * t.val - 2 = Blen * blk.val + 2 * t.val by
                rw [Nat.mul_comm]; omega,
              Nat.mul_add_div (by dsimp [Blen]; omega),
              Nat.div_eq_of_lt (by dsimp [Blen, L]; omega), add_zero]
            exact blk.isLt
          omega⟩ : Fin (C + 1)) = i := Fin.ext (by
        dsimp [i]
        rw [show 2 + blk.val * Blen + 2 * t.val - 2 = Blen * blk.val + 2 * t.val by
            rw [Nat.mul_comm]; omega,
          Nat.mul_add_div (by dsimp [Blen]; omega),
          Nat.div_eq_of_lt (by dsimp [Blen, L]; omega), add_zero])
      have hgen : ∀ (i0 : Fin (C + 1)) (heq : i0 = i)
          (pre' : PrefixLT M i0),
          (∀ k : { k : Fin (C + 1) // k.val < i0.val },
            pre' k = m k.1) →
          pre' = cast (congrArg (PrefixLT M) heq.symm) (prefixLT m i) := by
        intro i0 heq pre' hk; subst heq; funext k; exact hk k
      refine hgen _ hi_eq _ fun k => ?_
      dsimp only [smoothDecodePrefix_apply, eIdx, eOff, m, smoothDecodeTrans_apply]
      by_cases hk0 : k.1.val = 0
      · simp only [hk0, ↓reduceDIte, prefixLT_apply]
      · by_cases hk1 : k.1.val = 1
        · simp only [hk1, ↓reduceDIte, prefixLT_apply]
        · simp only [hk0, hk1, ↓reduceDIte, smoothDecodeBlock_eq, prefixLT_apply]; rfl
    have hidx_eq : ∀ t : Fin L,
        (eIdx (blk, eOff (Sum.inl t))).1.1.val = 2 + blk.val * Blen + 2 * t.val := fun _ => rfl
    have hdiv_t : ∀ t : Fin L, (2 + blk.val * Blen + 2 * t.val - 2) / Blen = blk.val := fun t => by
      rw [show 2 + blk.val * Blen + 2 * t.val - 2 = Blen * blk.val + 2 * t.val by
          rw [Nat.mul_comm]; omega,
        Nat.mul_add_div (by dsimp [Blen]; omega),
        Nat.div_eq_of_lt (by dsimp [Blen, L]; omega), add_zero]
    have hmod_t : ∀ t : Fin L, (2 + blk.val * Blen + 2 * t.val - 2) % Blen = 2 * t.val :=
      fun t => by
      rw [show 2 + blk.val * Blen + 2 * t.val - 2 = Blen * blk.val + 2 * t.val by
          rw [Nat.mul_comm]; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [Blen, L]; omega)]
    by_cases hodd_i : (blk.val + 2) % 2 = 1
    · simp only [hodd_i, ↓reduceIte]
      have heach : ∀ t : Fin L,
          (let j := (eIdx (blk, eOff (Sum.inl t))).1
           if hodd : j.1.val % 2 = 1 then
             (smoothPiA hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, hodd⟩ x (prefixLT m' j.1) (m' j.1)).toReal
           else
             (smoothPiB hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, by omega⟩ y
               (prefixLT m' j.1) (m' j.1)).toReal) =
          blockStepProb β (smoothPTrueA hM_bool p i (by dsimp [i]; omega) x (prefixLT m i)) t.val
            (fun k : Fin t.val => smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩)
            (smoothRealBits hC m' blk.val blk.isLt t) := fun t => by
        have hj_odd : (eIdx (blk, eOff (Sum.inl t))).1.1.val % 2 = 1 := by
          rw [hidx_eq t, hpar t]; exact hodd_i
        have hdiv : ((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) / Blen = blk.val := by
          rw [hidx_eq t, hdiv_t t]
        have hmod : ((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) % Blen = 2 * t.val := by
          rw [hidx_eq t, hmod_t t]
        have hoff_ev : (((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) % Blen) % 2 ≠ 1 := by
          rw [hmod]; omega
        have hj_gt : 1 < (eIdx (blk, eOff (Sum.inl t))).1.1.val := by rw [hidx_eq t]; omega
        have hEqB : smoothMNew K hC M (eIdx (blk, eOff (Sum.inl t))).1.1 = Bool :=
          smoothMNew_eq_bool K hC M hj_gt
        have hm'j : m' (eIdx (blk, eOff (Sum.inl t))).1.1 =
            cast hEqB.symm (smoothRealBits hC m' blk.val blk.isLt t) := by
          change m' ⟨2 + blk.val * (4 * K + 1) + 2 * t.val, _⟩ =
            cast _ (cast _ (m' ⟨2 + blk.val * (4 * K + 1) + 2 * t.val, _⟩))
          rw [cast_cast, cast_eq]
        dsimp only
        simp only [hj_odd, ↓reduceDIte]
        dsimp only [Blen] at hoff_ev
        rw [hm'j, smoothPiA_apply_gt_one_even hC hM_bool p hβ0 hβ1 _ hj_gt hoff_ev]
        have hpt_gen : ∀ (i0 : Fin (C + 1)) (h0 : 1 < i0.val) (heq : i0 = i),
            smoothPTrueA hM_bool p i0 h0 x
              (cast (congrArg (PrefixLT M) heq.symm) (prefixLT m i)) =
            smoothPTrueA hM_bool p i (by dsimp [i]; omega) x (prefixLT m i) := by
          rintro _ _ rfl; rfl
        have hpt_eq : smoothPTrueA hM_bool p
            (smoothBlockOrigIdx hC (eIdx (blk, eOff (Sum.inl t))).1.1)
            (Nat.lt_of_lt_of_le (by norm_num : 1 < 2) (Nat.le_add_left 2 _)) x
            (smoothDecodePrefix hC hM_bool (eIdx (blk, eOff (Sum.inl t))).1.1
              hj_gt (prefixLT m' (eIdx (blk, eOff (Sum.inl t))).1.1)) =
            smoothPTrueA hM_bool p i (by dsimp [i]; omega) x (prefixLT m i) := by
          rw [hpre_eq t]
          exact hpt_gen _ _ (Fin.ext (by
            rw [smoothBlockOrigIdx_val]; dsimp [Blen] at hdiv; rw [hdiv]))
        rw [hpt_eq]
        have ht_eq : ((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) % Blen / 2 = t.val := by
          rw [hmod]; omega
        have hgen_r : ∀ (t0 : ℕ) (ht0 : t0 = t.val) (r0 : Fin t0 → Bool),
            (∀ k : Fin t0, r0 k = smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩) →
            blockStepProb β (smoothPTrueA hM_bool p i (by dsimp [i]; omega) x (prefixLT m i)) t0 r0
              (smoothRealBits hC m' blk.val blk.isLt t) =
            blockStepProb β (smoothPTrueA hM_bool p i (by dsimp [i]; omega) x (prefixLT m i)) t.val
              (fun k : Fin t.val => smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩)
              (smoothRealBits hC m' blk.val blk.isLt t) := by
          intro t0 ht0 r0 hr0; subst ht0; congr 1; funext k; exact hr0 k
        refine hgen_r _ ht_eq _ fun k => ?_
        dsimp only [smoothBlockPrevBits_apply, smoothRealBits_apply, prefixLT_apply, eIdx, eOff]
        have hdivB : (2 + blk.val * (4 * K + 1) + 2 * t.val - 2) / (4 * K + 1) = blk.val :=
          hdiv_t t
        have hgen_idx : ∀ (b0 : ℕ) (hb0 : b0 = blk.val)
            (hidx1 : 2 + b0 * (4 * K + 1) + 2 * k.val < smoothC' C K + 1)
            (hidx2 : 2 + blk.val * (4 * K + 1) + 2 * k.val < smoothC' C K + 1),
            cast (smoothMNew_eq_bool K hC M (j := ⟨2 + b0 * (4 * K + 1) + 2 * k.val, hidx1⟩)
              (by dsimp; omega)) (m' ⟨2 + b0 * (4 * K + 1) + 2 * k.val, hidx1⟩) =
            cast (smoothMNew_eq_bool K hC M (j := ⟨2 + blk.val * (4 * K + 1) + 2 * k.val, hidx2⟩)
              (by dsimp; omega)) (m' ⟨2 + blk.val * (4 * K + 1) + 2 * k.val, hidx2⟩) := by
          rintro _ rfl _ _; rfl
        exact hgen_idx _ hdivB _ _
      simp_rw [heach]
      have h01 := smoothPTrueA_mem_Icc hM_bool p i (by dsimp [i]; omega) x (prefixLT m i)
      refine le_trans ?_ (htele_ge _ h01.1 h01.2)
      refine mul_le_mul_of_nonneg_right ?_ (biasedBlockWeight_nonneg hβ0.le hβ1 _ _)
      have hden_pos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal := by
        simpa [i, hodd_i] using hpos_i
      dsimp [smoothPTrueA_eq]; simp only [hden_pos.ne', ↓reduceIte]
      cases ha : a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsum_ft := sum_prefixLE_false_true hM_bool p m (fun u => u.1) x i (by dsimp [i]; omega)
        have hsum_ft' : (margXPrefixLE p i (x, fun k =>
              if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
              else cast (congrArg M (show i = k.1 from
                Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
                (ofBoolM hM_bool i (by dsimp [i]; omega) false))).toReal +
            (margXPrefixLE p i (x, fun k =>
              if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
              else cast (congrArg M (show i = k.1 from
                Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
                (ofBoolM hM_bool i (by dsimp [i]; omega) true))).toReal =
            (margXPrefixLT p i (x, prefixLT m i)).toReal := by
          simp_rw [margXPrefixLE_eq_map, margXPrefixLT_eq_map]
          rw [PMF.map_apply_toReal, PMF.map_apply_toReal, PMF.map_apply_toReal,
            sum_ite_eq_classical, sum_ite_eq_classical, sum_ite_eq_classical]
          exact hsum_ft
        have hmeq : (fun k : { k : Fin (C + 1) // k.val ≤ i.val } =>
            if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
            else cast (congrArg M (show i = k.1 from
              Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
              (ofBoolM hM_bool i (by dsimp [i]; omega) false)) = prefixLE m i := by
          funext k; by_cases hk : k.1.val < i.val
          · simp only [hk, ↓reduceDIte, prefixLT_apply, prefixLE_apply]
          · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
            rcases k with ⟨k1, hk1_le⟩; dsimp only at hki ⊢; subst hki
            simp only [lt_irrefl, ↓reduceDIte, prefixLE_apply, cast_eq, ← ha, a, ofBoolM_toBoolM]
        simp_rw [condMsgGivenX_eq_div]; rw [← hmeq]
        have := congrArg (· / (margXPrefixLT p i (x, prefixLT m i)).toReal) hsum_ft'
        rw [add_div, div_self hden_pos.ne'] at this
        linarith
      · simp only [↓reduceIte]
        have hmeq : (fun k : { k : Fin (C + 1) // k.val ≤ i.val } =>
            if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
            else cast (congrArg M (show i = k.1 from
              Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
              (ofBoolM hM_bool i (by dsimp [i]; omega) true)) = prefixLE m i := by
          funext k; by_cases hk : k.1.val < i.val
          · simp only [hk, ↓reduceDIte, prefixLT_apply, prefixLE_apply]
          · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
            rcases k with ⟨k1, hk1_le⟩; dsimp only at hki ⊢; subst hki
            simp only [lt_irrefl, ↓reduceDIte, prefixLE_apply, cast_eq, ← ha, a, ofBoolM_toBoolM]
        simp_rw [condMsgGivenX_eq_div]; rw [hmeq]
    · simp only [hodd_i, ↓reduceIte]
      have heach : ∀ t : Fin L,
          (let j := (eIdx (blk, eOff (Sum.inl t))).1
           if hodd : j.1.val % 2 = 1 then
             (smoothPiA hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, hodd⟩ x (prefixLT m' j.1) (m' j.1)).toReal
           else
             (smoothPiB hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, by omega⟩ y
               (prefixLT m' j.1) (m' j.1)).toReal) =
          blockStepProb β (smoothPTrueB hM_bool p i (by dsimp [i]; omega) y (prefixLT m i)) t.val
            (fun k : Fin t.val => smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩)
            (smoothRealBits hC m' blk.val blk.isLt t) := fun t => by
        have hj_ev : (eIdx (blk, eOff (Sum.inl t))).1.1.val % 2 ≠ 1 := by
          rw [hidx_eq t, hpar t]; exact hodd_i
        have hdiv : ((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) / Blen = blk.val := by
          rw [hidx_eq t, hdiv_t t]
        have hmod : ((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) % Blen = 2 * t.val := by
          rw [hidx_eq t, hmod_t t]
        have hoff_ev : (((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) % Blen) % 2 ≠ 1 := by
          rw [hmod]; omega
        have hj_gt : 1 < (eIdx (blk, eOff (Sum.inl t))).1.1.val := by rw [hidx_eq t]; omega
        have hEqB : smoothMNew K hC M (eIdx (blk, eOff (Sum.inl t))).1.1 = Bool :=
          smoothMNew_eq_bool K hC M hj_gt
        have hm'j : m' (eIdx (blk, eOff (Sum.inl t))).1.1 =
            cast hEqB.symm (smoothRealBits hC m' blk.val blk.isLt t) := by
          change m' ⟨2 + blk.val * (4 * K + 1) + 2 * t.val, _⟩ =
            cast _ (cast _ (m' ⟨2 + blk.val * (4 * K + 1) + 2 * t.val, _⟩))
          rw [cast_cast, cast_eq]
        dsimp only
        simp only [hj_ev, ↓reduceDIte]
        dsimp only [Blen] at hoff_ev
        rw [hm'j, smoothPiB_apply_even hC hM_bool p hβ0 hβ1 _ hj_gt hoff_ev]
        have hpt_gen : ∀ (i0 : Fin (C + 1)) (h0 : 1 < i0.val) (heq : i0 = i),
            smoothPTrueB hM_bool p i0 h0 y
              (cast (congrArg (PrefixLT M) heq.symm) (prefixLT m i)) =
            smoothPTrueB hM_bool p i (by dsimp [i]; omega) y (prefixLT m i) := by
          rintro _ _ rfl; rfl
        have hpt_eq : smoothPTrueB hM_bool p
            (smoothBlockOrigIdx hC (eIdx (blk, eOff (Sum.inl t))).1.1)
            (Nat.lt_of_lt_of_le (by norm_num : 1 < 2) (Nat.le_add_left 2 _)) y
            (smoothDecodePrefix hC hM_bool (eIdx (blk, eOff (Sum.inl t))).1.1
              hj_gt (prefixLT m' (eIdx (blk, eOff (Sum.inl t))).1.1)) =
            smoothPTrueB hM_bool p i (by dsimp [i]; omega) y (prefixLT m i) := by
          rw [hpre_eq t]
          exact hpt_gen _ _ (Fin.ext (by
            rw [smoothBlockOrigIdx_val]; dsimp [Blen] at hdiv; rw [hdiv]))
        rw [hpt_eq]
        have ht_eq : ((eIdx (blk, eOff (Sum.inl t))).1.1.val - 2) % Blen / 2 = t.val := by
          rw [hmod]; omega
        have hgen_r : ∀ (t0 : ℕ) (ht0 : t0 = t.val) (r0 : Fin t0 → Bool),
            (∀ k : Fin t0, r0 k = smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩) →
            blockStepProb β (smoothPTrueB hM_bool p i (by dsimp [i]; omega) y (prefixLT m i)) t0 r0
              (smoothRealBits hC m' blk.val blk.isLt t) =
            blockStepProb β (smoothPTrueB hM_bool p i (by dsimp [i]; omega) y (prefixLT m i)) t.val
              (fun k : Fin t.val => smoothRealBits hC m' blk.val blk.isLt ⟨k.val, by omega⟩)
              (smoothRealBits hC m' blk.val blk.isLt t) := by
          intro t0 ht0 r0 hr0; subst ht0; congr 1; funext k; exact hr0 k
        refine hgen_r _ ht_eq _ fun k => ?_
        dsimp only [smoothBlockPrevBits_apply, smoothRealBits_apply, prefixLT_apply, eIdx, eOff]
        have hdivB : (2 + blk.val * (4 * K + 1) + 2 * t.val - 2) / (4 * K + 1) = blk.val :=
          hdiv_t t
        have hgen_idx : ∀ (b0 : ℕ) (hb0 : b0 = blk.val)
            (hidx1 : 2 + b0 * (4 * K + 1) + 2 * k.val < smoothC' C K + 1)
            (hidx2 : 2 + blk.val * (4 * K + 1) + 2 * k.val < smoothC' C K + 1),
            cast (smoothMNew_eq_bool K hC M (j := ⟨2 + b0 * (4 * K + 1) + 2 * k.val, hidx1⟩)
              (by dsimp; omega)) (m' ⟨2 + b0 * (4 * K + 1) + 2 * k.val, hidx1⟩) =
            cast (smoothMNew_eq_bool K hC M (j := ⟨2 + blk.val * (4 * K + 1) + 2 * k.val, hidx2⟩)
              (by dsimp; omega)) (m' ⟨2 + blk.val * (4 * K + 1) + 2 * k.val, hidx2⟩) := by
          rintro _ rfl _ _; rfl
        exact hgen_idx _ hdivB _ _
      simp_rw [heach]
      have h01 := smoothPTrueB_mem_Icc hM_bool p i (by dsimp [i]; omega) y (prefixLT m i)
      refine le_trans ?_ (htele_ge _ h01.1 h01.2)
      refine mul_le_mul_of_nonneg_right ?_ (biasedBlockWeight_nonneg hβ0.le hβ1 _ _)
      have hden_pos : 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal := by
        have hodd_i' : i.val % 2 ≠ 1 := hodd_i
        simp only [hodd_i', ↓reduceIte] at hpos_i; exact hpos_i
      dsimp [smoothPTrueB_eq]; simp only [hden_pos.ne', ↓reduceIte]
      cases ha : a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsum_ft :=
          sum_prefixLE_false_true hM_bool p m (fun u => u.2.1) y i (by dsimp [i]; omega)
        have hsum_ft' : (margYPrefixLE p i (y, fun k =>
              if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
              else cast (congrArg M (show i = k.1 from
                Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
                (ofBoolM hM_bool i (by dsimp [i]; omega) false))).toReal +
            (margYPrefixLE p i (y, fun k =>
              if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
              else cast (congrArg M (show i = k.1 from
                Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
                (ofBoolM hM_bool i (by dsimp [i]; omega) true))).toReal =
            (margYPrefixLT p i (y, prefixLT m i)).toReal := by
          simp_rw [margYPrefixLE_eq_map, margYPrefixLT_eq_map]
          rw [PMF.map_apply_toReal, PMF.map_apply_toReal, PMF.map_apply_toReal,
            sum_ite_eq_classical, sum_ite_eq_classical, sum_ite_eq_classical]
          exact hsum_ft
        have hmeq : (fun k : { k : Fin (C + 1) // k.val ≤ i.val } =>
            if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
            else cast (congrArg M (show i = k.1 from
              Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
              (ofBoolM hM_bool i (by dsimp [i]; omega) false)) = prefixLE m i := by
          funext k; by_cases hk : k.1.val < i.val
          · simp only [hk, ↓reduceDIte, prefixLT_apply, prefixLE_apply]
          · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
            rcases k with ⟨k1, hk1_le⟩; dsimp only at hki ⊢; subst hki
            simp only [lt_irrefl, ↓reduceDIte, prefixLE_apply, cast_eq, ← ha, a, ofBoolM_toBoolM]
        simp_rw [condMsgGivenY_eq_div]; rw [← hmeq]
        have := congrArg (· / (margYPrefixLT p i (y, prefixLT m i)).toReal) hsum_ft'
        rw [add_div, div_self hden_pos.ne'] at this
        linarith
      · simp only [↓reduceIte]
        have hmeq : (fun k : { k : Fin (C + 1) // k.val ≤ i.val } =>
            if hlt : k.1.val < i.val then prefixLT m i ⟨k.1, hlt⟩
            else cast (congrArg M (show i = k.1 from
              Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm))
              (ofBoolM hM_bool i (by dsimp [i]; omega) true)) = prefixLE m i := by
          funext k; by_cases hk : k.1.val < i.val
          · simp only [hk, ↓reduceDIte, prefixLT_apply, prefixLE_apply]
          · have hki : k.1 = i := Fin.ext (le_antisymm k.2 (not_lt.mp hk))
            rcases k with ⟨k1, hk1_le⟩; dsimp only at hki ⊢; subst hki
            simp only [lt_irrefl, ↓reduceDIte, prefixLE_apply, cast_eq, ← ha, a, ofBoolM_toBoolM]
        simp_rw [condMsgGivenY_eq_div]; rw [hmeq]
  -- Combine `hj1_eq`, `hblocks_ge`, and `hp x y m`!
  rw [hj1_eq]
  have hp_fac := hp x y m
  let i1 : { i : Fin (C + 1) // 0 < i.val } := ⟨smoothIdx1 hC, Nat.zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)] at hp_fac
  simp only [i1, smoothIdx1_eq, Nat.one_mod, ↓reduceIte] at hp_fac
  have hprod_p : (∏ i ∈ Finset.univ.erase i1,
      if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) =
      ∏ blk : Fin (C - 1),
        if (blk.val + 2) % 2 = 1 then condMsgGivenX p ⟨blk.val + 2, by omega⟩ x m
        else condMsgGivenY p ⟨blk.val + 2, by omega⟩ y m := by
    refine Finset.prod_bij (fun i hi => ⟨i.1.val - 2, by
        have hne : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have : i.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
        have := i.2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have h1 := (Finset.mem_erase.mp ha).1; have h2 := (Finset.mem_erase.mp hb).1
        have : a.1.val ≠ 1 := fun h' => h1 (Subtype.ext (Fin.ext h'))
        have : b.1.val ≠ 1 := fun h' => h2 (Subtype.ext (Fin.ext h'))
        have := a.2; have := b.2
        exact Subtype.ext (Fin.ext (by have hval := congrArg Fin.val h; dsimp at hval; omega)))
      (fun blk _ => ⟨⟨⟨blk.val + 2, by omega⟩, by dsimp; omega⟩,
        Finset.mem_erase.mpr ⟨by
          intro h; have hval := congrArg (fun u => u.1.val) h
          dsimp [i1, smoothIdx1_eq] at hval; omega,
          Finset.mem_univ _⟩, Fin.ext (by simp only; omega)⟩)
      (fun i hi => by
        have hne : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have : i.1.val ≠ 1 := fun h =>
          hne (Subtype.ext (Fin.ext (by simpa [i1, smoothIdx1_eq] using h)))
        have hi0 := i.2; have hi_lt := i.1.isLt
        have hi2 : 2 ≤ i.1.val := by omega
        have hi_eq : (⟨i.1.val - 2 + 2, by omega⟩ : Fin (C + 1)) = i.1 :=
          Fin.ext (by simp only; omega)
        dsimp only; simp only [Nat.sub_add_cancel hi2])
  have hpref_nn : 0 ≤ (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
      condMsgGivenX p (smoothIdx1 hC) x m := by
    simp_rw [condMsgGivenX_eq_div]; positivity
  have hmul_le := mul_le_mul_of_nonneg_left hblocks_ge hpref_nn
  have hmul_le' :
      ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
        (condMsgGivenX p (smoothIdx1 hC) x m *
          ((∏ blk : Fin (C - 1),
              (if (blk.val + 2) % 2 = 1 then condMsgGivenX p ⟨blk.val + 2, by omega⟩ x m
               else condMsgGivenY p ⟨blk.val + 2, by omega⟩ y m) *
              biasedBlockWeight β (toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
                (m ⟨blk.val + 2, by omega⟩)) (smoothRealBits hC m' blk.val blk.isLt)) *
            ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K)))))) ≤
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
        (condMsgGivenX p (smoothIdx1 hC) x m *
          ∏ j ∈ Finset.univ.erase j1,
            if hodd : j.1.val % 2 = 1 then
              (smoothPiA hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, hodd⟩ x (prefixLT m' j.1) (m' j.1)).toReal
            else
              (smoothPiB hC hM_bool p hβ0 hβ1 ⟨j.1, j.2, by omega⟩ y
                (prefixLT m' j.1) (m' j.1)).toReal) := by
    calc
      _ = ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
            condMsgGivenX p (smoothIdx1 hC) x m) * _ := by ring
      _ ≤ _ := hmul_le
      _ = _ := by ring
  refine le_trans ?_ hmul_le'
  dsimp only [i1, smoothIdx1_eq] at hprod_p
  rw [hp_fac, hprod_p, Finset.prod_mul_distrib]
  exact le_of_eq (by dsimp only [smoothIdx1_eq]; ring)

/-- Core smoothing construction (`sim-analysis-2.tex:228-296`):
Given any `C`-message bit-by-bit protocol `p` (`C ≥ 2`, `M j = Bool` for `j > 1`), `β ∈ (0, 1/4]`,
and any odd block parameter `K : ℕ` (block size `L = 2 * K + 1`, alternating block length
`B_len = 2 * L - 1 = 4 * K + 1`) such that `4 * (C : ℝ) * exp (-4 * β ^ 2 * K) ≤ 1`,
there exists a `β`-smooth protocol `p'` with `C' = 1 + (C - 1) * (4 * K + 1)` messages,
`margXY p' = margXY p`, and
$$\mathsf{M}^{\mathsf{ext}}_I(p', f) \le \mathsf{M}^{\mathsf{ext}}_I(p, f) +
  8 I C \cdot \exp(-4 \beta^2 K).$$ -/
theorem smoothing_core {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (f : X → Y → Bool) {I β M_val : ℝ} (hI : 1 ≤ I) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hη_small : 4 * (C : ℝ) * Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ 1)
    (hM_ub : extMarginalInfo I p f ≤ (M_val : EReal)) :
    let C' := 1 + (C - 1) * (4 * K + 1)
    ∃ (M' : Fin (C' + 1) → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
      (p' : PMF (X × Y × Transcript M')),
      M' 0 = M 0 ∧ M' ⟨1, by omega⟩ = M ⟨1, by omega⟩ ∧
      IsProtocolDist p' ∧ margXY p' = margXY p ∧ IsBetaSmooth p' β ∧
      extMarginalInfo I p' f ≤
        ((M_val + 8 * I * (C : ℝ) * Real.exp (-4 * β ^ 2 * (K : ℝ)) : ℝ) : EReal) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  set L : ℕ := 2 * K + 1
  set η : ℝ := Real.exp (-4 * β ^ 2 * (K : ℝ))
  have hη_pos : 0 < η := Real.exp_pos _
  have hε_pos : 0 < 2 * I * (C : ℝ) * η := by
    have : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
    positivity
  have hlt : extMarginalInfo I p f < ((M_val + 2 * I * (C : ℝ) * η : ℝ) : EReal) :=
    lt_of_le_of_lt hM_ub (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨v, ⟨q, hq_rect, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt
  have hq_ub : extMarginalInfoDist I q p f ≤ ((M_val + 2 * I * (C : ℝ) * η : ℝ) : EReal) :=
    hv_lt.le
  let p' := smoothProtoDist (K := K) hC hM_bool p hβ0 hβ1
  let majProb (a : Bool) : ℝ :=
    ∑ r : Fin L → Bool, if majorityBool r = a then biasedBlockWeight β a r else 0
  have hmaj_ge : ∀ a : Bool, 1 - η ≤ majProb a := fun a => by
    have htot : majProb a + (∑ r : Fin L → Bool,
        if majorityBool r ≠ a then biasedBlockWeight β a r else 0) = 1 := by
      dsimp [majProb]; rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ r : Fin L → Bool, biasedBlockWeight β a r :=
          Finset.sum_congr rfl fun r _ => by by_cases h : majorityBool r = a <;> simp [h]
        _ = 1 := sum_biasedBlockWeight β a
    linarith [majority_error_le (K := K) hβ0 hβ1 a]
  have hη_le_quarter : η ≤ 1 / 4 := by
    have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [η] at *; nlinarith
  have hmaj_pos : ∀ a : Bool, 0 < majProb a := fun a => by linarith [hmaj_ge a]
  let q'_fn (t : X × Y × Transcript (smoothMNew K hC M)) : ℝ :=
    (q (t.1, t.2.1, smoothDecodeTrans hC hM_bool t.2.2)).toReal *
      (∏ blk : Fin (C - 1),
        let a := toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
          (smoothDecodeTrans hC hM_bool t.2.2 ⟨blk.val + 2, by omega⟩)
        biasedBlockWeight β a (smoothRealBits hC t.2.2 blk.val blk.isLt) / majProb a) *
      ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K)))
  have hq'_nn : ∀ t, 0 ≤ q'_fn t := fun t => by
    dsimp [q'_fn]
    refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun blk _ => ?_))
      (by positivity)
    exact div_nonneg (biasedBlockWeight_nonneg hβ0.le hβ1 _ _) (hmaj_pos _).le
  let eM' := smoothEquivM' (K := K) hC M
  let eM := smoothEquivM hC hM_bool
  have hq'_sum : ∑ t : X × Y × Transcript (smoothMNew K hC M), q'_fn t = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x y, ∑ m' : Transcript (smoothMNew K hC M), q'_fn (x, y, m') =
        ∑ m : Transcript M, (q (x, y, m)).toReal := fun x y => by
      rw [← eM'.symm.sum_comp, ← eM.symm.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ => ?_
      have hdb_sum : ∀ rb,
          (∑ db : Fin (C - 1) → Fin (2 * K) → Bool,
            q'_fn (x, y, smoothAssembleM' hC m0 m1 rb db)) =
          (q (x, y, eM.symm (m0, m1, fun blk => majorityBool (rb blk)))).toReal *
            (∏ blk : Fin (C - 1),
              biasedBlockWeight β (majorityBool (rb blk)) (rb blk) /
                majProb (majorityBool (rb blk))) := by
        intro rb
        have hconst : ∀ db, q'_fn (x, y, smoothAssembleM' hC m0 m1 rb db) =
            (q (x, y, eM.symm (m0, m1, fun blk => majorityBool (rb blk)))).toReal *
              (∏ blk : Fin (C - 1),
                biasedBlockWeight β (majorityBool (rb blk)) (rb blk) /
                  majProb (majorityBool (rb blk))) *
              ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K))) := fun db => by
          dsimp [q'_fn]
          have hd : smoothDecodeTrans hC hM_bool (smoothAssembleM' hC m0 m1 rb db) =
              eM.symm (m0, m1, fun blk => majorityBool (rb blk)) := by
            rw [smoothDecodeTrans_assemble]; rfl
          rw [hd]
          congr 2; refine Finset.prod_congr rfl fun blk _ => ?_
          have ha : toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
              (eM.symm (m0, m1, fun blk' => majorityBool (rb blk')) ⟨blk.val + 2, by omega⟩) =
              majorityBool (rb blk) := by
            have hinv := congrFun (congrArg (fun z => z.2.2)
              (eM.apply_symm_apply (m0, m1, fun blk' => majorityBool (rb blk')))) blk
            dsimp only [eM] at hinv; rw [smoothEquivM_apply] at hinv; exact hinv
          have hrb : smoothRealBits hC (smoothAssembleM' hC m0 m1 rb db) blk.val blk.isLt =
              rb blk := funext fun t => smoothRealBits_assemble hC m0 m1 rb db blk t
          rw [ha, hrb]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h2half : (2 : ℝ) ^ ((C - 1) * (2 * K)) * (1 / 2 : ℝ) ^ ((C - 1) * (2 * K)) = 1 := by
          rw [← mul_pow]; norm_num
        rw [← pow_mul, mul_comm (2 * K)]
        calc
          (2 : ℝ) ^ ((C - 1) * (2 * K)) *
              (((q (x, y, eM.symm (m0, m1, fun blk => majorityBool (rb blk)))).toReal *
                (∏ blk : Fin (C - 1),
                  biasedBlockWeight β (majorityBool (rb blk)) (rb blk) /
                    majProb (majorityBool (rb blk)))) *
                (1 / 2 : ℝ) ^ ((C - 1) * (2 * K)))
            = (q (x, y, eM.symm (m0, m1, fun blk => majorityBool (rb blk)))).toReal *
                (∏ blk : Fin (C - 1),
                  biasedBlockWeight β (majorityBool (rb blk)) (rb blk) /
                    majProb (majorityBool (rb blk))) *
                ((2 : ℝ) ^ ((C - 1) * (2 * K)) * (1 / 2 : ℝ) ^ ((C - 1) * (2 * K))) := by ring
          _ = _ := by rw [h2half, mul_one]
      change (∑ rb, ∑ db, q'_fn (x, y, smoothAssembleM' hC m0 m1 rb db)) = _
      simp_rw [hdb_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun (rb : Fin (C - 1) → Fin L → Bool) =>
          (fun blk => majorityBool (rb blk))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun bs _ => ?_
      have hfib' : (∑ rb ∈ Finset.univ.filter (fun rb : Fin (C - 1) → Fin L → Bool =>
            (fun blk => majorityBool (rb blk)) = bs),
            (q (x, y, eM.symm (m0, m1, fun blk => majorityBool (rb blk)))).toReal *
              ∏ blk : Fin (C - 1),
                biasedBlockWeight β (majorityBool (rb blk)) (rb blk) /
                  majProb (majorityBool (rb blk))) =
          (q (x, y, eM.symm (m0, m1, bs))).toReal *
            (∏ blk : Fin (C - 1),
              (∑ r : Fin L → Bool, if majorityBool r = bs blk then
                biasedBlockWeight β (bs blk) r / majProb (bs blk) else 0)) := by
        rw [Finset.sum_filter, Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rb _ => ?_
        by_cases h : (fun blk => majorityBool (rb blk)) = bs
        · simp only [h, ↓reduceIte]; congr 1; refine Finset.prod_congr rfl fun blk _ => ?_
          have hb := congrFun h blk; simp [hb]
        · simp only [h, ↓reduceIte]
          have hne : ∃ blk, majorityBool (rb blk) ≠ bs blk := by
            by_contra hall; push Not at hall; exact h (funext hall)
          obtain ⟨blk0, hblk0⟩ := hne
          rw [Finset.prod_eq_zero (Finset.mem_univ blk0) (by simp [hblk0]), mul_zero]
      rw [hfib']
      have hprod1 : (∏ blk : Fin (C - 1),
          (∑ r : Fin L → Bool, if majorityBool r = bs blk then
            biasedBlockWeight β (bs blk) r / majProb (bs blk) else 0)) = 1 := by
        refine Finset.prod_eq_one fun blk _ => ?_
        have : (∑ r : Fin L → Bool, if majorityBool r = bs blk then
            biasedBlockWeight β (bs blk) r / majProb (bs blk) else 0) =
            majProb (bs blk) / majProb (bs blk) := by
          dsimp [majProb]; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        rw [this, div_self (hmaj_pos _).ne']
      rw [hprod1, mul_one]
    have htot := PMF.sum_toReal q
    rw [Fintype.sum_prod_type] at htot
    simpa [Fintype.sum_prod_type, hinner] using htot
  let q' : PMF (X × Y × Transcript (smoothMNew K hC M)) :=
    PMF.ofFintype (fun t => ENNReal.ofReal (q'_fn t)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hq'_nn t), hq'_sum, ENNReal.ofReal_one])
  refine ⟨smoothMNew K hC M, inferInstance, inferInstance, p',
    smoothMNew_zero K hC M, smoothMNew_one K hC M,
    isProtocolDist_mkProtocolDist _ _ _ _, margXY_mkProtocolDist _ _ _ _,
    smoothProtoDist_isBetaSmooth hC hM_bool p hβ0 hβ1, ?_⟩
  have hq'_rect : IsRectangularDist (margXY p') q' := by
    dsimp only [p', smoothProtoDist_eq]; rw [margXY_mkProtocolDist]
    obtain ⟨Aq, Bq, hAq, hBq, hq_eq⟩ := hq_rect
    refine ⟨fun x m' => Aq x (smoothDecodeTrans hC hM_bool m') *
        (∏ blk : Fin (C - 1),
          let a := toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
            (smoothDecodeTrans hC hM_bool m' ⟨blk.val + 2, by omega⟩)
          biasedBlockWeight β a (smoothRealBits hC m' blk.val blk.isLt) / majProb a) *
        ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K))),
      fun y m' => Bq y (smoothDecodeTrans hC hM_bool m'),
      fun x m' => mul_nonneg (mul_nonneg (hAq _ _) (Finset.prod_nonneg fun _ _ =>
        div_nonneg (biasedBlockWeight_nonneg hβ0.le hβ1 _ _) (hmaj_pos _).le)) (by positivity),
      fun _ _ => hBq _ _,
      fun x y m' => ?_⟩
    dsimp only [q']; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq'_nn (x, y, m'))]
    dsimp [q'_fn]; rw [hq_eq]; ring
  refine (extMarginalInfo_le_extMarginalInfoDist hq'_rect).trans ?_
  rw [extMarginalInfoDist_le_iff]
  intro x y m' hmem
  set m := smoothDecodeTrans hC hM_bool m'
  set W : ℝ := (∏ blk : Fin (C - 1),
    let a := toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
      (m ⟨blk.val + 2, by omega⟩)
    biasedBlockWeight β a (smoothRealBits hC m' blk.val blk.isLt) / majProb a) *
    ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K)))
  have hW_pos : 0 < W := by
    dsimp [W]
    refine mul_pos (Finset.prod_pos fun blk _ =>
      div_pos (biasedBlockWeight_pos hβ0.le hβ1 _ _) (hmaj_pos _)) (by positivity)
  have hq'_eq : (q' (x, y, m')).toReal = (q (x, y, m)).toReal * W := by
    dsimp only [q']; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq'_nn (x, y, m'))]
    dsimp only [q'_fn, W, m]; ring
  have hq_mem : (x, y, m) ∈ q.support := by
    have hpos : 0 < (q' (x, y, m')).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
    rw [hq'_eq] at hpos
    exact (pmf_toReal_pos_iff _ _).mp (pos_of_mul_pos_left hpos hW_pos.le)
  obtain ⟨hp_ne, hadv_ne, hq_pt⟩ := (extMarginalInfoDist_le_iff.mp hq_ub) x y m hq_mem
  have hp_pos : 0 < (p (x, y, m)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp_ne)
  have hcondXY : ∀ x' y', condXYGivenM q' x' y' m' = condXYGivenM q x' y' m := fun x' y' => by
    simp_rw [condXYGivenM_eq_div]
    have hM : (margM q' m').toReal = (margM q m).toReal * W := by
      rw [margM_apply_toReal, margM_apply_toReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by
        dsimp only [q']; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq'_nn (u, v, m'))]
        dsimp only [q'_fn, W, m]; ring
    have hq'_uv : (q' (x', y', m')).toReal = (q (x', y', m)).toReal * W := by
      dsimp only [q']; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq'_nn (x', y', m'))]
      dsimp only [q'_fn, W, m]; ring
    rw [hq'_uv, hM, mul_div_mul_right _ _ hW_pos.ne']
  have hadv_eq : condAdv q' f m' = condAdv q f m := by
    simp_rw [condAdv_eq_sum]; simp_rw [hcondXY]
  have hp'_lb := smoothProtoDist_apply_ge (K := K) hC hM_bool hp hβ0 hβ1 x y m' hp_pos
  have hp'_pos : 0 < (p' (x, y, m')).toReal :=
    lt_of_lt_of_le (mul_pos (mul_pos hp_pos
      (Finset.prod_pos fun _ _ => biasedBlockWeight_pos hβ0.le hβ1 _ _)) (by positivity))
      hp'_lb
  have hp'_ne : (p' (x, y, m')).toReal ≠ 0 := hp'_pos.ne'
  have hadv'_ne : condAdv q' f m' ≠ 0 := by rwa [hadv_eq]
  refine ⟨hp'_ne, hadv'_ne, ?_⟩
  rw [hcondXY, hadv_eq]
  have hmarg_p' : margXY p' = margXY p := margXY_mkProtocolDist _ _ _ _
  rw [hmarg_p']
  have h1mη_pos : 0 < 1 - η := by linarith
  have hq'_pos : 0 < (q' (x, y, m')).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
  have hqp_le : (q' (x, y, m')).toReal / (p' (x, y, m')).toReal ≤
      ((q (x, y, m)).toReal / (p (x, y, m)).toReal) * (1 / (1 - η)) ^ (C - 1) := by
    have h1 : (q' (x, y, m')).toReal / (p' (x, y, m')).toReal ≤
        ((q (x, y, m)).toReal * W) /
        ((p (x, y, m)).toReal *
          (∏ blk : Fin (C - 1),
            let a := toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
              (m ⟨blk.val + 2, by omega⟩)
            biasedBlockWeight β a (smoothRealBits hC m' blk.val blk.isLt)) *
          ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K)))) := by
      rw [hq'_eq]
      exact div_le_div_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg hW_pos.le)
        (mul_pos (mul_pos hp_pos
          (Finset.prod_pos fun _ _ => biasedBlockWeight_pos hβ0.le hβ1 _ _)) (by positivity))
        hp'_lb
    refine h1.trans ?_
    have hW_cancel : ((q (x, y, m)).toReal * W) /
        ((p (x, y, m)).toReal *
          (∏ blk : Fin (C - 1),
            let a := toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
              (m ⟨blk.val + 2, by omega⟩)
            biasedBlockWeight β a (smoothRealBits hC m' blk.val blk.isLt)) *
          ((1 / 2 : ℝ) ^ ((C - 1) * (2 * K)))) =
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ∏ blk : Fin (C - 1), (1 / majProb (toBoolM hM_bool ⟨blk.val + 2, by omega⟩
            (by dsimp; omega) (m ⟨blk.val + 2, by omega⟩))) := by
      dsimp [W]
      simp_rw [one_div]
      rw [Finset.prod_div_distrib, Finset.prod_inv_distrib]
      have hpos_p1 : 0 < ∏ blk : Fin (C - 1), biasedBlockWeight β
          (toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega) (m ⟨blk.val + 2, by omega⟩))
          (smoothRealBits hC m' blk.val blk.isLt) :=
        Finset.prod_pos fun _ _ => biasedBlockWeight_pos hβ0.le hβ1 _ _
      have hpos_p2 : 0 < ∏ blk : Fin (C - 1), majProb
          (toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
            (m ⟨blk.val + 2, by omega⟩)) :=
        Finset.prod_pos fun _ _ => hmaj_pos _
      have hpos_h : (0 : ℝ) < (1 / 2 : ℝ) ^ ((C - 1) * (2 * K)) := by positivity
      field_simp [hp_pos.ne', hpos_p1.ne', hpos_p2.ne', hpos_h.ne']
    rw [hW_cancel]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ENNReal.toReal_nonneg hp_pos.le)
    calc
      _ ≤ ∏ _blk : Fin (C - 1), (1 / (1 - η)) := by
        have hpl : ∀ {s : Finset (Fin (C - 1))} {F G : Fin (C - 1) → ℝ},
            (∀ i ∈ s, 0 ≤ F i) → (∀ i ∈ s, F i ≤ G i) → ∏ i ∈ s, F i ≤ ∏ i ∈ s, G i := by
          intro s F G hF hFG
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hFG a (Finset.mem_insert_self a s))
              (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
                (fun i hi => hFG i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi => hF i (Finset.mem_insert_of_mem hi))
              (le_trans (hF a (Finset.mem_insert_self a s)) (hFG a (Finset.mem_insert_self a s)))
        exact hpl (fun _ _ => div_nonneg zero_le_one (hmaj_pos _).le) fun blk _ =>
          div_le_div_of_nonneg_left (by norm_num) h1mη_pos (hmaj_ge _)
      _ = (1 / (1 - η)) ^ (C - 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlog_step : Real.logb 2
      ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
        ((q' (x, y, m')).toReal / (p' (x, y, m')).toReal) ^ I *
        |condAdv q f m| ^ (-12 * I / deltaConst)) ≤
      Real.logb 2
      ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
        |condAdv q f m| ^ (-12 * I / deltaConst)) +
      I * (C : ℝ) * Real.logb 2 (1 / (1 - η)) := by
    have hq_pos : 0 < (q (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hq_mem
    have hμ_pos : 0 < (margXY p (x, y)).toReal :=
      lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply p (fun t => (t.1, t.2.1)) (x, y, m)))
    have hm_pos : 0 < (margM q m).toReal :=
      lt_of_lt_of_le hq_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply q (fun t => t.2.2) (x, y, m)))
    have hbase_pos : 0 < (condXYGivenM q x y m / (margXY p (x, y)).toReal) *
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
        |condAdv q f m| ^ (-12 * I / deltaConst) := by
      simp_rw [condXYGivenM_eq_div]; have := abs_pos.mpr hadv_ne; positivity
    have hpow_le : ((q' (x, y, m')).toReal / (p' (x, y, m')).toReal) ^ I ≤
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I * ((1 / (1 - η)) ^ (C - 1)) ^ I := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hqp_le (by linarith)
    have hprod_le2 :
        (condXYGivenM q x y m / (margXY p (x, y)).toReal) *
          ((q' (x, y, m')).toReal / (p' (x, y, m')).toReal) ^ I *
          |condAdv q f m| ^ (-12 * I / deltaConst) ≤
        ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
          ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
          |condAdv q f m| ^ (-12 * I / deltaConst)) *
        ((1 / (1 - η)) ^ (C - 1)) ^ I := by
      have h1 := mul_le_mul_of_nonneg_left hpow_le (by simp_rw [condXYGivenM_eq_div]; positivity :
        0 ≤ condXYGivenM q x y m / (margXY p (x, y)).toReal)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤
        |condAdv q f m| ^ (-12 * I / deltaConst))
      exact h2.trans_eq (by ring)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by simp_rw [condXYGivenM_eq_div]; have := abs_pos.mpr hadv_ne; positivity) hprod_le2
    rw [Real.logb_mul hbase_pos.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_pow] at hlog
    have hC1 : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.sub_le C 1
    have hlog_nn : 0 ≤ Real.logb 2 (1 / (1 - η)) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div h1mη_pos]; linarith)
    have hdeg3 : I * (((C - 1 : ℕ) : ℝ) * Real.logb 2 (1 / (1 - η))) ≤
        I * (C : ℝ) * Real.logb 2 (1 / (1 - η)) := by
      rw [mul_assoc I (C : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC1 hlog_nn) (by linarith)
    linarith
  have hlog_eta : Real.logb 2 (1 / (1 - η)) ≤ 4 * η := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h2
      linarith
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 : Real.log (1 / (1 - η)) ≤ 1 / (1 - η) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 / (1 - η) - 1 = η / (1 - η) := by field_simp [h1mη_pos.ne']; ring
    have h3 : η / (1 - η) ≤ 2 * η := by rw [div_le_iff₀ h1mη_pos]; nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlog_eta (by positivity : (0 : ℝ) ≤ I * (C : ℝ))]

/-- **Theorem (`thm:smoothing`, `sim-analysis-2.tex:224-226`)**:
Every bit-by-bit protocol `p` with `C ≥ 2` messages and finite `extMarginalInfo I p f` can be
smoothed to a `β`-smooth protocol `p'` with `C' ≤ O(C * log(I * C) / β^2)` messages and
`extMarginalInfo I p' f ≤ extMarginalInfo I p f + 1`. -/
theorem thm_smoothing {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (f : X → Y → Bool) {I β M_val : ℝ} (hI : 1 ≤ I) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hM_ub : extMarginalInfo I p f ≤ (M_val : EReal)) :
    let K : ℕ := Nat.ceil (Real.log (8 * I * (C : ℝ)) / (4 * β ^ 2)) + 1
    let C' := 1 + (C - 1) * (4 * K + 1)
    ∃ (M' : Fin (C' + 1) → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
      (p' : PMF (X × Y × Transcript M')),
      M' 0 = M 0 ∧ M' ⟨1, by omega⟩ = M ⟨1, by omega⟩ ∧
      IsProtocolDist p' ∧ margXY p' = margXY p ∧ IsBetaSmooth p' β ∧
      extMarginalInfo I p' f ≤ ((M_val + 1 : ℝ) : EReal) := by
  intro K C'
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have h8IC : (8 : ℝ) ≤ 8 * I * C := by
    have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
    nlinarith
  have hK_ge : Real.log (8 * I * (C : ℝ)) / (4 * β ^ 2) ≤ (K : ℝ) := by
    dsimp [K]; push_cast
    linarith [Nat.le_ceil (Real.log (8 * I * (C : ℝ)) / (4 * β ^ 2))]
  have hexp_le : Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ 1 / (8 * I * (C : ℝ)) := by
    have hmul : Real.log (8 * I * (C : ℝ)) ≤ 4 * β ^ 2 * (K : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 4 * β ^ 2)).mp hK_ge; linarith
    calc
      Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ Real.exp (-Real.log (8 * I * (C : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (8 * I * (C : ℝ))))⁻¹ := Real.exp_neg _
      _ = 1 / (8 * I * (C : ℝ)) := by rw [Real.exp_log (by positivity), one_div]
  have hη_small : 4 * (C : ℝ) * Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 4 * C)
    refine h1.trans ?_
    have : 4 * (C : ℝ) * (1 / (8 * I * (C : ℝ))) = 1 / (2 * I) := by
      field_simp [hC_pos.ne', (by linarith : (0 : ℝ) < I).ne']; norm_num
    rw [this, div_le_one (by linarith)]; linarith
  obtain ⟨M', hFM', hNM', p', h0, h1, hp', hxy, hsm, hub⟩ :=
    smoothing_core hC hM_bool hp f hI hβ0 hβ1 hη_small hM_ub
  refine ⟨M', hFM', hNM', p', h0, h1, hp', hxy, hsm, hub.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 8 * I * C)
  have h2 : 8 * I * (C : ℝ) * (1 / (8 * I * (C : ℝ))) = 1 := by
    field_simp [hC_pos.ne', (by linarith : (0 : ℝ) < I).ne']
  linarith

/-- **`+I` variant of `thm_smoothing`** (`external-info.tex:6`):
Smoothing with `C' ≤ O(C * log C / β^2)` (independent of `I`) and
`extMarginalInfo I p' f ≤ extMarginalInfo I p f + I`. -/
theorem thm_smoothing_add_I {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (f : X → Y → Bool) {I β M_val : ℝ} (hI : 1 ≤ I) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hM_ub : extMarginalInfo I p f ≤ (M_val : EReal)) :
    let K : ℕ := Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) + 1
    let C' := 1 + (C - 1) * (4 * K + 1)
    ∃ (M' : Fin (C' + 1) → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
      (p' : PMF (X × Y × Transcript M')),
      M' 0 = M 0 ∧ M' ⟨1, by omega⟩ = M ⟨1, by omega⟩ ∧
      IsProtocolDist p' ∧ margXY p' = margXY p ∧ IsBetaSmooth p' β ∧
      extMarginalInfo I p' f ≤ ((M_val + I : ℝ) : EReal) := by
  intro K C'
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hK_ge : Real.log (8 * (C : ℝ)) / (4 * β ^ 2) ≤ (K : ℝ) := by
    dsimp [K]; push_cast
    linarith [Nat.le_ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2))]
  have hexp_le : Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ 1 / (8 * (C : ℝ)) := by
    have hmul : Real.log (8 * (C : ℝ)) ≤ 4 * β ^ 2 * (K : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 4 * β ^ 2)).mp hK_ge; linarith
    calc
      Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ Real.exp (-Real.log (8 * (C : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (8 * (C : ℝ))))⁻¹ := Real.exp_neg _
      _ = 1 / (8 * (C : ℝ)) := by rw [Real.exp_log (by positivity), one_div]
  have hη_small : 4 * (C : ℝ) * Real.exp (-4 * β ^ 2 * (K : ℝ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 4 * C)
    refine h1.trans ?_
    have : 4 * (C : ℝ) * (1 / (8 * (C : ℝ))) = 1 / 2 := by
      field_simp [hC_pos.ne']; norm_num
    linarith
  obtain ⟨M', hFM', hNM', p', h0, h1, hp', hxy, hsm, hub⟩ :=
    smoothing_core hC hM_bool hp f hI hβ0 hβ1 hη_small hM_ub
  refine ⟨M', hFM', hNM', p', h0, h1, hp', hxy, hsm, hub.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 8 * I * C)
  have h2 : 8 * I * (C : ℝ) * (1 / (8 * (C : ℝ))) = I := by field_simp [hC_pos.ne']
  linarith

end Smoothing

end Papers.arxiv_2312_03076
