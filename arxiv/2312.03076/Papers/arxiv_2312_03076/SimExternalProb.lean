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
public import Papers.arxiv_2312_03076.MarginalInfoBounds
public import Papers.arxiv_2312_03076.SimExternalDefs
public import Papers.arxiv_2312_03076.SimExternalProto
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.ConsequencesKL
import Papers.arxiv_2312_03076.DivConcentrateCond
import Papers.arxiv_2312_03076.DivConcentrateDefs
import Papers.arxiv_2312_03076.ProtocolMarginal
import Papers.arxiv_2312_03076.SendFin
import Papers.arxiv_2312_03076.SimBoundedRoundDefs
import Papers.arxiv_2312_03076.SimReject
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability & Concentration Helpers for External Simulation (`external-info.tex`)

Establishes the per-phase probability identities and concentration bounds for Section 7.3
(`external-info.tex:110-185`) of Iyer and Rao (arXiv:2312.03076):

* `margXYPrefixLE_eq_prod_all`, `margXYPrefixLE_ratio_eq_prod`, `margPrefixLE_telescoping`:
  unconditional prefix factorization and telescoping identities.
* `extQZ_bounds`, `extRound1_bounds`: exact probability bounds for Steps 4–5 (`Q ∧ Z`) and
  Round-1 correlated sampling.
* `extIterExp`, `sum_extStep3Reached_eq_iterExp`, `extIterExp_zero_of_disagree`: Markov-chain
  expectation representation of Step-3 completion.
* `extRawA`, `extRawB`, `extBadConc`, `extRaw_gt_one_cond_le`, `extBadConc_prob_le`: unclamped
  acceptance-ratio product identity and prefix-conditioned concentration union bound.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalProb

universe u

/-! ### Unconditional prefix factorization for `IsProtocolDist` and `margPrefixLE` -/

theorem margXYPrefixLE_eq_prod_all {X Y : Type u} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (k : Fin (C + 1)) (x : X) (y : Y) (m : Transcript M) :
    (margXYPrefixLE p k (x, y, prefixLE m k)).toReal =
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
        ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k.val },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun j => Fintype.ofFinite (M j)
  suffices h : ∀ (n : ℕ) (hn : n < C + 1) (m' : Transcript M),
      (margXYPrefixLE p ⟨n, hn⟩ (x, y, prefixLE m' ⟨n, hn⟩)).toReal =
        (margXY p (x, y)).toReal * (margM0 p (m' 0)).toReal *
          ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m' else condMsgGivenY p i.1 y m' by
    exact h k.val k.isLt m
  intro n; induction n with
  | zero =>
    intro hn m'
    have h0 := hp.margXYPrefixLE_zero_eq x y m'
    have hempty : IsEmpty { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ 0 } := ⟨fun i => by omega⟩
    rw [Finset.prod_eq_one (fun i _ => (hempty.false i).elim), mul_one]
    exact h0
  | succ n ih =>
    intro hn m'
    let k0 : Fin (C + 1) := ⟨n, by omega⟩
    let k1 : Fin (C + 1) := ⟨n + 1, hn⟩
    let ek1 : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n + 1 } :=
      ⟨k1, by dsimp [k1]; omega, le_rfl⟩
    have hsplit_prod : ∀ u : Transcript M,
        (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n + 1 },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x u else condMsgGivenY p i.1 y u) =
        (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x u else condMsgGivenY p i.1 y u) *
        (if k1.val % 2 = 1 then condMsgGivenX p k1 x u else condMsgGivenY p k1 y u) := fun u => by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ek1)]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
          have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
          have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
          have := i.2.2; dsimp [k1] at *; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z => z.1) h))
        (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by
            have hv := congrArg (fun z => z.1.val) h
            dsimp [ek1, k1] at hv; have := j.2.2; omega, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    by_cases hk0_zero : (margXYPrefixLE p k0 (x, y, prefixLE m' k0)).toReal = 0
    · have hk1_zero : (margXYPrefixLE p k1 (x, y, prefixLE m' k1)).toReal = 0 := by
        have hle : (margXYPrefixLE p k1 (x, y, prefixLE m' k1)).toReal ≤
            (margXYPrefixLE p k0 (x, y, prefixLE m' k0)).toReal := by
          rw [margXYPrefixLE_eq_map, margXYPrefixLE_eq_map, PMF.map_apply_toReal,
            PMF.map_apply_toReal]
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            simp only [Prod.mk.injEq] at h1 ⊢
            exact ⟨h1.1, h1.2.1, funext fun j =>
              congrFun h1.2.2 ⟨j.1, by have := j.2; dsimp [k0, k1] at *; omega⟩⟩
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
        exact le_antisymm (hle.trans_eq hk0_zero) ENNReal.toReal_nonneg
      have hih0 := ih (by omega) m'
      rw [hk0_zero] at hih0
      rw [hk1_zero, hsplit_prod m', ← mul_assoc, ← hih0, zero_mul]
    · have hk0_pos : 0 < (margXYPrefixLE p k0 (x, y, prefixLE m' k0)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk0_zero)
      have hex_supp : ∃ m0 : Transcript M, (x, y, m0) ∈ p.support ∧
          prefixLE m0 k0 = prefixLE m' k0 := by
        by_contra hall; push Not at hall
        have h0 : (margXYPrefixLE p k0 (x, y, prefixLE m' k0)).toReal = 0 := by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · simp only [Prod.mk.injEq] at h
            rcases t with ⟨tx, ty, tm⟩
            rcases h with ⟨rfl, rfl, hpre⟩
            by_cases htm : (x, y, tm) ∈ p.support
            · exact absurd hpre.symm (hall tm htm)
            · rw [(p.apply_eq_zero_iff _).mpr htm, ENNReal.toReal_zero]
          · rfl
        linarith
      obtain ⟨m0, hm0_supp, hm0_pre⟩ := hex_supp
      let upd : M k1 → Transcript M := Function.update m0 k1
      have hpre_upd : prefixLE (upd (m' k1)) k1 = prefixLE m' k1 := by
        funext ⟨j, hj⟩; dsimp only [prefixLE_apply, upd]
        by_cases hjk : j = k1
        · subst hjk; simp
        · have hj_le : j.val ≤ n := by
            have : j.val ≠ n + 1 := fun h => hjk (Fin.ext h)
            dsimp [k1] at hj; omega
          simpa [prefixLE_apply, Function.update_of_ne hjk] using congrFun hm0_pre ⟨j, hj_le⟩
      have hle_v : ∀ v : M k1,
          (margXYPrefixLE p k1 (x, y, prefixLE (upd v) k1)).toReal ≤
            (margXY p (x, y)).toReal * (margM0 p (upd v 0)).toReal *
              ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n + 1 },
                if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd v)
                else condMsgGivenY p i.1 y (upd v) :=
        fun v => hp.margXYPrefixLE_le_prod k1 x y (upd v)
      have hprod_upd : ∀ v : M k1,
          (margXY p (x, y)).toReal * (margM0 p (upd v 0)).toReal *
            (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n + 1 },
              if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd v)
              else condMsgGivenY p i.1 y (upd v)) =
          (margXYPrefixLE p k0 (x, y, prefixLE m0 k0)).toReal *
            (if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
             else condMsgGivenY p k1 y (upd v)) := fun v => by
        rw [hsplit_prod (upd v), ih (by omega) m0]
        have h0_eq : upd v 0 = m0 0 := Function.update_of_ne (by
          intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega) v m0
        have hrest_eq : (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd v)
            else condMsgGivenY p i.1 y (upd v)) =
            ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n },
              if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m0
              else condMsgGivenY p i.1 y m0 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hle_eq : prefixLE (upd v) i.1 = prefixLE m0 i.1 := funext fun j => by
            have hne : j.1 ≠ k1 := fun h => by
              have := congrArg Fin.val h; have := i.2.2; have := j.2; dsimp [k1] at *; omega
            simp [prefixLE_apply, upd, Function.update_of_ne hne]
          have hlt_eq : prefixLT (upd v) i.1 = prefixLT m0 i.1 :=
            funext fun j => congrFun hle_eq ⟨j.1, le_of_lt j.2⟩
          simp only [condMsgGivenX_eq_div, condMsgGivenY_eq_div, hle_eq, hlt_eq]
        rw [h0_eq, hrest_eq]; ring
      have hsum_lhs : (∑ v : M k1, (margXYPrefixLE p k1 (x, y, prefixLE (upd v) k1)).toReal) =
          (margXYPrefixLE p k0 (x, y, prefixLE m0 k0)).toReal := by
        simp_rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : (x, y, prefixLE m0 k0) = (u.1, u.2.1, prefixLE u.2.2 k0)
        · simp only [eq_true hu, ↓reduceIte]
          rw [Finset.sum_eq_single (u.2.2 k1)]
          · have heq : (x, y, prefixLE (upd (u.2.2 k1)) k1) = (u.1, u.2.1, prefixLE u.2.2 k1) := by
              simp only [Prod.mk.injEq] at hu ⊢
              refine ⟨hu.1, hu.2.1, funext fun ⟨j, hj⟩ => ?_⟩
              by_cases hjk : j = k1
              · subst hjk; simp [prefixLE_apply, upd]
              · have hlt : j.val ≤ n := by
                  have : j.val ≠ n + 1 := fun h => hjk (Fin.ext h)
                  dsimp [k1] at hj; omega
                simpa [prefixLE_apply, upd, Function.update_of_ne hjk] using congrFun hu.2.2 ⟨j,
                  hlt⟩
            simp [eq_true heq]
          · intro v _ hv; split_ifs with h'
            · exfalso; apply hv
              have := congrFun (congrArg (fun z => z.2.2) h') ⟨k1, le_rfl⟩
              simpa [prefixLE_apply, upd] using this
            · rfl
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [eq_false hu, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          split_ifs with h'
          · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨h'.1, h'.2.1, funext fun j => by
              have hne : j.1 ≠ k1 := fun h => by
                have := congrArg Fin.val h; have := j.2; dsimp [k0, k1] at *; omega
              have := congrFun h'.2.2 ⟨j.1, by have := j.2; dsimp [k0, k1] at *; omega⟩
              simpa [prefixLE_apply, upd, Function.update_of_ne hne] using this⟩
          · rfl
      have hsum_fac : (∑ v : M k1,
          if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
          else condMsgGivenY p k1 y (upd v)) = 1 := by
        have hp_pos : 0 < (p (x, y, m0)).toReal := (pmf_toReal_pos_iff p _).mpr hm0_supp
        have hlt_upd : ∀ v : M k1, prefixLT (upd v) k1 = prefixLT m0 k1 := fun v =>
          funext fun j => by simp [prefixLT_apply, upd, Function.update_of_ne (Fin.ne_of_lt j.2)]
        split_ifs with ho
        · have hdx : 0 < (margXPrefixLT p k1 (x, prefixLT m0 k1)).toReal :=
            lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
              (PMF.le_map_apply p (fun t => (t.1, prefixLT t.2.2 k1)) (x, y, m0)))
          simp_rw [condMsgGivenX_eq_div, hlt_upd]
          rw [← Finset.sum_div, div_eq_one_iff_eq hdx.ne']
          simp_rw [margXPrefixLE_eq_map, margXPrefixLT_eq_map, PMF.map_apply_toReal]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (x, prefixLT m0 k1) = (u.1, prefixLT u.2.2 k1)
          · simp only [eq_true hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
            · have heq : (x, prefixLE (upd (u.2.2 k1)) k1) = (u.1, prefixLE u.2.2 k1) := by
                simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun ⟨j, hj⟩ => ?_⟩
                by_cases hjk : j = k1
                · subst hjk; simp [prefixLE_apply, upd]
                · have hlt : j.val < k1.val := by
                    have : j.val ≠ k1.val := fun h => hjk (Fin.ext h); omega
                  simpa [prefixLE_apply, prefixLT_apply, upd, Function.update_of_ne hjk] using
                    congrFun hu.2 ⟨j, hlt⟩
              simp [eq_true heq]
            · intro v _ hv; split_ifs with h'
              · exfalso; apply hv
                simpa [prefixLE_apply, upd] using congrFun (congrArg Prod.snd h') ⟨k1, le_rfl⟩
              · rfl
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · simp only [eq_false hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
            split_ifs with h'
            · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
              exact ⟨h'.1, funext fun j => by
                simpa [prefixLE_apply, prefixLT_apply, upd,
                  Function.update_of_ne (Fin.ne_of_lt j.2)] using
                  congrFun h'.2 ⟨j.1, le_of_lt j.2⟩⟩
            · rfl
        · have hdy : 0 < (margYPrefixLT p k1 (y, prefixLT m0 k1)).toReal :=
            lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
              (PMF.le_map_apply p (fun t => (t.2.1, prefixLT t.2.2 k1)) (x, y, m0)))
          simp_rw [condMsgGivenY_eq_div, hlt_upd]
          rw [← Finset.sum_div, div_eq_one_iff_eq hdy.ne']
          simp_rw [margYPrefixLE_eq_map, margYPrefixLT_eq_map, PMF.map_apply_toReal]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (y, prefixLT m0 k1) = (u.2.1, prefixLT u.2.2 k1)
          · simp only [eq_true hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
            · have heq : (y, prefixLE (upd (u.2.2 k1)) k1) = (u.2.1, prefixLE u.2.2 k1) := by
                simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun ⟨j, hj⟩ => ?_⟩
                by_cases hjk : j = k1
                · subst hjk; simp [prefixLE_apply, upd]
                · have hlt : j.val < k1.val := by
                    have : j.val ≠ k1.val := fun h => hjk (Fin.ext h); omega
                  simpa [prefixLE_apply, prefixLT_apply, upd, Function.update_of_ne hjk] using
                    congrFun hu.2 ⟨j, hlt⟩
              simp [eq_true heq]
            · intro v _ hv; split_ifs with h'
              · exfalso; apply hv
                simpa [prefixLE_apply, upd] using congrFun (congrArg Prod.snd h') ⟨k1, le_rfl⟩
              · rfl
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · simp only [eq_false hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
            split_ifs with h'
            · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
              exact ⟨h'.1, funext fun j => by
                simpa [prefixLE_apply, prefixLT_apply, upd,
                  Function.update_of_ne (Fin.ne_of_lt j.2)] using
                  congrFun h'.2 ⟨j.1, le_of_lt j.2⟩⟩
            · rfl
      have heq_v : (margXYPrefixLE p k1 (x, y, prefixLE (upd (m' k1)) k1)).toReal =
          (margXY p (x, y)).toReal * (margM0 p (upd (m' k1) 0)).toReal *
            ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ n + 1 },
              if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd (m' k1))
              else condMsgGivenY p i.1 y (upd (m' k1)) := by
        by_contra hne
        have hlt := lt_of_le_of_ne (hle_v (m' k1)) hne
        have hsum_lt := Finset.sum_lt_sum (fun v _ => hle_v v) ⟨m' k1, Finset.mem_univ _, hlt⟩
        simp_rw [hprod_upd] at hsum_lt
        rw [hsum_lhs, ← Finset.mul_sum, hsum_fac, mul_one] at hsum_lt
        exact lt_irrefl _ hsum_lt
      rw [← hpre_upd, heq_v]
      have h0_m' : upd (m' k1) 0 = m' 0 := by
        have := congrFun hm0_pre ⟨0, Nat.zero_le n⟩
        dsimp only [prefixLE_apply] at this
        have hne : (0 : Fin (C + 1)) ≠ k1 := by
          intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
        dsimp only [upd]
        rw [Function.update_of_ne hne, this]
      rw [h0_m']
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hle_i : prefixLE (upd (m' k1)) i.1 = prefixLE m' i.1 :=
        funext fun j => congrFun hpre_upd ⟨j.1, le_trans j.2 i.2.2⟩
      have hlt_i : prefixLT (upd (m' k1)) i.1 = prefixLT m' i.1 :=
        funext fun j => congrFun hpre_upd ⟨j.1, le_trans (le_of_lt j.2) i.2.2⟩
      simp only [condMsgGivenX_eq_div, condMsgGivenY_eq_div, hle_i, hlt_i]

theorem margXYPrefixLE_ratio_eq_prod {X Y : Type u} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {ℓ k : Fin (C + 1)} (hℓk : ℓ.val ≤ k.val)
    {x : X} {y : Y} {m : Transcript M}
    (hpos : 0 < (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) :
    (margXYPrefixLE p k (x, y, prefixLE m k)).toReal /
      (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal =
    ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val),
      if i.val % 2 = 1 then condMsgGivenX p i x m else condMsgGivenY p i y m := by
  have hk_eq := margXYPrefixLE_eq_prod_all hp k x y m
  have hℓ_eq := margXYPrefixLE_eq_prod_all hp ℓ x y m
  have hsplit : (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k.val },
      if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) =
      (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ ℓ.val },
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val),
        if i.val % 2 = 1 then condMsgGivenX p i x m else condMsgGivenY p i y m) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k.val } => i.1.val ≤ ℓ.val)]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (congrArg (fun z => z.1) h))
        (fun j _ => ⟨⟨j.1, j.2.1, le_trans j.2.2 hℓk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2.2⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun i _ => i.1)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (Finset.mem_filter.mp hi).2; omega, i.2.2⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, by have := (Finset.mem_filter.mp hj).2; omega,
          (Finset.mem_filter.mp hj).2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩, rfl⟩)
        (fun _ _ => rfl)
  rw [hk_eq, hsplit, ← mul_assoc, ← hℓ_eq, mul_div_cancel_left₀ _ hpos.ne']

theorem margPrefixLE_telescoping {X Y : Type u} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M))
    {ℓ k : Fin (C + 1)} (hℓk : ℓ.val ≤ k.val) (m : Transcript M)
    (hpos : 0 < (margPrefixLE p k (prefixLE m k)).toReal) :
    (margPrefixLE p ℓ (prefixLE m ℓ)).toReal *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val),
        condMsgGivenPrefix p i m) =
    (margPrefixLE p k (prefixLE m k)).toReal ∧
    ∀ i : Fin (C + 1), i.val ≤ k.val → 0 < i.val → 0 < condMsgGivenPrefix p i m := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun j => Fintype.ofFinite (M j)
  have hle_pos : ∀ i : Fin (C + 1), i.val ≤ k.val →
      0 < (margPrefixLE p i (prefixLE m i)).toReal := fun i hi => by
    refine lt_of_lt_of_le hpos ?_
    rw [margPrefixLE_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; exact funext fun j => congrFun h1 ⟨j.1, le_trans j.2 hi⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hlt_eq : ∀ (i : Fin (C + 1)) (hi : 0 < i.val),
      (margPrefixLT p i (prefixLT m i)).toReal =
        (margPrefixLE p ⟨i.val - 1, by omega⟩ (prefixLE m ⟨i.val - 1, by omega⟩)).toReal :=
    fun i hi => by
      rw [margPrefixLT_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : prefixLT m i = prefixLT u.2.2 i ↔
          prefixLE m ⟨i.val - 1, by omega⟩ = prefixLE u.2.2 ⟨i.val - 1, by omega⟩ := by
        constructor
        · intro h; exact funext fun j => congrFun h ⟨j.1, by have := j.2; dsimp at *; omega⟩
        · intro h; exact funext fun j => congrFun h ⟨j.1, by have := j.2; dsimp at *; omega⟩
      by_cases h : prefixLT m i = prefixLT u.2.2 i
      · simp [eq_true h, eq_true (hiff.mp h)]
      · simp [eq_false h, eq_false (mt hiff.mpr h)]
  have hcp_pos : ∀ i : Fin (C + 1), i.val ≤ k.val → 0 < i.val → 0 < condMsgGivenPrefix p i m :=
    fun i hik hi => by
      simp_rw [condMsgGivenPrefix_eq_div]
      rw [hlt_eq i hi]
      exact div_pos (hle_pos i hik) (hle_pos ⟨i.val - 1, by omega⟩ (by dsimp; omega))
  refine ⟨?_, hcp_pos⟩
  suffices htel : ∀ (d : ℕ) (hd : ℓ.val + d ≤ k.val),
      (margPrefixLE p ℓ (prefixLE m ℓ)).toReal *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ ℓ.val + d),
          condMsgGivenPrefix p i m) =
      (margPrefixLE p ⟨ℓ.val + d, lt_of_le_of_lt hd k.isLt⟩
        (prefixLE m ⟨ℓ.val + d, lt_of_le_of_lt hd k.isLt⟩)).toReal by
    have h0 := htel (k.val - ℓ.val) (by omega)
    have hadd : ℓ.val + (k.val - ℓ.val) = k.val := Nat.add_sub_of_le hℓk
    have hfin : (⟨ℓ.val + (k.val - ℓ.val), lt_of_le_of_lt (by omega) k.isLt⟩ : Fin (C + 1)) = k :=
      Fin.ext hadd
    have hval : ∀ {a b : Fin (C + 1)}, a = b →
        (margPrefixLE p a (prefixLE m a)).toReal = (margPrefixLE p b (prefixLE m b)).toReal := by
      rintro _ _ rfl; rfl
    rw [← hval hfin, ← h0]
    congr 2; ext i; simp [hadd]
  intro d; induction d with
  | zero =>
    intro _
    have hempty : Finset.univ.filter
        (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ ℓ.val + 0) = ∅ := by
      ext i; simp
    rw [hempty, Finset.prod_empty, mul_one]
    have hfin0 : (⟨ℓ.val + 0, lt_of_le_of_lt (by omega) k.isLt⟩ : Fin (C + 1)) = ℓ :=
      Fin.ext (Nat.add_zero _)
    have hval : ∀ {a b : Fin (C + 1)}, a = b →
        (margPrefixLE p a (prefixLE m a)).toReal = (margPrefixLE p b (prefixLE m b)).toReal := by
      rintro _ _ rfl; rfl
    exact hval hfin0.symm
  | succ d ih =>
    intro hd
    let k_cur : Fin (C + 1) := ⟨ℓ.val + (d + 1), lt_of_le_of_lt hd k.isLt⟩
    let k_prev : Fin (C + 1) := ⟨ℓ.val + d, lt_of_le_of_lt (by omega) k.isLt⟩
    have hmem_cur : k_cur ∈ Finset.univ.filter
        (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ ℓ.val + (d + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k_cur]; omega, le_rfl⟩
    rw [← Finset.prod_erase_mul _ _ hmem_cur]
    have herase : (Finset.univ.filter
        (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ ℓ.val + (d + 1))).erase k_cur =
        Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ ℓ.val + d) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, h1, h2⟩
        have : i.val ≠ ℓ.val + (d + 1) := fun h => hne (Fin.ext h)
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp [k_cur] at this; omega,
          h1, by omega⟩
    rw [herase, ← mul_assoc, ih (by omega)]
    simp_rw [condMsgGivenPrefix_eq_div]
    rw [hlt_eq k_cur (by dsimp [k_cur]; omega)]
    have hprev_eq : (⟨k_cur.val - 1, by omega⟩ : Fin (C + 1)) = k_prev :=
      Fin.ext (Nat.add_sub_cancel _ 1)
    rw [hprev_eq, mul_div_cancel₀ _ (hle_pos k_prev (by dsimp [k_prev]; omega)).ne']

/-! ### Analysis inside `SimExtCtx` -/

section WithCtx

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
  {f : X → Y → Bool} {α' I : ℝ}

/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.R :=
  c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.Msg :=
  c.pkg1.instFMsg
/-- `Fintype` instance for Alice's Step-3 coin space `c.Ω_ζA`. -/
local instance instFΩζA_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζA := c.instFΩζA
/-- `Fintype` instance for Bob's Step-3 coin space `c.Ω_ζB`. -/
local instance instFΩζB_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζB := c.instFΩζB
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηA :=
  c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηB :=
  c.instFΩηB
/-- `Fintype` instance for `extStep3Omega c`. -/
noncomputable local instance instFStep3_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    Fintype (extStep3Omega c) := Pi.instFintype
/-- `Fintype` instance for `extHash c`. -/
noncomputable local instance instFHash_sep (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    Fintype (extHash c) := Pi.instFintype

lemma extCtx_supp (c : SimExtCtx hC p hβ0 hβ1 f α' I) : c.q.support ⊆ p.support :=
  fun ⟨x, y, m⟩ h => (pmf_toReal_pos_iff p _).mp
    (lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm (extMarginalInfoDist_le_iff.mp c.hq_ub x y m h).1))

/-- Exact `Q` and `Z` acceptance bounds on `setS ∩ q.support` (`external-info.tex:153-176`). -/
theorem extQZ_bounds (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y)
    (m : Transcript M) (hSq : (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20 ∩ c.q.support) :
    (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) *
      (1 - (6 * c.t + 3) * c.ε) ≤
      (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
        (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((extNuHash c h).toReal *
          (@ite _ (extQ c x y m ηA ηB ∧
            extZ c x y m h) (Classical.propDecidable _) ((1 : ℝ)) (0))))) ∧
    (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
      (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((extNuHash c h).toReal *
        (@ite _ (extQ c x y m ηA ηB ∧
          extZ c x y m h) (Classical.propDecidable _) ((1 : ℝ)) (0))))) ≤
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) := by
  classical
  obtain ⟨hg1, hg2, hqp⟩ := c.hfac x y m hSq.2
  set z1 : ℤ := Int.ceil (Real.logb 2 (c.g₁ x m))
  have hfac_QZ : (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
        (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((extNuHash c h).toReal *
          (if extQ c x y m ηA ηB ∧ extZ c x y m h then (1 : ℝ) else 0)))) =
      ((∑ ηA : c.Ω_ηA, if c.accηA (x, m) ηA = true then (c.ν_ηA ηA).toReal else 0) *
       (∑ ηB : c.Ω_ηB, if c.accηB ((y, m), z1) ηB = true then (c.ν_ηB ηB).toReal else 0)) *
      (∑ h : extHash c, if extZ c x y m h then (extNuHash c h).toReal else 0) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ηA _ => ?_
    conv_rhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ηB _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [extQ_iff]
    simp only [eq_true hg1, eq_true hg2, true_and]
    by_cases hA : c.accηA (x, m) ηA = true <;>
      by_cases hB : c.accηB ((y, m), z1) ηB = true <;>
      by_cases hZ : extZ c x y m h <;>
      simp [z1, eq_true, eq_false, hA, hB, hZ]
    ring
  have hQ_eq : (∑ ηA : c.Ω_ηA, if c.accηA (x, m) ηA = true then (c.ν_ηA ηA).toReal else 0) *
      (∑ ηB : c.Ω_ηB, if c.accηB ((y, m), z1) ηB = true then (c.ν_ηB ηB).toReal else 0) =
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) := by
    rw [c.haccηA_prob (x, m), c.haccηB_prob ((y, m), z1) (c.hB_g1 x y m).1 (c.hB_g1 x y m).2]
    dsimp only
    simp only [eq_true hg1, eq_true hg2, ↓reduceIte]
    have hS_val : |(z1 : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ 3 * c.t := by
      have hKr : 3 * (c.Mval + 20 * I) / I = 3 * c.t := by
        dsimp [SimExtCtx.t_eq, SimExtCtx.Mval_eq]; ring
      rw [← hKr]; exact hSq.1
    have h3t : 3 * (((α' * I + 1) + 20 * I) / I) = 3 * c.t := rfl
    rw [h3t]
    have hle1 : c.g₂ y m * (2 : ℝ) ^ ((z1 : ℝ) - 3 * c.t) ≤ 1 := by
      have hlog : Real.logb 2 (c.g₂ y m) + ((z1 : ℝ) - 3 * c.t) ≤ 0 := by
        linarith [(abs_le.mp hS_val).2]
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      rwa [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hg2,
        Real.rpow_zero] at hpow
    rw [min_eq_right hle1]
    calc
      c.g₁ x m * (2 : ℝ) ^ (-(z1 : ℝ)) * (c.g₂ y m * (2 : ℝ) ^ ((z1 : ℝ) - 3 * c.t)) =
          (c.g₁ x m * c.g₂ y m) * ((2 : ℝ) ^ (-(z1 : ℝ)) * (2 : ℝ) ^ ((z1 : ℝ) - 3 * c.t)) := by
        ring
      _ = ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) := by
        rw [← hqp, ← Real.rpow_add (by norm_num)]
        congr 2; ring
  have hZ_ub : (∑ h : extHash c, if extZ c x y m h then (extNuHash c h).toReal else 0) ≤ 1 := by
    rw [← PMF.sum_toReal (extNuHash c)]
    exact Finset.sum_le_sum fun h _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hZ_lb : 1 - (6 * c.t + 3) * c.ε ≤
      ∑ h : extHash c, if extZ c x y m h then (extNuHash c h).toReal else 0 := by
    have hcompl : (∑ h : extHash c, if extZ c x y m h then (extNuHash c h).toReal else 0) +
        (∑ h : extHash c, if ¬extZ c x y m h then (extNuHash c h).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← PMF.sum_toReal (extNuHash c)]
      exact Finset.sum_congr rfl fun h _ => by
        by_cases hz : extZ c x y m h <;> simp [eq_true, eq_false, hz]
    have hbad : (∑ h : extHash c, if ¬extZ c x y m h then (extNuHash c h).toReal else 0) ≤
        (6 * c.t + 3) * c.ε := by
      have hiff : ∀ h : extHash c, ¬extZ c x y m h ↔
          ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
            z ≠ z1 ∧ evalHash (extH_pos c) h z = evalHash (extH_pos c) h z1 := fun h => by
        simp only [extZ_iff]; push Not; rfl
      have heq_s : (∑ h : extHash c, if ¬extZ c x y m h then (extNuHash c h).toReal else 0) =
          ∑ h : extHash c, if ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
              z ≠ z1 ∧ evalHash (extH_pos c) h z = evalHash (extH_pos c) h z1
            then (extNuHash c h).toReal else 0 :=
        Finset.sum_congr rfl fun h _ => by
          by_cases hz : extZ c x y m h
          · have hn : ¬∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
                z ≠ z1 ∧ evalHash (extH_pos c) h z = evalHash (extH_pos c) h z1 :=
              fun hc => ((hiff h).mpr hc) hz
            simp [eq_true hz, eq_false hn]
          · simp [eq_false hz, eq_true ((hiff h).mp hz)]
      rw [heq_s]
      refine (hashCollision_set_le (extH_pos c) (c.hB_g1 x y m) _ (c.hB_cand x y m)).trans ?_
      have hε0 : 0 < c.ε := extEps_pos c
      have hH_ge : 1 / c.ε ≤ (c.H : ℝ) := by
        dsimp [SimExtCtx.H_eq]; push_cast; linarith [Nat.le_ceil (1 / c.ε)]
      have hinv : 1 / (c.H : ℝ) ≤ c.ε := by
        rw [div_le_iff₀ (by exact_mod_cast extH_pos c)]
        have := mul_le_mul_of_nonneg_right hH_ge hε0.le
        rwa [one_div_mul_cancel hε0.ne', mul_comm] at this
      have hc := candZ_card_le (g₂_val := c.g₂ y m) (extKr_pos c).le
      have hKr : 2 * c.K_ratio + 3 = 6 * c.t + 3 := by dsimp [SimExtCtx.K_ratio_eq]; ring
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by change ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) ≤ 6 * c.t + 3; linarith)
        hinv (by positivity) (by linarith [extT_pos c])
    linarith
  have htot : (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
        (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((extNuHash c h).toReal *
          (@ite _ (extQ c x y m ηA ηB ∧ extZ c x y m h) (Classical.propDecidable _) (1 : ℝ) 0)))) =
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) *
        (∑ h : extHash c, if extZ c x y m h then (extNuHash c h).toReal else 0) :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ =>
        congrArg _ (congrArg _ (congrArg _ (by split_ifs <;> rfl)))).trans
      (hfac_QZ.trans (by rw [hQ_eq]))
  rw [htot]
  have hQ_nn : 0 ≤ ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) := by
    positivity
  exact ⟨mul_le_mul_of_nonneg_left hZ_lb hQ_nn,
    (mul_le_mul_of_nonneg_left hZ_ub hQ_nn).trans_eq (mul_one _)⟩

/-- Round-1 correlated sampling probability bounds (`external-info.tex:37`). -/
theorem extRound1_bounds (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) :
    let i1 : Fin (C + 1) := ⟨1, by omega⟩
    let pR1 := (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
      ∑ r1 : c.pkg1.R,
        @ite _ (c.pkg1.outA (x, m 0) r1 = m i1 ∧
           c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) =
             some (m i1)) (Classical.propDecidable _) ((c.pkg1.ρ r1).toReal) (0)
    pR1 ≤ (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal ∧
    ((x, y, m) ∈ setRExt p (by omega : 0 < C) I c.Mval 20 ∩ p.support →
      (1 - c.ε) * (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal ≤ pR1) := by
  classical
  intro i1 pR1
  have hm1_prod : (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal =
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal * condMsgGivenX p i1 x m := by
    rw [margXYPrefixLE_eq_prod_all c.hp i1 x y m]
    congr 1
    let ei1 : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ i1.val } :=
      ⟨i1, by dsimp [i1]; omega, le_rfl⟩
    have huniq : (Finset.univ : Finset { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ i1.val }) =
        {ei1} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Fin.ext (by have := j.2.1; have := j.2.2; dsimp [ei1, i1] at *; omega))
    rw [huniq, Finset.prod_singleton]
    dsimp [ei1, i1]
  have hsum_outA : (∑ r1 : c.pkg1.R,
        if c.pkg1.outA (x, m 0) r1 = m i1 then (c.pkg1.ρ r1).toReal else 0) =
      (condPMFX p i1 x (prefixLT (extBaseM0 (m 0)) i1) (m i1)).toReal := by
    rw [← c.pkg1.hdist (x, m 0) (m i1), PMF.map_apply_toReal]
    exact Finset.sum_congr rfl fun r1 _ => by
      by_cases h : c.pkg1.outA (x, m 0) r1 = m i1
      · simp [eq_true h, eq_true h.symm]
      · simp [eq_false h, eq_false (Ne.symm h)]
  have hub : pR1 ≤ (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal := by
    by_cases hlt0 : (margXPrefixLT p i1 (x, prefixLT m i1)).toReal = 0
    · have hxy0 : (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal = 0 := by
        have h0_eq := c.hp.margXYPrefixLE_zero_eq x y m
        have hle : (margXYPrefixLE p 0 (x, y, prefixLE m 0)).toReal ≤
            (margXPrefixLT p i1 (x, prefixLT m i1)).toReal := by
          rw [margXYPrefixLE_eq_map, margXPrefixLT_eq_map, PMF.map_apply_toReal,
            PMF.map_apply_toReal]
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            simp only [Prod.mk.injEq] at h1 ⊢
            exact ⟨h1.1, funext fun ⟨j, hj⟩ => congrFun h1.2.2 ⟨j, by dsimp [i1] at hj; omega⟩⟩
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
        exact le_antisymm ((h0_eq.symm.trans_le hle).trans_eq hlt0) (by positivity)
      dsimp only [pR1]; rw [hxy0, zero_mul]; exact ENNReal.toReal_nonneg
    · have hlt_pos : 0 < (margXPrefixLT p i1 (x, prefixLT m i1)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hlt0)
      have hpre_eq : prefixLT (extBaseM0 (M := M) (m 0)) i1 = prefixLT m i1 :=
        (prefixLT_one_eq_extBaseM0 (by omega) m).symm
      have hpmfx : (condPMFX p i1 x (prefixLT (extBaseM0 (m 0)) i1) (m i1)).toReal =
          condMsgGivenX p i1 x m := by
        rw [hpre_eq]; exact condPMFX_apply_toReal p i1 x m hlt_pos
      rw [hm1_prod]; dsimp only [pR1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hpmfx, ← hsum_outA]
      exact Finset.sum_le_sum fun r1 _ => by
        by_cases h1 : c.pkg1.outA (x, m 0) r1 = m i1
        · by_cases h2 : c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1)
          · simp [eq_true h1, eq_true h2]
          · simp [eq_true h1, eq_false h2]
        · simp [eq_false h1]
  refine ⟨hub, fun ⟨hRE, hpm⟩ => ?_⟩
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hpm
  have hlt_x : 0 < (margXPrefixLT p i1 (x, prefixLT m i1)).toReal :=
    lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => (t.1, prefixLT t.2.2 i1)) (x, y, m)))
  have hlt_pre : 0 < (margPrefixLT p i1 (prefixLT m i1)).toReal :=
    lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => prefixLT t.2.2 i1) (x, y, m)))
  have hle_x : 0 < (margXPrefixLE p i1 (x, prefixLE m i1)).toReal :=
    lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => (t.1, prefixLE t.2.2 i1)) (x, y, m)))
  have hcx_pos : 0 < condMsgGivenX p i1 x m := div_pos hle_x hlt_x
  have hpre_eq : prefixLT (extBaseM0 (M := M) (m 0)) i1 = prefixLT m i1 :=
    (prefixLT_one_eq_extBaseM0 (by omega) m).symm
  have hu_eq : (condPMFX p i1 x (prefixLT (extBaseM0 (m 0)) i1) (m i1)).toReal =
      condMsgGivenX p i1 x m := by
    rw [hpre_eq]; exact condPMFX_apply_toReal p i1 x m hlt_x
  have hv_eq : (extCondPMFPrefix1 hC p (m 0) (m i1)).toReal = condMsgGivenPrefix p i1 m :=
    extCondPMFPrefix1_apply_toReal hC p m hlt_pre
  have hm_err := c.pkg1.hmatch (x, m 0) (y, m 0) (m i1)
  rw [hu_eq, hv_eq] at hm_err
  have hmax0 : max 0 (1 - (2 : ℝ) ^ (5 * ((α' * I + 1) + 20 * I)) *
      condMsgGivenPrefix p i1 m / condMsgGivenX p i1 x m) = 0 := by
    refine max_eq_left ?_
    have hRE' : condMsgGivenX p i1 x m ≤
        (2 : ℝ) ^ (5 * ((α' * I + 1) + 20 * I)) * condMsgGivenPrefix p i1 m := hRE
    have hge1 : 1 ≤ (2 : ℝ) ^ (5 * ((α' * I + 1) + 20 * I)) *
        condMsgGivenPrefix p i1 m / condMsgGivenX p i1 x m :=
      (one_le_div hcx_pos).mpr hRE'
    linarith
  rw [hmax0, add_zero] at hm_err
  rw [PMF.toOuterMeasure_apply_toReal] at hm_err
  simp only [Set.mem_ofPred_eq] at hm_err
  have hsplit_r1 : (∑ r1 : c.pkg1.R,
        if c.pkg1.outA (x, m 0) r1 = m i1 ∧
           c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1)
        then (c.pkg1.ρ r1).toReal else 0) +
      (∑ r1 : c.pkg1.R,
        if c.pkg1.outA (x, m 0) r1 = m i1 ∧
           c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠ some (m i1)
        then (c.pkg1.ρ r1).toReal else 0) =
      condMsgGivenX p i1 x m := by
    rw [← Finset.sum_add_distrib, ← hu_eq, ← hsum_outA]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    by_cases h1 : c.pkg1.outA (x, m 0) r1 = m i1
    · by_cases h2 : c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1)
      · simp [eq_true h1, eq_true h2]
      · simp [eq_true h1, eq_false h2]
    · simp [eq_false h1]
  have hlb_sum : (1 - c.ε) * condMsgGivenX p i1 x m ≤
      ∑ r1 : c.pkg1.R,
        if c.pkg1.outA (x, m 0) r1 = m i1 ∧
           c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1)
        then (c.pkg1.ρ r1).toReal else 0 := by
    have hm_err' : (∑ r1 : c.pkg1.R,
        if c.pkg1.outA (x, m 0) r1 = m i1 ∧
           c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠ some (m i1)
        then (c.pkg1.ρ r1).toReal else 0) ≤
        1 / 2 ^ (12 * ((α' * I + 1 + 20 * I) / I) + 20) * condMsgGivenX p i1 x m := by
      convert hm_err
    have hε_eq : c.ε = (1 : ℝ) / 2 ^ (12 * ((α' * I + 1 + 20 * I) / I) + 20) := rfl
    rw [hε_eq, sub_mul, one_mul]; linarith
  rw [hm1_prod]; dsimp only [pR1]
  calc
    (1 - c.ε) * ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal * condMsgGivenX p i1 x m) =
        ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal) *
          ((1 - c.ε) * condMsgGivenX p i1 x m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlb_sum (by positivity)
    _ = _ := congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)

/-! ### Step-3 Markov-chain expectation identity and transition bounds -/

/-- Iterated one-step expectation of reaching `m` from prefix state `st` in `n` Step-3 trials. -/
@[expose] noncomputable def extIterExp (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : ℕ → ExtPrefixState C M → ℝ
  | 0, st => @ite _ (st.1.val = C ∧
    extExtendPrefix st.1 st.2 = m) (Classical.propDecidable _) (1) (0)
  | n + 1, st =>
    ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
      extIterExp c x y m n (extStep3Single c x y tr st)

lemma extStep3LoopSingle_congr (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) :
    ∀ (n : ℕ) (hn : n ≤ c.T_cap) (ω3 ω3' : extStep3Omega c) (st : ExtPrefixState C M),
      (∀ idx : Fin c.T_cap, c.T_cap - n ≤ idx.val → ω3 idx = ω3' idx) →
      extStep3LoopSingle c ω3 x y n hn st = extStep3LoopSingle c ω3' x y n hn st := by
  classical
  intro n; induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro hn ω3 ω3' st hagree
    dsimp only [extStep3LoopSingle_succ]
    rw [hagree ⟨c.T_cap - (n + 1), by omega⟩ (by dsimp; omega)]
    exact ih (by omega) ω3 ω3' _ fun idx hidx => hagree idx (by omega)

theorem sum_extStep3Reached_eq_iterExp (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (m0 : M 0) (m1 : M ⟨1, by omega⟩) :
    (∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal *
      (@ite _ (extStep3Reached c x y m0 m1 ω3 =
        some m) (Classical.propDecidable _) ((1 : ℝ)) (0))) =
    extIterExp c x y m c.T_cap (extInitState (hC := hC) m0 m1) := by
  classical
  have hpi : ∀ ω3 : extStep3Omega c,
      (extNuStep3 c ω3).toReal = ∏ idx : Fin c.T_cap, (extNuTrial c (ω3 idx)).toReal := fun ω3 => by
    simp_rw [extNuStep3_eq]
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  have hind : ∀ (n : ℕ) (hn : n ≤ c.T_cap) (st : ExtPrefixState C M),
      (∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal *
        (let fin := extStep3LoopSingle c ω3 x y n hn st
         if fin.1.val = C ∧ extExtendPrefix fin.1 fin.2 = m then (1 : ℝ) else 0)) =
      extIterExp c x y m n st := by
    intro n; induction n with
    | zero =>
      intro hn st
      dsimp only [extStep3LoopSingle_zero, extIterExp]
      rw [← Finset.sum_mul, PMF.sum_toReal (extNuStep3 c), one_mul]
      split_ifs <;> rfl
    | succ n ih =>
      intro hn st
      let idx0 : Fin c.T_cap := ⟨c.T_cap - (n + 1), by omega⟩
      let G (tr : extTrialOmega c) (ω3 : extStep3Omega c) : ℝ :=
        let fin := extStep3LoopSingle c ω3 x y n (by omega) (extStep3Single c x y tr st)
        if fin.1.val = C ∧ extExtendPrefix fin.1 fin.2 = m then 1 else 0
      have hG_upd : ∀ tr (ω3 : extStep3Omega c) v,
          G tr (Function.update ω3 idx0 v) = G tr ω3 := fun tr ω3 v => by
        dsimp only [G]
        rw [extStep3LoopSingle_congr c x y n (by omega) _ ω3 _ fun idx hidx => by
          have hne : idx ≠ idx0 := fun h => by
            have := congrArg Fin.val h; dsimp [idx0] at this; omega
          exact Function.update_of_ne hne v ω3]
      have hprod_upd : ∀ (ω3 : extStep3Omega c) (v : extTrialOmega c),
          (extNuStep3 c ω3).toReal * (extNuTrial c v).toReal =
          (extNuStep3 c (Function.update ω3 idx0 v)).toReal *
            (extNuTrial c (ω3 idx0)).toReal := fun ω3 v => by
        rw [hpi ω3, hpi (Function.update ω3 idx0 v),
          ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ idx0),
          ← Finset.prod_erase_mul Finset.univ
            (fun i => (extNuTrial c (Function.update ω3 idx0 v i)).toReal)
            (Finset.mem_univ idx0)]
        have her : (∏ i ∈ Finset.univ.erase idx0,
            (extNuTrial c (Function.update ω3 idx0 v i)).toReal) =
            ∏ i ∈ Finset.univ.erase idx0, (extNuTrial c (ω3 i)).toReal :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [her, Function.update_self]; ring
      dsimp only [extStep3LoopSingle_succ, extIterExp]
      change (∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal * G (ω3 idx0) ω3) =
        ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
          extIterExp c x y m n (extStep3Single c x y tr st)
      simp_rw [← ih (by omega)]
      change (∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal * G (ω3 idx0) ω3) =
        ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
          ∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal * G tr ω3
      have hlhs_1 : (∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal * G (ω3 idx0) ω3) =
          ∑ p_wv : extStep3Omega c × extTrialOmega c,
            (extNuStep3 c p_wv.1).toReal * (extNuTrial c p_wv.2).toReal *
              G (p_wv.1 idx0) p_wv.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω3 _ => ?_
        have h1 : ∑ v : extTrialOmega c, (extNuTrial c v).toReal = 1 :=
          PMF.sum_toReal (extNuTrial c)
        calc
          (extNuStep3 c ω3).toReal * G (ω3 idx0) ω3 =
              ((extNuStep3 c ω3).toReal * G (ω3 idx0) ω3) *
                ∑ v : extTrialOmega c, (extNuTrial c v).toReal := by rw [h1, mul_one]
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hrhs_1 : (∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
            ∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal * G tr ω3) =
          ∑ p_wv : extStep3Omega c × extTrialOmega c,
            (extNuStep3 c p_wv.1).toReal * (extNuTrial c p_wv.2).toReal *
              G p_wv.2 p_wv.1 := by
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun tr _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω3 _ => by ring
      rw [hlhs_1, hrhs_1]
      let swp : extStep3Omega c × extTrialOmega c → extStep3Omega c × extTrialOmega c :=
        fun q => (Function.update q.1 idx0 q.2, q.1 idx0)
      have hswp_inv : ∀ q, swp (swp q) = q := fun ⟨ω3, v⟩ => by
        dsimp only [swp]
        refine Prod.ext (funext fun i => ?_) (by simp)
        by_cases hi : i = idx0
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      refine Finset.sum_bij (fun q _ => swp q)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by rw [← hswp_inv a, ← hswp_inv b, h])
        (fun b _ => ⟨swp b, Finset.mem_univ _, hswp_inv b⟩)
        (fun ⟨ω3, v⟩ _ => ?_)
      dsimp only [swp]
      rw [hprod_upd ω3 v, hG_upd (ω3 idx0) ω3 v]
  rw [← hind c.T_cap le_rfl (extInitState (hC := hC) m0 m1)]
  refine Finset.sum_congr rfl fun ω3 _ => congrArg ((extNuStep3 c ω3).toReal * ·) ?_
  rw [extStep3Reached_eq]
  set fin := extStep3LoopSingle c ω3 x y c.T_cap le_rfl (extInitState (hC := hC) m0 m1)
  by_cases hC_eq : fin.1.val = C
  · simp only [hC_eq, ↓reduceIte, true_and, Option.some.injEq]
  · simp only [hC_eq, ↓reduceIte, false_and, reduceCtorEq]

theorem samp_prop_prefixLE_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (st : ExtPrefixState C M) {tr : extTrialOmega c}
    (htr0 : (extNuTrial c tr).toReal ≠ 0) :
    prefixLE (c.samp_prop st tr.1) st.1 = st.2 := by
  have htr_pos : 0 < (extNuTrial c tr).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm htr0)
  have hprop_pos : 0 < (c.ν_prop tr.1).toReal := by
    simp_rw [extNuTrial_eq] at htr_pos
    rw [pmfProd_apply, ENNReal.toReal_mul] at htr_pos
    exact pos_of_mul_pos_left htr_pos ENNReal.toReal_nonneg
  let mtil := c.samp_prop st tr.1
  have hmap_pos : 0 < (extCondTransPMF p st mtil).toReal := by
    rw [← c.hsamp_prop st mtil]
    exact lt_of_lt_of_le hprop_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply c.ν_prop (c.samp_prop st) tr.1))
  by_cases hden : (margPrefixLE p st.1 st.2).toReal = 0
  · rw [extCondTransPMF_of_eq_zero p st hden] at hmap_pos
    have hmem := (pmf_toReal_pos_iff _ _).mp hmap_pos
    rw [PMF.mem_support_pure_iff] at hmem
    change prefixLE mtil st.1 = st.2
    rw [hmem, prefixLE_extExtendPrefix]
  · have hden_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden)
    rw [extCondTransPMF_apply_toReal p st.1 st.2 hden_pos mtil] at hmap_pos
    dsimp only [mtil] at hmap_pos
    by_contra hnc
    simp [eq_false hnc] at hmap_pos

theorem extIterExp_zero_of_disagree (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) :
    ∀ (n : ℕ) (st : ExtPrefixState C M),
      prefixLE m st.1 ≠ st.2 → extIterExp c x y m n st = 0 := by
  classical
  intro n; induction n with
  | zero =>
    intro st hne; dsimp only [extIterExp]
    have hn : ¬(st.1.val = C ∧ extExtendPrefix st.1 st.2 = m) := by
      rintro ⟨_, hm_eq⟩; apply hne
      rw [← hm_eq, prefixLE_extExtendPrefix]
    simp [eq_false hn]
  | succ n ih =>
    intro st hne; dsimp only [extIterExp]
    refine Finset.sum_eq_zero fun tr _ => ?_
    by_cases htr0 : (extNuTrial c tr).toReal = 0
    · rw [htr0, zero_mul]
    · have hmtil_pre := samp_prop_prefixLE_eq c st htr0
      have hne_next : prefixLE m (extStep3Single c x y tr st).1 ≠
          (extStep3Single c x y tr st).2 := by
        by_cases hlt : st.1.val < C
        · set k : Fin (C + 1) :=
            ⟨extFront p β st.1 x y (c.samp_prop st tr.1),
              Nat.lt_succ_of_le (extFront_bounds p β hlt x y (c.samp_prop st tr.1)).2⟩
          set b : Bool :=
            c.acc_ζA (x, ⟨k, st.1, prefixLE (c.samp_prop st tr.1) k⟩) tr.2.1 &&
            c.acc_ζB (y, ⟨k, st.1, prefixLE (c.samp_prop st tr.1) k⟩) tr.2.2
          cases hb : b
          · have hstep : extStep3Single c x y tr st = st := by
              simp_rw [extStep3Single_eq]; rw [dite_eq_left hlt]
              change (if b = true then _ else st) = st; simp [hb]
            rw [hstep]; exact hne
          · have hstep : extStep3Single c x y tr st = ⟨k, prefixLE (c.samp_prop st tr.1) k⟩ := by
              simp_rw [extStep3Single_eq]; rw [dite_eq_left hlt]
              change (if b = true then ⟨k, prefixLE (c.samp_prop st tr.1) k⟩ else st) = _
              simp [hb]
            rw [hstep]; dsimp only
            intro heq
            apply hne
            rw [← hmtil_pre]
            have hle_k : st.1.val ≤ k.val :=
              le_of_lt (extFront_bounds p β hlt x y (c.samp_prop st tr.1)).1
            exact funext fun j => congrFun heq ⟨j.1, le_trans j.2 hle_k⟩
        · have hstep : extStep3Single c x y tr st = st := by
            simp_rw [extStep3Single_eq]; exact dite_eq_right hlt
          rw [hstep]; exact hne
      rw [ih _ hne_next, mul_zero]

/-! ### Unclamped ratios, bad concentration set `extBadConc`, and Step-3 chain bounds -/

/-- Unclamped odd-round acceptance ratio
`(1/2) * ∏_{ℓ < i ≤ k, odd} p(m_i | x m_{<i}) / p(m_i | m_{<i})`. -/
@[expose] noncomputable def extRawA {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (x : X) (ℓ k : Fin (C + 1)) (m' : Transcript M) : ℝ :=
  (1 / 2 : ℝ) * ∏ i ∈ Finset.univ.filter
    (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
    if condMsgGivenPrefix p i m' = 0 then 0 else condMsgGivenX p i x m' / condMsgGivenPrefix p i m'

/-- Unclamped even-round acceptance ratio
`(1/2) * ∏_{ℓ < i ≤ k, even} p(m_i | y m_{<i}) / p(m_i | m_{<i})`. -/
@[expose] noncomputable def extRawB {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (y : Y) (ℓ k : Fin (C + 1)) (m' : Transcript M) : ℝ :=
  (1 / 2 : ℝ) * ∏ i ∈ Finset.univ.filter
    (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
    if condMsgGivenPrefix p i m' = 0 then 0 else condMsgGivenY p i y m' / condMsgGivenPrefix p i m'

lemma extProbAcc_eq_min_raw {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (y : Y) (ℓ k : Fin (C + 1)) (m' : Transcript M) :
    extProbAccA p (x, ⟨k, ℓ, prefixLE m' k⟩) = min 1 (extRawA p x ℓ k m') ∧
    extProbAccB p (y, ⟨k, ℓ, prefixLE m' k⟩) = min 1 (extRawB p y ℓ k m') := by
  have hpre : ∀ (i : Fin (C + 1)), i.val ≤ k.val →
      prefixLE (extExtendPrefix k (prefixLE m' k)) i = prefixLE m' i ∧
      prefixLT (extExtendPrefix k (prefixLE m' k)) i = prefixLT m' i := fun i hik => by
    have h1 := prefixLE_extExtendPrefix k (prefixLE m' k)
    exact ⟨funext fun j => congrFun h1 ⟨j.1, le_trans j.2 hik⟩,
      funext fun j => congrFun h1 ⟨j.1, le_trans (le_of_lt j.2) hik⟩⟩
  refine ⟨?_, ?_⟩
  · dsimp only [extProbAccA_eq, extRawA]; congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hle, hlt⟩ := hpre i (Finset.mem_filter.mp hi).2.2.1
    simp only [condMsgGivenPrefix_eq_div, condMsgGivenX_eq_div, hle, hlt]
    by_cases h0 : (margPrefixLE p i (prefixLE m' i)).toReal /
        (margPrefixLT p i (prefixLT m' i)).toReal = 0 <;> simp [h0]
  · dsimp only [extProbAccB_eq, extRawB]; congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hle, hlt⟩ := hpre i (Finset.mem_filter.mp hi).2.2.1
    simp only [condMsgGivenPrefix_eq_div, condMsgGivenY_eq_div, hle, hlt]
    by_cases h0 : (margPrefixLE p i (prefixLE m' i)).toReal /
        (margPrefixLT p i (prefixLT m' i)).toReal = 0 <;> simp [h0]

omit [Fintype X] [Fintype Y] in
lemma extRaw_mul_eq_ratio [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {ℓ k : Fin (C + 1)} (hℓk : ℓ.val ≤ k.val)
    {x : X} {y : Y} {m' : Transcript M}
    (hxy_pos : 0 < (margXYPrefixLE p ℓ (x, y, prefixLE m' ℓ)).toReal)
    (hm_pos : 0 < (margPrefixLE p k (prefixLE m' k)).toReal) :
    ((margPrefixLE p k (prefixLE m' k)).toReal / (margPrefixLE p ℓ (prefixLE m' ℓ)).toReal) *
      (extRawA p x ℓ k m' * extRawB p y ℓ k m') =
    (1 / 4 : ℝ) * ((margXYPrefixLE p k (x, y, prefixLE m' k)).toReal /
      (margXYPrefixLE p ℓ (x, y, prefixLE m' ℓ)).toReal) := by
  have := fun j => Fintype.ofFinite (M j)
  obtain ⟨htel_m, hcp_pos⟩ := margPrefixLE_telescoping p hℓk m' hm_pos
  have hℓ_m_pos : 0 < (margPrefixLE p ℓ (prefixLE m' ℓ)).toReal := by
    by_contra hle
    have h0 : (margPrefixLE p ℓ (prefixLE m' ℓ)).toReal = 0 :=
      le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    rw [h0, zero_mul] at htel_m; linarith
  have hdiv_m : (margPrefixLE p k (prefixLE m' k)).toReal /
      (margPrefixLE p ℓ (prefixLE m' ℓ)).toReal =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val),
        condMsgGivenPrefix p i m' := by
    rw [← htel_m, mul_div_cancel_left₀ _ hℓ_m_pos.ne']
  rw [hdiv_m, margXYPrefixLE_ratio_eq_prod hp hℓk hxy_pos]
  dsimp only [extRawA, extRawB]
  have hmerge :
      (∏ i ∈ Finset.univ.filter
          (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
        if condMsgGivenPrefix p i m' = 0 then 0
        else condMsgGivenX p i x m' / condMsgGivenPrefix p i m') *
      (∏ i ∈ Finset.univ.filter
          (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
        if condMsgGivenPrefix p i m' = 0 then 0
        else condMsgGivenY p i y m' / condMsgGivenPrefix p i m') =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val),
        ((if i.val % 2 = 1 then condMsgGivenX p i x m' else condMsgGivenY p i y m') /
          condMsgGivenPrefix p i m') := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val))
      (fun i : Fin (C + 1) => i.val % 2 = 1)]
    congr 1
    · rw [Finset.filter_filter]
      refine Finset.prod_congr (by ext i; simp [and_assoc]) fun i hi => ?_
      have hpos_i := hcp_pos i (Finset.mem_filter.mp hi).2.1.2
        (by have := (Finset.mem_filter.mp hi).2.1.1; omega)
      simp [eq_false hpos_i.ne', (Finset.mem_filter.mp hi).2.2]
    · rw [Finset.filter_filter]
      refine Finset.prod_congr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, by omega⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, by omega⟩⟩) fun i hi => ?_
      have hpos_i := hcp_pos i (Finset.mem_filter.mp hi).2.1.2
        (by have := (Finset.mem_filter.mp hi).2.1.1; omega)
      have hno : ¬(i.val % 2 = 1) := (Finset.mem_filter.mp hi).2.2
      simp [eq_false hpos_i.ne', eq_false hno]
  set pA := ∏ i ∈ Finset.univ.filter
      (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
    if condMsgGivenPrefix p i m' = 0 then 0 else condMsgGivenX p i x m' / condMsgGivenPrefix p i m'
  set pB := ∏ i ∈ Finset.univ.filter
      (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
    if condMsgGivenPrefix p i m' = 0 then 0 else condMsgGivenY p i y m' / condMsgGivenPrefix p i m'
  calc
    (∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val),
        condMsgGivenPrefix p i m') *
      ((1 / 2 * pA) * (1 / 2 * pB)) =
      (1 / 4 : ℝ) * ((∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) =>
          ℓ.val < i.val ∧ i.val ≤ k.val), condMsgGivenPrefix p i m') *
        (pA * pB)) := by ring
    _ = (1 / 4 : ℝ) * (∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) =>
          ℓ.val < i.val ∧ i.val ≤ k.val),
        condMsgGivenPrefix p i m' *
          ((if i.val % 2 = 1 then condMsgGivenX p i x m' else condMsgGivenY p i y m') /
            condMsgGivenPrefix p i m')) := by
      rw [hmerge, ← Finset.prod_mul_distrib]
    _ = _ := by
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hpos_i := hcp_pos i (Finset.mem_filter.mp hi).2.2
        (by have := (Finset.mem_filter.mp hi).2.1; omega)
      exact mul_div_cancel₀ _ hpos_i.ne'

/-- Bad Step-3 concentration set `B_bad`: `(x, y, m) ∈ p.support` where at some `1 ≤ ℓ < C`,
`extRawA` or `extRawB` at the frontier `extFront p β ℓ x y m` exceeds `1`. -/
@[expose] def extBadConc {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) : Set (X × Y × Transcript M) :=
  { u | u ∈ p.support ∧ ∃ (ℓ : Fin (C + 1)) (_hℓ1 : 1 ≤ ℓ.val) (hℓC : ℓ.val < C),
      let k : Fin (C + 1) :=
        ⟨extFront p β ℓ u.1 u.2.1 u.2.2,
          Nat.lt_succ_of_le (extFront_bounds p β hℓC u.1 u.2.1 u.2.2).2⟩
      1 < extRawA p u.1 ℓ k u.2.2 ∨ 1 < extRawB p u.2.1 ℓ k u.2.2 }

/-- Prefix-conditioned tail bound at a single `ℓ` (`1 ≤ ℓ < C`):
conditioned on `(x₀, y₀, prefixLE m₀ ℓ)` in `p.support`, the probability under `p` that
`extRawA > 1` or `extRawB > 1` at `extFront p β ℓ` is at most `4 * Real.exp (-1 / (18432 * β))`. -/
theorem extRaw_gt_one_cond_le (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    {ℓ : Fin (C + 1)} (hℓ1 : 1 ≤ ℓ.val) (hℓC : ℓ.val < C)
    {x₀ : X} {y₀ : Y} {m₀ : Transcript M} (hmem₀ : (x₀, y₀, m₀) ∈ p.support) :
    (∑ m' : Transcript M,
      @ite _ (prefixLE m' ℓ = prefixLE m₀ ℓ ∧
        (let k : Fin (C + 1) :=
           ⟨extFront p β ℓ x₀ y₀ m', Nat.lt_succ_of_le (extFront_bounds p β hℓC x₀ y₀ m').2⟩
         1 < extRawA p x₀ ℓ k m' ∨
           1 < extRawB p y₀ ℓ k m')) (Classical.propDecidable _) ((p (x₀, y₀,
             m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal) (0)) ≤
               4 * Real.exp (-1 / (18432 * β)) := by
  classical
  have hβ4 : β ≤ 1 / 4 := by linarith
  have hr : IsFrontier (extFront p β ℓ) := isFrontier_extFront p β hℓ1 hℓC
  have hd_ub : ∀ m', (x₀, y₀, m') ∈ p.support → prefixLE m' ℓ = prefixLE m₀ ℓ →
      ℓ.val ≤ extFront p β ℓ x₀ y₀ m' ∧
        divCost p x₀ y₀ m' (extFront p β ℓ x₀ y₀ m') - divCost p x₀ y₀ m' ℓ.val ≤ 64 * β :=
    fun m' hm' _ => ⟨le_of_lt (extFront_bounds p β hℓC x₀ y₀ m').1,
      (extFront_divCost_bounds c.hp hβ0 hβ4 c.hsm hℓC hm').2.2.1⟩
  have hconc := lemma_divconcentrate_cond_AB c.hp hβ0 hβ4 c.hsm ℓ hℓ1 hr hmem₀
    (by positivity : 0 < 64 * β) (by norm_num : (0 : ℝ) < 1 / 2) hd_ub
  have hexp_eq : -(1 / 2 : ℝ) ^ 2 / (72 * (64 * β)) = -1 / (18432 * β) := by ring
  rw [hexp_eq] at hconc
  calc
    _ ≤ (∑ m' : Transcript M,
          if prefixLE m' ℓ = prefixLE m₀ ℓ ∧
            (1 / 2 : ℝ) ≤ |(∑ i : Fin (C + 1),
                if ℓ.val < i.val ∧ i.val ≤ extFront p β ℓ x₀ y₀ m' ∧ i.val % 2 = 1 then
                  Real.logb 2 (condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m') else 0) -
              (divCostA p x₀ m' (extFront p β ℓ x₀ y₀ m') - divCostA p x₀ m' ℓ.val)|
          then (p (x₀, y₀, m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal
          else 0) +
        (∑ m' : Transcript M,
          if prefixLE m' ℓ = prefixLE m₀ ℓ ∧
            (1 / 2 : ℝ) ≤ |(∑ i : Fin (C + 1),
                if ℓ.val < i.val ∧ i.val ≤ extFront p β ℓ x₀ y₀ m' ∧ i.val % 2 = 0 then
                  Real.logb 2 (condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m') else 0) -
              (divCostB p y₀ m' (extFront p β ℓ x₀ y₀ m') - divCostB p y₀ m' ℓ.val)|
          then (p (x₀, y₀, m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m' _ => ?_
      by_cases hsup : (x₀, y₀, m') ∈ p.support
      · by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
        · set k : Fin (C + 1) :=
            ⟨extFront p β ℓ x₀ y₀ m', Nat.lt_succ_of_le (extFront_bounds p β hℓC x₀ y₀ m').2⟩
          have hd_b := extFront_divCost_bounds c.hp hβ0 hβ4 c.hsm hℓC hsup
          have hp_m' : 0 < (p (x₀, y₀, m')).toReal := (pmf_toReal_pos_iff p _).mpr hsup
          have hm_k_pos : 0 < (margPrefixLE p k (prefixLE m' k)).toReal :=
            lt_of_lt_of_le hp_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
              (PMF.le_map_apply p (fun t => prefixLE t.2.2 k) (x₀, y₀, m')))
          have hcp_pos := (margPrefixLE_telescoping p
            (le_of_lt (extFront_bounds p β hℓC x₀ y₀ m').1) m' hm_k_pos).2
          have hrawA_imp : 1 < extRawA p x₀ ℓ k m' →
              (1 / 2 : ℝ) ≤ |(∑ i : Fin (C + 1),
                  if ℓ.val < i.val ∧ i.val ≤ extFront p β ℓ x₀ y₀ m' ∧ i.val % 2 = 1 then
                    Real.logb 2 (condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m') else 0) -
                (divCostA p x₀ m' (extFront p β ℓ x₀ y₀ m') - divCostA p x₀ m' ℓ.val)| := by
            intro hgt
            dsimp only [extRawA] at hgt
            have hprod_gt : 2 < ∏ i ∈ Finset.univ.filter
                (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
                (condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m') := by
              have h1 : 2 < ∏ i ∈ Finset.univ.filter
                  (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
                  if condMsgGivenPrefix p i m' = 0 then 0
                  else condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m' := by linarith
              refine h1.trans_eq (Finset.prod_congr rfl fun i hi => ?_)
              have hp0 := hcp_pos i (Finset.mem_filter.mp hi).2.2.1
                (by have := (Finset.mem_filter.mp hi).2.1; omega)
              simp [eq_false hp0.ne']
            have hfac_pos : ∀ i ∈ Finset.univ.filter
                (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
                0 < condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m' := fun i hi => by
              have hle_x : 0 < (margXPrefixLE p i (x₀, prefixLE m' i)).toReal :=
                lt_of_lt_of_le hp_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.le_map_apply p (fun t => (t.1, prefixLE t.2.2 i)) (x₀, y₀, m')))
              have hlt_x : 0 < (margXPrefixLT p i (x₀, prefixLT m' i)).toReal :=
                lt_of_lt_of_le hp_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.le_map_apply p (fun t => (t.1, prefixLT t.2.2 i)) (x₀, y₀, m')))
              exact div_pos (div_pos hle_x hlt_x) (hcp_pos i (Finset.mem_filter.mp hi).2.2.1
                (by have := (Finset.mem_filter.mp hi).2.1; omega))
            have hlog_gt : 1 < Real.logb 2 (∏ i ∈ Finset.univ.filter
                (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
                (condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m')) := by
              rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
              exact Real.logb_lt_logb (by norm_num) (by norm_num) hprod_gt
            rw [Real.logb_prod _ _ fun i hi => (hfac_pos i hi).ne', Finset.sum_filter] at hlog_gt
            have hdA_le : divCostA p x₀ m' (extFront p β ℓ x₀ y₀ m') -
                divCostA p x₀ m' ℓ.val ≤ 1 / 2 := by linarith [hd_b.1, hβ1]
            exact (by dsimp [k] at hlog_gt; linarith : (1 / 2 : ℝ) ≤ _).trans (le_abs_self _)
          have hrawB_imp : 1 < extRawB p y₀ ℓ k m' →
              (1 / 2 : ℝ) ≤ |(∑ i : Fin (C + 1),
                  if ℓ.val < i.val ∧ i.val ≤ extFront p β ℓ x₀ y₀ m' ∧ i.val % 2 = 0 then
                    Real.logb 2 (condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m') else 0) -
                (divCostB p y₀ m' (extFront p β ℓ x₀ y₀ m') - divCostB p y₀ m' ℓ.val)| := by
            intro hgt
            dsimp only [extRawB] at hgt
            have hprod_gt : 2 < ∏ i ∈ Finset.univ.filter
                (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
                (condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m') := by
              have h1 : 2 < ∏ i ∈ Finset.univ.filter
                  (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
                  if condMsgGivenPrefix p i m' = 0 then 0
                  else condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m' := by linarith
              refine h1.trans_eq (Finset.prod_congr rfl fun i hi => ?_)
              have hp0 := hcp_pos i (Finset.mem_filter.mp hi).2.2.1
                (by have := (Finset.mem_filter.mp hi).2.1; omega)
              simp [eq_false hp0.ne']
            have hfac_pos : ∀ i ∈ Finset.univ.filter
                (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
                0 < condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m' := fun i hi => by
              have hle_y : 0 < (margYPrefixLE p i (y₀, prefixLE m' i)).toReal :=
                lt_of_lt_of_le hp_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.le_map_apply p (fun t => (t.2.1, prefixLE t.2.2 i)) (x₀, y₀, m')))
              have hlt_y : 0 < (margYPrefixLT p i (y₀, prefixLT m' i)).toReal :=
                lt_of_lt_of_le hp_m' (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.le_map_apply p (fun t => (t.2.1, prefixLT t.2.2 i)) (x₀, y₀, m')))
              exact div_pos (div_pos hle_y hlt_y) (hcp_pos i (Finset.mem_filter.mp hi).2.2.1
                (by have := (Finset.mem_filter.mp hi).2.1; omega))
            have hlog_gt : 1 < Real.logb 2 (∏ i ∈ Finset.univ.filter
                (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
                (condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m')) := by
              rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
              exact Real.logb_lt_logb (by norm_num) (by norm_num) hprod_gt
            rw [Real.logb_prod _ _ fun i hi => (hfac_pos i hi).ne', Finset.sum_filter] at hlog_gt
            have hdB_le : divCostB p y₀ m' (extFront p β ℓ x₀ y₀ m') -
                divCostB p y₀ m' ℓ.val ≤ 1 / 2 := by linarith [hd_b.2.1, hβ1]
            exact (by dsimp [k] at hlog_gt; linarith : (1 / 2 : ℝ) ≤ _).trans (le_abs_self _)
          have hnn : 0 ≤ (p (x₀, y₀, m')).toReal /
              (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal := by positivity
          dsimp only
          by_cases hor : 1 < extRawA p x₀ ℓ k m' ∨ 1 < extRawB p y₀ ℓ k m'
          · simp only [eq_true hpre, eq_true hor, and_self, ↓reduceIte, true_and]
            rcases hor with hA | hB
            · simp only [eq_true (hrawA_imp hA), ↓reduceIte]
              split_ifs <;> linarith
            · simp only [eq_true (hrawB_imp hB), ↓reduceIte]
              split_ifs <;> linarith
          · simp only [eq_true hpre, eq_false hor, and_false, ↓reduceIte]
            split_ifs <;> linarith
        · simp [eq_false hpre]
      · have hp0 : (p (x₀, y₀, m')).toReal = 0 := by
          rw [(p.apply_eq_zero_iff _).mpr hsup, ENNReal.toReal_zero]
        simp [hp0]
    _ ≤ 2 * Real.exp (-1 / (18432 * β)) + 2 * Real.exp (-1 / (18432 * β)) :=
      add_le_add ((Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans_le hconc.1)
        ((Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans_le hconc.2)
    _ = 4 * Real.exp (-1 / (18432 * β)) := by ring

/-- Union bound on `p(extBadConc p β)` (`external-info.tex:134-137`). -/
theorem extBadConc_prob_le (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    (p.toOuterMeasure (extBadConc p β)).toReal ≤
      (C : ℝ) * (4 * Real.exp (-1 / (18432 * β))) := by
  classical
  let δ := 4 * Real.exp (-1 / (18432 * β))
  have hδ_nn : 0 ≤ δ := by positivity
  have hper_ℓ : ∀ (ℓ : Fin (C + 1)), 1 ≤ ℓ.val → (hℓC : ℓ.val < C) →
      (∑ u : X × Y × Transcript M,
        if u ∈ p.support ∧
          (let k : Fin (C + 1) :=
             ⟨extFront p β ℓ u.1 u.2.1 u.2.2,
               Nat.lt_succ_of_le (extFront_bounds p β hℓC u.1 u.2.1 u.2.2).2⟩
           1 < extRawA p u.1 ℓ k u.2.2 ∨ 1 < extRawB p u.2.1 ℓ k u.2.2)
        then (p u).toReal else 0) ≤ δ := fun ℓ hℓ1 hℓC => by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun u : X × Y × Transcript M => (u.1, u.2.1, prefixLE u.2.2 ℓ))
      (fun _ _ => Finset.mem_univ _)]
    calc
      _ ≤ ∑ w : X × Y × PrefixLE M ℓ, (margXYPrefixLE p ℓ w).toReal * δ := by
        refine Finset.sum_le_sum fun ⟨x₀, y₀, pre₀⟩ _ => ?_
        by_cases hex : ∃ m₀ : Transcript M, (x₀, y₀, m₀) ∈ p.support ∧ prefixLE m₀ ℓ = pre₀
        · obtain ⟨m₀, hm₀_sup, rfl⟩ := hex
          have hden_pos : 0 < (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal :=
            lt_of_lt_of_le ((pmf_toReal_pos_iff p _).mpr hm₀_sup)
              (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLE t.2.2 ℓ)) (x₀, y₀, m₀)))
          have hcond := extRaw_gt_one_cond_le c hℓ1 hℓC hm₀_sup
          have hmul := mul_le_mul_of_nonneg_left hcond hden_pos.le
          refine le_trans ?_ hmul
          rw [Finset.mul_sum, Finset.sum_filter]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₀]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₀]
            · refine Finset.sum_le_sum fun m' _ => ?_
              by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
              · have heq_w : (x₀, y₀, prefixLE m' ℓ) = (x₀, y₀, prefixLE m₀ ℓ) := by rw [hpre]
                simp only [eq_true heq_w, eq_true hpre, ↓reduceIte, true_and]
                by_cases hor : (let k : Fin (C + 1) :=
                    ⟨extFront p β ℓ x₀ y₀ m',
                      Nat.lt_succ_of_le (extFront_bounds p β hℓC x₀ y₀ m').2⟩
                  1 < extRawA p x₀ ℓ k m' ∨ 1 < extRawB p y₀ ℓ k m')
                · simp only [eq_true hor, ↓reduceIte]
                  rw [mul_div_cancel₀ _ hden_pos.ne']
                  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
                · simp [eq_false hor]
              · have hne_w : (x₀, y₀, prefixLE m' ℓ) ≠ (x₀, y₀, prefixLE m₀ ℓ) :=
                  fun h => hpre (congrArg (fun z => z.2.2) h)
                simp [eq_false hne_w, eq_false hpre]
            · intro y' _ hy'
              exact Finset.sum_eq_zero fun m' _ => by
                have hne : (x₀, y', prefixLE m' ℓ) ≠ (x₀, y₀, prefixLE m₀ ℓ) :=
                  fun h => hy' (congrArg (fun z => z.2.1) h)
                dsimp only; simp [eq_false hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · intro x' _ hx'
            rw [Fintype.sum_prod_type]
            exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun m' _ => by
              have hne : (x', y', prefixLE m' ℓ) ≠ (x₀, y₀, prefixLE m₀ ℓ) :=
                fun h => hx' (congrArg Prod.fst h)
              dsimp only; simp [eq_false hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · push Not at hex
          have h0 : ∑ u ∈ Finset.univ.filter
              (fun u : X × Y × Transcript M => (u.1, u.2.1, prefixLE u.2.2 ℓ) = (x₀, y₀, pre₀)),
              (if u ∈ p.support ∧
                (let k : Fin (C + 1) :=
                   ⟨extFront p β ℓ u.1 u.2.1 u.2.2,
                     Nat.lt_succ_of_le (extFront_bounds p β hℓC u.1 u.2.1 u.2.2).2⟩
                 1 < extRawA p u.1 ℓ k u.2.2 ∨ 1 < extRawB p u.2.1 ℓ k u.2.2)
               then (p u).toReal else 0) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have hfw := Finset.mem_filter.mp hu
            rcases u with ⟨ux, uy, um⟩
            simp only [Prod.mk.injEq] at hfw
            rcases hfw.2 with ⟨rfl, rfl, hpre⟩
            have hns : (ux, uy, um) ∉ p.support := fun hs => hex um hs hpre
            simp [eq_false hns]
          rw [h0]; positivity
      _ = δ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  rw [PMF.toOuterMeasure_apply_toReal]
  let actL : Finset (Fin (C + 1)) :=
    Finset.univ.filter (fun ℓ : Fin (C + 1) => 1 ≤ ℓ.val ∧ ℓ.val < C)
  calc
    (∑ u : X × Y × Transcript M, if u ∈ extBadConc p β then (p u).toReal else 0) ≤
        ∑ ℓ ∈ actL, ∑ u : X × Y × Transcript M,
          if hℓC : ℓ.val < C then
            if u ∈ p.support ∧
              (let k : Fin (C + 1) :=
                 ⟨extFront p β ℓ u.1 u.2.1 u.2.2,
                   Nat.lt_succ_of_le (extFront_bounds p β hℓC u.1 u.2.1 u.2.2).2⟩
               1 < extRawA p u.1 ℓ k u.2.2 ∨ 1 < extRawB p u.2.1 ℓ k u.2.2)
            then (p u).toReal else 0
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hbad : u ∈ extBadConc p β
      · simp only [eq_true hbad, ↓reduceIte]
        obtain ⟨hsup, ℓ₀, h1, h2, hor⟩ := hbad
        have hmem_act : ℓ₀ ∈ actL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ : Fin (C + 1) =>
          if hℓC : ℓ.val < C then
            if u ∈ p.support ∧
              (let k : Fin (C + 1) :=
                 ⟨extFront p β ℓ u.1 u.2.1 u.2.2,
                   Nat.lt_succ_of_le (extFront_bounds p β hℓC u.1 u.2.1 u.2.2).2⟩
               1 < extRawA p u.1 ℓ k u.2.2 ∨ 1 < extRawB p u.2.1 ℓ k u.2.2)
            then (p u).toReal else 0
          else 0) (fun _ _ => by split_ifs <;> positivity) hmem_act)
        simp only [h2, ↓reduceDIte, eq_true hsup, eq_true hor, and_self, ↓reduceIte, le_rfl]
      · simp only [eq_false hbad, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ ≤ ∑ _ℓ ∈ actL, δ := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hℓ).2
      simp only [h2, ↓reduceDIte]
      exact hper_ℓ ℓ h1 h2
    _ = (actL.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C : ℝ) * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ_nn
      have hcard : actL.card ≤ C := by
        have hsub : actL ⊆ Finset.univ.filter (fun ℓ : Fin (C + 1) => ℓ.val < C) :=
          fun ℓ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
        refine (Finset.card_le_card hsub).trans ?_
        have hbij : (Finset.univ.filter (fun ℓ : Fin (C + 1) => ℓ.val < C)).card = C := by
          conv_rhs => rw [← Finset.card_fin C]
          exact Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin C => z.val) h))
            (fun j _ => ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        omega
      exact Nat.cast_le.mpr hcard

theorem extIterExp_zero (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y) (m : Transcript M)
    (st : ExtPrefixState C M) :
    extIterExp c x y m 0 st =
      @ite _ (st.1.val = C ∧ extExtendPrefix st.1 st.2 = m) (Classical.propDecidable _) 1 0 := rfl

theorem extIterExp_succ (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y) (m : Transcript M)
    (n : ℕ) (st : ExtPrefixState C M) :
    extIterExp c x y m (n + 1) st =
      ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
        extIterExp c x y m n (extStep3Single c x y tr st) := rfl

end WithCtx

theorem extRawA_eq {X Y : Type u} {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (x : X) (ℓ k : Fin (C + 1)) (m' : Transcript M) :
    extRawA p x ℓ k m' = (1 / 2 : ℝ) * ∏ i ∈ Finset.univ.filter
      (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
      if condMsgGivenPrefix p i m' = 0 then 0
      else condMsgGivenX p i x m' / condMsgGivenPrefix p i m' := rfl

theorem extRawB_eq {X Y : Type u} {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (y : Y) (ℓ k : Fin (C + 1)) (m' : Transcript M) :
    extRawB p y ℓ k m' = (1 / 2 : ℝ) * ∏ i ∈ Finset.univ.filter
      (fun i : Fin (C + 1) => ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
      if condMsgGivenPrefix p i m' = 0 then 0
      else condMsgGivenY p i y m' / condMsgGivenPrefix p i m' := rfl

end SimExternalProb

end Papers.arxiv_2312_03076
