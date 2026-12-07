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
public import Papers.arxiv_2312_03076.SimExternalDefs
public import Papers.arxiv_2312_03076.SimExternalProb
public import Papers.arxiv_2312_03076.SimExternalProto
import Papers.arxiv_2312_03076.ProtocolMarginal
import Papers.arxiv_2312_03076.SendFin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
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
# Step-3 Markov-Chain Completion Bounds (`external-info.tex:123-141, 230-237`)

Proves `extStep3_prob_bounds`: exact upper and lower bounds on the probability that Step 3 of the
Section 7.3 simulation protocol completes at transcript `m` from initial prefix `(m_0, m_1)`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalStep3

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
  {f : X → Y → Bool} {α' I : ℝ}

/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.R :=
  c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.Msg :=
  c.pkg1.instFMsg
/-- `Fintype` instance for `c.Ω_ζA`. -/
local instance instFΩζA_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζA :=
  c.instFΩζA
/-- `Fintype` instance for `c.Ω_ζB`. -/
local instance instFΩζB_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζB :=
  c.instFΩζB
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηA :=
  c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηB :=
  c.instFΩηB
/-- `Fintype` instance for `extStep3Omega c`. -/
noncomputable local instance instFStep3_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    Fintype (extStep3Omega c) := Pi.instFintype
/-- `Fintype` instance for `extHash c`. -/
noncomputable local instance instFHash_s3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    Fintype (extHash c) := Pi.instFintype

private lemma prefixLE_eq_of_state_eq {C : ℕ} {M : Fin (C + 1) → Type}
    {k ℓ' : Fin (C + 1)} {m' m : Transcript M}
    (hst : (⟨k, prefixLE m' k⟩ : ExtPrefixState C M) = ⟨ℓ', prefixLE m ℓ'⟩) :
    prefixLE m' ℓ' = prefixLE m ℓ' := by
  have hk : k = ℓ' := congrArg Sigma.fst hst
  subst hk
  exact eq_of_heq (Sigma.mk.inj_iff.mp hst).2

private lemma state_eq_of_prefixLE_eq {C : ℕ} {M : Fin (C + 1) → Type}
    {k ℓ' : Fin (C + 1)} {m' m : Transcript M}
    (hk : k = ℓ') (hpre : prefixLE m' ℓ' = prefixLE m ℓ') :
    (⟨k, prefixLE m' k⟩ : ExtPrefixState C M) = ⟨ℓ', prefixLE m ℓ'⟩ := by
  subst hk; rw [hpre]

private lemma extRawA_nonneg {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (x : X) (ℓ k : Fin (C + 1)) (m' : Transcript M) :
    0 ≤ extRawA p x ℓ k m' := by
  dsimp [extRawA_eq]
  refine mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => ?_)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private lemma extRawB_nonneg {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (y : Y) (ℓ k : Fin (C + 1)) (m' : Transcript M) :
    0 ≤ extRawB p y ℓ k m' := by
  dsimp [extRawB_eq]
  refine mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => ?_)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private noncomputable abbrev extChainFin (_c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (j : ℕ) : Fin (C + 1) :=
  ⟨extChainPt p β x y m j, Nat.lt_succ_of_le (extChainPt_bounds (by omega) p β x y m j).2⟩

private noncomputable abbrev extChainSt (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (j : ℕ) : ExtPrefixState C M :=
  ⟨extChainFin c x y m j, prefixLE m (extChainFin c x y m j)⟩

private noncomputable def extWStep (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (j : ℕ) : ℝ :=
  if hj : j < extChainLen p β x y m then
    let st := extChainSt c x y m j
    let hlt : st.1.val < C := (extChainLen_spec (by omega) p β x y m).2.2 j hj
    ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
      (@ite _ ((let mtil := c.samp_prop st tr.1
           let k : Fin (C + 1) :=
             ⟨extFront p β st.1 x y mtil, Nat.lt_succ_of_le (extFront_bounds p β hlt x y mtil).2⟩
           (c.acc_ζA (x, ⟨k, st.1, prefixLE mtil k⟩) tr.2.1 &&
            c.acc_ζB (y, ⟨k, st.1, prefixLE mtil k⟩) tr.2.2) =
              true)) (Classical.propDecidable _) (1) (0))
  else 0

private noncomputable def extPStep (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (j : ℕ) : ℝ :=
  if hj : j < extChainLen p β x y m then
    let st := extChainSt c x y m j
    let hlt : st.1.val < C := (extChainLen_spec (by omega) p β x y m).2.2 j hj
    ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
      (@ite _ ((let mtil := c.samp_prop st tr.1
           let k : Fin (C + 1) :=
             ⟨extFront p β st.1 x y mtil, Nat.lt_succ_of_le (extFront_bounds p β hlt x y mtil).2⟩
           (c.acc_ζA (x, ⟨k, st.1, prefixLE mtil k⟩) tr.2.1 &&
            c.acc_ζB (y, ⟨k, st.1, prefixLE mtil k⟩) tr.2.2) = true ∧
           (⟨k, prefixLE mtil k⟩ : ExtPrefixState C M) =
             extChainSt c x y m (j + 1))) (Classical.propDecidable _) (1) (0))
  else 0

private theorem extInitState_eq_chain0 (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) :
    extInitState (hC := hC) (m 0) (m ⟨1, by omega⟩) = extChainSt c x y m 0 := by
  classical
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  have h0_val : extChainPt p β x y m 0 = 1 := by rw [extChainPt_zero]; omega
  have hfin : (⟨1, by omega⟩ : Fin (C + 1)) = extChainFin c x y m 0 := Fin.ext h0_val.symm
  dsimp only [extInitState_eq, extChainSt]
  have hgen : ∀ (k : Fin (C + 1)), (⟨1, by omega⟩ : Fin (C + 1)) = k →
      (⟨⟨1, by omega⟩, prefixLE (Function.update (extBaseM0 (m 0)) ⟨1, by omega⟩ (m i1))
          ⟨1, by omega⟩⟩ : ExtPrefixState C M) = ⟨k, prefixLE m k⟩ := by
    rintro _ rfl
    refine Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hj⟩ => ?_))
    dsimp only [prefixLE_apply]
    by_cases hj1 : j = i1
    · subst hj1; simp [i1]
    · have hj0 : j = 0 := Fin.ext (by
        have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        have hle1 : j.val ≤ 1 := hj
        change j.val = 0
        omega)
      subst hj0; simp [i1, extBaseM0_apply]
  exact hgen (extChainFin c x y m 0) hfin

private theorem extStep3_chain_rec (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) :
    ∀ (n j : ℕ), j ≤ extChainLen p β x y m →
      extIterExp c x y m n (extChainSt c x y m j) =
        step3ChainRec (extChainLen p β x y m) (extPStep c x y m) (extWStep c x y m) n j := by
  classical
  set s := extChainLen p β x y m
  obtain ⟨_, hs_eq, hs_lt⟩ := extChainLen_spec (by omega : 1 ≤ C) p β x y m
  intro n; induction n with
  | zero =>
    intro j hj; dsimp only [extIterExp_zero, extIterExp_succ, step3ChainRec_zero,
      step3ChainRec_succ]
    by_cases hjs : s ≤ j
    · have heq : j = s := le_antisymm hj hjs; subst heq
      have hC_s : (extChainSt c x y m s).1.val = C := hs_eq
      have hext_s : extExtendPrefix (extChainSt c x y m s).1
          (extChainSt c x y m s).2 = m := by
        have hgen : ∀ (k : Fin (C + 1)), k = ⟨C, Nat.lt_succ_self C⟩ →
            extExtendPrefix k (prefixLE m k) = m := by
          rintro _ rfl; exact extExtendPrefix_C m
        exact hgen (extChainFin c x y m s) (Fin.ext hs_eq)
      simp [eq_true hC_s, eq_true hext_s]
    · have hlt_C : (extChainSt c x y m j).1.val < C := hs_lt j (not_le.mp hjs)
      have hne_C : (extChainSt c x y m j).1.val ≠ C := ne_of_lt hlt_C
      simp [eq_false hjs, eq_false hne_C]
  | succ n ih =>
    intro j hj; dsimp only [extIterExp_zero, extIterExp_succ, step3ChainRec_zero,
      step3ChainRec_succ]
    by_cases hjs : s ≤ j
    · have heq : j = s := le_antisymm hj hjs; subst heq
      simp only [eq_true (le_refl s), ↓reduceIte]
      have hC_s : ¬((extChainSt c x y m s).1.val < C) := by
        dsimp [extChainSt, extChainFin]; rw [hs_eq]; omega
      have hstay : ∀ tr, extStep3Single c x y tr (extChainSt c x y m s) =
          extChainSt c x y m s := fun tr => by
        dsimp [extStep3Single_eq]; simp [hC_s]
      simp_rw [hstay, ih s le_rfl]
      have h1 : step3ChainRec s (extPStep c x y m) (extWStep c x y m) n s = 1 := by
        cases n <;> simp [step3ChainRec_zero, step3ChainRec_succ]
      rw [h1]; simp_rw [mul_one]; exact PMF.sum_toReal (extNuTrial c)
    · simp only [eq_false hjs, ↓reduceIte]
      have hlt_s : j < s := not_le.mp hjs
      have hlt_C : (extChainSt c x y m j).1.val < C := hs_lt j hlt_s
      have hℓ1 : 1 ≤ (extChainSt c x y m j).1.val := by
        have hb := (extChainPt_bounds (by omega) p β x y m j).1
        dsimp [extChainSt, extChainFin]; omega
      have hfront := isFrontier_extFront p β hℓ1 hlt_C
      have hj1_val : (extChainFin c x y m (j + 1)).val =
          extFront p β (extChainFin c x y m j) x y m := by
        dsimp [extChainFin, extChainPt_zero, extChainPt_succ]
        simp [show extChainPt p β x y m j < C from hlt_C]
      have h1mW : 1 - extWStep c x y m j = ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
          (if ¬((c.acc_ζA (x, ⟨⟨extFront p β (extChainFin c x y m j) x y
                    (c.samp_prop (extChainSt c x y m j) tr.1),
                    Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                      (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩,
                  extChainFin c x y m j,
                  prefixLE (c.samp_prop (extChainSt c x y m j) tr.1)
                    ⟨extFront p β (extChainFin c x y m j) x y
                      (c.samp_prop (extChainSt c x y m j) tr.1),
                      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                        (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩⟩) tr.2.1 &&
                 c.acc_ζB (y, ⟨⟨extFront p β (extChainFin c x y m j) x y
                    (c.samp_prop (extChainSt c x y m j) tr.1),
                    Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                      (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩,
                  extChainFin c x y m j,
                  prefixLE (c.samp_prop (extChainSt c x y m j) tr.1)
                    ⟨extFront p β (extChainFin c x y m j) x y
                      (c.samp_prop (extChainSt c x y m j) tr.1),
                      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                        (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩⟩) tr.2.2) = true)
           then 1 else 0) := by
        dsimp only [extWStep]
        simp only [show j < extChainLen p β x y m from hlt_s, ↓reduceDIte]
        conv_lhs => arg 1; rw [← PMF.sum_toReal (extNuTrial c)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun tr _ => ?_
        split_ifs <;> ring
      have hP_eq : extPStep c x y m j = ∑ tr : extTrialOmega c, (extNuTrial c tr).toReal *
          (if ((c.acc_ζA (x, ⟨⟨extFront p β (extChainFin c x y m j) x y
                    (c.samp_prop (extChainSt c x y m j) tr.1),
                    Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                      (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩,
                  extChainFin c x y m j,
                  prefixLE (c.samp_prop (extChainSt c x y m j) tr.1)
                    ⟨extFront p β (extChainFin c x y m j) x y
                      (c.samp_prop (extChainSt c x y m j) tr.1),
                      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                        (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩⟩) tr.2.1 &&
                c.acc_ζB (y, ⟨⟨extFront p β (extChainFin c x y m j) x y
                    (c.samp_prop (extChainSt c x y m j) tr.1),
                    Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                      (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩,
                  extChainFin c x y m j,
                  prefixLE (c.samp_prop (extChainSt c x y m j) tr.1)
                    ⟨extFront p β (extChainFin c x y m j) x y
                      (c.samp_prop (extChainSt c x y m j) tr.1),
                      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                        (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩⟩) tr.2.2) = true ∧
               (⟨⟨extFront p β (extChainFin c x y m j) x y
                    (c.samp_prop (extChainSt c x y m j) tr.1),
                    Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                      (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩,
                  prefixLE (c.samp_prop (extChainSt c x y m j) tr.1)
                    ⟨extFront p β (extChainFin c x y m j) x y
                      (c.samp_prop (extChainSt c x y m j) tr.1),
                      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
                        (c.samp_prop (extChainSt c x y m j) tr.1)).2⟩⟩ : ExtPrefixState C M) =
                 extChainSt c x y m (j + 1))
           then 1 else 0) := by
        dsimp only [extPStep]
        simp only [show j < extChainLen p β x y m from hlt_s, ↓reduceDIte]
        exact Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl)
      rw [h1mW, hP_eq, ← ih j hj, ← ih (j + 1) (by omega), Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun tr _ => ?_
      dsimp only [extStep3Single_eq]
      simp only [hlt_C, ↓reduceDIte]
      set mtil := c.samp_prop (extChainSt c x y m j) tr.1
      set k : Fin (C + 1) := ⟨extFront p β (extChainFin c x y m j) x y mtil,
        Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y mtil).2⟩
      let acc : Prop := (c.acc_ζA (x, ⟨k, extChainFin c x y m j, prefixLE mtil k⟩) tr.2.1 &&
          c.acc_ζB (y, ⟨k, extChainFin c x y m j, prefixLE mtil k⟩) tr.2.2) = true
      change (extNuTrial c tr).toReal * extIterExp c x y m n
          (if acc then ⟨k, prefixLE mtil k⟩ else extChainSt c x y m j) =
        ((extNuTrial c tr).toReal * if ¬acc then 1 else 0) *
          extIterExp c x y m n (extChainSt c x y m j) +
        ((extNuTrial c tr).toReal *
          if acc ∧ (⟨k, prefixLE mtil k⟩ : ExtPrefixState C M) = extChainSt c x y m (j + 1)
          then 1 else 0) * extIterExp c x y m n (extChainSt c x y m (j + 1))
      by_cases hacc : acc
      · simp only [eq_true hacc, ↓reduceIte, not_true_eq_false, mul_zero, zero_mul, zero_add,
          true_and]
        by_cases hst : (⟨k, prefixLE mtil k⟩ : ExtPrefixState C M) = extChainSt c x y m (j + 1)
        · rw [hst]; simp
        · simp only [eq_false hst, ↓reduceIte, mul_zero]
          have hdis : prefixLE m k ≠ prefixLE mtil k := by
            intro hpre_eq
            apply hst
            have hk_eq : k.val = (extChainFin c x y m (j + 1)).val := by
              rw [hj1_val]
              exact hfront.2 x y mtil m fun i hi =>
                (congrFun hpre_eq ⟨i, le_trans hi (min_le_left _ _)⟩).symm
            have hk_fin : k = extChainFin c x y m (j + 1) := Fin.ext hk_eq
            exact state_eq_of_prefixLE_eq hk_fin (by rw [← hk_fin]; exact hpre_eq.symm)
          rw [extIterExp_zero_of_disagree c x y m n ⟨k, prefixLE mtil k⟩ hdis, mul_zero, zero_mul]
      · simp only [eq_false hacc, ↓reduceIte, not_false_eq_true, false_and, mul_one, mul_zero,
          zero_mul, add_zero]

private theorem extStep3_PW_eval (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) {j : ℕ} (hj : j < extChainLen p β x y m) :
    let ℓ := extChainFin c x y m j
    let ℓ' := extChainFin c x y m (j + 1)
    let hlt_C : ℓ.val < C := (extChainLen_spec (by omega) p β x y m).2.2 j hj
    extPStep c x y m j =
      (∑ m' : Transcript M, (extCondTransPMF p (extChainSt c x y m j) m').toReal *
      (@ite _ ((⟨⟨extFront p β ℓ x y m', Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩,
            prefixLE m' ⟨extFront p β ℓ x y m',
              Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩⟩ : ExtPrefixState C M) =
          extChainSt c x y m (j +
            1)) (Classical.propDecidable _) (extProbAccA p (x, ⟨ℓ', ℓ, prefixLE m ℓ'⟩) *
            extProbAccB p (y, ⟨ℓ', ℓ, prefixLE m ℓ'⟩)) (0))) ∧
    extWStep c x y m j =
      ∑ m' : Transcript M, (extCondTransPMF p (extChainSt c x y m j) m').toReal *
      (let k : Fin (C + 1) :=
         ⟨extFront p β ℓ x y m', Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩
       extProbAccA p (x, ⟨k, ℓ, prefixLE m' k⟩) *
       extProbAccB p (y, ⟨k, ℓ, prefixLE m' k⟩)) := by
  classical
  intro ℓ ℓ' hlt_C
  have hsum_push : ∀ (F : Transcript M → ℝ),
      (∑ w : Fin c.N_prop, (c.ν_prop w).toReal * F (c.samp_prop (extChainSt c x y m j) w)) =
      ∑ m' : Transcript M, (extCondTransPMF p (extChainSt c x y m j) m').toReal * F m' :=
    fun F => by
      simp_rw [← c.hsamp_prop (extChainSt c x y m j), PMF.map_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (c.samp_prop (extChainSt c x y m j) w)]
      · simp
      · intro m' _ hm'; simp [eq_false hm']
      · intro hc; exact absurd (Finset.mem_univ _) hc
  refine ⟨?_, ?_⟩
  · dsimp only [extPStep]; simp only [hj, ↓reduceDIte]
    simp_rw [extNuTrial_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, pmfProd_apply, ENNReal.toReal_mul]
    rw [← hsum_push]
    refine Finset.sum_congr rfl fun w _ => ?_
    set mtil := c.samp_prop (extChainSt c x y m j) w
    set k : Fin (C + 1) := ⟨extFront p β ℓ x y mtil,
      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y mtil).2⟩
    by_cases hst : (⟨k, prefixLE mtil k⟩ : ExtPrefixState C M) = extChainSt c x y m (j + 1)
    · have hpair_eq : ∀ {s1 s2 : ExtPrefixState C M}, s1 = s2 →
          (⟨s1.1, ℓ, s1.2⟩ : Sigma (fun k => Fin (C + 1) × PrefixLE M k)) = ⟨s2.1, ℓ, s2.2⟩ := by
        rintro s1 _ rfl; rfl
      have harg := hpair_eq hst
      rw [← c.hacc_ζA (x, ⟨ℓ', ℓ, prefixLE m ℓ'⟩),
        ← c.hacc_ζB (y, ⟨ℓ', ℓ, prefixLE m ℓ'⟩)]
      dsimp only [ℓ, mtil, k] at hst harg ⊢
      simp only [eq_true hst, and_true, ↓reduceIte]
      conv_rhs => arg 2; rw [Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ωA _ => ?_
      conv_rhs => arg 2; rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ωB _ => ?_
      rw [harg]
      dsimp only [ℓ, ℓ']
      by_cases hB : c.acc_ζB (y, ⟨extChainFin c x y m (j + 1), extChainFin c x y m j,
          prefixLE m (extChainFin c x y m (j + 1))⟩) ωB = true
      · by_cases hA : c.acc_ζA (x, ⟨extChainFin c x y m (j + 1), extChainFin c x y m j,
            prefixLE m (extChainFin c x y m (j + 1))⟩) ωA = true <;> simp [hA, hB]
      · simp [hB]
    · dsimp only [ℓ, mtil, k] at hst ⊢
      simp only [eq_false hst, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · dsimp only [extWStep]; simp only [hj, ↓reduceDIte]
    simp_rw [extNuTrial_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, pmfProd_apply, ENNReal.toReal_mul]
    rw [← hsum_push]
    refine Finset.sum_congr rfl fun w _ => ?_
    set mtil := c.samp_prop (extChainSt c x y m j) w
    set k : Fin (C + 1) := ⟨extFront p β ℓ x y mtil,
      Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y mtil).2⟩
    rw [← c.hacc_ζA (x, ⟨k, ℓ, prefixLE mtil k⟩),
      ← c.hacc_ζB (y, ⟨k, ℓ, prefixLE mtil k⟩)]
    conv_rhs => arg 2; rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωA _ => ?_
    conv_rhs => arg 2; rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωB _ => ?_
    dsimp only [ℓ, mtil, k]
    by_cases hA : c.acc_ζA (x, ⟨⟨extFront p β (extChainFin c x y m j) x y
        (c.samp_prop (extChainSt c x y m j) w),
        Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
          (c.samp_prop (extChainSt c x y m j) w)).2⟩,
      extChainFin c x y m j, prefixLE (c.samp_prop (extChainSt c x y m j) w) _⟩) ωA = true <;>
      by_cases hB : c.acc_ζB (y, ⟨⟨extFront p β (extChainFin c x y m j) x y
          (c.samp_prop (extChainSt c x y m j) w),
          Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y
            (c.samp_prop (extChainSt c x y m j) w)).2⟩,
        extChainFin c x y m j, prefixLE (c.samp_prop (extChainSt c x y m j) w) _⟩) ωB = true <;>
      simp [hA, hB]

private theorem extStep3_not_supp_zero (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (hnot_supp : (x, y, m) ∉ p.support)
    (hi1_pos : 0 < (margXYPrefixLE p ⟨1, by omega⟩ (x, y, prefixLE m ⟨1, by omega⟩)).toReal) :
    step3ChainRec (extChainLen p β x y m) (extPStep c x y m) (extWStep c x y m) c.T_cap 0 = 0 := by
  classical
  set s := extChainLen p β x y m
  obtain ⟨_, hs_eq, hs_lt⟩ := extChainLen_spec (by omega : 1 ≤ C) p β x y m
  have hpC_zero : (margXYPrefixLE p (extChainFin c x y m s)
      (x, y, prefixLE m (extChainFin c x y m s))).toReal = 0 := by
    have hfin : extChainFin c x y m s = ⟨C, Nat.lt_succ_self C⟩ := Fin.ext hs_eq
    rw [hfin, margXYPrefixLE_eq_map, PMF.map_apply_toReal]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h
    · simp only [Prod.mk.injEq] at h
      rcases u with ⟨ux, uy, um⟩
      rcases h with ⟨rfl, rfl, hpre⟩
      have hm_eq : m = um := funext fun j => congrFun hpre ⟨j, Nat.le_of_lt_succ j.isLt⟩
      subst hm_eq
      rw [(p.apply_eq_zero_iff _).mpr hnot_supp, ENNReal.toReal_zero]
    · rfl
  have h0_pos : 0 < (margXYPrefixLE p (extChainFin c x y m 0)
      (x, y, prefixLE m (extChainFin c x y m 0))).toReal := by
    have hfin : extChainFin c x y m 0 = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [extChainFin, extChainPt_zero, extChainPt_succ]; omega)
    rwa [hfin]
  have hs_pos : 0 < s := by
    by_contra hs0; have hs_z : s = 0 := by omega
    rw [hs_z] at hpC_zero; linarith
  have hex_j : ∃ j < s,
      0 < (margXYPrefixLE p (extChainFin c x y m j)
        (x, y, prefixLE m (extChainFin c x y m j))).toReal ∧
      (margXYPrefixLE p (extChainFin c x y m (j + 1))
        (x, y, prefixLE m (extChainFin c x y m (j + 1)))).toReal = 0 := by
    by_contra hall; push Not at hall
    have hall_pos : ∀ k ≤ s,
        0 < (margXYPrefixLE p (extChainFin c x y m k)
          (x, y, prefixLE m (extChainFin c x y m k))).toReal := by
      intro k; induction k with
      | zero => intro _; exact h0_pos
      | succ k ihk =>
        intro hks
        have hk_pos := ihk (by omega)
        exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hall k (by omega) hk_pos))
    linarith [hall_pos s le_rfl]
  obtain ⟨j0, hj0_lt, hj0_pos, hj0_next0⟩ := hex_j
  have hPj0_zero : extPStep c x y m j0 = 0 := by
    rw [(extStep3_PW_eval c x y m hj0_lt).1]
    set ℓ := extChainFin c x y m j0
    set ℓ' := extChainFin c x y m (j0 + 1)
    have hlt_C : ℓ.val < C := hs_lt j0 hj0_lt
    have hℓ_m_pos : 0 < (margPrefixLE p ℓ (prefixLE m ℓ)).toReal := by
      refine lt_of_lt_of_le hj0_pos ?_
      rw [margXYPrefixLE_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
      exact Finset.sum_le_sum fun u _ => by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2; exact congrArg (fun z => z.2.2) h1
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    refine le_antisymm ?_ (Finset.sum_nonneg fun m' _ => mul_nonneg ENNReal.toReal_nonneg ?_)
    swap
    · split_ifs
      · exact mul_nonneg (extProbAccA_bounds p _).1 (extProbAccB_bounds p _).1
      · exact le_rfl
    by_cases hm'_pos : 0 < (margPrefixLE p ℓ' (prefixLE m ℓ')).toReal
    · calc
        _ ≤ ∑ m' : Transcript M,
              (if prefixLE m' ℓ' = prefixLE m ℓ' then
                ((margM p m').toReal / (margPrefixLE p ℓ (prefixLE m ℓ)).toReal) *
                  (extRawA p x ℓ ℓ' m * extRawB p y ℓ ℓ' m)
               else 0) := by
          refine Finset.sum_le_sum fun m' _ => ?_
          change (extCondTransPMF p ⟨ℓ, prefixLE m ℓ⟩ m').toReal * _ ≤ _
          rw [extCondTransPMF_apply_toReal p ℓ (prefixLE m ℓ) hℓ_m_pos m']
          by_cases hst : (⟨⟨extFront p β ℓ x y m',
              Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩,
              prefixLE m' ⟨extFront p β ℓ x y m',
                Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩⟩ :
                ExtPrefixState C M) = extChainSt c x y m (j0 + 1)
          · have hk_eq : (⟨extFront p β ℓ x y m',
                Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩ : Fin (C + 1)) = ℓ' :=
              congrArg Sigma.fst hst
            have hpre_ℓ' : prefixLE m' ℓ' = prefixLE m ℓ' := prefixLE_eq_of_state_eq hst
            have hℓ_le_ℓ' : ℓ.val ≤ ℓ'.val := by
              have := (extFront_bounds p β hlt_C x y m').1
              have hv := congrArg Fin.val hk_eq; dsimp at hv; omega
            have hpre_ℓ : prefixLE m' ℓ = prefixLE m ℓ :=
              funext fun i => congrFun hpre_ℓ' ⟨i.1, le_trans i.2 hℓ_le_ℓ'⟩
            have hst' := hst; dsimp only [ℓ] at hst'
            simp only [eq_true hpre_ℓ, eq_true hst', eq_true hpre_ℓ', ↓reduceIte]
            obtain ⟨ha_eq, hb_eq⟩ := extProbAcc_eq_min_raw p x y ℓ ℓ' m
            rw [ha_eq, hb_eq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
              (le_min zero_le_one (extRawB_nonneg p y ℓ ℓ' m)) (extRawA_nonneg p x ℓ ℓ' m)
          · have hst' := hst; dsimp only [ℓ] at hst'
            simp only [eq_false hst', ↓reduceIte, mul_zero]
            split_ifs
            · exact mul_nonneg (by positivity)
                (mul_nonneg (extRawA_nonneg p x ℓ ℓ' m) (extRawB_nonneg p y ℓ ℓ' m))
            · exact le_rfl
        _ = ((margPrefixLE p ℓ' (prefixLE m ℓ')).toReal /
              (margPrefixLE p ℓ (prefixLE m ℓ)).toReal) *
            (extRawA p x ℓ ℓ' m * extRawB p y ℓ ℓ' m) := by
          have hsum_cyl : (∑ m' : Transcript M,
              if prefixLE m' ℓ' = prefixLE m ℓ' then (margM p m').toReal else 0) =
              (margPrefixLE p ℓ' (prefixLE m ℓ')).toReal := by
            rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
            simp_rw [margM_apply_toReal, Fintype.sum_prod_type]
            calc
              (∑ m' : Transcript M, if prefixLE m' ℓ' = prefixLE m ℓ' then
                  ∑ a : X, ∑ b : Y, (p (a, b, m')).toReal else 0)
                = ∑ m' : Transcript M, ∑ a : X, ∑ b : Y,
                    if prefixLE m ℓ' = prefixLE m' ℓ' then (p (a, b, m')).toReal else 0 :=
                  Finset.sum_congr rfl fun m' _ => by
                    by_cases h : prefixLE m' ℓ' = prefixLE m ℓ'
                    · simp [eq_true h, eq_true h.symm]
                    · simp [eq_false h, eq_false (Ne.symm h)]
              _ = ∑ a : X, ∑ m' : Transcript M, ∑ b : Y, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [← hsum_cyl, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => by split_ifs <;> ring
        _ = 0 := by
          have hℓ_le_ℓ' : ℓ.val ≤ ℓ'.val := by
            dsimp [ℓ, ℓ', extChainFin, extChainPt_zero, extChainPt_succ]
            simp only [show extChainPt p β x y m j0 < C from hlt_C, ↓reduceDIte]
            exact le_of_lt (extFront_bounds p β hlt_C x y m).1
          rw [extRaw_mul_eq_ratio c.hp hℓ_le_ℓ' hj0_pos hm'_pos, hj0_next0, zero_div, mul_zero]
    · have hm'0 : (margPrefixLE p ℓ' (prefixLE m ℓ')).toReal = 0 :=
        le_antisymm (not_lt.mp hm'_pos) ENNReal.toReal_nonneg
      refine le_of_eq (Finset.sum_eq_zero fun m' _ => ?_)
      change (extCondTransPMF p ⟨ℓ, prefixLE m ℓ⟩ m').toReal * _ = 0
      by_cases hst : (⟨⟨extFront p β ℓ x y m',
          Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩,
          prefixLE m' ⟨extFront p β ℓ x y m',
            Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩⟩ :
            ExtPrefixState C M) = extChainSt c x y m (j0 + 1)
      · have hpre_ℓ' : prefixLE m' ℓ' = prefixLE m ℓ' := prefixLE_eq_of_state_eq hst
        have hm'_zero : (margM p m').toReal = 0 := by
          have hle : (margM p m').toReal ≤ (margPrefixLE p ℓ' (prefixLE m ℓ')).toReal := by
            rw [← hpre_ℓ', margM_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal,
              PMF.map_apply_toReal]
            exact Finset.sum_le_sum fun u _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2; rw [← h1]
              · exact ENNReal.toReal_nonneg
              · exact le_rfl
          exact le_antisymm (hle.trans_eq hm'0) ENNReal.toReal_nonneg
        rw [extCondTransPMF_apply_toReal p ℓ (prefixLE m ℓ) hℓ_m_pos m', hm'_zero,
          zero_div, ite_self, zero_mul]
      · dsimp only [ℓ] at hst; simp [eq_false hst]
  have hrec0 : ∀ n j, j ≤ j0 →
      step3ChainRec s (extPStep c x y m) (extWStep c x y m) n j = 0 := by
    intro n; induction n with
    | zero =>
      intro j hj; dsimp [step3ChainRec_zero, step3ChainRec_succ]
      have : ¬(s ≤ j) := by omega
      simp [eq_false this]
    | succ n ihn =>
      intro j hj; dsimp [step3ChainRec_zero, step3ChainRec_succ]
      have hns : ¬(s ≤ j) := by omega
      simp only [eq_false hns, ↓reduceIte, ihn j hj, mul_zero, zero_add]
      by_cases hjj0 : j = j0
      · subst hjj0; rw [hPj0_zero, zero_mul]
      · rw [ihn (j + 1) (by omega), mul_zero]
  exact hrec0 c.T_cap 0 (Nat.zero_le j0)

private theorem extStep3_change_of_measure (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    {x : X} {y : Y} {m : Transcript M} (hpm : (x, y, m) ∈ p.support)
    {ℓ : Fin (C + 1)} (hℓ1 : 1 ≤ ℓ.val) (hlt_C : ℓ.val < C)
    (Φ : Transcript M → ℝ)
    (hΦ : ∀ m₁ m₂ : Transcript M,
      let k₁ : Fin (C + 1) :=
        ⟨extFront p β ℓ x y m₁, Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m₁).2⟩
      prefixLE m₁ k₁ = prefixLE m₂ k₁ → Φ m₁ = Φ m₂) :
    (∑ m' : Transcript M,
      @ite _ (prefixLE m' ℓ = prefixLE m ℓ) (Classical.propDecidable _) (let k' : Fin (C + 1) :=
          ⟨extFront p β ℓ x y m', Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩
        ((margM p m').toReal / (margPrefixLE p ℓ (prefixLE m ℓ)).toReal) *
          (extRawA p x ℓ k' m' * extRawB p y ℓ k' m') * Φ m') (0)) =
    (1 / 4 : ℝ) * ∑ m'' : Transcript M,
      @ite _ (prefixLE m'' ℓ =
        prefixLE m ℓ) (Classical.propDecidable _) (((p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x,
          y, prefixLE m ℓ)).toReal) * Φ m'') (0) := by
  classical
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hpm
  have hxy_pos : 0 < (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal :=
    lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLE t.2.2 ℓ)) (x, y, m)))
  have hfront := isFrontier_extFront p β hℓ1 hlt_C
  let rk (m' : Transcript M) : Fin (C + 1) :=
    ⟨extFront p β ℓ x y m', Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩
  have hterm_rew : ∀ m' : Transcript M, prefixLE m' ℓ = prefixLE m ℓ →
      ((margM p m').toReal / (margPrefixLE p ℓ (prefixLE m ℓ)).toReal) *
        (extRawA p x ℓ (rk m') m' * extRawB p y ℓ (rk m') m') * Φ m' =
      (1 / 4 : ℝ) * ∑ m'' : Transcript M,
        if prefixLE m'' (rk m') = prefixLE m' (rk m') then
          ((margM p m').toReal / (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal) *
            ((p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) * Φ m''
        else 0 := fun m' hpre' => by
    by_cases hm'_z : (margM p m').toReal = 0
    · simp [hm'_z]
    · have hm'_p : 0 < (margM p m').toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm'_z)
      have hrk_pos : 0 < (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal := by
        refine lt_of_lt_of_le hm'_p ?_
        rw [margM_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
        exact Finset.sum_le_sum fun u _ => by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; rw [← h1]
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
      have hℓ_le_rk : ℓ.val ≤ (rk m').val := le_of_lt (extFront_bounds p β hlt_C x y m').1
      have hxy_m' : (margXYPrefixLE p ℓ (x, y, prefixLE m' ℓ)).toReal =
          (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal := by rw [hpre']
      have hrat := extRaw_mul_eq_ratio c.hp hℓ_le_rk (hxy_m' ▸ hxy_pos) hrk_pos
      rw [hxy_m'] at hrat
      have hsplit_m : (margM p m').toReal / (margPrefixLE p ℓ (prefixLE m ℓ)).toReal =
          ((margM p m').toReal / (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal) *
          ((margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal /
            (margPrefixLE p ℓ (prefixLE m' ℓ)).toReal) := by
        rw [hpre', div_mul_div_cancel₀ hrk_pos.ne']
      rw [hsplit_m, mul_assoc ((margM p m').toReal / _), hrat]
      have hxy_sum : (margXYPrefixLE p (rk m') (x, y, prefixLE m' (rk m'))).toReal =
          ∑ m'' : Transcript M,
            if prefixLE m'' (rk m') = prefixLE m' (rk m') then (p (x, y, m'')).toReal
            else 0 := by
        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
          · refine Finset.sum_congr rfl fun m'' _ => ?_
            by_cases h : prefixLE m'' (rk m') = prefixLE m' (rk m')
            · simp [eq_true h, eq_true h.symm]
            · simp [eq_false h, eq_false (Ne.symm h)]
          · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [eq_false hy'.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro x' _ hx'; rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [eq_false hx'.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [hxy_sum]
      have hpull : ((margM p m').toReal /
            (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal *
          (1 / 4 * ((∑ m'' : Transcript M,
              if prefixLE m'' (rk m') = prefixLE m' (rk m') then (p (x, y, m'')).toReal
              else 0) /
            (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal))) * Φ m' =
          (1 / 4 : ℝ) * ∑ m'' : Transcript M,
            ((margM p m').toReal /
              (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal) *
            ((if prefixLE m'' (rk m') = prefixLE m' (rk m') then (p (x, y, m'')).toReal
              else 0) /
              (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) * Φ m' := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      congr 1; refine Finset.sum_congr rfl fun m'' _ => ?_
      by_cases h : prefixLE m'' (rk m') = prefixLE m' (rk m')
      · simp only [eq_true h, ↓reduceIte]
        rw [hΦ m' m'' h.symm]
      · simp [eq_false h]
  calc
    _ = ∑ m' : Transcript M, (1 / 4 : ℝ) * ∑ m'' : Transcript M,
          if prefixLE m' ℓ = prefixLE m ℓ ∧ prefixLE m'' (rk m') = prefixLE m' (rk m') then
            ((margM p m').toReal / (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal) *
              ((p (x, y, m'')).toReal /
                (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) * Φ m''
          else 0 := by
      refine Finset.sum_congr rfl fun m' _ => ?_
      by_cases hpre' : prefixLE m' ℓ = prefixLE m ℓ
      · simp only [eq_true hpre', ↓reduceIte, true_and]
        exact hterm_rew m' hpre'
      · simp [eq_false hpre']
    _ = (1 / 4 : ℝ) * ∑ m'' : Transcript M, ∑ m' : Transcript M,
          if prefixLE m' ℓ = prefixLE m ℓ ∧ prefixLE m'' (rk m') = prefixLE m' (rk m') then
            ((margM p m').toReal / (margPrefixLE p (rk m') (prefixLE m' (rk m'))).toReal) *
              ((p (x, y, m'')).toReal /
                (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) * Φ m''
          else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      congr 1; refine Finset.sum_congr rfl fun m'' _ => ?_
      by_cases hp_m'' : (p (x, y, m'')).toReal = 0
      · simp [hp_m'']
      · have hp_m''_pos : 0 < (p (x, y, m'')).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp_m'')
        by_cases hpre'' : prefixLE m'' ℓ = prefixLE m ℓ
        · simp only [eq_true hpre'', ↓reduceIte]
          have hiff_rk : ∀ m' : Transcript M,
              (prefixLE m' ℓ = prefixLE m ℓ ∧
                prefixLE m'' (rk m') = prefixLE m' (rk m')) ↔
              prefixLE m' (rk m'') = prefixLE m'' (rk m'') := fun m' => by
            constructor
            · rintro ⟨_, h2⟩
              have hrk_eq : rk m' = rk m'' := Fin.ext (hfront.2 x y m' m'' fun i hi =>
                (congrFun h2 ⟨i, le_trans hi (min_le_left _ _)⟩).symm)
              rw [← hrk_eq]; exact h2.symm
            · intro h2
              have hrk_eq : rk m' = rk m'' := Fin.ext (hfront.2 x y m' m'' fun i hi =>
                congrFun h2 ⟨i, le_trans hi (min_le_right _ _)⟩)
              have hℓ_le : ℓ.val ≤ (rk m'').val :=
                le_of_lt (extFront_bounds p β hlt_C x y m'').1
              exact ⟨by rw [← hpre'']; exact funext fun i =>
                congrFun h2 ⟨i.1, le_trans i.2 hℓ_le⟩,
                by rw [hrk_eq]; exact h2.symm⟩
          have hrk''_pos : 0 < (margPrefixLE p (rk m'') (prefixLE m'' (rk m''))).toReal :=
            lt_of_lt_of_le hp_m''_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
              (PMF.le_map_apply p (fun t => prefixLE t.2.2 (rk m'')) (x, y, m'')))
          have hsum_1 : (∑ m' : Transcript M,
              if prefixLE m' (rk m'') = prefixLE m'' (rk m'') then
                (margM p m').toReal /
                  (margPrefixLE p (rk m'') (prefixLE m'' (rk m''))).toReal
              else 0) = 1 := by
            have hnum : (∑ m' : Transcript M,
                if prefixLE m' (rk m'') = prefixLE m'' (rk m'') then (margM p m').toReal
                else 0) =
                (margPrefixLE p (rk m'') (prefixLE m'' (rk m''))).toReal := by
              rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
              simp_rw [margM_apply_toReal, Fintype.sum_prod_type]
              calc
                (∑ m' : Transcript M,
                    if prefixLE m' (rk m'') = prefixLE m'' (rk m'') then
                      ∑ a : X, ∑ b : Y, (p (a, b, m')).toReal else 0)
                  = ∑ m' : Transcript M, ∑ a : X, ∑ b : Y,
                      if prefixLE m'' (rk m'') = prefixLE m' (rk m'') then
                        (p (a, b, m')).toReal else 0 :=
                    Finset.sum_congr rfl fun m' _ => by
                      by_cases h : prefixLE m' (rk m'') = prefixLE m'' (rk m'')
                      · simp [eq_true h, eq_true h.symm]
                      · simp [eq_false h, eq_false (Ne.symm h)]
                _ = ∑ a : X, ∑ m' : Transcript M, ∑ b : Y, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [← div_self hrk''_pos.ne', ← hnum, Finset.sum_div]
            exact Finset.sum_congr rfl fun m' _ => by split_ifs <;> simp
          calc
            _ = ∑ m' : Transcript M,
                  (if prefixLE m' (rk m'') = prefixLE m'' (rk m'') then
                    (margM p m').toReal /
                      (margPrefixLE p (rk m'') (prefixLE m'' (rk m''))).toReal
                   else 0) *
                  (((p (x, y, m'')).toReal /
                    (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) * Φ m'') := by
              refine Finset.sum_congr rfl fun m' _ => ?_
              by_cases h2 : prefixLE m' (rk m'') = prefixLE m'' (rk m'')
              · have h12 := (hiff_rk m').mpr h2
                have hrk_eq : rk m' = rk m'' := Fin.ext (hfront.2 x y m' m'' fun i hi =>
                  congrFun h2 ⟨i, le_trans hi (min_le_right _ _)⟩)
                have hmp_eq : ∀ {k₁ k₂ : Fin (C + 1)}, k₁ = k₂ →
                    (margPrefixLE p k₁ (prefixLE m' k₁)).toReal =
                    (margPrefixLE p k₂ (prefixLE m' k₂)).toReal := by
                  rintro k₁ _ rfl; rfl
                simp only [eq_true h12, eq_true h2, ↓reduceIte]
                rw [hmp_eq hrk_eq, h2]; ring
              · simp [eq_false (mt (hiff_rk m').mp h2), eq_false h2]
            _ = _ := by rw [← Finset.sum_mul, hsum_1, one_mul]
        · simp only [eq_false hpre'', ↓reduceIte]
          refine Finset.sum_eq_zero fun m' _ => ?_
          have hn : ¬(prefixLE m' ℓ = prefixLE m ℓ ∧
              prefixLE m'' (rk m') = prefixLE m' (rk m')) := by
            rintro ⟨h1, h2⟩; apply hpre''
            have hℓ_le : ℓ.val ≤ (rk m').val :=
              le_of_lt (extFront_bounds p β hlt_C x y m').1
            rw [← h1]; exact funext fun i => congrFun h2 ⟨i.1, le_trans i.2 hℓ_le⟩
          simp [eq_false hn]

private theorem extStep3_step_bounds (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    {x : X} {y : Y} {m : Transcript M} (hpm : (x, y, m) ∈ p.support)
    {j : ℕ} (hj : j < extChainLen p β x y m) :
    let ℓ := extChainFin c x y m j
    let ℓ' := extChainFin c x y m (j + 1)
    let δ := 4 * Real.exp (-1 / (18432 * β))
    0 ≤ extPStep c x y m j ∧
    extPStep c x y m j ≤ extWStep c x y m j ∧
    extPStep c x y m j ≤ (1 / 4 : ℝ) *
      ((margXYPrefixLE p ℓ' (x, y, prefixLE m ℓ')).toReal /
       (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) ∧
    ((x, y, m) ∉ extBadConc p β →
      extPStep c x y m j = (1 / 4 : ℝ) *
        ((margXYPrefixLE p ℓ' (x, y, prefixLE m ℓ')).toReal /
         (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal)) ∧
    (1 / 4 : ℝ) * (1 - δ) ≤ extWStep c x y m j ∧
    extWStep c x y m j ≤ 1 / 4 := by
  classical
  intro ℓ ℓ' δ
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hpm
  have hxy_pos : ∀ k : Fin (C + 1), 0 < (margXYPrefixLE p k (x, y, prefixLE m k)).toReal :=
    fun k => lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLE t.2.2 k)) (x, y, m)))
  have hm_pos : ∀ k : Fin (C + 1), 0 < (margPrefixLE p k (prefixLE m k)).toReal :=
    fun k => lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => prefixLE t.2.2 k) (x, y, m)))
  have hlt_C : ℓ.val < C := (extChainLen_spec (by omega) p β x y m).2.2 j hj
  have hℓ1 : 1 ≤ ℓ.val := by
    have hb := (extChainPt_bounds (by omega) p β x y m j).1; dsimp [ℓ, extChainFin]; omega
  have hfront := isFrontier_extFront p β hℓ1 hlt_C
  have hℓ'_val : ℓ'.val = extFront p β ℓ x y m := by
    dsimp [ℓ', ℓ, extChainFin, extChainPt_zero, extChainPt_succ]
    simp [show extChainPt p β x y m j < C from hlt_C]
  have hℓ_le_ℓ' : ℓ.val ≤ ℓ'.val := by
    rw [hℓ'_val]; exact le_of_lt (extFront_bounds p β hlt_C x y m).1
  obtain ⟨hP_ev, hW_ev⟩ := extStep3_PW_eval c x y m hj
  have hP_nn : 0 ≤ extPStep c x y m j := by
    rw [hP_ev]
    refine Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ?_
    split_ifs
    · exact mul_nonneg (extProbAccA_bounds p _).1 (extProbAccB_bounds p _).1
    · exact le_rfl
  have hPW : extPStep c x y m j ≤ extWStep c x y m j := by
    rw [hP_ev, hW_ev]
    refine Finset.sum_le_sum fun m' _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with hst
    · have hst' : (⟨⟨extFront p β ℓ x y m',
          Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩,
          prefixLE m' ⟨extFront p β ℓ x y m',
            Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩⟩ : ExtPrefixState C M) =
          ⟨ℓ', prefixLE m ℓ'⟩ := hst
      have h1 := congrArg (fun s : ExtPrefixState C M =>
        extProbAccA p (x, ⟨s.1, ℓ, s.2⟩)) hst'.symm
      have h2 := congrArg (fun s : ExtPrefixState C M =>
        extProbAccB p (y, ⟨s.1, ℓ, s.2⟩)) hst'.symm
      dsimp only at h1 h2 ⊢
      rw [h1, h2]
    · exact mul_nonneg (extProbAccA_bounds p _).1 (extProbAccB_bounds p _).1
  have hP_exact : extPStep c x y m j =
      ((margPrefixLE p ℓ' (prefixLE m ℓ')).toReal /
        (margPrefixLE p ℓ (prefixLE m ℓ)).toReal) *
      (min 1 (extRawA p x ℓ ℓ' m) * min 1 (extRawB p y ℓ ℓ' m)) := by
    rw [hP_ev]
    obtain ⟨ha_m, hb_m⟩ := extProbAcc_eq_min_raw p x y ℓ ℓ' m
    rw [ha_m, hb_m]
    have hiff_st : ∀ m' : Transcript M,
        ((⟨⟨extFront p β ℓ x y m', Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩,
            prefixLE m' ⟨extFront p β ℓ x y m',
              Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩⟩ : ExtPrefixState C M) =
          extChainSt c x y m (j + 1)) ↔ prefixLE m' ℓ' = prefixLE m ℓ' := fun m' => by
      constructor
      · intro hst; exact prefixLE_eq_of_state_eq hst
      · intro hpre
        have hk_val : extFront p β ℓ x y m' = ℓ'.val := by
          rw [hℓ'_val]
          exact hfront.2 x y m' m fun i hi =>
            congrFun hpre ⟨i, le_trans hi (by rw [← hℓ'_val]; exact min_le_right _ _)⟩
        exact state_eq_of_prefixLE_eq (Fin.ext hk_val) hpre
    have hsum_cyl : (∑ m' : Transcript M,
        if prefixLE m' ℓ' = prefixLE m ℓ' then (margM p m').toReal else 0) =
        (margPrefixLE p ℓ' (prefixLE m ℓ')).toReal := by
      rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
      simp_rw [margM_apply_toReal, Fintype.sum_prod_type]
      calc
        (∑ m' : Transcript M, if prefixLE m' ℓ' = prefixLE m ℓ' then
            ∑ a : X, ∑ b : Y, (p (a, b, m')).toReal else 0)
          = ∑ m' : Transcript M, ∑ a : X, ∑ b : Y,
              if prefixLE m ℓ' = prefixLE m' ℓ' then (p (a, b, m')).toReal else 0 :=
            Finset.sum_congr rfl fun m' _ => by
              by_cases h : prefixLE m' ℓ' = prefixLE m ℓ'
              · simp [eq_true h, eq_true h.symm]
              · simp [eq_false h, eq_false (Ne.symm h)]
        _ = ∑ a : X, ∑ m' : Transcript M, ∑ b : Y, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [← hsum_cyl, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    change (extCondTransPMF p ⟨ℓ, prefixLE m ℓ⟩ m').toReal * _ = _
    rw [extCondTransPMF_apply_toReal p ℓ (prefixLE m ℓ) (hm_pos ℓ) m']
    by_cases hpre' : prefixLE m' ℓ' = prefixLE m ℓ'
    · have hpre_ℓ : prefixLE m' ℓ = prefixLE m ℓ :=
        funext fun i => congrFun hpre' ⟨i.1, le_trans i.2 hℓ_le_ℓ'⟩
      have hst_eq := (hiff_st m').mpr hpre'
      rw [ite_eq_left hpre_ℓ, ite_eq_left hst_eq, ite_eq_left hpre']
    · have hst_ne := mt (hiff_st m').mp hpre'
      rw [ite_eq_right hst_ne, ite_eq_right hpre', mul_zero, zero_div, zero_mul]
  have hP_ub : extPStep c x y m j ≤ (1 / 4 : ℝ) *
      ((margXYPrefixLE p ℓ' (x, y, prefixLE m ℓ')).toReal /
       (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) := by
    rw [hP_exact, ← extRaw_mul_eq_ratio c.hp hℓ_le_ℓ' (hxy_pos ℓ) (hm_pos ℓ')]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min zero_le_one (extRawB_nonneg p y ℓ ℓ' m)) (extRawA_nonneg p x ℓ ℓ' m)
  have hP_good : (x, y, m) ∉ extBadConc p β →
      extPStep c x y m j = (1 / 4 : ℝ) *
        ((margXYPrefixLE p ℓ' (x, y, prefixLE m ℓ')).toReal /
         (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) := fun hnb => by
    have hleA : extRawA p x ℓ ℓ' m ≤ 1 := by
      by_contra hgt; push Not at hgt; apply hnb
      refine ⟨hpm, ℓ, hℓ1, hlt_C, Or.inl ?_⟩
      have hk_eq : (⟨extFront p β ℓ x y m,
          Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m).2⟩ : Fin (C + 1)) = ℓ' :=
        Fin.ext hℓ'_val.symm
      rwa [hk_eq]
    have hleB : extRawB p y ℓ ℓ' m ≤ 1 := by
      by_contra hgt; push Not at hgt; apply hnb
      refine ⟨hpm, ℓ, hℓ1, hlt_C, Or.inr ?_⟩
      have hk_eq : (⟨extFront p β ℓ x y m,
          Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m).2⟩ : Fin (C + 1)) = ℓ' :=
        Fin.ext hℓ'_val.symm
      rwa [hk_eq]
    rw [hP_exact, min_eq_right hleA, min_eq_right hleB]
    exact extRaw_mul_eq_ratio c.hp hℓ_le_ℓ' (hxy_pos ℓ) (hm_pos ℓ')
  let rk (m' : Transcript M) : Fin (C + 1) :=
    ⟨extFront p β ℓ x y m', Nat.lt_succ_of_le (extFront_bounds p β hlt_C x y m').2⟩
  have hsum_cond1 : (∑ m'' : Transcript M,
      if prefixLE m'' ℓ = prefixLE m ℓ then
        (p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal
      else 0) = 1 := by
    rw [← div_self (hxy_pos ℓ).ne']
    have hnum : (∑ m'' : Transcript M,
        if prefixLE m'' ℓ = prefixLE m ℓ then (p (x, y, m'')).toReal else 0) =
        (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal := by
      rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type,
        Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun m'' _ => ?_
          by_cases h : prefixLE m'' ℓ = prefixLE m ℓ
          · simp [eq_true h, eq_true h.symm]
          · simp [eq_false h, eq_false (Ne.symm h)]
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [eq_false hy'.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro x' _ hx'; rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [eq_false hx'.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [← hnum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hW_ub : extWStep c x y m j ≤ 1 / 4 := by
    rw [hW_ev]
    calc
      _ ≤ ∑ m' : Transcript M,
            if prefixLE m' ℓ = prefixLE m ℓ then
              ((margM p m').toReal / (margPrefixLE p ℓ (prefixLE m ℓ)).toReal) *
                (extRawA p x ℓ (rk m') m' * extRawB p y ℓ (rk m') m') * 1
            else 0 := by
        refine Finset.sum_le_sum fun m' _ => ?_
        change (extCondTransPMF p ⟨ℓ, prefixLE m ℓ⟩ m').toReal * _ ≤ _
        rw [extCondTransPMF_apply_toReal p ℓ (prefixLE m ℓ) (hm_pos ℓ) m']
        by_cases hpre' : prefixLE m' ℓ = prefixLE m ℓ
        · simp only [eq_true hpre', ↓reduceIte, mul_one]
          obtain ⟨ha_eq, hb_eq⟩ := extProbAcc_eq_min_raw p x y ℓ (rk m') m'
          rw [ha_eq, hb_eq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
            (le_min zero_le_one (extRawB_nonneg p y ℓ (rk m') m'))
            (extRawA_nonneg p x ℓ (rk m') m')
        · simp [eq_false hpre']
      _ = 1 / 4 := by
        have hcom := extStep3_change_of_measure c hpm hℓ1 hlt_C (fun _ => 1) (fun _ _ _ => rfl)
        refine (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans (hcom.trans ?_)
        have h1 : (∑ m'' : Transcript M,
            @ite _ (prefixLE m'' ℓ = prefixLE m ℓ) (Classical.propDecidable _)
              (((p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) * 1)
              0) = 1 :=
          (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp).trans hsum_cond1
        rw [h1, mul_one]
  have hW_lb : (1 / 4 : ℝ) * (1 - δ) ≤ extWStep c x y m j := by
    let Φ_ok (m' : Transcript M) : ℝ :=
      if extRawA p x ℓ (rk m') m' ≤ 1 ∧ extRawB p y ℓ (rk m') m' ≤ 1 then 1 else 0
    have hΦ_inv : ∀ m₁ m₂ : Transcript M,
        prefixLE m₁ (rk m₁) = prefixLE m₂ (rk m₁) → Φ_ok m₁ = Φ_ok m₂ := fun m₁ m₂ hpre => by
      have hrk_eq : rk m₁ = rk m₂ := Fin.ext (hfront.2 x y m₁ m₂ fun i hi =>
        congrFun hpre ⟨i, le_trans hi (min_le_left _ _)⟩)
      have hraw_eq : extRawA p x ℓ (rk m₁) m₁ = extRawA p x ℓ (rk m₂) m₂ ∧
          extRawB p y ℓ (rk m₁) m₁ = extRawB p y ℓ (rk m₂) m₂ := by
        have hle_i : ∀ i : Fin (C + 1), i.val ≤ (rk m₁).val →
            prefixLE m₁ i = prefixLE m₂ i ∧ prefixLT m₁ i = prefixLT m₂ i := fun i hi =>
          ⟨funext fun u => congrFun hpre ⟨u.1, le_trans u.2 hi⟩,
           funext fun u => congrFun hpre ⟨u.1, le_trans (le_of_lt u.2) hi⟩⟩
        refine ⟨?_, ?_⟩
        · dsimp only [extRawA_eq]; rw [← hrk_eq]; congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          obtain ⟨h1, h2⟩ := hle_i i (Finset.mem_filter.mp hi).2.2.1
          simp only [condMsgGivenPrefix_eq_div, condMsgGivenX_eq_div, h1, h2]
          by_cases h0 : (margPrefixLE p i (prefixLE m₂ i)).toReal /
              (margPrefixLT p i (prefixLT m₂ i)).toReal = 0 <;> simp [h0]
        · dsimp only [extRawB_eq]; rw [← hrk_eq]; congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          obtain ⟨h1, h2⟩ := hle_i i (Finset.mem_filter.mp hi).2.2.1
          simp only [condMsgGivenPrefix_eq_div, condMsgGivenY_eq_div, h1, h2]
          by_cases h0 : (margPrefixLE p i (prefixLE m₂ i)).toReal /
              (margPrefixLT p i (prefixLT m₂ i)).toReal = 0 <;> simp [h0]
      dsimp only [Φ_ok]; rw [hraw_eq.1, hraw_eq.2]
    have hW_ge_com : (1 / 4 : ℝ) * (∑ m'' : Transcript M,
          if prefixLE m'' ℓ = prefixLE m ℓ then
            ((p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) *
              Φ_ok m''
          else 0) ≤ extWStep c x y m j := by
      have hcom := extStep3_change_of_measure c hpm hℓ1 hlt_C Φ_ok hΦ_inv
      refine (congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans_le
        (hcom.symm.trans_le ?_)
      rw [hW_ev]
      refine Finset.sum_le_sum fun m' _ => ?_
      change _ ≤ (extCondTransPMF p ⟨ℓ, prefixLE m ℓ⟩ m').toReal * _
      rw [extCondTransPMF_apply_toReal p ℓ (prefixLE m ℓ) (hm_pos ℓ) m']
      by_cases hpre' : prefixLE m' ℓ = prefixLE m ℓ
      · simp only [eq_true hpre', ↓reduceIte]
        obtain ⟨ha_eq, hb_eq⟩ := extProbAcc_eq_min_raw p x y ℓ (rk m') m'
        rw [ha_eq, hb_eq]
        dsimp only [Φ_ok]
        by_cases hok : extRawA p x ℓ (rk m') m' ≤ 1 ∧ extRawB p y ℓ (rk m') m' ≤ 1
        · simp only [eq_true hok, ↓reduceIte, mul_one, min_eq_right hok.1, min_eq_right hok.2]
          exact le_rfl
        · simp only [eq_false hok, ↓reduceIte, mul_zero]
          exact mul_nonneg (by positivity)
            (mul_nonneg (le_min zero_le_one (extRawA_nonneg p x ℓ (rk m') m'))
              (le_min zero_le_one (extRawB_nonneg p y ℓ (rk m') m')))
      · simp [eq_false hpre']
    have htail : (∑ m'' : Transcript M,
          if prefixLE m'' ℓ = prefixLE m ℓ ∧
            (1 < extRawA p x ℓ (rk m'') m'' ∨ 1 < extRawB p y ℓ (rk m'') m'')
          then (p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal
          else 0) ≤ δ :=
      (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans_le
        (extRaw_gt_one_cond_le c hℓ1 hlt_C hpm)
    have hpart : (∑ m'' : Transcript M,
          if prefixLE m'' ℓ = prefixLE m ℓ then
            ((p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) *
              Φ_ok m''
          else 0) +
        (∑ m'' : Transcript M,
          if prefixLE m'' ℓ = prefixLE m ℓ ∧
            (1 < extRawA p x ℓ (rk m'') m'' ∨ 1 < extRawB p y ℓ (rk m'') m'')
          then (p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal
          else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← hsum_cond1]
      refine Finset.sum_congr rfl fun m'' _ => ?_
      by_cases hpre'' : prefixLE m'' ℓ = prefixLE m ℓ
      · dsimp only [Φ_ok]
        by_cases hok : extRawA p x ℓ (rk m'') m'' ≤ 1 ∧ extRawB p y ℓ (rk m'') m'' ≤ 1
        · have hn : ¬(1 < extRawA p x ℓ (rk m'') m'' ∨ 1 < extRawB p y ℓ (rk m'') m'') := by
            push Not; exact hok
          simp [eq_true hpre'', eq_true hok, eq_false hn]
        · have hy : 1 < extRawA p x ℓ (rk m'') m'' ∨ 1 < extRawB p y ℓ (rk m'') m'' := by
            rw [not_and_or, not_le, not_le] at hok; exact hok
          simp [eq_true hpre'', eq_false hok, eq_true hy]
      · simp [eq_false hpre'']
    have hge_1mδ : 1 - δ ≤ ∑ m'' : Transcript M,
        if prefixLE m'' ℓ = prefixLE m ℓ then
          ((p (x, y, m'')).toReal / (margXYPrefixLE p ℓ (x, y, prefixLE m ℓ)).toReal) *
            Φ_ok m''
        else 0 := by dsimp [δ] at *; linarith
    exact (mul_le_mul_of_nonneg_left hge_1mδ (by norm_num)).trans hW_ge_com
  exact ⟨hP_nn, hPW, hP_ub, hP_good, hW_lb, hW_ub⟩

/-- Exact Step-3 completion probability bounds on `m` (`external-info.tex:123-141, 230-237`):
1. If `(x, y, m) ∉ p.support` (with `(margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal > 0`),
   the probability of reaching `some m` is `0`.
2. If `(x, y, m) ∈ p.support` and `δ = 4 * Real.exp (-1 / (18432 * β)) ≤ 1 / 2`, then
   `probStep3 ≤ (1 / (1 - δ) ^ s) * (p(x, y, m) / p(x, y, m_{≤ 1}))`, and if additionally
   `(x, y, m) ∉ extBadConc p β`, then
   `((p(x, y, m) / p(x, y, m_{≤ 1})) * (1 - 8 * s / T_cap)) ≤ probStep3`. -/
theorem extStep3_prob_bounds (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (hδ_half : 4 * Real.exp (-1 / (18432 * β)) ≤ 1 / 2)
    (x : X) (y : Y) (m : Transcript M) :
    let i1 : Fin (C + 1) := ⟨1, by omega⟩
    let s := extChainLen p β x y m
    let δ := 4 * Real.exp (-1 / (18432 * β))
    let prob3 := ∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal *
      (@ite _ (extStep3Reached c x y (m 0) (m i1) ω3 =
        some m) (Classical.propDecidable _) ((1 : ℝ)) (0))
    ((x, y, m) ∉ p.support →
      0 < (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal → prob3 = 0) ∧
    ((x, y, m) ∈ p.support →
      prob3 ≤ (1 / (1 - δ) ^ s) *
        ((p (x, y, m)).toReal / (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal) ∧
      ((x, y, m) ∉ extBadConc p β →
        ((p (x, y, m)).toReal / (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal) *
          (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) ≤ prob3)) := by
  classical
  intro i1 s δ prob3
  have hprob3_eq : prob3 = step3ChainRec s (extPStep c x y m) (extWStep c x y m) c.T_cap 0 := by
    dsimp only [prob3]
    rw [sum_extStep3Reached_eq_iterExp c x y m (m 0) (m i1),
      extInitState_eq_chain0 c x y m, extStep3_chain_rec c x y m c.T_cap 0 (Nat.zero_le s)]
  refine ⟨fun hnot_supp hi1_pos => hprob3_eq ▸ extStep3_not_supp_zero c x y m hnot_supp hi1_pos,
    fun hpm => ?_⟩
  rw [hprob3_eq]
  obtain ⟨_, hs_eq, _⟩ := extChainLen_spec (by omega : 1 ≤ C) p β x y m
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hpm
  have hxy_pos : ∀ k : Fin (C + 1), 0 < (margXYPrefixLE p k (x, y, prefixLE m k)).toReal :=
    fun k => lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLE t.2.2 k)) (x, y, m)))
  have hT_ge1 : 1 ≤ c.T_cap := by simp_rw [SimExtCtx.T_cap_eq]; omega
  have hW_ge18 : ∀ j < s, (1 / 8 : ℝ) ≤ extWStep c x y m j := fun j hj => by
    linarith [(extStep3_step_bounds c hpm hj).2.2.2.2.1, hδ_half]
  have hW_le1 : ∀ j < s, extWStep c x y m j ≤ 1 := fun j hj =>
    (extStep3_step_bounds c hpm hj).2.2.2.2.2.trans (by norm_num)
  have hcb := step3_chain_bounds s (extPStep c x y m) (extWStep c x y m)
    (fun j hj => (extStep3_step_bounds c hpm hj).1)
    (fun j hj => (extStep3_step_bounds c hpm hj).2.1)
    hW_ge18 hW_le1 hT_ge1
  have htel_p : (∏ u ∈ Finset.Ico 0 s,
        ((margXYPrefixLE p (extChainFin c x y m (u + 1))
            (x, y, prefixLE m (extChainFin c x y m (u + 1)))).toReal /
         (margXYPrefixLE p (extChainFin c x y m u)
            (x, y, prefixLE m (extChainFin c x y m u))).toReal)) =
      (p (x, y, m)).toReal / (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal := by
    have htel_k : ∀ k : ℕ, (∏ u ∈ Finset.Ico 0 k,
          ((margXYPrefixLE p (extChainFin c x y m (u + 1))
              (x, y, prefixLE m (extChainFin c x y m (u + 1)))).toReal /
           (margXYPrefixLE p (extChainFin c x y m u)
              (x, y, prefixLE m (extChainFin c x y m u))).toReal)) =
        (margXYPrefixLE p (extChainFin c x y m k)
            (x, y, prefixLE m (extChainFin c x y m k))).toReal /
          (margXYPrefixLE p (extChainFin c x y m 0)
            (x, y, prefixLE m (extChainFin c x y m 0))).toReal := by
      intro k; induction k with
      | zero => simp [div_self (hxy_pos (extChainFin c x y m 0)).ne']
      | succ k ihk =>
        rw [Finset.prod_Ico_succ_top (Nat.zero_le k), ihk,
          div_mul_div_cancel₀' (hxy_pos (extChainFin c x y m k)).ne']
    rw [htel_k s]
    have h0_eq : extChainFin c x y m 0 = i1 :=
      Fin.ext (by dsimp [extChainFin, extChainPt_zero, extChainPt_succ, i1]; omega)
    have hs_fin : extChainFin c x y m s = ⟨C, Nat.lt_succ_self C⟩ := Fin.ext hs_eq
    have hpC_eq : (margXYPrefixLE p ⟨C, Nat.lt_succ_self C⟩
        (x, y, prefixLE m ⟨C, Nat.lt_succ_self C⟩)).toReal = (p (x, y, m)).toReal := by
      rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_eq_single (x, y, m)]
      · simp
      · intro u _ hu; split_ifs with h
        · exfalso; apply hu
          simp only [Prod.mk.injEq] at h
          rcases u with ⟨ux, uy, um⟩; rcases h with ⟨rfl, rfl, hpre⟩
          have hm_eq : m = um := funext fun j => congrFun hpre ⟨j, Nat.le_of_lt_succ j.isLt⟩
          rw [hm_eq]
        · rfl
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [h0_eq, hs_fin, hpC_eq]
  have h1mδ_pos : 0 < 1 - δ := by dsimp [δ] at *; linarith
  refine ⟨?_, fun hnb => ?_⟩
  · refine hcb.2.trans ?_
    calc
      (∏ u ∈ Finset.Ico 0 s, extPStep c x y m u / extWStep c x y m u) ≤
          ∏ u ∈ Finset.Ico 0 s,
            ((1 / (1 - δ)) *
              ((margXYPrefixLE p (extChainFin c x y m (u + 1))
                  (x, y, prefixLE m (extChainFin c x y m (u + 1)))).toReal /
               (margXYPrefixLE p (extChainFin c x y m u)
                  (x, y, prefixLE m (extChainFin c x y m u))).toReal)) := by
        refine Finset.prod_le_prod₀ (fun u hu => div_nonneg
            (extStep3_step_bounds c hpm (Finset.mem_Ico.mp hu).2).1
            (by linarith [hW_ge18 u (Finset.mem_Ico.mp hu).2]))
          fun u hu => ?_
        have hus := (Finset.mem_Ico.mp hu).2
        have hb := extStep3_step_bounds c hpm hus
        calc
          extPStep c x y m u / extWStep c x y m u ≤
              ((1 / 4 : ℝ) *
                ((margXYPrefixLE p (extChainFin c x y m (u + 1))
                    (x, y, prefixLE m (extChainFin c x y m (u + 1)))).toReal /
                 (margXYPrefixLE p (extChainFin c x y m u)
                    (x, y, prefixLE m (extChainFin c x y m u))).toReal)) /
              ((1 / 4 : ℝ) * (1 - δ)) :=
            div_le_div₀ (by positivity) hb.2.2.1 (by positivity) hb.2.2.2.2.1
          _ = _ := by field_simp [h1mδ_pos.ne']
      _ = (1 / (1 - δ) ^ s) *
          ((p (x, y, m)).toReal / (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, Nat.sub_zero, one_div_pow,
          htel_p]
  · have hrec_nn : ∀ n j,
        0 ≤ step3ChainRec s (extPStep c x y m) (extWStep c x y m) n j := by
      intro n; induction n with
      | zero => intro j; dsimp [step3ChainRec_zero, step3ChainRec_succ]; split_ifs <;> norm_num
      | succ n ihn =>
        intro j; dsimp [step3ChainRec_zero, step3ChainRec_succ]; split_ifs with h
        · norm_num
        · have hlt : j < s := not_le.mp h
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hW_le1 j hlt)) (ihn j))
            (mul_nonneg (extStep3_step_bounds c hpm hlt).1 (ihn (j + 1)))
    have hflim_ge : ((p (x, y, m)).toReal / (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal) ≤
        ∏ u ∈ Finset.Ico 0 s, extPStep c x y m u / extWStep c x y m u := by
      rw [← htel_p]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
      have hus := (Finset.mem_Ico.mp hu).2
      have hb := extStep3_step_bounds c hpm hus
      rw [hb.2.2.2.1 hnb]
      calc
        ((margXYPrefixLE p (extChainFin c x y m (u + 1))
            (x, y, prefixLE m (extChainFin c x y m (u + 1)))).toReal /
          (margXYPrefixLE p (extChainFin c x y m u)
            (x, y, prefixLE m (extChainFin c x y m u))).toReal) =
          ((1 / 4 : ℝ) *
            ((margXYPrefixLE p (extChainFin c x y m (u + 1))
                (x, y, prefixLE m (extChainFin c x y m (u + 1)))).toReal /
             (margXYPrefixLE p (extChainFin c x y m u)
                (x, y, prefixLE m (extChainFin c x y m u))).toReal)) / (1 / 4 : ℝ) := by
          ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
          (by linarith [hW_ge18 u hus]) hb.2.2.2.2.2
    by_cases h18_nn : 0 ≤ 1 - 8 * (s : ℝ) / (c.T_cap : ℝ)
    · exact (mul_le_mul_of_nonneg_right hflim_ge h18_nn).trans hcb.1
    · push Not at h18_nn
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h18_nn.le).trans
        (hrec_nn c.T_cap 0)

end SimExternalStep3

end Papers.arxiv_2312_03076
