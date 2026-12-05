module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.SimExternalProto
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# External Simulation Bad-Event Probability Bound (`external-info.tex`)

Proves the bad-event upper bound `extBad_le`:
`Γ(G ∧ ¬Good) ≤ (6 * t + 4) * ε` (`eq:mext-negative`, `external-info.tex`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalBadEvent

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
  {f : X → Y → Bool} {α' I : ℝ}

/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1_extBad (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.R :=
  c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1_extBad (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.Msg :=
  c.pkg1.instFMsg
/-- `Fintype` instance for `c.Ω_ζA`. -/
local instance instFΩζA_extBad (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζA := c.instFΩζA
/-- `Fintype` instance for `c.Ω_ζB`. -/
local instance instFΩζB_extBad (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζB := c.instFΩζB
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA_extBad (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηA := c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB_extBad (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηB := c.instFΩηB

private lemma extNu_tail_sum (c : SimExtCtx hC p hβ0 hβ1 f α' I) (a : ℝ) :
    (∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal *
      ∑ ηA : c.Ω_ηA, (c.ν_ηA ηA).toReal *
        ∑ ηB : c.Ω_ηB, (c.ν_ηB ηB).toReal *
          ∑ h : extHash c, (extNuHash c h).toReal * a) = a := by
  rw [show (∑ h : extHash c, (extNuHash c h).toReal * a) = a by
    rw [← Finset.sum_mul, PMF.sum_toReal (extNuHash c), one_mul]]
  rw [show (∑ ηB : c.Ω_ηB, (c.ν_ηB ηB).toReal * a) = a by
    rw [← Finset.sum_mul, PMF.sum_toReal c.ν_ηB, one_mul]]
  rw [show (∑ ηA : c.Ω_ηA, (c.ν_ηA ηA).toReal * a) = a by
    rw [← Finset.sum_mul, PMF.sum_toReal c.ν_ηA, one_mul]]
  rw [← Finset.sum_mul, PMF.sum_toReal (extNuStep3 c), one_mul]

private lemma extBad_split_pt (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y)
    (ω : extOmega c) :
    (@ite _ (extG c x y ω ∧ ¬extGood c x y ω) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
      (@ite _ (c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠
            some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
          c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠
            none) (Classical.propDecidable _) (1) (0)) +
      (@ite _ (extG c x y ω ∧
          c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) =
            some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
          ∃ m, extStep3Reached c x y ω.1 (c.pkg1.outA (x, ω.1) ω.2.1) ω.2.2.1 = some m ∧
            ((x, y, m) ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨
              ¬extZ c x y m ω.2.2.2.2.2)) (Classical.propDecidable _) (1) (0)) := by
  classical
  rcases ω with ⟨m0, r1, ω3, ηA, ηB, h⟩
  by_cases hG : extG c x y (m0, r1, ω3, ηA, ηB, h)
  · by_cases hB1 : c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) =
        some (c.pkg1.outA (x, m0) r1)
    · have hG' := hG; simp only [extG_iff] at hG'
      rw [extOutOpt_of_round1_ok c x y m0 r1 ω3 ηA ηB h hB1] at hG'
      cases hreach : extStep3Reached c x y m0 (c.pkg1.outA (x, m0) r1) ω3 with
      | none => rw [hreach] at hG'; simp at hG'
      | some m =>
        rw [hreach] at hG'
        by_cases hSZ : (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20 ∧ extZ c x y m h
        · have hQ : extQ c x y m ηA ηB := by
            dsimp only [extVerifyOpt_eq] at hG'
            by_cases h1 : 0 < c.g₁ x m ∧ c.accηA (x, m) ηA = true
            · simp only [h1, and_self, ↓reduceIte] at hG'
              by_cases h2 : 0 < c.g₂ y m
              · simp only [h2, ↓reduceIte] at hG'
                have hS_val : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) +
                    Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio := by
                  have hKr : c.K_ratio = 3 * (c.Mval + 20 * I) / I := by
                    dsimp [SimExtCtx.K_ratio_eq, SimExtCtx.t_eq, SimExtCtx.Mval_eq]; ring
                  rw [hKr]; exact hSZ.1
                have hcands : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                    evalHash (extH_pos c) h z =
                      evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))) =
                    {Int.ceil (Real.logb 2 (c.g₁ x m))} := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz_c, _, hz_h⟩; by_contra hne; exact hSZ.2 z hz_c hne hz_h
                  · rintro rfl; exact ⟨abs_le_implies_mem_candZ hS_val, hS_val, rfl⟩
                have hcard1 : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                    evalHash (extH_pos c) h z =
                      evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).card = 1 := by
                  rw [hcands, Finset.card_singleton]
                simp only [hcard1, ↓reduceDIte] at hG'
                have hmin : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                    evalHash (extH_pos c) h z =
                      evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).min'
                    (Finset.card_pos.mp (by omega)) = Int.ceil (Real.logb 2 (c.g₁ x m)) := by
                  simp only [hcands, Finset.min'_singleton]
                rw [hmin] at hG'
                have h3 : c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true := by
                  by_contra hc; simp [hc] at hG'
                exact ⟨h1.1, h2, h1.2, h3⟩
              · simp [h2] at hG'
            · simp [h1] at hG'
          have hGd : extGood c x y (m0, r1, ω3, ηA, ηB, h) :=
            ⟨m, hB1, hreach, hSZ.1, hQ, hSZ.2⟩
          simp only [hGd, not_true_eq_false, and_false, ↓reduceIte]; positivity
        · rw [not_and_or] at hSZ
          have hR_true : extG c x y (m0, r1, ω3, ηA, ηB, h) ∧
              c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some (c.pkg1.outA (x, m0) r1) ∧
              ∃ m', some m = some m' ∧
                ((x, y, m') ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨ ¬extZ c x y m' h) :=
            ⟨hG, hB1, m, rfl, hSZ⟩
          dsimp only
          simp only [hR_true, and_self, ↓reduceIte]
          split_ifs <;> linarith
    · have hnone : c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ none := by
        intro hc; simp only [extG_iff, extOutOpt_eq] at hG; rw [hc] at hG; simp at hG
      dsimp only
      simp only [hB1, hnone, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      split_ifs <;> linarith
  · simp only [hG, false_and, ↓reduceIte]; positivity

private lemma extBad_term1 (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : extOmega c, (extNu c ω).toReal *
        (@ite _ (c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠
              some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧
            c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠
              none) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤ c.ε := by
  classical
  have hinner : ∀ x y m0,
      ∑ r1 : c.pkg1.R, (c.pkg1.ρ r1).toReal *
        (if c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠
              some (c.pkg1.outA (x, m0) r1) ∧
            c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ none
         then (1 : ℝ) else 0) ≤ c.ε := fun x y m0 => by
    have hw := c.pkg1.hwrong (x, m0) (y, m0)
    rw [PMF.toOuterMeasure_apply_toReal] at hw
    simp only [Set.mem_ofPred_eq] at hw
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r1 _ => ?_)) hw
    rw [mul_ite, mul_one, mul_zero]; split_ifs <;> rfl
  have hdrop : ∀ x y,
      (∑ ω : extOmega c, (extNu c ω).toReal *
        (if c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠
              some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
            c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠ none
         then (1 : ℝ) else 0)) ≤ c.ε := fun x y => by
    rw [sum_extOmega]; dsimp only
    simp only [extNu_apply, mul_assoc, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun m0 _ => mul_le_mul_of_nonneg_left
      (le_trans (le_of_eq (Finset.sum_congr rfl fun r1 _ => ?_)) (hinner x y m0))
      ENNReal.toReal_nonneg).trans
      (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal (margM0 p), one_mul]))
    congr 1
    convert extNu_tail_sum c _ using 1
    refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
      congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => ?_)))
    congr 1
  exact (Finset.sum_congr rfl fun _ _ => congrArg _
    (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl))).trans_le
    ((Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hdrop xy.1 xy.2)
      ENNReal.toReal_nonneg).trans
      (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal (margXY p), one_mul])))

private lemma extBad_term2 (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : extOmega c, (extNu c ω).toReal *
        (@ite _ (extG c xy.1 xy.2 ω ∧
            c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) =
              some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧
            ∃ m, extStep3Reached c xy.1 xy.2 ω.1 (c.pkg1.outA (xy.1, ω.1) ω.2.1) ω.2.2.1 =
                some m ∧
              ((xy.1, xy.2, m) ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨
                ¬extZ c xy.1 xy.2 m ω.2.2.2.2.2)) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
                  (6 * c.t + 3) * c.ε := by
  classical
  have hε0 : 0 < c.ε := extEps_pos c
  have hH_ge : 1 / c.ε ≤ (c.H : ℝ) := by
    dsimp [SimExtCtx.H_eq]; push_cast; linarith [Nat.le_ceil (1 / c.ε)]
  have hKr_nn : 0 ≤ c.K_ratio := (extKr_pos c).le
  have hpt_h : ∀ x y m0 r1 ω3 ηA ηB,
      (∑ h : extHash c, (extNuHash c h).toReal *
        (if extG c x y (m0, r1, ω3, ηA, ηB, h) ∧
            c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) =
              some (c.pkg1.outA (x, m0) r1) ∧
            ∃ m, extStep3Reached c x y m0 (c.pkg1.outA (x, m0) r1) ω3 = some m ∧
              ((x, y, m) ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨ ¬extZ c x y m h)
         then (1 : ℝ) else 0)) ≤ (6 * c.t + 3) * c.ε := by
    intro x y m0 r1 ω3 ηA ηB
    cases hreach : extStep3Reached c x y m0 (c.pkg1.outA (x, m0) r1) ω3 with
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, and_false, ↓reduceIte, mul_zero,
        Finset.sum_const_zero]
      have := extT_pos c; positivity
    | some m =>
      set z1 := Int.ceil (Real.logb 2 (c.g₁ x m))
      have hsub : ∀ h : extHash c,
          (extG c x y (m0, r1, ω3, ηA, ηB, h) ∧
            c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) =
              some (c.pkg1.outA (x, m0) r1) ∧
            ∃ m', some m = some m' ∧
              ((x, y, m') ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨ ¬extZ c x y m' h)) →
          ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
            z ≠ z1 ∧ evalHash (extH_pos c) h z = evalHash (extH_pos c) h z1 := by
        rintro h ⟨hG, hB1, m', hm', hor⟩
        cases Option.some.inj hm'
        rcases hor with hnS | hnZ
        · simp only [extG_iff] at hG
          rw [extOutOpt_of_round1_ok c x y m0 r1 ω3 ηA ηB h hB1, hreach] at hG
          dsimp only [extVerifyOpt_eq] at hG
          by_cases h1 : 0 < c.g₁ x m ∧ c.accηA (x, m) ηA = true
          · simp only [h1, and_self, ↓reduceIte] at hG
            by_cases h2 : 0 < c.g₂ y m
            · simp only [h2, ↓reduceIte] at hG
              let cands := (candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                evalHash (extH_pos c) h z = evalHash (extH_pos c) h z1
              have hcard1 : cands.card = 1 := by by_contra hc; simp [cands, z1, hc] at hG
              obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hcard1
              have hfilt := Finset.mem_filter.mp (hz0 ▸ Finset.mem_singleton_self z0)
              have hne : z0 ≠ z1 := fun heq => hnS (by
                simp only [mem_setS]
                have hKr : 3 * (c.Mval + 20 * I) / I = c.K_ratio := by
                  dsimp [SimExtCtx.K_ratio_eq, SimExtCtx.t_eq, SimExtCtx.Mval_eq]; ring
                rw [hKr]; rw [heq] at hfilt; exact hfilt.2.1)
              exact ⟨z0, hfilt.1, hne, hfilt.2.2⟩
            · simp [h2] at hG
          · simp [h1] at hG
        · simp only [extZ_iff] at hnZ; push Not at hnZ; exact hnZ
      calc
        _ ≤ ∑ h : extHash c, if ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
              z ≠ z1 ∧ evalHash (extH_pos c) h z = evalHash (extH_pos c) h z1
            then (extNuHash c h).toReal else 0 := by
          refine Finset.sum_le_sum fun h _ => ?_
          split_ifs with h1 h2
          · linarith
          · exact absurd (hsub h h1) h2
          · rw [mul_zero]; exact ENNReal.toReal_nonneg
          · simp
        _ ≤ ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) / (c.H : ℝ) :=
          hashCollision_set_le (extH_pos c) (c.hB_g1 x y m) _ (c.hB_cand x y m)
        _ ≤ (6 * c.t + 3) * c.ε := by
          have hc := candZ_card_le (g₂_val := c.g₂ y m) hKr_nn
          have hinv : 1 / (c.H : ℝ) ≤ c.ε := by
            rw [div_le_iff₀ (by exact_mod_cast extH_pos c)]
            have := mul_le_mul_of_nonneg_right hH_ge hε0.le
            rw [one_div_mul_cancel hε0.ne', mul_comm] at this; exact this
          have hKr : 2 * c.K_ratio + 3 = 6 * c.t + 3 := by dsimp [SimExtCtx.K_ratio_eq]; ring
          calc
            ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) / (c.H : ℝ) =
                ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) * (1 / (c.H : ℝ)) := by ring
            _ ≤ (6 * c.t + 3) * c.ε :=
              mul_le_mul (by linarith) hinv (by positivity) (by linarith [extT_pos c])
  have hdrop : ∀ x y, (∑ ω : extOmega c, (extNu c ω).toReal *
      (if extG c x y ω ∧
          c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) =
            some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
          ∃ m, extStep3Reached c x y ω.1 (c.pkg1.outA (x, ω.1) ω.2.1) ω.2.2.1 = some m ∧
            ((x, y, m) ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨ ¬extZ c x y m ω.2.2.2.2.2)
       then (1 : ℝ) else 0)) ≤ (6 * c.t + 3) * c.ε := fun x y => by
    rw [sum_extOmega]; dsimp only
    simp only [extNu_apply, mul_assoc, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun m0 _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r1 _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ω3 _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ηA _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ηB _ => mul_le_mul_of_nonneg_left
              (hpt_h x y m0 r1 ω3 ηA ηB) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans (le_of_eq ?_)
    simp only [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  exact (Finset.sum_congr rfl fun _ _ => congrArg _
    (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl))).trans_le
    ((Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hdrop xy.1 xy.2)
      ENNReal.toReal_nonneg).trans (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul])))

/-- **Bad-event bound (`eq:mext-negative`, `external-info.tex:90-109`)**:
`E_{x,y,ω}[1_{extG ∧ ¬extGood}] ≤ (6 * c.t + 4) * c.ε`. -/
theorem extBad_le (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : extOmega c, (extNu c ω).toReal *
        (@ite _ (extG c xy.1 xy.2 ω ∧
          ¬extGood c xy.1 xy.2 ω) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
    (6 * c.t + 4) * c.ε := by
  classical
  calc
    _ ≤ (∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : extOmega c, (extNu c ω).toReal *
          (@ite _ (c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠
                some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧
              c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠ none)
            (Classical.propDecidable _) (1 : ℝ) 0)) +
        (∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : extOmega c, (extNu c ω).toReal *
          (@ite _ (extG c xy.1 xy.2 ω ∧
              c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) =
                some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧
              ∃ m, extStep3Reached c xy.1 xy.2 ω.1 (c.pkg1.outA (xy.1, ω.1) ω.2.1) ω.2.2.1 =
                  some m ∧
                ((xy.1, xy.2, m) ∉ setS c.g₁ c.g₂ I c.Mval 20 ∨ ¬extZ c xy.1 xy.2 m ω.2.2.2.2.2))
            (Classical.propDecidable _) (1 : ℝ) 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun xy _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (extBad_split_pt c xy.1 xy.2 ω) ENNReal.toReal_nonneg
    _ ≤ c.ε + (6 * c.t + 3) * c.ε := add_le_add (extBad_term1 c) (extBad_term2 c)
    _ = (6 * c.t + 4) * c.ε := by ring

end SimExternalBadEvent

end Papers.arxiv_2312_03076
