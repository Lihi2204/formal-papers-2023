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

public import Papers.arxiv_2312_03076.SimGeneralProto
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.FirstDiff
import Papers.arxiv_2312_03076.PinskerBound
import Papers.arxiv_2312_03076.ProtocolMarginal
import Papers.arxiv_2312_03076.SimBravermanDefs
import Papers.arxiv_2312_03076.SimGeneralDefs
import Papers.arxiv_2312_03076.SimReject
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Simulation Event-Probability Bounds (`sim-2.tex`)

Establishes the exact transcript law `s2TrueM_dist`, the rejection/hash conditional bounds
`s2QZ_bounds`, the Markov + stopping-time + Pinsker mistake-tail bound `s2BadMistakes_sum_le`,
and the per-transcript event-`E` lower bound `s2E_prob_aux` on `Sim2Ctx`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimGeneralProb

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

/-- `Fintype` instance for `c.Ω_ρ i`. -/
local instance instFΩρ_prob (c : Sim2Ctx hC hM p f α I) (i : Fin (C - 1)) :
    Fintype (c.Ω_ρ i) := c.instFΩρ i
/-- `Fintype` instance for `c.Ω_τ`. -/
local instance instFΩτ_prob (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_τ := c.instFΩτ
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA_prob (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηA := c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB_prob (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηB := c.instFΩηB
/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1_prob (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.R := c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1_prob (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.Msg :=
  c.pkg1.instFMsg
/-- `Fintype` instance for `s2Rho c`. -/
noncomputable local instance instFS2Rho_prob (c : Sim2Ctx hC hM p f α I) :
    Fintype (s2Rho c) := Pi.instFintype
/-- `Fintype` instance for `s2Tau c`. -/
noncomputable local instance instFS2Tau_prob (c : Sim2Ctx hC hM p f α I) :
    Fintype (s2Tau c) := Pi.instFintype
/-- `Nonempty` instance for `c.Ω_ηA`. -/
local instance instNeΩηA_prob (c : Sim2Ctx hC hM p f α I) : Nonempty c.Ω_ηA := by
  obtain ⟨a, _⟩ := c.ν_ηA.support_nonempty; exact ⟨a⟩
/-- `Nonempty` instance for `c.Ω_ηB`. -/
local instance instNeΩηB_prob (c : Sim2Ctx hC hM p f α I) : Nonempty c.Ω_ηB := by
  obtain ⟨b, _⟩ := c.ν_ηB.support_nonempty; exact ⟨b⟩

theorem s2Ctx_supp (c : Sim2Ctx hC hM p f α I) : c.q.support ⊆ p.support :=
  fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm ((marginalInfoDist_le_iff.mp c.hq_ub) x y m h).1))

theorem s2TrueM_dist (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (m : Transcript M) :
    (margXY p (x, y)).toReal *
      (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
        @ite _ (s2TrueM c x y m0 r1 ρ =
          m) (Classical.propDecidable _)
            ((margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)) (0)) =
              (p (x, y, m)).toReal := by
  classical
  by_cases hxy : (margXY p (x, y)).toReal = 0
  · rw [hxy, zero_mul]
    have hle : (p (x, y, m)).toReal ≤ (margXY p (x, y)).toReal := by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      simpa [margXY_eq_map] using PMF.le_map_apply p (fun u => (u.1, u.2.1)) (x, y, m)
    exact (le_antisymm (hle.trans hxy.le) ENNReal.toReal_nonneg).symm
  · have hxy_pos : 0 < (margXY p (x, y)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxy)
    have houtA1 : ∀ x0 m0 v,
        (∑ r1 : c.pkg1.R, if c.pkg1.outA (x0, m0) r1 = v then (c.pkg1.ρ r1).toReal else 0) =
        (condPMFX p ⟨1, by omega⟩ x0
          (prefixLT (sim2TransOfBits hC hM m0 v (fun _ => false)) ⟨1, by omega⟩) v).toReal := by
      intro x0 m0 v
      have hpre : prefixLT (sim2TransOfBits hC hM m0 v (fun _ => false)) ⟨1, by omega⟩ =
          prefixLT (sim2TransOfBits hC hM m0 (Classical.arbitrary _) (fun _ => false))
            ⟨1, by omega⟩ := by
        funext ⟨j, hj⟩; have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0; rfl
      rw [hpre, ← c.pkg1.hdist (x0, m0) v, PMF.map_apply_toReal]
      exact Finset.sum_congr rfl fun r1 _ => by
        by_cases h : c.pkg1.outA (x0, m0) r1 = v
        · simp [h]
        · have h' : v ≠ c.pkg1.outA (x0, m0) r1 := Ne.symm h; simp [h, h']
    exact sim2TrueM_dist hC hM c.hp c.pkg1.ρ c.pkg1.outA houtA1
      c.ν_ρ c.acc_ρ
      (fun i u => (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans (c.hacc_ρ i u))
      x y m hxy_pos

private theorem s2Q_exact (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (m0 : M 0) (r1 : c.pkg1.R) (ρ : s2Rho c) (ωτ : s2Tau c) (h : s2Hash c)
    (hSq : (x, y, s2TrueM c x y m0 r1 ρ) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support) :
    (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal *
        (@ite _ (s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB,
          h)) (Classical.propDecidable _) ((1 : ℝ)) (0)))) =
      ((c.q (x, y, s2TrueM c x y m0 r1 ρ)).toReal /
        (p (x, y, s2TrueM c x y m0 r1 ρ)).toReal) * (2 : ℝ) ^ (-3 * c.t) := by
  classical
  set m := s2TrueM c x y m0 r1 ρ
  obtain ⟨hg1, hg2, hqp⟩ := c.hfac x y m hSq.2
  have hS : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ 3 * c.t := by
    have hKr : 3 * (c.Mval + 16 * I) / I = 3 * c.t := by
      dsimp [Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; ring
    rw [← hKr]; exact hSq.1
  have hfac_sum : (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal *
        (if s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) then (1 : ℝ) else 0))) =
      (∑ ηA : c.Ω_ηA, if c.accηA (x, m) ηA = true then (c.ν_ηA ηA).toReal else 0) *
      (∑ ηB : c.Ω_ηB, if c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true
        then (c.ν_ηB ηB).toReal else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ηA _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ηB _ => ?_
    have hQ_iff : s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ↔
        (c.accηA (x, m) ηA = true ∧
         c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true) := by
      simp only [s2Q_iff, m]
      exact ⟨fun hq => ⟨hq.2.2.1, hq.2.2.2⟩, fun hq => ⟨hg1, hg2, hq.1, hq.2⟩⟩
    by_cases hA : c.accηA (x, m) ηA = true <;>
      by_cases hB : c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true <;>
      simp [hQ_iff, hA, hB]
  rw [hfac_sum, c.haccηA_prob (x, m),
    c.haccηB_prob ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m)))
      (c.hB_g1 x y m).1 (c.hB_g1 x y m).2]
  simp only [hg1, hg2, ↓reduceIte]
  have hle1 : c.g₂ y m * (2 : ℝ) ^ ((Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) -
      3 * (((α * I + 1) + 16 * I) / I)) ≤ 1 := by
    change c.g₂ y m * (2 : ℝ) ^ ((Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) - 3 * c.t) ≤ 1
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (abs_le.mp hS).2
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hg2] at hpow
    rw [show ((Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) - 3 * c.t) =
      (Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) + -(3 * c.t) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), ← mul_assoc,
      mul_comm (c.g₂ y m), mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith
  rw [min_eq_right hle1, hqp]
  change c.g₁ x m * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ)) *
      (c.g₂ y m * (2 : ℝ) ^ ((Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) - 3 * c.t)) =
    c.g₁ x m * c.g₂ y m * (2 : ℝ) ^ (-3 * c.t)
  have heq_pow : (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ)) *
      (2 : ℝ) ^ ((Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) - 3 * c.t) = (2 : ℝ) ^ (-3 * c.t) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [← heq_pow]; ring

/-- Upper and lower bounds on the rejection + hash acceptance probability `s2Q ∧ s2Z`. -/
theorem s2QZ_bounds (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (m0 : M 0) (r1 : c.pkg1.R) (ρ : s2Rho c) (ωτ : s2Tau c)
    (hSq : (x, y, s2TrueM c x y m0 r1 ρ) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∩ c.q.support) :
    let val := ((c.q (x, y, s2TrueM c x y m0 r1 ρ)).toReal /
      (p (x, y, s2TrueM c x y m0 r1 ρ)).toReal) * (2 : ℝ) ^ (-3 * c.t)
    val * (1 - (6 * c.t + 3) * c.ε) ≤
      (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : s2Hash c,
        (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((s2NuHash c h).toReal *
          (@ite _ (s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧
            s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h)) (Classical.propDecidable _) ((1 : ℝ)) (0))))) ∧
      (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : s2Hash c,
        (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((s2NuHash c h).toReal *
          (@ite _ (s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧
            s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h)) (Classical.propDecidable _) ((1 : ℝ)) (0))))) ≤
              val := by
  classical
  set m := s2TrueM c x y m0 r1 ρ
  have hε0 : 0 < c.ε := s2Eps_pos c
  have hH_ge : 1 / c.ε ≤ (c.H : ℝ) := by
    dsimp [Sim2Ctx.H_eq]; push_cast; linarith [Nat.le_ceil (1 / c.ε)]
  have hKr_nn : 0 ≤ c.K_ratio := (s2Kr_pos c).le
  obtain ⟨ηA0, _⟩ := c.ν_ηA.support_nonempty
  obtain ⟨ηB0, _⟩ := c.ν_ηB.support_nonempty
  have hZ_lb : 1 - (6 * c.t + 3) * c.ε ≤
      ∑ h : s2Hash c, (s2NuHash c h).toReal *
        (if s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (1 : ℝ) else 0) := by
    have hcomp : (∑ h : s2Hash c, (s2NuHash c h).toReal *
          (if s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (1 : ℝ) else 0)) +
        (∑ h : s2Hash c,
          if ¬s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (s2NuHash c h).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← PMF.sum_toReal (s2NuHash c)]
      exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    have hcol : (∑ h : s2Hash c,
        if ¬s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (s2NuHash c h).toReal else 0) ≤
        (6 * c.t + 3) * c.ε := by
      have h1 : (∑ h : s2Hash c,
          if ¬s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (s2NuHash c h).toReal else 0) ≤
          ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) / (c.H : ℝ) := by
        refine (Finset.sum_le_sum fun h _ => ?_).trans
          (hashCollision_set_le (s2H_pos c) (c.hB_g1 x y m) _ (c.hB_cand x y m))
        by_cases hz : s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h)
        · simp only [hz, not_true_eq_false, ↓reduceIte]
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        · have hex : ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
              z ≠ Int.ceil (Real.logb 2 (c.g₁ x m)) ∧
              evalHash (s2H_pos c) h z =
                evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m))) := by
            simp only [s2Z_iff] at hz; push Not at hz; exact hz
          simp only [hz, hex, not_false_eq_true, ↓reduceIte, s2NuHash_eq]
          exact le_rfl
      have hinv : 1 / (c.H : ℝ) ≤ c.ε := by
        rw [div_le_iff₀ (by exact_mod_cast s2H_pos c)]
        have := mul_le_mul_of_nonneg_right hH_ge hε0.le
        rw [one_div_mul_cancel hε0.ne', mul_comm] at this; exact this
      have hc := candZ_card_le (g₂_val := c.g₂ y m) hKr_nn
      have hKr : 2 * c.K_ratio + 3 = 6 * c.t + 3 := by dsimp [Sim2Ctx.K_ratio_eq]; ring
      calc
        _ ≤ ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) * (1 / (c.H : ℝ)) := by
          simpa [div_eq_mul_inv] using h1
        _ ≤ (6 * c.t + 3) * c.ε :=
          mul_le_mul (by linarith) hinv (by positivity) (by linarith [s2T_pos c])
    linarith
  have hZ_ub : (∑ h : s2Hash c, (s2NuHash c h).toReal *
        (if s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (1 : ℝ) else 0)) ≤ 1 := by
    conv_rhs => rw [← PMF.sum_toReal (s2NuHash c)]
    exact Finset.sum_le_sum fun h _ => by
      split_ifs
      · simp
      · rw [mul_zero]; exact ENNReal.toReal_nonneg
  have hfactor : (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : s2Hash c,
        (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((s2NuHash c h).toReal *
          (if s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧ s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h)
           then (1 : ℝ) else 0)))) =
      (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal *
        (if s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0))) *
      (∑ h : s2Hash c, (s2NuHash c h).toReal *
        (if s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (1 : ℝ) else 0)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ηA _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ηB _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
    have hQeq : s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ↔
        s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, fun _ => ⟨0, s2H_pos c⟩) := Iff.rfl
    have hZeq : s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ↔
        s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) := Iff.rfl
    by_cases hQ : s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, fun _ => ⟨0, s2H_pos c⟩) <;>
      by_cases hZ : s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) <;>
      simp only [hQeq, hZeq, hQ, hZ, and_self, and_false, false_and, ↓reduceIte, mul_one,
        mul_zero] <;> ring
  have hQ_eq := s2Q_exact c x y m0 r1 ρ ωτ (fun _ => ⟨0, s2H_pos c⟩) hSq
  have hdec : (∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : s2Hash c,
      (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((s2NuHash c h).toReal *
        @ite _ (s2Q c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧ s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h))
          (Classical.propDecidable _) (1 : ℝ) 0))) =
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) *
        (∑ h : s2Hash c, (s2NuHash c h).toReal *
          (if s2Z c x y (m0, r1, ρ, ωτ, ηA0, ηB0, h) then (1 : ℝ) else 0)) := by
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ =>
        congrArg _ (congrArg _ (congrArg _ (by split_ifs <;> rfl)))).trans (hfactor.trans ?_)
    rw [hQ_eq]
  rw [hdec]
  have hval_nn : 0 ≤ ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t) := by
    positivity
  exact ⟨mul_le_mul_of_nonneg_left hZ_lb hval_nn,
    (mul_le_mul_of_nonneg_left hZ_ub hval_nn).trans (le_of_eq (mul_one _))⟩

/-- Probability of having strictly more than `T_rep` mistakes on `(x, y, m)`. -/
noncomputable def s2BadMistakes (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (m : Transcript M) : ℝ := by
  classical
  exact (margXY p (x, y)).toReal *
    ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
      if s2TrueM c x y m0 r1 ρ = m ∧
        c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
          sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
            true).card
      then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
      else 0

theorem s2BadMistakes_nonneg (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (m : Transcript M) :
    0 ≤ s2BadMistakes c x y m := by
  classical
  dsimp only [s2BadMistakes]
  exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

/-- Markov + stopping-time + Pinsker bound on `∑_{stopT = none} s2BadMistakes`. -/
theorem s2BadMistakes_sum_le (c : Sim2Ctx hC hM p f α I) :
    (∑ u : X × Y × Transcript M,
      @ite _ (sim2StopT p c.q ((2 : ℝ) ^ (-3 * c.t)) u.1 u.2.1 u.2.2 =
        none) (Classical.propDecidable _) (s2BadMistakes c u.1 u.2.1 u.2.2) (0)) ≤
    (2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t)) := by
  classical
  let thr : ℝ := (2 : ℝ) ^ (-3 * c.t)
  have hthr : 0 < thr := by dsimp [thr]; positivity
  let stopLT : X → Y → Transcript M → Fin (C - 1) → Prop := fun x y m i =>
    ∀ j : Fin (C + 1), j.val < i.val + 2 →
      thr * (margXYPrefixLE p j (x, y, prefixLE m j)).toReal ≤
        (margXYPrefixLE c.q j (x, y, prefixLE m j)).toReal
  have hnone_imp : ∀ x y m i, sim2StopT p c.q thr x y m = none → stopLT x y m i := by
    intro x y m i hnone j _
    by_contra hlt; push Not at hlt
    have haux : ∀ (N : ℕ) (P : Fin N → Bool), firstTrue N P = none → ∀ k, P k = false := by
      intro N; induction N with
      | zero => intro _ _ k; exact Fin.elim0 k
      | succ N ih =>
        intro P hft k; dsimp [firstTrue_succ] at hft
        cases h0 : P 0
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hft
          cases k using Fin.cases with
          | zero => exact h0
          | succ k' => exact ih _ hft k'
        · simp only [h0, ↓reduceIte] at hft
          cases hft
    have hjf := haux (C + 1) _ hnone j
    rw [decide_eq_true_eq.mpr hlt] at hjf; exact Bool.noConfusion hjf
  have hstopLT_dep : ∀ x y m₁ m₂ (i : Fin (C - 1)),
      prefixLT m₁ ⟨i.val + 2, by omega⟩ = prefixLT m₂ ⟨i.val + 2, by omega⟩ →
      (stopLT x y m₁ i ↔ stopLT x y m₂ i) := by
    intro x y m₁ m₂ i hpre
    have hle : ∀ j : Fin (C + 1), j.val < i.val + 2 → prefixLE m₁ j = prefixLE m₂ j := by
      intro j hj; funext ⟨k, hk⟩
      exact congrFun hpre ⟨k, by dsimp; omega⟩
    exact forall₂_congr fun j hj => by rw [hle j hj]
  have hT_pos : (0 : ℝ) < (c.T_rep : ℝ) := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (7 * c.t) * Real.sqrt ((C : ℝ) * c.M_eff) := by
      have : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
      have : (0 : ℝ) < c.M_eff := by
        dsimp [Sim2Ctx.M_eff_eq, Sim2Ctx.Mval_eq]; nlinarith [c.hα, c.hI]
      positivity
    have h2 : (1 : ℕ) ≤ c.T_rep := Nat.ceil_pos.mpr h1
    exact_mod_cast (show 0 < c.T_rep by omega)
  -- Step 1: Markov by `c.T_rep` and swap sum over `m`.
  have hmarkov : (∑ u : X × Y × Transcript M,
        if sim2StopT p c.q thr u.1 u.2.1 u.2.2 = none
        then s2BadMistakes c u.1 u.2.1 u.2.2 else 0) ≤
      (1 / (c.T_rep : ℝ)) * ∑ i : Fin (C - 1),
        ∑ x : X, ∑ y : Y, (margXY p (x, y)).toReal *
          ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
            if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
              sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
            then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hrew : ∀ x y,
        (∑ m : Transcript M, if sim2StopT p c.q thr x y m = none then s2BadMistakes c x y m
          else 0) ≤
        (margXY p (x, y)).toReal * ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          (if sim2StopT p c.q thr x y (s2TrueM c x y m0 r1 ρ) = none ∧
              c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
                sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                  true).card
           then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) := by
      intro x y
      have hpull : (∑ m : Transcript M,
            if sim2StopT p c.q thr x y m = none then s2BadMistakes c x y m else 0) =
          (margXY p (x, y)).toReal * ∑ m : Transcript M, ∑ m0 : M 0, ∑ r1 : c.pkg1.R,
            ∑ ρ : s2Rho c,
              if sim2StopT p c.q thr x y m = none ∧ s2TrueM c x y m0 r1 ρ = m ∧
                c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
                  sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ)
                    (s2RuleB c y ρ) i = true).card
              then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [s2BadMistakes]
        by_cases h1 : sim2StopT p c.q thr x y m = none
        · simp only [h1, true_and, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      rw [hpull]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) ENNReal.toReal_nonneg
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m0 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single (s2TrueM c x y m0 r1 ρ)]
      · by_cases h1 : sim2StopT p c.q thr x y (s2TrueM c x y m0 r1 ρ) = none <;>
          by_cases h2 : c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
            sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
              true).card <;>
          simp [h1, h2]
      · intro m' _ hm'
        have hne : s2TrueM c x y m0 r1 ρ ≠ m' := hm'.symm
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    calc
      _ ≤ ∑ x : X, ∑ y : Y, (margXY p (x, y)).toReal *
            ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
              (if sim2StopT p c.q thr x y (s2TrueM c x y m0 r1 ρ) = none ∧
                  c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
                    sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ)
                      i = true).card
               then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hrew x y
      _ ≤ ∑ x : X, ∑ y : Y, (margXY p (x, y)).toReal *
            ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
              ((1 / (c.T_rep : ℝ)) * ∑ i : Fin (C - 1),
                if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
                  sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                    true
                then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
                else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m0 _ => Finset.sum_le_sum fun r1 _ =>
            Finset.sum_le_sum fun ρ _ => ?_) ENNReal.toReal_nonneg
        split_ifs with hcond
        · set S := Finset.univ.filter fun i : Fin (C - 1) =>
            sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
          have hcard : (1 : ℝ) ≤ (1 / (c.T_rep : ℝ)) * (S.card : ℝ) := by
            rw [one_div, inv_mul_eq_div, one_le_div hT_pos]
            exact_mod_cast le_of_lt hcond.2
          have hsum_eq : (∑ i : Fin (C - 1),
              if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
                sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                  true
              then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
              (S.card : ℝ) * ((margM0 p m0).toReal *
                ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)) := by
            have h1 : ∀ i : Fin (C - 1), stopLT x y (s2TrueM c x y m0 r1 ρ) i :=
              fun i => hnone_imp x y _ i hcond.1
            simp_rw [h1, true_and]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hw_nn : 0 ≤ (margM0 p m0).toReal *
              ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) := by positivity
          calc
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
              = 1 * ((margM0 p m0).toReal *
                  ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)) := (one_mul _).symm
            _ ≤ ((1 / (c.T_rep : ℝ)) * (S.card : ℝ)) *
                  ((margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)) :=
                mul_le_mul_of_nonneg_right hcard hw_nn
            _ = _ := by rw [hsum_eq, mul_assoc]
        · refine mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = _ := by
        have hpull_T : ∀ x y, (margXY p (x, y)).toReal *
              (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
                (1 / (c.T_rep : ℝ)) * ∑ i : Fin (C - 1),
                  if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
                    sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1)
                      (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
                  then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
                  else 0) =
            (1 / (c.T_rep : ℝ)) * ∑ i : Fin (C - 1),
              (margXY p (x, y)).toReal * ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
                if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
                  sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1)
                    (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
                then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
                else 0 := fun x y => by
          simp_rw [← Finset.mul_sum]
          rw [← mul_assoc, mul_comm (margXY p (x, y)).toReal, mul_assoc]
          congr 2
          calc
            (∑ m0, ∑ r1, ∑ ρ, ∑ i, _)
              = ∑ m0, ∑ r1, ∑ i, ∑ ρ, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ m0, ∑ i, ∑ r1, ∑ ρ, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ m0, ∑ r1, ∑ ρ, _ := Finset.sum_comm
        simp_rw [hpull_T]
        rw [Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm, ← Finset.mul_sum]
        congr 1
        symm; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  -- Step 2: For each `i`, marginalize out `ρ i` (prefix `< i + 2` is independent of `ρ i`).
  have hper_i : ∀ i : Fin (C - 1),
      (∑ x : X, ∑ y : Y, (margXY p (x, y)).toReal *
        ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
            sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
      ∑ u : X × Y × Transcript M, (p u).toReal *
        (if stopLT u.1 u.2.1 u.2.2 i then
          |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
           sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
         else 0) := by
    intro i
    let eR : s2Rho c ≃ c.Ω_ρ i × ((j : { j : Fin (C - 1) // j ≠ i }) → c.Ω_ρ j.1) :=
      { toFun := fun ρ => (ρ i, fun j => ρ j.1)
        invFun := fun z j => if hj : j = i then hj ▸ z.1 else z.2 ⟨j, hj⟩
        left_inv := fun ρ => funext fun j => by
          by_cases hj : j = i
          · cases hj; simp
          · simp [hj]
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    let ν_rest : PMF ((j : { j : Fin (C - 1) // j ≠ i }) → c.Ω_ρ j.1) := PMF.pi fun j => c.ν_ρ j.1
    have hprod_ρ : ∀ u rest, (s2NuRho c (eR.symm (u, rest))).toReal =
        (c.ν_ρ i u).toReal * (ν_rest rest).toReal := fun u rest => by
      simp only [s2NuRho_eq, ν_rest, PMF.pi_apply, ENNReal.toReal_prod, eR, Equiv.coe_fn_symm_mk]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]; congr 1
      have her : (Finset.univ : Finset (Fin (C - 1))).erase i =
          (Finset.univ : Finset { j : Fin (C - 1) // j ≠ i }).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext x; simp [Finset.mem_erase]
      rw [her, Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ => by simp [j.2]
    have hpre_indep : ∀ x y m0 r1 (ρ₁ ρ₂ : s2Rho c),
        (∀ j : Fin (C - 1), j.val < i.val → ρ₁ j = ρ₂ j) →
        prefixLT (s2TrueM c x y m0 r1 ρ₁) ⟨i.val + 2, by omega⟩ =
          prefixLT (s2TrueM c x y m0 r1 ρ₂) ⟨i.val + 2, by omega⟩ := by
      intro x y m0 r1 ρ₁ ρ₂ hagree
      dsimp only [s2TrueM_eq]
      have hbuild : ∀ k : Fin (C - 1), k.val < i.val →
          sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1)
            (sim2TrueRule (s2RuleA c x ρ₁) (s2RuleB c y ρ₁)) k =
          sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1)
            (sim2TrueRule (s2RuleA c x ρ₂) (s2RuleB c y ρ₂)) k := by
        intro k hk
        induction hn : k.val using Nat.strong_induction_on generalizing k with
        | ind n ih =>
          subst hn
          rw [sim2Build_eq_rule, sim2Build_eq_rule]
          have hpre : sim2PrefixOfBits hC hM m0 (c.pkg1.outA (x, m0) r1)
              (sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1)
                (sim2TrueRule (s2RuleA c x ρ₁) (s2RuleB c y ρ₁))) k =
              sim2PrefixOfBits hC hM m0 (c.pkg1.outA (x, m0) r1)
              (sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1)
                (sim2TrueRule (s2RuleA c x ρ₂) (s2RuleB c y ρ₂))) k :=
            sim2PrefixOfBits_eq_of_lt hC hM _ _ _ _ k fun j hj => ih j.val hj j (by omega) rfl
          rw [hpre]; dsimp only [sim2TrueRule_apply, s2RuleA_apply, s2RuleB_apply]; rw [hagree k hk]
      funext ⟨j, hj⟩
      dsimp at hj
      dsimp only [prefixLT_apply, sim2TransOfBits_apply]
      by_cases h0 : j.val = 0
      · simp [h0]
      · by_cases h1 : j.val = 1
        · simp [h1]
        · simp only [h0, h1, ↓reduceDIte]
          congr 1; exact hbuild ⟨j.val - 2, by have := i.isLt; omega⟩ (by dsimp; omega)
    have hdiff_ρ : ∀ (x : X) (y : Y) (pre : PrefixLT M ⟨i.val + 2, by omega⟩),
        (∑ ω : c.Ω_ρ i, if c.acc_ρ i (Sum.inl x, pre) ω ≠ c.acc_ρ i (Sum.inr y, pre) ω
          then (c.ν_ρ i ω).toReal else 0) =
        |sim2ProbTrue hM p i (Sum.inl x, pre) - sim2ProbTrue hM p i (Sum.inr y, pre)| := by
      intro x y pre
      have h1 := c.hacc_ρ i (Sum.inl x, pre)
      have h2 := c.hacc_ρ i (Sum.inr y, pre)
      have h3 := c.hacc_ρ_and i (Sum.inl x, pre) (Sum.inr y, pre)
      have hcomb : (∑ ω : c.Ω_ρ i, if c.acc_ρ i (Sum.inl x, pre) ω ≠ c.acc_ρ i (Sum.inr y, pre) ω
            then (c.ν_ρ i ω).toReal else 0) +
          2 * (∑ ω : c.Ω_ρ i, if c.acc_ρ i (Sum.inl x, pre) ω = true ∧
              c.acc_ρ i (Sum.inr y, pre) ω = true then (c.ν_ρ i ω).toReal else 0) =
          (∑ ω : c.Ω_ρ i, if c.acc_ρ i (Sum.inl x, pre) ω = true then (c.ν_ρ i ω).toReal else 0) +
          (∑ ω : c.Ω_ρ i,
            if c.acc_ρ i (Sum.inr y, pre) ω = true then (c.ν_ρ i ω).toReal else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        cases c.acc_ρ i (Sum.inl x, pre) ω <;> cases c.acc_ρ i (Sum.inr y, pre) ω <;> simp; ring
      rw [h1, h2, h3] at hcomb
      set pA := sim2ProbTrue hM p i (Sum.inl x, pre)
      set pB := sim2ProbTrue hM p i (Sum.inr y, pre)
      rcases le_total pA pB with hle | hle
      · rw [min_eq_left hle] at hcomb
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      · rw [min_eq_right hle] at hcomb
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    obtain ⟨ω0, _⟩ := (c.ν_ρ i).support_nonempty
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hinner_eq : ∀ m0 r1,
        (∑ ρ : s2Rho c,
          if stopLT x y (s2TrueM c x y m0 r1 ρ) i ∧
            sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
        ∑ ρ : s2Rho c,
          (if stopLT x y (s2TrueM c x y m0 r1 ρ) i then
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
              |sim2ProbTrue hM p i
                  (Sum.inl x, prefixLT (s2TrueM c x y m0 r1 ρ) ⟨i.val + 2, by omega⟩) -
               sim2ProbTrue hM p i
                  (Sum.inr y, prefixLT (s2TrueM c x y m0 r1 ρ) ⟨i.val + 2, by omega⟩)|
           else 0) := fun m0 r1 => by
      rw [← eR.symm.sum_comp, ← eR.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rest _ => ?_
      have hpre_eq : ∀ ω : c.Ω_ρ i,
          prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) ⟨i.val + 2, by omega⟩ =
            prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω0, rest))) ⟨i.val + 2, by omega⟩ := fun ω =>
        hpre_indep x y m0 r1 _ _ fun j hj => by
          have hne : j ≠ i := fun hc => by subst hc; omega
          simp [eR, hne]
      set pre0 := prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω0, rest))) ⟨i.val + 2, by omega⟩
      have hmis_eq : ∀ ω : c.Ω_ρ i,
          (sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x (eR.symm (ω, rest)))
            (s2RuleB c y (eR.symm (ω, rest))) i = true) ↔
          (c.acc_ρ i (Sum.inl x, pre0) ω ≠ c.acc_ρ i (Sum.inr y, pre0) ω) := fun ω => by
        dsimp only [sim2Mistake_eq, s2RuleA_apply, s2RuleB_apply]
        have hpre_b : sim2PrefixOfBits hC hM m0 (c.pkg1.outA (x, m0) r1)
            (sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1)
              (sim2TrueRule (s2RuleA c x (eR.symm (ω, rest)))
                (s2RuleB c y (eR.symm (ω, rest))))) i = pre0 := hpre_eq ω
        rw [hpre_b]; simp [eR]
      by_cases hst : stopLT x y (s2TrueM c x y m0 r1 (eR.symm (ω0, rest))) i
      · have hst' : ∀ ω : c.Ω_ρ i, stopLT x y (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) i :=
          fun ω => (hstopLT_dep x y _ _ i (hpre_eq ω)).mpr hst
        have hL : (∑ ω : c.Ω_ρ i,
            if stopLT x y (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) i ∧
              sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x (eR.symm (ω, rest)))
                (s2RuleB c y (eR.symm (ω, rest))) i = true
            then (margM0 p m0).toReal *
              ((c.pkg1.ρ r1).toReal * (s2NuRho c (eR.symm (ω, rest))).toReal)
            else 0) =
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (ν_rest rest).toReal) *
              (∑ ω : c.Ω_ρ i, if c.acc_ρ i (Sum.inl x, pre0) ω ≠ c.acc_ρ i (Sum.inr y, pre0) ω
                then (c.ν_ρ i ω).toReal else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [hst' ω, true_and, hmis_eq ω, hprod_ρ]; split_ifs <;> ring
        have hR : (∑ ω : c.Ω_ρ i,
            if stopLT x y (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) i then
              (margM0 p m0).toReal *
                ((c.pkg1.ρ r1).toReal * (s2NuRho c (eR.symm (ω, rest))).toReal) *
                |sim2ProbTrue hM p i (Sum.inl x, prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω, rest)))
                    ⟨i.val + 2, by omega⟩) -
                 sim2ProbTrue hM p i (Sum.inr y, prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω, rest)))
                    ⟨i.val + 2, by omega⟩)|
            else 0) =
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (ν_rest rest).toReal) *
              |sim2ProbTrue hM p i (Sum.inl x, pre0) - sim2ProbTrue hM p i (Sum.inr y, pre0)| := by
          have h1 : (∑ ω : c.Ω_ρ i,
              if stopLT x y (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) i then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
                  (s2NuRho c (eR.symm (ω, rest))).toReal) *
                  |sim2ProbTrue hM p i (Sum.inl x,
                      prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) ⟨i.val + 2, by omega⟩) -
                   sim2ProbTrue hM p i (Sum.inr y,
                      prefixLT (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) ⟨i.val + 2, by omega⟩)|
              else 0) =
              (∑ ω : c.Ω_ρ i, (c.ν_ρ i ω).toReal) *
                ((margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (ν_rest rest).toReal) *
                  |sim2ProbTrue hM p i (Sum.inl x, pre0) -
                   sim2ProbTrue hM p i (Sum.inr y, pre0)|) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [hst' ω, ↓reduceIte, hpre_eq ω, hprod_ρ]; ring
          rw [h1, PMF.sum_toReal, one_mul]
        rw [hL, hR, hdiff_ρ]
      · have hst' : ∀ ω : c.Ω_ρ i, ¬stopLT x y (s2TrueM c x y m0 r1 (eR.symm (ω, rest))) i :=
          fun ω h => hst ((hstopLT_dep x y _ _ i (hpre_eq ω)).mp h)
        simp [hst']
    simp_rw [hinner_eq]
    have hfib : (margXY p (x, y)).toReal *
          ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
            (if stopLT x y (s2TrueM c x y m0 r1 ρ) i then
              (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
                |sim2ProbTrue hM p i
                    (Sum.inl x, prefixLT (s2TrueM c x y m0 r1 ρ) ⟨i.val + 2, by omega⟩) -
                 sim2ProbTrue hM p i
                    (Sum.inr y, prefixLT (s2TrueM c x y m0 r1 ρ) ⟨i.val + 2, by omega⟩)|
             else 0) =
        ∑ m : Transcript M, (p (x, y, m)).toReal *
          (if stopLT x y m i then
            |sim2ProbTrue hM p i (Sum.inl x, prefixLT m ⟨i.val + 2, by omega⟩) -
             sim2ProbTrue hM p i (Sum.inr y, prefixLT m ⟨i.val + 2, by omega⟩)|
           else 0) := by
      have hrhs : (∑ m : Transcript M, (p (x, y, m)).toReal *
            (if stopLT x y m i then
              |sim2ProbTrue hM p i (Sum.inl x, prefixLT m ⟨i.val + 2, by omega⟩) -
               sim2ProbTrue hM p i (Sum.inr y, prefixLT m ⟨i.val + 2, by omega⟩)|
             else 0)) =
          (margXY p (x, y)).toReal * ∑ m : Transcript M,
            ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
              (if s2TrueM c x y m0 r1 ρ = m then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
               else 0) *
              (if stopLT x y m i then
                |sim2ProbTrue hM p i (Sum.inl x, prefixLT m ⟨i.val + 2, by omega⟩) -
                 sim2ProbTrue hM p i (Sum.inr y, prefixLT m ⟨i.val + 2, by omega⟩)|
               else 0) := by
        have htd : ∀ m : Transcript M, (margXY p (x, y)).toReal *
            (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
              if s2TrueM c x y m0 r1 ρ = m then
                (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
              else 0) = (p (x, y, m)).toReal := fun m =>
          (congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans (s2TrueM_dist c x y m)
        simp_rw [← htd, mul_assoc, Finset.sum_mul]
        rw [← Finset.mul_sum]
      rw [hrhs]
      congr 1; symm
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m0 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_eq_single (s2TrueM c x y m0 r1 ρ)]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro m' _ hm'; have hne : s2TrueM c x y m0 r1 ρ ≠ m' := hm'.symm; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    exact hfib
  -- Step 3: Change `p` to `(1/thr) * q` on `stopLT` and apply `lemma_pinsker_l1_bound`.
  have hsum_pq : (∑ i : Fin (C - 1), ∑ u : X × Y × Transcript M, (p u).toReal *
        (if stopLT u.1 u.2.1 u.2.2 i then
          |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
           sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
         else 0)) ≤ (4 / thr) * Real.sqrt ((C : ℝ) * c.Mval) := by
    have hper_q : ∀ i : Fin (C - 1),
        (∑ u : X × Y × Transcript M, (p u).toReal *
          (if stopLT u.1 u.2.1 u.2.2 i then
            |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
             sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
           else 0)) ≤
        (1 / thr) * (∑ u : X × Y × Transcript M, (c.q u).toReal *
          (1 / 2 * ∑ v : M ⟨i.val + 2, by omega⟩,
            |condMsgGivenX p ⟨i.val + 2, by omega⟩ u.1
                (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v) -
             condMsgGivenY p ⟨i.val + 2, by omega⟩ u.2.1
                (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v)|)) := by
      intro i
      let idx : Fin (C + 1) := ⟨i.val + 2, by omega⟩
      let j1 : Fin (C + 1) := ⟨i.val + 1, by omega⟩
      let g : X × Y × Transcript M → X × Y × PrefixLT M idx :=
        fun u => (u.1, u.2.1, prefixLT u.2.2 idx)
      let diffFn : X × Y × PrefixLT M idx → ℝ := fun w =>
        |sim2ProbTrue hM p i (Sum.inl w.1, w.2.2) - sim2ProbTrue hM p i (Sum.inr w.2.1, w.2.2)|
      have hlt_eq : ∀ (v : PMF (X × Y × Transcript M)) (x : X) (y : Y) (m : Transcript M),
          margXYPrefixLT v idx (x, y, prefixLT m idx) =
            margXYPrefixLE v j1 (x, y, prefixLE m j1) := by
        intro v x y m
        rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun u => ?_
        have hiff : (x, y, prefixLT m idx) = (u.1, u.2.1, prefixLT u.2.2 idx) ↔
            (x, y, prefixLE m j1) = (u.1, u.2.1, prefixLE u.2.2 j1) := by
          simp only [Prod.mk.injEq, and_congr_right_iff]; intro _ _
          constructor
          · intro h; funext ⟨k, hk⟩; exact congrFun h ⟨k, by dsimp [idx, j1] at hk ⊢; omega⟩
          · intro h; funext ⟨k, hk⟩; exact congrFun h ⟨k, by dsimp [idx, j1] at hk ⊢; omega⟩
        by_cases h : (x, y, prefixLT m idx) = (u.1, u.2.1, prefixLT u.2.2 idx)
        · simp only [h, hiff.mp h, ↓reduceIte]
        · have h2 : ¬(x, y, prefixLE m j1) = (u.1, u.2.1, prefixLE u.2.2 j1) := mt hiff.mpr h
          simp only [h, h2, ↓reduceIte]
      have hdiff_eq : ∀ u : X × Y × Transcript M, u ∈ p.support →
          diffFn (g u) = 1 / 2 * ∑ v : M idx,
            |condMsgGivenX p idx u.1 (Function.update u.2.2 idx v) -
             condMsgGivenY p idx u.2.1 (Function.update u.2.2 idx v)| := by
        intro ⟨x, y, m⟩ hpm
        have hpos := marg_pos_of_mem_support hpm
        have hpx : 0 < (margXPrefixLT p idx (x, prefixLT m idx)).toReal :=
          lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (by simpa [margXPrefixLT_eq_map] using
              PMF.le_map_apply p (fun u => (u.1, prefixLT u.2.2 idx)) (x, y, m)))
        have hpy : 0 < (margYPrefixLT p idx (y, prefixLT m idx)).toReal :=
          lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (by simpa [margYPrefixLT_eq_map] using
              PMF.le_map_apply p (fun u => (u.2.1, prefixLT u.2.2 idx)) (x, y, m)))
        have hsum_v : ∀ (νA νB : PMF (M idx)),
            ∑ v : M idx, |(νA v).toReal - (νB v).toReal| =
            2 * |(νA (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal -
                 (νB (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal| := fun νA νB => by
          have hbool : ∀ ν : PMF (M idx),
              (ν (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal +
              (ν (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal = 1 := fun ν => by
            have htot := PMF.sum_toReal ν
            have hne : sim2OfB hM idx (by dsimp [idx]; omega) false ≠
                sim2OfB hM idx (by dsimp [idx]; omega) true := fun hc => by
              have := congrArg (sim2ToB hM idx (by dsimp [idx]; omega)) hc
              rw [sim2ToB_ofB, sim2ToB_ofB] at this; exact Bool.noConfusion this
            have h2 : ∑ v : M idx, (ν v).toReal =
                (ν (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal +
                (ν (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
                Finset.sum_eq_single (sim2OfB hM idx (by dsimp [idx]; omega) true)]
              · intro v hv hv2; exfalso
                have hvb := (sim2OfB_toB hM idx (by dsimp [idx]; omega) v).symm
                cases htv : sim2ToB hM idx (by dsimp [idx]; omega) v
                · rw [htv] at hvb; exact (Finset.mem_erase.mp hv).1 hvb
                · rw [htv] at hvb; exact hv2 hvb
              · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hc
            linarith
          have hne : sim2OfB hM idx (by dsimp [idx]; omega) false ≠
              sim2OfB hM idx (by dsimp [idx]; omega) true := fun hc => by
            have := congrArg (sim2ToB hM idx (by dsimp [idx]; omega)) hc
            rw [sim2ToB_ofB, sim2ToB_ofB] at this; exact Bool.noConfusion this
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
            Finset.sum_eq_single (sim2OfB hM idx (by dsimp [idx]; omega) true)]
          · have hsub : (νA (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal -
                (νB (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal =
                -((νA (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal -
                  (νB (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal) := by
              linarith [hbool νA, hbool νB]
            rw [hsub, abs_neg]; ring
          · intro v hv hv2; exfalso
            have hvb := (sim2OfB_toB hM idx (by dsimp [idx]; omega) v).symm
            cases htv : sim2ToB hM idx (by dsimp [idx]; omega) v
            · rw [htv] at hvb; exact (Finset.mem_erase.mp hv).1 hvb
            · rw [htv] at hvb; exact hv2 hvb
          · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hc
        have hterm_eq : ∀ v : M idx,
            condMsgGivenX p idx x (Function.update m idx v) =
              (condPMFX p idx x (prefixLT m idx) v).toReal ∧
            condMsgGivenY p idx y (Function.update m idx v) =
              (condPMFY p idx y (prefixLT m idx) v).toReal := fun v => by
          have hpre_upd : prefixLT (Function.update m idx v) idx = prefixLT m idx := by
            funext ⟨k, hk⟩; dsimp [prefixLT_apply]
            rw [Function.update_of_ne (by intro h; subst h; omega)]
          have h1 : condMsgGivenX p idx x (Function.update m idx v) =
              (condPMFX p idx x (prefixLT m idx) v).toReal := by
            have hc := (condPMFX_apply_toReal p idx x (Function.update m idx v)
              (by rwa [hpre_upd])).symm
            rwa [hpre_upd, Function.update_self] at hc
          have h2 : condMsgGivenY p idx y (Function.update m idx v) =
              (condPMFY p idx y (prefixLT m idx) v).toReal := by
            have hc := (condPMFY_apply_toReal p idx y (Function.update m idx v)
              (by rwa [hpre_upd])).symm
            rwa [hpre_upd, Function.update_self] at hc
          exact ⟨h1, h2⟩
        simp_rw [fun v => (hterm_eq v).1, fun v => (hterm_eq v).2, hsum_v]
        dsimp [diffFn, g, sim2ProbTrue_inl, sim2ProbTrue_inr]; ring
      have hfib_p : (∑ u : X × Y × Transcript M, (p u).toReal *
            (if stopLT u.1 u.2.1 u.2.2 i then diffFn (g u) else 0)) ≤
          ∑ w : X × Y × PrefixLT M idx,
            (if ∃ m, prefixLT m idx = w.2.2 ∧ stopLT w.1 w.2.1 m i
             then (margXYPrefixLT p idx w).toReal * diffFn w else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_le_sum fun w _ => ?_
        have hmarg : (margXYPrefixLT p idx w).toReal =
            ∑ u ∈ Finset.univ.filter (fun u => g u = w), (p u).toReal := by
          rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
          exact Finset.sum_congr rfl fun u _ => by
            dsimp only [g]; by_cases h : (u.1, u.2.1, prefixLT u.2.2 idx) = w
            · simp only [h, ↓reduceIte]
            · have h' : w ≠ (u.1, u.2.1, prefixLT u.2.2 idx) := Ne.symm h; simp [h, h']
        by_cases hex : ∃ m, prefixLT m idx = w.2.2 ∧ stopLT w.1 w.2.1 m i
        · simp only [hex, ↓reduceIte, hmarg, Finset.sum_mul]
          refine Finset.sum_le_sum fun u hu => ?_
          rw [(Finset.mem_filter.mp hu).2]; split_ifs
          · exact le_rfl
          · simp only [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
        · simp only [hex, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_)
          have hgu := (Finset.mem_filter.mp hu).2
          have hne : ¬stopLT u.1 u.2.1 u.2.2 i := fun hn =>
            hex ⟨u.2.2, congrArg (fun z => z.2.2) hgu,
              (congrArg Prod.fst hgu) ▸ (congrArg (fun z => z.2.1) hgu) ▸ hn⟩
          simp [hne]
      have hfib_q : (∑ w : X × Y × PrefixLT M idx,
            (if ∃ m, prefixLT m idx = w.2.2 ∧ stopLT w.1 w.2.1 m i
             then (margXYPrefixLT p idx w).toReal * diffFn w else 0)) ≤
          (1 / thr) * ∑ u : X × Y × Transcript M, (c.q u).toReal * diffFn (g u) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have hmarg : (margXYPrefixLT c.q idx w).toReal =
            ∑ u ∈ Finset.univ.filter (fun u => g u = w), (c.q u).toReal := by
          rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
          exact Finset.sum_congr rfl fun u _ => by
            dsimp only [g]; by_cases h : (u.1, u.2.1, prefixLT u.2.2 idx) = w
            · simp only [h, ↓reduceIte]
            · have h' : w ≠ (u.1, u.2.1, prefixLT u.2.2 idx) := Ne.symm h; simp [h, h']
        by_cases hex : ∃ m, prefixLT m idx = w.2.2 ∧ stopLT w.1 w.2.1 m i
        · obtain ⟨m0, hm0_pre, hm0_st⟩ := hex
          simp only [show ∃ m, prefixLT m idx = w.2.2 ∧ stopLT w.1 w.2.1 m i from
            ⟨m0, hm0_pre, hm0_st⟩, ↓reduceIte]
          have hq_eq :
              (∑ u ∈ Finset.univ.filter (fun u => g u = w), (c.q u).toReal * diffFn (g u)) =
              (margXYPrefixLT c.q idx w).toReal * diffFn w := by
            rw [hmarg, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
          rw [hq_eq, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hge := hm0_st j1 (by dsimp [j1]; omega)
          rcases w with ⟨wx, wy, wpre⟩
          dsimp only at hm0_pre hge ⊢
          rw [← hm0_pre, hlt_eq p, hlt_eq c.q, one_div, inv_mul_eq_div, le_div_iff₀' hthr]
          exact hge
        · simp only [hex, ↓reduceIte]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      refine (hfib_p.trans hfib_q).trans (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hqu : u ∈ c.q.support
      · rw [hdiff_eq u (s2Ctx_supp c hqu)]
      · have hq0 : (c.q u).toReal = 0 := by
          rw [(c.q.apply_eq_zero_iff _).mpr hqu, ENNReal.toReal_zero]
        simp [hq0]
    have hsum_q : (∑ i : Fin (C - 1), ∑ u : X × Y × Transcript M, (c.q u).toReal *
          (1 / 2 * ∑ v : M ⟨i.val + 2, by omega⟩,
            |condMsgGivenX p ⟨i.val + 2, by omega⟩ u.1
                (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v) -
             condMsgGivenY p ⟨i.val + 2, by omega⟩ u.2.1
                (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v)|)) =
        (1 / 2 : ℝ) * ∑ u : X × Y × Transcript M, (c.q u).toReal *
          ∑ i : { i : Fin (C + 1) // 2 ≤ i.val }, ∑ v : M i.1,
            |condMsgGivenX p i.1 u.1 (Function.update u.2.2 i.1 v) -
             condMsgGivenY p i.1 u.2.1 (Function.update u.2.2 i.1 v)| := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (i : Fin (C - 1)) _ => ⟨⟨i.val + 2, by omega⟩, by dsimp; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by have hv := congrArg (fun z => z.1.val) h; dsimp at hv; omega))
        (fun j _ => ⟨⟨j.1.val - 2, by have := j.2; have := j.1.isLt; omega⟩,
          Finset.mem_univ _, Subtype.ext (Fin.ext (by have := j.2; dsimp; omega))⟩)
        (fun _ _ => by ring)
    calc
      _ ≤ ∑ i : Fin (C - 1), (1 / thr) * _ := Finset.sum_le_sum fun i _ => hper_q i
      _ = (1 / thr) * ((1 / 2 : ℝ) * _) := by rw [← Finset.mul_sum, hsum_q]
      _ ≤ (1 / thr) * ((1 / 2 : ℝ) * (8 * Real.sqrt ((C : ℝ) * c.Mval))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (lemma_pinsker_l1_bound c.hI c.hq_ub) (by norm_num)) (by positivity)
      _ = (4 / thr) * Real.sqrt ((C : ℝ) * c.Mval) := by ring
  calc
    _ ≤ (1 / (c.T_rep : ℝ)) * ((4 / thr) * Real.sqrt ((C : ℝ) * c.Mval)) := by
      refine (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans_le
        (hmarkov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      simp_rw [hper_i]; exact hsum_pq
    _ ≤ (2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t)) := by
      have hT_ge : (2 : ℝ) ^ (7 * c.t) * Real.sqrt ((C : ℝ) * c.Mval) ≤ (c.T_rep : ℝ) := by
        have hM_le : c.Mval ≤ c.M_eff := by
          dsimp [Sim2Ctx.Mval_eq, Sim2Ctx.M_eff_eq]; linarith [c.hI]
        have hsq : Real.sqrt ((C : ℝ) * c.Mval) ≤ Real.sqrt ((C : ℝ) * c.M_eff) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM_le (by positivity))
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (Nat.le_ceil _)
      have h1 : (4 / thr) * Real.sqrt ((C : ℝ) * c.Mval) ≤
          (c.T_rep : ℝ) * ((2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t))) := by
        have hpow_eq : (2 : ℝ) ^ (7 * c.t) * ((2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t))) =
            4 * (2 : ℝ) ^ (3 * c.t) := by
          have : (2 : ℝ) ^ (7 * c.t) * (2 : ℝ) ^ (-3 * c.t) * (2 : ℝ) ^ (-c.t) =
              (2 : ℝ) ^ (3 * c.t) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
          linarith
        have hthr_inv : 4 / thr = 4 * (2 : ℝ) ^ (3 * c.t) := by
          dsimp [thr]; rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]; ring_nf
        have hmul := mul_le_mul_of_nonneg_right hT_ge
          (show 0 ≤ (2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t)) by positivity)
        calc
          (4 / thr) * Real.sqrt ((C : ℝ) * c.Mval)
            = (4 * (2 : ℝ) ^ (3 * c.t)) * Real.sqrt ((C : ℝ) * c.Mval) := by rw [hthr_inv]
          _ = ((2 : ℝ) ^ (7 * c.t) * ((2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t)))) *
                Real.sqrt ((C : ℝ) * c.Mval) := by rw [hpow_eq]
          _ = ((2 : ℝ) ^ (7 * c.t) * Real.sqrt ((C : ℝ) * c.Mval)) *
                ((2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t))) := by ring
          _ ≤ (c.T_rep : ℝ) * ((2 : ℝ) ^ (-3 * c.t) * (4 * (2 : ℝ) ^ (-c.t))) := hmul
      rw [one_div, inv_mul_le_iff₀ hT_pos]; exact h1

/-- Per-transcript lower bound on `s2E` for `(x, y, m) ∈ setR ∩ p.support`. -/
theorem s2E_prob_aux (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (m : Transcript M)
    (hmem : (x, y, m) ∈ setR p (by omega : 0 < C) I c.Mval 16 ∩ p.support) :
    (1 - ((c.T_rep : ℝ) + 2) * c.ε) * (p (x, y, m)).toReal - s2BadMistakes c x y m ≤
    (margXY p (x, y)).toReal *
      ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
        @ite _ (s2TrueM c x y m0 r1 ρ = m ∧
          s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩)) (Classical.propDecidable _)
              ((margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
          ((s2NuRho c ρ).toReal * (s2NuTau c ωτ).toReal))) (0) := by
  classical
  rcases hmem with ⟨hR, hpm⟩
  have hpos := marg_pos_of_mem_support hpm
  have hmatch1 : (margXY p (x, y)).toReal *
      (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
        if s2TrueM c x y m0 r1 ρ = m ∧
          c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
        then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) ≤
      c.ε * (p (x, y, m)).toReal := by
    let idx1 : Fin (C + 1) := ⟨1, by omega⟩
    have hpx : 0 < (margXPrefixLT p idx1 (x, prefixLT m idx1)).toReal :=
      lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (by rw [margXPrefixLT_eq_map]
            exact PMF.le_map_apply p (fun u => (u.1, prefixLT u.2.2 idx1)) (x, y, m)))
    have hpy : 0 < (margYPrefixLT p idx1 (y, prefixLT m idx1)).toReal :=
      lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (by rw [margYPrefixLT_eq_map]
            exact PMF.le_map_apply p (fun u => (u.2.1, prefixLT u.2.2 idx1)) (x, y, m)))
    have hpre1 : prefixLT (sim2TransOfBits hC hM (m 0) (Classical.arbitrary _) (fun _ => false))
        ⟨1, by omega⟩ = prefixLT m ⟨1, by omega⟩ := by
      funext ⟨j, hj⟩; have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0; rfl
    have hm_iff : ∀ m0 r1 ρ, s2TrueM c x y m0 r1 ρ = m ↔
        m0 = m 0 ∧ c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ ∧
        ∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
          (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i := by
      intro m0 r1 ρ; constructor
      · intro h
        have h0 : m0 = m 0 := by
          have := congrFun h 0; dsimp [s2TrueM_eq, sim2TransOfBits_apply] at this; exact this
        subst h0
        have h1 : c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ := by
          have := congrFun h ⟨1, by omega⟩; dsimp [s2TrueM_eq,
            sim2TransOfBits_apply] at this; exact this
        refine ⟨rfl, h1, fun i => ?_⟩
        have hb : sim2Build hC hM (m 0) (c.pkg1.outA (x, m 0) r1)
            (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) = sim2BitsOfTrans hM m := by
          conv_rhs => rw [← h]
          exact (sim2BitsOfTrans_transOfBits hC hM _ _ _).symm
        have hrule := sim2Build_eq_rule hC hM (m 0) (c.pkg1.outA (x, m 0) r1)
          (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) i
        rw [hb, h1, sim2PrefixOfBits_bitsOfTrans] at hrule; exact hrule.symm
      · rintro ⟨rfl, h1, hall⟩
        dsimp only [s2TrueM_eq]
        have hbuild : sim2Build hC hM (m 0) (c.pkg1.outA (x, m 0) r1)
            (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) = sim2BitsOfTrans hM m := by
          funext i
          induction hn : i.val using Nat.strong_induction_on generalizing i with
          | ind n ih =>
            subst hn; rw [sim2Build_eq_rule]
            have hpre : sim2PrefixOfBits hC hM (m 0) (c.pkg1.outA (x, m 0) r1)
                (sim2Build hC hM (m 0) (c.pkg1.outA (x, m 0) r1)
                  (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ))) i =
                prefixLT m ⟨i.val + 2, by omega⟩ := by
              rw [← sim2PrefixOfBits_bitsOfTrans hC hM m i, h1]
              exact sim2PrefixOfBits_eq_of_lt hC hM _ _ _ _ i fun j hj => by
                rw [← h1]; exact ih j.val hj j rfl
            rw [hpre]; exact hall i
        rw [hbuild, h1, sim2TransOfBits_bitsOfTrans]
    have hpkg := c.pkg1.hmatch (x, m 0) (y, m 0) (m ⟨1, by omega⟩)
    rw [PMF.toOuterMeasure_apply_toReal] at hpkg
    dsimp only at hpkg
    have hu_pos :
        0 < (condPMFX p idx1 x (prefixLT m idx1) (m idx1)).toReal := by
      rw [condPMFX_apply_toReal p idx1 x m hpx]; simp_rw [condMsgGivenX_eq_div]
      exact div_pos (lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (by rw [margXPrefixLE_eq_map]
            exact PMF.le_map_apply p (fun u => (u.1, prefixLE u.2.2 idx1)) (x, y, m)))) hpx
    have hmax0 : max 0 (1 - (2 : ℝ) ^ (6 * ((α * I + 1) + 16 * I)) *
        (condPMFY p ⟨1, by omega⟩ y (prefixLT m ⟨1, by omega⟩) (m ⟨1, by omega⟩)).toReal /
        (condPMFX p ⟨1, by omega⟩ x (prefixLT m ⟨1, by omega⟩) (m ⟨1, by omega⟩)).toReal) = 0 := by
      rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hu_pos, one_mul]
      rw [condPMFX_apply_toReal p _ x m hpx, condPMFY_apply_toReal p _ y m hpy]
      exact hR
    rw [hpre1, hmax0, add_zero] at hpkg
    have hfac_bad : (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if s2TrueM c x y m0 r1 ρ = m ∧
            c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
        (margM0 p (m 0)).toReal *
          (∑ r1 : c.pkg1.R,
            if c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ ∧
              c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠ some (m ⟨1, by omega⟩)
            then (c.pkg1.ρ r1).toReal else 0) *
          (∑ ρ : s2Rho c, if ∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
            (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i
            then (s2NuRho c ρ).toReal else 0) := by
      rw [Finset.sum_eq_single (m 0)]
      · have hstep_b : ∀ r1 ρ, (if s2TrueM c x y (m 0) r1 ρ = m ∧
            c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠ some (c.pkg1.outA (x, m 0) r1)
            then (margM0 p (m 0)).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
            (margM0 p (m 0)).toReal *
              ((if c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ ∧
                  c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠ some (m ⟨1, by omega⟩)
                then (c.pkg1.ρ r1).toReal else 0) *
               (if ∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
                  (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i
                then (s2NuRho c ρ).toReal else 0)) := by
          intro r1 ρ
          by_cases htm : s2TrueM c x y (m 0) r1 ρ = m
          · obtain ⟨_, h1, h3⟩ := (hm_iff (m 0) r1 ρ).mp htm
            simp only [htm, h1, h3, implies_true, true_and, ↓reduceIte]
            by_cases h2 : c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠
                some (m ⟨1, by omega⟩) <;> simp [h2]
          · simp only [htm, false_and, ↓reduceIte]
            by_cases h1 : c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩
            · have hn3 : ¬∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
                  (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i :=
                fun h3 => htm ((hm_iff (m 0) r1 ρ).mpr ⟨rfl, h1, h3⟩)
              simp [hn3]
            · simp [h1]
        rw [Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun ρ _ => hstep_b r1 ρ]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
      · intro m0 _ hm0; refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun ρ _ => ?_
        have hne : s2TrueM c x y m0 r1 ρ ≠ m := fun h => hm0 ((hm_iff m0 r1 ρ).mp h).1
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hfac_tot : (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if s2TrueM c x y m0 r1 ρ = m
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
        (margM0 p (m 0)).toReal *
          (condPMFX p ⟨1, by omega⟩ x (prefixLT m ⟨1, by omega⟩) (m ⟨1, by omega⟩)).toReal *
          (∑ ρ : s2Rho c, if ∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
            (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i
            then (s2NuRho c ρ).toReal else 0) := by
      rw [Finset.sum_eq_single (m 0)]
      · have hstep_t : ∀ r1 ρ, (if s2TrueM c x y (m 0) r1 ρ = m
            then (margM0 p (m 0)).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) =
            (margM0 p (m 0)).toReal *
              ((if c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ then (c.pkg1.ρ r1).toReal else 0) *
               (if ∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
                  (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i
                then (s2NuRho c ρ).toReal else 0)) := by
          intro r1 ρ
          by_cases htm : s2TrueM c x y (m 0) r1 ρ = m
          · obtain ⟨_, h1, h3⟩ := (hm_iff (m 0) r1 ρ).mp htm
            simp [htm, h1, h3]
          · simp only [htm, ↓reduceIte]
            by_cases h1 : c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩
            · have hn3 : ¬∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ) i
                  (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i :=
                fun h3 => htm ((hm_iff (m 0) r1 ρ).mpr ⟨rfl, h1, h3⟩)
              simp [hn3]
            · simp [h1]
        rw [Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun ρ _ => hstep_t r1 ρ]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        have hout := c.pkg1.hdist (x, m 0) (m ⟨1, by omega⟩); rw [hpre1] at hout
        have hout' : (∑ r1 : c.pkg1.R,
            if c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ then (c.pkg1.ρ r1).toReal else 0) =
            (condPMFX p ⟨1, by omega⟩ x (prefixLT m ⟨1, by omega⟩) (m ⟨1, by omega⟩)).toReal := by
          rw [← hout, PMF.map_apply_toReal]
          exact Finset.sum_congr rfl fun r1 _ => by
            by_cases h : c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩
            · simp [h]
            · have h' : m ⟨1, by omega⟩ ≠ c.pkg1.outA (x, m 0) r1 := Ne.symm h; simp [h, h']
        rw [hout']; ring
      · intro m0 _ hm0; refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun ρ _ => ?_
        have hne : s2TrueM c x y m0 r1 ρ ≠ m := fun h => hm0 ((hm_iff m0 r1 ρ).mp h).1
        simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have htd : (margXY p (x, y)).toReal *
        (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if s2TrueM c x y m0 r1 ρ = m then
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
          else 0) = (p (x, y, m)).toReal :=
      (congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans (s2TrueM_dist c x y m)
    rw [hfac_bad, ← htd, hfac_tot]
    have hpkg' : (∑ r1 : c.pkg1.R,
          if c.pkg1.outA (x, m 0) r1 = m ⟨1, by omega⟩ ∧
            c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) ≠ some (m ⟨1, by omega⟩)
          then (c.pkg1.ρ r1).toReal else 0) ≤
        c.ε * (condPMFX p ⟨1, by omega⟩ x (prefixLT m ⟨1, by omega⟩) (m ⟨1, by omega⟩)).toReal := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun r1 _ => ?_)) hpkg
      simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
    have hρ_nn : 0 ≤ ∑ ρ : s2Rho c, if ∀ i : Fin (C - 1), sim2TrueRule (s2RuleA c x ρ)
        (s2RuleB c y ρ) i (prefixLT m ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m i
        then (s2NuRho c ρ).toReal else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpkg' (ENNReal.toReal_nonneg (a := margM0 p (m 0)))) hρ_nn
    have hmul2 := mul_le_mul_of_nonneg_left hmul (ENNReal.toReal_nonneg (a := margXY p (x, y)))
    linarith
  have htau_ok : ∀ m0 r1 ρ,
      c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some (c.pkg1.outA (x, m0) r1) →
      (Finset.univ.filter fun i : Fin (C - 1) =>
        sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
          true).card ≤ c.T_rep →
      1 - ((c.T_rep : ℝ) + 1) * c.ε ≤
        ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
          (if s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0) := by
    intro m0 r1 ρ hB1 hmis
    let m1 := c.pkg1.outA (x, m0) r1
    have hper_s : ∀ s : Fin (c.T_rep + 1),
        (∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
          (if let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
              (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2
           then (1 : ℝ) else 0)) ≤ c.ε := by
      intro s
      let eT : s2Tau c ≃ c.Ω_τ × ({ j : Fin (c.T_rep + 1) // j ≠ s } → c.Ω_τ) :=
        { toFun := fun ωτ => (ωτ s, fun j => ωτ j.1)
          invFun := fun z j => if hj : j = s then z.1 else z.2 ⟨j, hj⟩
          left_inv := fun ωτ => funext fun j => by by_cases hj : j = s <;> simp [hj]
          right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
      rw [← eT.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      let ν_rest : PMF ({ j : Fin (c.T_rep + 1) // j ≠ s } → c.Ω_τ) := PMF.pi fun _ => c.ν_τ
      have hprod_eq : ∀ u rest, (s2NuTau c (eT.symm (u, rest))).toReal =
          (c.ν_τ u).toReal * (ν_rest rest).toReal := fun u rest => by
        simp only [s2NuTau_eq, ν_rest, PMF.pi_apply, ENNReal.toReal_prod, eT, Equiv.coe_fn_symm_mk]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        simp only [↓reduceDIte]; congr 1
        have her : (Finset.univ : Finset (Fin (c.T_rep + 1))).erase s =
            (Finset.univ : Finset { j : Fin (c.T_rep + 1) // j ≠ s }).map
              ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext x; simp [Finset.mem_erase]
        rw [her, Finset.prod_map]
        exact Finset.prod_congr rfl fun j _ => by simp [j.2]
      obtain ⟨u0, _⟩ := c.ν_τ.support_nonempty
      have hst_ind : ∀ u rest,
          s2LoopState c m0 m1 ρ (eT.symm (u, rest)) x y s.val (by omega) =
          s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega) := fun u rest =>
        s2LoopState_indep c m0 m1 ρ x y s.val (by omega) _ _ fun j hj => by
          have hne : j ≠ s := fun hc => by subst hc; omega
          simp [eT, hne]
      calc
        _ = ∑ rest, (ν_rest rest).toReal *
              ∑ u : c.Ω_τ, (c.ν_τ u).toReal *
                (if let st := s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)
                    (c.proto_τ u).run st.1 st.2 ≠ firstDiff st.1 st.2
                 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun rest _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [hprod_eq, hst_ind u rest]; simp only [eT, Equiv.coe_fn_symm_mk, ↓reduceDIte]; ring
        _ ≤ ∑ rest, (ν_rest rest).toReal * c.ε := by
          refine Finset.sum_le_sum fun rest _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have he := c.hτ_err
            (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).1
            (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).2
          rw [PMF.toOuterMeasure_apply_toReal] at he
          simp only [Set.mem_ofPred_eq] at he
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) he
          by_cases hu : (c.proto_τ u).run
              (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).1
              (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).2 ≠
              firstDiff (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).1
                (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).2 <;> simp [hu]
        _ = c.ε := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    have hcomp : (∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
          (if s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0)) +
        (∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
          (if ¬s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0)) = 1 := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← PMF.sum_toReal (s2NuTau c)]
      exact Finset.sum_congr rfl fun ωτ _ => by split_ifs <;> simp
    have hbad : (∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
          (if ¬s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0)) ≤ ((c.T_rep : ℝ) + 1) * c.ε := by
      calc
        _ ≤ ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
              ∑ s : Fin (c.T_rep + 1),
                (if let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
                    (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2
                 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun ωτ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hE : s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
              fun _ => ⟨0, s2H_pos c⟩)
          · simp only [hE, not_true_eq_false, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
          · simp only [hE, not_false_eq_true, ↓reduceIte]
            have hex : ∃ s : Fin (c.T_rep + 1),
                let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
                (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2 := by
              by_contra hall
              have hall' : ∀ s : Fin (c.T_rep + 1),
                  let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
                  (c.proto_τ (ωτ s)).run st.1 st.2 = firstDiff st.1 st.2 :=
                fun s => not_ne_iff.mp (fun hne => hall ⟨s, hne⟩)
              exact hE ⟨hB1, s2LoopEval_ok_of_state c m0 m1 ρ ωτ x y hall' hmis⟩
            obtain ⟨s0, hs0⟩ := hex
            exact (Finset.single_le_sum (f := fun s : Fin (c.T_rep + 1) =>
              if let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
                 (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2 then (1 : ℝ) else 0)
              (fun _ _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ s0)).trans'
              (by simp [hs0])
        _ = ∑ s : Fin (c.T_rep + 1), ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal * _ := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ _s : Fin (c.T_rep + 1), c.ε := Finset.sum_le_sum fun s _ => hper_s s
        _ = ((c.T_rep : ℝ) + 1) * c.ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    linarith
  have hcomb_pt : (margXY p (x, y)).toReal *
      ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
        (if s2TrueM c x y m0 r1 ρ = m then
          (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
            ((1 - ((c.T_rep : ℝ) + 1) * c.ε) -
              (if c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
               then (1 : ℝ) else 0) -
              (if c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
                sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                  true).card then (1 : ℝ) else 0))
         else 0) ≤
      (margXY p (x, y)).toReal *
        ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
          if s2TrueM c x y m0 r1 ρ = m ∧
            s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
              fun _ => ⟨0, s2H_pos c⟩)
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
            ((s2NuRho c ρ).toReal * (s2NuTau c ωτ).toReal))
          else 0 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m0 _ =>
      Finset.sum_le_sum fun r1 _ => Finset.sum_le_sum fun ρ _ => ?_) ENNReal.toReal_nonneg
    by_cases hm : s2TrueM c x y m0 r1 ρ = m
    · simp only [hm, true_and, ↓reduceIte]
      have hfactor : (∑ ωτ : s2Tau c,
            if s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
              fun _ => ⟨0, s2H_pos c⟩)
            then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
              ((s2NuRho c ρ).toReal * (s2NuTau c ωτ).toReal)) else 0) =
          (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
            (∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
              (if s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
                fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ωτ _ => ?_; split_ifs <;> ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hB1 : c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) =
          some (c.pkg1.outA (x, m0) r1)
      · by_cases hmis : c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
            sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
              true).card
        · simp only [hB1, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero, hmis]
          have hnn : 0 ≤ ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
              (if s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
                fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
          have hε_nn : 0 ≤ ((c.T_rep : ℝ) + 1) * c.ε := by have := (s2Eps_pos c).le; positivity
          linarith
        · simp only [hB1, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero, hmis]
          exact htau_ok m0 r1 ρ hB1 (not_lt.mp hmis)
      · simp only [hB1, ne_eq, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
            (if s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
              fun _ => ⟨0, s2H_pos c⟩) then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
        have h1 : (if c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
              sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                true).card then (1 : ℝ) else 0) ≥ 0 := by split_ifs <;> norm_num
        have hε_nn : 0 ≤ ((c.T_rep : ℝ) + 1) * c.ε := by have := (s2Eps_pos c).le; positivity
        linarith
    · simp only [hm, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
  have hsplit_lhs : (margXY p (x, y)).toReal *
      ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
        (if s2TrueM c x y m0 r1 ρ = m then
          (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
            ((1 - ((c.T_rep : ℝ) + 1) * c.ε) -
              (if c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
               then (1 : ℝ) else 0) -
              (if c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
                sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                  true).card then (1 : ℝ) else 0))
         else 0) =
      (1 - ((c.T_rep : ℝ) + 1) * c.ε) * (p (x, y, m)).toReal -
      (margXY p (x, y)).toReal *
        (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if s2TrueM c x y m0 r1 ρ = m ∧
            c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) -
      s2BadMistakes c x y m := by
    have htd : (margXY p (x, y)).toReal *
        (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if s2TrueM c x y m0 r1 ρ = m then
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal)
          else 0) = (p (x, y, m)).toReal :=
      (congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans (s2TrueM_dist c x y m)
    have hbad_eq : s2BadMistakes c x y m = (margXY p (x, y)).toReal *
        (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c,
          if s2TrueM c x y m0 r1 ρ = m ∧
            c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
              sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                true).card
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) := by
      unfold s2BadMistakes
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)
    rw [← htd, hbad_eq]
    have h1 : ∀ m0 r1 ρ, (if s2TrueM c x y m0 r1 ρ = m then
          (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) *
            ((1 - ((c.T_rep : ℝ) + 1) * c.ε) -
              (if c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
               then (1 : ℝ) else 0) -
              (if c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
                sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                  true).card then (1 : ℝ) else 0))
         else 0) =
        (1 - ((c.T_rep : ℝ) + 1) * c.ε) *
          (if s2TrueM c x y m0 r1 ρ = m then
            (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) -
        (if s2TrueM c x y m0 r1 ρ = m ∧
            c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1)
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) -
        (if s2TrueM c x y m0 r1 ρ = m ∧
            c.T_rep < (Finset.univ.filter fun i : Fin (C - 1) =>
              sim2Mistake hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ) (s2RuleB c y ρ) i =
                true).card
          then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * (s2NuRho c ρ).toReal) else 0) := by
      intro m0 r1 ρ
      by_cases hm : s2TrueM c x y m0 r1 ρ = m
      · simp only [hm, true_and, ↓reduceIte]; split_ifs <;> ring
      · simp [hm]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hsplit_lhs] at hcomb_pt
  have hring : (1 - ((c.T_rep : ℝ) + 2) * c.ε) * (p (x, y, m)).toReal =
      (1 - ((c.T_rep : ℝ) + 1) * c.ε) * (p (x, y, m)).toReal - c.ε * (p (x, y, m)).toReal := by
    ring
  have hrhs : (margXY p (x, y)).toReal *
      (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
        @ite _ (s2TrueM c x y m0 r1 ρ = m ∧
          s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩)) (Classical.propDecidable _)
          ((margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
            ((s2NuRho c ρ).toReal * (s2NuTau c ωτ).toReal))) (0)) =
      (margXY p (x, y)).toReal *
      (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
        if s2TrueM c x y m0 r1 ρ = m ∧
          s2E c x y (m0, r1, ρ, ωτ, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, s2H_pos c⟩)
        then (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal *
          ((s2NuRho c ρ).toReal * (s2NuTau c ωτ).toReal))
        else 0) :=
    congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)
  rw [hrhs]; linarith

end SimGeneralProb

end Papers.arxiv_2312_03076
