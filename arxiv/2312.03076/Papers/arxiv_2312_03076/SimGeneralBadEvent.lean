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
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Simulation Bad-Event Probability Bound (`sim-2.tex`)

Proves the bad-event upper bound `s2Bad_le` on `s2G ∧ ¬s2Good` for the general simulation
protocol `s2DetProto` of Section 6 (`sim-2.tex`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimGeneralBadEvent

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

/-- `Fintype` instance for `c.Ω_ρ i`. -/
local instance instFΩρ_bad (c : Sim2Ctx hC hM p f α I) (i : Fin (C - 1)) : Fintype (c.Ω_ρ i) :=
  c.instFΩρ i
/-- `Fintype` instance for `c.Ω_τ`. -/
local instance instFΩτ_bad (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_τ := c.instFΩτ
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA_bad (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηA := c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB_bad (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηB := c.instFΩηB
/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1_bad (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.R := c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1_bad (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.Msg := c.pkg1.instFMsg

/-- Union bound on the bad event `s2G ∧ ¬s2Good`. -/
theorem s2Bad_le (c : Sim2Ctx hC hM p f α I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : s2Omega c, (s2Nu c ω).toReal *
        (@ite _ (s2G c xy.1 xy.2 ω ∧
          ¬s2Good c xy.1 xy.2 ω) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
    ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε := by
  classical
  have hε0 : 0 < c.ε := s2Eps_pos c
  have hH_ge : 1 / c.ε ≤ (c.H : ℝ) := by
    dsimp [Sim2Ctx.H_eq]; push_cast; linarith [Nat.le_ceil (1 / c.ε)]
  have hKr_nn : 0 ≤ c.K_ratio := (s2Kr_pos c).le
  obtain ⟨ηA0, _⟩ := c.ν_ηA.support_nonempty
  obtain ⟨ηB0, _⟩ := c.ν_ηB.support_nonempty
  have hsplit_pt : ∀ x y ω,
      (if s2G c x y ω ∧ ¬s2Good c x y ω then (1 : ℝ) else 0) ≤
        (if c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠
              some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
            c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠ none
         then 1 else 0) +
        (if s2G c x y ω ∧
            c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) =
              some (c.pkg1.outA (x, ω.1) ω.2.1) ∧ ¬s2E c x y ω
         then 1 else 0) +
        (if s2G c x y ω ∧ s2E c x y ω ∧
            ((x, y, s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) ∉ setS c.g₁ c.g₂ I c.Mval 16 ∨
             ¬s2Z c x y ω)
         then 1 else 0) := by
    intro x y ω
    by_cases hG : s2G c x y ω
    · by_cases hB1 : c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) =
          some (c.pkg1.outA (x, ω.1) ω.2.1)
      · by_cases hE : s2E c x y ω
        · by_cases hSZ :
              (x, y, s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∧
              s2Z c x y ω
          · have hQ : s2Q c x y ω := by
              rcases ω with ⟨m0, r1, ρ, ωτ, ηA, ηB, h⟩
              simp only [s2G_iff] at hG
              rw [s2OutOpt_of_E c x y m0 r1 ρ ωτ ηA ηB h hE, s2VerifyOpt_eq] at hG
              set m := s2TrueM c x y m0 r1 ρ
              by_cases h1 : 0 < c.g₁ x m ∧ c.accηA (x, m) ηA = true
              · simp only [h1, and_self, ↓reduceIte] at hG
                by_cases h2 : 0 < c.g₂ y m
                · simp only [h2, ↓reduceIte] at hG
                  have hS_val : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) +
                      Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio := by
                    have hKr : c.K_ratio = 3 * (c.Mval + 16 * I) / I := by
                      dsimp [Sim2Ctx.K_ratio_eq, Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; ring
                    rw [hKr]; exact hSZ.1
                  have hcands : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                      evalHash (s2H_pos c) h z =
                        evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))) =
                      {Int.ceil (Real.logb 2 (c.g₁ x m))} := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
                    constructor
                    · rintro ⟨hz_c, _, hz_h⟩; by_contra hne; exact hSZ.2 z hz_c hne hz_h
                    · rintro rfl; exact ⟨abs_le_implies_mem_candZ hS_val, hS_val, rfl⟩
                  have hcard1 : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                      evalHash (s2H_pos c) h z =
                        evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).card = 1 := by
                    rw [hcands, Finset.card_singleton]
                  simp only [hcard1, ↓reduceDIte] at hG
                  have hmin : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                      evalHash (s2H_pos c) h z =
                        evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).min'
                      (Finset.card_pos.mp (by omega)) = Int.ceil (Real.logb 2 (c.g₁ x m)) := by
                    simp only [hcands, Finset.min'_singleton]
                  rw [hmin] at hG
                  have h3 : c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true := by
                    by_contra hc; simp [hc] at hG
                  exact ⟨h1.1, h2, h1.2, h3⟩
                · simp [h2] at hG
              · simp [h1] at hG
            have hGd : s2Good c x y ω := ⟨hE, hSZ.1, hQ, hSZ.2⟩
            simp only [hGd, not_true_eq_false, and_false, ↓reduceIte]; positivity
          · rw [not_and_or] at hSZ
            simp only [hG, hE, hSZ, and_self, ↓reduceIte]
            split_ifs <;> linarith
        · simp only [hG, hB1, hE, not_false_eq_true, and_self, ↓reduceIte]
          split_ifs <;> linarith
      · have hnone : c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠ none := by
          intro hc; simp only [s2G_iff, s2OutOpt_eq] at hG; rw [hc] at hG; simp at hG
        simp only [hB1, hnone, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        split_ifs <;> linarith
    · simp only [hG, false_and, ↓reduceIte]; positivity
  -- Term 1: round-1 error `≤ c.ε`.
  have hterm1 : ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : s2Omega c, (s2Nu c ω).toReal *
        (if c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠
              some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧
            c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠ none
         then (1 : ℝ) else 0) ≤ c.ε := by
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
        (∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠
                some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
              c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) ≠ none
           then (1 : ℝ) else 0)) ≤ c.ε := fun x y => by
      rw [sum_s2Omega]; dsimp only
      simp only [s2Nu_apply, mul_assoc, ← Finset.mul_sum]
      have htail : ∀ m0 r1,
          (∑ i_1 : s2Rho c, (s2NuRho c i_1).toReal * ∑ i_2 : s2Tau c, (s2NuTau c i_2).toReal *
            ∑ i_3 : c.Ω_ηA, (c.ν_ηA i_3).toReal * ∑ i_4 : c.Ω_ηB, (c.ν_ηB i_4).toReal *
              ∑ i_5 : s2Hash c, (s2NuHash c i_5).toReal *
                if c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠
                      some (c.pkg1.outA (x, m0) r1) ∧
                    c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ none
                then (1 : ℝ) else 0) =
          if c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ some (c.pkg1.outA (x, m0) r1) ∧
              c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) ≠ none then (1 : ℝ) else 0 := by
        intro m0 r1
        simp only [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      simp_rw [htail]
      exact (Finset.sum_le_sum fun m0 _ => mul_le_mul_of_nonneg_left (hinner x y m0)
        ENNReal.toReal_nonneg).trans
        (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal (margM0 p), one_mul]))
    exact (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hdrop xy.1 xy.2)
      ENNReal.toReal_nonneg).trans
      (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal (margXY p), one_mul]))
  -- Term 2: `firstDiff` error over `T_rep + 1` steps `≤ (T_rep + 1) * c.ε`.
  have hterm2 : ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : s2Omega c, (s2Nu c ω).toReal *
        (if s2G c xy.1 xy.2 ω ∧
            c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) =
              some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧ ¬s2E c xy.1 xy.2 ω
         then (1 : ℝ) else 0) ≤ ((c.T_rep : ℝ) + 1) * c.ε := by
    have hdrop : ∀ x y, (∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if s2G c x y ω ∧
              c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) =
                some (c.pkg1.outA (x, ω.1) ω.2.1) ∧ ¬s2E c x y ω
           then (1 : ℝ) else 0)) ≤ ((c.T_rep : ℝ) + 1) * c.ε := fun x y => by
      have hle_indep : ∀ m0 r1 ρ ωτ ηA ηB h,
          (if s2G c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧
              c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) =
                some (c.pkg1.outA (x, m0) r1) ∧
              ¬s2E c x y (m0, r1, ρ, ωτ, ηA, ηB, h) then (1 : ℝ) else 0) ≤
          (if (let m1 := c.pkg1.outA (x, m0) r1
               c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some m1 ∧
               (s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
                 (sim2Build hC hM m0 m1 (s2RuleA c x ρ))
                 (sim2Build hC hM m0 m1 (s2RuleB c y ρ))).2.2 = none ∧
               ¬s2E c x y (m0, r1, ρ, ωτ, ηA0, ηB0, fun _ => ⟨0, s2H_pos c⟩))
           then (1 : ℝ) else 0) := by
        intro m0 r1 ρ ωτ ηA ηB h
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2; refine ⟨h1.2.1, ?_, h1.2.2⟩
          have hG := h1.1; simp only [s2G_iff,
            s2OutOpt_eq] at hG; rw [h1.2.1] at hG; simp only at hG
          cases hrn : (s2LoopEval c m0 (c.pkg1.outA (x, m0) r1) (c.pkg1.outA (x, m0) r1) ρ ωτ x y
            c.T_rep le_rfl _ _).2.2
          · rfl
          · rw [hrn] at hG; simp at hG
        · exact zero_le_one
        · exact le_rfl
      have hpt_τ' : ∀ m0 r1 ρ,
          (∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
            (if (let m1 := c.pkg1.outA (x, m0) r1
                 c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some m1 ∧
                 (s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
                   (sim2Build hC hM m0 m1 (s2RuleA c x ρ))
                   (sim2Build hC hM m0 m1 (s2RuleB c y ρ))).2.2 = none ∧
                 ¬s2E c x y (m0, r1, ρ, ωτ, ηA0, ηB0, fun _ => ⟨0, s2H_pos c⟩))
             then (1 : ℝ) else 0)) ≤ ((c.T_rep : ℝ) + 1) * c.ε := by
        intro m0 r1 ρ
        let m1 := c.pkg1.outA (x, m0) r1
        have hsub : ∀ ωτ : s2Tau c,
            (c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some m1 ∧
             (s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
               (sim2Build hC hM m0 m1 (s2RuleA c x ρ))
               (sim2Build hC hM m0 m1 (s2RuleB c y ρ))).2.2 = none ∧
             ¬s2E c x y (m0, r1, ρ, ωτ, ηA0, ηB0, fun _ => ⟨0, s2H_pos c⟩)) →
            ∃ s : Fin (c.T_rep + 1),
              let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
              (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2 :=
          fun ωτ ⟨hB1, hnone, hnE⟩ =>
            s2LoopEval_fail_exists c m0 m1 ρ ωτ x y hnone fun ⟨h1, h2⟩ => hnE ⟨hB1, h1, h2, hnone⟩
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
            simp only [s2NuTau_eq, ν_rest, PMF.pi_apply, ENNReal.toReal_prod, eT,
              Equiv.coe_fn_symm_mk]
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
              rw [hprod_eq, hst_ind u rest]
              simp only [eT, Equiv.coe_fn_symm_mk, ↓reduceDIte]; ring
            _ ≤ ∑ rest, (ν_rest rest).toReal * c.ε := by
              refine Finset.sum_le_sum fun rest _ => mul_le_mul_of_nonneg_left ?_
                ENNReal.toReal_nonneg
              have he := c.hτ_err
                (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).1
                (s2LoopState c m0 m1 ρ (eT.symm (u0, rest)) x y s.val (by omega)).2
              rw [PMF.toOuterMeasure_apply_toReal] at he
              simp only [Set.mem_ofPred_eq] at he
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) he
              rw [mul_ite, mul_one, mul_zero]; split_ifs <;> rfl
            _ = c.ε := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
        calc
          _ ≤ ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal *
                ∑ s : Fin (c.T_rep + 1),
                  (if let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
                      (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2
                   then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun ωτ _ =>
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with hcond
            · obtain ⟨s0, hs0⟩ := hsub ωτ hcond
              exact (Finset.single_le_sum (f := fun s : Fin (c.T_rep + 1) =>
                if let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
                   (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2 then (1 : ℝ) else 0)
                (fun _ _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ s0)).trans'
                (by simp [hs0])
            · exact Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
          _ = ∑ s : Fin (c.T_rep + 1), ∑ ωτ : s2Tau c, (s2NuTau c ωτ).toReal * _ := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          _ ≤ ∑ _s : Fin (c.T_rep + 1), c.ε := Finset.sum_le_sum fun s _ => hper_s s
          _ = ((c.T_rep : ℝ) + 1) * c.ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rw [sum_s2Omega]
      refine (Finset.sum_le_sum fun m0 _ => Finset.sum_le_sum fun r1 _ =>
        Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun ωτ _ =>
        Finset.sum_le_sum fun ηA _ => Finset.sum_le_sum fun ηB _ =>
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hle_indep m0 r1 ρ ωτ ηA ηB h)
          ENNReal.toReal_nonneg).trans ?_
      simp only [s2Nu_apply, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal,
        one_mul]
      refine (Finset.sum_le_sum fun m0 _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r1 _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hpt_τ' m0 r1 ρ)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans (le_of_eq ?_)
      simp only [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    exact (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hdrop xy.1 xy.2)
      ENNReal.toReal_nonneg).trans
      (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal (margXY p), one_mul]))
  -- Term 3: hash collision on `S^c ∨ ¬Z` `≤ (6 * c.t + 3) * c.ε`.
  have hterm3 : ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : s2Omega c, (s2Nu c ω).toReal *
        (if s2G c xy.1 xy.2 ω ∧ s2E c xy.1 xy.2 ω ∧
            ((xy.1, xy.2, s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) ∉ setS c.g₁ c.g₂ I c.Mval 16 ∨
             ¬s2Z c xy.1 xy.2 ω)
         then (1 : ℝ) else 0) ≤ (6 * c.t + 3) * c.ε := by
    have hpt_h : ∀ x y m0 r1 ρ ωτ ηA ηB,
        (∑ h : s2Hash c, (s2NuHash c h).toReal *
          (if s2G c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧ s2E c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧
              ((x, y, s2TrueM c x y m0 r1 ρ) ∉ setS c.g₁ c.g₂ I c.Mval 16 ∨
               ¬s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h))
           then (1 : ℝ) else 0)) ≤ (6 * c.t + 3) * c.ε := by
      intro x y m0 r1 ρ ωτ ηA ηB
      set m := s2TrueM c x y m0 r1 ρ
      set z1 := Int.ceil (Real.logb 2 (c.g₁ x m))
      have hsub : ∀ h : s2Hash c,
          (s2G c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧ s2E c x y (m0, r1, ρ, ωτ, ηA, ηB, h) ∧
            ((x, y, m) ∉ setS c.g₁ c.g₂ I c.Mval 16 ∨
             ¬s2Z c x y (m0, r1, ρ, ωτ, ηA, ηB, h))) →
          ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
            z ≠ z1 ∧ evalHash (s2H_pos c) h z = evalHash (s2H_pos c) h z1 := by
        intro h ⟨hG, hE, hor⟩
        rcases hor with hnS | hnZ
        · simp only [s2G_iff] at hG
          rw [s2OutOpt_of_E c x y m0 r1 ρ ωτ ηA ηB h hE] at hG
          change (s2VerifyOpt c x y ηA ηB h m m).isSome = true at hG
          rw [s2VerifyOpt_eq] at hG
          by_cases h1 : 0 < c.g₁ x m ∧ c.accηA (x, m) ηA = true
          · simp only [h1, and_self, ↓reduceIte] at hG
            by_cases h2 : 0 < c.g₂ y m
            · simp only [h2, ↓reduceIte] at hG
              let cands := (candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
                |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
                evalHash (s2H_pos c) h z = evalHash (s2H_pos c) h z1
              have hcard1 : cands.card = 1 := by by_contra hc; simp [cands, z1, hc] at hG
              obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hcard1
              have hfilt := Finset.mem_filter.mp (hz0 ▸ Finset.mem_singleton_self z0)
              have hne : z0 ≠ z1 := fun heq => hnS (by
                simp only [mem_setS]
                have hKr : 3 * (c.Mval + 16 * I) / I = c.K_ratio := by
                  dsimp [Sim2Ctx.K_ratio_eq, Sim2Ctx.t_eq, Sim2Ctx.Mval_eq]; ring
                rw [hKr]; rw [heq] at hfilt; exact hfilt.2.1)
              exact ⟨z0, hfilt.1, hne, hfilt.2.2⟩
            · simp [h2] at hG
          · simp [h1] at hG
        · simp only [s2Z_iff] at hnZ; push Not at hnZ; exact hnZ
      calc
        _ ≤ ∑ h : s2Hash c, if ∃ z ∈ candZ (c.g₂ y m) c.K_ratio,
              z ≠ z1 ∧ evalHash (s2H_pos c) h z = evalHash (s2H_pos c) h z1
            then (s2NuHash c h).toReal else 0 := by
          refine Finset.sum_le_sum fun h _ => ?_
          split_ifs with h1 h2
          · linarith
          · exact absurd (hsub h h1) h2
          · rw [mul_zero]; exact ENNReal.toReal_nonneg
          · simp
        _ ≤ ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) / (c.H : ℝ) :=
          hashCollision_set_le (s2H_pos c) (c.hB_g1 x y m) _ (c.hB_cand x y m)
        _ ≤ (6 * c.t + 3) * c.ε := by
          have hc := candZ_card_le (g₂_val := c.g₂ y m) hKr_nn
          have hinv : 1 / (c.H : ℝ) ≤ c.ε := by
            rw [div_le_iff₀ (by exact_mod_cast s2H_pos c)]
            have := mul_le_mul_of_nonneg_right hH_ge hε0.le
            rw [one_div_mul_cancel hε0.ne', mul_comm] at this; exact this
          have hKr : 2 * c.K_ratio + 3 = 6 * c.t + 3 := by dsimp [Sim2Ctx.K_ratio_eq]; ring
          calc
            ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) / (c.H : ℝ) =
                ((candZ (c.g₂ y m) c.K_ratio).card : ℝ) * (1 / (c.H : ℝ)) := by ring
            _ ≤ (6 * c.t + 3) * c.ε :=
              mul_le_mul (by linarith) hinv (by positivity) (by linarith [s2T_pos c])
    have hdrop : ∀ x y, (∑ ω : s2Omega c, (s2Nu c ω).toReal *
        (if s2G c x y ω ∧ s2E c x y ω ∧
            ((x, y, s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) ∉ setS c.g₁ c.g₂ I c.Mval 16 ∨
             ¬s2Z c x y ω)
         then (1 : ℝ) else 0)) ≤ (6 * c.t + 3) * c.ε := fun x y => by
      rw [sum_s2Omega]; simp only [s2Nu_apply, mul_assoc, ← Finset.mul_sum]
      refine (Finset.sum_le_sum fun m0 _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r1 _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ωτ _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ηA _ => mul_le_mul_of_nonneg_left
                 (Finset.sum_le_sum fun ηB _ => mul_le_mul_of_nonneg_left
                   (hpt_h x y m0 r1 ρ ωτ ηA ηB) ENNReal.toReal_nonneg)
                 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans (le_of_eq ?_)
      simp only [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    exact (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hdrop xy.1 xy.2)
      ENNReal.toReal_nonneg).trans (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]))
  calc
    _ ≤ (∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠
                some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧
              c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) ≠ none
           then (1 : ℝ) else 0)) +
        (∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if s2G c xy.1 xy.2 ω ∧
              c.pkg1.outB (xy.2, ω.1) ω.2.1 (c.pkg1.sendA (xy.1, ω.1) ω.2.1) =
                some (c.pkg1.outA (xy.1, ω.1) ω.2.1) ∧ ¬s2E c xy.1 xy.2 ω
           then (1 : ℝ) else 0)) +
        (∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : s2Omega c, (s2Nu c ω).toReal *
          (if s2G c xy.1 xy.2 ω ∧ s2E c xy.1 xy.2 ω ∧
              ((xy.1, xy.2, s2TrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) ∉ setS c.g₁ c.g₂ I c.Mval 16 ∨
               ¬s2Z c xy.1 xy.2 ω)
           then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun xy _ => ?_
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((by split_ifs <;> rfl : _ = _).trans_le (hsplit_pt xy.1 xy.2 ω)) ENNReal.toReal_nonneg
    _ ≤ c.ε + ((c.T_rep : ℝ) + 1) * c.ε + (6 * c.t + 3) * c.ε :=
      add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ((c.T_rep : ℝ) + 6 * c.t + 5) * c.ε := by ring

end SimGeneralBadEvent

end Papers.arxiv_2312_03076
