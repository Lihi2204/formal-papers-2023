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

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.SimBoundedRoundDefs
import Papers.arxiv_2312_03076.SimBoundedRoundDist
public import Papers.arxiv_2312_03076.SimBoundedRoundProb
import Papers.arxiv_2312_03076.SimReject
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressing Bounded-Round Protocols (`thm:bounded-round-sim`)

Formalizes Section 8 (`bounded-round.tex:1-129`, `main.tex:177-179`) of Iyer and Rao
(arXiv:2312.03076): for every $\alpha > 0$, there exists $\Delta > 0$ such that every $r$-round
($r \ge 2$) protocol distribution $p$ with $m_r \in \{0, 1\}$, $I \ge 1$, and
$\mathsf{M}_I(p, f) \le \alpha I$ satisfies
$\mathsf{adv}^r_\mu(\Delta r (I + \log_2 r), f) \ge 1 / \Delta$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimBoundedRound

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {r : ℕ} {hr : 2 ≤ r} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hMr : M ⟨r, Nat.lt_succ_self r⟩ = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

private local instance instFΩb'' (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_b := c.instFΩb
private local instance instFΩS'' (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_S := c.instFΩS
private local instance instFΩR'' (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_R := c.instFΩR

private noncomputable local instance instFRj'' (c : BoundedRoundCtx hr hMr p f α I)
    (j : Fin (r - 1)) : Fintype (brRj c j) := by
  dsimp [brRj]; split_ifs with h
  · exact (brPkgOdd c j h).instFR
  · exact (brPkgEven c j h).instFR
private noncomputable local instance instFOmegaRound'' (c : BoundedRoundCtx hr hMr p f α I) :
    Fintype (brOmegaRound c) := Pi.instFintype
private noncomputable local instance instFOmegaHash'' (c : BoundedRoundCtx hr hMr p f α I) :
    Fintype (brOmegaHash c) := Pi.instFintype
private noncomputable local instance instFOmegaMain'' (c : BoundedRoundCtx hr hMr p f α I) :
    Fintype (brOmegaMain c) := by dsimp only [brOmegaMain]; infer_instance

/-! ### Correctness on `brGood` -/

theorem brGood_ok (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) (hE : brE c x y ω)
    (hS : (x, y, brTrueM c x y ω.1 ω.2.1 ω.2.2.1) ∈ brSeff c.g₁ c.g₂ α I)
    (hQ : brQ c x y ω) (hZ : brZ c x y ω) :
    brProtoOutOpt c x y ω =
      some (decide (condAdv c.q f (brTrueM c x y ω.1 ω.2.1 ω.2.2.1) < 0)) := by
  classical
  rcases ω with ⟨m0, r_vec, ω_b, ηSf, ηSt, ηR, h⟩
  rcases hE with ⟨hA, hB, habA, habB⟩
  rcases hQ with ⟨hgS, hgR, haccS, haccR⟩
  dsimp only [brProtoOutOpt_eq]
  simp only [habA, habB, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hS_val : |((Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y
      (brTrueM c x y m0 r_vec ω_b))) : ℤ) : ℝ) +
      Real.logb 2 (brGR c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b))| ≤ brKeff α I := hS
  have hZ_mem : Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b))) ∈
      candZ (brGR c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b)) (brKeff α I) :=
    abs_le_implies_mem_candZ hS_val
  have huniq_cands : ((candZ (brGR c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b))
      (brKeff α I)).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (brGR c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b))| ≤
        brKeff α I ∧
      evalHash brH_pos h z = evalHash brH_pos h
        (Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b))))) =
      {Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b)))} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz_c, _, hz_h⟩; by_contra hne; exact hZ z hz_c hne hz_h
    · rintro rfl; exact ⟨hZ_mem, hS_val, rfl⟩
  split_ifs with hlb
  · rw [hA, hB]
    have hm_eq : liftPrefix (brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y)
        (brOfB hMr (c.sampleMr (cast (brIf_pos hlb).symm y,
          brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b)) =
        brTrueM c x y m0 r_vec ω_b := by
      dsimp [brTrueM_eq]; simp only [hlb, ↓reduceDIte]
    have hb_eq' : c.sampleMr (cast (brIf_pos hlb).symm y,
        brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
        brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) := by
      conv_rhs => rw [← hm_eq]
      rw [liftPrefix_apply]; simp only [lt_irrefl, ↓reduceDIte, cast_eq, brToB_ofB]
    rw [hm_eq, hb_eq']
    simp only [brHashOpt_eq]
    have hgS' : 0 < c.g₁ x (brTrueM c x y m0 r_vec ω_b) := by simpa [brGS_eq, hlb] using hgS
    have hgR' : 0 < c.g₂ y (brTrueM c x y m0 r_vec ω_b) := by simpa [brGR_eq, hlb] using hgR
    have haccS' : c.accS (cast (brIf_pos hlb).symm x, brTrueM c x y m0 r_vec ω_b)
        (if brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) then ηSt else ηSf) = true := by
      simpa only [hlb, ↓reduceDIte] using haccS
    simp only [hlb, ↓reduceDIte, cast_cast, cast_eq, hgS', haccS', and_self, ↓reduceIte,
      brRecvCheck_some, hgR']
    have huc : ((candZ (c.g₂ y (brTrueM c x y m0 r_vec ω_b)) (brKeff α I)).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))| ≤ brKeff α I ∧
        evalHash brH_pos h z = evalHash brH_pos h
          (Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))))) =
        {Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b)))} := by
      simpa [brGS_eq, brGR_eq, hlb] using huniq_cands
    simp only [huc, Finset.card_singleton, Finset.min'_singleton, ↓reduceDIte]
    have haccR' : c.accR ((cast (brIf_pos hlb).symm y, brTrueM c x y m0 r_vec ω_b),
        Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b)))) ηR = true := by
      simpa only [brGS_eq, hlb, ↓reduceIte, ↓reduceDIte] using haccR
    simp [haccR']
  · rw [hA, hB]
    have hlb_f : brLastIsBob r = false := Bool.eq_false_iff.mpr hlb
    have hm_eq : liftPrefix (brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y)
        (brOfB hMr (c.sampleMr (cast (brIf_neg hlb).symm x,
          brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b)) =
        brTrueM c x y m0 r_vec ω_b := by
      dsimp [brTrueM_eq]; simp only [hlb_f, Bool.false_eq_true, ↓reduceDIte]
    have hb_eq' : c.sampleMr (cast (brIf_neg hlb).symm x,
        brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
        brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) := by
      conv_rhs => rw [← hm_eq]
      rw [liftPrefix_apply]; simp only [lt_irrefl, ↓reduceDIte, cast_eq, brToB_ofB]
    rw [hm_eq, hb_eq']
    simp only [brHashOpt_eq]
    have hgS' : 0 < c.g₂ y (brTrueM c x y m0 r_vec ω_b) := by simpa [brGS_eq, hlb_f] using hgS
    have hgR' : 0 < c.g₁ x (brTrueM c x y m0 r_vec ω_b) := by simpa [brGR_eq, hlb_f] using hgR
    have haccS' : c.accS (cast (brIf_neg hlb).symm y, brTrueM c x y m0 r_vec ω_b)
        (if brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) then ηSt else ηSf) = true := by
      simpa only [hlb_f, Bool.false_eq_true, ↓reduceDIte] using haccS
    simp only [hlb_f, Bool.false_eq_true, ↓reduceDIte, cast_cast, cast_eq, hgS', haccS', and_self,
      ↓reduceIte, brRecvCheck_some, hgR']
    have huc : ((candZ (c.g₁ x (brTrueM c x y m0 r_vec ω_b)) (brKeff α I)).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))| ≤ brKeff α I ∧
        evalHash brH_pos h z = evalHash brH_pos h
          (Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))))) =
        {Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b)))} := by
      simpa [brGS_eq, brGR_eq, hlb_f] using huniq_cands
    simp only [huc, Finset.card_singleton, Finset.min'_singleton, ↓reduceDIte]
    have haccR' : c.accR ((cast (brIf_neg hlb).symm x, brTrueM c x y m0 r_vec ω_b),
        Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b)))) ηR = true := by
      simpa only [brGS_eq, hlb_f, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] using haccR
    simp [haccR']


private noncomputable local instance instFMsgj'' (c : BoundedRoundCtx hr hMr p f α I)
    (j : Fin (r - 1)) : Fintype (brMsgj c j) := by
  dsimp [brMsgj]; split_ifs with h
  · exact (brPkgOdd c j h).instFMsg
  · exact (brPkgEven c j h).instFMsg

/-! ### Semantics, round bound, depth bound, and advantage identity -/

theorem brRun_det (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) (b_rand : Bool) :
    (brDetProto c ω b_rand).run x y = (brProtoOutOpt c x y ω).getD b_rand := by
  have hstage : ∀ (d : ℕ) (hd : d ≤ r - 2)
      (preA : X → PrefixLT M ⟨r - 1 - d, by omega⟩)
      (preB : Y → PrefixLT M ⟨r - 1 - d, by omega⟩) (abA : X → Bool) (abB : Y → Bool),
      preA x = (brSimRun c (r - 1 - d) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y).1 →
      preB y = (brSimRun c (r - 1 - d) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y).2.1 →
      abA x = (brSimRun c (r - 1 - d) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y).2.2.1 →
      abB y = (brSimRun c (r - 1 - d) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y).2.2.2 →
      (brStageProto c d hd ω b_rand preA preB abA abB).run x y =
        (brProtoOutOpt c x y ω).getD b_rand := by
    intro d
    induction d with
    | zero =>
      intro hd preA preB abA abB hA hB habA habB
      rcases ω with ⟨m0, r_vec, ω_b, ηSf, ηSt, ηR, h⟩
      obtain ⟨k, hrk⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      subst hrk
      change preA x = (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).1 at hA
      change preB y = (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.1 at hB
      change abA x = (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.2.1 at habA
      change abB y = (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.2.2 at habB
      rw [brStageProto_zero, brProtoOutOpt_eq]; dsimp only
      have hrun_eq : brSimRun c (k + 2) ⟨by omega, le_rfl⟩ m0 r_vec x y =
          brStepSim c (k + 1) ⟨by omega, by omega⟩ r_vec x y
            (preA x) (preB y) (abA x) (abB y) := by
        rw [brSimRun_add_two]; dsimp only; rw [← hA, ← hB, ← habA, ← habB]
      rw [hrun_eq]
      by_cases hlb : brLastIsBob (k + 2)
      · have hodd_j : (k + 1) % 2 = 1 := by
          have : (k + 2) % 2 = 0 := of_decide_eq_true hlb; omega
        have hstep_odd : brStepSim c (k + 1) ⟨by omega, by omega⟩ r_vec x y
            (preA x) (preB y) (abA x) (abB y) =
            (snocPrefix (by omega) (preA x)
               (brOutAAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩)),
             snocPrefix (by omega) (preB y)
               ((brOutBAj c ⟨k, by omega⟩ hodd_j (y, preB y) (r_vec ⟨k, by omega⟩)
                 (brSendAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩))).getD
                 (Classical.arbitrary _)),
             abA x,
             abB y || (brOutBAj c ⟨k, by omega⟩ hodd_j (y, preB y) (r_vec ⟨k, by omega⟩)
               (brSendAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩))).isNone) := by
          simp_rw [brStepSim_eq]
          simp only [Nat.add_sub_cancel, castPrefixLT_rfl, hodd_j, ↓reduceDIte]; rfl
        rw [hstep_odd]
        simp only [hlb, ↓reduceDIte]
        rw [run_aliceSendFin]; simp only [Equiv.symm_apply_apply]
        rw [run_bobSendFin, Protocol.run_output]
        dsimp only [castPrefixLT_rfl]
        have hBA_eq : brOutBAj c ⟨k + 2 - 2, by omega⟩
            (by have := of_decide_eq_true hlb; dsimp; omega) (y, preB y)
            (r_vec ⟨k + 2 - 2, by omega⟩)
            (brSendAj c ⟨k + 2 - 2, by omega⟩
              (by have := of_decide_eq_true hlb; dsimp; omega) (x, preA x)
              (r_vec ⟨k + 2 - 2, by omega⟩)) =
            brOutBAj c ⟨k, by omega⟩ hodd_j (y, preB y) (r_vec ⟨k, by omega⟩)
              (brSendAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩)) := rfl
        have hAA_eq : brOutAAj c ⟨k + 2 - 2, by omega⟩
            (by have := of_decide_eq_true hlb; dsimp; omega) (x, preA x)
            (r_vec ⟨k + 2 - 2, by omega⟩) =
            brOutAAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩) := rfl
        rw [hBA_eq, hAA_eq]
        have hB_or : brOutBAj c ⟨k, by omega⟩ hodd_j (y, preB y) (r_vec ⟨k, by omega⟩)
            (brSendAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩)) = none ∨
            ∃ mB, brOutBAj c ⟨k, by omega⟩ hodd_j (y, preB y) (r_vec ⟨k, by omega⟩)
              (brSendAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩)) = some mB := by
          cases brOutBAj c ⟨k, by omega⟩ hodd_j (y, preB y) (r_vec ⟨k, by omega⟩)
            (brSendAj c ⟨k, by omega⟩ hodd_j (x, preA x) (r_vec ⟨k, by omega⟩))
          · exact Or.inl rfl
          · exact Or.inr ⟨_, rfl⟩
        rcases hB_or with hmB | ⟨mB, hmB⟩
        · simp [hmB, brDec_encOptB]
        · simp only [hmB, Option.isNone, Option.getD_some, Bool.or_false]
          by_cases hab : abA x || abB y
          · simp [hab, brDec_encOptB]
          · simp only [hab, Bool.false_eq_true, ↓reduceIte]
            rcases Bool.eq_false_or_eq_true
              (c.sampleMr (cast (brIf_pos hlb).symm y, snocPrefix (by omega) (preB y) mB) ω_b)
              with hb | hb <;> simp [hb, brDec_encOptB, brDec_encOptH]
      · have hlb_f : brLastIsBob (k + 2) = false := Bool.eq_false_iff.mpr hlb
        have hev_j : (k + 1) % 2 ≠ 1 := by
          have : (k + 2) % 2 ≠ 0 := of_decide_eq_false hlb_f; omega
        have hstep_ev : brStepSim c (k + 1) ⟨by omega, by omega⟩ r_vec x y
            (preA x) (preB y) (abA x) (abB y) =
            (snocPrefix (by omega) (preA x)
               ((brOutABj c ⟨k, by omega⟩ hev_j (x, preA x) (r_vec ⟨k, by omega⟩)
                 (brSendBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩))).getD
                 (Classical.arbitrary _)),
             snocPrefix (by omega) (preB y)
               (brOutBBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩)),
             abA x || (brOutABj c ⟨k, by omega⟩ hev_j (x, preA x) (r_vec ⟨k, by omega⟩)
               (brSendBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩))).isNone,
             abB y) := by
          simp_rw [brStepSim_eq]
          simp only [Nat.add_sub_cancel, castPrefixLT_rfl, hev_j, ↓reduceDIte]; rfl
        rw [hstep_ev]
        simp only [hlb_f, Bool.false_eq_true, ↓reduceDIte]
        rw [run_bobSendFin]; simp only [Equiv.symm_apply_apply]
        rw [run_aliceSendFin, Protocol.run_output]
        dsimp only [castPrefixLT_rfl]
        have hAB_eq : brOutABj c ⟨k + 2 - 2, by omega⟩
            (by have := of_decide_eq_false hlb_f; dsimp; omega) (x, preA x)
            (r_vec ⟨k + 2 - 2, by omega⟩)
            (brSendBj c ⟨k + 2 - 2, by omega⟩
              (by have := of_decide_eq_false hlb_f; dsimp; omega) (y, preB y)
              (r_vec ⟨k + 2 - 2, by omega⟩)) =
            brOutABj c ⟨k, by omega⟩ hev_j (x, preA x) (r_vec ⟨k, by omega⟩)
              (brSendBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩)) := rfl
        have hBB_eq : brOutBBj c ⟨k + 2 - 2, by omega⟩
            (by have := of_decide_eq_false hlb_f; dsimp; omega) (y, preB y)
            (r_vec ⟨k + 2 - 2, by omega⟩) =
            brOutBBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩) := rfl
        rw [hAB_eq, hBB_eq]
        have hA_or : brOutABj c ⟨k, by omega⟩ hev_j (x, preA x) (r_vec ⟨k, by omega⟩)
            (brSendBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩)) = none ∨
            ∃ mA, brOutABj c ⟨k, by omega⟩ hev_j (x, preA x) (r_vec ⟨k, by omega⟩)
              (brSendBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩)) = some mA := by
          cases brOutABj c ⟨k, by omega⟩ hev_j (x, preA x) (r_vec ⟨k, by omega⟩)
            (brSendBj c ⟨k, by omega⟩ hev_j (y, preB y) (r_vec ⟨k, by omega⟩))
          · exact Or.inl rfl
          · exact Or.inr ⟨_, rfl⟩
        rcases hA_or with hmA | ⟨mA, hmA⟩
        · simp [hmA, brDec_encOptB]
        · simp only [hmA, Option.isNone, Option.getD_some, Bool.or_false]
          by_cases hab : abA x || abB y
          · simp [hab, brDec_encOptB]
          · simp only [hab, Bool.false_eq_true, ↓reduceIte]
            rcases Bool.eq_false_or_eq_true
              (c.sampleMr (cast (brIf_neg hlb).symm x, snocPrefix (by omega) (preA x) mA) ω_b)
              with hb | hb <;> simp [hb, brDec_encOptB, brDec_encOptH]
    | succ d ih =>
      intro hd preA preB abA abB hA hB habA habB
      have hstep_d :
          let j : Fin (r - 1) := ⟨r - 3 - d, by omega⟩
          let preA' : PrefixLT M ⟨j.val + 1, by omega⟩ :=
            castPrefixLT (Fin.ext (by dsimp [j]; omega)) (preA x)
          let preB' : PrefixLT M ⟨j.val + 1, by omega⟩ :=
            castPrefixLT (Fin.ext (by dsimp [j]; omega)) (preB y)
          (if hodd : (j.val + 1) % 2 = 1 then
            let msg := brSendAj c j hodd (x, preA') (ω.2.1 j)
            let mA := brOutAAj c j hodd (x, preA') (ω.2.1 j)
            let oB := brOutBAj c j hodd (y, preB') (ω.2.1 j) msg
            (castPrefixLT (Fin.ext (by dsimp [j]; omega)) (snocPrefix (by omega) preA' mA),
             castPrefixLT (Fin.ext (by dsimp [j]; omega))
               (snocPrefix (by omega) preB' (oB.getD (Classical.arbitrary _))),
             abA x, abB y || oB.isNone)
           else
            let msg := brSendBj c j hodd (y, preB') (ω.2.1 j)
            let mB := brOutBBj c j hodd (y, preB') (ω.2.1 j)
            let oA := brOutABj c j hodd (x, preA') (ω.2.1 j) msg
            (castPrefixLT (Fin.ext (by dsimp [j]; omega))
               (snocPrefix (by omega) preA' (oA.getD (Classical.arbitrary _))),
             castPrefixLT (Fin.ext (by dsimp [j]; omega)) (snocPrefix (by omega) preB' mB),
             abA x || oA.isNone, abB y)) =
          brSimRun c (r - 1 - d) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y := by
        have hsucc_eq : ∀ (a b k' : ℕ) (ha : a = k' + 2) (hb : b = k' + 1)
            (ha' : 1 ≤ a ∧ a ≤ r) (hb' : 1 ≤ b ∧ b ≤ r)
            (preA_b : PrefixLT M ⟨b, by omega⟩) (preB_b : PrefixLT M ⟨b, by omega⟩)
            (abA_b abB_b : Bool),
            preA_b = (brSimRun c b hb' ω.1 ω.2.1 x y).1 →
            preB_b = (brSimRun c b hb' ω.1 ω.2.1 x y).2.1 →
            abA_b = (brSimRun c b hb' ω.1 ω.2.1 x y).2.2.1 →
            abB_b = (brSimRun c b hb' ω.1 ω.2.1 x y).2.2.2 →
            let j : Fin (r - 1) := ⟨k', by omega⟩
            let preA' : PrefixLT M ⟨j.val + 1, by omega⟩ :=
              castPrefixLT (Fin.ext (by dsimp [j]; omega)) preA_b
            let preB' : PrefixLT M ⟨j.val + 1, by omega⟩ :=
              castPrefixLT (Fin.ext (by dsimp [j]; omega)) preB_b
            (if hodd : (j.val + 1) % 2 = 1 then
              let msg := brSendAj c j hodd (x, preA') (ω.2.1 j)
              let mA := brOutAAj c j hodd (x, preA') (ω.2.1 j)
              let oB := brOutBAj c j hodd (y, preB') (ω.2.1 j) msg
              (castPrefixLT (Fin.ext (by dsimp [j]; omega)) (snocPrefix (by omega) preA' mA),
               castPrefixLT (Fin.ext (by dsimp [j]; omega))
                 (snocPrefix (by omega) preB' (oB.getD (Classical.arbitrary _))),
               abA_b, abB_b || oB.isNone)
             else
              let msg := brSendBj c j hodd (y, preB') (ω.2.1 j)
              let mB := brOutBBj c j hodd (y, preB') (ω.2.1 j)
              let oA := brOutABj c j hodd (x, preA') (ω.2.1 j) msg
              (castPrefixLT (Fin.ext (by dsimp [j]; omega))
                 (snocPrefix (by omega) preA' (oA.getD (Classical.arbitrary _))),
               castPrefixLT (Fin.ext (by dsimp [j]; omega)) (snocPrefix (by omega) preB' mB),
               abA_b || oA.isNone, abB_b)) =
            brSimRun c a ha' ω.1 ω.2.1 x y := by
          rintro _ _ k' rfl rfl ha' hb' preA_b preB_b abA_b abB_b h1 h2 h3 h4
          rw [h1, h2, h3, h4, brSimRun_add_two]
          simp_rw [brStepSim_eq]
          simp only [Nat.add_sub_cancel, castPrefixLT_rfl]
          by_cases hodd' : (k' + 1) % 2 = 1 <;> (simp only [hodd', ↓reduceDIte]; rfl)
        exact hsucc_eq (r - 1 - d) (r - 1 - (d + 1)) (r - 3 - d) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (preA x) (preB y) (abA x) (abB y)
          hA hB habA habB
      rw [brStageProto_succ]; dsimp only at hstep_d ⊢
      split_ifs at hstep_d ⊢ with hodd
      · rw [run_aliceSendFin, Equiv.symm_apply_apply]
        exact ih (by omega) _ _ _ _ (congrArg Prod.fst hstep_d)
          (congrArg (fun t => t.2.1) hstep_d) (congrArg (fun t => t.2.2.1) hstep_d)
          (congrArg (fun t => t.2.2.2) hstep_d)
      · rw [run_bobSendFin, Equiv.symm_apply_apply]
        exact ih (by omega) _ _ _ _ (congrArg Prod.fst hstep_d)
          (congrArg (fun t => t.2.1) hstep_d) (congrArg (fun t => t.2.2.1) hstep_d)
          (congrArg (fun t => t.2.2.2) hstep_d)
  have hbase : ∀ (a : ℕ) (ha : a = 1) (ha' : 1 ≤ a ∧ a ≤ r),
      brSimRun c a ha' ω.1 ω.2.1 x y =
        (castPrefixLT (i := ⟨1, by omega⟩) (j := ⟨a, by omega⟩) (Fin.ext (by dsimp; omega))
          (fun (u : {j : Fin (r + 1) // j.val < 1}) =>
            cast (congrArg M (Fin.ext (by have := u.2; dsimp at *; omega)).symm) ω.1),
         castPrefixLT (i := ⟨1, by omega⟩) (j := ⟨a, by omega⟩) (Fin.ext (by dsimp; omega))
          (fun (u : {j : Fin (r + 1) // j.val < 1}) =>
            cast (congrArg M (Fin.ext (by have := u.2; dsimp at *; omega)).symm) ω.1),
         false, false) := by
    rintro _ rfl _; rw [brSimRun_one]; rfl
  have hb0 := hbase (r - 1 - (r - 2)) (by omega) ⟨by omega, by omega⟩
  rw [brDetProto_eq]; dsimp only
  exact hstage (r - 2) le_rfl _ _ _ _ (congrArg Prod.fst hb0).symm
    (congrArg (fun t => t.2.1) hb0).symm (congrArg (fun t => t.2.2.1) hb0).symm
    (congrArg (fun t => t.2.2.2) hb0).symm

theorem brRounds_det (c : BoundedRoundCtx hr hMr p f α I)
    (ω : brOmegaMain c) (b_rand : Bool) : protocolRounds (brDetProto c ω b_rand) ≤ r := by
  have hstage_r : ∀ (d : ℕ) (hd : d ≤ r - 2) preA preB abA abB,
      let prev : Option Bool :=
        if r - 1 - d = 1 then none
        else if (r - 1 - d) % 2 = 1 then some true else some false
      protocolRoundsAux prev (brStageProto c d hd ω b_rand preA preB abA abB) ≤ d + 2 := by
    intro d
    induction d with
    | zero =>
      intro hd preA preB abA abB
      let prev0 : Option Bool :=
        if r - 1 - 0 = 1 then none else if (r - 1 - 0) % 2 = 1 then some true else some false
      change protocolRoundsAux prev0 (brStageProto c 0 hd ω b_rand preA preB abA abB) ≤ 2
      rw [brStageProto_zero]; dsimp only; split_ifs with hlb
      · refine (protocolRoundsAux_aliceSendFin_le _ _ _ prev0 (r := 1) fun _ => ?_).trans ?_
        · refine (protocolRoundsAux_bobSendFin_le _ _ _ (some false) (r := 0) fun _ =>
            by simp ).trans (by simp)
        · dsimp [prev0]; split_ifs <;> omega
      · refine (protocolRoundsAux_bobSendFin_le _ _ _ prev0 (r := 1) fun _ => ?_).trans ?_
        · refine (protocolRoundsAux_aliceSendFin_le _ _ _ (some true) (r := 0) fun _ =>
            by simp ).trans (by simp)
        · dsimp [prev0]; split_ifs <;> omega
    | succ d ih =>
      intro hd preA preB abA abB
      let prev1 : Option Bool :=
        if r - 1 - (d + 1) = 1 then none
        else if (r - 1 - (d + 1)) % 2 = 1 then some true else some false
      change protocolRoundsAux prev1 (brStageProto c (d + 1) hd ω b_rand preA preB abA abB) ≤ d + 3
      rw [brStageProto_succ]; dsimp only
      have hprev_eq : (if r - 1 - d = 1 then none
          else if (r - 1 - d) % 2 = 1 then some true else some false) =
          if (r - 3 - d + 1) % 2 = 1 then some false else some true := by
        have h1 : r - 1 - d ≠ 1 := by omega
        have h2 : (r - 1 - d) % 2 = 1 ↔ (r - 3 - d + 1) % 2 ≠ 1 := by omega
        by_cases hm : (r - 1 - d) % 2 = 1
        · simp [h1, hm, h2.mp hm]
        · simp [h1, hm, not_not.mp (mt h2.mpr hm)]
      split_ifs with hodd
      · refine (protocolRoundsAux_aliceSendFin_le _ _ _ prev1 (r := d + 2) fun _ => ?_).trans ?_
        · rw [show some false = (if r - 1 - d = 1 then none
              else if (r - 1 - d) % 2 = 1 then some true else some false) by
              rw [hprev_eq]; simp [hodd]]
          exact ih (by omega) _ _ _ _
        · dsimp [prev1]; split_ifs <;> omega
      · refine (protocolRoundsAux_bobSendFin_le _ _ _ prev1 (r := d + 2) fun _ => ?_).trans ?_
        · rw [show some true = (if r - 1 - d = 1 then none
              else if (r - 1 - d) % 2 = 1 then some true else some false) by
              rw [hprev_eq]; simp [hodd]]
          exact ih (by omega) _ _ _ _
        · dsimp [prev1]; split_ifs <;> omega
  rw [protocolRounds_eq_aux, brDetProto_eq]; dsimp only
  rw [show none = (if r - 1 - (r - 2) = 1 then none
      else if (r - 1 - (r - 2)) % 2 = 1 then some true else some false) by
      simp [show r - 1 - (r - 2) = 1 by omega]]
  exact (hstage_r (r - 2) le_rfl _ _ _ _).trans (by omega)

theorem brDepth_det (c : BoundedRoundCtx hr hMr p f α I)
    (ω : brOmegaMain c) (b_rand : Bool) :
    ((brDetProto c ω b_rand).depth : ℝ) ≤
      brDelta α * (r : ℝ) * (I + Real.logb 2 (r : ℝ)) := by
  have hI_pos : 0 < I := by linarith [c.hI]
  have hε0 : 0 < brEps α I r := brEps_pos
  have hε1 : brEps α I r ≤ 1 / 2 := brEps_le_half c.hα c.hI
  have ht_le : brT α I ≤ brT0 α := brT_le c.hα c.hI
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)])
      (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h1; linarith
  have hclog_msg : ∀ j : Fin (r - 1),
      (Nat.clog 2 (Fintype.card (brMsgj c j)) : ℝ) ≤
        brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20 := by
    intro j
    have hcard := brMsg_card c j
    have hpos_j := brMsg_pos c j
    have hclog_le : (Nat.clog 2 (Fintype.card (brMsgj c j)) : ℝ) ≤
        Real.logb 2 (Fintype.card (brMsgj c j) : ℝ) + 1 := by
      by_cases h1 : Fintype.card (brMsgj c j) ≤ 1
      · have heq1 : Fintype.card (brMsgj c j) = 1 := by omega
        rw [heq1]; norm_num
      · have hgt1 : 1 < Fintype.card (brMsgj c j) := by omega
        have hgt : 0 < Nat.clog 2 (Fintype.card (brMsgj c j)) :=
          Nat.clog_pos (by norm_num) hgt1
        have hlt : 2 ^ (Nat.clog 2 (Fintype.card (brMsgj c j)) - 1) <
            Fintype.card (brMsgj c j) :=
          Nat.pow_pred_clog_lt_self 2 hgt1
        have hlt' : (2 : ℝ) ^ ((Nat.clog 2 (Fintype.card (brMsgj c j)) - 1 : ℕ) : ℝ) <
            (Fintype.card (brMsgj c j) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hlt
        have hlog :=
          (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hpos_j)).mpr hlt'
        have hcast : (Nat.clog 2 (Fintype.card (brMsgj c j)) : ℝ) =
            ((Nat.clog 2 (Fintype.card (brMsgj c j)) - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hgt).symm
        linarith
    have hlog_card : Real.logb 2 (Fintype.card (brMsgj c j) : ℝ) ≤
        brL α I r + Real.logb 2 (1 / brEps α I r) +
          Real.logb 2 (Real.logb 2 (1 / brEps α I r) + 4) + 12 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast hpos_j) hcard
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hlog_log : Real.logb 2 (Real.logb 2 (1 / brEps α I r) + 4) ≤
        Real.logb 2 (1 / brEps α I r) + 4 := by
      set u := Real.logb 2 (1 / brEps α I r) + 4
      have hu_ge : (4 : ℝ) ≤ u := by
        have : (0 : ℝ) ≤ Real.logb 2 (1 / brEps α I r) :=
          Real.logb_nonneg (by norm_num) (by rw [one_le_div hε0]; linarith)
        linarith
      refine (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mpr ?_
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h1 : 2 * u ≤ (2 : ℝ) ^ (2 : ℝ) * (Real.log 2 * (u - 2) + 1) := by
        norm_num; nlinarith [hln2]
      have h2 : (2 : ℝ) ^ (2 : ℝ) * (Real.log 2 * (u - 2) + 1) ≤ Real.exp (Real.log 2 * u) := by
        rw [show Real.log 2 * u = Real.log 2 * 2 + Real.log 2 * (u - 2) by ring, Real.exp_add,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
      linarith
    linarith
  have hclog_H : (Nat.clog 2 (brH α I r + 1) : ℝ) ≤ Real.logb 2 (1 / brEps α I r) + 3 := by
    have hH_le : (brH α I r : ℝ) ≤ 1 / brEps α I r + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / brEps α I r)).le
    have h2 : (2 : ℝ) ≤ 1 / brEps α I r := by rw [le_div_iff₀ hε0]; linarith
    have h3 : (brH α I r + 1 : ℝ) ≤ 4 * (1 / brEps α I r) := by linarith
    have hlog : Real.logb 2 (brH α I r + 1 : ℝ) ≤ Real.logb 2 (1 / brEps α I r) + 2 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h3
      rw [Real.logb_mul (by norm_num) (by positivity),
        show Real.logb 2 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
            Real.logb_rpow (by norm_num) (by norm_num)]] at this
      linarith
    have hclog_le : (Nat.clog 2 (brH α I r + 1) : ℝ) ≤ Real.logb 2 (brH α I r + 1 : ℝ) + 1 := by
      have hHpos : 0 < brH α I r := brH_pos
      have hgt1 : 1 < brH α I r + 1 := by omega
      have hgt : 0 < Nat.clog 2 (brH α I r + 1) := Nat.clog_pos (by norm_num) hgt1
      have hltNat : 2 ^ (Nat.clog 2 (brH α I r + 1) - 1) < brH α I r + 1 :=
        Nat.pow_pred_clog_lt_self 2 hgt1
      have hlt : (2 : ℝ) ^ ((Nat.clog 2 (brH α I r + 1) - 1 : ℕ) : ℝ) <
          (brH α I r + 1 : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hltNat
      have := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hlt
      have hcast : (Nat.clog 2 (brH α I r + 1) : ℝ) =
          ((Nat.clog 2 (brH α I r + 1) - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hgt).symm
      linarith
    linarith
  have hstage_d : ∀ (d : ℕ) (hd : d ≤ r - 2) preA preB abA abB,
      ((brStageProto c d hd ω b_rand preA preB abA abB).depth : ℝ) ≤
        ((d : ℝ) + 1) * (brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20) +
          2 * Real.logb 2 (1 / brEps α I r) + 12 := by
    intro d
    induction d with
    | zero =>
      intro hd preA preB abA abB
      let j : Fin (r - 1) := ⟨r - 2, by omega⟩
      let Comb := Fin (Fintype.card (brMsgj c j)) × Fin (brH α I r + 1) ×
        Fin (brH α I r + 1) × Bool
      have hcard_comb : Fintype.card Comb =
          Fintype.card (brMsgj c j) * (brH α I r + 1) * (brH α I r + 1) * 2 := by
        simp [Comb, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
      have hclog_comb : Nat.clog 2 (Fintype.card Comb) ≤
          Nat.clog 2 (Fintype.card (brMsgj c j)) + Nat.clog 2 (brH α I r + 1) +
            Nat.clog 2 (brH α I r + 1) + 1 := by
        have hle_pow : Fintype.card Comb ≤ 2 ^ (Nat.clog 2 (Fintype.card (brMsgj c j)) +
            Nat.clog 2 (brH α I r + 1) + Nat.clog 2 (brH α I r + 1) + 1) := by
          rw [hcard_comb, pow_add, pow_add, pow_add, pow_one]
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) (le_refl 2) <;>
            exact Nat.le_pow_clog (by norm_num) _
        exact Nat.clog_le_of_le_pow hle_pow
      have hclog_3 : Nat.clog 2 3 = 2 := by decide
      by_cases hlb : brLastIsBob r
      · have hd1 : (brStageProto c 0 hd ω b_rand preA preB abA abB).depth ≤
            Nat.clog 2 (Fintype.card Comb) + 2 := by
          rw [brStageProto_zero]; dsimp only; simp only [hlb, ↓reduceDIte]
          refine depth_aliceSendFin_le _ _ _ (d := 2) fun _ => ?_
          refine (depth_bobSendFin_le (Nat.zero_lt_succ 2) _ _ (d := 0) fun _ =>
            by simp [Protocol.depth_output]).trans ?_
          rw [hclog_3]
        have hle_tot : (brStageProto c 0 hd ω b_rand preA preB abA abB).depth ≤
            Nat.clog 2 (Fintype.card (brMsgj c j)) +
              Nat.clog 2 (brH α I r + 1) + Nat.clog 2 (brH α I r + 1) + 3 := by
          omega
        have hcast : ((brStageProto c 0 hd ω b_rand preA preB abA abB).depth : ℝ) ≤
            (Nat.clog 2 (Fintype.card (brMsgj c j)) : ℝ) +
              2 * (Nat.clog 2 (brH α I r + 1) : ℝ) + 3 := by
          have h := Nat.cast_le (α := ℝ).mpr hle_tot
          push_cast at h; linarith
        have h1 := hclog_msg j; linarith
      · have hd1 : (brStageProto c 0 hd ω b_rand preA preB abA abB).depth ≤
            Nat.clog 2 (Fintype.card Comb) + 2 := by
          rw [brStageProto_zero]; dsimp only; simp only [hlb]
          refine depth_bobSendFin_le _ _ _ (d := 2) fun _ => ?_
          refine (depth_aliceSendFin_le (Nat.zero_lt_succ 2) _ _ (d := 0) fun _ =>
            by simp [Protocol.depth_output]).trans ?_
          rw [hclog_3]
        have hle_tot : (brStageProto c 0 hd ω b_rand preA preB abA abB).depth ≤
            Nat.clog 2 (Fintype.card (brMsgj c j)) +
              Nat.clog 2 (brH α I r + 1) + Nat.clog 2 (brH α I r + 1) + 3 := by
          omega
        have hcast : ((brStageProto c 0 hd ω b_rand preA preB abA abB).depth : ℝ) ≤
            (Nat.clog 2 (Fintype.card (brMsgj c j)) : ℝ) +
              2 * (Nat.clog 2 (brH α I r + 1) : ℝ) + 3 := by
          have h := Nat.cast_le (α := ℝ).mpr hle_tot
          push_cast at h; linarith
        have h1 := hclog_msg j; linarith
    | succ d ih =>
      intro hd preA preB abA abB; rw [brStageProto_succ]; dsimp only
      let j : Fin (r - 1) := ⟨r - 3 - d, by omega⟩
      let preA' : X → PrefixLT M ⟨j.val + 1, by omega⟩ :=
        fun x => castPrefixLT (Fin.ext (by dsimp [j]; omega)) (preA x)
      let preB' : Y → PrefixLT M ⟨j.val + 1, by omega⟩ :=
        fun y => castPrefixLT (Fin.ext (by dsimp [j]; omega)) (preB y)
      split_ifs with hodd
      · let cont : Fin (Fintype.card (brMsgj c j)) → Protocol X Y Bool := fun cMsg =>
          let msg := (Fintype.equivFin (brMsgj c j)).symm cMsg
          brStageProto c d (by omega) ω b_rand
            (fun x => castPrefixLT (Fin.ext (by dsimp [j]; omega))
              (snocPrefix (by omega) (preA' x) (brOutAAj c j hodd (x, preA' x) (ω.2.1 j))))
            (fun y => castPrefixLT (Fin.ext (by dsimp [j]; omega))
              (snocPrefix (by omega) (preB' y)
                ((brOutBAj c j hodd (y, preB' y) (ω.2.1 j) msg).getD (Classical.arbitrary _))))
            abA (fun y => abB y || (brOutBAj c j hodd (y, preB' y) (ω.2.1 j) msg).isNone)
        have hd_nat : (aliceSendFin (brMsg_pos c j)
            (fun x => Fintype.equivFin (brMsgj c j) (brSendAj c j hodd (x, preA' x) (ω.2.1 j)))
            cont).depth ≤
            Nat.clog 2 (Fintype.card (brMsgj c j)) +
              Finset.univ.sup (fun cMsg => (cont cMsg).depth) :=
          depth_aliceSendFin_le _ _ _ fun cMsg =>
            Finset.le_sup (f := fun m => (cont m).depth) (Finset.mem_univ cMsg)
        have hsup_le : ((Finset.univ.sup (fun cMsg => (cont cMsg).depth) : ℕ) : ℝ) ≤
            ((d : ℝ) + 1) * (brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20) +
              2 * Real.logb 2 (1 / brEps α I r) + 12 := by
          have hne : (Finset.univ : Finset (Fin (Fintype.card (brMsgj c j)))).Nonempty :=
            ⟨⟨0, brMsg_pos c j⟩, Finset.mem_univ _⟩
          obtain ⟨c0, _, hc0⟩ := Finset.exists_mem_eq_sup _ hne (fun cMsg => (cont cMsg).depth)
          rw [hc0]; exact ih (by omega) _ _ _ _
        refine (Nat.cast_le (α := ℝ).mpr hd_nat).trans ?_
        push_cast; linarith [hclog_msg j, hsup_le]
      · let cont : Fin (Fintype.card (brMsgj c j)) → Protocol X Y Bool := fun cMsg =>
          let msg := (Fintype.equivFin (brMsgj c j)).symm cMsg
          brStageProto c d (by omega) ω b_rand
            (fun x => castPrefixLT (Fin.ext (by dsimp [j]; omega))
              (snocPrefix (by omega) (preA' x)
                ((brOutABj c j hodd (x, preA' x) (ω.2.1 j) msg).getD (Classical.arbitrary _))))
            (fun y => castPrefixLT (Fin.ext (by dsimp [j]; omega))
              (snocPrefix (by omega) (preB' y) (brOutBBj c j hodd (y, preB' y) (ω.2.1 j))))
            (fun x => abA x || (brOutABj c j hodd (x, preA' x) (ω.2.1 j) msg).isNone) abB
        have hd_nat : (bobSendFin (brMsg_pos c j)
            (fun y => Fintype.equivFin (brMsgj c j) (brSendBj c j hodd (y, preB' y) (ω.2.1 j)))
            cont).depth ≤
            Nat.clog 2 (Fintype.card (brMsgj c j)) +
              Finset.univ.sup (fun cMsg => (cont cMsg).depth) :=
          depth_bobSendFin_le _ _ _ fun cMsg =>
            Finset.le_sup (f := fun m => (cont m).depth) (Finset.mem_univ cMsg)
        have hsup_le : ((Finset.univ.sup (fun cMsg => (cont cMsg).depth) : ℕ) : ℝ) ≤
            ((d : ℝ) + 1) * (brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20) +
              2 * Real.logb 2 (1 / brEps α I r) + 12 := by
          have hne : (Finset.univ : Finset (Fin (Fintype.card (brMsgj c j)))).Nonempty :=
            ⟨⟨0, brMsg_pos c j⟩, Finset.mem_univ _⟩
          obtain ⟨c0, _, hc0⟩ := Finset.exists_mem_eq_sup _ hne (fun cMsg => (cont cMsg).depth)
          rw [hc0]; exact ih (by omega) _ _ _ _
        refine (Nat.cast_le (α := ℝ).mpr hd_nat).trans ?_
        push_cast; linarith [hclog_msg j, hsup_le]
  rw [brDetProto_eq]; dsimp only
  refine (hstage_d (r - 2) le_rfl _ _ _ _).trans ?_
  have hr_cast : ((r - 2 : ℕ) : ℝ) + 1 = (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [Nat.cast_sub hr]; ring
  rw [hr_cast]
  have hlog_r1 : Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 (r : ℝ) + 1 := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have h2r : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2r
    rw [Real.logb_mul (by norm_num) hr_pos.ne',
      Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hlog_eps : Real.logb 2 (1 / brEps α I r) =
      4 * brT α I + 14 + Real.logb 2 ((r : ℝ) + 1) := by
    dsimp [brEps_eq]
    rw [one_div_one_div, Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog_r_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hr_ge2
  have hL_le : brL α I r ≤ 14 * brT0 α * I + 5 * Real.logb 2 (r : ℝ) + 5 := by
    have hMeff : brMeff α I ≤ brT0 α * I := (div_le_iff₀ hI_pos).mp ht_le
    dsimp [brL_eq]; linarith
  have hstep_le : brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20 ≤
      30 * brT0 α * (I + Real.logb 2 (r : ℝ)) + 60 := by
    have ht0_ge : 12 ≤ brT0 α := by dsimp [brT0_eq, brK_eq]; linarith [c.hα]
    rw [hlog_eps]; nlinarith [ht_le, c.hI, ht0_ge]
  have hΔ_ge : 300 * brT0 α + 300 ≤ brDelta α := le_max_left _ _
  have h1 : ((r : ℝ) - 1) * (brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20) +
      2 * Real.logb 2 (1 / brEps α I r) + 12 ≤
      (r : ℝ) * (brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20) + 12 := by
    rw [sub_one_mul]; linarith [brL_nonneg (r := r) c.hα c.hI]
  have h2 : (r : ℝ) * (30 * brT0 α * (I + Real.logb 2 (r : ℝ)) + 60) + 12 ≤
      (300 * brT0 α + 300) * (r : ℝ) * (I + Real.logb 2 (r : ℝ)) := by
    have hIr : 2 ≤ I + Real.logb 2 (r : ℝ) := by linarith [c.hI]
    have ht0_pos : 0 < brT0 α := by dsimp [brT0_eq, brK_eq]; linarith [c.hα]
    have hmul : 0 ≤ brT0 α * ((r : ℝ) * (I + Real.logb 2 (r : ℝ))) :=
      mul_nonneg ht0_pos.le (by nlinarith)
    nlinarith
  have h3 : (300 * brT0 α + 300) * (r : ℝ) * (I + Real.logb 2 (r : ℝ)) ≤
      brDelta α * (r : ℝ) * (I + Real.logb 2 (r : ℝ)) := by
    have hpos : 0 ≤ (r : ℝ) * (I + Real.logb 2 (r : ℝ)) := by nlinarith [c.hI]
    nlinarith
  exact h1.trans ((by nlinarith :
    (r : ℝ) * (brL α I r + 2 * Real.logb 2 (1 / brEps α I r) + 20) + 12 ≤
    (r : ℝ) * (30 * brT0 α * (I + Real.logb 2 (r : ℝ)) + 60) + 12).trans (h2.trans h3))

theorem brCost_pi (c : BoundedRoundCtx hr hMr p f α I) :
    PublicCoinHasCostRounds (brPi c) (brDelta α * (r : ℝ) * (I + Real.logb 2 (r : ℝ))) r := by
  refine ⟨fun proto hp => ?_, fun proto hp => ?_⟩
  · rw [brPi_eq, PMF.mem_support_map_iff] at hp
    obtain ⟨⟨ω, b⟩, _, rfl⟩ := hp; exact brDepth_det c ω b
  · rw [brPi_eq, PMF.mem_support_map_iff] at hp
    obtain ⟨⟨ω, b⟩, _, rfl⟩ := hp; exact brRounds_det c ω b

private theorem brAdv_eq (c : BoundedRoundCtx hr hMr p f α I) :
    protoAdvDist (brPi c) (margXY p) f =
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
          (if (brProtoOutOpt c xy.1 xy.2 ω).isSome then
            boolSign (xor ((brProtoOutOpt c xy.1 xy.2 ω).getD false) (f xy.1 xy.2))
           else 0) :=
  protoAdvDist_of_abort_protocol (margXY p) (brNuMain c) f
    (fun x y ω => (brProtoOutOpt c x y ω).isSome)
    (fun x y ω => (brProtoOutOpt c x y ω).getD false)
    (brDetProto c)
    (fun x y ω b => by rw [brRun_det]; cases brProtoOutOpt c x y ω <;> simp)

/-! ### Exact rejection probability `brQ_exact` and `brQZ` bounds -/

private theorem brQ_exact (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b)
    (hS : (x, y, brTrueM c x y m0 r_vec ω_b) ∈ brSeff c.g₁ c.g₂ α I)
    (hqm : (x, y, brTrueM c x y m0 r_vec ω_b) ∈ c.q.support) :
    let m := brTrueM c x y m0 r_vec ω_b
    ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
      ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal *
        (@ite _ (brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0,
          brH_pos⟩)) (Classical.propDecidable _) ((1 : ℝ)) (0)) =
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) := by
  classical
  intro m
  have hfac_m := c.hfac x y m hqm
  have hgS_pos : 0 < brGS c.g₁ c.g₂ x y m := by
    dsimp [brGS_eq]; split_ifs <;> [exact hfac_m.1; exact hfac_m.2.1]
  have hgR_pos : 0 < brGR c.g₁ c.g₂ x y m := by
    dsimp [brGR_eq]; split_ifs <;> [exact hfac_m.2.1; exact hfac_m.1]
  have hg_prod : brGS c.g₁ c.g₂ x y m * brGR c.g₁ c.g₂ x y m =
      (c.q (x, y, m)).toReal / (p (x, y, m)).toReal := by
    dsimp [brGS_eq, brGR_eq]; split_ifs <;> [exact hfac_m.2.2.symm; rw [mul_comm, hfac_m.2.2]]
  let b := brToB hMr (m ⟨r, by omega⟩)
  let zS : (if brLastIsBob r then X else Y) × Transcript M :=
    ((if h' : brLastIsBob r then cast (brIf_pos h').symm x else cast (brIf_neg h').symm y), m)
  let zR : (if brLastIsBob r then Y else X) × Transcript M :=
    ((if h' : brLastIsBob r then cast (brIf_pos h').symm y else cast (brIf_neg h').symm x), m)
  let z1 := Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))
  have hsum_R :
      ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal * (if c.accR (zR, z1) ηR = true then (1 : ℝ) else 0) =
      brGR c.g₁ c.g₂ x y m * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I) := by
    have h1 := c.haccR_prob (zR, z1) (brB_gS c.g₁ c.g₂ α I x y m).1 (brB_gS c.g₁ c.g₂ α I x y m).2
    have hα : brAlphaR c.g₁ c.g₂ α I (zR, z1) =
        brGR c.g₁ c.g₂ x y m * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I) := by
      have hgR' : (if h' : brLastIsBob r then c.g₂ (cast (by simp [h']) zR.1) zR.2
          else c.g₁ (cast (by simp [h']) zR.1) zR.2) = brGR c.g₁ c.g₂ x y m := by
        dsimp only [zR, brGR_eq]; split_ifs <;> simp only [cast_cast, cast_eq]
      dsimp [brAlphaR_eq]; rw [hgR']; simp only [hgR_pos, ↓reduceIte]
      have hS_ab := abs_le.mp (show |(z1 : ℝ) + Real.logb 2 (brGR c.g₁ c.g₂ x y m)| ≤
        brKeff α I from hS)
      refine min_eq_right ?_
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show Real.logb 2 (brGR c.g₁ c.g₂ x y m) + ((z1 : ℝ) - brKeff α I) ≤ 0 by linarith)
      rwa [Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hgR_pos, Real.rpow_zero] at this
    rw [← hα, ← h1]; refine Finset.sum_congr rfl fun ηR _ => by split_ifs <;> simp
  have hsum_S : ∑ ηS : c.Ω_S, (c.ν_S ηS).toReal * (if c.accS zS ηS = true then (1 : ℝ) else 0) =
      brGS c.g₁ c.g₂ x y m * (2 : ℝ) ^ (-(z1 : ℝ)) := by
    have h1 := c.haccS_prob zS
    have hα : brAlphaS c.g₁ c.g₂ zS = brGS c.g₁ c.g₂ x y m * (2 : ℝ) ^ (-(z1 : ℝ)) := by
      have hgS' : (if h' : brLastIsBob r then c.g₁ (cast (by simp [h']) zS.1) zS.2
          else c.g₂ (cast (by simp [h']) zS.1) zS.2) = brGS c.g₁ c.g₂ x y m := by
        dsimp only [zS, brGS_eq]; split_ifs <;> simp only [cast_cast, cast_eq]
      dsimp [brAlphaS_eq]; rw [hgS']; simp [hgS_pos, z1]
    rw [← hα, ← h1]; refine Finset.sum_congr rfl fun ηS _ => by split_ifs <;> simp
  have hfactor_Q : ∀ ηSf ηSt ηR,
      (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩) then (1 : ℝ) else 0) =
      (if c.accS zS (if b then ηSt else ηSf) = true then (1 : ℝ) else 0) *
      (if c.accR (zR, z1) ηR = true then (1 : ℝ) else 0) := fun ηSf ηSt ηR => by
    have hiff : brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩) ↔
        (c.accS zS (if b then ηSt else ηSf) = true ∧ c.accR (zR, z1) ηR = true) := by
      simp only [brQ_iff, b, zS, zR, z1, m]
      exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hgS_pos, hgR_pos, h.1, h.2⟩⟩
    by_cases h1 : c.accS zS (if b then ηSt else ηSf) = true
    · by_cases h2 : c.accR (zR, z1) ηR = true
      · simp only [hiff.mpr ⟨h1, h2⟩, h1, h2, ↓reduceIte, mul_one]
      · have hq : ¬brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩) :=
          fun h => h2 (hiff.mp h).2
        simp only [hq, h1, h2, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · have hq : ¬brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩) :=
        fun h => h1 (hiff.mp h).1
      simp only [hq, h1, Bool.false_eq_true, ↓reduceIte, zero_mul]
  have h_R : ∀ ηSf ηSt,
      ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal *
        (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩) then (1 : ℝ) else 0) =
      (if c.accS zS (if b then ηSt else ηSf) = true then (1 : ℝ) else 0) *
        (brGR c.g₁ c.g₂ x y m * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I)) := fun ηSf ηSt => by
    calc
      _ = ∑ ηR : c.Ω_R, ((if c.accS zS (if b then ηSt else ηSf) = true then (1 : ℝ) else 0) *
            ((c.ν_R ηR).toReal * (if c.accR (zR, z1) ηR = true then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun ηR _ => by rw [hfactor_Q]; ring
      _ = _ := by rw [← Finset.mul_sum, hsum_R]
  have hfin : (brGS c.g₁ c.g₂ x y m * (2 : ℝ) ^ (-(z1 : ℝ))) *
      (brGR c.g₁ c.g₂ x y m * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I)) =
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) := by
    rw [show (brGS c.g₁ c.g₂ x y m * (2 : ℝ) ^ (-(z1 : ℝ))) *
        (brGR c.g₁ c.g₂ x y m * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I)) =
        (brGS c.g₁ c.g₂ x y m * brGR c.g₁ c.g₂ x y m) *
          ((2 : ℝ) ^ (-(z1 : ℝ)) * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I)) by ring,
      hg_prod, ← Real.rpow_add (by norm_num)]; ring_nf
  let cR := brGR c.g₁ c.g₂ x y m * (2 : ℝ) ^ ((z1 : ℝ) - brKeff α I)
  have hmul_S : (∑ ηS : c.Ω_S, (c.ν_S ηS).toReal *
      ((if c.accS zS ηS = true then (1 : ℝ) else 0) * cR)) =
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) := by
    rw [show (∑ ηS : c.Ω_S, (c.ν_S ηS).toReal *
          ((if c.accS zS ηS = true then (1 : ℝ) else 0) * cR)) =
        (∑ ηS : c.Ω_S, (c.ν_S ηS).toReal * (if c.accS zS ηS = true then (1 : ℝ) else 0)) * cR by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, hsum_S, hfin]
  rcases Bool.eq_false_or_eq_true b with hb | hb
  · refine (Finset.sum_congr rfl fun ηSf _ => congrArg ((c.ν_S ηSf).toReal * ·) ?_).trans
      (by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul])
    refine (Finset.sum_congr rfl fun ηSt _ => ?_).trans hmul_S
    have hb_eq : (if b = true then ηSt else ηSf) = ηSt := by rw [hb]; rfl
    rw [h_R, hb_eq]
  · refine (Finset.sum_congr rfl fun ηSf _ => congrArg ((c.ν_S ηSf).toReal * ·) ?_).trans hmul_S
    refine (Finset.sum_congr rfl fun ηSt _ => ?_).trans
      (by rw [← Finset.sum_mul, PMF.sum_toReal c.ν_S, one_mul])
    have hb_eq : (if b = true then ηSt else ηSf) = ηSf := by rw [hb]; rfl
    rw [h_R, hb_eq]

private theorem brQZ_lb (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b)
    (hmem : (x, y, brTrueM c x y m0 r_vec ω_b) ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support) :
    let m := brTrueM c x y m0 r_vec ω_b
    ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) *
      (1 - (2 * brKeff α I + 3) * brEps α I r) ≤
    ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
      ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal * ∑ h : brOmegaHash c, (brNuHash c h).toReal *
        (@ite _ (brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
            brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR,
              h)) (Classical.propDecidable _) ((1 : ℝ)) (0)) := by
  classical
  intro m
  have hε0 : 0 < brEps α I r := brEps_pos
  have hH_pos : 0 < brH α I r := brH_pos
  have hH_ge : 1 / brEps α I r ≤ (brH α I r : ℝ) := brH_ge
  have hKeff_nn : 0 ≤ brKeff α I := by
    have := brT_ge c.hα c.hI; dsimp [brKeff_eq, brK_eq] at *; linarith
  have hQ_ex := brQ_exact c x y m0 r_vec ω_b hmem.1 hmem.2
  have hZ_prob : ∀ (ηSf ηSt : c.Ω_S) (ηR : c.Ω_R),
      1 - (2 * brKeff α I + 3) * brEps α I r ≤
        ∑ h : brOmegaHash c, (brNuHash c h).toReal *
          (if brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) then (1 : ℝ) else 0) :=
      fun ηSf ηSt ηR => by
    have hcomp : (∑ h : brOmegaHash c, (brNuHash c h).toReal *
          (if brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) then (1 : ℝ) else 0)) +
        (∑ h : brOmegaHash c,
          if ∃ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
            z ≠ Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m)) ∧
            evalHash brH_pos h z = evalHash brH_pos h
              (Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m)))
          then (brNuHash c h).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← PMF.sum_toReal (brNuHash c)]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hZ : brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h)
      · have hnot : ¬∃ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
            z ≠ Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m)) ∧
            evalHash brH_pos h z = evalHash brH_pos h
              (Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))) := by push Not; exact hZ
        simp only [hZ, hnot, ↓reduceIte, mul_one, add_zero]
      · have hex : ∃ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
            z ≠ Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m)) ∧
            evalHash brH_pos h z = evalHash brH_pos h
              (Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))) := by
          by_contra hc; push Not at hc; exact hZ hc
        simp only [hZ, hex, ↓reduceIte, mul_zero, zero_add]
    have hcol : (∑ h : brOmegaHash c,
          if ∃ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
            z ≠ Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m)) ∧
            evalHash brH_pos h z = evalHash brH_pos h
              (Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m)))
          then (brNuHash c h).toReal else 0) ≤
        ((candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I)).card : ℝ) / (brH α I r : ℝ) :=
      hashCollision_set_le brH_pos (brB_gS c.g₁ c.g₂ α I x y m)
        (candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I)) (brB_cand c.g₁ c.g₂ α I x y m)
    have hinv : 1 / (brH α I r : ℝ) ≤ brEps α I r := by
      rw [div_le_iff₀ (by exact_mod_cast hH_pos)]
      have := mul_le_mul_of_nonneg_right hH_ge hε0.le
      rw [one_div_mul_cancel hε0.ne', mul_comm] at this; exact this
    have hc_le : ((candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I)).card : ℝ) / (brH α I r : ℝ) ≤
        (2 * brKeff α I + 3) * brEps α I r := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (candZ_card_le (g₂_val := brGR c.g₁ c.g₂ x y m) hKeff_nn) hinv
        (by positivity) (by linarith)
    linarith
  have hsplit_QZ : ∀ ηSf ηSt ηR h,
      (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
          brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) then (1 : ℝ) else 0) =
      (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
       then (1 : ℝ) else 0) *
      (if brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) then (1 : ℝ) else 0) := fun ηSf ηSt ηR h => by
    have hq_ind : brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ↔
        brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩) := Iff.rfl
    by_cases h1 : brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
    · by_cases h2 : brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h)
      · simp only [h1, hq_ind.mpr h1, h2, and_self, ↓reduceIte, mul_one]
      · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
    · have h1' : ¬brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) := fun hc => h1 (hq_ind.mp hc)
      simp only [h1, h1', false_and, ↓reduceIte, zero_mul]
  calc
    _ = (∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
          ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal *
            (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
             then (1 : ℝ) else 0)) *
        (1 - (2 * brKeff α I + 3) * brEps α I r) := by rw [hQ_ex]
    _ ≤ ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
          ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal *
            ((if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
              then (1 : ℝ) else 0) *
             ∑ h : brOmegaHash c, (brNuHash c h).toReal *
               (if brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) then (1 : ℝ) else 0)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ηSf _ => ?_
      rw [mul_assoc, Finset.sum_mul]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine Finset.sum_le_sum fun ηSt _ => ?_
      rw [mul_assoc, Finset.sum_mul]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine Finset.sum_le_sum fun ηR _ => ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hnn : 0 ≤ (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
          then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_left (hZ_prob ηSf ηSt ηR) hnn
    _ = _ := by
      refine Finset.sum_congr rfl fun ηSf _ => ?_; congr 1
      refine Finset.sum_congr rfl fun ηSt _ => ?_; congr 1
      refine Finset.sum_congr rfl fun ηR _ => ?_; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_left_comm]
      exact congrArg ((brNuHash c h).toReal * ·)
        ((hsplit_QZ ηSf ηSt ηR h).symm.trans (by split_ifs <;> rfl))

private theorem brQZ_ub (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b)
    (hmem : (x, y, brTrueM c x y m0 r_vec ω_b) ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support) :
    let m := brTrueM c x y m0 r_vec ω_b
    ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
      ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal * ∑ h : brOmegaHash c, (brNuHash c h).toReal *
        (@ite _ (brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
            brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR,
              h)) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
      ((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) := by
  classical
  intro m
  calc
    _ ≤ ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
          ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal * ∑ h : brOmegaHash c, (brNuHash c h).toReal *
            (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
             then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun ηSf _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun ηSt _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ηR _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
              (by
                by_cases h1 : brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
                · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
                · have h12 : ¬(brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
                      brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h)) := fun hc => h1 hc.1
                  simp only [h1, h12, ↓reduceIte, le_rfl]) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
          ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal *
            (if brQ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, fun _ => ⟨0, brH_pos⟩)
             then (1 : ℝ) else 0) := by
      simp only [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    _ = _ := brQ_exact c x y m0 r_vec ω_b hmem.1 hmem.2

/-! ### Good-event advantage lower bound -/

private theorem brGood_lb (c : BoundedRoundCtx hr hMr p f α I) :
    (2 : ℝ) ^ (-brKeff α I) *
      ((2 : ℝ) ^ (-deltaConst * brMval α I / (12 * I)) - 27 * (2 : ℝ) ^ (-brT α I) -
        ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r) ≤
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brGood c xy.1 xy.2 ω) (Classical.propDecidable _)
          (boolSign (xor (decide (condAdv c.q f (brTrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) < 0))
            (f xy.1 xy.2))) (0)) := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have hS_ne : Nonempty c.Ω_S := by obtain ⟨s, _⟩ := c.ν_S.support_nonempty; exact ⟨s⟩
  have hR_ne : Nonempty c.Ω_R := by obtain ⟨s, _⟩ := c.ν_R.support_nonempty; exact ⟨s⟩
  have hε0 : 0 < brEps α I r := brEps_pos
  have ht_ge : brK ≤ brT α I := brT_ge c.hα c.hI
  let A_fn (x : X) (y : Y) (m : Transcript M) : ℝ :=
    boolSign (xor (decide (condAdv c.q f m < 0)) (f x y))
  have hA_abs : ∀ x y m, |A_fn x y m| = 1 := fun x y m => by
    dsimp [A_fn]; cases decide (condAdv c.q f m < 0) <;> cases f x y <;> simp [boolSign_eq_ite]
  let w_fn (x : X) (y : Y) (m : Transcript M) : ℝ :=
    (margXY p (x, y)).toReal *
      ∑ z : M 0 × brOmegaRound c × c.Ω_b,
        @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
          brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)) (Classical.propDecidable _)
        ((brNuT c z).toReal *
          (∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal * ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
            ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal * ∑ h : brOmegaHash c, (brNuHash c h).toReal *
              (@ite _ (brQ c x y (z.1, z.2.1, z.2.2, ηSf, ηSt, ηR, h) ∧
                  brZ c x y (z.1, z.2.1, z.2.2, ηSf, ηSt, ηR, h))
                (Classical.propDecidable _) (1 : ℝ) 0))) 0
  have hgood_rew : ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brGood c xy.1 xy.2 ω) (Classical.propDecidable _)
          (A_fn xy.1 xy.2 (brTrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1)) 0) =
      ∑ u : X × Y × Transcript M,
        if u ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support then
          w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2
        else 0 := by
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]; arg 2; ext x; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : brOmegaMain c => brTrueM c x y ω.1 ω.2.1 ω.2.2.1)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    let eΩ : brOmegaMain c ≃
        (M 0 × brOmegaRound c × c.Ω_b) × (c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c) :=
      { toFun := fun u => ((u.1, u.2.1, u.2.2.1), (u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1,
          u.2.2.2.2.2.2))
        invFun := fun u => (u.1.1, u.1.2.1, u.1.2.2, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have heΩ_symm : ∀ (z : M 0 × brOmegaRound c × c.Ω_b)
        (u : c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c),
        eΩ.symm (z, u) = (z.1, z.2.1, z.2.2, u.1, u.2.1, u.2.2.1, u.2.2.2) := fun _ _ => rfl
    have hnu_split : ∀ (z : M 0 × brOmegaRound c × c.Ω_b)
        (u : c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c),
        (brNuMain c (eΩ.symm (z, u))).toReal =
          (brNuT c z).toReal * ((c.ν_S u.1).toReal * ((c.ν_S u.2.1).toReal *
            ((c.ν_R u.2.2.1).toReal * (brNuHash c u.2.2.2).toReal))) := fun z u => by
      change (pmfProd (margM0 p) (pmfProd (brNuRound c) (pmfProd c.ν_b (pmfProd c.ν_S
          (pmfProd c.ν_S (pmfProd c.ν_R (brNuHash c))))))
          (z.1, z.2.1, z.2.2, u.1, u.2.1, u.2.2.1, u.2.2.2)).toReal =
        (pmfProd (margM0 p) (pmfProd (brNuRound c) c.ν_b) z).toReal *
          ((c.ν_S u.1).toReal * ((c.ν_S u.2.1).toReal *
            ((c.ν_R u.2.2.1).toReal * (brNuHash c u.2.2.2).toReal)))
      simp only [pmfProd_apply, ENNReal.toReal_mul]; ring
    by_cases hSq : (x, y, m) ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support
    · simp only [hSq, ↓reduceIte, w_fn, mul_assoc, Finset.sum_mul]
      rw [Finset.sum_filter, ← eΩ.symm.sum_comp, Fintype.sum_prod_type]
      refine congrArg ((margXY p (x, y)).toReal * ·) (Finset.sum_congr rfl fun z _ => ?_)
      by_cases hzm : brTrueM c x y z.1 z.2.1 z.2.2 = m
      · by_cases hzE : brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)
        · simp only [hzm, hzE, and_self, ↓reduceIte]
          have hGd : ∀ u : c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c,
              brGood c x y (eΩ.symm (z, u)) ↔
                (brQ c x y (eΩ.symm (z, u)) ∧ brZ c x y (eΩ.symm (z, u))) := fun u => by
            rw [heΩ_symm]; simp only [brGood_iff, brE_iff] at hzE ⊢
            exact ⟨fun h => h.2.2, fun h => ⟨hzE, hzm.symm ▸ hSq.1, h⟩⟩
          have htm_u : ∀ u : c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c,
              brTrueM c x y (eΩ.symm (z, u)).1 (eΩ.symm (z, u)).2.1 (eΩ.symm (z, u)).2.2.1 = m :=
            fun _ => hzm
          simp only [htm_u, ↓reduceIte, hGd, hnu_split z, Fintype.sum_prod_type]
          simp_rw [heΩ_symm, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
        · simp only [hzm, hzE, and_false, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun u _ => ?_
          have hng : ¬brGood c x y (eΩ.symm (z, u)) := fun hg => hzE hg.1
          simp [hng]
      · simp only [hzm, false_and, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hne : brTrueM c x y (eΩ.symm (z, u)).1 (eΩ.symm (z, u)).2.1
            (eΩ.symm (z, u)).2.2.1 ≠ m := hzm
        simp [hne]
    · simp only [hSq, ↓reduceIte]
      by_cases hpm : (x, y, m) ∈ p.support
      · have hzero_all : ∀ ω ∈ Finset.univ.filter
            (fun ω : brOmegaMain c => brTrueM c x y ω.1 ω.2.1 ω.2.2.1 = m),
            (brNuMain c ω).toReal *
              (if brGood c x y ω then A_fn x y (brTrueM c x y ω.1 ω.2.1 ω.2.2.1) else 0) = 0 := by
          intro ω hω
          have htm : brTrueM c x y ω.1 ω.2.1 ω.2.2.1 = m := (Finset.mem_filter.mp hω).2
          have hng : ¬brGood c x y ω := fun hg => by
            have hS : (x, y, m) ∈ brSeff c.g₁ c.g₂ α I := htm ▸ hg.2.1
            have hq : (x, y, m) ∈ c.q.support := by
              have hQ := hg.2.2.1; simp only [brQ_iff] at hQ; rw [htm] at hQ
              by_cases hlb : brLastIsBob r
              · exact c.hfac_supp x y m hpm (by simpa [brGS_eq, hlb] using hQ.1)
                  (by simpa [brGR_eq, hlb] using hQ.2.1)
              · exact c.hfac_supp x y m hpm (by simpa [brGR_eq, hlb] using hQ.2.1)
                  (by simpa [brGS_eq, hlb] using hQ.1)
            exact hSq ⟨hS, hq⟩
          simp [hng]
        rw [Finset.sum_eq_zero hzero_all, mul_zero]
      · have hp0 : (p (x, y, m)).toReal = 0 := by
          rw [(p.apply_eq_zero_iff _).mpr hpm, ENNReal.toReal_zero]
        have hzero_p : (margXY p (x, y)).toReal *
            ∑ ω ∈ Finset.univ.filter (fun ω : brOmegaMain c =>
              brTrueM c x y ω.1 ω.2.1 ω.2.2.1 = m), (brNuMain c ω).toReal = 0 := by
          have h1 := brTrueM_dist c x y m; rw [hp0] at h1; rw [← h1]; congr 1
          rw [Finset.sum_filter, ← eΩ.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          have htm_eq : ∀ u : c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c,
              brTrueM c x y (eΩ.symm (z, u)).1 (eΩ.symm (z, u)).2.1 (eΩ.symm (z, u)).2.2.1 =
                brTrueM c x y z.1 z.2.1 z.2.2 := fun _ => rfl
          simp only [htm_eq]
          by_cases hzm : brTrueM c x y z.1 z.2.1 z.2.2 = m
          · simp only [hzm, ↓reduceIte, hnu_split z, Fintype.sum_prod_type]
            simp only [← Finset.mul_sum, PMF.sum_toReal, mul_one]
          · simp [hzm]
        rcases mul_eq_zero.mp hzero_p with h0 | h0
        · rw [h0, zero_mul]
        · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp h0
          rw [Finset.sum_eq_zero fun ω hω => by rw [hall0 ω hω, zero_mul], mul_zero]
  have hw_bounds : ∀ x y m, (x, y, m) ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support →
      0 ≤ w_fn x y m ∧ w_fn x y m ≤ (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-brKeff α I) := by
    intro x y m hSq
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr (c.hsupp hSq.2)
    refine ⟨mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity), ?_⟩
    calc
      w_fn x y m ≤ (margXY p (x, y)).toReal * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
            @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m) (Classical.propDecidable _)
              ((brNuT c z).toReal * (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) *
                (2 : ℝ) ^ (-brKeff α I))) 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) ENNReal.toReal_nonneg
        split_ifs with h1 h2
        · exact mul_le_mul_of_nonneg_left
            (by rw [← h1.1]; exact brQZ_ub c x y z.1 z.2.1 z.2.2 (by rwa [h1.1]))
            ENNReal.toReal_nonneg
        · exact absurd h1.1 h2
        · positivity
        · exact le_rfl
      _ = ((margXY p (x, y)).toReal * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
            @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m) (Classical.propDecidable _)
              (brNuT c z).toReal 0) *
          (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I)) := by
        simp_rw [← ite_zero_mul, ← Finset.sum_mul]; ring
      _ = (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-brKeff α I) := by
        have hdist : (margXY p (x, y)).toReal *
            (∑ z : M 0 × brOmegaRound c × c.Ω_b,
              @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m) (Classical.propDecidable _)
                (brNuT c z).toReal 0) = (p (x, y, m)).toReal :=
          (congrArg ((margXY p (x, y)).toReal * ·)
            (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans (brTrueM_dist c x y m)
        rw [hdist]; field_simp [hp_pos.ne']
  have hw_lb_T : ∀ x y m,
      (x, y, m) ∈ brSeff c.g₁ c.g₂ α I ∩ setTRounds p I (brMval α I) brK ∩ c.q.support →
      (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-brKeff α I) *
        (1 - ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r) ≤ w_fn x y m := by
    intro x y m ⟨⟨hS, hT⟩, hqm⟩
    have hpm := c.hsupp hqm
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hpm
    have h1 : (1 - (2 * brKeff α I + 3) * brEps α I r) *
        (1 - ((r - 1 : ℕ) : ℝ) * brEps α I r) ≥
        1 - ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r := by
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hmul_nn : 0 ≤ (2 * brKeff α I + 3) * ((r - 1 : ℕ) : ℝ) * (brEps α I r) ^ 2 := by
        dsimp [brKeff_eq, brK_eq] at *; positivity
      nlinarith
    calc
      (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-brKeff α I) *
          (1 - ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r)
        ≤ (c.q (x, y, m)).toReal * (2 : ℝ) ^ (-brKeff α I) *
            ((1 - (2 * brKeff α I + 3) * brEps α I r) *
             (1 - ((r - 1 : ℕ) : ℝ) * brEps α I r)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 - ((r - 1 : ℕ) : ℝ) * brEps α I r) * (p (x, y, m)).toReal) *
            (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) *
              (1 - (2 * brKeff α I + 3) * brEps α I r)) := by
          field_simp [hp_pos.ne']
      _ ≤ ((margXY p (x, y)).toReal * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
            @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
              brE c x y (z.1, z.2.1, z.2.2,
                Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
                fun _ => ⟨0, brH_pos⟩)) (Classical.propDecidable _) (brNuT c z).toReal 0) *
            (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-brKeff α I) *
              (1 - (2 * brKeff α I + 3) * brEps α I r)) := by
          refine mul_le_mul_of_nonneg_right (brE_prob c x y m ⟨hT, hpm⟩) ?_
          have hsmall : (2 * brKeff α I + 3) * brEps α I r ≤ 1 := by
            dsimp [brKeff_eq, brEps_eq]
            rw [mul_one_div, div_le_one (by positivity)]
            have h1' : (2 : ℝ) ^ (4 * brT α I + 14) ≥ 2 * (3 * brT α I + 1) + 3 := by
              have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
              have hpow4 : (2 : ℝ) ^ (4 * brT α I + 14) =
                  16 * (2 : ℝ) ^ (4 * brT α I + 10) := by
                rw [show 4 * brT α I + 14 = (4 * brT α I + 10) + 4 by ring,
                  Real.rpow_add (by norm_num)]; norm_num; ring
              have hlin : 1 + (4 * brT α I + 10) / 2 ≤ (2 : ℝ) ^ (4 * brT α I + 10) := by
                rw [Real.rpow_def_of_pos (by norm_num)]
                have : (4 * brT α I + 10) / 2 ≤ Real.log 2 * (4 * brT α I + 10) := by
                  dsimp [brK_eq] at ht_ge; nlinarith
                linarith [Real.add_one_le_exp (Real.log 2 * (4 * brT α I + 10))]
              dsimp [brK_eq] at ht_ge; linarith
            have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (4 * brT α I + 14)]
          have : 0 ≤ 1 - (2 * brKeff α I + 3) * brEps α I r := by linarith
          positivity
      _ ≤ w_fn x y m := by
          dsimp only [w_fn]; rw [mul_assoc, Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) ENNReal.toReal_nonneg
          split_ifs with h1
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hqz := brQZ_lb c x y z.1 z.2.1 z.2.2 (h1.1.symm ▸ ⟨hS, hqm⟩)
            dsimp only at hqz; rwa [h1.1] at hqz
          · simp
  rw [hgood_rew]
  have hexp_eq := expect_signAdv_eq c.q f
  have hexp_ge := expect_adv_ge_of_marginalInfoDist hI_pos c.hq_ub
  have hqS := (claim_q_S_lb (by omega : 0 < r) c.hp c.hfac c.hI
    (by norm_num [brK_eq] : (3 : ℝ) ≤ brK) c.hq_ub).1
  have hqT := claim_R_dense_in_S c.hp c.hfac c.hI (by norm_num [brK_eq] : (3 : ℝ) ≤ brK) c.hq_ub
  have hq_STc : (c.q.toOuterMeasure ((brSeff c.g₁ c.g₂ α I ∩
      setTRounds p I (brMval α I) brK)ᶜ)).toReal ≤ 27 * (2 : ℝ) ^ (-brT α I) := by
    have hsub : (brSeff c.g₁ c.g₂ α I ∩ setTRounds p I (brMval α I) brK)ᶜ ∩ c.q.support ⊆
        (setS c.g₁ c.g₂ I (brMval α I) brK)ᶜ ∪
        ((setTRounds p I (brMval α I) brK)ᶜ ∩ setS c.g₁ c.g₂ I (brMval α I) brK) := by
      intro u ⟨hu, huq⟩; by_cases hS : u ∈ setS c.g₁ c.g₂ I (brMval α I) brK
      · right; refine ⟨fun hT => hu ⟨brSeff_subset c.g₁ c.g₂ c.hα c.hI ⟨hS, huq⟩, hT⟩, hS⟩
      · left; exact hS
    have hsame : (c.q.toOuterMeasure (brSeff c.g₁ c.g₂ α I ∩
        setTRounds p I (brMval α I) brK)ᶜ).toReal =
        (c.q.toOuterMeasure ((brSeff c.g₁ c.g₂ α I ∩
          setTRounds p I (brMval α I) brK)ᶜ ∩ c.q.support)).toReal := by
      congr 1; exact c.q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hm : (c.q.toOuterMeasure ((brSeff c.g₁ c.g₂ α I ∩
        setTRounds p I (brMval α I) brK)ᶜ ∩ c.q.support)).toReal ≤
        (c.q.toOuterMeasure ((setS c.g₁ c.g₂ I (brMval α I) brK)ᶜ ∪
          ((setTRounds p I (brMval α I) brK)ᶜ ∩ setS c.g₁ c.g₂ I (brMval α I) brK))).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (c.q.toOuterMeasure.mono hsub)
    have hunion : (c.q.toOuterMeasure ((setS c.g₁ c.g₂ I (brMval α I) brK)ᶜ ∪
        ((setTRounds p I (brMval α I) brK)ᶜ ∩ setS c.g₁ c.g₂ I (brMval α I) brK))).toReal ≤
        (c.q.toOuterMeasure (setS c.g₁ c.g₂ I (brMval α I) brK)ᶜ).toReal +
        (c.q.toOuterMeasure ((setTRounds p I (brMval α I) brK)ᶜ ∩
          setS c.g₁ c.g₂ I (brMval α I) brK)).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ (setS c.g₁ c.g₂ I (brMval α I) brK)ᶜ <;>
        by_cases h2 : u ∈ (setTRounds p I (brMval α I) brK)ᶜ ∩
          setS c.g₁ c.g₂ I (brMval α I) brK <;>
        simp only [Set.mem_union, h1, h2, or_self, or_true, true_or, ↓reduceIte] <;>
        linarith [ENNReal.toReal_nonneg (a := c.q u)]
    have hneg : -(brMval α I + brK * I) / I = -brT α I := by dsimp [brT_eq, brMeff_eq]; ring
    rw [hneg] at hqS hqT
    have hqT_num : (c.q.toOuterMeasure ((setTRounds p I (brMval α I) brK)ᶜ ∩
        setS c.g₁ c.g₂ I (brMval α I) brK)).toReal ≤ 22 * (2 : ℝ) ^ (-brT α I) := by
      have hqS_le1 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I (brMval α I) brK)).toReal ≤ 1 := by
        rw [PMF.toOuterMeasure_apply_toReal, ← PMF.sum_toReal c.q]
        exact Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      by_cases hqS0 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I (brMval α I) brK)).toReal = 0
      · have hcompl : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I (brMval α I) brK)).toReal +
            (c.q.toOuterMeasure (setS c.g₁ c.g₂ I (brMval α I) brK)ᶜ).toReal = 1 := by
          simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
          rw [← PMF.sum_toReal c.q]
          exact Finset.sum_congr rfl fun u _ => by
            by_cases h : u ∈ setS c.g₁ c.g₂ I (brMval α I) brK <;> simp [h]
        have h2t : (2 : ℝ) ^ (-brT α I) ≤ 1 / 4096 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by dsimp [brK_eq] at ht_ge; linarith : -brT α I ≤ -12)).trans (le_of_eq (by norm_num))
        linarith
      · have hqS_pos : 0 < (c.q.toOuterMeasure (setS c.g₁ c.g₂ I (brMval α I) brK)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqS0)
        have := (div_le_iff₀ hqS_pos).mp hqT
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-brT α I)]
    linarith [hm, hunion, hqS, hqT_num]
  have hdiff_le : (2 : ℝ) ^ (-brKeff α I) *
        (∑ u : X × Y × Transcript M, (c.q u).toReal * A_fn u.1 u.2.1 u.2.2) -
      (∑ u : X × Y × Transcript M,
        if u ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support then w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2
        else 0) ≤
      (2 : ℝ) ^ (-brKeff α I) *
        (27 * (2 : ℝ) ^ (-brT α I) + ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u : X × Y × Transcript M,
            ((c.q u).toReal * (2 : ℝ) ^ (-brKeff α I) -
              if u ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support then w_fn u.1 u.2.1 u.2.2 else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hA_le : ∀ d : ℝ, 0 ≤ d → d * A_fn u.1 u.2.1 u.2.2 ≤ d := fun d hd => by
          have := (abs_le.mp (le_of_eq (hA_abs u.1 u.2.1 u.2.2))).2; nlinarith
        by_cases hSq : u ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support
        · simp only [hSq, ↓reduceIte]
          have hdiff_nn : 0 ≤ (c.q u).toReal * (2 : ℝ) ^ (-brKeff α I) - w_fn u.1 u.2.1 u.2.2 := by
            linarith [(hw_bounds u.1 u.2.1 u.2.2 hSq).2]
          have heq : (2 : ℝ) ^ (-brKeff α I) * ((c.q u).toReal * A_fn u.1 u.2.1 u.2.2) -
              w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2 =
              ((c.q u).toReal * (2 : ℝ) ^ (-brKeff α I) - w_fn u.1 u.2.1 u.2.2) *
                A_fn u.1 u.2.1 u.2.2 := by ring
          rw [heq]; exact hA_le _ hdiff_nn
        · simp only [hSq, ↓reduceIte, sub_zero]
          have hnn : 0 ≤ (c.q u).toReal * (2 : ℝ) ^ (-brKeff α I) := by positivity
          have heq : (2 : ℝ) ^ (-brKeff α I) * ((c.q u).toReal * A_fn u.1 u.2.1 u.2.2) =
              ((c.q u).toReal * (2 : ℝ) ^ (-brKeff α I)) * A_fn u.1 u.2.1 u.2.2 := by ring
          rw [heq]; exact hA_le _ hnn
      _ ≤ ∑ u : X × Y × Transcript M,
            (2 : ℝ) ^ (-brKeff α I) *
              ((if u ∈ (brSeff c.g₁ c.g₂ α I ∩ setTRounds p I (brMval α I) brK)ᶜ
                then (c.q u).toReal else 0) +
               (c.q u).toReal * (((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hST : u ∈ brSeff c.g₁ c.g₂ α I ∩ setTRounds p I (brMval α I) brK
        · by_cases hq : u ∈ c.q.support
          · have hSq : u ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support := ⟨hST.1, hq⟩
            simp only [hSq, ↓reduceIte, Set.mem_compl_iff, hST, not_true_eq_false, zero_add]
            linarith [hw_lb_T u.1 u.2.1 u.2.2 ⟨hST, hq⟩]
          · have hq0 : (c.q u).toReal = 0 := by
              rw [(c.q.apply_eq_zero_iff _).mpr hq, ENNReal.toReal_zero]
            have hSq : u ∉ brSeff c.g₁ c.g₂ α I ∩ c.q.support := fun h => hq h.2
            simp [hSq, hq0]
        · simp only [Set.mem_compl_iff, hST, not_false_eq_true, ↓reduceIte]
          have hpos_t : 0 ≤ (2 : ℝ) ^ (-brKeff α I) *
              ((c.q u).toReal * (((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r)) := by
            dsimp [brKeff_eq, brK_eq] at *; positivity
          by_cases hSq : u ∈ brSeff c.g₁ c.g₂ α I ∩ c.q.support
          · simp only [hSq, ↓reduceIte]
            linarith [(hw_bounds u.1 u.2.1 u.2.2 hSq).1]
          · simp only [hSq, ↓reduceIte, sub_zero]; linarith
      _ = (2 : ℝ) ^ (-brKeff α I) *
            ((c.q.toOuterMeasure (brSeff c.g₁ c.g₂ α I ∩
              setTRounds p I (brMval α I) brK)ᶜ).toReal +
             ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, PMF.toOuterMeasure_apply_toReal,
          ← Finset.sum_mul, PMF.sum_toReal, one_mul]
        congr 2; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      _ ≤ (2 : ℝ) ^ (-brKeff α I) *
            (27 * (2 : ℝ) ^ (-brT α I) + ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum_qA : (2 : ℝ) ^ (-deltaConst * brMval α I / (12 * I)) ≤
      ∑ u : X × Y × Transcript M, (c.q u).toReal * A_fn u.1 u.2.1 u.2.2 := by
    dsimp only [A_fn]; rw [hexp_eq]
    refine hexp_ge.trans (le_of_eq ?_)
    simp_rw [margM_eq_map, PMF.map_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.2.2]
    · simp
    · intro m _ hm; simp [hm]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  nlinarith [mul_le_mul_of_nonneg_left hsum_qA (show 0 ≤ (2 : ℝ) ^ (-brKeff α I) by positivity)]

/-! ### Main bounded-round simulation theorem -/

private theorem brProto_lb (c : BoundedRoundCtx hr hMr p f α I) :
    1 / brDelta α ≤ protoAdvDist (brPi c) (margXY p) f := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_ge : brK ≤ brT α I := brT_ge c.hα c.hI
  have ht_le : brT α I ≤ brT0 α := brT_le c.hα c.hI
  rw [brAdv_eq c]
  have hsplit_adv : (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brGood c xy.1 xy.2 ω) (Classical.propDecidable _)
          (boolSign (xor (decide (condAdv c.q f (brTrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) < 0))
            (f xy.1 xy.2))) 0)) -
      (∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brG c xy.1 xy.2 ω ∧ ¬brGood c xy.1 xy.2 ω) (Classical.propDecidable _)
          (1 : ℝ) 0)) ≤
      ∑ xy : X × Y, (margXY p xy).toReal * ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (if (brProtoOutOpt c xy.1 xy.2 ω).isSome then
          boolSign (xor ((brProtoOutOpt c xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun xy _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
    rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hGd : brGood c xy.1 xy.2 ω
    · simp [hGd, brGood_ok c xy.1 xy.2 ω hGd.1 hGd.2.1 hGd.2.2.1 hGd.2.2.2, brG_iff]
    · by_cases hG : brG c xy.1 xy.2 ω
      · simp only [hGd, hG, and_self, not_false_eq_true, ↓reduceIte, zero_sub]
        simp [brG_iff] at hG; simp only [hG, ↓reduceIte]
        cases (brProtoOutOpt c xy.1 xy.2 ω).getD false <;> cases f xy.1 xy.2 <;>
          simp [boolSign_eq_ite]
      · simp [brG_iff] at hG; simp [hGd, hG, brG_iff]
  have hnum_eps' : ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r ≤
      (2 : ℝ) ^ (-7 * brT α I / 2 - 12) := by
    dsimp [brEps_eq, brKeff_eq]; rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : (r : ℝ) + 2 * (3 * brT α I + 1) + 4 ≤ (6 * brT α I + 6) * ((r : ℝ) + 1) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
      dsimp [brK_eq] at ht_ge; nlinarith
    have h6t : 6 * brT α I + 6 ≤ (2 : ℝ) ^ (brT α I / 2 + 2) := by
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hsplit : (2 : ℝ) ^ (brT α I / 2 + 2) = 256 * (2 : ℝ) ^ (brT α I / 2 - 6) := by
        rw [show brT α I / 2 + 2 = (brT α I / 2 - 6) + 8 by ring, Real.rpow_add (by norm_num)]
        norm_num; ring
      have hlin : 1 + (brT α I / 2 - 6) / 2 ≤ (2 : ℝ) ^ (brT α I / 2 - 6) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have : (brT α I / 2 - 6) / 2 ≤ Real.log 2 * (brT α I / 2 - 6) := by
          dsimp [brK_eq] at ht_ge; nlinarith
        linarith [Real.add_one_le_exp (Real.log 2 * (brT α I / 2 - 6))]
      dsimp [brK_eq] at ht_ge; linarith
    have hmul : (2 : ℝ) ^ (-7 * brT α I / 2 - 12) * ((2 : ℝ) ^ (4 * brT α I + 14) * ((r : ℝ) + 1)) =
        (2 : ℝ) ^ (brT α I / 2 + 2) * ((r : ℝ) + 1) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf
    rw [hmul]; nlinarith
  have hdelta_le : deltaConst * brMval α I / (12 * I) ≤ brT α I / 180 := by
    have hM_le : brMval α I ≤ brT α I * I := by
      dsimp [brT_eq, brMeff_eq]; rw [div_mul_cancel₀ _ hI_pos.ne']; dsimp [brK_eq]; linarith [c.hI]
    rw [div_le_iff₀ (by positivity)]; dsimp [deltaConst_eq_val]; nlinarith
  have hpow_adv : (2 : ℝ) ^ (-brT α I / 180) ≤ (2 : ℝ) ^ (-deltaConst * brMval α I / (12 * I)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_mul, neg_div, neg_div]; linarith)
  have h27_le : 27 * (2 : ℝ) ^ (-brT α I) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-brT α I / 180) := by
    have h1 : (2 : ℝ) ^ (-brT α I) =
        (2 : ℝ) ^ (-brT α I / 180) * (2 : ℝ) ^ (-179 * brT α I / 180) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h2 : (2 : ℝ) ^ (-179 * brT α I / 180) ≤ 1 / 2048 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by dsimp [brK_eq] at ht_ge; linarith : -179 * brT α I / 180 ≤ -11)).trans (by norm_num)
    rw [h1]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-brT α I / 180)]
  have heps_in : ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-brT α I / 180) := by
    refine hnum_eps'.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by dsimp [brK_eq] at ht_ge; linarith : -7 * brT α I / 2 - 12 ≤ -brT α I / 180 - 2)).trans ?_)
    rw [show -brT α I / 180 - 2 = -brT α I / 180 + (-2 : ℝ) by ring, Real.rpow_add (by norm_num)]
    norm_num; linarith
  have hmain_term : (1 / 2 : ℝ) * (2 : ℝ) ^ (-brKeff α I - brT α I / 180) ≤
      (2 : ℝ) ^ (-brKeff α I) * ((2 : ℝ) ^ (-deltaConst * brMval α I / (12 * I)) -
        27 * (2 : ℝ) ^ (-brT α I) - ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r) := by
    have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-brT α I / 180) ≤
        (2 : ℝ) ^ (-deltaConst * brMval α I / (12 * I)) - 27 * (2 : ℝ) ^ (-brT α I) -
          ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ (-brKeff α I) by positivity)
    rw [show (2 : ℝ) ^ (-brKeff α I) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-brT α I / 180)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-brKeff α I) * (2 : ℝ) ^ (-brT α I / 180)) by ring,
      ← Real.rpow_add (by norm_num),
      show -brKeff α I + -brT α I / 180 = -brKeff α I - brT α I / 180 by ring] at this
    exact this
  have heps_out : ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-brKeff α I - brT α I / 180) := by
    refine hnum_eps'.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by dsimp [brKeff_eq, brK_eq] at ht_ge ⊢; linarith :
        -7 * brT α I / 2 - 12 ≤ -brKeff α I - brT α I / 180 - 2)).trans ?_)
    rw [show -brKeff α I - brT α I / 180 - 2 = (-brKeff α I - brT α I / 180) + (-2 : ℝ) by ring,
      Real.rpow_add (by norm_num)]; norm_num; linarith
  have hfinal_pow : 1 / brDelta α ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-brKeff α I - brT α I / 180) := by
    have h1 : 1 / brDelta α ≤ (2 : ℝ) ^ (-(5 * brT0 α + 12)) := by
      rw [Real.rpow_neg (by norm_num), one_div]; exact inv_anti₀ (by positivity) (le_max_right _ _)
    refine h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by dsimp [brKeff_eq, brK_eq] at ht_ge ht_le ⊢; linarith :
        -(5 * brT0 α + 12) ≤ -brKeff α I - brT α I / 180 - 2)).trans ?_)
    rw [show -brKeff α I - brT α I / 180 - 2 = (-brKeff α I - brT α I / 180) + (-2 : ℝ) by ring,
      Real.rpow_add (by norm_num)]; norm_num; linarith
  linarith [hsplit_adv, brGood_lb c, brBad_le c]

end SimBoundedRound

section SimBoundedRoundPublic

universe u

/-- **Theorem (`thm:bounded-round-sim`, `main.tex:177-179`, `bounded-round.tex:1-129`)**:
For every `α > 0`, there exists `Δ > 0` such that if `p` is an `r`-round (`2 ≤ r`) protocol
distribution with `M r = Bool`, `I ≥ 1`, and `marginalInfo I p f ≤ α * I`, then
`advDistRounds (margXY p) (Δ * r * (I + logb 2 r)) r f ≥ 1 / Δ`. -/
theorem thm_bounded_round_sim {α : ℝ} (hα : 0 < α) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ {X Y : Type u} [Fintype X] [Fintype Y] {r : ℕ} (_hr : 2 ≤ r)
        {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        (_hMr : M ⟨r, by omega⟩ = Bool)
        {p : PMF (X × Y × Transcript M)} (_hp : IsProtocolDist p)
        {f : X → Y → Bool} {I : ℝ} (_hI : 1 ≤ I),
        marginalInfo I p f ≤ ((α * I : ℝ) : EReal) →
        1 / Δ ≤ advDistRounds r (margXY p) (Δ * (r : ℝ) * (I + Real.logb 2 (r : ℝ))) f := by
  refine ⟨brDelta α, brDelta_pos hα, ?_⟩
  intro X Y _ _ r hr M _ _ hMr p hp f I hI hM_inf
  obtain ⟨c⟩ := exists_boundedRoundCtx hr hMr hp hα hI hM_inf
  simp_rw [advDistRounds_eq_sSup]
  refine le_trans (brProto_lb c) (le_csSup ?_ ⟨brPi c, brCost_pi c, rfl⟩)
  refine ⟨1, ?_⟩; rintro _ ⟨π', _, rfl⟩; exact protoAdvDist_le_one π' (margXY p) f

end SimBoundedRoundPublic

end Papers.arxiv_2312_03076
