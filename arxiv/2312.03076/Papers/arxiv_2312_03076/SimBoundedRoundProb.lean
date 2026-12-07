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

public import Papers.arxiv_2312_03076.SimBoundedRoundDefs
import Papers.arxiv_2312_03076.SimBoundedRoundDist
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Round Simulation Event Bounds (`thm:bounded-round-sim`)

Defines the simulation events `brE`, `brG`, `brQ`, `brZ`, `brGood` on `BoundedRoundCtx` and proves
correctness on `brGood` (`brGood_ok`), the bad-event upper bound (`brBad_le`), the rejection/hash
bounds (`brQZ_lb`, `brQZ_ub`), and the round-matching probability lower bound (`brE_prob`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimBoundedRoundProb

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {r : ℕ} {hr : 2 ≤ r} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hMr : M ⟨r, Nat.lt_succ_self r⟩ = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

/-- `Fintype` instance for `c.Ω_b`. -/
local instance instFΩb' (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_b := c.instFΩb
/-- `Fintype` instance for `c.Ω_S`. -/
local instance instFΩS' (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_S := c.instFΩS
/-- `Fintype` instance for `c.Ω_R`. -/
local instance instFΩR' (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_R := c.instFΩR
/-- `Nonempty` instance for `c.Ω_S`. -/
local instance instNonemptyΩS' (c : BoundedRoundCtx hr hMr p f α I) : Nonempty c.Ω_S := by
  obtain ⟨s, _⟩ := c.ν_S.support_nonempty; exact ⟨s⟩
/-- `Nonempty` instance for `c.Ω_R`. -/
local instance instNonemptyΩR' (c : BoundedRoundCtx hr hMr p f α I) : Nonempty c.Ω_R := by
  obtain ⟨s, _⟩ := c.ν_R.support_nonempty; exact ⟨s⟩

private theorem mul_ite_one_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a : ℝ) :
    a * (if P then 1 else 0) = if Q then a else 0 := by
  by_cases hP : P
  · have hQ : Q := h.mp hP; simp [hP, hQ]
  · have hQ : ¬Q := mt h.mpr hP; simp [hP, hQ]

/-- `Fintype` instance for `brRj c j`. -/
noncomputable local instance instFRj' (c : BoundedRoundCtx hr hMr p f α I)
    (j : Fin (r - 1)) : Fintype (brRj c j) := by
  dsimp [brRj]; split_ifs with h
  · exact (brPkgOdd c j h).instFR
  · exact (brPkgEven c j h).instFR

/-- `Fintype` instance for `(brPkgOdd c j hodd).R`. -/
noncomputable local instance instFR_odd (c : BoundedRoundCtx hr hMr p f α I)
    (j : Fin (r - 1)) (hodd : (j.val + 1) % 2 = 1) : Fintype (brPkgOdd c j hodd).R :=
  (brPkgOdd c j hodd).instFR

/-- `Fintype` instance for `(brPkgEven c j hev).R`. -/
noncomputable local instance instFR_even (c : BoundedRoundCtx hr hMr p f α I)
    (j : Fin (r - 1)) (hev : (j.val + 1) % 2 ≠ 1) : Fintype (brPkgEven c j hev).R :=
  (brPkgEven c j hev).instFR

/-- `Fintype` instance for `brOmegaRound c`. -/
noncomputable local instance instFOmegaRound' (c : BoundedRoundCtx hr hMr p f α I) :
    Fintype (brOmegaRound c) := Pi.instFintype

/-- `Fintype` instance for `brOmegaHash c`. -/
noncomputable local instance instFOmegaHash' (c : BoundedRoundCtx hr hMr p f α I) :
    Fintype (brOmegaHash c) := Pi.instFintype

/-! ### Events `brE`, `brG`, `brQ`, `brZ`, `brGood` -/

/-- Exact round-matching event `E` through round `r`. -/
@[expose] def brE (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) : Prop :=
  let st := brSimRun c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ ω.1 ω.2.1 x y
  let pre_r := brTruePre c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ ω.1 ω.2.1 x y
  st.1 = pre_r ∧ st.2.1 = pre_r ∧ st.2.2.1 = false ∧ st.2.2.2 = false

/-- Non-abort event `G`. -/
@[expose] def brG (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) : Prop :=
  (brProtoOutOpt c x y ω).isSome

/-- Rejection-acceptance event `Q`. -/
@[expose] def brQ (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) : Prop :=
  let m := brTrueM c x y ω.1 ω.2.1 ω.2.2.1
  let b := brToB hMr (m ⟨r, Nat.lt_succ_self r⟩)
  let ηS := if b then ω.2.2.2.2.1 else ω.2.2.2.1
  let ηR := ω.2.2.2.2.2.1
  let zS : (if brLastIsBob r then X else Y) × Transcript M :=
    ((if h : brLastIsBob r then cast (brIf_pos h).symm x else cast (brIf_neg h).symm y), m)
  let zR : (if brLastIsBob r then Y else X) × Transcript M :=
    ((if h : brLastIsBob r then cast (brIf_pos h).symm y else cast (brIf_neg h).symm x), m)
  let z1 := Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))
  0 < brGS c.g₁ c.g₂ x y m ∧ 0 < brGR c.g₁ c.g₂ x y m ∧
    c.accS zS ηS = true ∧ c.accR (zR, z1) ηR = true

/-- Hash collision-free event `Z`. -/
@[expose] def brZ (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) : Prop :=
  let m := brTrueM c x y ω.1 ω.2.1 ω.2.2.1
  let h := ω.2.2.2.2.2.2
  let z1 := Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))
  ∀ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
    z ≠ z1 → evalHash brH_pos h z ≠ evalHash brH_pos h z1

/-- Combined good event `E ∧ (trueM ∈ S_eff) ∧ Q ∧ Z`. -/
@[expose] def brGood (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y)
    (ω : brOmegaMain c) : Prop :=
  brE c x y ω ∧ (x, y, brTrueM c x y ω.1 ω.2.1 ω.2.2.1) ∈ brSeff c.g₁ c.g₂ α I ∧
    brQ c x y ω ∧ brZ c x y ω

private theorem brSimRun_succ (c : BoundedRoundCtx hr hMr p f α I) (k : ℕ) (hk : k + 2 ≤ r)
    (m0 : M 0) (r_vec : brOmegaRound c) (x : X) (y : Y) :
    brSimRun c (k + 2) ⟨by omega, hk⟩ m0 r_vec x y =
      brStepSim c (k + 1) ⟨by omega, by omega⟩ r_vec x y
        (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).1
        (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.1
        (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.2.1
        (brSimRun c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.2.2 := by
  rw [brSimRun_add_two]

private theorem brTruePre_succ (c : BoundedRoundCtx hr hMr p f α I) (k : ℕ) (hk : k + 2 ≤ r)
    (m0 : M 0) (r_vec : brOmegaRound c) (x : X) (y : Y) :
    brTruePre c (k + 2) ⟨by omega, hk⟩ m0 r_vec x y =
      let pre := brTruePre c (k + 1) ⟨by omega, by omega⟩ m0 r_vec x y
      let j : Fin (r - 1) := ⟨k, by omega⟩
      snocPrefix (by omega) pre
        (if hodd : (j.val + 1) % 2 = 1 then brOutAAj c j hodd (x, pre) (r_vec j)
         else brOutBBj c j hodd (y, pre) (r_vec j)) := by
  rw [brTruePre_add_two]; simp only [castPrefixLT_rfl]

private theorem brStepSim_succ (c : BoundedRoundCtx hr hMr p f α I) (k : ℕ) (hk : k + 2 ≤ r)
    (r_vec : brOmegaRound c) (x : X) (y : Y) (preA preB : PrefixLT M ⟨k + 1, by omega⟩)
    (abA abB : Bool) :
    brStepSim c (k + 1) ⟨by omega, by omega⟩ r_vec x y preA preB abA abB =
      let j : Fin (r - 1) := ⟨k, by omega⟩
      if hodd : (j.val + 1) % 2 = 1 then
        let a := brOutAAj c j hodd (x, preA) (r_vec j)
        let ob := brOutBAj c j hodd (y, preB) (r_vec j) (brSendAj c j hodd (x, preA) (r_vec j))
        (snocPrefix (by omega) preA a,
         snocPrefix (by omega) preB (ob.getD (Classical.arbitrary _)), abA, abB || ob.isNone)
      else
        let b := brOutBBj c j hodd (y, preB) (r_vec j)
        let oa := brOutABj c j hodd (x, preA) (r_vec j) (brSendBj c j hodd (y, preB) (r_vec j))
        (snocPrefix (by omega) preA (oa.getD (Classical.arbitrary _)),
         snocPrefix (by omega) preB b, abA || oa.isNone, abB) := by
  rw [brStepSim_eq]
  simp only [Nat.add_sub_cancel, castPrefixLT_rfl]; rfl

private theorem sum_brOmegaMain {β : Type*} [AddCommMonoid β]
    (c : BoundedRoundCtx hr hMr p f α I) (F : brOmegaMain c → β) :
    ∑ ω : brOmegaMain c, F ω =
      ∑ m0 : M 0, ∑ r_vec : brOmegaRound c, ∑ ω_b : c.Ω_b,
        ∑ ηSf : c.Ω_S, ∑ ηSt : c.Ω_S, ∑ ηR : c.Ω_R, ∑ h : brOmegaHash c,
          F (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) := by
  simp only [Fintype.sum_prod_type]

private theorem brNuMain_apply (c : BoundedRoundCtx hr hMr p f α I)
    (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b) (ηSf ηSt : c.Ω_S) (ηR : c.Ω_R)
    (h : brOmegaHash c) :
    (brNuMain c (m0, r_vec, ω_b, ηSf, ηSt, ηR, h)).toReal =
      (margM0 p m0).toReal * ((brNuRound c r_vec).toReal * ((c.ν_b ω_b).toReal *
        ((c.ν_S ηSf).toReal * ((c.ν_S ηSt).toReal *
          ((c.ν_R ηR).toReal * (brNuHash c h).toReal))))) := by
  change (pmfProd (margM0 p) (pmfProd (brNuRound c) (pmfProd c.ν_b (pmfProd c.ν_S
    (pmfProd c.ν_S (pmfProd c.ν_R (brNuHash c)))))) (m0, r_vec, ω_b, ηSf, ηSt, ηR, h)).toReal = _
  simp only [pmfProd_apply, ENNReal.toReal_mul]

/-! ### Bad-event upper bound (`G ∧ ¬Good`) -/

private theorem brBad_term2 (c : BoundedRoundCtx hr hMr p f α I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brG c xy.1 xy.2 ω ∧ brE c xy.1 xy.2 ω ∧
            ((xy.1, xy.2, brTrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) ∉ brSeff c.g₁ c.g₂ α I ∨
             ¬brZ c xy.1 xy.2 ω)) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
               (2 * brKeff α I + 3) * brEps α I r := by
  classical
  have hε0 : 0 < brEps α I r := brEps_pos
  have hH_pos : 0 < brH α I r := brH_pos
  have hH_ge : 1 / brEps α I r ≤ (brH α I r : ℝ) := brH_ge
  have hKeff_nn : 0 ≤ brKeff α I := by
    have := brT_ge c.hα c.hI; dsimp [brKeff_eq, brK_eq] at *; linarith
  have hpt_h : ∀ x y (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b)
      (ηSf ηSt : c.Ω_S) (ηR : c.Ω_R),
      ∑ h : brOmegaHash c, (brNuHash c h).toReal *
        (if brG c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
            brE c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
            ((x, y, brTrueM c x y m0 r_vec ω_b) ∉ brSeff c.g₁ c.g₂ α I ∨
             ¬brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h))
         then (1 : ℝ) else 0) ≤ (2 * brKeff α I + 3) * brEps α I r := by
    intro x y m0 r_vec ω_b ηSf ηSt ηR
    set m := brTrueM c x y m0 r_vec ω_b
    set z1 := Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))
    have hsub : ∀ h : brOmegaHash c,
        brG c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
        brE c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
        ((x, y, m) ∉ brSeff c.g₁ c.g₂ α I ∨ ¬brZ c x y (m0, r_vec, ω_b, ηSf, ηSt, ηR, h)) →
        ∃ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
          z ≠ z1 ∧ evalHash brH_pos h z = evalHash brH_pos h z1 := by
      intro h ⟨hG, hE, hor⟩
      rcases hor with hnS | hnZ
      · rcases hE with ⟨hA, hB, habA, habB⟩
        dsimp only [brG] at hG; rw [brProtoOutOpt_eq] at hG; dsimp only at hG
        simp only [habA, habB, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hA, hB] at hG
        have hb_eq : c.sampleMr ((if h' : brLastIsBob r then cast (by simp [h']) y
            else cast (by simp [h']) x),
            brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
            brToB hMr (m ⟨r, by omega⟩) := by
          dsimp only [m]; rw [brTrueM_eq]; dsimp only
          rw [liftPrefix_apply]; simp only [lt_irrefl, ↓reduceDIte, cast_eq, brToB_ofB]
        have hm_eq : liftPrefix (brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y)
            (brOfB hMr (brToB hMr (m ⟨r, by omega⟩))) = m := by
          rw [← hb_eq]; rfl
        split_ifs at hG with hlb
        · simp only [brHashOpt_eq] at hG
          have hb_eq' : c.sampleMr (cast (by simp [hlb]) y,
              brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
              brToB hMr (m ⟨r, by omega⟩) := by simpa only [hlb, ↓reduceDIte] using hb_eq
          rw [hb_eq', hm_eq] at hG
          by_cases h1 : 0 < c.g₁ x m ∧ c.accS (cast (by simp [hlb]) x, m)
              (if brToB hMr (m ⟨r, by omega⟩) then ηSt else ηSf) = true
          · simp only [hlb, ↓reduceDIte, cast_cast, cast_eq, h1, and_self, ↓reduceIte,
              brRecvCheck_some] at hG
            by_cases h2 : 0 < c.g₂ y m
            · simp only [h2, ↓reduceIte] at hG
              let cands := (candZ (c.g₂ y m) (brKeff α I)).filter fun (z : ℤ) =>
                |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ brKeff α I ∧
                evalHash brH_pos h z = evalHash brH_pos h (Int.ceil (Real.logb 2 (c.g₁ x m)))
              have hcard1 : cands.card = 1 := by by_contra hc; simp [cands, hc] at hG
              obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hcard1
              have hz0_mem : z0 ∈ cands := by rw [hz0]; exact Finset.mem_singleton_self _
              have hfilt := Finset.mem_filter.mp hz0_mem
              have hne : z0 ≠ z1 := fun heq => hnS (by
                simp only [mem_brSeff, brGS_eq, brGR_eq, z1] at heq ⊢
                simp only [hlb, ↓reduceIte] at heq ⊢
                rw [← heq]; exact hfilt.2.1)
              exact ⟨z0, by simpa [brGR_eq, hlb] using hfilt.1, hne,
                by simpa [brGS_eq, hlb, z1] using hfilt.2.2⟩
            · simp [h2] at hG
          · simp [hlb, h1, brRecvCheck_none] at hG
        · simp only [brHashOpt_eq] at hG
          have hb_eq' : c.sampleMr (cast (by simp [hlb]) x,
              brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
              brToB hMr (m ⟨r, by omega⟩) := by
            simpa only [hlb, Bool.false_eq_true, ↓reduceDIte] using hb_eq
          rw [hb_eq', hm_eq] at hG
          by_cases h1 : 0 < c.g₂ y m ∧ c.accS (cast (by simp [hlb]) y, m)
              (if brToB hMr (m ⟨r, by omega⟩) then ηSt else ηSf) = true
          · simp only [hlb, Bool.false_eq_true, ↓reduceDIte, cast_cast, cast_eq, h1, and_self,
              ↓reduceIte, brRecvCheck_some] at hG
            by_cases h2 : 0 < c.g₁ x m
            · simp only [h2, ↓reduceIte] at hG
              let cands := (candZ (c.g₁ x m) (brKeff α I)).filter fun (z : ℤ) =>
                |(z : ℝ) + Real.logb 2 (c.g₁ x m)| ≤ brKeff α I ∧
                evalHash brH_pos h z = evalHash brH_pos h (Int.ceil (Real.logb 2 (c.g₂ y m)))
              have hcard1 : cands.card = 1 := by by_contra hc; simp [cands, hc] at hG
              obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hcard1
              have hz0_mem : z0 ∈ cands := by rw [hz0]; exact Finset.mem_singleton_self _
              have hfilt := Finset.mem_filter.mp hz0_mem
              have hne : z0 ≠ z1 := fun heq => hnS (by
                simp only [mem_brSeff, brGS_eq, brGR_eq, z1] at heq ⊢
                simp only [hlb, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                rw [← heq]; exact hfilt.2.1)
              exact ⟨z0, by simpa [brGR_eq, hlb] using hfilt.1, hne,
                by simpa [brGS_eq, hlb, z1] using hfilt.2.2⟩
            · simp [h2] at hG
          · simp [hlb, h1, brRecvCheck_none] at hG
      · dsimp only [brZ] at hnZ; push Not at hnZ; exact hnZ
    calc
      _ ≤ ∑ h : brOmegaHash c,
            if ∃ z ∈ candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I),
                z ≠ z1 ∧ evalHash brH_pos h z = evalHash brH_pos h z1
            then (brNuHash c h).toReal else 0 := by
        refine Finset.sum_le_sum fun h _ => ?_
        split_ifs with h1 h2
        · linarith
        · exact absurd (hsub h h1) h2
        · simp [ENNReal.toReal_nonneg]
        · simp
      _ ≤ ((candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I)).card : ℝ) / (brH α I r : ℝ) :=
        hashCollision_set_le hH_pos (brB_gS c.g₁ c.g₂ α I x y m) _
          (brB_cand c.g₁ c.g₂ α I x y m)
      _ ≤ (2 * brKeff α I + 3) * brEps α I r := by
        have hc := candZ_card_le (g₂_val := brGR c.g₁ c.g₂ x y m) hKeff_nn
        have hinv : 1 / (brH α I r : ℝ) ≤ brEps α I r := by
          rw [div_le_iff₀ (by exact_mod_cast hH_pos)]
          have := mul_le_mul_of_nonneg_right hH_ge hε0.le
          rw [one_div_mul_cancel hε0.ne', mul_comm] at this; exact this
        calc
          ((candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I)).card : ℝ) / (brH α I r : ℝ) =
              ((candZ (brGR c.g₁ c.g₂ x y m) (brKeff α I)).card : ℝ) *
                (1 / (brH α I r : ℝ)) := by ring
          _ ≤ (2 * brKeff α I + 3) * brEps α I r :=
            mul_le_mul hc hinv (by positivity) (by linarith)
  calc
    _ = ∑ xy : X × Y, (margXY p xy).toReal *
          ∑ m0 : M 0, (margM0 p m0).toReal *
            ∑ r_vec : brOmegaRound c, (brNuRound c r_vec).toReal *
              ∑ ω_b : c.Ω_b, (c.ν_b ω_b).toReal *
                ∑ ηSf : c.Ω_S, (c.ν_S ηSf).toReal *
                  ∑ ηSt : c.Ω_S, (c.ν_S ηSt).toReal *
                    ∑ ηR : c.Ω_R, (c.ν_R ηR).toReal *
                      ∑ h : brOmegaHash c, (brNuHash c h).toReal *
                        (if brG c xy.1 xy.2 (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
                            brE c xy.1 xy.2 (m0, r_vec, ω_b, ηSf, ηSt, ηR, h) ∧
                            ((xy.1, xy.2, brTrueM c xy.1 xy.2 m0 r_vec ω_b) ∉
                              brSeff c.g₁ c.g₂ α I ∨
                             ¬brZ c xy.1 xy.2 (m0, r_vec, ω_b, ηSf, ηSt, ηR, h))
                         then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun xy _ => ?_; congr 1
      rw [sum_brOmegaMain]
      simp_rw [brNuMain_apply, mul_assoc, ← Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
        congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
          congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
            congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl)))))))
    _ ≤ (2 * brKeff α I + 3) * brEps α I r := by
      refine (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun m0 _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r_vec _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ω_b _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ηSf _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun ηSt _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun ηR _ => mul_le_mul_of_nonneg_left
                    (hpt_h xy.1 xy.2 m0 r_vec ω_b ηSf ηSt ηR) ENNReal.toReal_nonneg)
                  ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg).trans_eq ?_
      simp_rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

private theorem brBad_split (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (ω : brOmegaMain c) :
    (@ite _ (brG c x y ω ∧ ¬brGood c x y ω) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
      (@ite _ (brG c x y ω ∧ ¬brE c x y ω) (Classical.propDecidable _) (1) (0)) +
      (@ite _ (brG c x y ω ∧ brE c x y ω ∧
          ((x, y, brTrueM c x y ω.1 ω.2.1 ω.2.2.1) ∉ brSeff c.g₁ c.g₂ α I ∨
            ¬brZ c x y ω)) (Classical.propDecidable _) (1) (0)) := by
  classical
  by_cases hG : brG c x y ω
  · by_cases hE : brE c x y ω
    · by_cases hSZ : (x, y, brTrueM c x y ω.1 ω.2.1 ω.2.2.1) ∈ brSeff c.g₁ c.g₂ α I ∧
          brZ c x y ω
      · have hQ : brQ c x y ω := by
          rcases ω with ⟨m0, r_vec, ω_b, ηSf, ηSt, ηR, h⟩
          rcases hE with ⟨hA, hB, habA, habB⟩
          dsimp only [brG] at hG; rw [brProtoOutOpt_eq] at hG; dsimp only at hG
          simp only [habA, habB, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hA, hB] at hG
          have hS_val : |((Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y
              (brTrueM c x y m0 r_vec ω_b))) : ℤ) : ℝ) +
              Real.logb 2 (brGR c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b))| ≤
              brKeff α I := hSZ.1
          have hZ_mem : Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y
              (brTrueM c x y m0 r_vec ω_b))) ∈
              candZ (brGR c.g₁ c.g₂ x y (brTrueM c x y m0 r_vec ω_b)) (brKeff α I) :=
            abs_le_implies_mem_candZ hS_val
          have hZ := hSZ.2
          have hm_eq : ∀ b, b = c.sampleMr ((if h' : brLastIsBob r then cast (by simp [h']) y
              else cast (by simp [h']) x),
              brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b →
              liftPrefix (brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) (brOfB hMr b) =
                brTrueM c x y m0 r_vec ω_b := fun b hb => by rw [hb]; rfl
          have hb_eq : c.sampleMr ((if h' : brLastIsBob r then cast (by simp [h']) y
              else cast (by simp [h']) x),
              brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
              brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) := by
            rw [brTrueM_eq]; dsimp only
            rw [liftPrefix_apply]; simp only [lt_irrefl, ↓reduceDIte, cast_eq, brToB_ofB]
          split_ifs at hG with hlb
          · simp only [brHashOpt_eq] at hG
            have hm_eq' : liftPrefix (brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y)
                (brOfB hMr (c.sampleMr (cast (by simp [hlb]) y,
                  brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b)) =
                brTrueM c x y m0 r_vec ω_b := by
              have h := hm_eq _ rfl; simp only [hlb, ↓reduceDIte] at h; exact h
            have hb_eq' : c.sampleMr (cast (by simp [hlb]) y,
                brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
                brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) := by
              simpa only [hlb, ↓reduceDIte] using hb_eq
            rw [hm_eq', hb_eq'] at hG
            by_cases h1 : 0 < c.g₁ x (brTrueM c x y m0 r_vec ω_b) ∧
                c.accS (cast (by simp [hlb]) x, brTrueM c x y m0 r_vec ω_b)
                  (if brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩)
                   then ηSt else ηSf) = true
            · simp only [hlb, ↓reduceDIte, cast_cast, cast_eq, h1, and_self, ↓reduceIte,
                brRecvCheck_some] at hG
              by_cases h2 : 0 < c.g₂ y (brTrueM c x y m0 r_vec ω_b)
              · simp only [h2, ↓reduceIte] at hG
                have huc : ((candZ (c.g₂ y (brTrueM c x y m0 r_vec ω_b))
                    (brKeff α I)).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))| ≤
                      brKeff α I ∧
                    evalHash brH_pos h z = evalHash brH_pos h
                      (Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))))) =
                    {Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b)))} := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz_c, _, hz_h⟩; by_contra hne
                    exact hZ z (by simpa [brGR_eq, hlb] using hz_c)
                      (by simpa [brGS_eq, hlb] using hne)
                      (by simpa [brGS_eq, hlb] using hz_h)
                  · rintro rfl
                    exact ⟨by simpa [brGS_eq, brGR_eq, hlb] using hZ_mem,
                      by simpa [brGS_eq, brGR_eq, hlb] using hS_val, rfl⟩
                have hcard1 : ((candZ (c.g₂ y (brTrueM c x y m0 r_vec ω_b))
                    (brKeff α I)).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))| ≤
                      brKeff α I ∧
                    evalHash brH_pos h z = evalHash brH_pos h
                      (Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))))).card =
                    1 := by rw [huc, Finset.card_singleton]
                simp only [hcard1, ↓reduceDIte] at hG
                have hmin : ((candZ (c.g₂ y (brTrueM c x y m0 r_vec ω_b))
                    (brKeff α I)).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))| ≤
                      brKeff α I ∧
                    evalHash brH_pos h z = evalHash brH_pos h
                      (Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))))).min'
                    (Finset.card_pos.mp (by omega)) =
                    Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))) := by
                  simp only [huc, Finset.min'_singleton]
                rw [hmin] at hG
                have h3 : c.accR ((cast (by simp [hlb]) y, brTrueM c x y m0 r_vec ω_b),
                    Int.ceil (Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b)))) ηR = true := by
                  by_contra hc; simp [hc] at hG
                exact ⟨by simpa [brGS_eq, hlb] using h1.1, by simpa [brGR_eq, hlb] using h2,
                  by simpa [hlb] using h1.2, by simpa [brGS_eq, hlb] using h3⟩
              · simp [h2] at hG
            · simp [hlb, h1, brRecvCheck_none] at hG
          · simp only [brHashOpt_eq] at hG
            have hm_eq' : liftPrefix (brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y)
                (brOfB hMr (c.sampleMr (cast (by simp [hlb]) x,
                  brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b)) =
                brTrueM c x y m0 r_vec ω_b := by
              have h := hm_eq _ rfl
              simp only [hlb, Bool.false_eq_true, ↓reduceDIte] at h; exact h
            have hb_eq' : c.sampleMr (cast (by simp [hlb]) x,
                brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b =
                brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩) := by
              simpa only [hlb, Bool.false_eq_true, ↓reduceDIte] using hb_eq
            rw [hm_eq', hb_eq'] at hG
            by_cases h1 : 0 < c.g₂ y (brTrueM c x y m0 r_vec ω_b) ∧
                c.accS (cast (by simp [hlb]) y, brTrueM c x y m0 r_vec ω_b)
                  (if brToB hMr (brTrueM c x y m0 r_vec ω_b ⟨r, by omega⟩)
                   then ηSt else ηSf) = true
            · simp only [hlb, Bool.false_eq_true, ↓reduceDIte, cast_cast, cast_eq, h1, and_self,
                ↓reduceIte, brRecvCheck_some] at hG
              by_cases h2 : 0 < c.g₁ x (brTrueM c x y m0 r_vec ω_b)
              · simp only [h2, ↓reduceIte] at hG
                have huc : ((candZ (c.g₁ x (brTrueM c x y m0 r_vec ω_b))
                    (brKeff α I)).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))| ≤
                      brKeff α I ∧
                    evalHash brH_pos h z = evalHash brH_pos h
                      (Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))))) =
                    {Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b)))} := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hz_c, _, hz_h⟩; by_contra hne
                    exact hZ z (by simpa [brGR_eq, hlb] using hz_c)
                      (by simpa [brGS_eq, hlb] using hne)
                      (by simpa [brGS_eq, hlb] using hz_h)
                  · rintro rfl
                    exact ⟨by simpa [brGS_eq, brGR_eq, hlb] using hZ_mem,
                      by simpa [brGS_eq, brGR_eq, hlb] using hS_val, rfl⟩
                have hcard1 : ((candZ (c.g₁ x (brTrueM c x y m0 r_vec ω_b))
                    (brKeff α I)).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))| ≤
                      brKeff α I ∧
                    evalHash brH_pos h z = evalHash brH_pos h
                      (Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))))).card =
                    1 := by rw [huc, Finset.card_singleton]
                simp only [hcard1, ↓reduceDIte] at hG
                have hmin : ((candZ (c.g₁ x (brTrueM c x y m0 r_vec ω_b))
                    (brKeff α I)).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₁ x (brTrueM c x y m0 r_vec ω_b))| ≤
                      brKeff α I ∧
                    evalHash brH_pos h z = evalHash brH_pos h
                      (Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))))).min'
                    (Finset.card_pos.mp (by omega)) =
                    Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b))) := by
                  simp only [huc, Finset.min'_singleton]
                rw [hmin] at hG
                have h3 : c.accR ((cast (by simp [hlb]) x, brTrueM c x y m0 r_vec ω_b),
                    Int.ceil (Real.logb 2 (c.g₂ y (brTrueM c x y m0 r_vec ω_b)))) ηR = true := by
                  by_contra hc; simp [hc] at hG
                exact ⟨by simpa [brGS_eq, hlb] using h1.1, by simpa [brGR_eq, hlb] using h2,
                  by simpa [hlb] using h1.2, by simpa [brGS_eq, hlb] using h3⟩
              · simp [h2] at hG
            · simp [hlb, h1, brRecvCheck_none] at hG
        have hGd : brGood c x y ω := ⟨hE, hSZ.1, hQ, hSZ.2⟩
        simp only [hGd, not_true_eq_false, and_false, ↓reduceIte]; positivity
      · simp only [hG, hE, true_and]; rw [not_and_or] at hSZ
        simp only [hSZ, ↓reduceIte]
        by_cases hGd : brGood c x y ω <;> simp [hGd]
    · simp [hG, hE, brGood]
  · simp [hG]
/-- Round-simulation mismatch component of `brBad_le`. -/
private theorem brBad_term1 (c : BoundedRoundCtx hr hMr p f α I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brG c xy.1 xy.2 ω ∧
          ¬brE c xy.1 xy.2 ω) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
    ((r - 1 : ℕ) : ℝ) * brEps α I r := by
  classical
  have hpt_r : ∀ x y,
      ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (if brG c x y ω ∧ ¬brE c x y ω then (1 : ℝ) else 0) ≤
        ((r - 1 : ℕ) : ℝ) * brEps α I r := by
    intro x y
    have hsub_j : ∀ ω : brOmegaMain c, brG c x y ω ∧ ¬brE c x y ω →
        ∃ j : Fin (r - 1),
          let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y
          if hodd : (j.val + 1) % 2 = 1 then
            brOutBAj c j hodd (y, pre) (ω.2.1 j) (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠
              some (brOutAAj c j hodd (x, pre) (ω.2.1 j)) ∧
          brOutBAj c j hodd (y, pre) (ω.2.1 j) (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠ none
        else
          brOutABj c j hodd (x, pre) (ω.2.1 j) (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠
            some (brOutBBj c j hodd (y, pre) (ω.2.1 j)) ∧
          brOutABj c j hodd (x, pre) (ω.2.1 j) (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠
            none := by
      rintro ⟨m0, r_vec, ω_b, ηSf, ηSt, ηR, h⟩ ⟨hG, hnE⟩
      have hab_r : (brSimRun c r ⟨by omega, le_rfl⟩ m0 r_vec x y).2.2.1 = false ∧
          (brSimRun c r ⟨by omega, le_rfl⟩ m0 r_vec x y).2.2.2 = false := by
        dsimp only [brG] at hG; rw [brProtoOutOpt_eq] at hG; dsimp only at hG
        by_contra hc
        have hor : ((brSimRun c r ⟨by omega, le_rfl⟩ m0 r_vec x y).2.2.1 ||
            (brSimRun c r ⟨by omega, le_rfl⟩ m0 r_vec x y).2.2.2) = true := by
          cases h1 : (brSimRun c r ⟨by omega, le_rfl⟩ m0 r_vec x y).2.2.1 <;>
            cases h2 : (brSimRun c r ⟨by omega, le_rfl⟩ m0 r_vec x y).2.2.2 <;> simp_all
        simp only [hor, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hG
      have hab_all : ∀ k (hk : 1 ≤ k ∧ k ≤ r),
          (brSimRun c k hk m0 r_vec x y).2.2.1 = false ∧
          (brSimRun c k hk m0 r_vec x y).2.2.2 = false := by
        suffices hmono : ∀ (d : ℕ) (k : ℕ) (hk : 1 ≤ k ∧ k + d ≤ r),
            (brSimRun c (k + d) ⟨by omega, hk.2⟩ m0 r_vec x y).2.2.1 = false →
            (brSimRun c (k + d) ⟨by omega, hk.2⟩ m0 r_vec x y).2.2.2 = false →
            (brSimRun c k ⟨hk.1, by omega⟩ m0 r_vec x y).2.2.1 = false ∧
            (brSimRun c k ⟨hk.1, by omega⟩ m0 r_vec x y).2.2.2 = false by
          intro k hk
          have hcast_sim : ∀ (n : ℕ) (hn : n = r) (hn1 : 1 ≤ n ∧ n ≤ r),
              (brSimRun c n hn1 m0 r_vec x y).2.2.1 = false ∧
              (brSimRun c n hn1 m0 r_vec x y).2.2.2 = false := by
            rintro _ rfl _; exact hab_r
          have hsr := hcast_sim (k + (r - k)) (by omega) ⟨by omega, by omega⟩
          exact hmono (r - k) k ⟨hk.1, by omega⟩ hsr.1 hsr.2
        intro d; induction d with
        | zero => intro k hk h1 h2; exact ⟨h1, h2⟩
        | succ d ih =>
          intro k hk h1 h2
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + d ≠ 0)
          have hstep : brSimRun c (k + (d + 1)) ⟨by omega, hk.2⟩ m0 r_vec x y =
              brStepSim c (k + d) ⟨by omega, by omega⟩ r_vec x y
                (brSimRun c (k + d) ⟨by omega, by omega⟩ m0 r_vec x y).1
                (brSimRun c (k + d) ⟨by omega, by omega⟩ m0 r_vec x y).2.1
                (brSimRun c (k + d) ⟨by omega, by omega⟩ m0 r_vec x y).2.2.1
                (brSimRun c (k + d) ⟨by omega, by omega⟩ m0 r_vec x y).2.2.2 := by
            have haux : ∀ (b : ℕ) (hb : b = k' + 1) (h1 : 1 ≤ b + 1 ∧ b + 1 ≤ r)
                (h2 : 1 ≤ b ∧ b ≤ r) (h3 : 1 ≤ b ∧ b ≤ r - 1),
                brSimRun c (b + 1) h1 m0 r_vec x y =
                  brStepSim c b h3 r_vec x y
                    (brSimRun c b h2 m0 r_vec x y).1
                    (brSimRun c b h2 m0 r_vec x y).2.1
                    (brSimRun c b h2 m0 r_vec x y).2.2.1
                    (brSimRun c b h2 m0 r_vec x y).2.2.2 := by
              rintro _ rfl _ _ _
              exact brSimRun_succ c k' (by omega) m0 r_vec x y
            exact haux (k + d) hk' ⟨by omega, hk.2⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          rw [hstep, brStepSim_eq] at h1 h2; dsimp only at h1 h2
          split_ifs at h1 h2
          · exact ih k ⟨hk.1, by omega⟩ h1
              (by cases h : (brSimRun c (k + d) _ m0 r_vec x y).2.2.2 <;> simp_all)
          · exact ih k ⟨hk.1, by omega⟩
              (by cases h : (brSimRun c (k + d) _ m0 r_vec x y).2.2.1 <;> simp_all) h2
      let Bad : ℕ → Prop := fun k => ∃ hk : 1 ≤ k ∧ k ≤ r,
        (brSimRun c k hk m0 r_vec x y).1 ≠ brTruePre c k hk m0 r_vec x y ∨
        (brSimRun c k hk m0 r_vec x y).2.1 ≠ brTruePre c k hk m0 r_vec x y
      have hBad_r : Bad r := ⟨⟨by omega, le_rfl⟩, by
        by_contra h; push Not at h; exact hnE ⟨h.1, h.2, hab_r.1, hab_r.2⟩⟩
      obtain ⟨k0, ⟨⟨hk0_1, hk0_r⟩, hk0_bad⟩, hk0_min⟩ :
          ∃ k0, Bad k0 ∧ ∀ n < k0, ¬Bad n :=
        ⟨Nat.find (⟨r, hBad_r⟩ : ∃ k, Bad k),
         Nat.find_spec (⟨r, hBad_r⟩ : ∃ k, Bad k),
         fun n hn => Nat.find_min (⟨r, hBad_r⟩ : ∃ k, Bad k) hn⟩
      have hk0_ge2 : 2 ≤ k0 := by
        by_contra hlt
        have h1_not : ¬Bad 1 := by
          rintro ⟨_, hbad1⟩; simp [brSimRun_one, brTruePre_one] at hbad1
        have hk01 : k0 = 1 := by omega
        subst hk01
        exact h1_not ⟨⟨hk0_1, hk0_r⟩, hk0_bad⟩
      have hprev_eq : (brSimRun c (k0 - 1) ⟨by omega, by omega⟩ m0 r_vec x y).1 =
          brTruePre c (k0 - 1) ⟨by omega, by omega⟩ m0 r_vec x y ∧
          (brSimRun c (k0 - 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.1 =
          brTruePre c (k0 - 1) ⟨by omega, by omega⟩ m0 r_vec x y := by
        have hnb : ¬Bad (k0 - 1) := hk0_min (k0 - 1) (by omega)
        by_contra hc; apply hnb; refine ⟨⟨by omega, by omega⟩, ?_⟩
        by_cases h1 : (brSimRun c (k0 - 1) ⟨by omega, by omega⟩ m0 r_vec x y).1 =
            brTruePre c (k0 - 1) ⟨by omega, by omega⟩ m0 r_vec x y
        · right; exact fun h2 => hc ⟨h1, h2⟩
        · left; exact h1
      have hstep_succ : ∀ (k' : ℕ) (hk' : k' + 2 ≤ r),
          ((brSimRun c (k' + 2) ⟨by omega, hk'⟩ m0 r_vec x y).1 ≠
            brTruePre c (k' + 2) ⟨by omega, hk'⟩ m0 r_vec x y ∨
           (brSimRun c (k' + 2) ⟨by omega, hk'⟩ m0 r_vec x y).2.1 ≠
            brTruePre c (k' + 2) ⟨by omega, hk'⟩ m0 r_vec x y) →
          (brSimRun c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y).1 =
            brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y →
          (brSimRun c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y).2.1 =
            brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y →
          let j0 : Fin (r - 1) := ⟨k', by omega⟩
          let pre := brTruePre c (j0.val + 1) ⟨by omega, by omega⟩ m0 r_vec x y
          if hodd : (j0.val + 1) % 2 = 1 then
            brOutBAj c j0 hodd (y, pre) (r_vec j0) (brSendAj c j0 hodd (x, pre) (r_vec j0)) ≠
              some (brOutAAj c j0 hodd (x, pre) (r_vec j0)) ∧
            brOutBAj c j0 hodd (y, pre) (r_vec j0) (brSendAj c j0 hodd (x, pre) (r_vec j0)) ≠
              none
          else
            brOutABj c j0 hodd (x, pre) (r_vec j0) (brSendBj c j0 hodd (y, pre) (r_vec j0)) ≠
              some (brOutBBj c j0 hodd (y, pre) (r_vec j0)) ∧
            brOutABj c j0 hodd (x, pre) (r_vec j0) (brSendBj c j0 hodd (y, pre) (r_vec j0)) ≠
              none := by
        intro k' hk' hbad_m hprevA hprevB
        have hab_m := hab_all (k' + 2) ⟨by omega, hk'⟩
        rw [brSimRun_succ c k' hk' m0 r_vec x y, brTruePre_succ c k' hk' m0 r_vec x y]
          at hbad_m
        rw [brSimRun_succ c k' hk' m0 r_vec x y] at hab_m
        rw [brStepSim_eq] at hbad_m hab_m; dsimp only at hbad_m hab_m
        simp only [Nat.add_sub_cancel, castPrefixLT_rfl, hprevA, hprevB] at hbad_m hab_m
        dsimp only
        split_ifs at hbad_m hab_m ⊢ with hodd
        · have hnone : (brOutBAj c ⟨k', by omega⟩ hodd
              (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendAj c ⟨k', by omega⟩ hodd
                (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩))).isNone = false := by
            cases h : brOutBAj c ⟨k', by omega⟩ hodd
              (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendAj c ⟨k', by omega⟩ hodd
                (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) <;> simp_all
          have hne_none : brOutBAj c ⟨k', by omega⟩ hodd
              (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendAj c ⟨k', by omega⟩ hodd
                (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) ≠ none := by intro hc; simp [hc] at hnone
          have hne_some : brOutBAj c ⟨k', by omega⟩ hodd
              (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendAj c ⟨k', by omega⟩ hodd
                (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) ≠
              some (brOutAAj c ⟨k', by omega⟩ hodd
                (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) := by
            intro hsome
            rcases hbad_m with h1 | h2
            · exact h1 rfl
            · exact h2 (by simp [hsome])
          exact ⟨hne_some, hne_none⟩
        · have hnone : (brOutABj c ⟨k', by omega⟩ hodd
              (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendBj c ⟨k', by omega⟩ hodd
                (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩))).isNone = false := by
            cases h : brOutABj c ⟨k', by omega⟩ hodd
              (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendBj c ⟨k', by omega⟩ hodd
                (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) <;> simp_all
          have hne_none : brOutABj c ⟨k', by omega⟩ hodd
              (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendBj c ⟨k', by omega⟩ hodd
                (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) ≠ none := by intro hc; simp [hc] at hnone
          have hne_some : brOutABj c ⟨k', by omega⟩ hodd
              (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y) (r_vec ⟨k', by omega⟩)
              (brSendBj c ⟨k', by omega⟩ hodd
                (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) ≠
              some (brOutBBj c ⟨k', by omega⟩ hodd
                (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                (r_vec ⟨k', by omega⟩)) := by
            intro hsome
            rcases hbad_m with h1 | h2
            · exact h1 (by simp [hsome])
            · exact h2 rfl
          exact ⟨hne_some, hne_none⟩
      obtain ⟨k', rfl⟩ : ∃ k', k0 = k' + 2 := ⟨k0 - 2, by omega⟩
      exact ⟨⟨k', by omega⟩,
        hstep_succ k' hk0_r hk0_bad hprev_eq.1 hprev_eq.2⟩
    calc
      _ ≤ ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
            ∑ j : Fin (r - 1),
              (if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y
                   if hodd : (j.val + 1) % 2 = 1 then
                     brOutBAj c j hodd (y, pre) (ω.2.1 j)
                       (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠
                       some (brOutAAj c j hodd (x, pre) (ω.2.1 j)) ∧
                     brOutBAj c j hodd (y, pre) (ω.2.1 j)
                       (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠ none
                   else
                     brOutABj c j hodd (x, pre) (ω.2.1 j)
                       (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠
                       some (brOutBBj c j hodd (y, pre) (ω.2.1 j)) ∧
                     brOutABj c j hodd (x, pre) (ω.2.1 j)
                       (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠ none)
               then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with h
        · obtain ⟨j0, hj0⟩ := hsub_j ω h
          have hle := Finset.single_le_sum (f := fun j : Fin (r - 1) =>
            if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y
                if hodd : (j.val + 1) % 2 = 1 then
                  brOutBAj c j hodd (y, pre) (ω.2.1 j)
                    (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠
                    some (brOutAAj c j hodd (x, pre) (ω.2.1 j)) ∧
                  brOutBAj c j hodd (y, pre) (ω.2.1 j)
                    (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠ none
                else
                  brOutABj c j hodd (x, pre) (ω.2.1 j)
                    (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠
                    some (brOutBBj c j hodd (y, pre) (ω.2.1 j)) ∧
                  brOutABj c j hodd (x, pre) (ω.2.1 j)
                    (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠ none)
            then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
          exact le_trans (by simp [hj0]) hle
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      _ = ∑ j : Fin (r - 1), ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
            (if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y
                 if hodd : (j.val + 1) % 2 = 1 then
                   brOutBAj c j hodd (y, pre) (ω.2.1 j)
                     (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠
                     some (brOutAAj c j hodd (x, pre) (ω.2.1 j)) ∧
                   brOutBAj c j hodd (y, pre) (ω.2.1 j)
                     (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠ none
                 else
                   brOutABj c j hodd (x, pre) (ω.2.1 j)
                     (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠
                     some (brOutBBj c j hodd (y, pre) (ω.2.1 j)) ∧
                   brOutABj c j hodd (x, pre) (ω.2.1 j)
                     (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠ none)
             then (1 : ℝ) else 0) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _j : Fin (r - 1), brEps α I r := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdrop : (∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
              (if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ ω.1 ω.2.1 x y
                   if hodd : (j.val + 1) % 2 = 1 then
                     brOutBAj c j hodd (y, pre) (ω.2.1 j)
                       (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠
                       some (brOutAAj c j hodd (x, pre) (ω.2.1 j)) ∧
                     brOutBAj c j hodd (y, pre) (ω.2.1 j)
                       (brSendAj c j hodd (x, pre) (ω.2.1 j)) ≠ none
                   else
                     brOutABj c j hodd (x, pre) (ω.2.1 j)
                       (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠
                       some (brOutBBj c j hodd (y, pre) (ω.2.1 j)) ∧
                     brOutABj c j hodd (x, pre) (ω.2.1 j)
                       (brSendBj c j hodd (y, pre) (ω.2.1 j)) ≠ none)
               then (1 : ℝ) else 0)) =
            ∑ m0 : M 0, (margM0 p m0).toReal *
              ∑ r_vec : brOmegaRound c, (brNuRound c r_vec).toReal *
                (if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0 r_vec x y
                     if hodd : (j.val + 1) % 2 = 1 then
                       brOutBAj c j hodd (y, pre) (r_vec j)
                         (brSendAj c j hodd (x, pre) (r_vec j)) ≠
                         some (brOutAAj c j hodd (x, pre) (r_vec j)) ∧
                       brOutBAj c j hodd (y, pre) (r_vec j)
                         (brSendAj c j hodd (x, pre) (r_vec j)) ≠ none
                     else
                       brOutABj c j hodd (x, pre) (r_vec j)
                         (brSendBj c j hodd (y, pre) (r_vec j)) ≠
                         some (brOutBBj c j hodd (y, pre) (r_vec j)) ∧
                       brOutABj c j hodd (x, pre) (r_vec j)
                         (brSendBj c j hodd (y, pre) (r_vec j)) ≠ none)
                 then (1 : ℝ) else 0) := by
          rw [sum_brOmegaMain]
          simp_rw [brNuMain_apply]
          refine Finset.sum_congr rfl fun m0 _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun r_vec _ => ?_
          simp_rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
        rw [hdrop]
        have hindep_j : ∀ m0 (r_vec : brOmegaRound c) (rj : brRj c j),
            brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0 (Function.update r_vec j rj) x y =
            brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0 r_vec x y := by
          intro m0 r_vec rj
          have hgen : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ j.val + 1),
              brTruePre c k ⟨hk.1, by omega⟩ m0 (Function.update r_vec j rj) x y =
              brTruePre c k ⟨hk.1, by omega⟩ m0 r_vec x y := by
            intro k; induction k with
            | zero => intro hk; omega
            | succ k ih =>
              intro hk; by_cases hk0 : k = 0
              · subst hk0; simp [brTruePre_one]
              · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
                rw [brTruePre_succ c k' (by omega), brTruePre_succ c k' (by omega),
                  ih ⟨by omega, by omega⟩]
                have hlt : k' < j.val := by omega
                have hne : (⟨k', by omega⟩ : Fin (r - 1)) ≠ j := Fin.ne_of_lt hlt
                simp [Function.update_of_ne hne]
          exact hgen (j.val + 1) ⟨by omega, le_rfl⟩
        let eR : brOmegaRound c ≃
            brRj c j × (∀ k : { k : Fin (r - 1) // k ≠ j }, brRj c k.1) :=
          { toFun := fun rv => (rv j, fun k => rv k.1)
            invFun := fun z k => if hk : k = j then hk ▸ z.1 else z.2 ⟨k, hk⟩
            left_inv := fun rv => funext fun k => by
              by_cases hk : k = j
              · subst hk; simp
              · simp [hk]
            right_inv := fun ⟨a, b⟩ =>
              Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
        have hRj_ne : Nonempty (brRj c j) := by
          obtain ⟨r0, _⟩ := (brRhoJ c j).support_nonempty; exact ⟨r0⟩
        have hinner : ∀ m0, (∑ r_vec : brOmegaRound c, (brNuRound c r_vec).toReal *
              (if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0 r_vec x y
                   if hodd : (j.val + 1) % 2 = 1 then
                     brOutBAj c j hodd (y, pre) (r_vec j)
                       (brSendAj c j hodd (x, pre) (r_vec j)) ≠
                       some (brOutAAj c j hodd (x, pre) (r_vec j)) ∧
                     brOutBAj c j hodd (y, pre) (r_vec j)
                       (brSendAj c j hodd (x, pre) (r_vec j)) ≠ none
                   else
                     brOutABj c j hodd (x, pre) (r_vec j)
                       (brSendBj c j hodd (y, pre) (r_vec j)) ≠
                       some (brOutBBj c j hodd (y, pre) (r_vec j)) ∧
                     brOutABj c j hodd (x, pre) (r_vec j)
                       (brSendBj c j hodd (y, pre) (r_vec j)) ≠ none)
               then (1 : ℝ) else 0)) ≤ brEps α I r := fun m0 => by
          rw [← eR.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          let ν_rest : PMF (∀ k : { k : Fin (r - 1) // k ≠ j }, brRj c k.1) :=
            PMF.pi fun k => brRhoJ c k.1
          have hprod_eq : ∀ rj rest, (brNuRound c (eR.symm (rj, rest))).toReal =
              (brRhoJ c j rj).toReal * (ν_rest rest).toReal := by
            intro rj rest
            simp only [brNuRound_eq, ν_rest, PMF.pi_apply, ENNReal.toReal_prod, eR,
              Equiv.coe_fn_symm_mk]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceDIte]; congr 1
            refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
              (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
          simp_rw [hprod_eq]
          have hpre_ind : ∀ rj rest,
              brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0 (eR.symm (rj, rest)) x y =
              brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0
                (eR.symm (Classical.arbitrary _, rest)) x y := by
            intro rj rest
            have heq : eR.symm (rj, rest) =
                Function.update (eR.symm (Classical.arbitrary _, rest)) j rj := by
              funext k; by_cases hk : k = j
              · subst hk; simp [eR]
              · simp [eR, hk]
            rw [heq]; exact hindep_j m0 _ rj
          calc
            _ = ∑ rest, (ν_rest rest).toReal *
                  ∑ rj : brRj c j, (brRhoJ c j rj).toReal *
                    (if (let pre := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0
                            (eR.symm (Classical.arbitrary _, rest)) x y
                         if hodd : (j.val + 1) % 2 = 1 then
                           brOutBAj c j hodd (y, pre) rj (brSendAj c j hodd (x, pre) rj) ≠
                             some (brOutAAj c j hodd (x, pre) rj) ∧
                           brOutBAj c j hodd (y, pre) rj (brSendAj c j hodd (x, pre) rj) ≠ none
                         else
                           brOutABj c j hodd (x, pre) rj (brSendBj c j hodd (y, pre) rj) ≠
                             some (brOutBBj c j hodd (y, pre) rj) ∧
                           brOutABj c j hodd (x, pre) rj (brSendBj c j hodd (y, pre) rj) ≠ none)
                     then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun rest _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rj _ => ?_
              rw [hpre_ind rj rest]; simp only [eR, Equiv.coe_fn_symm_mk, ↓reduceDIte]; ring
            _ ≤ ∑ rest, (ν_rest rest).toReal * brEps α I r := by
              refine Finset.sum_le_sum fun rest _ =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hcast_pmf : ∀ {α' β' : Type} (h : PMF α' = PMF β') (h' : β' = α')
                  (μ : PMF α') (b : β'), (cast h μ) b = μ (cast h' b) := by
                rintro _ _ _ rfl _ _; rfl
              let pre0 := brTruePre c (j.val + 1) ⟨by omega, by omega⟩ m0
                (eR.symm (Classical.arbitrary _, rest)) x y
              split_ifs with hodd
              · have hw := (brPkgOdd c j hodd).hwrong (x, pre0) (y, pre0)
                rw [PMF.toOuterMeasure_apply_toReal] at hw
                have hsc : (∑ rj : brRj c j, (brRhoJ c j rj).toReal *
                    (if brOutBAj c j hodd (y, pre0) rj (brSendAj c j hodd (x, pre0) rj) ≠
                        some (brOutAAj c j hodd (x, pre0) rj) ∧
                      brOutBAj c j hodd (y, pre0) rj (brSendAj c j hodd (x, pre0) rj) ≠ none
                     then (1 : ℝ) else 0)) =
                    ∑ rj : (brPkgOdd c j hodd).R,
                      if (brPkgOdd c j hodd).outB (y, pre0) rj
                          ((brPkgOdd c j hodd).sendA (x, pre0) rj) ≠
                          some ((brPkgOdd c j hodd).outA (x, pre0) rj) ∧
                        (brPkgOdd c j hodd).outB (y, pre0) rj
                          ((brPkgOdd c j hodd).sendA (x, pre0) rj) ≠ none
                      then ((brPkgOdd c j hodd).ρ rj).toReal else 0 := by
                  refine Fintype.sum_equiv (Equiv.cast (by simp [brRj_eq, hodd])) _ _ fun rj => ?_
                  have hρ : brRhoJ c j rj =
                      (brPkgOdd c j hodd).ρ (cast (by simp [brRj_eq, hodd]) rj) := by
                    rw [brRhoJ_odd c j hodd]
                    exact hcast_pmf _ (by simp [brRj_eq, hodd]) _ _
                  rw [hρ]
                  simp only [brOutBAj_apply, brSendAj_apply, brOutAAj_apply, Equiv.cast_apply,
                    cast_cast, cast_eq]
                  exact mul_ite_one_zero Iff.rfl _
                rw [hsc]; exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by
                  simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl)) hw
              · have hw := (brPkgEven c j hodd).hwrong (y, pre0) (x, pre0)
                rw [PMF.toOuterMeasure_apply_toReal] at hw
                have hsc : (∑ rj : brRj c j, (brRhoJ c j rj).toReal *
                    (if brOutABj c j hodd (x, pre0) rj (brSendBj c j hodd (y, pre0) rj) ≠
                        some (brOutBBj c j hodd (y, pre0) rj) ∧
                      brOutABj c j hodd (x, pre0) rj (brSendBj c j hodd (y, pre0) rj) ≠ none
                     then (1 : ℝ) else 0)) =
                    ∑ rj : (brPkgEven c j hodd).R,
                      if (brPkgEven c j hodd).outB (x, pre0) rj
                          ((brPkgEven c j hodd).sendA (y, pre0) rj) ≠
                          some ((brPkgEven c j hodd).outA (y, pre0) rj) ∧
                        (brPkgEven c j hodd).outB (x, pre0) rj
                          ((brPkgEven c j hodd).sendA (y, pre0) rj) ≠ none
                      then ((brPkgEven c j hodd).ρ rj).toReal else 0 := by
                  refine Fintype.sum_equiv (Equiv.cast (by simp [brRj_eq, hodd])) _ _ fun rj => ?_
                  have hρ : brRhoJ c j rj =
                      (brPkgEven c j hodd).ρ (cast (by simp [brRj_eq, hodd]) rj) := by
                    rw [brRhoJ_even c j hodd]
                    exact hcast_pmf _ (by simp [brRj_eq, hodd]) _ _
                  rw [hρ]
                  simp only [brOutABj_apply, brSendBj_apply, brOutBBj_apply, Equiv.cast_apply,
                    cast_cast, cast_eq]
                  exact mul_ite_one_zero Iff.rfl _
                rw [hsc]; exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by
                  simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl)) hw
            _ = brEps α I r := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
        calc
          _ ≤ ∑ m0 : M 0, (margM0 p m0).toReal * brEps α I r :=
            Finset.sum_le_sum fun m0 _ =>
              mul_le_mul_of_nonneg_left (hinner m0) ENNReal.toReal_nonneg
          _ = brEps α I r := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      _ = ((r - 1 : ℕ) : ℝ) * brEps α I r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => congrArg _
    (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl))).trans_le
    ((Finset.sum_le_sum fun xy _ =>
      mul_le_mul_of_nonneg_left (hpt_r xy.1 xy.2) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]))

theorem brBad_le (c : BoundedRoundCtx hr hMr p f α I) :
    ∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
        (@ite _ (brG c xy.1 xy.2 ω ∧
          ¬brGood c xy.1 xy.2 ω) (Classical.propDecidable _) ((1 : ℝ)) (0)) ≤
    ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r := by
  classical
  have hterm1 := brBad_term1 c
  have hterm2 := brBad_term2 c
  calc
    _ ≤ (∑ xy : X × Y, (margXY p xy).toReal *
            ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
              (@ite _ (brG c xy.1 xy.2 ω ∧ ¬brE c xy.1 xy.2 ω)
                (Classical.propDecidable _) (1 : ℝ) 0)) +
        (∑ xy : X × Y, (margXY p xy).toReal *
            ∑ ω : brOmegaMain c, (brNuMain c ω).toReal *
              (@ite _ (brG c xy.1 xy.2 ω ∧ brE c xy.1 xy.2 ω ∧
                  ((xy.1, xy.2, brTrueM c xy.1 xy.2 ω.1 ω.2.1 ω.2.2.1) ∉ brSeff c.g₁ c.g₂ α I ∨
                   ¬brZ c xy.1 xy.2 ω)) (Classical.propDecidable _) (1 : ℝ) 0)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun xy _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (brBad_split c xy.1 xy.2 ω) ENNReal.toReal_nonneg
    _ ≤ ((r - 1 : ℕ) : ℝ) * brEps α I r + (2 * brKeff α I + 3) * brEps α I r :=
      add_le_add hterm1 hterm2
    _ ≤ ((r : ℝ) + 2 * brKeff α I + 4) * brEps α I r := by
      have hε0 : 0 < brEps α I r := brEps_pos
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      nlinarith

/-! ### Round-matching probability lower bound on `setTRounds` -/

theorem brE_prob (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y) (m : Transcript M)
    (hmem : (x, y, m) ∈ setTRounds p I (brMval α I) brK ∩ p.support) :
    (1 - ((r - 1 : ℕ) : ℝ) * brEps α I r) * (p (x, y, m)).toReal ≤
    (margXY p (x, y)).toReal *
      ∑ z : M 0 × brOmegaRound c × c.Ω_b,
        @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
          brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)) (Classical.propDecidable _) ((brNuT c z).toReal) (0) := by
  classical
  have hS_ne : Nonempty c.Ω_S := by obtain ⟨s, _⟩ := c.ν_S.support_nonempty; exact ⟨s⟩
  have hR_ne : Nonempty c.Ω_R := by obtain ⟨s, _⟩ := c.ν_R.support_nonempty; exact ⟨s⟩
  rcases hmem with ⟨hT, hpm⟩
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hpm
  have hpx : ∀ i : Fin (r + 1), 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal := fun i =>
    lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun u => (u.1, prefixLT u.2.2 i)) (x, y, m)))
  have hpy : ∀ i : Fin (r + 1), 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal := fun i =>
    lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply p (fun u => (u.2.1, prefixLT u.2.2 i)) (x, y, m)))
  have hfail_j : ∀ z : M 0 × brOmegaRound c × c.Ω_b,
      brTrueM c x y z.1 z.2.1 z.2.2 = m →
      ¬brE c x y (z.1, z.2.1, z.2.2,
        Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
        fun _ => ⟨0, brH_pos⟩) →
      ∃ j : Fin (r - 1),
        if hodd : (j.val + 1) % 2 = 1 then
          brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j) =
            m ⟨j.val + 1, by omega⟩ ∧
          brOutBAj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)
            (brSendAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)) ≠
            some (m ⟨j.val + 1, by omega⟩)
        else
          brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j) =
            m ⟨j.val + 1, by omega⟩ ∧
          brOutABj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)
            (brSendBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)) ≠
            some (m ⟨j.val + 1, by omega⟩) := by
    intro ⟨m0, r_vec, ω_b⟩ htm hnE
    by_contra hall; push Not at hall
    have hiff_m := (brTrueM_iff c x y m m0 r_vec ω_b).mp htm
    have hsim_eq : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ r),
        brSimRun c k hk m0 r_vec x y =
          (brTruePre c k hk m0 r_vec x y, brTruePre c k hk m0 r_vec x y, false, false) := by
      intro k; induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk; by_cases hk0 : k = 0
        · subst hk0; simp [brSimRun_one, brTruePre_one]
        · have hprev := ih ⟨by omega, by omega⟩
          have hpre_eq : brTruePre c k ⟨by omega, by omega⟩ m0 r_vec x y =
              prefixLT m ⟨k, by omega⟩ := by
            have hk1 : 1 ≤ k := by omega
            have hkr : k ≤ r := by omega
            rw [← htm]; funext u
            have hsub : ∀ (d : ℕ) (hd : k + d ≤ r) (u : { u : Fin (r + 1) // u.val < k }),
                brTruePre c (k + d) ⟨by omega, hd⟩ m0 r_vec x y
                  ⟨u.1, by dsimp; have := u.2; omega⟩ =
                brTruePre c k ⟨hk1, hkr⟩ m0 r_vec x y u := by
              intro d; induction d with
              | zero => intro _ u; rfl
              | succ d ihd =>
                intro hd u
                have h2 : brTruePre c ((k + d) + 1) ⟨by omega, by omega⟩ m0 r_vec x y
                      ⟨u.1, by dsimp; have := u.2; omega⟩ =
                    brTruePre c (k + d) ⟨by omega, by omega⟩ m0 r_vec x y
                      ⟨u.1, by dsimp; have := u.2; omega⟩ := by
                  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + d ≠ 0)
                  have hu_lt : u.1.val < k' + 1 := by have := u.2; omega
                  have haux : ∀ (a b : ℕ) (ha : a = k' + 2) (hb : b = k' + 1)
                      (h1 : 1 ≤ a ∧ a ≤ r) (h2 : 1 ≤ b ∧ b ≤ r)
                      (hu1 : u.1.val < (⟨a, by omega⟩ : Fin (r + 1)).val)
                      (hu2 : u.1.val < (⟨b, by omega⟩ : Fin (r + 1)).val),
                      brTruePre c a h1 m0 r_vec x y ⟨u.1, hu1⟩ =
                      brTruePre c b h2 m0 r_vec x y ⟨u.1, hu2⟩ := by
                    rintro _ _ rfl rfl _ _ _ _
                    rw [brTruePre_succ c k' (by omega)]; dsimp only [snocPrefix_apply]
                    simp only [hu_lt, ↓reduceDIte]
                  exact haux _ _ (by omega) hk' _ _ _ _
                exact h2.trans (ihd (by omega) u)
            have hsr := hsub (r - k) (by omega) u
            have hcast_pre : ∀ (n : ℕ) (hn : n = r) (hn1 : 1 ≤ n ∧ n ≤ r)
                (hu1 : u.1.val < (⟨n, by omega⟩ : Fin (r + 1)).val)
                (hu2 : u.1.val < (⟨r, by omega⟩ : Fin (r + 1)).val),
                brTruePre c n hn1 m0 r_vec x y ⟨u.1, hu1⟩ =
                brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y ⟨u.1, hu2⟩ := by
              rintro _ rfl _ _ _; rfl
            rw [hcast_pre (k + (r - k)) (by omega)] at hsr
            simpa [brTrueM_eq, liftPrefix_apply, prefixLT_apply,
              show u.1.val < r by have := u.2; omega] using hsr.symm
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          let j0 : Fin (r - 1) := ⟨k', by omega⟩
          have hhj := hall j0
          have h1_all := hiff_m.2.1 j0
          rw [brSimRun_succ c k' hk.2 m0 r_vec x y, hprev,
            brStepSim_succ c k' hk.2 r_vec x y, brTruePre_succ c k' hk.2 m0 r_vec x y]
          dsimp only
          split_ifs with hodd
          · dsimp only [j0] at h1_all hhj
            simp only [hodd, ↓reduceDIte] at h1_all hhj
            have h2 : brOutBAj c ⟨k', by omega⟩ hodd (y, prefixLT m ⟨k' + 1, by omega⟩)
                (r_vec ⟨k', by omega⟩) (brSendAj c ⟨k', by omega⟩ hodd
                  (x, prefixLT m ⟨k' + 1, by omega⟩) (r_vec ⟨k', by omega⟩)) =
                some (m ⟨k' + 1, by omega⟩) :=
              Classical.not_not.mp fun hn => hhj ⟨h1_all, hn⟩
            simp only [hpre_eq, h1_all, h2, Option.getD_some, Option.isNone_some, Bool.or_false]
          · dsimp only [j0] at h1_all hhj
            simp only [hodd, ↓reduceDIte] at h1_all hhj
            have h2 : brOutABj c ⟨k', by omega⟩ hodd (x, prefixLT m ⟨k' + 1, by omega⟩)
                (r_vec ⟨k', by omega⟩) (brSendBj c ⟨k', by omega⟩ hodd
                  (y, prefixLT m ⟨k' + 1, by omega⟩) (r_vec ⟨k', by omega⟩)) =
                some (m ⟨k' + 1, by omega⟩) :=
              Classical.not_not.mp fun hn => hhj ⟨h1_all, hn⟩
            simp only [hpre_eq, h1_all, h2, Option.getD_some, Option.isNone_some, Bool.or_false]
    have hr_eq := hsim_eq r ⟨by omega, le_rfl⟩
    exact hnE ⟨by rw [hr_eq], by rw [hr_eq], by rw [hr_eq], by rw [hr_eq]⟩
  let badJ (j : Fin (r - 1)) (z : M 0 × brOmegaRound c × c.Ω_b) : Prop :=
    if hodd : (j.val + 1) % 2 = 1 then
      brOutBAj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)
        (brSendAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)) ≠
        some (m ⟨j.val + 1, by omega⟩)
    else
      brOutABj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)
        (brSendBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (z.2.1 j)) ≠
        some (m ⟨j.val + 1, by omega⟩)
  have htot : (margXY p (x, y)).toReal *
      (∑ z : M 0 × brOmegaRound c × c.Ω_b,
        if brTrueM c x y z.1 z.2.1 z.2.2 = m then (brNuT c z).toReal else 0) =
      (p (x, y, m)).toReal := by
    rw [← brTrueM_dist c x y m]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have hper_j : ∀ j : Fin (r - 1),
      (margXY p (x, y)).toReal *
        (∑ z : M 0 × brOmegaRound c × c.Ω_b,
          if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z
          then (brNuT c z).toReal else 0) ≤ brEps α I r * (p (x, y, m)).toReal := by
    intro j
    let u_j : ℝ :=
      if (j.val + 1) % 2 = 1 then
        (condPMFX p ⟨j.val + 1, by omega⟩ x (prefixLT m ⟨j.val + 1, by omega⟩)
          (m ⟨j.val + 1, by omega⟩)).toReal
      else
        (condPMFY p ⟨j.val + 1, by omega⟩ y (prefixLT m ⟨j.val + 1, by omega⟩)
          (m ⟨j.val + 1, by omega⟩)).toReal
    let w_j : ℝ :=
      ∑ rj : brRj c j,
        if (if hodd : (j.val + 1) % 2 = 1 then
              brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj =
                m ⟨j.val + 1, by omega⟩ ∧
              brOutBAj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj
                (brSendAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
                some (m ⟨j.val + 1, by omega⟩)
            else
              brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj =
                m ⟨j.val + 1, by omega⟩ ∧
              brOutABj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj
                (brSendBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
                some (m ⟨j.val + 1, by omega⟩))
        then (brRhoJ c j rj).toReal else 0
    have hw_le : w_j ≤ brEps α I r * u_j := by
      have hTj := hT ⟨j.val + 1, by omega⟩
      have hcxy := c.hp.condMsgGivenXY_eq (i := ⟨j.val + 1, by omega⟩) (by dsimp; omega) hpm
      have h2L : (2 : ℝ) ^ brL α I r = (2 : ℝ) ^ (14 * brMeff α I) * ((r : ℝ) + 1) ^ 5 := by
        dsimp [brL_eq]
        rw [Real.rpow_add (by norm_num),
          show (2 : ℝ) ^ (5 * Real.logb 2 ((r : ℝ) + 1)) = ((r : ℝ) + 1) ^ 5 by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]; norm_cast]
      have hcast_pmf : ∀ {α' β' : Type} (h : PMF α' = PMF β') (h' : β' = α') (μ : PMF α') (b : β'),
          (cast h μ) b = μ (cast h' b) := by
        rintro _ _ _ rfl _ _; rfl
      dsimp [w_j, u_j]; split_ifs with hodd
      · have hm := (brPkgOdd c j hodd).hmatch (x, prefixLT m ⟨j.val + 1, by omega⟩)
          (y, prefixLT m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 1, by omega⟩)
        rw [PMF.toOuterMeasure_apply_toReal] at hm
        have hu_pos : 0 < (condPMFX p ⟨j.val + 1, by omega⟩ x
            (prefixLT m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 1, by omega⟩)).toReal := by
          rw [condPMFX_apply_toReal p _ x m (hpx _)]; simp_rw [condMsgGivenX_eq_div]
          refine div_pos ?_ (hpx _)
          exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply p (fun u => (u.1, prefixLE u.2.2 _)) (x, y, m)))
        have hmax0 : max 0 (1 - (2 : ℝ) ^ brL α I r *
            (condPMFY p ⟨j.val + 1, by omega⟩ y (prefixLT m ⟨j.val + 1, by omega⟩)
              (m ⟨j.val + 1, by omega⟩)).toReal /
            (condPMFX p ⟨j.val + 1, by omega⟩ x (prefixLT m ⟨j.val + 1, by omega⟩)
              (m ⟨j.val + 1, by omega⟩)).toReal) = 0 := by
          rw [max_eq_left_iff, sub_nonpos, one_le_div hu_pos]
          rw [condPMFX_apply_toReal p _ x m (hpx _), condPMFY_apply_toReal p _ y m (hpy _)]
          simp only [hodd, ↓reduceIte] at hcxy; rw [← hcxy, h2L]; exact hTj.1
        rw [hmax0, add_zero] at hm
        have hsum_cast :
            (∑ rj : brRj c j, if brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj =
              m ⟨j.val + 1, by omega⟩ ∧
              brOutBAj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj
                (brSendAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
              some (m ⟨j.val + 1, by omega⟩) then (brRhoJ c j rj).toReal else 0) =
            ∑ rj : (brPkgOdd c j hodd).R,
              if (brPkgOdd c j hodd).outA (x, prefixLT m ⟨j.val + 1, by omega⟩) rj =
                m ⟨j.val + 1, by omega⟩ ∧
                (brPkgOdd c j hodd).outB (y, prefixLT m ⟨j.val + 1, by omega⟩) rj
                  ((brPkgOdd c j hodd).sendA (x, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
                some (m ⟨j.val + 1, by omega⟩)
              then ((brPkgOdd c j hodd).ρ rj).toReal else 0 := by
          refine Fintype.sum_equiv (Equiv.cast (by simp [brRj_eq, hodd])) _ _ fun rj => ?_
          have hρ : brRhoJ c j rj = (brPkgOdd c j hodd).ρ (cast (by simp [brRj_eq, hodd]) rj) := by
            rw [brRhoJ_odd c j hodd]
            exact hcast_pmf _ (by simp [brRj_eq, hodd]) _ _
          rw [hρ]; simp only [brOutAAj_apply, brOutBAj_apply, brSendAj_apply, Equiv.cast_apply,
            cast_cast, cast_eq]
          exact if_congr Iff.rfl rfl rfl
        rw [hsum_cast]
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by
          simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl)) hm
      · have hm := (brPkgEven c j hodd).hmatch (y, prefixLT m ⟨j.val + 1, by omega⟩)
          (x, prefixLT m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 1, by omega⟩)
        rw [PMF.toOuterMeasure_apply_toReal] at hm
        have hu_pos : 0 < (condPMFY p ⟨j.val + 1, by omega⟩ y
            (prefixLT m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 1, by omega⟩)).toReal := by
          rw [condPMFY_apply_toReal p _ y m (hpy _)]; simp_rw [condMsgGivenY_eq_div]
          refine div_pos ?_ (hpy _)
          exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply p (fun u => (u.2.1, prefixLE u.2.2 _)) (x, y, m)))
        have hmax0 : max 0 (1 - (2 : ℝ) ^ brL α I r *
            (condPMFX p ⟨j.val + 1, by omega⟩ x (prefixLT m ⟨j.val + 1, by omega⟩)
              (m ⟨j.val + 1, by omega⟩)).toReal /
            (condPMFY p ⟨j.val + 1, by omega⟩ y (prefixLT m ⟨j.val + 1, by omega⟩)
              (m ⟨j.val + 1, by omega⟩)).toReal) = 0 := by
          rw [max_eq_left_iff, sub_nonpos, one_le_div hu_pos]
          rw [condPMFX_apply_toReal p _ x m (hpx _), condPMFY_apply_toReal p _ y m (hpy _)]
          simp only [hodd, ↓reduceIte] at hcxy; rw [← hcxy, h2L]; exact hTj.2
        rw [hmax0, add_zero] at hm
        have hsum_cast :
            (∑ rj : brRj c j, if brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj =
              m ⟨j.val + 1, by omega⟩ ∧
              brOutABj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj
                (brSendBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
              some (m ⟨j.val + 1, by omega⟩) then (brRhoJ c j rj).toReal else 0) =
            ∑ rj : (brPkgEven c j hodd).R,
              if (brPkgEven c j hodd).outA (y, prefixLT m ⟨j.val + 1, by omega⟩) rj =
                m ⟨j.val + 1, by omega⟩ ∧
                (brPkgEven c j hodd).outB (x, prefixLT m ⟨j.val + 1, by omega⟩) rj
                  ((brPkgEven c j hodd).sendA (y, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
                some (m ⟨j.val + 1, by omega⟩)
              then ((brPkgEven c j hodd).ρ rj).toReal else 0 := by
          refine Fintype.sum_equiv (Equiv.cast (by simp [brRj_eq, hodd])) _ _ fun rj => ?_
          have hρ : brRhoJ c j rj = (brPkgEven c j hodd).ρ (cast (by simp [brRj_eq, hodd]) rj) := by
            rw [brRhoJ_even c j hodd]
            exact hcast_pmf _ (by simp [brRj_eq, hodd]) _ _
          rw [hρ]; simp only [brOutBBj_apply, brOutABj_apply, brSendBj_apply, Equiv.cast_apply,
            cast_cast, cast_eq]
          exact if_congr Iff.rfl rfl rfl
        rw [hsum_cast]
        exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by
          simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl)) hm
    have hsum_j : (∑ z : M 0 × brOmegaRound c × c.Ω_b,
          if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z
          then (brNuT c z).toReal else 0) * u_j =
        w_j * (∑ z : M 0 × brOmegaRound c × c.Ω_b,
          if brTrueM c x y z.1 z.2.1 z.2.2 = m then (brNuT c z).toReal else 0) := by
      let Pj : ∀ k : Fin (r - 1), brRj c k → Prop := fun k rk =>
        if hk : k = j then
          let rj : brRj c j := hk ▸ rk
          if hodd : (j.val + 1) % 2 = 1 then
            brOutBAj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj
              (brSendAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
              some (m ⟨j.val + 1, by omega⟩)
          else
            brOutABj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rj
              (brSendBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rj) ≠
              some (m ⟨j.val + 1, by omega⟩)
        else True
      have hmod := brTrueM_sum_mod c x y m Pj
      have hiff_P : ∀ z : M 0 × brOmegaRound c × c.Ω_b, (∀ k, Pj k (z.2.1 k)) ↔ badJ j z :=
        fun z => by
          constructor
          · intro hall; simpa [Pj, badJ] using hall j
          · intro h k; by_cases hk : k = j
            · subst hk; simpa [Pj, badJ] using h
            · simp [Pj, hk]
      simp_rw [hiff_P] at hmod
      have h1 : (∑ z : M 0 × brOmegaRound c × c.Ω_b,
            if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z then (brNuT c z).toReal else 0) =
          (margM0 p (m 0)).toReal *
            (w_j * ∏ k ∈ Finset.univ.erase j,
              if (k.val + 1) % 2 = 1 then
                (condPMFX p ⟨k.val + 1, by omega⟩ x (prefixLT m ⟨k.val + 1, by omega⟩)
                  (m ⟨k.val + 1, by omega⟩)).toReal
              else
                (condPMFY p ⟨k.val + 1, by omega⟩ y (prefixLT m ⟨k.val + 1, by omega⟩)
                  (m ⟨k.val + 1, by omega⟩)).toReal) *
            (if brLastIsBob r then
              (condPMFY p ⟨r, by omega⟩ y (prefixLT m ⟨r, by omega⟩) (m ⟨r, by omega⟩)).toReal
             else
              (condPMFX p ⟨r, by omega⟩ x (prefixLT m ⟨r, by omega⟩)
                (m ⟨r, by omega⟩)).toReal) := by
        refine (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans (hmod.trans ?_)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hcast_pmf : ∀ {α' β' : Type} (h : PMF α' = PMF β') (h' : β' = α') (μ : PMF α')
            (b : β'), (cast h μ) b = μ (cast h' b) := by
          rintro _ _ _ rfl _ _; rfl
        congr 2; congr 1
        · refine Finset.sum_congr rfl fun rj _ => ?_
          dsimp only [Pj, w_j]; simp only [↓reduceDIte]
          by_cases hodd : (j.val + 1) % 2 = 1 <;> simp only [hodd, ↓reduceDIte]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ j := (Finset.mem_erase.mp hk).1
          simp only [Pj, hne, ↓reduceDIte, and_true]
          split_ifs with hodd
          · have hd := (brPkgOdd c k hodd).hdist
              (x, prefixLT m ⟨k.val + 1, by omega⟩) (m ⟨k.val + 1, by omega⟩)
            rw [PMF.map_apply_toReal] at hd; rw [← hd]
            refine Fintype.sum_equiv (Equiv.cast (by simp [brRj_eq, hodd])) _ _ fun rk => ?_
            have hρ : brRhoJ c k rk =
              (brPkgOdd c k hodd).ρ (cast (by simp [brRj_eq, hodd]) rk) := by
              rw [brRhoJ_odd c k hodd]
              exact hcast_pmf _ (by simp [brRj_eq, hodd]) _ _
            rw [hρ]; simp only [brOutAAj_apply, Equiv.cast_apply]
            exact if_congr eq_comm rfl rfl
          · have hd := (brPkgEven c k hodd).hdist
              (y, prefixLT m ⟨k.val + 1, by omega⟩) (m ⟨k.val + 1, by omega⟩)
            rw [PMF.map_apply_toReal] at hd; rw [← hd]
            refine Fintype.sum_equiv (Equiv.cast (by simp [brRj_eq, hodd])) _ _ fun rk => ?_
            have hρ : brRhoJ c k rk =
              (brPkgEven c k hodd).ρ (cast (by simp [brRj_eq, hodd]) rk) := by
              rw [brRhoJ_even c k hodd]
              exact hcast_pmf _ (by simp [brRj_eq, hodd]) _ _
            rw [hρ]; simp only [brOutBBj_apply, Equiv.cast_apply]
            exact if_congr eq_comm rfl rfl
      have hfull : (∑ z : M 0 × brOmegaRound c × c.Ω_b,
            if brTrueM c x y z.1 z.2.1 z.2.2 = m then (brNuT c z).toReal else 0) = _ :=
        (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans (brTrueM_sum_exact c x y m)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)] at hfull
      rw [h1, hfull]; dsimp [u_j]; ring
    have hu_pos : 0 < u_j := by
      dsimp [u_j]; split_ifs with hodd
      · rw [condPMFX_apply_toReal p _ x m (hpx _)]; simp_rw [condMsgGivenX_eq_div]
        refine div_pos ?_ (hpx _)
        exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p (fun u => (u.1, prefixLE u.2.2 _)) (x, y, m)))
      · rw [condPMFY_apply_toReal p _ y m (hpy _)]; simp_rw [condMsgGivenY_eq_div]
        refine div_pos ?_ (hpy _)
        exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p (fun u => (u.2.1, prefixLE u.2.2 _)) (x, y, m)))
    have hcancel : (margXY p (x, y)).toReal *
        (∑ z : M 0 × brOmegaRound c × c.Ω_b,
          if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z then (brNuT c z).toReal else 0) * u_j ≤
        brEps α I r * (p (x, y, m)).toReal * u_j := by
      calc
        _ = (margXY p (x, y)).toReal * (w_j * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
              if brTrueM c x y z.1 z.2.1 z.2.2 = m then (brNuT c z).toReal else 0) := by
          rw [mul_assoc, hsum_j]
        _ = w_j * ((margXY p (x, y)).toReal * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
              if brTrueM c x y z.1 z.2.1 z.2.2 = m then (brNuT c z).toReal else 0) := by ring
        _ ≤ (brEps α I r * u_j) * (p (x, y, m)).toReal := by
          rw [htot]; exact mul_le_mul_of_nonneg_right hw_le ENNReal.toReal_nonneg
        _ = brEps α I r * (p (x, y, m)).toReal * u_j := by ring
    exact le_of_mul_le_mul_right hcancel hu_pos
  have hsub_fail : (margXY p (x, y)).toReal *
      (∑ z : M 0 × brOmegaRound c × c.Ω_b,
        if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
          ¬brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)
        then (brNuT c z).toReal else 0) ≤
      ((r - 1 : ℕ) : ℝ) * brEps α I r * (p (x, y, m)).toReal := by
    calc
      _ ≤ (margXY p (x, y)).toReal * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
            ∑ j : Fin (r - 1),
              if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z
              then (brNuT c z).toReal else 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) ENNReal.toReal_nonneg
        split_ifs with h
        · obtain ⟨j0, hj0⟩ := hfail_j z h.1 h.2
          have hjj : brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j0 z :=
            ⟨h.1, by dsimp [badJ]; split_ifs at hj0 ⊢ with hodd <;> exact hj0.2⟩
          have hle := Finset.single_le_sum (f := fun j : Fin (r - 1) =>
            if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z
            then (brNuT c z).toReal else 0)
            (fun _ _ => ite_nonneg ENNReal.toReal_nonneg le_rfl)
            (Finset.mem_univ j0)
          exact le_trans (by simp [hjj]) hle
        · exact Finset.sum_nonneg fun _ _ => ite_nonneg ENNReal.toReal_nonneg le_rfl
      _ = ∑ j : Fin (r - 1), (margXY p (x, y)).toReal * ∑ z : M 0 × brOmegaRound c × c.Ω_b,
            if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧ badJ j z then (brNuT c z).toReal else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _j : Fin (r - 1), (brEps α I r * (p (x, y, m)).toReal) :=
        Finset.sum_le_sum fun j _ => hper_j j
      _ = ((r - 1 : ℕ) : ℝ) * brEps α I r * (p (x, y, m)).toReal := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpart : (∑ z : M 0 × brOmegaRound c × c.Ω_b,
        if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
          brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)
        then (brNuT c z).toReal else 0) +
      (∑ z : M 0 × brOmegaRound c × c.Ω_b,
        if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
          ¬brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)
        then (brNuT c z).toReal else 0) =
      ∑ z : M 0 × brOmegaRound c × c.Ω_b,
        if brTrueM c x y z.1 z.2.1 z.2.2 = m then (brNuT c z).toReal else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by
      by_cases h1 : brTrueM c x y z.1 z.2.1 z.2.2 = m <;>
        by_cases h2 : brE c x y (z.1, z.2.1, z.2.2,
          Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
          fun _ => ⟨0, brH_pos⟩) <;> simp [h1, h2]
  have := congrArg (fun u => (margXY p (x, y)).toReal * u) hpart
  rw [mul_add, htot] at this
  have hbridge : (∑ z : M 0 × brOmegaRound c × c.Ω_b,
      @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
        brE c x y (z.1, z.2.1, z.2.2,
          Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
          fun _ => ⟨0, brH_pos⟩)) (Classical.propDecidable _) ((brNuT c z).toReal) (0)) =
      ∑ z : M 0 × brOmegaRound c × c.Ω_b,
        if brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
          brE c x y (z.1, z.2.1, z.2.2,
            Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
            fun _ => ⟨0, brH_pos⟩)
        then (brNuT c z).toReal else 0 :=
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hbridge]; linarith

theorem brE_iff (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y) (ω : brOmegaMain c) :
    brE c x y ω ↔
      let st := brSimRun c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ ω.1 ω.2.1 x y
      let pre_r := brTruePre c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ ω.1 ω.2.1 x y
      st.1 = pre_r ∧ st.2.1 = pre_r ∧ st.2.2.1 = false ∧ st.2.2.2 = false := Iff.rfl

theorem brG_iff (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y) (ω : brOmegaMain c) :
    brG c x y ω ↔ (brProtoOutOpt c x y ω).isSome := Iff.rfl

theorem brQ_iff (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y) (ω : brOmegaMain c) :
    brQ c x y ω ↔
      let m := brTrueM c x y ω.1 ω.2.1 ω.2.2.1
      let b := brToB hMr (m ⟨r, Nat.lt_succ_self r⟩)
      let ηS := if b then ω.2.2.2.2.1 else ω.2.2.2.1
      let ηR := ω.2.2.2.2.2.1
      let zS : (if brLastIsBob r then X else Y) × Transcript M :=
        ((if h : brLastIsBob r then cast (brIf_pos h).symm x else cast (brIf_neg h).symm y), m)
      let zR : (if brLastIsBob r then Y else X) × Transcript M :=
        ((if h : brLastIsBob r then cast (brIf_pos h).symm y else cast (brIf_neg h).symm x), m)
      let z1 := Int.ceil (Real.logb 2 (brGS c.g₁ c.g₂ x y m))
      0 < brGS c.g₁ c.g₂ x y m ∧ 0 < brGR c.g₁ c.g₂ x y m ∧
        c.accS zS ηS = true ∧ c.accR (zR, z1) ηR = true := Iff.rfl

theorem brGood_iff (c : BoundedRoundCtx hr hMr p f α I) (x : X) (y : Y) (ω : brOmegaMain c) :
    brGood c x y ω ↔
      brE c x y ω ∧ (x, y, brTrueM c x y ω.1 ω.2.1 ω.2.2.1) ∈ brSeff c.g₁ c.g₂ α I ∧
        brQ c x y ω ∧ brZ c x y ω := Iff.rfl

end SimBoundedRoundProb

end Papers.arxiv_2312_03076
