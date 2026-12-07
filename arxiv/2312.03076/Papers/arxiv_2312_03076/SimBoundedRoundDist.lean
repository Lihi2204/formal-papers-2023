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
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact True-Transcript Distribution for Bounded-Round Simulation (`thm:bounded-round-sim`)

Proves `brTrueM_sum_mod`, `brTrueM_sum_exact`, and `brTrueM_dist`, showing that the true
simulated transcript `brTrueM` has exact joint distribution `p` under `brNuT`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimBoundedRoundDist

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {r : ℕ} {hr : 2 ≤ r} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hMr : M ⟨r, Nat.lt_succ_self r⟩ = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

/-- `Fintype` instance for `c.Ω_b`. -/
local instance instFΩb_dist (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_b := c.instFΩb
/-- `Fintype` instance for `brRj c j`. -/
noncomputable local instance instFRj_dist (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    Fintype (brRj c j) := by
  rw [brRj_eq]; split_ifs with h
  · exact (brPkgOdd c j h).instFR
  · exact (brPkgEven c j h).instFR

theorem brTrueM_sum_mod (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m : Transcript M) (P : ∀ k : Fin (r - 1), brRj c k → Prop) :
    (∑ z : M 0 × brOmegaRound c × c.Ω_b,
      @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 = m ∧
        (∀ k, P k (z.2.1 k))) (Classical.propDecidable _) ((brNuT c z).toReal) (0)) =
    (margM0 p (m 0)).toReal *
      (∏ k : Fin (r - 1), ∑ rk : brRj c k,
        @ite _ (((if hodd : (k.val + 1) % 2 = 1 then
            brOutAAj c k hodd
              (x, prefixLT m ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt
                (Nat.sub_le r 1))⟩) rk
          else
            brOutBBj c k hodd
              (y, prefixLT m ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt
                (Nat.sub_le r 1))⟩) rk) =
            m ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt (Nat.sub_le r 1))⟩ ∧
              P k rk)) (Classical.propDecidable _) ((brRhoJ c k rk).toReal) (0)) *
      (if brLastIsBob r then
        (condPMFY p ⟨r, Nat.lt_succ_self r⟩ y (prefixLT m ⟨r, Nat.lt_succ_self r⟩)
          (m ⟨r, Nat.lt_succ_self r⟩)).toReal
       else
        (condPMFX p ⟨r, Nat.lt_succ_self r⟩ x (prefixLT m ⟨r, Nat.lt_succ_self r⟩)
          (m ⟨r, Nat.lt_succ_self r⟩)).toReal) := by
  classical
  have hiff : ∀ (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b),
      (brTrueM c x y m0 r_vec ω_b = m ∧ ∀ k, P k (r_vec k)) ↔
        (m0 = m 0 ∧
         (∀ k : Fin (r - 1),
           (if hodd : (k.val + 1) % 2 = 1 then
             brOutAAj c k hodd (x, prefixLT m ⟨k.val + 1, by omega⟩) (r_vec k)
            else
             brOutBBj c k hodd (y, prefixLT m ⟨k.val + 1, by omega⟩) (r_vec k)) =
             m ⟨k.val + 1, by omega⟩ ∧ P k (r_vec k)) ∧
         c.sampleMr ((if h : brLastIsBob r then cast (by simp [h]) y
                      else cast (by simp [h]) x), prefixLT m ⟨r, by omega⟩) ω_b =
           brToB hMr (m ⟨r, by omega⟩)) := fun m0 r_vec ω_b => by
    rw [brTrueM_iff]; constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, fun k => ⟨h2 k, h4 k⟩, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun k => (h2 k).1, h3⟩, fun k => (h2 k).2⟩
  simp_rw [hiff, brNuT_eq, pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (m 0)]
  · simp only [true_and]
    have hpull : ∀ (a : ℝ) (g : brOmegaRound c → c.Ω_b → ℝ),
        (∑ r_vec : brOmegaRound c, ∑ ω_b : c.Ω_b, a * g r_vec ω_b) =
        a * ∑ r_vec : brOmegaRound c, ∑ ω_b : c.Ω_b, g r_vec ω_b := fun a g => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    have hmove : ∀ (r_vec : brOmegaRound c) (ω_b : c.Ω_b) (P' : Prop) [Decidable P'],
        (if P' then (margM0 p (m 0)).toReal * ((brNuRound c r_vec).toReal * (c.ν_b ω_b).toReal)
         else 0) =
        (margM0 p (m 0)).toReal *
          (if P' then (brNuRound c r_vec).toReal * (c.ν_b ω_b).toReal else 0) := fun _ _ _ _ => by
      split_ifs <;> ring
    simp_rw [hmove]; rw [hpull, mul_assoc (margM0 p (m 0)).toReal]; congr 1
    let Qk : brOmegaRound c → Prop := fun r_vec =>
      ∀ k : Fin (r - 1),
        (if hodd : (k.val + 1) % 2 = 1 then
          brOutAAj c k hodd (x, prefixLT m ⟨k.val + 1, by omega⟩) (r_vec k)
         else
          brOutBBj c k hodd (y, prefixLT m ⟨k.val + 1, by omega⟩) (r_vec k)) =
          m ⟨k.val + 1, by omega⟩ ∧ P k (r_vec k)
    let spk_r : (if brLastIsBob r then Y else X) × PrefixLT M ⟨r, by omega⟩ :=
      ((if h : brLastIsBob r then cast (by simp [h]) y else cast (by simp [h]) x),
       prefixLT m ⟨r, by omega⟩)
    have hsplit_rb : (∑ r_vec : brOmegaRound c, ∑ ω_b : c.Ω_b,
        if Qk r_vec ∧ c.sampleMr spk_r ω_b = brToB hMr (m ⟨r, by omega⟩) then
          (brNuRound c r_vec).toReal * (c.ν_b ω_b).toReal else 0) =
        (∑ r_vec : brOmegaRound c, if Qk r_vec then (brNuRound c r_vec).toReal else 0) *
        (∑ ω_b : c.Ω_b, if c.sampleMr spk_r ω_b = brToB hMr (m ⟨r, by omega⟩) then
          (c.ν_b ω_b).toReal else 0) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp_all
    change (∑ r_vec : brOmegaRound c, ∑ ω_b : c.Ω_b,
        if Qk r_vec ∧ c.sampleMr spk_r ω_b = brToB hMr (m ⟨r, by omega⟩) then
          (brNuRound c r_vec).toReal * (c.ν_b ω_b).toReal else 0) = _
    rw [hsplit_rb]; congr 1
    · rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun r_vec _ => ?_
      simp only [brNuRound_eq, PMF.pi_apply, ENNReal.toReal_prod]
      by_cases hall : Qk r_vec
      · simp only [hall, ↓reduceIte]
        exact Finset.prod_congr rfl fun k _ => by simp [hall k]
      · simp only [hall, ↓reduceIte]
        dsimp only [Qk] at hall; push Not at hall; obtain ⟨k0, hk0⟩ := hall
        have hk0' : ¬ ((if hodd : (k0.val + 1) % 2 = 1 then
              brOutAAj c k0 hodd (x, prefixLT m ⟨k0.val + 1, by omega⟩) (r_vec k0)
            else
              brOutBBj c k0 hodd (y, prefixLT m ⟨k0.val + 1, by omega⟩) (r_vec k0)) =
            m ⟨k0.val + 1, by omega⟩ ∧ P k0 (r_vec k0)) := fun ⟨h1, h2⟩ => hk0 h1 h2
        exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp only [hk0', ↓reduceIte])).symm
    · cases hbr : brToB hMr (m ⟨r, by omega⟩)
      · have hcomp :
            (∑ ω_b : c.Ω_b, if c.sampleMr spk_r ω_b = false then (c.ν_b ω_b).toReal else 0) =
            1 - (∑ ω_b : c.Ω_b, if c.sampleMr spk_r ω_b = true then (c.ν_b ω_b).toReal else 0) := by
          have htot := PMF.sum_toReal c.ν_b
          have : (∑ ω_b : c.Ω_b, if c.sampleMr spk_r ω_b = false then (c.ν_b ω_b).toReal else 0) +
              (∑ ω_b : c.Ω_b, if c.sampleMr spk_r ω_b = true then (c.ν_b ω_b).toReal else 0) =
              1 := by
            rw [← Finset.sum_add_distrib, ← htot]
            exact Finset.sum_congr rfl fun _ _ => by cases c.sampleMr _ _ <;> simp
          linarith
        rw [hcomp, c.hsampleMr_prob]
        have hm_eq : brOfB hMr false = m ⟨r, by omega⟩ := by
          rw [← hbr, brOfB_toB]
        have hm_sum : ∀ (ν : PMF (M ⟨r, by omega⟩)),
            (ν (brOfB hMr false)).toReal + (ν (brOfB hMr true)).toReal = 1 := fun ν => by
          have htot := PMF.sum_toReal ν
          have h2 : ∑ v : M ⟨r, by omega⟩, (ν v).toReal =
              (ν (brOfB hMr false)).toReal + (ν (brOfB hMr true)).toReal := by
            have hne : brOfB hMr false ≠ brOfB hMr true := fun hc => by
              have := congrArg (brToB hMr) hc
              simp only [brToB_ofB] at this
              exact Bool.noConfusion this
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (brOfB hMr false)),
              Finset.sum_eq_single (brOfB hMr true)]
            · intro v hv hv2; exfalso
              have hvb : v = brOfB hMr (brToB hMr v) := (brOfB_toB hMr v).symm
              cases htv : brToB hMr v
              · rw [htv] at hvb; exact (Finset.mem_erase.mp hv).1 hvb
              · rw [htv] at hvb; exact hv2 hvb
            · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hc
          linarith
        by_cases hlb : brLastIsBob r
        · rw [brProbMrTrue_pos hMr p _ hlb]
          dsimp only [spk_r]; simp only [hlb, ↓reduceDIte, ↓reduceIte, cast_cast, cast_eq]
          rw [← hm_eq]; linarith [hm_sum (condPMFY p ⟨r, by omega⟩ y (prefixLT m ⟨r, by omega⟩))]
        · rw [brProbMrTrue_neg hMr p _ hlb]
          dsimp only [spk_r]
          simp only [hlb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, cast_cast, cast_eq]
          rw [← hm_eq]; linarith [hm_sum (condPMFX p ⟨r, by omega⟩ x (prefixLT m ⟨r, by omega⟩))]
      · rw [c.hsampleMr_prob]
        have hm_eq : brOfB hMr true = m ⟨r, by omega⟩ := by
          rw [← hbr, brOfB_toB]
        by_cases hlb : brLastIsBob r
        · rw [brProbMrTrue_pos hMr p _ hlb]
          dsimp only [spk_r]; simp only [hlb, ↓reduceDIte, ↓reduceIte, cast_cast, cast_eq, hm_eq]
        · rw [brProbMrTrue_neg hMr p _ hlb]
          dsimp only [spk_r]
          simp only [hlb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, cast_cast, cast_eq, hm_eq]
  · intro m0' _ hm0'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hm0']
  · intro hc; exact absurd (Finset.mem_univ _) hc

theorem brTrueM_sum_exact (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m : Transcript M) :
    (∑ z : M 0 × brOmegaRound c × c.Ω_b,
      @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 =
        m) (Classical.propDecidable _) ((brNuT c z).toReal) (0)) =
    (margM0 p (m 0)).toReal *
      (∏ j : Fin (r - 1),
        if (j.val + 1) % 2 = 1 then
          (condPMFX p ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le r 1))⟩ x
            (prefixLT m ⟨j.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le r 1))⟩)
            (m ⟨j.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le r 1))⟩)).toReal
        else
          (condPMFY p ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le r 1))⟩ y
            (prefixLT m ⟨j.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le r 1))⟩)
            (m ⟨j.val + 1,
              Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le r 1))⟩)).toReal) *
      (if brLastIsBob r then
        (condPMFY p ⟨r, Nat.lt_succ_self r⟩ y (prefixLT m ⟨r, Nat.lt_succ_self r⟩)
          (m ⟨r, Nat.lt_succ_self r⟩)).toReal
       else
        (condPMFX p ⟨r, Nat.lt_succ_self r⟩ x (prefixLT m ⟨r, Nat.lt_succ_self r⟩)
          (m ⟨r, Nat.lt_succ_self r⟩)).toReal) := by
  classical
  have h := brTrueM_sum_mod c x y m (fun _ _ => True)
  simp only [implies_true, and_true] at h
  refine (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans (h.trans ?_)
  congr 2; refine Finset.prod_congr rfl fun j _ => ?_
  have hsum_cast : ∀ {A B : Type} [Fintype A] [Fintype B] (hAB : A = B) (ρ : PMF B)
      (P : B → Prop) [DecidablePred P],
      (∑ a : A, if P (cast hAB a) then ((cast (congrArg PMF hAB.symm) ρ) a).toReal else 0) =
      ∑ b : B, if P b then (ρ b).toReal else 0 := by
    intro A B _ _ hAB ρ P _
    subst hAB
    exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl
  split_ifs with hodd
  · let _ := (brPkgOdd c j hodd).instFR
    have hd := (brPkgOdd c j hodd).hdist
      (x, prefixLT m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 1, by omega⟩)
    rw [PMF.map_apply_toReal] at hd
    have hsum_eq : (∑ rk : brRj c j,
          if brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rk =
            m ⟨j.val + 1, by omega⟩ then (brRhoJ c j rk).toReal else 0) =
        ∑ a : (brPkgOdd c j hodd).R,
          if (brPkgOdd c j hodd).outA (x, prefixLT m ⟨j.val + 1, by omega⟩) a =
            m ⟨j.val + 1, by omega⟩ then ((brPkgOdd c j hodd).ρ a).toReal else 0 := by
      have hAB : brRj c j = (brPkgOdd c j hodd).R := by
        rw [brRj_eq]; simp only [hodd, ↓reduceDIte]
      have hrho : brRhoJ c j = cast (congrArg PMF hAB.symm) (brPkgOdd c j hodd).ρ :=
        brRhoJ_odd c j hodd
      have hout : ∀ rk : brRj c j,
          brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) rk =
            (brPkgOdd c j hodd).outA (x, prefixLT m ⟨j.val + 1, by omega⟩) (cast hAB rk) :=
        fun _ => rfl
      simp_rw [hout, hrho]
      exact hsum_cast hAB (brPkgOdd c j hodd).ρ
        (fun a => (brPkgOdd c j hodd).outA (x, prefixLT m ⟨j.val + 1, by omega⟩) a =
          m ⟨j.val + 1, by omega⟩)
    rw [hsum_eq]; simpa [eq_comm] using hd
  · let _ := (brPkgEven c j hodd).instFR
    have hd := (brPkgEven c j hodd).hdist
      (y, prefixLT m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 1, by omega⟩)
    rw [PMF.map_apply_toReal] at hd
    have hsum_eq : (∑ rk : brRj c j,
          if brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rk =
            m ⟨j.val + 1, by omega⟩ then (brRhoJ c j rk).toReal else 0) =
        ∑ a : (brPkgEven c j hodd).R,
          if (brPkgEven c j hodd).outA (y, prefixLT m ⟨j.val + 1, by omega⟩) a =
            m ⟨j.val + 1, by omega⟩ then ((brPkgEven c j hodd).ρ a).toReal else 0 := by
      have hAB : brRj c j = (brPkgEven c j hodd).R := by
        rw [brRj_eq]; simp only [hodd, ↓reduceDIte]
      have hrho : brRhoJ c j = cast (congrArg PMF hAB.symm) (brPkgEven c j hodd).ρ :=
        brRhoJ_even c j hodd
      have hout : ∀ rk : brRj c j,
          brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) rk =
            (brPkgEven c j hodd).outA (y, prefixLT m ⟨j.val + 1, by omega⟩) (cast hAB rk) :=
        fun _ => rfl
      simp_rw [hout, hrho]
      exact hsum_cast hAB (brPkgEven c j hodd).ρ
        (fun a => (brPkgEven c j hodd).outA (y, prefixLT m ⟨j.val + 1, by omega⟩) a =
          m ⟨j.val + 1, by omega⟩)
    rw [hsum_eq]; simpa [eq_comm] using hd

private theorem br_condMsg_zero_of_margXY_zero
    {r : ℕ} {M : Fin (r + 1) → Type}
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (k0 : Fin (r + 1)) (hk0 : 0 < k0.val) (x : X) (y : Y) (m : Transcript M)
    (hlt_pos : 0 < (margXYPrefixLT p k0 (x, y, prefixLT m k0)).toReal)
    (hle_zero : (margXYPrefixLE p k0 (x, y, prefixLE m k0)).toReal = 0) :
    (if k0.val % 2 = 1 then
      (condPMFX p k0 x (prefixLT m k0) (m k0)).toReal
     else
      (condPMFY p k0 y (prefixLT m k0) (m k0)).toReal) = 0 := by
  classical
  have hpx_pos : 0 < (margXPrefixLT p k0 (x, prefixLT m k0)).toReal :=
    lt_of_lt_of_le hlt_pos (by
      rw [margXYPrefixLT_eq_map, margXPrefixLT_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with h1 h2; · exact le_rfl
      · exfalso; simp only [Prod.mk.injEq] at h1 h2; exact h2 ⟨h1.1, h1.2.2⟩
      · exact ENNReal.toReal_nonneg
      · exact le_rfl)
  have hpy_pos : 0 < (margYPrefixLT p k0 (y, prefixLT m k0)).toReal :=
    lt_of_lt_of_le hlt_pos (by
      rw [margXYPrefixLT_eq_map, margYPrefixLT_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with h1 h2; · exact le_rfl
      · exfalso; simp only [Prod.mk.injEq] at h1 h2; exact h2 ⟨h1.2.1, h1.2.2⟩
      · exact ENNReal.toReal_nonneg
      · exact le_rfl)
  let sPos : Finset (M k0) := Finset.univ.filter fun v =>
    (margXYPrefixLE p k0 (x, y, prefixLE (Function.update m k0 v) k0)).toReal ≠ 0
  have hsum_xy : ∑ v ∈ sPos, condMsgGivenXY p k0 x y (Function.update m k0 v) = 1 := by
    rw [Finset.sum_filter]
    have h1 : ∀ v : M k0,
        (if (margXYPrefixLE p k0 (x, y, prefixLE (Function.update m k0 v) k0)).toReal ≠ 0 then
          condMsgGivenXY p k0 x y (Function.update m k0 v) else 0) =
        (margXYPrefixLE p k0 (x, y, prefixLE (Function.update m k0 v) k0)).toReal /
          (margXYPrefixLT p k0 (x, y, prefixLT m k0)).toReal := fun v => by
      have hlt_v : prefixLT (Function.update m k0 v) k0 = prefixLT m k0 :=
        funext fun u => by simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt u.2)]
      simp_rw [condMsgGivenXY_eq_div]; rw [hlt_v]
      by_cases h0 : (margXYPrefixLE p k0 (x, y,
          prefixLE (Function.update m k0 v) k0)).toReal = 0 <;> simp [h0]
    simp_rw [h1]; rw [← Finset.sum_div, div_eq_one_iff_eq hlt_pos.ne']
    rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]; simp_rw [margXYPrefixLE_eq_map,
      PMF.map_apply_toReal]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : (x, y, prefixLT m k0) = (u.1, u.2.1, prefixLT u.2.2 k0)
    · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k0)]
      · have heq : (x, y, prefixLE (Function.update m k0 (u.2.2 k0)) k0) =
            (u.1, u.2.1, prefixLE u.2.2 k0) := by
          simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, hu.2.1, funext fun j => ?_⟩
          by_cases hj : j.1 = k0
          · rcases j with ⟨j1, hj1⟩; dsimp only at hj ⊢; subst hj; simp [prefixLE_apply]
          · have hlt : j.1.val < k0.val := by
              have := j.2; have : j.1.val ≠ k0.val := fun h => hj (Fin.ext h); omega
            simpa [prefixLE_apply, prefixLT_apply,
              Function.update_of_ne hj] using congrFun hu.2.2 ⟨j.1, hlt⟩
        simp [heq]
      · intro v _ hv; split_ifs with h'
        · exfalso; apply hv; have := congrFun (Prod.mk.inj (Prod.mk.inj h').2).2 ⟨k0, le_rfl⟩
          simpa [prefixLE_apply] using this
        · rfl
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with h'
      · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.1, h'.2.1, funext fun j => by
          have := congrFun h'.2.2 ⟨j.1, le_of_lt j.2⟩
          simpa [prefixLE_apply, prefixLT_apply,
            Function.update_of_ne (Fin.ne_of_lt j.2)] using this⟩
      · rfl
  have hex_mv : ∀ v ∈ sPos, ∃ m_v, (x, y, m_v) ∈ p.support ∧
      prefixLE m_v k0 = prefixLE (Function.update m k0 v) k0 := fun v hv => by
    have hpos_v : 0 < (margXYPrefixLE p k0 (x, y,
        prefixLE (Function.update m k0 v) k0)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (Finset.mem_filter.mp hv).2)
    by_contra hall; push Not at hall
    have hz : (margXYPrefixLE p k0 (x, y, prefixLE (Function.update m k0 v) k0)).toReal = 0 := by
      rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]; refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with h'
      · rcases u with ⟨ux, uy, um⟩; dsimp only at h' ⊢
        rw [(p.apply_eq_zero_iff _).mpr (fun hsup => by
          simp only [Prod.mk.injEq] at h'
          rw [← h'.1, ← h'.2.1] at hsup; exact hall um hsup h'.2.2.symm), ENNReal.toReal_zero]
      · rfl
    linarith
  split_ifs with hodd
  · rw [condPMFX_apply_toReal p k0 x m hpx_pos]
    have hsum_x : ∑ v : M k0, condMsgGivenX p k0 x (Function.update m k0 v) = 1 := by
      have := PMF.sum_toReal (condPMFX p k0 x (prefixLT m k0))
      rw [← this]; refine Finset.sum_congr rfl fun v _ => ?_
      have hpre_v : prefixLT (Function.update m k0 v) k0 = prefixLT m k0 :=
        funext fun u => by simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt u.2)]
      have hmv := condPMFX_apply_toReal p k0 x (Function.update m k0 v) (by rwa [hpre_v])
      simp only [hpre_v, Function.update_self] at hmv; exact hmv.symm
    have heq_on : ∀ v ∈ sPos, condMsgGivenX p k0 x (Function.update m k0 v) =
        condMsgGivenXY p k0 x y (Function.update m k0 v) := fun v hv => by
      obtain ⟨m_v, hsup_v, hpeq⟩ := hex_mv v hv
      have hlt_v : prefixLT m_v k0 = prefixLT (Function.update m k0 v) k0 :=
        funext fun j => congrFun hpeq ⟨j.1, le_of_lt j.2⟩
      have hc := hp.condMsgGivenXY_eq hk0 hsup_v
      simp only [hodd, ↓reduceIte] at hc
      rw [show condMsgGivenX p k0 x (Function.update m k0 v) = condMsgGivenX p k0 x m_v by
            simp_rw [condMsgGivenX_eq_div]; rw [hpeq, hlt_v],
          show condMsgGivenXY p k0 x y (Function.update m k0 v) = condMsgGivenXY p k0 x y m_v by
            simp_rw [condMsgGivenXY_eq_div]; rw [hpeq, hlt_v]]
      exact hc.symm
    have hrest : ∑ v ∈ Finset.univ.filter (fun v => (margXYPrefixLE p k0 (x, y,
        prefixLE (Function.update m k0 v) k0)).toReal = 0),
        condMsgGivenX p k0 x (Function.update m k0 v) = 0 := by
      have hpart : (∑ v ∈ sPos, condMsgGivenX p k0 x (Function.update m k0 v)) +
          (∑ v ∈ Finset.univ.filter (fun v => (margXYPrefixLE p k0 (x, y,
            prefixLE (Function.update m k0 v) k0)).toReal = 0),
            condMsgGivenX p k0 x (Function.update m k0 v)) =
          ∑ v : M k0, condMsgGivenX p k0 x (Function.update m k0 v) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by
          by_cases h0 : (margXYPrefixLE p k0 (x, y,
              prefixLE (Function.update m k0 v) k0)).toReal = 0 <;> simp [h0]
      have hs1 : ∑ v ∈ sPos, condMsgGivenX p k0 x (Function.update m k0 v) = 1 := by
        rw [Finset.sum_congr rfl heq_on, hsum_xy]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hrest
      (m k0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.update_eq_self] using hle_zero⟩)
    simp only [Function.update_eq_self] at h0; exact h0
  · rw [condPMFY_apply_toReal p k0 y m hpy_pos]
    have hsum_y : ∑ v : M k0, condMsgGivenY p k0 y (Function.update m k0 v) = 1 := by
      have := PMF.sum_toReal (condPMFY p k0 y (prefixLT m k0))
      rw [← this]; refine Finset.sum_congr rfl fun v _ => ?_
      have hpre_v : prefixLT (Function.update m k0 v) k0 = prefixLT m k0 :=
        funext fun u => by simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt u.2)]
      have hmv := condPMFY_apply_toReal p k0 y (Function.update m k0 v) (by rwa [hpre_v])
      simp only [hpre_v, Function.update_self] at hmv; exact hmv.symm
    have heq_on : ∀ v ∈ sPos, condMsgGivenY p k0 y (Function.update m k0 v) =
        condMsgGivenXY p k0 x y (Function.update m k0 v) := fun v hv => by
      obtain ⟨m_v, hsup_v, hpeq⟩ := hex_mv v hv
      have hlt_v : prefixLT m_v k0 = prefixLT (Function.update m k0 v) k0 :=
        funext fun j => congrFun hpeq ⟨j.1, le_of_lt j.2⟩
      have hc := hp.condMsgGivenXY_eq hk0 hsup_v
      simp only [hodd, ↓reduceIte] at hc
      rw [show condMsgGivenY p k0 y (Function.update m k0 v) = condMsgGivenY p k0 y m_v by
            simp_rw [condMsgGivenY_eq_div]; rw [hpeq, hlt_v],
          show condMsgGivenXY p k0 x y (Function.update m k0 v) = condMsgGivenXY p k0 x y m_v by
            simp_rw [condMsgGivenXY_eq_div]; rw [hpeq, hlt_v]]
      exact hc.symm
    have hrest : ∑ v ∈ Finset.univ.filter (fun v => (margXYPrefixLE p k0 (x, y,
        prefixLE (Function.update m k0 v) k0)).toReal = 0),
        condMsgGivenY p k0 y (Function.update m k0 v) = 0 := by
      have hpart : (∑ v ∈ sPos, condMsgGivenY p k0 y (Function.update m k0 v)) +
          (∑ v ∈ Finset.univ.filter (fun v => (margXYPrefixLE p k0 (x, y,
            prefixLE (Function.update m k0 v) k0)).toReal = 0),
            condMsgGivenY p k0 y (Function.update m k0 v)) =
          ∑ v : M k0, condMsgGivenY p k0 y (Function.update m k0 v) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by
          by_cases h0 : (margXYPrefixLE p k0 (x, y,
              prefixLE (Function.update m k0 v) k0)).toReal = 0 <;> simp [h0]
      have hs1 : ∑ v ∈ sPos, condMsgGivenY p k0 y (Function.update m k0 v) = 1 := by
        rw [Finset.sum_congr rfl heq_on, hsum_xy]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hrest
      (m k0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.update_eq_self] using hle_zero⟩)
    simp only [Function.update_eq_self] at h0; exact h0

theorem brTrueM_dist (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m : Transcript M) :
    (margXY p (x, y)).toReal *
      (∑ z : M 0 × brOmegaRound c × c.Ω_b,
        @ite _ (brTrueM c x y z.1 z.2.1 z.2.2 =
          m) (Classical.propDecidable _) ((brNuT c z).toReal) (0)) =
    (p (x, y, m)).toReal := by
  classical
  have hr2 : 2 ≤ r := hr
  by_cases hxy0 : (margXY p (x, y)).toReal = 0
  · have hp0 : (p (x, y, m)).toReal = 0 := by
      have hle : (p (x, y, m)).toReal ≤ (margXY p (x, y)).toReal := by
        rw [margXY_apply_toReal]
        exact Finset.single_le_sum (f := fun m' => (p (x, y, m')).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m)
      linarith [ENNReal.toReal_nonneg (a := p (x, y, m))]
    rw [hxy0, zero_mul, hp0]
  · have hxy_pos : 0 < (margXY p (x, y)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxy0)
    rw [brTrueM_sum_exact, c.hp x y m, mul_assoc, mul_assoc]
    by_cases hmem : (x, y, m) ∈ p.support
    · have hpos_p : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
      have hpx : ∀ i : Fin (r + 1), 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal := fun i =>
        lt_of_lt_of_le hpos_p (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p (fun u => (u.1, prefixLT u.2.2 i)) (x, y, m)))
      have hpy : ∀ i : Fin (r + 1), 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal := fun i =>
        lt_of_lt_of_le hpos_p (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p (fun u => (u.2.1, prefixLT u.2.2 i)) (x, y, m)))
      have hprod_eq : (∏ j : Fin (r - 1),
            if (j.val + 1) % 2 = 1 then
              (condPMFX p ⟨j.val + 1, by omega⟩ x (prefixLT m ⟨j.val + 1, by omega⟩)
                (m ⟨j.val + 1, by omega⟩)).toReal
            else
              (condPMFY p ⟨j.val + 1, by omega⟩ y (prefixLT m ⟨j.val + 1, by omega⟩)
                (m ⟨j.val + 1, by omega⟩)).toReal) *
          (if brLastIsBob r then
            (condPMFY p ⟨r, by omega⟩ y (prefixLT m ⟨r, by omega⟩) (m ⟨r, by omega⟩)).toReal
           else
            (condPMFX p ⟨r, by omega⟩ x (prefixLT m ⟨r, by omega⟩) (m ⟨r, by omega⟩)).toReal) =
          ∏ i : { i : Fin (r + 1) // 0 < i.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
        let ir : { i : Fin (r + 1) // 0 < i.val } := ⟨⟨r, by omega⟩, by dsimp; omega⟩
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ir)]
        congr 1
        · refine Finset.prod_bij (fun j _ => ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩)
            (fun j _ => Finset.mem_erase.mpr ⟨by
              intro h; have := congrArg (fun u => u.1.val) h; dsimp [ir] at this; omega,
              Finset.mem_univ _⟩)
            (fun a _ b _ h =>
              Fin.ext (by have := congrArg (fun u => u.1.val) h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.1.val - 1, by
              have hne := (Finset.mem_erase.mp hi).1
              have : i.1.val ≠ r := fun h => hne (Subtype.ext (Fin.ext h))
              have := i.2; have := i.1.isLt; omega⟩,
              Finset.mem_univ _, Subtype.ext (Fin.ext (by have := i.2; dsimp at *; omega))⟩)
            (fun j _ => by
              dsimp only; split_ifs with hodd
              · exact condPMFX_apply_toReal p _ x m (hpx _)
              · exact condPMFY_apply_toReal p _ y m (hpy _))
        · dsimp only [ir]
          by_cases hev : r % 2 = 0
          · have hlb : brLastIsBob r = true := decide_eq_true hev
            have hodd : r % 2 ≠ 1 := by omega
            simp only [hlb, ↓reduceIte, hodd]; exact condPMFY_apply_toReal p _ y m (hpy _)
          · have hlb : brLastIsBob r = false := decide_eq_false hev
            have hodd : r % 2 = 1 := by omega
            simp only [hlb, Bool.false_eq_true, ↓reduceIte, hodd]
            exact condPMFX_apply_toReal p _ x m (hpx _)
      rw [hprod_eq]
    · have hp0 : (p (x, y, m)).toReal = 0 := by
        rw [(p.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]
      have hrhs0 : (margXY p (x, y)).toReal * ((margM0 p (m 0)).toReal *
          ∏ i : { i : Fin (r + 1) // 0 < i.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) = 0 := by
        rw [← mul_assoc, ← c.hp x y m, hp0]
      rw [hrhs0]
      by_cases hm0 : (margM0 p (m 0)).toReal = 0
      · rw [hm0, zero_mul, mul_zero]
      · have h0_pos : 0 < (margXYPrefixLE p 0 (x, y, prefixLE m 0)).toReal := by
          rw [c.hp.margXYPrefixLE_zero_eq]
          exact mul_pos hxy_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm0))
        have hr_zero : (margXYPrefixLE p ⟨r, by omega⟩ (x, y,
            prefixLE m ⟨r, by omega⟩)).toReal = 0 := by
          have heq : (margXYPrefixLE p ⟨r, by omega⟩ (x, y, prefixLE m ⟨r, by omega⟩)).toReal =
              (p (x, y, m)).toReal := by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type,
              Finset.sum_eq_single x]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single m]; · simp
                · intro m' _ hm'
                  simp [show prefixLE m ⟨r, by omega⟩ ≠ prefixLE m' ⟨r, by omega⟩ from
                    fun hc => hm' (funext fun j =>
                      (congrFun hc ⟨j, Nat.le_of_lt_succ j.isLt⟩).symm)]
                · intro hc; exact absurd (Finset.mem_univ _) hc
              · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [heq, hp0]
        let P : ℕ → Prop := fun k => ∃ hk : k ≤ r,
          (margXYPrefixLE p ⟨k, by omega⟩ (x, y, prefixLE m ⟨k, by omega⟩)).toReal = 0
        have hP_ex : ∃ k, P k := ⟨r, le_rfl, hr_zero⟩
        let k0 := Nat.find hP_ex
        have hk0_spec := Nat.find_spec hP_ex
        have hk0_le : k0 ≤ r := hk0_spec.1
        have hk0_pos : 1 ≤ k0 := by
          by_contra hlt; have hk00 : k0 = 0 := by omega
          rcases hk0_spec with ⟨_, hz⟩
          have h0eq : (⟨k0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [h0eq] at hz; linarith
        have hk0_prev : 0 < (margXYPrefixLE p ⟨k0 - 1, by omega⟩ (x, y,
            prefixLE m ⟨k0 - 1, by omega⟩)).toReal := by
          have hne : ¬ P (k0 - 1) := Nat.find_min hP_ex (by omega)
          have hnz : (margXYPrefixLE p ⟨k0 - 1, by omega⟩ (x, y,
              prefixLE m ⟨k0 - 1, by omega⟩)).toReal ≠ 0 := fun hc => hne ⟨by omega, hc⟩
          exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hnz)
        have hlt_pos : 0 < (margXYPrefixLT p ⟨k0, by omega⟩ (x, y,
            prefixLT m ⟨k0, by omega⟩)).toReal := by
          have hlt_eq : (margXYPrefixLT p ⟨k0, by omega⟩ (x, y,
              prefixLT m ⟨k0, by omega⟩)).toReal =
              (margXYPrefixLE p ⟨k0 - 1, by omega⟩ (x, y,
                prefixLE m ⟨k0 - 1, by omega⟩)).toReal := by
            rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply_toReal,
              PMF.map_apply_toReal]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : ((x, y, prefixLT m ⟨k0, by omega⟩) =
                (u.1, u.2.1, prefixLT u.2.2 ⟨k0, by omega⟩)) ↔
                ((x, y, prefixLE m ⟨k0 - 1, by omega⟩) =
                  (u.1, u.2.1, prefixLE u.2.2 ⟨k0 - 1, by omega⟩)) := by
              simp only [Prod.mk.injEq]; constructor
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, funext fun j => by
                  simpa [prefixLT_apply, prefixLE_apply] using
                    congrFun h3 ⟨j.1, by have := j.2; dsimp at *; omega⟩⟩
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, funext fun j => by
                  simpa [prefixLT_apply, prefixLE_apply] using
                    congrFun h3 ⟨j.1, by have := j.2; dsimp at *; omega⟩⟩
            by_cases h : (x, y, prefixLE m ⟨k0 - 1, by omega⟩) =
                (u.1, u.2.1, prefixLE u.2.2 ⟨k0 - 1, by omega⟩) <;> simp [h, hiff]
          rw [hlt_eq]; exact hk0_prev
        have hfac_zero := br_condMsg_zero_of_margXY_zero c.hp ⟨k0, by omega⟩
          (by dsimp; omega) x y m hlt_pos hk0_spec.2
        by_cases hk0_lt : k0 < r
        · have hprod0 : (∏ j : Fin (r - 1),
              if (j.val + 1) % 2 = 1 then
                (condPMFX p ⟨j.val + 1, by omega⟩ x (prefixLT m ⟨j.val + 1, by omega⟩)
                  (m ⟨j.val + 1, by omega⟩)).toReal
              else
                (condPMFY p ⟨j.val + 1, by omega⟩ y (prefixLT m ⟨j.val + 1, by omega⟩)
                  (m ⟨j.val + 1, by omega⟩)).toReal) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨k0 - 1, by omega⟩) (by
              have heq_idx : (⟨k0 - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨k0, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              dsimp only
              split_ifs with hodd
              · rw [heq_idx]; simp only [show k0 % 2 = 1 by omega, ↓reduceIte] at hfac_zero
                exact hfac_zero
              · rw [heq_idx]; simp only [show k0 % 2 ≠ 1 by omega, ↓reduceIte] at hfac_zero
                exact hfac_zero)
          simp only [hprod0, zero_mul, mul_zero]
        · have hk0_eq : k0 = r := by omega
          have heq_idx : (⟨r, by omega⟩ : Fin (r + 1)) = ⟨k0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hlast0 : (if brLastIsBob r then
              (condPMFY p ⟨r, by omega⟩ y (prefixLT m ⟨r, by omega⟩) (m ⟨r, by omega⟩)).toReal
             else
              (condPMFX p ⟨r, by omega⟩ x (prefixLT m ⟨r, by omega⟩) (m ⟨r, by omega⟩)).toReal) =
              0 := by
            rw [heq_idx]
            by_cases hev : r % 2 = 0
            · have hlb : brLastIsBob r = true := decide_eq_true hev
              have hodd : k0 % 2 ≠ 1 := by omega
              simp only [hlb, ↓reduceIte]; simp only [hodd, ↓reduceIte] at hfac_zero
              exact hfac_zero
            · have hlb : brLastIsBob r = false := decide_eq_false hev
              have hodd : k0 % 2 = 1 := by omega
              simp only [hlb, Bool.false_eq_true, ↓reduceIte]
              simp only [hodd, ↓reduceIte] at hfac_zero; exact hfac_zero
          simp only [hlast0, mul_zero]

end SimBoundedRoundDist

end Papers.arxiv_2312_03076
