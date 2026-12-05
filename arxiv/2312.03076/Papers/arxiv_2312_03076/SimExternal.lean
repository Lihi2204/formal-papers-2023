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
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.ConsequencesKL
import Papers.arxiv_2312_03076.DivConcentrateDefs
import Papers.arxiv_2312_03076.ProtocolMarginal
import Papers.arxiv_2312_03076.SendFin
import Papers.arxiv_2312_03076.SimBoundedRoundDefs
import Papers.arxiv_2312_03076.SimExternalDefs
import Papers.arxiv_2312_03076.SimExternalProb
import Papers.arxiv_2312_03076.SimExternalProto
import Papers.arxiv_2312_03076.SimExternalBadEvent
import Papers.arxiv_2312_03076.SimExternalStep3
import Papers.arxiv_2312_03076.SimReject
import Papers.arxiv_2312_03076.Smoothing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression of External Marginal Information (`thm:simulation-external`)

Formalizes Section 7.3 (`external-info.tex:110-270`, `main.tex:167-169`) of Iyer and Rao,
*XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076):
for every $\alpha > 0$, there exists $\Delta > 0$ such that for every protocol distribution $p$
with $C \ge 2$ rounds, $m_2, \dots, m_C \in \{0, 1\}$, $I \ge 1$, and
$\mathsf{M}^{\mathsf{ext}}_I(p, f) \le \alpha I$, we have
$\mathsf{adv}_{p(xy)}(\Delta I \log_2^2 C, f) \ge 1 / \Delta$.
-/

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalPrivate

universe u

section WithCtx

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
  {f : X → Y → Bool} {α' I : ℝ}

local instance instFR1_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.R := c.pkg1.instFR
local instance instFMsg1_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.Msg :=
  c.pkg1.instFMsg
local instance instFΩζA_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζA := c.instFΩζA
local instance instFΩζB_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζB := c.instFΩζB
local instance instFΩηA_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηA := c.instFΩηA
local instance instFΩηB_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηB := c.instFΩηB
noncomputable local instance instFStep3_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    Fintype (extStep3Omega c) := Pi.instFintype
noncomputable local instance instFHash_se (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    Fintype (extHash c) := Pi.instFintype

/-! ### Good-event advantage helpers for `extProto_lb` -/

/-- Public-coin protocol `extPi c` for `SimExtCtx`. -/
private noncomputable def extPi (c : SimExtCtx hC p hβ0 hβ1 f α' I) : PublicCoin X Y Bool :=
  (pmfProd (extNu c) (PMF.uniformOfFintype Bool)).map fun r => extDetProto c r.1 r.2

/-- Sign of the conditional advantage output on `(x, y, m)`. -/
private noncomputable def extAFn (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : ℝ :=
  boolSign (xor (decide (condAdv c.q f m < 0)) (f x y))

/-- Joint good-event probability weight `w(x, y, m)`. -/
private noncomputable def extWFn (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : ℝ :=
  (margXY p (x, y)).toReal *
    ∑ ω : extOmega c,
      (extNu c ω).toReal * (@ite _ (extGoodAt c x y ω m) (Classical.propDecidable _) (1) (0))

/-- High divergence-cost bad set `F_div`. -/
private def extFDiv (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Set (X × Y × Transcript M) :=
  { u | 2 * (c.M_eff * (2 : ℝ) ^ (10 * c.t)) < divCost p u.1 u.2.1 u.2.2 C }

/-- Combined good transcript event `G_good`. -/
private def extGGood (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Set (X × Y × Transcript M) :=
  setS c.g₁ c.g₂ I c.Mval 20 ∩
  setRExt p (by omega : 0 < C) I c.Mval 20 ∩
  (extBadConc p β)ᶜ ∩
  (extFDiv c)ᶜ

private lemma one_sub_mul_le_pow {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hpow_le1 : (1 - δ) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc
      1 - ((n + 1 : ℕ) : ℝ) * δ = (1 - (n : ℝ) * δ) - δ * 1 := by push_cast; ring
      _ ≤ (1 - δ) ^ n - δ * (1 - δ) ^ n := by
        linarith [mul_le_mul_of_nonneg_left hpow_le1 h0]
      _ = (1 - δ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma nat_clog_two_le_logb_add_one {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  by_cases h1 : n ≤ 1
  · have heq1 : n = 1 := by omega
    rw [heq1]; norm_num
  · have hgt1 : 1 < n := by omega
    have hgt : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hgt1
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt1
    have hlt' : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt
    have hlog := (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hn)).mpr hlt'
    have hcast : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hgt).symm
    linarith

private lemma extAFn_abs (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : |extAFn c x y m| = 1 := by
  dsimp [extAFn, boolSign_eq_ite]; split_ifs <;> norm_num

private lemma extWFn_nonneg (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : 0 ≤ extWFn c x y m := by
  classical
  dsimp only [extWFn]
  exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))

private lemma extEps_6t4 (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    (6 * c.t + 4) * c.ε ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-4 * c.t) := by
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα', c.hI]
  have h6t : 6 * c.t + 4 ≤ (2 : ℝ) ^ (c.t + 8) := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (2 : ℝ) ^ (c.t + 8) = 256 * (2 : ℝ) ^ c.t := by
      rw [Real.rpow_add (by norm_num)]; norm_num; ring
    have h2 : 1 + c.t / 2 ≤ (2 : ℝ) ^ c.t := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : c.t / 2 ≤ Real.log 2 * c.t := by nlinarith
      linarith [Real.add_one_le_exp (Real.log 2 * c.t)]
    rw [h1]; linarith
  dsimp [SimExtCtx.ε_eq]
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ (c.t + 8) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-4 * c.t) * (2 : ℝ) ^ (12 * c.t + 20) := by
    have heq : (1 / 4 : ℝ) * (2 : ℝ) ^ (-4 * c.t) * (2 : ℝ) ^ (12 * c.t + 20) =
        (2 : ℝ) ^ (8 * c.t + 18) := by
      have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1' : (2 : ℝ) ^ (c.t + 8) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-4 * c.t) *
        (2 : ℝ) ^ (12 * (((α' * I + 1) + 20 * I) / I) + 20) := h1
  linarith

private lemma extReach_m01 (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ω3 : extStep3Omega c) (hω3_nz : (extNuStep3 c ω3).toReal ≠ 0)
    (hr : extStep3Reached c x y m0 m1 ω3 = some m) :
    m0 = m 0 ∧ m1 = m ⟨1, by omega⟩ := by
  classical
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  have htr_nz : ∀ idx : Fin c.T_cap, (extNuTrial c (ω3 idx)).toReal ≠ 0 := by
    have hprod : (extNuStep3 c ω3).toReal =
        ∏ idx : Fin c.T_cap, (extNuTrial c (ω3 idx)).toReal := by
      simp_rw [extNuStep3_eq]; rw [PMF.pi_apply, ENNReal.toReal_prod]
    rw [hprod] at hω3_nz
    exact fun idx => (Finset.prod_ne_zero_iff.mp hω3_nz) idx (Finset.mem_univ idx)
  have hinv : ∀ (n : ℕ) (hn : n ≤ c.T_cap) (st : ExtPrefixState C M),
      (∃ h1 : 1 ≤ st.1.val, st.2 ⟨0, Nat.zero_le _⟩ = m0 ∧ st.2 ⟨i1, h1⟩ = m1) →
      let fin := extStep3LoopSingle c ω3 x y n hn st
      ∃ h1 : 1 ≤ fin.1.val, fin.2 ⟨0, Nat.zero_le _⟩ = m0 ∧ fin.2 ⟨i1, h1⟩ = m1 := by
    intro n; induction n with
    | zero => intro _ st hst; exact hst
    | succ n ih =>
      intro hn st ⟨h1, h0_st, h1_st⟩
      dsimp only [extStep3LoopSingle_succ]
      refine ih (by omega) _ ?_
      set idx : Fin c.T_cap := ⟨c.T_cap - (n + 1), by omega⟩
      have hmtil_pre := samp_prop_prefixLE_eq c st (htr_nz idx)
      generalize hnext : extStep3Single c x y (ω3 idx) st = st'
      by_cases hlt : st.1.val < C
      · simp only [extStep3Single_eq, hlt, ↓reduceDIte] at hnext
        split_ifs at hnext with hacc
        · subst hnext
          have hk_gt : st.1.val < extFront p β st.1 x y (c.samp_prop st (ω3 idx).1) :=
            (extFront_bounds p β hlt x y (c.samp_prop st (ω3 idx).1)).1
          refine ⟨Nat.le_trans h1 hk_gt.le, ?_, ?_⟩
          · have := congrFun hmtil_pre ⟨0, Nat.zero_le _⟩
            simpa [prefixLE_apply] using this.trans h0_st
          · have := congrFun hmtil_pre ⟨i1, h1⟩
            simpa [prefixLE_apply] using this.trans h1_st
        · subst hnext; exact ⟨h1, h0_st, h1_st⟩
      · simp only [extStep3Single_eq, hlt, ↓reduceDIte] at hnext
        subst hnext; exact ⟨h1, h0_st, h1_st⟩
  have hinit_inv : ∃ h1 : 1 ≤ (extInitState (hC := hC) m0 m1).1.val,
      (extInitState (hC := hC) m0 m1).2 ⟨0, Nat.zero_le _⟩ = m0 ∧
      (extInitState (hC := hC) m0 m1).2 ⟨i1, h1⟩ = m1 := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [extInitState_eq, prefixLE_apply, extBaseM0_apply]
    · simp [extInitState_eq, prefixLE_apply, i1]
  obtain ⟨h1_f, h0_f, h1_f_eq⟩ := hinv c.T_cap le_rfl (extInitState (hC := hC) m0 m1) hinit_inv
  dsimp only [extStep3Reached_eq] at hr
  set fin := extStep3LoopSingle c ω3 x y c.T_cap le_rfl (extInitState (hC := hC) m0 m1)
  by_cases hC_f : fin.1.val = C
  · simp only [eq_true hC_f, ↓reduceIte, Option.some.injEq] at hr
    rw [← hr]
    have h0_ext : extExtendPrefix fin.1 fin.2 0 = fin.2 ⟨0, Nat.zero_le _⟩ := by
      simp [extExtendPrefix_apply]
    have h1_ext : extExtendPrefix fin.1 fin.2 i1 = fin.2 ⟨i1, h1_f⟩ := by
      have hi1_le : i1 ≤ fin.1 := h1_f
      simp [extExtendPrefix_apply, hi1_le]
    exact ⟨h0_f.symm.trans h0_ext.symm, h1_f_eq.symm.trans h1_ext.symm⟩
  · simp [eq_false hC_f] at hr

private noncomputable def extR1Term (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : ℝ :=
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
    ∑ r1 : c.pkg1.R,
      @ite _ (c.pkg1.outA (x, m 0) r1 = m i1 ∧
        c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1))
        (Classical.propDecidable _) (c.pkg1.ρ r1).toReal 0

private noncomputable def extS3Term (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : ℝ :=
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  ∑ ω3 : extStep3Omega c, (extNuStep3 c ω3).toReal *
    @ite _ (extStep3Reached c x y (m 0) (m i1) ω3 = some m)
      (Classical.propDecidable _) (1 : ℝ) 0

private noncomputable def extQZTerm (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) : ℝ :=
  ∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
    (c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((extNuHash c h).toReal *
      @ite _ (extQ c x y m ηA ηB ∧ extZ c x y m h)
        (Classical.propDecidable _) (1 : ℝ) 0))

private lemma extWFn_fac (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (hS : (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20) :
    extWFn c x y m = extR1Term c x y m * extS3Term c x y m * extQZTerm c x y m := by
  classical
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  dsimp only [extWFn, extR1Term, extS3Term, extQZTerm]
  rw [sum_extOmega c]
  have hm0_only : (∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ω3 : extStep3Omega c,
        ∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
          (extNu c (m0, r1, ω3, ηA, ηB, h)).toReal *
            (if extGoodAt c x y (m0, r1, ω3, ηA, ηB, h) m then (1 : ℝ) else 0)) =
      ∑ r1 : c.pkg1.R, ∑ ω3 : extStep3Omega c,
        ∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
          (extNu c (m 0, r1, ω3, ηA, ηB, h)).toReal *
            (if (c.pkg1.outA (x, m 0) r1 = m i1 ∧
                 c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1)) ∧
                extStep3Reached c x y (m 0) (m i1) ω3 = some m ∧
                (extQ c x y m ηA ηB ∧ extZ c x y m h)
             then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single (m 0)]
    · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun ω3 _ =>
        Finset.sum_congr rfl fun ηA _ => Finset.sum_congr rfl fun ηB _ =>
        Finset.sum_congr rfl fun h _ => ?_
      by_cases hω3 : (extNuStep3 c ω3).toReal = 0
      · rw [extNu_apply, hω3]; ring
      · congr 1
        refine if_congr ?_ rfl rfl
        simp only [extGoodAt_iff]
        constructor
        · rintro ⟨hB, hr_ok, _, hQ, hZ⟩
          have hm1_eq := (extReach_m01 c x y m (m 0) (c.pkg1.outA (x, m 0) r1) ω3 hω3 hr_ok).2
          rw [hm1_eq] at hB hr_ok
          exact ⟨⟨hm1_eq, hB⟩, hr_ok, hQ, hZ⟩
        · rintro ⟨⟨hm1_eq, hB⟩, hr_ok, hQ, hZ⟩
          rw [← hm1_eq] at hB hr_ok
          exact ⟨hB, hr_ok, hS, hQ, hZ⟩
    · intro m0 _ hm0
      refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun ω3 _ =>
        Finset.sum_eq_zero fun ηA _ => Finset.sum_eq_zero fun ηB _ =>
        Finset.sum_eq_zero fun h _ => ?_
      by_cases hω3 : (extNuStep3 c ω3).toReal = 0
      · rw [extNu_apply, hω3]; ring
      · by_cases hGd : extGoodAt c x y (m0, r1, ω3, ηA, ηB, h) m
        · exfalso
          exact hm0 (extReach_m01 c x y m m0 (c.pkg1.outA (x, m0) r1) ω3 hω3 hGd.2.1).1
        · simp [eq_false hGd]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hm0_only]
  have hrhs : extR1Term c x y m * extS3Term c x y m * extQZTerm c x y m =
      ∑ r1 : c.pkg1.R, ∑ ω3 : extStep3Omega c,
        ∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c,
          (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
          (@ite _ (c.pkg1.outA (x, m 0) r1 = m i1 ∧
              c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1))
            (Classical.propDecidable _) (c.pkg1.ρ r1).toReal 0) *
          ((extNuStep3 c ω3).toReal *
            (@ite _ (extStep3Reached c x y (m 0) (m i1) ω3 = some m)
              (Classical.propDecidable _) (1 : ℝ) 0)) *
          ((c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * ((extNuHash c h).toReal *
            (@ite _ (extQ c x y m ηA ηB ∧ extZ c x y m h)
              (Classical.propDecidable _) (1 : ℝ) 0)))) := by
    dsimp only [extR1Term, extS3Term, extQZTerm, i1]
    conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω3 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ηA _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ηB _ => ?_
    rw [Finset.mul_sum]
  change _ = extR1Term c x y m * extS3Term c x y m * extQZTerm c x y m
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω3 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ηA _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ηB _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [extNu_apply]
  by_cases h1 : c.pkg1.outA (x, m 0) r1 = m i1 ∧
      c.pkg1.outB (y, m 0) r1 (c.pkg1.sendA (x, m 0) r1) = some (m i1)
  · by_cases h2 : extStep3Reached c x y (m 0) (m i1) ω3 = some m
    · by_cases h3 : extQ c x y m ηA ηB ∧ extZ c x y m h
      · simp only [h1, h2, h3, and_self, ↓reduceIte]; ring
      · simp only [h1, h2, h3, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, h2, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
  · simp only [h1, false_and, ↓reduceIte, mul_zero, zero_mul]

private lemma extWFn_zero_not_Sq (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (hδ_half : 4 * Real.exp (-1 / (18432 * β)) ≤ 1 / 2)
    (x : X) (y : Y) (m : Transcript M)
    (hnot : (x, y, m) ∉ setS c.g₁ c.g₂ I c.Mval 20 ∩ c.q.support) :
    extWFn c x y m = 0 := by
  classical
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  by_cases hS : (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20
  · have hnq : (x, y, m) ∉ c.q.support := fun hq => hnot ⟨hS, hq⟩
    by_cases hp_m : (x, y, m) ∈ p.support
    · dsimp only [extWFn]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω _ => ?_)
      have hnGd : ¬extGoodAt c x y ω m := fun hGd =>
        hnq (c.hfac_supp x y m hp_m hGd.2.2.2.1.1 hGd.2.2.2.1.2.1)
      simp [eq_false hnGd]
    · rw [extWFn_fac c x y m hS]
      by_cases hi1_z : (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal = 0
      · have hr1 := (extRound1_bounds c x y m).1
        rw [hi1_z] at hr1
        have hr1_0 : extR1Term c x y m = 0 :=
          le_antisymm (by
            dsimp only [extR1Term]
            exact (congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)).trans_le hr1)
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
        rw [hr1_0, zero_mul, zero_mul]
      · have hi1_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi1_z)
        have h3_0 : extS3Term c x y m = 0 := by
          dsimp only [extS3Term]
          exact (Finset.sum_congr rfl fun _ _ => congrArg _ (by split_ifs <;> rfl)).trans
            ((extStep3_prob_bounds c hδ_half x y m).1 hp_m hi1_pos)
        rw [h3_0, mul_zero, zero_mul]
  · dsimp only [extWFn]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω _ => ?_)
    have hnGd : ¬extGoodAt c x y ω m := fun hGd => hS hGd.2.2.1
    simp [eq_false hnGd]

private lemma extWFn_ub (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (hδ_small : (C : ℝ) * (4 * Real.exp (-1 / (18432 * β))) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * c.t))
    (u : X × Y × Transcript M) :
    extWFn c u.1 u.2.1 u.2.2 ≤
      (1 + (2 : ℝ) ^ (-4 * c.t)) * ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t)) := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα', c.hI]
  let δ := 4 * Real.exp (-1 / (18432 * β))
  have hδ_nn : 0 ≤ δ := by positivity
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have h2_neg4t : (2 : ℝ) ^ (-4 * c.t) ≤ 1 / 65536 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -4 * c.t ≤ -16)).trans
      (le_of_eq (by norm_num))
  have hδ_half : δ ≤ 1 / 2 := by nlinarith
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  rcases u with ⟨x, y, m⟩
  by_cases hSq : (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20 ∩ c.q.support
  · have hpm : (x, y, m) ∈ p.support := extCtx_supp c hSq.2
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hpm
    have hi1_pos : 0 < (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal :=
      lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLE t.2.2 i1)) (x, y, m)))
    rw [extWFn_fac c x y m hSq.1]
    have hr1 := (extRound1_bounds c x y m).1
    have hs3 := ((extStep3_prob_bounds c hδ_half x y m).2 hpm).1
    have hqz := (extQZ_bounds c x y m hSq).2
    set s := extChainLen p β x y m
    have hs_le_C : (s : ℝ) ≤ (C : ℝ) := by
      have := (extChainLen_spec (by omega : 1 ≤ C) p β x y m).1
      exact_mod_cast (show s ≤ C by omega)
    have hpow_lb : 1 - (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * c.t) ≤ (1 - δ) ^ s := by
      have h1 := one_sub_mul_le_pow hδ_nn (by linarith) s
      have h2 : (s : ℝ) * δ ≤ (C : ℝ) * δ := mul_le_mul_of_nonneg_right hs_le_C hδ_nn
      linarith
    have hpow_pos : 0 < (1 - δ) ^ s := by linarith
    have hinv_le : 1 / (1 - δ) ^ s ≤ 1 + (2 : ℝ) ^ (-4 * c.t) := by
      rw [div_le_iff₀ hpow_pos]
      have hprod : 1 ≤ (1 + (2 : ℝ) ^ (-4 * c.t)) *
          (1 - (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * c.t)) := by
        have hpos_4t : 0 ≤ (2 : ℝ) ^ (-4 * c.t) := by positivity
        nlinarith [h2_neg4t]
      exact hprod.trans (mul_le_mul_of_nonneg_left hpow_lb (by positivity))
    have hmul12 : extR1Term c x y m * extS3Term c x y m ≤
        (1 / (1 - δ) ^ s) * (p (x, y, m)).toReal := by
      calc
        _ ≤ (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal *
              ((1 / (1 - δ) ^ s) *
                ((p (x, y, m)).toReal /
                  (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal)) :=
          mul_le_mul hr1 hs3 (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hi1_pos.le
        _ = (1 / (1 - δ) ^ s) * (p (x, y, m)).toReal := by
          field_simp [hi1_pos.ne']
    calc
      _ ≤ ((1 / (1 - δ) ^ s) * (p (x, y, m)).toReal) *
            (((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) :=
        mul_le_mul hmul12 hqz (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      _ = (1 / (1 - δ) ^ s) * ((c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t)) := by
        field_simp [hp_pos.ne']
      _ ≤ (1 + (2 : ℝ) ^ (-4 * c.t)) * ((c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t)) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
  · rw [extWFn_zero_not_Sq c hδ_half x y m hSq]; positivity

private lemma extWFn_lb (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (hδ_half : 4 * Real.exp (-1 / (18432 * β)) ≤ 1 / 2)
    {u : X × Y × Transcript M} (hu : u ∈ extGGood c) :
    (1 - (2 : ℝ) ^ (-c.t)) * ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t)) ≤
      extWFn c u.1 u.2.1 u.2.2 := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_pos : 0 < c.t := extT_pos c
  have hε_pos : 0 < c.ε := extEps_pos c
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα', c.hI]
  have hMe_ge : 20 ≤ c.M_eff := by
    dsimp [SimExtCtx.M_eff_eq, SimExtCtx.Mval_eq]; nlinarith [c.hα', c.hI]
  have h2_neg4t : (2 : ℝ) ^ (-4 * c.t) ≤ 1 / 65536 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -4 * c.t ≤ -16)).trans
      (le_of_eq (by norm_num))
  have h2_negt : (2 : ℝ) ^ (-c.t) ≤ 1 / 65536 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -c.t ≤ -16)).trans
      (le_of_eq (by norm_num))
  have heps_6t4 := extEps_6t4 c
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  rcases u with ⟨x, y, m⟩
  rcases hu with ⟨⟨⟨hS, hRE⟩, hnb⟩, hnF⟩
  by_cases hqm : (x, y, m) ∈ c.q.support
  · have hpm : (x, y, m) ∈ p.support := extCtx_supp c hqm
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hpm
    have hi1_pos : 0 < (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal :=
      lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLE t.2.2 i1)) (x, y, m)))
    rw [extWFn_fac c x y m hS]
    have hr1 := (extRound1_bounds c x y m).2 ⟨hRE, hpm⟩
    have hs3 := ((extStep3_prob_bounds c hδ_half x y m).2 hpm).2 hnb
    have hqz := (extQZ_bounds c x y m ⟨hS, hqm⟩).1
    set s := extChainLen p β x y m
    have hd_le : divCost p x y m C ≤ 2 * (c.M_eff * (2 : ℝ) ^ (10 * c.t)) :=
      not_lt.mp hnF
    have hs_le : (s : ℝ) ≤ c.M_eff * (2 : ℝ) ^ (10 * c.t) / β := by
      have hlen := extChainLen_le_divCost (by omega : 1 ≤ C) c.hp hβ0
        (by linarith : β ≤ 1 / 4) c.hsm hpm
      have hdiv : divCost p x y m C / (20 * β) ≤
          (1 / 10 : ℝ) * (c.M_eff * (2 : ℝ) ^ (10 * c.t) / β) := by
        calc
          divCost p x y m C / (20 * β) ≤
              (2 * (c.M_eff * (2 : ℝ) ^ (10 * c.t))) / (20 * β) :=
            div_le_div_of_nonneg_right hd_le (by positivity)
          _ = (1 / 10 : ℝ) * (c.M_eff * (2 : ℝ) ^ (10 * c.t) / β) := by ring
      have hbig : (20 : ℝ) ≤ c.M_eff * (2 : ℝ) ^ (10 * c.t) / β := by
        rw [le_div_iff₀ hβ0]
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * c.t) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        nlinarith
      linarith
    have hT_ge : c.M_eff * (2 : ℝ) ^ (15 * c.t) / β ≤ (c.T_cap : ℝ) := by
      dsimp [SimExtCtx.T_cap_eq]; push_cast
      linarith [Nat.le_ceil (c.M_eff * (2 : ℝ) ^ (15 * c.t) / β)]
    have h8s_T : 8 * (s : ℝ) / (c.T_cap : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t) := by
      have hden_pos : 0 < c.M_eff * (2 : ℝ) ^ (15 * c.t) / β := by positivity
      calc
        8 * (s : ℝ) / (c.T_cap : ℝ) ≤
            (8 * (c.M_eff * (2 : ℝ) ^ (10 * c.t) / β)) /
            (c.M_eff * (2 : ℝ) ^ (15 * c.t) / β) :=
          div_le_div₀ (by positivity) (by linarith) hden_pos hT_ge
        _ = 8 * ((2 : ℝ) ^ (10 * c.t) / (2 : ℝ) ^ (15 * c.t)) := by
          have hMe_ne : c.M_eff ≠ 0 := by linarith
          field_simp [hMe_ne, hβ0.ne']
        _ = 8 * (2 : ℝ) ^ (-5 * c.t) := by
          rw [← Real.rpow_sub (by norm_num)]; congr 2; ring
        _ = (8 * (2 : ℝ) ^ (-4 * c.t)) * (2 : ℝ) ^ (-c.t) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t) :=
          mul_le_mul_of_nonneg_right (by linarith [h2_neg4t]) (by positivity)
    have h2_4t_le_t : (2 : ℝ) ^ (-4 * c.t) ≤ (2 : ℝ) ^ (-c.t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hfac3 : 1 - (2 : ℝ) ^ (-c.t) ≤
        (1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (1 - (6 * c.t + 3) * c.ε) := by
      have ha : 0 ≤ c.ε := hε_pos.le
      have hb : 0 ≤ 8 * (s : ℝ) / (c.T_cap : ℝ) := by positivity
      have hc_nn : 0 ≤ (6 * c.t + 3) * c.ε := by positivity
      have hsum_err : c.ε + 8 * (s : ℝ) / (c.T_cap : ℝ) + (6 * c.t + 3) * c.ε ≤
          (2 : ℝ) ^ (-c.t) := by linarith [heps_6t4]
      have h12 : 1 - c.ε - 8 * (s : ℝ) / (c.T_cap : ℝ) ≤
          (1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) := by nlinarith
      have h12_nn : 0 ≤ 1 - c.ε - 8 * (s : ℝ) / (c.T_cap : ℝ) := by linarith [h2_negt]
      have h123 : (1 - c.ε - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (1 - (6 * c.t + 3) * c.ε) ≤
          (1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (1 - (6 * c.t + 3) * c.ε) :=
        mul_le_mul_of_nonneg_right h12 (by linarith [h2_negt])
      nlinarith
    have hmul12 : (1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (p (x, y, m)).toReal ≤
        extR1Term c x y m * extS3Term c x y m := by
      have heq_l : (1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (p (x, y, m)).toReal =
          ((1 - c.ε) * (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal) *
          (((p (x, y, m)).toReal /
              (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal) *
            (1 - 8 * (s : ℝ) / (c.T_cap : ℝ))) := by
        field_simp [hi1_pos.ne']
      rw [heq_l]
      exact mul_le_mul hr1 hs3
        (mul_nonneg (by positivity) (by linarith [h8s_T, h2_negt]))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    calc
      (1 - (2 : ℝ) ^ (-c.t)) * ((c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t))
        ≤ ((1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (1 - (6 * c.t + 3) * c.ε)) *
            ((c.q (x, y, m)).toReal * (2 : ℝ) ^ (-3 * c.t)) :=
          mul_le_mul_of_nonneg_right hfac3 (by positivity)
      _ = ((1 - c.ε) * (1 - 8 * (s : ℝ) / (c.T_cap : ℝ)) * (p (x, y, m)).toReal) *
            ((((c.q (x, y, m)).toReal / (p (x, y, m)).toReal) * (2 : ℝ) ^ (-3 * c.t)) *
              (1 - (6 * c.t + 3) * c.ε)) := by
          field_simp [hp_pos.ne']
      _ ≤ _ := mul_le_mul hmul12 hqz
          (mul_nonneg (by positivity) (by linarith [heps_6t4, h2_neg4t]))
          (mul_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
            (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
              (by split_ifs <;> norm_num)))
  · have hq0 : (c.q (x, y, m)).toReal = 0 := by
      rw [(c.q.apply_eq_zero_iff _).mpr hqm, ENNReal.toReal_zero]
    rw [hq0, zero_mul, mul_zero]; exact extWFn_nonneg c x y m

private lemma extQ_GGood_compl_le (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (hδ_small : (C : ℝ) * (4 * Real.exp (-1 / (18432 * β))) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * c.t)) :
    (c.q.toOuterMeasure (extGGood c)ᶜ).toReal ≤ 10 * (2 : ℝ) ^ (-c.t) := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα', c.hI]
  have h2_negt : (2 : ℝ) ^ (-c.t) ≤ 1 / 65536 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -c.t ≤ -16)).trans
      (le_of_eq (by norm_num))
  have hqSR := claim_mext_bounds (by omega : 0 < C) c.hp c.hfac c.hI
    (by norm_num : (2 : ℝ) ≤ 20) c.hq_ub
  have hqS : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)ᶜ).toReal ≤
      4 * (2 : ℝ) ^ (-c.t) :=
    hqSR.1.trans_eq (by dsimp [SimExtCtx.t_eq, SimExtCtx.Mval_eq]; ring_nf)
  have hqR_div : (c.q.toOuterMeasure ((setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩
      setS c.g₁ c.g₂ I c.Mval 20)).toReal /
      (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)).toReal ≤
      4 * (2 : ℝ) ^ (-c.t) :=
    hqSR.2.trans_eq (by dsimp [SimExtCtx.t_eq, SimExtCtx.Mval_eq]; ring_nf)
  have hqR : (c.q.toOuterMeasure ((setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩
      setS c.g₁ c.g₂ I c.Mval 20)).toReal ≤ 4 * (2 : ℝ) ^ (-c.t) := by
    have hqS_le1 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)).toReal ≤ 1 := by
      rw [PMF.toOuterMeasure_apply_toReal, ← PMF.sum_toReal c.q]
      exact Finset.sum_le_sum fun _ _ => by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    by_cases h0 : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)).toReal = 0
    · have hcompl : (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)).toReal +
          (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)ᶜ).toReal = 1 := by
        simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
        rw [← PMF.sum_toReal c.q]
        exact Finset.sum_congr rfl fun u _ => by
          by_cases h : u ∈ setS c.g₁ c.g₂ I c.Mval 20 <;> simp [h]
      linarith [hqS, h2_negt]
    · have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-c.t) := by positivity
      have := (div_le_iff₀ hpos).mp hqR_div; nlinarith
  have hqBad : (c.q.toOuterMeasure (extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20)).toReal ≤
      (2 : ℝ) ^ (-c.t) := by
    have hle_p : (c.q.toOuterMeasure (extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20)).toReal ≤
        (2 : ℝ) ^ (3 * c.t) * (p.toOuterMeasure (extBadConc p β)).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hqu : u ∈ c.q.support
      · by_cases h1 : u ∈ extBadConc p β
        · by_cases hS : u ∈ setS c.g₁ c.g₂ I c.Mval 20
          · have hm : u ∈ extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20 := ⟨h1, hS⟩
            simp only [eq_true hm, eq_true h1, ↓reduceIte]
            rcases u with ⟨x, y, m⟩
            have hp_pos : 0 < (p (x, y, m)).toReal :=
              (pmf_toReal_pos_iff p _).mpr (extCtx_supp c hqu)
            obtain ⟨hg1, hg2, hqp⟩ := c.hfac x y m hqu
            have hS' : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) +
                Real.logb 2 (c.g₂ y m)| ≤ 3 * c.t := by
              have hKr : 3 * (c.Mval + 20 * I) / I = 3 * c.t := by
                dsimp [SimExtCtx.t_eq, SimExtCtx.Mval_eq]; ring
              rw [← hKr]; exact hS
            have hlog : Real.logb 2 (c.g₁ x m * c.g₂ y m) ≤ 3 * c.t := by
              rw [Real.logb_mul hg1.ne' hg2.ne']
              linarith [Int.le_ceil (Real.logb 2 (c.g₁ x m)), (abs_le.mp hS').2]
            have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
            rw [Real.rpow_logb (by norm_num) (by norm_num) (mul_pos hg1 hg2), ← hqp] at hpow
            exact (div_le_iff₀ hp_pos).mp hpow
          · have hm : u ∉ extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20 := fun hc => hS hc.2
            simp only [eq_false hm, eq_true h1, ↓reduceIte]; positivity
        · have hm : u ∉ extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20 := fun hc => h1 hc.1
          simp [eq_false hm, eq_false h1]
      · have hq0 : (c.q u).toReal = 0 := by
          rw [(c.q.apply_eq_zero_iff _).mpr hqu, ENNReal.toReal_zero]
        simp only [hq0]; split_ifs <;> positivity
    calc
      _ ≤ (2 : ℝ) ^ (3 * c.t) * ((C : ℝ) * (4 * Real.exp (-1 / (18432 * β)))) :=
        hle_p.trans (mul_le_mul_of_nonneg_left (extBadConc_prob_le c) (by positivity))
      _ ≤ (2 : ℝ) ^ (3 * c.t) * ((1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * c.t)) :=
        mul_le_mul_of_nonneg_left hδ_small (by positivity)
      _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-c.t) := by
        rw [← mul_assoc, mul_comm _ (1 / 8 : ℝ), mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; ring
      _ ≤ (2 : ℝ) ^ (-c.t) := by linarith [show 0 ≤ (2 : ℝ) ^ (-c.t) by positivity]
  have hqF : (c.q.toOuterMeasure (extFDiv c ∩ setS c.g₁ c.g₂ I c.Mval 20)).toReal ≤
      (2 : ℝ) ^ (-c.t) := by
    have h1 := q_divCost_gt_le (by omega : 1 ≤ C) c.hp hβ0 (by linarith : β ≤ 1 / 4)
      c.hsm c.hfac c.hI (le_refl 20) c.hq_ub
    dsimp only [extFDiv]
    refine h1.trans ?_
    have hsplit : 10 * (2 : ℝ) ^ (-10 * ((α' * I + 1 + 20 * I) / I)) =
        (10 * (2 : ℝ) ^ (-9 * c.t)) * (2 : ℝ) ^ (-c.t) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      congr 2; dsimp [SimExtCtx.t_eq]; ring
    rw [hsplit]
    have h9 : 10 * (2 : ℝ) ^ (-9 * c.t) ≤ 1 := by
      have hle16 : (2 : ℝ) ^ (-9 * c.t) ≤ (2 : ℝ) ^ (-16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h16 : (2 : ℝ) ^ (-16 : ℝ) = 1 / 65536 := by norm_num
      rw [h16] at hle16
      linarith
    exact mul_le_of_le_one_left (by positivity) h9
  have hsub : (extGGood c)ᶜ ⊆ (setS c.g₁ c.g₂ I c.Mval 20)ᶜ ∪
      ((setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 20) ∪
      (extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20) ∪
      (extFDiv c ∩ setS c.g₁ c.g₂ I c.Mval 20) := by
    intro u hu
    by_cases hS : u ∈ setS c.g₁ c.g₂ I c.Mval 20
    · by_cases hR : u ∈ setRExt p (by omega : 0 < C) I c.Mval 20
      · by_cases hB : u ∈ extBadConc p β
        · left; right; exact ⟨hB, hS⟩
        · by_cases hF : u ∈ extFDiv c
          · right; exact ⟨hF, hS⟩
          · exfalso; exact hu ⟨⟨⟨hS, hR⟩, hB⟩, hF⟩
      · left; left; right; exact ⟨hR, hS⟩
    · left; left; left; exact hS
  have hmono : (c.q.toOuterMeasure (extGGood c)ᶜ).toReal ≤
      (c.q.toOuterMeasure ((setS c.g₁ c.g₂ I c.Mval 20)ᶜ ∪
        ((setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 20) ∪
        (extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20) ∪
        (extFDiv c ∩ setS c.g₁ c.g₂ I c.Mval 20))).toReal :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (c.q.toOuterMeasure.mono hsub)
  have hunion : (c.q.toOuterMeasure ((setS c.g₁ c.g₂ I c.Mval 20)ᶜ ∪
        ((setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩ setS c.g₁ c.g₂ I c.Mval 20) ∪
        (extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20) ∪
        (extFDiv c ∩ setS c.g₁ c.g₂ I c.Mval 20))).toReal ≤
      (c.q.toOuterMeasure (setS c.g₁ c.g₂ I c.Mval 20)ᶜ).toReal +
      (c.q.toOuterMeasure ((setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩
        setS c.g₁ c.g₂ I c.Mval 20)).toReal +
      (c.q.toOuterMeasure (extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20)).toReal +
      (c.q.toOuterMeasure (extFDiv c ∩ setS c.g₁ c.g₂ I c.Mval 20)).toReal := by
    simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h1 : u ∈ (setS c.g₁ c.g₂ I c.Mval 20)ᶜ <;>
      by_cases h2 : u ∈ (setRExt p (by omega : 0 < C) I c.Mval 20)ᶜ ∩
        setS c.g₁ c.g₂ I c.Mval 20 <;>
      by_cases h3 : u ∈ extBadConc p β ∩ setS c.g₁ c.g₂ I c.Mval 20 <;>
      by_cases h4 : u ∈ extFDiv c ∩ setS c.g₁ c.g₂ I c.Mval 20 <;>
      simp only [Set.mem_union, h1, h2, h3, h4, or_self, or_true, true_or, ↓reduceIte] <;>
      linarith [ENNReal.toReal_nonneg (a := c.q u)]
  linarith [hmono, hunion, hqS, hqR, hqBad, hqF]

private theorem extProto_lb (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (hδ_small : (C : ℝ) * (4 * Real.exp (-1 / (18432 * β))) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * c.t)) :
    (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) ≤ protoAdvDist (extPi c) (margXY p) f := by
  classical
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα', c.hI]
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have h2_neg4t : (2 : ℝ) ^ (-4 * c.t) ≤ 1 / 65536 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -4 * c.t ≤ -16)).trans
      (le_of_eq (by norm_num))
  have hδ_half : 4 * Real.exp (-1 / (18432 * β)) ≤ 1 / 2 := by
    have hnn : 0 ≤ 4 * Real.exp (-1 / (18432 * β)) := by positivity
    nlinarith
  have hadv_eq : protoAdvDist (extPi c) (margXY p) f =
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : extOmega c, (extNu c ω).toReal *
          (if (extOutOpt c xy.1 xy.2 ω).isSome then
            boolSign (xor ((extOutOpt c xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) :=
    protoAdvDist_of_abort_protocol (margXY p) (extNu c) f
      (fun x y ω => (extOutOpt c x y ω).isSome)
      (fun x y ω => (extOutOpt c x y ω).getD false)
      (extDetProto c)
      (fun x y ω b => by rw [extDetProto_run]; cases extOutOpt c x y ω <;> simp)
  rw [hadv_eq]
  have hgood_sum :
      (∑ u : X × Y × Transcript M, extWFn c u.1 u.2.1 u.2.2 * extAFn c u.1 u.2.1 u.2.2) -
      (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : extOmega c, (extNu c ω).toReal *
          (if extG c xy.1 xy.2 ω ∧ ¬extGood c xy.1 xy.2 ω then (1 : ℝ) else 0)) ≤
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : extOmega c, (extNu c ω).toReal *
          (if (extOutOpt c xy.1 xy.2 ω).isSome then
            boolSign (xor ((extOutOpt c xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) := by
    have hrew_w :
        (∑ u : X × Y × Transcript M, extWFn c u.1 u.2.1 u.2.2 * extAFn c u.1 u.2.1 u.2.2) =
        ∑ xy : X × Y, (margXY p xy).toReal *
          ∑ ω : extOmega c, (extNu c ω).toReal *
            ∑ m : Transcript M, (if extGoodAt c xy.1 xy.2 ω m then 1 else 0) *
              extAFn c xy.1 xy.2 m := by
      rw [Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext x
        rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [extWFn]
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew_w, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun xy _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
    rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hGd : extGood c xy.1 xy.2 ω
    · obtain ⟨m₀, hm₀⟩ := hGd
      have hout := extGoodAt_outOpt c xy.1 xy.2 ω m₀ hm₀
      have huniq_sum : (∑ m : Transcript M,
          (if extGoodAt c xy.1 xy.2 ω m then 1 else 0) * extAFn c xy.1 xy.2 m) =
          extAFn c xy.1 xy.2 m₀ := by
        rw [Finset.sum_eq_single m₀]
        · simp [eq_true hm₀]
        · intro m _ hm
          have hn : ¬extGoodAt c xy.1 xy.2 ω m := fun h => hm (extGoodAt_unique h hm₀)
          simp [eq_false hn]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [huniq_sum, hout]
      simp [extAFn]
      split_ifs <;> norm_num
    · have hzero_sum : (∑ m : Transcript M,
          (if extGoodAt c xy.1 xy.2 ω m then 1 else 0) * extAFn c xy.1 xy.2 m) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have hn : ¬extGoodAt c xy.1 xy.2 ω m := fun h => hGd ⟨m, h⟩
          simp [eq_false hn]
      rw [hzero_sum]
      by_cases hG : extG c xy.1 xy.2 ω
      · have his : (extOutOpt c xy.1 xy.2 ω).isSome = true := hG
        simp only [eq_false hGd, eq_true hG, eq_true his, not_false_eq_true, and_self,
          ↓reduceIte, zero_sub]
        cases (extOutOpt c xy.1 xy.2 ω).getD false <;> cases f xy.1 xy.2 <;>
          norm_num [boolSign_eq_ite]
      · have his : ¬((extOutOpt c xy.1 xy.2 ω).isSome = true) := hG
        simp [eq_false hGd, eq_false hG, eq_false his]
  have hdiff_w : (2 : ℝ) ^ (-3 * c.t) *
        (∑ u : X × Y × Transcript M, (c.q u).toReal * extAFn c u.1 u.2.1 u.2.2) -
      (∑ u : X × Y × Transcript M, extWFn c u.1 u.2.1 u.2.2 * extAFn c u.1 u.2.1 u.2.2) ≤
      (2 : ℝ) ^ (-3 * c.t) * (11 * (2 : ℝ) ^ (-c.t)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u : X × Y × Transcript M,
            |(c.q u).toReal * (2 : ℝ) ^ (-3 * c.t) - extWFn c u.1 u.2.1 u.2.2| := by
        refine Finset.sum_le_sum fun u _ => ?_
        have heq : (2 : ℝ) ^ (-3 * c.t) * ((c.q u).toReal * extAFn c u.1 u.2.1 u.2.2) -
            extWFn c u.1 u.2.1 u.2.2 * extAFn c u.1 u.2.1 u.2.2 =
            ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t) - extWFn c u.1 u.2.1 u.2.2) *
              extAFn c u.1 u.2.1 u.2.2 := by ring
        rw [heq]
        refine (le_abs_self _).trans_eq ?_
        rw [abs_mul, extAFn_abs, mul_one]
      _ ≤ ∑ u : X × Y × Transcript M,
            (2 : ℝ) ^ (-3 * c.t) *
              ((if u ∈ (extGGood c)ᶜ then (c.q u).toReal else 0) +
               (c.q u).toReal * (2 : ℝ) ^ (-c.t)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hub_u := extWFn_ub c hδ_small u
        have hnn_u := extWFn_nonneg c u.1 u.2.1 u.2.2
        have h2_4t_le_t : (2 : ℝ) ^ (-4 * c.t) ≤ (2 : ℝ) ^ (-c.t) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        by_cases hG : u ∈ extGGood c
        · simp only [Set.mem_compl_iff, eq_true hG, not_true_eq_false, ↓reduceIte, zero_add]
          have hlb_u := extWFn_lb c hδ_half hG
          have hub_t : extWFn c u.1 u.2.1 u.2.2 ≤
              (1 + (2 : ℝ) ^ (-c.t)) * ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t)) :=
            hub_u.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          rw [abs_le]; constructor <;> nlinarith
        · simp only [Set.mem_compl_iff, eq_false hG, not_false_eq_true, ↓reduceIte]
          have hub_2 : extWFn c u.1 u.2.1 u.2.2 ≤
              2 * ((c.q u).toReal * (2 : ℝ) ^ (-3 * c.t)) :=
            hub_u.trans (mul_le_mul_of_nonneg_right (by linarith [h2_neg4t]) (by positivity))
          have hpos_t : 0 ≤ (2 : ℝ) ^ (-3 * c.t) * ((c.q u).toReal * (2 : ℝ) ^ (-c.t)) := by
            positivity
          rw [abs_le]; constructor <;> linarith
      _ = (2 : ℝ) ^ (-3 * c.t) *
            ((c.q.toOuterMeasure (extGGood c)ᶜ).toReal + (2 : ℝ) ^ (-c.t)) := by
        have hG_sum :
            (∑ u : X × Y × Transcript M, if u ∈ (extGGood c)ᶜ then (c.q u).toReal else 0) =
            (c.q.toOuterMeasure (extGGood c)ᶜ).toReal := by
          rw [PMF.toOuterMeasure_apply_toReal]
          exact Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ (extGGood c)ᶜ <;> simp [h]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hG_sum, ← Finset.sum_mul,
          PMF.sum_toReal, one_mul]
      _ ≤ (2 : ℝ) ^ (-3 * c.t) * (11 * (2 : ℝ) ^ (-c.t)) :=
        mul_le_mul_of_nonneg_left (by linarith [extQ_GGood_compl_le c hδ_small]) (by positivity)
  have hsum_qA : (2 : ℝ) ^ (-c.t / 180) ≤
      ∑ u : X × Y × Transcript M, (c.q u).toReal * extAFn c u.1 u.2.1 u.2.2 := by
    have hdelta_le : deltaConst * c.Mval / (12 * I) ≤ c.t / 180 := by
      have hM_le : c.Mval ≤ c.t * I := by
        dsimp [SimExtCtx.t_eq, SimExtCtx.Mval_eq, SimExtCtx.M_eff_eq]
        rw [div_mul_cancel₀ _ hI_pos.ne']; linarith
      rw [div_le_iff₀ (by positivity)]; dsimp [deltaConst_eq_val]; nlinarith
    have hpow_adv : (2 : ℝ) ^ (-c.t / 180) ≤ (2 : ℝ) ^ (-deltaConst * c.Mval / (12 * I)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [neg_mul, neg_div, neg_div]; linarith)
    refine hpow_adv.trans ?_
    dsimp only [extAFn]; rw [expect_signAdv_eq c.q f]
    refine (lemma_mext_log_ratio_adv hI_pos c.hq_ub).2.trans (le_of_eq ?_)
    simp_rw [margM_eq_map, PMF.map_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.2.2]
    · simp
    · intro m _ hm; simp [hm]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have h11_le : 11 * (2 : ℝ) ^ (-c.t) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t / 180) := by
    have h1 : (2 : ℝ) ^ (-c.t) = (2 : ℝ) ^ (-c.t / 180) * (2 : ℝ) ^ (-179 * c.t / 180) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h2 : (2 : ℝ) ^ (-179 * c.t / 180) ≤ (2 : ℝ) ^ (-15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-15 : ℝ) = 1 / 32768 := by norm_num
    rw [h1]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-c.t / 180)]
  have hbad_small : (6 * c.t + 4) * c.ε ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
    refine (extEps_6t4 c).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
  have hgood_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) ≤
      ∑ u : X × Y × Transcript M, extWFn c u.1 u.2.1 u.2.2 * extAFn c u.1 u.2.1 u.2.2 := by
    have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t / 180) ≤
        (∑ u : X × Y × Transcript M, (c.q u).toReal * extAFn c u.1 u.2.1 u.2.2) -
          11 * (2 : ℝ) ^ (-c.t) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ (-3 * c.t) by positivity)
    have hrew : (2 : ℝ) ^ (-3 * c.t) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t / 180)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
      rw [show (2 : ℝ) ^ (-3 * c.t) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-c.t / 180)) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-3 * c.t) * (2 : ℝ) ^ (-c.t / 180)) by ring,
        ← Real.rpow_add (by norm_num),
        show -3 * c.t + -c.t / 180 = -3 * c.t - c.t / 180 by ring]
    rw [hrew, mul_sub] at h2
    linarith [hdiff_w]
  have hbad_le : (∑ xy : X × Y, (margXY p xy).toReal *
      ∑ ω : extOmega c, (extNu c ω).toReal *
        if extG c xy.1 xy.2 ω ∧ ¬extGood c xy.1 xy.2 ω then (1 : ℝ) else 0) ≤
      (6 * c.t + 4) * c.ε :=
    (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
      congrArg _ (by split_ifs <;> rfl))).trans_le (extBad_le c)
  linarith [hgood_sum, hgood_lb, hbad_le, hbad_small]

end WithCtx

/-! ### Arithmetic helpers for `thm_simulation_external` -/

private lemma extSim_delta_small {α : ℝ} {C : ℕ} (hC : 2 ≤ C)
    {u_inv t : ℝ} (hu1 : 160 * (110592 : ℝ) ^ 3 ≤ u_inv)
    (hu2 : 36864 * (2 * Real.log (C : ℝ) + 4 * α + 91) ≤ u_inv)
    (ht_le : t ≤ α + 22) (ht_ge : 20 ≤ t) :
    let β : ℝ := 1 / u_inv
    let K : ℕ := Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) + 1
    let C' : ℕ := 1 + (C - 1) * (4 * K + 1)
    (C' : ℝ) ≤ 40 * (C : ℝ) ^ 2 * u_inv ^ 2 ∧
    (C' : ℝ) * (4 * Real.exp (-1 / (18432 * β))) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * t) := by
  dsimp only
  let β : ℝ := 1 / u_inv
  let K : ℕ := Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) + 1
  let C' : ℕ := 1 + (C - 1) * (4 * K + 1)
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  have hu_ge64 : (64 : ℝ) ≤ u_inv := le_trans (by norm_num) hu1
  have hu_pos : 0 < u_inv := by linarith
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hln2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog8C_ge1 : 1 ≤ Real.log (8 * (C : ℝ)) := by
    have he_le : Real.exp 1 ≤ 8 * (C : ℝ) := by
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at this
  have hlog8C_le_8C : Real.log (8 * (C : ℝ)) ≤ 8 * (C : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 8 * (C : ℝ) by positivity)
    linarith
  have hinv_β2 : 1 / β ^ 2 = u_inv ^ 2 := by dsimp [β]; field_simp
  have hK_le : (K : ℝ) ≤ Real.log (8 * (C : ℝ)) * u_inv ^ 2 := by
    have hceil : (Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) : ℝ) ≤
        Real.log (8 * (C : ℝ)) / (4 * β ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hrew : Real.log (8 * (C : ℝ)) / (4 * β ^ 2) =
        (1 / 4 : ℝ) * Real.log (8 * (C : ℝ)) * u_inv ^ 2 := by
      rw [div_mul_eq_div_div, ← mul_one_div (Real.log _ / 4), hinv_β2]; ring
    have hceil' : (Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) : ℝ) ≤
        (1 / 4 : ℝ) * Real.log (8 * (C : ℝ)) * u_inv ^ 2 + 1 := by linarith
    have hu2_ge : (4096 : ℝ) ≤ u_inv ^ 2 := by nlinarith
    have hK_cast : (K : ℝ) = (Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) : ℝ) + 1 := by
      dsimp [K]; push_cast; ring
    rw [hK_cast]; nlinarith
  have hC'_le : (C' : ℝ) ≤ 40 * (C : ℝ) ^ 2 * u_inv ^ 2 := by
    have hsub : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
    have hC'_cast : (C' : ℝ) = 1 + ((C - 1 : ℕ) : ℝ) * (4 * (K : ℝ) + 1) := by
      dsimp [C']; push_cast; ring
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    have hstep1 : (C' : ℝ) ≤ (C : ℝ) * (5 * (K : ℝ)) := by rw [hC'_cast, hsub]; nlinarith
    have hstep2 : 5 * (K : ℝ) ≤ 40 * (C : ℝ) * u_inv ^ 2 := by nlinarith
    nlinarith
  refine ⟨hC'_le, ?_⟩
  have hexp_arg : -1 / (18432 * β) = -u_inv / 36864 + (-u_inv / 36864) := by
    dsimp [β]; field_simp; ring
  rw [hexp_arg, Real.exp_add]
  have hhalf1 : 160 * u_inv ^ 2 * Real.exp (-u_inv / 36864) ≤ 1 := by
    rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    have h1 : u_inv / 110592 ≤ Real.exp (u_inv / 110592) := by
      linarith [Real.add_one_le_exp (u_inv / 110592)]
    have hcube : (u_inv / 110592) ^ 3 ≤ (Real.exp (u_inv / 110592)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.exp_nat_mul] at hcube
    have h3eq : ((3 : ℕ) : ℝ) * (u_inv / 110592) = u_inv / 36864 := by norm_num; ring
    rw [h3eq] at hcube
    have h160 : 160 * u_inv ^ 2 ≤ (u_inv / 110592) ^ 3 := by
      have : (u_inv / 110592) ^ 3 = u_inv ^ 2 * (u_inv / (110592 : ℝ) ^ 3) := by ring
      rw [this]
      have hu_div : (160 : ℝ) ≤ u_inv / (110592 : ℝ) ^ 3 := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith
    linarith
  have hhalf2 : (C : ℝ) ^ 2 * Real.exp (-u_inv / 36864) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * t) := by
    have hexp_le : Real.exp (-u_inv / 36864) ≤
        Real.exp (-2 * Real.log (C : ℝ) - (4 * α + 91)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_C : Real.exp (-2 * Real.log (C : ℝ) - (4 * α + 91)) =
        ((C : ℝ) ^ 2)⁻¹ * Real.exp (-(4 * α + 91)) := by
      rw [sub_eq_add_neg, Real.exp_add,
        show -2 * Real.log (C : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (C : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hC_pos]
    have hmul_C : (C : ℝ) ^ 2 * Real.exp (-u_inv / 36864) ≤ Real.exp (-(4 * α + 91)) := by
      refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
      rw [hexp_C]; field_simp [hC_pos.ne']
    refine hmul_C.trans ?_
    have hrhs : (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * t) =
        Real.exp (Real.log 2 * (-4 * t - 3)) := by
      have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      congr 2; ring
    rw [hrhs]
    refine Real.exp_le_exp.mpr ?_
    have hneg : 0 ≤ 4 * t + 3 := by linarith
    have : Real.log 2 * (4 * t + 3) ≤ 1 * (4 * (α + 22) + 3) :=
      mul_le_mul hln2_lt1 (by linarith) hneg zero_le_one
    linarith
  calc
    (C' : ℝ) * (4 * (Real.exp (-u_inv / 36864) * Real.exp (-u_inv / 36864)))
      ≤ (40 * (C : ℝ) ^ 2 * u_inv ^ 2) *
          (4 * (Real.exp (-u_inv / 36864) * Real.exp (-u_inv / 36864))) :=
        mul_le_mul_of_nonneg_right hC'_le (by positivity)
    _ = (160 * u_inv ^ 2 * Real.exp (-u_inv / 36864)) *
          ((C : ℝ) ^ 2 * Real.exp (-u_inv / 36864)) := by ring
    _ ≤ 1 * ((1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * t)) :=
        mul_le_mul hhalf1 hhalf2 (by positivity) zero_le_one
    _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-4 * t) := one_mul _

private lemma extSim_depth_le {X Y : Type u} [Fintype X] [Fintype Y]
    {α I U0 u_inv : ℝ} (hα : 0 < α) (hI : 1 ≤ I) (hU0_ge : 160 * (110592 : ℝ) ^ 3 ≤ U0)
    {C C' : ℕ} (hC : 2 ≤ C) (hC'2 : 2 ≤ C')
    {M' : Fin (C' + 1) → Type} [∀ j, Fintype (M' j)] [∀ j, Nonempty (M' j)]
    {p' : PMF (X × Y × Transcript M')} {f : X → Y → Bool}
    {β : ℝ} (hβ_eq : β = 1 / u_inv) (hβ0 : 0 < β) (hβ64 : β ≤ 1 / 64)
    (hu_pos : 0 < u_inv) (hu_le : u_inv ≤ U0 * Real.logb 2 (C : ℝ))
    (hC'_le : (C' : ℝ) ≤ 40 * (C : ℝ) ^ 2 * u_inv ^ 2)
    (c : SimExtCtx hC'2 p' hβ0 hβ64 f (α + 1) I)
    (ω : extOmega c) (b : Bool) :
    ((extDetProto c ω b).depth : ℝ) ≤
      ((50 * α + 1200) +
        ((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) *
          (2 * (Real.logb 2 (656 * U0 ^ 2) + 6) + 2)) *
        I * (Real.logb 2 (C : ℝ)) ^ 2 := by
  have hI_pos : 0 < I := by linarith
  have hU0_pos : 0 < U0 := lt_of_lt_of_le (by norm_num) hU0_ge
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  let L_C : ℝ := Real.logb 2 (C : ℝ)
  have hLC_ge1 : 1 ≤ L_C := by
    dsimp [L_C]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hC_pos, Real.rpow_one]
    exact hC_ge2
  have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLC_le_2C : L_C ≤ 2 * (C : ℝ) := by
    dsimp [L_C]; rw [Real.logb]
    have hlogC_le : Real.log (C : ℝ) ≤ (C : ℝ) := by
      have := Real.log_le_sub_one_of_pos hC_pos; linarith
    have := div_le_div_of_nonneg_left (Real.log_nonneg (show (1 : ℝ) ≤ (C : ℝ) by linarith))
      (by norm_num : (0 : ℝ) < 1 / 2) hln2_ge
    linarith
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith
  have ht_le : c.t ≤ α + 22 := by
    dsimp [SimExtCtx.t_eq]; rw [div_le_iff₀ hI_pos]; nlinarith
  let _ : Fintype c.pkg1.Msg := c.pkg1.instFMsg
  have hε_pos : 0 < c.ε := extEps_pos c
  have hd_nat := extDetProto_depth_nat c ω b
  have hd_real : ((extDetProto c ω b).depth : ℝ) ≤
      (Nat.clog 2 (Fintype.card c.pkg1.Msg) : ℝ) + 1 +
        (c.T_cap : ℝ) * (2 * (Nat.clog 2 (C' + 1) : ℝ) + 2) +
        (Nat.clog 2 (c.H + 1) : ℝ) + 2 := by exact_mod_cast hd_nat
  have hMeff_eq : c.M_eff = c.t * I := by
    dsimp [SimExtCtx.t_eq, SimExtCtx.M_eff_eq, SimExtCtx.Mval_eq]; field_simp
  have hMeff_pos : 0 < c.M_eff := by rw [hMeff_eq]; positivity
  have hMeff_le : c.M_eff ≤ (α + 22) * I := by rw [hMeff_eq]; nlinarith
  have hε_inv : 1 / c.ε = (2 : ℝ) ^ (12 * c.t + 20) := by
    dsimp [SimExtCtx.ε_eq, SimExtCtx.t_eq]; rw [one_div_one_div]
  have hmsg_le : (Nat.clog 2 (Fintype.card c.pkg1.Msg) : ℝ) ≤
      5 * c.M_eff + 26 * c.t + 57 := by
    have hcl := nat_clog_two_le_logb_add_one (extMsg1_pos c)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast extMsg1_pos c) c.pkg1.hcard
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hε_rew : 1 / (1 / (2 : ℝ) ^ (12 * (((α + 1) * I + 1 + 20 * I) / I) + 20)) =
        (2 : ℝ) ^ (12 * c.t + 20) := by rw [one_div_one_div]; rfl
    rw [hε_rew, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hll : Real.logb 2 (12 * c.t + 20 + 4) ≤ 14 * c.t + 24 := by
      have h1 : 12 * c.t + 20 + 4 ≤ (2 : ℝ) ^ (14 * c.t + 24) := by
        have hsplit : (2 : ℝ) ^ (14 * c.t + 24) = 16 * (2 : ℝ) ^ (14 * c.t + 20) := by
          rw [show 14 * c.t + 24 = 4 + (14 * c.t + 20) by ring, Real.rpow_add (by norm_num)]
          norm_num
        have hexp : 1 + (14 * c.t + 20) / 2 ≤ (2 : ℝ) ^ (14 * c.t + 20) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          have : (14 * c.t + 20) / 2 ≤ Real.log 2 * (14 * c.t + 20) := by nlinarith
          linarith [Real.add_one_le_exp (Real.log 2 * (14 * c.t + 20))]
        rw [hsplit]; linarith
      exact (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mpr h1
    have h5Me : 5 * (((α + 1) * I + 1) + 20 * I) = 5 * c.M_eff := rfl
    linarith [hcl, hlog, hll, h5Me]
  have hH_le : (Nat.clog 2 (c.H + 1) : ℝ) ≤ 12 * c.t + 23 := by
    have hcl := nat_clog_two_le_logb_add_one (show 0 < c.H + 1 by omega)
    have hH_ub : ((c.H + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (12 * c.t + 22) := by
      have h1 : ((c.H + 1 : ℕ) : ℝ) ≤ 1 / c.ε + 4 := by
        dsimp [SimExtCtx.H_eq]; push_cast
        linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / c.ε)).le]
      rw [hε_inv] at h1
      have h4 : (4 : ℝ) ≤ 3 * (2 : ℝ) ^ (12 * c.t + 20) := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (12 * c.t + 20) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith
      have h4mul : 4 * (2 : ℝ) ^ (12 * c.t + 20) = (2 : ℝ) ^ (12 * c.t + 22) := by
        conv_rhs => rw [show 12 * c.t + 22 = (12 * c.t + 20) + 2 by ring,
          Real.rpow_add (by norm_num)]
        rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
      linarith
    have hlog := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr hH_ub
    linarith
  have hT_le : (c.T_cap : ℝ) ≤
      ((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * I * L_C := by
    have hceil : (c.T_cap : ℝ) ≤ c.M_eff * (2 : ℝ) ^ (15 * c.t) / β + 2 := by
      dsimp [SimExtCtx.T_cap_eq]; push_cast
      linarith [(Nat.ceil_lt_add_one
        (by positivity : 0 ≤ c.M_eff * (2 : ℝ) ^ (15 * c.t) / β)).le]
    have hdiv_β : c.M_eff * (2 : ℝ) ^ (15 * c.t) / β =
        c.M_eff * (2 : ℝ) ^ (15 * c.t) * u_inv := by
      rw [div_eq_mul_inv]; congr 1; rw [hβ_eq, one_div, inv_inv]
    rw [hdiv_β] at hceil
    have hpow15 : (2 : ℝ) ^ (15 * c.t) ≤ (2 : ℝ) ^ (15 * (α + 22)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hprod_le : c.M_eff * (2 : ℝ) ^ (15 * c.t) * u_inv ≤
        ((α + 22) * I) * (2 : ℝ) ^ (15 * (α + 22)) * (U0 * L_C) :=
      mul_le_mul (mul_le_mul hMeff_le hpow15 (by positivity) (by positivity))
        hu_le hu_pos.le (by positivity)
    have h2_le : (2 : ℝ) ≤ ((2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * I * L_C := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (15 * (α + 22)) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      have hU0_le : U0 ≤ (2 : ℝ) ^ (15 * (α + 22)) * U0 := le_mul_of_one_le_left hU0_pos.le h1
      have hU0_2 : (2 : ℝ) ≤ (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1 := by linarith
      have hIL : 1 ≤ I * L_C := one_le_mul_of_one_le_of_one_le hI hLC_ge1
      have hmul : ((2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * 1 ≤
          ((2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * (I * L_C) :=
        mul_le_mul_of_nonneg_left hIL (by linarith)
      linarith
    have hsum_eq :
        ((α + 22) * I) * (2 : ℝ) ^ (15 * (α + 22)) * (U0 * L_C) +
          ((2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * I * L_C =
        ((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * I * L_C := by ring
    linarith [hceil, hprod_le, h2_le, hsum_eq]
  have hclog_C' : (Nat.clog 2 (C' + 1) : ℝ) ≤
      (Real.logb 2 (656 * U0 ^ 2) + 6) * L_C := by
    have hcl := nat_clog_two_le_logb_add_one (show 0 < C' + 1 by omega)
    have hu_2C : u_inv ≤ 2 * U0 * (C : ℝ) := by
      have h1 : U0 * L_C ≤ U0 * (2 * (C : ℝ)) := mul_le_mul_of_nonneg_left hLC_le_2C hU0_pos.le
      linarith
    have hC'1_le : ((C' + 1 : ℕ) : ℝ) ≤ 656 * U0 ^ 2 * (C : ℝ) ^ 4 := by
      push_cast
      have hu2 : u_inv ^ 2 ≤ 4 * U0 ^ 2 * (C : ℝ) ^ 2 := by
        have h1 := mul_le_mul hu_2C hu_2C hu_pos.le (by positivity)
        have hsq : (2 * U0 * (C : ℝ)) * (2 * U0 * (C : ℝ)) = 4 * U0 ^ 2 * (C : ℝ) ^ 2 := by ring
        linarith [show u_inv ^ 2 = u_inv * u_inv by ring]
      have h1 : (C' : ℝ) ≤ 160 * U0 ^ 2 * (C : ℝ) ^ 4 := by
        have hm := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 40 * (C : ℝ) ^ 2 by positivity)
        linarith [show 40 * (C : ℝ) ^ 2 * (4 * U0 ^ 2 * (C : ℝ) ^ 2) =
          160 * U0 ^ 2 * (C : ℝ) ^ 4 by ring]
      have h1_le : (1 : ℝ) ≤ 496 * U0 ^ 2 * (C : ℝ) ^ 4 := by
        have hC4 : (1 : ℝ) ≤ (C : ℝ) ^ 4 := one_le_pow₀ (by linarith)
        have hU2 : (1 : ℝ) ≤ U0 ^ 2 := one_le_pow₀ (by linarith)
        have hprod := one_le_mul_of_one_le_of_one_le hU2 hC4
        linarith
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) hC'1_le
    rw [Real.logb_mul (by positivity) (by positivity),
      show ((C : ℝ) ^ 4) = (C : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      Real.logb_rpow_eq_mul_logb_of_pos hC_pos] at hlog
    have hlog_nn : 0 ≤ Real.logb 2 (656 * U0 ^ 2) :=
      Real.logb_nonneg (by norm_num) (by
        have hU2 : (1 : ℝ) ≤ U0 ^ 2 := one_le_pow₀ (by linarith)
        linarith)
    have h4LC : ((4 : ℕ) : ℝ) * Real.logb 2 (C : ℝ) = 4 * L_C := by push_cast; rfl
    rw [h4LC] at hlog
    have hlog_mul : Real.logb 2 (656 * U0 ^ 2) ≤ Real.logb 2 (656 * U0 ^ 2) * L_C :=
      le_mul_of_one_le_right hlog_nn hLC_ge1
    linarith
  have hbase_cost : (Nat.clog 2 (Fintype.card c.pkg1.Msg) : ℝ) + 1 +
      (Nat.clog 2 (c.H + 1) : ℝ) + 2 ≤ (50 * α + 1200) * I * L_C ^ 2 := by
    have hLC2 : 1 ≤ L_C ^ 2 := one_le_pow₀ hLC_ge1
    have hI_le : I ≤ I * L_C ^ 2 := le_mul_of_one_le_right hI_pos.le hLC2
    have hct_le : c.t ≤ (α + 22) * I :=
      ht_le.trans (le_mul_of_one_le_right (by linarith) hI)
    have h1 : (Nat.clog 2 (Fintype.card c.pkg1.Msg) : ℝ) + 1 +
        (Nat.clog 2 (c.H + 1) : ℝ) + 2 ≤ (50 * α + 1200) * I := by
      linarith [hmsg_le, hH_le, hMeff_le, hct_le, hI]
    have h2 : (50 * α + 1200) * I ≤ (50 * α + 1200) * (I * L_C ^ 2) :=
      mul_le_mul_of_nonneg_left hI_le (by linarith)
    linarith
  have hstep3_cost : (c.T_cap : ℝ) * (2 * (Nat.clog 2 (C' + 1) : ℝ) + 2) ≤
      ((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) *
        (2 * (Real.logb 2 (656 * U0 ^ 2) + 6) + 2) * I * L_C ^ 2 := by
    have h2clog : 2 * (Nat.clog 2 (C' + 1) : ℝ) + 2 ≤
        (2 * (Real.logb 2 (656 * U0 ^ 2) + 6) + 2) * L_C := by linarith
    have hlog_nn : 0 ≤ Real.logb 2 (656 * U0 ^ 2) :=
      Real.logb_nonneg (by norm_num) (by
        have hU2 : (1 : ℝ) ≤ U0 ^ 2 := one_le_pow₀ (by linarith)
        linarith)
    have hmul := mul_le_mul hT_le h2clog (by positivity) (by positivity)
    linarith [show (((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) * I * L_C) *
        ((2 * (Real.logb 2 (656 * U0 ^ 2) + 6) + 2) * L_C) =
        ((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) *
          (2 * (Real.logb 2 (656 * U0 ^ 2) + 6) + 2) * I * L_C ^ 2 by ring]
  dsimp only [L_C] at hbase_cost hstep3_cost
  linarith

end SimExternalPrivate
end Papers.arxiv_2312_03076

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalPublic

universe u

/-- **Theorem (`thm:simulation-external`, `main.tex:167-169`, `external-info.tex:1-270`)**:
For every `α > 0`, there exists `Δ > 0` such that if `p` is a protocol distribution with
`C ≥ 2` rounds, `m_2, ..., m_C ∈ Bool`, `I ≥ 1`, and `extMarginalInfo I p f ≤ α * I`, then
`advDist (margXY p) (Δ * I * (Real.logb 2 C) ^ 2) f ≥ 1 / Δ`. -/
theorem thm_simulation_external {α : ℝ} (hα : 0 < α) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ {X Y : Type u} [Fintype X] [Fintype Y] {C : ℕ} (_hC : 2 ≤ C)
        {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        (_hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
        {p : PMF (X × Y × Transcript M)} (_hp : IsProtocolDist p)
        {f : X → Y → Bool} {I : ℝ} (_hI : 1 ≤ I),
        extMarginalInfo I p f ≤ ((α * I : ℝ) : EReal) →
        1 / Δ ≤ advDist (margXY p) (Δ * I * (Real.logb 2 (C : ℝ)) ^ 2) f := by
  let U0 : ℝ := max (160 * (110592 : ℝ) ^ 3) (36864 * (4 * α + 93))
  have hU0_ge : 160 * (110592 : ℝ) ^ 3 ≤ U0 := le_max_left _ _
  have hU0_pos : 0 < U0 := lt_of_lt_of_le (by norm_num) hU0_ge
  let Δ_adv : ℝ := (2 : ℝ) ^ (4 * α + 72)
  let Δ_cost : ℝ :=
    (50 * α + 1200) +
    ((α + 23) * (2 : ℝ) ^ (15 * (α + 22)) * U0 + 1) *
      (2 * (Real.logb 2 (656 * U0 ^ 2) + 6) + 2)
  let Δ : ℝ := max Δ_adv Δ_cost
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by dsimp [Δ_adv]; positivity) (le_max_left _ _)
  refine ⟨Δ, hΔ_pos, ?_⟩
  intro X Y _ _ C hC M _ _ hM p hp f I hI hM_inf
  have hI_pos : 0 < I := by linarith
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  let L_C : ℝ := Real.logb 2 (C : ℝ)
  have hLC_ge1 : 1 ≤ L_C := by
    dsimp [L_C]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hC_pos, Real.rpow_one]
    exact hC_ge2
  have hln2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogC_le_LC : Real.log (C : ℝ) ≤ L_C := by
    dsimp [L_C]; rw [Real.logb]
    have := div_le_div_of_nonneg_left (Real.log_nonneg (show (1 : ℝ) ≤ (C : ℝ) by linarith))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hln2_lt1
    rwa [div_one] at this
  let u_inv : ℝ := max (160 * (110592 : ℝ) ^ 3) (36864 * (2 * Real.log (C : ℝ) + 4 * α + 91))
  have hu_ge1 : 160 * (110592 : ℝ) ^ 3 ≤ u_inv := le_max_left _ _
  have hu_ge2 : 36864 * (2 * Real.log (C : ℝ) + 4 * α + 91) ≤ u_inv := le_max_right _ _
  have hu_ge64 : (64 : ℝ) ≤ u_inv := le_trans (by norm_num) hu_ge1
  have hu_pos : 0 < u_inv := by linarith
  have hu_le : u_inv ≤ U0 * L_C := by
    refine max_le ?_ ?_
    · calc
        160 * (110592 : ℝ) ^ 3 ≤ U0 * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ U0 * L_C := mul_le_mul_of_nonneg_left hLC_ge1 hU0_pos.le
    · have h1 : 36864 * (2 * Real.log (C : ℝ) + 4 * α + 91) ≤
          (36864 * (4 * α + 93)) * L_C := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  let β : ℝ := 1 / u_inv
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ64 : β ≤ 1 / 64 := by
    dsimp [β]; exact one_div_le_one_div_of_le (by norm_num) hu_ge64
  have hsm_res := thm_smoothing_add_I hC hM hp f hI hβ0 (by linarith : β ≤ 1 / 4) hM_inf
  set K : ℕ := Nat.ceil (Real.log (8 * (C : ℝ)) / (4 * β ^ 2)) + 1
  set C' : ℕ := 1 + (C - 1) * (4 * K + 1)
  obtain ⟨M', hFM', hNM', p', _, _, hp', hmarg', hsm', hM'_ub⟩ := hsm_res
  have hM'_ub' : extMarginalInfo I p' f ≤ (((α + 1) * I : ℝ) : EReal) := by
    refine hM'_ub.trans (le_of_eq ?_); congr 1; ring
  have hC'2 : 2 ≤ C' := by
    have : 1 ≤ C - 1 := by omega
    have : 1 ≤ K := by dsimp [K]; omega
    dsimp [C']; nlinarith
  obtain ⟨c⟩ := exists_simExtCtx hC'2 hp' hβ0 hβ64 hsm' (by linarith : 0 < α + 1) hI hM'_ub'
  have ht_ge : 20 ≤ c.t := by
    dsimp [SimExtCtx.t_eq]; rw [le_div_iff₀ hI_pos]; nlinarith
  have ht_le : c.t ≤ α + 22 := by
    dsimp [SimExtCtx.t_eq]; rw [div_le_iff₀ hI_pos]; nlinarith
  obtain ⟨hC'_le, hδ_small⟩ := extSim_delta_small hC hu_ge1 hu_ge2 ht_le ht_ge
  have h1_Δ : 1 / Δ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
    have hΔ1 : (2 : ℝ) ^ (4 * α + 72) ≤ Δ := le_max_left _ _
    have h1 : 1 / Δ ≤ (2 : ℝ) ^ (-(4 * α + 72)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (by positivity) hΔ1
    have h2 : (2 : ℝ) ^ (-(4 * α + 72)) ≤ (2 : ℝ) ^ (-3 * c.t - c.t / 180 - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-3 * c.t - c.t / 180 - 2) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * c.t - c.t / 180) := by
      rw [show -3 * c.t - c.t / 180 - 2 = (-3 * c.t - c.t / 180) + (-2 : ℝ) by ring,
        Real.rpow_add (by norm_num)]; norm_num; ring
    linarith
  have hdepth_le : ∀ ω b, ((extDetProto c ω b).depth : ℝ) ≤
      Δ * I * (Real.logb 2 (C : ℝ)) ^ 2 := fun ω b => by
    have htot := extSim_depth_le hα hI hU0_ge hC hC'2 (rfl : β = 1 / u_inv) hβ0 hβ64
      hu_pos hu_le hC'_le c ω b
    exact htot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Δ_adv Δ_cost) hI_pos.le) (sq_nonneg _))
  rw [← hmarg']
  simp_rw [advDist_eq_sSup]
  refine le_trans (h1_Δ.trans (extProto_lb c hδ_small)) (le_csSup ?_ ⟨extPi c, ?_, rfl⟩)
  · refine ⟨1, ?_⟩; rintro _ ⟨π', _, rfl⟩; exact protoAdvDist_le_one π' (margXY p') f
  · intro proto hmem
    rw [extPi, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨ω, b⟩, _, rfl⟩ := hmem
    exact hdepth_le ω b

end SimExternalPublic

end Papers.arxiv_2312_03076
