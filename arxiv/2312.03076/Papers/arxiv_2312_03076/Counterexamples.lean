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
public import Papers.arxiv_2312_03076.SubaddSplit
import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.Subadditivity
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
# Case-1 Counterexamples for Statement-Level Discrepancies

This module records compiling counterexample theorems for the statement-level discrepancies
documented in `README.md` (`## Formalization Notes`):

* `thm_subadditivity_literal_false`: unfloored $\log_2(\mathsf{M}_I / I)$ in `thm:subadditivity`
  (`subadd.tex:4-10`) fails as $\mathsf{M}_I / I \to 0^+$.
* `thm_single_shot_marg_bound_literal_false`: unfloored $\log_2(\mathsf{M}_I / (n I))$ in
  `lem:single-shot-marg-bound` (`main.tex:154-156`) fails as $\mathsf{M}_I / (n I) \to 0^+$.
* `thm_simulation_external_c1_false`: `simulationtheorem2` (`main.tex:167-169`) at $C = 1$ has
  $\log_2 C = 0$, collapsing the communication budget to $0$.
* `thm_bounded_round_sim_r1_false`: `thm:bounded-round-sim` (`main.tex:177-179`) at $r = 1$ fails
  for $\mathrm{XOR}$ on uniform inputs because a $1$-round protocol has a single speaker.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section Counterexamples

private theorem marginalInfo_nonneg_of_one {X Y M : Type*} [Fintype X] [Fintype Y] [Finite M]
    (p : PMF (X × Y × M)) (f : X → Y → Bool) :
    (0 : EReal) ≤ marginalInfo 1 p f := by
  refine le_sInf ?_
  rintro v ⟨q, _, rfl⟩
  by_cases htop : marginalInfoDist 1 q p f = ⊤
  · rw [htop]; exact le_top
  · have hbot : marginalInfoDist 1 q p f ≠ ⊥ := by
      intro hb
      obtain ⟨t, ht⟩ := q.support_nonempty
      have hle : marginalInfoTerm 1 q p f t.1 t.2.1 t.2.2 ≤ ⊥ :=
        hb ▸ le_iSup₂ (f := fun (u : X × Y × M) (_ : u ∈ q.support) =>
          marginalInfoTerm 1 q p f u.1 u.2.1 u.2.2) t ht
      simp_rw [marginalInfoTerm_eq_ite] at hle
      split_ifs at hle
      · exact top_ne_bot (le_bot_iff.mp hle)
      · exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_nonneg]
    exact marginalInfoDist_nonneg (by norm_num) (EReal.coe_toReal htop hbot).symm.le

/-- Helper: on `Unit × Bool` with `μ((), false) = 1 - η`, `μ((), true) = η` (`0 < η < 1/4`),
and `f () b = b`, the trivial 1-round protocol `p` has strictly positive marginal information
bounded above by `(I + 1) * logb 2 (1 / (1 - η))`. -/
private theorem trivial_biased_marginalInfo_bounds {I η : ℝ} (hI : 1 ≤ I)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    let μ : PMF (Unit × Bool) := PMF.ofFintype (fun z =>
      ENNReal.ofReal (if z.2 then η else 1 - η)) (by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_unique, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        norm_num)
    let M : Fin 2 → Type := fun _ => Unit
    let p : PMF (Unit × Bool × Transcript M) := μ.map fun z => (z.1, z.2, fun _ => ())
    let f : Unit → Bool → Bool := fun _ b => b
    IsProtocolDist p ∧ margXY p = μ ∧
    (0 : EReal) < marginalInfo I p f ∧
    marginalInfo I p f ≤ (((I + 1) * Real.logb 2 (1 / (1 - η)) : ℝ) : EReal) := by
  classical
  intro μ M p f
  have h1mη : 0 < 1 - η := by linarith
  have hp_apply : ∀ (x : Unit) (y : Bool) (m : Transcript M),
      (p (x, y, m)).toReal = if y then η else 1 - η := fun x y m => by
    have hinj : Function.Injective (fun z : Unit × Bool => (z.1, z.2,
        (fun _ => () : Transcript M))) := by
      rintro ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext rfl h.2.1
    have hm : m = fun _ => () := funext fun _ => rfl
    dsimp only [p]
    rw [hm]
    change ((μ.map _) ((fun z : Unit × Bool =>
        (z.1, z.2, (fun _ => () : Transcript M))) (x, y))).toReal = _
    rw [PMF.map_apply_of_injective _ hinj]
    simp only [μ, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (by split_ifs <;> linarith)
  have hp_xy : margXY p = μ := by
    ext ⟨x, y⟩
    dsimp only [p, margXY_eq_map]
    rw [PMF.map_comp]
    have hid : ((fun t : Unit × Bool × Transcript M => (t.1, t.2.1)) ∘
        fun z : Unit × Bool => (z.1, z.2, (fun _ => () : Transcript M))) = id := by
      funext ⟨_, _⟩; rfl
    rw [hid, PMF.map_id]
  have hp_proto : IsProtocolDist p := by
    intro x y m
    have hm_eq : ∀ u : Unit × Bool × Transcript M, u.2.2 = m := fun _ => funext fun _ => rfl
    have hM0 : (margM0 p (m 0)).toReal = 1 := by
      have : margM0 p (m 0) = 1 := by
        rw [margM0_eq_map, PMF.map_apply, tsum_fintype]
        convert PMF.tsum_coe p using 1
        rw [tsum_fintype]; exact Finset.sum_congr rfl fun u _ => by simp [hm_eq u]
      rw [this]; simp
    have h1 : ∀ i : { i : Fin 2 // 0 < i.val },
        (if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) = 1 :=
          fun i => by
      have hsub : ∀ u : Unit × Bool × Transcript M, prefixLE u.2.2 i.1 = prefixLE m i.1 :=
        fun _ => funext fun _ => rfl
      have hsub' : ∀ u : Unit × Bool × Transcript M, prefixLT u.2.2 i.1 = prefixLT m i.1 :=
        fun _ => funext fun _ => rfl
      have hXpos : 0 < (margXPrefixLT p i.1 (x, prefixLT m i.1)).toReal := by
        rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
        have hpos : 0 < (p (x, y, m)).toReal := by rw [hp_apply]; split_ifs <;> linarith
        exact lt_of_lt_of_le hpos ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp))
      have hYpos : 0 < (margYPrefixLT p i.1 (y, prefixLT m i.1)).toReal := by
        rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
        have hpos : 0 < (p (x, y, m)).toReal := by rw [hp_apply]; split_ifs <;> linarith
        exact lt_of_lt_of_le hpos ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp))
      have hXeq : margXPrefixLE p i.1 (x, prefixLE m i.1) =
          margXPrefixLT p i.1 (x, prefixLT m i.1) := by
        rw [margXPrefixLE_eq_map, margXPrefixLT_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        exact Finset.sum_congr rfl fun u _ => by simp [hsub u, hsub' u]
      have hYeq : margYPrefixLE p i.1 (y, prefixLE m i.1) =
          margYPrefixLT p i.1 (y, prefixLT m i.1) := by
        rw [margYPrefixLE_eq_map, margYPrefixLT_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        exact Finset.sum_congr rfl fun u _ => by simp [hsub u, hsub' u]
      split_ifs <;> [rw [condMsgGivenX, hXeq, div_self hXpos.ne'];
        rw [condMsgGivenY_eq_div, hYeq, div_self hYpos.ne']]
    rw [hp_xy, hM0, mul_one, Finset.prod_eq_one (fun i _ => h1 i), mul_one]
    have hμ : (μ (x, y)).toReal = if y then η else 1 - η := by
      simp only [μ, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (by split_ifs <;> linarith)
    rw [hp_apply, hμ]
  have hμ_f : (μ ((), false)).toReal = 1 - η := by
    simp only [μ, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    exact ENNReal.toReal_ofReal h1mη.le
  have hμ_t : (μ ((), true)).toReal = η := by
    simp only [μ, PMF.ofFintype_apply, ↓reduceIte]
    exact ENNReal.toReal_ofReal hη0.le
  have hμ_m : (μ.map Prod.fst ()).toReal = 1 := by
    rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
    simp only [↓reduceIte, hμ_f, hμ_t]; ring
  refine ⟨hp_proto, hp_xy, ?_, ?_⟩
  · let lb : ℝ := Real.logb 2 ((1 - η / 2) / (1 - η))
    have hlb_pos : 0 < lb :=
      Real.logb_pos (by norm_num) (by rw [one_lt_div h1mη]; linarith)
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlb_pos) ?_
    refine le_sInf ?_
    rintro v ⟨q, _, rfl⟩
    let m0 : Transcript M := fun _ => ()
    set a : ℝ := (q ((), false, m0)).toReal
    set b : ℝ := (q ((), true, m0)).toReal
    have hab : a + b = 1 := by
      have := PMF.sum_toReal q
      simpa [a, b, m0, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
        add_comm] using this
    have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
    have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
    have hm_eq : (margM q m0).toReal = 1 := by
      rw [margM_apply_toReal]; simpa [Fintype.sum_unique, Fintype.sum_bool, add_comm] using hab
    have hadv_eq : condAdv q f m0 = a - b := by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [Fintype.sum_unique, Fintype.sum_bool]
      simp only [hm_eq, div_one, boolSign_eq_ite, f, Bool.false_eq_true, ↓reduceIte]
      dsimp only [a, b, m0]; ring
    by_cases ha_hi : 1 - η / 2 ≤ a
    · have ha_pos : 0 < a := by linarith
      have hmem : ((), false, m0) ∈ q.support := (pmf_toReal_pos_iff _ _).mp ha_pos
      refine le_trans ?_ (le_iSup₂_of_le ((), false, m0) hmem le_rfl)
      simp_rw [marginalInfoTerm_eq_ite]
      have hp_ne : (p ((), false, m0)).toReal ≠ 0 := by rw [hp_apply]; simp [h1mη.ne']
      by_cases hadv0 : condAdv q f m0 = 0
      · simp [hp_ne, hadv0]
      · simp only [hp_ne, hadv0, or_self, ↓reduceIte, EReal.coe_le_coe_iff]
        have hcx : condXGivenYM q () false m0 / condXGivenY (margXY p) () false = 1 := by
          simp_rw [condXGivenYM_eq_div, condXGivenY_eq_div]
          have h1 : (margYM q (false, m0)).toReal = a := by
            rw [margYM_apply_toReal, Fintype.sum_unique]
          have h2 : ((margXY p).map Prod.snd false).toReal = 1 - η := by
            rw [hp_xy, PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_unique,
              Fintype.sum_bool]
            simp [hμ_f]
          rw [h1, h2, hp_xy, hμ_f, div_self ha_pos.ne', div_self h1mη.ne', div_one]
        have hcy : condYGivenXM q () false m0 / condYGivenX (margXY p) () false = a / (1 - η) := by
          simp_rw [condYGivenXM_eq_div, condYGivenX_eq_div]
          have h1 : (margXM q ((), m0)).toReal = 1 := by
            rw [margXM_apply_toReal]; simpa [Fintype.sum_bool, add_comm] using hab
          rw [h1, div_one, hp_xy, hμ_f, hμ_m, div_one]
        have hqp : (q ((), false, m0)).toReal / (p ((), false, m0)).toReal = a / (1 - η) := by
          rw [hp_apply]; simp [a]
        have hadv_pos : 0 < |condAdv q f m0| := abs_pos.mpr hadv0
        have hadv_pow : (1 : ℝ) ≤ |condAdv q f m0| ^ (-12 * I / deltaConst) := by
          have h1 : |condAdv q f m0| ≤ 1 := abs_condAdv_le_one q f m0
          have hinv : (1 : ℝ) ≤ |condAdv q f m0|⁻¹ := (one_le_inv₀ hadv_pos).mpr h1
          rw [show |condAdv q f m0| ^ (-12 * I / deltaConst) =
            (|condAdv q f m0|⁻¹) ^ (12 * I / deltaConst) by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hadv_pos.le]; ring_nf]
          exact Real.one_le_rpow hinv (by norm_num [deltaConst_eq_val]; linarith)
        rw [hcx, one_mul, hcy, hqp]
        refine Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) h1mη) ?_
        have hge1 : 1 ≤ a / (1 - η) := (one_le_div h1mη).mpr (by linarith)
        have hpow_ge : a / (1 - η) ≤ (a / (1 - η)) * (a / (1 - η)) ^ I := by
          have : 1 ≤ (a / (1 - η)) ^ I := Real.one_le_rpow hge1 (by linarith)
          nlinarith [div_pos ha_pos h1mη]
        have hstep : (1 - η / 2) / (1 - η) ≤ a / (1 - η) :=
          div_le_div_of_nonneg_right ha_hi h1mη.le
        nlinarith [hadv_pow, hpow_ge, hstep]
    · push Not at ha_hi
      by_cases ha_half : a ≤ 1 / 2
      · have hb_pos : 0 < b := by linarith
        have hmem : ((), true, m0) ∈ q.support := (pmf_toReal_pos_iff _ _).mp hb_pos
        refine le_trans ?_ (le_iSup₂_of_le ((), true, m0) hmem le_rfl)
        simp_rw [marginalInfoTerm_eq_ite]
        have hp_ne : (p ((), true, m0)).toReal ≠ 0 := by rw [hp_apply]; simp [hη0.ne']
        by_cases hadv0 : condAdv q f m0 = 0
        · simp [hp_ne, hadv0]
        · simp only [hp_ne, hadv0, or_self, ↓reduceIte, EReal.coe_le_coe_iff]
          have hcx : condXGivenYM q () true m0 / condXGivenY (margXY p) () true = 1 := by
            simp_rw [condXGivenYM_eq_div, condXGivenY_eq_div]
            have h1 : (margYM q (true, m0)).toReal = b := by
              rw [margYM_apply_toReal, Fintype.sum_unique]
            have h2 : ((margXY p).map Prod.snd true).toReal = η := by
              rw [hp_xy, PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_unique,
                Fintype.sum_bool]
              simp [hμ_t]
            rw [h1, h2, hp_xy, hμ_t, div_self hb_pos.ne', div_self hη0.ne', div_one]
          have hcy : condYGivenXM q () true m0 / condYGivenX (margXY p) () true = b / η := by
            simp_rw [condYGivenXM_eq_div, condYGivenX_eq_div]
            have h1 : (margXM q ((), m0)).toReal = 1 := by
              rw [margXM_apply_toReal]; simpa [Fintype.sum_bool, add_comm] using hab
            rw [h1, div_one, hp_xy, hμ_t, hμ_m, div_one]
          have hqp : (q ((), true, m0)).toReal / (p ((), true, m0)).toReal = b / η := by
            rw [hp_apply]; simp [b]
          have hadv_pos : 0 < |condAdv q f m0| := abs_pos.mpr hadv0
          have hadv_pow : (1 : ℝ) ≤ |condAdv q f m0| ^ (-12 * I / deltaConst) := by
            have h1 : |condAdv q f m0| ≤ 1 := abs_condAdv_le_one q f m0
            have hinv : (1 : ℝ) ≤ |condAdv q f m0|⁻¹ := (one_le_inv₀ hadv_pos).mpr h1
            rw [show |condAdv q f m0| ^ (-12 * I / deltaConst) =
              (|condAdv q f m0|⁻¹) ^ (12 * I / deltaConst) by
              rw [← Real.rpow_neg_one, ← Real.rpow_mul hadv_pos.le]; ring_nf]
            exact Real.one_le_rpow hinv (by norm_num [deltaConst_eq_val]; linarith)
          rw [hcx, one_mul, hcy, hqp]
          refine Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) h1mη) ?_
          have hge1 : 1 ≤ b / η := (one_le_div hη0).mpr (by linarith)
          have hstep : (1 - η / 2) / (1 - η) ≤ b / η := by
            rw [div_le_div_iff₀ h1mη hη0]; nlinarith
          have hpow_ge : b / η ≤ (b / η) * (b / η) ^ I := by
            have : 1 ≤ (b / η) ^ I := Real.one_le_rpow hge1 (by linarith)
            nlinarith [div_pos hb_pos hη0]
          nlinarith [hadv_pow, hpow_ge, hstep]
      · push Not at ha_half
        have hb_pos : 0 < b := by linarith
        have ha_pos : 0 < a := by linarith
        have hadv_lt : |condAdv q f m0| < 1 - η := by
          rw [hadv_eq, abs_of_pos (by linarith)]; linarith
        have hadv_pos : 0 < |condAdv q f m0| := by rw [hadv_eq]; exact abs_pos.mpr (by linarith)
        have hpick : ∃ y : Bool, ((), y, m0) ∈ q.support ∧
            1 ≤ (q ((), y, m0)).toReal / (p ((), y, m0)).toReal := by
          by_cases h : 1 - η ≤ a
          · refine ⟨false, (pmf_toReal_pos_iff _ _).mp ha_pos, ?_⟩
            rw [hp_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact (one_le_div h1mη).mpr h
          · refine ⟨true, (pmf_toReal_pos_iff _ _).mp hb_pos, ?_⟩
            rw [hp_apply]; simp only [↓reduceIte]
            exact (one_le_div hη0).mpr (by linarith)
        obtain ⟨y, hy_mem, hy_ge1⟩ := hpick
        refine le_trans ?_ (le_iSup₂_of_le ((), y, m0) hy_mem le_rfl)
        simp_rw [marginalInfoTerm_eq_ite]
        have hp_pos_y : 0 < (p ((), y, m0)).toReal := by rw [hp_apply]; split_ifs <;> linarith
        have hq_pos : 0 < (q ((), y, m0)).toReal := (pmf_toReal_pos_iff _ _).mpr hy_mem
        have hp_ne : (p ((), y, m0)).toReal ≠ 0 := hp_pos_y.ne'
        have hadv0 : condAdv q f m0 ≠ 0 := abs_pos.mp hadv_pos
        simp only [hp_ne, hadv0, or_self, ↓reduceIte, EReal.coe_le_coe_iff]
        have hcx : condXGivenYM q () y m0 / condXGivenY (margXY p) () y = 1 := by
          simp_rw [condXGivenYM_eq_div, condXGivenY_eq_div]
          have h1 : (margYM q (y, m0)).toReal = (q ((), y, m0)).toReal := by
            rw [margYM_apply_toReal, Fintype.sum_unique]
          have h2 : ((margXY p).map Prod.snd y).toReal = (μ ((), y)).toReal := by
            rw [hp_xy, PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_unique,
              Fintype.sum_bool]
            cases y <;> simp
          have hμ_pos : 0 < (μ ((), y)).toReal := by cases y <;> [rw [hμ_f]; rw [hμ_t]] <;> linarith
          rw [h1, h2, hp_xy, div_self hq_pos.ne', div_self hμ_pos.ne', div_one]
        have hcy : condYGivenXM q () y m0 / condYGivenX (margXY p) () y =
            (q ((), y, m0)).toReal / (p ((), y, m0)).toReal := by
          simp_rw [condYGivenXM_eq_div, condYGivenX_eq_div]
          have h1 : (margXM q ((), m0)).toReal = 1 := by
            rw [margXM_apply_toReal]; simpa [Fintype.sum_bool, add_comm] using hab
          have h2 : (μ ((), y)).toReal = (p ((), y, m0)).toReal := by
            rw [hp_apply]; cases y <;> [exact hμ_f; exact hμ_t]
          rw [h1, div_one, hp_xy, hμ_m, div_one, h2]
        rw [hcx, one_mul, hcy]
        refine Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) h1mη) ?_
        have h1 : (1 : ℝ) ≤ ((q ((), y, m0)).toReal / (p ((), y, m0)).toReal) *
            ((q ((), y, m0)).toReal / (p ((), y, m0)).toReal) ^ I := by
          have := Real.one_le_rpow hy_ge1 (by linarith : 0 ≤ I); nlinarith
        have h2 : (1 - η / 2) / (1 - η) ≤ |condAdv q f m0| ^ (-12 * I / deltaConst) := by
          have hinv : (1 : ℝ) / (1 - η) ≤ |condAdv q f m0|⁻¹ := by
            rw [one_div]; exact inv_anti₀ hadv_pos hadv_lt.le
          have hstep : (1 / (1 - η)) ≤ (|condAdv q f m0|⁻¹) ^ (12 * I / deltaConst) := by
            calc
              1 / (1 - η) = (1 / (1 - η)) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (1 / (1 - η)) ^ (12 * I / deltaConst) :=
                Real.rpow_le_rpow_of_exponent_le (by rw [one_le_div h1mη]; linarith)
                  (by norm_num [deltaConst_eq_val]; linarith)
              _ ≤ (|condAdv q f m0|⁻¹) ^ (12 * I / deltaConst) :=
                Real.rpow_le_rpow (by positivity) hinv (by norm_num [deltaConst_eq_val]; linarith)
          have hlt2 : (1 - η / 2) / (1 - η) ≤ 1 / (1 - η) :=
            div_le_div_of_nonneg_right (by linarith) h1mη.le
          rw [show |condAdv q f m0| ^ (-12 * I / deltaConst) =
            (|condAdv q f m0|⁻¹) ^ (12 * I / deltaConst) by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hadv_pos.le]; ring_nf]
          exact hlt2.trans hstep
        have h2_pos : 0 < (1 - η / 2) / (1 - η) := div_pos (by linarith) h1mη
        nlinarith [mul_le_mul h1 h2 h2_pos.le (by positivity)]
  · let q : PMF (Unit × Bool × Transcript M) := PMF.pure ((), false, fun _ => ())
    have hq_rect : IsRectangularDist (margXY p) q := by
      refine ⟨fun _ _ => 1, fun b _ => if b then 0 else 1 / (1 - η),
        fun _ _ => zero_le_one,
        fun b _ => by dsimp only; split_ifs <;> [exact le_rfl; positivity],
        fun x y m => ?_⟩
      rw [hp_xy]
      have hm : m = fun _ => () := funext fun _ => rfl
      cases y
      · simp only [q, hm, PMF.pure_apply, ↓reduceIte,
          ENNReal.toReal_one, Bool.false_eq_true, hμ_f]
        field_simp [h1mη.ne']
      · simp [q, hm]
    refine (marginalInfo_le_marginalInfoDist hq_rect).trans ?_
    rw [marginalInfoDist_le_iff]
    intro x y m hmem
    have hxy : x = () ∧ y = false ∧ m = fun _ => () := by
      simpa only [q, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using hmem
    rcases hxy with ⟨rfl, rfl, rfl⟩
    have hp_f : (p ((), false, fun _ => ())).toReal = 1 - η := by rw [hp_apply]; simp
    have hq_f : (q ((), false, fun _ => ())).toReal = 1 := by simp [q]
    have hm_q : (margM q (fun _ => ())).toReal = 1 := by
      rw [margM_apply_toReal, Fintype.sum_unique, Fintype.sum_bool]
      simp [q]
    have hadv_q : condAdv q f (fun _ => ()) = 1 := by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [Fintype.sum_unique, Fintype.sum_bool]
      simp [q, hm_q, f, boolSign_eq_ite]
    have hp_ne : (p ((), false, fun _ => ())).toReal ≠ 0 := by rw [hp_f]; exact h1mη.ne'
    have hadv_ne : condAdv q f (fun _ => ()) ≠ 0 := by rw [hadv_q]; norm_num
    refine ⟨hp_ne, hadv_ne, ?_⟩
    have hcx : condXGivenYM q () false (fun _ => ()) / condXGivenY (margXY p) () false = 1 := by
      simp_rw [condXGivenYM_eq_div, condXGivenY_eq_div]
      have h1 : (margYM q (false, fun _ => ())).toReal = 1 := by
        rw [margYM_apply_toReal, Fintype.sum_unique]; simp [q]
      have h2 : ((margXY p).map Prod.snd false).toReal = 1 - η := by
        rw [hp_xy, PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_unique,
          Fintype.sum_bool]
        simp [hμ_f]
      rw [h1, hq_f, h2, hp_xy, hμ_f, div_one, div_self h1mη.ne', div_one]
    have hcy : condYGivenXM q () false (fun _ => ()) / condYGivenX (margXY p) () false =
        1 / (1 - η) := by
      simp_rw [condYGivenXM_eq_div, condYGivenX_eq_div]
      have h1 : (margXM q ((), fun _ => ())).toReal = 1 := by
        rw [margXM_apply_toReal, Fintype.sum_bool]; simp [q]
      rw [h1, hq_f, div_one, hp_xy, hμ_m, div_one, hμ_f, one_div]
    rw [hcx, one_mul, hcy, hq_f, hp_f, hadv_q, abs_one, Real.one_rpow, mul_one]
    have hpow : (1 / (1 - η)) * (1 / (1 - η)) ^ I = (1 / (1 - η)) ^ (I + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    rw [hpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

/-- **Case-1 Counterexample (`thm:subadditivity`, `subadd.tex:4-10`)**:
For every additive constant $C \in \mathbb{R}$, the unfloored inequality with
$3 I \log_2(\mathsf{M}_I / I) + C I$ fails even when $\mathsf{M}_I > 0$ (no totalization at $0$). -/
theorem thm_subadditivity_literal_false :
    ∀ (C : ℝ), ∃ (M_val : ℝ), 0 < M_val ∧
      ∃ (r : ℕ) (M : Fin (r + 1) → Type) (_ : ∀ j, Fintype (M j))
        (μ₁ : PMF (Unit × Bool)) (μ₂ : PMF (Unit × Unit))
        (p : PMF ((Unit × Unit) × (Bool × Unit) × Transcript M))
        (f : Unit → Bool → Bool) (g : Unit → Unit → Bool),
        IsProtocolDist p ∧ margXY p = prodInputDist μ₁ μ₂ ∧
        marginalInfo (1 : ℝ) p (fun x y => xor (f x.1 y.1) (g x.2 y.2)) = (M_val : EReal) ∧
        ∀ (p₁ : PMF (Unit × Bool × Transcript (SplitM1 Unit M)))
          (p₂ : PMF (Unit × Unit × Transcript (SplitM2 Unit M))),
          ((1 / 2 : ℝ) * M_val + 3 * (1 : ℝ) * Real.logb 2 (M_val / 1) + C * 1 : EReal) <
            min (marginalInfo 1 p₁ f) (marginalInfo 1 p₂ g) := by
  intro C
  let B : ℝ := (2 : ℝ) ^ (-(|C| + 2) / 3)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let η : ℝ := min (1 / 8) (1 - (2 : ℝ) ^ (-B / 4))
  have hη0 : 0 < η := by
    refine lt_min (by norm_num) ?_
    have : (2 : ℝ) ^ (-B / 4) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this; linarith
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mη : 0 < 1 - η := by linarith
  obtain ⟨hp_proto, hp_xy, hM_pos, hM_ub⟩ :=
    trivial_biased_marginalInfo_bounds (I := 1) (η := η) le_rfl hη0 hη1
  let μ₁ : PMF (Unit × Bool) := PMF.ofFintype (fun z =>
    ENNReal.ofReal (if z.2 then η else 1 - η)) (by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_unique, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num)
  let μ₂ : PMF (Unit × Unit) := PMF.pure ((), ())
  let M : Fin 2 → Type := fun _ => Unit
  let p0 : PMF (Unit × Bool × Transcript M) := μ₁.map fun z => (z.1, z.2, fun _ => ())
  let f : Unit → Bool → Bool := fun _ b => b
  let g : Unit → Unit → Bool := fun _ _ => false
  let eX : Unit ≃ Unit × Unit :=
    { toFun := fun _ => ((), ())
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eY : Bool ≃ Bool × Unit :=
    { toFun := fun b => (b, ())
      invFun := fun z => z.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let p := mapInputs eX eY p0
  have hp : IsProtocolDist p := isProtocolDist_mapInputs eX eY hp_proto
  have hpxy : margXY p = prodInputDist μ₁ μ₂ := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    cases x₁; cases x₂; cases y₂
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    have hXY : (margXY p (eX (), eY y₁)).toReal = (margXY p0 ((), y₁)).toReal := by
      rw [margXY_apply_toReal, margXY_apply_toReal]
      exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p0 _ _ _
    change (margXY p (eX (), eY y₁)).toReal = _
    rw [hXY, hp_xy, prodInputDist_apply]
    simp only [μ₂, PMF.pure_apply, ↓reduceIte, mul_one]
    rfl
  have hM_eq : marginalInfo 1 p (fun x y => xor (f x.1 y.1) (g x.2 y.2)) = marginalInfo 1 p0 f := by
    rw [marginalInfo_mapInputs]
    congr 1; funext x y; simp [f, g, eX, eY]
  have hM_ne_top : marginalInfo 1 p0 f ≠ ⊤ := fun htop => by
    rw [htop] at hM_ub; exact not_le_of_gt (EReal.coe_lt_top _) hM_ub
  have hM_ne_bot : marginalInfo 1 p0 f ≠ ⊥ := fun hbot => by
    rw [hbot] at hM_pos; exact lt_irrefl ⊥ (lt_trans (EReal.bot_lt_coe 0) hM_pos)
  set M_val : ℝ := (marginalInfo 1 p0 f).toReal
  have hM_coe : marginalInfo 1 p0 f = (M_val : EReal) := (EReal.coe_toReal hM_ne_top hM_ne_bot).symm
  have hM_val_pos : 0 < M_val := by rw [hM_coe] at hM_pos; exact EReal.coe_lt_coe_iff.mp hM_pos
  have hM_val_lt : M_val < B := by
    have h1 : M_val ≤ (1 + 1) * Real.logb 2 (1 / (1 - η)) := by
      rw [hM_coe] at hM_ub; exact EReal.coe_le_coe_iff.mp hM_ub
    have h2' : (2 : ℝ) ^ (-B / 4) ≤ 1 - η := by
      linarith [min_le_right (1 / 8 : ℝ) (1 - (2 : ℝ) ^ (-B / 4))]
    have hinv : 1 / (1 - η) ≤ (2 : ℝ) ^ (B / 4) := by
      rw [div_le_iff₀ h1mη]
      calc
        (1 : ℝ) = (2 : ℝ) ^ (B / 4) * (2 : ℝ) ^ (-B / 4) := by
          rw [← Real.rpow_add (by norm_num), show B / 4 + -B / 4 = 0 by ring, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ (B / 4) * (1 - η) := mul_le_mul_of_nonneg_left h2' (by positivity)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hinv
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  refine ⟨M_val, hM_val_pos, 1, M, inferInstance, μ₁, μ₂, p, f, g, hp, hpxy,
    hM_eq.trans hM_coe, fun p₁ p₂ => ?_⟩
  have hlog_lt : Real.logb 2 (M_val / 1) < -(|C| + 2) / 3 := by
    rw [div_one]
    calc
      Real.logb 2 M_val < Real.logb 2 B := Real.logb_lt_logb (by norm_num) hM_val_pos hM_val_lt
      _ = -(|C| + 2) / 3 := Real.logb_rpow (by norm_num) (by norm_num)
  have hrhs_neg : (1 / 2 : ℝ) * M_val + 3 * 1 * Real.logb 2 (M_val / 1) + C * 1 < 0 := by
    have hB_le1 : B ≤ 1 := by
      have : -(|C| + 2) / 3 ≤ 0 := by have := abs_nonneg C; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans_eq (by simp)
    have := le_abs_self C
    linarith
  have hmin_nn : (0 : EReal) ≤ min (marginalInfo 1 p₁ f) (marginalInfo 1 p₂ g) :=
    le_min (marginalInfo_nonneg_of_one p₁ f) (marginalInfo_nonneg_of_one p₂ g)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hrhs_neg) hmin_nn

/-- **Case-1 Counterexample (`lem:single-shot-marg-bound`, `main.tex:154-156`)**:
For every universal constant $\Delta > 0$, the unfloored inequality with
$\Delta I (1 + \log_2(\mathsf{M}_I / (n I)))$ fails even when $\mathsf{M}_I > 0$ and $n = 1$. -/
theorem thm_single_shot_marg_bound_literal_false :
    ∀ (Δ : ℝ), 0 < Δ → ∃ (M_val : ℝ), 0 < M_val ∧
      ∃ (μ : PMF (Unit × Bool)) (M : Fin 2 → Type) (_ : ∀ j, Fintype (M j))
        (p : PMF ((Fin 1 → Unit) × (Fin 1 → Bool) × Transcript M))
        (f : Unit → Bool → Bool),
        IsProtocolDist p ∧ margXY p = prodDistPow μ 1 ∧
        marginalInfo (1 : ℝ) p (xorPow f 1) = (M_val : EReal) ∧
        ∀ (M' : Fin 2 → Type) [∀ j, Fintype (M' j)] (p' : PMF (Unit × Bool × Transcript M')),
          ((M_val / 1 + Δ * 1 * (1 + Real.logb 2 (M_val / (1 * 1))) : ℝ) : EReal) <
            marginalInfo 1 p' f := by
  intro Δ hΔ
  let B : ℝ := (2 : ℝ) ^ (-(1 + 1 / Δ + 1))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let η : ℝ := min (1 / 8) (1 - (2 : ℝ) ^ (-B / 4))
  have hη0 : 0 < η := by
    refine lt_min (by norm_num) ?_
    have : (2 : ℝ) ^ (-B / 4) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this; linarith
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mη : 0 < 1 - η := by linarith
  obtain ⟨hp_proto, hp_xy, hM_pos, hM_ub⟩ :=
    trivial_biased_marginalInfo_bounds (I := 1) (η := η) le_rfl hη0 hη1
  let μ : PMF (Unit × Bool) := PMF.ofFintype (fun z =>
    ENNReal.ofReal (if z.2 then η else 1 - η)) (by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_unique, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num)
  let M : Fin 2 → Type := fun _ => Unit
  let p0 : PMF (Unit × Bool × Transcript M) := μ.map fun z => (z.1, z.2, fun _ => ())
  let f : Unit → Bool → Bool := fun _ b => b
  let eX : Unit ≃ (Fin 1 → Unit) := (Equiv.funUnique (Fin 1) Unit).symm
  let eY : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  let p := mapInputs eX eY p0
  have hp : IsProtocolDist p := isProtocolDist_mapInputs eX eY hp_proto
  have hpxy : margXY p = prodDistPow μ 1 := by
    ext ⟨x, y⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    have hx : x = eX () := funext fun _ => rfl
    have hy : y = eY (y 0) := funext fun i => by rw [Fin.eq_zero i]; rfl
    have hXY : (margXY p (eX (), eY (y 0))).toReal = (margXY p0 ((), y 0)).toReal := by
      rw [margXY_apply_toReal, margXY_apply_toReal]
      exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p0 _ _ _
    rw [hx, hy, hXY, hp_xy, prodDistPow_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    rfl
  have hM_eq : marginalInfo 1 p (xorPow f 1) = marginalInfo 1 p0 f := by
    rw [marginalInfo_mapInputs]
    congr 1; funext x y; simp [f, xorPow_eq_foldl, eY]
  have hM_ne_top : marginalInfo 1 p0 f ≠ ⊤ := fun htop => by
    rw [htop] at hM_ub; exact not_le_of_gt (EReal.coe_lt_top _) hM_ub
  have hM_ne_bot : marginalInfo 1 p0 f ≠ ⊥ := fun hbot => by
    rw [hbot] at hM_pos; exact lt_irrefl ⊥ (lt_trans (EReal.bot_lt_coe 0) hM_pos)
  set M_val : ℝ := (marginalInfo 1 p0 f).toReal
  have hM_coe : marginalInfo 1 p0 f = (M_val : EReal) := (EReal.coe_toReal hM_ne_top hM_ne_bot).symm
  have hM_val_pos : 0 < M_val := by rw [hM_coe] at hM_pos; exact EReal.coe_lt_coe_iff.mp hM_pos
  have hM_val_lt : M_val < B := by
    have h1 : M_val ≤ (1 + 1) * Real.logb 2 (1 / (1 - η)) := by
      rw [hM_coe] at hM_ub; exact EReal.coe_le_coe_iff.mp hM_ub
    have h2' : (2 : ℝ) ^ (-B / 4) ≤ 1 - η := by
      linarith [min_le_right (1 / 8 : ℝ) (1 - (2 : ℝ) ^ (-B / 4))]
    have hinv : 1 / (1 - η) ≤ (2 : ℝ) ^ (B / 4) := by
      rw [div_le_iff₀ h1mη]
      calc
        (1 : ℝ) = (2 : ℝ) ^ (B / 4) * (2 : ℝ) ^ (-B / 4) := by
          rw [← Real.rpow_add (by norm_num), show B / 4 + -B / 4 = 0 by ring, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ (B / 4) * (1 - η) := mul_le_mul_of_nonneg_left h2' (by positivity)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hinv
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  refine ⟨M_val, hM_val_pos, μ, M, inferInstance, p, f, hp, hpxy, hM_eq.trans hM_coe,
    fun M' _ p' => ?_⟩
  have hlog_lt : Real.logb 2 (M_val / (1 * 1)) < -(1 + 1 / Δ + 1) := by
    rw [mul_one, div_one]
    calc
      Real.logb 2 M_val < Real.logb 2 B := Real.logb_lt_logb (by norm_num) hM_val_pos hM_val_lt
      _ = -(1 + 1 / Δ + 1) := Real.logb_rpow (by norm_num) (by norm_num)
  have hB_le1 : B ≤ 1 := by
    have : -(1 + 1 / Δ + 1) ≤ 0 := by have := div_pos one_pos hΔ; linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans_eq (by simp)
  have hrhs_neg : M_val / 1 + Δ * 1 * (1 + Real.logb 2 (M_val / (1 * 1))) < 0 := by
    have hmul := mul_lt_mul_of_pos_left hlog_lt hΔ
    have hcancel : Δ * (-(1 + 1 / Δ + 1)) = -2 * Δ - 1 := by field_simp [hΔ.ne']; ring
    linarith
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hrhs_neg) (marginalInfo_nonneg_of_one p' f)

/-- **Counterexample to literal `simulationtheorem2` (`main.tex:167-169`) at `C = 1`**:
When `C = 1`, `logb 2 1 = 0`, so the communication budget `Δ * I * (logb 2 C)^2` collapses to `0`.
Yet a `1`-message protocol (`M = fun _ => Bool`, where `m₁ = x` and `m_2, ..., m_C` are vacuously
`Bool`) on `X = Bool, Y = Unit` with `f x _ = x` and uniform `μ` has `extMarginalInfo 1 p f ≤ 1`,
while any `0`-bit protocol has `advDist μ 0 f = 0 < 1 / Δ`. Repaired by requiring `2 ≤ C` in
`thm_simulation_external`. -/
theorem thm_simulation_external_c1_false :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : PMF (X × Y))
      (M : Fin 2 → Type) (_ : ∀ j, Fintype (M j)) (_ : ∀ j, Nonempty (M j))
      (p : PMF (X × Y × Transcript M)) (f : X → Y → Bool),
      IsProtocolDist p ∧ margXY p = μ ∧
      (∀ j : Fin 2, 1 < j.val → M j = Bool) ∧
      extMarginalInfo 1 p f ≤ (1 : EReal) ∧
      ∀ Δ : ℝ, 0 < Δ → advDist μ (Δ * 1 * (Real.logb 2 (1 : ℕ)) ^ 2) f < 1 / Δ := by
  classical
  let μ : PMF (Bool × Unit) := PMF.uniformOfFintype (Bool × Unit)
  let M : Fin 2 → Type := fun _ => Bool
  let i1 : Fin 2 := ⟨1, by omega⟩
  have hsum_T : ∀ P : Transcript M → ℝ,
      ∑ m : Transcript M, P m =
        ∑ b0 : Bool, ∑ b1 : Bool, P (fun j => if j = 0 then b0 else b1) := fun P => by
    let e : (Bool × Bool) ≃ Transcript M :=
      { toFun := fun ab j => if j = 0 then ab.1 else ab.2
        invFun := fun m => (m 0, m i1)
        left_inv := fun ⟨a, b⟩ => by simp [i1]
        right_inv := fun m => funext fun j => by fin_cases j <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
  let p_fn : Bool × Unit × Transcript M → ℝ :=
    fun t => if t.2.2 i1 = t.1 then 1 / 4 else 0
  have hp_sum : ∑ t : Bool × Unit × Transcript M, p_fn t = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, hsum_T]
    simp [p_fn, i1]
    norm_num
  let p : PMF (Bool × Unit × Transcript M) := PMF.ofFintype
    (fun t => ENNReal.ofReal (p_fn t)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by dsimp [p_fn]; split_ifs <;> norm_num),
        hp_sum, ENNReal.ofReal_one])
  have hp_val : ∀ x y m, (p (x, y, m)).toReal = if m i1 = x then 1 / 4 else 0 := fun x y m => by
    simp only [p, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (by dsimp [p_fn]; split_ifs <;> norm_num)
  have hμ_val : ∀ x y, (μ (x, y)).toReal = 1 / 2 := fun x y => by
    simp [μ, PMF.uniformOfFintype_apply]
  have hpxy : margXY p = μ := by
    ext ⟨x, y⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [margXY_apply_toReal, hsum_T, hμ_val]
    cases x <;> simp [hp_val, i1] <;> norm_num
  have hp_proto : IsProtocolDist p := by
    intro x y m
    have hm0 : (margM0 p (m 0)).toReal = 1 / 2 := by
      rw [margM0_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, hsum_T]
      simp [hp_val, i1]; norm_num
    have hfin : (∏ i : { i : Fin 2 // 0 < i.val },
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) =
        condMsgGivenX p i1 x m := by
      have hsub : ∀ i : { i : Fin 2 // 0 < i.val }, i = ⟨i1, by decide⟩ := by
        rintro ⟨⟨v, hv⟩, hpos⟩
        have hv1 : v = 1 := by dsimp at hpos; omega
        subst hv1; rfl
      rw [Finset.prod_eq_single ⟨i1, by decide⟩]
      · simp [i1]
      · intro i _ hi; exact absurd (hsub i) hi
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hlt_eq : (margXPrefixLT p i1 (x, prefixLT m i1)).toReal = 1 / 4 := by
      rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
      have h1 : ∀ u : Bool × Unit × Transcript M,
          ((x, prefixLT m i1) = (u.1, prefixLT u.2.2 i1)) ↔ (x = u.1 ∧ m 0 = u.2.2 0) := fun u => by
        simp only [Prod.mk.injEq, and_congr_right_iff]; intro _
        constructor
        · intro h; exact congrFun h ⟨0, by decide⟩
        · intro h; funext ⟨⟨kv, hkv⟩, hlt⟩
          have hk0 : kv = 0 := by dsimp [i1] at hlt; omega
          subst hk0; exact h
      simp_rw [h1]; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Fintype.sum_unique, hsum_T]
        cases x <;> simp [hp_val, i1]
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hle_eq : (margXPrefixLE p i1 (x, prefixLE m i1)).toReal =
        if m i1 = x then 1 / 4 else 0 := by
      rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
      have h1 : ∀ u : Bool × Unit × Transcript M,
          ((x, prefixLE m i1) = (u.1, prefixLE u.2.2 i1)) ↔ (x = u.1 ∧ m = u.2.2) := fun u => by
        simp only [Prod.mk.injEq, and_congr_right_iff]; intro _
        constructor
        · intro h; funext j; exact congrFun h ⟨j, Nat.le_of_lt_succ j.isLt⟩
        · intro h; subst h; rfl
      simp_rw [h1]; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_eq_single m]
        · simp [hp_val]
        · intro m' _ hm'; simp [hm'.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hp_val, hpxy, hμ_val, hm0, hfin]
    simp_rw [condMsgGivenX_eq_div]; rw [hle_eq, hlt_eq]
    by_cases hm : m i1 = x <;> simp [hm]; norm_num
  let f : Bool → Unit → Bool := fun x _ => x
  have hM_le : extMarginalInfo 1 p f ≤ (1 : EReal) := by
    have hp_rect : IsRectangularDist (margXY p) p := by
      refine ⟨fun x m => if m i1 = x then 1 / 2 else 0, fun _ _ => 1,
        fun _ _ => by dsimp only; split_ifs <;> norm_num, fun _ _ => zero_le_one, fun x y m => ?_⟩
      rw [hp_val, hpxy, hμ_val]
      by_cases hm : m i1 = x <;> simp [hm]; norm_num
    refine (extMarginalInfo_le_extMarginalInfoDist hp_rect).trans ?_
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, extMarginalInfoDist_le_iff]
    intro x y m hmem
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
    have hm_eq : m i1 = x := by rw [hp_val] at hp_pos; by_contra h; simp [h] at hp_pos
    have hM_m : (margM p m).toReal = 1 / 4 := by
      rw [margM_apply_toReal, Fintype.sum_bool, Fintype.sum_unique]
      cases h1 : m i1 <;> simp [hp_val, h1]
    have hcond : condXYGivenM p x y m = 1 := by
      simp_rw [condXYGivenM_eq_div]; rw [hp_val, hM_m]; simp [hm_eq]
    have hadv : condAdv p f m = boolSign (m i1) := by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [Fintype.sum_bool, Fintype.sum_unique]
      cases h1 : m i1 <;> simp [hp_val, hM_m, h1, f, boolSign_eq_ite]
    have habs : |condAdv p f m| = 1 := by rw [hadv]; cases m i1 <;> simp [boolSign_eq_ite]
    have hp_ne : (p (x, y, m)).toReal ≠ 0 := hp_pos.ne'
    have ha_ne : condAdv p f m ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
    refine ⟨hp_ne, ha_ne, ?_⟩
    rw [hcond, habs, hpxy, hμ_val, div_self hp_ne]
    norm_num [Real.logb_self_eq_one]
  refine ⟨Bool, Unit, inferInstance, inferInstance, μ, M, inferInstance, inferInstance, p, f,
    hp_proto, hpxy, fun _ _ => rfl, hM_le, fun Δ hΔ => ?_⟩
  simp only [Nat.cast_one, Real.logb_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero]
  have hadv0 : advDist μ 0 f ≤ 0 := by
    rw [advDist_le_iff le_rfl]
    intro π hcost
    simp_rw [protoAdvDist_eq_sum]
    have hconst : ∀ proto ∈ π.support, ∃ z : Bool, proto = Protocol.output z := fun proto hp => by
      have hd : (proto.depth : ℝ) ≤ 0 := hcost proto hp
      have hd0 : proto.depth = 0 := by exact_mod_cast le_antisymm hd (Nat.cast_nonneg _)
      cases proto with
      | output z => exact ⟨z, rfl⟩
      | alice _ _ _ => simp [Protocol.depth_alice] at hd0
      | bob _ _ _ => simp [Protocol.depth_bob] at hd0
    have hsum_err : π.errorProb (fun a b z => f a b = z) false () +
        π.errorProb (fun a b z => f a b = z) true () = 1 := by
      have htsum : π.toOuterMeasure {proto | ¬f false () = proto.run false ()} +
          π.toOuterMeasure {proto | ¬f true () = proto.run true ()} = 1 := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add, ← π.tsum_coe]
        refine tsum_congr fun proto => ?_
        by_cases hmem : proto ∈ π.support
        · obtain ⟨z, rfl⟩ := hconst proto hmem
          cases z <;> simp [Set.indicator, Set.mem_ofPred_eq, Protocol.run, f]
        · have h0 : π proto = 0 := (π.apply_eq_zero_iff _).mpr hmem
          simp [Set.indicator, h0]
      have hne_top : ∀ s : Set (Protocol Bool Unit Bool), π.toOuterMeasure s ≠ ⊤ := fun s => by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [PMF.toOuterMeasure_apply]
        exact (tsum_le_tsum fun a => Set.indicator_le_self s _ a).trans_eq π.tsum_coe
      unfold PublicCoin.errorProb PMF.errorProb
      rw [← ENNReal.toReal_add (hne_top _) (hne_top _), htsum, ENNReal.toReal_one]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, hμ_val, protoAdvAt_eq_sub]
    linarith
  exact lt_of_le_of_lt hadv0 (div_pos one_pos hΔ)

/-- **Counterexample to literal `thm:bounded-round-sim` (`main.tex:177-179`) at `r = 1`**:
For `X = Y = Bool`, `f x y = xor x y`, uniform `μ`, `r = 1`, `M = fun _ => Bool`, and the
completely uniform `1`-round protocol distribution `p` (`1/16` on each `(x, y, m)`):
`marginalInfo 1 p f ≤ 4` (with `I = 1`, `α = 4`), yet every `1`-round protocol has only one
speaker, so `advDistRounds 1 μ C f = 0 < 1 / Δ` for every `C` and `Δ > 0`. Repaired by requiring
`2 ≤ r` in `thm_bounded_round_sim`. -/
theorem thm_bounded_round_sim_r1_false :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : PMF (X × Y))
      (M : Fin 2 → Type) (_ : ∀ j, Fintype (M j)) (_ : ∀ j, Nonempty (M j))
      (p : PMF (X × Y × Transcript M)) (f : X → Y → Bool),
      IsProtocolDist p ∧ margXY p = μ ∧ M ⟨1, by omega⟩ = Bool ∧
      marginalInfo 1 p f ≤ (4 : EReal) ∧
      ∀ (C Δ : ℝ), 0 < Δ → advDistRounds 1 μ C f < 1 / Δ := by
  classical
  let μ : PMF (Bool × Bool) := PMF.uniformOfFintype (Bool × Bool)
  let M : Fin 2 → Type := fun _ => Bool
  let i1 : Fin 2 := ⟨1, by omega⟩
  have hsum_T : ∀ P : Transcript M → ℝ,
      ∑ m : Transcript M, P m =
        ∑ b0 : Bool, ∑ b1 : Bool, P (fun j => if j = 0 then b0 else b1) := fun P => by
    let e : (Bool × Bool) ≃ Transcript M :=
      { toFun := fun ab j => if j = 0 then ab.1 else ab.2
        invFun := fun m => (m 0, m i1)
        left_inv := fun ⟨a, b⟩ => by simp [i1]
        right_inv := fun m => funext fun j => by fin_cases j <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]; rfl
  have hcardT : Fintype.card (Transcript M) = 4 := by
    simp [M, Fintype.card_pi, Fintype.card_bool]
  let p : PMF (Bool × Bool × Transcript M) := PMF.uniformOfFintype _
  let f : Bool → Bool → Bool := xor
  have hp_val : ∀ t, (p t).toReal = 1 / 16 := fun t => by
    simp [p, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool, hcardT]
  have hμ_val : ∀ x y, (μ (x, y)).toReal = 1 / 4 := fun _ _ => by
    simp [μ, PMF.uniformOfFintype_apply]
  have hpxy : margXY p = μ := by
    ext ⟨x, y⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [margXY_apply_toReal, hμ_val]
    simp [hp_val, hcardT]; norm_num
  have hp_proto : IsProtocolDist p := by
    intro x y m
    have hm0 : (margM0 p (m 0)).toReal = 1 / 2 := by
      rw [margM0_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hsum_T]
      simp [hp_val]; norm_num
    have hfin : (∏ i : { i : Fin 2 // 0 < i.val },
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) =
        condMsgGivenX p i1 x m := by
      have hsub : ∀ i : { i : Fin 2 // 0 < i.val }, i = ⟨i1, by decide⟩ := by
        rintro ⟨⟨v, hv⟩, hpos⟩
        have hv1 : v = 1 := by dsimp at hpos; omega
        subst hv1; rfl
      rw [Finset.prod_eq_single ⟨i1, by decide⟩]
      · simp [i1]
      · intro i _ hi; exact absurd (hsub i) hi
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hlt_eq : (margXPrefixLT p i1 (x, prefixLT m i1)).toReal = 1 / 4 := by
      rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
      have h1 : ∀ u : Bool × Bool × Transcript M,
          ((x, prefixLT m i1) = (u.1, prefixLT u.2.2 i1)) ↔ (x = u.1 ∧ m 0 = u.2.2 0) := fun u => by
        simp only [Prod.mk.injEq, and_congr_right_iff]; intro _
        constructor
        · intro h; exact congrFun h ⟨0, by decide⟩
        · intro h; funext ⟨⟨kv, hkv⟩, hlt⟩
          have hk0 : kv = 0 := by dsimp [i1] at hlt; omega
          subst hk0; exact h
      simp_rw [h1]; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp_rw [Fintype.sum_prod_type, hsum_T]
        simp [hp_val]; norm_num
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hle_eq : (margXPrefixLE p i1 (x, prefixLE m i1)).toReal = 1 / 8 := by
      rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
      have h1 : ∀ u : Bool × Bool × Transcript M,
          ((x, prefixLE m i1) = (u.1, prefixLE u.2.2 i1)) ↔ (x = u.1 ∧ m = u.2.2) := fun u => by
        simp only [Prod.mk.injEq, and_congr_right_iff]; intro _
        constructor
        · intro h; funext j; exact congrFun h ⟨j, Nat.le_of_lt_succ j.isLt⟩
        · intro h; subst h; rfl
      simp_rw [h1]; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
        · simp [hp_val]; norm_num
        · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => by simp [hm'.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hp_val, hpxy, hμ_val, hm0, hfin]
    simp_rw [condMsgGivenX_eq_div]; rw [hle_eq, hlt_eq]; norm_num
  let q_fn : Bool × Bool × Transcript M → ℝ :=
    fun t => if t.1 = t.2.2 i1 ∧ t.2.1 = false then 1 / 4 else 0
  have hq_sum : ∑ t : Bool × Bool × Transcript M, q_fn t = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hsum_T]
    simp [q_fn, i1]
    norm_num
  let q : PMF (Bool × Bool × Transcript M) := PMF.ofFintype
    (fun t => ENNReal.ofReal (q_fn t)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by dsimp [q_fn]; split_ifs <;> norm_num),
        hq_sum, ENNReal.ofReal_one])
  have hq_toReal : ∀ t, (q t).toReal = q_fn t := fun t => by
    simp only [q, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (by dsimp [q_fn]; split_ifs <;> norm_num)
  have hq_rect : IsRectangularDist (margXY p) q := by
    refine ⟨fun x m => if x = m i1 then 1 else 0, fun y _ => if y = false then 1 else 0,
      fun _ _ => by dsimp only; split_ifs <;> norm_num,
      fun _ _ => by dsimp only; split_ifs <;> norm_num,
      fun x y m => ?_⟩
    rw [hq_toReal, hpxy, hμ_val]
    by_cases hx : x = m i1 <;> by_cases hy : y = false <;> simp [q_fn, hx, hy]
  have hM_le : marginalInfo 1 p f ≤ (4 : EReal) := by
    refine (marginalInfo_le_marginalInfoDist hq_rect).trans ?_
    rw [show (4 : EReal) = ((4 : ℝ) : EReal) by rfl, marginalInfoDist_le_iff]
    intro x y m hmem
    have hq_pos : 0 < (q (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
    rw [hq_toReal] at hq_pos
    have hxy : x = m i1 ∧ y = false := by
      dsimp [q_fn] at hq_pos; by_contra h; simp [h] at hq_pos
    have hqM : (margM q m).toReal = 1 / 4 := by
      rw [margM_apply_toReal, Fintype.sum_bool, Fintype.sum_bool]
      cases h1 : m i1 <;> simp [hq_toReal, q_fn, h1]
    have hqYM : (margYM q (y, m)).toReal = 1 / 4 := by
      rw [margYM_apply_toReal, Fintype.sum_bool]
      cases h1 : m i1 <;> simp [hq_toReal, q_fn, h1, hxy.2]
    have hqXM : (margXM q (x, m)).toReal = 1 / 4 := by
      rw [margXM_apply_toReal, Fintype.sum_bool]
      simp [hq_toReal, q_fn, hxy.1]
    have hcX : condXGivenYM q x y m = 1 := by
      simp_rw [condXGivenYM_eq_div]; rw [hq_toReal, hqYM]; simp [q_fn, hxy]
    have hcY : condYGivenXM q x y m = 1 := by
      simp_rw [condYGivenXM_eq_div]; rw [hq_toReal, hqXM]; simp [q_fn, hxy]
    have hpX : condXGivenY (margXY p) x y = 1 / 2 := by
      simp_rw [condXGivenY_eq_div]; rw [hpxy, hμ_val, PMF.map_apply_toReal, Fintype.sum_prod_type]
      simp [hμ_val]; norm_num
    have hpY : condYGivenX (margXY p) x y = 1 / 2 := by
      simp_rw [condYGivenX_eq_div]; rw [hpxy, hμ_val, PMF.map_apply_toReal, Fintype.sum_prod_type]
      simp [hμ_val]; norm_num
    have hadv : condAdv q f m = boolSign (m i1) := by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [Fintype.sum_bool, Fintype.sum_bool]
      cases h1 : m i1 <;> simp [hq_toReal, hqM, q_fn, h1, f, boolSign_eq_ite]
    have habs : |condAdv q f m| = 1 := by rw [hadv]; cases m i1 <;> simp [boolSign_eq_ite]
    have hp_ne : (p (x, y, m)).toReal ≠ 0 := by rw [hp_val]; norm_num
    have ha_ne : condAdv q f m ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
    refine ⟨hp_ne, ha_ne, ?_⟩
    rw [hcX, hcY, hpX, hpY, hq_toReal, hp_val, habs]; simp only [q_fn, hxy, and_self, ↓reduceIte]
    rw [show (1 / (1 / 2 : ℝ)) * (1 / (1 / 2)) * ((1 / 4) / (1 / 16)) ^ (1 : ℝ) *
        1 ^ (-12 * 1 / deltaConst) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨Bool, Bool, inferInstance, inferInstance, μ, M, inferInstance, inferInstance, p, f,
    hp_proto, hpxy, rfl, hM_le, fun C Δ hΔ => ?_⟩
  have hzero_r0A : ∀ proto : Protocol Bool Bool Bool,
      protocolRoundsAux (some false) proto = 0 → ∀ x, proto.run x false = proto.run x true := by
    intro proto
    induction proto with
    | output _ => intro _ _; rfl
    | alice send p₀ p₁ ih₀ ih₁ =>
      intro hr x; simp only [protocolRoundsAux_alice_false] at hr
      have h0 : protocolRoundsAux (some false) p₀ = 0 := by omega
      have h1 : protocolRoundsAux (some false) p₁ = 0 := by omega
      simp only [Protocol.run]
      cases send x <;> simp [ih₀ h0 x, ih₁ h1 x]
    | bob _ _ _ _ _ => intro hr; simp  at hr
  have hzero_r0B : ∀ proto : Protocol Bool Bool Bool,
      protocolRoundsAux (some true) proto = 0 → ∀ y, proto.run false y = proto.run true y := by
    intro proto
    induction proto with
    | output _ => intro _ _; rfl
    | bob send p₀ p₁ ih₀ ih₁ =>
      intro hr y; simp only [protocolRoundsAux_bob_true] at hr
      have h0 : protocolRoundsAux (some true) p₀ = 0 := by omega
      have h1 : protocolRoundsAux (some true) p₁ = 0 := by omega
      simp only [Protocol.run]
      cases send y <;> simp [ih₀ h0 y, ih₁ h1 y]
    | alice _ _ _ _ _ => intro hr; simp  at hr
  have hzero_r1 : ∀ proto : Protocol Bool Bool Bool,
      protocolRounds proto ≤ 1 →
      (∀ x, proto.run x false = proto.run x true) ∨
        (∀ y, proto.run false y = proto.run true y) := by
    intro proto hr
    cases proto with
    | output _ => left; intro _; rfl
    | alice send p₀ p₁ =>
      left; simp only [protocolRounds_eq_aux, protocolRoundsAux_alice_none] at hr
      have h0 : protocolRoundsAux (some false) p₀ = 0 := by omega
      have h1 : protocolRoundsAux (some false) p₁ = 0 := by omega
      intro x; simp only [Protocol.run]
      cases send x <;> simp [hzero_r0A p₀ h0 x, hzero_r0A p₁ h1 x]
    | bob send p₀ p₁ =>
      right; simp only [protocolRounds_eq_aux, protocolRoundsAux_bob_none] at hr
      have h0 : protocolRoundsAux (some true) p₀ = 0 := by omega
      have h1 : protocolRoundsAux (some true) p₁ = 0 := by omega
      intro y; simp only [Protocol.run]
      cases send y <;> simp [hzero_r0B p₀ h0 y, hzero_r0B p₁ h1 y]
  have hadv0 : advDistRounds 1 μ C f ≤ 0 := by
    by_cases hC0 : 0 ≤ C
    · rw [advDistRounds_le_iff hC0]
      intro π ⟨_, hrounds⟩
      simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
      have hsum_err : ∑ x : Bool, ∑ y : Bool, π.errorProb (fun a b z => f a b = z) x y = 2 := by
        have htsum : ∑ x : Bool, ∑ y : Bool,
            π.toOuterMeasure {proto | ¬f x y = proto.run x y} = 2 := by
          simp only [PMF.toOuterMeasure_apply, Fintype.sum_bool]
          rw [← tsum_add, ← tsum_add, ← tsum_add]
          have h2 : (2 : ℝ≥0∞) = ∑' proto, (π proto + π proto) := by
            rw [tsum_add, π.tsum_coe]; norm_num
          rw [h2]
          refine tsum_congr fun proto => ?_
          by_cases hmem : proto ∈ π.support
          · rcases hzero_r1 proto (hrounds proto hmem) with hA | hB
            · simp only [Set.indicator, Set.mem_ofPred_eq, hA false, hA true, f]
              rcases Bool.eq_false_or_eq_true (proto.run false true) with h1 | h1 <;>
                rcases Bool.eq_false_or_eq_true (proto.run true true) with h2 | h2 <;>
                simp [h1, h2]
            · simp only [Set.indicator, Set.mem_ofPred_eq, hB false, hB true, f]
              rcases Bool.eq_false_or_eq_true (proto.run true false) with h1 | h1 <;>
                rcases Bool.eq_false_or_eq_true (proto.run true true) with h2 | h2 <;>
                simp [h1, h2]
          · have h0 : π proto = 0 := (π.apply_eq_zero_iff _).mpr hmem
            simp [Set.indicator, h0]
        have hne_top : ∀ s : Set (Protocol Bool Bool Bool), π.toOuterMeasure s ≠ ⊤ := fun s => by
          refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum fun a => Set.indicator_le_self s _ a).trans_eq π.tsum_coe
        unfold PublicCoin.errorProb PMF.errorProb
        simp_rw [← ENNReal.toReal_sum (fun y _ => hne_top _)]
        rw [← ENNReal.toReal_sum (fun x _ => ENNReal.sum_ne_top.mpr fun y _ => hne_top _)]
        rw [htsum]; norm_num
      rw [Fintype.sum_prod_type]
      simp_rw [hμ_val, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
      simp only [Fintype.sum_bool] at hsum_err ⊢
      linarith
    · simp_rw [advDistRounds_eq_sSup]
      have hemp : { v : ℝ | ∃ π : PublicCoin Bool Bool Bool, PublicCoinHasCostRounds π C 1 ∧
          v = protoAdvDist π μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hcost, _⟩, _⟩
        obtain ⟨proto, hp⟩ := π.support_nonempty
        linarith [hcost proto hp, (Nat.cast_nonneg proto.depth : (0 : ℝ) ≤ proto.depth)]
      rw [hemp, Real.sSup_empty]
  exact lt_of_le_of_lt hadv0 (div_pos one_pos hΔ)

end Counterexamples

end Papers.arxiv_2312_03076
