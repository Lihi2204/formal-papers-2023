module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.ZeroOneLimit
public import Papers.arxiv_2310_16657.TailBounds

import Papers.arxiv_2310_16657.StoppingTime
import PaperLib.Probability.Independence.BorelCantelli
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Log

/-!
# Limsup Law for Scaled Rarely Visited Edge Counts

This module establishes the almost-sure upper and lower bounds for the normalized upper limit
`limsup_{n → ∞} α(n) / (log n)^2` of the rarely visited edge count of a one-dimensional simple
symmetric random walk, proving Theorem 1.3 of Ze-Chun Hu,
Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited edges of the
simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.thm_limitation_of_alpha`: there exists a deterministic constant
  `C : ℝ` with `0 < C`, `1 / 32 < C`, and `C ≤ 1 / 2` such that
  `P.real {ω | Filter.limsup (fun n : ℕ ↦ ((α(n)(ω) / (Real.log n) ^ 2 : ℝ) : EReal))`
  `Filter.atTop = (C : EReal)} = 1`.
- `Papers.arxiv_2310_16657.thm_limitation_of_alpha_ae`: almost-sure formulation of
  `thm_limitation_of_alpha`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 1, Theorem 1.3 (`\label{thm: limitation of alpha(n)}`, lines 155–161) and Section 3.3
  (lines 887–984): `thm_limitation_of_alpha`, `thm_limitation_of_alpha_ae`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Block lengths, step heights, and barrier levels -/

section BlockDefinitions

private def blockLen (k : ℕ) : ℕ := k ^ 2

private def blockStep (k : ℕ) : ℕ := 4 * k * (Nat.log 2 k + 1)

private def blockLvl (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, blockStep i

private lemma blockLvl_succ (k : ℕ) : blockLvl (k + 1) = blockLvl k + blockStep k :=
  Finset.sum_range_succ blockStep k

private lemma blockLvl_mono : Monotone blockLvl :=
  monotone_nat_of_le_succ fun k ↦ by rw [blockLvl_succ]; exact Nat.le_add_right _ _

private lemma blockStep_ge_four {k : ℕ} (hk : 1 ≤ k) : 4 ≤ blockStep k := by
  dsimp [blockStep]
  have h1 : 1 ≤ Nat.log 2 k + 1 := Nat.le_add_left 1 _
  nlinarith

private lemma blockLvl_lt_blockLvl {k M : ℕ} (hk : 1 ≤ k) (hM : k < M) :
    blockLvl k < blockLvl M := by
  have h1 : blockLvl k < blockLvl (k + 1) := by
    rw [blockLvl_succ]
    have h4 := blockStep_ge_four hk
    omega
  exact lt_of_lt_of_le h1 (blockLvl_mono hM)

private lemma four_mul_sub_one_le_blockLvl (k : ℕ) : 4 * (k - 1) ≤ blockLvl k := by
  induction k with
  | zero => simp [blockLvl]
  | succ k ih =>
    rw [blockLvl_succ]
    cases k with
    | zero => simp
    | succ m =>
      have h4 := blockStep_ge_four (k := m + 1) (by omega)
      omega

private lemma tendsto_blockLvl_atTop : Tendsto blockLvl atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b + 1, fun k hk ↦ ?_⟩
  have h4 := four_mul_sub_one_le_blockLvl k
  omega

private lemma blockLvl_le (k : ℕ) : blockLvl k ≤ 4 * k ^ 2 * (Nat.log 2 k + 1) := by
  dsimp [blockLvl]
  calc
    ∑ i ∈ Finset.range k, blockStep i
      ≤ ∑ _i ∈ Finset.range k, blockStep k := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := (Finset.mem_range.mp hi).le
        have hlog : Nat.log 2 i ≤ Nat.log 2 k := Nat.log_mono_right hik
        dsimp [blockStep]
        gcongr
    _ = k * blockStep k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = 4 * k ^ 2 * (Nat.log 2 k + 1) := by dsimp [blockStep]; ring

private lemma blockLvl_pos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ blockLvl k := by
  have h4 := four_mul_sub_one_le_blockLvl k
  omega

end BlockDefinitions

/-! ### Sub-Gaussian running-maximum tail bound under `canonLaw` -/

section RunningMaxTail

private lemma canonLaw_eq :
    canonLaw = markovChainLaw (Measure.dirac 0) (integerWalk fairProb) := rfl

private lemma canonLaw_ge_eq_half_pow_mul_card (H L : ℕ) :
    canonLaw.real {w | (H : ℤ) ≤ w L} =
      (1 / 2 : ℝ) ^ L * (#{ε : Fin L → Bool | (H : ℤ) ≤ binaryWalkPos 0 ε L} : ℝ) := by
  classical
  have hset : {w : ℕ → ℤ | (H : ℤ) ≤ w L} =
      {w | (H : ℤ) ≤ (fun i : Fin (L + 1) ↦ w i.1) (Fin.last L)} := rfl
  have hev := markovChainLaw_integerWalk_prefix_event fairProb 0 L
    (fun v : Fin (L + 1) → ℤ ↦ (H : ℤ) ≤ v (Fin.last L))
  have hm : canonLaw {w | (H : ℤ) ≤ w L} =
      (#{ε : Fin L → Bool | (H : ℤ) ≤ binaryWalkPos 0 ε L} : ℕ) •
        ENNReal.ofReal ((1 / 2 : ℝ) ^ L) := by
    rw [canonLaw_eq, hset, hev]
    have hfilt : (Finset.univ.filter fun ε : Fin L → Bool ↦
          (H : ℤ) ≤ binaryWalkPos 0 ε (Fin.last L).1) =
        Finset.univ.filter fun ε : Fin L → Bool ↦ (H : ℤ) ≤ binaryWalkPos 0 ε L := by
      ext ε; simp [Fin.val_last]
    rw [hfilt, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hle : #{j : Fin L | ε j = true} ≤ L := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun j ↦ ε j = true)
    rw [coe_fairProb, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]
  rw [measureReal_def, hm, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

private lemma sum_exp_binaryWalkPos (t : ℝ) (L : ℕ) :
    (∑ ε : Fin L → Bool, Real.exp (t * (binaryWalkPos 0 ε L : ℝ))) = (2 * Real.cosh t) ^ L := by
  have hexp_eq : ∀ ε : Fin L → Bool,
      Real.exp (t * (binaryWalkPos 0 ε L : ℝ)) =
        ∏ j : Fin L, Real.exp (t * (binaryStep (ε j) : ℝ)) := fun ε ↦ by
    have hsum : binaryWalkPos 0 ε L = ∑ j : Fin L, binaryStep (ε j) := by
      rw [binaryWalkPos_def, zero_add]
      congr 1
      ext j
      simp
    rw [hsum, Int.cast_sum, Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp_eq]
  rw [← Fintype.prod_sum fun (_ : Fin L) (b : Bool) ↦ Real.exp (t * (binaryStep b : ℝ))]
  have hfactor : (∑ b : Bool, Real.exp (t * (binaryStep b : ℝ))) = 2 * Real.cosh t := by
    rw [Fintype.sum_bool, binaryStep_true, binaryStep_false, Real.cosh_eq]
    push_cast
    rw [mul_neg, mul_one]
    ring
  simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma canonLaw_exists_ge_le_two_exp (H L : ℕ) (hL : 1 ≤ L) :
    canonLaw.real {w | ∃ t ≤ L, (H : ℤ) ≤ w t} ≤
      2 * Real.exp (-((H : ℝ) ^ 2) / (2 * (L : ℝ))) := by
  have hexists := TauCeti.Probability.integerWalk_markovChainLaw_real_exists_ge
    coe_fairProb (Int.natCast_nonneg H) L
  have hlt_le : canonLaw.real {w : ℕ → ℤ | (H : ℤ) < w L} ≤
      canonLaw.real {w : ℕ → ℤ | (H : ℤ) ≤ w L} :=
    measureReal_mono (fun _ (hw : (H : ℤ) < _) ↦ hw.le) (measure_ne_top _ _)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  set t : ℝ := (H : ℝ) / (L : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hchernoff :
      canonLaw.real {w | (H : ℤ) ≤ w L} * Real.exp (t * (H : ℝ)) ≤
        Real.exp ((L : ℝ) * (t ^ 2 / 2)) := by
    rw [canonLaw_ge_eq_half_pow_mul_card, mul_assoc]
    set S : Finset (Fin L → Bool) :=
      Finset.univ.filter fun ε : Fin L → Bool ↦ (H : ℤ) ≤ binaryWalkPos 0 ε L
    have hcard_le : (S.card : ℝ) * Real.exp (t * (H : ℝ)) ≤
        ∑ ε : Fin L → Bool, Real.exp (t * (binaryWalkPos 0 ε L : ℝ)) := by
      calc
        (S.card : ℝ) * Real.exp (t * (H : ℝ))
          = ∑ _ε ∈ S, Real.exp (t * (H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ε ∈ S, Real.exp (t * (binaryWalkPos 0 ε L : ℝ)) := by
            refine Finset.sum_le_sum fun ε hε ↦ Real.exp_le_exp.mpr ?_
            have hH : (H : ℝ) ≤ (binaryWalkPos 0 ε L : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hε).2
            exact mul_le_mul_of_nonneg_left hH ht_nonneg
        _ ≤ ∑ ε : Fin L → Bool, Real.exp (t * (binaryWalkPos 0 ε L : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun ε ↦ (Real.exp_pos _).le
    have hhalf_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
    calc
      (1 / 2 : ℝ) ^ L * ((S.card : ℝ) * Real.exp (t * (H : ℝ)))
        ≤ (1 / 2 : ℝ) ^ L * ∑ ε : Fin L → Bool, Real.exp (t * (binaryWalkPos 0 ε L : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_le hhalf_pos
      _ = (1 / 2 : ℝ) ^ L * (2 * Real.cosh t) ^ L := by rw [sum_exp_binaryWalkPos]
      _ = (Real.cosh t) ^ L := by rw [← mul_pow]; congr 1; ring
      _ ≤ (Real.exp (t ^ 2 / 2)) ^ L :=
          pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) L
      _ = Real.exp ((L : ℝ) * (t ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
  have hsingle : canonLaw.real {w | (H : ℤ) ≤ w L} ≤
      Real.exp (-((H : ℝ) ^ 2) / (2 * (L : ℝ))) := by
    have hdiv := (le_div_iff₀ (Real.exp_pos (t * (H : ℝ)))).mpr hchernoff
    rw [← Real.exp_sub] at hdiv
    refine hdiv.trans_eq ?_
    congr 1
    dsimp [t]
    field_simp [hL_pos.ne']
    ring
  change canonLaw.real {w | ∃ t ≤ L, (H : ℤ) ≤ w t} ≤ _
  rw [← canonLaw_eq] at hexists
  linarith

end RunningMaxTail

/-! ### Block edge counts, stopping-time measurability, and strong Markov independence -/

section BlockIndependence

private noncomputable def hitLvl (k : ℕ) : (ℕ → ℤ) → WithTop ℕ :=
  hitTime (blockLvl k : ℤ)

private noncomputable def shiftHitLvl (k : ℕ) : (ℕ → ℤ) → (ℕ → ℤ) :=
  stoppedValue (fun m ↦ (shift ℤ)^[m]) (hitLvl k)

private lemma shift_iterate_apply (m n : ℕ) (w : ℕ → ℤ) :
    ((shift ℤ)^[m] w) n = w (n + m) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shift, Nat.add_assoc]

private lemma shiftHitLvl_apply {k : ℕ} {w : ℕ → ℤ} (hne : hitLvl k w ≠ ⊤) (n : ℕ) :
    shiftHitLvl k w n = w ((hitLvl k w).untopD 0 + n) := by
  simp only [shiftHitLvl, stoppedValue]
  rw [shift_iterate_apply, Nat.add_comm, untopD_eq_untopA_of_ne_top hne]

private noncomputable def blockCount (k : ℕ) (w : ℕ → ℤ) : ℕ :=
  #{z ∈ posRarelyVisitedEdges coordWalk ((hitLvl k w).untopD 0 + blockLen k) w |
    (blockLvl k : ℤ) ≤ z}

private lemma blockCount_le_posRarelyVisitedEdgeCount (k : ℕ) (w : ℕ → ℤ) :
    blockCount k w ≤ posRarelyVisitedEdgeCount coordWalk ((hitLvl k w).untopD 0 + blockLen k) w :=
  Finset.card_filter_le _ _

private lemma edgeLocalTime_eq_zero_of_lt_hitLvl {k : ℕ} {w : ℕ → ℤ} (hne : hitLvl k w ≠ ⊤)
    (hw : IsUnitStepUpTo ((hitLvl k w).untopD 0 + blockLen k) w)
    {z : ℤ} (hz : (blockLvl k : ℤ) ≤ z) :
    edgeLocalTime coordWalk z ((hitLvl k w).untopD 0) w = 0 := by
  set t₀ := (hitLvl k w).untopD 0
  have hwt₀ : w t₀ = (blockLvl k : ℤ) := hitTime_untopD_eq hne
  rw [edgeLocalTime_eq_card_range, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hj_range, hcross⟩
  have hjt₀ : j < t₀ := Finset.mem_range.mp hj_range
  have hlt1 : w j < (blockLvl k : ℤ) := by
    have hlt_hit : (j : WithTop ℕ) < hitTime (blockLvl k : ℤ) w := by
      rw [← coe_untopD_hitTime hne]; exact WithTop.coe_lt_coe.mpr hjt₀
    exact lt_of_lt_hitTime_of_isUnitStepUpTo ⟨hw.1, fun m hm ↦ hw.2 m (by omega)⟩
      (Nat.cast_nonneg _) hlt_hit
  have hle2 : w (j + 1) ≤ (blockLvl k : ℤ) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hjt₀) with hlt2 | heq2
    · have hlt_hit : ((j + 1 : ℕ) : WithTop ℕ) < hitTime (blockLvl k : ℤ) w := by
        rw [← coe_untopD_hitTime hne]; exact WithTop.coe_lt_coe.mpr hlt2
      exact (lt_of_lt_hitTime_of_isUnitStepUpTo ⟨hw.1, fun m hm ↦ hw.2 m (by omega)⟩
        (Nat.cast_nonneg _) hlt_hit).le
    · rw [← Nat.succ_eq_add_one, heq2, hwt₀]
  simp only [coordWalk_apply] at hcross
  omega

private lemma edgeLocalTime_add_split {Ω : Type*} (S : ℕ → Ω → ℤ) (x : ℤ) (a b : ℕ) (ω : Ω) :
    edgeLocalTime S x (a + b) ω =
      edgeLocalTime S x a ω + edgeLocalTime (fun m ω' ↦ S (a + m) ω') x b ω := by
  induction b with
  | zero => simp [edgeLocalTime_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, edgeLocalTime_succ, ih, edgeLocalTime_succ]
    simp only [Nat.add_assoc]

private lemma blockCount_eq_posRarelyVisitedEdgeCount_shift {k : ℕ} {w : ℕ → ℤ}
    (hne : hitLvl k w ≠ ⊤) (hw : IsUnitStepUpTo ((hitLvl k w).untopD 0 + blockLen k) w) :
    blockCount k w =
      posRarelyVisitedEdgeCount (fun m u ↦ u m - u 0) (blockLen k) (shiftHitLvl k w) := by
  set t₀ := (hitLvl k w).untopD 0
  have hwt₀ : w t₀ = (blockLvl k : ℤ) := hitTime_untopD_eq hne
  have h0 : shiftHitLvl k w 0 = (blockLvl k : ℤ) := by
    rw [shiftHitLvl_apply hne, Nat.add_zero]; exact hwt₀
  rw [blockCount, posRarelyVisitedEdgeCount_def]
  refine Finset.card_bij (fun z _ ↦ z - (blockLvl k : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_pos, hzk⟩
    rcases (mem_posRarelyVisitedEdges coordWalk z (t₀ + blockLen k) w).mp hz_pos with ⟨_, hlt⟩
    rw [edgeLocalTime_add_split, edgeLocalTime_eq_zero_of_lt_hitLvl hne hw hzk, zero_add] at hlt
    rw [mem_posRarelyVisitedEdges]
    refine ⟨by omega, ?_⟩
    have heq :
        edgeLocalTime (fun m u ↦ u m - u 0) (z - (blockLvl k : ℤ)) (blockLen k)
            (shiftHitLvl k w) =
          edgeLocalTime coordWalk (z - (blockLvl k : ℤ)) (blockLen k)
            (fun m ↦ shiftHitLvl k w m + -(blockLvl k : ℤ)) := by
      refine edgeLocalTime_congr (fun m _ ↦ ?_) _
      simp only [coordWalk_apply, h0]; ring
    have hshift_const :
        edgeLocalTime coordWalk (z - (blockLvl k : ℤ)) (blockLen k)
            (fun m ↦ shiftHitLvl k w m + -(blockLvl k : ℤ)) =
          edgeLocalTime coordWalk z (blockLen k) (shiftHitLvl k w) := by
      have h0' :
          edgeLocalTime (fun m (_ : Unit) ↦ shiftHitLvl k w m + -(blockLvl k : ℤ))
              (z - (blockLvl k : ℤ)) (blockLen k) () =
            edgeLocalTime (fun m (_ : Unit) ↦ shiftHitLvl k w m) z (blockLen k) () := by
        have h1 := edgeLocalTime_add_const (S := fun m (_ : Unit) ↦ shiftHitLvl k w m)
          (c := -(blockLvl k : ℤ)) (y := z - (blockLvl k : ℤ)) (n := blockLen k) (ω := ())
        rw [sub_neg_eq_add, sub_add_cancel] at h1
        exact h1
      exact (edgeLocalTime_congr (fun _ _ ↦ rfl) _).trans
        (h0'.trans (edgeLocalTime_congr (fun _ _ ↦ rfl) _))
    rw [heq, hshift_const]
    exact (edgeLocalTime_congr
      (fun m _ ↦ by simp only [coordWalk_apply]; exact shiftHitLvl_apply hne m) z).trans hlt
  · intro y hy
    rcases (mem_posRarelyVisitedEdges (fun m (u : ℕ → ℤ) ↦ u m - u 0) y (blockLen k)
      (shiftHitLvl k w)).mp hy with ⟨hy0, hlt⟩
    refine ⟨y + (blockLvl k : ℤ), Finset.mem_filter.mpr ⟨?_, by omega⟩, by ring⟩
    rw [mem_posRarelyVisitedEdges, edgeLocalTime_add_split,
      edgeLocalTime_eq_zero_of_lt_hitLvl hne hw (by omega), zero_add]
    refine ⟨by omega, ?_⟩
    have heq :
        edgeLocalTime (fun m u ↦ u m - u 0) y (blockLen k) (shiftHitLvl k w) =
          edgeLocalTime coordWalk y (blockLen k)
            (fun m ↦ shiftHitLvl k w m + -(blockLvl k : ℤ)) := by
      refine edgeLocalTime_congr (fun m _ ↦ ?_) _
      simp only [coordWalk_apply, h0]; ring
    have hshift_const :
        edgeLocalTime coordWalk y (blockLen k) (fun m ↦ shiftHitLvl k w m + -(blockLvl k : ℤ)) =
          edgeLocalTime coordWalk (y + (blockLvl k : ℤ)) (blockLen k) (shiftHitLvl k w) := by
      have h0' :
          edgeLocalTime (fun m (_ : Unit) ↦ shiftHitLvl k w m + -(blockLvl k : ℤ)) y
              (blockLen k) () =
            edgeLocalTime (fun m (_ : Unit) ↦ shiftHitLvl k w m) (y + (blockLvl k : ℤ))
              (blockLen k) () := by
        have h1 := edgeLocalTime_add_const (S := fun m (_ : Unit) ↦ shiftHitLvl k w m)
          (c := -(blockLvl k : ℤ)) (y := y) (n := blockLen k) (ω := ())
        rw [sub_neg_eq_add] at h1
        exact h1
      exact (edgeLocalTime_congr (fun _ _ ↦ rfl) _).trans
        (h0'.trans (edgeLocalTime_congr (fun _ _ ↦ rfl) _))
    rw [heq, hshift_const] at hlt
    exact (edgeLocalTime_congr
      (fun m _ ↦ by simp only [coordWalk_apply]; exact (shiftHitLvl_apply hne m).symm) _).trans hlt

private def blockEvent (b : ℕ → ℝ) (k : ℕ) : Set (ℕ → ℤ) :=
  {w | hitLvl k w ≠ ⊤ ∧ IsUnitStepUpTo ((hitLvl k w).untopD 0 + blockLen k) w ∧
    (∀ t ≤ blockLen k, w ((hitLvl k w).untopD 0 + t) < (blockLvl (k + 1) : ℤ)) ∧
    b k < (blockCount k w : ℝ)}

private lemma hitLvl_add_lt_hitLvl_of_mem_blockEvent {k M : ℕ} (hk : 1 ≤ k) (hM : k < M)
    {w : ℕ → ℤ} (hne : hitLvl k w ≠ ⊤)
    (hw : IsUnitStepUpTo ((hitLvl k w).untopD 0 + blockLen k) w)
    (hstay : ∀ t ≤ blockLen k, w ((hitLvl k w).untopD 0 + t) < (blockLvl (k + 1) : ℤ)) :
    (((hitLvl k w).untopD 0 + blockLen k : ℕ) : WithTop ℕ) < hitLvl M w := by
  set t₀ := (hitLvl k w).untopD 0
  have hlt_all : ∀ s ≤ t₀ + blockLen k, w s < (blockLvl M : ℤ) := by
    intro s hs
    rcases lt_or_ge s t₀ with hst₀ | ht₀s
    · have hlt_hit : (s : WithTop ℕ) < hitTime (blockLvl k : ℤ) w := by
        rw [← coe_untopD_hitTime hne]
        exact WithTop.coe_lt_coe.mpr hst₀
      have hws : w s < (blockLvl k : ℤ) :=
        lt_of_lt_hitTime_of_isUnitStepUpTo ⟨hw.1, fun m hm ↦ hw.2 m (by omega)⟩
          (Nat.cast_nonneg _) hlt_hit
      have hlvl : blockLvl k < blockLvl M := blockLvl_lt_blockLvl hk hM
      omega
    · have hsub : t₀ + (s - t₀) = s := Nat.add_sub_of_le ht₀s
      have hws := hstay (s - t₀) (by omega)
      rw [hsub] at hws
      have hlvl : blockLvl (k + 1) ≤ blockLvl M := blockLvl_mono hM
      omega
  by_contra hle
  push Not at hle
  have hle' : MeasureTheory.hittingAfter (fun k (u : ℕ → ℤ) ↦ u k) {(blockLvl M : ℤ)} 0 w ≤
      (((hitLvl k w).untopD 0 + blockLen k : ℕ) : WithTop ℕ) := hle
  rcases MeasureTheory.hittingAfter_le_iff.mp hle' with ⟨s, hs, hws⟩
  have hws' : w s = (blockLvl M : ℤ) := hws
  exact (hlt_all s hs.2).ne hws'

private lemma isUnitStepUpTo_iff (N : ℕ) (w : ℕ → ℤ) :
    IsUnitStepUpTo N w ↔ w 0 = 0 ∧ ∀ m < N, w (m + 1) - w m = 1 ∨ w (m + 1) - w m = -1 :=
  Iff.rfl

private lemma measurableSet_isUnitStepUpTo (N : ℕ) :
    MeasurableSet {w : ℕ → ℤ | IsUnitStepUpTo N w} := by
  have heq : {w : ℕ → ℤ | IsUnitStepUpTo N w} =
      {w | w 0 = 0} ∩ ⋂ m ∈ Finset.range N,
        ({w | w (m + 1) - w m = 1} ∪ {w | w (m + 1) - w m = -1}) := by
    ext w; simp [isUnitStepUpTo_iff]
  rw [heq]
  refine (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter ?_
  refine Finset.measurableSet_biInter _ fun m _ ↦ ?_
  exact (measurableSet_eq_fun ((measurable_pi_apply (m + 1)).sub (measurable_pi_apply m))
    measurable_const).union
    (measurableSet_eq_fun ((measurable_pi_apply (m + 1)).sub (measurable_pi_apply m))
      measurable_const)

private lemma measurableSet_blockMax_fixed_lt (k t₀ : ℕ) :
    MeasurableSet {w : ℕ → ℤ | ∀ t ≤ blockLen k, w (t₀ + t) < (blockLvl (k + 1) : ℤ)} := by
  have heq : {w : ℕ → ℤ | ∀ t ≤ blockLen k, w (t₀ + t) < (blockLvl (k + 1) : ℤ)} =
      ⋂ t ∈ Finset.Iic (blockLen k), {w : ℕ → ℤ | w (t₀ + t) < (blockLvl (k + 1) : ℤ)} := by
    ext w; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun t _ ↦
    measurableSet_lt (measurable_pi_apply (t₀ + t)) measurable_const

private lemma measurableSet_blockCount_fixed_gt (c : ℝ) (k t₀ : ℕ) :
    MeasurableSet {w : ℕ → ℤ |
      c < (#{z ∈ posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w |
        (blockLvl k : ℤ) ≤ z} : ℝ)} := by
  let N := t₀ + blockLen k
  let trunc : (ℕ → ℤ) → (Fin (N + 1) → ℤ) := fun w i ↦ w i.1
  let ext : (Fin (N + 1) → ℤ) → (ℕ → ℤ) :=
    fun x m ↦ if hm : m ≤ N then x ⟨m, Nat.lt_succ_of_le hm⟩ else 0
  have heq : {w : ℕ → ℤ |
      c < (#{z ∈ posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w |
        (blockLvl k : ℤ) ≤ z} : ℝ)} =
      trunc ⁻¹' (ext ⁻¹' {w : ℕ → ℤ |
        c < (#{z ∈ posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w |
          (blockLvl k : ℤ) ≤ z} : ℝ)}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hcongr : posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w =
        posRarelyVisitedEdges coordWalk (t₀ + blockLen k) (ext (trunc w)) := by
      ext z
      simp only [mem_posRarelyVisitedEdges]
      refine and_congr Iff.rfl (eq_iff_iff.mp (congrArg (· = 1) ?_))
      exact edgeLocalTime_congr (S₁ := coordWalk) (S₂ := coordWalk)
        (fun m hm ↦ by simp [ext, trunc, N, hm]) z
    rw [hcongr]
  rw [heq]
  exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) MeasurableSet.of_discrete

private lemma measurableSet_blockEvent (b : ℕ → ℝ) (k : ℕ) : MeasurableSet (blockEvent b k) := by
  have heq : blockEvent b k = ⋃ t₀ : ℕ,
      {w | hitLvl k w = (t₀ : WithTop ℕ)} ∩
      {w | IsUnitStepUpTo (t₀ + blockLen k) w} ∩
      {w | ∀ t ≤ blockLen k, w (t₀ + t) < (blockLvl (k + 1) : ℤ)} ∩
      {w | b k < (#{z ∈ posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w |
        (blockLvl k : ℤ) ≤ z} : ℝ)} := by
    ext w
    simp only [blockEvent, blockCount, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hne, hu, hstay, hb⟩
      exact ⟨(hitLvl k w).untopD 0, ⟨⟨(coe_untopD_hitTime hne).symm, hu⟩, hstay⟩, hb⟩
    · rintro ⟨t₀, ⟨⟨ht₀, hu⟩, hstay⟩, hb⟩
      have hne : hitLvl k w ≠ ⊤ := by simp [ht₀]
      have huntop : (hitLvl k w).untopD 0 = t₀ := by rw [ht₀]; rfl
      refine ⟨hne, ?_, ?_, ?_⟩
      · rw [huntop]; exact hu
      · rw [huntop]; exact hstay
      · rw [huntop]; exact hb
  rw [heq]
  refine MeasurableSet.iUnion fun t₀ ↦ ?_
  exact ((((measurable_hitTime (blockLvl k : ℤ)) (measurableSet_singleton _)).inter
    (measurableSet_isUnitStepUpTo (t₀ + blockLen k))).inter
    (measurableSet_blockMax_fixed_lt k t₀)).inter
    (measurableSet_blockCount_fixed_gt (b k) k t₀)

private lemma measurableSet_piLE_of_prefix {n N : ℕ} (hNn : N ≤ n) {S : Set (ℕ → ℤ)}
    (hpref : ∀ u v : ℕ → ℤ, (∀ i ≤ N, u i = v i) → (u ∈ S ↔ v ∈ S)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n] S := by
  rw [Filtration.piLE_eq_comap_prefix n]
  let trunc : (ℕ → ℤ) → (Fin (n + 1) → ℤ) := fun w i ↦ w i.1
  let ext : (Fin (n + 1) → ℤ) → (ℕ → ℤ) :=
    fun x m ↦ if hm : m ≤ n then x ⟨m, Nat.lt_succ_of_le hm⟩ else 0
  have heq : S = trunc ⁻¹' (ext ⁻¹' S) := by
    ext w
    simp only [Set.mem_preimage]
    refine hpref w (ext (trunc w)) fun i hi ↦ ?_
    have hin : i ≤ n := hi.trans hNn
    simp [ext, trunc, hin]
  rw [heq]
  exact ⟨ext ⁻¹' S, MeasurableSet.of_discrete, rfl⟩

private lemma measurableSet_blockEvent_in_stopping (b : ℕ → ℝ) {k M : ℕ} (hk : 1 ≤ k) (hM : k < M) :
    MeasurableSet[(isStoppingTime_hitTime (blockLvl M : ℤ)).measurableSpace] (blockEvent b k) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · have hle : MeasurableSpace.pi ≤ (⨆ t, Filtration.piLE (X := fun _ : ℕ ↦ ℤ) t) := by
      refine iSup_le fun t s hs ↦ ?_
      rcases hs with ⟨E, hE, rfl⟩
      exact le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) t _
        ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℤ) t) hE)
    exact hle _ (measurableSet_blockEvent b k)
  let τM := hitLvl M
  have hτM_stop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) τM :=
    isStoppingTime_hitTime (blockLvl M : ℤ)
  have heq : blockEvent b k ∩ {w | τM w ≤ (n : WithTop ℕ)} =
      (⋃ t₀ ∈ Finset.Iic n, ⋃ (_ : t₀ + blockLen k < n),
        {w | hitLvl k w = (t₀ : WithTop ℕ)} ∩
        {w | IsUnitStepUpTo (t₀ + blockLen k) w} ∩
        {w | ∀ t ≤ blockLen k, w (t₀ + t) < (blockLvl (k + 1) : ℤ)} ∩
        {w | b k < (#{z ∈ posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w |
          (blockLvl k : ℤ) ≤ z} : ℝ)}) ∩
      {w | τM w ≤ (n : WithTop ℕ)} := by
    ext w
    simp only [blockEvent, blockCount, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_Iic, exists_prop]
    refine and_congr_left fun hτM_le ↦ ?_
    constructor
    · rintro ⟨hne, hu, hstay, hb⟩
      set t₀ := (hitLvl k w).untopD 0
      have hlt_τM : ((t₀ + blockLen k : ℕ) : WithTop ℕ) < τM w :=
        hitLvl_add_lt_hitLvl_of_mem_blockEvent hk hM hne hu hstay
      have ht₀k_lt : t₀ + blockLen k < n := WithTop.coe_lt_coe.mp (hlt_τM.trans_le hτM_le)
      exact ⟨t₀, by omega, ht₀k_lt, ⟨⟨(coe_untopD_hitTime hne).symm, hu⟩, hstay⟩, hb⟩
    · rintro ⟨t₀, _, _, ⟨⟨ht₀, hu⟩, hstay⟩, hb⟩
      have hne : hitLvl k w ≠ ⊤ := by simp [ht₀]
      have huntop : (hitLvl k w).untopD 0 = t₀ := by rw [ht₀]; rfl
      refine ⟨hne, ?_, ?_, ?_⟩
      · rw [huntop]; exact hu
      · rw [huntop]; exact hstay
      · rw [huntop]; exact hb
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n]
    (blockEvent b k ∩ {w | τM w ≤ (n : WithTop ℕ)})
  rw [heq]
  refine MeasurableSet.inter ?_ (hτM_stop n)
  refine Finset.measurableSet_biUnion _ fun t₀ ht₀ ↦ MeasurableSet.iUnion fun ht₀k ↦ ?_
  have ht₀_le : t₀ ≤ n := Finset.mem_Iic.mp ht₀
  have h1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n]
      {w | hitLvl k w = (t₀ : WithTop ℕ)} :=
    (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)).mono ht₀_le _
      ((isStoppingTime_hitTime (blockLvl k : ℤ)).measurableSet_eq t₀)
  have h2 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n]
      {w | IsUnitStepUpTo (t₀ + blockLen k) w} := by
    refine measurableSet_piLE_of_prefix (N := t₀ + blockLen k) (by omega) ?_
    intro u v huv
    simp only [Set.mem_ofPred_eq, isUnitStepUpTo_iff]
    refine and_congr (by rw [huv 0 (Nat.zero_le _)]) (forall₂_congr fun m hm ↦ ?_)
    rw [huv (m + 1) (Nat.succ_le_of_lt hm), huv m (Nat.le_of_lt hm)]
  have hstay_meas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n]
      {w | ∀ t ≤ blockLen k, w (t₀ + t) < (blockLvl (k + 1) : ℤ)} := by
    refine measurableSet_piLE_of_prefix (N := t₀ + blockLen k) (by omega) ?_
    intro u v huv
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun t ht ↦ ?_
    rw [huv (t₀ + t) (Nat.add_le_add_left ht t₀)]
  have h3 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n]
      {w | b k < (#{z ∈ posRarelyVisitedEdges coordWalk (t₀ + blockLen k) w |
        (blockLvl k : ℤ) ≤ z} : ℝ)} := by
    refine measurableSet_piLE_of_prefix (N := t₀ + blockLen k) (by omega) ?_
    intro u v huv
    simp only [Set.mem_ofPred_eq]
    have hcongr : posRarelyVisitedEdges coordWalk (t₀ + blockLen k) u =
        posRarelyVisitedEdges coordWalk (t₀ + blockLen k) v := by
      ext z
      simp only [mem_posRarelyVisitedEdges]
      rw [edgeLocalTime_congr (S₁ := coordWalk) (S₂ := coordWalk) huv z]
    rw [hcongr]
  exact ((h1.inter h2).inter hstay_meas).inter h3

private def shiftedBlockTarget (c : ℝ) (k : ℕ) : Set (ℕ → ℤ) :=
  {u | (∀ m < blockLen k, u (m + 1) - u m = 1 ∨ u (m + 1) - u m = -1) ∧
    (∀ t ≤ blockLen k, u t - u 0 < (blockStep k : ℤ)) ∧
    c < (posRarelyVisitedEdgeCount (fun m v ↦ v m - v 0) (blockLen k) u : ℝ)}

private lemma measurableSet_shiftedBlockTarget (c : ℝ) (k : ℕ) :
    MeasurableSet (shiftedBlockTarget c k) := by
  have h1 : MeasurableSet
      {u : ℕ → ℤ | ∀ m < blockLen k, u (m + 1) - u m = 1 ∨ u (m + 1) - u m = -1} := by
    have heq :
        {u : ℕ → ℤ | ∀ m < blockLen k, u (m + 1) - u m = 1 ∨ u (m + 1) - u m = -1} =
          ⋂ m ∈ Finset.range (blockLen k),
            ({u | u (m + 1) - u m = 1} ∪ {u | u (m + 1) - u m = -1}) := by
      ext u; simp
    rw [heq]
    refine Finset.measurableSet_biInter _ fun m _ ↦ ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply (m + 1)).sub (measurable_pi_apply m))
      measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply (m + 1)).sub (measurable_pi_apply m))
        measurable_const)
  have hstay : MeasurableSet
      {u : ℕ → ℤ | ∀ t ≤ blockLen k, u t - u 0 < (blockStep k : ℤ)} := by
    have heq : {u : ℕ → ℤ | ∀ t ≤ blockLen k, u t - u 0 < (blockStep k : ℤ)} =
        ⋂ t ∈ Finset.Iic (blockLen k), {u | u t - u 0 < (blockStep k : ℤ)} := by
      ext u; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      measurableSet_lt ((measurable_pi_apply t).sub (measurable_pi_apply 0)) measurable_const
  have h2 : MeasurableSet
      {u : ℕ → ℤ | c < (posRarelyVisitedEdgeCount (fun m v ↦ v m - v 0) (blockLen k) u : ℝ)} := by
    refine measurableSet_lt measurable_const (Measurable.of_discrete.comp ?_)
    exact measurable_posRarelyVisitedEdgeCount
      (fun m ↦ (measurable_pi_apply m).sub (measurable_pi_apply 0)) (blockLen k)
  exact h1.inter (hstay.inter h2)

private lemma ae_blockEvent_iff_preimage_shiftedBlockTarget (b : ℕ → ℝ) (k : ℕ) :
    ∀ᵐ w ∂canonLaw, w ∈ blockEvent b k ↔ shiftHitLvl k w ∈ shiftedBlockTarget (b k) k := by
  let _ : IsSimpleSymmRandomWalk canonLaw coordWalk := instIsSimpleSymmRandomWalkAt_markovChainLaw 0
  have hae_unit : ∀ᵐ w ∂canonLaw, IsUnitStepPath w :=
    ae_unit_steps (P := canonLaw) (S := coordWalk) (x := 0)
  have hae_hit : ∀ᵐ w ∂canonLaw, hitLvl k w ≠ ⊤ := ae_hitTime_nat_ne_top (blockLvl k)
  filter_upwards [hae_unit, hae_hit] with w hw_unit hw_hit
  have hw_upTo : IsUnitStepUpTo ((hitLvl k w).untopD 0 + blockLen k) w := hw_unit.to_upTo _
  have hshift_steps : ∀ m < blockLen k,
      shiftHitLvl k w (m + 1) - shiftHitLvl k w m = 1 ∨
        shiftHitLvl k w (m + 1) - shiftHitLvl k w m = -1 := fun m _ ↦ by
    rw [shiftHitLvl_apply hw_hit, shiftHitLvl_apply hw_hit, ← Nat.add_assoc]
    exact hw_unit.2 _
  have h0 : shiftHitLvl k w 0 = (blockLvl k : ℤ) := by
    rw [shiftHitLvl_apply hw_hit, Nat.add_zero]
    exact hitTime_untopD_eq hw_hit
  have hstay_iff : (∀ t ≤ blockLen k, w ((hitLvl k w).untopD 0 + t) < (blockLvl (k + 1) : ℤ)) ↔
      (∀ t ≤ blockLen k, shiftHitLvl k w t - shiftHitLvl k w 0 < (blockStep k : ℤ)) := by
    refine forall₂_congr fun t _ ↦ ?_
    rw [shiftHitLvl_apply hw_hit, h0, blockLvl_succ]
    omega
  simp only [blockEvent, shiftedBlockTarget, Set.mem_ofPred_eq,
    blockCount_eq_posRarelyVisitedEdgeCount_shift hw_hit hw_upTo]
  constructor
  · rintro ⟨_, _, hstay, hb⟩
    exact ⟨hshift_steps, hstay_iff.mp hstay, hb⟩
  · rintro ⟨_, hstay, hb⟩
    exact ⟨hw_hit, hw_upTo, hstay_iff.mpr hstay, hb⟩

private lemma shiftedBlockTarget_measure_eq (c : ℝ) (k : ℕ) :
    markovChainLaw (Measure.dirac (blockLvl k : ℤ)) (integerWalk fairProb)
        (shiftedBlockTarget c k) =
      canonLaw {u | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
        c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
  let y : ℤ := (blockLvl k : ℤ)
  let Py := markovChainLaw (Measure.dirac y) (integerWalk fairProb)
  let _ : IsProbabilityMeasure Py := by unfold Py; infer_instance
  let _ : IsSimpleSymmRandomWalk canonLaw coordWalk := instIsSimpleSymmRandomWalkAt_markovChainLaw 0
  let _ : IsSimpleSymmRandomWalkAt Py coordWalk y := instIsSimpleSymmRandomWalkAt_markovChainLaw y
  let _ : IsSimpleSymmRandomWalk Py (fun m (u : ℕ → ℤ) ↦ u m + -y) := by
    simpa using IsSimpleSymmRandomWalkAt.add_const (P := Py) (S := coordWalk) (x := y) (-y)
  have hae_unit_y : ∀ᵐ u ∂Py, u 0 = y ∧ ∀ m : ℕ, u (m + 1) - u m = 1 ∨ u (m + 1) - u m = -1 :=
    ae_unit_steps (P := Py) (S := coordWalk) (x := y)
  have h1 : Py (shiftedBlockTarget c k) =
      Py {u | (∀ t ≤ blockLen k, u t + -y < (blockStep k : ℤ)) ∧
        c < (posRarelyVisitedEdgeCount (fun m (v : ℕ → ℤ) ↦ v m + -y) (blockLen k) u : ℝ)} := by
    refine measure_congr (hae_unit_y.mono fun u ⟨hu0, hustep⟩ ↦ ?_)
    have hcongr : posRarelyVisitedEdgeCount (fun m (v : ℕ → ℤ) ↦ v m - v 0) (blockLen k) u =
        posRarelyVisitedEdgeCount (fun m (v : ℕ → ℤ) ↦ v m + -y) (blockLen k) u :=
      posRarelyVisitedEdgeCount_congr fun m _ ↦ by rw [hu0, sub_eq_add_neg]
    have hstay_congr : (∀ t ≤ blockLen k, u t - u 0 < (blockStep k : ℤ)) ↔
        (∀ t ≤ blockLen k, u t + -y < (blockStep k : ℤ)) :=
      forall₂_congr fun t _ ↦ by rw [hu0, sub_eq_add_neg]
    simp only [shiftedBlockTarget, Set.mem_ofPred_eq, hcongr, hstay_congr]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun m _ ↦ hustep m, h⟩⟩
  have hmeas_pos : MeasurableSet
      {u : ℕ → ℤ | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
        c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
    have hstay : MeasurableSet {u : ℕ → ℤ | ∀ t ≤ blockLen k, u t < (blockStep k : ℤ)} := by
      have heq : {u : ℕ → ℤ | ∀ t ≤ blockLen k, u t < (blockStep k : ℤ)} =
          ⋂ t ∈ Finset.Iic (blockLen k), {u | u t < (blockStep k : ℤ)} := by
        ext u; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun t _ ↦
        measurableSet_lt (measurable_pi_apply t) measurable_const
    have hcnt : MeasurableSet
        {u : ℕ → ℤ | c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} :=
      measurableSet_lt measurable_const (Measurable.of_discrete.comp
        (measurable_posRarelyVisitedEdgeCount measurable_coordWalk (blockLen k)))
    exact hstay.inter hcnt
  have h2 : Py {u | (∀ t ≤ blockLen k, u t + -y < (blockStep k : ℤ)) ∧
        c < (posRarelyVisitedEdgeCount (fun m (v : ℕ → ℤ) ↦ v m + -y) (blockLen k) u : ℝ)} =
      canonLaw {u | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
        c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
    have hpre1 :
        {u : ℕ → ℤ | (∀ t ≤ blockLen k, u t + -y < (blockStep k : ℤ)) ∧
          c < (posRarelyVisitedEdgeCount (fun m (v : ℕ → ℤ) ↦ v m + -y) (blockLen k) u : ℝ)} =
          (fun u m ↦ u m + -y) ⁻¹'
            {v : ℕ → ℤ | (∀ t ≤ blockLen k, v t < (blockStep k : ℤ)) ∧
              c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) v : ℝ)} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← posRarelyVisitedEdgeCount_eq_coordWalk (S := fun m (v : ℕ → ℤ) ↦ v m + -y)]
    have hpre2 :
        {u : ℕ → ℤ | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
          c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} =
        (fun u m ↦ u m) ⁻¹'
          {v : ℕ → ℤ | (∀ t ≤ blockLen k, v t < (blockStep k : ℤ)) ∧
            c < (posRarelyVisitedEdgeCount coordWalk (blockLen k) v : ℝ)} := rfl
    rw [hpre1, hpre2]
    exact measure_preimage_path_eq (P := Py) (P' := canonLaw)
      (S := fun m u ↦ u m + -y) (S' := coordWalk) (x := 0) hmeas_pos
  exact h1.trans h2

private lemma canonLaw_inter_blockEvent_eq (b : ℕ → ℝ) (k : ℕ) {A : Set (ℕ → ℤ)}
    (hA : MeasurableSet[(isStoppingTime_hitTime (blockLvl k : ℤ)).measurableSpace] A) :
    canonLaw (A ∩ blockEvent b k) =
      canonLaw A * canonLaw {u | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
        b k < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
  let τ := hitLvl k
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) τ :=
    isStoppingTime_hitTime (blockLvl k : ℤ)
  have hfin : ∀ᵐ w ∂canonLaw, τ w ≠ ⊤ := ae_hitTime_nat_ne_top (blockLvl k)
  have hB : MeasurableSet (shiftedBlockTarget (b k) k) := measurableSet_shiftedBlockTarget (b k) k
  have hθ : Measurable (shiftHitLvl k) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hae_eq : A ∩ blockEvent b k =ᵐ[canonLaw]
      A ∩ {w | τ w ≠ ⊤} ∩ shiftHitLvl k ⁻¹' shiftedBlockTarget (b k) k := by
    filter_upwards [hfin, ae_blockEvent_iff_preimage_shiftedBlockTarget b k] with w hw_fin hw_iff
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨hA_w, hB_w⟩ ↦ ⟨⟨hA_w, hw_fin⟩, hw_iff.mp hB_w⟩,
      fun ⟨⟨hA_w, _⟩, hS_w⟩ ↦ ⟨hA_w, hw_iff.mpr hS_w⟩⟩
  have hy : ∀ w ∈ A ∩ {w | τ w ≠ ⊤},
      stoppedValue (fun n (u : ℕ → ℤ) ↦ u n) τ w = (blockLvl k : ℤ) := fun w hw ↦
    MeasureTheory.hittingAfter_mem_set_of_ne_top
      (u := fun m (u : ℕ → ℤ) ↦ u m) (s := {(blockLvl k : ℤ)}) (n := 0)
      (show hittingAfter (fun m (u : ℕ → ℤ) ↦ u m) {(blockLvl k : ℤ)} 0 w ≠ ⊤ from hw.2)
  have hsm := MeasureTheory.Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (Measure.dirac 0) (integerWalk fairProb) hτ hA hy
  have hsm_apply := congrArg (fun μ ↦ μ (shiftedBlockTarget (b k) k)) hsm
  change (Measure.map (shiftHitLvl k) (canonLaw.restrict (A ∩ {x | τ x ≠ ⊤})))
      (shiftedBlockTarget (b k) k) =
    (canonLaw (A ∩ {x | τ x ≠ ⊤}) •
      markovChainLaw (Measure.dirac (blockLvl k : ℤ)) (integerWalk fairProb))
      (shiftedBlockTarget (b k) k) at hsm_apply
  rw [Measure.map_apply hθ hB, Measure.restrict_apply (hB.preimage hθ), smul_apply,
    smul_eq_mul, Set.inter_comm] at hsm_apply
  have hA_fin : canonLaw (A ∩ {w | τ w ≠ ⊤}) = canonLaw A :=
    measure_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr hfin))
  rw [measure_congr hae_eq, hsm_apply, hA_fin, shiftedBlockTarget_measure_eq (b k) k]

private lemma canonLaw_blockEvent_eq (b : ℕ → ℝ) (k : ℕ) :
    canonLaw (blockEvent b k) =
      canonLaw {u | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
        b k < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
  have h := canonLaw_inter_blockEvent_eq b k (A := Set.univ) MeasurableSet.univ
  simpa using h

private lemma iIndepSet_blockEvent (b : ℕ → ℝ) :
    iIndepSet (fun j : ℕ ↦ blockEvent b (j + 2)) canonLaw := by
  rw [iIndepSet_iff_meas_biInter fun j ↦ measurableSet_blockEvent b (j + 2)]
  suffices h : ∀ N : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range N →
      canonLaw (⋂ j ∈ s, blockEvent b (j + 2)) = ∏ j ∈ s, canonLaw (blockEvent b (j + 2)) from
    fun s ↦ h (s.sup id + 1) s fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  intro N
  induction N with
  | zero =>
    intro s hs
    have hs0 : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst hs0; simp
  | succ N ih =>
    intro s hs
    by_cases hN : N ∈ s
    · let s' := s.erase N
      have hs' : s' ⊆ Finset.range N := fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hjN, hjs⟩
        have hlt := Finset.mem_range.mp (hs hjs)
        exact Finset.mem_range.mpr (by omega)
      have hA_meas :
          MeasurableSet[(isStoppingTime_hitTime (blockLvl (N + 2) : ℤ)).measurableSpace]
            (⋂ j ∈ s', blockEvent b (j + 2)) := by
        refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
        have hjN := Finset.mem_range.mp (hs' hj)
        exact measurableSet_blockEvent_in_stopping b (by omega) (by omega)
      have hbiInter : (⋂ j ∈ s, blockEvent b (j + 2)) =
          (⋂ j ∈ s', blockEvent b (j + 2)) ∩ blockEvent b (N + 2) := by
        have hinsert : insert N s' = s := Finset.insert_erase hN
        ext w
        simp only [← hinsert, Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inr hj), h N (Or.inl rfl)⟩,
          fun ⟨h1, h2⟩ j hj ↦ hj.elim (fun hjN ↦ hjN ▸ h2) (h1 j)⟩
      rw [hbiInter, canonLaw_inter_blockEvent_eq b (N + 2) hA_meas,
        ← canonLaw_blockEvent_eq b (N + 2), ih s' hs']
      have hinsert : insert N s' = s := Finset.insert_erase hN
      rw [← hinsert, Finset.prod_insert (Finset.notMem_erase N s), mul_comm]
    · exact ih s fun j hj ↦ Finset.mem_range.mpr (by
        have hlt := Finset.mem_range.mp (hs hj)
        have hne : j ≠ N := fun h ↦ hN (h ▸ hj)
        omega)

end BlockIndependence

/-! ### Step 1 upper bound, Step 2 lower bound, and Theorem 1.3 -/

section LimitationTheorem

private lemma limsup_le_half_add_eps_real_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop ≤ ((1 / 2 + ε : ℝ) : EReal)} = 1 := by
  have hS : ∀ n : ℕ, Measurable (S n) :=
    IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  obtain ⟨N₀, hN₀⟩ := thm_inequality_of_alpha (P := P) (S := S) (a := 1 / 2 + ε / 2) (ε := ε / 2)
    (by positivity) (by positivity)
  let A : ℕ → Set Ω := fun n ↦
    {ω | (1 / 2 + ε) * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_lt measurable_const
      (Measurable.of_discrete.comp (measurable_rarelyVisitedEdgeCount hS n))
  have hA_le : ∀ n ≥ max (N₀ + 1) 2, P.real (A n) ≤ ((n : ℝ) ^ (1 + ε / 2))⁻¹ := by
    intro n hn
    have hn_gt : n > N₀ := by
      have : N₀ + 1 ≤ n := (le_max_left _ _).trans hn
      omega
    have hsub : A n ⊆
        {ω | (1 / 2 + ε / 2) * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ)} := by
      intro ω hω
      change (1 / 2 + ε) * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ) at hω
      change (1 / 2 + ε / 2) * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ)
      have hsq : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
      nlinarith
    have hmon := measureReal_mono hsub (measure_ne_top P _)
    have htail := (hN₀ n hn_gt).2
    have hexp : -2 * (1 / 2 + ε / 2) + ε / 2 = -(1 + ε / 2) := by ring
    rw [hexp, Real.rpow_neg (Nat.cast_nonneg n)] at htail
    exact hmon.trans htail.le
  have hsum : Summable (fun n : ℕ ↦ P.real (A n)) := by
    have hsum_p : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + ε / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    let M := max (N₀ + 1) 2
    have hsum_shift : Summable (fun n : ℕ ↦ (((n + M : ℕ) : ℝ) ^ (1 + ε / 2))⁻¹) :=
      (summable_nat_add_iff M).mpr hsum_p
    rw [← summable_nat_add_iff M]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hA_le (n + M) (Nat.le_add_left M n)) hsum_shift
  have hlim_zero := ProbabilityTheory.measureReal_limsup_eq_zero_of_summable hsum
  have hconst_lim : Filter.limsup (fun _ : ℕ ↦ ((1 / 2 + ε : ℝ) : EReal)) Filter.atTop =
      ((1 / 2 + ε : ℝ) : EReal) :=
    (tendsto_const_nhds (x := ((1 / 2 + ε : ℝ) : EReal))).limsup_eq
  have hsub_compl : (Filter.limsup A Filter.atTop)ᶜ ⊆
      {ω | Filter.limsup
        (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
        Filter.atTop ≤ ((1 / 2 + ε : ℝ) : EReal)} := by
    intro ω hω
    rw [Set.mem_compl_iff, Filter.limsup_eq_iInf_iSup_of_nat] at hω
    have hnot : ¬ (ω ∈ ⨅ n, ⨆ i, ⨆ (_ : i ≥ n), A i) := hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_forall, not_exists, not_lt, A] at hnot
    rcases hnot with ⟨K, hK⟩
    rw [← hconst_lim]
    refine Filter.limsup_le_limsup ?_
      ⟨(⊥ : EReal), fun _ _ ↦ bot_le⟩ ⟨(⊤ : EReal), Filter.Eventually.of_forall fun _ ↦ le_top⟩
    filter_upwards [eventually_ge_atTop (max K 2)] with n hn
    have hn2 : 2 ≤ n := (le_max_right K 2).trans hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsq_pos : 0 < (Real.log n) ^ 2 := sq_pos_of_pos hlog_pos
    have hle_n := hK n ((le_max_left K 2).trans hn)
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hsq_pos).mpr hle_n)
  have hmeas_lim : MeasurableSet (Filter.limsup A Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hA_meas i
  have hge_one : 1 ≤ P.real {ω | Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop ≤ ((1 / 2 + ε : ℝ) : EReal)} := by
    have hc : P.real (Filter.limsup A Filter.atTop)ᶜ = 1 := by
      rw [probReal_compl_eq_one_sub hmeas_lim, hlim_zero, sub_zero]
    calc
      (1 : ℝ) = P.real (Filter.limsup A Filter.atTop)ᶜ := hc.symm
      _ ≤ P.real {ω | Filter.limsup
            (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
            Filter.atTop ≤ ((1 / 2 + ε : ℝ) : EReal)} :=
          measureReal_mono hsub_compl (measure_ne_top P _)
  exact le_antisymm measureReal_le_one hge_one

private lemma limsup_le_half_real_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    P.real {ω | Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop ≤ ((1 / 2 : ℝ) : EReal)} = 1 := by
  have hS : ∀ n : ℕ, Measurable (S n) :=
    IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  let L : Ω → EReal := fun ω ↦ Filter.limsup
    (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
    Filter.atTop
  have hL_meas : Measurable L :=
    measurable_ereal_limsup_rarelyVisitedEdgeCount_div hS (fun n : ℕ ↦ (Real.log n) ^ 2)
  let U : ℕ → Set Ω := fun m ↦ {ω | L ω ≤ ((1 / 2 + 1 / ((m : ℝ) + 1) : ℝ) : EReal)}
  have hU_meas : ∀ m : ℕ, MeasurableSet (U m) := fun m ↦ hL_meas measurableSet_Iic
  have hU_one : ∀ m : ℕ, P (U m) = 1 := fun m ↦ by
    have hr := limsup_le_half_add_eps_real_eq_one (P := P) (S := S) (ε := 1 / ((m : ℝ) + 1))
      (by positivity)
    rw [← ofReal_measureReal (h := measure_ne_top P _), hr, ENNReal.ofReal_one]
  have hiInter_one : P (⋂ m : ℕ, U m) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iInter hU_meas), Set.compl_iInter]
    exact measure_iUnion_null fun m ↦ (prob_compl_eq_zero_iff (hU_meas m)).mpr (hU_one m)
  have hiInter_eq : (⋂ m : ℕ, U m) = {ω | L ω ≤ ((1 / 2 : ℝ) : EReal)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, U]
    refine ⟨fun h ↦ ?_, fun h m ↦ h.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    · have htend : Tendsto (fun m : ℕ ↦ ((1 / 2 + 1 / ((m : ℝ) + 1) : ℝ) : EReal))
          atTop (𝓝 ((1 / 2 : ℝ) : EReal)) := by
        refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ge_of_tendsto' htend h
    · have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [measureReal_def, ← hiInter_eq, hiInter_one, ENNReal.toReal_one]

private lemma blockStep_sq_div_two_blockLen_ge {k : ℕ} (hk : 8 ≤ k) :
    16 * Real.log k ≤ ((blockStep k : ℝ) ^ 2) / (2 * (blockLen k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have heq : ((blockStep k : ℝ) ^ 2) / (2 * (blockLen k : ℝ)) =
      8 * ((Nat.log 2 k : ℝ) + 1) ^ 2 := by
    dsimp [blockStep, blockLen]
    push_cast
    field_simp [hk_pos.ne']
    ring
  have hlog_le : Real.log k ≤ (Nat.log 2 k : ℝ) + 1 := by
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
    have hlog_lt : Real.log k < Real.log ((2 : ℝ) ^ (Nat.log 2 k + 1)) :=
      Real.log_lt_log hk_pos hk_lt
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hnat_nonneg : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by positivity
    have hmul : ((Nat.log 2 k : ℝ) + 1) * Real.log 2 ≤ ((Nat.log 2 k : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 hnat_nonneg
    linarith
  have hlog_ge2 : 2 ≤ Real.log k := by
    have hexp1 : Real.exp 1 ≤ 49 / 18 := by
      have hb := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
      norm_num [Nat.factorial] at hb
      linarith
    have hexp2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h0 := Real.exp_pos 1
      nlinarith
    have hlog8 : 2 < Real.log 8 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
    have h8k : (8 : ℝ) ≤ k := by exact_mod_cast hk
    exact hlog8.le.trans (Real.log_le_log (by norm_num) h8k)
  rw [heq]
  nlinarith

private lemma canonLaw_real_blockEvent_ge_sub (b : ℕ → ℝ) (k : ℕ) :
    canonLaw.real {u | b k < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} -
        canonLaw.real {u | ∃ t ≤ blockLen k, (blockStep k : ℤ) ≤ u t} ≤
      canonLaw.real (blockEvent b k) := by
  let A : Set (ℕ → ℤ) :=
    {u | b k < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)}
  let B : Set (ℕ → ℤ) := {u | ∃ t ≤ blockLen k, (blockStep k : ℤ) ≤ u t}
  have hdiff : A \ B = {u | (∀ t ≤ blockLen k, u t < (blockStep k : ℤ)) ∧
      b k < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
    ext u
    simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq, not_exists, not_and, not_le]
    tauto
  have hsub : A ⊆ (A \ B) ∪ B := Set.subset_sdiff_union A B
  have hle1 : canonLaw.real A ≤ canonLaw.real ((A \ B) ∪ B) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hle2 : canonLaw.real ((A \ B) ∪ B) ≤ canonLaw.real (A \ B) + canonLaw.real B :=
    measureReal_union_le (A \ B) B
  have heq_ev : canonLaw.real (blockEvent b k) = canonLaw.real (A \ B) := by
    rw [measureReal_def, canonLaw_blockEvent_eq b k, ← hdiff, ← measureReal_def]
  rw [heq_ev]
  linarith

private lemma eventually_canonLaw_blockEvent_ge_half_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (k : ℝ)⁻¹ ≤
        canonLaw.real (blockEvent (fun k ↦ (1 / 4 - δ) * (Real.log (blockLen k : ℝ)) ^ 2) k) := by
  let b : ℕ → ℝ := fun k ↦ (1 / 4 - δ) * (Real.log (blockLen k : ℝ)) ^ 2
  let _ : IsSimpleSymmRandomWalk canonLaw coordWalk := instIsSimpleSymmRandomWalkAt_markovChainLaw 0
  obtain ⟨L₀, hL₀⟩ := rem_alpha_positive (P := canonLaw) (S := coordWalk)
    (a := 1 / 4 - δ) (ε := δ) (by linarith) hδ0
  filter_upwards [eventually_ge_atTop (max (L₀ + 1) 8)] with k hk
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hkL : L₀ + 1 ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hlen1 : 1 ≤ blockLen k := by dsimp [blockLen]; nlinarith
  have hlen_gt : blockLen k > L₀ := by dsimp [blockLen]; nlinarith
  have hA : (k : ℝ)⁻¹ ≤
      canonLaw.real {u | b k < (posRarelyVisitedEdgeCount coordWalk (blockLen k) u : ℝ)} := by
    have htail := (hL₀ (blockLen k) hlen_gt).1
    have hexp : -2 * (1 / 4 - δ) - δ = -(1 / 2 - δ) := by ring
    have hbase : ((blockLen k : ℝ) ^ (-2 * (1 / 4 - δ) - δ)) = (k : ℝ) ^ (-1 + 2 * δ) := by
      rw [hexp]
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hlen_eq : (blockLen k : ℝ) = (k : ℝ) ^ (2 : ℝ) := by
        dsimp [blockLen]; push_cast; rw [← Real.rpow_natCast]; norm_num
      rw [hlen_eq, ← Real.rpow_mul hk_nonneg]
      congr 1; ring
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hinv_le : (k : ℝ)⁻¹ ≤ (k : ℝ) ^ (-1 + 2 * δ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    exact hinv_le.trans ((hbase ▸ htail).le)
  have hB : canonLaw.real {u | ∃ t ≤ blockLen k, (blockStep k : ℤ) ≤ u t} ≤
      (1 / 2 : ℝ) * (k : ℝ)⁻¹ := by
    have hexp_le := canonLaw_exists_ge_le_two_exp (blockStep k) (blockLen k) hlen1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have harg : -((blockStep k : ℝ) ^ 2) / (2 * (blockLen k : ℝ)) ≤ -16 * Real.log k := by
      have h16 := blockStep_sq_div_two_blockLen_ge hk8
      rw [neg_div]
      linarith
    have hexp_pow : Real.exp (-((blockStep k : ℝ) ^ 2) / (2 * (blockLen k : ℝ))) ≤
        ((k : ℝ) ^ 16)⁻¹ := by
      refine (Real.exp_le_exp.mpr harg).trans_eq ?_
      rw [show -16 * Real.log k = Real.log k * (-16 : ℝ) by ring, ← Real.rpow_def_of_pos hk_pos,
        show (-16 : ℝ) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
        Real.rpow_natCast]
    have h2_le : 2 * ((k : ℝ) ^ 16)⁻¹ ≤ (1 / 2 : ℝ) * (k : ℝ)⁻¹ := by
      have h4k : 4 * (k : ℝ) ≤ (k : ℝ) ^ 16 := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        have hk15 : (4 : ℝ) ≤ (k : ℝ) ^ 15 := by
          have : (2 : ℝ) ^ 2 ≤ (k : ℝ) ^ 15 :=
            (by norm_num : (2 : ℝ) ^ 2 ≤ 2 ^ 15).trans (pow_le_pow_left₀ (by norm_num) hk2 15)
          linarith
        calc
          4 * (k : ℝ) ≤ (k : ℝ) ^ 15 * (k : ℝ) := by gcongr
          _ = (k : ℝ) ^ 16 := by ring
      rw [show (1 / 2 : ℝ) * (k : ℝ)⁻¹ = (2 * (k : ℝ))⁻¹ by ring,
        show 2 * ((k : ℝ) ^ 16)⁻¹ = ((k : ℝ) ^ 16 / 2)⁻¹ by ring]
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    exact hexp_le.trans ((mul_le_mul_of_nonneg_left hexp_pow (by norm_num)).trans h2_le)
  have hdiff := canonLaw_real_blockEvent_ge_sub b k
  linarith

private lemma eventually_blockLvl_le_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in Filter.atTop, (blockLvl k : ℝ) ≤ (k : ℝ) ^ (2 + η) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := _root_.isLittleO_log_rpow_atTop hη
  have hev1 : ∀ᶠ k : ℕ in Filter.atTop,
      ‖Real.log k‖ ≤ (Real.log 2 / 8) * ‖(k : ℝ) ^ η‖ :=
    tendsto_natCast_atTop_atTop.eventually (ho.bound (by positivity : 0 < Real.log 2 / 8))
  have htend_rpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hev1, htend_rpow.eventually_ge_atTop 8]
    with k hk2 hlog_bound hk8
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_nonneg : (0 : ℝ) ≤ k := hk_pos.le
  have hnat_log : (Nat.log 2 k : ℝ) ≤ Real.log k / Real.log 2 := by
    have h2pow : ((2 : ℝ) ^ Nat.log 2 k) ≤ k := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlog_pow
    exact (le_div_iff₀ hlog2_pos).mpr hlog_pow
  have hlog_nonneg : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hrpow_nonneg : 0 ≤ (k : ℝ) ^ η := Real.rpow_nonneg hk_nonneg η
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hrpow_nonneg] at hlog_bound
  have hterm1 : 4 * (Real.log k / Real.log 2) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ η := by
    rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
    linarith
  have hterm2 : (4 : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ η := by linarith
  have hstep : 4 * ((Nat.log 2 k : ℝ) + 1) ≤ (k : ℝ) ^ η := by
    have h4nat : 4 * (Nat.log 2 k : ℝ) ≤ 4 * (Real.log k / Real.log 2) := by gcongr
    linarith
  have hblk : (blockLvl k : ℝ) ≤ 4 * (k : ℝ) ^ 2 * ((Nat.log 2 k : ℝ) + 1) := by
    exact_mod_cast blockLvl_le k
  calc
    (blockLvl k : ℝ) ≤ (k : ℝ) ^ 2 * (4 * ((Nat.log 2 k : ℝ) + 1)) := by linarith
    _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ η := by gcongr
    _ = (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ η := by rw [← Real.rpow_natCast]; norm_num
    _ = (k : ℝ) ^ (2 + η) := (Real.rpow_add hk_pos 2 η).symm

private lemma canonLaw_limsup_ge_of_delta_eta {δ η : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hη0 : 0 < η) :
    canonLaw.real {w | (((1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 : ℝ) : EReal) ≤ Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount coordWalk n w : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop} = 1 := by
  let _ : IsSimpleSymmRandomWalk canonLaw coordWalk := instIsSimpleSymmRandomWalkAt_markovChainLaw 0
  let b : ℕ → ℝ := fun k ↦ (1 / 4 - δ) * (Real.log (blockLen k : ℝ)) ^ 2
  let E : ℕ → Set (ℕ → ℤ) := fun j ↦ blockEvent b (j + 2)
  have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦ measurableSet_blockEvent b (j + 2)
  have hE_indep : Pairwise (fun i j ↦ IndepSet (E i) (E j) canonLaw) :=
    fun _ _ hij ↦ (iIndepSet_blockEvent b).indep hij
  have hE_not_sum : ¬ Summable (fun j : ℕ ↦ canonLaw.real (E j)) := by
    intro hsum
    apply Real.not_summable_natCast_inv
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_canonLaw_blockEvent_ge_half_inv hδ0 hδ)
    have hsum_half : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) * ((j + (K + 2) : ℕ) : ℝ)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        ((summable_nat_add_iff K).mpr hsum)
      exact hK (j + K + 2) (by omega)
    rw [← summable_nat_add_iff (K + 2)]
    have hmult := hsum_half.const_smul (2 : ℝ)
    simpa [smul_eq_mul, mul_assoc] using hmult
  have hlim_E_one :=
    ProbabilityTheory.measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable
      hE_meas hE_indep hE_not_sum
  have hlim_E_meas : MeasurableSet (Filter.limsup E Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas i
  have hlim_E_ae : ∀ᵐ w ∂canonLaw, w ∈ Filter.limsup E Filter.atTop := by
    refine ae_iff.mpr ?_
    change canonLaw (Filter.limsup E Filter.atTop)ᶜ = 0
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
      probReal_compl_eq_one_sub hlim_E_meas, hlim_E_one, sub_self]
  have hae_stop := lem_stopping_time_ae (P := canonLaw) (S := coordWalk)
    (q := 2 + η) (by linarith)
  have hae_sub : ∀ᵐ w ∂canonLaw,
      (((1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 : ℝ) : EReal) ≤ Filter.limsup
        (fun n : ℕ ↦
          (((rarelyVisitedEdgeCount coordWalk n w : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
        Filter.atTop := by
    filter_upwards [hlim_E_ae, hae_stop] with w hw_lim hw_stop
    rcases hw_stop with ⟨_, hw_tend⟩
    have hw_comp : Tendsto
        (fun k : ℕ ↦ (((hitLvl k w).untopD 0 : ℕ) : ℝ) / (blockLvl k : ℝ) ^ (2 + η))
        Filter.atTop (𝓝 0) :=
      hw_tend.comp tendsto_blockLvl_atTop
    have hw_ev_hit : ∀ᶠ k : ℕ in Filter.atTop,
        (((hitLvl k w).untopD 0 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (blockLvl k : ℝ) ^ (2 + η) := by
      filter_upwards [hw_comp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
        eventually_ge_atTop 2] with k hk_lt hk2
      have hpos : (0 : ℝ) < (blockLvl k : ℝ) ^ (2 + η) := by
        have h1 : (1 : ℝ) ≤ blockLvl k := by exact_mod_cast blockLvl_pos hk2
        exact Real.rpow_pos_of_pos (by positivity) _
      exact ((div_lt_iff₀ hpos).mp hk_lt).le
    have hw_ev_n : ∀ᶠ k : ℕ in Filter.atTop,
        (((hitLvl k w).untopD 0 + blockLen k : ℕ) : ℝ) ≤ (k : ℝ) ^ ((2 + η) ^ 2) := by
      filter_upwards [hw_ev_hit, eventually_blockLvl_le_rpow hη0, eventually_ge_atTop 2]
        with k hhit hblvl hk2
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hblvl_pow : (blockLvl k : ℝ) ^ (2 + η) ≤ (k : ℝ) ^ ((2 + η) ^ 2) := by
        calc
          (blockLvl k : ℝ) ^ (2 + η)
            ≤ ((k : ℝ) ^ (2 + η)) ^ (2 + η) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hblvl (by linarith)
          _ = (k : ℝ) ^ ((2 + η) * (2 + η)) := (Real.rpow_mul hk_pos.le _ _).symm
          _ = (k : ℝ) ^ ((2 + η) ^ 2) := by ring_nf
      have hhit_bound : (((hitLvl k w).untopD 0 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (k : ℝ) ^ ((2 + η) ^ 2) :=
        hhit.trans (mul_le_mul_of_nonneg_left hblvl_pow (by norm_num))
      have hlen_bound : (blockLen k : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ ((2 + η) ^ 2) := by
        have h4_le : (k : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (4 : ℝ) := by
          have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have hk_sq4 : 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith
          have h4_eq : (k : ℝ) ^ (4 : ℝ) = (k : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast]; norm_num
          rw [h4_eq]
          linarith
        have hrpow4 : (k : ℝ) ^ (4 : ℝ) ≤ (k : ℝ) ^ ((2 + η) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 (by nlinarith)
        dsimp [blockLen]
        push_cast
        linarith
      push_cast
      linarith
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hw_lim
    simp only [Set.iSup_eq_iUnion] at hw_lim
    have hfreq : ∃ᶠ j in Filter.atTop, w ∈ E j := by
      rw [Filter.frequently_atTop]
      intro N
      have hmem := Set.mem_iInter.mp hw_lim N
      rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
      rcases Set.mem_iUnion.mp hj with ⟨hjN, hwj⟩
      exact ⟨j, hjN, hwj⟩
    have hfreq_n : ∃ᶠ j in Filter.atTop, w ∈ E j ∧
        (((hitLvl (j + 2) w).untopD 0 + blockLen (j + 2) : ℕ) : ℝ) ≤
          ((j + 2 : ℕ) : ℝ) ^ ((2 + η) ^ 2) :=
      hfreq.and_eventually ((tendsto_add_atTop_nat 2).eventually hw_ev_n)
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro M
    rcases ((hfreq_n.and_eventually (eventually_ge_atTop M)).exists) with ⟨j, ⟨hwE, hn_le⟩, hjM⟩
    set k := j + 2
    set n := (hitLvl k w).untopD 0 + blockLen k
    have hk2 : 2 ≤ k := by omega
    have hn_ge_M : M ≤ n := by
      have hk_len : j + 2 ≤ blockLen k := by dsimp [blockLen, k]; nlinarith
      omega
    refine ⟨n, hn_ge_M, EReal.coe_le_coe_iff.mpr ?_⟩
    have hlog_k_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hn_ge_k : (k : ℝ) ≤ n := by
      have : k ≤ blockLen k := by dsimp [blockLen]; nlinarith
      exact_mod_cast (by omega : k ≤ n)
    have hlog_n_pos : 0 < Real.log n :=
      hlog_k_pos.trans_le (Real.log_le_log (by positivity) hn_ge_k)
    have hlog_n_le : Real.log n ≤ (2 + η) ^ 2 * Real.log k := by
      have hk_pos : (0 : ℝ) < k := by positivity
      have hn_pos : (0 : ℝ) < n := hk_pos.trans_le hn_ge_k
      calc
        Real.log n ≤ Real.log ((k : ℝ) ^ ((2 + η) ^ 2)) :=
          Real.log_le_log hn_pos hn_le
        _ = (2 + η) ^ 2 * Real.log k := by rw [Real.log_rpow hk_pos]
    have hlog_n_sq_le : (Real.log n) ^ 2 ≤ ((2 + η) ^ 2) ^ 2 * (Real.log k) ^ 2 := by
      have hsq_nonneg : -((2 + η) ^ 2 * Real.log k) ≤ Real.log n := by
        linarith [mul_nonneg (sq_nonneg (2 + η)) hlog_k_pos.le, hlog_n_pos]
      have hsq := sq_le_sq' hsq_nonneg hlog_n_le
      simpa [mul_pow] using hsq
    have hb_eq : b k = (1 - 4 * δ) * (Real.log k) ^ 2 := by
      have hlen_cast : (blockLen k : ℝ) = (k : ℝ) ^ 2 := by dsimp [blockLen]; push_cast; rfl
      dsimp [b]
      rw [hlen_cast, Real.log_pow]
      push_cast
      ring
    have hblock_gt : (1 - 4 * δ) * (Real.log k) ^ 2 < (blockCount k w : ℝ) := by
      rw [← hb_eq]; exact hwE.2.2.2
    have hblock_le_alpha : (blockCount k w : ℝ) ≤ (rarelyVisitedEdgeCount coordWalk n w : ℝ) := by
      exact_mod_cast (blockCount_le_posRarelyVisitedEdgeCount k w).trans
        (posRarelyVisitedEdgeCount_le_rarelyVisitedEdgeCount coordWalk n w)
    have hnum_gt : (1 - 4 * δ) * (Real.log k) ^ 2 < (rarelyVisitedEdgeCount coordWalk n w : ℝ) :=
      hblock_gt.trans_le hblock_le_alpha
    have hden_pos : (0 : ℝ) < ((2 + η) ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ (sq_pos_of_pos hlog_n_pos)]
    calc
      (1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 * (Real.log n) ^ 2
        ≤ (1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 * (((2 + η) ^ 2) ^ 2 * (Real.log k) ^ 2) := by
          have : 0 ≤ (1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 := div_nonneg (by linarith) (by positivity)
          gcongr
      _ = (1 - 4 * δ) * (Real.log k) ^ 2 := by field_simp [hden_pos.ne']
      _ ≤ (rarelyVisitedEdgeCount coordWalk n w : ℝ) := hnum_gt.le
  have hmeas_ge : MeasurableSet
      {w : ℕ → ℤ | (((1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 : ℝ) : EReal) ≤ Filter.limsup
        (fun n : ℕ ↦
          (((rarelyVisitedEdgeCount coordWalk n w : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
        Filter.atTop} :=
    (measurable_ereal_limsup_rarelyVisitedEdgeCount_div measurable_coordWalk
      (fun n : ℕ ↦ (Real.log n) ^ 2)) measurableSet_Ici
  have hcompl_zero : canonLaw.real
      {w : ℕ → ℤ | (((1 - 4 * δ) / ((2 + η) ^ 2) ^ 2 : ℝ) : EReal) ≤ Filter.limsup
        (fun n : ℕ ↦
          (((rarelyVisitedEdgeCount coordWalk n w : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
        Filter.atTop}ᶜ = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
    exact ae_iff.mp hae_sub
  rw [probReal_compl_eq_one_sub hmeas_ge] at hcompl_zero
  linarith

private lemma limsup_ge_one_div_sixteen_real_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    P.real {ω | ((1 / 16 : ℝ) : EReal) ≤ Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop} = 1 := by
  let L₀ : (ℕ → ℤ) → EReal := fun w ↦ Filter.limsup
    (fun n : ℕ ↦ (((rarelyVisitedEdgeCount coordWalk n w : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
    Filter.atTop
  have hL₀_meas : Measurable L₀ :=
    measurable_ereal_limsup_rarelyVisitedEdgeCount_div measurable_coordWalk
      (fun n : ℕ ↦ (Real.log n) ^ 2)
  let δ : ℕ → ℝ := fun m ↦ 1 / (8 * ((m : ℝ) + 1))
  let η : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let V : ℕ → Set (ℕ → ℤ) := fun m ↦
    {w | (((1 - 4 * δ m) / ((2 + η m) ^ 2) ^ 2 : ℝ) : EReal) ≤ L₀ w}
  have hV_meas : ∀ m : ℕ, MeasurableSet (V m) := fun m ↦ hL₀_meas measurableSet_Ici
  have hV_one : ∀ m : ℕ, canonLaw (V m) = 1 := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hδ0 : 0 < δ m := by dsimp [δ]; positivity
    have hδ : δ m < 1 / 4 := by
      dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hη0 : 0 < η m := by dsimp [η]; positivity
    have hr := canonLaw_limsup_ge_of_delta_eta hδ0 hδ hη0
    rw [← ofReal_measureReal (h := measure_ne_top canonLaw _), hr, ENNReal.ofReal_one]
  have hiInter_one : canonLaw (⋂ m : ℕ, V m) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iInter hV_meas), Set.compl_iInter]
    exact measure_iUnion_null fun m ↦ (prob_compl_eq_zero_iff (hV_meas m)).mpr (hV_one m)
  have hiInter_eq : (⋂ m : ℕ, V m) = {w | ((1 / 16 : ℝ) : EReal) ≤ L₀ w} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, V]
    refine ⟨fun h ↦ ?_, fun h m ↦ (EReal.coe_le_coe_iff.mpr ?_).trans h⟩
    · have htend : Tendsto
          (fun m : ℕ ↦ (((1 - 4 * δ m) / ((2 + η m) ^ 2) ^ 2 : ℝ) : EReal))
          atTop (𝓝 ((1 / 16 : ℝ) : EReal)) := by
        refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
        have hδ_tend : Tendsto δ atTop (𝓝 0) := by
          have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h8 : δ = fun m : ℕ ↦ (1 / 8 : ℝ) * (1 / ((m : ℝ) + 1)) := by
            ext m; dsimp [δ]; field_simp
          rw [h8]
          simpa using h0.const_mul (1 / 8 : ℝ)
        have hη_tend : Tendsto η atTop (𝓝 0) := by
          have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
          dsimp [η]
          push_cast
          ring_nf
        have hnum : Tendsto (fun m : ℕ ↦ 1 - 4 * δ m) atTop (𝓝 (1 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_tend.const_mul 4)
        have hden : Tendsto (fun m : ℕ ↦ ((2 + η m) ^ 2) ^ 2) atTop (𝓝 (16 : ℝ)) := by
          have h2 : Tendsto (fun m : ℕ ↦ 2 + η m) atTop (𝓝 (2 : ℝ)) := by
            simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hη_tend
          simpa [show ((2 : ℝ) ^ 2) ^ 2 = 16 by norm_num] using ((h2.pow 2).pow 2)
        have hdiv : Tendsto (fun m : ℕ ↦ (1 - 4 * δ m) / ((2 + η m) ^ 2) ^ 2)
            atTop (𝓝 (1 / 16 : ℝ)) := hnum.div hden (by norm_num)
        exact hdiv
      exact le_of_tendsto' htend h
    · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hδ0 : 0 ≤ δ m := by dsimp [δ]; positivity
      have hη0 : 0 ≤ η m := by dsimp [η]; positivity
      have hnum : 1 - 4 * δ m ≤ 1 := by linarith
      have hden : (16 : ℝ) ≤ ((2 + η m) ^ 2) ^ 2 := by
        have h2 : (2 : ℝ) ≤ 2 + η m := by linarith
        have h4 : (4 : ℝ) ≤ (2 + η m) ^ 2 := by nlinarith
        nlinarith
      calc
        (1 - 4 * δ m) / ((2 + η m) ^ 2) ^ 2 ≤ 1 / ((2 + η m) ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hden
  have hcanon : canonLaw.real {w | ((1 / 16 : ℝ) : EReal) ≤ L₀ w} = 1 := by
    rw [measureReal_def, ← hiInter_eq, hiInter_one, ENNReal.toReal_one]
  have hpre : {ω | ((1 / 16 : ℝ) : EReal) ≤ Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop} =
      (fun ω n ↦ S n ω) ⁻¹' {w | ((1 / 16 : ℝ) : EReal) ≤ L₀ w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, L₀]
    simp_rw [← rarelyVisitedEdgeCount_eq_coordWalk]
  rw [hpre]
  exact (measureReal_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := 0)
    (hL₀_meas measurableSet_Ici)).trans hcanon

/-- **Limsup law for rarely visited edges** (Theorem 1.3 of Hu, Peng, Song, and Tan): for any
simple symmetric random walk `S` on `ℤ` started at `0`, there exists a deterministic constant
`C ∈ (1 / 32, 1 / 2]` such that `limsup_{n → ∞} α(n) / (log n)^2 = C` with probability `1`. -/
theorem thm_limitation_of_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    ∃ C : ℝ, 0 < C ∧ 1 / 32 < C ∧ C ≤ 1 / 2 ∧
      P.real {ω | Filter.limsup
        (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
        Filter.atTop = (C : EReal)} = 1 := by
  have hS : ∀ n : ℕ, Measurable (S n) :=
    IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  let L : Ω → EReal := fun ω ↦ Filter.limsup
    (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
    Filter.atTop
  have hL_meas : Measurable L :=
    measurable_ereal_limsup_rarelyVisitedEdgeCount_div hS (fun n : ℕ ↦ (Real.log n) ^ 2)
  have hf : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨C₀, _, hC₀_one⟩ :=
    exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div (P := P) (S := S) hf
  have hae1 : ∀ᵐ ω ∂P, L ω = C₀ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (hL_meas (measurableSet_singleton C₀))).mpr hC₀_one)
  have hae2 : ∀ᵐ ω ∂P, ((1 / 16 : ℝ) : EReal) ≤ L ω := by
    have h1 : P {ω | ((1 / 16 : ℝ) : EReal) ≤ L ω} = 1 := by
      rw [← ofReal_measureReal (h := measure_ne_top P _),
        limsup_ge_one_div_sixteen_real_eq_one (P := P) (S := S), ENNReal.ofReal_one]
    exact ae_iff.mpr ((prob_compl_eq_zero_iff (hL_meas measurableSet_Ici)).mpr h1)
  have hae3 : ∀ᵐ ω ∂P, L ω ≤ ((1 / 2 : ℝ) : EReal) := by
    have h1 : P {ω | L ω ≤ ((1 / 2 : ℝ) : EReal)} = 1 := by
      rw [← ofReal_measureReal (h := measure_ne_top P _),
        limsup_le_half_real_eq_one (P := P) (S := S), ENNReal.ofReal_one]
    exact ae_iff.mpr ((prob_compl_eq_zero_iff (hL_meas measurableSet_Iic)).mpr h1)
  obtain ⟨ω₀, hC₀_eq, hlo_ω₀, hhi_ω₀⟩ := (hae1.and (hae2.and hae3)).exists
  have hC₀_ne_bot : C₀ ≠ ⊥ := by
    intro hbot; rw [hC₀_eq, hbot] at hlo_ω₀; exact not_le_of_gt (EReal.bot_lt_coe _) hlo_ω₀
  have hC₀_ne_top : C₀ ≠ ⊤ := by
    intro htop; rw [hC₀_eq, htop] at hhi_ω₀; exact not_le_of_gt (EReal.coe_lt_top _) hhi_ω₀
  have h16 : (1 / 16 : ℝ) ≤ C₀.toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hC₀_ne_top hC₀_ne_bot, ← hC₀_eq]
    exact hlo_ω₀
  refine ⟨C₀.toReal, by linarith, by linarith, ?_, ?_⟩
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hC₀_ne_top hC₀_ne_bot, ← hC₀_eq]
    exact hhi_ω₀
  · rw [EReal.coe_toReal hC₀_ne_top hC₀_ne_bot, measureReal_def, hC₀_one, ENNReal.toReal_one]

/-- Almost-sure formulation of `thm_limitation_of_alpha`: there exists a deterministic constant
`C ∈ (1 / 32, 1 / 2]` such that `limsup_{n → ∞} α(n)(ω) / (log n)^2 = C` for `P`-almost every
`ω`. -/
theorem thm_limitation_of_alpha_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    ∃ C : ℝ, 0 < C ∧ 1 / 32 < C ∧ C ≤ 1 / 2 ∧
      ∀ᵐ ω ∂P, Filter.limsup
        (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
        Filter.atTop = (C : EReal) := by
  obtain ⟨C, hC0, hC_lo, hC_hi, hC_one⟩ := thm_limitation_of_alpha (P := P) (S := S)
  have hS : ∀ n : ℕ, Measurable (S n) :=
    IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  have hL_meas : Measurable (fun ω : Ω ↦ Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop) :=
    measurable_ereal_limsup_rarelyVisitedEdgeCount_div hS (fun n : ℕ ↦ (Real.log n) ^ 2)
  have hmeas_eq : MeasurableSet {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop = (C : EReal)} :=
    hL_meas (measurableSet_singleton (C : EReal))
  have hP_one : P {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / (Real.log n) ^ 2 : ℝ) : EReal))
      Filter.atTop = (C : EReal)} = 1 := by
    rw [← ofReal_measureReal (h := measure_ne_top P _), hC_one, ENNReal.ofReal_one]
  exact ⟨C, hC0, hC_lo, hC_hi, ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_eq).mpr hP_one)⟩

end LimitationTheorem

end Papers.arxiv_2310_16657
