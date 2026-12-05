module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12031.Alg3Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clairvoyant Single-Machine Approximation Guarantee and Example 3 (Section 5, Corollary 5.1)

Approximation guarantee and concrete example verification for the repaired `O(n²)` Algorithm 3
defined in `Papers/arxiv_2309_12031/Alg3Core.lean` (`arXiv:2309.12031`, Section 5, lines 447–505):

* `alg3TopoEquiv`, `alg3Schedule`, `alg3Schedule_completion`: converts repaired Algorithm 3's output
  into a genuine feasible non-preemptive single-machine schedule (`SingleMachineSchedule I`).
* `alg3_two_approx`: **Corollary 5.1 (Approximation guarantee)** (`cor:clrv-single`), proving
  `(alg3Schedule I).objective ≤ 2 * S.objective` against every feasible preemptive schedule `S`
  (combined with `alg3_time_bound` in `Alg3Core.lean` for the `O(n²)` running time).
* `example3_alg3`: **Example 3** (`exa:clairvoyant-single`), verifying that Algorithm 3 outputs
  order `[0, 2, 1, 3]` with completion times `(6, 13, 9, 18)` and objective `59` on Example 1's
  instance, while feasible order `(2, 0, 1, 3)` achieves `56`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean

section Corollary51

private theorem alg3InitState_inv {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    Alg3ForestInv I (alg3InitState I) := by
  have hL_nodup : ∀ v : Fin n,
      ((List.finRange n).filter fun u => decide (I.prec u v)).Nodup :=
    fun v => (List.nodup_finRange n).filter _
  have hL_mem : ∀ v u : Fin n,
      u ∈ (List.finRange n).filter (fun u => decide (I.prec u v)) ↔ I.prec u v := by
    intro v u; simp
  refine
    { upward := I.isUpwardClosed_univ
      W_eq := rfl
      t_nonneg := le_rfl
      Y_le := fun j _ => I.p_nonneg j
      Y_nonneg := fun _ _ => le_rfl
      inDeg_eq := fun v _ => ?_
      par_none_iff := fun v _ => ?_
      par_some := fun v _ u hu => ?_
      inList_prec := fun v _ u hu => ?_
      inList_cover := fun v _ u _ huv => ?_
      revOrder_nodup := List.nodup_nil
      revOrder_mem := fun v => by simp [alg3InitState_revOrder, alg3InitState_U]
      revOrder_prec := fun _ _ ha => by simp [alg3InitState_revOrder] at ha
      total_work_le_t := by simp [alg3InitState_U, alg3InitState_Y, alg3InitState_t]
      prefix_p_le_virtComp := fun _ hk => by simp [alg3InitState_revOrder] at hk }
  · rw [alg3InitState_inDeg, alg3InitState_U]
    have hto : ((List.finRange n).filter fun u => decide (I.prec u v)).toFinset =
        Finset.univ.filter fun u => I.prec u v := by
      ext u; simp
    rw [← hto, List.toFinset_card_of_nodup (hL_nodup v)]
  · rw [alg3InitState_par, alg3InitState_inDeg]
    rw [List.head?_eq_none_iff, List.length_eq_zero_iff]
  · rw [alg3InitState_par] at hu
    rw [alg3InitState_U]
    exact ⟨Finset.mem_univ u, (hL_mem v u).mp (List.mem_of_head? hu)⟩
  · rw [alg3InitState_inList] at hu
    exact (hL_mem v u).mp (List.mem_of_mem_tail hu)
  · rw [alg3InitState_par, alg3InitState_inList]
    have hm : u ∈ (List.finRange n).filter fun x => decide (I.prec x v) := (hL_mem v u).mpr huv
    cases h : (List.finRange n).filter (fun x => decide (I.prec x v)) with
    | nil => simp [h] at hm
    | cons a rest =>
      rw [h] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest

private theorem alg3Step_spec {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    {topo : List (Fin n)} (hnd : topo.Nodup) (hall : ∀ v : Fin n, v ∈ topo)
    (htopo : ∀ a b (ha : a < topo.length) (hb : b < topo.length), I.prec topo[a] topo[b] → a < b)
    {st : Alg3State n} (hinv : Alg3ForestInv I st) (hne : st.U.Nonempty) :
    let st' := (alg3Step I topo st).ret
    Alg3ForestInv I st' ∧
    ∃ (T : Fin n → Finset (Fin n)) (r : Fin n → ℝ) (j₀ : Fin n) (Δ : ℝ),
      IsPredecessorPartition I st.U T ∧
      (∀ i, 0 ≤ r i) ∧
      (∑ i ∈ I.available st.U, r i = 1) ∧
      (0 < I.subsetWeight st.U →
        ∀ i ∈ I.available st.U, r i = I.subsetWeight (T i) / I.subsetWeight st.U) ∧
      j₀ ∈ I.available st.U ∧ 0 ≤ Δ ∧
      (∀ i ∈ I.available st.U, r i * Δ ≤ I.p i - st.Y i) ∧
      r j₀ * Δ = I.p j₀ - st.Y j₀ ∧
      st'.U = st.U.erase j₀ ∧
      st'.t = st.t + Δ ∧
      st'.Y = (fun i => if i ∈ I.available st.U then st.Y i + r i * Δ else st.Y i) ∧
      st'.virtComp = Function.update st.virtComp j₀ (st.t + Δ) ∧
      st'.revOrder = j₀ :: st.revOrder := by
  have hpar_none : ∀ v ∈ st.U, st.par v = none ↔ v ∈ I.available st.U := fun v hv => by
    rw [hinv.par_none_iff v hv, hinv.inDeg_eq v hv, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, I.mem_available]
    exact ⟨fun h => ⟨hv, fun u hu => h hu⟩, fun h u hu => h.2 u hu⟩
  have hfw := computeForestWeightsAux_spec I hpar_none hinv.par_some topo hnd hall htopo
  set fw := (computeForestWeightsAux I st.U st.par topo id (fun _ => 0)).ret
  set T : Fin n → Finset (Fin n) := fun i => st.U.filter fun v => fw.1 v = i
  have hT : IsPredecessorPartition I st.U T := hfw.1
  have hrootW : ∀ i ∈ I.available st.U, fw.2 i = I.subsetWeight (T i) := hfw.2
  set r : Fin n → ℝ :=
    if 0 < st.W then fun i => if i ∈ I.available st.U then fw.2 i / st.W else 0
    else if hF : (I.available st.U).Nonempty then fun i => if i = hF.choose then 1 else 0
    else fun _ => 0
  have hr_nn : ∀ i, 0 ≤ r i := fun i => by
    dsimp only [r]
    by_cases hw : 0 < st.W
    · simp only [hw, ↓reduceIte]
      by_cases hiF : i ∈ I.available st.U
      · simp only [hiF, ↓reduceIte, hrootW i hiF]
        exact div_nonneg (I.subsetWeight_nonneg _) hw.le
      · simp [hiF]
    · simp only [hw, ↓reduceIte]
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · exact le_rfl
  have hr_sum : ∑ i ∈ I.available st.U, r i = 1 := by
    dsimp only [r]
    by_cases hw : 0 < st.W
    · simp only [hw, ↓reduceIte]
      have hcongr : ∑ i ∈ I.available st.U,
          (if i ∈ I.available st.U then fw.2 i / st.W else 0) =
          (∑ i ∈ I.available st.U, I.subsetWeight (T i)) / st.W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi => by simp [hi, hrootW i hi]
      rw [hcongr, hT.sum_weights, hinv.W_eq, div_self (hinv.W_eq ▸ hw).ne']
    · simp only [hw, ↓reduceIte]
      have hF : (I.available st.U).Nonempty := I.available_nonempty hne
      simp only [hF, ↓reduceDIte]
      rw [Finset.sum_eq_single hF.choose (fun x _ hx => by simp [hx])
        (fun h => absurd hF.choose_spec h)]
      simp
  have hr_pos_ex : ∃ i ∈ I.available st.U, 0 < r i := by
    by_contra hall0
    push Not at hall0
    have hle0 : ∑ i ∈ I.available st.U, r i ≤ 0 := Finset.sum_nonpos fun i hi => hall0 i hi
    linarith
  have hr_part : 0 < I.subsetWeight st.U →
      ∀ i ∈ I.available st.U, r i = I.subsetWeight (T i) / I.subsetWeight st.U := by
    intro hw i hiF
    dsimp only [r]
    rw [hinv.W_eq, ite_eq_left hw, ite_eq_left hiF, hrootW i hiF]
  set ev := nextEvent I st.U (fun i => I.p i - st.Y i) r hr_pos_ex
  have hspec := nextEvent_spec hr_pos_ex (fun i hi => sub_nonneg.mpr (hinv.Y_le i hi)) hr_nn
  set j₀ := ev.1
  set Δ := ev.2
  have hj₀F : j₀ ∈ I.available st.U := hspec.1
  have hj₀U : j₀ ∈ st.U := I.available_subset st.U hj₀F
  have hΔ0 : 0 ≤ Δ := hspec.2.1
  have hmaxΔ : max 0 Δ = Δ := max_eq_right hΔ0
  set U' := st.U.erase j₀
  set Y' : Fin n → ℝ := fun i => if i ∈ I.available st.U then st.Y i + r i * Δ else st.Y i
  set upd := (updateForestAux I U' j₀ (List.finRange n) st.inDeg st.inList st.par).ret
  have hst'_eq : (alg3Step I topo st).ret =
      { U := U', t := st.t + Δ, W := st.W - I.w j₀, Y := Y',
        virtComp := Function.update st.virtComp j₀ (st.t + Δ),
        revOrder := j₀ :: st.revOrder, inDeg := upd.1, inList := upd.2.1, par := upd.2.2 } := by
    have hjd : (if hpos : ∃ i ∈ I.available st.U, 0 < r i then
        nextEvent I st.U (fun i => I.p i - st.Y i) r hpos
        else ((I.available_nonempty hne).choose, 0)) = ev := dite_eq_left hr_pos_ex
    rw [alg3Step_ret_of_nonempty I topo st hne]
    dsimp only [U', Y', upd, j₀, Δ, ev, r, fw] at hjd hmaxΔ ⊢
    rw [hjd]
    simp only [hmaxΔ]
  have htot_work : (∑ k ∈ Finset.univ \ U', I.p k) + (∑ k ∈ U', Y' k) ≤ st.t + Δ := by
    have hsdiff : Finset.univ \ U' = insert j₀ (Finset.univ \ st.U) := by
      ext k; simp only [U', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
        not_and_or, not_not, Finset.mem_insert]
    have hj₀_not_sdiff : j₀ ∉ Finset.univ \ st.U := by simp [hj₀U]
    have hYj₀ : Y' j₀ = I.p j₀ := by
      dsimp only [Y']
      rw [ite_eq_left hj₀F]
      linarith [hspec.2.2.2.1]
    have hsumY' : ∑ k ∈ U', Y' k + I.p j₀ = ∑ k ∈ st.U, Y' k := by
      rw [← hYj₀, add_comm]
      exact Finset.add_sum_erase st.U Y' hj₀U
    have hsumY_step : ∑ k ∈ st.U, Y' k = (∑ k ∈ st.U, st.Y k) + Δ := by
      have hsplit : ∑ k ∈ st.U, Y' k =
          (∑ k ∈ st.U, st.Y k) + ∑ k ∈ st.U, (if k ∈ I.available st.U then r k * Δ else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by dsimp only [Y']; split_ifs <;> ring
      rw [hsplit]
      congr 1
      rw [← Finset.sum_subset (I.available_subset st.U) (fun k _ hk => by simp [hk])]
      have hc : ∑ k ∈ I.available st.U, (if k ∈ I.available st.U then r k * Δ else 0) =
          (∑ k ∈ I.available st.U, r k) * Δ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      rw [hc, hr_sum, one_mul]
    rw [hsdiff, Finset.sum_insert hj₀_not_sdiff]
    linarith [hinv.total_work_le_t]
  have hinv' : Alg3ForestInv I (alg3Step I topo st).ret := by
    rw [hst'_eq]
    have hupd_pt := fun v => updateForestAux_pointwise I U' j₀ (List.finRange n)
      (List.nodup_finRange n) st.inDeg st.inList st.par v
    have hinDeg_new : ∀ v ∈ U', upd.1 v = (U'.filter fun u => I.prec u v).card := by
      intro v hvU'
      have hvU : v ∈ st.U := Finset.mem_of_mem_erase hvU'
      have hpt := hupd_pt v
      by_cases hprec : I.prec j₀ v
      · simp only [List.mem_finRange, hvU', hprec, and_self, ↓reduceIte] at hpt
        rw [hpt.1, hinv.inDeg_eq v hvU]
        have hfilt : U'.filter (fun u => I.prec u v) =
            (st.U.filter fun u => I.prec u v).erase j₀ := by
          ext u; simp only [Finset.mem_filter, U', Finset.mem_erase]; tauto
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hj₀U, hprec⟩)]
      · simp only [List.mem_finRange, hvU', hprec, and_false, ↓reduceIte] at hpt
        rw [hpt.1, hinv.inDeg_eq v hvU]
        congr 1; ext u; simp only [Finset.mem_filter, U', Finset.mem_erase]
        constructor
        · rintro ⟨hu, huv⟩; exact ⟨⟨fun h => hprec (h ▸ huv), hu⟩, huv⟩
        · rintro ⟨⟨_, hu⟩, huv⟩; exact ⟨hu, huv⟩
    refine
      { upward := I.isUpwardClosed_erase hinv.upward hj₀F
        W_eq := by
          rw [hinv.W_eq, I.subsetWeight_eq_sum, I.subsetWeight_eq_sum,
            ← Finset.add_sum_erase st.U I.w hj₀U]; ring
        t_nonneg := by linarith [hinv.t_nonneg]
        Y_le := fun k hk => by
          have hkU : k ∈ st.U := Finset.mem_of_mem_erase hk
          dsimp only [Y']; split_ifs with hkF
          · linarith [hspec.2.2.1 k hkF]
          · exact hinv.Y_le k hkU
        Y_nonneg := fun k hk => by
          have hkU : k ∈ st.U := Finset.mem_of_mem_erase hk
          dsimp only [Y']; split_ifs
          · linarith [hinv.Y_nonneg k hkU, mul_nonneg (hr_nn k) hΔ0]
          · exact hinv.Y_nonneg k hkU
        inDeg_eq := hinDeg_new
        par_none_iff := fun v hvU' => ?_
        par_some := fun v hvU' u hu => ?_
        inList_prec := fun v hvU' u hu => ?_
        inList_cover := fun v hvU' u huU' huv => ?_
        revOrder_nodup := List.nodup_cons.mpr ⟨fun h => (hinv.revOrder_mem j₀).mp h hj₀U,
          hinv.revOrder_nodup⟩
        revOrder_mem := fun v => by
          simp only [List.mem_cons, U', Finset.mem_erase, not_and_or, not_not, hinv.revOrder_mem v]
        revOrder_prec := fun a b ha hb hprec => ?_
        total_work_le_t := htot_work
        prefix_p_le_virtComp := fun k hk => ?_ }
    · dsimp only
      have hvU : v ∈ st.U := Finset.mem_of_mem_erase hvU'
      have hpt := hupd_pt v
      by_cases hprec : I.prec j₀ v
      · simp only [List.mem_finRange, hvU', hprec, and_self, ↓reduceIte] at hpt
        rw [hpt.1]
        by_cases hd0 : st.inDeg v - 1 = 0
        · simp only [hd0, ↓reduceIte] at hpt
          have hpar_eq : upd.2.2 v = none := hpt.2.2
          simp [hpar_eq, hd0]
        · simp only [hd0, ↓reduceIte] at hpt
          by_cases hpar : st.par v = some j₀
          · simp only [hpar, ↓reduceIte] at hpt
            rw [hpt.2.2]
            refine ⟨fun hnone => absurd ?_ hd0, fun h => absurd h hd0⟩
            have hcard_pos : 0 < (U'.filter fun u => I.prec u v).card := by
              rw [← hinDeg_new v hvU', hpt.1]; omega
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hcard_pos
            have hu₀U' : u₀ ∈ U' := (Finset.mem_filter.mp hu₀).1
            have hu₀v : I.prec u₀ v := (Finset.mem_filter.mp hu₀).2
            have hu₀ne : u₀ ≠ j₀ := (Finset.mem_erase.mp hu₀U').1
            have hcov := hinv.inList_cover v hvU u₀ (Finset.mem_of_mem_erase hu₀U') hu₀v
            rcases hcov with hpar_eq | hu₀_in
            · rw [hpar] at hpar_eq; exact absurd (Option.some.inj hpar_eq).symm hu₀ne
            · exact absurd hu₀U' ((popUntilMem_spec U' (st.inList v)).2.2.2.2 hnone u₀ hu₀_in)
          · simp only [hpar, ↓reduceIte] at hpt
            rw [hpt.2.2, hinv.par_none_iff v hvU]
            omega
      · simp only [List.mem_finRange, hvU', hprec, and_false, ↓reduceIte] at hpt
        rw [hpt.1, hpt.2.2, hinv.par_none_iff v hvU]
    · dsimp only at hu
      have hvU : v ∈ st.U := Finset.mem_of_mem_erase hvU'
      have hpt := hupd_pt v
      by_cases hprec : I.prec j₀ v
      · simp only [List.mem_finRange, hvU', hprec, and_self, ↓reduceIte] at hpt
        by_cases hd0 : st.inDeg v - 1 = 0
        · simp only [hd0, ↓reduceIte] at hpt
          rw [hpt.2.2] at hu; cases hu
        · simp only [hd0, ↓reduceIte] at hpt
          by_cases hpar : st.par v = some j₀
          · simp only [hpar, ↓reduceIte] at hpt
            rw [hpt.2.2] at hu
            have hps := (popUntilMem_spec U' (st.inList v)).2.1 u hu
            exact ⟨hps.1, hinv.inList_prec v hvU u hps.2⟩
          · simp only [hpar, ↓reduceIte] at hpt
            rw [hpt.2.2] at hu
            have hps := hinv.par_some v hvU u hu
            have hune : u ≠ j₀ := fun h => hpar (h ▸ hu)
            exact ⟨Finset.mem_erase.mpr ⟨hune, hps.1⟩, hps.2⟩
      · simp only [List.mem_finRange, hvU', hprec, and_false, ↓reduceIte] at hpt
        rw [hpt.2.2] at hu
        have hps := hinv.par_some v hvU u hu
        have hune : u ≠ j₀ := fun h => hprec (h ▸ hps.2)
        exact ⟨Finset.mem_erase.mpr ⟨hune, hps.1⟩, hps.2⟩
    · dsimp only at hu
      have hvU : v ∈ st.U := Finset.mem_of_mem_erase hvU'
      have hpt := hupd_pt v
      by_cases hprec : I.prec j₀ v
      · simp only [List.mem_finRange, hvU', hprec, and_self, ↓reduceIte] at hpt
        by_cases hd0 : st.inDeg v - 1 = 0
        · simp only [hd0, ↓reduceIte] at hpt
          rw [hpt.2.1] at hu; exact hinv.inList_prec v hvU u hu
        · simp only [hd0, ↓reduceIte] at hpt
          by_cases hpar : st.par v = some j₀
          · simp only [hpar, ↓reduceIte] at hpt
            rw [hpt.2.1] at hu
            exact hinv.inList_prec v hvU u ((popUntilMem_spec U' (st.inList v)).2.2.1 u hu)
          · simp only [hpar, ↓reduceIte] at hpt
            rw [hpt.2.1] at hu; exact hinv.inList_prec v hvU u hu
      · simp only [List.mem_finRange, hvU', hprec, and_false, ↓reduceIte] at hpt
        rw [hpt.2.1] at hu; exact hinv.inList_prec v hvU u hu
    · dsimp only
      have hvU : v ∈ st.U := Finset.mem_of_mem_erase hvU'
      have huU : u ∈ st.U := Finset.mem_of_mem_erase huU'
      have hune : u ≠ j₀ := (Finset.mem_erase.mp huU').1
      have hcov := hinv.inList_cover v hvU u huU huv
      have hpt := hupd_pt v
      by_cases hprec : I.prec j₀ v
      · simp only [List.mem_finRange, hvU', hprec, and_self, ↓reduceIte] at hpt
        have hcard_pos : 0 < (U'.filter fun x => I.prec x v).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU', huv⟩⟩
        have hd0 : st.inDeg v - 1 ≠ 0 := by rw [← hpt.1, hinDeg_new v hvU']; omega
        simp only [hd0, ↓reduceIte] at hpt
        by_cases hpar : st.par v = some j₀
        · simp only [hpar, ↓reduceIte] at hpt
          rw [hpt.2.1, hpt.2.2]
          rcases hcov with hpeq | huin
          · rw [hpar] at hpeq; exact absurd (Option.some.inj hpeq).symm hune
          · exact (popUntilMem_spec U' (st.inList v)).2.2.2.1 u huin huU'
        · simp only [hpar, ↓reduceIte] at hpt
          rw [hpt.2.1, hpt.2.2]; exact hcov
      · simp only [List.mem_finRange, hvU', hprec, and_false, ↓reduceIte] at hpt
        rw [hpt.2.1, hpt.2.2]; exact hcov
    · cases a with
      | zero =>
        cases b with
        | zero => exact absurd hprec (I.prec_irrefl j₀)
        | succ b' =>
          exfalso
          have hb' : b' < st.revOrder.length := Nat.lt_of_succ_lt_succ hb
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hprec
          have hb_not : st.revOrder[b']'hb' ∉ st.U :=
            (hinv.revOrder_mem _).mp (List.getElem_mem hb')
          exact hb_not ((I.isUpwardClosed_iff.mp hinv.upward) hj₀U hprec)
      | succ a' =>
        cases b with
        | zero => exact Nat.zero_lt_succ a'
        | succ b' =>
          simp only [List.getElem_cons_succ] at hprec
          exact Nat.succ_lt_succ (hinv.revOrder_prec a' b' (Nat.lt_of_succ_lt_succ ha)
            (Nat.lt_of_succ_lt_succ hb) hprec)
    · cases k with
      | zero =>
        simp only [List.drop_zero, List.getElem_cons_zero, Function.update_self]
        have hnd' : (j₀ :: st.revOrder).Nodup :=
          List.nodup_cons.mpr ⟨fun h => (hinv.revOrder_mem j₀).mp h hj₀U, hinv.revOrder_nodup⟩
        have hto : (j₀ :: st.revOrder).toFinset = Finset.univ \ U' := by
          ext v
          simp only [List.mem_toFinset, List.mem_cons, Finset.mem_sdiff, Finset.mem_univ,
            true_and, U', Finset.mem_erase, not_and_or, not_not, hinv.revOrder_mem v]
        have hsum_eq : ((j₀ :: st.revOrder).map I.p).sum = ∑ x ∈ Finset.univ \ U', I.p x := by
          rw [← hto, List.sum_toFinset _ hnd']
        have hY'nn : 0 ≤ ∑ x ∈ U', Y' x := Finset.sum_nonneg fun x hx => by
          have hxU : x ∈ st.U := Finset.mem_of_mem_erase hx
          dsimp only [Y']; split_ifs
          · linarith [hinv.Y_nonneg x hxU, mul_nonneg (hr_nn x) hΔ0]
          · exact hinv.Y_nonneg x hxU
        linarith
      | succ k' =>
        have hk' : k' < st.revOrder.length := Nat.lt_of_succ_lt_succ hk
        simp only [List.drop_succ_cons, List.getElem_cons_succ]
        have hne_j₀ : st.revOrder[k']'hk' ≠ j₀ := fun h =>
          (hinv.revOrder_mem _).mp (List.getElem_mem hk') (h ▸ hj₀U)
        rw [Function.update_of_ne hne_j₀]
        exact hinv.prefix_p_le_virtComp k' hk'
  exact ⟨hinv', T, r, j₀, Δ, hT, hr_nn, hr_sum, hr_part, hj₀F, hΔ0, hspec.2.2.1, hspec.2.2.2.1,
    by rw [hst'_eq], by rw [hst'_eq], by rw [hst'_eq], by rw [hst'_eq], by rw [hst'_eq]⟩

private theorem alg3Loop_inv_and_virtComp_bound {n : ℕ} (I : SchedulingInstance (Fin n))
    [DecidableRel I.prec] {topo : List (Fin n)} (hnd : topo.Nodup) (hall : ∀ v : Fin n, v ∈ topo)
    (htopo : ∀ a b (ha : a < topo.length) (hb : b < topo.length), I.prec topo[a] topo[b] → a < b)
    (k : ℕ) :
    ∀ (st : Alg3State n), Alg3ForestInv I st → st.U.card = k →
      let fin := (alg3Loop I topo k st).ret
      Alg3ForestInv I fin ∧ fin.U = ∅ ∧
      (∀ v ∉ st.U, fin.virtComp v = st.virtComp v) ∧
      ∀ (ord : Fin n → ℕ),
        (∀ x ∈ st.U, ∀ y ∈ st.U, ord x = ord y → x = y) →
        (∀ x ∈ st.U, ∀ y ∈ st.U, I.prec x y → ord x < ord y) →
        ∑ j ∈ st.U, I.w j * (fin.virtComp j - st.t) ≤
          2 * ∑ j ∈ st.U, I.w j * ∑ x ∈ st.U with ord x ≤ ord j, (I.p x - st.Y x) := by
  induction k with
  | zero =>
    intro st hinv hcard
    have hU0 : st.U = ∅ := Finset.card_eq_zero.mp hcard
    simp only [alg3Loop_zero, TimeM.ret_pure, hU0, Finset.sum_empty, mul_zero]
    exact ⟨hinv, trivial, fun _ _ => trivial, fun _ _ _ => le_rfl⟩
  | succ k ih =>
    intro st hinv hcard
    have hne : st.U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hinv', T, r, j₀, Δ, hT, _, _, hr_part, hj₀F, hΔ0, hle_rem, heq_j₀,
      hU', ht', hY', hvC', _⟩ := alg3Step_spec I hnd hall htopo hinv hne
    set st' := (alg3Step I topo st).ret
    have hj₀U : j₀ ∈ st.U := I.available_subset st.U hj₀F
    have hcard' : st'.U.card = k := by rw [hU', Finset.card_erase_of_mem hj₀U, hcard]; omega
    obtain ⟨hinv_fin, hfin_U, hfin_pres, hfin_bound⟩ := ih st' hinv' hcard'
    have hloop_eq : (alg3Loop I topo (k + 1) st).ret = (alg3Loop I topo k st').ret := by
      rw [alg3Loop_succ, TimeM.ret_bind]
    rw [hloop_eq]
    set fin := (alg3Loop I topo k st').ret
    refine ⟨hinv_fin, hfin_U, fun v hv => ?_, fun ord hinj hord => ?_⟩
    · have hv' : v ∉ st'.U := by rw [hU']; intro h; exact hv (Finset.mem_of_mem_erase h)
      have hvne : v ≠ j₀ := fun h => hv (h ▸ hj₀U)
      rw [hfin_pres v hv', hvC', Function.update_of_ne hvne]
    · by_cases hw0 : I.subsetWeight st.U ≤ 0
      · have hwj0 : ∀ j ∈ st.U, I.w j = 0 := fun j hj => by
          have := I.subsetWeight_nonneg st.U
          have hsum0 : ∑ x ∈ st.U, I.w x = 0 := by rw [← I.subsetWeight_eq_sum]; linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => I.w_nonneg x).mp hsum0 j hj
        have hL : ∑ j ∈ st.U, I.w j * (fin.virtComp j - st.t) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hwj0 j hj, zero_mul]
        have hR : ∑ j ∈ st.U, I.w j * ∑ x ∈ st.U with ord x ≤ ord j, (I.p x - st.Y x) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hwj0 j hj, zero_mul]
        rw [hL, hR, mul_zero]
      · have hwpos : 0 < I.subsetWeight st.U := lt_of_not_ge hw0
        have hrateT := hr_part hwpos
        set rem : Fin n → ℝ := fun i => I.p i - st.Y i
        set rem' : Fin n → ℝ := fun i => I.p i - st'.Y i
        have hrem_nn : ∀ i ∈ st.U, 0 ≤ rem i := fun i hi => sub_nonneg.mpr (hinv.Y_le i hi)
        have hrem'_eq : ∀ i, rem' i = if i ∈ I.available st.U then rem i - r i * Δ else rem i := by
          intro i; dsimp only [rem', rem]; rw [hY']; dsimp only; split_ifs <;> ring
        have hj₀_fin : fin.virtComp j₀ = st.t + Δ := by
          rw [hfin_pres j₀ (by rw [hU']; simp), hvC', Function.update_self]
        have hLHS : ∑ j ∈ st.U, I.w j * (fin.virtComp j - st.t) =
            I.subsetWeight st.U * Δ + ∑ j ∈ st'.U, I.w j * (fin.virtComp j - st'.t) := by
          rw [← Finset.add_sum_erase _ _ hj₀U, hj₀_fin, add_sub_cancel_left]
          have hrest : ∑ j ∈ st.U.erase j₀, I.w j * (fin.virtComp j - st.t) =
              ∑ j ∈ st'.U, I.w j * Δ + ∑ j ∈ st'.U, I.w j * (fin.virtComp j - st'.t) := by
            rw [← hU', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ht']; ring
          rw [hrest]
          have hwsplit : I.subsetWeight st.U = I.w j₀ + ∑ j ∈ st'.U, I.w j := by
            rw [I.subsetWeight_eq_sum, hU']
            exact (Finset.add_sum_erase st.U I.w hj₀U).symm
          rw [hwsplit, add_mul, Finset.sum_mul]; ring
        have hord_reach : ∀ x ∈ st.U, ∀ y ∈ st.U, I.Reachable x y → ord x ≤ ord y := by
          intro x hx y hy hxy
          have hrel := I.reachable_iff.mp hxy; clear hxy
          induction hrel with
          | refl => exact le_rfl
          | @tail b c hab hbc ih' =>
            have hbU : b ∈ st.U :=
              SchedulingInstance.IsUpwardClosed.mem_of_reachable I hinv.upward hx
                (I.reachable_iff.mpr hab)
            exact (ih' hbU).trans (hord b hbU c hy hbc).le
        have hshorten_U' : ∀ j ∈ st'.U,
            (∑ x ∈ st.U with ord x ≤ ord j, rem x) - (∑ x ∈ st'.U with ord x ≤ ord j, rem' x) =
              ∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ := by
          intro j _
          have hdiff_k : ∀ x ∈ st.U,
              rem x - (if x = j₀ then 0 else rem' x) =
                if x ∈ I.available st.U then r x * Δ else 0 := by
            intro x _
            by_cases hxj₀ : x = j₀
            · rw [ite_eq_left hxj₀, hxj₀, ite_eq_left hj₀F, sub_zero]; exact heq_j₀.symm
            · rw [ite_eq_right hxj₀, hrem'_eq]; split_ifs <;> ring
          have hU'_eq : ∑ x ∈ st'.U with ord x ≤ ord j, rem' x =
              ∑ x ∈ st.U with ord x ≤ ord j, (if x = j₀ then 0 else rem' x) := by
            rw [hU', Finset.sum_filter, Finset.sum_filter]
            rw [← Finset.add_sum_erase st.U
              (fun x => if ord x ≤ ord j then (if x = j₀ then 0 else rem' x) else 0) hj₀U]
            rw [ite_eq_left rfl, ite_self, zero_add]
            exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.mem_erase.mp hx).1]
          rw [hU'_eq, ← Finset.sum_sub_distrib]
          calc ∑ x ∈ st.U with ord x ≤ ord j, (rem x - if x = j₀ then 0 else rem' x)
              = ∑ x ∈ st.U with ord x ≤ ord j, (if x ∈ I.available st.U then r x * Δ else 0) :=
                Finset.sum_congr rfl fun x hx => hdiff_k x (Finset.mem_filter.mp hx).1
            _ = ∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ := by
                rw [Finset.sum_filter, Finset.sum_filter]
                rw [← Finset.sum_subset (I.available_subset st.U) (fun x _ hxF => by simp [hxF])]
                exact Finset.sum_congr rfl fun x hxF => by simp [hxF]
        have hshorten_j₀ :
            ∑ x ∈ I.available st.U with ord x ≤ ord j₀, r x * Δ ≤
              ∑ x ∈ st.U with ord x ≤ ord j₀, rem x := by
          calc ∑ x ∈ I.available st.U with ord x ≤ ord j₀, r x * Δ
              ≤ ∑ x ∈ I.available st.U with ord x ≤ ord j₀, rem x :=
                Finset.sum_le_sum fun x hx => hle_rem x (Finset.mem_filter.mp hx).1
            _ ≤ ∑ x ∈ st.U with ord x ≤ ord j₀, rem x :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset_filter _ (I.available_subset st.U))
                  fun x hx _ => hrem_nn x (Finset.mem_filter.mp hx).1
        have hRHS_split :
            ∑ j ∈ st'.U, I.w j * (∑ x ∈ st'.U with ord x ≤ ord j, rem' x) +
              ∑ j ∈ st.U, I.w j * (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) ≤
            ∑ j ∈ st.U, I.w j * (∑ x ∈ st.U with ord x ≤ ord j, rem x) := by
          rw [← Finset.add_sum_erase st.U
            (fun j => I.w j * ∑ x ∈ st.U with ord x ≤ ord j, rem x) hj₀U]
          rw [← Finset.add_sum_erase st.U
            (fun j => I.w j * ∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) hj₀U]
          have hsum_eq : ∑ j ∈ st'.U, I.w j * (∑ x ∈ st'.U with ord x ≤ ord j, rem' x) +
              ∑ j ∈ st'.U, I.w j * (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) =
              ∑ j ∈ st'.U, I.w j * (∑ x ∈ st.U with ord x ≤ ord j, rem x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hsh := hshorten_U' j hj
            have hadd : (∑ x ∈ st'.U with ord x ≤ ord j, rem' x) +
                (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) =
                ∑ x ∈ st.U with ord x ≤ ord j, rem x := by linarith
            rw [← mul_add, hadd]
          rw [← hU']
          have hj₀_term := mul_le_mul_of_nonneg_left hshorten_j₀ (I.w_nonneg j₀)
          linarith
        have hshort_lb :
            (1 / 2 : ℝ) * I.subsetWeight st.U * Δ ≤
              ∑ j ∈ st.U, I.w j * (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) := by
          have hrew : ∑ j ∈ st.U, I.w j * (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) =
              (Δ / I.subsetWeight st.U) *
                ∑ i ∈ I.available st.U, ∑ j ∈ T i, I.w j *
                  (∑ x ∈ I.available st.U with ord x ≤ ord j, I.subsetWeight (T x)) := by
            have hbi : ∑ j ∈ st.U,
                I.w j * (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) =
                ∑ j ∈ (I.available st.U).biUnion T,
                  I.w j * (∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ) := by
              rw [hT.biUnion_eq]
            rw [hbi, Finset.sum_biUnion hT.pairwiseDisjoint, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hinner : ∑ x ∈ I.available st.U with ord x ≤ ord j, r x * Δ =
                (Δ / I.subsetWeight st.U) *
                  ∑ x ∈ I.available st.U with ord x ≤ ord j, I.subsetWeight (T x) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [hrateT x (Finset.mem_filter.mp hx).1]; ring
            rw [hinner]; ring
          have hstep_reach :
              ∑ i ∈ I.available st.U, I.subsetWeight (T i) *
                (∑ x ∈ I.available st.U with ord x ≤ ord i, I.subsetWeight (T x)) ≤
              ∑ i ∈ I.available st.U, ∑ j ∈ T i, I.w j *
                (∑ x ∈ I.available st.U with ord x ≤ ord j, I.subsetWeight (T x)) := by
            refine Finset.sum_le_sum fun i hiF => ?_
            rw [I.subsetWeight_eq_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun j hjTi => mul_le_mul_of_nonneg_left ?_ (I.w_nonneg j)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => I.subsetWeight_nonneg _
            intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            have hij := hT.reachable i hiF j hjTi
            have hord_ij :=
              hord_reach i (I.available_subset st.U hiF) j (hT.subset_U i hiF hjTi) hij
            exact ⟨hx.1, hx.2.trans hord_ij⟩
          have hquad := half_sq_sum_le_triangular_sum (I.available st.U)
            (fun i => I.subsetWeight (T i)) ord
            (fun x hx y hy => hinj x (I.available_subset st.U hx) y (I.available_subset st.U hy))
          rw [hT.sum_weights] at hquad
          rw [hrew]
          have hfac : 0 ≤ Δ / I.subsetWeight st.U := div_nonneg hΔ0 hwpos.le
          have hmul := mul_le_mul_of_nonneg_left (hquad.trans hstep_reach) hfac
          have hsimp : (Δ / I.subsetWeight st.U) * ((1 / 2 : ℝ) * I.subsetWeight st.U ^ 2) =
              (1 / 2 : ℝ) * I.subsetWeight st.U * Δ := by field_simp [hwpos.ne']
          linarith
        have hIH := hfin_bound ord
          (fun x hx y hy => hinj x (by rw [hU'] at hx; exact Finset.mem_of_mem_erase hx)
            y (by rw [hU'] at hy; exact Finset.mem_of_mem_erase hy))
          (fun x hx y hy => hord x (by rw [hU'] at hx; exact Finset.mem_of_mem_erase hx)
            y (by rw [hU'] at hy; exact Finset.mem_of_mem_erase hy))
        linarith

private theorem listScheduleOrder_spec {n : ℕ} (p : Fin n → ℝ) (L : List (Fin n)) (hnd : L.Nodup)
    (t₀ : ℝ) (C₀ : Fin n → ℝ) :
    ∀ k (hk : k < L.length),
      (listScheduleOrder p L t₀ C₀).ret L[k] = t₀ + ((L.take (k + 1)).map p).sum := by
  induction L generalizing t₀ C₀ with
  | nil => intro k hk; simp at hk
  | cons a rest ih =>
    intro k hk
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    rw [listScheduleOrder_cons, TimeM.ret_bind]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hpres : ∀ (M : List (Fin n)) (t : ℝ) (C : Fin n → ℝ), a ∉ M →
          (listScheduleOrder p M t C).ret a = C a := by
        intro M
        induction M with
        | nil => intro _ _ _; rw [listScheduleOrder_nil, TimeM.ret_pure]
        | cons b bs ihm =>
          intro t C hnot
          have hne : a ≠ b := fun h => hnot (h ▸ List.mem_cons_self)
          rw [listScheduleOrder_cons, TimeM.ret_bind]
          rw [ihm _ _ (fun h => hnot (List.mem_cons_of_mem b h)), Function.update_of_ne hne]
      rw [hpres rest _ _ ha_not, Function.update_self]
    | succ k' =>
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ih hnd_rest (t₀ + p a) (Function.update C₀ a (t₀ + p a)) k' (Nat.lt_of_succ_lt_succ hk)]
      ring

private theorem alg3_order_spec {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    let out := (alg3 I).ret
    out.order.Nodup ∧ out.order.length = n ∧ (∀ v : Fin n, v ∈ out.order) ∧
    (∀ a b (ha : a < out.order.length) (hb : b < out.order.length),
      I.prec out.order[a] out.order[b] → a < b) ∧
    (∀ k (hk : k < out.order.length),
      out.completion out.order[k] = ((out.order.take (k + 1)).map I.p).sum) ∧
    (∀ j : Fin n, out.completion j ≤ out.virtualCompletion j) := by
  have hts := kahnTopoSort_spec I
  have hloop := alg3Loop_inv_and_virtComp_bound I hts.1 hts.2.2.1 hts.2.2.2 n
    (alg3InitState I) (alg3InitState_inv I) (by rw [alg3InitState_U]; simp)
  set fin := (alg3Loop I (kahnTopoSort I).ret n (alg3InitState I)).ret
  have hfin_inv : Alg3ForestInv I fin := hloop.1
  have hfin_U : fin.U = ∅ := hloop.2.1
  have hrev_all : ∀ v : Fin n, v ∈ fin.revOrder := fun v =>
    (hfin_inv.revOrder_mem v).mpr (by rw [hfin_U]; exact Finset.notMem_empty v)
  have hrev_len : fin.revOrder.length = n := by
    have hto : fin.revOrder.toFinset = Finset.univ := by ext v; simp [hrev_all v]
    rw [← List.toFinset_card_of_nodup hfin_inv.revOrder_nodup, hto, Finset.card_univ,
      Fintype.card_fin]
  have hout_eq : (alg3 I).ret =
      ⟨fin.revOrder.reverse, fin.virtComp,
        (listScheduleOrder I.p fin.revOrder.reverse 0 (fun _ => 0)).ret⟩ := by
    exact alg3_ret I
  dsimp only
  rw [hout_eq]
  have hord_nd : fin.revOrder.reverse.Nodup := List.nodup_reverse.mpr hfin_inv.revOrder_nodup
  have hord_len : fin.revOrder.reverse.length = n := by simp [hrev_len]
  have hord_all : ∀ v : Fin n, v ∈ fin.revOrder.reverse := fun v =>
    List.mem_reverse.mpr (hrev_all v)
  have hcomp_eq : ∀ k (hk : k < fin.revOrder.reverse.length),
      (listScheduleOrder I.p fin.revOrder.reverse 0 (fun _ => 0)).ret fin.revOrder.reverse[k] =
        ((fin.revOrder.reverse.take (k + 1)).map I.p).sum := fun k hk => by
    simpa [zero_add] using
      listScheduleOrder_spec I.p fin.revOrder.reverse hord_nd 0 (fun _ => 0) k hk
  refine ⟨hord_nd, hord_len, hord_all, ?_, hcomp_eq, ?_⟩
  · intro a b ha hb hprec
    rw [List.length_reverse] at ha hb
    rw [List.getElem_reverse, List.getElem_reverse] at hprec
    have hlt := hfin_inv.revOrder_prec (fin.revOrder.length - 1 - a)
      (fin.revOrder.length - 1 - b) (by omega) (by omega) hprec
    omega
  · intro j
    dsimp only
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hord_all j)
    rw [← hget, hcomp_eq k hk]
    have hk' : k < fin.revOrder.length := by rwa [List.length_reverse] at hk
    have htake_eq : fin.revOrder.reverse.take (k + 1) =
        (fin.revOrder.drop (fin.revOrder.length - 1 - k)).reverse := by
      have h1 : fin.revOrder.length - (k + 1) = fin.revOrder.length - 1 - k := by omega
      rw [← h1, List.reverse_drop]
      congr 1; omega
    rw [htake_eq, List.map_reverse, List.sum_reverse, List.getElem_reverse]
    exact hfin_inv.prefix_p_le_virtComp (fin.revOrder.length - 1 - k) (by omega)

/-- Bijection `Fin (Fintype.card (Fin n)) ≃ Fin n` corresponding to repaired Algorithm 3's output
order. -/
noncomputable def alg3TopoEquiv {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    Fin (Fintype.card (Fin n)) ≃ Fin n := by
  have hspec := alg3_order_spec I
  let ord := (alg3 I).ret.order
  have hlen : ord.length = Fintype.card (Fin n) := by rw [hspec.2.1, Fintype.card_fin]
  have hf : Function.Bijective (fun k : Fin (Fintype.card (Fin n)) => ord[k.val]'(by omega)) := by
    refine ⟨fun a b h => ?_, fun j => ?_⟩
    · have := (List.Nodup.getElem_inj_iff hspec.1).mp h
      exact Fin.ext this
    · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hspec.2.2.1 j)
      exact ⟨⟨k, hlen ▸ hk⟩, hget⟩
  exact Equiv.ofBijective _ hf

theorem alg3TopoEquiv_isTopoOrder {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    I.IsTopoOrder (alg3TopoEquiv I) := by
  have hspec := alg3_order_spec I
  have hlen : (alg3 I).ret.order.length = Fintype.card (Fin n) := by
    rw [hspec.2.1, Fintype.card_fin]
  rw [I.isTopoOrder_iff]
  intro u v huv
  set σ := alg3TopoEquiv I
  have hu_lt : (σ.symm u).val < (alg3 I).ret.order.length := by rw [hlen]; exact (σ.symm u).isLt
  have hv_lt : (σ.symm v).val < (alg3 I).ret.order.length := by rw [hlen]; exact (σ.symm v).isLt
  have hu : (alg3 I).ret.order[(σ.symm u).val]'hu_lt = u := by
    change σ (σ.symm u) = u; exact σ.apply_symm_apply u
  have hv : (alg3 I).ret.order[(σ.symm v).val]'hv_lt = v := by
    change σ (σ.symm v) = v; exact σ.apply_symm_apply v
  have hlt := hspec.2.2.2.1 (σ.symm u).val (σ.symm v).val hu_lt hv_lt (by rwa [hu, hv])
  exact Fin.lt_def.mpr hlt

/-- Genuine feasible non-preemptive single-machine schedule produced by repaired Algorithm 3. -/
noncomputable def alg3Schedule {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    SingleMachineSchedule I :=
  I.topoOrderToSchedule zero_lt_one (alg3TopoEquiv I) (alg3TopoEquiv_isTopoOrder I)

/-- The completion times of `alg3Schedule I` agree identically with `(alg3 I).ret.completion`. -/
theorem alg3Schedule_completion {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (j : Fin n) :
    (alg3Schedule I).completion j = (alg3 I).ret.completion j := by
  have hspec := alg3_order_spec I
  set σ := alg3TopoEquiv I
  set ord := (alg3 I).ret.order
  have hlen : ord.length = Fintype.card (Fin n) := by rw [hspec.2.1, Fintype.card_fin]
  rw [alg3Schedule, SchedulingInstance.topoOrderToSchedule_completion, I.topoCompletion_eq_div,
    div_one]
  set k := (σ.symm j).val
  have hk : k < ord.length := hlen ▸ (σ.symm j).isLt
  have hget : ord[k] = j := by change σ (σ.symm j) = j; exact σ.apply_symm_apply j
  rw [← hget, hspec.2.2.2.2.1 k hk]
  have htake_nd : (ord.take (k + 1)).Nodup := hspec.1.take
  rw [← List.sum_toFinset _ htake_nd]
  refine Finset.sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [List.mem_toFinset]
    have ha_le : a.val ≤ k := by rw [hget] at ha; exact ha
    have ha_lt : a.val < (ord.take (k + 1)).length := by
      rw [List.length_take]; omega
    have hget_a : (ord.take (k + 1))[a.val] = σ a := by
      rw [List.getElem_take]; rfl
    exact hget_a ▸ List.getElem_mem ha_lt
  · intro a₁ _ a₂ _ h; exact σ.injective h
  · intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hm
    have hm_n : m < Fintype.card (Fin n) := by omega
    refine ⟨⟨m, hm_n⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hget]
      exact show m ≤ k by omega
    · rw [List.getElem_take] at hxm; exact hxm
  · intro a _; rfl

/-- **Corollary 5.1 (Approximation guarantee)** (`cor:clrv-single`, `arXiv:2309.12031`, Section 5):
Repaired Algorithm 3 produces a feasible non-preemptive single-machine schedule whose total weighted
completion time is at most `2` times that of any feasible (even preemptive) single-machine schedule
`S`, in `O(n²)` operations (`alg3_time_bound`). -/
theorem alg3_two_approx {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (S : SingleMachineSchedule I) :
    (alg3Schedule I).objective ≤ 2 * S.objective := by
  have hts := kahnTopoSort_spec I
  have hspec := alg3_order_spec I
  have hloop := alg3Loop_inv_and_virtComp_bound I hts.1 hts.2.2.1 hts.2.2.2 n
    (alg3InitState I) (alg3InitState_inv I) (by rw [alg3InitState_U]; simp)
  obtain ⟨σ, htopo, hle⟩ := I.exists_topoOrder_completion_le zero_lt_one S
  have hbound := hloop.2.2.2 (fun j => (σ.symm j).val)
    (fun x _ y _ h => σ.symm.injective (Fin.ext h))
    (fun x _ y _ h => SchedulingInstance.IsTopoOrder.prec_lt I htopo h)
  have hvirt_eq : ∀ j : Fin n,
      (alg3Loop I (kahnTopoSort I).ret n (alg3InitState I)).ret.virtComp j =
        (alg3 I).ret.virtualCompletion j := fun j => by rw [alg3_ret]
  have hbound' : ∑ j : Fin n, I.w j * (alg3 I).ret.virtualCompletion j ≤
      2 * ∑ j : Fin n, I.w j *
        (∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.p x) := by
    rw [show (alg3InitState I).U = Finset.univ from rfl,
      show (alg3InitState I).t = 0 from rfl,
      show (alg3InitState I).Y = fun _ => 0 from rfl] at hbound
    simpa only [sub_zero, hvirt_eq] using hbound
  have htopo_eq : ∀ j : Fin n,
      (∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.p x) =
        I.topoCompletion 1 σ j := by
    intro j
    rw [I.topoCompletion_eq_div, div_one]
    refine Finset.sum_bij (fun x _ => σ.symm x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Fin.le_iff_val_le_val.mpr hx
    · intro x₁ _ x₂ _ h; exact σ.symm.injective h
    · intro a ha
      refine ⟨σ a, ?_, σ.symm_apply_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using Fin.le_iff_val_le_val.mp ha
    · intro x _; simp
  calc (alg3Schedule I).objective
      = ∑ j : Fin n, I.w j * (alg3 I).ret.completion j := by
        rw [FeasibleSchedule.objective_eq_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [alg3Schedule_completion]
    _ ≤ ∑ j : Fin n, I.w j * (alg3 I).ret.virtualCompletion j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hspec.2.2.2.2.2 j) (I.w_nonneg j)
    _ ≤ 2 * ∑ j : Fin n, I.w j *
          (∑ x ∈ Finset.univ with (σ.symm x).val ≤ (σ.symm j).val, I.p x) := hbound'
    _ = 2 * I.weightedCompletionTime (I.topoCompletion 1 σ) := by
        rw [I.weightedCompletionTime_eq_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [htopo_eq j]
    _ ≤ 2 * S.objective := by
        have hS : I.weightedCompletionTime (I.topoCompletion 1 σ) ≤ S.objective := by
          rw [I.weightedCompletionTime_eq_sum, FeasibleSchedule.objective_eq_sum]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (I.w_nonneg j)
        linarith

end Corollary51

/-! ### Example 3 (`exa:clairvoyant-single`) -/

section Example3

private theorem example3_reach_of {I : SchedulingInstance (Fin 4)}
    (hprec : ∀ a b, I.prec a b ↔ a = 0 ∧ b = 1) (a b : Fin 4) :
    I.Reachable a b ↔ a = b ∨ (a = 0 ∧ b = 1) := by
  constructor
  · intro h
    have hrel := I.reachable_iff.mp h; clear h
    induction hrel with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
      rcases (hprec x y).mp hxy with ⟨rfl, rfl⟩
      rcases ih with rfl | ⟨rfl, h01⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h01 (by decide)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact I.reachable_refl _
    · exact I.reachable_of_prec ((hprec 0 1).mpr ⟨rfl, rfl⟩)

private theorem example3_step0_of (I : SchedulingInstance (Fin 4)) [DecidableRel I.prec]
    (hp : I.p 0 = 6 ∧ I.p 1 = 4 ∧ I.p 2 = 3 ∧ I.p 3 = 5)
    (hw : I.w 0 = 1 ∧ I.w 1 = 2 ∧ I.w 2 = 1 ∧ I.w 3 = 1)
    (hprec : ∀ a b, I.prec a b ↔ a = 0 ∧ b = 1)
    {topo : List (Fin 4)}
    (hts : topo.Nodup ∧ topo.length = 4 ∧ (∀ v : Fin 4, v ∈ topo) ∧
      ∀ a b (ha : a < topo.length) (hb : b < topo.length), I.prec topo[a] topo[b] → a < b) :
    let st1 := (alg3Step I topo (alg3InitState I)).ret
    Alg3ForestInv I st1 ∧ st1.U = {1, 2, 3} ∧
    st1.Y 1 = 0 ∧ st1.Y 2 = 2 ∧ st1.Y 3 = 2 ∧ st1.revOrder = [0] := by
  generalize hst0_def : alg3InitState I = st0
  have hst0_U : st0.U = Finset.univ := by rw [← hst0_def]; rfl
  have hst0_W : st0.W = 5 := by
    rw [← hst0_def]
    change I.subsetWeight Finset.univ = 5
    rw [I.subsetWeight_eq_sum, Fin.sum_univ_four, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]; norm_num
  have hst0_Y : ∀ x, st0.Y x = 0 := fun x => by rw [← hst0_def]; rfl
  have hst0_rev : st0.revOrder = [] := by rw [← hst0_def]; rfl
  have hF0 : I.available Finset.univ = {0, 2, 3} := by
    ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hprec]
  have hinv0 : Alg3ForestInv I st0 := hst0_def ▸ alg3InitState_inv I
  obtain ⟨hinv1, T0, r0, j0, Δ0, hT0, _, _, hr0_part, hj0F, _, hle0, heq0,
    hU1, _, hY1, _, hrev1⟩ := alg3Step_spec I hts.1 hts.2.2.1 hts.2.2.2 hinv0
      ⟨0, by rw [hst0_U]; exact Finset.mem_univ 0⟩
  generalize hst1_def : (alg3Step I topo st0).ret = st1 at hinv1 hU1 hY1 hrev1
  have hT0_mem : ∀ x : Fin 4,
      (x = 0 → x ∈ T0 0) ∧ (x = 1 → x ∈ T0 0) ∧ (x = 2 → x ∈ T0 2) ∧ (x = 3 → x ∈ T0 3) := by
    intro x
    have hxU : x ∈ st0.U := by rw [hst0_U]; exact Finset.mem_univ x
    rw [← hT0.biUnion_eq] at hxU
    obtain ⟨i, hiF, hxTi⟩ := Finset.mem_biUnion.mp hxU
    have hix := (example3_reach_of hprec i x).mp (hT0.reachable i hiF x hxTi)
    have hiF0 : i ∈ ({0, 2, 3} : Finset (Fin 4)) := by rwa [← hF0, ← hst0_U]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      rcases hix with rfl | ⟨_, h⟩
      · exact hxTi
      · exact absurd h (by decide)
    · rintro rfl
      rcases hix with rfl | ⟨rfl, _⟩
      · exact absurd hiF0 (by decide)
      · exact hxTi
    · rintro rfl
      rcases hix with rfl | ⟨_, h⟩
      · exact hxTi
      · exact absurd h (by decide)
    · rintro rfl
      rcases hix with rfl | ⟨_, h⟩
      · exact hxTi
      · exact absurd h (by decide)
  have hfw0_T : T0 0 = {0, 1} ∧ T0 2 = {2} ∧ T0 3 = {3} := by
    have h0 : (0 : Fin 4) ∈ T0 0 := (hT0_mem 0).1 rfl
    have h1 : (1 : Fin 4) ∈ T0 0 := (hT0_mem 1).2.1 rfl
    have h2 : (2 : Fin 4) ∈ T0 2 := (hT0_mem 2).2.2.1 rfl
    have h3 : (3 : Fin 4) ∈ T0 3 := (hT0_mem 3).2.2.2 rfl
    have hdisj := hT0.pairwiseDisjoint
    have hF0' : I.available st0.U = {0, 2, 3} := by rw [hst0_U, hF0]
    have hnot : ∀ a b x : Fin 4, a ∈ ({0, 2, 3} : Finset (Fin 4)) →
        b ∈ ({0, 2, 3} : Finset (Fin 4)) → a ≠ b → x ∈ T0 a → x ∉ T0 b :=
      fun a b x ha hb hab hxa hxb =>
        Finset.disjoint_left.mp (hdisj (hF0' ▸ ha) (hF0' ▸ hb) hab) hxa hxb
    refine ⟨?_, ?_, ?_⟩
    · ext x; fin_cases x
      · simp [h0]
      · simp [h1]
      · simpa using hnot 2 0 2 (by decide) (by decide) (by decide) h2
      · simpa using hnot 3 0 3 (by decide) (by decide) (by decide) h3
    · ext x; fin_cases x
      · simpa using hnot 0 2 0 (by decide) (by decide) (by decide) h0
      · simpa using hnot 0 2 1 (by decide) (by decide) (by decide) h1
      · simp [h2]
      · simpa using hnot 3 2 3 (by decide) (by decide) (by decide) h3
    · ext x; fin_cases x
      · simpa using hnot 0 3 0 (by decide) (by decide) (by decide) h0
      · simpa using hnot 0 3 1 (by decide) (by decide) (by decide) h1
      · simpa using hnot 2 3 2 (by decide) (by decide) (by decide) h2
      · simp [h3]
  have hr0_vals : r0 0 = 3 / 5 ∧ r0 2 = 1 / 5 ∧ r0 3 = 1 / 5 := by
    have hW5 : I.subsetWeight st0.U = 5 := by rw [← hinv0.W_eq, hst0_W]
    have hwpos : 0 < I.subsetWeight st0.U := by linarith
    have h0 := hr0_part hwpos 0 (by rw [hst0_U, hF0]; simp)
    have h2 := hr0_part hwpos 2 (by rw [hst0_U, hF0]; simp)
    have h3 := hr0_part hwpos 3 (by rw [hst0_U, hF0]; simp)
    rw [hW5, hfw0_T.1, I.subsetWeight_eq_sum] at h0
    rw [hW5, hfw0_T.2.1, I.subsetWeight_eq_sum] at h2
    rw [hW5, hfw0_T.2.2, I.subsetWeight_eq_sum] at h3
    simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.sum_singleton,
      hw.1, hw.2.1, hw.2.2.1, hw.2.2.2] at h0 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hj0_eq : j0 = 0 ∧ Δ0 = 10 := by
    have h0le := hle0 0 (by rw [hst0_U, hF0]; simp)
    have h2le := hle0 2 (by rw [hst0_U, hF0]; simp)
    have h3le := hle0 3 (by rw [hst0_U, hF0]; simp)
    simp only [hst0_Y, sub_zero, hr0_vals.1, hr0_vals.2.1, hr0_vals.2.2,
      hp.1, hp.2.2.1, hp.2.2.2] at h0le h2le h3le
    have hj0_mem : j0 ∈ ({0, 2, 3} : Finset (Fin 4)) := by rw [← hF0, ← hst0_U]; exact hj0F
    have h0eq : j0 = 0 := by
      rcases Finset.mem_insert.mp hj0_mem with h | h
      · exact h
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h, hr0_vals.2.1, hst0_Y, sub_zero, hp.2.2.1] at heq0; linarith
        · rw [Finset.mem_singleton.mp h, hr0_vals.2.2, hst0_Y, sub_zero, hp.2.2.2] at heq0
          linarith
    rw [h0eq, hr0_vals.1, hst0_Y, sub_zero, hp.1] at heq0
    exact ⟨h0eq, by linarith⟩
  have hU1_eq : st1.U = {1, 2, 3} := by
    rw [hU1, hj0_eq.1, hst0_U]; ext x; fin_cases x <;> simp
  have hY1_vals : st1.Y 1 = 0 ∧ st1.Y 2 = 2 ∧ st1.Y 3 = 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hY1]; simp [hst0_U, hF0, hst0_Y]
    · rw [hY1]; simp [hst0_U, hF0, hst0_Y, hr0_vals.2.1, hj0_eq.2]; norm_num
    · rw [hY1]; simp [hst0_U, hF0, hst0_Y, hr0_vals.2.2, hj0_eq.2]; norm_num
  have hrev1_eq : st1.revOrder = [0] := by rw [hrev1, hj0_eq.1, hst0_rev]
  exact ⟨hinv1, hU1_eq, hY1_vals.1, hY1_vals.2.1, hY1_vals.2.2, hrev1_eq⟩

private theorem example3_alg3_order_of (I : SchedulingInstance (Fin 4)) [DecidableRel I.prec]
    (hp : I.p 0 = 6 ∧ I.p 1 = 4 ∧ I.p 2 = 3 ∧ I.p 3 = 5)
    (hw : I.w 0 = 1 ∧ I.w 1 = 2 ∧ I.w 2 = 1 ∧ I.w 3 = 1)
    (hprec : ∀ a b, I.prec a b ↔ a = 0 ∧ b = 1) :
    (alg3 I).ret.order = [0, 2, 1, 3] := by
  generalize htopo_def : (kahnTopoSort I).ret = topo
  have hts : topo.Nodup ∧ topo.length = 4 ∧ (∀ v : Fin 4, v ∈ topo) ∧
      ∀ a b (ha : a < topo.length) (hb : b < topo.length), I.prec topo[a] topo[b] → a < b :=
    htopo_def ▸ kahnTopoSort_spec I
  have hs0 := example3_step0_of I hp hw hprec hts
  generalize hst0_def : alg3InitState I = st0
  generalize hst1_def : (alg3Step I topo st0).ret = st1
  have hstep1 : Alg3ForestInv I st1 ∧ st1.U = {1, 2, 3} ∧
      st1.Y 1 = 0 ∧ st1.Y 2 = 2 ∧ st1.Y 3 = 2 ∧ st1.revOrder = [0] := by
    rw [← hst1_def, ← hst0_def]; exact hs0
  rcases hstep1 with ⟨hinv1, hU1_eq, hY1_1, hY1_2, hY1_3, hrev1_eq⟩
  have hY1_vals : st1.Y 1 = 0 ∧ st1.Y 2 = 2 ∧ st1.Y 3 = 2 := ⟨hY1_1, hY1_2, hY1_3⟩
  have hF1 : I.available st1.U = {1, 2, 3} := by
    rw [hU1_eq]; ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hprec]
  obtain ⟨hinv2, T1, r1, j1, Δ1, hT1, _, _, hr1_part, hj1F, _, hle1, heq1,
    hU2, _, hY2, _, hrev2⟩ := alg3Step_spec I hts.1 hts.2.2.1 hts.2.2.2 hinv1
      ⟨1, by rw [hU1_eq]; simp⟩
  generalize hst2_def : (alg3Step I topo st1).ret = st2 at hinv2 hU2 hY2 hrev2
  have hT1_sing : ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)), T1 i = {i} := by
    intro i hi
    have hiF : i ∈ I.available st1.U := hF1 ▸ hi
    have hreach1 : ∀ a ∈ st1.U, ∀ b ∈ st1.U, I.Reachable a b → a = b := by
      intro a ha b _ hab
      rcases (example3_reach_of hprec a b).mp hab with h | ⟨rfl, rfl⟩
      · exact h
      · rw [hU1_eq] at ha; exact absurd ha (by decide)
    ext x; constructor
    · intro hx
      have heq := hreach1 i (I.available_subset st1.U hiF) x (hT1.subset_U i hiF hx)
        (hT1.reachable i hiF x hx)
      simp [heq]
    · intro hx; rw [Finset.mem_singleton.mp hx]
      have hiU : i ∈ st1.U := I.available_subset st1.U hiF
      rw [← hT1.biUnion_eq] at hiU
      obtain ⟨k, hkF, hik⟩ := Finset.mem_biUnion.mp hiU
      have heq := hreach1 k (I.available_subset st1.U hkF) i (hT1.subset_U k hkF hik)
        (hT1.reachable k hkF i hik)
      subst heq; exact hik
  have hr1_vals : r1 1 = 1 / 2 ∧ r1 2 = 1 / 4 ∧ r1 3 = 1 / 4 := by
    have hW1 : I.subsetWeight st1.U = 4 := by
      rw [I.subsetWeight_eq_sum, hU1_eq]
      simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), hw.2.1, hw.2.2.1, hw.2.2.2]
      norm_num
    have hwpos : 0 < I.subsetWeight st1.U := by linarith
    have h1 := hr1_part hwpos 1 (by rw [hF1]; simp)
    have h2 := hr1_part hwpos 2 (by rw [hF1]; simp)
    have h3 := hr1_part hwpos 3 (by rw [hF1]; simp)
    rw [hW1, hT1_sing 1 (by simp), I.subsetWeight_eq_sum, Finset.sum_singleton, hw.2.1] at h1
    rw [hW1, hT1_sing 2 (by simp), I.subsetWeight_eq_sum, Finset.sum_singleton, hw.2.2.1] at h2
    rw [hW1, hT1_sing 3 (by simp), I.subsetWeight_eq_sum, Finset.sum_singleton, hw.2.2.2] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hj1_eq : j1 = 2 ∧ Δ1 = 4 := by
    have h1le := hle1 1 (by rw [hF1]; simp)
    have h2le := hle1 2 (by rw [hF1]; simp)
    have h3le := hle1 3 (by rw [hF1]; simp)
    rw [hY1_vals.1, hr1_vals.1, hp.2.1] at h1le
    rw [hY1_vals.2.1, hr1_vals.2.1, hp.2.2.1] at h2le
    rw [hY1_vals.2.2, hr1_vals.2.2, hp.2.2.2] at h3le
    have hj1_mem : j1 ∈ ({1, 2, 3} : Finset (Fin 4)) := by rw [← hF1]; exact hj1F
    have h2eq : j1 = 2 := by
      rcases Finset.mem_insert.mp hj1_mem with h | h
      · rw [h, hY1_vals.1, hr1_vals.1, hp.2.1] at heq1; linarith
      · rcases Finset.mem_insert.mp h with h | h
        · exact h
        · rw [Finset.mem_singleton.mp h, hY1_vals.2.2, hr1_vals.2.2, hp.2.2.2] at heq1; linarith
    rw [h2eq, hY1_vals.2.1, hr1_vals.2.1, hp.2.2.1] at heq1
    exact ⟨h2eq, by linarith⟩
  have hU2_eq : st2.U = {1, 3} := by
    rw [hU2, hj1_eq.1, hU1_eq]; ext x; fin_cases x <;> simp
  have hF2 : I.available st2.U = {1, 3} := by
    rw [hU2_eq]; ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hprec]
  have hY2_vals : st2.Y 1 = 2 ∧ st2.Y 3 = 3 := by
    refine ⟨?_, ?_⟩
    · rw [hY2]; simp [hF1, hY1_vals.1, hr1_vals.1, hj1_eq.2]; norm_num
    · rw [hY2]; simp [hF1, hY1_vals.2.2, hr1_vals.2.2, hj1_eq.2]; norm_num
  obtain ⟨hinv3, T2, r2, j2, _, hT2, _, _, hr2_part, hj2F, _, hle2, heq2,
    hU3, _, _, _, hrev3⟩ := alg3Step_spec I hts.1 hts.2.2.1 hts.2.2.2 hinv2
      ⟨1, by rw [hU2_eq]; simp⟩
  generalize hst3_def : (alg3Step I topo st2).ret = st3 at hinv3 hU3 hrev3
  have hT2_sing : ∀ i ∈ ({1, 3} : Finset (Fin 4)), T2 i = {i} := by
    intro i hi
    have hiF : i ∈ I.available st2.U := hF2 ▸ hi
    have hreach2 : ∀ a ∈ st2.U, ∀ b ∈ st2.U, I.Reachable a b → a = b := by
      intro a ha b _ hab
      rcases (example3_reach_of hprec a b).mp hab with h | ⟨rfl, rfl⟩
      · exact h
      · rw [hU2_eq] at ha; exact absurd ha (by decide)
    ext x; constructor
    · intro hx
      have heq := hreach2 i (I.available_subset st2.U hiF) x (hT2.subset_U i hiF hx)
        (hT2.reachable i hiF x hx)
      simp [heq]
    · intro hx; rw [Finset.mem_singleton.mp hx]
      have hiU : i ∈ st2.U := I.available_subset st2.U hiF
      rw [← hT2.biUnion_eq] at hiU
      obtain ⟨k, hkF, hik⟩ := Finset.mem_biUnion.mp hiU
      have heq := hreach2 k (I.available_subset st2.U hkF) i (hT2.subset_U k hkF hik)
        (hT2.reachable k hkF i hik)
      subst heq; exact hik
  have hr2_vals : r2 1 = 2 / 3 ∧ r2 3 = 1 / 3 := by
    have hW2 : I.subsetWeight st2.U = 3 := by
      rw [I.subsetWeight_eq_sum, hU2_eq, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
        hw.2.1, hw.2.2.2]
      norm_num
    have hwpos : 0 < I.subsetWeight st2.U := by linarith
    have h1 := hr2_part hwpos 1 (by rw [hF2]; simp)
    have h3 := hr2_part hwpos 3 (by rw [hF2]; simp)
    rw [hW2, hT2_sing 1 (by simp), I.subsetWeight_eq_sum, Finset.sum_singleton, hw.2.1] at h1
    rw [hW2, hT2_sing 3 (by simp), I.subsetWeight_eq_sum, Finset.sum_singleton, hw.2.2.2] at h3
    exact ⟨by linarith, by linarith⟩
  have hj2_eq : j2 = 1 := by
    have h1le := hle2 1 (by rw [hF2]; simp)
    rw [hY2_vals.1, hr2_vals.1, hp.2.1] at h1le
    have hj2_mem : j2 ∈ ({1, 3} : Finset (Fin 4)) := by rw [← hF2]; exact hj2F
    rcases Finset.mem_insert.mp hj2_mem with h | h
    · exact h
    · rw [Finset.mem_singleton.mp h, hY2_vals.2, hr2_vals.2, hp.2.2.2] at heq2; linarith
  have hU3_eq : st3.U = {3} := by
    rw [hU3, hj2_eq, hU2_eq]; ext x; fin_cases x <;> simp
  have hF3 : I.available st3.U = {3} := by
    rw [hU3_eq]; ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hprec]
  obtain ⟨_, _, _, j3, _, _, _, _, _, hj3F, _, _, _, _, _, _, _, hrev4⟩ :=
    alg3Step_spec I hts.1 hts.2.2.1 hts.2.2.2 hinv3 ⟨3, by rw [hU3_eq]; simp⟩
  have hj3_eq : j3 = 3 := by rw [hF3, Finset.mem_singleton] at hj3F; exact hj3F
  have hl_succ : ∀ k s, (alg3Loop I topo (k + 1) s).ret =
      (alg3Loop I topo k (alg3Step I topo s).ret).ret := fun k s => by
    rw [alg3Loop_succ, TimeM.ret_bind]
  have hl_zero : ∀ s, (alg3Loop I topo 0 s).ret = s := fun _ => rfl
  have hrev_eq : (alg3Loop I topo 4 st0).ret.revOrder = [3, 1, 2, 0] := by
    rw [hl_succ 3 st0, hst1_def, hl_succ 2 st1, hst2_def, hl_succ 1 st2, hst3_def,
      hl_succ 0 st3, hl_zero, hrev4, hrev3, hrev2, hrev1_eq, hj3_eq, hj2_eq, hj1_eq.1]
  have halg_ord : (alg3 I).ret.order = (alg3Loop I topo 4 st0).ret.revOrder.reverse := by
    rw [alg3_ret, htopo_def, hst0_def]
  rw [halg_ord, hrev_eq]
  rfl

private theorem example3_opt_witness :
    ∃ S : SingleMachineSchedule example1Instance, S.objective = 56 := by
  let perm : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 0, 1, 3]
      invFun := ![1, 2, 0, 3]
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun x => by fin_cases x <;> rfl }
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
    (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv.trans perm
  have htopo_σ : example1Instance.IsTopoOrder σ := by
    rw [example1Instance.isTopoOrder_iff]
    intro u v huv
    rcases huv with ⟨rfl, rfl⟩
    decide
  refine ⟨example1Instance.topoOrderToSchedule zero_lt_one σ htopo_σ, ?_⟩
  rw [FeasibleSchedule.objective_eq_sum, SchedulingInstance.topoOrderToSchedule_completion]
  have hcomp_σ : ∀ k : Fin 4,
      example1Instance.topoCompletion 1 σ (perm k) =
        ∑ a : Fin 4 with a ≤ k, example1Instance.p (perm a) := by
    intro k
    rw [example1Instance.topoCompletion_eq_div, div_one]
    refine Finset.sum_bij (fun a _ => (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv a)
      ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply] at ha ⊢
      exact Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp ha)
    · intro a₁ _ a₂ _ h; exact (Fin.castOrderIso (Fintype.card_fin 4)).injective h
    · intro b hb
      refine ⟨(Fin.castOrderIso (Fintype.card_fin 4)).symm b, ?_,
        (Fin.castOrderIso (Fintype.card_fin 4)).apply_symm_apply b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply] at hb ⊢
      exact (Fin.castOrderIso (Fintype.card_fin 4)).symm.le_iff_le.mpr hb
    · intro a _; rfl
  rw [← Equiv.sum_comp perm, Fin.sum_univ_four]
  simp_rw [hcomp_σ]
  simp only [Finset.sum_filter, Fin.sum_univ_four, perm, Equiv.coe_fn_mk,
    example1Instance_p, example1Instance_w]
  norm_num

/-- **Example 3** (`exa:clairvoyant-single`, `arXiv:2309.12031`, lines 499–505):
On Example 1's instance (`p = (6, 4, 3, 5)`, `w = (1, 2, 1, 1)`, `0 → 1`),
1. Repaired Algorithm 3 outputs job order `[0, 2, 1, 3]` with non-preemptive completion times
   `(6, 13, 9, 18)` and objective `59`.
2. The feasible non-preemptive schedule `(2, 0, 1, 3)` achieves the strictly smaller
   objective `56`. -/
theorem example3_alg3 :
    (alg3 example1Instance).ret.order = [0, 2, 1, 3] ∧
    (alg3Schedule example1Instance).objective = 59 ∧
    ∃ S : SingleMachineSchedule example1Instance, S.objective = 56 := by
  have hp : example1Instance.p 0 = 6 ∧ example1Instance.p 1 = 4 ∧
      example1Instance.p 2 = 3 ∧ example1Instance.p 3 = 5 := by
    rw [example1Instance_p]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hw : example1Instance.w 0 = 1 ∧ example1Instance.w 1 = 2 ∧
      example1Instance.w 2 = 1 ∧ example1Instance.w 3 = 1 := by
    rw [example1Instance_w]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hord_eq : (alg3 example1Instance).ret.order = [0, 2, 1, 3] :=
    example3_alg3_order_of example1Instance hp hw (fun _ _ => Iff.rfl)
  have hobj59 : (alg3Schedule example1Instance).objective = 59 := by
    have hsp := alg3_order_spec example1Instance
    have hcomp_list := hsp.2.2.2.2.1
    rw [hord_eq] at hcomp_list
    have hc0 : (alg3 example1Instance).ret.completion 0 = 6 := by
      have h := hcomp_list 0 (by decide)
      simp only [List.getElem_cons_zero, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      linarith [hp.1]
    have hc2 : (alg3 example1Instance).ret.completion 2 = 9 := by
      have h := hcomp_list 1 (by decide)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      linarith [hp.1, hp.2.2.1]
    have hc1 : (alg3 example1Instance).ret.completion 1 = 13 := by
      have h := hcomp_list 2 (by decide)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      linarith [hp.1, hp.2.1, hp.2.2.1]
    have hc3 : (alg3 example1Instance).ret.completion 3 = 18 := by
      have h := hcomp_list 3 (by decide)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
      linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    rw [FeasibleSchedule.objective_eq_sum]
    simp_rw [alg3Schedule_completion]
    rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    norm_num
  exact ⟨hord_eq, hobj59, example3_opt_witness⟩

end Example3

end Papers.arxiv_2309_12031
