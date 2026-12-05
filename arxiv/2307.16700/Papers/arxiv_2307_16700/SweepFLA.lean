module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factors
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Relation
import Papers.arxiv_2307_16700.SweepDivisibility

/-!
# Sweeping `ForgettingLA` Prime-Power Divisibility Intersection

This module proves `fla_inter_len_repaired`, the sharp state-reuse construction for intersecting
any single-start single-accept `n`-state `1NFA` with `{ w | ℓ ∣ w.length }` using a sweeping
forgetting 1-limited automaton (`ForgettingLA`) with
`max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)` states (where `r = ℓ.primeFactors.card`).
This supplies the sharp repairs for Theorem 3 Item 2 (`th:Lnl-upperbound2`), Corollary 1
(`cor:Lnl-upperbound3`), Theorem 9 (`th:Jnl-LF`), and Corollary 3 (`cor:Jnl-LF`).

## Main results

- `fla_inter_len_repaired`: sweeping `ForgettingLA` (`NondetOnlyFirstSweep`, and deterministic
  whenever the first-sweep automaton is deterministic) accepting `{ w | w ∈ A.accepts ∧ ℓ ∣ |w| }`.
-/

public section

namespace Papers.arxiv_2307_16700

variable {α : Type*}

private lemma nfa_eval_append_singleton {Q : Type*} (A : NFA α Q) (u : List α) (a : α) :
    A.eval (u ++ [a]) = A.stepSet (A.eval u) a := by
  rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl

private theorem fla_inter_len_zero_factors {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (hr0 : (primePowerList ℓ).length = 0)
    (A : NFA α (Fin n)) (hstart : A.start = {⟨0, hn⟩}) (hacc : A.accept = {⟨0, hn⟩}) :
    ∃ (Q' : Type) (_ : Fintype Q') (M : ForgettingLA α Q'),
      Fintype.card Q' =
        max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2) ∧
      M.IsSweeping ∧
      M.NondetOnlyFirstSweep ∧
      ((∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic) ∧
      M.accepts = { w | w ∈ A.accepts ∧ ℓ ∣ w.length } := by
  classical
  have hr_eq : (primePowerList ℓ).length = ℓ.primeFactors.card := primePowerList_length ℓ
  have hsum_eq : (primePowerList ℓ).sum = primePowSum ℓ := primePowerList_sum ℓ
  have hpf0 : ℓ.primeFactors.card = 0 := hr_eq.symm.trans hr0
  have hsum0 : primePowSum ℓ = 0 := by
    have : primePowerList ℓ = [] := List.eq_nil_of_length_eq_zero hr0
    rw [← hsum_eq, this, List.sum_nil]
  let M : ForgettingLA α (Fin n) :=
    { start := ⟨0, hn⟩
      accept := {⟨0, hn⟩}
      δ := fun q s => match s with
        | .input a => { p | ∃ q' ∈ A.step q a, p = (q', .right) }
        | .rend => if q = ⟨0, hn⟩ then { (⟨0, hn⟩, .right) } else ∅
        | .lend => ∅
        | .forgot => ∅ }
  have hcard : Fintype.card (Fin n) =
      max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2) := by
    rw [Fintype.card_fin, hpf0, hsum0]; simp
  have hsweep : M.IsSweeping := by
    rw [ForgettingLA.isSweeping_iff]
    intro w c₁ c₂ c₃ d₁ d₂ _ h12 h23 _ _
    rw [ForgettingLA.stepDir_iff] at h12 h23
    have hd_right : ∀ (c c' : FConfig α (Fin n)) (d : Dir),
        (c'.state, d) ∈ M.δ c.state (c.tape c.pos) → d = .right := by
      intro c c' d hmem
      cases hsym : c.tape c.pos with
      | input a =>
        rw [hsym] at hmem; obtain ⟨_, _, heq⟩ := hmem; exact (Prod.mk.inj heq).2
      | rend =>
        rw [hsym] at hmem; dsimp only [M] at hmem; split_ifs at hmem
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem; exact hmem.2
        · exact hmem.elim
      | lend => rw [hsym] at hmem; exact hmem.elim
      | forgot => rw [hsym] at hmem; exact hmem.elim
    exact (hd_right _ _ _ h12.2.1).trans (hd_right _ _ _ h23.2.1).symm
  have hnondet : M.NondetOnlyFirstSweep := by
    rw [ForgettingLA.nondetOnlyFirstSweep_iff]
    intro w c₁ c₂ hinit hc1 h12 _
    have htp1 : c₁.tape = frozenTape w w.length := by
      rcases ForgettingLA.hasFrontier_iff.mp (ForgettingLA.hasFrontier_of_reaches hinit) with
        ⟨k, hkw, htp, hpk⟩ | ⟨hpos2, _⟩
      · have hkeq : k = w.length := by omega
        subst hkeq; exact htp
      · omega
    have htp2 : c₂.tape = frozenTape w w.length := by
      induction h12 with
      | refl => exact htp1
      | tail _ hst ih =>
        rw [ForgettingLA.step_iff] at hst
        obtain ⟨d, hsd⟩ := hst
        rw [ForgettingLA.stepDir_iff] at hsd
        rw [hsd.2.2.2, ih hsd.1]
        split_ifs with h1
        · exact frozenTape_update_of_le w h1.1 h1.2 h1.2
        · rfl
    rw [htp2]
    by_cases h0 : c₂.pos = 0
    · rw [h0, frozenTape_zero_pos]; exact Set.subsingleton_empty
    · by_cases hle : c₂.pos ≤ w.length
      · rw [frozenTape_of_le w (by omega) hle hle]; exact Set.subsingleton_empty
      · rw [frozenTape_rend w w.length (by omega)]
        dsimp only [M]; split_ifs
        · exact Set.subsingleton_singleton
        · exact Set.subsingleton_empty
  have hdet : (∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic := by
    intro hAdet
    rw [ForgettingLA.isDeterministic_iff]
    intro q s
    cases s with
    | input a =>
      rintro ⟨q₁, d₁⟩ ⟨q₁', h1, heq1⟩ ⟨q₂, d₂⟩ ⟨q₂', h2, heq2⟩
      rw [heq1, heq2, hAdet q a h1 h2]
    | rend =>
      dsimp only [M]; split_ifs
      · exact Set.subsingleton_singleton
      · exact Set.subsingleton_empty
    | lend => exact Set.subsingleton_empty
    | forgot => exact Set.subsingleton_empty
  have hℓ1 : ℓ = 1 := by
    have hpf : ℓ.primeFactors = ∅ := Finset.card_eq_zero.mp hpf0
    have hprod := Nat.prod_factorization_pow_eq_self hℓ.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors, hpf, Finset.prod_empty] at hprod
    exact hprod.symm
  have hacc_eq : M.accepts = { w | w ∈ A.accepts ∧ ℓ ∣ w.length } := by
    ext w
    rw [ForgettingLA.mem_accepts]
    change (∃ c, M.Reaches w (M.initCfg w) c ∧ M.IsAccepting w c) ↔ w ∈ A.accepts ∧ ℓ ∣ w.length
    rw [NFA.mem_accepts, hacc]
    simp only [hℓ1, one_dvd, and_true, Set.mem_singleton_iff, exists_eq_left]
    have hfirst_inv : ∀ (T : ℕ) (run : M.Run w T),
        run.cfg 0 = M.initCfg w →
        (∀ s : Fin T, (run.cfg s.castSucc).pos ≤ w.length) →
        ∀ t (ht : t ≤ T), t ≤ w.length ∧
          ∃ q : Fin n, run.cfg ⟨t, Nat.lt_succ_of_le ht⟩ = ⟨q, t + 1, frozenTape w t⟩ ∧
            q ∈ A.eval (w.take t) := by
      intro T run h0 hstay t
      induction t with
      | zero =>
        intro _
        refine ⟨Nat.zero_le _, ⟨0, hn⟩, ?_, ?_⟩
        · rw [show run.cfg ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ = M.initCfg w from h0]
          exact FConfig.ext (ForgettingLA.initCfg_state M w) (ForgettingLA.initCfg_pos M w)
            ((ForgettingLA.initCfg_tape M w).trans (initTape_eq_frozenTape_zero w))
        · simp [NFA.eval, hstart]
      | succ t iht =>
        intro ht
        obtain ⟨htw, q, hcfg_t, hq_eval⟩ := iht (by omega)
        have hpos_le : (run.cfg (⟨t, by omega⟩ : Fin T).castSucc).pos ≤ w.length :=
          hstay ⟨t, by omega⟩
        change (run.cfg ⟨t, by omega⟩).pos ≤ w.length at hpos_le
        rw [hcfg_t] at hpos_le; dsimp only at hpos_le
        have hstep := ForgettingLA.step_iff.mp (run.step_valid ⟨t, by omega⟩)
        obtain ⟨d, hsd⟩ := hstep
        rw [ForgettingLA.stepDir_iff] at hsd
        obtain ⟨-, hδ, hmv, hupd⟩ := hsd
        have hcfg_cast : run.cfg (⟨t, by omega⟩ : Fin T).castSucc = ⟨q, t + 1, frozenTape w t⟩ :=
          hcfg_t
        rw [hcfg_cast] at hδ hmv hupd
        dsimp only at hδ hmv hupd
        rw [frozenTape_of_gt w hpos_le (by omega)] at hδ
        obtain ⟨q', hq'_step, heq⟩ := hδ
        have hst_eq : (run.cfg (⟨t, by omega⟩ : Fin T).succ).state = q' := (Prod.mk.inj heq).1
        have hd_eq : d = .right := (Prod.mk.inj heq).2
        subst hd_eq
        dsimp only at hmv
        rw [ite_eq_left ⟨by omega, hpos_le⟩, frozenTape_update_succ w (by omega)] at hupd
        refine ⟨hpos_le, q', FConfig.ext hst_eq hmv hupd, ?_⟩
        have htake : w.take (t + 1) = w.take t ++ [w[t]'(by omega)] :=
          List.take_succ_eq_append_getElem hpos_le
        rw [htake, nfa_eval_append_singleton, NFA.mem_stepSet]
        exact ⟨q, hq_eval, hq'_step⟩
    constructor
    · rintro ⟨c, hreach, hacc_c⟩
      obtain ⟨T, run, hr0, hrlast⟩ := ForgettingLA.reaches_iff_exists_run.mp hreach
      have hacc_pos : c.pos = w.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
      have hstart_pos : (run.cfg 0).pos ≤ w.length + 1 := by
        rw [hr0, ForgettingLA.initCfg_pos]; omega
      have hend_pos : w.length + 1 ≤ (run.cfg (Fin.last T)).pos := by
        rw [hrlast, hacc_pos]; omega
      obtain ⟨t₀, ht₀_pos, ht₀_stay⟩ := run.exists_first_reach hstart_pos hend_pos
      let r_pref : M.Run w t₀.val :=
        ⟨fun i => run.cfg ⟨i.val, by omega⟩, fun s => run.step_valid ⟨s.val, by omega⟩⟩
      have hinv := hfirst_inv t₀.val r_pref hr0
        (fun s => ht₀_stay ⟨s.val, by omega⟩ s.isLt) t₀.val le_rfl
      obtain ⟨ht0w, q, hcfg0, hq_eval⟩ := hinv
      have hcfg0' : run.cfg t₀ = ⟨q, t₀.val + 1, frozenTape w t₀.val⟩ := hcfg0
      have ht0_eq : t₀.val = w.length := by
        have := congrArg FConfig.pos hcfg0'; dsimp only at this; rw [ht₀_pos] at this; omega
      have hlt_T : t₀.val < T := by
        by_contra hge
        have hlast_eq : t₀ = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
        rw [hlast_eq, hrlast, hacc_pos] at ht₀_pos; omega
      obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t₀.val, hlt_T⟩)
      rw [ForgettingLA.stepDir_iff] at hsd
      have hδ := hsd.2.1
      have hcast : run.cfg (⟨t₀.val, hlt_T⟩ : Fin T).castSucc =
          ⟨q, w.length + 1, frozenTape w w.length⟩ := by
        change run.cfg t₀ = _; rw [hcfg0', ht0_eq]
      rw [hcast] at hδ; dsimp only at hδ
      rw [frozenTape_rend w w.length (by omega)] at hδ
      dsimp only [M] at hδ; split_ifs at hδ with hq0
      · rw [ht0_eq, List.take_length, hq0] at hq_eval
        exact hq_eval
      · exact hδ.elim
    · intro hmem
      have hA_eval : ⟨0, hn⟩ ∈ A.eval (w.take w.length) := by simpa [NFA.eval] using hmem
      obtain ⟨seq, h0, hlast, hvalid⟩ :=
        (nfa_eval_eq_of_singleton_start hn hstart w w.length le_rfl ⟨0, hn⟩).mp hA_eval
      have hreach_k : ∀ j (hj : j ≤ w.length),
          M.Reaches w (M.initCfg w) ⟨seq ⟨j, by omega⟩, j + 1, frozenTape w j⟩ := by
        intro j
        induction j with
        | zero =>
          intro _
          have hinit_eq : (⟨seq ⟨0, by omega⟩, 0 + 1, frozenTape w 0⟩ : FConfig α (Fin n)) =
              M.initCfg w :=
            FConfig.ext (h0.trans (ForgettingLA.initCfg_state M w).symm)
              (ForgettingLA.initCfg_pos M w).symm
              ((initTape_eq_frozenTape_zero w).symm.trans (ForgettingLA.initCfg_tape M w).symm)
          rw [hinit_eq]
        | succ j ihj =>
          intro hj
          refine .tail (ihj (by omega)) (ForgettingLA.step_iff.mpr
            ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
          · dsimp only; rw [frozenTape_of_gt w (by omega) (by omega)]
            exact ⟨seq ⟨j + 1, by omega⟩, hvalid ⟨j, by omega⟩, rfl⟩
          · dsimp only
            rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ w (by omega)]
      have hr := hreach_k w.length le_rfl
      have hlast' : seq ⟨w.length, by omega⟩ = ⟨0, hn⟩ := hlast
      rw [hlast'] at hr
      refine ⟨⟨⟨0, hn⟩, w.length + 2, frozenTape w w.length⟩,
        hr.tail (ForgettingLA.step_iff.mpr
          ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl, ?_⟩⟩),
        ForgettingLA.isAccepting_iff.mpr ⟨rfl, rfl⟩⟩
      · dsimp only; rw [frozenTape_rend w w.length (by omega)]; simp [M]
      · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))]
  exact ⟨Fin n, inferInstance, M, hcard, hsweep, hnondet, hdet, hacc_eq⟩

/-! ### Modular construction for `0 < (primePowerList ℓ).length` -/

private def sweepCard (n ℓ : ℕ) : ℕ :=
  max (n + ((primePowerList ℓ).length + 1) / 2)
    ((primePowerList ℓ).sum + (primePowerList ℓ).length % 2)

private lemma sweepCard_eq (n ℓ : ℕ) :
    sweepCard n ℓ =
      max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2) := by
  simp only [sweepCard, primePowerList_length, primePowerList_sum]

private def sweepIsLRAcc {ds : List ℕ} (z : SweepTailState ds) : Prop :=
  match z with
  | .inl ⟨i, j⟩ => i.val % 2 = 1 ∧ j.val = 0
  | .inr _ => True

private def sweepZeroFin {ℓ : ℕ} (i : Fin (primePowerList ℓ).length) :
    Fin (primePowerList ℓ)[i.val] :=
  ⟨0, lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt))⟩

private def sweepNextMod {ℓ : ℕ} (i : Fin (primePowerList ℓ).length)
    (j : Fin (primePowerList ℓ)[i.val]) : Fin (primePowerList ℓ)[i.val] :=
  ⟨(j.val + 1) % (primePowerList ℓ)[i.val],
    Nat.mod_lt _ (lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt)))⟩

private def sweepInitRL {ℓ : ℕ} (hr_pos : 0 < (primePowerList ℓ).length) :
    SweepTailState (primePowerList ℓ) :=
  .inl ⟨⟨0, hr_pos⟩, sweepZeroFin ⟨0, hr_pos⟩⟩

private theorem exists_sweepEnc {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) :
    ∃ encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ),
      Function.Injective encFun ∧
      encFun (sweepInitRL hr_pos) = ⟨0, by dsimp only [sweepCard]; omega⟩ ∧
      (∀ z, sweepIsLRAcc z → n ≤ (encFun z).val) := by
  classical
  let ds := primePowerList ℓ
  let r := ds.length
  let K := (r + 1) / 2
  let M_card := sweepCard n ℓ
  have hM_ge_n : n + K ≤ M_card := le_max_left _ _
  have hM_ge_tail : ds.sum + r % 2 ≤ M_card := le_max_right _ _
  let initRL : SweepTailState ds := sweepInitRL hr_pos
  let lrAccEquiv : Fin K ≃ { z : SweepTailState ds // sweepIsLRAcc z } :=
    { toFun := fun t =>
        if h : 2 * t.val + 1 < r then
          ⟨.inl ⟨⟨2 * t.val + 1, h⟩, sweepZeroFin ⟨2 * t.val + 1, h⟩⟩,
            ⟨by dsimp only; omega, rfl⟩⟩
        else
          ⟨.inr ⟨0, by have ht := t.isLt; dsimp only [K] at ht; omega⟩, trivial⟩
      invFun := fun x => match x.1 with
        | .inl ⟨i, _⟩ => ⟨i.val / 2, by have hi := i.isLt; dsimp only [K]; omega⟩
        | .inr k => ⟨r / 2, by have hk := k.isLt; dsimp only [K]; omega⟩
      left_inv := fun t => by
        dsimp only
        by_cases h : 2 * t.val + 1 < r
        · rw [dite_eq_left h]; apply Fin.ext; dsimp only; omega
        · rw [dite_eq_right h]; have ht := t.isLt; dsimp only [K] at ht
          apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨z, hz⟩ => by
        cases z with
        | inl ij =>
          rcases ij with ⟨i, j⟩
          dsimp only [sweepIsLRAcc] at hz
          have hlt : 2 * (i.val / 2) + 1 < r := by omega
          apply Subtype.ext; dsimp only
          rw [dite_eq_left hlt]
          dsimp only; congr 1
          have hi_eq : (⟨2 * (i.val / 2) + 1, hlt⟩ : Fin ds.length) = i :=
            Fin.ext (by dsimp only; omega)
          generalize (⟨2 * (i.val / 2) + 1, hlt⟩ : Fin ds.length) = i' at hi_eq ⊢
          subst hi_eq
          congr 1; exact Fin.ext (by simp [sweepZeroFin, hz.2])
        | inr k =>
          have hnot : ¬ 2 * (r / 2) + 1 < r := by omega
          apply Subtype.ext; dsimp only
          rw [dite_eq_right hnot]
          dsimp only; congr 1; apply Fin.ext; have := k.isLt; omega }
  have hnot_initRL_acc : ¬ sweepIsLRAcc initRL := by
    simp [initRL, sweepInitRL, sweepIsLRAcc]
  let SRest := { z : SweepTailState ds // z ≠ initRL ∧ ¬ sweepIsLRAcc z }
  let TRest := { q : Fin M_card // q.val ≠ 0 ∧ ¬ (n ≤ q.val ∧ q.val < n + K) }
  have hcard_SRest : Fintype.card SRest = ds.sum + r % 2 - 1 - K := by
    have h1 := Fintype.card_subtype_compl (fun z : SweepTailState ds => z = initRL ∨ sweepIsLRAcc z)
    have hle := Fintype.card_subtype_le (fun z : SweepTailState ds => z = initRL ∨ sweepIsLRAcc z)
    have heq : Fintype.card SRest =
        Fintype.card { z : SweepTailState ds // ¬ (z = initRL ∨ sweepIsLRAcc z) } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun z => by tauto)
    have hdisj : Fintype.card { z : SweepTailState ds // z = initRL ∨ sweepIsLRAcc z } = 1 + K := by
      let e : Unit ⊕ Fin K ≃ { z : SweepTailState ds // z = initRL ∨ sweepIsLRAcc z } :=
        { toFun := fun x => match x with
            | .inl () => ⟨initRL, Or.inl rfl⟩
            | .inr t => ⟨(lrAccEquiv t).val, Or.inr (lrAccEquiv t).property⟩
          invFun := fun ⟨z, hz⟩ =>
            if h0 : z = initRL then .inl ()
            else .inr (lrAccEquiv.symm ⟨z, hz.resolve_left h0⟩)
          left_inv := fun x => by
            cases x with
            | inl u => cases u; simp
            | inr t =>
              have hne : (lrAccEquiv t).val ≠ initRL := fun h =>
                hnot_initRL_acc (h ▸ (lrAccEquiv t).property)
              simp [hne]
          right_inv := fun ⟨z, hz⟩ => by
            by_cases h0 : z = initRL
            · subst h0; simp
            · simp [h0] }
      rw [← Fintype.card_congr e]; simp
    rw [card_sweepTailState] at h1 hle
    omega
  have hcard_TRest : Fintype.card TRest = M_card - 1 - K := by
    have h1 := Fintype.card_subtype_compl
      (fun q : Fin M_card => q.val = 0 ∨ (n ≤ q.val ∧ q.val < n + K))
    have hle := Fintype.card_subtype_le
      (fun q : Fin M_card => q.val = 0 ∨ (n ≤ q.val ∧ q.val < n + K))
    have heq : Fintype.card TRest =
        Fintype.card { q : Fin M_card // ¬ (q.val = 0 ∨ (n ≤ q.val ∧ q.val < n + K)) } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun q => by tauto)
    have hdisj :
        Fintype.card { q : Fin M_card // q.val = 0 ∨ (n ≤ q.val ∧ q.val < n + K) } = 1 + K := by
      let e : Unit ⊕ Fin K ≃
          { q : Fin M_card // q.val = 0 ∨ (n ≤ q.val ∧ q.val < n + K) } :=
        { toFun := fun x => match x with
            | .inl () => ⟨⟨0, by omega⟩, Or.inl rfl⟩
            | .inr t => ⟨⟨n + t.val, by have := t.isLt; omega⟩,
                Or.inr ⟨by dsimp only; omega, by have := t.isLt; dsimp only; omega⟩⟩
          invFun := fun ⟨q, hq⟩ =>
            if h0 : q.val = 0 then .inl ()
            else .inr ⟨q.val - n, by have := hq.resolve_left h0; omega⟩
          left_inv := fun x => by
            cases x with
            | inl u => cases u; simp
            | inr t =>
              have hne : n + t.val ≠ 0 := by omega
              simp only [hne, ↓reduceDIte]
              congr 1; apply Fin.ext; simp
          right_inv := fun ⟨q, hq⟩ => by
            by_cases h0 : q.val = 0
            · apply Subtype.ext; simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
            · have h2 := hq.resolve_left h0
              apply Subtype.ext; simp only [h0, ↓reduceDIte]; apply Fin.ext; dsimp only; omega }
      rw [← Fintype.card_congr e]; simp
    rw [Fintype.card_fin] at h1 hle
    omega
  let restEmb : SRest ↪ TRest := embeddingOfCardLe (by omega)
  let encFun : SweepTailState ds → Fin M_card := fun z =>
    if h0 : z = initRL then ⟨0, by omega⟩
    else if ha : sweepIsLRAcc z then ⟨n + (lrAccEquiv.symm ⟨z, ha⟩).val, by omega⟩
    else (restEmb ⟨z, h0, ha⟩).val
  refine ⟨encFun, ?_, by simp [encFun, initRL], ?_⟩
  · intro z₁ z₂ heq
    unfold encFun at heq
    split_ifs at heq with h10 h20 h2a h1a h20' h2a' h20'' h2a''
    · exact h10.trans h20.symm
    · have := congrArg Fin.val heq; dsimp only at this; omega
    · have h := (restEmb ⟨z₂, h20, h2a⟩).property.1
      rw [← heq] at h; exact (h rfl).elim
    · have := congrArg Fin.val heq; dsimp only at this; omega
    · have hval : (lrAccEquiv.symm ⟨z₁, h1a⟩).val = (lrAccEquiv.symm ⟨z₂, h2a'⟩).val := by
        have := congrArg Fin.val heq; dsimp only at this; omega
      exact congrArg Subtype.val (lrAccEquiv.symm.injective (Fin.ext hval))
    · have h := (restEmb ⟨z₂, h20', h2a'⟩).property.2
      rw [← heq] at h
      exact (h ⟨by dsimp only; omega,
        by have := (lrAccEquiv.symm ⟨z₁, h1a⟩).isLt; dsimp only; omega⟩).elim
    · have h := (restEmb ⟨z₁, h10, h1a⟩).property.1
      rw [heq] at h; exact (h rfl).elim
    · have h := (restEmb ⟨z₁, h10, h1a⟩).property.2
      rw [heq] at h
      exact (h ⟨by dsimp only; omega,
        by have := (lrAccEquiv.symm ⟨z₂, h2a''⟩).isLt; dsimp only; omega⟩).elim
    · exact congrArg Subtype.val (restEmb.injective (Subtype.ext heq))
  · intro z hz
    have hne : z ≠ initRL := fun h => hnot_initRL_acc (h ▸ hz)
    simp only [encFun, hne, hz, ↓reduceDIte]
    omega

private def sweepTailDelta (ℓ : ℕ) (z : SweepTailState (primePowerList ℓ))
    (sym : WorkSym α) : Set (SweepTailState (primePowerList ℓ) × Dir) :=
  match z, sym with
  | .inl ⟨i, j⟩, .forgot =>
    if i.val % 2 = 0 then { (.inl ⟨i, sweepNextMod i j⟩, .left) }
    else { (.inl ⟨i, sweepNextMod i j⟩, .right) }
  | .inl ⟨i, j⟩, .lend =>
    if hcond : i.val % 2 = 0 ∧ j.val = 0 then
      if hnext : i.val + 1 < (primePowerList ℓ).length then
        { (.inl ⟨⟨i.val + 1, hnext⟩, sweepZeroFin ⟨i.val + 1, hnext⟩⟩, .right) }
      else
        { (.inr ⟨0, by have := i.isLt; have := hcond.1; omega⟩, .right) }
    else ∅
  | .inl ⟨i, j⟩, .rend =>
    if i.val % 2 = 1 ∧ j.val = 0 then
      if hnext : i.val + 1 < (primePowerList ℓ).length then
        { (.inl ⟨⟨i.val + 1, hnext⟩, sweepZeroFin ⟨i.val + 1, hnext⟩⟩, .left) }
      else
        { (.inl ⟨i, j⟩, .right) }
    else ∅
  | .inr k, .forgot => { (.inr k, .right) }
  | .inr k, .rend => { (.inr k, .right) }
  | _, _ => ∅

private lemma sweepTailDelta_rend_isAcc {ℓ : ℕ} (z : SweepTailState (primePowerList ℓ))
    (p : SweepTailState (primePowerList ℓ) × Dir) (hp : p ∈ sweepTailDelta (α := α) ℓ z .rend) :
    sweepIsLRAcc z := by
  cases z with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    dsimp only [sweepTailDelta] at hp
    split_ifs at hp with hcond _
    · exact hcond
    · exact hcond
    · exact hp.elim
  | inr _ => trivial

private lemma sweepTailDelta_subsingleton {ℓ : ℕ} (z : SweepTailState (primePowerList ℓ))
    (sym : WorkSym α) : (sweepTailDelta ℓ z sym).Subsingleton := by
  cases z with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    cases sym <;> dsimp only [sweepTailDelta] <;> (try split_ifs) <;>
      first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  | inr k =>
    cases sym <;> dsimp only [sweepTailDelta] <;>
      first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty

private def sweepFLA {n ℓ : ℕ} (hn : 0 < n) (hr_pos : 0 < (primePowerList ℓ).length)
    (A : NFA α (Fin n)) (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ)) :
    ForgettingLA α (Fin (sweepCard n ℓ)) :=
  have hM_ge_n : n + ((primePowerList ℓ).length + 1) / 2 ≤ sweepCard n ℓ := le_max_left _ _
  { start := ⟨0, by omega⟩
    accept := { q | ∃ z, encFun z = q ∧
      match z with
      | .inl ⟨i, j⟩ => i.val + 1 = (primePowerList ℓ).length ∧ i.val % 2 = 1 ∧ j.val = 0
      | .inr _ => True }
    δ := fun q sym => match sym with
      | .input a =>
        if hq : q.val < n then
          { p | ∃ q' ∈ A.step ⟨q.val, hq⟩ a, p = (⟨q'.val, by omega⟩, .right) }
        else ∅
      | .forgot =>
        { p | ∃ z z' d, encFun z = q ∧ (z', d) ∈ sweepTailDelta (α := α) ℓ z .forgot ∧
            p = (encFun z', d) }
      | .lend =>
        { p | ∃ z z' d, encFun z = q ∧ (z', d) ∈ sweepTailDelta (α := α) ℓ z .lend ∧
            p = (encFun z', d) }
      | .rend =>
        if q.val = 0 then { (encFun (sweepInitRL hr_pos), .left) }
        else
          { p | ∃ z z' d, encFun z = q ∧ (z', d) ∈ sweepTailDelta (α := α) ℓ z .rend ∧
              p = (encFun z', d) } }

private lemma sweepFLA_det_noninput {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) (A : NFA α (Fin n))
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    (henc_inj : Function.Injective encFun)
    (q : Fin (sweepCard n ℓ)) (sym : WorkSym α)
    (hsym : sym = .forgot ∨ sym = .lend ∨ sym = .rend) :
    ((sweepFLA hn hr_pos A encFun).δ q sym).Subsingleton := by
  rcases hsym with rfl | rfl | rfl
  · rintro p₁ ⟨z₁, z₁', d₁, hz1, ht1, rfl⟩ p₂ ⟨z₂, z₂', d₂, hz2, ht2, rfl⟩
    have hz : z₁ = z₂ := henc_inj (hz1.trans hz2.symm)
    subst hz
    have h := sweepTailDelta_subsingleton z₁ .forgot ht1 ht2
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  · rintro p₁ ⟨z₁, z₁', d₁, hz1, ht1, rfl⟩ p₂ ⟨z₂, z₂', d₂, hz2, ht2, rfl⟩
    have hz : z₁ = z₂ := henc_inj (hz1.trans hz2.symm)
    subst hz
    have h := sweepTailDelta_subsingleton z₁ .lend ht1 ht2
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  · dsimp only [sweepFLA]
    split_ifs
    · exact Set.subsingleton_singleton
    · rintro p₁ ⟨z₁, z₁', d₁, hz1, ht1, rfl⟩ p₂ ⟨z₂, z₂', d₂, hz2, ht2, rfl⟩
      have hz : z₁ = z₂ := henc_inj (hz1.trans hz2.symm)
      subst hz
      have h := sweepTailDelta_subsingleton z₁ .rend ht1 ht2
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]

private lemma sweepFLA_isDeterministic {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) (A : NFA α (Fin n))
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    (henc_inj : Function.Injective encFun)
    (hAdet : ∀ q a, (A.step q a).Subsingleton) :
    (sweepFLA hn hr_pos A encFun).IsDeterministic := by
  rw [ForgettingLA.isDeterministic_iff]
  intro q sym
  cases sym with
  | input a =>
    dsimp only [sweepFLA]
    split_ifs with hq
    · rintro p₁ ⟨q₁, h1, rfl⟩ p₂ ⟨q₂, h2, rfl⟩
      rw [hAdet ⟨q.val, hq⟩ a h1 h2]
    · exact Set.subsingleton_empty
  | forgot => exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj q .forgot (Or.inl rfl)
  | lend => exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj q .lend (Or.inr (Or.inl rfl))
  | rend => exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj q .rend (Or.inr (Or.inr rfl))

private lemma sweepFLA_stay_frozen {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) (A : NFA α (Fin n))
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    {w : List α} {c₁ c₂ : FConfig α (Fin (sweepCard n ℓ))}
    (htp : c₁.tape = frozenTape w w.length)
    (h12 : (sweepFLA hn hr_pos A encFun).Reaches w c₁ c₂) :
    c₂.tape = frozenTape w w.length := by
  induction h12 with
  | refl => exact htp
  | tail _ hst ih =>
    obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp hst
    rw [ForgettingLA.stepDir_iff] at hsd
    rw [hsd.2.2.2, ih]
    split_ifs with h1
    · exact frozenTape_update_of_le w h1.1 h1.2 h1.2
    · rfl

private lemma sweepFLA_nondetOnlyFirstSweep {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) (A : NFA α (Fin n))
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    (henc_inj : Function.Injective encFun) :
    (sweepFLA hn hr_pos A encFun).NondetOnlyFirstSweep := by
  rw [ForgettingLA.nondetOnlyFirstSweep_iff]
  intro w c₁ c₂ hinit hc1 h12 _
  have htp1 : c₁.tape = frozenTape w w.length := by
    rcases ForgettingLA.hasFrontier_iff.mp (ForgettingLA.hasFrontier_of_reaches hinit) with
      ⟨k, hkw, htp, hpk⟩ | ⟨hpos2, _⟩
    · have : k = w.length := by omega
      subst this; exact htp
    · omega
  rw [sweepFLA_stay_frozen hn hr_pos A encFun htp1 h12]
  by_cases h0 : c₂.pos = 0
  · rw [h0, frozenTape_zero_pos]
    exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj _ _ (Or.inr (Or.inl rfl))
  · by_cases hle : c₂.pos ≤ w.length
    · rw [frozenTape_of_le w (by omega) hle hle]
      exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj _ _ (Or.inl rfl)
    · rw [frozenTape_rend w w.length (by omega)]
      exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj _ _ (Or.inr (Or.inr rfl))

private lemma sweepFLA_isSweeping {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) (A : NFA α (Fin n))
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    (henc_inj : Function.Injective encFun) :
    (sweepFLA hn hr_pos A encFun).IsSweeping := by
  rw [ForgettingLA.isSweeping_iff]
  intro w c₁ c₂ c₃ d₁ d₂ hinit h12 h23 hpos1 hpos2
  rw [ForgettingLA.stepDir_iff] at h12 h23
  rcases ForgettingLA.hasFrontier_iff.mp (ForgettingLA.hasFrontier_of_reaches hinit) with
    ⟨k₁, hk1w, htp1, hpk1⟩ | ⟨hpos2', _⟩
  · by_cases htp2_in : ∃ a, c₂.tape c₂.pos = .input a
    · obtain ⟨a, ha⟩ := htp2_in
      rw [ha] at h23
      have hd2 : d₂ = .right := by
        have hδ := h23.2.1; dsimp only [sweepFLA] at hδ; split_ifs at hδ
        · obtain ⟨_, _, heq⟩ := hδ; exact (Prod.mk.inj heq).2
        · exact hδ.elim
      have hd1 : d₁ = .right := by
        cases d₁ with
        | right => rfl
        | left =>
          have hpos_eq : c₂.pos = c₁.pos - 1 := h12.2.2.1.2
          have hgt : c₂.pos ≤ k₁ := by omega
          have hf2 : c₂.tape c₂.pos = .forgot := by
            rw [h12.2.2.2, htp1]
            split_ifs with h1
            · rw [Function.update_of_ne (by omega), frozenTape_of_le w hpos1 hpos2 hgt]
            · exact frozenTape_of_le w hpos1 hpos2 hgt
          rw [hf2] at ha; cases ha
      exact hd1.trans hd2.symm
    · have hfr2 := ForgettingLA.hasFrontier_iff.mp (ForgettingLA.hasFrontier_of_reaches
        (hinit.tail (ForgettingLA.step_iff.mpr ⟨d₁, ForgettingLA.stepDir_iff.mpr h12⟩)))
      have htp2_f : c₂.tape c₂.pos = .forgot := by
        rcases hfr2 with ⟨k₂, hk2w, htp2, _⟩ | ⟨hpos2'', _⟩
        · rw [htp2]
          by_cases hle2 : c₂.pos ≤ k₂
          · exact frozenTape_of_le w hpos1 hpos2 hle2
          · exfalso; exact htp2_in ⟨_, by rw [htp2]; exact frozenTape_of_gt w hpos2 (by omega)⟩
        · omega
      rw [htp2_f] at h23
      obtain ⟨z₂, z₂', d₂', hz2, ht2, hp2⟩ := h23.2.1
      have hd2_eq : d₂ = d₂' := (Prod.mk.inj hp2).2
      subst hd2_eq
      have hc1_not_in : ∀ a, c₁.tape c₁.pos ≠ .input a := by
        intro a ha
        rw [ha] at h12
        have hd1_r : d₁ = .right := by
          have hδ := h12.2.1; dsimp only [sweepFLA] at hδ; split_ifs at hδ
          · obtain ⟨_, _, heq⟩ := hδ; exact (Prod.mk.inj heq).2
          · exact hδ.elim
        subst hd1_r
        have hc1_gt : k₁ < c₁.pos := by
          by_contra hle
          rw [htp1] at ha
          by_cases h0 : c₁.pos = 0
          · rw [h0, frozenTape_zero_pos] at ha; cases ha
          · rw [frozenTape_of_le w (by omega) (by omega) (by omega)] at ha; cases ha
        have hc1_eq : c₁.pos = k₁ + 1 := by omega
        have hc2_pos : c₂.pos = k₁ + 2 := by have := h12.2.2.1; omega
        have hupd : c₂.tape = frozenTape w (k₁ + 1) := by
          rw [h12.2.2.2, htp1, ite_eq_left ⟨by omega, by omega⟩, hc1_eq,
            frozenTape_update_succ w (by omega)]
        rw [hupd, frozenTape_of_gt w hpos2 (by omega)] at htp2_f
        cases htp2_f
      by_cases h1_zero : c₁.pos = 0
      · have hd1 : d₁ = .right := by cases d₁ <;> (try rfl); have := h12.2.2.1.1; omega
        subst hd1
        rw [h1_zero, htp1, frozenTape_zero_pos] at h12
        obtain ⟨z₁, z₁', d₁', _, ht1, hp1⟩ := h12.2.1
        have hz_eq : z₁' = z₂ := henc_inj ((Prod.mk.inj hp1).1.symm.trans hz2.symm)
        subst hz_eq
        cases z₁ with
        | inl ij =>
          rcases ij with ⟨i, j⟩
          dsimp only [sweepTailDelta] at ht1
          split_ifs at ht1 with hcond hnext
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht1
            rw [ht1.1] at ht2; dsimp only [sweepTailDelta] at ht2
            rw [ite_eq_right (by omega : ¬ (i.val + 1) % 2 = 0)] at ht2
            simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht2; exact ht2.2.symm
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht1
            rw [ht1.1] at ht2
            simp only [sweepTailDelta, Set.mem_singleton_iff, Prod.mk.injEq] at ht2
            exact ht2.2.symm
          · exact ht1.elim
        | inr _ => exact ht1.elim
      · by_cases h1_rend : c₁.pos = w.length + 1
        · have hd1 : d₁ = .left := by cases d₁ <;> (try rfl); have := h12.2.2.1; omega
          subst hd1
          have hδ1 := h12.2.1
          rw [h1_rend, htp1, frozenTape_rend w k₁ (by omega)] at hδ1
          dsimp only [sweepFLA] at hδ1
          split_ifs at hδ1 with hq0
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ1
            have hz_eq : sweepInitRL hr_pos = z₂ := henc_inj (hδ1.1.symm.trans hz2.symm)
            rw [← hz_eq] at ht2
            simp only [sweepInitRL, sweepTailDelta, Nat.zero_mod, ↓reduceIte,
              Set.mem_singleton_iff, Prod.mk.injEq] at ht2
            exact ht2.2.symm
          · obtain ⟨z₁, z₁', d₁', _, ht1, hp1⟩ := hδ1
            have hz_eq : z₁' = z₂ := henc_inj ((Prod.mk.inj hp1).1.symm.trans hz2.symm)
            subst hz_eq
            cases z₁ with
            | inl ij =>
              rcases ij with ⟨i, j⟩
              dsimp only [sweepTailDelta] at ht1
              split_ifs at ht1 with hcond hnext
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht1
                rw [ht1.1] at ht2; dsimp only [sweepTailDelta] at ht2
                rw [ite_eq_left (by omega : (i.val + 1) % 2 = 0)] at ht2
                simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht2; exact ht2.2.symm
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht1
                have := (Prod.mk.inj hp1).2; rw [ht1.2] at this; cases this
              · exact ht1.elim
            | inr _ =>
              simp only [sweepTailDelta, Set.mem_singleton_iff, Prod.mk.injEq] at ht1
              have := (Prod.mk.inj hp1).2; rw [ht1.2] at this; cases this
        · have h1_f : c₁.tape c₁.pos = .forgot := by
            rw [htp1]
            by_cases hle1 : c₁.pos ≤ k₁
            · exact frozenTape_of_le w (by omega) (by omega) hle1
            · exfalso
              exact hc1_not_in _ (by rw [htp1]; exact frozenTape_of_gt w (by omega) (by omega))
          rw [h1_f] at h12
          obtain ⟨z₁, z₁', d₁', _, ht1, hp1⟩ := h12.2.1
          have hd1_eq : d₁ = d₁' := (Prod.mk.inj hp1).2
          subst hd1_eq
          have hz_eq : z₁' = z₂ := henc_inj ((Prod.mk.inj hp1).1.symm.trans hz2.symm)
          subst hz_eq
          cases z₁ with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            dsimp only [sweepTailDelta] at ht1
            split_ifs at ht1 with hev
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht1
              rw [ht1.1] at ht2; dsimp only [sweepTailDelta] at ht2
              rw [ite_eq_left hev] at ht2
              simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht2
              exact ht1.2.trans ht2.2.symm
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht1
              rw [ht1.1] at ht2; dsimp only [sweepTailDelta] at ht2
              rw [ite_eq_right hev] at ht2
              simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht2
              exact ht1.2.trans ht2.2.symm
          | inr _ =>
            simp only [sweepTailDelta, Set.mem_singleton_iff, Prod.mk.injEq] at ht1
            rw [ht1.1] at ht2
            simp only [sweepTailDelta, Set.mem_singleton_iff, Prod.mk.injEq] at ht2
            exact ht1.2.trans ht2.2.symm
  · omega

private lemma sweepFLA_tail_iff {n ℓ : ℕ} (hn : 0 < n)
    (hr_pos : 0 < (primePowerList ℓ).length) (A : NFA α (Fin n))
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    (henc_inj : Function.Injective encFun)
    (henc_initRL : encFun (sweepInitRL hr_pos) = ⟨0, by dsimp only [sweepCard]; omega⟩)
    (w : List α) (i : ℕ) (hi : i < (primePowerList ℓ).length) :
    (∃ c, (sweepFLA hn hr_pos A encFun).Reaches w
      ⟨encFun (.inl ⟨⟨i, hi⟩, sweepZeroFin ⟨i, hi⟩⟩),
        if i % 2 = 0 then w.length else 1, frozenTape w w.length⟩ c ∧
      (sweepFLA hn hr_pos A encFun).IsAccepting w c) ↔
    ∀ k : Fin (primePowerList ℓ).length, i ≤ k.val → (primePowerList ℓ)[k.val] ∣ w.length := by
  let ds := primePowerList ℓ
  let r := ds.length
  let M := sweepFLA hn hr_pos A encFun
  have hds_pos : ∀ j : Fin r, 0 < ds[j.val] := fun j =>
    lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem j.isLt))
  have henc_ne_zero : ∀ z, z ≠ sweepInitRL hr_pos → (encFun z).val ≠ 0 := by
    intro z hne h0
    exact hne (henc_inj (Fin.ext (by rw [henc_initRL]; exact h0)))
  have hdet_step_frozen : ∀ {c c₁ c₂ : FConfig α (Fin (sweepCard n ℓ))},
      c.tape = frozenTape w w.length → M.Step w c c₁ → M.Step w c c₂ → c₁ = c₂ := by
    intro c c₁ c₂ htp h1 h2
    obtain ⟨d₁, hsd1⟩ := ForgettingLA.step_iff.mp h1
    obtain ⟨d₂, hsd2⟩ := ForgettingLA.step_iff.mp h2
    rw [ForgettingLA.stepDir_iff] at hsd1 hsd2
    obtain ⟨-, hδ₁, hmv₁, hupd₁⟩ := hsd1
    obtain ⟨-, hδ₂, hmv₂, hupd₂⟩ := hsd2
    have hsub : (M.δ c.state (c.tape c.pos)).Subsingleton := by
      rw [htp]
      by_cases h0 : c.pos = 0
      · rw [h0, frozenTape_zero_pos]
        exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj _ _ (Or.inr (Or.inl rfl))
      · by_cases hle : c.pos ≤ w.length
        · rw [frozenTape_of_le w (by omega) hle hle]
          exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj _ _ (Or.inl rfl)
        · rw [frozenTape_rend w w.length (by omega)]
          exact sweepFLA_det_noninput hn hr_pos A encFun henc_inj _ _ (Or.inr (Or.inr rfl))
    have heq := hsub hδ₁ hδ₂
    have hst := (Prod.mk.inj heq).1
    have hd := (Prod.mk.inj heq).2
    subst hd
    have hpos : c₁.pos = c₂.pos := by cases d₁ <;> dsimp only at hmv₁ hmv₂ <;> omega
    exact FConfig.ext hst hpos (hupd₁.trans hupd₂.symm)
  have hdet_reaches_accept_iff : ∀ {c₁ c₂ : FConfig α (Fin (sweepCard n ℓ))},
      c₁.tape = frozenTape w w.length → M.Reaches w c₁ c₂ → c₂.pos ≤ w.length + 1 →
      ((∃ c, M.Reaches w c₁ c ∧ M.IsAccepting w c) ↔
        (∃ c, M.Reaches w c₂ c ∧ M.IsAccepting w c)) := by
    intro c₁ c₂ htp1 h12 hp2
    constructor
    · rintro ⟨c, h1c, hacc_c⟩
      have hacc_pos : c.pos = w.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
      suffices h : ∀ a b, M.Reaches w a b → a.tape = frozenTape w w.length →
          M.Reaches w a c → b.pos ≤ w.length + 1 → M.Reaches w b c from
        ⟨c, h c₁ c₂ h12 htp1 h1c hp2, hacc_c⟩
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ hac _; exact hac
      | @head a a' hstep hrest ih =>
        intro htpa hac hb_le
        rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨_, hstep', hrest'⟩
        · obtain ⟨_, hsd⟩ := ForgettingLA.step_iff.mp hstep
          rw [ForgettingLA.stepDir_iff] at hsd; omega
        · have heq := hdet_step_frozen htpa hstep hstep'
          subst heq
          exact ih (sweepFLA_stay_frozen hn hr_pos A encFun htpa
            (Relation.ReflTransGen.single hstep)) hrest' hb_le
    · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩
  have hrl_sweep : ∀ (j : Fin r) (hev : j.val % 2 = 0) (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨encFun (.inl ⟨j, sweepZeroFin j⟩), w.length, frozenTape w w.length⟩
        ⟨encFun (.inl ⟨j, ⟨k % ds[j.val], Nat.mod_lt _ (hds_pos j)⟩⟩),
          w.length - k, frozenTape w w.length⟩ := by
    intro j hev k
    induction k with
    | zero => intro _; simpa [sweepZeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr ⟨.left, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]
        refine ⟨_, _, .left, rfl, ?_, rfl⟩
        dsimp only [sweepTailDelta]; rw [ite_eq_left hev, Set.mem_singleton_iff]
        refine Prod.ext (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_))) rfl
        apply Fin.ext; simp [sweepNextMod, Nat.add_mod, ds]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩,
          frozenTape_update_of_le w (by omega) (by omega) (by omega)]
  have hlr_sweep : ∀ (j : Fin r) (hodd : j.val % 2 = 1) (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨encFun (.inl ⟨j, sweepZeroFin j⟩), 1, frozenTape w w.length⟩
        ⟨encFun (.inl ⟨j, ⟨k % ds[j.val], Nat.mod_lt _ (hds_pos j)⟩⟩),
          k + 1, frozenTape w w.length⟩ := by
    intro j hodd k
    induction k with
    | zero => intro _; simpa [sweepZeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr ⟨.right, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]
        refine ⟨_, _, .right, rfl, ?_, rfl⟩
        dsimp only [sweepTailDelta]
        rw [ite_eq_right (by omega : ¬ j.val % 2 = 0), Set.mem_singleton_iff]
        refine Prod.ext (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_))) rfl
        apply Fin.ext; simp [sweepNextMod, Nat.add_mod, ds]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩,
          frozenTape_update_of_le w (by omega) (by omega) (by omega)]
  have hextra_sweep : ∀ (k : Fin (r % 2)) (m : ℕ) (hm : m ≤ w.length),
      M.Reaches w ⟨encFun (.inr k), 1, frozenTape w w.length⟩
        ⟨encFun (.inr k), m + 1, frozenTape w w.length⟩ := by
    intro k m
    induction m with
    | zero => intro _; exact .refl
    | succ m ihm =>
      intro hm
      refine .tail (ihm (by omega)) (ForgettingLA.step_iff.mpr ⟨.right, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]
        exact ⟨.inr k, .inr k, .right, rfl, rfl, rfl⟩
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩,
          frozenTape_update_of_le w (by omega) (by omega) (by omega)]
  suffices hdesc : ∀ (d i : ℕ) (hi : i < r), r - 1 - i = d →
      ((∃ c, M.Reaches w
        ⟨encFun (.inl ⟨⟨i, hi⟩, sweepZeroFin ⟨i, hi⟩⟩),
          if i % 2 = 0 then w.length else 1, frozenTape w w.length⟩ c ∧
        M.IsAccepting w c) ↔
      ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ w.length) from
    hdesc (r - 1 - i) i hi rfl
  intro d
  induction d with
  | zero =>
    intro i hi hlast_i
    have hi' : i < (primePowerList ℓ).length := hi
    have hlast_i' : (primePowerList ℓ).length - 1 - i = 0 := hlast_i
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [ite_eq_left hev]
      have hsw := hrl_sweep ⟨i, hi⟩ hev w.length le_rfl
      rw [Nat.sub_self] at hsw
      rw [hdet_reaches_accept_iff rfl hsw (Nat.zero_le _)]
      constructor
      · rintro ⟨c, hreach, hacc_c⟩
        rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
        · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
        · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
          rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
          have hδ := hsd.2.1
          rw [frozenTape_zero_pos] at hδ
          obtain ⟨z₀, z', d'', hz0, ht, _⟩ := hδ
          rw [henc_inj hz0] at ht
          dsimp only [sweepTailDelta] at ht
          split_ifs at ht with hcond hnext
          · omega
          · intro k hk
            have hkeq : k.val = i := by omega
            have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
            rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
          · exact ht.elim
      · intro hall
        have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
        have hr_mod : 0 < (primePowerList ℓ).length % 2 := by omega
        have hstep1 : M.Step w
            ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
              0, frozenTape w w.length⟩
            ⟨encFun (.inr ⟨0, hr_mod⟩), 1, frozenTape w w.length⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_zero_pos]
            refine ⟨_, _, .right, rfl, ?_, rfl⟩
            dsimp only [sweepTailDelta]
            have hcond : i % 2 = 0 ∧ w.length % ds[i] = 0 := ⟨hev, hmod0⟩
            have hnot : ¬ i + 1 < (primePowerList ℓ).length := by omega
            simp [hcond, hnot]
          · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))]
        have hsw2 := hextra_sweep ⟨0, hr_mod⟩ w.length le_rfl
        have hne0 : (encFun (.inr ⟨0, hr_mod⟩)).val ≠ 0 :=
          henc_ne_zero _ (by intro h; simp [sweepInitRL] at h)
        have hstep2 : M.Step w ⟨encFun (.inr ⟨0, hr_mod⟩), w.length + 1, frozenTape w w.length⟩
            ⟨encFun (.inr ⟨0, hr_mod⟩), w.length + 2, frozenTape w w.length⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_rend w w.length (by omega)]
            dsimp only [M, sweepFLA]; rw [ite_eq_right hne0]
            exact ⟨_, _, .right, rfl, rfl, rfl⟩
          · dsimp only
            rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))]
        exact ⟨_, (Relation.ReflTransGen.single hstep1).trans
          (hsw2.trans (Relation.ReflTransGen.single hstep2)),
          ForgettingLA.isAccepting_iff.mpr ⟨rfl, ⟨.inr ⟨0, hr_mod⟩, rfl, trivial⟩⟩⟩
    · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
      have hsw := hlr_sweep ⟨i, hi⟩ hodd w.length le_rfl
      rw [hdet_reaches_accept_iff rfl hsw le_rfl]
      have hne0 : (encFun (.inl ⟨⟨i, hi⟩,
          ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩)).val ≠ 0 :=
        henc_ne_zero _ (by
          intro h
          have hi0 : i = 0 := by
            have := congrArg (fun z : SweepTailState ds => match z with
              | .inl ⟨idx, _⟩ => idx.val | .inr _ => 0) h
            exact this
          omega)
      constructor
      · rintro ⟨c, hreach, hacc_c⟩
        rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
        · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
        · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
          rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
          have hδ := hsd.2.1
          rw [frozenTape_rend w w.length (by omega)] at hδ
          dsimp only [M, sweepFLA] at hδ; rw [ite_eq_right hne0] at hδ
          obtain ⟨z₀, z', d'', hz0, ht, _⟩ := hδ
          rw [henc_inj hz0] at ht
          dsimp only [sweepTailDelta] at ht
          split_ifs at ht with hcond hnext
          · omega
          · intro k hk
            have hkeq : k.val = i := by omega
            have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
            rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
          · exact ht.elim
      · intro hall
        have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
        have hstep1 : M.Step w
            ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
              w.length + 1, frozenTape w w.length⟩
            ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
              w.length + 2, frozenTape w w.length⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_rend w w.length (by omega)]
            dsimp only [M, sweepFLA]; rw [ite_eq_right hne0]
            refine ⟨_, _, .right, rfl, ?_, rfl⟩
            dsimp only [sweepTailDelta]
            have hcond : i % 2 = 1 ∧ w.length % ds[i] = 0 := ⟨hodd, hmod0⟩
            have hnot : ¬ i + 1 < (primePowerList ℓ).length := by omega
            simp [hcond, hnot]
          · dsimp only
            rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))]
        exact ⟨_, Relation.ReflTransGen.single hstep1,
          ForgettingLA.isAccepting_iff.mpr
            ⟨rfl, ⟨_, rfl, ⟨by dsimp only; omega, hodd, hmod0⟩⟩⟩⟩
  | succ d ih =>
    intro i hi hdist
    have hi_lt : i + 1 < r := by omega
    have hih := ih (i + 1) hi_lt (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [ite_eq_left hev]
      have hsw := hrl_sweep ⟨i, hi⟩ hev w.length le_rfl
      rw [Nat.sub_self] at hsw
      rw [hdet_reaches_accept_iff rfl hsw (Nat.zero_le _)]
      constructor
      · rintro ⟨c, hreach, hacc_c⟩
        rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
        · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
        · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
          rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
          obtain ⟨-, hδ, hmv, hupd⟩ := hsd
          rw [frozenTape_zero_pos] at hδ
          obtain ⟨z₀, z', d'', hz0, ht, hp⟩ := hδ
          rw [henc_inj hz0] at ht
          dsimp only [sweepTailDelta] at ht
          split_ifs at ht with hcond
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
            have hmid_s : c_mid.state =
                encFun (.inl ⟨⟨i + 1, hi_lt⟩, sweepZeroFin ⟨i + 1, hi_lt⟩⟩) := by
              rw [(Prod.mk.inj hp).1, ht.1]
            have hd_r : d' = .right := by rw [(Prod.mk.inj hp).2, ht.2]
            subst hd_r
            have hmid_eq : c_mid =
                ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, sweepZeroFin ⟨i + 1, hi_lt⟩⟩),
                  1, frozenTape w w.length⟩ :=
              FConfig.ext hmid_s (by dsimp only at hmv; omega)
                (by rw [hupd, ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))])
            rw [hmid_eq] at hrest
            have hrest_all := hih.mp (by
              rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
              exact ⟨c, hrest, hacc_c⟩)
            intro k hk
            by_cases hki : k.val = i
            · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
            · exact hrest_all k (by omega)
          · exact ht.elim
      · intro hall
        have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
        have hstep1 : M.Step w
            ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
              0, frozenTape w w.length⟩
            ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, sweepZeroFin ⟨i + 1, hi_lt⟩⟩),
              1, frozenTape w w.length⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_zero_pos]; refine ⟨_, _, .right, rfl, ?_, rfl⟩
            dsimp only [sweepTailDelta]
            have hi_lt' : i + 1 < (primePowerList ℓ).length := hi_lt
            simp [hev, hmod0, hi_lt']
          · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))]
        obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
        rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)] at hrc
        exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
    · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
      have hsw := hlr_sweep ⟨i, hi⟩ hodd w.length le_rfl
      rw [hdet_reaches_accept_iff rfl hsw le_rfl]
      have hne0 : (encFun (.inl ⟨⟨i, hi⟩,
          ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩)).val ≠ 0 :=
        henc_ne_zero _ (by
          intro h
          have hi0 : i = 0 := by
            have := congrArg (fun z : SweepTailState ds => match z with
              | .inl ⟨idx, _⟩ => idx.val | .inr _ => 0) h
            exact this
          omega)
      constructor
      · rintro ⟨c, hreach, hacc_c⟩
        rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
        · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
        · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
          rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
          obtain ⟨-, hδ, hmv, hupd⟩ := hsd
          rw [frozenTape_rend w w.length (by omega)] at hδ
          dsimp only [M, sweepFLA] at hδ; rw [ite_eq_right hne0] at hδ
          obtain ⟨z₀, z', d'', hz0, ht, hp⟩ := hδ
          rw [henc_inj hz0] at ht
          dsimp only [sweepTailDelta] at ht
          split_ifs at ht with hcond
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
            have hmid_s : c_mid.state =
                encFun (.inl ⟨⟨i + 1, hi_lt⟩, sweepZeroFin ⟨i + 1, hi_lt⟩⟩) := by
              rw [(Prod.mk.inj hp).1, ht.1]
            have hd_l : d' = .left := by rw [(Prod.mk.inj hp).2, ht.2]
            subst hd_l
            have hmid_eq : c_mid =
                ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, sweepZeroFin ⟨i + 1, hi_lt⟩⟩),
                  w.length, frozenTape w w.length⟩ :=
              FConfig.ext hmid_s (by dsimp only at hmv; dsimp only; omega)
                (by rw [hupd, ite_eq_right
                  (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))])
            rw [hmid_eq] at hrest
            have hrest_all := hih.mp (by
              rw [ite_eq_left (by omega : (i + 1) % 2 = 0)]
              exact ⟨c, hrest, hacc_c⟩)
            intro k hk
            by_cases hki : k.val = i
            · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
            · exact hrest_all k (by omega)
          · exact ht.elim
      · intro hall
        have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
        have hstep1 : M.Step w
            ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
              w.length + 1, frozenTape w w.length⟩
            ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, sweepZeroFin ⟨i + 1, hi_lt⟩⟩),
              w.length, frozenTape w w.length⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.left, ForgettingLA.stepDir_iff.mpr
            ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
          · dsimp only; rw [frozenTape_rend w w.length (by omega)]
            dsimp only [M, sweepFLA]; rw [ite_eq_right hne0]
            refine ⟨_, _, .left, rfl, ?_, rfl⟩
            dsimp only [sweepTailDelta]
            have hi_lt' : i + 1 < (primePowerList ℓ).length := hi_lt
            simp [hodd, hmod0, hi_lt']
          · dsimp only
            rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))]
        obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
        rw [ite_eq_left (by omega : (i + 1) % 2 = 0)] at hrc
        exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩

private lemma sweepFLA_accepts {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (hr_pos : 0 < (primePowerList ℓ).length)
    (A : NFA α (Fin n)) (hstart : A.start = {⟨0, hn⟩}) (hacc : A.accept = {⟨0, hn⟩})
    (encFun : SweepTailState (primePowerList ℓ) → Fin (sweepCard n ℓ))
    (henc_inj : Function.Injective encFun)
    (henc_initRL : encFun (sweepInitRL hr_pos) = ⟨0, by dsimp only [sweepCard]; omega⟩)
    (henc_acc_ge : ∀ z, sweepIsLRAcc z → n ≤ (encFun z).val) :
    (sweepFLA hn hr_pos A encFun).accepts = { w | w ∈ A.accepts ∧ ℓ ∣ w.length } := by
  let ds := primePowerList ℓ
  let r := ds.length
  let M := sweepFLA hn hr_pos A encFun
  have hM_ge_n : n + (r + 1) / 2 ≤ sweepCard n ℓ := le_max_left _ _
  have hfirst_inv : ∀ (w : List α) (T : ℕ) (run : M.Run w T),
      run.cfg 0 = M.initCfg w →
      (∀ s : Fin T, (run.cfg s.castSucc).pos ≤ w.length) →
      ∀ t (ht : t ≤ T), t ≤ w.length ∧
        ∃ q : Fin n,
          run.cfg ⟨t, Nat.lt_succ_of_le ht⟩ = ⟨⟨q.val, by omega⟩, t + 1, frozenTape w t⟩ ∧
          q ∈ A.eval (w.take t) := by
    intro w T run h0 hstay t
    induction t with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, ⟨0, hn⟩, ?_, ?_⟩
      · rw [show run.cfg ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ = M.initCfg w from h0]
        exact FConfig.ext (ForgettingLA.initCfg_state M w) (ForgettingLA.initCfg_pos M w)
          ((ForgettingLA.initCfg_tape M w).trans (initTape_eq_frozenTape_zero w))
      · simp [NFA.eval, hstart]
    | succ t iht =>
      intro ht
      obtain ⟨htw, q, hcfg_t, hq_eval⟩ := iht (by omega)
      have hpos_le : (run.cfg (⟨t, by omega⟩ : Fin T).castSucc).pos ≤ w.length :=
        hstay ⟨t, by omega⟩
      change (run.cfg ⟨t, by omega⟩).pos ≤ w.length at hpos_le
      rw [hcfg_t] at hpos_le; dsimp only at hpos_le
      obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t, by omega⟩)
      rw [ForgettingLA.stepDir_iff] at hsd
      obtain ⟨-, hδ, hmv, hupd⟩ := hsd
      have hcfg_cast : run.cfg (⟨t, by omega⟩ : Fin T).castSucc =
          ⟨⟨q.val, by omega⟩, t + 1, frozenTape w t⟩ := hcfg_t
      rw [hcfg_cast] at hδ hmv hupd
      dsimp only at hδ hmv hupd
      rw [frozenTape_of_gt w hpos_le (by omega)] at hδ
      dsimp only [M, sweepFLA] at hδ; rw [dite_eq_left q.isLt] at hδ
      obtain ⟨q', hq'_step, heq⟩ := hδ
      have hst_eq : (run.cfg (⟨t, by omega⟩ : Fin T).succ).state = ⟨q'.val, by omega⟩ :=
        (Prod.mk.inj heq).1
      have hd_eq : d = .right := (Prod.mk.inj heq).2
      subst hd_eq
      dsimp only at hmv
      rw [ite_eq_left ⟨by omega, hpos_le⟩, frozenTape_update_succ w (by omega)] at hupd
      refine ⟨hpos_le, q', FConfig.ext hst_eq hmv hupd, ?_⟩
      have htake : w.take (t + 1) = w.take t ++ [w[t]'(by omega)] :=
        List.take_succ_eq_append_getElem hpos_le
      rw [htake, nfa_eval_append_singleton, NFA.mem_stepSet]
      exact ⟨q, hq_eval, hq'_step⟩
  ext w
  rw [ForgettingLA.mem_accepts]
  change (∃ c, M.Reaches w (M.initCfg w) c ∧ M.IsAccepting w c) ↔ w ∈ A.accepts ∧ ℓ ∣ w.length
  rw [NFA.mem_accepts, hacc, dvd_iff_forall_mem_primePowerList hℓ]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  have hmem_iff : (∀ d ∈ primePowerList ℓ, d ∣ w.length) ↔ ∀ k : Fin r, ds[k.val] ∣ w.length := by
    constructor
    · intro h k; exact h ds[k.val] (List.getElem_mem k.isLt)
    · intro h d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      exact h ⟨k, hk⟩
  rw [hmem_iff]
  constructor
  · rintro ⟨c, hreach, hacc_c⟩
    obtain ⟨T, run, hr0, hrlast⟩ := ForgettingLA.reaches_iff_exists_run.mp hreach
    have hacc_pos : c.pos = w.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
    have hstart_pos : (run.cfg 0).pos ≤ w.length + 1 := by
      rw [hr0, ForgettingLA.initCfg_pos]; omega
    have hend_pos : w.length + 1 ≤ (run.cfg (Fin.last T)).pos := by
      rw [hrlast, hacc_pos]; omega
    obtain ⟨t₀, ht₀_pos, ht₀_stay⟩ := run.exists_first_reach hstart_pos hend_pos
    let r_pref : M.Run w t₀.val :=
      ⟨fun i => run.cfg ⟨i.val, by omega⟩, fun s => run.step_valid ⟨s.val, by omega⟩⟩
    obtain ⟨ht0w, q, hcfg0, hq_eval⟩ := hfirst_inv w t₀.val r_pref hr0
      (fun s => ht₀_stay ⟨s.val, by omega⟩ s.isLt) t₀.val le_rfl
    have hcfg0' : run.cfg t₀ = ⟨⟨q.val, by omega⟩, t₀.val + 1, frozenTape w t₀.val⟩ := hcfg0
    have ht0_eq : t₀.val = w.length := by
      have := congrArg FConfig.pos hcfg0'; dsimp only at this; rw [ht₀_pos] at this; omega
    have hlt_T : t₀.val < T := by
      by_contra hge
      have hlast_eq : t₀ = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast_eq, hrlast, hacc_pos] at ht₀_pos; omega
    obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t₀.val, hlt_T⟩)
    rw [ForgettingLA.stepDir_iff] at hsd
    obtain ⟨-, hδ, hmv, hupd⟩ := hsd
    have hcast : run.cfg (⟨t₀.val, hlt_T⟩ : Fin T).castSucc =
        ⟨⟨q.val, by omega⟩, w.length + 1, frozenTape w w.length⟩ := by
      change run.cfg t₀ = _; rw [hcfg0', ht0_eq]
    rw [hcast] at hδ hmv hupd; dsimp only at hδ hmv hupd
    rw [frozenTape_rend w w.length (by omega)] at hδ
    have hq0 : q = ⟨0, hn⟩ := by
      apply Fin.ext
      by_contra hne
      dsimp only [M, sweepFLA] at hδ; rw [ite_eq_right hne] at hδ
      obtain ⟨z₀, _, _, hz0, ht, _⟩ := hδ
      have hacc_z := sweepTailDelta_rend_isAcc z₀ _ ht
      have hge := henc_acc_ge z₀ hacc_z
      have hq_val : (encFun z₀).val = q.val := congrArg Fin.val hz0
      have := q.isLt
      omega
    rw [ht0_eq, List.take_length, hq0] at hq_eval
    refine ⟨hq_eval, ?_⟩
    rw [hq0] at hδ
    dsimp only [M, sweepFLA] at hδ
    simp only [ite_true, Set.mem_singleton_iff, Prod.mk.injEq] at hδ
    have hd_l : d = .left := hδ.2
    subst hd_l
    dsimp only at hmv
    have hsucc_eq : run.cfg ⟨t₀.val + 1, by omega⟩ = run.cfg (⟨t₀.val, hlt_T⟩ : Fin T).succ := rfl
    have hnext_cfg : run.cfg ⟨t₀.val + 1, by omega⟩ =
        ⟨encFun (sweepInitRL hr_pos), w.length, frozenTape w w.length⟩ :=
      FConfig.ext (by rw [hsucc_eq]; exact hδ.1) (by rw [hsucc_eq]; dsimp only; omega)
        (by rw [hsucc_eq, hupd, ite_eq_right
          (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))])
    let r_suf : M.Run w (T - (t₀.val + 1)) :=
      ⟨fun i => run.cfg ⟨t₀.val + 1 + i.val, by omega⟩,
        fun s => run.step_valid ⟨t₀.val + 1 + s.val, by omega⟩⟩
    have hreach_suf : M.Reaches w
        ⟨encFun (sweepInitRL hr_pos), w.length, frozenTape w w.length⟩ c :=
      ForgettingLA.reaches_iff_exists_run.mpr ⟨T - (t₀.val + 1), r_suf, hnext_cfg, by
        change run.cfg ⟨t₀.val + 1 + (T - (t₀.val + 1)), by omega⟩ = c
        have hidx : (⟨t₀.val + 1 + (T - (t₀.val + 1)), by omega⟩ : Fin (T + 1)) = Fin.last T :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [hidx, hrlast]⟩
    have htail := (sweepFLA_tail_iff hn hr_pos A encFun henc_inj henc_initRL w 0 hr_pos).mp
      (by simpa [sweepInitRL] using ⟨c, hreach_suf, hacc_c⟩)
    exact fun k => htail k (Nat.zero_le _)
  · rintro ⟨hA_mem, hall⟩
    have hA_eval : ⟨0, hn⟩ ∈ A.eval (w.take w.length) := by simpa [NFA.eval] using hA_mem
    obtain ⟨seq, h0, hlast, hvalid⟩ :=
      (nfa_eval_eq_of_singleton_start hn hstart w w.length le_rfl ⟨0, hn⟩).mp hA_eval
    have hreach_k : ∀ j (hj : j ≤ w.length),
        M.Reaches w (M.initCfg w)
          ⟨⟨(seq ⟨j, by omega⟩).val, by omega⟩, j + 1, frozenTape w j⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        have hinit_eq : (⟨⟨(seq ⟨0, by omega⟩).val, by omega⟩, 0 + 1, frozenTape w 0⟩ :
            FConfig α (Fin (sweepCard n ℓ))) = M.initCfg w :=
          FConfig.ext
            (by rw [ForgettingLA.initCfg_state]
                exact Fin.ext (by dsimp only; exact congrArg Fin.val h0))
            (ForgettingLA.initCfg_pos M w).symm
            ((initTape_eq_frozenTape_zero w).symm.trans (ForgettingLA.initCfg_tape M w).symm)
        rw [hinit_eq]
      | succ j ihj =>
        intro hj
        refine .tail (ihj (by omega)) (ForgettingLA.step_iff.mpr
          ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
        · dsimp only; rw [frozenTape_of_gt w (by omega) (by omega)]
          dsimp only [M, sweepFLA]; rw [dite_eq_left (seq ⟨j, by omega⟩).isLt]
          exact ⟨seq ⟨j + 1, by omega⟩, hvalid ⟨j, by omega⟩, rfl⟩
        · dsimp only; rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ w (by omega)]
    have h0_reach : M.Reaches w (M.initCfg w)
        ⟨⟨0, by omega⟩, w.length + 1, frozenTape w w.length⟩ := by
      have hlast' : seq ⟨w.length, by omega⟩ = ⟨0, hn⟩ := hlast
      have hcfg_eq : (⟨⟨(seq ⟨w.length, by omega⟩).val, by omega⟩, w.length + 1,
          frozenTape w w.length⟩ : FConfig α (Fin (sweepCard n ℓ))) =
          ⟨⟨0, by omega⟩, w.length + 1, frozenTape w w.length⟩ :=
        FConfig.ext (Fin.ext (by dsimp only; exact congrArg Fin.val hlast')) rfl rfl
      rw [← hcfg_eq]; exact hreach_k w.length le_rfl
    have hstep0 : M.Step w ⟨⟨0, by omega⟩, w.length + 1, frozenTape w w.length⟩
        ⟨encFun (sweepInitRL hr_pos), w.length, frozenTape w w.length⟩ := by
      rw [ForgettingLA.step_iff]
      refine ⟨.left, ForgettingLA.stepDir_iff.mpr
        ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
      · dsimp only; rw [frozenTape_rend w w.length (by omega)]; simp [M, sweepFLA]
      · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))]
    obtain ⟨c, hrc, hacc_c⟩ :=
      (sweepFLA_tail_iff hn hr_pos A encFun henc_inj henc_initRL w 0 hr_pos).mpr (fun k _ => hall k)
    simp only [Nat.zero_mod, ↓reduceIte] at hrc
    exact ⟨c, h0_reach.trans ((Relation.ReflTransGen.single hstep0).trans hrc), hacc_c⟩

/-- **Sweeping `F-1-LA` / `D-F-1-LA` length-divisibility intersection (sharp repair for
Theorems 3 & 9)**: given an `n`-state `1NFA` `A` (`start = {0}`, `accept = {0}`) and `ℓ > 0`,
there is a sweeping `ForgettingLA` with `max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)` states
(where `r = ℓ.primeFactors.card`), `NondetOnlyFirstSweep` (and `IsDeterministic` whenever `A` is
deterministic), accepting `{ w | w ∈ A.accepts ∧ ℓ ∣ w.length }`. -/
theorem fla_inter_len_repaired {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (A : NFA α (Fin n)) (hstart : A.start = {⟨0, hn⟩}) (hacc : A.accept = {⟨0, hn⟩}) :
    ∃ (Q' : Type) (_ : Fintype Q') (M : ForgettingLA α Q'),
      Fintype.card Q' =
        max (n + (ℓ.primeFactors.card + 1) / 2) (primePowSum ℓ + ℓ.primeFactors.card % 2) ∧
      M.IsSweeping ∧
      M.NondetOnlyFirstSweep ∧
      ((∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic) ∧
      M.accepts = { w | w ∈ A.accepts ∧ ℓ ∣ w.length } := by
  by_cases hr0 : (primePowerList ℓ).length = 0
  · exact fla_inter_len_zero_factors hn hℓ hr0 A hstart hacc
  · have hr_pos : 0 < (primePowerList ℓ).length := by omega
    obtain ⟨encFun, henc_inj, henc_initRL, henc_acc_ge⟩ := exists_sweepEnc hn hr_pos
    exact ⟨Fin (sweepCard n ℓ), inferInstance, sweepFLA hn hr_pos A encFun,
      by rw [Fintype.card_fin, sweepCard_eq],
      sweepFLA_isSweeping hn hr_pos A encFun henc_inj,
      sweepFLA_nondetOnlyFirstSweep hn hr_pos A encFun henc_inj,
      sweepFLA_isDeterministic hn hr_pos A encFun henc_inj,
      sweepFLA_accepts hn hℓ hr_pos A hstart hacc encFun henc_inj henc_initRL henc_acc_ge⟩

end Papers.arxiv_2307_16700
