module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.SyntaxSemantics
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Deterministic Single-Action MDPs and Backwards Finite-State Evaluation

This module provides the deterministic-system infrastructure used in the strict expressiveness
separation of Lemma 1 (`main.tex:995-1006`):
1. A finite-set iteration pumping lemma (`iterate_add_factorial_eq`,
   `iterate_eq_of_mod_factorial`).
2. Deterministic single-action MDPs (`detMDP`), stream semantics (`streamSatNQ`), and collapse of
   HyperPCTL satisfaction to scheduler-independent evaluation (`detMDP_satisfiesHyperPCTL_iff`).
3. A backwards finite-state automaton evaluator (`NQState`, `fintypeNQState`, `stepNQ`,
   `stepPrefix`) valid for arbitrary `NQFormula` with arbitrary probability-expression functions
   `f : (Fin k → ℝ) → ℝ`.

## Main definitions

* `detMDP`, `detDTMC`: deterministic single-action MDP and underlying DTMC.
* `streamSatNQ`, `evalHyperSchedOnDet`: stream-level HyperPCTL semantics on deterministic systems.
* `NQState`, `fintypeNQState`, `evalNQ`, `stepNQ`, `stepPrefix`: backwards finite-state evaluator.

## Main results

* `iterate_add_factorial_eq`, `iterate_eq_of_mod_factorial`: finite-set iteration pumping.
* `detMDP_satisfiesHyperPCTL_iff`: HyperPCTL satisfaction on `detMDP` ignores schedulers.
* `readNQ_evalNQ_all`, `evalNQ_eq_stepNQ_all`, `stepPrefix_periodic`: automaton soundness.
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators ENNReal

/-! ### Finite-Set Iteration Pumping Lemma -/

/-- On a finite set `Q` of cardinality `N`, any self-map `T : Q → Q` satisfies
`T^[k + N!] q = T^[k] q` for all `k ≥ N`. -/
theorem iterate_add_factorial_eq {Q : Type*} [Fintype Q] (T : Q → Q) {k : ℕ}
    (hk : Fintype.card Q ≤ k) (q : Q) :
    T^[k + (Fintype.card Q).factorial] q = T^[k] q := by
  set N := Fintype.card Q
  have hlt : Fintype.card Q < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (N + 1) => T^[r.1] q) hlt
  have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  have hex : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ T^[a] q = T^[b] q := by
    rcases hlt_or with h | h
    · exact ⟨i.1, j.1, h, Nat.le_of_lt_succ j.2, heq⟩
    · exact ⟨j.1, i.1, h, Nat.le_of_lt_succ i.2, heq.symm⟩
  rcases hex with ⟨a, b, hab, hbN, hTab⟩
  set d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  have hd_le : d ≤ N := le_trans (Nat.sub_le b a) hbN
  have hd_dvd : d ∣ N.factorial := Nat.dvd_factorial hd_pos hd_le
  have hstep : ∀ m : ℕ, a ≤ m → T^[m + d] q = T^[m] q := by
    intro m hm
    have h1 : m + d = (m - a) + b := by omega
    have h2 : m = (m - a) + a := by omega
    rw [h1, Function.iterate_add_apply, ← hTab, ← Function.iterate_add_apply, ← h2]
  have hmul : ∀ r : ℕ, T^[k + r * d] q = T^[k] q := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hre : k + (r + 1) * d = (k + r * d) + d := by ring
      rw [hre, hstep (k + r * d) (by omega), ih]
  rcases hd_dvd with ⟨r, hr⟩
  rw [hr, mul_comm]
  exact hmul r

/-- Generalized pumping: if `Fintype.card Q ≤ k₁`, `Fintype.card Q ≤ k₂`, and
`k₁ % N! = k₂ % N!` for any `N ≥ Fintype.card Q`, then `T^[k₁] q = T^[k₂] q`. -/
theorem iterate_eq_of_mod_factorial {Q : Type*} [Fintype Q] (T : Q → Q) {N k₁ k₂ : ℕ}
    (hN : Fintype.card Q ≤ N) (hk₁ : Fintype.card Q ≤ k₁) (hk₂ : Fintype.card Q ≤ k₂)
    (hmod : k₁ % N.factorial = k₂ % N.factorial) (q : Q) :
    T^[k₁] q = T^[k₂] q := by
  have hadd : ∀ k r : ℕ, Fintype.card Q ≤ k → T^[k + r * N.factorial] q = T^[k] q := by
    intro k r hk
    have hdvd : (Fintype.card Q).factorial ∣ N.factorial := Nat.factorial_dvd_factorial hN
    rcases hdvd with ⟨c, hc⟩
    have hstep : ∀ m : ℕ, Fintype.card Q ≤ m →
        T^[m + (Fintype.card Q).factorial] q = T^[m] q :=
      fun m hm => iterate_add_factorial_eq T hm q
    have hmul : ∀ s : ℕ, T^[k + s * (Fintype.card Q).factorial] q = T^[k] q := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        have hre : k + (s + 1) * (Fintype.card Q).factorial =
            (k + s * (Fintype.card Q).factorial) + (Fintype.card Q).factorial := by ring
        rw [hre, hstep _ (by omega), ih]
    have hrew : k + r * N.factorial = k + (r * c) * (Fintype.card Q).factorial := by
      rw [hc]; ring
    rw [hrew]
    exact hmul (r * c)
  rcases le_total k₁ k₂ with hle | hle
  · have hdvd : N.factorial ∣ (k₂ - k₁) :=
      Nat.dvd_iff_mod_eq_zero.2 (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
    rcases hdvd with ⟨r, hr⟩
    have hk2 : k₂ = k₁ + r * N.factorial := by rw [mul_comm, ← hr]; omega
    rw [hk2, hadd k₁ r hk₁]
  · have hdvd : N.factorial ∣ (k₁ - k₂) :=
      Nat.dvd_iff_mod_eq_zero.2 (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    rcases hdvd with ⟨r, hr⟩
    have hk1 : k₁ = k₂ + r * N.factorial := by rw [mul_comm, ← hr]; omega
    rw [hk1, hadd k₂ r hk₂]

/-! ### Deterministic Single-Action MDPs and Stream Semantics -/

section DeterministicStreams

/-- Deterministic single-action MDP defined by a transition map `step : S → S` and labeling
`label : S → Set AP`. -/
noncomputable def detMDP {S AP : Type*} [Fintype S] [Nonempty S] (step : S → S)
    (label : S → Set AP) : MDP S AP Unit where
  label := label
  trans s _ s' := by classical exact if s' = step s then 1 else 0
  trans_nonneg s _ s' := by classical split_ifs <;> norm_num
  enabled_nonempty s := ⟨(), by classical simp⟩
  sum_eq_one_or_zero s _ := Or.inl (by classical simp)

/-- Underlying deterministic DTMC of `detMDP step label`. -/
noncomputable def detDTMC {S AP : Type*} (step : S → S) (label : S → Set AP) : DTMC S AP where
  chain := ⟨fun s => PMF.pure (step s)⟩
  label := label

theorem detMDP_trans {S AP : Type*} [Fintype S] [Nonempty S] (step : S → S) (label : S → Set AP)
    (s s' : S) :
    (detMDP step label).trans s () s' = by classical exact if s' = step s then 1 else 0 := by
  unfold detMDP; rfl

theorem detMDP_label {S AP : Type*} [Fintype S] [Nonempty S] (step : S → S) (label : S → Set AP)
    (s : S) : (detMDP step label).label s = label s := by
  unfold detMDP; rfl

theorem detMDP_inducedDTMC_map_snd {S AP : Type*} [Fintype S] [Nonempty S] (step : S → S)
    (label : S → Set AP) (σ : Scheduler.{0} (detMDP step label)) (x : σ.Mode × S) :
    (((detMDP step label).inducedDTMC σ).chain x).map Prod.snd =
      (detDTMC step label).chain x.2 := by
  ext s'
  have h1 : (((detMDP step label).inducedDTMC σ).chain x).map Prod.snd s' =
      ((detMDP step label).inducedDTMC σ).chain x (σ.modef x.1 x.2, s') := by
    rw [PMF.map_apply, tsum_eq_single (σ.modef x.1 x.2, s')]
    · simp
    · intro ⟨q₁, s₁⟩ hne
      split_ifs with heq
      · have hs : s₁ = s' := heq.symm
        subst s₁
        have hq : q₁ ≠ σ.modef x.1 x.2 := fun h => hne (by rw [h])
        have hz : ((detMDP step label).inducedDTMC σ).prob x (q₁, s') = 0 := by
          classical
          rw [MDP.inducedDTMC_prob]
          simp [hq]
        rw [← DTMC.ofReal_prob, hz, ENNReal.ofReal_zero]
      · rfl
  rw [h1, ← DTMC.ofReal_prob]
  have hreal : ((detMDP step label).inducedDTMC σ).prob x (σ.modef x.1 x.2, s') =
      by classical exact if s' = step x.2 then 1 else 0 := by
    classical
    rw [MDP.inducedDTMC_prob]
    have hact : σ.act x.1 x.2 () = 1 := by
      have hs := σ.sum_act_eq_one x.1 x.2
      simpa using hs
    simp [hact, detMDP_trans]
  rw [hreal]
  unfold detDTMC
  change ENNReal.ofReal _ = PMF.pure (step x.2) s'
  rw [PMF.pure_apply]
  by_cases hs : s' = step x.2 <;> simp [hs]

mutual
  /-- Stream satisfaction of `NQFormula` on an infinite sequence of label tuples. -/
  noncomputable def streamSatNQ {AP : Type*} {l : ℕ} (w : ℕ → Fin l → Set AP) :
      NQFormula AP l → Prop
    | .tt => True
    | .atom a i => a ∈ w 0 i
    | .and φ₁ φ₂ => streamSatNQ w φ₁ ∧ streamSatNQ w φ₂
    | .not φ => ¬ streamSatNQ w φ
    | .rel op e₁ e₂ => op.eval (streamEvalProb w e₁) (streamEvalProb w e₂)

  /-- Stream evaluation of `ProbExpr` (deterministic `{0, 1}` path probability). -/
  noncomputable def streamEvalProb {AP : Type*} {l : ℕ} (w : ℕ → Fin l → Set AP) :
      ProbExpr AP l → ℝ
    | .prob ψ => by classical exact if streamSatPath w ψ then 1 else 0
    | .apply f args => f (fun j => streamEvalProb w (args j))

  /-- Stream satisfaction of `PathFormula`. -/
  noncomputable def streamSatPath {AP : Type*} {l : ℕ} (w : ℕ → Fin l → Set AP) :
      PathFormula AP l → Prop
    | .next φ => streamSatNQ (fun t => w (t + 1)) φ
    | .until φ₁ φ₂ =>
      ∃ j : ℕ, streamSatNQ (fun t => w (t + j)) φ₂ ∧
        ∀ i < j, streamSatNQ (fun t => w (t + i)) φ₁
end

private theorem detProd_chain_pure {S AP : Type*} (step : S → S) (label : S → Set AP) {l : ℕ}
    (x : Fin l → S) :
    (DTMC.compose (fun _ : Fin l => detDTMC step label)).chain x =
      PMF.pure (fun i => step (x i)) := by
  ext y
  rw [DTMC.compose_chain_step, pmfPi_apply, PMF.pure_apply]
  by_cases hy : y = fun i => step (x i)
  · subst hy
    simp [detDTMC, PMF.pure_apply]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : Fin l, y i ≠ step (x i) := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [detDTMC, PMF.pure_apply, hi]

/-- On a product of deterministic DTMCs `detDTMC step label`, `satNQ` agrees with `streamSatNQ`
on the deterministic label stream `t ↦ i ↦ label (step^[t] (x i))`. -/
theorem detProd_satNQ_iff_streamSatNQ {S AP : Type*} (step : S → S) (label : S → Set AP) {l : ℕ} :
    (∀ (φ : NQFormula AP l) (x : Fin l → S),
      (DTMC.compose (fun _ : Fin l => detDTMC step label)).satNQ x φ ↔
        streamSatNQ (fun t i => label (step^[t] (x i))) φ) ∧
    (∀ (e : ProbExpr AP l) (x : Fin l → S),
      (DTMC.compose (fun _ : Fin l => detDTMC step label)).evalProbExpr x e =
        streamEvalProb (fun t i => label (step^[t] (x i))) e) ∧
    (∀ (ψ : PathFormula AP l) (x : Fin l → S),
      (DTMC.compose (fun _ : Fin l => detDTMC step label)).satPath
          (fun t i => step^[t] (x i)) ψ ↔
        streamSatPath (fun t i => label (step^[t] (x i))) ψ) := by
  let D := DTMC.compose (fun _ : Fin l => detDTMC step label)
  let P_nq (φ : NQFormula AP l) : Prop :=
    ∀ x : Fin l → S, D.satNQ x φ ↔ streamSatNQ (fun t i => label (step^[t] (x i))) φ
  let P_pr (e : ProbExpr AP l) : Prop :=
    ∀ x : Fin l → S, D.evalProbExpr x e = streamEvalProb (fun t i => label (step^[t] (x i))) e
  let P_pa (ψ : PathFormula AP l) : Prop :=
    ∀ x : Fin l → S, D.satPath (fun t i => step^[t] (x i)) ψ ↔
      streamSatPath (fun t i => label (step^[t] (x i))) ψ
  have hstep_it : ∀ (x : Fin l → S) (t : ℕ),
      ((fun y : Fin l → S => fun i => step (y i))^[t] x) = fun i => step^[t] (x i) := by
    intro x t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have hprob_case : ∀ (ψ : PathFormula AP l), P_pa ψ → P_pr (.prob ψ) := by
    intro ψ ih x
    classical
    let _ : MeasurableSpace (Fin l → S) := ⊤
    rw [DTMC.evalProbExpr_prob, DTMC.pathProb_eq_toReal, streamEvalProb]
    have hpm := DTMC.pathMeasure_deterministic D (fun y i => step (y i))
      (detProd_chain_pure step label) x
    rw [hpm, MeasureTheory.Measure.dirac_apply' _ (D.measurableSet_satPath ψ)]
    have hfun : (fun t => (fun y i => step (y i))^[t] x) = fun t i => step^[t] (x i) := by
      funext t; exact hstep_it x t
    rw [hfun, Set.indicator]
    have hmem : (fun t i => step^[t] (x i)) ∈ {π | D.satPath π ψ} ↔
        streamSatPath (fun t i => label (step^[t] (x i))) ψ := ih x
    by_cases h : streamSatPath (fun t i => label (step^[t] (x i))) ψ
    · simp [h, hmem.2 h]
    · simp [h, mt hmem.1 h]
  have hnext_case : ∀ (φ : NQFormula AP l), P_nq φ → P_pa (.next φ) := by
    intro φ ih x
    rw [DTMC.satPath_next, streamSatPath]
    have h1 : (fun i => step^[1] (x i)) = fun i => step (x i) := rfl
    have hshift : (fun t i => label (step^[t] (step (x i)))) =
        fun t i => label (step^[t + 1] (x i)) := by
      funext t i; rw [Function.iterate_succ_apply]
    simpa [h1, hshift] using ih (fun i => step (x i))
  have huntil_case : ∀ (φ₁ φ₂ : NQFormula AP l), P_nq φ₁ → P_nq φ₂ → P_pa (.until φ₁ φ₂) := by
    intro φ₁ φ₂ ih₁ ih₂ x
    rw [DTMC.satPath_until, streamSatPath]
    refine exists_congr fun j => and_congr ?_ (forall₂_congr fun i _ => ?_)
    · have hsh : (fun t k => label (step^[t] (step^[j] (x k)))) =
          fun t k => label (step^[t + j] (x k)) := by
        funext t k; rw [Function.iterate_add_apply]
      simpa [hsh] using ih₂ (fun k => step^[j] (x k))
    · have hsh : (fun t k => label (step^[t] (step^[i] (x k)))) =
          fun t k => label (step^[t + i] (x k)) := by
        funext t k; rw [Function.iterate_add_apply]
      simpa [hsh] using ih₁ (fun k => step^[i] (x k))
  have hatom : ∀ (a : AP) (i : Fin l), P_nq (.atom a i) := by
    intro a i x
    dsimp only [P_nq, D]
    simp [DTMC.compose_label_iff, detDTMC, streamSatNQ]
  have happly : ∀ {k : ℕ} (fn : (Fin k → ℝ) → ℝ) (args : Fin k → ProbExpr AP l),
      (∀ j, P_pr (args j)) → P_pr (.apply fn args) := by
    intro k fn args ih x
    simp only [DTMC.evalProbExpr_apply, streamEvalProb]
    congr 1; funext j; exact ih j x
  refine ⟨fun φ => @NQFormula.recOn AP l P_nq P_pr P_pa φ
      (fun _ => by simp [streamSatNQ])
      hatom
      (fun _ _ ih₁ ih₂ x => by simp [streamSatNQ, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [streamSatNQ, ih x])
      (fun op _ _ ih₁ ih₂ x => by simp [streamSatNQ, ih₁ x, ih₂ x])
      hprob_case happly hnext_case huntil_case,
    fun e => @ProbExpr.recOn AP l P_nq P_pr P_pa e
      (fun _ => by simp [streamSatNQ])
      hatom
      (fun _ _ ih₁ ih₂ x => by simp [streamSatNQ, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [streamSatNQ, ih x])
      (fun op _ _ ih₁ ih₂ x => by simp [streamSatNQ, ih₁ x, ih₂ x])
      hprob_case happly hnext_case huntil_case,
    fun ψ => @PathFormula.recOn AP l P_nq P_pr P_pa ψ
      (fun _ => by simp [streamSatNQ])
      hatom
      (fun _ _ ih₁ ih₂ x => by simp [streamSatNQ, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [streamSatNQ, ih x])
      (fun op _ _ ih₁ ih₂ x => by simp [streamSatNQ, ih₁ x, ih₂ x])
      hprob_case happly hnext_case huntil_case⟩

/-- Scheduler-independent evaluation of a `HyperStateFormula` on a deterministic system
`(step, label)`. -/
@[expose] def evalHyperStateOnDet {S AP : Type*} (step : S → S) (label : S → Set AP) {nSched : ℕ} :
    ∀ {nState : ℕ}, HyperStateFormula AP nSched nState → (Fin nState → S) → Prop
  | _, .forallState _ φ, x =>
    ∀ s : S, evalHyperStateOnDet step label φ (@Fin.snoc _ (fun _ => S) x s)
  | _, .existsState _ φ, x =>
    ∃ s : S, evalHyperStateOnDet step label φ (@Fin.snoc _ (fun _ => S) x s)
  | _, .ofNQ φ, x => streamSatNQ (fun t i => label (step^[t] (x i))) φ

/-- Scheduler-independent evaluation of a `HyperSchedFormula` on a deterministic system. -/
@[expose] def evalHyperSchedOnDet {S AP : Type*} (step : S → S) (label : S → Set AP) :
    ∀ {nSched : ℕ}, HyperSchedFormula AP nSched → Prop
  | _, .forallSched φ => evalHyperSchedOnDet step label φ
  | _, .existsSched φ => evalHyperSchedOnDet step label φ
  | _, .ofState φ => evalHyperStateOnDet step label φ Fin.elim0

@[simp]
theorem evalHyperStateOnDet_forallState {S AP : Type*} (step : S → S) (label : S → Set AP)
    {nSched nState : ℕ} (v : Fin nSched) (φ : HyperStateFormula AP nSched (nState + 1))
    (x : Fin nState → S) :
    evalHyperStateOnDet step label (.forallState v φ) x ↔
      ∀ s : S, evalHyperStateOnDet step label φ (@Fin.snoc _ (fun _ => S) x s) := Iff.rfl

@[simp]
theorem evalHyperStateOnDet_existsState {S AP : Type*} (step : S → S) (label : S → Set AP)
    {nSched nState : ℕ} (v : Fin nSched) (φ : HyperStateFormula AP nSched (nState + 1))
    (x : Fin nState → S) :
    evalHyperStateOnDet step label (.existsState v φ) x ↔
      ∃ s : S, evalHyperStateOnDet step label φ (@Fin.snoc _ (fun _ => S) x s) := Iff.rfl

@[simp]
theorem evalHyperStateOnDet_ofNQ {S AP : Type*} (step : S → S) (label : S → Set AP)
    {nSched nState : ℕ} (φ : NQFormula AP nState) (x : Fin nState → S) :
    evalHyperStateOnDet step label (HyperStateFormula.ofNQ (nSched := nSched) φ) x ↔
      streamSatNQ (fun t i => label (step^[t] (x i))) φ := Iff.rfl

@[simp]
theorem evalHyperSchedOnDet_forallSched {S AP : Type*} (step : S → S) (label : S → Set AP)
    {nSched : ℕ} (φ : HyperSchedFormula AP (nSched + 1)) :
    evalHyperSchedOnDet step label (.forallSched φ) ↔
      evalHyperSchedOnDet step label φ := Iff.rfl

@[simp]
theorem evalHyperSchedOnDet_existsSched {S AP : Type*} (step : S → S) (label : S → Set AP)
    {nSched : ℕ} (φ : HyperSchedFormula AP (nSched + 1)) :
    evalHyperSchedOnDet step label (.existsSched φ) ↔
      evalHyperSchedOnDet step label φ := Iff.rfl

@[simp]
theorem evalHyperSchedOnDet_ofState {S AP : Type*} (step : S → S) (label : S → Set AP)
    {nSched : ℕ} (φ : HyperStateFormula AP nSched 0) :
    evalHyperSchedOnDet step label (.ofState φ) ↔
      evalHyperStateOnDet step label φ Fin.elim0 := Iff.rfl

private theorem detMDP_satHyperState_iff {S AP : Type*} [Fintype S] [Nonempty S]
    (step : S → S) (label : S → Set AP) {nSched nState : ℕ}
    (σEnv : Fin nSched → Scheduler.{0} (detMDP step label))
    (exps : Fin nState → MDP.HyperExperiment (detMDP step label))
    (φ : HyperStateFormula AP nSched nState) :
    (detMDP step label).satHyperState σEnv exps φ ↔
      evalHyperStateOnDet step label φ (fun i => (exps i).state.2) := by
  induction φ with
  | forallState v φ ih =>
    rw [MDP.satHyperState_forallState, evalHyperStateOnDet]
    refine forall_congr' fun s => ?_
    have hsnoc : (fun i => (@Fin.snoc _ (fun _ => MDP.HyperExperiment (detMDP step label))
        exps ⟨σEnv v, ((σEnv v).init s, s)⟩ i).state.2) =
        @Fin.snoc _ (fun _ => S) (fun i => (exps i).state.2) s := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, Fin.snoc_last]
      · intro j; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    simpa [hsnoc] using ih (@Fin.snoc _ (fun _ => MDP.HyperExperiment (detMDP step label))
      exps ⟨σEnv v, ((σEnv v).init s, s)⟩)
  | existsState v φ ih =>
    rw [MDP.satHyperState_existsState, evalHyperStateOnDet]
    refine exists_congr fun s => ?_
    have hsnoc : (fun i => (@Fin.snoc _ (fun _ => MDP.HyperExperiment (detMDP step label))
        exps ⟨σEnv v, ((σEnv v).init s, s)⟩ i).state.2) =
        @Fin.snoc _ (fun _ => S) (fun i => (exps i).state.2) s := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, Fin.snoc_last]
      · intro j; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    simpa [hsnoc] using ih (@Fin.snoc _ (fun _ => MDP.HyperExperiment (detMDP step label))
      exps ⟨σEnv v, ((σEnv v).init s, s)⟩)
  | @ofNQ m φ =>
    rw [MDP.satHyperState_ofNQ, evalHyperStateOnDet]
    let D₁ := (detMDP step label).hyperInducedProductDTMC (fun i => (exps i).sched)
    let D₂ := DTMC.compose (fun _ : Fin m => detDTMC step label)
    let F : (∀ i : Fin m, (exps i).sched.Mode × S) → (Fin m → S) := fun x i => (x i).2
    have hbisim : D₁.satNQ (fun i => (exps i).state) φ ↔
        D₂.satNQ (fun i => (exps i).state.2) φ := by
      refine DTMC.satNQ_of_map_comp D₁ D₂ F ?_ ?_ φ (fun i => (exps i).state)
      · intro x
        ext ⟨i, a⟩
        change (⟨i, a⟩ : Σ _ : Fin m, AP) ∈ D₁.label x ↔ (⟨i, a⟩ : Σ _ : Fin m, AP) ∈ D₂.label (F x)
        rw [MDP.hyperInducedProductDTMC_label_iff, DTMC.compose_label_iff, detMDP_label]
        rfl
      · intro x
        change (D₁.chain x).map F = D₂.chain (F x)
        rw [MDP.hyperInducedProductDTMC_chain_step, DTMC.compose_chain_step]
        have hF : F = fun z i => Prod.snd (z i) := rfl
        rw [hF, pmfPi_map_comp]
        congr 1
        funext i
        exact detMDP_inducedDTMC_map_snd step label (exps i).sched (x i)
    exact hbisim.trans ((detProd_satNQ_iff_streamSatNQ step label).1 φ (fun i => (exps i).state.2))

/-- On a deterministic single-action MDP `detMDP step label`, HyperPCTL satisfaction collapses to
the scheduler-independent evaluation `evalHyperSchedOnDet`. -/
theorem detMDP_satisfiesHyperPCTL_iff {S AP : Type*} [Fintype S] [Nonempty S]
    (step : S → S) (label : S → Set AP) (φ : HyperPCTLFormula AP) :
    (detMDP step label).SatisfiesHyperPCTL φ ↔ evalHyperSchedOnDet step label φ := by
  rw [MDP.satisfiesHyperPCTL_iff]
  suffices ∀ {nSched : ℕ} (σEnv : Fin nSched → Scheduler.{0} (detMDP step label))
      (ψ : HyperSchedFormula AP nSched),
      (detMDP step label).satHyperSched σEnv ψ ↔ evalHyperSchedOnDet step label ψ from
    this Fin.elim0 φ
  intro nSched σEnv ψ
  induction ψ with
  | forallSched ψ ih =>
    rw [MDP.satHyperSched_forallSched, evalHyperSchedOnDet]
    exact ⟨fun h => (ih _).1 (h (Scheduler.canonicalDeterministic.{0} _)),
      fun h σ => (ih _).2 h⟩
  | existsSched ψ ih =>
    rw [MDP.satHyperSched_existsSched, evalHyperSchedOnDet]
    exact ⟨fun ⟨σ, h⟩ => (ih _).1 h,
      fun h => ⟨Scheduler.canonicalDeterministic.{0} _, (ih _).2 h⟩⟩
  | ofState ψ =>
    rw [MDP.satHyperSched_ofState, evalHyperSchedOnDet]
    have h0 : (fun i : Fin 0 =>
        ((Fin.elim0 : Fin 0 → MDP.HyperExperiment (detMDP step label)) i).state.2) =
        Fin.elim0 := funext fun i => Fin.elim0 i
    simpa [h0] using detMDP_satHyperState_iff step label σEnv Fin.elim0 ψ

end DeterministicStreams

/-! ### Backwards Finite-State Automaton Evaluator for Arbitrary `NQFormula` -/

section BackwardsEvaluator

variable {AP : Type*} {l : ℕ}

mutual
  /-- Finite backwards-evaluation state for `NQFormula AP l`. -/
  @[expose] def NQState : NQFormula AP l → Type
    | .tt => Unit
    | .atom _ _ => Bool
    | .and φ₁ φ₂ => NQState φ₁ × NQState φ₂
    | .not φ => NQState φ
    | .rel _ e₁ e₂ => ProbState e₁ × ProbState e₂

  /-- Finite backwards-evaluation state for `ProbExpr AP l`. -/
  @[expose] def ProbState : ProbExpr AP l → Type
    | .prob ψ => PathState ψ
    | .apply (k := k) _ args => ∀ j : Fin k, ProbState (args j)

  /-- Finite backwards-evaluation state for `PathFormula AP l`. -/
  @[expose] def PathState : PathFormula AP l → Type
    | .next φ => Bool × NQState φ
    | .until φ₁ φ₂ => Bool × NQState φ₁ × NQState φ₂
end

mutual
  /-- Every `NQState φ` is finite (`Fintype`). -/
  @[instance_reducible] def fintypeNQState : ∀ (φ : NQFormula AP l), Fintype (NQState φ)
    | .tt => inferInstanceAs (Fintype Unit)
    | .atom _ _ => inferInstanceAs (Fintype Bool)
    | .and φ₁ φ₂ =>
      let _ := fintypeNQState φ₁
      let _ := fintypeNQState φ₂
      inferInstanceAs (Fintype (NQState φ₁ × NQState φ₂))
    | .not φ => fintypeNQState φ
    | .rel _ e₁ e₂ =>
      let _ := fintypeProbState e₁
      let _ := fintypeProbState e₂
      inferInstanceAs (Fintype (ProbState e₁ × ProbState e₂))

  /-- Every `ProbState e` is finite (`Fintype`). -/
  @[instance_reducible] def fintypeProbState : ∀ (e : ProbExpr AP l), Fintype (ProbState e)
    | .prob ψ => fintypePathState ψ
    | .apply (k := k) _ args =>
      let _ : ∀ j : Fin k, Fintype (ProbState (args j)) := fun j => fintypeProbState (args j)
      inferInstanceAs (Fintype (∀ j : Fin k, ProbState (args j)))

  /-- Every `PathState ψ` is finite (`Fintype`). -/
  @[instance_reducible] def fintypePathState : ∀ (ψ : PathFormula AP l), Fintype (PathState ψ)
    | .next φ =>
      let _ := fintypeNQState φ
      inferInstanceAs (Fintype (Bool × NQState φ))
    | .until φ₁ φ₂ =>
      let _ := fintypeNQState φ₁
      let _ := fintypeNQState φ₂
      inferInstanceAs (Fintype (Bool × NQState φ₁ × NQState φ₂))
end

mutual
  /-- Read the Boolean truth value stored in `NQState φ`. -/
  noncomputable def readNQ : ∀ {φ : NQFormula AP l}, NQState φ → Bool
    | .tt, _ => true
    | .atom _ _, b => b
    | .and φ₁ φ₂, (s₁, s₂) => readNQ (φ := φ₁) s₁ && readNQ (φ := φ₂) s₂
    | .not φ, s => !readNQ (φ := φ) s
    | .rel op e₁ e₂, (s₁, s₂) => by
      classical exact decide (op.eval (readProb (e := e₁) s₁) (readProb (e := e₂) s₂))

  /-- Read the real value stored in `ProbState e`. -/
  noncomputable def readProb : ∀ {e : ProbExpr AP l}, ProbState e → ℝ
    | .prob ψ, s => if readPath (ψ := ψ) s then 1 else 0
    | .apply f args, s => f (fun j => readProb (e := args j) (s j))

  /-- Read the Boolean truth value stored in `PathState ψ`. -/
  noncomputable def readPath : ∀ {ψ : PathFormula AP l}, PathState ψ → Bool
    | .next _, (b, _) => b
    | .until _ _, (b, _, _) => b
end

mutual
  /-- Evaluate a stream `w` into `NQState φ`. -/
  noncomputable def evalNQ (w : ℕ → Fin l → Set AP) : ∀ (φ : NQFormula AP l), NQState φ
    | .tt => ()
    | .atom a i => by classical exact decide (a ∈ w 0 i)
    | .and φ₁ φ₂ => (evalNQ w φ₁, evalNQ w φ₂)
    | .not φ => evalNQ w φ
    | .rel _ e₁ e₂ => (evalProb w e₁, evalProb w e₂)

  /-- Evaluate a stream `w` into `ProbState e`. -/
  noncomputable def evalProb (w : ℕ → Fin l → Set AP) : ∀ (e : ProbExpr AP l), ProbState e
    | .prob ψ => evalPath w ψ
    | .apply _ args => fun j => evalProb w (args j)

  /-- Evaluate a stream `w` into `PathState ψ`. -/
  noncomputable def evalPath (w : ℕ → Fin l → Set AP) : ∀ (ψ : PathFormula AP l), PathState ψ
    | .next φ =>
      (by classical exact decide (streamSatNQ (fun t => w (t + 1)) φ), evalNQ w φ)
    | .until φ₁ φ₂ =>
      (by classical exact decide (streamSatPath w (.until φ₁ φ₂)), evalNQ w φ₁, evalNQ w φ₂)
end

mutual
  /-- Backwards one-step transition on `NQState φ` given current label tuple `L`. -/
  noncomputable def stepNQ (L : Fin l → Set AP) : ∀ {φ : NQFormula AP l}, NQState φ → NQState φ
    | .tt, _ => ()
    | .atom a i, _ => by classical exact decide (a ∈ L i)
    | .and φ₁ φ₂, (s₁, s₂) => (stepNQ L (φ := φ₁) s₁, stepNQ L (φ := φ₂) s₂)
    | .not φ, s => stepNQ L (φ := φ) s
    | .rel _ e₁ e₂, (s₁, s₂) => (stepProb L (e := e₁) s₁, stepProb L (e := e₂) s₂)

  /-- Backwards one-step transition on `ProbState e`. -/
  noncomputable def stepProb (L : Fin l → Set AP) :
      ∀ {e : ProbExpr AP l}, ProbState e → ProbState e
    | .prob ψ, s => stepPath L (ψ := ψ) s
    | .apply _ args, s => fun j => stepProb L (e := args j) (s j)

  /-- Backwards one-step transition on `PathState ψ`. -/
  noncomputable def stepPath (L : Fin l → Set AP) :
      ∀ {ψ : PathFormula AP l}, PathState ψ → PathState ψ
    | .next φ, (_, s) => (readNQ (φ := φ) s, stepNQ L (φ := φ) s)
    | .until φ₁ φ₂, (b_next, s₁_next, s₂_next) =>
      let s₁ := stepNQ L (φ := φ₁) s₁_next
      let s₂ := stepNQ L (φ := φ₂) s₂_next
      (readNQ (φ := φ₂) s₂ || (readNQ (φ := φ₁) s₁ && b_next), s₁, s₂)
end

/-- `readNQ (evalNQ w φ)` faithfully captures `streamSatNQ w φ`. -/
theorem readNQ_evalNQ_all :
    (∀ (φ : NQFormula AP l) (w : ℕ → Fin l → Set AP),
      readNQ (evalNQ w φ) = true ↔ streamSatNQ w φ) ∧
    (∀ (e : ProbExpr AP l) (w : ℕ → Fin l → Set AP),
      readProb (evalProb w e) = streamEvalProb w e) ∧
    (∀ (ψ : PathFormula AP l) (w : ℕ → Fin l → Set AP),
      readPath (evalPath w ψ) = true ↔ streamSatPath w ψ) := by
  let P_nq (φ : NQFormula AP l) : Prop :=
    ∀ w : ℕ → Fin l → Set AP, readNQ (evalNQ w φ) = true ↔ streamSatNQ w φ
  let P_pr (e : ProbExpr AP l) : Prop :=
    ∀ w : ℕ → Fin l → Set AP, readProb (evalProb w e) = streamEvalProb w e
  let P_pa (ψ : PathFormula AP l) : Prop :=
    ∀ w : ℕ → Fin l → Set AP, readPath (evalPath w ψ) = true ↔ streamSatPath w ψ
  have hrel : ∀ (op : RelOp) (e₁ e₂ : ProbExpr AP l), P_pr e₁ → P_pr e₂ → P_nq (.rel op e₁ e₂) := by
    intro op e₁ e₂ ih₁ ih₂ w
    classical
    simp [readNQ, evalNQ, streamSatNQ, ih₁ w, ih₂ w]
  have hprob : ∀ (ψ : PathFormula AP l), P_pa ψ → P_pr (.prob ψ) := by
    intro ψ ih w
    classical
    simp only [readProb, evalProb, streamEvalProb]
    by_cases h : streamSatPath w ψ
    · simp [h, (ih w).2 h]
    · have hf : readPath (evalPath w ψ) = false :=
        Bool.eq_false_iff.2 fun ht => h ((ih w).1 ht)
      simp [h, hf]
  have happly : ∀ {k : ℕ} (f : (Fin k → ℝ) → ℝ) (args : Fin k → ProbExpr AP l),
      (∀ j, P_pr (args j)) → P_pr (.apply f args) := by
    intro k f args ih w
    simp only [readProb, evalProb, streamEvalProb]
    congr 1; funext j; exact ih j w
  refine ⟨fun φ => @NQFormula.recOn AP l P_nq P_pr P_pa φ
      (fun _ => by simp [readNQ, streamSatNQ])
      (fun a i w => by classical simp [readNQ, evalNQ, streamSatNQ])
      (fun _ _ ih₁ ih₂ w => by simp [readNQ, evalNQ, streamSatNQ, ih₁ w, ih₂ w])
      (fun _ ih w => by simp [readNQ, evalNQ, streamSatNQ, Bool.eq_false_iff, ih w])
      hrel hprob happly
      (fun _ _ w => by classical simp [readPath, evalPath, streamSatPath])
      (fun _ _ _ _ w => by classical simp [readPath, evalPath]),
    fun e => @ProbExpr.recOn AP l P_nq P_pr P_pa e
      (fun _ => by simp [readNQ, streamSatNQ])
      (fun a i w => by classical simp [readNQ, evalNQ, streamSatNQ])
      (fun _ _ ih₁ ih₂ w => by simp [readNQ, evalNQ, streamSatNQ, ih₁ w, ih₂ w])
      (fun _ ih w => by simp [readNQ, evalNQ, streamSatNQ, Bool.eq_false_iff, ih w])
      hrel hprob happly
      (fun _ _ w => by classical simp [readPath, evalPath, streamSatPath])
      (fun _ _ _ _ w => by classical simp [readPath, evalPath]),
    fun ψ => @PathFormula.recOn AP l P_nq P_pr P_pa ψ
      (fun _ => by simp [readNQ, streamSatNQ])
      (fun a i w => by classical simp [readNQ, evalNQ, streamSatNQ])
      (fun _ _ ih₁ ih₂ w => by simp [readNQ, evalNQ, streamSatNQ, ih₁ w, ih₂ w])
      (fun _ ih w => by simp [readNQ, evalNQ, streamSatNQ, Bool.eq_false_iff, ih w])
      hrel hprob happly
      (fun _ _ w => by classical simp [readPath, evalPath, streamSatPath])
      (fun _ _ _ _ w => by classical simp [readPath, evalPath])⟩

/-- One-step backwards recursion: `evalNQ w φ = stepNQ (w 0) (evalNQ (shift w) φ)`. -/
theorem evalNQ_eq_stepNQ_all :
    (∀ (φ : NQFormula AP l) (w : ℕ → Fin l → Set AP),
      evalNQ w φ = stepNQ (w 0) (evalNQ (fun t => w (t + 1)) φ)) ∧
    (∀ (e : ProbExpr AP l) (w : ℕ → Fin l → Set AP),
      evalProb w e = stepProb (w 0) (evalProb (fun t => w (t + 1)) e)) ∧
    (∀ (ψ : PathFormula AP l) (w : ℕ → Fin l → Set AP),
      evalPath w ψ = stepPath (w 0) (evalPath (fun t => w (t + 1)) ψ)) := by
  let P_nq (φ : NQFormula AP l) : Prop :=
    ∀ w, evalNQ w φ = stepNQ (w 0) (evalNQ (fun t => w (t + 1)) φ)
  let P_pr (e : ProbExpr AP l) : Prop :=
    ∀ w, evalProb w e = stepProb (w 0) (evalProb (fun t => w (t + 1)) e)
  let P_pa (ψ : PathFormula AP l) : Prop :=
    ∀ w, evalPath w ψ = stepPath (w 0) (evalPath (fun t => w (t + 1)) ψ)
  have hand : ∀ (φ₁ φ₂ : NQFormula AP l), P_nq φ₁ → P_nq φ₂ → P_nq (.and φ₁ φ₂) := by
    intro φ₁ φ₂ ih₁ ih₂ w; rw [evalNQ, evalNQ, stepNQ]; exact Prod.ext (ih₁ w) (ih₂ w)
  have hnot : ∀ (φ : NQFormula AP l), P_nq φ → P_nq (.not φ) := by
    intro φ ih w
    change evalNQ w φ = stepNQ (w 0) (evalNQ (fun t => w (t + 1)) φ)
    exact ih w
  have hrel : ∀ (op : RelOp) (e₁ e₂ : ProbExpr AP l),
      P_pr e₁ → P_pr e₂ → P_nq (.rel op e₁ e₂) := by
    intro op e₁ e₂ ih₁ ih₂ w; rw [evalNQ, evalNQ, stepNQ]; exact Prod.ext (ih₁ w) (ih₂ w)
  have hprob : ∀ (ψ : PathFormula AP l), P_pa ψ → P_pr (.prob ψ) := by
    intro ψ ih w
    change evalPath w ψ = stepPath (w 0) (evalPath (fun t => w (t + 1)) ψ)
    exact ih w
  have happly : ∀ {k : ℕ} (f : (Fin k → ℝ) → ℝ) (args : Fin k → ProbExpr AP l),
      (∀ j, P_pr (args j)) → P_pr (.apply f args) := by
    intro k f args ih w
    change (fun j => evalProb w (args j)) =
      (fun j => stepProb (w 0) (evalProb (fun t => w (t + 1)) (args j)))
    funext j; exact ih j w
  have hnext : ∀ (φ : NQFormula AP l), P_nq φ → P_pa (.next φ) := by
    intro φ ih w
    classical
    rw [evalPath, evalPath, stepPath]
    refine Prod.ext ?_ (ih w)
    exact Bool.eq_iff_iff.2 (by
      rw [decide_eq_true_iff, (readNQ_evalNQ_all (AP := AP) (l := l)).1 φ])
  have huntil : ∀ (φ₁ φ₂ : NQFormula AP l), P_nq φ₁ → P_nq φ₂ → P_pa (.until φ₁ φ₂) := by
    intro φ₁ φ₂ ih₁ ih₂ w
    classical
    rw [evalPath, evalPath, stepPath]
    have hs1 := ih₁ w
    have hs2 := ih₂ w
    refine Prod.ext ?_ (Prod.ext hs1 hs2)
    dsimp only
    rw [← hs1, ← hs2]
    refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff,
      (readNQ_evalNQ_all (AP := AP) (l := l)).1 φ₁,
      (readNQ_evalNQ_all (AP := AP) (l := l)).1 φ₂]
    simp only [streamSatPath]
    constructor
    · rintro ⟨j, hj2, hj1⟩
      cases j with
      | zero => exact Or.inl (by simpa using hj2)
      | succ j =>
        refine Or.inr ⟨by simpa using hj1 0 (Nat.succ_pos j), j, ?_, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj2
        · intro i hi
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hj1 (i + 1) (Nat.succ_lt_succ hi)
    · rintro (h2 | ⟨h1, j, hj2, hj1⟩)
      · exact ⟨0, by simpa using h2, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · refine ⟨j + 1, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj2, fun i hi => ?_⟩
        cases i with
        | zero => simpa using h1
        | succ i =>
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hj1 i (Nat.lt_of_succ_lt_succ hi)
  refine ⟨fun φ => @NQFormula.recOn AP l P_nq P_pr P_pa φ
      (fun _ => rfl) (fun _ _ _ => rfl) hand hnot hrel hprob happly hnext huntil,
    fun e => @ProbExpr.recOn AP l P_nq P_pr P_pa e
      (fun _ => rfl) (fun _ _ _ => rfl) hand hnot hrel hprob happly hnext huntil,
    fun ψ => @PathFormula.recOn AP l P_nq P_pr P_pa ψ
      (fun _ => rfl) (fun _ _ _ => rfl) hand hnot hrel hprob happly hnext huntil⟩

/-- Backwards fold of `stepNQ` over the first `k` letters of stream `w`. -/
noncomputable def stepPrefix {φ : NQFormula AP l} :
    (ℕ → Fin l → Set AP) → ℕ → NQState φ → NQState φ
  | _, 0, s => s
  | w, k + 1, s => stepNQ (w 0) (stepPrefix (fun t => w (t + 1)) k s)

theorem evalNQ_eq_stepPrefix (φ : NQFormula AP l) (w : ℕ → Fin l → Set AP) (k : ℕ) :
    evalNQ w φ = stepPrefix w k (evalNQ (fun t => w (t + k)) φ) := by
  induction k generalizing w with
  | zero => simp [stepPrefix]
  | succ k ih =>
    rw [stepPrefix, (evalNQ_eq_stepNQ_all (AP := AP) (l := l)).1 φ w, ih (fun t => w (t + 1))]
    rfl

theorem stepPrefix_congr {φ : NQFormula AP l} {w₁ w₂ : ℕ → Fin l → Set AP} (k : ℕ)
    (h : ∀ t < k, w₁ t = w₂ t) (s : NQState φ) :
    stepPrefix w₁ k s = stepPrefix w₂ k s := by
  induction k generalizing w₁ w₂ with
  | zero => rfl
  | succ k ih =>
    simp only [stepPrefix, h 0 (Nat.succ_pos k)]
    rw [ih (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))]

theorem stepPrefix_add {φ : NQFormula AP l} (w : ℕ → Fin l → Set AP) (a b : ℕ) (s : NQState φ) :
    stepPrefix w (a + b) s = stepPrefix w a (stepPrefix (fun t => w (t + a)) b s) := by
  induction a generalizing w with
  | zero => simp [stepPrefix]
  | succ a ih =>
    have hre : a + 1 + b = (a + b) + 1 := by omega
    rw [hre, stepPrefix, stepPrefix, ih (fun t => w (t + 1))]
    rfl

theorem stepPrefix_periodic {φ : NQFormula AP l} (w B : ℕ → Fin l → Set AP) (d r : ℕ)
    (hper : ∀ j < r, ∀ t < d, w (j * d + t) = B t) (s : NQState φ) :
    stepPrefix w (r * d) s = (stepPrefix B d)^[r] s := by
  induction r generalizing w with
  | zero => simp [stepPrefix]
  | succ r ih =>
    have hre : (r + 1) * d = d + r * d := by ring
    rw [hre, stepPrefix_add, Function.iterate_succ_apply']
    have h1 : stepPrefix (φ := φ) w d = stepPrefix (φ := φ) B d := by
      funext s'
      exact stepPrefix_congr d (fun t ht => by simpa using hper 0 (Nat.succ_pos r) t ht) s'
    rw [h1]
    congr 1
    exact ih (fun t => w (t + d)) (fun j hj t ht => by
      have h := hper (j + 1) (Nat.succ_lt_succ hj) t ht
      have hidx : (j + 1) * d + t = j * d + t + d := by ring
      rwa [hidx] at h)

end BackwardsEvaluator


end Papers.arxiv_2307_05282

end
