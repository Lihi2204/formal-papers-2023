module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Papers.arxiv_2309_10887.GroverSubroutine
public import Papers.arxiv_2309_10887.ImperfectEquivalence
public import Papers.arxiv_2309_10887.IdealEquivalenceLearner
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 & Theorem 1.1: Upper Bound on Quantum PAC Learning Complexity

This module compiles Algorithm 2 (Section 4) driven by Algorithm 1 (Section 3) into a single
coherent `QuantumOracleCircuit` using deferred measurement (`composeAdaptiveGrover`), and combines
it with our unconditional ideal equivalence-query learner `BoostEQ` to prove:

- **Equation `(eqn:implicit_ub)`** (`quantum_pac_of_idealEq`): any ideal equivalence-query learner
  making `T_E` queries at `(ε/4, δ/2)` yields a coherent quantum PAC learner making
  `imperfectEqBudget T_E (1/4) (δ/2) * groverQueryCount (ε/4)` queries to `Q` and `Q†`.
- **Theorem 1.1 (`eqn:q_upp_bound`)** (`quantum_pac_upper_bound` and the sharper
  `quantum_pac_upper_bound_log_cube`): every concept class `C` of VC dimension at most `d` on a
  finite domain `X` can be `(ε, δ)`-quantum PAC learned using
  `O((1 / √ε) * (d + log (1 / δ)) * log⁹ (1 / ε))` (in fact `log³ (1 / ε)`) oracle calls to `Q`
  and `Q†`.
-/

public section

namespace Papers.arxiv_2309_10887

open scoped ENNReal
open Finset Cslib.Quantum Cslib.Probability.PMF Cslib.MachineLearning.PACLearning

/-! ### Classical adaptive sequence representation of Algorithm 2 -/

section AdaptiveSeq

variable {X : Type*}

/-- Distribution over `R`-step outcome transcripts produced by adaptively querying `IEQ` on
`nextH r (prefix σ r)` at round `r = 0, ..., R - 1`. -/
noncomputable def runAdaptiveSeq (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (IEQ : (X → Bool) → PMF (X × Bool)) : ∀ R : ℕ, PMF (Fin R → X × Bool)
  | 0 => PMF.pure Fin.elim0
  | R + 1 =>
      (runAdaptiveSeq nextH IEQ R).bind fun pref =>
        (IEQ (nextH R pref)).map fun xb => Fin.snoc (α := fun _ => X × Bool) pref xb

theorem runAdaptiveSeq_apply [Finite X] (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (IEQ : (X → Bool) → PMF (X × Bool)) :
    ∀ (R : ℕ) (σ : Fin R → X × Bool),
      runAdaptiveSeq nextH IEQ R σ =
        ∏ r : Fin R, IEQ (nextH r.1 fun i : Fin r.1 => σ ⟨i.1, i.2.trans r.2⟩) (σ r) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  intro R
  induction R with
  | zero =>
      intro σ
      have hσ : σ = Fin.elim0 := funext fun i => i.elim0
      subst hσ
      simp [runAdaptiveSeq]
  | succ R ih =>
      intro σ
      rw [runAdaptiveSeq, PMF.bind_apply, tsum_fintype]
      set pref0 : Fin R → X × Bool := fun i => σ i.castSucc
      rw [sum_eq_single pref0]
      · rw [ih pref0, PMF.map_apply, tsum_fintype, sum_eq_single (σ (Fin.last R))]
        · have hsnoc : σ = Fin.snoc (α := fun _ => X × Bool) pref0 (σ (Fin.last R)) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp [pref0]
          rw [ite_eq_left hsnoc, Fin.prod_univ_castSucc]
          rfl
        · intro xb _ hne
          have hnot : σ ≠ Fin.snoc (α := fun _ => X × Bool) pref0 xb := by
            intro h
            apply hne
            have := congrFun h (Fin.last R)
            simpa using this.symm
          simp [hnot]
        · intro hnot; exact absurd (mem_univ _) hnot
      · intro pref _ hne
        have hzero : ((IEQ (nextH R pref)).map
            (fun xb => Fin.snoc (α := fun _ => X × Bool) pref xb)) σ = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine sum_eq_zero fun xb _ => ?_
          have hnot : σ ≠ Fin.snoc (α := fun _ => X × Bool) pref xb := by
            intro h
            apply hne
            funext i
            have := congrFun h i.castSucc
            simpa [pref0] using this.symm
          simp [hnot]
        rw [hzero, mul_zero]
      · intro hnot; exact absurd (mem_univ _) hnot

private theorem runAdaptiveSeq_peel_head [Finite X]
    (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (IEQ : (X → Bool) → PMF (X × Bool)) (R : ℕ) :
    runAdaptiveSeq nextH IEQ (R + 1) =
      (IEQ (nextH 0 Fin.elim0)).bind fun xb0 =>
        (runAdaptiveSeq (fun r pref =>
            nextH (r + 1) (Fin.cons (α := fun _ => X × Bool) xb0 pref)) IEQ R).map
          (Fin.cons (α := fun _ => X × Bool) xb0) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  apply PMF.ext
  intro σ
  rw [runAdaptiveSeq_apply, PMF.bind_apply, tsum_fintype]
  rw [sum_eq_single (σ 0)]
  · rw [PMF.map_apply, tsum_fintype]
    set rest0 : Fin R → X × Bool := fun i => σ i.succ
    rw [sum_eq_single rest0]
    · have hcons : σ = Fin.cons (α := fun _ => X × Bool) (σ 0) rest0 := by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp [rest0]
      rw [ite_eq_left hcons, runAdaptiveSeq_apply, Fin.prod_univ_succ]
      congr 1
      · exact congrArg (fun p => IEQ (nextH 0 p) (σ 0)) (funext fun i => i.elim0)
      · refine prod_congr rfl fun r _ => ?_
        congr 1
        dsimp only [Fin.val_succ]
        have harg : (fun i : Fin (r.1 + 1) => σ ⟨i.1, i.2.trans r.succ.2⟩) =
            Fin.cons (α := fun _ => X × Bool) (σ 0)
              (fun i : Fin r.1 => rest0 ⟨i.1, i.2.trans r.2⟩) := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp [rest0]
        rw [harg]
    · intro rest _ hne
      have hnot : σ ≠ Fin.cons (α := fun _ => X × Bool) (σ 0) rest := by
        intro h
        apply hne
        funext i
        have := congrFun h i.succ
        simpa [rest0] using this.symm
      simp [hnot]
    · intro hnot; exact absurd (mem_univ _) hnot
  · intro xb0 _ hne
    have hzero : ((runAdaptiveSeq (fun r pref =>
        nextH (r + 1) (Fin.cons (α := fun _ => X × Bool) xb0 pref)) IEQ R).map
        (Fin.cons (α := fun _ => X × Bool) xb0)) σ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine sum_eq_zero fun rest _ => ?_
      have hnot : σ ≠ Fin.cons (α := fun _ => X × Bool) xb0 rest := by
        intro h
        apply hne
        have := congrFun h 0
        simpa using this.symm
      simp [hnot]
    rw [hzero, mul_zero]
  · intro hnot; exact absurd (mem_univ _) hnot

/-- Classical state of Algorithm 2: remaining query tree plus query history. -/
private abbrev Alg2State (X : Type*) := (Σ n : ℕ, EqQueryTree X n) × List (X → Bool)

private def alg2Step (st : Alg2State X) (xb : X × Bool) : Alg2State X :=
  match st with
  | (⟨n, .output h⟩, hist) => (⟨n, .output h⟩, hist)
  | (⟨n + 1, .query h onYes onCe⟩, hist) =>
      if xb.2 ≠ h xb.1 then (⟨n, onCe xb⟩, h :: hist)
      else (⟨n + 1, .query h onYes onCe⟩, h :: hist)

private def alg2Fold (st : Alg2State X) : ∀ r : ℕ, (Fin r → X × Bool) → Alg2State X
  | 0, _ => st
  | r + 1, σ => alg2Fold (alg2Step st (σ 0)) r (fun i => σ i.succ)

private def alg2CurrentHyp (st : Alg2State X) : X → Bool :=
  match st with
  | (⟨_, .output h⟩, _) => h
  | (⟨_, .query h _ _⟩, _) => h

private noncomputable def alg2Finish (st : Alg2State X) : X → Bool :=
  match st with
  | (⟨_, .output h⟩, _) => h
  | (⟨_, .query _ _ _⟩, hist) => listMajorityVote hist

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

private theorem runAdaptiveSeq_map_alg2Finish [Finite X] (IEQ : (X → Bool) → PMF (X × Bool)) :
    ∀ (R : ℕ) (st : Alg2State X),
      (runAdaptiveSeq (fun r pref => alg2CurrentHyp (alg2Fold st r pref)) IEQ R).map
        (fun σ => alg2Finish (alg2Fold st R σ)) =
      (runImperfectEqTrace IEQ st.1.2 R st.2).map Prod.fst := by
  intro R
  induction R with
  | zero =>
      intro ⟨⟨n, t⟩, hist⟩
      cases t with
      | output h => simp [runAdaptiveSeq, runImperfectEqTrace_output, alg2Fold, alg2Finish]
      | query h onYes onCe =>
          simp [runAdaptiveSeq, runImperfectEqTrace_query_zero, alg2Fold, alg2Finish]
  | succ R ih =>
      intro ⟨⟨n, t⟩, hist⟩
      rw [runAdaptiveSeq_peel_head, PMF.map_bind]
      simp_rw [PMF.map_comp]
      cases t with
      | output h =>
          rw [runImperfectEqTrace_output, pmf_map_pure]
          have hconst : ∀ xb0 : X × Bool,
              ((runAdaptiveSeq (fun r pref => alg2CurrentHyp (alg2Fold (⟨n, .output h⟩, hist)
                  (r + 1) (Fin.cons (α := fun _ => X × Bool) xb0 pref))) IEQ R).map
                ((fun σ => alg2Finish (alg2Fold (⟨n, .output h⟩, hist) (R + 1) σ)) ∘
                  Fin.cons (α := fun _ => X × Bool) xb0)) = PMF.pure h := by
            intro xb0
            have hstep : alg2Step (⟨n, .output h⟩, hist) xb0 = (⟨n, .output h⟩, hist) := rfl
            have hih := ih (⟨n, .output h⟩, hist)
            rw [runImperfectEqTrace_output, pmf_map_pure] at hih
            have hf1 : (fun r pref => alg2CurrentHyp (alg2Fold (⟨n, .output h⟩, hist) (r + 1)
                (Fin.cons (α := fun _ => X × Bool) xb0 pref))) =
                (fun r pref => alg2CurrentHyp (alg2Fold (⟨n, .output h⟩, hist) r pref)) := by
              funext r pref; simp [alg2Fold, hstep]
            have hf2 : ((fun σ => alg2Finish (alg2Fold (⟨n, .output h⟩, hist) (R + 1) σ)) ∘
                Fin.cons (α := fun _ => X × Bool) xb0) =
                (fun σ => alg2Finish (alg2Fold (⟨n, .output h⟩, hist) R σ)) := by
              funext σ; simp [alg2Fold, hstep]
            rw [hf1, hf2]
            exact hih
          simp_rw [hconst]
          exact PMF.bind_const _ _
      | @query n' h onYes onCe =>
          rw [runImperfectEqTrace_query_succ, PMF.map_bind]
          congr 1
          funext xb0
          by_cases hce : xb0.2 ≠ h xb0.1
          · rw [ite_eq_left hce]
            have hstep : alg2Step (⟨n' + 1, .query h onYes onCe⟩, hist) xb0 =
                (⟨n', onCe xb0⟩, h :: hist) := by simp [alg2Step, hce]
            have hih := ih (⟨n', onCe xb0⟩, h :: hist)
            have hf1 : (fun r pref => alg2CurrentHyp (alg2Fold (⟨n' + 1, .query h onYes onCe⟩, hist)
                (r + 1) (Fin.cons (α := fun _ => X × Bool) xb0 pref))) =
                (fun r pref => alg2CurrentHyp (alg2Fold (⟨n', onCe xb0⟩, h :: hist) r pref)) := by
              funext r pref; simp [alg2Fold, hstep]
            have hf2 : ((fun σ => alg2Finish (alg2Fold (⟨n' + 1, .query h onYes onCe⟩, hist)
                (R + 1) σ)) ∘ Fin.cons (α := fun _ => X × Bool) xb0) =
                (fun σ => alg2Finish (alg2Fold (⟨n', onCe xb0⟩, h :: hist) R σ)) := by
              funext σ; simp [alg2Fold, hstep]
            rw [hf1, hf2]
            exact hih
          · rw [ite_eq_right hce]
            have hstep : alg2Step (⟨n' + 1, .query h onYes onCe⟩, hist) xb0 =
                (⟨n' + 1, .query h onYes onCe⟩, h :: hist) := by simp [alg2Step, hce]
            have hih := ih (⟨n' + 1, .query h onYes onCe⟩, h :: hist)
            have hf1 : (fun r pref => alg2CurrentHyp (alg2Fold (⟨n' + 1, .query h onYes onCe⟩, hist)
                (r + 1) (Fin.cons (α := fun _ => X × Bool) xb0 pref))) =
                (fun r pref => alg2CurrentHyp (alg2Fold (⟨n' + 1, .query h onYes onCe⟩, h :: hist)
                  r pref)) := by
              funext r pref; simp [alg2Fold, hstep]
            have hf2 : ((fun σ => alg2Finish (alg2Fold (⟨n' + 1, .query h onYes onCe⟩, hist)
                (R + 1) σ)) ∘ Fin.cons (α := fun _ => X × Bool) xb0) =
                (fun σ => alg2Finish (alg2Fold (⟨n' + 1, .query h onYes onCe⟩, h :: hist)
                  R σ)) := by
              funext σ; simp [alg2Fold, hstep]
            rw [hf1, hf2]
            exact hih

end AdaptiveSeq

/-! ### Deferred-measurement sequential composition of `groverCircuit` -/

section DeferredMeasurement

variable {X : Type*} {Anc : Type*} [Fintype X] [Fintype Anc]

/-- Workspace for `R` sequentially composed runs of `groverCircuit`: one active Grover workspace
paired with `R` parked full-subroutine registers `Fin R → ((X × Bool) × Anc) × GroverWork`. -/
abbrev AdaptiveWork (X : Type*) (Anc : Type*) (M R : ℕ) :=
  GroverWork X Anc M × (Fin R → ((X × Bool) × Anc) × GroverWork X Anc M)

/-- Unitary induced by a bijection `e : ι ≃ ι` on basis indices. -/
private noncomputable def permUnitary {ι : Type*} [Fintype ι] (e : ι ≃ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun i => v.ofLp (e i)
      invFun := fun v => WithLp.toLp 2 fun i => v.ofLp (e.symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  norm_map' := fun v => by
    have hsq : ‖WithLp.toLp 2 (fun i : ι => v.ofLp (e i))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun i => ‖v.ofLp i‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem permUnitary_apply {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    (permUnitary e v).ofLp i = v.ofLp (e i) := by
  rfl

/-- Unitary swapping the active subroutine register `(a, w)` with parked slot `r` of `f`. -/
private noncomputable def slotSwap {R : ℕ} [DecidableEq (Fin R)] {A W : Type*}
    [Fintype A] [Fintype W] (r : Fin R) :
    EuclideanSpace ℂ (A × (W × (Fin R → A × W))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (A × (W × (Fin R → A × W))) :=
  permUnitary
    { toFun := fun ⟨a, w, f⟩ => ((f r).1, (f r).2, Function.update f r (a, w))
      invFun := fun ⟨a, w, f⟩ => ((f r).1, (f r).2, Function.update f r (a, w))
      left_inv := fun ⟨a, w, f⟩ => by
        simp only [Function.update_self, Prod.mk.eta, Function.update_idem,
          Function.update_eq_self]
      right_inv := fun ⟨a, w, f⟩ => by
        simp only [Function.update_self, Prod.mk.eta, Function.update_idem,
          Function.update_eq_self] }

private theorem slotSwap_apply {R : ℕ} [DecidableEq (Fin R)] {A W : Type*}
    [Fintype A] [Fintype W] (r : Fin R) (v : EuclideanSpace ℂ (A × (W × (Fin R → A × W))))
    (a : A) (w : W) (f : Fin R → A × W) :
    (slotSwap r v).ofLp (a, w, f) = v.ofLp ((f r).1, (f r).2, Function.update f r (a, w)) := by
  rfl

/-- Block-diagonal unitary on `A × (W × P)` applying unitary `U p` to the `(A × W)` slice for
each parked basis configuration `p : P`. -/
private noncomputable def ctrlOnParked {A W P : Type*} [Fintype A] [Fintype W] [Fintype P]
    (U : P → (EuclideanSpace ℂ (A × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × W))) :
    EuclideanSpace ℂ (A × (W × P)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × (W × P)) where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun ⟨a, w, p⟩ =>
        (U p (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p))).ofLp (a, w)
      invFun := fun v => WithLp.toLp 2 fun ⟨a, w, p⟩ =>
        ((U p).symm (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p))).ofLp (a, w)
      map_add' := fun v₁ v₂ => by
        ext ⟨a, w, p⟩
        have hadd : (WithLp.toLp 2 fun aw : A × W => (v₁ + v₂).ofLp (aw.1, aw.2, p)) =
            (WithLp.toLp 2 fun aw : A × W => v₁.ofLp (aw.1, aw.2, p)) +
            (WithLp.toLp 2 fun aw : A × W => v₂.ofLp (aw.1, aw.2, p)) := by ext aw; rfl
        change (U p _).ofLp (a, w) = (U p _).ofLp (a, w) + (U p _).ofLp (a, w)
        rw [hadd, map_add]; rfl
      map_smul' := fun c v => by
        ext ⟨a, w, p⟩
        have hsm : (WithLp.toLp 2 fun aw : A × W => (c • v).ofLp (aw.1, aw.2, p)) =
            c • (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p)) := by ext aw; rfl
        change (U p _).ofLp (a, w) = c * (U p _).ofLp (a, w)
        rw [hsm, map_smul]; rfl
      left_inv := fun v => by
        ext ⟨a, w, p⟩
        have hslice : (WithLp.toLp 2 fun aw : A × W =>
            (U p (WithLp.toLp 2 fun aw' : A × W => v.ofLp (aw'.1, aw'.2, p))).ofLp aw) =
            U p (WithLp.toLp 2 fun aw' : A × W => v.ofLp (aw'.1, aw'.2, p)) := by ext aw; rfl
        change ((U p).symm _).ofLp (a, w) = v.ofLp (a, w, p)
        rw [hslice, (U p).symm_apply_apply]
      right_inv := fun v => by
        ext ⟨a, w, p⟩
        have hslice : (WithLp.toLp 2 fun aw : A × W =>
            ((U p).symm (WithLp.toLp 2 fun aw' : A × W => v.ofLp (aw'.1, aw'.2, p))).ofLp aw) =
            (U p).symm (WithLp.toLp 2 fun aw' : A × W => v.ofLp (aw'.1, aw'.2, p)) := by ext aw; rfl
        change (U p _).ofLp (a, w) = v.ofLp (a, w, p)
        rw [hslice, (U p).apply_symm_apply] }
  norm_map' := fun v => by
    have hsq : ‖WithLp.toLp 2 (fun q : A × (W × P) =>
        (U q.2.2 (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, q.2.2))).ofLp
          (q.1, q.2.1))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      let re : A × (W × P) ≃ P × (A × W) :=
        { toFun := fun ⟨a, w, p⟩ => (p, (a, w))
          invFun := fun ⟨p, a, w⟩ => (a, w, p)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.sum_comp re.symm, ← Equiv.sum_comp re.symm, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      have hnorm := (U p).norm_map (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p))
      have hsq' : ‖U p (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p))‖ ^ 2 =
          ‖WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p)‖ ^ 2 := by rw [hnorm]
      simp only [EuclideanSpace.norm_sq_eq] at hsq'
      simpa only [re, Equiv.coe_fn_symm_mk] using hsq'
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem ctrlOnParked_apply {A W P : Type*} [Fintype A] [Fintype W] [Fintype P]
    (U : P → (EuclideanSpace ℂ (A × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × W)))
    (v : EuclideanSpace ℂ (A × (W × P))) (a : A) (w : W) (p : P) :
    (ctrlOnParked U v).ofLp (a, w, p) =
      (U p (WithLp.toLp 2 fun aw : A × W => v.ofLp (aw.1, aw.2, p))).ofLp (a, w) := by
  rfl

/-- `R`-fold tensor power `|v⟩^{⊗ R}` on `Fin R → B`. -/
private noncomputable def tensorFin {B : Type*} (v : EuclideanSpace ℂ B) (R : ℕ) :
    EuclideanSpace ℂ (Fin R → B) :=
  WithLp.toLp 2 fun f => ∏ r : Fin R, v.ofLp (f r)

private theorem tensorFin_apply {B : Type*} (v : EuclideanSpace ℂ B) (R : ℕ)
    (f : Fin R → B) :
    (tensorFin v R).ofLp f = ∏ r : Fin R, v.ofLp (f r) := by
  rfl

private theorem norm_tensorFin {B : Type*} [Fintype B] (v : EuclideanSpace ℂ B) (hv : ‖v‖ = 1)
    (R : ℕ) :
    ‖tensorFin v R‖ = 1 := by
  have hsq : ‖tensorFin v R‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    have hprod : ∑ f : Fin R → B, ‖(tensorFin v R).ofLp f‖ ^ 2 =
        ∑ f : Fin R → B, ∏ r : Fin R, ‖v.ofLp (f r)‖ ^ 2 := by
      refine sum_congr rfl fun f _ => ?_
      rw [tensorFin_apply, norm_prod, prod_pow]
    rw [hprod, ← Fintype.prod_sum (fun (_ : Fin R) (b : B) => ‖v.ofLp b‖ ^ 2)]
    have h1 : ∑ b : B, ‖v.ofLp b‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
    simp [h1]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Readout of a parked Grover register `b : ((X × Bool) × Anc) × GroverWork X Anc M`. -/
private def groverSlotOut {M : ℕ} (b : ((X × Bool) × Anc) × GroverWork X Anc M) : X × Bool :=
  b.2.2.1

private noncomputable def adaptiveCtrlStep [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (ε_g : ℝ) (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool) (R : ℕ)
    (r : ℕ) (s : Fin (groverQueryCount ε_g + 1)) :
    EuclideanSpace ℂ (((X × Bool) × Anc) × AdaptiveWork X Anc (groverRange ε_g) R) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((X × Bool) × Anc) × AdaptiveWork X Anc (groverRange ε_g) R) :=
  if hr : r < R then
    ctrlOnParked fun f =>
      (groverCircuit inState hin
        (univ.filter fun p : X × Bool =>
          p.2 ≠ nextH r (fun i : Fin r => groverSlotOut (f ⟨i.1, i.2.trans hr⟩)) p.1)
        ε_g).step s
  else
    LinearIsometryEquiv.refl ℂ _

/-- Coherent deferred-measurement quantum circuit executing `R` adaptive rounds of Algorithm 1
(`groverCircuit`), using `R * groverQueryCount ε_g` queries to `Q` and `Q†`. -/
noncomputable def composeAdaptiveGrover [DecidableEq X] {O : Type*}
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (ε_g : ℝ) (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (R : ℕ) (hR : 0 < R) (finalOut : (Fin R → X × Bool) → O) :
    QuantumOracleCircuit X Anc (AdaptiveWork X Anc (groverRange ε_g) R) O
      (R * groverQueryCount ε_g) :=
  let M := groverRange ε_g
  let k := groverQueryCount ε_g
  have hk : 0 < k := groverQueryCount_pos ε_g
  let initSub : EuclideanSpace ℂ (((X × Bool) × Anc) × GroverWork X Anc M) :=
    (groverCircuit inState hin ∅ ε_g).init
  { isInv := fun t => (groverCircuit inState hin ∅ ε_g).isInv ⟨t.1 % k, Nat.mod_lt t.1 hk⟩
    step := fun t =>
      if ht0 : t.1 = 0 then
        adaptiveCtrlStep inState hin ε_g nextH R 0 0
      else if htEnd : t.1 = R * k then
        (adaptiveCtrlStep inState hin ε_g nextH R (R - 1) ⟨k, Nat.lt_succ_self k⟩).trans
          (slotSwap ⟨R - 1, Nat.sub_lt hR Nat.one_pos⟩)
      else if t.1 % k = 0 then
        let r := t.1 / k
        (adaptiveCtrlStep inState hin ε_g nextH R (r - 1) ⟨k, Nat.lt_succ_self k⟩).trans
          ((slotSwap ⟨r - 1, by
              have hle : t.1 ≤ R * k := Nat.lt_succ_iff.mp t.2
              have hlt : t.1 < R * k := lt_of_le_of_ne hle htEnd
              have hrlt : r < R := (Nat.div_lt_iff_lt_mul hk).mpr hlt
              omega⟩).trans
            (adaptiveCtrlStep inState hin ε_g nextH R r 0))
      else
        adaptiveCtrlStep inState hin ε_g nextH R (t.1 / k)
          ⟨t.1 % k, (Nat.mod_lt t.1 hk).trans (Nat.lt_succ_self k)⟩
    init := WithLp.toLp 2 fun ⟨a, w, f⟩ =>
      initSub.ofLp (a, w) * (tensorFin initSub R).ofLp f
    norm_init := by
      have hsub1 : ‖initSub‖ = 1 := (groverCircuit inState hin ∅ ε_g).norm_init
      have htf1 : ‖tensorFin initSub R‖ = 1 := norm_tensorFin initSub hsub1 R
      have hsq : ‖WithLp.toLp 2 (fun q : ((X × Bool) × Anc) × AdaptiveWork X Anc M R =>
          initSub.ofLp (q.1, q.2.1) * (tensorFin initSub R).ofLp q.2.2)‖ ^ 2 = 1 ^ 2 := by
        let re : ((X × Bool) × Anc) × AdaptiveWork X Anc M R ≃
            (((X × Bool) × Anc) × GroverWork X Anc M) ×
              (Fin R → ((X × Bool) × Anc) × GroverWork X Anc M) :=
          { toFun := fun ⟨a, w, f⟩ => ((a, w), f)
            invFun := fun ⟨⟨a, w⟩, f⟩ => (a, w, f)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp re.symm, Fintype.sum_prod_type]
        simp only [re, Equiv.coe_fn_symm_mk, norm_mul, mul_pow, ← mul_sum,
          ← EuclideanSpace.norm_sq_eq, hsub1, htf1, one_pow, mul_one]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    out := fun ⟨_, _, f⟩ => finalOut fun r => groverSlotOut (f r) }

private theorem runPrefix_congr {W O : Type*} [Fintype W] {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) :
    alg.runPrefix Q t₁ h₁ = alg.runPrefix Q t₂ h₂ := by
  subst h; rfl

/-- Exact state formula for `composeAdaptiveGrover` after `r * k + s` oracle queries
(`r < R`, `s < k`): the active slot holds round `r`'s `s`-step prefix state, parked slots `< r`
hold completed round states, and parked slots `≥ r` still hold `initSub`. -/
private theorem composeAdaptiveGrover_runPrefix_inner [DecidableEq X] {O : Type*}
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (ε_g : ℝ) (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (R : ℕ) (hR : 0 < R) (finalOut : (Fin R → X × Bool) → O)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    let M := groverRange ε_g
    let k := groverQueryCount ε_g
    let sub : (X → Bool) →
        QuantumOracleCircuit X Anc (GroverWork X Anc M) (X × Bool) k :=
      fun h => groverCircuit inState hin (univ.filter fun p : X × Bool => p.2 ≠ h p.1) ε_g
    let initSub := (groverCircuit inState hin ∅ ε_g).init
    ∀ (r : ℕ) (hr : r < R) (s : ℕ) (hs : s < k)
      (a : (X × Bool) × Anc) (w : GroverWork X Anc M)
      (f : Fin R → ((X × Bool) × Anc) × GroverWork X Anc M),
      ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q (r * k + s)
          (by
            have h1 : (r + 1) * k ≤ R * k := Nat.mul_le_mul_right k hr
            have h2 : r * k + s ≤ (r + 1) * k := by
              rw [Nat.add_mul, one_mul]; omega
            exact h2.trans h1)).ofLp (a, w, f) =
        ((sub (nextH r fun i : Fin r => groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).runPrefix Q s
            (le_of_lt hs)).ofLp (a, w) *
        ∏ j : Fin R,
          if _hj : j.1 < r then
            ((sub (nextH j.1 fun i : Fin j.1 =>
                groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
          else
            initSub.ofLp (f j) := by
  intro M k sub initSub
  have hk : 0 < k := groverQueryCount_pos ε_g
  -- Helper: linear-isometry scalar slicing on `A × W`.
  have hslice_lin : ∀ (U : EuclideanSpace ℂ (((X × Bool) × Anc) × GroverWork X Anc M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (((X × Bool) × Anc) × GroverWork X Anc M))
      (v : EuclideanSpace ℂ (((X × Bool) × Anc) × GroverWork X Anc M)) (c : ℂ)
      (a : (X × Bool) × Anc) (w : GroverWork X Anc M),
      (U (WithLp.toLp 2 fun aw => v.ofLp aw * c)).ofLp (a, w) = (U v).ofLp (a, w) * c := by
    intro U v c a w
    have hsm : (WithLp.toLp 2 fun aw => v.ofLp aw * c) = c • v := by ext aw; simp [mul_comm]
    rw [hsm, map_smul]; change c * (U v).ofLp (a, w) = _; ring
  -- Helper: `liftLeft U` on `A × (W × P)` equals `liftLeft U` on the `A × W` slice.
  have hlift_slice : ∀ (U : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((X × Bool) × Anc))
      (v : EuclideanSpace ℂ (((X × Bool) × Anc) × GroverWork X Anc M)) (c : ℂ)
      (a : (X × Bool) × Anc) (w : GroverWork X Anc M),
      (U (WithLp.toLp 2 fun a' => v.ofLp (a', w) * c)).ofLp a =
        (liftLeft U v).ofLp (a, w) * c := by
    intro U v c a w
    have hsm : (WithLp.toLp 2 fun a' => v.ofLp (a', w) * c) =
        c • (WithLp.toLp 2 fun a' => v.ofLp (a', w)) := by ext a'; simp [mul_comm]
    rw [hsm, map_smul, liftLeft_apply]
    change c * (U (WithLp.toLp 2 fun a' => v.ofLp (a', w))).ofLp a =
      (U (WithLp.toLp 2 fun a' => v.ofLp (a', w))).ofLp a * c
    ring
  -- Prove by induction on `r`, and inside each `r` by induction on `s`.
  intro r
  induction r with
  | zero =>
      intro hr s
      induction s with
      | zero =>
          intro hs a w f
          rw [runPrefix_congr _ Q (by omega : 0 * k + 0 = 0) _ (Nat.zero_le _),
            QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
          have hstep0 : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).step 0 =
              ctrlOnParked fun f' =>
                (sub (nextH 0 fun i : Fin 0 => groverSlotOut (f' ⟨i.1, i.2.trans hr⟩))).step 0 := by
            simp only [composeAdaptiveGrover, adaptiveCtrlStep, hr, ↓reduceDIte]
            rfl
          rw [hstep0, ctrlOnParked_apply]
          have hinit_eq : (WithLp.toLp 2 fun aw : ((X × Bool) × Anc) × GroverWork X Anc M =>
              (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).init.ofLp
                (aw.1, aw.2, f)) =
              WithLp.toLp 2 fun aw =>
                (sub (nextH 0 fun i : Fin 0 =>
                  groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).init.ofLp aw *
                  (tensorFin initSub R).ofLp f := by
            ext ⟨a', w'⟩
            change (groverCircuit inState hin ∅ ε_g).init.ofLp (a', w') *
                (tensorFin initSub R).ofLp f = _
            rw [groverCircuit_init_congr inState hin ∅ _ ε_g]
          rw [hinit_eq, hslice_lin]
          congr 1
      | succ s ihs =>
          intro hs a w f
          have hs_lt : s < k := Nat.lt_of_succ_lt hs
          have hih := ihs hs_lt
          have hle : 0 * k + (s + 1) ≤ R * k := by
            have h1 : 1 * k ≤ R * k := Nat.mul_le_mul_right k hr
            omega
          have hrun := (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix_succ
            Q (0 * k + s) hle
          rw [runPrefix_congr _ Q (show 0 * k + (s + 1) = (0 * k + s) + 1 by omega) _ hle, hrun]
          have hstep : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).step
              ⟨(0 * k + s) + 1, Nat.lt_succ_of_le hle⟩ =
              ctrlOnParked fun f' =>
                (sub (nextH 0 fun i : Fin 0 => groverSlotOut (f' ⟨i.1, i.2.trans hr⟩))).step
                  ⟨s + 1, Nat.lt_succ_of_lt hs⟩ := by
            have hne0 : (0 * k + s) + 1 ≠ 0 := by omega
            have hneRk : (0 * k + s) + 1 ≠ R * k := by
              have : k ≤ R * k := by simpa using Nat.mul_le_mul_right k hR
              omega
            have hmod : ((0 * k + s) + 1) % k = s + 1 := by
              rw [zero_mul, zero_add]; exact Nat.mod_eq_of_lt hs
            have hdiv : ((0 * k + s) + 1) / k = 0 := by
              rw [zero_mul, zero_add]; exact Nat.div_eq_of_lt hs
            have hsne : s + 1 ≠ 0 := Nat.succ_ne_zero s
            have hk_eq : groverQueryCount ε_g = k := rfl
            simp only [composeAdaptiveGrover, hk_eq, hne0, hneRk, hmod, hdiv, hsne, ↓reduceIte,
              ↓reduceDIte]
            simp only [adaptiveCtrlStep, hr, ↓reduceDIte]
            rfl
          have hisInv : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).isInv
              ⟨0 * k + s, Nat.lt_of_succ_le hle⟩ =
              (sub (nextH 0 fun i : Fin 0 => groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).isInv
                ⟨s, hs_lt⟩ := by
            have hmod : (0 * k + s) % k = s := by
              rw [zero_mul, zero_add]; exact Nat.mod_eq_of_lt hs_lt
            have hk_eq : groverQueryCount ε_g = k := rfl
            simp only [composeAdaptiveGrover, hk_eq, hmod]
            exact groverCircuit_isInv_congr inState hin ∅ _ ε_g ⟨s, hs_lt⟩
          rw [hstep, hisInv, ctrlOnParked_apply]
          set Qstep := if (sub (nextH 0 fun i : Fin 0 =>
              groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).isInv ⟨s, hs_lt⟩ then Q.symm else Q
          have hlift : (WithLp.toLp 2 fun aw : ((X × Bool) × Anc) × GroverWork X Anc M =>
              (liftLeft Qstep ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix
                Q (0 * k + s) (Nat.le_of_succ_le hle))).ofLp (aw.1, aw.2, f)) =
              WithLp.toLp 2 fun aw =>
                (liftLeft Qstep ((sub (nextH 0 fun i : Fin 0 =>
                  groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).runPrefix Q s (le_of_lt hs_lt))).ofLp aw *
                  (∏ j : Fin R, if hj : j.1 < 0 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else initSub.ofLp (f j)) := by
            ext ⟨a', w'⟩
            rw [liftLeft_apply]
            have hinner : (WithLp.toLp 2 fun a'' =>
                ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q (0 * k + s)
                  (Nat.le_of_succ_le hle)).ofLp (a'', w', f)) =
                WithLp.toLp 2 fun a'' =>
                  ((sub (nextH 0 fun i : Fin 0 =>
                    groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).runPrefix Q s (le_of_lt hs_lt)).ofLp
                    (a'', w') *
                  (∏ j : Fin R, if hj : j.1 < 0 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else initSub.ofLp (f j)) := by
              ext a''; exact hih a'' w' f
            rw [hinner, hlift_slice]
          rw [hlift, hslice_lin, QuantumOracleCircuit.runPrefix_succ]
  | succ r ihr =>
      intro hr s
      have hr_lt : r < R := Nat.lt_of_succ_lt hr
      have hih_end := ihr hr_lt (k - 1) (Nat.sub_lt hk Nat.one_pos)
      induction s with
      | zero =>
          intro hs a w f
          have hle : (r + 1) * k ≤ R * k := Nat.mul_le_mul_right k (le_of_lt hr)
          have hprev_eq : (r + 1) * k = (r * k + (k - 1)) + 1 := by
            rw [Nat.add_mul, one_mul]; omega
          have hle_prev : (r * k + (k - 1)) + 1 ≤ R * k := by omega
          have hrun := (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix_succ
            Q (r * k + (k - 1)) hle_prev
          rw [runPrefix_congr _ Q
              (show (r + 1) * k + 0 = (r * k + (k - 1)) + 1 by omega) _ hle_prev,
            hrun]
          have hstep : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).step
              ⟨(r * k + (k - 1)) + 1, Nat.lt_succ_of_le hle_prev⟩ =
              (ctrlOnParked fun f' =>
                (sub (nextH r fun i : Fin r => groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).step
                  ⟨k, Nat.lt_succ_self k⟩).trans
                ((slotSwap ⟨r, hr_lt⟩).trans
                  (ctrlOnParked fun f' =>
                    (sub (nextH (r + 1) fun i : Fin (r + 1) =>
                      groverSlotOut (f' ⟨i.1, i.2.trans hr⟩))).step 0)) := by
            have hne0 : (r + 1) * k ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero r) hk.ne'
            have hneRk : (r + 1) * k ≠ R * k := by
              intro heq
              have : r + 1 = R := Nat.eq_of_mul_eq_mul_right hk heq
              omega
            have hmod : ((r + 1) * k) % k = 0 := Nat.mul_mod_left (r + 1) k
            have hdiv : ((r + 1) * k) / k = r + 1 := Nat.mul_div_cancel (r + 1) hk
            have hidx : (⟨(r * k + (k - 1)) + 1, Nat.lt_succ_of_le hle_prev⟩ :
                Fin (R * k + 1)) = ⟨(r + 1) * k, Nat.lt_succ_of_le hle⟩ := Fin.ext hprev_eq.symm
            rw [hidx]
            have hk_eq : groverQueryCount ε_g = k := rfl
            simp only [composeAdaptiveGrover, hk_eq, hne0, hneRk, hmod, hdiv, Nat.add_sub_cancel,
              ↓reduceIte, ↓reduceDIte]
            simp only [adaptiveCtrlStep, hr_lt, hr, ↓reduceDIte]
            rfl
          -- Compute the state right after `ctrlStep r k` (before `slotSwap r`).
          have hafter_rk : ∀ (a' : (X × Bool) × Anc) (w' : GroverWork X Anc M)
              (f' : Fin R → ((X × Bool) × Anc) × GroverWork X Anc M),
              ((ctrlOnParked fun f'' =>
                  (sub (nextH r fun i : Fin r => groverSlotOut (f'' ⟨i.1, i.2.trans hr_lt⟩))).step
                    ⟨k, Nat.lt_succ_self k⟩)
                (liftLeft (if (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).isInv
                    ⟨r * k + (k - 1), Nat.lt_of_succ_le hle_prev⟩ then Q.symm else Q)
                  ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q
                    (r * k + (k - 1)) (Nat.le_of_succ_le hle_prev)))).ofLp (a', w', f') =
              ((sub (nextH r fun i : Fin r =>
                  groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).run Q).ofLp (a', w') *
              ∏ j : Fin R,
                if hj : j.1 < r then
                  ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f' ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f' j)
                else
                  initSub.ofLp (f' j) := by
            intro a' w' f'
            rw [ctrlOnParked_apply]
            have hisInv : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).isInv
                ⟨r * k + (k - 1), Nat.lt_of_succ_le hle_prev⟩ =
                (sub (nextH r fun i : Fin r =>
                  groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).isInv
                  ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
              have hmod : (r * k + (k - 1)) % k = k - 1 := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)]
              have hk_eq : groverQueryCount ε_g = k := rfl
              simp only [composeAdaptiveGrover, hk_eq, hmod]
              exact groverCircuit_isInv_congr inState hin ∅ _ ε_g ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
            rw [hisInv]
            set Qstep := if (sub (nextH r fun i : Fin r =>
                groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).isInv
                ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then Q.symm else Q
            have hlift : (WithLp.toLp 2 fun aw : ((X × Bool) × Anc) × GroverWork X Anc M =>
                (liftLeft Qstep
                  ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix
                  Q (r * k + (k - 1)) (Nat.le_of_succ_le hle_prev))).ofLp (aw.1, aw.2, f')) =
                WithLp.toLp 2 fun aw =>
                  (liftLeft Qstep ((sub (nextH r fun i : Fin r =>
                    groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).runPrefix Q (k - 1)
                    (Nat.sub_le k 1))).ofLp aw *
                  (∏ j : Fin R, if hj : j.1 < r then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f' ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f' j)
                  else initSub.ofLp (f' j)) := by
              ext ⟨a'', w''⟩
              rw [liftLeft_apply]
              have hinner : (WithLp.toLp 2 fun a''' =>
                  ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q
                    (r * k + (k - 1)) (Nat.le_of_succ_le hle_prev)).ofLp (a''', w'', f')) =
                  WithLp.toLp 2 fun a''' =>
                    ((sub (nextH r fun i : Fin r =>
                      groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).runPrefix Q (k - 1)
                      (Nat.sub_le k 1)).ofLp (a''', w'') *
                    (∏ j : Fin R, if hj : j.1 < r then
                      ((sub (nextH j.1 fun i : Fin j.1 =>
                        groverSlotOut (f' ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f' j)
                    else initSub.ofLp (f' j)) := by
                ext a'''; exact hih_end a''' w'' f'
              rw [hinner, hlift_slice]
            rw [hlift, hslice_lin]
            have hrun_eq : (sub (nextH r fun i : Fin r =>
                groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).run Q =
                ((sub (nextH r fun i : Fin r =>
                  groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).step ⟨k, Nat.lt_succ_self k⟩)
                  (liftLeft Qstep ((sub (nextH r fun i : Fin r =>
                    groverSlotOut (f' ⟨i.1, i.2.trans hr_lt⟩))).runPrefix Q (k - 1)
                    (Nat.sub_le k 1))) := by
              have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
              rw [QuantumOracleCircuit.run_eq_runPrefix,
                runPrefix_congr _ Q hk_eq le_rfl (le_of_eq hk_eq.symm),
                QuantumOracleCircuit.runPrefix_succ]
              have hstep_idx : (⟨(k - 1) + 1, Nat.lt_succ_of_le (le_of_eq hk_eq.symm)⟩ :
                  Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hk_eq.symm
              rw [hstep_idx]
            rw [hrun_eq]
          -- Now apply `slotSwap ⟨r, hr_lt⟩` and `ctrlStep (r + 1) 0`.
          rw [hstep, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
            ctrlOnParked_apply]
          set ψ_rk := (ctrlOnParked fun f'' =>
            (sub (nextH r fun i : Fin r => groverSlotOut (f'' ⟨i.1, i.2.trans hr_lt⟩))).step
              ⟨k, Nat.lt_succ_self k⟩)
            (liftLeft (if (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).isInv
                ⟨r * k + (k - 1), Nat.lt_of_succ_le hle_prev⟩ then Q.symm else Q)
              ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q
                (r * k + (k - 1)) (Nat.le_of_succ_le hle_prev)))
          have hswap_slice : (WithLp.toLp 2 fun aw : ((X × Bool) × Anc) × GroverWork X Anc M =>
              ((slotSwap ⟨r, hr_lt⟩) ψ_rk).ofLp (aw.1, aw.2, f)) =
              WithLp.toLp 2 fun aw =>
                (sub (nextH (r + 1) fun i : Fin (r + 1) =>
                  groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).init.ofLp aw *
                ∏ j : Fin R,
                  if hj : j.1 < r + 1 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else
                    initSub.ofLp (f j) := by
            ext ⟨a', w'⟩
            rw [slotSwap_apply, hafter_rk]
            set f_upd := Function.update f ⟨r, hr_lt⟩ (a', w')
            have hf_lt : ∀ (m : ℕ) (hm : m ≤ r) (i : Fin m),
                f_upd ⟨i.1, i.2.trans (hm.trans_lt hr_lt)⟩ =
                  f ⟨i.1, i.2.trans (hm.trans_lt hr_lt)⟩ := by
              intro m hm i
              apply Function.update_of_ne
              intro heq
              have : i.1 = r := congrArg Fin.val heq
              omega
            have hprefix_r : (fun i : Fin r => groverSlotOut (f_upd ⟨i.1, i.2.trans hr_lt⟩)) =
                fun i : Fin r => groverSlotOut (f ⟨i.1, i.2.trans hr_lt⟩) := by
              funext i; rw [hf_lt r le_rfl i]
            rw [hprefix_r]
            have hprod_eq : (∏ j : Fin R,
                if hj : j.1 < r then
                  ((sub (nextH j.1 fun i : Fin j.1 =>
                    groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f_upd j)
                else initSub.ofLp (f_upd j)) *
                ((sub (nextH r fun i : Fin r =>
                  groverSlotOut (f ⟨i.1, i.2.trans hr_lt⟩))).run Q).ofLp (f ⟨r, hr_lt⟩) =
                initSub.ofLp (a', w') *
                ∏ j : Fin R,
                  if hj : j.1 < r + 1 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else initSub.ofLp (f j) := by
              rw [← mul_prod_erase univ _ (mem_univ (⟨r, hr_lt⟩ : Fin R)),
                ← mul_prod_erase univ (fun j : Fin R =>
                  if hj : j.1 < r + 1 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else initSub.ofLp (f j)) (mem_univ (⟨r, hr_lt⟩ : Fin R))]
              have hterm_r1 : (if hj : (⟨r, hr_lt⟩ : Fin R).1 < r then
                  ((sub (nextH r fun i : Fin r =>
                    groverSlotOut (f_upd ⟨i.1, i.2.trans hr_lt⟩))).run Q).ofLp (f_upd ⟨r, hr_lt⟩)
                else initSub.ofLp (f_upd ⟨r, hr_lt⟩)) = initSub.ofLp (a', w') := by
                simp [f_upd]
              have hterm_r2 : (if hj : (⟨r, hr_lt⟩ : Fin R).1 < r + 1 then
                  ((sub (nextH r fun i : Fin r =>
                    groverSlotOut (f ⟨i.1, i.2.trans hr_lt⟩))).run Q).ofLp (f ⟨r, hr_lt⟩)
                else initSub.ofLp (f ⟨r, hr_lt⟩)) =
                ((sub (nextH r fun i : Fin r =>
                  groverSlotOut (f ⟨i.1, i.2.trans hr_lt⟩))).run Q).ofLp (f ⟨r, hr_lt⟩) := by
                simp
              rw [hterm_r1, hterm_r2]
              have herase : ∏ j ∈ univ.erase ⟨r, hr_lt⟩,
                  (if hj : j.1 < r then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f_upd j)
                  else initSub.ofLp (f_upd j)) =
                  ∏ j ∈ univ.erase ⟨r, hr_lt⟩,
                    (if hj : j.1 < r + 1 then
                      ((sub (nextH j.1 fun i : Fin j.1 =>
                        groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                    else initSub.ofLp (f j)) := by
                refine prod_congr rfl fun j hjmem => ?_
                have hjne : j ≠ ⟨r, hr_lt⟩ := (mem_erase.mp hjmem).1
                have hjne_val : j.1 ≠ r := fun h => hjne (Fin.ext h)
                have hfupd_j : f_upd j = f j := Function.update_of_ne hjne _ _
                by_cases hjlt : j.1 < r
                · have hjlt1 : j.1 < r + 1 := Nat.lt_succ_of_lt hjlt
                  simp only [hjlt, hjlt1, ↓reduceDIte, hfupd_j]
                  have hpre : (fun i : Fin j.1 => groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩)) =
                      fun i : Fin j.1 => groverSlotOut (f ⟨i.1, i.2.trans j.2⟩) := by
                    funext i; rw [hf_lt j.1 (le_of_lt hjlt) i]
                  rw [hpre]
                · have hjnot1 : ¬ j.1 < r + 1 := by omega
                  simp only [hjlt, hjnot1, ↓reduceDIte, hfupd_j]
              rw [herase]
              ring
            have hinit_same : (sub (nextH (r + 1) fun i : Fin (r + 1) =>
                groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).init = initSub :=
              groverCircuit_init_congr inState hin _ ∅ ε_g
            rw [hinit_same, mul_comm, hprod_eq]
          rw [hswap_slice, hslice_lin, QuantumOracleCircuit.runPrefix_zero]
      | succ s ihs =>
          intro hs a w f
          have hs_lt : s < k := Nat.lt_of_succ_lt hs
          have hih := ihs hs_lt
          have hle : (r + 1) * k + (s + 1) ≤ R * k := by
            have h1 : (r + 2) * k ≤ R * k := Nat.mul_le_mul_right k hr
            have h2 : (r + 1) * k + (s + 1) ≤ (r + 2) * k := by
              have hmul : (r + 2) * k = (r + 1) * k + k := by
                rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, one_mul]
              omega
            exact h2.trans h1
          have hle' : ((r + 1) * k + s) + 1 ≤ R * k := by omega
          have hrun := (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix_succ
            Q ((r + 1) * k + s) hle'
          rw [runPrefix_congr _ Q (show (r + 1) * k + (s + 1) = ((r + 1) * k + s) + 1 by omega)
            _ hle', hrun]
          have hstep : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).step
              ⟨((r + 1) * k + s) + 1, Nat.lt_succ_of_le hle⟩ =
              ctrlOnParked fun f' =>
                (sub (nextH (r + 1) fun i : Fin (r + 1) =>
                  groverSlotOut (f' ⟨i.1, i.2.trans hr⟩))).step
                  ⟨s + 1, Nat.lt_succ_of_lt hs⟩ := by
            have hne0 : ((r + 1) * k + s) + 1 ≠ 0 := by omega
            have hmod : (((r + 1) * k + s) + 1) % k = s + 1 := by
              rw [show ((r + 1) * k + s) + 1 = (r + 1) * k + (s + 1) by omega,
                Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
            have hmod0 : (((r + 1) * k + s) + 1) % k ≠ 0 := by omega
            have hneRk : ((r + 1) * k + s) + 1 ≠ R * k := by
              intro heq
              have h0 : (((r + 1) * k + s) + 1) % k = 0 := by
                rw [heq]; exact Nat.mul_mod_left R k
              exact hmod0 h0
            have hdiv : (((r + 1) * k + s) + 1) / k = r + 1 := by
              rw [show ((r + 1) * k + s) + 1 = (s + 1) + (r + 1) * k by omega,
                Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hs, zero_add]
            have hsne : s + 1 ≠ 0 := Nat.succ_ne_zero s
            have hk_eq : groverQueryCount ε_g = k := rfl
            simp only [composeAdaptiveGrover, hk_eq, hne0, hneRk, hmod, hdiv, hsne, ↓reduceIte,
              ↓reduceDIte]
            simp only [adaptiveCtrlStep, hr, ↓reduceDIte]
            rfl
          have hisInv : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).isInv
              ⟨(r + 1) * k + s, Nat.lt_of_succ_le hle⟩ =
              (sub (nextH (r + 1) fun i : Fin (r + 1) =>
                groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).isInv ⟨s, hs_lt⟩ := by
            have hmod : ((r + 1) * k + s) % k = s := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs_lt]
            have hk_eq : groverQueryCount ε_g = k := rfl
            simp only [composeAdaptiveGrover, hk_eq, hmod]
            exact groverCircuit_isInv_congr inState hin ∅ _ ε_g ⟨s, hs_lt⟩
          rw [hstep, hisInv, ctrlOnParked_apply]
          set Qstep := if (sub (nextH (r + 1) fun i : Fin (r + 1) =>
              groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).isInv ⟨s, hs_lt⟩ then Q.symm else Q
          have hlift : (WithLp.toLp 2 fun aw : ((X × Bool) × Anc) × GroverWork X Anc M =>
              (liftLeft Qstep ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix
                Q ((r + 1) * k + s) (Nat.le_of_succ_le hle))).ofLp (aw.1, aw.2, f)) =
              WithLp.toLp 2 fun aw =>
                (liftLeft Qstep ((sub (nextH (r + 1) fun i : Fin (r + 1) =>
                  groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).runPrefix Q s (le_of_lt hs_lt))).ofLp aw *
                  (∏ j : Fin R, if hj : j.1 < r + 1 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else initSub.ofLp (f j)) := by
            ext ⟨a', w'⟩
            rw [liftLeft_apply]
            have hinner : (WithLp.toLp 2 fun a'' =>
                ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q
                  ((r + 1) * k + s) (Nat.le_of_succ_le hle)).ofLp (a'', w', f)) =
                WithLp.toLp 2 fun a'' =>
                  ((sub (nextH (r + 1) fun i : Fin (r + 1) =>
                    groverSlotOut (f ⟨i.1, i.2.trans hr⟩))).runPrefix Q s (le_of_lt hs_lt)).ofLp
                    (a'', w') *
                  (∏ j : Fin R, if hj : j.1 < r + 1 then
                    ((sub (nextH j.1 fun i : Fin j.1 =>
                      groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j)
                  else initSub.ofLp (f j)) := by
              ext a''; exact hih a'' w' f
            rw [hinner, hlift_slice]
          rw [hlift, hslice_lin, QuantumOracleCircuit.runPrefix_succ]

/-- Exact final-state amplitude formula for `composeAdaptiveGrover`. -/
private theorem composeAdaptiveGrover_run_apply [DecidableEq X] {O : Type*}
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (ε_g : ℝ) (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (R : ℕ) (hR : 0 < R) (finalOut : (Fin R → X × Bool) → O)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    (a : (X × Bool) × Anc) (w : GroverWork X Anc (groverRange ε_g))
    (f : Fin R → ((X × Bool) × Anc) × GroverWork X Anc (groverRange ε_g)) :
    ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).run Q).ofLp (a, w, f) =
      (groverCircuit inState hin ∅ ε_g).init.ofLp (a, w) *
        ∏ j : Fin R,
          ((groverCircuit inState hin
            (univ.filter fun p : X × Bool =>
              p.2 ≠ nextH j.1 (fun i : Fin j.1 => groverSlotOut (f ⟨i.1, i.2.trans j.2⟩)) p.1)
            ε_g).run Q).ofLp (f j) := by
  let M := groverRange ε_g
  let k := groverQueryCount ε_g
  let sub : (X → Bool) →
      QuantumOracleCircuit X Anc (GroverWork X Anc M) (X × Bool) k :=
    fun h => groverCircuit inState hin (univ.filter fun p : X × Bool => p.2 ≠ h p.1) ε_g
  let initSub := (groverCircuit inState hin ∅ ε_g).init
  have hk : 0 < k := groverQueryCount_pos ε_g
  have hrm1_lt : R - 1 < R := Nat.sub_lt hR Nat.one_pos
  have hprev := composeAdaptiveGrover_runPrefix_inner inState hin ε_g nextH R hR finalOut Q
    (R - 1) hrm1_lt (k - 1) (Nat.sub_lt hk Nat.one_pos)
  have hprev_eq : R * k = ((R - 1) * k + (k - 1)) + 1 := by
    have h1 : R = (R - 1) + 1 := (Nat.sub_add_cancel hR).symm
    have h2 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc R * k = ((R - 1) + 1) * k := by rw [← h1]
      _ = (R - 1) * k + k := by rw [Nat.add_mul, one_mul]
      _ = (R - 1) * k + ((k - 1) + 1) := by rw [← h2]
      _ = ((R - 1) * k + (k - 1)) + 1 := by omega
  have hle_end : ((R - 1) * k + (k - 1)) + 1 ≤ R * k := le_of_eq hprev_eq.symm
  rw [QuantumOracleCircuit.run_eq_runPrefix,
    runPrefix_congr _ Q hprev_eq le_rfl hle_end,
    QuantumOracleCircuit.runPrefix_succ]
  have hstep : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).step
      ⟨((R - 1) * k + (k - 1)) + 1, Nat.lt_succ_of_le hle_end⟩ =
      (ctrlOnParked fun f' =>
        (sub (nextH (R - 1) fun i : Fin (R - 1) =>
          groverSlotOut (f' ⟨i.1, i.2.trans hrm1_lt⟩))).step ⟨k, Nat.lt_succ_self k⟩).trans
        (slotSwap ⟨R - 1, hrm1_lt⟩) := by
    have hidx : (⟨((R - 1) * k + (k - 1)) + 1, Nat.lt_succ_of_le hle_end⟩ :
        Fin (R * k + 1)) = ⟨R * k, Nat.lt_succ_self _⟩ := Fin.ext hprev_eq.symm
    rw [hidx]
    have hne0 : R * k ≠ 0 := Nat.mul_ne_zero hR.ne' hk.ne'
    have hk_eq : groverQueryCount ε_g = k := rfl
    simp only [composeAdaptiveGrover, hk_eq, hne0, ↓reduceDIte, adaptiveCtrlStep, hrm1_lt]
    rfl
  rw [hstep, LinearIsometryEquiv.trans_apply, slotSwap_apply, ctrlOnParked_apply]
  set f_upd := Function.update f ⟨R - 1, hrm1_lt⟩ (a, w)
  have hf_lt : ∀ (m : ℕ) (hm : m ≤ R - 1) (i : Fin m),
      f_upd ⟨i.1, i.2.trans (hm.trans_lt hrm1_lt)⟩ = f ⟨i.1, i.2.trans (hm.trans_lt hrm1_lt)⟩ := by
    intro m hm i
    apply Function.update_of_ne
    intro heq
    have : i.1 = R - 1 := congrArg Fin.val heq
    omega
  have hisInv : (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).isInv
      ⟨(R - 1) * k + (k - 1), Nat.lt_of_succ_le hle_end⟩ =
      (sub (nextH (R - 1) fun i : Fin (R - 1) =>
        groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).isInv
        ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    have hmod : ((R - 1) * k + (k - 1)) % k = k - 1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)]
    have hk_eq : groverQueryCount ε_g = k := rfl
    simp only [composeAdaptiveGrover, hk_eq, hmod]
    exact groverCircuit_isInv_congr inState hin ∅ _ ε_g ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  rw [hisInv]
  set Qstep := if (sub (nextH (R - 1) fun i : Fin (R - 1) =>
      groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).isInv
      ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then Q.symm else Q
  have hlift : (WithLp.toLp 2 fun aw : ((X × Bool) × Anc) × GroverWork X Anc M =>
      (liftLeft Qstep ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q
        ((R - 1) * k + (k - 1)) (Nat.le_of_succ_le hle_end))).ofLp (aw.1, aw.2, f_upd)) =
      (∏ j : Fin R, if hj : j.1 < R - 1 then
          ((sub (nextH j.1 fun i : Fin j.1 =>
            groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f_upd j)
        else initSub.ofLp (f_upd j)) •
        (liftLeft Qstep ((sub (nextH (R - 1) fun i : Fin (R - 1) =>
          groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).runPrefix Q (k - 1)
          (Nat.sub_le k 1))) := by
    ext ⟨a', w'⟩
    rw [liftLeft_apply]
    have hinner : (WithLp.toLp 2 fun a'' =>
        ((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).runPrefix Q
          ((R - 1) * k + (k - 1)) (Nat.le_of_succ_le hle_end)).ofLp (a'', w', f_upd)) =
        (∏ j : Fin R, if hj : j.1 < R - 1 then
            ((sub (nextH j.1 fun i : Fin j.1 =>
              groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f_upd j)
          else initSub.ofLp (f_upd j)) •
        (WithLp.toLp 2 fun a'' =>
          ((sub (nextH (R - 1) fun i : Fin (R - 1) =>
            groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).runPrefix Q (k - 1)
            (Nat.sub_le k 1)).ofLp (a'', w')) := by
      ext a''
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hprev a'' w' f_upd, mul_comm]
    rw [hinner, map_smul]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, liftLeft_apply]
  rw [hlift, map_smul]
  change (∏ j : Fin R, if hj : j.1 < R - 1 then
      ((sub (nextH j.1 fun i : Fin j.1 =>
        groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f_upd j)
    else initSub.ofLp (f_upd j)) *
    (((sub (nextH (R - 1) fun i : Fin (R - 1) =>
      groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).step ⟨k, Nat.lt_succ_self k⟩)
      (liftLeft Qstep ((sub (nextH (R - 1) fun i : Fin (R - 1) =>
        groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).runPrefix Q (k - 1)
        (Nat.sub_le k 1)))).ofLp (f ⟨R - 1, hrm1_lt⟩) = _
  have hrun_last : ((sub (nextH (R - 1) fun i : Fin (R - 1) =>
      groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).step ⟨k, Nat.lt_succ_self k⟩)
      (liftLeft Qstep ((sub (nextH (R - 1) fun i : Fin (R - 1) =>
        groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).runPrefix Q (k - 1)
        (Nat.sub_le k 1))) =
      (sub (nextH (R - 1) fun i : Fin (R - 1) =>
        groverSlotOut (f ⟨i.1, i.2.trans hrm1_lt⟩))).run Q := by
    have hpre : (fun i : Fin (R - 1) => groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩)) =
        fun i : Fin (R - 1) => groverSlotOut (f ⟨i.1, i.2.trans hrm1_lt⟩) := by
      funext i; rw [hf_lt (R - 1) le_rfl i]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [← hpre, QuantumOracleCircuit.run_eq_runPrefix,
      runPrefix_congr _ Q hk_eq le_rfl (le_of_eq hk_eq.symm),
      QuantumOracleCircuit.runPrefix_succ]
    have hstep_idx : (⟨(k - 1) + 1, Nat.lt_succ_of_le (le_of_eq hk_eq.symm)⟩ :
        Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hk_eq.symm
    rw [hstep_idx]
  rw [hrun_last]
  rw [← mul_prod_erase univ _ (mem_univ (⟨R - 1, hrm1_lt⟩ : Fin R)),
    ← mul_prod_erase univ (fun j : Fin R =>
      ((sub (nextH j.1 fun i : Fin j.1 =>
        groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j))
      (mem_univ (⟨R - 1, hrm1_lt⟩ : Fin R))]
  have hterm_last : (if hj : (⟨R - 1, hrm1_lt⟩ : Fin R).1 < R - 1 then
      ((sub (nextH (R - 1) fun i : Fin (R - 1) =>
        groverSlotOut (f_upd ⟨i.1, i.2.trans hrm1_lt⟩))).run Q).ofLp (f_upd ⟨R - 1, hrm1_lt⟩)
    else initSub.ofLp (f_upd ⟨R - 1, hrm1_lt⟩)) = initSub.ofLp (a, w) := by
    simp [f_upd]
  rw [hterm_last]
  have herase : ∏ j ∈ univ.erase ⟨R - 1, hrm1_lt⟩,
      (if hj : j.1 < R - 1 then
        ((sub (nextH j.1 fun i : Fin j.1 =>
          groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f_upd j)
      else initSub.ofLp (f_upd j)) =
      ∏ j ∈ univ.erase ⟨R - 1, hrm1_lt⟩,
        ((sub (nextH j.1 fun i : Fin j.1 =>
          groverSlotOut (f ⟨i.1, i.2.trans j.2⟩))).run Q).ofLp (f j) := by
    refine prod_congr rfl fun j hjmem => ?_
    have hjne : j ≠ ⟨R - 1, hrm1_lt⟩ := (mem_erase.mp hjmem).1
    have hjlt : j.1 < R - 1 := by
      have : j.1 ≠ R - 1 := fun h => hjne (Fin.ext h)
      omega
    have hfupd_j : f_upd j = f j := Function.update_of_ne hjne _ _
    simp only [hjlt, ↓reduceDIte, hfupd_j]
    have hpre : (fun i : Fin j.1 => groverSlotOut (f_upd ⟨i.1, i.2.trans j.2⟩)) =
        fun i : Fin j.1 => groverSlotOut (f ⟨i.1, i.2.trans j.2⟩) := by
      funext i; rw [hf_lt j.1 (le_of_lt hjlt) i]
    rw [hpre]
  rw [herase]
  ring

/-- **Deferred-measurement equivalence**: the output distribution of the single coherent
`QuantumOracleCircuit` `composeAdaptiveGrover` matches the adaptive classical composition of
`groverIEQ` followed by `finalOut` identically. -/
theorem composeAdaptiveGrover_outputPMF [DecidableEq X] {O : Type*}
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (ε_g : ℝ) (nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool)
    (R : ℕ) (hR : 0 < R) (finalOut : (Fin R → X × Bool) → O)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).outputPMF Q =
      (runAdaptiveSeq nextH (groverIEQ inState hin ε_g Q) R).map finalOut := by
  classical
  set M := groverRange ε_g
  set sub : (X → Bool) →
      QuantumOracleCircuit X Anc (GroverWork X Anc M) (X × Bool) (groverQueryCount ε_g) :=
    fun h => groverCircuit inState hin (univ.filter fun p : X × Bool => p.2 ≠ h p.1) ε_g
  set initSub := (groverCircuit inState hin ∅ ε_g).init
  apply PMF.ext
  intro o
  rw [QuantumOracleCircuit.outputPMF_eq_measureOut, measureOut_eq_ofReal_measureProb,
    PMF.map_apply, tsum_fintype]
  -- Re-express RHS as `ENNReal.ofReal` of a sum over `σ : Fin R → X × Bool`.
  have hrhs : ENNReal.ofReal (∑ σ : Fin R → X × Bool,
      if o = finalOut σ then
        ∏ r : Fin R, (groverIEQ inState hin ε_g Q
          (nextH r.1 fun i : Fin r.1 => σ ⟨i.1, i.2.trans r.2⟩) (σ r)).toReal
      else 0) =
      ∑ σ : Fin R → X × Bool,
        if o = finalOut σ then runAdaptiveSeq nextH (groverIEQ inState hin ε_g Q) R σ else 0 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => by
      split_ifs
      · exact prod_nonneg fun _ _ => ENNReal.toReal_nonneg
      · exact le_rfl)]
    refine sum_congr rfl fun σ _ => ?_
    by_cases ho : o = finalOut σ
    · simp only [ho, ↓reduceIte, runAdaptiveSeq_apply, ← ENNReal.toReal_prod,
        ENNReal.ofReal_toReal (ENNReal.prod_ne_top fun r _ => PMF.apply_ne_top _ _)]
    · simp [ho]
  rw [← hrhs]
  congr 1
  unfold measureProb
  let re : ((X × Bool) × Anc) × AdaptiveWork X Anc M R ≃
      (((X × Bool) × Anc) × GroverWork X Anc M) ×
        (Fin R → ((X × Bool) × Anc) × GroverWork X Anc M) :=
    { toFun := fun ⟨a, w, f⟩ => ((a, w), f)
      invFun := fun ⟨⟨a, w⟩, f⟩ => (a, w, f)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hsum_all : ∑ q ∈ univ.filter (fun q =>
        (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).out q = o),
      ‖((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).run Q).ofLp q‖ ^ 2 =
      ∑ f : Fin R → ((X × Bool) × Anc) × GroverWork X Anc M,
        if o = finalOut (fun r => groverSlotOut (f r)) then
          ∏ r : Fin R,
            ‖((sub (nextH r.1 fun i : Fin r.1 =>
              groverSlotOut (f ⟨i.1, i.2.trans r.2⟩))).run Q).ofLp (f r)‖ ^ 2
        else 0 := by
    rw [sum_filter, ← Equiv.sum_comp re.symm, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    have hterm : ∀ aw : ((X × Bool) × Anc) × GroverWork X Anc M,
        (if (composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).out (re.symm (aw, f)) = o
          then ‖((composeAdaptiveGrover inState hin ε_g nextH R hR finalOut).run Q).ofLp
            (re.symm (aw, f))‖ ^ 2 else 0) =
        if o = finalOut (fun r => groverSlotOut (f r)) then
          ‖initSub.ofLp aw‖ ^ 2 *
            ∏ r : Fin R,
              ‖((sub (nextH r.1 fun i : Fin r.1 =>
                groverSlotOut (f ⟨i.1, i.2.trans r.2⟩))).run Q).ofLp (f r)‖ ^ 2
        else 0 := by
      intro ⟨a, w⟩
      change (if finalOut (fun r => groverSlotOut (f r)) = o then _ else 0) = _
      by_cases ho : o = finalOut (fun r => groverSlotOut (f r))
      · simp only [ho.symm, ↓reduceIte, re, Equiv.coe_fn_symm_mk]
        rw [composeAdaptiveGrover_run_apply, norm_mul, mul_pow, norm_prod, prod_pow]
      · have ho' : finalOut (fun r => groverSlotOut (f r)) ≠ o := Ne.symm ho
        simp [ho, ho']
    rw [sum_congr rfl fun aw _ => hterm aw]
    by_cases ho : o = finalOut (fun r => groverSlotOut (f r))
    · have hnorm_init : ‖initSub‖ = 1 := (groverCircuit inState hin ∅ ε_g).norm_init
      simp only [ho, ↓reduceIte, ← sum_mul, ← EuclideanSpace.norm_sq_eq, hnorm_init,
        one_pow, one_mul]
    · simp [ho]
  rw [hsum_all]
  -- Group `f : Fin R → B` by its readout tuple `σ := fun r => groverSlotOut (f r)`.
  rw [← sum_fiberwise_of_maps_to (g := fun f : Fin R → ((X × Bool) × Anc) × GroverWork X Anc M =>
      fun r => groverSlotOut (f r)) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun σ _ => ?_
  by_cases ho : o = finalOut σ
  · have hfib : ∑ f ∈ univ.filter
        (fun f : Fin R → ((X × Bool) × Anc) × GroverWork X Anc M =>
          (fun r => groverSlotOut (f r)) = σ),
        (if o = finalOut (fun r => groverSlotOut (f r)) then
          ∏ r : Fin R,
            ‖((sub (nextH r.1 fun i : Fin r.1 =>
              groverSlotOut (f ⟨i.1, i.2.trans r.2⟩))).run Q).ofLp (f r)‖ ^ 2
        else 0) =
        ∑ f ∈ Fintype.piFinset (fun r : Fin R =>
            univ.filter fun b : ((X × Bool) × Anc) × GroverWork X Anc M =>
              groverSlotOut b = σ r),
          ∏ r : Fin R,
            ‖((sub (nextH r.1 fun i : Fin r.1 =>
              σ ⟨i.1, i.2.trans r.2⟩)).run Q).ofLp (f r)‖ ^ 2 := by
      have hset : (univ.filter fun f : Fin R → ((X × Bool) × Anc) × GroverWork X Anc M =>
          (fun r => groverSlotOut (f r)) = σ) =
          Fintype.piFinset fun r : Fin R =>
            univ.filter fun b : ((X × Bool) × Anc) × GroverWork X Anc M =>
              groverSlotOut b = σ r := by
        ext f
        simp [Fintype.mem_piFinset, funext_iff]
      rw [hset]
      refine sum_congr rfl fun f hf => ?_
      rw [Fintype.mem_piFinset] at hf
      have hfeq : (fun r => groverSlotOut (f r)) = σ :=
        funext fun r => (mem_filter.mp (hf r)).2
      simp only [hfeq, ho, ↓reduceIte]
      refine prod_congr rfl fun r _ => ?_
      have hpre : (fun i : Fin r.1 => groverSlotOut (f ⟨i.1, i.2.trans r.2⟩)) =
          fun i : Fin r.1 => σ ⟨i.1, i.2.trans r.2⟩ :=
        funext fun i => (mem_filter.mp (hf ⟨i.1, i.2.trans r.2⟩)).2
      rw [hpre]
    have hprod_sum : ∑ f ∈ Fintype.piFinset (fun r : Fin R =>
          univ.filter fun b : ((X × Bool) × Anc) × GroverWork X Anc M =>
            groverSlotOut b = σ r),
        ∏ r : Fin R,
          ‖((sub (nextH r.1 fun i : Fin r.1 => σ ⟨i.1, i.2.trans r.2⟩)).run Q).ofLp (f r)‖ ^ 2 =
        ∏ r : Fin R,
          ∑ b ∈ univ.filter (fun b : ((X × Bool) × Anc) × GroverWork X Anc M =>
            groverSlotOut b = σ r),
            ‖((sub (nextH r.1 fun i : Fin r.1 => σ ⟨i.1, i.2.trans r.2⟩)).run Q).ofLp b‖ ^ 2 := by
      simp_rw [sum_filter]
      rw [Fintype.prod_sum]
      rw [← sum_subset (subset_univ _)]
      · refine sum_congr rfl fun f hf => ?_
        rw [Fintype.mem_piFinset] at hf
        refine prod_congr rfl fun r _ => ?_
        rw [ite_eq_left (mem_filter.mp (hf r)).2]
      · intro f _ hf
        rw [Fintype.mem_piFinset] at hf
        push Not at hf
        obtain ⟨r, hr⟩ := hf
        exact prod_eq_zero (mem_univ r) (ite_eq_right (by simpa using hr))
    rw [hfib, ite_eq_left ho, hprod_sum]
    refine prod_congr rfl fun r _ => ?_
    rw [groverIEQ_eq, QuantumOracleCircuit.outputPMF_eq_measureOut,
      measureOut_eq_ofReal_measureProb,
      ENNReal.toReal_ofReal (measureProb_nonneg _ _), measureProb]
    refine sum_congr (by
      ext b
      simp only [mem_filter, mem_univ, true_and, groverCircuit_out_apply]
      rfl) fun _ _ => rfl
  · simp only [ho, ↓reduceIte]
    refine sum_eq_zero fun f hf => ?_
    have hfeq : (fun r => groverSlotOut (f r)) = σ := (mem_filter.mp hf).2
    simp [hfeq, ho]

end DeferredMeasurement

/-! ### Section 5 (`eqn:implicit_ub`) and Theorem 1.1 (`eqn:q_upp_bound`) -/

section UpperBoundMain

variable {X : Type*} {Anc : Type*} [Fintype X] [Fintype Anc]

/-- **Section 5 (`eqn:implicit_ub`)**: any ideal equivalence-query learner `t : EqQueryTree X T_E`
for `C` at accuracy `ε / 4` and confidence `1 - δ / 2` compiles via Algorithm 2 and Algorithm 1
into a coherent quantum PAC learner making
`imperfectEqBudget T_E (1/4) (δ/2) * groverQueryCount (ε/4)` oracle calls. -/
theorem quantum_pac_of_idealEq
    (C : ConceptClass X Bool)
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T_E : ℕ} (t : EqQueryTree X T_E)
    (ht : ∀ (D : PMF X) (c : X → Bool), c ∈ C →
      1 - δ / 2 ≤ ((runIdealEq D c t).toOuterMeasure
        {h | classifierDist D h c ≤ ε / 4}).toReal) :
    let R := imperfectEqBudget T_E (1 / 4) (δ / 2)
    ∃ alg : QuantumOracleCircuit X Anc (AdaptiveWork X Anc (groverRange (ε / 4)) R) (X → Bool)
        (R * groverQueryCount (ε / 4)),
      ∀ anc0 : EuclideanSpace ℂ Anc, ‖anc0‖ = 1 →
        IsQuantumPACLearner C ε δ inState anc0 alg := by
  classical
  set R := imperfectEqBudget T_E (1 / 4) (δ / 2)
  have hRpos : 0 < R := imperfectEqBudget_pos T_E (1 / 4) (δ / 2)
  let st0 : Alg2State X := (⟨T_E, t⟩, [])
  let nextH : ∀ r : ℕ, (Fin r → X × Bool) → X → Bool :=
    fun r pref => alg2CurrentHyp (alg2Fold st0 r pref)
  let finalOut : (Fin R → X × Bool) → X → Bool :=
    fun σ => alg2Finish (alg2Fold st0 R σ)
  refine ⟨composeAdaptiveGrover inState hin (ε / 4) nextH R hRpos finalOut, ?_⟩
  intro anc0 hanc
  rw [isQuantumPACLearner_iff_failure_le hδ0.le hδ1]
  intro D c hc Q hQ
  have hpmf : (composeAdaptiveGrover inState hin (ε / 4) nextH R hRpos finalOut).outputPMF Q =
      runImperfectEqAlg (groverIEQ inState hin (ε / 4) Q) t R := by
    rw [composeAdaptiveGrover_outputPMF, runImperfectEqAlg_eq_map]
    exact runAdaptiveSeq_map_alg2Finish (groverIEQ inState hin (ε / 4) Q) R st0
  rw [hpmf]
  have hIEQ := groverIEQ_isImperfectEquivOracle hin hanc hQ (by linarith : 0 < ε / 4)
  have hpac := imperfectEq_pac_guarantee (by linarith : 0 < ε / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1)
    hIEQ t (ht D c hc)
  have hset : {h : X → Bool | classifierDist D h c ≤ ε} =
      {h : X → Bool | classifierDist D h c ≤ 4 * (ε / 4)} := by
    ext h; simp only [Set.mem_ofPred_eq]; ring_nf
  have hcomp := toOuterMeasure_toReal_add_compl
    (runImperfectEqAlg (groverIEQ inState hin (ε / 4) Q) t R)
    {h | classifierDist D h c ≤ ε}
  have hcompl_eq : {h : X → Bool | classifierDist D h c ≤ ε}ᶜ =
      {h | ε < classifierDist D h c} := by
    ext h; simp
  rw [hcompl_eq, hset] at hcomp
  have hfail_real : ((runImperfectEqAlg (groverIEQ inState hin (ε / 4) Q) t R).toOuterMeasure
      {h | ε < classifierDist D h c}).toReal ≤ δ := by linarith
  exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδ0.le).mpr hfail_real

/-- **Sharper `log³ (1 / ε)` Upper Bound** (strengthening Theorem 1.1 via `BoostEQ`): there exists
a universal constant `C_ub > 0` such that every concept class `C` of VC dimension at most `d` on a
finite domain `X` is `(ε, δ)`-quantum PAC learnable in at most
`(C_ub / √ε) * (d + log (1 / δ)) * (log (1 / ε))³` queries to `Q` and `Q†`. -/
theorem quantum_pac_upper_bound_log_cube.{u, v} :
    ∃ C_ub : ℝ, 0 < C_ub ∧
      ∀ {X : Type u} {Anc : Type v} [Fintype X] [Fintype Anc]
        (C : ConceptClass X Bool) {d : ℕ}
        (_hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
        (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (_hin : ‖inState‖ = 1)
        {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2),
        ∃ (W : Type (max u v)) (_ : Fintype W) (T : ℕ)
          (alg : QuantumOracleCircuit X Anc W (X → Bool) T),
          (∀ anc0 : EuclideanSpace ℂ Anc, ‖anc0‖ = 1 →
            IsQuantumPACLearner C ε δ inState anc0 alg) ∧
          (T : ℝ) ≤ (C_ub / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) *
            (Real.log (1 / ε)) ^ 3 := by
  obtain ⟨C_eq, hC_eq_pos, hC_eq⟩ := boostEqQueryCount_le_log_cube
  refine ⟨120000 * C_eq + 120000, by positivity, fun {X} {Anc} _ _ C d hC inState hin ε δ
      hε0 hε1 hδ0 hδ1 => ?_⟩
  classical
  let ε' : ℝ := ε / 4
  let δ' : ℝ := δ / 2
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  have hε'1 : ε' ≤ 1 / 2 := by dsimp [ε']; linarith
  have hδ'0 : 0 < δ' := by dsimp [δ']; linarith
  have hδ'1 : δ' ≤ 1 / 2 := by dsimp [δ']; linarith
  set T_E := boostEqQueryCount d ε' δ'
  set R := imperfectEqBudget T_E (1 / 4) δ'
  obtain ⟨alg, hpac⟩ := quantum_pac_of_idealEq C inState hin hε0 hδ0 (by linarith)
    (boostEqTree C d ε' δ')
    (fun D c hc => boostEqTree_pac_guarantee hc hC hε'0 hδ'0 (by linarith))
  refine ⟨AdaptiveWork X Anc (groverRange ε') R, inferInstance,
    R * groverQueryCount ε', alg, hpac, ?_⟩
  -- Bound `groverQueryCount (ε/4) ≤ 10 / √ε`.
  have hG_le : (groverQueryCount ε' : ℝ) ≤ 10 / Real.sqrt ε := by
    have h1 := groverQueryCount_le hε'0 (by linarith : ε' ≤ 1)
    have hsqrt : Real.sqrt ε' = Real.sqrt ε / 2 := by
      rw [show ε' = ε / 4 by rfl, Real.sqrt_div hε0.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt] at h1
    have h2 : 4 / (Real.sqrt ε / 2) = 8 / Real.sqrt ε := by ring
    have hsqrt_le : Real.sqrt ε ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have h1_le : (1 : ℝ) ≤ 2 / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]; linarith
    have hsum : 8 / Real.sqrt ε + 2 / Real.sqrt ε = 10 / Real.sqrt ε := by ring
    linarith
  -- Relate `log(1/ε')` and `log(1/δ')` to `log(1/ε)` and `log(1/δ)`.
  set logE := Real.log (1 / ε)
  set logD := Real.log (1 / δ)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogE_ge : (1 / 2 : ℝ) < logE :=
    hlog2.trans_le (Real.log_le_log two_pos (by rw [le_div_iff₀ hε0]; linarith))
  have hlogD_ge : (1 / 2 : ℝ) < logD :=
    hlog2.trans_le (Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith))
  have hlogE'_le : Real.log (1 / ε') ≤ 5 * logE := by
    rw [show 1 / ε' = 4 * (1 / ε) by dsimp [ε']; ring, Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have hlogD'_le : Real.log (1 / δ') ≤ 3 * logD := by
    rw [show 1 / δ' = 2 * (1 / δ) by dsimp [δ']; ring, Real.log_mul two_ne_zero (by positivity)]
    linarith
  have hTE_le : (T_E : ℝ) ≤ 375 * C_eq * ((d : ℝ) + logD) * logE ^ 3 := by
    have hraw := hC_eq d hε'0 hε'1 hδ'0 hδ'1
    have hlogE'_nn : 0 ≤ Real.log (1 / ε') := Real.log_nonneg (by rw [one_le_div hε'0]; linarith)
    have hpow3 : Real.log (1 / ε') ^ 3 ≤ 125 * logE ^ 3 := by
      have := pow_le_pow_left₀ hlogE'_nn hlogE'_le 3
      linarith [show (5 * logE) ^ 3 = 125 * logE ^ 3 by ring]
    have hsum_le : (d : ℝ) + Real.log (1 / δ') ≤ 3 * ((d : ℝ) + logD) := by
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have hlogD'_nn : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (by rw [one_le_div hδ'0]; linarith)
    calc (T_E : ℝ) ≤ C_eq * ((d : ℝ) + Real.log (1 / δ')) * Real.log (1 / ε') ^ 3 := hraw
      _ ≤ C_eq * (3 * ((d : ℝ) + logD)) * (125 * logE ^ 3) := by
          have h1 : C_eq * ((d : ℝ) + Real.log (1 / δ')) ≤
              C_eq * (3 * ((d : ℝ) + logD)) := by nlinarith
          exact mul_le_mul h1 hpow3 (by positivity) (by positivity)
      _ = 375 * C_eq * ((d : ℝ) + logD) * logE ^ 3 := by ring
  -- Bound `R = imperfectEqBudget T_E (1/4) δ' ≤ (12000 * C_eq + 12000) * (d + logD) * logE ^ 3`.
  have hR_le : (R : ℝ) ≤ (12000 * C_eq + 12000) * ((d : ℝ) + logD) * logE ^ 3 := by
    have hbud := imperfectEqBudget_le T_E (by norm_num : (0 : ℝ) < 1 / 4) hδ'0 (by linarith)
    have hS : (1 / 2 : ℝ) ≤ (d : ℝ) + logD := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hlogE3 : (1 / 8 : ℝ) ≤ logE ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlogE_ge.le 3
      norm_num at this; exact this
    have hprod_ge : (1 / 16 : ℝ) ≤ ((d : ℝ) + logD) * logE ^ 3 := by nlinarith
    have hlogD_le_prod : logD ≤ 8 * ((d : ℝ) + logD) * logE ^ 3 := by
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have heq : 2 * (T_E : ℝ) / (1 / 4 : ℝ) +
        (1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / δ') =
        8 * (T_E : ℝ) + 8 * Real.log (1 / δ') := by ring
    have hbranch : max 1 (2 * (T_E : ℝ) / (1 / 4 : ℝ) +
        (1 / (2 * (1 / 4 : ℝ) ^ 2)) * Real.log (1 / δ') + 1) ≤
        (4000 * C_eq + 4000) * ((d : ℝ) + logD) * logE ^ 3 := by
      refine max_le ?_ ?_
      · nlinarith
      · rw [heq]
        calc 8 * (T_E : ℝ) + 8 * Real.log (1 / δ') + 1
            ≤ 8 * (375 * C_eq * ((d : ℝ) + logD) * logE ^ 3) + 8 * (3 * logD) + 1 := by
              linarith
          _ ≤ (4000 * C_eq + 4000) * ((d : ℝ) + logD) * logE ^ 3 := by nlinarith
    exact hbud.trans (by nlinarith)
  push_cast
  calc (R : ℝ) * (groverQueryCount ε' : ℝ)
      ≤ ((12000 * C_eq + 12000) * ((d : ℝ) + logD) * logE ^ 3) * (10 / Real.sqrt ε) :=
        mul_le_mul hR_le hG_le (Nat.cast_nonneg _) (by positivity)
    _ = ((120000 * C_eq + 120000) / Real.sqrt ε) * ((d : ℝ) + logD) * logE ^ 3 := by ring

/-- **Theorem 1.1** (`eqn:q_upp_bound`): there exists a universal constant `C_ub > 0` such that
every concept class `C` of VC dimension at most `d` on a finite domain `X` can be `(ε, δ)`-quantum
PAC learned using at most `(C_ub / √ε) * (d + log (1 / δ)) * (log (1 / ε))⁹` calls to a state
preparation oracle `Q` and its inverse `Q†`. -/
theorem quantum_pac_upper_bound.{u, v} :
    ∃ C_ub : ℝ, 0 < C_ub ∧
      ∀ {X : Type u} {Anc : Type v} [Fintype X] [Fintype Anc]
        (C : ConceptClass X Bool) {d : ℕ}
        (_hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
        (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (_hin : ‖inState‖ = 1)
        {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2),
        ∃ (W : Type (max u v)) (_ : Fintype W) (T : ℕ)
          (alg : QuantumOracleCircuit X Anc W (X → Bool) T),
          (∀ anc0 : EuclideanSpace ℂ Anc, ‖anc0‖ = 1 →
            IsQuantumPACLearner C ε δ inState anc0 alg) ∧
          (T : ℝ) ≤ (C_ub / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) *
            (Real.log (1 / ε)) ^ 9 := by
  obtain ⟨C0, hCpos, hbound⟩ := quantum_pac_upper_bound_log_cube
  refine ⟨64 * C0, by positivity, fun {X} {Anc} _ _ C d hC inState hin ε δ
      hε0 hε1 hδ0 hδ1 => ?_⟩
  obtain ⟨W, hW, T, alg, hpac, hT⟩ := hbound C hC inState hin hε0 hε1 hδ0 hδ1
  refine ⟨W, hW, T, alg, hpac, ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogE : (1 / 2 : ℝ) < Real.log (1 / ε) :=
    hlog2.trans_le (Real.log_le_log two_pos (by rw [le_div_iff₀ hε0]; linarith))
  have hpow6 : (1 : ℝ) ≤ 64 * (Real.log (1 / ε)) ^ 6 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log (1 / ε) := by linarith
    have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 6
    linarith [show (2 * Real.log (1 / ε)) ^ 6 = 64 * (Real.log (1 / ε)) ^ 6 by ring]
  have hlogD_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hfac_nn : 0 ≤ (C0 / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) *
      (Real.log (1 / ε)) ^ 3 := by positivity
  calc (T : ℝ)
      ≤ (C0 / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 := hT
    _ = (C0 / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 * 1 :=
        (mul_one _).symm
    _ ≤ (C0 / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 *
          (64 * (Real.log (1 / ε)) ^ 6) := mul_le_mul_of_nonneg_left hpow6 hfac_nn
    _ = ((64 * C0) / Real.sqrt ε) * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 9 := by
        ring

end UpperBoundMain

end Papers.arxiv_2309_10887
