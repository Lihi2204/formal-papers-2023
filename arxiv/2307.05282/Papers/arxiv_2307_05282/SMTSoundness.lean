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

public import Papers.arxiv_2307_05282.SMTEncoding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness, Completeness, ETR Reduction, and Variable-Count Bound for Algorithm 1

This module proves the master soundness and completeness theorems (`phiExpBlock_sound` and
`phiExpBlock_complete`) for the repaired Section 5 / Appendix Algorithms 2–4 real-arithmetic
encoding blocks defined in `SMTEncoding.lean`, and deduces soundness, completeness,
`Cslib.Complexity.ETR` membership, and the exact variable-count complexity bound
(`main.tex:1310`) for the repaired uniform Algorithm 1 formula (`alg1RepairedFormula`).

## Main definitions

* `Alg1Var`: variable type `(Fin M.nStates × Fin M.nActs) ⊕ ExpVar M m q.body` of Algorithm 1.
* `alg1RepairedFormula`: full repaired Algorithm 1 formula in
  `Cslib.Logic.RealArithmetic.Formula`.

## Main results

* `stutterInducedDTMC_counting_prob_eq`: one-step transition probability of a memoryless
  scheduler with an `m`-bounded counting stutter-scheduler equals the Algorithm 1
  `∑ α, σ * go * tr` expansion.
* `phiExpBlock_sound`, `phiExpBlock_complete`: master soundness and completeness of
  `phiStutBlock ∧ phiSemBlock`.
* `alg1_repaired_sound_complete_uniform`, `alg1_repaired_mem_ETR`: exact soundness, completeness,
  and `Cslib.Complexity.ETR` reduction for `M.toMDP.SatisfiesUniformRestricted m hm q`.
* `alg1_var_count_bound`: exact variable-count upper bound polynomial in `|S|`, `|Act|`, `m`,
  and formula size, and exponential only in `q.n` (`main.tex:1310`).
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators
open Cslib.Logic.RealArithmetic Cslib.Complexity

/-! ### Reusable Constraint Blocks (`phiStutBlock`, `phiSemBlock`) & Product Embedding -/

section ConstraintBlocks

variable {N : ℕ}

/-- Constraint `φ_go` and `φ_Tr` together with `τ_{i, s, α} ∈ [m]` (Lines 2–4 of Algorithm 1,
`main.tex:1139-1148, 1266-1275`). -/
@[expose]
noncomputable def phiStutBlock (M : RatMDP) (m : ℕ) {n : ℕ} (body : RatNQFormula ℕ n)
    (vExp : ExpVar M m body → Fin N) : Formula N :=
  .and
    (raAndFintype fun p : Fin n × Fin M.nStates × Fin M.nActs =>
      raOrFintype fun j : Fin m =>
        raEq (.var (vExp (.stut p.1 p.2.1 p.2.2))) (.const (j.1 : ℤ)))
    (raAndFintype fun p :
        Fin n × (Fin M.nStates × Fin m) × Fin M.nActs × (Fin M.nStates × Fin m) =>
      let i := p.1
      let s := p.2.1.1
      let j := p.2.1.2
      let α := p.2.2.1
      let s' := p.2.2.2.1
      let j' := p.2.2.2.2
      let vGo : Term N := .var (vExp (.go i (s, j) α (s', j')))
      let vTr : Term N := .var (vExp (.tr i (s, j) α (s', j')))
      let vSt : Term N := .var (vExp (.stut i s α))
      if fsucc M m (s, j) α (s', j') then
        .and
          (.and
            (.or (raEq vGo (.const 0)) (raEq vGo (.const 1)))
            (raIff (raEq vGo (.const 1))
              (.or
                (if s' = s ∧ j'.1 = j.1 + 1 then raLt (.const (j.1 : ℤ)) vSt else .false)
                (if j'.1 = 0 ∧ 0 < M.trans s α s' then raGe (.const (j.1 : ℤ)) vSt else .false))))
          (if j'.1 = j.1 + 1 then raEq vTr (.const 1)
           else if j'.1 = 0 then raEqRat vTr (M.trans s α s')
           else raEq vTr (.const 0))
      else
        .and (raEq vGo (.const 0)) (raEq vTr (.const 0)))

/-- One-step product transition term
`∏ i, σ_{schedIdx i, s_i, α_i} * go_{i, u_i, α_i, u'_i} * tr_{i, u_i, α_i, u'_i}`. -/
@[expose]
noncomputable def stepWeightTerm (M : RatMDP) (m : ℕ) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (vSched : Fin k → Fin M.nStates → Fin M.nActs → Fin N)
    (vExp : ExpVar M m body → Fin N)
    (u : Fin n → Fin M.nStates × Fin m) (αVec : Fin n → Fin M.nActs)
    (u' : Fin n → Fin M.nStates × Fin m) : Term N :=
  raProdFintype fun i : Fin n =>
    .mul (.mul (.var (vSched (schedIdx i) (u i).1 (αVec i)))
      (.var (vExp (.go i (u i) (αVec i) (u' i)))))
      (.var (vExp (.tr i (u i) (αVec i) (u' i))))

/-- One-step positive-support indicator product
`∏ i, σ_{schedIdx i, s_i, α_i} * go_{i, u_i, α_i, u'_i}` (`main.tex:1219-1223`). -/
@[expose]
noncomputable def stepPosTerm (M : RatMDP) (m : ℕ) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (vSched : Fin k → Fin M.nStates → Fin M.nActs → Fin N)
    (vExp : ExpVar M m body → Fin N)
    (u : Fin n → Fin M.nStates × Fin m) (αVec : Fin n → Fin M.nActs)
    (u' : Fin n → Fin M.nStates × Fin m) : Term N :=
  raProdFintype fun i : Fin n =>
    .mul (.var (vSched (schedIdx i) (u i).1 (αVec i)))
      (.var (vExp (.go i (u i) (αVec i) (u' i))))

/-- Full semantic encoding `φ_sem` of Algorithms 2, 3, and 4 (`main.tex:1187-1239, 1444-1567`),
with the `0 ≤ pr` repair of Finding 2 on unbounded Until (`main.tex:1191-1230, 1525-1563`). -/
@[expose]
noncomputable def phiSemBlock (M : RatMDP) (m : ℕ) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (vSched : Fin k → Fin M.nStates → Fin M.nActs → Fin N)
    (vExp : ExpVar M m body → Fin N) : Formula N :=
  .and
    (raAndFintype (ι := (Fin n → Fin M.nStates × Fin m) × { φ // φ ∈ body.subNQs })
      fun ⟨u, ⟨φ, hφ⟩⟩ =>
      let vh : Term N := .var (vExp (.holds u ⟨φ, hφ⟩))
      .and (.or (raEq vh (.const 0)) (raEq vh (.const 1)))
        (match φ, hφ with
        | .tt, _ => raEq vh (.const 1)
        | .atom a i, _ =>
          if a ∈ M.labels (u i).1 then raEq vh (.const 1) else raEq vh (.const 0)
        | .and φ₁ φ₂, hφ =>
          raIff (raEq vh (.const 1))
            (.and (raEq (.var (vExp (.holds u ⟨φ₁, mem_subNQs_and_left hφ⟩))) (.const 1))
              (raEq (.var (vExp (.holds u ⟨φ₂, mem_subNQs_and_right hφ⟩))) (.const 1)))
        | .not φ', hφ =>
          raIff (raEq vh (.const 1))
            (.not (raEq (.var (vExp (.holds u ⟨φ', mem_subNQs_not hφ⟩))) (.const 1)))
        | .rel op e₁ e₂, hφ =>
          raIff (raEq vh (.const 1))
            (raRel op (.var (vExp (.prob u ⟨e₁, mem_subProbs_rel_left hφ⟩)))
              (.var (vExp (.prob u ⟨e₂, mem_subProbs_rel_right hφ⟩))))))
    (raAndFintype (ι := (Fin n → Fin M.nStates × Fin m) × { e // e ∈ body.subProbs })
      fun ⟨u, ⟨e, he⟩⟩ =>
      let vp : Term N := .var (vExp (.prob u ⟨e, he⟩))
      match e, he with
      | .const r, _ => raEqRat vp r
      | .add e₁ e₂, he =>
        raEq vp (.add (.var (vExp (.prob u ⟨e₁, mem_subProbs_add_left he⟩)))
          (.var (vExp (.prob u ⟨e₂, mem_subProbs_add_right he⟩))))
      | .sub e₁ e₂, he =>
        raEq vp (raSub (.var (vExp (.prob u ⟨e₁, mem_subProbs_sub_left he⟩)))
          (.var (vExp (.prob u ⟨e₂, mem_subProbs_sub_right he⟩))))
      | .mul e₁ e₂, he =>
        raEq vp (.mul (.var (vExp (.prob u ⟨e₁, mem_subProbs_mul_left he⟩)))
          (.var (vExp (.prob u ⟨e₂, mem_subProbs_mul_right he⟩))))
      | .prob (.next φ'), he =>
        raEq vp (raSumFintype fun αVec : Fin n → Fin M.nActs =>
          raSumFintype fun u' : Fin n → Fin M.nStates × Fin m =>
            .mul (stepWeightTerm M m schedIdx body vSched vExp u αVec u')
              (.var (vExp (.holds u' ⟨φ', mem_subNQs_of_prob_next he⟩))))
      | .prob (.until φ₁ φ₂), he =>
        let vh1 := raEq (.var (vExp (.holds u ⟨φ₁, mem_subNQs_until_left he⟩))) (.const 1)
        let vh2 := raEq (.var (vExp (.holds u ⟨φ₂, mem_subNQs_until_right he⟩))) (.const 1)
        .and (raGe vp (.const 0))
          (.and (raImp vh2 (raEq vp (.const 1)))
            (.and (raImp (.and (.not vh1) (.not vh2)) (raEq vp (.const 0)))
              (raImp (.and vh1 (.not vh2))
                (.and
                  (raEq vp (raSumFintype fun αVec : Fin n → Fin M.nActs =>
                    raSumFintype fun u' : Fin n → Fin M.nStates × Fin m =>
                      .mul (stepWeightTerm M m schedIdx body vSched vExp u αVec u')
                        (.var (vExp (.prob u' ⟨.prob (.until φ₁ φ₂), he⟩)))))
                  (raImp (raGt vp (.const 0))
                    (raOrFintype fun αVec : Fin n → Fin M.nActs =>
                      raOrFintype fun u' : Fin n → Fin M.nStates × Fin m =>
                        .and (raGt (stepPosTerm M m schedIdx body vSched vExp u αVec u') (.const 0))
                          (.or (raEq (.var (vExp (.holds u' ⟨φ₂, mem_subNQs_until_right he⟩)))
                              (.const 1))
                            (raLt (.var (vExp (.dist u' ⟨.prob (.until φ₁ φ₂), he⟩)))
                              (.var (vExp (.dist u ⟨.prob (.until φ₁ φ₂), he⟩))))))))))))

/-- Canonical bijection between product state tuples `Fin n → Fin M.nStates × Fin m` and the
state space `∀ i : Fin n, PUnit × Fin m × Fin M.nStates` of `inducedProductDTMC` for memoryless
schedulers and `m`-bounded counting stutter-schedulers. -/
@[expose]
def embedProdState {M : RatMDP} {m n : ℕ}
    (u : Fin n → Fin M.nStates × Fin m) :
    ∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates :=
  fun i => (PUnit.unit, (u i).2, (u i).1)

/-- Equivalence packaging `embedProdState`. -/
@[expose]
def embedProdStateEquiv (M : RatMDP) (m n : ℕ) :
    (Fin n → Fin M.nStates × Fin m) ≃ (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) where
  toFun := embedProdState
  invFun y i := ((y i).2.2, (y i).2.1)
  left_inv u := by funext i; exact Prod.ext rfl rfl
  right_inv y := by funext i; exact Prod.ext rfl (Prod.ext rfl rfl)

end ConstraintBlocks

/-! ### One-Step Counting-Stutter Transition Expansion -/

/-- One-step transition probability of `M.toMDP.stutterInducedDTMC σ c.toStutterScheduler`
matches the Algorithm 1 `∑ α, σ * go * tr` formula. -/
theorem stutterInducedDTMC_counting_prob_eq (M : RatMDP) {m : ℕ} (hm : 0 < m)
    (tbl : Fin M.nStates → Fin M.nActs → ℝ) (htbl : IsValidSchedTable M tbl)
    (c : CountingStutterScheduler M.toMDP m hm)
    (sj sj' : Fin M.nStates × Fin m)
    (go tr : Fin M.nActs → ℝ)
    (hgo : ∀ α, go α =
      if (sj.2.1 < (c.dur sj.1 α).1 ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
          ((c.dur sj.1 α).1 ≤ sj.2.1 ∧ sj'.2.1 = 0 ∧ 0 < M.trans sj.1 α sj'.1)
      then 1 else 0)
    (htr : ∀ α, fsucc M m sj α sj' →
      tr α = if sj'.2.1 = sj.2.1 + 1 then 1 else if sj'.2.1 = 0 then (M.trans sj.1 α sj'.1 : ℝ)
        else 0) :
    (M.toMDP.stutterInducedDTMC (mkUniformMemoryless M tbl htbl) c.toStutterScheduler).prob
        (PUnit.unit, sj.2, sj.1) (PUnit.unit, sj'.2, sj'.1) =
      ∑ α : Fin M.nActs, tbl sj.1 α * go α * tr α := by
  classical
  have hbase := MDP.stutterInducedDTMC_prob_add M.toMDP (mkUniformMemoryless M tbl htbl)
    c.toStutterScheduler PUnit.unit PUnit.unit sj.2 sj'.2 sj.1 sj'.1
  have hst := MDP.stutProb_eq (mkUniformMemoryless M tbl htbl) c.toStutterScheduler
    PUnit.unit sj.2 sj'.2 sj.1
  have hco := MDP.contProb_eq M.toMDP (mkUniformMemoryless M tbl htbl) c.toStutterScheduler
    PUnit.unit sj.2 sj'.2 sj.1 sj'.1
  refine hbase.trans ?_
  rw [hst, hco]
  have hu_eq : (@Eq (mkUniformMemoryless M tbl htbl).Mode PUnit.unit PUnit.unit) ↔ True :=
    iff_true_intro rfl
  have hm_eq : (@Eq (mkUniformMemoryless M tbl htbl).Mode PUnit.unit
      ((mkUniformMemoryless M tbl htbl).modef PUnit.unit sj.1)) ↔ True := iff_true_intro rfl
  have hact_eq : ∀ α, (mkUniformMemoryless M tbl htbl).act PUnit.unit sj.1 α = tbl sj.1 α :=
    fun _ => rfl
  simp only [hu_eq, hm_eq, hact_eq, true_and, ↓reduceIte, RatMDP.toMDP_trans]
  have hsplit :
      (if sj'.1 = sj.1 then
        ∑ α : Fin M.nActs, if c.toStutterScheduler.modef sj.2 sj.1 α = sj'.2 then
          tbl sj.1 α * c.toStutterScheduler.act sj.2 sj.1 α .stutter else 0
      else 0) +
      (∑ α : Fin M.nActs, if c.toStutterScheduler.modef sj.2 sj.1 α = sj'.2 then
        tbl sj.1 α * c.toStutterScheduler.act sj.2 sj.1 α .proceed * (M.trans sj.1 α sj'.1 : ℝ)
      else 0) =
      ∑ α : Fin M.nActs,
        ((if sj'.1 = sj.1 ∧ c.toStutterScheduler.modef sj.2 sj.1 α = sj'.2 then
            tbl sj.1 α * c.toStutterScheduler.act sj.2 sj.1 α .stutter else 0) +
         (if c.toStutterScheduler.modef sj.2 sj.1 α = sj'.2 then
            tbl sj.1 α * c.toStutterScheduler.act sj.2 sj.1 α .proceed * (M.trans sj.1 α sj'.1 : ℝ)
          else 0)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    by_cases hs : sj'.1 = sj.1 <;> simp [hs]
  rw [hsplit]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hgo α]
  have hcm : (c.toStutterScheduler.modef sj.2 sj.1 α = sj'.2) ↔
      ((if h : sj.2.1 < (c.dur sj.1 α).1 then ⟨sj.2.1 + 1, lt_of_le_of_lt h (c.dur sj.1 α).2⟩
        else (⟨0, hm⟩ : Fin m)) = sj'.2) := Iff.rfl
  have hcs : c.toStutterScheduler.act sj.2 sj.1 α .stutter =
      if sj.2.1 < (c.dur sj.1 α).1 then 1 else 0 :=
    CountingStutterScheduler.toStutterScheduler_act_stutter c sj.2 sj.1 α
  have hcp : c.toStutterScheduler.act sj.2 sj.1 α .proceed =
      if sj.2.1 < (c.dur sj.1 α).1 then 0 else 1 :=
    CountingStutterScheduler.toStutterScheduler_act_proceed c sj.2 sj.1 α
  simp only [hcm, hcs, hcp]
  by_cases hlt : sj.2.1 < (c.dur sj.1 α).1
  · have hnotge : ¬ ((c.dur sj.1 α).1 ≤ sj.2.1) := by omega
    simp only [hlt, ↓reduceDIte, ↓reduceIte, hnotge, false_and, or_false, mul_one, mul_zero,
      zero_mul, ite_self, add_zero]
    have hmode : (⟨sj.2.1 + 1, lt_of_le_of_lt hlt (c.dur sj.1 α).2⟩ : Fin m) = sj'.2 ↔
        sj'.2.1 = sj.2.1 + 1 := by
      constructor
      · intro h; exact (congrArg Fin.val h).symm
      · intro h; exact Fin.ext h.symm
    simp only [hmode, true_and]
    by_cases hc : sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1
    · have hf : fsucc M m sj α sj' := Or.inl ⟨lt_of_le_of_lt hlt (c.dur sj.1 α).2, hc.1, hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc, htr α hf, ite_eq_left hc.2]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc]
      ring
  · have hge : (c.dur sj.1 α).1 ≤ sj.2.1 := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceDIte, ↓reduceIte, hge, true_and, false_and, false_or, mul_zero,
      mul_one, ite_self, zero_add]
    have hmode : (⟨0, hm⟩ : Fin m) = sj'.2 ↔ sj'.2.1 = 0 := by
      constructor
      · intro h; exact (congrArg Fin.val h).symm
      · intro h; exact Fin.ext h.symm
    simp only [hmode]
    by_cases hj0 : sj'.2.1 = 0
    · have hjne : sj'.2.1 ≠ sj.2.1 + 1 := by omega
      by_cases hpos : 0 < M.trans sj.1 α sj'.1
      · have hf : fsucc M m sj α sj' := Or.inr ⟨hpos, hj0⟩
        rw [ite_eq_left hj0, ite_eq_left ⟨hj0, hpos⟩, htr α hf, ite_eq_right hjne, ite_eq_left hj0]
        ring
      · have h0 : M.trans sj.1 α sj'.1 = 0 :=
          le_antisymm (not_lt.1 hpos) (M.trans_nonneg sj.1 α sj'.1)
        simp [hj0, h0]
    · simp [hj0]

/-! ### Master Soundness and Completeness of `phiStutBlock ∧ phiSemBlock` -/

section MasterSoundComplete

variable {N : ℕ}

private theorem stepWeight_sum_and_pos_iff (M : RatMDP) {m : ℕ} (hm : 0 < m) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (vSched : Fin k → Fin M.nStates → Fin M.nActs → Fin N)
    (vExp : ExpVar M m body → Fin N) (x : Fin N → ℝ)
    (hsched : ∀ r : Fin k, IsValidSchedTable M (fun s α => x (vSched r s α)))
    (cs : Fin n → CountingStutterScheduler M.toMDP m hm)
    (hgo_val : ∀ i sj α sj',
      x (vExp (.go i sj α sj')) =
        if (sj.2.1 < ((cs i).dur sj.1 α).1 ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
            (((cs i).dur sj.1 α).1 ≤ sj.2.1 ∧ sj'.2.1 = 0 ∧ 0 < M.trans sj.1 α sj'.1)
        then 1 else 0)
    (htr_val : ∀ i sj α sj', fsucc M m sj α sj' →
      x (vExp (.tr i sj α sj')) =
        if sj'.2.1 = sj.2.1 + 1 then 1 else if sj'.2.1 = 0 then (M.trans sj.1 α sj'.1 : ℝ)
        else 0)
    (htr_nonneg : ∀ i sj α sj', 0 ≤ x (vExp (.tr i sj α sj'))) :
    let σs : Fin k → Scheduler.{0} M.toMDP :=
      fun r => mkUniformMemoryless M (fun s α => x (vSched r s α)) (hsched r)
    let D := M.toMDP.inducedProductDTMC (fun i => σs (schedIdx i))
      (fun i => (cs i).toStutterScheduler)
    (∀ u u' : Fin n → Fin M.nStates × Fin m,
      ∑ αVec : Fin n → Fin M.nActs,
        (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x =
      D.prob (embedProdState u) (embedProdState u')) ∧
    (∀ u u' : Fin n → Fin M.nStates × Fin m,
      (∃ αVec : Fin n → Fin M.nActs,
        0 < (stepPosTerm M m schedIdx body vSched vExp u αVec u').eval x) ↔
      0 < D.prob (embedProdState u) (embedProdState u')) := by
  intro σs D
  have hgo_pos_tr_pos : ∀ i sj α sj', x (vExp (.go i sj α sj')) = 1 →
      0 < x (vExp (.tr i sj α sj')) := by
    intro i ⟨s, j⟩ α ⟨s', j'⟩ hg1
    rw [hgo_val] at hg1
    by_cases hc : (j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
        (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s')
    · rcases hc with ⟨hlt, hs', hj'⟩ | ⟨_, hj0, hpos⟩
      · have hf : fsucc M m (s, j) α (s', j') :=
          Or.inl ⟨lt_of_le_of_lt hlt ((cs i).dur s α).2, hs', hj'⟩
        rw [htr_val i (s, j) α (s', j') hf, ite_eq_left hj']; norm_num
      · have hf : fsucc M m (s, j) α (s', j') := Or.inr ⟨hpos, hj0⟩
        have hjne : j'.1 ≠ j.1 + 1 := by omega
        rw [htr_val i (s, j) α (s', j') hf, ite_eq_right hjne, ite_eq_left hj0]
        exact_mod_cast hpos
    · rw [ite_eq_right hc] at hg1; norm_num at hg1
  have hgo_nonneg : ∀ i sj α sj', 0 ≤ x (vExp (.go i sj α sj')) := by
    intro i sj α sj'; rw [hgo_val]; split_ifs <;> norm_num
  have hprob_sum : ∀ u u' : Fin n → Fin M.nStates × Fin m,
      ∑ αVec : Fin n → Fin M.nActs,
        (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x =
      D.prob (embedProdState u) (embedProdState u') := by
    intro u u'
    have hprod := MDP.inducedProductDTMC_prob M.toMDP (fun i => σs (schedIdx i))
      (fun i => (cs i).toStutterScheduler) (embedProdState u) (embedProdState u')
    refine Eq.trans ?_ hprod.symm
    simp only [stepWeightTerm, raProdFintype_eval, Term.eval]
    have hps := (Fintype.prod_sum fun (i : Fin n) (α : Fin M.nActs) =>
      x (vSched (schedIdx i) (u i).1 α) *
        x (vExp (.go i (u i) α (u' i))) *
        x (vExp (.tr i (u i) α (u' i)))).symm
    refine hps.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (stutterInducedDTMC_counting_prob_eq M hm _ (hsched (schedIdx i)) (cs i) (u i) (u' i)
      (fun α => x (vExp (.go i (u i) α (u' i)))) (fun α => x (vExp (.tr i (u i) α (u' i))))
      (fun α => hgo_val i (u i) α (u' i)) (fun α hf => htr_val i (u i) α (u' i) hf)).symm
  refine ⟨hprob_sum, fun u u' => ?_⟩
  rw [← hprob_sum u u']
  have hnn_w : ∀ αVec, 0 ≤ (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x := by
    intro αVec
    simp only [stepWeightTerm, raProdFintype_eval, Term.eval]
    exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg ((hsched (schedIdx i)).1 _ _) (hgo_nonneg _ _ _ _))
        (htr_nonneg _ _ _ _)
  constructor
  · rintro ⟨αVec, hpos⟩
    simp only [stepPosTerm, raProdFintype_eval, Term.eval] at hpos
    have hfactor : ∀ i : Fin n,
        0 < x (vSched (schedIdx i) (u i).1 (αVec i)) * x (vExp (.go i (u i) (αVec i) (u' i))) := by
      intro i
      by_contra hle; push Not at hle
      have h0 : x (vSched (schedIdx i) (u i).1 (αVec i)) *
          x (vExp (.go i (u i) (αVec i) (u' i))) = 0 :=
        le_antisymm hle (mul_nonneg ((hsched (schedIdx i)).1 _ _) (hgo_nonneg _ _ _ _))
      have hp0 : ∏ j : Fin n, x (vSched (schedIdx j) (u j).1 (αVec j)) *
          x (vExp (.go j (u j) (αVec j) (u' j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    have hwpos : 0 < (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x := by
      simp only [stepWeightTerm, raProdFintype_eval, Term.eval]
      refine Finset.prod_pos fun i _ => mul_pos (hfactor i) ?_
      have hg1 : x (vExp (.go i (u i) (αVec i) (u' i))) = 1 := by
        have hgne : x (vExp (.go i (u i) (αVec i) (u' i))) ≠ 0 := fun hz => by
          have := hfactor i; simp [hz] at this
        rw [hgo_val] at hgne ⊢
        split_ifs at hgne ⊢ <;> tauto
      exact hgo_pos_tr_pos i (u i) (αVec i) (u' i) hg1
    exact lt_of_lt_of_le hwpos (Finset.single_le_sum (fun a _ => hnn_w a) (Finset.mem_univ αVec))
  · intro hsum
    have hex : ∃ αVec, 0 < (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x := by
      by_contra hno; push Not at hno
      have h0 : ∑ αVec, (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (hno a) (hnn_w a)
      linarith
    rcases hex with ⟨αVec, hwpos⟩
    refine ⟨αVec, ?_⟩
    simp only [stepWeightTerm, raProdFintype_eval, Term.eval] at hwpos
    simp only [stepPosTerm, raProdFintype_eval, Term.eval]
    refine Finset.prod_pos fun i _ => ?_
    by_contra hle; push Not at hle
    have h0 : x (vSched (schedIdx i) (u i).1 (αVec i)) *
        x (vExp (.go i (u i) (αVec i) (u' i))) = 0 :=
      le_antisymm hle (mul_nonneg ((hsched (schedIdx i)).1 _ _) (hgo_nonneg _ _ _ _))
    have hp0 : ∏ j : Fin n, x (vSched (schedIdx j) (u j).1 (αVec j)) *
        x (vExp (.go j (u j) (αVec j) (u' j))) *
        x (vExp (.tr j (u j) (αVec j) (u' j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_mul])
    linarith

/-- **Master Soundness Theorem for Algorithms 2–4**: any real assignment `x` satisfying
`phiStutBlock ∧ phiSemBlock` under valid scheduler tables yields `m`-bounded counting
stutter-schedulers `cs` matching `stut` such that `holds = 1 ↔ D.satNQ` and `prob = D.evalProbExpr`
across every subformula and product state tuple. -/
theorem phiExpBlock_sound (M : RatMDP) {m : ℕ} (hm : 0 < m) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (vSched : Fin k → Fin M.nStates → Fin M.nActs → Fin N)
    (vExp : ExpVar M m body → Fin N) (x : Fin N → ℝ)
    (hsched : ∀ r : Fin k, IsValidSchedTable M (fun s α => x (vSched r s α)))
    (hstut : x ∈ (phiStutBlock M m body vExp).solutionSet)
    (hsem : x ∈ (phiSemBlock M m schedIdx body vSched vExp).solutionSet) :
    ∃ cs : Fin n → CountingStutterScheduler M.toMDP m hm,
      (∀ i s α, x (vExp (.stut i s α)) = ((cs i).dur s α : ℝ)) ∧
      let σs : Fin k → Scheduler.{0} M.toMDP :=
        fun r => mkUniformMemoryless M (fun s α => x (vSched r s α)) (hsched r)
      let D := M.toMDP.inducedProductDTMC (fun i => σs (schedIdx i))
        (fun i => (cs i).toStutterScheduler)
      (∀ φ (hφ : φ ∈ body.subNQs) (u : Fin n → Fin M.nStates × Fin m),
        (x (vExp (.holds u ⟨φ, hφ⟩)) = 0 ∨ x (vExp (.holds u ⟨φ, hφ⟩)) = 1) ∧
        (x (vExp (.holds u ⟨φ, hφ⟩)) = 1 ↔ D.satNQ (embedProdState u) φ.toNQ)) ∧
      (∀ e (he : e ∈ body.subProbs) (u : Fin n → Fin M.nStates × Fin m),
        x (vExp (.prob u ⟨e, he⟩)) = D.evalProbExpr (embedProdState u) e.toProbExpr) := by
  unfold phiStutBlock at hstut
  simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype, mem_raOrFintype,
    mem_raEq, Term.eval, Int.cast_natCast] at hstut
  rcases hstut with ⟨hst_dom, hgo_tr⟩
  let cs : Fin n → CountingStutterScheduler M.toMDP m hm :=
    fun i => ⟨fun s α => (hst_dom (i, s, α)).choose⟩
  have hcs_eq : ∀ i s α, x (vExp (.stut i s α)) = ((cs i).dur s α : ℝ) :=
    fun i s α => (hst_dom (i, s, α)).choose_spec
  let σs : Fin k → Scheduler.{0} M.toMDP :=
    fun r => mkUniformMemoryless M (fun s α => x (vSched r s α)) (hsched r)
  let D : DTMC (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) ((_ : Fin n) × ℕ) :=
    M.toMDP.inducedProductDTMC (fun i => σs (schedIdx i))
      (fun i => (cs i).toStutterScheduler)
  have hgo_val : ∀ i sj α sj',
      x (vExp (.go i sj α sj')) =
        if (sj.2.1 < ((cs i).dur sj.1 α).1 ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
            (((cs i).dur sj.1 α).1 ≤ sj.2.1 ∧ sj'.2.1 = 0 ∧ 0 < M.trans sj.1 α sj'.1)
        then 1 else 0 := by
    intro i ⟨s, j⟩ α ⟨s', j'⟩
    have hp := hgo_tr (i, (s, j), α, (s', j'))
    dsimp only at hp
    by_cases hf : fsucc M m (s, j) α (s', j')
    · rw [ite_eq_left hf] at hp
      simp only [Formula.solutionSet, Set.mem_inter_iff, Set.mem_union, mem_raEq, mem_raIff,
        Term.eval, Int.cast_zero, Int.cast_one] at hp
      rcases hp with ⟨⟨h01, hiff⟩, _⟩
      have hrhs :
          (x ∈ (if s' = s ∧ j'.1 = j.1 + 1 then
              raLt (.const (j.1 : ℤ)) (.var (vExp (.stut i s α))) else .false).solutionSet ∨
           x ∈ (if j'.1 = 0 ∧ 0 < M.trans s α s' then
              raGe (.const (j.1 : ℤ)) (.var (vExp (.stut i s α))) else .false).solutionSet) ↔
          ((j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
           (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s')) := by
        constructor
        · rintro (hl | hr)
          · by_cases hc : s' = s ∧ j'.1 = j.1 + 1
            · rw [ite_eq_left hc, mem_raLt] at hl
              simp only [Term.eval, Int.cast_natCast, hcs_eq] at hl
              exact Or.inl ⟨Nat.cast_lt.1 hl, hc.1, hc.2⟩
            · rw [ite_eq_right hc] at hl; exact hl.elim
          · by_cases hc : j'.1 = 0 ∧ 0 < M.trans s α s'
            · rw [ite_eq_left hc, mem_raGe] at hr
              simp only [Term.eval, Int.cast_natCast, hcs_eq] at hr
              exact Or.inr ⟨Nat.cast_le.1 hr, hc.1, hc.2⟩
            · rw [ite_eq_right hc] at hr; exact hr.elim
        · rintro (⟨hlt, hs', hj'⟩ | ⟨hge, hj0, hpos⟩)
          · left
            rw [ite_eq_left ⟨hs', hj'⟩, mem_raLt]
            simp only [Term.eval, Int.cast_natCast, hcs_eq]
            exact Nat.cast_lt.2 hlt
          · right
            rw [ite_eq_left ⟨hj0, hpos⟩, mem_raGe]
            simp only [Term.eval, Int.cast_natCast, hcs_eq]
            exact Nat.cast_le.2 hge
      rw [hrhs] at hiff
      by_cases hc : (j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
          (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s')
      · rw [ite_eq_left hc]; exact hiff.2 hc
      · rw [ite_eq_right hc]
        rcases h01 with h0 | h1
        · exact h0
        · exact (hc (hiff.1 h1)).elim
    · rw [ite_eq_right hf] at hp
      simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raEq, Term.eval, Int.cast_zero] at hp
      have hnc : ¬ ((j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
          (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s')) := by
        rintro (⟨hlt, hs', hj'⟩ | ⟨_, hj0, hpos⟩)
        · exact hf (Or.inl ⟨lt_of_le_of_lt hlt ((cs i).dur s α).2, hs', hj'⟩)
        · exact hf (Or.inr ⟨hpos, hj0⟩)
      rw [ite_eq_right hnc]; exact hp.1
  have htr_val : ∀ i sj α sj', fsucc M m sj α sj' →
      x (vExp (.tr i sj α sj')) =
        if sj'.2.1 = sj.2.1 + 1 then 1 else if sj'.2.1 = 0 then (M.trans sj.1 α sj'.1 : ℝ)
        else 0 := by
    intro i ⟨s, j⟩ α ⟨s', j'⟩ hf
    have hp := hgo_tr (i, (s, j), α, (s', j'))
    dsimp only at hp
    rw [ite_eq_left hf] at hp
    have htr := hp.2
    split_ifs at htr ⊢
    · simpa [Formula.solutionSet, Term.eval] using htr
    · simpa [Term.eval] using (mem_raEqRat x _ _).1 htr
    · simpa [Formula.solutionSet, Term.eval] using htr
  have htr_nonneg : ∀ i sj α sj', 0 ≤ x (vExp (.tr i sj α sj')) := by
    intro i ⟨s, j⟩ α ⟨s', j'⟩
    by_cases hf : fsucc M m (s, j) α (s', j')
    · rw [htr_val i (s, j) α (s', j') hf]
      split_ifs
      · norm_num
      · exact Rat.cast_nonneg.2 (M.trans_nonneg s α s')
      · norm_num
    · have hp := hgo_tr (i, (s, j), α, (s', j'))
      dsimp only at hp
      rw [ite_eq_right hf] at hp
      have h0 : x (vExp (.tr i (s, j) α (s', j'))) = 0 := by
        simpa [Formula.solutionSet, Term.eval] using hp.2
      linarith
  obtain ⟨hprob_sum, hprob_pos_iff⟩ :=
    stepWeight_sum_and_pos_iff M hm schedIdx body vSched vExp x hsched cs hgo_val htr_val htr_nonneg
  unfold phiSemBlock at hsem
  simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype] at hsem
  rcases hsem with ⟨hsem_nq, hsem_pr⟩
  refine ⟨cs, hcs_eq, ?_⟩
  let P_nq (φ : RatNQFormula ℕ n) : Prop :=
    ∀ (hφ : φ ∈ body.subNQs) (u : Fin n → Fin M.nStates × Fin m),
      (x (vExp (.holds u ⟨φ, hφ⟩)) = 0 ∨ x (vExp (.holds u ⟨φ, hφ⟩)) = 1) ∧
      (x (vExp (.holds u ⟨φ, hφ⟩)) = 1 ↔ D.satNQ (embedProdState u) φ.toNQ)
  let P_pr (e : RatProbExpr ℕ n) : Prop :=
    ∀ (he : e ∈ body.subProbs) (u : Fin n → Fin M.nStates × Fin m),
      x (vExp (.prob u ⟨e, he⟩)) = D.evalProbExpr (embedProdState u) e.toProbExpr
  let P_pa (ψ : RatPathFormula ℕ n) : Prop :=
    match ψ with
    | .next φ' => P_nq φ'
    | .until φ₁ φ₂ => P_nq φ₁ ∧ P_nq φ₂
  have step_tt : P_nq .tt := fun hφ u => by
    have hc := hsem_nq (u, ⟨.tt, hφ⟩)
    simp only [Set.mem_union, mem_raEq, Term.eval, Int.cast_zero, Int.cast_one] at hc
    exact ⟨hc.1, by simp [hc.2]⟩
  have step_atom : ∀ a i, P_nq (.atom a i) := fun a i hφ u => by
    have hc := hsem_nq (u, ⟨.atom a i, hφ⟩)
    simp only [Set.mem_union, mem_raEq, Term.eval, Int.cast_zero, Int.cast_one] at hc
    refine ⟨hc.1, ?_⟩
    have hlab : ⟨i, a⟩ ∈ D.label (embedProdState u) ↔ a ∈ M.labels (u i).1 :=
      (MDP.inducedProductDTMC_label_iff M.toMDP (fun j => σs (schedIdx j))
        (fun j => (cs j).toStutterScheduler) (embedProdState u) i a).trans
        (by simp [embedProdState, RatMDP.toMDP_label])
    rw [RatNQFormula.toNQ_atom, DTMC.satNQ_atom, hlab]
    by_cases ha : a ∈ M.labels (u i).1
    · rw [ite_eq_left ha] at hc
      simp only [mem_raEq, Term.eval, Int.cast_one] at hc
      simp [ha, hc.2]
    · rw [ite_eq_right ha] at hc
      simp only [mem_raEq, Term.eval, Int.cast_zero] at hc
      simp [ha, hc.2]
  have step_and : ∀ φ₁ φ₂, P_nq φ₁ → P_nq φ₂ → P_nq (.and φ₁ φ₂) :=
    fun φ₁ φ₂ ih₁ ih₂ hφ u => by
      have hc := hsem_nq (u, ⟨.and φ₁ φ₂, hφ⟩)
      simp only [Formula.solutionSet, Set.mem_inter_iff, Set.mem_union, mem_raEq, mem_raIff,
        Term.eval, Int.cast_zero, Int.cast_one] at hc
      refine ⟨hc.1, ?_⟩
      rw [hc.2, (ih₁ _ u).2, (ih₂ _ u).2]
      simp
  have step_not : ∀ φ', P_nq φ' → P_nq (.not φ') := fun φ' ih hφ u => by
    have hc := hsem_nq (u, ⟨.not φ', hφ⟩)
    simp only [Formula.solutionSet, Set.mem_union, mem_raEq, mem_raIff,
      Set.mem_compl_iff, Term.eval, Int.cast_zero, Int.cast_one] at hc
    refine ⟨hc.1, ?_⟩
    rw [hc.2, (ih _ u).2]
    simp
  have step_rel : ∀ op e₁ e₂, P_pr e₁ → P_pr e₂ → P_nq (.rel op e₁ e₂) :=
    fun op e₁ e₂ ih₁ ih₂ hφ u => by
      have hc := hsem_nq (u, ⟨.rel op e₁ e₂, hφ⟩)
      simp only [Set.mem_union, mem_raEq, mem_raIff,
        mem_raRel, Term.eval, Int.cast_zero, Int.cast_one] at hc
      refine ⟨hc.1, ?_⟩
      rw [hc.2, ih₁ _ u, ih₂ _ u]
      simp
  have step_const : ∀ r, P_pr (.const r) := fun r he u => by
    have hc := hsem_pr (u, ⟨.const r, he⟩)
    simp only [mem_raEqRat, Term.eval] at hc
    simpa using hc
  have step_add : ∀ e₁ e₂, P_pr e₁ → P_pr e₂ → P_pr (.add e₁ e₂) :=
    fun e₁ e₂ ih₁ ih₂ he u => by
      have hc := hsem_pr (u, ⟨.add e₁ e₂, he⟩)
      simp only [mem_raEq, Term.eval] at hc
      rw [hc, ih₁ _ u, ih₂ _ u]; simp
  have step_sub : ∀ e₁ e₂, P_pr e₁ → P_pr e₂ → P_pr (.sub e₁ e₂) :=
    fun e₁ e₂ ih₁ ih₂ he u => by
      have hc := hsem_pr (u, ⟨.sub e₁ e₂, he⟩)
      simp only [mem_raEq, raSub_eval, Term.eval] at hc
      rw [hc, ih₁ _ u, ih₂ _ u]; simp
  have step_mul : ∀ e₁ e₂, P_pr e₁ → P_pr e₂ → P_pr (.mul e₁ e₂) :=
    fun e₁ e₂ ih₁ ih₂ he u => by
      have hc := hsem_pr (u, ⟨.mul e₁ e₂, he⟩)
      simp only [mem_raEq, Term.eval] at hc
      rw [hc, ih₁ _ u, ih₂ _ u]; simp
  have step_prob : ∀ ψ, P_pa ψ → P_pr (.prob ψ) := by
    intro ψ ih he u
    cases ψ with
    | next φ' =>
      classical
      have h' : φ' ∈ body.subNQs := mem_subNQs_of_prob_next he
      have hc := hsem_pr (u, ⟨.prob (.next φ'), he⟩)
      simp only [mem_raEq, raSumFintype_eval, Term.eval] at hc
      rw [hc, Finset.sum_comm]
      have hterm : ∀ u' : Fin n → Fin M.nStates × Fin m,
          ∑ αVec : Fin n → Fin M.nActs,
            (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x *
              x (vExp (.holds u' ⟨φ', h'⟩)) =
          D.prob (embedProdState u) (embedProdState u') *
            if D.satNQ (embedProdState u') φ'.toNQ then 1 else 0 := by
        intro u'
        rw [← Finset.sum_mul, hprob_sum u u']
        congr 1
        rcases ih _ u' with ⟨h01, hiff⟩
        by_cases hs : D.satNQ (embedProdState u') φ'.toNQ
        · rw [ite_eq_left hs]; exact hiff.2 hs
        · rw [ite_eq_right hs]
          rcases h01 with h0 | h1
          · exact h0
          · exact (hs (hiff.1 h1)).elim
      simp_rw [hterm]
      simp only [RatProbExpr.toProbExpr_prob, RatPathFormula.toPathFormula_next,
        DTMC.evalProbExpr_prob]
      have hset : {π : ℕ → ∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates |
          D.satPath π (.next φ'.toNQ)} =
          {π | D.satNQ (π 1) φ'.toNQ} := by ext π; simp
      rw [hset, DTMC.pathProb_next_fintype D (embedProdState u) (fun y => D.satNQ y φ'.toNQ),
        ← Fintype.sum_equiv (embedProdStateEquiv M m n)
          (fun u' => D.prob (embedProdState u) (embedProdState u') *
            if D.satNQ (embedProdState u') φ'.toNQ then 1 else 0)
          (fun y => if D.satNQ y φ'.toNQ then D.prob (embedProdState u) y else 0)]
      intro u'
      change D.prob (embedProdState u) (embedProdState u') *
        (if D.satNQ (embedProdState u') φ'.toNQ then 1 else 0) =
        if D.satNQ (embedProdState u') φ'.toNQ then D.prob (embedProdState u) (embedProdState u')
        else 0
      split_ifs <;> ring
    | «until» φ₁ φ₂ =>
      rcases ih with ⟨ih₁, ih₂⟩
      let eEquiv := embedProdStateEquiv M m n
      let pr : (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) → ℝ :=
        fun y => x (vExp (.prob (eEquiv.symm y) ⟨.prob (.until φ₁ φ₂), he⟩))
      let d : (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) → ℝ :=
        fun y => x (vExp (.dist (eEquiv.symm y) ⟨.prob (.until φ₁ φ₂), he⟩))
      have hsol : IsUntilSMTSolution D (fun y => D.satNQ y φ₁.toNQ)
          (fun y => D.satNQ y φ₂.toNQ) pr d := by
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro y hy2
          set u' := eEquiv.symm y
          have hyu : embedProdState u' = y := eEquiv.apply_symm_apply y
          have hc := hsem_pr (u', ⟨.prob (.until φ₁ φ₂), he⟩)
          simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raGe, mem_raImp, mem_raEq,
            Term.eval, Int.cast_zero, Int.cast_one] at hc
          exact hc.2.1 ((ih₂ _ u').2.2 (hyu.symm ▸ hy2))
        · intro y hy1 hy2
          set u' := eEquiv.symm y
          have hyu : embedProdState u' = y := eEquiv.apply_symm_apply y
          have hc := hsem_pr (u', ⟨.prob (.until φ₁ φ₂), he⟩)
          simp only [Formula.solutionSet, Set.mem_inter_iff, Set.mem_compl_iff, mem_raGe,
            mem_raImp, mem_raEq, Term.eval, Int.cast_zero, Int.cast_one] at hc
          exact hc.2.2.1 ⟨fun h => hy1 (hyu ▸ (ih₁ _ u').2.1 h),
            fun h => hy2 (hyu ▸ (ih₂ _ u').2.1 h)⟩
        · intro y hy1 hy2
          set u' := eEquiv.symm y
          have hyu : embedProdState u' = y := eEquiv.apply_symm_apply y
          have hc := hsem_pr (u', ⟨.prob (.until φ₁ φ₂), he⟩)
          simp only [Formula.solutionSet, Set.mem_inter_iff, Set.mem_compl_iff, mem_raGe,
            mem_raImp, mem_raEq, raSumFintype_eval, Term.eval, Int.cast_zero, Int.cast_one] at hc
          have hbell := (hc.2.2.2 ⟨(ih₁ _ u').2.2 (hyu.symm ▸ hy1),
            fun h => hy2 (hyu ▸ (ih₂ _ u').2.1 h)⟩).1
          rw [Finset.sum_comm] at hbell
          change x (vExp (.prob u' ⟨.prob (.until φ₁ φ₂), he⟩)) = _
          rw [hbell]
          rw [← Fintype.sum_equiv eEquiv
            (fun u'' => D.prob (embedProdState u') (embedProdState u'') * pr (embedProdState u''))
            (fun y' => D.prob y y' * pr y')
            (fun u'' => by rw [hyu]; rfl)]
          refine Finset.sum_congr rfl fun u'' _ => ?_
          rw [← Finset.sum_mul, hprob_sum u' u'']
          dsimp only [pr]
          rw [show eEquiv.symm (embedProdState u'') = u'' from eEquiv.symm_apply_apply u'']
          rfl
        · intro y hy1 hy2 hpos
          set u' := eEquiv.symm y
          have hyu : embedProdState u' = y := eEquiv.apply_symm_apply y
          have hc := hsem_pr (u', ⟨.prob (.until φ₁ φ₂), he⟩)
          simp only [Formula.solutionSet, Set.mem_inter_iff, Set.mem_compl_iff, mem_raGe,
            mem_raImp, mem_raEq, mem_raGt, mem_raOrFintype, Set.mem_union, mem_raLt,
            Term.eval, Int.cast_zero, Int.cast_one] at hc
          have hr := (hc.2.2.2 ⟨(ih₁ _ u').2.2 (hyu.symm ▸ hy1),
            fun h => hy2 (hyu ▸ (ih₂ _ u').2.1 h)⟩).2 hpos
          rcases hr with ⟨αVec, u'', hstepPos, hstep⟩
          refine ⟨embedProdState u'', ?_, ?_⟩
          · rw [← hyu]
            exact (hprob_pos_iff u' u'').1 ⟨αVec, hstepPos⟩
          · rcases hstep with h2' | hlt'
            · exact Or.inl ((ih₂ _ u'').2.1 h2')
            · right
              dsimp only [d]
              rw [show eEquiv.symm (embedProdState u'') = u'' from eEquiv.symm_apply_apply u'']
              exact hlt'
        · intro y
          set u' := eEquiv.symm y
          have hc := hsem_pr (u', ⟨.prob (.until φ₁ φ₂), he⟩)
          simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raGe, Term.eval,
            Int.cast_zero] at hc
          exact hc.1
      have heq := isUntilSMTSolution_eq_pathProb D _ _ hsol (embedProdState u)
      have hpr_u : pr (embedProdState u) = x (vExp (.prob u ⟨.prob (.until φ₁ φ₂), he⟩)) := by
        dsimp only [pr]
        exact congrArg (fun z => x (vExp (.prob z ⟨.prob (.until φ₁ φ₂), he⟩)))
          (eEquiv.symm_apply_apply u)
      rw [← hpr_u, heq]
      simp only [RatProbExpr.toProbExpr_prob, RatPathFormula.toPathFormula_until,
        DTMC.evalProbExpr_prob, DTMC.satPath_until_eq_untilEvent]
  exact ⟨fun φ => @RatNQFormula.recOn ℕ n P_nq P_pr P_pa φ
      step_tt step_atom step_and step_not step_rel step_prob step_const step_add step_sub step_mul
      (fun _ ih => ih) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩),
    fun e => @RatProbExpr.recOn ℕ n P_nq P_pr P_pa e
      step_tt step_atom step_and step_not step_rel step_prob step_const step_add step_sub step_mul
      (fun _ ih => ih) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)⟩

/-- Canonical satisfying assignment for `ExpVar M m body` given valid scheduler tables `tbls`
and `m`-bounded counting stutter-schedulers `cs`. -/
@[expose]
noncomputable def canonicalExpVal (M : RatMDP) {m : ℕ} (hm : 0 < m) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (tbls : Fin k → Fin M.nStates → Fin M.nActs → ℝ)
    (htbls : ∀ r, IsValidSchedTable M (tbls r))
    (cs : Fin n → CountingStutterScheduler M.toMDP m hm) : ExpVar M m body → ℝ := by
  classical
  let σs : Fin k → Scheduler.{0} M.toMDP :=
    fun r => mkUniformMemoryless M (tbls r) (htbls r)
  let D : DTMC (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) ((_ : Fin n) × ℕ) :=
    M.toMDP.inducedProductDTMC (fun i => σs (schedIdx i))
      (fun i => (cs i).toStutterScheduler)
  intro v
  match v with
  | .stut i s α => exact ((cs i).dur s α : ℝ)
  | .go i sj α sj' =>
    exact if (sj.2.1 < ((cs i).dur sj.1 α).1 ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
        (((cs i).dur sj.1 α).1 ≤ sj.2.1 ∧ sj'.2.1 = 0 ∧ 0 < M.trans sj.1 α sj'.1)
      then 1 else 0
  | .tr i sj α sj' =>
    exact if fsucc M m sj α sj' then
      (if sj'.2.1 = sj.2.1 + 1 then 1 else if sj'.2.1 = 0 then (M.trans sj.1 α sj'.1 : ℝ) else 0)
    else 0
  | .holds u φ => exact if D.satNQ (embedProdState u) φ.1.toNQ then 1 else 0
  | .prob u e => exact D.evalProbExpr (embedProdState u) e.1.toProbExpr
  | .dist u e =>
    exact match e.1 with
      | .prob (.until φ₁ φ₂) =>
        (exists_rank_untilSMTSolution D (fun y => D.satNQ y φ₁.toNQ)
          (fun y => D.satNQ y φ₂.toNQ)).choose (embedProdState u)
      | _ => 0

theorem canonicalExpVal_holds_eq_one_iff (M : RatMDP) {m k n : ℕ} (hm : 0 < m)
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (tbls : Fin k → Fin M.nStates → Fin M.nActs → ℝ)
    (htbls : ∀ r, IsValidSchedTable M (tbls r))
    (cs : Fin n → CountingStutterScheduler M.toMDP m hm)
    (u : Fin n → Fin M.nStates × Fin m) (φ : { φ // φ ∈ body.subNQs }) :
    canonicalExpVal M hm schedIdx body tbls htbls cs (.holds u φ) = 1 ↔
      (M.toMDP.inducedProductDTMC
        (fun i => mkUniformMemoryless M (tbls (schedIdx i)) (htbls (schedIdx i)))
        (fun i => (cs i).toStutterScheduler)).satNQ (embedProdState u) φ.1.toNQ := by
  dsimp only [canonicalExpVal]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => by norm_num at h0, fun hs => (h hs).elim⟩

/-- **Master Completeness Theorem for Algorithms 2–4**: any real assignment `x` extending valid
scheduler tables `tbls` and `canonicalExpVal M hm schedIdx body tbls htbls cs` satisfies both
`phiStutBlock` and `phiSemBlock`, with `holds = 1 ↔ D.satNQ`. -/
theorem phiExpBlock_complete (M : RatMDP) {m : ℕ} (hm : 0 < m) {k n : ℕ}
    (schedIdx : Fin n → Fin k) (body : RatNQFormula ℕ n)
    (vSched : Fin k → Fin M.nStates → Fin M.nActs → Fin N)
    (vExp : ExpVar M m body → Fin N) (x : Fin N → ℝ)
    (tbls : Fin k → Fin M.nStates → Fin M.nActs → ℝ)
    (htbls : ∀ r, IsValidSchedTable M (tbls r))
    (cs : Fin n → CountingStutterScheduler M.toMDP m hm)
    (hxSched : ∀ r s α, x (vSched r s α) = tbls r s α)
    (hxExp : ∀ v, x (vExp v) = canonicalExpVal M hm schedIdx body tbls htbls cs v) :
    x ∈ (phiStutBlock M m body vExp).solutionSet ∧
    x ∈ (phiSemBlock M m schedIdx body vSched vExp).solutionSet := by
  let σs : Fin k → Scheduler.{0} M.toMDP :=
    fun r => mkUniformMemoryless M (tbls r) (htbls r)
  let D : DTMC (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) ((_ : Fin n) × ℕ) :=
    M.toMDP.inducedProductDTMC (fun i => σs (schedIdx i))
      (fun i => (cs i).toStutterScheduler)
  have hsched_x : ∀ r : Fin k, IsValidSchedTable M (fun s α => x (vSched r s α)) := fun r => by
    have hfun : (fun s α => x (vSched r s α)) = tbls r :=
      funext fun s => funext fun α => hxSched r s α
    rw [hfun]; exact htbls r
  have hgo_val : ∀ i sj α sj',
      x (vExp (.go i sj α sj')) =
        if (sj.2.1 < ((cs i).dur sj.1 α).1 ∧ sj'.1 = sj.1 ∧ sj'.2.1 = sj.2.1 + 1) ∨
            (((cs i).dur sj.1 α).1 ≤ sj.2.1 ∧ sj'.2.1 = 0 ∧ 0 < M.trans sj.1 α sj'.1)
        then 1 else 0 := fun i sj α sj' => by
    rw [hxExp]; rfl
  have htr_val : ∀ i sj α sj', fsucc M m sj α sj' →
      x (vExp (.tr i sj α sj')) =
        if sj'.2.1 = sj.2.1 + 1 then 1 else if sj'.2.1 = 0 then (M.trans sj.1 α sj'.1 : ℝ)
        else 0 := fun i sj α sj' hf => by
    rw [hxExp]; simp [canonicalExpVal, hf]
  have htr_nonneg : ∀ i sj α sj', 0 ≤ x (vExp (.tr i sj α sj')) := fun i sj α sj' => by
    rw [hxExp]; dsimp only [canonicalExpVal]
    split_ifs
    · norm_num
    · exact Rat.cast_nonneg.2 (M.trans_nonneg _ _ _)
    · norm_num
    · norm_num
  have hprob_pair := stepWeight_sum_and_pos_iff M hm schedIdx body vSched vExp x hsched_x cs
    hgo_val htr_val htr_nonneg
  dsimp only at hprob_pair
  have hD_eq : (M.toMDP.inducedProductDTMC
      (fun i => mkUniformMemoryless M (fun s α => x (vSched (schedIdx i) s α))
        (hsched_x (schedIdx i)))
      (fun i => (cs i).toStutterScheduler) :
        DTMC (∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates) ((_ : Fin n) × ℕ)) = D := by
    congr 1; funext i
    exact mkUniformMemoryless_congr M _ _ fun s α => hxSched (schedIdx i) s α
  rw [hD_eq] at hprob_pair
  rcases hprob_pair with ⟨hprob_sum, hprob_pos_iff⟩
  have hholds_iff : ∀ u (φ : { f // f ∈ body.subNQs }),
      x (vExp (.holds u φ)) = 1 ↔ D.satNQ (embedProdState u) φ.1.toNQ := fun u φ => by
    rw [hxExp]; dsimp only [canonicalExpVal, D, σs]
    split_ifs with hs
    · exact ⟨fun _ => hs, fun _ => rfl⟩
    · exact ⟨fun h => by norm_num at h, fun h => (hs h).elim⟩
  have hprob_eq : ∀ u (e : { e // e ∈ body.subProbs }),
      x (vExp (.prob u e)) = D.evalProbExpr (embedProdState u) e.1.toProbExpr := fun u e => by
    rw [hxExp]; rfl
  constructor
  · unfold phiStutBlock
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype, mem_raOrFintype,
      mem_raEq, Term.eval, Int.cast_natCast]
    refine ⟨fun ⟨i, s, α⟩ => ⟨(cs i).dur s α, by rw [hxExp]; rfl⟩,
      fun ⟨i, ⟨s, j⟩, α, ⟨s', j'⟩⟩ => ?_⟩
    dsimp only
    by_cases hf : fsucc M m (s, j) α (s', j')
    · rw [ite_eq_left hf]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Formula.solutionSet, Set.mem_union, mem_raEq, Term.eval, Int.cast_zero,
          Int.cast_one, hgo_val]
        split_ifs <;> simp
      · simp only [mem_raIff, mem_raEq, Term.eval, Int.cast_one, hgo_val, Formula.solutionSet,
          Set.mem_union]
        have h1 : (if (j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
            (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s')
            then (1 : ℝ) else 0) = 1 ↔
            (j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
            (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s') := by
          split_ifs with hc
          · exact ⟨fun _ => hc, fun _ => rfl⟩
          · exact ⟨fun h => by norm_num at h, fun h => (hc h).elim⟩
        rw [h1]
        constructor
        · rintro (⟨hlt, hs', hj'⟩ | ⟨hge, hj0, hpos⟩)
          · left
            rw [ite_eq_left ⟨hs', hj'⟩, mem_raLt]
            simp only [Term.eval, Int.cast_natCast, hxExp, canonicalExpVal]
            exact Nat.cast_lt.2 hlt
          · right
            rw [ite_eq_left ⟨hj0, hpos⟩, mem_raGe]
            simp only [Term.eval, Int.cast_natCast, hxExp, canonicalExpVal]
            exact Nat.cast_le.2 hge
        · rintro (hl | hr)
          · by_cases hc : s' = s ∧ j'.1 = j.1 + 1
            · rw [ite_eq_left hc, mem_raLt] at hl
              simp only [Term.eval, Int.cast_natCast, hxExp, canonicalExpVal] at hl
              exact Or.inl ⟨Nat.cast_lt.1 hl, hc.1, hc.2⟩
            · rw [ite_eq_right hc] at hl; exact hl.elim
          · by_cases hc : j'.1 = 0 ∧ 0 < M.trans s α s'
            · rw [ite_eq_left hc, mem_raGe] at hr
              simp only [Term.eval, Int.cast_natCast, hxExp, canonicalExpVal] at hr
              exact Or.inr ⟨Nat.cast_le.1 hr, hc.1, hc.2⟩
            · rw [ite_eq_right hc] at hr; exact hr.elim
      · have htr := htr_val i (s, j) α (s', j') hf
        split_ifs at htr ⊢
        · simp [Term.eval, htr]
        · rw [mem_raEqRat]; simpa [Term.eval] using htr
        · simp [Term.eval, htr]
    · rw [ite_eq_right hf]
      have hnc : ¬ ((j.1 < ((cs i).dur s α).1 ∧ s' = s ∧ j'.1 = j.1 + 1) ∨
          (((cs i).dur s α).1 ≤ j.1 ∧ j'.1 = 0 ∧ 0 < M.trans s α s')) := by
        rintro (⟨hlt, hs', hj'⟩ | ⟨_, hj0, hpos⟩)
        · exact hf (Or.inl ⟨lt_of_le_of_lt hlt ((cs i).dur s α).2, hs', hj'⟩)
        · exact hf (Or.inr ⟨hpos, hj0⟩)
      simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raEq, Term.eval, Int.cast_zero,
        hgo_val, ite_eq_right hnc]
      exact ⟨trivial, by rw [hxExp]; simp [canonicalExpVal, hf]⟩
  · unfold phiSemBlock
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_raAndFintype]
    constructor
    · rintro ⟨u, ⟨φ, hφ⟩⟩
      dsimp only
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_union, mem_raEq, Term.eval, Int.cast_zero,
          Int.cast_one, hxExp, canonicalExpVal]
        split_ifs <;> simp
      · cases φ with
        | tt =>
          simp only [mem_raEq, Term.eval, Int.cast_one, hholds_iff, RatNQFormula.toNQ_tt,
            DTMC.satNQ_tt]
        | atom a i =>
          dsimp only
          have hlab : ⟨i, a⟩ ∈ D.label (embedProdState u) ↔ a ∈ M.labels (u i).1 :=
            (MDP.inducedProductDTMC_label_iff M.toMDP (fun j => σs (schedIdx j))
              (fun j => (cs j).toStutterScheduler) (embedProdState u) i a).trans
              (by simp [embedProdState, RatMDP.toMDP_label])
          by_cases ha : a ∈ M.labels (u i).1
          · rw [ite_eq_left ha]
            simp only [mem_raEq, Term.eval, Int.cast_one, hholds_iff, RatNQFormula.toNQ_atom,
              DTMC.satNQ_atom, hlab]
            exact ha
          · rw [ite_eq_right ha]
            simp only [mem_raEq, Term.eval, Int.cast_zero, hxExp, canonicalExpVal]
            have hns : ¬ D.satNQ (embedProdState u) (NQFormula.atom a i) := by
              rw [DTMC.satNQ_atom, hlab]; exact ha
            rw [RatNQFormula.toNQ_atom]
            exact ite_eq_right hns
        | and φ₁ φ₂ =>
          simp only [mem_raIff, Formula.solutionSet, Set.mem_inter_iff, mem_raEq, Term.eval,
            Int.cast_one, hholds_iff, RatNQFormula.toNQ_and, DTMC.satNQ_and]
        | not φ' =>
          simp only [mem_raIff, Formula.solutionSet, Set.mem_compl_iff, mem_raEq, Term.eval,
            Int.cast_one, hholds_iff, RatNQFormula.toNQ_not, DTMC.satNQ_not]
        | rel op e₁ e₂ =>
          simp only [mem_raIff, mem_raEq, mem_raRel, Term.eval, Int.cast_one, hholds_iff,
            hprob_eq, RatNQFormula.toNQ_rel, DTMC.satNQ_rel]
    · rintro ⟨u, ⟨e, he⟩⟩
      dsimp only
      cases e with
      | const r =>
        simp only [mem_raEqRat, Term.eval, hprob_eq, RatProbExpr.toProbExpr_const,
          DTMC.evalProbExpr_const]
      | add e₁ e₂ =>
        simp only [mem_raEq, Term.eval, hprob_eq, RatProbExpr.toProbExpr_add, DTMC.evalProbExpr_add]
      | sub e₁ e₂ =>
        simp only [mem_raEq, raSub_eval, Term.eval, hprob_eq, RatProbExpr.toProbExpr_sub,
          DTMC.evalProbExpr_sub]
      | mul e₁ e₂ =>
        simp only [mem_raEq, Term.eval, hprob_eq, RatProbExpr.toProbExpr_mul, DTMC.evalProbExpr_mul]
      | prob ψ =>
        cases ψ with
        | next φ' =>
          classical
          have h' : φ' ∈ body.subNQs := mem_subNQs_of_prob_next he
          simp only [mem_raEq, raSumFintype_eval, Term.eval, hprob_eq, RatProbExpr.toProbExpr_prob,
            RatPathFormula.toPathFormula_next, DTMC.evalProbExpr_prob]
          rw [Finset.sum_comm]
          have hterm : ∀ u' : Fin n → Fin M.nStates × Fin m,
              ∑ αVec : Fin n → Fin M.nActs,
                (stepWeightTerm M m schedIdx body vSched vExp u αVec u').eval x *
                  x (vExp (.holds u' ⟨φ', h'⟩)) =
              if D.satNQ (embedProdState u') φ'.toNQ then
                D.prob (embedProdState u) (embedProdState u') else 0 := by
            intro u'
            rw [← Finset.sum_mul, hprob_sum u u', hxExp]
            dsimp only [canonicalExpVal, D, σs]
            split_ifs
            · exact mul_one _
            · exact mul_zero _
          simp_rw [hterm]
          have hset : {π : ℕ → ∀ _ : Fin n, PUnit.{1} × Fin m × Fin M.nStates |
              D.satPath π (.next φ'.toNQ)} = {π | D.satNQ (π 1) φ'.toNQ} := by ext π; simp
          rw [hset, DTMC.pathProb_next_fintype D (embedProdState u) (fun y => D.satNQ y φ'.toNQ),
            ← Fintype.sum_equiv (embedProdStateEquiv M m n)
              (fun u' => if D.satNQ (embedProdState u') φ'.toNQ then
                D.prob (embedProdState u) (embedProdState u') else 0)
              (fun y => if D.satNQ y φ'.toNQ then D.prob (embedProdState u) y else 0)
              (fun _ => rfl)]
        | «until» φ₁ φ₂ =>
          have hsol := (exists_rank_untilSMTSolution D (fun y => D.satNQ y φ₁.toNQ)
            (fun y => D.satNQ y φ₂.toNQ)).choose_spec
          have hu_eq : ∀ u', x (vExp (.prob u' ⟨.prob (.until φ₁ φ₂), he⟩)) =
              D.pathProb (embedProdState u')
                (DTMC.untilEvent (fun y => D.satNQ y φ₁.toNQ) (fun y => D.satNQ y φ₂.toNQ)) := by
            intro u'
            rw [hprob_eq]
            simp only [RatProbExpr.toProbExpr_prob, RatPathFormula.toPathFormula_until,
              DTMC.evalProbExpr_prob, DTMC.satPath_until_eq_untilEvent]
          simp only [Formula.solutionSet, Set.mem_inter_iff, Set.mem_compl_iff, mem_raGe,
            mem_raImp, mem_raEq, mem_raGt, mem_raOrFintype, Set.mem_union, mem_raLt,
            raSumFintype_eval, Term.eval, Int.cast_zero, Int.cast_one, hholds_iff, hu_eq]
          refine ⟨hsol.nonneg _, fun h2 => hsol.pos _ h2, fun ⟨h1, h2⟩ => hsol.neg _ h1 h2,
            fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
          · rw [Finset.sum_comm, hsol.bellman _ h1 h2,
              ← Fintype.sum_equiv (embedProdStateEquiv M m n)
                (fun u' => D.prob (embedProdState u) (embedProdState u') *
                  D.pathProb (embedProdState u')
                    (DTMC.untilEvent (fun y => D.satNQ y φ₁.toNQ) (fun y => D.satNQ y φ₂.toNQ)))
                (fun y => D.prob (embedProdState u) y *
                  D.pathProb y
                    (DTMC.untilEvent (fun y => D.satNQ y φ₁.toNQ) (fun y => D.satNQ y φ₂.toNQ)))
                (fun _ => rfl)]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [← Finset.sum_mul, hprob_sum u u']
            rfl
          · intro hpos
            obtain ⟨y', hpy', hstep⟩ := hsol.rank _ h1 h2 hpos
            let u' := (embedProdStateEquiv M m n).symm y'
            have hu' : embedProdState u' = y' := (embedProdStateEquiv M m n).apply_symm_apply y'
            rw [← hu'] at hpy' hstep
            obtain ⟨αVec, hαpos⟩ := (hprob_pos_iff u u').2 hpy'
            refine ⟨αVec, u', hαpos, ?_⟩
            rcases hstep with h2' | hlt'
            · exact Or.inl h2'
            · right
              rw [hxExp, hxExp]
              simpa [canonicalExpVal] using hlt'

end MasterSoundComplete

/-! ### Algorithm 1 (Repaired Uniform Encoding), ETR Membership, and Variable-Count Bound -/

/-- Variable type of Algorithm 1 (`main.tex:1125-1167`): one shared scheduler table
`Fin M.nStates × Fin M.nActs` and one experiment block `ExpVar M m q.body`. -/
abbrev Alg1Var (M : RatMDP) (m : ℕ) (q : RestrictedQuery ℕ) : Type :=
  (Fin M.nStates × Fin M.nActs) ⊕ ExpVar M m q.body

/-- Repaired Algorithm 1 real-arithmetic formula (`main.tex:1136-1166`, incorporating the
`0 ≤ pr` repair of Finding 2 on unbounded Until). -/
noncomputable def alg1RepairedFormula (M : RatMDP) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery ℕ) : Formula (Fintype.card (Alg1Var M m q)) :=
  let e := Fintype.equivFin (Alg1Var M m q)
  let vSched : Fin 1 → Fin M.nStates → Fin M.nActs → Fin (Fintype.card (Alg1Var M m q)) :=
    fun _ s α => e (.inl (s, α))
  let vExp : ExpVar M m q.body → Fin (Fintype.card (Alg1Var M m q)) :=
    fun v => e (.inr v)
  .and (phiSingleSched M (vSched 0))
    (.and (phiStutBlock M m q.body vExp)
      (.and (phiSemBlock M m (fun _ => (0 : Fin 1)) q.body vSched vExp)
        (evalStateQuantsFormula q.stateQuants fun sVec =>
          raEq (.var (vExp (.holds (fun i => (sVec (q.bindState i), ⟨0, hm⟩))
            ⟨q.body, q.body.mem_subNQs_self⟩))) (.const 1))))

/-- **Soundness and completeness of repaired uniform Algorithm 1**: `alg1RepairedFormula` is
satisfiable over `ℝ` if and only if `M.toMDP.SatisfiesUniformRestricted m hm q`. -/
theorem alg1_repaired_sound_complete_uniform (M : RatMDP) (m : ℕ) (hm : 0 < m)
    (q : RestrictedQuery ℕ) :
    (alg1RepairedFormula M m hm q).solutionSet.Nonempty ↔
      M.toMDP.SatisfiesUniformRestricted m hm q := by
  let e := Fintype.equivFin (Alg1Var M m q)
  let vSched : Fin 1 → Fin M.nStates → Fin M.nActs → Fin (Fintype.card (Alg1Var M m q)) :=
    fun _ s α => e (.inl (s, α))
  let vExp : ExpVar M m q.body → Fin (Fintype.card (Alg1Var M m q)) :=
    fun v => e (.inr v)
  constructor
  · rintro ⟨x, hx⟩
    unfold alg1RepairedFormula at hx
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_phiSingleSched,
      mem_evalStateQuantsFormula, mem_raEq, Term.eval, Int.cast_one] at hx
    rcases hx with ⟨hsched, hstut, hsem, htru⟩
    have hsched1 : ∀ r : Fin 1, IsValidSchedTable M (fun s α => x (vSched r s α)) := fun r => by
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr; exact hsched
    obtain ⟨cs, _, hnq, _⟩ :=
      phiExpBlock_sound M hm (fun _ => (0 : Fin 1)) q.body vSched vExp x hsched1 hstut hsem
    refine ⟨mkUniformMemoryless M (fun s α => x (vSched 0 s α)) hsched,
      mkUniformMemoryless_isActionSetUniform M _ hsched, cs, ?_⟩
    refine (evalStateQuants_congr q.stateQuants fun sVec => ?_).1 htru
    exact (hnq q.body q.body.mem_subNQs_self (fun i => (sVec (q.bindState i), ⟨0, hm⟩))).2
  · rintro ⟨σ, hu, cs, hsat⟩
    let tbl : Fin M.nStates → Fin M.nActs → ℝ := fun s α => σ.act (Classical.arbitrary σ.Mode) s α
    have htbl : IsValidSchedTable M tbl := isValidSchedTable_of_isActionSetUniform M σ hu
    let tbls : Fin 1 → Fin M.nStates → Fin M.nActs → ℝ := fun _ => tbl
    have htbls : ∀ r, IsValidSchedTable M (tbls r) := fun _ => htbl
    let σ' : Scheduler.{0} M.toMDP := mkUniformMemoryless M tbl htbl
    let x : Fin (Fintype.card (Alg1Var M m q)) → ℝ := fun k =>
      match e.symm k with
      | .inl (s, α) => tbl s α
      | .inr v => canonicalExpVal M hm (fun _ => (0 : Fin 1)) q.body tbls htbls cs v
    have hxSched : ∀ r s α, x (vSched r s α) = tbls r s α := fun _ s α => by
      simp [x, vSched, tbls]
    have hxExp : ∀ v, x (vExp v) =
        canonicalExpVal M hm (fun _ => (0 : Fin 1)) q.body tbls htbls cs v := fun v => by
      simp [x, vExp]
    have hblock := phiExpBlock_complete M hm (fun _ => (0 : Fin 1)) q.body vSched vExp x
      tbls htbls cs hxSched hxExp
    refine ⟨x, ?_⟩
    unfold alg1RepairedFormula
    simp only [Formula.solutionSet, Set.mem_inter_iff, mem_phiSingleSched,
      mem_evalStateQuantsFormula, mem_raEq, Term.eval, Int.cast_one]
    refine ⟨?_, hblock.1, hblock.2, ?_⟩
    · have hfun : (fun s α => x (vSched 0 s α)) = tbl :=
        funext fun s => funext fun α => hxSched 0 s α
      rw [hfun]; exact htbl
    · refine (evalStateQuants_congr q.stateQuants fun sVec => ?_).1 hsat
      rw [hxExp]
      dsimp only [canonicalExpVal]
      have hml_σ : σ.IsMemoryless := ((Scheduler.isActionSetUniform_iff σ).1 hu).1
      have hbisim := inducedProductDTMC_satNQ_of_isMemoryless M.toMDP
        (fun _ : Fin q.n => σ) (fun _ => hml_σ)
        (fun _ : Fin q.n => σ') (fun _ => Scheduler.mkMemoryless_isMemoryless _ _ _ _ _)
        (fun _ q1 _ s α => by
          have _ : Subsingleton σ.Mode := (Scheduler.isMemoryless_iff σ).1 hml_σ
          change σ.act q1 s α = σ.act (Classical.arbitrary σ.Mode) s α
          rw [Subsingleton.elim q1 (Classical.arbitrary σ.Mode)])
        (fun i => (cs i).toStutterScheduler) q.body.toNQ
        (fun i => (σ.init (sVec (q.bindState i)),
          (cs i).toStutterScheduler.init (sVec (q.bindState i)), sVec (q.bindState i)))
        (embedProdState (fun i => (sVec (q.bindState i), ⟨0, hm⟩)))
        (fun _ => rfl)
      rw [hbisim]
      dsimp only [σ', tbls]
      split_ifs with h
      · exact ⟨fun _ => rfl, fun _ => h⟩
      · exact ⟨fun hs => (h hs).elim, fun h0 => by norm_num at h0⟩

/-- **ETR Membership of Repaired Uniform Algorithm 1**: encoding `alg1RepairedFormula` into
`Cslib.Complexity.ETR` decides `M.toMDP.SatisfiesUniformRestricted m hm q`. -/
theorem alg1_repaired_mem_ETR (M : RatMDP) (m : ℕ) (hm : 0 < m) (q : RestrictedQuery ℕ) :
    encFormula _ (alg1RepairedFormula M m hm q) ∈ ETR ↔
      M.toMDP.SatisfiesUniformRestricted m hm q := by
  rw [encFormula_mem_ETR, alg1_repaired_sound_complete_uniform]

/-- **Exact Variable-Count Bound (`main.tex:1310`)**: the number of real variables in Algorithm 1
is bounded polynomially in `M.nStates`, `M.nActs`, `m`, and `q.body.size`, and exponentially only
in the number `q.n` of stutter quantifiers. -/
theorem alg1_var_count_bound (M : RatMDP) (m : ℕ) (q : RestrictedQuery ℕ) :
    Fintype.card (Alg1Var M m q) ≤
      M.nStates * M.nActs +
      q.n * M.nStates * M.nActs +
      2 * q.n * (M.nStates * m) ^ 2 * M.nActs +
      (M.nStates * m) ^ q.n * (2 * q.body.size) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_expVar]
  have hsz := subNQs_card_add_subProbs_card_le_size q.body
  have hsub : q.body.subNQs.card + 2 * q.body.subProbs.card ≤ 2 * q.body.size := by omega
  have hmul : (M.nStates * m) ^ q.n * (q.body.subNQs.card + 2 * q.body.subProbs.card) ≤
      (M.nStates * m) ^ q.n * (2 * q.body.size) :=
    Nat.mul_le_mul_left _ hsub
  omega

end Papers.arxiv_2307_05282

end
