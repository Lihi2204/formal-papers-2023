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

public import Papers.arxiv_2309_12031.SingleMachine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Static-DFS Algorithm 3 (`main.tex:455–467`)

Formalization of a 4-job positive-integer DAG instance demonstrating that the literal static-DFS
precomputation stated in Algorithm 3 (`arXiv:2309.12031`, Section 5, lines 455–460), which computes
subtree weights `W(j)` once before the `while` loop, is not a `2`-approximation on non-out-forest
precedence graphs:

* `IsSpanningForest`, `ForestDesc`, `staticSubtreeWeight`, `IsStaticDfsStep`, `IsStaticDfsRun`:
  faithful specification of the literal static-DFS Algorithm 3 execution.
* `alg3CounterexampleInstance`: 4-job strictly positive integer DAG (`p = (100, 100, 1, 1000)`,
  `w = (1, 1, 10000, 100)`, arcs `0 → 2` and `1 → 2`).
* `alg3Counterexample_feasible_witness`: non-vacuity witness showing all weights and processing
  times are strictly positive and `(0, 1, 2, 3)` achieves objective `2,130,400`.
* `staticDfsAlg3_not_two_approx`: for every spanning/DFS forest and every resulting static-DFS
  execution, the list-schedule objective is at least `12,112,300 > 2 * 2,130,400` (ratio `> 5.68`).
  See `Papers/arxiv_2309_12031/ClairvoyantSingle.lean` for the sharp `O(n²)` dynamic-forest repair.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset

section StaticDfsCounterexample

/-- A spanning forest of `(Fin n, I.prec)` represented by a parent pointer
`par : Fin n → Option (Fin n)` whose edges lie in `I.prec`. Every initial DFS forest is such a
spanning forest. -/
def IsSpanningForest {n : ℕ} (I : SchedulingInstance (Fin n))
    (par : Fin n → Option (Fin n)) : Prop :=
  ∀ v u, par v = some u → I.prec u v

/-- Reachability along the parent pointers of a spanning forest `par`: `r` is an ancestor of `v`. -/
def ForestDesc {n : ℕ} (par : Fin n → Option (Fin n)) (r v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => par b = some a) r v

/-- Subtree weight `W(j)` of node `j` in a static spanning forest `par` (`main.tex:455`). -/
noncomputable def staticSubtreeWeight {n : ℕ} (I : SchedulingInstance (Fin n))
    (par : Fin n → Option (Fin n)) (j : Fin n) : ℝ := by
  classical exact I.subsetWeight (Finset.univ.filter fun v => ForestDesc par j v)

/-- One iteration of the literal static-DFS `while` loop (`main.tex:457–467`): selects an available
job `j ∈ F(U)` minimizing `(p_i - Y_i) / (W_sub(i) / W)` (requiring `W_sub(i) > 0`), updates `Y`,
`t`, `U`, `W`, and records `C'_j = t`. -/
def IsStaticDfsStep {n : ℕ} (I : SchedulingInstance (Fin n)) (W_sub : Fin n → ℝ)
    (U : Finset (Fin n)) (W : ℝ) (Y : Fin n → ℝ)
    (j : Fin n) (Δ : ℝ) : Prop :=
  j ∈ I.available U ∧ 0 < W ∧ 0 < W_sub j ∧
  Δ = (I.p j - Y j) / (W_sub j / W) ∧
  ∀ i ∈ I.available U, 0 < W_sub i → Δ ≤ (I.p i - Y i) / (W_sub i / W)

/-- Complete trace of the literal static-DFS Algorithm 3 (`main.tex:450–470`) producing a job
completion order `ord : Fin n ≃ Fin n`. -/
def IsStaticDfsRun {n : ℕ} (I : SchedulingInstance (Fin n)) (par : Fin n → Option (Fin n))
    (ord : Fin n ≃ Fin n) : Prop :=
  IsSpanningForest I par ∧
  ∃ (U : Fin (n + 1) → Finset (Fin n)) (t W : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → Fin n → ℝ),
    U 0 = Finset.univ ∧ t 0 = 0 ∧ W 0 = I.subsetWeight Finset.univ ∧ (∀ i, Y 0 i = 0) ∧
    ∀ k : Fin n,
      let Uk := U k.castSucc
      let Wsub := staticSubtreeWeight I par
      let j := ord k
      ∃ Δ : ℝ,
        IsStaticDfsStep I Wsub Uk (W k.castSucc) (Y k.castSucc) j Δ ∧
        U k.succ = Uk.erase j ∧
        t k.succ = t k.castSucc + Δ ∧
        W k.succ = W k.castSucc - I.w j ∧
        Y k.succ = fun i =>
          if i ∈ I.available Uk then Y k.castSucc i + (Wsub i / W k.castSucc) * Δ
          else Y k.castSucc i

/-- Four-job positive-integer DAG instance (`p = (100, 100, 1, 1000)`, `w = (1, 1, 10000, 100)`,
precedences `0 → 2` and `1 → 2`) witnessing that literal static-DFS Algorithm 3 (`main.tex:455–460`)
is not a `2`-approximation. -/
def alg3CounterexampleInstance : SchedulingInstance (Fin 4) where
  p := ![100, 100, 1, 1000]
  w := ![1, 1, 10000, 100]
  prec i j := (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)
  p_nonneg j := by fin_cases j <;> norm_num
  w_nonneg j := by fin_cases j <;> norm_num
  acyclic j h := by
    have hlt : ∀ {a b : Fin 4},
        Relation.TransGen (fun i j : Fin 4 => (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) a b →
          a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | @tail c d _ h2 ih =>
        have hcd : c.val < d.val := by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        exact Nat.lt_trans ih hcd
    exact Nat.lt_irrefl j.val (hlt h)

/-- Non-vacuity witness: `alg3CounterexampleInstance` has strictly positive weights and processing
times, and admits the feasible non-preemptive schedule `(0, 1, 2, 3)` with objective `2,130,400`. -/
theorem alg3Counterexample_feasible_witness :
    (∀ j : Fin 4, 0 < alg3CounterexampleInstance.p j ∧ 0 < alg3CounterexampleInstance.w j) ∧
    ∃ S : SingleMachineSchedule alg3CounterexampleInstance, S.objective = 2130400 := by
  have hpos : ∀ j : Fin 4,
      0 < alg3CounterexampleInstance.p j ∧ 0 < alg3CounterexampleInstance.w j := by
    intro j; fin_cases j <;> norm_num [alg3CounterexampleInstance]
  refine ⟨hpos, ?_⟩
  let e4 : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv
  have htopo : alg3CounterexampleInstance.IsTopoOrder e4 := by
    rw [SchedulingInstance.isTopoOrder_iff]
    intro u v huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨alg3CounterexampleInstance.topoOrderToSchedule zero_lt_one e4 htopo, ?_⟩
  rw [FeasibleSchedule.objective_eq_sum, SchedulingInstance.topoOrderToSchedule_completion]
  have hcomp : ∀ j : Fin 4,
      alg3CounterexampleInstance.topoCompletion 1 e4 j =
        ∑ a : Fin 4 with a ≤ j, alg3CounterexampleInstance.p a := by
    intro j
    rw [SchedulingInstance.topoCompletion_eq_div, div_one]
    refine Finset.sum_bij (fun a _ => e4 a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact Fin.le_iff_val_le_val.mpr (by simpa [e4] using Fin.le_iff_val_le_val.mp ha)
    · intro a₁ _ a₂ _ h; exact e4.injective h
    · intro b hb
      refine ⟨e4.symm b, ?_, e4.apply_symm_apply b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (Fin.castOrderIso (Fintype.card_fin 4)).symm.le_iff_le.mpr hb
    · intro a _; rfl
  simp_rw [hcomp]
  simp only [Fin.sum_univ_four, Finset.sum_filter, alg3CounterexampleInstance]
  norm_num

/-- **Counterexample to literal static-DFS Algorithm 3** (`main.tex:455–467`):
On `alg3CounterexampleInstance`, for **every** spanning forest `par` (hence every initial DFS
forest regardless of traversal order) and every resulting static-DFS execution `ord`, the
list-schedule objective is at least `12,112,300 > 2 * 2,130,400`, exceeding twice the optimum
(ratio `> 5.68`). -/
theorem staticDfsAlg3_not_two_approx (par : Fin 4 → Option (Fin 4)) (ord : Fin 4 ≃ Fin 4)
    (hrun : IsStaticDfsRun alg3CounterexampleInstance par ord) :
    ∃ S : SingleMachineSchedule alg3CounterexampleInstance,
      2 * S.objective <
        alg3CounterexampleInstance.weightedCompletionTime
          (alg3CounterexampleInstance.topoCompletion 1
            ((Fin.castOrderIso (Fintype.card_fin 4)).toEquiv.trans ord)) := by
  classical
  set I := alg3CounterexampleInstance
  set e4 : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv
  obtain ⟨_, S, hSobj⟩ := alg3Counterexample_feasible_witness
  refine ⟨S, ?_⟩
  obtain ⟨hfor, U, t, W, Y, hU0, _, hW0, hY0, hstep⟩ := hrun
  have hpar0 : par 0 = none := by
    cases h : par 0 with
    | none => rfl
    | some u => exact absurd (hfor 0 u h) (by simp [I, alg3CounterexampleInstance])
  have hpar1 : par 1 = none := by
    cases h : par 1 with
    | none => rfl
    | some u => exact absurd (hfor 1 u h) (by simp [I, alg3CounterexampleInstance])
  have hpar3 : par 3 = none := by
    cases h : par 3 with
    | none => rfl
    | some u => exact absurd (hfor 3 u h) (by simp [I, alg3CounterexampleInstance])
  have hpar2 : par 2 = none ∨ par 2 = some 0 ∨ par 2 = some 1 := by
    cases h : par 2 with
    | none => exact Or.inl rfl
    | some u =>
      have := hfor 2 u h
      simp only [I, alg3CounterexampleInstance, and_true] at this
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hF0 : I.available (U 0) = {0, 1, 3} := by
    rw [hU0]
    ext x; fin_cases x
    · simp [SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
    · simp [SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
    · simp only [Finset.mem_insert, Finset.mem_singleton, SchedulingInstance.mem_available,
        Finset.mem_univ, true_and, I, alg3CounterexampleInstance]
      constructor
      · intro h; exact absurd (Or.inl ⟨rfl, rfl⟩) (h 0 trivial)
      · rintro (h | h | h) <;> cases h
    · simp [SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
  have hW0_val : W 0 = 10102 := by
    rw [hW0, I.subsetWeight_eq_sum]
    simp [Fin.sum_univ_four, I, alg3CounterexampleInstance]
    norm_num
  have hobj_ge : (ord 3 = 2) → (ord 0 = 3 ∨ ord 1 = 3) →
      (12112300 : ℝ) ≤ I.weightedCompletionTime (I.topoCompletion 1 (e4.trans ord)) := by
    intro h3 hpos3
    have hcomp_ord : ∀ k : Fin 4,
        I.topoCompletion 1 (e4.trans ord) (ord k) = ∑ a : Fin 4 with a ≤ k, I.p (ord a) := by
      intro k
      rw [I.topoCompletion_eq_div, div_one]
      refine Finset.sum_bij (fun a _ => e4 a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_trans_apply,
          Equiv.symm_apply_apply] at ha ⊢
        exact (Fin.castOrderIso (Fintype.card_fin 4)).le_iff_le.mp ha
      · intro a₁ _ a₂ _ h; exact e4.injective h
      · intro b hb
        refine ⟨e4.symm b, ?_, e4.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_trans_apply,
          Equiv.symm_apply_apply] at hb ⊢
        exact (Fin.castOrderIso (Fintype.card_fin 4)).symm.le_iff_le.mpr hb
      · intro a _; rfl
    have heval : I.weightedCompletionTime (I.topoCompletion 1 (e4.trans ord)) =
        I.w (ord 0) * I.p (ord 0) +
        I.w (ord 1) * (I.p (ord 0) + I.p (ord 1)) +
        I.w (ord 2) * (I.p (ord 0) + I.p (ord 1) + I.p (ord 2)) +
        I.w (ord 3) * (I.p (ord 0) + I.p (ord 1) + I.p (ord 2) + I.p (ord 3)) := by
      rw [I.weightedCompletionTime_eq_sum, ← Equiv.sum_comp ord, Fin.sum_univ_four]
      simp_rw [hcomp_ord]
      have hs0 : (∑ a : Fin 4 with a ≤ 0, I.p (ord a)) = I.p (ord 0) := by
        rw [Finset.sum_eq_single 0] <;> simp
      have hs1 : (∑ a : Fin 4 with a ≤ 1, I.p (ord a)) = I.p (ord 0) + I.p (ord 1) := by
        rw [Finset.sum_filter, Fin.sum_univ_four]; simp
      have hs2 : (∑ a : Fin 4 with a ≤ 2, I.p (ord a)) =
          I.p (ord 0) + I.p (ord 1) + I.p (ord 2) := by
        rw [Finset.sum_filter, Fin.sum_univ_four]; simp
      have hs3 : (∑ a : Fin 4 with a ≤ 3, I.p (ord a)) =
          I.p (ord 0) + I.p (ord 1) + I.p (ord 2) + I.p (ord 3) := by
        rw [Finset.sum_filter, Fin.sum_univ_four]; simp
      rw [hs0, hs1, hs2, hs3]
    rw [heval]
    have hsum_p : I.p (ord 0) + I.p (ord 1) + I.p (ord 2) + I.p (ord 3) = 1201 := by
      have htot := Equiv.sum_comp ord I.p
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at htot
      have hI : I.p 0 + I.p 1 + I.p 2 + I.p 3 = 1201 := by
        simp [I, alg3CounterexampleInstance]; norm_num
      linarith
    have h2_term :
        I.w (ord 3) * (I.p (ord 0) + I.p (ord 1) + I.p (ord 2) + I.p (ord 3)) = 12010000 := by
      rw [hsum_p, h3]; simp [I, alg3CounterexampleInstance]; norm_num
    have h0ne3 : ord 0 ≠ ord 3 := ord.injective.ne (by decide)
    have h1ne3 : ord 1 ≠ ord 3 := ord.injective.ne (by decide)
    have h2ne3 : ord 2 ≠ ord 3 := ord.injective.ne (by decide)
    have h0ne1 : ord 0 ≠ ord 1 := ord.injective.ne (by decide)
    have h0ne2 : ord 0 ≠ ord 2 := ord.injective.ne (by decide)
    have h1ne2 : ord 1 ≠ ord 2 := ord.injective.ne (by decide)
    have hval01 : ∀ x : Fin 4, x ≠ 2 → x ≠ 3 → I.p x = 100 ∧ I.w x = 1 := by
      intro x hx2 hx3
      fin_cases x
      · simp [I, alg3CounterexampleInstance]
      · simp [I, alg3CounterexampleInstance]
      · exact absurd rfl hx2
      · exact absurd rfl hx3
    rcases hpos3 with h03 | h13
    · have h0_eq : I.w (ord 0) * I.p (ord 0) = 100000 := by
        rw [h03]; simp [I, alg3CounterexampleInstance]; norm_num
      have hp1 := hval01 (ord 1) (h3 ▸ h1ne3) (h03 ▸ h0ne1.symm)
      have hp2 := hval01 (ord 2) (h3 ▸ h2ne3) (h03 ▸ h0ne2.symm)
      have hp0 : I.p (ord 0) = 1000 := by rw [h03]; simp [I, alg3CounterexampleInstance]
      rw [h0_eq, h2_term, hp0, hp1.1, hp1.2, hp2.1, hp2.2]
      norm_num
    · have h1_eq : I.w (ord 1) = 100 ∧ I.p (ord 1) = 1000 := by
        rw [h13]; simp [I, alg3CounterexampleInstance]
      have hp0 := hval01 (ord 0) (h3 ▸ h0ne3) (h13 ▸ h0ne1)
      have hp2 := hval01 (ord 2) (h3 ▸ h2ne3) (h13 ▸ h1ne2.symm)
      rw [h2_term, h1_eq.1, h1_eq.2, hp0.1, hp0.2, hp2.1, hp2.2]
      norm_num
  have hstep0 := hstep 0
  have hstep1 := hstep 1
  have hstep2 := hstep 2
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two]
    at hstep0 hstep1
  have h2cs : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
  rw [h2cs] at hstep2
  obtain ⟨Δ0, hs0, hU1, _, hW1, hY1⟩ := hstep0
  obtain ⟨Δ1, hs1, hU2, _, _, _⟩ := hstep1
  obtain ⟨Δ2, hs2, _, _, _, _⟩ := hstep2
  have h03_or_13 : ord 0 = 3 ∨ ord 1 = 3 := by
    rcases hpar2 with hp2 | hp2 | hp2
    · -- Case 1: `par 2 = none`, so `W_sub = (1, 1, 10000, 100)`.
      have hdesc_eq : ∀ r v : Fin 4, ForestDesc par r v ↔ r = v := by
        intro r v
        constructor
        · intro h
          induction h with
          | refl => rfl
          | @tail a b _ hab ih =>
            subst ih
            fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hWsub : ∀ j : Fin 4, staticSubtreeWeight I par j = I.w j := by
        intro j
        unfold staticSubtreeWeight
        have hfilt : (Finset.univ.filter fun v : Fin 4 => ForestDesc par j v) = {j} := by
          ext v; simp [hdesc_eq, eq_comm]
        rw [hfilt, I.subsetWeight_eq_sum, Finset.sum_singleton]
      have hmin3 := hs0.2.2.2.2 3 (by rw [hF0]; simp)
        (by rw [hWsub]; norm_num [I, alg3CounterexampleInstance])
      have hmem0 : ord 0 ∈ ({0, 1, 3} : Finset (Fin 4)) := by rw [← hF0]; exact hs0.1
      have hΔ0eq := hs0.2.2.2.1
      rw [hW0_val, hY0, hWsub] at hmin3 hΔ0eq
      left
      rcases Finset.mem_insert.mp hmem0 with h0 | hrest
      · rw [h0] at hΔ0eq; simp [I, alg3CounterexampleInstance] at hΔ0eq hmin3; linarith
      · rcases Finset.mem_insert.mp hrest with h1 | h3
        · rw [h1] at hΔ0eq; simp [I, alg3CounterexampleInstance] at hΔ0eq hmin3; linarith
        · exact Finset.mem_singleton.mp h3
    · -- Case 2: `par 2 = some 0`, so `W_sub = (10001, 1, 10000, 100)`.
      have hdesc0 : ∀ v : Fin 4, ForestDesc par 0 v ↔ v = 0 ∨ v = 2 := by
        intro v; constructor
        · intro h; induction h with
          | refl => exact Or.inl rfl
          | @tail a b _ hab ih =>
            fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab ⊢
        · rintro (rfl | rfl)
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single hp2
      have hdesc1 : ∀ v : Fin 4, ForestDesc par 1 v ↔ v = 1 := by
        intro v; constructor
        · intro h; induction h with
          | refl => rfl
          | @tail a b _ hab ih =>
            subst ih; fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hdesc3 : ∀ v : Fin 4, ForestDesc par 3 v ↔ v = 3 := by
        intro v; constructor
        · intro h; induction h with
          | refl => rfl
          | @tail a b _ hab ih =>
            subst ih; fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hW0sub : staticSubtreeWeight I par 0 = 10001 := by
        unfold staticSubtreeWeight
        have : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 0 v) = {0, 2} := by
          ext v; fin_cases v <;> simp [hdesc0]
        rw [this, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]; norm_num
      have hW1sub : staticSubtreeWeight I par 1 = 1 := by
        unfold staticSubtreeWeight
        have : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 1 v) = {1} := by
          ext v; fin_cases v <;> simp [hdesc1]
        rw [this, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
      have hW3sub : staticSubtreeWeight I par 3 = 100 := by
        unfold staticSubtreeWeight
        have : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 3 v) = {3} := by
          ext v; fin_cases v <;> simp [hdesc3]
        rw [this, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
      have hmin0 := hs0.2.2.2.2 0 (by rw [hF0]; simp) (by linarith [hW0sub])
      have hmem0 : ord 0 ∈ ({0, 1, 3} : Finset (Fin 4)) := by rw [← hF0]; exact hs0.1
      have hΔ0eq := hs0.2.2.2.1
      have hord0 : ord 0 = 0 := by
        rcases Finset.mem_insert.mp hmem0 with h0 | hrest
        · exact h0
        · rcases Finset.mem_insert.mp hrest with h1 | h3
          · rw [h1, hW1sub, hY0, hW0_val] at hΔ0eq
            rw [hW0sub, hY0, hW0_val] at hmin0
            simp [I, alg3CounterexampleInstance] at hΔ0eq hmin0; linarith
          · rw [Finset.mem_singleton.mp h3, hW3sub, hY0, hW0_val] at hΔ0eq
            rw [hW0sub, hY0, hW0_val] at hmin0
            simp [I, alg3CounterexampleInstance] at hΔ0eq hmin0; linarith
      have hΔ0_val : Δ0 = 100 * 10102 / 10001 := by
        rw [hord0, hW0sub, hY0, hW0_val] at hΔ0eq
        simp [I, alg3CounterexampleInstance] at hΔ0eq; linarith
      have hU1_eq : U 1 = {1, 2, 3} := by
        rw [hU1, hU0, hord0]; ext x; fin_cases x <;> simp
      have hF1 : I.available (U 1) = {1, 3} := by
        rw [hU1_eq]
        ext x
        fin_cases x <;> simp [SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
      have hW1_val : W 1 = 10101 := by
        rw [hW1, hW0_val, hord0]; simp [I, alg3CounterexampleInstance]; norm_num
      have hY1_1 : Y 1 1 = 100 / 10001 := by
        have := congrFun hY1 1
        simp only [hF0, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
          hY0, zero_add, hW1sub, hW0_val, hΔ0_val] at this
        linarith
      have hY1_3 : Y 1 3 = 10000 / 10001 := by
        have := congrFun hY1 3
        simp only [hF0, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte,
          hY0, zero_add, hW3sub, hW0_val, hΔ0_val] at this
        linarith
      have hmin3 := hs1.2.2.2.2 3 (by rw [hF1]; simp) (by linarith [hW3sub])
      have hmem1 : ord 1 ∈ ({1, 3} : Finset (Fin 4)) := by rw [← hF1]; exact hs1.1
      have hΔ1eq := hs1.2.2.2.1
      right
      rcases Finset.mem_insert.mp hmem1 with h1 | h3
      · rw [h1, hW1sub, hY1_1, hW1_val] at hΔ1eq
        rw [hW3sub, hY1_3, hW1_val] at hmin3
        simp [I, alg3CounterexampleInstance] at hΔ1eq hmin3; linarith
      · exact Finset.mem_singleton.mp h3
    · -- Case 3: `par 2 = some 1`, symmetric to Case 2 (`W_sub = (1, 10001, 10000, 100)`).
      have hdesc1 : ∀ v : Fin 4, ForestDesc par 1 v ↔ v = 1 ∨ v = 2 := by
        intro v; constructor
        · intro h; induction h with
          | refl => exact Or.inl rfl
          | @tail a b _ hab ih =>
            fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab ⊢
        · rintro (rfl | rfl)
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single hp2
      have hdesc0 : ∀ v : Fin 4, ForestDesc par 0 v ↔ v = 0 := by
        intro v; constructor
        · intro h; induction h with
          | refl => rfl
          | @tail a b _ hab ih =>
            subst ih; fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hdesc3 : ∀ v : Fin 4, ForestDesc par 3 v ↔ v = 3 := by
        intro v; constructor
        · intro h; induction h with
          | refl => rfl
          | @tail a b _ hab ih =>
            subst ih; fin_cases b <;> simp [hpar0, hpar1, hp2, hpar3] at hab
        · rintro rfl; exact Relation.ReflTransGen.refl
      have hW1sub : staticSubtreeWeight I par 1 = 10001 := by
        unfold staticSubtreeWeight
        have : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 1 v) = {1, 2} := by
          ext v; fin_cases v <;> simp [hdesc1]
        rw [this, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]; norm_num
      have hW0sub : staticSubtreeWeight I par 0 = 1 := by
        unfold staticSubtreeWeight
        have : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 0 v) = {0} := by
          ext v; fin_cases v <;> simp [hdesc0]
        rw [this, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
      have hW3sub : staticSubtreeWeight I par 3 = 100 := by
        unfold staticSubtreeWeight
        have : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 3 v) = {3} := by
          ext v; fin_cases v <;> simp [hdesc3]
        rw [this, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
      have hmin1 := hs0.2.2.2.2 1 (by rw [hF0]; simp) (by linarith [hW1sub])
      have hmem0 : ord 0 ∈ ({0, 1, 3} : Finset (Fin 4)) := by rw [← hF0]; exact hs0.1
      have hΔ0eq := hs0.2.2.2.1
      have hord0 : ord 0 = 1 := by
        rcases Finset.mem_insert.mp hmem0 with h0 | hrest
        · rw [h0, hW0sub, hY0, hW0_val] at hΔ0eq
          rw [hW1sub, hY0, hW0_val] at hmin1
          simp [I, alg3CounterexampleInstance] at hΔ0eq hmin1; linarith
        · rcases Finset.mem_insert.mp hrest with h1 | h3
          · exact h1
          · rw [Finset.mem_singleton.mp h3, hW3sub, hY0, hW0_val] at hΔ0eq
            rw [hW1sub, hY0, hW0_val] at hmin1
            simp [I, alg3CounterexampleInstance] at hΔ0eq hmin1; linarith
      have hΔ0_val : Δ0 = 100 * 10102 / 10001 := by
        rw [hord0, hW1sub, hY0, hW0_val] at hΔ0eq
        simp [I, alg3CounterexampleInstance] at hΔ0eq; linarith
      have hU1_eq : U 1 = {0, 2, 3} := by
        rw [hU1, hU0, hord0]; ext x; fin_cases x <;> simp
      have hF1 : I.available (U 1) = {0, 3} := by
        rw [hU1_eq]
        ext x
        fin_cases x <;> simp [SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
      have hW1_val : W 1 = 10101 := by
        rw [hW1, hW0_val, hord0]; simp [I, alg3CounterexampleInstance]; norm_num
      have hY1_0 : Y 1 0 = 100 / 10001 := by
        have := congrFun hY1 0
        simp only [hF0, Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte,
          hY0, zero_add, hW0sub, hW0_val, hΔ0_val] at this
        linarith
      have hY1_3 : Y 1 3 = 10000 / 10001 := by
        have := congrFun hY1 3
        simp only [hF0, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte,
          hY0, zero_add, hW3sub, hW0_val, hΔ0_val] at this
        linarith
      have hmin3 := hs1.2.2.2.2 3 (by rw [hF1]; simp) (by linarith [hW3sub])
      have hmem1 : ord 1 ∈ ({0, 3} : Finset (Fin 4)) := by rw [← hF1]; exact hs1.1
      have hΔ1eq := hs1.2.2.2.1
      right
      rcases Finset.mem_insert.mp hmem1 with h0 | h3
      · rw [h0, hW0sub, hY1_0, hW1_val] at hΔ1eq
        rw [hW3sub, hY1_3, hW1_val] at hmin3
        simp [I, alg3CounterexampleInstance] at hΔ1eq hmin3; linarith
      · exact Finset.mem_singleton.mp h3
  have h2_not_avail : ∀ V : Finset (Fin 4), (0 ∈ V ∨ 1 ∈ V) → 2 ∉ I.available V := by
    intro V h01 h2
    rcases h01 with h0 | h1
    · exact (I.mem_available.mp h2).2 0 h0 (Or.inl ⟨rfl, rfl⟩)
    · exact (I.mem_available.mp h2).2 1 h1 (Or.inr ⟨rfl, rfl⟩)
  have h0_ne2 : ord 0 ≠ 2 := fun h =>
    h2_not_avail (U 0) (Or.inl (by rw [hU0]; simp)) (h ▸ hs0.1)
  have h1_ne2 : ord 1 ≠ 2 := fun h => by
    have h01 : 0 ∈ U 1 ∨ 1 ∈ U 1 := by
      rw [hU1, hU0]
      by_cases h00 : ord 0 = 0
      · right; simp [h00]
      · left; simp [Ne.symm h00]
    exact h2_not_avail (U 1) h01 (h ▸ hs1.1)
  have h2_ne2 : ord 2 ≠ 2 := fun h => by
    have h01 : 0 ∈ U 2 ∨ 1 ∈ U 2 := by
      rw [hU2, hU1, hU0]
      rcases h03_or_13 with h03 | h13
      · by_cases h10 : ord 1 = 0
        · right; simp [h03, h10]
        · left; simp [h03, Ne.symm h10]
      · by_cases h00 : ord 0 = 0
        · right; simp [h13, h00]
        · left; simp [h13, Ne.symm h00]
    exact h2_not_avail (U 2) h01 (h ▸ hs2.1)
  have hord3 : ord 3 = 2 := by
    have hsurj := ord.surjective 2
    obtain ⟨k, hk⟩ := hsurj
    fin_cases k
    · exact absurd hk h0_ne2
    · exact absurd hk h1_ne2
    · exact absurd hk h2_ne2
    · exact hk
  have hge := hobj_ge hord3 h03_or_13
  linarith [hSobj]

/-- Non-vacuity witness for `staticDfsAlg3_not_two_approx`: exhibits an explicit spanning forest
(`par = (none, none, some 0, none)`) and static-DFS execution trace (`ord = (0, 3, 1, 2)`) on
`alg3CounterexampleInstance`. -/
theorem alg3Counterexample_exists_staticDfsRun :
    ∃ (par : Fin 4 → Option (Fin 4)) (ord : Fin 4 ≃ Fin 4),
      IsStaticDfsRun alg3CounterexampleInstance par ord := by
  classical
  set I := alg3CounterexampleInstance
  let par : Fin 4 → Option (Fin 4) := fun j => if j = 2 then some 0 else none
  let ord : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 3, 1, 2]
      invFun := ![0, 2, 3, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hfor : IsSpanningForest I par := by
    intro v u hvu
    by_cases hv : v = 2
    · subst hv
      simp only [par, ↓reduceIte, Option.some.injEq] at hvu
      subst hvu; exact Or.inl ⟨rfl, rfl⟩
    · simp [par, hv] at hvu
  have hWsub : staticSubtreeWeight I par 0 = 10001 ∧ staticSubtreeWeight I par 1 = 1 ∧
      staticSubtreeWeight I par 2 = 10000 ∧ staticSubtreeWeight I par 3 = 100 := by
    have hdesc : ∀ r v : Fin 4, ForestDesc par r v ↔ r = v ∨ (r = 0 ∧ v = 2) := by
      intro r v
      constructor
      · intro h
        induction h with
        | refl => exact Or.inl rfl
        | @tail a b _ hab ih =>
          have hb : a = 0 ∧ b = 2 := by fin_cases b <;> simp [par] at hab; exact ⟨hab.symm, rfl⟩
          rcases ih with rfl | ⟨rfl, h2⟩
          · exact Or.inr hb
          · exact absurd h2 (by rw [hb.1]; decide)
      · rintro (rfl | ⟨rfl, rfl⟩)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (by simp [par])
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold staticSubtreeWeight
      have hf : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 0 v) = {0, 2} := by
        ext v; fin_cases v <;> simp [hdesc]
      rw [hf, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]; norm_num
    · unfold staticSubtreeWeight
      have hf : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 1 v) = {1} := by
        ext v; fin_cases v <;> simp [hdesc]
      rw [hf, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
    · unfold staticSubtreeWeight
      have hf : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 2 v) = {2} := by
        ext v; fin_cases v <;> simp [hdesc]
      rw [hf, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
    · unfold staticSubtreeWeight
      have hf : (Finset.univ.filter fun v : Fin 4 => ForestDesc par 3 v) = {3} := by
        ext v; fin_cases v <;> simp [hdesc]
      rw [hf, I.subsetWeight_eq_sum]; simp [I, alg3CounterexampleInstance]
  let Δ0 : ℝ := 1010200 / 10001
  let Δ1 : ℝ := 99910 * 10101 / 10001
  let Δ2 : ℝ := 90 * 10001
  let Δ3 : ℝ := 1
  let U : Fin 5 → Finset (Fin 4) :=
    ![Finset.univ, {1, 2, 3}, {1, 2}, {2}, ∅]
  let t : Fin 5 → ℝ := ![0, Δ0, Δ0 + Δ1, Δ0 + Δ1 + Δ2, Δ0 + Δ1 + Δ2 + Δ3]
  let W : Fin 5 → ℝ := ![10102, 10101, 10001, 10000, 0]
  let Y : Fin 5 → Fin 4 → ℝ :=
    ![fun _ => 0,
      ![100, 100 / 10001, 0, 10000 / 10001],
      ![100, 10, 0, 1000],
      ![100, 100, 0, 1000],
      ![100, 100, 1, 1000]]
  have hF0 : I.available (U 0) = {0, 1, 3} := by
    ext x; fin_cases x <;>
      simp [U, SchedulingInstance.mem_available, I, alg3CounterexampleInstance, Fin.forall_fin_succ]
  have hF1 : I.available (U 1) = {1, 3} := by
    ext x; fin_cases x <;>
      simp [U, SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
  have hF2 : I.available (U 2) = {1} := by
    ext x; fin_cases x <;>
      simp [U, SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
  have hF3 : I.available (U 3) = {2} := by
    ext x; fin_cases x <;>
      simp [U, SchedulingInstance.mem_available, I, alg3CounterexampleInstance]
  have hp0 : I.p 0 = 100 := by simp [I, alg3CounterexampleInstance]
  have hp1 : I.p 1 = 100 := by simp [I, alg3CounterexampleInstance]
  have hp2 : I.p 2 = 1 := by simp [I, alg3CounterexampleInstance]
  have hp3 : I.p 3 = 1000 := by simp [I, alg3CounterexampleInstance]
  have hw0 : I.w 0 = 1 := by simp [I, alg3CounterexampleInstance]
  have hw1 : I.w 1 = 1 := by simp [I, alg3CounterexampleInstance]
  have hw2 : I.w 2 = 10000 := by simp [I, alg3CounterexampleInstance]
  have hw3 : I.w 3 = 100 := by simp [I, alg3CounterexampleInstance]
  refine ⟨par, ord, hfor, U, t, W, Y, rfl, rfl, ?_, fun _ => rfl, ?_⟩
  · rw [I.subsetWeight_eq_sum]; simp [W, Fin.sum_univ_four, hw0, hw1, hw2, hw3]; norm_num
  · intro k
    fin_cases k
    · change ∃ Δ : ℝ, IsStaticDfsStep I (staticSubtreeWeight I par) (U 0) (W 0) (Y 0) (ord 0) Δ ∧
        U 1 = (U 0).erase (ord 0) ∧ t 1 = t 0 + Δ ∧ W 1 = W 0 - I.w (ord 0) ∧
        Y 1 = fun i =>
          if i ∈ I.available (U 0) then Y 0 i + staticSubtreeWeight I par i / W 0 * Δ else Y 0 i
      refine ⟨Δ0, ⟨by rw [hF0]; simp [ord], by norm_num [W], by simp [ord, hWsub.1],
        by simp [ord, Δ0, W, Y, hWsub.1, hp0]; ring, fun i hi _ => by
          rw [hF0] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;>
            simp [Δ0, W, Y, hWsub.1, hWsub.2.1, hWsub.2.2.2, hp0, hp1, hp3] <;> norm_num⟩,
        by ext x; fin_cases x <;> simp [U, ord],
        by simp [t], by simp [W, ord, hw0]; norm_num, ?_⟩
      funext i; fin_cases i <;>
        simp [Y, hF0, W, Δ0, hWsub.1, hWsub.2.1, hWsub.2.2.2] <;> norm_num
    · change ∃ Δ : ℝ, IsStaticDfsStep I (staticSubtreeWeight I par) (U 1) (W 1) (Y 1) (ord 1) Δ ∧
        U 2 = (U 1).erase (ord 1) ∧ t 2 = t 1 + Δ ∧ W 2 = W 1 - I.w (ord 1) ∧
        Y 2 = fun i =>
          if i ∈ I.available (U 1) then Y 1 i + staticSubtreeWeight I par i / W 1 * Δ else Y 1 i
      refine ⟨Δ1, ⟨by rw [hF1]; simp [ord], by norm_num [W], by simp [ord, hWsub.2.2.2],
        by simp [ord, Δ1, W, Y, hWsub.2.2.2, hp3]; ring, fun i hi _ => by
          rw [hF1] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;>
            simp [Δ1, W, Y, hWsub.2.1, hWsub.2.2.2, hp1, hp3] <;> norm_num⟩,
        by ext x; fin_cases x <;> simp [U, ord],
        by simp [t], by simp [W, ord, hw3]; norm_num, ?_⟩
      funext i; fin_cases i <;>
        simp [Y, hF1, W, Δ1, hWsub.2.1, hWsub.2.2.2] <;> norm_num
    · change ∃ Δ : ℝ, IsStaticDfsStep I (staticSubtreeWeight I par) (U 2) (W 2) (Y 2) (ord 2) Δ ∧
        U 3 = (U 2).erase (ord 2) ∧ t 3 = t 2 + Δ ∧ W 3 = W 2 - I.w (ord 2) ∧
        Y 3 = fun i =>
          if i ∈ I.available (U 2) then Y 2 i + staticSubtreeWeight I par i / W 2 * Δ else Y 2 i
      refine ⟨Δ2, ⟨by rw [hF2]; simp [ord], by norm_num [W], by simp [ord, hWsub.2.1],
        by simp [ord, Δ2, W, Y, hWsub.2.1, hp1]; ring, fun i hi _ => by
          rw [hF2, Finset.mem_singleton] at hi; subst hi
          simp [Δ2, W, Y, hWsub.2.1, hp1]; norm_num⟩,
        by ext x; fin_cases x <;> simp [U, ord],
        by simp [t], by simp [W, ord, hw1]; norm_num, ?_⟩
      funext i; (fin_cases i <;> simp [Y, hF2, W, Δ2, hWsub.2.1]); norm_num
    · change ∃ Δ : ℝ, IsStaticDfsStep I (staticSubtreeWeight I par) (U 3) (W 3) (Y 3) (ord 3) Δ ∧
        U 4 = (U 3).erase (ord 3) ∧ t 4 = t 3 + Δ ∧ W 4 = W 3 - I.w (ord 3) ∧
        Y 4 = fun i =>
          if i ∈ I.available (U 3) then Y 3 i + staticSubtreeWeight I par i / W 3 * Δ else Y 3 i
      refine ⟨Δ3, ⟨by rw [hF3]; simp [ord], by norm_num [W], by simp [ord, hWsub.2.2.1],
        by simp [ord, Δ3, W, Y, hWsub.2.2.1, hp2], fun i hi _ => by
          rw [hF3, Finset.mem_singleton] at hi; subst hi
          simp [Δ3, W, Y, hWsub.2.2.1, hp2]⟩,
        by ext x; fin_cases x <;> simp [U, ord],
        by simp [t], by simp [W, ord, hw2], ?_⟩
      funext i; fin_cases i <;> simp [Y, hF3, W, Δ3, hWsub.2.2.1]

end StaticDfsCounterexample

end Papers.arxiv_2309_12031
